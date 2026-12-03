#!/usr/bin/env python3
"""Summarize gcov coverage data for the JomoDB library sources.

Usage: coverage_summary.py <coverage-build-dir>

Runs gcov (JSON format) over every .gcda file under the build
dir's CMakeFiles tree, merges the per-translation-unit counts
(header code is instantiated in many units; counts are summed,
so a line or branch counts as covered when any unit executed
it), and prints a per-file line/branch coverage table for the
files under src/ and include/, worst line coverage first.

Only stock tools are used: gcov itself and this script.
"""

import glob
import gzip
import json
import os
import subprocess
import sys
import tempfile


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    build_dir = os.path.abspath(sys.argv[1])
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

    gcdas = sorted(
        glob.glob(os.path.join(build_dir, "CMakeFiles", "**", "*.gcda"),
                  recursive=True))
    if not gcdas:
        print(f"no .gcda files under {build_dir}/CMakeFiles; "
              "build with -DJOMODB_COVERAGE=ON and run the tests first",
              file=sys.stderr)
        return 1

    # file -> {line_number: count}, file -> {(line, branch_idx): count}
    line_counts: dict[str, dict[int, int]] = {}
    branch_counts: dict[str, dict[tuple[int, int], int]] = {}

    with tempfile.TemporaryDirectory() as tmp:
        # gcov writes one <name>.gcov.json.gz per processed source
        # into the working directory.
        proc = subprocess.run(
            ["gcov", "--json-format", "--branch-probabilities", *gcdas],
            cwd=tmp, capture_output=True, text=True)
        json_files = glob.glob(os.path.join(tmp, "*.gcov.json.gz"))
        if not json_files:
            print("gcov produced no JSON output:\n" + proc.stdout +
                  proc.stderr, file=sys.stderr)
            return 1
        for jf in json_files:
            with gzip.open(jf, "rt") as fh:
                data = json.load(fh)
            for entry in data["files"]:
                path = entry["file"]
                if not os.path.isabs(path):
                    path = os.path.join(
                        data.get("current_working_directory", repo_root),
                        path)
                rel = os.path.relpath(os.path.normpath(path), repo_root)
                if not (rel.startswith("src/") or rel.startswith("include/")):
                    continue
                lines = line_counts.setdefault(rel, {})
                branches = branch_counts.setdefault(rel, {})
                for line in entry["lines"]:
                    num = line["line_number"]
                    lines[num] = lines.get(num, 0) + line["count"]
                    for idx, branch in enumerate(line.get("branches", [])):
                        key = (num, idx)
                        branches[key] = branches.get(key, 0) + branch["count"]

    rows = []
    tot_lines = tot_covered = tot_branches = tot_taken = 0
    for rel in sorted(line_counts):
        lines = line_counts[rel]
        covered = sum(1 for c in lines.values() if c > 0)
        branches = branch_counts[rel]
        taken = sum(1 for c in branches.values() if c > 0)
        rows.append((rel, covered, len(lines), taken, len(branches)))
        tot_covered += covered
        tot_lines += len(lines)
        tot_taken += taken
        tot_branches += len(branches)

    def pct(part: int, whole: int) -> str:
        return f"{100.0 * part / whole:5.1f}%" if whole else "    - "

    rows.sort(key=lambda r: (r[1] / r[2] if r[2] else 1.0, r[0]))
    print(f"{'file':44s} {'lines':>13s} {'line %':>7s} "
          f"{'branches':>13s} {'br %':>7s}")
    print("-" * 88)
    for rel, covered, total, taken, btotal in rows:
        print(f"{rel:44s} {covered:6d}/{total:<6d} "
              f"{pct(covered, total):>7s} {taken:6d}/{btotal:<6d} "
              f"{pct(taken, btotal):>7s}")
    print("-" * 88)
    print(f"{'TOTAL (src/ + include/)':44s} {tot_covered:6d}/{tot_lines:<6d} "
          f"{pct(tot_covered, tot_lines):>7s} {tot_taken:6d}/"
          f"{tot_branches:<6d} {pct(tot_taken, tot_branches):>7s}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
