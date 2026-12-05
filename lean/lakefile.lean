import Lake
open Lake DSL

package jomodb where
  -- JomoDB_Zeta: Lean 4 port of the C++23 embedded key-value store
  -- (MVCC + ARIES enhance line). The C++ implementation in ../src and
  -- ../include is the ground truth; the design documents in
  -- ../design-mvcc explain intent. See PORTING.md for the module
  -- mapping and deviations, and TODO-impl.md for progress.

/-- The POSIX shim behind `JomoDB.File` (native/posix_io.c): the one
place the platform C interface is wrapped. Lean's `IO.FS.Handle` has
neither positioned I/O (no seek) nor fsync; see PORTING.md. -/
extern_lib «jomodb-posix» pkg := do
  let srcJob ← inputTextFile <| pkg.dir / "native" / "posix_io.c"
  let oFile := pkg.buildDir / "posix_io.o"
  let oJob ← buildO oFile srcJob
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (compiler := "cc")
  buildStaticLib (pkg.buildDir / nameToStaticLib "jomodb-posix") #[oJob]

@[default_target]
lean_lib JomoDB where
  roots := #[`JomoDB]

/-- The formal-verification library (PROOF-PLAN.md / TODO-PROOF.md).
Its root `Proofs` imports only the pure codec modules of `JomoDB`
by name, never the `JomoDB` root — see `Proofs.lean` and
`Proofs/README.md` for the import-graph decision (plan §6.4). -/
@[default_target]
lean_lib Proofs where
  roots := #[`Proofs]

/-- The test-suite modules (harness + one module per C++ test
program), claimed so the `jomodb-test` executable can import them. -/
lean_lib JomoDBTest where
  globs := #[Glob.submodules `Test]

@[default_target]
lean_exe «jomodb-test» where
  root := `Test.Main

@[default_target]
lean_exe «jomodb-cli» where
  root := `Cli.Main
