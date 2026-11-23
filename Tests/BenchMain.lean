module

public import Tests.FieldBench
public import Tests.CurveBench
public import Tests.NovaBench
public import Tests.LurkBench

public def main (args : List String) : IO Unit := do
  match args with
  | [] | ["all"] =>
    Tests.FieldBench.main
    Tests.CurveBench.main
    Tests.NovaBench.main
    Tests.LurkBench.main
  | ["field"] => Tests.FieldBench.main
  | ["curve"] => Tests.CurveBench.main
  | ["nova"] => Tests.NovaBench.main
  | ["lurk"] => Tests.LurkBench.main
  | ["lurk-eval"] => Tests.LurkBench.evalOnly
  | _ =>
    IO.eprintln "Usage: lake exe bench [all|field|curve|nova|lurk|lurk-eval]"
    IO.Process.exit 1
