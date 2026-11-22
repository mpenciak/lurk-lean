module

public import Tests.FieldBench
public import Tests.CurveBench

public def main : IO Unit := do
  Tests.FieldBench.main
  Tests.CurveBench.main
