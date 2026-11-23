module

public import Tests.FieldBench
public import Tests.CurveBench
public import Tests.NovaBench

public def main : IO Unit := do
  Tests.FieldBench.main
  Tests.CurveBench.main
  Tests.NovaBench.main
