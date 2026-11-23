module

public import Lurk.CLI

/-- Executable entry point for the `lurk` CLI. -/
public def main (args : List String) : IO UInt32 :=
  Lurk.CLI.runMain args
