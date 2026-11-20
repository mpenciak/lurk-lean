# Requirements

## Circuit DSL

These come from Matej's experience with bellpepper and Lurk. All four are **Decided**.

- **R1. Composability.** Large circuits are built from small gadgets, as in bellpepper. This is what
  makes non-trivial circuits writable at all.
- **R2. A gadget owns both its constraints and its witness generation.** Often the two are defined in
  tandem (allocate `z = x * y` and enforce `x * y = z` in one step). Non-deterministic hints are also
  essential, so it must be possible to write the witness generator by hand, separately from the
  constraints. For a large gadget made of smaller ones, combining the children's constraints and
  witness generation should be all that is needed.
- **R3. Observability.** Gadgets are uniquely named and constraints are identified by index within
  them. This makes an unsatisfied constraint easy to locate when witness generation is wrong, and it
  gives size metrics per gadget. Optimizing circuit size is planned work, so the metrics matter.
- **R4. Verification.** We want to argue that a circuit implements a desired semantics, and that a
  refinement of that circuit (an optimized version) implements the same semantics. This is the
  optimization workflow Matej intends to pursue once the infrastructure exists.
