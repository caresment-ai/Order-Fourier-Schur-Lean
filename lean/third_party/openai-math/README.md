# Provenance of the regular representation and trace core

The files `Parcet/GroupTrace/Regular.lean` and
`Parcet/GroupTrace/TracePlancherel.lean` adapt a bounded subset of:

- Repository: https://github.com/openai/math
- Revision: `4eaee87548250b2682affda7d05d947c05554bae`
- License: Apache License 2.0, retained verbatim in `LICENSE`.
- Sources: `lean/OAI/Analysis/FreeGroupFactor/Model.lean`,
  `lean/OAI/Analysis/FreeGroupFactor/Operators.lean`, and the coefficient/trace
  part of `lean/OAI/Analysis/FreeGroupFactor/NormalExtension.lean`.

The adaptation extracts the complex regular representation, double
commutant, separating vector, canonical vector trace, and traciality proofs.
It removes the upstream factor-model, corner, Taylor, MomentFlow and
ultraweak-topology imports; uses directed Mathlib imports; and moves the
declarations to `Parcet.GroupTrace`. Local coefficient maps and explicit
Plancherel/fourth-moment statements extend that core. The matrix-trace file
is a local construction based on this scalar interface.

The project retains Lean 4.19.0 and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. This adaptation does not import
the upstream repository as a dependency or change the allowed axioms.
Its compilation and audit must be established in the current project;
inspection of upstream text is not compilation evidence.

No mathematical novelty or priority is claimed for the regular
representation, canonical trace, Plancherel identity, or finite matrix trace.
