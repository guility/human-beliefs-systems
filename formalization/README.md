# Lean specification

This directory contains the machine-checkable core accompanying the Russian manuscript.

- Lean toolchain: `leanprover/lean4:v4.36.0`.
- Dependencies: Lean core only; no Mathlib dependency.
- Build: `lake build` from this directory when Elan is on `PATH`. In the current Windows environment Elan was installed user-scoped without changing `PATH`, so run `& "$env:USERPROFILE\.elan\bin\lake.exe" build` from this directory.

The module encodes a bounded discrete scale; separate belief/report/accessibility/activation fields; distinct node and proposition identifiers; disjoint typed identifiers for belief versus sensory/interoceptive/affective input nodes; supportive and inhibitory edges; a separate incompatibility relation; time-indexed node states; and a decision gate that requires nonempty, disjoint finite action-ID lists. Opposite stances on the same proposition count as incompatible directly; incompatibility between distinct propositions is supplied as a pair list. It proves small properties of these definitions: belief and input references are disjoint, graph edges and incompatibility are invariant across time slices, passive endorsement is stable at zero decay rate, accessibility cannot increase under the discrete no-input decay update, opposite stances can be represented together and are recognized as incompatible, a true conflict-gate value implies every listed condition, any shared action makes the action lists non-disjoint, an empty action list cannot trigger the gate, an overlapping action-list example is rejected, and co-active incompatible pairs with nonempty disjoint actions fire the gate when a choice is required.

The proofs establish only consequences of the formal definitions. They do not validate the psychological assumptions, parameter values, transition equations, measurement choices, or predictive performance. In particular, the finite score scale and discrete decrement are a Lean-friendly specification of selected invariants, not a fitted replacement for the continuous candidate equations in the manuscript.
