/-
Axiom check: print the axioms each main theorem depends on.
For classical mathematics in Mathlib, we expect propext, Classical.choice,
Quot.sound (the three standard axioms of Lean core). Any `sorryAx` would
indicate an incomplete proof.
-/

import ArchitectureOfIntelligence.Proposition1
import ArchitectureOfIntelligence.Theorem2
import ArchitectureOfIntelligence.Theorem1

#print axioms ArchitectureOfIntelligence.Proposition1.no_additive_zero_absorbing_strictly_sensitive
#print axioms ArchitectureOfIntelligence.Theorem2.resolve_robustness_core
#print axioms ArchitectureOfIntelligence.Theorem1.fragility_reachability
