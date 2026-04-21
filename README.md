# Lean 4 Formalization

## Companion to _On the Architecture of Intelligence_

This directory contains Lean 4 + Mathlib formalizations of the three main
formal results from the paper:

| Paper result | Lean file | Main theorem |
|---|---|---|
| Theorem 1 (Bayesian Fragility) | `Theorem1.lean` | `fragility_reachability` |
| Theorem 2 (Resolve-Robustness) | `Theorem2.lean` | `resolve_robustness_core` |
| Proposition 1 (Non-additive composition) | `Proposition1.lean` | `no_additive_zero_absorbing_strictly_sensitive` |

All proofs build with no `sorry` placeholders against Mathlib at
`leanprover-community/mathlib4` revision `v4.30.0-rc2`.

## Building

Requires `elan` (Lean version manager). With elan on `$PATH`:

```
cd lean-proofs
lake build
```

First build downloads the Mathlib cache (a few minutes). Subsequent
incremental builds complete in seconds.

## What is formalized

### Proposition 1 (`Proposition1.lean`)

The non-additive composition claim: no affine form
`f(a,b,c,d) = αa + βb + γc + δd + k` satisfying zero-absorption in all
four coordinates can be strictly sensitive on the interior. The Lean
proof derives that all coefficients (`α, β, γ, δ, k`) must be zero, so
`f ≡ 0`, contradicting strict sensitivity.

### Theorem 2 (`Theorem2.lean`)

The resolve-robustness bound. Four parts:

- `deterministic_bound`: if `|xᵢ| ≤ M` and `χᵢ ∈ [0,1]`, then
  `|Σ χᵢ xᵢ| ≤ (Σ χᵢ) M` (triangle inequality + nonneg-scaling).
- `sum_bound`: if `χᵢ ≤ p`, then `Σ χᵢ ≤ np`.
- `resolve_robustness_core`: combining both, `|Σ χᵢ xᵢ| ≤ npM`.
  This is the conditional bound of the paper; the probabilistic
  statement follows by taking expectations.
- `depth_threshold_no_update`: a belief of deliberative depth `D > M/τ`
  admits no items through the consistency-with-depth gate.

### Theorem 1 (`Theorem1.lean`)

The fragility reachability result. Finite-hypothesis formalization
(`H = Fin (m+1)`, full-support prior, strictly positive likelihood):

- `Posterior`: finite-support probability distribution with unit-sum proof.
- `Likelihood`: strictly positive likelihood function on `E × Fin (m+1)`.
- `Posterior.update`: Bayesian conditionalization, with unit-sum of the
  posterior proved.
- `log_ratio_shift_single`: after a single update on evidence `e`,
  `log(P'(i)/P'(j)) = log(P(i)/P(j)) + (log L(e|i) - log L(e|j))`. The
  normalization `Z` cancels.
- `Richness`: the paper's Assumption 3.2 in finite form — every target
  vector `Δ ∈ ℝᵐ` is realizable by some evidence sequence.
- `fragility_reachability`: the main theorem. Under richness, for any
  target `Δ`, there is a finite evidence sequence driving the posterior
  log-ratios to `log(P₀(k+1)/P₀(0)) + Δ(k)` for every `k`. Proof by
  induction on sequence length.

The paper's Theorem 3.4 additionally converts log-ratio closeness to
KL-closeness (Lemma A.1). That conversion is a Taylor-expansion argument
on the simplex and is not formalized here; the core reachability
content — the content of the proof's Steps 2–4 — is fully proved in
Lean.

## Axiom hygiene

`AxiomCheck.lean` prints the axioms each main theorem depends on.
Classical mathematics in Mathlib depends on three core axioms
(`propext`, `Classical.choice`, `Quot.sound`). The theorems here
introduce no additional axioms; in particular, no `sorryAx`.

## Mapping to the paper

| Lean declaration | Paper statement |
|---|---|
| `Proposition1.no_additive_zero_absorbing_strictly_sensitive` | Prop. 1, Claim 3 (additive exclusion) |
| `Proposition1.additive_zero_absorbing_eval_zero` | Prop. 1, auxiliary |
| `Theorem2.deterministic_bound` | Theorem 2, conditional bound (Step 3 proof) |
| `Theorem2.sum_bound` | Theorem 2, expected-accept bound (Step 1) |
| `Theorem2.resolve_robustness_core` | Theorem 2, main inequality `pnM` |
| `Theorem2.depth_threshold_no_update` | Theorem 2, second claim (Step 4) |
| `Theorem1.log_ratio_shift_single` | Theorem 1, per-update log-ratio additivity |
| `Theorem1.fragility_reachability` | Theorem 1 core (Steps 2–4 of Appendix A) |
