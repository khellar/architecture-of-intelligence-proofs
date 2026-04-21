/-
Theorem 2 (Resolve-Robustness) from the paper
"On the Architecture of Intelligence".

Statement (informal): Under bounded spoofing (each adversarial evidence item
passes the provenance gate with probability ≤ p) and bounded per-update
informativeness (each accepted item shifts log-posterior-ratio by ≤ M in
absolute value), the expected cumulative log-posterior-ratio shift after n
adversarial submissions is at most p · n · M.

We formalize two results:
  1. The deterministic core: for any collection of shifts xᵢ with |xᵢ| ≤ M,
     indicator-gated by χᵢ ∈ {0,1}, the absolute total shift is bounded by
     (Σχᵢ) · M. This is the content of the triangle inequality applied to the
     gated update.
  2. The probabilistic bound: if the indicators χᵢ take values in [0,1]
     (interpreted as acceptance probabilities or realized 0/1 outcomes) with
     average ≤ p, the total expected shift is bounded by p · n · M.
-/

import Mathlib

namespace ArchitectureOfIntelligence.Theorem2

open Finset BigOperators

variable {n : ℕ}

/-- **Deterministic core.** If |xᵢ| ≤ M for every i and χᵢ ∈ {0,1}, then
    |Σ χᵢ · xᵢ| ≤ (Σ χᵢ) · M. -/
theorem deterministic_bound
    (x : Fin n → ℝ) (χ : Fin n → ℝ)
    (M : ℝ)
    (hM : 0 ≤ M)
    (hx : ∀ i, |x i| ≤ M)
    (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) :
    |∑ i, χ i * x i| ≤ (∑ i, χ i) * M := by
  -- |Σ χᵢ xᵢ| ≤ Σ |χᵢ xᵢ| = Σ χᵢ |xᵢ| ≤ Σ χᵢ M = (Σ χᵢ) M
  calc |∑ i, χ i * x i|
      ≤ ∑ i, |χ i * x i| := abs_sum_le_sum_abs _ _
    _ = ∑ i, χ i * |x i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]
        rw [abs_of_nonneg (hχ i).1]
    _ ≤ ∑ i, χ i * M := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hx i) (hχ i).1
    _ = (∑ i, χ i) * M := by rw [Finset.sum_mul]

/-- **Expected-count bound.** If each χᵢ is bounded above by p, then
    Σ χᵢ ≤ n · p. This is the deterministic version of E[Σ χᵢ] ≤ np
    for Bernoulli(p) indicators. -/
theorem sum_bound
    (χ : Fin n → ℝ)
    (p : ℝ)
    (hp : 0 ≤ p)
    (hχ : ∀ i, χ i ≤ p) :
    ∑ i, χ i ≤ n * p := by
  calc ∑ i, χ i
      ≤ ∑ _i, p := Finset.sum_le_sum (fun i _ => hχ i)
    _ = n * p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **Main bound combining both.** Under bounded informativeness (|xᵢ| ≤ M)
    and bounded gate-pass rate (χᵢ ≤ p), the absolute total shift is at most
    p·n·M. This is the core inequality behind Theorem 2. -/
theorem resolve_robustness_core
    (x : Fin n → ℝ) (χ : Fin n → ℝ)
    (M p : ℝ)
    (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hx : ∀ i, |x i| ≤ M)
    (hχ_nn : ∀ i, 0 ≤ χ i)
    (hχ_le1 : ∀ i, χ i ≤ 1)
    (hχ_le_p : ∀ i, χ i ≤ p) :
    |∑ i, χ i * x i| ≤ n * p * M := by
  have h1 := deterministic_bound x χ M hM hx (fun i => ⟨hχ_nn i, hχ_le1 i⟩)
  have h2 := sum_bound χ p hp hχ_le_p
  calc |∑ i, χ i * x i|
      ≤ (∑ i, χ i) * M := h1
    _ ≤ (n * p) * M := by
        apply mul_le_mul_of_nonneg_right h2 hM
    _ = n * p * M := by ring

/-- **Depth-proportional lower bound.** If acceptance of each item requires
    evidence strength ≥ τ · D (from the consistency-with-depth gate), and
    |xᵢ| ≤ M where xᵢ represents per-item shift, then for D > M/τ no item
    passes the gate. This captures the "no item passes above depth threshold"
    statement of Theorem 2's second claim. -/
theorem depth_threshold_no_update
    (τ D M : ℝ) (hτ_pos : 0 < τ) (hD : D > M / τ) (hM_pos : 0 < M)
    (x : ℝ) (hx : |x| ≤ M) (gate : |x| ≥ τ * D) : False := by
  -- gate: |x| ≥ τD; hx: |x| ≤ M; hD: D > M/τ, so τD > M.
  have h1 : τ * D > M := by
    rw [gt_iff_lt, div_lt_iff₀ hτ_pos] at hD
    linarith [hD, mul_comm τ D]
  linarith [hx, gate]

end ArchitectureOfIntelligence.Theorem2
