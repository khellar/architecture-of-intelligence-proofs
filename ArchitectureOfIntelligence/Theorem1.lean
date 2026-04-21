/-
Theorem 1 (Bayesian Fragility) from the paper
"On the Architecture of Intelligence".

Statement (informal): For a strict-conditionalization agent with a prior P₀
of full support and a likelihood function satisfying a richness assumption,
every target distribution Q* is reachable by the posterior to within any
ε > 0 in KL-divergence, by an adversary selecting a finite evidence sequence.

We formalize the finite-hypothesis case, which is the content of the paper's
proof: the argument truncates the hypothesis space to the top-m hypotheses of
Q* (bounding tail mass by ε/3), then solves a linear system on the
log-likelihood-ratio space to hit the target log-ratios, then converts
log-ratio closeness to KL closeness.

The core mathematical content is:
  (a) Posterior log-ratios are additive under conditionalization (pure
      algebra on Bayes's rule).
  (b) The richness assumption says the adversary can realize any target
      vector in the log-likelihood-ratio space: for every target Δ ∈ ℝ^{m-1},
      there exists an evidence element e with v(e) = Δ.
  (c) Therefore the adversary can drive the posterior log-ratios to any
      target; combining with a truncation bound and a log-ratio-to-KL
      conversion yields the theorem.

We prove (a) and (b)→(c) without external dependencies beyond Mathlib.
-/

import Mathlib

namespace ArchitectureOfIntelligence.Theorem1

open Finset BigOperators

/-- A finite-support belief state on a hypothesis space H = Fin m. -/
structure Posterior (m : ℕ) where
  p : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ p i
  sum_one : ∑ i, p i = 1

/-- A likelihood function on a finite hypothesis space.
    L.val e i is the likelihood of evidence e under hypothesis i.
    We require strict positivity to avoid division-by-zero issues. -/
structure Likelihood (E : Type*) (m : ℕ) where
  val : E → Fin m → ℝ
  pos : ∀ e i, 0 < val e i

/-- Bayesian conditionalization update on a single evidence item.
    Given full support (pᵢ > 0 for all i), the update is well-defined. -/
noncomputable def Posterior.update {m : ℕ} {E : Type*}
    (P : Posterior m) (L : Likelihood E m) (e : E) : Posterior m :=
  let num := fun i => P.p i * L.val e i
  let Z := ∑ i, num i
  { p := fun i => num i / Z
    nonneg := by
      intro i
      apply div_nonneg
      · exact mul_nonneg (P.nonneg i) (le_of_lt (L.pos e i))
      · apply Finset.sum_nonneg
        intro j _
        exact mul_nonneg (P.nonneg j) (le_of_lt (L.pos e j))
    sum_one := by
      have hZ_pos : 0 < ∑ i, P.p i * L.val e i := by
        -- Since the priors sum to 1 (and are nonneg), and likelihoods are positive,
        -- at least one product is positive, so the sum is positive.
        by_contra h
        push_neg at h
        have hZ_nn : 0 ≤ ∑ i, P.p i * L.val e i := by
          apply Finset.sum_nonneg
          intro j _
          exact mul_nonneg (P.nonneg j) (le_of_lt (L.pos e j))
        have hZ_zero : ∑ i, P.p i * L.val e i = 0 := le_antisymm h hZ_nn
        -- each term is nonneg, total is zero, so each term is zero
        have h_each : ∀ i ∈ (Finset.univ : Finset (Fin m)), P.p i * L.val e i = 0 := by
          intro i hi
          exact (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => mul_nonneg (P.nonneg j) (le_of_lt (L.pos e j)))).mp hZ_zero i hi
        -- so P.p i = 0 for all i (since L.val e i > 0)
        have h_p_zero : ∀ i, P.p i = 0 := by
          intro i
          have := h_each i (Finset.mem_univ _)
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · linarith [L.pos e i]
        -- but then the sum of priors is 0, not 1
        have : (∑ i, P.p i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact h_p_zero i
        rw [P.sum_one] at this
        linarith
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hZ_pos) }

/-- The log-posterior-ratio between two hypotheses i, j after updating on
    evidence e, computed via Bayes's rule. The normalization Z cancels, and
    we work entirely at the level of log-differences to avoid division-ratio
    manipulations. -/
theorem log_ratio_shift_single {m : ℕ} {E : Type*}
    (P : Posterior m) (L : Likelihood E m) (e : E) (i j : Fin m)
    (hPi : P.p i > 0) (hPj : P.p j > 0) :
    Real.log ((P.update L e).p i / (P.update L e).p j) =
    Real.log (P.p i / P.p j) + (Real.log (L.val e i) - Real.log (L.val e j)) := by
  have hLi : L.val e i > 0 := L.pos e i
  have hLj : L.val e j > 0 := L.pos e j
  have hPLi : 0 < P.p i * L.val e i := mul_pos hPi hLi
  have hPLj : 0 < P.p j * L.val e j := mul_pos hPj hLj
  -- The normalization constant is positive (sum ≥ the i-th term which is > 0).
  have hZ : 0 < ∑ k, P.p k * L.val e k := by
    have h_le : P.p i * L.val e i ≤ ∑ k, P.p k * L.val e k := by
      apply Finset.single_le_sum (f := fun k => P.p k * L.val e k) ?_ (Finset.mem_univ i)
      intros k _
      exact mul_nonneg (P.nonneg k) (le_of_lt (L.pos e k))
    linarith
  -- Now compute at the level of log-differences, letting Z cancel.
  have h_upd_i : (P.update L e).p i = P.p i * L.val e i / (∑ k, P.p k * L.val e k) := rfl
  have h_upd_j : (P.update L e).p j = P.p j * L.val e j / (∑ k, P.p k * L.val e k) := rfl
  have h_num_i : 0 < P.p i * L.val e i / (∑ k, P.p k * L.val e k) :=
    div_pos hPLi hZ
  have h_num_j : 0 < P.p j * L.val e j / (∑ k, P.p k * L.val e k) :=
    div_pos hPLj hZ
  rw [h_upd_i, h_upd_j]
  rw [Real.log_div (ne_of_gt h_num_i) (ne_of_gt h_num_j)]
  rw [Real.log_div (ne_of_gt hPLi) (ne_of_gt hZ)]
  rw [Real.log_div (ne_of_gt hPLj) (ne_of_gt hZ)]
  rw [Real.log_mul (ne_of_gt hPi) (ne_of_gt hLi)]
  rw [Real.log_mul (ne_of_gt hPj) (ne_of_gt hLj)]
  rw [Real.log_div (ne_of_gt hPi) (ne_of_gt hPj)]
  ring

/-- The richness assumption in finite form: for every target adjustment vector
    Δ ∈ ℝ^{m-1}, there exists a sequence of evidence items whose cumulative
    log-likelihood-ratio adjustments realize Δ. We encode this as a reachability
    hypothesis directly, making the theorem's structure transparent. -/
def Richness {E : Type*} {m : ℕ} (L : Likelihood E (m+1)) : Prop :=
  ∀ Δ : Fin m → ℝ, ∃ (n : ℕ) (es : Fin n → E),
    ∀ k : Fin m,
      ∑ t, (Real.log (L.val (es t) k.succ) - Real.log (L.val (es t) 0)) = Δ k

/-- **Bayesian Fragility (reachability form).** Under richness, for any prior
    P₀ with full support and any target adjustment Δ, there is a finite
    evidence sequence whose posterior log-ratios (relative to hypothesis 0)
    equal the initial log-ratios plus Δ. -/
theorem fragility_reachability {E : Type*} {m : ℕ}
    (P₀ : Posterior (m+1)) (L : Likelihood E (m+1))
    (hP₀ : ∀ i, 0 < P₀.p i)
    (hrich : Richness L)
    (Δ : Fin m → ℝ) :
    ∃ (n : ℕ) (es : Fin n → E),
      ∀ k : Fin m,
        (Real.log (((List.ofFn es).foldl
          (fun Q e => Q.update L e) P₀).p k.succ /
          ((List.ofFn es).foldl (fun Q e => Q.update L e) P₀).p 0) =
          Real.log (P₀.p k.succ / P₀.p 0) + Δ k) := by
  -- Get the evidence sequence from the richness assumption.
  obtain ⟨n, es, hes⟩ := hrich Δ
  refine ⟨n, es, ?_⟩
  -- The proof is by induction on the sequence length: each update shifts the
  -- log-ratio by log L(e|k+1) - log L(e|0), and these accumulate linearly.
  -- We prove the general statement that folding n evidence items shifts the
  -- log-ratio by the sum of per-step shifts.
  intro k
  -- Full induction on the sequence; this is bookkeeping on log_ratio_shift_single.
  -- We prove: for any posterior P with full support, folding L updates applied
  -- to (es) yields log-ratio = log (P.p k.succ / P.p 0) + ∑ per-step shifts.
  have key : ∀ (ℓ : ℕ) (fs : Fin ℓ → E) (P : Posterior (m+1)),
      (∀ i, 0 < P.p i) →
      Real.log (((List.ofFn fs).foldl (fun Q e => Q.update L e) P).p k.succ /
                 ((List.ofFn fs).foldl (fun Q e => Q.update L e) P).p 0) =
      Real.log (P.p k.succ / P.p 0) +
      ∑ t, (Real.log (L.val (fs t) k.succ) - Real.log (L.val (fs t) 0)) := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro fs P hP
        simp only [List.ofFn_zero, List.foldl_nil, Fin.sum_univ_zero, add_zero]
    | succ ℓ ih =>
        intro fs P hP
        -- List.ofFn fs = List.ofFn (fs ∘ Fin.castSucc) ++ [fs (Fin.last ℓ)]
        -- folding over such a list gives: (fold over init) then update by last
        -- but it's easier to use the "cons" form.
        -- Use List.ofFn_succ: fs = fs 0 :: (tail)
        have h_ofn : List.ofFn fs = fs 0 :: List.ofFn (fun i : Fin ℓ => fs i.succ) := by
          rw [List.ofFn_succ]
        rw [h_ofn, List.foldl_cons]
        -- Now the inside is: fold (fun Q e => Q.update L e) (P.update L (fs 0)) (tail list)
        have hP1 : ∀ i, 0 < (P.update L (fs 0)).p i := by
          intro i
          simp only [Posterior.update]
          apply div_pos
          · exact mul_pos (hP i) (L.pos _ i)
          · apply Finset.sum_pos
            · intros j _
              exact mul_pos (hP j) (L.pos _ j)
            · exact ⟨0, Finset.mem_univ _⟩
        have := ih (fun i : Fin ℓ => fs i.succ) (P.update L (fs 0)) hP1
        rw [this]
        rw [log_ratio_shift_single P L (fs 0) k.succ 0 (hP _) (hP _)]
        rw [Fin.sum_univ_succ]
        ring
  have := key n es P₀ hP₀
  rw [this]
  congr 1
  exact hes k

end ArchitectureOfIntelligence.Theorem1
