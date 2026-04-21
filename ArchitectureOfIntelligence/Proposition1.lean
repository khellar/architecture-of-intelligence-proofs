/-
Proposition 1 (Non-additive composition) from the paper
"On the Architecture of Intelligence".

Statement: There is no nontrivial affine (additive) function
f : ℝ⁴ → ℝ of the form f(a,b,c,d) = α·a + β·b + γ·c + δ·d + k
satisfying zero-absorption (zero in any coordinate forces output to zero).
Any such function must be identically zero, contradicting strict
sensitivity on the interior.
-/

import Mathlib.Tactic

namespace ArchitectureOfIntelligence.Proposition1

/-- An affine function of four real arguments. -/
structure AffineForm where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  k : ℝ

/-- Evaluation. -/
def AffineForm.eval (f : AffineForm) (a b c d : ℝ) : ℝ :=
  f.α * a + f.β * b + f.γ * c + f.δ * d + f.k

/-- Zero-absorption in all four coordinates. -/
def AffineForm.ZeroAbsorbing (f : AffineForm) : Prop :=
  (∀ b c d : ℝ, f.eval 0 b c d = 0) ∧
  (∀ a c d : ℝ, f.eval a 0 c d = 0) ∧
  (∀ a b d : ℝ, f.eval a b 0 d = 0) ∧
  (∀ a b c : ℝ, f.eval a b c 0 = 0)

-- Zero-absorption in any coordinate of an affine form forces that coordinate's
-- weight and the constant to vanish. We derive each coefficient separately.

/-- If f(0, b, c, d) = 0 for all b,c,d, then β = γ = δ = k = 0. -/
lemma zero_in_first_forces (f : AffineForm)
    (h : ∀ b c d : ℝ, f.eval 0 b c d = 0) :
    f.β = 0 ∧ f.γ = 0 ∧ f.δ = 0 ∧ f.k = 0 := by
  -- f(0,0,0,0) = k = 0
  have hk : f.k = 0 := by
    have := h 0 0 0
    simp only [AffineForm.eval, mul_zero, zero_add] at this
    exact this
  -- f(0,1,0,0) = β + k = β = 0
  have hβ : f.β = 0 := by
    have := h 1 0 0
    simp only [AffineForm.eval, mul_zero, mul_one, zero_add, add_zero, hk] at this
    exact this
  -- f(0,0,1,0) = γ + k = γ = 0
  have hγ : f.γ = 0 := by
    have := h 0 1 0
    simp only [AffineForm.eval, mul_zero, mul_one, zero_add, add_zero, hk] at this
    exact this
  -- f(0,0,0,1) = δ + k = δ = 0
  have hδ : f.δ = 0 := by
    have := h 0 0 1
    simp only [AffineForm.eval, mul_zero, mul_one, zero_add, add_zero, hk] at this
    exact this
  exact ⟨hβ, hγ, hδ, hk⟩

/-- If f(a, 0, c, d) = 0 for all a,c,d, then α = 0 (among other conclusions). -/
lemma zero_in_second_forces_alpha (f : AffineForm)
    (h : ∀ a c d : ℝ, f.eval a 0 c d = 0) :
    f.α = 0 := by
  -- f(0,0,0,0) = k = 0
  have hk : f.k = 0 := by
    have := h 0 0 0
    simp only [AffineForm.eval, mul_zero, zero_add] at this
    exact this
  -- f(1,0,0,0) = α + k = α = 0
  have := h 1 0 0
  simp only [AffineForm.eval, mul_one, mul_zero, zero_add, add_zero, hk] at this
  exact this

/-- Main: an affine form satisfying zero-absorption in all four coordinates
is identically zero (all coefficients vanish). -/
theorem additive_zero_absorbing_is_trivial (f : AffineForm)
    (za : f.ZeroAbsorbing) :
    f.α = 0 ∧ f.β = 0 ∧ f.γ = 0 ∧ f.δ = 0 ∧ f.k = 0 := by
  obtain ⟨h1, h2, _, _⟩ := za
  obtain ⟨hβ, hγ, hδ, hk⟩ := zero_in_first_forces f h1
  have hα := zero_in_second_forces_alpha f h2
  exact ⟨hα, hβ, hγ, hδ, hk⟩

/-- Corollary: every affine, zero-absorbing f evaluates to zero everywhere. -/
theorem additive_zero_absorbing_eval_zero (f : AffineForm)
    (za : f.ZeroAbsorbing) :
    ∀ a b c d : ℝ, f.eval a b c d = 0 := by
  obtain ⟨hα, hβ, hγ, hδ, hk⟩ := additive_zero_absorbing_is_trivial f za
  intro a b c d
  simp [AffineForm.eval, hα, hβ, hγ, hδ, hk]

/-- Strict sensitivity: there exist interior points where f differs. -/
def AffineForm.StrictlySensitive (f : AffineForm) : Prop :=
  ∃ a b c d a' b' c' d' : ℝ,
    0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < d ∧ d < 1 ∧
    0 < a' ∧ a' < 1 ∧ 0 < b' ∧ b' < 1 ∧ 0 < c' ∧ c' < 1 ∧ 0 < d' ∧ d' < 1 ∧
    f.eval a b c d < f.eval a' b' c' d'

/-- Main theorem (the non-additive composition result): No affine form
can be simultaneously zero-absorbing and strictly sensitive on the interior. -/
theorem no_additive_zero_absorbing_strictly_sensitive
    (f : AffineForm) (za : f.ZeroAbsorbing) (ss : f.StrictlySensitive) : False := by
  obtain ⟨a, b, c, d, a', b', c', d',
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := ss
  have h1 := additive_zero_absorbing_eval_zero f za a b c d
  have h2 := additive_zero_absorbing_eval_zero f za a' b' c' d'
  rw [h1, h2] at hlt
  exact lt_irrefl 0 hlt

end ArchitectureOfIntelligence.Proposition1
