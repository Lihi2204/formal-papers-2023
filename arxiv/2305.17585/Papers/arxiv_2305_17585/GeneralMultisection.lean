module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17585.IndexFactorization
public import Papers.arxiv_2305_17585.MultisectionCore
public import Papers.arxiv_2305_17585.MultisectionConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: General $(\varphi, \chi)$ Multisections, Examples, and Valuation Dirichlet Series

Formalization of Section 3 of C. Vignat and M. Milgram, *A curious multisection identity by index
factorization* (`arXiv:2305.17585`, lines 419–697): Proposition 3.1 (`\eqref{main_multiplicative}`,
`\eqref{main_additive}` in bases `2`, `3`, and `b ≥ 2`), Example 3.1 (five specializations including
`\eqref{TwoJ}` and Bernoulli `\eqref{Bcase}`), Example 3.2 (four telescoping specializations
including `\eqref{Ex312}`, `\eqref{Ex312a}`, `\eqref{eq:1/(k+1)}`, `\eqref{eq:1/(k+1)B}`, base `3`),
Remark 3.1 (`χ = 0`/`φ = 0`, generating function, valuation Dirichlet series `\eqref{cos}`,
`x = 1/4`, `\eqref{x=1/2}`, OEIS A007814, geometric series), and Remark 3.2 (`\eqref{Eq3p5b}`,
`\eqref{Eq3p5b1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Topology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

section Helpers

private def baseTwoFactorEquiv : ℕ × ℕ ≃ ℕ × {r : ℕ // 1 ≤ r ∧ r < 2} × ℕ where
  toFun p := (p.1, ⟨1, by omega⟩, p.2)
  invFun q := (q.1, q.2.2)
  left_inv _ := rfl
  right_inv q := by rcases q with ⟨j, ⟨r, hr1, hr2⟩, n⟩; obtain rfl : r = 1 := by omega
                    rfl

private noncomputable def baseTwoIndexEquiv : ℕ × ℕ ≃ ℕ :=
  (baseTwoFactorEquiv.trans (baseFactorEquiv 2 (by decide))).trans
    { toFun := fun m ↦ m.1 - 1, invFun := fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
      left_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)
      right_inv := fun m ↦ Nat.add_sub_cancel m 1 }

private lemma baseTwoIndexEquiv_spec (p : ℕ × ℕ) :
    baseTwoIndexEquiv p + 1 = (2 * p.2 + 1) * 2 ^ p.1 ∧
    multiplicity 2 (baseTwoIndexEquiv p + 1) = p.1 := by
  have h1 : baseTwoIndexEquiv p + 1 =
      (baseFactorEquiv 2 (by decide) (baseTwoFactorEquiv p)).1 :=
    Nat.sub_add_cancel (baseFactorEquiv 2 (by decide) _).2
  exact ⟨by rw [h1]; simp [baseTwoFactorEquiv]; omega,
    by rw [h1, multiplicity_baseFactorEquiv]; rfl⟩

private def baseThreeFactorEquiv : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × {r : ℕ // 1 ≤ r ∧ r < 3} × ℕ where
  toFun | Sum.inl p => (p.1, ⟨2, by omega⟩, p.2) | Sum.inr p => (p.1, ⟨1, by omega⟩, p.2)
  invFun q := if q.2.1.1 = 2 then Sum.inl (q.1, q.2.2) else Sum.inr (q.1, q.2.2)
  left_inv x := by rcases x with p | p <;> rfl
  right_inv q := by
    rcases q with ⟨j, ⟨r, hr1, hr2⟩, n⟩; rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> rfl

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
  left_inv x := by
    rcases x with n | n <;> simp [Nat.mul_div_right _ two_pos, Nat.mul_add_div two_pos]
  right_inv m := by
    by_cases hm : m % 2 = 0
    · simp [hm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
    · have := Nat.div_add_mod m 2; simp only [hm, ↓reduceIte, Sum.elim_inr]; omega

private lemma hasSum_re {ι : Type*} {f : ι → ℂ} {a : ℂ} (h : HasSum f a) :
    HasSum (fun i ↦ (f i).re) a.re := h.map Complex.reAddGroupHom Complex.continuous_re

@[to_additive]
private lemma hasProd_baseTwo_C {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℕ → ℕ → M} {P : M} (h : HasProd (fun p : ℕ × ℕ ↦ f p.1 ((2 * p.2 + 1) * 2 ^ p.1)) P) :
    HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < 2} × ℕ ↦
      f p.1 ((2 * (p.2.2 + 1) - p.2.1.1) * 2 ^ p.1)) P :=
  baseTwoFactorEquiv.hasProd_iff.mp (h.congr_fun fun _ ↦ rfl)

@[to_additive]
private lemma hasProd_baseThree_C {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    {f : ℕ → ℕ → M} {P₁ P₂ : M}
    (h₁ : HasProd (fun p : ℕ × ℕ ↦ f p.1 ((3 * p.2 + 1) * 3 ^ p.1)) P₁)
    (h₂ : HasProd (fun p : ℕ × ℕ ↦ f p.1 ((3 * p.2 + 2) * 3 ^ p.1)) P₂) :
    HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < 3} × ℕ ↦
      f p.1 ((3 * (p.2.2 + 1) - p.2.1.1) * 3 ^ p.1)) (P₁ * P₂) :=
  baseThreeFactorEquiv.hasProd_iff.mp
    (HasProd.sum (h₁.congr_fun fun _ ↦ rfl) (h₂.congr_fun fun _ ↦ rfl))

@[to_additive]
private lemma prod_Ico_two {M : Type*} [CommMonoid M] (f : ℕ → M) (n j : ℕ) :
    ∏ k ∈ Ico 1 2, f ((2 * (n + 1) - k) * 2 ^ j) = f ((2 * n + 1) * 2 ^ j) := by
  rw [show Ico 1 2 = {1} by decide, prod_singleton]; rfl

@[to_additive]
private lemma prod_Ico_three {M : Type*} [CommMonoid M] (f : ℕ → M) (n j : ℕ) :
    ∏ k ∈ Ico 1 3, f ((3 * (n + 1) - k) * 3 ^ j) =
      f ((3 * n + 1) * 3 ^ j) * f ((3 * n + 2) * 3 ^ j) := by
  rw [show Ico 1 3 = {1, 2} by decide, prod_pair (by decide : (1 : ℕ) ≠ 2), mul_comm]; rfl

end Helpers

/-! ### Proposition 3.1: General Base-$b$, Base-$2$, and Base-$3$ Multisections -/

section Prop3_1

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E]

/-- Proposition 3.1 (`\eqref{main_additive}`, line 450): arbitrary base `b ≥ 2` additive form. -/
theorem prop3_1_add {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → R) (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 • u ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ (∑ k ∈ Ico 1 b, φ p.1 • u ((b * (p.2 + 1) - k) * b ^ p.1)) +
      χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ (φ (multiplicity b (m + 1)) +
      ∑ k ∈ range (multiplicity b (m + 1)), χ k) • u (m + 1)) (S₁ + S₂) :=
  ⟨hasSum_multisection_grouped b φ χ u hC hD,
    hasSum_multisection_add hb φ χ u hC hD⟩

/-- Proposition 3.1 (`\eqref{main_multiplicative}`, line 445): arbitrary base `b ≥ 2` group form. -/
theorem prop3_1_prod_int {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → ℤ) (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1) ^ φ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ (∏ k ∈ Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) *
      a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity b (m + 1)) +
      ∑ k ∈ range (multiplicity b (m + 1)), χ k)) (P₁ * P₂) :=
  (hasProd_multisection_int hb φ χ a hC hD).symm

/-- Proposition 3.1 (`\eqref{main_multiplicative}`, line 445): base `b ≥ 2` positive-real form. -/
theorem prop3_1_prod_posReal {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1) ^ φ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ (∏ k ∈ Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) *
      a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity b (m + 1)) +
      ∑ k ∈ range (multiplicity b (m + 1)), χ k)) (P₁ * P₂) :=
  (hasProd_multisection_posReal hb φ χ a ha hP₁ hP₂ hC hD).symm

/-- Proposition 3.1 (`\eqref{main_multiplicative}`, line 445): base `b ≥ 2` complex form. -/
theorem prop3_1_prod_complex {b : ℕ} (hb : 2 ≤ b) (φ χ : ℕ → ℂ) (a : ℕ → ℂ)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S₁ S₂ : ℂ}
    (hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 * Complex.log (a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1))) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 * Complex.log (a (b * (p.2 + 1) * b ^ p.1))) S₂) :
    HasProd (fun p : ℕ × ℕ ↦ (∏ k ∈ Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) *
      a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) (Complex.exp (S₁ + S₂)) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity b (m + 1)) +
      ∑ k ∈ range (multiplicity b (m + 1)), χ k)) (Complex.exp (S₁ + S₂)) :=
  (hasProd_multisection_complex hb φ χ a ha hC hD).symm

/-- Proposition 3.1 (base-$2$ additive case, line 431). -/
theorem prop3_1_baseTwo_add (φ χ : ℕ → R) (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × ℕ ↦ φ p.1 • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦
      φ p.1 • u ((2 * p.2 + 1) * 2 ^ p.1) + χ p.1 • u ((2 * p.2 + 2) * 2 ^ p.1)) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ (φ (multiplicity 2 (m + 1)) +
      ∑ k ∈ range (multiplicity 2 (m + 1)), χ k) • u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_add (b := 2) (by decide) φ χ u
    (hasSum_baseTwo_C (f := fun j m ↦ φ j • u m) hC) hD
  exact ⟨h.1.congr_fun fun p ↦ by
    rw [sum_Ico_two (fun m ↦ φ p.1 • u m), show 2 * (p.2 + 1) = 2 * p.2 + 2 by omega], h.2⟩

/-- Proposition 3.1 (base-$2$ group product case, line 427). -/
theorem prop3_1_baseTwo_prod_int (φ χ : ℕ → ℤ) (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ φ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ χ p.1) P₂) :
    HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 1) * 2 ^ p.1) ^ φ p.1 * a ((2 * p.2 + 2) * 2 ^ p.1) ^ χ p.1) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity 2 (m + 1)) +
      ∑ k ∈ range (multiplicity 2 (m + 1)), χ k)) (P₁ * P₂) := by
  have h := prop3_1_prod_int (b := 2) (by decide) φ χ a
    (hasProd_baseTwo_C (f := fun j m ↦ a m ^ φ j) hC) hD
  exact ⟨h.1.congr_fun fun p ↦ by
    rw [prod_Ico_two (fun m ↦ a m ^ φ p.1), show 2 * (p.2 + 1) = 2 * p.2 + 2 by omega], h.2⟩

/-- Proposition 3.1 (base-$2$ positive-real product case, line 427). -/
theorem prop3_1_baseTwo_prod_posReal (φ χ : ℕ → ℝ) (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ φ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ χ p.1) P₂) :
    HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 1) * 2 ^ p.1) ^ φ p.1 * a ((2 * p.2 + 2) * 2 ^ p.1) ^ χ p.1) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity 2 (m + 1)) +
      ∑ k ∈ range (multiplicity 2 (m + 1)), χ k)) (P₁ * P₂) := by
  have h := prop3_1_prod_posReal (b := 2) (by decide) φ χ a ha hP₁ hP₂
    (hasProd_baseTwo_C (f := fun j m ↦ a m ^ φ j) hC) hD
  exact ⟨h.1.congr_fun fun p ↦ by
    rw [prod_Ico_two (fun m ↦ a m ^ φ p.1), show 2 * (p.2 + 1) = 2 * p.2 + 2 by omega], h.2⟩

/-- Proposition 3.1 (base-$3$ additive case, line 440). -/
theorem prop3_1_baseThree_add (φ χ : ℕ → R) (u : ℕ → E) {S₁ S₂ S₃ : E}
    (hC₁ : HasSum (fun p : ℕ × ℕ ↦ φ p.1 • u ((3 * p.2 + 1) * 3 ^ p.1)) S₁)
    (hC₂ : HasSum (fun p : ℕ × ℕ ↦ φ p.1 • u ((3 * p.2 + 2) * 3 ^ p.1)) S₂)
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u ((3 * p.2 + 3) * 3 ^ p.1)) S₃) :
    HasSum (fun p : ℕ × ℕ ↦ φ p.1 • u ((3 * p.2 + 1) * 3 ^ p.1) +
      φ p.1 • u ((3 * p.2 + 2) * 3 ^ p.1) + χ p.1 • u ((3 * p.2 + 3) * 3 ^ p.1)) (S₁ + S₂ + S₃) ∧
    HasSum (fun m : ℕ ↦ (φ (multiplicity 3 (m + 1)) +
      ∑ k ∈ range (multiplicity 3 (m + 1)), χ k) • u (m + 1)) (S₁ + S₂ + S₃) := by
  have h := prop3_1_add (b := 3) (by decide) φ χ u
    (hasSum_baseThree_C (f := fun j m ↦ φ j • u m) hC₁ hC₂) hD
  exact ⟨h.1.congr_fun fun p ↦ by
    rw [sum_Ico_three (fun m ↦ φ p.1 • u m), show 3 * (p.2 + 1) = 3 * p.2 + 3 by omega], h.2⟩

/-- Proposition 3.1 (base-$3$ group product case, line 436). -/
theorem prop3_1_baseThree_prod_int (φ χ : ℕ → ℤ) (a : ℕ → G) {P₁ P₂ P₃ : G}
    (hC₁ : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 1) * 3 ^ p.1) ^ φ p.1) P₁)
    (hC₂ : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 2) * 3 ^ p.1) ^ φ p.1) P₂)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 3) * 3 ^ p.1) ^ χ p.1) P₃) :
    HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 1) * 3 ^ p.1) ^ φ p.1 *
      a ((3 * p.2 + 2) * 3 ^ p.1) ^ φ p.1 * a ((3 * p.2 + 3) * 3 ^ p.1) ^ χ p.1) (P₁ * P₂ * P₃) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity 3 (m + 1)) +
      ∑ k ∈ range (multiplicity 3 (m + 1)), χ k)) (P₁ * P₂ * P₃) := by
  have h := prop3_1_prod_int (b := 3) (by decide) φ χ a
    (hasProd_baseThree_C (f := fun j m ↦ a m ^ φ j) hC₁ hC₂) hD
  exact ⟨h.1.congr_fun fun p ↦ by
    rw [prod_Ico_three (fun m ↦ a m ^ φ p.1), show 3 * (p.2 + 1) = 3 * p.2 + 3 by omega], h.2⟩

/-- Proposition 3.1 (base-$3$ positive-real product case, line 436). -/
theorem prop3_1_baseThree_prod_posReal (φ χ : ℕ → ℝ) (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P₁ P₂ P₃ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hP₃ : 0 < P₃)
    (hC₁ : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 1) * 3 ^ p.1) ^ φ p.1) P₁)
    (hC₂ : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 2) * 3 ^ p.1) ^ φ p.1) P₂)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 3) * 3 ^ p.1) ^ χ p.1) P₃) :
    HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 1) * 3 ^ p.1) ^ φ p.1 *
      a ((3 * p.2 + 2) * 3 ^ p.1) ^ φ p.1 * a ((3 * p.2 + 3) * 3 ^ p.1) ^ χ p.1) (P₁ * P₂ * P₃) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (φ (multiplicity 3 (m + 1)) +
      ∑ k ∈ range (multiplicity 3 (m + 1)), χ k)) (P₁ * P₂ * P₃) := by
  have h := prop3_1_prod_posReal (b := 3) (by decide) φ χ a ha (mul_pos hP₁ hP₂) hP₃
    (hasProd_baseThree_C (f := fun j m ↦ a m ^ φ j) hC₁ hC₂) hD
  exact ⟨h.1.congr_fun fun p ↦ by
    rw [prod_Ico_three (fun m ↦ a m ^ φ p.1), show 3 * (p.2 + 1) = 3 * p.2 + 3 by omega], h.2⟩

end Prop3_1

/-! ### Examples 3.1 and 3.2: Nine Specializations of Proposition 3.1 -/

section Examples

private lemma sum_range_two_mul_add_self {R : Type*} [CommRing R] (v : ℕ) :
    (v : R) + ∑ k ∈ range v, (2 * (k : R)) = (v : R) ^ 2 := by
  induction v with | zero => simp | succ v ih =>
    rw [sum_range_succ, Nat.cast_succ]; linear_combination ih

private lemma sum_range_geom_weight {R : Type*} [CommRing R] (q : R) (v : ℕ) :
    q ^ v + ∑ k ∈ range v, (1 - q) * q ^ k = 1 := by
  induction v with | zero => simp | succ v ih =>
    rw [sum_range_succ, pow_succ]; linear_combination ih

private lemma bernoulli_odd_weight_sum_cast {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {p : ℕ} (hp : 1 ≤ p) (v : ℕ) :
    -(((Polynomial.bernoulli (2 * p + 1)).eval (v : ℚ) / (2 * p + 1 : ℚ) : ℚ) : 𝕜) +
      ∑ k ∈ range v, (k : 𝕜) ^ (2 * p) = 0 := by
  have hsum := Polynomial.sum_range_pow_eq_bernoulli_sub v (2 * p)
  rw [Nat.succ_eq_add_one, bernoulli_eq_zero_of_odd ⟨p, rfl⟩ (by omega), sub_zero] at hsum
  have hdiv : ∑ k ∈ range v, (k : ℚ) ^ (2 * p) =
      (Polynomial.bernoulli (2 * p + 1)).eval (v : ℚ) / ((2 * p : ℕ) + 1 : ℚ) :=
    eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hsum)
  have hq : -((Polynomial.bernoulli (2 * p + 1)).eval (v : ℚ) / (2 * p + 1 : ℚ)) +
      ∑ k ∈ range v, (k : ℚ) ^ (2 * p) = 0 := by rw [hdiv]; push_cast; ring
  simpa only [Rat.cast_add, Rat.cast_neg, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_zero] using congrArg (Rat.cast (K := 𝕜)) hq

private lemma sum_range_ex3_2_1 {R : Type*} [CommRing R] (v : ℕ) :
    (-(v : R) ^ 2 + (v : R) + 1) + ∑ k ∈ range v, (2 * (k : R)) = 1 := by
  linear_combination sum_range_two_mul_add_self (R := R) v

private lemma sum_range_ex3_2_2 {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (v : ℕ) :
    (1 : 𝕜) / ((v : 𝕜) + 1) + ∑ k ∈ range v, (1 : 𝕜) / (((k : 𝕜) + 1) * (k + 2)) = 1 := by
  induction v with | zero => simp | succ v ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h1 : (v : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero v
    have h2 : (v : 𝕜) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (v + 1)
    have hs : (1 : 𝕜) / ((v : 𝕜) + 1 + 1) + 1 / (((v : 𝕜) + 1) * (v + 2)) = 1 / ((v : 𝕜) + 1) := by
      rw [show (v : 𝕜) + 1 + 1 = v + 2 by ring]; field_simp [h1, h2]; ring
    linear_combination ih + hs

private lemma sum_range_ex3_2_4 {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (v : ℕ) :
    (1 - (v : 𝕜) * (v + 3) / (4 * ((v : 𝕜) + 1) * (v + 2))) +
      ∑ k ∈ range v, (1 : 𝕜) / (((k : 𝕜) + 1) * (k + 2) * (k + 3)) = 1 := by
  induction v with | zero => simp | succ v ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h1 : (v : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero v
    have h2 : (v : 𝕜) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (v + 1)
    have h3 : (v : 𝕜) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (v + 2)
    have hs : (1 - ((v : 𝕜) + 1) * (((v : 𝕜) + 1) + 3) /
          (4 * (((v : 𝕜) + 1) + 1) * (((v : 𝕜) + 1) + 2))) +
        1 / (((v : 𝕜) + 1) * (v + 2) * (v + 3)) =
        1 - (v : 𝕜) * (v + 3) / (4 * ((v : 𝕜) + 1) * (v + 2)) := by
      rw [show ((v : 𝕜) + 1) + 1 = v + 2 by ring, show ((v : 𝕜) + 1) + 2 = v + 3 by ring]
      field_simp [h1, h2, h3]; ring
    linear_combination ih + hs

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E]
variable {𝕜 F : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace F] [ContinuousAdd F] [RegularSpace F]

/-- Example 3.1(1) (product form, line 481): `φ(j) = χ(j) = j`. -/
theorem ex3_1_1_prod_int (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ p.1) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ (a ((2 * p.2 + 1) * 2 ^ p.1) * a ((2 * p.2 + 2) * 2 ^ p.1)) ^ p.1)
      (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (multiplicity 2 (m + 1) * (multiplicity 2 (m + 1) + 1) / 2))
      (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_int (fun j ↦ (j : ℤ)) (fun j ↦ (j : ℤ)) a
    (by simpa only [zpow_natCast] using hC) (by simpa only [zpow_natCast] using hD)
  refine ⟨h.1.congr_fun fun _ ↦ by simp only [zpow_natCast, mul_pow], h.2.congr_fun fun m ↦ ?_⟩
  have hid : multiplicity 2 (m + 1) + ∑ k ∈ range (multiplicity 2 (m + 1)), k =
      multiplicity 2 (m + 1) * (multiplicity 2 (m + 1) + 1) / 2 := by
    rw [add_comm, ← sum_range_succ, sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [show (multiplicity 2 (m + 1) : ℤ) + ∑ k ∈ range (multiplicity 2 (m + 1)), (k : ℤ) =
    ((multiplicity 2 (m + 1) * (multiplicity 2 (m + 1) + 1) / 2 : ℕ) : ℤ) by
    simpa only [Nat.cast_add, Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) hid, zpow_natCast]

/-- Example 3.1(1) (additive form, line 485): `φ(j) = χ(j) = j`. -/
theorem ex3_1_1_add (u : ℕ → F) {S₁ S₂ : F}
    (hC : HasSum (fun p : ℕ × ℕ ↦ (p.1 : 𝕜) • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ (p.1 : 𝕜) • u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦
      (p.1 : 𝕜) • (u ((2 * p.2 + 1) * 2 ^ p.1) + u ((2 * p.2 + 2) * 2 ^ p.1))) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦
      ((multiplicity 2 (m + 1) : 𝕜) * (multiplicity 2 (m + 1) + 1) / 2) • u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add (fun j ↦ (j : 𝕜)) (fun j ↦ (j : 𝕜)) u hC hD
  have hid (v : ℕ) : (v : 𝕜) + ∑ k ∈ range v, (k : 𝕜) = (v : 𝕜) * (v + 1) / 2 := by
    induction v with | zero => simp | succ v ih =>
      rw [sum_range_succ, Nat.cast_succ]; linear_combination ih
  exact ⟨h.1.congr_fun fun _ ↦ smul_add _ _ _, h.2.congr_fun fun _ ↦ by rw [hid]⟩

/-- Example 3.1(2) (product form, line 489): `φ(j) = j, χ(j) = 2j`. -/
theorem ex3_1_2_prod_int (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ p.1) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ (2 * p.1)) P₂) :
    HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) * a ((2 * p.2 + 2) * 2 ^ p.1) ^ 2) ^ p.1) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (multiplicity 2 (m + 1) ^ 2)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_int (fun j ↦ (j : ℤ)) (fun j ↦ 2 * (j : ℤ)) a
    (by simpa only [zpow_natCast] using hC)
    (hD.congr_fun fun _ ↦ by rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat])
  exact ⟨h.1.congr_fun fun _ ↦ by
      rw [mul_pow, ← pow_mul, ← zpow_natCast, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat],
    h.2.congr_fun fun _ ↦ by rw [sum_range_two_mul_add_self, ← Nat.cast_pow, zpow_natCast]⟩

/-- Example 3.1(2) (additive form, line 493): `φ(j) = j, χ(j) = 2j`. -/
theorem ex3_1_2_add (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × ℕ ↦ (p.1 : R) • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ (2 * (p.1 : R)) • u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ (p.1 : R) • (u ((2 * p.2 + 1) * 2 ^ p.1) +
      (2 : R) • u ((2 * p.2 + 2) * 2 ^ p.1))) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ ((multiplicity 2 (m + 1) : R) ^ 2) • u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add (fun j ↦ (j : R)) (fun j ↦ 2 * (j : R)) u hC hD
  exact ⟨h.1.congr_fun fun p ↦ by rw [smul_add, smul_smul, mul_comm (p.1 : R) 2],
    h.2.congr_fun fun _ ↦ by rw [sum_range_two_mul_add_self]⟩

/-- Example 3.1(3) (product form, line 497): `φ(j) = χ(j) = 1`. -/
theorem ex3_1_3_prod_int (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1)) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1)) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) * a ((2 * p.2 + 2) * 2 ^ p.1)) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (multiplicity 2 (m + 1) + 1)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_int (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) a
    (by simpa only [zpow_one] using hC) (by simpa only [zpow_one] using hD)
  exact ⟨by simpa only [zpow_one] using h.1, h.2.congr_fun fun _ ↦ by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one, add_comm (1 : ℤ), ← Nat.cast_add_one,
      zpow_natCast]⟩

/-- Example 3.1(3) (additive form, line 501): `φ(j) = χ(j) = 1`. -/
theorem ex3_1_3_add {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    [RegularSpace M] (u : ℕ → M) {S₁ S₂ : M}
    (hC : HasSum (fun p : ℕ × ℕ ↦ u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ u ((2 * p.2 + 1) * 2 ^ p.1) + u ((2 * p.2 + 2) * 2 ^ p.1)) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ (multiplicity 2 (m + 1) + 1) • u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add (R := ℕ) (fun _ ↦ 1) (fun _ ↦ 1) u
    (by simpa only [one_smul] using hC) (by simpa only [one_smul] using hD)
  exact ⟨by simpa only [one_smul] using h.1, h.2.congr_fun fun _ ↦ by simp [add_comm]⟩

/-- Example 3.1(4) (positive-real product form, line 506): `φ(j) = q^j`, `χ(j) = (1 - q) q^j`. -/
theorem ex3_1_4_prod_posReal (q : ℝ) (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ (q ^ p.1)) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((1 - q) * q ^ p.1)) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ (a ((2 * p.2 + 1) * 2 ^ p.1) /
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_posReal (fun j ↦ q ^ j) (fun j ↦ (1 - q) * q ^ j)
    a ha hP₁ hP₂ hC hD
  refine ⟨h.1.congr_fun fun p ↦ ?_,
    h.2.congr_fun fun _ ↦ by rw [sum_range_geom_weight, Real.rpow_one]⟩
  have h1 := ha _ (Nat.mul_pos (Nat.succ_pos (2 * p.2)) (Nat.pow_pos two_pos (n := p.1)))
  have h2 := ha _ (Nat.mul_pos (Nat.succ_pos (2 * p.2 + 1)) (Nat.pow_pos two_pos (n := p.1)))
  rw [Real.div_rpow h1.le (Real.rpow_pos_of_pos h2 _).le, ← Real.rpow_mul h2.le,
    div_eq_mul_inv, ← Real.rpow_neg h2.le, show -((q - 1) * q ^ p.1) = (1 - q) * q ^ p.1 by ring]

/-- Example 3.1(4) (additive form, line 506): `φ(j) = q^j`, `χ(j) = (1 - q) q^j`. -/
theorem ex3_1_4_add (q : R) (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × ℕ ↦ (q ^ p.1) • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ ((1 - q) * q ^ p.1) • u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ (q ^ p.1) • (u ((2 * p.2 + 1) * 2 ^ p.1) -
      (q - 1) • u ((2 * p.2 + 2) * 2 ^ p.1))) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add (fun j ↦ q ^ j) (fun j ↦ (1 - q) * q ^ j) u hC hD
  exact ⟨h.1.congr_fun fun p ↦ by
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul,
        show -(q ^ p.1 * (q - 1)) = (1 - q) * q ^ p.1 by ring],
    h.2.congr_fun fun _ ↦ by rw [sum_range_geom_weight, one_smul]⟩

/-- Example 3.1(4) (`\eqref{TwoJ}`, line 511): `q = 2` (`φ(j) = 2^j`, `χ(j) = -2^j`). -/
theorem ex3_1_4_two_prod_int (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ ((2 : ℤ) ^ p.1)) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ (-((2 : ℤ) ^ p.1))) P₂) :
    HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1)) ^ ((2 : ℤ) ^ p.1)) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_int (fun j ↦ (2 : ℤ) ^ j) (fun j ↦ (1 - 2) * (2 : ℤ) ^ j) a hC
    (hD.congr_fun fun _ ↦ by congr 1; ring)
  exact ⟨h.1.congr_fun fun _ ↦ by rw [div_zpow, div_eq_mul_inv, ← zpow_neg]; congr 2; ring,
    h.2.congr_fun fun _ ↦ by rw [sum_range_geom_weight, zpow_one]⟩

/-- Example 3.1(5) (Bernoulli product identity, line 520, `p ≥ 1`). -/
theorem ex3_1_5_bernoulli_prod_posReal {p : ℕ} (hp : 1 ≤ p) (a : ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun q : ℕ × ℕ ↦ a ((2 * q.2 + 1) * 2 ^ q.1) ^
        (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ)) P₁)
    (hD : HasProd (fun q : ℕ × ℕ ↦ a ((2 * q.2 + 2) * 2 ^ q.1) ^ ((q.1 : ℝ) ^ (2 * p))) P₂) :
    P₁ = P₂ := by
  have hC' := (hC.inv₀ hP₁.ne').congr_fun fun _ ↦
    Real.rpow_neg (ha _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))).le _
  have h := (prop3_1_baseTwo_prod_posReal
    (fun j ↦ -(((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : ℝ))
    (fun j ↦ (j : ℝ) ^ (2 * p)) a ha (inv_pos.mpr hP₁) hP₂ hC' hD).2
  have h1 : HasProd (fun _ : ℕ ↦ (1 : ℝ)) (P₁⁻¹ * P₂) :=
    h.congr_fun fun _ ↦ by rw [bernoulli_odd_weight_sum_cast hp, Real.rpow_zero]
  exact (inv_mul_eq_one₀ hP₁.ne').mp (h1.unique hasProd_one)

/-- Example 3.1(5) (`\eqref{Bcase}`, line 524, `p ≥ 1`). -/
theorem ex3_1_5_bernoulli_add {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [T2Space E'] {p : ℕ} (hp : 1 ≤ p)
    (u : ℕ → E') {S₁ S₂ : E'}
    (hC : HasSum (fun q : ℕ × ℕ ↦ (((Polynomial.bernoulli (2 * p + 1)).eval (q.1 : ℚ) /
      (2 * p + 1 : ℚ) : ℚ) : 𝕜) • u ((2 * q.2 + 1) * 2 ^ q.1)) S₁)
    (hD : HasSum (fun q : ℕ × ℕ ↦ ((q.1 : 𝕜) ^ (2 * p)) • u ((2 * q.2 + 2) * 2 ^ q.1)) S₂) :
    S₁ = S₂ := by
  have h := (prop3_1_baseTwo_add
    (fun j ↦ -(((Polynomial.bernoulli (2 * p + 1)).eval (j : ℚ) / (2 * p + 1 : ℚ) : ℚ) : 𝕜))
    (fun j ↦ (j : 𝕜) ^ (2 * p)) u (by simpa only [neg_smul] using hC.neg) hD).2
  have h0 : HasSum (fun _ : ℕ ↦ (0 : E')) (-S₁ + S₂) :=
    h.congr_fun fun _ ↦ by rw [bernoulli_odd_weight_sum_cast hp, zero_smul]
  exact neg_add_eq_zero.mp (h0.unique hasSum_zero)

/-- Example 3.2(1) (`\eqref{Ex312}`, line 536): `φ(j) = -j^2 + j + 1`, `χ(j) = 2j`. -/
theorem ex3_2_1_prod_int (a : ℕ → G) {P₁ P₂ : G}
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ (-(p.1 : ℤ) ^ 2 + p.1 + 1)) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ (2 * (p.1 : ℤ))) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ (-(p.1 : ℤ) ^ 2 + p.1 + 1) *
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ (2 * (p.1 : ℤ))) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_int (fun j ↦ -(j : ℤ) ^ 2 + j + 1) (fun j ↦ 2 * (j : ℤ)) a hC hD
  exact ⟨h.1, h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_1, zpow_one]⟩

/-- Example 3.2(1) (`\eqref{Ex312a}`, line 541): additive form. -/
theorem ex3_2_1_add (u : ℕ → E) {S₁ S₂ : E}
    (hC : HasSum (fun p : ℕ × ℕ ↦ (-(p.1 : R) ^ 2 + p.1 + 1) • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ (2 * (p.1 : R)) • u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ (-(p.1 : R) ^ 2 + p.1 + 1) • u ((2 * p.2 + 1) * 2 ^ p.1) +
      (2 * (p.1 : R)) • u ((2 * p.2 + 2) * 2 ^ p.1)) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add (fun j ↦ -(j : R) ^ 2 + j + 1) (fun j ↦ 2 * (j : R)) u hC hD
  exact ⟨h.1, h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_1, one_smul]⟩

/-- Example 3.2(2) (`\eqref{eq:1/(k+1)}`, line 548): `φ(j) = 1/(j+1)`, `χ(j) = 1/((j+1)(j+2))`. -/
theorem ex3_2_2_prod_posReal (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ ((1 : ℝ) / (p.1 + 1))) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((1 : ℝ) / (((p.1 : ℝ) + 1) * (p.1 + 2)))) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ ((1 : ℝ) / (p.1 + 1)) *
      a ((2 * p.2 + 2) * 2 ^ p.1) ^ ((1 : ℝ) / (((p.1 : ℝ) + 1) * (p.1 + 2)))) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_posReal (fun j ↦ 1 / ((j : ℝ) + 1))
    (fun j ↦ 1 / (((j : ℝ) + 1) * (j + 2))) a ha hP₁ hP₂ hC hD
  exact ⟨h.1, h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_2, Real.rpow_one]⟩

/-- Example 3.2(2) (`\eqref{eq:1/(k+1)B}`, line 552): additive form. -/
theorem ex3_2_2_add (u : ℕ → F) {S₁ S₂ : F}
    (hC : HasSum (fun p : ℕ × ℕ ↦ ((1 : 𝕜) / ((p.1 : 𝕜) + 1)) • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦
      ((1 : 𝕜) / (((p.1 : 𝕜) + 1) * (p.1 + 2))) • u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ ((1 : 𝕜) / ((p.1 : 𝕜) + 1)) • u ((2 * p.2 + 1) * 2 ^ p.1) +
      ((1 : 𝕜) / (((p.1 : 𝕜) + 1) * (p.1 + 2))) • u ((2 * p.2 + 2) * 2 ^ p.1)) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add (fun j ↦ (1 : 𝕜) / (j + 1))
    (fun j ↦ (1 : 𝕜) / (((j : 𝕜) + 1) * (j + 2))) u hC hD
  exact ⟨h.1, h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_2, one_smul]⟩

/-- Example 3.2(3) (base-$3$ product form, line 557). -/
theorem ex3_2_3_baseThree_prod_posReal (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P₁ P₂ P₃ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hP₃ : 0 < P₃)
    (hC₁ : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 1) * 3 ^ p.1) ^ ((1 : ℝ) / (p.1 + 1))) P₁)
    (hC₂ : HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 2) * 3 ^ p.1) ^ ((1 : ℝ) / (p.1 + 1))) P₂)
    (hD : HasProd (fun p : ℕ × ℕ ↦
      a ((3 * p.2 + 3) * 3 ^ p.1) ^ ((1 : ℝ) / (((p.1 : ℝ) + 1) * (p.1 + 2)))) P₃) :
    HasProd (fun p : ℕ × ℕ ↦ a ((3 * p.2 + 2) * 3 ^ p.1) ^ ((1 : ℝ) / (p.1 + 1)) *
      a ((3 * p.2 + 1) * 3 ^ p.1) ^ ((1 : ℝ) / (p.1 + 1)) *
      a ((3 * p.2 + 3) * 3 ^ p.1) ^ ((1 : ℝ) / (((p.1 : ℝ) + 1) * (p.1 + 2)))) (P₁ * P₂ * P₃) ∧
    HasProd (fun m : ℕ ↦ a (m + 1)) (P₁ * P₂ * P₃) := by
  have h := prop3_1_baseThree_prod_posReal (fun j ↦ 1 / ((j : ℝ) + 1))
    (fun j ↦ 1 / (((j : ℝ) + 1) * (j + 2))) a ha hP₁ hP₂ hP₃ hC₁ hC₂ hD
  exact ⟨h.1.congr_fun fun p ↦ by rw [mul_comm (a ((3 * p.2 + 1) * 3 ^ p.1) ^ _)],
    h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_2, Real.rpow_one]⟩

/-- Example 3.2(3) (base-$3$ additive form, line 561). -/
theorem ex3_2_3_baseThree_add (u : ℕ → F) {S₁ S₂ S₃ : F}
    (hC₁ : HasSum (fun p : ℕ × ℕ ↦ ((1 : 𝕜) / ((p.1 : 𝕜) + 1)) • u ((3 * p.2 + 1) * 3 ^ p.1)) S₁)
    (hC₂ : HasSum (fun p : ℕ × ℕ ↦ ((1 : 𝕜) / ((p.1 : 𝕜) + 1)) • u ((3 * p.2 + 2) * 3 ^ p.1)) S₂)
    (hD : HasSum (fun p : ℕ × ℕ ↦
      ((1 : 𝕜) / (((p.1 : 𝕜) + 1) * (p.1 + 2))) • u ((3 * p.2 + 3) * 3 ^ p.1)) S₃) :
    HasSum (fun p : ℕ × ℕ ↦ ((1 : 𝕜) / ((p.1 : 𝕜) + 1)) • u ((3 * p.2 + 2) * 3 ^ p.1) +
      ((1 : 𝕜) / ((p.1 : 𝕜) + 1)) • u ((3 * p.2 + 1) * 3 ^ p.1) +
      ((1 : 𝕜) / (((p.1 : 𝕜) + 1) * (p.1 + 2))) • u ((3 * p.2 + 3) * 3 ^ p.1)) (S₁ + S₂ + S₃) ∧
    HasSum (fun m : ℕ ↦ u (m + 1)) (S₁ + S₂ + S₃) := by
  have h := prop3_1_baseThree_add (fun j ↦ (1 : 𝕜) / (j + 1))
    (fun j ↦ (1 : 𝕜) / (((j : 𝕜) + 1) * (j + 2))) u hC₁ hC₂ hD
  exact ⟨h.1.congr_fun fun p ↦ by rw [add_comm (((1 : 𝕜) / _) • u ((3 * p.2 + 1) * 3 ^ p.1))],
    h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_2, one_smul]⟩

/-- Example 3.2(4) (product form, line 567). -/
theorem ex3_2_4_prod_posReal (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hC : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^
        (1 - (p.1 : ℝ) * (p.1 + 3) / (4 * ((p.1 : ℝ) + 1) * (p.1 + 2)))) P₁)
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^
        ((1 : ℝ) / (((p.1 : ℝ) + 1) * (p.1 + 2) * (p.1 + 3)))) P₂) :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^
        (1 - (p.1 : ℝ) * (p.1 + 3) / (4 * ((p.1 : ℝ) + 1) * (p.1 + 2))) *
      a ((2 * p.2 + 2) * 2 ^ p.1) ^
        ((1 : ℝ) / (((p.1 : ℝ) + 1) * (p.1 + 2) * (p.1 + 3)))) (P₁ * P₂) ∧
    HasProd (fun m : ℕ ↦ a (m + 1)) (P₁ * P₂) := by
  have h := prop3_1_baseTwo_prod_posReal
    (fun j ↦ 1 - (j : ℝ) * (j + 3) / (4 * ((j : ℝ) + 1) * (j + 2)))
    (fun j ↦ 1 / (((j : ℝ) + 1) * (j + 2) * (j + 3))) a ha hP₁ hP₂ hC hD
  exact ⟨h.1, h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_4, Real.rpow_one]⟩

/-- Example 3.2(4) (additive form, line 571). -/
theorem ex3_2_4_add (u : ℕ → F) {S₁ S₂ : F}
    (hC : HasSum (fun p : ℕ × ℕ ↦ (1 - (p.1 : 𝕜) * (p.1 + 3) /
      (4 * ((p.1 : 𝕜) + 1) * (p.1 + 2))) • u ((2 * p.2 + 1) * 2 ^ p.1)) S₁)
    (hD : HasSum (fun p : ℕ × ℕ ↦ ((1 : 𝕜) / (((p.1 : 𝕜) + 1) * (p.1 + 2) * (p.1 + 3))) •
      u ((2 * p.2 + 2) * 2 ^ p.1)) S₂) :
    HasSum (fun p : ℕ × ℕ ↦ (1 - (p.1 : 𝕜) * (p.1 + 3) / (4 * ((p.1 : 𝕜) + 1) * (p.1 + 2))) •
      u ((2 * p.2 + 1) * 2 ^ p.1) + ((1 : 𝕜) / (((p.1 : 𝕜) + 1) * (p.1 + 2) * (p.1 + 3))) •
      u ((2 * p.2 + 2) * 2 ^ p.1)) (S₁ + S₂) ∧
    HasSum (fun m : ℕ ↦ u (m + 1)) (S₁ + S₂) := by
  have h := prop3_1_baseTwo_add
    (fun j ↦ (1 : 𝕜) - (j : 𝕜) * (j + 3) / (4 * ((j : 𝕜) + 1) * (j + 2)))
    (fun j ↦ (1 : 𝕜) / (((j : 𝕜) + 1) * (j + 2) * (j + 3))) u hC hD
  exact ⟨h.1, h.2.congr_fun fun _ ↦ by rw [sum_range_ex3_2_4, one_smul]⟩

end Examples

/-! ### Remark 3.1: `χ = 0`/`φ = 0`, Generating Functions, and Valuation Dirichlet Series -/

section Remark3_1

/-- Remark 3.1 (`χ = 0`, base-$2$ product equivalence, line 593). -/
theorem rem3_1_chiZero_baseTwo_prod_int {M : Type*} [CommGroup M] [TopologicalSpace M]
    (φ : ℕ → ℤ) (a : ℕ → M) {P : M} :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ φ p.1) P ↔
    HasProd (fun m : ℕ ↦ a (m + 1) ^ φ (multiplicity 2 (m + 1))) P := by
  rw [← baseTwoIndexEquiv.hasProd_iff]
  have hf : (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1) ^ φ p.1) =
      (fun m : ℕ ↦ a (m + 1) ^ φ (multiplicity 2 (m + 1))) ∘ baseTwoIndexEquiv := funext fun p ↦ by
    dsimp only [Function.comp_def]; rw [(baseTwoIndexEquiv_spec p).2, (baseTwoIndexEquiv_spec p).1]
  rw [hf]

/-- Remark 3.1 (`χ = 0`, base-$2$ additive equivalence, line 597). -/
theorem rem3_1_chiZero_baseTwo_add {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] (φ : ℕ → R) (u : ℕ → E) {S : E} :
    HasSum (fun p : ℕ × ℕ ↦ φ p.1 • u ((2 * p.2 + 1) * 2 ^ p.1)) S ↔
    HasSum (fun m : ℕ ↦ φ (multiplicity 2 (m + 1)) • u (m + 1)) S := by
  rw [← baseTwoIndexEquiv.hasSum_iff]
  have hf : (fun p : ℕ × ℕ ↦ φ p.1 • u ((2 * p.2 + 1) * 2 ^ p.1)) =
      (fun m : ℕ ↦ φ (multiplicity 2 (m + 1)) • u (m + 1)) ∘ baseTwoIndexEquiv := funext fun p ↦ by
    dsimp only [Function.comp_def]; rw [(baseTwoIndexEquiv_spec p).2, (baseTwoIndexEquiv_spec p).1]
  rw [hf]

section ChiPhiZero

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [TopologicalSpace E] [ContinuousAdd E] [RegularSpace E]

/-- Remark 3.1 (`χ = 0`, base `b ≥ 2` group product, line 585). -/
theorem rem3_1_chiZero_prod_int {b : ℕ} (hb : 2 ≤ b) (φ : ℕ → ℤ) (a : ℕ → G) {P : G}
    (hC : HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1) ^ φ p.1) P) :
    HasProd (fun p : ℕ × ℕ ↦ ∏ k ∈ Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ φ p.1) P ∧
    HasProd (fun m : ℕ ↦ a (m + 1) ^ φ (multiplicity b (m + 1))) P := by
  have h := prop3_1_prod_int hb φ (fun _ ↦ 0) a hC (by simpa only [zpow_zero] using hasProd_one)
  rw [mul_one] at h; simpa only [zpow_zero, mul_one, sum_const_zero, add_zero] using h

/-- Remark 3.1 (`χ = 0`, base `b ≥ 2` additive form, line 589). -/
theorem rem3_1_chiZero_add {b : ℕ} (hb : 2 ≤ b) (φ : ℕ → R) (u : ℕ → E) {S : E}
    (hC : HasSum (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ p.1 • u ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)) S) :
    HasSum (fun p : ℕ × ℕ ↦ φ p.1 • ∑ k ∈ Ico 1 b, u ((b * (p.2 + 1) - k) * b ^ p.1)) S ∧
    HasSum (fun m : ℕ ↦ φ (multiplicity b (m + 1)) • u (m + 1)) S := by
  have h := prop3_1_add hb φ (fun _ ↦ 0) u hC (by simpa only [zero_smul] using hasSum_zero)
  rw [add_zero] at h; simpa only [zero_smul, add_zero, sum_const_zero, smul_sum] using h

/-- Remark 3.1 (`φ = 0`, base `b ≥ 2` group product, line 651). -/
theorem rem3_1_phiZero_prod_int {b : ℕ} (hb : 2 ≤ b) (χ : ℕ → ℤ) (a : ℕ → G) {P : G}
    (hD : HasProd (fun p : ℕ × ℕ ↦ a (b * (p.2 + 1) * b ^ p.1) ^ χ p.1) P) :
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (∑ k ∈ range (multiplicity b (m + 1)), χ k)) P := by
  have h := (prop3_1_prod_int hb (fun _ ↦ 0) χ a (by simpa only [zpow_zero] using hasProd_one) hD).2
  rw [one_mul] at h; simpa only [zero_add] using h

/-- Remark 3.1 (`φ = 0`, base `b ≥ 2` additive form, line 655). -/
theorem rem3_1_phiZero_add {b : ℕ} (hb : 2 ≤ b) (χ : ℕ → R) (u : ℕ → E) {S : E}
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u (b * (p.2 + 1) * b ^ p.1)) S) :
    HasSum (fun m : ℕ ↦ (∑ k ∈ range (multiplicity b (m + 1)), χ k) • u (m + 1)) S := by
  have h := (prop3_1_add hb (fun _ ↦ 0) χ u (by simpa only [zero_smul] using hasSum_zero) hD).2
  rw [zero_add] at h; simpa only [zero_add] using h

/-- Remark 3.1 (`φ = 0`, base-$2$ group product, line 662). -/
theorem rem3_1_phiZero_baseTwo_prod_int (χ : ℕ → ℤ) (a : ℕ → G) {P : G}
    (hD : HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 2) * 2 ^ p.1) ^ χ p.1) P) :
    HasProd (fun m : ℕ ↦ a (m + 1) ^ (∑ k ∈ range (multiplicity 2 (m + 1)), χ k)) P :=
  rem3_1_phiZero_prod_int (b := 2) (by decide) χ a hD

/-- Remark 3.1 (`φ = 0`, base-$2$ additive form, line 666). -/
theorem rem3_1_phiZero_baseTwo_add (χ : ℕ → R) (u : ℕ → E) {S : E}
    (hD : HasSum (fun p : ℕ × ℕ ↦ χ p.1 • u ((2 * p.2 + 2) * 2 ^ p.1)) S) :
    HasSum (fun m : ℕ ↦ (∑ k ∈ range (multiplicity 2 (m + 1)), χ k) • u (m + 1)) S :=
  rem3_1_phiZero_add (b := 2) (by decide) χ u hD

end ChiPhiZero

/-- Remark 3.1 (generating function for `φ(ν₂(m))`, line 605). -/
theorem rem3_1_generatingFunction {𝕜 : Type*} [NormedField 𝕜]
    (φ : ℕ → 𝕜) {t : 𝕜} (ht : ‖t‖ < 1)
    (hsum : Summable (fun m : ℕ ↦ φ (multiplicity 2 (m + 1)) * t ^ (m + 1))) :
    ∑' j : ℕ, φ j * (t ^ (2 ^ j) / (1 - t ^ (2 ^ (j + 1)))) =
      ∑' m : ℕ, φ (multiplicity 2 (m + 1)) * t ^ (m + 1) := by
  have h2d : HasSum (fun p : ℕ × ℕ ↦ φ p.1 * t ^ ((2 * p.2 + 1) * 2 ^ p.1))
      (∑' m : ℕ, φ (multiplicity 2 (m + 1)) * t ^ (m + 1)) :=
    (rem3_1_chiZero_baseTwo_add (R := 𝕜) (E := 𝕜) φ (fun m ↦ t ^ m)).mpr hsum.hasSum
  refine (h2d.prod_fiberwise fun j ↦ ?_).tsum_eq
  have hnorm : ‖t ^ (2 ^ (j + 1))‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (Nat.pow_pos two_pos).ne'
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (φ j * t ^ (2 ^ j))
  rw [mul_assoc, ← div_eq_mul_inv] at hgeom
  exact hgeom.congr_fun fun n ↦ by
    rw [mul_assoc, ← pow_mul, ← pow_add,
      show 2 ^ j + 2 ^ (j + 1) * n = (2 * n + 1) * 2 ^ j by rw [pow_succ']; ring]

private lemma two_cpow_ne_zero (s : ℂ) : (2 : ℂ) ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]; exact Complex.exp_ne_zero _

private lemma norm_two_cpow (s : ℂ) : ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ s.re := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) s

private lemma nat_mul_cpow (a b : ℕ) (s : ℂ) :
    ((a * b : ℕ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

private lemma two_cpow_mul_nat (s : ℂ) (j : ℕ) :
    ((2 ^ j : ℕ) : ℂ) ^ s = (2 : ℂ) ^ (s * j) ∧ ((2 : ℂ) ^ s) ^ j = (2 : ℂ) ^ (s * j) := by
  have h2 (k : ℕ) : ((2 : ℂ) ^ s) ^ k = (2 : ℂ) ^ (s * k) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      ← Complex.exp_nat_mul]; congr 1; ring
  refine ⟨?_, h2 j⟩
  induction j with | zero => simp | succ j ih =>
    rw [pow_succ, nat_mul_cpow, ih, Nat.cast_ofNat, ← h2 j, ← pow_succ, h2]

private lemma four_cpow_eq_two_cpow_sq (s : ℂ) : (4 : ℂ) ^ s = ((2 : ℂ) ^ s) ^ 2 := by
  have h := nat_mul_cpow 2 2 s; norm_num at h; rw [sq, h]

private lemma summable_norm_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ ↦ ‖(1 : ℂ) / (m + 1 : ℂ) ^ s‖) :=
  ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs).norm).congr fun _ ↦ by
    push_cast; rfl

private lemma hasSum_odd_one_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (1 : ℂ) / (2 * n + 1 : ℂ) ^ s) ((1 - (2 : ℂ) ^ (-s)) * riemannZeta s) ∧
    Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (2 * n + 1 : ℂ) ^ s‖) := by
  have hzeta : HasSum (fun m : ℕ ↦ (1 : ℂ) / (m + 1 : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact (summable_norm_one_div_nat_add_one_cpow hs).of_norm.hasSum
  have hodd_norm : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (2 * n + 1 : ℂ) ^ s‖) :=
    ((summable_norm_one_div_nat_add_one_cpow hs).comp_injective
      (fun _ _ h ↦ by dsimp only at h; omega : Function.Injective (fun n : ℕ ↦ 2 * n))).congr
      fun _ ↦ by dsimp only [Function.comp_def]; push_cast; rfl
  have heven : HasSum (fun n : ℕ ↦ (1 : ℂ) / (2 * (n + 1) : ℂ) ^ s)
      ((2 : ℂ) ^ (-s) * riemannZeta s) :=
    (hzeta.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun n ↦ by
      have hmul := nat_mul_cpow 2 (n + 1) s; push_cast at hmul; rw [hmul, Complex.cpow_neg]; ring
  have hsplit : HasSum (fun m : ℕ ↦ (1 : ℂ) / (m + 1 : ℂ) ^ s)
      ((∑' n : ℕ, (1 : ℂ) / (2 * n + 1 : ℂ) ^ s) + (2 : ℂ) ^ (-s) * riemannZeta s) := by
    rw [← evenOddEquiv.hasSum_iff]
    refine HasSum.sum (hodd_norm.of_norm.hasSum.congr_fun fun _ ↦ ?_) (heven.congr_fun fun _ ↦ ?_)
    · change 1 / ((2 * _ : ℕ) + 1 : ℂ) ^ s = _; push_cast; rfl
    · change 1 / ((2 * _ + 1 : ℕ) + 1 : ℂ) ^ s = _; congr 2; push_cast; ring
  have heq : ∑' n : ℕ, (1 : ℂ) / (2 * n + 1 : ℂ) ^ s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    linear_combination hsplit.unique hzeta
  exact ⟨heq ▸ hodd_norm.of_norm.hasSum, hodd_norm⟩

private lemma hasSum_dirichletSeries (φ : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re)
    (hφ : Summable (fun j : ℕ ↦ ‖φ j / (2 : ℂ) ^ (s * j)‖)) :
    HasSum (fun m : ℕ ↦ φ (multiplicity 2 (m + 1)) / (m + 1 : ℂ) ^ s)
      ((1 - (2 : ℂ) ^ (-s)) * riemannZeta s * ∑' j : ℕ, φ j / (2 : ℂ) ^ (s * j)) := by
  obtain ⟨hodd, hodd_norm⟩ := hasSum_odd_one_div_cpow hs
  have hprod := tsum_mul_tsum_of_summable_norm hφ hodd_norm; rw [hodd.tsum_eq] at hprod
  have h2d : HasSum (fun p : ℕ × ℕ ↦ φ p.1 / (((2 * p.2 + 1) * 2 ^ p.1 : ℕ) : ℂ) ^ s)
      ((1 - (2 : ℂ) ^ (-s)) * riemannZeta s * ∑' j : ℕ, φ j / (2 : ℂ) ^ (s * j)) := by
    rw [mul_comm, hprod]
    exact (summable_mul_of_summable_norm hφ hodd_norm).hasSum.congr_fun fun p ↦ by
      rw [nat_mul_cpow (2 * p.2 + 1) (2 ^ p.1) s, (two_cpow_mul_nat s p.1).1]; push_cast; ring
  exact ((rem3_1_chiZero_baseTwo_add (R := ℂ) (E := ℂ) φ (fun m ↦ 1 / (m : ℂ) ^ s)).mp
    (h2d.congr_fun fun _ ↦ by simp only [smul_eq_mul, mul_one_div])).congr_fun fun _ ↦ by
      simp only [smul_eq_mul, mul_one_div, Nat.cast_add, Nat.cast_one]

/-- Remark 3.1 (Dirichlet series for `φ(ν₂(m))`, line 610). -/
theorem rem3_1_dirichletSeries (φ : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re)
    (hφ : Summable (fun j : ℕ ↦ ‖φ j / (2 : ℂ) ^ (s * j)‖)) :
    (1 - (2 : ℂ) ^ (-s)) * riemannZeta s * ∑' j : ℕ, φ j / (2 : ℂ) ^ (s * j) =
      ∑' m : ℕ, φ (multiplicity 2 (m + 1)) / (m + 1 : ℂ) ^ s :=
  (hasSum_dirichletSeries φ hs hφ).tsum_eq.symm

private lemma hasSum_dirichletSeries_geom {s t : ℂ} (hs : 1 < s.re) (ht : ‖t‖ < ‖(2 : ℂ) ^ s‖) :
    HasSum (fun m : ℕ ↦ t ^ multiplicity 2 (m + 1) / (m + 1 : ℂ) ^ s)
      ((((2 : ℂ) ^ s - 1) / ((2 : ℂ) ^ s - t)) * riemannZeta s) := by
  have h2s := two_cpow_ne_zero s
  have hlt : ‖t / (2 : ℂ) ^ s‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.mpr h2s)]
  have hφ : Summable (fun j : ℕ ↦ ‖t ^ j / (2 : ℂ) ^ (s * j)‖) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hlt).congr fun j ↦ by
      rw [← (two_cpow_mul_nat s j).2, ← div_pow, norm_pow]
  have hdir := hasSum_dirichletSeries (fun j ↦ t ^ j) hs hφ
  have hsub : (2 : ℂ) ^ s - t ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl _ (h ▸ ht)
  have h1 : 1 - t / (2 : ℂ) ^ s ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hlt)
  rw [show ∑' j : ℕ, t ^ j / (2 : ℂ) ^ (s * j) = (1 - t / (2 : ℂ) ^ s)⁻¹ by
      rw [← (hasSum_geometric_of_norm_lt_one hlt).tsum_eq]
      exact tsum_congr fun j ↦ by rw [← (two_cpow_mul_nat s j).2, ← div_pow],
    show (1 - (2 : ℂ) ^ (-s)) * riemannZeta s * (1 - t / (2 : ℂ) ^ s)⁻¹ =
      (((2 : ℂ) ^ s - 1) / ((2 : ℂ) ^ s - t)) * riemannZeta s by
    rw [Complex.cpow_neg]; field_simp [h2s, hsub, h1]] at hdir
  exact hdir

/-- Remark 3.1 (geometric valuation Dirichlet series, lines 674–678). -/
theorem rem3_1_dirichletSeries_geom {s t : ℂ} (hs : 1 < s.re) (ht : ‖t‖ < ‖(2 : ℂ) ^ s‖) :
    ∑' m : ℕ, t ^ multiplicity 2 (m + 1) / (m + 1 : ℂ) ^ s =
      (((2 : ℂ) ^ s - 1) / ((2 : ℂ) ^ s - t)) * riemannZeta s :=
  (hasSum_dirichletSeries_geom hs ht).tsum_eq

private lemma exp_two_pi_props (x : ℝ) {s : ℂ} (hs : 1 < s.re) :
    ‖Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖ < ‖(2 : ℂ) ^ s‖ ∧
    ‖Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)‖ < ‖(2 : ℂ) ^ s‖ ∧
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) = 1 ∧
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) = 2 * Complex.cos (2 * Real.pi * x) ∧
    2 * Complex.cos (2 * Real.pi * x) * (2 : ℂ) ^ s - ((2 : ℂ) ^ s) ^ 2 - 1 ≠ 0 := by
  set w := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  set w' := Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)
  have h1lt : (1 : ℝ) < ‖(2 : ℂ) ^ s‖ := by
    rw [norm_two_cpow]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hw : ‖w‖ < ‖(2 : ℂ) ^ s‖ := (Complex.norm_exp_ofReal_mul_I _).trans_lt h1lt
  have hw' : ‖w'‖ < ‖(2 : ℂ) ^ s‖ := (Complex.norm_exp_ofReal_mul_I _).trans_lt h1lt
  have hww' : w * w' = 1 := by
    simp only [w, w', ← Complex.exp_add]
    rw [show (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero]
  have hcos : w + w' = 2 * Complex.cos (2 * Real.pi * x) := by
    rw [Complex.cos, show w = Complex.exp (2 * Real.pi * x * Complex.I) by
        dsimp only [w]; congr 1; push_cast; ring,
      show w' = Complex.exp (-(2 * Real.pi * x) * Complex.I) by
        dsimp only [w']; congr 1; push_cast; ring]; ring
  have hsw : (2 : ℂ) ^ s - w ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl _ (h ▸ hw)
  have hsw' : (2 : ℂ) ^ s - w' ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl _ (h ▸ hw')
  refine ⟨hw, hw', hww', hcos, ?_⟩
  rw [show 2 * Complex.cos (2 * Real.pi * x) * (2 : ℂ) ^ s - ((2 : ℂ) ^ s) ^ 2 - 1 =
      -(((2 : ℂ) ^ s - w) * ((2 : ℂ) ^ s - w')) by linear_combination -((2 : ℂ) ^ s) * hcos + hww']
  exact neg_ne_zero.mpr (mul_ne_zero hsw hsw')

private lemma hasSum_dirichletSeries_cos (x : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ Complex.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℂ)) /
        (m + 1 : ℂ) ^ s)
      (((2 : ℂ) ^ s - 1) / (2 : ℂ) ^ (s + 1) *
        ((Complex.cos (2 * Real.pi * x) - (2 : ℂ) ^ s) /
          (Complex.cos (2 * Real.pi * x) - ((2 : ℂ) ^ s + (2 : ℂ) ^ (-s)) / 2)) *
        riemannZeta s) := by
  obtain ⟨hw, hw', hww', hcos, hD⟩ := exp_two_pi_props x hs
  set w := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  set w' := Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)
  have havg := ((hasSum_dirichletSeries_geom hs hw).add
    (hasSum_dirichletSeries_geom hs hw')).div_const (2 : ℂ)
  set A : ℂ := (2 : ℂ) ^ s; set C : ℂ := Complex.cos (2 * Real.pi * x)
  set D : ℂ := 2 * C * A - A ^ 2 - 1; have hA : A ≠ 0 := two_cpow_ne_zero s
  have hsw : A - w ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl _ (h ▸ hw)
  have hsw' : A - w' ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl _ (h ▸ hw')
  have hpair : (A - 1) / (A - w) + (A - 1) / (A - w') = (A - 1) * (2 * A - 2 * C) / (-D) := by
    rw [show -D = (A - w) * (A - w') by dsimp only [D]; linear_combination A * hcos - hww',
      ← hcos]; field_simp [hsw, hsw']; ring
  rw [show (((A - 1) / (A - w) * riemannZeta s + (A - 1) / (A - w') * riemannZeta s) / 2) =
      (A - 1) / (2 : ℂ) ^ (s + 1) * ((C - A) / (C - (A + (2 : ℂ) ^ (-s)) / 2)) * riemannZeta s by
    rw [← add_mul, hpair, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one, Complex.cpow_neg,
      show C - (A + A⁻¹) / 2 = D / (2 * A) by dsimp only [D]; field_simp [hA]; ring,
      div_div_eq_mul_div]; field_simp [hA, hD, neg_ne_zero.mpr hD]; ring] at havg
  refine havg.congr_fun fun m ↦ ?_
  rw [← add_div, div_div, mul_comm ((m + 1 : ℂ) ^ s) 2, ← div_div]
  congr 1; dsimp only [w, w']; rw [Complex.cos]; simp only [← Complex.exp_nat_mul]
  congr 1; congr 1 <;> (congr 1; push_cast; ring)

/-- Remark 3.1 (`\eqref{cos}`, lines 616–628, complex form). -/
theorem rem3_1_dirichletSeries_cos_complex (x : ℝ) {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, Complex.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℂ)) / (m + 1 : ℂ) ^ s =
      ((2 : ℂ) ^ s - 1) / (2 : ℂ) ^ (s + 1) *
        ((Complex.cos (2 * Real.pi * x) - (2 : ℂ) ^ s) /
          (Complex.cos (2 * Real.pi * x) - ((2 : ℂ) ^ s + (2 : ℂ) ^ (-s)) / 2)) *
        riemannZeta s :=
  (hasSum_dirichletSeries_cos x hs).tsum_eq

/-- Remark 3.1 (`\eqref{cos}`, lines 616–628, real form). -/
theorem rem3_1_dirichletSeries_cos_real (x : ℝ) {s : ℝ} (hs : 1 < s) :
    ∑' m : ℕ, Real.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℝ)) / (m + 1 : ℝ) ^ s =
      ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ (s + 1) *
        ((Real.cos (2 * Real.pi * x) - (2 : ℝ) ^ s) /
          (Real.cos (2 * Real.pi * x) - ((2 : ℝ) ^ s + (2 : ℝ) ^ (-s)) / 2)) *
        (riemannZeta (s : ℂ)).re := by
  have hR := hasSum_re (hasSum_dirichletSeries_cos x (by simpa using hs : 1 < (s : ℂ).re))
  have h2r (r : ℝ) : (2 : ℂ) ^ (r : ℂ) = (((2 : ℝ) ^ r : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) r).symm
  rw [show ((2 : ℂ) ^ (s : ℂ) - 1) / (2 : ℂ) ^ ((s : ℂ) + 1) *
        ((Complex.cos (2 * Real.pi * x) - (2 : ℂ) ^ (s : ℂ)) /
          (Complex.cos (2 * Real.pi * x) - ((2 : ℂ) ^ (s : ℂ) + (2 : ℂ) ^ (-(s : ℂ))) / 2)) =
      ((((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ (s + 1) *
        ((Real.cos (2 * Real.pi * x) - (2 : ℝ) ^ s) /
          (Real.cos (2 * Real.pi * x) - ((2 : ℝ) ^ s + (2 : ℝ) ^ (-s)) / 2)) : ℝ) : ℂ) by
      rw [show (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) by push_cast; rfl,
        show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; rfl, h2r s, h2r (s + 1), h2r (-s)]
      push_cast; rfl,
    Complex.re_ofReal_mul] at hR
  exact (hR.congr_fun fun m ↦ by
    rw [show Complex.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℂ)) =
        ((Real.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℝ)) : ℝ) : ℂ) by
          rw [Complex.ofReal_cos]; push_cast; rfl,
      show (m + 1 : ℂ) ^ (s : ℂ) = (((m + 1 : ℝ) ^ s : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl,
      ← Complex.ofReal_div, Complex.ofReal_re]).tsum_eq

/-- Remark 3.1 (`x = 1/4`, line 632). -/
theorem rem3_1_dirichletSeries_quarter {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, Complex.cos (Real.pi / 2 * (multiplicity 2 (m + 1) : ℂ)) / (m + 1 : ℂ) ^ s =
      (((4 : ℂ) ^ s - (2 : ℂ) ^ s) / ((4 : ℂ) ^ s + 1)) * riemannZeta s := by
  have h2s := two_cpow_ne_zero s
  have hcos : Complex.cos (2 * Real.pi * ((1 / 4 : ℝ) : ℂ)) = 0 := by
    rw [show 2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
      Complex.cos_pi_div_two]
  have h4ne : ((2 : ℂ) ^ s) ^ 2 + 1 ≠ 0 := by
    have hD := (exp_two_pi_props (1 / 4) hs).2.2.2.2; rw [hcos] at hD
    exact fun h0 ↦ hD (by linear_combination -h0)
  rw [show (∑' m : ℕ, Complex.cos (Real.pi / 2 * (multiplicity 2 (m + 1) : ℂ)) / (m + 1 : ℂ) ^ s) =
      ∑' m : ℕ, Complex.cos (2 * Real.pi * ((1 / 4 : ℝ) : ℂ) * (multiplicity 2 (m + 1) : ℂ)) /
        (m + 1 : ℂ) ^ s from tsum_congr fun _ ↦ by congr 2; push_cast; ring,
    rem3_1_dirichletSeries_cos_complex (1 / 4) hs, hcos, zero_sub, zero_sub,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_one, Complex.cpow_neg,
    four_cpow_eq_two_cpow_sq]
  have hsum_ne : (2 : ℂ) ^ s + ((2 : ℂ) ^ s)⁻¹ ≠ 0 := fun h0 ↦ h4ne <| by
    simpa only [add_mul, inv_mul_cancel₀ h2s, zero_mul, ← sq] using congrArg (· * (2 : ℂ) ^ s) h0
  field_simp [h2s, hsum_ne, h4ne]

/-- Remark 3.1 (`\eqref{x=1/2}`, line 638). -/
theorem rem3_1_dirichletSeries_half {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, (-1 : ℂ) ^ multiplicity 2 (m + 1) / (m + 1 : ℂ) ^ s =
      (((2 : ℂ) ^ s - 1) / ((2 : ℂ) ^ s + 1)) * riemannZeta s := by
  have hlt : ‖(-1 : ℂ)‖ < ‖(2 : ℂ) ^ s‖ := by
    rw [norm_neg, norm_one, norm_two_cpow]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  simpa only [sub_neg_eq_add] using rem3_1_dirichletSeries_geom hs hlt

/-- Remark 3.1 (OEIS A007814 comparison, line 644). -/
theorem rem3_1_dirichletSeries_valuation {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, (multiplicity 2 (m + 1) : ℂ) / (m + 1 : ℂ) ^ s =
      riemannZeta s / ((2 : ℂ) ^ s - 1) := by
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_two_cpow, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow (j : ℕ) : ((2 : ℂ) ^ (-s)) ^ j = ((2 : ℂ) ^ (s * j))⁻¹ := by
    rw [Complex.cpow_neg, inv_pow, (two_cpow_mul_nat s j).2]
  have hφ : Summable (fun j : ℕ ↦ ‖(j : ℂ) / (2 : ℂ) ^ (s * j)‖) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by simpa [norm_norm] using hnorm : ‖‖(2 : ℂ) ^ (-s)‖‖ < 1)).summable.congr fun j ↦ by
      rw [div_eq_mul_inv, ← hpow, norm_mul, norm_pow, Complex.norm_natCast]
  rw [← rem3_1_dirichletSeries (fun j ↦ (j : ℂ)) hs hφ,
    show ∑' j : ℕ, (j : ℂ) / (2 : ℂ) ^ (s * j) = (2 : ℂ) ^ (-s) / (1 - (2 : ℂ) ^ (-s)) ^ 2 by
      rw [← (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq]
      exact tsum_congr fun j ↦ by rw [div_eq_mul_inv, ← hpow]]
  have h1r : 1 - (2 : ℂ) ^ (-s) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hnorm)
  have h2s1 : (2 : ℂ) ^ s - 1 ≠ 0 := fun h ↦ h1r <| by
    rw [Complex.cpow_neg, sub_eq_zero.mp h, inv_one, sub_self]
  rw [Complex.cpow_neg] at h1r ⊢; field_simp [two_cpow_ne_zero s, h2s1, h1r]

end Remark3_1

/-! ### Remark 3.2: Even-Index Cosine Dirichlet Series and Conditional Series Limit at `s = 1` -/

section Remark3_2

/-- Remark 3.2 (`\eqref{Eq3p5b}`, lines 685–688). -/
theorem rem3_2_even_cos_dirichlet (x : ℝ) {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, Complex.cos (2 * Real.pi * x * (multiplicity 2 (2 * (m + 1)) : ℂ)) /
        (2 * (m + 1) : ℂ) ^ s =
      -((Complex.cos (2 * Real.pi * x) * ((2 : ℂ) ^ s - 1) - 1 + (2 : ℂ) ^ (-s)) *
          riemannZeta s) /
        (2 * Complex.cos (2 * Real.pi * x) * (2 : ℂ) ^ s - (4 : ℂ) ^ s - 1) := by
  let F : ℕ → ℂ := fun m ↦ Complex.cos (2 * Real.pi * x * (multiplicity 2 m : ℂ)) / (m : ℂ) ^ s
  have hfull : HasSum (fun m : ℕ ↦ F (m + 1)) (((2 : ℂ) ^ s - 1) / (2 : ℂ) ^ (s + 1) *
      ((Complex.cos (2 * Real.pi * x) - (2 : ℂ) ^ s) /
        (Complex.cos (2 * Real.pi * x) - ((2 : ℂ) ^ s + (2 : ℂ) ^ (-s)) / 2)) * riemannZeta s) :=
    (hasSum_dirichletSeries_cos x hs).congr_fun fun _ ↦ by dsimp only [F]; push_cast; rfl
  obtain ⟨hodd, _⟩ := hasSum_odd_one_div_cpow hs
  have hfull_norm : Summable (fun m : ℕ ↦ ‖F (m + 1)‖) :=
    (summable_norm_one_div_nat_add_one_cpow hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      dsimp only [F]; rw [norm_div, norm_div, norm_one]; push_cast
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      rw [show Complex.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℂ)) =
          ((Real.cos (2 * Real.pi * x * (multiplicity 2 (m + 1) : ℝ)) : ℝ) : ℂ) by
            rw [Complex.ofReal_cos]; push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have heven : Summable (fun m : ℕ ↦ F (2 * (m + 1))) :=
    (hfull_norm.comp_injective
      (fun _ _ h ↦ by dsimp only at h; omega : Function.Injective (fun m : ℕ ↦ 2 * m + 1))).of_norm
  have hsplit : HasSum (fun m : ℕ ↦ F (m + 1))
      ((1 - (2 : ℂ) ^ (-s)) * riemannZeta s + ∑' m : ℕ, F (2 * (m + 1))) := by
    rw [← evenOddEquiv.hasSum_iff]
    refine HasSum.sum (hodd.congr_fun fun n ↦ ?_) (heven.hasSum.congr_fun fun _ ↦ rfl)
    change F (2 * n + 1) = _; dsimp only [F]
    rw [multiplicity_eq_of_eq_mul_pow (Nat.succ_pos _)
      (by ring : 2 * n + 1 = (2 * n + 1) * 2 ^ 0) (by omega),
      Nat.cast_zero, mul_zero, Complex.cos_zero]; push_cast; rfl
  have heq : ∑' m : ℕ, F (2 * (m + 1)) = ((2 : ℂ) ^ s - 1) / (2 : ℂ) ^ (s + 1) *
      ((Complex.cos (2 * Real.pi * x) - (2 : ℂ) ^ s) /
        (Complex.cos (2 * Real.pi * x) - ((2 : ℂ) ^ s + (2 : ℂ) ^ (-s)) / 2)) *
      riemannZeta s - (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
    linear_combination hsplit.unique hfull
  have hD := (exp_two_pi_props x hs).2.2.2.2
  rw [show (∑' m : ℕ, Complex.cos (2 * Real.pi * x * (multiplicity 2 (2 * (m + 1)) : ℂ)) /
      (2 * (m + 1) : ℂ) ^ s) = ∑' m : ℕ, F (2 * (m + 1)) from
        tsum_congr fun _ ↦ by dsimp only [F]; push_cast; rfl,
    heq, four_cpow_eq_two_cpow_sq, eq_div_iff hD, Complex.cpow_add _ _ (by norm_num),
    Complex.cpow_one, Complex.cpow_neg]
  set A : ℂ := (2 : ℂ) ^ s; set C : ℂ := Complex.cos (2 * Real.pi * x)
  set D : ℂ := 2 * C * A - A ^ 2 - 1; have hA : A ≠ 0 := two_cpow_ne_zero s
  rw [show C - (A + A⁻¹) / 2 = D / (2 * A) by dsimp only [D]; field_simp [hA]; ring,
    div_div_eq_mul_div]; field_simp [hA, hD]; ring

private noncomputable def cosThirdF (j : ℕ) : ℝ := Real.cos (Real.pi * ((j + 1 : ℕ) : ℝ) / 3)

private noncomputable def cosThirdD : ℕ → ℝ
  | 0 => cosThirdF 0 | j + 1 => cosThirdF (j + 1) - cosThirdF j

private lemma cosThird_term_zero {N j : ℕ} (hj : j ∉ range (N + 1)) :
    (cosThirdD j / (2 : ℝ) ^ j) * (harmonic (N / 2 ^ j) : ℝ) = 0 := by
  have hge : N + 1 ≤ j := Nat.not_lt.mp (by simpa [mem_range] using hj)
  rw [Nat.div_eq_of_lt ((Nat.lt_succ_self N).trans_le (hge.trans Nat.lt_two_pow_self.le)),
    harmonic_zero, Rat.cast_zero, mul_zero]

private lemma cosThird_partialSum_eq_tsum (N : ℕ) :
    ∑ m ∈ Icc 1 N, Real.cos (Real.pi * (multiplicity 2 (2 * m) : ℝ) / 3) / (m : ℝ) =
      ∑' j : ℕ, (cosThirdD j / (2 : ℝ) ^ j) * (harmonic (N / 2 ^ j) : ℝ) := by
  have hsumD (v : ℕ) : ∑ j ∈ range (v + 1), cosThirdD j = cosThirdF v := by
    induction v with | zero => simp [cosThirdD] | succ v ih =>
      rw [sum_range_succ, ih, cosThirdD]; ring
  rw [tsum_eq_sum (s := range (N + 1)) fun _ hj ↦ cosThird_term_zero hj]
  have hpoint : ∀ m ∈ Icc 1 N, Real.cos (Real.pi * (multiplicity 2 (2 * m) : ℝ) / 3) / (m : ℝ) =
      ∑ j ∈ range (N + 1), if 2 ^ j ∣ m then cosThirdD j / (m : ℝ) else 0 := fun m hm ↦ by
    rcases mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hdvd_iff (j : ℕ) : 2 ^ j ∣ m ↔ j ≤ multiplicity 2 m :=
      Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)
    rw [show multiplicity 2 (2 * m) = multiplicity 2 m + 1 by
      simpa [mul_comm, pow_one] using
        multiplicity_mul_pow (b := 2) (by decide) hm1 1]
    change cosThirdF (multiplicity 2 m) / (m : ℝ) = _; rw [← hsumD, sum_div]
    have hsub : range (multiplicity 2 m + 1) ⊆ range (N + 1) := fun j hj ↦
      mem_range.mpr ((Nat.lt_two_pow_self.trans_le ((Nat.le_of_dvd hm1
        ((hdvd_iff j).mpr (Nat.lt_succ_iff.mp (mem_range.mp hj)))).trans hmN)).trans
          (Nat.lt_succ_self N))
    rw [← sum_subset hsub]
    · exact sum_congr rfl fun j hj ↦ by
        simp [(hdvd_iff j).mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    · intro j _ hjnot
      have : multiplicity 2 m < j := Nat.not_lt.mp (by simpa [mem_range] using hjnot)
      simp [show ¬ 2 ^ j ∣ m from fun h ↦ by have := (hdvd_iff j).mp h; omega]
  rw [sum_congr rfl hpoint, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter, harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
  refine sum_bij (fun m _ ↦ m / 2 ^ j)
    (fun m hm ↦ by
      rcases mem_filter.mp hm with ⟨hmI, hdvd⟩; rcases mem_Icc.mp hmI with ⟨hm1, hmN⟩
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdvd) (Nat.pow_pos two_pos),
        Nat.div_le_div_right hmN⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      rw [← Nat.div_mul_cancel (mem_filter.mp hm₁).2,
        ← Nat.div_mul_cancel (mem_filter.mp hm₂).2, h])
    (fun k hk ↦ by
      rcases mem_Icc.mp hk with ⟨hk1, hkN⟩
      exact ⟨k * 2 ^ j, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk1 (Nat.pow_pos two_pos),
        (Nat.mul_le_mul_right _ hkN).trans (Nat.div_mul_le_self N _)⟩, dvd_mul_left _ _⟩,
        Nat.mul_div_cancel k (Nat.pow_pos two_pos)⟩)
    (fun m hm ↦ by
      have hmul : ((m / 2 ^ j : ℕ) : ℝ) * (2 : ℝ) ^ j = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hm).2
      rw [Rat.cast_inv, Rat.cast_natCast, ← hmul]; ring)

private lemma cosThird_geom_sums :
    HasSum (fun j : ℕ ↦ cosThirdD j / (2 : ℝ) ^ j) 0 ∧
    HasSum (fun j : ℕ ↦ (j : ℝ) * (cosThirdD j / (2 : ℝ) ^ j)) (-1 / 3) := by
  let ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I); let z : ℂ := ω / 2
  have hω : ω = (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    simp only [ω, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; rfl
  have hz : ‖z‖ < 1 := by
    simp only [z, ω, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]; norm_num
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hz)
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hre (j : ℕ) : (ω * z ^ j).re = cosThirdF j / (2 : ℝ) ^ j := by
    have hmul : ω * z ^ j = Complex.exp ((Real.pi * ((j + 1 : ℕ) : ℝ) / 3 : ℝ) * Complex.I) /
        ((2 : ℝ) ^ j : ℂ) := by
      simp only [z, div_pow, ω, mul_div_assoc', ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; · congr 1; push_cast; ring
    rw [hmul, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]; rfl
  have hF0 : HasSum (fun j : ℕ ↦ cosThirdF j / (2 : ℝ) ^ j) 0 := by
    have h := hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left ω)
    rw [show ω * (1 - z)⁻¹ = (((2 * Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I) by
      rw [← div_eq_mul_inv, div_eq_iff h1mz]; simp only [z, hω]; push_cast; ring_nf
      rw [Complex.I_sq, hsq3]; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero] at h
    exact h.congr_fun fun j ↦ (hre j).symm
  have hF1 : HasSum (fun j : ℕ ↦ (j : ℝ) * (cosThirdF j / (2 : ℝ) ^ j)) (-2 / 3) := by
    have h := hasSum_re (((hasSum_coe_mul_geometric_of_norm_lt_one hz).mul_left ω).congr_fun
      (g := fun j : ℕ ↦ (j : ℂ) * (ω * z ^ j)) fun _ ↦ by ring)
    rw [show ω * (z / (1 - z) ^ 2) = (-2 / 3 : ℂ) by
      rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 h1mz)]; simp only [z, hω]; ring_nf
      rw [Complex.I_sq, hsq3]; ring, show (-2 / 3 : ℂ).re = -2 / 3 by norm_num] at h
    exact h.congr_fun fun j ↦ by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hre]
  refine ⟨?_, ?_⟩
  · rw [← hasSum_nat_add_iff' 1, sum_range_one, pow_zero, div_one, zero_sub]
    have hF0t := (hasSum_nat_add_iff' 1).mpr hF0
    rw [sum_range_one, pow_zero, div_one, zero_sub] at hF0t
    have hs0 : HasSum (fun j : ℕ ↦ cosThirdF j / (2 : ℝ) ^ (j + 1)) 0 := by
      simpa only [pow_succ, ← div_div, zero_div] using hF0.div_const 2
    simpa only [cosThirdD, sub_div, sub_zero] using hF0t.sub hs0
  · rw [← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hF1t := (hasSum_nat_add_iff' 1).mpr hF1
    rw [sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hF1t
    have hs1 : HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) *
        (cosThirdF j / (2 : ℝ) ^ (j + 1))) (-1 / 3) := by
      have h := (hF1.add hF0).div_const 2
      rw [show (-2 / 3 + (0 : ℝ)) / 2 = -1 / 3 by norm_num] at h
      exact h.congr_fun fun _ ↦ by rw [Nat.cast_succ, pow_succ']; ring
    have hsub := hF1t.sub hs1; rw [show (-2 / 3 : ℝ) - -1 / 3 = -1 / 3 by norm_num] at hsub
    exact hsub.congr_fun fun _ ↦ by simp only [cosThirdD]; ring

private lemma abs_harmonic_div_sub_log_sub_gamma_le {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    |(harmonic (N / 2 ^ j) : ℝ) - Real.log N - Real.eulerMascheroniConstant| ≤
      (j : ℝ) * Real.log 2 + 1 := by
  have hγ0 : 0 < Real.eulerMascheroniConstant :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans Real.one_half_lt_eulerMascheroniConstant
  have hγ1 : Real.eulerMascheroniConstant < 1 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hjlog : 0 ≤ (j : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num))
  by_cases hle : 2 ^ j ≤ N
  · set q := N / 2 ^ j; have hq1 : 1 ≤ q := Nat.div_pos hle (Nat.pow_pos two_pos)
    have hlm (k : ℕ) (hk : 0 < k) : Real.log k + (j : ℝ) * Real.log 2 =
        Real.log ((k * 2 ^ j : ℕ) : ℝ) := by
      rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]; push_cast; rfl
    have hlo : Real.log q + (j : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [hlm q hq1]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_mul_le_self N _)
    have hhi : Real.log N < Real.log ((q + 1 : ℕ) : ℝ) + (j : ℝ) * Real.log 2 := by
      rw [hlm (q + 1) (Nat.succ_pos q)]
      have h := Nat.lt_mul_div_succ N (Nat.pow_pos two_pos (n := j)); rw [mul_comm] at h
      exact Real.log_lt_log (by positivity) (by exact_mod_cast h)
    have := log_add_one_le_harmonic q; have := harmonic_le_one_add_log q
    rw [abs_le]; constructor <;> linarith
  · have hlt : N < 2 ^ j := Nat.not_le.mp hle
    rw [Nat.div_eq_of_lt hlt, harmonic_zero, Rat.cast_zero, zero_sub]
    have hlog_lt : Real.log N < (j : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
    rw [abs_le]; constructor <;> linarith

private lemma tendsto_harmonic_div_sub_log_sub_gamma (j : ℕ) :
    Tendsto (fun N : ℕ ↦ (harmonic (N / 2 ^ j) : ℝ) - Real.log N - Real.eulerMascheroniConstant)
      atTop (𝓝 (-(j : ℝ) * Real.log 2)) := by
  have hdiv : Tendsto (fun N : ℕ ↦ N / 2 ^ j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * 2 ^ j, fun _ hN ↦
      (Nat.le_div_iff_mul_le (Nat.pow_pos two_pos)).mpr hN⟩
  have h1 : Tendsto (fun N : ℕ ↦ (harmonic (N / 2 ^ j) : ℝ) - Real.log (N / 2 ^ j : ℕ) -
      Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (Real.tendsto_harmonic_sub_log.comp hdiv).sub
      (tendsto_const_nhds (x := Real.eulerMascheroniConstant))
  have hrat : Tendsto (fun N : ℕ ↦ ((N / 2 ^ j : ℕ) : ℝ) * (2 : ℝ) ^ j / (N : ℝ))
      atTop (𝓝 1) := by
    have hlo : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (2 : ℝ) ^ j / (N : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ) ^ j)).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have h := Nat.lt_mul_div_succ N (Nat.pow_pos two_pos (n := j)); rw [mul_comm] at h
      have h' : (N : ℝ) < ((N / 2 ^ j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ j := by exact_mod_cast h
      rw [show (1 : ℝ) - (2 : ℝ) ^ j / (N : ℝ) = ((N : ℝ) - (2 : ℝ) ^ j) / (N : ℝ) by
        field_simp [hNpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [div_le_one (by positivity : (0 : ℝ) < (N : ℝ))]
      exact_mod_cast Nat.div_mul_le_self N (2 ^ j)
  have h2 : Tendsto (fun N : ℕ ↦ Real.log (N / 2 ^ j : ℕ) + (j : ℝ) * Real.log 2 - Real.log N)
      atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat; rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop (2 ^ j)] with N hN
    have hq_pos : 0 < N / 2 ^ j := Nat.div_pos hN (Nat.pow_pos two_pos)
    have hN_pos : 0 < N := (Nat.pow_pos two_pos).trans_le hN
    dsimp only [Function.comp_def]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have hsum := (h1.add h2).sub (tendsto_const_nhds (x := (j : ℝ) * Real.log 2))
  rw [add_zero, zero_sub, ← neg_mul] at hsum; exact hsum.congr fun _ ↦ by ring

/-- Remark 3.2 (`\eqref{Eq3p5b1}`, lines 692–695): the conditionally convergent series
`\sum_{m = 1}^{\infty} \cos(\pi \nu_2(2m) / 3) / m = (\ln 2) / 3`. -/
theorem rem3_2_cos_pi_div_three_series :
    Tendsto (fun N : ℕ ↦
      ∑ m ∈ Icc 1 N, Real.cos (Real.pi * (multiplicity 2 (2 * m) : ℝ) / 3) / (m : ℝ))
      atTop (𝓝 (Real.log 2 / 3)) := by
  obtain ⟨hD0, hD1⟩ := cosThird_geom_sums
  let g : ℕ → ℕ → ℝ := fun N j ↦ (cosThirdD j / (2 : ℝ) ^ j) *
    ((harmonic (N / 2 ^ j) : ℝ) - Real.log N - Real.eulerMascheroniConstant)
  let bound : ℕ → ℝ := fun j ↦ (2 * Real.log 2) * ((j : ℝ) * (1 / 2 : ℝ) ^ j) + 2 * (1 / 2 : ℝ) ^ j
  have hbound : Summable bound :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable.mul_left
      (2 * Real.log 2)).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2)
  have hlim : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, g N j) atTop
      (𝓝 (∑' j : ℕ, (cosThirdD j / (2 : ℝ) ^ j) * (-(j : ℝ) * Real.log 2))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun j ↦
      (tendsto_const_nhds (x := cosThirdD j / (2 : ℝ) ^ j)).mul
        (tendsto_harmonic_div_sub_log_sub_gamma j)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN j
    dsimp only [g, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j)]
    have hDle : |cosThirdD j| ≤ 2 := by
      cases j with
      | zero => exact (Real.abs_cos_le_one _).trans (by norm_num)
      | succ j => exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _)).trans_eq (by norm_num))
    exact (mul_le_mul (div_le_div_of_nonneg_right hDle (pow_nonneg two_pos.le j))
      (abs_harmonic_div_sub_log_sub_gamma_le hN j) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [one_div_pow]; ring)
  rw [show ∑' j : ℕ, (cosThirdD j / (2 : ℝ) ^ j) * (-(j : ℝ) * Real.log 2) = Real.log 2 / 3 by
    rw [show ∑' j : ℕ, (cosThirdD j / (2 : ℝ) ^ j) * (-(j : ℝ) * Real.log 2) =
        ∑' j : ℕ, (-Real.log 2) * ((j : ℝ) * (cosThirdD j / (2 : ℝ) ^ j)) from
      tsum_congr fun _ ↦ by ring, (hD1.mul_left (-Real.log 2)).tsum_eq]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [cosThird_partialSum_eq_tsum N]
  have hH : Summable (fun j : ℕ ↦ (cosThirdD j / (2 : ℝ) ^ j) * (harmonic (N / 2 ^ j) : ℝ)) :=
    summable_of_ne_finset_zero (s := range (N + 1)) fun _ hj ↦ cosThird_term_zero hj
  have hC : HasSum (fun j : ℕ ↦
      (cosThirdD j / (2 : ℝ) ^ j) * (Real.log N + Real.eulerMascheroniConstant)) 0 := by
    simpa only [zero_mul] using hD0.mul_right (Real.log N + Real.eulerMascheroniConstant)
  have hsub := (hH.tsum_sub hC.summable).symm
  rw [hC.tsum_eq, sub_zero] at hsub; rw [hsub]; exact tsum_congr fun _ ↦ by dsimp only [g]; ring

end Remark3_2

end Papers.arxiv_2305_17585
