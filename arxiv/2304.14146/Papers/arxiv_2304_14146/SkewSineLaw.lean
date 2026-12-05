module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine addition law on semigroups", arXiv:2304.14146 (v1),
   https://arxiv.org/abs/2304.14146v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2304_14146.Preparatory

/-!
# Skew Kannappan-Sine Functional Equation on Semigroups

This module formalizes Proposition 4.5 (`\label{df}`, lines 690–727) of Ahmed Jafar, Omar Ajebbar,
and Elhoucien Elqorachi, *A Kannappan-sine addition law on semigroups* (`arXiv:2304.14146v1`),
establishing that the skew Kannappan-sine equation `f (x * y * z₀) = f x * g y - f y * g x` has
only trivial solutions on an arbitrary semigroup `S`.

## Main declarations

- `Papers.arxiv_2304_14146.IsKannappanSineSubSolutionFamily`: the two solution families of
  Proposition 4.5 (`f = 0` with `g` arbitrary, or `S ≠ S^2 z₀` with `g = c • f` and `f` supported
  on `S \ S^2 z₀`).
- `Papers.arxiv_2304_14146.isKannappanSineSubLaw_iff_solutionFamily`: complete necessary and
  sufficient classification of solutions `(f, g)` of `f (x * y * z₀) = f x * g y - f y * g x`.
- `Papers.arxiv_2304_14146.skewKannappanSineLaw_nontrivial_witness`: non-vacuity sanity check
  exhibiting a non-zero solution of family (2) on `Multiplicative ℕ` with
  `z₀ = Multiplicative.ofAdd 1`.

## Source correspondence

- **Section 4, Proposition 4.5** (`\label{df}`, lines 690–727):
  `IsKannappanSineSubSolutionFamily`, `isKannappanSineSubLaw_iff_solutionFamily`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_14146

section SkewKannappanSineClassification

variable {S : Type*} [Semigroup S]

/-- The two trivial solution families of the skew Kannappan-sine equation
`f (x * y * z₀) = f x * g y - f y * g x`:
1. `f = 0` and `g : S → ℂ` arbitrary;
2. `S ≠ S^2 * z₀`, and there exist `c : ℂ` and a non-zero function
   `fz₀ : S \ S^2 * z₀ → ℂ` such that `g = c • f` and `f` extends `fz₀` by `0` on `S^2 * z₀`. -/
def IsKannappanSineSubSolutionFamily (z₀ : S) (f g : S → ℂ) : Prop :=
  f = 0 ∨
    (Set.univ ≠ sqSetMulRight Set.univ z₀ ∧
      ∃ (c : ℂ) (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ),
        fz₀ ≠ 0 ∧ g = c • f ∧ f = outsideSqMulRightPiecewise z₀ fz₀)

theorem isKannappanSineSubSolutionFamily_def (z₀ : S) (f g : S → ℂ) :
    IsKannappanSineSubSolutionFamily z₀ f g =
      (f = 0 ∨
        (Set.univ ≠ sqSetMulRight Set.univ z₀ ∧
          ∃ (c : ℂ) (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ),
            fz₀ ≠ 0 ∧ g = c • f ∧ f = outsideSqMulRightPiecewise z₀ fz₀)) := rfl

@[simp, grind =] theorem isKannappanSineSubSolutionFamily_iff {z₀ : S} {f g : S → ℂ} :
    IsKannappanSineSubSolutionFamily z₀ f g ↔
      f = 0 ∨
        (Set.univ ≠ sqSetMulRight Set.univ z₀ ∧
          ∃ (c : ℂ) (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ),
            fz₀ ≠ 0 ∧ g = c • f ∧ f = outsideSqMulRightPiecewise z₀ fz₀) := Iff.rfl

private lemma skewKannappanSineLaw_forward {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineSubLaw z₀ f g) :
    IsKannappanSineSubSolutionFamily z₀ f g := by
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · by_cases hlin : LinearIndependent ℂ ![f, g]
    · exfalso
      have hlin' := linearIndependent_pair_iff_comb.1 hlin
      have hanti : ∀ x y : S, f (x * y * z₀) = -f (y * x * z₀) := by
        intro x y
        rw [isKannappanSineSubLaw_iff.1 hsol x y, isKannappanSineSubLaw_iff.1 hsol y x]
        ring
      have htriple : ∀ x y z : S, f (x * y * z * z₀) = 0 := by
        intro x y z
        have h1 : f ((x * y) * z * z₀) = -f (z * (x * y) * z₀) := hanti (x * y) z
        have h2 : f ((z * x) * y * z₀) = -f (y * (z * x) * z₀) := hanti (z * x) y
        have h3 : f ((y * z) * x * z₀) = -f (x * (y * z) * z₀) := hanti (y * z) x
        have ha1 : z * (x * y) * z₀ = (z * x) * y * z₀ := by simp only [mul_assoc]
        have ha2 : y * (z * x) * z₀ = (y * z) * x * z₀ := by simp only [mul_assoc]
        have ha3 : x * (y * z) * z₀ = x * y * z * z₀ := by simp only [mul_assoc]
        have hneg : f (x * y * z * z₀) = -f (x * y * z * z₀) := by
          calc
            f (x * y * z * z₀) = -f (z * (x * y) * z₀) := h1
            _ = -f ((z * x) * y * z₀) := by rw [ha1]
            _ = f (y * (z * x) * z₀) := by rw [h2, neg_neg]
            _ = f ((y * z) * x * z₀) := by rw [ha2]
            _ = -f (x * (y * z) * z₀) := h3
            _ = -f (x * y * z * z₀) := by rw [ha3]
        have h2f : (2 : ℂ) * f (x * y * z * z₀) = 0 := by linear_combination hneg
        exact (mul_eq_zero.1 h2f).resolve_left two_ne_zero
      have hrel : ∀ x y z : S, f (x * y) * g z = f z * g (x * y) := by
        intro x y z
        have h0 := htriple x y z
        rw [isKannappanSineSubLaw_iff.1 hsol (x * y) z] at h0
        linear_combination h0
      have hsq_zero : ∀ x y : S, f (x * y) = 0 := by
        intro x y
        have hcomb : g (x * y) • f + (-f (x * y)) • g = 0 := by
          ext z
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linear_combination -(hrel x y z)
        have hneg0 := (hlin' (g (x * y)) (-f (x * y)) hcomb).2
        exact neg_eq_zero.1 hneg0
      have hskew : ∀ x y : S, f x * g y = f y * g x := by
        intro x y
        have h0 := hsq_zero (x * y) z₀
        rw [mul_assoc, ← mul_assoc x y z₀, isKannappanSineSubLaw_iff.1 hsol x y] at h0
        linear_combination h0
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by simpa [funext_iff] using hf0
      have hcomb : (-g x₀) • f + (f x₀) • g = 0 := by
        ext y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination hskew x₀ y
      exact hx₀ (hlin' (-g x₀) (f x₀) hcomb).2
    · refine Or.inr ?_
      rw [linearIndependent_pair_iff_comb] at hlin
      push Not at hlin
      obtain ⟨a, b, hab, hne⟩ := hlin
      have hb0 : b ≠ 0 := by
        intro hb
        subst hb
        have ha0 : a = 0 := by
          by_contra ha0
          apply hf0
          ext x
          have hx := congrFun hab x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_smul, add_zero,
            Pi.zero_apply] at hx
          exact (mul_eq_zero.1 hx).resolve_left ha0
        exact hne ha0 rfl
      let c : ℂ := -a / b
      have hg_eq : g = c • f := by
        ext x
        have hx := congrFun hab x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
        dsimp only [c]
        calc
          g x = (b * g x) / b := (mul_div_cancel_left₀ (g x) hb0).symm
          _ = (-a * f x) / b := by
            congr 1
            linear_combination hx
          _ = (-a / b) * f x := by ring
      have hf_sq_z₀ : ∀ x y : S, f (x * y * z₀) = 0 := by
        intro x y
        rw [isKannappanSineSubLaw_iff.1 hsol x y, hg_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hf_mem_zero : ∀ z ∈ sqSetMulRight Set.univ z₀, f z = 0 := by
        rintro z ⟨x, _, y, _, rfl⟩
        exact hf_sq_z₀ x y
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by simpa [funext_iff] using hf0
      have hx₀_notMem : x₀ ∉ sqSetMulRight Set.univ z₀ := fun hmem ↦ hx₀ (hf_mem_zero x₀ hmem)
      have hset_ne : Set.univ ≠ sqSetMulRight Set.univ z₀ := by
        intro heq
        apply hx₀_notMem
        rw [← heq]
        exact Set.mem_univ x₀
      let fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ := fun u ↦ f u.1
      have hfz₀_ne : fz₀ ≠ 0 := by
        intro h0
        have hval := congrFun h0 ⟨x₀, ⟨Set.mem_univ x₀, hx₀_notMem⟩⟩
        exact hx₀ hval
      have hf_piece : f = outsideSqMulRightPiecewise z₀ fz₀ := by
        ext x
        by_cases hx : x ∈ sqSetMulRight Set.univ z₀
        · rw [outsideSqMulRightPiecewise_of_mem z₀ fz₀ hx, hf_mem_zero x hx]
        · rw [outsideSqMulRightPiecewise_of_notMem z₀ fz₀ hx]
      exact ⟨hset_ne, c, fz₀, hfz₀_ne, hg_eq, hf_piece⟩

private lemma skewKannappanSineLaw_converse {z₀ : S} {f g : S → ℂ}
    (hfam : IsKannappanSineSubSolutionFamily z₀ f g) :
    IsKannappanSineSubLaw z₀ f g := by
  rw [isKannappanSineSubSolutionFamily_iff] at hfam
  rcases hfam with rfl | ⟨_, c, fz₀, _, hg_eq, hf_piece⟩
  · rw [isKannappanSineSubLaw_iff]
    intro x y
    simp
  · rw [isKannappanSineSubLaw_iff]
    intro x y
    have hmem : x * y * z₀ ∈ sqSetMulRight Set.univ z₀ :=
      mul_right_mem_sqSetMulRight_univ x y z₀
    rw [hg_eq, hf_piece, outsideSqMulRightPiecewise_of_mem z₀ fz₀ hmem]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- A pair `(f, g)` of complex-valued functions on a semigroup `S` solves the skew Kannappan-sine
functional equation `f (x * y * z₀) = f x * g y - f y * g x` if and only if either `f = 0` (with
`g` arbitrary), or `S ≠ S^2 * z₀` and `g = c • f` where `f` vanishes on `S^2 * z₀` and restricts
to a non-zero function `fz₀` on `S \ S^2 * z₀`. -/
theorem isKannappanSineSubLaw_iff_solutionFamily {z₀ : S} {f g : S → ℂ} :
    IsKannappanSineSubLaw z₀ f g ↔ IsKannappanSineSubSolutionFamily z₀ f g :=
  ⟨skewKannappanSineLaw_forward, skewKannappanSineLaw_converse⟩

/-- Non-vacuity check for the second solution family on `Multiplicative ℕ` with
`z₀ = Multiplicative.ofAdd 1`: `0` lies outside `S^2 * z₀`, yielding a non-zero solution pair
`(f, 2 • f)`. -/
theorem skewKannappanSineLaw_nontrivial_witness :
    let z₀ : Multiplicative ℕ := Multiplicative.ofAdd 1
    let f : Multiplicative ℕ → ℂ := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else 0
    IsKannappanSineSubLaw z₀ f ((2 : ℂ) • f) ∧ f ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isKannappanSineSubLaw_iff]
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul, toAdd_mul, toAdd_ofAdd]
    have hne : Multiplicative.toAdd x + Multiplicative.toAdd y + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    ring
  · intro h0
    have hval := congrFun h0 (Multiplicative.ofAdd 0)
    simp at hval

end SkewKannappanSineClassification

end Papers.arxiv_2304_14146
