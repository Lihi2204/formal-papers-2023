module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine addition law on semigroups", arXiv:2304.14146 (v1),
   https://arxiv.org/abs/2304.14146v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2304_14146.SpecialSineLaw

/-!
# Classification of Solutions of the Kannappan-Sine Addition Law on Semigroups

This module formalizes Theorem 4.4 (`\label{t1}`, lines 493–688) of Ahmed Jafar, Omar Ajebbar, and
Elhoucien Elqorachi, *A Kannappan-sine addition law on semigroups* (`arXiv:2304.14146v1`),
determining all complex-valued solutions `(f, g)` of `f (x * y * z₀) = f x * g y + f y * g x` on
an arbitrary semigroup `S`, together with abelianness in families (2)–(5) and (7) and continuity
of all witnesses on topological semigroups when `f ≠ 0`.

## Main declarations

- `Papers.arxiv_2304_14146.IsKannappanSineFamily1` through
  `Papers.arxiv_2304_14146.IsKannappanSineFamily7`, and
  `Papers.arxiv_2304_14146.IsKannappanSineSolutionFamily`: the seven solution families of
  Theorem 4.4.
- `Papers.arxiv_2304_14146.isKannappanSineLaw_iff`: complete necessary and sufficient
  classification `IsKannappanSineLaw z₀ f g ↔ IsKannappanSineSolutionFamily z₀ f g`.
- `Papers.arxiv_2304_14146.isAbelian_of_kannappanSineFamily_two_to_five_or_seven`: abelianness
  of `f` and `g` in solution families (2)–(5) and (7).
- `Papers.arxiv_2304_14146.IsKannappanSineLaw.continuous_right` and
  `Papers.arxiv_2304_14146.IsKannappanSineLaw.continuous_witnesses`: continuity of `g` and of
  all family witnesses (`χ`, `χ₁`, `χ₂`, `A`, `fz₀`, `ρ`) on a topological semigroup when
  `Continuous f` and `f ≠ 0`.
- `Papers.arxiv_2304_14146.kannappanSineLaw_nonabelian_witness`: non-vacuity sanity check on
  the non-commutative matrix semigroup `Matrix (Fin 2) (Fin 2) ℂ` with non-central `z₀`.

## Source correspondence

- **Section 4, Theorem 4.4** (`\label{t1}`, lines 493–688):
  `IsKannappanSineFamily1`–`IsKannappanSineFamily7`, `IsKannappanSineSolutionFamily`,
  `isKannappanSineLaw_iff`, `isAbelian_of_kannappanSineFamily_two_to_five_or_seven`,
  `IsKannappanSineLaw.continuous_right`, `IsKannappanSineLaw.continuous_witnesses`.

## Formalization Notes

In Theorem 4.4 (`\label{t1}`, lines 547–549, proof line 686), continuity of `g` and `χ` from
continuity of `f` requires `f ≠ 0` (which the proof implicitly invokes on line 686 when writing
"since $f \neq 0$"). When `f = 0` (family (1), or family (7) with `A = 0` and `ρ = 0`), `g` need
not be continuous; see `Papers.arxiv_2304_14146.thm_t1_zero_continuity_counterexample` in
`Papers/arxiv_2304_14146/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2304_14146

section SolutionFamilies

variable {S : Type*} [Semigroup S]

/-- First solution family: `f = 0` and `g : S → ℂ` is arbitrary. -/
def IsKannappanSineFamily1 (_z₀ : S) (f _g : S → ℂ) : Prop :=
  f = 0

/-- Second solution family: there exist `b ≠ 0` and an exponential `χ` with `χ z₀ ≠ 0` such that
`f = (χ z₀ / (2 * b)) • χ` and `g = (χ z₀ / 2) • χ`. -/
def IsKannappanSineFamily2 (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (b : ℂ) (χ : S → ℂ), b ≠ 0 ∧ IsExponential χ ∧ χ z₀ ≠ 0 ∧
    f = (χ z₀ / (2 * b)) • χ ∧ g = (χ z₀ / 2) • χ

/-- Third solution family: there exist `δ ≠ 0` and distinct exponentials `χ₁ ≠ χ₂` with
`χ₂ z₀ = -χ₁ z₀` and `χ₁ z₀ ≠ 0` such that `f = δ • (χ₁ + χ₂)` and
`g = (χ₁ z₀ / 2) • (χ₁ - χ₂)`. -/
def IsKannappanSineFamily3 (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (δ : ℂ) (χ₁ χ₂ : S → ℂ), δ ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
    χ₂ z₀ = -χ₁ z₀ ∧ χ₁ z₀ ≠ 0 ∧
    f = δ • (χ₁ + χ₂) ∧ g = (χ₁ z₀ / 2) • (χ₁ - χ₂)

/-- Fourth solution family: there exist `c ≠ 0` and distinct exponentials `χ₁ ≠ χ₂` with
`χ₂ z₀ = χ₁ z₀ ≠ 0` such that `f = c • (χ₁ - χ₂)` and `g = (χ₁ z₀ / 2) • (χ₁ + χ₂)`. -/
def IsKannappanSineFamily4 (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (c : ℂ) (χ₁ χ₂ : S → ℂ), c ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
    χ₂ z₀ = χ₁ z₀ ∧ χ₁ z₀ ≠ 0 ∧
    f = c • (χ₁ - χ₂) ∧ g = (χ₁ z₀ / 2) • (χ₁ + χ₂)

/-- Fifth solution family: there exist `γ ≠ 0` and distinct exponentials `χ₁ ≠ χ₂` with
`χ₁ z₀ ≠ 0`, `χ₂ z₀ ≠ 0`, and `χ₁ z₀ • χ₁ ≠ χ₂ z₀ • χ₂` such that
`f = (2 * γ)⁻¹ • (χ₁ z₀ • χ₁ - χ₂ z₀ • χ₂)` and `g = (2 : ℂ)⁻¹ • (χ₁ z₀ • χ₁ + χ₂ z₀ • χ₂)`. -/
def IsKannappanSineFamily5 (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (γ : ℂ) (χ₁ χ₂ : S → ℂ), γ ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
    χ₁ z₀ ≠ 0 ∧ χ₂ z₀ ≠ 0 ∧ (χ₁ z₀) • χ₁ ≠ (χ₂ z₀) • χ₂ ∧
    f = (2 * γ)⁻¹ • ((χ₁ z₀) • χ₁ - (χ₂ z₀) • χ₂) ∧
    g = (2 : ℂ)⁻¹ • ((χ₁ z₀) • χ₁ + (χ₂ z₀) • χ₂)

/-- Sixth solution family: `S ≠ S^2 * z₀`, `g = 0`, and `f` vanishes on `S^2 * z₀` while
restricting to a non-zero function `fz₀ : S \ S^2 * z₀ → ℂ`. -/
def IsKannappanSineFamily6 (z₀ : S) (f g : S → ℂ) : Prop :=
  Set.univ ≠ sqSetMulRight Set.univ z₀ ∧ g = 0 ∧
    ∃ (fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ),
      fz₀ ≠ 0 ∧ f = outsideSqMulRightPiecewise z₀ fz₀

/-- Seventh solution family: there exist an exponential `χ` with `χ z₀ ≠ 0`, an additive
`A : S \ I_χ → ℂ`, and `ρ : P_χ → ℂ` satisfying conditions (I) and (II) such that
`g = χ z₀ • χ` and `f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ`. -/
def IsKannappanSineFamily7 (z₀ : S) (f g : S → ℂ) : Prop :=
  ∃ (χ : S → ℂ) (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0)
    (A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ) (ρ : ↥(primeResidual χ) → ℂ),
    IsAdditive A ∧ g = (χ z₀) • χ ∧ f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ ∧
    (∀ x ∈ zeroIdeal χ \ primeResidual χ, ∀ y ∉ zeroIdeal χ, f (x * y) = 0 ∧ f (y * x) = 0) ∧
    (∀ (p : ↥(primeResidual χ)) (u v : ↥(nonZeroSubsemigroup χ hχ.1)),
      ρ (mulLeftPrimeResidual hχ.1 p u) = ρ p * χ u.1 ∧
      ρ (mulRightPrimeResidual hχ.1 p v) = ρ p * χ v.1 ∧
      ρ (mulSandwichPrimeResidual hχ.1 p u v) = ρ p * χ (u.1 * v.1))

/-- Complete disjunction of the seven solution families (1)–(7) of the Kannappan-sine addition
law on a semigroup. -/
def IsKannappanSineSolutionFamily (z₀ : S) (f g : S → ℂ) : Prop :=
  IsKannappanSineFamily1 z₀ f g ∨
  IsKannappanSineFamily2 z₀ f g ∨
  IsKannappanSineFamily3 z₀ f g ∨
  IsKannappanSineFamily4 z₀ f g ∨
  IsKannappanSineFamily5 z₀ f g ∨
  IsKannappanSineFamily6 z₀ f g ∨
  IsKannappanSineFamily7 z₀ f g

theorem isKannappanSineSolutionFamily_def (z₀ : S) (f g : S → ℂ) :
    IsKannappanSineSolutionFamily z₀ f g =
      (IsKannappanSineFamily1 z₀ f g ∨
      IsKannappanSineFamily2 z₀ f g ∨
      IsKannappanSineFamily3 z₀ f g ∨
      IsKannappanSineFamily4 z₀ f g ∨
      IsKannappanSineFamily5 z₀ f g ∨
      IsKannappanSineFamily6 z₀ f g ∨
      IsKannappanSineFamily7 z₀ f g) := rfl

end SolutionFamilies

section ClassificationProof

variable {S : Type*} [Semigroup S]

private lemma kannappanSineLaw_of_family {z₀ : S} {f g : S → ℂ}
    (hfam : IsKannappanSineSolutionFamily z₀ f g) :
    IsKannappanSineLaw z₀ f g := by
  rcases hfam with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [isKannappanSineLaw_iff]
    intro x y
    rw [h1]
    simp
  · rcases h2 with ⟨b, χ, hb, hχ, _, rfl, rfl⟩
    rw [isKannappanSineLaw_iff]
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul, hχ.1 (x * y) z₀, hχ.1 x y]
    field_simp [hb]
    ring
  · rcases h3 with ⟨δ, χ₁, χ₂, _, hχ₁, hχ₂, _, hχ₂z₀, _, rfl, rfl⟩
    rw [isKannappanSineLaw_iff]
    intro x y
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      hχ₁.1 (x * y) z₀, hχ₁.1 x y, hχ₂.1 (x * y) z₀, hχ₂.1 x y, hχ₂z₀]
    ring
  · rcases h4 with ⟨c, χ₁, χ₂, _, hχ₁, hχ₂, _, hχ₂z₀, _, rfl, rfl⟩
    rw [isKannappanSineLaw_iff]
    intro x y
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      hχ₁.1 (x * y) z₀, hχ₁.1 x y, hχ₂.1 (x * y) z₀, hχ₂.1 x y, hχ₂z₀]
    ring
  · rcases h5 with ⟨γ, χ₁, χ₂, hγ, hχ₁, hχ₂, _, _, _, _, rfl, rfl⟩
    rw [isKannappanSineLaw_iff]
    intro x y
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      hχ₁.1 (x * y) z₀, hχ₁.1 x y, hχ₂.1 (x * y) z₀, hχ₂.1 x y]
    field_simp [hγ]
    ring
  · rcases h6 with ⟨_, rfl, fz₀, _, rfl⟩
    rw [isKannappanSineLaw_iff]
    intro x y
    have hmem : x * y * z₀ ∈ sqSetMulRight Set.univ z₀ :=
      mul_right_mem_sqSetMulRight_univ x y z₀
    rw [outsideSqMulRightPiecewise_of_mem z₀ fz₀ hmem]
    simp
  · rcases h7 with ⟨χ, hχ, hz₀, A, ρ, hA, rfl, hf_eq, hcond1, hcond2⟩
    have hspec : IsKannappanSpecialSineLaw z₀ χ f :=
      (isSpecialKannappanSineLaw_iff hχ hz₀).2 ⟨A, ρ, hA, hf_eq, hcond1, hcond2⟩
    rw [isKannappanSineLaw_iff]
    intro x y
    rw [isKannappanSpecialSineLaw_iff.1 hspec x y]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private lemma coeff_zero_of_pair_exponential_mul_eq {χ₁ χ₂ : S → ℂ}
    (hχ₁ : IsExponential χ₁) (hχ₂ : IsExponential χ₂) (hne : χ₁ ≠ χ₂)
    {c₁ c₂ : ℂ} (heq : ∀ x y : S, c₁ * χ₁ (x * y) + c₂ * χ₂ (x * y) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hlin := linearIndependent_pair_iff_comb.1 (linearIndependent_pair_isExponential hχ₁ hχ₂ hne)
  have hy : ∀ y : S, c₁ * χ₁ y = 0 ∧ c₂ * χ₂ y = 0 := by
    intro y
    have hcomb : (c₁ * χ₁ y) • χ₁ + (c₂ * χ₂ y) • χ₂ = 0 := by
      ext x
      have h0 := heq x y
      rw [hχ₁.1 x y, hχ₂.1 x y] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination h0
    exact hlin (c₁ * χ₁ y) (c₂ * χ₂ y) hcomb
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S, χ₁ y₁ ≠ 0 := by simpa [funext_iff] using hχ₁.2
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : S, χ₂ y₂ ≠ 0 := by simpa [funext_iff] using hχ₂.2
  exact ⟨(mul_eq_zero.1 (hy y₁).1).resolve_right hy₁,
    (mul_eq_zero.1 (hy y₂).2).resolve_right hy₂⟩

private lemma kannappanSineLaw_linearDependent {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hf0 : f ≠ 0) (hdep : ¬ LinearIndependent ℂ ![f, g]) :
    IsKannappanSineSolutionFamily z₀ f g := by
  rw [linearIndependent_pair_iff_comb] at hdep
  push Not at hdep
  obtain ⟨a, b₀, hab, hne⟩ := hdep
  have hb₀ : b₀ ≠ 0 := by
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
  let b : ℂ := -a / b₀
  have hg_eq : g = b • f := by
    ext x
    have hx := congrFun hab x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    dsimp only [b]
    calc
      g x = (b₀ * g x) / b₀ := (mul_div_cancel_left₀ (g x) hb₀).symm
      _ = (-a * f x) / b₀ := by
        congr 1
        linear_combination hx
      _ = (-a / b₀) * f x := by ring
  by_cases hb : b = 0
  · have hg0 : g = 0 := by rw [hg_eq, hb, zero_smul]
    have hf_sq_z₀ : ∀ x y : S, f (x * y * z₀) = 0 := by
      intro x y
      rw [isKannappanSineLaw_iff.1 hsol x y, hg0]
      simp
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
      exact hx₀ (congrFun h0 ⟨x₀, ⟨Set.mem_univ x₀, hx₀_notMem⟩⟩)
    have hf_piece : f = outsideSqMulRightPiecewise z₀ fz₀ := by
      ext x
      by_cases hx : x ∈ sqSetMulRight Set.univ z₀
      · rw [outsideSqMulRightPiecewise_of_mem z₀ fz₀ hx, hf_mem_zero x hx]
      · rw [outsideSqMulRightPiecewise_of_notMem z₀ fz₀ hx]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hset_ne, hg0, fz₀, hfz₀_ne, hf_piece⟩)))))
  · let h : S → ℂ := (2 * b) • f
    have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
    have hh0 : h ≠ 0 := by
      intro h0
      apply hf0
      ext x
      have hx := congrFun h0 x
      simp only [h, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      exact (mul_eq_zero.1 hx).resolve_left h2b
    have hhmul : IsKannappanMulLaw z₀ h := by
      rw [isKannappanMulLaw_iff]
      intro x y
      simp only [h, Pi.smul_apply, smul_eq_mul, isKannappanSineLaw_iff.1 hsol x y, hg_eq]
      ring
    obtain ⟨χ, hχ, hχz₀, hh_eq⟩ := (isKannappanMulLaw_iff_of_ne_zero hh0).1 hhmul
    have hf_eq : f = (χ z₀ / (2 * b)) • χ := by
      ext x
      have hx := congrFun hh_eq x
      simp only [h, Pi.smul_apply, smul_eq_mul] at hx ⊢
      calc
        f x = ((2 * b) * f x) / (2 * b) := (mul_div_cancel_left₀ (f x) h2b).symm
        _ = (χ z₀ * χ x) / (2 * b) := by rw [hx]
        _ = (χ z₀ / (2 * b)) * χ x := by ring
    have hg_eq' : g = (χ z₀ / 2) • χ := by
      ext x
      rw [hg_eq, hf_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hb]
    exact Or.inr (Or.inl ⟨b, χ, hb, hχ, hχz₀, hf_eq, hg_eq'⟩)

private lemma kannappanSineLaw_case1_subcase1 {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hf0 : f ≠ 0) (hfz₀ : f z₀ = 0)
    (hfz₀2 : f (z₀ * z₀) = 0) (hlin : LinearIndependent ℂ ![f, g]) :
    IsKannappanSineSolutionFamily z₀ f g := by
  have hgz₀ : g z₀ ≠ 0 := hsol.apply_right_ne_zero_of_linearIndependent hfz₀ hlin
  have hgz₀2 : g (z₀ * z₀) ≠ 0 := hsol.apply_sq_ne_zero_of_apply_sq_eq_zero hfz₀ hfz₀2 hlin
  let α : ℂ := g z₀ / g (z₀ * z₀)
  have hα : α ≠ 0 := div_ne_zero hgz₀ hgz₀2
  have hsine : IsSineAddLaw f (α • g) := by
    rw [isSineAddLaw_iff]
    intro x y
    have h0 := hsol.eq_of_apply_right_eq_zero hfz₀ x y
    rw [hfz₀2, zero_mul, sub_zero] at h0
    simp only [α, Pi.smul_apply, smul_eq_mul]
    calc
      f (x * y) = (g (z₀ * z₀) * f (x * y)) / g (z₀ * z₀) :=
        (mul_div_cancel_left₀ (f (x * y)) hgz₀2).symm
      _ = (g z₀ * (f x * g y + f y * g x)) / g (z₀ * z₀) := by rw [h0]
      _ = f x * ((g z₀ / g (z₀ * z₀)) * g y) + f y * ((g z₀ / g (z₀ * z₀)) * g x) := by ring
  have hlin_α : LinearIndependent ℂ ![f, α • g] := by
    rw [linearIndependent_pair_iff_comb] at hlin ⊢
    intro a b hab
    have hab' : a • f + (b * α) • g = 0 := by
      ext x
      have hx := congrFun hab x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    have hpair := hlin a (b * α) hab'
    exact ⟨hpair.1, (mul_eq_zero.1 hpair.2).resolve_right hα⟩
  rcases isSineAddLaw_of_linearIndependent hsine hlin_α with
    ⟨c, χ₁, χ₂, hc, hχ₁, hχ₂, hne, hf_eq, hαg_eq⟩ | ⟨χ, hχ, hαg_eq, hf_add⟩
  · have hg_eq : g = (2 * α)⁻¹ • (χ₁ + χ₂) := by
      ext x
      have hx := congrFun hαg_eq x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
      calc
        g x = (α * g x) / α := (mul_div_cancel_left₀ (g x) hα).symm
        _ = ((2 : ℂ)⁻¹ * (χ₁ x + χ₂ x)) / α := by rw [hx]
        _ = (2 * α)⁻¹ * (χ₁ x + χ₂ x) := by ring
    have hcoeff : ∀ x y : S,
        (c * χ₁ z₀ - c / α) * χ₁ (x * y) + (-(c * χ₂ z₀ - c / α)) * χ₂ (x * y) = 0 := by
      intro x y
      have h0 := isKannappanSineLaw_iff.1 hsol x y
      rw [hf_eq, hg_eq] at h0
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        hχ₁.1 (x * y) z₀, hχ₁.1 x y, hχ₂.1 (x * y) z₀, hχ₂.1 x y] at h0
      have h1 : (2 * α) * (c * (χ₁ x * χ₁ y * χ₁ z₀ - χ₂ x * χ₂ y * χ₂ z₀)) =
          (2 * α) * (c * (χ₁ x - χ₂ x) * ((2 * α)⁻¹ * (χ₁ y + χ₂ y)) +
            c * (χ₁ y - χ₂ y) * ((2 * α)⁻¹ * (χ₁ x + χ₂ x))) := congrArg ((2 * α) * ·) h0
      have h2 : (2 * α) * ((c * χ₁ z₀ - c / α) * (χ₁ x * χ₁ y) +
          (-(c * χ₂ z₀ - c / α)) * (χ₂ x * χ₂ y)) = 0 := by
        calc
          (2 * α) * ((c * χ₁ z₀ - c / α) * (χ₁ x * χ₁ y) +
              (-(c * χ₂ z₀ - c / α)) * (χ₂ x * χ₂ y)) =
              (2 * α) * (c * (χ₁ x * χ₁ y * χ₁ z₀ - χ₂ x * χ₂ y * χ₂ z₀)) -
                2 * c * (χ₁ x * χ₁ y - χ₂ x * χ₂ y) := by
            field_simp [hα]
            ring
          _ = (2 * α) * (c * (χ₁ x - χ₂ x) * ((2 * α)⁻¹ * (χ₁ y + χ₂ y)) +
                c * (χ₁ y - χ₂ y) * ((2 * α)⁻¹ * (χ₁ x + χ₂ x))) -
                2 * c * (χ₁ x * χ₁ y - χ₂ x * χ₂ y) := by rw [h1]
          _ = 0 := by
            field_simp [hα]
            ring
      rw [hχ₁.1 x y, hχ₂.1 x y]
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hα)
    obtain ⟨h1, h2⟩ := coeff_zero_of_pair_exponential_mul_eq hχ₁ hχ₂ hne hcoeff
    have hχ₁z₀ : χ₁ z₀ = α⁻¹ := by
      have h1' : c * (χ₁ z₀ - α⁻¹) = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1').resolve_left hc)
    have hχ₂z₀ : χ₂ z₀ = α⁻¹ := by
      have h2' : (-c) * (χ₂ z₀ - α⁻¹) = 0 := by linear_combination h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2').resolve_left (neg_ne_zero.2 hc))
    have hg_eq' : g = (χ₁ z₀ / 2) • (χ₁ + χ₂) := by
      rw [hg_eq, hχ₁z₀]
      ext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, χ₁, χ₂, hc, hχ₁, hχ₂, hne, hχ₂z₀.trans hχ₁z₀.symm,
        hχ₁z₀ ▸ inv_ne_zero hα, hf_eq, hg_eq'⟩)))
  · have hg_eq : g = α⁻¹ • χ := by
      ext x
      have hx := congrFun hαg_eq x
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      calc
        g x = (α * g x) / α := (mul_div_cancel_left₀ (g x) hα).symm
        _ = χ x / α := by rw [hx]
        _ = α⁻¹ * χ x := by ring
    have hχz₀ : χ z₀ ≠ 0 := by
      have hx := congrFun hαg_eq z₀
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [← hx]
      exact mul_ne_zero hα hgz₀
    have hrel : ∀ x y : S, (χ z₀ - α⁻¹) * (f x * χ y + f y * χ x) = 0 := by
      intro x y
      have h1 : f ((x * y) * z₀) = (f x * χ y + f y * χ x) * χ z₀ := by
        rw [hf_add (x * y) z₀, hf_add x y, hfz₀, zero_mul, add_zero]
      have h2 : f (x * y * z₀) = α⁻¹ * (f x * χ y + f y * χ x) := by
        rw [isKannappanSineLaw_iff.1 hsol x y, hg_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h2] at h1
      linear_combination -h1
    have hprod_ne : ∃ x₀ y₀ : S, f x₀ * χ y₀ + f y₀ * χ x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, f x₀ ≠ 0 := by simpa [funext_iff] using hf0
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, χ y₀ ≠ 0 := by simpa [funext_iff] using hχ.2
      have hself : f x₀ * χ x₀ = 0 := by
        have h2 : (2 : ℂ) * (f x₀ * χ x₀) = 0 := by linear_combination hall x₀ x₀
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
      have hχx₀ : χ x₀ = 0 := (mul_eq_zero.1 hself).resolve_left hx₀
      have hxy : f x₀ * χ y₀ = 0 := by
        have h0 := hall x₀ y₀
        rw [hχx₀, mul_zero, add_zero] at h0
        exact h0
      exact mul_ne_zero hx₀ hy₀ hxy
    obtain ⟨x₀, y₀, hxy₀⟩ := hprod_ne
    have hχz₀_eq : χ z₀ = α⁻¹ := sub_eq_zero.1 ((mul_eq_zero.1 (hrel x₀ y₀)).resolve_right hxy₀)
    have hg_eq' : g = (χ z₀) • χ := by rw [hg_eq, hχz₀_eq]
    have hspec : IsKannappanSpecialSineLaw z₀ χ f := by
      rw [isKannappanSpecialSineLaw_iff]
      intro x y
      rw [isKannappanSineLaw_iff.1 hsol x y, hg_eq']
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨A, ρ, hA, hf_dec, hcond1, hcond2⟩ := (isSpecialKannappanSineLaw_iff hχ hχz₀).1 hspec
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨χ, hχ, hχz₀, A, ρ, hA, hg_eq', hf_dec, hcond1, hcond2⟩)))))

private lemma kannappanSineLaw_case1_subcase2 {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ = 0)
    (hfz₀2 : f (z₀ * z₀) ≠ 0) (hlin : LinearIndependent ℂ ![f, g]) :
    IsKannappanSineSolutionFamily z₀ f g := by
  have hgz₀ : g z₀ ≠ 0 := hsol.apply_right_ne_zero_of_linearIndependent hfz₀ hlin
  have hgz₀2 : g (z₀ * z₀) = 0 := hsol.apply_sq_eq_zero_of_apply_sq_ne_zero hfz₀ hfz₀2
  let β : ℂ := g z₀ / f (z₀ * z₀)
  have hβ : β ≠ 0 := div_ne_zero hgz₀ hfz₀2
  have hsine : IsSineAddLaw g (β • f) := by
    rw [isSineAddLaw_iff]
    intro x y
    have h0 := hsol.eq_of_apply_right_eq_zero hfz₀ x y
    rw [hgz₀2, zero_mul] at h0
    simp only [β, Pi.smul_apply, smul_eq_mul]
    calc
      g (x * y) = (f (z₀ * z₀) * g (x * y)) / f (z₀ * z₀) :=
        (mul_div_cancel_left₀ (g (x * y)) hfz₀2).symm
      _ = (g z₀ * (f x * g y + f y * g x)) / f (z₀ * z₀) := by
        congr 1
        linear_combination h0
      _ = g x * ((g z₀ / f (z₀ * z₀)) * f y) + g y * ((g z₀ / f (z₀ * z₀)) * f x) := by ring
  have hlin_β : LinearIndependent ℂ ![g, β • f] := by
    rw [linearIndependent_pair_iff_comb] at hlin ⊢
    intro a b hab
    have hab' : (b * β) • f + a • g = 0 := by
      ext x
      have hx := congrFun hab x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    have hpair := hlin (b * β) a hab'
    exact ⟨hpair.2, (mul_eq_zero.1 hpair.1).resolve_right hβ⟩
  rcases isSineAddLaw_of_linearIndependent hsine hlin_β with
    ⟨c, χ₁, χ₂, hc, hχ₁, hχ₂, hne, hg_eq, hβf_eq⟩ | ⟨χ, hχ, hβf_eq, _⟩
  · have hf_eq : f = (2 * β)⁻¹ • (χ₁ + χ₂) := by
      ext x
      have hx := congrFun hβf_eq x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
      calc
        f x = (β * f x) / β := (mul_div_cancel_left₀ (f x) hβ).symm
        _ = ((2 : ℂ)⁻¹ * (χ₁ x + χ₂ x)) / β := by rw [hx]
        _ = (2 * β)⁻¹ * (χ₁ x + χ₂ x) := by ring
    let δ : ℂ := (2 * β)⁻¹
    have hδ : δ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hβ)
    have hcoeff : ∀ x y : S,
        (δ * χ₁ z₀ - c / β) * χ₁ (x * y) + (δ * χ₂ z₀ + c / β) * χ₂ (x * y) = 0 := by
      intro x y
      have h0 := isKannappanSineLaw_iff.1 hsol x y
      rw [hf_eq, hg_eq] at h0
      simp only [δ, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        hχ₁.1 (x * y) z₀, hχ₁.1 x y, hχ₂.1 (x * y) z₀, hχ₂.1 x y] at h0 ⊢
      have h1 : (2 * β) * ((2 * β)⁻¹ * (χ₁ x * χ₁ y * χ₁ z₀ + χ₂ x * χ₂ y * χ₂ z₀)) =
          (2 * β) * ((2 * β)⁻¹ * (χ₁ x + χ₂ x) * (c * (χ₁ y - χ₂ y)) +
            (2 * β)⁻¹ * (χ₁ y + χ₂ y) * (c * (χ₁ x - χ₂ x))) := congrArg ((2 * β) * ·) h0
      have h2 : (2 * β) * (((2 * β)⁻¹ * χ₁ z₀ - c / β) * (χ₁ x * χ₁ y) +
          ((2 * β)⁻¹ * χ₂ z₀ + c / β) * (χ₂ x * χ₂ y)) = 0 := by
        calc
          (2 * β) * (((2 * β)⁻¹ * χ₁ z₀ - c / β) * (χ₁ x * χ₁ y) +
              ((2 * β)⁻¹ * χ₂ z₀ + c / β) * (χ₂ x * χ₂ y)) =
              (2 * β) * ((2 * β)⁻¹ * (χ₁ x * χ₁ y * χ₁ z₀ + χ₂ x * χ₂ y * χ₂ z₀)) -
                2 * c * (χ₁ x * χ₁ y - χ₂ x * χ₂ y) := by
            field_simp [hβ]
            ring
          _ = (2 * β) * ((2 * β)⁻¹ * (χ₁ x + χ₂ x) * (c * (χ₁ y - χ₂ y)) +
                (2 * β)⁻¹ * (χ₁ y + χ₂ y) * (c * (χ₁ x - χ₂ x))) -
                2 * c * (χ₁ x * χ₁ y - χ₂ x * χ₂ y) := by rw [h1]
          _ = 0 := by
            field_simp [hβ]
            ring
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hβ)
    obtain ⟨h1, h2⟩ := coeff_zero_of_pair_exponential_mul_eq hχ₁ hχ₂ hne hcoeff
    have hχ₁z₀ : χ₁ z₀ = 2 * c := by
      have h1' : δ * (χ₁ z₀ - 2 * c) = 0 := by
        dsimp only [δ] at h1 ⊢
        calc
          (2 * β)⁻¹ * (χ₁ z₀ - 2 * c) = (2 * β)⁻¹ * χ₁ z₀ - c / β := by
            field_simp [hβ]
          _ = 0 := h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1').resolve_left hδ)
    have hχ₂z₀ : χ₂ z₀ = -(2 * c) := by
      have h2' : δ * (χ₂ z₀ + 2 * c) = 0 := by
        dsimp only [δ] at h2 ⊢
        calc
          (2 * β)⁻¹ * (χ₂ z₀ + 2 * c) = (2 * β)⁻¹ * χ₂ z₀ + c / β := by
            field_simp [hβ]
          _ = 0 := h2
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h2').resolve_left hδ)
    have hg_eq' : g = (χ₁ z₀ / 2) • (χ₁ - χ₂) := by
      rw [hg_eq, hχ₁z₀]
      ext x
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    exact Or.inr (Or.inr (Or.inl
      ⟨δ, χ₁, χ₂, hδ, hχ₁, hχ₂, hne, hχ₂z₀.trans (congrArg Neg.neg hχ₁z₀.symm),
        hχ₁z₀ ▸ mul_ne_zero two_ne_zero hc, hf_eq, hg_eq'⟩))
  · exfalso
    have hχz₀ : χ z₀ = 0 := by
      have hx := congrFun hβf_eq z₀
      simp only [Pi.smul_apply, smul_eq_mul, hfz₀, mul_zero] at hx
      exact hx.symm
    have hskew : ∀ x y : S, χ x * g y + χ y * g x = 0 := by
      intro x y
      have h0 := isKannappanSineLaw_iff.1 hsol x y
      have hxyz₀ : β * f (x * y * z₀) = 0 := by
        have hx := congrFun hβf_eq (x * y * z₀)
        simp only [Pi.smul_apply, smul_eq_mul, hχ.1 (x * y) z₀, hχz₀, mul_zero] at hx
        exact hx
      have hfx : β * f x = χ x := by
        have hx := congrFun hβf_eq x
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        exact hx
      have hfy : β * f y = χ y := by
        have hy := congrFun hβf_eq y
        simp only [Pi.smul_apply, smul_eq_mul] at hy
        exact hy
      have h1 : β * f (x * y * z₀) = (β * f x) * g y + (β * f y) * g x := by
        rw [h0]
        ring
      rw [hxyz₀, hfx, hfy] at h1
      exact h1.symm
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by simpa [funext_iff] using hχ.2
    have hgx₀ : g x₀ = 0 := by
      have h2 : (2 : ℂ) * χ x₀ * g x₀ = 0 := by linear_combination hskew x₀ x₀
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hx₀)
    have h0 := hskew x₀ z₀
    rw [hgx₀, mul_zero, add_zero] at h0
    exact hgz₀ ((mul_eq_zero.1 h0).resolve_left hx₀)

private lemma kannappanSineLaw_case2 {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hfz₀ : f z₀ ≠ 0) (hlin : LinearIndependent ℂ ![f, g]) :
    IsKannappanSineSolutionFamily z₀ f g := by
  have hlin' := linearIndependent_pair_iff_comb.1 hlin
  obtain ⟨γ, hγ_eq⟩ := hsol.exists_sq_eq_of_apply_right_ne_zero hfz₀
  have hplus_mul : IsKannappanMulLaw z₀ (g + γ • f) := by
    rw [isKannappanMulLaw_iff]
    intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      isKannappanSineLaw_iff.1 hsol x y, hγ_eq x y]
    ring
  have hminus_mul : IsKannappanMulLaw z₀ (g - γ • f) := by
    rw [isKannappanMulLaw_iff]
    intro x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      isKannappanSineLaw_iff.1 hsol x y, hγ_eq x y]
    ring
  have hplus_ne : g + γ • f ≠ 0 := by
    intro h0
    have hcomb : γ • f + (1 : ℂ) • g = 0 := by
      ext x
      have hx := congrFun h0 x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    exact one_ne_zero (hlin' γ 1 hcomb).2
  have hminus_ne : g - γ • f ≠ 0 := by
    intro h0
    have hcomb : (-γ) • f + (1 : ℂ) • g = 0 := by
      ext x
      have hx := congrFun h0 x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    exact one_ne_zero (hlin' (-γ) 1 hcomb).2
  obtain ⟨χ₁, hχ₁, hχ₁z₀, h1_eq⟩ := (isKannappanMulLaw_iff_of_ne_zero hplus_ne).1 hplus_mul
  obtain ⟨χ₂, hχ₂, hχ₂z₀, h2_eq⟩ := (isKannappanMulLaw_iff_of_ne_zero hminus_ne).1 hminus_mul
  have hg_eq : g = (2 : ℂ)⁻¹ • ((χ₁ z₀) • χ₁ + (χ₂ z₀) • χ₂) := by
    ext x
    have h1 := congrFun h1_eq x
    have h2 := congrFun h2_eq x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * (h1 + h2)
  have h2γf : (2 * γ) • f = (χ₁ z₀) • χ₁ - (χ₂ z₀) • χ₂ := by
    ext x
    have h1 := congrFun h1_eq x
    have h2 := congrFun h2_eq x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 - h2
  by_cases hscaled_ne : (χ₁ z₀) • χ₁ ≠ (χ₂ z₀) • χ₂
  · have hγ0 : γ ≠ 0 := by
      intro hγ
      subst hγ
      apply hscaled_ne
      apply sub_eq_zero.1
      rw [← h2γf]
      ext x
      simp
    have hχ_ne : χ₁ ≠ χ₂ := by
      intro heq
      subst heq
      apply hscaled_ne
      rfl
    have hf_eq : f = (2 * γ)⁻¹ • ((χ₁ z₀) • χ₁ - (χ₂ z₀) • χ₂) := by
      ext x
      have hx := congrFun h2γf x
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx ⊢
      have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ0
      calc
        f x = ((2 * γ) * f x) / (2 * γ) := (mul_div_cancel_left₀ (f x) h2γ).symm
        _ = (χ₁ z₀ * χ₁ x - χ₂ z₀ * χ₂ x) / (2 * γ) := by rw [hx]
        _ = (2 * γ)⁻¹ * (χ₁ z₀ * χ₁ x - χ₂ z₀ * χ₂ x) := by ring
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨γ, χ₁, χ₂, hγ0, hχ₁, hχ₂, hχ_ne, hχ₁z₀, hχ₂z₀, hscaled_ne, hf_eq, hg_eq⟩))))
  · push Not at hscaled_ne
    have hχ_eq : χ₁ = χ₂ := by
      by_contra hne
      have hcomb : (χ₁ z₀) • χ₁ + (-χ₂ z₀) • χ₂ = 0 := by
        ext x
        have hx := congrFun hscaled_ne x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
        linear_combination hx
      exact hχ₁z₀
        ((linearIndependent_pair_iff_comb.1 (linearIndependent_pair_isExponential hχ₁ hχ₂ hne))
          (χ₁ z₀) (-χ₂ z₀) hcomb).1
    subst hχ_eq
    have hg_eq' : g = (χ₁ z₀) • χ₁ := by
      ext x
      rw [hg_eq]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hspec : IsKannappanSpecialSineLaw z₀ χ₁ f := by
      rw [isKannappanSpecialSineLaw_iff]
      intro x y
      rw [isKannappanSineLaw_iff.1 hsol x y, hg_eq']
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨A, ρ, hA, hf_dec, hcond1, hcond2⟩ := (isSpecialKannappanSineLaw_iff hχ₁ hχ₁z₀).1 hspec
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨χ₁, hχ₁, hχ₁z₀, A, ρ, hA, hg_eq', hf_dec, hcond1, hcond2⟩)))))

private lemma kannappanSineLaw_forward {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) :
    IsKannappanSineSolutionFamily z₀ f g := by
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · by_cases hlin : LinearIndependent ℂ ![f, g]
    · by_cases hfz₀ : f z₀ = 0
      · by_cases hfz₀2 : f (z₀ * z₀) = 0
        · exact kannappanSineLaw_case1_subcase1 hsol hf0 hfz₀ hfz₀2 hlin
        · exact kannappanSineLaw_case1_subcase2 hsol hfz₀ hfz₀2 hlin
      · exact kannappanSineLaw_case2 hsol hfz₀ hlin
    · exact kannappanSineLaw_linearDependent hsol hf0 hlin

/-- A pair `(f, g)` of complex-valued functions on a semigroup `S` solves the Kannappan-sine
addition law `f (x * y * z₀) = f x * g y + f y * g x` if and only if `(f, g)` belongs to one of
the seven solution families (1)–(7) of `IsKannappanSineSolutionFamily z₀ f g`. -/
theorem isKannappanSineLaw_iff_solutionFamily {z₀ : S} {f g : S → ℂ} :
    IsKannappanSineLaw z₀ f g ↔ IsKannappanSineSolutionFamily z₀ f g :=
  ⟨kannappanSineLaw_forward, kannappanSineLaw_of_family⟩

/-- In any of the solution families (2), (3), (4), (5), or (7), both `f` and `g` are abelian
functions on `S`. -/
theorem isAbelian_of_kannappanSineFamily_two_to_five_or_seven {z₀ : S} {f g : S → ℂ}
    (hfam : IsKannappanSineFamily2 z₀ f g ∨ IsKannappanSineFamily3 z₀ f g ∨
      IsKannappanSineFamily4 z₀ f g ∨ IsKannappanSineFamily5 z₀ f g ∨
      IsKannappanSineFamily7 z₀ f g) :
    IsAbelian f ∧ IsAbelian g := by
  rcases hfam with h2 | h3 | h4 | h5 | h7
  · rcases h2 with ⟨b, χ, _, hχ, _, rfl, rfl⟩
    exact ⟨hχ.1.isAbelian.smul _, hχ.1.isAbelian.smul _⟩
  · rcases h3 with ⟨δ, χ₁, χ₂, _, hχ₁, hχ₂, _, _, _, rfl, rfl⟩
    exact ⟨(hχ₁.1.isAbelian.add hχ₂.1.isAbelian).smul _,
      (hχ₁.1.isAbelian.sub hχ₂.1.isAbelian).smul _⟩
  · rcases h4 with ⟨c, χ₁, χ₂, _, hχ₁, hχ₂, _, _, _, rfl, rfl⟩
    exact ⟨(hχ₁.1.isAbelian.sub hχ₂.1.isAbelian).smul _,
      (hχ₁.1.isAbelian.add hχ₂.1.isAbelian).smul _⟩
  · rcases h5 with ⟨γ, χ₁, χ₂, _, hχ₁, hχ₂, _, _, _, _, rfl, rfl⟩
    exact ⟨((hχ₁.1.isAbelian.smul _).sub (hχ₂.1.isAbelian.smul _)).smul _,
      ((hχ₁.1.isAbelian.smul _).add (hχ₂.1.isAbelian.smul _)).smul _⟩
  · rcases h7 with ⟨χ, hχ, hz₀, A, ρ, hA, rfl, hf_eq, hcond1, hcond2⟩
    have hspec : IsKannappanSpecialSineLaw z₀ χ f :=
      (isSpecialKannappanSineLaw_iff hχ hz₀).2 ⟨A, ρ, hA, hf_eq, hcond1, hcond2⟩
    exact ⟨hspec.isAbelian hχ hz₀, hχ.1.isAbelian.smul _⟩

end ClassificationProof

section TopologicalContinuity

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

private lemma continuous_exponentials_of_continuous_linear_comb {χ₁ χ₂ : S → ℂ}
    (hχ₁ : IsExponential χ₁) (hχ₂ : IsExponential χ₂) (hne : χ₁ ≠ χ₂)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcont : Continuous (fun x : S ↦ c₁ * χ₁ x + c₂ * χ₂ x)) :
    Continuous χ₁ ∧ Continuous χ₂ := by
  obtain ⟨a, ha⟩ : ∃ a : S, χ₁ a ≠ χ₂ a := by simpa [funext_iff] using hne
  have hdiff_ne : χ₁ a - χ₂ a ≠ 0 := sub_ne_zero.2 ha
  have hdenom : c₁ * (χ₁ a - χ₂ a) ≠ 0 := mul_ne_zero hc₁ hdiff_ne
  let L : S → ℂ := fun x ↦ c₁ * χ₁ x + c₂ * χ₂ x
  have hχ₁_eq : ∀ x : S, χ₁ x = (L (x * a) - χ₂ a * L x) / (c₁ * (χ₁ a - χ₂ a)) := by
    intro x
    dsimp only [L]
    rw [hχ₁.1 x a, hχ₂.1 x a]
    calc
      χ₁ x = (c₁ * (χ₁ a - χ₂ a) * χ₁ x) / (c₁ * (χ₁ a - χ₂ a)) :=
        (mul_div_cancel_left₀ (χ₁ x) hdenom).symm
      _ = (c₁ * (χ₁ x * χ₁ a) + c₂ * (χ₂ x * χ₂ a) - χ₂ a * (c₁ * χ₁ x + c₂ * χ₂ x)) /
            (c₁ * (χ₁ a - χ₂ a)) := by
        congr 1
        ring
  have hχ₁_cont : Continuous χ₁ := by
    have hshift : Continuous (fun x : S ↦ L (x * a)) := hcont.comp (continuous_mul_const a)
    have hnum : Continuous (fun x : S ↦ L (x * a) - χ₂ a * L x) :=
      hshift.sub (continuous_const.mul hcont)
    have hquot : Continuous (fun x : S ↦ (L (x * a) - χ₂ a * L x) / (c₁ * (χ₁ a - χ₂ a))) :=
      hnum.div_const (c₁ * (χ₁ a - χ₂ a))
    exact (continuous_congr hχ₁_eq).2 hquot
  have hχ₂_eq : ∀ x : S, χ₂ x = (L x - c₁ * χ₁ x) / c₂ := by
    intro x
    dsimp only [L]
    calc
      χ₂ x = (c₂ * χ₂ x) / c₂ := (mul_div_cancel_left₀ (χ₂ x) hc₂).symm
      _ = (c₁ * χ₁ x + c₂ * χ₂ x - c₁ * χ₁ x) / c₂ := by
        congr 1
        ring
  have hχ₂_cont : Continuous χ₂ := by
    have hnum : Continuous (fun x : S ↦ L x - c₁ * χ₁ x) :=
      hcont.sub (continuous_const.mul hχ₁_cont)
    exact (continuous_congr hχ₂_eq).2 (hnum.div_const c₂)
  exact ⟨hχ₁_cont, hχ₂_cont⟩

/-- On a topological semigroup `S`, if `(f, g)` solves `IsKannappanSineLaw z₀ f g`, `f` is
continuous, and `f ≠ 0`, then `g` is continuous. -/
theorem IsKannappanSineLaw.continuous_right {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hf_cont : Continuous f) (hf0 : f ≠ 0) :
    Continuous g := by
  obtain ⟨a, ha⟩ : ∃ a : S, f a ≠ 0 := by simpa [funext_iff] using hf0
  have hg_formula : ∀ x : S, g x = (f (x * a * z₀) - g a * f x) / f a := by
    intro x
    have heq := isKannappanSineLaw_iff.1 hsol x a
    calc
      g x = (f x * g a + f a * g x - g a * f x) / f a := by
        field_simp [ha]
        ring
      _ = (f (x * a * z₀) - g a * f x) / f a := by rw [← heq]
  have hshift : Continuous (fun x : S ↦ f (x * a * z₀)) :=
    hf_cont.comp ((continuous_mul_const z₀).comp (continuous_mul_const a))
  have hnum : Continuous (fun x : S ↦ f (x * a * z₀) - g a * f x) :=
    hshift.sub (continuous_const.mul hf_cont)
  exact (continuous_congr hg_formula).2 (hnum.div_const (f a))

/-- On a topological semigroup `S`, if `(f, g)` solves `IsKannappanSineLaw z₀ f g` with `f`
continuous and `f ≠ 0`, then `g` is continuous and all witness functions (`χ`, `χ₁`, `χ₂`, `fz₀`,
`A`, `ρ`) in whichever non-zero family (2)–(7) `(f, g)` satisfies are continuous. -/
theorem IsKannappanSineLaw.continuous_witnesses {z₀ : S} {f g : S → ℂ}
    (hsol : IsKannappanSineLaw z₀ f g) (hf_cont : Continuous f) (hf0 : f ≠ 0) :
    Continuous g ∧
      (∀ {b : ℂ} {χ : S → ℂ}, b ≠ 0 → IsExponential χ → χ z₀ ≠ 0 →
        f = (χ z₀ / (2 * b)) • χ → Continuous χ) ∧
      (∀ {δ : ℂ} {χ₁ χ₂ : S → ℂ}, δ ≠ 0 → IsExponential χ₁ → IsExponential χ₂ → χ₁ ≠ χ₂ →
        f = δ • (χ₁ + χ₂) → Continuous χ₁ ∧ Continuous χ₂) ∧
      (∀ {c : ℂ} {χ₁ χ₂ : S → ℂ}, c ≠ 0 → IsExponential χ₁ → IsExponential χ₂ → χ₁ ≠ χ₂ →
        f = c • (χ₁ - χ₂) → Continuous χ₁ ∧ Continuous χ₂) ∧
      (∀ {γ : ℂ} {χ₁ χ₂ : S → ℂ}, γ ≠ 0 → IsExponential χ₁ → IsExponential χ₂ → χ₁ ≠ χ₂ →
        χ₁ z₀ ≠ 0 → χ₂ z₀ ≠ 0 → f = (2 * γ)⁻¹ • ((χ₁ z₀) • χ₁ - (χ₂ z₀) • χ₂) →
        Continuous χ₁ ∧ Continuous χ₂) ∧
      (∀ {fz₀ : ↥(Set.univ \ sqSetMulRight Set.univ z₀) → ℂ},
        f = outsideSqMulRightPiecewise z₀ fz₀ → Continuous fz₀) ∧
      (∀ {χ : S → ℂ} (hχ : IsExponential χ) (hz₀ : χ z₀ ≠ 0)
        {A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ} {ρ : ↥(primeResidual χ) → ℂ},
        g = (χ z₀) • χ → f = kannappanEbanksPiecewise hχ.1 hz₀ A ρ →
        Continuous χ ∧ Continuous A ∧ Continuous ρ) := by
  refine ⟨hsol.continuous_right hf_cont hf0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b χ hb _ hχz₀ hf_eq
    have hcoeff : χ z₀ / (2 * b) ≠ 0 := div_ne_zero hχz₀ (mul_ne_zero two_ne_zero hb)
    have hχ_eq : ∀ x : S, χ x = f x / (χ z₀ / (2 * b)) := by
      intro x
      rw [hf_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_div_cancel_left₀ (χ x) hcoeff).symm
    exact (continuous_congr hχ_eq).2 (hf_cont.div_const (χ z₀ / (2 * b)))
  · intro δ χ₁ χ₂ hδ hχ₁ hχ₂ hne hf_eq
    have hcomb : Continuous (fun x : S ↦ δ * χ₁ x + δ * χ₂ x) := by
      have heq : (fun x : S ↦ δ * χ₁ x + δ * χ₂ x) = f := by
        ext x
        rw [hf_eq]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rwa [heq]
    exact continuous_exponentials_of_continuous_linear_comb hχ₁ hχ₂ hne hδ hδ hcomb
  · intro c χ₁ χ₂ hc hχ₁ hχ₂ hne hf_eq
    have hcomb : Continuous (fun x : S ↦ c * χ₁ x + (-c) * χ₂ x) := by
      have heq : (fun x : S ↦ c * χ₁ x + (-c) * χ₂ x) = f := by
        ext x
        rw [hf_eq]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rwa [heq]
    exact continuous_exponentials_of_continuous_linear_comb hχ₁ hχ₂ hne hc (neg_ne_zero.2 hc) hcomb
  · intro γ χ₁ χ₂ hγ hχ₁ hχ₂ hne hχ₁z₀ hχ₂z₀ hf_eq
    have h2γ : (2 * γ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hγ)
    have hcomb : Continuous (fun x : S ↦ ((2 * γ)⁻¹ * χ₁ z₀) * χ₁ x +
        (-((2 * γ)⁻¹ * χ₂ z₀)) * χ₂ x) := by
      have heq : (fun x : S ↦ ((2 * γ)⁻¹ * χ₁ z₀) * χ₁ x +
          (-((2 * γ)⁻¹ * χ₂ z₀)) * χ₂ x) = f := by
        ext x
        rw [hf_eq]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rwa [heq]
    exact continuous_exponentials_of_continuous_linear_comb hχ₁ hχ₂ hne
      (mul_ne_zero h2γ hχ₁z₀) (neg_ne_zero.2 (mul_ne_zero h2γ hχ₂z₀)) hcomb
  · intro fz₀ hf_eq
    have hfz₀_eq : ∀ u : ↥(Set.univ \ sqSetMulRight Set.univ z₀), fz₀ u = f u.1 := by
      intro u
      rw [hf_eq, outsideSqMulRightPiecewise_of_notMem z₀ fz₀ u.2.2]
    exact (continuous_congr hfz₀_eq).2 (hf_cont.comp continuous_subtype_val)
  · intro χ hχ hz₀ A ρ hg_eq hf_eq
    have hspec : IsKannappanSpecialSineLaw z₀ χ f := by
      rw [isKannappanSpecialSineLaw_iff]
      intro x y
      rw [isKannappanSineLaw_iff.1 hsol x y, hg_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact hspec.continuous_witnesses hχ hz₀ hf_cont hf0 hf_eq

end TopologicalContinuity

section NonAbelianNonVacuity

/-- Non-vacuity sanity check on the non-commutative semigroup `Matrix (Fin 2) (Fin 2) ℂ` with
non-central shear matrix `z₀`: using the distinct exponentials `χ₁ = Matrix.det` and
`χ₂ = (Matrix.det ·) ^ 2` yields a non-trivial linearly independent solution `(f, g)` of
`IsKannappanSineLaw z₀ f g`. -/
theorem kannappanSineLaw_nonabelian_witness :
    let z₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let χ₁ : Matrix (Fin 2) (Fin 2) ℂ → ℂ := Matrix.det
    let χ₂ : Matrix (Fin 2) (Fin 2) ℂ → ℂ := fun M ↦ Matrix.det M ^ 2
    let f : Matrix (Fin 2) (Fin 2) ℂ → ℂ := (2 : ℂ)⁻¹ • (χ₁ - χ₂)
    let g : Matrix (Fin 2) (Fin 2) ℂ → ℂ := (2 : ℂ)⁻¹ • (χ₁ + χ₂)
    (∃ A : Matrix (Fin 2) (Fin 2) ℂ, z₀ * A ≠ A * z₀) ∧
      IsKannappanSineLaw z₀ f g ∧
      LinearIndependent ℂ ![f, g] := by
  dsimp only
  have hχ₁_mul : IsMultiplicative (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) := by
    rw [isMultiplicative_iff]
    intro A B
    exact Matrix.det_mul A B
  have hχ₂_mul : IsMultiplicative (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Matrix.det M ^ 2) := by
    rw [isMultiplicative_iff]
    intro A B
    rw [Matrix.det_mul]
    ring
  have hdet1 : Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := Matrix.det_one
  have hdet2 : Matrix.det ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 4 := by
    simp
    norm_num
  have hχ₁_exp : IsExponential (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) := by
    refine ⟨hχ₁_mul, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1
    simp [hdet1] at h1
  have hχ₂_exp : IsExponential (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ Matrix.det M ^ 2) := by
    refine ⟨hχ₂_mul, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1
    simp [hdet1] at h1
  have hχ_ne : (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) ≠ fun M ↦ Matrix.det M ^ 2 := by
    intro heq
    have h2 := congrFun heq ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    simp only [hdet2] at h2
    norm_num at h2
  have hdet_z₀ : Matrix.det (Matrix.of ![![1, 1], ![0, 1]] :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp [Matrix.det_fin_two]
  refine ⟨⟨Matrix.of ![![0, 0], ![1, 0]], ?_⟩, ?_, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · apply kannappanSineLaw_of_family
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(2 : ℂ)⁻¹, Matrix.det,
      fun M ↦ Matrix.det M ^ 2, ?_, hχ₁_exp, hχ₂_exp, hχ_ne, ?_, ?_, rfl, ?_⟩)))
    · norm_num
    · simp [hdet_z₀]
    · simp [hdet_z₀]
    · ext M
      simp only [hdet_z₀, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
  · rw [linearIndependent_pair_iff_comb]
    intro a b hab
    have hlin := linearIndependent_pair_iff_comb.1
      (linearIndependent_pair_isExponential hχ₁_exp hχ₂_exp hχ_ne)
    have hcomb : ((2 : ℂ)⁻¹ * (a + b)) • (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) +
        ((2 : ℂ)⁻¹ * (b - a)) • (fun M ↦ Matrix.det M ^ 2) = 0 := by
      ext M
      have hM := congrFun hab M
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hM ⊢
      linear_combination hM
    obtain ⟨h1, h2⟩ := hlin ((2 : ℂ)⁻¹ * (a + b)) ((2 : ℂ)⁻¹ * (b - a)) hcomb
    have ha : a = 0 := by linear_combination h1 - h2
    have hb : b = 0 := by linear_combination h1 + h2
    exact ⟨ha, hb⟩

end NonAbelianNonVacuity

end Papers.arxiv_2304_14146
