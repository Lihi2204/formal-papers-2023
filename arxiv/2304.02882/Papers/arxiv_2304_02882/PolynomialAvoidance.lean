module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2304_02882.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Interval.Set.Infinite
import Papers.arxiv_2304_02882.HighDimGraph

/-!
# Polynomial Curves: Finite-Type Characterization, Infinite-Type Avoidance, and Examples

This module formalizes polynomial curves in `EuclideanSpace ℝ (Fin d)`, hyperplane containment,
the four-way equivalence of statements (2)–(5) of the polynomial characterization theorem,
avoidability of infinite-type polynomial curves via rotated high-dimensional Hölder graphs, the
linear-independence / shared-zero criterion, and the three concrete `d = 3` examples.

## Main declarations

- **Polynomial curves and hyperplanes**:
  - `polyCurveEval`, `polyCurveEval_def`,
    `polyCurveEval_apply`, `isSmoothCurveOn_polyCurveEval`.
  - `IsPolynomialCurve`, `isPolynomialCurve_def`,
    `isPolynomialCurve_iff`, `IsPolynomialCurve.isSmoothCurve`.
  - `InHyperplane`, `inHyperplane_def`,
    `inHyperplane_iff`, `inHyperplane_iff_linear_of_zero_mem`.
- **Four-way characterization (statements (2)–(5))**:
  - `polynomialCurve_tfae_two_to_five`,
    `isFiniteTypeSetAtOrigin_iff_not_inHyperplane_of_isPolynomialCurve`,
    `isFiniteTypeSetAtOrigin_iff_exists_linearIndependent_of_isPolynomialCurve`,
    `isFiniteTypeSetAtOrigin_iff_forall_linearIndependent_of_isPolynomialCurve`,
    `not_inHyperplane_iff_linearIndependent_polyCurveEval`.
- **Avoidability of infinite-type polynomial curves**:
  - `isAvoidableSet_of_isPolynomialCurve_not_isFiniteType`,
    `isFiniteTypeSetAtOrigin_of_isPolynomialCurve_isUnavoidableSet`.
- **Section 5.2 criterion and `d = 3` examples**:
  - `isFiniteTypeSetAtOrigin_polyCurveEval_iff`,
    `polyExample1`, `linearIndependent_polyExample1`,
    `polyCurveEval_polyExample1_one`,
    `isFiniteTypeSetAtOrigin_polyExample1`,
    `polyExample2`, `not_linearIndependent_polyExample2`,
    `isAvoidableSet_polyExample2_Icc_zero_one`,
    `isAvoidableSet_polyExample2_Icc_zero_two`,
    `polyExample3`, `polyCurveEval_polyExample3_ne_zero`,
    `isAvoidableSet_polyExample3`.

## Source correspondence

All anchors refer to `main.tex`:

- Polynomial curve characterization, statements (2)–(5) (`\label{polynomial result}`,
  Section 1.1, lines 285–294, and Section 5, line 692):
  `polyCurveEval`, `IsPolynomialCurve`, `InHyperplane`,
  `polynomialCurve_tfae_two_to_five`.
- Avoidability of infinite-type polynomial curves (`\label{polynomial result}`, implication
  `(1) → (2)`, Section 5.1, lines 694–707):
  `isAvoidableSet_of_isPolynomialCurve_not_isFiniteType`,
  `isFiniteTypeSetAtOrigin_of_isPolynomialCurve_isUnavoidableSet`.
- Criterion for checking (un)avoidability and three `d = 3` examples
  (`\label{linear independence conditions}`, Section 5.2, lines 709–716):
  `isFiniteTypeSetAtOrigin_polyCurveEval_iff`,
  `polyExample1`, `isFiniteTypeSetAtOrigin_polyExample1`,
  `polyExample2`, `isAvoidableSet_polyExample2_Icc_zero_one`,
  `isAvoidableSet_polyExample2_Icc_zero_two`,
  `polyExample3`, `isAvoidableSet_polyExample3`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Pointwise ENNReal
open MeasureTheory Polynomial

namespace Papers.arxiv_2304_02882

/-! ### Internal polynomial derivative and orthogonal-map helpers -/

private lemma iteratedDeriv_polynomial_eval (p : Polynomial ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x) t = (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing t with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun x : ℝ ↦ p.eval x) =
        fun x ↦ (Polynomial.derivative^[k] p).eval x := funext ih
    rw [hfun]
    exact Polynomial.deriv (Polynomial.derivative^[k] p)

private lemma iteratedDerivWithin_Icc_polynomial_eval {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (p : Polynomial ℝ) (k : ℕ) :
    iteratedDerivWithin k (fun x : ℝ ↦ p.eval x) (Set.Icc a b) t₀ =
      (Polynomial.derivative^[k] p).eval t₀ := by
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ p.eval x) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      p.contDiff_aeval (𝕜 := ℝ) (R := ℝ) (⊤ : ℕ∞)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hcont.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht₀]
  exact iteratedDeriv_polynomial_eval p k t₀

private lemma eq_zero_of_eval_eq_zero_on_Icc {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hp : ∀ t ∈ Set.Icc a b, p.eval t = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot p
  exact (Set.Icc_infinite hab).mono fun t ht ↦ hp t ht

private lemma exists_iterate_derivative_eval_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0)
    {t₀ : ℝ} (ht₀ : p.eval t₀ = 0) :
    ∃ k ∈ Finset.Icc 1 p.natDegree, (Polynomial.derivative^[k] p).eval t₀ ≠ 0 := by
  have hdeg_pos : 1 ≤ p.natDegree := by
    by_contra hlt
    have hdeg0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp ht₀
    rw [Polynomial.eval_C] at ht₀
    exact hp (by rw [ht₀, map_zero])
  refine ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hdeg_pos, le_rfl⟩, ?_⟩
  have hdeg_iter : (Polynomial.derivative^[p.natDegree] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using Polynomial.natDegree_iterate_derivative p p.natDegree)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_iter, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.natDegree))
    (Polynomial.leadingCoeff_ne_zero.mpr hp)

private lemma exists_linearIsometryEquiv_map_single_zero {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, hd⟩ 1) = u := by
  let i₀ : Fin d := ⟨0, hd⟩
  let s : Set (Fin d) := {i₀}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun _ ↦ u
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ hu, fun i j hij ↦ absurd (Subtype.ext ?_) hij⟩
    have hi : i.1 = i₀ := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = i₀ := Set.mem_singleton_iff.mp j.2
    exact hi.trans hj.symm
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr.symm, ?_⟩
  rw [b.repr_symm_single i₀]
  exact hb i₀ (Set.mem_singleton i₀)

/-! ### 1. Polynomial Curves and Hyperplanes -/

section PolynomialCurves

variable {d : ℕ}

/-- Evaluation of a `d`-tuple of real univariate polynomials `P : Fin d → Polynomial ℝ` at `t : ℝ`
as a point in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def polyCurveEval (P : Fin d → Polynomial ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (P i).eval t

/-- Definitional unfolding of `polyCurveEval`. -/
theorem polyCurveEval_def (P : Fin d → Polynomial ℝ) (t : ℝ) :
    polyCurveEval P t = WithLp.toLp 2 fun i ↦ (P i).eval t := rfl

@[simp, grind =]
theorem polyCurveEval_apply (P : Fin d → Polynomial ℝ) (t : ℝ) (i : Fin d) :
    polyCurveEval P t i = (P i).eval t := rfl

/-- The polynomial curve `polyCurveEval P` is smooth (`C^∞`) on every nondegenerate compact
interval `[a, b]` (`a < b`). -/
theorem isSmoothCurveOn_polyCurveEval (P : Fin d → Polynomial ℝ) {a b : ℝ} (hab : a < b) :
    IsSmoothCurveOn (polyCurveEval P) a b := by
  refine ⟨hab, ?_⟩
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ fun i : Fin d ↦ (P i).eval t) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (P i).contDiff_aeval (𝕜 := ℝ) (R := ℝ) (⊤ : ℕ∞)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn

/-- A subset `Γ ⊆ EuclideanSpace ℝ (Fin d)` is a polynomial curve if it is the image of some
nondegenerate compact interval `[a, b]` (`a < b`) under `polyCurveEval P` for a `d`-tuple of real
univariate polynomials `P`. -/
def IsPolynomialCurve (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (P : Fin d → Polynomial ℝ) (a b : ℝ), a < b ∧ Γ = polyCurveEval P '' Set.Icc a b

/-- Definitional unfolding of `IsPolynomialCurve`. -/
theorem isPolynomialCurve_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsPolynomialCurve Γ =
      ∃ (P : Fin d → Polynomial ℝ) (a b : ℝ), a < b ∧ Γ = polyCurveEval P '' Set.Icc a b := rfl

@[simp, grind =]
theorem isPolynomialCurve_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsPolynomialCurve Γ ↔
      ∃ (P : Fin d → Polynomial ℝ) (a b : ℝ), a < b ∧ Γ = polyCurveEval P '' Set.Icc a b :=
  Iff.rfl

/-- Every polynomial curve in `EuclideanSpace ℝ (Fin d)` is a smooth curve. -/
theorem IsPolynomialCurve.isSmoothCurve {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsPolynomialCurve Γ) : IsSmoothCurve Γ := by
  rcases h with ⟨P, a, b, hab, rfl⟩
  exact ⟨polyCurveEval P, a, b, isSmoothCurveOn_polyCurveEval P hab, rfl⟩

/-- A subset `Γ ⊆ EuclideanSpace ℝ (Fin d)` lies in an affine hyperplane if there exist a nonzero
normal vector `u : EuclideanSpace ℝ (Fin d)` and scalar `c : ℝ` such that `inner ℝ x u = c` for
every `x ∈ Γ`. -/
def InHyperplane (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧ ∀ x ∈ Γ, inner ℝ x u = c

/-- Definitional unfolding of `InHyperplane`. -/
theorem inHyperplane_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    InHyperplane Γ =
      ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧ ∀ x ∈ Γ, inner ℝ x u = c := rfl

@[simp, grind =]
theorem inHyperplane_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    InHyperplane Γ ↔
      ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧ ∀ x ∈ Γ, inner ℝ x u = c := Iff.rfl

/-- When `0 ∈ Γ`, containment in an affine hyperplane is equivalent to containment in a linear
hyperplane through the origin. -/
theorem inHyperplane_iff_linear_of_zero_mem {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    InHyperplane Γ ↔ ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∀ x ∈ Γ, inner ℝ x u = 0 := by
  constructor
  · rintro ⟨u, c, hu, hΓ⟩
    have hc : c = 0 := by
      have h := hΓ 0 h0
      rw [inner_zero_left] at h
      exact h.symm
    exact ⟨u, hu, fun x hx ↦ (hΓ x hx).trans hc⟩
  · rintro ⟨u, hu, hΓ⟩
    exact ⟨u, 0, hu, hΓ⟩

end PolynomialCurves

/-! ### 2. Four-Way Equivalence of Statements (2)–(5) -/

section PolynomialTFAE

variable {d : ℕ}

private lemma inner_polyCurveEval_eq_eval_sum (P : Fin d → Polynomial ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    inner ℝ (polyCurveEval P t) u = (∑ i : Fin d, u i • P i).eval t := by
  have hsum : (∑ i : Fin d, u i • P i).eval t = ∑ i : Fin d, (u i • P i).eval t :=
    map_sum (Polynomial.leval t) (fun i : Fin d ↦ u i • P i) Finset.univ
  rw [hsum]
  simp [PiLp.inner_apply, RCLike.inner_apply, polyCurveEval_apply, Polynomial.eval_smul]

/-- For a polynomial curve `Γ = polyCurveEval P '' Set.Icc a b` (`a < b`) containing the origin,
`¬ InHyperplane Γ` is equivalent to `LinearIndependent ℝ P`. -/
theorem not_inHyperplane_iff_linearIndependent_polyCurveEval {P : Fin d → Polynomial ℝ}
    {a b : ℝ} (hab : a < b) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ polyCurveEval P '' Set.Icc a b) :
    ¬ InHyperplane (polyCurveEval P '' Set.Icc a b) ↔ LinearIndependent ℝ P := by
  rw [inHyperplane_iff_linear_of_zero_mem h0, Fintype.linearIndependent_iff]
  constructor
  · intro hnot g hg i
    by_contra hgi
    apply hnot
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 g
    have hu : u ≠ 0 := fun hu0 ↦ hgi (by simpa [u] using congrArg (fun v ↦ v i) hu0)
    refine ⟨u, hu, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    rw [inner_polyCurveEval_eq_eval_sum]
    have hsum : (∑ j : Fin d, u j • P j) = 0 := hg
    rw [hsum, Polynomial.eval_zero]
  · intro hli ⟨u, hu, horth⟩
    have hpoly : (∑ i : Fin d, u i • P i) = 0 := by
      refine eq_zero_of_eval_eq_zero_on_Icc hab fun t ht ↦ ?_
      rw [← inner_polyCurveEval_eq_eval_sum]
      exact horth (polyCurveEval P t) ⟨t, ht, rfl⟩
    apply hu
    ext i
    exact hli (fun j ↦ u j) hpoly i

/-- Four-way equivalence of statements (2)–(5) for a polynomial curve `Γ` in
`EuclideanSpace ℝ (Fin d)` containing the origin:
- (2) `IsFiniteTypeSetAtOrigin Γ`
- (3) `¬ InHyperplane Γ`
- (4) there exist linearly independent polynomials `P` and `a < b` with
  `Γ = polyCurveEval P '' [a, b]`
- (5) for every `P` and `a < b` with `Γ = polyCurveEval P '' [a, b]`, `P` is linearly
  independent. -/
theorem polynomialCurve_tfae_two_to_five {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsPolynomialCurve Γ) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    List.TFAE
      [ IsFiniteTypeSetAtOrigin Γ,
        ¬ InHyperplane Γ,
        ∃ (P : Fin d → Polynomial ℝ) (a b : ℝ),
          a < b ∧ LinearIndependent ℝ P ∧ Γ = polyCurveEval P '' Set.Icc a b,
        ∀ (P : Fin d → Polynomial ℝ) (a b : ℝ),
          a < b → Γ = polyCurveEval P '' Set.Icc a b → LinearIndependent ℝ P ] := by
  tfae_have 1 → 2 := by
    rintro ⟨N, Φ, a, b, t₀, hΦ, ht₀, hΦ0, htype, hsub⟩ hhyp
    obtain ⟨u, hu, horth⟩ := (inHyperplane_iff_linear_of_zero_mem h0).mp hhyp
    obtain ⟨_, hNu⟩ := htype
    obtain ⟨k, _, hkne⟩ := hNu u hu
    apply hkne
    have hzero_on : Set.EqOn (fun t ↦ inner ℝ (Φ t - Φ t₀) u) (fun _ ↦ (0 : ℝ)) (Set.Icc a b) := by
      intro t ht
      dsimp only
      rw [hΦ0, sub_zero]
      exact horth (Φ t) (hsub ⟨t, ht, rfl⟩)
    rw [iteratedDerivWithin_congr hzero_on ht₀, iteratedDerivWithin_const]
    split_ifs <;> rfl
  tfae_have 2 → 4 := by
    intro hnot P a b hab hEq
    subst hEq
    exact (not_inHyperplane_iff_linearIndependent_polyCurveEval hab h0).mp hnot
  tfae_have 4 → 3 := by
    intro hall
    rcases hΓ with ⟨P, a, b, hab, hEq⟩
    exact ⟨P, a, b, hab, hall P a b hab hEq, hEq⟩
  tfae_have 3 → 1 := by
    rintro ⟨P, a, b, hab, hli, rfl⟩
    rcases h0 with ⟨t₀, ht₀, hPt₀⟩
    let N : ℕ := max 1 (Finset.univ.sup fun i : Fin d ↦ (P i).natDegree)
    refine ⟨N, polyCurveEval P, a, b, t₀, isSmoothCurveOn_polyCurveEval P hab, ht₀, hPt₀,
      ⟨le_max_left _ _, fun u hu ↦ ?_⟩, subset_rfl⟩
    let q : Polynomial ℝ := ∑ i : Fin d, u i • P i
    have hq_ne : q ≠ 0 := by
      intro hq0
      apply hu
      ext i
      exact (Fintype.linearIndependent_iff.mp hli) (fun j ↦ u j) hq0 i
    have hq_t₀ : q.eval t₀ = 0 := by
      rw [← inner_polyCurveEval_eq_eval_sum, hPt₀, inner_zero_left]
    have hq_deg : q.natDegree ≤ N := by
      have hsup : q.natDegree ≤ Finset.univ.sup (fun i : Fin d ↦ (P i).natDegree) := by
        refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ
          (fun i : Fin d ↦ u i • P i) fun i _ ↦ ?_
        exact (Polynomial.natDegree_smul_le (u i) (P i)).trans
          (Finset.le_sup (f := fun j : Fin d ↦ (P j).natDegree) (Finset.mem_univ i))
      exact hsup.trans (le_max_right _ _)
    obtain ⟨k, hk, hkne⟩ := exists_iterate_derivative_eval_ne_zero hq_ne hq_t₀
    have hkN : k ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hq_deg hk
    refine ⟨k, hkN, ?_⟩
    have hfun : (fun t ↦ inner ℝ (polyCurveEval P t - polyCurveEval P t₀) u) =
        fun t ↦ q.eval t := funext fun t ↦ by
      rw [hPt₀, sub_zero, inner_polyCurveEval_eq_eval_sum]
    rw [hfun, iteratedDerivWithin_Icc_polynomial_eval hab ht₀ q k]
    exact hkne
  tfae_finish

/-- A polynomial curve containing the origin is of finite type at the origin iff it is not
contained in any hyperplane. -/
theorem isFiniteTypeSetAtOrigin_iff_not_inHyperplane_of_isPolynomialCurve
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsPolynomialCurve Γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    IsFiniteTypeSetAtOrigin Γ ↔ ¬ InHyperplane Γ :=
  (polynomialCurve_tfae_two_to_five hΓ h0).out 1 2

/-- A polynomial curve containing the origin is of finite type at the origin iff it admits a
parametrization by linearly independent polynomials on some nondegenerate compact interval. -/
theorem isFiniteTypeSetAtOrigin_iff_exists_linearIndependent_of_isPolynomialCurve
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsPolynomialCurve Γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    IsFiniteTypeSetAtOrigin Γ ↔
      ∃ (P : Fin d → Polynomial ℝ) (a b : ℝ),
        a < b ∧ LinearIndependent ℝ P ∧ Γ = polyCurveEval P '' Set.Icc a b :=
  (polynomialCurve_tfae_two_to_five hΓ h0).out 1 3

/-- A polynomial curve containing the origin is of finite type at the origin iff every polynomial
parametrization of `Γ` on a nondegenerate compact interval has linearly independent components. -/
theorem isFiniteTypeSetAtOrigin_iff_forall_linearIndependent_of_isPolynomialCurve
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsPolynomialCurve Γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    IsFiniteTypeSetAtOrigin Γ ↔
      ∀ (P : Fin d → Polynomial ℝ) (a b : ℝ),
        a < b → Γ = polyCurveEval P '' Set.Icc a b → LinearIndependent ℝ P :=
  (polynomialCurve_tfae_two_to_five hΓ h0).out 1 4

end PolynomialTFAE

/-! ### 3. Avoidability of Infinite-Type Polynomial Curves -/

section InfiniteTypeAvoidance

/-- For `2 ≤ d`, every polynomial curve `Γ ⊆ EuclideanSpace ℝ (Fin d)` containing the origin that
is not of finite type at the origin is avoidable. -/
theorem isAvoidableSet_of_isPolynomialCurve_not_isFiniteType {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsPolynomialCurve Γ)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) (hnot : ¬ IsFiniteTypeSetAtOrigin Γ) :
    IsAvoidableSet Γ := by
  have hd1 : 1 ≤ d := by omega
  have hhyp : InHyperplane Γ :=
    not_not.mp ((isFiniteTypeSetAtOrigin_iff_not_inHyperplane_of_isPolynomialCurve hΓ h0).not.mp
      hnot)
  obtain ⟨u₀, hu₀_ne, hu₀_orth⟩ := (inHyperplane_iff_linear_of_zero_mem h0).mp hhyp
  let u : EuclideanSpace ℝ (Fin d) := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hu_orth : ∀ x ∈ Γ, inner ℝ x u = 0 := fun x hx ↦ by
    rw [real_inner_smul_right, hu₀_orth x hx, mul_zero]
  obtain ⟨U, hUe₀⟩ := exists_linearIsometryEquiv_map_single_zero hd1 hu_norm
  rw [isAvoidableSet_iff]
  intro s hs
  let s' : ℝ := max 1 s
  have hs'1 : 1 ≤ s' := le_max_left 1 s
  have hs'd : s' < (d : ℝ) := max_lt (by exact_mod_cast (by omega : 1 < d)) hs
  obtain ⟨F, hF_cont, _, _, hF_dim⟩ := exists_holder_graph_dimH_eq hd hs'1 hs'd
  let G : Set (EuclideanSpace ℝ (Fin d)) := euclideanGraphFinSet hd1 F (Set.Icc 0 1)
  let K : Set (EuclideanSpace ℝ (Fin d)) := U '' G
  have hK_comp : IsCompact K :=
    (isCompact_euclideanGraphFinSet_Icc hd1 hF_cont.continuousOn).image U.continuous
  have hK_dim : (dimH K).toReal = s' := by
    have hdim : dimH K = ENNReal.ofReal s' := by
      have hU_dim : dimH (U.toIsometryEquiv '' G) = dimH G := U.toIsometryEquiv.dimH_image G
      change dimH (U.toIsometryEquiv '' G) = ENNReal.ofReal s'
      rw [hU_dim, hF_dim]
    rw [hdim, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨K, hK_comp.measurableSet, by rw [hK_dim]; exact le_max_right 1 s, ?_⟩
  rw [Set.disjoint_iff]
  rintro γ ⟨⟨hγΓ, hγ0⟩, hγK⟩
  rcases Set.mem_sub.mp hγK with ⟨x, hxK, y, hyK, rfl⟩
  rcases hxK with ⟨gx, hgx, rfl⟩
  rcases hyK with ⟨gy, hgy, rfl⟩
  rcases (mem_euclideanGraphFinSet_iff hd1).mp hgx with ⟨t, _, rfl⟩
  rcases (mem_euclideanGraphFinSet_iff hd1).mp hgy with ⟨t', _, rfl⟩
  let z : EuclideanSpace ℝ (Fin d) := euclideanGraphFinPt hd1 F t - euclideanGraphFinPt hd1 F t'
  have hUz : U z = U (euclideanGraphFinPt hd1 F t) - U (euclideanGraphFinPt hd1 F t') :=
    map_sub U _ _
  have hz0 : z ⟨0, hd1⟩ = 0 := by
    calc
      z ⟨0, hd1⟩
          = inner ℝ z (EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)) := by
            rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      _ = inner ℝ (U z) (U (EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ))) :=
            (U.inner_map_map z _).symm
      _ = inner ℝ (U (euclideanGraphFinPt hd1 F t) - U (euclideanGraphFinPt hd1 F t')) u := by
            rw [hUz, hUe₀]
      _ = 0 := hu_orth _ hγΓ
  have htt' : t = t' := by
    have hdiff : t - t' = 0 := by
      simpa [z] using hz0
    exact sub_eq_zero.mp hdiff
  subst htt'
  exact hγ0 (Set.mem_singleton_iff.mpr (sub_self _))

/-- Corollary: for `2 ≤ d`, every unavoidable polynomial curve in `EuclideanSpace ℝ (Fin d)`
contains the origin and is of finite type at the origin. -/
theorem isFiniteTypeSetAtOrigin_of_isPolynomialCurve_isUnavoidableSet {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsPolynomialCurve Γ)
    (hunav : IsUnavoidableSet Γ) : IsFiniteTypeSetAtOrigin Γ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ :=
    hΓ.isSmoothCurve.zero_mem_of_isUnavoidableSet hunav
  by_contra hnot
  exact (isAvoidableSet_of_isPolynomialCurve_not_isFiniteType hd hΓ h0 hnot) hunav

end InfiniteTypeAvoidance

/-! ### 4. Criterion and Three Concrete `d = 3` Examples -/

section CriterionAndExamples

/-- For `a < b` and `P : Fin d → Polynomial ℝ`, the image `polyCurveEval P '' Set.Icc a b` is of
finite type at the origin iff `P` is linearly independent and its components share a common zero in
`Set.Icc a b`. -/
theorem isFiniteTypeSetAtOrigin_polyCurveEval_iff {d : ℕ} (P : Fin d → Polynomial ℝ)
    {a b : ℝ} (hab : a < b) :
    IsFiniteTypeSetAtOrigin (polyCurveEval P '' Set.Icc a b) ↔
      LinearIndependent ℝ P ∧ ∃ t ∈ Set.Icc a b, ∀ i : Fin d, (P i).eval t = 0 := by
  have hΓ : IsPolynomialCurve (polyCurveEval P '' Set.Icc a b) := ⟨P, a, b, hab, rfl⟩
  have hzero_iff :
      (0 : EuclideanSpace ℝ (Fin d)) ∈ polyCurveEval P '' Set.Icc a b ↔
        ∃ t ∈ Set.Icc a b, ∀ i : Fin d, (P i).eval t = 0 := by
    constructor
    · rintro ⟨t, ht, hPt⟩
      exact ⟨t, ht, fun i ↦ by simpa using congrArg (fun v ↦ v i) hPt⟩
    · rintro ⟨t, ht, hPt⟩
      exact ⟨t, ht, by ext i; exact hPt i⟩
  constructor
  · intro hft
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ polyCurveEval P '' Set.Icc a b := by
      rcases hft with ⟨N, Φ, c, e, t₀, _, ht₀, hΦ0, _, hsub⟩
      exact hsub ⟨t₀, ht₀, hΦ0⟩
    have hli : LinearIndependent ℝ P :=
      (isFiniteTypeSetAtOrigin_iff_forall_linearIndependent_of_isPolynomialCurve hΓ h0).mp hft
        P a b hab rfl
    exact ⟨hli, hzero_iff.mp h0⟩
  · rintro ⟨hli, hroot⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ polyCurveEval P '' Set.Icc a b :=
      hzero_iff.mpr hroot
    exact (isFiniteTypeSetAtOrigin_iff_exists_linearIndependent_of_isPolynomialCurve hΓ h0).mpr
      ⟨P, a, b, hab, hli, rfl⟩

/-- First `d = 3` polynomial example: `(t^2 - 1, t^3 + 5t - 6, 2t^3 - t^2 - 1)`. -/
noncomputable def polyExample1 : Fin 3 → Polynomial ℝ :=
  ![X ^ 2 - 1, X ^ 3 + C 5 * X - C 6, C 2 * X ^ 3 - X ^ 2 - 1]

/-- Definitional unfolding of `polyExample1`. -/
theorem polyExample1_def :
    polyExample1 = ![X ^ 2 - 1, X ^ 3 + C 5 * X - C 6, C 2 * X ^ 3 - X ^ 2 - 1] := rfl

@[simp, grind =]
theorem polyExample1_zero : polyExample1 0 = X ^ 2 - 1 := rfl

@[simp, grind =]
theorem polyExample1_one : polyExample1 1 = X ^ 3 + C 5 * X - C 6 := rfl

@[simp, grind =]
theorem polyExample1_two : polyExample1 2 = C 2 * X ^ 3 - X ^ 2 - 1 := rfl

/-- The three polynomials in `polyExample1` are linearly independent over `ℝ`. -/
theorem linearIndependent_polyExample1 : LinearIndependent ℝ polyExample1 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (X ^ 2 - 1 : Polynomial ℝ) + g 1 • (X ^ 3 + C 5 * X - C 6) +
      g 2 • (C 2 * X ^ 3 - X ^ 2 - 1) = 0 := by
    simpa [Fin.sum_univ_three, polyExample1_zero, polyExample1_one, polyExample1_two] using hg
  have hc1 : 5 * g 1 = 0 := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hsum
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_C, Polynomial.coeff_zero, smul_eq_mul] at h
    norm_num at h
    linarith
  have hc3 : g 1 + 2 * g 2 = 0 := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hsum
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_C, Polynomial.coeff_zero, smul_eq_mul] at h
    norm_num at h
    linarith
  have hc2 : g 0 - g 2 = 0 := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hsum
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_C, Polynomial.coeff_zero, smul_eq_mul] at h
    norm_num at h
    linarith
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- `polyCurveEval polyExample1` vanishes at `t = 1`. -/
theorem polyCurveEval_polyExample1_one : polyCurveEval polyExample1 1 = 0 := by
  ext i
  fin_cases i <;> simp [polyExample1_zero, polyExample1_one, polyExample1_two] <;> norm_num

/-- The first `d = 3` polynomial curve over `[0, 1]` is of finite type at the origin. -/
theorem isFiniteTypeSetAtOrigin_polyExample1 :
    IsFiniteTypeSetAtOrigin (polyCurveEval polyExample1 '' Set.Icc 0 1) := by
  rw [isFiniteTypeSetAtOrigin_polyCurveEval_iff polyExample1 zero_lt_one]
  refine ⟨linearIndependent_polyExample1, 1, ⟨zero_le_one, le_rfl⟩, fun i ↦ ?_⟩
  simpa using congrArg (fun v ↦ v i) polyCurveEval_polyExample1_one

/-- Second `d = 3` polynomial example: `(t - 2, t^2 - 2t, t^2 + t - 6)`. -/
noncomputable def polyExample2 : Fin 3 → Polynomial ℝ :=
  ![X - C 2, X ^ 2 - C 2 * X, X ^ 2 + X - C 6]

/-- Definitional unfolding of `polyExample2`. -/
theorem polyExample2_def :
    polyExample2 = ![X - C 2, X ^ 2 - C 2 * X, X ^ 2 + X - C 6] := rfl

@[simp, grind =]
theorem polyExample2_zero : polyExample2 0 = X - C 2 := rfl

@[simp, grind =]
theorem polyExample2_one : polyExample2 1 = X ^ 2 - C 2 * X := rfl

@[simp, grind =]
theorem polyExample2_two : polyExample2 2 = X ^ 2 + X - C 6 := rfl

/-- The three polynomials in `polyExample2` are linearly dependent: `3 P_0 + P_1 - P_2 = 0`. -/
theorem not_linearIndependent_polyExample2 : ¬ LinearIndependent ℝ polyExample2 := by
  rw [Fintype.linearIndependent_iff]
  intro hli
  let g : Fin 3 → ℝ := ![3, 1, -1]
  have hsum : ∑ i : Fin 3, g i • polyExample2 i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      polyExample2_zero, polyExample2_one, polyExample2_two, Algebra.smul_def,
      Polynomial.algebraMap_eq]
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero]
    split_ifs <;> norm_num
  have h0 := hli g hsum 0
  norm_num [g] at h0

/-- The second `d = 3` polynomial curve over `[0, 1]` is avoidable (it misses the origin, and its
components are also linearly dependent). -/
theorem isAvoidableSet_polyExample2_Icc_zero_one :
    IsAvoidableSet (polyCurveEval polyExample2 '' Set.Icc 0 1) := by
  rw [isAvoidableSet_iff_not_isUnavoidableSet]
  intro hunav
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ polyCurveEval polyExample2 '' Set.Icc 0 1 :=
    hunav.zero_mem_image_of_isSmoothCurveOn (isSmoothCurveOn_polyCurveEval polyExample2 zero_lt_one)
  rcases h0 with ⟨t, ht, hPt⟩
  have ht0 : t - 2 = 0 := by
    have h := congrArg (fun v ↦ v 0) hPt
    simpa [polyExample2_zero] using h
  linarith [ht.2]

/-- Even over `[0, 2]`, where the second `d = 3` polynomial curve passes through the origin at
`t = 2`, it remains avoidable because its components are linearly dependent. -/
theorem isAvoidableSet_polyExample2_Icc_zero_two :
    IsAvoidableSet (polyCurveEval polyExample2 '' Set.Icc 0 2) := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hΓ : IsPolynomialCurve (polyCurveEval polyExample2 '' Set.Icc 0 2) :=
    ⟨polyExample2, 0, 2, h02, rfl⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ polyCurveEval polyExample2 '' Set.Icc 0 2 := by
    refine ⟨2, ⟨h02.le, le_rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [polyExample2_zero, polyExample2_one, polyExample2_two] <;> norm_num
  have hnot : ¬ IsFiniteTypeSetAtOrigin (polyCurveEval polyExample2 '' Set.Icc 0 2) := by
    rw [isFiniteTypeSetAtOrigin_polyCurveEval_iff polyExample2 h02]
    exact fun h ↦ not_linearIndependent_polyExample2 h.1
  exact isAvoidableSet_of_isPolynomialCurve_not_isFiniteType (by omega : 2 ≤ 3) hΓ h0 hnot

/-- Third `d = 3` polynomial example: `(t + 1, t^2 - 1, t^3 + 2t + 1)`. -/
noncomputable def polyExample3 : Fin 3 → Polynomial ℝ :=
  ![X + 1, X ^ 2 - 1, X ^ 3 + C 2 * X + 1]

/-- Definitional unfolding of `polyExample3`. -/
theorem polyExample3_def :
    polyExample3 = ![X + 1, X ^ 2 - 1, X ^ 3 + C 2 * X + 1] := rfl

@[simp, grind =]
theorem polyExample3_zero : polyExample3 0 = X + 1 := rfl

@[simp, grind =]
theorem polyExample3_one : polyExample3 1 = X ^ 2 - 1 := rfl

@[simp, grind =]
theorem polyExample3_two : polyExample3 2 = X ^ 3 + C 2 * X + 1 := rfl

/-- The components of `polyExample3` have no common real zero: `polyCurveEval polyExample3 t ≠ 0`
for every `t : ℝ`. -/
theorem polyCurveEval_polyExample3_ne_zero (t : ℝ) : polyCurveEval polyExample3 t ≠ 0 := by
  intro h0
  have ht0 : t + 1 = 0 := by
    have h := congrArg (fun v ↦ v 0) h0
    simpa [polyExample3_zero] using h
  have ht2 : t ^ 3 + 2 * t + 1 = 0 := by
    have h := congrArg (fun v ↦ v 2) h0
    simpa [polyExample3_two] using h
  have ht : t = -1 := by linarith
  subst ht
  norm_num at ht2

/-- The third `d = 3` polynomial curve over `[0, 1]` is avoidable because it does not contain the
origin. -/
theorem isAvoidableSet_polyExample3 :
    IsAvoidableSet (polyCurveEval polyExample3 '' Set.Icc 0 1) := by
  rw [isAvoidableSet_iff_not_isUnavoidableSet]
  intro hunav
  rcases hunav.zero_mem_image_of_isSmoothCurveOn
      (isSmoothCurveOn_polyCurveEval polyExample3 zero_lt_one) with ⟨t, _, hPt⟩
  exact polyCurveEval_polyExample3_ne_zero t hPt

end CriterionAndExamples

end Papers.arxiv_2304_02882
