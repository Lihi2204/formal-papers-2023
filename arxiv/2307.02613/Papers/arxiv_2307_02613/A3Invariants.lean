module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.A3Lorentzian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-!
# Coordinate Weyl Action and Low-Degree Invariants of `(A₃)_{-2}` (§3.1)

This module formalizes the coordinate Weyl action and low-degree polynomial invariants from
Subsection 3.1 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. **Coordinate Weyl action and invariance**: lifts simple coordinate reflections `a3ExtCoordRefl`
   to `a3ExtCoordWeylRep : a3ExtCoxeterMatrix.Group →* GL(ℝ⁶)`, intertwined with `a3ExtWeylRep`
   along `a3ExtRootVecReal`, and defines `IsA3WeylInvariant` (Eq. (649)).
2. **Degree-1 vanishing**: proves every homogeneous degree-`1` invariant vanishes identically
   (`a3Invariant_deg_one`).
3. **Degree-2 uniqueness & Case-1 erratum**: constructs `a3QuadInvariant = ∑ K_{ij} X_i X_j`,
   proves every degree-`2` invariant is a real scalar multiple of `a3QuadInvariant`
   (`a3Invariant_deg_two`), and gives a Case-1 counterexample to printed Eq. (653)
   (`eq653_printed_counterexample`).

## Source correspondence

* `LorentzianWeyl.tex` §3.1 (Eqs. (647–654)).

## Formalization Notes

* Eq. (653): prints `∑ x_i^2 + ∑ K_{ij} x_i x_j`, which fails `σ_{-1}`-invariance (`4 ≠ 3` on
  `e_0`, i.e., `α_{-2}`); the true quadratic invariant is `∑ K_{ij} x_i x_j`.
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap Matrix MvPolynomial
open scoped Matrix

/-! ### Coordinate Weyl reflections and invariance predicate -/

private lemma a3ExtRootVecReal_injective : Function.Injective a3ExtRootVecReal := by
  intro x y hxy
  have hlin : ∑ i : Fin 6, (x i - y i) • a3ExtSimpleRoot i = 0 := by
    rw [a3ExtRootVecReal_def, a3ExtRootVecReal_def] at hxy
    rw [← sub_eq_zero] at hxy
    simpa only [← Finset.sum_sub_distrib, ← sub_smul] using hxy
  have hzero := (Fintype.linearIndependent_iff.mp a3ExtSimpleRoot_linearIndependent) _ hlin
  ext i
  exact sub_eq_zero.mp (hzero i)

theorem a3ExtReflMatrix_sq (i : Fin 6) :
    Matrix.reflMatrix a3ExtCartanMatrix i * Matrix.reflMatrix a3ExtCartanMatrix i = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.reflMatrix_apply, a3ExtCartanMatrix_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> decide

private lemma map_intCast_refl_sq (i : Fin 6) :
    (Matrix.reflMatrix a3ExtCartanMatrix i).map (Int.cast : ℤ → ℝ) *
      (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast = 1 := by
  have h : (Matrix.reflMatrix a3ExtCartanMatrix i *
      Matrix.reflMatrix a3ExtCartanMatrix i).map (Int.cast : ℤ → ℝ) =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [a3ExtReflMatrix_sq i]
    ext a b
    simp [Matrix.one_apply]
  rw [← h]
  ext a b
  simp [Matrix.mul_apply]

/-- Simple Weyl reflection `σ_i` acting directly on real simple-root coordinates `Fin 6 → ℝ`. -/
noncomputable def a3ExtCoordRefl (i : Fin 6) : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ x
  invFun x := (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ x
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' c x := Matrix.mulVec_smul _ c x
  left_inv x := by
    dsimp only; rw [Matrix.mulVec_mulVec, map_intCast_refl_sq i, Matrix.one_mulVec]
  right_inv x := by
    dsimp only; rw [Matrix.mulVec_mulVec, map_intCast_refl_sq i, Matrix.one_mulVec]

theorem a3ExtCoordRefl_apply (i : Fin 6) (x : Fin 6 → ℝ) :
    a3ExtCoordRefl i x = (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ x :=
  (rfl)

theorem a3ExtSimpleRefl_a3ExtRootVecReal (i : Fin 6) (x : Fin 6 → ℝ) :
    a3ExtSimpleRefl i (a3ExtRootVecReal x) = a3ExtRootVecReal (a3ExtCoordRefl i x) :=
  a3ExtSimpleRefl_rootVecReal i x

private lemma a3ExtCoordRefl_liftable : a3ExtCoxeterMatrix.IsLiftable a3ExtCoordRefl := by
  intro i j
  refine LinearEquiv.ext fun x ↦ ?_
  apply a3ExtRootVecReal_injective
  have hpow :
      (a3ExtSimpleRefl i * a3ExtSimpleRefl j) ^ a3ExtCoxeterMatrix i j = 1 := by
    have h := a3ExtWeylRep.map_pow (a3ExtCoxeterMatrix.simple i * a3ExtCoxeterMatrix.simple j)
      (a3ExtCoxeterMatrix i j)
    rw [map_mul, a3ExtWeylRep_simple, a3ExtWeylRep_simple] at h
    have hcox : (a3ExtCoxeterMatrix.simple i * a3ExtCoxeterMatrix.simple j) ^
        a3ExtCoxeterMatrix i j = 1 := by
      simpa [CoxeterMatrix.toCoxeterSystem_simple] using
        a3ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow i j
    rw [hcox, map_one] at h
    exact h.symm
  have hcomm : ∀ (m : ℕ) (x : Fin 6 → ℝ),
      a3ExtRootVecReal (((a3ExtCoordRefl i * a3ExtCoordRefl j) ^ m) x) =
        ((a3ExtSimpleRefl i * a3ExtSimpleRefl j) ^ m) (a3ExtRootVecReal x) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ← a3ExtSimpleRefl_a3ExtRootVecReal, ← a3ExtSimpleRefl_a3ExtRootVecReal,
        ih, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ']
  rw [hcomm, hpow]
  simp

/-- Coordinate Weyl-group representation `W((A₃)_{-2}) →* GL(ℝ⁶)` (Eq. (649)). -/
noncomputable def a3ExtCoordWeylRep :
    a3ExtCoxeterMatrix.Group →* ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :=
  a3ExtCoxeterMatrix.toCoxeterSystem.lift ⟨a3ExtCoordRefl, a3ExtCoordRefl_liftable⟩

@[simp]
theorem a3ExtCoordWeylRep_simple (i : Fin 6) :
    a3ExtCoordWeylRep (a3ExtCoxeterMatrix.simple i) = a3ExtCoordRefl i :=
  a3ExtCoxeterMatrix.toCoxeterSystem.lift_apply_simple a3ExtCoordRefl_liftable i

theorem a3ExtWeylRep_a3ExtRootVecReal (w : a3ExtCoxeterMatrix.Group) (x : Fin 6 → ℝ) :
    a3ExtWeylRep w (a3ExtRootVecReal x) = a3ExtRootVecReal (a3ExtCoordWeylRep w x) := by
  induction w using a3ExtCoxeterMatrix.toCoxeterSystem.simple_induction_left generalizing x with
  | one => simp
  | mul_simple_left w i ih =>
    rw [CoxeterMatrix.toCoxeterSystem_simple, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, a3ExtWeylRep_simple, a3ExtCoordWeylRep_simple, ih,
      a3ExtSimpleRefl_a3ExtRootVecReal]

theorem a3ExtCoordRefl_single_self (i : Fin 6) :
    a3ExtCoordRefl i (Pi.single i (1 : ℝ)) = -(Pi.single i (1 : ℝ)) := by
  ext k
  rw [a3ExtCoordRefl_apply, Matrix.mulVec_single]
  simp only [Pi.neg_apply, Pi.single_apply, op_smul_eq_smul]
  by_cases hki : k = i
  · subst hki
    have hd : a3ExtCartanMatrix k k = 2 := by fin_cases k <;> simp [a3ExtCartanMatrix_apply]
    simp [hd]
  · simp [hki]

theorem a3ExtCoordRefl_single_other (i j : Fin 6) (hij : j ≠ i) :
    a3ExtCoordRefl i (Pi.single j (1 : ℝ)) =
      Pi.single j (1 : ℝ) - (a3ExtCartanMatrix j i : ℝ) • Pi.single i (1 : ℝ) := by
  ext k
  rw [a3ExtCoordRefl_apply, Matrix.mulVec_single]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, Matrix.col_apply, Matrix.map_apply,
    Matrix.reflMatrix_apply, op_smul_eq_smul, smul_eq_mul, one_mul]
  by_cases hkj : k = j
  · subst hkj; simp [hij]
  · by_cases hki : k = i
    · subst hki; simp [hkj]
    · simp [hkj, hki]

/-- A real polynomial `P ∈ ℝ[x₁, …, x₆]` is `(A₃)_{-2}`-Weyl invariant if
`P(ω⁻¹(x)) = P(x)` for all `ω ∈ W((A₃)_{-2})` and `x ∈ ℝ⁶` (Eq. (649)). -/
def IsA3WeylInvariant (P : MvPolynomial (Fin 6) ℝ) : Prop :=
  ∀ (w : a3ExtCoxeterMatrix.Group) (x : Fin 6 → ℝ),
    P.eval (a3ExtCoordWeylRep w⁻¹ x) = P.eval x

theorem isA3WeylInvariant_iff_simpleRefl (P : MvPolynomial (Fin 6) ℝ) :
    IsA3WeylInvariant P ↔
      ∀ (i : Fin 6) (x : Fin 6 → ℝ), P.eval (a3ExtCoordRefl i x) = P.eval x := by
  constructor
  · intro h i x
    have hi := h (a3ExtCoxeterMatrix.simple i) x
    have hinv : (a3ExtCoxeterMatrix.simple i)⁻¹ = a3ExtCoxeterMatrix.simple i :=
      a3ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
    rwa [hinv, a3ExtCoordWeylRep_simple] at hi
  · intro h w
    induction w using a3ExtCoxeterMatrix.toCoxeterSystem.simple_induction_left with
    | one => intro x; simp
    | mul_simple_left w i ih =>
      intro x
      have hinv : (a3ExtCoxeterMatrix.simple i)⁻¹ = a3ExtCoxeterMatrix.simple i :=
        a3ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
      rw [CoxeterMatrix.toCoxeterSystem_simple, _root_.mul_inv_rev, hinv, map_mul,
        mul_apply_eq_comp, a3ExtCoordWeylRep_simple, ih, h i]

/-! ### Degree-1 vanishing, quadratic invariant `I_2`, and Case-1 erratum -/

private lemma eval_smul_homogeneous {σ R : Type*} [Finite σ] [CommRing R]
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (r : R) (x : σ → R) :
    P.eval (r • x) = r ^ n * P.eval x := by
  let := Fintype.ofFinite σ
  rw [MvPolynomial.eval_eq']
  have h1 : ∀ d ∈ P.support, P.coeff d * ∏ i, (r * x i) ^ d i =
      r ^ n * (P.coeff d * ∏ i, x i ^ d i) := by
    intro d hd
    have hdeg : Finsupp.weight 1 d = n := hP (mem_support_iff.mp hd)
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    have hr : ∏ i, r ^ d i = r ^ n := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    rw [hr]
    ring
  rw [Finset.sum_congr rfl (fun d hd ↦ by simpa [Pi.smul_apply, smul_eq_mul] using h1 d hd),
    ← Finset.mul_sum, ← MvPolynomial.eval_eq']

private lemma deg_one_eq_sum {P : MvPolynomial (Fin 6) ℝ} (hP : P.IsHomogeneous 1) :
    P = ∑ i : Fin 6, MvPolynomial.C (P.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : Finsupp.weight 1 d = 1
  · have hex : ∃ i : Fin 6, d = Finsupp.single i 1 := by
      have hs : ∑ j : Fin 6, d j = 1 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
      have hpos : ∃ i : Fin 6, d i ≠ 0 := by
        by_contra h0
        push Not at h0
        simp [h0] at hs
      obtain ⟨i, hi⟩ := hpos
      have hle : d i ≤ ∑ j : Fin 6, d j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      have hdi : d i = 1 := by omega
      have hother : ∀ j : Fin 6, j ≠ i → d j = 0 := by
        intro j hji
        have h2 : d i + d j ≤ ∑ k : Fin 6, d k := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) d (Finset.mem_univ i)
          have hsub : d j ≤ ∑ k ∈ Finset.univ.erase i, d k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          omega
        omega
      refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hdi]
      · simp [hother j hji, Finsupp.single_eq_of_ne hji]
    obtain ⟨i, rfl⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul, coeff_X]; simp
    · intro j _ hji
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦ hji (by
        have := congrArg (fun f : Fin 6 →₀ ℕ ↦ f j) h
        simp [Finsupp.single_eq_of_ne hji] at this)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hP.coeff_eq_zero (by rw [Finsupp.degree_eq_weight_one]; exact hd)]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single i 1 ≠ d := fun h ↦ hd (by
      rw [← h]; simp [Finsupp.weight_apply, Finsupp.sum_fintype])
    simp [hne]

/-- Every degree-1 homogeneous polynomial invariant under `W((A₃)_{-2})` is identically `0`
(§3.1, line 651). -/
theorem a3Invariant_deg_one {P : MvPolynomial (Fin 6) ℝ}
    (hdeg : P.IsHomogeneous 1) (hinv : IsA3WeylInvariant P) : P = 0 := by
  have hsingle : ∀ i : Fin 6, P.eval (Pi.single i 1) = 0 := by
    intro i
    have hi := (isA3WeylInvariant_iff_simpleRefl P).mp hinv i (Pi.single i 1)
    rw [a3ExtCoordRefl_single_self, show -(Pi.single i (1 : ℝ)) = (-1 : ℝ) • Pi.single i 1 by
      simp, eval_smul_homogeneous hdeg] at hi
    linarith
  have hcoeff : ∀ i : Fin 6, P.coeff (Finsupp.single i 1) = 0 := by
    intro i
    have h1 := congrArg (fun Q : MvPolynomial (Fin 6) ℝ ↦ Q.eval (Pi.single i 1))
      (deg_one_eq_sum hdeg)
    simp only [map_sum, map_mul, eval_C, eval_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq'] at h1
    simp only [Finset.mem_univ, ite_true] at h1
    linarith [hsingle i]
  rw [deg_one_eq_sum hdeg]
  simp [hcoeff]

/-- The quadratic invariant `I_2(x) = ∑_{i,j} K_{ij} x_i x_j = α · α` of `(A₃)_{-2}`
(repaired Eq. (653)). -/
noncomputable def a3QuadInvariant : MvPolynomial (Fin 6) ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, MvPolynomial.C (a3ExtCartanMatrix i j : ℝ) * X i * X j

theorem a3QuadInvariant_def :
    a3QuadInvariant =
      ∑ i : Fin 6, ∑ j : Fin 6, MvPolynomial.C (a3ExtCartanMatrix i j : ℝ) * X i * X j := (rfl)

theorem a3QuadInvariant_isHomogeneous : a3QuadInvariant.IsHomogeneous 2 := by
  dsimp [a3QuadInvariant]
  refine IsHomogeneous.sum Finset.univ _ 2 fun i _ ↦ IsHomogeneous.sum Finset.univ _ 2 fun j _ ↦ ?_
  rw [show (2 : ℕ) = 0 + 1 + 1 by rfl]
  exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

theorem a3QuadInvariant_eval_eq_bilin (x : Fin 6 → ℝ) :
    a3QuadInvariant.eval x = lorentzianBilin8 (a3ExtRootVecReal x) (a3ExtRootVecReal x) := by
  dsimp [a3QuadInvariant]
  rw [a3ExtRootVecReal_def]
  simp only [map_sum, map_mul, eval_C, eval_X, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lorentzianBilin8_symm (a3ExtSimpleRoot j), ← a3ExtCartanMatrix_eq_bilin]
  ring

theorem a3QuadInvariant_isA3WeylInvariant : IsA3WeylInvariant a3QuadInvariant := by
  rw [isA3WeylInvariant_iff_simpleRefl]
  intro i x
  rw [a3QuadInvariant_eval_eq_bilin, a3QuadInvariant_eval_eq_bilin,
    ← a3ExtSimpleRefl_a3ExtRootVecReal, lorentzianBilin8_a3ExtSimpleRefl]

theorem a3QuadInvariant_eval_single (i : Fin 6) :
    a3QuadInvariant.eval (Pi.single i 1) = 2 := by
  rw [a3QuadInvariant_eval_eq_bilin, a3ExtRootVecReal_def]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_smul, ← a3ExtCartanMatrix_eq_bilin]
    have hd : a3ExtCartanMatrix i i = 2 := by fin_cases i <;> simp [a3ExtCartanMatrix_apply]
    rw [hd]; norm_num
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma deg_two_eval_decompose {R : MvPolynomial (Fin 6) ℝ} (hR : R.IsHomogeneous 2)
    (hdiag : ∀ i : Fin 6, R.eval (Pi.single i 1) = 0) :
    ∀ (x : Fin 6 → ℝ),
      R.eval x = ∑ i : Fin 6, ∑ j ∈ Finset.Ioi i,
        R.eval (Pi.single i 1 + Pi.single j 1) * x i * x j := by
  have hsingle_coeff : ∀ i : Fin 6, R.coeff (Finsupp.single i 2) = 0 := by
    intro i
    have h0 := hdiag i
    rw [eval_eq'] at h0
    rw [Finset.sum_eq_single (Finsupp.single i 2)] at h0
    · have hprod : (∏ j : Fin 6, (Pi.single i (1 : ℝ) j) ^ ((Finsupp.single i 2 : Fin 6 →₀ ℕ) j)) =
          (1 : ℝ) := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji]
      rw [hprod, mul_one] at h0
      exact h0
    · intro d hd hne
      have hdeg : Finsupp.weight 1 d = 2 := hR (mem_support_iff.mp hd)
      have hzero : ∃ k : Fin 6, k ≠ i ∧ d k ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hs : d i = 2 := by
          have : ∑ k : Fin 6, d k = 2 := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
          rw [Finset.sum_eq_single i (fun k _ hk ↦ hnone k hk)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)] at this
          exact this
        apply hne
        ext k
        by_cases hki : k = i
        · subst hki; simp [hs]
        · simp [hnone k hki, Finsupp.single_eq_of_ne hki]
      obtain ⟨k, hki, hk⟩ := hzero
      have hprod : (∏ j : Fin 6, (Pi.single i (1 : ℝ) j) ^ d j) = (0 : ℝ) :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hki, hk])
      simp [hprod]
    · intro hi; simp [notMem_support_iff.mp hi]
  have hpair_coeff : ∀ i j : Fin 6, i < j →
      R.coeff (Finsupp.single i 1 + Finsupp.single j 1) =
        R.eval (Pi.single i 1 + Pi.single j 1) := by
    intro i j hij
    rw [eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single i 1 + Finsupp.single j 1)]
    · have hprod : (∏ k : Fin 6, ((Pi.single i (1 : ℝ) + Pi.single j 1 : Fin 6 → ℝ) k) ^
          ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 6 →₀ ℕ) k)) = (1 : ℝ) := by
        refine Finset.prod_eq_one fun k _ ↦ ?_
        simp only [Pi.add_apply]
        by_cases hki : k = i
        · subst hki; simp [hij.ne]
        · by_cases hkj : k = j
          · subst hkj; simp [hij.ne']
          · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
      rw [hprod, mul_one]
    · intro d hd hne
      have hdeg : Finsupp.weight 1 d = 2 := hR (mem_support_iff.mp hd)
      by_cases hother : ∃ k : Fin 6, k ≠ i ∧ k ≠ j ∧ d k ≠ 0
      · obtain ⟨k, hki, hkj, hk⟩ := hother
        have hprod : (∏ m : Fin 6, (Pi.single i (1 : ℝ) m + Pi.single j (1 : ℝ) m) ^ d m) =
            (0 : ℝ) :=
          Finset.prod_eq_zero (Finset.mem_univ k)
            (by simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hk])
        simp [hprod]
      · push Not at hother
        have hs : d i + d j = 2 := by
          have hs0 : ∑ m : Fin 6, d m = 2 := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
          have he : ∑ m ∈ ({i, j} : Finset (Fin 6)), d m = 2 := by
            rw [← hs0]
            refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            exact hother m hm.1 hm.2
          rw [Finset.sum_pair hij.ne] at he
          exact he
        have hd_cases : d = Finsupp.single i 2 ∨ d = Finsupp.single j 2 := by
          have hni : d i ≠ 1 := by
            intro hi1
            have hj1 : d j = 1 := by omega
            apply hne
            ext m
            by_cases hmi : m = i
            · subst hmi; simp [hi1, hij.ne]
            · by_cases hmj : m = j
              · subst hmj; simp [hj1, hij.ne']
              · simp [hother m hmi hmj, Finsupp.single_eq_of_ne hmi, Finsupp.single_eq_of_ne hmj]
          have hdi : d i = 2 ∨ d i = 0 := by omega
          rcases hdi with hi2 | hi0
          · left; ext m
            by_cases hmi : m = i
            · subst hmi; simp [hi2]
            · have hdj : d j = 0 := by omega
              by_cases hmj : m = j
              · subst hmj; simp [hdj, hij.ne']
              · simp [hother m hmi hmj, Finsupp.single_eq_of_ne hmi]
          · right; ext m
            have hdj : d j = 2 := by omega
            by_cases hmj : m = j
            · subst hmj; simp [hdj]
            · by_cases hmi : m = i
              · subst hmi; simp [hi0, hij.ne]
              · simp [hother m hmi hmj, Finsupp.single_eq_of_ne hmj]
        rcases hd_cases with rfl | rfl
        · simp [hsingle_coeff i]
        · simp [hsingle_coeff j]
    · intro hi; simp [notMem_support_iff.mp hi]
  intro x
  rw [eval_eq']
  have hsub : R.support ⊆ Finset.biUnion Finset.univ (fun i : Fin 6 ↦
      (Finset.Ioi i).image (fun j ↦ Finsupp.single i 1 + Finsupp.single j 1)) := by
    intro d hd
    have hdeg : Finsupp.weight 1 d = 2 := hR (mem_support_iff.mp hd)
    have hnonzero : ∀ i : Fin 6, d ≠ Finsupp.single i 2 := by
      intro i heq
      rw [heq] at hd
      exact mem_support_iff.mp hd (hsingle_coeff i)
    have hs : ∑ i : Fin 6, d i = 2 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    have hex1 : ∃ i : Fin 6, d i = 1 := by
      by_contra hno1
      push Not at hno1
      have hne2 : ∀ i : Fin 6, d i ≠ 2 := by
        intro i hi2
        apply hnonzero i
        ext k
        by_cases hki : k = i
        · subst hki; simp [hi2]
        · have hk0 : d k = 0 := by
            have hle : d i + d k ≤ ∑ m : Fin 6, d m := by
              have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) d (Finset.mem_univ i)
              have h2 : d k ≤ ∑ m ∈ Finset.univ.erase i, d m :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
              omega
            omega
          simp [hk0, Finsupp.single_eq_of_ne hki]
      have h0 : ∀ i : Fin 6, d i = 0 := by
        intro i
        have hle : d i ≤ ∑ m : Fin 6, d m := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
        have h1 := hno1 i
        have h2 := hne2 i
        omega
      simp [h0] at hs
    obtain ⟨i₀, hi₀⟩ := hex1
    have hex2 : ∃ j : Fin 6, j ≠ i₀ ∧ d j = 1 := by
      by_contra hnone
      push Not at hnone
      have hs' : d i₀ = 2 := by
        have h0 : ∀ k : Fin 6, k ≠ i₀ → d k = 0 := by
          intro k hki
          have hle : d i₀ + d k ≤ ∑ m : Fin 6, d m := by
            have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) d (Finset.mem_univ i₀)
            have h2 : d k ≤ ∑ m ∈ Finset.univ.erase i₀, d m :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
            omega
          have hne1 := hnone k hki
          omega
        have := Finset.sum_eq_single i₀ (fun k _ hk ↦ h0 k hk)
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)
        omega
      omega
    obtain ⟨j₀, hj₀ne, hj₀⟩ := hex2
    have hd_eq : d = Finsupp.single i₀ 1 + Finsupp.single j₀ 1 := by
      ext k
      have h0 : ∀ m : Fin 6, m ≠ i₀ → m ≠ j₀ → d m = 0 := by
        intro m hmi hmj
        have hle : d i₀ + d j₀ + d m ≤ ∑ r : Fin 6, d r := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) d (Finset.mem_univ i₀)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i₀) d
            (Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩)
          have h3 : d m ≤ ∑ r ∈ (Finset.univ.erase i₀).erase j₀, d r :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩⟩)
          omega
        omega
      by_cases hki : k = i₀
      · subst hki; simp [hi₀, Finsupp.single_eq_of_ne hj₀ne.symm]
      · by_cases hkj : k = j₀
        · subst hkj; simp [hj₀, Finsupp.single_eq_of_ne hj₀ne]
        · simp [h0 k hki hkj, Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
    rw [Finset.mem_biUnion]
    rcases lt_trichotomy i₀ j₀ with hlt | rfl | hgt
    · refine ⟨i₀, Finset.mem_univ _, Finset.mem_image.mpr ⟨j₀, Finset.mem_Ioi.mpr hlt, hd_eq.symm⟩⟩
    · exact absurd rfl hj₀ne
    · refine ⟨j₀, Finset.mem_univ _, Finset.mem_image.mpr ⟨i₀, Finset.mem_Ioi.mpr hgt, ?_⟩⟩
      rw [add_comm, hd_eq]
  rw [Finset.sum_subset hsub (fun d _ hd ↦ by
    simp only [notMem_support_iff] at hd; simp [hd])]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      rw [hpair_coeff i j hij]
      have hprod : (∏ k : Fin 6, x k ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 6 →₀ ℕ) k)) =
          x i * x j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)]
        have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
            x k ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 6 →₀ ℕ) k)) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          simp only [Finset.mem_erase] at hk
          simp [Finsupp.single_eq_of_ne hk.2.1, Finsupp.single_eq_of_ne hk.1]
        rw [hrest, mul_one]
        simp [hij.ne, hij.ne']
      rw [hprod, mul_assoc]
    · intro a ha b hb hab
      have h1 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f b) hab
      have hb_ne : b ≠ i := (Finset.mem_Ioi.mp hb).ne'
      by_contra hne
      simp [Finsupp.single_eq_of_ne hb_ne, Finsupp.single_eq_of_ne (Ne.symm hne)] at h1
  · intro i _ j _ hij s hsi hsj d hd
    have h1 := hsi hd
    have h2 := hsj hd
    simp only [Finset.mem_image, Finset.mem_Ioi] at h1 h2
    obtain ⟨a, hai, hda⟩ := h1
    obtain ⟨b, hbj, hdb⟩ := h2
    have heq := hda.trans hdb.symm
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hval := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) heq
      have hia : i ≠ a := hai.ne
      have hij' : i ≠ j := hlt.ne
      have hib : i ≠ b := (lt_trans hlt hbj).ne
      simp [hia, hij', hib] at hval
    · exact absurd rfl hij
    · have hval := congrArg (fun f : Fin 6 →₀ ℕ ↦ f j) heq
      have hji : j ≠ i := hgt.ne
      have hja : j ≠ a := (lt_trans hgt hai).ne
      have hjb : j ≠ b := hbj.ne
      simp [hji, hja, hjb] at hval

/-- Every homogeneous degree-2 polynomial invariant under `W((A₃)_{-2})` is a real scalar multiple
of `a3QuadInvariant` (`I_2`). -/
theorem a3Invariant_deg_two {P : MvPolynomial (Fin 6) ℝ}
    (hdeg : P.IsHomogeneous 2) (hinv : IsA3WeylInvariant P) :
    P = (P.eval (Pi.single 0 1) / 2) • a3QuadInvariant := by
  let c : ℝ := P.eval (Pi.single 0 1) / 2
  let R : MvPolynomial (Fin 6) ℝ := P - c • a3QuadInvariant
  have hRdeg : R.IsHomogeneous 2 := by
    refine hdeg.sub ?_
    rw [Algebra.smul_def, algebraMap_eq]
    simpa only [zero_add] using (isHomogeneous_C _ _).mul a3QuadInvariant_isHomogeneous
  have hRinv : IsA3WeylInvariant R := by
    rw [isA3WeylInvariant_iff_simpleRefl]
    intro i x
    have hp := (isA3WeylInvariant_iff_simpleRefl P).mp hinv i x
    have hq := (isA3WeylInvariant_iff_simpleRefl a3QuadInvariant).mp
      a3QuadInvariant_isA3WeylInvariant i x
    simp only [R, map_sub, smul_eq_C_mul, map_mul, eval_C, hp, hq]
  have hstep : ∀ i j : Fin 6, a3ExtCartanMatrix i j = -1 →
      R.eval (Pi.single j 1) = R.eval (Pi.single i 1) := by
    intro i j hij
    have hneq : j ≠ i := by
      intro h; subst h
      have : a3ExtCartanMatrix j j = 2 := by fin_cases j <;> simp [a3ExtCartanMatrix_apply]
      omega
    have hev1 : R.eval (Pi.single j 1) = R.eval (Pi.single j 1 + Pi.single i 1) := by
      have hi := (isA3WeylInvariant_iff_simpleRefl R).mp hRinv i (Pi.single j 1)
      have hji : a3ExtCartanMatrix j i = -1 := by
        rw [a3ExtCartanMatrix_isSymm.apply i j]; exact hij
      rw [a3ExtCoordRefl_single_other i j hneq, hji] at hi
      simpa using hi.symm
    have hev2 : R.eval (Pi.single i 1) = R.eval (Pi.single j 1 + Pi.single i 1) := by
      have hj := (isA3WeylInvariant_iff_simpleRefl R).mp hRinv j (Pi.single i 1)
      rw [a3ExtCoordRefl_single_other j i hneq.symm, hij] at hj
      simpa [add_comm] using hj.symm
    exact hev1.trans hev2.symm
  have hr0 : R.eval (Pi.single 0 1) = 0 := by
    simp [R, c, smul_eq_C_mul, a3QuadInvariant_eval_single 0]
  have hr1 : R.eval (Pi.single 1 1) = 0 := by
    rw [hstep 0 1 (by simp [a3ExtCartanMatrix_apply]), hr0]
  have hr2 : R.eval (Pi.single 2 1) = 0 := by
    rw [hstep 1 2 (by simp [a3ExtCartanMatrix_apply]), hr1]
  have hr3 : R.eval (Pi.single 3 1) = 0 := by
    rw [hstep 2 3 (by simp [a3ExtCartanMatrix_apply]), hr2]
  have hr4 : R.eval (Pi.single 4 1) = 0 := by
    rw [hstep 3 4 (by simp [a3ExtCartanMatrix_apply]), hr3]
  have hr5 : R.eval (Pi.single 5 1) = 0 := by
    rw [hstep 2 5 (by simp [a3ExtCartanMatrix_apply]), hr2]
  have hdiag : ∀ i : Fin 6, R.eval (Pi.single i 1) = 0 := by
    intro i; fin_cases i <;> assumption
  have hcross : ∀ i j : Fin 6, i < j → R.eval (Pi.single i 1 + Pi.single j 1) = 0 := by
    intro i j hij
    have hM : a3ExtCartanMatrix i j = -1 ∨ a3ExtCartanMatrix i j = 0 := by
      clear hRdeg hRinv hstep hr0 hr1 hr2 hr3 hr4 hr5 hdiag
      fin_cases i <;> fin_cases j <;> dsimp only <;>
        first
        | exact absurd hij (by decide)
        | exact Or.inl (by rw [a3ExtCartanMatrix_apply]; rfl)
        | exact Or.inr (by rw [a3ExtCartanMatrix_apply]; rfl)
    rcases hM with hm1 | h0
    · have hneq : j ≠ i := hij.ne'
      have hi := (isA3WeylInvariant_iff_simpleRefl R).mp hRinv i (Pi.single j 1)
      have hji : a3ExtCartanMatrix j i = -1 := by
        rw [a3ExtCartanMatrix_isSymm.apply i j]; exact hm1
      rw [a3ExtCoordRefl_single_other i j hneq, hji, hdiag j] at hi
      simpa [add_comm] using hi
    · have hrefl : a3ExtCoordRefl i (Pi.single i 1 + Pi.single j 1) =
          -(Pi.single i 1) + Pi.single j 1 := by
        rw [map_add, a3ExtCoordRefl_single_self, a3ExtCoordRefl_single_other i j hij.ne']
        have hji : a3ExtCartanMatrix j i = 0 := by
          rw [a3ExtCartanMatrix_isSymm.apply i j]; exact h0
        simp [hji]
      have hi := (isA3WeylInvariant_iff_simpleRefl R).mp hRinv i (Pi.single i 1 + Pi.single j 1)
      rw [hrefl] at hi
      have hsum := deg_two_eval_decompose hRdeg hdiag (Pi.single i 1 + Pi.single j 1)
      have hdiff := deg_two_eval_decompose hRdeg hdiag (-(Pi.single i 1) + Pi.single j 1)
      have hneg : R.eval (-(Pi.single i 1) + Pi.single j 1) =
          -(R.eval (Pi.single i 1 + Pi.single j 1)) := by
        rw [hdiff, hsum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hab : a < b := Finset.mem_Ioi.mp hb
        by_cases hai : a = i
        · subst hai
          by_cases hbj : b = j
          · subst hbj; simp [hij.ne, hij.ne']
          · simp [hab.ne', hbj, hij.ne]
        · by_cases haj : a = j
          · subst haj
            have hbi : b ≠ i := (lt_trans hij hab).ne'
            simp [hai, hbi, hab.ne']
          · simp [hai, haj]
      linarith
  have hR0 : R = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [deg_two_eval_decompose hRdeg hdiag x, map_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hcross i j (Finset.mem_Ioi.mp hj), zero_mul, zero_mul]
  exact sub_eq_zero.mp hR0

/-- Case-1 counterexample to printed Eq. (653): `∑ x_i^2 + I_2(x)` fails `σ_{-1}`-invariance
(`a3ExtCoordRefl 1`) at `e_0 = (1, 0, 0, 0, 0, 0)` (`α_{-2}`), giving `3` vs `4` at
`σ_{-1}(e_0) = (1, 1, 0, 0, 0, 0)`. -/
theorem eq653_printed_counterexample :
    ¬IsA3WeylInvariant ((∑ i : Fin 6, X i ^ 2) + a3QuadInvariant) := by
  intro hinv
  have h := (isA3WeylInvariant_iff_simpleRefl _).mp hinv 1 (Pi.single 0 1)
  have hrefl : a3ExtCoordRefl 1 (Pi.single 0 (1 : ℝ)) = Pi.single 0 1 + Pi.single 1 1 := by
    rw [a3ExtCoordRefl_single_other 1 0 (by decide)]
    have h01 : a3ExtCartanMatrix 0 1 = -1 := by simp [a3ExtCartanMatrix_apply]
    simp [h01]
  rw [hrefl] at h
  simp only [map_add, map_sum, map_pow, eval_X, Pi.add_apply, a3QuadInvariant_eval_eq_bilin] at h
  have hs1 : (∑ i : Fin 6, (Pi.single (0 : Fin 6) (1 : ℝ) i + Pi.single 1 (1 : ℝ) i) ^ 2) =
      (2 : ℝ) := by
    simp [Fin.sum_univ_six, Pi.single_apply]; norm_num
  have hs2 : (∑ i : Fin 6, (Pi.single (0 : Fin 6) (1 : ℝ) i) ^ 2) = (1 : ℝ) := by
    simp [Pi.single_apply]
  have hb1 : lorentzianBilin8 (a3ExtRootVecReal (Pi.single 0 1 + Pi.single 1 1))
      (a3ExtRootVecReal (Pi.single 0 1 + Pi.single 1 1)) = 2 := by
    rw [← a3QuadInvariant_eval_eq_bilin, ← hrefl,
      (isA3WeylInvariant_iff_simpleRefl a3QuadInvariant).mp
        a3QuadInvariant_isA3WeylInvariant 1 (Pi.single 0 1),
      a3QuadInvariant_eval_single 0]
  have hb2 : lorentzianBilin8 (a3ExtRootVecReal (Pi.single 0 1))
      (a3ExtRootVecReal (Pi.single 0 1)) = 2 := by
    rw [← a3QuadInvariant_eval_eq_bilin, a3QuadInvariant_eval_single 0]
  rw [hs1, hs2, hb1, hb2] at h
  norm_num at h

end Papers.arxiv_2307_02613
