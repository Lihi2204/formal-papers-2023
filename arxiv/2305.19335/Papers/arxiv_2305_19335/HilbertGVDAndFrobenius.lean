/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.FrobeniusSplitting.InitialTermCriterion
public import PaperLib.RingTheory.Groebner.GeometricVertexDecomposition
public import PaperLib.RingTheory.Groebner.WeightedHilbert
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2305_19335.GroebnerBasis

import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted Hilbert Series, Geometric Vertex Decomposability, and Frobenius Splitting

Formalization of Sections 5.3–5.5, the introduction `corollary*`, Erratum 4, and joint $n = 4$
intended-domain witnesses of Cummings--Da Silva--Harada--Rajchgot (`arXiv:2305.19335`).

## Main declarations

- Section 5.3 (Weighted Hilbert series): `weightedHilbertSeries_cellRing_eq_initialIdeal`,
  `weightedHilbertSeries_cellRing_of_isWeightedHomogeneous_of_height_eq`,
  `example_cellWeight_egPerm`, `example_cellPoly_egPerm_isWeightedHomogeneous`,
  `isWeightedHomogeneous_cellPoly`, `isWeightedHomogeneous_cellPoly_of_le_succ`,
  `isHomogeneous_hessCellIdeal`, `erratum4_hilbert_degree_all_k_gt_hl_counterexample`,
  `cellWeight_cellPivot_nonzeroGenIdx`, `cellWeight_cellSeqPivot`,
  `weightedHilbertSeries_hessCellIdeal_mul_denom`, `weightedHilbertSeries_hessCellIdeal_eq_mul_inv`,
  `weightedHilbertSeries_hessCellIdeal_rat_eq_mul_inv`,
  `weightedHilbertSeries_hessCellIdeal_eq_nonpivot_prod_inv`.
- Section 5.4 (Geometric vertex decomposability):
  `isCompatiblyGeometricallyVertexDecomposable_of_indet_initial`,
  `isCompatiblyGeometricallyVertexDecomposable_hessCellIdeal`,
  `isGeometricallyVertexDecomposable_hessCellIdeal`.
- Section 5.5 (Simultaneous Frobenius splitting): `minIndecompHess`,
  `isIndecomposableHessenberg_minIndecompHess`, `isHessPerm_minIndecompHess`,
  `minIndecompHess_le`, `cellSplitGenProd`, `leadingTerm_cellSplitGenProd`, `cellSplitPoly`,
  `cellSplitPoly_mul_leadingTerm_cellSplitGenProd`, `cellSplitGenProd_dvd_cellSplitPoly`,
  `cellPoly_dvd_cellSplitPoly`, `leadingCoeff_cellSplitPoly`, `degree_cellSplitPoly`,
  `leadingTerm_cellSplitPoly`, `cellFrobeniusSplitting`,
  `isCompatible_cellFrobeniusSplitting_hessCellIdeal`,
  `isFrobeniusSplit_quotient_hessCellIdeal`, `isReduced_quotient_hessCellIdeal`.
- Intro `corollary*` and witnesses: `intro_main_corollary`, `joint_witness_n4_3421`,
  `joint_witness_n4_3214`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.19335`):
`\label{lem: Hilbert Series}` (Lemma 5.7 / `[Eisenbud, Theorem 15.26 and Exercise 21.17]`),
`\label{remark: two degrees agree}` (Remark 5.8), Example 5.9, `\label{lem:grading}` (Lemma 5.10),
Theorem 5.11 and Remark 5.12, `\label{lem:irr init implies gvd}` (Lemma 5.13 / `[DSH, Lemma 3.6]`),
`\label{thm:GVDSchubertCell}` (Proposition 5.14), Theorem 5.15
(`[DSH, Theorem 5.8 and Corollary 5.9]`), and Intro `corollary*`.

## Formalization Notes

Erratum 4: In Theorem 5.11 (`main.tex` lines 939–956), the claim that
$\mathrm{in}_{<_n^w}(g^w_{k,\ell}) = -z_{n+1-v_w(k),\,v_w^{-1}(v_w(\ell)+1)}$ has degree
$v_w(k) - v_w(\ell) - 1$ for all $k > h(\ell)$ requires restricting to $v_w(k) > v_w(\ell) + 1$
(matching the proof and Hilbert numerator product), as witnessed by
`erratum4_hilbert_degree_all_k_gt_hl_counterexample` at $n = 3$, $h = (2, 3, 3)$, $w = 213$.
-/

@[expose] public section

open AlgebraicGeometry Module.CompleteFlag PaperLib
open scoped MonomialOrder

namespace Papers.arxiv_2305_19335

/-! ### 1. Section 5.3: Weighted Hilbert series and Erratum 4 -/

section WeightedHilbert

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- For any `cellWeight w`-homogeneous ideal `I ⊆ K[z_w]` and any monomial order `m`, passing to
`m.initialIdeal I` preserves the weighted Hilbert series. -/
theorem weightedHilbertSeries_cellRing_eq_initialIdeal (K : Type*) [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (m : MonomialOrder (CellIdx w))
    {I : Ideal (MvPolynomial (CellIdx w) K)}
    (hI : I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (cellWeight w))) :
    MvPolynomial.weightedHilbertSeries K (cellWeight w) I =
      MvPolynomial.weightedHilbertSeries K (cellWeight w) (m.initialIdeal I) :=
  MvPolynomial.weightedHilbertSeries_eq_initialIdeal K m (cellWeight w) hI

/-- For a `cellWeight w`-homogeneous complete intersection `I = ⟨f₀, …, f_{r-1}⟩ ⊊ K[z_w]` of
height `r` with `deg(f_i) = d_i`, `H_{R/I}(t) = H_R(t) * ∏ i, (1 - t^{d_i})`. -/
theorem weightedHilbertSeries_cellRing_of_isWeightedHomogeneous_of_height_eq (K : Type*)
    [Field K] {n : ℕ} (w : Equiv.Perm (Fin n)) {r : ℕ}
    {f : Fin r → MvPolynomial (CellIdx w) K} {d : Fin r → ℕ}
    (hf_hom : ∀ i, (f i).IsWeightedHomogeneous (cellWeight w) (d i))
    (hI_ne : Ideal.span (Set.range f) ≠ ⊤)
    (hht : (Ideal.span (Set.range f)).height = r) :
    MvPolynomial.weightedHilbertSeries K (cellWeight w) (Ideal.span (Set.range f)) =
      MvPolynomial.weightedHilbertSeries K (cellWeight w) ⊥ *
        ∏ i : Fin r, (1 - PowerSeries.X ^ d i) :=
  MvPolynomial.weightedHilbertSeries_of_isWeightedHomogeneous_of_height_eq
    (cellWeight_pos w) hf_hom hI_ne hht

/-- For any `w : Equiv.Perm (Fin n)` and `k, l : Fin n`, `cellPoly R w k l` is
`cellWeight w`-homogeneous of degree `(vPerm w k).val - (vPerm w l).val - 1`. -/
theorem isWeightedHomogeneous_cellPoly (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (k l : Fin n) :
    MvPolynomial.IsWeightedHomogeneous (cellWeight w) (cellPoly R w k l)
      ((vPerm w k).val - (vPerm w l).val - 1) := by
  rw [cellPoly_eq_psiMap_patchPoly, psiMap_def]
  refine (isWeightedHomogeneous_patchPoly_revPerm R (vPerm w k) (vPerm w l)).aeval fun p ↦ ?_
  by_cases hp : p ∈ droppedVars w
  · simp only [hp, ↓reduceDIte]
    exact MvPolynomial.isWeightedHomogeneous_zero R _ _
  · simp only [hp, ↓reduceDIte, ← cellWeight_psiVar w p hp]
    exact MvPolynomial.isWeightedHomogeneous_X R (cellWeight w) _

/-- When `(vPerm w k).val ≤ (vPerm w l).val + 1`, `cellPoly R w k l` is `0` or `1`, hence
`cellWeight w`-homogeneous of degree `0`. -/
theorem isWeightedHomogeneous_cellPoly_of_le_succ (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {k l : Fin n} (hle : (vPerm w k).val ≤ (vPerm w l).val + 1) :
    (cellPoly R w k l = 0 ∨ cellPoly R w k l = 1) ∧
      MvPolynomial.IsWeightedHomogeneous (cellWeight w) (cellPoly R w k l) 0 := by
  have hdeg : (vPerm w k).val - (vPerm w l).val - 1 = 0 := by omega
  have hhom : MvPolynomial.IsWeightedHomogeneous (cellWeight w) (cellPoly R w k l) 0 :=
    hdeg ▸ isWeightedHomogeneous_cellPoly R w k l
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨Or.inr (cellPoly_eq_one_of_vPerm_eq_succ R w heq.symm), hhom⟩
  · exact ⟨Or.inl (cellPoly_eq_zero_of_vPerm_le R w (Fin.le_def.mpr (by omega))), hhom⟩

/-- `hessCellIdeal R w h` is homogeneous with respect to the positive grading `cellWeight w` on
`R[z_w]`. -/
theorem isHomogeneous_hessCellIdeal (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    (hessCellIdeal R w h).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule R (cellWeight w)) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨k, l, _, rfl⟩
  exact ⟨_, (MvPolynomial.mem_weightedHomogeneousSubmodule R (cellWeight w) _ _).mpr
    (isWeightedHomogeneous_cellPoly R w k l)⟩

/-- For `n = 4, w = 3421`, the five coordinates `z_{1,1}, z_{1,2}, z_{1,3}, z_{2,1}, z_{2,2}` have
matching torus and `ψ_w`-pullback weights `2, 3, 1, 1, 2`, matching
`x_{1,2}, x_{1,1}, x_{1,3}, x_{2,2}, x_{2,1}`. -/
theorem example_cellWeight_egPerm :
    let x01 : PatchIdx (Fin.revPerm (n := 4)) := ⟨(0, 1), by decide⟩
    let x00 : PatchIdx (Fin.revPerm (n := 4)) := ⟨(0, 0), by decide⟩
    let x02 : PatchIdx (Fin.revPerm (n := 4)) := ⟨(0, 2), by decide⟩
    let x11 : PatchIdx (Fin.revPerm (n := 4)) := ⟨(1, 1), by decide⟩
    let x10 : PatchIdx (Fin.revPerm (n := 4)) := ⟨(1, 0), by decide⟩
    let z00 : CellIdx egPerm := ⟨(0, 0), by decide⟩
    let z01 : CellIdx egPerm := ⟨(0, 1), by decide⟩
    let z02 : CellIdx egPerm := ⟨(0, 2), by decide⟩
    let z10 : CellIdx egPerm := ⟨(1, 0), by decide⟩
    let z11 : CellIdx egPerm := ⟨(1, 1), by decide⟩
    (psiVar egPerm x01 (by decide) = z00 ∧ cellWeight egPerm z00 = 2 ∧ w0Weight x01 = 2) ∧
    (psiVar egPerm x00 (by decide) = z01 ∧ cellWeight egPerm z01 = 3 ∧ w0Weight x00 = 3) ∧
    (psiVar egPerm x02 (by decide) = z02 ∧ cellWeight egPerm z02 = 1 ∧ w0Weight x02 = 1) ∧
    (psiVar egPerm x11 (by decide) = z10 ∧ cellWeight egPerm z10 = 1 ∧ w0Weight x11 = 1) ∧
    (psiVar egPerm x10 (by decide) = z11 ∧ cellWeight egPerm z11 = 2 ∧ w0Weight x10 = 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide

/-- For `n = 4, w = 3421`, `g^w_{4,1}` (`cellPoly ℚ egPerm 3 0`) is `cellWeight egPerm`-homogeneous
of degree `1` and `g^w_{4,2}` (`cellPoly ℚ egPerm 3 1`) is `cellWeight egPerm`-homogeneous of
degree `2`. -/
theorem example_cellPoly_egPerm_isWeightedHomogeneous :
    MvPolynomial.IsWeightedHomogeneous (cellWeight egPerm) (cellPoly ℚ egPerm 3 0) 1 ∧
      MvPolynomial.IsWeightedHomogeneous (cellWeight egPerm) (cellPoly ℚ egPerm 3 1) 2 := by
  have h30 : (vPerm egPerm 3).val - (vPerm egPerm 0).val - 1 = 1 := by decide
  have h31 : (vPerm egPerm 3).val - (vPerm egPerm 1).val - 1 = 2 := by decide
  exact ⟨h30 ▸ isWeightedHomogeneous_cellPoly ℚ egPerm 3 0,
    h31 ▸ isWeightedHomogeneous_cellPoly ℚ egPerm 3 1⟩

/-- Counterexample to the unguarded initial-term degree formula across all `h ℓ < k`: at `n = 3`,
`h = ![1, 2, 2]`, `w = Equiv.swap 0 1` (`213`), we have `IsIndecomposableHessenberg h`,
`IsHessPerm h w`, and `h 0 < 2`, yet `cellPoly ℚ w 2 0 = 0`, its initial term is `0`, and
`(vPerm w 2).val ≤ (vPerm w 0).val`. -/
theorem erratum4_hilbert_degree_all_k_gt_hl_counterexample :
    let h : Fin 3 → Fin 3 := ![1, 2, 2]
    let w : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧ h 0 < 2 ∧
      cellPoly ℚ w 2 0 = 0 ∧ (cellMonomialOrder w).leadingTerm (cellPoly ℚ w 2 0) = 0 ∧
      (vPerm w 2).val ≤ (vPerm w 0).val ∧
      ((vPerm w 2).val : ℤ) - (vPerm w 0).val - 1 = -2 := by
  intro h w
  have hz : cellPoly ℚ w 2 0 = 0 := cellPoly_eq_zero_of_vPerm_le ℚ w (by decide)
  exact ⟨by decide, by decide, by decide, hz, by rw [hz, MonomialOrder.leadingTerm_zero],
    by decide, by decide⟩

/-- Weight of the `cellPivot` variable for each surviving generator `q : NonzeroGenIdx w h`. -/
theorem cellWeight_cellPivot_nonzeroGenIdx {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)}
    (hw : IsHessPerm h w) (q : NonzeroGenIdx w h) :
    cellWeight w (cellPivot w hw q.1.1 q.1.2 q.2.1.le q.2.2) =
      (vPerm w q.1.1).val - (vPerm w q.1.2).val - 1 :=
  cellWeight_cellPivot w hw q.1.1 q.1.2 q.2.1.le q.2.2

/-- Weight of the `i`-th triangular pivot variable `cellSeqPivot w h hw i`. -/
theorem cellWeight_cellSeqPivot {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)}
    (hw : IsHessPerm h w) (i : Fin (cellIdealHeight w h)) :
    cellWeight w (cellSeqPivot w h hw i) =
      (vPerm w (cellGenEquiv w h i).1.1).val - (vPerm w (cellGenEquiv w h i).1.2).val - 1 :=
  cellWeight_cellPivot w hw _ _ _ _

private lemma constantCoeff_prod_one_sub_X_pow {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i) :
    PowerSeries.constantCoeff (∏ i ∈ s, (1 - PowerSeries.X ^ d i : PowerSeries ℤ)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have h0 : d i ≠ 0 := (hd i hi).ne'
  simp [h0]

/-- Denominator-cleared identity in `ℤ⟦X⟧` for the weighted Hilbert series of
`K[z_w] ⧸ hessCellIdeal K w h`: `H(t) * ∏ p : CellIdx w, (1 - t^{cellWeight w p}) =
∏ q : NonzeroGenIdx w h, (1 - t^{v_w(k) - v_w(ℓ) - 1})`. -/
theorem weightedHilbertSeries_hessCellIdeal_mul_denom (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h) *
        (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) =
      ∏ q : NonzeroGenIdx w h,
        (1 - PowerSeries.X ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1)) := by
  have htri := isTriangularSeq_cellSeqPoly K hw
  have hci := htri.isCompleteIntersectionOfHeight
  have hhom : ∀ i : Fin (cellIdealHeight w h),
      (cellSeqPoly K w h i).IsWeightedHomogeneous (cellWeight w)
        ((vPerm w (cellGenEquiv w h i).1.1).val -
          (vPerm w (cellGenEquiv w h i).1.2).val - 1) :=
    fun i ↦ isWeightedHomogeneous_cellPoly K w _ _
  have hmul :=
    MvPolynomial.weightedHilbertSeries_mul_prod_one_sub_X_pow_of_isWeightedHomogeneous_of_height_eq
      (cellWeight_pos w) hhom hci.1 hci.2.1
  rw [span_range_cellSeqPoly K hw] at hmul
  rw [hmul]
  exact Fintype.prod_equiv (cellGenEquiv w h) _ _ fun i ↦ rfl

/-- Explicit series formula in `ℤ⟦X⟧` via `PowerSeries.invOfUnit`: over any `[Field K]` with
`hw : IsHessPerm h w`,
`H_{K[z_w]/J_{w,h}}(t) = (∏ q : NonzeroGenIdx w h, (1 - t^{v_w(k) - v_w(ℓ) - 1})) * denom⁻¹`. -/
theorem weightedHilbertSeries_hessCellIdeal_eq_mul_inv (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h) =
      (∏ q : NonzeroGenIdx w h,
        (1 - PowerSeries.X ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1))) *
        PowerSeries.invOfUnit (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) 1 := by
  have hcc : PowerSeries.constantCoeff (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) =
      ((1 : ℤˣ) : ℤ) :=
    constantCoeff_prod_one_sub_X_pow Finset.univ (cellWeight w) fun p _ ↦ cellWeight_pos w p
  calc MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h)
      = MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h) *
          ((∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) *
            PowerSeries.invOfUnit
              (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hcc, mul_one]
    _ = (MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h) *
          (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p))) *
          PowerSeries.invOfUnit
            (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) 1 := by
        rw [mul_assoc]
    _ = (∏ q : NonzeroGenIdx w h,
          (1 - PowerSeries.X ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1))) *
          PowerSeries.invOfUnit
            (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) 1 := by
        rw [weightedHilbertSeries_hessCellIdeal_mul_denom K hw]

/-- Rational-coefficient fraction form in `ℚ⟦X⟧`: after mapping coefficients into `ℚ⟦X⟧`, the
weighted Hilbert series equals the numerator product times
`(∏ p : CellIdx w, (1 - X ^ cellWeight w p))⁻¹`. -/
theorem weightedHilbertSeries_hessCellIdeal_rat_eq_mul_inv (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    PowerSeries.map (Int.castRingHom ℚ)
        (MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h)) =
      (∏ q : NonzeroGenIdx w h,
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1))) *
        (∏ p : CellIdx w, (1 - (PowerSeries.X : PowerSeries ℚ) ^ cellWeight w p))⁻¹ := by
  let D : PowerSeries ℚ := ∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)
  have hD_cc : PowerSeries.constantCoeff D ≠ 0 := by
    have h1 : PowerSeries.constantCoeff D = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      have h0 : cellWeight w p ≠ 0 := (cellWeight_pos w p).ne'
      simp [h0]
    rw [h1]
    exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hD_cc]
  have hmul := congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (weightedHilbertSeries_hessCellIdeal_mul_denom K hw)
  simpa [D, PowerSeries.map_X] using hmul

/-- Cancelled non-pivot product identity: multiplying the weighted Hilbert series of
`K[z_w] ⧸ hessCellIdeal K w h` by `∏ (1 - t^{cellWeight w p})` over non-pivot variables `p` equals
`1`. -/
theorem weightedHilbertSeries_hessCellIdeal_eq_nonpivot_prod_inv (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    let piv : NonzeroGenIdx w h → CellIdx w := fun q ↦ cellPivot w hw q.1.1 q.1.2 q.2.1.le q.2.2
    MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h) *
        (∏ p ∈ Finset.univ.filter (fun p ↦ p ∉ Set.range piv),
          (1 - PowerSeries.X ^ cellWeight w p)) = 1 := by
  classical
  intro piv
  let sPiv : Finset (CellIdx w) := Finset.univ.filter (fun p ↦ p ∈ Set.range piv)
  let sNon : Finset (CellIdx w) := Finset.univ.filter (fun p ↦ p ∉ Set.range piv)
  let f : CellIdx w → PowerSeries ℤ := fun p ↦ 1 - PowerSeries.X ^ cellWeight w p
  have hsplit : (∏ p : CellIdx w, f p) = (∏ p ∈ sNon, f p) * (∏ p ∈ sPiv, f p) := by
    rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ p ∈ Set.range piv)]
  have hpiv_prod : (∏ p ∈ sPiv, f p) =
      ∏ q : NonzeroGenIdx w h,
        (1 - PowerSeries.X ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1)) := by
    have hsPiv_eq : sPiv = Finset.univ.image piv := by
      ext p; simp [sPiv]
    rw [hsPiv_eq, Finset.prod_image fun a _ b _ hab ↦ cellPivot_nonzeroGenIdx_injective hw hab]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp only [f, piv]
    rw [cellWeight_cellPivot]
  have hunit : IsUnit (∏ p ∈ sPiv, f p) := by
    refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
    rw [constantCoeff_prod_one_sub_X_pow sPiv (cellWeight w) fun p _ ↦ cellWeight_pos w p]
    exact isUnit_one
  have hmul := weightedHilbertSeries_hessCellIdeal_mul_denom K hw
  rw [show (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) =
      (∏ p ∈ sNon, f p) * (∏ p ∈ sPiv, f p) from hsplit,
    ← mul_assoc, ← hpiv_prod] at hmul
  exact hunit.mul_right_cancel (by simpa only [one_mul] using hmul)

end WeightedHilbert

/-! ### 2. Section 5.4: Geometric vertex decomposability -/

section GeometricVertexDecomposability

/-- If `m` is a lexicographic monomial order on `K[x_σ]` and `m.initialIdeal I` is generated by a
subset of indeterminates, then `I` is `m`-compatibly geometrically vertex decomposable. -/
theorem isCompatiblyGeometricallyVertexDecomposable_of_indet_initial {σ K : Type*} [Finite σ]
    [Field K] {m : MonomialOrder σ} (hm : m.IsLexMonomialOrder)
    {I : Ideal (MvPolynomial σ K)} {S : Set σ}
    (hinit : m.initialIdeal I = Ideal.span (MvPolynomial.X '' S : Set (MvPolynomial σ K))) :
    I.IsCompatiblyGeometricallyVertexDecomposable m :=
  Ideal.isCompatiblyGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X hm hinit

/-- Over any field `K`, if `hw : IsHessPerm h w`, then `hessCellIdeal K w h` is
`cellMonomialOrder w`-compatibly geometrically vertex decomposable. -/
theorem isCompatiblyGeometricallyVertexDecomposable_hessCellIdeal (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (hessCellIdeal K w h).IsCompatiblyGeometricallyVertexDecomposable (cellMonomialOrder w) :=
  isCompatiblyGeometricallyVertexDecomposable_of_indet_initial
    (isLexMonomialOrder_cellMonomialOrder w) (initialIdeal_hessCellIdeal K hw)

/-- Over any field `K`, if `hw : IsHessPerm h w`, then `hessCellIdeal K w h` is geometrically
vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_hessCellIdeal (K : Type*) [Field K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (hessCellIdeal K w h).IsGeometricallyVertexDecomposable :=
  (isCompatiblyGeometricallyVertexDecomposable_hessCellIdeal K hw).isGeometricallyVertexDecomposable

end GeometricVertexDecomposability

/-! ### 3. Section 5.5: Simultaneous Frobenius splitting of all Hessenberg Schubert cells -/

section FrobeniusSplitting

/-- The canonical minimal indecomposable Hessenberg function containing `w`: at each `l`, the
maximum over `j ≤ l` of `min(j + 1, n - 1)` and (when `w(j) > 0`) `w⁻¹(w(j) - 1)`. -/
def minIndecompHess {n : ℕ} (w : Equiv.Perm (Fin n)) (l : Fin n) : Fin n :=
  (Finset.univ.filter (· ≤ l)).sup'
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    fun j ↦ if 0 < (w j).val then
      max (Matrix.tridiagonalHessenberg n j)
        (w.symm ⟨(w j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (w j).isLt⟩)
    else Matrix.tridiagonalHessenberg n j

/-- Definitional unfolding of `minIndecompHess`. -/
theorem minIndecompHess_def {n : ℕ} (w : Equiv.Perm (Fin n)) (l : Fin n) :
    minIndecompHess w l = (Finset.univ.filter (· ≤ l)).sup'
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      fun j ↦ if 0 < (w j).val then
        max (Matrix.tridiagonalHessenberg n j)
          (w.symm ⟨(w j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (w j).isLt⟩)
      else Matrix.tridiagonalHessenberg n j := rfl

/-- `minIndecompHess w` is an indecomposable Hessenberg function for every `w : Equiv.Perm (Fin n)`.
-/
theorem isIndecomposableHessenberg_minIndecompHess {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsIndecomposableHessenberg (minIndecompHess w) := by
  let f : Fin n → Fin n := fun j ↦ if 0 < (w j).val then
    max (Matrix.tridiagonalHessenberg n j)
      (w.symm ⟨(w j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (w j).isLt⟩)
    else Matrix.tridiagonalHessenberg n j
  have htrid : ∀ l : Fin n, Matrix.tridiagonalHessenberg n l ≤ minIndecompHess w l := by
    intro l
    rw [minIndecompHess_def]
    have hmem : l ∈ Finset.univ.filter (· ≤ l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_rfl⟩
    have hfl : Matrix.tridiagonalHessenberg n l ≤ f l := by
      dsimp only [f]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    exact hfl.trans (Finset.le_sup' f hmem)
  have hmono : Monotone (minIndecompHess w) := fun l₁ l₂ hl ↦ by
    rw [minIndecompHess_def, minIndecompHess_def]
    refine Finset.sup'_le _ f fun j hj ↦ ?_
    have hmem : j ∈ Finset.univ.filter (· ≤ l₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hl⟩
    exact Finset.le_sup' f hmem
  have hle : ∀ l : Fin n, l ≤ minIndecompHess w l := fun l ↦
    ((Matrix.isHessenbergFunction_tridiagonalHessenberg n).le_apply l).trans (htrid l)
  have hhess : Matrix.IsHessenbergFunction (minIndecompHess w) := ⟨hmono, hle⟩
  exact ⟨hhess, (Matrix.isIrreducibleHessenberg_iff_tridiagonalHessenberg_le hhess).mpr htrid⟩

/-- Every permutation `w` satisfies `IsHessPerm (minIndecompHess w) w`. -/
theorem isHessPerm_minIndecompHess {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsHessPerm (minIndecompHess w) w := fun j h0 ↦ by
  let f : Fin n → Fin n := fun j ↦ if 0 < (w j).val then
    max (Matrix.tridiagonalHessenberg n j)
      (w.symm ⟨(w j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (w j).isLt⟩)
    else Matrix.tridiagonalHessenberg n j
  rw [minIndecompHess_def]
  have hmem : j ∈ Finset.univ.filter (· ≤ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
  have hstep : w.symm ⟨(w j).val - 1, by have := (w j).isLt; omega⟩ ≤ f j := by
    dsimp only [f]
    simp only [h0, ↓reduceIte]
    exact le_max_right _ _
  exact hstep.trans (Finset.le_sup' f hmem)

/-- `minIndecompHess w` is pointwise minimal among all indecomposable Hessenberg functions `h`
satisfying `IsHessPerm h w`. -/
theorem minIndecompHess_le {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)}
    (hh : IsIndecomposableHessenberg h) (hw : IsHessPerm h w) (l : Fin n) :
    minIndecompHess w l ≤ h l := by
  rw [minIndecompHess_def]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hjl : j ≤ l := (Finset.mem_filter.mp hj).2
  have htrid_j : Matrix.tridiagonalHessenberg n j ≤ h j :=
    (Matrix.isIrreducibleHessenberg_iff_tridiagonalHessenberg_le hh.1).mp hh.2 j
  have hstep_j : (if 0 < (w j).val then
      max (Matrix.tridiagonalHessenberg n j)
        (w.symm ⟨(w j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (w j).isLt⟩)
    else Matrix.tridiagonalHessenberg n j) ≤ h j := by
    split_ifs with h0
    · exact max_le htrid_j (hw j h0)
    · exact htrid_j
  exact hstep_j.trans (hh.mono hjl)

/-- The product `G^w` of all nonzero generators `g^w_{k, ℓ}` for the minimal indecomposable
Hessenberg function `minIndecompHess w` containing `w`. -/
noncomputable def cellSplitGenProd (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) : MvPolynomial (CellIdx w) R :=
  ∏ q : NonzeroGenIdx w (minIndecompHess w), cellPoly R w q.1.1 q.1.2

/-- Definitional formula for `cellSplitGenProd`. -/
theorem cellSplitGenProd_def (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    cellSplitGenProd R w =
      ∏ q : NonzeroGenIdx w (minIndecompHess w), cellPoly R w q.1.1 q.1.2 := rfl

/-- The `<_n^w`-initial term of `cellSplitGenProd R w` equals
`(-1)^r * ∏ q, X (cellPivot ...)`, where `r = cellIdealHeight w (minIndecompHess w)`. -/
theorem leadingTerm_cellSplitGenProd (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (cellMonomialOrder w).leadingTerm (cellSplitGenProd R w) =
      (-1) ^ cellIdealHeight w (minIndecompHess w) *
        ∏ q : NonzeroGenIdx w (minIndecompHess w),
          MvPolynomial.X (cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2) :=
  by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hreg : ∀ q ∈ (Finset.univ : Finset (NonzeroGenIdx w (minIndecompHess w))),
        IsRegular ((cellMonomialOrder w).leadingCoeff (cellPoly R w q.1.1 q.1.2)) := fun q _ ↦ by
      rw [leadingCoeff_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2]
      exact isUnit_one.neg.isRegular
    rw [cellSplitGenProd_def, MonomialOrder.leadingTerm,
      (cellMonomialOrder w).leadingCoeff_prod_of_regular hreg,
      (cellMonomialOrder w).degree_prod_of_regular hreg,
      Finset.prod_congr rfl fun q _ ↦
        leadingCoeff_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2,
      Finset.sum_congr rfl fun q _ ↦
        degree_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2,
      Finset.prod_const, Finset.card_univ, ← cellIdealHeight_def]
    have hmonX : ∀ s : Finset (NonzeroGenIdx w (minIndecompHess w)),
        MvPolynomial.monomial (∑ q ∈ s, Finsupp.single
          (cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2) 1) (1 : R) =
        ∏ q ∈ s, (MvPolynomial.X
          (cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2) :
          MvPolynomial (CellIdx w) R) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [← mul_one ((-1 : R) ^ cellIdealHeight w (minIndecompHess w)), ← MvPolynomial.C_mul_monomial,
      hmonX Finset.univ, map_pow, map_neg, map_one]

/-- The simultaneous Frobenius-splitting polynomial
`F^w := (Z / in(G^w)) * G^w = (-1)^r * (∏ z_{i,j} non-pivot) * G^w ∈ R[z_w]`, which depends only
on `w` (and not on `h`). -/
noncomputable def cellSplitPoly (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    MvPolynomial (CellIdx w) R :=
  (-1) ^ cellIdealHeight w (minIndecompHess w) *
    MvPolynomial.pivotCompletedProd Finset.univ
      (fun q : NonzeroGenIdx w (minIndecompHess w) ↦ cellPoly R w q.1.1 q.1.2)
      (fun q ↦ cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2)

/-- Definitional formula for `cellSplitPoly`. -/
theorem cellSplitPoly_def (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    cellSplitPoly R w =
      (-1) ^ cellIdealHeight w (minIndecompHess w) *
        MvPolynomial.pivotCompletedProd Finset.univ
          (fun q : NonzeroGenIdx w (minIndecompHess w) ↦ cellPoly R w q.1.1 q.1.2)
          (fun q ↦ cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2) := rfl

/-- Clearing the monomial-up-to-sign denominator in `F^w = (Z / in(G^w)) * G^w`:
`cellSplitPoly R w * in(G^w) = (∏ p : CellIdx w, X p) * G^w`. -/
theorem cellSplitPoly_mul_leadingTerm_cellSplitGenProd (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    cellSplitPoly R w * (cellMonomialOrder w).leadingTerm (cellSplitGenProd R w) =
      (∏ p : CellIdx w, MvPolynomial.X p) * cellSplitGenProd R w := by
  let piv : NonzeroGenIdx w (minIndecompHess w) → CellIdx w :=
    fun q ↦ cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2
  have hsign : ((-1 : MvPolynomial (CellIdx w) R) ^ cellIdealHeight w (minIndecompHess w)) *
      ((-1 : MvPolynomial (CellIdx w) R) ^ cellIdealHeight w (minIndecompHess w)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hprodZ : (∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ Finset.univ.image piv), MvPolynomial.X x) *
      (∏ q : NonzeroGenIdx w (minIndecompHess w),
        (MvPolynomial.X (piv q) : MvPolynomial (CellIdx w) R)) =
      ∏ p : CellIdx w, MvPolynomial.X p := by
    have himg : Finset.univ.image piv = Finset.univ.filter (fun x ↦ x ∈ Finset.univ.image piv) := by
      ext x; simp
    have hpivX : (∏ q : NonzeroGenIdx w (minIndecompHess w),
          (MvPolynomial.X (piv q) : MvPolynomial (CellIdx w) R)) =
        ∏ x ∈ Finset.univ.filter (fun x ↦ x ∈ Finset.univ.image piv), MvPolynomial.X x := by
      rw [← himg, Finset.prod_image
        (fun _ _ _ _ h ↦ cellPivot_nonzeroGenIdx_injective (isHessPerm_minIndecompHess w) h)]
    rw [hpivX, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  rw [cellSplitPoly_def, MvPolynomial.pivotCompletedProd_def, ← cellSplitGenProd_def,
    leadingTerm_cellSplitGenProd]
  calc ((-1) ^ cellIdealHeight w (minIndecompHess w) *
        (cellSplitGenProd R w *
          ∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ Finset.univ.image piv), MvPolynomial.X x)) *
      ((-1) ^ cellIdealHeight w (minIndecompHess w) *
        ∏ q : NonzeroGenIdx w (minIndecompHess w), MvPolynomial.X (piv q))
      = (((-1) ^ cellIdealHeight w (minIndecompHess w) *
          (-1) ^ cellIdealHeight w (minIndecompHess w)) *
        ((∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ Finset.univ.image piv), MvPolynomial.X x) *
          ∏ q : NonzeroGenIdx w (minIndecompHess w), MvPolynomial.X (piv q))) *
        cellSplitGenProd R w := by ring
    _ = (∏ p : CellIdx w, MvPolynomial.X p) * cellSplitGenProd R w := by
        rw [hsign, one_mul, hprodZ]

/-- `cellSplitGenProd R w` divides `cellSplitPoly R w`. -/
theorem cellSplitGenProd_dvd_cellSplitPoly (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) : cellSplitGenProd R w ∣ cellSplitPoly R w := by
  rw [cellSplitPoly_def, MvPolynomial.pivotCompletedProd_def, ← cellSplitGenProd_def]
  exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)

/-- For every indecomposable `h` with `IsHessPerm h w`, every nonzero generator of `J_{w, h}`
divides `cellSplitPoly R w`. -/
theorem cellPoly_dvd_cellSplitPoly (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hh : IsIndecomposableHessenberg h) (hw : IsHessPerm h w)
    (q : NonzeroGenIdx w h) : cellPoly R w q.1.1 q.1.2 ∣ cellSplitPoly R w := by
  let q₀ : NonzeroGenIdx w (minIndecompHess w) :=
    ⟨q.1, lt_of_le_of_lt (minIndecompHess_le hh hw q.1.2) q.2.1, q.2.2⟩
  have hq₀ : q₀.1 = q.1 := rfl
  have hdvd : cellPoly R w q₀.1.1 q₀.1.2 ∣ cellSplitGenProd R w := by
    rw [cellSplitGenProd_def]
    exact Finset.dvd_prod_of_mem
      (fun x : NonzeroGenIdx w (minIndecompHess w) ↦ cellPoly R w x.1.1 x.1.2)
      (Finset.mem_univ q₀)
  rw [hq₀] at hdvd
  exact hdvd.trans (cellSplitGenProd_dvd_cellSplitPoly R w)

/-- Over any commutative ring `R`, `cellSplitPoly R w` is monic (`leadingCoeff = 1`) with respect
to `cellMonomialOrder w`. -/
theorem leadingCoeff_cellSplitPoly (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (cellMonomialOrder w).leadingCoeff (cellSplitPoly R w) = 1 := by
  let piv : NonzeroGenIdx w (minIndecompHess w) → CellIdx w :=
    fun q ↦ cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2
  have hC : (-1 : MvPolynomial (CellIdx w) R) ^ cellIdealHeight w (minIndecompHess w) =
      MvPolynomial.C ((-1 : R) ^ cellIdealHeight w (minIndecompHess w)) := by
    rw [map_pow, map_neg, map_one]
  have hregC : IsRegular ((cellMonomialOrder w).leadingCoeff
      ((-1 : MvPolynomial (CellIdx w) R) ^ cellIdealHeight w (minIndecompHess w))) := by
    rw [hC, (cellMonomialOrder w).leadingCoeff_C]
    exact (isUnit_one.neg.pow _).isRegular
  have hregG : ∀ q ∈ (Finset.univ : Finset (NonzeroGenIdx w (minIndecompHess w))),
      IsRegular ((cellMonomialOrder w).leadingCoeff (cellPoly R w q.1.1 q.1.2)) := fun q _ ↦ by
    rw [leadingCoeff_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2]
    exact isUnit_one.neg.isRegular
  have hregProd : IsRegular ((cellMonomialOrder w).leadingCoeff
      (∏ q : NonzeroGenIdx w (minIndecompHess w), cellPoly R w q.1.1 q.1.2)) := by
    rw [(cellMonomialOrder w).leadingCoeff_prod_of_regular hregG]
    exact IsRegular.prod hregG
  have hmonicU : (cellMonomialOrder w).Monic
      (∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ Finset.univ.image piv),
        (MvPolynomial.X x : MvPolynomial (CellIdx w) R)) :=
    MonomialOrder.Monic.prod fun _ _ ↦ (cellMonomialOrder w).monic_X
  rw [cellSplitPoly_def, (cellMonomialOrder w).leadingCoeff_mul_of_isRegular_left hregC,
    hC, (cellMonomialOrder w).leadingCoeff_C, MvPolynomial.pivotCompletedProd_def,
    (cellMonomialOrder w).leadingCoeff_mul_of_isRegular_left hregProd,
    hmonicU.leadingCoeff_eq_one, mul_one,
    (cellMonomialOrder w).leadingCoeff_prod_of_regular hregG,
    Finset.prod_congr rfl fun q _ ↦
      leadingCoeff_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2,
    Finset.prod_const, Finset.card_univ, ← cellIdealHeight_def, ← mul_pow, neg_one_mul, neg_neg,
    one_pow]

/-- The `<_n^w`-leading exponent of `cellSplitPoly R w` is `allVarsExp (CellIdx w)`. -/
theorem degree_cellSplitPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    (cellMonomialOrder w).degree (cellSplitPoly R w) = MvPolynomial.allVarsExp (CellIdx w) := by
  have hdegP : (cellMonomialOrder w).degree
      (MvPolynomial.pivotCompletedProd Finset.univ
        (fun q : NonzeroGenIdx w (minIndecompHess w) ↦ cellPoly R w q.1.1 q.1.2)
        (fun q ↦ cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2)) =
      MvPolynomial.allVarsExp (CellIdx w) := by
    refine MvPolynomial.degree_pivotCompletedProd (cellMonomialOrder w)
      (fun _ _ _ _ h ↦ cellPivot_nonzeroGenIdx_injective (isHessPerm_minIndecompHess w) h)
      (fun q _ ↦ degree_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2)
      (n := 2) (by decide) fun q _ ↦ ?_
    rw [leadingCoeff_cellPoly R (isHessPerm_minIndecompHess w) q.2.1.le q.2.2]
    norm_num
  have hC : (-1 : MvPolynomial (CellIdx w) R) ^ cellIdealHeight w (minIndecompHess w) =
      MvPolynomial.C ((-1 : R) ^ cellIdealHeight w (minIndecompHess w)) := by
    rw [map_pow, map_neg, map_one]
  have hreg : IsRegular ((cellMonomialOrder w).leadingCoeff
      ((-1 : MvPolynomial (CellIdx w) R) ^ cellIdealHeight w (minIndecompHess w))) := by
    rw [hC, (cellMonomialOrder w).leadingCoeff_C]
    exact (isUnit_one.neg.pow _).isRegular
  have hP_ne : MvPolynomial.pivotCompletedProd Finset.univ
      (fun q : NonzeroGenIdx w (minIndecompHess w) ↦ cellPoly R w q.1.1 q.1.2)
      (fun q ↦ cellPivot w (isHessPerm_minIndecompHess w) q.1.1 q.1.2 q.2.1.le q.2.2) ≠ 0 := by
    intro h0
    have h1 := leadingCoeff_cellSplitPoly R w
    rw [cellSplitPoly_def, h0, mul_zero, MonomialOrder.leadingCoeff_zero] at h1
    exact zero_ne_one h1
  rw [cellSplitPoly_def, (cellMonomialOrder w).degree_mul_of_isRegular_left hreg hP_ne,
    hC, (cellMonomialOrder w).degree_C, zero_add, hdegP]

/-- The `<_n^w`-initial term of `cellSplitPoly R w` equals `Z = ∏ p : CellIdx w, X p`, the product
of all indeterminates in `R[z_w]`. -/
theorem leadingTerm_cellSplitPoly (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (cellMonomialOrder w).leadingTerm (cellSplitPoly R w) =
      ∏ p : CellIdx w, MvPolynomial.X p := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [MonomialOrder.leadingTerm, leadingCoeff_cellSplitPoly, degree_cellSplitPoly,
      MvPolynomial.monomial_allVarsExp_one]

/-- Over any `p`-perfect commutative ring `K` of prime exponential characteristic `p` (in
particular any algebraically closed field of characteristic `p > 0`), `f ↦ Tr((F^w)^{p-1} * f)`
defines a Frobenius splitting of `K[z_w]`. -/
noncomputable def cellFrobeniusSplitting (K : Type*) [CommRing K] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar K p] [PerfectRing K p] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    TauCeti.FrobeniusSplitting (MvPolynomial (CellIdx w) K) p :=
  have : CharP K p := (expChar_prime_iff K hp.out).mp ‹_›
  have : Nontrivial K := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  MvPolynomial.pivotFrobeniusSplittingOfSign (p := p) (cellMonomialOrder w) Finset.univ
    (fun _ _ _ _ h ↦ cellPivot_nonzeroGenIdx_injective (isHessPerm_minIndecompHess w) h)
    (fun q _ ↦ degree_cellPoly K (isHessPerm_minIndecompHess w) q.2.1.le q.2.2)
    (fun q _ ↦ Or.inr (leadingCoeff_cellPoly K (isHessPerm_minIndecompHess w) q.2.1.le q.2.2))

/-- Definitional formula for `cellFrobeniusSplitting`. -/
theorem cellFrobeniusSplitting_def (K : Type*) [CommRing K] (p : ℕ) [hp : Fact p.Prime]
    [ExpChar K p] [PerfectRing K p] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    cellFrobeniusSplitting K p w =
      (let _ : CharP K p := (expChar_prime_iff K hp.out).mp ‹_›
       let _ : Nontrivial K := CharP.nontrivial_of_char_ne_one hp.out.ne_one
       MvPolynomial.pivotFrobeniusSplittingOfSign (p := p) (cellMonomialOrder w) Finset.univ
         (fun _ _ _ _ h ↦ cellPivot_nonzeroGenIdx_injective (isHessPerm_minIndecompHess w) h)
         (fun q _ ↦ degree_cellPoly K (isHessPerm_minIndecompHess w) q.2.1.le q.2.2)
         (fun q _ ↦ Or.inr (leadingCoeff_cellPoly K
           (isHessPerm_minIndecompHess w) q.2.1.le q.2.2))) := rfl

/-- Evaluation of `cellFrobeniusSplitting K p w` on `f : MvPolynomial (CellIdx w) K`. -/
@[simp] theorem cellFrobeniusSplitting_apply (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime]
    [ExpChar K p] [PerfectRing K p] {n : ℕ} (w : Equiv.Perm (Fin n))
    (f : MvPolynomial (CellIdx w) K) :
    cellFrobeniusSplitting K p w f =
      MvPolynomial.frobeniusTrace (CellIdx w) K p ((cellSplitPoly K w) ^ (p - 1) * f) := by
  have hsign : ((-1 : MvPolynomial (CellIdx w) K) ^ cellIdealHeight w (minIndecompHess w)) ^
      (p - 1) = 1 := by
    have hneg1 : (-1 : MvPolynomial (CellIdx w) K) = MvPolynomial.C (-1 : K) := by simp
    rw [hneg1, ← map_pow, ← map_pow, MvPolynomial.sign_pow_pred_prime (k := K) (p := p), map_one]
  refine Eq.trans ?_ (by rw [cellSplitPoly_def, mul_pow, hsign, one_mul])
  rw [cellFrobeniusSplitting_def]
  dsimp only
  exact MvPolynomial.pivotFrobeniusSplittingOfSign_apply _ _ _ _ _ f

/-- `cellFrobeniusSplitting K p w` simultaneously compatibly splits `hessCellIdeal K w h` for
*every* indecomposable Hessenberg function `h : Fin n → Fin n` (both when `IsHessPerm h w` and when
`¬ IsHessPerm h w`, where `hessCellIdeal K w h = ⊤`). -/
theorem isCompatible_cellFrobeniusSplitting_hessCellIdeal (K : Type*) [CommRing K] (p : ℕ)
    [Fact p.Prime] [ExpChar K p] [PerfectRing K p] {n : ℕ} (w : Equiv.Perm (Fin n))
    {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    (cellFrobeniusSplitting K p w).IsCompatible (hessCellIdeal K w h) := by
  by_cases hw : IsHessPerm h w
  · rw [hessCellIdeal_eq_span_nonzeroGenIdx K hw, cellFrobeniusSplitting_def]
    dsimp only
    let incl : NonzeroGenIdx w h → NonzeroGenIdx w (minIndecompHess w) :=
      fun q ↦ ⟨q.1, lt_of_le_of_lt (minIndecompHess_le hh hw q.1.2) q.2.1, q.2.2⟩
    have himg : Set.range (fun q : NonzeroGenIdx w h ↦ cellPoly K w q.1.1 q.1.2) =
        (fun q : NonzeroGenIdx w (minIndecompHess w) ↦ cellPoly K w q.1.1 q.1.2) ''
          Set.range incl := by
      ext f; constructor
      · rintro ⟨q, rfl⟩; exact ⟨incl q, ⟨q, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
    rw [himg]
    exact MvPolynomial.isCompatible_pivotFrobeniusSplittingOfSign_span_image _ _ _ _ _
      fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
  · rw [hessCellIdeal_eq_top_of_not_isHessPerm K w hw]
    exact TauCeti.FrobeniusSplitting.isCompatible_top _

/-- Every quotient `K[z_w] ⧸ hessCellIdeal K w h` for an indecomposable `h` is Frobenius split. -/
theorem isFrobeniusSplit_quotient_hessCellIdeal (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime]
    [ExpChar K p] [PerfectRing K p] {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) :
    Ring.IsFrobeniusSplit (MvPolynomial (CellIdx w) K ⧸ hessCellIdeal K w h) p :=
  Ring.IsFrobeniusSplit.quotient (isCompatible_cellFrobeniusSplitting_hessCellIdeal K p w hh)

/-- Every quotient `K[z_w] ⧸ hessCellIdeal K w h` over a `p`-perfect prime-characteristic ring `K`
is reduced. -/
theorem isReduced_quotient_hessCellIdeal (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime]
    [ExpChar K p] [PerfectRing K p] {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) :
    IsReduced (MvPolynomial (CellIdx w) K ⧸ hessCellIdeal K w h) :=
  (isCompatible_cellFrobeniusSplitting_hessCellIdeal K p w hh).isReduced_quotient

end FrobeniusSplitting

/-! ### 4. Intro `corollary*` and non-degenerate $n = 4$ joint witnesses -/

section IntroCorollaryAndWitnesses

/-- Combined application corollary: for an indecomposable Hessenberg function `h` and `w` with
`regNilpotentHess K h ∩ bruhatCell K w` nonempty over a field `K`:
1. `hessCellIdeal K w h` is a complete intersection ideal of height `cellIdealHeight w h`;
2. its `cellWeight w`-weighted Hilbert series satisfies the numerator/denominator identity;
3. `hessCellIdeal K w h` is compatibly geometrically vertex decomposable;
4. over any `p`-perfect field `L` of prime characteristic `p` (covering every algebraically closed
   field of positive characteristic), a single Frobenius splitting of `L[z_w]` compatibly splits
   `hessCellIdeal L w h'` for all indecomposable Hessenberg functions `h'`. -/
theorem intro_main_corollary (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hh : IsIndecomposableHessenberg h)
    (hne : (regNilpotentHess K h ∩ bruhatCell K w).Nonempty) :
    (hessCellIdeal K w h).IsCompleteIntersectionOfHeight (cellIdealHeight w h) ∧
      (MvPolynomial.weightedHilbertSeries K (cellWeight w) (hessCellIdeal K w h) *
          (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p)) =
        ∏ q : NonzeroGenIdx w h,
          (1 - PowerSeries.X ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1))) ∧
      (hessCellIdeal K w h).IsCompatiblyGeometricallyVertexDecomposable (cellMonomialOrder w) ∧
      (hessCellIdeal K w h).IsGeometricallyVertexDecomposable ∧
      (∀ (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [ExpChar L p] [PerfectRing L p],
        ∃ φ : TauCeti.FrobeniusSplitting (MvPolynomial (CellIdx w) L) p,
          ∀ {h' : Fin n → Fin n}, IsIndecomposableHessenberg h' →
            φ.IsCompatible (hessCellIdeal L w h')) := by
  have hw := (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono w).mp hne
  have hci : (hessCellIdeal K w h).IsCompleteIntersectionOfHeight (cellIdealHeight w h) :=
    span_range_cellSeqPoly K hw ▸ (isTriangularSeq_cellSeqPoly K hw).isCompleteIntersectionOfHeight
  refine ⟨hci, weightedHilbertSeries_hessCellIdeal_mul_denom K hw,
    isCompatiblyGeometricallyVertexDecomposable_hessCellIdeal K hw,
    isGeometricallyVertexDecomposable_hessCellIdeal K hw, fun L _ p _ _ _ ↦
      ⟨cellFrobeniusSplitting L p w, fun hh' ↦
        isCompatible_cellFrobeniusSplitting_hessCellIdeal L p w hh'⟩⟩

/-- **Joint intended-domain witness (`n = 4, w = 3421, h = (3, 3, 4, 4)`):** non-degenerate
Hessenberg Schubert cell with `ℓ(w) = 5`, `cellIdealHeight w h = 2`, complete intersection of
height `2`, compatible GVD, explicit cancelled Hilbert series `1 / ((1-t)(1-t²)(1-t³))`, and
compatible Frobenius splitting over `ZMod 3`. -/
theorem joint_witness_n4_3421 :
    let h : Fin 4 → Fin 4 := ![2, 2, 3, 3]
    let w : Equiv.Perm (Fin 4) := egPerm
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧
      (TauCeti.permCoxeterSystem 4).length w = 5 ∧ cellIdealHeight w h = 2 ∧
      (hessCellIdeal ℚ w h).IsCompleteIntersectionOfHeight 2 ∧
      (hessCellIdeal ℚ w h).IsCompatiblyGeometricallyVertexDecomposable (cellMonomialOrder w) ∧
      (hessCellIdeal ℚ w h).IsGeometricallyVertexDecomposable ∧
      (MvPolynomial.weightedHilbertSeries ℚ (cellWeight w) (hessCellIdeal ℚ w h) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) = 1) ∧
      let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      (cellFrobeniusSplitting (ZMod 3) 3 w).IsCompatible (hessCellIdeal (ZMod 3) w h) := by
  intro h w
  have hh : IsIndecomposableHessenberg h := by decide
  have hw : IsHessPerm h w := by decide
  have hht : cellIdealHeight w h = 2 := by rw [cellIdealHeight_def, Fintype.card_subtype]; decide
  have hlen : (TauCeti.permCoxeterSystem 4).length w = 5 := by
    rw [← card_cellIdx w, Fintype.card_subtype]; decide
  have hci : (hessCellIdeal ℚ w h).IsCompleteIntersectionOfHeight 2 := by
    rw [← hht]
    exact span_range_cellSeqPoly ℚ hw ▸
      (isTriangularSeq_cellSeqPoly ℚ hw).isCompleteIntersectionOfHeight
  have hhilb : MvPolynomial.weightedHilbertSeries ℚ (cellWeight w) (hessCellIdeal ℚ w h) *
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) = 1 := by
    have hmul := weightedHilbertSeries_hessCellIdeal_mul_denom ℚ hw
    have hnum : (∏ q : NonzeroGenIdx w h,
        (1 - PowerSeries.X ^ ((vPerm w q.1.1).val - (vPerm w q.1.2).val - 1) : PowerSeries ℤ)) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) := by
      have huniv : (Finset.univ : Finset (NonzeroGenIdx w h)) =
          {⟨(3, 0), by decide⟩, ⟨(3, 1), by decide⟩} := by decide
      rw [huniv, Finset.prod_pair (by decide)]
      have he1 : (vPerm w 3).val - (vPerm w 0).val - 1 = 1 := by decide
      have he2 : (vPerm w 3).val - (vPerm w 1).val - 1 = 2 := by decide
      rw [he1, he2, pow_one]
    have hden : (∏ p : CellIdx w, (1 - PowerSeries.X ^ cellWeight w p : PowerSeries ℤ)) =
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) := by
      have huniv : (Finset.univ : Finset (CellIdx w)) =
          {⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
           ⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩} := by decide
      rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      have hw00 : cellWeight w ⟨(0, 0), by decide⟩ = 2 := by decide
      have hw01 : cellWeight w ⟨(0, 1), by decide⟩ = 3 := by decide
      have hw02 : cellWeight w ⟨(0, 2), by decide⟩ = 1 := by decide
      have hw10 : cellWeight w ⟨(1, 0), by decide⟩ = 1 := by decide
      have hw11 : cellWeight w ⟨(1, 1), by decide⟩ = 2 := by decide
      rw [hw00, hw01, hw02, hw10, hw11]
      ring
    have hunit : IsUnit (((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : PowerSeries ℤ)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    rw [hnum, hden, ← mul_assoc] at hmul
    exact hunit.mul_right_cancel (by simpa only [one_mul] using hmul)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨hh, hw, hlen, hht, hci,
    isCompatiblyGeometricallyVertexDecomposable_hessCellIdeal ℚ hw,
    isGeometricallyVertexDecomposable_hessCellIdeal ℚ hw, hhilb,
    isCompatible_cellFrobeniusSplitting_hessCellIdeal (ZMod 3) 3 w hh⟩

/-- **Joint intended-domain witness (`n = 4, w = 3214, h = (2, 3, 4, 4)`):** non-degenerate
Hessenberg Schubert cell with `ℓ(w) = 3`, `cellIdealHeight w h = 1 < 3 = lambdaSize h`,
2-dimensional affine cell, complete intersection of height `1`, compatible GVD, and compatible
Frobenius splitting over `ZMod 5`. -/
theorem joint_witness_n4_3214 :
    let h : Fin 4 → Fin 4 := ![1, 2, 3, 3]
    let w : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧
      (TauCeti.permCoxeterSystem 4).length w = 3 ∧
      cellIdealHeight w h = 1 ∧ lambdaSize h = 3 ∧
      (hessCellIdeal ℚ w h).IsCompleteIntersectionOfHeight 1 ∧
      ringKrullDim (MvPolynomial (CellIdx w) ℚ ⧸ hessCellIdeal ℚ w h) = (2 : WithBot ℕ∞) ∧
      Nonempty ((MvPolynomial (CellIdx w) ℚ ⧸ hessCellIdeal ℚ w h) ≃ₐ[ℚ]
        MvPolynomial (Fin 2) ℚ) ∧
      (hessCellIdeal ℚ w h).IsCompatiblyGeometricallyVertexDecomposable (cellMonomialOrder w) ∧
      (hessCellIdeal ℚ w h).IsGeometricallyVertexDecomposable ∧
      let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
      (cellFrobeniusSplitting (ZMod 5) 5 w).IsCompatible (hessCellIdeal (ZMod 5) w h) := by
  intro h w
  have hh : IsIndecomposableHessenberg h := by decide
  have hw : IsHessPerm h w := by decide
  have hlen : (TauCeti.permCoxeterSystem 4).length w = 3 := by
    rw [← card_cellIdx w, Fintype.card_subtype]; decide
  have hht : cellIdealHeight w h = 1 := by rw [cellIdealHeight_def, Fintype.card_subtype]; decide
  have hcard : Nat.card (CellIdx w) = 3 := by
    rw [Nat.card_eq_fintype_card, card_cellIdx w, hlen]
  have htri := isTriangularSeq_cellSeqPoly ℚ hw
  have hci : (hessCellIdeal ℚ w h).IsCompleteIntersectionOfHeight 1 := by
    rw [← hht]
    exact span_range_cellSeqPoly ℚ hw ▸ htri.isCompleteIntersectionOfHeight
  have hdim : ringKrullDim (MvPolynomial (CellIdx w) ℚ ⧸ hessCellIdeal ℚ w h) =
      (2 : WithBot ℕ∞) := by
    rw [← span_range_cellSeqPoly ℚ hw, htri.ringKrullDim_quotient, hcard, hht]
    rfl
  have heq : Nonempty ((MvPolynomial (CellIdx w) ℚ ⧸ hessCellIdeal ℚ w h) ≃ₐ[ℚ]
      MvPolynomial (Fin 2) ℚ) := by
    have heq' := htri.nonempty_quotientEquivMvPolynomialFin
    rw [span_range_cellSeqPoly ℚ hw, hcard, hht] at heq'
    exact heq'
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨hh, hw, hlen, hht, by decide, hci, hdim, heq,
    isCompatiblyGeometricallyVertexDecomposable_hessCellIdeal ℚ hw,
    isGeometricallyVertexDecomposable_hessCellIdeal ℚ hw,
    isCompatible_cellFrobeniusSplitting_hessCellIdeal (ZMod 5) 5 w hh⟩

end IntroCorollaryAndWitnesses

end Papers.arxiv_2305_19335
