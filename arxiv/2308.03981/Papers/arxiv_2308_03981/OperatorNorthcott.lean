/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Papers.arxiv_2308_03981.Defs
public import Papers.arxiv_2308_03981.MatrixHeight

import TauCeti.NumberTheory.Height.Arakelov.Comparison
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Section 6 Appendix: Northcott Numbers for Weighted Operator Heights (`arxiv-2308.03981`)

This module formalizes Section 6 (Appendix) of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`,
DOI `10.4064/aa230919-9-7`), establishing the column height bound, the projective Euclidean
Northcott lower bound for eventually non-decreasing weights, and the two-sided comparison
between the weighted Weil-height Northcott number of a subfield `L ⊆ AlgebraicClosure ℚ` and
the weighted operator-height Northcott numbers of `ℙ(M_n(L))_{≥ 2}` and `ℙ(GL_n(L))`.

## Main declarations

* `weightedEuclideanHeight_col_le_weightedOperatorHeight`: for a non-decreasing weight `w`, every
  column of `A ∈ M_n(ℚ̄)` satisfies `h_2^w(a_j) ≤ h_op^w([A])` (Lemma `\label{column vec ineq}`).
* `northcottNumber_le_northcottNumber_projSpace_euclidean`: for an eventually non-decreasing
  weight `w` and a subfield `L ⊆ ℚ̄`, `Nor(L, h^w) ≤ Nor(ℙ^n(L), h_2^w)`
  (Lemma `\label{vec North}`).
* `northcottNumber_operatorHeight_bounds`: for `n ≥ 2`, a non-decreasing weight `w`, and a
  subfield `L ⊆ ℚ̄`,
  `(1 / 2) · Nor(L, h^w) ≤ Nor(ℙ(M_n(L))_{≥ 2}, h_op^w) ≤ Nor(ℙ(GL_n(L)), h_op^w) ≤ Nor(L, h^w)`
  (Proposition `\label{opNorth}`).

## Source correspondence

* `main.tex` (`arXiv:2308.03981`), Section 6 (`\label{op}`):
  * Lemma (`\label{column vec ineq}`): `weightedEuclideanHeight_col_le_weightedOperatorHeight`.
  * Lemma (`\label{vec North}`): `northcottNumber_le_northcottNumber_projSpace_euclidean`.
  * Proposition 6.1: `northcottNumber_operatorHeight_bounds`.
-/

public section

namespace Papers.arxiv_2308_03981

open Filter Height IntermediateField Matrix Module NumberField

/-! ### Projective degree, coordinate, and Arakelov sub-tuple helpers -/

private theorem projDeg_comp_le (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    {ι κ : Type*} [Finite ι] (u : ι → AlgebraicClosure ℚ) (f : κ → ι) :
    Height.projDeg L (u ∘ f) ≤ Height.projDeg L u := by
  rw [Height.projDeg_def, Height.projDeg_def]
  have hle : Height.projRatioField L (u ∘ f) ≤ Height.projRatioField L u := by
    rw [Height.projRatioField_def, Height.projRatioField_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hi, rfl⟩
    exact IntermediateField.subset_adjoin L _ ⟨f i, f j, hi, rfl⟩
  have : FiniteDimensional L (Height.projRatioField L u).toSubmodule :=
    inferInstanceAs (FiniteDimensional L (Height.projRatioField L u))
  exact Submodule.finrank_mono
    (show (Height.projRatioField L (u ∘ f)).toSubmodule ≤
      (Height.projRatioField L u).toSubmodule from hle)

private theorem projLogHeight_pair_one (a : AlgebraicClosure ℚ) :
    projLogHeight ![a, 1] = NumberField.absLogHeight₁ a := by
  rw [← TauCeti.absoluteLogHeightAff_fin_one, TauCeti.absoluteLogHeightAff_def, ← projLogHeight_def]
  refine projLogHeight_eq_of_range_eq (Set.ext fun x ↦ ?_)
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

private theorem weightedProjHeight_pair_one (w : ℕ → ℝ) (a : AlgebraicClosure ℚ) :
    weightedProjHeight w ![a, 1] = weightedHeight w a := by
  rw [weightedProjHeight_def, weightedHeight_def, deg_eq_projDeg_pair_one, projLogHeight_pair_one]

private theorem absLogHeight₁_le_euclideanLogHeight_of_eq_one {ι : Type*} [Finite ι]
    {v : ι → AlgebraicClosure ℚ} {i₀ : ι} (hi₀ : v i₀ = 1) (j : ι) :
    NumberField.absLogHeight₁ (v j) ≤ euclideanLogHeight v := by
  refine le_trans ?_ (projLogHeight_le_euclideanLogHeight v)
  rw [← projLogHeight_pair_one, projLogHeight_def, projLogHeight_def]
  have hcomp : v ∘ ![j, i₀] = ![v j, 1] := by
    ext k
    fin_cases k <;> simp [hi₀]
  rw [← hcomp]
  exact Real.log_le_log (TauCeti.absoluteProjectiveTupleHeight_pos _)
    (TauCeti.absoluteProjectiveTupleHeight_comp_le
      (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) ![j, i₀])

private theorem euclideanLogHeight_single_one {n : ℕ} (j : Fin n) :
    euclideanLogHeight (Pi.single j (1 : AlgebraicClosure ℚ)) = 0 := by
  classical
  let y : Fin n → 𝓞 ℚ := Pi.single j 1
  have hmap : algebraMap ℚ (AlgebraicClosure ℚ) ∘ (fun i ↦ (y i : ℚ)) =
      Pi.single j (1 : AlgebraicClosure ℚ) := by
    ext i
    by_cases hij : i = j
    · subst hij; simp [y]
    · simp [y, Pi.single_eq_of_ne hij]
  have hy_ne : (fun i ↦ (y i : ℚ)) ≠ 0 := by
    intro h0
    have := congrFun h0 j
    simp [y] at this
  have hle : TauCeti.height2 (fun i ↦ (y i : ℚ)) ≤ 1 := by
    refine TauCeti.height2_le_of_forall_le fun w ↦ ?_
    have hsum : ∑ i : Fin n, ‖w.embedding (y i)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [y]
      · intro i _ hij
        simp [y, Pi.single_eq_of_ne hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum, Real.sqrt_one]
  have heq : TauCeti.height2 (fun i ↦ (y i : ℚ)) = 1 :=
    le_antisymm hle (TauCeti.one_le_height2_of_ne_zero hy_ne)
  rw [euclideanLogHeight_def, ← hmap, RingHom.absoluteHeight2_comp, TauCeti.absoluteHeight2_eq,
    heq, Real.log_one]

private theorem arakelovMulHeight_two_single {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) {a b : K}
    (hu : (a • Pi.single i (1 : K) + b • Pi.single j (1 : K)) ≠ 0) (hv : ![a, b] ≠ 0) :
    TauCeti.arakelovMulHeight (a • Pi.single i (1 : K) + b • Pi.single j (1 : K)) =
      TauCeti.arakelovMulHeight ![a, b] := by
  classical
  have : Nonempty (Fin n) := ⟨i⟩
  let u : Fin n → K := a • Pi.single i 1 + b • Pi.single j 1
  have hui : u i = a := by simp [u, Pi.single_eq_of_ne hij]
  have huj : u j = b := by simp [u, Pi.single_eq_of_ne hij.symm]
  have hu0 : ∀ r : Fin n, r ≠ i → r ≠ j → u r = 0 := fun r hri hrj ↦ by
    simp [u, Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]
  change TauCeti.arakelovMulHeight u = TauCeti.arakelovMulHeight ![a, b]
  rw [TauCeti.arakelovMulHeight_eq hu, TauCeti.arakelovMulHeight_eq hv]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ congrArg (fun z : ℝ ↦ z ^ ((w.mult : ℝ) / 2)) ?_
    have hsub : ∑ r : Fin n, ‖w.embedding (u r)‖ ^ 2 =
        ∑ r ∈ ({i, j} : Finset (Fin n)), ‖w.embedding (u r)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [hu0 r hr.1 hr.2]
    have hfin : ∑ r : Fin 2, ‖w.embedding (![a, b] r)‖ ^ 2 =
        ‖w.embedding a‖ ^ 2 + ‖w.embedding b‖ ^ 2 := by
      rw [Fin.sum_univ_two]; simp
    have hpair : ∑ r ∈ ({i, j} : Finset (Fin n)), ‖w.embedding (u r)‖ ^ 2 =
        ‖w.embedding a‖ ^ 2 + ‖w.embedding b‖ ^ 2 := by
      rw [Finset.sum_pair hij, hui, huj]
    calc _ = ∑ r : Fin n, ‖w.embedding (u r)‖ ^ 2 :=
          Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
      _ = ∑ r ∈ ({i, j} : Finset (Fin n)), ‖w.embedding (u r)‖ ^ 2 := hsub
      _ = ‖w.embedding a‖ ^ 2 + ‖w.embedding b‖ ^ 2 := hpair
      _ = ∑ r : Fin 2, ‖w.embedding (![a, b] r)‖ ^ 2 := hfin.symm
      _ = _ := Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
  · refine finprod_congr fun v ↦ le_antisymm ?_ ?_
    · refine ciSup_le fun r ↦ ?_
      change v (u r) ≤ _
      by_cases hri : r = i
      · subst hri; rw [hui]; exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
      · by_cases hrj : r = j
        · subst hrj; rw [huj]; exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp)
        · rw [hu0 r hri hrj, map_zero]
          exact Real.iSup_nonneg_of_nonnegHomClass v _
    · refine ciSup_le fun r ↦ ?_
      fin_cases r
      · exact Finite.le_ciSup_of_le (f := fun r ↦ v (u r)) i (by simp [hui])
      · exact Finite.le_ciSup_of_le (f := fun r ↦ v (u r)) j (by simp [huj])

private theorem euclideanLogHeight_two_single {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b : AlgebraicClosure ℚ) :
    euclideanLogHeight (a • Pi.single i 1 + b • Pi.single j 1) = euclideanLogHeight ![a, b] := by
  classical
  by_cases hab : ![a, b] = 0
  · have ha : a = 0 := by simpa using congrFun hab 0
    have hb : b = 0 := by simpa using congrFun hab 1
    rw [hab, euclideanLogHeight_zero]
    simp [ha, hb]
  have hu_ne : (a • Pi.single i (1 : AlgebraicClosure ℚ) + b • Pi.single j 1) ≠ 0 := by
    intro h0
    apply hab
    ext r
    fin_cases r
    · simpa [Pi.single_eq_of_ne hij] using congrFun h0 i
    · simpa [Pi.single_eq_of_ne hij.symm] using congrFun h0 j
  obtain ⟨E, _, vE, hvE⟩ := TauCeti.exists_numberField_comp (x := ![a, b]) fun _ ↦
    Algebra.IsAlgebraic.isAlgebraic _
  let uE : Fin n → E := vE 0 • Pi.single i 1 + vE 1 • Pi.single j 1
  have hvE0 : algebraMap E (AlgebraicClosure ℚ) (vE 0) = a := by
    simpa using congrFun hvE 0
  have hvE1 : algebraMap E (AlgebraicClosure ℚ) (vE 1) = b := by
    simpa using congrFun hvE 1
  have huE_map : algebraMap E (AlgebraicClosure ℚ) ∘ uE =
      a • Pi.single i 1 + b • Pi.single j 1 := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [uE, Pi.single_eq_of_ne hij, hvE0]
    · by_cases hrj : r = j
      · subst hrj; simp [uE, Pi.single_eq_of_ne hij.symm, hvE1]
      · simp [uE, Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]
  have hvE_eq : ![vE 0, vE 1] = vE := by ext r; fin_cases r <;> rfl
  have hvE_ne : ![vE 0, vE 1] ≠ 0 := fun h ↦ hab (by rw [← hvE, ← hvE_eq, h]; ext r; simp)
  have huE_ne : uE ≠ 0 := fun h ↦ hu_ne (by rw [← huE_map, h]; ext r; simp)
  have hmul := arakelovMulHeight_two_single hij huE_ne hvE_ne
  have hh2 : TauCeti.height2 uE = TauCeti.height2 vE := by
    have hpow := congrArg (fun z : ℝ ↦ z ^ ((1 : ℝ) / finrank ℚ E)) hmul
    rw [TauCeti.arakelovMulHeight_eq_height2 uE, TauCeti.arakelovMulHeight_eq_height2 ![vE 0, vE 1],
      ite_eq_right huE_ne, ite_eq_right hvE_ne, hvE_eq] at hpow
    exact hpow
  rw [euclideanLogHeight_def, euclideanLogHeight_def, ← huE_map, ← hvE,
    RingHom.absoluteHeight2_comp, RingHom.absoluteHeight2_comp, TauCeti.absoluteHeight2_eq,
    TauCeti.absoluteHeight2_eq, hh2]

private theorem arakelovMulHeight_pair_le {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {v : Fin n → K} {q₁ q₂ : Fin n} (hq : q₁ ≠ q₂) (hp : ![v q₁, v q₂] ≠ 0) (hv : v ≠ 0) :
    TauCeti.arakelovMulHeight ![v q₁, v q₂] ≤ TauCeti.arakelovMulHeight v := by
  classical
  have : Nonempty (Fin n) := ⟨q₁⟩
  rw [TauCeti.arakelovMulHeight_eq hp, TauCeti.arakelovMulHeight_eq hv]
  apply mul_le_mul
  · refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ ?_
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ (by positivity)
    calc _ = ∑ r : Fin 2, ‖w.embedding (![v q₁, v q₂] r)‖ ^ 2 :=
          Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
      _ = ∑ r ∈ ({q₁, q₂} : Finset (Fin n)), ‖w.embedding (v r)‖ ^ 2 := by
          rw [Fin.sum_univ_two]; simp [Finset.sum_pair hq]
      _ ≤ ∑ r : Fin n, ‖w.embedding (v r)‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = _ := Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
  · refine finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport_iSup hp)
      (fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _)
      (NumberField.FinitePlace.hasFiniteMulSupport_iSup hv) fun vp ↦ ?_
    refine ciSup_le fun r ↦ ?_
    fin_cases r
    · exact Finite.le_ciSup_of_le q₁ (by simp)
    · exact Finite.le_ciSup_of_le q₂ (by simp)
  · exact finprod_nonneg fun _ ↦ Real.iSup_nonneg_of_nonnegHomClass _ _
  · exact Finset.prod_nonneg fun _ _ ↦ by positivity

private theorem euclideanLogHeight_pair_le {n : ℕ} (v : Fin n → AlgebraicClosure ℚ)
    {q₁ q₂ : Fin n} (hq : q₁ ≠ q₂) :
    euclideanLogHeight ![v q₁, v q₂] ≤ euclideanLogHeight v := by
  by_cases hp : ![v q₁, v q₂] = 0
  · rw [hp, euclideanLogHeight_zero]
    exact euclideanLogHeight_nonneg v
  have hv : v ≠ 0 := by
    intro h0; apply hp; ext r; fin_cases r <;> simp [h0]
  obtain ⟨E, _, vE, hvE⟩ := TauCeti.exists_numberField_comp (x := v) fun _ ↦
    Algebra.IsAlgebraic.isAlgebraic _
  have hpE_map : algebraMap E (AlgebraicClosure ℚ) ∘ ![vE q₁, vE q₂] = ![v q₁, v q₂] := by
    ext r; fin_cases r <;> simp [← congrFun hvE]
  have hpE_ne : ![vE q₁, vE q₂] ≠ 0 := fun h ↦ hp (by rw [← hpE_map, h]; ext r; simp)
  have hvE_ne : vE ≠ 0 := fun h ↦ hv (by rw [← hvE, h]; ext r; simp)
  have hrpow := Real.rpow_le_rpow (TauCeti.arakelovMulHeight_nonneg _)
    (arakelovMulHeight_pair_le hq hpE_ne hvE_ne)
    (show (0 : ℝ) ≤ (1 : ℝ) / finrank ℚ E by positivity)
  rw [TauCeti.arakelovMulHeight_eq_height2 ![vE q₁, vE q₂], TauCeti.arakelovMulHeight_eq_height2 vE,
    ite_eq_right hpE_ne, ite_eq_right hvE_ne] at hrpow
  rw [euclideanLogHeight_def, euclideanLogHeight_def, ← hpE_map, ← hvE,
    RingHom.absoluteHeight2_comp, RingHom.absoluteHeight2_comp, TauCeti.absoluteHeight2_eq,
    TauCeti.absoluteHeight2_eq]
  exact Real.log_le_log (TauCeti.height2_pos hpE_ne) hrpow

private theorem northcottNumber_le_of_injOn {α β : Type*} {S : Set α} {T : Set β}
    {𝔥₁ : α → ℝ} {𝔥₂ : β → ℝ} {f : α → β} (hmaps : Set.MapsTo f S T) (hinj : Set.InjOn f S)
    (hle : ∀ x ∈ S, 𝔥₂ (f x) ≤ 𝔥₁ x) :
    Height.northcottNumber T 𝔥₂ ≤ Height.northcottNumber S 𝔥₁ := by
  rw [Height.northcottNumber_def, Height.northcottNumber_def]
  refine sInf_le_sInf fun c ⟨hc₀, hc_top, hinf⟩ ↦ ⟨hc₀, hc_top, ?_⟩
  have himg_inf : (f '' Height.heightBall S 𝔥₁ c.toReal).Infinite :=
    hinf.image (hinj.mono (Height.heightBall_subset S 𝔥₁ c.toReal))
  refine himg_inf.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxS, hxC⟩ := Height.mem_heightBall.mp hx
  exact Height.mem_heightBall.mpr ⟨hmaps hxS, (hle x hxS).trans_lt hxC⟩

/-! ### Column height inequality: Lemma `\label{column vec ineq}` -/

/-- For a non-decreasing weight `w`, the `w`-weighted Euclidean height of each column vector of a
matrix `A ∈ M_n(ℚ̄)` is bounded above by the `w`-weighted operator height of `[A]`. -/
theorem weightedEuclideanHeight_col_le_weightedOperatorHeight {n : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) (j : Fin n) :
    weightedEuclideanHeight w (fun i ↦ A i j) ≤ weightedOperatorHeight w (mkProj A) := by
  rw [isNonDecreasingOnPos_def] at hmono
  rw [weightedEuclideanHeight_def, weightedOperatorHeight_mkProj]
  have hdeg : Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (fun i ↦ A i j) ≤
      matDeg A := by
    rw [matDeg_def]
    exact projDeg_comp_le ⊥ (fun p : Fin n × Fin n ↦ A p.1 p.2) (fun i ↦ (i, j))
  have hw_le : w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (fun i ↦ A i j)) ≤
      w (matDeg A) :=
    hmono _ _ (Height.projDeg_pos _ _) hdeg
  have hh2 : euclideanLogHeight (fun i ↦ A i j) ≤ operatorHeight A := by
    have hsub := euclideanLogHeight_mulVec_sub_le_operatorHeight A (Pi.single j 1)
    rw [euclideanLogHeight_single_one j, sub_zero, Matrix.mulVec_single_one] at hsub
    exact hsub
  exact mul_le_mul hw_le hh2 (euclideanLogHeight_nonneg _) (hw.pos (matDeg_pos A)).le

/-! ### Projective Euclidean Northcott lower bound: Lemma `\label{vec North}` -/

/-- For an eventually non-decreasing weight `w` and a subfield `L ⊆ ℚ̄`, the Northcott number of
`L` with respect to `h^w` is at most the Northcott number of `ℙ^n(L)` with respect to `h_2^w`. -/
theorem northcottNumber_le_northcottNumber_projSpace_euclidean {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsEventuallyNonDecreasing w)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) ≤
      Height.northcottNumber (projSpaceOfField L n) (projWeightedEuclideanHeight w) := by
  rw [Height.northcottNumber_eq_iInf (projSpaceOfField L n)]
  refine le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hinf ↦ le_of_not_gt fun hCN ↦ hinf ?_
  have hL_fin : (Height.heightBall (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) C).Finite :=
    Height.finite_heightBall_of_ofReal_lt_northcottNumber hC hCN
  rw [isEventuallyNonDecreasing_def] at hmono
  obtain ⟨d₀, hd₀_one, hd₀_mono⟩ := hmono
  set B := Height.heightBall (projSpaceOfField L n) (projWeightedEuclideanHeight w) C
  let B_small := {p ∈ B | p.relDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) < d₀}
  let B_large := {p ∈ B | d₀ ≤ p.relDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))}
  have hsplit : B ⊆ B_small ∪ B_large := fun p hp ↦ by
    rcases lt_or_ge (p.relDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) d₀ with hlt | hge
    · exact .inl ⟨hp, hlt⟩
    · exact .inr ⟨hp, hge⟩
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsplit
  · have hIcc_ne : (Finset.Icc 1 d₀).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd₀_one⟩⟩
    obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Icc 1 d₀) w hIcc_ne
    have hm_pos : 0 < w m := hw.pos (Finset.mem_Icc.mp hm_mem).1
    have hproj_north := hasNorthcottSetProperty_proj_qbar (n := n)
      (Height.hasNorthcottSetProperty_bot (Ω := AlgebraicClosure ℚ)) d₀
    refine (hproj_north.finite_le (C / w m)).subset ?_
    rintro p ⟨hpB, hp_lt⟩
    obtain ⟨_, hp_ht⟩ := Height.mem_heightBall.mp hpB
    refine ⟨hp_lt.le, ?_⟩
    have hdeg_mem : p.relDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∈ Finset.Icc 1 d₀ :=
      Finset.mem_Icc.mpr ⟨Projectivization.relDeg_pos _ p, hp_lt.le⟩
    have hwm_le : w m ≤ w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) p.rep) :=
      by simpa [Projectivization.relDeg_def] using hm_min _ hdeg_mem
    have hmul : w m * projLogHeight p.rep < C := by
      calc w m * projLogHeight p.rep
          ≤ w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) p.rep) *
              euclideanLogHeight p.rep :=
            mul_le_mul hwm_le (projLogHeight_le_euclideanLogHeight p.rep)
              (projLogHeight_nonneg p.rep)
              (hw.pos (Height.projDeg_pos _ p.rep)).le
        _ = projWeightedEuclideanHeight w p := by
            rw [projWeightedEuclideanHeight_def, weightedEuclideanHeight_def]
        _ < C := hp_ht
    rw [← projLogHeight_def]
    exact (le_div_iff₀' hm_pos).mpr hmul.le
  · have hwd₀_pos : 0 < w d₀ := hw.pos hd₀_one
    have hbd_north := hasNorthcottSetProperty_boundedDegreeSet_qbar
      (Height.hasNorthcottSetProperty_bot (Ω := AlgebraicClosure ℚ)) d₀
    let F₁ : Set (AlgebraicClosure ℚ) :=
      {a ∈ Height.boundedDegreeSet (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) d₀ |
        NumberField.absLogHeight₁ a ≤ C / w d₀}
    let F₂ : Set (AlgebraicClosure ℚ) :=
      Height.heightBall (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) C
    have hF_fin : (F₁ ∪ F₂).Finite := (hbd_north.finite_le (C / w d₀)).union hL_fin
    have hpi : {v : Fin (n + 1) → AlgebraicClosure ℚ | ∀ j, v j ∈ F₁ ∪ F₂}.Finite :=
      Set.Finite.pi' fun _ ↦ hF_fin
    have hsub : (Subtype.val ⁻¹' {v : Fin (n + 1) → AlgebraicClosure ℚ | ∀ j, v j ∈ F₁ ∪ F₂} :
        Set {v : Fin (n + 1) → AlgebraicClosure ℚ // v ≠ 0}).Finite :=
      hpi.preimage Subtype.val_injective.injOn
    refine (hsub.image (Projectivization.mk' (AlgebraicClosure ℚ))).subset ?_
    rintro p ⟨hpB, hp_ge⟩
    obtain ⟨hpL, hp_ht⟩ := Height.mem_heightBall.mp hpB
    rw [projSpaceOfField_def] at hpL
    obtain ⟨u, hu, huL, rfl⟩ := hpL
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    have hi₀' : u i₀ ≠ 0 := by simpa using hi₀
    let v : Fin (n + 1) → AlgebraicClosure ℚ := (u i₀)⁻¹ • u
    have hv : v ≠ 0 := smul_ne_zero (inv_ne_zero hi₀') hu
    have hvi₀ : v i₀ = 1 := by simp [v, inv_mul_cancel₀ hi₀']
    have hvL : ∀ j, v j ∈ L := fun j ↦ L.mul_mem (L.inv_mem (huL i₀)) (huL j)
    have hmk : Projectivization.mk (AlgebraicClosure ℚ) v hv =
        Projectivization.mk (AlgebraicClosure ℚ) u hu := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 (u i₀)⁻¹ (inv_ne_zero hi₀'), rfl⟩
    have hv_deg : d₀ ≤ Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v := by
      rwa [← hmk, Projectivization.relDeg_mk] at hp_ge
    have hv_ht : weightedEuclideanHeight w v < C := by
      rwa [← hmk, projWeightedEuclideanHeight_mk] at hp_ht
    refine ⟨⟨v, hv⟩, fun j ↦ ?_, hmk⟩
    have hdeg_le : deg (v j) ≤ Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v := by
      rw [deg_eq_projDeg_pair_one]
      have hcomp : v ∘ ![j, i₀] = ![v j, 1] := by ext k; fin_cases k <;> simp [hvi₀]
      rw [← hcomp]
      exact projDeg_comp_le ⊥ v ![j, i₀]
    have hht_le : NumberField.absLogHeight₁ (v j) ≤ euclideanLogHeight v :=
      absLogHeight₁_le_euclideanLogHeight_of_eq_one hvi₀ j
    rcases le_or_gt (deg (v j)) d₀ with hle | hgt
    · refine .inl ⟨?_, ?_⟩
      · rw [Height.mem_boundedDegreeSet]
        rwa [deg_eq_projDeg_pair_one, Height.projDeg_pair_one] at hle
      · have hmul : w d₀ * NumberField.absLogHeight₁ (v j) < C := by
          calc w d₀ * NumberField.absLogHeight₁ (v j)
              ≤ w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v) *
                  euclideanLogHeight v :=
                mul_le_mul (hd₀_mono _ _ le_rfl hv_deg) hht_le
                  (NumberField.zero_le_absLogHeight₁ _)
                  (hw.pos (Height.projDeg_pos _ v)).le
            _ = weightedEuclideanHeight w v := (weightedEuclideanHeight_def w v).symm
            _ < C := hv_ht
        exact (le_div_iff₀' hwd₀_pos).mpr hmul.le
    · refine .inr (Height.mem_heightBall.mpr ⟨hvL j, ?_⟩)
      calc weightedHeight w (v j)
          = w (deg (v j)) * NumberField.absLogHeight₁ (v j) := weightedHeight_def w (v j)
        _ ≤ w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v) *
              euclideanLogHeight v :=
            mul_le_mul (hd₀_mono _ _ hgt.le hdeg_le) hht_le
              (NumberField.zero_le_absLogHeight₁ _)
              (hw.pos (Height.projDeg_pos _ v)).le
        _ = weightedEuclideanHeight w v := (weightedEuclideanHeight_def w v).symm
        _ < C := hv_ht

/-! ### Weighted operator height Northcott bounds: Proposition `\label{opNorth}` -/

private theorem exists_two_indep_cols_of_rank_ge_two {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (hrank : 2 ≤ A.rank) :
    ∃ (k l : Fin n) (hk : A.col k ≠ 0) (hl : A.col l ≠ 0),
      Projectivization.mk (AlgebraicClosure ℚ) (A.col k) hk ≠
        Projectivization.mk (AlgebraicClosure ℚ) (A.col l) hl := by
  by_contra h
  push Not at h
  by_cases hall : ∀ j : Fin n, A.col j = 0
  · have hA0 : A = 0 := Matrix.ext fun i j ↦ congrFun (hall j) i
    rw [hA0, Matrix.rank_zero] at hrank
    omega
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hspan_le : Submodule.span (AlgebraicClosure ℚ) (Set.range A.col) ≤
        Submodule.span (AlgebraicClosure ℚ) ({A.col k₀} : Set (Fin n → AlgebraicClosure ℚ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : A.col j = 0
      · rw [hj]; exact Submodule.zero_mem _
      · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (AlgebraicClosure ℚ) _ _ _ _).mp
          (h j k₀ hj hk₀)
        rw [← hc, Units.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hle1 : A.rank ≤ 1 := by
      calc A.rank
          = Module.finrank (AlgebraicClosure ℚ)
              (Submodule.span (AlgebraicClosure ℚ) (Set.range A.col)) :=
            Matrix.rank_eq_finrank_span_cols A
        _ ≤ Module.finrank (AlgebraicClosure ℚ)
              (Submodule.span (AlgebraicClosure ℚ)
                ({A.col k₀} : Set (Fin n → AlgebraicClosure ℚ))) :=
            Submodule.finrank_mono hspan_le
        _ = 1 := finrank_span_singleton hk₀
    omega

private theorem linIndep_of_mk_ne {n : ℕ} {u v : Fin n → AlgebraicClosure ℚ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Projectivization.mk (AlgebraicClosure ℚ) u hu ≠
      Projectivization.mk (AlgebraicClosure ℚ) v hv)
    {c₁ c₂ : AlgebraicClosure ℚ} (h : c₁ • u + c₂ • v = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc₁ : c₁ = 0 := by
    by_contra h1
    have hc₂ : c₂ ≠ 0 := by
      intro h2
      rw [h2, zero_smul, add_zero] at h
      exact hu ((smul_eq_zero.mp h).resolve_left h1)
    have hsmul : (-(c₁⁻¹ * c₂)) • v = u := by
      have h' : c₁ • u = -(c₂ • v) := eq_neg_of_add_eq_zero_left h
      calc (-(c₁⁻¹ * c₂)) • v
          = c₁⁻¹ • (-(c₂ • v)) := by rw [smul_neg, smul_smul, neg_smul]
        _ = c₁⁻¹ • (c₁ • u) := by rw [← h']
        _ = u := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
    apply hne
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (-(c₁⁻¹ * c₂)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero h1) hc₂)), hsmul⟩
  refine ⟨hc₁, ?_⟩
  rw [hc₁, zero_smul, zero_add] at h
  exact (smul_eq_zero.mp h).resolve_right hv

private theorem projDeg_linear_comb_col_le_matDeg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) {p q₁ q₂ k l : Fin n}
    (hq₁ : A q₁ p ≠ 0) :
    Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (A q₁ p • A.col k + A q₂ p • A.col l) ≤ matDeg A := by
  rw [Height.projDeg_def, matDeg_def, Height.projDeg_def]
  set F := Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
    (fun idx : Fin n × Fin n ↦ A idx.1 idx.2)
  have hmem : ∀ r c : Fin n, A r c / A q₁ p ∈ F := fun r c ↦ by
    dsimp only [F]
    rw [Height.projRatioField_def]
    exact IntermediateField.subset_adjoin _ _ ⟨(q₁, p), (r, c), hq₁, rfl⟩
  have hle : Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (A q₁ p • A.col k + A q₂ p • A.col l) ≤ F := by
    rw [Height.projRatioField_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hi, rfl⟩
    have hval : (A q₁ p • A.col k + A q₂ p • A.col l) j /
        (A q₁ p • A.col k + A q₂ p • A.col l) i =
        (A j k / A q₁ p + (A q₂ p / A q₁ p) * (A j l / A q₁ p)) /
          (A i k / A q₁ p + (A q₂ p / A q₁ p) * (A i l / A q₁ p)) := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
      field_simp [hq₁]
    rw [hval]
    exact F.div_mem (F.add_mem (hmem j k) (F.mul_mem (hmem q₂ p) (hmem j l)))
      (F.add_mem (hmem i k) (F.mul_mem (hmem q₂ p) (hmem i l)))
  have : FiniteDimensional (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) F.toSubmodule :=
    inferInstanceAs (FiniteDimensional (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) F)
  exact Submodule.finrank_mono (show (Height.projRatioField _ _).toSubmodule ≤ F.toSubmodule
    from hle)

private theorem weightedEuclideanHeight_linComb_lt_two_mul {n : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    {A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} {C : ℝ}
    (hAht : weightedOperatorHeight w (mkProj A) < C)
    {p q₁ q₂ k l : Fin n} (hq₁₂ : q₁ ≠ q₂) (hkl : k ≠ l) (hAq₁ : A q₁ p ≠ 0) :
    weightedEuclideanHeight w (A q₁ p • A.col k + A q₂ p • A.col l) < 2 * C := by
  have hmono' : ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → w d₁ ≤ w d₂ := (isNonDecreasingOnPos_def w).mp hmono
  let a_p' : Fin n → AlgebraicClosure ℚ := A q₁ p • Pi.single k 1 + A q₂ p • Pi.single l 1
  have hmulVec : A.mulVec a_p' = A q₁ p • A.col k + A q₂ p • A.col l := by
    simp [a_p', Matrix.mulVec_add, Matrix.mulVec_smul]
  have hap'_le : euclideanLogHeight a_p' ≤ euclideanLogHeight (A.col p) := by
    rw [euclideanLogHeight_two_single hkl]
    exact euclideanLogHeight_pair_le (A.col p) hq₁₂
  have hcolp_le : euclideanLogHeight (A.col p) ≤ operatorHeight A := by
    have hsub := euclideanLogHeight_mulVec_sub_le_operatorHeight A (Pi.single p 1)
    rwa [euclideanLogHeight_single_one p, sub_zero, Matrix.mulVec_single_one] at hsub
  have hh2_le : euclideanLogHeight (A q₁ p • A.col k + A q₂ p • A.col l) ≤
      operatorHeight A + operatorHeight A := by
    rw [← hmulVec]
    linarith [euclideanLogHeight_mulVec_sub_le_operatorHeight A a_p', hap'_le, hcolp_le]
  rw [weightedEuclideanHeight_def]
  have hdeg_le := projDeg_linear_comb_col_le_matDeg A (k := k) (l := l) (q₂ := q₂) hAq₁
  have hw_le : w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (A q₁ p • A.col k + A q₂ p • A.col l)) ≤ w (matDeg A) :=
    hmono' _ _ (Height.projDeg_pos _ _) hdeg_le
  calc w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        (A q₁ p • A.col k + A q₂ p • A.col l)) *
        euclideanLogHeight (A q₁ p • A.col k + A q₂ p • A.col l)
      ≤ w (matDeg A) * (operatorHeight A + operatorHeight A) :=
        mul_le_mul hw_le hh2_le (euclideanLogHeight_nonneg _) (hw.pos (matDeg_pos A)).le
    _ = 2 * weightedOperatorHeight w (mkProj A) := by
        rw [weightedOperatorHeight_mkProj]; ring
    _ < 2 * C := by linarith

private theorem finite_scale_params_of_mk_ne {n : ℕ} {u₁ u₂ : Fin n → AlgebraicClosure ℚ}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hmk_ne : Projectivization.mk (AlgebraicClosure ℚ) u₁ hu₁ ≠
      Projectivization.mk (AlgebraicClosure ℚ) u₂ hu₂)
    {B : Set (Projectivization (AlgebraicClosure ℚ) (Fin n → AlgebraicClosure ℚ))}
    (hB : B.Finite)
    (hcomb : ∀ t : AlgebraicClosure ℚ, u₁ + t • u₂ ≠ 0) :
    {t : AlgebraicClosure ℚ |
      Projectivization.mk (AlgebraicClosure ℚ) (u₁ + t • u₂) (hcomb t) ∈ B}.Finite := by
  let φ : AlgebraicClosure ℚ →
      Projectivization (AlgebraicClosure ℚ) (Fin n → AlgebraicClosure ℚ) :=
    fun t ↦ Projectivization.mk (AlgebraicClosure ℚ) (u₁ + t • u₂) (hcomb t)
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (AlgebraicClosure ℚ) _ _ _ _).mp heq
    have hlin : ((c : AlgebraicClosure ℚ) - 1) • u₁ +
        ((c : AlgebraicClosure ℚ) * t₂ - t₁) • u₂ = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Units.smul_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      linear_combination hi
    obtain ⟨hc1, ht⟩ := linIndep_of_mk_ne hu₁ hu₂ hmk_ne hlin
    have hceq : (c : AlgebraicClosure ℚ) = 1 := sub_eq_zero.mp hc1
    rw [hceq, one_mul, sub_eq_zero] at ht
    exact ht.symm
  exact hB.preimage hφ_inj.injOn

private theorem finite_projMatRankGeTwo_case1 {m : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) {C : ℝ} (hC : 0 < C)
    (h2CN : ENNReal.ofReal (2 * C) <
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w)) :
    ({q ∈ Height.heightBall (projMatRankGeTwo L (m + 1)) (weightedOperatorHeight w) C |
      ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ 2 ≤ A.rank ∧ mkProj A = q ∧
        ∃ p q₁ q₂ : Fin (m + 1), q₁ ≠ q₂ ∧ A q₁ p ≠ 0 ∧ A q₂ p ≠ 0}).Finite := by
  classical
  have hev : IsEventuallyNonDecreasing w :=
    (isEventuallyNonDecreasing_def w).mpr ⟨1, le_rfl, (isNonDecreasingOnPos_def w).mp hmono⟩
  have hvec_north := northcottNumber_le_northcottNumber_projSpace_euclidean hw hev L m
  set B_vec := Height.heightBall (projSpaceOfField L m) (projWeightedEuclideanHeight w) C
  set B_vec2 := Height.heightBall (projSpaceOfField L m) (projWeightedEuclideanHeight w) (2 * C)
  have hB_vec2_fin : B_vec2.Finite :=
    Height.finite_heightBall_of_ofReal_lt_northcottNumber (by linarith) (h2CN.trans_le hvec_north)
  have hB_vec_fin : B_vec.Finite :=
    hB_vec2_fin.subset (Height.heightBall_mono_bound _ _ (by linarith))
  have : Finite B_vec := hB_vec_fin.to_subtype
  have hrep_ex (u : B_vec) :
      ∃ (x : Fin (m + 1) → AlgebraicClosure ℚ) (hx : x ≠ 0),
        (∀ i, x i ∈ L) ∧ Projectivization.mk (AlgebraicClosure ℚ) x hx = u.1 := by
    have huL : u.1 ∈ projSpaceOfField L m := (Height.mem_heightBall.mp u.2).1
    rwa [projSpaceOfField_def] at huL
  let repVec : B_vec → (Fin (m + 1) → AlgebraicClosure ℚ) := fun u ↦ (hrep_ex u).choose
  have repVec_ne (u : B_vec) : repVec u ≠ 0 := (hrep_ex u).choose_spec.choose
  have repVec_mk (u : B_vec) :
      Projectivization.mk (AlgebraicClosure ℚ) (repVec u) (repVec_ne u) = u.1 :=
    (hrep_ex u).choose_spec.choose_spec.2
  have hrep_mk_ne {u₁ u₂ : B_vec} (hne : u₁ ≠ u₂) :
      Projectivization.mk (AlgebraicClosure ℚ) (repVec u₁) (repVec_ne u₁) ≠
        Projectivization.mk (AlgebraicClosure ℚ) (repVec u₂) (repVec_ne u₂) := by
    rw [repVec_mk u₁, repVec_mk u₂]; exact Subtype.coe_ne_coe.mpr hne
  have hcomb_ne {u₁ u₂ : B_vec} (hne : u₁ ≠ u₂) (t : AlgebraicClosure ℚ) :
      repVec u₁ + t • repVec u₂ ≠ 0 := fun h0 ↦
    one_ne_zero (linIndep_of_mk_ne (repVec_ne u₁) (repVec_ne u₂) (hrep_mk_ne hne)
      (show (1 : AlgebraicClosure ℚ) • repVec u₁ + t • repVec u₂ = 0 by
        simpa only [one_smul] using h0)).1
  let F_coord : Set (AlgebraicClosure ℚ) :=
    Set.range fun z : B_vec × Fin (m + 1) × Fin (m + 1) ↦ repVec z.1 z.2.2 / repVec z.1 z.2.1
  let F_T : Set (AlgebraicClosure ℚ) :=
    ⋃ p : {z : B_vec × B_vec // z.1 ≠ z.2},
      {t : AlgebraicClosure ℚ |
        Projectivization.mk (AlgebraicClosure ℚ) (repVec p.1.1 + t • repVec p.1.2)
          (hcomb_ne p.2 t) ∈ B_vec2}
  have hF_T_fin : F_T.Finite := Set.finite_iUnion fun p ↦
    finite_scale_params_of_mk_ne (repVec_ne p.1.1) (repVec_ne p.1.2)
      (hrep_mk_ne p.2) hB_vec2_fin (hcomb_ne p.2)
  let F_rat : Set (AlgebraicClosure ℚ) :=
    (fun z : AlgebraicClosure ℚ × AlgebraicClosure ℚ ↦ z.1 / z.2) '' (F_T ×ˢ F_coord)
  have hF_rat_fin : F_rat.Finite := (hF_T_fin.prod (Set.finite_range _)).image _
  let F_scale : Set (AlgebraicClosure ℚ) :=
    insert 1 (F_rat ∪ (fun z : AlgebraicClosure ℚ × AlgebraicClosure ℚ ↦ z.1 * z.2) ''
      (F_rat ×ˢ F_rat))
  let F_col : Set (Fin (m + 1) → AlgebraicClosure ℚ) :=
    insert 0 ((fun z : AlgebraicClosure ℚ × B_vec ↦ z.1 • repVec z.2) ''
      (F_scale ×ˢ Set.univ))
  have hF_col_fin : F_col.Finite :=
    ((((hF_rat_fin.union ((hF_rat_fin.prod hF_rat_fin).image _)).insert 1).prod
      Set.finite_univ).image _).insert 0
  let F_mat : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ)) :=
    {M | ∀ j, M.col j ∈ F_col}
  have hF_mat_fin : F_mat.Finite := by
    let φ : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) →
        (Fin (m + 1) → (Fin (m + 1) → AlgebraicClosure ℚ)) := fun M j ↦ M.col j
    have hpi : {g : Fin (m + 1) → (Fin (m + 1) → AlgebraicClosure ℚ) | ∀ j, g j ∈ F_col}.Finite :=
      Set.Finite.pi' fun _ ↦ hF_col_fin
    refine hpi.of_injOn (f := φ) (fun _ hM ↦ hM) fun M₁ _ M₂ _ heq ↦ ?_
    exact Matrix.ext fun i j ↦ congrFun (congrFun heq j) i
  refine (hF_mat_fin.image mkProj).subset ?_
  rintro q ⟨hqB, A, hAL, hArank, rfl, p, q₁, q₂, hq₁₂, hAq₁, hAq₂⟩
  have hAht : weightedOperatorHeight w (mkProj A) < C := (Height.mem_heightBall.mp hqB).2
  have hcol_mem : ∀ (j : Fin (m + 1)) (hj : A.col j ≠ 0),
      Projectivization.mk (AlgebraicClosure ℚ) (A.col j) hj ∈ B_vec := fun j hj ↦
    Height.mem_heightBall.mpr
      ⟨by rw [projSpaceOfField_def]; exact ⟨A.col j, hj, fun i ↦ hAL i j, rfl⟩,
       by
        rw [projWeightedEuclideanHeight_mk]
        exact (weightedEuclideanHeight_col_le_weightedOperatorHeight hw hmono A j).trans_lt hAht⟩
  let idx (j : Fin (m + 1)) (hj : A.col j ≠ 0) : B_vec :=
    ⟨Projectivization.mk (AlgebraicClosure ℚ) (A.col j) hj, hcol_mem j hj⟩
  have hlam_ex (j : Fin (m + 1)) (hj : A.col j ≠ 0) :
      ∃ c : (AlgebraicClosure ℚ)ˣ, (c : AlgebraicClosure ℚ) • repVec (idx j hj) = A.col j :=
    (Projectivization.mk_eq_mk_iff (AlgebraicClosure ℚ) _ _ _ _).mp (repVec_mk (idx j hj)).symm
  let lam (j : Fin (m + 1)) (hj : A.col j ≠ 0) : AlgebraicClosure ℚ :=
    ((hlam_ex j hj).choose : AlgebraicClosure ℚ)
  have hlam_ne (j : Fin (m + 1)) (hj : A.col j ≠ 0) : lam j hj ≠ 0 :=
    (hlam_ex j hj).choose.ne_zero
  have hlam_eq (j : Fin (m + 1)) (hj : A.col j ≠ 0) :
      lam j hj • repVec (idx j hj) = A.col j := (hlam_ex j hj).choose_spec
  have hp_ne : A.col p ≠ 0 := fun h0 ↦ hAq₁ (by simpa using congrFun h0 q₁)
  have hxp_q₁ : repVec (idx p hp_ne) q₁ ≠ 0 := fun h0 ↦
    hAq₁ (by have := congrFun (hlam_eq p hp_ne) q₁; simp [h0] at this; exact this.symm)
  have hxp_q₂ : repVec (idx p hp_ne) q₂ ≠ 0 := fun h0 ↦
    hAq₂ (by have := congrFun (hlam_eq p hp_ne) q₂; simp [h0] at this; exact this.symm)
  have hratio_mem : ∀ {k l : Fin (m + 1)} (hk : A.col k ≠ 0) (hl : A.col l ≠ 0),
      idx k hk ≠ idx l hl → lam l hl / lam k hk ∈ F_rat := by
    intro k l hk hl hne
    have hkl : k ≠ l := fun h ↦ by subst h; exact hne rfl
    let t : AlgebraicClosure ℚ :=
      (repVec (idx p hp_ne) q₂ / repVec (idx p hp_ne) q₁) * (lam l hl / lam k hk)
    let vcomb : Fin (m + 1) → AlgebraicClosure ℚ := repVec (idx k hk) + t • repVec (idx l hl)
    have hscale : (A q₁ p * lam k hk) • vcomb = A q₁ p • A.col k + A q₂ p • A.col l := by
      have h1 : A q₁ p = lam p hp_ne * repVec (idx p hp_ne) q₁ := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (hlam_eq p hp_ne) q₁).symm
      have h2 : A q₂ p = lam p hp_ne * repVec (idx p hp_ne) q₂ := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (hlam_eq p hp_ne) q₂).symm
      ext i
      have hik : lam k hk * repVec (idx k hk) i = A i k := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hlam_eq k hk) i
      have hil : lam l hl * repVec (idx l hl) i = A i l := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hlam_eq l hl) i
      simp only [vcomb, t, Pi.smul_apply, Pi.add_apply, Matrix.col_apply, smul_eq_mul]
      rw [← hik, ← hil, h1, h2]
      field_simp [hxp_q₁, hlam_ne k hk]
    have hc_ne : A q₁ p * lam k hk ≠ 0 := mul_ne_zero hAq₁ (hlam_ne k hk)
    have hht_comb : weightedEuclideanHeight w vcomb < 2 * C := by
      rw [← weightedEuclideanHeight_smul w vcomb hc_ne, hscale]
      exact weightedEuclideanHeight_linComb_lt_two_mul hw hmono hAht hq₁₂ hkl hAq₁
    have ht_mem : t ∈ F_T := by
      refine Set.mem_iUnion.mpr ⟨⟨(idx k hk, idx l hl), hne⟩, Height.mem_heightBall.mpr ⟨?_, ?_⟩⟩
      · rw [projSpaceOfField_def]
        refine ⟨A q₁ p • A.col k + A q₂ p • A.col l, ?_, fun i ↦ ?_, ?_⟩
        · rw [← hscale]; exact smul_ne_zero hc_ne (hcomb_ne hne t)
        · exact L.add_mem (L.mul_mem (hAL q₁ p) (hAL i k)) (L.mul_mem (hAL q₂ p) (hAL i l))
        · rw [Projectivization.mk_eq_mk_iff]
          exact ⟨Units.mk0 (A q₁ p * lam k hk) hc_ne, hscale⟩
      · rw [projWeightedEuclideanHeight_mk]; exact hht_comb
    refine ⟨(t, repVec (idx p hp_ne) q₂ / repVec (idx p hp_ne) q₁),
      ⟨ht_mem, ⟨(idx p hp_ne, q₁, q₂), rfl⟩⟩, ?_⟩
    exact mul_div_cancel_left₀ _ (div_ne_zero hxp_q₂ hxp_q₁)
  obtain ⟨k, l, hk, hl, hmk_kl⟩ := exists_two_indep_cols_of_rank_ge_two hArank
  have hne_kl : idx k hk ≠ idx l hl := fun h ↦ hmk_kl (congrArg Subtype.val h)
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) := (lam k hk)⁻¹ • A
  have hB_mk : mkProj B = mkProj A := by
    rw [mkProj_eq, projRel_def]
    exact ⟨Units.mk0 (lam k hk) (hlam_ne k hk), by
      simp [B, smul_smul, mul_inv_cancel₀ (hlam_ne k hk)]⟩
  refine ⟨B, fun j ↦ ?_, hB_mk⟩
  by_cases hj : A.col j = 0
  · refine Set.mem_insert_iff.mpr (.inl ?_)
    ext i
    have hij : A i j = 0 := congrFun hj i
    simp [B, hij]
  · refine Set.mem_insert_of_mem 0 ⟨(lam j hj / lam k hk, idx j hj), ⟨?_, Set.mem_univ _⟩, ?_⟩
    · by_cases hjk : idx j hj = idx k hk
      · by_cases hjeq : j = k
        · subst hjeq; rw [div_self (hlam_ne j hj)]; exact Set.mem_insert 1 _
        · have hne_lj : idx l hl ≠ idx j hj := fun h ↦ hne_kl (hjk.symm.trans h.symm)
          refine Set.mem_insert_of_mem 1 (.inr ⟨(lam j hj / lam l hl, lam l hl / lam k hk),
            ⟨hratio_mem hl hj hne_lj, hratio_mem hk hl hne_kl⟩, ?_⟩)
          field_simp [hlam_ne l hl, hlam_ne k hk]
      · exact Set.mem_insert_of_mem 1 (.inl (hratio_mem hk hj (Ne.symm hjk)))
    · ext i
      have hij : lam j hj * repVec (idx j hj) i = A i j := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hlam_eq j hj) i
      simp only [B, Matrix.col_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hij, div_eq_inv_mul, mul_assoc]

private theorem weightedHeight_div_lt_of_col_le_one {n : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    {A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} {C : ℝ}
    (hAht : weightedOperatorHeight w (mkProj A) < C)
    (hcol1 : ∀ p r₁ r₂ : Fin n, A r₁ p ≠ 0 → A r₂ p ≠ 0 → r₁ = r₂)
    {i j k l : Fin n} (hik : i ≠ k) (hjl : j ≠ l) (hij : A i j ≠ 0) (hkl : A k l ≠ 0) :
    weightedHeight w (A i j / A k l) < C := by
  rw [isNonDecreasingOnPos_def] at hmono
  have hcol_j : A.col j = A i j • Pi.single i 1 := by
    ext r
    by_cases hri : r = i
    · subst hri; simp
    · have h0 : A r j = 0 := by
        by_contra hne
        exact hri (hcol1 j r i hne hij)
      simp [Pi.single_eq_of_ne hri, h0]
  have hcol_l : A.col l = A k l • Pi.single k 1 := by
    ext r
    by_cases hrk : r = k
    · subst hrk; simp
    · have h0 : A r l = 0 := by
        by_contra hne
        exact hrk (hcol1 l r k hne hkl)
      simp [Pi.single_eq_of_ne hrk, h0]
  have hop_le : operatorHeight (Matrix.diagonal ![A i j, A k l]) ≤ operatorHeight A := by
    rw [operatorHeight_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    dsimp only
    let x : Fin n → AlgebraicClosure ℚ := y 0 • Pi.single j 1 + y 1 • Pi.single l 1
    have hAx : A.mulVec x = (A i j * y 0) • Pi.single i 1 + (A k l * y 1) • Pi.single k 1 := by
      simp [x, Matrix.mulVec_add, Matrix.mulVec_smul, hcol_j, hcol_l, smul_smul, mul_comm]
    have hx_ht : euclideanLogHeight x = euclideanLogHeight y := by
      rw [euclideanLogHeight_two_single hjl]
      congr 1; ext r; fin_cases r <;> rfl
    have hAx_ht : euclideanLogHeight (A.mulVec x) =
        euclideanLogHeight ((Matrix.diagonal ![A i j, A k l]).mulVec y) := by
      rw [hAx, euclideanLogHeight_two_single hik]
      congr 1; ext r; fin_cases r <;> simp [Matrix.mulVec_diagonal]
    rw [← hx_ht, ← hAx_ht]
    exact euclideanLogHeight_mulVec_sub_le_operatorHeight A x
  have hdeg_le : matDeg (Matrix.diagonal ![A i j, A k l]) ≤ matDeg A := by
    rw [matDeg_diagonal, matDeg_def]
    have hcomp : (fun p : Fin n × Fin n ↦ A p.1 p.2) ∘ ![(i, j), (k, l)] = ![A i j, A k l] := by
      ext r; fin_cases r <;> rfl
    rw [← hcomp]
    exact projDeg_comp_le ⊥ (fun p : Fin n × Fin n ↦ A p.1 p.2) ![(i, j), (k, l)]
  have hdiag_lt : weightedOperatorHeight w (mkProj (Matrix.diagonal ![A i j, A k l])) < C := by
    rw [weightedOperatorHeight_mkProj]
    calc w (matDeg (Matrix.diagonal ![A i j, A k l])) *
            operatorHeight (Matrix.diagonal ![A i j, A k l])
        ≤ w (matDeg A) * operatorHeight A :=
          mul_le_mul (hmono _ _ (matDeg_pos _) hdeg_le) hop_le (operatorHeight_nonneg _)
            (hw.pos (matDeg_pos A)).le
      _ = weightedOperatorHeight w (mkProj A) := (weightedOperatorHeight_mkProj w A).symm
      _ < C := hAht
  rw [weightedOperatorHeight_diagonal] at hdiag_lt
  have hsmul : (A k l)⁻¹ • ![A i j, A k l] = ![A i j / A k l, 1] := by
    ext r; fin_cases r <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hkl]
  rwa [← weightedProjHeight_smul w ![A i j, A k l] (inv_ne_zero hkl), hsmul,
    weightedProjHeight_pair_one] at hdiag_lt

private theorem finite_projMatRankGeTwo_case2 {m : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) {C : ℝ} (hC : 0 < C)
    (hCN : ENNReal.ofReal C <
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w)) :
    ({q ∈ Height.heightBall (projMatRankGeTwo L (m + 1)) (weightedOperatorHeight w) C |
      ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ 2 ≤ A.rank ∧ mkProj A = q ∧
        ∀ p r₁ r₂ : Fin (m + 1), A r₁ p ≠ 0 → A r₂ p ≠ 0 → r₁ = r₂}).Finite := by
  set B_L := Height.heightBall (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) C
  have hBL_fin : B_L.Finite := Height.finite_heightBall_of_ofReal_lt_northcottNumber hC hCN
  let F_ent : Set (AlgebraicClosure ℚ) :=
    insert 0 (B_L ∪ (fun z : AlgebraicClosure ℚ × AlgebraicClosure ℚ ↦ z.1 * z.2) '' (B_L ×ˢ B_L))
  have hF_ent_fin : F_ent.Finite :=
    (hBL_fin.union ((hBL_fin.prod hBL_fin).image _)).insert 0
  let F_mat : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ)) :=
    {M | ∀ r c, M r c ∈ F_ent}
  have hF_mat_fin : F_mat.Finite := by
    let φ : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) →
        (Fin (m + 1) × Fin (m + 1) → AlgebraicClosure ℚ) := fun M p ↦ M p.1 p.2
    have hpi : {g : Fin (m + 1) × Fin (m + 1) → AlgebraicClosure ℚ | ∀ p, g p ∈ F_ent}.Finite :=
      Set.Finite.pi' fun _ ↦ hF_ent_fin
    have hmaps : Set.MapsTo φ F_mat
        {g : Fin (m + 1) × Fin (m + 1) → AlgebraicClosure ℚ | ∀ p, g p ∈ F_ent} :=
      fun _ hM p ↦ hM p.1 p.2
    refine hpi.of_injOn hmaps fun M₁ _ M₂ _ heq ↦ ?_
    exact Matrix.ext fun r c ↦ congrFun heq (r, c)
  refine (hF_mat_fin.image mkProj).subset ?_
  rintro q ⟨hqB, A, hAL, hArank, rfl, hcol1⟩
  have hAht : weightedOperatorHeight w (mkProj A) < C := (Height.mem_heightBall.mp hqB).2
  obtain ⟨j₀, l₀, hj₀, hl₀, hmk_jl⟩ := exists_two_indep_cols_of_rank_ge_two hArank
  have hj₀l₀ : j₀ ≠ l₀ := fun h ↦ by subst h; exact hmk_jl rfl
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hj₀
  have hAi₀ : A i₀ j₀ ≠ 0 := by simpa using hi₀
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hl₀
  have hAk₀ : A k₀ l₀ ≠ 0 := by simpa using hk₀
  have hi₀k₀ : i₀ ≠ k₀ := by
    intro heq
    rcases heq with rfl
    apply hmk_jl
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (A i₀ j₀ / A i₀ l₀) (div_ne_zero hAi₀ hAk₀), ?_⟩
    ext r
    by_cases hr : r = i₀
    · subst hr
      simp [div_mul_cancel₀ _ hAk₀]
    · have h1 : A r j₀ = 0 := by by_contra hne; exact hr (hcol1 j₀ r i₀ hne hAi₀)
      have h2 : A r l₀ = 0 := by by_contra hne; exact hr (hcol1 l₀ r i₀ hne hAk₀)
      simp [h1, h2]
  have hratio_mem : ∀ {i j k l : Fin (m + 1)},
      i ≠ k → j ≠ l → A i j ≠ 0 → A k l ≠ 0 → A i j / A k l ∈ B_L :=
    fun {i j k l} hik hjl hij hkl ↦ Height.mem_heightBall.mpr ⟨L.div_mem (hAL i j) (hAL k l),
      weightedHeight_div_lt_of_col_le_one hw hmono hAht hcol1 hik hjl hij hkl⟩
  have hpivot : A i₀ j₀ / A k₀ l₀ ∈ B_L := hratio_mem hi₀k₀ hj₀l₀ hAi₀ hAk₀
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (AlgebraicClosure ℚ) := (A k₀ l₀)⁻¹ • A
  have hB_mk : mkProj B = mkProj A := by
    rw [mkProj_eq, projRel_def]
    exact ⟨Units.mk0 (A k₀ l₀) hAk₀, by simp [B, smul_smul, mul_inv_cancel₀ hAk₀]⟩
  refine ⟨B, fun r c ↦ ?_, hB_mk⟩
  by_cases hrc : A r c = 0
  · refine Set.mem_insert_iff.mpr (.inl ?_)
    simp [B, hrc]
  · refine Set.mem_insert_of_mem 0 ?_
    have hBrc : B r c = A r c / A k₀ l₀ := by simp [B, div_eq_inv_mul]
    rw [hBrc]
    by_cases hrk : r = k₀
    · have hcj : c ≠ j₀ := fun h ↦ hi₀k₀ (hcol1 j₀ i₀ k₀ hAi₀ (hrk ▸ h ▸ hrc))
      refine .inr ⟨(A r c / A i₀ j₀, A i₀ j₀ / A k₀ l₀),
        ⟨hratio_mem (hrk.symm ▸ hi₀k₀.symm) hcj hrc hAi₀, hpivot⟩, ?_⟩
      field_simp [hAi₀, hAk₀]
    · have hcl : c ≠ l₀ := fun h ↦ hrk (hcol1 l₀ r k₀ (h ▸ hrc) hAk₀)
      exact .inl (hratio_mem hrk hcl hrc hAk₀)

private theorem northcottNumber_projGLSet_le {n : ℕ} (hn : 2 ≤ n) (w : ℕ → ℝ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Height.northcottNumber (projGLSet L n) (weightedOperatorHeight w) ≤
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) := by
  classical
  rw [← Height.northcottNumber_diff_finite (Set.finite_singleton (0 : AlgebraicClosure ℚ))
    (weightedHeight w)]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let d (a : AlgebraicClosure ℚ) : Fin n → AlgebraicClosure ℚ := Function.update 1 i₁ a
  let f : AlgebraicClosure ℚ → ProjMat n := fun a ↦ mkProj (Matrix.diagonal (d a))
  refine northcottNumber_le_of_injOn (f := f) ?_ ?_ ?_
  · rintro a ⟨haL, ha0⟩
    have ha_ne : a ≠ 0 := ha0
    rw [projGLSet_def]
    refine ⟨Matrix.diagonal (d a), fun i j ↦ ?_, ?_, rfl⟩
    · by_cases hij : i = j
      · subst hij
        by_cases hi : i = i₁
        · subst hi; simpa [d] using haL
        · simp [d, Function.update_of_ne hi, L.one_mem]
      · simp [Matrix.diagonal_apply_ne _ hij, L.zero_mem]
    · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi : i = i₁
      · subst hi; simpa [d] using ha_ne
      · simp [d, Function.update_of_ne hi]
  · intro a _ b _ hab
    obtain ⟨c, hc⟩ := (projRel_def _ _).mp (mkProj_eq.mp hab)
    have h0 := congrFun (congrFun hc i₀) i₀
    have h1 := congrFun (congrFun hc i₁) i₁
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, d,
      Function.update_of_ne h01, Function.update_self, Pi.one_apply, mul_one] at h0 h1
    rw [← h0, one_mul] at h1
    exact h1.symm
  · intro a _
    change weightedOperatorHeight w (mkProj (Matrix.diagonal (d a))) ≤ weightedHeight w a
    rw [weightedOperatorHeight_diagonal, weightedProjHeight_def, weightedHeight_def]
    have hrange : Set.range (d a) = Set.range ![a, 1] := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i = i₁
        · left; subst hi; simp [d]
        · right; simp [d, Function.update_of_ne hi]
      · rintro (rfl | rfl)
        · exact ⟨i₁, by simp [d]⟩
        · exact ⟨i₀, by simp [d, Function.update_of_ne h01]⟩
    rw [projDeg_eq_of_range_eq ⊥ hrange, projLogHeight_eq_of_range_eq hrange,
      deg_eq_projDeg_pair_one, projLogHeight_pair_one]

private theorem half_northcottNumber_le_projMatRankGeTwo {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    ENNReal.ofReal (1 / 2) *
        Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) ≤
      Height.northcottNumber (projMatRankGeTwo L n) (weightedOperatorHeight w) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Height.northcottNumber_eq_iInf (projMatRankGeTwo L (m + 1))]
  refine le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hinf ↦ le_of_not_gt fun hCN ↦ hinf ?_
  have h2CN : ENNReal.ofReal (2 * C) <
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) := by
    by_contra hle
    push Not at hle
    have hmul := mul_le_mul_right hle (ENNReal.ofReal (1 / 2))
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * (2 * C) = C by ring] at hmul
    exact hCN.not_ge hmul
  have hCN_L : ENNReal.ofReal C <
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans h2CN
  have hfin1 := finite_projMatRankGeTwo_case1 (m := m) hw hmono L hC h2CN
  have hfin2 := finite_projMatRankGeTwo_case2 (m := m) hw hmono L hC hCN_L
  refine (hfin1.union hfin2).subset fun q hqB ↦ ?_
  have hqM : q ∈ projMatRankGeTwo L (m + 1) := (Height.mem_heightBall.mp hqB).1
  rw [projMatRankGeTwo_def] at hqM
  obtain ⟨A, hAL, hArank, hAq⟩ := hqM
  by_cases hcase : ∃ p q₁ q₂ : Fin (m + 1), q₁ ≠ q₂ ∧ A q₁ p ≠ 0 ∧ A q₂ p ≠ 0
  · exact .inl ⟨hqB, A, hAL, hArank, hAq, hcase⟩
  · push Not at hcase
    refine .inr ⟨hqB, A, hAL, hArank, hAq, fun p r₁ r₂ hr₁ hr₂ ↦ ?_⟩
    by_contra hne
    exact hr₂ (hcase p r₁ r₂ hne hr₁)

/-- For `n ≥ 2`, a non-decreasing weight `w`, and a subfield `L ⊆ ℚ̄`, the `w`-weighted operator
height Northcott numbers of `ℙ(M_n(L))_{≥ 2}` and `ℙ(GL_n(L))` satisfy
`(1 / 2) · Nor(L, h^w) ≤ Nor(ℙ(M_n(L))_{≥ 2}, h_op^w) ≤ Nor(ℙ(GL_n(L)), h_op^w) ≤ Nor(L, h^w)`. -/
theorem northcottNumber_operatorHeight_bounds {n : ℕ} (hn : 2 ≤ n) {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    ENNReal.ofReal (1 / 2) *
        Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) ≤
      Height.northcottNumber (projMatRankGeTwo L n) (weightedOperatorHeight w) ∧
    Height.northcottNumber (projMatRankGeTwo L n) (weightedOperatorHeight w) ≤
      Height.northcottNumber (projGLSet L n) (weightedOperatorHeight w) ∧
    Height.northcottNumber (projGLSet L n) (weightedOperatorHeight w) ≤
      Height.northcottNumber (L : Set (AlgebraicClosure ℚ)) (weightedHeight w) :=
  ⟨half_northcottNumber_le_projMatRankGeTwo hn hw hmono L,
    Height.northcottNumber_anti (projGLSet_subset_projMatRankGeTwo L hn) (weightedOperatorHeight w),
    northcottNumber_projGLSet_le hn w L⟩

end Papers.arxiv_2308_03981
