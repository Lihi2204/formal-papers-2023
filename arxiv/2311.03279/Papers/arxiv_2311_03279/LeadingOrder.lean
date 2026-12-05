module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03279.MainRepresentation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Simplified Leading Polynomial Degree Formula and Quartic Expected Signature Example

Formalizes the simplified formula for the leading polynomial degree component $\rho_n[a_n]$ of
the radial expected signature (Corollary 3.15), its exact identification with the homogeneous
polynomial degree-$n$ component of $\rho_n[\Phi_{\mathbb{D}}(z)]$, and the explicit quartic
calculation $E_{4,4}$ in both polar and Cartesian coordinates
(`arXiv:2311.03279v1`, Section 3, Corollary 3.15 and Example 3.16).

## Main declarations

- `Papers.arxiv_2311_03279.homogeneousProj_diagCoeff_eq`,
  `Papers.arxiv_2311_03279.homogeneousProj_scaledCoeff_radialCoeff_eq`,
  `Papers.arxiv_2311_03279.homogeneousProj_radialCoeff_zero_eq_one`,
  `Papers.arxiv_2311_03279.homogeneousProj_radialCoeff_one_eq_zero`,
  `Papers.arxiv_2311_03279.homogeneousProj_radialCoeff_of_two_le`,
  `Papers.arxiv_2311_03279.homogeneousProj_radialCoeff_eq`,
  `Papers.arxiv_2311_03279.homogeneousProj_expectedSigDisc_polarPoint`,
  `Papers.arxiv_2311_03279.eval_homogeneousComponent_expectedSigDiscPoly_polarPoint`.
- `Papers.arxiv_2311_03279.exampleE44Polar`, `Papers.arxiv_2311_03279.exampleE44Cartesian`,
  `Papers.arxiv_2311_03279.levelEigProj_two_uKernelInv_eq`,
  `Papers.arxiv_2311_03279.exampleE44Polar_eq`,
  `Papers.arxiv_2311_03279.exampleE44Polar_eq_cartesian`,
  `Papers.arxiv_2311_03279.homogeneousProj_four_expectedSigDisc_polarPoint`,
  `Papers.arxiv_2311_03279.coeff_exampleE44Cartesian_eq_homogeneousComponent`,
  `Papers.arxiv_2311_03279.exampleE44Cartesian_eq_homogeneousComponent_series`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Section 3):
  - Corollary 3.15: `homogeneousProj_diagCoeff_eq`, `homogeneousProj_scaledCoeff_radialCoeff_eq`,
    `homogeneousProj_radialCoeff_zero_eq_one`, `homogeneousProj_radialCoeff_one_eq_zero`,
    `homogeneousProj_radialCoeff_of_two_le`, `homogeneousProj_radialCoeff_eq`,
    `homogeneousProj_expectedSigDisc_polarPoint`,
    `eval_homogeneousComponent_expectedSigDiscPoly_polarPoint`.
  - Example 3.16 ($E_{4,4}$): `exampleE44Polar`, `exampleE44Cartesian`,
    `levelEigProj_two_uKernelInv_eq`, `exampleE44Polar_eq`, `exampleE44Polar_eq_cartesian`,
    `homogeneousProj_four_expectedSigDisc_polarPoint`,
    `coeff_exampleE44Cartesian_eq_homogeneousComponent`,
    `exampleE44Cartesian_eq_homogeneousComponent_series`.
-/

@[expose] public section
noncomputable section

open TauCeti

namespace Papers.arxiv_2311_03279

private lemma coeff_sub_c (w : FreeMonoid (Fin 2)) (a b : ComplexTensorSeries) :
    WordSeries.coeff w (a - b) = WordSeries.coeff w a - WordSeries.coeff w b := by
  rw [sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg, ← sub_eq_add_neg]

private lemma coeff_sum_finset {α : Type*} (s : Finset α)
    (f : α → ComplexTensorSeries) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

private lemma coeff_sum_finset_r {α : Type*} (s : Finset α)
    (f : α → RealTensorSeries) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

private lemma ofRealSeries_smul (r : ℝ) (x : RealTensorSeries) :
    ofRealSeries (r • x) = (r : ℂ) • ofRealSeries x := by
  ext w
  rw [coeff_ofRealSeries, WordSeries.coeff_smul, WordSeries.coeff_smul, coeff_ofRealSeries,
    smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

private lemma natAbs_le_of_mem_Icc {N : ℕ} {β : ℤ} (h : β ∈ Finset.Icc (-(N : ℤ)) N) :
    β.natAbs ≤ N := by
  have := abs_le.mpr (Finset.mem_Icc.mp h); rw [Int.abs_eq_natAbs] at this; omega

private lemma coeff_v1_eq_zero_of_len_ne_one {w : FreeMonoid (Fin 2)} (hw : w.toList.length ≠ 1) :
    WordSeries.coeff w v1 = 0 := by
  classical
  have hne : ∀ j : Fin 2, w ≠ FreeMonoid.of j := fun j heq ↦ hw (by rw [heq]; rfl)
  simp [v1_def, e1C_def, e2C_def, hne 0, hne 1]

private lemma coeff_v2_eq_zero_of_len_ne_one {w : FreeMonoid (Fin 2)} (hw : w.toList.length ≠ 1) :
    WordSeries.coeff w v2 = 0 := by
  classical
  have hne : ∀ j : Fin 2, w ≠ FreeMonoid.of j := fun j heq ↦ hw (by rw [heq]; rfl)
  simp [v2_def, e1C_def, e2C_def, hne 0, hne 1]

private lemma coeff_mul_eq_zero_of_split {d : ℕ} {w : FreeMonoid (Fin 2)}
    {a b : ComplexTensorSeries}
    (ha : ∀ u, u.toList.length ≠ d → WordSeries.coeff u a = 0)
    (hb : ∀ u, u.toList.length = w.toList.length - d → WordSeries.coeff u b = 0) :
    WordSeries.coeff w (a * b) = 0 := by
  rw [WordSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
    (Finset.mem_mulAntidiagonal.mp hp)
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen
  by_cases hp1 : p.1.toList.length = d
  · rw [hb p.2 (by omega), mul_zero]
  · rw [ha p.1 hp1, zero_mul]

private lemma coeff_qTensor_eq_zero_of_len_ne_two
    {w : FreeMonoid (Fin 2)} (hw : w.toList.length ≠ 2) :
    WordSeries.coeff w qTensor = 0 := by
  rw [qTensor_def, WordSeries.coeff_smul, WordSeries.coeff_add, smul_eq_mul,
    coeff_mul_eq_zero_of_split (d := 1) (fun _ hu ↦ coeff_v1_eq_zero_of_len_ne_one hu)
      (fun _ hu ↦ coeff_v2_eq_zero_of_len_ne_one (by omega)),
    coeff_mul_eq_zero_of_split (d := 1) (fun _ hu ↦ coeff_v2_eq_zero_of_len_ne_one hu)
      (fun _ hu ↦ coeff_v1_eq_zero_of_len_ne_one (by omega)), add_zero, mul_zero]

private lemma constantCoeff_stepFactor (k : ℤ) : WordSeries.constantCoeff (stepFactor k) = 0 := by
  rw [WordSeries.constantCoeff_apply, stepFactor_def, WordSeries.coeff_add, WordSeries.coeff_add,
    coeff_qTensor_eq_zero_of_len_ne_two (by simp), zero_add]
  split_ifs <;> simp [coeff_v1_eq_zero_of_len_ne_one, coeff_v2_eq_zero_of_len_ne_one]

private lemma levelEigProj_zero_zero_uKernelInv_mul_stepFactor (k : ℤ) :
    levelEigProj 0 0 (uKernelInv * stepFactor k) = 0 := by
  rw [levelEigProj_comm]
  have h0 : WordSeries.homogeneousProj ℂ (Fin 2) 0 (uKernelInv * stepFactor k) = 0 := by
    ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
    split_ifs with hw
    · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hw)
      subst hw1
      rw [WordSeries.coeff_mul, Finset.sum_eq_single (1, 1)]
      · dsimp only
        have hs := constantCoeff_stepFactor k
        rw [WordSeries.constantCoeff_apply] at hs
        rw [hs, mul_zero]
      · intro p hp hne
        have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
          (Finset.mem_mulAntidiagonal.mp hp)
        simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
          List.length_nil] at hlen
        exact (hne (Prod.ext (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
          (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))))).elim
      · simp
    · rfl
  rw [h0, map_zero]

/-! ### 1. Simplified Leading Polynomial Degree Formula -/

private lemma coeff_X_mul_X_eq_zero_of_count_eq_zero {w : FreeMonoid (Fin 2)} (i j k : Fin 2)
    (hik : i = k ∨ j = k) (hcnt : w.toList.count k = 0) :
    WordSeries.coeff w ((WordSeries.X i : ComplexTensorSeries) * WordSeries.X j) = 0 := by
  rw [WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr_eq := Finset.mem_mulAntidiagonal.mp hr
  rcases hik with rfl | rfl
  · by_cases hr1 : r.1 = FreeMonoid.of i
    · rw [hr1] at hr_eq
      have h := congrArg (fun x : FreeMonoid (Fin 2) ↦ x.toList.count i) hr_eq
      simp only [FreeMonoid.toList_mul, List.count_append, FreeMonoid.toList_of,
        List.count_cons_self] at h; omega
    · simp [hr1]
  · by_cases hr2 : r.2 = FreeMonoid.of j
    · rw [hr2] at hr_eq
      have h := congrArg (fun x : FreeMonoid (Fin 2) ↦ x.toList.count j) hr_eq
      simp only [FreeMonoid.toList_mul, List.count_append, FreeMonoid.toList_of,
        List.count_cons_self] at h; omega
    · simp [hr2]

private lemma levelEigProj_uKernelInv_mul_stepFactor_diag_eq_zero {d : ℕ}
    {m : ℤ} (hm : 0 ≤ m) :
    levelEigProj d d (uKernelInv * stepFactor m) = 0 := by
  have hweight : ∀ u : FreeMonoid (Fin 2), u.toList.length = d →
      WordSeries.coeff u (vBasisEquiv.symm (uKernelInv * stepFactor m)) = 0 ∨
        wordWeight u ≠ (d : ℤ) := fun u hu ↦ by
    by_cases hw : wordWeight u = (d : ℤ)
    · left
      have hcnt1 : u.toList.count (1 : Fin 2) = 0 := by
        have hsum : u.toList.count (0 : Fin 2) + u.toList.count (1 : Fin 2) = d := by
          rw [← hu]; induction u.toList with
          | nil => simp
          | cons x _ ih => fin_cases x <;> simp <;> omega
        rw [wordWeight_def] at hw; omega
      rw [map_mul, WordSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hmul := Finset.mem_mulAntidiagonal.mp hp
      have hp2_cnt : p.2.toList.count (1 : Fin 2) = 0 := by
        have h := congrArg (fun x : FreeMonoid (Fin 2) ↦ x.toList.count (1 : Fin 2)) hmul
        simp only [FreeMonoid.toList_mul, List.count_append] at h; omega
      have hstep0 : WordSeries.coeff p.2 (vBasisEquiv.symm (stepFactor m)) = 0 := by
        rw [stepFactor_def, map_add, map_add, WordSeries.coeff_add, WordSeries.coeff_add]
        have hq0 : WordSeries.coeff p.2 (vBasisEquiv.symm qTensor) = 0 := by
          rw [qTensor_def, map_smul, map_add, map_mul, map_mul, vBasisEquiv_symm_v1,
            vBasisEquiv_symm_v2, WordSeries.coeff_smul, WordSeries.coeff_add, smul_eq_mul,
            coeff_X_mul_X_eq_zero_of_count_eq_zero 0 1 1 (Or.inr rfl) hp2_cnt,
            coeff_X_mul_X_eq_zero_of_count_eq_zero 1 0 1 (Or.inl rfl) hp2_cnt]
          norm_num
        have hpos_term : WordSeries.coeff p.2
            (vBasisEquiv.symm (if 1 ≤ m then Complex.I • v2 else 0)) = 0 := by
          split_ifs
          · rw [map_smul, vBasisEquiv_symm_v2, WordSeries.coeff_smul, WordSeries.coeff_X]
            split_ifs with hp2
            · rw [hp2] at hp2_cnt; simp at hp2_cnt
            · simp
          · simp
        have hneg_term : WordSeries.coeff p.2
            (vBasisEquiv.symm (if m ≤ -1 then Complex.I • v1 else 0)) = 0 := by
          split_ifs
          · omega
          · simp
        rw [hq0, hpos_term, hneg_term, zero_add, add_zero]
      rw [hstep0, mul_zero]
    · right; exact hw
  ext w; rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
  split_ifs with hw
  · rw [eigProj_def, vBasisEquiv_apply, coeff_tensorExtend]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hulen : (FreeMonoid.ofList (List.ofFn u)).toList.length = d := by simp [hw]
    rw [coeff_weightProj]
    rcases hweight _ hulen with hc0 | hne
    · by_cases hwt : wordWeight (FreeMonoid.ofList (List.ofFn u)) = (d : ℤ)
      · rw [ite_eq_left hwt, hc0, mul_zero]
      · rw [ite_eq_right hwt, mul_zero]
    · rw [ite_eq_right hne, mul_zero]
  · rfl

private lemma levelEigProj_uKernelInv_mul_stepFactor_neg_diag_eq_zero {d : ℕ}
    {m : ℤ} (hm : m ≤ 0) :
    levelEigProj d (-(d : ℤ)) (uKernelInv * stepFactor m) = 0 := by
  have hweight : ∀ u : FreeMonoid (Fin 2), u.toList.length = d →
      WordSeries.coeff u (vBasisEquiv.symm (uKernelInv * stepFactor m)) = 0 ∨
        wordWeight u ≠ -(d : ℤ) := fun u hu ↦ by
    by_cases hw : wordWeight u = -(d : ℤ)
    · left
      have hcnt0 : u.toList.count (0 : Fin 2) = 0 := by
        have hsum : u.toList.count (0 : Fin 2) + u.toList.count (1 : Fin 2) = d := by
          rw [← hu]; induction u.toList with
          | nil => simp
          | cons x _ ih => fin_cases x <;> simp <;> omega
        rw [wordWeight_def] at hw; omega
      rw [map_mul, WordSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hmul := Finset.mem_mulAntidiagonal.mp hp
      have hp2_cnt : p.2.toList.count (0 : Fin 2) = 0 := by
        have h := congrArg (fun x : FreeMonoid (Fin 2) ↦ x.toList.count (0 : Fin 2)) hmul
        simp only [FreeMonoid.toList_mul, List.count_append] at h; omega
      have hstep0 : WordSeries.coeff p.2 (vBasisEquiv.symm (stepFactor m)) = 0 := by
        rw [stepFactor_def, map_add, map_add, WordSeries.coeff_add, WordSeries.coeff_add]
        have hq0 : WordSeries.coeff p.2 (vBasisEquiv.symm qTensor) = 0 := by
          rw [qTensor_def, map_smul, map_add, map_mul, map_mul, vBasisEquiv_symm_v1,
            vBasisEquiv_symm_v2, WordSeries.coeff_smul, WordSeries.coeff_add, smul_eq_mul,
            coeff_X_mul_X_eq_zero_of_count_eq_zero 0 1 0 (Or.inl rfl) hp2_cnt,
            coeff_X_mul_X_eq_zero_of_count_eq_zero 1 0 0 (Or.inr rfl) hp2_cnt]
          norm_num
        have hpos_term : WordSeries.coeff p.2
            (vBasisEquiv.symm (if 1 ≤ m then Complex.I • v2 else 0)) = 0 := by
          split_ifs
          · omega
          · simp
        have hneg_term : WordSeries.coeff p.2
            (vBasisEquiv.symm (if m ≤ -1 then Complex.I • v1 else 0)) = 0 := by
          split_ifs
          · rw [map_smul, vBasisEquiv_symm_v1, WordSeries.coeff_smul, WordSeries.coeff_X]
            split_ifs with hp2
            · rw [hp2] at hp2_cnt; simp at hp2_cnt
            · simp
          · simp
        rw [hq0, hpos_term, hneg_term, zero_add, add_zero]
      rw [hstep0, mul_zero]
    · right; exact hw
  ext w; rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
  split_ifs with hw
  · rw [eigProj_def, vBasisEquiv_apply, coeff_tensorExtend]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hulen : (FreeMonoid.ofList (List.ofFn u)).toList.length = d := by simp [hw]
    rw [coeff_weightProj]
    rcases hweight _ hulen with hc0 | hne
    · by_cases hwt : wordWeight (FreeMonoid.ofList (List.ofFn u)) = -(d : ℤ)
      · rw [ite_eq_left hwt, hc0, mul_zero]
      · rw [ite_eq_right hwt, mul_zero]
    · rw [ite_eq_right hne, mul_zero]
  · rfl

private lemma eigProj_mul_eigProj_eq_zero {α β γ : ℤ} (h : γ ≠ α + β)
    (x y : ComplexTensorSeries) :
    eigProj γ (eigProj α x * eigProj β y) = 0 := by
  rw [eigProj_def, eigProj_def, eigProj_def, map_mul, vBasisEquiv.symm_apply_apply,
    vBasisEquiv.symm_apply_apply]
  have hw0 :
      weightProj γ (weightProj α (vBasisEquiv.symm x) *
        weightProj β (vBasisEquiv.symm y)) = 0 := by
    ext w; rw [coeff_weightProj, WordSeries.coeff_zero]
    split_ifs with hw
    · rw [WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hmul := Finset.mem_mulAntidiagonal.mp hp
      have hwt : wordWeight p.1 + wordWeight p.2 = γ := by
        rw [← wordWeight_mul, hmul, hw]
      rw [coeff_weightProj, coeff_weightProj]
      by_cases hp1 : wordWeight p.1 = α
      · rw [ite_eq_right (show wordWeight p.2 ≠ β by omega), mul_zero]
      · rw [ite_eq_right hp1, zero_mul]
    · rfl
  rw [hw0, map_zero]

private lemma levelEigProj_natAbs_boundaryOpS (k : ℤ) (a : ComplexTensorSeries) :
    levelEigProj k.natAbs k (boundaryOpS a) = 0 := by
  ext w; rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
  split_ifs with hw
  · have h1 : WordSeries.coeff w (eigProj k (boundaryOpS a)) =
        WordSeries.coeff w (levelEigProj k.natAbs k (boundaryOpS a)) := by
      rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left hw]
    rw [h1, levelEigProj_comm]
    have hfin : WordSeries.homogeneousProj ℂ (Fin 2) k.natAbs (boundaryOpS a) =
        WordSeries.homogeneousProj ℂ (Fin 2) k.natAbs
          (∑ β ∈ Finset.Icc (-(k.natAbs : ℤ)) k.natAbs,
            ∑ m ∈ Finset.Icc (-(k.natAbs : ℤ)) k.natAbs,
              ∑ n ∈ Finset.Icc (max β.natAbs m.natAbs) k.natAbs,
                boundaryOpWeight n β •
                  (levelEigProj (n - m.natAbs) (β - m) (uKernelInv * stepFactor m) *
                    eigProj m a)) := by
      ext u; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]
      by_cases hu : u.toList.length = k.natAbs
      · rw [ite_eq_left hu, ite_eq_left hu, coeff_boundaryOpS, hu, coeff_sum_finset]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [coeff_sum_finset]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [coeff_sum_finset]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [WordSeries.coeff_smul, smul_eq_mul]
      · rw [ite_eq_right hu, ite_eq_right hu]
    rw [hfin, ← levelEigProj_comm, levelEigProj_def, WordSeries.coeff_homogeneousProj,
      ite_eq_left hw, map_sum, coeff_sum_finset]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [map_sum, coeff_sum_finset]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [map_sum, coeff_sum_finset]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [map_smul, WordSeries.coeff_smul, smul_eq_mul, mul_eq_zero]; right
    rw [Finset.mem_Icc] at hm hn
    have hβn : β.natAbs ≤ n := le_trans (le_max_left _ _) hn.1
    have hmn : m.natAbs ≤ n := le_trans (le_max_right _ _) hn.1
    by_cases hβk : β = k
    · subst hβk
      have hnk : n = β.natAbs := by omega
      subst hnk
      by_cases hmk : m = β
      · subst hmk; rw [Nat.sub_self, sub_self, levelEigProj_zero_zero_uKernelInv_mul_stepFactor,
          zero_mul, map_zero, WordSeries.coeff_zero]
      · by_cases hlt : ((β.natAbs - m.natAbs : ℕ) : ℤ) < |β - m|
        · rw [levelEigProj_eq_zero_of_lt_abs hlt, zero_mul, map_zero, WordSeries.coeff_zero]
        · rw [lt_abs, not_or, not_lt, not_lt] at hlt
          set d := β.natAbs - m.natAbs
          rcases le_or_gt 0 β with hβ0 | hβ0
          · have hm0 : 0 ≤ m := by omega
            have hdiff : β - m = (d : ℤ) := by dsimp only [d]; omega
            rw [hdiff, levelEigProj_uKernelInv_mul_stepFactor_diag_eq_zero hm0,
              zero_mul, map_zero, WordSeries.coeff_zero]
          · have hm0 : m ≤ 0 := by omega
            have hdiff : β - m = -(d : ℤ) := by dsimp only [d]; omega
            rw [hdiff, levelEigProj_uKernelInv_mul_stepFactor_neg_diag_eq_zero hm0,
              zero_mul, map_zero, WordSeries.coeff_zero]
    · rw [levelEigProj_comm,
        eigProj_mul_eigProj_eq_zero (by omega : k ≠ (β - m) + m),
        WordSeries.coeff_zero]
  · rfl

/-- Leading homogeneous component of the diagonal coefficients $b_{|k|}^k$:
$\rho_{|k|}[b_{|k|}^k] = \mathbf{1}$ if $k = 0$ and $0$ if $k \neq 0$. -/
theorem homogeneousProj_diagCoeff_eq (k : ℤ) :
    WordSeries.homogeneousProj ℂ (Fin 2) k.natAbs
        (scaledCoeff (eigenCoeff radialCoeff) k.natAbs k) =
      if k = 0 then 1 else 0 := by
  rw [radialDiagCoeff_eq_eigProj_neumannAltSeries, ← levelEigProj_def]
  ext w; rw [levelEigProj_def, WordSeries.coeff_homogeneousProj]
  by_cases hw : w.toList.length = k.natAbs
  · rw [ite_eq_left hw]
    have h1 : WordSeries.coeff w (eigProj k (neumannAltSeries boundaryOpS 1)) =
        WordSeries.coeff w (levelEigProj k.natAbs k (neumannAltSeries boundaryOpS 1)) := by
      rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left hw]
    rw [h1, levelEigProj_comm]
    have hfin : WordSeries.homogeneousProj ℂ (Fin 2) k.natAbs (neumannAltSeries boundaryOpS 1) =
        WordSeries.homogeneousProj ℂ (Fin 2) k.natAbs
          (∑ l ∈ Finset.range (k.natAbs + 1), (-1 : ℂ) ^ l • (boundaryOpS ^ l) 1) := by
      ext u; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]
      by_cases hu : u.toList.length = k.natAbs
      · rw [ite_eq_left hu, ite_eq_left hu, coeff_neumannAltSeries, hu, coeff_sum_finset]
        simp only [WordSeries.coeff_smul, smul_eq_mul]
      · rw [ite_eq_right hu, ite_eq_right hu]
    rw [hfin, ← levelEigProj_comm, levelEigProj_def, WordSeries.coeff_homogeneousProj,
      ite_eq_left hw, map_sum, coeff_sum_finset]
    have hsum : ∑ l ∈ Finset.range (k.natAbs + 1),
          WordSeries.coeff w (eigProj k ((-1 : ℂ) ^ l • (boundaryOpS ^ l) 1)) =
        WordSeries.coeff w (eigProj k (1 : ComplexTensorSeries)) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl0
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        have hp : ((boundaryOpS ^ (l' + 1)) (1 : ComplexTensorSeries)) =
            boundaryOpS ((boundaryOpS ^ l') 1) := by rw [pow_succ']; rfl
        have hzero := congrArg (WordSeries.coeff w)
          (levelEigProj_natAbs_boundaryOpS k ((boundaryOpS ^ l') 1))
        rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left hw,
          WordSeries.coeff_zero] at hzero
        rw [map_smul, WordSeries.coeff_smul, smul_eq_mul, hp, hzero, mul_zero]
      · simp
    rw [hsum]
    by_cases hk0 : k = 0
    · subst hk0; rw [ite_eq_left rfl, eigProj_one, ite_eq_left rfl]
    · rw [ite_eq_right hk0, eigProj_one, ite_eq_right hk0, WordSeries.coeff_zero]
  · rw [ite_eq_right hw]
    split_ifs with hk0
    · subst hk0
      rw [WordSeries.coeff_one, ite_eq_right (fun h ↦ by subst h; simp at hw)]
    · simp

/-- Homogeneous degree-$n$ component of $b_n^\beta$:
$\rho_n[b_n^\beta] = \mathbf{1}_{n = \beta = 0} + \rho_n^\beta(u^{-1} \otimes q)$. -/
theorem homogeneousProj_scaledCoeff_radialCoeff_eq (n : ℕ) (β : ℤ) :
    WordSeries.homogeneousProj ℂ (Fin 2) n (scaledCoeff (eigenCoeff radialCoeff) n β) =
      (if n = 0 ∧ β = 0 then 1 else 0) + levelEigProj n β (uKernelInv * qTensor) := by
  rw [scaledCoeff_eigenCoeff_eq_sum_diag isFrobeniusCoeffSeq_radialCoeff n β, map_add, map_sum]
  have hdiag : WordSeries.homogeneousProj ℂ (Fin 2) n
      (if n = β.natAbs then scaledCoeff (eigenCoeff radialCoeff) β.natAbs β else 0) =
      if n = 0 ∧ β = 0 then 1 else 0 := by
    by_cases hnb : n = β.natAbs
    · subst hnb; rw [ite_eq_left rfl, homogeneousProj_diagCoeff_eq]
      by_cases hβ : β = 0
      · subst hβ; simp
      · simp [hβ]
    · rw [ite_eq_right hnb, map_zero, ite_eq_right (fun h ↦ hnb (by simp [h.1, h.2]))]
  have hsum : ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        WordSeries.homogeneousProj ℂ (Fin 2) n
          (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k) *
            scaledCoeff (eigenCoeff radialCoeff) k.natAbs k) =
      levelEigProj n β (uKernelInv * qTensor) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · have hsf0 : stepFactor 0 = qTensor := by simp [stepFactor_def]
      rw [Int.natAbs_zero, Nat.sub_zero, sub_zero, hsf0,
        homogeneousProj_mul_eq_sum, Finset.sum_eq_single n]
      · have h00 : WordSeries.homogeneousProj ℂ (Fin 2) (n - n)
            (scaledCoeff (eigenCoeff radialCoeff) 0 0) = 1 := by
          rw [Nat.sub_self, ← Int.natAbs_zero, homogeneousProj_diagCoeff_eq 0, ite_eq_left rfl]
        rw [h00, mul_one]; ext u; simp [levelEigProj_def, WordSeries.coeff_homogeneousProj]
      · intro i hi hin
        have hiltn : i < n := by have := Finset.mem_range.mp hi; omega
        have h0 : WordSeries.homogeneousProj ℂ (Fin 2) i
            (levelEigProj n β (uKernelInv * qTensor)) = 0 := by
          rw [levelEigProj_def, homogeneousProj_of_ne (by omega)]
        rw [h0, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    · intro k _ hk0
      rw [homogeneousProj_mul_eq_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hni : n - i < k.natAbs
      · rw [homogeneousProj_scaledCoeff_eq_zero_of_lt
          (fun _ _ γ h ↦ homogeneousProj_eigenCoeff_eq_zero_of_lt
            isFrobeniusCoeffSeq_radialCoeff h γ) hni k, mul_zero]
      · by_cases hnieq : n - i = k.natAbs
        · rw [hnieq, homogeneousProj_diagCoeff_eq, ite_eq_right hk0, mul_zero]
        · have hgt : k.natAbs < n - i := by omega
          have h0 : WordSeries.homogeneousProj ℂ (Fin 2) i
              (levelEigProj (n - k.natAbs) (β - k) (uKernelInv * stepFactor k)) = 0 := by
            rw [levelEigProj_def, homogeneousProj_of_ne (by omega)]
          rw [h0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  rw [hdiag, hsum]

/-- Degree-$0$ leading radial expected signature component: $\rho_0[a_0] = \mathbf{1}$. -/
theorem homogeneousProj_radialCoeff_zero_eq_one :
    ofRealSeries (WordSeries.homogeneousProj ℝ (Fin 2) 0 (radialCoeff 0)) = 1 := by
  ext w
  rw [ofRealSeries_homogeneousProj, WordSeries.coeff_homogeneousProj, WordSeries.coeff_one]
  by_cases hw : w = 1
  · subst hw
    have h1 := sum_radialCoeff_eq_one 1
    simp only [FreeMonoid.toList_one, List.length_nil, zero_add, Finset.range_one,
      Finset.sum_singleton, WordSeries.coeff_one, ite_true] at h1
    simp [h1]
  · simp [hw, show w.toList.length ≠ 0 from
      fun h ↦ hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h))]

/-- Degree-$1$ leading radial expected signature component: $\rho_1[a_1] = 0$. -/
theorem homogeneousProj_radialCoeff_one_eq_zero :
    ofRealSeries (WordSeries.homogeneousProj ℝ (Fin 2) 1 (radialCoeff 1)) = 0 := by
  rw [ofRealSeries_homogeneousProj, ← sum_eigenCoeff_level radialCoeff 1 1, Finset.sum_eq_zero]
  intro β hβ
  have hβ1 := natAbs_le_of_mem_Icc hβ
  have habs : |β| ≤ (1 : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  rw [eigenCoeff_eq_scaledCoeff isFrobeniusCoeffSeq_radialCoeff habs, map_smul,
    homogeneousProj_scaledCoeff_radialCoeff_eq 1 β, ite_eq_right (by omega), zero_add]
  have hq0 : levelEigProj 1 β (uKernelInv * qTensor) = 0 := by
    ext u; rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
    split_ifs with hu
    · have h1 := congrArg (WordSeries.coeff u) (levelEigProj_comm 1 β (uKernelInv * qTensor))
      rw [levelEigProj_def, WordSeries.coeff_homogeneousProj, ite_eq_left hu] at h1
      rw [h1, homogeneousProj_mul_eq_sum, map_sum, coeff_sum_finset]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hq : WordSeries.homogeneousProj ℂ (Fin 2) (1 - i) qTensor = 0 := by
        ext v; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
        split_ifs with hv; · exact coeff_qTensor_eq_zero_of_len_ne_two (by omega)
        · rfl
      rw [hq, mul_zero, map_zero, WordSeries.coeff_zero]
    · rfl
  rw [hq0, smul_zero]

/-- Explicit leading homogeneous component for $n \ge 2$:
$\rho_n[a_n] = \frac{1}{2^n} \sum_{m=1}^{n-1} \frac{(-1)^m}{m!(n-m)!}
\rho_{n-2}^{n-2m}[u^{-1}] \otimes q$. -/
theorem homogeneousProj_radialCoeff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ofRealSeries (WordSeries.homogeneousProj ℝ (Fin 2) n (radialCoeff n)) =
      (1 / (2 : ℂ) ^ n) •
        ∑ m ∈ Finset.Icc 1 (n - 1),
          ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((n - m).factorial : ℂ))) •
            (levelEigProj (n - 2) ((n : ℤ) - 2 * (m : ℤ)) uKernelInv * qTensor) := by
  rw [ofRealSeries_homogeneousProj, ← sum_eigenCoeff_level radialCoeff n n]
  have hterm : ∀ β ∈ Finset.Icc (-(n : ℤ)) n,
      WordSeries.homogeneousProj ℂ (Fin 2) n (eigenCoeff radialCoeff n β) =
        if Even ((n : ℤ) - β) then
          (((1 / (2 : ℂ) ^ n) *
              ((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
                (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                  ((((n : ℤ) + β).toNat / 2).factorial : ℂ))))) •
            (levelEigProj (n - 2) β uKernelInv * qTensor)
        else 0 := fun β hβ ↦ by
    have hβn := natAbs_le_of_mem_Icc hβ
    by_cases hev : Even ((n : ℤ) - β)
    · rw [ite_eq_left hev, eigenCoeff_eq_scaledCoeff isFrobeniusCoeffSeq_radialCoeff
        (by rw [Int.abs_eq_natAbs]; omega), map_smul,
        homogeneousProj_scaledCoeff_radialCoeff_eq n β, ite_eq_right (by omega), zero_add]
      have hn2 : n = (n - 2) + 2 := by omega
      rw [hn2, levelEigProj_mul_right_qTensor]; simp only [Nat.add_sub_cancel_right]; ring_nf
    · rw [ite_eq_right hev,
        eigenRecurrence_eq_zero_of_not_even
          (isEigenRecurrenceSeq_eigenCoeff isFrobeniusCoeffSeq_radialCoeff) hev,
        map_zero]
  have hbij : ∑ β ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun β ↦ Even ((n : ℤ) - β)),
        (((1 / (2 : ℂ) ^ n) *
            ((-1 : ℂ) ^ (((n : ℤ) - β).toNat / 2) /
              (((((n : ℤ) - β).toNat / 2).factorial : ℂ) *
                ((((n : ℤ) + β).toNat / 2).factorial : ℂ))))) •
          (levelEigProj (n - 2) β uKernelInv * qTensor) =
      ∑ m ∈ Finset.Icc (0 : ℕ) n,
        (((1 / (2 : ℂ) ^ n) *
            ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((n - m).factorial : ℂ))))) •
           (levelEigProj (n - 2) ((n : ℤ) - 2 * (m : ℤ)) uKernelInv * qTensor) := by
    refine Finset.sum_nbij' (fun β ↦ ((n : ℤ) - β).toNat / 2)
      (fun m ↦ (n : ℤ) - 2 * (m : ℤ))
      (fun β hβ ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hβ ⊢
        rcases hβ.2 with ⟨k, hk⟩; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨(m : ℤ), by omega⟩⟩)
      (fun β hβ ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
        rcases hβ.2 with ⟨k, hk⟩; omega)
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
      (fun β hβ ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
        rcases hβ.2 with ⟨k, hk⟩
        have hplus : ((n : ℤ) + β).toNat / 2 = n - ((n : ℤ) - β).toNat / 2 := by omega
        have hβeq : β = (n : ℤ) - 2 * (((n : ℤ) - β).toNat / 2 : ℕ) := by omega
        rw [hplus, ← hβeq])
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hbij, Finset.smul_sum]
  simp_rw [← mul_smul]
  have hsub : Finset.Icc (1 : ℕ) (n - 1) ⊆ Finset.Icc (0 : ℕ) n := fun m hm ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
      by have := (Finset.mem_Icc.mp hm).2; omega⟩
  symm
  refine Finset.sum_subset (M := ComplexTensorSeries) hsub fun m hm hnot ↦ ?_
  rw [Finset.mem_Icc] at hm hnot
  have hlt : ((n - 2 : ℕ) : ℤ) < |(n : ℤ) - 2 * (m : ℤ)| := by
    rw [lt_abs]; by_cases hm0 : m = 0
    · left; omega
    · right; omega
  rw [levelEigProj_eq_zero_of_lt_abs hlt, zero_mul, smul_zero]

/-- Unified piecewise formula for the leading homogeneous component $\rho_n[a_n]$ of the radial
expected signature for every $n \in \mathbb{N}$. -/
theorem homogeneousProj_radialCoeff_eq (n : ℕ) :
    ofRealSeries (WordSeries.homogeneousProj ℝ (Fin 2) n (radialCoeff n)) =
      if n = 0 then 1
      else if n = 1 then 0
      else (1 / (2 : ℂ) ^ n) •
        ∑ m ∈ Finset.Icc 1 (n - 1),
          ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * ((n - m).factorial : ℂ))) •
            (levelEigProj (n - 2) ((n : ℤ) - 2 * (m : ℤ)) uKernelInv * qTensor) := by
  rcases n with _ | _ | k
  · exact homogeneousProj_radialCoeff_zero_eq_one
  · exact homogeneousProj_radialCoeff_one_eq_zero
  · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
    exact homogeneousProj_radialCoeff_of_two_le (by omega)

/-- Polar polynomial expansion of the degree-$i$ tensor projection
$\rho_i[\Phi_{\mathbb{D}}(r\cos\theta, r\sin\theta)] =
\sum_{n=0}^i r^n \mathbf{R}(\theta)[\rho_i[a_n]]$. -/
theorem homogeneousProj_expectedSigDisc_polarPoint (r θ : ℝ) (i : ℕ) :
    WordSeries.homogeneousProj ℝ (Fin 2) i (expectedSigDisc (polarPoint r θ)) =
      ∑ n ∈ Finset.range (i + 1),
        (r ^ n) • rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) i (radialCoeff n)) := by
  rw [expectedSigDisc_polarPoint, rotSeries_def, tensorExtend_homogeneousProj,
    radialSig_eq_sum_radialCoeff, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, ← rotSeries_def]

/-- For every word $w$ of length $n$, the homogeneous polynomial degree-$n$ part of
`expectedSigDiscPoly w` at `polarPoint r θ` equals the leading radial term
$r^n \mathbf{R}(\theta)[\rho_n[a_n]]$. -/
theorem eval_homogeneousComponent_expectedSigDiscPoly_polarPoint (n : ℕ) (r θ : ℝ)
    {w : FreeMonoid (Fin 2)} (hw : w.toList.length = n) :
    MvPolynomial.eval (polarPoint r θ)
        (MvPolynomial.homogeneousComponent n (expectedSigDiscPoly w)) =
      r ^ n * WordSeries.coeff w
        (rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) n (radialCoeff n))) := by
  set P := expectedSigDiscPoly w
  have hsmul : ∀ t : ℝ, (polarPoint t θ : Fin 2 → ℝ) = t • (polarPoint 1 θ : Fin 2 → ℝ) :=
    fun t ↦ by ext i; fin_cases i <;> simp [polarPoint_def]
  have hdeg : P.totalDegree ≤ n := (totalDegree_expectedSigDiscPoly_le w).trans_eq hw
  have hP_sum : P = ∑ k ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent k P := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hnot ↦
      MvPolynomial.homogeneousComponent_eq_zero k P (by rw [Finset.mem_range] at hnot; omega)
  let p₁ : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k
      (MvPolynomial.eval (polarPoint 1 θ) (MvPolynomial.homogeneousComponent k P))
  let p₂ : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial k
      (WordSeries.coeff w (rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) n (radialCoeff k))))
  have hp : p₁ = p₂ :=
    Polynomial.eq_of_infinite_eval_eq p₁ p₂ ((Set.Ioo_infinite zero_lt_one).mono fun t _ ↦ by
      simp only [p₁, p₂, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      have hlhs : ∑ k ∈ Finset.range (n + 1),
          MvPolynomial.eval (polarPoint 1 θ) (MvPolynomial.homogeneousComponent k P) * t ^ k =
          WordSeries.coeff w (expectedSigDisc (polarPoint t θ)) := by
        rw [coeff_expectedSigDisc, show expectedSigDiscPoly w = P from rfl]
        conv_rhs => rw [hP_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsmul t, (MvPolynomial.homogeneousComponent_isHomogeneous k P).eval_smul, mul_comm]
      have hrhs : ∑ k ∈ Finset.range (n + 1),
          WordSeries.coeff w
            (rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) n (radialCoeff k))) * t ^ k =
          WordSeries.coeff w (expectedSigDisc (polarPoint t θ)) := by
        have hproj := congrArg (WordSeries.coeff w)
          (homogeneousProj_expectedSigDisc_polarPoint t θ n)
        rw [WordSeries.coeff_homogeneousProj, ite_eq_left hw, coeff_sum_finset_r] at hproj
        rw [hproj]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [WordSeries.coeff_smul, smul_eq_mul, mul_comm]
      exact hlhs.trans hrhs.symm)
  have hcoeff : MvPolynomial.eval (polarPoint 1 θ) (MvPolynomial.homogeneousComponent n P) =
      WordSeries.coeff w
        (rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) n (radialCoeff n))) := by
    have hcn := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hp
    have hsum : ∀ c : ℕ → ℝ,
        (∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (c k)).coeff n = c n := fun c ↦ by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [Polynomial.coeff_monomial, hkn.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    simpa only [p₁, p₂, hsum] using hcn
  rw [hsmul r, (MvPolynomial.homogeneousComponent_isHomogeneous n P).eval_smul, hcoeff]

/-! ### 2. Quartic Polynomial Leading Term Calculation -/

/-- Polar-coordinate expression for the degree-$4$ polynomial component $E_{4,4}$ in
$\rho_4[\Phi_{\mathbb{D}}(r\cos\theta, r\sin\theta)]$. -/
def exampleE44Polar (r θ : ℝ) : RealTensorSeries :=
  (r ^ 4) • rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) 4 (radialCoeff 4))

/-- Cartesian-coordinate closed form of the quartic leading component $E_{4,4}(z)$:
$\frac{z_1^2 + z_2^2}{192}[-7(z_1 e_1 + z_2 e_2)^{\otimes 2} + (-z_2 e_1 + z_1 e_2)^{\otimes 2}]
\otimes [e_1^{\otimes 2} + e_2^{\otimes 2}]$. -/
def exampleE44Cartesian (z : EuclideanSpace ℝ (Fin 2)) : RealTensorSeries :=
  ((z 0 ^ 2 + z 1 ^ 2) / 192) •
    (((-7 : ℝ) • ((z 0 • e1R + z 1 • e2R) ^ 2) +
        (((-z 1) • e1R + z 0 • e2R) ^ 2)) * isoTensorR)

theorem exampleE44Polar_def (r θ : ℝ) :
    exampleE44Polar r θ =
      (r ^ 4) • rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) 4 (radialCoeff 4)) := rfl

theorem exampleE44Cartesian_def (z : EuclideanSpace ℝ (Fin 2)) :
    exampleE44Cartesian z =
      ((z 0 ^ 2 + z 1 ^ 2) / 192) •
        (((-7 : ℝ) • ((z 0 • e1R + z 1 • e2R) ^ 2) +
            (((-z 1) • e1R + z 0 • e2R) ^ 2)) * isoTensorR) := rfl

private lemma homogeneousProj_two_uKernelInv :
    WordSeries.homogeneousProj ℂ (Fin 2) 2 uKernelInv =
      (Complex.I • v1) ^ 2 - qTensor + (Complex.I • v2) ^ 2 := by
  let x : ComplexTensorSeries := Complex.I • (v1 + v2) + qTensor
  have hx1 : (1 : ComplexTensorSeries) - uKernel = x := by rw [uKernel_def]; dsimp only [x]; abel
  have hdeg2 : WordSeries.homogeneousProj ℂ (Fin 2) 2 uKernelInv =
      qTensor - (v1 + v2) ^ 2 := by
    ext w; rw [WordSeries.coeff_homogeneousProj, coeff_sub_c]
    by_cases hw : w.toList.length = 2
    · rw [ite_eq_left hw, uKernelInv_def, hx1, coeff_oneSubInv, hw]
      have hIcc : Finset.range 3 = {0, 1, 2} := by decide
      rw [hIcc]
      simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton,
        or_self, not_false_eq_true, Finset.sum_insert, OfNat.one_ne_ofNat, Finset.sum_singleton,
        pow_zero, pow_one, sq]
      have hc1 : WordSeries.coeff w (1 : ComplexTensorSeries) = 0 := by
        rw [WordSeries.coeff_one, ite_eq_right (fun h ↦ by subst h; simp at hw)]
      have hcx : WordSeries.coeff w x = WordSeries.coeff w qTensor := by
        dsimp only [x]
        rw [WordSeries.coeff_add, WordSeries.coeff_smul, WordSeries.coeff_add,
          coeff_v1_eq_zero_of_len_ne_one (by omega), coeff_v2_eq_zero_of_len_ne_one (by omega)]
        simp
      have hcxx : WordSeries.coeff w (x * x) = -WordSeries.coeff w ((v1 + v2) * (v1 + v2)) := by
        dsimp only [x]
        rw [add_mul, mul_add, mul_add, WordSeries.coeff_add, WordSeries.coeff_add,
          WordSeries.coeff_add]
        have hlen3 : ∀ a b : ComplexTensorSeries,
            (∀ u, u.toList.length ≠ 1 → WordSeries.coeff u a = 0) →
            (∀ u, u.toList.length ≠ 2 → WordSeries.coeff u b = 0) →
            WordSeries.coeff w (a * b) = 0 ∧ WordSeries.coeff w (b * a) = 0 := fun a b ha hb ↦ by
          refine ⟨?_, ?_⟩
          · rw [WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
              (Finset.mem_mulAntidiagonal.mp hp)
            simp only [FreeMonoid.toList_mul, List.length_append] at hlen
            by_cases hp1 : p.1.toList.length = 1
            · rw [hb p.2 (by omega), mul_zero]
            · rw [ha p.1 hp1, zero_mul]
          · rw [WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
              (Finset.mem_mulAntidiagonal.mp hp)
            simp only [FreeMonoid.toList_mul, List.length_append] at hlen
            by_cases hp2 : p.2.toList.length = 1
            · rw [hb p.1 (by omega), zero_mul]
            · rw [ha p.2 hp2, mul_zero]
        have h12 : ∀ u, u.toList.length ≠ 1 → WordSeries.coeff u (Complex.I • (v1 + v2)) = 0 :=
          fun u hu ↦ by
            rw [WordSeries.coeff_smul, WordSeries.coeff_add, coeff_v1_eq_zero_of_len_ne_one hu,
              coeff_v2_eq_zero_of_len_ne_one hu]; simp
        have hmixed := hlen3 (Complex.I • (v1 + v2)) qTensor h12
          (fun u hu ↦ coeff_qTensor_eq_zero_of_len_ne_two hu)
        have hqq : WordSeries.coeff w (qTensor * qTensor) = 0 := by
          rw [WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
            (Finset.mem_mulAntidiagonal.mp hp)
          simp only [FreeMonoid.toList_mul, List.length_append] at hlen
          by_cases hp1 : p.1.toList.length = 2
          · rw [coeff_qTensor_eq_zero_of_len_ne_two (show p.2.toList.length ≠ 2 by omega),
              mul_zero]
          · rw [coeff_qTensor_eq_zero_of_len_ne_two hp1, zero_mul]
        rw [hmixed.1, hmixed.2, hqq, add_zero, add_zero, add_zero, smul_mul_assoc, mul_smul_comm,
          smul_smul, WordSeries.coeff_smul, smul_eq_mul]
        linear_combination WordSeries.coeff w ((v1 + v2) * (v1 + v2)) * Complex.I_sq
      rw [hc1, hcx, hcxx]; ring
    · rw [ite_eq_right hw, coeff_qTensor_eq_zero_of_len_ne_two hw, zero_sub, sq,
        WordSeries.coeff_mul]
      have h0 : ∑ p ∈ Finset.mulAntidiagonal w,
          WordSeries.coeff p.1 (v1 + v2) * WordSeries.coeff p.2 (v1 + v2) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlen := congrArg (fun u : FreeMonoid (Fin 2) ↦ u.toList.length)
          (Finset.mem_mulAntidiagonal.mp hp)
        simp only [FreeMonoid.toList_mul, List.length_append] at hlen
        by_cases hp1 : p.1.toList.length = 1
        · rw [WordSeries.coeff_add, WordSeries.coeff_add,
            coeff_v1_eq_zero_of_len_ne_one (show p.2.toList.length ≠ 1 by omega),
            coeff_v2_eq_zero_of_len_ne_one (show p.2.toList.length ≠ 1 by omega),
            add_zero, mul_zero]
        · rw [WordSeries.coeff_add, coeff_v1_eq_zero_of_len_ne_one hp1,
            coeff_v2_eq_zero_of_len_ne_one hp1, add_zero, zero_mul]
      rw [h0, neg_zero]
  rw [hdeg2, qTensor_def, sq, sq, sq, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, add_mul]
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  rw [hI2, neg_one_smul, neg_one_smul]
  ext u
  simp only [coeff_sub_c, WordSeries.coeff_add, WordSeries.coeff_neg, WordSeries.coeff_smul,
    smul_eq_mul]
  ring

/-- Spectral evaluations of $\rho_2^{4 - 2m}[u^{-1}]$ for $m = 1, 2, 3$:
$(\mathrm{i}v_1)^2$ for $m = 1$, $-q$ for $m = 2$, and $(\mathrm{i}v_2)^2$ for $m = 3$. -/
theorem levelEigProj_two_uKernelInv_eq :
    levelEigProj 2 2 uKernelInv = (Complex.I • v1) ^ 2 ∧
      levelEigProj 2 0 uKernelInv = -qTensor ∧
      levelEigProj 2 (-2) uKernelInv = (Complex.I • v2) ^ 2 := by
  have hcomm : ∀ β : ℤ, levelEigProj 2 β uKernelInv =
      eigProj β (WordSeries.homogeneousProj ℂ (Fin 2) 2 uKernelInv) := fun β ↦ by
    rw [levelEigProj_def, ← levelEigProj_comm, levelEigProj_def]
  have hv1sq : eigProj 2 ((Complex.I • v1) ^ 2) = (Complex.I • v1) ^ 2 := by
    rw [sq, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, eigProj_v1_mul,
      ← mul_one v1, eigProj_v1_mul]
    have h0 : eigProj (2 - 1 - 1) (1 : ComplexTensorSeries) = 1 := by
      rw [show (2 - 1 - 1 : ℤ) = 0 by norm_num, eigProj_one, ite_eq_left rfl]
    rw [h0, mul_one]
  have hv2sq : eigProj (-2) ((Complex.I • v2) ^ 2) = (Complex.I • v2) ^ 2 := by
    rw [sq, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, eigProj_v2_mul,
      ← mul_one v2, eigProj_v2_mul]
    have h0 : eigProj (-2 + 1 + 1) (1 : ComplexTensorSeries) = 1 := by
      rw [show (-2 + 1 + 1 : ℤ) = 0 by norm_num, eigProj_one, ite_eq_left rfl]
    rw [h0, mul_one]
  have hq0 : eigProj 0 qTensor = qTensor := by
    have h1 : eigProj 0 (1 : ComplexTensorSeries) = 1 := by simp
    simpa [mul_one, h1] using eigProj_qTensor_mul 0 (1 : ComplexTensorSeries)
  have horth : ∀ {α β : ℤ}, α ≠ β → ∀ {x : ComplexTensorSeries},
      eigProj β x = x → eigProj α x = 0 := fun {α β} hne {x} hx ↦ by
    calc eigProj α x = eigProj α (eigProj β x) := by rw [hx]
      _ = 0 := by rw [eigProj_eigProj, ite_eq_right hne]
  simp only [hcomm, homogeneousProj_two_uKernelInv, map_add, map_sub, hv1sq, hv2sq, hq0]
  rw [horth (α := 2) (β := 0) (by omega) hq0,
    horth (α := 2) (β := -2) (by omega) (x := (Complex.I • v2) ^ 2) hv2sq,
    horth (α := 0) (β := 2) (by omega) (x := (Complex.I • v1) ^ 2) hv1sq,
    horth (α := 0) (β := -2) (by omega) (x := (Complex.I • v2) ^ 2) hv2sq,
    horth (α := -2) (β := 2) (by omega) (x := (Complex.I • v1) ^ 2) hv1sq,
    horth (α := -2) (β := 0) (by omega) hq0]
  simp

/-- Polar closed form of $E_{4,4}(r\cos\theta, r\sin\theta)$:
$E_{4,4}(r\cos\theta, r\sin\theta) = \frac{r^4}{2^4} \mathbf{R}(\theta)\left[
\left(-\frac{7}{12} e_1^{\otimes 2} + \frac{1}{12} e_2^{\otimes 2}\right) \otimes
(e_1^{\otimes 2} + e_2^{\otimes 2})\right]$. -/
theorem exampleE44Polar_eq (r θ : ℝ) :
    exampleE44Polar r θ =
      (r ^ 4 / 2 ^ 4) •
        rotSeries θ
          (((-(7 : ℝ) / 12) • (e1R ^ 2) + ((1 : ℝ) / 12) • (e2R ^ 2)) * isoTensorR) := by
  have hrad4 : WordSeries.homogeneousProj ℝ (Fin 2) 4 (radialCoeff 4) =
      ((1 : ℝ) / 2 ^ 4) •
        (((-(7 : ℝ) / 12) • (e1R ^ 2) + ((1 : ℝ) / 12) • (e2R ^ 2)) * isoTensorR) := by
    apply ofRealSeries_injective
    rw [homogeneousProj_radialCoeff_of_two_le (by omega)]
    have hIcc : Finset.Icc 1 3 = insert 1 (insert 2 ({3} : Finset ℕ)) := by decide
    rw [show (4 - 1 : ℕ) = 3 from rfl, hIcc, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    obtain ⟨hm1, hm2, hm3⟩ := levelEigProj_two_uKernelInv_eq
    norm_num at hm1 hm2 hm3 ⊢
    rw [hm1, hm2, hm3]
    have hv1_eq : Complex.I • v1 = -e1C + Complex.I • e2C := by
      rw [v1_def, smul_add, smul_smul, ← sq, Complex.I_sq, neg_one_smul]
    have hv2_eq : Complex.I • v2 = e1C + Complex.I • e2C := by
      rw [v2_def, smul_add, smul_smul, mul_neg, ← sq, Complex.I_sq, neg_neg, one_smul]
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    rw [hv1_eq, hv2_eq, ← isoTensorC_eq_qTensor, isoTensorC_def,
      ofRealSeries_smul, map_mul, map_add, map_neg,
      ofRealSeries_smul, ofRealSeries_smul,
      map_pow, map_pow, ofRealSeries_e1R, ofRealSeries_e2R, ofRealSeries_isoTensorR,
      isoTensorC_def]
    have hsq1 : (-e1C + Complex.I • e2C) ^ 2 =
        e1C ^ 2 - Complex.I • (e1C * e2C + e2C * e1C) - e2C ^ 2 := by
      rw [sq, sq, sq, neg_add_eq_sub, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_smul, hI2, neg_one_smul]
      ext u; simp only [coeff_sub_c, WordSeries.coeff_add, WordSeries.coeff_neg,
        WordSeries.coeff_smul, smul_eq_mul]; ring
    have hsq2 : (e1C + Complex.I • e2C) ^ 2 =
        e1C ^ 2 + Complex.I • (e1C * e2C + e2C * e1C) - e2C ^ 2 := by
      rw [sq, sq, sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_smul, hI2, neg_one_smul]
      ext u; simp only [coeff_sub_c, WordSeries.coeff_add, WordSeries.coeff_neg,
        WordSeries.coeff_smul, smul_eq_mul]; ring
    rw [hsq1, hsq2]
    simp only [sq, sub_mul, add_mul, smul_mul_assoc, neg_mul]
    ext u
    simp only [coeff_sub_c, WordSeries.coeff_add, WordSeries.coeff_neg,
      WordSeries.coeff_smul, smul_eq_mul]
    push_cast; norm_num; ring
  rw [exampleE44Polar_def, hrad4, map_smul, smul_smul]; ring_nf

/-- Equivalence of the polar and Cartesian quartic expressions at
$z = (r\cos\theta, r\sin\theta)^T$:
`exampleE44Polar r θ = exampleE44Cartesian (polarPoint r θ)`. -/
theorem exampleE44Polar_eq_cartesian (r θ : ℝ) :
    exampleE44Polar r θ = exampleE44Cartesian (polarPoint r θ) := by
  rw [exampleE44Polar_eq, exampleE44Cartesian_def, map_mul, map_add, map_smul, map_smul,
    map_pow, map_pow, rotSeries_e1R, rotSeries_e2R, rotSeries_isoTensorR,
    polarPoint_apply_zero, polarPoint_apply_one]
  have hr2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  have h1 : (r * Real.cos θ) • e1R + (r * Real.sin θ) • e2R =
      r • (Real.cos θ • e1R + Real.sin θ • e2R) := by
    rw [smul_add, smul_smul, smul_smul]
  have h2 : (-(r * Real.sin θ)) • e1R + (r * Real.cos θ) • e2R =
      r • ((-Real.sin θ) • e1R + Real.cos θ • e2R) := by
    rw [smul_add, smul_smul, smul_smul]; congr 1; congr 1; ring
  rw [hr2, h1, h2]
  set A : RealTensorSeries := Real.cos θ • e1R + Real.sin θ • e2R
  set B : RealTensorSeries := (-Real.sin θ) • e1R + Real.cos θ • e2R
  have hAr : (r • A) ^ 2 = (r ^ 2) • (A ^ 2) := by
    rw [sq, sq, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; exact (sq A).symm
  have hBr : (r • B) ^ 2 = (r ^ 2) • (B ^ 2) := by
    rw [sq, sq, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; exact (sq B).symm
  rw [hAr, hBr]
  have hcomb1 : (-(7 : ℝ) / 12) • (A ^ 2) + ((1 : ℝ) / 12) • (B ^ 2) =
      ((1 : ℝ) / 12) • ((-7 : ℝ) • (A ^ 2) + B ^ 2) := by
    ext u; simp only [WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul]; ring
  have hcomb2 : (-7 : ℝ) • ((r ^ 2) • (A ^ 2)) + (r ^ 2) • (B ^ 2) =
      (r ^ 2) • ((-7 : ℝ) • (A ^ 2) + B ^ 2) := by
    ext u; simp only [WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul]; ring
  rw [hcomb1, hcomb2, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
  congr 1; ring

/-- Polar decomposition of $\rho_4[\Phi_{\mathbb{D}}(r\cos\theta, r\sin\theta)]$, isolating
`exampleE44Polar r θ = exampleE44Cartesian (polarPoint r θ)` as its exact $n = 4$ ($r^4$)
summand. -/
theorem homogeneousProj_four_expectedSigDisc_polarPoint (r θ : ℝ) :
    WordSeries.homogeneousProj ℝ (Fin 2) 4 (expectedSigDisc (polarPoint r θ)) =
      (∑ n ∈ Finset.range 4,
          (r ^ n) • rotSeries θ (WordSeries.homogeneousProj ℝ (Fin 2) 4 (radialCoeff n))) +
        exampleE44Polar r θ := by
  rw [homogeneousProj_expectedSigDisc_polarPoint r θ 4, Finset.sum_range_succ,
    exampleE44Polar_def]

/-- For every $z \in \mathbb{R}^2$ and every word $w$ of length $4$, the $w$-coordinate of
`exampleE44Cartesian z` equals the homogeneous polynomial degree-$4$ component of
`expectedSigDiscPoly w` evaluated at $z$. -/
theorem coeff_exampleE44Cartesian_eq_homogeneousComponent (z : EuclideanSpace ℝ (Fin 2))
    {w : FreeMonoid (Fin 2)} (hw : w.toList.length = 4) :
    WordSeries.coeff w (exampleE44Cartesian z) =
      MvPolynomial.eval z (MvPolynomial.homogeneousComponent 4 (expectedSigDiscPoly w)) := by
  obtain ⟨r, _, θ, rfl, _⟩ := exists_polarPoint z
  rw [← exampleE44Polar_eq_cartesian, exampleE44Polar_def, WordSeries.coeff_smul, smul_eq_mul,
    eval_homogeneousComponent_expectedSigDiscPoly_polarPoint 4 r θ hw]

/-- Tensor-series form of `coeff_exampleE44Cartesian_eq_homogeneousComponent`:
`exampleE44Cartesian z` is identically the level-$4$ tensor projection of the homogeneous
polynomial degree-$4$ part of `expectedSigDisc z`. -/
theorem exampleE44Cartesian_eq_homogeneousComponent_series (z : EuclideanSpace ℝ (Fin 2)) :
    exampleE44Cartesian z =
      WordSeries.homogeneousProj ℝ (Fin 2) 4
        (WordSeries.mk fun w ↦
          MvPolynomial.eval z (MvPolynomial.homogeneousComponent 4 (expectedSigDiscPoly w))) := by
  obtain ⟨r, _, θ, rfl, _⟩ := exists_polarPoint z
  ext w
  rw [WordSeries.coeff_homogeneousProj]
  by_cases hw : w.toList.length = 4
  · rw [ite_eq_left hw, WordSeries.coeff_mk,
      coeff_exampleE44Cartesian_eq_homogeneousComponent (polarPoint r θ) hw]
  · rw [ite_eq_right hw, ← exampleE44Polar_eq_cartesian, exampleE44Polar_def,
      WordSeries.coeff_smul, rotSeries_def, ← tensorExtend_homogeneousProj,
      WordSeries.coeff_homogeneousProj, ite_eq_right hw, smul_zero]

end Papers.arxiv_2311_03279
