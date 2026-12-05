module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraSolverCore
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Dimensional Case 2b Completeness for the Clamped Lenstra ILP Solver

This module proves the full-dimensional branching completeness theorem `expandCase2b_complete`
(max-volume simplex sandwich, LLL reduction, Babai nearest-plane rounding, and unimodular flatness
slicing).
-/

namespace Papers.arxiv_2312_01804

open Matrix

public section

/-! ### Standalone Exponent Dominance Lemmas -/

private lemma eDiff_le_bitStep {p : ℕ} (hp : 2 ≤ p) : 2 * p * eV p + 1 ≤ bitStep p := by
  have h1 : 2 * p * eV p ≤ eDiff p := by
    rw [eDiff_eq]; nlinarith
  have h2 : eDiff p ≤ eH p := by
    rw [eH_eq]
    have ha : eDiff p ≤ p * eDiff p := Nat.le_mul_of_pos_left _ (by omega)
    have hb : p * p + p * eDiff p ≤ (p * p + p * eDiff p) * (p + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
    omega
  have h3 : eH p ≤ eCase2a p := by
    rw [eCase2a_eq]
    have : eH p + 1 ≤ (p + 1) * (eH p + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
    omega
  rw [bitStep_eq]; omega

private lemma eNull_le_bitStep {p : ℕ} : p * p + p * eDiff p + 1 ≤ bitStep p := by
  have h1 : p * p + p * eDiff p ≤ eH p := by
    rw [eH_eq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
  have h2 : eH p ≤ eCase2a p := by
    rw [eCase2a_eq]
    have : eH p + 1 ≤ (p + 1) * (eH p + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
    omega
  rw [bitStep_eq]; omega

private lemma eInvA_le_bitStep {p : ℕ} (hp : 2 ≤ p) : p * p + 2 * p * eA p + 1 ≤ bitStep p := by
  have h1 : p * p + 2 * p * eA p ≤ eDL p := by
    simp only [eDL_eq, eT_eq, eB_eq]
    have h2 : p * p + (p + 1) * eA p ≤ 2 * p + (p * p + (p + 1) * eA p) + eA p + eV p := by omega
    have h3 : 2 ≤ p * p + p := by nlinarith
    have h4 : 2 * (p * p + (p + 1) * eA p) ≤ (p * p + p) *
        (2 * p + (p * p + (p + 1) * eA p) + eA p + eV p) := Nat.mul_le_mul h3 h2
    nlinarith
  have h2 : eDL p ≤ eS p := by rw [eS_eq]; omega
  have h3 : eS p ≤ eQ p := by rw [eQ_eq]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  have h4 : eQ p ≤ eNP p := by rw [eNP_eq]; omega
  rw [bitStep_eq]; omega

private lemma eDL_le_bitStep {p : ℕ} (hp : 2 ≤ p) : eDL p + 1 ≤ bitStep p := by
  have h2 : eDL p ≤ eS p := by rw [eS_eq]; omega
  have h3 : eS p ≤ eQ p := by rw [eQ_eq]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  have h4 : eQ p ≤ eNP p := by rw [eNP_eq]; omega
  rw [bitStep_eq]; omega

private lemma substituteSlice_row_len (sys : IntLinearSystem) (U : List (List ℤ)) (z : ℤ)
    {r : List ℤ × ℤ} (hr : r ∈ (substituteSlice sys U z).rows) :
    r.1.length = sys.numVars - 1 := by
  rw [substituteSlice_eq] at hr; dsimp only at hr
  simp only [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

private lemma eS_le_bitStep {p : ℕ} (hp : 2 ≤ p) : eS p + 1 ≤ bitStep p := by
  have h3 : eS p ≤ eQ p := by rw [eQ_eq]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  have h4 : eQ p ≤ eNP p := by rw [eNP_eq]; omega
  rw [bitStep_eq]; omega

/-! ### Case 2b Far-Branch Helper (Unimodular Inversion and Flatness Slicing) -/

private theorem expandCase2b_far_complete {maxBits budget maxRows maxVars : ℕ}
    {cur : IntLinearSystem} (hb : IsBoundedLP cur) (hp2 : 2 ≤ cur.numVars)
    (hvars : cur.numVars ≤ maxVars) (hrows : cur.rows.length ≤ maxRows)
    (hdesc : descMult cur.numVars * maxSysBits cur ≤ maxBits)
    (hbf : branchFactor cur.numVars ≤ budget) (hexp : 2 ^ cur.numVars ≤ budget)
    {A_simp B_mat : List (List ℚ)} {L_rows B_red : List (List ℤ)}
    {bary : List ℚ} {t_Z y_Z : List ℤ} {D_L D_A Q₀ : ℕ}
    {v_R : Fin (cur.numVars + 1) → Fin cur.numVars → ℝ}
    {U_int W_int : Matrix (Fin cur.numVars) (Fin cur.numVars) ℤ}
    (hDL1 : 1 ≤ D_L) (hDA1 : 1 ≤ D_A)
    (hQ0_le : Q₀ ≤ (2 ^ maxSysBits cur) ^ eQ cur.numVars)
    (hBred_red : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4 : ℝ)
      (listRealRows cur.numVars B_red))
    (hBred_li : LinearIndependent ℝ (listRealRows cur.numVars B_red))
    (hBred_norm : ∀ k : Fin cur.numVars,
      ‖listRealRows cur.numVars B_red k‖ ^ 2 ≤ (cur.numVars : ℝ) * (Q₀ : ℝ))
    (hBL : intMatOfList cur.numVars cur.numVars B_red =
      U_int * intMatOfList cur.numVars cur.numVars L_rows)
    (hLB : intMatOfList cur.numVars cur.numVars L_rows =
      W_int * intMatOfList cur.numVars cur.numVars B_red)
    (hUW_int : U_int * W_int = 1) (hWU_int : W_int * U_int = 1)
    (hL_eq_Q : ∀ j r : Fin cur.numVars,
      ((intMatOfList cur.numVars cur.numVars L_rows j r : ℤ) : ℚ) =
        (D_L : ℚ) * ratMatOfList cur.numVars cur.numVars B_mat r j)
    (hAB_Q : ratMatOfList cur.numVars cur.numVars A_simp *
      ratMatOfList cur.numVars cur.numVars B_mat = 1)
    (hA_bound : ∀ r c : Fin cur.numVars, ∃ z : ℤ,
      z.natAbs ≤ (2 ^ maxSysBits cur) ^ eA cur.numVars ∧
      (D_A : ℚ) * ratMatOfList cur.numVars cur.numVars A_simp r c = (z : ℚ))
    (hbary_abs : ∀ j : Fin cur.numVars,
      |(ratVecOfList cur.numVars bary j : ℝ)| ≤
        (((2 ^ maxSysBits cur) ^ eV cur.numVars : ℕ) : ℝ))
    (htZ_euc : listIntToEuc cur.numVars t_Z = WithLp.toLp 2 ((D_L : ℝ) •
      ((Rat.castHom ℝ).mapMatrix (ratMatOfList cur.numVars cur.numVars B_mat)).mulVec
        (fun r => (ratVecOfList cur.numVars bary r : ℝ))))
    (hdiff_B : ∀ x : Fin cur.numVars → ℝ,
      ((Rat.castHom ℝ).mapMatrix (ratMatOfList cur.numVars cur.numVars B_mat)).mulVec x -
      ((Rat.castHom ℝ).mapMatrix (ratMatOfList cur.numVars cur.numVars B_mat)).mulVec
        (fun r => (ratVecOfList cur.numVars bary r : ℝ)) =
      (simplexMatrix v_R)⁻¹.mulVec (x - v_R 0) -
        fun _ : Fin cur.numVars => (1 : ℝ) / ((cur.numVars + 1 : ℕ) : ℝ))
    (houter_dist : ∀ x : Fin cur.numVars → ℝ, InPolyhedron cur x →
      ‖WithLp.toLp 2 ((simplexMatrix v_R)⁻¹.mulVec (x - v_R 0)) -
        WithLp.toLp 2 (fun _ : Fin cur.numVars => (1 : ℝ) / ((cur.numVars + 1 : ℕ) : ℝ))‖ ≤
        2 * (cur.numVars : ℝ))
    (hy_np : Cslib.Algorithms.LatticeReduction.IsNearestPlane (listRealRows cur.numVars B_red)
      (listIntToEuc cur.numVars t_Z) (listIntToEuc cur.numVars y_Z))
    (hfar : (D_L : ℝ) / ((cur.numVars * (cur.numVars + 1) : ℕ) : ℝ) ≤
      ‖listIntToEuc cur.numVars y_Z - listIntToEuc cur.numVars t_Z‖) :
    let p := cur.numVars
    let U_cols_Q := (List.range p).map fun k =>
      (ratMatMulVec p A_simp ((List.range p).map fun r =>
        ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
    let U_Q := (List.range p).map fun r =>
      (List.range p).map fun k => (U_cols_Q.getD k []).getD r 0
    let U_Z := U_Q.map fun row => row.map Rat.num
    let res : Bool × List IntLinearSystem :=
      match ratInv maxBits p U_Q with
      | none => (false, [])
      | some Uinv_Q =>
        let ct_last := (List.range p).foldl (fun acc j =>
          acc + (Uinv_Q.getD (p - 1) []).getD j 0 * bary.getD j 0) 0
        let expCap := min p (budget.size + 1)
        let W := min budget (p * p * (p + 1) * 2 ^ expCap)
        let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
        let numSlices := 2 * W + 2
        let children := ((List.range numSlices).map fun s =>
          substituteSlice cur U_Z (lo + (s : ℤ))).filter
            (sysSizeOk maxBits maxRows maxVars)
        (false, children)
    res.2.length ≤ branchFactor p ∧
    (∀ c ∈ res.2, c.numVars = p - 1 ∧ c.rows.length = cur.rows.length ∧
      (∀ r ∈ c.rows, r.1.length ≤ maxVars) ∧ IsBoundedLP c ∧
      descMult c.numVars * maxSysBits c ≤ maxBits) ∧
    (ILPFeasible cur → res.1 = true ∨ ∃ c ∈ res.2, ILPFeasible c) := by
  let p := cur.numVars
  let B := maxSysBits cur
  let H := 2 ^ B
  have hB1 : 1 ≤ B := one_le_maxSysBits cur
  have h2H : 2 ≤ H := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hB1)
  have hH1 : 1 ≤ H := by omega
  have hH_mono : ∀ {a b}, a ≤ b → H ^ a ≤ H ^ b := fun h => Nat.pow_le_pow_right hH1 h
  have hp_H : p ≤ H ^ p := le_trans (nat_le_two_pow_self p) (Nat.pow_le_pow_left h2H p)
  have hp1_H : p + 1 ≤ H ^ p := le_trans (succ_le_two_pow hp2) (Nat.pow_le_pow_left h2H p)
  have h3_H : 3 ≤ H ^ 2 := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left h2H 2)
  have hfac_H : p.factorial ≤ H ^ (p * p) :=
    le_trans (factorial_le_two_pow_sq p) (Nat.pow_le_pow_left h2H (p * p))
  have hdesc_eq : descMult p = bitStep p * descMult (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this, descMult_succ, ← this]
  have hstep_B : bitStep p * B ≤ maxBits := by
    calc bitStep p * B ≤ bitStep p * descMult (p - 1) * B :=
          Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ (one_le_descMult (p - 1)))
      _ = descMult p * B := by rw [← hdesc_eq]
      _ ≤ maxBits := hdesc
  have hbits_H : ∀ {n e : ℕ}, n ≤ H ^ e → e + 1 ≤ bitStep p → n.size ≤ maxBits := fun hn he =>
    le_trans (size_le_mul_of_le_pow hB1 hn) (le_trans (Nat.mul_le_mul_right B he) hstep_B)
  let B_mat_R : Matrix (Fin p) (Fin p) ℝ := (Rat.castHom ℝ).mapMatrix (ratMatOfList p p B_mat)
  let bary_R : Fin p → ℝ := fun r => (ratVecOfList p bary r : ℝ)
  let U_cols_Q := (List.range p).map fun k =>
    (ratMatMulVec p A_simp ((List.range p).map fun r =>
      ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
  let U_Q := (List.range p).map fun r =>
    (List.range p).map fun k => (U_cols_Q.getD k []).getD r 0
  let U_Z := U_Q.map fun row => row.map Rat.num
  have hUQ_eq : ratMatOfList p p U_Q = (Int.castRingHom ℚ).mapMatrix U_intᵀ := by
    ext r k
    have h1 : ratMatOfList p p U_Q r k = (U_cols_Q.getD k.val []).getD r.val 0 := by
      simp only [ratMatOfList_apply, U_Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range, r.isLt, k.isLt, Option.map_some, Option.getD_some]
    have h2 : (U_cols_Q.getD k.val []).getD r.val 0 =
        ((ratMatOfList p p A_simp).mulVec
          (fun m : Fin p => ((B_red.getD k.val []).getD m.val 0 : ℚ))) r / (D_L : ℚ) := by
      have hk_col : U_cols_Q.getD k.val [] =
          (ratMatMulVec p A_simp ((List.range p).map fun m =>
            ((B_red.getD k.val []).getD m 0 : ℚ))).map fun q => q / (D_L : ℚ) := by
        dsimp only [U_cols_Q]
        rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_map, List.getElem_range]
      rw [hk_col]
      have hlen : (ratMatMulVec p A_simp ((List.range p).map fun m =>
          ((B_red.getD k.val []).getD m 0 : ℚ))).length = p := length_ratMatMulVec _ _ _
      have hr_lt : r.val < (ratMatMulVec p A_simp ((List.range p).map fun m =>
          ((B_red.getD k.val []).getD m 0 : ℚ))).length := by rw [hlen]; exact r.isLt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr_lt), List.getElem_map]
      have hm := congrFun (ratVecOfList_ratMatMulVec p A_simp
        ((List.range p).map fun m => ((B_red.getD k.val []).getD m 0 : ℚ))) r
      rw [ratVecOfList_apply] at hm
      rw [List.getD_eq_getElem _ _ hr_lt] at hm
      rw [hm]
      congr 1; congr 1
      funext m
      rw [ratVecOfList_apply]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact m.isLt),
        List.getElem_map, List.getElem_range]
    rw [h1, h2]
    have hBk : (fun m : Fin p => ((B_red.getD k.val []).getD m.val 0 : ℚ)) =
        (D_L : ℚ) • (ratMatOfList p p B_mat).mulVec (fun j => (U_int k j : ℚ)) := by
      funext m
      have hkm := congrFun (congrFun hBL k) m
      simp only [intMatOfList_apply, Matrix.mul_apply] at hkm
      have hq := congrArg (Int.cast : ℤ → ℚ) hkm
      push_cast at hq
      rw [hq]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlj := hL_eq_Q j m
      simp only [intMatOfList_apply] at hlj
      rw [hlj]; ring
    rw [hBk, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB_Q, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
    have hDL_ne : (D_L : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDL1
    rw [mul_div_cancel_left₀ _ hDL_ne]
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply]
  have hUZ_eq : intMatOfList p p U_Z = U_intᵀ := by
    ext r k
    have h1 : intMatOfList p p U_Z r k = (ratMatOfList p p U_Q r k).num := by
      simp only [intMatOfList_apply, U_Z, ratMatOfList_apply, U_Q, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range, r.isLt, k.isLt, Option.map_some, Option.getD_some]
    rw [h1, hUQ_eq]
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply]
  have hU_entry_le : ∀ r k : Fin p, (U_intᵀ r k).natAbs ≤ H ^ eU p := fun r k => by
    have hreal : ((U_intᵀ r k : ℤ) : ℝ) =
        (∑ m : Fin p, (ratMatOfList p p A_simp r m : ℝ) *
          ((B_red.getD k.val []).getD m.val 0 : ℝ)) / (D_L : ℝ) := by
      have hq : ((U_intᵀ r k : ℤ) : ℚ) =
          (∑ m : Fin p, ratMatOfList p p A_simp r m *
            ((B_red.getD k.val []).getD m.val 0 : ℚ)) / (D_L : ℚ) := by
        have h1 := congrFun (congrFun hUQ_eq r) k
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at h1
        rw [← h1]
        have h2 : ratMatOfList p p U_Q r k = (U_cols_Q.getD k.val []).getD r.val 0 := by
          simp only [ratMatOfList_apply, U_Q, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range, r.isLt, k.isLt, Option.map_some, Option.getD_some]
        rw [h2]
        have hk_col : U_cols_Q.getD k.val [] =
            (ratMatMulVec p A_simp ((List.range p).map fun m =>
              ((B_red.getD k.val []).getD m 0 : ℚ))).map fun q => q / (D_L : ℚ) := by
          dsimp only [U_cols_Q]
          rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_map, List.getElem_range]
        rw [hk_col]
        have hlen : (ratMatMulVec p A_simp ((List.range p).map fun m =>
            ((B_red.getD k.val []).getD m 0 : ℚ))).length = p := length_ratMatMulVec _ _ _
        have hr_lt : r.val < (ratMatMulVec p A_simp ((List.range p).map fun m =>
            ((B_red.getD k.val []).getD m 0 : ℚ))).length := by rw [hlen]; exact r.isLt
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr_lt), List.getElem_map]
        have hm := congrFun (ratVecOfList_ratMatMulVec p A_simp
          ((List.range p).map fun m => ((B_red.getD k.val []).getD m 0 : ℚ))) r
        rw [ratVecOfList_apply] at hm
        rw [List.getD_eq_getElem _ _ hr_lt] at hm
        rw [hm, Matrix.mulVec, dotProduct]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        rw [ratVecOfList_apply]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact m.isLt),
          List.getElem_map, List.getElem_range]
      exact_mod_cast hq
    have habs : ((U_intᵀ r k).natAbs : ℝ) ≤ ((H ^ eU p : ℕ) : ℝ) := by
      have ha : ((U_intᵀ r k).natAbs : ℝ) = |((U_intᵀ r k : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [ha, hreal, abs_div, abs_of_pos (by exact_mod_cast hDL1 : (0 : ℝ) < (D_L : ℝ))]
      have hDL_ge1 : (1 : ℝ) ≤ (D_L : ℝ) := by exact_mod_cast hDL1
      refine le_trans (div_le_self (abs_nonneg _) hDL_ge1) ?_
      have hBred_ent : ∀ m : Fin p, |((B_red.getD k.val []).getD m.val 0 : ℝ)| ≤
          ((p * Q₀ : ℕ) : ℝ) := fun m => by
        have hsq := hBred_norm k
        have h1 : |((B_red.getD k.val []).getD m.val 0 : ℝ)| ^ 2 ≤
            ‖listRealRows p B_red k‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hle := Finset.single_le_sum (f := fun j : Fin p =>
              ‖listRealRows p B_red k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
          simpa [listRealRows_apply, Real.norm_eq_abs] using hle
        have h2 : ((p : ℝ) * (Q₀ : ℝ)) ≤ ((p * Q₀ : ℕ) : ℝ) ^ 2 := by
          have hnat : p * Q₀ ≤ (p * Q₀) ^ 2 := Nat.le_self_pow two_ne_zero _
          have hR : ((p * Q₀ : ℕ) : ℝ) ≤ ((p * Q₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
          simpa using hR
        have hsq_le : |((B_red.getD k.val []).getD m.val 0 : ℝ)| ^ 2 ≤
            ((p * Q₀ : ℕ) : ℝ) ^ 2 := le_trans (le_trans h1 hsq) h2
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_le
      calc |∑ m : Fin p, (ratMatOfList p p A_simp r m : ℝ) *
              ((B_red.getD k.val []).getD m.val 0 : ℝ)|
          ≤ ∑ m : Fin p, |(ratMatOfList p p A_simp r m : ℝ) *
              ((B_red.getD k.val []).getD m.val 0 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin p, ((H ^ eA p : ℕ) : ℝ) * ((p * Q₀ : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul]
            exact mul_le_mul (rat_cast_abs_le_of_mul_eq hDA1 (hA_bound r m))
              (hBred_ent m) (abs_nonneg _) (by positivity)
        _ = ((p * (H ^ eA p * (p * Q₀)) : ℕ) : ℝ) := by simp
        _ ≤ ((H ^ eU p : ℕ) : ℝ) := by
            exact_mod_cast (show p * (H ^ eA p * (p * Q₀)) ≤ H ^ eU p by
              rw [eU_eq]
              calc p * (H ^ eA p * (p * Q₀)) = p * p * H ^ eA p * Q₀ := by ring
                _ ≤ H ^ p * H ^ p * H ^ eA p * H ^ eQ p :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp_H hp_H) le_rfl) hQ0_le
                _ = H ^ (2 * p + eA p + eQ p) := by
                    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring)
    exact_mod_cast habs
  have hUQ_det_ne : (ratMatOfList p p U_Q).det ≠ 0 := by
    have hprod : U_intᵀ * W_intᵀ = 1 := by
      rw [← Matrix.transpose_mul, hWU_int, Matrix.transpose_one]
    have hmap : ratMatOfList p p U_Q * (Int.castRingHom ℚ).mapMatrix W_intᵀ = 1 := by
      rw [hUQ_eq, ← map_mul ((Int.castRingHom ℚ).mapMatrix), hprod, map_one]
    intro h0
    have h1 := congrArg Matrix.det hmap
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hUinv_bits : (p.factorial * (1 * max (H ^ eU p) 1) ^ p).size ≤ maxBits := by
    refine hbits_H (e := eUinv p) ?_ (by rw [bitStep_eq]; omega)
    rw [one_mul, max_eq_left (one_le_pow₀ hH1)]
    rw [eUinv_eq, pow_add, ← pow_mul, mul_comm (eU p)]
    exact Nat.mul_le_mul hfac_H le_rfl
  obtain ⟨hinvU_iff, hinvU_spec⟩ := ratInv_spec (p := p) (maxBits := maxBits) (D₀ := 1)
    (B := H ^ eU p) U_Q le_rfl (one_le_pow₀ hH1)
    (fun r k => ⟨U_intᵀ r k, hU_entry_le r k, by
      rw [hUQ_eq]; simp [RingHom.mapMatrix_apply, Matrix.map_apply]⟩)
    hUinv_bits
  have hinvU_isSome := hinvU_iff.mp hUQ_det_ne
  let resU : Option (List (List ℚ)) → Bool × List IntLinearSystem
    | none => (false, [])
    | some Uinv_Q =>
      let ct_last := (List.range p).foldl (fun acc j =>
        acc + (Uinv_Q.getD (p - 1) []).getD j 0 * bary.getD j 0) 0
      let expCap := min p (budget.size + 1)
      let W := min budget (p * p * (p + 1) * 2 ^ expCap)
      let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
      let numSlices := 2 * W + 2
      let children := ((List.range numSlices).map fun s =>
        substituteSlice cur U_Z (lo + (s : ℤ))).filter
          (sysSizeOk maxBits maxRows maxVars)
      (false, children)
  change (resU (ratInv maxBits p U_Q)).2.length ≤ branchFactor p ∧
    (∀ c ∈ (resU (ratInv maxBits p U_Q)).2,
      c.numVars = p - 1 ∧ c.rows.length = cur.rows.length ∧
      (∀ r ∈ c.rows, r.1.length ≤ maxVars) ∧ IsBoundedLP c ∧
      descMult c.numVars * maxSysBits c ≤ maxBits) ∧
    (ILPFeasible cur → (resU (ratInv maxBits p U_Q)).1 = true ∨
      ∃ c ∈ (resU (ratInv maxBits p U_Q)).2, ILPFeasible c)
  cases hinvU_eq : ratInv maxBits p U_Q with
  | none => rw [hinvU_eq] at hinvU_isSome; simp at hinvU_isSome
  | some Uinv_Q =>
    dsimp only [resU]
    obtain ⟨_, _, hUUinv_Q, _⟩ := hinvU_spec Uinv_Q hinvU_eq
    have hUinv_eq_W : ratMatOfList p p Uinv_Q = (Int.castRingHom ℚ).mapMatrix W_intᵀ := by
      have hWU_t : W_intᵀ * U_intᵀ = 1 := by
        rw [← Matrix.transpose_mul, hUW_int, Matrix.transpose_one]
      have hWU_Q : (Int.castRingHom ℚ).mapMatrix W_intᵀ * ratMatOfList p p U_Q = 1 := by
        rw [hUQ_eq, ← map_mul ((Int.castRingHom ℚ).mapMatrix), hWU_t, map_one]
      calc ratMatOfList p p Uinv_Q = 1 * ratMatOfList p p Uinv_Q := (Matrix.one_mul _).symm
        _ = ((Int.castRingHom ℚ).mapMatrix W_intᵀ * ratMatOfList p p U_Q) *
            ratMatOfList p p Uinv_Q := by rw [hWU_Q]
        _ = (Int.castRingHom ℚ).mapMatrix W_intᵀ *
            (ratMatOfList p p U_Q * ratMatOfList p p Uinv_Q) := Matrix.mul_assoc ..
        _ = (Int.castRingHom ℚ).mapMatrix W_intᵀ := by rw [hUUinv_Q, Matrix.mul_one]
    obtain ⟨D_W, hDW1, _, hW_cramer⟩ := ratInv_cramer_bound hUUinv_Q le_rfl
      (one_le_pow₀ hH1) (fun r k => ⟨U_intᵀ r k, hU_entry_le r k, by
        rw [hUQ_eq]; simp [RingHom.mapMatrix_apply, Matrix.map_apply]⟩)
    have hW_entry_le : ∀ r c : Fin p, (W_intᵀ r c).natAbs ≤ H ^ eUinv p := fun r c => by
      obtain ⟨z, hz_le, hz_eq⟩ := hW_cramer r c
      rw [hUinv_eq_W] at hz_eq
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at hz_eq
      have hZ : (D_W : ℤ) * W_intᵀ r c = z := by exact_mod_cast hz_eq
      have hnat := congrArg Int.natAbs hZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
      calc (W_intᵀ r c).natAbs ≤ D_W * (W_intᵀ r c).natAbs := Nat.le_mul_of_pos_left _ hDW1
        _ = z.natAbs := hnat
        _ ≤ 1 * (p.factorial * (H ^ eU p) ^ p) := hz_le
        _ ≤ H ^ eUinv p := by
            rw [one_mul, eUinv_eq, pow_add, ← pow_mul, mul_comm (eU p)]
            exact Nat.mul_le_mul hfac_H le_rfl
    let ct_last := (List.range p).foldl (fun acc j =>
      acc + (Uinv_Q.getD (p - 1) []).getD j 0 * bary.getD j 0) 0
    let expCap := min p (budget.size + 1)
    let W := min budget (p * p * (p + 1) * 2 ^ expCap)
    let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
    let numSlices := 2 * W + 2
    have hexpCap : expCap = p := by
      dsimp only [expCap]
      have hsz : p < budget.size := by
        have h1 : (2 ^ p).size = p + 1 := Nat.size_pow
        have h2 : (2 ^ p).size ≤ budget.size := Nat.size_le_size hexp
        omega
      exact min_eq_left (by omega)
    have hW_eq : W = p * p * (p + 1) * 2 ^ p := by
      dsimp only [W]; rw [hexpCap]
      have hbf' : 2 * (p * p * (p + 1) * 2 ^ p) + 2 ≤ budget := hbf
      exact min_eq_right (by omega)
    have hnumSlices : numSlices = branchFactor p := by
      dsimp only [numSlices]; rw [branchFactor_eq, hW_eq]
    have hW_H : W ≤ H ^ (4 * p) := by
      rw [hW_eq]
      calc p * p * (p + 1) * 2 ^ p ≤ H ^ p * H ^ p * H ^ p * H ^ p :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp_H hp_H) hp1_H)
              (Nat.pow_le_pow_left h2H p)
        _ = H ^ (4 * p) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hct_eq : (ct_last : ℝ) =
        (((Int.castRingHom ℝ).mapMatrix W_intᵀ).mulVec bary_R) ⟨p - 1, by omega⟩ := by
      have hq : ct_last = ((Int.castRingHom ℚ).mapMatrix W_intᵀ).mulVec
          (ratVecOfList p bary) ⟨p - 1, by omega⟩ := by
        dsimp only [ct_last]
        rw [range_foldl_add_eq_fin_sum p, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := congrFun (congrFun hUinv_eq_W ⟨p - 1, by omega⟩) j
        rw [ratMatOfList_apply] at h1
        rw [h1]; rfl
      have hR := congrArg (Rat.cast : ℚ → ℝ) hq
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, bary_R] at hR ⊢
      push_cast at hR; exact hR
    have hct_abs : |(ct_last : ℝ)| ≤ ((H ^ (p + eUinv p + eV p) : ℕ) : ℝ) := by
      rw [hct_eq, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin p, ((Int.castRingHom ℝ).mapMatrix W_intᵀ) ⟨p - 1, by omega⟩ j * bary_R j|
          ≤ ∑ j : Fin p, |((Int.castRingHom ℝ).mapMatrix W_intᵀ) ⟨p - 1, by omega⟩ j * bary_R j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin p, ((H ^ eUinv p : ℕ) : ℝ) * ((H ^ eV p : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h1 : |(((Int.castRingHom ℝ).mapMatrix W_intᵀ) ⟨p - 1, by omega⟩ j)| ≤
                ((H ^ eUinv p : ℕ) : ℝ) := by
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
              have ha : |((W_intᵀ ⟨p - 1, by omega⟩ j : ℤ) : ℝ)| =
                  (((W_intᵀ ⟨p - 1, by omega⟩ j).natAbs : ℕ) : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [ha]
              exact Nat.cast_le.mpr (hW_entry_le ⟨p - 1, by omega⟩ j)
            exact mul_le_mul h1 (hbary_abs j) (abs_nonneg _) (by positivity)
        _ = (p : ℝ) * (((H ^ eUinv p : ℕ) : ℝ) * ((H ^ eV p : ℕ) : ℝ)) := by simp
        _ ≤ ((H ^ p : ℕ) : ℝ) * (((H ^ eUinv p : ℕ) : ℝ) * ((H ^ eV p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp_H) (by positivity)
        _ = ((H ^ (p + eUinv p + eV p) : ℕ) : ℝ) := by
            push_cast; rw [pow_add, pow_add]; ring
    have hslice_props : ∀ s < numSlices,
        let child := substituteSlice cur U_Z (lo + (s : ℤ))
        sysSizeOk maxBits maxRows maxVars child = true ∧
        descMult child.numVars * maxSysBits child ≤ maxBits := by
      intro s hs
      let child := substituteSlice cur U_Z (lo + (s : ℤ))
      have hz_le : (lo + (s : ℤ)).natAbs ≤ H ^ eZ p := by
        have h1 := natAbs_floor_add_le hct_abs hs
        have h3 : 3 ≤ H ^ (4 * p + eUinv p + eV p) := le_trans h3_H (hH_mono (by omega))
        have hA : H ^ (p + eUinv p + eV p) ≤ H ^ (4 * p + eUinv p + eV p) := hH_mono (by omega)
        have hB : W ≤ H ^ (4 * p + eUinv p + eV p) := le_trans hW_H (hH_mono (by omega))
        calc (lo + (s : ℤ)).natAbs ≤ H ^ (p + eUinv p + eV p) + W + 3 := h1
          _ ≤ 4 * H ^ (4 * p + eUinv p + eV p) := by omega
          _ ≤ H ^ 2 * H ^ (4 * p + eUinv p + eV p) :=
              Nat.mul_le_mul_right _ (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left h2H 2))
          _ = H ^ (2 + 4 * p + eUinv p + eV p) := by rw [← pow_add]; congr 1; ring
          _ ≤ H ^ eZ p := hH_mono (by rw [eZ_eq]; omega)
      have hcb : maxSysBits child ≤ bitStep p * B := by
        have hsub := substituteSlice_bits_bound (cur := cur) U_Z (lo + (s : ℤ))
          (fun r k => by rw [hUZ_eq]; exact hU_entry_le r k) hz_le
        refine le_trans hsub (max_le
          (Nat.le_mul_of_pos_left B (by have := two_le_bitStep p; omega)) ?_)
        have hsum_le : H + p * H * H ^ eU p * (H ^ eZ p + 1) ≤ H ^ eCase2b p := by
          have hzp1 : H ^ eZ p + 1 ≤ H ^ (1 + eZ p) := by
            have hpos : 1 ≤ H ^ eZ p := one_le_pow₀ hH1
            calc H ^ eZ p + 1 ≤ 2 * H ^ eZ p := by omega
              _ ≤ H * H ^ eZ p := Nat.mul_le_mul_right _ h2H
              _ = H ^ (1 + eZ p) := by rw [← pow_succ']; congr 1; ring
          have hprod : p * H * H ^ eU p * (H ^ eZ p + 1) ≤
              H ^ (p + 1 + eU p + (1 + eZ p)) := by
            calc _ ≤ H ^ p * H ^ 1 * H ^ eU p * H ^ (1 + eZ p) := by
                  rw [pow_one]
                  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H hp_H)) hzp1
              _ = H ^ (p + 1 + eU p + (1 + eZ p)) := by rw [← pow_add, ← pow_add, ← pow_add]
          have hH1' : H ≤ H ^ (p + 1 + eU p + (1 + eZ p)) :=
            le_trans (by simp) (hH_mono (show 1 ≤ p + 1 + eU p + (1 + eZ p) by omega))
          calc H + p * H * H ^ eU p * (H ^ eZ p + 1)
              ≤ 2 * H ^ (p + 1 + eU p + (1 + eZ p)) := by omega
            _ ≤ H * H ^ (p + 1 + eU p + (1 + eZ p)) := Nat.mul_le_mul_right _ h2H
            _ = H ^ eCase2b p := by rw [eCase2b_eq, ← pow_succ' H]; congr 1; ring
        refine le_trans (size_le_mul_of_le_pow hB1 hsum_le) ?_
        refine Nat.mul_le_mul_right B ?_
        rw [bitStep_eq]; omega
      have hcd : descMult child.numVars * maxSysBits child ≤ maxBits := by
        have hnv : child.numVars = p - 1 := rfl
        rw [hnv]
        calc descMult (p - 1) * maxSysBits child
            ≤ descMult (p - 1) * (bitStep p * B) := Nat.mul_le_mul_left _ hcb
          _ = (bitStep p * descMult (p - 1)) * B := by ring
          _ = descMult p * B := by rw [← hdesc_eq]
          _ ≤ maxBits := hdesc
      exact ⟨sysSizeOk_of_bounds (by change p - 1 ≤ maxVars; omega)
        (by change (cur.rows.map _).length ≤ maxRows; simp [hrows])
        (fun r hr => by have := substituteSlice_row_len cur U_Z (lo + (s : ℤ)) hr; omega)
        (le_trans hcb hstep_B), hcd⟩
    have hchildren_eq :
        (((List.range numSlices).map fun s =>
          substituteSlice cur U_Z (lo + (s : ℤ))).filter
            (sysSizeOk maxBits maxRows maxVars)) =
        (((List.range numSlices).map fun s : ℕ =>
          substituteSlice cur U_Z (lo + (s : ℤ))).filter
            (sysSizeOk maxBits maxRows maxVars)) := by
      congr 1
      have hlift : ∀ (l : List ℕ) (f : ℤ → IntLinearSystem),
          List.map f (do let a ← l; pure (a : ℤ)) = l.map (fun s : ℕ => f (s : ℤ)) := by
        intro l f
        induction l with
        | nil => rfl
        | cons x xs ih =>
          change f (x : ℤ) :: List.map f (do let a ← xs; pure (a : ℤ)) = _
          rw [ih]; rfl
      exact hlift (List.range numSlices) (fun s => substituteSlice cur U_Z (lo + s))
    let children := ((List.range numSlices).map fun s : ℕ =>
      substituteSlice cur U_Z (lo + (s : ℤ))).filter
        (sysSizeOk maxBits maxRows maxVars)
    rw [hchildren_eq]
    change children.length ≤ branchFactor p ∧
      (∀ c ∈ children, c.numVars = p - 1 ∧ c.rows.length = cur.rows.length ∧
        (∀ r ∈ c.rows, r.1.length ≤ maxVars) ∧ IsBoundedLP c ∧
        descMult c.numVars * maxSysBits c ≤ maxBits) ∧
      (ILPFeasible cur → false = true ∨ ∃ c ∈ children, ILPFeasible c)
    let W_Z : List (List ℤ) := (List.finRange p).map fun r =>
      (List.finRange p).map fun c => W_intᵀ r c
    have hWZ_eq : intMatOfList p p W_Z = W_intᵀ := by
      ext r c
      have hrow : W_Z.getD r.val [] = (List.finRange p).map fun c => W_intᵀ r c := by
        dsimp only [W_Z]
        rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map, List.getElem_finRange]
        rfl
      rw [intMatOfList_apply]
      rw [hrow, List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map,
        List.getElem_finRange]
      rfl
    have hWU_Z : intMatOfList p p W_Z * intMatOfList p p U_Z = 1 := by
      rw [hWZ_eq, hUZ_eq, ← Matrix.transpose_mul, hUW_int, Matrix.transpose_one]
    have hUW_Z : intMatOfList p p U_Z * intMatOfList p p W_Z = 1 := by
      rw [hUZ_eq, hWZ_eq, ← Matrix.transpose_mul, hWU_int, Matrix.transpose_one]
    refine ⟨?_, ?_, ?_⟩
    · calc children.length ≤ ((List.range numSlices).map fun s : ℕ =>
            substituteSlice cur U_Z (lo + (s : ℤ))).length := List.length_filter_le ..
        _ = branchFactor p := by simp [hnumSlices]
    · intro c hc
      simp only [children, List.mem_filter, List.mem_map, List.mem_range] at hc
      obtain ⟨⟨s, hs, rfl⟩, _⟩ := hc
      refine ⟨rfl, by simp [substituteSlice_eq], fun r hr => ?_,
        substituteSlice_isBoundedLP (by omega) hb U_Z W_Z hWU_Z (lo + (s : ℤ)),
        (hslice_props s hs).2⟩
      have := substituteSlice_row_len cur U_Z (lo + (s : ℤ)) hr; omega
    · intro hfeas
      right
      obtain ⟨x, hx⟩ := (ilpFeasible_iff cur).mp hfeas
      let x_R : Fin p → ℝ := fun j => (x j : ℝ)
      have hx_poly : InPolyhedron cur x_R := by
        rw [inPolyhedron_iff]; intro r hr; dsimp only [x_R]; exact_mod_cast hx r hr
      let W_R : Matrix (Fin p) (Fin p) ℝ := (Int.castRingHom ℝ).mapMatrix W_intᵀ
      have hlin_comb : ∀ v : Fin p → ℝ,
          WithLp.toLp 2 ((D_L : ℝ) • B_mat_R.mulVec v) =
          ∑ k : Fin p, (W_R.mulVec v k) • listRealRows p B_red k := fun v => by
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, B_mat_R, Matrix.mulVec, dotProduct,
          RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom,
          WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, listRealRows_apply,
          W_R, Int.coe_castRingHom, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hLB_jr := congrFun (congrFun hLB j) r
        simp only [intMatOfList_apply, Matrix.mul_apply] at hLB_jr
        have hLB_R : ((intMatOfList p p L_rows j r : ℤ) : ℝ) =
            ∑ k : Fin p, (W_int j k : ℝ) * ((B_red.getD k.val []).getD r.val 0 : ℝ) := by
          have h := congrArg (Int.cast : ℤ → ℝ) hLB_jr
          push_cast at h; exact h
        have hL_R : (D_L : ℝ) * (ratMatOfList p p B_mat r j : ℝ) =
            ((intMatOfList p p L_rows j r : ℤ) : ℝ) := by
          exact_mod_cast (hL_eq_Q j r).symm
        calc (D_L : ℝ) * ((ratMatOfList p p B_mat r j : ℝ) * v j)
            = ((D_L : ℝ) * (ratMatOfList p p B_mat r j : ℝ)) * v j := by ring
          _ = (∑ k : Fin p, (W_int j k : ℝ) * ((B_red.getD k.val []).getD r.val 0 : ℝ)) * v j := by
              rw [hL_R, hLB_R]
          _ = ∑ k : Fin p, (W_int j k : ℝ) * v j * ((B_red.getD k.val []).getD r.val 0 : ℝ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      have hout : ‖WithLp.toLp 2 ((D_L : ℝ) • B_mat_R.mulVec x_R) - listIntToEuc p t_Z‖ ≤
          (2 * p : ℝ) * (D_L : ℝ) := by
        rw [htZ_euc]
        have hdiff_x : WithLp.toLp 2 ((D_L : ℝ) • B_mat_R.mulVec x_R) -
            WithLp.toLp 2 ((D_L : ℝ) • B_mat_R.mulVec bary_R) =
            (D_L : ℝ) • (WithLp.toLp 2 ((simplexMatrix v_R)⁻¹.mulVec (x_R - v_R 0)) -
              WithLp.toLp 2 (fun _ : Fin p => (1 : ℝ) / ((p + 1 : ℕ) : ℝ))) := by
          ext r
          have hd := congrFun (hdiff_B x_R) r
          simp only [Pi.sub_apply] at hd
          simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
          rw [← mul_sub, hd]
        rw [hdiff_x, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (houter_dist x_R hx_poly) (by positivity)
      have hflat := lll_babai_flatness (p := p) (by omega) B_red hBred_red hBred_li
        t_Z y_Z hy_np
        (r_in := (D_L : ℝ) / ((p * (p + 1) : ℕ) : ℝ))
        (R_out := (2 * p : ℝ) * (D_L : ℝ))
        (by positivity) (by positivity) hfar hout
        (hlin_comb x_R) (by rw [htZ_euc]; exact hlin_comb bary_R)
      have hratio : ((2 * p : ℝ) * (D_L : ℝ) / (2 * ((D_L : ℝ) / ((p * (p + 1) : ℕ) : ℝ)))) *
          (2 : ℝ) ^ p = (W : ℝ) := by
        rw [hW_eq]
        have hDL_ne : (D_L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDL1
        push_cast; field_simp
      rw [hratio, ← hct_eq] at hflat
      let z_x : ℤ := (intMatOfList p p W_Z).mulVec x ⟨p - 1, by omega⟩
      have hzx_R : (z_x : ℝ) = W_R.mulVec x_R ⟨p - 1, by omega⟩ := by
        simp only [z_x, hWZ_eq, W_R, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, x_R]
        push_cast; rfl
      rw [← hzx_R, abs_le] at hflat
      have hfl_le : (⌊ct_last⌋ : ℝ) ≤ (ct_last : ℝ) := by exact_mod_cast Int.floor_le ct_last
      have hlt_fl : (ct_last : ℝ) < (⌊ct_last⌋ : ℝ) + 1 := by
        exact_mod_cast Int.lt_floor_add_one ct_last
      have hlo_le : lo ≤ z_x := by
        have hR : (lo : ℝ) ≤ (z_x : ℝ) := by dsimp only [lo]; push_cast; linarith
        exact_mod_cast hR
      have hzx_lt : z_x < lo + (numSlices : ℤ) := by
        have hR : (z_x : ℝ) < (lo : ℝ) + (numSlices : ℝ) := by
          dsimp only [lo, numSlices]; push_cast; linarith
        exact_mod_cast hR
      let s : ℕ := (z_x - lo).toNat
      have hs_lt : s < numSlices := by omega
      have hs_eq : lo + (s : ℤ) = z_x := by omega
      refine ⟨substituteSlice cur U_Z (lo + (s : ℤ)), ?_, ?_⟩
      · simp only [children, List.mem_filter, List.mem_map, List.mem_range]
        exact ⟨⟨s, hs_lt, rfl⟩, (hslice_props s hs_lt).1⟩
      · rw [hs_eq]
        exact substituteSlice_complete_ilp (by omega) U_Z W_Z hUW_Z hx rfl

/-! ### Case 2b: Full-Dimensional Simplex Sandwich + LLL + Babai Flatness -/

/-- Full-dimensional (Case 2b) completeness of `lenstraExpandNode` via max-volume simplex
sandwich, LLL reduction, Babai nearest-plane rounding, and flatness slicing. -/
theorem expandCase2b_complete {maxBits budget maxRows maxVars : ℕ}
    {cur : IntLinearSystem} (hb : IsBoundedLP cur) (hp2 : 2 ≤ cur.numVars)
    (hvars : cur.numVars ≤ maxVars) (hrows : cur.rows.length ≤ maxRows)
    (hdesc : descMult cur.numVars * maxSysBits cur ≤ maxBits)
    (hbf : branchFactor cur.numVars ≤ budget)
    (hexp : 2 ^ cur.numVars ≤ budget)
    (hcap : ((cur.rows.length + 1) ^ cur.numVars + 1) ^ (cur.numVars + 1) ≤ budget)
    {verts : List (List ℚ)} (hne : verts ≠ [])
    (hverts_len : verts.length ≤ (cur.rows.length + 1) ^ cur.numVars)
    (hverts_vert : ∀ v ∈ verts, v.length = cur.numVars ∧
      IsVertex cur (fun j : Fin cur.numVars => (v.getD j.val 0 : ℝ)) ∧
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ cur.numVars.factorial * (2 ^ maxSysBits cur) ^ cur.numVars ∧
        ∀ j : Fin cur.numVars, ∃ z : ℤ,
          z.natAbs ≤ cur.numVars.factorial * (2 ^ maxSysBits cur) ^ cur.numVars ∧
          (d : ℚ) * v.getD j.val 0 = (z : ℚ))
    (hverts_comp : ∀ u : Fin cur.numVars → ℝ, IsVertex cur u →
      ∃ v ∈ verts, ∀ j : Fin cur.numVars, ((v.getD j.val 0 : ℚ) : ℝ) = u j)
    (hnull : ratNullVec maxBits cur.numVars
      (verts.map fun v => clearRowDenClamped maxBits
        ((List.range cur.numVars).map fun j => v.getD j 0 - (verts.headD []).getD j 0)) = none) :
    let p := cur.numVars
    let res : Bool × List IntLinearSystem :=
      match findMaxSimplex maxBits budget p verts with
      | none => (false, [])
      | some vs =>
        let A_simp := simplexMatList p vs
        match ratInv maxBits p A_simp with
        | none => (false, [])
        | some B_mat =>
          let bary := (List.range p).map fun r =>
            ((List.range (p + 1)).foldl (fun acc k =>
              acc + (vs.getD k []).getD r 0) 0) / ((p + 1 : ℕ) : ℚ)
          let t_Q := ratMatMulVec p B_mat bary
          let D_L := commonDenClamped maxBits B_mat t_Q
          let L_rows := (List.range p).map fun j =>
            (List.range p).map fun r => ((D_L : ℚ) * (B_mat.getD r []).getD j 0).num
          let t_Z := (List.range p).map fun r => ((D_L : ℚ) * t_Q.getD r 0).num
          let lllFuelCap := p + 2 * (3 * (maxBits + 1) * (p * (p - 1) / 2) + 1)
          let lllFuel := min lllFuelCap (p + 2 * (lllSwapBudget p (listSqNormSum p L_rows) + 1))
          let B_red := listLLLClamped maxBits p lllFuel L_rows
          let y_Z := listNearestPlaneClamped maxBits p B_red t_Z
          let y_Q := (List.range p).map fun r => (y_Z.getD r 0 : ℚ)
          let x0_Q := (ratMatMulVec p A_simp y_Q).map fun q => q / (D_L : ℚ)
          let x0_Z := x0_Q.map Rat.num
          if x0_Q.all (fun q => q.den == 1) && checkIntPoint cur x0_Z then (true, [])
          else
            let U_cols_Q := (List.range p).map fun k =>
              (ratMatMulVec p A_simp ((List.range p).map fun r =>
                ((B_red.getD k []).getD r 0 : ℚ))).map fun q => q / (D_L : ℚ)
            let U_Q := (List.range p).map fun r =>
              (List.range p).map fun k => (U_cols_Q.getD k []).getD r 0
            let U_Z := U_Q.map fun row => row.map Rat.num
            match ratInv maxBits p U_Q with
            | none => (false, [])
            | some Uinv_Q =>
              let ct_last := (List.range p).foldl (fun acc j =>
                acc + (Uinv_Q.getD (p - 1) []).getD j 0 * bary.getD j 0) 0
              let expCap := min p (budget.size + 1)
              let W := min budget (p * p * (p + 1) * 2 ^ expCap)
              let lo : ℤ := ⌊ct_last⌋ - (W : ℤ)
              let numSlices := 2 * W + 2
              let children := ((List.range numSlices).map fun s =>
                substituteSlice cur U_Z (lo + (s : ℤ))).filter
                  (sysSizeOk maxBits maxRows maxVars)
              (false, children)
    res.2.length ≤ branchFactor p ∧
    (∀ c ∈ res.2, c.numVars = p - 1 ∧ c.rows.length = cur.rows.length ∧
      (∀ r ∈ c.rows, r.1.length ≤ maxVars) ∧ IsBoundedLP c ∧
      descMult c.numVars * maxSysBits c ≤ maxBits) ∧
    (ILPFeasible cur → res.1 = true ∨ ∃ c ∈ res.2, ILPFeasible c) := by
  let p := cur.numVars
  let B := maxSysBits cur
  let H := 2 ^ B
  let D_v := p.factorial * H ^ p
  have hB1 : 1 ≤ B := one_le_maxSysBits cur
  have h2H : 2 ≤ H := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hB1)
  have hH1 : 1 ≤ H := by omega
  have hH_mono : ∀ {a b}, a ≤ b → H ^ a ≤ H ^ b := fun h => Nat.pow_le_pow_right hH1 h
  have hp_H : p ≤ H ^ p := le_trans (nat_le_two_pow_self p) (Nat.pow_le_pow_left h2H p)
  have hp1_H : p + 1 ≤ H ^ p := le_trans (succ_le_two_pow hp2) (Nat.pow_le_pow_left h2H p)
  have h3_H : 3 ≤ H ^ 2 := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left h2H 2)
  have hfac_H : p.factorial ≤ H ^ (p * p) :=
    le_trans (factorial_le_two_pow_sq p) (Nat.pow_le_pow_left h2H (p * p))
  have hDv_le : D_v ≤ H ^ eV p := by
    dsimp only [D_v]; rw [eV_eq, pow_add]; exact Nat.mul_le_mul hfac_H le_rfl
  have hDv1 : 1 ≤ D_v := Nat.mul_pos (Nat.factorial_pos p) (one_le_pow₀ (show 1 ≤ H by omega))
  have hdesc_eq : descMult p = bitStep p * descMult (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this, descMult_succ, ← this]
  have hstep_B : bitStep p * B ≤ maxBits := by
    calc bitStep p * B ≤ bitStep p * descMult (p - 1) * B :=
          Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ (one_le_descMult (p - 1)))
      _ = descMult p * B := by rw [← hdesc_eq]
      _ ≤ maxBits := hdesc
  have hbits_H : ∀ {n e : ℕ}, n ≤ H ^ e → e + 1 ≤ bitStep p → n.size ≤ maxBits := fun hn he =>
    le_trans (size_le_mul_of_le_pow hB1 hn) (le_trans (Nat.mul_le_mul_right B he) hstep_B)
  have hvlen_pos : 0 < verts.length := List.length_pos_of_ne_nil hne
  have hv0_mem : verts.headD [] ∈ verts := by
    cases verts with
    | nil => exact absurd rfl hne
    | cons a l => simp
  have hv0_eq : verts.headD [] = verts[0] := by
    cases verts with
    | nil => exact absurd rfl hne
    | cons a l => rfl
  -- Step 1: Trivial right kernel of `diffMat` implies existence of a full-rank `(p + 1)`-simplex.
  have hdiff_bits : ((D_v ^ 2) ^ p).size ≤ maxBits := by
    refine hbits_H (e := 2 * p * eV p) ?_ (eDiff_le_bitStep hp2)
    calc (D_v ^ 2) ^ p = D_v ^ (2 * p) := (pow_mul D_v 2 p).symm
      _ ≤ (H ^ eV p) ^ (2 * p) := Nat.pow_le_pow_left hDv_le _
      _ = H ^ (2 * p * eV p) := by rw [← pow_mul, mul_comm]
  obtain ⟨D_rows, hDr1, hDr_eq, hDr_int⟩ :=
    diffMat_entry_bound (p := p) verts (verts.headD []) hDv1
      (fun v hv => (hverts_vert v hv).2.2) hv0_mem hdiff_bits
  set diffMat := verts.map fun v =>
    clearRowDenClamped maxBits ((List.range p).map fun j => v.getD j 0 - (verts.headD []).getD j 0)
  have hBdiff : (D_v ^ 2) ^ p * (2 * D_v ^ 2) ≤ H ^ eDiff p := by
    rw [eDiff_eq]
    have h1 : (D_v ^ 2) ^ p ≤ H ^ (2 * p * eV p) := by
      rw [← pow_mul]
      calc D_v ^ (2 * p) ≤ (H ^ eV p) ^ (2 * p) := Nat.pow_le_pow_left hDv_le _
        _ = H ^ (2 * p * eV p) := by rw [← pow_mul, mul_comm]
    have h2 : 2 * D_v ^ 2 ≤ H ^ (1 + 2 * eV p) := by
      rw [pow_add, pow_one]; refine Nat.mul_le_mul h2H ?_
      calc D_v ^ 2 ≤ (H ^ eV p) ^ 2 := Nat.pow_le_pow_left hDv_le 2
        _ = H ^ (2 * eV p) := by rw [← pow_mul, mul_comm]
    calc (D_v ^ 2) ^ p * (2 * D_v ^ 2)
        ≤ H ^ (2 * p * eV p) * H ^ (1 + 2 * eV p) := Nat.mul_le_mul h1 h2
      _ = H ^ (2 * (p + 1) * eV p + 1) := by rw [← pow_add]; congr 1; ring
  have hnull_bits : ((min verts.length p).factorial * (1 * H ^ eDiff p) ^ min verts.length p).size ≤
      maxBits := by
    refine hbits_H (e := p * p + p * eDiff p) ?_ eNull_le_bitStep
    rw [one_mul]
    have hmin : min verts.length p ≤ p := min_le_right _ _
    rw [pow_add]
    refine Nat.mul_le_mul (le_trans (Nat.factorial_le hmin) hfac_H) ?_
    rw [← pow_mul, mul_comm]; exact hH_mono (Nat.mul_le_mul_right _ hmin)
  obtain ⟨hnull_iff, _⟩ := ratNullVec_spec (r := verts.length) (p := p) (maxBits := maxBits)
    (D₀ := 1) (B := H ^ eDiff p) diffMat (by simp [diffMat]) le_rfl (one_le_pow₀ hH1)
    (fun i j => by
      obtain ⟨z, hz_le, hz_eq⟩ := hDr_int i j
      exact ⟨z, le_trans hz_le hBdiff, by simpa using hz_eq⟩)
    hnull_bits
  have hker : ∀ v : Fin p → ℚ, (ratMatOfList verts.length p diffMat).mulVec v = 0 → v = 0 := by
    intro v hv; by_contra hne_v
    have hsome := hnull_iff.mp ⟨v, hne_v, hv⟩
    rw [hnull] at hsome; simp at hsome
  obtain ⟨idx, hidx_li⟩ :=
    ker_eq_zero_exists_linIndep_rows (ratMatOfList verts.length p diffMat) hker
  have hex_simp : ∃ w : Fin (p + 1) → Fin verts.length,
      (simplexMatrix (p := p) fun k r => ((verts[w k]).getD r.val 0 : ℝ)).det ≠ 0 := by
    let w : Fin (p + 1) → Fin verts.length := Fin.cases ⟨0, hvlen_pos⟩ idx
    refine ⟨w, ?_⟩
    let M_Q : Matrix (Fin p) (Fin p) ℚ := Matrix.of fun c r =>
      (verts[idx c]).getD r.val 0 - (verts[0]).getD r.val 0
    have hli_MQ : LinearIndependent ℚ (fun c : Fin p => M_Q c) := by
      have hscale : (fun c : Fin p => fun r : Fin p =>
          ratMatOfList verts.length p diffMat (idx c) r) =
          fun c => (D_rows (idx c) : ℚ) • M_Q c := by
        funext c r; simp only [hDr_eq (idx c) r, hv0_eq, M_Q, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [hscale] at hidx_li
      rw [linearIndependent_iff'] at hidx_li ⊢
      intro s g hg c hc
      have h0 := hidx_li s (fun k => g k * (D_rows (idx k) : ℚ)⁻¹) (by
        rw [← hg]; refine Finset.sum_congr rfl fun k _ => ?_
        have hd_ne : (D_rows (idx k) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hDr1 (idx k))
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]) c hc
      have hd_ne : ((D_rows (idx c) : ℚ)⁻¹) ≠ 0 :=
        inv_ne_zero (by exact_mod_cast Nat.ne_of_gt (hDr1 (idx c)))
      exact (mul_eq_zero.mp h0).resolve_right hd_ne
    have hMQ_det_ne : M_Q.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M_Q).mp
        (Matrix.linearIndependent_row_iff_isUnit.mp hli_MQ))
    have hsim_eq : simplexMatrix (p := p) (fun k r => ((verts[w k]).getD r.val 0 : ℝ)) =
        ((Rat.castHom ℝ).mapMatrix M_Q)ᵀ := by
      ext r c
      simp [simplexMatrix_apply, Matrix.of_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, M_Q, w]
    rw [hsim_eq, Matrix.det_transpose, ← RingHom.map_det]
    simpa using hMQ_det_ne
  -- Step 2: `findMaxSimplex` returns `some vs` maximizing `|det|` over all vertices of `cur`.
  have hsimp_cap : (verts.length + 1) ^ (p + 1) ≤ budget :=
    le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hverts_len 1) (p + 1)) hcap
  have hsimp_bits : (p.factorial * (D_v ^ (2 * p * p) * (2 * D_v ^ (2 * p * p + 1))) ^ p).size ≤
      maxBits := by
    refine hbits_H (e := eSimplex p) ?_ (by rw [bitStep_eq]; omega)
    rw [eSimplex_eq]
    have hinner : D_v ^ (2 * p * p) * (2 * D_v ^ (2 * p * p + 1)) ≤
        H ^ (4 * p * p * eV p + eV p + 1) := by
      have heq : D_v ^ (2 * p * p) * (2 * D_v ^ (2 * p * p + 1)) =
          2 * D_v ^ (4 * p * p + 1) := by
        calc _ = 2 * (D_v ^ (2 * p * p) * D_v ^ (2 * p * p + 1)) := by ring
          _ = 2 * D_v ^ (2 * p * p + (2 * p * p + 1)) := by rw [← pow_add]
          _ = 2 * D_v ^ (4 * p * p + 1) := by congr 2; ring
      rw [heq]
      calc 2 * D_v ^ (4 * p * p + 1)
          ≤ H * (H ^ eV p) ^ (4 * p * p + 1) := Nat.mul_le_mul h2H (Nat.pow_le_pow_left hDv_le _)
        _ = H ^ (1 + (4 * p * p + 1) * eV p) := by
            rw [← pow_mul, ← pow_succ', mul_comm (eV p)]; congr 1; ring
        _ = H ^ (4 * p * p * eV p + eV p + 1) := by congr 1; ring
    rw [pow_add H]
    refine Nat.mul_le_mul hfac_H ?_
    calc (D_v ^ (2 * p * p) * (2 * D_v ^ (2 * p * p + 1))) ^ p
        ≤ (H ^ (4 * p * p * eV p + eV p + 1)) ^ p := Nat.pow_le_pow_left hinner p
      _ = H ^ (p * (4 * p * p * eV p + eV p + 1)) := by rw [← pow_mul, mul_comm]
  obtain ⟨hsimp_iff, hsimp_spec⟩ := findMaxSimplex_spec (maxBits := maxBits) (cap := budget)
    (p := p) (D_v := D_v) verts hsimp_cap hDv1 (fun v hv => (hverts_vert v hv).2.2) hsimp_bits
  have hsimp_isSome := hsimp_iff.mp hex_simp
  cases hsimp_eq : findMaxSimplex maxBits budget p verts with
  | none => rw [hsimp_eq] at hsimp_isSome; simp at hsimp_isSome
  | some vs =>
    obtain ⟨hvslen, hvsmem, hvsdet, hvsmax⟩ := hsimp_spec vs hsimp_eq
    let v_R : Fin (p + 1) → Fin p → ℝ := fun k r => ((vs.getD k.val []).getD r.val 0 : ℝ)
    have hv_vert : ∀ k : Fin (p + 1), IsVertex cur (v_R k) := fun k => by
      have hmk : vs.getD k.val [] ∈ verts := by
        rw [List.getD_eq_getElem _ _ (hvslen.symm ▸ k.isLt)]
        exact hvsmem _ (List.getElem_mem _)
      exact (hverts_vert _ hmk).2.1
    have hv_max_all : ∀ w : Fin (p + 1) → Fin p → ℝ, (∀ k, IsVertex cur (w k)) →
        |(simplexMatrix w).det| ≤ |(simplexMatrix v_R).det| := by
      intro w hw
      have hchoose : ∀ k : Fin (p + 1), ∃ idx : Fin verts.length,
          ∀ r : Fin p, ((verts[idx]).getD r.val 0 : ℝ) = w k r := fun k => by
        obtain ⟨u, hu_mem, hu_eq⟩ := hverts_comp (w k) (hw k)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu_mem
        exact ⟨⟨i, hi⟩, hu_eq⟩
      choose wIdx hwIdx using hchoose
      have hfun : (fun k r => ((verts[wIdx k]).getD r.val 0 : ℝ)) = w := by
        funext k r; exact hwIdx k r
      rw [← hfun]; exact hvsmax wIdx
    -- Step 3: Denominator bounds for `A_simp` and `ratInv A_simp = some B_mat`.
    let A_simp := simplexMatList p vs
    have hv_den : ∀ k : Fin (p + 1), ∃ d : ℕ, 1 ≤ d ∧ d ≤ D_v ∧
        ∀ r : Fin p, ∃ z : ℤ, z.natAbs ≤ D_v ∧
          (d : ℚ) * (vs.getD k.val []).getD r.val 0 = (z : ℚ) :=
      fun k => by
        have hmk : vs.getD k.val [] ∈ verts := by
          rw [List.getD_eq_getElem _ _ (hvslen.symm ▸ k.isLt)]
          exact hvsmem _ (List.getElem_mem _)
        exact (hverts_vert _ hmk).2.2
    choose dVec hd1 hdle hdz using hv_den
    let D_A : ℕ := ∏ k : Fin (p + 1), dVec k
    have hDA1 : 1 ≤ D_A := Finset.one_le_prod fun k _ => hd1 k
    have hDA_le : D_A ≤ D_v ^ (p + 1) := by
      calc D_A ≤ ∏ _k : Fin (p + 1), D_v := Finset.prod_le_prod (fun k _ => hdle k)
        _ = D_v ^ (p + 1) := by simp
    have hDA_H : D_A ≤ H ^ eA p := by
      rw [eA_eq]
      calc D_A ≤ D_v ^ (p + 1) := hDA_le
        _ ≤ (H ^ eV p) ^ (p + 1) := Nat.pow_le_pow_left hDv_le _
        _ = H ^ ((p + 1) * eV p) := by rw [← pow_mul, mul_comm]
        _ ≤ H ^ ((p + 2) * eV p + 1) := hH_mono (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
            (Nat.le_succ _))
    have hA_rc : ∀ r c : Fin p, ratMatOfList p p A_simp r c =
        (vs.getD (c.val + 1) []).getD r.val 0 - (vs.getD 0 []).getD r.val 0 := fun r c => by
      simp only [ratMatOfList_apply, A_simp, simplexMatList_eq, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range, r.isLt, c.isLt, Option.map_some, Option.getD_some]
    have hA_bound : ∀ r c : Fin p, ∃ z : ℤ, z.natAbs ≤ H ^ eA p ∧
        (D_A : ℚ) * ratMatOfList p p A_simp r c = (z : ℚ) := by
      intro r c
      obtain ⟨z1, hz1_le, hz1_eq⟩ := hdz c.succ r
      obtain ⟨z0, hz0_le, hz0_eq⟩ := hdz 0 r
      obtain ⟨q1, hq1⟩ := Finset.dvd_prod_of_mem dVec (Finset.mem_univ c.succ)
      obtain ⟨q0, hq0⟩ := Finset.dvd_prod_of_mem dVec (Finset.mem_univ (0 : Fin (p + 1)))
      refine ⟨(q1 : ℤ) * z1 - (q0 : ℤ) * z0, ?_, ?_⟩
      · have hq1_le : q1 ≤ D_A := by
          have : q1 ≤ dVec c.succ * q1 := Nat.le_mul_of_pos_left q1 (hd1 c.succ); omega
        have hq0_le : q0 ≤ D_A := by
          have : q0 ≤ dVec 0 * q0 := Nat.le_mul_of_pos_left q0 (hd1 0); omega
        calc ((q1 : ℤ) * z1 - (q0 : ℤ) * z0).natAbs
            ≤ ((q1 : ℤ) * z1).natAbs + ((q0 : ℤ) * z0).natAbs := Int.natAbs_sub_le _ _
          _ = q1 * z1.natAbs + q0 * z0.natAbs := by simp [Int.natAbs_mul]
          _ ≤ D_A * D_v + D_A * D_v :=
              Nat.add_le_add (Nat.mul_le_mul hq1_le hz1_le) (Nat.mul_le_mul hq0_le hz0_le)
          _ = 2 * (D_A * D_v) := by ring
          _ ≤ 2 * (D_v ^ (p + 1) * D_v) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D_v hDA_le)
          _ = 2 * D_v ^ (p + 2) := by rw [← pow_succ]
          _ ≤ H * (H ^ eV p) ^ (p + 2) := Nat.mul_le_mul h2H (Nat.pow_le_pow_left hDv_le _)
          _ = H ^ eA p := by
              rw [eA_eq]; rw [← pow_mul, mul_comm (eV p), ← pow_succ', add_comm]
      · rw [hA_rc r c, mul_sub]
        simp only [Fin.val_succ, Fin.val_zero] at hz1_eq hz0_eq
        have h1 : (D_A : ℚ) * (vs.getD (c.val + 1) []).getD r.val 0 = (q1 : ℚ) * (z1 : ℚ) := by
          dsimp only [D_A]; rw [hq1]; push_cast
          calc (dVec c.succ : ℚ) * (q1 : ℚ) * (vs.getD (c.val + 1) []).getD r.val 0
              = (q1 : ℚ) * ((dVec c.succ : ℚ) * (vs.getD (c.val + 1) []).getD r.val 0) := by ring
            _ = (q1 : ℚ) * (z1 : ℚ) := by rw [hz1_eq]
        have h0 : (D_A : ℚ) * (vs.getD 0 []).getD r.val 0 = (q0 : ℚ) * (z0 : ℚ) := by
          dsimp only [D_A]; rw [hq0]; push_cast
          calc (dVec 0 : ℚ) * (q0 : ℚ) * (vs.getD 0 []).getD r.val 0
              = (q0 : ℚ) * ((dVec 0 : ℚ) * (vs.getD 0 []).getD r.val 0) := by ring
            _ = (q0 : ℚ) * (z0 : ℚ) := by rw [hz0_eq]
        rw [h1, h0]; push_cast; ring
    have hA_R : (Rat.castHom ℝ).mapMatrix (ratMatOfList p p A_simp) = simplexMatrix v_R := by
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, hA_rc r c,
        simplexMatrix_apply, v_R, Fin.val_succ, Fin.val_zero]
      push_cast; rfl
    have hA_det_ne : (ratMatOfList p p A_simp).det ≠ 0 := by
      intro h0
      have h1 := RingHom.map_det (Rat.castHom ℝ) (ratMatOfList p p A_simp)
      rw [h0, map_zero, hA_R] at h1
      exact hvsdet h1.symm
    have hinvA_bits : (p.factorial * (D_A * max (H ^ eA p) D_A) ^ p).size ≤ maxBits := by
      refine hbits_H (e := p * p + 2 * p * eA p) ?_ (eInvA_le_bitStep hp2)
      rw [max_eq_left hDA_H, pow_add]
      refine Nat.mul_le_mul hfac_H ?_
      calc (D_A * H ^ eA p) ^ p ≤ (H ^ eA p * H ^ eA p) ^ p :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hDA_H) p
        _ = H ^ (2 * p * eA p) := by rw [← pow_add, ← pow_mul]; congr 1; ring
    obtain ⟨hinvA_iff, hinvA_spec⟩ := ratInv_spec (p := p) (maxBits := maxBits) (D₀ := D_A)
      (B := H ^ eA p) A_simp hDA1 (one_le_pow₀ hH1) hA_bound hinvA_bits
    have hinvA_isSome := hinvA_iff.mp hA_det_ne
    cases hinvA_eq : ratInv maxBits p A_simp with
    | none => rw [hinvA_eq] at hinvA_isSome; simp at hinvA_isSome
    | some B_mat =>
      obtain ⟨hBlen, hBrow, hAB_Q, hBA_Q⟩ := hinvA_spec B_mat hinvA_eq
      -- Step 4: Cramer bound on `B_mat`, denominator clearing `D_L`, and lattice `L_rows`.
      obtain ⟨D_B, hDB1, hDB_le, hB_int⟩ :=
        ratInv_cramer_bound hAB_Q hDA1 (one_le_pow₀ hH1) hA_bound
      have hDB_H : D_B ≤ H ^ eB p := by
        rw [eB_eq]
        calc D_B ≤ p.factorial * (H ^ eA p) ^ p := hDB_le
          _ ≤ H ^ (p * p) * H ^ (p * eA p) := by
              rw [← pow_mul, mul_comm (eA p)]; exact Nat.mul_le_mul hfac_H le_rfl
          _ = H ^ (p * p + p * eA p) := (pow_add _ _ _).symm
          _ ≤ H ^ (p * p + (p + 1) * eA p) :=
              hH_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
      have hB_num_H : D_A * (p.factorial * (H ^ eA p) ^ p) ≤ H ^ eB p := by
        rw [eB_eq]
        calc D_A * (p.factorial * (H ^ eA p) ^ p)
            ≤ H ^ eA p * (H ^ (p * p) * H ^ (p * eA p)) := by
              rw [← pow_mul, mul_comm (eA p)]
              exact Nat.mul_le_mul hDA_H (Nat.mul_le_mul hfac_H le_rfl)
          _ = H ^ (p * p + (p + 1) * eA p) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
      let bary := (List.range p).map fun r =>
        ((List.range (p + 1)).foldl (fun acc k =>
          acc + (vs.getD k []).getD r 0) 0) / ((p + 1 : ℕ) : ℚ)
      let t_Q := ratMatMulVec p B_mat bary
      have hbary_rc : ∀ r : Fin p, ratVecOfList p bary r =
          (∑ k : Fin (p + 1), (vs.getD k.val []).getD r.val 0) / ((p + 1 : ℕ) : ℚ) := fun r => by
        simp only [ratVecOfList_apply, bary, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range, r.isLt, Option.map_some, Option.getD_some,
          range_foldl_add_eq_fin_sum]
      have hbary_int : ∀ r : Fin p, ∃ z : ℤ, z.natAbs ≤ H ^ (p + eA p + eV p) ∧
          (((p + 1) * D_A : ℕ) : ℚ) * ratVecOfList p bary r = (z : ℚ) := by
        intro r
        have hterm : ∀ k : Fin (p + 1), ∃ zk : ℤ, zk.natAbs ≤ D_A * D_v ∧
            (D_A : ℚ) * (vs.getD k.val []).getD r.val 0 = (zk : ℚ) := fun k => by
          obtain ⟨zk, hzk_le, hzk_eq⟩ := hdz k r
          obtain ⟨qk, hqk⟩ := Finset.dvd_prod_of_mem dVec (Finset.mem_univ k)
          refine ⟨(qk : ℤ) * zk, ?_, ?_⟩
          · have hqk_le : qk ≤ D_A := by
              have : qk ≤ dVec k * qk := Nat.le_mul_of_pos_left qk (hd1 k); omega
            rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hqk_le hzk_le
          · dsimp only [D_A]; rw [hqk]; push_cast
            calc (dVec k : ℚ) * (qk : ℚ) * (vs.getD k.val []).getD r.val 0
                = (qk : ℚ) * ((dVec k : ℚ) * (vs.getD k.val []).getD r.val 0) := by ring
              _ = (qk : ℚ) * (zk : ℚ) := by rw [hzk_eq]
        choose zks hzk_le hzk_eq using hterm
        refine ⟨∑ k : Fin (p + 1), zks k, ?_, ?_⟩
        · have habs : (∑ k : Fin (p + 1), zks k).natAbs ≤ ∑ k : Fin (p + 1), (zks k).natAbs := by
            have h := Finset.abs_sum_le_sum_abs zks Finset.univ
            simp only [Int.abs_eq_natAbs] at h; exact_mod_cast h
          calc (∑ k : Fin (p + 1), zks k).natAbs
              ≤ ∑ _k : Fin (p + 1), D_A * D_v :=
                le_trans habs (Finset.sum_le_sum fun k _ => hzk_le k)
            _ = (p + 1) * (D_A * D_v) := by simp
            _ ≤ H ^ p * (H ^ eA p * H ^ eV p) :=
                Nat.mul_le_mul hp1_H (Nat.mul_le_mul hDA_H hDv_le)
            _ = H ^ (p + eA p + eV p) := by rw [← pow_add, ← pow_add]; congr 1; ring
        · rw [hbary_rc r]
          have hp1_ne : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          calc (((p + 1) * D_A : ℕ) : ℚ) *
                ((∑ k : Fin (p + 1), (vs.getD k.val []).getD r.val 0) / ((p + 1 : ℕ) : ℚ))
              = ((p + 1 : ℕ) : ℚ) * (D_A : ℚ) *
                ((∑ k : Fin (p + 1), (vs.getD k.val []).getD r.val 0) / ((p + 1 : ℕ) : ℚ)) := by
                rw [Nat.cast_mul]
            _ = (D_A : ℚ) * ∑ k : Fin (p + 1), (vs.getD k.val []).getD r.val 0 := by field_simp
            _ = ∑ k : Fin (p + 1), (D_A : ℚ) * (vs.getD k.val []).getD r.val 0 := Finset.mul_sum ..
            _ = ∑ k : Fin (p + 1), (zks k : ℚ) := Finset.sum_congr rfl fun k _ => hzk_eq k
            _ = ((∑ k : Fin (p + 1), zks k : ℤ) : ℚ) := (Int.cast_sum ..).symm
      have htQ_int : ∀ r : Fin p, ∃ z : ℤ, z.natAbs ≤ H ^ eT p ∧
          ((D_B * ((p + 1) * D_A) : ℕ) : ℚ) * ratVecOfList p t_Q r = (z : ℚ) := by
        intro r
        have hvec := congrFun (ratVecOfList_ratMatMulVec p B_mat bary) r
        simp only [Matrix.mulVec, dotProduct] at hvec
        choose bZ hbZ_le hbZ_eq using hB_int
        choose yZ hyZ_le hyZ_eq using hbary_int
        refine ⟨∑ c : Fin p, bZ r c * yZ c, ?_, ?_⟩
        · have habs : (∑ c : Fin p, bZ r c * yZ c).natAbs ≤
              ∑ c : Fin p, (bZ r c * yZ c).natAbs := by
            have h := Finset.abs_sum_le_sum_abs (fun c : Fin p => bZ r c * yZ c) Finset.univ
            simp only [Int.abs_eq_natAbs] at h; exact_mod_cast h
          calc (∑ c : Fin p, bZ r c * yZ c).natAbs
              ≤ ∑ _c : Fin p, H ^ eB p * H ^ (p + eA p + eV p) :=
                le_trans habs (Finset.sum_le_sum fun c _ => by
                  rw [Int.natAbs_mul]
                  exact Nat.mul_le_mul (le_trans (hbZ_le r c) hB_num_H) (hyZ_le c))
            _ = p * (H ^ eB p * H ^ (p + eA p + eV p)) := by simp
            _ ≤ H ^ p * (H ^ eB p * H ^ (p + eA p + eV p)) :=
                Nat.mul_le_mul_right _ hp_H
            _ = H ^ eT p := by rw [eT_eq, ← pow_add, ← pow_add]; congr 1; ring
        · rw [hvec, Finset.mul_sum, Int.cast_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Int.cast_mul]
          calc ((D_B * ((p + 1) * D_A) : ℕ) : ℚ) *
                (ratMatOfList p p B_mat r c * ratVecOfList p bary c)
              = ((D_B : ℚ) * ratMatOfList p p B_mat r c) *
                ((((p + 1) * D_A : ℕ) : ℚ) * ratVecOfList p bary c) := by rw [Nat.cast_mul]; ring
            _ = (bZ r c : ℚ) * (yZ c : ℚ) := by rw [hbZ_eq r c, hyZ_eq c]
      have hDB_pDA_le : D_B * ((p + 1) * D_A) ≤ H ^ eT p := by
        rw [eT_eq]
        calc D_B * ((p + 1) * D_A) ≤ H ^ eB p * (H ^ p * H ^ eA p) :=
              Nat.mul_le_mul hDB_H (Nat.mul_le_mul hp1_H hDA_H)
          _ = H ^ (p + eB p + eA p) := by rw [← pow_add, ← pow_add]; congr 1; ring
          _ ≤ H ^ (2 * p + eB p + eA p + eV p) := hH_mono (by omega)
      have hDL_bits : ((H ^ eT p) ^ (p * p + p)).size ≤ maxBits :=
        hbits_H (e := eDL p) (by rw [eDL_eq, ← pow_mul, mul_comm]) (eDL_le_bitStep hp2)
      have hB_den : ∀ row ∈ B_mat, ∀ q ∈ row, q.den ≤ H ^ eT p := by
        intro row hrow q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hq
        have hr' : r < p := hBlen ▸ hr
        have hc' : c < p := hBrow _ (List.getElem_mem hr) ▸ hc
        obtain ⟨z, _, hz_eq⟩ := hB_int ⟨r, hr'⟩ ⟨c, hc'⟩
        have hent : ratMatOfList p p B_mat ⟨r, hr'⟩ ⟨c, hc'⟩ = B_mat[r][c] := by
          rw [ratMatOfList_apply]
          rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc]
        rw [hent] at hz_eq
        have hd_ne : (D_B : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDB1
        have hden := (rat_num_den_le_of_mul_eq hd_ne (by simpa using hz_eq)).2
        rw [Int.natAbs_natCast] at hden
        exact le_trans hden (le_trans hDB_H (hH_mono (by rw [eT_eq]; omega)))
      have htQ_den : ∀ q ∈ t_Q, q.den ≤ H ^ eT p := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hq
        have hr' : r < p := by simpa [t_Q, length_ratMatMulVec] using hr
        obtain ⟨z, _, hz_eq⟩ := htQ_int ⟨r, hr'⟩
        have hent : ratVecOfList p t_Q ⟨r, hr'⟩ = t_Q[r] := by
          rw [ratVecOfList_apply]; rw [List.getD_eq_getElem _ _ hr]
        rw [hent] at hz_eq
        have hd_ne : ((D_B * ((p + 1) * D_A) : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt (Nat.mul_pos hDB1 (Nat.mul_pos (Nat.succ_pos p) hDA1))
        have hden := (rat_num_den_le_of_mul_eq hd_ne (by simpa using hz_eq)).2
        rw [Int.natAbs_natCast] at hden
        exact le_trans hden hDB_pDA_le
      obtain ⟨hDL1, hDL_le, hDL_B, hDL_t⟩ := commonDenClamped_spec (maxBits := maxBits)
        (p := p) (D := H ^ eT p) B_mat t_Q hBlen hBrow (by simp [t_Q, length_ratMatMulVec])
        (one_le_pow₀ hH1) hB_den htQ_den hDL_bits
      let D_L := commonDenClamped maxBits B_mat t_Q
      have hDL_H : D_L ≤ H ^ eDL p := by
        dsimp only [D_L]; rw [eDL_eq]; rwa [← pow_mul, mul_comm (eT p)] at hDL_le
      -- Step 5: `L_rows`, `t_Z`, LLL reduction `B_red`, and Babai nearest-plane `y_Z`.
      let L_rows := (List.range p).map fun j =>
        (List.range p).map fun r => ((D_L : ℚ) * (B_mat.getD r []).getD j 0).num
      let t_Z := (List.range p).map fun r => ((D_L : ℚ) * t_Q.getD r 0).num
      have hL_eq_Q : ∀ j r : Fin p, ((intMatOfList p p L_rows j r : ℤ) : ℚ) =
          (D_L : ℚ) * ratMatOfList p p B_mat r j := fun j r => by
        simp only [intMatOfList_apply, L_rows, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range, j.isLt, r.isLt, Option.map_some, Option.getD_some,
          ratMatOfList_apply]
        have hr' : r.val < B_mat.length := hBlen.symm ▸ r.isLt
        have hc' : j.val < B_mat[r.val].length := (hBrow _ (List.getElem_mem hr')).symm ▸ j.isLt
        have h1 := (hDL_B _ (List.getElem_mem hr') _ (List.getElem_mem hc')).2
        simpa [List.getD_eq_getElem, hr', hc'] using h1
      have htZ_eq_Q : ∀ r : Fin p, ((t_Z.getD r.val 0 : ℤ) : ℚ) =
          (D_L : ℚ) * ratVecOfList p t_Q r := fun r => by
        simp only [t_Z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
          r.isLt, Option.map_some, Option.getD_some, ratVecOfList_apply]
        have hr' : r.val < t_Q.length := by simp [t_Q, length_ratMatMulVec, r.isLt]
        have h1 := (hDL_t _ (List.getElem_mem hr')).2
        simpa [List.getD_eq_getElem, hr'] using h1
      have hL_entry_le : ∀ j r : Fin p, (intMatOfList p p L_rows j r).natAbs ≤
          H ^ (eDL p + eB p) := fun j r => by
        obtain ⟨z, hz_le, hz_eq⟩ := hB_int r j
        have hq : ((intMatOfList p p L_rows j r : ℤ) : ℚ) * (D_B : ℚ) =
            (D_L : ℚ) * (z : ℚ) := by
          rw [hL_eq_Q j r]; calc _ = (D_L : ℚ) * ((D_B : ℚ) * ratMatOfList p p B_mat r j) := by ring
            _ = (D_L : ℚ) * (z : ℚ) := by rw [hz_eq]
        have hZ : intMatOfList p p L_rows j r * (D_B : ℤ) = (D_L : ℤ) * z := by
          exact_mod_cast hq
        have hnat := congrArg Int.natAbs hZ
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
        calc (intMatOfList p p L_rows j r).natAbs
            ≤ (intMatOfList p p L_rows j r).natAbs * D_B := Nat.le_mul_of_pos_right _ hDB1
          _ = D_L * z.natAbs := hnat
          _ ≤ H ^ eDL p * H ^ eB p := Nat.mul_le_mul hDL_H (le_trans hz_le hB_num_H)
          _ = H ^ (eDL p + eB p) := (pow_add _ _ _).symm
      have htZ_entry_le : ∀ r : Fin p, (t_Z.getD r.val 0).natAbs ≤ H ^ eTZ p := fun r => by
        obtain ⟨z, hz_le, hz_eq⟩ := htQ_int r
        have hq : ((t_Z.getD r.val 0 : ℤ) : ℚ) * ((D_B * ((p + 1) * D_A) : ℕ) : ℚ) =
            (D_L : ℚ) * (z : ℚ) := by
          rw [htZ_eq_Q r]
          calc _ = (D_L : ℚ) * (((D_B * ((p + 1) * D_A) : ℕ) : ℚ) * ratVecOfList p t_Q r) := by ring
            _ = (D_L : ℚ) * (z : ℚ) := by rw [hz_eq]
        have hZ : t_Z.getD r.val 0 * ((D_B * ((p + 1) * D_A) : ℕ) : ℤ) = (D_L : ℤ) * z := by
          exact_mod_cast hq
        have hnat := congrArg Int.natAbs hZ
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
        have hpos : 1 ≤ D_B * ((p + 1) * D_A) :=
          Nat.mul_pos hDB1 (Nat.mul_pos (Nat.succ_pos p) hDA1)
        calc (t_Z.getD r.val 0).natAbs
            ≤ (t_Z.getD r.val 0).natAbs * (D_B * ((p + 1) * D_A)) := Nat.le_mul_of_pos_right _ hpos
          _ = D_L * z.natAbs := hnat
          _ ≤ H ^ eDL p * H ^ eT p := Nat.mul_le_mul hDL_H hz_le
          _ = H ^ eTZ p := by rw [eTZ_eq, pow_add]
      -- `L_rows` is linearly independent over `ℝ`.
      let B_mat_R : Matrix (Fin p) (Fin p) ℝ := (Rat.castHom ℝ).mapMatrix (ratMatOfList p p B_mat)
      have hAB_R : simplexMatrix v_R * B_mat_R = 1 := by
        rw [← hA_R, ← map_mul ((Rat.castHom ℝ).mapMatrix), hAB_Q, map_one]
      have hBA_R : B_mat_R * simplexMatrix v_R = 1 := by
        rw [← hA_R, ← map_mul ((Rat.castHom ℝ).mapMatrix), hBA_Q, map_one]
      have hB_eq_inv : B_mat_R = (simplexMatrix v_R)⁻¹ := by
        have hinv := Matrix.nonsing_inv_mul (simplexMatrix v_R) (isUnit_iff_ne_zero.mpr hvsdet)
        calc B_mat_R = 1 * B_mat_R := (Matrix.one_mul _).symm
          _ = ((simplexMatrix v_R)⁻¹ * simplexMatrix v_R) * B_mat_R := by rw [hinv]
          _ = (simplexMatrix v_R)⁻¹ * (simplexMatrix v_R * B_mat_R) := Matrix.mul_assoc ..
          _ = (simplexMatrix v_R)⁻¹ := by rw [hAB_R, Matrix.mul_one]
      have hL_li : LinearIndependent ℝ (listRealRows p L_rows) := by
        have hrow : (fun i : Fin p => WithLp.ofLp (listRealRows p L_rows i)) =
            fun i => ((D_L : ℝ) • B_mat_Rᵀ) i := by
          funext i r
          simp only [listRealRows_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
            B_mat_R, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
          have h := congrArg (Rat.cast : ℚ → ℝ) (hL_eq_Q i r)
          simpa [intMatOfList_apply] using h
        have hdet_ne : ((D_L : ℝ) • B_mat_Rᵀ).det ≠ 0 := by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
          have hBdet : B_mat_R.det ≠ 0 := by
            intro h0; have h1 := congrArg Matrix.det hAB_R
            rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact zero_ne_one h1
          exact mul_ne_zero (pow_ne_zero p (by exact_mod_cast Nat.ne_of_gt hDL1)) hBdet
        have hli_ofLp : LinearIndependent ℝ (WithLp.ofLp ∘ listRealRows p L_rows) := by
          change LinearIndependent ℝ (fun i : Fin p => WithLp.ofLp (listRealRows p L_rows i))
          rw [hrow]
          exact Matrix.linearIndependent_row_iff_isUnit.mpr
            ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
        exact hli_ofLp.of_comp (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap
      -- Bound `listSqNormSum p L_rows ≤ H ^ eS p` so `lllFuel` does not truncate!
      have hSq_le : listSqNormSum p L_rows ≤ H ^ eS p := by
        have hR : (listSqNormSum p L_rows : ℝ) ≤ ((H ^ eS p : ℕ) : ℝ) := by
          rw [listSqNormSum_eq]
          have hrow_sq : ∀ i : Fin p, ‖listRealRows p L_rows i‖ ^ 2 ≤
              ((p * (H ^ (eDL p + eB p)) ^ 2 : ℕ) : ℝ) := fun i => by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ r : Fin p, ‖listRealRows p L_rows i r‖ ^ 2
                ≤ ∑ _r : Fin p, ((H ^ (eDL p + eB p) : ℕ) : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  rw [listRealRows_apply, Real.norm_eq_abs]
                  have ha : |((L_rows.getD i.val []).getD r.val 0 : ℝ)| =
                      (((intMatOfList p p L_rows i r).natAbs : ℕ) : ℝ) := by
                    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp [intMatOfList_apply]
                  rw [ha]
                  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL_entry_le i r) 2
              _ = ((p * (H ^ (eDL p + eB p)) ^ 2 : ℕ) : ℝ) := by simp
          calc ∑ i : Fin p, ‖listRealRows p L_rows i‖ ^ 2
              ≤ ∑ _i : Fin p, ((p * (H ^ (eDL p + eB p)) ^ 2 : ℕ) : ℝ) :=
                Finset.sum_le_sum fun i _ => hrow_sq i
            _ = ((p * (p * (H ^ (eDL p + eB p)) ^ 2) : ℕ) : ℝ) := by simp
            _ ≤ ((H ^ eS p : ℕ) : ℝ) := by
                exact_mod_cast (show p * (p * (H ^ (eDL p + eB p)) ^ 2) ≤ H ^ eS p by
                  rw [eS_eq]
                  calc p * (p * (H ^ (eDL p + eB p)) ^ 2)
                      ≤ H ^ p * (H ^ p * H ^ (2 * eDL p + 2 * eB p)) := by
                        rw [← pow_mul H]
                        refine Nat.mul_le_mul hp_H (Nat.mul_le_mul hp_H (hH_mono (by omega)))
                    _ = H ^ (2 * p + 2 * eDL p + 2 * eB p) := by
                        rw [← pow_add, ← pow_add]; congr 1; ring)
        exact_mod_cast hR
      have hS0_le : max 1 (listSqNormSum p L_rows) ≤ H ^ eS p :=
        max_le (one_le_pow₀ hH1) hSq_le
      have hSq_size : (listSqNormSum p L_rows).size ≤ maxBits :=
        hbits_H hSq_le (eS_le_bitStep hp2)
      let lllFuelCap := p + 2 * (3 * (maxBits + 1) * (p * (p - 1) / 2) + 1)
      let lllFuel := min lllFuelCap (p + 2 * (lllSwapBudget p (listSqNormSum p L_rows) + 1))
      have hfuel_eq : p + 2 * (lllSwapBudget p (listSqNormSum p L_rows) + 1) ≤ lllFuel := by
        dsimp only [lllFuel, lllFuelCap]; rw [lllSwapBudget_eq]
        refine le_min ?_ le_rfl
        have h1 : (listSqNormSum p L_rows).size + 1 ≤ maxBits + 1 := Nat.add_le_add_right hSq_size 1
        have h2 : 3 * ((listSqNormSum p L_rows).size + 1) * (p * (p - 1) / 2) ≤
            3 * (maxBits + 1) * (p * (p - 1) / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h1)
        omega
      let S₀ := max 1 (listSqNormSum p L_rows)
      let Q₀ := S₀ ^ (p * p)
      have hQ0_le : Q₀ ≤ H ^ eQ p := by
        dsimp only [Q₀]; rw [eQ_eq]
        calc S₀ ^ (p * p) ≤ (H ^ eS p) ^ (p * p) := Nat.pow_le_pow_left hS0_le _
          _ = H ^ (p * p * eS p) := by rw [← pow_mul, mul_comm]
      have hS0_le_Q0 : S₀ ≤ Q₀ := by
        dsimp only [Q₀]
        have hpp : 1 ≤ p * p := Nat.mul_pos (by omega) (by omega)
        exact le_trans (by simp) (Nat.pow_le_pow_right (le_max_left 1 _) hpp)
      have hα_H : 3 * (p + 1) * Q₀ ^ 2 ≤ H ^ (2 + p + 2 * eQ p) := by
        calc 3 * (p + 1) * Q₀ ^ 2 ≤ H ^ 2 * H ^ p * (H ^ eQ p) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul h3_H hp1_H) (Nat.pow_le_pow_left hQ0_le 2)
          _ = H ^ (2 + p + 2 * eQ p) := by
              rw [← pow_mul H (eQ p) 2, ← pow_add H, ← pow_add H]; congr 1; ring
      have hLLL_bits : (lllMaxScalar p S₀).size ≤ maxBits := by
        refine hbits_H (e := eNP p) ?_ (by rw [bitStep_eq]; omega)
        rw [lllMaxScalar_eq, eNP_eq]
        have hM : p * Q₀ + S₀ ≤ H ^ (1 + p + eQ p) := by
          calc p * Q₀ + S₀ ≤ p * Q₀ + p * Q₀ :=
                Nat.add_le_add_left (le_trans hS0_le_Q0 (Nat.le_mul_of_pos_left Q₀ (by omega))) _
            _ = 2 * p * Q₀ := by ring
            _ ≤ H * H ^ p * H ^ eQ p := Nat.mul_le_mul (Nat.mul_le_mul h2H hp_H) hQ0_le
            _ = H ^ (1 + p + eQ p) := by rw [← pow_succ' H, ← pow_add H]; congr 1; ring
        have hR : (3 * (p + 1) * Q₀ ^ 2) ^ p * (p * Q₀ + S₀) ≤
            H ^ (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p) := by
          calc _ ≤ (H ^ (2 + p + 2 * eQ p)) ^ p * H ^ (1 + p + eQ p) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hα_H p) hM
            _ = H ^ (p * (2 + p + 2 * eQ p) + (1 + p + eQ p)) := by
                rw [← pow_mul H, ← pow_add H, mul_comm _ p]
            _ ≤ H ^ (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p) := hH_mono (by omega)
        calc Q₀ * ((3 * (p + 1) * Q₀ ^ 2) ^ p * (p * Q₀ + S₀)) ^ 2
            ≤ H ^ eQ p * (H ^ (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p)) ^ 2 :=
              Nat.mul_le_mul hQ0_le (Nat.pow_le_pow_left hR 2)
          _ = H ^ (eQ p + 2 * (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p)) := by
              rw [← pow_mul H _ 2, ← pow_add H, mul_comm _ 2]
      obtain ⟨hBred_rect, hBred_red, hBred_li, hBred_span, hBred_pot, hBred_dp, hBred_norm⟩ :=
        listLLLClamped_spec (p := p) (maxBits := maxBits) (fuel := lllFuel) L_rows
          hL_li hfuel_eq hLLL_bits
      let B_red := listLLLClamped maxBits p lllFuel L_rows
      have hNP_bits : (Q₀ * ((3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p +
          (p + 1) * Q₀) ^ 2).size ≤ maxBits := by
        refine hbits_H (e := eNP p) ?_ (by rw [bitStep_eq]; omega)
        rw [eNP_eq]
        have h1 : (3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p + (p + 1) * Q₀ ≤
            H ^ (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p) := by
          have hQ0_pos : 1 ≤ Q₀ := one_le_pow₀ (le_max_left 1 _)
          have hA_pos : 1 ≤ (3 * (p + 1) * Q₀ ^ 2) ^ p :=
            one_le_pow₀ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos p))
              (one_le_pow₀ hQ0_pos))
          have hT_pos : 1 ≤ H ^ eTZ p := one_le_pow₀ hH1
          have hle1 : (p + 1) * Q₀ ≤ (3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p * Q₀ := by
            calc (p + 1) * Q₀ = 1 * (p + 1) * 1 * Q₀ := by ring
              _ ≤ (3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p * Q₀ :=
                Nat.mul_le_mul_right Q₀ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hA_pos) hT_pos)
          have hle2 : (3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p ≤
              (3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p * Q₀ :=
            Nat.le_mul_of_pos_right _ hQ0_pos
          calc (3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p + (p + 1) * Q₀
              ≤ 2 * ((3 * (p + 1) * Q₀ ^ 2) ^ p * (p + 1) * H ^ eTZ p * Q₀) := by omega
            _ ≤ H * ((H ^ (2 + p + 2 * eQ p)) ^ p * H ^ p * H ^ eTZ p * H ^ eQ p) :=
                Nat.mul_le_mul h2H (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.pow_le_pow_left hα_H p) hp1_H) le_rfl) hQ0_le)
            _ = H ^ (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p) := by
                rw [← pow_mul H _ p, mul_comm _ p, ← pow_add H, ← pow_add H, ← pow_add H,
                  ← pow_succ' H]
                congr 1; ring
        calc Q₀ * _ ^ 2 ≤ H ^ eQ p * (H ^ (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p)) ^ 2 :=
              Nat.mul_le_mul hQ0_le (Nat.pow_le_pow_left h1 2)
          _ = H ^ (eQ p + 2 * (1 + p * (2 + p + 2 * eQ p) + p + eTZ p + eQ p)) := by
              rw [← pow_mul H _ 2, ← pow_add H, mul_comm _ 2]
      obtain ⟨hy_len, ⟨e_y, hy_span⟩, hy_np⟩ := listNearestPlaneClamped_spec (p := p)
        (maxBits := maxBits) (Q₀ := Q₀) (T_max := H ^ eTZ p) B_red t_Z
        hBred_li hBred_pot hBred_dp hBred_norm (one_le_pow₀ (le_max_left 1 _))
        (one_le_pow₀ hH1) htZ_entry_le hNP_bits
      -- Step 6: Unimodular change-of-basis `U_int, W_int` between `B_red` and `L_rows`.
      obtain ⟨U_int, W_int, hBL, hLB, hUW_int, hWU_int⟩ :=
        equal_span_unimodular B_red L_rows hL_li hBred_span
      let y_Z := listNearestPlaneClamped maxBits p B_red t_Z
      let y_Q := (List.range p).map fun r => (y_Z.getD r 0 : ℚ)
      let x0_Q := (ratMatMulVec p A_simp y_Q).map fun q => q / (D_L : ℚ)
      let x0_Z := x0_Q.map Rat.num
      -- Compute `x0_Q = (U_intᵀ *ᵥ e_y : Fin p → ℤ)` (integral!)
      let m_Z : Fin p → ℤ := (U_intᵀ).mulVec e_y
      have hy_Q_eq : ratVecOfList p y_Q = (D_L : ℚ) •
          (ratMatOfList p p B_mat).mulVec (fun j => (m_Z j : ℚ)) := by
        ext r
        have hyr := congrFun hy_span r
        simp only [intVecOfList_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyr
        have h1 : ratVecOfList p y_Q r = ((y_Z.getD r.val 0 : ℤ) : ℚ) := by
          simp only [ratVecOfList_apply, y_Q, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range, r.isLt, Option.map_some, Option.getD_some]
        rw [h1, hyr]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        have hB_exp : ∀ k : Fin p, ((B_red.getD k.val []).getD r.val 0 : ℚ) =
            ∑ j : Fin p, (U_int k j : ℚ) * ((D_L : ℚ) * ratMatOfList p p B_mat r j) := fun k => by
          have hkr := congrFun (congrFun hBL k) r
          simp only [intMatOfList_apply, Matrix.mul_apply] at hkr
          have hq := congrArg (Int.cast : ℤ → ℚ) hkr
          push_cast at hq
          rw [hq]
          refine Finset.sum_congr rfl fun j _ => by
            rw [← hL_eq_Q j r]; simp [intMatOfList_apply]
        push_cast
        simp_rw [hB_exp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmj : (m_Z j : ℚ) = ∑ k : Fin p, (U_int k j : ℚ) * (e_y k : ℚ) := by
          simp only [m_Z, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; push_cast; rfl
        rw [hmj, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hx0_Q_eq : ∀ r : Fin p, x0_Q.getD r.val 0 = (m_Z r : ℚ) := fun r => by
        have hlen : (ratMatMulVec p A_simp y_Q).length = p := length_ratMatMulVec _ _ _
        simp only [x0_Q, List.getD_eq_getElem?_getD, List.getElem?_map]
        have hr_lt : r.val < (ratMatMulVec p A_simp y_Q).length := hlen.symm ▸ r.isLt
        rw [List.getElem?_eq_getElem hr_lt, Option.map_some, Option.getD_some]
        have hm := congrFun (ratVecOfList_ratMatMulVec p A_simp y_Q) r
        rw [ratVecOfList_apply] at hm
        rw [List.getD_eq_getElem _ _ hr_lt] at hm
        rw [hm, hy_Q_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAB_Q, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul]
        have hDL_ne : (D_L : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDL1
        field_simp
      have hx0_den1 : x0_Q.all (fun q => q.den == 1) = true := by
        rw [List.all_eq_true]
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hq
        have hr' : r < p := by simpa [x0_Q, length_ratMatMulVec] using hr
        have hq' := hx0_Q_eq ⟨r, hr'⟩
        rw [List.getD_eq_getElem _ _ hr] at hq'
        rw [hq']; simp
      have hx0_Z_eq : ∀ r : Fin p, x0_Z.getD r.val 0 = m_Z r := fun r => by
        have hr_lt : r.val < x0_Q.length := by simp [x0_Q, length_ratMatMulVec, r.isLt]
        simp only [x0_Z, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hr_lt, Option.map_some, Option.getD_some]
        have hq := hx0_Q_eq r
        rw [List.getD_eq_getElem _ _ hr_lt] at hq
        rw [hq]; exact Rat.num_intCast _
      -- Check if `x0_Z` is already feasible!
      dsimp only
      rw [hsimp_eq]
      dsimp only
      rw [hinvA_eq]
      dsimp only
      split_ifs with hif
      · exact ⟨by simp, by simp, fun _ => Or.inl rfl⟩
      · have hx0_ok : ¬ checkIntPoint cur x0_Z = true := fun h => hif (by
          change (x0_Q.all (fun q => q.den == 1) && checkIntPoint cur x0_Z) = true
          rw [hx0_den1, h]; rfl)
        -- Step 7: `x0_Z` is not in `P(cur)`, so by `max_det_simplex_sandwich` `‖y_Z - t_Z‖ > r_in`.
        have hsnd := max_det_simplex_sandwich (sys := cur) (by omega) hb v_R hv_vert hvsdet
          hv_max_all
        obtain ⟨houter_sand, hinner_sand, hbary_sand, hT_bary⟩ := hsnd
        let bary_R : Fin p → ℝ := fun r => (ratVecOfList p bary r : ℝ)
        have hbary_R_eq : bary_R = v_R 0 + (simplexMatrix v_R).mulVec
            (fun _ : Fin p => (1 : ℝ) / ((p + 1 : ℕ) : ℝ)) := by
          rw [hbary_sand]; funext r
          simp only [bary_R, hbary_rc r, v_R]; push_cast; rfl
        have hdiff_B : ∀ x : Fin p → ℝ,
            B_mat_R.mulVec x - B_mat_R.mulVec bary_R =
            (simplexMatrix v_R)⁻¹.mulVec (x - v_R 0) -
              fun _ : Fin p => (1 : ℝ) / ((p + 1 : ℕ) : ℝ) := fun x => by
          rw [hB_eq_inv, ← Matrix.mulVec_sub]
          have hsub : x - bary_R = (x - v_R 0) - (bary_R - v_R 0) := by abel
          rw [hsub, Matrix.mulVec_sub, hbary_R_eq, hT_bary]
        have htZ_euc : listIntToEuc p t_Z = WithLp.toLp 2 ((D_L : ℝ) • B_mat_R.mulVec bary_R) := by
          ext r
          simp only [listIntToEuc_apply, Pi.smul_apply, smul_eq_mul, B_mat_R, Matrix.mulVec,
            dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, bary_R]
          have h1 := congrArg (Rat.cast : ℚ → ℝ) (htZ_eq_Q r)
          have h2 := congrFun (ratVecOfList_ratMatMulVec p B_mat bary) r
          rw [h2] at h1
          simp only [Matrix.mulVec, dotProduct] at h1
          push_cast at h1; exact h1
        have hyZ_euc : listIntToEuc p y_Z =
            WithLp.toLp 2 ((D_L : ℝ) • B_mat_R.mulVec (fun j => (m_Z j : ℝ))) := by
          ext r
          simp only [listIntToEuc_apply, Pi.smul_apply, smul_eq_mul, B_mat_R, Matrix.mulVec,
            dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
          have h1 := congrFun hy_Q_eq r
          have h2 : ratVecOfList p y_Q r = (y_Z.getD r.val 0 : ℚ) := by
            simp only [ratVecOfList_apply, y_Q, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range, r.isLt, Option.map_some, Option.getD_some]
          rw [h2] at h1
          have h3 := congrArg (Rat.cast : ℚ → ℝ) h1
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h3
          push_cast at h3; exact h3
        have hfar : (D_L : ℝ) / ((p * (p + 1) : ℕ) : ℝ) ≤
            ‖listIntToEuc p y_Z - listIntToEuc p t_Z‖ := by
          by_contra hlt
          push Not at hlt
          let u_y := (simplexMatrix v_R)⁻¹.mulVec ((fun j => (m_Z j : ℝ)) - v_R 0)
          have hdiff_y : listIntToEuc p y_Z - listIntToEuc p t_Z =
              (D_L : ℝ) • (WithLp.toLp 2 u_y -
                WithLp.toLp 2 (fun _ : Fin p => (1 : ℝ) / ((p + 1 : ℕ) : ℝ))) := by
            rw [hyZ_euc, htZ_euc]; ext r
            have hd := congrFun (hdiff_B (fun j => (m_Z j : ℝ))) r
            simp only [Pi.sub_apply] at hd
            simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, u_y]
            rw [← mul_sub, hd]
          rw [hdiff_y, norm_smul, Real.norm_of_nonneg (by positivity)] at hlt
          have hDL_posR : (0 : ℝ) < (D_L : ℝ) := by exact_mod_cast hDL1
          have hu_le : ‖WithLp.toLp 2 u_y -
              WithLp.toLp 2 (fun _ : Fin p => (1 : ℝ) / ((p + 1 : ℕ) : ℝ))‖ ≤
              (1 : ℝ) / ((p * (p + 1) : ℕ) : ℝ) := by
            have hmul : (D_L : ℝ) * ‖WithLp.toLp 2 u_y -
                WithLp.toLp 2 (fun _ : Fin p => (1 : ℝ) / ((p + 1 : ℕ) : ℝ))‖ ≤
                (D_L : ℝ) * ((1 : ℝ) / ((p * (p + 1) : ℕ) : ℝ)) := by
              rw [mul_one_div]; exact le_of_lt hlt
            exact le_of_mul_le_mul_left hmul hDL_posR
          have hm_poly := hinner_sand u_y hu_le
          have hm_eq : v_R 0 + (simplexMatrix v_R).mulVec u_y = fun j => (m_Z j : ℝ) := by
            dsimp only [u_y]
            rw [Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hvsdet), Matrix.one_mulVec]
            abel
          rw [hm_eq, inPolyhedron_iff] at hm_poly
          have hchk : checkIntPoint cur x0_Z = true := by
            rw [checkIntPoint_eq_true]
            intro r hr
            have hR := hm_poly r hr
            have hcast : ((∑ j : Fin p, r.1.getD j.val 0 * x0_Z.getD j.val 0 : ℤ) : ℝ) ≤
                (r.2 : ℝ) := by
              push_cast; simp_rw [hx0_Z_eq]; exact hR
            exact_mod_cast hcast
          exact hx0_ok hchk
        -- Steps 8–9: delegate unimodular inversion, bit bounds, and flatness slicing.
        have hbary_abs : ∀ j : Fin p,
            |(ratVecOfList p bary j : ℝ)| ≤ ((H ^ eV p : ℕ) : ℝ) := fun j => by
          rw [hbary_rc j, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
          rw [div_le_iff₀ (by positivity)]
          calc |∑ k : Fin (p + 1), ((vs.getD k.val []).getD j.val 0 : ℝ)|
              ≤ ∑ k : Fin (p + 1), |((vs.getD k.val []).getD j.val 0 : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin (p + 1), ((H ^ eV p : ℕ) : ℝ) := Finset.sum_le_sum fun k _ =>
                le_trans (rat_cast_abs_le_of_mul_eq (hd1 k) (hdz k j))
                  (Nat.cast_le.mpr hDv_le)
            _ = ((H ^ eV p : ℕ) : ℝ) * ((p : ℝ) + 1) := by simp; ring
        exact expandCase2b_far_complete hb hp2 hvars hrows hdesc hbf hexp
          hDL1 hDA1 hQ0_le hBred_red hBred_li hBred_norm hBL hLB hUW_int hWU_int
          hL_eq_Q hAB_Q hA_bound hbary_abs htZ_euc hdiff_B (fun x hx => (houter_sand x hx).2)
          hy_np hfar

end

end Papers.arxiv_2312_01804
