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

public import Papers.arxiv_2312_01804.LenstraSolverCase2b
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completeness of the Clamped Lenstra ILP Solver

This module proves Case 2a lower-dimensional hyperplane reduction completeness, combines Cases 0,
1, 2a, and 2b into `lenstraExpandNode_complete`, establishes the DFS worklist subtree invariant
`lenstraWorklist_subtree_spec`, and proves the headline equivalence `ilpFeasible_iff_lenstraDecider`
for all bounded integer linear systems with budget at least `lenstraBudget p m`.
-/

namespace Papers.arxiv_2312_01804

public section

/-- Soundness, completeness, and Cramer bit-length bound for `enumVertices`. -/
theorem enumVertices_spec {maxBits cap : ℕ} (sys : IntLinearSystem)
    (hcap : (sys.rows.length + 1) ^ sys.numVars ≤ cap)
    (hbits : (sys.numVars.factorial * (2 ^ maxSysBits sys) ^ sys.numVars).size ≤ maxBits) :
    let p := sys.numVars
    let H := 2 ^ maxSysBits sys
    let D_v := p.factorial * H ^ p
    let verts := enumVertices maxBits cap sys
    verts.length ≤ (sys.rows.length + 1) ^ p ∧
    (∀ v ∈ verts, v.length = p ∧
      IsVertex sys (fun j : Fin p => (v.getD j.val 0 : ℝ)) ∧
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ D_v ∧ ∀ j : Fin p,
        ∃ z : ℤ, z.natAbs ≤ D_v ∧ (d : ℚ) * v.getD j.val 0 = (z : ℚ)) ∧
    ∀ u : Fin p → ℝ, IsVertex sys u →
      ∃ v ∈ verts, ∀ j : Fin p, ((v.getD j.val 0 : ℚ) : ℝ) = u j := by
  let p := sys.numVars
  let m := sys.rows.length
  let H := 2 ^ maxSysBits sys
  let D_v := p.factorial * H ^ p
  have hH1 : 1 ≤ H := Nat.one_le_two_pow
  have hrow_bound : ∀ idx : ℕ, ∀ c : Fin p,
      ((sys.rows.getD idx ([], 0)).1.getD c.val 0).natAbs ≤ H ∧
      ((sys.rows.getD idx ([], 0)).2).natAbs ≤ H := by
    intro idx c
    by_cases hidx : idx < m
    · rw [List.getD_eq_getElem _ _ hidx]
      have hmem := List.getElem_mem hidx
      obtain ⟨hr2, hr1⟩ := entry_size_le_maxSysBits sys hmem
      refine ⟨?_, le_of_lt (Nat.size_le.mp hr2)⟩
      by_cases hc : c.val < sys.rows[idx].1.length
      · rw [List.getD_eq_getElem _ _ hc]
        exact le_of_lt (Nat.size_le.mp (hr1 _ (List.getElem_mem hc)))
      · rw [List.getD_eq_default _ _ (not_lt.mp hc)]; simp
    · rw [List.getD_eq_default _ _ (not_lt.mp hidx)]; simp
  have hsolve_props : ∀ idxs : List ℕ,
      let A := (List.range p).map fun r =>
        let row := (sys.rows.getD (idxs.getD r 0) ([], 0)).1
        (List.range p).map fun c => (row.getD c 0 : ℚ)
      let b := (List.range p).map fun r => ((sys.rows.getD (idxs.getD r 0) ([], 0)).2 : ℚ)
      ((ratMatOfList p p A).det ≠ 0 ↔ (solveRowSubset maxBits sys idxs).isSome) ∧
      ∀ v, solveRowSubset maxBits sys idxs = some v →
        v.length = p ∧ (ratMatOfList p p A).mulVec (ratVecOfList p v) = ratVecOfList p b ∧
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ D_v ∧ ∀ j : Fin p,
          ∃ z : ℤ, z.natAbs ≤ D_v ∧ (d : ℚ) * v.getD j.val 0 = (z : ℚ) := by
    intro idxs
    let A := (List.range p).map fun r =>
      let row := (sys.rows.getD (idxs.getD r 0) ([], 0)).1
      (List.range p).map fun c => (row.getD c 0 : ℚ)
    let b := (List.range p).map fun r => ((sys.rows.getD (idxs.getD r 0) ([], 0)).2 : ℚ)
    have hA_ent : ∀ r c : Fin p, ratMatOfList p p A r c =
        ((sys.rows.getD (idxs.getD r.val 0) ([], 0)).1.getD c.val 0 : ℚ) := by
      intro r c; simp only [ratMatOfList_apply]
      rw [List.getD_eq_getElem (l := A) _ (by simp [A, r.isLt])]
      dsimp only [A]
      rw [List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range]
    have hb_ent : ∀ r : Fin p,
        ratVecOfList p b r = ((sys.rows.getD (idxs.getD r.val 0) ([], 0)).2 : ℚ) := by
      intro r; simp only [ratVecOfList_apply]
      rw [List.getD_eq_getElem (l := b) _ (by simp [b, r.isLt])]
      dsimp only [b]; rw [List.getElem_map, List.getElem_range]
    have hM_b : ∀ r c : Fin p,
        ∃ z : ℤ, z.natAbs ≤ H ∧ (1 : ℚ) * ratMatOfList p p A r c = (z : ℚ) := fun r c =>
      ⟨_, (hrow_bound (idxs.getD r.val 0) c).1, by rw [one_mul, hA_ent]⟩
    have hb_b : ∀ r : Fin p,
        ∃ z : ℤ, z.natAbs ≤ H ∧ (1 : ℚ) * ratVecOfList p b r = (z : ℚ) := fun r =>
      ⟨_, by
        have := (hrow_bound (idxs.getD r.val 0) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩).2
        exact this, by rw [one_mul, hb_ent]⟩
    obtain ⟨hiff, hsol⟩ := ratSolve_spec A b le_rfl hH1 hM_b hb_b
      (by simpa [one_mul] using hbits)
    refine ⟨hiff, fun v hv => ?_⟩
    obtain ⟨hvlen, hvmul⟩ := hsol v hv
    have hdet_ne : (ratMatOfList p p A).det ≠ 0 := by
      have hv' : ratSolve maxBits p A b = some v := hv
      exact hiff.mpr (by rw [hv']; rfl)
    -- Cramer's rule over `ℤ` gives denominator `d = |det A_Z| ≤ p! * H^p` and numerators `≤ D_v`.
    let A_Z : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun r c =>
      (sys.rows.getD (idxs.getD r.val 0) ([], 0)).1.getD c.val 0
    let b_Z : Fin p → ℤ := fun r => (sys.rows.getD (idxs.getD r.val 0) ([], 0)).2
    have hA_cast : ratMatOfList p p A = (Int.castRingHom ℚ).mapMatrix A_Z := by
      ext r c; simp [hA_ent, A_Z]
    have hb_cast : ratVecOfList p b = fun r => (b_Z r : ℚ) := by
      ext r; simp [hb_ent, b_Z]
    have hdet_cast : (ratMatOfList p p A).det = (A_Z.det : ℚ) := by
      rw [hA_cast, ← RingHom.map_det]; rfl
    have hdetZ_ne : A_Z.det ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero] at hdet_cast; exact hdet_ne hdet_cast
    have hd_pos : 1 ≤ A_Z.det.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdetZ_ne)
    have hd_le : A_Z.det.natAbs ≤ D_v :=
      natAbs_det_le_factorial_mul_pow A_Z (fun r c => (hrow_bound _ c).1)
    refine ⟨hvlen, hvmul, A_Z.det.natAbs, hd_pos, hd_le, fun j => ?_⟩
    have hcram : (A_Z.det : ℚ) * v.getD j.val 0 = (A_Z.cramer b_Z j : ℚ) := by
      have h1 : (ratMatOfList p p A).adjugate.mulVec
          ((ratMatOfList p p A).mulVec (ratVecOfList p v)) =
          (ratMatOfList p p A).det • ratVecOfList p v := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 := congrFun h1 j
      rw [hvmul, Pi.smul_apply, smul_eq_mul, hdet_cast, ← Matrix.cramer_eq_adjugate_mulVec] at h2
      rw [ratVecOfList_apply] at h2
      rw [← h2, Matrix.cramer_apply, Matrix.cramer_apply, hA_cast, hb_cast]
      have hupd : ((Int.castRingHom ℚ).mapMatrix A_Z).updateCol j (fun r => (b_Z r : ℚ)) =
          (Int.castRingHom ℚ).mapMatrix (A_Z.updateCol j b_Z) := by
        ext r c; by_cases h : c = j <;> simp [h]
      rw [hupd, ← RingHom.map_det]; rfl
    have hcram_bound : (A_Z.cramer b_Z j).natAbs ≤ D_v := by
      rw [Matrix.cramer_apply]
      refine natAbs_det_le_factorial_mul_pow _ fun r c => ?_
      by_cases h : c = j
      · subst h; simp only [Matrix.updateCol_self]
        exact (hrow_bound (idxs.getD r.val 0) c).2
      · simp only [Matrix.updateCol_ne h]
        exact (hrow_bound (idxs.getD r.val 0) c).1
    rcases Int.natAbs_eq A_Z.det with hpos | hneg
    · refine ⟨A_Z.cramer b_Z j, hcram_bound, ?_⟩
      have : (A_Z.det.natAbs : ℚ) = (A_Z.det : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) hpos; simpa using this.symm
      rw [this]; exact hcram
    · refine ⟨-(A_Z.cramer b_Z j), by simpa using hcram_bound, ?_⟩
      have : (A_Z.det.natAbs : ℚ) = -(A_Z.det : ℚ) := by
        have h1 : (A_Z.det : ℚ) = -((A_Z.det.natAbs : ℕ) : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) hneg
          simpa only [Int.cast_neg, Int.cast_natCast] using this
        linarith
      rw [this, neg_mul, hcram, Int.cast_neg]
  obtain ⟨htuples_len, htuples_sound, htuples_comp⟩ := incrTuplesClamped_spec (m := m) (p := p) hcap
  set rawVerts := (incrTuplesClamped cap m p).filterMap fun idxs =>
    match solveRowSubset maxBits sys idxs with
    | none => none
    | some v => if checkRatPoint sys v then some v else none
  have hraw_len : rawVerts.length ≤ (m + 1) ^ p :=
    le_trans (List.length_filterMap_le _ _) htuples_len
  have htake_eq : enumVertices maxBits cap sys = rawVerts := by
    rw [enumVertices_eq]
    exact List.take_of_length_le (le_trans hraw_len hcap)
  refine ⟨by rw [htake_eq]; exact hraw_len, ?_, ?_⟩
  · intro v hv
    rw [htake_eq] at hv
    simp only [rawVerts, List.mem_filterMap] at hv
    obtain ⟨idxs, hidxs_mem, hmatch⟩ := hv
    obtain ⟨hidxs_len, hidxs_lt, _⟩ := htuples_sound idxs hidxs_mem
    cases hs : solveRowSubset maxBits sys idxs with
    | none => simp [hs] at hmatch
    | some v' =>
      simp only [hs] at hmatch
      split_ifs at hmatch with hchk
      · cases hmatch
        obtain ⟨hiff, hsol⟩ := hsolve_props idxs
        obtain ⟨hvlen, hvmul, d, hd1, hdle, hdz⟩ := hsol v hs
        set A_l := (List.range p).map fun r =>
          (List.range p).map fun c => ((sys.rows.getD (idxs.getD r 0) ([], 0)).1.getD c 0 : ℚ)
        set b_l := (List.range p).map fun r => ((sys.rows.getD (idxs.getD r 0) ([], 0)).2 : ℚ)
        have hdet_ne : (ratMatOfList p p A_l).det ≠ 0 := hiff.mpr (by simp [hs])
        have hS_lt : ∀ r : Fin p, idxs.getD r.val 0 < m := fun r => by
          rw [List.getD_eq_getElem _ _ (hidxs_len.symm ▸ r.isLt)]
          exact hidxs_lt _ (List.getElem_mem _)
        let S : Fin p → Fin m := fun r => ⟨idxs.getD r.val 0, hS_lt r⟩
        have hAl_rc : ∀ r c : Fin p,
            ((ratMatOfList p p A_l r c : ℚ) : ℝ) = sysRowReal sys (S r) c := by
          intro r c
          rw [ratMatOfList_apply]
          rw [List.getD_eq_getElem (l := A_l) _ (by simp [A_l, r.isLt])]
          dsimp only [A_l]
          rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simp [c.isLt]),
            List.getElem_map, List.getElem_range, List.getD_eq_getElem (l := sys.rows) _ (hS_lt r)]
          simp [sysRowReal_apply, S]
        have hbl_r : ∀ r : Fin p, ((ratVecOfList p b_l r : ℚ) : ℝ) = sysRhsReal sys (S r) := by
          intro r
          rw [ratVecOfList_apply]
          rw [List.getD_eq_getElem (l := b_l) _ (by simp [b_l, r.isLt])]
          dsimp only [b_l]
          rw [List.getElem_map, List.getElem_range,
            List.getD_eq_getElem (l := sys.rows) _ (hS_lt r)]
          simp [sysRhsReal_eq, S]
        have hA_eq : Matrix.of (fun r c : Fin p => sysRowReal sys (S r) c) =
            (Rat.castHom ℝ).mapMatrix (ratMatOfList p p A_l) := by
          ext r c; simp [hAl_rc r c]
        have hdet_R : (Matrix.of fun r c : Fin p => sysRowReal sys (S r) c).det ≠ 0 := by
          rw [hA_eq, ← RingHom.map_det]
          exact Rat.cast_ne_zero.mpr hdet_ne
        have htight : ∀ r : Fin p,
            dotProduct (sysRowReal sys (S r)) (fun j => (v.getD j.val 0 : ℝ)) =
              sysRhsReal sys (S r) := by
          intro r
          have h := congrArg (Rat.cast (K := ℝ)) (congrFun hvmul r)
          change (((ratMatOfList p p A_l).mulVec (ratVecOfList p v) r : ℚ) : ℝ) =
            ((ratVecOfList p b_l r : ℚ) : ℝ) at h
          rw [Matrix.mulVec, dotProduct, Rat.cast_sum, hbl_r r] at h
          rw [dotProduct, ← h]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Rat.cast_mul, hAl_rc r c]; rfl
        exact ⟨hvlen, ⟨(checkRatPoint_eq_true sys v).mp hchk, S, hdet_R, htight⟩, d, hd1, hdle, hdz⟩
  · intro u hu
    obtain ⟨hu_in, S, hS_det, hS_tight⟩ := hu
    have hS_inj : Function.Injective S := by
      intro r₁ r₂ heq
      by_contra hne
      have hzero : (Matrix.of fun r c : Fin p => sysRowReal sys (S r) c).det = 0 :=
        Matrix.det_zero_of_row_eq hne (funext fun c => by simp [heq])
      exact hS_det hzero
    let σ : Equiv.Perm (Fin p) := Tuple.sort S
    let S' : Fin p → Fin m := S ∘ σ
    have hS'_mono : StrictMono S' :=
      (Tuple.monotone_sort S).strictMono_of_injective (hS_inj.comp σ.injective)
    let idxs := List.ofFn fun i : Fin p => (S' i).val
    have hidxs_mem : idxs ∈ incrTuplesClamped cap m p := htuples_comp S' hS'_mono
    have hidxs_get : ∀ r : Fin p, idxs.getD r.val 0 = (S' r).val := by
      intro r
      rw [List.getD_eq_getElem (l := idxs) _ (by simp [idxs, r.isLt])]
      simp [idxs]
    let A := (List.range p).map fun r =>
      let row := (sys.rows.getD (idxs.getD r 0) ([], 0)).1
      (List.range p).map fun c => (row.getD c 0 : ℚ)
    let b := (List.range p).map fun r => ((sys.rows.getD (idxs.getD r 0) ([], 0)).2 : ℚ)
    have hA_R : (Rat.castHom ℝ).mapMatrix (ratMatOfList p p A) =
        (Matrix.of fun r c : Fin p => sysRowReal sys (S r) c).submatrix σ id := by
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom, ratMatOfList_apply,
        Matrix.submatrix_apply, Matrix.of_apply, id_eq, sysRowReal_apply]
      rw [List.getD_eq_getElem (l := A) _ (by simp [A, r.isLt])]
      dsimp only [A]
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simp [c.isLt]),
        List.getElem_map, List.getElem_range, hidxs_get r,
        List.getD_eq_getElem (l := sys.rows) _ (S' r).isLt]
      simp [S']
    have hA_det_R : ((ratMatOfList p p A).det : ℝ) ≠ 0 := by
      have h1 : ((ratMatOfList p p A).det : ℝ) =
          ((Rat.castHom ℝ).mapMatrix (ratMatOfList p p A)).det :=
        RingHom.map_det (Rat.castHom ℝ) (ratMatOfList p p A)
      rw [h1, hA_R, Matrix.det_permute]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact mul_ne_zero hsign hS_det
    have hA_det_Q : (ratMatOfList p p A).det ≠ 0 := fun h0 => hA_det_R (by simp [h0])
    obtain ⟨hiff, hsol⟩ := hsolve_props idxs
    have hisSome : (solveRowSubset maxBits sys idxs).isSome := hiff.mp hA_det_Q
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hisSome
    obtain ⟨_, hvmul, _⟩ := hsol v hv
    have hv_eq_u : ∀ j : Fin p, ((v.getD j.val 0 : ℚ) : ℝ) = u j := by
      let A_R : Matrix (Fin p) (Fin p) ℝ := (Rat.castHom ℝ).mapMatrix (ratMatOfList p p A)
      have hA_unit : IsUnit A_R.det := isUnit_iff_ne_zero.mpr (by
        rw [← RingHom.map_det]; exact hA_det_R)
      have hv_mul_R : A_R.mulVec (fun j => (v.getD j.val 0 : ℝ)) =
          A_R.mulVec u := by
        ext r
        have hv_r := congrArg (Rat.cast (K := ℝ)) (congrFun hvmul r)
        have hLHS : A_R.mulVec (fun j => (v.getD j.val 0 : ℝ)) r =
            (((ratMatOfList p p A).mulVec (ratVecOfList p v) r : ℚ) : ℝ) := by
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Rat.cast_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp [A_R, ratVecOfList_apply]
        have hRHS : A_R.mulVec u r = sysRhsReal sys (S' r) := by
          dsimp only [A_R]
          rw [hA_R, Matrix.mulVec]
          simpa [Matrix.submatrix_apply, S'] using hS_tight (σ r)
        have hb_r : ((ratVecOfList p b r : ℚ) : ℝ) = sysRhsReal sys (S' r) := by
          rw [ratVecOfList_apply]; dsimp only [b]
          rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_map, List.getElem_range,
            hidxs_get r, List.getD_eq_getElem (l := sys.rows) _ (S' r).isLt]
          simp [sysRhsReal_eq]
        rw [hLHS, hv_r, hb_r, hRHS]
      have hcancel := congrArg A_R⁻¹.mulVec hv_mul_R
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_unit,
        Matrix.one_mulVec, Matrix.one_mulVec] at hcancel
      exact congrFun hcancel
    have hchk : checkRatPoint sys v = true := by
      rw [checkRatPoint_eq_true]
      have : (fun j : Fin p => (v.getD j.val 0 : ℝ)) = u := funext hv_eq_u
      rw [this]; exact hu_in
    refine ⟨v, ?_, hv_eq_u⟩
    rw [htake_eq]
    simp only [rawVerts, List.mem_filterMap]
    exact ⟨idxs, hidxs_mem, by simp [hv, hchk]⟩

/-! ### Case 2a: Lower-Dimensional Affine Hyperplane Reduction -/

private theorem expandCase2a_complete {maxBits maxRows maxVars : ℕ}
    {cur : IntLinearSystem} (hb : IsBoundedLP cur) (hp2 : 2 ≤ cur.numVars)
    (hvars : cur.numVars ≤ maxVars) (hrows : cur.rows.length ≤ maxRows)
    (hdesc : descMult cur.numVars * maxSysBits cur ≤ maxBits)
    {verts : List (List ℚ)} (hne : verts ≠ [])
    (hverts_vert : ∀ v ∈ verts, v.length = cur.numVars ∧
      IsVertex cur (fun j : Fin cur.numVars => (v.getD j.val 0 : ℝ)) ∧
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ cur.numVars.factorial * (2 ^ maxSysBits cur) ^ cur.numVars ∧
        ∀ j : Fin cur.numVars, ∃ z : ℤ,
          z.natAbs ≤ cur.numVars.factorial * (2 ^ maxSysBits cur) ^ cur.numVars ∧
          (d : ℚ) * v.getD j.val 0 = (z : ℚ))
    (hverts_comp : ∀ u : Fin cur.numVars → ℝ, IsVertex cur u →
      ∃ v ∈ verts, ∀ j : Fin cur.numVars, ((v.getD j.val 0 : ℚ) : ℝ) = u j)
    {h : List ℤ}
    (hnull : ratNullVec maxBits cur.numVars
      (verts.map fun v => clearRowDenClamped maxBits
        ((List.range cur.numVars).map fun j => v.getD j 0 - (verts.headD []).getD j 0)) = some h) :
    let p := cur.numVars
    let v0 := verts.headD []
    let (U, _Uinv, g) := euclidUnimodular p h
    let rhsQ := (List.range p).foldl (fun acc j => acc + (h.getD j 0 : ℚ) * v0.getD j 0) 0
    let res : Bool × List IntLinearSystem :=
      if g == 0 then (false, [])
      else if rhsQ.den == 1 && rhsQ.num % g == 0 then
        let child := substituteSlice cur U (rhsQ.num / g)
        if sysSizeOk maxBits maxRows maxVars child then (false, [child]) else (false, [])
      else (false, [])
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
  have hfac_H : p.factorial ≤ H ^ (p * p) :=
    le_trans (factorial_le_two_pow_sq p) (Nat.pow_le_pow_left h2H (p * p))
  have hDv_le : D_v ≤ H ^ eV p := by
    dsimp only [D_v]; rw [eV_eq]
    rw [pow_add]; exact Nat.mul_le_mul hfac_H le_rfl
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
  have hv0_mem : verts.headD [] ∈ verts := by
    cases verts with
    | nil => exact absurd rfl hne
    | cons a l => simp
  have hdiff_bits : ((D_v ^ 2) ^ p).size ≤ maxBits := by
    refine hbits_H (e := 2 * p * eV p) ?_ ?_
    · calc (D_v ^ 2) ^ p = D_v ^ (2 * p) := (pow_mul D_v 2 p).symm
        _ ≤ (H ^ eV p) ^ (2 * p) := Nat.pow_le_pow_left hDv_le _
        _ = H ^ (2 * p * eV p) := by rw [← pow_mul, mul_comm]
    · have h1 : 2 * p * eV p ≤ eDiff p := by rw [eDiff_eq]; nlinarith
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
      rw [pow_add, pow_one]
      refine Nat.mul_le_mul h2H ?_
      calc D_v ^ 2 ≤ (H ^ eV p) ^ 2 := Nat.pow_le_pow_left hDv_le 2
        _ = H ^ (2 * eV p) := by rw [← pow_mul, mul_comm]
    calc (D_v ^ 2) ^ p * (2 * D_v ^ 2)
        ≤ H ^ (2 * p * eV p) * H ^ (1 + 2 * eV p) := Nat.mul_le_mul h1 h2
      _ = H ^ (2 * (p + 1) * eV p + 1) := by rw [← pow_add]; congr 1; ring
  have hnull_bits : ((min verts.length p).factorial * (1 * H ^ eDiff p) ^ min verts.length p).size ≤
      maxBits := by
    refine hbits_H (e := p * p + p * eDiff p) ?_ ?_
    · rw [one_mul]
      have hmin : min verts.length p ≤ p := min_le_right _ _
      have hf : (min verts.length p).factorial ≤ H ^ (p * p) :=
        le_trans (Nat.factorial_le hmin) hfac_H
      have hp' : (H ^ eDiff p) ^ min verts.length p ≤ H ^ (p * eDiff p) := by
        rw [← pow_mul, mul_comm]; exact hH_mono (Nat.mul_le_mul_right _ hmin)
      rw [pow_add]; exact Nat.mul_le_mul hf hp'
    · have h1 : p * p + p * eDiff p ≤ (p * p + p * eDiff p) * (p + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
      have h2 : eH p + 1 ≤ (p + 1) * (eH p + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
      simp only [bitStep_eq, eCase2a_eq, eH_eq] at h2 ⊢
      omega
  obtain ⟨_, hnull_spec⟩ := ratNullVec_spec (r := verts.length) (p := p) (maxBits := maxBits)
    (D₀ := 1) (B := H ^ eDiff p) diffMat (by simp [diffMat]) le_rfl (one_le_pow₀ hH1)
    (fun i j => by
      obtain ⟨z, hz_le, hz_eq⟩ := hDr_int i j
      exact ⟨z, le_trans hz_le hBdiff, by simpa using hz_eq⟩)
    hnull_bits
  obtain ⟨hh_len, hh_nz, hh_ker, hh_bound⟩ := hnull_spec h hnull
  have hh_H : ∀ j : Fin p, (h.getD j.val 0).natAbs ≤ H ^ eH p := fun j => by
    refine le_trans (hh_bound j) ?_
    rw [eH_eq]
    rw [one_mul]
    have hmin : min verts.length p ≤ p := min_le_right _ _
    have hbase : (min verts.length p).factorial * (H ^ eDiff p) ^ min verts.length p ≤
        H ^ (p * p + p * eDiff p) := by
      rw [pow_add]
      refine Nat.mul_le_mul (le_trans (Nat.factorial_le hmin) hfac_H) ?_
      rw [← pow_mul, mul_comm]; exact hH_mono (Nat.mul_le_mul_right _ hmin)
    calc _ ≤ (H ^ (p * p + p * eDiff p)) ^ (p + 1) := Nat.pow_le_pow_left hbase (p + 1)
      _ = H ^ ((p * p + p * eDiff p) * (p + 1)) := (pow_mul _ _ _).symm
  have heuc := euclidUnimodular_spec (p := p) (H := H ^ eH p) (by omega)
    (one_le_pow₀ hH1) h hh_nz hh_H
  rcases heuc_eq : euclidUnimodular p h with ⟨U, Uinv, g⟩
  rw [heuc_eq] at heuc
  obtain ⟨_, _, _, _, hUUinv, hUinvU, hg_ne, _, hhU, hU_bound⟩ := heuc
  let v0 := verts.headD []
  let rhsQ := (List.range p).foldl (fun acc j => acc + (h.getD j 0 : ℚ) * v0.getD j 0) 0
  have hg_beq : (g == 0) = false := beq_false_of_ne hg_ne
  -- Every point `x ∈ P(cur)` lies in the hyperplane `h · x = rhsQ`.
  have hhyper : ∀ x : Fin p → ℝ, InPolyhedron cur x →
      dotProduct (fun j : Fin p => (h.getD j.val 0 : ℝ)) x = (rhsQ : ℝ) := by
    intro x hx
    refine inPolyhedron_hyperplane_of_vertices hb _ _ (fun u hu => ?_) hx
    obtain ⟨v, hv_mem, hv_eq⟩ := hverts_comp u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_mem
    have hki := congrFun hh_ker ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hki
    have hdi : (D_rows ⟨i, hi⟩ : ℚ) *
        ∑ j : Fin p, (verts[i].getD j.val 0 - v0.getD j.val 0) * (h.getD j.val 0 : ℚ) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hki
      dsimp only [v0]
      rw [hDr_eq ⟨i, hi⟩ j]
      simp only [Fin.getElem_fin]
      ring
    have hDr_ne : (D_rows ⟨i, hi⟩ : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hDr1 ⟨i, hi⟩)
    have hsum0 : ∑ j : Fin p, (verts[i].getD j.val 0 - v0.getD j.val 0) * (h.getD j.val 0 : ℚ) =
        0 := (mul_eq_zero.mp hdi).resolve_left hDr_ne
    have hdotQ : ∑ j : Fin p, (h.getD j.val 0 : ℚ) * verts[i].getD j.val 0 = rhsQ := by
      have hrhs : rhsQ = ∑ j : Fin p, (h.getD j.val 0 : ℚ) * v0.getD j.val 0 :=
        range_foldl_add_eq_fin_sum p _
      rw [hrhs]
      have hsub : ∑ j : Fin p, ((h.getD j.val 0 : ℚ) * verts[i].getD j.val 0 -
          (h.getD j.val 0 : ℚ) * v0.getD j.val 0) = 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => by ring) hsum0
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hsub
      exact hsub
    have hdotR : ∑ j : Fin p, (h.getD j.val 0 : ℝ) * (verts[i].getD j.val 0 : ℝ) = (rhsQ : ℝ) := by
      exact_mod_cast hdotQ
    rw [dotProduct, ← hdotR]
    refine Finset.sum_congr rfl fun j _ => by rw [← hv_eq j]
  -- Evaluate the branch.
  dsimp only
  rw [heuc_eq]
  dsimp only
  simp only [hg_beq, Bool.false_eq_true, ↓reduceIte]
  let resA : Bool × List IntLinearSystem :=
    if rhsQ.den == 1 && rhsQ.num % g == 0 then
      let child := substituteSlice cur U (rhsQ.num / g)
      if sysSizeOk maxBits maxRows maxVars child then (false, [child]) else (false, [])
    else (false, [])
  change resA.2.length ≤ branchFactor p ∧
    (∀ c ∈ resA.2, c.numVars = p - 1 ∧ c.rows.length = cur.rows.length ∧
      (∀ r ∈ c.rows, r.1.length ≤ maxVars) ∧ IsBoundedLP c ∧
      descMult c.numVars * maxSysBits c ≤ maxBits) ∧
    (ILPFeasible cur → resA.1 = true ∨ ∃ c ∈ resA.2, ILPFeasible c)
  dsimp only [resA]
  by_cases hdiv : (rhsQ.den == 1 && rhsQ.num % g == 0) = true
  · simp only [hdiv, ↓reduceIte]
    have hdiv_and := Bool.and_eq_true _ _ |>.mp hdiv
    have hden1 : rhsQ.den = 1 := beq_iff_eq.mp hdiv_and.1
    have hmod0 : rhsQ.num % g = 0 := beq_iff_eq.mp hdiv_and.2
    let z : ℤ := rhsQ.num / g
    let child := substituteSlice cur U z
    -- Bound `maxSysBits child ≤ bitStep p * B` so `sysSizeOk = true` and `descMult` holds.
    have hrhs_abs : |(rhsQ : ℝ)| ≤ ((H ^ (p + eH p + eV p) : ℕ) : ℝ) := by
      have hrhs : rhsQ = ∑ j : Fin p, (h.getD j.val 0 : ℚ) * v0.getD j.val 0 :=
        range_foldl_add_eq_fin_sum p _
      obtain ⟨d0, hd0_1, _, hz0⟩ := (hverts_vert v0 hv0_mem).2.2
      have hcast : (rhsQ : ℝ) = ∑ j : Fin p, (h.getD j.val 0 : ℝ) * (v0.getD j.val 0 : ℝ) := by
        rw [hrhs]; push_cast; rfl
      rw [hcast]
      calc |∑ j : Fin p, (h.getD j.val 0 : ℝ) * (v0.getD j.val 0 : ℝ)|
          ≤ ∑ j : Fin p, |(h.getD j.val 0 : ℝ) * (v0.getD j.val 0 : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin p, ((H ^ eH p : ℕ) : ℝ) * ((H ^ eV p : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h1 : |(h.getD j.val 0 : ℝ)| ≤ ((H ^ eH p : ℕ) : ℝ) := by
              have ha : |(h.getD j.val 0 : ℝ)| = (((h.getD j.val 0).natAbs : ℕ) : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [ha]; exact_mod_cast hh_H j
            have h2 : |(v0.getD j.val 0 : ℝ)| ≤ ((H ^ eV p : ℕ) : ℝ) :=
              le_trans (rat_cast_abs_le_of_mul_eq hd0_1 (hz0 j)) (by exact_mod_cast hDv_le)
            exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (p : ℝ) * (((H ^ eH p : ℕ) : ℝ) * ((H ^ eV p : ℕ) : ℝ)) := by simp
        _ ≤ ((H ^ p : ℕ) : ℝ) * (((H ^ eH p : ℕ) : ℝ) * ((H ^ eV p : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hp_H) (by positivity)
        _ = ((H ^ (p + eH p + eV p) : ℕ) : ℝ) := by
            push_cast; rw [pow_add, pow_add]; ring
    have hz_bound : z.natAbs ≤ H ^ (p + eH p + eV p) := by
      have hnum_le : rhsQ.num.natAbs ≤ H ^ (p + eH p + eV p) := by
        have hq_eq : (rhsQ : ℝ) = (rhsQ.num : ℝ) := by
          have : rhsQ = (rhsQ.num : ℚ) := by
            rw [← Rat.num_div_den rhsQ, hden1]; simp
          exact_mod_cast this
        rw [hq_eq] at hrhs_abs
        have ha : |(rhsQ.num : ℝ)| = ((rhsQ.num.natAbs : ℕ) : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [ha] at hrhs_abs
        exact_mod_cast hrhs_abs
      have hdiv_le : (rhsQ.num / g).natAbs ≤ rhsQ.num.natAbs := Int.natAbs_ediv_le_natAbs rhsQ.num g
      exact le_trans hdiv_le hnum_le
    have hBU : ∀ r c : Fin p, (intMatOfList p p U r c).natAbs ≤ H ^ (p * (eH p + 1)) := by
      intro r c
      refine le_trans (hU_bound r c).1 ?_
      have hbase : 2 * H ^ eH p ≤ H ^ (eH p + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ h2H
      calc (2 * H ^ eH p) ^ (p - 1) ≤ (H ^ (eH p + 1)) ^ (p - 1) := Nat.pow_le_pow_left hbase _
        _ ≤ (H ^ (eH p + 1)) ^ p := Nat.pow_le_pow_right (one_le_pow₀ hH1) (Nat.sub_le p 1)
        _ = H ^ (p * (eH p + 1)) := by rw [← pow_mul, mul_comm]
    have hchild_bits : maxSysBits child ≤ bitStep p * B := by
      have hsub := substituteSlice_bits_bound (cur := cur) U z hBU hz_bound
      refine le_trans hsub
        (max_le (Nat.le_mul_of_pos_left B (by have := two_le_bitStep p; omega)) ?_)
      have hsum_le : H + p * H * H ^ (p * (eH p + 1)) * (H ^ (p + eH p + eV p) + 1) ≤
          H ^ eCase2a p := by
        have hzp1 : H ^ (p + eH p + eV p) + 1 ≤ H ^ (1 + p + eH p + eV p) := by
          have hpos : 1 ≤ H ^ (p + eH p + eV p) := one_le_pow₀ hH1
          calc H ^ (p + eH p + eV p) + 1 ≤ 2 * H ^ (p + eH p + eV p) := by omega
            _ ≤ H * H ^ (p + eH p + eV p) := Nat.mul_le_mul_right _ h2H
            _ = H ^ (1 + p + eH p + eV p) := by rw [← pow_succ']; congr 1; ring
        have hprod : p * H * H ^ (p * (eH p + 1)) * (H ^ (p + eH p + eV p) + 1) ≤
            H ^ (p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p)) := by
          calc _ ≤ H ^ p * H ^ 1 * H ^ (p * (eH p + 1)) * H ^ (1 + p + eH p + eV p) := by
                rw [pow_one]
                exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H hp_H)) hzp1
            _ = H ^ (p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p)) := by
                rw [← pow_add, ← pow_add, ← pow_add]
        have hH1' : H ≤ H ^ (p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p)) :=
          le_trans (by simp)
            (hH_mono (show 1 ≤ p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p) by omega))
        calc H + p * H * H ^ (p * (eH p + 1)) * (H ^ (p + eH p + eV p) + 1)
            ≤ 2 * H ^ (p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p)) := by omega
          _ ≤ H * H ^ (p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p)) :=
              Nat.mul_le_mul_right _ h2H
          _ = H ^ (1 + (p + 1 + p * (eH p + 1) + (1 + p + eH p + eV p))) := by
              rw [← pow_succ']; congr 1; ring
          _ ≤ H ^ eCase2a p := hH_mono (by
              rw [eCase2a_eq]
              have : (p + 1) * (eH p + 1) = p * (eH p + 1) + eH p + 1 := by ring
              omega)
      refine le_trans (size_le_mul_of_le_pow hB1 hsum_le) ?_
      refine Nat.mul_le_mul_right B ?_
      rw [bitStep_eq]; omega
    have hchild_desc : descMult child.numVars * maxSysBits child ≤ maxBits := by
      have hnv : child.numVars = p - 1 := rfl
      rw [hnv]
      calc descMult (p - 1) * maxSysBits child
          ≤ descMult (p - 1) * (bitStep p * B) := Nat.mul_le_mul_left _ hchild_bits
        _ = (bitStep p * descMult (p - 1)) * B := by ring
        _ = descMult p * B := by rw [← hdesc_eq]
        _ ≤ maxBits := hdesc
    have hchild_ok : sysSizeOk maxBits maxRows maxVars child = true :=
      sysSizeOk_of_bounds (by dsimp [child]; rw [substituteSlice_eq]; dsimp only; omega)
        (by dsimp [child]; rw [substituteSlice_eq]; simp [hrows])
        (fun r hr => by
          dsimp [child] at hr; rw [substituteSlice_eq] at hr
          simp only [List.mem_map] at hr
          obtain ⟨_, _, rfl⟩ := hr; simp; omega)
        (le_trans hchild_bits hstep_B)
    dsimp only [child, z] at hchild_ok
    simp only [hchild_ok, ↓reduceIte]
    refine ⟨by rw [branchFactor_eq]; simp, fun c hc => ?_, fun hfeas => Or.inr ?_⟩
    · simp only [List.mem_singleton] at hc; subst hc
      refine ⟨rfl, by simp [substituteSlice_eq], fun r hr => ?_,
        substituteSlice_isBoundedLP (by omega) hb U Uinv hUinvU z, hchild_desc⟩
      rw [substituteSlice_eq] at hr; dsimp only at hr
      simp only [List.mem_map] at hr
      obtain ⟨_, _, rfl⟩ := hr; simp; omega
    · refine ⟨child, by simp [child, z], ?_⟩
      obtain ⟨x, hx⟩ := (ilpFeasible_iff cur).mp hfeas
      have hx_poly : InPolyhedron cur (fun j : Fin p => (x j : ℝ)) := by
        rw [inPolyhedron_iff]; intro r hr; exact_mod_cast hx r hr
      have hdot := hhyper (fun j => (x j : ℝ)) hx_poly
      have hnum_eq : ∑ j : Fin p, h.getD j.val 0 * x j = rhsQ.num := by
        have hq : rhsQ = (rhsQ.num : ℚ) := by rw [← Rat.num_div_den rhsQ, hden1]; simp
        rw [hq] at hdot
        simp only [dotProduct] at hdot
        have hcast : ((∑ j : Fin p, h.getD j.val 0 * x j : ℤ) : ℝ) = (rhsQ.num : ℝ) := by
          push_cast; exact hdot
        exact_mod_cast hcast
      have hlast_eq : (intMatOfList p p Uinv).mulVec x ⟨p - 1, by omega⟩ = z := by
        let cVec := (intMatOfList p p Uinv).mulVec x
        have hx_Uc : (intMatOfList p p U).mulVec cVec = x := by
          dsimp only [cVec]; rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
        have hmul_g : g * cVec ⟨p - 1, by omega⟩ = rhsQ.num := by
          rw [← hnum_eq, ← hx_Uc]
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm : ∀ col : Fin p, ∑ r : Fin p, h.getD r.val 0 *
              (intMatOfList p p U r col * cVec col) =
              (if col.val = p - 1 then g else 0) * cVec col := fun col => by
            have h1 := hhU col
            simp only [intVecOfList_apply] at h1
            rw [← h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [hterm]
          rw [Finset.sum_eq_single ⟨p - 1, by omega⟩]
          · simp
          · intro col _ hne'
            have hne_val : col.val ≠ p - 1 := fun hv => hne' (Fin.ext hv)
            simp [hne_val]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        dsimp only [z]
        rw [← hmul_g, Int.mul_ediv_cancel_left _ hg_ne]
      exact substituteSlice_complete_ilp (by omega) U Uinv hUUinv hx hlast_eq
  · simp only [hdiv]
    refine ⟨by simp, by simp, fun hfeas => ?_⟩
    exfalso; apply hdiv
    obtain ⟨x, hx⟩ := (ilpFeasible_iff cur).mp hfeas
    have hx_poly : InPolyhedron cur (fun j : Fin p => (x j : ℝ)) := by
      rw [inPolyhedron_iff]; intro r hr; exact_mod_cast hx r hr
    have hdot := hhyper (fun j => (x j : ℝ)) hx_poly
    simp only [dotProduct] at hdot
    have hrhs_int : rhsQ = ((∑ j : Fin p, h.getD j.val 0 * x j : ℤ) : ℚ) := by
      have hcast : (rhsQ : ℝ) = (((∑ j : Fin p, h.getD j.val 0 * x j : ℤ) : ℚ) : ℝ) := by
        push_cast; exact hdot.symm
      exact_mod_cast hcast
    have hden1 : rhsQ.den = 1 := by rw [hrhs_int]; exact Rat.den_intCast _
    have hnum_eq : rhsQ.num = ∑ j : Fin p, h.getD j.val 0 * x j := by
      rw [hrhs_int]; exact Rat.num_intCast _
    let cVec := (intMatOfList p p Uinv).mulVec x
    have hx_Uc : (intMatOfList p p U).mulVec cVec = x := by
      dsimp only [cVec]; rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
    have hmul_g : rhsQ.num = g * cVec ⟨p - 1, by omega⟩ := by
      rw [hnum_eq, ← hx_Uc]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ col : Fin p, ∑ r : Fin p, h.getD r.val 0 *
          (intMatOfList p p U r col * cVec col) =
          (if col.val = p - 1 then g else 0) * cVec col := fun col => by
        have h1 := hhU col
        simp only [intVecOfList_apply] at h1
        rw [← h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single ⟨p - 1, by omega⟩]
      · simp
      · intro col _ hne'
        have hne_val : col.val ≠ p - 1 := fun hv => hne' (Fin.ext hv)
        simp [hne_val]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact ⟨hden1, by rw [hmul_g]; exact Int.mul_emod_right g _⟩

/-! ### Complete Expansion Specification and DFS Worklist Subtree Induction -/

/-- Full completeness and invariant preservation of `lenstraExpandNode` on any bounded system
satisfying the dimension-indexed `descMult` and budget bounds. -/
theorem lenstraExpandNode_complete {maxBits budget maxRows maxVars : ℕ} {cur : IntLinearSystem}
    (hb : IsBoundedLP cur)
    (hvars : cur.numVars ≤ maxVars)
    (hrows : cur.rows.length ≤ maxRows)
    (hrl : ∀ r ∈ cur.rows, r.1.length ≤ maxVars)
    (hdesc : descMult cur.numVars * maxSysBits cur ≤ maxBits)
    (hbf : branchFactor cur.numVars ≤ budget)
    (hexp : 2 ^ cur.numVars ≤ budget)
    (hcap : ((cur.rows.length + 1) ^ cur.numVars + 1) ^ (cur.numVars + 1) ≤ budget) :
    let res := lenstraExpandNode maxBits budget maxRows maxVars cur
    res.2.length ≤ branchFactor cur.numVars ∧
    (∀ c ∈ res.2,
      c.numVars = cur.numVars - 1 ∧
      c.rows.length = cur.rows.length ∧
      (∀ r ∈ c.rows, r.1.length ≤ maxVars) ∧
      IsBoundedLP c ∧
      descMult c.numVars * maxSysBits c ≤ maxBits) ∧
    (ILPFeasible cur → res.1 = true ∨ ∃ c ∈ res.2, ILPFeasible c) := by
  have hok : sysSizeOk maxBits maxRows maxVars cur = true :=
    sysSizeOk_of_bounds hvars hrows hrl
      (le_trans (Nat.le_mul_of_pos_left _ (one_le_descMult cur.numVars)) hdesc)
  rw [lenstraExpandNode_eq]
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (cur.numVars == 0) = true
  · simp only [h0, ↓reduceIte]
    have h0' : cur.numVars = 0 := beq_iff_eq.mp h0
    refine ⟨by simp, by simp, fun hfeas => Or.inl ?_⟩
    obtain ⟨x, hx⟩ := (ilpFeasible_iff cur).mp hfeas
    rw [List.all_eq_true]
    intro r hr
    rw [decide_eq_true_eq]
    have hsum : (∑ j : Fin cur.numVars, r.1.getD j.val 0 * x j) = 0 :=
      Finset.sum_eq_zero fun j _ => by have := j.isLt; omega
    have hle := hx r hr; rwa [hsum] at hle
  · simp only [h0]
    by_cases h1 : (cur.numVars == 1) = true
    · simp only [h1, ↓reduceIte]
      have h1' : cur.numVars = 1 := beq_iff_eq.mp h1
      refine ⟨by simp, by simp, fun hfeas => Or.inl ?_⟩
      exact (solveOneVar_iff_ilpFeasible cur h1').mpr hfeas
    · simp only [h1]
      have hp2 : 2 ≤ cur.numVars := by
        have h0' : cur.numVars ≠ 0 := by simpa using h0
        have h1' : cur.numVars ≠ 1 := by simpa using h1
        omega
      let p := cur.numVars
      let B := maxSysBits cur
      let H := 2 ^ B
      have hB1 : 1 ≤ B := one_le_maxSysBits cur
      have h2H : 2 ≤ H := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hB1)
      have hcap_v : (cur.rows.length + 1) ^ p ≤ budget := by
        refine le_trans ?_ hcap
        calc (cur.rows.length + 1) ^ p ≤ (cur.rows.length + 1) ^ p + 1 := Nat.le_succ _
          _ ≤ ((cur.rows.length + 1) ^ p + 1) ^ (p + 1) :=
              Nat.le_self_pow (Nat.succ_ne_zero p) _
      have hbits_v : (p.factorial * H ^ p).size ≤ maxBits := by
        have hprod : p.factorial * H ^ p ≤ H ^ (p * p + p) := by
          rw [pow_add]
          exact Nat.mul_le_mul (le_trans (factorial_le_two_pow_sq p) (Nat.pow_le_pow_left h2H _))
            le_rfl
        have hdesc_eq : descMult p = bitStep p * descMult (p - 1) := by
          have : p = (p - 1) + 1 := by omega
          conv_lhs => rw [this, descMult_succ, ← this]
        have hstep_B : bitStep p * B ≤ maxBits := by
          calc bitStep p * B ≤ bitStep p * descMult (p - 1) * B :=
                Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ (one_le_descMult (p - 1)))
            _ = descMult p * B := by rw [← hdesc_eq]
            _ ≤ maxBits := hdesc
        have he : p * p + p + 1 ≤ bitStep p := by
          simp only [bitStep_eq, eCase2a_eq, eV_eq]; omega
        exact le_trans (size_le_mul_of_le_pow hB1 hprod)
          (le_trans (Nat.mul_le_mul_right B he) hstep_B)
      obtain ⟨hv_len, hv_vert, hv_comp⟩ := enumVertices_spec cur hcap_v hbits_v
      set verts := enumVertices maxBits budget cur
      by_cases hempty : verts.isEmpty = true
      · simp only [hempty, ↓reduceIte]
        refine ⟨by simp, by simp, fun hfeas => ?_⟩
        exfalso
        obtain ⟨x, hx⟩ := (ilpFeasible_iff cur).mp hfeas
        have hpoly : ∃ y, InPolyhedron cur y :=
          ⟨fun j => (x j : ℝ), by rw [inPolyhedron_iff]; intro r hr; exact_mod_cast hx r hr⟩
        obtain ⟨u, hu⟩ := (polyhedron_nonempty_iff_exists_vertex hb).mp hpoly
        obtain ⟨v, hv_mem, _⟩ := hv_comp u hu
        have hnil : verts = [] := List.isEmpty_iff.mp hempty
        rw [hnil] at hv_mem; simp at hv_mem
      · simp only [hempty]
        have hne : verts ≠ [] := fun h => hempty (by simp [h])
        cases hnull : ratNullVec maxBits p
            (verts.map fun v => clearRowDenClamped maxBits
              ((List.range p).map fun j => v.getD j 0 - (verts.headD []).getD j 0)) with
        | some h =>
          exact expandCase2a_complete hb hp2 hvars hrows hdesc hne hv_vert hv_comp hnull
        | none =>
          exact expandCase2b_complete hb hp2 hvars hrows hdesc hbf hexp hcap hne hv_len hv_vert
            hv_comp hnull

/-- DFS subtree invariant: running `lenstraWorklistStep` from `(false, cur :: rest)` on a bounded
system of dimension `d` terminates within `t ≤ subtreeNodes d` steps either at `(true, [])` or at
`(false, rest)` with `¬ ILPFeasible cur`. -/
theorem lenstraWorklist_subtree_spec (maxBits budget maxRows maxVars : ℕ) :
    ∀ (d : ℕ) (cur : IntLinearSystem) (rest : List IntLinearSystem),
      cur.numVars = d →
      IsBoundedLP cur →
      cur.numVars ≤ maxVars →
      cur.rows.length ≤ maxRows →
      (∀ r ∈ cur.rows, r.1.length ≤ maxVars) →
      descMult d * maxSysBits cur ≤ maxBits →
      (∀ k ≤ d, branchFactor k ≤ budget ∧ 2 ^ k ≤ budget ∧
        ((cur.rows.length + 1) ^ k + 1) ^ (k + 1) ≤ budget) →
      rest.length + stackBound d ≤ budget →
      ∃ t ≤ subtreeNodes d,
        let st := (List.range t).foldl (lenstraWorklistStep maxBits budget maxRows maxVars)
          (false, cur :: rest)
        st = (true, []) ∨ (st = (false, rest) ∧ ¬ ILPFeasible cur) := by
  let step := lenstraWorklistStep maxBits budget maxRows maxVars
  have hfold_add : ∀ (a b : ℕ) (st : Bool × List IntLinearSystem),
      (List.range (a + b)).foldl step st =
      (List.range b).foldl step ((List.range a).foldl step st) := by
    intro a b
    induction b with
    | zero => intro st; simp
    | succ b ih =>
      intro st
      rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih st, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  intro d
  induction d with
  | zero =>
    intro cur rest h0 hb hvars hrows hrl hdesc hbud hstk
    obtain ⟨hbf0, hexp0, hcap0⟩ := hbud 0 le_rfl
    have hexp := lenstraExpandNode_complete (maxBits := maxBits) (budget := budget)
      (maxRows := maxRows) (maxVars := maxVars) hb hvars hrows hrl (h0.symm ▸ hdesc)
      (h0.symm ▸ hbf0) (h0.symm ▸ hexp0) (h0.symm ▸ hcap0)
    rcases hres : lenstraExpandNode maxBits budget maxRows maxVars cur with ⟨fnd, ch⟩
    rw [hres] at hexp
    have hch_nil : ch = [] := by
      have : lenstraExpandNode maxBits budget maxRows maxVars cur =
          (cur.rows.all fun r => decide (0 ≤ r.2), []) := by
        have hok := sysSizeOk_of_bounds hvars hrows hrl
          (le_trans (Nat.le_mul_of_pos_left _ (one_le_descMult cur.numVars)) (h0.symm ▸ hdesc))
        rw [lenstraExpandNode_eq]
        simp [hok, h0]
      rw [this] at hres
      exact (Prod.mk.inj hres).2.symm
    refine ⟨1, le_rfl, ?_⟩
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, lenstraWorklistStep_eq,
      Bool.false_eq_true, ↓reduceIte, hres]
    by_cases hf : fnd = true
    · simp only [hf, ↓reduceIte]; exact Or.inl trivial
    · simp only [hf, hch_nil, List.nil_append]
      have hrest_le : rest.length ≤ budget := by
        have := one_le_stackBound 0; omega
      rw [List.take_of_length_le hrest_le]
      refine Or.inr ⟨rfl, fun hfeas => ?_⟩
      rcases hexp.2.2 hfeas with htr | ⟨c, hc, _⟩
      · exact hf htr
      · rw [hch_nil] at hc; simp at hc
  | succ d ih =>
    intro cur rest hd hb hvars hrows hrl hdesc hbud hstk
    obtain ⟨hbf_d, hexp_d, hcap_d⟩ := hbud (d + 1) le_rfl
    have hexp := lenstraExpandNode_complete (maxBits := maxBits) (budget := budget)
      (maxRows := maxRows) (maxVars := maxVars) hb hvars hrows hrl (hd.symm ▸ hdesc)
      (hd.symm ▸ hbf_d) (hd.symm ▸ hexp_d) (hd.symm ▸ hcap_d)
    rcases hres : lenstraExpandNode maxBits budget maxRows maxVars cur with ⟨fnd, ch⟩
    rw [hres] at hexp
    dsimp only at hexp
    obtain ⟨hch_len, hch_inv, hch_comp⟩ := hexp
    rw [hd] at hch_len
    by_cases hf : fnd = true
    · refine ⟨1, by rw [subtreeNodes_succ]; omega, Or.inl ?_⟩
      simp [lenstraWorklistStep_eq, hres, hf]
    · -- First step pops `cur` and pushes `ch` (without truncation!).
      have htake : (ch ++ rest).take budget = ch ++ rest := by
        refine List.take_of_length_le ?_
        rw [List.length_append]
        rw [stackBound_succ] at hstk
        omega
      have hstep1 : (List.range 1).foldl step (false, cur :: rest) = (false, ch ++ rest) := by
        simp [step, lenstraWorklistStep_eq, hres, hf, htake]
      -- Process the list `ch` of dimension-`d` children via list induction.
      have hlist : ∀ L : List IntLinearSystem,
          (∀ c ∈ L, c ∈ ch) →
          L.length + rest.length + stackBound d ≤ budget →
          ∃ t ≤ L.length * subtreeNodes d,
            let st := (List.range t).foldl step (false, L ++ rest)
            st = (true, []) ∨ (st = (false, rest) ∧ ∀ c ∈ L, ¬ ILPFeasible c) := by
        intro L
        induction L with
        | nil =>
          intro _ _; exact ⟨0, by simp, Or.inr ⟨rfl, by simp⟩⟩
        | cons c L ihL =>
          intro hL_sub hL_stk
          have hc_mem : c ∈ ch := hL_sub c (by simp)
          obtain ⟨hc_nv, hc_rows, hc_rl, hc_b, hc_desc⟩ := hch_inv c hc_mem
          have hc_d : c.numVars = d := by omega
          have hc_bud : ∀ k ≤ d, branchFactor k ≤ budget ∧ 2 ^ k ≤ budget ∧
              ((c.rows.length + 1) ^ k + 1) ^ (k + 1) ≤ budget := fun k hk => by
            rw [hc_rows]; exact hbud k (by omega)
          have htail_stk : (L ++ rest).length + stackBound d ≤ budget := by
            rw [List.length_append]; simp only [List.length_cons] at hL_stk; omega
          obtain ⟨t₁, ht₁_le, ht₁_res⟩ := ih c (L ++ rest) hc_d hc_b (by omega)
            (hc_rows.symm ▸ hrows) hc_rl (hc_d.symm ▸ hc_desc) hc_bud htail_stk
          rcases ht₁_res with htrue | ⟨hpop, hc_unfeas⟩
          · refine ⟨t₁, ?_, Or.inl htrue⟩
            calc t₁ ≤ subtreeNodes d := ht₁_le
              _ ≤ (L.length + 1) * subtreeNodes d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          · obtain ⟨t₂, ht₂_le, ht₂_res⟩ := ihL (fun x hx => hL_sub x (by simp [hx])) (by
              simp only [List.length_cons] at hL_stk; omega)
            refine ⟨t₁ + t₂, ?_, ?_⟩
            · simp only [List.length_cons, Nat.succ_mul]
              omega
            · have hcomb : (List.range (t₁ + t₂)).foldl step (false, (c :: L) ++ rest) =
                  (List.range t₂).foldl step (false, L ++ rest) := by
                rw [hfold_add t₁ t₂]
                change (List.range t₂).foldl step
                  ((List.range t₁).foldl step (false, c :: (L ++ rest))) = _
                rw [hpop]
              rw [hcomb]
              rcases ht₂_res with htrue₂ | ⟨hdone₂, hL_unfeas⟩
              · exact Or.inl htrue₂
              · refine Or.inr ⟨hdone₂, fun x hx => ?_⟩
                rw [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hc_unfeas
                · exact hL_unfeas x hx
      have hch_stk : ch.length + rest.length + stackBound d ≤ budget := by
        rw [stackBound_succ] at hstk; omega
      obtain ⟨tL, htL_le, htL_res⟩ := hlist ch (fun _ h => h) hch_stk
      refine ⟨1 + tL, ?_, ?_⟩
      · rw [subtreeNodes_succ]
        exact Nat.add_le_add_left (le_trans htL_le (Nat.mul_le_mul_right _ hch_len)) 1
      · rw [hfold_add 1 tL, hstep1]
        rcases htL_res with htrue | ⟨hdone, hch_unfeas⟩
        · exact Or.inl htrue
        · refine Or.inr ⟨hdone, fun hfeas => ?_⟩
          rcases hch_comp hfeas with htr | ⟨c, hc, hcf⟩
          · exact hf htr
          · exact hch_unfeas c hc hcf

/-! ### Headline Correctness Theorem for Clamped Lenstra ILP Decider -/

/-- **Correctness of Clamped Lenstra's Fixed-Dimension ILP Solver**: for any bounded integer linear
system `sys` and any unary budget `budget ≥ lenstraBudget sys.numVars sys.rows.length`,
`lenstraDecider (sys, budget) = true` if and only if `ILPFeasible sys`. -/
theorem ilpFeasible_iff_lenstraDecider {sys : IntLinearSystem} (hb : IsBoundedLP sys)
    {budget : ℕ} (hbudget : lenstraBudget sys.numVars sys.rows.length ≤ budget) :
    ILPFeasible sys ↔ lenstraDecider (sys, budget) = true := by
  constructor
  · intro hfeas
    let p := sys.numVars
    let m := sys.rows.length
    let maxBits := budget * (maxSysBits sys + 1)
    let initSys : IntLinearSystem :=
      ⟨sys.numVars, sys.rows.map fun r =>
        ((List.range sys.numVars).map fun j => r.1.getD j 0, r.2)⟩
    obtain ⟨hinv_v, hinv_r, hinv_rl, hinv_bits, hinv_ilp, hinv_b⟩ := initSys_equiv sys
    have hdesc_bud : descMult p ≤ budget := le_trans (le_max_left _ _) hbudget
    have hsub_bud : subtreeNodes p ≤ budget :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbudget
    have hstk_bud : stackBound p ≤ budget :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hbudget
    have hbf_bud : branchFactor p ≤ budget :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hbudget
    have hexp_bud : 2 ^ p ≤ budget :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) hbudget
    have hcap_bud : ((m + 1) ^ p + 1) ^ (p + 1) ≤ budget :=
      le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) hbudget
    have hdesc : descMult p * maxSysBits initSys ≤ maxBits := by
      calc descMult p * maxSysBits initSys
          ≤ budget * maxSysBits sys := Nat.mul_le_mul hdesc_bud hinv_bits
        _ ≤ budget * (maxSysBits sys + 1) := Nat.mul_le_mul_left budget (Nat.le_succ _)
    have hbud_all : ∀ k ≤ p, branchFactor k ≤ budget ∧ 2 ^ k ≤ budget ∧
        ((initSys.rows.length + 1) ^ k + 1) ^ (k + 1) ≤ budget := fun k hk => by
      refine ⟨le_trans (branchFactor_mono hk) hbf_bud,
        le_trans (Nat.pow_le_pow_right (by decide) hk) hexp_bud, ?_⟩
      rw [hinv_r]
      refine le_trans ?_ hcap_bud
      have h1 : (m + 1) ^ k ≤ (m + 1) ^ p := Nat.pow_le_pow_right (Nat.succ_pos m) hk
      exact le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) (k + 1))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right hk 1))
    obtain ⟨t, ht_le, ht_res⟩ := lenstraWorklist_subtree_spec maxBits budget m p
      p initSys [] hinv_v (hinv_b.mpr hb) (le_of_eq hinv_v) (le_of_eq hinv_r)
      (fun r hr => by rw [hinv_rl r hr]) hdesc hbud_all (by simpa using hstk_bud)
    have ht_true : (List.range t).foldl (lenstraWorklistStep maxBits budget m p)
        (false, [initSys]) = (true, []) := by
      rcases ht_res with htr | ⟨_, hunf⟩
      · exact htr
      · exact absurd (hinv_ilp.mpr hfeas) hunf
    have ht_le_bud : t ≤ budget := le_trans ht_le hsub_bud
    have hfold_add : ∀ (a b : ℕ) (st : Bool × List IntLinearSystem),
        (List.range (a + b)).foldl (lenstraWorklistStep maxBits budget m p) st =
        (List.range b).foldl (lenstraWorklistStep maxBits budget m p)
          ((List.range a).foldl (lenstraWorklistStep maxBits budget m p) st) := by
      intro a b; induction b with
      | zero => intro _; simp
      | succ b ih =>
        intro st
        rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih st, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    have hfix : ∀ k, (List.range k).foldl (lenstraWorklistStep maxBits budget m p) (true, []) =
        (true, []) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp [lenstraWorklistStep_eq]
    have hbud_eq : List.range budget = List.range (t + (budget - t)) := by
      rw [Nat.add_sub_of_le ht_le_bud]
    rw [lenstraDecider_eq]; dsimp only
    change ((List.range budget).foldl (lenstraWorklistStep maxBits budget m p)
      (false, [initSys])).1 = true
    rw [hbud_eq, hfold_add t (budget - t), ht_true, hfix]
  · exact lenstraDecider_sound

end

end Papers.arxiv_2312_01804
