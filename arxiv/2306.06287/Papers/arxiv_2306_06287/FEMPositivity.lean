module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.Checkerboard1D
public import Papers.arxiv_2306_06287.FEMEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Quadrature Singularity and Positive Definiteness of Step A1/A2 (§3.1)

Formalizes the `k`-point Gauss–Legendre quadrature singularity counterexamples and the
`(k + 1)`-point exactness and positive definiteness theorems for the Step A1 and Step A2 bilinear
forms from `arXiv:2306.06287`, Section 3.1, verified under standard Lean axioms.

## Main declarations

* **Checkerboarded space-time mode**: `checkerboardSpaceTimeFun`, `checkerboardSpaceTimeFun_def`,
  `checkerboardSpaceTimeFun_of_mem`.
* **`k`-point quadrature singularities**: `exists_nonzero_stepA1Bilin_eq_zero_of_k_pts` (for all
  `k ≥ 1`, `d ≥ 1`, `N_T ≥ 1`, `N_s ≥ 1`, `T > 0`) and
  `exists_nonzero_stepA2Bilin_eq_zero_of_k_pts` (for all `d ≥ 1`, `β : ℝ`, `k ≥ 1`, `N_T ≥ 1`,
  `N_s ≥ 1`, `T > 0` whenever `2 ≤ k ∨ 2 ≤ N_s`).
* **`(k + 1)`-point exactness and positive definiteness**:
  `stepA1Bilin_eq_continuous_norm_sq_of_k_add_one_pts`, `stepA1Bilin_posDef_of_k_add_one_pts`,
  `stepA2Bilin_eq_continuous_norm_sq_of_k_add_one_pts`, `stepA2Bilin_posDef_of_k_add_one_pts`.

## Source correspondence

* `arXiv:2306.06287`, Section 3.1 (Algorithm 1, Step A1/A2 and Remark on computational complexity):
  `exists_nonzero_stepA1Bilin_eq_zero_of_k_pts`, `exists_nonzero_stepA2Bilin_eq_zero_of_k_pts`,
  `stepA1Bilin_posDef_of_k_add_one_pts`, `stepA2Bilin_posDef_of_k_add_one_pts`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature
open scoped Polynomial InnerProductSpace

/-! ### Checkerboarded space-time mode and Step A1 `k`-point singularity -/

private lemma shiftedLegendre_cell_natDegree_le (k : ℕ) (s a c : ℝ) :
    (s • (Quadrature.shiftedLegendreReal k).comp
      (Polynomial.C a * (Polynomial.X - Polynomial.C c))).natDegree ≤ k := by
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_comp_le).trans ?_)
  rw [Quadrature.natDegree_shiftedLegendreReal]
  have hl : (Polynomial.C a * (Polynomial.X - Polynomial.C c)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  exact (Nat.mul_le_mul_left k hl).trans (by simp)

private lemma fderiv_single_eq_zero_of_eventually_zero {d N_T N_s k : ℕ} {T : ℝ}
    (u : SpaceTimeFEMFun d T N_T N_s k) {j : Fin N_T} {α : Fin d → Fin N_s}
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp_cell : p ∈ spaceTimeCellBox T N_T N_s j α)
    (r : Fin (d + 1)) (hev : ∀ᶠ s : ℝ in nhds 0, u (p + s • EuclideanSpace.single r 1) = 0) :
    fderiv ℝ u p (EuclideanSpace.single r 1) = 0 := by
  have hd_u := ((u.differentiableAt_of_mem_cell j α hp_cell).hasFDerivAt).comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single r 1)).const_add p) (by simp)
  exact (hd_u.congr_deriv (by simp)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- Checkerboarded space-time function
`φ(t, x) := checkerboardLegendre1D 0 T N_T k t * checkerboardLegendre1D 0 1 N_s k (x 0)`
clamped to `0` outside `closure (spaceTimeBox T d)`, belonging to `SpaceTimeFEMFun d T N_T N_s k`.
-/
noncomputable def checkerboardSpaceTimeFun (T : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (N_T N_s k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SpaceTimeFEMFun d T N_T N_s k where
  toFun p := if (0 ≤ timeCoord p ∧ timeCoord p ≤ T) ∧
      ∀ r : Fin d, 0 ≤ spaceCoord p r ∧ spaceCoord p r ≤ 1 then
    checkerboardLegendre1D 0 T N_T k (timeCoord p) *
      checkerboardLegendre1D 0 1 N_s k (spaceCoord p ⟨0, hd⟩) else 0
  continuousOn_closure :=
    (((continuous_checkerboardLegendre1D hT hNT k).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d + 1)) 0).continuous).mul
      ((continuous_checkerboardLegendre1D zero_lt_one hNs k).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d + 1)) (Fin.succ ⟨0, hd⟩)).continuous)
      ).continuousOn.congr fun p hp ↦ ite_eq_left_iff.mpr fun h ↦
        absurd ((mem_closure_spaceTimeBox_iff hT p).mp hp) h
  cell_mem_coordPoly := fun j α ↦ by
    let qt : ℝ[X] := (-1 : ℝ) ^ (j.val * k) • (Quadrature.shiftedLegendreReal k).comp
      (Polynomial.C ((T / (N_T : ℝ))⁻¹) *
        (Polynomial.X - Polynomial.C (uniformMeshNode 0 T N_T j.val)))
    let qx : ℝ[X] := (-1 : ℝ) ^ ((α ⟨0, hd⟩).val * k) • (Quadrature.shiftedLegendreReal k).comp
      (Polynomial.C (((1 : ℝ) / (N_s : ℝ))⁻¹) *
        (Polynomial.X - Polynomial.C (uniformMeshNode 0 1 N_s (α ⟨0, hd⟩).val)))
    refine ⟨fun p ↦ qt.eval (p 0) * qx.eval (p (Fin.succ ⟨0, hd⟩)),
      two_coord_mul_mem_coordPolySubmodule (Fin.succ_ne_zero _).symm qt qx
        (shiftedLegendre_cell_natDegree_le k _ _ _) (shiftedLegendre_cell_natDegree_le k _ _ _),
      fun p hp ↦ ?_⟩
    have hp_clos := (mem_closure_spaceTimeBox_iff hT p).mp
      (subset_closure (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j α hp))
    have hmem := (mem_spaceTimeCellBox_iff T N_T N_s j α p).mp hp
    have ht_eq := checkerboardLegendre1D_eqOn_cell hT hNT k j (Set.Ioo_subset_Icc_self hmem.1)
    have hx_eq := checkerboardLegendre1D_eqOn_cell zero_lt_one hNs k (α ⟨0, hd⟩)
      (Set.Ioo_subset_Icc_self ((mem_cartesianCellBox_iff N_s α (spaceCoord p)).mp hmem.2 ⟨0, hd⟩))
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_clos h, ht_eq, hx_eq]
    dsimp only; simp [qt, qx, timeCoord_apply, Polynomial.eval_comp, smul_eq_mul, div_eq_inv_mul]
  eq_zero_of_notMem := fun p hp ↦ ite_eq_right_iff.mpr fun h ↦
    absurd ((mem_closure_spaceTimeBox_iff hT p).mpr h) hp

/-- Definitional expansion of `checkerboardSpaceTimeFun`. -/
theorem checkerboardSpaceTimeFun_def (T : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (N_T N_s k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    checkerboardSpaceTimeFun T hd N_T N_s k hT hNT hNs p =
      if (0 ≤ timeCoord p ∧ timeCoord p ≤ T) ∧
          ∀ r : Fin d, 0 ≤ spaceCoord p r ∧ spaceCoord p r ≤ 1 then
        checkerboardLegendre1D 0 T N_T k (timeCoord p) *
          checkerboardLegendre1D 0 1 N_s k (spaceCoord p ⟨0, hd⟩) else 0 := rfl

/-- Evaluation of `checkerboardSpaceTimeFun` on `closure (spaceTimeBox T d)`. -/
theorem checkerboardSpaceTimeFun_of_mem {T : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (N_T N_s k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    checkerboardSpaceTimeFun T hd N_T N_s k hT hNT hNs p =
      checkerboardLegendre1D 0 T N_T k (timeCoord p) *
        checkerboardLegendre1D 0 1 N_s k (spaceCoord p ⟨0, hd⟩) := by
  have hp' := (mem_closure_spaceTimeBox_iff hT p).mp hp
  rw [checkerboardSpaceTimeFun_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp' h

/-- **`k`-point quadrature singularity of Step A1**: for every `k ≥ 1`, `d ≥ 1`, `N_T ≥ 1`,
`N_s ≥ 1`, and `T > 0`, the checkerboarded shifted Legendre function `φ` is nonzero in
`SpaceTimeFEMFun` and in `W^{1, 2}(Ω_T)`, yet `stepA1Bilin T N_T N_s k k φ φ = 0`. -/
theorem exists_nonzero_stepA1Bilin_eq_zero_of_k_pts {k d N_T N_s : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {T : ℝ} (hT : 0 < T) :
    ∃ φ : SpaceTimeFEMFun d T N_T N_s k, φ ≠ 0 ∧ SpaceTimeFEMFun.toW1p hT hNT hNs φ ≠ 0 ∧
      stepA1Bilin T N_T N_s k k φ φ = 0 := by
  let φ := checkerboardSpaceTimeFun T hd N_T N_s k hT hNT hNs
  have h0_clos := (mem_closure_spaceTimeBox_iff hT (0 : EuclideanSpace ℝ (Fin (d + 1)))).mpr
    ⟨⟨le_rfl, hT.le⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hφ0 : φ 0 = 1 := by
    dsimp [φ]; rw [checkerboardSpaceTimeFun_of_mem hd N_T N_s k hT hNT hNs h0_clos]
    simp [timeCoord_apply]
  have hφ_ne : φ ≠ 0 := fun h ↦ by
    have hz : φ 0 = 0 := congrArg (fun u : SpaceTimeFEMFun d T N_T N_s k ↦ u 0) h
    linarith
  refine ⟨φ, hφ_ne, fun hw ↦ hφ_ne (SpaceTimeFEMFun.injective_toW1p hT hNT hNs (by simpa using hw)),
    ?_⟩
  have hst_zero : ∀ idx, φ.dt (spaceTimeGLNode T N_T N_s k idx) = 0 ∧
      φ.gradX (spaceTimeGLNode T N_T N_s k idx) = 0 ∧
      φ (spaceTimeGLNode T N_T N_s k idx) = 0 := fun idx ↦ by
    let p := spaceTimeGLNode T N_T N_s k idx
    have hp_cell := spaceTimeGLNode_mem_cell hT hNT hNs k idx.1.1 idx.1.2 idx.2.1 idx.2.2
    have hp_box := spaceTimeCellBox_le_spaceTimeBox hT hNT hNs idx.1.1 idx.2.1 hp_cell
    have ht0 : checkerboardLegendre1D 0 T N_T k (timeCoord p) = 0 := by
      rw [show timeCoord p = Quadrature.compositeGLNode1D 0 T N_T k idx.1 from rfl]
      exact checkerboardLegendre1D_eval_compositeGLNode1D hT hNT hk idx.1
    have hx0 : checkerboardLegendre1D 0 1 N_s k (spaceCoord p ⟨0, hd⟩) = 0 := by
      simpa [p] using checkerboardLegendre1D_eval_compositeGLNode1D zero_lt_one hNs hk
        (idx.2.1 ⟨0, hd⟩, idx.2.2 ⟨0, hd⟩)
    have hnhds : ∀ r : Fin (d + 1), (fun s : ℝ ↦ p + s • EuclideanSpace.single r 1) ⁻¹'
        (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds (0 : ℝ) := fun r ↦
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa using (spaceTimeBox T d).isOpen.mem_nhds hp_box))
    refine ⟨?_, ?_, by
      dsimp [φ]; rw [checkerboardSpaceTimeFun_of_mem hd N_T N_s k hT hNT hNs
        (subset_closure hp_box), ht0, zero_mul]⟩
    · rw [SpaceTimeFEMFun.dt_def]
      exact fderiv_single_eq_zero_of_eventually_zero φ hp_cell 0
        (Filter.eventually_of_mem (hnhds 0) fun s hs ↦ by
          have hsc : spaceCoord (p + s • EuclideanSpace.single (0 : Fin (d + 1)) 1) ⟨0, hd⟩ =
              spaceCoord p ⟨0, hd⟩ := by simp [spaceCoord_apply]
          dsimp [φ]; rw [checkerboardSpaceTimeFun_of_mem hd N_T N_s k hT hNT hNs
            (subset_closure hs), hsc, hx0, mul_zero])
    · ext r; rw [SpaceTimeFEMFun.gradX_apply, PiLp.zero_apply]
      exact fderiv_single_eq_zero_of_eventually_zero φ hp_cell r.succ
        (Filter.eventually_of_mem (hnhds r.succ) fun s hs ↦ by
          have htc : timeCoord (p + s • EuclideanSpace.single r.succ 1) = timeCoord p := by
            simp [timeCoord_apply, (Fin.succ_ne_zero r).symm]
          dsimp [φ]; rw [checkerboardSpaceTimeFun_of_mem hd N_T N_s k hT hNT hNs
            (subset_closure hs), htc, ht0, zero_mul])
  have hsp_zero : ∀ ix, φ (spaceTimePair T (spatialGLNode N_s k ix)) = 0 := fun ix ↦ by
    have hp_clos := spaceTimePair_mem_closure_spaceTimeBox hT ⟨hT.le, le_rfl⟩
      (subset_closure (spatialGLNode_mem_openBox hNs k ix))
    have hx0 := checkerboardLegendre1D_eval_compositeGLNode1D zero_lt_one hNs hk
      (ix.1 ⟨0, hd⟩, ix.2 ⟨0, hd⟩)
    dsimp [φ]; rw [checkerboardSpaceTimeFun_of_mem hd N_T N_s k hT hNT hNs hp_clos]
    simp only [spaceCoord_spaceTimePair, spatialGLNode_apply]; rw [hx0, mul_zero]
  rw [stepA1Bilin_def]
  simp only [spaceTimeGLQuad_apply, spatialGLQuad_apply]
  rw [Finset.sum_eq_zero (fun idx _ ↦ by
      obtain ⟨hdt, hgrad, hval⟩ := hst_zero idx
      simp [hdt, hgrad, hval]),
    Finset.sum_eq_zero (fun ix _ ↦ by simp [hsp_zero ix]), add_zero]

/-! ### Step A2 `k`-point singularity (`[V_h^k]_0^d` for all `d ≥ 1` and `2 ≤ k ∨ 2 ≤ N_s`) -/

private noncomputable def spatialBump1D (N_s k : ℕ) (s : ℝ) : ℝ :=
  if 2 ≤ k then s * (1 - s) else max 0 (1 - |(N_s : ℝ) * s - 1|)

private lemma spatialBump1D_def (N_s k : ℕ) (s : ℝ) :
    spatialBump1D N_s k s =
      if 2 ≤ k then s * (1 - s) else max 0 (1 - |(N_s : ℝ) * s - 1|) := rfl

private lemma continuous_spatialBump1D (N_s k : ℕ) : Continuous (spatialBump1D N_s k) := by
  have hfn : spatialBump1D N_s k =
      fun s ↦ if 2 ≤ k then s * (1 - s) else max 0 (1 - |(N_s : ℝ) * s - 1|) := rfl
  rw [hfn]
  split_ifs
  · exact continuous_id.mul (continuous_const.sub continuous_id)
  · exact continuous_const.max
      (continuous_const.sub (((continuous_const.mul continuous_id).sub continuous_const).abs))

private lemma spatialBump1D_zero (N_s k : ℕ) : spatialBump1D N_s k 0 = 0 := by
  rw [spatialBump1D_def]
  split_ifs <;> simp

private lemma spatialBump1D_one {N_s k : ℕ} (hkNs : 2 ≤ k ∨ 2 ≤ N_s) :
    spatialBump1D N_s k 1 = 0 := by
  rw [spatialBump1D_def]
  split_ifs with hk
  · ring
  · have hNs : 2 ≤ N_s := hkNs.resolve_left hk
    have hNs_ge : (2 : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast hNs
    rw [mul_one, abs_of_pos (by linarith), max_eq_left (by linarith)]

private lemma exists_mem_Icc_spatialBump1D_ne_zero {N_s k : ℕ} (hNs : 1 ≤ N_s) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, spatialBump1D N_s k s ≠ 0 := by
  by_cases hk : 2 ≤ k
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [spatialBump1D_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    norm_num
  · have hNs_pos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs
    have hNs_ge : (1 : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast hNs
    refine ⟨1 / (N_s : ℝ), ⟨div_nonneg zero_le_one hNs_pos.le,
      div_le_one_of_le₀ hNs_ge hNs_pos.le⟩, ?_⟩
    rw [spatialBump1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      mul_div_cancel₀ _ hNs_pos.ne', sub_self, abs_zero, sub_zero, max_eq_right zero_le_one]
    exact one_ne_zero

private lemma spatialBump1D_cell_poly {N_s k : ℕ} (hk : 1 ≤ k) (hNs : 1 ≤ N_s) (m : Fin N_s) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧
      Set.EqOn (spatialBump1D N_s k) (fun s ↦ q.eval s)
        (Set.Ioo (uniformMeshNode 0 1 N_s m.val) (uniformMeshNode 0 1 N_s (m.val + 1))) := by
  by_cases h2k : 2 ≤ k
  · refine ⟨Polynomial.X * (1 - Polynomial.X), ?_, fun s _ ↦ ?_⟩
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have hX : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
      omega
    · rw [spatialBump1D_def, ite_eq_left_iff.mpr fun h ↦ absurd h2k h]
      simp
  · have hNs_pos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs
    have hbounds : ∀ s ∈ Set.Ioo (uniformMeshNode 0 1 N_s m.val)
        (uniformMeshNode 0 1 N_s (m.val + 1)),
        (m.val : ℝ) < (N_s : ℝ) * s ∧ (N_s : ℝ) * s < (m.val : ℝ) + 1 := fun s hs ↦ by
      have h1 : uniformMeshNode 0 1 N_s m.val < s := hs.1
      have h2 : s < uniformMeshNode 0 1 N_s (m.val + 1) := hs.2
      rw [uniformMeshNode_def, zero_add, sub_zero, one_div] at h1 h2
      have h1' := mul_lt_mul_of_pos_left h1 hNs_pos
      have h2' := mul_lt_mul_of_pos_left h2 hNs_pos
      rw [mul_left_comm, mul_inv_cancel₀ hNs_pos.ne', mul_one] at h1' h2'
      exact ⟨h1', by simpa using h2'⟩
    by_cases hm0 : m.val = 0
    · refine ⟨Polynomial.C (N_s : ℝ) * Polynomial.X,
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp [hk]), fun s hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hbounds s hs
      rw [hm0, Nat.cast_zero] at h1 h2
      rw [zero_add] at h2
      rw [spatialBump1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h h2k,
        abs_of_neg (by linarith), max_eq_right (by linarith)]
      simp
    · by_cases hm1 : m.val = 1
      · refine ⟨Polynomial.C 2 - Polynomial.C (N_s : ℝ) * Polynomial.X,
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp [hk]))),
          fun s hs ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hbounds s hs
        rw [hm1, Nat.cast_one] at h1 h2
        rw [spatialBump1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h h2k,
          abs_of_pos (by linarith), max_eq_right (by linarith)]
        simp; ring
      · refine ⟨0, by simp, fun s hs ↦ ?_⟩
        obtain ⟨h1, _⟩ := hbounds s hs
        have hm2 : (2 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast (by omega : 2 ≤ m.val)
        rw [spatialBump1D_def, ite_eq_right_iff.mpr fun h ↦ absurd h h2k,
          abs_of_pos (by linarith), max_eq_left (by linarith)]
        simp

@[no_expose] private noncomputable def stepA2KernelComp (T : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (N_T N_s k : ℕ) (hk : 1 ≤ k) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SpaceTimeFEMFun d T N_T N_s k where
  toFun p := if (0 ≤ timeCoord p ∧ timeCoord p ≤ T) ∧
      ∀ r : Fin d, 0 ≤ spaceCoord p r ∧ spaceCoord p r ≤ 1 then
    checkerboardLegendre1D 0 T N_T k (timeCoord p) *
      spatialBump1D N_s k (spaceCoord p ⟨0, hd⟩) else 0
  continuousOn_closure :=
    (((continuous_checkerboardLegendre1D hT hNT k).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d + 1)) 0).continuous).mul
      ((continuous_spatialBump1D N_s k).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d + 1)) (Fin.succ ⟨0, hd⟩)).continuous)
      ).continuousOn.congr fun p hp ↦ ite_eq_left_iff.mpr fun h ↦
        absurd ((mem_closure_spaceTimeBox_iff hT p).mp hp) h
  cell_mem_coordPoly := fun j α ↦ by
    let qt : ℝ[X] := (-1 : ℝ) ^ (j.val * k) • (Quadrature.shiftedLegendreReal k).comp
      (Polynomial.C ((T / (N_T : ℝ))⁻¹) *
        (Polynomial.X - Polynomial.C (uniformMeshNode 0 T N_T j.val)))
    obtain ⟨qx, hqx_deg, hqx_eq⟩ := spatialBump1D_cell_poly hk hNs (α ⟨0, hd⟩)
    refine ⟨fun p ↦ qt.eval (p 0) * qx.eval (p (Fin.succ ⟨0, hd⟩)),
      two_coord_mul_mem_coordPolySubmodule (Fin.succ_ne_zero _).symm qt qx
        (shiftedLegendre_cell_natDegree_le k _ _ _) hqx_deg, fun p hp ↦ ?_⟩
    have hp_clos := (mem_closure_spaceTimeBox_iff hT p).mp
      (subset_closure (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j α hp))
    have hmem := (mem_spaceTimeCellBox_iff T N_T N_s j α p).mp hp
    have ht_eq := checkerboardLegendre1D_eqOn_cell hT hNT k j (Set.Ioo_subset_Icc_self hmem.1)
    have hx_eq := hqx_eq ((mem_cartesianCellBox_iff N_s α (spaceCoord p)).mp hmem.2 ⟨0, hd⟩)
    dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_clos h, ht_eq, hx_eq]
    dsimp only; simp [qt, timeCoord_apply, Polynomial.eval_comp, smul_eq_mul, div_eq_inv_mul]
  eq_zero_of_notMem := fun p hp ↦ ite_eq_right_iff.mpr fun h ↦
    absurd ((mem_closure_spaceTimeBox_iff hT p).mpr h) hp

private lemma stepA2KernelComp_of_mem {T : ℝ} {d : ℕ} (hd : 1 ≤ d)
    {N_T N_s k : ℕ} (hk : 1 ≤ k) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    stepA2KernelComp T hd N_T N_s k hk hT hNT hNs p =
      checkerboardLegendre1D 0 T N_T k (timeCoord p) *
        spatialBump1D N_s k (spaceCoord p ⟨0, hd⟩) := by
  have hp' := (mem_closure_spaceTimeBox_iff hT p).mp hp
  change (if _ then _ else _) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp' h

/-- **`k`-point quadrature singularity of Step A2**: for every `d ≥ 1`, `β : ℝ`, `k ≥ 1`,
`N_T ≥ 1`, `N_s ≥ 1`, and `T > 0` with `2 ≤ k ∨ 2 ≤ N_s` (the exact nontriviality regime for
`[V_h^k]_0^d`), there exists a nonzero `σ ∈ [V_h^k]_0^d` with `toW1pVec σ ≠ 0` and
`stepA2Bilin β T N_T N_s k k σ σ = 0`. -/
theorem exists_nonzero_stepA2Bilin_eq_zero_of_k_pts (β : ℝ) {k d N_T N_s : ℕ} (hk : 1 ≤ k)
    (hd : 1 ≤ d) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hkNs : 2 ≤ k ∨ 2 ≤ N_s) {T : ℝ} (hT : 0 < T) :
    ∃ σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k,
      σ ≠ 0 ∧ SpaceTimeNormalZeroFEMFun.toW1pVec hT hNT hNs σ ≠ 0 ∧
        stepA2Bilin β T N_T N_s k k σ σ = 0 := by
  let u := stepA2KernelComp T hd N_T N_s k hk hT hNT hNs
  let σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k :=
    { comp := fun r ↦ if r = ⟨0, hd⟩ then u else 0
      bc_zero := fun r p hp hbc ↦ by
        by_cases hr : r = ⟨0, hd⟩
        · subst hr
          have hu_eq := stepA2KernelComp_of_mem hd hk hT hNT hNs hp
          have hbump0 : spatialBump1D N_s k (spaceCoord p ⟨0, hd⟩) = 0 := by
            rcases hbc with h0 | h1
            · rw [h0, spatialBump1D_zero]
            · rw [h1, spatialBump1D_one hkNs]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show u p = _ from hu_eq, hbump0, mul_zero]
        · simp [hr] }
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := exists_mem_Icc_spatialBump1D_ne_zero (k := k) hNs
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ s₀)
  let p₀ : EuclideanSpace ℝ (Fin (d + 1)) := spaceTimePair 0 x₀
  have hx₀_clos : x₀ ∈ closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) := by
    rw [closure_openBox_eq (a := (0 : Fin d → ℝ)) (b := (1 : Fin d → ℝ)) (fun _ ↦ zero_lt_one)]
    exact fun _ ↦ hs₀
  have hp₀_clos : p₀ ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    spaceTimePair_mem_closure_spaceTimeBox hT ⟨le_rfl, hT.le⟩ hx₀_clos
  have hu₀ : u p₀ ≠ 0 := by
    rw [stepA2KernelComp_of_mem hd hk hT hNT hNs hp₀_clos]
    simp only [p₀, timeCoord_spaceTimePair, spaceCoord_spaceTimePair,
      checkerboardLegendre1D_eval_left, one_mul]
    exact hs₀_ne
  have hσ_ne : σ ≠ 0 := fun h ↦ by
    have hz : σ.comp ⟨0, hd⟩ p₀ = 0 := by rw [h]; rfl
    have hcomp0 : σ.comp ⟨0, hd⟩ p₀ = u p₀ := by simp [σ]
    exact hu₀ (hcomp0 ▸ hz)
  refine ⟨σ, hσ_ne, fun hw ↦ hσ_ne (SpaceTimeNormalZeroFEMFun.injective_toW1pVec hT hNT hNs
    (by simpa using hw)), ?_⟩
  have hnode_zero : ∀ idx,
      σ.divX (spaceTimeGLNode T N_T N_s k idx) = 0 ∧
      σ (spaceTimeGLNode T N_T N_s k idx) = 0 := fun idx ↦ by
    let p := spaceTimeGLNode T N_T N_s k idx
    have hp_cell := spaceTimeGLNode_mem_cell hT hNT hNs k idx.1.1 idx.1.2 idx.2.1 idx.2.2
    have hp_box := spaceTimeCellBox_le_spaceTimeBox hT hNT hNs idx.1.1 idx.2.1 hp_cell
    have ht0 : checkerboardLegendre1D 0 T N_T k (timeCoord p) = 0 := by
      rw [show timeCoord p = Quadrature.compositeGLNode1D 0 T N_T k idx.1 from rfl]
      exact checkerboardLegendre1D_eval_compositeGLNode1D hT hNT hk idx.1
    refine ⟨?_, ?_⟩
    · rw [SpaceTimeNormalZeroFEMFun.divX_def]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r = ⟨0, hd⟩
      · have hnhds : (fun s : ℝ ↦ p + s • EuclideanSpace.single r.succ 1) ⁻¹'
            (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds (0 : ℝ) :=
          ((continuous_const.add
            (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
            (by simpa using (spaceTimeBox T d).isOpen.mem_nhds hp_box))
        have hgrad0 : u.gradX p r = 0 := by
          rw [SpaceTimeFEMFun.gradX_apply]
          exact fderiv_single_eq_zero_of_eventually_zero u hp_cell r.succ
            (Filter.eventually_of_mem hnhds fun s hs ↦ by
              have htc : timeCoord (p + s • EuclideanSpace.single r.succ 1) = timeCoord p := by
                simp [timeCoord_apply, (Fin.succ_ne_zero r).symm]
              rw [stepA2KernelComp_of_mem hd hk hT hNT hNs (subset_closure hs), htc, ht0, zero_mul])
        simpa [σ, hr] using hgrad0
      · simp [σ, hr]
    · ext r
      simp only [SpaceTimeNormalZeroFEMFun.coe_apply, PiLp.zero_apply]
      by_cases hr : r = ⟨0, hd⟩
      · dsimp only [σ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h,
          show u p = _ from stepA2KernelComp_of_mem hd hk hT hNT hNs (subset_closure hp_box),
          ht0, zero_mul]
      · simp [σ, hr]
  rw [stepA2Bilin_def, spaceTimeGLQuad_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    obtain ⟨hdiv, hval⟩ := hnode_zero idx
    simp [hdiv, hval]

/-! ### `(k + 1)`-point exactness and positive definiteness for Step A1 and Step A2 -/

private lemma sq_mem_coordPoly_two_add_one {n k : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : q ∈ coordPolySubmodule (fun _ : Fin n ↦ k)) :
    (fun x ↦ (q x) ^ 2) ∈ coordPolySubmodule (fun _ : Fin n ↦ 2 * (k + 1) - 1) := by
  simpa only [sq] using
    coordPolySubmodule_mono (fun _ ↦ by dsimp; omega) (mul_mem_coordPolySubmodule hq hq)

private lemma stepA1_spaceTime_quad_eq {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (v : SpaceTimeFEMFun d T N_T N_s k) :
    spaceTimeGLQuad T N_T N_s (k + 1)
        (fun p ↦ v.dt p * v.dt p + ⟪v.gradX p, v.gradX p⟫_ℝ + v p * v p) =
      ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ((v.dt p) ^ 2 + ‖v.gradX p‖ ^ 2 + (v p) ^ 2) := by
  choose p_v hp_mem hp_eq using v.cell_mem_coordPoly
  let p_st : Fin N_T → (Fin d → Fin N_s) → (EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
    fun j α x ↦ (fderiv ℝ (p_v j α) x (EuclideanSpace.single 0 1)) ^ 2 +
      (∑ r : Fin d, (fderiv ℝ (p_v j α) x (EuclideanSpace.single r.succ 1)) ^ 2) +
      (p_v j α x) ^ 2
  have hp_st_mem : ∀ j α,
      p_st j α ∈ coordPolySubmodule (fun _ : Fin (d + 1) ↦ 2 * (k + 1) - 1) := fun j α ↦ by
    have hsum_mem : (fun x ↦ ∑ r : Fin d,
        (fderiv ℝ (p_v j α) x (EuclideanSpace.single r.succ 1)) ^ 2) ∈
        coordPolySubmodule (fun _ : Fin (d + 1) ↦ 2 * (k + 1) - 1) := by
      have heq : (fun x ↦ ∑ r : Fin d,
          (fderiv ℝ (p_v j α) x (EuclideanSpace.single r.succ 1)) ^ 2) =
          ∑ r : Fin d, fun x ↦ (fderiv ℝ (p_v j α) x (EuclideanSpace.single r.succ 1)) ^ 2 := by
        ext; simp
      rw [heq]
      exact Submodule.sum_mem _ fun r _ ↦
        sq_mem_coordPoly_two_add_one (fderiv_single_mem_coordPolySubmodule (hp_mem j α) _)
    exact Submodule.add_mem _ (Submodule.add_mem _
      (sq_mem_coordPoly_two_add_one (fderiv_single_mem_coordPolySubmodule (hp_mem j α) 0))
      hsum_mem) (sq_mem_coordPoly_two_add_one (hp_mem j α))
  have hp_st_eq : ∀ j α, Set.EqOn
      (fun p ↦ v.dt p * v.dt p + ⟪v.gradX p, v.gradX p⟫_ℝ + v p * v p) (p_st j α)
      (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro j α p hp
    have hf := v.fderiv_eq_poly_on_cell j α (hp_eq j α) hp
    have hinner : ⟪v.gradX p, v.gradX p⟫_ℝ =
        ∑ r : Fin d, (fderiv ℝ (p_v j α) p (EuclideanSpace.single r.succ 1)) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [SpaceTimeFEMFun.gradX_apply, hf]
    have hv_eq : v p = p_v j α p := hp_eq j α hp
    simp only [p_st, SpaceTimeFEMFun.dt_def, hf, hinner, hv_eq, sq]
  have hquad_st := (spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly hT hNT hNs
    (Nat.le_add_left 1 k) p_st hp_st_mem hp_st_eq).2
  have hst_int : (fun p ↦ v.dt p * v.dt p + ⟪v.gradX p, v.gradX p⟫_ℝ + v p * v p) =
      fun p ↦ (v.dt p) ^ 2 + ‖v.gradX p‖ ^ 2 + (v p) ^ 2 := by
    ext p; rw [real_inner_self_eq_norm_sq]; ring
  rw [hquad_st, hst_int]

/-- **`(k + 1)`-point exactness of Step A1**: under `q = k + 1` Gauss–Legendre points per
direction, `stepA1Bilin T N_T N_s (k + 1) k v v` equals `‖toW1p v‖² + ∫_Ω v(T, x)² dx`. -/
theorem stepA1Bilin_eq_continuous_norm_sq_of_k_add_one_pts {T : ℝ} (hT : 0 < T)
    {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (v : SpaceTimeFEMFun d T N_T N_s k) :
    stepA1Bilin T N_T N_s (k + 1) k v v = ‖SpaceTimeFEMFun.toW1p hT hNT hNs v‖ ^ 2 +
      ∫ x in (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d))),
        (v (spaceTimePair T x)) ^ 2 := by
  obtain ⟨q_tr, hq_tr_mem, hq_tr_eq⟩ := v.terminalTrace_mem_piecewise_coordPoly hT hNT hNs
  have hq_tr_eq' : ∀ α, Set.EqOn (fun x ↦ (v (spaceTimePair T x)) ^ 2) (fun x ↦ (q_tr α x) ^ 2)
      (cartesianCellBox N_s α : Set (EuclideanSpace ℝ (Fin d))) := fun α x hx ↦ by
    have hq : v (spaceTimePair T x) = q_tr α x := hq_tr_eq α hx
    dsimp only; rw [hq]
  have hquad_sp := (spatialGLQuad_eq_integral_of_piecewise_coordPoly hNs
    (Nat.le_add_left 1 k) (fun α x ↦ (q_tr α x) ^ 2)
    (fun α ↦ sq_mem_coordPoly_two_add_one (hq_tr_mem α)) hq_tr_eq').2
  have hsp_int : (fun x ↦ v (spaceTimePair T x) * v (spaceTimePair T x)) =
      fun x ↦ (v (spaceTimePair T x)) ^ 2 := by ext; rw [sq]
  rw [stepA1Bilin_def, stepA1_spaceTime_quad_eq hT hNT hNs v, hsp_int, hquad_sp,
    ← SpaceTimeFEMFun.norm_sq_toW1p_eq_integral hT hNT hNs v]

/-- **`(k + 1)`-point positive definiteness of Step A1**: under `q = k + 1` points per direction,
`0 < stepA1Bilin T N_T N_s (k + 1) k v v` for every nonzero `v ∈ V_h^k`. -/
theorem stepA1Bilin_posDef_of_k_add_one_pts {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {v : SpaceTimeFEMFun d T N_T N_s k}
    (hv : v ≠ 0) : 0 < stepA1Bilin T N_T N_s (k + 1) k v v := by
  rw [stepA1Bilin_eq_continuous_norm_sq_of_k_add_one_pts hT hNT hNs v]
  have hw_ne : SpaceTimeFEMFun.toW1p hT hNT hNs v ≠ 0 := fun h ↦
    hv (SpaceTimeFEMFun.injective_toW1p hT hNT hNs (by simpa using h))
  have h2 : 0 ≤ ∫ x in (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))), (v (spaceTimePair T x)) ^ 2 :=
    setIntegral_nonneg (openBox _ _).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hw_ne)]

private lemma stepA2_integrand_eq_integral {β T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    IntegrableOn (fun p ↦ β ^ 2 * (σ.divX p) ^ 2 + ‖σ p‖ ^ 2)
      (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume ∧
      stepA2Bilin β T N_T N_s (k + 1) k σ σ =
        ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          (β ^ 2 * (σ.divX p) ^ 2 + ‖σ p‖ ^ 2) := by
  choose p_c hp_mem hp_eq using fun r : Fin d ↦ fun j α ↦ (σ.comp r).cell_mem_coordPoly j α
  let p_st : Fin N_T → (Fin d → Fin N_s) → (EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
    fun j α x ↦ β ^ 2 * (∑ r : Fin d, fderiv ℝ (p_c r j α) x (EuclideanSpace.single r.succ 1)) ^ 2 +
      ∑ r : Fin d, (p_c r j α x) ^ 2
  have hp_st_mem : ∀ j α,
      p_st j α ∈ coordPolySubmodule (fun _ : Fin (d + 1) ↦ 2 * (k + 1) - 1) := fun j α ↦ by
    have hdiv_m : (fun x ↦ ∑ r : Fin d, fderiv ℝ (p_c r j α) x (EuclideanSpace.single r.succ 1)) ∈
        coordPolySubmodule (fun _ : Fin (d + 1) ↦ k) := by
      have heq : (fun x ↦ ∑ r : Fin d, fderiv ℝ (p_c r j α) x (EuclideanSpace.single r.succ 1)) =
          ∑ r : Fin d, fun x ↦ fderiv ℝ (p_c r j α) x (EuclideanSpace.single r.succ 1) := by
        ext; simp
      rw [heq]
      exact Submodule.sum_mem _ fun r _ ↦ fderiv_single_mem_coordPolySubmodule (hp_mem r j α) r.succ
    have hsum_sq : (fun x ↦ ∑ r : Fin d, (p_c r j α x) ^ 2) ∈
        coordPolySubmodule (fun _ : Fin (d + 1) ↦ 2 * (k + 1) - 1) := by
      have heq : (fun x ↦ ∑ r : Fin d, (p_c r j α x) ^ 2) =
          ∑ r : Fin d, fun x ↦ (p_c r j α x) ^ 2 := by ext; simp
      rw [heq]; exact Submodule.sum_mem _ fun r _ ↦ sq_mem_coordPoly_two_add_one (hp_mem r j α)
    exact Submodule.add_mem _ (Submodule.smul_mem _ (β ^ 2) (sq_mem_coordPoly_two_add_one hdiv_m))
      hsum_sq
  have hp_st_eq : ∀ j α, Set.EqOn
      (fun p ↦ β ^ 2 * σ.divX p * σ.divX p + ⟪σ p, σ p⟫_ℝ) (p_st j α)
      (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro j α p hp
    have hdiv : σ.divX p =
        ∑ r : Fin d, fderiv ℝ (p_c r j α) p (EuclideanSpace.single r.succ 1) := by
      rw [SpaceTimeNormalZeroFEMFun.divX_def]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [SpaceTimeFEMFun.gradX_apply, (σ.comp r).fderiv_eq_poly_on_cell j α (hp_eq r j α) hp]
    have hnorm : ⟪σ p, σ p⟫_ℝ = ∑ r : Fin d, (p_c r j α p) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun r _ ↦ by
        have hc : σ.comp r p = p_c r j α p := hp_eq r j α hp
        simp [hc]
    simp only [p_st, hdiv, hnorm, sq, mul_assoc]
  obtain ⟨hint, hquad⟩ := spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly
    hT hNT hNs (Nat.le_add_left 1 k) p_st hp_st_mem hp_st_eq
  have hintegrand : (fun p ↦ β ^ 2 * σ.divX p * σ.divX p + ⟪σ p, σ p⟫_ℝ) =
      fun p ↦ β ^ 2 * (σ.divX p) ^ 2 + ‖σ p‖ ^ 2 := by
    ext p; rw [real_inner_self_eq_norm_sq]; ring
  rw [hintegrand] at hint hquad
  exact ⟨hint, by rw [stepA2Bilin_def, hintegrand, hquad]⟩

/-- **`(k + 1)`-point exactness of Step A2**: under `q = k + 1` Gauss–Legendre points per
direction, `stepA2Bilin β T N_T N_s (k + 1) k σ σ` equals the exact continuous `H(div)`
squared norm `∫_{Ω_T} (β² (∇_x · σ)² + |σ|²) dp`. -/
theorem stepA2Bilin_eq_continuous_norm_sq_of_k_add_one_pts (β : ℝ) {T : ℝ} (hT : 0 < T)
    {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    stepA2Bilin β T N_T N_s (k + 1) k σ σ =
      ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (β ^ 2 * (σ.divX p) ^ 2 + ‖σ p‖ ^ 2) := (stepA2_integrand_eq_integral hT hNT hNs σ).2

/-- **`(k + 1)`-point positive definiteness of Step A2**: under `q = k + 1` points per direction,
`0 < stepA2Bilin β T N_T N_s (k + 1) k σ σ` for every nonzero `σ ∈ [V_h^k]_0^d` and every
`β ∈ ℝ`. -/
theorem stepA2Bilin_posDef_of_k_add_one_pts (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k}
    (hσ : σ ≠ 0) : 0 < stepA2Bilin β T N_T N_s (k + 1) k σ σ := by
  obtain ⟨hint_rhs, hquad⟩ := stepA2_integrand_eq_integral (β := β) hT hNT hNs σ
  rw [hquad]
  have hcomp_ne : ∃ r : Fin d, σ.comp r ≠ 0 := by
    by_contra h; push Not at h
    exact hσ (SpaceTimeNormalZeroFEMFun.ext fun r p ↦ by rw [h r]; rfl)
  obtain ⟨r₀, hr₀⟩ := hcomp_ne
  have hmem_comp : IntegrableOn (fun p ↦ (σ.comp r₀ p) ^ 2)
      (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume :=
    IntegrableOn.congr_fun ((SpaceTimeFEMFun.memLp_spaceTimeFEMFun (σ.comp r₀)).norm.integrable_sq)
      (fun _ _ ↦ by simp) (spaceTimeBox T d).isOpen.measurableSet
  have hr₀_pos : 0 < ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (σ.comp r₀ p) ^ 2 :=
    lt_of_le_of_ne (setIntegral_nonneg (spaceTimeBox T d).isOpen.measurableSet
      fun _ _ ↦ sq_nonneg _) (Ne.symm fun hz ↦
        hr₀ (SpaceTimeFEMFun.eq_zero_of_integral_sq_eq_zero (σ.comp r₀) hz))
  have hnorm_ge : ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (σ.comp r₀ p) ^ 2 ≤
      ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (β ^ 2 * (σ.divX p) ^ 2 + ‖σ p‖ ^ 2) :=
    setIntegral_mono_on hmem_comp hint_rhs (spaceTimeBox T d).isOpen.measurableSet fun p _ ↦ by
      have hcomp_le : (σ.comp r₀ p) ^ 2 ≤ ‖σ p‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ((σ p) r)) (Finset.mem_univ r₀)
      linarith [mul_nonneg (sq_nonneg β) (sq_nonneg (σ.divX p))]
  exact lt_of_lt_of_le hr₀_pos hnorm_ge

end Papers.arxiv_2306_06287
