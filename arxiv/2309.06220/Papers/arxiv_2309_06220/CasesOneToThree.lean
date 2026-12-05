module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.BlockReduction

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 Completeness: Cases 1–3 and Shared Case Helpers

Shared helpers and proofs of `MainAlgIter` for minimal Cases 1–3 (`c = 0, 1, 2`) of Fisher–Liu
(`arXiv:2309.06220`, Section 5, `\label{sec:proof}`), proved under standard Lean axioms in
`namespace Papers.«arxiv-2309.06220»`.

## Source correspondence

`main.tex` (`arXiv:2309.06220`), Section 5 (`\label{sec:proof}`,
Cases 1–3, lines 797–814). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Shared Helpers for Cases 1–8 -/

section Helpers

/-- A form with `NotEarlierCase c` (`0 < c`) has nonzero residue rank. -/
theorem not_caseTable0_of_notEarlier {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {c : Fin 8} (hc : 0 < c) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hnot : NotEarlierCase 𝒪 (K := K) c H) : rankQuad (redQuad 𝒪 H) ≠ 0 := by
  intro hr
  rw [rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K), valQuad_pos_iff] at hr
  rw [notEarlierCase_def] at hnot
  refine (hnot 0 hc 1).1 ?_
  rw [caseTableHyp_def]
  intro i j
  have h1 : coeffUpper (mapQuad (algebraMap 𝒪 K) H) i j =
      algebraMap 𝒪 K (coeffUpper (quadGLOAct H 1) i j) := by
    rw [quadGLOAct_one, coeffUpper_mapQuad]
  have htab : caseTable 0 i j = 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rw [← h1, htab]
  exact_mod_cast hr i j

/-- If `3 ≤ rank Hbar`, then `ImmediateAccepts` is false. -/
theorem not_immediateAccepts_of_rank_ge_three {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hr : 3 ≤ rankQuad (redQuad 𝒪 H)) : ¬ ImmediateAccepts 𝒪 (K := K) π hπ H := by
  intro h
  rw [immediateAccepts_def] at h
  rcases h with h0 | h2 | h3
  · omega
  · rw [step2Accepts_def] at h2; omega
  · rw [step3Accepts_def] at h3; omega

/-- If `3 ≤ rank Hbar`, then `Step4HasNonneg` is false. -/
theorem not_step4HasNonneg_of_rank_ge_three {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hr : 3 ≤ rankQuad (redQuad 𝒪 H)) : ¬ Step4HasNonneg 𝒪 (K := K) π hπ H := by
  intro h
  rw [step4HasNonneg_def] at h
  rcases h with ⟨P, hP, _⟩
  rw [step4Candidates_def, Set.mem_ofPred_eq] at hP
  rcases hP.1 with h1 | h2 <;> omega

/-- General valuation nonnegativity bridge for diagonal `diagPi 𝒪 π w₀` from `CaseTableHyp c`. -/
theorem valQuad_diagPi_nonneg_of_caseTableHyp {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} {w₀ : Fin 4 → ℤ}
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) c H)
    (hle : ∀ i j : Fin 6, weightExp w₀ i j - 1 ≤ caseTable c i j) :
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))) := by
  rw [valQuad_diagPi_nonneg_iff 𝒪 hπ]
  rw [caseTableHyp_def] at hH
  intro i j
  exact le_trans (WithTop.coe_le_coe.mpr (hle i j)) (hH i j)

/-- Specialization of `valQuad_diagPi_nonneg_of_caseTableHyp` to `op1Mat` in Case 4 (`c = 3`). -/
theorem valQuad_op1Mat_nonneg_of_caseTableHyp3 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 3 H) :
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero))) := by
  rw [op1Mat_def]
  exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH fun i j ↦ by
    rw [op1Weight_def]; fin_cases i <;> fin_cases j <;> decide

/-- Specialization of `valQuad_diagPi_nonneg_of_caseTableHyp` to `op2Mat` in Case 4 (`c = 3`). -/
theorem valQuad_op2Mat_nonneg_of_caseTableHyp3 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 3 H) :
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero))) := by
  rw [op2Mat_def]
  exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH fun i j ↦ by
    rw [op2Weight_def]; fin_cases i <;> fin_cases j <;> decide

/-- Specialization of `valQuad_diagPi_nonneg_of_caseTableHyp` to `op3Mat` in Case 4 (`c = 3`). -/
theorem valQuad_op3Mat_nonneg_of_caseTableHyp3 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 3 H) :
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero))) := by
  rw [op3Mat_def]
  exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH fun i j ↦ by
    rw [op3Weight_def]; fin_cases i <;> fin_cases j <;> decide

/-- Explicit `PGL_4`-preservation of `IsToTryTrans` for `(1, 0)`-preserving integral bases under
`op3Mat`. -/
theorem op3Mat_conj_mem_glO {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (V : GL (Fin 4) 𝒪)
    (hV : ∀ i : Fin 4, i ≠ 0 → IsLocalRing.residue 𝒪 (V.1 i 0) = 0) :
    ∃ Q : GL (Fin 4) 𝒪,
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) V * op3Mat 𝒪 π hπ.ne_zero =
        op3Mat 𝒪 π hπ.ne_zero * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q := by
  have hk := (keylemma (K := K) hπ 1 V).mpr fun v hv ↦ by
    rcases hv with ⟨u, hu, rfl⟩
    rw [show ({v : Fin 4 → IsLocalRing.ResidueField 𝒪 | ∃ i : Fin 4, (i : ℕ) < 1 ∧
        v = Pi.single i 1} : Set _) = {Pi.single 0 1} from by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ by
          have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi); subst hi0; exact hx,
        fun hx ↦ ⟨0, by decide, hx⟩⟩] at hu ⊢
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨c * (V.1.map (IsLocalRing.residue 𝒪) 0 0), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have hcol : (V.1.map (IsLocalRing.residue 𝒪) *ᵥ Pi.single 0 1) i =
        if i = 0 then V.1.map (IsLocalRing.residue 𝒪) 0 0 else 0 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
      · by_cases hi0 : i = 0
        · subst hi0; simp
        · simp [hi0, hV i hi0]
      · intro j _ hj; simp [hj]
      · simp
    rw [hcol]
    split_ifs <;> ring
  obtain ⟨Q, hQ⟩ := hk
  have hop3 : (op3Mat 𝒪 (K := K) π hπ.ne_zero).1 = diagPrefixPi 𝒪 K π 1 := by
    rw [op3Mat_def, diagPrefixPi_def]; ext i j; rw [coe_diagPi]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      fin_cases i <;> simp [op3Weight_def]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hpi : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
  refine ⟨Q, Units.ext ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hop3]
  change V.1.map (algebraMap 𝒪 K) * diagPrefixPi 𝒪 K π 1 =
    diagPrefixPi 𝒪 K π 1 * Q.1.map (algebraMap 𝒪 K)
  rw [hQ, Matrix.mul_assoc, Matrix.mul_assoc,
    show diagPrefixPiInv 𝒪 K π 1 * diagPrefixPi 𝒪 K π 1 = 1 by
      rw [diagPrefixPiInv_def, diagPrefixPi_def, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp [hpi],
    Matrix.mul_one]

end Helpers

/-! ### 2. Case 1 (`c = 0`, `w = (0, 0, 0, 0)`, `col = 0`) -/

section Case1

/-- **Section 5, Case 1**: any `H` satisfying `CaseTableHyp 0 H` (`v(H) > 0`) is accepted by
`MainAlgIter` at `fuel = 0` via Step 1. -/
theorem case1_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 0 H) :
    MainAlgIter 𝒪 (K := K) π hπ 0 H := by
  rw [mainAlgIter_zero, rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K), valQuad_pos_iff]
  rw [caseTableHyp_def] at hH
  intro i j
  have htab : caseTable 0 i j = 1 := by
    fin_cases i <;> fin_cases j <;> decide
  have hhi := hH i j
  rw [htab] at hhi
  simpa [coeffUpper_mapQuad] using hhi

end Case1

/-! ### 3. Case 2 (`c = 1`, `w = (0, 0, 0, 1)`, `col = 1`) -/

section Case2

private theorem case2_alphaPlane_le_kerQuad {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 1 H) :
    alphaPlane (IsLocalRing.ResidueField 𝒪) ≤ kerQuad (redQuad 𝒪 H) := by
  rw [alphaPlane_def, show Submodule.span (IsLocalRing.ResidueField 𝒪)
      {(Pi.single 0 (1 : IsLocalRing.ResidueField 𝒪) : Fin 6 → IsLocalRing.ResidueField 𝒪),
        Pi.single 1 1, Pi.single 2 1} = spanFin6 {0, 1, 2} by
    rw [spanFin6_def]; congr 1; ext; simp]
  refine spanFin6_le_kerQuad_of_coeffUpper (redQuad 𝒪 H) {0, 1, 2} fun i hi j ↦ ?_
  refine coeffUpper_redQuad_eq_zero_of_caseTableHyp hH ?_
  fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
    first | exact absurd hi (by decide) | decide

private theorem case2_op1Mat_valQuad_pos {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 1 H) :
    0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero))) := by
  rw [caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ] at hH
  have hw : op1Weight = caseWeights8 1 := by
    rw [op1Weight_def, caseWeights8_def]; ext i; fin_cases i <;> decide
  rwa [op1Mat_def, hw]

private theorem case2_step2Accepts_of_rank_one {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 1 H) (hr : rankQuad (redQuad 𝒪 H) = 1) :
    Step2Accepts 𝒪 (K := K) π hπ H := by
  let k := IsLocalRing.ResidueField 𝒪
  have hle_α : alphaPlane k ≤ kerQuad (redQuad 𝒪 H) := case2_alphaPlane_le_kerQuad hH
  have hortho_le : orthoG (kerQuad (redQuad 𝒪 H)) ≤ alphaPlane k := by
    have hα_ortho : orthoG (alphaPlane k) = alphaPlane k :=
      orthoG_eq_self_of_finrank_eq_three _ (isTotallyIsotropic_alphaPlane k) (finrank_alphaPlane k)
    exact (orthoG_anti hle_α).trans hα_ortho.le
  have h_iso : QuadraticMap.IsTotallyIsotropic (kleinG k) (orthoG (kerQuad (redQuad 𝒪 H))) :=
    (isTotallyIsotropic_alphaPlane k).mono hortho_le
  obtain ⟨Pbar, hPbar⟩ := (exists_gl_pglAct_eq_z34_sq_iff (redQuad 𝒪 H) hr).mpr h_iso
  obtain ⟨U, hU⟩ := gl_map_residue_surjective (𝒪 := 𝒪) Pbar
  have hred : redQuad 𝒪 (quadGLOAct H U) = QuadraticMap.proj 5 5 := by
    rw [redQuad_quadGLOAct, quadGLOAct_def, hU, Units.val_inv_eq_inv_val,
      Matrix.GeneralLinearGroup.val_det_apply]
    exact hPbar
  let Ubar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
  let W : Submodule k (Fin 6 → k) := (alphaPlane k).comap (wedge2 Ubar.1).mulVecLin
  rw [step2Accepts_def]
  refine ⟨hr, U, W, ?_⟩
  rw [step2Witness_def]
  refine ⟨hred, ?_⟩
  rw [mem_step2CommonIsotropicSet_iff]
  have hker_proj : kerQuad (QuadraticMap.proj (R := k) (n := Fin 6) 5 5) =
      spanFin6 {0, 1, 2, 3, 4} := by
    ext z; simp only [mem_kerQuad_iff, QuadraticMap.proj_apply, mul_eq_zero, or_self,
      LinearMap.ext_iff, LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar, Pi.add_apply, mem_spanFin6_iff]
    exact ⟨fun ⟨hz, _⟩ i hi ↦ by fin_cases i <;> simp at hi; exact hz,
      fun hz ↦ ⟨hz 5 (by decide), fun _ ↦ by simp [hz 5 (by decide)]⟩⟩
  have hker_comap : (kerQuad (redQuad 𝒪 H)).comap (wedge2 Ubar.1).mulVecLin =
      spanFin6 {0, 1, 2, 3, 4} := by
    rw [← hker_proj, ← hred, redQuad_quadGLOAct, quadGLOAct_def]
    have hsmul : kerQuad ((((Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).det⁻¹ :
        kˣ) : k) • (redQuad 𝒪 H).comp (wedge2 Ubar.1).mulVecLin) =
        kerQuad ((redQuad 𝒪 H).comp (wedge2 Ubar.1).mulVecLin) := by
      have hne : (((Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).det⁻¹ :
          kˣ) : k) ≠ 0 := Units.ne_zero _
      ext z
      simp only [mem_kerQuad_iff, smul_apply, smul_eq_mul, mul_eq_zero, hne, false_or,
        LinearMap.ext_iff, LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar, ← mul_sub]
    rw [hsmul, kerQuad_comp_wedge2]
  have hW_le : W ≤ spanFin6 {0, 1, 2, 3, 4} := hker_comap ▸ Submodule.comap_mono hle_α
  have hW_dim : Module.finrank k W = 3 := by
    rw [show W = (alphaPlane k).map (wedge2 Ubar⁻¹.1).mulVecLin from
      comap_wedge2_eq_map_inv (alphaPlane k) Ubar, finrank_map_wedge2, finrank_alphaPlane]
  have hW_isoG : QuadraticMap.IsTotallyIsotropic (kleinG k) W := by
    rw [show W = (alphaPlane k).map (wedge2 Ubar⁻¹.1).mulVecLin from
      comap_wedge2_eq_map_inv (alphaPlane k) Ubar]
    exact isTotallyIsotropic_map_wedge2 (alphaPlane k) (isTotallyIsotropic_alphaPlane k) Ubar⁻¹
  refine ⟨hW_le, hW_dim, hW_isoG, ?_⟩
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro w hw
  choose z hz_res using fun i : Fin 6 ↦ IsLocalRing.residue_surjective (w i)
  let z' : Fin 6 → 𝒪 := ![z 0, z 1, z 2, z 3, z 4, 0]
  have hz'_res : (fun i ↦ IsLocalRing.residue 𝒪 (z' i)) = w := by
    ext i; fin_cases i
    · exact hz_res 0
    · exact hz_res 1
    · exact hz_res 2
    · exact hz_res 3
    · exact hz_res 4
    · simpa [z'] using ((mem_spanFin6_iff _ _).mp (hW_le hw) 5 (by decide)).symm
  let y : Fin 6 → 𝒪 := wedge2 U.1 *ᵥ z'
  have hy_res : (fun i ↦ IsLocalRing.residue 𝒪 (y i)) = wedge2 Ubar.1 *ᵥ w := by
    ext i
    simp only [y, Ubar, Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmap : IsLocalRing.residue 𝒪 (wedge2 U.1 i j) =
        wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).1 i j := by
      change IsLocalRing.residue 𝒪 (wedge2 U.1 i j) =
        wedge2 (U.1.map (IsLocalRing.residue 𝒪)) i j
      rw [← map_wedge2]; rfl
    rw [hmap, ← hz'_res]
  have hy_in_α : (fun i ↦ IsLocalRing.residue 𝒪 (y i)) ∈ alphaPlane k := by
    rw [hy_res]; exact hw
  have hy_ge1 (i : Fin 6) (hi : 3 ≤ (i : ℕ)) :
      (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (y i)) := by
    rw [valK_pos_iff_residue_eq_zero]
    have hα_sub : alphaPlane k = spanFin6 {0, 1, 2} := by
      rw [alphaPlane_def, spanFin6_def]; congr 1; ext; simp
    have hy0 := (mem_spanFin6_iff {0, 1, 2} _).mp (hα_sub ▸ hy_in_α) i
    fin_cases i <;> simp at hi <;> exact hy0 (by decide)
  have hHy_ge2 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H y)) := by
    have hHtab := (caseTableHyp_def 𝒪 (K := K) 1 H).mp hH
    have hsum : algebraMap 𝒪 K (H y) = ∑ i : Fin 6, ∑ j ∈ Finset.Ici i,
        algebraMap 𝒪 K (coeffUpper H i j) *
          (algebraMap 𝒪 K (y i) * algebraMap 𝒪 K (y j)) := by
      rw [← mapQuad_apply_comp (algebraMap 𝒪 K) H y]
      conv_lhs => rw [← quadOfUpper_coeffUpper (mapQuad (algebraMap 𝒪 K) H), quadOfUpper_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeffUpper_mapQuad, Function.comp_apply, Function.comp_apply]; ring
    rw [hsum]
    refine le_valK_sum 𝒪 _ _ fun i _ ↦ le_valK_sum 𝒪 _ _ fun j hij ↦ ?_
    rw [valK_mul, valK_mul]
    have h0 : (0 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) :=
      valK_algebraMap_nonneg 𝒪 _
    have hyi0 := valK_algebraMap_nonneg 𝒪 (K := K) (y i)
    have hyj0 := valK_algebraMap_nonneg 𝒪 (K := K) (y j)
    by_cases hi3 : (i : ℕ) < 3
    · by_cases hj3 : (j : ℕ) < 3
      · have hc2 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
          have hc : (caseTable 1 i j : WithTop ℤ) = 2 := by
            have hd : caseTable 1 i j = 2 := by
              fin_cases i <;> fin_cases j <;>
                first | exact absurd hi3 (by decide) | exact absurd hj3 (by decide) | decide
            rw [hd]; rfl
          exact hc ▸ hHtab i j
        simpa using add_le_add hc2 (add_nonneg hyi0 hyj0)
      · have hc1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
          have hc : (caseTable 1 i j : WithTop ℤ) = 1 := by
            have hd : caseTable 1 i j = 1 := by
              fin_cases i <;> fin_cases j <;>
                first | exact absurd hi3 (by decide) | exact absurd hj3 (by decide) | decide
            rw [hd]; rfl
          exact hc ▸ hHtab i j
        have h2eq : (2 : WithTop ℤ) = 1 + (0 + 1) := rfl
        rw [h2eq]
        exact add_le_add hc1 (add_le_add hyi0 (hy_ge1 j (Nat.le_of_not_lt hj3)))
    · have hj3 : 3 ≤ (j : ℕ) := (Nat.le_of_not_lt hi3).trans (Fin.le_iff_val_le_val.mp
        (Finset.mem_Ici.mp hij))
      have h2eq : (2 : WithTop ℤ) = 0 + (1 + 1) := rfl
      rw [h2eq]
      exact add_le_add h0 (add_le_add (hy_ge1 i (Nat.le_of_not_lt hi3)) (hy_ge1 j hj3))
  let H' := quadGLOAct H U
  have hH'z : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H' z')) := by
    have hdet : valK 𝒪 (algebraMap 𝒪 K ((U.det⁻¹ : 𝒪ˣ) : 𝒪)) = 0 := valK_algebraMap_unit 𝒪 _
    rw [show H' z' = ((U.det⁻¹ : 𝒪ˣ) : 𝒪) * H y from quadGLOAct_apply H U z',
      map_mul, valK_mul, hdet, zero_add]
    exact hHy_ge2
  let H₁ := Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪 (K := K)).mp
    (valQuad_step2SubForm_nonneg 𝒪 hπ H' hred))
  have hH₁ : mapQuad (algebraMap 𝒪 K) H₁ = step2SubForm 𝒪 (K := K) π H' :=
    Classical.choose_spec ((exists_integral_lift_of_valQuad_nonneg 𝒪 (K := K)).mp
      (valQuad_step2SubForm_nonneg 𝒪 hπ H' hred))
  have hH₁z : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H₁ z')) := by
    have hmap : algebraMap 𝒪 K (H₁ z') =
        (algebraMap 𝒪 K π)⁻¹ * algebraMap 𝒪 K (H' z') := by
      have hm := mapQuad_apply_comp (algebraMap 𝒪 K) H₁ z'
      rw [hH₁, step2SubForm_apply] at hm
      have hvec : ![((algebraMap 𝒪 K ∘ z') 0), ((algebraMap 𝒪 K ∘ z') 1),
          ((algebraMap 𝒪 K ∘ z') 2), ((algebraMap 𝒪 K ∘ z') 3),
          ((algebraMap 𝒪 K ∘ z') 4), (0 : K)] = algebraMap 𝒪 K ∘ z' := by
        ext i; fin_cases i <;> simp [z']
      rw [hvec, mapQuad_apply_comp] at hm
      exact hm.symm
    rw [hmap, valK_mul, valK_inv, valK_algebraMap_pi 𝒪 hπ]
    cases hv : valK 𝒪 (algebraMap 𝒪 K (H' z')) with
    | top => simp
    | coe v =>
        rw [hv, ← WithTop.coe_ofNat, WithTop.coe_le_coe] at hH'z
        rw [← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        omega
  have hres0 : IsLocalRing.residue 𝒪 (H₁ z') = 0 :=
    (valK_pos_iff_residue_eq_zero 𝒪 (H₁ z')).mp hH₁z
  rw [step2RedSubForm_eq_redQuad 𝒪 hπ H' H₁ hred hH₁, ← hz'_res, redQuad_def]
  exact (mapQuad_apply_comp (IsLocalRing.residue 𝒪) H₁ z').trans hres0

/-- **Section 5, Case 2**: any minimal Case 2 form (`c = 1`) is accepted in `fuel = 1`
iteration. -/
theorem case2_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 1 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 1 H) :
    MainAlgIter 𝒪 (K := K) π hπ 1 H := by
  let k := IsLocalRing.ResidueField 𝒪
  have hle_α : alphaPlane k ≤ kerQuad (redQuad 𝒪 H) := case2_alphaPlane_le_kerQuad hH
  have hα_sub : alphaPlane k = spanFin6 {0, 1, 2} := by
    rw [alphaPlane_def, spanFin6_def]; congr 1; ext; simp
  have hr_le : rankQuad (redQuad 𝒪 H) ≤ 3 := by
    simpa using rankQuad_le_of_spanFin6_le_kerQuad (redQuad 𝒪 H) {0, 1, 2} (hα_sub ▸ hle_α)
  have hr_ne : rankQuad (redQuad 𝒪 H) ≠ 0 := not_caseTable0_of_notEarlier (by decide) hnot
  have hpos_op1 := case2_op1Mat_valQuad_pos hπ hH
  rw [mainAlgIter_succ]
  rcases (by omega : rankQuad (redQuad 𝒪 H) = 1 ∨ rankQuad (redQuad 𝒪 H) = 2 ∨
      rankQuad (redQuad 𝒪 H) = 3) with hr1 | hr2 | hr3
  · rw [immediateAccepts_def]
    exact Or.inl (Or.inr (Or.inl (case2_step2Accepts_of_rank_one π hπ hH hr1)))
  · rw [immediateAccepts_def]
    refine Or.inl (Or.inr (Or.inr ?_))
    rw [step3Accepts_def]
    refine ⟨hr2, alphaPlane k, ?_, Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero),
      (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl,
        isToTryTrans_one_alphaPlane 𝒪 π hπ.ne_zero⟩, hpos_op1⟩
    rw [step5Subspaces_of_rankQuad_eq_two _ hr2, mem_codimOneIsotropicSet_iff]
    refine ⟨hle_α, ?_, isTotallyIsotropic_alphaPlane k⟩
    have hsum6 := finrank_kerQuad_add_rankQuad_eq_six (redQuad 𝒪 H)
    have hfa : Module.finrank (IsLocalRing.ResidueField 𝒪) (alphaPlane k) = 3 := by
      simpa only [k] using finrank_alphaPlane k
    rw [hfa]
    omega
  · refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ (by omega), ?_⟩
    have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H :=
      not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero (by omega)
    have hker_eq : kerQuad (redQuad 𝒪 H) = alphaPlane k :=
      (Submodule.eq_of_le_of_finrank_eq hle_α (by
        have hsum6 := finrank_kerQuad_add_rankQuad_eq_six (redQuad 𝒪 H)
        have hfa : Module.finrank (IsLocalRing.ResidueField 𝒪) (alphaPlane k) = 3 := by
          simpa only [k] using finrank_alphaPlane k
        dsimp only [k] at *
        rw [hfa]; omega)).symm
    have hsub5 : step5Subspaces k (redQuad 𝒪 H) = {alphaPlane k} := by
      rw [step5Subspaces_of_isTotallyIsotropic (hker_eq ▸ isTotallyIsotropic_alphaPlane k),
        hker_eq]
    have hmem_op1 : Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero) ∈
        step5Candidates 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
      exact ⟨Or.inr (Or.inl hr3), alphaPlane k, Set.mem_singleton _,
        (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl,
          isToTryTrans_one_alphaPlane 𝒪 π hπ.ne_zero⟩⟩
    have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step5HasNonneg_def]
      exact ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), hmem_op1, hpos_op1.le⟩
    simp only [hn4, ↓reduceIte, h5]
    intro P hP hmin
    rw [step5MinRankP_def] at hmin
    have hr_op1 : rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H
        (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) hpos_op1.le)) = 0 := by
      rw [rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K),
        mapQuad_algebraMap_liftIntegralAct]
      exact hpos_op1
    have hle0 := hmin.2 _ hmem_op1 hpos_op1.le
    rw [hr_op1] at hle0
    rw [mainAlgIter_zero]; omega

end Case2

/-! ### 4. Case 3 (`c = 2`, `w = (0, 0, 1, 1)`, `col = 1`) -/

section Case3

/-- Any form satisfying `CaseTableHyp 2` (Case 3) has residue rank at most `2` and factors
as `z 5 * m z`. -/
theorem case3_factor_and_rank_le_two {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 2 H) :
    let k := IsLocalRing.ResidueField 𝒪
    ∃ m : (Fin 6 → k) →ₗ[k] k,
      (∀ z : Fin 6 → k,
        redQuad 𝒪 H z = LinearMap.proj (R := k) (φ := fun _ : Fin 6 ↦ k) 5 z * m z) ∧
      rankQuad (redQuad 𝒪 H) ≤ 2 := by
  let k := IsLocalRing.ResidueField 𝒪
  have hc0 (i j : Fin 6) (hi : i < 5) (hj : j < 5) : coeffUpper (redQuad 𝒪 H) i j = 0 := by
    refine coeffUpper_redQuad_eq_zero_of_caseTableHyp hH ?_
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hi (by decide) | exact absurd hj (by decide) | decide
  have hc05 : coeffUpper (redQuad 𝒪 H) 0 5 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  let ℓ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 5
  let m : (Fin 6 → k) →ₗ[k] k :=
    { toFun := fun z ↦ coeffUpper (redQuad 𝒪 H) 1 5 * z 1 +
        coeffUpper (redQuad 𝒪 H) 2 5 * z 2 + coeffUpper (redQuad 𝒪 H) 3 5 * z 3 +
        coeffUpper (redQuad 𝒪 H) 4 5 * z 4 + coeffUpper (redQuad 𝒪 H) 5 5 * z 5
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hfac (z : Fin 6 → k) : redQuad 𝒪 H z = ℓ z * m z := by
    rw [quad_apply_eq_sum_coeffUpper, Fin.sum_univ_six]
    have h00 := hc0 0 0 (by decide) (by decide)
    have h01 := hc0 0 1 (by decide) (by decide)
    have h02 := hc0 0 2 (by decide) (by decide)
    have h03 := hc0 0 3 (by decide) (by decide)
    have h04 := hc0 0 4 (by decide) (by decide)
    have h11 := hc0 1 1 (by decide) (by decide)
    have h12 := hc0 1 2 (by decide) (by decide)
    have h13 := hc0 1 3 (by decide) (by decide)
    have h14 := hc0 1 4 (by decide) (by decide)
    have h22 := hc0 2 2 (by decide) (by decide)
    have h23 := hc0 2 3 (by decide) (by decide)
    have h24 := hc0 2 4 (by decide) (by decide)
    have h33 := hc0 3 3 (by decide) (by decide)
    have h34 := hc0 3 4 (by decide) (by decide)
    have h44 := hc0 4 4 (by decide) (by decide)
    have s0 : Finset.Ici (0 : Fin 6) = {0, 1, 2, 3, 4, 5} := by decide
    have s1 : Finset.Ici (1 : Fin 6) = {1, 2, 3, 4, 5} := by decide
    have s2 : Finset.Ici (2 : Fin 6) = {2, 3, 4, 5} := by decide
    have s3 : Finset.Ici (3 : Fin 6) = {3, 4, 5} := by decide
    have s4 : Finset.Ici (4 : Fin 6) = {4, 5} := by decide
    have s5 : Finset.Ici (5 : Fin 6) = {5} := by decide
    rw [s0, s1, s2, s3, s4, s5]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, h00, h01, h02, h03, h04, hc05,
      h11, h12, h13, h14, h22, h23, h24, h33, h34, h44, zero_mul, zero_add, add_zero, ℓ, m,
      LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  refine ⟨m, hfac, ?_⟩
  by_cases hm0 : m = 0
  · have hr0 : rankQuad (redQuad 𝒪 H) = 0 :=
      (rankQuad_eq_zero_iff_eq_zero _).mpr (QuadraticMap.ext fun z ↦ by
        rw [hfac z, hm0, LinearMap.zero_apply, mul_zero]; rfl)
    omega
  · have hker_le : LinearMap.ker ℓ ⊓ LinearMap.ker m ≤ kerQuad (redQuad 𝒪 H) := by
      intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hzℓ, hzm⟩
      rw [LinearMap.mem_ker] at hzℓ hzm
      rw [mem_kerQuad_iff]
      refine ⟨by rw [hfac z, hzℓ, zero_mul], LinearMap.ext fun y ↦ ?_⟩
      simp only [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        hfac, map_add, hzℓ, hzm, zero_add, mul_zero, sub_zero]
      ring
    have hinf_dim : 4 ≤ Module.finrank k
        ((LinearMap.ker ℓ ⊓ LinearMap.ker m : Submodule k (Fin 6 → k))) := by
      have hrℓ : LinearMap.range ℓ = ⊤ := eq_top_iff.mpr fun c _ ↦
        ⟨c • (Pi.single 5 (1 : k) : Fin 6 → k), by simp [ℓ]⟩
      have hdimℓ : Module.finrank k (LinearMap.ker ℓ) = 5 := by
        have := LinearMap.finrank_range_add_finrank_ker ℓ
        rw [hrℓ, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this; omega
      obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by by_contra! h; exact hm0 (LinearMap.ext h)
      have hrm : LinearMap.range m = ⊤ := eq_top_iff.mpr fun c _ ↦
        ⟨(c * (m u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
      have hdimm : Module.finrank k (LinearMap.ker m) = 5 := by
        have := LinearMap.finrank_range_add_finrank_ker m
        rw [hrm, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this; omega
      have hsup_le : Module.finrank k
          ((LinearMap.ker ℓ ⊔ LinearMap.ker m : Submodule k (Fin 6 → k))) ≤ 6 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun k)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker ℓ) (LinearMap.ker m)
      omega
    have hker_dim := (Submodule.finrank_mono hker_le).trans' hinf_dim
    have hsum6 := finrank_kerQuad_add_rankQuad_eq_six (redQuad 𝒪 H)
    dsimp only [k] at *
    omega

/-- **Section 5, Case 3**: any minimal Case 3 form (`c = 2`) is accepted in `fuel = 1`
iteration. -/
theorem case3_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 2 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 2 H) :
    MainAlgIter 𝒪 (K := K) π hπ 1 H := by
  let k := IsLocalRing.ResidueField 𝒪
  have hr_ne : rankQuad (redQuad 𝒪 H) ≠ 0 := not_caseTable0_of_notEarlier (by decide) hnot
  let ℓ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 5
  obtain ⟨m, hfac, hr_le⟩ := case3_factor_and_rank_le_two hH
  have hℓ : ℓ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : k) ≠ 0) (by
    simpa [ℓ] using LinearMap.congr_fun h0 (Pi.single 5 (1 : k) : Fin 6 → k))
  rw [mainAlgIter_succ]
  by_cases himm : ImmediateAccepts 𝒪 (K := K) π hπ H
  · exact Or.inl himm
  · refine Or.inr ⟨himm, ?_⟩
    have hkerℓ : LinearMap.ker ℓ = spanFin6 {0, 1, 2, 3, 4} := by
      ext z; simp only [ℓ, LinearMap.mem_ker, LinearMap.proj_apply, mem_spanFin6_iff]
      exact ⟨fun hz i hi ↦ by fin_cases i <;> simp at hi; exact hz, fun hz ↦ hz 5 (by decide)⟩
    have hortho : orthoG (LinearMap.ker ℓ) = Submodule.span k {Pi.single 0 1} := by
      rw [hkerℓ, orthoG_span04]
    have hpos_op2 : 0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
        (Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero))) := by
      rw [caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ] at hH
      have hw : op2Weight = caseWeights8 2 := by
        rw [op2Weight_def, caseWeights8_def]; ext i; fin_cases i <;> decide
      rwa [op2Mat_def, hw]
    have hmem_op2 : Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero) ∈
        step4Candidates 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step4Candidates_def, Set.mem_ofPred_eq]
      refine ⟨by omega, ℓ, m, hℓ, hfac, ?_⟩
      rw [mem_toTrySet_iff, hortho]
      exact ⟨.op2, 1, op2Mat 𝒪 π hπ.ne_zero, rfl, isToTryTrans_one_span_e0 𝒪 π hπ.ne_zero⟩
    have h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step4HasNonneg_def]
      exact ⟨Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero), hmem_op2, hpos_op2.le⟩
    simp only [h4, ↓reduceIte]
    intro P hP hmin
    rw [step4MinRankP_def] at hmin
    have hr_op2 : rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H
        (Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero)) hpos_op2.le)) = 0 := by
      rw [rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K),
        mapQuad_algebraMap_liftIntegralAct]
      exact hpos_op2
    have hle0 := hmin.2 _ hmem_op2 hpos_op2.le
    rw [hr_op2] at hle0
    rw [mainAlgIter_zero]; omega

end Case3

end Papers.arxiv_2309_06220
