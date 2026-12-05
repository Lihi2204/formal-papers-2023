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

public import Papers.arxiv_2306_06287.FEMSpaces
public import Papers.arxiv_2306_06287.NodalBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev and `L²` Embeddings and Step A Bilinear Forms (§3.1)

Constructs the weak Fréchet derivative and injective `W^{1, 2}(Ω_T)` embedding for the conforming
space-time finite element space `V_h^k` (`SpaceTimeFEMFun`), the componentwise `W^{1, 2}(Ω_T)`
embedding for `[V_h^k]_0^d` (`SpaceTimeNormalZeroFEMFun`), the injective `L²` embeddings with
exact Gauss–Legendre inner-product diagonalization for the discontinuous nodal spaces `M_h^{k-1}`
(`SpatialDGFun`) and `W_h^{k-1}` (`SpaceTimeDGFun`), and the Step A1/A2 Gauss–Legendre bilinear
forms (`stepA1Bilin`, `stepA2Bilin`) from `arXiv:2306.06287`, Section 3.1, verified under standard
Lean axioms.

## Main declarations

* **Piecewise weak derivative on uniform boxes**: `hasWeakLineDerivOn_openBox_of_piecewise`.
* **Conforming `W^{1, 2}(Ω_T)` embeddings**: `SpaceTimeFEMFun.memLp_spaceTimeGrad`,
  `SpaceTimeFEMFun.hasWeakFDerivOn`, `SpaceTimeFEMFun.toW1p`, `SpaceTimeFEMFun.value_toW1p_ae`,
  `SpaceTimeFEMFun.gradient_toW1p_ae`, `SpaceTimeFEMFun.injective_toW1p`,
  `SpaceTimeFEMFun.norm_sq_toW1p_eq_integral`, `SpaceTimeNormalZeroFEMFun.toW1pVec`,
  `SpaceTimeNormalZeroFEMFun.toW1pVec_apply`, `SpaceTimeNormalZeroFEMFun.injective_toW1pVec`.
* **Nodal DG `L²` embeddings**: `SpatialDGFun.memLp_spatialDGFun`, `SpatialDGFun.toLp`,
  `SpatialDGFun.toLp_ae`, `SpatialDGFun.inner_toLp_eq_sum`, `SpatialDGFun.injective_toLp`,
  `SpaceTimeDGFun.memLp_spaceTimeDGFun`, `SpaceTimeDGFun.toLp`, `SpaceTimeDGFun.toLp_ae`,
  `SpaceTimeDGFun.inner_toLp_eq_sum`, `SpaceTimeDGFun.injective_toLp`.
* **Step A1 / Step A2 bilinear forms**: `stepA1Bilin`, `stepA1Bilin_def`, `stepA1Bilin_symm`,
  `stepA1Bilin_nonneg`, `stepA1Bilin_add_left`, `stepA1Bilin_smul_left`, `stepA2Bilin`,
  `stepA2Bilin_def`, `stepA2Bilin_symm`, `stepA2Bilin_nonneg`, `stepA2Bilin_add_left`,
  `stepA2Bilin_smul_left`.

## Source correspondence

* `arXiv:2306.06287`, Section 3.1:
  * Conforming embeddings `V_h^k ↪ H¹(Ω_T)` and `[V_h^k]_0^d ↪ [H¹(Ω_T)]^d`:
    `SpaceTimeFEMFun.toW1p`, `SpaceTimeNormalZeroFEMFun.toW1pVec`.
  * Discontinuous nodal embeddings `M_h^{k-1} ↪ L²(Ω)` and `W_h^{k-1} ↪ L²(Ω_T)`:
    `SpatialDGFun.toLp`, `SpaceTimeDGFun.toLp`.
  * Step A1 and Step A2 Gauss–Legendre bilinear forms: `stepA1Bilin`, `stepA2Bilin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature
open scoped Polynomial InnerProductSpace

/-! ### Piecewise weak directional derivatives on uniform box partitions -/

/-- **Fubini + 1D FTC telescoping weak directional derivative** on `openBox a b`: a function `u`
continuous on `closure (openBox a b)` and agreeing on each open cell `boxCellBox a b N α` with a
`C¹` function `p α` has weak directional derivative `G` along `EuclideanSpace.single r 1`
provided `G` is locally integrable on `openBox a b` and matches `fderiv ℝ (p α) · (single r 1)` on
every open cell. -/
theorem hasWeakLineDerivOn_openBox_of_piecewise {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) {N : Fin (n + 1) → ℕ} (hN : ∀ i, 1 ≤ N i)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cont : ContinuousOn u (closure (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (p : (∀ i : Fin (n + 1), Fin (N i)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hp_cd : ∀ α, ContDiff ℝ 1 (p α))
    (hpu : ∀ α, Set.EqOn u (p α)
      (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (r : Fin (n + 1)) {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hG_loc : LocallyIntegrableOn G (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume)
    (hGp : ∀ α, Set.EqOn G (fun x ↦ fderiv ℝ (p α) x (EuclideanSpace.single r 1))
      (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    TauCeti.HasWeakLineDerivOn volume (openBox a b) u G (EuclideanSpace.single r 1) := by
  have hu_loc : LocallyIntegrableOn u (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))
      volume :=
    (hu_cont.mono subset_closure).locallyIntegrableOn (openBox a b).isOpen.measurableSet
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc, hG_loc, ?_⟩
  intro φ
  let e_r : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single r 1
  let Φ (t : ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (r.insertNth t y)
  have hΦ_shift : ∀ t y, Φ t y = Φ 0 y + t • e_r := fun t y ↦ by
    ext i
    induction i using r.succAboveCases <;>
      simp [Φ, e_r, Fin.succAbove_ne]
  have hΦ_deriv : ∀ y t, HasDerivAt (fun s ↦ Φ s y) e_r t := fun y t ↦ by
    simpa [← hΦ_shift] using ((hasDerivAt_id t).smul_const e_r).const_add (Φ 0 y)
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x e_r • u x +
      (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • G x
  have hF_int : Integrable F volume :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ e_r).add
      (φ.integrable_smul hG_loc)
  rw [← add_eq_zero_iff_eq_neg, ← integral_add
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ e_r)
    (φ.integrable_smul hG_loc)]
  change ∫ x, F x = 0
  have hmp_lp := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hemb_lp := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
  have hF_pi_int : Integrable (fun y : Fin (n + 1) → ℝ ↦ F (WithLp.toLp 2 y)) volume :=
    (hmp_lp.integrable_comp_emb hemb_lp).mpr hF_int
  have hmp_ins := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r).symm
  have hF_prod_int : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ F (Φ q.1 q.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_ins.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r).symm.measurableEmbedding).mpr
      hF_pi_int
  rw [← hmp_lp.integral_comp hemb_lp F,
    ← hmp_ins.integral_comp' (fun y : Fin (n + 1) → ℝ ↦ F (WithLp.toLp 2 y))]
  change ∫ q : ℝ × (Fin n → ℝ), F (Φ q.1 q.2) ∂(volume.prod volume) = 0
  rw [integral_prod_symm (fun q : ℝ × (Fin n → ℝ) ↦ F (Φ q.1 q.2)) hF_prod_int]
  let a' : Fin n → ℝ := fun j ↦ a (r.succAbove j)
  let b' : Fin n → ℝ := fun j ↦ b (r.succAbove j)
  let N' : Fin n → ℕ := fun j ↦ N (r.succAbove j)
  have hab' : ∀ j, a' j < b' j := fun j ↦ hab (r.succAbove j)
  have hN' : ∀ j, 1 ≤ N' j := fun j ↦ hN (r.succAbove j)
  let U' : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ β : (∀ j : Fin n, Fin (N' j)), (boxCellBox a' b' N' β : Set (EuclideanSpace ℝ (Fin n)))
  have hbad_null : volume (WithLp.toLp 2 ⁻¹' ((openBox a' b' :
      Set (EuclideanSpace ℝ (Fin n))) \ U')) = 0 := by
    have hpre := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (((openBox a' b').isOpen.measurableSet.diff
        (MeasurableSet.iUnion fun β ↦
          (boxCellBox a' b' N' β).isOpen.measurableSet)).nullMeasurableSet)
    rw [hpre]
    exact volume_openBox_sdiff_iUnion_boxCellBox hab' hN'
  have hae_zero : (fun y : Fin n → ℝ ↦ ∫ t : ℝ, F (Φ t y)) =ᵐ[volume] 0 := by
    have hnot_bad : ∀ᵐ y : Fin n → ℝ ∂volume,
        ¬ (y ∈ WithLp.toLp 2 ⁻¹' ((openBox a' b' : Set (EuclideanSpace ℝ (Fin n))) \ U')) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hbad_null
    refine hnot_bad.mono fun y hy ↦ ?_
    dsimp only [Pi.zero_apply]
    by_cases hyO : WithLp.toLp 2 y ∈ openBox a' b'
    · have hyU : WithLp.toLp 2 y ∈ U' := by
        by_contra hnu; exact hy ⟨hyO, hnu⟩
      rcases Set.mem_iUnion.mp hyU with ⟨β, hyβ⟩
      have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ Φ 0 y + t • e_r) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hφ_cd : ContDiff ℝ 1 (fun t ↦ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Φ t y)) := by
        simpa [← hΦ_shift, Function.comp_def] using (φ.contDiff.of_le (by simp)).comp hlin
      have hφ_not : ∀ t ∉ Set.Ioo (a r) (b r),
          (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Φ t y) = 0 ∧
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Φ t y) e_r = 0 := fun t ht ↦ by
        have hout : Φ t y ∉ (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun hin ↦ by
          rw [SetLike.mem_coe, mem_openBox_iff] at hin
          exact ht (by simpa [Φ] using hin r)
        have hts := fun h ↦ hout (φ.tsupport_subset h)
        exact ⟨image_eq_zero_of_notMem_tsupport hts, TauCeti.lineDeriv_of_notMem_tsupport hts e_r⟩
      have hint_eq : ∫ t : ℝ, F (Φ t y) = ∫ t in a r..b r, F (Φ t y) := by
        rw [intervalIntegral.integral_of_le (hab r).le,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            have hnt := hφ_not t fun h ↦ ht (Set.Ioo_subset_Ioc_self h)
            simp [F, hnt.1, hnt.2]]
      rw [hint_eq]
      let p1d : Fin (N r) → ℝ → ℝ := fun k t ↦
        p (r.insertNth (α := fun i ↦ Fin (N i)) k β) (Φ t y)
      have hp1d_cd : ∀ k : Fin (N r), ContDiff ℝ 1 (p1d k) := fun k ↦ by
        simpa [p1d, ← hΦ_shift, Function.comp_def] using
          (hp_cd (r.insertNth (α := fun i ↦ Fin (N i)) k β)).comp hlin
      have hp1d_u : ∀ k : Fin (N r), Set.EqOn (fun t ↦ u (Φ t y)) (p1d k)
          (Set.Icc (uniformMeshNode (a r) (b r) (N r) k.val)
            (uniformMeshNode (a r) (b r) (N r) (k.val + 1))) := fun k t ht ↦ by
        let α := r.insertNth (α := fun i ↦ Fin (N i)) k β
        have heq_clos := (hpu α).of_subset_closure
          (hu_cont.mono (closure_mono (SetLike.coe_subset_coe.mpr
            (boxCellBox_le_openBox hab hN α))))
          (hp_cd α).continuous.continuousOn subset_closure subset_rfl
        refine heq_clos ?_
        rw [boxCellBox_def, closure_openBox_eq (boxCellLower_lt_boxCellUpper hab hN α),
          Set.mem_ofPred_eq]
        intro i
        induction i using r.succAboveCases with
        | x => simpa [Φ, α, boxCellLower_def, boxCellUpper_def] using ht
        | p j =>
          have hj := (mem_boxCellBox_iff a' b' N' β (WithLp.toLp 2 y)).mp hyβ j
          simpa [Φ, α, a', b', N', boxCellLower_def, boxCellUpper_def] using ⟨hj.1.le, hj.2.le⟩
      have hp1d_G : ∀ k : Fin (N r), Set.EqOn (fun t ↦ G (Φ t y)) (deriv (p1d k))
          (Set.Ioo (uniformMeshNode (a r) (b r) (N r) k.val)
            (uniformMeshNode (a r) (b r) (N r) (k.val + 1))) := fun k t ht ↦ by
        let α := r.insertNth (α := fun i ↦ Fin (N i)) k β
        have hmem_cell : Φ t y ∈ (boxCellBox a b N α : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [SetLike.mem_coe, mem_boxCellBox_iff]
          intro i
          induction i using r.succAboveCases with
          | x => simpa [Φ, α, boxCellLower_def, boxCellUpper_def] using ht
          | p j =>
            have hj := (mem_boxCellBox_iff a' b' N' β (WithLp.toLp 2 y)).mp hyβ j
            simpa [Φ, α, a', b', N', boxCellLower_def, boxCellUpper_def] using hj
        have hd_p : HasDerivAt (p1d k) (fderiv ℝ (p α) (Φ t y) e_r) t :=
          (((hp_cd α).differentiable one_ne_zero (Φ t y)).hasFDerivAt).comp_hasDerivAt t
            (hΦ_deriv y t)
        dsimp only
        rw [hGp α hmem_cell, hd_p.deriv]
      have hderiv_φ : ∀ t, deriv (fun s ↦ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Φ s y)) t =
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Φ t y) e_r := fun t ↦ by
        have hdiff := φ.contDiff.differentiable (by simp) (Φ t y)
        rw [hdiff.lineDeriv_eq_fderiv]
        exact (hdiff.hasFDerivAt.comp_hasDerivAt t (hΦ_deriv y t)).deriv
      have htele := integral_deriv_mul_add_mul_deriv_eq_zero_of_uniformPartition (hab r) (hN r)
        hφ_cd (hφ_not (a r) (by simp)).1 (hφ_not (b r) (by simp)).1
        p1d hp1d_cd hp1d_u hp1d_G
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans htele
      simp [F, hderiv_φ t, smul_eq_mul]
    · have hzero : ∀ t, F (Φ t y) = 0 := fun t ↦ by
        have hout : Φ t y ∉ (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun hin ↦ by
          apply hyO
          rw [SetLike.mem_coe, mem_openBox_iff] at hin
          rw [mem_openBox_iff]
          intro j
          simpa [a', b', Φ] using hin (r.succAbove j)
        have hts := fun h ↦ hout (φ.tsupport_subset h)
        simp [F, image_eq_zero_of_notMem_tsupport hts, TauCeti.lineDeriv_of_notMem_tsupport hts e_r]
      simp [hzero]
  rw [integral_congr_ae hae_zero]
  simp

/-! ### Conforming `W^{1, 2}(Ω_T)` embeddings for `V_h^k` and `[V_h^k]_0^d` -/

namespace SpaceTimeFEMFun

variable {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}

/-- The space-time gradient `u.spaceTimeGrad` of any `u ∈ V_h^k` belongs to `L²(Ω_T)`. -/
theorem memLp_spaceTimeGrad {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (u : SpaceTimeFEMFun d T N_T N_s k) :
    MemLp u.spaceTimeGrad 2
      (volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  choose p_cell hp_mem hp_eq using u.cell_mem_coordPoly
  let g_cell : (Fin N_T × (Fin d → Fin N_s)) →
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) := fun c p ↦
    WithLp.toLp 2 (Fin.cons (fderiv ℝ (p_cell c.1 c.2) p (EuclideanSpace.single 0 1))
      (fun r : Fin d ↦ fderiv ℝ (p_cell c.1 c.2) p (EuclideanSpace.single r.succ 1)))
  have hg_cont : ∀ c, Continuous (g_cell c) := fun c ↦ by
    have hcd := (contDiff_of_mem_coordPolySubmodule (hp_mem c.1 c.2)).continuous_fderiv (by simp)
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi_iff.mpr fun i ↦ ?_)
    induction i using Fin.cases with
    | zero => exact hcd.clm_apply continuous_const
    | succ r => exact hcd.clm_apply continuous_const
  rw [spaceTimeBox_def]
  refine memLp_two_of_boxCellBox (spaceTimeUpper_pos hT d) (spaceTimeCounts_pos hNT hNs d)
    (fun γ ↦ g_cell ((spaceTimeCellEquiv d N_T N_s).symm γ))
    (fun γ ↦ hg_cont _) fun γ p hp ↦ ?_
  let c := (spaceTimeCellEquiv d N_T N_s).symm γ
  have hγ : spaceTimeCellIdx c.1 c.2 = γ := (spaceTimeCellEquiv d N_T N_s).apply_symm_apply γ
  have hp' : p ∈ spaceTimeCellBox T N_T N_s c.1 c.2 := by
    rwa [spaceTimeCellBox_eq_boxCellBox, hγ]
  simp [spaceTimeGrad_def, spaceTimePair_def, dt_def, gradX_def, g_cell, c,
    u.fderiv_eq_poly_on_cell c.1 c.2 (hp_eq _ _) hp']

/-- Every `u ∈ V_h^k` admits `innerSL ℝ (u.spaceTimeGrad ·)` as its weak Fréchet derivative on
`spaceTimeBox T d`. -/
theorem hasWeakFDerivOn {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (u : SpaceTimeFEMFun d T N_T N_s k) :
    TauCeti.HasWeakFDerivOn volume (spaceTimeBox T d) u
      (fun p ↦ innerSL ℝ (u.spaceTimeGrad p)) := by
  have hu_loc := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((memLp_spaceTimeFEMFun u).locallyIntegrable one_le_two)
  have hG_loc := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((memLp_spaceTimeGrad hT hNT hNs u).locallyIntegrable one_le_two)
  refine (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.hasWeakFDerivOn_of_forall hu_loc
    fun r ↦ ?_
  have hcomp_loc : LocallyIntegrableOn (fun p ↦ (u.spaceTimeGrad p) r)
      (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d + 1)) r).locallyIntegrableOn_comp hG_loc
  have hval_eq : (fun p ↦ innerSL ℝ (u.spaceTimeGrad p)
      ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis r)) =
      fun p ↦ (u.spaceTimeGrad p) r := by
    ext p; simp [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right]
  have hval_eq2 : (fun p ↦ (u.spaceTimeGrad p) r) =
      fun p ↦ fderiv ℝ u p (EuclideanSpace.single r 1) := by
    ext p; induction r using Fin.cases <;> rfl
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hline : TauCeti.HasWeakLineDerivOn volume (spaceTimeBox T d) u
      (fun p ↦ (u.spaceTimeGrad p) r) (EuclideanSpace.single r 1) := by
    choose p_cell hp_mem hp_eq using u.cell_mem_coordPoly
    have hmem_cell : ∀ {γ x}, x ∈ (boxCellBox 0 (Fin.cons (α := fun _ ↦ ℝ) T
        (fun _ : Fin d ↦ (1 : ℝ))) (spaceTimeCounts N_T N_s d) γ :
        Set (EuclideanSpace ℝ (Fin (d + 1)))) →
        x ∈ spaceTimeCellBox T N_T N_s ((spaceTimeCellEquiv d N_T N_s).symm γ).1
          ((spaceTimeCellEquiv d N_T N_s).symm γ).2 := fun {γ x} hx ↦ by
      have hγ := (spaceTimeCellEquiv d N_T N_s).apply_symm_apply γ
      rwa [spaceTimeCellBox_eq_boxCellBox, show spaceTimeCellIdx _ _ = γ from hγ]
    rw [spaceTimeBox_def]
    exact hasWeakLineDerivOn_openBox_of_piecewise (spaceTimeUpper_pos hT d)
      (spaceTimeCounts_pos hNT hNs d) u.continuousOn_closure
      (fun γ ↦ p_cell ((spaceTimeCellEquiv d N_T N_s).symm γ).1
        ((spaceTimeCellEquiv d N_T N_s).symm γ).2)
      (fun γ ↦ (contDiff_of_mem_coordPolySubmodule (hp_mem _ _)).of_le (by simp))
      (fun γ _ hx ↦ hp_eq _ _ (hmem_cell hx)) r hcomp_loc
      (fun γ x hx ↦ by
        dsimp only; rw [congrFun hval_eq2 x, u.fderiv_eq_poly_on_cell _ _ (hp_eq _ _)
          (hmem_cell hx)])
  exact hline.congr_ae_deriv (Filter.Eventually.of_forall fun p ↦ by
    have hp := congrFun hval_eq p
    simpa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hp.symm)

private noncomputable def toW1pFun {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (u : SpaceTimeFEMFun d T N_T N_s k) :
    TauCeti.W1p volume (spaceTimeBox T d) 2 :=
  let hu := memLp_spaceTimeFEMFun u
  let hg := memLp_spaceTimeGrad hT hNT hNs u
  TauCeti.W1p.mk (hu.toLp _) (hg.toLp _)
    (((hasWeakFDerivOn hT hNT hNs u).congr_ae hu.coeFn_toLp.symm
      ).congr_ae_deriv (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))

private lemma value_toW1pFun {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (u : SpaceTimeFEMFun d T N_T N_s k) :
    TauCeti.W1p.value (toW1pFun hT hNT hNs u) = (memLp_spaceTimeFEMFun u).toLp u :=
  TauCeti.W1p.value_mk _ _ _

/-- Canonical linear embedding `V_h^k →ₗ[ℝ] TauCeti.W1p volume (spaceTimeBox T d) 2`. -/
@[no_expose] noncomputable def toW1p {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) :
    SpaceTimeFEMFun d T N_T N_s k →ₗ[ℝ] TauCeti.W1p volume (spaceTimeBox T d) 2 where
  toFun := toW1pFun hT hNT hNs
  map_add' u v := by
    apply TauCeti.W1p.ext_value
    rw [← TauCeti.W1p.valueL_apply (toW1pFun hT hNT hNs u + toW1pFun hT hNT hNs v),
      map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      value_toW1pFun, value_toW1pFun, value_toW1pFun]
    exact memLp_toLp_add (memLp_spaceTimeFEMFun u) (memLp_spaceTimeFEMFun v)
      (memLp_spaceTimeFEMFun (u + v)) (fun _ ↦ rfl)
  map_smul' c u := by
    apply TauCeti.W1p.ext_value
    rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply (c • toW1pFun hT hNT hNs u),
      map_smul, TauCeti.W1p.valueL_apply, value_toW1pFun, value_toW1pFun]
    exact memLp_toLp_smul c (memLp_spaceTimeFEMFun u) (memLp_spaceTimeFEMFun (c • u)) (fun _ ↦ rfl)

/-- Almost-everywhere identification of the `W^{1, 2}(Ω_T)` value component of `toW1p u`. -/
theorem value_toW1p_ae {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (u : SpaceTimeFEMFun d T N_T N_s k) :
    (TauCeti.W1p.value (toW1p hT hNT hNs u) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))] u := by
  change (TauCeti.W1p.value (toW1pFun hT hNT hNs u) : _) =ᵐ[ _ ] u
  rw [value_toW1pFun]; exact (memLp_spaceTimeFEMFun u).coeFn_toLp

/-- Almost-everywhere identification of the `W^{1, 2}(Ω_T)` weak gradient of `toW1p u`. -/
theorem gradient_toW1p_ae {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (u : SpaceTimeFEMFun d T N_T N_s k) :
    (TauCeti.W1p.gradient (toW1p hT hNT hNs u) : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1))) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      u.spaceTimeGrad := by
  change (TauCeti.W1p.gradient (toW1pFun hT hNT hNs u) : _) =ᵐ[ _ ] _
  simpa only [toW1pFun, TauCeti.W1p.gradient_mk] using (memLp_spaceTimeGrad hT hNT hNs u).coeFn_toLp

/-- Injectivity of `toW1p : SpaceTimeFEMFun d T N_T N_s k →ₗ[ℝ] W^{1, 2}(Ω_T)`. -/
theorem injective_toW1p {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    Function.Injective (toW1p (d := d) (k := k) hT hNT hNs) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hval0 : TauCeti.W1p.value (toW1p hT hNT hNs u) = 0 := by
    rw [hu, ← TauCeti.W1p.valueL_apply, map_zero]
  have hae : (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 :=
    (value_toW1p_ae hT hNT hNs u).symm.trans (hval0 ▸ Lp.coeFn_zero _ 2 _)
  exact u.eq_zero_of_integral_sq_eq_zero (by
    rw [integral_congr_ae (hae.mono fun p hp ↦ show u p ^ 2 = 0 by simp [hp])]
    exact integral_zero _ _)

/-- Exact identity equating `‖toW1p u‖²` with `∫_{Ω_T} (|∂_t u|² + |∇_x u|² + u²)`. -/
theorem norm_sq_toW1p_eq_integral {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (u : SpaceTimeFEMFun d T N_T N_s k) :
    ‖toW1p hT hNT hNs u‖ ^ 2 =
      ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ((u.dt p) ^ 2 + ‖u.gradX p‖ ^ 2 + (u p) ^ 2) := by
  have heq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (toW1p hT hNT hNs u)
  have hval_sq : ‖TauCeti.W1p.value (toW1p hT hNT hNs u)‖ ^ 2 =
      ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))), (u p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((value_toW1p_ae hT hNT hNs u).mono fun p hp ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hp, sq])
  have hgrad_sq : ‖TauCeti.W1p.gradient (toW1p hT hNT hNs u)‖ ^ 2 =
      ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ((u.dt p) ^ 2 + ‖u.gradX p‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((gradient_toW1p_ae hT hNT hNs u).mono fun p hp ↦ by
      dsimp only; rw [hp, real_inner_self_eq_norm_sq, norm_sq_spaceTimeGrad])
  rw [heq, hval_sq, hgrad_sq, add_comm, ← integral_add
    (IntegrableOn.congr_fun ((memLp_spaceTimeGrad hT hNT hNs u).norm.integrable_sq)
      (fun p _ ↦ by simp [← norm_sq_spaceTimeGrad]) (spaceTimeBox T d).isOpen.measurableSet)
    (IntegrableOn.congr_fun ((memLp_spaceTimeFEMFun u).norm.integrable_sq)
      (fun _ _ ↦ by simp) (spaceTimeBox T d).isOpen.measurableSet)]

end SpaceTimeFEMFun

namespace SpaceTimeNormalZeroFEMFun

variable {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}

/-- Componentwise injective linear embedding of `[V_h^k]_0^d` into
`Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2`. -/
noncomputable def toW1pVec {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    SpaceTimeNormalZeroFEMFun d T N_T N_s k →ₗ[ℝ]
      (Fin d → TauCeti.W1p volume (spaceTimeBox T d) 2) where
  toFun σ r := SpaceTimeFEMFun.toW1p hT hNT hNs (σ.comp r)
  map_add' _ _ := by ext1 r; exact (SpaceTimeFEMFun.toW1p hT hNT hNs).map_add _ _
  map_smul' _ _ := by ext1 r; exact (SpaceTimeFEMFun.toW1p hT hNT hNs).map_smul _ _

/-- Componentwise evaluation formula for `toW1pVec`. -/
@[simp, grind =] theorem toW1pVec_apply {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) (r : Fin d) :
    toW1pVec hT hNT hNs σ r = SpaceTimeFEMFun.toW1p hT hNT hNs (σ.comp r) := rfl

/-- Injectivity of `toW1pVec : [V_h^k]_0^d →ₗ[ℝ] (Fin d → W^{1, 2}(Ω_T))`. -/
theorem injective_toW1pVec {T : ℝ} (hT : 0 < T) {N_T N_s k : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) : Function.Injective (toW1pVec (d := d) (k := k) hT hNT hNs) := by
  intro σ τ h; ext r p; rw [SpaceTimeFEMFun.injective_toW1p hT hNT hNs (congrFun h r)]

end SpaceTimeNormalZeroFEMFun

/-! ### `L²` embeddings and nodal diagonalization for `M_h^{k-1}` and `W_h^{k-1}` -/

namespace SpatialDGFun

variable {d N_s k : ℕ}

/-- Every `w ∈ M_h^{k-1}` belongs to `L²((0, 1)^d)`. -/
theorem memLp_spatialDGFun (hN : 1 ≤ N_s) (hk : 1 ≤ k) (w : SpatialDGFun d N_s k) :
    MemLp w 2 (volume.restrict (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d)))) := by
  choose p hp_mem hp_eq using fun α ↦ w.cell_eqOn_coordPoly hk α
  exact memLp_two_of_boxCellBox (fun _ ↦ zero_lt_one) (fun _ ↦ hN) p
    (fun α ↦ (contDiff_of_mem_coordPolySubmodule (hp_mem α)).continuous) hp_eq

/-- Injective linear embedding `M_h^{k-1} →ₗ[ℝ] Lp ℝ 2 (volume.restrict (openBox 0 1))`. -/
@[no_expose] noncomputable def toLp (hN : 1 ≤ N_s) (hk : 1 ≤ k) :
    SpatialDGFun d N_s k →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
        Set (EuclideanSpace ℝ (Fin d)))) where
  toFun w := (memLp_spatialDGFun hN hk w).toLp w
  map_add' u v := memLp_toLp_add (memLp_spatialDGFun hN hk u) (memLp_spatialDGFun hN hk v)
    (memLp_spatialDGFun hN hk (u + v)) (fun x ↦ add_apply u v x)
  map_smul' c u := memLp_toLp_smul c (memLp_spatialDGFun hN hk u)
    (memLp_spatialDGFun hN hk (c • u)) (fun x ↦ smul_apply c u x)

/-- Almost-everywhere identification of `SpatialDGFun.toLp w` with `w` on `(0, 1)^d`. -/
theorem toLp_ae (hN : 1 ≤ N_s) (hk : 1 ≤ k) (w : SpatialDGFun d N_s k) :
    (toLp hN hk w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
        Set (EuclideanSpace ℝ (Fin d)))] w := by
  simpa only [toLp, LinearMap.coe_mk, AddHom.coe_mk] using (memLp_spatialDGFun hN hk w).coeFn_toLp

/-- Diagonalization of the `L²((0, 1)^d)` inner product on `M_h^{k-1}` in the nodal basis. -/
theorem inner_toLp_eq_sum (hN : 1 ≤ N_s) (hk : 1 ≤ k) (u v : SpatialDGFun d N_s k) :
    ⟪toLp hN hk u, toLp hN hk v⟫_ℝ =
      ∑ idx, spatialGLWeight N_s k idx * u.coeffs idx * v.coeffs idx := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(toLp hN hk u) x, (toLp hN hk v) x⟫_ℝ) =ᵐ[
      volume.restrict (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
        Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ u x * v x := by
    filter_upwards [toLp_ae hN hk u, toLp_ae hN hk v] with x hu hv
    rw [RCLike.inner_apply, conj_trivial, hu, hv, mul_comm]
  rw [integral_congr_ae hae]
  choose pu hpu_mem hpu_eq using fun α ↦ u.cell_eqOn_coordPoly hk α
  choose pv hpv_mem hpv_eq using fun α ↦ v.cell_eqOn_coordPoly hk α
  have hp_eq' : ∀ α, Set.EqOn (fun x ↦ u x * v x) (fun x ↦ pu α x * pv α x)
      (cartesianCellBox N_s α : Set (EuclideanSpace ℝ (Fin d))) := fun α x hx ↦ by
    dsimp only; rw [hpu_eq α hx, hpv_eq α hx]
  have hquad := (spatialGLQuad_eq_integral_of_piecewise_coordPoly hN hk
    (fun α x ↦ pu α x * pv α x)
    (fun α ↦ coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
      (mul_mem_coordPolySubmodule (hpu_mem α) (hpv_mem α))) hp_eq').2
  rw [← hquad, spatialGLQuad_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [eval_node hN u idx, eval_node hN v idx]; ring

/-- Injectivity of `SpatialDGFun.toLp : M_h^{k-1} →ₗ[ℝ] L²((0, 1)^d)`. -/
theorem injective_toLp (hN : 1 ≤ N_s) (hk : 1 ≤ k) :
    Function.Injective (toLp (d := d) hN hk) := by
  rw [injective_iff_map_eq_zero]; intro w hw
  have h0 : ⟪toLp hN hk w, toLp hN hk w⟫_ℝ = 0 := by rw [hw, inner_zero_left]
  rw [inner_toLp_eq_sum hN hk] at h0
  exact ext (congrFun (eq_zero_of_sum_mul_self_eq_zero (spatialGLWeight_pos hN k) h0))

end SpatialDGFun

namespace SpaceTimeDGFun

variable {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}

/-- Every `w ∈ W_h^{k-1}` belongs to `L²(Ω_T)`. -/
theorem memLp_spaceTimeDGFun (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k)
    (w : SpaceTimeDGFun d T N_T N_s k) :
    MemLp w 2 (volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  choose q hq_mem hq_eq using fun j α ↦ w.cell_eqOn_coordPoly hT hk j α
  rw [spaceTimeBox_def]
  refine memLp_two_of_boxCellBox (spaceTimeUpper_pos hT d) (spaceTimeCounts_pos hNT hNs d)
    (fun γ ↦ q ((spaceTimeCellEquiv d N_T N_s).symm γ).1
      ((spaceTimeCellEquiv d N_T N_s).symm γ).2)
    (fun γ ↦ (contDiff_of_mem_coordPolySubmodule (hq_mem _ _)).continuous) fun γ p hp ↦ ?_
  let c := (spaceTimeCellEquiv d N_T N_s).symm γ
  have hp' : p ∈ spaceTimeCellBox T N_T N_s c.1 c.2 := by
    rw [spaceTimeCellBox_eq_boxCellBox,
      show spaceTimeCellIdx c.1 c.2 = γ from (spaceTimeCellEquiv d N_T N_s).apply_symm_apply γ]
    exact hp
  exact hq_eq _ _ hp'

/-- Injective linear embedding `W_h^{k-1} →ₗ[ℝ] Lp ℝ 2 (volume.restrict (spaceTimeBox T d))`. -/
@[no_expose] noncomputable def toLp (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k) :
    SpaceTimeDGFun d T N_T N_s k →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))) where
  toFun w := (memLp_spaceTimeDGFun hT hNT hNs hk w).toLp w
  map_add' u v := memLp_toLp_add (memLp_spaceTimeDGFun hT hNT hNs hk u)
    (memLp_spaceTimeDGFun hT hNT hNs hk v) (memLp_spaceTimeDGFun hT hNT hNs hk (u + v))
    (fun p ↦ add_apply u v p)
  map_smul' c u := memLp_toLp_smul c (memLp_spaceTimeDGFun hT hNT hNs hk u)
    (memLp_spaceTimeDGFun hT hNT hNs hk (c • u)) (fun p ↦ smul_apply c u p)

/-- Almost-everywhere identification of `SpaceTimeDGFun.toLp w` with `w` on `Ω_T`. -/
theorem toLp_ae (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k)
    (w : SpaceTimeDGFun d T N_T N_s k) :
    (toLp hT hNT hNs hk w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))] w := by
  simpa only [toLp, LinearMap.coe_mk, AddHom.coe_mk] using
    (memLp_spaceTimeDGFun hT hNT hNs hk w).coeFn_toLp

/-- Diagonalization of the `L²(Ω_T)` inner product on `W_h^{k-1}` in the nodal basis. -/
theorem inner_toLp_eq_sum (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k)
    (u v : SpaceTimeDGFun d T N_T N_s k) :
    ⟪toLp hT hNT hNs hk u, toLp hT hNT hNs hk v⟫_ℝ =
      ∑ idx, spaceTimeGLWeight T N_T N_s k idx * u.coeffs idx * v.coeffs idx := by
  rw [L2.inner_def]
  have hae : (fun p ↦ ⟪(toLp hT hNT hNs hk u) p, (toLp hT hNT hNs hk v) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ u p * v p := by
    filter_upwards [toLp_ae hT hNT hNs hk u, toLp_ae hT hNT hNs hk v] with p hu hv
    rw [RCLike.inner_apply, conj_trivial, hu, hv, mul_comm]
  rw [integral_congr_ae hae]
  choose pu hpu_mem hpu_eq using fun j α ↦ u.cell_eqOn_coordPoly hT hk j α
  choose pv hpv_mem hpv_eq using fun j α ↦ v.cell_eqOn_coordPoly hT hk j α
  have hp_eq' : ∀ j α, Set.EqOn (fun p ↦ u p * v p) (fun p ↦ pu j α p * pv j α p)
      (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun j α p hp ↦ by dsimp only; rw [hpu_eq j α hp, hpv_eq j α hp]
  have hquad := (spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly hT hNT hNs hk
    (fun j α p ↦ pu j α p * pv j α p)
    (fun j α ↦ coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
      (mul_mem_coordPolySubmodule (hpu_mem j α) (hpv_mem j α))) hp_eq').2
  rw [← hquad, spaceTimeGLQuad_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [eval_node hT hNT hNs u idx, eval_node hT hNT hNs v idx]; ring

/-- Injectivity of `SpaceTimeDGFun.toLp : W_h^{k-1} →ₗ[ℝ] L²(Ω_T)`. -/
theorem injective_toLp (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hk : 1 ≤ k) :
    Function.Injective (toLp (d := d) hT hNT hNs hk) := by
  rw [injective_iff_map_eq_zero]; intro w hw
  have h0 : ⟪toLp hT hNT hNs hk w, toLp hT hNT hNs hk w⟫_ℝ = 0 := by rw [hw, inner_zero_left]
  rw [inner_toLp_eq_sum hT hNT hNs hk] at h0
  have hae0 : (w.coeffs : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k)) → ℝ) = 0 :=
    eq_zero_of_sum_mul_self_eq_zero (spaceTimeGLWeight_pos hT hNT hNs k) h0
  exact ext (congrFun hae0)

end SpaceTimeDGFun

/-! ### Step A1 and Step A2 Gauss–Legendre bilinear forms (§3.1) -/

/-- Step A1 discrete `q`-point Gauss–Legendre `H¹(Ω_T) + L²(Ω)` bilinear form on `V_h^k`. -/
noncomputable def stepA1Bilin (T : ℝ) {d : ℕ} (N_T N_s q k : ℕ)
    (u v : SpaceTimeFEMFun d T N_T N_s k) : ℝ :=
  spaceTimeGLQuad T N_T N_s q
    (fun p ↦ u.dt p * v.dt p + ⟪u.gradX p, v.gradX p⟫_ℝ + u p * v p) +
  spatialGLQuad N_s q (fun x ↦ u (spaceTimePair T x) * v (spaceTimePair T x))

/-- Definitional expansion of `stepA1Bilin`. -/
theorem stepA1Bilin_def (T : ℝ) {d : ℕ} (N_T N_s q k : ℕ) (u v : SpaceTimeFEMFun d T N_T N_s k) :
    stepA1Bilin T N_T N_s q k u v = spaceTimeGLQuad T N_T N_s q
      (fun p ↦ u.dt p * v.dt p + ⟪u.gradX p, v.gradX p⟫_ℝ + u p * v p) +
      spatialGLQuad N_s q (fun x ↦ u (spaceTimePair T x) * v (spaceTimePair T x)) := rfl

/-- Symmetry of `stepA1Bilin`. -/
theorem stepA1Bilin_symm (T : ℝ) {d : ℕ} (N_T N_s q k : ℕ) (u v : SpaceTimeFEMFun d T N_T N_s k) :
    stepA1Bilin T N_T N_s q k u v = stepA1Bilin T N_T N_s q k v u := by
  simp only [stepA1Bilin_def, real_inner_comm, mul_comm]

/-- Nonnegativity of the quadratic form `v ↦ stepA1Bilin T N_T N_s q k v v`. -/
theorem stepA1Bilin_nonneg {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (q k : ℕ) (v : SpaceTimeFEMFun d T N_T N_s k) : 0 ≤ stepA1Bilin T N_T N_s q k v v := by
  rw [stepA1Bilin_def]
  exact add_nonneg (spaceTimeGLQuad_nonneg hT hNT hNs q fun _ ↦
    add_nonneg (add_nonneg (mul_self_nonneg _) real_inner_self_nonneg) (mul_self_nonneg _))
    (spatialGLQuad_nonneg hNs q fun _ ↦ mul_self_nonneg _)

/-- Left additivity of `stepA1Bilin` on `V_h^k`. -/
theorem stepA1Bilin_add_left {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (q k : ℕ) (u w v : SpaceTimeFEMFun d T N_T N_s k) :
    stepA1Bilin T N_T N_s q k (u + w) v =
      stepA1Bilin T N_T N_s q k u v + stepA1Bilin T N_T N_s q k w v := by
  rw [stepA1Bilin_def, stepA1Bilin_def, stepA1Bilin_def]
  have hst : spaceTimeGLQuad T N_T N_s q (fun p ↦
      (u + w).dt p * v.dt p + ⟪(u + w).gradX p, v.gradX p⟫_ℝ + (u + w) p * v p) =
      spaceTimeGLQuad T N_T N_s q
        (fun p ↦ u.dt p * v.dt p + ⟪u.gradX p, v.gradX p⟫_ℝ + u p * v p) +
      spaceTimeGLQuad T N_T N_s q
        (fun p ↦ w.dt p * v.dt p + ⟪w.gradX p, v.gradX p⟫_ℝ + w p * v p) := by
    rw [← spaceTimeGLQuad_add]
    refine spaceTimeGLQuad_congr T N_T N_s q fun idx ↦ ?_
    have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
    rw [SpaceTimeFEMFun.dt_add_of_mem_cell u w idx.1.1 idx.2.1 hp,
      SpaceTimeFEMFun.gradX_add_of_mem_cell u w idx.1.1 idx.2.1 hp,
      SpaceTimeFEMFun.add_apply, inner_add_left]
    ring
  have hsp : spatialGLQuad N_s q (fun x ↦ (u + w) (spaceTimePair T x) * v (spaceTimePair T x)) =
      spatialGLQuad N_s q (fun x ↦ u (spaceTimePair T x) * v (spaceTimePair T x)) +
      spatialGLQuad N_s q (fun x ↦ w (spaceTimePair T x) * v (spaceTimePair T x)) := by
    rw [← spatialGLQuad_add]
    refine spatialGLQuad_congr N_s q fun idx ↦ ?_
    simp only [SpaceTimeFEMFun.add_apply, add_mul]
  rw [hst, hsp]; ring

/-- Left scalar homogeneity of `stepA1Bilin` on `V_h^k`. -/
theorem stepA1Bilin_smul_left {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (q k : ℕ) (c : ℝ) (u v : SpaceTimeFEMFun d T N_T N_s k) :
    stepA1Bilin T N_T N_s q k (c • u) v = c * stepA1Bilin T N_T N_s q k u v := by
  rw [stepA1Bilin_def, stepA1Bilin_def]
  have hst : spaceTimeGLQuad T N_T N_s q (fun p ↦
      (c • u).dt p * v.dt p + ⟪(c • u).gradX p, v.gradX p⟫_ℝ + (c • u) p * v p) =
      c * spaceTimeGLQuad T N_T N_s q
        (fun p ↦ u.dt p * v.dt p + ⟪u.gradX p, v.gradX p⟫_ℝ + u p * v p) := by
    rw [← spaceTimeGLQuad_smul]
    refine spaceTimeGLQuad_congr T N_T N_s q fun idx ↦ ?_
    have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
    rw [SpaceTimeFEMFun.dt_smul_of_mem_cell c u idx.1.1 idx.2.1 hp,
      SpaceTimeFEMFun.gradX_smul_of_mem_cell c u idx.1.1 idx.2.1 hp,
      SpaceTimeFEMFun.smul_apply, real_inner_smul_left]
    ring
  have hsp : spatialGLQuad N_s q (fun x ↦ (c • u) (spaceTimePair T x) * v (spaceTimePair T x)) =
      c * spatialGLQuad N_s q (fun x ↦ u (spaceTimePair T x) * v (spaceTimePair T x)) := by
    rw [← spatialGLQuad_smul]
    refine spatialGLQuad_congr N_s q fun idx ↦ ?_
    simp only [SpaceTimeFEMFun.smul_apply, mul_assoc]
  rw [hst, hsp, mul_add]

/-- Step A2 discrete `q`-point Gauss–Legendre `H(div)` bilinear form on `[V_h^k]_0^d`. -/
noncomputable def stepA2Bilin (β T : ℝ) {d : ℕ} (N_T N_s q k : ℕ)
    (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) : ℝ :=
  spaceTimeGLQuad T N_T N_s q (fun p ↦ β ^ 2 * σ.divX p * τ.divX p + ⟪σ p, τ p⟫_ℝ)

/-- Definitional expansion of `stepA2Bilin`. -/
theorem stepA2Bilin_def (β T : ℝ) {d : ℕ} (N_T N_s q k : ℕ)
    (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    stepA2Bilin β T N_T N_s q k σ τ = spaceTimeGLQuad T N_T N_s q
      (fun p ↦ β ^ 2 * σ.divX p * τ.divX p + ⟪σ p, τ p⟫_ℝ) := rfl

/-- Symmetry of `stepA2Bilin`. -/
theorem stepA2Bilin_symm (β T : ℝ) {d : ℕ} (N_T N_s q k : ℕ)
    (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    stepA2Bilin β T N_T N_s q k σ τ = stepA2Bilin β T N_T N_s q k τ σ := by
  simp only [stepA2Bilin_def, real_inner_comm]; congr 1; ext p; ring

/-- Nonnegativity of the quadratic form `σ ↦ stepA2Bilin β T N_T N_s q k σ σ`. -/
theorem stepA2Bilin_nonneg (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q k : ℕ) (σ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    0 ≤ stepA2Bilin β T N_T N_s q k σ σ := by
  rw [stepA2Bilin_def]
  exact spaceTimeGLQuad_nonneg hT hNT hNs q fun _ ↦
    add_nonneg (by rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
      real_inner_self_nonneg

/-- Left additivity of `stepA2Bilin` on `[V_h^k]_0^d`. -/
theorem stepA2Bilin_add_left (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q k : ℕ) (σ₁ σ₂ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    stepA2Bilin β T N_T N_s q k (σ₁ + σ₂) τ =
      stepA2Bilin β T N_T N_s q k σ₁ τ + stepA2Bilin β T N_T N_s q k σ₂ τ := by
  rw [stepA2Bilin_def, stepA2Bilin_def, stepA2Bilin_def, ← spaceTimeGLQuad_add]
  refine spaceTimeGLQuad_congr T N_T N_s q fun idx ↦ ?_
  have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
  rw [SpaceTimeNormalZeroFEMFun.divX_add_of_mem_cell σ₁ σ₂ idx.1.1 idx.2.1 hp,
    SpaceTimeNormalZeroFEMFun.add_apply, inner_add_left]
  ring

/-- Left scalar homogeneity of `stepA2Bilin` on `[V_h^k]_0^d`. -/
theorem stepA2Bilin_smul_left (β : ℝ) {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q k : ℕ) (c : ℝ) (σ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k) :
    stepA2Bilin β T N_T N_s q k (c • σ) τ = c * stepA2Bilin β T N_T N_s q k σ τ := by
  rw [stepA2Bilin_def, stepA2Bilin_def, ← spaceTimeGLQuad_smul]
  refine spaceTimeGLQuad_congr T N_T N_s q fun idx ↦ ?_
  have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
  rw [SpaceTimeNormalZeroFEMFun.divX_smul_of_mem_cell c σ idx.1.1 idx.2.1 hp,
    SpaceTimeNormalZeroFEMFun.smul_apply, real_inner_smul_left]
  ring

end Papers.arxiv_2306_06287
