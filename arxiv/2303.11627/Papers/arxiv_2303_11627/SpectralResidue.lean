module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.SpectralResolvent
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle

import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Root-Subspace Residue Identities for the Hankel Pullback Contour

Exact root-subspace residue evaluations `(3h)`--`(4h)` for `eigenvalueResidueTerm` via
logarithmic pullback cycles for `arXiv:2303.11627v1`, proved under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `continuousOn_exp_smul_resolventKernel`, `eigenvalueResidueTerm_eq_circleIntegral`,
  `sum_eigenvalueResidueTerm_eq_cycleIntegral`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 2 (lines 167--181): root-subspace residue blocks.
- Section 3.5 (lines 1036--1040): `sum_eigenvalueResidueTerm_eq_cycleIntegral`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators
open Bornology Complex Filter MeasureTheory Set Topology
open TauCeti.Contour (Cycle circleCycle)

namespace Papers.arxiv_2303_11627

public section

private lemma clm_ringInverse_eq_of_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} (hA : IsUnit A) {x y : E} (hxy : A x = y) : Ring.inverse A y = x := by
  rw [← hxy, ← mul_apply_eq_comp, Ring.inverse_mul_cancel A hA, one_apply_eq_self]

private lemma clm_ringInverse_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} (hA : IsUnit A) (y : E) : A (Ring.inverse A y) = y := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

private lemma continuousOn_sum_finset {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (S : Finset ι) {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ S, ContinuousOn (f i) T) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) T := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cycleIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset ι) {f : ι → ℂ → E} {C : Cycle}
    (hf : ∀ i ∈ S, ContinuousOn (f i) (Cycle.trace C)) :
    Cycle.integral (fun z ↦ ∑ i ∈ S, f i z) C = ∑ i ∈ S, Cycle.integral (f i) C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : E)) = fun _ ↦ (0 : ℂ) • (0 : E) by ext; simp,
      Cycle.integral_smul, zero_smul]
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Cycle.integral_add (hf a (Finset.mem_insert_self _ _))
      (continuousOn_sum_finset S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma analyticAt_cpow_const {z : ℂ} (hz : z ∈ Complex.slitPlane) (c : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ c) z := by
  refine ((analyticAt_clog hz).mul (analyticAt_const : AnalyticAt ℂ (fun _ ↦ c) z)).cexp.congr ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw) c).symm

private lemma analyticAt_exp_neg_cpow {z : ℂ} (hz : z ∈ Complex.slitPlane) (α t : ℝ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-(w ^ (α : ℂ)) * (t : ℂ))) z :=
  (((analyticAt_cpow_const hz (α : ℂ)).neg).mul analyticAt_const).cexp

private lemma analyticAt_exp_neg_inv_cpow {ζ : ℂ} (hζ : ζ⁻¹ ∈ Complex.slitPlane) (α t : ℝ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-((w⁻¹) ^ (α : ℂ)) * (t : ℂ))) ζ :=
  (analyticAt_exp_neg_cpow hζ α t).comp (analyticAt_id.inv (by rintro rfl; simp at hζ))

private lemma exp_neg_eq_exp_neg_of_abs_im_sub_lt {u₁ u₂ : ℂ}
    (him : |u₁.im - u₂.im| < 2 * Real.pi) (heq : Complex.exp (-u₁) = Complex.exp (-u₂)) :
    u₁ = u₂ := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him' : (n : ℝ) * (2 * Real.pi) = u₂.im - u₁.im := by
    have h := congrArg Complex.im hn; simp at h; linarith
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp <| by
    have : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, him', abs_sub_comm]
      rwa [abs_of_pos Real.two_pi_pos]
    exact_mod_cast (by nlinarith [Real.two_pi_pos] : |(n : ℝ)| < 1)
  exact neg_inj.mp (by simpa [hn0] using hn)

private lemma exp_neg_ne_of_abs_im_lt {u u₀ μ : ℂ} (hu : |u.im| < Real.pi / 2)
    (hu₀ : |u₀.im| < Real.pi / 2) (hu₀_eq : Complex.exp (-u₀) = μ) (hne : u ≠ u₀) :
    Complex.exp (-u) ≠ μ := fun heq ↦ hne <| exp_neg_eq_exp_neg_of_abs_im_sub_lt
  ((abs_sub u.im u₀.im).trans_lt (by linarith [Real.pi_pos])) (heq.trans hu₀_eq.symm)

private lemma exp_mem_slitPlane_of_abs_im_lt {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    0 < (Complex.exp u).re ∧ Complex.exp u ∈ Complex.slitPlane :=
  let h : 0 < (Complex.exp u).re := by
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hu))
  ⟨h, Complex.mem_slitPlane_iff.mpr (Or.inl h)⟩

private lemma circleCycle_isIn_sdiff_and_nullHomologous {u₀ : ℂ} {ρ : ℝ} {U : Set ℂ}
    (hρ : 0 < ρ) (hsub : Metric.closedBall u₀ ρ ⊆ U) :
    (circleCycle u₀ ρ).IsIn (U \ {u₀}) ∧ (circleCycle u₀ ρ).IsNullHomologous U :=
  ⟨Cycle.isIn_iff.mpr fun u hu ↦ by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ] at hu
    have hd : dist u u₀ = ρ := Metric.mem_sphere.mp hu
    exact ⟨hsub (Metric.mem_closedBall.mpr hd.le),
      fun h ↦ by rw [Set.mem_singleton_iff.mp h, dist_self] at hd; linarith⟩,
   Cycle.isNullHomologous_iff.mpr fun _ hw ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
     hρ.le (not_le.mp fun hle ↦ hw (hsub (Metric.mem_closedBall.mpr hle)))⟩

private lemma circleCycle_mem_ball_sdiff {u₀ : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) :
    ∀ u ∈ (circleCycle u₀ ρ).trace, u ∈ Metric.ball u₀ R \ {u₀} :=
  Cycle.isIn_iff.mp
    (circleCycle_isIn_sdiff_and_nullHomologous hρ (Metric.closedBall_subset_ball hR)).1

private lemma isUnit_one_sub_exp_smul_of_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {μ u₀ : ℂ} (hμ : μ ∈ spectrum ℂ B \ {0}) (hu₀ : Complex.exp (-u₀) = μ) :
    ∃ r_exp > 0, ∀ u ∈ Metric.ball u₀ (min r_exp (Real.pi / 2)) \ {u₀},
      Complex.exp (-u) ≠ μ ∧ IsUnit (1 - Complex.exp u • B) := by
  have hρ_ess : B.essentialSpectralRadiusReal < ‖μ‖ := by
    rw [B.essentialSpectralRadiusReal_of_isCompactOperator hBc]; exact norm_pos_iff.mpr hμ.2
  obtain ⟨r_iso, hr_iso, hiso⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp
    (B.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ.1 hρ_ess)
  rw [ContinuousLinearMap.spectrum_toPMap_top] at hiso
  have hnhds : ∀ᶠ u in 𝓝 u₀, Complex.exp (-u) ∈ Metric.ball μ r_iso :=
    (Complex.continuous_exp.comp continuous_neg).continuousAt.preimage_mem_nhds
      (by simpa [hu₀] using Metric.ball_mem_nhds μ hr_iso)
  obtain ⟨r_exp, hr_exp, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  refine ⟨r_exp, hr_exp, fun u ⟨hu, hne0⟩ ↦ ?_⟩
  have hdist : dist u u₀ < Real.pi / 2 := (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
  have him : |u.im - u₀.im| < 2 * Real.pi := (Complex.abs_im_le_norm (u - u₀)).trans_lt
    (by rw [← Complex.dist_eq]; linarith [Real.pi_pos])
  have hne : Complex.exp (-u) ≠ μ :=
    fun heq ↦ hne0 (exp_neg_eq_exp_neg_of_abs_im_sub_lt him (heq.trans hu₀.symm))
  exact ⟨hne, isUnit_one_sub_smul_of_inv_notMem_spectrum (Or.inr fun hmem ↦ hne <|
    Set.mem_singleton_iff.mp <| hiso ▸ ⟨hball u ((Metric.mem_ball.mp hu).trans_le
      (min_le_left _ _)), by simpa [Complex.exp_neg] using hmem⟩)⟩

private lemma nilpotent_sub_smul_pointRieszProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) (hμ0 : μ ≠ 0) :
    let P := (B.toLinearMap.toPMap ⊤).pointRieszProjection μ
    let k := Module.finrank ℂ (LinearMap.range P.toLinearMap)
    (∀ f : H, (((B - μ • (1 : H →L[ℂ] H)) ^ k) (P f)) = 0) ∧
      (∀ (u : ℂ) (f : H), Complex.exp (-u) ≠ μ → IsUnit (1 - Complex.exp u • B) →
        Complex.exp u • B (Ring.inverse (1 - Complex.exp u • B) (P f)) =
          -P f + ∑ m ∈ Finset.range k, (Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1)) •
            (((B - μ • (1 : H →L[ℂ] H)) ^ m) (P f))) := by
  intro P k
  have hρ_ess : B.essentialSpectralRadiusReal < ‖μ‖ := by
    rw [B.essentialSpectralRadiusReal_of_isCompactOperator hBc]; exact norm_pos_iff.mpr hμ0
  have hiso := B.isIsolatedSpectralPoint_of_essentialSpectralRadius_lt hμ hρ_ess
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hP_eq : P = (B.toLinearMap.toPMap ⊤).rieszProjection C :=
    LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  let M_C := LinearMap.range ((B.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hM_fin : FiniteDimensional ℂ M_C := by
    have hP_fd : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) :=
      B.finiteDimensional_range_pointRieszProjection_of_essentialSpectralRadius_lt hμ hρ_ess
    rwa [hP_eq] at hP_fd
  let BM := LinearPMap.spectralPartOnRange hC
  have hBM_pow : (BM.toLinearMap - μ • (1 : M_C →ₗ[ℂ] M_C)) ^ Module.finrank ℂ M_C = 0 := by
    let p := BM.toLinearMap.charpoly
    have hp_m := LinearMap.charpoly_monic BM.toLinearMap; have hp_s := IsAlgClosed.splits p
    have hroots : ∀ ν ∈ p.roots, ν = μ := fun ν hν ↦ by
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
        (Module.End.hasEigenvalue_iff_isRoot_charpoly BM.toLinearMap ν).mpr
          ((Polynomial.mem_roots hp_m.ne_zero).mp hν)
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hν_spec : ν ∈ spectrum ℂ BM := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
        refine hv_ne ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective ?_)
        change (ν • (1 : M_C →L[ℂ] M_C) - BM) v = (ν • (1 : M_C →L[ℂ] M_C) - BM) 0
        rw [map_zero]; simp [sub_apply, smul_apply, show BM v = ν • v from hv_mem]
      rwa [LinearPMap.spectrum_spectralPartOnRange hC] at hν_spec
    have hp_eq : p = (Polynomial.X - Polynomial.C μ) ^ Module.finrank ℂ M_C := by
      rw [hp_s.eq_prod_roots_of_monic hp_m, Multiset.eq_replicate.mpr
        ⟨hp_s.natDegree_eq_card_roots.symm.trans (LinearMap.charpoly_natDegree BM.toLinearMap),
         hroots⟩, Multiset.map_replicate, Multiset.prod_replicate]
    have haeval : Polynomial.aeval BM.toLinearMap p = 0 := LinearMap.aeval_self_charpoly _
    rwa [hp_eq, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at haeval
  have hcoe_pow : ∀ (n : ℕ) (x : M_C), (((B - μ • (1 : H →L[ℂ] H)) ^ n) (x : H)) =
      (((BM.toLinearMap - μ • (1 : M_C →ₗ[ℂ] M_C)) ^ n) x : H) := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_sub,
        SetLike.val_smul]
      congr 1; exact (LinearPMap.coe_spectralPartOnRange_apply hC _).symm
  have hk_zero (f : H) : (((B - μ • (1 : H →L[ℂ] H)) ^ k) (P f)) = 0 := by
    have hmem : P f ∈ M_C := by rw [hP_eq]; exact ⟨f, rfl⟩
    rw [show P f = ((⟨P f, hmem⟩ : M_C) : H) from rfl, hcoe_pow,
      show k = Module.finrank ℂ M_C by dsimp [k]; rw [hP_eq], hBM_pow, LinearMap.zero_apply,
      ZeroMemClass.coe_zero]
  refine ⟨hk_zero, fun u f hmu hunit ↦ ?_⟩
  let z := Complex.exp u; let N : H →L[ℂ] H := B - μ • (1 : H →L[ℂ] H)
  let w : H := ∑ m ∈ Finset.range k, (z ^ m / (1 - z * μ) ^ (m + 1)) • ((N ^ m) (P f))
  have h1zμ : 1 - z * μ ≠ 0 := fun h0 ↦ hmu <| sub_eq_zero.mp <| by
    have hm : (1 - z * μ) * Complex.exp (-u) = Complex.exp (-u) - μ := by
      dsimp only [z]; rw [sub_mul, one_mul, mul_assoc, mul_comm μ, ← mul_assoc,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [h0, zero_mul] at hm; exact hm.symm
  have hw_eq : (1 - z • B) w = P f := by
    rw [show 1 - z • B = (1 - z * μ) • (1 : H →L[ℂ] H) - z • N by
      ext x; simp [N, sub_apply, smul_apply, smul_sub, sub_smul, smul_smul],
      sub_apply, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_apply]
    have h1 : (1 - z * μ) • w =
        ∑ m ∈ Finset.range k, (z ^ m / (1 - z * μ) ^ m) • ((N ^ m) (P f)) := by
      dsimp [w]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_smul, pow_succ]; congr 1; field_simp [h1zμ]
    have h2 : z • N w =
        ∑ m ∈ Finset.range k, (z ^ (m + 1) / (1 - z * μ) ^ (m + 1)) • ((N ^ (m + 1)) (P f)) := by
      dsimp [w]; rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_smul, ← mul_apply_eq_comp, ← pow_succ']; congr 1; ring
    let gseq : ℕ → H := fun m ↦ (z ^ m / (1 - z * μ) ^ m) • ((N ^ m) (P f))
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub' gseq k,
      show gseq 0 = P f by simp [gseq],
      show gseq k = 0 by dsimp [gseq]; rw [hk_zero f, smul_zero], sub_zero]
  have hzB_eq : z • B w = -P f + w := by
    have hsub : w - z • B w = P f := by simpa [sub_apply, smul_apply] using hw_eq
    calc z • B w = w - (w - z • B w) := by abel
      _ = -P f + w := by rw [hsub, sub_eq_add_neg, add_comm]
  change z • B (Ring.inverse (1 - z • B) (P f)) = _
  rw [clm_ringInverse_eq_of_apply hunit hw_eq, hzB_eq]; congr 1; dsimp [w]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
  rw [show 1 - z * μ = (Complex.exp (-u) - μ) * z by
    dsimp only [z]; rw [sub_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; ring,
    mul_pow]; dsimp only [z]; rw [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero u, sub_ne_zero.mpr hmu]; rw [← pow_succ]

private noncomputable def pointKernelTerm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (α t : ℝ) (μ : ℂ) (f : H) (u : ℂ) : H :=
  let P_μ := (B.toLinearMap.toPMap ⊤).pointRieszProjection μ
  Complex.exp (-((Complex.exp u) ^ (α : ℂ)) * (t : ℂ)) •
    (-P_μ f + ∑ m ∈ Finset.range (Module.finrank ℂ (LinearMap.range P_μ.toLinearMap)),
      (Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1)) •
        (((B - μ • (1 : H →L[ℂ] H)) ^ m) (P_μ f)))

private lemma differentiableOn_pointKernelTerm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (α t : ℝ) (μ : ℂ) (f : H) {U : Set ℂ}
    (hU_slit : ∀ u ∈ U, Complex.exp u ∈ Complex.slitPlane)
    (hU_ne : ∀ u ∈ U, Complex.exp (-u) ≠ μ) :
    DifferentiableOn ℂ (pointKernelTerm B α t μ f) U := fun u hu ↦ by
  have hcpow := ((analyticAt_exp_neg_cpow (hU_slit u hu) α t).comp
    (Complex.differentiable_exp.analyticAt u)).differentiableAt
  have hneg := (Complex.differentiable_exp.comp differentiable_neg).differentiableAt (x := u)
  exact (hcpow.smul ((differentiableAt_const _).add (DifferentiableAt.fun_sum fun m _ ↦
    (hneg.div ((hneg.sub_const μ).pow _) (pow_ne_zero _ (sub_ne_zero.mpr (hU_ne u hu)))).smul
      (differentiableAt_const _)))).differentiableWithinAt

private lemma resolventKernel_pointRieszProjection_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ B \ {0}) {u : ℂ} (hne : Complex.exp (-u) ≠ μ)
    (hunit : IsUnit (1 - Complex.exp u • B)) (α t : ℝ) (f : H) :
    Complex.exp u • resolventKernel B α t
      ((B.toLinearMap.toPMap ⊤).pointRieszProjection μ f) (Complex.exp u) =
        pointKernelTerm B α t μ f u := by
  rw [resolventKernel_def, smul_comm,
    (nilpotent_sub_smul_pointRieszProjection hBc hμ.1 hμ.2).2 u f hne hunit]; rfl

/-- Continuity of `u ↦ exp u • resolventKernel B α t g₀ (exp u)` on a set `U` where `exp u`
stays in `Complex.slitPlane` and `1 - exp u • B` is invertible. -/
theorem continuousOn_exp_smul_resolventKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (α t : ℝ) {U : Set ℂ}
    (hslit : ∀ u ∈ U, Complex.exp u ∈ Complex.slitPlane)
    (hunit : ∀ u ∈ U, IsUnit (1 - Complex.exp u • B)) (g₀ : H) :
    ContinuousOn (fun u ↦ Complex.exp u • resolventKernel B α t g₀ (Complex.exp u)) U := by
  have hres : ContinuousOn (fun w : ℂ ↦ Ring.inverse (1 - Complex.exp w • B)) U :=
    (((differentiable_const (𝕜 := ℂ) (1 : H →L[ℂ] H)).sub
      (Complex.differentiable_exp.smul_const B)).differentiableOn.inverse hunit).continuousOn
  rw [show (fun w ↦ Complex.exp w • resolventKernel B α t g₀ (Complex.exp w)) =
      fun w ↦ Complex.exp (-((Complex.exp w) ^ (α : ℂ)) * (t : ℂ)) •
        (Complex.exp w • B (Ring.inverse (1 - Complex.exp w • B) g₀)) by
    ext w; rw [resolventKernel_def, smul_comm]]
  exact fun u hu ↦ ((analyticAt_exp_neg_cpow (hslit u hu) α t).continuousAt.comp
    Complex.continuous_exp.continuousAt).continuousWithinAt.smul
    (Complex.continuous_exp.continuousAt.continuousWithinAt.smul
      (B.continuous.continuousAt.comp_continuousWithinAt
        ((hres u hu).clm_apply continuousWithinAt_const)))

private lemma integral_exp_smul_resolventKernel_ker_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {r_out : ℝ}
    (hr_pos : 0 < r_out) (hr_ess : B.essentialSpectralRadiusReal < r_out)
    {U : Set ℂ} (hU : IsOpen U) {Γ : Cycle} (hΓ_in : Γ.IsIn U)
    (hΓ_null : Γ.IsNullHomologous U) (hU_slit : ∀ u ∈ U, Complex.exp u ∈ Complex.slitPlane)
    (hU_norm : ∀ u ∈ U, ‖Complex.exp u‖ < r_out⁻¹)
    (hΓ_unit : ∀ u ∈ Γ.trace, IsUnit (1 - Complex.exp u • B)) (α t : ℝ) (f : H) :
    Cycle.integral (fun u ↦ Complex.exp u •
      resolventKernel B α t (f - B.outerRieszProjection r_out f) (Complex.exp u)) Γ = 0 := by
  let P_out := B.outerRieszProjection r_out; let K₀ := LinearMap.ker P_out.toLinearMap
  have : CompleteSpace K₀ := (B.isClosed_ker_outerRieszProjection r_out).completeSpace_coe
  let B₀ := B.innerSpectralPart r_out hr_ess
  have hB₀_spec : ∀ z : ℂ, ‖z‖ < r_out⁻¹ → IsUnit (1 - z • B₀) := fun z hz ↦
    isUnit_one_sub_smul_of_inv_notMem_spectrum (by_cases (fun h : z = 0 ↦ Or.inl h) fun h ↦
      Or.inr fun hmem ↦ by
        rw [B.spectrum_innerSpectralPart hr_ess] at hmem
        have hgt : r_out < ‖z⁻¹‖ := by rwa [norm_inv, lt_inv_comm₀ hr_pos (norm_pos_iff.mpr h)]
        exact hgt.not_ge hmem.2)
  have hx₀ : P_out (f - P_out f) = 0 := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      B.outerRieszProjection_mul_self hr_ess, sub_self]
  let ker_fun : ℂ → H := fun u ↦ Complex.exp (-((Complex.exp u) ^ (α : ℂ)) * (t : ℂ)) •
    (Complex.exp u • B (Ring.inverse (1 - Complex.exp u • B₀) ⟨f - P_out f, hx₀⟩ : K₀))
  have hker_diff : DifferentiableOn ℂ ker_fun U := fun u hu ↦ by
    have hinv_diff := (((differentiable_const (𝕜 := ℂ) (1 : K₀ →L[ℂ] K₀)).sub
      (Complex.differentiable_exp.smul_const B₀)).differentiableOn.inverse
        fun w hw ↦ hB₀_spec _ hw).differentiableAt
      ((isOpen_Iio.preimage (continuous_norm.comp Complex.continuous_exp)).mem_nhds
        (hU_norm u hu))
    exact (((analyticAt_exp_neg_cpow (hU_slit u hu) α t).comp
      (Complex.differentiable_exp.analyticAt u)).differentiableAt.smul
      ((Complex.differentiable_exp.differentiableAt (x := u)).smul
        (B.differentiable.differentiableAt.comp u (K₀.subtypeL.differentiable.differentiableAt.comp
          u (hinv_diff.clm_apply (differentiableAt_const _)))))).differentiableWithinAt
  rw [Cycle.integral_congr (C := Γ) (g := ker_fun) fun u hu ↦ by
      rw [resolventKernel_def, smul_comm]; dsimp only [ker_fun]; congr 3
      refine clm_ringInverse_eq_of_apply (hΓ_unit u hu) ?_
      have hv := congrArg Subtype.val (clm_ringInverse_apply' (hB₀_spec (Complex.exp u)
        (hU_norm u ((Cycle.isIn_iff.mp hΓ_in) hu))) ⟨f - P_out f, hx₀⟩)
      simp only [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_apply,
        Submodule.coe_sub, SetLike.val_smul] at hv ⊢
      dsimp only [B₀] at hv; rwa [B.coe_innerSpectralPart_apply] at hv,
    Cycle.homologyCauchyTheorem hU hΓ_in hker_diff hΓ_null]

private lemma integral_exp_smul_resolventKernel_split {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {r_out : ℝ} (hr_pos : 0 < r_out) (hr_ess : B.essentialSpectralRadiusReal < r_out)
    {Γ : Cycle} (hΓ_unit : ∀ u ∈ Γ.trace, IsUnit (1 - Complex.exp u • B))
    {U_ker : Set ℂ} (hU_ker : IsOpen U_ker) (hΓ_ker_in : Γ.IsIn U_ker)
    (hΓ_ker_null : Γ.IsNullHomologous U_ker)
    (hU_slit : ∀ u ∈ U_ker, Complex.exp u ∈ Complex.slitPlane)
    (hU_norm : ∀ u ∈ U_ker, ‖Complex.exp u‖ < r_out⁻¹)
    {S : Finset ℂ}
    (hS_sub : S ⊆ (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).toFinset)
    (hrest_zero : ∀ ν ∈ (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).toFinset \ S,
      ∃ U_ν : Set ℂ, IsOpen U_ν ∧ Γ.IsIn U_ν ∧ Γ.IsNullHomologous U_ν ∧
        (∀ u ∈ U_ν, Complex.exp u ∈ Complex.slitPlane) ∧ (∀ u ∈ U_ν, Complex.exp (-u) ≠ ν))
    (α t : ℝ) (f : H) :
    Cycle.integral (fun u ↦ Complex.exp u • resolventKernel B α t f (Complex.exp u)) Γ =
      ∑ μ ∈ S, Cycle.integral (fun u ↦ Complex.exp u •
        resolventKernel B α t ((B.toLinearMap.toPMap ⊤).pointRieszProjection μ f)
          (Complex.exp u)) Γ := by
  let P_out := B.outerRieszProjection r_out
  let S_out := (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).toFinset
  let P := (B.toLinearMap.toPMap ⊤).pointRieszProjection
  have hf_split : f = (f - P_out f) + (∑ μ ∈ S, P μ f + ∑ ν ∈ S_out \ S, P ν f) := by
    have hsum : P_out f = ∑ μ ∈ S, P μ f + ∑ ν ∈ S_out \ S, P ν f := by
      dsimp only [P_out, P]; rw [B.outerRieszProjection_eq_sum hr_ess, FunLike.coe_sum,
        Finset.sum_apply, ← Finset.sum_sdiff hS_sub, add_comm]
    rw [← hsum]; abel
  have hker_eq := integral_exp_smul_resolventKernel_ker_eq_zero hr_pos hr_ess hU_ker hΓ_ker_in
    hΓ_ker_null hU_slit hU_norm hΓ_unit α t f
  have hrest_eq : ∀ ν ∈ S_out \ S, Cycle.integral (fun u ↦ Complex.exp u •
      resolventKernel B α t (P ν f) (Complex.exp u)) Γ = 0 := fun ν hν ↦ by
    obtain ⟨U_ν, hU_ν, hΓ_ν_in, hΓ_ν_null, hν_slit, hν_ne⟩ := hrest_zero ν hν
    have hν_mem := (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).mem_toFinset.mp
      (Finset.sdiff_subset hν)
    have hν0 : ν ≠ 0 := fun h0 ↦ by
      have hlt : r_out < ‖ν‖ := hν_mem.2; rw [h0, norm_zero] at hlt; linarith
    rw [Cycle.integral_congr fun u hu ↦ resolventKernel_pointRieszProjection_eq hBc ⟨hν_mem.1, hν0⟩
        (hν_ne u ((Cycle.isIn_iff.mp hΓ_ν_in) hu)) (hΓ_unit u hu) α t f,
      Cycle.homologyCauchyTheorem hU_ν hΓ_ν_in
        (differentiableOn_pointKernelTerm B α t ν f hν_slit hν_ne) hΓ_ν_null]
  have hcont_f (g₀ : H) : ContinuousOn
      (fun u ↦ Complex.exp u • resolventKernel B α t g₀ (Complex.exp u)) Γ.trace :=
    continuousOn_exp_smul_resolventKernel B α t
      (fun u hu ↦ hU_slit u ((Cycle.isIn_iff.mp hΓ_ker_in) hu)) hΓ_unit g₀
  have hdecomp : (fun u ↦ Complex.exp u • resolventKernel B α t f (Complex.exp u)) =
      fun u ↦ Complex.exp u • resolventKernel B α t (f - P_out f) (Complex.exp u) +
        ((fun u ↦ ∑ μ ∈ S, Complex.exp u • resolventKernel B α t (P μ f) (Complex.exp u)) u +
          (fun u ↦ ∑ ν ∈ S_out \ S, Complex.exp u •
            resolventKernel B α t (P ν f) (Complex.exp u)) u) := by
    ext u; nth_rw 1 [hf_split]
    simp only [resolventKernel_def, map_add, map_sum, smul_add, Finset.smul_sum]
  have hcS := continuousOn_sum_finset S fun μ _ ↦ hcont_f (P μ f)
  have hcRest := continuousOn_sum_finset (S_out \ S) fun ν _ ↦ hcont_f (P ν f)
  rw [hdecomp, Cycle.integral_add (hcont_f (f - P_out f)) (ContinuousOn.fun_add hcS hcRest),
    hker_eq, zero_add, Cycle.integral_add hcS hcRest, cycleIntegral_sum _ fun μ _ ↦ hcont_f _,
    cycleIntegral_sum _ fun ν _ ↦ hcont_f _, Finset.sum_eq_zero hrest_eq, add_zero]

private lemma circleIntegral_exp_neg_div_pow_zero {u₀ μ : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ_lt : ρ < Real.pi) (hu₀ : Complex.exp (-u₀) = μ) (p : ℕ) (hp : 1 ≤ p) :
    Cycle.integral (fun u ↦ Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (p + 1))
      (circleCycle u₀ ρ) = 0 := by
  rw [Cycle.integral_circleCycle, circleIntegral]
  let Φ : ℝ → ℂ := (fun w : ℂ ↦ (p : ℂ)⁻¹ * ((Complex.exp (-w) - μ) ^ p)⁻¹) ∘ circleMap u₀ ρ
  have hne_on : ∀ ϑ : ℝ, Complex.exp (-circleMap u₀ ρ ϑ) - μ ≠ 0 := fun ϑ h0 ↦ by
    have hd : dist (circleMap u₀ ρ ϑ) u₀ = ρ := by
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
    have him : |(circleMap u₀ ρ ϑ).im - u₀.im| < 2 * Real.pi :=
      (Complex.abs_im_le_norm (circleMap u₀ ρ ϑ - u₀)).trans_lt
        (by rw [← Complex.dist_eq, hd]; linarith [Real.pi_pos])
    rw [exp_neg_eq_exp_neg_of_abs_im_sub_lt him ((sub_eq_zero.mp h0).trans hu₀.symm),
      dist_self] at hd; linarith
  have hderiv : ∀ ϑ ∈ uIcc 0 (2 * Real.pi), HasDerivAt Φ (deriv (circleMap u₀ ρ) ϑ •
      (Complex.exp (-circleMap u₀ ρ ϑ) / (Complex.exp (-circleMap u₀ ρ ϑ) - μ) ^ (p + 1))) ϑ :=
    fun ϑ _ ↦ by
      have hψ : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w) - μ)
          (-Complex.exp (-circleMap u₀ ρ ϑ)) (circleMap u₀ ρ ϑ) := by
        simpa using (hasDerivAt_id (circleMap u₀ ρ ϑ)).neg.cexp.sub_const μ
      refine ((((hψ.pow p).inv (pow_ne_zero p (hne_on ϑ))).const_mul (p : ℂ)⁻¹).comp ϑ
        (hasDerivAt_circleMap u₀ ρ ϑ)).congr_deriv ?_
      rw [deriv_circleMap, smul_eq_mul, mul_comm (circleMap 0 ρ ϑ * Complex.I)]; congr 1
      rw [Pi.pow_apply, ← pow_mul, show p * 2 = (p - 1) + (p + 1) by omega, pow_add]
      field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0), hne_on ϑ]
  have hcont : ContinuousOn (fun ϑ : ℝ ↦ deriv (circleMap u₀ ρ) ϑ •
      (Complex.exp (-circleMap u₀ ρ ϑ) / (Complex.exp (-circleMap u₀ ρ ϑ) - μ) ^ (p + 1)))
      (uIcc 0 (2 * Real.pi)) := by
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap 0 ρ).continuousOn.mul continuousOn_const).smul
      (((Complex.continuous_exp.comp continuous_neg).comp
        (continuous_circleMap u₀ ρ)).continuousOn.div
        ((((Complex.continuous_exp.comp continuous_neg).comp
          (continuous_circleMap u₀ ρ)).sub continuous_const).pow (p + 1)).continuousOn
        fun ϑ _ ↦ pow_ne_zero _ (hne_on ϑ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [Φ, show circleMap u₀ ρ (2 * Real.pi) = circleMap u₀ ρ 0 by
    simpa using periodic_circleMap u₀ ρ 0]

private lemma circleIntegral_exp_neg_div_sub_eq {u₀ μ : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ_lt : ρ < Real.pi / 2) (hu₀ : Complex.exp (-u₀) = μ) (hμ0 : μ ≠ 0) :
    Cycle.integral (fun u ↦ Complex.exp (-u) / (Complex.exp (-u) - μ)) (circleCycle u₀ ρ) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
  let h : ℂ → ℂ := fun u ↦ Complex.exp (-u) - μ; let Hfun : ℂ → ℂ := dslope h u₀
  have hh0 : h u₀ = 0 := by simp [h, hu₀]
  have hH_ana (u : ℂ) : AnalyticAt ℂ Hfun u :=
    ((Complex.differentiable_exp.comp differentiable_neg).sub
      (differentiable_const μ)).analyticAt u |>.dslope u₀
  have hH_ne : ∀ u ∈ Metric.ball u₀ Real.pi, Hfun u ≠ 0 := fun u hu ↦ by
    by_cases hu0 : u = u₀
    · subst hu0
      have hd : HasDerivAt h (-μ) u := by
        simpa [h, hu₀] using (hasDerivAt_id u).neg.cexp.sub_const μ
      rw [show Hfun u = deriv h u from dslope_same h u, hd.deriv]; exact neg_ne_zero.mpr hμ0
    · intro h0; have hhu : h u = 0 := by rw [← sub_smul_dslope_of_zero hh0 u]; simp [Hfun, h0]
      exact hu0 (exp_neg_eq_exp_neg_of_abs_im_sub_lt ((Complex.abs_im_le_norm (u - u₀)).trans_lt
        (by rw [← Complex.dist_eq]; linarith [Metric.mem_ball.mp hu, Real.pi_pos]))
        ((sub_eq_zero.mp hhu).trans hu₀.symm))
  have hlogH_diff : DifferentiableOn ℂ (fun u ↦ deriv Hfun u / Hfun u) (Metric.ball u₀ Real.pi) :=
    fun u hu ↦ (hH_ana u).deriv.differentiableAt.differentiableWithinAt.div
      (hH_ana u).differentiableAt.differentiableWithinAt (hH_ne u hu)
  let Γ := circleCycle u₀ ρ
  obtain ⟨hΓ_in, hΓ_null⟩ := circleCycle_isIn_sdiff_and_nullHomologous hρ0
    (Metric.closedBall_subset_ball (hρ_lt.trans (half_lt_self Real.pi_pos)))
  have hΓ_in' : Γ.IsIn (Metric.ball u₀ Real.pi) :=
    Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hΓ_in).trans Set.sdiff_subset)
  have hcongr : Cycle.integral (fun u ↦ Complex.exp (-u) / (Complex.exp (-u) - μ)) Γ =
      Cycle.integral (fun u ↦ -(u - u₀)⁻¹ - deriv Hfun u / Hfun u) Γ := by
    refine Cycle.integral_congr fun u hu ↦ ?_; have hmem := (Cycle.isIn_iff.mp hΓ_in) hu
    have hd1 : HasDerivAt h (-Complex.exp (-u)) u := by
      simpa [h] using (hasDerivAt_id u).neg.cexp.sub_const μ
    have hd2 : HasDerivAt (fun w ↦ (w - u₀) * Hfun w) (1 * Hfun u + (u - u₀) * deriv Hfun u) u :=
      ((hasDerivAt_id u).sub_const u₀).fun_mul (hH_ana u).differentiableAt.hasDerivAt
    have hder := hd1.unique ((funext fun w ↦ (sub_smul_dslope_of_zero hh0 w).symm) ▸ hd2)
    rw [one_mul] at hder
    rw [show Complex.exp (-u) - μ = (u - u₀) * Hfun u from (sub_smul_dslope_of_zero hh0 u).symm,
      show Complex.exp (-u) = -(Hfun u + (u - u₀) * deriv Hfun u) by
        rw [← neg_neg (Complex.exp (-u)), hder]]
    field_simp [sub_ne_zero.mpr hmem.2, hH_ne u hmem.1]; ring
  have h1 : ContinuousOn (fun u ↦ -(u - u₀)⁻¹) Γ.trace :=
    ((continuous_id.sub continuous_const).continuousOn.inv₀ fun u hu ↦
      sub_ne_zero.mpr ((Cycle.isIn_iff.mp hΓ_in) hu).2).neg
  have hcf := Cycle.cauchyIntegralFormula_nullHomologous (f := fun _ : ℂ ↦ (-1 : ℂ))
    Metric.isOpen_ball (differentiableOn_const (-1)) hΓ_in' hΓ_null
    fun hmem ↦ ((Cycle.isIn_iff.mp hΓ_in) hmem).2 rfl
  rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hρ0), mul_one] at hcf
  rw [hcongr, Cycle.integral_sub h1 (hlogH_diff.continuousOn.mono (Cycle.isIn_iff.mp hΓ_in')),
    show Cycle.integral (fun u ↦ -(u - u₀)⁻¹) Γ = -(2 * (Real.pi : ℂ) * Complex.I) by
      simpa [neg_div, one_div] using hcf,
    Cycle.homologyCauchyTheorem Metric.isOpen_ball hΓ_in' hlogH_diff hΓ_null, sub_zero]

private lemma circleIntegral_sub_pow_mul_exp_neg {u₀ μ : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ_lt : ρ < Real.pi / 2) (hu₀ : Complex.exp (-u₀) = μ) (hμ0 : μ ≠ 0)
    (hunit_tr : ∀ u ∈ (circleCycle u₀ ρ).trace, Complex.exp (-u) ≠ μ) (j m : ℕ) :
    Cycle.integral (fun u ↦ (Complex.exp (-u) - μ) ^ j * Complex.exp (-u) /
        (Complex.exp (-u) - μ) ^ (m + 1)) (circleCycle u₀ ρ) =
      if j = m then -(2 * (Real.pi : ℂ) * Complex.I) else 0 := by
  let Γ := circleCycle u₀ ρ
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    rw [Cycle.integral_congr (C := Γ) (g := fun u ↦ Complex.exp (-u) /
        (Complex.exp (-u) - μ) ^ ((m - j) + 1)) fun u hu ↦ by
        rw [show m + 1 = j + (m - j + 1) by omega, pow_add]
        field_simp [sub_ne_zero.mpr (hunit_tr u hu)],
      circleIntegral_exp_neg_div_pow_zero hρ0 (hρ_lt.trans (half_lt_self Real.pi_pos)) hu₀
        (m - j) (by omega)]
  · simp only [↓reduceIte]
    rw [Cycle.integral_congr (C := Γ) (g := fun u ↦ Complex.exp (-u) / (Complex.exp (-u) - μ))
        fun u hu ↦ by rw [pow_succ']; field_simp [sub_ne_zero.mpr (hunit_tr u hu)],
      circleIntegral_exp_neg_div_sub_eq hρ0 hρ_lt hu₀ hμ0]
  · simp only [hgt.ne', ↓reduceIte]
    obtain ⟨hΓ_in, hΓ_null⟩ := circleCycle_isIn_sdiff_and_nullHomologous hρ0
      (Metric.closedBall_subset_ball hρ_lt)
    have hdiff : DifferentiableOn ℂ (fun u ↦ (Complex.exp (-u) - μ) ^ (j - m - 1) *
        Complex.exp (-u)) (Metric.ball u₀ (Real.pi / 2)) :=
      ((((Complex.differentiable_exp.comp differentiable_neg).sub
        (differentiable_const μ)).pow _).mul
        (Complex.differentiable_exp.comp differentiable_neg)).differentiableOn
    rw [Cycle.integral_congr (C := Γ) (g := fun u ↦ (Complex.exp (-u) - μ) ^ (j - m - 1) *
        Complex.exp (-u)) fun u hu ↦ by
        conv_lhs => rw [show j = (j - m - 1) + (m + 1) by omega, pow_add]
        rw [mul_assoc, mul_comm ((Complex.exp (-u) - μ) ^ (m + 1)), ← mul_assoc,
          mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (hunit_tr u hu)))],
      Cycle.homologyCauchyTheorem Metric.isOpen_ball
        (Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hΓ_in).trans Set.sdiff_subset)) hdiff hΓ_null]

private lemma eigenvalueResidueTerm_eq_circleIntegral_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {μ u₀ : ℂ} (hμ : μ ∈ spectrum ℂ B \ {0}) (hμ_slit : μ⁻¹ ∈ Complex.slitPlane)
    (hu₀ : Complex.exp (-u₀) = μ) (α t : ℝ) (f : H) :
    let P := (B.toLinearMap.toPMap ⊤).pointRieszProjection μ
    ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun u ↦ Complex.exp u • resolventKernel B α t (P f) (Complex.exp u))
          (circleCycle u₀ ρ) =
        eigenvalueResidueTerm B (fun z : ℂ ↦ z ^ (α : ℂ)) t μ f := by
  intro P; let k : ℕ := Module.finrank ℂ (LinearMap.range P.toLinearMap)
  let F : ℂ → ℂ := fun ζ ↦ Complex.exp (-((ζ⁻¹) ^ (α : ℂ)) * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦ F (μ + w)
  have hG_ana : AnalyticAt ℂ G 0 := (analyticAt_exp_neg_inv_cpow hμ_slit α t).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero μ)
  obtain ⟨R₀, hR₀_ana, hR₀_eq⟩ := hG_ana.exists_eventuallyEq_sum_add_pow_mul k
  let R : ℂ → ℂ := fun ζ ↦ R₀ (ζ - μ)
  have hF_tay : ∀ᶠ ζ in 𝓝 μ, F ζ = ∑ j ∈ Finset.range k,
      ((ζ - μ) ^ j / (j.factorial : ℂ)) * iteratedDeriv j F μ + (ζ - μ) ^ k * R ζ := by
    filter_upwards [(by simpa using (continuous_sub_right μ).tendsto μ :
      Tendsto (fun ζ : ℂ ↦ ζ - μ) (𝓝 μ) (𝓝 0)).eventually hR₀_eq] with ζ hζ
    have hderiv (j : ℕ) : iteratedDeriv j G 0 = iteratedDeriv j F μ := by
      change iteratedDeriv j (fun w ↦ F (μ + w)) 0 = _
      rw [iteratedDeriv_comp_const_add j F μ]; dsimp only; rw [add_zero]
    simpa [G, R, smul_eq_mul, hderiv] using hζ
  obtain ⟨r_tay, hr_tay, hball_tay⟩ := Metric.eventually_nhds_iff_ball.mp hF_tay
  obtain ⟨r_R, hr_R, hball_R⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hR₀_ana.comp_of_eq (analyticAt_id.sub analyticAt_const)
      (sub_self μ)).eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
  obtain ⟨r_exp, hr_exp, hball_exp⟩ := isUnit_one_sub_exp_smul_of_ball hBc hμ hu₀
  have hmem_slit : ∀ᶠ u in 𝓝 u₀, Complex.exp u ∈ Complex.slitPlane :=
    Complex.continuous_exp.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds
      (by rwa [show Complex.exp u₀ = μ⁻¹ by rw [← hu₀, ← Complex.exp_neg, neg_neg]]))
  have hmem_tay : ∀ᶠ u in 𝓝 u₀, Complex.exp (-u) ∈ Metric.ball μ (min r_tay r_R) :=
    ((Complex.continuous_exp.comp continuous_neg).continuousAt (x := u₀)).preimage_mem_nhds
      (by simpa [Function.comp_apply, hu₀] using Metric.ball_mem_nhds μ (lt_min hr_tay hr_R))
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp (hmem_slit.and hmem_tay)
  refine ⟨min (min ρ₀ (min r_exp (Real.pi / 2))) (Real.pi / 2), by positivity,
    fun ρ hρpos hρlt ↦ ?_⟩
  let Γ := circleCycle u₀ ρ
  obtain ⟨hΓ_in, hΓ_null⟩ := circleCycle_isIn_sdiff_and_nullHomologous hρpos
    (Metric.closedBall_subset_ball (hρlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have hΓ_ball : Γ.IsIn (Metric.ball u₀ ρ₀) :=
    Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hΓ_in).trans Set.sdiff_subset)
  have hunit_tr : ∀ u ∈ Γ.trace, Complex.exp (-u) ≠ μ ∧ IsUnit (1 - Complex.exp u • B) :=
    fun u hu ↦ hball_exp u (circleCycle_mem_ball_sdiff hρpos
      (hρlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) u hu)
  have hnilp := nilpotent_sub_smul_pointRieszProjection hBc hμ.1 hμ.2
  let N : H →L[ℂ] H := B - μ • (1 : H →L[ℂ] H)
  have hexpNeg_cont : Continuous (fun u : ℂ ↦ Complex.exp (-u)) :=
    Complex.continuous_exp.comp continuous_neg
  have hexpNeg_diff : Differentiable ℂ (fun u : ℂ ↦ Complex.exp (-u)) :=
    Complex.differentiable_exp.comp differentiable_neg
  have hF_cont : ContinuousOn (fun u ↦ F (Complex.exp (-u))) Γ.trace := fun u hu ↦
    ((analyticAt_exp_neg_inv_cpow (by simpa [Complex.exp_neg] using
      (hball₀ u ((Cycle.isIn_iff.mp hΓ_in) hu).1).1) α t).continuousAt.comp
        hexpNeg_cont.continuousAt).continuousWithinAt
  have hcont_m : ∀ m ∈ Finset.range k, ContinuousOn
      (fun u ↦ (F (Complex.exp (-u)) * Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1)) •
        ((N ^ m) (P f))) Γ.trace := fun m _ ↦
    ((hF_cont.mul hexpNeg_cont.continuousOn).div
      ((hexpNeg_cont.sub continuous_const).pow (m + 1)).continuousOn
      fun u hu ↦ pow_ne_zero _ (sub_ne_zero.mpr (hunit_tr u hu).1)).smul continuousOn_const
  have hcongr : Cycle.integral
      (fun u ↦ Complex.exp u • resolventKernel B α t (P f) (Complex.exp u)) Γ =
      Cycle.integral (fun u ↦ F (Complex.exp (-u)) • (-P f)) Γ +
        ∑ m ∈ Finset.range k, (Cycle.integral (fun u ↦ F (Complex.exp (-u)) *
          Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1)) Γ) • ((N ^ m) (P f)) := by
    have h1 : Cycle.integral
        (fun u ↦ Complex.exp u • resolventKernel B α t (P f) (Complex.exp u)) Γ =
        Cycle.integral (fun u ↦ F (Complex.exp (-u)) • (-P f) +
          ∑ m ∈ Finset.range k, (F (Complex.exp (-u)) * Complex.exp (-u) /
            (Complex.exp (-u) - μ) ^ (m + 1)) • ((N ^ m) (P f))) Γ := by
      refine Cycle.integral_congr fun u hu ↦ ?_
      rw [resolventKernel_def, smul_comm, hnilp.2 u f (hunit_tr u hu).1 (hunit_tr u hu).2,
        smul_add, Finset.smul_sum, show Complex.exp (-(Complex.exp u ^ (α : ℂ)) * (t : ℂ)) =
          F (Complex.exp (-u)) from by simp [F, Complex.exp_neg]]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [smul_smul, mul_div_assoc']
    have hcont_P : ContinuousOn (fun u ↦ F (Complex.exp (-u)) • (-P f)) Γ.trace :=
      hF_cont.smul continuousOn_const
    rw [h1, Cycle.integral_add hcont_P (continuousOn_sum_finset _ hcont_m),
      cycleIntegral_sum _ hcont_m]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ Cycle.integral_smul_const _ _ Γ
  have hP_zero : Cycle.integral (fun u ↦ F (Complex.exp (-u)) • (-P f)) Γ = 0 :=
    Cycle.homologyCauchyTheorem Metric.isOpen_ball hΓ_ball (DifferentiableOn.smul
      (fun u hu ↦ ((analyticAt_exp_neg_inv_cpow (by simpa [Complex.exp_neg] using
        (hball₀ u hu).1) α t).differentiableAt.comp u (hexpNeg_diff u)).differentiableWithinAt)
      (differentiableOn_const _)) hΓ_null
  have hm_eval : ∀ m ∈ Finset.range k, Cycle.integral (fun u ↦ F (Complex.exp (-u)) *
      Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1)) Γ =
      -(2 * (Real.pi : ℂ) * Complex.I) * (iteratedDeriv m F μ / (m.factorial : ℂ)) := by
    intro m hm; have hm_lt : m < k := Finset.mem_range.mp hm
    let q (j : ℕ) (u : ℂ) : ℂ := (iteratedDeriv j F μ / (j.factorial : ℂ)) *
      ((Complex.exp (-u) - μ) ^ j * Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1))
    have hsplit_m : Cycle.integral
        (fun u ↦ F (Complex.exp (-u)) * Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1)) Γ =
        Cycle.integral (fun u ↦ ((Complex.exp (-u) - μ) ^ (k - 1 - m) * Complex.exp (-u) *
          R (Complex.exp (-u))) + ∑ j ∈ Finset.range k, q j u) Γ := by
      refine Cycle.integral_congr fun u hu ↦ ?_; dsimp only [q]
      have hne : Complex.exp (-u) - μ ≠ 0 := sub_ne_zero.mpr (hunit_tr u hu).1
      have hF_u := hball_tay (Complex.exp (-u)) (Metric.mem_ball.mpr <| (Metric.mem_ball.mp
        (hball₀ u ((Cycle.isIn_iff.mp hΓ_in) hu).1).2).trans_le (min_le_left _ _))
      have hpow : (Complex.exp (-u) - μ) ^ k / (Complex.exp (-u) - μ) ^ (m + 1) =
          (Complex.exp (-u) - μ) ^ (k - 1 - m) := by
        rw [div_eq_iff (pow_ne_zero _ hne), ← pow_add]; congr 1; omega
      rw [hF_u, add_mul, add_div, Finset.sum_mul, Finset.sum_div, add_comm]; congr 1
      · calc (Complex.exp (-u) - μ) ^ k * R (Complex.exp (-u)) * Complex.exp (-u) /
              (Complex.exp (-u) - μ) ^ (m + 1)
            = ((Complex.exp (-u) - μ) ^ k / (Complex.exp (-u) - μ) ^ (m + 1)) *
                Complex.exp (-u) * R (Complex.exp (-u)) := by ring
          _ = _ := by rw [hpow]
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrem_diff : DifferentiableOn ℂ (fun u ↦ (Complex.exp (-u) - μ) ^ (k - 1 - m) *
        Complex.exp (-u) * R (Complex.exp (-u))) (Metric.ball u₀ ρ₀) := fun u hu ↦ by
      have hexp := hexpNeg_diff.differentiableAt (x := u)
      have hRu := hball_R (Complex.exp (-u)) (Metric.mem_ball.mpr <|
        (Metric.mem_ball.mp (hball₀ u hu).2).trans_le (min_le_right _ _))
      exact ((((hexp.sub_const μ).pow _).mul hexp).mul (hRu.comp u hexp)).differentiableWithinAt
    have hj_cont : ∀ j ∈ Finset.range k, ContinuousOn (q j) Γ.trace := fun j _ ↦
      continuousOn_const.mul (((((hexpNeg_cont.sub continuous_const).pow j).mul
        hexpNeg_cont).continuousOn).div
        ((hexpNeg_cont.sub continuous_const).pow (m + 1)).continuousOn
        fun u hu ↦ pow_ne_zero _ (sub_ne_zero.mpr (hunit_tr u hu).1))
    rw [hsplit_m, Cycle.integral_add (hrem_diff.continuousOn.mono (Cycle.isIn_iff.mp hΓ_ball))
      (continuousOn_sum_finset _ hj_cont),
      Cycle.homologyCauchyTheorem Metric.isOpen_ball hΓ_ball hrem_diff hΓ_null,
      zero_add, cycleIntegral_sum _ hj_cont]
    have hj_eval : ∀ j ∈ Finset.range k, Cycle.integral (q j) Γ =
        if j = m then -(2 * (Real.pi : ℂ) * Complex.I) * (iteratedDeriv m F μ / (m.factorial : ℂ))
        else 0 := fun j _ ↦ by
      rw [show q j = fun u ↦ (iteratedDeriv j F μ / (j.factorial : ℂ)) •
          ((Complex.exp (-u) - μ) ^ j * Complex.exp (-u) / (Complex.exp (-u) - μ) ^ (m + 1))
          from rfl, Cycle.integral_smul, circleIntegral_sub_pow_mul_exp_neg hρpos
          (hρlt.trans_le (min_le_right _ _)) hu₀ hμ.2 (fun u hu ↦ (hunit_tr u hu).1)]
      split_ifs with hjm <;> simp [hjm, mul_comm]
    rw [Finset.sum_congr rfl hj_eval, Finset.sum_ite_eq' (Finset.range k) m]; simp [hm]
  rw [hcongr, hP_zero, zero_add, Finset.smul_sum, eigenvalueResidueTerm_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [hm_eval m hm, smul_smul]; congr 1
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [lidskiiPolyH_def, inv_inv]
  have hexp1 : Complex.exp (-((μ⁻¹) ^ (α : ℂ)) * (t : ℂ)) *
      Complex.exp ((μ⁻¹) ^ (α : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  calc -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (-(2 * (Real.pi : ℂ) * Complex.I) * (iteratedDeriv m F μ / (m.factorial : ℂ)))
      = 1 * (iteratedDeriv m F μ / (m.factorial : ℂ)) := by field_simp [hpi]
    _ = Complex.exp (-((μ⁻¹) ^ (α : ℂ)) * (t : ℂ)) *
        (Complex.exp ((μ⁻¹) ^ (α : ℂ) * (t : ℂ)) / (m.factorial : ℂ) * iteratedDeriv m F μ) := by
      rw [← hexp1]; ring

/-- Exact evaluation of the root-subspace residue `eigenvalueResidueTerm` as a small-circle
logarithmic pullback integral around `u₀` with `exp (-u₀) = μ`. -/
theorem eigenvalueResidueTerm_eq_circleIntegral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {μ u₀ : ℂ} (hμ : μ ∈ spectrum ℂ B \ {0}) (hμ_slit : μ⁻¹ ∈ Complex.slitPlane)
    (hu₀ : Complex.exp (-u₀) = μ) (α t : ℝ) (f : H) :
    ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun u ↦ Complex.exp u • resolventKernel B α t f (Complex.exp u))
          (circleCycle u₀ ρ) =
        eigenvalueResidueTerm B (fun z : ℂ ↦ z ^ (α : ℂ)) t μ f := by
  obtain ⟨ρ₀, hρ₀, hproj⟩ := eigenvalueResidueTerm_eq_circleIntegral_proj hBc hμ hμ_slit hu₀ α t f
  let r_out : ℝ := ‖μ‖ / 2; have hr_out_pos : 0 < r_out := half_pos (norm_pos_iff.mpr hμ.2)
  have hr_ess : B.essentialSpectralRadiusReal < r_out := by
    rw [B.essentialSpectralRadiusReal_of_isCompactOperator hBc]; exact hr_out_pos
  let S_out := (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).toFinset
  have hexp_u₀_eq : Complex.exp u₀ = μ⁻¹ := by rw [← hu₀, ← Complex.exp_neg, neg_neg]
  obtain ⟨r_exp, hr_exp, hball_exp⟩ := isUnit_one_sub_exp_smul_of_ball hBc hμ hu₀
  have hnhds : ∀ᶠ u in 𝓝 u₀, (Complex.exp u ∈ Complex.slitPlane ∧
      ‖Complex.exp u‖ < r_out⁻¹) ∧ ∀ ν ∈ S_out \ {μ}, Complex.exp (-u) ≠ ν := by
    have h1 : ∀ᶠ u in 𝓝 u₀, Complex.exp u ∈ Complex.slitPlane :=
      Complex.continuous_exp.continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (hexp_u₀_eq ▸ hμ_slit))
    have h2 : ∀ᶠ u in 𝓝 u₀, ‖Complex.exp u‖ < r_out⁻¹ :=
      (continuous_norm.comp Complex.continuous_exp).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds <| by
          change ‖Complex.exp u₀‖ < r_out⁻¹
          rw [hexp_u₀_eq, norm_inv, show r_out⁻¹ = 2 * ‖μ‖⁻¹ by simp [r_out, div_eq_mul_inv]]
          linarith [inv_pos.mpr (norm_pos_iff.mpr hμ.2)])
    have h3 : ∀ᶠ u in 𝓝 u₀, ∀ ν ∈ S_out \ {μ}, Complex.exp (-u) ≠ ν :=
      (Finset.eventually_all _).mpr fun ν hν ↦
        (Complex.continuous_exp.comp continuous_neg).continuousAt.preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds <| by
            change Complex.exp (-u₀) ∉ ({ν} : Set ℂ); rw [hu₀]
            exact fun h ↦ (Finset.mem_sdiff.mp hν).2 (Finset.mem_singleton.mpr h.symm))
    exact (h1.and h2).and h3
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  refine ⟨min ρ₀ (min ρ₁ (min r_exp (Real.pi / 2))), by positivity, fun ρ hρpos hρlt ↦ ?_⟩
  let Γ := circleCycle u₀ ρ
  obtain ⟨hΓ_in1, hΓ_null⟩ := circleCycle_isIn_sdiff_and_nullHomologous hρpos
    (Metric.closedBall_subset_ball (hρlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hΓ_ball : Γ.IsIn (Metric.ball u₀ ρ₁) :=
    Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hΓ_in1).trans Set.sdiff_subset)
  have hsplit := integral_exp_smul_resolventKernel_split hBc hr_out_pos hr_ess
    (fun u hu ↦ (hball_exp u (circleCycle_mem_ball_sdiff hρpos
      (hρlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) u hu)).2)
    Metric.isOpen_ball hΓ_ball hΓ_null (fun u hu ↦ (hball₁ u hu).1.1)
    (fun u hu ↦ (hball₁ u hu).1.2) (Finset.singleton_subset_iff.mpr
      ((B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).mem_toFinset.mpr
        ⟨hμ.1, by dsimp [r_out]; linarith [norm_pos_iff.mpr hμ.2]⟩))
    (fun ν hν ↦ ⟨Metric.ball u₀ ρ₁, Metric.isOpen_ball, hΓ_ball, hΓ_null,
      fun u hu ↦ (hball₁ u hu).1.1, fun u hu ↦ (hball₁ u hu).2 ν hν⟩) α t f
  rw [Finset.sum_singleton] at hsplit; rw [hsplit]
  exact hproj ρ hρpos (hρlt.trans_le (min_le_left _ _))

/-- Exact evaluation of a contour pullback integral around a finite spectral subset `S` inside a
horizontal strip `{u : ℂ | |u.im| < π/2}` as the sum of `eigenvalueResidueTerm` over `μ ∈ S`. -/
theorem sum_eigenvalueResidueTerm_eq_cycleIntegral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {Γ : Cycle} {U_rect U_ker : Set ℂ} {r_bound : ℝ} (hr_pos : 0 < r_bound)
    (hU_rect : IsOpen U_rect) (hΓ_null : Γ.IsNullHomologous U_rect)
    (hU_rect_im : ∀ u ∈ U_rect, |u.im| < Real.pi / 2)
    (hU_ker : IsOpen U_ker) (hΓ_ker_in : Γ.IsIn U_ker) (hΓ_ker_null : Γ.IsNullHomologous U_ker)
    (hU_ker_im : ∀ u ∈ U_ker, |u.im| < Real.pi / 2)
    (hU_ker_norm : ∀ u ∈ U_ker, ‖Complex.exp u‖ < r_bound)
    (hΓ_unit : ∀ u ∈ Γ.trace, IsUnit (1 - Complex.exp u • B))
    {S : Finset ℂ} (hS_spec : ∀ μ ∈ S, μ ∈ spectrum ℂ B ∧ μ ≠ 0 ∧ r_bound⁻¹ < ‖μ‖)
    (hrest_zero : ∀ ν ∈ spectrum ℂ B, r_bound⁻¹ < ‖ν‖ → ν ∉ S →
      ∃ U_ν : Set ℂ, IsOpen U_ν ∧ Γ.IsIn U_ν ∧ Γ.IsNullHomologous U_ν ∧
        (∀ u ∈ U_ν, |u.im| < Real.pi / 2) ∧ (∀ u ∈ U_ν, Complex.exp (-u) ≠ ν))
    (hS_win : ∀ μ ∈ S, ∃ u₀ ∈ U_rect, Complex.exp (-u₀) = μ ∧ Γ.IsIn (U_rect \ {u₀}) ∧
      Γ.windingNumber u₀ = 1)
    (α t : ℝ) (f : H) :
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun u ↦ Complex.exp u • resolventKernel B α t f (Complex.exp u)) Γ =
      ∑ μ ∈ S, eigenvalueResidueTerm B (fun z : ℂ ↦ z ^ (α : ℂ)) t μ f := by
  let r_out : ℝ := r_bound⁻¹
  have hr_out_pos : 0 < r_out := inv_pos.mpr hr_pos
  have hr_ess : B.essentialSpectralRadiusReal < r_out := by
    rw [B.essentialSpectralRadiusReal_of_isCompactOperator hBc]; exact hr_out_pos
  have hS_sub : S ⊆ (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).toFinset :=
    fun μ hμ ↦ (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).mem_toFinset.mpr
      ⟨(hS_spec μ hμ).1, (hS_spec μ hμ).2.2⟩
  have hrest_split : ∀ ν ∈ (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).toFinset \ S,
      ∃ U_ν : Set ℂ, IsOpen U_ν ∧ Γ.IsIn U_ν ∧ Γ.IsNullHomologous U_ν ∧
        (∀ u ∈ U_ν, Complex.exp u ∈ Complex.slitPlane) ∧ (∀ u ∈ U_ν, Complex.exp (-u) ≠ ν) := by
    intro ν hν
    have hν_mem := (B.finite_spectrum_inter_gt_essentialSpectralRadius hr_ess).mem_toFinset.mp
      (Finset.mem_sdiff.mp hν).1
    obtain ⟨U_ν, hU_ν, hΓ_ν_in, hΓ_ν_null, hν_im, hν_ne⟩ :=
      hrest_zero ν hν_mem.1 hν_mem.2 (Finset.mem_sdiff.mp hν).2
    exact ⟨U_ν, hU_ν, hΓ_ν_in, hΓ_ν_null,
      fun u hu ↦ (exp_mem_slitPlane_of_abs_im_lt (hν_im u hu)).2, hν_ne⟩
  have hsplit := integral_exp_smul_resolventKernel_split hBc hr_out_pos hr_ess hΓ_unit
    hU_ker hΓ_ker_in hΓ_ker_null (fun u hu ↦ (exp_mem_slitPlane_of_abs_im_lt (hU_ker_im u hu)).2)
    (fun u hu ↦ by simpa [r_out] using hU_ker_norm u hu) hS_sub hrest_split α t f
  rw [hsplit, Finset.smul_sum]; refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  obtain ⟨hspec, hne, _⟩ := hS_spec μ hμ
  obtain ⟨u₀, hu₀_U, hu₀, hΓ_sdiff, hwin⟩ := hS_win μ hμ
  have hu₀_im : |u₀.im| < Real.pi / 2 := hU_rect_im u₀ hu₀_U
  have hμ_slit : μ⁻¹ ∈ Complex.slitPlane := by
    rw [show μ⁻¹ = Complex.exp u₀ by rw [← hu₀, ← Complex.exp_neg, neg_neg]]
    exact (exp_mem_slitPlane_of_abs_im_lt hu₀_im).2
  obtain ⟨r_exp, hr_exp, hball_exp⟩ := isUnit_one_sub_exp_smul_of_ball hBc ⟨hspec, hne⟩ hu₀
  obtain ⟨ρ₀, hρ₀, hproj⟩ :=
    eigenvalueResidueTerm_eq_circleIntegral_proj hBc ⟨hspec, hne⟩ hμ_slit hu₀ α t f
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU_rect u₀ hu₀_U
  let ρ : ℝ := min (ρ₀ / 2) (min (r_U / 2) (min r_exp (Real.pi / 2) / 2))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_exp : ρ < min r_exp (Real.pi / 2) := ((min_le_right _ _).trans
    (min_le_right _ _)).trans_lt (half_lt_self (lt_min hr_exp (by positivity)))
  let Γ_c := circleCycle u₀ ρ
  obtain ⟨hΓc_in, hΓc_null⟩ := circleCycle_isIn_sdiff_and_nullHomologous hρ_pos (U := U_rect)
    ((Metric.closedBall_subset_ball
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_U))).trans hball_U)
  have heq_pt := Cycle.integral_eq_of_windingNumber_eq hU_rect isClosed_singleton
    (differentiableOn_pointKernelTerm B α t μ f
      (fun u hu ↦ (exp_mem_slitPlane_of_abs_im_lt (hU_rect_im u hu.1)).2)
      (fun u hu ↦ exp_neg_ne_of_abs_im_lt (hU_rect_im u hu.1) hu₀_im hu₀ hu.2))
    hΓ_sdiff hΓc_in hΓ_null hΓc_null (by
      rintro z rfl
      rw [hwin, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hρ_pos)])
  have hc1 := Cycle.integral_congr (C := Γ) fun u hu ↦
    resolventKernel_pointRieszProjection_eq hBc ⟨hspec, hne⟩
      (exp_neg_ne_of_abs_im_lt (hU_rect_im u ((Cycle.isIn_iff.mp hΓ_sdiff) hu).1) hu₀_im hu₀
        ((Cycle.isIn_iff.mp hΓ_sdiff) hu).2) (hΓ_unit u hu) α t f
  have hc2 := Cycle.integral_congr (C := Γ_c) fun u hu ↦
    have huB := hball_exp u (circleCycle_mem_ball_sdiff hρ_pos hρ_exp u hu)
    resolventKernel_pointRieszProjection_eq hBc ⟨hspec, hne⟩ huB.1 huB.2 α t f
  rw [hc1, heq_pt, ← hc2]; exact hproj ρ hρ_pos ((min_le_left _ _).trans_lt (half_lt_self hρ₀))

end

end Papers.arxiv_2303_11627
