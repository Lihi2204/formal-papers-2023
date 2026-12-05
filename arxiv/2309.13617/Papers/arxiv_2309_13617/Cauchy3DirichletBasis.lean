module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import PaperLib.Analysis.PorousMedium.SineBasis1D

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 1D Dirichlet Spectral Basis and Inverse Square-Root Laplacian on `(0, L)` (`2309.13617`)

Formalizes the `L²(0, L)`-orthonormal Dirichlet sine basis `dirSineL` / `dirSineL_L2`, Neumann
cosine basis `dirCosL` / `dirCosL_L2`, eigenvalues `dirEigVal L k = ((k + 1) π / L)²`,
integration by parts `integral_deriv_mul_dirCosL`, spectral completeness
`eqOn_zero_of_forall_integral_mul_dirSineL_eq_zero`, and the bounded inverse square-root
Laplacian `invSqrtNegLapXIntervalCLM : IntervalL2 L →L[ℝ] IntervalL2 L`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Real Topology

/-- `k`-th 1D Dirichlet Laplacian eigenvalue `((k + 1) π / L)²` on `(0, L)`. -/
def dirEigVal (L : ℝ) (k : ℕ) : ℝ := (((k : ℝ) + 1) * Real.pi / L) ^ 2

theorem dirEigVal_def (L : ℝ) (k : ℕ) :
    dirEigVal L k = (((k : ℝ) + 1) * Real.pi / L) ^ 2 := by
  rfl

theorem dirEigVal_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < dirEigVal L k := by
  rw [dirEigVal_def]; positivity

theorem sqrt_dirEigVal {L : ℝ} (hL : 0 < L) (k : ℕ) :
    √(dirEigVal L k) = ((k : ℝ) + 1) * Real.pi / L := by
  rw [dirEigVal_def, Real.sqrt_sq (by positivity)]

private lemma sineFreq_half_eq {L : ℝ} (k : ℕ) :
    PorousMedium.sineFreq (L / 2) k = ((k : ℝ) + 1) * Real.pi / L := by
  rw [PorousMedium.sineFreq_def]; ring

/-- `L²(0, L)`-normalized Dirichlet sine eigenfunction `√(2 / L) sin((k + 1) π x / L)`. -/
def dirSineL (L : ℝ) (k : ℕ) (x : ℝ) : ℝ := PorousMedium.sineBasis (L / 2) k (x - L / 2)

theorem dirSineL_def (L : ℝ) (k : ℕ) (x : ℝ) :
    dirSineL L k x = PorousMedium.sineBasis (L / 2) k (x - L / 2) := by
  rfl

/-- `L²(0, L)`-normalized Neumann cosine mode `√(2 / L) cos((k + 1) π x / L)`. -/
def dirCosL (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * Real.cos (((k : ℝ) + 1) * Real.pi / L * x)

theorem dirCosL_def (L : ℝ) (k : ℕ) (x : ℝ) :
    dirCosL L k x = √(2 / L) * Real.cos (((k : ℝ) + 1) * Real.pi / L * x) := by
  rfl

theorem dirSineL_eq_sin {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    dirSineL L k x = √(2 / L) * Real.sin (((k : ℝ) + 1) * Real.pi / L * x) := by
  rw [dirSineL_def, PorousMedium.sineBasis_def, sineFreq_half_eq, sub_add_cancel,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hL.le]
  field_simp [(Real.sqrt_pos.mpr hL).ne']

theorem continuous_dirSineL (L : ℝ) (k : ℕ) : Continuous (dirSineL L k) := by
  have heq : dirSineL L k = fun x ↦ PorousMedium.sineBasis (L / 2) k (x - L / 2) :=
    funext (dirSineL_def L k)
  rw [heq]
  exact (PorousMedium.continuous_sineBasis (L / 2) k).comp (continuous_id.sub continuous_const)

theorem continuous_dirCosL (L : ℝ) (k : ℕ) : Continuous (dirCosL L k) := by
  have heq : dirCosL L k = fun x ↦ √(2 / L) * Real.cos (((k : ℝ) + 1) * Real.pi / L * x) :=
    funext (dirCosL_def L k)
  rw [heq]
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma hasDerivAt_dirCosL {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    HasDerivAt (dirCosL L k) (-√(dirEigVal L k) * dirSineL L k x) x := by
  have heq : dirCosL L k = fun t ↦ √(2 / L) * Real.cos (((k : ℝ) + 1) * Real.pi / L * t) :=
    funext (dirCosL_def L k)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi / L * t)
      (((k : ℝ) + 1) * Real.pi / L) x := by
    have hmul := (hasDerivAt_id x).const_mul (((k : ℝ) + 1) * Real.pi / L)
    refine (hmul.congr_deriv (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    rfl
  have h2 := ((Real.hasDerivAt_cos _).comp x h1).const_mul (√(2 / L))
  refine h2.congr_deriv ?_
  rw [sqrt_dirEigVal hL, dirSineL_eq_sin hL]; ring

theorem integral_dirSineL_mul_dirSineL {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ x in (0 : ℝ)..L, dirSineL L j x * dirSineL L k x = if j = k then 1 else 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun t ↦ PorousMedium.sineBasis (L / 2) j t * PorousMedium.sineBasis (L / 2) k t) (L / 2)
    (a := 0) (b := L)
  rw [zero_sub, show L - L / 2 = L / 2 by ring] at hcomp
  simpa only [dirSineL_def] using
    hcomp.trans (PorousMedium.integral_sineBasis_mul_sineBasis (half_pos hL) j k)

theorem integral_dirCosL_mul_dirCosL {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ x in (0 : ℝ)..L, dirCosL L j x * dirCosL L k x = if j = k then 1 else 0 := by
  have hder : ∀ m x, deriv (PorousMedium.sineBasis (L / 2) m) (x - L / 2) =
      PorousMedium.sineFreq (L / 2) m * dirCosL L m x := fun m x ↦ by
    rw [PorousMedium.deriv_sineBasis, sub_add_cancel, dirCosL_def, sineFreq_half_eq,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hL.le]
    field_simp [(Real.sqrt_pos.mpr hL).ne']
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun t ↦ deriv (PorousMedium.sineBasis (L / 2) j) t *
      deriv (PorousMedium.sineBasis (L / 2) k) t) (L / 2) (a := 0) (b := L)
  rw [zero_sub, show L - L / 2 = L / 2 by ring,
    PorousMedium.integral_deriv_sineBasis_mul_deriv_sineBasis (half_pos hL) j k] at hcomp
  have hmul : PorousMedium.sineFreq (L / 2) j * PorousMedium.sineFreq (L / 2) k *
      ∫ x in (0 : ℝ)..L, dirCosL L j x * dirCosL L k x =
      if j = k then (PorousMedium.sineFreq (L / 2) j) ^ 2 else 0 := by
    rw [← intervalIntegral.integral_const_mul, ← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hder j x, hder k x]; ring
  have hj := (PorousMedium.sineFreq_pos (half_pos hL) j).ne'
  have hk := (PorousMedium.sineFreq_pos (half_pos hL) k).ne'
  split_ifs at hmul ⊢ with hjk
  · subst hjk
    have hsq : PorousMedium.sineFreq (L / 2) j * PorousMedium.sineFreq (L / 2) j ≠ 0 :=
      mul_ne_zero hj hj
    exact mul_left_cancel₀ hsq (by simpa only [sq, mul_one] using hmul)
  · exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hj hk)

private lemma memLp_cont_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) :=
  hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Dirichlet sine basis element as a vector in `IntervalL2 L`. -/
def dirSineL_L2 {L : ℝ} (_hL : 0 < L) (k : ℕ) : IntervalL2 L :=
  (memLp_cont_Ioo (continuous_dirSineL L k).continuousOn).toLp _

/-- Neumann cosine mode as a vector in `IntervalL2 L`. -/
def dirCosL_L2 {L : ℝ} (_hL : 0 < L) (k : ℕ) : IntervalL2 L :=
  (memLp_cont_Ioo (continuous_dirCosL L k).continuousOn).toLp _

theorem dirSineL_L2_ae_eq {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (dirSineL_L2 hL k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] dirSineL L k :=
  (memLp_cont_Ioo (continuous_dirSineL L k).continuousOn).coeFn_toLp

theorem dirCosL_L2_ae_eq {L : ℝ} (hL : 0 < L) (k : ℕ) :
    (dirCosL_L2 hL k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] dirCosL L k :=
  (memLp_cont_Ioo (continuous_dirCosL L k).continuousOn).coeFn_toLp

private lemma inner_cont_toLp_eq_intervalIntegral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (g : IntervalL2 L) :
    inner ℝ ((memLp_cont_Ioo hf).toLp f) g = ∫ x in (0 : ℝ)..L, g x * f x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cont_Ioo hf).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

theorem dirSineL_intervalL2 {L : ℝ} (hL : 0 < L) : Orthonormal ℝ (dirSineL_L2 hL) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [dirSineL_L2, inner_cont_toLp_eq_intervalIntegral hL (continuous_dirSineL L j).continuousOn]
  have hcongr : ∫ x in (0 : ℝ)..L, (dirSineL_L2 hL k : ℝ → ℝ) x * dirSineL L j x =
      ∫ x in (0 : ℝ)..L, dirSineL L j x * dirSineL L k x := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [dirSineL_L2_ae_eq hL k] with x hx
    rw [hx, mul_comm]
  exact hcongr.trans (integral_dirSineL_mul_dirSineL hL j k)

theorem dirCosL_intervalL2 {L : ℝ} (hL : 0 < L) : Orthonormal ℝ (dirCosL_L2 hL) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [dirCosL_L2, inner_cont_toLp_eq_intervalIntegral hL (continuous_dirCosL L j).continuousOn]
  have hcongr : ∫ x in (0 : ℝ)..L, (dirCosL_L2 hL k : ℝ → ℝ) x * dirCosL L j x =
      ∫ x in (0 : ℝ)..L, dirCosL L j x * dirCosL L k x := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [dirCosL_L2_ae_eq hL k] with x hx
    rw [hx, mul_comm]
  exact hcongr.trans (integral_dirCosL_mul_dirCosL hL j k)

/-- Integration by parts for a `C¹` function vanishing at `0` and `L` against `dirCosL`. -/
theorem integral_deriv_mul_dirCosL {L : ℝ} (hL : 0 < L) (k : ℕ) {U : ℝ → ℝ}
    (hU : ∀ x ∈ uIcc 0 L, HasDerivAt U (deriv U x) x)
    (hU'_cont : ContinuousOn (deriv U) (uIcc 0 L)) (h0 : U 0 = 0) (hL_val : U L = 0) :
    ∫ x in (0 : ℝ)..L, deriv U x * dirCosL L k x =
      √(dirEigVal L k) * ∫ x in (0 : ℝ)..L, U x * dirSineL L k x := by
  have hU_cont : ContinuousOn U (uIcc 0 L) := fun x hx ↦
    (hU x hx).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun x ↦ deriv U x * dirCosL L k x) volume 0 L :=
    (hU'_cont.mul (continuous_dirCosL L k).continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x ↦ U x * (-√(dirEigVal L k) * dirSineL L k x)) volume 0 L :=
    (hU_cont.mul (continuousOn_const.mul (continuous_dirSineL L k).continuousOn)).intervalIntegrable
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hU
    (fun x _ ↦ hasDerivAt_dirCosL hL k x) hU'_cont.intervalIntegrable
    ((continuous_const.mul (continuous_dirSineL L k)).intervalIntegrable _ _)
  rw [hL_val, h0, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hint1 hint2] at hibp
  have hneg : -(∫ x in (0 : ℝ)..L, U x * (-√(dirEigVal L k) * dirSineL L k x)) =
      √(dirEigVal L k) * ∫ x in (0 : ℝ)..L, U x * dirSineL L k x := by
    have heq : (fun x ↦ U x * (-√(dirEigVal L k) * dirSineL L k x)) =
        fun x ↦ (-√(dirEigVal L k)) * (U x * dirSineL L k x) := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul]; ring
  exact (eq_neg_of_add_eq_zero_left hibp).trans hneg

/-- Spectral completeness on `[0, L]`: a continuous function orthogonal to all Dirichlet sine
modes vanishes identically on `[0, L]`. -/
theorem eqOn_zero_of_forall_integral_mul_dirSineL_eq_zero {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L))
    (horth : ∀ k : ℕ, ∫ x in (0 : ℝ)..L, g x * dirSineL L k x = 0) :
    EqOn g 0 (Icc 0 L) := by
  let gShift : ℝ → ℝ := fun t ↦ g (t + L / 2)
  have hgShift_cont : ContinuousOn gShift (Icc (-(L / 2)) (L / 2)) :=
    hg.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgShift_mem : MemLp gShift 2 (volume.restrict (Ioc (-(L / 2)) (L / 2))) :=
    hgShift_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hparseval := PorousMedium.hasSum_sq_integral_mul_sineBasis (half_pos hL) hgShift_mem
  have hterms : (fun k : ℕ ↦ (∫ t in (-(L / 2))..(L / 2),
      gShift t * PorousMedium.sineBasis (L / 2) k t) ^ 2) = fun _ ↦ 0 := by
    ext k
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun t ↦ gShift t * PorousMedium.sineBasis (L / 2) k t) (L / 2) (a := 0) (b := L)
    rw [zero_sub, show L - L / 2 = L / 2 by ring] at hcomp
    have h0 : ∫ t in (-(L / 2))..(L / 2), gShift t * PorousMedium.sineBasis (L / 2) k t = 0 := by
      rw [← hcomp]
      simpa only [gShift, sub_add_cancel, dirSineL_def] using horth k
    rw [h0, zero_pow two_ne_zero]
  rw [hterms] at hparseval
  have hint0 : ∫ t in (-(L / 2))..(L / 2), gShift t ^ 2 = 0 :=
    hparseval.unique hasSum_zero
  have hint_g : ∫ x in Ioo 0 L, g x ^ 2 = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_right (fun t ↦ gShift t ^ 2) (L / 2)
      (a := 0) (b := L)
    rw [zero_sub, show L - L / 2 = L / 2 by ring, hint0] at hcomp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    simpa only [gShift, sub_add_cancel] using hcomp
  have hg2_int : IntegrableOn (fun x ↦ g x ^ 2) (Ioo 0 L) :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hae : (fun x ↦ g x ^ 2) =ᵐ[volume.restrict (Ioo 0 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hg2_int).mp hint_g
  have hIoo : EqOn g 0 (Ioo 0 L) := fun x hx ↦ by
    have hsq : g x ^ 2 = (0 : ℝ) := MeasureTheory.Measure.eqOn_of_ae_eq (μ := (volume : Measure ℝ))
      hae ((hg.pow 2).mono Ioo_subset_Icc_self) continuousOn_const
      (by rw [(isOpen_Ioo (a := (0 : ℝ)) (b := L)).interior_eq]; exact subset_closure) hx
    exact sq_eq_zero_iff.mp hsq
  have hcl : closure (Ioo 0 L) = Icc 0 L := closure_Ioo hL.ne
  intro x hx
  have hmem : x ∈ closure (Ioo 0 L) := hcl.symm ▸ hx
  have hlim := (hg x hx).tendsto.mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hlim0 : Tendsto g (nhdsWithin x (Ioo 0 L)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hIoo hy).symm)
  have : (nhdsWithin x (Ioo 0 L)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique hlim hlim0

/-- Summability and Parseval norm-squared identity for pairwise orthogonal series in a Hilbert
space. -/
theorem summable_and_norm_sq_of_pairwise_orth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H}
    (horth : Pairwise fun i j ↦ inner ℝ (v i) (v j) = 0)
    (hsum_sq : Summable fun k ↦ ‖v k‖ ^ 2) :
    Summable v ∧ ‖∑' k, v k‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  have hsum : Summable v := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsum_sq) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht ↦ ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    rw [← TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (horth.set_pairwise t)] at h1
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp h1
  exact ⟨hsum, (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hsum.hasSum).tsum_eq.symm⟩

private lemma invSqrtNegLapX_summable_bound {L : ℝ} (hL : 0 < L) (g : IntervalL2 L) :
    Pairwise (fun i j : ℕ ↦
      inner ℝ (((1 / √(dirEigVal L i)) * inner ℝ (dirSineL_L2 hL i) g) • dirSineL_L2 hL i)
        (((1 / √(dirEigVal L j)) * inner ℝ (dirSineL_L2 hL j) g) • dirSineL_L2 hL j) = 0) ∧
    Summable (fun k ↦
      ‖((1 / √(dirEigVal L k)) * inner ℝ (dirSineL_L2 hL k) g) • dirSineL_L2 hL k‖ ^ 2) ∧
    ∑' k, ‖((1 / √(dirEigVal L k)) * inner ℝ (dirSineL_L2 hL k) g) • dirSineL_L2 hL k‖ ^ 2 ≤
      (L / Real.pi * ‖g‖) ^ 2 := by
  let φ := dirSineL_L2 hL
  have horth_φ := dirSineL_intervalL2 hL
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [inner_smul_left, inner_smul_right, horth_φ.2 hij, mul_zero, mul_zero]
  have hfin : ∀ s : Finset ℕ,
      ∑ k ∈ s, ‖((1 / √(dirEigVal L k)) * inner ℝ (φ k) g) • φ k‖ ^ 2 ≤
        (L / Real.pi * ‖g‖) ^ 2 := fun s ↦ by
    have hle : ∀ k, ‖((1 / √(dirEigVal L k)) * inner ℝ (φ k) g) • φ k‖ ^ 2 ≤
        (L / Real.pi) ^ 2 * ‖inner ℝ (φ k) g‖ ^ 2 := fun k ↦ by
      rw [norm_smul, horth_φ.1 k, mul_one, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / √(dirEigVal L k))]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mpr ?_
      rw [sqrt_dirEigVal hL, one_div, inv_div]
      exact div_le_div_of_nonneg_left hL.le Real.pi_pos
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.pi_pos])
    calc ∑ k ∈ s, ‖((1 / √(dirEigVal L k)) * inner ℝ (φ k) g) • φ k‖ ^ 2
        ≤ ∑ k ∈ s, (L / Real.pi) ^ 2 * ‖inner ℝ (φ k) g‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hle k
      _ = (L / Real.pi) ^ 2 * ∑ k ∈ s, ‖inner ℝ (φ k) g‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (L / Real.pi) ^ 2 * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (horth_φ.sum_inner_products_le g) (sq_nonneg _)
      _ = (L / Real.pi * ‖g‖) ^ 2 := by ring
  have hs : Summable fun k ↦ ‖((1 / √(dirEigVal L k)) * inner ℝ (φ k) g) • φ k‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Bounded inverse square-root Dirichlet Laplacian `(-Δ_x)^{-1/2}` on `IntervalL2 L`. -/
def invSqrtNegLapXIntervalCLM {L : ℝ} (hL : 0 < L) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∑' k,
        ((1 / √(dirEigVal L k)) * inner ℝ (dirSineL_L2 hL k) g) • dirSineL_L2 hL k
      map_add' := fun g₁ g₂ ↦ by
        have h1 := (summable_and_norm_sq_of_pairwise_orth
          (invSqrtNegLapX_summable_bound hL g₁).1 (invSqrtNegLapX_summable_bound hL g₁).2.1).1
        have h2 := (summable_and_norm_sq_of_pairwise_orth
          (invSqrtNegLapX_summable_bound hL g₂).1 (invSqrtNegLapX_summable_bound hL g₂).2.1).1
        rw [← h1.tsum_add h2]
        refine tsum_congr fun k ↦ ?_
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c g ↦ by
        dsimp only [RingHom.id_apply]
        have h1 := (summable_and_norm_sq_of_pairwise_orth
          (invSqrtNegLapX_summable_bound hL g).1 (invSqrtNegLapX_summable_bound hL g).2.1).1
        rw [← h1.tsum_const_smul c]
        refine tsum_congr fun k ↦ ?_
        rw [inner_smul_right, smul_smul]; congr 1; ring }
    (L / Real.pi)
    (fun g ↦ by
      have hsq := (summable_and_norm_sq_of_pairwise_orth
        (invSqrtNegLapX_summable_bound hL g).1 (invSqrtNegLapX_summable_bound hL g).2.1).2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (hsq.trans_le (invSqrtNegLapX_summable_bound hL g).2.2))

/-- Spectral multiplier identity for `invSqrtNegLapXIntervalCLM` against `dirSineL_L2`. -/
theorem inner_dirSineL_invSqrtNegLapXIntervalCLM {L : ℝ} (hL : 0 < L) (k : ℕ) (g : IntervalL2 L) :
    inner ℝ (dirSineL_L2 hL k) (invSqrtNegLapXIntervalCLM hL g) =
      (1 / √(dirEigVal L k)) * inner ℝ (dirSineL_L2 hL k) g := by
  let φ := dirSineL_L2 hL
  have horth_φ := dirSineL_intervalL2 hL
  have hsum : Summable fun j ↦ ((1 / √(dirEigVal L j)) * inner ℝ (φ j) g) • φ j :=
    (summable_and_norm_sq_of_pairwise_orth
      (invSqrtNegLapX_summable_bound hL g).1 (invSqrtNegLapX_summable_bound hL g).2.1).1
  have happ : invSqrtNegLapXIntervalCLM hL g =
      ∑' j, ((1 / √(dirEigVal L j)) * inner ℝ (φ j) g) • φ j := by
    rw [invSqrtNegLapXIntervalCLM]; rfl
  change inner ℝ (φ k) (invSqrtNegLapXIntervalCLM hL g) = _
  rw [happ, ← innerSL_apply_apply ℝ (φ k), (innerSL ℝ (φ k)).map_tsum hsum, tsum_eq_single k]
  · simp [φ, innerSL_apply_apply, horth_φ.1 k]
  · intro j hjk
    simp [φ, innerSL_apply_apply, horth_φ.2 hjk.symm]

end Papers.arxiv_2309_13617
