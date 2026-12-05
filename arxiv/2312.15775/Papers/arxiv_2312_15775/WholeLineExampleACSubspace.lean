module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import Papers.arxiv_2312_15775.WholeLineExampleAC

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Example 4.3: Spectral Subspace Decomposition and Absolute Continuity on `ℝ \ {±1}`

Formalization of the Lebesgue spectral decomposition of `example43Op` (`A(v, 0)` with
`v(x) = 2 i sign(x) e^{-|x|}`) from Example `4.3` (`paper_DN_en_05.tex` lines 874–899) of
`arXiv:2312.15775v1`:
* Pure absolute continuity of the spectral measure on `ℝ \ {-1, 1}` via uniform upper-half-plane
  resolvent bounds (`singleFreeResolventCLM`) and Stieltjes inversion.
* Absence of singular continuous spectrum (`singularContinuousSubspace = ⊥`).
* Exact pure-point subspace `span {ψ₁, ψ_{-1}}` and absolutely continuous subspace
  `(span {ψ₁, ψ_{-1}})ᗮ`.
* Non-vanishing of `P(V) P_ac` on every nonempty open `V ⊆ ℝ` (full support `ℝ` of the
  absolutely continuous part).

## Main declarations

* `Papers.«arxiv-2312.15775».isPurelyAbsolutelyContinuousOn_example43Op`
* `Papers.«arxiv-2312.15775».singularContinuousSubspace_example43Op`
* `Papers.«arxiv-2312.15775».purePointSubspace_example43Op`
* `Papers.«arxiv-2312.15775».absolutelyContinuousSubspace_example43Op`
* `Papers.«arxiv-2312.15775».proj_mul_acProjection_example43Op_ne_zero`

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 4,
  Example `4.3`, lines 874–899).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap Matrix

/-! ### Resolvent transform identity and uniform upper-half-plane bounds -/

section ResolventBounds

private lemma resolventTransform_diag_example43Op {z : ℂ} (hz : z.im ≠ 0) (ψ : L2Real) :
    resolventTransform ((example43Op.realSpectralPVM isSelfAdjoint_example43Op).diag ψ) z =
      ⟪ψ, singleFreeResolventCLM z example43Pot 0 ψ⟫_ℂ := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  have hint := P.integral_diag_eq_inner_integral (TauCeti.ProjValMeasure.resolventSymbol z hz) ψ
  have hsub : example43Op.subInv z = -example43Op.resolvent z :=
    LinearPMap.subInv_eq_neg_resolvent
      (isSelfAdjoint_example43Op.mem_resolventSet_of_im_ne_zero hz)
  have hsingle : example43Op.subInv z = singleFreeResolventCLM z example43Pot 0 := by
    rw [example43Op_def]
    exact singleMomentum_subInv_eq_singleFreeResolventCLM hz example43Pot (α := 0) (by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; norm_num)
  rw [← hsingle, hsub, neg_apply, inner_neg_right,
    LinearPMap.resolvent_eq_integral_realSpectralPVM isSelfAdjoint_example43Op hz, ← hint,
    ← MeasureTheory.integral_neg, resolventTransform_apply]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [TauCeti.ProjValMeasure.resolventSymbol_apply, resolvent, Ring.inverse_eq_inv', neg_inv]
  congr 1; rw [Complex.coe_algebraMap]; ring

private lemma norm_freeGreen_le_one (z : ℂ) (u : ℝ) : ‖freeGreen z u‖ ≤ 1 := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [freeGreen_apply_neg hneg]; split_ifs with hu
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp,
        show (-I * z * (u : ℂ)).re = z.im * u by simp]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le hu.le)
    · simp
  · simp [freeGreen_apply_im_eq_zero hzero]
  · rw [freeGreen_apply_pos hpos]; split_ifs with hu
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
        show (-I * z * (u : ℂ)).re = z.im * u by simp]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hpos.le hu.le)
    · simp

private lemma norm_inner_freeGreenLp_le (z : ℂ) {f : L2Real}
    (hf : Integrable (f : ℝ → ℂ) volume) :
    ‖⟪f, freeGreenLp z⟫_ℂ‖ ≤ ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ∧
      ‖⟪freeGreenLp z, f⟫_ℂ‖ ≤ ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ := by
  have h1 : ‖⟪freeGreenLp z, f⟫_ℂ‖ ≤ ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ := by
    rw [← integral_mul_star_eq_inner]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm ?_)
    filter_upwards [coeFn_freeGreenLp z] with x hx
    rw [hx, norm_mul, norm_star, mul_comm]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_freeGreen_le_one z x)
  refine ⟨?_, h1⟩
  rw [← inner_conj_symm, Complex.norm_conj]; exact h1

private lemma norm_inner_freeResolventCLM_le (z : ℂ) {f g : L2Real}
    (hf : Integrable (f : ℝ → ℂ) volume) (hg : Integrable (g : ℝ → ℂ) volume) :
    ‖⟪f, freeResolventCLM z g⟫_ℂ‖ ≤
      (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖) * (∫ y : ℝ, ‖(g : ℝ → ℂ) y‖) := by
  have hpt (x : ℝ) : ‖∫ y : ℝ, freeGreen z (x - y) * (g : ℝ → ℂ) y‖ ≤
      ∫ y : ℝ, ‖(g : ℝ → ℂ) y‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hg.norm (.of_forall fun y ↦ ?_))
    dsimp only; rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_freeGreen_le_one z (x - y))
  have hint_prod : Integrable (fun x : ℝ ↦
      (f : ℝ → ℂ) x * star (((freeResolventCLM z g : L2Real) : ℝ → ℂ) x)) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp (freeResolventCLM z g)).star
  rw [← inner_conj_symm, Complex.norm_conj, ← integral_mul_star_eq_inner]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc ∫ x : ℝ, ‖(f : ℝ → ℂ) x * star (((freeResolventCLM z g : L2Real) : ℝ → ℂ) x)‖
      ≤ ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ * (∫ y : ℝ, ‖(g : ℝ → ℂ) y‖) := by
          refine integral_mono_ae hint_prod.norm (hf.norm.mul_const _) ?_
          filter_upwards [freeResolventCLM_apply_ae z g] with x hx
          rw [hx, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (hpt x) (norm_nonneg _)
    _ = (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖) * (∫ y : ℝ, ‖(g : ℝ → ℂ) y‖) :=
          MeasureTheory.integral_mul_const _ _

private lemma integrable_example43Pot :
    Integrable (example43Pot : ℝ → ℂ) volume ∧ ∫ x : ℝ, ‖(example43Pot : ℝ → ℂ) x‖ = 4 := by
  have h := integrable_example43PotFun
  refine ⟨h.1.congr coeFn_example43Pot.symm, ?_⟩
  rw [integral_congr_ae (coeFn_example43Pot.mono fun x hx ↦ congrArg norm hx), h.2]

private lemma exists_pos_le_norm_sub_of_notMem_Icc {c d x₀ : ℝ} (hx₀ : x₀ ∉ Icc c d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc c d, ∀ η : ℝ, δ ≤ ‖(x : ℂ) + (η : ℂ) * I - (x₀ : ℂ)‖ := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx₀
  rcases hx₀ with hlt | hgt
  · refine ⟨c - x₀, sub_pos.2 hlt, fun x hx η ↦ ?_⟩
    have h1 : c - x₀ ≤ |((x : ℂ) + (η : ℂ) * I - (x₀ : ℂ)).re| := by
      have hx_re : ((x : ℂ) + (η : ℂ) * I - (x₀ : ℂ)).re = x - x₀ := by simp
      rw [hx_re]; exact (by linarith [hx.1] : c - x₀ ≤ x - x₀).trans (le_abs_self _)
    exact h1.trans (Complex.abs_re_le_norm _)
  · refine ⟨x₀ - d, sub_pos.2 hgt, fun x hx η ↦ ?_⟩
    have h1 : x₀ - d ≤ |((x : ℂ) + (η : ℂ) * I - (x₀ : ℂ)).re| := by
      have hx_re : ((x : ℂ) + (η : ℂ) * I - (x₀ : ℂ)).re = x - x₀ := by simp
      rw [hx_re, abs_sub_comm]; exact (by linarith [hx.2] : x₀ - d ≤ x₀ - x).trans (le_abs_self _)
    exact h1.trans (Complex.abs_re_le_norm _)

private lemma exists_bound_im_resolventTransform_example43Op {ψ : L2Real}
    (hψ : Integrable (ψ : ℝ → ℂ) volume) {c d : ℝ}
    (hm : (-1 : ℝ) ∉ Icc c d) (hp : (1 : ℝ) ∉ Icc c d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc c d, ∀ η ∈ Ioc (0 : ℝ) 1,
      |(resolventTransform ((example43Op.realSpectralPVM isSelfAdjoint_example43Op).diag ψ)
        ((x : ℂ) + (η : ℂ) * I)).im| ≤ M := by
  obtain ⟨δ₁, hδ₁, hlb₁⟩ := exists_pos_le_norm_sub_of_notMem_Icc hp
  obtain ⟨δ₂, hδ₂, hlb₂⟩ := exists_pos_le_norm_sub_of_notMem_Icc hm
  let R : ℝ := max |c| |d| + 1
  have hR : 0 ≤ R := by positivity
  let L : ℝ := ∫ y : ℝ, ‖(ψ : ℝ → ℂ) y‖
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
  let Cmat : ℝ := max (4 * R) (max (1 + R) (1 / 2))
  have hCmat : 0 ≤ Cmat := by positivity
  let Cdet : ℝ := (1 + R) ^ 2 / (δ₁ * δ₂)
  have hCdet : 0 ≤ Cdet := by positivity
  let M : ℝ := L ^ 2 + Cdet * (4 * Cmat * (4 * L) * (4 * L))
  refine ⟨M, by positivity, fun x hx η hη ↦ ?_⟩
  let z : ℂ := (x : ℂ) + (η : ℂ) * I
  have hz_im : 0 < z.im := by simp [z, hη.1]
  have hz_norm : ‖z‖ ≤ R := by
    have hx_abs : |x| ≤ max |c| |d| := abs_le.2
      ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le c).trans hx.1),
       le_trans hx.2 ((le_abs_self d).trans (le_max_right _ _))⟩
    refine (norm_add_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1]; exact add_le_add hx_abs hη.2)
  have h1z : 1 ≤ ‖1 - I * z‖ := by
    have hre : (1 - I * z).re = 1 + η := by simp [z]
    exact ((by linarith [hη.1] : (1 : ℝ) ≤ 1 + η).trans (le_abs_self _)).trans
      (hre ▸ Complex.abs_re_le_norm _)
  have h1z_up : ‖1 - I * z‖ ≤ 1 + R := (norm_sub_le _ _).trans <| by
    rw [norm_one, norm_mul, Complex.norm_I, one_mul]; linarith [hz_norm]
  have hoff : ‖(1 + I * z) / (1 - I * z)‖ ≤ 1 + R := by
    rw [norm_div]
    refine (div_le_div₀ (by positivity) ((norm_add_le _ _).trans ?_) zero_lt_one h1z).trans_eq
      (div_one _)
    rw [norm_one, norm_mul, Complex.norm_I, one_mul]; linarith [hz_norm]
  have hmat (j k : Fin 2) : ‖singleFreeGammaMatrix z example43Pot 0 j k‖ ≤ Cmat := by
    rw [singleFreeGammaMatrix_example43Pot hz_im]
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · calc ‖4 * z / (1 - I * z) ^ 2‖ = 4 * ‖z‖ / ‖1 - I * z‖ ^ 2 := by
            rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
        _ ≤ 4 * R / 1 ^ 2 := by gcongr
        _ = 4 * R := by ring
        _ ≤ Cmat := le_max_left _ _
    · exact hoff.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hoff.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hdet : ‖(singleFreeGammaDet z example43Pot 0)⁻¹‖ ≤ Cdet := by
    rw [singleFreeGammaDet_example43Pot hz_im, inv_div, norm_div, norm_pow,
      show z ^ 2 - 1 = (z - (1 : ℝ)) * (z - ((-1 : ℝ) : ℂ)) by push_cast; ring, norm_mul]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1z_up 2)
      (mul_pos hδ₁ hδ₂) (mul_le_mul (hlb₁ x hx η) (hlb₂ x hx η) hδ₂.le (norm_nonneg _))
  have hE_left (k : Fin 2) : ‖⟪singleFreeELp k (star z) example43Pot, ψ⟫_ℂ‖ ≤ 4 * L := by
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [singleFreeELp_zero, singleFreeE1Lp_def]
      exact (norm_inner_freeGreenLp_le (star z) hψ).2.trans
        (le_mul_of_one_le_left hL (by norm_num : (1 : ℝ) ≤ 4))
    · rw [singleFreeELp_one, singleFreeE2Lp_def, inner_freeResolventCLM_star hz_im.ne']
      exact (norm_inner_freeResolventCLM_le z integrable_example43Pot.1 hψ).trans_eq
        (by rw [integrable_example43Pot.2])
  have hE_right (j : Fin 2) : ‖⟪ψ, singleFreeELp j z example43Pot⟫_ℂ‖ ≤ 4 * L := by
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [singleFreeELp_zero, singleFreeE1Lp_def]
      exact (norm_inner_freeGreenLp_le z hψ).1.trans
        (le_mul_of_one_le_left hL (by norm_num : (1 : ℝ) ≤ 4))
    · rw [singleFreeELp_one, singleFreeE2Lp_def]
      exact (norm_inner_freeResolventCLM_le z hψ integrable_example43Pot.1).trans_eq
        (by rw [integrable_example43Pot.2, mul_comm])
  have hres0 : ‖⟪ψ, freeResolventCLM z ψ⟫_ℂ‖ ≤ L ^ 2 :=
    (norm_inner_freeResolventCLM_le z hψ hψ).trans_eq (sq L).symm
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [resolventTransform_diag_example43Op hz_im.ne', singleFreeResolventCLM_apply,
    inner_sub_right, inner_smul_right]
  refine (norm_sub_le _ _).trans (add_le_add hres0 ?_)
  rw [norm_mul, inner_sum]
  refine mul_le_mul hdet ?_ (norm_nonneg _) hCdet
  calc ‖∑ j : Fin 2, ⟪ψ, ∑ k : Fin 2,
          (singleFreeGammaMatrix z example43Pot 0 j k *
            ⟪singleFreeELp k (star z) example43Pot, ψ⟫_ℂ) •
            singleFreeELp j z example43Pot⟫_ℂ‖
      ≤ ∑ j : Fin 2, ‖∑ k : Fin 2,
          (singleFreeGammaMatrix z example43Pot 0 j k *
            ⟪singleFreeELp k (star z) example43Pot, ψ⟫_ℂ) *
            ⟪ψ, singleFreeELp j z example43Pot⟫_ℂ‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          simp only [inner_sum, inner_smul_right]; exact le_rfl
    _ ≤ ∑ j : Fin 2, ∑ k : Fin 2,
          ‖singleFreeGammaMatrix z example43Pot 0 j k‖ *
            ‖⟪singleFreeELp k (star z) example43Pot, ψ⟫_ℂ‖ *
            ‖⟪ψ, singleFreeELp j z example43Pot⟫_ℂ‖ := by
          refine Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, norm_mul]
    _ ≤ ∑ _j : Fin 2, ∑ _k : Fin 2, Cmat * (4 * L) * (4 * L) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul (mul_le_mul (hmat j k) (hE_left k) (norm_nonneg _) hCmat)
            (hE_right j) (norm_nonneg _) (by positivity)
    _ = 4 * Cmat * (4 * L) * (4 * L) := by
          simp [Finset.sum_const]; ring

end ResolventBounds

/-! ### From uniform upper-half-plane bounds to local absolute continuity -/

section StieltjesAndCovering

private lemma diag_Ioo_le_of_uniform_im_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {c d M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc c d, ∀ η ∈ Ioc (0 : ℝ) 1,
      |(resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im| ≤ M)
    {a b : ℝ} (hab : a < b) (hca : c ≤ a) (hbd : b ≤ d) :
    μ (Ioo a b) ≤ ENNReal.ofReal (M / Real.pi) * volume (Ioo a b) := by
  have hint (η : ℝ) (hη : η ∈ Ioo (0 : ℝ) 1) :
      IntervalIntegrable (fun x : ℝ ↦ (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im)
        volume a b := by
    have hcont : Continuous fun x : ℝ ↦ (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im := by
      rw [continuous_iff_continuousAt]; intro x₀
      refine Complex.continuous_im.continuousAt.comp (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
      let K : ℝ := (η ^ 2)⁻¹ * μ.real Set.univ + 1
      have hK : 0 < K := add_pos_of_nonneg_of_pos
        (mul_nonneg (inv_nonneg.2 (sq_nonneg η)) ENNReal.toReal_nonneg) zero_lt_one
      refine ⟨ε / K, div_pos hε hK, fun {x} hx ↦ ?_⟩
      have h1 := MeasureTheory.norm_resolventTransform_sub_le (μ := μ)
        (by simp [hη.1.ne'] : ((x : ℂ) + (η : ℂ) * I).im ≠ 0)
        (by simp [hη.1.ne'] : ((x₀ : ℂ) + (η : ℂ) * I).im ≠ 0)
      have him : |((x : ℂ) + (η : ℂ) * I).im| * |((x₀ : ℂ) + (η : ℂ) * I).im| = η ^ 2 := by
        simp [abs_of_pos hη.1, sq]
      have hsub : ‖((x : ℂ) + (η : ℂ) * I) - ((x₀ : ℂ) + (η : ℂ) * I)‖ = dist x x₀ := by
        rw [show ((x : ℂ) + (η : ℂ) * I) - ((x₀ : ℂ) + (η : ℂ) * I) = ((x - x₀ : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
      rw [him, hsub] at h1
      calc dist (resolventTransform μ ((x : ℂ) + (η : ℂ) * I))
            (resolventTransform μ ((x₀ : ℂ) + (η : ℂ) * I))
          = ‖resolventTransform μ ((x : ℂ) + (η : ℂ) * I) -
              resolventTransform μ ((x₀ : ℂ) + (η : ℂ) * I)‖ := dist_eq_norm _ _
        _ ≤ dist x x₀ / η ^ 2 * μ.real Set.univ := h1
        _ = dist x x₀ * ((η ^ 2)⁻¹ * μ.real Set.univ) := by ring
        _ ≤ (ε / K) * ((η ^ 2)⁻¹ * μ.real Set.univ) := mul_le_mul_of_nonneg_right hx.le
            (mul_nonneg (inv_nonneg.2 (sq_nonneg η)) ENNReal.toReal_nonneg)
        _ < (ε / K) * K := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hK)
        _ = ε := div_mul_cancel₀ ε hK.ne'
    exact hcont.intervalIntegrable a b
  have hle : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      Real.pi⁻¹ * ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im ≤
        (M / Real.pi) * (b - a) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
    have hint_le : ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im ≤
        ∫ _ in a..b, M := by
      refine intervalIntegral.integral_mono_on hab.le (hint η hη) intervalIntegrable_const
        fun x hx ↦ (le_abs_self _).trans
          (hb x ⟨hca.trans hx.1, hx.2.trans hbd⟩ η ⟨hη.1, hη.2.le⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    calc Real.pi⁻¹ * ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im
        ≤ Real.pi⁻¹ * ((b - a) * M) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 Real.pi_pos.le)
      _ = (M / Real.pi) * (b - a) := by ring
  have hlim :=
    le_of_tendsto (MeasureTheory.tendsto_intervalIntegral_im_resolventTransform hab) hle
  have hreal : μ.real (Ioo a b) ≤ (M / Real.pi) * (b - a) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (μ.real {a} + μ.real {b}) / 2)).trans hlim
  change (μ (Ioo a b)).toReal ≤ (M / Real.pi) * (b - a) at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Ioo a b)), Real.volume_Ioo,
    ← ENNReal.ofReal_mul (div_nonneg hM Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma connectedComponentIn_eq_Ioo_of_subset_Ioo {O : Set ℝ} (hO : IsOpen O) {c d x : ℝ}
    (hsub : O ⊆ Ioo c d) (hx : x ∈ O) :
    ∃ a b : ℝ, a < b ∧ c ≤ a ∧ b ≤ d ∧ connectedComponentIn O x = Ioo a b := by
  let C := connectedComponentIn O x
  have hC_open : IsOpen C := hO.connectedComponentIn
  have hC_ord : OrdConnected C := isPreconnected_connectedComponentIn.ordConnected
  have hC_sub : C ⊆ Ioo c d := (connectedComponentIn_subset O x).trans hsub
  have hC_ne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hC_bddL : BddBelow C := ⟨c, fun _ hy ↦ (hC_sub hy).1.le⟩
  have hC_bddU : BddAbove C := ⟨d, fun _ hy ↦ (hC_sub hy).2.le⟩
  let a := sInf C
  let b := sSup C
  have hca : c ≤ a := le_csInf hC_ne fun _ hy ↦ (hC_sub hy).1.le
  have hbd : b ≤ d := csSup_le hC_ne fun _ hy ↦ (hC_sub hy).2.le
  obtain ⟨u, v, huv, huvC⟩ := hC_open.exists_Ioo_subset hC_ne
  have hap : a ≤ u + (v - u) / 4 :=
    csInf_le hC_bddL (huvC ⟨by linarith, by linarith⟩)
  have hqb : v - (v - u) / 4 ≤ b :=
    le_csSup hC_bddU (huvC ⟨by linarith, by linarith⟩)
  refine ⟨a, b, by linarith, hca, hbd, ?_⟩
  ext y; constructor
  · intro hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hC_open y hy
    have hyL : y - r / 2 ∈ C := hball <| by
      rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hyR : y + r / 2 ∈ C := hball <| by
      rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨lt_of_le_of_lt (csInf_le hC_bddL hyL) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hC_bddU hyR)⟩
  · rintro ⟨hay, hyb⟩
    obtain ⟨w₁, hw₁, hw₁y⟩ := (csInf_lt_iff hC_bddL hC_ne).1 hay
    obtain ⟨w₂, hw₂, hyw₂⟩ := (lt_csSup_iff hC_bddU hC_ne).1 hyb
    exact hC_ord.out hw₁ hw₂ ⟨hw₁y.le, hyw₂.le⟩

private lemma isOpen_subset_Ioo_measure_le {μ : Measure ℝ} {c d : ℝ}
    (K : ℝ≥0∞) (hIoo : ∀ a b : ℝ, a < b → c ≤ a → b ≤ d → μ (Ioo a b) ≤ K * volume (Ioo a b))
    {O : Set ℝ} (hO : IsOpen O) (hsub : O ⊆ Ioo c d) : μ O ≤ K * volume O := by
  classical
  let I : ℚ → Set ℝ := fun q ↦
    if (q : ℝ) ∈ O ∧ ∀ q' : ℚ, Encodable.encode q' < Encodable.encode q →
        (q' : ℝ) ∉ connectedComponentIn O (q : ℝ)
    then connectedComponentIn O (q : ℝ) else ∅
  have hI_meas (q : ℚ) : MeasurableSet (I q) := by
    dsimp only [I]; split_ifs
    exacts [hO.connectedComponentIn.measurableSet, MeasurableSet.empty]
  have hI_le (q : ℚ) : μ (I q) ≤ K * volume (I q) := by
    dsimp only [I]; split_ifs with hq
    · obtain ⟨a, b, hab, hca, hbd, heq⟩ :=
        connectedComponentIn_eq_Ioo_of_subset_Ioo hO hsub hq.1
      rw [heq]; exact hIoo a b hab hca hbd
    · simp
  have hI_disj : Pairwise fun q₁ q₂ ↦ Disjoint (I q₁) (I q₂) := by
    intro q₁ q₂ hne; rw [Set.disjoint_iff]; rintro z ⟨hz₁, hz₂⟩
    dsimp only [I] at hz₁ hz₂; split_ifs at hz₁ with hq₁ <;> [skip; exact hz₁]
    split_ifs at hz₂ with hq₂ <;> [skip; exact hz₂]
    have hcomp : connectedComponentIn O (q₁ : ℝ) = connectedComponentIn O (q₂ : ℝ) :=
      (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm
    rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hne) with hlt | hgt
    · exact hq₂.2 q₁ hlt (hcomp ▸ mem_connectedComponentIn hq₁.1)
    · exact hq₁.2 q₂ hgt (hcomp.symm ▸ mem_connectedComponentIn hq₂.1)
  have hI_union : (⋃ q : ℚ, I q) = O := by
    ext x; constructor
    · rintro ⟨_, ⟨q, rfl⟩, hx⟩; dsimp only [I] at hx; split_ifs at hx
      · exact connectedComponentIn_subset _ _ hx
      · exact hx.elim
    · intro hxO
      let C := connectedComponentIn O x
      have hxC : x ∈ C := mem_connectedComponentIn hxO
      obtain ⟨u, v, huv, huvC⟩ := hO.connectedComponentIn.exists_Ioo_subset ⟨x, hxC⟩
      obtain ⟨q₀, hqu, hqv⟩ := exists_rat_btwn huv
      let P : ℕ → Prop := fun n ↦ ∃ q : ℚ, Encodable.encode q = n ∧ (q : ℝ) ∈ C
      have hEx : ∃ n : ℕ, P n := ⟨Encodable.encode q₀, q₀, rfl, huvC ⟨hqu, hqv⟩⟩
      obtain ⟨q, hqn, hqC⟩ := Nat.find_spec hEx
      have hcomp : connectedComponentIn O (q : ℝ) = C := (connectedComponentIn_eq hqC).symm
      have hq_cond : (q : ℝ) ∈ O ∧ ∀ q' : ℚ, Encodable.encode q' < Encodable.encode q →
          (q' : ℝ) ∉ connectedComponentIn O (q : ℝ) := by
        refine ⟨connectedComponentIn_subset _ _ hqC, fun q' hlt hmem ↦ ?_⟩
        rw [hqn] at hlt
        exact Nat.find_min hEx hlt ⟨q', rfl, hcomp ▸ hmem⟩
      refine mem_iUnion.2 ⟨q, ?_⟩
      dsimp only [I]; rw [ite_eq_left_iff.mpr fun h ↦ (h hq_cond).elim, hcomp]; exact hxC
  rw [← hI_union, MeasureTheory.measure_iUnion hI_disj hI_meas,
    MeasureTheory.measure_iUnion hI_disj hI_meas]
  exact (tsum_le_tsum hI_le).trans_eq ENNReal.tsum_mul_left

private lemma restrict_Ioo_absolutelyContinuous_of_uniform_im_bound {μ : Measure ℝ}
    [IsFiniteMeasure μ] {c d M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ Icc c d, ∀ η ∈ Ioc (0 : ℝ) 1,
      |(resolventTransform μ ((x : ℂ) + (η : ℂ) * I)).im| ≤ M) :
    μ.restrict (Ioo c d) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs_vol ↦ ?_
  rw [Measure.restrict_apply hs]
  let s' := s ∩ Ioo c d
  have hs'_vol : volume s' = 0 := measure_mono_null inter_subset_left hs_vol
  have hle (δ : ℝ) (hδ : 0 < δ) : μ s' ≤ ENNReal.ofReal (M / Real.pi) * ENNReal.ofReal δ := by
    obtain ⟨U, hsU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_of_lt s' (ENNReal.ofReal δ)
      (by rw [hs'_vol]; exact ENNReal.ofReal_pos.2 hδ)
    let O := U ∩ Ioo c d
    have hO_sub : O ⊆ Ioo c d := inter_subset_right
    have hs'_sub_O : s' ⊆ O := subset_inter hsU inter_subset_right
    have hO_vol : volume O ≤ ENNReal.ofReal δ :=
      (measure_mono inter_subset_left).trans hU_lt.le
    calc μ s' ≤ μ O := measure_mono hs'_sub_O
      _ ≤ ENNReal.ofReal (M / Real.pi) * volume O := isOpen_subset_Ioo_measure_le
          (ENNReal.ofReal (M / Real.pi))
          (fun a b hab hca hbd ↦ diag_Ioo_le_of_uniform_im_bound hM hb hab hca hbd)
          (hU_open.inter isOpen_Ioo) hO_sub
      _ ≤ ENNReal.ofReal (M / Real.pi) * ENNReal.ofReal δ :=
          mul_le_mul_of_nonneg_left hO_vol zero_le
  let r := (μ s').toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_le (δ : ℝ) (hδ : 0 < δ) : r ≤ (M / Real.pi) * δ := by
    have h1 := hle δ hδ
    rw [← ENNReal.ofReal_mul (div_nonneg hM Real.pi_pos.le)] at h1
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (div_nonneg hM Real.pi_pos.le) hδ.le) h1
  have hr_eq : r = 0 := by
    by_contra hne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
    have h2 := hr_le (r / (2 * (M / Real.pi + 1))) (by positivity)
    have h3 : (M / Real.pi) * (r / (2 * (M / Real.pi + 1))) ≤ r / 2 := by
      have hden : M / Real.pi + 1 ≠ 0 := by positivity
      calc (M / Real.pi) * (r / (2 * (M / Real.pi + 1)))
          = ((M / Real.pi) / (M / Real.pi + 1)) * (r / 2) := by field_simp [hden]
        _ ≤ 1 * (r / 2) := by
            gcongr; exact (div_le_one (by positivity)).2 (by linarith)
        _ = r / 2 := one_mul _
    linarith
  have hr0 : (μ s').toReal = 0 := hr_eq
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s'), hr0, ENNReal.ofReal_zero]

private lemma restrict_compl_pm_one_absolutelyContinuous_of_integrable {ψ : L2Real}
    (hψ : Integrable (ψ : ℝ → ℂ) volume) :
    ((example43Op.realSpectralPVM isSelfAdjoint_example43Op).diag ψ).restrict
      (({-1, 1} : Set ℝ)ᶜ) ≪ volume := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  let L : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 2)) (-1 - ((n : ℝ) + 2)⁻¹)
  let M : ℕ → Set ℝ := fun n ↦ Ioo (-1 + ((n : ℝ) + 2)⁻¹) (1 - ((n : ℝ) + 2)⁻¹)
  let R : ℕ → Set ℝ := fun n ↦ Ioo (1 + ((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)
  have hcov : (({-1, 1} : Set ℝ)ᶜ) ⊆ (⋃ n : ℕ, L n) ∪ (⋃ n : ℕ, M n) ∪ (⋃ n : ℕ, R n) := by
    intro x hx; simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with hlt1 | hgt1
    · obtain ⟨n₁, hn₁⟩ := exists_nat_gt (-x)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.2 hlt1)
      let n := max n₁ n₂
      have hn : ((n : ℝ) + 2)⁻¹ < -1 - x := by
        have h2 : (n₂ : ℝ) + 1 ≤ (n : ℝ) + 2 := by
          have : n₂ ≤ n := le_max_right n₁ n₂
          exact_mod_cast (by omega : n₂ + 1 ≤ n + 2)
        calc ((n : ℝ) + 2)⁻¹ ≤ ((n₂ : ℝ) + 1)⁻¹ :=
              inv_anti₀ (by positivity) h2
          _ = 1 / ((n₂ : ℝ) + 1) := (one_div _).symm
          _ < -1 - x := hn₂
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨n, mem_Ioo.2 ⟨?_, by linarith⟩⟩))
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
      linarith
    · rcases lt_or_gt_of_ne hx.2 with hmid | hgt2
      · obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.2 hgt1)
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.2 hmid)
        let n := max n₁ n₂
        have hL' : ((n : ℝ) + 2)⁻¹ < x - (-1) := by
          have : (n₁ : ℝ) + 1 ≤ (n : ℝ) + 2 := by
            have : n₁ ≤ n := le_max_left n₁ n₂
            exact_mod_cast (by omega : n₁ + 1 ≤ n + 2)
          exact (inv_anti₀ (by positivity) this).trans_lt (by simpa [one_div] using hn₁)
        have hR' : ((n : ℝ) + 2)⁻¹ < 1 - x := by
          have : (n₂ : ℝ) + 1 ≤ (n : ℝ) + 2 := by
            have : n₂ ≤ n := le_max_right n₁ n₂
            exact_mod_cast (by omega : n₂ + 1 ≤ n + 2)
          exact (inv_anti₀ (by positivity) this).trans_lt (by simpa [one_div] using hn₂)
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨n, mem_Ioo.2 ⟨by linarith, by linarith⟩⟩))
      · obtain ⟨n₁, hn₁⟩ := exists_nat_gt x
        obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.2 hgt2)
        let n := max n₁ n₂
        have hn : ((n : ℝ) + 2)⁻¹ < x - 1 := by
          have : (n₂ : ℝ) + 1 ≤ (n : ℝ) + 2 := by
            have : n₂ ≤ n := le_max_right n₁ n₂
            exact_mod_cast (by omega : n₂ + 1 ≤ n + 2)
          exact (inv_anti₀ (by positivity) this).trans_lt (by simpa [one_div] using hn₂)
        have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
        exact Or.inr (mem_iUnion.2 ⟨n, mem_Ioo.2 ⟨by linarith, by linarith⟩⟩)
  have hac_on {c d : ℝ} (hm : (-1 : ℝ) ∉ Icc c d) (hp : (1 : ℝ) ∉ Icc c d) :
      (P.diag ψ).restrict (Ioo c d) ≪ volume := by
    obtain ⟨K, hK, hb⟩ := exists_bound_im_resolventTransform_example43Op hψ hm hp
    exact restrict_Ioo_absolutelyContinuous_of_uniform_im_bound hK hb
  have hac_L (n : ℕ) : (P.diag ψ).restrict (L n) ≪ volume := hac_on
    (fun h ↦ by linarith [h.2, show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
    (fun h ↦ by linarith [h.2, show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
  have hac_M (n : ℕ) : (P.diag ψ).restrict (M n) ≪ volume := hac_on
    (fun h ↦ by linarith [h.1, show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
    (fun h ↦ by linarith [h.2, show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
  have hac_R (n : ℕ) : (P.diag ψ).restrict (R n) ≪ volume := hac_on
    (fun h ↦ by linarith [h.1, show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
    (fun h ↦ by linarith [h.1, show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
  refine Measure.AbsolutelyContinuous.mk fun s hs hs_vol ↦ ?_
  rw [Measure.restrict_apply hs]
  have hzero (T : Set ℝ) (hac : (P.diag ψ).restrict T ≪ volume) : P.diag ψ (s ∩ T) = 0 := by
    have := hac hs_vol; rwa [Measure.restrict_apply hs] at this
  refine measure_mono_null (inter_subset_inter_right s hcov) ?_
  rw [inter_union_distrib_left, inter_union_distrib_left]
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · rw [inter_iUnion]; exact measure_iUnion_null fun n ↦ hzero _ (hac_L n)
  · rw [inter_iUnion]; exact measure_iUnion_null fun n ↦ hzero _ (hac_M n)
  · rw [inter_iUnion]; exact measure_iUnion_null fun n ↦ hzero _ (hac_R n)

end StieltjesAndCovering

/-! ### Main spectral decomposition theorems for Example `4.3` -/

section SpectralSubspaces

private lemma mem_range_realSpectralPVM_singleton_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (μ : ℝ) (ψ : H) :
    ψ ∈ ((A.realSpectralPVM hA).proj {μ} (measurableSet_singleton μ)).range ↔
      ∃ h : ψ ∈ A.domain, A ⟨ψ, h⟩ = (μ : ℂ) • ψ := by
  let P := A.realSpectralPVM hA
  have hIm : (-I : ℂ).im ≠ 0 := by simp
  have hres := hA.neg_I_mem_resolventSet
  let r := TauCeti.ProjValMeasure.resolventSymbol (-I) hIm
  let c : ℂ := (-I - (μ : ℂ))⁻¹
  let φ : TauCeti.BoundedBorelFunction ℝ := r - algebraMap ℂ _ c
  have hc_ne : (-I - (μ : ℂ)) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hφ_at (t : ℝ) : φ t = (-I - (t : ℂ))⁻¹ - (-I - (μ : ℂ))⁻¹ := by
    simp [φ, r, c, TauCeti.ProjValMeasure.resolventSymbol_apply]
  have hφ_zero_iff (t : ℝ) : φ t = 0 ↔ t = μ := by
    rw [hφ_at, sub_eq_zero, inv_inj, sub_right_inj, Complex.ofReal_inj]
  have hPφ : P.integral φ ψ = A.resolvent (-I) ψ - c • ψ := by
    change P.integral (r - algebraMap ℂ _ c) ψ = _
    rw [map_sub, sub_apply, ← LinearPMap.resolvent_eq_integral_realSpectralPVM hA hIm,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self]
  constructor
  · intro hmem
    have hdiag0 : P.diag ψ {μ}ᶜ = 0 :=
      (P.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton μ) ψ).1
        ((P.mem_range_proj_iff (measurableSet_singleton μ) ψ).1 hmem)
    have hae : ⇑φ =ᵐ[P.diag ψ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hdiag0
      simpa [hφ_zero_iff] using ht
    have hRψ : A.resolvent (-I) ψ = c • ψ :=
      sub_eq_zero.1 (hPφ ▸ (P.integral_apply_eq_zero_iff φ ψ).2 hae)
    have hdom_R : A.resolvent (-I) ψ ∈ A.domain := LinearPMap.resolvent_mem_domain hres ψ
    have hdom : ψ ∈ A.domain := by
      have hψ_eq : ψ = (-I - (μ : ℂ)) • A.resolvent (-I) ψ := by
        rw [hRψ, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      rw [hψ_eq]
      exact A.domain.smul_mem _ hdom_R
    refine ⟨hdom, ?_⟩
    have hsub := LinearPMap.smul_sub_apply_resolvent hres ψ
    have heq : (⟨A.resolvent (-I) ψ, hdom_R⟩ : A.domain) = c • ⟨ψ, hdom⟩ := Subtype.ext hRψ
    rw [heq, A.map_smul, hRψ] at hsub
    have hsub'' : (-I) • ψ - A ⟨ψ, hdom⟩ = (-I - (μ : ℂ)) • ψ := by
      have hm : (-I - (μ : ℂ)) * c = 1 := mul_inv_cancel₀ hc_ne
      calc (-I) • ψ - A ⟨ψ, hdom⟩
          = (-I - (μ : ℂ)) • (c • ((-I) • ψ) - c • A ⟨ψ, hdom⟩) := by
              rw [smul_sub, smul_smul, hm, one_smul, smul_smul, hm, one_smul]
        _ = (-I - (μ : ℂ)) • ψ := by rw [smul_comm c (-I), hsub]
    exact sub_right_inj.1 (hsub''.trans (sub_smul (-I) (μ : ℂ) ψ))
  · rintro ⟨hdom, heig⟩
    rw [P.mem_range_proj_iff (measurableSet_singleton μ) ψ,
      P.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton μ) ψ]
    have hR : A.resolvent (-I) ((-I - (μ : ℂ)) • ψ) = ψ := by
      have heq : (-I) • ψ - A ⟨ψ, hdom⟩ = (-I - (μ : ℂ)) • ψ := by
        rw [heig, sub_smul]
      rw [← heq]
      exact LinearPMap.resolvent_smul_sub_apply hres ⟨ψ, hdom⟩
    have hRψ : A.resolvent (-I) ψ = c • ψ := by
      calc A.resolvent (-I) ψ
          = A.resolvent (-I) (c • ((-I - (μ : ℂ)) • ψ)) := by
              rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = c • ψ := by rw [map_smul, hR]
    have hae : ⇑φ =ᵐ[P.diag ψ] 0 :=
      (P.integral_apply_eq_zero_iff φ ψ).1 (by rw [hPφ, hRψ, sub_self])
    rw [Filter.EventuallyEq, ae_iff] at hae
    have hset : ({μ} : Set ℝ)ᶜ = {t : ℝ | φ t ≠ 0} := by
      ext t; simp [hφ_zero_iff]
    rwa [hset]

/-- **Example `4.3` (pure absolute continuity on `ℝ \ {-1, 1}`)**: for every `ψ ∈ L²(ℝ; ℂ)`,
the restriction of the spectral scalar measure `P.diag ψ` to `({-1, 1} : Set ℝ)ᶜ` is absolutely
continuous with respect to Lebesgue measure `volume`. -/
theorem isPurelyAbsolutelyContinuousOn_example43Op :
    (example43Op.realSpectralPVM isSelfAdjoint_example43Op).IsPurelyAbsolutelyContinuousOn
      (({-1, 1} : Set ℝ)ᶜ) := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  let U : Set ℝ := ({-1, 1} : Set ℝ)ᶜ
  have hU : MeasurableSet U :=
    ((measurableSet_singleton (-1)).union (measurableSet_singleton 1)).compl
  rw [P.isPurelyAbsolutelyContinuousOn_iff_range_le hU]
  rintro _ ⟨ψ, rfl⟩
  change P.proj U hU ψ ∈ P.absolutelyContinuousSubspace
  let s : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  let fn : ℕ → ℝ → ℂ := fun n ↦ (s n).indicator (ψ : ℝ → ℂ)
  have hmem (n : ℕ) : MemLp (fn n) 2 volume :=
    (Lp.memLp ψ).indicator measurableSet_Ioo.nullMeasurableSet
  let ψn : ℕ → L2Real := fun n ↦ (hmem n).toLp (fn n)
  have hint (n : ℕ) : Integrable (ψn n : ℝ → ℂ) volume := by
    have hOn : IntegrableOn (ψ : ℝ → ℂ) (s n) volume :=
      (((Lp.memLp ψ).locallyIntegrable one_le_two).integrableOn_isCompact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact (hOn.integrable_indicator measurableSet_Ioo).congr (hmem n).coeFn_toLp.symm
  have hmem_ac (n : ℕ) : P.proj U hU (ψn n) ∈ P.absolutelyContinuousSubspace := by
    rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff,
      ← P.restrict_diag_eq_diag_proj hU]
    exact restrict_compl_pm_one_absolutelyContinuous_of_integrable (hint n)
  have hlim : Tendsto ψn atTop (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n : ℕ ↦ ‖ψ - ψn n‖ ^ 2) atTop (𝓝 0) := by
      have hsq_eq (n : ℕ) : ‖ψ - ψn n‖ ^ 2 =
          ∫ x : ℝ, (s n)ᶜ.indicator (fun y ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2) x := by
        have hc : ((‖ψ - ψn n‖ ^ 2 : ℝ) : ℂ) =
            ∫ x : ℝ, (((s n)ᶜ.indicator (fun y ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2) x : ℝ) : ℂ) := by
          rw [show ((‖ψ - ψn n‖ ^ 2 : ℝ) : ℂ) = ⟪ψ - ψn n, ψ - ψn n⟫_ℂ by
              simp [inner_self_eq_norm_sq_to_K], L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ψ (ψn n), (hmem n).coeFn_toLp] with x hx1 hx2
          rw [hx1, Pi.sub_apply, hx2, inner_self_eq_norm_sq_to_K]
          by_cases hx : x ∈ s n <;> simp [fn, hx]
        rw [integral_complex_ofReal] at hc
        exact Complex.ofReal_injective hc
      simp_rw [hsq_eq]
      have hψ_sq : Integrable (fun y : ℝ ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).1 (Lp.memLp ψ)
      have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
      rw [h0]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (F := fun n x ↦ (s n)ᶜ.indicator (fun y ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2) x)
        (fun y : ℝ ↦ ‖(ψ : ℝ → ℂ) y‖ ^ 2)
        (fun n ↦ hψ_sq.aestronglyMeasurable.indicator measurableSet_Ioo.compl)
        hψ_sq (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ (s n)ᶜ <;> simp [hx]
      · obtain ⟨N, hN⟩ := exists_nat_gt |x|
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
        have h1 := abs_lt.1 (hN.trans_le (Nat.cast_le.2 hn))
        have hx_in : x ∈ s n := mem_Ioo.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
        simp [hx_in]
    have hsqrt : Tendsto (fun n : ℕ ↦ ‖ψ - ψn n‖) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ √(‖ψ - ψn n‖ ^ 2)) atTop (𝓝 √0) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using ht
    exact hsqrt.congr fun n ↦ norm_sub_rev ψ (ψn n)
  exact (P.isClosed_absolutelyContinuousSubspace.preimage
    (P.proj U hU).continuous).mem_of_tendsto hlim (Eventually.of_forall hmem_ac)

/-- **Example `4.3` (no singular continuous spectrum)**:
`(example43Op.realSpectralPVM isSelfAdjoint_example43Op).singularContinuousSubspace = ⊥`. -/
theorem singularContinuousSubspace_example43Op :
    (example43Op.realSpectralPVM isSelfAdjoint_example43Op).singularContinuousSubspace = ⊥ := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  let U : Set ℝ := ({-1, 1} : Set ℝ)ᶜ
  have hU : MeasurableSet U :=
    ((measurableSet_singleton (-1)).union (measurableSet_singleton 1)).compl
  have hU_mul : P.proj U hU * P.scProjection = 0 :=
    ((P.isPurelyAbsolutelyContinuousOn_iff_proj_mul_eq_zero hU).1
      isPurelyAbsolutelyContinuousOn_example43Op).1
  rw [eq_bot_iff]; intro ψ hψ
  change ψ ∈ P.singularContinuousSubspace at hψ
  have hψ_sc : P.scProjection ψ = ψ := (P.scProjection_eq_self_iff ψ).2 hψ
  have hψ_U : P.proj U hU ψ = 0 := by
    rw [← hψ_sc]; simpa [mul_apply_eq_comp] using DFunLike.congr_fun hU_mul ψ
  have hsingle (x : ℝ) : P.proj {x} (measurableSet_singleton x) ψ = 0 :=
    (P.mem_continuousSubspace_iff_proj_singleton ψ).1
      ((P.mem_continuousSubspace_iff ψ).2 ((P.mem_singularContinuousSubspace_iff ψ).1 hψ).1) x
  have hUc : P.proj Uᶜ hU.compl ψ = 0 := by
    rw [P.proj_congr (by ext x; simp [U, or_comm] : Uᶜ = ({-1} : Set ℝ) ∪ {1}) hU.compl
        ((measurableSet_singleton (-1)).union (measurableSet_singleton 1)),
      P.proj_union (measurableSet_singleton (-1)) (measurableSet_singleton 1)
        (Set.disjoint_singleton.2 (by norm_num)),
      add_apply, hsingle (-1), hsingle 1, add_zero]
  have hsum : ψ = P.proj U hU ψ + P.proj Uᶜ hU.compl ψ := by
    rw [P.proj_compl U hU, sub_apply, ContinuousLinearMap.id_apply]; abel
  rw [Submodule.mem_bot, hsum, hψ_U, hUc, add_zero]

/-- **Example `4.3` (pure-point spectral subspace)**:
`(example43Op.realSpectralPVM isSelfAdjoint_example43Op).purePointSubspace` equals
`Submodule.span ℂ {example43Eigenfun 1, example43Eigenfun (-1)}`. -/
theorem purePointSubspace_example43Op :
    (example43Op.realSpectralPVM isSelfAdjoint_example43Op).purePointSubspace =
      Submodule.span ℂ {example43Eigenfun 1, example43Eigenfun (-1)} := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  let S : Submodule ℂ L2Real := Submodule.span ℂ {example43Eigenfun 1, example43Eigenfun (-1)}
  have hS_closed : IsClosed (S : Set L2Real) := by
    have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
    exact Submodule.isClosed_of_finiteDimensional S
  have hrange_le (μ : ℝ) : (P.proj {μ} (measurableSet_singleton μ)).range ≤ S := by
    intro ψ hψ
    rw [mem_range_realSpectralPVM_singleton_iff isSelfAdjoint_example43Op μ ψ] at hψ
    obtain ⟨hdom, heig⟩ := hψ
    by_cases h0 : ψ = 0
    · rw [h0]; exact S.zero_mem
    · have hpt : (μ : ℂ) ∈ example43Op.pointSpectrum :=
        LinearPMap.mem_pointSpectrum_iff.2 ⟨⟨ψ, hdom⟩, h0, heig⟩
      rw [pointSpectrum_example43Op, mem_insert_iff, mem_singleton_iff] at hpt
      have hμ : μ = 1 ∨ μ = -1 := by
        rcases hpt with h | h <;> [left; right] <;> exact_mod_cast h
      obtain ⟨c, hψ_eq, _⟩ := eq_smul_example43Eigenfun_of_apply_eq_smul ⟨ψ, hdom⟩ heig
      have hψ_eq' : ψ = c • example43Eigenfun μ := hψ_eq
      rw [hψ_eq']; refine S.smul_mem c (Submodule.subset_span ?_)
      rcases hμ with rfl | rfl <;> simp
  refine le_antisymm ?_ ?_
  · rw [P.purePointSubspace_eq_topologicalClosure_iSup_range]
    exact Submodule.topologicalClosure_minimal _ (iSup_le hrange_le) hS_closed
  · refine Submodule.span_le.2 ?_
    have hmem {μ : ℝ} (hμ : μ = 1 ∨ μ = -1) : example43Eigenfun μ ∈ P.purePointSubspace := by
      rw [P.purePointSubspace_eq_topologicalClosure_iSup_range]
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem μ
        ((mem_range_realSpectralPVM_singleton_iff isSelfAdjoint_example43Op μ _).2
          ⟨example43Eigenfun_mem_domain hμ, example43Op_apply_example43Eigenfun hμ⟩))
    rintro _ (rfl | rfl)
    · exact hmem (Or.inl rfl)
    · exact hmem (Or.inr rfl)

/-- **Example `4.3` (absolutely continuous subspace)**:
`(example43Op.realSpectralPVM isSelfAdjoint_example43Op).absolutelyContinuousSubspace =
(span {ψ₁, ψ_{-1}})ᗮ`. -/
theorem absolutelyContinuousSubspace_example43Op :
    (example43Op.realSpectralPVM isSelfAdjoint_example43Op).absolutelyContinuousSubspace =
      (Submodule.span ℂ {example43Eigenfun 1, example43Eigenfun (-1)})ᗮ := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  calc P.absolutelyContinuousSubspace
      = P.absolutelyContinuousSubspace ⊔ P.singularContinuousSubspace := by
          rw [singularContinuousSubspace_example43Op, sup_bot_eq]
    _ = P.continuousSubspace := P.absolutelyContinuousSubspace_sup_singularContinuousSubspace
    _ = P.purePointSubspaceᗮ := P.continuousSubspace_eq_purePointSubspace_orthogonal
    _ = (Submodule.span ℂ {example43Eigenfun 1, example43Eigenfun (-1)})ᗮ := by
          rw [purePointSubspace_example43Op]

/-- **Example `4.3` (full absolutely continuous support)**: for every nonempty open set `V ⊆ ℝ`,
the spectral projection onto `V` restricted to the absolutely continuous subspace is nonzero. -/
theorem proj_mul_acProjection_example43Op_ne_zero {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty) :
    (example43Op.realSpectralPVM isSelfAdjoint_example43Op).proj V hV.measurableSet *
      (example43Op.realSpectralPVM isSelfAdjoint_example43Op).acProjection ≠ 0 := by
  let P := example43Op.realSpectralPVM isSelfAdjoint_example43Op
  let V' : Set ℝ := V \ {-1, 1}
  have hV' : IsOpen V' := hV.sdiff (Set.toFinite ({-1, 1} : Set ℝ)).isClosed
  have hV'_ne : (V' ∩ Complex.ofReal ⁻¹' example43Op.spectrum).Nonempty := by
    rw [spectrum_example43Op]
    have hsub : Complex.ofReal ⁻¹' Set.range Complex.ofReal = univ := by ext; simp
    rw [hsub, inter_univ]
    obtain ⟨a, b, hab, hIoo⟩ := hV.exists_Ioo_subset hne
    exact ((Set.Ioo_infinite hab).sdiff (Set.toFinite ({-1, 1} : Set ℝ))).nonempty.mono
      (Set.sdiff_subset_sdiff_left hIoo)
  have hproj_ne : P.proj V' hV'.measurableSet ≠ 0 :=
    LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen isSelfAdjoint_example43Op hV' hV'_ne
  let U : Set ℝ := ({-1, 1} : Set ℝ)ᶜ
  have hU : MeasurableSet U :=
    ((measurableSet_singleton (-1)).union (measurableSet_singleton 1)).compl
  have hrange : (P.proj V' hV'.measurableSet).range ≤ P.absolutelyContinuousSubspace := by
    refine le_trans (fun y hy ↦ ?_)
      ((P.isPurelyAbsolutelyContinuousOn_iff_range_le hU).1
        isPurelyAbsolutelyContinuousOn_example43Op)
    rw [P.mem_range_proj_iff hU y, P.proj_apply_eq_self_iff_diag_compl_eq_zero hU y]
    rw [P.mem_range_proj_iff hV'.measurableSet y,
      P.proj_apply_eq_self_iff_diag_compl_eq_zero hV'.measurableSet y] at hy
    exact measure_mono_null (compl_subset_compl.2 (fun _ (hx : _ ∈ V') ↦ hx.2)) hy
  have hac_V' : P.proj V' hV'.measurableSet * P.acProjection = P.proj V' hV'.measurableSet := by
    rw [← (P.commute_acProjection_proj hV'.measurableSet).eq]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    rw [mul_apply_eq_comp]
    exact (P.acProjection_eq_self_iff _).2 (hrange ⟨ψ, rfl⟩)
  intro h0
  apply hproj_ne
  calc P.proj V' hV'.measurableSet
      = P.proj V' hV'.measurableSet * P.acProjection := hac_V'.symm
    _ = (P.proj V' hV'.measurableSet * P.proj V hV.measurableSet) * P.acProjection := by
          rw [P.proj_mul_eq_left_of_subset sdiff_subset hV'.measurableSet hV.measurableSet]
    _ = P.proj V' hV'.measurableSet * (P.proj V hV.measurableSet * P.acProjection) :=
          mul_assoc _ _ _
    _ = 0 := by rw [h0, mul_zero]

end SpectralSubspaces

end

end Papers.arxiv_2312_15775
