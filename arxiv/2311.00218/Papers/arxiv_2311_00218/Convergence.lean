module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Li, Chao Zhang, "On the solutions
   of nonlocal 1-Laplacian equation with $L^1$-data", arXiv:2311.00218,
   https://arxiv.org/abs/2311.00218, DOI: https://doi.org/10.3934/dcds.2023148. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2311_00218.Asymptotics
public import Papers.arxiv_2311_00218.Embedding

import PaperLib.Analysis.Sobolev.FractionalEmbedding
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Subsequential Convergence as `p → 1⁺`

Subsequential convergence (`arXiv:2311.00218v1`, Section 3 Theorem 3.4, `main.tex:513–638`) of
renormalized solutions `u_{p_n}` as `p_n → 1⁺` (`1 < p_n`, `s p_n < N`) to a measurable
`[0, +∞]`-valued limit `u` and an antisymmetric flux `Z ∈ L^q(A_Ω)` (`1 ≤ q < N / (N - s)`),
formalized under standard Lean axioms.

* **Main declarations**: `weak_mul_strong_tendsto`, `tendsto_integral_mul_of_uniform_eLpNorm`,
  `tendsto_toWeakSpace_lp_of_forall_integral_mul_tendsto`, `the_3_4_subseq_convergence`.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Weak-×-Strong Pairing and Finite-Measure Weak Compactness -/

section WeakPairing

/-- **Weak-×-strong pairing convergence**: if `{g_n}` is uniformly bounded in `L^q(ν)` and
converges weakly against `h_lim ∈ L^{q'}(ν)` while `h_n → h_lim` strongly in `L^{q'}(ν)`, then
`∫ g_n h_n dν → ∫ g_lim h_lim dν`. -/
theorem weak_mul_strong_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q q' : ℝ≥0∞} [q.HolderConjugate q'] {g : ℕ → α → ℝ} {gLim : α → ℝ}
    {h : ℕ → α → ℝ} {hLim : α → ℝ} (hg_mem : ∀ n, MemLp (g n) q ν)
    (hg_bd : ∃ B : ℝ, ∀ n, eLpNorm (g n) q ν ≤ ENNReal.ofReal B)
    (hh_mem : ∀ n, MemLp (h n) q' ν) (hhLim_mem : MemLp hLim q' ν)
    (hh_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦ h n x - hLim x) q' ν) atTop (𝓝 0))
    (hw_tend : Tendsto (fun n ↦ ∫ x, g n x * hLim x ∂ν) atTop (𝓝 (∫ x, gLim x * hLim x ∂ν))) :
    Tendsto (fun n ↦ ∫ x, g n x * h n x ∂ν) atTop (𝓝 (∫ x, gLim x * hLim x ∂ν)) := by
  obtain ⟨B, hB⟩ := hg_bd
  have hdiff : Tendsto (fun n ↦ ∫ x, g n x * h n x ∂ν - ∫ x, g n x * hLim x ∂ν) atTop (𝓝 0) := by
    have h_en : Tendsto (fun n ↦ ENNReal.ofReal B * eLpNorm (fun x ↦ h n x - hLim x) q' ν)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hh_tend (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_en)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have h1 : Integrable (fun x ↦ g n x * h n x) ν := (hg_mem n).integrable_mul (hh_mem n)
    have h2 : Integrable (fun x ↦ g n x * hLim x) ν := (hg_mem n).integrable_mul hhLim_mem
    rw [← integral_sub h1 h2, show (fun x ↦ g n x * h n x - g n x * hLim x) =
        fun x ↦ g n x * (h n x - hLim x) from funext fun _ ↦ by ring, Real.norm_eq_abs,
      ← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((hh_mem n).sub hhLim_mem).eLpNorm_ne_top)
      ((TauCeti.enorm_integral_mul_le (p := q) (q := q')).trans (mul_le_mul' (hB n) le_rfl))
  simpa using hdiff.add hw_tend

private lemma abs_sub_symmTrunc_le {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    |t - PDE.symmTrunc k t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · have h0 := PDE.symmTrunc_mono k ht; rw [PDE.symmTrunc_zero_right hk] at h0
    have h1 : PDE.symmTrunc k t ≤ t := by
      rw [PDE.symmTrunc_def]; exact max_le (by linarith) (min_le_right _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg ht]; linarith
  · have h0 := PDE.symmTrunc_mono k ht; rw [PDE.symmTrunc_zero_right hk] at h0
    have h1 : t ≤ PDE.symmTrunc k t := by
      rw [PDE.symmTrunc_def]; exact le_max_of_le_right (le_min (by linarith) le_rfl)
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos ht]; linarith

/-- On a finite measure space, if `{g_n}` is uniformly bounded in `L^r(ν)` (`1 ≤ q < r`),
`g_lim ∈ L^r(ν)`, and `∫ g_n ψ₀ dν → ∫ g_lim ψ₀ dν` for all `ψ₀ ∈ L^∞(ν)`, then
`∫ g_n ψ dν → ∫ g_lim ψ dν` for every `ψ ∈ L^{q'}(ν)`. -/
theorem tendsto_integral_mul_of_uniform_eLpNorm {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r)
    {q' : ℝ≥0∞} [hqq' : (ENNReal.ofReal q).HolderConjugate q']
    {g : ℕ → α → ℝ} {gLim : α → ℝ} {B : ℝ}
    (hg_mem : ∀ n, MemLp (g n) (ENNReal.ofReal r) ν)
    (hg_bd : ∀ n, eLpNorm (g n) (ENNReal.ofReal r) ν ≤ ENNReal.ofReal B)
    (hgLim_mem : MemLp gLim (ENNReal.ofReal r) ν)
    (hbdd : ∀ ψ₀ : α → ℝ, MemLp ψ₀ ∞ ν →
      Tendsto (fun n ↦ ∫ x, g n x * ψ₀ x ∂ν) atTop (𝓝 (∫ x, gLim x * ψ₀ x ∂ν)))
    {ψ : α → ℝ} (hψ : MemLp ψ q' ν) :
    Tendsto (fun n ↦ ∫ x, g n x * ψ x ∂ν) atTop (𝓝 (∫ x, gLim x * ψ x ∂ν)) := by
  rcases hq.eq_or_lt with rfl | hq1
  · have hq'_top : q' = ∞ := by simpa using hqq'.conj_eq
    subst hq'_top; exact hbdd ψ hψ
  · set pr : ℝ≥0∞ := ENNReal.ofReal r; set pr' : ℝ≥0∞ := ENNReal.conjExponent pr
    have hpr_gt : 1 < pr := ENNReal.one_lt_ofReal.mpr (hq1.trans hqr)
    have hconj_r : pr.HolderConjugate pr' := ENNReal.HolderConjugate.conjExponent hpr_gt.le
    have hψ_pr' : MemLp ψ pr' ν := hψ.mono_exponent (by
      rw [hqq'.conj_eq, hconj_r.conj_eq]; exact add_le_add le_rfl (ENNReal.inv_le_inv.mpr
        (tsub_le_tsub_right (ENNReal.ofReal_le_ofReal hqr.le) 1)))
    have hpr'_0 : pr' ≠ 0 := (zero_lt_one.trans_le hconj_r.symm.one_le).ne'
    have hpr'_ne_top : pr' ≠ ∞ := by
      rw [hconj_r.conj_eq]; exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hpr_gt).ne'⟩
    have hpr'_pos : 0 < pr'.toReal := ENNReal.toReal_pos hpr'_0 hpr'_ne_top
    let ψM : ℕ → α → ℝ := fun M x ↦ PDE.symmTrunc (M : ℝ) (ψ x)
    have hψM_mem (M : ℕ) : MemLp (ψM M) ∞ ν := memLp_top_of_bound
      ((PDE.continuous_symmTrunc (M : ℝ)).comp_aestronglyMeasurable hψ_pr'.aestronglyMeasurable)
      (M : ℝ) (Eventually.of_forall fun x ↦ by
        simpa [ψM, Real.norm_eq_abs] using PDE.abs_symmTrunc_le (Nat.cast_nonneg M) (ψ x))
    have hψM_pr' (M : ℕ) : MemLp (ψM M) pr' ν := (hψM_mem M).mono_exponent le_top
    have htail_tend : Tendsto (fun M ↦ eLpNorm (fun x ↦ ψ x - ψM M x) pr' ν) atTop (𝓝 0) := by
      have h_int_tend : Tendsto (fun M ↦ ∫ x, |ψ x - ψM M x| ^ pr'.toReal ∂ν) atTop (𝓝 0) := by
        rw [← integral_zero (G := ℝ) (μ := ν)]
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |ψ x| ^ pr'.toReal) (fun M ↦
          ((hψ_pr'.aestronglyMeasurable.sub
            (hψM_pr' M).aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable)
          (by simpa [Real.norm_eq_abs] using hψ_pr'.integrable_norm_rpow hpr'_0 hpr'_ne_top)
          (fun M ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _)
              (abs_sub_symmTrunc_le (Nat.cast_nonneg M) (ψ x)) hpr'_pos.le)
          (Eventually.of_forall fun x ↦ by
            obtain ⟨M₀, hM₀⟩ := exists_nat_ge |ψ x|
            exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ by
              dsimp only [ψM]; rw [PDE.symmTrunc_eq_self (hM₀.trans (Nat.cast_le.mpr hM)),
                sub_self, abs_zero, Real.zero_rpow hpr'_pos.ne'])
      have h_lp_eq (M : ℕ) : eLpNorm (fun x ↦ ψ x - ψM M x) pr' ν =
          (ENNReal.ofReal (∫ x, |ψ x - ψM M x| ^ pr'.toReal ∂ν)) ^ pr'.toReal⁻¹ := by
        have h_ae : AEStronglyMeasurable (fun x ↦ ψ x - ψM M x) ν :=
          hψ_pr'.aestronglyMeasurable.sub (hψM_pr' M).aestronglyMeasurable
        have hint : Integrable (fun x ↦ |ψ x - ψM M x| ^ pr'.toReal) ν :=
          ((hψ_pr'.sub (hψM_pr' M)).integrable_norm_rpow hpr'_0 hpr'_ne_top).congr
            (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpr'_0 hpr'_ne_top h_ae, one_div,
          ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        exact congrArg (· ^ pr'.toReal⁻¹) (lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr'_pos.le])
      have h_lim : Tendsto (fun M ↦ ENNReal.ofReal (∫ x, |ψ x - ψM M x| ^ pr'.toReal ∂ν))
          atTop (𝓝 0) := by simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h_int_tend
      simpa only [← h_lp_eq, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hpr'_pos)]
        using ((ENNReal.continuous_rpow_const (y := pr'.toReal⁻¹)).tendsto 0).comp h_lim
    set C_r : ℝ := max B 0 + (eLpNorm gLim pr ν).toReal + 1; have hCr_pos : 0 < C_r := by positivity
    have hnorm_sum (n : ℕ) : eLpNorm (fun x ↦ g n x - gLim x) pr ν ≤ ENNReal.ofReal C_r :=
      (eLpNorm_sub_le (p := pr) hpr_gt.le).trans <| (add_le_add ((hg_bd n).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        (ENNReal.ofReal_toReal hgLim_mem.eLpNorm_ne_top).symm.le).trans <| by
          rw [← ENNReal.ofReal_add (le_max_right _ _) ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C_r]; linarith)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((by simpa only [Function.comp_def, ENNReal.toReal_zero]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail_tend :
        Tendsto (fun M ↦ (eLpNorm (fun x ↦ ψ x - ψM M x) pr' ν).toReal) atTop (𝓝 0)).eventually
        (Iio_mem_nhds (div_pos (half_pos hε) hCr_pos)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hbdd (ψM M) (hψM_mem M)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsplit : (∫ x, g n x * ψ x ∂ν) - (∫ x, gLim x * ψ x ∂ν) =
        ((∫ x, g n x * ψM M x ∂ν) - (∫ x, gLim x * ψM M x ∂ν)) +
          ∫ x, (g n x - gLim x) * (ψ x - ψM M x) ∂ν := by
      have h1 : Integrable (fun x ↦ g n x * ψ x) ν :=
        ((hg_mem n).mono_exponent (ENNReal.ofReal_le_ofReal hqr.le)).integrable_mul hψ
      have h2 : Integrable (fun x ↦ gLim x * ψ x) ν :=
        (hgLim_mem.mono_exponent (ENNReal.ofReal_le_ofReal hqr.le)).integrable_mul hψ
      have h3 : Integrable (fun x ↦ g n x * ψM M x) ν := (hg_mem n).integrable_mul (hψM_pr' M)
      have h4 : Integrable (fun x ↦ gLim x * ψM M x) ν := hgLim_mem.integrable_mul (hψM_pr' M)
      have h34 : Integrable (fun x ↦ g n x * ψM M x - gLim x * ψM M x) ν := h3.sub h4
      have hdiff : Integrable (fun x ↦ (g n x - gLim x) * (ψ x - ψM M x)) ν :=
        ((hg_mem n).sub hgLim_mem).integrable_mul (hψ_pr'.sub (hψM_pr' M))
      rw [← integral_sub h1 h2, ← integral_sub h3 h4, ← integral_add h34 hdiff]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have herr_le : |∫ x, (g n x - gLim x) * (ψ x - ψM M x) ∂ν| ≤
        C_r * (eLpNorm (fun x ↦ ψ x - ψM M x) pr' ν).toReal := by
      have h_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hψ_pr'.sub (hψM_pr' M)).eLpNorm_ne_top) ((TauCeti.enorm_integral_mul_le (p := pr)
        (q := pr') (μ := ν) (u := fun x ↦ g n x - gLim x)
        (v := fun x ↦ ψ x - ψM M x)).trans (mul_le_mul' (hnorm_sum n) le_rfl))
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hCr_pos.le] at h_tr
    rw [Real.dist_eq, hsplit]; have hM_dist := hN n hn; rw [Real.dist_eq] at hM_dist
    exact (abs_add_le _ _).trans_lt ((add_lt_add hM_dist
      (herr_le.trans_lt ((lt_div_iff₀' hCr_pos).mp (hM M le_rfl)))).trans_eq (add_halves ε))

/-- On a finite measure space, integral-pairing convergence against all `ψ ∈ L^{q'}(ν)` implies
weak convergence in `WeakSpace ℝ (Lp ℝ (ENNReal.ofReal q) ν)` for every `1 ≤ q < ∞`. -/
theorem tendsto_toWeakSpace_lp_of_forall_integral_mul_tendsto {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    {g : ℕ → α → ℝ} {gLim : α → ℝ} (hg_mem : ∀ n, MemLp (g n) (ENNReal.ofReal q) ν)
    (hgLim_mem : MemLp gLim (ENNReal.ofReal q) ν)
    (hpair : ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : α → ℝ},
      MemLp ψ q' ν →
      Tendsto (fun n ↦ ∫ x, g n x * ψ x ∂ν) atTop (𝓝 (∫ x, gLim x * ψ x ∂ν))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ (ENNReal.ofReal q) ν) ((hg_mem n).toLp (g n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ (ENNReal.ofReal q) ν) (hgLim_mem.toLp gLim))) := by
  suffices ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ (hg : ∀ n, MemLp (g n) p ν)
      (hgl : MemLp gLim p ν), (∀ {q' : ℝ≥0∞} [p.HolderConjugate q'] {ψ : α → ℝ}, MemLp ψ q' ν →
        Tendsto (fun n ↦ ∫ x, g n x * ψ x ∂ν) atTop (𝓝 (∫ x, gLim x * ψ x ∂ν))) →
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p ν) ((hg n).toLp (g n)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p ν) (hgl.toLp gLim))) from
    this (ENNReal.ofReal q) ENNReal.ofReal_ne_top hg_mem hgLim_mem hpair
  intro p _ hp_top hg_m hgl_m hp_pair
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro Λ
  have hcongr {f : α → ℝ} (hf : MemLp f p ν) (ψ : α → ℝ) :
      ∫ x, ψ x * (hf.toLp f : α → ℝ) x ∂ν = ∫ x, f x * ψ x ∂ν :=
    integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, mul_comm])
  rcases (Fact.out : 1 ≤ p).eq_or_lt with hp1 | hp_gt
  · subst hp1; let ψ_lp : Lp ℝ ∞ ν := (Lp.dualOneEquiv ℝ ν).symm Λ
    have hΛ (f : Lp ℝ 1 ν) : Λ f = ∫ x, (ψ_lp : α → ℝ) x * (f : α → ℝ) x ∂ν :=
      (Lp.integral_dualOneEquiv_symm_mul Λ f).symm
    rw [hΛ, hcongr hgl_m]
    exact (hp_pair (q' := ∞) (Lp.memLp ψ_lp)).congr fun n ↦ by rw [hΛ, hcongr (hg_m n)]
  · set p' : ℝ≥0∞ := ENNReal.conjExponent p
    have hconj : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent hp_gt.le
    have : p'.HolderConjugate p := hconj.symm
    have : Fact (1 ≤ p') := ⟨by rw [hconj.conj_eq]; exact le_self_add⟩
    let ψ_lp : Lp ℝ p' ν := (Lp.dualEquiv ℝ ν p' p hp_gt hp_top).symm Λ
    have hΛ (f : Lp ℝ p ν) : Λ f = ∫ x, (ψ_lp : α → ℝ) x * (f : α → ℝ) x ∂ν :=
      (Lp.integral_dualEquiv_symm_mul hp_gt hp_top Λ f).symm
    rw [hΛ, hcongr hgl_m]
    exact (hp_pair (q' := p') (Lp.memLp ψ_lp)).congr fun n ↦ by rw [hΛ, hcongr (hg_m n)]

private lemma exists_subseq_weak_top_of_uniform_eLpNorm {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {r : ℝ} (hr1 : 1 < r) {g : ℕ → α → ℝ} {B : ℝ}
    (hg_mem : ∀ n, MemLp (g n) (ENNReal.ofReal r) ν)
    (hg_bd : ∀ n, eLpNorm (g n) (ENNReal.ofReal r) ν ≤ ENNReal.ofReal B) :
    ∃ (φ : ℕ → ℕ) (hLim : Lp ℝ (ENNReal.ofReal r) ν), StrictMono φ ∧
      ∀ ψ₀ : α → ℝ, MemLp ψ₀ ∞ ν →
        Tendsto (fun j ↦ ∫ x, g (φ j) x * ψ₀ x ∂ν) atTop
          (𝓝 (∫ x, (hLim : α → ℝ) x * ψ₀ x ∂ν)) := by
  set p : ℝ≥0∞ := ENNReal.ofReal r; have hp : 1 < p := ENNReal.one_lt_ofReal.mpr hr1
  set p' : ℝ≥0∞ := ENNReal.conjExponent p
  have hconj : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent hp.le
  have : Fact (1 ≤ p) := ⟨hp.le⟩; have : p'.HolderConjugate p := hconj.symm
  have : Fact (1 ≤ p') := ⟨by rw [hconj.conj_eq]; exact le_self_add⟩
  have hrefl := Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (p := p) (μ := ν)
    hp ENNReal.ofReal_ne_top
  have hseq_mem : ∀ n, toWeakSpace ℝ (Lp ℝ p ν) ((hg_mem n).toLp (g n)) ∈
      toWeakSpace ℝ (Lp ℝ p ν) '' closedBall 0 (max B 0) := fun n ↦ by
    refine mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ?_)
    rw [Lp.norm_def, eLpNorm_congr_ae (hg_mem n).coeFn_toLp]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hg_bd n).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))
    rwa [ENNReal.toReal_ofReal (le_max_right B 0)] at htr
  obtain ⟨_, ⟨hLim, _, rfl⟩, φ, hφ_mono, hφ_lim⟩ := (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : Lp ℝ p ν) (max B 0))) hseq_mem
  refine ⟨φ, hLim, hφ_mono, fun ψ₀ hψ₀ ↦ ?_⟩
  have hψ₀' : MemLp ψ₀ p' ν := hψ₀.mono_exponent le_top
  have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_lim)
    (Lp.toDual ℝ ν p' p (hψ₀'.toLp ψ₀))
  have hdual {w : Lp ℝ p ν} {u : α → ℝ} (hw : (w : α → ℝ) =ᵐ[ν] u) :
      Lp.toDual ℝ ν p' p (hψ₀'.toLp ψ₀) w = ∫ x, u x * ψ₀ x ∂ν := by
    rw [Lp.toDual_apply]; exact integral_congr_ae (hψ₀'.coeFn_toLp.mp (hw.mono fun _ h1 h2 ↦ by
      dsimp only; rw [h1, h2, mul_comm]))
  rw [hdual EventuallyEq.rfl] at hev
  exact hev.congr fun j ↦ hdual (hg_mem (φ j)).coeFn_toLp

private lemma exists_subseq_weak_tendsto_of_uniform_eLpNorm_lt
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {qMax : ℝ} (hqMax : 1 < qMax) {g : ℕ → α → ℝ}
    (hbdd : ∀ r : ℝ, 1 ≤ r → r < qMax →
      ∃ B : ℝ, 0 < B ∧ ∀ n, MemLp (g n) (ENNReal.ofReal r) ν ∧
        eLpNorm (g n) (ENNReal.ofReal r) ν ≤ ENNReal.ofReal B) :
    ∃ (φ : ℕ → ℕ) (gLim : α → ℝ), StrictMono φ ∧ Measurable gLim ∧
      (∀ q : ℝ, 1 ≤ q → q < qMax → MemLp gLim (ENNReal.ofReal q) ν ∧
        ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : α → ℝ}, MemLp ψ q' ν →
          Tendsto (fun j ↦ ∫ x, g (φ j) x * ψ x ∂ν) atTop (𝓝 (∫ x, gLim x * ψ x ∂ν))) := by
  set q₀ : ℝ := (1 + qMax) / 2; have hq₀ : 1 < q₀ := by dsimp only [q₀]; linarith
  obtain ⟨B₀, _, hB₀⟩ := hbdd q₀ hq₀.le (by dsimp only [q₀]; linarith)
  obtain ⟨φ, gLim_lp, hφ_mono, hweak_lp⟩ := exists_subseq_weak_top_of_uniform_eLpNorm hq₀
    (fun n ↦ (hB₀ n).1) (fun n ↦ (hB₀ n).2)
  let gLim : α → ℝ := (Lp.aestronglyMeasurable gLim_lp).aemeasurable.mk gLim_lp
  have hgLim_ae : (gLim_lp : α → ℝ) =ᵐ[ν] gLim :=
    (Lp.aestronglyMeasurable gLim_lp).aemeasurable.ae_eq_mk
  have hweak₀ (ψ₀ : α → ℝ) (hψ₀ : MemLp ψ₀ ∞ ν) :
      Tendsto (fun j ↦ ∫ x, g (φ j) x * ψ₀ x ∂ν) atTop (𝓝 (∫ x, gLim x * ψ₀ x ∂ν)) := by
    rw [integral_congr_ae (hgLim_ae.symm.mono fun x hx ↦ congrArg (· * ψ₀ x) hx)]
    exact hweak_lp ψ₀ hψ₀
  have hgLim_r (r : ℝ) (hr1 : 1 < r) (hr_lt : r < qMax) : MemLp gLim (ENNReal.ofReal r) ν := by
    obtain ⟨_, _, hB_r⟩ := hbdd r hr1.le hr_lt
    obtain ⟨ψ, h_r, hψ_mono, hψ_weak⟩ := exists_subseq_weak_top_of_uniform_eLpNorm hr1
      (fun j ↦ (hB_r (φ j)).1) (fun j ↦ (hB_r (φ j)).2)
    refine (Lp.memLp h_r).ae_eq (Integrable.ae_eq_of_forall_setIntegral_eq gLim (h_r : α → ℝ)
      (((Lp.memLp gLim_lp).ae_eq hgLim_ae).integrable (ENNReal.one_lt_ofReal.mpr hq₀).le)
      ((Lp.memLp h_r).integrable (ENNReal.one_lt_ofReal.mpr hr1).le) fun s hs hνs ↦ ?_).symm
    let ind₀ : α → ℝ := s.indicator (fun _ ↦ 1)
    have hind₀ : MemLp ind₀ ∞ ν := memLp_indicator_const ∞ hs.nullMeasurableSet 1 (Or.inr hνs.ne)
    have hind_eq (w : α → ℝ) : ∫ x, w x * ind₀ x ∂ν = ∫ x in s, w x ∂ν := by
      rw [← integral_indicator hs]; congr 1; ext x; by_cases hx : x ∈ s <;> simp [ind₀, hx]
    have huniq := tendsto_nhds_unique ((hweak₀ ind₀ hind₀).comp hψ_mono.tendsto_atTop)
      (hψ_weak ind₀ hind₀)
    rwa [hind_eq gLim, hind_eq (h_r : α → ℝ)] at huniq
  refine ⟨φ, gLim, hφ_mono, (Lp.aestronglyMeasurable gLim_lp).aemeasurable.measurable_mk,
    fun q hq1 hq_lt ↦ ?_⟩
  set r : ℝ := (q + qMax) / 2; have hqr : q < r := by dsimp only [r]; linarith
  obtain ⟨_, _, hB_r⟩ := hbdd r (hq1.trans_lt hqr).le (by dsimp only [r]; linarith)
  have hgLim_r' := hgLim_r r (hq1.trans_lt hqr) (by dsimp only [r]; linarith)
  exact ⟨hgLim_r'.mono_exponent (ENNReal.ofReal_le_ofReal hqr.le), fun {q'} _ {ψ} hψ ↦
    tendsto_integral_mul_of_uniform_eLpNorm hq1 hqr (fun j ↦ (hB_r (φ j)).1)
      (fun j ↦ (hB_r (φ j)).2) hgLim_r' hweak₀ hψ⟩

end WeakPairing

/-! ### 2. Almost Everywhere Convergence of `u_{p_n}` via `θ(u_{p_n})` -/

section AeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def thetaMap (t : ℝ) : ℝ := max t 0 / (1 + max t 0)
private lemma thetaMap_of_nonpos {t : ℝ} (ht : t ≤ 0) : thetaMap t = 0 := by
  simp [thetaMap, max_eq_right ht]
private lemma thetaMap_nonneg (t : ℝ) : 0 ≤ thetaMap t := by dsimp only [thetaMap]; positivity
private lemma thetaMap_lt_one (t : ℝ) : thetaMap t < 1 := by
  dsimp only [thetaMap]; rw [div_lt_one (by linarith [le_max_right t 0])]; linarith
private lemma thetaMap_mono : Monotone thetaMap := fun a b hab ↦ by
  dsimp only [thetaMap]; have ha := le_max_right a 0; have hb := le_max_right b 0
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [max_le_max_right 0 hab]

private lemma lipschitzWith_thetaMap : LipschitzWith 1 thetaMap :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    wlog hab : a ≤ b generalizing a b
    · simpa only [dist_comm] using this b a (le_of_not_ge hab)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonpos (sub_nonpos.mpr (thetaMap_mono hab)), abs_of_nonpos (sub_nonpos.mpr hab),
      neg_sub, neg_sub]
    dsimp only [thetaMap]; have ha := le_max_right a 0; have hb := le_max_right b 0
    rw [show max b 0 / (1 + max b 0) - max a 0 / (1 + max a 0) =
        (max b 0 - max a 0) / ((1 + max a 0) * (1 + max b 0)) by
      field_simp [(by linarith : (0 : ℝ) < 1 + max a 0).ne',
        (by linarith : (0 : ℝ) < 1 + max b 0).ne']; ring]
    refine (div_le_self (sub_nonneg.mpr (max_le_max_right 0 hab)) (by nlinarith)).trans ?_
    have hmax := abs_max_sub_max_le_abs a b 0
    rwa [abs_of_nonpos (sub_nonpos.mpr (max_le_max_right 0 hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub] at hmax

private lemma min_eq_neg_max_neg (k x : ℝ) : min k x = -max (-x) (-k) := by
  rcases le_total k x with h | h <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, neg_le_neg, h, neg_neg]

private lemma lipschitzWith_symmTrunc (k : ℝ) : LipschitzWith 1 (PDE.symmTrunc k) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, PDE.symmTrunc_def]
    rw [max_comm (-k) (min k a), max_comm (-k) (min k b)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [min_eq_neg_max_neg, min_eq_neg_max_neg, neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [neg_sub_neg, abs_sub_comm])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fracPLaplaceIntegrand_comp_self_le {p : ℝ} (hp : 1 < p) (s : ℝ)
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ) {L : ℝ≥0} (hφ_lip : LipschitzWith L φ)
    (hL1 : L ≤ 1) (u : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s (fun x ↦ φ (u x)) (fun x ↦ φ (u x)) z ≤
      fracPLaplaceIntegrand p s u (fun x ↦ φ (u x)) z := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  wlog h : u z.2 ≤ u z.1 generalizing z
  · simpa only [fracPLaplaceIntegrand_swap] using this z.swap (le_of_not_ge h)
  rw [fracPLaplaceIntegrand_self_eq_rpow_div hp, fracPLaplaceIntegrand_eq_porosityPhi]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hlip : |φ (u z.1) - φ (u z.2)| ≤ |u z.1 - u z.2| := by
    have := hφ_lip.dist_le_mul (u z.1) (u z.2); rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_of_le_one_left (abs_nonneg _) hL1)
  have hφ := hφ_mono h
  calc |φ (u z.1) - φ (u z.2)| ^ p
      = |φ (u z.1) - φ (u z.2)| ^ (p - 1) * (φ (u z.1) - φ (u z.2)) := by
        rcases hφ.eq_or_lt with heq | hlt
        · simp [heq, Real.zero_rpow (zero_lt_one.trans hp).ne']
        · rw [abs_of_pos (sub_pos.mpr hlt), ← Real.rpow_add_one (sub_pos.mpr hlt).ne']; ring_nf
    _ ≤ |u z.1 - u z.2| ^ (p - 1) * (φ (u z.1) - φ (u z.2)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hlip hp1.le)
          (sub_nonneg.mpr hφ)
    _ = PaperLib.PDE.porosityPhi (p - 1) (u z.1 - u z.2) * (φ (u z.1) - φ (u z.2)) := by
        rw [PaperLib.PDE.porosityPhi_eq_rpow_of_nonneg hp1 (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]

private lemma memWspZero_thetaMap_le [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    (hs1 : s < 1) {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f u : E → ℝ} (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) :
    MemWspZero p s Ω (fun x ↦ thetaMap (u x)) ∧
      gagliardoEnergy p s Set.univ (fun x ↦ thetaMap (u x)) ≤
        ENNReal.ofReal (∫ x in Ω, |f x| ∂volume) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let u' := hu.aemeasurable.mk u; have hu'_m : Measurable u' := hu.aemeasurable.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu.aemeasurable.ae_eq_mk
  let ψ : ℕ → ℝ → ℝ := fun m t ↦ thetaMap (PDE.symmTrunc ((m : ℝ) + 1) t)
  have hψ_m (m : ℕ) : gagliardoEnergy p s Set.univ (fun x ↦ ψ m (u x)) ≤
      ENNReal.ofReal (∫ x in Ω, |f x| ∂volume) := by
    have hmono : Monotone (ψ m) := thetaMap_mono.comp (PDE.symmTrunc_mono _)
    have h0 : ψ m 0 = 0 := by
      dsimp only [ψ]; rw [PDE.symmTrunc_zero_right (by positivity), thetaMap_of_nonpos le_rfl]
    have hlip : LipschitzWith 1 (ψ m) := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [ψ] using (lipschitzWith_thetaMap.comp (lipschitzWith_symmTrunc _)).dist_le_mul a b
    have hwsp : MemWspZero p s Ω (fun x ↦ ψ m (u x)) := memWspZero_comp_symmTrunc hp0.le
      (hu.memWspZero_symmTrunc (k := (m : ℝ) + 1) (by positivity)) h0 hlip fun t ↦ by
        dsimp only [ψ]; rw [PDE.symmTrunc_eq_self (PDE.abs_symmTrunc_le (by positivity) t)]
    obtain ⟨hint_u, hint_f, heq⟩ := hu.integral_eq_comp_of_monotone hp hs0 hs1 hΩ hb hf hmono h0
      hlip (cLo := 0) (cHi := thetaMap ((m : ℝ) + 1)) (R := (m : ℝ) + 1) le_rfl
      (thetaMap_nonneg _) (by positivity)
      (fun t ht ↦ by dsimp only [ψ]; rw [PDE.symmTrunc_of_le (by positivity) ht])
      (fun t ht ↦ by dsimp only [ψ]; rw [PDE.symmTrunc_of_le_neg (by positivity) ht,
        thetaMap_of_nonpos (by linarith)])
    have hint_self := (integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hwsp)
      (memWspZero_aemeasurable hwsp) hwsp.memWsp_univ.gagliardoEnergy_ne_top
      hwsp.memWsp_univ.gagliardoEnergy_ne_top).integrableOn (s := nonlocalComplement Ω)
    have hsemi_le : (gagliardoSeminorm p s Set.univ (fun x ↦ ψ m (u x))) ^ p ≤
        ∫ x in Ω, |f x| ∂volume := by
      calc _ = ∫ z, fracPLaplaceIntegrand p s (fun x ↦ ψ m (u x)) (fun x ↦ ψ m (u x)) z
              ∂(volume.prod volume) := (integral_fracPLaplaceIntegrand_self hp
                (memWspZero_aemeasurable hwsp) hwsp.memWsp_univ.gagliardoEnergy_ne_top).symm
        _ = ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s (fun x ↦ ψ m (u x))
              (fun x ↦ ψ m (u x)) z ∂(volume.prod volume) :=
            (setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral p s Ω _
              hwsp.ae_eq_zero_compl).symm
        _ ≤ ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u (fun x ↦ ψ m (u x)) z
              ∂(volume.prod volume) :=
            integral_mono hint_self hint_u
              (fracPLaplaceIntegrand_comp_self_le hp s hmono hlip le_rfl u)
        _ = ∫ x in Ω, f x * ψ m (u x) ∂volume := heq
        _ ≤ ∫ x in Ω, |f x| ∂volume := integral_mono hint_f hf.abs fun x ↦
            (le_abs_self _).trans <| by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
                ⟨by linarith [thetaMap_nonneg (PDE.symmTrunc ((m : ℝ) + 1) (u x))],
                  (thetaMap_lt_one _).le⟩)
    rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hsemi_le
    rw [← ENNReal.ofReal_toReal hwsp.memWsp_univ.gagliardoEnergy_ne_top]
    exact ENNReal.ofReal_le_ofReal hsemi_le
  let K : (E → ℝ) → E × E → ℝ≥0∞ :=
    fun v z ↦ ‖v z.1 - v z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  have hm_K (v : E → ℝ) (hv : Measurable v) : Measurable (K v) :=
    (((hv.comp measurable_fst).sub (hv.comp measurable_snd)).eNorm.pow_const p).div
      ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _)
  have hθ_cont : Continuous thetaMap := lipschitzWith_thetaMap.continuous
  have hψ_cont (m : ℕ) : Continuous (ψ m) := hθ_cont.comp (PDE.continuous_symmTrunc ((m : ℝ) + 1))
  have h_prod (v : E → ℝ) (hv : Measurable v) :
      ∫⁻ z, K v z ∂(volume.prod volume) = gagliardoEnergy p s Set.univ v := by
    rw [gagliardoEnergy_def, Measure.restrict_univ]; exact lintegral_prod _ (hm_K v hv).aemeasurable
  have hgag_le : gagliardoEnergy p s Set.univ (fun x ↦ thetaMap (u x)) ≤
      ENNReal.ofReal (∫ x in Ω, |f x| ∂volume) := by
    have hlim_eq (z : E × E) : K (fun x ↦ thetaMap (u' x)) z ≤
        liminf (fun m ↦ K (fun x ↦ ψ m (u' x)) z) atTop := by
      obtain ⟨M₁, hM₁⟩ := exists_nat_ge |u' z.1|; obtain ⟨M₂, hM₂⟩ := exists_nat_ge |u' z.2|
      refine (tendsto_atTop_of_eventually_const (i₀ := max M₁ M₂) fun m hm ↦ ?_).liminf_eq.ge
      have hm' (k : ℕ) (hk : k ≤ max M₁ M₂) : (k : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast hk.trans (hm.trans (Nat.le_succ m))
      dsimp only [K, ψ]; rw [PDE.symmTrunc_eq_self (hM₁.trans (hm' M₁ (le_max_left _ _))),
        PDE.symmTrunc_eq_self (hM₂.trans (hm' M₂ (le_max_right _ _)))]
    rw [gagliardoEnergy_congr_ae (show (fun x ↦ thetaMap (u x)) =ᵐ[volume.restrict Set.univ]
          fun x ↦ thetaMap (u' x) from by
            rw [Measure.restrict_univ]; exact hu_ae.mono fun _ hx ↦ congrArg thetaMap hx),
      ← h_prod (fun x ↦ thetaMap (u' x)) (hθ_cont.measurable.comp hu'_m)]
    refine (lintegral_mono hlim_eq).trans ((lintegral_liminf_le' (fun m ↦
      (hm_K _ ((hψ_cont m).measurable.comp hu'_m)).aemeasurable)).trans (liminf_le_of_frequently_le
        (Eventually.frequently (Eventually.of_forall fun m ↦ ?_))))
    rw [h_prod (ψ m ∘ u') ((hψ_cont m).measurable.comp hu'_m), gagliardoEnergy_congr_ae
      (show (ψ m ∘ u') =ᵐ[volume.restrict Set.univ] fun x ↦ ψ m (u x) from by
        rw [Measure.restrict_univ]; exact hu_ae.symm.mono fun _ hx ↦ congrArg (ψ m) hx)]
    exact hψ_m m
  have hθ_compl : ∀ᵐ x ∂volume.restrict Ωᶜ, thetaMap (u x) = 0 :=
    hu.ae_eq_zero_compl.mono fun x hx ↦ by simp [hx, thetaMap_of_nonpos le_rfl]
  have hθ_lp : MemLp (fun x ↦ thetaMap (u x)) (ENNReal.ofReal p) (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    refine ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr
      (memLp_const (1 : ℝ))).mono (hθ_cont.measurable.comp_aemeasurable
        hu.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_imp_of_ae_restrict hθ_compl] with x hxc
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx, Real.norm_eq_abs, abs_one]
      exact abs_le.mpr ⟨by linarith [thetaMap_nonneg (u x)], (thetaMap_lt_one (u x)).le⟩
    · simp [hx, hxc hx]
  exact ⟨(memWspZero_iff p s Ω _).mpr ⟨(memWsp_iff p s Set.univ _).mpr
    ⟨hθ_lp, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgag_le⟩, hθ_compl⟩, hgag_le⟩

private lemma exists_subseq_ae_tendsto_ereal [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ n, 1 < p n) (hp_lim : Tendsto p atTop (𝓝 1))
    {uSeq : ℕ → E → ℝ} (hu : ∀ n, IsRenormalizedFracPLaplaceSol (p n) s Ω f (uSeq n)) :
    ∃ (φ₁ : ℕ → ℕ) (u : E → EReal),
      StrictMono φ₁ ∧ Measurable u ∧ (∀ x : E, 0 ≤ u x) ∧ (∀ x ∈ Ωᶜ, u x = 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq (φ₁ j) x : EReal)) atTop (𝓝 (u x)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := (hp_lim.eventually (Iio_mem_nhds one_lt_two)).exists_forall_of_atTop
  obtain ⟨C, hC_pos, hC⟩ := lem_3_1_memWspZero_one (E := E) hΩ.measurableSet hb
    (half_pos hs0) (half_lt_self hs0) hs1
  let wSeq : ℕ → E → ℝ := fun n x ↦ thetaMap (uSeq (n + N₀) x)
  have hw_props (n : ℕ) : MemWspZero 1 (s / 2) Ω (wSeq n) ∧
      gagliardoSeminorm 1 (s / 2) Set.univ (wSeq n) ≤ C * (∫ x in Ω, |f x| ∂volume) + C := by
    obtain ⟨hwsp, hgag⟩ := memWspZero_thetaMap_le (hp1 (n + N₀)) hs0 hs1 hΩ hb hf (hu (n + N₀))
    obtain ⟨hw1, hsem⟩ := hC (p (n + N₀)) (hp1 (n + N₀)) (hN₀ (n + N₀) (Nat.le_add_left _ _))
      (wSeq n) hwsp
    have h_pow_le : gagliardoSeminorm (p (n + N₀)) s Set.univ (wSeq n) ^ p (n + N₀) ≤
        ∫ x in Ω, |f x| ∂volume := by
      rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel (zero_lt_one.trans (hp1 _)).ne', Real.rpow_one]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgag).trans_eq
        (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _))
    exact ⟨hw1, hsem.trans (by linarith [mul_le_mul_of_nonneg_left h_pow_le hC_pos.le])⟩
  obtain ⟨v₀, φ₀, hv₀_lp, hv₀_compl, hφ₀_mono, _, hφ₀_ae⟩ :=
    exists_subseq_tendsto_lp_and_ae_of_memWspZero hb le_rfl (half_pos hs0)
      ((half_lt_self hs0).trans hs1) (fun n ↦ (hw_props n).1) (fun n ↦ (hw_props n).2)
  let φ₁ : ℕ → ℕ := fun j ↦ φ₀ j + N₀
  have hv₀_m : AEMeasurable v₀ volume := hv₀_lp.aestronglyMeasurable.aemeasurable
  let v : E → ℝ := fun x ↦ if x ∈ Ω then min (max (hv₀_m.mk v₀ x) 0) 1 else 0
  have hv_meas : Measurable v := Measurable.ite hΩ.measurableSet
    ((hv₀_m.measurable_mk.max measurable_const).min measurable_const) measurable_const
  let u : E → EReal := fun x ↦ if v x = 1 then (⊤ : EReal) else ((v x / (1 - v x) : ℝ) : EReal)
  have hu_meas : Measurable u := Measurable.ite (hv_meas (MeasurableSet.singleton 1))
    measurable_const (continuous_coe_real_ereal.measurable.comp
      (hv_meas.div (measurable_const.sub hv_meas)))
  have hvr (x : E) : 0 ≤ v x ∧ v x ≤ 1 := by
    dsimp only [v]; split_ifs
    · exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hu_nn (x : E) : 0 ≤ u x := by
    dsimp only [u]; split_ifs
    exacts [le_top, EReal.coe_nonneg.mpr (div_nonneg (hvr x).1 (sub_nonneg.mpr (hvr x).2))]
  have hu_compl : ∀ x ∈ Ωᶜ, u x = 0 := fun x hx ↦ by
    have hvx : v x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
    dsimp only [u]; rw [hvx]; norm_num
  have hae_nn : ∀ᵐ x ∂volume, ∀ j : ℕ, 0 ≤ uSeq (φ₁ j) x :=
    ae_all_iff.mpr fun j ↦ (hu (φ₁ j)).ae_nonneg (hp1 _) hs0 hs1 hΩ hb hf hf_nn
  have hae_v : ∀ᵐ x ∂volume, Tendsto (fun j ↦ thetaMap (uSeq (φ₁ j) x)) atTop (𝓝 (v x)) := by
    filter_upwards [hφ₀_ae, hv₀_m.ae_eq_mk, ae_imp_of_ae_restrict hv₀_compl] with x ht hmk hc
    have hv_eq : v x = v₀ x := by
      dsimp only [v]; by_cases hx : x ∈ Ω
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ← hmk,
          max_eq_left (ge_of_tendsto ht (Eventually.of_forall fun _ ↦ thetaMap_nonneg _)),
          min_eq_left (le_of_tendsto ht (Eventually.of_forall fun _ ↦ (thetaMap_lt_one _).le))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), hc hx]
    rwa [hv_eq]
  refine ⟨φ₁, u, fun _ _ h ↦ Nat.add_lt_add_right (hφ₀_mono h) N₀, hu_meas, hu_nn, hu_compl, ?_⟩
  filter_upwards [hae_v, hae_nn] with x hx_v hx_nn
  by_cases h1 : v x = 1
  · dsimp only [u]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), EReal.tendsto_nhds_top_iff_real]
    intro M; set M' : ℝ := max M 0
    have hδ_lt : M' / (1 + M') < 1 :=
      (div_lt_one (by linarith [le_max_right M 0])).mpr (by linarith)
    filter_upwards [hx_v.eventually (Ioi_mem_nhds (by rwa [h1]))] with j hj
    dsimp only [thetaMap] at hj; rw [max_eq_left (hx_nn j),
      div_lt_div_iff₀ (by linarith [le_max_right M 0]) (by linarith [hx_nn j])] at hj
    exact EReal.coe_lt_coe_iff.mpr ((le_max_left M 0).trans_lt (by linarith))
  · dsimp only [u]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    refine (continuous_coe_real_ereal.tendsto _).comp ((hx_v.div (tendsto_const_nhds.sub hx_v)
      (sub_ne_zero.mpr (Ne.symm h1))).congr fun j ↦ ?_)
    change thetaMap (uSeq (φ₁ j) x) / (1 - thetaMap (uSeq (φ₁ j) x)) = uSeq (φ₁ j) x
    dsimp only [thetaMap]; rw [max_eq_left (hx_nn j)]
    field_simp [(by linarith [hx_nn j] : (0 : ℝ) < 1 + uSeq (φ₁ j) x).ne']; ring

end AeConvergence

/-! ### 3. Theorem 3.4: Subsequential Convergence and Flux Construction -/

section Theorem34

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_uniform_Ioc_bound_of_tendsto_one [Nontrivial E] {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {p : ℕ → ℝ} (hp1 : ∀ n, 1 < p n)
    (hsp : ∀ n, s * p n < (Module.finrank ℝ E : ℝ)) (hp_lim : Tendsto p atTop (𝓝 1)) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ s * p₀ < (Module.finrank ℝ E : ℝ) ∧ ∀ n, p n ∈ Set.Ioc 1 p₀ := by
  set N : ℕ := Module.finrank ℝ E; set L : ℝ := (1 + (N : ℝ) / s) / 2
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  have hL1 : 1 < L := by
    have := (one_lt_div hs0).mpr hsN; change 1 < (1 + (N : ℝ) / s) / 2; linarith
  have hsL : s * L < (N : ℝ) := by
    rw [show s * L = (s + (N : ℝ)) / 2 by dsimp only [L]; field_simp [hs0.ne']]; linarith
  obtain ⟨N₀, hN₀⟩ := (hp_lim.eventually (Iio_mem_nhds hL1)).exists_forall_of_atTop
  set S_p : Finset ℝ := insert L ((Finset.range N₀).image p)
  set p₀ : ℝ := S_p.max' (Finset.insert_nonempty _ _)
  have hLp₀ : L ≤ p₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hsp₀ : s * p₀ < (N : ℝ) := by
    rcases Finset.mem_insert.mp (S_p.max'_mem (Finset.insert_nonempty _ _)) with h | h
    · rw [show p₀ = L from h]; exact hsL
    · rcases Finset.mem_image.mp h with ⟨n, _, hn⟩; rw [show p₀ = p n from hn.symm]; exact hsp n
  refine ⟨p₀, hL1.trans_le hLp₀, hsp₀, fun n ↦ ⟨hp1 n, (lt_or_ge n N₀).elim (fun hn ↦
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr hn)))) fun hn ↦ (hN₀ n hn).le.trans hLp₀⟩⟩

private lemma prod_swap_ae_eq_neg {Ω : Set E} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {p : ℕ → ℝ} {s : ℝ} {uSeq : ℕ → E → ℝ} {Zbar : E × E → ℝ}
    (hZ_mem : MemLp Zbar (ENNReal.ofReal 1) ((volume.prod volume).restrict (interactionStrip Ω)))
    (hZ_pair : ∀ {ψ : E × E → ℝ}, MemLp ψ ∞ ((volume.prod volume).restrict (interactionStrip Ω)) →
      Tendsto (fun j ↦ ∫ z in interactionStrip Ω, fracFlux (p j) s (uSeq j) z * ψ z
        ∂(volume.prod volume)) atTop
        (𝓝 (∫ z in interactionStrip Ω, Zbar z * ψ z ∂(volume.prod volume)))) :
    Zbar =ᵐ[(volume.prod volume).restrict (interactionStrip Ω)] fun z ↦ -Zbar z.swap := by
  let μ₂ : Measure (E × E) := volume.prod volume
  let ν_A : Measure (E × E) := μ₂.restrict (interactionStrip Ω)
  have hA_meas : MeasurableSet (interactionStrip Ω) := measurableSet_interactionStrip hΩ
  have : IsFiniteMeasure ν_A := isFiniteMeasure_restrict.mpr (measure_interactionStrip_lt_top hb).ne
  have hswap_meas : MeasurePreserving (MeasurableEquiv.prodComm (α := E) (β := E)) ν_A ν_A := by
    refine ⟨MeasurableEquiv.prodComm.measurable, Measure.ext fun T hT ↦ ?_⟩
    change (Measure.map Prod.swap ν_A) T = ν_A T
    rw [Measure.map_apply measurable_swap hT, Measure.restrict_apply (measurable_swap hT),
      Measure.restrict_apply hT, ← preimage_swap_interactionStrip Ω, ← Set.preimage_inter,
      ← Measure.map_apply measurable_swap (hT.inter hA_meas), Measure.prod_swap,
      preimage_swap_interactionStrip Ω]
  have hZ_int : Integrable Zbar ν_A := by rwa [← memLp_one_iff_integrable, ← ENNReal.ofReal_one]
  refine Integrable.ae_eq_of_forall_setIntegral_eq Zbar (fun z ↦ -Zbar z.swap)
    hZ_int (hswap_meas.integrable_comp_of_integrable hZ_int).neg fun S hS _ ↦ ?_
  let ψ : E × E → ℝ := S.indicator (fun _ ↦ 1)
  have hψ_top : MemLp ψ ∞ ν_A :=
    memLp_indicator_const ∞ hS.nullMeasurableSet 1 (Or.inr (measure_ne_top ν_A S))
  have hψswap_top : MemLp (fun z ↦ ψ z.swap) ∞ ν_A := by
    rw [show (fun z ↦ ψ z.swap) = (Prod.swap ⁻¹' S).indicator (fun _ ↦ 1) from by
      ext z; by_cases h : z.swap ∈ S <;> simp [ψ, h]]
    exact memLp_indicator_const ∞ (measurable_swap hS).nullMeasurableSet 1
      (Or.inr (measure_ne_top ν_A _))
  have hswap_int (F : E × E → ℝ) : -(∫ z in interactionStrip Ω, F z * ψ z.swap ∂μ₂) =
      ∫ z in interactionStrip Ω, (-F z.swap) * ψ z ∂μ₂ := by
    rw [← integral_neg, ← hswap_meas.integral_comp' (fun z ↦ (-F z.swap) * ψ z)]
    exact integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ by
      change -(F (x, y) * ψ (y, x)) = (-F (x, y)) * ψ (y, x); ring)
  have hswap_id (j : ℕ) : -(∫ z in interactionStrip Ω,
      fracFlux (p j) s (uSeq j) z * ψ z.swap ∂μ₂) =
      ∫ z in interactionStrip Ω, fracFlux (p j) s (uSeq j) z * ψ z ∂μ₂ :=
    (hswap_int _).trans (integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ by
      change (-fracFlux (p j) s (uSeq j) (y, x)) * ψ (x, y) = _
      rw [show fracFlux (p j) s (uSeq j) (y, x) = -fracFlux (p j) s (uSeq j) (x, y) from
        fracFlux_swap (p j) s (uSeq j) (x, y), neg_neg]))
  have hind_eq (w : E × E → ℝ) : ∫ z, w z * ψ z ∂ν_A = ∫ z in S, w z ∂ν_A := by
    rw [← integral_indicator hS]; congr 1; ext z; by_cases hz : z ∈ S <;> simp [ψ, hz]
  have huniq := tendsto_nhds_unique (hZ_pair hψ_top) ((hZ_pair hψswap_top).neg.congr hswap_id)
  rw [hswap_int Zbar] at huniq; rwa [hind_eq Zbar, hind_eq (fun z ↦ -Zbar z.swap)] at huniq

/-- **Theorem 3.4** (`\label{the3.4}`, `main.tex:513–638`): for `0 < s < 1`, bounded smooth
`Ω ⊆ E`, `0 ≤ f ∈ L¹(Ω)`, `p_n → 1⁺` (`1 < p_n`, `s p_n < N`), and renormalized solutions
`u_{p_n}`, extract a subsequence `φ`, limit `u : E → [0, +∞]`, and measurable antisymmetric
flux `Z` vanishing off `𝒞_Ω` and independent of `y ∈ Ω₀ᶜ` on `Ω`, with a.e. convergence and weak
`L^q` convergence (`1 ≤ q < N / (N - s)`) of `fracFlux` on `A_Ω` and `powerFlux` on `Ω`. -/
theorem the_3_4_subseq_convergence [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ n : ℕ, 1 < p n) (hsp : ∀ n : ℕ, s * p n < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1))
    {uSeq : ℕ → E → ℝ} (hu : ∀ n : ℕ, IsRenormalizedFracPLaplaceSol (p n) s Ω f (uSeq n)) :
    ∃ (φ : ℕ → ℕ) (u : E → EReal) (Z : E × E → ℝ),
      StrictMono φ ∧
      Measurable u ∧ (∀ x : E, 0 ≤ u x) ∧ (∀ x ∈ Ωᶜ, u x = 0) ∧
      Measurable Z ∧ (∀ x y : E, Z (x, y) = -Z (y, x)) ∧
      (∀ z ∈ (nonlocalComplement Ω)ᶜ, Z z = 0) ∧
      (∀ x ∈ Ω, ∀ y₁ ∈ (interactionNbr Ω)ᶜ, ∀ y₂ ∈ (interactionNbr Ω)ᶜ, Z (x, y₁) = Z (x, y₂)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq (φ j) x : EReal)) atTop (𝓝 (u x))) ∧
      (∀ q : ℝ, 1 ≤ q →
        q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
        MemLp Z (ENNReal.ofReal q) ((volume.prod volume).restrict (interactionStrip Ω)) ∧
        (1 < q → ∀ [Fact (1 ≤ ENNReal.ofReal q)]
          (hmem : ∀ j, MemLp (fracFlux (p (φ j)) s (uSeq (φ j))) (ENNReal.ofReal q)
            ((volume.prod volume).restrict (interactionStrip Ω)))
          (hZ : MemLp Z (ENNReal.ofReal q) ((volume.prod volume).restrict (interactionStrip Ω))),
          Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ (ENNReal.ofReal q)
            ((volume.prod volume).restrict (interactionStrip Ω)))
            ((hmem j).toLp (fracFlux (p (φ j)) s (uSeq (φ j))))) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℝ (ENNReal.ofReal q)
              ((volume.prod volume).restrict (interactionStrip Ω))) (hZ.toLp Z)))) ∧
        ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E × E → ℝ},
          MemLp ψ q' ((volume.prod volume).restrict (interactionStrip Ω)) →
          Tendsto (fun j ↦ ∫ z in interactionStrip Ω,
            fracFlux (p (φ j)) s (uSeq (φ j)) z * ψ z ∂(volume.prod volume)) atTop
            (𝓝 (∫ z in interactionStrip Ω, Z z * ψ z ∂(volume.prod volume)))) ∧
      (∀ y ∈ (interactionNbr Ω)ᶜ, ∀ q : ℝ, 1 ≤ q →
        q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
        MemLp (fun x ↦ Z (x, y)) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        (1 < q → ∀ [Fact (1 ≤ ENNReal.ofReal q)]
          (hmem : ∀ j, MemLp (fun x ↦ powerFlux (p (φ j)) (uSeq (φ j) x)) (ENNReal.ofReal q)
            (volume.restrict Ω))
          (hZ : MemLp (fun x ↦ Z (x, y)) (ENNReal.ofReal q) (volume.restrict Ω)),
          Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))
            ((hmem j).toLp (fun x ↦ powerFlux (p (φ j)) (uSeq (φ j) x)))) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))
              (hZ.toLp (fun x ↦ Z (x, y)))))) ∧
        ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E → ℝ},
          MemLp ψ q' (volume.restrict Ω) →
          Tendsto (fun j ↦ ∫ x in Ω, powerFlux (p (φ j)) (uSeq (φ j) x) * ψ x ∂volume) atTop
            (𝓝 (∫ x in Ω, Z (x, y) * ψ x ∂volume))) := by
  classical
  set N : ℕ := Module.finrank ℝ E; set qMax : ℝ := (N : ℝ) / ((N : ℝ) - s)
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  have hqMax_gt : 1 < qMax := (one_lt_div (sub_pos.mpr hsN)).mpr (by linarith)
  obtain ⟨φ₁, u, hφ₁_mono, hu_meas, hu_nn, hu_compl, hu_ae⟩ :=
    exists_subseq_ae_tendsto_ereal hs0 hs1 hΩ hb hf hf_nn hp1 hp_lim hu
  obtain ⟨p₀, hp₀_gt, hsp₀, hp₀_mem⟩ :=
    exists_uniform_Ioc_bound_of_tendsto_one hs0 hs1 hp1 hsp hp_lim
  let ν_A : Measure (E × E) := (volume.prod volume).restrict (interactionStrip Ω)
  have : IsFiniteMeasure ν_A := isFiniteMeasure_restrict.mpr (measure_interactionStrip_lt_top hb).ne
  obtain ⟨φ₂, Zbar, hφ₂_mono, hZbar_meas, hZbar_props⟩ :=
    exists_subseq_weak_tendsto_of_uniform_eLpNorm_lt hqMax_gt fun r hr1 hr_lt ↦
      let ⟨B, hB_pos, hB⟩ :=
        uniform_eLpNorm_fracFlux_le hs0 hs1 hp₀_gt hsp₀ hr1 hr_lt hΩ hb hf hf_nn
      ⟨B, hB_pos, fun k ↦ hB (p (φ₁ k)) (hp₀_mem (φ₁ k)) (uSeq (φ₁ k)) (hu (φ₁ k))⟩
  let ν_Ω : Measure E := volume.restrict Ω
  have : IsFiniteMeasure ν_Ω := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨φ₃, Zhat, hφ₃_mono, hZhat_meas, hZhat_props⟩ :=
    exists_subseq_weak_tendsto_of_uniform_eLpNorm_lt hqMax_gt fun r hr1 hr_lt ↦
      let ⟨B, hB_pos, hB⟩ :=
        uniform_eLpNorm_powerFlux_le hs0 hs1 hp₀_gt hsp₀ hr1 hr_lt hΩ hb hf hf_nn
      ⟨B, hB_pos, fun k ↦
        hB (p (φ₁ (φ₂ k))) (hp₀_mem (φ₁ (φ₂ k))) (uSeq (φ₁ (φ₂ k))) (hu (φ₁ (φ₂ k)))⟩
  let φ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ (φ₃ j))
  have hZbar_swap : Zbar =ᵐ[ν_A] fun z ↦ -Zbar z.swap := by
    obtain ⟨hZ1_mem, hZ1_pair⟩ := hZbar_props 1 le_rfl hqMax_gt
    have : (ENNReal.ofReal 1).HolderConjugate ∞ :=
      ENNReal.ofReal_one.symm ▸ ENNReal.HolderConjugate.one_top
    exact prod_swap_ae_eq_neg hΩ.measurableSet hb hZ1_mem fun {ψ} hψ ↦ hZ1_pair (q' := ∞) hψ
  let Z : E × E → ℝ := fun z ↦
    if z ∈ interactionStrip Ω then (Zbar z - Zbar z.swap) / 2
    else if z.1 ∈ Ω ∧ z.2 ∈ (interactionNbr Ω)ᶜ then Zhat z.1
    else if z.1 ∈ (interactionNbr Ω)ᶜ ∧ z.2 ∈ Ω then -Zhat z.2 else 0
  have hA_meas := measurableSet_interactionStrip hΩ.measurableSet
  have hN_meas := measurableSet_interactionNbr Ω
  have hZ_meas : Measurable Z := Measurable.ite hA_meas
    ((hZbar_meas.sub (hZbar_meas.comp measurable_swap)).div_const 2)
    (Measurable.ite (hΩ.measurableSet.prod hN_meas.compl) (hZhat_meas.comp measurable_fst)
      (Measurable.ite (hN_meas.compl.prod hΩ.measurableSet) (hZhat_meas.comp measurable_snd).neg
        measurable_const))
  have hZ_symm (x y : E) : Z (x, y) = -Z (y, x) := by
    dsimp only [Z]; by_cases hA : (x, y) ∈ interactionStrip Ω
    · have hAs : (y, x) ∈ interactionStrip Ω := swap_mem_interactionStrip.mpr hA
      simp only [hA, hAs, ite_true, Prod.swap]; ring
    · have hAs : (y, x) ∉ interactionStrip Ω := fun h ↦ hA (swap_mem_interactionStrip.mp h)
      simp only [hA, hAs, ite_false]
      by_cases hxy : x ∈ Ω ∧ y ∈ (interactionNbr Ω)ᶜ
      · have h1 : ¬(y ∈ Ω ∧ x ∈ (interactionNbr Ω)ᶜ) :=
          fun h ↦ hxy.2 (subset_interactionNbr Ω h.1)
        simp only [hxy, h1, ite_true, ite_false, and_self]; ring
      · by_cases hyx : y ∈ Ω ∧ x ∈ (interactionNbr Ω)ᶜ
        · simp only [hxy, hyx, ite_true, ite_false, and_self]
        · have hxy' : ¬(y ∈ (interactionNbr Ω)ᶜ ∧ x ∈ Ω) := fun h ↦ hxy ⟨h.2, h.1⟩
          have hyx' : ¬(x ∈ (interactionNbr Ω)ᶜ ∧ y ∈ Ω) := fun h ↦ hyx ⟨h.2, h.1⟩
          simp only [hxy, hyx, hxy', hyx', ite_false]; ring
  have hZ_compl : ∀ z ∈ (nonlocalComplement Ω)ᶜ, Z z = 0 := fun ⟨x, y⟩ hz ↦ by
    rw [mem_compl_iff, mem_nonlocalComplement, not_or] at hz
    have hA : (x, y) ∉ interactionStrip Ω := fun h ↦
      (mem_nonlocalComplement.mp (interactionStrip_subset_nonlocalComplement Ω h)).elim hz.1 hz.2
    dsimp only [Z]; simp only [hA, show ¬(x ∈ Ω ∧ y ∈ (interactionNbr Ω)ᶜ) from fun h ↦ hz.1 h.1,
      show ¬(x ∈ (interactionNbr Ω)ᶜ ∧ y ∈ Ω) from fun h ↦ hz.2 h.2, ite_false]
  have hZ_indep_val : ∀ x ∈ Ω, ∀ y ∈ (interactionNbr Ω)ᶜ, Z (x, y) = Zhat x := fun x hx y hy ↦ by
    have hA : (x, y) ∉ interactionStrip Ω := fun h ↦
      (mem_interactionStrip.mp h).elim (fun h ↦ hy h.2) (fun h ↦ hy (subset_interactionNbr Ω h.2))
    dsimp only [Z]; simp only [hA, hx, hy, ite_true, ite_false, and_self]
  have hZ_ae_A : Z =ᵐ[ν_A] Zbar := by
    filter_upwards [ae_restrict_mem hA_meas, hZbar_swap] with z hzA hsw
    dsimp only [Z]; simp only [hzA, ite_true, show Zbar z.swap = -Zbar z by rw [hsw, neg_neg]]; ring
  have hZ_ae_Ω : ∀ y ∈ (interactionNbr Ω)ᶜ, (fun x ↦ Z (x, y)) =ᵐ[ν_Ω] Zhat := fun y hy ↦
    (ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ hZ_indep_val x hx y hy
  refine ⟨φ, u, Z, hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono), hu_meas, hu_nn, hu_compl, hZ_meas,
    hZ_symm, hZ_compl, fun x hx y₁ hy₁ y₂ hy₂ ↦
      (hZ_indep_val x hx y₁ hy₁).trans (hZ_indep_val x hx y₂ hy₂).symm,
    hu_ae.mono (fun _ hx ↦ hx.comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop),
    fun q hq1 hq_lt ↦ ?_, fun y hy q hq1 hq_lt ↦ ?_⟩
  · obtain ⟨hZbar_mem, hZbar_pair⟩ := hZbar_props q hq1 hq_lt
    have hZ_pair : ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E × E → ℝ},
        MemLp ψ q' ν_A → Tendsto (fun j ↦ ∫ z in interactionStrip Ω,
          fracFlux (p (φ j)) s (uSeq (φ j)) z * ψ z ∂(volume.prod volume)) atTop
          (𝓝 (∫ z in interactionStrip Ω, Z z * ψ z ∂(volume.prod volume))) := fun {q'} _ {ψ} hψ ↦ by
      rw [← integral_congr_ae (hZ_ae_A.symm.mono fun z hz ↦ congrArg (· * ψ z) hz)]
      exact (hZbar_pair (q' := q') hψ).comp hφ₃_mono.tendsto_atTop
    refine ⟨hZbar_mem.ae_eq hZ_ae_A.symm, fun _ _ hmem hZ ↦
      tendsto_toWeakSpace_lp_of_forall_integral_mul_tendsto q hmem hZ hZ_pair, hZ_pair⟩
  · obtain ⟨hZhat_mem, hZhat_pair⟩ := hZhat_props q hq1 hq_lt
    have hZ_pair : ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E → ℝ},
        MemLp ψ q' ν_Ω → Tendsto (fun j ↦ ∫ x in Ω, powerFlux (p (φ j)) (uSeq (φ j) x) * ψ x
          ∂volume) atTop (𝓝 (∫ x in Ω, Z (x, y) * ψ x ∂volume)) := fun {q'} _ {ψ} hψ ↦ by
      rw [← integral_congr_ae ((hZ_ae_Ω y hy).symm.mono fun x hx ↦ congrArg (· * ψ x) hx)]
      exact hZhat_pair (q' := q') hψ
    refine ⟨hZhat_mem.ae_eq (hZ_ae_Ω y hy).symm, fun _ _ hmem hZ ↦
      tendsto_toWeakSpace_lp_of_forall_integral_mul_tendsto q hmem hZ hZ_pair, hZ_pair⟩

end Theorem34

end Papers.arxiv_2311_00218

end
end
