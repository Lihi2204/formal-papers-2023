module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17501.AdamsTraceAndLipschitz
public import Papers.arxiv_2303_17501.StokesRepresentation

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Euclidean.Plane
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Weighted Norms, Composite Trace Bound `(DRA)`, and Smooth $L^p(\mathbb{C})$ Term Bounds

This module defines the Japanese-bracket weighted $L^p(\mathbb{C})$ norm
$\|\langle \cdot \rangle^{-\varepsilon} f\|_{L^p(\mathbb{C})}$, proves the composite Adams
trace / adjoint Riesz potential estimate `\eqref{DRA}`, and establishes the $L^p(\mathbb{C})$ bounds
for terms $I, II, III$ and smooth compactly supported sources $u \in C_c^\infty(\mathbb{C})$ in
R. M. Brown, *An estimate arising in scattering theory* (`arXiv:2303.17501v1`), under standard
Lean axioms.

The density extension to general $L^p(\mathbb{C})$ inputs, the main unweighted ($2 < p < \infty$)
and weighted ($1 < p \le 2$, $\varepsilon > 2/p - 1$) estimates of `Theorem 1`,
and the $k = 0$ counterexample are formalized in `Papers.arxiv_2303_17501.ScatteringOperatorMain`.

## Main declarations

* `Papers.arxiv_2303_17501.japaneseBracket`: the Japanese bracket
  $\langle z \rangle = \sqrt{1 + \|z\|^2}$.
* `Papers.arxiv_2303_17501.weightedScatteringELpNorm`: the norm
  $\|\langle \cdot \rangle^{-\varepsilon} f\|_{L^p(\mathbb{C})}$ on
  $\langle \cdot \rangle^\varepsilon L^p(\mathbb{C})$.
* `Papers.arxiv_2303_17501.dual_rieszPotential_comp_rieszPotential_eLpNorm_le`: the composite
  Adams trace / adjoint Riesz potential bound `\eqref{DRA}` from `L^{\tilde p}(\mathbb{C})` to
  `L^p(\mathbb{C})`.
* `Papers.arxiv_2303_17501.abOperator_eLpNorm_le_of_contDiff_hasCompactSupport`: unified
  `L^{\tilde p}(\Omega) \to L^p(\mathbb{C})` bound for `abOperator Ω k` on smooth compactly
  supported inputs (`1 < \tilde p < 2`, `1/p = 1/\tilde p - 1/2`, `k \ne 0`).

## Source correspondence

* Japanese-bracket weighted Lebesgue space (`arXiv:2303.17501v1`, lines 92–93):
  `japaneseBracket`, `weightedScatteringELpNorm`.
* Equation `(DRA)` (`\|R^* \circ R f\|_{L^p} \le C(\tilde p) \|f\|_{L^{\tilde p}}`, lines 135–140):
  `dual_rieszPotential_comp_rieszPotential_eLpNorm_le`.
* Term estimates `I`, `II`, `III` on smooth inputs (lines 186–198):
  `abOperator_eLpNorm_le_of_contDiff_hasCompactSupport`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17501

open MeasureTheory Metric Set Filter Complex TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Real Topology ContDiff

/-! ### Section 1: Japanese-bracket weighted $L^p(\mathbb{C})$ norms -/

/-- **Japanese bracket** `⟨z⟩ = (1 + ‖z‖^2)^(1/2)` (`arXiv:2303.17501v1`, line 92). -/
def japaneseBracket (z : ℂ) : ℝ :=
  Real.sqrt (1 + ‖z‖ ^ 2)

theorem japaneseBracket_def (z : ℂ) : japaneseBracket z = Real.sqrt (1 + ‖z‖ ^ 2) := (rfl)

@[simp, grind =]
theorem japaneseBracket_apply (z : ℂ) : japaneseBracket z = Real.sqrt (1 + ‖z‖ ^ 2) := (rfl)

theorem one_le_japaneseBracket (z : ℂ) : 1 ≤ japaneseBracket z := by
  rw [japaneseBracket_apply]
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖z‖))

theorem japaneseBracket_pos (z : ℂ) : 0 < japaneseBracket z :=
  zero_lt_one.trans_le (one_le_japaneseBracket z)

theorem japaneseBracket_le_sqrt_two_mul_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    japaneseBracket z ≤ Real.sqrt 2 * ‖z‖ := by
  have h1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
  calc japaneseBracket z
      = Real.sqrt (1 + ‖z‖ ^ 2) := japaneseBracket_apply z
    _ ≤ Real.sqrt (2 * ‖z‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * ‖z‖ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (zero_le_one.trans hz)]

/-- Norm `‖f‖_{⟨·⟩^ε L^p(ℂ)} := ‖z ↦ ⟨z⟩^{-ε} f(z)‖_{L^p(ℂ)}` of the Japanese-bracket weighted
Lebesgue space `⟨·⟩^ε L^p(ℝ^2)` (`arXiv:2303.17501v1`, lines 92–93). -/
def weightedScatteringELpNorm (ε : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun z : ℂ ↦ (japaneseBracket z ^ (-ε)) • f z) p (volume : Measure ℂ)

theorem weightedScatteringELpNorm_def (ε : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedScatteringELpNorm ε p f =
      eLpNorm (fun z : ℂ ↦ (japaneseBracket z ^ (-ε)) • f z) p (volume : Measure ℂ) := (rfl)

@[simp, grind =]
theorem weightedScatteringELpNorm_apply (ε : ℝ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedScatteringELpNorm ε p f =
      eLpNorm (fun z : ℂ ↦ (japaneseBracket z ^ (-ε)) • f z) p (volume : Measure ℂ) := (rfl)

/-! ### Section 2: Equation `(DRA)` (`‖R^* ∘ R f‖_{L^p(ℂ)} ≤ C(p_tilde) ‖f‖_{L^{p_tilde}(ℂ)}`) -/

/-- **Composite Adams trace / adjoint Riesz estimate** (`arXiv:2303.17501v1`, equation `(DRA)`,
lines 135–140): if `μ` is an `SFinite` Borel measure on `ℂ` with linear ball growth
`μ (ball x ρ) ≤ M * ρ` (`0 ≤ M`), `1 < p_tilde < 2`, and `1 / p = 1 / p_tilde - 1 / 2`, then
composing `I_1 : L^{p_tilde}(ℂ) → L^r(μ)` (`1 / r = 2 / p_tilde - 1`) with its adjoint
`I_1^* : L^r(μ) → L^p(ℂ)` (`1 / p = 1 / p_tilde - 1 / 2`) yields a bounded map
`L^{p_tilde}(ℂ) → L^p(ℂ)` controlling any boundary multiplier `m : ℂ → ℂ` with `‖m‖ ≤ 1` a.e.-`μ`.
-/
theorem dual_rieszPotential_comp_rieszPotential_eLpNorm_le {μ : Measure ℂ} [SFinite μ]
    {M p_tilde p : ℝ} (hM : 0 ≤ M)
    (hgrowth : ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ → μ (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ (1 : ℝ)))
    (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hp_rel : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f m : ℂ → ℂ),
      MemLp f (ENNReal.ofReal p_tilde) volume →
      AEStronglyMeasurable m μ → (∀ᵐ x ∂μ, ‖m x‖ ≤ 1) →
      (∫⁻ z : ℂ,
          (∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 f x ∂μ) ^ p ∂volume) ^
        (1 / p) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume ∧
      AEStronglyMeasurable
        (fun z : ℂ ↦ ∫ x : ℂ, (m x * rieszPotentialOp f x) / (‖z - x‖ : ℂ) ∂μ) volume ∧
      eLpNorm (fun z : ℂ ↦ ∫ x : ℂ, (m x * rieszPotentialOp f x) / (‖z - x‖ : ℂ) ∂μ)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have h1p_pos : 0 < 1 / p_tilde - 1 / 2 := by
    rw [div_sub_div _ _ hp_tilde_pos.ne' two_ne_zero]
    exact div_pos (by linarith) (by positivity)
  have hp_pos : 0 < p := by
    have : 0 < 1 / p := hp_rel ▸ h1p_pos
    exact one_div_pos.mp this
  have hp_gt2 : 2 < p := by
    have hinv_lt : 1 / p_tilde < 1 := (div_lt_one hp_tilde_pos).mpr hp1
    have hlt : 1 / p < 1 / 2 := by linarith
    exact (one_div_lt_one_div hp_pos two_pos).mp hlt
  -- Forward trace exponent `r := p_tilde / (2 - p_tilde) > 1`:
  let r : ℝ := 1 * p_tilde / (2 - p_tilde)
  have h2_sub : 0 < 2 - p_tilde := sub_pos.mpr hp2
  have hr_gt1 : 1 < r := by
    dsimp [r]
    rw [one_mul, one_lt_div h2_sub]
    linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  -- Dual Adams exponent: choose `q_dual` with `HolderConjugate q_dual p`, so
  -- `1 / q_dual = 1 - 1 / p = 3 / 2 - 1 / p_tilde`, i.e. `q_dual ∈ (1, 2)`!
  let q_dual : ℝ := p / (p - 1)
  have hp_sub1 : 0 < p - 1 := by linarith
  have hq_conj : Real.HolderConjugate q_dual p := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [q_dual]; rw [one_lt_div hp_sub1]; linarith
    · dsimp [q_dual]; field_simp [hp_pos.ne', hp_sub1.ne']; ring
  have hq_gt1 : 1 < q_dual := hq_conj.lt
  have hq_pos : 0 < q_dual := zero_lt_one.trans hq_gt1
  have hq_inv : 1 / q_dual = 3 / 2 - 1 / p_tilde := by
    have hsum : 1 / q_dual + 1 / p = 1 := by
      simpa only [one_div] using hq_conj.inv_add_inv_eq_one
    linarith
  have hq_lt2 : q_dual < 2 := by
    have hgt : 1 / 2 < 1 / q_dual := by
      have : 1 / p_tilde < 1 := (div_lt_one hp_tilde_pos).mpr hp1
      linarith
    exact (one_div_lt_one_div two_pos hq_pos).mp hgt
  -- And let `s_dual := 1 * q_dual / (2 - q_dual)` be Adams's trace exponent for `q_dual`:
  let s_dual : ℝ := 1 * q_dual / (2 - q_dual)
  have h2_q : 0 < 2 - q_dual := sub_pos.mpr hq_lt2
  have hs_dual_gt1 : 1 < s_dual := by
    dsimp [s_dual]; rw [one_mul, one_lt_div h2_q]; linarith
  have hs_dual_pos : 0 < s_dual := zero_lt_one.trans hs_dual_gt1
  have hs_r_conj : Real.HolderConjugate s_dual r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hs_dual_gt1, ?_⟩
    have hs_inv : s_dual⁻¹ = 2 * (1 / q_dual) - 1 := by
      dsimp [s_dual]; rw [one_mul, inv_div]; field_simp [hq_pos.ne']
    have hr_inv : r⁻¹ = 2 * (1 / p_tilde) - 1 := by
      dsimp [r]; rw [one_mul, inv_div]; field_simp [hp_tilde_pos.ne']
    rw [hs_inv, hr_inv, hq_inv]
    ring
  obtain ⟨C₁, hC₁_pos, hAdams₁⟩ :=
    adams_rieszPotential_one_trace_eLpNorm_le le_rfl hM hgrowth hp1 hp2 (r := r) rfl
  obtain ⟨C₂, hC₂_pos, hDual₂⟩ :=
    dual_rieszPotential_measure_eLpNorm_le le_rfl hM hgrowth hq_gt1 hq_lt2
      (r := s_dual) rfl hq_conj hs_r_conj
  refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun f m hf hm hm_le ↦ ?_⟩
  have hI_eLp_le : eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal C₁ * eLpNorm f (ENNReal.ofReal p_tilde) volume :=
    hAdams₁ f hf.aestronglyMeasurable
  have hI_lt_top : eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r) μ < (∞ : ℝ≥0∞) :=
    hI_eLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  have hI_meas : AEMeasurable (TauCeti.rieszPotential volume 1 f) μ :=
    aemeasurable_rieszPotential_one hf.aestronglyMeasurable.aemeasurable.eNorm μ
  have hr_enn_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hI_ae_fin : ∀ᵐ x ∂μ, TauCeti.rieszPotential volume 1 f x ≠ (∞ : ℝ≥0∞) := by
    have hlint_lt : ∫⁻ x : ℂ, TauCeti.rieszPotential volume 1 f x ^ r ∂μ < (∞ : ℝ≥0∞) := by
      have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top
        hI_meas.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hr_pos.le] at heq
      simp_rw [eNorm_eq_self] at heq
      have hrpow_lt : (∫⁻ x : ℂ, TauCeti.rieszPotential volume 1 f x ^ r ∂μ) ^
          (1 / r) < (∞ : ℝ≥0∞) := heq ▸ hI_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hrpow_lt
      exact lt_irrefl _ hrpow_lt
    filter_upwards [ae_lt_top' (hI_meas.pow_const r) hlint_lt.ne] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hx
    exact lt_irrefl _ hx
  let g_pos : ℂ → ℂ := fun x ↦ (((TauCeti.rieszPotential volume 1 f x).toReal : ℝ) : ℂ)
  have hg_pos_enorm : (fun x ↦ ‖g_pos x‖ₑ) =ᵐ[μ] TauCeti.rieszPotential volume 1 f := by
    filter_upwards [hI_ae_fin] with x hx
    dsimp [g_pos]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  have hg_pos_asm : AEStronglyMeasurable g_pos μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hI_meas.ennreal_toReal).aestronglyMeasurable
  have hg_pos_eLp : eLpNorm g_pos (ENNReal.ofReal r) μ =
      eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top hg_pos_asm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top
        hI_meas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (hg_pos_enorm.mono fun x hx ↦ ?_)
    change ‖g_pos x‖ₑ ^ (ENNReal.ofReal r).toReal =
      ‖TauCeti.rieszPotential volume 1 f x‖ₑ ^ (ENNReal.ofReal r).toReal
    change ‖g_pos x‖ₑ = TauCeti.rieszPotential volume 1 f x at hx
    rw [hx, eNorm_eq_self]
  have hg_pos_mem : MemLp g_pos (ENNReal.ofReal r) μ :=
    memLp_iff.mpr (hg_pos_eLp.trans_lt hI_lt_top)
  obtain ⟨-, hpos_dual, -⟩ := hDual₂ hg_pos_mem
  have hpos_congr : ∀ z : ℂ,
      (∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 f x ∂μ) =
        ∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g_pos x‖ₑ ∂μ :=
    fun z ↦ lintegral_congr_ae (hg_pos_enorm.symm.mono fun x hx ↦ by
      change ‖z - x‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 f x =
        ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g_pos x‖ₑ
      change TauCeti.rieszPotential volume 1 f x = ‖g_pos x‖ₑ at hx
      rw [hx])
  have hbound1 :
      (∫⁻ z : ℂ,
          (∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 f x ∂μ) ^ p ∂volume) ^
        (1 / p) ≤
          ENNReal.ofReal (C₂ * C₁) * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
    simp_rw [hpos_congr]
    calc (∫⁻ z : ℂ, (∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g_pos x‖ₑ ∂μ) ^ p ∂volume) ^ (1 / p)
      _ ≤ ENNReal.ofReal C₂ * eLpNorm g_pos (ENNReal.ofReal r) μ := hpos_dual
      _ = ENNReal.ofReal C₂ * eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r) μ := by
          rw [hg_pos_eLp]
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * eLpNorm f (ENNReal.ofReal p_tilde) volume) :=
          mul_le_mul_right hI_eLp_le _
      _ = ENNReal.ofReal (C₂ * C₁) * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂_pos.le]
  let g_mult : ℂ → ℂ := fun x ↦ m x * rieszPotentialOp f x
  have hg_mult_asm : AEStronglyMeasurable g_mult μ :=
    hm.mul (aestronglyMeasurable_rieszPotentialOp hf.aestronglyMeasurable μ)
  have hg_mult_enorm_le : ∀ᵐ x ∂μ, ‖g_mult x‖ₑ ≤ ‖g_pos x‖ₑ := by
    filter_upwards [hm_le, hg_pos_enorm] with x hmx hgx
    change ‖g_pos x‖ₑ = TauCeti.rieszPotential volume 1 f x at hgx
    dsimp [g_mult]
    rw [eNorm_mul, hgx]
    have hmx' : ‖m x‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hmx
    calc ‖m x‖ₑ * ‖rieszPotentialOp f x‖ₑ
      _ ≤ 1 * TauCeti.rieszPotential volume 1 f x :=
          mul_le_mul' hmx' (enorm_rieszPotentialOp_le_rieszPotential f x)
      _ = TauCeti.rieszPotential volume 1 f x := one_mul _
  have hg_mult_eLp_le : eLpNorm g_mult (ENNReal.ofReal r) μ ≤ eLpNorm g_pos (ENNReal.ofReal r) μ :=
    eLpNorm_mono_eNorm_ae hg_mult_asm hg_mult_enorm_le
  have hg_mult_mem : MemLp g_mult (ENNReal.ofReal r) μ :=
    memLp_iff.mpr (hg_mult_eLp_le.trans_lt hg_pos_mem.eLpNorm_lt_top)
  obtain ⟨hboch_meas, -, hboch_eLp⟩ := hDual₂ hg_mult_mem
  refine ⟨hbound1, hboch_meas, ?_⟩
  calc eLpNorm (fun z : ℂ ↦ ∫ x : ℂ, g_mult x / (‖z - x‖ : ℂ) ∂μ) (ENNReal.ofReal p) volume
    _ ≤ ENNReal.ofReal C₂ * eLpNorm g_mult (ENNReal.ofReal r) μ := hboch_eLp
    _ ≤ ENNReal.ofReal C₂ * eLpNorm g_pos (ENNReal.ofReal r) μ :=
        mul_le_mul_right hg_mult_eLp_le _
    _ = ENNReal.ofReal C₂ * eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r) μ := by
        rw [hg_pos_eLp]
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * eLpNorm f (ENNReal.ofReal p_tilde) volume) :=
        mul_le_mul_right hI_eLp_le _
    _ = ENNReal.ofReal (C₂ * C₁) * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂_pos.le]

/-! ### Section 3: Measurability, interior smoothness, and $L^p(\mathbb{C})$ bounds -/

private lemma aestronglyMeasurable_innerConjCauchy {k : ℂ} {v : ℂ → ℂ}
    (hv : AEStronglyMeasurable v volume) (ν : Measure ℂ) :
    AEStronglyMeasurable (innerConjCauchy k v) ν := by
  have heq : innerConjCauchy k v =
      fun ζ : ℂ ↦ ∫ w : ℂ, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
        hv.mk v w := by
    funext ζ
    rw [innerConjCauchy_def k v ζ]
    exact integral_congr_ae (hv.ae_eq_mk.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [heq]
  have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦
      (starRingEnd ℂ p.1 - starRingEnd ℂ p.2)⁻¹ * scatteringPhase k p.2 * hv.mk v p.2) :=
    (((Complex.continuous_conj.comp continuous_fst).sub
      (Complex.continuous_conj.comp continuous_snd)).measurable.inv.mul
      ((contDiff_scatteringPhase k (n := 0)).continuous.measurable.comp
        measurable_snd)).stronglyMeasurable.mul
      (hv.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hk.integral_prod_right'.aestronglyMeasurable

private lemma aestronglyMeasurable_stokesTermII {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {u : ℂ → ℂ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (stokesTermII Ω u) volume := by
  have hind_asm : AEStronglyMeasurable (Ω.indicator u) volume := hu.indicator hΩ
  have heq : stokesTermII Ω u =
      fun z : ℂ ↦ (Real.pi : ℂ) *
        ∫ ζ : ℂ, (-2 * Complex.I) * ((z - ζ)⁻¹ * hind_asm.mk (Ω.indicator u) ζ) := by
    funext z
    rw [stokesTermII_def Ω u z, ← integral_indicator hΩ]
    congr 1
    refine integral_congr_ae (hind_asm.ae_eq_mk.mono fun ζ hζ ↦ ?_)
    by_cases hζΩ : ζ ∈ Ω
    · simp only [Set.indicator_of_mem hζΩ] at hζ ⊢
      rw [hζ]
    · simp only [Set.indicator_of_notMem hζΩ] at hζ ⊢
      rw [← hζ, mul_zero, mul_zero]
  rw [heq]
  have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦
      (-2 * Complex.I) * ((p.1 - p.2)⁻¹ * hind_asm.mk (Ω.indicator u) p.2)) :=
    stronglyMeasurable_const.mul
      (((continuous_fst.sub continuous_snd).measurable.inv.stronglyMeasurable).mul
        (hind_asm.stronglyMeasurable_mk.comp_measurable measurable_snd))
  exact (stronglyMeasurable_const.mul hk.integral_prod_right').aestronglyMeasurable

private lemma aestronglyMeasurable_stokesTermIII {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) (k : ℂ)
    {u : ℂ → ℂ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (stokesTermIII Ω k u) volume := by
  obtain ⟨hfin, -, -, -⟩ := planarLipschitzBoundaryMeasure_ball_le hΩ_lip hΩ_bdd
  have : IsFiniteMeasure ((μHE[1] : Measure ℂ).restrict (frontier Ω)) := by
    simpa only [planarLipschitzBoundaryMeasure_def Ω] using hfin
  have hind_asm : AEStronglyMeasurable (Ω.indicator u) volume :=
    hu.indicator hΩ_lip.isOpen.measurableSet
  let J_mk : ℂ → ℂ := fun ζ ↦ ∫ w : ℂ,
    (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * hind_asm.mk (Ω.indicator u) w
  have hJ_eq : innerConjCauchy k (Ω.indicator u) = J_mk := by
    funext ζ
    rw [innerConjCauchy_def k (Ω.indicator u) ζ]
    exact integral_congr_ae (hind_asm.ae_eq_mk.mono fun w hw ↦ by dsimp only; rw [hw])
  have hJ_sm : StronglyMeasurable J_mk := by
    have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦
        (starRingEnd ℂ p.1 - starRingEnd ℂ p.2)⁻¹ * scatteringPhase k p.2 *
          hind_asm.mk (Ω.indicator u) p.2) :=
      (((Complex.continuous_conj.comp continuous_fst).sub
        (Complex.continuous_conj.comp continuous_snd)).measurable.inv.mul
        ((contDiff_scatteringPhase k (n := 0)).continuous.measurable.comp
          measurable_snd)).stronglyMeasurable.mul
        (hind_asm.stronglyMeasurable_mk.comp_measurable measurable_snd)
    exact hk.integral_prod_right'
  have hk3 : StronglyMeasurable (fun p : ℂ × ℂ ↦
      (scatteringPhase (-k) p.2 * ((p.1 - p.2)⁻¹ * J_mk p.2)) *
        (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω p.2))) := by
    have h1 : StronglyMeasurable (fun p : ℂ × ℂ ↦ scatteringPhase (-k) p.2) :=
      ((contDiff_scatteringPhase (-k) (n := 0)).continuous.comp continuous_snd).stronglyMeasurable
    have h2 : StronglyMeasurable (fun p : ℂ × ℂ ↦ (p.1 - p.2)⁻¹) :=
      (continuous_fst.sub continuous_snd).measurable.inv.stronglyMeasurable
    have h3 : StronglyMeasurable (fun p : ℂ × ℂ ↦ J_mk p.2) :=
      hJ_sm.comp_measurable measurable_snd
    have h4 : StronglyMeasurable (fun p : ℂ × ℂ ↦
        -Complex.I * starRingEnd ℂ (domainOuterNormal Ω p.2)) :=
      (measurable_const.mul (Complex.continuous_conj.measurable.comp
        ((measurable_domainOuterNormal Ω).comp measurable_snd))).stronglyMeasurable
    exact (h1.mul (h2.mul h3)).mul h4
  have heq : stokesTermIII Ω k u = fun z : ℂ ↦
      -∫ ζ : ℂ, (scatteringPhase (-k) ζ * ((z - ζ)⁻¹ * J_mk ζ)) *
        (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))
        ∂((μHE[1] : Measure ℂ).restrict (frontier Ω)) := by
    funext z
    rw [stokesTermIII_def Ω k u z, boundaryIntegralDBar_def Ω _, hJ_eq]
  rw [heq]
  exact hk3.integral_prod_right'.neg.aestronglyMeasurable

/-- Strong measurability of `abOperator Ω k u` with respect to planar Lebesgue measure `volume`
whenever `Ω` is measurable and `u` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_abOperator {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (k : ℂ)
    {u : ℂ → ℂ} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (abOperator Ω k u) volume := by
  have hind_asm : AEStronglyMeasurable (Ω.indicator u) volume := hu.indicator hΩ
  let J_mk : ℂ → ℂ := fun ζ ↦ ∫ w : ℂ,
    (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * hind_asm.mk (Ω.indicator u) w
  have hJ_eq : innerConjCauchy k (Ω.indicator u) = J_mk := by
    funext ζ
    rw [innerConjCauchy_def k (Ω.indicator u) ζ]
    exact integral_congr_ae (hind_asm.ae_eq_mk.mono fun w hw ↦ by dsimp only; rw [hw])
  have hJ_sm : StronglyMeasurable J_mk := by
    have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦
        (starRingEnd ℂ p.1 - starRingEnd ℂ p.2)⁻¹ * scatteringPhase k p.2 *
          hind_asm.mk (Ω.indicator u) p.2) :=
      (((Complex.continuous_conj.comp continuous_fst).sub
        (Complex.continuous_conj.comp continuous_snd)).measurable.inv.mul
        ((contDiff_scatteringPhase k (n := 0)).continuous.measurable.comp
          measurable_snd)).stronglyMeasurable.mul
        (hind_asm.stronglyMeasurable_mk.comp_measurable measurable_snd)
    exact hk.integral_prod_right'
  have heq : abOperator Ω k u = fun z : ℂ ↦
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ ζ : ℂ,
        Ω.indicator (fun w ↦ (z - w)⁻¹ * scatteringPhase (-k) w * J_mk w) ζ := by
    funext z
    rw [abOperator_def Ω k u z, ← integral_indicator hΩ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    by_cases hζΩ : ζ ∈ Ω
    · simp [hζΩ, ← hJ_eq, innerConjCauchy_indicator_eq Ω hΩ k u ζ]
    · simp [hζΩ]
  rw [heq]
  have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦
      Ω.indicator (fun w ↦ (p.1 - w)⁻¹ * scatteringPhase (-k) w * J_mk w) p.2) := by
    have hinner : StronglyMeasurable (fun p : ℂ × ℂ ↦
        (p.1 - p.2)⁻¹ * scatteringPhase (-k) p.2 * J_mk p.2) :=
      (((continuous_fst.sub continuous_snd).measurable.inv.stronglyMeasurable).mul
        ((contDiff_scatteringPhase (-k) (n := 0)).continuous.comp
          continuous_snd).stronglyMeasurable).mul
        (hJ_sm.comp_measurable measurable_snd)
    have hset : MeasurableSet ({p : ℂ × ℂ | p.2 ∈ Ω}) := hΩ.preimage measurable_snd
    have heq_ind :
        (fun p : ℂ × ℂ ↦ Ω.indicator (fun w ↦ (p.1 - w)⁻¹ * scatteringPhase (-k) w * J_mk w) p.2) =
          ({p : ℂ × ℂ | p.2 ∈ Ω}).indicator
            (fun p : ℂ × ℂ ↦ (p.1 - p.2)⁻¹ * scatteringPhase (-k) p.2 * J_mk p.2) := by
      ext ⟨z, w⟩
      by_cases hw : w ∈ Ω <;> simp [hw]
    rw [heq_ind]
    exact hinner.indicator hset
  exact (stronglyMeasurable_const.mul hk.integral_prod_right').aestronglyMeasurable

/-- Interior smoothness of `innerConjCauchy k (Ω.indicator u)` on an open bounded set `Ω` when `u`
is smooth (`C^∞`). -/
private lemma contDiffOn_innerConjCauchy_indicator_of_isOpen {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (k : ℂ)
    {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (innerConjCauchy k (Ω.indicator u)) Ω := by
  intro z₀ hz₀
  obtain ⟨R, hR_pos, hRU⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
  let r : ℝ := R / 4
  have hr_pos : 0 < r := by positivity
  have hcb_2r : closedBall z₀ (2 * r) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRU
  obtain ⟨ψ, hψ_smooth, -, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    (isCompact_closedBall z₀ r).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : r < 2 * r))
  let v₁ : ℂ → ℂ := fun w ↦ (ψ w : ℂ) * u w
  let v₂ : ℂ → ℂ := Ω.indicator u - v₁
  have hv₁_cd : ContDiff ℝ ∞ v₁ :=
    (Complex.ofRealCLM.contDiff.comp hψ_smooth).mul hu
  have hv₁_cpt : HasCompactSupport v₁ := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun w hw ↦ ?_
    rw [Function.mem_support] at hw
    have hψw : ψ w ≠ 0 := fun h0 ↦ hw (by simp [v₁, h0])
    exact subset_tsupport ψ hψw
  have hv₁_supp_2r : Function.support v₁ ⊆ closedBall z₀ (2 * r) := fun w hw ↦
    ball_subset_closedBall
      (hψ_tsupp (subset_tsupport ψ fun h0 ↦ hw (by simp [v₁, h0])))
  have hv₂_zero_ball : ∀ w ∈ ball z₀ r, v₂ w = 0 := fun w hw ↦ by
    have hw_cb : w ∈ closedBall z₀ r := ball_subset_closedBall hw
    have hwΩ : w ∈ Ω := hcb_2r (closedBall_subset_closedBall (by linarith) hw_cb)
    have h1 : ψ w = 1 := interior_subset (hψ_one hw_cb)
    simp [v₂, v₁, Set.indicator_of_mem hwΩ, h1]
  have hK_cl : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  obtain ⟨M_u, hM_u⟩ := hK_cl.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨R_Ω, hR_Ω⟩ := hΩ_bdd.closure.subset_closedBall z₀
  let R_big : ℝ := max R_Ω (2 * r) + 1
  have hR_big_pos : 0 < R_big := by positivity
  have hv_int : Integrable (Ω.indicator u) := by
    have hasm : AEStronglyMeasurable (Ω.indicator u) volume :=
      hu.continuous.aestronglyMeasurable.indicator hΩ_open.measurableSet
    refine Integrable.mono'
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := max M_u 0)
          (measure_closedBall_lt_top (x := z₀) (r := R_big)).ne))
      hasm (Eventually.of_forall fun w ↦ ?_)
    by_cases hwΩ : w ∈ Ω
    · have hw_cb : w ∈ closedBall z₀ R_big := by
        have h1 := hR_Ω (subset_closure hwΩ)
        rw [mem_closedBall] at h1 ⊢
        dsimp [R_big]; linarith [le_max_left R_Ω (2 * r)]
      rw [Set.indicator_of_mem hw_cb, Set.indicator_of_mem hwΩ]
      exact (hM_u w (subset_closure hwΩ)).trans (le_max_left M_u 0)
    · rw [Set.indicator_of_notMem hwΩ, norm_zero]
      exact Set.indicator_apply_nonneg fun _ ↦ le_max_right M_u 0
  have hv₁_int : Integrable v₁ := hv₁_cd.continuous.integrable_of_hasCompactSupport hv₁_cpt
  have hv₂_int : Integrable v₂ := hv_int.sub hv₁_int
  have hint_bdd_supp (f : ℂ → ℂ) (hf_asm : AEStronglyMeasurable f volume)
      (M_f : ℝ) (hMf_nn : 0 ≤ M_f)
      (hfb : ∀ w, ‖f w‖ ≤ (closedBall z₀ R_big).indicator (fun _ ↦ M_f) w) (ζ : ℂ) :
      Integrable (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * f w) := by
    have hm : AEStronglyMeasurable
        (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * f w) volume :=
      (((continuous_const.sub Complex.continuous_conj).measurable.inv.mul
        (contDiff_scatteringPhase k (n := 0)).continuous.measurable).aestronglyMeasurable).mul
        hf_asm
    have hdom : Integrable ((closedBall z₀ R_big).indicator (fun w : ℂ ↦ M_f * ‖ζ - w‖⁻¹)) := by
      have hloc : IntegrableOn (fun w : ℂ ↦ (ζ - w)⁻¹) (closedBall z₀ R_big) volume :=
        (Complex.locallyIntegrable_sub_inv ζ).integrableOn_isCompact (isCompact_closedBall z₀ R_big)
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact (hloc.norm.const_mul M_f).congr (Eventually.of_forall fun w ↦ by simp)
    refine Integrable.mono' hdom hm (Eventually.of_forall fun w ↦ ?_)
    rw [norm_mul, norm_mul, norm_scatteringPhase, mul_one, norm_inv, ← map_sub, Complex.norm_conj]
    by_cases hw : w ∈ closedBall z₀ R_big
    · rw [Set.indicator_of_mem hw]
      have hfw := hfb w
      rw [Set.indicator_of_mem hw] at hfw
      calc ‖ζ - w‖⁻¹ * ‖f w‖ ≤ ‖ζ - w‖⁻¹ * M_f :=
            mul_le_mul_of_nonneg_left hfw (inv_nonneg.mpr (norm_nonneg _))
        _ = M_f * ‖ζ - w‖⁻¹ := mul_comm _ _
    · rw [Set.indicator_of_notMem hw]
      have hfw := hfb w
      rw [Set.indicator_of_notMem hw, norm_le_zero_iff] at hfw
      simp [hfw]
  obtain ⟨M_v₁, hM_v₁⟩ := hv₁_cpt.exists_bound_of_continuous hv₁_cd.continuous
  have hsplit_J : ∀ ζ : ℂ,
      innerConjCauchy k (Ω.indicator u) ζ = innerConjCauchy k v₁ ζ + innerConjCauchy k v₂ ζ := by
    intro ζ
    have hi_v : Integrable (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
        Ω.indicator u w) := by
      refine hint_bdd_supp (Ω.indicator u)
        (hu.continuous.aestronglyMeasurable.indicator hΩ_open.measurableSet)
        (max M_u 0) (le_max_right M_u 0) (fun w ↦ ?_) ζ
      by_cases hwΩ : w ∈ Ω
      · have hw_cb : w ∈ closedBall z₀ R_big := by
          have h1 := hR_Ω (subset_closure hwΩ)
          rw [mem_closedBall] at h1 ⊢
          dsimp [R_big]; linarith [le_max_left R_Ω (2 * r)]
        rw [Set.indicator_of_mem hw_cb, Set.indicator_of_mem hwΩ]
        exact (hM_u w (subset_closure hwΩ)).trans (le_max_left M_u 0)
      · rw [Set.indicator_of_notMem hwΩ, norm_zero]
        exact Set.indicator_apply_nonneg fun _ ↦ le_max_right M_u 0
    have hi_v₁ : Integrable (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
        v₁ w) := by
      refine hint_bdd_supp v₁ hv₁_cd.continuous.aestronglyMeasurable
        (max M_v₁ 0) (le_max_right M_v₁ 0) (fun w ↦ ?_) ζ
      by_cases hw_cb : w ∈ closedBall z₀ R_big
      · rw [Set.indicator_of_mem hw_cb]
        exact (hM_v₁ w).trans (le_max_left M_v₁ 0)
      · rw [Set.indicator_of_notMem hw_cb]
        have hnot_2r : w ∉ closedBall z₀ (2 * r) := fun hm ↦ hw_cb (by
          rw [mem_closedBall] at hm ⊢
          dsimp [R_big]; linarith [le_max_right R_Ω (2 * r)])
        have h0 : v₁ w = 0 := by
          by_contra hne
          exact hnot_2r (hv₁_supp_2r (Function.mem_support.mpr hne))
        simp [h0]
    have hi_v₂ : Integrable (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
        v₂ w) := by
      have heq : (fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v₂ w) =
          fun w ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * Ω.indicator u w -
            (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v₁ w := by
        ext w; dsimp [v₂]; ring
      rw [heq]
      exact hi_v.sub hi_v₁
    rw [innerConjCauchy_def k (Ω.indicator u) ζ, innerConjCauchy_def k v₁ ζ,
      innerConjCauchy_def k v₂ ζ, ← integral_add hi_v₁ hi_v₂]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp [v₂]; ring
  let g₂ : ℂ → ℂ := fun w ↦ starRingEnd ℂ (scatteringPhase k w * v₂ w)
  have hg₂_int : Integrable g₂ := by
    have hm : AEStronglyMeasurable g₂ volume :=
      Complex.continuous_conj.measurable.comp_aemeasurable
        (((contDiff_scatteringPhase k (n := 0)).continuous.aestronglyMeasurable.mul
          hv₂_int.aestronglyMeasurable).aemeasurable) |>.aestronglyMeasurable
    refine Integrable.mono' hv₂_int.norm hm (Eventually.of_forall fun w ↦ ?_)
    dsimp [g₂]
    rw [Complex.norm_conj, norm_mul, norm_scatteringPhase, one_mul]
  let T₂ : ℂ → ℂ := fun ζ ↦ ∫ w : ℂ, (ζ - w)⁻¹ * g₂ w
  have hT₂_diff : DifferentiableOn ℂ T₂ (ball z₀ (r / 2)) := by
    intro ζ hζ
    have hdist_ge : ∀ {z w : ℂ}, z ∈ ball z₀ (r / 2) → w ∉ ball z₀ r → r / 2 ≤ ‖z - w‖ := by
      intro z w hz hw
      have h1 : r ≤ dist w z₀ := not_lt.mp (mt mem_ball.mpr hw)
      have h2 : dist z z₀ < r / 2 := mem_ball.mp hz
      have htr := dist_triangle w z z₀
      have hcomm : dist w z = ‖z - w‖ := by rw [dist_comm, dist_eq_norm]
      linarith
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z w ↦ (z - w)⁻¹ * g₂ w)
      (F' := fun z w ↦ -((z - w) ^ 2)⁻¹ * g₂ w)
      (x₀ := ζ) (s := ball z₀ (r / 2))
      (bound := fun w ↦ (r / 2)⁻¹ ^ 2 * ‖g₂ w‖)
      (isOpen_ball.mem_nhds hζ)
      (Eventually.of_forall fun z ↦
        ((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable).mul
          hg₂_int.aestronglyMeasurable)
      (by
        have hm : AEStronglyMeasurable (fun w ↦ (ζ - w)⁻¹ * g₂ w) volume :=
          ((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable).mul
            hg₂_int.aestronglyMeasurable
        refine Integrable.mono' (hg₂_int.norm.const_mul (r / 2)⁻¹) hm
          (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ ball z₀ r
        · simp [g₂, hv₂_zero_ball w hw]
        · rw [norm_mul, norm_inv]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (hdist_ge hζ hw)) (norm_nonneg _))
      (((continuous_const.sub continuous_id).pow 2).measurable.inv.neg.aestronglyMeasurable.mul
        hg₂_int.aestronglyMeasurable)
      (ae_of_all _ fun w z hz ↦ by
        by_cases hw : w ∈ ball z₀ r
        · simp [g₂, hv₂_zero_ball w hw]
        · rw [norm_mul, norm_neg, norm_inv, norm_pow, ← inv_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (hdist_ge hz hw)) 2)
            (norm_nonneg _))
      (hg₂_int.norm.const_mul _)
      (ae_of_all _ fun w z hz ↦ by
        by_cases hw : w ∈ ball z₀ r
        · have hg0 : g₂ w = 0 := by simp [g₂, hv₂_zero_ball w hw]
          simpa only [hg0, mul_zero, neg_zero] using hasDerivAt_const z (0 : ℂ)
        · have hne : z - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist_ge hz hw))
          have hsub : HasDerivAt (fun u : ℂ ↦ u - w) 1 z := (hasDerivAt_id z).sub_const w
          have hinv : HasDerivAt (fun u : ℂ ↦ (u - w)⁻¹) (-1 / (z - w) ^ 2) z := hsub.inv hne
          refine (hinv.mul_const (g₂ w)).congr_deriv ?_
          ring)
    exact hd.2.differentiableAt.differentiableWithinAt
  have hT₂_cd : ContDiffOn ℝ ∞ T₂ (ball z₀ (r / 2)) :=
    (hT₂_diff.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hJ₂_eq : innerConjCauchy k v₂ = Complex.conjCLE ∘ T₂ := by
    ext ζ
    rw [innerConjCauchy_def k v₂ ζ, Function.comp_apply, Complex.conjCLE_apply]
    simpa [T₂, g₂, mul_assoc] using
      integral_conj_sub_inv_mul_eq_conj_cauchy (fun w ↦ scatteringPhase k w * v₂ w) ζ
  have hJ₂_cd : ContDiffOn ℝ ∞ (innerConjCauchy k v₂) (ball z₀ (r / 2)) := by
    rw [hJ₂_eq]
    exact Complex.conjCLE.contDiff.comp_contDiffOn hT₂_cd
  have hJ₁_cd : ContDiffOn ℝ ∞ (innerConjCauchy k v₁) (ball z₀ (r / 2)) :=
    (contDiff_innerConjCauchy k hv₁_cpt hv₁_cd).contDiffOn
  have heq_ball : EqOn (innerConjCauchy k (Ω.indicator u))
      (innerConjCauchy k v₁ + innerConjCauchy k v₂) (ball z₀ (r / 2)) :=
    fun ζ _ ↦ hsplit_J ζ
  have hsum_cd : ContDiffOn ℝ ∞ (innerConjCauchy k v₁ + innerConjCauchy k v₂)
      (ball z₀ (r / 2)) := hJ₁_cd.add hJ₂_cd
  have hz₀_mem : z₀ ∈ ball z₀ (r / 2) := mem_ball_self (by positivity)
  have hcd_at : ContDiffAt ℝ ∞ (innerConjCauchy k (Ω.indicator u)) z₀ :=
    (hsum_cd.contDiffAt (isOpen_ball.mem_nhds hz₀_mem)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_mem) heq_ball)
  exact hcd_at.contDiffWithinAt

private lemma enorm_innerConjCauchy_le_rieszPotential (k : ℂ) (f : ℂ → ℂ) (ζ : ℂ) :
    ‖innerConjCauchy k f ζ‖ₑ ≤ TauCeti.rieszPotential volume 1 f ζ := by
  rw [innerConjCauchy_def k f ζ, TauCeti.rieszPotential_def volume 1 f ζ]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
  by_cases hw : ζ = w
  · simp [hw]
  · have hne : starRingEnd ℂ ζ - starRingEnd ℂ w ≠ 0 := by
      rw [← map_sub, ne_eq, map_eq_zero, sub_eq_zero]
      exact hw
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm (scatteringPhase k w), norm_scatteringPhase,
      ENNReal.ofReal_one, mul_one, eNorm_inv hne, ← map_sub,
      ← ofReal_norm (starRingEnd ℂ (ζ - w)), Complex.norm_conj, ofReal_norm,
      Complex.finrank_real_complex]
    norm_num [ENNReal.rpow_neg_one]

/-- `L^p(ℂ)` bound for term `I` of the Stokes decomposition on smooth compactly supported data
`u ∈ C_c^∞(ℂ)` (`1 < p_tilde < 2`, `1 / p = 1 / p_tilde - 1 / 2`). -/
private lemma eLpNorm_stokesTermI_le {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) (k : ℂ)
    {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℂ → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm (stokesTermI Ω k u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have hp_pos : 0 < p :=
    one_div_pos.mp (by rw [hpq, sub_pos]; exact one_div_lt_one_div_of_lt hp_tilde_pos hp2)
  have hp_gt2 : 2 < p := by
    have h1 : 1 / p_tilde < 1 := (div_lt_one hp_tilde_pos).mpr hp1
    exact (one_div_lt_one_div hp_pos two_pos).mp (by linarith)
  have hp_enn_gt1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one |>.mpr (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_enn_gt1.le⟩
  obtain ⟨C_CZ, hC_CZ_pos, hCZ⟩ :=
    exists_pvSingularIntegral_eLpNorm_le_of_contDiffOn (p := ENNReal.ofReal p)
      hp_enn_gt1 ENNReal.ofReal_ne_top
  obtain ⟨C_HLS, hC_HLS_pos, hHLS⟩ := rieszPotential_one_eLpNorm_le hp1 hp2 hpq
  refine ⟨C_CZ * (2 * C_HLS), by positivity, fun {u} hu_cd hu_cpt ↦ ?_⟩
  let f_I : ℂ → ℂ := fun ζ ↦
    (-2 * Complex.I) *
      Ω.indicator (fun w ↦ scatteringPhase (-k) w * innerConjCauchy k (Ω.indicator u) w) ζ
  have hf_I_pv : stokesTermI Ω k u = pvSingularIntegral f_I := by
    funext z
    rw [stokesTermI_def Ω k u z, pvSingularIntegral_def f_I]
    congr 1 with ε
    have hs1 : MeasurableSet (Ω \ closedBall z ε) :=
      hΩ_lip.isOpen.measurableSet.diff measurableSet_closedBall
    have hs2 : MeasurableSet {ζ : ℂ | ε ≤ ‖z - ζ‖} :=
      (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
    rw [stokesTermITrunc_def Ω k u ε z, ← integral_indicator hs1, ← integral_indicator hs2]
    refine integral_congr_ae ?_
    have hsphere : volume (sphere z ε) = 0 := Measure.addHaar_sphere volume z ε
    have hae_ne : ∀ᵐ ζ : ℂ ∂volume, ‖z - ζ‖ ≠ ε := by
      rw [ae_iff]
      have hsub : {ζ : ℂ | ¬‖z - ζ‖ ≠ ε} ⊆ sphere z ε := fun ζ hζ ↦ by
        push Not at hζ
        rw [mem_sphere, dist_eq_norm, norm_sub_rev]
        exact hζ
      exact measure_mono_null hsub hsphere
    filter_upwards [hae_ne] with ζ hne
    by_cases hζΩ : ζ ∈ Ω
    · by_cases hζ_lt : ε < ‖z - ζ‖
      · have hm1 : ζ ∈ Ω \ closedBall z ε := ⟨hζΩ, by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le]; exact hζ_lt⟩
        have hm2 : ζ ∈ {w : ℂ | ε ≤ ‖z - w‖} := hζ_lt.le
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
        dsimp [f_I]
        rw [Set.indicator_of_mem hζΩ]
        ring
      · have hgt_le : ‖z - ζ‖ < ε := lt_of_le_of_ne (not_lt.mp hζ_lt) hne
        have hnm1 : ζ ∉ Ω \ closedBall z ε := fun hm ↦ hm.2 (by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hgt_le.le)
        have hnm2 : ζ ∉ {w : ℂ | ε ≤ ‖z - w‖} := not_le.mpr hgt_le
        rw [Set.indicator_of_notMem hnm1, Set.indicator_of_notMem hnm2]
    · have hnm1 : ζ ∉ Ω \ closedBall z ε := fun hm ↦ hζΩ hm.1
      rw [Set.indicator_of_notMem hnm1]
      by_cases hm2 : ζ ∈ {w : ℂ | ε ≤ ‖z - w‖}
      · rw [Set.indicator_of_mem hm2]
        dsimp [f_I]
        rw [Set.indicator_of_notMem hζΩ, mul_zero, zero_div]
      · rw [Set.indicator_of_notMem hm2]
  let U : Set ℂ := Ω ∪ (closure Ω)ᶜ
  have hU_open : IsOpen U := hΩ_lip.isOpen.union isClosed_closure.isOpen_compl
  have hU_compl : volume Uᶜ = 0 := by
    have heq_fr : Uᶜ = frontier Ω := by
      ext ζ
      simp only [U, mem_compl_iff, mem_union, not_or, not_not]
      rw [frontier_eq_closure_inter_closure, mem_inter_iff,
        hΩ_lip.isOpen.isClosed_compl.closure_eq, mem_compl_iff]
      exact and_comm
    rw [heq_fr]
    exact volume_frontier_eq_zero_of_isLipschitzDomain hΩ_bdd hΩ_lip
  have hJ_cd_Ω : ContDiffOn ℝ ∞ (innerConjCauchy k (Ω.indicator u)) Ω :=
    contDiffOn_innerConjCauchy_indicator_of_isOpen hΩ_lip.isOpen hΩ_bdd k hu_cd
  have hf_I_cd : ContDiffOn ℝ ∞ f_I U := by
    intro ζ hζ
    rcases hζ with hζΩ | hζ_compl
    · have hcd_Ω : ContDiffOn ℝ ∞ (fun w ↦ (-2 * Complex.I) *
          (scatteringPhase (-k) w * innerConjCauchy k (Ω.indicator u) w)) Ω :=
        contDiffOn_const.mul ((contDiff_scatteringPhase (-k)).contDiffOn.mul hJ_cd_Ω)
      have hev : f_I =ᶠ[𝓝 ζ] fun w ↦ (-2 * Complex.I) *
          (scatteringPhase (-k) w * innerConjCauchy k (Ω.indicator u) w) :=
        Filter.eventuallyEq_of_mem (hΩ_lip.isOpen.mem_nhds hζΩ) fun w hw ↦ by
          simp [f_I, Set.indicator_of_mem hw]
      exact ((hcd_Ω.contDiffAt
        (hΩ_lip.isOpen.mem_nhds hζΩ)).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : f_I =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hζ_compl) fun w hw ↦ by
          have hnΩ : w ∉ Ω := fun hm ↦ hw (subset_closure hm)
          simp [f_I, Set.indicator_of_notMem hnΩ]
      exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev).contDiffWithinAt
  have hf_I_asm : AEStronglyMeasurable f_I volume :=
    aestronglyMeasurable_const.mul
      (((contDiff_scatteringPhase (-k) (n := 0)).continuous.aestronglyMeasurable.mul
        (aestronglyMeasurable_innerConjCauchy
          (hu_cd.continuous.aestronglyMeasurable.indicator hΩ_lip.isOpen.measurableSet)
          volume)).indicator
        hΩ_lip.isOpen.measurableSet)
  have hf_I_enorm_le : ∀ ζ : ℂ,
      ‖f_I ζ‖ₑ ≤ ENNReal.ofReal 2 * TauCeti.rieszPotential volume 1 (Ω.indicator u) ζ := by
    intro ζ
    by_cases hζΩ : ζ ∈ Ω
    · dsimp [f_I]
      rw [Set.indicator_of_mem hζΩ, eNorm_mul, eNorm_mul (scatteringPhase (-k) ζ),
        ← ofReal_norm (scatteringPhase (-k) ζ), norm_scatteringPhase, ENNReal.ofReal_one, one_mul,
        show ‖(-2 : ℂ) * Complex.I‖ₑ = ENNReal.ofReal 2 by
          rw [← ofReal_norm, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat]]
      gcongr
      exact enorm_innerConjCauchy_le_rieszPotential k (Ω.indicator u) ζ
    · dsimp [f_I]
      rw [Set.indicator_of_notMem hζΩ, mul_zero, eNorm_zero]
      exact bot_le
  have hf_I_eLp_le : eLpNorm f_I (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * C_HLS) * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
    calc eLpNorm f_I (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun ζ ↦ ENNReal.ofReal 2 * TauCeti.rieszPotential volume 1 (Ω.indicator u) ζ)
            (ENNReal.ofReal p) volume := eLpNorm_mono_eNorm hf_I_asm fun ζ ↦ by
              simpa only [eNorm_eq_self] using hf_I_enorm_le ζ
      _ = ENNReal.ofReal 2 * eLpNorm (TauCeti.rieszPotential volume 1 (Ω.indicator u))
            (ENNReal.ofReal p) volume := by
          have hmeas : AEMeasurable (TauCeti.rieszPotential volume 1 (Ω.indicator u)) volume :=
            aemeasurable_rieszPotential_one
              (hu_cd.continuous.aestronglyMeasurable.indicator
                hΩ_lip.isOpen.measurableSet).aemeasurable.eNorm volume
          have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                (hmeas.const_mul _).aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
                hmeas.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le]
          simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal 2 *
            (ENNReal.ofReal C_HLS * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) :=
          mul_le_mul_right (hHLS (Ω.indicator u)) _
      _ = ENNReal.ofReal (2 * C_HLS) * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hu_ind_mem : MemLp (Ω.indicator u) (ENNReal.ofReal p_tilde) volume :=
    (hu_cd.continuous.memLp_of_hasCompactSupport hu_cpt).indicator
      hΩ_lip.isOpen.measurableSet.nullMeasurableSet
  have hf_I_mem : MemLp f_I (ENNReal.ofReal p) volume :=
    memLp_iff.mpr
      (hf_I_eLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_ind_mem.eLpNorm_lt_top))
  obtain ⟨-, -, hcz_bound⟩ := hCZ hf_I_mem hU_open hU_compl hf_I_cd
  rw [hf_I_pv]
  calc eLpNorm (pvSingularIntegral f_I) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal C_CZ * eLpNorm f_I (ENNReal.ofReal p) volume := hcz_bound
    _ ≤ ENNReal.ofReal C_CZ *
          (ENNReal.ofReal (2 * C_HLS) * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) :=
        mul_le_mul_right hf_I_eLp_le _
    _ = ENNReal.ofReal (C_CZ * (2 * C_HLS)) *
          eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_CZ_pos.le]

/-- `L^p(ℂ)` bound for term `II` of the Stokes decomposition (`1 < p_tilde < 2`,
`1 / p = 1 / p_tilde - 1 / 2`). -/
private lemma eLpNorm_stokesTermII_le {Ω : Set ℂ} (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℂ → ℂ}, AEStronglyMeasurable u volume →
      eLpNorm (stokesTermII Ω u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have hp_pos : 0 < p :=
    one_div_pos.mp (by rw [hpq, sub_pos]; exact one_div_lt_one_div_of_lt hp_tilde_pos hp2)
  obtain ⟨C_HLS, hC_HLS_pos, hHLS⟩ := rieszPotential_one_eLpNorm_le hp1 hp2 hpq
  refine ⟨2 * Real.pi * C_HLS, by positivity, fun {u} hu ↦ ?_⟩
  have hpt : ∀ z : ℂ, ‖stokesTermII Ω u z‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi) * TauCeti.rieszPotential volume 1 (Ω.indicator u) z := by
    intro z
    rw [stokesTermII_def Ω u z, eNorm_mul,
      show ‖(Real.pi : ℂ)‖ₑ = ENNReal.ofReal Real.pi by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
    have h1 : ‖∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ)‖ₑ ≤
        ENNReal.ofReal 2 * TauCeti.rieszPotential volume 1 (Ω.indicator u) z := by
      rw [← integral_indicator hΩ_lip.isOpen.measurableSet]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [TauCeti.rieszPotential_def volume 1 (Ω.indicator u) z,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ζ ↦ ?_
      by_cases hζΩ : ζ ∈ Ω
      · rw [Set.indicator_of_mem hζΩ, Set.indicator_of_mem hζΩ, eNorm_mul,
          show ‖(-2 : ℂ) * Complex.I‖ₑ = ENNReal.ofReal 2 by
            rw [← ofReal_norm, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat],
          Complex.finrank_real_complex]
        norm_num [ENNReal.rpow_neg_one]
        by_cases hne : z - ζ = 0
        · simp [hne]
        · rw [eNorm_inv hne, mul_left_comm]
      · simp [hζΩ]
    calc ENNReal.ofReal Real.pi * ‖∫ ζ in Ω, (-2 * Complex.I) * ((z - ζ)⁻¹ * u ζ)‖ₑ
        ≤ ENNReal.ofReal Real.pi *
            (ENNReal.ofReal 2 * TauCeti.rieszPotential volume 1 (Ω.indicator u) z) :=
          mul_le_mul_right h1 _
      _ = ENNReal.ofReal (2 * Real.pi) * TauCeti.rieszPotential volume 1 (Ω.indicator u) z := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_comm Real.pi 2]
  calc eLpNorm (stokesTermII Ω u) (ENNReal.ofReal p) volume
      ≤ eLpNorm
          (fun z ↦ ENNReal.ofReal (2 * Real.pi) * TauCeti.rieszPotential volume 1 (Ω.indicator u) z)
          (ENNReal.ofReal p) volume :=
        eLpNorm_mono_eNorm
          (aestronglyMeasurable_stokesTermII hΩ_lip.isOpen.measurableSet hu) fun z ↦ by
            simpa only [eNorm_eq_self] using hpt z
    _ = ENNReal.ofReal (2 * Real.pi) *
          eLpNorm (TauCeti.rieszPotential volume 1 (Ω.indicator u)) (ENNReal.ofReal p) volume := by
        have hmeas : AEMeasurable (TauCeti.rieszPotential volume 1 (Ω.indicator u)) volume :=
          aemeasurable_rieszPotential_one
            (hu.indicator hΩ_lip.isOpen.measurableSet).aemeasurable.eNorm volume
        have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
              (hmeas.const_mul _).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
              hmeas.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp_pos.le]
        simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal C_HLS * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) :=
        mul_le_mul_right (hHLS (Ω.indicator u)) _
    _ = ENNReal.ofReal (2 * Real.pi * C_HLS) *
          eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- `L^p(ℂ)` bound for term `III` of the Stokes decomposition (`1 < p_tilde < 2`,
`1 / p = 1 / p_tilde - 1 / 2`) via Adams's trace theorem and its adjoint (`\eqref{DRA}`). -/
private lemma eLpNorm_stokesTermIII_le {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) (k : ℂ)
    {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℂ → ℂ}, MemLp (Ω.indicator u) (ENNReal.ofReal p_tilde) volume →
      AEStronglyMeasurable u volume →
      eLpNorm (stokesTermIII Ω k u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have hp_pos : 0 < p :=
    one_div_pos.mp (by rw [hpq, sub_pos]; exact one_div_lt_one_div_of_lt hp_tilde_pos hp2)
  obtain ⟨hfin, M, hM_pos, hgrowth⟩ := planarLipschitzBoundaryMeasure_ball_le hΩ_lip hΩ_bdd
  have : SFinite (planarLipschitzBoundaryMeasure Ω) := inferInstance
  obtain ⟨C_DRA, hC_DRA_pos, hDRA⟩ :=
    dual_rieszPotential_comp_rieszPotential_eLpNorm_le
      (μ := planarLipschitzBoundaryMeasure Ω) hM_pos.le hgrowth hp1 hp2 hpq
  refine ⟨C_DRA, hC_DRA_pos, fun {u} hu_mem hu_asm ↦ ?_⟩
  obtain ⟨hbound1, -, -⟩ := hDRA (Ω.indicator u) (fun _ ↦ 1) hu_mem
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp)
  have hpt : ∀ z : ℂ, ‖stokesTermIII Ω k u z‖ₑ ≤
      ∫⁻ ζ : ℂ, ‖z - ζ‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 (Ω.indicator u) ζ
        ∂(planarLipschitzBoundaryMeasure Ω) := by
    intro z
    rw [stokesTermIII_def Ω k u z, boundaryIntegralDBar_def Ω _, eNorm_neg,
      ← planarLipschitzBoundaryMeasure_def Ω]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ζ ↦ ?_)
    rw [eNorm_mul, eNorm_mul, eNorm_mul,
      ← ofReal_norm (scatteringPhase (-k) ζ), norm_scatteringPhase, ENNReal.ofReal_one, one_mul]
    have hν : ‖-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj,
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [domainOuterNormal_apply]
      by_cases hζ : ζ ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
      · rw [TauCeti.outerNormalBorel_of_mem hζ, TauCeti.norm_outerNormal hζ]
      · rw [TauCeti.outerNormalBorel_of_notMem hζ, norm_zero]; exact zero_le_one
    have hinv : ‖(z - ζ)⁻¹‖ₑ ≤ ‖z - ζ‖ₑ ^ (-1 : ℝ) := by
      by_cases hne : z - ζ = 0
      · simp [hne]
      · rw [eNorm_inv hne, ENNReal.rpow_neg_one]
    calc ‖(z - ζ)⁻¹‖ₑ * ‖innerConjCauchy k (Ω.indicator u) ζ‖ₑ *
          ‖-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)‖ₑ
        ≤ ‖z - ζ‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 (Ω.indicator u) ζ * 1 := by
          gcongr
          exact enorm_innerConjCauchy_le_rieszPotential k (Ω.indicator u) ζ
      _ = ‖z - ζ‖ₑ ^ (-1 : ℝ) * TauCeti.rieszPotential volume 1 (Ω.indicator u) ζ := mul_one _
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    (aestronglyMeasurable_stokesTermIII hΩ_bdd hΩ_lip k hu_asm),
    ENNReal.toReal_ofReal hp_pos.le]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun z ↦
    ENNReal.rpow_le_rpow (hpt z) hp_pos.le) (by positivity)).trans hbound1

/-! ### Section 4: Unified `L^{\tilde p}(\Omega) \to L^p(\mathbb{C})` estimate on smooth data -/

/-- **Smooth-data `L^{\tilde p}(\Omega) \to L^p(\mathbb{C})` estimate for `abOperator Ω k`**
(`1 < \tilde p < 2`, `1 / p = 1 / \tilde p - 1 / 2`, `k \ne 0`), combining the Stokes representation
(`ae_stokes_representation_abOperator`) with the individual `L^p(\mathbb{C})` estimates for terms
`I`, `II`, and `III` (`arXiv:2303.17501v1`, lines 186–198). -/
theorem abOperator_eLpNorm_le_of_contDiff_hasCompactSupport {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℂ → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have hp_pos : 0 < p :=
    one_div_pos.mp (by rw [hpq, sub_pos]; exact one_div_lt_one_div_of_lt hp_tilde_pos hp2)
  have hp_gt2 : 2 < p := by
    have h1 : 1 / p_tilde < 1 := (div_lt_one hp_tilde_pos).mpr hp1
    exact (one_div_lt_one_div hp_pos two_pos).mp (by linarith)
  have hp_enn_gt1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_enn_gt1.le⟩
  obtain ⟨C₁, hC₁_pos, hI⟩ := eLpNorm_stokesTermI_le hΩ_bdd hΩ_lip k hp1 hp2 hpq
  obtain ⟨C₂, hC₂_pos, hII⟩ := eLpNorm_stokesTermII_le hΩ_lip hp1 hp2 hpq
  obtain ⟨C₃, hC₃_pos, hIII⟩ := eLpNorm_stokesTermIII_le hΩ_bdd hΩ_lip k hp1 hp2 hpq
  let c₀ : ℂ := ((-8 * Complex.I * (Real.pi : ℂ) ^ 2) * k)⁻¹
  have hc₀_ne : c₀ ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 hpi)) hk)
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  refine ⟨‖c₀‖ * (C₁ + C₂ + C₃), by positivity, fun {u} hu_cd hu_cpt ↦ ?_⟩
  have hu_c1 : ContDiff ℝ 1 u := hu_cd.of_le (by simp)
  have hu_ind_mem : MemLp (Ω.indicator u) (ENNReal.ofReal p_tilde) volume :=
    (hu_cd.continuous.memLp_of_hasCompactSupport hu_cpt).indicator
      hΩ_lip.isOpen.measurableSet.nullMeasurableSet
  have hae_rep := ae_stokes_representation_abOperator hΩ_bdd hΩ_lip hk hu_c1
  have hae_eq : abOperator Ω k u =ᵐ[volume]
      c₀ • fun z : ℂ ↦ stokesTermI Ω k u z + stokesTermII Ω u z + stokesTermIII Ω k u z := by
    filter_upwards [hae_rep] with z hz
    have h8 : (-8 * Complex.I * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 hpi)
    rw [Pi.smul_apply, smul_eq_mul]
    calc abOperator Ω k u z
        = (-8 * Complex.I * (Real.pi : ℂ) ^ 2)⁻¹ *
            ((-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z) := by
          rw [← mul_assoc, inv_mul_cancel₀ h8, one_mul]
      _ = (-8 * Complex.I * (Real.pi : ℂ) ^ 2)⁻¹ *
            (k⁻¹ * (stokesTermI Ω k u z + stokesTermII Ω u z + stokesTermIII Ω k u z)) := by
          rw [hz.2]
      _ = c₀ * (stokesTermI Ω k u z + stokesTermII Ω u z + stokesTermIII Ω k u z) := by
          dsimp [c₀]; simp only [mul_inv_rev]; ring
  have h1_mem : MemLp (stokesTermI Ω k u) (ENNReal.ofReal p) volume :=
    memLp_iff.mpr ((hI hu_cd hu_cpt).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_ind_mem.eLpNorm_lt_top))
  have h2_mem : MemLp (stokesTermII Ω u) (ENNReal.ofReal p) volume :=
    memLp_iff.mpr ((hII hu_cd.continuous.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_ind_mem.eLpNorm_lt_top))
  have h3_mem : MemLp (stokesTermIII Ω k u) (ENNReal.ofReal p) volume :=
    memLp_iff.mpr ((hIII hu_ind_mem hu_cd.continuous.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_ind_mem.eLpNorm_lt_top))
  rw [eLpNorm_congr_ae hae_eq, eLpNorm_const_smul]
  have htri : eLpNorm (stokesTermI Ω k u + stokesTermII Ω u + stokesTermIII Ω k u)
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C₁ + C₂ + C₃) * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
    calc eLpNorm (stokesTermI Ω k u + stokesTermII Ω u + stokesTermIII Ω k u)
          (ENNReal.ofReal p) volume
        ≤ eLpNorm (stokesTermI Ω k u + stokesTermII Ω u) (ENNReal.ofReal p) volume +
            eLpNorm (stokesTermIII Ω k u) (ENNReal.ofReal p) volume := eLpNorm_add_le Fact.out
      _ ≤ (eLpNorm (stokesTermI Ω k u) (ENNReal.ofReal p) volume +
            eLpNorm (stokesTermII Ω u) (ENNReal.ofReal p) volume) +
            eLpNorm (stokesTermIII Ω k u) (ENNReal.ofReal p) volume :=
          add_le_add_left (eLpNorm_add_le Fact.out) _
      _ ≤ (ENNReal.ofReal C₁ * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume +
            ENNReal.ofReal C₂ * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) +
            ENNReal.ofReal C₃ * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume :=
          add_le_add (add_le_add (hI hu_cd hu_cpt) (hII hu_cd.continuous.aestronglyMeasurable))
            (hIII hu_ind_mem hu_cd.continuous.aestronglyMeasurable)
      _ = ENNReal.ofReal (C₁ + C₂ + C₃) *
            eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
          rw [ENNReal.ofReal_add (by positivity) hC₃_pos.le,
            ENNReal.ofReal_add hC₁_pos.le hC₂_pos.le, add_mul, add_mul]
  calc ‖c₀‖ₑ * eLpNorm (stokesTermI Ω k u + stokesTermII Ω u + stokesTermIII Ω k u)
        (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal ‖c₀‖ *
          (ENNReal.ofReal (C₁ + C₂ + C₃) *
            eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) := by
        rw [← ofReal_norm]
        exact mul_le_mul_right htri _
    _ = ENNReal.ofReal (‖c₀‖ * (C₁ + C₂ + C₃)) *
          eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg c₀)]

end Papers.arxiv_2303_17501
