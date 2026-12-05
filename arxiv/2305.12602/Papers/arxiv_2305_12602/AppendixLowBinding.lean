module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the
quasi-steady state approximation of the Michaelis--Menten reaction mechanism at low enzyme
concentrations", arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2305_12602.Applications

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Section 5.2 Low-Binding Appendix (`k₁ → 0⁺` Asymptotics)

Formalization of Section 5.2 (`k₁ → 0⁺` singular perturbation asymptotics with `e₀` fixed) of
Eilertsen, Schnell, and Walcher (2023) under standard Lean axioms:
1. First-order manifold and drift approximations `\widehat g(s)` (`gHat`) and `-\widehat{v}(s)`
   (`reducedDriftHat`), together with exact `O(k₁²)` discrepancy bounds for `s ≥ 0`.
2. Six `k₁ → 0⁺` asymptotic limits: `ε_{SSl} / ε_{RS} → 1`, `t_{SSl} → (k_{-1} + k₂)⁻¹`,
   `C^* → (k_{-1} + k₂) / k₂`, `t_ℓ^\dagger` and `t_u^\dagger(1)` leading log scales, and
   `ε_L / (ε_{RS} k_{-1} / (k_{-1} + k₂)) → 1`.
3. Transient relative substrate depletion upper bound as `k₁ → 0⁺` (`eventually_initLoss_le_k1`).

## Main declarations

- `Papers.arxiv_2305_12602.Kinetics.scaleBindingRate`,
  `Papers.arxiv_2305_12602.Kinetics.withBindingFn`.
- `Papers.arxiv_2305_12602.Kinetics.gHat`,
  `Papers.arxiv_2305_12602.Kinetics.reducedDriftHat`,
  `Papers.arxiv_2305_12602.Kinetics.gHat_sub_qssManifold_bounds`,
  `Papers.arxiv_2305_12602.Kinetics.reducedDrift_sub_reducedDriftHat_bounds`.
- `Papers.arxiv_2305_12602.Kinetics.tendsto_epsSSl_div_epsRS_k1`,
  `Papers.arxiv_2305_12602.Kinetics.tendsto_tSSl_k1`,
  `Papers.arxiv_2305_12602.Kinetics.tendsto_cStar_k1`,
  `Papers.arxiv_2305_12602.Kinetics.tendsto_tEllDagger_div_k1`,
  `Papers.arxiv_2305_12602.Kinetics.tendsto_tUDagger_one_div_k1`,
  `Papers.arxiv_2305_12602.Kinetics.tendsto_epsL_div_k1`,
  `Papers.arxiv_2305_12602.Kinetics.eventually_initLoss_le_k1`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`, §5.2,
  lines 2071–2129): `\widehat g` (`gHat`), `-\widehat{v}` (`reducedDriftHat`), `O(k₁²)`
  discrepancy bounds, six `k₁ → 0⁺` limits, and substrate depletion bound
  (`eventually_initLoss_le_k1`).

## Formalization Notes

- In §5.2 (`sm_6_-_preprint.tex:2120`), the paper writes `\varepsilon_\infty` as a typographical
  slip for `\varepsilon_L` in `\varepsilon_L ~ \varepsilon_{RS} k_{-1} / (k_{-1} + k₂)`;
  `tendsto_epsL_div_k1` proves the true `\varepsilon_L` asymptotic.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics

section AppendixLowBinding

/-- Replace the substrate binding rate `k₁` while keeping `(s₀, e₀, k_{-1}, k₂)` fixed. -/
def scaleBindingRate (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) : Kinetics :=
  { p with k1 := k1, hk1 := hk1 }

/-- Unfolded defining equation for `scaleBindingRate`. -/
theorem scaleBindingRate_def (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    p.scaleBindingRate k1 hk1 = { p with k1 := k1, hk1 := hk1 } := by rfl

/-- Initial substrate `s₀` is preserved by `scaleBindingRate`. -/
@[simp] theorem scaleBindingRate_s0 (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).s0 = p.s0 := by rfl
/-- Initial enzyme concentration `e₀` is preserved by `scaleBindingRate`. -/
@[simp] theorem scaleBindingRate_e0 (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).e0 = p.e0 := by rfl
/-- Substrate binding rate of `scaleBindingRate p k1 hk1` is `k1`. -/
@[simp] theorem scaleBindingRate_k1 (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).k1 = k1 := by rfl
/-- Dissociation rate `k_{-1}` is preserved by `scaleBindingRate`. -/
@[simp] theorem scaleBindingRate_km1 (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).km1 = p.km1 := by rfl
/-- Catalytic turnover rate `k₂` is preserved by `scaleBindingRate`. -/
@[simp] theorem scaleBindingRate_k2 (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).k2 = p.k2 := by rfl
/-- Limiting rate `v_∞ = k₂ e₀` is preserved by `scaleBindingRate`. -/
@[simp] theorem scaleBindingRate_vInfty (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).vInfty = p.vInfty := by rfl

/-- Evaluate a kinetic functional `f : Kinetics → ℝ` as a total function of `k₁ > 0` (and `0`
for `k₁ ≤ 0`). -/
def withBindingFn (p : Kinetics) (f : Kinetics → ℝ) (k1 : ℝ) : ℝ :=
  if hk1 : 0 < k1 then f (p.scaleBindingRate k1 hk1) else 0

/-- Unfolded defining equation for `withBindingFn`. -/
theorem withBindingFn_def (p : Kinetics) (f : Kinetics → ℝ) (k1 : ℝ) :
    p.withBindingFn f k1 = if hk1 : 0 < k1 then f (p.scaleBindingRate k1 hk1) else 0 := by rfl

/-- Evaluation of `withBindingFn p f k1` at positive `k1`. -/
theorem withBindingFn_of_pos {p : Kinetics} (f : Kinetics → ℝ) {k1 : ℝ} (hk1 : 0 < k1) :
    p.withBindingFn f k1 = f (p.scaleBindingRate k1 hk1) := by simp [withBindingFn_def, hk1]

private lemma tendsto_nhdsGT_zero_of_continuousAt_k1 {f : ℝ → ℝ} {y : ℝ}
    (hc : ContinuousAt f 0) (hy : f 0 = y) : Tendsto f (𝓝[>] 0) (𝓝 y) :=
  hy ▸ hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_withBindingFn_of {p : Kinetics} {f : Kinetics → ℝ} (g : ℝ → ℝ)
    {l : Filter ℝ} (hfg : ∀ (k1 : ℝ) (hk1 : 0 < k1), f (p.scaleBindingRate k1 hk1) = g k1)
    (hg : Tendsto g (𝓝[>] 0) l) : Tendsto (p.withBindingFn f) (𝓝[>] 0) l :=
  hg.congr' (eventually_mem_nhdsWithin.mono fun k1 (hk1 : 0 < k1) ↦
    by rw [withBindingFn_of_pos f hk1, hfg k1 hk1])

private lemma mul_log_one_div_le_sqrt_k1 {x : ℝ} (hx : 0 < x) :
    x * Real.log (1 / x) ≤ Real.sqrt x := by
  let u : ℝ := 1 / Real.sqrt (Real.sqrt x)
  have hlog_eq : Real.log (1 / x) = 4 * Real.log u := by
    rw [show 1 / x = u ^ 4 by dsimp only [u]; rw [div_pow, one_pow,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x),
      Real.sq_sqrt hx.le], Real.log_pow]; norm_num
  have h4log_le : 4 * Real.log u ≤ u ^ 2 := by
    have := Real.log_le_sub_one_of_pos
      (one_div_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)))
    nlinarith [sq_nonneg (u - 2)]
  have hu2 : u ^ 2 = 1 / Real.sqrt x := by
    dsimp only [u]; rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
  calc x * Real.log (1 / x) ≤ x * u ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hx.le
    _ = Real.sqrt x := by
      rw [hu2, mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hx), Real.mul_self_sqrt hx.le]

private lemma tendsto_mul_log_const_div_zero_k1 {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ x * Real.log (C / x)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsGT_zero_of_continuousAt_k1 Real.continuous_sqrt.continuousAt Real.sqrt_zero)
      ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact mul_nonneg hx.1.le (Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact mul_log_one_div_le_sqrt_k1 hx.1
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log C + x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, add_zero] using ((tendsto_nhdsGT_zero_of_continuousAt_k1
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ x) 0) rfl).mul tendsto_const_nhds).add h0
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  dsimp only; rw [show C / x = C * (1 / x) by ring, Real.log_mul hC.ne' (one_div_ne_zero hx.ne')]
  ring

private lemma tendsto_log_one_div_atTop_k1 :
    Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_inv_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop).congr fun x ↦ (one_div x).symm)

private lemma select_q_for_uppertime_k1 (C_bound η : ℝ) (hη : 0 < η) :
    ∃ q : ℝ, 1 / 2 ≤ q ∧ q < 1 ∧ 1 / q < 1 + η ∧
      4 * q * Real.log (1 / q) * Real.log (4 * C_bound) < 1 := by
  have h1 : ∀ᶠ q in 𝓝[<] (1 : ℝ), 1 / 2 ≤ q ∧ q < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with _ hq
    exact ⟨hq.1.le, hq.2⟩
  have h2 : Tendsto (fun q : ℝ ↦ 1 / q) (𝓝[<] 1) (𝓝 1) := by
    simpa only [div_one] using (show ContinuousAt (fun q : ℝ ↦ 1 / q) 1 by
      fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have hc : ContinuousAt (fun q : ℝ ↦ 4 * q * Real.log (1 / q) * Real.log (4 * C_bound)) 1 :=
    ((by fun_prop : ContinuousAt (fun q : ℝ ↦ 4 * q) 1).mul
      ((by fun_prop (disch := norm_num) : ContinuousAt (fun q : ℝ ↦ 1 / q) 1).log
        (by norm_num))).mul continuousAt_const
  have h3 : Tendsto (fun q : ℝ ↦ 4 * q * Real.log (1 / q) * Real.log (4 * C_bound))
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [div_one, Real.log_one, mul_zero, zero_mul] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨q, hq1, hq2, hq3⟩ :=
    (h1.and ((h2.eventually (gt_mem_nhds (by linarith : 1 < 1 + η))).and
      (h3.eventually (gt_mem_nhds zero_lt_one)))).exists
  exact ⟨q, hq1.1, hq1.2, hq2, hq3⟩

private lemma eventually_epsSSl_uppertime_k1 {fn : ℝ → ℝ} (ht : Tendsto fn (𝓝[>] 0) (𝓝 0))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      fn x < Real.exp (-1) ∧ fn x ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2 := by
  have hpos : 0 < (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hq0 (Real.log_pos ((one_lt_div hq0).mpr hq1))))
  filter_upwards [ht.eventually (gt_mem_nhds (Real.exp_pos (-1))),
    ht.eventually (gt_mem_nhds hpos)] with _ h1 h2
  exact ⟨h1, h2.le⟩

/-- First-order approximation `\widehat g(s) = k₁ e₀ s / (k_{-1} + k₂)` to the QSS manifold for
`k₁ → 0⁺` (Section 5.2). -/
def gHat (p : Kinetics) (sv : ℝ) : ℝ := p.k1 * p.e0 * sv / (p.km1 + p.k2)
/-- Unfolded defining equation for `gHat`. -/
theorem gHat_def (p : Kinetics) (sv : ℝ) :
    p.gHat sv = p.k1 * p.e0 * sv / (p.km1 + p.k2) := by rfl

/-- First-order approximation `-\widehat{v}(s) = -(k₁ k₂ e₀ s / (k_{-1} + k₂))` to the reduced
Michaelis--Menten drift for `k₁ → 0⁺` (Section 5.2). -/
def reducedDriftHat (p : Kinetics) (sv : ℝ) : ℝ := -(p.k1 * p.k2 * p.e0 * sv / (p.km1 + p.k2))
/-- Unfolded defining equation for `reducedDriftHat`. -/
theorem reducedDriftHat_def (p : Kinetics) (sv : ℝ) :
    p.reducedDriftHat sv = -(p.k1 * p.k2 * p.e0 * sv / (p.km1 + p.k2)) := by rfl

/-- Exact `O(k₁²)` discrepancy between `\widehat g(s)` and `g(s)` for `s ≥ 0`. -/
theorem gHat_sub_qssManifold_bounds (p : Kinetics) {sv : ℝ} (hsv : 0 ≤ sv) :
    0 ≤ p.gHat sv - p.qssManifold sv ∧
      p.gHat sv - p.qssManifold sv ≤ p.k1 ^ 2 * p.e0 * sv ^ 2 / (p.km1 + p.k2) ^ 2 := by
  rw [p.gHat_def, p.qssManifold_eq_rate]
  have hk12 : 0 < p.km1 + p.k2 := add_pos p.hkm1 p.hk2
  have hden : 0 < p.km1 + p.k2 + p.k1 * sv := by linarith [mul_nonneg p.hk1.le hsv]
  rw [show p.k1 * p.e0 * sv / (p.km1 + p.k2) - p.k1 * p.e0 * sv / (p.km1 + p.k2 + p.k1 * sv) =
      p.k1 ^ 2 * p.e0 * sv ^ 2 / ((p.km1 + p.k2) * (p.km1 + p.k2 + p.k1 * sv)) by
    field_simp [hk12.ne', hden.ne']; ring]
  refine ⟨div_nonneg (by positivity [p.hk1, p.he0, hsv]) (mul_pos hk12 hden).le, ?_⟩
  rw [show (p.km1 + p.k2) ^ 2 = (p.km1 + p.k2) * (p.km1 + p.k2) by ring]
  exact div_le_div_of_nonneg_left (by positivity [p.hk1, p.he0, hsv]) (mul_pos hk12 hk12)
    (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg p.hk1.le hsv]) hk12.le)

/-- Exact `O(k₁²)` discrepancy between `reducedDrift s` and `reducedDriftHat s` for `s ≥ 0`. -/
theorem reducedDrift_sub_reducedDriftHat_bounds (p : Kinetics) {sv : ℝ} (hsv : 0 ≤ sv) :
    0 ≤ p.reducedDrift sv - p.reducedDriftHat sv ∧
      p.reducedDrift sv - p.reducedDriftHat sv ≤
        p.k1 ^ 2 * p.k2 * p.e0 * sv ^ 2 / (p.km1 + p.k2) ^ 2 := by
  have heq :
      p.reducedDrift sv - p.reducedDriftHat sv = p.k2 * (p.gHat sv - p.qssManifold sv) := by
    rw [p.reducedDrift_eq_rate, p.reducedDriftHat_def, p.gHat_def, p.qssManifold_eq_rate]; ring
  have hg := p.gHat_sub_qssManifold_bounds hsv
  rw [heq, show p.k1 ^ 2 * p.k2 * p.e0 * sv ^ 2 / (p.km1 + p.k2) ^ 2 =
    p.k2 * (p.k1 ^ 2 * p.e0 * sv ^ 2 / (p.km1 + p.k2) ^ 2) by ring]
  exact ⟨mul_nonneg p.hk2.le hg.1, mul_le_mul_of_nonneg_left hg.2 p.hk2.le⟩

private lemma scaleBindingRate_epsRS (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).epsRS = k1 * p.e0 / (p.km1 + p.k2) := by rw [epsRS_eq_rate]; simp

private lemma scaleBindingRate_epsSSl (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).epsSSl = k1 * p.e0 / (p.km1 + p.k2 + k1 * p.s0) := by
  rw [epsSSl_eq_rate]; simp

private lemma scaleBindingRate_tSSl (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).tSSl = (p.km1 + p.k2 + k1 * p.s0)⁻¹ := by
  rw [tSSl_eq_rate]; simp

private lemma scaleBindingRate_cStar (p : Kinetics) (k1 : ℝ) (hk1 : 0 < k1) :
    (p.scaleBindingRate k1 hk1).cStar =
      (p.km1 + p.k2 + k1 * p.s0) ^ 2 / (p.k2 * (p.km1 + p.k2)) := by
  rw [cStar_def, km_def]; simp; field_simp [hk1.ne']

private lemma tendsto_epsSSl_zero_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn Kinetics.epsSSl) (𝓝[>] 0) (𝓝 0) :=
  tendsto_withBindingFn_of (fun k1 ↦ k1 * p.e0 / (p.km1 + p.k2 + k1 * p.s0))
    p.scaleBindingRate_epsSSl (tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop (disch :=
      simp only [zero_mul, add_zero]; exact (add_pos p.hkm1 p.hk2).ne')) (by simp))

private lemma tendsto_epsRS_nhdsGT_k1 (p : Kinetics) :
    Tendsto (fun k1 : ℝ ↦ k1 * p.e0 / (p.km1 + p.k2)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop) (by simp),
    eventually_mem_nhdsWithin.mono fun _ hk1 ↦ div_pos (mul_pos hk1 p.he0) (add_pos p.hkm1 p.hk2)⟩

private lemma tendsto_log_epsRS_atTop_k1_raw (p : Kinetics) :
    Tendsto (fun k1 : ℝ ↦ Real.log (1 / (k1 * p.e0 / (p.km1 + p.k2))) +
      Real.log ((p.km1 + p.k2) / p.k2)) (𝓝[>] 0) atTop :=
  (tendsto_log_one_div_atTop_k1.comp p.tendsto_epsRS_nhdsGT_k1).atTop_add tendsto_const_nhds

private lemma tendsto_k1_mul_log_epsRS_k1_zero (p : Kinetics) :
    Tendsto (fun k1 : ℝ ↦ k1 * (Real.log (1 / (k1 * p.e0 / (p.km1 + p.k2))) +
      Real.log ((p.km1 + p.k2) / p.k2))) (𝓝[>] 0) (𝓝 0) := by
  have hk12 : 0 < p.km1 + p.k2 := add_pos p.hkm1 p.hk2
  refine (tendsto_mul_log_const_div_zero_k1
    (by positivity [hk12, p.he0, p.hk2] : 0 < (p.km1 + p.k2) ^ 2 / (p.e0 * p.k2))).congr'
    (eventually_mem_nhdsWithin.mono fun k1 (hk1 : 0 < k1) ↦ ?_)
  dsimp only; rw [← Real.log_mul (one_div_ne_zero (div_pos (mul_pos hk1 p.he0) hk12).ne')
    (div_pos hk12 p.hk2).ne']
  congr 2; field_simp [hk1.ne', p.he0.ne', p.hk2.ne']

private lemma tendsto_div_k1_scale_of_sub {p : Kinetics} {f : Kinetics → ℝ}
    (hsub : Tendsto (p.withBindingFn fun r ↦ f r -
      (r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2)))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (p.withBindingFn fun r ↦ f r /
      ((r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))))
      (𝓝[>] 0) (𝓝 1) := by
  let S (r : Kinetics) :=
    (r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))
  have hg : Tendsto (p.withBindingFn S) (𝓝[>] 0) atTop := tendsto_withBindingFn_of _
    (fun k1 hk1 ↦ by simp only [S, p.scaleBindingRate_epsRS k1 hk1, scaleBindingRate_km1,
      scaleBindingRate_k2]) (Filter.Tendsto.const_mul_atTop
      (inv_pos.mpr (add_pos p.hkm1 p.hk2)) p.tendsto_log_epsRS_atTop_k1_raw)
  have hadd : Tendsto (fun k1 ↦ 1 + (p.withBindingFn f k1 - p.withBindingFn S k1) /
      p.withBindingFn S k1) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ((hsub.congr'
      (eventually_mem_nhdsWithin.mono fun k1 (hk1 : 0 < k1) ↦ by
        simp only [withBindingFn_of_pos _ hk1, S])).div_atTop hg)
  refine hadd.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hg.eventually_gt_atTop 0] with k1 (hk1 : 0 < k1) hp
  simp only [withBindingFn_of_pos _ hk1] at hp ⊢; dsimp only [S] at hp
  rw [one_add_div hp.ne']; congr 1; ring

/-- Asymptotic ratio `ε_{SSl} / ε_{RS} → 1` as `k₁ → 0⁺`. -/
theorem tendsto_epsSSl_div_epsRS_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn fun r ↦ r.epsSSl / r.epsRS) (𝓝[>] 0) (𝓝 1) := by
  have hk12 : 0 < p.km1 + p.k2 := add_pos p.hkm1 p.hk2
  refine tendsto_withBindingFn_of (fun k1 ↦ (p.km1 + p.k2) / (p.km1 + p.k2 + k1 * p.s0))
    (fun k1 hk1 ↦ by
      rw [p.scaleBindingRate_epsSSl k1 hk1, p.scaleBindingRate_epsRS k1 hk1]
      field_simp [hk1.ne', p.he0.ne', hk12.ne'])
    (tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop (disch := simp [hk12.ne']))
      (by simp only [zero_mul, add_zero]; exact div_self hk12.ne'))

/-- Segel--Slemrod timescale satisfies `t_{SSl} → (k_{-1} + k₂)⁻¹` as `k₁ → 0⁺`. -/
theorem tendsto_tSSl_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn Kinetics.tSSl) (𝓝[>] 0) (𝓝 (p.km1 + p.k2)⁻¹) :=
  tendsto_withBindingFn_of (fun k1 ↦ (p.km1 + p.k2 + k1 * p.s0)⁻¹) p.scaleBindingRate_tSSl
    (tendsto_nhdsGT_zero_of_continuousAt_k1
      (by fun_prop (disch := simp [(add_pos p.hkm1 p.hk2).ne'])) (by simp))

/-- Auxiliary constant satisfies `C^* → (k_{-1} + k₂) / k₂` as `k₁ → 0⁺`. -/
theorem tendsto_cStar_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn Kinetics.cStar) (𝓝[>] 0) (𝓝 ((p.km1 + p.k2) / p.k2)) := by
  have hk12 : 0 < p.km1 + p.k2 := add_pos p.hkm1 p.hk2
  exact tendsto_withBindingFn_of
    (fun k1 ↦ (p.km1 + p.k2 + k1 * p.s0) ^ 2 / (p.k2 * (p.km1 + p.k2)))
    p.scaleBindingRate_cStar (tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop)
      (by simp only [zero_mul, add_zero]; field_simp [hk12.ne', p.hk2.ne']))

/-- Difference between `t_ℓ^\dagger` and its leading `k₁ → 0⁺` log scale tends to `0`. -/
theorem tendsto_tEllDagger_sub_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn fun r ↦ r.tEllDagger -
      (r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2)))
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := p.km1 + p.k2
  have hK : 0 < K := add_pos p.hkm1 p.hk2
  refine tendsto_withBindingFn_of
    (fun k1 ↦ (K + k1 * p.s0)⁻¹ * (1 - k1 * p.e0 / (K + k1 * p.s0)) *
      (Real.log (1 / (k1 * p.e0 / (K + k1 * p.s0))) + Real.log (K / p.k2)) -
      K⁻¹ * (Real.log (1 / (k1 * p.e0 / K)) + Real.log (K / p.k2))) (fun k1 hk1 ↦ by
    rw [tEllDagger_def, p.scaleBindingRate_tSSl k1 hk1, p.scaleBindingRate_epsSSl k1 hk1,
      p.scaleBindingRate_epsRS k1 hk1, scaleBindingRate_km1, scaleBindingRate_k2]) ?_
  let ha_fn (k1 : ℝ) :=
    -p.s0 / K * (K + k1 * p.s0)⁻¹ - (K + k1 * p.s0)⁻¹ * (p.e0 / (K + k1 * p.s0))
  have ha : Tendsto ha_fn (𝓝[>] 0) (𝓝 (-p.s0 / K * K⁻¹ - K⁻¹ * (p.e0 / K))) :=
    tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop (disch := simp [hK.ne'])) (by simp [ha_fn])
  let g2 (k1 : ℝ) :=
    (K + k1 * p.s0)⁻¹ * (1 - k1 * p.e0 / (K + k1 * p.s0)) * Real.log ((K + k1 * p.s0) / K)
  have h2 : Tendsto g2 (𝓝[>] 0) (𝓝 0) := tendsto_nhdsGT_zero_of_continuousAt_k1
    ((by fun_prop (disch := simp [hK.ne']) :
      ContinuousAt (fun k1 : ℝ ↦ (K + k1 * p.s0)⁻¹ * (1 - k1 * p.e0 / (K + k1 * p.s0))) 0).mul
      ((by fun_prop : ContinuousAt (fun k1 : ℝ ↦ (K + k1 * p.s0) / K) 0).log (by simp [hK.ne'])))
    (by simp [g2, hK.ne'])
  have hsum := (ha.mul p.tendsto_k1_mul_log_epsRS_k1_zero).add h2
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' (eventually_mem_nhdsWithin.mono fun k1 (hk1 : 0 < k1) ↦ ?_)
  dsimp only [ha_fn, g2]
  have hden : 0 < K + k1 * p.s0 := by positivity [hK, hk1, p.hs0]
  rw [show 1 / (k1 * p.e0 / (K + k1 * p.s0)) = (1 / (k1 * p.e0 / K)) * ((K + k1 * p.s0) / K) by
      field_simp [hk1.ne', p.he0.ne', hK.ne'],
    Real.log_mul (one_div_ne_zero (div_pos (mul_pos hk1 p.he0) hK).ne') (div_pos hden hK).ne']
  set D := K + k1 * p.s0; field_simp [hK.ne', (show D ≠ 0 from hden.ne')]; dsimp only [D]; ring

/-- Asymptotic ratio of `t_ℓ^\dagger` to its leading `k₁ → 0⁺` scale tends to `1`. -/
theorem tendsto_tEllDagger_div_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn fun r ↦ r.tEllDagger /
      ((r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))))
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_div_k1_scale_of_sub p.tendsto_tEllDagger_sub_k1

/-- Difference between `t_u^\dagger(1)` and its leading `k₁ → 0⁺` log scale tends to `0`. -/
theorem tendsto_tUDagger_one_sub_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn fun r ↦ r.tUDagger 1 -
      (r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2)))
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := p.km1 + p.k2
  have hK : 0 < K := add_pos p.hkm1 p.hk2
  refine tendsto_withBindingFn_of (fun k1 ↦ (K + k1 * p.s0)⁻¹ *
      Real.log (1 + 1 / (k1 * p.e0 / (K + k1 * p.s0)) * ((K + k1 * p.s0) ^ 2 / (p.k2 * K))) -
      K⁻¹ * (Real.log (1 / (k1 * p.e0 / K)) + Real.log (K / p.k2))) (fun k1 hk1 ↦ by
    rw [tUDagger_def, p.scaleBindingRate_tSSl k1 hk1, p.scaleBindingRate_epsSSl k1 hk1,
      p.scaleBindingRate_cStar k1 hk1, p.scaleBindingRate_epsRS k1 hk1,
      scaleBindingRate_km1, scaleBindingRate_k2]; simp only [div_one, mul_one]; rfl) ?_
  have ha : Tendsto (fun k1 : ℝ ↦ -p.s0 / K * (K + k1 * p.s0)⁻¹) (𝓝[>] 0) (𝓝 (-p.s0 / K * K⁻¹)) :=
    tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop (disch := simp [hK.ne'])) (by simp)
  let g2 (k1 : ℝ) := (K + k1 * p.s0)⁻¹ *
    Real.log (k1 * p.e0 / K * (p.k2 / K) + ((K + k1 * p.s0) / K) ^ 3)
  have h2 : Tendsto g2 (𝓝[>] 0) (𝓝 0) := tendsto_nhdsGT_zero_of_continuousAt_k1
    ((by fun_prop (disch := simp [hK.ne']) : ContinuousAt (fun k1 : ℝ ↦ (K + k1 * p.s0)⁻¹) 0).mul
      ((by fun_prop : ContinuousAt (fun k1 : ℝ ↦ k1 * p.e0 / K * (p.k2 / K) +
        ((K + k1 * p.s0) / K) ^ 3) 0).log (by simp [hK.ne']))) (by simp [g2, hK.ne'])
  have hsum := (ha.mul p.tendsto_k1_mul_log_epsRS_k1_zero).add h2
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' (eventually_mem_nhdsWithin.mono fun k1 (hk1 : 0 < k1) ↦ ?_)
  dsimp only [g2]
  have hden : 0 < K + k1 * p.s0 := by positivity [hK, hk1, p.hs0]
  have heps : 0 < k1 * p.e0 / K := div_pos (mul_pos hk1 p.he0) hK
  have hrem : 0 < k1 * p.e0 / K * (p.k2 / K) + ((K + k1 * p.s0) / K) ^ 3 := by
    positivity [heps, hden, p.hk2, hK]
  rw [show 1 + 1 / (k1 * p.e0 / (K + k1 * p.s0)) * ((K + k1 * p.s0) ^ 2 / (p.k2 * K)) =
      (1 / (k1 * p.e0 / K) * (K / p.k2)) *
        (k1 * p.e0 / K * (p.k2 / K) + ((K + k1 * p.s0) / K) ^ 3) by
      field_simp [hk1.ne', p.he0.ne', hK.ne', p.hk2.ne', hden.ne'],
    Real.log_mul (mul_ne_zero (one_div_ne_zero heps.ne') (div_pos hK p.hk2).ne') hrem.ne',
    Real.log_mul (one_div_ne_zero heps.ne') (div_pos hK p.hk2).ne']
  set D := K + k1 * p.s0; field_simp [hK.ne', (show D ≠ 0 from hden.ne')]; dsimp only [D]; ring

/-- Asymptotic ratio of `t_u^\dagger(1)` to its leading `k₁ → 0⁺` scale tends to `1`. -/
theorem tendsto_tUDagger_one_div_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn fun r ↦ r.tUDagger 1 /
      ((r.km1 + r.k2)⁻¹ * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))))
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_div_k1_scale_of_sub p.tendsto_tUDagger_one_sub_k1

/-- Asymptotic expansion `ε_L ~ ε_{RS} k_{-1} / (k_{-1} + k₂)` as `k₁ → 0⁺` (Section 5.2; source
writes `\varepsilon_\infty` as a typographical slip for `\varepsilon_L`). -/
theorem tendsto_epsL_div_k1 (p : Kinetics) :
    Tendsto (p.withBindingFn fun r ↦ r.epsL / (r.epsRS * (r.km1 / (r.km1 + r.k2))))
      (𝓝[>] 0) (𝓝 1) := by
  have hk12 : 0 < p.km1 + p.k2 := add_pos p.hkm1 p.hk2
  refine tendsto_withBindingFn_of
    (fun k1 ↦ ((p.km1 + p.k2 + k1 * p.s0) * (p.km1 + k1 * p.s0)) / (p.km1 * (p.km1 + p.k2)))
    (fun k1 hk1 ↦ by
      rw [epsL_eq_rate, epsRS_eq_rate]
      simp only [scaleBindingRate_k1, scaleBindingRate_e0, scaleBindingRate_km1,
        scaleBindingRate_k2, scaleBindingRate_s0]
      field_simp [hk1.ne', p.he0.ne', hk12.ne', p.hkm1.ne'])
    (tendsto_nhdsGT_zero_of_continuousAt_k1 (by fun_prop) (by
      simp only [zero_mul, add_zero]
      rw [mul_comm (p.km1 + p.k2) p.km1, div_self (mul_pos p.hkm1 hk12).ne']))

private lemma tendsto_log_upper_div_epsRS_k1 (p : Kinetics) {q : ℝ} (hq : 0 < q) :
    Tendsto (p.withBindingFn fun r ↦ Real.log (1 + (r.cStar / q) * (1 / r.epsSSl)) /
      (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))) (𝓝[>] 0) (𝓝 1) := by
  let K : ℝ := p.km1 + p.k2; let C_lim : ℝ := K / p.k2
  have hK : 0 < K := add_pos p.hkm1 p.hk2; have hC : 0 < C_lim := div_pos hK p.hk2
  refine tendsto_withBindingFn_of (fun k1 ↦ Real.log (1 + ((K + k1 * p.s0) ^ 2 / (p.k2 * K) / q) *
      (1 / (k1 * p.e0 / (K + k1 * p.s0)))) /
      (Real.log (1 / (k1 * p.e0 / K)) + Real.log C_lim)) (fun k1 hk1 ↦ by
    rw [p.scaleBindingRate_cStar k1 hk1, p.scaleBindingRate_epsSSl k1 hk1,
      p.scaleBindingRate_epsRS k1 hk1, scaleBindingRate_km1, scaleBindingRate_k2]) ?_
  let arg (k1 : ℝ) : ℝ :=
    k1 * p.e0 / K + ((K + k1 * p.s0) ^ 2 / (p.k2 * K) / q) * ((K + k1 * p.s0) / K)
  have harg0 : arg 0 = C_lim / q := by
    dsimp only [arg, C_lim]; field_simp [hK.ne', p.hk2.ne', hq.ne']; ring
  have hrem : Tendsto (fun k1 : ℝ ↦ Real.log (arg k1) - Real.log C_lim)
      (𝓝[>] 0) (𝓝 (Real.log (C_lim / q) - Real.log C_lim)) :=
    (tendsto_nhdsGT_zero_of_continuousAt_k1 ((by fun_prop : ContinuousAt arg 0).log
      (by rw [harg0]; exact (div_pos hC hq).ne')) (by rw [harg0])).sub tendsto_const_nhds
  have h1 : Tendsto (fun k1 : ℝ ↦ 1 + (Real.log (arg k1) - Real.log C_lim) /
      (Real.log (1 / (k1 * p.e0 / K)) + Real.log C_lim)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hrem.div_atTop p.tendsto_log_epsRS_atTop_k1_raw)
  refine h1.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    p.tendsto_log_epsRS_atTop_k1_raw.eventually_gt_atTop 0] with k1 (hk1 : 0 < k1) hpos
  have hden : 0 < K + k1 * p.s0 := by positivity [hK, hk1, p.hs0]
  have hrs : 0 < k1 * p.e0 / K := div_pos (mul_pos hk1 p.he0) hK
  have hrem_pos : 0 < arg k1 := by dsimp only [arg]; positivity [hrs, hden, p.hk2, hK, hq]
  rw [show 1 + ((K + k1 * p.s0) ^ 2 / (p.k2 * K) / q) * (1 / (k1 * p.e0 / (K + k1 * p.s0))) =
      (1 / (k1 * p.e0 / K)) * arg k1 by
      dsimp only [arg]; field_simp [hk1.ne', p.he0.ne', hK.ne', p.hk2.ne', hq.ne', hden.ne'],
    Real.log_mul (one_div_ne_zero hrs.ne') hrem_pos.ne', one_add_div hpos.ne']
  congr 1; ring

/-- Transient substrate depletion asymptotic upper bound as `k₁ → 0⁺` (Section 5.2). -/
theorem eventually_initLoss_le_k1 (p : Kinetics) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k1 in 𝓝[>] (0 : ℝ),
      p.withBindingFn (fun r ↦ (r.s0 - r.sCrossVal) / r.s0) k1 ≤
        (1 + δ) * p.withBindingFn (fun r ↦
          r.epsRS * (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))) k1 := by
  let C_lim : ℝ := (p.km1 + p.k2) / p.k2
  obtain ⟨q, hq_half, hq1, _, hq_cond⟩ :=
    select_q_for_uppertime_k1 (2 * C_lim) (δ / 2) (half_pos hδ)
  have hq0 : 0 < q := by linarith
  have hlog_pos_ev : ∀ᶠ k1 in 𝓝[>] (0 : ℝ), 0 < p.withBindingFn (fun r ↦
      Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2)) k1 :=
    (tendsto_withBindingFn_of _ (fun k1 hk1 ↦ by
      rw [p.scaleBindingRate_epsRS k1 hk1, scaleBindingRate_km1, scaleBindingRate_k2])
      p.tendsto_log_epsRS_atTop_k1_raw).eventually_gt_atTop 0
  have hprod_lim : Tendsto (fun k1 : ℝ ↦
      (1 / q) * p.withBindingFn (fun r ↦ r.epsSSl / r.epsRS) k1 *
        p.withBindingFn (fun r ↦ Real.log (1 + (r.cStar / q) * (1 / r.epsSSl)) /
          (Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2))) k1)
      (𝓝[>] 0) (𝓝 (1 / q)) := by
    simpa only [mul_one] using ((tendsto_const_nhds (x := 1 / q)).mul
      p.tendsto_epsSSl_div_epsRS_k1).mul (p.tendsto_log_upper_div_epsRS_k1 hq0)
  filter_upwards [eventually_mem_nhdsWithin,
    p.tendsto_cStar_k1.eventually ((gt_mem_nhds (show C_lim < 2 * C_lim by
      linarith [div_pos (add_pos p.hkm1 p.hk2) p.hk2])).mono fun _ h ↦ h.le),
    eventually_epsSSl_uppertime_k1 p.tendsto_epsSSl_zero_k1 hq0 hq1, hlog_pos_ev,
    (hprod_lim.eventually (gt_mem_nhds (by linarith : 1 / q < 1 + δ))).mono fun _ h ↦ h.le]
    with k1 (hk1 : 0 < k1) hcle ⟨h1, h2⟩ hpos hprod
  set r := p.scaleBindingRate k1 hk1
  simp only [withBindingFn_of_pos _ hk1] at hcle h1 h2 hpos hprod ⊢
  have hcond_r : 4 * q * Real.log (1 / q) * Real.log (4 * r.cStar) < 1 := by
    have hlog_4c := Real.log_le_log (by positivity [r.cStar_pos])
      (by linarith : 4 * r.cStar ≤ 4 * (2 * C_lim))
    linarith [mul_le_mul_of_nonneg_left hlog_4c (by
      positivity [hq0, Real.log_pos ((one_lt_div hq0).mpr hq1)] : 0 ≤ 4 * q * Real.log (1 / q))]
  have hcrit := r.isMMSolution_mmSol.uppertime_criteria hq_half hq1 hcond_r h1 h2
  have hup := r.isMMSolution_mmSol.initLoss_upper_bound hq0 (hcrit.2.1.trans hcrit.2.2)
  have hup' := r.isMMSolution_mmSol.sCross_eq_sCrossVal ▸ hup.1.trans hup.2
  refine (hup'.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hprod (mul_pos r.epsRS_pos hpos).le)
  set L1 := Real.log (1 + (r.cStar / q) * (1 / r.epsSSl))
  set L2 := Real.log (1 / r.epsRS) + Real.log ((r.km1 + r.k2) / r.k2)
  dsimp only [r]; field_simp [(p.scaleBindingRate k1 hk1).epsRS_pos.ne', hpos.ne', hq0.ne']

end AppendixLowBinding

end Kinetics

end Papers.arxiv_2305_12602
