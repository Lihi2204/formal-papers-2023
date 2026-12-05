module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19364.LocalExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Starlikeness Lemma, Energy Monotonicity, and ODE Continuation

Lemma 2.1, monotonicity of the energy functional $E(r) = r^2 v(r)^{2\delta}$, endpoint
Picard–Lindelöf continuation, and maximal-interval gluing for the
radial $k$-Hessian profile ODE in Section 2 of `arXiv:2305.19364`.

## Main declarations

* `Papers.arxiv_2305_19364.radialProfile_starlike_and_deriv_sign`: Lemma 2.1,
  establishing $v(r) + \delta r v'(r) > 0$ on $[0, R_0)$ and the sign of
  $v'(r)$ on $(0, R_0)$.
* `Papers.arxiv_2305_19364.energy_function_deriv_pos`: strict positivity of
  $E'(r) = 2 r v(r)^{2\delta - 1} (v(r) + \delta r v'(r))$ on $(0, R_0)$.
* `Papers.arxiv_2305_19364.extend_radialProfileODESolution_at_endpoint`: local $C^2$ continuation
  of a radial profile ODE solution past $R_1 > 0$ under uniform bounds away from $v = 0$ and
  $v' = 0$.
* `Papers.arxiv_2305_19364.exists_global_radialProfile_of_apriori_bounds`: maximal-interval
  gluing producing a global solution on $[0, \infty)$ from a priori bounds on finite intervals.

## Source correspondence

* Section 1 (`k-Hessian_similarity_solutions.tex`, lines 174–180): energy functional $E(r)$.
* Section 2 (`k-Hessian_similarity_solutions.tex`, lines 221–285): Lemma 2.1,
  , , , , and
  .

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2305_19364

/-! ### 1. Elementary Calculus and Flux Integration Helpers -/

private lemma hasDerivAt_integral_Icc {g : ℝ → ℝ} {a b r : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (fun s ↦ ∫ τ in a..s, g τ) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hg r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2))

private lemma continuousOn_integral_Icc_from {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (fun r ↦ ∫ s in a..r, g s) (Set.Icc a b) := by
  have hgi : ∀ u v : ℝ, IntervalIntegrable ((Set.Icc a b).indicator g) volume u v := fun _ _ ↦
    (hg.integrableOn_Icc.integrable_indicator measurableSet_Icc).intervalIntegrable
  refine (intervalIntegral.continuous_primitive hgi a).continuousOn.congr fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hr.1] at hs
  exact (Set.indicator_of_mem (⟨hs.1, hs.2.trans hr.2⟩ : s ∈ Set.Icc a b) g).symm

private lemma monotoneOn_of_hasDerivAt_nonneg_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (deriv f x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv f x) :
    MonotoneOn f (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact hnonneg

private lemma integral_abs_le_const_Icc' {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hpt : ∀ s ∈ Set.Icc a b, |g s| ≤ C) :
    |∫ s in a..b, g s| ≤ C * (b - a) :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hg.abs (continuous_const.intervalIntegrable a b)
      hpt).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))

private def iccProdMap {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b)) :
    C(Set.Icc a b, ℝ × ℝ) :=
  ⟨fun x ↦ (f₁ x.1, f₂ x.1),
    (hf₁.comp_continuous continuous_subtype_val fun x ↦ x.2).prodMk
      (hf₂.comp_continuous continuous_subtype_val fun x ↦ x.2)⟩

private def extendIccProd {a b : ℝ} (hab : a ≤ b) (φ : C(Set.Icc a b, ℝ × ℝ)) (t : ℝ) :
    ℝ × ℝ :=
  φ ⟨max a (min t b), ⟨le_max_left a _, max_le hab (min_le_right t b)⟩⟩

private lemma continuous_extendIccProd {a b : ℝ} (hab : a ≤ b) (φ : C(Set.Icc a b, ℝ × ℝ)) :
    Continuous (extendIccProd hab φ) :=
  φ.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)

private lemma extendIccProd_eq_of_mem {a b : ℝ} (hab : a ≤ b) (φ : C(Set.Icc a b, ℝ × ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : extendIccProd hab φ t = φ ⟨t, ht⟩ := by
  simp [extendIccProd, min_eq_left ht.2, max_eq_right ht.1]

/-- Second-derivative formula solved from the radial $k$-Hessian ODE at $r > 0$ when $v'(r) \ne 0$:
$v''(r) = -\frac{n-k}{k r} v'(r) - \frac{r^{k-1} (\alpha v(r) + \beta r v'(r))}{k c_{n,k}
(v'(r))^{k-1}}$. -/
private lemma second_deriv_radialProfile_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : ℝ} {v : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hv_cd : ContDiffAt ℝ 2 v r)
    (hdv_ne : deriv v r ≠ 0)
    (hode : hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
        deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
      α * v r + β * r * deriv v r = 0) :
    deriv (deriv v) r =
      -(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * deriv v r -
        r ^ (k - 1) * (α * v r + β * r * deriv v r) /
          ((k : ℝ) * hessianRadialConst n k * (deriv v r) ^ (k - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hq_ne : (deriv v r / r) ^ (k - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hdv_ne hr.ne')
  rw [radial_kHessian_expanded hk1 hkn hr hv_cd] at hode
  have h1 : hessianRadialConst n k *
      ((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
        ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k) =
      -(α * v r + β * r * deriv v r) := by linarith
  have h2 : (k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r =
      -(α * v r + β * r * deriv v r) / hessianRadialConst n k -
        ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k := by
    have h1' : (k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
        ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k =
        -(α * v r + β * r * deriv v r) / hessianRadialConst n k := by
      rw [eq_div_iff hc_pos.ne', mul_comm]; exact h1
    linarith
  have hpow_split : (deriv v r / r) ^ k = (deriv v r / r) ^ (k - 1) * (deriv v r / r) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow_split] at h2
  have h3 : deriv (deriv v) r =
      (-(α * v r + β * r * deriv v r) / hessianRadialConst n k -
        ((n - k : ℕ) : ℝ) * ((deriv v r / r) ^ (k - 1) * (deriv v r / r))) /
        ((k : ℝ) * (deriv v r / r) ^ (k - 1)) := by
    rw [eq_div_iff (mul_ne_zero hk_pos.ne' hq_ne), mul_comm]; exact h2
  rw [h3, div_pow]
  field_simp [hk_pos.ne', hc_pos.ne', hr.ne', hdv_ne]
  ring

/-- Flux difference identity on $[\varepsilon, r] \subset (0, R_0)$:
$c_{n,k} r^{n-k} (v'(r))^k - c_{n,k} \varepsilon^{n-k} (v'(\varepsilon))^k =
-\alpha \int_\varepsilon^r s^{n-1} (v(s) + (\beta/\alpha) s v'(s))\,ds$. -/
private lemma radial_flux_sub_eq_starlike_integral {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β R₀ : ℝ} (hα : α ≠ 0) {v : ℝ → ℝ} {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hrR₀ : r < R₀)
    (hv_cd : ContDiffOn ℝ 2 v (Set.Ioo 0 R₀))
    (hode : ∀ s ∈ Set.Ioo 0 R₀,
      hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
          deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s +
        α * v s + β * s * deriv v s = 0) :
    hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) -
        hessianRadialConst n k * (ε ^ (n - k) * (deriv v ε) ^ k) =
      -α * ∫ s in ε..r, s ^ (n - 1) * (v s + (β / α) * s * deriv v s) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  let F : ℝ → ℝ := fun s ↦ hessianRadialConst n k * (s ^ (n - k) * (deriv v s) ^ k)
  let g : ℝ → ℝ := fun s ↦ -α * (s ^ (n - 1) * (v s + (β / α) * s * deriv v s))
  have hF_deriv : ∀ s ∈ Set.Icc ε r, HasDerivAt F (g s) s := by
    intro s hs
    have hs_pos : 0 < s := hε.trans_le hs.1
    have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hs_pos, hs.2.trans_lt hrR₀⟩
    have hvs_cd : ContDiffAt ℝ 2 v s := hv_cd.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)
    have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
      (hvs_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd_flux : HasDerivAt (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k)
        (deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s) s :=
      (((hasDerivAt_pow (n - k) s).mul ((hasDerivAt_pow k (deriv v s)).comp s
        (hdv_cd.differentiableAt one_ne_zero).hasDerivAt)).differentiableAt).hasDerivAt
    refine (hd_flux.const_mul (hessianRadialConst n k)).congr_deriv ?_
    have hode_s := hode s hs_mem
    have hpow_eq : s ^ (n - 1) * ((s ^ (n - 1))⁻¹ *
        deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s) =
        deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n - 1) hs_pos.ne'), one_mul]
    have h1 : hessianRadialConst n k * deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s =
        -(s ^ (n - 1) * (α * v s + β * s * deriv v s)) := by
      have h2 : s ^ (n - 1) * (hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
          deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s +
          α * v s + β * s * deriv v s) = 0 := by rw [hode_s, mul_zero]
      have h3 : s ^ (n - 1) * (hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
          deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s +
          α * v s + β * s * deriv v s) =
          hessianRadialConst n k * deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s +
            s ^ (n - 1) * (α * v s + β * s * deriv v s) := by
        calc s ^ (n - 1) * (hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
              deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s +
              α * v s + β * s * deriv v s)
            = hessianRadialConst n k * (s ^ (n - 1) * ((s ^ (n - 1))⁻¹ *
                deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s)) +
              s ^ (n - 1) * (α * v s + β * s * deriv v s) := by ring
          _ = hessianRadialConst n k * deriv (fun τ ↦ τ ^ (n - k) * (deriv v τ) ^ k) s +
                s ^ (n - 1) * (α * v s + β * s * deriv v s) := by rw [hpow_eq]
      linarith
    rw [h1]; dsimp only [g]; field_simp [hα]
  have hg_cont : ContinuousOn g (Set.Icc ε r) := by
    have hv_Icc : ContinuousOn v (Set.Icc ε r) :=
      hv_cd.continuousOn.mono fun s hs ↦ ⟨hε.trans_le hs.1, hs.2.trans_lt hrR₀⟩
    have hdv_Icc : ContinuousOn (deriv v) (Set.Icc ε r) := fun s hs ↦ by
      have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hε.trans_le hs.1, hs.2.trans_lt hrR₀⟩
      have hdv_cd : ContDiffAt ℝ 1 (deriv v) s :=
        ((hv_cd.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiffAt_const
      exact hdv_cd.continuousAt.continuousWithinAt
    exact continuousOn_const.mul ((continuous_pow (n - 1)).continuousOn.mul
      (hv_Icc.add ((continuousOn_const.mul continuous_id.continuousOn).mul hdv_Icc)))
  have hF_deriv' : ∀ s ∈ Set.uIcc ε r, HasDerivAt F (g s) s := by rwa [Set.uIcc_of_le hεr]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv'
      (hg_cont.intervalIntegrable_of_Icc hεr)]

/-- Limit of the radial flux $c_{n,k} \varepsilon^{n-k} (v'(\varepsilon))^k \to 0$ as
$\varepsilon \to 0^+$. -/
private lemma tendsto_radial_flux_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {L : ℝ}
    {v : ℝ → ℝ} (hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε ↦ hessianRadialConst n k * (ε ^ (n - k) * (deriv v ε) ^ k))
      (𝓝[>] 0) (𝓝 0) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have h1 : Tendsto (fun ε : ℝ ↦ hessianRadialConst n k * (ε ^ n * (deriv v ε / ε) ^ k))
      (𝓝[>] 0) (𝓝 (hessianRadialConst n k * (0 ^ n * L ^ k))) :=
    tendsto_const_nhds.mul
      (((tendsto_id.mono_left nhdsWithin_le_nhds).pow n).mul (hlim1.pow k))
  rw [zero_pow (by omega : n ≠ 0), zero_mul, mul_zero] at h1
  refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  change hessianRadialConst n k * (ε ^ n * (deriv v ε / ε) ^ k) =
    hessianRadialConst n k * (ε ^ (n - k) * (deriv v ε) ^ k)
  rw [div_pow]
  have hpow_eq : ε ^ n = ε ^ (n - k) * ε ^ k := by rw [← pow_add]; congr 1; omega
  rw [hpow_eq]; field_simp [pow_ne_zero k hε.ne']

/-- Positivity of the integral $\int_{r_0}^r s^{n-1} h(s)\,ds$ for continuous $h > 0$ on
$[r_0, r]$ with $0 < r_0 < r$. -/
private lemma integral_pow_mul_pos_of_pos {n : ℕ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc r₀ r))
    (hh_pos : ∀ s ∈ Set.Icc r₀ r, 0 < h s) :
    0 < ∫ s in r₀..r, s ^ (n - 1) * h s := by
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    (ConditionallyCompleteLinearOrder.isCompact_Icc r₀ r).exists_isMinOn
      (Set.nonempty_Icc.mpr hr.le) ((continuous_pow (n - 1)).continuousOn.mul hh_cont)
  set c_min : ℝ := s_min ^ (n - 1) * h s_min
  have hc_pos : 0 < c_min :=
    mul_pos (pow_pos (hr₀.trans_le hs_min_mem.1) _) (hh_pos s_min hs_min_mem)
  have hint := intervalIntegral.integral_mono_on hr.le
    (intervalIntegrable_const (μ := volume) (c := c_min))
    (((continuous_pow (n - 1)).continuousOn.mul hh_cont).intervalIntegrable_of_Icc hr.le)
    (fun s hs ↦ hs_min hs)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hr) hc_pos) hint

/-- Sign of $v'(r)$ on $(0, r_1]$ whenever $h(s) = v(s) + (\beta/\alpha) s v'(s) > 0$ on
$(0, r_1)$ ($0 < r_1 < R_0$). -/
private lemma deriv_sign_on_Ioc_of_starlike_pos {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ r₁ : ℝ} (ha : 0 < a) (hα : α ≠ 0) (hr₁_lt : r₁ < R₀)
    {v : ℝ → ℝ} (hv : IsRadialProfileODESolution n k α β a R₀ v)
    (hh_pos : ∀ s ∈ Set.Ioo 0 r₁, 0 < v s + (β / α) * s * deriv v s) :
    (0 < α → ∀ r ∈ Set.Ioc 0 r₁, deriv v r < 0) ∧
      (α < 0 → ∀ r ∈ Set.Ioc 0 r₁, 0 < deriv v r) := by
  have hk1 : 1 ≤ k := hk.pos
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  obtain ⟨_, hv_cont, hv_cd2, _, _, _, hv_ode⟩ :=
    (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
  obtain ⟨_, _, hlim1, _⟩ := hv.eq_volterraOp_and_origin_limits hk hkn ha.ne' hα
  have hflux_sign : ∀ r ∈ Set.Ioc 0 r₁,
      0 < (-α) * (hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k)) := by
    intro r hr
    set r₀ : ℝ := r / 4
    set rₘ : ℝ := r / 2
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [hr.1]
    have hr₀_lt : r₀ < rₘ := by dsimp only [r₀, rₘ]; linarith [hr.1]
    have hrₘ_lt : rₘ < r := half_lt_self hr.1
    have hr_lt_R₀ : r < R₀ := hr.2.trans_lt hr₁_lt
    have hh_cont_Icc : ContinuousOn (fun s ↦ v s + (β / α) * s * deriv v s) (Set.Icc r₀ rₘ) := by
      have hv_Icc : ContinuousOn v (Set.Icc r₀ rₘ) :=
        hv_cont.mono fun s hs ↦
          ⟨(hr₀_pos.trans_le hs.1).le, (hs.2.trans hrₘ_lt.le).trans_lt hr_lt_R₀⟩
      have hdv_Icc : ContinuousOn (deriv v) (Set.Icc r₀ rₘ) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Ioo 0 R₀ :=
          ⟨hr₀_pos.trans_le hs.1, (hs.2.trans hrₘ_lt.le).trans_lt hr_lt_R₀⟩
        exact (((hv_cd2.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
      exact hv_Icc.add ((continuousOn_const.mul continuous_id.continuousOn).mul hdv_Icc)
    set I₀ : ℝ := ∫ s in r₀..rₘ, s ^ (n - 1) * (v s + (β / α) * s * deriv v s)
    have hI₀_pos : 0 < I₀ := integral_pow_mul_pos_of_pos hr₀_pos hr₀_lt hh_cont_Icc
      fun s hs ↦ hh_pos s ⟨hr₀_pos.trans_le hs.1, (hs.2.trans_lt hrₘ_lt).trans_le hr.2⟩
    have hlim_rhs : Tendsto (fun ε ↦ (-α) *
        (hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) -
          hessianRadialConst n k * (ε ^ (n - k) * (deriv v ε) ^ k)))
        (𝓝[>] 0) (𝓝 ((-α) * (hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_radial_flux_zero hk1 hkn hlim1))
    rw [sub_zero] at hlim_rhs
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        α ^ 2 * I₀ ≤ (-α) *
          (hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) -
            hessianRadialConst n k * (ε ^ (n - k) * (deriv v ε) ^ k)) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀_pos)] with ε (hε_pos : 0 < ε) (hε_lt : ε < r₀)
      have hε_le_r : ε ≤ r := (hε_lt.trans (hr₀_lt.trans hrₘ_lt)).le
      rw [radial_flux_sub_eq_starlike_integral hk1 hkn hα hε_pos hε_le_r hr_lt_R₀ hv_cd2 hv_ode]
      have hint_full : IntervalIntegrable
          (fun s ↦ s ^ (n - 1) * (v s + (β / α) * s * deriv v s)) volume ε r := by
        have hv_Icc : ContinuousOn v (Set.Icc ε r) :=
          hv_cont.mono fun s hs ↦ ⟨(hε_pos.trans_le hs.1).le, hs.2.trans_lt hr_lt_R₀⟩
        have hdv_Icc : ContinuousOn (deriv v) (Set.Icc ε r) := fun s hs ↦ by
          have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hε_pos.trans_le hs.1, hs.2.trans_lt hr_lt_R₀⟩
          exact (((hv_cd2.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).fderiv_right (m := 1)
            (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
        exact ((continuous_pow (n - 1)).continuousOn.mul
          (hv_Icc.add ((continuousOn_const.mul continuous_id.continuousOn).mul
            hdv_Icc))).intervalIntegrable_of_Icc hε_le_r
      have hu_left : Set.uIcc ε rₘ ⊆ Set.uIcc ε r := by
        rw [Set.uIcc_of_le (hε_lt.trans hr₀_lt).le, Set.uIcc_of_le hε_le_r]
        exact Set.Icc_subset_Icc_right hrₘ_lt.le
      have hu_right : Set.uIcc rₘ r ⊆ Set.uIcc ε r := by
        rw [Set.uIcc_of_le hrₘ_lt.le, Set.uIcc_of_le hε_le_r]
        exact Set.Icc_subset_Icc_left (hε_lt.trans hr₀_lt).le
      have hu1 : Set.uIcc ε r₀ ⊆ Set.uIcc ε rₘ := by
        rw [Set.uIcc_of_le hε_lt.le, Set.uIcc_of_le (hε_lt.trans hr₀_lt).le]
        exact Set.Icc_subset_Icc_right hr₀_lt.le
      have hu2 : Set.uIcc r₀ rₘ ⊆ Set.uIcc ε rₘ := by
        rw [Set.uIcc_of_le hr₀_lt.le, Set.uIcc_of_le (hε_lt.trans hr₀_lt).le]
        exact Set.Icc_subset_Icc_left hε_lt.le
      have hsplit : ∫ s in ε..r, s ^ (n - 1) * (v s + (β / α) * s * deriv v s) =
          (∫ s in ε..r₀, s ^ (n - 1) * (v s + (β / α) * s * deriv v s)) + I₀ +
            ∫ s in rₘ..r, s ^ (n - 1) * (v s + (β / α) * s * deriv v s) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_full.mono_set hu_left) (hint_full.mono_set hu_right),
          ← intervalIntegral.integral_add_adjacent_intervals
            ((hint_full.mono_set hu_left).mono_set hu1) ((hint_full.mono_set hu_left).mono_set hu2)]
      have hleft_nn : 0 ≤ ∫ s in ε..r₀, s ^ (n - 1) * (v s + (β / α) * s * deriv v s) := by
        refine intervalIntegral.integral_nonneg hε_lt.le fun s hs ↦ ?_
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · exact mul_nonneg (pow_nonneg hε_pos.le _)
            (hh_pos ε ⟨hε_pos, (hε_lt.trans (hr₀_lt.trans hrₘ_lt)).trans_le hr.2⟩).le
        · exact mul_nonneg (pow_nonneg (hε_pos.trans hs_pos).le _)
            (hh_pos s ⟨hε_pos.trans hs_pos,
              (hs.2.trans_lt (hr₀_lt.trans hrₘ_lt)).trans_le hr.2⟩).le
      have hright_nn : 0 ≤ ∫ s in rₘ..r, s ^ (n - 1) * (v s + (β / α) * s * deriv v s) := by
        refine intervalIntegral.integral_nonneg hrₘ_lt.le fun s hs ↦ ?_
        have hs_pos' : 0 < s := (hr₀_pos.trans hr₀_lt).trans_le hs.1
        refine mul_nonneg (pow_nonneg hs_pos'.le _) ?_
        rcases hs.2.eq_or_lt with rfl | hs_lt
        · have hv_at : ContDiffAt ℝ 2 v s := hv_cd2.contDiffAt (Ioo_mem_nhds hs_pos' hr_lt_R₀)
          have hdv_at : ContDiffAt ℝ 1 (deriv v) s :=
            (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
          have hh_at : ContinuousAt (fun t ↦ v t + (β / α) * t * deriv v t) s :=
            hv_at.continuousAt.add
              ((continuousAt_const.mul continuousAt_id).mul hdv_at.continuousAt)
          refine ge_of_tendsto (hh_at.continuousWithinAt (s := Set.Iio s)) ?_
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrₘ_lt)] with t (ht1 : t < s) (ht2 : rₘ < t)
          exact (hh_pos t ⟨(hr₀_pos.trans hr₀_lt).trans ht2, lt_of_lt_of_le ht1 hr.2⟩).le
        · exact (hh_pos s ⟨hs_pos', lt_of_lt_of_le hs_lt hr.2⟩).le
      calc α ^ 2 * I₀ ≤ α ^ 2 *
            ((∫ s in ε..r₀, s ^ (n - 1) * (v s + (β / α) * s * deriv v s)) + I₀ +
              ∫ s in rₘ..r, s ^ (n - 1) * (v s + (β / α) * s * deriv v s)) := by
            nlinarith [sq_pos_of_ne_zero hα]
        _ = (-α) * (-α * ∫ s in ε..r, s ^ (n - 1) * (v s + (β / α) * s * deriv v s)) := by
            rw [hsplit]; ring
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hα) hI₀_pos) (ge_of_tendsto hlim_rhs hev)
  refine ⟨fun hα_pos r hr ↦ ?_, fun hα_neg r hr ↦ ?_⟩
  · have h1 := hflux_sign r hr
    have hpow_neg : (deriv v r) ^ k < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) :=
        mul_nonneg hc_pos.le (mul_nonneg (pow_nonneg hr.1.le _) hge)
      nlinarith
    by_contra hdv_ge; push Not at hdv_ge
    exact not_le.mpr hpow_neg (pow_nonneg hdv_ge k)
  · have h1 := hflux_sign r hr
    have hpow_pos : 0 < (deriv v r) ^ k := by
      by_contra hle; push Not at hle
      have : hessianRadialConst n k * (r ^ (n - k) * (deriv v r) ^ k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc_pos.le
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1.le _) hle)
      nlinarith
    by_contra hdv_le; push Not at hdv_le
    have hpow_neg : 0 ≤ (-deriv v r) ^ k := pow_nonneg (neg_nonneg.mpr hdv_le) k
    rw [hk.neg_pow] at hpow_neg
    linarith

/-! ### 3. Integrating-Factor Identity and Lemma 2.1 -/

/-- Integrating-factor differential identity:
for $h(r) = v(r) + \delta r v'(r)$ ($\delta = \beta / \alpha$) and
$\mu(r) = r^{\frac{n-2k}{k} - \frac{1}{\delta}} \exp\bigl(\frac{\beta}{k c_{n,k}}
\int_{r_*}^r \rho^k (v'(\rho))^{1-k}\,d\rho\bigr)$ on $[r_*, r_1] \subset (0, R_0)$ where
$v'(r) \ne 0$, $(\mu h)'(r) = \mu(r) \frac{\frac{n-2k}{k} - \frac{1}{\delta}}{r} v(r)$. -/
private lemma hasDerivAt_lyapunov_product {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β R₀ r_star r₁ r : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hr_star : 0 < r_star)
    (hr_gt : r_star < r) (hr_lt : r < r₁) (hr₁_lt : r₁ < R₀) {v : ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v (Set.Ioo 0 R₀))
    (hdv_ne : ∀ s ∈ Set.Icc r_star r₁, deriv v s ≠ 0)
    (hode : hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
        deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
      α * v r + β * r * deriv v r = 0) :
    let δ : ℝ := β / α
    let γ : ℝ := ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ) - 1 / δ
    let μ : ℝ → ℝ := fun s ↦ s ^ γ * Real.exp ((β / ((k : ℝ) * hessianRadialConst n k)) *
      ∫ ρ in r_star..s, ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹)
    let h : ℝ → ℝ := fun s ↦ v s + δ * s * deriv v s
    HasDerivAt (fun s ↦ μ s * h s) (μ r * (γ / r) * v r) r := by
  intro δ γ μ h
  have hk1 : 1 ≤ k := hk.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hr_pos : 0 < r := hr_star.trans hr_gt
  have hr_R₀ : r < R₀ := hr_lt.trans hr₁_lt
  have hδ_ne : δ ≠ 0 := div_ne_zero hβ hα
  have hdv_cont : ContinuousOn (deriv v) (Set.Icc r_star r₁) := fun s hs ↦ by
    have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hr_star.trans_le hs.1, hs.2.trans_lt hr₁_lt⟩
    exact (((hv_cd.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hint_cont : ContinuousOn (fun ρ ↦ ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹)
      (Set.Icc r_star r₁) :=
    (continuous_pow k).continuousOn.mul
      ((hdv_cont.pow (k - 1)).inv₀ fun s hs ↦ pow_ne_zero _ (hdv_ne s hs))
  have hd_int : HasDerivAt (fun s ↦ ∫ ρ in r_star..s, ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹)
      (r ^ k * ((deriv v r) ^ (k - 1))⁻¹) r :=
    hasDerivAt_integral_Icc hint_cont ⟨hr_gt, hr_lt⟩
  let c_exp : ℝ := β / ((k : ℝ) * hessianRadialConst n k)
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (c_exp *
      ∫ ρ in r_star..s, ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹))
      (Real.exp (c_exp * ∫ ρ in r_star..r, ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹) *
        (c_exp * (r ^ k * ((deriv v r) ^ (k - 1))⁻¹))) r :=
    (hd_int.const_mul c_exp).exp
  have hd_rpow : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * r ^ (γ - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
  have hd_μ : HasDerivAt μ (μ r * (γ / r + c_exp * (r ^ k * ((deriv v r) ^ (k - 1))⁻¹))) r := by
    refine (hd_rpow.mul hd_exp).congr_deriv ?_
    dsimp only [μ]
    rw [Real.rpow_sub_one hr_pos.ne']
    ring
  have hv_cd_at : ContDiffAt ℝ 2 v r := hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr_R₀)
  have hdv_cd_at : ContDiffAt ℝ 1 (deriv v) r :=
    (hv_cd_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd_v : HasDerivAt v (deriv v r) r := (hv_cd_at.differentiableAt (by norm_num)).hasDerivAt
  have hd_dv : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
    (hdv_cd_at.differentiableAt one_ne_zero).hasDerivAt
  have hd_h : HasDerivAt h (deriv v r + δ * deriv v r + δ * r * deriv (deriv v) r) r := by
    dsimp only [h]
    refine (hd_v.add ((hasDerivAt_id' r).const_mul δ |>.mul hd_dv)).congr_deriv ?_
    ring
  have hdv_ne_r : deriv v r ≠ 0 := hdv_ne r ⟨hr_gt.le, hr_lt.le⟩
  have hd2 := second_deriv_radialProfile_eq hk1 hkn hr_pos hv_cd_at hdv_ne_r hode
  have hh_deriv_id :
      deriv v r + δ * deriv v r + δ * r * deriv (deriv v) r +
        (γ / r + c_exp * (r ^ k * ((deriv v r) ^ (k - 1))⁻¹)) * h r =
      (γ / r) * v r := by
    rw [hd2]
    have hγ : γ = ((n - k : ℕ) : ℝ) / (k : ℝ) - 1 - 1 / δ := by
      dsimp only [γ]; rw [Nat.cast_sub hkn]; field_simp [hk_pos.ne']; ring
    have hpow_r : r * r ^ (k - 1) = r ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']; ring
    dsimp only [c_exp, h, δ]
    rw [hγ]
    dsimp only [δ]
    field_simp [hk_pos.ne', hc_pos.ne', hr_pos.ne', hdv_ne_r, hα, hβ]
    rw [hpow_r]
    ring
  refine (hd_μ.mul hd_h).congr_deriv ?_
  calc μ r * (γ / r + c_exp * (r ^ k * ((deriv v r) ^ (k - 1))⁻¹)) * h r +
        μ r * (deriv v r + δ * deriv v r + δ * r * deriv (deriv v) r)
      = μ r * (deriv v r + δ * deriv v r + δ * r * deriv (deriv v) r +
          (γ / r + c_exp * (r ^ k * ((deriv v r) ^ (k - 1))⁻¹)) * h r) := by ring
    _ = μ r * ((γ / r) * v r) := by rw [hh_deriv_id]
    _ = μ r * (γ / r) * v r := by ring

/-- **Lemma 2.1** ( in `arXiv:2305.19364`):
let $k$ be odd with $1 \le k \le n$, let $\alpha, \beta \ne 0$ satisfy
$\frac{k \alpha}{\beta} \le n - 2k$, and let $v$ solve the radial
$k$-Hessian profile ODE on $[0, R_0)$ with $v(0) = a > 0$ and $v'(0) = 0$. Then with
$\delta = \beta / \alpha$:
1. $v(r) + \delta r v'(r) > 0$ for all $r \in [0, R_0)$, and
2. $v'(r) < 0$ on $(0, R_0)$ if $\alpha > 0$, while $v'(r) > 0$ on $(0, R_0)$ if $\alpha < 0$. -/
theorem radialProfile_starlike_and_deriv_sign {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ : ℝ} (ha : 0 < a) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hcond : (k : ℝ) * α / β ≤ (n : ℝ) - 2 * (k : ℝ))
    {v : ℝ → ℝ} (hv : IsRadialProfileODESolution n k α β a R₀ v) :
    (∀ r ∈ Set.Ico 0 R₀, 0 < v r + (β / α) * r * deriv v r) ∧
      (0 < α → ∀ r ∈ Set.Ioo 0 R₀, deriv v r < 0) ∧
      (α < 0 → ∀ r ∈ Set.Ioo 0 R₀, 0 < deriv v r) := by
  have hk1 : 1 ≤ k := hk.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  obtain ⟨hR₀, hv_cont, hv_cd2, hv0, _, hv_pos, hv_ode⟩ :=
    (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
  obtain ⟨_, _, hlim1, _⟩ := hv.eq_volterraOp_and_origin_limits hk hkn ha.ne' hα
  set δ : ℝ := β / α
  have hδ_ne : δ ≠ 0 := div_ne_zero hβ hα
  set γ : ℝ := ((n : ℝ) - 2 * (k : ℝ)) / (k : ℝ) - 1 / δ
  have hγ_nonneg : 0 ≤ γ := by
    have hinv_δ : 1 / δ = α / β := by dsimp only [δ]; rw [one_div_div]
    dsimp only [γ]; rw [hinv_δ, sub_nonneg, le_div_iff₀ hk_pos, mul_comm, ← mul_div_assoc]
    exact hcond
  let h : ℝ → ℝ := fun r ↦ v r + δ * r * deriv v r
  have hh_lim0 : Tendsto h (𝓝[>] 0) (𝓝 a) := by
    have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 a) := by
      rw [← hv0]
      exact (hv_cont 0 ⟨le_rfl, hR₀⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with s hs1 hs2
        exact ⟨hs1.le, hs2⟩))
    have hrdv_lim : Tendsto (fun r ↦ δ * r * deriv v r) (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := δ)).mul
        ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).mul hlim1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul] at h1
      refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
      change δ * r ^ 2 * (deriv v r / r) = δ * r * deriv v r
      field_simp [hr.ne']
    simpa [h] using hv_lim.add hrdv_lim
  obtain ⟨r_star, hr_star_pos, hr_star_lt, hh_near⟩ :
      ∃ r_star : ℝ, 0 < r_star ∧ r_star < R₀ ∧ ∀ r ∈ Set.Ioo 0 r_star, 0 < h r := by
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < h r := hh_lim0.eventually (lt_mem_nhds ha)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    refine ⟨min (ε / 2) (R₀ / 2), lt_min (half_pos hε_pos) (half_pos hR₀),
      (min_le_right _ _).trans_lt (half_lt_self hR₀), fun r hr ↦ hε ⟨?_, hr.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans ((min_le_left _ _).trans_lt (half_lt_self hε_pos))
  have hh_cont_Ioo : ContinuousOn h (Set.Ioo 0 R₀) := fun r hr ↦ by
    have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)
    have hdv_at : ContDiffAt ℝ 1 (deriv v) r :=
      (hv_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact ((hv_at.continuousAt.add
      ((continuousAt_const.mul continuousAt_id).mul hdv_at.continuousAt))).continuousWithinAt
  have hh_pos_all : ∀ r ∈ Set.Ico 0 R₀, 0 < h r := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr_pos
    · simp [h, hv0, ha]
    · by_contra hle; push Not at hle
      let S : Set ℝ := {s | s ∈ Set.Icc (r_star / 2) r ∧ h s ≤ 0}
      have hr_ge_star : r_star ≤ r := by
        by_contra hlt; push Not at hlt
        linarith [hh_near r ⟨hr_pos, hlt⟩]
      have hr_mem_S : r ∈ S := ⟨⟨by linarith, le_rfl⟩, hle⟩
      have hS_bdd : BddBelow S := ⟨r_star / 2, fun _ hs ↦ hs.1.1⟩
      set r₁ : ℝ := sInf S
      have hr₁_mem_Icc : r₁ ∈ Set.Icc (r_star / 2) r :=
        ⟨le_csInf ⟨r, hr_mem_S⟩ fun _ hs ↦ hs.1.1, csInf_le hS_bdd hr_mem_S⟩
      have hr₁_pos : 0 < r₁ := (half_pos hr_star_pos).trans_le hr₁_mem_Icc.1
      have hr₁_lt : r₁ < R₀ := hr₁_mem_Icc.2.trans_lt hr.2
      have hh_closed : IsClosed S :=
        isClosed_Icc.isClosed_le (hh_cont_Ioo.mono fun (s : ℝ) (hs : s ∈ Set.Icc (r_star / 2) r) ↦
          ⟨(half_pos hr_star_pos).trans_le hs.1, hs.2.trans_lt hr.2⟩) continuousOn_const
      have hr₁_S : r₁ ∈ S := hh_closed.csInf_mem ⟨r, hr_mem_S⟩ hS_bdd
      have hh_before : ∀ s ∈ Set.Ioo 0 r₁, 0 < h s := by
        intro s hs
        by_cases hs_lt : s < r_star
        · exact hh_near s ⟨hs.1, hs_lt⟩
        · push Not at hs_lt
          by_contra hs_le; push Not at hs_le
          have hs_S : s ∈ S := ⟨⟨by linarith, hs.2.le.trans hr₁_mem_Icc.2⟩, hs_le⟩
          exact not_lt.mpr (csInf_le hS_bdd hs_S) hs.2
      have hsign := deriv_sign_on_Ioc_of_starlike_pos hk hkn ha hα hr₁_lt hv hh_before
      set r₂ : ℝ := r_star / 2
      have hr₂_pos : 0 < r₂ := half_pos hr_star_pos
      have hr₂_lt : r₂ < r₁ := (half_lt_self hr_star_pos).trans_le (by
        by_contra hlt; push Not at hlt
        have hh_r₁ := hh_near r₁ ⟨hr₁_pos, hlt⟩
        linarith [hr₁_S.2])
      have hdv_ne_Icc : ∀ s ∈ Set.Icc r₂ r₁, deriv v s ≠ 0 := by
        intro s hs
        have hs_mem : s ∈ Set.Ioc 0 r₁ := ⟨hr₂_pos.trans_le hs.1, hs.2⟩
        rcases lt_trichotomy 0 α with hαp | rfl | hαn
        · exact (hsign.1 hαp s hs_mem).ne
        · exact absurd rfl hα
        · exact (hsign.2 hαn s hs_mem).ne'
      let c_exp : ℝ := β / ((k : ℝ) * hessianRadialConst n k)
      let μ : ℝ → ℝ := fun s ↦ s ^ γ * Real.exp (c_exp *
        ∫ ρ in r₂..s, ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹)
      have hμ_pos : ∀ s ∈ Set.Icc r₂ r₁, 0 < μ s := fun s hs ↦
        mul_pos (Real.rpow_pos_of_pos (hr₂_pos.trans_le hs.1) γ) (Real.exp_pos _)
      have hμh_cont : ContinuousOn (fun s ↦ μ s * h s) (Set.Icc r₂ r₁) := by
        have hdv_Icc : ContinuousOn (deriv v) (Set.Icc r₂ r₁) := fun s hs ↦ by
          have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hr₂_pos.trans_le hs.1, hs.2.trans_lt hr₁_lt⟩
          exact (((hv_cd2.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).fderiv_right (m := 1)
            (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
        have hint_cont : ContinuousOn (fun ρ ↦ ρ ^ k * ((deriv v ρ) ^ (k - 1))⁻¹)
            (Set.Icc r₂ r₁) :=
          (continuous_pow k).continuousOn.mul
            ((hdv_Icc.pow (k - 1)).inv₀ fun s hs ↦ pow_ne_zero _ (hdv_ne_Icc s hs))
        have hμ_cont : ContinuousOn μ (Set.Icc r₂ r₁) :=
          ((continuousOn_id.rpow_const fun s (hs : s ∈ Set.Icc r₂ r₁) ↦
              Or.inl (hr₂_pos.trans_le hs.1).ne').mul
            (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (continuousOn_integral_Icc_from hint_cont))))
        have hsub : Set.Icc r₂ r₁ ⊆ Set.Ioo 0 R₀ :=
          fun _ hs ↦ ⟨hr₂_pos.trans_le hs.1, lt_of_le_of_lt hs.2 hr₁_lt⟩
        have hh_Icc : ContinuousOn h (Set.Icc r₂ r₁) := hh_cont_Ioo.mono hsub
        exact hμ_cont.mul hh_Icc
      have hμh_mono : MonotoneOn (fun s ↦ μ s * h s) (Set.Icc r₂ r₁) := by
        refine monotoneOn_of_hasDerivAt_nonneg_Icc hμh_cont ?_ ?_
        · intro s hs
          have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hr₂_pos.trans hs.1, lt_trans hs.2 hr₁_lt⟩
          have hd_s := hasDerivAt_lyapunov_product hk hkn hα hβ hr₂_pos hs.1 hs.2 hr₁_lt
            hv_cd2 hdv_ne_Icc (hv_ode s hs_mem)
          dsimp only at hd_s
          rw [hd_s.deriv]
          exact hd_s
        · intro s hs
          have hs_mem : s ∈ Set.Ioo 0 R₀ := ⟨hr₂_pos.trans hs.1, lt_trans hs.2 hr₁_lt⟩
          have hd_s := hasDerivAt_lyapunov_product hk hkn hα hβ hr₂_pos hs.1 hs.2 hr₁_lt
            hv_cd2 hdv_ne_Icc (hv_ode s hs_mem)
          dsimp only at hd_s
          rw [hd_s.deriv]
          have hμ_s : 0 < μ s := hμ_pos s ⟨hs.1.le, hs.2.le⟩
          have hv_s : 0 < v s := hv_pos s ⟨hs_mem.1.le, hs_mem.2⟩
          have hγ_div : 0 ≤ γ / s := div_nonneg hγ_nonneg hs_mem.1.le
          exact mul_nonneg (mul_nonneg hμ_s.le hγ_div) hv_s.le
      have hle_prod := hμh_mono ⟨le_rfl, hr₂_lt.le⟩ ⟨hr₂_lt.le, le_rfl⟩ hr₂_lt.le
      have hpos_left : 0 < μ r₂ * h r₂ :=
        mul_pos (hμ_pos r₂ ⟨le_rfl, hr₂_lt.le⟩) (hh_near r₂ ⟨hr₂_pos, half_lt_self hr_star_pos⟩)
      have hnonpos_right : μ r₁ * h r₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hμ_pos r₁ ⟨hr₂_lt.le, le_rfl⟩).le hr₁_S.2
      linarith
  refine ⟨hh_pos_all, fun hα_pos r hr ↦ ?_, fun hα_neg r hr ↦ ?_⟩
  · obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_between hr.2
    exact (deriv_sign_on_Ioc_of_starlike_pos hk hkn ha hα hr₁_lt hv
      fun s hs ↦ hh_pos_all s ⟨hs.1.le, hs.2.trans hr₁_lt⟩).1 hα_pos r ⟨hr.1, hr₁_gt.le⟩
  · obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_between hr.2
    exact (deriv_sign_on_Ioc_of_starlike_pos hk hkn ha hα hr₁_lt hv
      fun s hs ↦ hh_pos_all s ⟨hs.1.le, hs.2.trans hr₁_lt⟩).2 hα_neg r ⟨hr.1, hr₁_gt.le⟩

/-- Energy derivative identity and strict positivity:
for $E(r) = r^2 v(r)^{2\delta}$ ($\delta = \beta / \alpha$),
$E'(r) = 2 r v(r)^{2\delta - 1} (v(r) + \delta r v'(r)) > 0$ for all $r \in (0, R_0)$. -/
theorem energy_function_deriv_pos {n k : ℕ} (hk : Odd k) (hkn : k ≤ n)
    {α β a R₀ : ℝ} (ha : 0 < a) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hcond : (k : ℝ) * α / β ≤ (n : ℝ) - 2 * (k : ℝ))
    {v : ℝ → ℝ} (hv : IsRadialProfileODESolution n k α β a R₀ v)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    let δ : ℝ := β / α
    HasDerivAt (fun s ↦ s ^ 2 * v s ^ (2 * δ))
        (2 * r * v r ^ (2 * δ - 1) * (v r + δ * r * deriv v r)) r ∧
      0 < deriv (fun s ↦ s ^ 2 * v s ^ (2 * δ)) r := by
  intro δ
  have hh_pos := (radialProfile_starlike_and_deriv_sign hk hkn ha hα hβ hcond hv).1 r
    ⟨hr.1.le, hr.2⟩
  obtain ⟨_, _, hv_cd2, _, _, hv_pos, _⟩ :=
    (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
  have hv_r_pos : 0 < v r := hv_pos r ⟨hr.1.le, hr.2⟩
  have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)
  have hd_v : HasDerivAt v (deriv v r) r := (hv_at.differentiableAt (by norm_num)).hasDerivAt
  have hd_vpow : HasDerivAt (fun s ↦ v s ^ (2 * δ))
      ((2 * δ) * v r ^ (2 * δ - 1) * deriv v r) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hv_r_pos.ne')).comp r hd_v
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hd_E : HasDerivAt (fun s ↦ s ^ 2 * v s ^ (2 * δ))
      (2 * r * v r ^ (2 * δ - 1) * (v r + δ * r * deriv v r)) r := by
    refine (hd_sq.mul hd_vpow).congr_deriv ?_
    have hv_split : v r ^ (2 * δ) = v r ^ (2 * δ - 1) * v r := by
      conv_lhs => rw [show 2 * δ = (2 * δ - 1) + 1 by ring, Real.rpow_add hv_r_pos, Real.rpow_one]
    rw [hv_split]; ring
  refine ⟨hd_E, ?_⟩
  rw [hd_E.deriv]
  have hrpow_pos : 0 < v r ^ (2 * δ - 1) := Real.rpow_pos_of_pos hv_r_pos _
  exact mul_pos (mul_pos (mul_pos two_pos hr.1) hrpow_pos) hh_pos

end Papers.arxiv_2305_19364
end
