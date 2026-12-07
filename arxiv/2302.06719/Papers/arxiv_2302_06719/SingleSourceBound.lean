module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Yu Sang, Bin Li, Bo Ji, "A
   Worst-Case Approximate Analysis of Peak Age-of-Information Via Robust Queueing Approach",
   arXiv:2302.06719 (v2), https://arxiv.org/abs/2302.06719. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06719.SystemModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Single-Source Worst-Case System Time and PAoI Upper Bounds

Formalizes the single-source performance analysis from Liu, Sang,
Li, and Ji, including the Bandi–Bertsimas relaxation upper bound,
strict concavity and derivative-sign analysis of the continuous worst-case objective $f(m)$, and
the two-branch tight worst-case system time upper bound valid across both light and heavy
traffic loads.

## Main declarations

- `Papers.arxiv_2302_06719.bandiBertsimasUpperBound`,
  `Papers.arxiv_2302_06719.bandiBertsimas_worstCaseSystemTime_le`: Bandi–Bertsimas upper bound
  on $\hat{S}_n$ via weighted AM–GM.
- `Papers.arxiv_2302_06719.singleSourceObjective`,
  `Papers.arxiv_2302_06719.strictConcaveOn_singleSourceObjective`: continuous extension
  $f(m) = (m + 1)/\mu - m/\lambda + \Gamma_s (m + 1)^{1/\alpha} + \Gamma_a m^{1/\alpha}$ and its
  strict concavity on $[0, \infty)$.
- `Papers.arxiv_2302_06719.singleSourceThreshold`,
  `Papers.arxiv_2302_06719.antitoneOn_singleSourceObjective_Ici`,
  `Papers.arxiv_2302_06719.monotoneOn_singleSourceObjective_Icc`: surrogate critical point
  $l = (\alpha(1/\lambda - 1/\mu)/(\Gamma_a + \Gamma_s))^{\alpha/(1 - \alpha)}$ and piecewise
  monotonicity of $f$ on $[0, l - 1]$ and $[l, \infty)$.
- `Papers.arxiv_2302_06719.singleSourceBound`,
  `Papers.arxiv_2302_06719.singleSource_worstCase_le_of_isMaxOn`,
  `Papers.arxiv_2302_06719.singleSource_worstCase_le_bound`: main single-source worst-case
  system time upper bound.

## Source correspondence

All references below are to `main.tex` (`arXiv:2302.06719v2`):
- `\label{eq:singlebound}` (`main.tex:473-478`): `bandiBertsimasUpperBound`,
  `bandiBertsimas_worstCaseSystemTime_le`, `bandiBertsimas_systemTime_le`.
- `\label{theo:singlebound}`, `\label{eq:singlebound2}` (`main.tex:497-581`):
  `singleSourceObjective`, `singleSourceDeriv`, `strictConcaveOn_singleSourceObjective`,
  `singleSourceThreshold`, `singleSourceCandidateSet`, `singleSourceBound`,
  `singleSource_worstCase_le_of_isMaxOn`, `singleSource_worstCase_le_bound`,
  `singleSource_systemTime_le_bound`.
-/

public section

open Finset Set

namespace Papers.arxiv_2302_06719

/-! ### Bandi–Bertsimas Relaxation Upper Bound -/

section BandiBertsimasBound

/-- Bandi–Bertsimas closed-form relaxation upper bound on the single-source worst-case system
time:
$$\frac{\alpha - 1}{\alpha^{\alpha/(\alpha - 1)}} \cdot
\frac{(\Gamma_s + \Gamma_a)^{\alpha/(\alpha - 1)}}{(1/\lambda - 1/\mu)^{1/(\alpha - 1)}} +
\frac{1}{\lambda}.$$ -/
noncomputable def bandiBertsimasUpperBound (μ lam α Γs Γa : ℝ) : ℝ :=
  (α - 1) / (α ^ (α / (α - 1))) *
    (((Γs + Γa) ^ (α / (α - 1))) / ((1 / lam - 1 / μ) ^ (1 / (α - 1)))) + 1 / lam

lemma bandiBertsimasUpperBound_apply (μ lam α Γs Γa : ℝ) :
    bandiBertsimasUpperBound μ lam α Γs Γa =
      (α - 1) / (α ^ (α / (α - 1))) *
        (((Γs + Γa) ^ (α / (α - 1))) / ((1 / lam - 1 / μ) ^ (1 / (α - 1)))) + 1 / lam := by
  simp [bandiBertsimasUpperBound]

private lemma young_rpow_sub_le {α c Γ y : ℝ} (hα : 1 < α) (hc : 0 < c) (hΓ : 0 < Γ)
    (hy : 0 < y) :
    Γ * y - c * (y ^ α) ≤
      (α - 1) / (α ^ (α / (α - 1))) * ((Γ ^ (α / (α - 1))) / (c ^ (1 / (α - 1)))) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hw₁ : 0 ≤ 1 / α := by positivity
  have hw₂ : 0 ≤ (α - 1) / α := by positivity
  have hw : 1 / α + (α - 1) / α = 1 := by
    field_simp
    ring
  set p₁ : ℝ := α * c * (y ^ α)
  set p₂ : ℝ := (Γ / ((α * c) ^ (1 / α))) ^ (α / (α - 1))
  have hp₁ : 0 ≤ p₁ := by positivity
  have hp₂ : 0 ≤ p₂ := by positivity
  have hgeom := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw
  have hpow₁ : p₁ ^ (1 / α) = (α * c) ^ (1 / α) * y := by
    dsimp only [p₁]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le,
      mul_one_div_cancel hα0.ne', Real.rpow_one]
  have hpow₂ : p₂ ^ ((α - 1) / α) = Γ / ((α * c) ^ (1 / α)) := by
    dsimp only [p₂]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : α / (α - 1) * ((α - 1) / α) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  have hprod : p₁ ^ (1 / α) * p₂ ^ ((α - 1) / α) = Γ * y := by
    rw [hpow₁, hpow₂]
    have hne : (α * c) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp
  have harith₁ : 1 / α * p₁ = c * (y ^ α) := by
    dsimp only [p₁]
    field_simp
  have harith₂ : (α - 1) / α * p₂ =
      (α - 1) / (α ^ (α / (α - 1))) * ((Γ ^ (α / (α - 1))) / (c ^ (1 / (α - 1)))) := by
    dsimp only [p₂]
    rw [Real.div_rpow hΓ.le (by positivity), ← Real.rpow_mul (by positivity)]
    have hexp₁ : 1 / α * (α / (α - 1)) = 1 / (α - 1) := by
      field_simp
    rw [hexp₁, Real.mul_rpow hα0.le hc.le]
    have hα_split : α ^ (α / (α - 1)) = α * (α ^ (1 / (α - 1))) := by
      have hexp₂ : α / (α - 1) = 1 + 1 / (α - 1) := by
        field_simp
        ring
      rw [hexp₂, Real.rpow_add hα0, Real.rpow_one]
    rw [hα_split]
    field_simp
  rw [hprod, harith₁, harith₂] at hgeom
  linarith

private lemma worstCaseSummand_le_bandiBertsimas {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) (m : ℕ) :
    worstCaseSummand μ lam α Γs Γa m ≤ bandiBertsimasUpperBound μ lam α Γs Γa := by
  have hα0 : 0 < α := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrpow_le : (m : ℝ) ^ (1 / α) ≤ ((m : ℝ) + 1) ^ (1 / α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by linarith) (by positivity)
  set y : ℝ := ((m : ℝ) + 1) ^ (1 / α)
  have hy : 0 < y := Real.rpow_pos_of_pos hm1_pos _
  have hy_pow : y ^ α = (m : ℝ) + 1 := by
    dsimp only [y]
    rw [← Real.rpow_mul hm1_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hlin : ((m + 1 : ℕ) : ℝ) / μ - (m : ℝ) / lam =
      1 / lam - (1 / lam - 1 / μ) * ((m : ℝ) + 1) := by
    push_cast
    ring
  have hstep1 : worstCaseSummand μ lam α Γs Γa m ≤
      1 / lam + (Γs + Γa) * y - (1 / lam - 1 / μ) * (y ^ α) := by
    rw [worstCaseSummand_apply, hlin, hy_pow]
    have hΓa_le : Γa * ((m : ℝ) ^ (1 / α)) ≤ Γa * y :=
      mul_le_mul_of_nonneg_left hrpow_le hΓa.le
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    dsimp only [y] at hΓa_le ⊢
    linarith
  have hyoung := young_rpow_sub_le hα (sub_pos.mpr hload) (add_pos hΓs hΓa) hy
  rw [bandiBertsimasUpperBound_apply]
  linarith

/-- **Bandi–Bertsimas worst-case system time upper bound**:
for $n \ge 1$, $1/\mu < 1/\lambda$, $\alpha > 1$, and $\Gamma_s, \Gamma_a > 0$,
$$\hat{S}_n \le \frac{\alpha - 1}{\alpha^{\alpha/(\alpha - 1)}} \cdot
\frac{(\Gamma_s + \Gamma_a)^{\alpha/(\alpha - 1)}}{(1/\lambda - 1/\mu)^{1/(\alpha - 1)}} +
\frac{1}{\lambda}.$$ -/
theorem bandiBertsimas_worstCaseSystemTime_le {n : ℕ} (hn : 1 ≤ n)
    {μ lam α Γs Γa : ℝ} (hload : 1 / μ < 1 / lam)
    (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    worstCaseSystemTime n μ lam α Γs Γa ≤ bandiBertsimasUpperBound μ lam α Γs Γa := by
  rw [worstCaseSystemTime_of_pos hn]
  refine sup'_le _ _ fun k _ ↦ ?_
  exact worstCaseSummand_le_bandiBertsimas hload hα hΓs hΓa (n - k)

/-- **Bandi–Bertsimas sample-path system time upper bound**:
for every $(\mathbf{X}_n, \mathbf{T}_n) \in \mathcal{U}_s \times \mathcal{U}_a$, $S_n$ satisfies
the closed-form Bandi–Bertsimas upper bound. -/
theorem bandiBertsimas_systemTime_le {n : ℕ} (hn : 1 ≤ n)
    {μ lam α Γs Γa : ℝ} (hload : 1 / μ < 1 / lam)
    (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    {X T : ℕ → ℝ} (hX : X ∈ serviceUncertaintySet n μ α Γs)
    (hT : T ∈ interarrivalUncertaintySet n lam α Γa) :
    systemTime X T n ≤ bandiBertsimasUpperBound μ lam α Γs Γa :=
  (systemTime_le_worstCaseSystemTime hn (by linarith : 0 < α) hX hT).trans
    (bandiBertsimas_worstCaseSystemTime_le hn hload hα hΓs hΓa)

end BandiBertsimasBound

/-! ### Continuous Objective, Derivative, and Strict Concavity -/

section ObjectiveAnalysis

/-- Continuous extension $f(m)$ of the worst-case summand on $m \in [0, \infty)$:
$$f(m) \triangleq \frac{m + 1}{\mu} - \frac{m}{\lambda} + \Gamma_s (m + 1)^{1/\alpha} +
\Gamma_a m^{1/\alpha}.$$ -/
noncomputable def singleSourceObjective (μ lam α Γs Γa m : ℝ) : ℝ :=
  (m + 1) / μ - m / lam + Γs * ((m + 1) ^ (1 / α)) + Γa * (m ^ (1 / α))

lemma singleSourceObjective_apply (μ lam α Γs Γa m : ℝ) :
    singleSourceObjective μ lam α Γs Γa m =
      (m + 1) / μ - m / lam + Γs * ((m + 1) ^ (1 / α)) + Γa * (m ^ (1 / α)) := by
  simp [singleSourceObjective]

/-- On natural numbers $d \in \mathbb{N}$, `singleSourceObjective` agrees with
`worstCaseSummand`. -/
lemma singleSourceObjective_natCast_eq_worstCaseSummand (μ lam α Γs Γa : ℝ) (d : ℕ) :
    singleSourceObjective μ lam α Γs Γa (d : ℝ) = worstCaseSummand μ lam α Γs Γa d := by
  rw [singleSourceObjective_apply, worstCaseSummand_apply]
  push_cast
  ring

/-- On nonnegative integers $m \in \mathbb{Z}$, `singleSourceObjective` agrees with
`worstCaseSummand` at `m.toNat`. -/
lemma singleSourceObjective_intCast_eq_worstCaseSummand (μ lam α Γs Γa : ℝ) {m : ℤ} (hm : 0 ≤ m) :
    singleSourceObjective μ lam α Γs Γa (m : ℝ) = worstCaseSummand μ lam α Γs Γa m.toNat := by
  have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm
  rw [← hm_cast, singleSourceObjective_natCast_eq_worstCaseSummand]

/-- First derivative $f'(m)$ of `singleSourceObjective` on $m > 0$:
$$f'(m) = \frac{1}{\alpha}\left(\Gamma_s (m + 1)^{(1 - \alpha)/\alpha} +
\Gamma_a m^{(1 - \alpha)/\alpha}\right) - \frac{1}{\lambda} + \frac{1}{\mu}.$$ -/
noncomputable def singleSourceDeriv (μ lam α Γs Γa m : ℝ) : ℝ :=
  (1 / α) * (Γs * ((m + 1) ^ ((1 - α) / α)) + Γa * (m ^ ((1 - α) / α))) - 1 / lam + 1 / μ

lemma singleSourceDeriv_apply (μ lam α Γs Γa m : ℝ) :
    singleSourceDeriv μ lam α Γs Γa m =
      (1 / α) * (Γs * ((m + 1) ^ ((1 - α) / α)) + Γa * (m ^ ((1 - α) / α))) -
        1 / lam + 1 / μ := by
  simp [singleSourceDeriv]

/-- Derivative of `singleSourceObjective` at every $m > 0$ for $\alpha \ne 0$. -/
theorem hasDerivAt_singleSourceObjective {μ lam α Γs Γa m : ℝ} (hα : α ≠ 0) (hm : 0 < m) :
    HasDerivAt (singleSourceObjective μ lam α Γs Γa) (singleSourceDeriv μ lam α Γs Γa m) m := by
  have hm1 : m + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ (x + 1) / μ - x / lam) (1 / μ - 1 / lam) m := by
    have ha : HasDerivAt (fun x : ℝ ↦ (x + 1) / μ) (1 / μ) m := by
      simpa using ((hasDerivAt_id m).add_const (1 : ℝ)).div_const μ
    have hb : HasDerivAt (fun x : ℝ ↦ x / lam) (1 / lam) m := by
      simpa using (hasDerivAt_id m).div_const lam
    exact ha.sub hb
  have hd2 : HasDerivAt (fun x : ℝ ↦ Γs * ((x + 1) ^ (1 / α)))
      (Γs * ((1 / α) * ((m + 1) ^ (1 / α - 1)))) m := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ (1 / α))
        ((1 / α) * ((m + 1) ^ (1 / α - 1))) m := by
      have h1 := (Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hm1)).comp m
        ((hasDerivAt_id m).add_const (1 : ℝ))
      simpa [Function.comp_def] using h1
    exact hcomp.const_mul Γs
  have hd3 : HasDerivAt (fun x : ℝ ↦ Γa * (x ^ (1 / α)))
      (Γa * ((1 / α) * (m ^ (1 / α - 1)))) m :=
    (Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hm.ne')).const_mul Γa
  have hsum := (hd1.add hd2).add hd3
  have hfun : (((fun x : ℝ ↦ (x + 1) / μ - x / lam) +
      fun x : ℝ ↦ Γs * ((x + 1) ^ (1 / α))) +
      fun x : ℝ ↦ Γa * (x ^ (1 / α))) = singleSourceObjective μ lam α Γs Γa := by
    ext x
    simp only [Pi.add_apply, singleSourceObjective_apply]
  rw [hfun] at hsum
  have hexp : 1 / α - 1 = (1 - α) / α := by
    field_simp
  have hval : (1 / μ - 1 / lam + Γs * ((1 / α) * ((m + 1) ^ (1 / α - 1)))) +
      Γa * ((1 / α) * (m ^ (1 / α - 1))) = singleSourceDeriv μ lam α Γs Γa m := by
    rw [singleSourceDeriv_apply, hexp]
    ring
  rwa [hval] at hsum

private lemma concaveOn_linear_part (μ lam : ℝ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (x + 1) / μ - x / lam) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have heq : ((a * x + b * y + 1) / μ - (a * x + b * y) / lam) =
      a * ((x + 1) / μ - x / lam) + b * ((y + 1) / μ - y / lam) := by
    calc
      (a * x + b * y + 1) / μ - (a * x + b * y) / lam
          = (a * x + b * y + (a + b)) / μ - (a * x + b * y) / lam := by rw [hab]
      _ = a * ((x + 1) / μ - x / lam) + b * ((y + 1) / μ - y / lam) := by ring
  simp only [smul_eq_mul, heq, le_refl]

private lemma strictConcaveOn_rpow_add_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (x + 1) ^ p) := by
  have hbase := Real.strictConcaveOn_rpow hp₀ hp₁
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx1 : (x + 1) ∈ Ici (0 : ℝ) := by
    simp only [Set.mem_Ici] at hx ⊢
    linarith
  have hy1 : (y + 1) ∈ Ici (0 : ℝ) := by
    simp only [Set.mem_Ici] at hy ⊢
    linarith
  have hne : x + 1 ≠ y + 1 := fun h ↦ hxy (add_right_cancel h)
  have hstep := hbase.2 hx1 hy1 hne ha hb hab
  have hcomb : a • (x + 1) + b • (y + 1) = (a • x + b • y) + 1 := by
    simp only [smul_eq_mul]
    calc
      a * (x + 1) + b * (y + 1) = a * x + b * y + (a + b) := by ring
      _ = a * x + b * y + 1 := by rw [hab]
  simpa only [hcomb] using hstep

/-- **Strict concavity of `singleSourceObjective` on $[0, \infty)$**: for $\alpha > 1$ and
$\Gamma_s, \Gamma_a > 0$, $f(m)$ is strictly
concave on $[0, \infty)$. -/
theorem strictConcaveOn_singleSourceObjective {μ lam α Γs Γa : ℝ}
    (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (singleSourceObjective μ lam α Γs Γa) := by
  have hp₀ : 0 < 1 / α := by positivity
  have hp₁ : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hlin := concaveOn_linear_part μ lam
  have hs := strictConcaveOn_rpow_add_one hp₀ hp₁
  have ha := Real.strictConcaveOn_rpow hp₀ hp₁
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha_pos hb_pos hab ↦ ?_⟩
  have h1 := hlin.2 hx hy ha_pos.le hb_pos.le hab
  have h2 := mul_lt_mul_of_pos_left (hs.2 hx hy hxy ha_pos hb_pos hab) hΓs
  have h3 := mul_lt_mul_of_pos_left (ha.2 hx hy hxy ha_pos hb_pos hab) hΓa
  simp only [singleSourceObjective_apply, smul_eq_mul] at h1 h2 h3 ⊢
  linarith

end ObjectiveAnalysis

/-! ### Critical Threshold $l$ and Piecewise Monotonicity -/

section ThresholdMonotonicity

/-- Surrogate critical point $l$ obtained by replacing $(m + 1)^{(1 - \alpha)/\alpha}$ with
$m^{(1 - \alpha)/\alpha}$ in $f'(m) = 0$:
$$l = \left(\frac{\alpha (1/\lambda - 1/\mu)}{\Gamma_a + \Gamma_s}\right)^{\alpha / (1 - \alpha)}.$$
-/
noncomputable def singleSourceThreshold (μ lam α Γs Γa : ℝ) : ℝ :=
  (α * (1 / lam - 1 / μ) / (Γa + Γs)) ^ (α / (1 - α))

lemma singleSourceThreshold_apply (μ lam α Γs Γa : ℝ) :
    singleSourceThreshold μ lam α Γs Γa =
      (α * (1 / lam - 1 / μ) / (Γa + Γs)) ^ (α / (1 - α)) := by
  simp [singleSourceThreshold]

/-- Positivity of `singleSourceThreshold` under $1/\mu < 1/\lambda$, $\alpha > 1$, and
$\Gamma_s, \Gamma_a > 0$. -/
theorem singleSourceThreshold_pos {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    0 < singleSourceThreshold μ lam α Γs Γa := by
  rw [singleSourceThreshold_apply]
  have hα0 : 0 < α := by linarith
  have hnum : 0 < α * (1 / lam - 1 / μ) := mul_pos hα0 (sub_pos.mpr hload)
  have hden : 0 < Γa + Γs := add_pos hΓa hΓs
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

private lemma singleSourceThreshold_rpow_eq {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    (singleSourceThreshold μ lam α Γs Γa) ^ ((1 - α) / α) =
      α * (1 / lam - 1 / μ) / (Γa + Γs) := by
  have hα0 : 0 < α := by linarith
  have h1α : 1 - α ≠ 0 := by linarith
  have hbase : 0 < α * (1 / lam - 1 / μ) / (Γa + Γs) :=
    div_pos (mul_pos hα0 (sub_pos.mpr hload)) (add_pos hΓa hΓs)
  rw [singleSourceThreshold_apply, ← Real.rpow_mul hbase.le]
  have hexp : α / (1 - α) * ((1 - α) / α) = 1 := by
    field_simp
  rw [hexp, Real.rpow_one]

/-- Strictly negative derivative $f'(l) < 0$ at the surrogate threshold $l$
(`\label{eq:single-first-deri}`–`\label{eq:l}`). -/
theorem singleSourceDeriv_threshold_neg {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    singleSourceDeriv μ lam α Γs Γa (singleSourceThreshold μ lam α Γs Γa) < 0 := by
  set l := singleSourceThreshold μ lam α Γs Γa
  have hl_pos : 0 < l := singleSourceThreshold_pos hload hα hΓs hΓa
  have hα0 : 0 < α := by linarith
  have hexp_neg : (1 - α) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα0
  have hl_pow : l ^ ((1 - α) / α) = α * (1 / lam - 1 / μ) / (Γa + Γs) :=
    singleSourceThreshold_rpow_eq hload hα hΓs hΓa
  have hcancel : (1 / α) * ((Γs + Γa) * (l ^ ((1 - α) / α))) - 1 / lam + 1 / μ = 0 := by
    rw [hl_pow]
    have hΓne : Γa + Γs ≠ 0 := (add_pos hΓa hΓs).ne'
    have hαne : α ≠ 0 := hα0.ne'
    have hcomm : Γs + Γa = Γa + Γs := add_comm Γs Γa
    rw [hcomm]
    field_simp
    ring
  have hdiff : singleSourceDeriv μ lam α Γs Γa l =
      (Γs / α) * ((l + 1) ^ ((1 - α) / α) - l ^ ((1 - α) / α)) := by
    rw [singleSourceDeriv_apply]
    calc
      1 / α * (Γs * (l + 1) ^ ((1 - α) / α) + Γa * l ^ ((1 - α) / α)) - 1 / lam + 1 / μ
          = (1 / α * ((Γs + Γa) * l ^ ((1 - α) / α)) - 1 / lam + 1 / μ) +
              (Γs / α) * ((l + 1) ^ ((1 - α) / α) - l ^ ((1 - α) / α)) := by ring
      _ = (Γs / α) * ((l + 1) ^ ((1 - α) / α) - l ^ ((1 - α) / α)) := by rw [hcancel, zero_add]
  rw [hdiff]
  have hrpow_lt : (l + 1) ^ ((1 - α) / α) < l ^ ((1 - α) / α) :=
    Real.rpow_lt_rpow_of_neg hl_pos (by linarith) hexp_neg
  exact mul_neg_of_pos_of_neg (div_pos hΓs hα0) (sub_neg.mpr hrpow_lt)

/-- Strictly positive derivative $f'(l - 1) > 0$ when $l > 1$. -/
theorem singleSourceDeriv_threshold_sub_one_pos {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    (hl : 1 < singleSourceThreshold μ lam α Γs Γa) :
    0 < singleSourceDeriv μ lam α Γs Γa (singleSourceThreshold μ lam α Γs Γa - 1) := by
  set l := singleSourceThreshold μ lam α Γs Γa
  have hl1_pos : 0 < l - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hexp_neg : (1 - α) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα0
  have hl_pow : l ^ ((1 - α) / α) = α * (1 / lam - 1 / μ) / (Γa + Γs) :=
    singleSourceThreshold_rpow_eq hload hα hΓs hΓa
  have hcancel : (1 / α) * ((Γs + Γa) * (l ^ ((1 - α) / α))) - 1 / lam + 1 / μ = 0 := by
    rw [hl_pow]
    have hΓne : Γa + Γs ≠ 0 := (add_pos hΓa hΓs).ne'
    have hαne : α ≠ 0 := hα0.ne'
    have hcomm : Γs + Γa = Γa + Γs := add_comm Γs Γa
    rw [hcomm]
    field_simp
    ring
  have hdiff : singleSourceDeriv μ lam α Γs Γa (l - 1) =
      (Γa / α) * ((l - 1) ^ ((1 - α) / α) - l ^ ((1 - α) / α)) := by
    rw [singleSourceDeriv_apply]
    have hsub1 : l - 1 + 1 = l := by ring
    rw [hsub1]
    calc
      1 / α * (Γs * l ^ ((1 - α) / α) + Γa * (l - 1) ^ ((1 - α) / α)) - 1 / lam + 1 / μ
          = (1 / α * ((Γs + Γa) * l ^ ((1 - α) / α)) - 1 / lam + 1 / μ) +
              (Γa / α) * ((l - 1) ^ ((1 - α) / α) - l ^ ((1 - α) / α)) := by ring
      _ = (Γa / α) * ((l - 1) ^ ((1 - α) / α) - l ^ ((1 - α) / α)) := by rw [hcancel, zero_add]
  rw [hdiff]
  have hrpow_lt : l ^ ((1 - α) / α) < (l - 1) ^ ((1 - α) / α) :=
    Real.rpow_lt_rpow_of_neg hl1_pos (by linarith) hexp_neg
  exact mul_pos (div_pos hΓa hα0) (sub_pos.mpr hrpow_lt)

private lemma exists_Ioo_right_lt_of_deriv_neg {f : ℝ → ℝ} {f' x₀ δ : ℝ}
    (hf : HasDerivAt f f' x₀) (hf' : f' < 0) (hδ : 0 < δ) :
    ∃ z ∈ Ioo x₀ (x₀ + δ), f z < f x₀ := by
  have ht := hf.tendsto_slope_zero
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t (ht0 : 0 < t) ↦ ht0.ne'
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x₀ + t) - f x₀))
      (nhdsWithin 0 (Ioi 0)) (nhds f') := by
    simpa [smul_eq_mul] using ht.mono_left (nhdsWithin_mono 0 hsub)
  have hev1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t⁻¹ * (f (x₀ + t) - f x₀) < 0 :=
    hlim.eventually (Iio_mem_nhds hf')
  have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ
  obtain ⟨t, ht_neg, ht_mem⟩ := (hev1.and hev2).exists
  refine ⟨x₀ + t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ?_⟩
  have hmul : t * (t⁻¹ * (f (x₀ + t) - f x₀)) < 0 := mul_neg_of_pos_of_neg ht_mem.1 ht_neg
  have hcancel : t * (t⁻¹ * (f (x₀ + t) - f x₀)) = f (x₀ + t) - f x₀ := by
    field_simp [ht_mem.1.ne']
  linarith

private lemma exists_Ioo_left_lt_of_deriv_pos {f : ℝ → ℝ} {f' x₀ δ : ℝ}
    (hf : HasDerivAt f f' x₀) (hf' : 0 < f') (hδ : 0 < δ) :
    ∃ z ∈ Ioo (x₀ - δ) x₀, f z < f x₀ := by
  have ht := hf.tendsto_slope_zero
  have hsub : Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t (ht0 : t < 0) ↦ ht0.ne
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x₀ + t) - f x₀))
      (nhdsWithin 0 (Iio 0)) (nhds f') := by
    simpa [smul_eq_mul] using ht.mono_left (nhdsWithin_mono 0 hsub)
  have hev1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Iio 0), 0 < t⁻¹ * (f (x₀ + t) - f x₀) :=
    hlim.eventually (Ioi_mem_nhds hf')
  have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Iio 0), t ∈ Ioo (-δ) 0 :=
    Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)
  obtain ⟨t, ht_pos, ht_mem⟩ := (hev1.and hev2).exists
  refine ⟨x₀ + t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ?_⟩
  have hmul : t * (t⁻¹ * (f (x₀ + t) - f x₀)) < 0 := mul_neg_of_neg_of_pos ht_mem.2 ht_pos
  have hcancel : t * (t⁻¹ * (f (x₀ + t) - f x₀)) = f (x₀ + t) - f x₀ := by
    field_simp [ht_mem.2.ne]
  linarith

/-- On $[l, \infty)$, `singleSourceObjective` is antitone (in fact strictly decreasing). -/
theorem antitoneOn_singleSourceObjective_Ici {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    AntitoneOn (singleSourceObjective μ lam α Γs Γa)
      (Ici (singleSourceThreshold μ lam α Γs Γa)) := by
  have hl_pos : 0 < singleSourceThreshold μ lam α Γs Γa :=
    singleSourceThreshold_pos hload hα hΓs hΓa
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (singleSourceObjective μ lam α Γs Γa) :=
    (strictConcaveOn_singleSourceObjective hα hΓs hΓa).concaveOn
  have hderiv := hasDerivAt_singleSourceObjective (μ := μ) (lam := lam) (α := α)
    (Γs := Γs) (Γa := Γa) (by linarith) hl_pos
  have hneg := singleSourceDeriv_threshold_neg hload hα hΓs hΓa
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact le_rfl
  · have hlu : singleSourceThreshold μ lam α Γs Γa ≤ u := hu
    rcases eq_or_lt_of_le hlu with hlu_eq | hlu_lt
    · rw [← hlu_eq] at huv_lt ⊢
      obtain ⟨z, hz_mem, hfz⟩ :=
        exists_Ioo_right_lt_of_deriv_neg hderiv hneg (sub_pos.mpr huv_lt)
      have hz1 : singleSourceThreshold μ lam α Γs Γa < z := hz_mem.1
      have hz2 : z < v := by linarith [hz_mem.2]
      have hanti := hconc.strictAntiOn (Set.mem_Ici.mpr hl_pos.le) hz1 hfz
      have hz_in : z ∈ Ici (0 : ℝ) ∩ Ici z :=
        ⟨Set.mem_Ici.mpr (by linarith), le_rfl⟩
      have hv_in : v ∈ Ici (0 : ℝ) ∩ Ici z :=
        ⟨Set.mem_Ici.mpr (by linarith), hz2.le⟩
      exact ((hanti hz_in hv_in hz2).trans hfz).le
    · obtain ⟨z, hz_mem, hfz⟩ :=
        exists_Ioo_right_lt_of_deriv_neg hderiv hneg (sub_pos.mpr hlu_lt)
      have hz1 : singleSourceThreshold μ lam α Γs Γa < z := hz_mem.1
      have hz2 : z < u := by linarith [hz_mem.2]
      have hanti := hconc.strictAntiOn (Set.mem_Ici.mpr hl_pos.le) hz1 hfz
      have hu_in : u ∈ Ici (0 : ℝ) ∩ Ici z :=
        ⟨Set.mem_Ici.mpr (by linarith), hz2.le⟩
      have hv_in : v ∈ Ici (0 : ℝ) ∩ Ici z :=
        ⟨Set.mem_Ici.mpr (by linarith), (hz2.trans huv_lt).le⟩
      exact (hanti hu_in hv_in huv_lt).le

/-- When $l > 1$, `singleSourceObjective` is monotone on $[0, l - 1]$. -/
theorem monotoneOn_singleSourceObjective_Icc {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    (hl : 1 < singleSourceThreshold μ lam α Γs Γa) :
    MonotoneOn (singleSourceObjective μ lam α Γs Γa)
      (Icc 0 (singleSourceThreshold μ lam α Γs Γa - 1)) := by
  have hl1_pos : 0 < singleSourceThreshold μ lam α Γs Γa - 1 := by linarith
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (singleSourceObjective μ lam α Γs Γa) :=
    (strictConcaveOn_singleSourceObjective hα hΓs hΓa).concaveOn
  have hderiv := hasDerivAt_singleSourceObjective (μ := μ) (lam := lam) (α := α)
    (Γs := Γs) (Γa := Γa) (by linarith) hl1_pos
  have hpos := singleSourceDeriv_threshold_sub_one_pos hload hα hΓs hΓa hl
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact le_rfl
  · have hvl : v ≤ singleSourceThreshold μ lam α Γs Γa - 1 := hv.2
    rcases eq_or_lt_of_le hvl with hveq | hvl_lt
    · rw [hveq] at huv_lt ⊢
      obtain ⟨z, hz_mem, hfz⟩ :=
        exists_Ioo_left_lt_of_deriv_pos hderiv hpos (sub_pos.mpr huv_lt)
      have hz1 : u < z := by linarith [hz_mem.1]
      have hz2 : z < singleSourceThreshold μ lam α Γs Γa - 1 := hz_mem.2
      have hmono := hconc.strictMonoOn (Set.mem_Ici.mpr hl1_pos.le) hz2 hfz
      have hu_in : u ∈ Ici (0 : ℝ) ∩ Iic z := ⟨hu.1, hz1.le⟩
      have hz_in : z ∈ Ici (0 : ℝ) ∩ Iic z :=
        ⟨Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hu.1]), le_rfl⟩
      exact ((hmono hu_in hz_in hz1).trans hfz).le
    · obtain ⟨z, hz_mem, hfz⟩ :=
        exists_Ioo_left_lt_of_deriv_pos hderiv hpos (sub_pos.mpr hvl_lt)
      have hz1 : v < z := by linarith [hz_mem.1]
      have hz2 : z < singleSourceThreshold μ lam α Γs Γa - 1 := hz_mem.2
      have hmono := hconc.strictMonoOn (Set.mem_Ici.mpr hl1_pos.le) hz2 hfz
      have hu_in : u ∈ Ici (0 : ℝ) ∩ Iic z := ⟨hu.1, (huv_lt.trans hz1).le⟩
      have hv_in : v ∈ Ici (0 : ℝ) ∩ Iic z := ⟨hv.1, hz1.le⟩
      exact (hmono hu_in hv_in huv_lt).le

end ThresholdMonotonicity

/-! ### Single-Source Worst-Case System Time Bound -/

section SingleSourceTheorem

/-- Candidate integer indices $\{\lfloor l \rfloor - 1, \lfloor l \rfloor, \lfloor l \rfloor + 1\}
\cap [0, n - 1]$. -/
noncomputable def singleSourceCandidateSet (n : ℕ) (l : ℝ) : Finset ℤ :=
  ({⌊l⌋ - 1, ⌊l⌋, ⌊l⌋ + 1} : Finset ℤ).filter (fun m ↦ 0 ≤ m ∧ m ≤ (n : ℤ) - 1)

lemma singleSourceCandidateSet_apply (n : ℕ) (l : ℝ) :
    singleSourceCandidateSet n l =
      ({⌊l⌋ - 1, ⌊l⌋, ⌊l⌋ + 1} : Finset ℤ).filter (fun m ↦ 0 ≤ m ∧ m ≤ (n : ℤ) - 1) := by
  simp [singleSourceCandidateSet]

/-- Nonemptiness of `singleSourceCandidateSet n l` whenever $l > 0$ and
$\lfloor l \rfloor \le n - 1$. -/
theorem singleSourceCandidateSet_nonempty {n : ℕ} {l : ℝ} (hl : 0 < l)
    (hcase : ¬ ((n : ℤ) - 1 ≤ ⌊l⌋ - 1)) :
    (singleSourceCandidateSet n l).Nonempty := by
  refine ⟨⌊l⌋, ?_⟩
  rw [singleSourceCandidateSet_apply, mem_filter]
  refine ⟨by simp, Int.floor_nonneg.mpr hl.le, by omega⟩

/-- Closed-form two-branch upper bound on $\hat{S}_n$:
$$\begin{cases}
\max\{f(n - 1), 0\}, & \text{if } n - 1 \le \lfloor l \rfloor - 1, \\
\max\left\{\max_{m \in \{\lfloor l \rfloor - 1, \lfloor l \rfloor, \lfloor l \rfloor + 1\}
\cap [0, n - 1]} f(m), 0\right\}, & \text{otherwise},
\end{cases}$$
for $n \ge 1$, and $0$ for $n = 0$. -/
noncomputable def singleSourceBound (n : ℕ) (μ lam α Γs Γa : ℝ) : ℝ :=
  let l := singleSourceThreshold μ lam α Γs Γa
  if 1 ≤ n then
    if (n : ℤ) - 1 ≤ ⌊l⌋ - 1 then
      max (singleSourceObjective μ lam α Γs Γa ((n - 1 : ℕ) : ℝ)) 0
    else if hne : (singleSourceCandidateSet n l).Nonempty then
      max ((singleSourceCandidateSet n l).sup' hne
        (fun m ↦ singleSourceObjective μ lam α Γs Γa (m : ℝ))) 0
    else 0
  else 0

@[simp, grind =]
lemma singleSourceBound_zero (μ lam α Γs Γa : ℝ) :
    singleSourceBound 0 μ lam α Γs Γa = 0 := by
  simp [singleSourceBound]

/-- Evaluates `singleSourceBound` in the first branch $n - 1 \le \lfloor l \rfloor - 1$
($n \ge 1$). -/
lemma singleSourceBound_of_le_floor_sub_one {n : ℕ} (hn : 1 ≤ n) {μ lam α Γs Γa : ℝ}
    (hcase : (n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1) :
    singleSourceBound n μ lam α Γs Γa =
      max (singleSourceObjective μ lam α Γs Γa ((n - 1 : ℕ) : ℝ)) 0 := by
  simp [singleSourceBound, hn, hcase]

/-- Evaluates `singleSourceBound` in the second branch $n - 1 > \lfloor l \rfloor - 1$
($n \ge 1$, $l > 0$). -/
lemma singleSourceBound_of_floor_le {n : ℕ} (hn : 1 ≤ n) {μ lam α Γs Γa : ℝ}
    (hl : 0 < singleSourceThreshold μ lam α Γs Γa)
    (hcase : ¬ ((n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1)) :
    singleSourceBound n μ lam α Γs Γa =
      max ((singleSourceCandidateSet n (singleSourceThreshold μ lam α Γs Γa)).sup'
        (singleSourceCandidateSet_nonempty hl hcase)
        (fun m ↦ singleSourceObjective μ lam α Γs Γa (m : ℝ))) 0 := by
  have hne := singleSourceCandidateSet_nonempty hl hcase
  simp [singleSourceBound, hn, hcase, hne]

private lemma singleSourceObjective_le_of_le_floor_sub_one {n : ℕ} (hn : 1 ≤ n)
    {μ lam α Γs Γa : ℝ} (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    (hcase : (n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1)
    {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ (n : ℤ) - 1) :
    singleSourceObjective μ lam α Γs Γa (m : ℝ) ≤
      singleSourceObjective μ lam α Γs Γa ((n - 1 : ℕ) : ℝ) := by
  have hN_cast : (((n - 1 : ℕ) : ℝ)) = (((n : ℤ) - 1 : ℤ) : ℝ) := by
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn
    exact_mod_cast h1
  rw [hN_cast]
  have hfloor_le : (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) ≤
      singleSourceThreshold μ lam α Γs Γa := Int.floor_le _
  have hL_ge1 : (1 : ℤ) ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ := by omega
  have hL_ge1_real : (1 : ℝ) ≤ (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) := by
    exact_mod_cast hL_ge1
  rcases eq_or_lt_of_le (hL_ge1_real.trans hfloor_le) with hl1 | hl_gt1
  · have hfloor1 : ⌊singleSourceThreshold μ lam α Γs Γa⌋ = 1 := by
      rw [← hl1]
      exact Int.floor_one
    have hm_eq : m = (n : ℤ) - 1 := by omega
    rw [hm_eq]
  · have hmono := monotoneOn_singleSourceObjective_Icc hload hα hΓs hΓa hl_gt1
    have hm_in : (m : ℝ) ∈ Icc 0 (singleSourceThreshold μ lam α Γs Γa - 1) := by
      refine ⟨Int.cast_nonneg hm0, ?_⟩
      have hm_le : (m : ℝ) ≤ (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) - 1 := by
        exact_mod_cast (show m ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1 by omega)
      linarith
    have hN_in : (((n : ℤ) - 1 : ℤ) : ℝ) ∈ Icc 0 (singleSourceThreshold μ lam α Γs Γa - 1) := by
      refine ⟨Int.cast_nonneg (by omega), ?_⟩
      have hN_le : (((n : ℤ) - 1 : ℤ) : ℝ) ≤
          (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) - 1 := by
        exact_mod_cast hcase
      linarith
    exact hmono hm_in hN_in (by exact_mod_cast hmn)

private lemma exists_candidate_ge_of_floor_le {n : ℕ} {μ lam α Γs Γa : ℝ}
    (hload : 1 / μ < 1 / lam) (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    (hcase : ¬ ((n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1))
    {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ (n : ℤ) - 1) :
    ∃ m' ∈ singleSourceCandidateSet n (singleSourceThreshold μ lam α Γs Γa),
      singleSourceObjective μ lam α Γs Γa (m : ℝ) ≤
        singleSourceObjective μ lam α Γs Γa (m' : ℝ) := by
  have hl_pos : 0 < singleSourceThreshold μ lam α Γs Γa :=
    singleSourceThreshold_pos hload hα hΓs hΓa
  have hfloor_nonneg : 0 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ := Int.floor_nonneg.mpr hl_pos.le
  have hfloor_le : (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) ≤
      singleSourceThreshold μ lam α Γs Γa := Int.floor_le _
  have hlt_floor : singleSourceThreshold μ lam α Γs Γa <
      (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hm_left : m ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1
  · refine ⟨⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1, ?_, ?_⟩
    · rw [singleSourceCandidateSet_apply, mem_filter]
      refine ⟨by simp, by omega, by omega⟩
    · have hL_ge1 : (1 : ℤ) ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ := by omega
      have hL_ge1_real : (1 : ℝ) ≤ (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) := by
        exact_mod_cast hL_ge1
      rcases eq_or_lt_of_le (hL_ge1_real.trans hfloor_le) with hl1 | hl_gt1
      · have hfloor1 : ⌊singleSourceThreshold μ lam α Γs Γa⌋ = 1 := by
          rw [← hl1]
          exact Int.floor_one
        have hm_eq : m = ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1 := by omega
        rw [hm_eq]
      · have hmono := monotoneOn_singleSourceObjective_Icc hload hα hΓs hΓa hl_gt1
        have hm_in : (m : ℝ) ∈ Icc 0 (singleSourceThreshold μ lam α Γs Γa - 1) := by
          refine ⟨Int.cast_nonneg hm0, ?_⟩
          have hm_le : (m : ℝ) ≤ (⌊singleSourceThreshold μ lam α Γs Γa⌋ : ℝ) - 1 := by
            exact_mod_cast hm_left
          linarith
        have hcand_in : ((⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1 : ℤ) : ℝ) ∈
            Icc 0 (singleSourceThreshold μ lam α Γs Γa - 1) := by
          refine ⟨Int.cast_nonneg (by omega), ?_⟩
          push_cast
          linarith
        exact hmono hm_in hcand_in (by exact_mod_cast hm_left)
  · by_cases hm_eq : m = ⌊singleSourceThreshold μ lam α Γs Γa⌋
    · refine ⟨⌊singleSourceThreshold μ lam α Γs Γa⌋, ?_, ?_⟩
      · rw [singleSourceCandidateSet_apply, mem_filter]
        refine ⟨by simp, by omega, by omega⟩
      · rw [hm_eq]
    · have hm_right : ⌊singleSourceThreshold μ lam α Γs Γa⌋ + 1 ≤ m := by omega
      refine ⟨⌊singleSourceThreshold μ lam α Γs Γa⌋ + 1, ?_, ?_⟩
      · rw [singleSourceCandidateSet_apply, mem_filter]
        refine ⟨by simp, by omega, by omega⟩
      · have hanti := antitoneOn_singleSourceObjective_Ici hload hα hΓs hΓa
        have hcand_in : ((⌊singleSourceThreshold μ lam α Γs Γa⌋ + 1 : ℤ) : ℝ) ∈
            Ici (singleSourceThreshold μ lam α Γs Γa) := by
          refine Set.mem_Ici.mpr ?_
          push_cast
          linarith
        have hm_in : (m : ℝ) ∈ Ici (singleSourceThreshold μ lam α Γs Γa) := by
          refine Set.mem_Ici.mpr ?_
          have hm_ge : ((⌊singleSourceThreshold μ lam α Γs Γa⌋ + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast hm_right
          push_cast at hm_ge
          linarith
        exact hanti hcand_in hm_in (by exact_mod_cast hm_right)

/-- **Single-source worst-case system time upper bound**: for $n \ge 1$, $1/\mu < 1/\lambda$,
$\alpha > 1$, and
$\Gamma_s, \Gamma_a > 0$,
$$\hat{S}_n \le \begin{cases}
\max\{f(n - 1), 0\}, & \text{if } n - 1 \le \lfloor l \rfloor - 1, \\
\max\left\{\max_{m \in \{\lfloor l \rfloor - 1, \lfloor l \rfloor, \lfloor l \rfloor + 1\}
\cap [0, n - 1]} f(m), 0\right\}, & \text{otherwise}.
\end{cases}$$ -/
theorem singleSource_worstCase_le_bound {n : ℕ} (hn : 1 ≤ n)
    {μ lam α Γs Γa : ℝ} (hload : 1 / μ < 1 / lam)
    (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa) :
    worstCaseSystemTime n μ lam α Γs Γa ≤ singleSourceBound n μ lam α Γs Γa := by
  have hl_pos : 0 < singleSourceThreshold μ lam α Γs Γa :=
    singleSourceThreshold_pos hload hα hΓs hΓa
  rw [worstCaseSystemTime_of_pos hn]
  refine sup'_le _ _ fun k hk ↦ ?_
  have hk' := mem_Icc.mp hk
  set m : ℤ := ((n - k : ℕ) : ℤ)
  have hm0 : 0 ≤ m := Int.natCast_nonneg _
  have hmn : m ≤ (n : ℤ) - 1 := by
    have : n - k ≤ n - 1 := by omega
    have h1 : ((n - k : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr this
    rwa [Int.ofNat_sub hn] at h1
  have hobj : worstCaseSummand μ lam α Γs Γa (n - k) =
      singleSourceObjective μ lam α Γs Γa (m : ℝ) := by
    dsimp only [m]
    rw [Int.cast_natCast, singleSourceObjective_natCast_eq_worstCaseSummand]
  rw [hobj]
  by_cases hcase : (n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1
  · rw [singleSourceBound_of_le_floor_sub_one hn hcase]
    exact (singleSourceObjective_le_of_le_floor_sub_one hn hload hα hΓs hΓa hcase hm0 hmn).trans
      (le_max_left _ _)
  · rw [singleSourceBound_of_floor_le hn hl_pos hcase]
    obtain ⟨m', hm'_mem, hm'_le⟩ :=
      exists_candidate_ge_of_floor_le hload hα hΓs hΓa hcase hm0 hmn
    have hsup := le_sup' (fun r : ℤ ↦ singleSourceObjective μ lam α Γs Γa (r : ℝ)) hm'_mem
    exact (hm'_le.trans hsup).trans (le_max_left _ _)

/-- **Explicit argmax form of the single-source worst-case bound**: for any candidate
$m^* \in \{\lfloor l \rfloor - 1, \lfloor l \rfloor, \lfloor l \rfloor + 1\} \cap [0, n - 1]$
maximizing $f$ over that candidate set whenever $n - 1 > \lfloor l \rfloor - 1$,
$$\hat{S}_n \le \begin{cases}
\max\{f(n - 1), 0\}, & \text{if } n - 1 \le \lfloor l \rfloor - 1, \\
\max\{f(m^*), 0\}, & \text{otherwise}.
\end{cases}$$ -/
theorem singleSource_worstCase_le_of_isMaxOn {n : ℕ} (hn : 1 ≤ n)
    {μ lam α Γs Γa : ℝ} (hload : 1 / μ < 1 / lam)
    (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    {mStar : ℤ}
    (hmStar : ¬ ((n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1) →
      mStar ∈ singleSourceCandidateSet n (singleSourceThreshold μ lam α Γs Γa) ∧
        ∀ m ∈ singleSourceCandidateSet n (singleSourceThreshold μ lam α Γs Γa),
          singleSourceObjective μ lam α Γs Γa (m : ℝ) ≤
            singleSourceObjective μ lam α Γs Γa (mStar : ℝ)) :
    worstCaseSystemTime n μ lam α Γs Γa ≤
      if (n : ℤ) - 1 ≤ ⌊singleSourceThreshold μ lam α Γs Γa⌋ - 1 then
        max (singleSourceObjective μ lam α Γs Γa ((n - 1 : ℕ) : ℝ)) 0
      else
        max (singleSourceObjective μ lam α Γs Γa (mStar : ℝ)) 0 := by
  have hl_pos : 0 < singleSourceThreshold μ lam α Γs Γa :=
    singleSourceThreshold_pos hload hα hΓs hΓa
  have hbound := singleSource_worstCase_le_bound hn hload hα hΓs hΓa
  split_ifs with hcase
  · rw [singleSourceBound_of_le_floor_sub_one hn hcase] at hbound
    exact hbound
  · rw [singleSourceBound_of_floor_le hn hl_pos hcase] at hbound
    obtain ⟨_, hmax⟩ := hmStar hcase
    have hsup_le :
        (singleSourceCandidateSet n (singleSourceThreshold μ lam α Γs Γa)).sup'
          (singleSourceCandidateSet_nonempty hl_pos hcase)
          (fun m ↦ singleSourceObjective μ lam α Γs Γa (m : ℝ)) ≤
        singleSourceObjective μ lam α Γs Γa (mStar : ℝ) :=
      sup'_le _ _ hmax
    exact hbound.trans (max_le_max_right 0 hsup_le)

/-- **Single-source sample-path system time upper bound**:
for every $(\mathbf{X}_n, \mathbf{T}_n) \in \mathcal{U}_s \times \mathcal{U}_a$, $S_n$ is upper
bounded by `singleSourceBound n μ lam α Γs Γa`. -/
theorem singleSource_systemTime_le_bound {n : ℕ} (hn : 1 ≤ n)
    {μ lam α Γs Γa : ℝ} (hload : 1 / μ < 1 / lam)
    (hα : 1 < α) (hΓs : 0 < Γs) (hΓa : 0 < Γa)
    {X T : ℕ → ℝ} (hX : X ∈ serviceUncertaintySet n μ α Γs)
    (hT : T ∈ interarrivalUncertaintySet n lam α Γa) :
    systemTime X T n ≤ singleSourceBound n μ lam α Γs Γa :=
  (systemTime_le_worstCaseSystemTime hn (by linarith : 0 < α) hX hT).trans
    (singleSource_worstCase_le_bound hn hload hα hΓs hΓa)

end SingleSourceTheorem

/-! ### Non-Vacuity & Light/Heavy Load Sanity Checks -/

section SanityChecks

/-- **Light-load regime witness** ($0 < l < 1$, exercising the second branch of
`singleSourceBound`):
for $\lambda = 1/10, \mu = 1, \alpha = 2, \Gamma_s = 1, \Gamma_a = 1, n = 4$, we have
$0 < l < 1$, $\lfloor l \rfloor \le n - 1$, $0 < \mathrm{singleSourceBound}$, and
$\hat{S}_4 \le \mathrm{singleSourceBound}$. -/
theorem singleSourceBound_lightLoad_witness :
    0 < singleSourceThreshold 1 (1 / 10) 2 1 1 ∧
    singleSourceThreshold 1 (1 / 10) 2 1 1 < 1 ∧
    ¬ ((4 : ℤ) - 1 ≤ ⌊singleSourceThreshold 1 (1 / 10) 2 1 1⌋ - 1) ∧
    0 < singleSourceBound 4 1 (1 / 10) 2 1 1 ∧
    worstCaseSystemTime 4 1 (1 / 10) 2 1 1 ≤ singleSourceBound 4 1 (1 / 10) 2 1 1 := by
  have hval : singleSourceThreshold 1 (1 / 10) 2 1 1 = 1 / 81 := by
    rw [singleSourceThreshold_apply]
    have h1 : (2 : ℝ) * (1 / (1 / 10) - 1 / 1) / (1 + 1) = 9 := by norm_num
    have h2 : (2 : ℝ) / (1 - 2) = -2 := by norm_num
    rw [h1, h2]
    norm_num
  have hfloor : ⌊singleSourceThreshold 1 (1 / 10) 2 1 1⌋ = 0 := by
    rw [hval, Int.floor_eq_iff]
    norm_num
  have hcase : ¬ ((4 : ℤ) - 1 ≤ ⌊singleSourceThreshold 1 (1 / 10) 2 1 1⌋ - 1) := by
    rw [hfloor]
    norm_num
  refine ⟨by linarith, by linarith, hcase, ?_,
    singleSource_worstCase_le_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩
  have hl_pos : 0 < singleSourceThreshold 1 (1 / 10) 2 1 1 := by linarith
  rw [singleSourceBound_of_floor_le (by norm_num) hl_pos hcase]
  have h0_mem : (0 : ℤ) ∈ singleSourceCandidateSet 4 (singleSourceThreshold 1 (1 / 10) 2 1 1) := by
    rw [singleSourceCandidateSet_apply, mem_filter, hfloor]
    refine ⟨by simp, by norm_num, by norm_num⟩
  have h0_pos : 0 < singleSourceObjective 1 (1 / 10) 2 1 1 ((0 : ℤ) : ℝ) := by
    rw [singleSourceObjective_apply]
    norm_num
  have hsup := le_sup'
    (fun m : ℤ ↦ singleSourceObjective 1 (1 / 10) 2 1 1 (m : ℝ)) h0_mem
  exact lt_max_of_lt_left (lt_of_lt_of_le h0_pos hsup)

/-- **Heavy-load regime witness** ($l > 1$, exercising the first branch of
`singleSourceBound`):
for $\lambda = 9/10, \mu = 1, \alpha = 2, \Gamma_s = 1, \Gamma_a = 1, n = 4$, we have
$1 < l$, $n - 1 \le \lfloor l \rfloor - 1$, $0 < \mathrm{singleSourceBound}$, and
$\hat{S}_4 \le \mathrm{singleSourceBound}$. -/
theorem singleSourceBound_heavyLoad_witness :
    1 < singleSourceThreshold 1 (9 / 10) 2 1 1 ∧
    (4 : ℤ) - 1 ≤ ⌊singleSourceThreshold 1 (9 / 10) 2 1 1⌋ - 1 ∧
    0 < singleSourceBound 4 1 (9 / 10) 2 1 1 ∧
    worstCaseSystemTime 4 1 (9 / 10) 2 1 1 ≤ singleSourceBound 4 1 (9 / 10) 2 1 1 := by
  have hval : singleSourceThreshold 1 (9 / 10) 2 1 1 = 81 := by
    rw [singleSourceThreshold_apply]
    have h1 : (2 : ℝ) * (1 / (9 / 10) - 1 / 1) / (1 + 1) = 1 / 9 := by norm_num
    have h2 : (2 : ℝ) / (1 - 2) = -2 := by norm_num
    rw [h1, h2]
    norm_num
  have hfloor : ⌊singleSourceThreshold 1 (9 / 10) 2 1 1⌋ = 81 := by
    rw [hval]
    exact Int.floor_natCast 81
  have hcase : (4 : ℤ) - 1 ≤ ⌊singleSourceThreshold 1 (9 / 10) 2 1 1⌋ - 1 := by
    rw [hfloor]
    norm_num
  refine ⟨by linarith, hcase, ?_,
    singleSource_worstCase_le_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩
  rw [singleSourceBound_of_le_floor_sub_one (by norm_num) hcase]
  have hf3_pos : 0 < singleSourceObjective 1 (9 / 10) 2 1 1 ((4 - 1 : ℕ) : ℝ) := by
    rw [singleSourceObjective_apply]
    have hsq : (0 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    norm_num at hsq ⊢
    linarith
  exact lt_max_of_lt_left hf3_pos

end SanityChecks

end Papers.arxiv_2302_06719
