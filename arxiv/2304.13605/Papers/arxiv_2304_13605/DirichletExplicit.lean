module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13605.DirichletLogDeriv
public import Papers.arxiv_2304_13605.DirichletPerron
public import TauCeti.Analysis.Contour.Residue.Basic

import Papers.arxiv_2304_13605.DirichletUncompleted
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# Truncated Explicit Formula for Primitive Dirichlet $L$-Functions

Internal analytic helper module for Section 4.2 (`QuadraticDensity.lean`) proving the truncated
explicit formula for `psiTwist` and `psiZero` for nonprincipal primitive complex Dirichlet
characters by shifting the truncated Perron contour to `Re(s) = -1/2`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2304_13605

open DirichletCharacter

/-! ### Section 1: Meromorphy, residues, and uniform bound on the `s = 0` residue -/

/-- `logDeriv χ.LFunction` is meromorphic everywhere when `χ ≠ 1`. -/
private lemma meromorphicAt_logDeriv_LFunction {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) (s : ℂ) : MeromorphicAt (logDeriv χ.LFunction) s := by
  have hm := (analyticAt_LFunction_of_ne_one hne s).meromorphicAt
  rw [show logDeriv χ.LFunction = fun z ↦ deriv χ.LFunction z / χ.LFunction z from
    funext fun z ↦ logDeriv_apply χ.LFunction z]
  exact hm.deriv.div hm

/-- The explicit-formula integrand `-logDeriv χ.LFunction z * x ^ z / z` is meromorphic
everywhere when `χ ≠ 1` and `x > 0`. -/
private lemma meromorphicAt_explicitIntegrand {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) s :=
  ((meromorphicAt_logDeriv_LFunction hne s).neg.mul
    ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s).meromorphicAt).div
    analyticAt_id.meromorphicAt

/-- Residue of `-logDeriv χ.LFunction z * x ^ z / z` at any point `ρ ≠ 0` is
`-(dirichletZeroOrder χ ρ : ℂ) * x ^ ρ / ρ`. -/
private lemma residue_explicitIntegrand_of_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) ρ =
      -(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hne hx ρ) ?_
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (analyticAt_LFunction_of_ne_one hne ρ).meromorphicAt (meromorphicOrderAt_LFunction_eq hne ρ)
  have hf_cont : ContinuousAt
      (fun z : ℂ ↦ (-((dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((x : ℂ) ^ z / z)) ρ :=
    ((continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (AnalyticAt.logDeriv hg_an hg_ne).continuousAt)).neg).mul
      (((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div continuousAt_id hρ0)
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((x : ℂ) ^ z / z))
      (𝓝[≠] ρ) (𝓝 (-(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) := by
    have h := hf_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ} : Set ℂ)ᶜ))
    rwa [show (-((dirichletZeroOrder χ ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) * ((x : ℂ) ^ ρ / ρ) =
      -(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ by ring] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hgz' : logDeriv χ.LFunction z = (dirichletZeroOrder χ ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']; field_simp [sub_ne_zero.mpr hzρ]

/-- For an odd primitive nonprincipal character `χ`, the residue of
`-logDeriv χ.LFunction z * x ^ z / z` at `z = 0` is `-logDeriv χ.LFunction 0`. -/
private lemma residue_explicitIntegrand_zero_of_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 =
      -logDeriv χ.LFunction 0 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hne hx 0) ?_
  have hL0 : χ.LFunction 0 ≠ 0 := fun h0 ↦
    Odd.not_even χ ho ((dirichlet_LFunction_zero_eq_zero_iff_even hχ hne).mp h0)
  have hcont : ContinuousAt (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z) 0 :=
    ((AnalyticAt.logDeriv
      (analyticAt_LFunction_of_ne_one hne 0) hL0).neg.mul
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0)).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z) (𝓝[≠] 0)
      (𝓝 (-logDeriv χ.LFunction 0)) := by
    simpa only [Complex.cpow_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

/-- For an even primitive nonprincipal character `χ`, there exists `g` analytic and nonvanishing
at `0` with `logDeriv χ.LFunction z = z⁻¹ + logDeriv g z` near `0` such that the residue of
`-logDeriv χ.LFunction z * x ^ z / z` at `0` equals `-(logDeriv g 0 + Real.log x)`. -/
private lemma exists_residue_explicitIntegrand_zero_of_even {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    {x : ℝ} (hx : 0 < x) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      (logDeriv χ.LFunction =ᶠ[𝓝[≠] 0] fun z ↦ (1 : ℂ) * (z - 0)⁻¹ + logDeriv g z) ∧
      TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 =
        -(logDeriv g 0 + (Real.log x : ℂ)) := by
  have hord : meromorphicOrderAt χ.LFunction 0 = ((1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_LFunction_eq hne 0, dirichletZeroOrder_zero_of_even hχ hne he]; simp
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (analyticAt_LFunction_of_ne_one hne 0).meromorphicAt hord
  have hlogg_an : AnalyticAt ℂ (logDeriv g) 0 :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) 0 :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0
  set h : ℂ → ℂ := fun z ↦ -((1 + z * logDeriv g z) * (x : ℂ) ^ z)
  have hh_an : AnalyticAt ℂ h 0 :=
    ((analyticAt_const.add (analyticAt_id.mul hlogg_an)).mul hpow_an).neg
  have hfg : (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) =ᶠ[𝓝[≠] 0]
      fun z ↦ h z / (z - 0) ^ (1 + 1) := by
    filter_upwards [self_mem_nhdsWithin, hgerm] with z (hz : z ≠ 0) hgz
    have hgz' : logDeriv χ.LFunction z = (1 : ℂ) * (z - 0)⁻¹ + logDeriv g z := by
      simpa only [Int.cast_one] using hgz
    dsimp only [h]; rw [hgz']; simp only [sub_zero, one_mul]; field_simp [hz]; ring
  have hres : TauCeti.Contour.residue
      (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 = deriv h 0 := by
    rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt hh_an 1,
      iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hderiv_h : HasDerivAt h (-(logDeriv g 0 + (Real.log x : ℂ))) 0 := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ 1 + z * logDeriv g z) (logDeriv g 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul hlogg_an.differentiableAt.hasDerivAt).const_add 1
    have hd2 : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ z) (Real.log x : ℂ) 0 := by
      simpa [Complex.cpow_zero, Complex.ofReal_log hx.le] using
        (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact (hd1.mul hd2).neg.congr_deriv (by simp [Complex.cpow_zero])
  refine ⟨g, hg_an, hg_ne, hgerm.mono fun z hz ↦ by simpa only [Int.cast_one] using hz,
    hres.trans hderiv_h.deriv⟩

/-- **Uniform bound on the residue of `-logDeriv χ.LFunction z * x ^ z / z` at `z = 0`**:
for every primitive nonprincipal character `χ : DirichletCharacter ℂ q` and every `x ≥ 2`, the
residue at `0` is bounded by `C * (log x + log q + ∑_{|Im ρ| ≤ 1} m_ρ / ‖ρ‖)`. -/
theorem exists_norm_residue_explicitIntegrand_zero_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
        ‖TauCeti.Contour.residue
          (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0‖ ≤
          C * (Real.log x + Real.log (q : ℝ) +
            ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
              (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) := by
  classical
  obtain ⟨C₀, hC₀, hpf⟩ := exists_norm_logDeriv_LFunction_sub_sum_trivial_le
  refine ⟨3 * C₀ + 1, by positivity, fun {q} _ χ hχ hne x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlog4q : Real.log ((q : ℝ) * 4) ≤ 3 * Real.log (q : ℝ) := by
    have h4 : (q : ℝ) * 4 ≤ (q : ℝ) ^ (3 : ℕ) := by
      rw [show (q : ℝ) ^ (3 : ℕ) = (q : ℝ) * (q : ℝ) * (q : ℝ) by ring]; nlinarith
    exact (Real.log_le_log (by positivity) h4).trans_eq (by rw [Real.log_pow]; ring)
  have hsum_bd : ‖∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
      (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ)‖ ≤
      ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ ↦ by
      rw [norm_div, Complex.norm_natCast, zero_sub, norm_neg])
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsum_nn : 0 ≤ ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases χ.even_or_odd with he | ho
  · obtain ⟨g, hg_an, hg_ne, hgerm, hres⟩ :=
      exists_residue_explicitIntegrand_zero_of_even hχ hne he hx_pos
    have hlogg_an : AnalyticAt ℂ (logDeriv g) 0 :=
      AnalyticAt.logDeriv hg_an hg_ne
    have hLne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), χ.LFunction z ≠ 0 := by
      have hne_top : meromorphicOrderAt χ.LFunction 0 ≠ ⊤ := by
        rw [meromorphicOrderAt_LFunction_eq hne 0]; exact WithTop.coe_ne_top
      obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ := (meromorphicOrderAt_ne_top_iff
        (analyticAt_LFunction_of_ne_one hne 0).meromorphicAt).1 hne_top
      filter_upwards [hg₀_eq,
        (hg₀_an.continuousAt.eventually_ne hg₀_ne).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hzeq hgz (hz0 : z ≠ 0)
      rw [hzeq, sub_zero, smul_eq_mul]; exact mul_ne_zero (zpow_ne_zero _ hz0) hgz
    have hofReal : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa only [ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hmap : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hofReal
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact ofReal_ne_zero.mpr hε.ne')
    have hev_le : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ‖logDeriv g (ε : ℂ) -
          ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
            (dirichletZeroOrder χ ρ : ℂ) / ((ε : ℂ) - ρ)‖ ≤ C₀ * Real.log ((q : ℝ) * 4) := by
      filter_upwards [hmap.eventually hgerm, hmap.eventually hLne,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hge hLe hε
      have hbd := hpf χ hχ hne (ε : ℂ) (by simp; linarith [hε.1]) (by simp; linarith [hε.2]) hLe
      simp only [ofReal_im, abs_zero, zero_add, zero_sub, trivialZeroPole_of_even he] at hbd
      have hsub : logDeriv χ.LFunction (ε : ℂ) - ((ε : ℂ) - 0)⁻¹ = logDeriv g (ε : ℂ) := by
        have hge' : logDeriv χ.LFunction (ε : ℂ) =
            (1 : ℂ) * ((ε : ℂ) - 0)⁻¹ + logDeriv g (ε : ℂ) := hge
        rw [hge']; ring
      rwa [hsub] at hbd
    have ht1 : Tendsto (fun ε : ℝ ↦ logDeriv g (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (logDeriv g 0)) :=
      hlogg_an.continuousAt.tendsto.comp hofReal
    have ht2 : Tendsto (fun ε : ℝ ↦
        ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / ((ε : ℂ) - ρ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))) := by
      have h : ∀ S : Finset ℂ, (∀ ρ ∈ S, (0 : ℂ) - ρ ≠ 0) →
          Tendsto (fun ε : ℝ ↦ ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / ((ε : ℂ) - ρ))
            (𝓝[>] (0 : ℝ))
            (𝓝 (∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => intro _; simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert a s ha ih =>
          intro hne0; simp only [Finset.sum_insert ha]
          exact (tendsto_const_nhds.div (hofReal.sub tendsto_const_nhds)
            (hne0 a (Finset.mem_insert_self a s))).add
            (ih fun ρ hρ ↦ hne0 ρ (Finset.mem_insert_of_mem hρ))
      refine h _ fun ρ hρ h0 ↦ ?_
      have hpos : 0 < ρ.re := ((mem_dirichletZeroFinset hne).mp hρ).2.1
      have := congrArg Complex.re h0; simp at this; linarith
    have hlim_le := le_of_tendsto (ht1.sub ht2).norm hev_le
    have htri1 := norm_add_le
      (logDeriv g 0 - ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
        (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))
      (∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))
    rw [sub_add_cancel] at htri1
    rw [hres, norm_neg]
    have htri2 := norm_add_le (logDeriv g 0) (Real.log x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogx_nn] at htri2
    nlinarith
  · rw [residue_explicitIntegrand_zero_of_odd hχ hne ho hx_pos, norm_neg]
    have hL0 : χ.LFunction 0 ≠ 0 := fun h0 ↦
      Odd.not_even χ ho ((dirichlet_LFunction_zero_eq_zero_iff_even hχ hne).mp h0)
    have hbd := hpf χ hχ hne 0 (by norm_num) (by norm_num) hL0
    simp only [zero_im, abs_zero, zero_add, zero_sub, trivialZeroPole_of_odd ho, sub_neg_eq_add,
      inv_one] at hbd
    have htri1 := norm_add_le
      (logDeriv χ.LFunction 0 - 1 -
        ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / (-ρ))
      (1 + ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / (-ρ))
    rw [show logDeriv χ.LFunction 0 - 1 -
        ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / (-ρ) +
        (1 + ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / (-ρ)) =
        logDeriv χ.LFunction 0 by ring] at htri1
    have htri2 := norm_add_le (1 : ℂ)
      (∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℂ) / (-ρ))
    rw [norm_one] at htri2
    have hsum_bd' : ‖∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
        (dirichletZeroOrder χ ρ : ℂ) / (-ρ)‖ ≤
        ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ := by
      simpa only [zero_sub] using hsum_bd
    nlinarith

/-! ### Section 2: Contour shift, edge bounds, and truncated explicit formula -/

/-- On `Re s ≥ 2`, `‖logDeriv χ.LFunction s‖` is bounded by `∑' n, Λ n / n ^ 2`. -/
private lemma norm_logDeriv_LFunction_le_of_two_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
  have hs1 : 1 < s.re := by linarith
  rw [χ.logDeriv_LFunction_eq_neg_LSeries hs1, norm_neg, LSeries]
  have hsum_s : Summable fun n : ℕ ↦ ‖LSeries.term (↗χ * ↗Λ) s n‖ :=
    (LSeriesSummable_twist_vonMangoldt χ hs1).norm
  refine (norm_tsum_le_tsum_norm hsum_s).trans
    (hsum_s.tsum_le_tsum (fun n ↦ ?_) (summable_vonMangoldt_div_rpow (by norm_num)))
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp only [hn.ne', ↓reduceIte, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg)
      (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hs)).trans_eq (by rw [one_mul])

/-- Rectangular contour-shift identity for `F(s) = -logDeriv χ.LFunction s * x ^ s / s` on
`[-1/2, c] × [-T', T']` when no zero of `χ.LFunction` has `|Im ρ| = T'`. -/
private lemma rect_contour_shift_explicitIntegrand {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {x c T' : ℝ} (hx_pos : 0 < x) (hc_gt1 : 1 < c) (hT'_pos : 0 < T')
    (hno_zero : ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≠ T') :
    let F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T')..T', (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t) =
      (TauCeti.Contour.residue F 0 -
        ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
  classical
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
  set z_bl : ℂ := (-1 / 2 : ℂ) - (T' : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hzw : z_bl.re = -1 / 2 ∧ z_bl.im = -T' ∧ w_tr.re = c ∧ w_tr.im = T' := by
    simp [z_bl, w_tr]
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ := hzw
  set U : Set ℂ := Set.Ioo (-1 : ℝ) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := insert 0 (dirichletZeroFinset χ (-(T' + 1)) (T' + 1))
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦
      hsS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
    have hsm1 : s ≠ -1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [neg_re, one_re] at this; linarith [hsU.1.1]
    have hLs : χ.LFunction s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <|
      Finset.mem_insert_of_mem <| by
        obtain ⟨hgt0, hlt1⟩ :=
          re_mem_Ioo_of_LFunction_eq_zero hχ hne h0 (by linarith [hsU.1.1]) hs0 hsm1
        exact (mem_dirichletZeroFinset hne).mpr ⟨h0, hgt0, hlt1, hsU.2.1.le, hsU.2.2.le⟩
    exact (((AnalyticAt.logDeriv
      (analyticAt_LFunction_of_ne_one hne s) hLs).differentiableAt.neg.mul
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s)).div
      differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Finset.mem_coe, Finset.mem_insert, mem_dirichletZeroFinset hne] at hmem
    rcases hmem with rfl | ⟨hL, hgt0, hlt1, _, _⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hL (by rw [him, abs_neg, abs_of_pos hT'_pos])
      · exact hno_zero s hL (by rw [him, abs_of_pos hT'_pos])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun s _ _ ↦ meromorphicAt_explicitIntegrand hne hx_pos s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s =
      TauCeti.Contour.residue F 0 -
        ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [Finset.sum_insert (by simp [mem_dirichletZeroFinset hne]),
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul]
    have hsub_box :
        dirichletZeroFinset χ (-T') T' ⊆ dirichletZeroFinset χ (-(T' + 1)) (T' + 1) := fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
      exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, by linarith, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ dirichletZeroFinset χ (-(T' + 1)) (T' + 1),
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          -((dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hL, hgt0, hlt1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne (abs_le.mpr ⟨hlo, hhi⟩) (hno_zero ρ hL)
        have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩), one_mul,
          residue_explicitIntegrand_of_ne_zero hne hx_pos hρ0]
        ring
      · intro ρ hρ hnot
        obtain ⟨hL, hgt0, hlt1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot ((mem_dirichletZeroFinset hne).mpr
            ⟨hL, hgt0, hlt1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
        have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2]
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
    rw [hsum_zeros, Finset.sum_neg_distrib]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
  rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * I)) fun t _ ↦ by
    simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]]
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_right : I * (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
      2 * (π : ℂ) * I * (TauCeti.Contour.residue F 0 -
        ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
      ((∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
       (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
       I * ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hres' :
        (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) +
        I * (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * (TauCeti.Contour.residue F 0 -
          ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
            (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) := by
      simpa only [smul_eq_mul, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] using hres
    linear_combination hres'
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI_right
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

/-- For `3 ≤ q`, `2 ≤ x`, and `0 < u ≤ 6 * x`, `Real.log (q * u) ≤ 2 * Real.log (q * x)`. -/
private lemma log_q_mul_le_two_mul_log_qx {q : ℕ} {x u : ℝ} (hq : 3 ≤ q) (hx : 2 ≤ x)
    (hu0 : 0 < u) (hu : u ≤ 6 * x) : Real.log ((q : ℝ) * u) ≤ 2 * Real.log ((q : ℝ) * x) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h6 : (6 : ℝ) ≤ (q : ℝ) * x := by nlinarith
  have hle : (q : ℝ) * u ≤ ((q : ℝ) * x) ^ (2 : ℕ) := by
    calc (q : ℝ) * u ≤ (q : ℝ) * (6 * x) := by gcongr
      _ = 6 * ((q : ℝ) * x) := by ring
      _ ≤ ((q : ℝ) * x) * ((q : ℝ) * x) := by gcongr
      _ = ((q : ℝ) * x) ^ (2 : ℕ) := by ring
  exact (Real.log_le_log (by positivity) hle).trans_eq (by rw [Real.log_pow]; ring)

/-- Horizontal edge bound for the explicit-formula contour integral on `[-1/2, c] + y * I`. -/
private lemma norm_horizontal_explicitIntegrand_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x T y C_hor : ℝ}
    (hq3 : 3 ≤ q) (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x) (hyT : T ≤ |y|) (hC_hor : 0 < C_hor)
    (hlog_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        C_hor * (Real.log ((q : ℝ) * (T + 4))) ^ 2) :
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      4 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hc_le3 : c ≤ 3 := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
    linarith
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hlog_cmp := log_q_mul_le_two_mul_log_qx hq3 hx2 (by linarith : 0 < T + 4) (by linarith)
  have hbd_pt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
      ‖-logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I) *
        (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        4 * C_hor * Real.exp 1 * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := fun σ hσ ↦ by
    rw [Set.uIoc_of_le (by dsimp only [c]; linarith [div_pos one_pos hlogx_pos])] at hσ
    have hlog := hlog_bd σ hσ.1.le (hσ.2.trans hc_le3)
    have hpow_bd : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ x * Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, ← hxc]
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
    have hden_ge : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ :=
      hyT.trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I))
    have hsq : (Real.log ((q : ℝ) * (T + 4))) ^ 2 ≤ 4 * (Real.log ((q : ℝ) * x)) ^ 2 := by
      have : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
      nlinarith
    rw [norm_div, norm_mul, norm_neg]
    calc ‖logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I)‖ *
          ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ / ‖(σ : ℂ) + (y : ℂ) * I‖
        ≤ (C_hor * (Real.log ((q : ℝ) * (T + 4))) ^ 2) * (x * Real.exp 1) / T :=
          div_le_div₀ (by positivity)
            (mul_le_mul hlog hpow_bd (norm_nonneg _) (by positivity)) (by linarith) hden_ge
      _ ≤ (C_hor * (4 * (Real.log ((q : ℝ) * x)) ^ 2)) * (x * Real.exp 1) / T := by gcongr
      _ = 4 * C_hor * Real.exp 1 * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by ring
  have hlen : |c - (-1 / 2 : ℝ)| ≤ 2 + 1 / Real.log 2 := by
    rw [abs_of_nonneg (by dsimp only [c]; linarith [div_pos one_pos hlogx_pos])]; linarith
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt).trans <| by
    calc _ ≤ 4 * C_hor * Real.exp 1 * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) *
            (2 + 1 / Real.log 2) := by gcongr
      _ = 4 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) *
            (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by ring

/-- Left vertical edge bound for the explicit-formula contour integral on `-1/2 + [-T', T'] * I`. -/
private lemma norm_left_explicitIntegrand_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x T T' C_left : ℝ}
    (hq3 : 3 ≤ q) (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x)
    (hT'lo : T ≤ T') (hT'hi : T' ≤ T + 1) (hC_left : 0 < C_left)
    (hleft : ∀ y : ℝ,
      ‖logDeriv χ.LFunction ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
        C_left * Real.log ((q : ℝ) * (|y| + 4))) :
    ‖∫ y in (-T')..T',
        -logDeriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      32 * C_left * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hT'_pos : 0 < T' := by linarith
  have hlogqx_pos : 0 < Real.log ((q : ℝ) * x) := Real.log_pos (by nlinarith)
  have hcont : Continuous fun y : ℝ ↦ (2 : ℝ) / (1 + |y|) :=
    continuous_const.div (continuous_const.add continuous_abs)
      fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'
  have hle_int : ‖∫ y in (-T')..T',
        -logDeriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y in (-T')..T', (4 * C_left * Real.log ((q : ℝ) * x) * x ^ (-1 / 2 : ℝ)) *
        (2 / (1 + |y|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      ((continuous_const.mul hcont).intervalIntegrable _ _)
    filter_upwards with y hy
    have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
    have hlog_y := log_q_mul_le_two_mul_log_qx hq3 hx2
      (by linarith [abs_nonneg y] : 0 < |y| + 4) (by linarith)
    have hld : ‖logDeriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        2 * C_left * Real.log ((q : ℝ) * x) := by
      rw [show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by push_cast; ring]
      exact (hleft y).trans (by nlinarith)
    have hpow : ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ = x ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    have hden : (1 + |y|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
      have h1 : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        simpa [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] using
          Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      have h2 : |y| ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      linarith
    rw [norm_div, norm_mul, norm_neg, hpow]
    calc ‖logDeriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
          x ^ (-1 / 2 : ℝ) / ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖
        ≤ (2 * C_left * Real.log ((q : ℝ) * x)) * x ^ (-1 / 2 : ℝ) / ((1 + |y|) / 4) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = (4 * C_left * Real.log ((q : ℝ) * x) * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
          field_simp
  have hint_abs : ∫ y in (-T')..T', (2 : ℝ) / (1 + |y|) = 4 * Real.log (1 + T') := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T') 0) (hcont.intervalIntegrable 0 T')]
    have hpos_int : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) = 2 * Real.log (1 + T') := by
      rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ (2 : ℝ) * (1 + y)⁻¹) fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy; rw [abs_of_nonneg hy.1, div_eq_mul_inv],
        intervalIntegral.integral_const_mul]
      have hftc : ∫ y in (0 : ℝ)..T', (1 + y)⁻¹ = Real.log (1 + T') := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y : ℝ ↦ Real.log (1 + y)) (f' := fun y : ℝ ↦ (1 + y)⁻¹)
          (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := (hasDerivAt_id y).const_add 1
            simpa using h1.log (by linarith [hy.1]))
          ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            change (1 : ℝ) + y ≠ 0; linarith [hy.1])).intervalIntegrable
        simpa using h
      rw [hftc]
    have hneg_int : ∫ y in (-T')..(0 : ℝ), (2 : ℝ) / (1 + |y|) =
        ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) := by
      simpa only [neg_zero, abs_neg] using
        (intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|))
          (a := 0) (b := T')).symm
    rw [hneg_int, hpos_int]; ring
  rw [intervalIntegral.integral_const_mul, hint_abs] at hle_int
  have hlog1T : Real.log (1 + T') ≤ 2 * Real.log ((q : ℝ) * x) :=
    (Real.log_le_log (by linarith) (by nlinarith : 1 + T' ≤ (q : ℝ) * (1 + T'))).trans
      (log_q_mul_le_two_mul_log_qx hq3 hx2 (by linarith) (by linarith))
  have hxm : x ^ (-1 / 2 : ℝ) ≤ x / T :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)).trans
      ((one_le_div (by linarith)).mpr hTx)
  have hlog1T_nn : 0 ≤ Real.log (1 + T') := Real.log_nonneg (by linarith)
  exact hle_int.trans <| by
    calc (4 * C_left * Real.log ((q : ℝ) * x) * x ^ (-1 / 2 : ℝ)) * (4 * Real.log (1 + T'))
        ≤ (4 * C_left * Real.log ((q : ℝ) * x) * (x / T)) *
            (4 * (2 * Real.log ((q : ℝ) * x))) := by gcongr
      _ = 32 * C_left * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by ring

/-- Bound on the zero-sum shift between heights `T` and `T' ∈ [T, T + 1]`. -/
private lemma norm_zero_sum_sdiff_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x T T' C_cnt : ℝ} (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x)
    (hT'hi : T' ≤ T + 1) (hC_cnt : 0 < C_cnt)
    (hcnt : ∀ u : ℝ, (dirichletZeroCount χ (u - 1) (u + 1) : ℝ) ≤
      C_cnt * Real.log ((q : ℝ) * (|u| + 4))) :
    ‖∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      4 * C_cnt * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
  classical
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hx_pos : 0 < x := by linarith
  have hlogqx_ge1 : (1 : ℝ) ≤ Real.log ((q : ℝ) * x) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))
  have hsub_bands :
      dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T ⊆
        dirichletZeroFinset χ (T - 1) (T + 1) ∪ dirichletZeroFinset χ (-T - 1) (-T + 1) := by
    intro ρ hρ
    obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hT'
    rw [Finset.mem_union, mem_dirichletZeroFinset hne, mem_dirichletZeroFinset hne]
    by_cases hgt : T < ρ.im
    · left; exact ⟨hL, h0, h1, by linarith, by linarith⟩
    · right
      have hlt : ρ.im < -T := by
        by_contra hge; push Not at hge
        exact hnotT ((mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, hge, le_of_not_gt hgt⟩)
      exact ⟨hL, h0, h1, by linarith, by linarith⟩
  have hcnt_sum :
      ((∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
          dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤ 4 * C_cnt * Real.log ((q : ℝ) * x) := by
    have hunion : ∑ ρ ∈ dirichletZeroFinset χ (T - 1) (T + 1) ∪
          dirichletZeroFinset χ (-T - 1) (-T + 1), dirichletZeroOrder χ ρ ≤
        dirichletZeroCount χ (T - 1) (T + 1) + dirichletZeroCount χ (-T - 1) (-T + 1) :=
      sum_union_dirichletZeroOrder_le χ (T - 1) (T + 1) (-T - 1) (-T + 1)
    have hnat := (Finset.sum_le_sum_of_subset hsub_bands).trans hunion
    have hlog_cmp := log_q_mul_le_two_mul_log_qx hq3 hx2 (by linarith : 0 < T + 4) (by linarith)
    have hc1 := hcnt T; rw [abs_of_nonneg (by linarith)] at hc1
    have hc2 := hcnt (-T); rw [abs_neg, abs_of_nonneg (by linarith)] at hc2
    have hcast :
        ((∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
            dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤
          (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) +
          (dirichletZeroCount χ (-T - 1) (-T + 1) : ℝ) := by exact_mod_cast hnat
    nlinarith
  calc ‖∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
      ≤ ∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
          (dirichletZeroOrder χ ρ : ℝ) * (x / T) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
          obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
          obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hT'
          have him_gt : T < |ρ.im| := by
            by_contra hle; push Not at hle
            exact hnotT ((mem_dirichletZeroFinset hne).mpr
              ⟨hL, h0, h1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
          have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) h1.le).trans_eq (Real.rpow_one x)
          rw [norm_mul, norm_div, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hx_pos.le hpow (by linarith) (him_gt.le.trans (Complex.abs_im_le_norm ρ)))
            (Nat.cast_nonneg _))
    _ = ((∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
          dirichletZeroOrder χ ρ : ℕ) : ℝ) * (x / T) := by rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ (4 * C_cnt * Real.log ((q : ℝ) * x)) * (x / T) := by gcongr
    _ ≤ (4 * C_cnt * (Real.log ((q : ℝ) * x)) ^ 2) * (x / T) := by
        have : Real.log ((q : ℝ) * x) ≤ (Real.log ((q : ℝ) * x)) ^ 2 := by nlinarith
        gcongr
    _ = 4 * C_cnt * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by ring

/-- **Truncated explicit formula for `psiZero` isolating the exact `s = 0` residue**:
for every primitive nonprincipal character `χ : DirichletCharacter ℂ q` and all `2 ≤ T ≤ x`,
the difference between `psiZero x χ + ∑_{|Im ρ| ≤ T} m_ρ * (x ^ ρ / ρ)` and the residue of
`-logDeriv χ.LFunction z * x ^ z / z` at `z = 0` has norm `≤ C * (x / T * (log (q * x)) ^ 2)`. -/
theorem exists_psiZero_sub_residue_zero_truncated_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T → T ≤ x →
        ‖psiZero x χ +
          ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
            (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
          TauCeti.Contour.residue
            (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0‖ ≤
          C * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
  classical
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_twist_vonMangoldt_error_le
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_horizontal_line_logDeriv_LFunction_le
  obtain ⟨C_left, hC_left, hleft⟩ := exists_norm_logDeriv_LFunction_neg_half_le
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_two : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ)
  have hC_two_nn : 0 ≤ C_two :=
    tsum_nonneg fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set C_hor' : ℝ := C_hor + C_two / (Real.log 2) ^ 2
  set C_h : ℝ := (2 * (4 * C_hor' * Real.exp 1 * (2 + 1 / Real.log 2))) / (2 * π)
  set C_l : ℝ := (32 * C_left) / (2 * π)
  set C_tot : ℝ := 2 * C_per + C_h + C_l + 4 * C_cnt
  refine ⟨C_tot, by positivity, fun q _ χ hχ hne x T hx2 hT hTx ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogqx_ge1 : (1 : ℝ) ≤ Real.log ((q : ℝ) * x) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))
  have hlogx_le_qx : Real.log x ≤ Real.log ((q : ℝ) * x) := Real.log_le_log hx_pos (by nlinarith)
  have hlogx_le_sq : Real.log x ≤ x / T * (Real.log ((q : ℝ) * x)) ^ 2 := by
    have : (1 : ℝ) ≤ x / T := (one_le_div (by linarith)).mpr hTx
    nlinarith
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor χ hχ hne T hT
  have hT'_pos : 0 < T' := by linarith
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T')..T', (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t
  have hper_T : ‖I_per - psiZero x χ‖ ≤ 2 * C_per * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
    have h1 := hper χ x T' hx2 (by linarith)
    have h2 : x * (Real.log x) ^ 2 / T' ≤ x / T * (Real.log ((q : ℝ) * x)) ^ 2 := by
      have hsq : (Real.log x) ^ 2 ≤ (Real.log ((q : ℝ) * x)) ^ 2 := by gcongr
      calc x * (Real.log x) ^ 2 / T' ≤ x * (Real.log x) ^ 2 / T := by gcongr
        _ = x / T * (Real.log x) ^ 2 := by ring
        _ ≤ x / T * (Real.log ((q : ℝ) * x)) ^ 2 := by gcongr
    exact h1.trans (by nlinarith)
  have hdiv_res := rect_contour_shift_explicitIntegrand hχ hne hx_pos hc_gt1 hT'_pos hno_zero
  have hlogT_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (T + 4)) :=
    Real.log_le_log zero_lt_two (by nlinarith)
  have hhor_ext : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv χ.LFunction ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 ∧
      ‖logDeriv χ.LFunction ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)‖ ≤
        C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := fun σ hσlo _ ↦ by
    have hsq_nn : 0 ≤ (Real.log ((q : ℝ) * (T + 4))) ^ 2 := sq_nonneg _
    rcases le_or_gt σ 2 with hle2 | hgt2
    · obtain ⟨htop, hbot⟩ := hhor_bd σ (by linarith) hle2
      rw [show (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I by push_cast; ring]
      have hC_le : C_hor ≤ C_hor' := by
        dsimp only [C_hor']; linarith [div_nonneg hC_two_nn (sq_nonneg (Real.log 2))]
      exact ⟨htop.trans (by gcongr), hbot.trans (by gcongr)⟩
    · have hC2_le : C_two ≤ C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by
        have hsq : (Real.log 2) ^ 2 ≤ (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by gcongr
        calc C_two = (C_two / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hlog2.ne']
          _ ≤ (C_two / (Real.log 2) ^ 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by gcongr
          _ ≤ C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by dsimp only [C_hor']; nlinarith
      exact ⟨(norm_logDeriv_LFunction_le_of_two_le_re χ (by simp; linarith)).trans hC2_le,
        (norm_logDeriv_LFunction_le_of_two_le_re χ (by simp; linarith)).trans hC2_le⟩
  have hI_top : ‖I_top‖ ≤
      4 * C_hor' * Real.exp 1 * (2 + 1 / Real.log 2) * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) :=
    norm_horizontal_explicitIntegrand_le χ hq3 hx2 hT hTx
      (by rwa [abs_of_pos hT'_pos]) (by positivity) (fun σ h1 h2 ↦ (hhor_ext σ h1 h2).1)
  have hI_bot : ‖I_bot‖ ≤
      4 * C_hor' * Real.exp 1 * (2 + 1 / Real.log 2) * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) :=
    norm_horizontal_explicitIntegrand_le χ hq3 hx2 hT hTx
      (by rwa [abs_neg, abs_of_pos hT'_pos]) (by positivity) (fun σ h1 h2 ↦ (hhor_ext σ h1 h2).2)
  have hI_left : ‖I_left‖ ≤ 32 * C_left * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) :=
    norm_left_explicitIntegrand_le χ hq3 hx2 hT hTx hT'lo hT'hi hC_left (hleft χ hχ hne)
  have hshift_bd := norm_zero_sum_sdiff_le hne hx2 hT hTx hT'hi hC_cnt (hcnt χ hχ hne)
  have hsub_T : dirichletZeroFinset χ (-T) T ⊆ dirichletZeroFinset χ (-T') T' := fun ρ hρ ↦ by
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
    exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, by linarith, by linarith⟩
  have hsplit_Z :
      ∑ ρ ∈ dirichletZeroFinset χ (-T') T', (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) =
      (∑ ρ ∈ dirichletZeroFinset χ (-T) T, (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
      (∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) :=
    (Finset.sum_sdiff hsub_T).symm.trans (add_comm _ _)
  have hdiff_id : psiZero x χ +
      ∑ ρ ∈ dirichletZeroFinset χ (-T) T, (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
      TauCeti.Contour.residue F 0 =
      -(I_per - psiZero x χ) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) -
      ∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    linear_combination hdiv_res - hsplit_Z
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hedges : (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ ≤
      (C_h + C_l) * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
    have h1 : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ :=
      (norm_add_le _ _).trans <| by
        rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le I_top I_bot
    calc (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖
        ≤ (2 * π)⁻¹ * ((2 * (4 * C_hor' * Real.exp 1 * (2 + 1 / Real.log 2)) + 32 * C_left) *
            (x / T * (Real.log ((q : ℝ) * x)) ^ 2)) := by gcongr; linarith
      _ = (C_h + C_l) * (x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by dsimp only [C_h, C_l]; ring
  rw [hdiff_id]
  have htri : ‖-(I_per - psiZero x χ) + (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) -
      ∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      ‖I_per - psiZero x χ‖ + (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ +
      ‖∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_mul, hnorm_2piI])
  dsimp only [C_tot]; linarith

/-- **Truncated explicit formula for `DirichletCharacter.psiZero`**:
there exists an absolute constant `C > 0` such that for every primitive nonprincipal character
`χ : DirichletCharacter ℂ q` and all `2 ≤ T ≤ x`,
`‖psiZero x χ + ∑_{|Im ρ| ≤ T} m_ρ * (x ^ ρ / ρ)‖ ≤
  C * (log x + log q + ∑_{|Im ρ| ≤ 1} m_ρ / ‖ρ‖ + x / T * (log (q * x)) ^ 2)`. -/
theorem exists_psiZero_truncated_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T → T ≤ x →
        ‖psiZero x χ +
          ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
            (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          C * (Real.log x + Real.log (q : ℝ) +
            ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
              (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
            x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
  obtain ⟨C₁, hC₁, hexp⟩ := exists_psiZero_sub_residue_zero_truncated_explicit_formula
  obtain ⟨C₂, hC₂, hres0⟩ := exists_norm_residue_explicitIntegrand_zero_le
  refine ⟨C₁ + C₂, by positivity, fun q _ χ hχ hne x T hx2 hT hTx ↦ ?_⟩
  have h1 := hexp q χ hχ hne x T hx2 hT hTx
  have h2 := hres0 χ hχ hne x hx2
  have htri := norm_add_le
    (psiZero x χ + ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
      (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
      TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0)
    (TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0)
  rw [sub_add_cancel] at htri
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hnn1 : 0 ≤ Real.log x + Real.log (q : ℝ) +
      ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
    add_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hnn2 : 0 ≤ x / T * (Real.log ((q : ℝ) * x)) ^ 2 := by positivity
  nlinarith

/-- **Truncated explicit formula for `psiTwist`**:
there exists an absolute constant `C > 0` such that for every primitive nonprincipal character
`χ : DirichletCharacter ℂ q` and all `2 ≤ T ≤ x`,
`‖psiTwist χ x + ∑_{|Im ρ| ≤ T} m_ρ * (x ^ ρ / ρ)‖ ≤
  C * (log x + log q + ∑_{|Im ρ| ≤ 1} m_ρ / ‖ρ‖ + x / T * (log (q * x)) ^ 2)`. -/
theorem exists_psiTwist_truncated_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T → T ≤ x →
        ‖psiTwist χ x +
          ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
            (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          C * (Real.log x + Real.log (q : ℝ) +
            ∑ ρ ∈ dirichletZeroFinset χ (-1) 1,
              (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ +
            x / T * (Real.log ((q : ℝ) * x)) ^ 2) := by
  obtain ⟨C, hC, hzero⟩ := exists_psiZero_truncated_explicit_formula
  refine ⟨C + 1, by positivity, fun q _ χ hχ hne x T hx2 hT hTx ↦ ?_⟩
  have h1 := hzero q χ hχ hne x T hx2 hT hTx
  have h2 := norm_psiTwist_sub_psiZero_le (x := x) (by linarith) χ
  have htri := norm_add_le (psiTwist χ x - psiZero x χ)
    (psiZero x χ + ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
      (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
  rw [show psiTwist χ x - psiZero x χ + (psiZero x χ +
      ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) =
      psiTwist χ x + ∑ ρ ∈ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) by ring] at htri
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hsum_nn : 0 ≤ ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfrac_nn : 0 ≤ x / T * (Real.log ((q : ℝ) * x)) ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2304_13605
