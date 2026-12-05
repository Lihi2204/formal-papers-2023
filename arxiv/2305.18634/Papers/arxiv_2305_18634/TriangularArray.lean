module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.TriangularArrayBounds

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Triangular Array Power Limit for $L^*_\alpha(\nu, 0)$

Formalization of Theorem 3 (`thrm: conv of powers`) in Grabchak and Zhang (`arXiv:2305.18634`):
if $X_1, X_2, \dots$ are i.i.d. on $[0, 1]$ with $\mathbb{P}(X_1 > x) = (1 - x)^\alpha \ell(1 - x)$
for $\alpha > 0$ and $\ell$ slowly varying at $0$ and bounded away from $0$ and $\infty$ on
compact subsets of $(0, 1]$, $T_1, T_2, \dots \stackrel{\mathrm{iid}}{\sim} \nu_0$ is independent
of $(X_i)$ with $\mathbb{E}\|T_1\|^\gamma < \infty$ for some $\gamma \in (0, 1)$, and
$N_n n^{-\alpha} \ell(1/n) \to c \in (0, \infty)$, then
$$A_n = \sum_{i=1}^{N_n} X_i^n T_i \stackrel{d}{\longrightarrow} A_\infty \sim L^*_\alpha(\nu, 0),
\qquad \nu(\mathrm{d}x) = \alpha c \mathbf{1}_{[\|x\| > 0]} \nu_0(\mathrm{d}x).$$

## Main declarations

- `Papers.«arxiv-2305.18634».tendsto_mul_charFun_sub_one`:
  convergence of scaled single-summand characteristic increments to the $L^*_\alpha(\nu, 0)$ CGF.
- `Papers.«arxiv-2305.18634».thrm_conv_of_powers`:
  weak convergence of $A_n$ to $L^*_\alpha(\nu, 0)$ (Theorem 3).

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 194–209 (`thrm: conv of powers`).
- `GrabchakZhangArXiv.tex` lines 455–509 (Proof of Theorem 3, `eq: log bound`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-- Convergence of the scaled single-summand characteristic increment
$N_n (\mathbb{E}[e^{i \langle z, X_1^n T_1 \rangle}] - 1)$ to the cumulant generating function
of $L^*_\alpha(\nu, 0)$ with $\nu = \alpha c \mathbf{1}_{[\|x\| > 0]} \nu_0$. -/
theorem tendsto_mul_charFun_sub_one {d : ℕ} {α c γ : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVaryingAtZero ℓ)
    (hℓ_compact : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ ℓ u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ u ≤ M))
    {μ_X : Measure ℝ} [IsProbabilityMeasure μ_X]
    (hμ_X_supp : μ_X (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ_X_tail : ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ (1 - x))
    {ν₀ : Measure (Vec d)} [IsProbabilityMeasure ν₀]
    (hγ_int : Integrable (fun x : Vec d ↦ ‖x‖ ^ γ) ν₀)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 c))
    (z : Vec d) :
    Tendsto (fun n : ℕ ↦ (N n : ℂ) *
      (charFun ((μ_X.prod ν₀).map (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2)) z - 1))
      atTop
      (𝓝 (finVarInfDivCgf (bdlmMeasure α (ENNReal.ofReal (α * c) •
        ν₀.restrict {x : Vec d | 0 < ‖x‖})) 0 z)) := by
  obtain ⟨ℓ', hℓ'_meas, hℓ'_eq, hℓ'_sv, hℓ'_comp, hℓ'_tail⟩ :=
    exists_measurable_sv_eq_on_Ioc hℓ hℓ_compact hμ_X_tail
  have htail' := hℓ'_tail hα
  have hN' : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-α) * ℓ' ((n : ℝ)⁻¹)) atTop (𝓝 c) := by
    refine hN.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_mem : (n : ℝ)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hn_pos, inv_le_one_of_one_le₀
      (by exact_mod_cast hn)⟩
    rw [hℓ'_eq _ hn_mem]
  obtain ⟨C, hC_pos, hpotter⟩ :=
    potter_bound_tail_power hα hc hℓ'_sv hℓ'_meas hℓ'_comp htail' hN'
  obtain ⟨K_dom, hK_pos, hdom_ev⟩ :=
    tendsto_tail_integral_bounds_aux hα hc hγ0 hγ1 hℓ'_sv hℓ'_meas hℓ'_comp hμ_X_supp htail' hN'
  let S : Set (Vec d) := {x : Vec d | 0 < ‖x‖}
  have hcgf := finVarInfDivCgf_bdlm_eq_tail_integral hα hc.le hγ0 hγ1 hγ_int z
  rw [hcgf]
  have hset_eq : ∫ y in S, ∫ s in Ioo (0 : ℝ) 1, ((c * (-Real.log s) ^ α : ℝ) : ℂ) *
      (((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)) ∂volume ∂ν₀ =
      ∫ y, ∫ s in Ioo (0 : ℝ) 1, ((c * (-Real.log s) ^ α : ℝ) : ℂ) *
      (((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)) ∂volume ∂ν₀ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hy0 : y = 0 := norm_le_zero_iff.mp (not_lt.mp (by simpa [S] using hy))
    simp [hy0]
  rw [hset_eq]
  let F : ℕ → Vec d → ℂ := fun n y ↦
    (N n : ℂ) * ∫ x, (Complex.exp (((⟪z, y⟫ * x ^ n : ℝ) : ℂ) * Complex.I) - 1) ∂μ_X
  let f : Vec d → ℂ := fun y ↦ ∫ s in Ioo (0 : ℝ) 1, ((c * (-Real.log s) ^ α : ℝ) : ℂ) *
    (((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I))
  have hF_eq : ∀ n : ℕ, (N n : ℂ) *
      (charFun ((μ_X.prod ν₀).map (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2)) z - 1) =
      ∫ y, F n y ∂ν₀ := by
    intro n
    have hm_map : Measurable (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2) :=
      (measurable_fst.pow_const n).smul measurable_snd
    have hcont : Continuous (fun x : Vec d ↦ Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)) := by
      fun_prop
    rw [charFun_apply, integral_map hm_map.aemeasurable hcont.aestronglyMeasurable]
    have h1 : (1 : ℂ) = ∫ _, (1 : ℂ) ∂(μ_X.prod ν₀) := by simp
    have hint_prod : Integrable (fun p : ℝ × Vec d ↦
        Complex.exp ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I) - 1) (μ_X.prod ν₀) := by
      refine Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun p ↦ ?_)
      calc ‖Complex.exp ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [Complex.norm_exp, show ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I).re = 0 by simp,
              Real.exp_zero, norm_one]; norm_num
    have hint_exp : Integrable (fun p : ℝ × Vec d ↦
        Complex.exp ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I)) (μ_X.prod ν₀) := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Complex.norm_exp, show ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I).re = 0 by simp,
        Real.exp_zero]
    conv_lhs =>
      rw [h1, ← integral_sub hint_exp (integrable_const (1 : ℂ))]
    have hcongr_fn : (fun p : ℝ × Vec d ↦
        Complex.exp ((⟪(p.1 ^ n) • p.2, z⟫ : ℂ) * Complex.I) - 1) =
        fun p : ℝ × Vec d ↦ Complex.exp (((⟪z, p.2⟫ * p.1 ^ n : ℝ) : ℂ) * Complex.I) - 1 := by
      ext p
      congr 2
      simp only [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm p.2 z,
        mul_comm]
    have hswap := integral_prod_symm (fun p : ℝ × Vec d ↦
      Complex.exp (((⟪z, p.2⟫ * p.1 ^ n : ℝ) : ℂ) * Complex.I) - 1) (hcongr_fn ▸ hint_prod)
    rw [hcongr_fn, hswap, ← integral_const_mul]
  simp_rw [hF_eq]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpotter.and hdom_ev)
  have hshift : Tendsto (fun k : ℕ ↦ ∫ y, F (k + N₀) y ∂ν₀) atTop (𝓝 (∫ y, f y ∂ν₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun y : Vec d ↦ K_dom * ‖z‖ ^ γ * ‖y‖ ^ γ)
      ?_ ?_ ?_ ?_
    · intro k
      have hint_g : Integrable (fun p : ℝ × Vec d ↦
          Complex.exp (((⟪z, p.2⟫ * p.1 ^ (k + N₀) : ℝ) : ℂ) * Complex.I) - 1)
          (μ_X.prod ν₀) := by
        refine Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun p ↦ ?_)
        calc ‖Complex.exp (((⟪z, p.2⟫ * p.1 ^ (k + N₀) : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ ‖Complex.exp (((⟪z, p.2⟫ * p.1 ^ (k + N₀) : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by
              rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im]
              simp; norm_num
      exact (hint_g.integral_prod_right).aestronglyMeasurable.const_mul _
    · simpa [mul_assoc] using hγ_int.const_mul (K_dom * ‖z‖ ^ γ)
    · intro k
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hn : N₀ ≤ k + N₀ := Nat.le_add_left N₀ k
      have hdom_y := (hN₀ (k + N₀) hn).2 ⟪z, y⟫ (‖z‖ * ‖y‖)
        (mul_nonneg (norm_nonneg z) (norm_nonneg y))
      have hM : ‖z‖ * ‖y‖ ≥ |⟪z, y⟫| := abs_real_inner_le_norm z y
      have hdom_le : (N (k + N₀) : ℝ) *
          ∫ x, ‖Complex.exp (((⟪z, y⟫ * x ^ (k + N₀) : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X ≤
          K_dom * (‖z‖ * ‖y‖) ^ γ := by
        rcases hdom_y with h1 | h2
        · exact h1
        · linarith
      calc ‖F (k + N₀) y‖
          = (N (k + N₀) : ℝ) *
              ‖∫ x, (Complex.exp (((⟪z, y⟫ * x ^ (k + N₀) : ℝ) : ℂ) * Complex.I) - 1) ∂μ_X‖ := by
            dsimp [F]; rw [norm_mul, Complex.norm_natCast]
        _ ≤ (N (k + N₀) : ℝ) *
              ∫ x, ‖Complex.exp (((⟪z, y⟫ * x ^ (k + N₀) : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
        _ ≤ K_dom * (‖z‖ * ‖y‖) ^ γ := hdom_le
        _ = K_dom * ‖z‖ ^ γ * ‖y‖ ^ γ := by
            rw [Real.mul_rpow (norm_nonneg z) (norm_nonneg y), mul_assoc]
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hsupp : ∀ᵐ x ∂μ_X, x ∈ Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hμ_X_supp
      have hF_rw : ∀ n ≥ 1, F n y = ∫ s in Ioo (0 : ℝ) 1,
          ((N n : ℝ) * μ_X.real (Ioi (s ^ ((n : ℝ)⁻¹))) : ℂ) *
            (((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)) := by
        intro n hn
        let g : ℝ → ℂ := fun s ↦ ((⟪z, y⟫ : ℂ) * Complex.I) *
          Complex.exp (((⟪z, y⟫ * s : ℝ) : ℂ) * Complex.I)
        let G : ℝ × ℝ → ℂ := fun p ↦ (Ioi p.2).indicator (fun _ ↦ g p.2) (p.1 ^ n)
        have hG_meas : Measurable G := by
          have hs : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 ^ n} :=
            measurableSet_lt measurable_snd (measurable_fst.pow_const n)
          have heq : G = {p : ℝ × ℝ | p.2 < p.1 ^ n}.indicator (fun p ↦ g p.2) := by
            ext ⟨a, b⟩; by_cases h : b < a ^ n <;> simp [G, h]
          rw [heq]
          exact ((by fun_prop : Continuous (fun p : ℝ × ℝ ↦ g p.2)).measurable).indicator hs
        have hG_int : Integrable G (μ_X.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
          refine Integrable.of_bound hG_meas.aestronglyMeasurable |⟪z, y⟫| ?_
          refine Filter.Eventually.of_forall fun ⟨x, s⟩ ↦ ?_
          dsimp [G, g]
          by_cases h : s < x ^ n
          · rw [Set.indicator_of_mem (mem_Ioi.mpr h), norm_mul, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_exp,
              show (((⟪z, y⟫ * s : ℝ) : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
          · rw [Set.indicator_of_notMem (mem_Ioi.not.mpr h), norm_zero]; exact abs_nonneg _
        have hinner_eq : (fun x ↦ Complex.exp (((⟪z, y⟫ * x ^ n : ℝ) : ℂ) * Complex.I) - 1) =ᵐ[μ_X]
            fun x ↦ ∫ s in Ioo (0 : ℝ) 1, G (x, s) := by
          filter_upwards [hsupp] with x hx
          exact exp_mul_I_sub_one_eq_integral_Ioo ⟪z, y⟫ (pow_nonneg hx.1 n)
            (pow_le_one₀ hx.1 hx.2)
        have houter : F n y = (N n : ℂ) * ∫ s in Ioo (0 : ℝ) 1, ∫ x, G (x, s) ∂μ_X := by
          dsimp [F]
          rw [integral_congr_ae hinner_eq, integral_integral_swap (f := fun x s ↦ G (x, s)) hG_int]
        rw [houter, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have htail_s : (fun x ↦ G (x, s)) =ᵐ[μ_X]
            (Ioi (s ^ ((n : ℝ)⁻¹))).indicator (fun _ ↦ g s) := by
          filter_upwards [hsupp] with x hx
          dsimp [G]
          by_cases hxr : s ^ ((n : ℝ)⁻¹) < x
          · have hxn : s < x ^ n := (rpow_nat_inv_lt_iff hs.1 hx.1 hn).mpr hxr
            rw [Set.indicator_of_mem (mem_Ioi.mpr hxn), Set.indicator_of_mem (mem_Ioi.mpr hxr)]
          · have hxn : ¬ s < x ^ n := fun h ↦ hxr ((rpow_nat_inv_lt_iff hs.1 hx.1 hn).mp h)
            rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hxn),
              Set.indicator_of_notMem (mem_Ioi.not.mpr hxr)]
        rw [integral_congr_ae htail_s, integral_indicator measurableSet_Ioi, setIntegral_const,
          Complex.real_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        have hsy : ⟪z, s • y⟫ = ⟪z, y⟫ * s := by rw [inner_smul_right, mul_comm]
        simp only [g, hsy]
      let M₁ := max N₀ 1
      have hshift_s : Tendsto (fun m : ℕ ↦ F (m + M₁) y) atTop (𝓝 (f y)) := by
        have hcongr_m : (fun m : ℕ ↦ F (m + M₁) y) = fun m : ℕ ↦ ∫ s in Ioo (0 : ℝ) 1,
            ((N (m + M₁) : ℝ) * μ_X.real (Ioi (s ^ (((m + M₁ : ℕ) : ℝ)⁻¹))) : ℂ) *
              (((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)) :=
          funext fun m ↦ hF_rw (m + M₁) (by omega)
        rw [hcongr_m]
        refine tendsto_integral_of_dominated_convergence (fun s : ℝ ↦
            C * ((-Real.log s) ^ (α / 2) + (-Real.log s) ^ (3 * α / 2)) * |⟪z, y⟫|) ?_ ?_ ?_ ?_
        · intro m
          have hanti : Antitone (fun x : ℝ ↦ μ_X.real (Ioi x)) := fun a b hab ↦
            measureReal_mono (Ioi_subset_Ioi hab)
          have hm1 : Measurable (fun s : ℝ ↦
              ((N (m + M₁) : ℝ) : ℂ) *
                (μ_X.real (Ioi (s ^ (((m + M₁ : ℕ) : ℝ)⁻¹))) : ℂ)) :=
            measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (hanti.measurable.comp (measurable_id.pow_const _)))
          have hm2 : Measurable (fun s : ℝ ↦
              ((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)) :=
            (by fun_prop : Continuous fun s : ℝ ↦
              ((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)).measurable
          exact (hm1.mul hm2).aestronglyMeasurable
        · have ha := integrableOn_neg_log_rpow_mul_rpow (p := α / 2) (q := 0) (by linarith)
            (by norm_num)
          have hb := integrableOn_neg_log_rpow_mul_rpow (p := 3 * α / 2) (q := 0) (by linarith)
            (by norm_num)
          have hint1 : IntegrableOn (fun r : ℝ ↦
              (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) (Ioo (0 : ℝ) 1) volume := by
            have hadd_eq : (fun r : ℝ ↦ (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) =
                (fun r ↦ (-Real.log r) ^ (α / 2) * r ^ (0 : ℝ)) +
                  fun r ↦ (-Real.log r) ^ (3 * α / 2) * r ^ (0 : ℝ) := by
              ext r; simp
            rw [hadd_eq]
            exact ha.add hb
          exact (hint1.const_mul C).mul_const |⟪z, y⟫|
        · intro m
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
          have hpot_m := (hN₀ (m + M₁) (by omega)).1 s hs
          have hnorm_g : ‖((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)‖ =
              |⟪z, y⟫| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
              Complex.norm_exp, show ((⟪z, s • y⟫ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero,
              mul_one]
          rw [norm_mul, hnorm_g, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
          exact mul_le_mul_of_nonneg_right hpot_m (abs_nonneg _)
        · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
          have hlim_coef : Tendsto (fun m : ℕ ↦
              (N (m + M₁) : ℝ) * μ_X.real (Ioi (s ^ (((m + M₁ : ℕ) : ℝ)⁻¹))))
              atTop (𝓝 (c * (-Real.log s) ^ α)) := by
            have h1 : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-α) * ℓ' ((n : ℝ)⁻¹))
                atTop (𝓝 c) := hN'
            have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (1 - s ^ ((n : ℝ)⁻¹))) ^ α)
                atTop (𝓝 ((-Real.log s) ^ α)) :=
              (tendsto_nat_mul_one_sub_rpow_inv hs.1 hs.2).rpow_const
                (Or.inl (neg_pos.mpr (Real.log_neg hs.1 hs.2)).ne')
            have h3 : Tendsto (fun n : ℕ ↦ ℓ' (1 - s ^ ((n : ℝ)⁻¹)) / ℓ' ((n : ℝ)⁻¹))
                atTop (𝓝 1) :=
              tendsto_slowlyVaryingAtZero_div hℓ'_sv hℓ'_meas hs.1 hs.2
            have hprod := ((h1.mul h2).mul h3).comp (tendsto_add_atTop_nat M₁)
            rw [mul_one] at hprod
            refine hprod.congr' ?_
            have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < ℓ' ((n : ℝ)⁻¹) := by
              have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
                tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
                  (eventually_gt_atTop 0).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)⟩
              exact hinv.eventually hℓ'_sv.eventually_pos
            filter_upwards [(tendsto_add_atTop_nat M₁).eventually (eventually_gt_atTop 0),
              (tendsto_add_atTop_nat M₁).eventually hpos_ev] with m hm hℓ_pos
            have hn_pos : (0 : ℝ) < ((m + M₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hm
            have hs_mem : s ^ (((m + M₁ : ℕ) : ℝ)⁻¹) ∈ Icc (0 : ℝ) 1 :=
              ⟨Real.rpow_nonneg hs.1.le _, (Real.rpow_lt_one hs.1.le hs.2
                (inv_pos.mpr hn_pos)).le⟩
            have hu_pos : 0 < 1 - s ^ (((m + M₁ : ℕ) : ℝ)⁻¹) := sub_pos.mpr
              (Real.rpow_lt_one hs.1.le hs.2 (inv_pos.mpr hn_pos))
            dsimp only [Function.comp_apply]
            have hℓ_ne : ℓ' (1 / ((m + M₁ : ℕ) : ℝ)) ≠ 0 := by
              simpa [one_div] using hℓ_pos.ne'
            rw [htail' _ hs_mem, Real.mul_rpow hn_pos.le hu_pos.le, Real.rpow_neg hn_pos.le]
            field_simp [hn_pos.ne', hℓ_pos.ne', hℓ_ne, (Real.rpow_pos_of_pos hn_pos α).ne']
          exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_coef).congr
            fun m ↦ by simp only [Function.comp_apply, Complex.ofReal_mul]).mul_const
            (((⟪z, y⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I))
      rw [← tendsto_add_atTop_iff_nat (k := M₁ - N₀)]
      refine hshift_s.congr fun k ↦ ?_
      have hkm : k + (M₁ - N₀) + N₀ = k + M₁ := by omega
      simp only [hkm]
  exact (tendsto_add_atTop_iff_nat N₀).mp hshift

private lemma tendsto_nat_pow_exp_of_tendsto {N : ℕ → ℕ} {c : ℕ → ℂ} {L : ℂ}
    (hN : Tendsto N atTop atTop)
    (hc : Tendsto (fun n ↦ (N n : ℂ) * (c n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (c n) ^ (N n)) atTop (𝓝 (Complex.exp L)) := by
  have hw0 : Tendsto (fun n ↦ c n - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ ((N n : ℂ))⁻¹) atTop (𝓝 0) := by
      have hR : Tendsto (fun n : ℕ ↦ ((N n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
      simpa only [Function.comp_apply, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hR).congr fun _ ↦ by simp
    have hmul := hinv.mul hc
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hn' : (N n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn']
  have hlog_err : Tendsto (fun n ↦ (N n : ℂ) * Complex.log (c n) - (N n : ℂ) * (c n - 1))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom_lim : Tendsto (fun n ↦ ‖(N n : ℂ) * (c n - 1)‖ * ‖c n - 1‖) atTop (𝓝 (‖L‖ * 0)) :=
      (hc.norm).mul (tendsto_zero_iff_norm_tendsto_zero.mp hw0)
    rw [mul_zero] at hdom_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hw0.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    have hlt : ‖c n - 1‖ < 1 / 2 := by simpa [dist_zero_right] using hn
    have hlog_bound := Complex.norm_log_one_add_sub_self_le (lt_trans hlt (by norm_num))
    rw [show 1 + (c n - 1) = c n by ring] at hlog_bound
    have hinv_le : (1 - ‖c n - 1‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    calc ‖(N n : ℂ) * Complex.log (c n) - (N n : ℂ) * (c n - 1)‖
        = ‖(N n : ℂ)‖ * ‖Complex.log (c n) - (c n - 1)‖ := by rw [← mul_sub, norm_mul]
      _ ≤ ‖(N n : ℂ)‖ * (‖c n - 1‖ ^ 2 * (1 - ‖c n - 1‖)⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left hlog_bound (norm_nonneg _)
      _ ≤ ‖(N n : ℂ)‖ * (‖c n - 1‖ ^ 2 * 2 / 2) := by gcongr
      _ = ‖(N n : ℂ) * (c n - 1)‖ * ‖c n - 1‖ := by rw [norm_mul]; ring
  have hlog_lim : Tendsto (fun n ↦ (N n : ℂ) * Complex.log (c n)) atTop (𝓝 L) := by
    have := hlog_err.add hc
    simpa using this
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
  filter_upwards [hw0.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn
  have hlt : ‖c n - 1‖ < 1 / 2 := by simpa [dist_zero_right] using hn
  have hc_ne : c n ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hlt
    norm_num at hlt
  dsimp only [Function.comp_apply]
  rw [Complex.exp_nat_mul, Complex.exp_log hc_ne]

private lemma iIndepFun_prod_of_indepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {T : ℕ → Ω → Vec d} (hT_indep : iIndepFun T P) (hT_meas : ∀ i, AEMeasurable (T i) P)
    (hXT : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, T i ω)) P := by
  rw [iIndepFun_iff_finset]
  intro S
  have hm_prod : ∀ i : S, AEMeasurable (fun ω ↦ (X i.1 ω, T i.1 ω)) P := fun i ↦
    (hX_meas i.1).prodMk (hT_meas i.1)
  change iIndepFun (fun (i : S) ω ↦ (X i.1 ω, T i.1 ω)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_prod]
  let e : (S → ℝ × Vec d) → (S → ℝ) × (S → Vec d) := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  let e_inv : (S → ℝ) × (S → Vec d) → (S → ℝ × Vec d) := fun p i ↦ (p.1 i, p.2 i)
  have he_meas : Measurable e :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have he_inv_meas : Measurable e_inv :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have he_inv_comp : e_inv ∘ e = id := by ext f i <;> rfl
  let μ₁ : Measure (S → ℝ) := Measure.pi (fun i : S ↦ P.map (X i.1))
  let μ₂ : Measure (S → Vec d) := Measure.pi (fun i : S ↦ P.map (T i.1))
  let μ_prod : Measure (S → ℝ × Vec d) :=
    Measure.pi (fun i : S ↦ P.map (fun ω ↦ (X i.1 ω, T i.1 ω)))
  have hX_S : iIndepFun (S.restrict X) P := (iIndepFun_iff_finset.mp hX_indep) S
  have hT_S : iIndepFun (S.restrict T) P := (iIndepFun_iff_finset.mp hT_indep) S
  have hmap_X : P.map (fun ω (i : S) ↦ X i.1 ω) = μ₁ :=
    hX_S.map_fun_eq_pi_map (fun i ↦ hX_meas i.1)
  have hmap_T : P.map (fun ω (i : S) ↦ T i.1 ω) = μ₂ :=
    hT_S.map_fun_eq_pi_map (fun i ↦ hT_meas i.1)
  have hXT_S : IndepFun (fun ω (i : S) ↦ X i.1 ω) (fun ω (i : S) ↦ T i.1 ω) P :=
    hXT.comp (Measurable.of_eval fun (i : S) ↦ measurable_pi_apply i.1)
      (Measurable.of_eval fun (i : S) ↦ measurable_pi_apply i.1)
  have hm_XS : AEMeasurable (fun ω (i : S) ↦ X i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.1
  have hm_TS : AEMeasurable (fun ω (i : S) ↦ T i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hT_meas i.1
  have hmap_XT : P.map (fun ω ↦ (fun i : S ↦ X i.1 ω, fun i : S ↦ T i.1 ω)) = μ₁.prod μ₂ := by
    rw [← hmap_X, ← hmap_T]
    exact (indepFun_iff_map_prod_eq_prod_map_map hm_XS hm_TS).mp hXT_S
  have hXT_i : ∀ i : S,
      P.map (fun ω ↦ (X i.1 ω, T i.1 ω)) = (P.map (X i.1)).prod (P.map (T i.1)) :=
    fun i ↦ (indepFun_iff_map_prod_eq_prod_map_map (hX_meas i.1) (hT_meas i.1)).mp
      (hXT.comp (measurable_pi_apply i.1) (measurable_pi_apply i.1))
  have hprod_pi_rect : ∀ (A : S → Set ℝ) (B : S → Set (Vec d)),
      (∀ i, MeasurableSet (A i)) → (∀ i, MeasurableSet (B i)) →
      (μ_prod.map e) ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
        μ₁ (Set.univ.pi A) * μ₂ (Set.univ.pi B) := by
    intro A B hA hB
    have hpre : e ⁻¹' ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
        Set.univ.pi (fun i : S ↦ A i ×ˢ B i) := by
      ext f; simp [e, Set.mem_pi, Set.mem_prod]; grind
    rw [Measure.map_apply he_meas ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi hB)),
      hpre, Measure.pi_pi _ _, Measure.pi_pi _ _, Measure.pi_pi _ _]
    simp_rw [hXT_i, Measure.prod_prod, Finset.prod_mul_distrib]
  have hprod_eq : μ₁.prod μ₂ = μ_prod.map e := by
    refine Measure.prod_eq fun U V hU hV ↦ ?_
    have hV_rect : ∀ (B : S → Set (Vec d)), (∀ i, MeasurableSet (B i)) →
        (μ_prod.map e) (U ×ˢ Set.univ.pi B) = μ₁ U * μ₂ (Set.univ.pi B) := by
      intro B hB
      let VB := Set.univ.pi B
      have hVB : MeasurableSet VB := MeasurableSet.univ_pi hB
      by_cases h0 : μ₂ VB = 0
      · have hle : (μ_prod.map e) (U ×ˢ VB) ≤ (μ_prod.map e) (Set.univ ×ˢ VB) :=
          measure_mono (Set.prod_mono_left (subset_univ U))
        have h1 : (μ_prod.map e) (Set.univ ×ˢ VB) = μ₁ Set.univ * μ₂ VB := by
          simpa using hprod_pi_rect (fun _ ↦ Set.univ) B (fun _ ↦ MeasurableSet.univ) hB
        rw [h0, mul_zero] at h1 ⊢
        exact le_antisymm (hle.trans h1.le) zero_le
      · have hne_top : μ₂ VB ≠ ⊤ := measure_ne_top μ₂ VB
        let M_left : Measure (S → ℝ) := Measure.ofMeasurable
          (fun W _ ↦ (μ₂ VB)⁻¹ * (μ_prod.map e) (W ×ˢ VB)) (by simp)
          (fun f hf hd ↦ by
            have himg : (⋃ i, f i) ×ˢ VB = ⋃ i, (f i ×ˢ VB) := Set.iUnion_prod_const
            rw [himg, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun p h1 h2 ↦
                Set.disjoint_left.mp (hd hij) (Set.mem_prod.mp h1).1 (Set.mem_prod.mp h2).1)
              (fun i ↦ (hf i).prod hVB), ENNReal.tsum_mul_left.symm])
        have hM_pi : μ₁ = M_left := Measure.pi_eq fun A hA ↦ by
          rw [Measure.ofMeasurable_apply _ (MeasurableSet.univ_pi hA),
            hprod_pi_rect A B hA hB, mul_comm (μ₁ _), ← mul_assoc,
            ENNReal.inv_mul_cancel h0 hne_top, one_mul, Measure.pi_pi]
        have hW := congrArg (fun m : Measure (S → ℝ) ↦ m U) hM_pi
        rw [Measure.ofMeasurable_apply U hU] at hW
        rw [hW, mul_right_comm, ENNReal.inv_mul_cancel h0 hne_top, one_mul]
    by_cases h0 : μ₁ U = 0
    · have hle : (μ_prod.map e) (U ×ˢ V) ≤ (μ_prod.map e) (U ×ˢ Set.univ) :=
        measure_mono (Set.prod_mono_right (subset_univ V))
      have h1 : (μ_prod.map e) (U ×ˢ Set.univ) = μ₁ U * μ₂ Set.univ := by
        simpa using hV_rect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
      rw [h0, zero_mul] at h1 ⊢
      exact le_antisymm (hle.trans h1.le) zero_le
    · have hne_top : μ₁ U ≠ ⊤ := measure_ne_top μ₁ U
      let M_right : Measure (S → Vec d) := Measure.ofMeasurable
        (fun W _ ↦ (μ₁ U)⁻¹ * (μ_prod.map e) (U ×ˢ W)) (by simp)
        (fun f hf hd ↦ by
          have himg : U ×ˢ (⋃ i, f i) = ⋃ i, (U ×ˢ f i) := Set.prod_iUnion
          rw [himg, measure_iUnion (fun i j hij ↦ Set.disjoint_left.mpr fun p h1 h2 ↦
              Set.disjoint_left.mp (hd hij) (Set.mem_prod.mp h1).2 (Set.mem_prod.mp h2).2)
            (fun i ↦ hU.prod (hf i)), ENNReal.tsum_mul_left.symm])
      have hM_pi : μ₂ = M_right := Measure.pi_eq fun B hB ↦ by
        rw [Measure.ofMeasurable_apply _ (MeasurableSet.univ_pi hB),
          hV_rect B hB, ← mul_assoc, ENNReal.inv_mul_cancel h0 hne_top, one_mul, Measure.pi_pi]
      have hV_eq := congrArg (fun m : Measure (S → Vec d) ↦ m V) hM_pi
      rw [Measure.ofMeasurable_apply V hV] at hV_eq
      rw [hV_eq, ← mul_assoc, ENNReal.mul_inv_cancel h0 hne_top, one_mul]
  have he_map1 : P.map (fun ω (i : S) ↦ (X i.1 ω, T i.1 ω)) =
      (P.map (fun ω ↦ (fun i : S ↦ X i.1 ω, fun i : S ↦ T i.1 ω))).map e_inv := by
    rw [AEMeasurable.map_map_of_aemeasurable he_inv_meas.aemeasurable
      ((aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.1).prodMk
        (aemeasurable_pi_iff.mpr fun i ↦ hT_meas i.1))]
    rfl
  rw [he_map1, hmap_XT, hprod_eq, Measure.map_map he_inv_meas he_meas,
    he_inv_comp, Measure.map_id]

/-- **Theorem 3** (`GrabchakZhangArXiv.tex` lines 203–209, `thrm: conv of powers`):
Triangular array weak convergence $A_n = \sum_{i=1}^{N_n} X_i^n T_i \stackrel{d}{\to} A_\infty$
with $A_\infty \sim L^*_\alpha(\nu, 0)$ where $\nu(\mathrm{d}x) = \alpha c \mathbf{1}_{[\|x\| > 0]}
\nu_0(\mathrm{d}x)$ (see `README.md#formalization-notes` for the missing factor $\alpha$ in the
paper statement). -/
theorem thrm_conv_of_powers {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α c γ : ℝ} (hα : 0 < α) (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVaryingAtZero ℓ)
    (hℓ_compact : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ ℓ u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ u ≤ M))
    {μ_X : Measure ℝ} [IsProbabilityMeasure μ_X]
    (hμ_X_supp : μ_X (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ_X_tail : ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ (1 - x))
    {ν₀ : Measure (Vec d)} [IsProbabilityMeasure ν₀]
    (hγ_int : Integrable (fun x : Vec d ↦ ‖x‖ ^ γ) ν₀)
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ_X P)
    {T : ℕ → Ω → Vec d} (hT_indep : iIndepFun T P) (hT_law : ∀ i, HasLaw (T i) ν₀ P)
    (hXT_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ T i ω) P)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 c)) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.range (N n), (X i ω ^ n) • T i ω) atTop
      (id : Vec d → Vec d) (fun _ ↦ P)
      (alphaStarLaw α (ENNReal.ofReal (α * c) • ν₀.restrict {x : Vec d | 0 < ‖x‖})
        (hasFiniteVarLevyMeasure_bdlmMeasure_smul_restrict hα hc.le hγ0 hγ1 hγ_int) 0) := by
  obtain ⟨ℓ', hℓ'_meas, hℓ'_eq, hℓ'_sv, _, _⟩ :=
    exists_measurable_sv_eq_on_Ioc hℓ hℓ_compact hμ_X_tail
  have h_N_atTop : Tendsto N atTop atTop := by
    let L : ℝ → ℝ := fun x ↦ ℓ' x⁻¹
    have hL : Asymptotics.IsSlowlyVarying L :=
      Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ'_sv
    have hL_meas : Measurable L := hℓ'_meas.comp measurable_inv
    have hq0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h1 := (hL.tendsto_rpow_neg_mul_nhds_zero hL_meas hα).comp tendsto_natCast_atTop_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_mem : (n : ℝ)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hn_pos, inv_le_one_of_one_le₀
        (by exact_mod_cast hn)⟩
      dsimp only [Function.comp_apply, L]
      rw [hℓ'_eq _ hn_mem]
    have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹) := by
      have hpos := (tendsto_natCast_atTop_atTop.eventually hL.eventually_pos).and
        (eventually_ge_atTop 1)
      filter_upwards [hpos] with n ⟨hLn, hn⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn_mem : (n : ℝ)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hn_pos, inv_le_one_of_one_le₀
        (by exact_mod_cast hn)⟩
      rw [← hℓ'_eq _ hn_mem]
      exact mul_pos (Real.rpow_pos_of_pos hn_pos _) hLn
    rw [tendsto_atTop_atTop]
    intro M
    let B : ℝ := max (M : ℝ) 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hN.eventually (Ioi_mem_nhds (half_lt_self hc)))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hq0.eventually (Iio_mem_nhds
      (div_pos (half_pos hc) hB)))
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp hq_pos
    refine ⟨max K₁ (max K₂ K₃), fun n hn ↦ ?_⟩
    have h1 := hK₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hK₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have h3 := hK₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have hN_real : (B : ℝ) < (N n : ℝ) := by
      have hmul : c / 2 < (N n : ℝ) * ((n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) := by
        simpa [mul_assoc] using h1
      have h2' : ((n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) * B < c / 2 := (lt_div_iff₀ hB).mp h2
      nlinarith
    have hMB : (M : ℝ) < (N n : ℝ) := (le_max_left (M : ℝ) 1).trans_lt hN_real
    exact Nat.le_of_lt (by exact_mod_cast hMB)
  have hprod_indep : iIndepFun (fun i ω ↦ (X i ω, T i ω)) P :=
    iIndepFun_prod_of_indepFun hX_indep (fun i ↦ (hX_law i).aemeasurable)
      hT_indep (fun i ↦ (hT_law i).aemeasurable) hXT_indep
  have hA_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range (N n), (X i ω ^ n) • T i ω) P := fun n ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((hX_law i).aemeasurable.pow_const n).smul (hT_law i).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hA_meas aemeasurable_id fun z ↦ ?_
  rw [Measure.map_id, charFun_alphaStarLaw_eq_exp]
  have hchar_eq : ∀ n : ℕ,
      charFun (P.map (fun ω ↦ ∑ i ∈ Finset.range (N n), (X i ω ^ n) • T i ω)) z =
        (charFun ((μ_X.prod ν₀).map (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2)) z) ^ (N n) := by
    intro n
    let Y : ℕ → Ω → Vec d := fun i ω ↦ (X i ω ^ n) • T i ω
    have hY_indep : iIndepFun Y P := hprod_indep.comp (fun _ p ↦ (p.1 ^ n) • p.2) fun _ ↦
      ((measurable_fst.pow_const n).smul measurable_snd)
    have hY_meas : ∀ i ∈ Finset.range (N n), AEMeasurable (Y i) P := fun i _ ↦
      ((hX_law i).aemeasurable.pow_const n).smul (hT_law i).aemeasurable
    have hcf := congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod hY_meas
      ((iIndepFun_iff_finset.mp hY_indep) (Finset.range (N n)))) z
    simp only [Finset.prod_apply] at hcf
    have hlaw_Y : ∀ i, P.map (Y i) = (μ_X.prod ν₀).map (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2) := by
      intro i
      have hXT_i : IndepFun (X i) (T i) P := hXT_indep.comp (measurable_pi_apply i)
        (measurable_pi_apply i)
      have hpair : P.map (fun ω ↦ (X i ω, T i ω)) = μ_X.prod ν₀ := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hX_law i).aemeasurable
          (hT_law i).aemeasurable).mp hXT_i, (hX_law i).map_eq, (hT_law i).map_eq]
      have hm_smul : Measurable (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2) :=
        (measurable_fst.pow_const n).smul measurable_snd
      have hm_pair : AEMeasurable (fun ω ↦ (X i ω, T i ω)) P :=
        (hX_law i).aemeasurable.prodMk (hT_law i).aemeasurable
      rw [show Y i = (fun p : ℝ × Vec d ↦ (p.1 ^ n) • p.2) ∘ fun ω ↦ (X i ω, T i ω) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm_smul.aemeasurable hm_pair, hpair]
    simp_rw [hlaw_Y] at hcf
    simpa [Finset.prod_const, Finset.card_range] using hcf
  simp_rw [hchar_eq]
  exact tendsto_nat_pow_exp_of_tendsto h_N_atTop
    (tendsto_mul_charFun_sub_one hα hc hγ0 hγ1 hℓ hℓ_compact hμ_X_supp hμ_X_tail hγ_int hN z)

end

end Papers.arxiv_2305_18634
