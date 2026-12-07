module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov,
   "Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model",
   arXiv:2305.18155 (v2), https://arxiv.org/abs/2305.18155v2,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.Defs
public import Papers.arxiv_2305_18155.MetaConformalWard
public import Papers.arxiv_2305_18155.MetaSchrodingerWard
public import Papers.arxiv_2305_18155.RenewalAndSubcritical
public import Papers.arxiv_2305_18155.CorrelatorRelevance
public import Papers.arxiv_2305_18155.ScalingLimitsResponse
public import Papers.arxiv_2305_18155.ScalingLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dynamical Symmetry Comparisons & Scaling Regimes (`arXiv:2305.18155v2`, Sections 5–6)

Formalization of Sections 5.1, 5.2, 6, and Figure 1 of Henkel and Stoimenov, *Dynamical symmetries
in the non-equilibrium dynamics of the directed spherical model* (`arXiv:2305.18155v2`, *Nucl.
Phys. B* **997**, 116379 (2023)):
- Sec. 5.1: Meta-Schrödinger covariance, positivity, and uniqueness of `msRespFourier`.
- Sec. 5.2 Case 1: Meta-conformal covariance, positivity, and uniqueness of `corrInitFourier`.
- Sec. 5.2 Case 2: No-go theorem showing `corrThermFourier` (`q_\perp = 0`) cannot be
  meta-conformal with identical scaling operators (`ξ_a = -digamma/2 ≠ 1 + digamma/2 = ξ_b`).
- Sec. 6 & Fig. 1: Exponent identification in `ℵ = α + 1 ∈ (0, 1)`, `fig2_aleph_coords_iff`, and
  the three Fig. 1 momentum-scaling regimes of `dispOmega`.

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Complex Filter
open scoped Topology

private lemma mcTwoPtWard_congr (β : ℂ) (par_a par_b : OpParams) (tag : MCGenTag)
    (G₁ G₂ : ℝ × ℝ × ℝ → ℂ) {t_a t_b q : ℝ} (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q)
    (hEq : ∀ a b r : ℝ, 0 < b → b < a → 0 < r → G₁ (a, b, r) = G₂ (a, b, r)) :
    mcTwoPtWard β par_a par_b tag G₁ t_a t_b q = mcTwoPtWard β par_a par_b tag G₂ t_a t_b q := by
  have h0 : G₁ (t_a, t_b, q) = G₂ (t_a, t_b, q) := hEq t_a t_b q htb hτ hq
  have hdt : dt3 G₁ t_a t_b q = dt3 G₂ t_a t_b q := by
    rw [dt3_def, dt3_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.eventually_mem hτ] with a ha; exact hEq a t_b q htb ha hq)
  have hdq : dq3 G₁ t_a t_b q = dq3 G₂ t_a t_b q := by
    rw [dq3_def, dq3_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.eventually_mem ⟨htb, hτ⟩] with b hb
      exact hEq t_a b q hb.1 hb.2 hq)
  have hdp_near : ∀ r : ℝ, 0 < r → dp3 G₁ t_a t_b r = dp3 G₂ t_a t_b r := fun r hr => by
    rw [dp3_def, dp3_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.eventually_mem hr] with x hx; exact hEq t_a t_b x htb hτ hx)
  have hdp : dp3 G₁ t_a t_b q = dp3 G₂ t_a t_b q := hdp_near q hq
  have hdp2 : dp3sq G₁ t_a t_b q = dp3sq G₂ t_a t_b q := by
    rw [dp3sq_def, dp3sq_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.eventually_mem hq] with r hr; exact hdp_near r hr)
  cases tag <;> simp only [mcTwoPtWard_def, h0, hdt, hdq, hdp, hdp2]

private lemma msTwoPtWardRadial_congr (dPerp β mass : ℂ) (par_a par_b : OpParams)
    (tag : MSGenTag) (G₁ G₂ : ℝ × ℝ × ℝ × ℝ → ℂ) {t_a t_b q : ℝ}
    (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) (pSq : ℝ)
    (hEq : ∀ a b r s : ℝ, 0 < b → b < a → 0 < r → G₁ (a, b, r, s) = G₂ (a, b, r, s)) :
    msTwoPtWardRadial dPerp β mass par_a par_b tag G₁ t_a t_b q pSq =
      msTwoPtWardRadial dPerp β mass par_a par_b tag G₂ t_a t_b q pSq := by
  have h0 : G₁ (t_a, t_b, q, pSq) = G₂ (t_a, t_b, q, pSq) := hEq t_a t_b q pSq htb hτ hq
  have hda : dt4A G₁ t_a t_b q pSq = dt4A G₂ t_a t_b q pSq := by
    rw [dt4A_def, dt4A_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.eventually_mem hτ] with a ha; exact hEq a t_b q pSq htb ha hq)
  have hdb : dt4B G₁ t_a t_b q pSq = dt4B G₂ t_a t_b q pSq := by
    rw [dt4B_def, dt4B_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.eventually_mem ⟨htb, hτ⟩] with b hb
      exact hEq t_a b q pSq hb.1 hb.2 hq)
  have hdq_near : ∀ r : ℝ, 0 < r → dq4A G₁ t_a t_b r pSq = dq4A G₂ t_a t_b r pSq := fun r hr => by
    rw [dq4A_def, dq4A_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.eventually_mem hr] with x hx; exact hEq t_a t_b x pSq htb hτ hx)
  have hdq : dq4A G₁ t_a t_b q pSq = dq4A G₂ t_a t_b q pSq := hdq_near q hq
  have hdq2 : dq4Asq G₁ t_a t_b q pSq = dq4Asq G₂ t_a t_b q pSq := by
    rw [dq4Asq_def, dq4Asq_def]; exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.eventually_mem hq] with r hr; exact hdq_near r hr)
  have hdp : ∀ s : ℝ, dp4A G₁ t_a t_b q s = dp4A G₂ t_a t_b q s := fun s => by
    rw [dp4A_def, dp4A_def, show (fun r => G₁ (t_a, t_b, q, r)) = fun r => G₂ (t_a, t_b, q, r) from
      funext fun r => hEq t_a t_b q r htb hτ hq]
  have hdp2 : dp4Asq G₁ t_a t_b q pSq = dp4Asq G₂ t_a t_b q pSq := by
    rw [dp4Asq_def, dp4Asq_def, funext hdp]
  cases tag <;> simp only [msTwoPtWardRadial_def, h0, hda, hdb, hdq, hdq2, hdp pSq, hdp2]

private lemma twoPtPowerExpKernel_s0_unique {F₁ F₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ α₁ α₂ κ₁ κ₂ : ℂ}
    (_hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0)
    (hEq : ∀ t_a t_b q : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      twoPtPowerExpKernel F₁ a₁ b₁ c₁ d₁ α₁ κ₁ t_a t_b q 0 =
        twoPtPowerExpKernel F₂ a₂ b₂ c₂ d₂ α₂ κ₂ t_a t_b q 0) :
    F₁ = F₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ α₁ = α₂ := by
  have hdq : ∀ q : ℝ, 0 < q → d₁ / (q : ℂ) + α₁ = d₂ / (q : ℂ) + α₂ := fun q hq => by
    have hev : (fun r => twoPtPowerExpKernel F₁ a₁ b₁ c₁ d₁ α₁ κ₁ 2 1 r 0) =ᶠ[𝓝 q]
        (fun r => twoPtPowerExpKernel F₂ a₂ b₂ c₂ d₂ α₂ κ₂ 2 1 r 0) := by
      filter_upwards [isOpen_Ioi.eventually_mem hq] with r hr
      exact hEq 2 1 r zero_lt_one one_lt_two hr
    have hder := ((twoPtPowerExpKernel_hasDerivAt_q F₁ a₁ b₁ c₁ d₁ α₁ κ₁ hq).deriv.symm.trans
      hev.deriv_eq).trans (twoPtPowerExpKernel_hasDerivAt_q F₂ a₂ b₂ c₂ d₂ α₂ κ₂ hq).deriv
    rw [hEq 2 1 q zero_lt_one one_lt_two hq] at hder
    have hne := twoPtPowerExpKernel_ne_zero (a := a₂) (b := b₂) (c := c₂) (d := d₂)
      (α := α₂) (κ := κ₂) (s := 0) hF₂ zero_lt_one one_lt_two hq
    simpa [show ((2 - 1 : ℝ) : ℂ) = 1 by norm_num] using mul_right_cancel₀ hne hder
  have hq1 := hdq 1 zero_lt_one; have hq2 := hdq 2 zero_lt_two; norm_num at hq1 hq2
  have hd : d₁ = d₂ := by linear_combination 2 * hq1 - 2 * hq2
  have hα : α₁ = α₂ := by linear_combination hq1 - hd
  have hdtA : ∀ t_a : ℝ, 1 < t_a →
      a₁ / (t_a : ℂ) + c₁ / ((t_a - 1 : ℝ) : ℂ) =
        a₂ / (t_a : ℂ) + c₂ / ((t_a - 1 : ℝ) : ℂ) := fun t_a hta => by
    have hev : (fun x => twoPtPowerExpKernel F₁ a₁ b₁ c₁ d₁ α₁ κ₁ x 1 1 0) =ᶠ[𝓝 t_a]
        (fun x => twoPtPowerExpKernel F₂ a₂ b₂ c₂ d₂ α₂ κ₂ x 1 1 0) := by
      filter_upwards [isOpen_Ioi.eventually_mem hta] with x hx
      exact hEq x 1 1 zero_lt_one hx zero_lt_one
    have hder := ((twoPtPowerExpKernel_hasDerivAt_tA F₁ a₁ b₁ c₁ d₁ α₁ κ₁
      (zero_lt_one.trans hta) hta).deriv.symm.trans hev.deriv_eq).trans
      (twoPtPowerExpKernel_hasDerivAt_tA F₂ a₂ b₂ c₂ d₂ α₂ κ₂ (zero_lt_one.trans hta) hta).deriv
    rw [hEq t_a 1 1 zero_lt_one hta zero_lt_one] at hder
    have hne := twoPtPowerExpKernel_ne_zero (a := a₂) (b := b₂) (c := c₂) (d := d₂)
      (α := α₂) (κ := κ₂) (s := 0) hF₂ zero_lt_one hta zero_lt_one
    have hc := mul_right_cancel₀ hne hder
    simp only [ofReal_one, ofReal_zero, mul_one, mul_zero, add_zero, hα] at hc
    exact add_right_cancel hc
  have ht2 := hdtA 2 one_lt_two; have ht3 := hdtA 3 (by norm_num); norm_num at ht2 ht3
  have ha : a₁ = a₂ := by linear_combination 12 * ht3 - 6 * ht2
  have hc : c₁ = c₂ := by linear_combination 4 * ht2 - 6 * ht3
  have hb : b₁ = b₂ := by
    have hev : (fun y => twoPtPowerExpKernel F₁ a₁ b₁ c₁ d₁ α₁ κ₁ 2 y 1 0) =ᶠ[𝓝 (1 : ℝ)]
        (fun y => twoPtPowerExpKernel F₂ a₂ b₂ c₂ d₂ α₂ κ₂ 2 y 1 0) := by
      filter_upwards [isOpen_Ioo.eventually_mem ⟨zero_lt_one, one_lt_two⟩] with y hy
      exact hEq 2 y 1 hy.1 hy.2 zero_lt_one
    have hder := ((twoPtPowerExpKernel_hasDerivAt_tB F₁ a₁ b₁ c₁ d₁ α₁ κ₁
      zero_lt_one one_lt_two).deriv.symm.trans hev.deriv_eq).trans
      (twoPtPowerExpKernel_hasDerivAt_tB F₂ a₂ b₂ c₂ d₂ α₂ κ₂ zero_lt_one one_lt_two).deriv
    rw [hEq 2 1 1 zero_lt_one one_lt_two zero_lt_one] at hder
    have hne := twoPtPowerExpKernel_ne_zero (a := a₂) (b := b₂) (c := c₂) (d := d₂)
      (α := α₂) (κ := κ₂) (s := 0) hF₂ zero_lt_one one_lt_two zero_lt_one
    have hcan := mul_right_cancel₀ hne hder; norm_num [ha, hc, hα] at hcan; exact hcan
  have hF : F₁ = F₂ := by
    have hcp : ∀ {x : ℝ} (hx : 0 < x) (w : ℂ), (x : ℂ) ^ w ≠ 0 := fun hx w => by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]; exact Complex.exp_ne_zero _
    have h21 := hEq 2 1 1 zero_lt_one one_lt_two zero_lt_one
    simp only [twoPtPowerExpKernel_def, ha, hb, hc, hd, hα, ofReal_zero, mul_zero] at h21
    have hM : ((2 : ℝ) : ℂ) ^ a₂ * (((1 : ℝ) : ℂ) ^ b₂ * ((((2 - 1 : ℝ) : ℂ) ^ c₂) *
        (((1 : ℝ) : ℂ) ^ d₂ * Complex.exp (α₂ * ((2 - 1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))))) ≠ 0 :=
      mul_ne_zero (hcp zero_lt_two _) (mul_ne_zero (hcp zero_lt_one _)
        (mul_ne_zero (hcp (by norm_num) _) (mul_ne_zero (hcp zero_lt_one _)
          (Complex.exp_ne_zero _))))
    exact mul_right_cancel₀ hM (by simpa only [mul_assoc, zero_mul, add_zero] using h21)
  exact ⟨hF, ha, hb, hc, hd, hα⟩

private lemma twoPtPowerExpKernel_unique {F₁ F₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ α₁ α₂ κ₁ κ₂ : ℂ}
    (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0)
    (hEq : ∀ t_a t_b q s : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      twoPtPowerExpKernel F₁ a₁ b₁ c₁ d₁ α₁ κ₁ t_a t_b q s =
        twoPtPowerExpKernel F₂ a₂ b₂ c₂ d₂ α₂ κ₂ t_a t_b q s) :
    F₁ = F₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ α₁ = α₂ ∧ κ₁ = κ₂ := by
  obtain ⟨hF, ha, hb, hc, hd, hα⟩ := twoPtPowerExpKernel_s0_unique hF₁ hF₂
    fun a b q hb hτ hq => hEq a b q 0 hb hτ hq
  have hκ : κ₁ = κ₂ := by
    have hfun : (fun s => twoPtPowerExpKernel F₁ a₁ b₁ c₁ d₁ α₁ κ₁ 2 1 1 s) =
        fun s => twoPtPowerExpKernel F₂ a₂ b₂ c₂ d₂ α₂ κ₂ 2 1 1 s :=
      funext fun s => hEq 2 1 1 s zero_lt_one one_lt_two zero_lt_one
    have hder := ((twoPtPowerExpKernel_hasDerivAt_s F₁ a₁ b₁ c₁ d₁ α₁ κ₁ 2 1 1 0).deriv.symm.trans
      (congrArg (fun f => deriv f 0) hfun)).trans
      (twoPtPowerExpKernel_hasDerivAt_s F₂ a₂ b₂ c₂ d₂ α₂ κ₂ 2 1 1 0).deriv
    rw [hEq 2 1 1 0 zero_lt_one one_lt_two zero_lt_one] at hder
    have hne := twoPtPowerExpKernel_ne_zero (a := a₂) (b := b₂) (c := c₂) (d := d₂)
      (α := α₂) (κ := κ₂) (s := 0) hF₂ zero_lt_one one_lt_two zero_lt_one
    simpa [show ((2 - 1 : ℝ) : ℂ) = 1 by norm_num] using mul_right_cancel₀ hne hder
  exact ⟨hF, ha, hb, hc, hd, hα, hκ⟩

private lemma ofReal_rpow_div {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : ℝ) :
    (((s / t) ^ p : ℝ) : ℂ) = (t : ℂ) ^ ((-p : ℝ) : ℂ) * (s : ℂ) ^ (p : ℂ) := by
  rw [Real.div_rpow hs.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, Complex.ofReal_mul,
    Complex.ofReal_cpow ht.le, Complex.ofReal_cpow hs.le]; ring

private lemma inv_beta_eq {β : ℂ} {v : ℝ} (hα : I / β = -2 * I * (v : ℂ)) :
    1 / β = ((-2 * v : ℝ) : ℂ) := by
  have h1 := congrArg (· * (-I)) hα
  have hI2 : I * -I = 1 := by rw [mul_neg, I_mul_I, neg_neg]
  calc 1 / β = (I / β) * (-I) := by rw [div_mul_eq_mul_div, hI2, one_div]
    _ = (-2 * I * (v : ℂ)) * (-I) := h1
    _ = ((-2 * v : ℝ) : ℂ) := by
        push_cast; rw [show -2 * I * (v : ℂ) * -I = 2 * I ^ 2 * (v : ℂ) by ring, I_sq]; ring

section Section51

/-- Identified meta-Schrödinger operator parameters for the order parameter `\Phi` (Sec. 5.1). -/
def msOrderParams (d digamma v : ℝ) : OpParams :=
  ⟨(((d + 1) / 4 : ℝ) : ℂ), ((-(1 / (4 * v)) : ℝ) : ℂ), ((-digamma / 2 : ℝ) : ℂ)⟩
theorem msOrderParams_def (d digamma v : ℝ) : msOrderParams d digamma v =
    ⟨(((d + 1) / 4 : ℝ) : ℂ), ((-(1 / (4 * v)) : ℝ) : ℂ), ((-digamma / 2 : ℝ) : ℂ)⟩ := by
  unfold msOrderParams; rfl
@[simp] theorem msOrderParams_delta (d digamma v : ℝ) :
    (msOrderParams d digamma v).delta = (((d + 1) / 4 : ℝ) : ℂ) := by unfold msOrderParams; rfl
@[simp] theorem msOrderParams_gamma (d digamma v : ℝ) :
    (msOrderParams d digamma v).gamma = ((-(1 / (4 * v)) : ℝ) : ℂ) := by unfold msOrderParams; rfl
@[simp] theorem msOrderParams_xi (d digamma v : ℝ) :
    (msOrderParams d digamma v).xi = ((-digamma / 2 : ℝ) : ℂ) := by unfold msOrderParams; rfl

/-- Identified meta-Schrödinger operator parameters for the response field `\widetilde{\Phi}`
(Sec. 5.1, L876 sign repaired to match Sec. 6 L972). -/
def msRespParams (d digamma v : ℝ) : OpParams :=
  ⟨(((d + 1) / 4 : ℝ) : ℂ), ((-(1 / (4 * v)) : ℝ) : ℂ), ((digamma / 2 : ℝ) : ℂ)⟩
theorem msRespParams_def (d digamma v : ℝ) : msRespParams d digamma v =
    ⟨(((d + 1) / 4 : ℝ) : ℂ), ((-(1 / (4 * v)) : ℝ) : ℂ), ((digamma / 2 : ℝ) : ℂ)⟩ := by
  unfold msRespParams; rfl
@[simp] theorem msRespParams_delta (d digamma v : ℝ) :
    (msRespParams d digamma v).delta = (((d + 1) / 4 : ℝ) : ℂ) := by unfold msRespParams; rfl
@[simp] theorem msRespParams_gamma (d digamma v : ℝ) :
    (msRespParams d digamma v).gamma = ((-(1 / (4 * v)) : ℝ) : ℂ) := by unfold msRespParams; rfl
@[simp] theorem msRespParams_xi (d digamma v : ℝ) :
    (msRespParams d digamma v).xi = ((digamma / 2 : ℝ) : ℂ) := by unfold msRespParams; rfl

/-- Exact equality between `msRespFourier` and `msAgeingTwoPtRadial` (Sec. 5.1). -/
theorem msRespFourier_eq_msAgeingTwoPtRadial (d digamma : ℝ) {v : ℝ} (hv : v ≠ 0)
    {t s q₁ : ℝ} (hs : 0 < s) (hst : s < t) (qPerpSq : ℝ) :
    msRespFourier v digamma t s q₁ qPerpSq = msAgeingTwoPtRadial 1 ((d - 1 : ℝ) : ℂ)
      ((-(1 / (2 * v)) : ℝ) : ℂ) (1 / 2 : ℂ)
      (msOrderParams d digamma v) (msRespParams d digamma v) t s q₁ qPerpSq := by
  rw [msRespFourier_def, msAgeingTwoPtRadial_def]
  simp only [msOrderParams_delta, msOrderParams_gamma, msOrderParams_xi,
    msRespParams_delta, msRespParams_gamma, msRespParams_xi]
  have hz1 : -(((d + 1) / 4 : ℝ) : ℂ) - (((d + 1) / 4 : ℝ) : ℂ) +
      (((-(1 / (4 * v)) : ℝ) : ℂ) + ((-(1 / (4 * v)) : ℝ) : ℂ)) /
        ((-(1 / (2 * v)) : ℝ) : ℂ) + ((d - 1 : ℝ) : ℂ) / 2 = 0 := by
    push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring
  have hz2 : (((-(1 / (4 * v)) : ℝ) : ℂ) + ((-(1 / (4 * v)) : ℝ) : ℂ)) /
      ((-(1 / (2 * v)) : ℝ) : ℂ) - 1 = 0 := by
    push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring
  have hexp : Complex.exp (-2 * I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t - s) : ℝ) : ℂ)) =
      Complex.exp (I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / ((-(1 / (2 * v)) : ℝ) : ℂ) -
        (qPerpSq : ℂ) * ((t - s : ℝ) : ℂ) / (2 * (1 / 2 : ℂ))) := by
    congr 1; push_cast; field_simp [ofReal_ne_zero.mpr hv]
  rw [hz1, hz2, cpow_zero, cpow_zero, one_mul, mul_one, mul_one,
    ofReal_rpow_div hs (hs.trans hst) (digamma / 2), hexp]; ring

/-- Verification that `msRespFourier` satisfies the radial meta-Schrödinger ageing Ward identity
for all nine generators `tag : MSGenTag` (Sec. 5.1). -/
theorem msRespFourier_satisfies_msTwoPtWardRadial (d digamma : ℝ) {v : ℝ} (hv : v ≠ 0)
    (tag : MSGenTag) {t s q₁ : ℝ} (hs : 0 < s) (hst : s < t) (hq : 0 < q₁) (qPerpSq : ℝ) :
    msTwoPtWardRadial ((d - 1 : ℝ) : ℂ) ((-(1 / (2 * v)) : ℝ) : ℂ) (1 / 2 : ℂ)
      (msOrderParams d digamma v) (msRespParams d digamma v) tag
      (fun (a, b, r, pSq) => msRespFourier v digamma a b r pSq) t s q₁ qPerpSq = 0 := by
  have hβ : ((-(1 / (2 * v)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hv)))
  rw [msTwoPtWardRadial_congr ((d - 1 : ℝ) : ℂ) ((-(1 / (2 * v)) : ℝ) : ℂ) (1 / 2 : ℂ)
    (msOrderParams d digamma v) (msRespParams d digamma v) tag _
    (fun (a, b, r, pSq) => msAgeingTwoPtRadial 1 ((d - 1 : ℝ) : ℂ)
      ((-(1 / (2 * v)) : ℝ) : ℂ) (1 / 2 : ℂ)
      (msOrderParams d digamma v) (msRespParams d digamma v) a b r pSq)
    hs hst hq qPerpSq (fun a b r pSq hb hτ _ =>
      msRespFourier_eq_msAgeingTwoPtRadial d digamma hv hb hτ pSq)]
  exact msTwoPtWardRadial_covariant 1 ((d - 1 : ℝ) : ℂ) hβ (by norm_num)
    (msOrderParams d digamma v) (msRespParams d digamma v) rfl rfl tag hs hst hq qPerpSq

/-- Positivity of `\delta_1 = \delta_2 = (d+1)/4 > 0` for `d > 2` and `\gamma / \beta = 1/2`
(Sec. 5.1). -/
theorem msResp_params_pos {d : ℕ} (hd : 2 < d) (digamma : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (0 : ℝ) < (d + 1 : ℝ) / 4 ∧
    (msOrderParams d digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) = 1 / 2 ∧
    (msRespParams d digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) = 1 / 2 := by
  refine ⟨by positivity, ?_, ?_⟩ <;>
    · simp only [msOrderParams_gamma, msRespParams_gamma]; push_cast
      field_simp [ofReal_ne_zero.mpr hv]; ring

/-- Uniqueness of the meta-Schrödinger parameters matching `msRespFourier` (Sec. 5.1). -/
theorem msResp_params_unique (d digamma v : ℝ) {F₀ β mass : ℂ}
    (hF : F₀ ≠ 0) (_hβ : β ≠ 0) (hmass : mass ≠ 0) (par_a par_b : OpParams)
    (hδ : par_a.delta = par_b.delta) (hγ : par_a.gamma = par_b.gamma)
    (hEq : ∀ t s q₁ qPerpSq : ℝ, 0 < s → s < t → 0 < q₁ →
      msAgeingTwoPtRadial F₀ ((d - 1 : ℝ) : ℂ) β mass par_a par_b t s q₁ qPerpSq =
        msRespFourier v digamma t s q₁ qPerpSq) :
    F₀ = 1 ∧ 1 / β = ((-2 * v : ℝ) : ℂ) ∧ mass = 1 / 2 ∧
    par_a.xi = ((-digamma / 2 : ℝ) : ℂ) ∧ par_b.xi = ((digamma / 2 : ℝ) : ℂ) ∧
    par_a.gamma / β = 1 / 2 ∧ par_a.delta = (((d + 1) / 4 : ℝ) : ℂ) := by
  have hK : ∀ t s q₁ qPerpSq : ℝ, 0 < s → s < t → 0 < q₁ →
      twoPtPowerExpKernel F₀ par_a.xi par_b.xi
        (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β +
          ((d - 1 : ℝ) : ℂ) / 2)
        ((par_a.gamma + par_b.gamma) / β - 1) (I / β) (-1 / (2 * mass)) t s q₁ qPerpSq =
      twoPtPowerExpKernel 1 ((-digamma / 2 : ℝ) : ℂ) ((digamma / 2 : ℝ) : ℂ)
        0 0 (-2 * I * (v : ℂ)) (-1) t s q₁ qPerpSq := by
    intro t s q₁ qPerpSq hs hst hq
    have hms := hEq t s q₁ qPerpSq hs hst hq
    rw [msAgeingTwoPtRadial_def, msRespFourier_def] at hms
    simp only [twoPtPowerExpKernel_def, cpow_zero, mul_one]
    have hexpL : Complex.exp (I / β * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) +
        -1 / (2 * mass) * (qPerpSq : ℂ) * ((t - s : ℝ) : ℂ)) =
        Complex.exp (I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / β -
          (qPerpSq : ℂ) * ((t - s : ℝ) : ℂ) / (2 * mass)) := by congr 1; ring
    have hexpR : Complex.exp (-2 * I * ((v * q₁ * (t - s) : ℝ) : ℂ) -
        ((qPerpSq * (t - s) : ℝ) : ℂ)) =
        Complex.exp (-2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) +
          (-1 : ℂ) * (qPerpSq : ℂ) * ((t - s : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [hexpL, hms, ofReal_rpow_div hs (hs.trans hst) (digamma / 2), hexpR]; ring
  obtain ⟨hF1, hxia, hxib, hc, hd, hα, hκ⟩ := twoPtPowerExpKernel_unique hF one_ne_zero hK
  have hmass_eq : mass = 1 / 2 := by
    have h1 := congrArg (· * (-mass)) hκ; field_simp [hmass] at h1; linear_combination -h1 / 2
  have hγβ : par_a.gamma / β = 1 / 2 := by rw [← hγ] at hd; linear_combination hd / 2
  have hδeq : par_a.delta = (((d + 1) / 4 : ℝ) : ℂ) := by
    have hγ2 : (par_a.gamma + par_b.gamma) / β = 1 := by linear_combination hd
    rw [← hδ, hγ2, ofReal_sub, ofReal_one] at hc; push_cast; linear_combination -hc / 2
  exact ⟨hF1, inv_beta_eq hα, hmass_eq, hxia, hxib, hγβ, hδeq⟩

end Section51

section Section52

/-- Identified meta-conformal operator parameters for `\Phi` in `corrInitFourier`
(Sec. 5.2 Case 1). -/
def mcOrderParams (α digamma v : ℝ) : OpParams :=
  ⟨(((1 + α) / 2 : ℝ) : ℂ), ((-((1 + α) / (4 * v)) : ℝ) : ℂ), ((-digamma / 2 : ℝ) : ℂ)⟩
theorem mcOrderParams_def (α digamma v : ℝ) : mcOrderParams α digamma v =
    ⟨(((1 + α) / 2 : ℝ) : ℂ), ((-((1 + α) / (4 * v)) : ℝ) : ℂ), ((-digamma / 2 : ℝ) : ℂ)⟩ := by
  unfold mcOrderParams; rfl
@[simp] theorem mcOrderParams_delta (α digamma v : ℝ) :
    (mcOrderParams α digamma v).delta = (((1 + α) / 2 : ℝ) : ℂ) := by unfold mcOrderParams; rfl
@[simp] theorem mcOrderParams_gamma (α digamma v : ℝ) :
    (mcOrderParams α digamma v).gamma = ((-((1 + α) / (4 * v)) : ℝ) : ℂ) := by
  unfold mcOrderParams; rfl
@[simp] theorem mcOrderParams_xi (α digamma v : ℝ) :
    (mcOrderParams α digamma v).xi = ((-digamma / 2 : ℝ) : ℂ) := by unfold mcOrderParams; rfl

/-- Exact equality between `corrInitFourier(..., 0)` and `mcAgeingTwoPtMedium` (Sec. 5.2 Case 1). -/
theorem corrInitFourier_eq_mcAgeingTwoPtMedium (α cAlpha gInf digamma : ℝ) {v : ℝ} (hv : v ≠ 0)
    {t s q₁ : ℝ} (hs : 0 < s) (hst : s < t) (hq : 0 < q₁) :
    corrInitFourier v α cAlpha gInf digamma t s q₁ 0 =
      mcAgeingTwoPtMedium ((cAlpha / gInf : ℝ) : ℂ) ((-(1 / (2 * v)) : ℝ) : ℂ)
        (mcOrderParams α digamma v) (mcOrderParams α digamma v) t s q₁ := by
  have ht : 0 < t := hs.trans hst
  rw [corrInitFourier_def, mcAgeingTwoPtMedium_def]
  simp only [mcOrderParams_delta, mcOrderParams_gamma, mcOrderParams_xi]
  have hz : -(((1 + α) / 2 : ℝ) : ℂ) - (((1 + α) / 2 : ℝ) : ℂ) +
      (((-((1 + α) / (4 * v)) : ℝ) : ℂ) + ((-((1 + α) / (4 * v)) : ℝ) : ℂ)) /
        ((-(1 / (2 * v)) : ℝ) : ℂ) = 0 := by
    push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring
  have hqexp : (((-((1 + α) / (4 * v)) : ℝ) : ℂ) + ((-((1 + α) / (4 * v)) : ℝ) : ℂ)) /
      ((-(1 / (2 * v)) : ℝ) : ℂ) - 1 = (α : ℂ) := by
    push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring
  have hts : (((t * s) ^ (-digamma / 2) * (cAlpha / gInf * |q₁| ^ α) : ℝ) : ℂ) =
      ((cAlpha / gInf : ℝ) : ℂ) * (t : ℂ) ^ ((-digamma / 2 : ℝ) : ℂ) *
        (s : ℂ) ^ ((-digamma / 2 : ℝ) : ℂ) * (q₁ : ℂ) ^ (α : ℂ) := by
    rw [Real.mul_rpow ht.le hs.le, abs_of_pos hq, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_cpow hs.le,
      Complex.ofReal_cpow hq.le]; ring
  have hexp : Complex.exp (-2 * I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((0 * (t + s) : ℝ) : ℂ)) =
      Complex.exp (I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / ((-(1 / (2 * v)) : ℝ) : ℂ)) := by
    congr 1; push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring
  rw [hz, hqexp, cpow_zero, mul_one, hts, hexp]; ring

/-- Verification that `corrInitFourier(..., q_\perp = 0)` satisfies `mcTwoPtWard` for all six
generators `tag : MCGenTag` (Sec. 5.2 Case 1). -/
theorem corrInitFourier_satisfies_mcTwoPtWard (α cAlpha gInf digamma : ℝ) {v : ℝ} (hv : v ≠ 0)
    (tag : MCGenTag) {t s q₁ : ℝ} (hs : 0 < s) (hst : s < t) (hq : 0 < q₁) :
    mcTwoPtWard ((-(1 / (2 * v)) : ℝ) : ℂ) (mcOrderParams α digamma v) (mcOrderParams α digamma v)
      tag (fun (a, b, r) => corrInitFourier v α cAlpha gInf digamma a b r 0) t s q₁ = 0 := by
  have hβ : ((-(1 / (2 * v)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hv)))
  rw [mcTwoPtWard_congr ((-(1 / (2 * v)) : ℝ) : ℂ) (mcOrderParams α digamma v)
    (mcOrderParams α digamma v) tag _
    (fun (a, b, r) => mcAgeingTwoPtMedium ((cAlpha / gInf : ℝ) : ℂ) ((-(1 / (2 * v)) : ℝ) : ℂ)
      (mcOrderParams α digamma v) (mcOrderParams α digamma v) a b r) hs hst hq
    (fun a b r hb hτ hr =>
      corrInitFourier_eq_mcAgeingTwoPtMedium α cAlpha gInf digamma hv hb hτ hr)]
  have hcov := mcTwoPtWard_ageingFinal_covariant ((cAlpha / gInf : ℝ) : ℂ) hβ
    (mcOrderParams α digamma v) (mcOrderParams α digamma v) rfl rfl tag hs hst hq
  convert hcov using 2; ext ⟨a, b, r⟩
  simp only [mcAgeingTwoPtMedium_def, mcOrderParams_delta, mcOrderParams_gamma, mcOrderParams_xi]
  ring

/-- Positivity of `\delta = (1+\alpha)/2 > 0` and `\xi = -\digamma/2 > 0` across all three
initial-noise-relevant regimes of Figure 2 (Sec. 5.2 Case 1). -/
theorem mcOrderParams_pos_and_xi_pos {d α T : ℝ} (hα1 : -1 < α) (hα0 : α < 0) (hd : 2 < d)
    (hrel : T < criticalTemp d ∨ (T = criticalTemp d ∧ d < 2 - α) ∨
      (T = criticalTemp d ∧ 2 - α ≤ d ∧ d < 4 ∧ α < 1 - d / 2)) :
    (0 : ℝ) < (1 + α) / 2 ∧ (0 : ℝ) < -digammaExp d α T / 2 := by
  refine ⟨by linarith, ?_⟩
  rcases hrel with hT | ⟨rfl, hd_lo⟩ | ⟨rfl, hd1, hd2, hαd⟩
  · rw [digammaExp_below_tc hT]; linarith
  · rw [digammaExp_tc_low_dim hd_lo]; linarith
  · rw [digammaExp_tc_mid_dim hd1 hd2]; linarith

/-- Uniqueness of the meta-conformal parameters matching `corrInitFourier(..., q_\perp = 0)`
(Sec. 5.2 Case 1). -/
theorem corrInit_params_unique (α cAlpha gInf digamma v : ℝ) (hc : cAlpha ≠ 0) (hg : gInf ≠ 0)
    {F₀ β : ℂ} (hF : F₀ ≠ 0) (par_a par_b : OpParams)
    (hδ : par_a.delta = par_b.delta) (hγ : par_a.gamma = par_b.gamma)
    (hEq : ∀ t s q₁ : ℝ, 0 < s → s < t → 0 < q₁ →
      mcAgeingTwoPtMedium F₀ β par_a par_b t s q₁ =
        corrInitFourier v α cAlpha gInf digamma t s q₁ 0) :
    F₀ = ((cAlpha / gInf : ℝ) : ℂ) ∧ 1 / β = ((-2 * v : ℝ) : ℂ) ∧
    par_a.xi = ((-digamma / 2 : ℝ) : ℂ) ∧ par_b.xi = ((-digamma / 2 : ℝ) : ℂ) ∧
    par_a.gamma / β = (((1 + α) / 2 : ℝ) : ℂ) ∧ par_a.delta = (((1 + α) / 2 : ℝ) : ℂ) := by
  have hF0' : (((cAlpha / gInf : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (div_ne_zero hc hg)
  have hK : ∀ t s q₁ : ℝ, 0 < s → s < t → 0 < q₁ →
      twoPtPowerExpKernel F₀ par_a.xi par_b.xi
        (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β)
        ((par_a.gamma + par_b.gamma) / β - 1) (I / β) 0 t s q₁ 0 =
      twoPtPowerExpKernel ((cAlpha / gInf : ℝ) : ℂ) ((-digamma / 2 : ℝ) : ℂ)
        ((-digamma / 2 : ℝ) : ℂ) 0 (α : ℂ) (-2 * I * (v : ℂ)) 0 t s q₁ 0 := by
    intro t s q₁ hs hst hq
    have ht : 0 < t := hs.trans hst
    have hmc := hEq t s q₁ hs hst hq
    rw [mcAgeingTwoPtMedium_def, corrInitFourier_def] at hmc
    simp only [twoPtPowerExpKernel_def, cpow_zero, mul_one, ofReal_zero, mul_zero]
    have hts : (((t * s) ^ (-digamma / 2) * (cAlpha / gInf * |q₁| ^ α) : ℝ) : ℂ) =
        ((cAlpha / gInf : ℝ) : ℂ) * (t : ℂ) ^ ((-digamma / 2 : ℝ) : ℂ) *
          (s : ℂ) ^ ((-digamma / 2 : ℝ) : ℂ) * (q₁ : ℂ) ^ (α : ℂ) := by
      rw [Real.mul_rpow ht.le hs.le, abs_of_pos hq, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_cpow hs.le,
        Complex.ofReal_cpow hq.le]; ring
    have hexp : Complex.exp (-2 * I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((0 * (t + s) : ℝ) : ℂ)) =
        Complex.exp (-2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0) := by
      congr 1; push_cast; ring
    rw [hts, hexp] at hmc
    rw [show I / β * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0 * ((t - s : ℝ) : ℂ) =
        I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / β by ring,
      show -2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0 * ((t - s : ℝ) : ℂ) =
        -2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0 by ring, hmc]; ring
  obtain ⟨hF1, hxia, hxib, hce, hde, hα⟩ := twoPtPowerExpKernel_s0_unique hF hF0' hK
  have hγβ : par_a.gamma / β = (((1 + α) / 2 : ℝ) : ℂ) := by
    rw [← hγ] at hde; push_cast; linear_combination hde / 2
  have hδeq : par_a.delta = (((1 + α) / 2 : ℝ) : ℂ) := by
    have hγ2 : (par_a.gamma + par_b.gamma) / β = 1 + (α : ℂ) := by linear_combination hde
    rw [← hδ, hγ2] at hce; push_cast; linear_combination -hce / 2
  exact ⟨hF1, inv_beta_eq hα, hxia, hxib, hγβ, hδeq⟩

/-- Algebraic identification for `corrThermFourier(..., q_\perp = 0)`: matching
`mcAgeingTwoPtMedium` forces `par_a.xi = -\digamma/2` and `par_b.xi = 1 + \digamma/2`, so
`par_a.xi ≠ par_b.xi` whenever `1 + \digamma > 0` (Sec. 5.2 Case 2, L922–927). -/
theorem corrTherm_params_identification (v Tc digamma : ℝ) (hTc : 0 < Tc)
    (h1d : 0 < 1 + digamma) {F₀ β : ℂ} (hF : F₀ ≠ 0) (par_a par_b : OpParams)
    (hEq : ∀ t s q₁ : ℝ, 0 < s → s < t → 0 < q₁ →
      mcAgeingTwoPtMedium F₀ β par_a par_b t s q₁ =
        corrThermFourier v Tc digamma t s q₁ 0) :
    par_a.xi = ((-digamma / 2 : ℝ) : ℂ) ∧ par_b.xi = ((1 + digamma / 2 : ℝ) : ℂ) ∧
    par_a.xi ≠ par_b.xi := by
  have hF0' : (((2 * Tc / (1 + digamma) : ℝ) : ℂ)) ≠ 0 :=
    ofReal_ne_zero.mpr (div_ne_zero (by positivity) h1d.ne')
  have hK : ∀ t s q₁ : ℝ, 0 < s → s < t → 0 < q₁ →
      twoPtPowerExpKernel F₀ par_a.xi par_b.xi
        (-par_a.delta - par_b.delta + (par_a.gamma + par_b.gamma) / β)
        ((par_a.gamma + par_b.gamma) / β - 1) (I / β) 0 t s q₁ 0 =
      twoPtPowerExpKernel ((2 * Tc / (1 + digamma) : ℝ) : ℂ)
        ((-digamma / 2 : ℝ) : ℂ) ((1 + digamma / 2 : ℝ) : ℂ)
        0 0 (-2 * I * (v : ℂ)) 0 t s q₁ 0 := by
    intro t s q₁ hs hst hq
    have ht : 0 < t := hs.trans hst
    have hmc := hEq t s q₁ hs hst hq
    rw [mcAgeingTwoPtMedium_def, corrThermFourier_def] at hmc
    simp only [mul_zero, zero_mul] at hmc
    rw [SpecialFunctions.confluentHypergeometric_zero, mul_one] at hmc
    simp only [twoPtPowerExpKernel_def, cpow_zero, mul_one, ofReal_zero, mul_zero]
    have hts : (((2 * Tc / (1 + digamma) * s * (s / t) ^ (digamma / 2) : ℝ) : ℂ)) =
        ((2 * Tc / (1 + digamma) : ℝ) : ℂ) * (t : ℂ) ^ ((-digamma / 2 : ℝ) : ℂ) *
          (s : ℂ) ^ ((1 + digamma / 2 : ℝ) : ℂ) := by
      have hs1 : s * (s / t) ^ (digamma / 2) = t ^ (-digamma / 2) * s ^ (1 + digamma / 2) := by
        rw [Real.div_rpow hs.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
        conv_lhs => arg 1; rw [← Real.rpow_one s]
        rw [← mul_assoc, ← Real.rpow_add hs]; ring_nf
      rw [mul_assoc (2 * Tc / (1 + digamma)), hs1, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_cpow ht.le, Complex.ofReal_cpow hs.le]; ring
    have hexp : Complex.exp (-2 * I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) =
        Complex.exp (-2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0) := by
      congr 1; push_cast; ring
    rw [hts, hexp] at hmc
    rw [show I / β * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0 * ((t - s : ℝ) : ℂ) =
        I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / β by ring,
      show -2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0 * ((t - s : ℝ) : ℂ) =
        -2 * I * (v : ℂ) * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) + 0 by ring, hmc]; ring
  obtain ⟨_, hxia, hxib, _, _, _⟩ := twoPtPowerExpKernel_s0_unique hF hF0' hK
  refine ⟨hxia, hxib, fun heq => ?_⟩
  have hsub := congrArg (fun z : ℂ => z.re) (hxia.symm.trans (heq.trans hxib))
  simp only [ofReal_re] at hsub; linarith

/-- No-go theorem: `corrThermFourier(..., q_\perp = 0)` cannot be realized as
`mcAgeingTwoPtMedium` with identical operators whenever `1 + \digamma > 0` (Sec. 5.2 Case 2). -/
theorem corrThermFourier_not_mcIdentical (v Tc digamma : ℝ) (hTc : 0 < Tc)
    (h1d : 0 < 1 + digamma) :
    ¬ ∃ (F₀ β : ℂ) (par : OpParams), β ≠ 0 ∧
      ∀ t s q₁ : ℝ, 0 < s → s < t → 0 < q₁ →
        mcAgeingTwoPtMedium F₀ β par par t s q₁ = corrThermFourier v Tc digamma t s q₁ 0 := by
  rintro ⟨F₀, β, par, _, hEq⟩
  have hF0 : F₀ ≠ 0 := by
    intro h0
    have h21 := hEq 2 1 1 zero_lt_one one_lt_two zero_lt_one
    rw [h0, mcAgeingTwoPtMedium_def, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
      corrThermFourier_def] at h21
    simp only [mul_zero, zero_mul, SpecialFunctions.confluentHypergeometric_zero, mul_one] at h21
    exact absurd h21.symm (mul_ne_zero (Complex.exp_ne_zero _) (ofReal_ne_zero.mpr (mul_ne_zero
      (div_ne_zero (by positivity) h1d.ne') (Real.rpow_pos_of_pos (by norm_num) _).ne')))
  exact (corrTherm_params_identification v Tc digamma hTc h1d hF0 par par hEq).2.2 rfl

/-- Specialization of `corrThermFourier_not_mcIdentical` at `T = T_c` for `d > 2`,
`-1 < \alpha < 0`. -/
theorem corrThermFourier_tc_not_mcIdentical (v : ℝ) {d α : ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hTc : 0 < criticalTemp d) :
    ¬ ∃ (F₀ β : ℂ) (par : OpParams), β ≠ 0 ∧
      ∀ t s q₁ : ℝ, 0 < s → s < t → 0 < q₁ →
        mcAgeingTwoPtMedium F₀ β par par t s q₁ =
          corrThermFourier v (criticalTemp d) (digammaExp d α (criticalTemp d)) t s q₁ 0 :=
  corrThermFourier_not_mcIdentical v (criticalTemp d) (digammaExp d α (criticalTemp d)) hTc
    (one_add_digammaExp_tc_pos hd hα1 hα0)

end Section52

section Section6AndFig1

/-- Section 6 (`L972`) meta-Schrödinger response scaling exponents. -/
theorem sec6_ms_exponents (d digamma : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (msOrderParams d digamma v).delta = (((d + 1) / 4 : ℝ) : ℂ) ∧
    (msRespParams d digamma v).delta = (((d + 1) / 4 : ℝ) : ℂ) ∧
    (msOrderParams d digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) = 1 / 2 ∧
    (msRespParams d digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) = 1 / 2 ∧
    (msOrderParams d digamma v).xi = ((-digamma / 2 : ℝ) : ℂ) ∧
    (msRespParams d digamma v).xi = ((digamma / 2 : ℝ) : ℂ) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;>
    · simp only [msOrderParams_gamma, msRespParams_gamma]; push_cast
      field_simp [ofReal_ne_zero.mpr hv]; ring

/-- Section 6 (`L984`, repaired) meta-conformal scaling exponents below `T_c` in
`\aleph = \alpha + 1`. -/
theorem sec6_mc_exponents_below_tc {d aleph T v : ℝ} (hv : v ≠ 0) (hT : T < criticalTemp d) :
    let digamma := digammaExp d (aleph - 1) T
    (mcOrderParams (aleph - 1) digamma v).delta = ((aleph / 2 : ℝ) : ℂ) ∧
    (mcOrderParams (aleph - 1) digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) =
      ((aleph / 2 : ℝ) : ℂ) ∧
    (mcOrderParams (aleph - 1) digamma v).xi = (((d - 1 + aleph) / 4 : ℝ) : ℂ) := by
  dsimp only; rw [digammaExp_below_tc hT]
  simp only [mcOrderParams_delta, mcOrderParams_gamma, mcOrderParams_xi]
  refine ⟨by congr 1; ring, ?_, by congr 1; ring⟩
  push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring

/-- Section 6 (`L989`) meta-conformal scaling exponents at `T = T_c` for `2 < d < 3 - \aleph`. -/
theorem sec6_mc_exponents_tc_low {d aleph v : ℝ} (hv : v ≠ 0) (hd : d < 3 - aleph) :
    let digamma := digammaExp d (aleph - 1) (criticalTemp d)
    (mcOrderParams (aleph - 1) digamma v).delta = ((aleph / 2 : ℝ) : ℂ) ∧
    (mcOrderParams (aleph - 1) digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) =
      ((aleph / 2 : ℝ) : ℂ) ∧
    (mcOrderParams (aleph - 1) digamma v).xi = (((1 + aleph) / 4 : ℝ) : ℂ) := by
  dsimp only; rw [digammaExp_tc_low_dim (by linarith)]
  simp only [mcOrderParams_delta, mcOrderParams_gamma, mcOrderParams_xi]
  refine ⟨by congr 1; ring, ?_, by congr 1; ring⟩
  push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring

/-- Section 6 (`L990`) meta-conformal scaling exponents at `T = T_c` for
`3 - \aleph \le d < 4 - 2\aleph` (`0 < \aleph`). -/
theorem sec6_mc_exponents_tc_mid {d aleph v : ℝ} (hv : v ≠ 0) (h0 : 0 < aleph)
    (hd1 : 3 - aleph ≤ d) (hd2 : d < 4 - 2 * aleph) :
    let digamma := digammaExp d (aleph - 1) (criticalTemp d)
    (mcOrderParams (aleph - 1) digamma v).delta = ((aleph / 2 : ℝ) : ℂ) ∧
    (mcOrderParams (aleph - 1) digamma v).gamma / ((-(1 / (2 * v)) : ℝ) : ℂ) =
      ((aleph / 2 : ℝ) : ℂ) ∧
    (mcOrderParams (aleph - 1) digamma v).xi = (((1 - d / 4 : ℝ)) : ℂ) := by
  dsimp only; rw [digammaExp_tc_mid_dim (by linarith) (by linarith)]
  simp only [mcOrderParams_delta, mcOrderParams_gamma, mcOrderParams_xi]
  refine ⟨by congr 1; ring, ?_, by congr 1; ring⟩
  push_cast; field_simp [ofReal_ne_zero.mpr hv]; ring

/-- Figure 2 shaded region expressed in `\aleph = \alpha + 1 \in (0, 1)` coordinates (Sec. 6). -/
theorem fig2_aleph_coords_iff (aleph d : ℝ) :
    (aleph - 1, d) ∈ fig2ShadedRegion ↔ 0 < aleph ∧ aleph < 1 ∧ 2 < d ∧ d < 4 - 2 * aleph := by
  rw [mem_fig2ShadedRegion_iff]
  exact ⟨fun ⟨h1, h2, h3, _, h5⟩ => ⟨by linarith, by linarith, h3, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨by linarith, by linarith, h3, by linarith, by linarith⟩⟩

private lemma dispOmega_preferredBias_eq {d : ℕ} [NeZero d] (v : ℝ) (q : Fin d → ℝ) :
    dispOmega (preferredBias d v) q =
      (dispOmegaSymm q : ℂ) + 2 * I * ((v * Real.sin (q 0) : ℝ) : ℂ) := by
  rw [dispOmega_apply]; congr 2
  rw [← Complex.ofReal_sum, Finset.sum_eq_single (0 : Fin d)]
  · simp [preferredBias_apply]
  · intro a _ ha; simp [preferredBias_apply, ha]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma tendsto_sin_inv_mul_self {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) (k₀ : ℝ) :
    Tendsto (fun i => Real.sin ((τ i)⁻¹ * k₀) * τ i) l (𝓝 k₀) := by
  have h0 : Tendsto (fun i => |k₀| ^ 3 / 6 * (τ i)⁻¹ ^ 2) l (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hτ).pow 2).const_mul (|k₀| ^ 3 / 6)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
  filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i (hi : 0 < τ i)
  rw [Real.norm_eq_abs, show Real.sin ((τ i)⁻¹ * k₀) * τ i - k₀ =
    (Real.sin ((τ i)⁻¹ * k₀) - (τ i)⁻¹ * k₀) * τ i by field_simp [hi.ne'], abs_mul]
  calc |Real.sin ((τ i)⁻¹ * k₀) - (τ i)⁻¹ * k₀| * |τ i|
      ≤ (|(τ i)⁻¹ * k₀| ^ 3 / 6) * |τ i| :=
        mul_le_mul_of_nonneg_right (abs_sin_sub_self_le _) (abs_nonneg _)
    _ = |k₀| ^ 3 / 6 * (τ i)⁻¹ ^ 2 := by
        rw [abs_mul, abs_inv, abs_of_pos hi, mul_pow, inv_pow]; field_simp [hi.ne']

/-- Figure 1 diffusive / Schrödinger scaling regime (`r_\parallel, r_\perp \sim \tau^{1/2}`)
with zero bias (`v =
  0`): `\Omega(\tau^{-1/2} \vec{k}) \tau \to \sum_a k_a^2` as `\tau \to \infty`. -/
theorem fig1_diffusive_zeroBias {d : ℕ} {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) (k : Fin d → ℝ) :
    Tendsto (fun i => dispOmega (preferredBias d 0)
      (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) * (τ i : ℂ)) l
      (𝓝 ((∑ a : Fin d, k a ^ 2 : ℝ) : ℂ)) := by
  have hreal : Tendsto (fun i => dispOmegaSymm (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) * τ i) l
      (𝓝 (∑ a : Fin d, k a ^ 2)) := by
    simp_rw [dispOmegaSymm_apply, Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ a : Fin d, Tendsto
        (fun i => 2 * (1 - Real.cos ((τ i) ^ (-1 / 2 : ℝ) * k a)) * τ i) l (𝓝 (k a ^ 2)) := by
      intro a
      have h0 : Tendsto (fun i => k a ^ 4 / 12 * (τ i)⁻¹) l (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hτ).const_mul (k a ^ 4 / 12)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
      filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i (hi : 0 < τ i)
      rw [Real.norm_eq_abs, show 2 * (1 - Real.cos ((τ i) ^ (-1 / 2 : ℝ) * k a)) * τ i - k a ^ 2 =
        (2 * (1 - Real.cos ((τ i) ^ (-1 / 2 : ℝ) * k a)) - ((τ i) ^ (-1 / 2 : ℝ) * k a) ^ 2) * τ i
        by
          rw [mul_pow, ← Real.rpow_natCast ((τ i) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hi.le]
          norm_num; rw [Real.rpow_neg_one]; field_simp [hi.ne'],
        abs_mul, abs_of_pos hi]
      calc |2 * (1 - Real.cos ((τ i) ^ (-1 / 2 : ℝ) * k a)) -
        ((τ i) ^ (-1 / 2 : ℝ) * k a) ^ 2| * τ i
          ≤ (((τ i) ^ (-1 / 2 : ℝ) * k a) ^ 4 / 12) * τ i :=
            mul_le_mul_of_nonneg_right (abs_two_mul_one_sub_cos_sub_sq_le _) hi.le
        _ = k a ^ 4 / 12 * (τ i)⁻¹ := by
            rw [mul_pow, ← Real.rpow_natCast ((τ i) ^ (-1 / 2 : ℝ)) 4, ← Real.rpow_mul hi.le]
            norm_num; field_simp [hi.ne']
    have hsum : ∀ s : Finset (Fin d),
        Tendsto (fun i => ∑ a ∈ s, 2 * (1 - Real.cos ((τ i) ^ (-1 / 2 : ℝ) * k a)) * τ i) l
          (𝓝 (∑ a ∈ s, k a ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (hterm a).add ih
    exact hsum Finset.univ
  have heq : (fun i => dispOmega (preferredBias d 0)
      (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) * (τ i : ℂ)) =
      fun i => ((dispOmegaSymm (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) * τ i : ℝ) : ℂ) := by
    ext i; simp [dispOmega_apply, preferredBias_apply]
  rw [heq]; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal

/-- Figure 1 diffusive / Schrödinger scaling regime (`r_\parallel, r_\perp \sim \tau^{1/2}`)
with nonzero bias `v \ne 0`: `Im(\Omega(\tau^{-1/2}\vec{k})\tau) =
  2 v k_0 \tau^{1/2} + O(\tau^{-1/2})`. -/
theorem fig1_diffusive_nonzeroBias_im_bound {d : ℕ} [NeZero d] (v : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (k : Fin d → ℝ) :
    |(dispOmega (preferredBias d v) (fun a => τ ^ (-1 / 2 : ℝ) * k a) * (τ : ℂ)).im -
      2 * v * k 0 * τ ^ (1 / 2 : ℝ)| ≤ |v| * |k 0| ^ 3 / 3 * τ ^ (-1 / 2 : ℝ) := by
  rw [dispOmega_preferredBias_eq]
  have him : ((((dispOmegaSymm fun a => τ ^ (-1 / 2 : ℝ) * k a : ℝ) : ℂ) +
      2 * I * ((v * Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) : ℝ) : ℂ)) * (τ : ℂ)).im =
      2 * v * Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) * τ := by
    rw [add_mul, add_im, ← ofReal_mul, ofReal_im, zero_add,
      show 2 * I * ((v * Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) : ℝ) : ℂ) * (τ : ℂ) =
        I * ((2 * v * Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) * τ : ℝ) : ℂ) by push_cast; ring,
      I_mul_im, ofReal_re]
  rw [him]
  have h1 : 2 * v * Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) * τ - 2 * v * k 0 * τ ^ (1 / 2 : ℝ) =
      2 * v * τ * (Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) - τ ^ (-1 / 2 : ℝ) * k 0) := by
    have hpow : τ * τ ^ (-1 / 2 : ℝ) = τ ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ]; norm_num
    linear_combination 2 * v * k 0 * hpow
  rw [h1, show |2 * v * τ * (Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) - τ ^ (-1 / 2 : ℝ) * k 0)| =
    2 * |v| * τ * |Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) - τ ^ (-1 / 2 : ℝ) * k 0| by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hτ]]
  calc 2 * |v| * τ * |Real.sin (τ ^ (-1 / 2 : ℝ) * k 0) - τ ^ (-1 / 2 : ℝ) * k 0|
      ≤ 2 * |v| * τ * (|τ ^ (-1 / 2 : ℝ) * k 0| ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (abs_sin_sub_self_le _) (by positivity)
    _ = |v| * |k 0| ^ 3 / 3 * τ ^ (-1 / 2 : ℝ) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), mul_pow,
          ← Real.rpow_natCast (τ ^ (-1 / 2 : ℝ)) 3, ← Real.rpow_mul hτ.le]
        have hpow2 : τ * τ ^ ((-1 / 2 : ℝ) * 3) = τ ^ (-1 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one τ]
          rw [← Real.rpow_add hτ]; norm_num
        linear_combination |v| * |k 0| ^ 3 / 3 * hpow2

/-- Figure 1 diffusive scaling with `v \ne 0` and `k_0 \ne 0`:
`‖\Omega(\tau^{-1/2}\vec{k})\tau‖ \to \infty`. -/
theorem fig1_diffusive_nonzeroBias_norm_tendsto {d : ℕ} [NeZero d] {ι : Type*} {l : Filter ι}
    {τ : ι → ℝ} (hτ : Tendsto τ l atTop) {v : ℝ} (hv : v ≠ 0) {k : Fin d → ℝ} (hk : k 0 ≠ 0) :
    Tendsto (fun i => ‖dispOmega (preferredBias d v)
      (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) * (τ i : ℂ)‖) l atTop := by
  have h12 : Tendsto (fun i => (τ i) ^ (1 / 2 : ℝ)) l atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hτ
  have hm12 : Tendsto (fun i => (τ i) ^ (-1 / 2 : ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hτ
  have hlow : Tendsto (fun i => 2 * |v| * |k 0| * (τ i) ^ (1 / 2 : ℝ) -
      |v| * |k 0| ^ 3 / 3 * (τ i) ^ (-1 / 2 : ℝ)) l atTop := by
    simpa only [sub_eq_add_neg] using
      (h12.const_mul_atTop (by positivity : (0 : ℝ) < 2 * |v| * |k 0|)).atTop_add
        (hm12.const_mul (|v| * |k 0| ^ 3 / 3)).neg
  refine tendsto_atTop_mono' l ?_ hlow
  filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i (hi : 0 < τ i)
  have htri : |2 * v * k 0 * (τ i) ^ (1 / 2 : ℝ)| -
      |(dispOmega (preferredBias d v) (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) * (τ i : ℂ)).im| ≤
      |v| * |k 0| ^ 3 / 3 * (τ i) ^ (-1 / 2 : ℝ) :=
    (abs_sub_abs_le_abs_sub _ _).trans
      (by simpa [abs_sub_comm] using fig1_diffusive_nonzeroBias_im_bound v hi k)
  have habs : |2 * v * k 0 * (τ i) ^ (1 / 2 : ℝ)| = 2 * |v| * |k 0| * (τ i) ^ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.rpow_pos_of_pos hi _)]
  exact (by linarith : 2 * |v| * |k 0| * (τ i) ^ (1 / 2 : ℝ) -
    |v| * |k 0| ^ 3 / 3 * (τ i) ^ (-1 / 2 : ℝ) ≤
    |(dispOmega (preferredBias d v) (fun a => (τ i) ^ (-1 / 2 : ℝ) * k a) *
      (τ i : ℂ)).im|).trans (abs_im_le_norm _)

/-- Figure 1 anisotropic ballistic / meta-Schrödinger scaling regime (`r_\parallel \sim \tau`,
`r_\perp \sim \tau^{1/2}`): `\Omega(q) \tau \to k_\perp^2 + 2 \mathrm{i} v k_0` as
`\tau \to \infty`. -/
theorem fig1_metaSchrodinger_regime {d : ℕ} [NeZero d] {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) (v : ℝ) (k : Fin d → ℝ) :
    Tendsto (fun i => dispOmega (preferredBias d v) (msScaleQ (τ i) k) * (τ i : ℂ)) l
      (𝓝 ((perpNormSq k : ℂ) + 2 * I * ((v * k 0 : ℝ) : ℂ))) := by
  have hsym := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_dispOmegaSymm_mul_metaSchrodinger hτ k)
  have hdrift : Tendsto (fun i => 2 * I * ((v * (Real.sin (msScaleQ (τ i) k 0) * τ i) : ℝ) : ℂ)) l
      (𝓝 (2 * I * ((v * k 0 : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((by simpa [msScaleQ_apply] using tendsto_sin_inv_mul_self hτ (k 0) :
        Tendsto (fun i => Real.sin (msScaleQ (τ i) k 0) * τ i) l (𝓝 (k 0))).const_mul
        v)).const_mul (2 * I))
  have heq : (fun i => dispOmega (preferredBias d v) (msScaleQ (τ i) k) * (τ i : ℂ)) =
      fun i => ((dispOmegaSymm (msScaleQ (τ i) k) * τ i : ℝ) : ℂ) +
        2 * I * ((v * (Real.sin (msScaleQ (τ i) k 0) * τ i) : ℝ) : ℂ) := by
    ext i; rw [dispOmega_preferredBias_eq]; push_cast; ring
  rw [heq]; exact hsym.add hdrift

/-- Figure 1 isotropic ballistic / meta-conformal scaling regime (`r_\parallel, r_\perp \sim \tau`):
`\Omega(\tau^{-1} \vec{k}) \tau \to 2 \mathrm{i} v k_0` as `\tau \to \infty`. -/
theorem fig1_metaConformal_regime {d : ℕ} [NeZero d] {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) (v : ℝ) (k : Fin d → ℝ) :
    Tendsto (fun i => dispOmega (preferredBias d v) ((τ i)⁻¹ • k) * (τ i : ℂ)) l
      (𝓝 (2 * I * ((v * k 0 : ℝ) : ℂ))) := by
  have hq : Tendsto (fun i => τ i • ((τ i)⁻¹ • k)) l (𝓝 k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with i (hi : 0 < τ i)
    ext a; simp [smul_eq_mul, hi.ne']
  have hsym : Tendsto (fun i => ((dispOmegaSymm ((τ i)⁻¹ • k) * τ i : ℝ) : ℂ)) l (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_dispOmegaSymm_mul_metaConformal hτ hq)
  have hdrift : Tendsto (fun i => 2 * I * ((v * (Real.sin (((τ i)⁻¹ • k) 0) * τ i) : ℝ) : ℂ)) l
      (𝓝 (2 * I * ((v * k 0 : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((by simpa [smul_eq_mul] using tendsto_sin_inv_mul_self hτ (k 0) :
        Tendsto (fun i => Real.sin (((τ i)⁻¹ • k) 0) * τ i) l (𝓝 (k 0))).const_mul
        v)).const_mul (2 * I))
  have heq : (fun i => dispOmega (preferredBias d v) ((τ i)⁻¹ • k) * (τ i : ℂ)) =
      fun i => ((dispOmegaSymm ((τ i)⁻¹ • k) * τ i : ℝ) : ℂ) +
        2 * I * ((v * (Real.sin (((τ i)⁻¹ • k) 0) * τ i) : ℝ) : ℂ) := by
    ext i; rw [dispOmega_preferredBias_eq]; push_cast; ring
  rw [heq]; simpa using hsym.add hdrift

end Section6AndFig1

end Papers.arxiv_2305_18155

end
