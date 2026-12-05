module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.Equilibria
public import Papers.arxiv_2306_09041.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Flow Factorizations, Invariant Coexistence Boxes, and Lyapunov Stability of $E_7$

This module establishes the algebraic flow factorizations for the bilingual competition vector
field, positive invariance of compact interior coordinate boxes $K(\eta, M) \subset \Delta_2^\circ$
for local and global forward ODE solutions when $\alpha - \beta < 1$, and Lyapunov stability of
the interior coexistence equilibrium $E_7$:

1. **Flow factorizations** (`flow_eq_factor_of_lt`, `flow_eq_factor_of_gt`):
   exact power-law factorizations of the pairwise net transition flux
   $b P_{B,M} - m P_{M,B}$ in the regimes $\alpha - \beta < 1$ and $\alpha - \beta > 1$.
2. **Invariant interior boxes** (`localSol_mem_invariantBox_of_lt`,
   `globalSol_mem_invariantBox_of_lt`):
   when $\alpha - \beta < 1$, any local or global forward solution starting in the positive
   octant / open simplex remains confined to an explicit compact box
   $K(\eta, M) = \{x \mid \eta r_1 \le x_0 \le M r_1,\; \eta r_2 \le x_1 \le M r_2,\;
   \eta \le x_2 \le M\}$ with $\eta > 0$.
3. **Lyapunov stability of $E_7$** (`isLyapunovStable_vecField_eqE7`):
   shrinking the invariant box $K(\eta, M)$ around $E_7 = (r_1 b^*, r_2 b^*, b^*)$ yields
   `ODE.IsLyapunovStable (vecField p) (eqE7 p)` for all $\alpha - \beta < 1$.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Sections 4.1–4.3.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

/-! ### 1. Factorized Flow and Calculus Helpers -/

section FlowFactorHelpers

private lemma continuousOn_coord_ib {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ContinuousOn x D) (i : Fin n) : ContinuousOn (fun t ↦ x t i) D :=
  (continuous_apply i).comp_continuousOn hx

private lemma hasDerivAt_coord_ib {n : ℕ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {t : ℝ} (hx : HasDerivAt x v t) (i : Fin n) :
    HasDerivAt (fun u ↦ x u i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

private lemma antitoneOn_Icc_of_deriv_nonpos_ib {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Ioo a b, f' s ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hd s ((interior_Icc (a := a) (b := b)).symm ▸ hs)).hasDerivWithinAt)
    (fun s hs ↦ hle s ((interior_Icc (a := a) (b := b)).symm ▸ hs))

/-- Factorization of `rhsM1` / `rhsM2` when $c = \beta + 1 - \alpha > 0$:
$$b P_{B,M} - m P_{M,B} = \lambda s_B m^\alpha b^\alpha r^c (b^c - (m / r)^c),$$
where $r = (s / s_B)^{1/c} = (s / s_B)^\delta$. -/
theorem flow_eq_factor_of_lt {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {s m b : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    let c := p.beta + 1 - p.alpha
    let r := (s / p.sB) ^ deltaExp p
    b * transitionProb p s m b - m * transitionProb p p.sB b m =
      p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c * (b ^ c - (m / r) ^ c) := by
  intro c r
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hs p.sB_pos) _
  have hrc : r ^ c = s / p.sB := by
    rw [← Real.rpow_mul (div_pos hs p.sB_pos).le, deltaExp_def]
    have hne : -p.alpha + p.beta + 1 ≠ 0 := by linarith
    have hexp : 1 / (-p.alpha + p.beta + 1) * c = 1 := by
      dsimp only [c]; field_simp [hne]; ring
    rw [hexp, Real.rpow_one]
  have hmc : m ^ p.alpha * (m / r) ^ c = m ^ (p.beta + 1) / r ^ c := by
    rw [Real.div_rpow hm hr_pos.le, ← mul_div_assoc,
      ← Real.rpow_add' hm (by linarith [p.one_le_beta])]
    congr 2; dsimp only [c]; ring
  have hbc : b ^ p.alpha * b ^ c = b ^ (p.beta + 1) := by
    rw [← Real.rpow_add' hb (by linarith [p.one_le_beta])]
    congr 1; dsimp only [c]; ring
  have hbr : b * b ^ p.beta = b ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hb (by linarith [p.one_le_beta])]; ring
  have hmr : m * m ^ p.beta = m ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hm (by linarith [p.one_le_beta])]; ring
  rw [transitionProb_apply, transitionProb_apply]
  have hmul :
      p.rate * p.sB * m ^ p.alpha * b ^ p.alpha * r ^ c * (b ^ c - (m / r) ^ c) =
        p.rate * p.sB * r ^ c * m ^ p.alpha * (b ^ p.alpha * b ^ c) -
          p.rate * p.sB * b ^ p.alpha * r ^ c * (m ^ p.alpha * (m / r) ^ c) := by ring
  rw [hmul, hmc, hbc, hrc, ← hbr, ← hmr]
  have hsB_ne : p.sB ≠ 0 := p.sB_pos.ne'
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hsB_ne, hs_ne]

/-- Factorization of `rhsM1` / `rhsM2` when $k = \alpha - \beta - 1 > 0$ and
$\rho = (s / s_B)^\delta = (s_B / s)^{1/k}$:
$$b P_{B,M} - m P_{M,B} = \lambda s m^{\beta+1} b^{\beta+1} (m^k - (\rho b)^k).$$ -/
theorem flow_eq_factor_of_gt {p : ModelParams} (hαβ : 1 < p.alpha - p.beta)
    {s m b : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    let k := p.alpha - p.beta - 1
    let ρ := (s / p.sB) ^ deltaExp p
    b * transitionProb p s m b - m * transitionProb p p.sB b m =
      p.rate * s * m ^ (p.beta + 1) * b ^ (p.beta + 1) * (m ^ k - (ρ * b) ^ k) := by
  intro k ρ
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hs p.sB_pos) _
  have hρk : ρ ^ k = p.sB / s := by
    rw [← Real.rpow_mul (div_pos hs p.sB_pos).le, deltaExp_def]
    have hne : -p.alpha + p.beta + 1 ≠ 0 := by linarith
    have hexp : 1 / (-p.alpha + p.beta + 1) * k = -1 := by
      dsimp only [k]; field_simp [hne]; ring
    rw [hexp, Real.rpow_neg_one, inv_div]
  have hmk : m ^ (p.beta + 1) * m ^ k = m ^ p.alpha := by
    rw [← Real.rpow_add' hm (by linarith [p.one_le_alpha])]
    congr 1; dsimp only [k]; ring
  have hbk : b ^ (p.beta + 1) * (ρ * b) ^ k = ρ ^ k * b ^ p.alpha := by
    rw [Real.mul_rpow hρ_pos.le hb, mul_left_comm,
      ← Real.rpow_add' hb (by linarith [p.one_le_alpha])]
    congr 2; dsimp only [k]; ring
  have hbr : b * b ^ p.beta = b ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hb (by linarith [p.one_le_beta])]; ring
  have hmr : m * m ^ p.beta = m ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hm (by linarith [p.one_le_beta])]; ring
  rw [transitionProb_apply, transitionProb_apply]
  have hmul :
      p.rate * s * m ^ (p.beta + 1) * b ^ (p.beta + 1) * (m ^ k - (ρ * b) ^ k) =
        p.rate * s * (m ^ (p.beta + 1) * m ^ k) * b ^ (p.beta + 1) -
          p.rate * s * m ^ (p.beta + 1) * (b ^ (p.beta + 1) * (ρ * b) ^ k) := by ring
  rw [hmul, hmk, hbk, hρk, ← hbr, ← hmr]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

end FlowFactorHelpers

/-! ### 2. Barrier Helpers and Invariant Boxes ($\alpha - \beta < 1$) -/

section InvariantBox

private lemma hasDerivAt_maxZeroSq_sub_ib (η x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max 0 (η - y)) ^ 2 / 2) (-max 0 (η - x)) x := by
  by_cases h : x < η
  · have hev : ∀ᶠ y in nhds x, (max 0 (η - y)) ^ 2 / 2 = (η - y) ^ 2 / 2 := by
      filter_upwards [eventually_lt_nhds h] with y hy
      rw [max_eq_right (sub_nonneg.mpr hy.le)]
    have hd : HasDerivAt (fun y : ℝ ↦ (η - y) ^ 2 / 2) (-(η - x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ η - y) (-1) x := by
        simpa using (hasDerivAt_const x η).fun_sub (hasDerivAt_id x)
      convert (h1.pow 2).div_const 2 using 1; ring
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [max_eq_right (sub_nonneg.mpr h.le)])
  · push Not at h
    by_cases hgt : η < x
    · have hev : ∀ᶠ y in nhds x, (max 0 (η - y)) ^ 2 / 2 = 0 := by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        rw [max_eq_left (sub_nonpos.mpr hy.le)]; ring
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv
        (by rw [max_eq_left (sub_nonpos.mpr h)]; ring)
    · have heq : x = η := le_antisymm (not_lt.mp hgt) h
      subst heq
      rw [sub_self, max_self, neg_zero, hasDerivAt_iff_isLittleO_nhds_zero]
      have hbd : ∀ y' : ℝ, ‖(max 0 (x - (x + y'))) ^ 2 / 2 - 0‖ ≤ ‖y'‖ ^ 2 / 2 := fun y' ↦ by
        simp only [sub_add_cancel_left, sub_zero, Real.norm_eq_abs]
        have h1 : max 0 (-y') ≤ |y'| := max_le (abs_nonneg _) (neg_le_abs _)
        have h0 : 0 ≤ max 0 (-y') := le_max_left _ _
        rw [abs_of_nonneg (by positivity)]; nlinarith [sq_abs y']
      have ho : (fun y' : ℝ ↦ ‖y'‖ ^ 2 / 2) =o[nhds 0] fun y' : ℝ ↦ y' := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with y' hy'
        rw [Metric.mem_ball, dist_zero_right] at hy'
        have hy_le : ‖y'‖ ≤ 2 * c := hy'.le
        simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y'‖ ^ 2 / 2)] using
          (by nlinarith [norm_nonneg y'] : ‖y'‖ ^ 2 / 2 ≤ c * ‖y'‖)
      rw [Asymptotics.isLittleO_iff] at ho ⊢
      intro c hc
      filter_upwards [ho hc] with y' hy'
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y'‖ ^ 2 / 2)] at hy'
      simpa only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, smul_zero] using (hbd y').trans hy'

private lemma hasDerivAt_maxZeroSq_sub_flip_ib (M x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max 0 (y - M)) ^ 2 / 2) (max 0 (x - M)) x := by
  have heq : (fun y : ℝ ↦ (max 0 (y - M)) ^ 2 / 2) =
      fun y : ℝ ↦ (max 0 (-M - (-y))) ^ 2 / 2 := by ext y; congr 2; ring_nf
  rw [heq]
  exact ((hasDerivAt_maxZeroSq_sub_ib (-M) (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring_nf)

private lemma barrier_term_nonpos_of_antitone {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {g : ℝ → ℝ} (hg : Antitone g) {sM m b r : ℝ} (hsM : 0 < sM) (hr_p : 0 < r)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hr_eq : r = (sM / p.sB) ^ deltaExp p) :
    (g b - g (m / r)) *
      (b * transitionProb p sM m b - m * transitionProb p p.sB b m) ≤ 0 := by
  have hc_pos : 0 < p.beta + 1 - p.alpha := by linarith
  subst hr_eq
  rw [flow_eq_factor_of_lt hαβ hsM hm hb]
  have hfac : 0 ≤ p.rate * p.sB * m ^ p.alpha * b ^ p.alpha *
      ((sM / p.sB) ^ deltaExp p) ^ (p.beta + 1 - p.alpha) := by
    have := Real.rpow_nonneg hm p.alpha; have := Real.rpow_nonneg hb p.alpha
    have := Real.rpow_nonneg (Real.rpow_nonneg (div_pos hsM p.sB_pos).le (deltaExp p))
      (p.beta + 1 - p.alpha)
    positivity [p.rate_pos, p.sB_pos]
  by_cases hcmp : m / (sM / p.sB) ^ deltaExp p ≤ b
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg hcmp))
      (mul_nonneg hfac (sub_nonneg.mpr
        (Real.rpow_le_rpow (div_nonneg hm hr_p.le) hcmp hc_pos.le)))
  · push Not at hcmp
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg hcmp.le))
      (mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.mpr
        (Real.rpow_le_rpow hb hcmp.le hc_pos.le)))

private lemma hasDerivAt_scaled_coord {p : ModelParams} {φ : ℝ → ℝ} {d r : ℝ} (hr : 0 < r)
    {x : ℝ → Fin 3 → ℝ} {s : ℝ} (hds : HasDerivAt x (vecField p (x s)) s) (i : Fin 3)
    (hφ : HasDerivAt φ d (x s i / r)) :
    HasDerivAt (fun u ↦ r * φ (x u i / r)) (d * vecField p (x s) i) s := by
  have hq := (hφ.comp s ((hasDerivAt_coord_ib hds i).div_const r)).const_mul r
  exact hq.congr_deriv (by field_simp [hr.ne'])

private lemma hasDerivAt_lowerBarrier_ib {p : ModelParams} {η r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) {x : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hds : HasDerivAt x (vecField p (x s)) s) :
    HasDerivAt
      (fun u ↦ r₁ * (max 0 (η - x u 0 / r₁)) ^ 2 / 2 +
        r₂ * (max 0 (η - x u 1 / r₂)) ^ 2 / 2 + (max 0 (η - x u 2)) ^ 2 / 2)
      ((max 0 (η - x s 2) - max 0 (η - x s 0 / r₁)) * vecField p (x s) 0 +
        (max 0 (η - x s 2) - max 0 (η - x s 1 / r₂)) * vecField p (x s) 1) s := by
  have hd0 := hasDerivAt_scaled_coord hr₁ hds 0 (hasDerivAt_maxZeroSq_sub_ib η (x s 0 / r₁))
  have hd1 := hasDerivAt_scaled_coord hr₂ hds 1 (hasDerivAt_maxZeroSq_sub_ib η (x s 1 / r₂))
  have hd2 : HasDerivAt (fun u ↦ (max 0 (η - x u 2)) ^ 2 / 2)
      (-(max 0 (η - x s 2)) * vecField p (x s) 2) s := by
    simpa only [Function.comp_def, mul_comm] using
      (hasDerivAt_maxZeroSq_sub_ib η (x s 2)).comp s (hasDerivAt_coord_ib hds 2)
  have hsum := vecField_sum_zero p (x s)
  have hv2 : vecField p (x s) 2 = -(vecField p (x s) 0 + vecField p (x s) 1) := by linarith
  have hfun : (fun u ↦ r₁ * ((max 0 (η - x u 0 / r₁)) ^ 2 / 2) +
        r₂ * ((max 0 (η - x u 1 / r₂)) ^ 2 / 2) + (max 0 (η - x u 2)) ^ 2 / 2) =
      fun u ↦ r₁ * (max 0 (η - x u 0 / r₁)) ^ 2 / 2 +
        r₂ * (max 0 (η - x u 1 / r₂)) ^ 2 / 2 + (max 0 (η - x u 2)) ^ 2 / 2 := by ext u; ring
  exact (((hd0.fun_add hd1).fun_add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (congrFun hfun u).symm)).congr_deriv (by rw [hv2]; ring)

private lemma hasDerivAt_upperBarrier_ib {p : ModelParams} {M r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) {x : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hds : HasDerivAt x (vecField p (x s)) s) :
    HasDerivAt
      (fun u ↦ r₁ * (max 0 (x u 0 / r₁ - M)) ^ 2 / 2 +
        r₂ * (max 0 (x u 1 / r₂ - M)) ^ 2 / 2 + (max 0 (x u 2 - M)) ^ 2 / 2)
      ((max 0 (x s 0 / r₁ - M) - max 0 (x s 2 - M)) * vecField p (x s) 0 +
        (max 0 (x s 1 / r₂ - M) - max 0 (x s 2 - M)) * vecField p (x s) 1) s := by
  have hd0 := hasDerivAt_scaled_coord hr₁ hds 0 (hasDerivAt_maxZeroSq_sub_flip_ib M (x s 0 / r₁))
  have hd1 := hasDerivAt_scaled_coord hr₂ hds 1 (hasDerivAt_maxZeroSq_sub_flip_ib M (x s 1 / r₂))
  have hd2 : HasDerivAt (fun u ↦ (max 0 (x u 2 - M)) ^ 2 / 2)
      (max 0 (x s 2 - M) * vecField p (x s) 2) s := by
    simpa only [Function.comp_def, mul_comm] using
      (hasDerivAt_maxZeroSq_sub_flip_ib M (x s 2)).comp s (hasDerivAt_coord_ib hds 2)
  have hsum := vecField_sum_zero p (x s)
  have hv2 : vecField p (x s) 2 = -(vecField p (x s) 0 + vecField p (x s) 1) := by linarith
  have hfun : (fun u ↦ r₁ * ((max 0 (x u 0 / r₁ - M)) ^ 2 / 2) +
        r₂ * ((max 0 (x u 1 / r₂ - M)) ^ 2 / 2) + (max 0 (x u 2 - M)) ^ 2 / 2) =
      fun u ↦ r₁ * (max 0 (x u 0 / r₁ - M)) ^ 2 / 2 +
        r₂ * (max 0 (x u 1 / r₂ - M)) ^ 2 / 2 + (max 0 (x u 2 - M)) ^ 2 / 2 := by ext u; ring
  exact (((hd0.fun_add hd1).fun_add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (congrFun hfun u).symm)).congr_deriv (by rw [hv2]; ring)

private lemma eq_zero_of_maxZeroSq_sum_ib {a b c : ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsum : r₁ * a ^ 2 / 2 + r₂ * b ^ 2 / 2 + c ^ 2 / 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have p0 : 0 ≤ r₁ * a ^ 2 / 2 := by positivity
  have p1 : 0 ≤ r₂ * b ^ 2 / 2 := by positivity
  have p2 : 0 ≤ c ^ 2 / 2 := by positivity
  have hzero : ∀ {r z : ℝ}, 0 < r → r * z ^ 2 / 2 ≤ 0 → z = 0 := fun {r z} hr hle ↦ by
    by_contra h
    have : 0 < r * z ^ 2 / 2 := by positivity
    linarith
  exact ⟨hzero hr₁ (by linarith), hzero hr₂ (by linarith), hzero one_pos (by linarith)⟩

private lemma lowerBarrier_eq_zero_of_nonneg {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {x₀ : Fin 3 → ℝ} {T a : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x) (ha0 : 0 ≤ a) (haT : a ≤ T)
    (hnn : ∀ s ∈ Icc 0 a, 0 ≤ x s 0 ∧ 0 ≤ x s 1 ∧ 0 ≤ x s 2) :
    let r₁ := (p.sM1 / p.sB) ^ deltaExp p
    let r₂ := (p.sM2 / p.sB) ^ deltaExp p
    let η := min (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2))
    η * r₁ ≤ x a 0 ∧ η * r₂ ≤ x a 1 ∧ η ≤ x a 2 := by
  intro r₁ r₂ η
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hg_anti : Antitone (fun z : ℝ ↦ max 0 (η - z)) :=
    fun _ _ hxy ↦ max_le_max le_rfl (sub_le_sub_left hxy η)
  let E : ℝ → ℝ := fun s ↦
    r₁ * (max 0 (η - x s 0 / r₁)) ^ 2 / 2 +
      r₂ * (max 0 (η - x s 1 / r₂)) ^ 2 / 2 +
      (max 0 (η - x s 2)) ^ 2 / 2
  have hcont_sub : ∀ {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) (r : ℝ),
      ContinuousOn (fun t ↦ r * (max 0 (η - f t)) ^ 2 / 2) (Icc 0 a) := fun hf r ↦
    (continuousOn_const.mul
      ((ContinuousOn.sup continuousOn_const (continuousOn_const.sub hf)).pow 2)).div_const 2
  have hE_cont : ContinuousOn E (Icc 0 a) := by
    have hc0 := (continuousOn_coord_ib hx.continuousOn 0).mono (Icc_subset_Icc_right haT)
    have hc1 := (continuousOn_coord_ib hx.continuousOn 1).mono (Icc_subset_Icc_right haT)
    have hc2 := (continuousOn_coord_ib hx.continuousOn 2).mono (Icc_subset_Icc_right haT)
    simpa only [E, one_mul] using
      ((hcont_sub (hc0.div_const r₁) r₁).fun_add (hcont_sub (hc1.div_const r₂) r₂)).fun_add
        (hcont_sub hc2 1)
  have hE_le : E a ≤ E 0 :=
    antitoneOn_Icc_of_deriv_nonpos_ib hE_cont
      (fun s hs ↦ hasDerivAt_lowerBarrier_ib hr₁ hr₂
        (hx.hasDerivAt ⟨hs.1, hs.2.trans_le haT⟩))
      (fun s hs ↦ by
        obtain ⟨hs0, hs1, hs2⟩ := hnn s ⟨hs.1.le, hs.2.le⟩
        have t1 := barrier_term_nonpos_of_antitone hαβ hg_anti p.sM1_pos hr₁ hs0 hs2 rfl
        have t2 := barrier_term_nonpos_of_antitone hαβ hg_anti p.sM2_pos hr₂ hs1 hs2 rfl
        simpa [vecField_zero, vecField_one, rhsM1_def, rhsM2_def] using add_nonpos t1 t2)
      ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  have hE0 : E 0 = 0 := by
    have h1 : η ≤ x₀ 0 / r₁ := min_le_left _ _
    have h2 : η ≤ x₀ 1 / r₂ := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : η ≤ x₀ 2 := (min_le_right _ _).trans (min_le_right _ _)
    simp only [E, hx.apply_zero, max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2),
      max_eq_left (sub_nonpos.mpr h3)]
    ring
  have hEa : E a = 0 :=
    le_antisymm (hE_le.trans_eq hE0) (by dsimp only [E]; positivity [hr₁.le, hr₂.le])
  obtain ⟨hm0, hm1, hm2⟩ := eq_zero_of_maxZeroSq_sum_ib hr₁ hr₂ hEa
  exact ⟨(le_div_iff₀ hr₁).mp (sub_nonpos.mp ((le_max_right 0 _).trans_eq hm0)),
    (le_div_iff₀ hr₂).mp (sub_nonpos.mp ((le_max_right 0 _).trans_eq hm1)),
    by linarith [(le_max_right 0 (η - x a 2)).trans_eq hm2]⟩

private lemma upperBarrier_le_of_nonneg {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {x₀ : Fin 3 → ℝ} {T a : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x) (ha0 : 0 ≤ a) (haT : a ≤ T)
    (hnn : ∀ s ∈ Icc 0 a, 0 ≤ x s 0 ∧ 0 ≤ x s 1 ∧ 0 ≤ x s 2) :
    let r₁ := (p.sM1 / p.sB) ^ deltaExp p
    let r₂ := (p.sM2 / p.sB) ^ deltaExp p
    let M := max (x₀ 0 / r₁) (max (x₀ 1 / r₂) (x₀ 2))
    x a 0 ≤ M * r₁ ∧ x a 1 ≤ M * r₂ ∧ x a 2 ≤ M := by
  intro r₁ r₂ M
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hg_anti : Antitone (fun z : ℝ ↦ -max 0 (z - M)) :=
    fun _ _ hxy ↦ neg_le_neg (max_le_max le_rfl (sub_le_sub_right hxy M))
  let Eup : ℝ → ℝ := fun s ↦
    r₁ * (max 0 (x s 0 / r₁ - M)) ^ 2 / 2 +
      r₂ * (max 0 (x s 1 / r₂ - M)) ^ 2 / 2 +
      (max 0 (x s 2 - M)) ^ 2 / 2
  have hcont_flip : ∀ {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 a)) (r : ℝ),
      ContinuousOn (fun t ↦ r * (max 0 (f t - M)) ^ 2 / 2) (Icc 0 a) := fun hf r ↦
    (continuousOn_const.mul
      ((ContinuousOn.sup continuousOn_const (hf.sub continuousOn_const)).pow 2)).div_const 2
  have hEup_cont : ContinuousOn Eup (Icc 0 a) := by
    have hc0 := (continuousOn_coord_ib hx.continuousOn 0).mono (Icc_subset_Icc_right haT)
    have hc1 := (continuousOn_coord_ib hx.continuousOn 1).mono (Icc_subset_Icc_right haT)
    have hc2 := (continuousOn_coord_ib hx.continuousOn 2).mono (Icc_subset_Icc_right haT)
    simpa only [Eup, one_mul] using
      ((hcont_flip (hc0.div_const r₁) r₁).fun_add (hcont_flip (hc1.div_const r₂) r₂)).fun_add
        (hcont_flip hc2 1)
  have hEup_le : Eup a ≤ Eup 0 :=
    antitoneOn_Icc_of_deriv_nonpos_ib hEup_cont
      (fun s hs ↦ hasDerivAt_upperBarrier_ib hr₁ hr₂
        (hx.hasDerivAt ⟨hs.1, hs.2.trans_le haT⟩))
      (fun s hs ↦ by
        obtain ⟨hs0, hs1, hs2⟩ := hnn s ⟨hs.1.le, hs.2.le⟩
        have t1 := barrier_term_nonpos_of_antitone hαβ hg_anti p.sM1_pos hr₁ hs0 hs2 rfl
        have t2 := barrier_term_nonpos_of_antitone hαβ hg_anti p.sM2_pos hr₂ hs1 hs2 rfl
        simp only [neg_sub_neg] at t1 t2
        simpa [vecField_zero, vecField_one, rhsM1_def, rhsM2_def] using add_nonpos t1 t2)
      ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  have hEup0 : Eup 0 = 0 := by
    have h1 : x₀ 0 / r₁ ≤ M := le_max_left _ _
    have h2 : x₀ 1 / r₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : x₀ 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    simp only [Eup, hx.apply_zero, max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2),
      max_eq_left (sub_nonpos.mpr h3)]
    ring
  have hEupa : Eup a = 0 :=
    le_antisymm (hEup_le.trans_eq hEup0) (by dsimp only [Eup]; positivity [hr₁.le, hr₂.le])
  obtain ⟨hm0, hm1, hm2⟩ := eq_zero_of_maxZeroSq_sum_ib hr₁ hr₂ hEupa
  exact ⟨(div_le_iff₀ hr₁).mp (sub_nonpos.mp ((le_max_right 0 _).trans_eq hm0)),
    (div_le_iff₀ hr₂).mp (sub_nonpos.mp ((le_max_right 0 _).trans_eq hm1)),
    by linarith [(le_max_right 0 (x a 2 - M)).trans_eq hm2]⟩

/-- Positive invariance of the compact interior box
$K(\eta, M) = \{x \mid \eta r_1 \le x_0 \le M r_1,\;
  \eta r_2 \le x_1 \le M r_2,\; \eta \le x_2 \le M\}$
for any local forward ODE solution on $[0, T]$ starting with strictly positive coordinates
when $\alpha - \beta < 1$. -/
theorem localSol_mem_invariantBox_of_lt {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {x₀ : Fin 3 → ℝ} (hx0 : 0 < x₀ 0) (hx1 : 0 < x₀ 1) (hx2 : 0 < x₀ 2)
    {T : ℝ} {x : ℝ → Fin 3 → ℝ} (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x) :
    let r₁ := (p.sM1 / p.sB) ^ deltaExp p
    let r₂ := (p.sM2 / p.sB) ^ deltaExp p
    let η := min (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2))
    let M := max (x₀ 0 / r₁) (max (x₀ 1 / r₂) (x₀ 2))
    0 < η ∧ ∀ t ∈ Icc 0 T,
      η * r₁ ≤ x t 0 ∧ x t 0 ≤ M * r₁ ∧
      η * r₂ ≤ x t 1 ∧ x t 1 ≤ M * r₂ ∧
      η ≤ x t 2 ∧ x t 2 ≤ M := by
  intro r₁ r₂ η M
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hη_pos : 0 < η := lt_min (div_pos hx0 hr₁) (lt_min (div_pos hx1 hr₂) hx2)
  refine ⟨hη_pos, ?_⟩
  set η' : ℝ := η / 2
  have hη'_pos : 0 < η' := half_pos hη_pos
  have hη_gt : η' < η := half_lt_self hη_pos
  have hc0 : ContinuousOn (fun s ↦ x s 0) (Icc 0 T) := continuousOn_coord_ib hx.continuousOn 0
  have hc1 : ContinuousOn (fun s ↦ x s 1) (Icc 0 T) := continuousOn_coord_ib hx.continuousOn 1
  have hc2 : ContinuousOn (fun s ↦ x s 2) (Icc 0 T) := continuousOn_coord_ib hx.continuousOn 2
  have hpos_on : ∀ s ∈ Icc 0 T,
      η' * r₁ < x s 0 ∧ η' * r₂ < x s 1 ∧ η' < x s 2 := by
    by_contra hnot
    push Not at hnot
    let bad : Set ℝ := {s ∈ Icc 0 T | x s 0 ≤ η' * r₁ ∨ x s 1 ≤ η' * r₂ ∨ x s 2 ≤ η'}
    have hclosed : IsClosed bad := by
      have hsub : bad = (Icc 0 T ∩ (fun s ↦ x s 0) ⁻¹' Iic (η' * r₁)) ∪
          (Icc 0 T ∩ (fun s ↦ x s 1) ⁻¹' Iic (η' * r₂)) ∪
          (Icc 0 T ∩ (fun s ↦ x s 2) ⁻¹' Iic η') := by
        ext s; simp only [bad, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]
        tauto
      rw [hsub]
      exact ((hc0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        (hc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)).union
        (hc2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    obtain ⟨t₀, ht₀, hbad_ne⟩ := hnot
    have hne : bad.Nonempty := ⟨t₀, ht₀, by
      by_contra hok; push Not at hok; exact (hbad_ne hok.1 hok.2.1).not_gt hok.2.2⟩
    have hbdd : BddBelow bad := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tstar := sInf bad
    have htstar_mem : tstar ∈ bad := hclosed.csInf_mem hne hbdd
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 (fun h0 ↦ ?_)
      have hbad0 := htstar_mem.2
      rw [← h0, hx.apply_zero] at hbad0
      have h1 : η' * r₁ < x₀ 0 := by
        nlinarith [(le_div_iff₀ hr₁).mp (min_le_left (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2)))]
      have h2 : η' * r₂ < x₀ 1 := by
        nlinarith [(le_div_iff₀ hr₂).mp
          ((min_le_right (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2))).trans (min_le_left _ _))]
      have h3 : η' < x₀ 2 := by
        have := (min_le_right (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2))).trans (min_le_right _ _)
        linarith
      rcases hbad0 with h | h | h <;> linarith
    have hnonneg_on : ∀ s ∈ Icc 0 tstar, 0 ≤ x s 0 ∧ 0 ≤ x s 1 ∧ 0 ≤ x s 2 := fun s hs ↦ by
      by_cases hs_lt : s < tstar
      · have hnotbad : s ∉ bad := fun hmem ↦ not_lt_of_ge (csInf_le hbdd hmem) hs_lt
        have hok : ¬ (x s 0 ≤ η' * r₁ ∨ x s 1 ≤ η' * r₂ ∨ x s 2 ≤ η') :=
          fun h ↦ hnotbad ⟨⟨hs.1, hs.2.trans htstar_mem.1.2⟩, h⟩
        push Not at hok
        exact ⟨(mul_pos hη'_pos hr₁).le.trans hok.1.le,
          (mul_pos hη'_pos hr₂).le.trans hok.2.1.le, hη'_pos.le.trans hok.2.2.le⟩
      · have hseq : s = tstar := le_antisymm hs.2 (not_lt.mp hs_lt)
        subst hseq
        have hsub0 : ∀ᶠ u in 𝓝[Ioo 0 tstar] tstar, η' * r₁ ≤ x u 0 :=
          eventually_nhdsWithin_of_forall fun u hu ↦ by
            by_contra hlt
            exact not_lt_of_ge (csInf_le hbdd ⟨⟨hu.1.le, hu.2.le.trans htstar_mem.1.2⟩,
              Or.inl (not_le.mp hlt).le⟩) hu.2
        have hsub1 : ∀ᶠ u in 𝓝[Ioo 0 tstar] tstar, η' * r₂ ≤ x u 1 :=
          eventually_nhdsWithin_of_forall fun u hu ↦ by
            by_contra hlt
            exact not_lt_of_ge (csInf_le hbdd ⟨⟨hu.1.le, hu.2.le.trans htstar_mem.1.2⟩,
              Or.inr (Or.inl (not_le.mp hlt).le)⟩) hu.2
        have hsub2 : ∀ᶠ u in 𝓝[Ioo 0 tstar] tstar, η' ≤ x u 2 :=
          eventually_nhdsWithin_of_forall fun u hu ↦ by
            by_contra hlt
            exact not_lt_of_ge (csInf_le hbdd ⟨⟨hu.1.le, hu.2.le.trans htstar_mem.1.2⟩,
              Or.inr (Or.inr (not_le.mp hlt).le)⟩) hu.2
        have hne_f : (𝓝[Ioo 0 tstar] tstar).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htstar_pos.ne]
          exact ⟨le_of_lt htstar_pos, le_rfl⟩
        have hmono : Ioo 0 tstar ⊆ Icc 0 T := fun u hu ↦ ⟨hu.1.le, hu.2.le.trans htstar_mem.1.2⟩
        exact ⟨(mul_pos hη'_pos hr₁).le.trans (ge_of_tendsto
            ((hc0.continuousWithinAt htstar_mem.1).tendsto.mono_left (nhdsWithin_mono _ hmono))
            hsub0),
          (mul_pos hη'_pos hr₂).le.trans (ge_of_tendsto
            ((hc1.continuousWithinAt htstar_mem.1).tendsto.mono_left (nhdsWithin_mono _ hmono))
            hsub1),
          hη'_pos.le.trans (ge_of_tendsto
            ((hc2.continuousWithinAt htstar_mem.1).tendsto.mono_left (nhdsWithin_mono _ hmono))
            hsub2)⟩
    obtain ⟨hm1_ge, hm2_ge, hb_ge⟩ :=
      lowerBarrier_eq_zero_of_nonneg hαβ hx htstar_mem.1.1 htstar_mem.1.2 hnonneg_on
    rcases htstar_mem.2 with h | h | h
    · linarith [mul_pos (sub_pos.mpr hη_gt) hr₁]
    · linarith [mul_pos (sub_pos.mpr hη_gt) hr₂]
    · linarith
  have hnonneg_T : ∀ s ∈ Icc 0 T, 0 ≤ x s 0 ∧ 0 ≤ x s 1 ∧ 0 ≤ x s 2 := fun s hs ↦
    ⟨(mul_pos hη'_pos hr₁).le.trans (hpos_on s hs).1.le,
      (mul_pos hη'_pos hr₂).le.trans (hpos_on s hs).2.1.le,
      hη'_pos.le.trans (hpos_on s hs).2.2.le⟩
  intro t ht
  obtain ⟨hl0, hl1, hl2⟩ := lowerBarrier_eq_zero_of_nonneg hαβ hx ht.1 ht.2
    (fun s hs ↦ hnonneg_T s ⟨hs.1, hs.2.trans ht.2⟩)
  obtain ⟨hu0, hu1, hu2⟩ := upperBarrier_le_of_nonneg hαβ hx ht.1 ht.2
    (fun s hs ↦ hnonneg_T s ⟨hs.1, hs.2.trans ht.2⟩)
  exact ⟨hl0, hu0, hl1, hu1, hl2, hu2⟩

/-- Positive invariance of the compact interior box
$K(\eta, M) = \{x \in \Delta_2 \mid \eta r_1 \le x_0 \le M r_1,\;
  \eta r_2 \le x_1 \le M r_2,\; \eta \le x_2 \le M\}$
for any global forward ODE solution starting in `openSimplex` when $\alpha - \beta < 1$. -/
theorem globalSol_mem_invariantBox_of_lt {p : ModelParams} (hαβ : p.alpha - p.beta < 1)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ openSimplex) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    let r₁ := (p.sM1 / p.sB) ^ deltaExp p
    let r₂ := (p.sM2 / p.sB) ^ deltaExp p
    let η := min (x₀ 0 / r₁) (min (x₀ 1 / r₂) (x₀ 2))
    let M := max (x₀ 0 / r₁) (max (x₀ 1 / r₂) (x₀ 2))
    0 < η ∧ ∀ t ≥ 0,
      η * r₁ ≤ x t 0 ∧ x t 0 ≤ M * r₁ ∧
      η * r₂ ≤ x t 1 ∧ x t 1 ≤ M * r₂ ∧
      η ≤ x t 2 ∧ x t 2 ≤ M := by
  intro r₁ r₂ η M
  obtain ⟨hx0, hx1, hx2, _⟩ := mem_openSimplex_iff.mp hx₀
  exact ⟨(localSol_mem_invariantBox_of_lt hαβ hx0 hx1 hx2 (hx.restrict_Icc le_rfl)).1,
    fun t ht ↦ (localSol_mem_invariantBox_of_lt hαβ hx0 hx1 hx2 (hx.restrict_Icc ht)).2
      t ⟨ht, le_rfl⟩⟩

end InvariantBox

/-! ### 3. Lyapunov Stability of $E_7$ ($\alpha - \beta < 1$) -/

section LyapunovStability

/-- The interior coexistence equilibrium $E_7$ is Lyapunov stable for `vecField p` whenever
$\alpha - \beta < 1$. -/
theorem isLyapunovStable_vecField_eqE7 {p : ModelParams} (hαβ : p.alpha - p.beta < 1) :
    ODE.IsLyapunovStable (vecField p) (eqE7 p) := by
  rw [ODE.isLyapunovStable_iff]
  refine ⟨vecField_eqE7 (ne_of_lt hαβ), fun ε hε ↦ ?_⟩
  let r₁ := (p.sM1 / p.sB) ^ deltaExp p
  let r₂ := (p.sM2 / p.sB) ^ deltaExp p
  let bStar := eqE7 p 2
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hd : 0 < 1 + r₁ + r₂ := by positivity
  have hbStar : 0 < bStar := by
    have heq : bStar = 1 / (1 + r₁ + r₂) := by
      simp only [bStar, eqE7_def, r₁, r₂, Matrix.cons_val]
    exact heq ▸ div_pos one_pos hd
  have heq0 : eqE7 p 0 = r₁ * bStar := by
    simp only [eqE7_def, bStar, r₁, Matrix.cons_val_zero, Matrix.cons_val, mul_one_div]
  have heq1 : eqE7 p 1 = r₂ * bStar := by
    simp only [eqE7_def, bStar, r₂, Matrix.cons_val_one, Matrix.cons_val, mul_one_div]
  let rMin := min r₁ (min r₂ 1)
  let rMax := max r₁ (max r₂ 1)
  have hrMin : 0 < rMin := lt_min hr₁ (lt_min hr₂ one_pos)
  have hrMax : 0 < rMax := lt_of_lt_of_le one_pos ((le_max_right r₂ 1).trans (le_max_right r₁ _))
  have hrMin_le1 : rMin ≤ r₁ := min_le_left _ _
  have hrMin_le2 : rMin ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hrMin_le3 : rMin ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hrMax_ge1 : r₁ ≤ rMax := le_max_left _ _
  have hrMax_ge2 : r₂ ≤ rMax := (le_max_left _ _).trans (le_max_right _ _)
  have hrMax_ge3 : 1 ≤ rMax := (le_max_right _ _).trans (le_max_right _ _)
  let δ := min (min (r₁ * bStar) (min (r₂ * bStar) bStar)) (ε * rMin / (4 * rMax))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le0 : δ ≤ r₁ * bStar := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le1 : δ ≤ r₂ * bStar :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le2 : δ ≤ bStar := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_eps : δ ≤ ε * rMin / (4 * rMax) := min_le_right _ _
  refine ⟨δ, hδ_pos, fun T _ x hx hx0_dist t ht ↦ ?_⟩
  have hcoord_init : ∀ i : Fin 3, |x 0 i - eqE7 p i| < δ := fun i ↦ by
    have hi : |x 0 i - eqE7 p i| ≤ ‖x 0 - eqE7 p‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x 0 - eqE7 p) i
    exact hi.trans_lt hx0_dist
  obtain ⟨h0_lo, h0_hi⟩ := abs_sub_lt_iff.mp (hcoord_init 0)
  obtain ⟨h1_lo, h1_hi⟩ := abs_sub_lt_iff.mp (hcoord_init 1)
  obtain ⟨h2_lo, h2_hi⟩ := abs_sub_lt_iff.mp (hcoord_init 2)
  have hx0_pos : 0 < x 0 0 := by linarith
  have hx1_pos : 0 < x 0 1 := by linarith
  have hx2_pos : 0 < x 0 2 := by linarith
  have hdiv_lo : ∀ {r z : ℝ}, 0 < r → rMin ≤ r → r * bStar - δ < z → bStar - δ / rMin < z / r :=
    fun {r z} hr hrle hz ↦ by
      have h1 : δ / r ≤ δ / rMin := div_le_div_of_nonneg_left hδ_pos.le hrMin hrle
      have h2 : (r * bStar - δ) / r < z / r := div_lt_div_of_pos_right hz hr
      have h3 : (r * bStar - δ) / r = bStar - δ / r := by field_simp [hr.ne']
      linarith
  have hdiv_hi : ∀ {r z : ℝ}, 0 < r → rMin ≤ r → z < r * bStar + δ → z / r < bStar + δ / rMin :=
    fun {r z} hr hrle hz ↦ by
      have h1 : δ / r ≤ δ / rMin := div_le_div_of_nonneg_left hδ_pos.le hrMin hrle
      have h2 : z / r < (r * bStar + δ) / r := div_lt_div_of_pos_right hz hr
      have h3 : (r * bStar + δ) / r = bStar + δ / r := by field_simp [hr.ne']
      linarith
  have h1_rMin : δ ≤ δ / rMin :=
    (le_div_iff₀ hrMin).mpr (mul_le_of_le_one_right hδ_pos.le hrMin_le3)
  let η := min (x 0 0 / r₁) (min (x 0 1 / r₂) (x 0 2))
  let M := max (x 0 0 / r₁) (max (x 0 1 / r₂) (x 0 2))
  have hη_gt : bStar - δ / rMin < η := lt_min
    (hdiv_lo hr₁ hrMin_le1 (by linarith))
    (lt_min (hdiv_lo hr₂ hrMin_le2 (by linarith)) (by linarith))
  have hM_lt : M < bStar + δ / rMin := max_lt
    (hdiv_hi hr₁ hrMin_le1 (by linarith))
    (max_lt (hdiv_hi hr₂ hrMin_le2 (by linarith)) (by linarith))
  obtain ⟨_, hbox⟩ := localSol_mem_invariantBox_of_lt hαβ hx0_pos hx1_pos hx2_pos hx
  obtain ⟨hb0_lo, hb0_hi, hb1_lo, hb1_hi, hb2_lo, hb2_hi⟩ := hbox t ht
  have hd_bound : δ / rMin * rMax ≤ ε / 4 := by
    have hmul1 : δ * (4 * rMax) ≤ ε * rMin :=
      (le_div_iff₀ (by positivity : 0 < 4 * rMax)).mp hδ_eps
    have hdiv : δ * rMax / rMin ≤ ε / 4 := (div_le_iff₀ hrMin).mpr (by linarith)
    linarith [div_mul_eq_mul_div δ rMin rMax]
  have hd_nn : 0 ≤ δ / rMin := div_nonneg hδ_pos.le hrMin.le
  have hnorm_le : ‖x t - eqE7 p‖ ≤ ε / 4 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 4)]
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i
    · have hlo : (bStar - δ / rMin) * r₁ ≤ x t 0 :=
        (mul_le_mul_of_nonneg_right hη_gt.le hr₁.le).trans hb0_lo
      have hhi : x t 0 ≤ (bStar + δ / rMin) * r₁ :=
        hb0_hi.trans (mul_le_mul_of_nonneg_right hM_lt.le hr₁.le)
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |x t 0 - eqE7 p 0| ≤ δ / rMin * r₁).trans
        ((mul_le_mul_of_nonneg_left hrMax_ge1 hd_nn).trans hd_bound)
    · have hlo : (bStar - δ / rMin) * r₂ ≤ x t 1 :=
        (mul_le_mul_of_nonneg_right hη_gt.le hr₂.le).trans hb1_lo
      have hhi : x t 1 ≤ (bStar + δ / rMin) * r₂ :=
        hb1_hi.trans (mul_le_mul_of_nonneg_right hM_lt.le hr₂.le)
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |x t 1 - eqE7 p 1| ≤ δ / rMin * r₂).trans
        ((mul_le_mul_of_nonneg_left hrMax_ge2 hd_nn).trans hd_bound)
    · have hlo : bStar - δ / rMin ≤ x t 2 := hη_gt.le.trans hb2_lo
      have hhi : x t 2 ≤ bStar + δ / rMin := hb2_hi.trans hM_lt.le
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |x t 2 - eqE7 p 2| ≤ δ / rMin * 1).trans
        ((mul_le_mul_of_nonneg_left hrMax_ge3 hd_nn).trans hd_bound)
  linarith

end LyapunovStability

end Papers.arxiv_2306_09041
