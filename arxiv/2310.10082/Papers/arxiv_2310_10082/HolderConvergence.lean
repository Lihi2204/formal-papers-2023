module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10082.Defs
public import Papers.arxiv_2310_10082.HolderLemma
public import Papers.arxiv_2310_10082.StepsizeSchedules

/-!
# Universal AC-FGM Convergence for Hölder Continuous Subgradients

Section 3 convergence theory for the Auto-Conditioned Fast Gradient Method (AC-FGM) under
`(ν, Lν)`-Hölder continuous subgradients (`ν ∈ [0, 1]`) on a real inner product space `H`
(`arXiv:2310.10082`, source `arxiv_20240816.tex`).

## Main declarations

- **Hölder local smoothness estimator**: `holderLocalLip`, `holderLocalLip_def`,
  `holderLocalLip_one`, `holderLocalLip_of_two_le`, `holderLocalLip_nonneg`,
  `holderLocalLip_bregman_le`, `HasSubgradHolder.holderLocalLip_le_scale_one`,
  `HasSubgradHolder.holderLocalLip_le_scale_of_two_le`,
  `HasSubgradHolder.holderLocalLip_le_rpow_one`,
  `HasSubgradHolder.holderLocalLip_le_rpow_of_two_le`.
- **Recursive energy inequality (Proposition 2)**: `acfgmHolderDelta`, `acfgmHolderDelta_def`,
  `acfgmHolderDelta_two`, `acfgm_holder_prop2`.
- **Averaged-iterate convergence (Theorem 2)**: `acfgm_holder_energy_ineq`,
  `acfgm_holder_avg_iterate_le`.
- **Uniformly optimal rates and oracle complexity (Corollary 3)**: `rpow_holder_rate_identity`,
  `acfgm_holder_runningMaxLip_le`, `acfgm_holder_cor3_fixed_le`,
  `acfgm_holder_cor3_adaptive_le`, `acfgm_holder_oracle_complexity_fixed`,
  `acfgm_holder_oracle_complexity_adaptive`, `acfgm_holder_init_step_inv_le`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- `\eqref{define_tilde_L}`: `holderLocalLip`, `holderLocalLip_def`, `holderLocalLip_one`,
  `holderLocalLip_of_two_le`, `holderLocalLip_nonneg`,
  `HasSubgradHolder.holderLocalLip_le_scale_one`,
  `HasSubgradHolder.holderLocalLip_le_scale_of_two_le`,
  `HasSubgradHolder.holderLocalLip_le_rpow_one`,
  `HasSubgradHolder.holderLocalLip_le_rpow_of_two_le`.
- `\label{prop_2}` (`\eqref{theorem_2_eq1}`, `\eqref{theorem_2_eq4}`):
  `holderLocalLip_bregman_le`, `acfgmHolderDelta`, `acfgmHolderDelta_def`,
  `acfgmHolderDelta_two`, `acfgm_holder_prop2`.
- `\label{theorem_universal_optimal}` (`\eqref{theorem_2_eq6}`):
  `acfgm_holder_energy_ineq`, `acfgm_holder_avg_iterate_le`.
- `\label{corollary_uniform_optimal}`, `\eqref{def_tilde_L_0}`, and oracle complexity:
  `rpow_holder_rate_identity`, `acfgm_holder_runningMaxLip_le`,
  `acfgm_holder_cor3_fixed_le`, `acfgm_holder_cor3_adaptive_le`,
  `acfgm_holder_oracle_complexity_fixed`, `acfgm_holder_oracle_complexity_adaptive`,
  `acfgm_holder_init_step_inv_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

/-! ### Hölder local smoothness estimator -/

section HolderLocalLip

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Perturbed local smoothness estimator $\tilde L_t(\varepsilon)$ for AC-FGM in the Hölder
continuous setting: at $t = 1$ it equals `holderLocalLipInit ε (x 0) (x 1) g`, and for $t \ne 1$
it equals $\|g(x_t) - g(x_{t-1})\|^2 / (2(f(x_{t-1}) - f(x_t) - \langle g(x_t), x_{t-1} - x_t
\rangle) + \varepsilon / \tau_t)$. -/
def holderLocalLip (f : H → ℝ) (g : H → H) (τ : ℕ → ℝ) (ε : ℝ) (x : ℕ → H) (t : ℕ) : ℝ :=
  if t = 1 then holderLocalLipInit ε (x 0) (x 1) g
  else ‖g (x t) - g (x (t - 1))‖ ^ 2 /
    (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t)

/-- Definitional unfolding of `holderLocalLip`. -/
theorem holderLocalLip_def (f : H → ℝ) (g : H → H) (τ : ℕ → ℝ) (ε : ℝ) (x : ℕ → H) (t : ℕ) :
    holderLocalLip f g τ ε x t =
      if t = 1 then holderLocalLipInit ε (x 0) (x 1) g
      else ‖g (x t) - g (x (t - 1))‖ ^ 2 /
        (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t) := rfl

@[simp]
theorem holderLocalLip_one (f : H → ℝ) (g : H → H) (τ : ℕ → ℝ) (ε : ℝ) (x : ℕ → H) :
    holderLocalLip f g τ ε x 1 = holderLocalLipInit ε (x 0) (x 1) g := by
  simp [holderLocalLip_def]

/-- Evaluation formula for `holderLocalLip` when `2 ≤ t`. -/
theorem holderLocalLip_of_two_le (f : H → ℝ) (g : H → H) (τ : ℕ → ℝ) (ε : ℝ) (x : ℕ → H)
    {t : ℕ} (ht : 2 ≤ t) :
    holderLocalLip f g τ ε x t = ‖g (x t) - g (x (t - 1))‖ ^ 2 /
      (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t) := by
  simp [holderLocalLip_def, show t ≠ 1 by omega]

/-- Nonnegativity of `holderLocalLip f g τ ε x t` for `1 ≤ t` when `0 < ε`, `g` is a subgradient
oracle on `X` containing `x (t - 1)` and `x t`, and `0 < τ t` whenever `2 ≤ t`. -/
theorem holderLocalLip_nonneg {X : Set H} {f : H → ℝ} {g : H → H} {τ : ℕ → ℝ} {ε : ℝ}
    {x : ℕ → H} {t : ℕ} (ht : 1 ≤ t) (hε : 0 < ε) (hg : IsSubgradOn f g X)
    (hxt1 : x (t - 1) ∈ X) (hxt : x t ∈ X) (hτ : 2 ≤ t → 0 < τ t) :
    0 ≤ holderLocalLip f g τ ε x t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [holderLocalLip_one]; exact holderLocalLipInit_nonneg ε (x 0) (x 1) g
  · rw [holderLocalLip_of_two_le f g τ ε x ht2]
    have hres := hg.bregmanRes_nonneg hxt hxt1
    have hdiv : 0 < ε / τ t := div_pos hε (hτ ht2)
    exact div_nonneg (sq_nonneg _) (by linarith)

/-- Inexact Bregman-residual lower bound for `2 ≤ t`, handling the zero-gradient-difference case
`g (x t) = g (x (t - 1))` under Lean's `0 / 0 = 0` convention. -/
theorem holderLocalLip_bregman_le {X : Set H} {f : H → ℝ} {g : H → H} {τ : ℕ → ℝ} {ε : ℝ}
    {x : ℕ → H} {t : ℕ} (ht : 2 ≤ t) (hε : 0 < ε) (hτ : 0 < τ t) (hg : IsSubgradOn f g X)
    (hxt1 : x (t - 1) ∈ X) (hxt : x t ∈ X) :
    ‖g (x t) - g (x (t - 1))‖ ^ 2 / (2 * holderLocalLip f g τ ε x t) - ε / (2 * τ t) ≤
      f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ := by
  set r : ℝ := f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ
  have hr : 0 ≤ r := hg.bregmanRes_nonneg hxt hxt1
  have hden : 0 < 2 * r + ε / τ t := by linarith [div_pos hε hτ]
  rw [holderLocalLip_of_two_le f g τ ε x ht]
  by_cases hgrad : g (x t) = g (x (t - 1))
  · simp only [hgrad, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, div_zero, zero_sub]
    linarith [div_pos hε (by positivity : 0 < 2 * τ t)]
  · have hgnz : ‖g (x t) - g (x (t - 1))‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hgrad)
    have hid : ‖g (x t) - g (x (t - 1))‖ ^ 2 / (2 * (‖g (x t) - g (x (t - 1))‖ ^ 2 /
        (2 * r + ε / τ t))) - ε / (2 * τ t) = r := by
      field_simp [hgnz, hden.ne', hτ.ne']; ring
    exact hid.le

/-- Upper bound on `holderLocalLip f g τ ε x 1` in terms of `holderQuadraticScale ν Lν (ε / 4)`
under `HasSubgradHolder ν Lν f g` and `0 < ε`. -/
theorem HasSubgradHolder.holderLocalLip_le_scale_one {ν Lν ε : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasSubgradHolder ν Lν f g) (hε : 0 < ε) (τ : ℕ → ℝ) (x : ℕ → H) :
    holderLocalLip f g τ ε x 1 ≤ holderQuadraticScale ν Lν (ε / 4) := by
  rw [holderLocalLip_one]; exact h.holderLocalLipInit_le hε (x 0) (x 1)

/-- Upper bound on `holderLocalLip f g τ ε x t` for `2 ≤ t` in terms of
`holderQuadraticScale ν Lν (ε / τ t)` under `HasSubgradHolder ν Lν f g`, `0 < ε`, and `0 < τ t`. -/
theorem HasSubgradHolder.holderLocalLip_le_scale_of_two_le {ν Lν ε : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasSubgradHolder ν Lν f g) (hε : 0 < ε) {τ : ℕ → ℝ} {t : ℕ} (ht : 2 ≤ t)
    (hτ : 0 < τ t) (x : ℕ → H) :
    holderLocalLip f g τ ε x t ≤ holderQuadraticScale ν Lν (ε / τ t) := by
  rw [holderLocalLip_of_two_le f g τ ε x ht]
  have hδ : 0 < ε / τ t := div_pos hε hτ
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hgeq : g (x t) = g (x (t - 1)) := by
      have hb := h.norm_grad_sub_le (x t) (x (t - 1))
      rw [← hL0, zero_mul] at hb
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
    rw [hgeq, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, ← hL0,
      holderQuadraticScale_zero_const h.nu_nonneg]
  · have hscale : 0 < holderQuadraticScale ν Lν (ε / τ t) :=
      holderQuadraticScale_pos h.nu_nonneg h.nu_le_one hLpos hδ
    have hcoc := h.cocoercive_lower hδ le_rfl (x t) (x (t - 1))
    have hres : 0 ≤ f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ := by
      linarith [h.subgrad_le (x t) (x (t - 1))]
    have hden : 0 < 2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t := by
      linarith
    have hmul : ‖g (x t) - g (x (t - 1))‖ ^ 2 / (2 * holderQuadraticScale ν Lν (ε / τ t)) ≤
        (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t) / 2 := by
      linarith
    have hmul2 : ‖g (x t) - g (x (t - 1))‖ ^ 2 ≤ holderQuadraticScale ν Lν (ε / τ t) *
        (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * holderQuadraticScale ν Lν (ε / τ t))).mp hmul
      linarith
    exact (div_le_iff₀ hden).mpr (by linarith)

/-- Explicit power-law bound on `holderLocalLip f g τ ε x 1` under `HasSubgradHolder ν Lν f g`
and `0 < ε`. -/
theorem HasSubgradHolder.holderLocalLip_le_rpow_one {ν Lν ε : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasSubgradHolder ν Lν f g) (hε : 0 < ε) (τ : ℕ → ℝ) (x : ℕ → H) :
    holderLocalLip f g τ ε x 1 ≤ 4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) :=
  (h.holderLocalLip_le_scale_one hε τ x).trans
    (holderQuadraticScale_div_four_le h.nu_nonneg h.nu_le_one h.nonneg hε)

/-- Explicit power-law bound on `holderLocalLip f g τ ε x t` for `2 ≤ t` under
`HasSubgradHolder ν Lν f g`, `0 < ε`, and `0 < τ t ≤ t / 2`. -/
theorem HasSubgradHolder.holderLocalLip_le_rpow_of_two_le {ν Lν ε : ℝ} {f : H → ℝ} {g : H → H}
    (h : HasSubgradHolder ν Lν f g) (hε : 0 < ε) {τ : ℕ → ℝ} {t : ℕ} (ht : 2 ≤ t)
    (hτ_pos : 0 < τ t) (hτ_le : τ t ≤ (t : ℝ) / 2) (x : ℕ → H) :
    holderLocalLip f g τ ε x t ≤
      ((t : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  have hscale := (h.holderLocalLip_le_scale_of_two_le hε ht hτ_pos x).trans
    (holderQuadraticScale_le_rpow_mul h.nu_nonneg h.nu_le_one h.nonneg (div_pos hε hτ_pos))
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have hbase : 1 / (ε / τ t) ≤ (t : ℝ) / ε := by
    rw [one_div_div]; exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hexp : 0 ≤ (1 - ν) / (1 + ν) :=
    div_nonneg (sub_nonneg.mpr h.nu_le_one) (by linarith [h.nu_nonneg])
  have hpow : (1 / (ε / τ t)) ^ ((1 - ν) / (1 + ν)) ≤ ((t : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) := by
    refine Real.rpow_le_rpow (div_nonneg one_pos.le (div_pos hε hτ_pos).le) hbase hexp
  exact hscale.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg h.nonneg _))

end HolderLocalLip

/-! ### Recursive energy inequality (Proposition 2) -/

section HolderProp2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Residual quadratic-drift term $\tilde\Delta_t$ appearing in the one-step recursive energy
inequality for AC-FGM with perturbed local smoothness estimators `holderLocalLip`. -/
def acfgmHolderDelta (f : H → ℝ) (g : H → H) (η τ : ℕ → ℝ) (ε : ℝ) (x y z : ℕ → H)
    (t : ℕ) : ℝ :=
  η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
    (η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) /
      (2 * holderLocalLip f g τ ε x (t - 1)) -
    ‖z t - y (t - 1)‖ ^ 2 / 2

/-- Definitional unfolding of `acfgmHolderDelta`. -/
theorem acfgmHolderDelta_def (f : H → ℝ) (g : H → H) (η τ : ℕ → ℝ) (ε : ℝ) (x y z : ℕ → H)
    (t : ℕ) :
    acfgmHolderDelta f g η τ ε x y z t =
      η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        (η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) /
          (2 * holderLocalLip f g τ ε x (t - 1)) -
        ‖z t - y (t - 1)‖ ^ 2 / 2 := rfl

/-- Evaluation of `acfgmHolderDelta` at `t = 2` when `τ 1 = 0`. -/
theorem acfgmHolderDelta_two (f : H → ℝ) (g : H → H) (η : ℕ → ℝ) {τ : ℕ → ℝ} (hτ1 : τ 1 = 0)
    (ε : ℝ) (x y z : ℕ → H) :
    acfgmHolderDelta f g η τ ε x y z 2 =
      η 2 * ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ - ‖z 2 - y 1‖ ^ 2 / 2 := by
  simp [acfgmHolderDelta_def, hτ1]

private lemma x_mem_of_le {X : Set H} {h : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ} {x y z : ℕ → H}
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) {k : ℕ}
    (hτ : ∀ s, 1 ≤ s → s ≤ k → 0 ≤ τ s) : ∀ s ≤ k, x s ∈ X := by
  intro s hs
  induction s with
  | zero => rw [hseq.x_zero]; exact hseq.z_zero_mem
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [hseq.x_step hm1, Nat.add_sub_cancel, smul_add, smul_smul]
    have hτ0 : 0 ≤ τ (m + 1) := hτ (m + 1) hm1 hs
    have hden : 0 < 1 + τ (m + 1) := by linarith
    exact hX (hseq.z_mem hm1) (ih (Nat.le_of_succ_le hs)) (inv_nonneg.mpr hden.le)
      (mul_nonneg (inv_nonneg.mpr hden.le) hτ0) (by field_simp [hden.ne'])

private lemma acfgm_holder_prop2_step {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {zStar : H} {ε βStar : ℝ}
    (hzStar : zStar ∈ X) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    {t : ℕ} (ht : 3 ≤ t) (hτp : 0 < τ (t - 1)) (hβt : β t = βStar) (hβp : β (t - 1) = βStar)
    (hηt : 0 < η t) (hηp : 0 < η (t - 1)) (hη_step : η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hxp : x (t - 2) ∈ X) (hxc : x (t - 1) ∈ X) :
    η t * (τ (t - 1) * f (x (t - 1)) + ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
        τ (t - 1) * f (x (t - 2)) + h (z (t - 1)) - h zStar) ≤
      (1 / (2 * βStar)) * ‖y (t - 1) - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y t - zStar‖ ^ 2 +
        acfgmHolderDelta f g η τ ε x y z t + η t * ε / 2 := by
  have hstep := acfgm_step_ineq_ge_three hseq hh ht hβ_pos hβ_lt hβt hβp hηt.le hηp hη_step hzStar
  have hx_rec : z (t - 1) - zStar =
      (x (t - 1) - zStar) - τ (t - 1) • (x (t - 2) - x (t - 1)) := by
    have hxs := hseq.x_step (by omega : 1 ≤ t - 1)
    rw [show t - 1 - 1 = t - 2 by omega] at hxs
    have hden : 1 + τ (t - 1) ≠ 0 := by linarith
    have hmul := congrArg (fun v : H ↦ (1 + τ (t - 1)) • v) hxs
    rw [smul_smul, mul_inv_cancel₀ hden, one_smul] at hmul
    have hzx : z (t - 1) = (1 + τ (t - 1)) • x (t - 1) - τ (t - 1) • x (t - 2) := by
      rw [hmul]; abel
    rw [hzx, add_smul, one_smul, smul_sub]; abel
  have hinner_eq : ⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ =
      ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
        τ (t - 1) * ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ := by
    rw [hx_rec, inner_sub_right, real_inner_smul_right]
  have hbreg := holderLocalLip_bregman_le (f := f) (g := g) (τ := τ) (ε := ε) (x := x)
    (t := t - 1) (by omega) hε hτp hg (by simpa [show t - 1 - 1 = t - 2 by omega] using hxp) hxc
  rw [show t - 1 - 1 = t - 2 by omega] at hbreg
  have hmulτ := mul_le_mul_of_nonneg_left hbreg hτp.le
  simp only [mul_sub] at hmulτ
  have hcancel1 : τ (t - 1) * (ε / (2 * τ (t - 1))) = ε / 2 := by field_simp [hτp.ne']
  have hmulη := mul_le_mul_of_nonneg_left (by linarith [hmulτ, hcancel1] :
      τ (t - 1) * f (x (t - 1)) - τ (t - 1) * f (x (t - 2)) +
        τ (t - 1) * ⟪g (x (t - 1)), x (t - 2) - x (t - 1)⟫_ℝ ≤
      ε / 2 - τ (t - 1) * (‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 /
        (2 * holderLocalLip f g τ ε x (t - 1)))) hηt.le
  simp only [mul_add, mul_sub] at hmulη
  rw [hinner_eq] at hstep
  simp only [mul_sub] at hstep
  have hmul_div : η t * (τ (t - 1) * (‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 /
        (2 * holderLocalLip f g τ ε x (t - 1)))) =
      (η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) /
        (2 * holderLocalLip f g τ ε x (t - 1)) := by ring
  have hmul_eps : η t * (ε / 2) = η t * ε / 2 := by ring
  have hinv_eq : (2 * βStar)⁻¹ = 1 / (2 * βStar) := (one_div (2 * βStar)).symm
  rw [hinv_eq] at hstep
  rw [acfgmHolderDelta_def]
  have hcomb : η t * (τ (t - 1) * f (x (t - 1))) - η t * (τ (t - 1) * f (x (t - 2))) +
        η t * ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ + (η t * h (z (t - 1)) - η t * h zStar) ≤
      1 / (2 * βStar) * ‖y (t - 1) - zStar‖ ^ 2 - 1 / (2 * βStar) * ‖y t - zStar‖ ^ 2 +
        (η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
          η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 /
            (2 * holderLocalLip f g τ ε x (t - 1)) - ‖z t - y (t - 1)‖ ^ 2 / 2) +
        η t * ε / 2 := by
    linarith [hstep, hmulη, hmul_div, hmul_eps]
  have hlhs_eq : η t * (τ (t - 1) * f (x (t - 1)) + ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ -
        τ (t - 1) * f (x (t - 2)) + h (z (t - 1)) - h zStar) =
      η t * (τ (t - 1) * f (x (t - 1))) - η t * (τ (t - 1) * f (x (t - 2))) +
        η t * ⟪g (x (t - 1)), x (t - 1) - zStar⟫_ℝ + (η t * h (z (t - 1)) - η t * h zStar) := by
    ring
  linarith [hcomb, hlhs_eq]

/-- Recursive energy inequality for AC-FGM under the perturbed local smoothness estimator
`holderLocalLip`, relating the primal-dual gap sum over `1 ≤ t ≤ k` to the prox-center drift
and residual terms `acfgmHolderDelta` plus `∑ t ∈ Icc 3 (k + 1), η t * ε / 2`. -/
theorem acfgm_holder_prop2 {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {zStar : H} {ε βStar : ℝ} {k : ℕ}
    (hzStar : zStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar)
    (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0) (hτ_pos : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1)) :
    (∑ t ∈ Finset.Icc 1 k, η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - zStar⟫_ℝ -
        τ t * f (x (t - 1)) + h (z t) - h zStar)) +
      (η 2 / (2 * η 1)) * (‖z 1 - y 1‖ ^ 2 + ‖z 2 - z 1‖ ^ 2) ≤
      (1 / (2 * βStar)) * ‖y 1 - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y (k + 1) - zStar‖ ^ 2 +
        (∑ t ∈ Finset.Icc 2 (k + 1), acfgmHolderDelta f g η τ ε x y z t) +
        ∑ t ∈ Finset.Icc 3 (k + 1), η t * ε / 2 := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX (fun s hs1 hsk ↦ by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · exact hτ1.ge
    · exact (hτ_pos s hs2 hsk).le)
  have hgen : ∀ m, 1 ≤ m → m ≤ k →
      (∑ t ∈ Finset.Icc 1 m, η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - zStar⟫_ℝ -
          τ t * f (x (t - 1)) + h (z t) - h zStar)) +
        (η 2 / (2 * η 1)) * (‖z 1 - y 1‖ ^ 2 + ‖z 2 - z 1‖ ^ 2) ≤
        (1 / (2 * βStar)) * ‖y 1 - zStar‖ ^ 2 - (1 / (2 * βStar)) * ‖y (m + 1) - zStar‖ ^ 2 +
          (∑ t ∈ Finset.Icc 2 (m + 1), acfgmHolderDelta f g η τ ε x y z t) +
          ∑ t ∈ Finset.Icc 3 (m + 1), η t * ε / 2 := by
    intro m hm hmk
    induction m, hm using Nat.le_induction with
    | base =>
      have h2 := acfgm_step_ineq_two hseq hh hβ_pos hβ1 (hβ_eq 2 le_rfl (by omega)) hτ1
        (hη_pos 1 le_rfl (by omega)) (hη_pos 2 (by omega) (by omega)).le hη2_step hzStar
      have hinv : (2 * βStar)⁻¹ = 1 / (2 * βStar) := (one_div _).symm
      rw [hinv] at h2
      simp only [Finset.Icc_self, Finset.sum_singleton, hτ1, zero_mul, zero_add, sub_zero,
        show Finset.Icc 3 (1 + 1) = ∅ by decide, Finset.sum_empty, add_zero]
      rw [acfgmHolderDelta_two f g η hτ1 ε x y z]
      linarith
    | succ m hm ih =>
      have hih := ih (Nat.le_of_succ_le hmk)
      have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h3 : Finset.Icc 3 (m + 2) = insert (m + 2) (Finset.Icc 3 (m + 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep := acfgm_holder_prop2_step (f := f) (g := g) (β := β) (η := η) (τ := τ)
        (x := x) (y := y) (z := z) hzStar hε hseq hh hg hβ_pos hβ_lt (t := m + 2) (by omega)
        (by simpa [Nat.add_sub_cancel] using hτ_pos (m + 1) (by omega) hmk)
        (hβ_eq (m + 2) (by omega) (by omega))
        (by simpa [Nat.add_sub_cancel] using hβ_eq (m + 1) (by omega) (by omega))
        (hη_pos (m + 2) (by omega) (by omega))
        (by simpa [Nat.add_sub_cancel] using hη_pos (m + 1) (by omega) (by omega))
        (by simpa [Nat.add_sub_cancel] using hη_step (m + 2) (by omega) (by omega))
        (hxmem (m + 2 - 2) (by omega)) (hxmem (m + 2 - 1) (by omega))
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hstep
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        h3, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega]
      linarith
  exact hgen k hk le_rfl

end HolderProp2

/-! ### Universal convergence for averaged iterates (Theorem 2) -/

section HolderTheorem2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma holderLocalLipInit_eq_zero_imp_grad_eq {ε : ℝ} {x₀ x₁ : H}
    {g : H → H} (hL : holderLocalLipInit ε x₀ x₁ g = 0) : g x₁ = g x₀ := by
  by_cases hx : x₁ = x₀
  · rw [hx]
  · have hq := holderLocalLipInit_quad_eq ε hx g
    rw [hL] at hq
    have hnorm : ‖g x₁ - g x₀‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma holderLocalLip_eq_zero_imp_grad_eq {X : Set H} {f : H → ℝ} {g : H → H}
    {τ : ℕ → ℝ} {ε : ℝ} {x : ℕ → H} {t : ℕ} (ht : 2 ≤ t) (hε : 0 < ε) (hτ : 0 < τ t)
    (hg : IsSubgradOn f g X) (hxt1 : x (t - 1) ∈ X) (hxt : x t ∈ X)
    (hL : holderLocalLip f g τ ε x t = 0) : g (x t) = g (x (t - 1)) := by
  rw [holderLocalLip_of_two_le f g τ ε x ht] at hL
  have hden : 0 < 2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) + ε / τ t := by
    linarith [hg.bregmanRes_nonneg hxt hxt1, div_pos hε hτ]
  rcases div_eq_zero_iff.mp hL with hnum | hden0
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnum))
  · exact absurd hden0 hden.ne'

private lemma young_mul_le_sq_div {a b c : ℝ} (hc : 0 < c) :
    a * b ≤ a ^ 2 / (2 * c) + (c / 2) * b ^ 2 := by
  have hsq : 0 ≤ (a - c * b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (a - c * b) ^ 2 / (2 * c) := div_nonneg hsq (by linarith)
  have hid : (a - c * b) ^ 2 / (2 * c) = a ^ 2 / (2 * c) + (c / 2) * b ^ 2 - a * b := by
    field_simp [hc.ne']; ring
  linarith

private lemma acfgmHolderDelta_two_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {ε : ℝ} (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hτ1 : τ 1 = 0) (hβ1 : β 1 = 0) (hη2 : 0 < η 2)
    (hη2_lip : 4 * holderLocalLip f g τ ε x 1 * η 2 ≤ 1) :
    acfgmHolderDelta f g η τ ε x y z 2 ≤
      (5 * η 2 * holderLocalLip f g τ ε x 1 / 4) * ‖z 1 - z 0‖ ^ 2 + η 2 * ε / 2 -
        (1 / 4) * ‖z 2 - y 1‖ ^ 2 := by
  rw [acfgmHolderDelta_two f g η hτ1 ε x y z]
  have hy1 : y 1 = z 0 := hseq.y_one_of_beta_one_zero hβ1
  have hx1 : x 1 = z 1 := hseq.x_one_of_tau_one_zero hτ1
  have hx0 : x 0 = z 0 := hseq.x_zero
  set L₁ : ℝ := holderLocalLip f g τ ε x 1
  have hL1_nn : 0 ≤ L₁ := by
    rw [show L₁ = holderLocalLip f g τ ε x 1 by rfl, holderLocalLip_one]
    exact holderLocalLipInit_nonneg ε (x 0) (x 1) g
  rcases hL1_nn.eq_or_lt with hL0 | hLpos
  · have hgeq : g (x 1) = g (x 0) := by
      have hLinit : holderLocalLipInit ε (x 0) (x 1) g = 0 := by
        simpa only [L₁, holderLocalLip_one] using hL0.symm
      exact holderLocalLipInit_eq_zero_imp_grad_eq hLinit
    rw [hgeq, sub_self, inner_zero_left, mul_zero, zero_sub, ← hL0, mul_zero, zero_div, zero_mul,
      zero_add]
    have hnn1 : 0 ≤ η 2 * ε / 2 := by positivity
    have hnn2 : 0 ≤ ‖z 2 - y 1‖ ^ 2 := sq_nonneg _
    linarith
  · have hcs : ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ ≤ ‖g (x 1) - g (x 0)‖ * ‖z 1 - z 2‖ :=
      real_inner_le_norm _ _
    have htri : ‖z 1 - z 2‖ ≤ ‖z 1 - z 0‖ + ‖z 2 - z 0‖ := by
      rw [show z 1 - z 2 = (z 1 - z 0) + (z 0 - z 2) by abel]
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (z 0) (z 2)])
    have hcs2 : ‖g (x 1) - g (x 0)‖ * ‖z 1 - z 2‖ ≤
        ‖g (x 1) - g (x 0)‖ * ‖z 1 - z 0‖ + ‖g (x 1) - g (x 0)‖ * ‖z 2 - z 0‖ := by
      calc ‖g (x 1) - g (x 0)‖ * ‖z 1 - z 2‖
          ≤ ‖g (x 1) - g (x 0)‖ * (‖z 1 - z 0‖ + ‖z 2 - z 0‖) :=
            mul_le_mul_of_nonneg_left htri (norm_nonneg _)
        _ = ‖g (x 1) - g (x 0)‖ * ‖z 1 - z 0‖ + ‖g (x 1) - g (x 0)‖ * ‖z 2 - z 0‖ := by ring
    have hyoung1 := young_mul_le_sq_div (a := ‖g (x 1) - g (x 0)‖) (b := ‖z 1 - z 0‖) hLpos
    have hyoung2 := young_mul_le_sq_div (a := ‖g (x 1) - g (x 0)‖) (b := ‖z 2 - z 0‖)
      (by positivity : 0 < 2 * L₁)
    have hquad : ‖g (x 1) - g (x 0)‖ ^ 2 / L₁ ≤ L₁ * ‖z 1 - z 0‖ ^ 2 + ε / 2 := by
      simpa only [L₁, holderLocalLip_one, hx1, hx0] using
        norm_grad_sub_sq_div_holderLocalLipInit_le hε (x 0) (x 1) g
    have hq1 : ‖g (x 1) - g (x 0)‖ ^ 2 / (2 * L₁) + ‖g (x 1) - g (x 0)‖ ^ 2 / (2 * (2 * L₁)) =
        (3 / 4) * (‖g (x 1) - g (x 0)‖ ^ 2 / L₁) := by field_simp [hLpos.ne']; ring
    have hcomb : ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ ≤
        (5 * L₁ / 4) * ‖z 1 - z 0‖ ^ 2 + 3 * ε / 8 + L₁ * ‖z 2 - z 0‖ ^ 2 := by
      linarith [hcs, hcs2, hyoung1, hyoung2, hq1, hquad]
    have hmulη := mul_le_mul_of_nonneg_left hcomb hη2.le
    have hηL : η 2 * L₁ ≤ 1 / 4 := by linarith
    have hnn_z2 : 0 ≤ ‖z 2 - z 0‖ ^ 2 := sq_nonneg _
    have hηz2 : (η 2 * L₁) * ‖z 2 - z 0‖ ^ 2 ≤ (1 / 4) * ‖z 2 - z 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hηL hnn_z2
    have hε_le : 3 * η 2 * ε / 8 ≤ η 2 * ε / 2 := by nlinarith
    rw [hy1]
    linarith

private lemma acfgmHolderDelta_ge_three_le {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {ε βStar : ℝ} {t : ℕ}
    (ht : 3 ≤ t) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z) (hg : IsSubgradOn f g X)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hβp : β (t - 1) = βStar)
    (hτp : 0 < τ (t - 1)) (hηt : 0 < η t)
    (hη_lip : 4 * holderLocalLip f g τ ε x (t - 1) * η t ≤ τ (t - 1))
    (hxp : x (t - 2) ∈ X) (hxc : x (t - 1) ∈ X) :
    acfgmHolderDelta f g η τ ε x y z t ≤
      (1 / 4) * ‖z (t - 1) - y (t - 2)‖ ^ 2 - (1 / 4) * ‖z t - y (t - 1)‖ ^ 2 := by
  set Lprev : ℝ := holderLocalLip f g τ ε x (t - 1)
  have hL_nn : 0 ≤ Lprev := holderLocalLip_nonneg (by omega) hε hg
    (by simpa [show t - 1 - 1 = t - 2 by omega] using hxp) hxc (fun _ ↦ hτp)
  rcases hL_nn.eq_or_lt with hL0 | hLpos
  · have hgeq : g (x (t - 1)) = g (x (t - 2)) := by
      have h1 := holderLocalLip_eq_zero_imp_grad_eq (f := f) (g := g) (τ := τ) (ε := ε) (x := x)
        (t := t - 1) (by omega) hε hτp hg (by simpa [show t - 1 - 1 = t - 2 by omega] using hxp)
        hxc hL0.symm
      simpa [show t - 1 - 1 = t - 2 by omega] using h1
    rw [acfgmHolderDelta_def, hgeq, sub_self, inner_zero_left, mul_zero, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, zero_sub]
    have hnn1 : 0 ≤ ‖z (t - 1) - y (t - 2)‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖z t - y (t - 1)‖ ^ 2 := sq_nonneg _
    linarith
  · have hcs : ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ ≤
        ‖g (x (t - 1)) - g (x (t - 2))‖ * ‖z (t - 1) - z t‖ := real_inner_le_norm _ _
    have hc_pos : 0 < Lprev / τ (t - 1) := div_pos hLpos hτp
    have hyoung := young_mul_le_sq_div (a := ‖g (x (t - 1)) - g (x (t - 2))‖)
      (b := ‖z (t - 1) - z t‖) hc_pos
    have hdiv_eq : ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * (Lprev / τ (t - 1))) =
        (τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * Lprev) := by
      field_simp [hLpos.ne', hτp.ne']
    have hdiv_eq2 : Lprev / τ (t - 1) / 2 = Lprev / (2 * τ (t - 1)) := by ring
    rw [hdiv_eq, hdiv_eq2] at hyoung
    have hmulη := mul_le_mul_of_nonneg_left (by linarith [hcs, hyoung] :
      ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        (τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * Lprev) ≤
      (Lprev / (2 * τ (t - 1))) * ‖z (t - 1) - z t‖ ^ 2) hηt.le
    have hsplit_z : z (t - 1) - z t =
        (1 - βStar) • (z (t - 1) - y (t - 2)) + (y (t - 1) - z t) := by
      have hy := hseq.y_step (by omega : 1 ≤ t - 1)
      rw [show t - 1 - 1 = t - 2 by omega, hβp] at hy
      have hzy : z (t - 1) - y (t - 1) = (1 - βStar) • (z (t - 1) - y (t - 2)) := by
        rw [hy, smul_sub, sub_smul, sub_smul]; simp only [one_smul]; abel
      rw [show z (t - 1) - z t = (z (t - 1) - y (t - 1)) + (y (t - 1) - z t) by abel, hzy]
    have hnorm_sq : ‖z (t - 1) - z t‖ ^ 2 ≤
        2 * (1 - βStar) ^ 2 * ‖z (t - 1) - y (t - 2)‖ ^ 2 + 2 * ‖z t - y (t - 1)‖ ^ 2 := by
      rw [hsplit_z]
      have htri := norm_add_le ((1 - βStar) • (z (t - 1) - y (t - 2))) (y (t - 1) - z t)
      have hsm : ‖(1 - βStar) • (z (t - 1) - y (t - 2))‖ =
          (1 - βStar) * ‖z (t - 1) - y (t - 2)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ_lt.le)]
      rw [hsm, norm_sub_rev (y (t - 1)) (z t)] at htri
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg ((1 - βStar) * ‖z (t - 1) - y (t - 2)‖ - ‖z t - y (t - 1)‖)]
    have hcoef_le : η t * Lprev / τ (t - 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ hτp]; linarith
    have h1mβ_sq : (1 - βStar) ^ 2 ≤ 1 := by nlinarith
    have hcoef1 : η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1) ≤ 1 / 4 := by
      have : η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1) =
          (η t * Lprev / τ (t - 1)) * (1 - βStar) ^ 2 := by ring
      rw [this]
      nlinarith [mul_nonneg (div_nonneg (mul_nonneg hηt.le hL_nn) hτp.le) (sq_nonneg (1 - βStar))]
    have hη_nn : 0 ≤ η t * (Lprev / (2 * τ (t - 1))) := by positivity
    have hcomb := mul_le_mul_of_nonneg_left hnorm_sq hη_nn
    have heq1 : η t * (Lprev / (2 * τ (t - 1))) *
          (2 * (1 - βStar) ^ 2 * ‖z (t - 1) - y (t - 2)‖ ^ 2 + 2 * ‖z t - y (t - 1)‖ ^ 2) =
        (η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1)) * ‖z (t - 1) - y (t - 2)‖ ^ 2 +
          (η t * Lprev / τ (t - 1)) * ‖z t - y (t - 1)‖ ^ 2 := by
      field_simp [hτp.ne']
    have hle1 : (η t * Lprev * (1 - βStar) ^ 2 / τ (t - 1)) * ‖z (t - 1) - y (t - 2)‖ ^ 2 ≤
        (1 / 4) * ‖z (t - 1) - y (t - 2)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg _)
    have hle2 : (η t * Lprev / τ (t - 1)) * ‖z t - y (t - 1)‖ ^ 2 ≤
        (1 / 4) * ‖z t - y (t - 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
    rw [acfgmHolderDelta_def]
    have hrewrite : η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
          η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * Lprev) =
        η t * (⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
          (τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2) / (2 * Lprev)) := by
      ring
    change η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        η t * τ (t - 1) * ‖g (x (t - 1)) - g (x (t - 2))‖ ^ 2 / (2 * Lprev) -
        ‖z t - y (t - 1)‖ ^ 2 / 2 ≤ _
    linarith

private lemma acfgm_holder_delta_sum_le {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {ε βStar : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X)
    (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    (hτ1 : τ 1 = 0) (hτ_pos : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t)
    (hη2_lip : 4 * holderLocalLip f g τ ε x 1 * η 2 ≤ 1)
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * holderLocalLip f g τ ε x (t - 1) * η t ≤ τ (t - 1)) :
    (∑ t ∈ Finset.Icc 2 (k + 1), acfgmHolderDelta f g η τ ε x y z t) +
        (∑ t ∈ Finset.Icc 3 (k + 1), η t * ε / 2) ≤
      (5 * η 2 * holderLocalLip f g τ ε x 1 / 4) * ‖z 1 - z 0‖ ^ 2 +
        (∑ t ∈ Finset.Icc 2 (k + 1), η t * ε / 2) - (1 / 4) * ‖z (k + 1) - y k‖ ^ 2 := by
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX (fun s hs1 hsk ↦ by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · exact hτ1.ge
    · exact (hτ_pos s hs2 hsk).le)
  have hgen : ∀ m, 1 ≤ m → m ≤ k →
      (∑ t ∈ Finset.Icc 2 (m + 1), acfgmHolderDelta f g η τ ε x y z t) +
          (∑ t ∈ Finset.Icc 3 (m + 1), η t * ε / 2) ≤
        (5 * η 2 * holderLocalLip f g τ ε x 1 / 4) * ‖z 1 - z 0‖ ^ 2 +
          (∑ t ∈ Finset.Icc 2 (m + 1), η t * ε / 2) - (1 / 4) * ‖z (m + 1) - y m‖ ^ 2 := by
    intro m hm hmk
    induction m, hm using Nat.le_induction with
    | base =>
      have h2 := acfgmHolderDelta_two_le (f := f) (g := g) hε hseq hτ1 hβ1
        (hη_pos 2 (by omega) (by omega)) hη2_lip
      simp only [Finset.Icc_self, Finset.sum_singleton, show Finset.Icc 3 (1 + 1) = ∅ by decide,
        Finset.sum_empty, add_zero]
      linarith
    | succ m hm ih =>
      have hih := ih (Nat.le_of_succ_le hmk)
      have h2 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h3 : Finset.Icc 3 (m + 2) = insert (m + 2) (Finset.Icc 3 (m + 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep := acfgmHolderDelta_ge_three_le (f := f) (g := g) (β := β) (η := η) (τ := τ)
        (x := x) (y := y) (z := z) (ε := ε) (βStar := βStar) (t := m + 2) (by omega) hε hseq hg
        hβ_pos hβ_lt (by simpa [Nat.add_sub_cancel] using hβ_eq (m + 1) (by omega) (by omega))
        (by simpa [Nat.add_sub_cancel] using hτ_pos (m + 1) (by omega) hmk)
        (hη_pos (m + 2) (by omega) (by omega))
        (hη_lip (m + 2) (by omega) (by omega))
        (hxmem (m + 2 - 2) (by omega)) (hxmem (m + 2 - 1) (by omega))
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hstep
      rw [h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        h3, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [show m + 1 + 1 = m + 2 by omega]
      linarith
  exact hgen k hk le_rfl

private lemma acfgm_energy_telescope_sum (η τ : ℕ → ℝ) (a : ℕ → ℝ) (hτ1 : τ 1 = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, (η (t + 1) * (τ t + 1) * a t - η (t + 1) * τ t * a (t - 1)) =
      (∑ t ∈ Finset.Icc 1 (k - 1),
          ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) * a t) +
        (τ k + 1) * η (k + 1) * a k := by
  induction k, hk using Nat.le_induction with
  | base => simp [hτ1]
  | succ m hm ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show m + 1 - 1 = m by omega, h2,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show m + 1 + 1 = m + 2 by omega]
    ring

/-- Telescoped weighted composite-objective energy inequality for AC-FGM under the perturbed
local smoothness estimator `holderLocalLip`, valid for any `xStar ∈ X` and `k ≥ 1`. -/
theorem acfgm_holder_energy_ineq {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {ε βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar)
    (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0) (hτ_pos : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * holderLocalLip f g τ ε x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * holderLocalLip f g τ ε x (t - 1) * η t ≤ τ (t - 1)) :
    (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
        (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
      (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) ≤
      (1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
        (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 +
        ∑ t ∈ Finset.Icc 2 (k + 1), η t * ε / 2 := by
  have hτ_nn : ∀ s, 1 ≤ s → s ≤ k → 0 ≤ τ s := fun s hs1 hsk ↦ by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · exact hτ1.ge
    · exact (hτ_pos s hs2 hsk).le
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ_nn
  have hprop := acfgm_holder_prop2 hxStar hk hε hseq hX hh hg hβ_pos hβ_lt hτ1 hτ_pos hβ1 hβ_eq
    hη_pos hη2_step hη_step
  have hdelta := acfgm_holder_delta_sum_le hk hε hseq hX hg hβ_pos hβ_lt hτ1 hτ_pos hβ1 hβ_eq
    hη_pos hη2_lip hη_lip
  have hy1 : y 1 = z 0 := hseq.y_one_of_beta_one_zero hβ1
  have hterm_le : ∀ t ∈ Finset.Icc 1 k,
      η (t + 1) * (τ t + 1) * (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar) -
        η (t + 1) * τ t * (acfgmCompositeObj f h (x (t - 1)) - acfgmCompositeObj f h xStar) ≤
      η (t + 1) * (τ t * f (x t) + ⟪g (x t), x t - xStar⟫_ℝ - τ t * f (x (t - 1)) +
        h (z t) - h xStar) := by
    intro t ht
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    have hη_nn : 0 ≤ η (t + 1) := (hη_pos (t + 1) (by omega) (by omega)).le
    have hsub := hg.apply_le (hxmem t htk) hxStar
    have hf_le : f (x t) - f xStar ≤ ⟪g (x t), x t - xStar⟫_ℝ := by
      rw [show xStar - x t = -(x t - xStar) by abel, inner_neg_right] at hsub; linarith
    have hh_step := acfgm_convex_h_step hseq hh ht1 (hτ_nn t ht1 htk) hη_nn
      (hxmem (t - 1) (by omega)) xStar
    have hmul_f := mul_le_mul_of_nonneg_left hf_le hη_nn
    simp only [acfgmCompositeObj_apply]
    linarith
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [acfgm_energy_telescope_sum η τ
    (fun s ↦ acfgmCompositeObj f h (x s) - acfgmCompositeObj f h xStar) hτ1 hk] at hsum_le
  have hnn_yk : 0 ≤ (1 / (2 * βStar)) * ‖y (k + 1) - xStar‖ ^ 2 := by positivity
  have hnn_zk : 0 ≤ (1 / 4 : ℝ) * ‖z (k + 1) - y k‖ ^ 2 := by positivity
  have hnn_z2 : 0 ≤ (η 2 / (2 * η 1)) * ‖z 2 - z 1‖ ^ 2 :=
    mul_nonneg (div_nonneg (hη_pos 2 (by omega) (by omega)).le
      (by linarith [hη_pos 1 le_rfl (by omega)])) (sq_nonneg _)
  rw [hy1] at hprop
  linarith

/-- Averaged-iterate convergence guarantee for AC-FGM under the perturbed local smoothness
estimator `holderLocalLip` and stepsize admissibility conditions, yielding an explicit bound
on `acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar` with
additive perturbation `ε / 2`. -/
theorem acfgm_holder_avg_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {ε βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hg : IsSubgradOn f g X) (hβ_pos : 0 < βStar)
    (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0) (hτ_pos : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t) (hη2_step : η 2 ≤ (1 - βStar) * η 1)
    (hη2_lip : 4 * holderLocalLip f g τ ε x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * holderLocalLip f g τ ε x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) +
        ε / 2 := by
  have hτ_nn : ∀ s, 1 ≤ s → s ≤ k → 0 ≤ τ s := fun s hs1 hsk ↦ by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · exact hτ1.ge
    · exact (hτ_pos s hs2 hsk).le
  have hxmem : ∀ s ≤ k, x s ∈ X := x_mem_of_le hseq hX hτ_nn
  set S : ℝ := ∑ t ∈ Finset.Icc 2 (k + 1), η t
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun t ht ↦ hη_pos t (by have := (Finset.mem_Icc.mp ht).1; omega)
      (Finset.mem_Icc.mp ht).2) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hw_mid : ∀ t ∈ Finset.Icc 1 (k - 1),
      0 ≤ (τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2) := fun t ht ↦ by
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    have hst := hτ_step (t + 2) (by omega) (by omega)
    rw [show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega] at hst
    linarith
  have hw_last : 0 ≤ (τ k + 1) * η (k + 1) :=
    mul_nonneg (by linarith [hτ_nn k hk le_rfl]) (hη_pos (k + 1) (by omega) le_rfl).le
  have hΨ : ConvexOn ℝ X (acfgmCompositeObj f h) := convexOn_acfgmCompositeObj (hg.convexOn hX) hh
  have hj := acfgmAvgIterate_jensen hΨ hτ1 hk (fun t ht ↦ hxmem t (Finset.mem_Icc.mp ht).2)
    hw_mid hw_last hS_pos
  have hsum_w : (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))) +
      (τ k + 1) * η (k + 1) = S := acfgmAvgWeight_sum (η := η) (τ := τ) hτ1 hk
  have hlhs_eq :
      (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          acfgmCompositeObj f h (x t)) +
        ((τ k + 1) * η (k + 1)) * acfgmCompositeObj f h (x k) -
        S * acfgmCompositeObj f h xStar =
      (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
        (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar) := by
    have hsplit : ∑ t ∈ Finset.Icc 1 (k - 1),
        ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar) =
        (∑ t ∈ Finset.Icc 1 (k - 1),
          ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) * acfgmCompositeObj f h (x t)) -
        (∑ t ∈ Finset.Icc 1 (k - 1),
          ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))) * acfgmCompositeObj f h xStar := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, ← hsum_w]; ring
  have henergy := acfgm_holder_energy_ineq hxStar hk hε hseq hX hh hg hβ_pos hβ_lt hτ1 hτ_pos
    hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip
  have hj_sub : acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      S⁻¹ * ((∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) *
          (acfgmCompositeObj f h (x t) - acfgmCompositeObj f h xStar)) +
        (τ k + 1) * η (k + 1) * (acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar)) := by
    rw [← hlhs_eq, mul_sub, show S⁻¹ * (S * acfgmCompositeObj f h xStar) =
        acfgmCompositeObj f h xStar by field_simp [hS_pos.ne']]
    linarith
  have hmulS := mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hS_pos.le)
  have hsum_eps : S⁻¹ * ∑ t ∈ Finset.Icc 2 (k + 1), η t * ε / 2 = ε / 2 := by
    have hfactor : ∑ t ∈ Finset.Icc 2 (k + 1), η t * ε / 2 = S * (ε / 2) := by
      simp_rw [mul_div_assoc, ← Finset.sum_mul, S]
    rw [hfactor]; field_simp [hS_pos.ne']
  have hsplit_rhs :
      S⁻¹ * ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 +
          ∑ t ∈ Finset.Icc 2 (k + 1), η t * ε / 2) =
        S⁻¹ * ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) +
          ε / 2 := by
    rw [mul_add, hsum_eps]
  exact hj_sub.trans (hmulS.trans_eq hsplit_rhs)

end HolderTheorem2

/-! ### Uniformly optimal rates and oracle complexity (Corollary 3) -/

section Corollary3

/-- Exponent identity converting the running-maximum Hölder smoothness rate into the uniformly
optimal rate:
`((k / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))) / k ^ 2 =
  (Lν ^ 2 / (ε ^ (1 - ν) * k ^ (1 + 3 * ν))) ^ (1 / (1 + ν))`. -/
theorem rpow_holder_rate_identity {ν Lν ε : ℝ} (hν₀ : 0 ≤ ν)
    (hLν : 0 ≤ Lν) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) / (k : ℝ) ^ 2 =
      (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) := by
  have h1p : 0 < 1 + ν := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rcases hLν.eq_or_lt with rfl | hL_pos
  · rw [Real.zero_rpow (by positivity), mul_zero, zero_div, zero_pow two_ne_zero, zero_div,
      Real.zero_rpow (by positivity)]
  · have hpow_k : ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) =
        (k : ℝ) ^ ((1 - ν) / (1 + ν)) / ε ^ ((1 - ν) / (1 + ν)) :=
      Real.div_rpow hk_pos.le hε.le ((1 - ν) / (1 + ν))
    have hsub_k : (k : ℝ) ^ ((1 - ν) / (1 + ν)) / (k : ℝ) ^ 2 =
        (k : ℝ) ^ (-((1 + 3 * ν) / (1 + ν))) := by
      rw [← Real.rpow_two (k : ℝ), ← Real.rpow_sub hk_pos]
      congr 1; field_simp [h1p.ne']; ring
    have hrhs1 : (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) =
        Lν ^ (2 / (1 + ν)) /
          (ε ^ ((1 - ν) / (1 + ν)) * (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν))) := by
      have hden_nn : 0 ≤ ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν) :=
        mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hk_pos.le _)
      rw [Real.div_rpow (sq_nonneg Lν) hden_nn,
        Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hk_pos.le _),
        ← Real.rpow_two Lν, ← Real.rpow_mul hL_pos.le,
        ← Real.rpow_mul hε.le, ← Real.rpow_mul hk_pos.le]
      have he1 : (2 : ℝ) * (1 / (1 + ν)) = 2 / (1 + ν) := by ring
      have he2 : (1 - ν) * (1 / (1 + ν)) = (1 - ν) / (1 + ν) := by ring
      have he3 : (1 + 3 * ν) * (1 / (1 + ν)) = (1 + 3 * ν) / (1 + ν) := by ring
      rw [he1, he2, he3]
    rw [hpow_k, hrhs1, show (k : ℝ) ^ ((1 - ν) / (1 + ν)) / ε ^ ((1 - ν) / (1 + ν)) *
          Lν ^ (2 / (1 + ν)) / (k : ℝ) ^ 2 =
        ((k : ℝ) ^ ((1 - ν) / (1 + ν)) / (k : ℝ) ^ 2) *
          (Lν ^ (2 / (1 + ν)) / ε ^ ((1 - ν) / (1 + ν))) by ring,
      hsub_k, Real.rpow_neg hk_pos.le]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Upper bound on the running maximum of the perturbed local smoothness estimator
`runningMaxLip βStar η₁ (holderLocalLip f g τ ε x) k` under `HasSubgradHolder ν Lν f g`,
`η₁⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))`, and `0 < τ t ≤ t / 2`
for `2 ≤ t ≤ k`. -/
theorem acfgm_holder_runningMaxLip_le {ν Lν ε βStar η₁ C₀ : ℝ} {f : H → ℝ} {g : H → H}
    {τ : ℕ → ℝ} {x : ℕ → H} {k : ℕ} (h : HasSubgradHolder ν Lν f g) (hε : 0 < ε)
    (hβ : βStar < 1) (hη₁ : 0 < η₁)
    (hη₁_inv : η₁⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hτ : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t ∧ τ t ≤ (t : ℝ) / 2) (hk : 1 ≤ k) :
    runningMaxLip βStar η₁ (holderLocalLip f g τ ε x) k ≤
      max (C₀ / (4 * (1 - βStar))) 4 * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) *
        Lν ^ (2 / (1 + ν)) := by
  have h1p : 0 < 1 + ν := by linarith [h.nu_nonneg]
  have hexp : 0 ≤ (1 - ν) / (1 + ν) := div_nonneg (sub_nonneg.mpr h.nu_le_one) h1p.le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow_1k : (1 / ε) ^ ((1 - ν) / (1 + ν)) ≤ ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) :=
    Real.rpow_le_rpow (div_nonneg zero_le_one hε.le)
      (div_le_div_of_nonneg_right hk1 hε.le) hexp
  have hL_nn : 0 ≤ Lν ^ (2 / (1 + ν)) := Real.rpow_nonneg h.nonneg _
  have hk_pow_nn : 0 ≤ ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) :=
    Real.rpow_nonneg (div_nonneg (by linarith) hε.le) _
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ
  set M : ℝ := max (C₀ / (4 * (1 - βStar))) 4
  have hM4 : (4 : ℝ) ≤ M := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMC : C₀ / (4 * (1 - βStar)) ≤ M := le_max_left _ _
  refine runningMaxLip_le_of_forall_le ?_ ?_
  · have hbase1 : 1 / (4 * (1 - βStar) * η₁) = (1 / (4 * (1 - βStar))) * η₁⁻¹ := by
      field_simp [h1mβ.ne', hη₁.ne']
    have hbase2 : (1 / (4 * (1 - βStar))) * η₁⁻¹ ≤
        (C₀ / (4 * (1 - βStar))) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) :=
      (mul_le_mul_of_nonneg_left hη₁_inv (by positivity : 0 ≤ 1 / (4 * (1 - βStar)))).trans_eq
        (by ring)
    have hbase3 : (C₀ / (4 * (1 - βStar))) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) ≤
        M * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
      have h1 : (C₀ / (4 * (1 - βStar))) * (1 / ε) ^ ((1 - ν) / (1 + ν)) ≤
          M * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) :=
        mul_le_mul hMC hpow_1k (Real.rpow_nonneg (div_nonneg zero_le_one hε.le) _) (by linarith)
      exact mul_le_mul_of_nonneg_right h1 hL_nn
    linarith
  · intro s hs1 hsk
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · have h1 := h.holderLocalLip_le_rpow_one hε τ x
      have h2 : 4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) ≤ M * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) :=
        mul_le_mul hM4 hpow_1k (Real.rpow_nonneg (div_nonneg zero_le_one hε.le) _) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hL_nn)
    · have h1 := h.holderLocalLip_le_rpow_of_two_le hε hs2 (hτ s hs2 hsk).1 (hτ s hs2 hsk).2 x
      have hsk_r : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
      have hpow_sk : ((s : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) ≤
          ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) :=
        Real.rpow_le_rpow (div_nonneg (by positivity) hε.le)
          (div_le_div_of_nonneg_right hsk_r hε.le) hexp
      have h2 : ((s : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) ≤
          M * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) := by
        calc ((s : ℝ) / ε) ^ ((1 - ν) / (1 + ν))
            ≤ ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) := hpow_sk
          _ = 1 * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) := (one_mul _).symm
          _ ≤ M * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) :=
              mul_le_mul_of_nonneg_right hM1 hk_pow_nn
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hL_nn)

private lemma cor3_rate_from_sum_bound {h f : H → ℝ} {g : H → H} {η τ : ℕ → ℝ}
    {x z : ℕ → H} {xStar : H} {ν Lν ε βStar C₀ denomCoef : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1)
    (hν₀ : 0 ≤ ν) (hLν : 0 ≤ Lν) (hη1_pos : 0 < η 1) (hη2_pos : 0 < η 2)
    (hη1_lip : 5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2)
    (hdenom_pos : 0 < denomCoef)
    (hsum_lb : denomCoef * (k : ℝ) ^ 2 /
        (24 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k) ≤
      ∑ t ∈ Finset.Icc 2 (k + 1), η t)
    (hrate_max : runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k ≤
      max (C₀ / (4 * (1 - βStar))) 4 * ((k : ℝ) / ε) ^ ((1 - ν) / (1 + ν)) *
        Lν ^ (2 / (1 + ν)))
    (havg : acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) +
        ε / 2) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (12 * max (C₀ / (4 * (1 - βStar))) 4 / (denomCoef * βStar)) *
        (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) *
        ‖z 0 - xStar‖ ^ 2 + ε / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (holderLocalLip f g τ ε x) k
  have hlb_pos : 0 < denomCoef * (k : ℝ) ^ 2 /
      (24 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k) := by positivity
  have hS_pos : 0 < ∑ t ∈ Finset.Icc 2 (k + 1), η t := hlb_pos.trans_le hsum_lb
  have hinit_nonpos :
      (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2 ≤ 0 := by
    have hcoef : 5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1) =
        (η 2 / (4 * η 1)) * (5 * η 1 * holderLocalLip f g τ ε x 1 - 2) := by
      field_simp [hη1_pos.ne']; ring
    rw [hcoef]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hη2_pos.le (by linarith)) (by linarith))
      (sq_nonneg _)
  have hdrop : (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
        ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2 +
          (5 * η 2 * holderLocalLip f g τ ε x 1 / 4 - η 2 / (2 * η 1)) * ‖z 1 - z 0‖ ^ 2) ≤
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ * ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hS_pos.le)
  have hinv_le : (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ ≤
      24 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k / (denomCoef * (k : ℝ) ^ 2) := by
    have hinv := inv_anti₀ hlb_pos hsum_lb
    simpa [inv_div] using hinv
  have hcomb : (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ * ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2) ≤
      (12 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k /
          (denomCoef * βStar * (k : ℝ) ^ 2)) * ‖z 0 - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le
      (mul_nonneg (by positivity : 0 ≤ 1 / (2 * βStar)) (sq_nonneg ‖z 0 - xStar‖))
    have heq : (24 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k /
          (denomCoef * (k : ℝ) ^ 2)) * ((1 / (2 * βStar)) * ‖z 0 - xStar‖ ^ 2) =
        (12 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k /
          (denomCoef * βStar * (k : ℝ) ^ 2)) * ‖z 0 - xStar‖ ^ 2 := by
      field_simp [hβ_pos.ne', hdenom_pos.ne', hk_pos.ne']; ring
    linarith [h1, heq]
  have hrate_div : runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k / (k : ℝ) ^ 2 ≤
      max (C₀ / (4 * (1 - βStar))) 4 *
        (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) := by
    have hd := div_le_div_of_nonneg_right hrate_max (sq_nonneg (k : ℝ))
    rw [mul_assoc (max _ 4), mul_div_assoc] at hd
    rwa [rpow_holder_rate_identity hν₀ hLν hε hk] at hd
  have hfinal_coef : 12 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k /
        (denomCoef * βStar * (k : ℝ) ^ 2) ≤
      (12 * max (C₀ / (4 * (1 - βStar))) 4 / (denomCoef * βStar)) *
        (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) := by
    have hm := mul_le_mul_of_nonneg_left hrate_div (by positivity : 0 ≤ 12 / (denomCoef * βStar))
    have heq1 : (12 / (denomCoef * βStar)) *
          (runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k / (k : ℝ) ^ 2) =
        12 * runningMaxLip βStar (η 1) (holderLocalLip f g τ ε x) k /
          (denomCoef * βStar * (k : ℝ) ^ 2) := by ring
    have heq2 : (12 / (denomCoef * βStar)) * (max (C₀ / (4 * (1 - βStar))) 4 *
          (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν))) =
        (12 * max (C₀ / (4 * (1 - βStar))) 4 / (denomCoef * βStar)) *
          (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) := by ring
    linarith [hm, heq1, heq2]
  have hfinal := mul_le_mul_of_nonneg_right hfinal_coef (sq_nonneg ‖z 0 - xStar‖)
  linarith [havg, hdrop, hcomb, hfinal]

/-- Uniformly optimal convergence rate for AC-FGM under `HasSubgradHolder ν Lν f g` and the
fixed-`τ` stepsize schedule `acfgmFixedTau` / `acfgmFixedEta`, assuming `βStar ∈ (0, 1 - √6 / 3]`,
`(η 1)⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))`, and
`5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2`. -/
theorem acfgm_holder_cor3_fixed_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {ν Lν ε βStar C₀ : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : HasSubgradHolder ν Lν f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmFixedTau t)
    (hη_eq : ∀ t, 1 ≤ t → η t = acfgmFixedEta βStar (η 1) (holderLocalLip f g τ ε x) t)
    (hη1_pos : 0 < η 1)
    (hη1_inv : (η 1)⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hη1_lip : 5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (12 * max (C₀ / (4 * (1 - βStar))) 4 / βStar) *
        (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) *
        ‖z 0 - xStar‖ ^ 2 + ε / 2 := by
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have hg : IsSubgradOn f g X := isSubgradOn_iff.mpr fun u _ v _ ↦ hf.subgrad_le u v
  have hx_all : ∀ t, x t ∈ X := fun t ↦ by
    have hτ_nn : ∀ s, 1 ≤ s → s ≤ t → 0 ≤ τ s := fun s hs1 _ ↦ by
      rw [hτ_eq s hs1]; exact acfgmFixedTau_nonneg s
    exact x_mem_of_le hseq hX hτ_nn t le_rfl
  set L : ℕ → ℝ := holderLocalLip f g τ ε x
  have hL_nn : ∀ t, 1 ≤ t → 0 ≤ L t := fun t ht ↦
    holderLocalLip_nonneg ht hε hg (hx_all (t - 1)) (hx_all t) (fun ht2 ↦ by
      rw [hτ_eq t ht]; exact acfgmFixedTau_pos_of_two_le ht2)
  have hτ1 : τ 1 = 0 := by rw [hτ_eq 1 le_rfl, acfgmFixedTau_one]
  have hτ_pos : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t := fun t ht2 _ ↦ by
    rw [hτ_eq t (by omega)]; exact acfgmFixedTau_pos_of_two_le ht2
  have hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t := fun t ht _ ↦ by
    rw [hη_eq t ht]; exact acfgmFixedEta_pos hη1_pos hβ_lt hL_nn t ht
  have hcond1 := acfgmFixedEta_cond1 (β := βStar) (η₁ := η 1) hL_nn
  have hη2_step : η 2 ≤ (1 - βStar) * η 1 := by rw [hη_eq 2 (by omega)]; exact hcond1.1
  have hη2_lip : 4 * L 1 * η 2 ≤ 1 := by rw [hη_eq 2 (by omega)]; exact hcond1.2
  have hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1) := by
    intro t ht _; rw [hη_eq t (by omega), hη_eq (t - 1) (by omega)]
    exact (acfgmFixedEta_cond4 hη1_pos hβ_le hL_nn ht).1
  have hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * L (t - 1) * η t ≤ τ (t - 1) := by
    intro t ht _; rw [hη_eq t (by omega), hτ_eq (t - 1) (by omega)]
    exact (acfgmFixedEta_cond4 hη1_pos hβ_le hL_nn ht).2.1
  have hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1) := by
    intro t ht _
    rw [hτ_eq (t - 1) (by omega), hη_eq t (by omega), hτ_eq (t - 2) (by omega),
      hη_eq (t - 1) (by omega)]
    exact (acfgmFixedEta_cond4 hη1_pos hβ_le hL_nn ht).2.2
  have havg := acfgm_holder_avg_iterate_le hxStar hk hε hseq hX hh hg hβ_pos hβ_lt hτ1 hτ_pos
    hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step
  have hsum_unif := acfgmFixed_sum_uniform_lower_bound hη1_pos hβ_lt hL_nn k
  have hsum_eq : ∑ t ∈ Finset.Icc 2 (k + 1), acfgmFixedEta βStar (η 1) L t =
      ∑ t ∈ Finset.Icc 2 (k + 1), η t :=
    Finset.sum_congr rfl fun t ht ↦ (hη_eq t (by have := (Finset.mem_Icc.mp ht).1; omega)).symm
  have hsum_lb : 1 * (k : ℝ) ^ 2 / (24 * runningMaxLip βStar (η 1) L k) ≤
      ∑ t ∈ Finset.Icc 2 (k + 1), η t := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos L k
    have hnum : 1 * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 3) := by nlinarith
    have hd := div_le_div_of_nonneg_right hnum
      (by positivity : 0 ≤ 24 * runningMaxLip βStar (η 1) L k)
    exact hd.trans (hsum_unif.trans_eq hsum_eq)
  have hrate_max := acfgm_holder_runningMaxLip_le hf hε hβ_lt hη1_pos hη1_inv
    (x := x) (τ := τ) (k := k) (fun t ht2 _ ↦ by
      rw [hτ_eq t (by omega), acfgmFixedTau_of_two_le ht2]
      exact ⟨by positivity, le_rfl⟩) hk
  simpa only [one_mul] using cor3_rate_from_sum_bound (z := z) hk hε hβ_pos hβ_lt
    hf.nu_nonneg hf.nonneg hη1_pos (hη_pos 2 (by omega) (by omega)) hη1_lip
    zero_lt_one hsum_lb hrate_max havg

private lemma adaptive_holderLocalLip_nonneg {ν Lν ε α βStar η₁ : ℝ} {f : H → ℝ} {g : H → H}
    {τ η : ℕ → ℝ} {x : ℕ → H} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη1 : 0 < η₁) (hβ_lt : βStar < 1)
    (hf : HasSubgradHolder ν Lν f g) (hε : 0 < ε)
    (hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmAdaptiveTau α βStar η₁ (holderLocalLip f g τ ε x) t)
    (hη_eq : ∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α βStar η₁ (holderLocalLip f g τ ε x) t) :
    ∀ t, 1 ≤ t → 0 ≤ holderLocalLip f g τ ε x t ∧ 0 < η t ∧ (2 ≤ t → 1 ≤ τ t) := by
  have hg : IsSubgradOn f g Set.univ := isSubgradOn_iff.mpr fun u _ v _ ↦ hf.subgrad_le u v
  have h1β : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => omega
    | 1 =>
      have hL1 : 0 ≤ holderLocalLip f g τ ε x 1 :=
        holderLocalLip_nonneg le_rfl hε hg (Set.mem_univ _) (Set.mem_univ _) (fun h ↦ by omega)
      have hη1' : 0 < η 1 := by rw [hη_eq 1 le_rfl, acfgmAdaptiveEta_one]; exact hη1
      exact ⟨hL1, hη1', fun h ↦ by omega⟩
    | 2 =>
      have hL1 := (ih 1 (by omega) (by omega)).1
      have hτ2 : 1 ≤ τ 2 := by rw [hτ_eq 2 (by omega), acfgmAdaptiveTau_two]
      have hη2 : 0 < η 2 := by
        rw [hη_eq 2 (by omega), acfgmAdaptiveEta_two]
        exact minDiv_pos (mul_pos h1β hη1) zero_lt_one (by linarith)
      have hL2 : 0 ≤ holderLocalLip f g τ ε x 2 :=
        holderLocalLip_nonneg (by omega) hε hg (Set.mem_univ _) (Set.mem_univ _)
          (fun _ ↦ by linarith)
      exact ⟨hL2, hη2, fun _ ↦ hτ2⟩
    | n + 3 =>
      have hp := ih (n + 2) (by omega) (by omega)
      have hp2 := ih (n + 1) (by omega) (by omega)
      have hτp_pos : 0 < τ (n + 2) := by linarith [hp.2.2 (by omega)]
      have hτp2_nn : 0 ≤ τ (n + 1) := by
        rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ n + 1) with hn | hn
        · rw [← hn, hτ_eq 1 le_rfl, acfgmAdaptiveTau_one]
        · linarith [hp2.2.2 hn]
      have hη_pos : 0 < η (n + 3) := by
        rw [hη_eq (n + 3) (by omega), acfgmAdaptiveEta_of_three_le α βStar η₁ _ (by omega),
          show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
          ← hη_eq (n + 2) (by omega), ← hτ_eq (n + 2) (by omega), ← hτ_eq (n + 1) (by omega)]
        exact minDiv_pos (lt_min (by linarith [hp.2.1])
          (mul_pos (div_pos (by linarith) hτp_pos) hp.2.1)) hτp_pos (by linarith [hp.1])
      have hτ_ge : 1 ≤ τ (n + 3) := by
        rw [hτ_eq (n + 3) (by omega), acfgmAdaptiveTau_of_three_le α βStar η₁ _ (by omega),
          show n + 3 - 1 = n + 2 by omega, ← hη_eq (n + 3) (by omega),
          ← hτ_eq (n + 2) (by omega)]
        have hterm : 0 ≤ 2 * (1 - α) * η (n + 3) * holderLocalLip f g τ ε x (n + 2) / τ (n + 2) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1α) hη_pos.le) hp.1)
            hτp_pos.le
        linarith [hp.2.2 (by omega)]
      have hL_nn : 0 ≤ holderLocalLip f g τ ε x (n + 3) :=
        holderLocalLip_nonneg (by omega) hε hg (Set.mem_univ _) (Set.mem_univ _)
          (fun _ ↦ by linarith)
      exact ⟨hL_nn, hη_pos, fun _ ↦ hτ_ge⟩

/-- Uniformly optimal convergence rate for AC-FGM under `HasSubgradHolder ν Lν f g` and the
adaptive-`τ` stepsize schedule `acfgmAdaptiveTau` / `acfgmAdaptiveEta` with `0 < α ≤ 1`, assuming
`βStar ∈ (0, 1 - √6 / 3]`, `(η 1)⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))`,
and `5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2`. -/
theorem acfgm_holder_cor3_adaptive_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {α ν Lν ε βStar C₀ : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : HasSubgradHolder ν Lν f g)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmAdaptiveTau α βStar (η 1) (holderLocalLip f g τ ε x) t)
    (hη_eq : ∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α βStar (η 1) (holderLocalLip f g τ ε x) t)
    (hη1_pos : 0 < η 1)
    (hη1_inv : (η 1)⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hη1_lip : 5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (12 * max (C₀ / (4 * (1 - βStar))) 4 / (α * βStar)) *
        (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) *
        ‖z 0 - xStar‖ ^ 2 + ε / 2 := by
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have hg : IsSubgradOn f g X := isSubgradOn_iff.mpr fun u _ v _ ↦ hf.subgrad_le u v
  set L : ℕ → ℝ := holderLocalLip f g τ ε x
  have hL_nn : ∀ t, 1 ≤ t → 0 ≤ L t := fun t ht ↦
    (adaptive_holderLocalLip_nonneg hα_pos.le hα_le hη1_pos hβ_lt hf hε hτ_eq hη_eq t ht).1
  have hτ1 : τ 1 = 0 := by rw [hτ_eq 1 le_rfl, acfgmAdaptiveTau_one]
  have hτ_pos : ∀ t, 2 ≤ t → t ≤ k → 0 < τ t := fun t ht2 _ ↦ by
    rw [hτ_eq t (by omega)]
    exact acfgmAdaptiveTau_pos hα_pos.le hα_le hη1_pos hβ_lt hL_nn ht2
  have hη_pos : ∀ t, 1 ≤ t → t ≤ k + 1 → 0 < η t := fun t ht _ ↦ by
    rw [hη_eq t ht]; exact acfgmAdaptiveEta_pos hα_pos.le hα_le hη1_pos hβ_lt hL_nn ht
  have hcond1 := acfgmAdaptiveEta_cond1 (α := α) (β := βStar) (η₁ := η 1) hL_nn
  have hη2_step : η 2 ≤ (1 - βStar) * η 1 := by rw [hη_eq 2 (by omega)]; exact hcond1.1
  have hη2_lip : 4 * L 1 * η 2 ≤ 1 := by rw [hη_eq 2 (by omega)]; exact hcond1.2
  have hη_step : ∀ t, 3 ≤ t → t ≤ k + 1 → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1) := by
    intro t ht _; rw [hη_eq t (by omega), hη_eq (t - 1) (by omega)]
    exact (acfgmAdaptiveEta_cond4 hα_pos.le hα_le hη1_pos hβ_le hL_nn ht).1
  have hη_lip : ∀ t, 3 ≤ t → t ≤ k + 1 → 4 * L (t - 1) * η t ≤ τ (t - 1) := by
    intro t ht _; rw [hη_eq t (by omega), hτ_eq (t - 1) (by omega)]
    exact (acfgmAdaptiveEta_cond4 hα_pos.le hα_le hη1_pos hβ_le hL_nn ht).2.1
  have hτ_step : ∀ t, 3 ≤ t → t ≤ k + 1 → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1) := by
    intro t ht _
    rw [hτ_eq (t - 1) (by omega), hη_eq t (by omega), hτ_eq (t - 2) (by omega),
      hη_eq (t - 1) (by omega)]
    exact (acfgmAdaptiveEta_cond4 hα_pos.le hα_le hη1_pos hβ_le hL_nn ht).2.2
  have havg := acfgm_holder_avg_iterate_le hxStar hk hε hseq hX hh hg hβ_pos hβ_lt hτ1 hτ_pos
    hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step
  have hsum_unif := acfgmAdaptive_sum_uniform_lower_bound hα_pos.le hα_le hη1_pos hβ_le hL_nn k
  have hsum_eq : ∑ t ∈ Finset.Icc 2 (k + 1), acfgmAdaptiveEta α βStar (η 1) L t =
      ∑ t ∈ Finset.Icc 2 (k + 1), η t :=
    Finset.sum_congr rfl fun t ht ↦ (hη_eq t (by have := (Finset.mem_Icc.mp ht).1; omega)).symm
  have hsum_lb : α * (k : ℝ) ^ 2 / (24 * runningMaxLip βStar (η 1) L k) ≤
      ∑ t ∈ Finset.Icc 2 (k + 1), η t := by
    have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos L k
    have hnum := acfgmAdaptive_quad_denom_ge hα_le hk
    have hd := div_le_div_of_nonneg_right hnum
      (by positivity : 0 ≤ 24 * runningMaxLip βStar (η 1) L k)
    exact hd.trans (hsum_unif.trans_eq hsum_eq)
  have hrate_max := acfgm_holder_runningMaxLip_le hf hε hβ_lt hη1_pos hη1_inv
    (x := x) (τ := τ) (k := k) (fun t ht2 _ ↦ by
      rw [hτ_eq t (by omega)]
      exact ⟨acfgmAdaptiveTau_pos hα_pos.le hα_le hη1_pos hβ_lt hL_nn ht2,
        acfgmAdaptiveTau_le_half hα_pos.le hα_le hη1_pos hβ_le hL_nn t ht2⟩) hk
  exact cor3_rate_from_sum_bound (z := z) hk hε hβ_pos hβ_lt hf.nu_nonneg
    hf.nonneg hη1_pos (hη_pos 2 (by omega) (by omega)) hη1_lip hα_pos hsum_lb hrate_max havg

private lemma oracle_complexity_algebra {ν Lν ε K R : ℝ} {k : ℕ}
    (hν₀ : 0 ≤ ν) (hLν : 0 ≤ Lν) (hε : 0 < ε) (hK : 0 < K) (hR : 0 ≤ R)
    (hk : 1 ≤ k)
    (hk_lb : (2 * K) ^ ((1 + ν) / (1 + 3 * ν)) * (Lν * R ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)) ≤
      (k : ℝ)) :
    K * (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) * R ^ 2 + ε / 2 ≤ ε := by
  have h1p : 0 < 1 + ν := by linarith
  have h1p3 : 0 < 1 + 3 * ν := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rcases hLν.eq_or_lt with rfl | hL_pos
  · rw [zero_pow two_ne_zero, zero_div, Real.zero_rpow (by positivity), mul_zero, zero_mul,
      zero_add]
    linarith
  · rcases hR.eq_or_lt with rfl | hR_pos
    · rw [zero_pow two_ne_zero, mul_zero, zero_add]; linarith
    · have hexp_pos : 0 < (1 + 3 * ν) / (1 + ν) := div_pos h1p3 h1p
      have hbase_nn : 0 ≤ (2 * K) ^ ((1 + ν) / (1 + 3 * ν)) *
          (Lν * R ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)) := by positivity
      have hrpow := Real.rpow_le_rpow hbase_nn hk_lb hexp_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * K),
        ← Real.rpow_mul (by positivity : 0 ≤ Lν * R ^ (1 + ν) / ε),
        show ((1 + ν) / (1 + 3 * ν)) * ((1 + 3 * ν) / (1 + ν)) = 1 by
          field_simp [h1p.ne', h1p3.ne'],
        show (2 / (1 + 3 * ν)) * ((1 + 3 * ν) / (1 + ν)) = 2 / (1 + ν) by
          field_simp [h1p.ne', h1p3.ne'],
        Real.rpow_one] at hrpow
      have hsplit : (Lν * R ^ (1 + ν) / ε) ^ (2 / (1 + ν)) =
          Lν ^ (2 / (1 + ν)) * R ^ 2 / ε ^ (2 / (1 + ν)) := by
        rw [Real.div_rpow (by positivity) hε.le,
          Real.mul_rpow hL_pos.le (Real.rpow_nonneg hR_pos.le _),
          ← Real.rpow_mul hR_pos.le,
          show (1 + ν) * (2 / (1 + ν)) = 2 by field_simp [h1p.ne'], Real.rpow_two]
      rw [hsplit] at hrpow
      have hpow_eps : ε ^ (2 / (1 + ν)) = ε * ε ^ ((1 - ν) / (1 + ν)) := by
        calc ε ^ (2 / (1 + ν)) = ε ^ ((1 : ℝ) + (1 - ν) / (1 + ν)) := by
              congr 1; field_simp [h1p.ne']; ring
          _ = ε ^ (1 : ℝ) * ε ^ ((1 - ν) / (1 + ν)) := Real.rpow_add hε _ _
          _ = ε * ε ^ ((1 - ν) / (1 + ν)) := by rw [Real.rpow_one]
      have hpow_rhs : (Lν ^ 2 / (ε ^ (1 - ν) * (k : ℝ) ^ (1 + 3 * ν))) ^ (1 / (1 + ν)) =
          Lν ^ (2 / (1 + ν)) /
            (ε ^ ((1 - ν) / (1 + ν)) * (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν))) := by
        rw [Real.div_rpow (sq_nonneg Lν) (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hk_pos.le _),
          ← Real.rpow_two Lν, ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hε.le,
          ← Real.rpow_mul hk_pos.le]
        have he1 : (2 : ℝ) * (1 / (1 + ν)) = 2 / (1 + ν) := by ring
        have he2 : (1 - ν) * (1 / (1 + ν)) = (1 - ν) / (1 + ν) := by ring
        have he3 : (1 + 3 * ν) * (1 / (1 + ν)) = (1 + 3 * ν) / (1 + ν) := by ring
        rw [he1, he2, he3]
      have hbound : K * (Lν ^ (2 / (1 + ν)) /
          (ε ^ ((1 - ν) / (1 + ν)) * (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν)))) * R ^ 2 ≤ ε / 2 := by
        have hk_rpow_pos : 0 < (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν)) := Real.rpow_pos_of_pos hk_pos _
        have hε_rpow_pos : 0 < ε ^ (2 / (1 + ν)) := Real.rpow_pos_of_pos hε _
        have hε2_rpow_pos : 0 < ε ^ ((1 - ν) / (1 + ν)) := Real.rpow_pos_of_pos hε _
        have h1 : 2 * K * Lν ^ (2 / (1 + ν)) * R ^ 2 ≤
            ε ^ (2 / (1 + ν)) * (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν)) := by
          have hdiv_le : (2 * K * Lν ^ (2 / (1 + ν)) * R ^ 2) / ε ^ (2 / (1 + ν)) ≤
              (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν)) :=
            hrpow.trans_eq' (by ring)
          exact (div_le_iff₀ hε_rpow_pos).mp hdiv_le |>.trans_eq (by ring)
        rw [hpow_eps] at h1
        rw [show K * (Lν ^ (2 / (1 + ν)) /
            (ε ^ ((1 - ν) / (1 + ν)) * (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν)))) * R ^ 2 =
          (K * Lν ^ (2 / (1 + ν)) * R ^ 2) /
            (ε ^ ((1 - ν) / (1 + ν)) * (k : ℝ) ^ ((1 + 3 * ν) / (1 + ν))) by ring,
          div_le_iff₀ (mul_pos hε2_rpow_pos hk_rpow_pos)]
        linarith
      rw [hpow_rhs]
      linarith

/-- Uniform oracle complexity bound for AC-FGM under the fixed-`τ` stepsize schedule:
`O((Lν * ‖z 0 - xStar‖ ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)))` iterations suffice for an
`ε`-optimal averaged iterate across all `ν ∈ [0, 1]`. -/
theorem acfgm_holder_oracle_complexity_fixed {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {ν Lν ε βStar C₀ : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : HasSubgradHolder ν Lν f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmFixedTau t)
    (hη_eq : ∀ t, 1 ≤ t → η t = acfgmFixedEta βStar (η 1) (holderLocalLip f g τ ε x) t)
    (hη1_pos : 0 < η 1)
    (hη1_inv : (η 1)⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hη1_lip : 5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2)
    (hk_lb : (2 * (12 * max (C₀ / (4 * (1 - βStar))) 4 / βStar)) ^ ((1 + ν) / (1 + 3 * ν)) *
        (Lν * ‖z 0 - xStar‖ ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)) ≤ (k : ℝ)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤ ε := by
  have hK_pos : 0 < 12 * max (C₀ / (4 * (1 - βStar))) 4 / βStar := by
    have : 0 < max (C₀ / (4 * (1 - βStar))) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  have hrate := acfgm_holder_cor3_fixed_le hxStar hk hε hseq hX hh hf hβ_pos hβ_le hβ1 hβ_eq
    hτ_eq hη_eq hη1_pos hη1_inv hη1_lip
  have halg := oracle_complexity_algebra hf.nu_nonneg hf.nonneg hε hK_pos
    (norm_nonneg _) hk hk_lb
  exact hrate.trans halg

/-- Uniform oracle complexity bound for AC-FGM under the adaptive-`τ` stepsize schedule with
`0 < α ≤ 1`: `O((Lν * ‖z 0 - xStar‖ ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)))` iterations suffice for
an `ε`-optimal averaged iterate across all `ν ∈ [0, 1]`. -/
theorem acfgm_holder_oracle_complexity_adaptive {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {α ν Lν ε βStar C₀ : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : HasSubgradHolder ν Lν f g)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmAdaptiveTau α βStar (η 1) (holderLocalLip f g τ ε x) t)
    (hη_eq : ∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α βStar (η 1) (holderLocalLip f g τ ε x) t)
    (hη1_pos : 0 < η 1)
    (hη1_inv : (η 1)⁻¹ ≤ C₀ * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)))
    (hη1_lip : 5 * η 1 * holderLocalLip f g τ ε x 1 ≤ 2)
    (hk_lb : (2 * (12 * max (C₀ / (4 * (1 - βStar))) 4 / (α * βStar))) ^
          ((1 + ν) / (1 + 3 * ν)) *
        (Lν * ‖z 0 - xStar‖ ^ (1 + ν) / ε) ^ (2 / (1 + 3 * ν)) ≤ (k : ℝ)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤ ε := by
  have hK_pos : 0 < 12 * max (C₀ / (4 * (1 - βStar))) 4 / (α * βStar) := by
    have : 0 < max (C₀ / (4 * (1 - βStar))) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  have hrate := acfgm_holder_cor3_adaptive_le hxStar hk hε hseq hX hh hf hα_pos hα_le hβ_pos
    hβ_le hβ1 hβ_eq hτ_eq hη_eq hη1_pos hη1_inv hη1_lip
  have halg := oracle_complexity_algebra hf.nu_nonneg hf.nonneg hε hK_pos
    (norm_nonneg _) hk hk_lb
  exact hrate.trans halg

/-- Initial perturbation inverse-stepsize bound: choosing `η₁ = ζ / holderLocalLipInit ε zNeg1 z₀ g`
with `0 < ζ` and `0 < holderLocalLipInit ε zNeg1 z₀ g` guarantees
`η₁⁻¹ ≤ (4 / ζ) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))`. -/
theorem acfgm_holder_init_step_inv_le {ν Lν ε ζ η₁ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : HasSubgradHolder ν Lν f g) (hε : 0 < ε) (hζ : 0 < ζ) (zNeg1 z₀ : H)
    (hL0 : 0 < holderLocalLipInit ε zNeg1 z₀ g)
    (hη₁ : η₁ = ζ / holderLocalLipInit ε zNeg1 z₀ g) :
    η₁⁻¹ ≤ (4 / ζ) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  have hbound : holderLocalLipInit ε zNeg1 z₀ g ≤
      4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) :=
    (hf.holderLocalLipInit_le hε zNeg1 z₀).trans
      (holderQuadraticScale_div_four_le hf.nu_nonneg hf.nu_le_one hf.nonneg hε)
  have hinv_eq : η₁⁻¹ = holderLocalLipInit ε zNeg1 z₀ g / ζ := by
    rw [hη₁]; field_simp [hL0.ne', hζ.ne']
  have hdiv := div_le_div_of_nonneg_right hbound hζ.le
  rw [hinv_eq]
  linarith [hdiv, show (4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))) / ζ =
    (4 / ζ) * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) by ring]

end Corollary3

end Papers.arxiv_2310_10082

end

end

