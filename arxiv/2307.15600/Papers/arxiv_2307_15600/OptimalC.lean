module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.RhoDerivative
public import Papers.arxiv_2307_15600.ScaleInvariance

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Optimal Fractional Offset $t^*(a, b)$ and Global Minimization of $\rho(c)$

Formalizes the second half of Section 4.5 (*Minimising $\rho(c)$*) of Mike Day, *Generalising the
Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`): the clamping helper `clamp`, the
closed-form optimal fractional offset $t^*(a, b)$, sign analysis of $\sigma(t)$ in both regimes
$\alpha = 1$ and $\alpha \ge 2$, piecewise monotonicity of $\rho(t)$ on $[0, t^*]$ and $[t^*, 1]$,
and global optimality and integer-shift uniqueness of $c = s + t^*$ for $\rho(c)$.

## Main declarations

- `Papers.arxiv_2307_15600.clamp`, `Papers.arxiv_2307_15600.tStar`: clamping helper and
  closed-form optimal fractional offset $t^*(a, b)$ with branch characterizations for
  $\alpha = 1$ and $\alpha \ge 2$.
- `Papers.arxiv_2307_15600.alpha_beta_gamma_bounds`,
  `Papers.arxiv_2307_15600.rGammaOfT_bounds_phi`, `Papers.arxiv_2307_15600.sigma_t0_pos`,
  `Papers.arxiv_2307_15600.sigma_lt_neg_008_of_lt_t0`,
  `Papers.arxiv_2307_15600.tStar_mem_Ioo`,
  `Papers.arxiv_2307_15600.sigma_neg_of_lt_tStar`,
  `Papers.arxiv_2307_15600.sigma_pos_of_tStar_lt`: coprime bounds and sign characterization of
  $\sigma(t)$ relative to $t^*$.
- `Papers.arxiv_2307_15600.strictAntiOn_rhoOfT_Icc_tStar`,
  `Papers.arxiv_2307_15600.strictMonoOn_rhoOfT_Icc_tStar`,
  `Papers.arxiv_2307_15600.rhoOfT_tStar_lt_of_ne`,
  `Papers.arxiv_2307_15600.rho_eq_rhoOfT_fract`,
  `Papers.arxiv_2307_15600.rho_add_tStar_le`,
  `Papers.arxiv_2307_15600.rho_add_tStar_lt_of_fract_ne`,
  `Papers.arxiv_2307_15600.rho_add_tStar_eq_iff`: strict unimodality of $\rho(t)$ on $[0, 1]$
  and global minimization of $\rho(c)$ at $c = s + t^*$.

## Source correspondence

- Section 4.5 (`minimising_rho.tex`, Eqs. `\eqref{eq:t_star-alpha-1}`,
  `\eqref{eq:alpha-beta-gamma-bounds}`, `\eqref{eq:r-gamma-ineqs}`,
  `\eqref{eq:t_star-alpha-2}`, `\eqref{eq:t-star}`): `clamp`, `tStar`, `alpha_beta_gamma_bounds`,
  `rGammaOfT_bounds_phi`, `sigma_t0_pos`, `sigma_lt_neg_008_of_lt_t0`, `tStar_mem_Ioo`,
  `sigma_neg_of_lt_tStar`, `sigma_pos_of_tStar_lt`, `strictAntiOn_rhoOfT_Icc_tStar`,
  `strictMonoOn_rhoOfT_Icc_tStar`, `rhoOfT_tStar_lt_of_ne`, `rho_eq_rhoOfT_fract`,
  `rho_add_tStar_eq`, `rho_add_tStar_le`, `rho_add_tStar_lt_of_fract_ne`, `rho_add_tStar_eq_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Optimal Fractional Offset $t^*$ and Global Optimality of $s + t^*$ -/

/-- Clamping a real number $x$ to the interval $[\mathrm{lo}, \mathrm{hi}]$. -/
def clamp (x lo hi : ℝ) : ℝ := max lo (min x hi)

/-- Definitional unfolding of `clamp`. -/
theorem clamp_def (x lo hi : ℝ) : clamp x lo hi = max lo (min x hi) := rfl

/-- When $x \le \mathrm{lo} \le \mathrm{hi}$, `clamp x lo hi = lo`. -/
theorem clamp_eq_lo {x lo hi : ℝ} (hlo : x ≤ lo) (h : lo ≤ hi) : clamp x lo hi = lo := by
  rw [clamp_def, min_eq_left (hlo.trans h), max_eq_left hlo]

/-- When $\mathrm{lo} \le \mathrm{hi} \le x$, `clamp x lo hi = hi`. -/
theorem clamp_eq_hi {x lo hi : ℝ} (h : lo ≤ hi) (hhi : hi ≤ x) : clamp x lo hi = hi := by
  rw [clamp_def, min_eq_right hhi, max_eq_right h]

/-- When $\mathrm{lo} \le x \le \mathrm{hi}$, `clamp x lo hi = x`. -/
theorem clamp_eq_self {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) : clamp x lo hi = x := by
  rw [clamp_def, min_eq_left hhi, max_eq_right hlo]

/-- The optimal fractional offset $t^*(a, b)$ minimizing $\rho(c)$ over $t = \{c\} \in [0, 1)$. -/
noncomputable def tStar (a b : ℕ) : ℝ :=
  if min a b = 1 then
    clamp (t1 (a + b)) (((rBar (a + b) : ℝ) - 1) / ((max a b : ℕ) : ℝ))
      ((rBar (a + b) : ℝ) / ((max a b : ℕ) : ℝ))
  else t0 (min a b : ℝ)

/-- Definitional unfolding of `tStar`. -/
theorem tStar_def (a b : ℕ) :
    tStar a b =
      if min a b = 1 then
        clamp (t1 (a + b)) (((rBar (a + b) : ℝ) - 1) / ((max a b : ℕ) : ℝ))
          ((rBar (a + b) : ℝ) / ((max a b : ℕ) : ℝ))
      else t0 (min a b : ℝ) := rfl

/-- Closed-form expression for `tStar` when $\alpha = \min(a, b) = 1$. -/
theorem tStar_of_min_eq_one {a b : ℕ} (h : min a b = 1) :
    tStar a b = clamp (t1 (a + b)) (((rBar (a + b) : ℝ) - 1) / ((max a b : ℕ) : ℝ))
      ((rBar (a + b) : ℝ) / ((max a b : ℕ) : ℝ)) := by
  rw [tStar_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

/-- Closed-form expression for `tStar` when $\alpha = \min(a, b) \ge 2$. -/
theorem tStar_of_two_le_min {a b : ℕ} (h : 2 ≤ min a b) : tStar a b = t0 (min a b : ℝ) := by
  rw [tStar_def, ite_eq_right_iff.mpr fun h1 ↦ by omega]

/-- For coprime $a, b$ with $\min(a, b) \ge 2$, we have $\max(a, b) \ge 3$ and $a + b \ge 5$. -/
theorem alpha_beta_gamma_bounds {a b : ℕ} (hmin : 2 ≤ min a b) (hcop : Nat.Coprime a b) :
    3 ≤ max a b ∧ 5 ≤ a + b := by
  have hne : a ≠ b := by
    rintro rfl
    have hgcd := hcop.gcd_eq_one
    rw [Nat.gcd_self] at hgcd; omega
  have hsum : min a b + max a b = a + b := min_add_max a b
  omega

/-- Bounds relating `rGammaOfT a b t`, `rBar (a + b)`, and `phi (a + b)`. -/
theorem rGammaOfT_bounds_phi {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    phi ((a + b : ℕ) : ℝ) - 2 < ((rBar (a + b) - 1 : ℕ) : ℝ) ∧
      ((rBar (a + b) - 1 : ℕ) : ℝ) ≤ (rGammaOfT a b t : ℝ) ∧
      (rGammaOfT a b t : ℝ) ≤ (rBar (a + b) : ℝ) ∧
      (rBar (a + b) : ℝ) ≤ phi ((a + b : ℕ) : ℝ) := by
  have hγ2 : 2 ≤ a + b := by omega
  have hr1 : 1 ≤ rBar (a + b) := (rBar_bounds hγ2).1
  obtain ⟨ht1_pos, ht1_lt1⟩ := t1_mem_Ioo hγ2
  have hsum := rBar_add_t1 (a + b)
  have hsub_cast : ((rBar (a + b) - 1 : ℕ) : ℝ) = (rBar (a + b) : ℝ) - 1 := by
    rw [Nat.cast_sub hr1]; push_cast; rfl
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · rw [rGammaOfT_def]; split_ifs <;> exact_mod_cast (by omega : rBar (a + b) - 1 ≤ _)
  · rw [rGammaOfT_def]; split_ifs <;> exact_mod_cast (by omega : _ ≤ rBar (a + b))

/-- For coprime $a, b$ with $\min(a, b) \ge 2$, $\sigma(t_0(\alpha)) > 0$. -/
theorem sigma_t0_pos {a b : ℕ} (hmin : 2 ≤ min a b) (hcop : Nat.Coprime a b) :
    0 < sigma a b (t0 (min a b : ℝ)) := by
  have ha : 0 < a := lt_of_lt_of_le (by omega : 0 < 2) (hmin.trans (min_le_left a b))
  have hb : 0 < b := lt_of_lt_of_le (by omega : 0 < 2) (hmin.trans (min_le_right a b))
  obtain ⟨hβ3, hγ5⟩ := alpha_beta_gamma_bounds hmin hcop
  set α : ℝ := ((min a b : ℕ) : ℝ)
  set β : ℝ := ((max a b : ℕ) : ℝ)
  set γ : ℝ := ((a + b : ℕ) : ℝ)
  have hα2 : (2 : ℝ) ≤ α := by simpa [α] using (Nat.cast_le (α := ℝ)).mpr hmin
  have hγ5_r : (5 : ℝ) ≤ γ := by simpa [γ] using (Nat.cast_le (α := ℝ)).mpr hγ5
  have hsum : α + β = γ := by simp [α, β, γ]
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by simpa [β] using (Nat.cast_pos (α := ℝ)).mpr (by omega : 0 < max a b)
  have hγ_pos : 0 < γ := by linarith
  have hmin_cast : (min (a : ℝ) (b : ℝ)) = α := (Nat.cast_min a b).symm
  have hrα : rAlphaOfT a b (t0 α) = min a b - 1 := by
    rw [rAlphaOfT_def, hmin_cast, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
  have hrγ_le : (rGammaOfT a b (t0 α) : ℝ) ≤ phi γ :=
    (rGammaOfT_bounds_phi ha hb (t0 α)).2.2.1.trans (rGammaOfT_bounds_phi ha hb (t0 α)).2.2.2
  obtain ⟨ht0_lo, _⟩ := t0_bounds_loose hα2
  obtain ⟨_, hphi_hi⟩ := phi_bounds_loose (by linarith : (1 : ℝ) ≤ γ)
  obtain ⟨hlam_lo, hlam_hi⟩ := lambdaConst_bounds
  have hcast_sub : ((min a b - 1 : ℕ) : ℝ) = α - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ min a b), Nat.cast_one]
  have hsig : sigma a b (t0 α) = β * t0 α + γ * (α - 1) - α * (rGammaOfT a b (t0 α) : ℝ) := by
    rw [sigma_def, hrα, hcast_sub]
  have h1 : 0.3 * β < β * t0 α := by nlinarith
  have h2 : α * (rGammaOfT a b (t0 α) : ℝ) < α * (lambdaConst * γ + 0.6) :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt hrγ_le hphi_hi) hα_pos
  have hstep1 : (1 - lambdaConst) * α * γ - 0.9 * α - 0.7 * γ < sigma a b (t0 α) := by
    have hβ_eq : β = γ - α := by linarith
    rw [hsig]; nlinarith
  have hstep2 : (1 - lambdaConst) * ((α - 1.3) * (γ - 1.7) - 2.21) <
      (1 - lambdaConst) * α * γ - 0.9 * α - 0.7 * γ := by nlinarith
  have hstep3 : 0.1 * (1 - lambdaConst) ≤ (1 - lambdaConst) * ((α - 1.3) * (γ - 1.7) - 2.21) := by
    have hlam1 : 0 < 1 - lambdaConst := by linarith
    have hfac : (0.1 : ℝ) ≤ (α - 1.3) * (γ - 1.7) - 2.21 := by nlinarith
    nlinarith
  have h01 : (0 : ℝ) < 0.1 * (1 - lambdaConst) := by nlinarith
  rw [hmin_cast]; linarith

/-- For coprime $a, b$ with $\min(a, b) \ge 2$ and any $t < t_0(\alpha)$, $\sigma(t) < -0.08$. -/
theorem sigma_lt_neg_008_of_lt_t0 {a b : ℕ} (hmin : 2 ≤ min a b) (hcop : Nat.Coprime a b)
    {t : ℝ} (ht : t < t0 (min a b : ℝ)) :
    sigma a b t < -0.08 := by
  have ha : 0 < a := lt_of_lt_of_le (by omega : 0 < 2) (hmin.trans (min_le_left a b))
  have hb : 0 < b := lt_of_lt_of_le (by omega : 0 < 2) (hmin.trans (min_le_right a b))
  obtain ⟨hβ3, hγ5⟩ := alpha_beta_gamma_bounds hmin hcop
  set α : ℝ := ((min a b : ℕ) : ℝ)
  set β : ℝ := ((max a b : ℕ) : ℝ)
  set γ : ℝ := ((a + b : ℕ) : ℝ)
  have hα2 : (2 : ℝ) ≤ α := by simpa [α] using (Nat.cast_le (α := ℝ)).mpr hmin
  have hγ5_r : (5 : ℝ) ≤ γ := by simpa [γ] using (Nat.cast_le (α := ℝ)).mpr hγ5
  have hsum : α + β = γ := by simp [α, β, γ]
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by simpa [β] using (Nat.cast_pos (α := ℝ)).mpr (by omega : 0 < max a b)
  have hmin_cast : (min (a : ℝ) (b : ℝ)) = α := (Nat.cast_min a b).symm
  have ht' : t < t0 α := by rwa [← hmin_cast]
  have hrα : rAlphaOfT a b t = 0 := by rw [rAlphaOfT_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hrγ_gt : phi γ - 2 < (rGammaOfT a b t : ℝ) :=
    lt_of_lt_of_le (rGammaOfT_bounds_phi ha hb t).1 (rGammaOfT_bounds_phi ha hb t).2.1
  obtain ⟨_, ht0_hi⟩ := t0_bounds_loose hα2
  obtain ⟨hphi_lo, _⟩ := phi_bounds_loose (by linarith : (1 : ℝ) ≤ γ)
  obtain ⟨hlam_lo, _⟩ := lambdaConst_bounds
  have hsig : sigma a b t = β * t - α * (rGammaOfT a b t : ℝ) := by
    rw [sigma_def, hrα]; simp [α, β]
  have h1 : β * t < 0.44 * β := by nlinarith
  have h2 : α * (lambdaConst * γ + 0.5 - 2) < α * (rGammaOfT a b t : ℝ) :=
    mul_lt_mul_of_pos_left (by linarith) hα_pos
  have h3 : 0 < (lambdaConst - 0.44) * α * γ := by positivity
  have h4 : -0.44 * α * γ + 1.06 * α + 0.44 * γ ≤ -0.08 := by nlinarith
  linarith

/-- For all $a, b > 0$, the optimal fractional offset $t^*(a, b)$ lies strictly inside $(0, 1)$. -/
theorem tStar_mem_Ioo {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : tStar a b ∈ Set.Ioo 0 1 := by
  have hmin_ge1 : 1 ≤ min a b := lt_min ha hb
  rcases eq_or_lt_of_le hmin_ge1 with h1 | h2
  · rw [tStar_of_min_eq_one h1.symm, clamp_def]
    have hγ2 : 2 ≤ a + b := by omega
    obtain ⟨hr1, hr_hi⟩ := rBar_bounds hγ2
    obtain ⟨ht1_pos, ht1_lt1⟩ := t1_mem_Ioo hγ2
    have hβ_eq : max a b = a + b - 1 := by have := min_add_max a b; omega
    have hβ_pos : (0 : ℝ) < (max a b : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le ha (le_max_left a b))
    have hr_pos : (0 : ℝ) < (rBar (a + b) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhi_pos : 0 < (rBar (a + b) : ℝ) / ((max a b : ℕ) : ℝ) := div_pos hr_pos hβ_pos
    have hlo_lt_one : ((rBar (a + b) : ℝ) - 1) / ((max a b : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hβ_pos]
      have : (rBar (a + b) : ℝ) ≤ ((max a b : ℕ) : ℝ) := by
        exact_mod_cast (by omega : rBar (a + b) ≤ max a b)
      linarith
    exact ⟨lt_of_lt_of_le (lt_min ht1_pos hhi_pos) (le_max_right _ _),
      max_lt hlo_lt_one (lt_of_le_of_lt (min_le_left _ _) ht1_lt1)⟩
  · rw [tStar_of_two_le_min h2]; exact t0_mem_Ioo (by exact_mod_cast h2)

/-- For coprime $a, b > 0$ and any $t < t^*(a, b)$, $\sigma(t) < 0$. -/
theorem sigma_neg_of_lt_tStar {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    {t : ℝ} (ht : t < tStar a b) : sigma a b t < 0 := by
  have hmin_ge1 : 1 ≤ min a b := lt_min ha hb
  rcases eq_or_lt_of_le hmin_ge1 with h1 | h2
  · have hmin1 : min a b = 1 := h1.symm
    have hγ2 : 2 ≤ a + b := by omega
    have hr1 : 1 ≤ rBar (a + b) := (rBar_bounds hγ2).1
    have hβ_pos : (0 : ℝ) < (max a b : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le ha (le_max_left a b))
    have hrα0 : rAlphaOfT a b t = 0 := by rw [rAlphaOfT_def, hmin1]; simp
    have hsig : sigma a b t = ((max a b : ℕ) : ℝ) * t - (rGammaOfT a b t : ℝ) := by
      rw [sigma_def, hrα0, hmin1]; simp
    set r : ℝ := (rBar (a + b) : ℝ)
    set β : ℝ := ((max a b : ℕ) : ℝ)
    have hsub_cast : ((rBar (a + b) - 1 : ℕ) : ℝ) = r - 1 := by
      rw [Nat.cast_sub hr1]; push_cast; rfl
    have hlo_le_hi : (r - 1) / β ≤ r / β := div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    rw [tStar_of_min_eq_one hmin1] at ht
    rw [hsig, rGammaOfT_def]
    by_cases hcase1 : t1 (a + b) ≤ (r - 1) / β
    · rw [clamp_eq_lo hcase1 hlo_le_hi] at ht
      have hβt : β * t < r - 1 := (lt_div_iff₀ hβ_pos).mp ht |> fun h ↦ by linarith
      split_ifs
      · linarith
      · rw [hsub_cast]; linarith
    · push Not at hcase1
      by_cases hcase2 : t1 (a + b) ≤ r / β
      · rw [clamp_eq_self hcase1.le hcase2] at ht
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        have hβt : β * t < r := (lt_div_iff₀ hβ_pos).mp (lt_of_lt_of_le ht hcase2)
          |> fun h ↦ by linarith
        linarith
      · push Not at hcase2
        rw [clamp_eq_hi hlo_le_hi hcase2.le] at ht
        have ht_lt_t1 : t < t1 (a + b) := lt_trans ht hcase2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_lt_t1 h]
        have hβt : β * t < r := (lt_div_iff₀ hβ_pos).mp ht |> fun h ↦ by linarith
        linarith
  · rw [tStar_of_two_le_min h2] at ht
    linarith [sigma_lt_neg_008_of_lt_t0 h2 hcop ht]

/-- For coprime $a, b > 0$ and any $t > t^*(a, b)$, $\sigma(t) > 0$. -/
theorem sigma_pos_of_tStar_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    {t : ℝ} (ht : tStar a b < t) : 0 < sigma a b t := by
  have hmin_ge1 : 1 ≤ min a b := lt_min ha hb
  rcases eq_or_lt_of_le hmin_ge1 with h1 | h2
  · have hmin1 : min a b = 1 := h1.symm
    have hγ2 : 2 ≤ a + b := by omega
    have hr1 : 1 ≤ rBar (a + b) := (rBar_bounds hγ2).1
    have hβ_pos : (0 : ℝ) < (max a b : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le ha (le_max_left a b))
    have hrα0 : rAlphaOfT a b t = 0 := by rw [rAlphaOfT_def, hmin1]; simp
    have hsig : sigma a b t = ((max a b : ℕ) : ℝ) * t - (rGammaOfT a b t : ℝ) := by
      rw [sigma_def, hrα0, hmin1]; simp
    set r : ℝ := (rBar (a + b) : ℝ)
    set β : ℝ := ((max a b : ℕ) : ℝ)
    have hsub_cast : ((rBar (a + b) - 1 : ℕ) : ℝ) = r - 1 := by
      rw [Nat.cast_sub hr1]; push_cast; rfl
    have hlo_le_hi : (r - 1) / β ≤ r / β := div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    rw [tStar_of_min_eq_one hmin1] at ht
    rw [hsig, rGammaOfT_def]
    by_cases hcase1 : t1 (a + b) ≤ (r - 1) / β
    · rw [clamp_eq_lo hcase1 hlo_le_hi] at ht
      have ht_ge : t1 (a + b) ≤ t := hcase1.trans ht.le
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht_ge), hsub_cast]
      have hβt : r - 1 < β * t := (div_lt_iff₀ hβ_pos).mp ht |> fun h ↦ by linarith
      linarith
    · push Not at hcase1
      by_cases hcase2 : t1 (a + b) ≤ r / β
      · rw [clamp_eq_self hcase1.le hcase2] at ht
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht.le), hsub_cast]
        have hβt : r - 1 < β * t := (div_lt_iff₀ hβ_pos).mp (lt_trans hcase1 ht)
          |> fun h ↦ by linarith
        linarith
      · push Not at hcase2
        rw [clamp_eq_hi hlo_le_hi hcase2.le] at ht
        have hβt : r < β * t := (div_lt_iff₀ hβ_pos).mp ht |> fun h ↦ by linarith
        split_ifs
        · linarith
        · rw [hsub_cast]; linarith
  · rw [tStar_of_two_le_min h2] at ht
    exact lt_trans (sigma_t0_pos h2 hcop) (strictMono_sigma ha ht)

private lemma strictAntiOn_Icc_join {f : ℝ → ℝ} {u c v : ℝ}
    (h1 : StrictAntiOn f (Set.Icc u c)) (h2 : StrictAntiOn f (Set.Icc c v)) :
    StrictAntiOn f (Set.Icc u v) := by
  intro x hx y hy hxy
  by_cases hyc : y ≤ c
  · exact h1 ⟨hx.1, hxy.le.trans hyc⟩ ⟨hx.1.trans hxy.le, hyc⟩ hxy
  · push Not at hyc
    by_cases hcx : c ≤ x
    · exact h2 ⟨hcx, hx.2⟩ ⟨hcx.trans hxy.le, hy.2⟩ hxy
    · push Not at hcx
      exact (h2 ⟨le_rfl, hyc.le.trans hy.2⟩ ⟨hyc.le, hy.2⟩ hyc).trans
        (h1 ⟨hx.1, hcx.le⟩ ⟨hx.1.trans hcx.le, le_rfl⟩ hcx)

private lemma strictAntiOn_Icc_of_avoid_one {f : ℝ → ℝ} {u v p : ℝ}
    (hcont : ContinuousOn f (Set.Icc u v))
    (hderiv : ∀ t ∈ Set.Ioo u v, t ≠ p → deriv f t < 0) :
    StrictAntiOn f (Set.Icc u v) := by
  by_cases hp : p ∈ Set.Ioo u v
  · refine strictAntiOn_Icc_join
      (strictAntiOn_of_deriv_neg (convex_Icc u p)
        (hcont.mono (Set.Icc_subset_Icc_right hp.2.le)) fun t ht ↦ ?_)
      (strictAntiOn_of_deriv_neg (convex_Icc p v)
        (hcont.mono (Set.Icc_subset_Icc_left hp.1.le)) fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact hderiv t ⟨ht.1, ht.2.trans hp.2⟩ ht.2.ne
    · rw [interior_Icc] at ht; exact hderiv t ⟨hp.1.trans ht.1, ht.2⟩ ht.1.ne'
  · refine strictAntiOn_of_deriv_neg (convex_Icc u v) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht; exact hderiv t ht fun h ↦ hp (h ▸ ht)

private lemma strictAntiOn_Icc_of_avoid_two {f : ℝ → ℝ} {u v p q : ℝ}
    (hcont : ContinuousOn f (Set.Icc u v))
    (hderiv : ∀ t ∈ Set.Ioo u v, t ≠ p → t ≠ q → deriv f t < 0) :
    StrictAntiOn f (Set.Icc u v) := by
  by_cases hq : q ∈ Set.Ioo u v
  · refine strictAntiOn_Icc_join
      (strictAntiOn_Icc_of_avoid_one (p := p)
        (hcont.mono (Set.Icc_subset_Icc_right hq.2.le)) fun t ht htp ↦
          hderiv t ⟨ht.1, ht.2.trans hq.2⟩ htp ht.2.ne)
      (strictAntiOn_Icc_of_avoid_one (p := p)
        (hcont.mono (Set.Icc_subset_Icc_left hq.1.le)) fun t ht htp ↦
          hderiv t ⟨hq.1.trans ht.1, ht.2⟩ htp ht.1.ne')
  · exact strictAntiOn_Icc_of_avoid_one (p := p) hcont fun t ht htp ↦
      hderiv t ht htp fun h ↦ hq (h ▸ ht)

private lemma strictMonoOn_Icc_of_avoid_two {f : ℝ → ℝ} {u v p q : ℝ}
    (hcont : ContinuousOn f (Set.Icc u v))
    (hderiv : ∀ t ∈ Set.Ioo u v, t ≠ p → t ≠ q → 0 < deriv f t) :
    StrictMonoOn f (Set.Icc u v) := by
  have hanti : StrictAntiOn (fun t ↦ -f t) (Set.Icc u v) :=
    strictAntiOn_Icc_of_avoid_two (p := p) (q := q) hcont.neg fun t ht htp htq ↦ by
      change deriv (-f) t < 0
      rw [deriv.neg]; linarith [hderiv t ht htp htq]
  intro x hx y hy hxy; linarith [hanti hx hy hxy]

/-- For coprime $a, b > 0$, `rhoOfT a b` is strictly decreasing on $[0, t^*(a, b)]$. -/
theorem strictAntiOn_rhoOfT_Icc_tStar {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    StrictAntiOn (rhoOfT a b) (Set.Icc 0 (tStar a b)) := by
  refine strictAntiOn_Icc_of_avoid_two (p := t0 (min a b : ℝ)) (q := t1 (a + b))
    ((continuousOn_rhoOfT ha hb).mono (Set.Icc_subset_Icc_right (tStar_mem_Ioo ha hb).2.le))
    fun t ht ht0 ht1 ↦ ?_
  rw [(hasDerivAt_rhoOfT ha hb ht.1.le ht0 ht1).deriv]
  exact mul_neg_of_pos_of_neg (rhoDerivFactor_pos ha hb ht.1.le)
    (sigma_neg_of_lt_tStar ha hb hcop ht.2)

/-- For coprime $a, b > 0$, `rhoOfT a b` is strictly increasing on $[t^*(a, b), 1]$. -/
theorem strictMonoOn_rhoOfT_Icc_tStar {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    StrictMonoOn (rhoOfT a b) (Set.Icc (tStar a b) 1) := by
  have htStar := tStar_mem_Ioo ha hb
  refine strictMonoOn_Icc_of_avoid_two (p := t0 (min a b : ℝ)) (q := t1 (a + b))
    ((continuousOn_rhoOfT ha hb).mono (Set.Icc_subset_Icc_left htStar.1.le))
    fun t ht ht0 ht1 ↦ ?_
  have ht_pos : 0 ≤ t := (htStar.1.trans ht.1).le
  rw [(hasDerivAt_rhoOfT ha hb ht_pos ht0 ht1).deriv]
  exact mul_pos (rhoDerivFactor_pos ha hb ht_pos) (sigma_pos_of_tStar_lt ha hb hcop ht.1)

/-- Strict global minimality of `rhoOfT a b` at `tStar a b` on $[0, 1]$. -/
theorem rhoOfT_tStar_lt_of_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hne : t ≠ tStar a b) :
    rhoOfT a b (tStar a b) < rhoOfT a b t := by
  have htStar := tStar_mem_Ioo ha hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_rhoOfT_Icc_tStar ha hb hcop ⟨ht.1, hlt.le⟩ ⟨htStar.1.le, le_rfl⟩ hlt
  · exact strictMonoOn_rhoOfT_Icc_tStar ha hb hcop ⟨le_rfl, htStar.2.le⟩ ⟨hgt.le, ht.2⟩ hgt

/-- `rho a b c` depends only on the fractional part $\{c\}$ via `rhoOfT`. -/
theorem rho_eq_rhoOfT_fract (a b : ℕ) (c : ℝ) : rho a b c = rhoOfT a b (Int.fract c) := by
  rw [rho_def, zMax_def, zMin_def, zeta_def, zeta_def, rhoOfT_def, rGammaOfT_fract,
    rAlphaOfT_fract]
  have h2z : ∀ r : ℕ, (2 : ℝ) ^ (⌊c⌋ - (r : ℤ)) = (2 : ℝ) ^ (⌊c⌋ : ℤ) * (2 : ℝ) ^ (-(r : ℤ)) :=
    fun r ↦ by rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [h2z (rGamma a b c), h2z (rAlpha a b c), mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (⌊c⌋ : ℤ) ≠ 0)]

/-- Evaluating `rho a b` at any integer shift `s + tStar a b` gives `rhoOfT a b (tStar a b)`. -/
@[simp, grind =]
theorem rho_add_tStar_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : ℤ) :
    rho a b ((s : ℝ) + tStar a b) = rhoOfT a b (tStar a b) := by
  have htStar := tStar_mem_Ioo ha hb
  rw [add_comm, rho_add_int, rho_eq_rhoOfT_fract,
    Int.fract_eq_self.mpr ⟨htStar.1.le, htStar.2⟩]

/-- Global minimality of `rho a b` at `s + tStar a b` over all $c \in \mathbb{R}$. -/
theorem rho_add_tStar_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (s : ℤ) (c : ℝ) :
    rho a b ((s : ℝ) + tStar a b) ≤ rho a b c := by
  rw [rho_add_tStar_eq ha hb s, rho_eq_rhoOfT_fract]
  by_cases hEq : Int.fract c = tStar a b
  · rw [hEq]
  · exact (rhoOfT_tStar_lt_of_ne ha hb hcop ⟨Int.fract_nonneg c, (Int.fract_lt_one c).le⟩ hEq).le

/-- Strict inequality $\rho(s + t^*) < \rho(c)$ whenever $\{c\} \neq t^*(a, b)$. -/
theorem rho_add_tStar_lt_of_fract_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (s : ℤ) {c : ℝ} (hne : Int.fract c ≠ tStar a b) :
    rho a b ((s : ℝ) + tStar a b) < rho a b c := by
  rw [rho_add_tStar_eq ha hb s, rho_eq_rhoOfT_fract]
  exact rhoOfT_tStar_lt_of_ne ha hb hcop ⟨Int.fract_nonneg c, (Int.fract_lt_one c).le⟩ hne

/-- Characterization of all global minimizers of `rho a b`: $\rho(c) = \rho(s + t^*)$ if and only
if $c = k + t^*$ for some integer $k \in \mathbb{Z}$. -/
theorem rho_add_tStar_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (s : ℤ) (c : ℝ) :
    rho a b c = rho a b ((s : ℝ) + tStar a b) ↔ ∃ k : ℤ, c = (k : ℝ) + tStar a b := by
  constructor
  · intro hEq
    have hfr : Int.fract c = tStar a b := by
      by_contra hne; linarith [rho_add_tStar_lt_of_fract_ne ha hb hcop s hne]
    exact ⟨⌊c⌋, by rw [← hfr, Int.floor_add_fract c]⟩
  · rintro ⟨k, rfl⟩; rw [rho_add_tStar_eq ha hb k, rho_add_tStar_eq ha hb s]

end

end Papers.arxiv_2307_15600
