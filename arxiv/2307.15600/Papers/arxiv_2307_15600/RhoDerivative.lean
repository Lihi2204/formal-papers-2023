module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.Extrema

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fractional-Part Parameterization $\rho(t)$, Continuity, and Derivative Factorization

Formalizes the first half of Section 4.5 (*Minimising $\rho(c)$*) of Mike Day, *Generalising the
Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`): the fractional-part index functions
$r_\alpha(t)$ and $r_\gamma(t)$, expanded ratio $\rho(t)$, continuity on $[0, 1]$ and endpoint
periodicity $\rho(1) = \rho(0)$, the positive prefactor $K(t)$ and piecewise-linear sign factor
$\sigma(t)$, strict monotonicity and endpoint signs of $\sigma(t)$, and the right-derivative and
two-sided derivative formulas $\rho'_+(t) = K(t) \sigma(t)$.

## Main declarations

- `Papers.arxiv_2307_15600.rAlphaOfT`, `Papers.arxiv_2307_15600.rGammaOfT`,
  `Papers.arxiv_2307_15600.t0_min_mem_Ioo`, `Papers.arxiv_2307_15600.rAlphaOfT_mono`,
  `Papers.arxiv_2307_15600.rGammaOfT_anti`: fractional-part switching indices and monotonicity.
- `Papers.arxiv_2307_15600.rhoOfT`, `Papers.arxiv_2307_15600.rhoOfT_eq_div_zetaHat_pow`,
  `Papers.arxiv_2307_15600.rhoOfT_one_eq_zero`,
  `Papers.arxiv_2307_15600.continuousOn_rhoOfT`: expanded aspect ratio $\rho(t)$, periodicity at
  $t \in \{0, 1\}$, and continuity across the switching thresholds.
- `Papers.arxiv_2307_15600.rhoDerivFactor`, `Papers.arxiv_2307_15600.sigma`,
  `Papers.arxiv_2307_15600.rhoDerivFactor_pos`, `Papers.arxiv_2307_15600.strictMono_sigma`,
  `Papers.arxiv_2307_15600.sigma_zero_neg`, `Papers.arxiv_2307_15600.sigma_one_pos`,
  `Papers.arxiv_2307_15600.hasDerivWithinAt_rhoOfT_Ici`,
  `Papers.arxiv_2307_15600.hasDerivAt_rhoOfT`: sign factor $\sigma(t)$ and derivative
  factorization $\rho'_+(t) = K(t) \sigma(t)$.

## Source correspondence

- Section 4.5 (`minimising_rho.tex`, Eqs. `\eqref{eq:rho-expanded}`, `\eqref{eq:sigma}`):
  `rAlphaOfT`, `rGammaOfT`, `rhoOfT`, `rhoOfT_eq_div_zetaHat_pow`, `rhoOfT_one_eq_zero`,
  `continuousOn_rhoOfT`, `rhoDerivFactor`, `sigma`, `sigma_eq_sub`, `rhoDerivFactor_pos`,
  `strictMono_sigma`, `sigma_zero`, `sigma_zero_neg`, `sigma_one`, `sigma_one_pos`,
  `hasDerivWithinAt_rhoOfT_Ici`, `hasDerivAt_rhoOfT`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

open Filter Topology

@[expose] public section

/-! ### Fractional-Part Ratio $\rho(t)$, Continuity, and $\sigma(t)$ Derivative Factorization -/

/-- The minimizing residue index as a function of $t \in \mathbb{R}$: $0$ if $t < t_0(\alpha)$ and
$\alpha - 1$ otherwise. -/
noncomputable def rAlphaOfT (a b : ℕ) (t : ℝ) : ℕ :=
  if t < t0 (min a b : ℝ) then 0 else min a b - 1

/-- The maximizing residue index as a function of $t \in \mathbb{R}$: $\bar{r}(\gamma)$ if
$t < t_1(\gamma)$ and $\bar{r}(\gamma) - 1$ otherwise. -/
noncomputable def rGammaOfT (a b : ℕ) (t : ℝ) : ℕ :=
  if t < t1 (a + b) then rBar (a + b) else rBar (a + b) - 1

/-- Definitional unfolding of `rAlphaOfT`. -/
theorem rAlphaOfT_def (a b : ℕ) (t : ℝ) :
    rAlphaOfT a b t = if t < t0 (min a b : ℝ) then 0 else min a b - 1 := rfl

/-- Definitional unfolding of `rGammaOfT`. -/
theorem rGammaOfT_def (a b : ℕ) (t : ℝ) :
    rGammaOfT a b t = if t < t1 (a + b) then rBar (a + b) else rBar (a + b) - 1 := rfl

/-- At $t = \{c\}$, `rAlphaOfT a b` agrees with `rAlpha a b c`. -/
@[simp, grind =]
theorem rAlphaOfT_fract (a b : ℕ) (c : ℝ) : rAlphaOfT a b (Int.fract c) = rAlpha a b c := rfl

/-- At $t = \{c\}$, `rGammaOfT a b` agrees with `rGamma a b c`. -/
@[simp, grind =]
theorem rGammaOfT_fract (a b : ℕ) (c : ℝ) : rGammaOfT a b (Int.fract c) = rGamma a b c := rfl

/-- For $a, b > 0$, the threshold $t_0(\min(a, b))$ lies strictly inside $(0, 1)$. -/
theorem t0_min_mem_Ioo {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    t0 (min a b : ℝ) ∈ Set.Ioo 0 1 := by
  have hmin_ge1 : 1 ≤ min a b := lt_min ha hb
  rcases eq_or_lt_of_le hmin_ge1 with h1 | h2
  · have hcast : (min (a : ℝ) (b : ℝ)) = 1 := by rw [← Nat.cast_min, ← h1, Nat.cast_one]
    rw [hcast, t0_one, ← lambdaConst_def]
    obtain ⟨hl1, hl2⟩ := lambdaConst_bounds
    exact ⟨by linarith, by linarith⟩
  · rw [← Nat.cast_min]
    exact t0_mem_Ioo (by exact_mod_cast h2)

/-- At $t = 0$, $r_\alpha(0) = 0$ for $a, b > 0$. -/
@[simp, grind =]
theorem rAlphaOfT_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : rAlphaOfT a b 0 = 0 := by
  rw [rAlphaOfT_def, ite_eq_left_iff.mpr fun h ↦ absurd (t0_min_mem_Ioo ha hb).1 h]

/-- At $t = 1$, $r_\alpha(1) = \min(a, b) - 1$ for $a, b > 0$. -/
@[simp, grind =]
theorem rAlphaOfT_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : rAlphaOfT a b 1 = min a b - 1 := by
  rw [rAlphaOfT_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (t0_min_mem_Ioo ha hb).2.le)]

/-- At $t = 0$, $r_\gamma(0) = \bar{r}(a + b)$ for $a, b > 0$. -/
@[simp, grind =]
theorem rGammaOfT_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : rGammaOfT a b 0 = rBar (a + b) := by
  rw [rGammaOfT_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (t1_mem_Ioo (by omega : 2 ≤ a + b)).1 h]

/-- At $t = 1$, $r_\gamma(1) = \bar{r}(a + b) - 1$ for $a, b > 0$. -/
@[simp, grind =]
theorem rGammaOfT_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rGammaOfT a b 1 = rBar (a + b) - 1 := by
  rw [rGammaOfT_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (t1_mem_Ioo (by omega : 2 ≤ a + b)).2.le)]

/-- `rAlphaOfT a b` is weakly increasing in $t$. -/
theorem rAlphaOfT_mono (a b : ℕ) : Monotone (rAlphaOfT a b) := by
  intro t₁ t₂ h12
  rw [rAlphaOfT_def, rAlphaOfT_def]
  by_cases h1 : t₁ < t0 (min a b : ℝ) <;> by_cases h2 : t₂ < t0 (min a b : ℝ)
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (lt_of_le_of_lt h12 h2) h1
  · simp [h1, h2]

/-- `rGammaOfT a b` is weakly decreasing in $t$. -/
theorem rGammaOfT_anti (a b : ℕ) : Antitone (rGammaOfT a b) := by
  intro t₁ t₂ h12
  rw [rGammaOfT_def, rGammaOfT_def]
  by_cases h1 : t₁ < t1 (a + b) <;> by_cases h2 : t₂ < t1 (a + b)
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (lt_of_le_of_lt h12 h2) h1
  · simp [h1, h2]

/-- The expanded aspect ratio $\rho(t)$ as a function of the fractional part $t \in [0, 1]$. -/
noncomputable def rhoOfT (a b : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(rGammaOfT a b t : ℤ)) *
      (1 + ((rGammaOfT a b t : ℝ) + t) / ((a + b : ℕ) : ℝ)) ^ (a + b) /
    ((2 : ℝ) ^ (-(rAlphaOfT a b t : ℤ)) *
      (1 + ((rAlphaOfT a b t : ℝ) + t) / ((min a b : ℕ) : ℝ)) ^ (min a b))

/-- Definitional unfolding of `rhoOfT`. -/
theorem rhoOfT_def (a b : ℕ) (t : ℝ) :
    rhoOfT a b t =
      (2 : ℝ) ^ (-(rGammaOfT a b t : ℤ)) *
          (1 + ((rGammaOfT a b t : ℝ) + t) / ((a + b : ℕ) : ℝ)) ^ (a + b) /
        ((2 : ℝ) ^ (-(rAlphaOfT a b t : ℤ)) *
          (1 + ((rAlphaOfT a b t : ℝ) + t) / ((min a b : ℕ) : ℝ)) ^ (min a b)) := rfl

private lemma zetaHat_pow_eq (r : ℕ) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    (zetaHat r k t) ^ k = (2 : ℝ) ^ (-(r : ℤ)) * (1 + ((r : ℝ) + t) / (k : ℝ)) ^ k := by
  rw [zetaHat_def, mul_pow]
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))) k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -((r : ℝ) / (k : ℝ)) * (k : ℝ) = -(r : ℝ) := by field_simp [hk_ne]
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    ← zpow_natCast (2 : ℝ) r, ← zpow_neg]

/-- Expression of `rhoOfT a b t` as the ratio of powers of `zetaHat`. -/
theorem rhoOfT_eq_div_zetaHat_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    rhoOfT a b t =
      (zetaHat (rGammaOfT a b t) (a + b) t) ^ (a + b) /
        (zetaHat (rAlphaOfT a b t) (min a b) t) ^ (min a b) := by
  rw [rhoOfT_def, zetaHat_pow_eq _ (add_pos ha hb) t, zetaHat_pow_eq _ (lt_min ha hb) t]

/-- Endpoint periodicity $\rho(1) = \rho(0)$ for $a, b > 0$. -/
theorem rhoOfT_one_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rhoOfT a b 1 = rhoOfT a b 0 := by
  have hγ_pos : 0 < a + b := add_pos ha hb
  have hα_pos : 0 < min a b := lt_min ha hb
  have hrBar_ge1 : 1 ≤ rBar (a + b) := (rBar_bounds (by omega : 2 ≤ a + b)).1
  have hpow2 : ∀ {k : ℕ}, 0 < k → ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = 2 := fun {k} hk ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  rw [rhoOfT_eq_div_zetaHat_pow ha hb 1, rhoOfT_eq_div_zetaHat_pow ha hb 0,
    rGammaOfT_one ha hb, rAlphaOfT_one ha hb, rGammaOfT_zero ha hb, rAlphaOfT_zero ha hb,
    zetaHat_one hγ_pos, zetaHat_one hα_pos, zetaHat_zero, zetaHat_zero, mul_pow, mul_pow,
    hpow2 hγ_pos, hpow2 hα_pos, Nat.sub_add_cancel hrBar_ge1, Nat.sub_add_cancel hα_pos,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [div_self (Nat.cast_ne_zero.mpr hα_pos.ne'), eta_one, Nat.cast_zero, zero_div, eta_zero]

private lemma continuous_ite_lt {c : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (heq : f c = g c) : Continuous (fun t : ℝ ↦ if t < c then f t else g t) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · refine (hf.continuousAt).congr ?_
    filter_upwards [eventually_lt_nhds hlt] with s hs
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
  · rw [ContinuousAt, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl t), ← nhdsLT_sup_nhdsGE t]
    refine Tendsto.sup ?_ ?_
    · have hft : Tendsto f (𝓝[Set.Iio t] t) (𝓝 (g t)) :=
        heq ▸ (hf.continuousWithinAt (s := Set.Iio t)).tendsto
      refine hft.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hs h).symm
    · refine (hg.continuousWithinAt (s := Set.Ici t)).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hs)).symm
  · refine (hg.continuousAt).congr ?_
    filter_upwards [eventually_gt_nhds hgt] with s hs
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hs.le)).symm

private lemma continuous_zetaHat (r k : ℕ) : Continuous (zetaHat r k) := by
  have heq : zetaHat r k = fun t : ℝ ↦
      (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) * (1 + ((r : ℝ) + t) / (k : ℝ)) := by
    ext t; exact zetaHat_def r k t
  rw [heq]; fun_prop

/-- Continuity of `rhoOfT a b` on $[0, 1]$ for all $a, b > 0$. -/
theorem continuousOn_rhoOfT {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (rhoOfT a b) (Set.Icc 0 1) := by
  have hγ2 : 2 ≤ a + b := by omega
  have hα_ge1 : 1 ≤ min a b := lt_min ha hb
  have hα_pos : 0 < min a b := lt_min ha hb
  have hnum : Continuous (fun t : ℝ ↦ (zetaHat (rGammaOfT a b t) (a + b) t) ^ (a + b)) := by
    have hfun : (fun t : ℝ ↦ (zetaHat (rGammaOfT a b t) (a + b) t) ^ (a + b)) =
        fun t : ℝ ↦ if t < t1 (a + b) then (zetaHat (rBar (a + b)) (a + b) t) ^ (a + b)
          else (zetaHat (rBar (a + b) - 1) (a + b) t) ^ (a + b) := by
      ext t; rw [rGammaOfT_def]; split_ifs <;> rfl
    rw [hfun]
    exact continuous_ite_lt ((continuous_zetaHat _ _).pow _) ((continuous_zetaHat _ _).pow _)
      (congrArg (· ^ (a + b)) (zetaHat_rBar_eq_at_t1 hγ2).symm)
  have hden : Continuous (fun t : ℝ ↦ (zetaHat (rAlphaOfT a b t) (min a b) t) ^ (min a b)) := by
    rcases eq_or_lt_of_le hα_ge1 with h1 | h2
    · have hfun : (fun t : ℝ ↦ (zetaHat (rAlphaOfT a b t) (min a b) t) ^ (min a b)) =
          fun t : ℝ ↦ (zetaHat 0 (min a b) t) ^ (min a b) := by
        ext t; rw [rAlphaOfT_def, ← h1]; simp
      rw [hfun]; exact (continuous_zetaHat _ _).pow _
    · have hfun : (fun t : ℝ ↦ (zetaHat (rAlphaOfT a b t) (min a b) t) ^ (min a b)) =
          fun t : ℝ ↦ if t < t0 (min a b : ℝ) then (zetaHat 0 (min a b) t) ^ (min a b)
            else (zetaHat (min a b - 1) (min a b) t) ^ (min a b) := by
        ext t; rw [rAlphaOfT_def]; split_ifs <;> rfl
      rw [hfun]
      have heq := zetaHat_zero_eq_pred_at_t0 h2
      rw [Nat.cast_min] at heq
      exact continuous_ite_lt ((continuous_zetaHat _ _).pow _) ((continuous_zetaHat _ _).pow _)
        (congrArg (· ^ (min a b)) heq)
  exact ((hnum.continuousOn (s := Set.Icc 0 1)).div (hden.continuousOn (s := Set.Icc 0 1))
    fun t ht ↦ (pow_pos (zetaHat_pos hα_pos ht.1) _).ne').congr
    fun t _ ↦ rhoOfT_eq_div_zetaHat_pow ha hb t

/-- The positive prefactor $K(t)$ in the right derivative $\rho'_+(t) = K(t) \sigma(t)$. -/
noncomputable def rhoDerivFactor (a b : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(rGammaOfT a b t : ℤ)) *
      (1 + ((rGammaOfT a b t : ℝ) + t) / ((a + b : ℕ) : ℝ)) ^ (a + b - 1) /
    ((2 : ℝ) ^ (-(rAlphaOfT a b t : ℤ)) * ((min a b : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) *
      (1 + ((rAlphaOfT a b t : ℝ) + t) / ((min a b : ℕ) : ℝ)) ^ (min a b + 1))

/-- Definitional unfolding of `rhoDerivFactor`. -/
theorem rhoDerivFactor_def (a b : ℕ) (t : ℝ) :
    rhoDerivFactor a b t =
      (2 : ℝ) ^ (-(rGammaOfT a b t : ℤ)) *
          (1 + ((rGammaOfT a b t : ℝ) + t) / ((a + b : ℕ) : ℝ)) ^ (a + b - 1) /
        ((2 : ℝ) ^ (-(rAlphaOfT a b t : ℤ)) * ((min a b : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) *
          (1 + ((rAlphaOfT a b t : ℝ) + t) / ((min a b : ℕ) : ℝ)) ^ (min a b + 1)) := rfl

/-- The piecewise-linear sign factor $\sigma(t) = \beta t + \gamma r_\alpha(t) - \alpha r_\gamma(t)$
governing the sign of $\rho'_+(t)$. -/
noncomputable def sigma (a b : ℕ) (t : ℝ) : ℝ :=
  ((max a b : ℕ) : ℝ) * t + ((a + b : ℕ) : ℝ) * (rAlphaOfT a b t : ℝ) -
    ((min a b : ℕ) : ℝ) * (rGammaOfT a b t : ℝ)

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (a b : ℕ) (t : ℝ) :
    sigma a b t =
      ((max a b : ℕ) : ℝ) * t + ((a + b : ℕ) : ℝ) * (rAlphaOfT a b t : ℝ) -
        ((min a b : ℕ) : ℝ) * (rGammaOfT a b t : ℝ) := rfl

/-- Equivalent form $\sigma(t) = \gamma (r_\alpha(t) + t) - \alpha (r_\gamma(t) + t)$. -/
theorem sigma_eq_sub (a b : ℕ) (t : ℝ) :
    sigma a b t =
      ((a + b : ℕ) : ℝ) * ((rAlphaOfT a b t : ℝ) + t) -
        ((min a b : ℕ) : ℝ) * ((rGammaOfT a b t : ℝ) + t) := by
  have hsum : ((min a b : ℕ) : ℝ) + ((max a b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) := by
    exact_mod_cast min_add_max a b
  rw [sigma_def, show ((max a b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) - ((min a b : ℕ) : ℝ) by linarith]
  ring

/-- For $a, b > 0$ and $t \ge 0$, the derivative prefactor `rhoDerivFactor a b t` is strictly
positive. -/
theorem rhoDerivFactor_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    0 < rhoDerivFactor a b t := by
  rw [rhoDerivFactor_def]
  have hα_pos : (0 : ℝ) < (min a b : ℕ) := Nat.cast_pos.mpr (lt_min ha hb)
  have hγ_pos : (0 : ℝ) < (a + b : ℕ) := Nat.cast_pos.mpr (add_pos ha hb)
  have h1 : (0 : ℝ) < 1 + ((rGammaOfT a b t : ℝ) + t) / ((a + b : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((rGammaOfT a b t : ℝ) + t) / ((a + b : ℕ) : ℝ) := by positivity
    linarith
  have h2 : (0 : ℝ) < 1 + ((rAlphaOfT a b t : ℝ) + t) / ((min a b : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((rAlphaOfT a b t : ℝ) + t) / ((min a b : ℕ) : ℝ) := by positivity
    linarith
  positivity

/-- For $a > 0$ and any $b \in \mathbb{N}$, `sigma a b` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_sigma {a b : ℕ} (ha : 0 < a) : StrictMono (sigma a b) := by
  intro t₁ t₂ h12
  rw [sigma_def, sigma_def]
  have hβ_pos : (0 : ℝ) < (max a b : ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le ha (le_max_left a b))
  have hrα := (Nat.cast_le (α := ℝ)).mpr (rAlphaOfT_mono a b h12.le)
  have hrγ := (Nat.cast_le (α := ℝ)).mpr (rGammaOfT_anti a b h12.le)
  nlinarith [mul_lt_mul_of_pos_left h12 hβ_pos,
    mul_le_mul_of_nonneg_left hrα (Nat.cast_nonneg (a + b)),
    mul_le_mul_of_nonneg_left hrγ (Nat.cast_nonneg (min a b))]

/-- Evaluation $\sigma(0) = -\alpha \bar{r}(\gamma)$ for $a, b > 0$. -/
theorem sigma_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sigma a b 0 = -((min a b : ℕ) : ℝ) * (rBar (a + b) : ℝ) := by
  rw [sigma_def, rAlphaOfT_zero ha hb, rGammaOfT_zero ha hb]; simp

/-- At $t = 0$, $\sigma(0) < 0$ for all $a, b > 0$. -/
theorem sigma_zero_neg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : sigma a b 0 < 0 := by
  rw [sigma_zero ha hb]
  have hα_pos : (0 : ℝ) < (min a b : ℕ) := Nat.cast_pos.mpr (lt_min ha hb)
  have hr_pos : (0 : ℝ) < (rBar (a + b) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (rBar_bounds (by omega : 2 ≤ a + b)).1)
  nlinarith

/-- Evaluation $\sigma(1) = \alpha (\gamma - \bar{r}(\gamma))$ for $a, b > 0$. -/
theorem sigma_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sigma a b 1 = ((min a b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - (rBar (a + b) : ℝ)) := by
  have hα_ge1 : 1 ≤ min a b := lt_min ha hb
  have hr_ge1 : 1 ≤ rBar (a + b) := (rBar_bounds (by omega : 2 ≤ a + b)).1
  have hsum : ((min a b : ℕ) : ℝ) + ((max a b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) := by
    exact_mod_cast min_add_max a b
  have hβ_eq : ((max a b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) - ((min a b : ℕ) : ℝ) := by linarith
  rw [sigma_def, rAlphaOfT_one ha hb, rGammaOfT_one ha hb, Nat.cast_sub hα_ge1,
    Nat.cast_sub hr_ge1, hβ_eq]
  push_cast; ring

/-- At $t = 1$, $\sigma(1) > 0$ for all $a, b > 0$. -/
theorem sigma_one_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < sigma a b 1 := by
  rw [sigma_one ha hb]
  have hr_lt : rBar (a + b) < a + b := by have := (rBar_bounds (by omega : 2 ≤ a + b)).2; omega
  exact mul_pos (Nat.cast_pos.mpr (lt_min ha hb)) (sub_pos.mpr (by exact_mod_cast hr_lt))

private lemma hasDerivAt_rho_branch {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (rα rγ : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt
      (fun s : ℝ ↦
        (2 : ℝ) ^ (-(rγ : ℤ)) * (1 + ((rγ : ℝ) + s) / ((a + b : ℕ) : ℝ)) ^ (a + b) /
          ((2 : ℝ) ^ (-(rα : ℤ)) * (1 + ((rα : ℝ) + s) / ((min a b : ℕ) : ℝ)) ^ (min a b)))
      ((2 : ℝ) ^ (-(rγ : ℤ)) * (1 + ((rγ : ℝ) + t) / ((a + b : ℕ) : ℝ)) ^ (a + b - 1) /
          ((2 : ℝ) ^ (-(rα : ℤ)) * ((min a b : ℕ) : ℝ) * ((a + b : ℕ) : ℝ) *
            (1 + ((rα : ℝ) + t) / ((min a b : ℕ) : ℝ)) ^ (min a b + 1)) *
        (((a + b : ℕ) : ℝ) * ((rα : ℝ) + t) - ((min a b : ℕ) : ℝ) * ((rγ : ℝ) + t))) t := by
  set α : ℕ := min a b
  set γ : ℕ := a + b
  have hα_pos : 0 < α := lt_min ha hb
  have hγ_pos : 0 < γ := add_pos ha hb
  have hα_r : (0 : ℝ) < α := Nat.cast_pos.mpr hα_pos
  have hγ_r : (0 : ℝ) < γ := Nat.cast_pos.mpr hγ_pos
  set u : ℝ := 1 + ((rγ : ℝ) + t) / (γ : ℝ)
  set v : ℝ := 1 + ((rα : ℝ) + t) / (α : ℝ)
  have hu_pos : 0 < u := by
    have : (0 : ℝ) ≤ ((rγ : ℝ) + t) / (γ : ℝ) := by positivity
    dsimp only [u]; linarith
  have hv_pos : 0 < v := by
    have : (0 : ℝ) ≤ ((rα : ℝ) + t) / (α : ℝ) := by positivity
    dsimp only [v]; linarith
  have hd_u : HasDerivAt (fun s : ℝ ↦ 1 + ((rγ : ℝ) + s) / (γ : ℝ)) (1 / (γ : ℝ)) t := by
    simpa using (((hasDerivAt_id t).const_add (rγ : ℝ)).div_const (γ : ℝ)).const_add 1
  have hd_v : HasDerivAt (fun s : ℝ ↦ 1 + ((rα : ℝ) + s) / (α : ℝ)) (1 / (α : ℝ)) t := by
    simpa using (((hasDerivAt_id t).const_add (rα : ℝ)).div_const (α : ℝ)).const_add 1
  have hd_num : HasDerivAt
      (fun s : ℝ ↦ (2 : ℝ) ^ (-(rγ : ℤ)) * (1 + ((rγ : ℝ) + s) / (γ : ℝ)) ^ γ)
      ((2 : ℝ) ^ (-(rγ : ℤ)) * ((γ : ℝ) * u ^ (γ - 1) * (1 / (γ : ℝ)))) t :=
    (hd_u.pow γ).const_mul _
  have hd_den : HasDerivAt
      (fun s : ℝ ↦ (2 : ℝ) ^ (-(rα : ℤ)) * (1 + ((rα : ℝ) + s) / (α : ℝ)) ^ α)
      ((2 : ℝ) ^ (-(rα : ℤ)) * ((α : ℝ) * v ^ (α - 1) * (1 / (α : ℝ)))) t :=
    (hd_v.pow α).const_mul _
  refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
  have hu_pow : u ^ γ = u ^ (γ - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hγ_pos]
  have hv_pow : v ^ α = v ^ (α - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel hα_pos]
  have hv_pow1 : v ^ (α + 1) = v ^ α * v := pow_succ v α
  have h2α_ne : (2 : ℝ) ^ (-(rα : ℤ)) ≠ 0 := by positivity
  have hdiff : v - u = ((γ : ℝ) * ((rα : ℝ) + t) - (α : ℝ) * ((rγ : ℝ) + t)) /
      ((α : ℝ) * (γ : ℝ)) := by dsimp only [u, v]; field_simp [hα_r.ne', hγ_r.ne']; ring
  rw [show (γ : ℝ) * u ^ (γ - 1) * (1 / (γ : ℝ)) = u ^ (γ - 1) by field_simp [hγ_r.ne'],
    show (α : ℝ) * v ^ (α - 1) * (1 / (α : ℝ)) = v ^ (α - 1) by field_simp [hα_r.ne'],
    hu_pow, hv_pow1]
  have hcalc : ((2 : ℝ) ^ (-(rγ : ℤ)) * u ^ (γ - 1) * ((2 : ℝ) ^ (-(rα : ℤ)) * v ^ α) -
      (2 : ℝ) ^ (-(rγ : ℤ)) * (u ^ (γ - 1) * u) * ((2 : ℝ) ^ (-(rα : ℤ)) * v ^ (α - 1))) /
      ((2 : ℝ) ^ (-(rα : ℤ)) * v ^ α) ^ 2 =
      (2 : ℝ) ^ (-(rγ : ℤ)) * u ^ (γ - 1) / ((2 : ℝ) ^ (-(rα : ℤ)) * (v ^ α * v)) * (v - u) := by
    rw [hv_pow]; field_simp [h2α_ne, hv_pos.ne']
  rw [hcalc, hdiff]
  field_simp [h2α_ne, hα_r.ne', hγ_r.ne', hv_pos.ne']

/-- Right-derivative formula $\rho'_+(t) = K(t) \sigma(t)$ at every $t \ge 0$ for $a, b > 0$. -/
theorem hasDerivWithinAt_rhoOfT_Ici {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (rhoOfT a b) (rhoDerivFactor a b t * sigma a b t) (Set.Ici t) t := by
  have hd := (hasDerivAt_rho_branch ha hb (rAlphaOfT a b t) (rGammaOfT a b t) ht).hasDerivWithinAt
    (s := Set.Ici t)
  rw [← sigma_eq_sub a b t, ← rhoDerivFactor_def a b t] at hd
  refine hd.congr_of_eventuallyEq ?_ (rhoOfT_def a b t)
  have hconst : ∀ c : ℝ, ∀ᶠ s in 𝓝[≥] t, (s < c) ↔ (t < c) := fun c ↦ by
    by_cases htc : t < c
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds htc)] with s hs
      exact iff_of_true hs htc
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_false (not_lt_of_ge ((not_lt.mp htc).trans hs)) htc
  filter_upwards [hconst (t0 (min a b : ℝ)), hconst (t1 (a + b))] with s hsα hsγ
  have hrα : rAlphaOfT a b s = rAlphaOfT a b t := by
    rw [rAlphaOfT_def, rAlphaOfT_def]; simp only [hsα]
  have hrγ : rGammaOfT a b s = rGammaOfT a b t := by
    rw [rGammaOfT_def, rGammaOfT_def]; simp only [hsγ]
  rw [rhoOfT_def, hrα, hrγ]

/-- Full two-sided derivative formula $\rho'(t) = K(t) \sigma(t)$ at every $t \ge 0$ away from the
switching thresholds $t_0(\alpha)$ and $t_1(\gamma)$. -/
theorem hasDerivAt_rhoOfT {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    (ht0 : t ≠ t0 (min a b : ℝ)) (ht1 : t ≠ t1 (a + b)) :
    HasDerivAt (rhoOfT a b) (rhoDerivFactor a b t * sigma a b t) t := by
  have hd := hasDerivAt_rho_branch ha hb (rAlphaOfT a b t) (rGammaOfT a b t) ht
  rw [← sigma_eq_sub a b t, ← rhoDerivFactor_def a b t] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hconst : ∀ c : ℝ, t ≠ c → ∀ᶠ s in 𝓝 t, (s < c) ↔ (t < c) := fun c hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [eventually_lt_nhds hlt] with s hs; exact iff_of_true hs hlt
    · filter_upwards [eventually_gt_nhds hgt] with s hs
      exact iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge hgt.le)
  filter_upwards [hconst _ ht0, hconst _ ht1] with s hsα hsγ
  have hrα : rAlphaOfT a b s = rAlphaOfT a b t := by
    rw [rAlphaOfT_def, rAlphaOfT_def]; simp only [hsα]
  have hrγ : rGammaOfT a b s = rGammaOfT a b t := by
    rw [rGammaOfT_def, rGammaOfT_def]; simp only [hsγ]
  rw [rhoOfT_def, hrα, hrγ]

end

end Papers.arxiv_2307_15600
