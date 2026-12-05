module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Luís Peixoto Considera, Simon
   Thalabard, "Spontaneous stochasticity in the presence of intermittency", arXiv:2305.09839
   (v1), https://arxiv.org/abs/2305.09839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Log-Normal Multifractal Scaling and Effective Kolmogorov Roughness

This module formalizes the log-normal multifractal structure function exponents and the
effective Kolmogorov Hölder roughness of one-dimensional intermittent Kraichnan flows.

## Main declarations

- `Papers.arxiv_2305_09839.structureExponent`: quadratic structure-function scaling exponent
  $\zeta(p) = p(\xi / 2 + \gamma^2) - \gamma^2 p^2 / 2$.
- `Papers.arxiv_2305_09839.structureExponent_two`: invariance $\zeta(2) = \xi$ independent of
  the intermittency parameter $\gamma$.
- `Papers.arxiv_2305_09839.structureExponent_le_peak` and
  `Papers.arxiv_2305_09839.structureExponent_peak_attained`: exact quadratic upper bound and
  maximizer for $\zeta(p)$ when $\gamma \neq 0$.
- `Papers.arxiv_2305_09839.kolmogorovRoughnessQuotient`,
  `Papers.arxiv_2305_09839.kolmogorovRoughness`, and
  `Papers.arxiv_2305_09839.kolmogorovOptimizer`: the Kolmogorov continuity quotient
  $2(\zeta(p) - 1)/p$, its supremum $\xi_K$ over $p > 0$, and the maximizer
  $p_K = \sqrt{2}/|\gamma|$.
- `Papers.arxiv_2305_09839.kolmogorovRoughness_zero_intermittency`: recovery of the monofractal
  roughness $\xi_K(\xi, 0) = \xi$.
- `Papers.arxiv_2305_09839.kolmogorovRoughness_eq`,
  `Papers.arxiv_2305_09839.kolmogorovRoughness_le`, and
  `Papers.arxiv_2305_09839.kolmogorovRoughness_lt`: closed form
  $\xi_K(\xi, \gamma) = \xi + 2\gamma^2 - 2\sqrt{2}|\gamma|$ and strict roughness enhancement
  $\xi_K < \xi$ for $0 < |\gamma| < \sqrt{2}$.
- `Papers.arxiv_2305_09839.kolmogorovRoughness_strictAntiOn` and
  `Papers.arxiv_2305_09839.kolmogorovRoughness_pos_iff_of_Ioc`: strict monotonicity of
  $\gamma \mapsto \xi_K(\xi, \gamma)$ on $[0, \sqrt{2}/2]$ and the exact positivity threshold
  $\gamma < (\sqrt{2} - \sqrt{2 - 2\xi})/2$ for $0 < \xi \le 1$.

## Source correspondence

Formalizes Section "1D multifractal Kraichnan flows" (`eq:expo`, line 196) and Section
"Two wrong intuitions on multi-scaling & spontaneous stochasticity" (`eq:effectiveroughness`,
lines 203–204, and `fig:1` panel (d)) of `main.tex`
(`arXiv:2305.09839v1`), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09839

/-! ### Log-normal structure function exponents -/

/-- Log-normal multifractal structure function exponent
$\zeta(\xi, \gamma, p) = p(\xi / 2 + \gamma^2) - \gamma^2 p^2 / 2$ for Hurst parameter $\xi$,
intermittency parameter $\gamma$, and moment order $p$. -/
noncomputable def structureExponent (ξ γ p : ℝ) : ℝ :=
  p * (ξ / 2 + γ ^ 2) - γ ^ 2 * p ^ 2 / 2

/-- Definitional unfolding of `structureExponent`. -/
theorem structureExponent_def (ξ γ p : ℝ) :
    structureExponent ξ γ p = p * (ξ / 2 + γ ^ 2) - γ ^ 2 * p ^ 2 / 2 := by
  rfl

/-- At moment order $p = 0$, the structure function exponent vanishes. -/
@[simp]
theorem structureExponent_zero_right (ξ γ : ℝ) : structureExponent ξ γ 0 = 0 := by
  simp [structureExponent_def]

/-- In the monofractal limit $\gamma = 0$, the structure function exponent reduces to the
linear scaling $p \xi / 2$. -/
@[simp]
theorem structureExponent_zero_intermittency (ξ p : ℝ) : structureExponent ξ 0 p = p * ξ / 2 := by
  simp [structureExponent_def]
  ring

/-- The second-order structure function exponent equals $\xi$ independently of $\gamma$. -/
@[simp]
theorem structureExponent_two (ξ γ : ℝ) : structureExponent ξ γ 2 = ξ := by
  simp [structureExponent_def]
  ring

/-- The structure function exponent is even in the intermittency parameter $\gamma$. -/
@[simp]
theorem structureExponent_neg (ξ γ p : ℝ) :
    structureExponent ξ (-γ) p = structureExponent ξ γ p := by
  simp [structureExponent_def]

/-- For nonzero intermittency $\gamma \neq 0$, the quadratic exponent $\zeta(\xi, \gamma, p)$ is
bounded above by $(\xi + 2\gamma^2)^2 / (8\gamma^2)$ for all $p \in \mathbb{R}$. -/
theorem structureExponent_le_peak {ξ γ : ℝ} (hγ : γ ≠ 0) (p : ℝ) :
    structureExponent ξ γ p ≤ (ξ + 2 * γ ^ 2) ^ 2 / (8 * γ ^ 2) := by
  rw [structureExponent_def, sub_le_iff_le_add]
  have hden : 0 < 8 * γ ^ 2 := by positivity
  rw [← sub_nonneg]
  have hdiff :
      (ξ + 2 * γ ^ 2) ^ 2 / (8 * γ ^ 2) + γ ^ 2 * p ^ 2 / 2 - p * (ξ / 2 + γ ^ 2) =
        (2 * γ ^ 2 * p - (ξ + 2 * γ ^ 2)) ^ 2 / (8 * γ ^ 2) := by
    field_simp
    ring
  rw [hdiff]
  exact div_nonneg (sq_nonneg _) hden.le

/-- The peak value $(\xi + 2\gamma^2)^2 / (8\gamma^2)$ is attained at
$p = \xi / (2\gamma^2) + 1$. -/
theorem structureExponent_peak_attained {ξ γ : ℝ} (hγ : γ ≠ 0) :
    structureExponent ξ γ (ξ / (2 * γ ^ 2) + 1) = (ξ + 2 * γ ^ 2) ^ 2 / (8 * γ ^ 2) := by
  rw [structureExponent_def]
  field_simp
  ring

/-! ### Kolmogorov continuity quotient and effective roughness -/

/-- Kolmogorov continuity Hölder quotient $2(\zeta(\xi, \gamma, p) - 1) / p$ for moment order
$p > 0$. -/
noncomputable def kolmogorovRoughnessQuotient (ξ γ p : ℝ) : ℝ :=
  2 * (structureExponent ξ γ p - 1) / p

/-- Definitional unfolding of `kolmogorovRoughnessQuotient`. -/
theorem kolmogorovRoughnessQuotient_def (ξ γ p : ℝ) :
    kolmogorovRoughnessQuotient ξ γ p = 2 * (structureExponent ξ γ p - 1) / p := by
  rfl

/-- Effective Kolmogorov spatial roughness $\xi_K(\xi, \gamma) = 2 \sup_{p > 0} (\zeta(p) - 1) / p$
of a sample path of the multifractal field. -/
noncomputable def kolmogorovRoughness (ξ γ : ℝ) : ℝ :=
  sSup (Set.image (kolmogorovRoughnessQuotient ξ γ) (Set.Ioi 0))

/-- Definitional unfolding of `kolmogorovRoughness`. -/
theorem kolmogorovRoughness_def (ξ γ : ℝ) :
    kolmogorovRoughness ξ γ = sSup (Set.image (kolmogorovRoughnessQuotient ξ γ) (Set.Ioi 0)) := by
  rfl

/-- Optimal moment order $p_K(\gamma) = \sqrt{2} / |\gamma|$ maximizing the Kolmogorov continuity
quotient for $\gamma \neq 0$. -/
noncomputable def kolmogorovOptimizer (γ : ℝ) : ℝ :=
  Real.sqrt 2 / |γ|

/-- Definitional unfolding of `kolmogorovOptimizer`. -/
theorem kolmogorovOptimizer_def (γ : ℝ) : kolmogorovOptimizer γ = Real.sqrt 2 / |γ| := by
  rfl

/-- Simplification of `kolmogorovOptimizer` for strictly positive $\gamma$. -/
@[simp]
theorem kolmogorovOptimizer_of_pos {γ : ℝ} (hγ : 0 < γ) :
    kolmogorovOptimizer γ = Real.sqrt 2 / γ := by
  rw [kolmogorovOptimizer_def, abs_of_pos hγ]

/-- Even symmetry of `kolmogorovOptimizer` in $\gamma$. -/
@[simp]
theorem kolmogorovOptimizer_neg (γ : ℝ) : kolmogorovOptimizer (-γ) = kolmogorovOptimizer γ := by
  simp [kolmogorovOptimizer_def]

private lemma kolmogorovOptimizer_pos {γ : ℝ} (hγ : γ ≠ 0) : 0 < kolmogorovOptimizer γ := by
  rw [kolmogorovOptimizer_def]
  exact div_pos (Real.sqrt_pos.mpr two_pos) (abs_pos.mpr hγ)

private lemma two_mul_sqrt_two_mul_abs_le {γ p : ℝ} (hp : 0 < p) :
    2 * Real.sqrt 2 * |γ| ≤ γ ^ 2 * p + 2 / p := by
  have hsq : 0 ≤ (|γ| * p - Real.sqrt 2) ^ 2 := sq_nonneg _
  have hsq_exp :
      (|γ| * p - Real.sqrt 2) ^ 2 = γ ^ 2 * p ^ 2 - 2 * Real.sqrt 2 * |γ| * p + 2 := by
    calc
      (|γ| * p - Real.sqrt 2) ^ 2 =
          |γ| ^ 2 * p ^ 2 - 2 * Real.sqrt 2 * |γ| * p + Real.sqrt 2 ^ 2 := by ring
      _ = γ ^ 2 * p ^ 2 - 2 * Real.sqrt 2 * |γ| * p + 2 := by
        rw [sq_abs, Real.sq_sqrt zero_le_two]
  have hmul : 2 * Real.sqrt 2 * |γ| * p ≤ γ ^ 2 * p ^ 2 + 2 := by linarith
  have hp_ne : p ≠ 0 := hp.ne'
  calc
    2 * Real.sqrt 2 * |γ| = (2 * Real.sqrt 2 * |γ| * p) / p := by field_simp
    _ ≤ (γ ^ 2 * p ^ 2 + 2) / p := div_le_div_of_nonneg_right hmul hp.le
    _ = γ ^ 2 * p + 2 / p := by field_simp

/-- Simplification of the Kolmogorov continuity quotient for strictly positive $p > 0$. -/
theorem kolmogorovRoughnessQuotient_of_pos {ξ γ p : ℝ} (hp : 0 < p) :
    kolmogorovRoughnessQuotient ξ γ p = ξ + 2 * γ ^ 2 - (γ ^ 2 * p + 2 / p) := by
  rw [kolmogorovRoughnessQuotient_def, structureExponent_def]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp
  ring

/-- Sharp upper bound on the Kolmogorov continuity quotient for $\gamma \neq 0$ and $p > 0$. -/
theorem kolmogorovRoughnessQuotient_le_of_ne_zero {ξ γ p : ℝ} (_hγ : γ ≠ 0) (hp : 0 < p) :
    kolmogorovRoughnessQuotient ξ γ p ≤ ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * |γ| := by
  rw [kolmogorovRoughnessQuotient_of_pos hp]
  linarith [two_mul_sqrt_two_mul_abs_le (γ := γ) hp]

/-- For $\gamma \neq 0$ and $p > 0$, the Kolmogorov continuity quotient attains its upper bound
$\xi + 2\gamma^2 - 2\sqrt{2}|\gamma|$ if and only if $p = p_K(\gamma) = \sqrt{2}/|\gamma|$. -/
theorem kolmogorovRoughnessQuotient_eq_iff_eq_kolmogorovOptimizer {ξ γ p : ℝ}
    (hγ : γ ≠ 0) (hp : 0 < p) :
    kolmogorovRoughnessQuotient ξ γ p = ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * |γ| ↔
      p = kolmogorovOptimizer γ := by
  rw [kolmogorovRoughnessQuotient_of_pos hp, kolmogorovOptimizer_def]
  have hp_ne : p ≠ 0 := hp.ne'
  have habs_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  constructor
  · intro heq
    have hsum : γ ^ 2 * p + 2 / p = 2 * Real.sqrt 2 * |γ| := by linarith
    have hmul : γ ^ 2 * p ^ 2 + 2 = 2 * Real.sqrt 2 * |γ| * p := by
      calc
        γ ^ 2 * p ^ 2 + 2 = (γ ^ 2 * p + 2 / p) * p := by field_simp
        _ = 2 * Real.sqrt 2 * |γ| * p := by rw [hsum]
    have hsq : (|γ| * p - Real.sqrt 2) ^ 2 = 0 := by
      calc
        (|γ| * p - Real.sqrt 2) ^ 2 =
            |γ| ^ 2 * p ^ 2 - 2 * Real.sqrt 2 * |γ| * p + Real.sqrt 2 ^ 2 := by ring
        _ = γ ^ 2 * p ^ 2 - 2 * Real.sqrt 2 * |γ| * p + 2 := by
          rw [sq_abs, Real.sq_sqrt zero_le_two]
        _ = 0 := by linarith
    have hlin : |γ| * p = Real.sqrt 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (eq_div_iff_mul_eq habs_ne).mpr (by linarith)
  · intro hp_opt
    have hsum : γ ^ 2 * p + 2 / p = 2 * Real.sqrt 2 * |γ| := by
      rw [hp_opt]
      field_simp
      nlinarith [sq_abs γ, Real.sq_sqrt zero_le_two]
    linarith

/-- In the monofractal case $\gamma = 0$, the effective Kolmogorov roughness equals the Hurst
exponent $\xi$. -/
@[simp]
theorem kolmogorovRoughness_zero_intermittency (ξ : ℝ) : kolmogorovRoughness ξ 0 = ξ := by
  rw [kolmogorovRoughness_def]
  have hne : (Set.image (kolmogorovRoughnessQuotient ξ 0) (Set.Ioi 0)).Nonempty :=
    ⟨kolmogorovRoughnessQuotient ξ 0 1, 1, zero_lt_one, rfl⟩
  have hub : ∀ y ∈ Set.image (kolmogorovRoughnessQuotient ξ 0) (Set.Ioi 0), y ≤ ξ := by
    rintro _ ⟨p, hp, rfl⟩
    rw [kolmogorovRoughnessQuotient_of_pos hp]
    have hpos : 0 < 2 / p := div_pos two_pos hp
    linarith
  have hbdd : BddAbove (Set.image (kolmogorovRoughnessQuotient ξ 0) (Set.Ioi 0)) := ⟨ξ, hub⟩
  apply le_antisymm (csSup_le hne hub)
  by_contra hlt
  push Not at hlt
  set s := sSup (Set.image (kolmogorovRoughnessQuotient ξ 0) (Set.Ioi 0))
  have hξs : 0 < ξ - s := sub_pos.mpr hlt
  set p := 4 / (ξ - s)
  have hp : 0 < p := div_pos (by norm_num) hξs
  have hmem : kolmogorovRoughnessQuotient ξ 0 p ∈
      Set.image (kolmogorovRoughnessQuotient ξ 0) (Set.Ioi 0) :=
    ⟨p, hp, rfl⟩
  have hle : kolmogorovRoughnessQuotient ξ 0 p ≤ s := le_csSup hbdd hmem
  rw [kolmogorovRoughnessQuotient_of_pos hp] at hle
  have hval : 2 / p = (ξ - s) / 2 := by
    dsimp [p]
    field_simp
    ring
  linarith

/-- Exact formula for the effective Kolmogorov roughness for any $\gamma \neq 0$:
$\xi_K(\xi, \gamma) = \xi + 2\gamma^2 - 2\sqrt{2}|\gamma|$. -/
theorem kolmogorovRoughness_eq {ξ γ : ℝ} (hγ : γ ≠ 0) :
    kolmogorovRoughness ξ γ = ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * |γ| := by
  rw [kolmogorovRoughness_def]
  set pK := kolmogorovOptimizer γ
  have hpK : 0 < pK := kolmogorovOptimizer_pos hγ
  have hne : (Set.image (kolmogorovRoughnessQuotient ξ γ) (Set.Ioi 0)).Nonempty :=
    ⟨kolmogorovRoughnessQuotient ξ γ pK, pK, hpK, rfl⟩
  have hub : ∀ y ∈ Set.image (kolmogorovRoughnessQuotient ξ γ) (Set.Ioi 0),
      y ≤ ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * |γ| := by
    rintro _ ⟨p, hp, rfl⟩
    exact kolmogorovRoughnessQuotient_le_of_ne_zero hγ hp
  have hbdd : BddAbove (Set.image (kolmogorovRoughnessQuotient ξ γ) (Set.Ioi 0)) :=
    ⟨ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * |γ|, hub⟩
  apply le_antisymm (csSup_le hne hub)
  have hat : kolmogorovRoughnessQuotient ξ γ pK = ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * |γ| :=
    (kolmogorovRoughnessQuotient_eq_iff_eq_kolmogorovOptimizer hγ hpK).mpr rfl
  rw [← hat]
  exact le_csSup hbdd ⟨pK, hpK, rfl⟩

/-- Exact formula for the effective Kolmogorov roughness for strictly positive $\gamma > 0$. -/
theorem kolmogorovRoughness_of_pos {ξ γ : ℝ} (hγ : 0 < γ) :
    kolmogorovRoughness ξ γ = ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * γ := by
  rw [kolmogorovRoughness_eq hγ.ne', abs_of_pos hγ]

/-- Even symmetry of the effective Kolmogorov roughness in $\gamma$. -/
@[simp]
theorem kolmogorovRoughness_neg (ξ γ : ℝ) :
    kolmogorovRoughness ξ (-γ) = kolmogorovRoughness ξ γ := by
  by_cases hγ : γ = 0
  · subst hγ
    simp
  · rw [kolmogorovRoughness_eq (neg_ne_zero.mpr hγ), kolmogorovRoughness_eq hγ]
    simp

/-- For $|\gamma| \le \sqrt{2}$, the effective Kolmogorov roughness never exceeds the Hurst
exponent $\xi$. -/
theorem kolmogorovRoughness_le {ξ γ : ℝ} (hγ : |γ| ≤ Real.sqrt 2) :
    kolmogorovRoughness ξ γ ≤ ξ := by
  by_cases hγ₀ : γ = 0
  · subst hγ₀
    simp
  · rw [kolmogorovRoughness_eq hγ₀]
    have habs : 0 ≤ |γ| := abs_nonneg γ
    nlinarith [sq_abs γ]

/-- For $0 < |\gamma| < \sqrt{2}$, multifractality strictly reduces the effective Kolmogorov
roughness below the Hurst exponent: $\xi_K(\xi, \gamma) < \xi$. -/
theorem kolmogorovRoughness_lt {ξ γ : ℝ} (hγ₀ : γ ≠ 0) (hγ₁ : |γ| < Real.sqrt 2) :
    kolmogorovRoughness ξ γ < ξ := by
  rw [kolmogorovRoughness_eq hγ₀]
  have habs : 0 < |γ| := abs_pos.mpr hγ₀
  nlinarith [sq_abs γ]

/-- On the subcritical Gaussian multiplicative chaos interval $\gamma \in [0, \sqrt{2}/2]$,
the effective Kolmogorov roughness $\gamma \mapsto \xi_K(\xi, \gamma)$ is strictly decreasing. -/
theorem kolmogorovRoughness_strictAntiOn (ξ : ℝ) :
    StrictAntiOn (kolmogorovRoughness ξ) (Set.Icc 0 (Real.sqrt 2 / 2)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ h₁₂
  have hγ₂_pos : 0 < γ₂ := lt_of_le_of_lt hγ₁.1 h₁₂
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hγ₂_lt_sqrt : γ₂ < Real.sqrt 2 := by linarith [hγ₂.2]
  by_cases hγ₁₀ : γ₁ = 0
  · subst hγ₁₀
    rw [kolmogorovRoughness_zero_intermittency]
    apply kolmogorovRoughness_lt hγ₂_pos.ne'
    rwa [abs_of_pos hγ₂_pos]
  · have hγ₁_pos : 0 < γ₁ := lt_of_le_of_ne hγ₁.1 (Ne.symm hγ₁₀)
    rw [kolmogorovRoughness_of_pos hγ₁_pos, kolmogorovRoughness_of_pos hγ₂_pos]
    have hdiff :
        (ξ + 2 * γ₂ ^ 2 - 2 * Real.sqrt 2 * γ₂) - (ξ + 2 * γ₁ ^ 2 - 2 * Real.sqrt 2 * γ₁) =
          2 * (γ₂ - γ₁) * (γ₂ + γ₁ - Real.sqrt 2) := by ring
    have hsum_lt : γ₂ + γ₁ - Real.sqrt 2 < 0 := by linarith [hγ₁.2, hγ₂.2]
    have hprod_neg : 2 * (γ₂ - γ₁) * (γ₂ + γ₁ - Real.sqrt 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hsum_lt
    linarith

/-- For $0 < \xi \le 1$ and $0 \le \gamma < \sqrt{2}/2$, the effective Kolmogorov roughness is
strictly positive if and only if $\gamma < (\sqrt{2} - \sqrt{2 - 2\xi}) / 2$. -/
theorem kolmogorovRoughness_pos_iff_of_Ioc {ξ γ : ℝ}
    (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < Real.sqrt 2 / 2) :
    0 < kolmogorovRoughness ξ γ ↔ γ < (Real.sqrt 2 - Real.sqrt (2 - 2 * ξ)) / 2 := by
  set s := Real.sqrt (2 - 2 * ξ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 - 2 * ξ := Real.sq_sqrt (by linarith)
  have hs_lt : s < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  by_cases hγ : γ = 0
  · subst hγ
    rw [kolmogorovRoughness_zero_intermittency]
    constructor
    · intro _
      linarith
    · intro _
      exact hξ₀
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ₀ (Ne.symm hγ)
    rw [kolmogorovRoughness_of_pos hγ_pos]
    have hfac :
        2 * (ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * γ) =
          ((2 * γ - Real.sqrt 2) - s) * ((2 * γ - Real.sqrt 2) + s) := by
      calc
        2 * (ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * γ) =
            (2 * γ - Real.sqrt 2) ^ 2 - (2 - 2 * ξ) := by
          calc
            2 * (ξ + 2 * γ ^ 2 - 2 * Real.sqrt 2 * γ) =
                (2 * γ - Real.sqrt 2) ^ 2 - Real.sqrt 2 ^ 2 + 2 * ξ := by ring
            _ = (2 * γ - Real.sqrt 2) ^ 2 - (2 - 2 * ξ) := by
              rw [Real.sq_sqrt zero_le_two]
              ring
        _ = (2 * γ - Real.sqrt 2) ^ 2 - s ^ 2 := by rw [hs_sq]
        _ = ((2 * γ - Real.sqrt 2) - s) * ((2 * γ - Real.sqrt 2) + s) := by ring
    have hleft_neg : (2 * γ - Real.sqrt 2) - s < 0 := by linarith
    constructor
    · intro hpos
      have hprod_pos : 0 < ((2 * γ - Real.sqrt 2) - s) * ((2 * γ - Real.sqrt 2) + s) := by
        linarith
      have hright_neg : (2 * γ - Real.sqrt 2) + s < 0 :=
        (mul_pos_iff.mp hprod_pos).resolve_left (fun h => not_lt_of_gt hleft_neg h.1) |>.2
      linarith
    · intro hγ_bound
      have hright_neg : (2 * γ - Real.sqrt 2) + s < 0 := by linarith
      have hprod_pos : 0 < ((2 * γ - Real.sqrt 2) - s) * ((2 * γ - Real.sqrt 2) + s) :=
        mul_pos_of_neg_of_neg hleft_neg hright_neg
      linarith

/-- At the critical Gaussian multiplicative chaos threshold $\gamma = \sqrt{2}/2$, the
effective Kolmogorov roughness equals $\xi - 1$, vanishing at $\xi = 1$. -/
theorem kolmogorovRoughness_at_gmc_threshold (ξ : ℝ) :
    kolmogorovRoughness ξ (Real.sqrt 2 / 2) = ξ - 1 := by
  have hpos : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.mpr two_pos) two_pos
  rw [kolmogorovRoughness_of_pos hpos]
  calc
    ξ + 2 * (Real.sqrt 2 / 2) ^ 2 - 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) =
        ξ - Real.sqrt 2 ^ 2 / 2 := by ring
    _ = ξ - 1 := by
      rw [Real.sq_sqrt zero_le_two]
      norm_num

/-- Monotonicity of the effective Kolmogorov roughness in the Hurst exponent $\xi$. -/
theorem kolmogorovRoughness_mono_left {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) (γ : ℝ) :
    kolmogorovRoughness ξ₁ γ ≤ kolmogorovRoughness ξ₂ γ := by
  by_cases hγ : γ = 0
  · subst hγ
    simpa
  · rw [kolmogorovRoughness_eq hγ, kolmogorovRoughness_eq hγ]
    linarith

end Papers.arxiv_2305_09839

end
