module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevhen Zolotavkin, Yurii Baryshev, Vitalii
   Lukichov, Jannik Mähn, Stefan Köpsell, "Improving unlinkability in C-ITS: a methodology for
   optimal obfuscation", arXiv:2301.04130 (v1), https://arxiv.org/abs/2301.04130, DOI:
   https://doi.org/10.6084/m9.figshare.21830418. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04130.Model

/-!
# Worst-Case Hidden-State Priors and Degenerate (Dirac) Minimizers

Formalizes Section 4.2 (Assumption 1, Eqs. (7)–(15)) of Zolotavkin,
Baryshev, Lukichov, Mähn, and Köpsell (`arXiv:2301.04130v1`), establishing:
- endpoint minimization of the two-point linear-fractional posterior `linFracPosterior` and its
  binary entropy on $\xi \in [0, 1]$ (`twoPoint_min_posterior_endpoint`,
  `twoPoint_binEntropy_endpoint`);
- concavity of single-step conditional entropy `stepUnlinkabilityEntropy` with respect to the
  hidden-state prior $\rho \in \mathrm{PMF}(X)$ (`stepUnlinkabilityEntropy_mix_ge`);
- global attainment of the worst-case single-step conditional entropy over the entire simplex
  $\mathrm{PMF}(X)$ at a degenerate Dirac distribution $\delta_{\tilde{\mathbf{X}}_i}$
  (`exists_pure_le_stepUnlinkabilityEntropy`, `worstCaseStepEntropy_le`,
  `exists_pure_eq_worstCaseStepEntropy`);
- the multi-step rational lower bound $\mathcal{H}_{\mathrm{r}}$ (`rationalLowerBoundSteps`),
  its attainment by a sequence of degenerate hidden states (`rationalLowerBoundSteps_le_sum`,
  `exists_degenerate_seq_eq_rationalLowerBoundSteps`), and its general lower bound for arbitrary
  (possibly correlated or Markov) multi-step HMM trajectories `hmmJointPMF`
  (`rationalLowerBoundSteps_le_multiStepUnlinkability`,
  `rationalLowerBoundSteps_le_multiStepUnlinkability_markov`,
  `exists_degenerate_hmm_eq_rationalLowerBoundSteps`).

## Main declarations

- `linFracPosterior`, `minorPosterior`, `twoPoint_min_posterior_endpoint`,
  `twoPoint_binEntropy_endpoint`
- `stepUnlinkabilityEntropy_mix_ge`, `exists_pure_le_stepUnlinkabilityEntropy`
- `worstCaseStepEntropy`, `worstCaseStepEntropy_def`, `worstCaseStepEntropy_le`,
  `exists_pure_eq_worstCaseStepEntropy`
- `rationalLowerBoundSteps`, `rationalLowerBoundSteps_def`, `rationalLowerBoundSteps_le_sum`,
  `exists_degenerate_seq_eq_rationalLowerBoundSteps`,
  `rationalLowerBoundSteps_le_multiStepUnlinkability`,
  `rationalLowerBoundSteps_le_multiStepUnlinkability_markov`,
  `exists_degenerate_hmm_eq_rationalLowerBoundSteps`

## Source correspondence

In `Main.tex` (`arXiv:2301.04130v1`, Section 4.2):
- Eqs. (14)–(15): `linFracPosterior`, `minorPosterior`,
  `twoPoint_min_posterior_endpoint`, `twoPoint_binEntropy_endpoint`.
- Lemma 2, Corollary 1: `stepUnlinkabilityEntropy_mix_ge`,
  `exists_pure_le_stepUnlinkabilityEntropy`, `worstCaseStepEntropy`, `worstCaseStepEntropy_le`,
  `exists_pure_eq_worstCaseStepEntropy`.
- Assumption 1, Eq. (8):
  `rationalLowerBoundSteps`, `rationalLowerBoundSteps_le_sum`,
  `exists_degenerate_seq_eq_rationalLowerBoundSteps`,
  `rationalLowerBoundSteps_le_multiStepUnlinkability`,
  `rationalLowerBoundSteps_le_multiStepUnlinkability_markov`,
  `exists_degenerate_hmm_eq_rationalLowerBoundSteps`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_04130

/-! ### 1. Two-Point Linear-Fractional Monotonicity and Quasiconcavity of Binary Entropy -/

/-- Two-point mixture posterior fraction
$f(\xi) = \frac{\xi \alpha_1 + (1 - \xi)\alpha_2}{\xi \beta_1 + (1 - \xi)\beta_2}$ appearing in
Eq. `(eqn:p_min_sub)`. -/
def linFracPosterior (α₁ β₁ α₂ β₂ ξ : ℝ) : ℝ :=
  (ξ * α₁ + (1 - ξ) * α₂) / (ξ * β₁ + (1 - ξ) * β₂)

lemma linFracPosterior_def (α₁ β₁ α₂ β₂ ξ : ℝ) :
    linFracPosterior α₁ β₁ α₂ β₂ ξ =
      (ξ * α₁ + (1 - ξ) * α₂) / (ξ * β₁ + (1 - ξ) * β₂) := by
  unfold linFracPosterior; rfl

@[simp] lemma linFracPosterior_zero (α₁ β₁ α₂ β₂ : ℝ) :
    linFracPosterior α₁ β₁ α₂ β₂ 0 = α₂ / β₂ := by
  simp [linFracPosterior_def]

@[simp] lemma linFracPosterior_one (α₁ β₁ α₂ β₂ : ℝ) :
    linFracPosterior α₁ β₁ α₂ β₂ 1 = α₁ / β₁ := by
  simp [linFracPosterior_def]

/-- Algebraic increment formula showing that `linFracPosterior` is monotone on $[0, 1]$ with sign
determined by $\alpha_1 \beta_2 - \alpha_2 \beta_1$. -/
lemma linFracPosterior_sub_zero {α₁ β₁ α₂ β₂ ξ : ℝ} (hβ₂ : β₂ ≠ 0)
    (hden : ξ * β₁ + (1 - ξ) * β₂ ≠ 0) :
    linFracPosterior α₁ β₁ α₂ β₂ ξ - α₂ / β₂ =
      ξ * (α₁ * β₂ - α₂ * β₁) / (β₂ * (ξ * β₁ + (1 - ξ) * β₂)) := by
  rw [linFracPosterior_def, div_sub_div _ _ hden hβ₂]
  congr 1 <;> ring

lemma one_sub_linFracPosterior {α₁ β₁ α₂ β₂ ξ : ℝ} (hβ₁ : β₁ ≠ 0)
    (hden : ξ * β₁ + (1 - ξ) * β₂ ≠ 0) :
    α₁ / β₁ - linFracPosterior α₁ β₁ α₂ β₂ ξ =
      (1 - ξ) * (α₁ * β₂ - α₂ * β₁) / (β₁ * (ξ * β₁ + (1 - ξ) * β₂)) := by
  rw [linFracPosterior_def, div_sub_div _ _ hβ₁ hden]
  congr 1
  ring

/-- For any $\xi \in [0, 1]$ and $\beta_1, \beta_2 > 0$, `linFracPosterior α₁ β₁ α₂ β₂ ξ` lies in
the closed interval between $\alpha_1 / \beta_1$ and $\alpha_2 / \beta_2$. -/
theorem linFracPosterior_between {α₁ β₁ α₂ β₂ ξ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    min (α₁ / β₁) (α₂ / β₂) ≤ linFracPosterior α₁ β₁ α₂ β₂ ξ ∧
      linFracPosterior α₁ β₁ α₂ β₂ ξ ≤ max (α₁ / β₁) (α₂ / β₂) := by
  have hden : 0 < ξ * β₁ + (1 - ξ) * β₂ := by
    rcases eq_or_lt_of_le hξ0 with rfl | hξpos
    · simpa using hβ₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hξpos hβ₁) (mul_nonneg (sub_nonneg.mpr hξ1) hβ₂.le)
  have h0 := linFracPosterior_sub_zero (α₁ := α₁) (α₂ := α₂) hβ₂.ne' hden.ne'
  have h1 := one_sub_linFracPosterior (α₁ := α₁) (α₂ := α₂) hβ₁.ne' hden.ne'
  rcases le_total 0 (α₁ * β₂ - α₂ * β₁) with hdet | hdet
  · have hge : α₂ / β₂ ≤ linFracPosterior α₁ β₁ α₂ β₂ ξ := by
      have : 0 ≤ ξ * (α₁ * β₂ - α₂ * β₁) / (β₂ * (ξ * β₁ + (1 - ξ) * β₂)) :=
        div_nonneg (mul_nonneg hξ0 hdet) (mul_pos hβ₂ hden).le
      linarith
    have hle : linFracPosterior α₁ β₁ α₂ β₂ ξ ≤ α₁ / β₁ := by
      have : 0 ≤ (1 - ξ) * (α₁ * β₂ - α₂ * β₁) / (β₁ * (ξ * β₁ + (1 - ξ) * β₂)) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hξ1) hdet) (mul_pos hβ₁ hden).le
      linarith
    exact ⟨(min_le_right _ _).trans hge, hle.trans (le_max_left _ _)⟩
  · have hdet' : α₁ * β₂ - α₂ * β₁ ≤ 0 := hdet
    have hle : linFracPosterior α₁ β₁ α₂ β₂ ξ ≤ α₂ / β₂ := by
      have : ξ * (α₁ * β₂ - α₂ * β₁) / (β₂ * (ξ * β₁ + (1 - ξ) * β₂)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hξ0 hdet')
          (mul_pos hβ₂ hden).le
      linarith
    have hge : α₁ / β₁ ≤ linFracPosterior α₁ β₁ α₂ β₂ ξ := by
      have : (1 - ξ) * (α₁ * β₂ - α₂ * β₁) / (β₁ * (ξ * β₁ + (1 - ξ) * β₂)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hξ1) hdet')
          (mul_pos hβ₁ hden).le
      linarith
    exact ⟨(min_le_left _ _).trans hge, hle.trans (le_max_right _ _)⟩

/-- Quasiconcavity of `Real.binEntropy` on $[0, 1]$: for any $p_1, p_2 \in [0, 1]$ and any $p$
lying between $p_1$ and $p_2$, $\min\{\mathrm{binEntropy}(p_1), \mathrm{binEntropy}(p_2)\} \le
\mathrm{binEntropy}(p)$. -/
theorem binEntropy_quasiconcave {p₁ p₂ p : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hmin : min p₁ p₂ ≤ p) (hmax : p ≤ max p₁ p₂) :
    min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤ Real.binEntropy p := by
  have hp0 : 0 ≤ p := (le_min hp₁0 hp₂0).trans hmin
  have hp1 : p ≤ 1 := hmax.trans (max_le hp₁1 hp₂1)
  have hconv : ConcaveOn ℝ (Icc (0 : ℝ) 1) Real.binEntropy :=
    Real.strictConcave_binEntropy.concaveOn
  by_cases h12 : p₁ = p₂
  · subst h12
    have : p = p₁ := le_antisymm (by simpa using hmax) (by simpa using hmin)
    simp [this]
  · rcases lt_or_gt_of_ne h12 with hlt | hgt
    · have hp_ge : p₁ ≤ p := by simpa [min_eq_left hlt.le] using hmin
      have hp_le : p ≤ p₂ := by simpa [max_eq_right hlt.le] using hmax
      set t : ℝ := (p₂ - p) / (p₂ - p₁)
      have hden : 0 < p₂ - p₁ := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp_le) hden.le
      have h1t : 1 - t = (p - p₁) / (p₂ - p₁) := by
        rw [one_sub_div hden.ne']; ring
      have h1t0 : 0 ≤ 1 - t := by rw [h1t]; exact div_nonneg (sub_nonneg.mpr hp_ge) hden.le
      have hcomb : t * p₁ + (1 - t) * p₂ = p := by
        rw [h1t]; dsimp [t]; field_simp [hden.ne']; linarith
      have hc := hconv.2 ⟨hp₁0, hp₁1⟩ ⟨hp₂0, hp₂1⟩ ht0 h1t0 (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb] at hc
      have hmin_le : min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤
          t * Real.binEntropy p₁ + (1 - t) * Real.binEntropy p₂ := by
        have h1 : t * min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤ t * Real.binEntropy p₁ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
        have h2 : (1 - t) * min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤
            (1 - t) * Real.binEntropy p₂ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h1t0
        linarith
      exact hmin_le.trans hc
    · have hp_ge : p₂ ≤ p := by simpa [min_eq_right hgt.le] using hmin
      have hp_le : p ≤ p₁ := by simpa [max_eq_left hgt.le] using hmax
      set t : ℝ := (p₁ - p) / (p₁ - p₂)
      have hden : 0 < p₁ - p₂ := sub_pos.mpr hgt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp_le) hden.le
      have h1t : 1 - t = (p - p₂) / (p₁ - p₂) := by
        rw [one_sub_div hden.ne']; ring
      have h1t0 : 0 ≤ 1 - t := by rw [h1t]; exact div_nonneg (sub_nonneg.mpr hp_ge) hden.le
      have hcomb : t * p₂ + (1 - t) * p₁ = p := by
        rw [h1t]; dsimp [t]; field_simp [hden.ne']; linarith
      have hc := hconv.2 ⟨hp₂0, hp₂1⟩ ⟨hp₁0, hp₁1⟩ ht0 h1t0 (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb] at hc
      have hmin_le : min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤
          t * Real.binEntropy p₂ + (1 - t) * Real.binEntropy p₁ := by
        have h1 : t * min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤ t * Real.binEntropy p₂ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
        have h2 : (1 - t) * min (Real.binEntropy p₁) (Real.binEntropy p₂) ≤
            (1 - t) * Real.binEntropy p₁ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) h1t0
        linarith
      exact hmin_le.trans hc

/-- Minor posterior probability $p_{\ell_i, \mathrm{min}} = \min\{p, 1 - p\}$ from Eq.
`(eqn:p_min)`. -/
def minorPosterior (p : ℝ) : ℝ := min p (1 - p)

lemma minorPosterior_def (p : ℝ) : minorPosterior p = min p (1 - p) := by
  unfold minorPosterior; rfl

private lemma minorPosterior_concaveOn : ConcaveOn ℝ (Icc (0 : ℝ) 1) minorPosterior := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [minorPosterior_def, smul_eq_mul]
  refine le_min ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  · have h1 : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
      calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
        _ = 1 - (a * x + b * y) := by rw [hab]
    rw [← h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

private lemma minorPosterior_quasiconcave {p₁ p₂ p : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hmin : min p₁ p₂ ≤ p) (hmax : p ≤ max p₁ p₂) :
    min (minorPosterior p₁) (minorPosterior p₂) ≤ minorPosterior p := by
  by_cases h12 : p₁ = p₂
  · subst h12
    have : p = p₁ := le_antisymm (by simpa using hmax) (by simpa using hmin)
    simp [this]
  · rcases lt_or_gt_of_ne h12 with hlt | hgt
    · have hp_ge : p₁ ≤ p := by simpa [min_eq_left hlt.le] using hmin
      have hp_le : p ≤ p₂ := by simpa [max_eq_right hlt.le] using hmax
      set t : ℝ := (p₂ - p) / (p₂ - p₁)
      have hden : 0 < p₂ - p₁ := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp_le) hden.le
      have h1t : 1 - t = (p - p₁) / (p₂ - p₁) := by rw [one_sub_div hden.ne']; ring
      have h1t0 : 0 ≤ 1 - t := by rw [h1t]; exact div_nonneg (sub_nonneg.mpr hp_ge) hden.le
      have hcomb : t * p₁ + (1 - t) * p₂ = p := by
        rw [h1t]; dsimp [t]; field_simp [hden.ne']; linarith
      have hc := minorPosterior_concaveOn.2 ⟨hp₁0, hp₁1⟩ ⟨hp₂0, hp₂1⟩ ht0 h1t0
        (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb] at hc
      have h1 : t * min (minorPosterior p₁) (minorPosterior p₂) ≤ t * minorPosterior p₁ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
      have h2 : (1 - t) * min (minorPosterior p₁) (minorPosterior p₂) ≤
          (1 - t) * minorPosterior p₂ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) h1t0
      linarith
    · have hp_ge : p₂ ≤ p := by simpa [min_eq_right hgt.le] using hmin
      have hp_le : p ≤ p₁ := by simpa [max_eq_left hgt.le] using hmax
      set t : ℝ := (p₁ - p) / (p₁ - p₂)
      have hden : 0 < p₁ - p₂ := sub_pos.mpr hgt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp_le) hden.le
      have h1t : 1 - t = (p - p₂) / (p₁ - p₂) := by rw [one_sub_div hden.ne']; ring
      have h1t0 : 0 ≤ 1 - t := by rw [h1t]; exact div_nonneg (sub_nonneg.mpr hp_ge) hden.le
      have hcomb : t * p₂ + (1 - t) * p₁ = p := by
        rw [h1t]; dsimp [t]; field_simp [hden.ne']; linarith
      have hc := minorPosterior_concaveOn.2 ⟨hp₂0, hp₂1⟩ ⟨hp₁0, hp₁1⟩ ht0 h1t0
        (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb] at hc
      have h1 : t * min (minorPosterior p₁) (minorPosterior p₂) ≤ t * minorPosterior p₂ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      have h2 : (1 - t) * min (minorPosterior p₁) (minorPosterior p₂) ≤
          (1 - t) * minorPosterior p₁ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h1t0
      linarith

/-- **Two-point endpoint minimization of minor posterior (`eqn:p_min`, `eqn:p_min_sub`)**: for any
two-point mixture $\xi \in [0, 1]$, the minor posterior probability $\min\{f(\xi), 1 - f(\xi)\}$
is bounded below by its minimum at the degenerate endpoints $\xi \in \{0, 1\}$. -/
theorem twoPoint_min_posterior_endpoint {α₁ β₁ α₂ β₂ ξ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ β₁)
    (hβ₁ : 0 < β₁) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ β₂) (hβ₂ : 0 < β₂)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    min (minorPosterior (linFracPosterior α₁ β₁ α₂ β₂ 1))
        (minorPosterior (linFracPosterior α₁ β₁ α₂ β₂ 0)) ≤
      minorPosterior (linFracPosterior α₁ β₁ α₂ β₂ ξ) := by
  rw [linFracPosterior_one, linFracPosterior_zero]
  obtain ⟨hmin, hmax⟩ := linFracPosterior_between hβ₁ hβ₂ hξ0 hξ1
  exact minorPosterior_quasiconcave (div_nonneg hα₁0 hβ₁.le) ((div_le_one hβ₁).mpr hα₁1)
    (div_nonneg hα₂0 hβ₂.le) ((div_le_one hβ₂).mpr hα₂1) hmin hmax

/-- **Two-point endpoint minimization (`eqn:p_min` & `eqn:p_min_sub`)**: for any two-point
mixture $\xi \in [0, 1]$, both the minor posterior probability $\min\{f(\xi), 1 - f(\xi)\}$ and
the binary conditional entropy $\mathrm{binEntropy}(f(\xi))$ are bounded below by their minimum
at the degenerate endpoints $\xi \in \{0, 1\}$. -/
theorem twoPoint_binEntropy_endpoint {α₁ β₁ α₂ β₂ ξ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ β₁)
    (hβ₁ : 0 < β₁) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ β₂) (hβ₂ : 0 < β₂)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    min (Real.binEntropy (linFracPosterior α₁ β₁ α₂ β₂ 1))
        (Real.binEntropy (linFracPosterior α₁ β₁ α₂ β₂ 0)) ≤
      Real.binEntropy (linFracPosterior α₁ β₁ α₂ β₂ ξ) := by
  rw [linFracPosterior_one, linFracPosterior_zero]
  obtain ⟨hmin, hmax⟩ := linFracPosterior_between hβ₁ hβ₂ hξ0 hξ1
  exact binEntropy_quasiconcave (div_nonneg hα₁0 hβ₁.le) ((div_le_one hβ₁).mpr hα₁1)
    (div_nonneg hα₂0 hβ₂.le) ((div_le_one hβ₂).mpr hα₂1) hmin hmax

/-! ### 2. Global Simplex Concavity and Degenerate (Dirac) Global Minimizer (`lmm:dist_dg`) -/

section SimplexMinimization

private lemma jointLabelObsReal_mix {X Y E : Type*} [Fintype X] (embed : X → E × E) (φ : ℝ)
    {a b : ℝ≥0} (hab : a + b = 1) (ρ₁ ρ₂ : PMF X) (emit : E × E → PMF Y)
    (ℓ : OriginLabel) (y : Y) :
    jointLabelObsReal embed φ (ρ₁.mix hab ρ₂) emit ℓ y =
      (a : ℝ) * jointLabelObsReal embed φ ρ₁ emit ℓ y +
        (b : ℝ) * jointLabelObsReal embed φ ρ₂ emit ℓ y := by
  have hmix : ∀ x : X, ((ρ₁.mix hab ρ₂) x).toReal =
      (a : ℝ) * (ρ₁ x).toReal + (b : ℝ) * (ρ₂ x).toReal := fun x ↦ by
    rw [PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (ρ₁.apply_ne_top x))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ρ₂.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal]
  cases ℓ
  · simp only [jointLabelObsReal_rose, hmix, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  · simp only [jointLabelObsReal_blue, hmix, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring

private lemma obsMarginalReal_mix {X Y E : Type*} [Fintype X] (embed : X → E × E) (φ : ℝ)
    {a b : ℝ≥0} (hab : a + b = 1) (ρ₁ ρ₂ : PMF X) (emit : E × E → PMF Y) (y : Y) :
    obsMarginalReal embed φ (ρ₁.mix hab ρ₂) emit y =
      (a : ℝ) * obsMarginalReal embed φ ρ₁ emit y +
        (b : ℝ) * obsMarginalReal embed φ ρ₂ emit y := by
  simp only [obsMarginalReal_eq_add, jointLabelObsReal_mix]
  ring

private lemma concave_finset_weighted_min {X ι : Type*} [Finite X] (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ≥0) (hw : ∑ i ∈ s, (w i : ℝ) = 1) (q : ι → PMF X)
    (f : PMF X → ℝ) (hf : ∀ {a b : ℝ≥0} (hab : a + b = 1) (ρ₁ ρ₂ : PMF X),
      (a : ℝ) * f ρ₁ + (b : ℝ) * f ρ₂ ≤ f (ρ₁.mix hab ρ₂))
    (ρ : PMF X) (hρ : ∀ x : X, (ρ x).toReal = ∑ i ∈ s, (w i : ℝ) * (q i x).toReal) :
    ∃ i ∈ s, f (q i) ≤ f ρ := by
  classical
  have : Fintype X := Fintype.ofFinite X
  induction s using Finset.induction_on generalizing w ρ with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert j t hj ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.sum_insert hj] at hw
      set W : ℝ≥0 := ∑ i ∈ t, w i
      have hW_add : (w j : ℝ) + (W : ℝ) = 1 := by simpa [W] using hw
      by_cases hW0 : W = 0
      · have hwj1 : w j = 1 := by
          ext; simpa [hW0] using hW_add
        have hwi0 : ∀ i ∈ t, w i = 0 := Finset.sum_eq_zero_iff.mp hW0
        have hρ_eq : ρ = q j := by
          ext x
          have hxr := hρ x
          rw [Finset.sum_insert hj] at hxr
          have hsum0 : ∑ i ∈ t, (w i : ℝ) * (q i x).toReal = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi]
          rw [hsum0, add_zero, hwj1, NNReal.coe_one, one_mul] at hxr
          exact (ENNReal.toReal_eq_toReal_iff' (ρ.apply_ne_top x) ((q j).apply_ne_top x)).1 hxr
        exact ⟨j, Finset.mem_insert_self j t, hρ_eq ▸ le_rfl⟩
      · have hW_pos : 0 < (W : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hW0)
        let w' : ι → ℝ≥0 := fun i ↦ if i ∈ t then w i / W else 0
        have hw'_sum : ∑ i ∈ t, (w' i : ℝ) = 1 := by
          calc ∑ i ∈ t, (w' i : ℝ) = ∑ i ∈ t, (w i : ℝ) / (W : ℝ) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                simp [w', hi]
            _ = (∑ i ∈ t, (w i : ℝ)) / (W : ℝ) := (Finset.sum_div _ _ _).symm
            _ = (W : ℝ) / (W : ℝ) := by simp [W]
            _ = 1 := div_self hW_pos.ne'
        let ρ' : PMF X := PMF.ofFintype (fun x ↦ ∑ i ∈ t, (w' i : ℝ≥0∞) * q i x) (by
          rw [Finset.sum_comm]
          have hterm : ∀ i ∈ t, ∑ x : X, (w' i : ℝ≥0∞) * q i x = (w' i : ℝ≥0∞) := fun i _ ↦ by
            have h1 : (∑' x : X, q i x) = 1 := (q i).tsum_coe
            rw [tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h1
            rw [← Finset.mul_sum, h1, mul_one]
          rw [Finset.sum_congr rfl hterm]
          have hW'_nn : ∑ i ∈ t, w' i = 1 := by exact_mod_cast hw'_sum
          exact_mod_cast hW'_nn)
        have hρ' : ∀ x : X, (ρ' x).toReal = ∑ i ∈ t, (w' i : ℝ) * (q i x).toReal := by
          intro x
          simp only [ρ', PMF.ofFintype_apply]
          rw [ENNReal.toReal_sum
            (fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top ((q i).apply_ne_top x))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
        have hab : w j + W = 1 := NNReal.coe_injective (by simpa using hW_add)
        have hρ_mix : ρ = (q j).mix hab ρ' := by
          ext x
          refine (ENNReal.toReal_eq_toReal_iff' (ρ.apply_ne_top x)
            (((q j).mix hab ρ').apply_ne_top x)).1 ?_
          rw [hρ x, Finset.sum_insert hj, PMF.mix_apply,
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((q j).apply_ne_top x))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (ρ'.apply_ne_top x)),
            ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal,
            hρ' x, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [w', hi, ↓reduceIte, NNReal.coe_div]
          field_simp [hW_pos.ne']
        obtain ⟨i, hit, hfi⟩ := ih ht w' hw'_sum ρ' hρ'
        have hconc := hf hab (q j) ρ'
        rw [← hρ_mix] at hconc
        rcases le_total (f (q j)) (f (q i)) with hji | hij
        · refine ⟨j, Finset.mem_insert_self j t, ?_⟩
          have h1 : f (q j) = ((w j : ℝ) + (W : ℝ)) * f (q j) := by rw [hW_add, one_mul]
          have h2 : (W : ℝ) * f (q j) ≤ (W : ℝ) * f ρ' :=
            mul_le_mul_of_nonneg_left (hji.trans hfi) W.coe_nonneg
          linarith
        · refine ⟨i, Finset.mem_insert_of_mem hit, ?_⟩
          have h1 : f (q i) = ((w j : ℝ) + (W : ℝ)) * f (q i) := by rw [hW_add, one_mul]
          have h2 : (w j : ℝ) * f (q i) ≤ (w j : ℝ) * f (q j) :=
            mul_le_mul_of_nonneg_left hij (w j).coe_nonneg
          have h3 : (W : ℝ) * f (q i) ≤ (W : ℝ) * f ρ' :=
            mul_le_mul_of_nonneg_left hfi W.coe_nonneg
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp only [Finset.insert_eq, Finset.union_empty, Finset.sum_singleton] at hw
      have hρ_eq : ρ = q j := by
        ext x
        have hxr := hρ x
        simp only [Finset.insert_eq, Finset.union_empty, Finset.sum_singleton, hw, one_mul] at hxr
        exact (ENNReal.toReal_eq_toReal_iff' (ρ.apply_ne_top x) ((q j).apply_ne_top x)).1 hxr
      exact ⟨j, Finset.mem_singleton_self j, hρ_eq ▸ le_rfl⟩

variable {X Y E : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Concavity of single-step unlinkability entropy in the hidden-state prior $\rho$**:
for any convex combination $\rho = a \rho_1 + b \rho_2$ on $\mathrm{PMF}(X)$,
$$a H(\ell_i \mid \mathbf{Y}_i, \rho_1) + b H(\ell_i \mid \mathbf{Y}_i, \rho_2) \le
H(\ell_i \mid \mathbf{Y}_i, \rho).$$ -/
theorem stepUnlinkabilityEntropy_mix_ge (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    {a b : ℝ≥0} (hab : a + b = 1) (ρ₁ ρ₂ : PMF X) (emit : E × E → PMF Y) :
    (a : ℝ) * stepUnlinkabilityEntropy embed hφ0 hφ1 ρ₁ emit +
      (b : ℝ) * stepUnlinkabilityEntropy embed hφ0 hφ1 ρ₂ emit ≤
    stepUnlinkabilityEntropy embed hφ0 hφ1 (ρ₁.mix hab ρ₂) emit := by
  rw [stepUnlinkabilityEntropy_eq_sum_binEntropy, stepUnlinkabilityEntropy_eq_sum_binEntropy,
    stepUnlinkabilityEntropy_eq_sum_binEntropy, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  set s₁ := obsMarginalReal embed φ ρ₁ emit y
  set s₂ := obsMarginalReal embed φ ρ₂ emit y
  set s := obsMarginalReal embed φ (ρ₁.mix hab ρ₂) emit y
  set p₁ := posteriorRoseReal embed φ ρ₁ emit y
  set p₂ := posteriorRoseReal embed φ ρ₂ emit y
  set p := posteriorRoseReal embed φ (ρ₁.mix hab ρ₂) emit y
  have hs_eq : s = (a : ℝ) * s₁ + (b : ℝ) * s₂ := obsMarginalReal_mix embed φ hab ρ₁ ρ₂ emit y
  have hs₁ : 0 ≤ s₁ := obsMarginalReal_nonneg embed hφ0 hφ1 ρ₁ emit y
  have hs₂ : 0 ≤ s₂ := obsMarginalReal_nonneg embed hφ0 hφ1 ρ₂ emit y
  have hs : 0 ≤ s := obsMarginalReal_nonneg embed hφ0 hφ1 (ρ₁.mix hab ρ₂) emit y
  by_cases hs0 : s = 0
  · have has₁ : (a : ℝ) * s₁ = 0 := le_antisymm
      (hs0 ▸ hs_eq ▸ le_add_of_nonneg_right (mul_nonneg b.coe_nonneg hs₂))
      (mul_nonneg a.coe_nonneg hs₁)
    have hbs₂ : (b : ℝ) * s₂ = 0 := by linarith
    have h1 : (a : ℝ) * (s₁ * Real.binEntropy p₁) = 0 := by
      calc (a : ℝ) * (s₁ * Real.binEntropy p₁) = ((a : ℝ) * s₁) * Real.binEntropy p₁ := by ring
        _ = 0 := by rw [has₁, zero_mul]
    have h2 : (b : ℝ) * (s₂ * Real.binEntropy p₂) = 0 := by
      calc (b : ℝ) * (s₂ * Real.binEntropy p₂) = ((b : ℝ) * s₂) * Real.binEntropy p₂ := by ring
        _ = 0 := by rw [hbs₂, zero_mul]
    simp [hs0, h1, h2]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    set w₁ : ℝ := (a : ℝ) * s₁ / s
    set w₂ : ℝ := (b : ℝ) * s₂ / s
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg a.coe_nonneg hs₁) hs
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg b.coe_nonneg hs₂) hs
    have hw_sum : w₁ + w₂ = 1 := by
      rw [← add_div, ← hs_eq, div_self hs0]
    have hp_comb : w₁ * p₁ + w₂ * p₂ = p := by
      have ha_prod : (a : ℝ) * s₁ * p₁ =
          (a : ℝ) * jointLabelObsReal embed φ ρ₁ emit .rose y := by
        by_cases hs₁0 : s₁ = 0
        · have hj₁ : jointLabelObsReal embed φ ρ₁ emit .rose y = 0 := by
            have hle : jointLabelObsReal embed φ ρ₁ emit .rose y ≤ s₁ := by
              rw [show s₁ = obsMarginalReal embed φ ρ₁ emit y from rfl, obsMarginalReal_eq_add]
              exact le_add_of_nonneg_right
                (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ₁ emit .blue y)
            exact le_antisymm (hs₁0 ▸ hle)
              (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ₁ emit .rose y)
          simp [hs₁0, hj₁]
        · rw [show p₁ = jointLabelObsReal embed φ ρ₁ emit .rose y / s₁ from
            posteriorRoseReal_eq_div embed φ ρ₁ emit y]
          field_simp [hs₁0]
      have hb_prod : (b : ℝ) * s₂ * p₂ =
          (b : ℝ) * jointLabelObsReal embed φ ρ₂ emit .rose y := by
        by_cases hs₂0 : s₂ = 0
        · have hj₂ : jointLabelObsReal embed φ ρ₂ emit .rose y = 0 := by
            have hle : jointLabelObsReal embed φ ρ₂ emit .rose y ≤ s₂ := by
              rw [show s₂ = obsMarginalReal embed φ ρ₂ emit y from rfl, obsMarginalReal_eq_add]
              exact le_add_of_nonneg_right
                (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ₂ emit .blue y)
            exact le_antisymm (hs₂0 ▸ hle)
              (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ₂ emit .rose y)
          simp [hs₂0, hj₂]
        · rw [show p₂ = jointLabelObsReal embed φ ρ₂ emit .rose y / s₂ from
            posteriorRoseReal_eq_div embed φ ρ₂ emit y]
          field_simp [hs₂0]
      rw [show w₁ * p₁ + w₂ * p₂ = ((a : ℝ) * s₁ * p₁ + (b : ℝ) * s₂ * p₂) / s by
          dsimp [w₁, w₂]; ring,
        ha_prod, hb_prod, ← jointLabelObsReal_mix embed φ hab ρ₁ ρ₂ emit .rose y]
      exact (posteriorRoseReal_eq_div embed φ (ρ₁.mix hab ρ₂) emit y).symm
    have hconc := Real.strictConcave_binEntropy.concaveOn.2
      ⟨posteriorRoseReal_nonneg embed hφ0 hφ1 ρ₁ emit y,
        posteriorRoseReal_le_one embed hφ0 hφ1 ρ₁ emit y⟩
      ⟨posteriorRoseReal_nonneg embed hφ0 hφ1 ρ₂ emit y,
        posteriorRoseReal_le_one embed hφ0 hφ1 ρ₂ emit y⟩
      hw₁ hw₂ hw_sum
    simp only [smul_eq_mul] at hconc
    rw [hp_comb] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hs
    have hlhs : s * (w₁ * Real.binEntropy p₁ + w₂ * Real.binEntropy p₂) =
        (a : ℝ) * (s₁ * Real.binEntropy p₁) + (b : ℝ) * (s₂ * Real.binEntropy p₂) := by
      dsimp [w₁, w₂]
      field_simp [hs0]
    linarith

/-- **Lemma `lmm:dist_dg` (degeneracy of worst-case hidden-state prior)**: for any hidden-state
distribution $\rho \in \mathrm{PMF}(X)$, there exists a pure (degenerate Dirac) hidden state
$\tilde{x} \in X$ whose single-step conditional entropy is at most that of $\rho$:
$$H(\ell_i \mid \mathbf{Y}_i, \delta_{\tilde{x}}) \le H(\ell_i \mid \mathbf{Y}_i, \rho).$$ -/
theorem exists_pure_le_stepUnlinkabilityEntropy [Nonempty X] (embed : X → E × E) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (ρ : PMF X) (emit : E × E → PMF Y) :
    ∃ x : X, stepUnlinkabilityEntropy embed hφ0 hφ1 (PMF.pure x) emit ≤
      stepUnlinkabilityEntropy embed hφ0 hφ1 ρ emit := by
  classical
  let w : X → ℝ≥0 := fun x ↦ (ρ x).toNNReal
  have hw_coe : ∀ x : X, (w x : ℝ) = (ρ x).toReal := fun x ↦ by
    dsimp [w]
    exact (ENNReal.coe_toReal _).symm.trans
      (congrArg ENNReal.toReal (ENNReal.coe_toNNReal (ρ.apply_ne_top x)))
  have hw_sum : ∑ x : X, (w x : ℝ) = 1 := by
    simp_rw [hw_coe]
    rw [← ENNReal.toReal_sum (fun x _ ↦ ρ.apply_ne_top x)]
    have h1 : (∑' x : X, ρ x) = 1 := ρ.tsum_coe
    rw [tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h1
    rw [h1, ENNReal.toReal_one]
  have hρ : ∀ x : X, (ρ x).toReal = ∑ y : X, (w y : ℝ) * (PMF.pure y x).toReal := by
    intro x
    simp only [hw_coe, PMF.pure_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  obtain ⟨x, _, hx⟩ := concave_finset_weighted_min Finset.univ Finset.univ_nonempty w hw_sum
    (fun y ↦ PMF.pure y) (fun q ↦ stepUnlinkabilityEntropy embed hφ0 hφ1 q emit)
    (fun hab ρ₁ ρ₂ ↦ stepUnlinkabilityEntropy_mix_ge embed hφ0 hφ1 hab ρ₁ ρ₂ emit) ρ hρ
  exact ⟨x, hx⟩

/-- Worst-case single-step conditional entropy $\min_{\rho \in \mathrm{PMF}(X)} H(\ell_i \mid
\mathbf{Y}_i, \rho)$ in nats, evaluated over degenerate point masses $\delta_x$ ($x \in X$). -/
def worstCaseStepEntropy [Nonempty X] (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (emit : E × E → PMF Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
    stepUnlinkabilityEntropy embed hφ0 hφ1 (PMF.pure x) emit

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
lemma worstCaseStepEntropy_def [Nonempty X] (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (emit : E × E → PMF Y) :
    worstCaseStepEntropy embed hφ0 hφ1 emit =
      Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
        stepUnlinkabilityEntropy embed hφ0 hφ1 (PMF.pure x) emit := by
  unfold worstCaseStepEntropy; rfl

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
lemma worstCaseStepEntropy_le_pure [Nonempty X] (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (emit : E × E → PMF Y) (x : X) :
    worstCaseStepEntropy embed hφ0 hφ1 emit ≤
      stepUnlinkabilityEntropy embed hφ0 hφ1 (PMF.pure x) emit :=
  Finset.inf'_le _ (Finset.mem_univ x)

/-- Every hidden-state distribution $\rho \in \mathrm{PMF}(X)$ has single-step conditional entropy
at least `worstCaseStepEntropy`. -/
theorem worstCaseStepEntropy_le [Nonempty X] (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (ρ : PMF X) (emit : E × E → PMF Y) :
    worstCaseStepEntropy embed hφ0 hφ1 emit ≤
      stepUnlinkabilityEntropy embed hφ0 hφ1 ρ emit := by
  obtain ⟨x, hx⟩ := exists_pure_le_stepUnlinkabilityEntropy embed hφ0 hφ1 ρ emit
  exact (worstCaseStepEntropy_le_pure embed hφ0 hφ1 emit x).trans hx

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
/-- **Corollary `cor:dist_dg_01`**: there exists a worst-case degenerate hidden state
$\tilde{\mathbf{X}}_i \in X$ whose point mass $\delta_{\tilde{\mathbf{X}}_i}$ achieves
`worstCaseStepEntropy`. -/
theorem exists_pure_eq_worstCaseStepEntropy [Nonempty X] (embed : X → E × E) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (emit : E × E → PMF Y) :
    ∃ x : X, stepUnlinkabilityEntropy embed hφ0 hφ1 (PMF.pure x) emit =
      worstCaseStepEntropy embed hφ0 hφ1 emit := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : X ↦ stepUnlinkabilityEntropy embed hφ0 hφ1 (PMF.pure x) emit)
  exact ⟨x, hx.symm⟩

/-- Multi-step rational lower bound $\mathcal{H}_{\mathrm{r}} = \sum_{k : \mathrm{Fin}\, m}
\min_{\rho_k} H(\ell_k \mid \mathbf{Y}_k, \rho_k)$ in nats, matching Assumptions `ass:lb`,
`ass:rlb`, and Eq. `(eqn:WC_cond_01)`. -/
def rationalLowerBoundSteps {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, Nonempty (X k)] [∀ k, MeasurableSpace (X k)]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (emit : Fin m → E × E → PMF Y) : ℝ :=
  ∑ k : Fin m, worstCaseStepEntropy (embed k) hφ0 hφ1 (emit k)

omit [MeasurableSingletonClass Y] in
lemma rationalLowerBoundSteps_def {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, Nonempty (X k)] [∀ k, MeasurableSpace (X k)]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (emit : Fin m → E × E → PMF Y) :
    rationalLowerBoundSteps embed hφ0 hφ1 emit =
      ∑ k : Fin m, worstCaseStepEntropy (embed k) hφ0 hφ1 (emit k) := by
  unfold rationalLowerBoundSteps; rfl

/-- For any sequence of step hidden-state distributions $(\rho_k)_{k \in \mathrm{Fin}\, m}$, the
sum of single-step entropies is bounded below by `rationalLowerBoundSteps`. -/
theorem rationalLowerBoundSteps_le_sum {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, Nonempty (X k)] [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSingletonClass (X k)]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (emit : Fin m → E × E → PMF Y) (ρ : ∀ k : Fin m, PMF (X k)) :
    rationalLowerBoundSteps embed hφ0 hφ1 emit ≤
      ∑ k : Fin m, stepUnlinkabilityEntropy (embed k) hφ0 hφ1 (ρ k) (emit k) :=
  Finset.sum_le_sum fun k _ ↦ worstCaseStepEntropy_le (embed k) hφ0 hφ1 (ρ k) (emit k)

omit [MeasurableSingletonClass Y] in
/-- There exists a sequence of degenerate hidden states $(\tilde{\mathbf{X}}_k)_{k \in
\mathrm{Fin}\, m}$ attaining `rationalLowerBoundSteps`. -/
theorem exists_degenerate_seq_eq_rationalLowerBoundSteps {m : ℕ} {X : Fin m → Type*}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] [∀ k, MeasurableSpace (X k)]
    (embed : ∀ k, X k → E × E) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (emit : Fin m → E × E → PMF Y) :
    ∃ x : ∀ k : Fin m, X k,
      (∑ k : Fin m, stepUnlinkabilityEntropy (embed k) hφ0 hφ1 (PMF.pure (x k)) (emit k)) =
        rationalLowerBoundSteps embed hφ0 hφ1 emit := by
  refine ⟨fun k ↦ (exists_pure_eq_worstCaseStepEntropy (embed k) hφ0 hφ1 (emit k)).choose, ?_⟩
  simp only [rationalLowerBoundSteps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (exists_pure_eq_worstCaseStepEntropy (embed k) hφ0 hφ1 (emit k)).choose_spec

/-- **Multi-step HMM rational lower bound (`eqn:WC_cond_01`)**: for any joint hidden-trajectory
prior $P_X \in \mathrm{PMF}(\prod_{k} X_k)$ (whether independent, Markov, or arbitrarily
correlated across steps), the multi-step conditional unlinkability entropy $H(\ell_1, \dots, \ell_m
\mid \mathbf{Y}_1, \dots, \mathbf{Y}_m)$ of `hmmJointPMF` is bounded below by
`rationalLowerBoundSteps`. -/
theorem rationalLowerBoundSteps_le_multiStepUnlinkability {m : ℕ} {X : Fin m → Type*}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] [∀ k, MeasurableSpace (X k)]
    [∀ k, MeasurableSingletonClass (X k)] (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (P_X : PMF (∀ k : Fin m, X k)) (emit : Fin m → E × E → PMF Y) :
    rationalLowerBoundSteps embed hφ0 hφ1 emit ≤
      multiStepUnlinkability
        (fun k (z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) ↦ z.2.1 k)
        (fun k z ↦ z.2.2 k)
        (hmmJointPMF embed hφ0 hφ1 P_X emit).toMeasure := by
  classical
  let P := (hmmJointPMF embed hφ0 hφ1 P_X emit).toMeasure
  let L : ((∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) → Fin m → OriginLabel :=
    fun z k ↦ z.2.1 k
  let Yfn : ((∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) → Fin m → Y :=
    fun z k ↦ z.2.2 k
  let Xfn : ((∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) → ∀ j, X j :=
    fun z ↦ z.1
  have hcond_le :
      InformationTheory.condEntropyRVReal L (fun z ↦ (Xfn z, Yfn z)) P ≤
        multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k) P := by
    rw [multiStepUnlinkability_def]
    exact InformationTheory.condEntropyRVReal_prod_right_le
      (Measurable.of_discrete : Measurable L).aemeasurable
      (Measurable.of_discrete : Measurable Xfn).aemeasurable
      (Measurable.of_discrete : Measurable Yfn).aemeasurable
  let μ := P.map (fun z ↦ (L z, (Xfn z, Yfn z)))
  have hμ_sing : ∀ (x : ∀ j, X j) (ℓ : Fin m → OriginLabel) (y : Fin m → Y),
      μ.real {(ℓ, (x, y))} =
        (P_X x).toReal *
          ((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
            (fun z ↦ (L z, Yfn z))).real {(ℓ, y)} := by
    intro x ℓ y
    have hpre1 : (fun z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y) ↦
        (L z, (Xfn z, Yfn z))) ⁻¹' {(ℓ, (x, y))} = {(x, ℓ, y)} := by
      ext ⟨x', ℓ', y'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, L, Xfn, Yfn]
      tauto
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      hpre1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hmmJointPMF_apply,
      Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre2 : (fun z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y) ↦
        (L z, Yfn z)) ⁻¹' {(ℓ, y)} =
        ((Finset.univ.image (fun x' : ∀ j, X j ↦ (x', ℓ, y)) :
          Finset ((∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y))) : Set _) := by
      ext ⟨x', ℓ', y'⟩
      simp [L, Yfn, eq_comm]
    rw [hpre2, PMF.toMeasure_apply_fintype, Finset.sum_indicator_subset _ (Finset.subset_univ _),
      Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
    simp only [hmmJointPMF_apply, PMF.pure_apply]
    rw [Finset.sum_eq_single x]
    · simp [ENNReal.toReal_mul]
    · intro x' _ hx'
      simp [hx']
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hμ_snd : ∀ (x : ∀ j, X j) (y : Fin m → Y),
      μ.snd.real {(x, y)} =
        (P_X x).toReal *
          (((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
            (fun z ↦ (L z, Yfn z))).snd.real {y}) := by
    intro x y
    have hsnd1 : μ.snd.real {(x, y)} = ∑ ℓ : Fin m → OriginLabel, μ.real {(ℓ, (x, y))} := by
      have hpre : Prod.snd ⁻¹' ({(x, y)} : Set ((∀ j, X j) × (Fin m → Y))) =
          ⋃ ℓ ∈ (Finset.univ : Finset (Fin m → OriginLabel)), {(ℓ, (x, y))} := by
        ext ⟨ℓ', p⟩
        simp [eq_comm]
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton _), hpre,
        MeasureTheory.measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    have hsnd2 :
        ((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
            (fun z ↦ (L z, Yfn z))).snd.real {y} =
          ∑ ℓ : Fin m → OriginLabel,
            ((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
              (fun z ↦ (L z, Yfn z))).real {(ℓ, y)} := by
      have hpre : Prod.snd ⁻¹' ({y} : Set (Fin m → Y)) =
          ⋃ ℓ ∈ (Finset.univ : Finset (Fin m → OriginLabel)), {(ℓ, y)} := by
        ext ⟨ℓ', y'⟩
        simp [eq_comm]
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton _), hpre,
        MeasureTheory.measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    rw [hsnd1, hsnd2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ hμ_sing x ℓ y
  have hcond_eq :
      InformationTheory.condEntropyRVReal L (fun z ↦ (Xfn z, Yfn z)) P =
        ∑ x : ∀ j, X j, (P_X x).toReal *
          multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k)
            (hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure := by
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [multiStepUnlinkability_def, InformationTheory.condEntropyRVReal_def,
      InformationTheory.condEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hμ_sing x ℓ y, hμ_snd x y]
    by_cases hpx : (P_X x).toReal = 0
    · simp [hpx]
    · have hnum :
          ((P_X x).toReal *
            (((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
              (fun z ↦ (L z, Yfn z))).snd.real {y})) /
          ((P_X x).toReal *
            ((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
              (fun z ↦ (L z, Yfn z))).real {(ℓ, y)}) =
          (((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
            (fun z ↦ (L z, Yfn z))).snd.real {y}) /
          ((hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure.map
            (fun z ↦ (L z, Yfn z))).real {(ℓ, y)} :=
        mul_div_mul_left _ _ hpx
      rw [hnum]
      ring
  have hp_sum : ∑ x : ∀ j, X j, (P_X x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ P_X.apply_ne_top x)]
    have h1 : (∑' x : ∀ j, X j, P_X x) = 1 := P_X.tsum_coe
    rw [tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h1
    rw [h1, ENNReal.toReal_one]
  have hterm_ge : ∀ x : ∀ j, X j,
      rationalLowerBoundSteps embed hφ0 hφ1 emit ≤
        multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k)
          (hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure := by
    intro x
    rw [hmmJointPMF_pure_multiStepUnlinkability]
    exact rationalLowerBoundSteps_le_sum embed hφ0 hφ1 emit (fun k ↦ PMF.pure (x k))
  calc rationalLowerBoundSteps embed hφ0 hφ1 emit
      = ∑ x : ∀ j, X j, (P_X x).toReal * rationalLowerBoundSteps embed hφ0 hφ1 emit := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
    _ ≤ ∑ x : ∀ j, X j, (P_X x).toReal *
          multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k)
            (hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hterm_ge x) ENNReal.toReal_nonneg
    _ = InformationTheory.condEntropyRVReal L (fun z ↦ (Xfn z, Yfn z)) P := hcond_eq.symm
    _ ≤ multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k) P := hcond_le

/-- Specialization of `rationalLowerBoundSteps_le_multiStepUnlinkability` to a time-homogeneous
Markov hidden-state trajectory `markovChainPMF m ρ₀ T`. -/
theorem rationalLowerBoundSteps_le_multiStepUnlinkability_markov {m : ℕ} {X₀ : Type*}
    [Fintype X₀] [Nonempty X₀] [MeasurableSpace X₀] [MeasurableSingletonClass X₀]
    (embed : Fin m → X₀ → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (ρ₀ : PMF X₀)
    (T : X₀ → PMF X₀) (emit : Fin m → E × E → PMF Y) :
    rationalLowerBoundSteps embed hφ0 hφ1 emit ≤
      multiStepUnlinkability
        (fun k (z : (Fin m → X₀) × (Fin m → OriginLabel) × (Fin m → Y)) ↦ z.2.1 k)
        (fun k z ↦ z.2.2 k)
        (hmmJointPMF embed hφ0 hφ1 (markovChainPMF m ρ₀ T) emit).toMeasure :=
  rationalLowerBoundSteps_le_multiStepUnlinkability embed hφ0 hφ1 (markovChainPMF m ρ₀ T) emit

/-- Exact attainment of `rationalLowerBoundSteps` in the full multi-step HMM model
`hmmJointPMF` by a deterministic worst-case hidden trajectory `PMF.pure x`
(`cor:dist_dg_01`, `eqn:WC_cond_01`). -/
theorem exists_degenerate_hmm_eq_rationalLowerBoundSteps {m : ℕ} {X : Fin m → Type*}
    [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] [∀ k, MeasurableSpace (X k)]
    [∀ k, MeasurableSingletonClass (X k)] (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (emit : Fin m → E × E → PMF Y) :
    ∃ x : ∀ k : Fin m, X k,
      multiStepUnlinkability
        (fun k (z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) ↦ z.2.1 k)
        (fun k z ↦ z.2.2 k)
        (hmmJointPMF embed hφ0 hφ1 (PMF.pure x) emit).toMeasure =
      rationalLowerBoundSteps embed hφ0 hφ1 emit := by
  obtain ⟨x, hx⟩ := exists_degenerate_seq_eq_rationalLowerBoundSteps embed hφ0 hφ1 emit
  refine ⟨x, ?_⟩
  rw [hmmJointPMF_pure_multiStepUnlinkability]
  exact hx

end SimplexMinimization

end Papers.arxiv_2301_04130
