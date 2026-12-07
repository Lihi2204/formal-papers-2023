module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhankar Mondal, M. Thamban Nair, "A
   source identification problem in a bi-parabolic equation: convergence rates and some optimal
   results", arXiv:2304.08035 (v2), https://arxiv.org/abs/2304.08035v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08035.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Assumption on $\psi$, Modal Eigenvalue Lower Bound, and Conditional Stability Estimate

Formalization of Section 3 of Subhankar Mondal and M. Thamban Nair,
*A source identification problem in a bi-parabolic equation: convergence rates and some optimal
results* (`arXiv:2304.08035v2`).

## Main declarations

- `AssumptionMain`, `fixed_sign_and_assumptionMain_of_abs_ge`, `assumptionMain_id_one`,
  `PiecewiseAssumptionMain`, `AssumptionMain.toPiecewise`
- `examplePsi`, `continuous_examplePsi`, `not_differentiableWithinAt_examplePsi_Icc`,
  `not_differentiableAt_examplePsi_pi_div_two`, `not_assumptionMain_examplePsi`,
  `piecewiseAssumptionMain_examplePsi`, `signChangeBound_eq_mul_and_lt`, `smoothSignChangePsi`,
  `contDiff_smoothSignChangePsi`, `assumptionMain_smoothSignChangePsi`
- `exists_modalEigenvalue_lower_bound_of_piecewise`, `modalEigenvalue_ne_zero_of_piecewise`,
  `exists_modalEigenvalue_lower_bound`, `modalEigenvalue_ne_zero`
- `sourceSet`, `conditional_stability_estimate`, `conditional_stability_estimate_of_piecewise`,
  `conditional_stability_estimate_of_assumptionMain`, `exists_unitSquareDomain_stability_witness`

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v2`),
Section 3 (lines 337–454):
- Assumption 3.1 and Remark 3.2:
  `AssumptionMain`, `PiecewiseAssumptionMain`, `AssumptionMain.toPiecewise`,
  `fixed_sign_and_assumptionMain_of_abs_ge`, `assumptionMain_id_one`.
- Example 3.3 and Remark 3.4: `examplePsi`, `continuous_examplePsi`,
  `not_differentiableAt_examplePsi_pi_div_two`, `not_differentiableWithinAt_examplePsi_Icc`,
  `not_assumptionMain_examplePsi`, `piecewiseAssumptionMain_examplePsi`,
  `signChangeBound_eq_mul_and_lt`, `smoothSignChangePsi`, `contDiff_smoothSignChangePsi`,
  `assumptionMain_smoothSignChangePsi`.
- Theorem 3.5:
  `exists_modalEigenvalue_lower_bound_of_piecewise`, `modalEigenvalue_ne_zero_of_piecewise`,
  `exists_modalEigenvalue_lower_bound`, `modalEigenvalue_ne_zero`.
- Source set (equation (3.1)) and Theorem 3.6:
  `sourceSet`, `conditional_stability_estimate`, `conditional_stability_estimate_of_piecewise`,
  `conditional_stability_estimate_of_assumptionMain`.

## Formalization Notes

- **Example 3.3 differentiability corner at $\pi / 2$** (lines 350–356): `examplePsi` has
  one-sided derivatives $-\frac{1}{48\sqrt{2}}$ and $-1$ at $\pi/2$
  (`not_differentiableAt_examplePsi_pi_div_two`, `not_assumptionMain_examplePsi`), satisfies
  `PiecewiseAssumptionMain` (`piecewiseAssumptionMain_examplePsi`), and `smoothSignChangePsi`
  inhabits literal `AssumptionMain` (`assumptionMain_smoothSignChangePsi`).
-/

public section

namespace Papers.arxiv_2304_08035

open DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Main Assumption on $\psi$ and Piecewise Generalization -/

section Assumptions

/-- Main assumption on the time-dependent source profile $\psi : \mathbb{R} \to \mathbb{R}$ over
$[0, \tau]$: there exist $\tau_0 \in [0, \tau)$ and $\kappa_1 > 0$ with $|\psi(t)| \ge \kappa_1$ on
$[\tau_0, \tau]$, and either (i) $\psi$ does not change sign on $[0, \tau]$ or (ii) $\psi$ changes
sign, is differentiable within $[0, \tau]$ with derivative bounded by some $\kappa_2 > 0$, and
satisfies $|\psi(t)| \le \frac{(\tau - \tau_0)^2 \kappa_1}{4 \tau \tau_0}$ whenever
$\psi(t)\psi(\tau) \le 0$. -/
def AssumptionMain (ψ : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∃ τ₀ ∈ Set.Ico 0 τ, ∃ κ₁ > 0,
    (∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|) ∧
    (((∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0)) ∨
      ((∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0) ∧
        ∃ ψ' : ℝ → ℝ, ∃ κ₂ > 0,
          (∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt ψ (ψ' t) (Set.Icc 0 τ) t ∧ |ψ' t| ≤ κ₂) ∧
          ∀ t ∈ Set.Icc 0 τ, ψ t * ψ τ ≤ 0 → |ψ t| ≤ (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀)))

/-- Definitional expansion of `AssumptionMain`. -/
theorem assumptionMain_def (ψ : ℝ → ℝ) (τ : ℝ) :
    AssumptionMain ψ τ ↔
      ∃ τ₀ ∈ Set.Ico 0 τ, ∃ κ₁ > 0,
        (∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|) ∧
        (((∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0)) ∨
          ((∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0) ∧
            ∃ ψ' : ℝ → ℝ, ∃ κ₂ > 0,
              (∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt ψ (ψ' t) (Set.Icc 0 τ) t ∧ |ψ' t| ≤ κ₂) ∧
              ∀ t ∈ Set.Icc 0 τ, ψ t * ψ τ ≤ 0 →
                |ψ t| ≤ (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀))) := by
  unfold AssumptionMain; rfl

/-- Any function satisfying `AssumptionMain ψ τ` has strictly positive final time `0 < τ`. -/
theorem AssumptionMain.pos_tau {ψ : ℝ → ℝ} {τ : ℝ} (h : AssumptionMain ψ τ) : 0 < τ := by
  obtain ⟨τ₀, hτ₀, -⟩ := h
  exact lt_of_le_of_lt hτ₀.1 hτ₀.2

/-- Constructor for `AssumptionMain` in the nonnegative fixed-sign case. -/
theorem assumptionMain_of_nonneg {ψ : ℝ → ℝ} {τ τ₀ κ₁ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Ico 0 τ) (hκ₁ : 0 < κ₁)
    (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|)
    (hnonneg : ∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) :
    AssumptionMain ψ τ :=
  ⟨τ₀, hτ₀, κ₁, hκ₁, hlow, Or.inl (Or.inl hnonneg)⟩

/-- Constructor for `AssumptionMain` in the nonpositive fixed-sign case. -/
theorem assumptionMain_of_nonpos {ψ : ℝ → ℝ} {τ τ₀ κ₁ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Ico 0 τ) (hκ₁ : 0 < κ₁)
    (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|)
    (hnonpos : ∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0) :
    AssumptionMain ψ τ :=
  ⟨τ₀, hτ₀, κ₁, hκ₁, hlow, Or.inl (Or.inr hnonpos)⟩

private lemma fixed_sign_of_not_sign_change {ψ : ℝ → ℝ} {τ : ℝ}
    (hnot : ¬ ∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0) :
    (∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0) := by
  have hmul : ∀ s ∈ Set.Icc 0 τ, ∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ s * ψ t := fun s hs t ht ↦ by
    by_contra hlt
    exact hnot ⟨s, hs, t, ht, not_le.mp hlt⟩
  by_cases hpos : ∃ s ∈ Set.Icc 0 τ, 0 < ψ s
  · left
    obtain ⟨s, hs, hspos⟩ := hpos
    exact fun t ht ↦ (mul_nonneg_iff_of_pos_left hspos).mp (hmul s hs t ht)
  · right
    push Not at hpos
    exact hpos

/-- Any continuous function with $|\psi(t)| \ge \kappa_1 > 0$ on all of $[0, \tau]$ ($\tau > 0$)
has fixed strict sign on $[0, \tau]$ and satisfies `AssumptionMain ψ τ` with $\tau_0 = 0$. -/
theorem fixed_sign_and_assumptionMain_of_abs_ge {ψ : ℝ → ℝ} {τ κ₁ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hκ₁ : 0 < κ₁)
    (hlow : ∀ t ∈ Set.Icc 0 τ, κ₁ ≤ |ψ t|) :
    ((∀ t ∈ Set.Icc 0 τ, 0 < ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t < 0)) ∧
      AssumptionMain ψ τ := by
  have hnot : ¬ ∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0 := by
    rintro ⟨s, hs, t, ht, hst⟩
    have h1 : ∀ {x y : ℝ}, x ∈ Set.Icc 0 τ → y ∈ Set.Icc 0 τ → x ≤ y → ψ x ≤ 0 → 0 ≤ ψ y →
        False := fun hx hy hxy hfx hfy ↦ by
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxy
        (hψ.mono (Set.Icc_subset_Icc hx.1 hy.2)) ⟨hfx, hfy⟩
      have hge := hlow c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
      rw [hc0, abs_zero] at hge; linarith
    have h2 : ∀ {x y : ℝ}, x ∈ Set.Icc 0 τ → y ∈ Set.Icc 0 τ → x ≤ y → ψ y ≤ 0 → 0 ≤ ψ x →
        False := fun hx hy hxy hfy hfx ↦ by
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy
        (hψ.mono (Set.Icc_subset_Icc hx.1 hy.2)) ⟨hfy, hfx⟩
      have hge := hlow c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
      rw [hc0, abs_zero] at hge; linarith
    rcases mul_neg_iff.mp hst with ⟨hs_pos, ht_neg⟩ | ⟨hs_neg, ht_pos⟩
    · rcases le_total s t with hle | hle
      · exact h2 hs ht hle ht_neg.le hs_pos.le
      · exact h1 ht hs hle ht_neg.le hs_pos.le
    · rcases le_total s t with hle | hle
      · exact h1 hs ht hle hs_neg.le ht_pos.le
      · exact h2 ht hs hle hs_neg.le ht_pos.le
  rcases fixed_sign_of_not_sign_change hnot with hpos | hneg
  · have hpos' : ∀ t ∈ Set.Icc 0 τ, 0 < ψ t := fun t ht ↦ by
      have hge := hlow t ht; rw [abs_of_nonneg (hpos t ht)] at hge; linarith
    exact ⟨Or.inl hpos', assumptionMain_of_nonneg ⟨le_rfl, hτ⟩ hκ₁ hlow hpos⟩
  · have hneg' : ∀ t ∈ Set.Icc 0 τ, ψ t < 0 := fun t ht ↦ by
      have hge := hlow t ht; rw [abs_of_nonpos (hneg t ht)] at hge; linarith
    exact ⟨Or.inr hneg', assumptionMain_of_nonpos ⟨le_rfl, hτ⟩ hκ₁ hlow hneg⟩

/-- The profile $\psi(t) = t$ on $[0, 1]$ vanishes at $t = 0$ (failing global lower boundedness)
yet satisfies `AssumptionMain id 1` with $\tau_0 = 1/2$ and $\kappa_1 = 1/2$. -/
theorem assumptionMain_id_one :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (id t : ℝ) = 0) ∧ AssumptionMain id 1 :=
  ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
    assumptionMain_of_nonneg (τ₀ := 1 / 2) (κ₁ := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (fun t ht ↦ by rw [id_eq, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]; exact ht.1)
      fun _ ht ↦ ht.1⟩

/-- Constructor for `AssumptionMain` when $\psi$ is everywhere differentiable on $[0, \tau]$ with
bounded derivative and satisfies the sign-change smallness bound on $I_{\mathrm{sc}}$. -/
theorem assumptionMain_of_differentiableAt {ψ : ℝ → ℝ} {τ τ₀ κ₁ κ₂ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Ico 0 τ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|)
    (hderiv : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ ψ t ∧ |deriv ψ t| ≤ κ₂)
    (hbound : ∀ t ∈ Set.Icc 0 τ, ψ t * ψ τ ≤ 0 → |ψ t| ≤ (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀)) :
    AssumptionMain ψ τ := by
  by_cases hsign : ∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0
  · exact ⟨τ₀, hτ₀, κ₁, hκ₁, hlow, Or.inr ⟨hsign, deriv ψ, κ₂, hκ₂,
      (fun t ht ↦ ⟨(hderiv t ht).1.hasDerivAt.hasDerivWithinAt, (hderiv t ht).2⟩), hbound⟩⟩
  · exact ⟨τ₀, hτ₀, κ₁, hκ₁, hlow, Or.inl (fixed_sign_of_not_sign_change hsign)⟩

/-- Negating $\psi$ preserves `AssumptionMain`. -/
theorem AssumptionMain.neg {ψ : ℝ → ℝ} {τ : ℝ} (h : AssumptionMain ψ τ) :
    AssumptionMain (fun t ↦ -ψ t) τ := by
  obtain ⟨τ₀, hτ₀, κ₁, hκ₁, hlow, hcases⟩ := h
  refine ⟨τ₀, hτ₀, κ₁, hκ₁, fun t ht ↦ by simpa only [abs_neg] using hlow t ht, ?_⟩
  rcases hcases with (hpos | hneg) | ⟨⟨s, hs, t, ht, hst⟩, ψ', κ₂, hκ₂, hderiv, hbound⟩
  · exact Or.inl (Or.inr fun t ht ↦ neg_nonpos.mpr (hpos t ht))
  · exact Or.inl (Or.inl fun t ht ↦ neg_nonneg.mpr (hneg t ht))
  · refine Or.inr ⟨⟨s, hs, t, ht, by simpa only [neg_mul_neg] using hst⟩,
      (fun r ↦ -ψ' r), κ₂, hκ₂, ?_, ?_⟩
    · exact fun r hr ↦ ⟨(hderiv r hr).1.neg, by simpa only [abs_neg] using (hderiv r hr).2⟩
    · intro r hr hrτ
      rw [neg_mul_neg] at hrτ
      simpa only [abs_neg] using hbound r hr hrτ

/-- `AssumptionMain` is invariant under negation of $\psi$. -/
@[simp]
theorem assumptionMain_neg_iff (ψ : ℝ → ℝ) (τ : ℝ) :
    AssumptionMain (fun t ↦ -ψ t) τ ↔ AssumptionMain ψ τ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, AssumptionMain.neg⟩

/-- Piecewise-differentiable relaxation of `AssumptionMain`: $\psi$ is continuous on $[0, \tau]$,
bounded below by $\kappa_1 > 0$ on $[\tau_0, \tau]$ for some $\tau_0 \in [0, \tau)$, and either
has fixed sign on $[0, \tau]$ or changes sign, is differentiable on $[0, t_{\mathrm{split}}]$ and
$[t_{\mathrm{split}}, \tau]$ for a split point $t_{\mathrm{split}} \in [0, \tau]$ with piece
derivatives bounded by $\kappa_2 > 0$, and satisfies the $I_{\mathrm{sc}}$ bound
$|\psi(t)| \le \frac{(\tau - \tau_0)^2 \kappa_1}{4 \tau \tau_0}$. -/
def PiecewiseAssumptionMain (ψ : ℝ → ℝ) (τ : ℝ) : Prop :=
  ContinuousOn ψ (Set.Icc 0 τ) ∧
    ∃ τ₀ ∈ Set.Ico 0 τ, ∃ κ₁ > 0,
      (∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|) ∧
      (((∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0)) ∨
        ((∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0) ∧
          ∃ t_split ∈ Set.Icc 0 τ, ∃ ψ'₁ ψ'₂ : ℝ → ℝ, ∃ κ₂ > 0,
            (∀ t ∈ Set.Icc 0 t_split,
              HasDerivWithinAt ψ (ψ'₁ t) (Set.Icc 0 t_split) t ∧ |ψ'₁ t| ≤ κ₂) ∧
            (∀ t ∈ Set.Icc t_split τ,
              HasDerivWithinAt ψ (ψ'₂ t) (Set.Icc t_split τ) t ∧ |ψ'₂ t| ≤ κ₂) ∧
            ∀ t ∈ Set.Icc 0 τ, ψ t * ψ τ ≤ 0 → |ψ t| ≤ (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀)))

/-- Definitional expansion of `PiecewiseAssumptionMain`. -/
theorem piecewiseAssumptionMain_def (ψ : ℝ → ℝ) (τ : ℝ) :
    PiecewiseAssumptionMain ψ τ ↔
      ContinuousOn ψ (Set.Icc 0 τ) ∧
        ∃ τ₀ ∈ Set.Ico 0 τ, ∃ κ₁ > 0,
          (∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|) ∧
          (((∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0)) ∨
            ((∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0) ∧
              ∃ t_split ∈ Set.Icc 0 τ, ∃ ψ'₁ ψ'₂ : ℝ → ℝ, ∃ κ₂ > 0,
                (∀ t ∈ Set.Icc 0 t_split,
                  HasDerivWithinAt ψ (ψ'₁ t) (Set.Icc 0 t_split) t ∧ |ψ'₁ t| ≤ κ₂) ∧
                (∀ t ∈ Set.Icc t_split τ,
                  HasDerivWithinAt ψ (ψ'₂ t) (Set.Icc t_split τ) t ∧ |ψ'₂ t| ≤ κ₂) ∧
                ∀ t ∈ Set.Icc 0 τ, ψ t * ψ τ ≤ 0 →
                  |ψ t| ≤ (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀))) := by
  unfold PiecewiseAssumptionMain; rfl

/-- `PiecewiseAssumptionMain ψ τ` implies continuity of $\psi$ on $[0, \tau]$. -/
theorem PiecewiseAssumptionMain.continuousOn {ψ : ℝ → ℝ} {τ : ℝ}
    (h : PiecewiseAssumptionMain ψ τ) : ContinuousOn ψ (Set.Icc 0 τ) :=
  h.1

/-- Any function satisfying `PiecewiseAssumptionMain ψ τ` has `0 < τ`. -/
theorem PiecewiseAssumptionMain.pos_tau {ψ : ℝ → ℝ} {τ : ℝ}
    (h : PiecewiseAssumptionMain ψ τ) : 0 < τ := by
  obtain ⟨-, τ₀, hτ₀, -⟩ := h
  exact lt_of_le_of_lt hτ₀.1 hτ₀.2

/-- Negating $\psi$ preserves `PiecewiseAssumptionMain`. -/
theorem PiecewiseAssumptionMain.neg {ψ : ℝ → ℝ} {τ : ℝ}
    (h : PiecewiseAssumptionMain ψ τ) : PiecewiseAssumptionMain (fun t ↦ -ψ t) τ := by
  obtain ⟨hcont, τ₀, hτ₀, κ₁, hκ₁, hlow, hcases⟩ := h
  refine ⟨hcont.neg, τ₀, hτ₀, κ₁, hκ₁, fun t ht ↦ by simpa only [abs_neg] using hlow t ht, ?_⟩
  rcases hcases with (hpos | hneg) |
      ⟨⟨s, hs, t, ht, hst⟩, t_split, hsplit, ψ'₁, ψ'₂, κ₂, hκ₂, hd₁, hd₂, hbound⟩
  · exact Or.inl (Or.inr fun t ht ↦ neg_nonpos.mpr (hpos t ht))
  · exact Or.inl (Or.inl fun t ht ↦ neg_nonneg.mpr (hneg t ht))
  · refine Or.inr ⟨⟨s, hs, t, ht, by simpa only [neg_mul_neg] using hst⟩, t_split, hsplit,
      (fun r ↦ -ψ'₁ r), (fun r ↦ -ψ'₂ r), κ₂, hκ₂, ?_, ?_, ?_⟩
    · exact fun r hr ↦ ⟨(hd₁ r hr).1.neg, by simpa only [abs_neg] using (hd₁ r hr).2⟩
    · exact fun r hr ↦ ⟨(hd₂ r hr).1.neg, by simpa only [abs_neg] using (hd₂ r hr).2⟩
    · intro r hr hrτ
      rw [neg_mul_neg] at hrτ
      simpa only [abs_neg] using hbound r hr hrτ

/-- `PiecewiseAssumptionMain` is invariant under negation of $\psi$. -/
@[simp]
theorem piecewiseAssumptionMain_neg_iff (ψ : ℝ → ℝ) (τ : ℝ) :
    PiecewiseAssumptionMain (fun t ↦ -ψ t) τ ↔ PiecewiseAssumptionMain ψ τ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, PiecewiseAssumptionMain.neg⟩

/-- Any continuous function satisfying literal `AssumptionMain ψ τ` satisfies
`PiecewiseAssumptionMain ψ τ` by taking `t_split = 0`. -/
theorem AssumptionMain.toPiecewise {ψ : ℝ → ℝ} {τ : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (h : AssumptionMain ψ τ) :
    PiecewiseAssumptionMain ψ τ := by
  obtain ⟨τ₀, hτ₀, κ₁, hκ₁, hlow, hcases⟩ := h
  have hτ_pos : 0 < τ := lt_of_le_of_lt hτ₀.1 hτ₀.2
  refine ⟨hψ, τ₀, hτ₀, κ₁, hκ₁, hlow, ?_⟩
  rcases hcases with hfixed | ⟨hsign, ψ', κ₂, hκ₂, hderiv, hbound⟩
  · exact Or.inl hfixed
  · refine Or.inr ⟨hsign, 0, ⟨le_rfl, hτ_pos.le⟩, ψ', ψ', κ₂, hκ₂, ?_, hderiv, hbound⟩
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 τ := ⟨ht.1, ht.2.trans hτ_pos.le⟩
    exact ⟨(hderiv t ht_icc).1.mono (Set.Icc_subset_Icc_right hτ_pos.le), (hderiv t ht_icc).2⟩

end Assumptions

/-! ### 2. Piecewise Cosine Profile, Corner Disproof, and $C^\infty$ Witness -/

section Examples

/-- Piecewise cosine profile on $[0, \pi]$:
$\psi(t) = \frac{1}{48\sqrt{2}} \cos t$ for $t \le \pi/2$ and $\psi(t) = \cos t$ for $t > \pi/2$.
-/
noncomputable def examplePsi (t : ℝ) : ℝ :=
  if t ≤ Real.pi / 2 then (1 / (48 * Real.sqrt 2)) * Real.cos t else Real.cos t

/-- Definitional expansion of `examplePsi`. -/
theorem examplePsi_def (t : ℝ) :
    examplePsi t =
      if t ≤ Real.pi / 2 then (1 / (48 * Real.sqrt 2)) * Real.cos t else Real.cos t := by
  unfold examplePsi; rfl

/-- Evaluation of `examplePsi` on $(-\infty, \pi/2]$. -/
@[simp]
theorem examplePsi_of_le {t : ℝ} (ht : t ≤ Real.pi / 2) :
    examplePsi t = (1 / (48 * Real.sqrt 2)) * Real.cos t := by
  simp [examplePsi_def, ht]

/-- Evaluation of `examplePsi` on $(\pi/2, \infty)$. -/
@[simp]
theorem examplePsi_of_gt {t : ℝ} (ht : Real.pi / 2 < t) :
    examplePsi t = Real.cos t := by
  simp [examplePsi_def, not_le.mpr ht]

/-- Value of `examplePsi` at the corner $t = \pi/2$. -/
theorem examplePsi_pi_div_two : examplePsi (Real.pi / 2) = 0 := by
  rw [examplePsi_of_le le_rfl, Real.cos_pi_div_two, mul_zero]

/-- Continuity of `examplePsi` on $\mathbb{R}$. -/
theorem continuous_examplePsi : Continuous examplePsi :=
  Continuous.if_le (continuous_const.mul Real.continuous_cos) Real.continuous_cos
    continuous_id continuous_const fun _ ht ↦ by rw [ht, Real.cos_pi_div_two, mul_zero]

private lemma examplePsi_eqOn_left :
    Set.EqOn examplePsi (fun t ↦ (1 / (48 * Real.sqrt 2)) * Real.cos t)
      (Set.Icc 0 (Real.pi / 2)) :=
  fun _ ht ↦ examplePsi_of_le ht.2

private lemma examplePsi_eqOn_right :
    Set.EqOn examplePsi Real.cos (Set.Icc (Real.pi / 2) Real.pi) := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [examplePsi_pi_div_two, Real.cos_pi_div_two]
  · exact examplePsi_of_gt hgt

/-- `examplePsi` is not differentiable within $[0, \pi]$ at $t = \pi/2$: its left derivative is
$-1 / (48\sqrt{2})$ while its right derivative is $-1$. -/
theorem not_differentiableWithinAt_examplePsi_Icc :
    ¬ DifferentiableWithinAt ℝ examplePsi (Set.Icc 0 Real.pi) (Real.pi / 2) := by
  intro hdiff
  let d : ℝ := derivWithin examplePsi (Set.Icc 0 Real.pi) (Real.pi / 2)
  have hd : HasDerivWithinAt examplePsi d (Set.Icc 0 Real.pi) (Real.pi / 2) :=
    hdiff.hasDerivWithinAt
  have hpi2_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hpi2_lt : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hc_left :
      HasDerivWithinAt (fun t ↦ (1 / (48 * Real.sqrt 2)) * Real.cos t)
        (-(1 / (48 * Real.sqrt 2))) (Set.Icc 0 (Real.pi / 2)) (Real.pi / 2) := by
    have h0 : HasDerivWithinAt (fun t ↦ (1 / (48 * Real.sqrt 2)) * Real.cos t)
        ((1 / (48 * Real.sqrt 2)) * -Real.sin (Real.pi / 2))
        (Set.Icc 0 (Real.pi / 2)) (Real.pi / 2) :=
      ((Real.hasDerivAt_cos (Real.pi / 2)).const_mul (1 / (48 * Real.sqrt 2))).hasDerivWithinAt
    simpa only [Real.sin_pi_div_two, mul_neg, mul_one] using h0
  have he_left : HasDerivWithinAt examplePsi (-(1 / (48 * Real.sqrt 2)))
      (Set.Icc 0 (Real.pi / 2)) (Real.pi / 2) :=
    hc_left.congr examplePsi_eqOn_left (examplePsi_eqOn_left ⟨hpi2_pos.le, le_rfl⟩)
  have he_right : HasDerivWithinAt examplePsi (-1) (Set.Icc (Real.pi / 2) Real.pi) (Real.pi / 2) :=
    ((by simpa only [Real.sin_pi_div_two] using
      (Real.hasDerivAt_cos (Real.pi / 2)).hasDerivWithinAt :
      HasDerivWithinAt Real.cos (-1) (Set.Icc (Real.pi / 2) Real.pi) (Real.pi / 2))).congr
      examplePsi_eqOn_right (examplePsi_eqOn_right ⟨le_rfl, hpi2_lt.le⟩)
  have hu_left := uniqueDiffOn_Icc hpi2_pos (Real.pi / 2) ⟨hpi2_pos.le, le_rfl⟩
  have hu_right := uniqueDiffOn_Icc hpi2_lt (Real.pi / 2) ⟨le_rfl, hpi2_lt.le⟩
  have h1 : d = -(1 / (48 * Real.sqrt 2)) :=
    ((hd.mono (Set.Icc_subset_Icc_right hpi2_lt.le)).derivWithin hu_left).symm.trans
      (he_left.derivWithin hu_left)
  have h2 : d = -1 :=
    ((hd.mono (Set.Icc_subset_Icc_left hpi2_pos.le)).derivWithin hu_right).symm.trans
      (he_right.derivWithin hu_right)
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hlt : 1 / (48 * Real.sqrt 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- `examplePsi` is not differentiable at $t = \pi/2$. -/
theorem not_differentiableAt_examplePsi_pi_div_two :
    ¬ DifferentiableAt ℝ examplePsi (Real.pi / 2) :=
  fun h ↦ not_differentiableWithinAt_examplePsi_Icc h.differentiableWithinAt

/-- `examplePsi` fails literal `AssumptionMain` on $[0, \pi]$ because it changes sign and is not
differentiable at $\pi / 2$. -/
theorem not_assumptionMain_examplePsi : ¬ AssumptionMain examplePsi Real.pi := by
  intro h
  obtain ⟨_, _, _, _, _, hcases⟩ := h
  rcases hcases with (hpos | hneg) | ⟨_, ψ', _, _, hderiv, _⟩
  · have hpi := hpos Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    rw [examplePsi_of_gt (half_lt_self Real.pi_pos), Real.cos_pi] at hpi
    linarith
  · have h0 := hneg 0 ⟨le_rfl, Real.pi_pos.le⟩
    rw [examplePsi_of_le (half_pos Real.pi_pos).le, Real.cos_zero, mul_one] at h0
    have hpos : 0 < 1 / (48 * Real.sqrt 2) := by positivity
    linarith
  · have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨(half_pos Real.pi_pos).le, (half_lt_self Real.pi_pos).le⟩
    exact not_differentiableWithinAt_examplePsi_Icc
      (hderiv (Real.pi / 2) hpi2).1.differentiableWithinAt

/-- The piecewise cosine profile `examplePsi` satisfies `PiecewiseAssumptionMain` on $[0, \pi]$
with $t_{\mathrm{split}} = \pi/2$, $\tau_0 = 3\pi/4$, $\kappa_1 = 1 / \sqrt{2}$, $\kappa_2 = 1$,
and $M = 1 / (48\sqrt{2})$. -/
theorem piecewiseAssumptionMain_examplePsi : PiecewiseAssumptionMain examplePsi Real.pi := by
  refine ⟨continuous_examplePsi.continuousOn, 3 * Real.pi / 4,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, 1 / Real.sqrt 2, by positivity,
    ?_, Or.inr ⟨⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩,
      Real.pi / 2, ⟨(half_pos Real.pi_pos).le, (half_lt_self Real.pi_pos).le⟩,
      (fun t ↦ -(1 / (48 * Real.sqrt 2)) * Real.sin t), (fun t ↦ -Real.sin t), 1, zero_lt_one,
      ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [examplePsi_of_gt (by linarith [ht.1, Real.pi_pos])]
    have hcos_le : Real.cos t ≤ Real.cos (3 * Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩ ht.1
    have hcos_eval : Real.cos (3 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr two_pos]
      linarith [hsq]
    have hneg : Real.cos t ≤ -(1 / Real.sqrt 2) := hcos_le.trans_eq hcos_eval
    have hneg_lt : Real.cos t < 0 :=
      lt_of_le_of_lt hneg (neg_neg_of_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)))
    rw [abs_of_neg hneg_lt]
    linarith
  · rw [examplePsi_of_le (half_pos Real.pi_pos).le,
      examplePsi_of_gt (half_lt_self Real.pi_pos), Real.cos_zero, Real.cos_pi, mul_one]
    have hpos : 0 < 1 / (48 * Real.sqrt 2) := by positivity
    linarith
  · intro t ht
    have h0 : HasDerivWithinAt (fun x ↦ (1 / (48 * Real.sqrt 2)) * Real.cos x)
        ((1 / (48 * Real.sqrt 2)) * -Real.sin t) (Set.Icc 0 (Real.pi / 2)) t :=
      ((Real.hasDerivAt_cos t).const_mul (1 / (48 * Real.sqrt 2))).hasDerivWithinAt
    have h1 :
        HasDerivWithinAt (fun x ↦ (1 / (48 * Real.sqrt 2)) * Real.cos x)
          (-(1 / (48 * Real.sqrt 2)) * Real.sin t) (Set.Icc 0 (Real.pi / 2)) t := by
      simpa only [mul_neg, neg_mul] using h0
    refine ⟨h1.congr examplePsi_eqOn_left (examplePsi_eqOn_left ht), ?_⟩
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hc : 1 / (48 * Real.sqrt 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul hc (Real.abs_sin_le_one t) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro t ht
    refine ⟨((Real.hasDerivAt_cos t).hasDerivWithinAt).congr
      examplePsi_eqOn_right (examplePsi_eqOn_right ht), ?_⟩
    rw [abs_neg]
    exact Real.abs_sin_le_one t
  · intro t ht hsc
    have ht_le : t ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      rw [examplePsi_of_gt hgt, examplePsi_of_gt (half_lt_self Real.pi_pos), Real.cos_pi] at hsc
      have hcos_neg : Real.cos t < 0 := by
        have hlt := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], ht.2⟩ hgt
        simpa only [Real.cos_pi_div_two] using hlt
      nlinarith
    rw [examplePsi_of_le ht_le]
    have hcos_nonneg : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht_le⟩
    rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg hcos_nonneg]
    have hM :
        (Real.pi - 3 * Real.pi / 4) ^ 2 * (1 / Real.sqrt 2) /
          (4 * Real.pi * (3 * Real.pi / 4)) = 1 / (48 * Real.sqrt 2) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hM]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one t)

/-- Relation between the bi-parabolic sign-change threshold
$M = \frac{(\tau - \tau_0)^2 \kappa_1}{4 \tau \tau_0}$ and the fractional-parabolic threshold
$M_0 = \frac{(\tau - \tau_0) \kappa_1}{\tau_0}$: $M = \frac{\tau - \tau_0}{4 \tau} M_0 < M_0$
whenever $0 < \tau_0 < \tau$ and $\kappa_1 > 0$. -/
theorem signChangeBound_eq_mul_and_lt {τ τ₀ κ₁ : ℝ}
    (hτ₀_pos : 0 < τ₀) (hτ₀_lt : τ₀ < τ) (hκ₁ : 0 < κ₁) :
    let M : ℝ := (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀)
    let M₀ : ℝ := (τ - τ₀) * κ₁ / τ₀
    M = (τ - τ₀) / (4 * τ) * M₀ ∧ M < M₀ := by
  have hτ : 0 < τ := hτ₀_pos.trans hτ₀_lt
  have hM : (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀) =
      (τ - τ₀) / (4 * τ) * ((τ - τ₀) * κ₁ / τ₀) := by
    field_simp [hτ.ne', hτ₀_pos.ne']
  have hlt1 : (τ - τ₀) / (4 * τ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hM₀_pos : 0 < (τ - τ₀) * κ₁ / τ₀ := div_pos (mul_pos (sub_pos.mpr hτ₀_lt) hκ₁) hτ₀_pos
  exact ⟨hM, hM ▸ mul_lt_of_lt_one_left hM₀_pos hlt1⟩

/-- A $C^\infty$ sign-changing source profile $\psi(t) = t^6 - \frac{1}{64}$ on $[0, 2]$, giving a
genuine smooth inhabitant of `AssumptionMain`. -/
noncomputable def smoothSignChangePsi (t : ℝ) : ℝ := t ^ 6 - 1 / 64

/-- Definitional expansion of `smoothSignChangePsi`. -/
theorem smoothSignChangePsi_def (t : ℝ) : smoothSignChangePsi t = t ^ 6 - 1 / 64 := by
  unfold smoothSignChangePsi; rfl

/-- Smoothness ($C^\infty$) of `smoothSignChangePsi`. -/
theorem contDiff_smoothSignChangePsi : ContDiff ℝ ⊤ smoothSignChangePsi := by
  unfold smoothSignChangePsi
  exact (contDiff_id.pow 6).sub contDiff_const

/-- `smoothSignChangePsi` satisfies literal `AssumptionMain` on $[0, 2]$ with
$\tau_0 = 3/2$, $\kappa_1 = 11$, and $\kappa_2 = 192$. -/
theorem assumptionMain_smoothSignChangePsi : AssumptionMain smoothSignChangePsi 2 := by
  refine assumptionMain_of_differentiableAt (τ₀ := 3 / 2) (κ₁ := 11) (κ₂ := 192)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro t ht
    have ht_pow : (3 / 2 : ℝ) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by norm_num) ht.1 6
    have hge : (11 : ℝ) ≤ smoothSignChangePsi t := by rw [smoothSignChangePsi_def]; linarith
    rwa [abs_of_nonneg (by linarith)]
  · intro t ht
    have hfun : smoothSignChangePsi = fun x : ℝ ↦ x ^ 6 - 1 / 64 :=
      funext smoothSignChangePsi_def
    have hd : HasDerivAt smoothSignChangePsi (6 * t ^ 5) t := by
      rw [hfun]
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using (hasDerivAt_pow 6 t).sub_const (1 / 64)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have ht0 : 0 ≤ t := ht.1
    have hnonneg : 0 ≤ 6 * t ^ 5 := by positivity
    have hp : t ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ ht0 ht.2 5
    rw [abs_of_nonneg hnonneg]
    linarith
  · intro t ht hsc
    have h2 : smoothSignChangePsi 2 = 64 - 1 / 64 := by rw [smoothSignChangePsi_def]; norm_num
    have hnonpos : smoothSignChangePsi t ≤ 0 := nonpos_of_mul_nonpos_left hsc (by linarith)
    rw [smoothSignChangePsi_def] at hnonpos ⊢
    have hpow_nonneg : 0 ≤ t ^ 6 := pow_nonneg ht.1 6
    rw [abs_of_nonpos hnonpos]
    linarith

end Examples

/-! ### 3. Lower Bound on Modal Eigenvalues $\mu_n$ (Theorem 3.5) -/

section ModalEigenvalueLowerBound

private lemma exists_zero_of_sign_change {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc a b)) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hst : ψ s * ψ t < 0) :
    ∃ c ∈ Set.Icc a b, ψ c = 0 := by
  have hmem : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → ψ x ≤ 0 → 0 ≤ ψ y →
      ∃ c ∈ Set.Icc a b, ψ c = 0 := fun hx hy hxy hfx hfy ↦ by
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hxy (hψ.mono (Set.Icc_subset_Icc hx.1 hy.2))
      ⟨hfx, hfy⟩
    exact ⟨c, ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩, hc0⟩
  have hmem' : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → ψ y ≤ 0 → 0 ≤ ψ x →
      ∃ c ∈ Set.Icc a b, ψ c = 0 := fun hx hy hxy hfy hfx ↦ by
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy (hψ.mono (Set.Icc_subset_Icc hx.1 hy.2))
      ⟨hfy, hfx⟩
    exact ⟨c, ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩, hc0⟩
  rcases mul_neg_iff.mp hst with ⟨hs_pos, ht_neg⟩ | ⟨hs_neg, ht_pos⟩
  · rcases le_total s t with hle | hle
    · exact hmem' hs ht hle ht_neg.le hs_pos.le
    · exact hmem ht hs hle ht_neg.le hs_pos.le
  · rcases le_total s t with hle | hle
    · exact hmem hs ht hle hs_neg.le ht_pos.le
    · exact hmem' ht hs hle hs_neg.le ht_pos.le

private lemma tau0_pos_of_sign_change {ψ : ℝ → ℝ} {τ τ₀ κ₁ : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hτ₀ : τ₀ ∈ Set.Ico 0 τ) (hκ₁ : 0 < κ₁)
    (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|)
    (hsign : ∃ s ∈ Set.Icc 0 τ, ∃ t ∈ Set.Icc 0 τ, ψ s * ψ t < 0) :
    0 < τ₀ := by
  by_contra hle
  have h0 : τ₀ = 0 := le_antisymm (not_lt.mp hle) hτ₀.1
  subst h0
  obtain ⟨s, hs, t, ht, hst⟩ := hsign
  obtain ⟨c, hc, hc0⟩ := exists_zero_of_sign_change hψ hs ht hst
  have hle_zero := hlow c hc; rw [hc0, abs_zero] at hle_zero; linarith

private lemma exp_ge_mul_one_add {x : ℝ} (hx : 0 ≤ x) : x * (1 + x) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  have hexp_eq : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, div_one, pow_one]; norm_num
  rw [hexp_eq] at hsum
  nlinarith [show 0 ≤ (x - 2) ^ 2 * (x + 1) + 2 by positivity]

private lemma intervalIntegrable_of_hasDerivWithinAt_bounded {ψ ψ' : ℝ → ℝ} {a b κ₂ : ℝ}
    (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ψ (ψ' t) (Set.Icc a b) t ∧ |ψ' t| ≤ κ₂) :
    IntervalIntegrable ψ' volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hae_eq : deriv ψ =ᵐ[volume.restrict (Set.Ioo a b)] ψ' :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      ((hderiv t (Set.Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
  have hae_meas : AEStronglyMeasurable ψ' (volume.restrict (Set.Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (aestronglyMeasurable_deriv ψ (volume.restrict (Set.Ioo a b))).congr hae_eq
  refine ⟨hae_meas, .restrict_of_bounded (C := max κ₂ 0) measure_Ioc_lt_top
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)⟩
  rw [Real.norm_eq_abs]
  exact (hderiv t (Set.Ioc_subset_Icc_self ht)).2.trans (le_max_left _ _)

private lemma modalKernel_tau_ibp_piece {ψ ψ' : ℝ → ℝ} {a b τ lam κ₂ : ℝ}
    (hlam : 0 < lam) (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ψ (ψ' t) (Set.Icc a b) t ∧ |ψ' t| ≤ κ₂) :
    let v : ℝ → ℝ := fun s ↦ (τ - s) * Real.exp (-(lam * (τ - s))) / lam +
      Real.exp (-(lam * (τ - s))) / lam ^ 2
    ∫ s in a..b, Real.exp (-(lam * (τ - s))) * (τ - s) * ψ s =
      ψ b * v b - ψ a * v a - ∫ s in a..b, ψ' s * v s := by
  intro v
  let v' : ℝ → ℝ := fun s ↦ Real.exp (-(lam * (τ - s))) * (τ - s)
  have hu : ∀ s ∈ Set.uIcc a b, HasDerivWithinAt ψ (ψ' s) (Set.uIcc a b) s := by
    rw [Set.uIcc_of_le hab]; exact fun s hs ↦ (hderiv s hs).1
  have hv_deriv : ∀ s ∈ Set.uIcc a b, HasDerivWithinAt v (v' s) (Set.uIcc a b) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(lam * (τ - x))) lam s :=
      (((hasDerivAt_id s).const_mul lam).sub_const (lam * τ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; ring) |>.congr_deriv (by ring)
    have hexp := hlin.exp
    have hsub : HasDerivAt (fun x : ℝ ↦ τ - x) (-1) s :=
      ((hasDerivAt_id s).const_sub τ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine (((hsub.mul hexp).div_const lam).add (hexp.div_const (lam ^ 2))).hasDerivWithinAt
      |>.congr_deriv ?_
    dsimp only [v']; field_simp [hlam.ne']; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv_deriv
    (intervalIntegrable_of_hasDerivWithinAt_bounded hab hderiv)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  exact (intervalIntegral.integral_congr fun s _ ↦ by dsimp only [v']; ring).trans hibp

private lemma modalEigenvalue_lower_case_fixed {ψ : ℝ → ℝ} {τ τ₀ κ₁ : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hτ₀ : τ₀ ∈ Set.Ico 0 τ) (hκ₁ : 0 < κ₁)
    (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|)
    (hfixed : (∀ t ∈ Set.Icc 0 τ, 0 ≤ ψ t) ∨ (∀ t ∈ Set.Icc 0 τ, ψ t ≤ 0))
    {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ) :
    ∃ C > 0, ∀ n : ℕ, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt hτ₀.1 hτ₀.2
  have hlen : 0 < τ - τ₀ := sub_pos.mpr hτ₀.2
  let C : ℝ := κ₁ * (1 - (1 + (τ - τ₀) * κ 0) * Real.exp (-((τ - τ₀) * κ 0)))
  refine ⟨C, mul_pos hκ₁ (sub_pos.mpr (oneAddMulExpNeg_lt_one hlen hκ0)), fun n ↦ ?_⟩
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  rw [modalEigenvalue_def, modalKernel_def]
  have hint_abs :
      |∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * ψ s| =
        ∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| :=
      intervalIntegral.integral_nonneg hτ_pos.le fun s hs ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hs.2)) (abs_nonneg _)
    rcases hfixed with hpos | hneg
    · have hcongr : ∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * ψ s =
          ∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hτ_pos.le] at hs; rw [abs_of_nonneg (hpos s hs)]
      rw [hcongr, abs_of_nonneg hnn]
    · have hcongr : ∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * ψ s =
          -(∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hτ_pos.le] at hs; rw [abs_of_nonpos (hneg s hs)]; ring
      rw [hcongr, abs_neg, abs_of_nonneg hnn]
  rw [hint_abs]
  have hcont_abs : ContinuousOn (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|)
      (Set.Icc 0 τ) := (Continuous.continuousOn (by fun_prop)).mul hψ.abs
  have hint_0 : IntervalIntegrable (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|)
      volume 0 τ₀ := (hcont_abs.mono (Set.uIcc_subset_Icc ⟨le_rfl, hτ_pos.le⟩
        ⟨hτ₀.1, hτ₀.2.le⟩)).intervalIntegrable
  have hint_1 : IntervalIntegrable (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|)
      volume τ₀ τ := (hcont_abs.mono (Set.uIcc_subset_Icc ⟨hτ₀.1, hτ₀.2.le⟩
        ⟨hτ_pos.le, le_rfl⟩)).intervalIntegrable
  have hhead_nn : 0 ≤ ∫ s in (0 : ℝ)..τ₀, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| :=
    intervalIntegral.integral_nonneg hτ₀.1 fun s hs ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hs.2.trans hτ₀.2.le)))
        (abs_nonneg _)
  have htail_ge :
      κ₁ * ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) ≤
        ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ₀.2.le
      ((Continuous.intervalIntegrable (by fun_prop) τ₀ τ).const_mul κ₁) hint_1 fun s hs ↦ ?_
    rw [mul_comm κ₁]
    exact mul_le_mul_of_nonneg_left (hlow s hs)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hs.2))
  have hshift :
      ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) =
        (1 - (1 + (τ - τ₀) * κ n) * Real.exp (-((τ - τ₀) * κ n))) / (κ n) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Real.exp (-(κ n * (τ - u))) * (τ - u)) τ₀ (a := 0) (b := τ - τ₀)
    have hsub : (∫ x in (0 : ℝ)..(τ - τ₀), Real.exp (-(κ n * (τ - (x + τ₀)))) * (τ - (x + τ₀))) =
        ∫ x in (0 : ℝ)..(τ - τ₀), Real.exp (-(κ n * ((τ - τ₀) - x))) * ((τ - τ₀) - x) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [show τ - (x + τ₀) = (τ - τ₀) - x by ring]
    rw [zero_add, sub_add_cancel] at hcomp
    rw [← hcomp, hsub, integral_exp_neg_mul_sub hκn (τ - τ₀), mul_comm (κ n) (τ - τ₀)]
  have hmono_bd : C ≤ κ₁ * (1 - (1 + (τ - τ₀) * κ n) * Real.exp (-((τ - τ₀) * κ n))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (oneAddMulExpNeg_le hlen hκ0.le
      (hmono (Nat.zero_le n))) 1) hκ₁.le
  calc C / (κ n) ^ 2
      ≤ κ₁ * ((1 - (1 + (τ - τ₀) * κ n) * Real.exp (-((τ - τ₀) * κ n))) / (κ n) ^ 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hmono_bd (sq_nonneg _)
    _ = κ₁ * ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) := by rw [hshift]
    _ ≤ ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| := htail_ge
    _ ≤ (∫ s in (0 : ℝ)..τ₀, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|) +
          ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| :=
        le_add_of_nonneg_left hhead_nn
    _ = ∫ s in (0 : ℝ)..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| :=
        intervalIntegral.integral_add_adjacent_intervals hint_0 hint_1

private lemma integral_I1_lower_bound {ψ : ℝ → ℝ} {τ τ₀ τ₁ lam : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hτ₀_lt : τ₀ < τ) (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < τ₀)
    (hlam : 0 < lam) :
    (τ - τ₀) * Real.exp (-(lam * (τ - τ₁))) * ∫ s in τ₁..τ₀, |ψ s| ≤
      ∫ s in τ₁..τ₀, Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s| := by
  rw [← intervalIntegral.integral_const_mul]
  have hcont_abs : ContinuousOn (fun s ↦ |ψ s|) (Set.Icc τ₁ τ₀) :=
    hψ.abs.mono (Set.Icc_subset_Icc hτ₁_nn hτ₀_lt.le)
  refine intervalIntegral.integral_mono_on hτ₁_lt.le
    ((hcont_abs.intervalIntegrable_of_Icc hτ₁_lt.le).const_mul _)
    (((Continuous.continuousOn (by fun_prop)).mul hcont_abs).intervalIntegrable_of_Icc hτ₁_lt.le)
    fun s hs ↦ ?_
  have hexp : Real.exp (-(lam * (τ - τ₁))) ≤ Real.exp (-(lam * (τ - s))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 τ) hlam.le))
  have hmul : (τ - τ₀) * Real.exp (-(lam * (τ - τ₁))) ≤ Real.exp (-(lam * (τ - s))) * (τ - s) := by
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul (sub_le_sub_left hs.2 τ) hexp (Real.exp_pos _).le
      (sub_nonneg.mpr (hs.2.trans hτ₀_lt.le))
  exact mul_le_mul_of_nonneg_right hmul (abs_nonneg (ψ s))

private lemma integral_I2_lower_bound {ψ : ℝ → ℝ} {τ τ₀ τ₁ κ₁ lam : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hτ₀_pos : 0 < τ₀) (hτ₀_lt : τ₀ < τ) (hτ₁_lt : τ₁ < τ₀)
    (hκ₁ : 0 < κ₁) (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|) (hlam : 0 < lam) :
    (τ - τ₀) ^ 2 * κ₁ / 4 * Real.exp (-(lam * (τ - τ₁))) ≤
      ∫ s in τ₀..τ, Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s| := by
  let ε : ℝ := (τ - τ₀) / 2
  have hmid1 : τ₀ ≤ τ - ε := by dsimp only [ε]; linarith
  have hmid2 : τ - ε ≤ τ := by dsimp only [ε]; linarith
  have hcont_k : ContinuousOn (fun s ↦ Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s|)
      (Set.Icc τ₀ τ) :=
    (Continuous.continuousOn (by fun_prop)).mul (hψ.abs.mono (Set.Icc_subset_Icc hτ₀_pos.le le_rfl))
  have h1 : IntervalIntegrable (fun s ↦ Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s|)
      volume τ₀ (τ - ε) :=
    (hcont_k.mono (Set.uIcc_subset_Icc ⟨le_rfl, hτ₀_lt.le⟩ ⟨hmid1, hmid2⟩)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s|)
      volume (τ - ε) τ :=
    (hcont_k.mono (Set.uIcc_subset_Icc ⟨hmid1, hmid2⟩ ⟨hτ₀_lt.le, le_rfl⟩)).intervalIntegrable
  have h2_nn : 0 ≤ ∫ s in (τ - ε)..τ, Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s| :=
    intervalIntegral.integral_nonneg hmid2 fun s hs ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hs.2)) (abs_nonneg _)
  have hκ_mul : (τ - τ₀) ^ 2 * κ₁ / 4 * Real.exp (-(lam * (τ - τ₁))) ≤
      κ₁ * ∫ s in τ₀..(τ - ε), Real.exp (-(lam * (τ - s))) * (τ - s) := by
    have hconst : (τ - τ₀) ^ 2 * κ₁ / 4 * Real.exp (-(lam * (τ - τ₁))) =
        κ₁ * ∫ _ in τ₀..(τ - ε), ε * Real.exp (-(lam * (τ - τ₁))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [ε]; ring
    rw [hconst]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hmid1
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_)
      hκ₁.le
    have hts : ε ≤ τ - s := by have hs2 : s ≤ τ - (τ - τ₀) / 2 := hs.2; dsimp only [ε]; linarith
    have hexp : Real.exp (-(lam * (τ - τ₁))) ≤ Real.exp (-(lam * (τ - s))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (hτ₁_lt.le.trans hs.1) τ) hlam.le))
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul hts hexp (Real.exp_pos _).le (sub_nonneg.mpr (hs.2.trans hmid2))
  have hκ_le_int : κ₁ * ∫ s in τ₀..(τ - ε), Real.exp (-(lam * (τ - s))) * (τ - s) ≤
      ∫ s in τ₀..(τ - ε), Real.exp (-(lam * (τ - s))) * (τ - s) * |ψ s| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hmid1
      ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul κ₁) h1 fun s hs ↦ ?_
    rw [mul_comm κ₁]
    exact mul_le_mul_of_nonneg_left (hlow s ⟨hs.1, hs.2.trans hmid2⟩)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hs.2.trans hmid2)))
  exact (hκ_mul.trans hκ_le_int).trans ((le_add_of_nonneg_right h2_nn).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals h1 h2))

private lemma integral_I3_upper_bound {τ τ₀ τ₁ lam : ℝ}
    (hτ_pos : 0 < τ) (hτ₁_nn : 0 ≤ τ₁) (hτ₁_le_τ₀ : τ₁ ≤ τ₀) (hτ₁_le_τ : τ₁ ≤ τ) (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..τ₁, Real.exp (-(lam * (τ - s))) * (τ - s) ≤
      τ * τ₀ * Real.exp (-(lam * (τ - τ₁))) := by
  have hstep1 : ∫ s in (0 : ℝ)..τ₁, Real.exp (-(lam * (τ - s))) * (τ - s) ≤
      ∫ _ in (0 : ℝ)..τ₁, τ * Real.exp (-(lam * (τ - τ₁))) := by
    refine intervalIntegral.integral_mono_on hτ₁_nn
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const fun s hs ↦ ?_
    have hexp : Real.exp (-(lam * (τ - s))) ≤ Real.exp (-(lam * (τ - τ₁))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 τ) hlam.le))
    rw [mul_comm τ]
    exact mul_le_mul hexp (by linarith [hs.1]) (sub_nonneg.mpr (hs.2.trans hτ₁_le_τ))
      (Real.exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hstep1
  exact hstep1.trans (by rw [← mul_assoc, mul_comm τ₁ τ]; gcongr)

private lemma modalEigenvalue_lower_case_sign_low {ψ : ℝ → ℝ} {τ τ₀ τ₁ κ₁ Ctilde : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hτ₀_pos : 0 < τ₀) (hτ₀_lt : τ₀ < τ)
    (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < τ₀) (hκ₁ : 0 < κ₁)
    (hlow : ∀ t ∈ Set.Icc τ₀ τ, κ₁ ≤ |ψ t|) (hψ_tau_ne : ψ τ ≠ 0)
    (hIsu : ∀ t ∈ Set.Icc τ₁ τ, 0 ≤ ψ t * ψ τ)
    (hIsc : ∀ t ∈ Set.Icc 0 τ, ψ t * ψ τ ≤ 0 → |ψ t| ≤ (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀))
    {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ) :
    let C_low : ℝ := (κ 0) ^ 2 * Real.exp (-(Ctilde * (τ - τ₁))) * (τ - τ₀) *
      ∫ s in τ₁..τ₀, |ψ s|
    0 < C_low ∧ ∀ n : ℕ, κ n ≤ Ctilde → C_low / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| := by
  intro C_low
  have hτ_pos : 0 < τ := lt_trans hτ₀_pos hτ₀_lt
  have hτ₁_le_τ : τ₁ ≤ τ := hτ₁_lt.le.trans hτ₀_lt.le
  have hint_I1_pos : 0 < ∫ s in τ₁..τ₀, |ψ s| :=
    intervalIntegral.integral_pos hτ₁_lt (hψ.abs.mono (Set.Icc_subset_Icc hτ₁_nn hτ₀_lt.le))
      (fun s _ ↦ abs_nonneg _) ⟨τ₀, ⟨hτ₁_lt.le, le_rfl⟩,
        lt_of_lt_of_le hκ₁ (hlow τ₀ ⟨le_rfl, hτ₀_lt.le⟩)⟩
  have hC_low_pos : 0 < C_low := by
    have h1 : 0 < (κ 0) ^ 2 := sq_pos_of_pos hκ0
    have h2 : 0 < Real.exp (-(Ctilde * (τ - τ₁))) := Real.exp_pos _
    have h3 : 0 < τ - τ₀ := sub_pos.mpr hτ₀_lt
    positivity
  refine ⟨hC_low_pos, fun n hn ↦ ?_⟩
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  let σ : ℝ := if 0 < ψ τ then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_nonneg_on : ∀ s ∈ Set.Icc τ₁ τ, σ * ψ s = |ψ s| := fun s hs ↦ by
    dsimp only [σ]
    rcases lt_or_gt_of_ne hψ_tau_ne with hneg | hpos
    · simp only [not_lt.mpr hneg.le, ↓reduceIte]
      rw [abs_of_nonpos (nonpos_of_mul_nonneg_left (hIsu s hs) hneg)]; ring
    · simp only [hpos, ↓reduceIte, one_mul]
      exact (abs_of_nonneg (nonneg_of_mul_nonneg_left (hIsu s hs) hpos)).symm
  let M : ℝ := (τ - τ₀) ^ 2 * κ₁ / (4 * τ * τ₀)
  have hM_nn : 0 ≤ M := by positivity
  have hσ_ge_negM : ∀ s ∈ Set.Icc 0 τ₁, -M ≤ σ * ψ s := fun s hs ↦ by
    by_cases hsc : ψ s * ψ τ ≤ 0
    · have hbd := hIsc s ⟨hs.1, hs.2.trans hτ₁_le_τ⟩ hsc
      exact (abs_le.mp (by rw [abs_mul, hσ_abs, one_mul]; exact hbd)).1
    · push Not at hsc
      have hpos_prod : 0 ≤ σ * ψ s := by
        dsimp only [σ]
        rcases lt_or_gt_of_ne hψ_tau_ne with hneg | hpos
        · simp only [not_lt.mpr hneg.le, ↓reduceIte]
          have : ψ s ≤ 0 := nonpos_of_mul_nonneg_left hsc.le hneg; linarith
        · simp only [hpos, ↓reduceIte, one_mul]; exact nonneg_of_mul_nonneg_left hsc.le hpos
      linarith
  have hcont_σ : ContinuousOn (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s))
      (Set.Icc 0 τ) := (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.mul hψ)
  have h01 : IntervalIntegrable
      (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s)) volume 0 τ₁ :=
    (hcont_σ.mono (Set.uIcc_subset_Icc ⟨le_rfl, hτ_pos.le⟩
      ⟨hτ₁_nn, hτ₁_le_τ⟩)).intervalIntegrable
  have h10 : IntervalIntegrable
      (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s)) volume τ₁ τ₀ :=
    (hcont_σ.mono (Set.uIcc_subset_Icc ⟨hτ₁_nn, hτ₁_le_τ⟩
      ⟨hτ₀_pos.le, hτ₀_lt.le⟩)).intervalIntegrable
  have h02 : IntervalIntegrable
      (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s)) volume τ₀ τ :=
    (hcont_σ.mono (Set.uIcc_subset_Icc ⟨hτ₀_pos.le, hτ₀_lt.le⟩
      ⟨hτ_pos.le, le_rfl⟩)).intervalIntegrable
  have hσμ_eq :
      σ * modalEigenvalue κ ψ τ n =
        (∫ s in (0 : ℝ)..τ₁, Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s)) +
          (∫ s in τ₁..τ₀, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|) +
          (∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|) := by
    rw [modalEigenvalue_def, modalKernel_def, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr
        (g := fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s)) (fun _ _ ↦ by ring),
      ← intervalIntegral.integral_add_adjacent_intervals h01 (h10.trans h02),
      ← intervalIntegral.integral_add_adjacent_intervals h10 h02, add_assoc]
    congr 1; congr 1
    · exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hτ₁_lt.le] at hs; rw [hσ_nonneg_on s ⟨hs.1, hs.2.trans hτ₀_lt.le⟩]
    · exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hτ₀_lt.le] at hs; rw [hσ_nonneg_on s ⟨hτ₁_lt.le.trans hs.1, hs.2⟩]
  have htail_0 :
      -M * ∫ s in (0 : ℝ)..τ₁, Real.exp (-(κ n * (τ - s))) * (τ - s) ≤
        ∫ s in (0 : ℝ)..τ₁, Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ₁_nn
      ((Continuous.intervalIntegrable (by fun_prop) 0 τ₁).const_mul (-M)) h01 fun s hs ↦ ?_
    rw [mul_comm (-M)]
    exact mul_le_mul_of_nonneg_left (hσ_ge_negM s hs)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hs.2.trans hτ₁_le_τ)))
  have hI1 := integral_I1_lower_bound hψ hτ₀_lt hτ₁_nn hτ₁_lt hκn
  have hI2 := integral_I2_lower_bound hψ hτ₀_pos hτ₀_lt hτ₁_lt hκ₁ hlow hκn
  have hI3 := integral_I3_upper_bound hτ_pos hτ₁_nn hτ₁_lt.le hτ₁_le_τ hκn
  have hM_cancel : (τ - τ₀) ^ 2 * κ₁ / 4 - M * (τ * τ₀) = 0 := by
    dsimp only [M]; field_simp [hτ_pos.ne', hτ₀_pos.ne']; ring
  have hμ_ge : (τ - τ₀) * Real.exp (-(κ n * (τ - τ₁))) * ∫ s in τ₁..τ₀, |ψ s| ≤
      |modalEigenvalue κ ψ τ n| := by
    have hμ_ge_σ : σ * modalEigenvalue κ ψ τ n ≤ |modalEigenvalue κ ψ τ n| := by
      calc σ * modalEigenvalue κ ψ τ n ≤ |σ * modalEigenvalue κ ψ τ n| := le_abs_self _
        _ = |σ| * |modalEigenvalue κ ψ τ n| := abs_mul _ _
        _ = |modalEigenvalue κ ψ τ n| := by rw [hσ_abs, one_mul]
    have hneg_I3 : -M * (τ * τ₀ * Real.exp (-(κ n * (τ - τ₁)))) ≤
        -M * ∫ s in (0 : ℝ)..τ₁, Real.exp (-(κ n * (τ - s))) * (τ - s) := by nlinarith [hI3]
    have hM0 : -M * (τ * τ₀ * Real.exp (-(κ n * (τ - τ₁)))) +
        (τ - τ₀) ^ 2 * κ₁ / 4 * Real.exp (-(κ n * (τ - τ₁))) = 0 := by
      have heq : -M * (τ * τ₀ * Real.exp (-(κ n * (τ - τ₁)))) +
          (τ - τ₀) ^ 2 * κ₁ / 4 * Real.exp (-(κ n * (τ - τ₁))) =
          ((τ - τ₀) ^ 2 * κ₁ / 4 - M * (τ * τ₀)) * Real.exp (-(κ n * (τ - τ₁))) := by ring
      rw [heq, hM_cancel, zero_mul]
    calc (τ - τ₀) * Real.exp (-(κ n * (τ - τ₁))) * (∫ s in τ₁..τ₀, |ψ s|)
        = (-M * (τ * τ₀ * Real.exp (-(κ n * (τ - τ₁)))) +
            (τ - τ₀) * Real.exp (-(κ n * (τ - τ₁))) * (∫ s in τ₁..τ₀, |ψ s|)) +
            (τ - τ₀) ^ 2 * κ₁ / 4 * Real.exp (-(κ n * (τ - τ₁))) := by linarith [hM0]
      _ ≤ ((-M * ∫ s in (0 : ℝ)..τ₁, Real.exp (-(κ n * (τ - s))) * (τ - s)) +
            ∫ s in τ₁..τ₀, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|) +
            ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| :=
          add_le_add (add_le_add hneg_I3 hI1) hI2
      _ ≤ (∫ s in (0 : ℝ)..τ₁, Real.exp (-(κ n * (τ - s))) * (τ - s) * (σ * ψ s)) +
            (∫ s in τ₁..τ₀, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s|) +
            ∫ s in τ₀..τ, Real.exp (-(κ n * (τ - s))) * (τ - s) * |ψ s| := by linarith [htail_0]
      _ = σ * modalEigenvalue κ ψ τ n := hσμ_eq.symm
      _ ≤ |modalEigenvalue κ ψ τ n| := hμ_ge_σ
  have hexp_mono : Real.exp (-(Ctilde * (τ - τ₁))) ≤ Real.exp (-(κ n * (τ - τ₁))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hτ₁_le_τ)))
  have hterm1 : (κ 0) ^ 2 * Real.exp (-(Ctilde * (τ - τ₁))) ≤
      (κ n) ^ 2 * Real.exp (-(κ n * (τ - τ₁))) :=
    mul_le_mul (pow_le_pow_left₀ hκ0.le (hmono (Nat.zero_le n)) 2) hexp_mono
      (Real.exp_pos _).le (sq_nonneg _)
  have hprod_le : C_low ≤ (κ n) ^ 2 * |modalEigenvalue κ ψ τ n| := by
    have h1 := mul_le_mul_of_nonneg_left hμ_ge (sq_nonneg (κ n))
    have h2 : C_low ≤ (κ n) ^ 2 *
        ((τ - τ₀) * Real.exp (-(κ n * (τ - τ₁))) * ∫ s in τ₁..τ₀, |ψ s|) := by
      have hr_nn : 0 ≤ (τ - τ₀) * ∫ s in τ₁..τ₀, |ψ s| :=
        mul_nonneg (sub_pos.mpr hτ₀_lt).le hint_I1_pos.le
      calc C_low = ((κ 0) ^ 2 * Real.exp (-(Ctilde * (τ - τ₁)))) *
            ((τ - τ₀) * ∫ s in τ₁..τ₀, |ψ s|) := by dsimp only [C_low]; ring
        _ ≤ ((κ n) ^ 2 * Real.exp (-(κ n * (τ - τ₁)))) *
            ((τ - τ₀) * ∫ s in τ₁..τ₀, |ψ s|) := mul_le_mul_of_nonneg_right hterm1 hr_nn
        _ = (κ n) ^ 2 * ((τ - τ₀) * Real.exp (-(κ n * (τ - τ₁))) * ∫ s in τ₁..τ₀, |ψ s|) := by ring
    exact h2.trans h1
  exact (div_le_iff₀' (sq_pos_of_pos hκn)).mpr hprod_le

private lemma integral_v_le_two_div_cube {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..τ,
      ((τ - s) * Real.exp (-(lam * (τ - s))) / lam + Real.exp (-(lam * (τ - s))) / lam ^ 2) ≤
        2 / lam ^ 3 := by
  have hsplit_v :
      ∫ s in (0 : ℝ)..τ,
        ((τ - s) * Real.exp (-(lam * (τ - s))) / lam + Real.exp (-(lam * (τ - s))) / lam ^ 2) =
        (∫ s in (0 : ℝ)..τ, (τ - s) * Real.exp (-(lam * (τ - s))) / lam) +
          ∫ s in (0 : ℝ)..τ, Real.exp (-(lam * (τ - s))) / lam ^ 2 :=
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hpart1 :
      ∫ s in (0 : ℝ)..τ, (τ - s) * Real.exp (-(lam * (τ - s))) / lam ≤ 1 / lam ^ 3 := by
    have hcongr : ∫ s in (0 : ℝ)..τ, (τ - s) * Real.exp (-(lam * (τ - s))) / lam =
        (∫ s in (0 : ℝ)..τ, Real.exp (-(lam * (τ - s))) * (τ - s)) / lam := by
      rw [← intervalIntegral.integral_div]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hle := integral_exp_neg_mul_sub_le hlam hτ.le
    rw [inv_pow, ← one_div] at hle
    rw [hcongr]
    exact (div_le_div_of_nonneg_right hle hlam.le).trans_eq (by ring)
  have hpart2_eq :
      ∫ s in (0 : ℝ)..τ, Real.exp (-(lam * (τ - s))) = (1 - Real.exp (-(lam * τ))) / lam := by
    let F : ℝ → ℝ := fun s ↦ Real.exp (-(lam * (τ - s))) / lam
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F (Real.exp (-(lam * (τ - s)))) s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ ↦ -(lam * (τ - x))) lam s :=
        (((hasDerivAt_id s).const_mul lam).sub_const (lam * τ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp; ring) |>.congr_deriv (by ring)
      refine (hlin.exp.div_const lam).congr_deriv ?_; field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F]; rw [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero, ← sub_div]
  have hpart2 :
      ∫ s in (0 : ℝ)..τ, Real.exp (-(lam * (τ - s))) / lam ^ 2 ≤ 1 / lam ^ 3 := by
    rw [intervalIntegral.integral_div, hpart2_eq]
    have hle : (1 - Real.exp (-(lam * τ))) / lam ≤ 1 / lam :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(lam * τ))]) hlam.le
    exact (div_le_div_of_nonneg_right hle (sq_nonneg _)).trans_eq (by ring)
  rw [hsplit_v]
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

private lemma abs_integral_deriv_mul_v_le {ψ ψ' v : ℝ → ℝ} {a b κ₂ : ℝ} (hab : a ≤ b)
    (hv_cont : Continuous v) (hv_nn : ∀ s ∈ Set.Icc a b, 0 ≤ v s)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ψ (ψ' t) (Set.Icc a b) t ∧ |ψ' t| ≤ κ₂) :
    |∫ s in a..b, ψ' s * v s| ≤ κ₂ * ∫ s in a..b, v s := by
  rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun s hs ↦ ?_)
    ((hv_cont.intervalIntegrable _ _).const_mul κ₂)
  have hvs := hv_nn s ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hvs]
  exact mul_le_mul_of_nonneg_right (hd s ⟨hs.1.le, hs.2⟩).2 hvs

private lemma modalEigenvalue_lower_case_sign_high {ψ ψ'₁ ψ'₂ : ℝ → ℝ} {τ t_split κ₂ Ctilde : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hsplit : t_split ∈ Set.Icc 0 τ)
    (hκ₂ : 0 < κ₂)
    (hd₁ : ∀ t ∈ Set.Icc 0 t_split, HasDerivWithinAt ψ (ψ'₁ t) (Set.Icc 0 t_split) t ∧ |ψ'₁ t| ≤ κ₂)
    (hd₂ : ∀ t ∈ Set.Icc t_split τ, HasDerivWithinAt ψ (ψ'₂ t) (Set.Icc t_split τ) t ∧ |ψ'₂ t| ≤ κ₂)
    (hCtilde_gt : (|ψ 0| + 2 * τ * κ₂) / (τ * |ψ τ|) < Ctilde) (hψ_tau_ne : ψ τ ≠ 0)
    {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ) :
    let C_high : ℝ := |ψ τ| - (|ψ 0| + 2 * τ * κ₂) / (τ * Ctilde)
    0 < C_high ∧ ∀ n : ℕ, Ctilde ≤ κ n → C_high / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| := by
  intro C_high
  have hCtilde_pos : 0 < Ctilde := lt_of_le_of_lt (by positivity) hCtilde_gt
  have hC_high_pos : 0 < C_high := by
    have hmul : |ψ 0| + 2 * τ * κ₂ < Ctilde * (τ * |ψ τ|) :=
      (div_lt_iff₀ (mul_pos hτ (abs_pos.mpr hψ_tau_ne))).mp hCtilde_gt
    have hdiv : (|ψ 0| + 2 * τ * κ₂) / (τ * Ctilde) < |ψ τ| := by
      rw [div_lt_iff₀ (mul_pos hτ hCtilde_pos)]; linarith
    dsimp only [C_high]; linarith
  refine ⟨hC_high_pos, fun n hn ↦ ?_⟩
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  let v : ℝ → ℝ := fun s ↦ (τ - s) * Real.exp (-(κ n * (τ - s))) / κ n +
    Real.exp (-(κ n * (τ - s))) / (κ n) ^ 2
  have hv_cont : Continuous v := by dsimp only [v]; fun_prop
  have hibp₁ := modalKernel_tau_ibp_piece (τ := τ) hκn hsplit.1 hd₁
  have hibp₂ := modalKernel_tau_ibp_piece (τ := τ) hκn hsplit.2 hd₂
  have hcont_k : ContinuousOn (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * ψ s)
      (Set.Icc 0 τ) := (Continuous.continuousOn (by fun_prop)).mul hψ
  have hμ_eq :
      modalEigenvalue κ ψ τ n =
        ψ τ * v τ - ψ 0 * v 0 -
          ((∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s) + ∫ s in t_split..τ, ψ'₂ s * v s) := by
    have h0s : IntervalIntegrable (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * ψ s)
        volume 0 t_split :=
      (hcont_k.mono (Set.uIcc_subset_Icc ⟨le_rfl, hτ.le⟩ hsplit)).intervalIntegrable
    have hsτ : IntervalIntegrable (fun s ↦ Real.exp (-(κ n * (τ - s))) * (τ - s) * ψ s)
        volume t_split τ :=
      (hcont_k.mono (Set.uIcc_subset_Icc hsplit ⟨hτ.le, le_rfl⟩)).intervalIntegrable
    rw [modalEigenvalue_def, modalKernel_def,
      ← intervalIntegral.integral_add_adjacent_intervals h0s hsτ]
    dsimp only [v] at hibp₁ hibp₂ ⊢; rw [hibp₁, hibp₂]; ring
  have hv_τ : v τ = 1 / (κ n) ^ 2 := by
    dsimp only [v]; rw [sub_self, zero_mul, zero_div, zero_add, mul_zero, neg_zero, Real.exp_zero]
  have hv_0 : v 0 = (1 + κ n * τ) * Real.exp (-(κ n * τ)) / (κ n) ^ 2 := by
    dsimp only [v]; rw [sub_zero]; field_simp [hκn.ne']; ring
  have hv_nn : ∀ s ∈ Set.Icc 0 τ, 0 ≤ v s := fun s hs ↦ by
    dsimp only [v]; have hts : 0 ≤ τ - s := sub_nonneg.mpr hs.2; positivity
  have hint_bound₁ := abs_integral_deriv_mul_v_le hsplit.1 hv_cont
    (fun s hs ↦ hv_nn s ⟨hs.1, hs.2.trans hsplit.2⟩) hd₁
  have hint_bound₂ := abs_integral_deriv_mul_v_le hsplit.2 hv_cont
    (fun s hs ↦ hv_nn s ⟨hsplit.1.trans hs.1, hs.2⟩) hd₂
  have hexp_bound : (1 + κ n * τ) * Real.exp (-(κ n * τ)) ≤ 1 / (κ n * τ) := by
    have hprod_pos : 0 < κ n * τ := mul_pos hκn hτ
    have hexp_le := exp_ge_mul_one_add hprod_pos.le
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hprod_pos]
    linarith
  have htri :
      |ψ τ * v τ| - |ψ 0 * v 0| -
        (|∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s| + |∫ s in t_split..τ, ψ'₂ s * v s|) ≤
          |modalEigenvalue κ ψ τ n| := by
    rw [hμ_eq]
    have h1 := abs_sub_abs_le_abs_sub (ψ τ * v τ - ψ 0 * v 0)
      ((∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s) + ∫ s in t_split..τ, ψ'₂ s * v s)
    have h2 := abs_sub_abs_le_abs_sub (ψ τ * v τ) (ψ 0 * v 0)
    have h3 := abs_add_le (∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s) (∫ s in t_split..τ, ψ'₂ s * v s)
    linarith
  have hscale : (κ n) ^ 2 * |ψ τ * v τ| = |ψ τ| := by
    rw [abs_mul, hv_τ, abs_of_pos (div_pos one_pos (sq_pos_of_pos hκn))]; field_simp [hκn.ne']
  have hscale0 : (κ n) ^ 2 * |ψ 0 * v 0| ≤ |ψ 0| / (τ * κ n) := by
    have hv0_nn : 0 ≤ (1 + κ n * τ) * Real.exp (-(κ n * τ)) / (κ n) ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (sq_nonneg _)
    rw [abs_mul, hv_0, abs_of_nonneg hv0_nn]
    have heq : (κ n) ^ 2 * (|ψ 0| * ((1 + κ n * τ) * Real.exp (-(κ n * τ)) / (κ n) ^ 2)) =
        |ψ 0| * ((1 + κ n * τ) * Real.exp (-(κ n * τ))) := by field_simp [hκn.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hexp_bound (abs_nonneg _)).trans_eq (by ring)
  have hscale_int :
      (κ n) ^ 2 * (|∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s| + |∫ s in t_split..τ, ψ'₂ s * v s|) ≤
        2 * κ₂ / κ n := by
    have hv_int := intervalIntegral.integral_add_adjacent_intervals
      (hv_cont.intervalIntegrable (μ := volume) (0 : ℝ) t_split)
      (hv_cont.intervalIntegrable (μ := volume) t_split τ)
    have hsum_le :
        |∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s| + |∫ s in t_split..τ, ψ'₂ s * v s| ≤
          κ₂ * (2 / (κ n) ^ 3) := by
      calc |∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s| + |∫ s in t_split..τ, ψ'₂ s * v s|
          ≤ κ₂ * (∫ s in (0 : ℝ)..t_split, v s) + κ₂ * (∫ s in t_split..τ, v s) :=
            add_le_add hint_bound₁ hint_bound₂
        _ = κ₂ * ∫ s in (0 : ℝ)..τ, v s := by rw [← mul_add, hv_int]
        _ ≤ κ₂ * (2 / (κ n) ^ 3) :=
            mul_le_mul_of_nonneg_left (integral_v_le_two_div_cube hτ hκn) hκ₂.le
    calc (κ n) ^ 2 * (|∫ s in (0 : ℝ)..t_split, ψ'₁ s * v s| + |∫ s in t_split..τ, ψ'₂ s * v s|)
        ≤ (κ n) ^ 2 * (κ₂ * (2 / (κ n) ^ 3)) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 2 * κ₂ / κ n := by field_simp [hκn.ne']
  have hCtilde_le : (|ψ 0| + 2 * τ * κ₂) / (τ * κ n) ≤ (|ψ 0| + 2 * τ * κ₂) / (τ * Ctilde) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hτ hCtilde_pos)
      (mul_le_mul_of_nonneg_left hn hτ.le)
  have hsplit_div : |ψ 0| / (τ * κ n) + 2 * κ₂ / κ n = (|ψ 0| + 2 * τ * κ₂) / (τ * κ n) := by
    field_simp [hτ.ne', hκn.ne']
  have hmul_tri := mul_le_mul_of_nonneg_left htri (sq_nonneg (κ n))
  have hprod_ge : C_high ≤ (κ n) ^ 2 * |modalEigenvalue κ ψ τ n| := by
    dsimp only [C_high]; linarith
  exact (div_le_iff₀' (sq_pos_of_pos hκn)).mpr hprod_ge

/-- Piecewise inverse-square lower bound on modal eigenvalues: for $\tau > 0$,
$\psi \in C([0, \tau])$ satisfying `PiecewiseAssumptionMain ψ τ`, and any positive nondecreasing
sequence $\kappa : \mathbb{N} \to \mathbb{R}$, there exists $C > 0$ such that
$|\mu_n| \ge C / \kappa_n^2$ for all $n \in \mathbb{N}$. -/
theorem exists_modalEigenvalue_lower_bound_of_piecewise
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hpiece : PiecewiseAssumptionMain ψ τ) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ) :
    ∃ C > 0, ∀ n : ℕ, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| := by
  obtain ⟨_, τ₀, hτ₀, κ₁, hκ₁, hlow, hcases⟩ := hpiece
  rcases hcases with hfixed |
      ⟨hsign, t_split, hsplit, ψ'₁, ψ'₂, κ₂, hκ₂, hd₁, hd₂, hbound⟩
  · exact modalEigenvalue_lower_case_fixed hψ hτ₀ hκ₁ hlow hfixed hκ0 hmono
  · have hτ₀_pos : 0 < τ₀ := tau0_pos_of_sign_change hψ hτ₀ hκ₁ hlow hsign
    have hψ_tau_ne : ψ τ ≠ 0 := by
      have hge := hlow τ ⟨hτ₀.2.le, le_rfl⟩
      intro h0; rw [h0, abs_zero] at hge; linarith
    let Z : Set ℝ := {t ∈ Set.Icc 0 τ | ψ t = 0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨s, hs, t, ht, hst⟩ := hsign; exact exists_zero_of_sign_change hψ hs ht hst
    have hZ_bdd : BddAbove Z := ⟨τ, fun _ hx ↦ hx.1.2⟩
    have hZ_closed : IsClosed Z :=
      hψ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let τ₁ : ℝ := sSup Z
    have hτ₁_mem : τ₁ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
    have hτ₁_nn : 0 ≤ τ₁ := hτ₁_mem.1.1
    have hτ₁_lt : τ₁ < τ₀ := by
      by_contra hge
      have hlow_τ₁ := hlow τ₁ ⟨not_lt.mp hge, hτ₁_mem.1.2⟩
      rw [hτ₁_mem.2, abs_zero] at hlow_τ₁; linarith
    have hIsu : ∀ t ∈ Set.Icc τ₁ τ, 0 ≤ ψ t * ψ τ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rw [hτ₁_mem.2, zero_mul]
      · by_contra hneg
        push Not at hneg
        obtain ⟨c, hc, hc0⟩ := exists_zero_of_sign_change
          (hψ.mono (Set.Icc_subset_Icc_left (hτ₁_nn.trans ht.1))) ⟨le_rfl, ht.2⟩
          ⟨ht.2, le_rfl⟩ hneg
        have hc_le : c ≤ τ₁ := le_csSup hZ_bdd ⟨⟨(hτ₁_nn.trans ht.1).trans hc.1, hc.2⟩, hc0⟩
        linarith [hc.1]
    let Ctilde : ℝ := (|ψ 0| + 2 * τ * κ₂) / (τ * |ψ τ|) + 1
    have hCtilde_gt : (|ψ 0| + 2 * τ * κ₂) / (τ * |ψ τ|) < Ctilde := lt_add_one _
    obtain ⟨hC_low_pos, hlow_case⟩ :=
      modalEigenvalue_lower_case_sign_low (Ctilde := Ctilde) hψ hτ₀_pos hτ₀.2 hτ₁_nn hτ₁_lt
        hκ₁ hlow hψ_tau_ne hIsu hbound hκ0 hmono
    obtain ⟨hC_high_pos, hhigh_case⟩ :=
      modalEigenvalue_lower_case_sign_high hτ hψ hsplit hκ₂ hd₁ hd₂ hCtilde_gt hψ_tau_ne hκ0 hmono
    let C_low := (κ 0) ^ 2 * Real.exp (-(Ctilde * (τ - τ₁))) * (τ - τ₀) * ∫ s in τ₁..τ₀, |ψ s|
    let C_high := |ψ τ| - (|ψ 0| + 2 * τ * κ₂) / (τ * Ctilde)
    refine ⟨min C_low C_high, lt_min hC_low_pos hC_high_pos, fun n ↦ ?_⟩
    have hκn_sq_pos : 0 < (κ n) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n)))
    rcases le_total (κ n) Ctilde with hle | hge
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) hκn_sq_pos.le).trans (hlow_case n hle)
    · exact (div_le_div_of_nonneg_right (min_le_right _ _) hκn_sq_pos.le).trans (hhigh_case n hge)

/-- Nonvanishing of every modal eigenvalue $\mu_n$ under `PiecewiseAssumptionMain ψ τ`. -/
theorem modalEigenvalue_ne_zero_of_piecewise
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hpiece : PiecewiseAssumptionMain ψ τ) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    (n : ℕ) : modalEigenvalue κ ψ τ n ≠ 0 := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_modalEigenvalue_lower_bound_of_piecewise hτ hψ hpiece hκ0 hmono
  have hκn_pos : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  exact abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκn_pos)) (hC n))

/-- Inverse-square lower bound on modal eigenvalues under `AssumptionMain`: for $\tau > 0$,
$\psi \in C([0, \tau])$ satisfying `AssumptionMain ψ τ`, and any positive nondecreasing sequence
$\kappa : \mathbb{N} \to \mathbb{R}$, there exists $C > 0$ such that
$|\mu_n| \ge C / \kappa_n^2$ for all $n \in \mathbb{N}$. -/
theorem exists_modalEigenvalue_lower_bound
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hassump : AssumptionMain ψ τ) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ) :
    ∃ C > 0, ∀ n : ℕ, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| :=
  exists_modalEigenvalue_lower_bound_of_piecewise hτ hψ (hassump.toPiecewise hψ) hκ0 hmono

/-- Nonvanishing of every modal eigenvalue $\mu_n$ under `AssumptionMain ψ τ`. -/
theorem modalEigenvalue_ne_zero
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hassump : AssumptionMain ψ τ) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    (n : ℕ) : modalEigenvalue κ ψ τ n ≠ 0 :=
  modalEigenvalue_ne_zero_of_piecewise hτ hψ (hassump.toPiecewise hψ) hκ0 hmono n

end ModalEigenvalueLowerBound

/-! ### 4. Source Set $S_{\varrho, p}$ and Conditional Stability Estimate (Theorem 3.6) -/

section ConditionalStability

/-- The a priori source set
$S_{\varrho, p} = \{g \in \mathbb{H}_p : \|g\|_{\mathbb{H}_p} \le \varrho\}$. -/
def sourceSet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ϱ p : ℝ) : Set (L2Space Ω) :=
  {g | basis.MemHilbertScale κ p g ∧ basis.hilbertScaleNorm κ p g ≤ ϱ}

/-- Definitional expansion of `sourceSet`. -/
theorem sourceSet_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ϱ p : ℝ) :
    sourceSet basis κ ϱ p =
      {g | basis.MemHilbertScale κ p g ∧ basis.hilbertScaleNorm κ p g ≤ ϱ} := by
  unfold sourceSet; rfl

/-- Membership characterization for `sourceSet`. -/
@[grind =]
theorem mem_sourceSet_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ϱ p : ℝ) (g : L2Space Ω) :
    g ∈ sourceSet basis κ ϱ p ↔
      basis.MemHilbertScale κ p g ∧ basis.hilbertScaleNorm κ p g ≤ ϱ := by
  rw [sourceSet_def]; rfl

/-- Zero belongs to `sourceSet basis κ ϱ p` whenever `0 ≤ ϱ`. -/
theorem zero_mem_sourceSet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (p : ℝ) :
    (0 : L2Space Ω) ∈ sourceSet basis κ ϱ p := by
  rw [mem_sourceSet_iff, basis.hilbertScaleNorm_zero]
  exact ⟨basis.memHilbertScale_zero κ p, hϱ⟩

/-- Negation invariance of `sourceSet`. -/
theorem neg_mem_sourceSet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ϱ p : ℝ) {g : L2Space Ω}
    (hg : g ∈ sourceSet basis κ ϱ p) : -g ∈ sourceSet basis κ ϱ p := by
  rw [mem_sourceSet_iff] at hg ⊢
  rw [basis.memHilbertScale_neg_iff, basis.hilbertScaleNorm_neg]
  exact hg

/-- Membership of `-g` in `sourceSet` is equivalent to membership of `g`. -/
theorem neg_mem_sourceSet_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ϱ p : ℝ) (g : L2Space Ω) :
    -g ∈ sourceSet basis κ ϱ p ↔ g ∈ sourceSet basis κ ϱ p :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_sourceSet basis κ ϱ p h,
    neg_mem_sourceSet basis κ ϱ p⟩

/-- Convexity of `sourceSet basis κ ϱ p` for nonnegative spectral weights `κ`. -/
theorem convex_sourceSet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (ϱ p : ℝ) :
    Convex ℝ (sourceSet basis κ ϱ p) := by
  intro u hu v hv a b ha hb hab
  rw [mem_sourceSet_iff] at hu hv ⊢
  have hmem_comb := basis.memHilbertScale_add κ p (basis.memHilbertScale_smul κ p a hu.1)
    (basis.memHilbertScale_smul κ p b hv.1)
  refine ⟨hmem_comb, ?_⟩
  have hmemℓp : ∀ {w : L2Space Ω}, basis.MemHilbertScale κ p w →
      Memℓp (fun n ↦ (κ n) ^ p * basis.repr w n) 2 := fun {w} hw ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    rw [HilbertBasis.memHilbertScale_def] at hw
    refine hw.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [← Real.rpow_two ((κ n) ^ p), ← Real.rpow_mul (hκ n), mul_comm p (2 : ℝ)]
  let U : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (κ n) ^ p * basis.repr u n, hmemℓp hu.1⟩
  let V : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (κ n) ^ p * basis.repr v n, hmemℓp hv.1⟩
  let W : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (κ n) ^ p * basis.repr (a • u + b • v) n,
    hmemℓp hmem_comb⟩
  have hW_eq : W = a • U + b • V := by
    ext n
    change (κ n) ^ p * basis.repr (a • u + b • v) n =
      a * ((κ n) ^ p * basis.repr u n) + b * ((κ n) ^ p * basis.repr v n)
    simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hnorm_lp : ∀ {w : L2Space Ω} (hw : basis.MemHilbertScale κ p w),
      ‖(⟨fun n ↦ (κ n) ^ p * basis.repr w n, hmemℓp hw⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ =
        basis.hilbertScaleNorm κ p w := fun {w} hw ↦ by
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (⟨fun n ↦ (κ n) ^ p * basis.repr w n, hmemℓp hw⟩ : lp (fun _ : ℕ ↦ ℝ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
    have hsq : ‖(⟨fun n ↦ (κ n) ^ p * basis.repr w n, hmemℓp hw⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 =
        (basis.hilbertScaleNorm κ p w) ^ 2 := by
      rw [hlp, basis.hilbertScaleNorm_sq hκ p w]
      refine tsum_congr fun n ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]
      rw [← Real.rpow_two ((κ n) ^ p), ← Real.rpow_mul (hκ n), mul_comm p (2 : ℝ)]
    nlinarith [norm_nonneg (⟨fun n ↦ (κ n) ^ p * basis.repr w n, hmemℓp hw⟩ :
      lp (fun _ : ℕ ↦ ℝ) 2), basis.hilbertScaleNorm_nonneg κ p w]
  rw [← hnorm_lp hmem_comb]
  change ‖W‖ ≤ ϱ
  rw [hW_eq]
  calc ‖a • U + b • V‖ ≤ ‖a • U‖ + ‖b • V‖ := norm_add_le _ _
    _ = a * ‖U‖ + b * ‖V‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ϱ + b * ϱ := add_le_add
        (mul_le_mul_of_nonneg_left ((hnorm_lp hu.1).symm ▸ hu.2) ha)
        (mul_le_mul_of_nonneg_left ((hnorm_lp hv.1).symm ▸ hv.2) hb)
    _ = ϱ := by rw [← add_mul, hab, one_mul]

private lemma holderConjugate_p_add_two {p : ℝ} (hp : 0 < p) :
    ((p + 2) / 2).HolderConjugate ((p + 2) / p) := by
  have hp2 : 0 < p + 2 := by linarith
  refine ⟨?_, by linarith, div_pos hp2 hp⟩
  field_simp [hp.ne', hp2.ne']
  ring

private lemma sq_rpow_eq_rpow_sq {x e : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ e = (x ^ e) ^ 2 := by
  rw [show x ^ 2 = x ^ (2 : ℝ) from (Real.rpow_two x).symm, ← Real.rpow_mul hx,
    ← Real.rpow_two (x ^ e), ← Real.rpow_mul hx, mul_comm 2 e]

/-- Conditional Hölder stability estimate: for a Dirichlet Laplacian eigensystem on $\Omega$,
final time $\tau > 0$, $\psi \in C([0, \tau])$, parameters $\varrho, p > 0$, source
$f \in S_{\varrho, p}$, forward image $h = \mathbb{T} f$, and lower-bound constant $C > 0$
satisfying $|\mu_n| \ge C / \kappa_n^2$ for all $n \in \mathbb{N}$,
$$\|f\|_{L^2(\Omega)} \le
  C^{-\frac{p}{p + 2}} \varrho^{\frac{2}{p + 2}} \|h\|_{L^2(\Omega)}^{\frac{p}{p + 2}}.$$
-/
theorem conditional_stability_estimate {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ ϱ p C : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hϱ : 0 < ϱ) (hp : 0 < p) {f h : L2Space Ω}
    (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f)
    (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    ‖f‖ ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h‖ ^ (p / (p + 2)) := by
  rw [mem_sourceSet_iff] at hf
  have hp2_pos : 0 < p + 2 := by linarith
  let θ : ℝ := (p + 2) / 2
  let θ' : ℝ := (p + 2) / p
  have hpq : θ.HolderConjugate θ' := holderConjugate_p_add_two hp
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ'_pos : 0 < θ' := div_pos hp2_pos hp
  let c : ℕ → ℝ := fun n ↦ |basis.repr f n|
  let A : ℕ → ℝ := fun n ↦ ((κ n) ^ (2 * p) * (c n) ^ 2) ^ (1 / θ)
  let B : ℕ → ℝ := fun n ↦ ((κ n) ^ (-4 : ℝ) * (c n) ^ 2) ^ (1 / θ')
  have hA_nn : ∀ n, 0 ≤ A n := fun n ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (heig.eigval_nonneg n) _) (sq_nonneg _)) _
  have hB_nn : ∀ n, 0 ≤ B n := fun n ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (heig.eigval_nonneg n) _) (sq_nonneg _)) _
  have hA_pow : ∀ n, A n ^ θ = (κ n) ^ (2 * p) * (c n) ^ 2 := fun n ↦ by
    dsimp only [A]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (heig.eigval_nonneg n) _) (sq_nonneg _)),
      one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
  have hB_pow : ∀ n, B n ^ θ' = (κ n) ^ (-4 : ℝ) * (c n) ^ 2 := fun n ↦ by
    dsimp only [B]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (heig.eigval_nonneg n) _) (sq_nonneg _)),
      one_div_mul_cancel hθ'_pos.ne', Real.rpow_one]
  have hAB_mul : ∀ n, A n * B n = (c n) ^ 2 := fun n ↦ by
    by_cases hcn : c n = 0
    · dsimp only [A, B]; simp [hcn, inv_ne_zero hθ_pos.ne', inv_ne_zero hθ'_pos.ne']
    · have hcn_pos : 0 < c n := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcn)
      have hκ_pos : 0 < κ n := heig.eigval_pos n
      have hA_split : A n = (κ n) ^ (2 * p / θ) * (c n) ^ (2 / θ) := by
        dsimp only [A]
        rw [Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _) (sq_nonneg _), ← Real.rpow_mul hκ_pos.le,
          show (c n) ^ 2 = (c n) ^ (2 : ℝ) from (Real.rpow_two _).symm,
          ← Real.rpow_mul hcn_pos.le]
        simp only [mul_one_div]
      have hB_split : B n = (κ n) ^ (-4 / θ') * (c n) ^ (2 / θ') := by
        dsimp only [B]
        rw [Real.mul_rpow (Real.rpow_nonneg hκ_pos.le _) (sq_nonneg _), ← Real.rpow_mul hκ_pos.le,
          show (c n) ^ 2 = (c n) ^ (2 : ℝ) from (Real.rpow_two _).symm,
          ← Real.rpow_mul hcn_pos.le]
        simp only [mul_one_div]
      rw [hA_split, hB_split, mul_mul_mul_comm, ← Real.rpow_add hκ_pos, ← Real.rpow_add hcn_pos,
        show 2 * p / θ + (-4 / θ') = 0 by
          dsimp only [θ, θ']; field_simp [hp.ne', hp2_pos.ne']; ring,
        show 2 / θ + 2 / θ' = (2 : ℝ) by
          dsimp only [θ, θ']; field_simp [hp.ne', hp2_pos.ne']; ring,
        Real.rpow_zero, one_mul, Real.rpow_two]
  have hsum_A : Summable fun n ↦ A n ^ θ := by
    have hmem := hf.1; rw [HilbertBasis.memHilbertScale_def] at hmem
    exact hmem.congr fun n ↦ by rw [hA_pow n]; dsimp only [c]; rw [sq_abs]
  have hsum_h : Summable fun n ↦ (basis.repr h n) ^ 2 := by
    simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      basis.summable_norm_sq_inner h
  have hB_le_h : ∀ n, B n ^ θ' ≤ C ^ (-2 : ℝ) * (basis.repr h n) ^ 2 := fun n ↦ by
    rw [hB_pow n]
    have hκ_pos : 0 < κ n := heig.eigval_pos n
    have hmul_abs : C * ((κ n) ^ (-2 : ℝ) * c n) ≤ |basis.repr h n| := by
      have h1 : C * ((κ n) ^ (-2 : ℝ) * c n) = (C / (κ n) ^ 2) * c n := by
        rw [Real.rpow_neg hκ_pos.le, Real.rpow_two]; ring
      have h3 : |modalEigenvalue κ ψ τ n| * c n = |basis.repr h n| := by
        dsimp only [c]
        rw [← abs_mul, ← repr_forwardOp basis κ ψ τ
          (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f n, ← hh]
      exact (h1 ▸ mul_le_mul_of_nonneg_right (hC n) (abs_nonneg _)).trans_eq h3
    have hsq_le : (C * ((κ n) ^ (-2 : ℝ) * c n)) ^ 2 ≤ (basis.repr h n) ^ 2 := by
      rw [← sq_abs (basis.repr h n)]; exact pow_le_pow_left₀ (by positivity) hmul_abs 2
    have hκ_neg4 : ((κ n) ^ (-2 : ℝ)) ^ 2 = (κ n) ^ (-4 : ℝ) := by
      rw [← Real.rpow_two ((κ n) ^ (-2 : ℝ)), ← Real.rpow_mul hκ_pos.le]; norm_num
    calc (κ n) ^ (-4 : ℝ) * (c n) ^ 2
        = C ^ (-2 : ℝ) * (C * ((κ n) ^ (-2 : ℝ) * c n)) ^ 2 := by
          rw [mul_pow, mul_pow, hκ_neg4, Real.rpow_neg hC_pos.le, Real.rpow_two]
          field_simp [hC_pos.ne']
      _ ≤ C ^ (-2 : ℝ) * (basis.repr h n) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hC_pos.le _)
  have hsum_B : Summable fun n ↦ B n ^ θ' :=
    Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hB_nn n) _) hB_le_h
      (hsum_h.mul_left (C ^ (-2 : ℝ)))
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hA_nn hB_nn hsum_A hsum_B
  have hf_norm_sq : ‖f‖ ^ 2 = ∑' n, A n * B n := by
    rw [← basis.tsum_norm_sq_inner f]
    exact tsum_congr fun n ↦ by
      rw [hAB_mul n]; dsimp only [c]; rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have htsum_A_le : ∑' n, A n ^ θ ≤ ϱ ^ 2 := by
    rw [show ∑' n, A n ^ θ = (basis.hilbertScaleNorm κ p f) ^ 2 from by
      rw [heig.hilbertScaleNorm_sq p f]
      exact tsum_congr fun n ↦ by
        rw [hA_pow n]; dsimp only [c]; rw [basis.repr_apply_apply, sq_abs]]
    exact pow_le_pow_left₀ (basis.hilbertScaleNorm_nonneg κ p f) hf.2 2
  have htsum_B_le : ∑' n, B n ^ θ' ≤ C ^ (-2 : ℝ) * ‖h‖ ^ 2 := by
    calc ∑' n, B n ^ θ'
        ≤ ∑' n, C ^ (-2 : ℝ) * (basis.repr h n) ^ 2 :=
          hsum_B.tsum_le_tsum hB_le_h (hsum_h.mul_left _)
      _ = C ^ (-2 : ℝ) * ‖h‖ ^ 2 := by
          rw [tsum_mul_left, ← basis.tsum_norm_sq_inner h]
          congr 1; exact tsum_congr fun n ↦ by
            rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have h1_nn : 0 ≤ ∑' n, A n ^ θ := tsum_nonneg fun n ↦ Real.rpow_nonneg (hA_nn n) _
  have h2_nn : 0 ≤ ∑' n, B n ^ θ' := tsum_nonneg fun n ↦ Real.rpow_nonneg (hB_nn n) _
  have hbound_sq : ‖f‖ ^ 2 ≤ (ϱ ^ 2) ^ (1 / θ) * (C ^ (-2 : ℝ) * ‖h‖ ^ 2) ^ (1 / θ') := by
    rw [hf_norm_sq]
    exact hholder.trans (mul_le_mul
      (Real.rpow_le_rpow h1_nn htsum_A_le (one_div_pos.mpr hθ_pos).le)
      (Real.rpow_le_rpow h2_nn htsum_B_le (one_div_pos.mpr hθ'_pos).le)
      (Real.rpow_nonneg h2_nn _) (Real.rpow_nonneg (sq_nonneg ϱ) _))
  have hrhs_eq :
      (ϱ ^ 2) ^ (1 / θ) * (C ^ (-2 : ℝ) * ‖h‖ ^ 2) ^ (1 / θ') =
        (C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h‖ ^ (p / (p + 2))) ^ 2 := by
    rw [show 1 / θ = 2 / (p + 2) by dsimp only [θ]; field_simp [hp2_pos.ne'],
      show 1 / θ' = p / (p + 2) by dsimp only [θ']; field_simp [hp.ne', hp2_pos.ne'],
      Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (sq_nonneg ‖h‖),
      sq_rpow_eq_rpow_sq hϱ.le, sq_rpow_eq_rpow_sq (norm_nonneg h),
      show (C ^ (-2 : ℝ)) ^ (p / (p + 2)) = (C ^ (-(p / (p + 2)))) ^ 2 by
        rw [← Real.rpow_mul hC_pos.le, ← Real.rpow_two (C ^ (-(p / (p + 2)))),
          ← Real.rpow_mul hC_pos.le]; congr 1; ring]
    ring
  rw [hrhs_eq] at hbound_sq
  have hrhs_nn : 0 ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h‖ ^ (p / (p + 2)) := by
    positivity
  nlinarith [norm_nonneg f]

/-- Uniform conditional stability estimate under `PiecewiseAssumptionMain ψ τ`, deriving a single
modal eigenvalue lower-bound constant `C > 0` valid across all `ϱ, p > 0` and `f ∈ S_{ϱ, p}`. -/
theorem conditional_stability_estimate_of_piecewise {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hpiece : PiecewiseAssumptionMain ψ τ) :
    ∃ C > 0, (∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) ∧
      ∀ {ϱ p : ℝ}, 0 < ϱ → 0 < p → ∀ {f h : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
        h = forwardOp basis κ ψ τ (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f →
        ‖f‖ ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h‖ ^ (p / (p + 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound_of_piecewise hτ hψ hpiece
    heig.eigval_zero_pos heig.eigval_mono
  exact ⟨C, hC_pos, hC, fun {_ _} hϱ hp {_ _} hf hh ↦
    conditional_stability_estimate heig hτ hψ hϱ hp hf hh hC_pos hC⟩

/-- Uniform conditional stability estimate under `AssumptionMain ψ τ` and continuity on `[0, τ]`. -/
theorem conditional_stability_estimate_of_assumptionMain {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hassump : AssumptionMain ψ τ) :
    ∃ C > 0, (∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) ∧
      ∀ {ϱ p : ℝ}, 0 < ϱ → 0 < p → ∀ {f h : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
        h = forwardOp basis κ ψ τ (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f →
        ‖f‖ ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h‖ ^ (p / (p + 2)) :=
  conditional_stability_estimate_of_piecewise heig hτ hψ (hassump.toPiecewise hψ)

/-- Concrete non-vacuity witness on `unitSquareDomain = (0, 1)²` demonstrating joint
inhabitation of the modal eigenvalue lower bound and conditional stability estimate by both the
piecewise-smooth sign-changing profile `examplePsi` on `[0, π]` and the $C^\infty$ sign-changing
profile `smoothSignChangePsi` on `[0, 2]`. -/
theorem exists_unitSquareDomain_stability_witness :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (f : L2Space unitSquareDomain)
      (hbdd₁ : BddAbove (Set.range fun n ↦ |modalEigenvalue κ examplePsi Real.pi n|))
      (hbdd₂ : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|)),
      IsDirichletLaplacianEigensystem unitSquareDomain basis κ u ∧
      f ∈ sourceSet basis κ (κ 0) 1 ∧ f ≠ 0 ∧
      (∃ C₁ > 0, (∀ n, C₁ / (κ n) ^ 2 ≤ |modalEigenvalue κ examplePsi Real.pi n|) ∧
        ‖f‖ ≤ C₁ ^ (-(1 / 3 : ℝ)) * (κ 0) ^ (2 / 3 : ℝ) *
          ‖forwardOp basis κ examplePsi Real.pi hbdd₁ f‖ ^ (1 / 3 : ℝ)) ∧
      (∃ C₂ > 0, (∀ n, C₂ / (κ n) ^ 2 ≤ |modalEigenvalue κ smoothSignChangePsi 2 n|) ∧
        ‖f‖ ≤ C₂ ^ (-(1 / 3 : ℝ)) * (κ 0) ^ (2 / 3 : ℝ) *
          ‖forwardOp basis κ smoothSignChangePsi 2 hbdd₂ f‖ ^ (1 / 3 : ℝ)) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hbdd₁ := bddAbove_abs_modalEigenvalue heig.eigval_tendsto Real.pi_pos.le
    continuous_examplePsi.continuousOn
  have hbdd₂ := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2)
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hf_mem : basis 0 ∈ sourceSet basis κ (κ 0) 1 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 1, Real.rpow_one]
    exact ⟨basis.memHilbertScale_basis κ 1 0, le_rfl⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_modalEigenvalue_lower_bound_of_piecewise Real.pi_pos
    continuous_examplePsi.continuousOn piecewiseAssumptionMain_examplePsi
    heig.eigval_zero_pos heig.eigval_mono
  have hest₁ := conditional_stability_estimate heig Real.pi_pos
    continuous_examplePsi.continuousOn hκ0_pos one_pos hf_mem rfl hC₁_pos hC₁
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_modalEigenvalue_lower_bound (by norm_num : (0 : ℝ) < 2)
    contDiff_smoothSignChangePsi.continuous.continuousOn assumptionMain_smoothSignChangePsi
    heig.eigval_zero_pos heig.eigval_mono
  have hest₂ := conditional_stability_estimate heig (by norm_num : (0 : ℝ) < 2)
    contDiff_smoothSignChangePsi.continuous.continuousOn hκ0_pos one_pos hf_mem rfl hC₂_pos hC₂
  have h13 : (1 : ℝ) / (1 + 2) = 1 / 3 := by norm_num
  have h23 : (2 : ℝ) / (1 + 2) = 2 / 3 := by norm_num
  rw [h13, h23] at hest₁ hest₂
  exact ⟨basis, κ, u, basis 0, hbdd₁, hbdd₂, heig, hf_mem, basis.orthonormal.ne_zero 0,
    ⟨C₁, hC₁_pos, hC₁, hest₁⟩, ⟨C₂, hC₂_pos, hC₂, hest₂⟩⟩

end ConditionalStability

end Papers.arxiv_2304_08035
