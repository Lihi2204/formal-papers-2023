module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K, "A well-balanced second-order finite
volume approximation for a coupled system of granular flow", arXiv:2310.13971 (v2),
https://arxiv.org/abs/2310.13971. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Finite Volume Schemes for the Hadeler–Kuttler Granular Flow Model

Defines the one-dimensional discrete finite volume schemes for the Hadeler–Kuttler (HK)
coupled system of granular flow on $\Omega = (0, 1)$, following Aggarwal, Gowda, and Kumar
(`arXiv:2310.13971v2`, Sections 2 and 5):

1. **Three-argument minmod limiter and MUSCL spatial reconstruction**:
   - `minmod3` (Section 2.2): the 3-argument minmod limiter on $\mathbb{R}$, with exact
     symmetry, sign preservation, contraction bounds, and `minmod3`-to-`minmod` comparisons.
   - `musclSlope`, `musclLeft`, `musclRight`: cell-centered slope
     $D z_i = 2\theta\,\mathrm{minmod}(z_i - z_{i-1}, \tfrac{1}{2}(z_{i+1} - z_{i-1}),
     z_{i+1} - z_i)$ and piecewise-linear interface reconstructions $z_{i+1/2,L}$,
     $z_{i-1/2,R}$ with convex-combination / monotonicity bounds for $\theta \in [0, 1]$.
2. **Discontinuous numerical fluxes and exchange source term**:
   - `fluxG` (Section 2.1): $G(a, b, c, d) = \max\{(\lvert\max(a, 0)\rvert - 1)b,
     (\lvert\min(c, 0)\rvert - 1)d\}$ for the Eikonal standing-layer equation.
   - `fluxH` (Section 2.1): the discontinuous-flux solver $H(a, b, c, d, e_1, e_2)$ for
     the rolling-layer advection equation with absorbed source $B(x) = \int_0^x f(\xi)\,d\xi$.
   - `exchangeSource` (`S_i^n = v(|\alpha| - 1)`): the standing/rolling exchange term.
3. **First-order, second-order SSP-RK2, and adaptive second-order ($\mathrm{SO}\text{-}\Theta$)
   1D schemes**:
   - `discreteSlope`: finite-difference slope $\alpha_i = (u_{i+1/2} - u_{i-1/2}) / \Delta x$.
   - `firstOrderStepU`, `firstOrderStepV` (Section 2.1): the first-order finite volume scheme.
   - `rkStep1U`, `rkStep1V`, `rkStep2U`, `rkStep2V`, `secondOrderStepU`, `secondOrderStepV`
     (Section 2.2, RK step-1, step-2, and final average): the two-stage SSP-RK2 second-order
     MUSCL scheme.
   - `smoothIndicator`, `interfaceResidual`, `cellResidual`, `cellIndicator`,
     `adaptiveLeft`, `adaptiveRight`, `adaptiveStepU`, `adaptiveStepV`
     (Section 5): the adaptive well-balanced $\mathrm{SO}\text{-}\Theta$ scheme.
4. **Open-table and partially-open-table boundary conditions and finite-domain solvers**
   (Sections 2.1 and 2.3):
   - `openTableBoundaryFluxHLeft`, `openTableBoundaryFluxHRight`,
     `partiallyOpenBoundaryFluxHRight`, `partiallyOpenBoundaryUFirstOrder`,
     `partiallyOpenBoundaryUSecondOrder`, `TableBC1D`, `firstOrderDomainStepU`,
     `firstOrderDomainStepV`, `secondOrderDomainStepU`, `secondOrderDomainStepV`,
     `adaptiveDomainStepU`, `adaptiveDomainStepV`.

## Main declarations

- `Papers.arxiv_2310_13971`: `minmod3`, `minmod3_def`, `minmod3_self`, `minmod3_neg`,
  `minmod3_zero_left`, `minmod3_zero_mid`, `minmod3_zero_right`,
  `minmod3_nonneg_of_nonneg`, `minmod3_nonpos_of_nonpos`,
  `abs_minmod3_le_left`, `abs_minmod3_le_mid`, `abs_minmod3_le_right`,
  `musclSlope`, `musclSlope_def`, `musclLeft`, `musclLeft_def`, `musclRight`, `musclRight_def`,
  `musclLeft_add_musclRight_div_two`, `muscl_mem_Icc_min_max`,
  `musclLeft_nonneg_of_nonneg`, `musclRight_nonneg_of_nonneg`,
  `abs_musclLeft_le_one`, `abs_musclRight_le_one`, `muscl_monotone_bound`,
  `fluxG`, `fluxG_def`, `fluxG_nonpos_of_abs_le_one`, `fluxG_mono_left`, `fluxG_antitone_right`,
  `fluxH`, `fluxH_def`, `fluxH_le_upper`, `fluxH_ge_lower`,
  `exchangeSource`, `exchangeSource_def`, `cellCenter1D`, `cellCenter1D_def`,
  `discreteSlope`, `discreteSlope_def`,
  `firstOrderStepU`, `firstOrderStepV`,
  `rkStep1U`, `rkStep1V`, `rkStep1Alpha`, `rkStep2U`, `rkStep2V`,
  `secondOrderStepU`, `secondOrderStepV`, `secondOrderStepAlpha`,
  `smoothIndicator`, `smoothIndicator_def`, `smoothIndicator_zero`,
  `smoothIndicator_nonneg`, `smoothIndicator_le_one`,
  `interfaceResidual`, `cellResidual`, `cellIndicator`,
  `adaptiveLeft`, `adaptiveRight`, `adaptiveStageU`, `adaptiveStageV`,
  `adaptiveStepU`, `adaptiveStepV`,
  `openTableBoundaryFluxHLeft`, `openTableBoundaryFluxHRight`,
  `partiallyOpenBoundaryFluxHRight`, `partiallyOpenBoundaryUFirstOrder`,
  `partiallyOpenBoundaryUSecondOrder`, `TableBC1D`,
  `firstOrderDomainFluxH`, `firstOrderDomainStepU`, `firstOrderDomainStepV`,
  `adaptiveSlopeDomain1D`, `cellIndicatorDomain1D`,
  `adaptiveDomainStageU`, `adaptiveDomainStageV`,
  `secondOrderDomainStepU`, `secondOrderDomainStepV`,
  `adaptiveDomainStepU`, `adaptiveDomainStepV`,
  `adaptiveDomainStage_of_indicator_zero`, `domainStepU_bdry`.

## Source correspondence

- `arxive.tex` (`arXiv:2310.13971v2`):
  - Section 2.1 (lines 367–437): first-order scheme, fluxes $G$ and $H$, exchange source $S_i^n$,
    and 1D boundary conditions.
  - Section 2.2 (lines 438–508): 3-argument `minmod` slope limiter, MUSCL reconstructions, and
    SSP-RK2 stages.
  - Section 2.3 (lines 511–525): boundary conditions for the second-order scheme.
  - Section 5 (lines 1417–1464): smooth steady-state indicator $\Theta$ and adaptive scheme.

## Formalization Notes

- In the discontinuous flux $H$ (Section 2.1, line 383–391), the first branch (`-a ≥ 0, -c ≥ 0`)
  and the fourth/fifth/sixth branches (`-a ≥ 0, -c ≤ 0`) overlap when `c = 0` and `a ≤ 0`
  (`b ≤ d`). We use strict `c < 0` in the first branch so all six branches partition
  $\mathbb{R}^2$ disjointly; see `README.md#formalization-notes`.
- In Section 2.2 (RK step-2, line 490), the manuscript writes
  $u_{i+1/2}^{n,**} := u_{i+1/2}^{n,*} - \lambda(G_{i+1/2}^{n,*} - G_{i-1/2}^*)$ where the
  consistent SSP-RK2 update matching RK step-1 and Theorem 1's proof is
  $u_{i+1/2}^{n,**} := u_{i+1/2}^{n,*} - \Delta t\,G_{i+1/2}^{n,*}$ (from which
  $\alpha_i^{n,**} = \alpha_i^{n,*} - \lambda(G_{i+1/2}^{n,*} - G_{i-1/2}^{n,*})$ follows);
  similarly the exchange source in Theorem 1's proof has sign $+ \Delta t\,v(|\alpha| - 1)$
  matching the rolling-layer PDE (Section 2, line 352). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_13971

/-! ### 1. Three-Argument Minmod Limiter and MUSCL Reconstruction -/

section Minmod3

/-- Three-argument `minmod` slope limiter: returns the argument of smallest magnitude when all
three real inputs share the same strict sign, and `0` otherwise. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
  else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
  else 0

/-- Definitional unfolding of `minmod3`. -/
theorem minmod3_def (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by rfl

@[simp, grind =]
theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  rw [minmod3_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, not_lt.mpr ha.le]
  · simp
  · simp [ha]

@[simp, grind =]
theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by
  simp [minmod3_def]

@[simp, grind =]
theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by
  simp [minmod3_def]

@[simp, grind =]
theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by
  simp [minmod3_def]

/-- Oddness: $\mathrm{minmod}( -a, -b, -c ) = -\mathrm{minmod}(a, b, c)$. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  rw [minmod3_def, minmod3_def]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · have h1 : ¬(0 < -a ∧ 0 < -b ∧ 0 < -c) := fun h ↦ by linarith [hp.1, h.1]
    have h2 : -a < 0 ∧ -b < 0 ∧ -c < 0 :=
      ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
    simp only [h1, h2, hp, and_self, ↓reduceIte, max_neg_neg]
  · by_cases hn : a < 0 ∧ b < 0 ∧ c < 0
    · have h1 : 0 < -a ∧ 0 < -b ∧ 0 < -c :=
        ⟨by linarith [hn.1], by linarith [hn.2.1], by linarith [hn.2.2]⟩
      simp only [h1, hp, hn, and_self, ↓reduceIte, min_neg_neg]
    · have h1 : ¬(0 < -a ∧ 0 < -b ∧ 0 < -c) := fun h ↦
        hn ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      have h2 : ¬(-a < 0 ∧ -b < 0 ∧ -c < 0) := fun h ↦
        hp ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      simp only [h1, h2, hp, hn, ↓reduceIte, neg_zero]

/-- Evaluation of `minmod3` on strictly positive triples. -/
theorem minmod3_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    minmod3 a b c = min a (min b c) := by
  simp [minmod3_def, ha, hb, hc]

/-- Evaluation of `minmod3` on strictly negative triples. -/
theorem minmod3_of_neg {a b c : ℝ} (ha : a < 0) (hb : b < 0) (hc : c < 0) :
    minmod3 a b c = max a (max b c) := by
  simp [minmod3_def, ha, hb, hc, not_lt.mpr ha.le]

/-- Nonnegativity preservation for `minmod3`. -/
theorem minmod3_nonneg_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) : 0 ≤ minmod3 a b c := by
  rw [minmod3_def]
  split_ifs with hp hn
  · exact le_min hp.1.le (le_min hp.2.1.le hp.2.2.le)
  · linarith [hn.1]
  · exact le_rfl

/-- Nonpositivity preservation for `minmod3`. -/
theorem minmod3_nonpos_of_nonpos {a b c : ℝ} (ha : a ≤ 0) : minmod3 a b c ≤ 0 := by
  rw [minmod3_def]
  split_ifs with hp hn
  · linarith [hp.1]
  · exact max_le hn.1.le (max_le hn.2.1.le hn.2.2.le)
  · exact le_rfl

/-- Upper bound by the first argument when `0 ≤ a`. -/
theorem minmod3_le_left_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) : minmod3 a b c ≤ a := by
  rw [minmod3_def]
  split_ifs with hp hn
  · exact min_le_left _ _
  · linarith [hn.1]
  · exact ha

/-- Upper bound by the third argument when `0 ≤ c`. -/
theorem minmod3_le_right_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) : minmod3 a b c ≤ c := by
  rw [minmod3_def]
  split_ifs with hp hn
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · linarith [hn.2.2]
  · exact hc

/-- Lower bound by the first argument when `a ≤ 0`. -/
theorem minmod3_ge_left_of_nonpos {a b c : ℝ} (ha : a ≤ 0) : a ≤ minmod3 a b c := by
  rw [minmod3_def]
  split_ifs with hp hn
  · linarith [hp.1]
  · exact le_max_left _ _
  · exact ha

/-- Lower bound by the third argument when `c ≤ 0`. -/
theorem minmod3_ge_right_of_nonpos {a b c : ℝ} (hc : c ≤ 0) : c ≤ minmod3 a b c := by
  rw [minmod3_def]
  split_ifs with hp hn
  · linarith [hp.2.2]
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact hc

/-- Contraction bound against the first argument: `|minmod3 a b c| ≤ |a|`. -/
theorem abs_minmod3_le_left (a b c : ℝ) : |minmod3 a b c| ≤ |a| := by
  rw [minmod3_def]
  split_ifs with hp hn
  · rw [abs_of_pos (lt_min hp.1 (lt_min hp.2.1 hp.2.2)), abs_of_pos hp.1]
    exact min_le_left _ _
  · rw [abs_of_neg (max_lt hn.1 (max_lt hn.2.1 hn.2.2)), abs_of_neg hn.1]
    exact neg_le_neg (le_max_left _ _)
  · simp

/-- Contraction bound against the middle argument: `|minmod3 a b c| ≤ |b|`. -/
theorem abs_minmod3_le_mid (a b c : ℝ) : |minmod3 a b c| ≤ |b| := by
  rw [minmod3_def]
  split_ifs with hp hn
  · rw [abs_of_pos (lt_min hp.1 (lt_min hp.2.1 hp.2.2)), abs_of_pos hp.2.1]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [abs_of_neg (max_lt hn.1 (max_lt hn.2.1 hn.2.2)), abs_of_neg hn.2.1]
    exact neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))
  · simp

/-- Contraction bound against the third argument: `|minmod3 a b c| ≤ |c|`. -/
theorem abs_minmod3_le_right (a b c : ℝ) : |minmod3 a b c| ≤ |c| := by
  rw [minmod3_def]
  split_ifs with hp hn
  · rw [abs_of_pos (lt_min hp.1 (lt_min hp.2.1 hp.2.2)), abs_of_pos hp.2.2]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [abs_of_neg (max_lt hn.1 (max_lt hn.2.1 hn.2.2)), abs_of_neg hn.2.2]
    exact neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))
  · simp

/-- Vanishing of `minmod3` when the left and right arguments have nonpositive product. -/
theorem minmod3_eq_zero_of_mul_nonpos {a b c : ℝ} (h : a * c ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_def]
  split_ifs with hp hn
  · linarith [mul_pos hp.1 hp.2.2]
  · linarith [mul_pos_of_neg_of_neg hn.1 hn.2.2]
  · rfl

/-- On a 3-point stencil `(a, (a+c)/2, c)`, `minmod3` agrees with the two-argument `minmod`
from `PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter`. -/
theorem minmod3_midpoint_eq_minmod (a c : ℝ) :
    minmod3 a ((a + c) / 2) c = NumericalAnalysis.FiniteVolume.minmod a c := by
  rw [minmod3_def, NumericalAnalysis.FiniteVolume.minmod_def]
  by_cases hp : 0 < a ∧ 0 < c
  · have hp3 : 0 < a ∧ 0 < (a + c) / 2 ∧ 0 < c := ⟨hp.1, by linarith [hp.1, hp.2], hp.2⟩
    simp only [hp3, and_self, ↓reduceIte]
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, min_eq_left (by linarith : (a + c) / 2 ≤ c),
        min_eq_left (by linarith : a ≤ (a + c) / 2)]
    · rw [min_eq_right hca, min_eq_right (by linarith : c ≤ (a + c) / 2), min_eq_right hca]
  · by_cases hn : a < 0 ∧ c < 0
    · have hp3 : ¬(0 < a ∧ 0 < (a + c) / 2 ∧ 0 < c) := fun h ↦ hp ⟨h.1, h.2.2⟩
      have hn3 : a < 0 ∧ (a + c) / 2 < 0 ∧ c < 0 := ⟨hn.1, by linarith [hn.1, hn.2], hn.2⟩
      simp only [hp3, hn3, hp, and_self, ↓reduceIte]
      rcases le_total a c with hac | hca
      · rw [max_eq_right hac, max_eq_right (by linarith : (a + c) / 2 ≤ c), max_eq_right hac]
      · rw [max_eq_left hca, max_eq_left (by linarith : c ≤ (a + c) / 2),
          max_eq_left (by linarith : (a + c) / 2 ≤ a)]
    · have hp3 : ¬(0 < a ∧ 0 < (a + c) / 2 ∧ 0 < c) := fun h ↦ hp ⟨h.1, h.2.2⟩
      have hn3 : ¬(a < 0 ∧ (a + c) / 2 < 0 ∧ c < 0) := fun h ↦ hn ⟨h.1, h.2.2⟩
      simp only [hp3, hn3, hp, hn, ↓reduceIte]

/-- MUSCL cell-centered slope $D z_i$ with limiter parameter $\theta \in \mathbb{R}$:
$D z_i = 2\theta\,\mathrm{minmod}(z_i - z_{i-1}, \tfrac{1}{2}(z_{i+1} - z_{i-1}), z_{i+1} - z_i)$.
-/
noncomputable def musclSlope (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) : ℝ :=
  2 * θ * minmod3 (z i - z (i - 1)) ((z (i + 1) - z (i - 1)) / 2) (z (i + 1) - z i)

/-- Definitional unfolding of `musclSlope`. -/
theorem musclSlope_def (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) :
    musclSlope θ z i =
      2 * θ * minmod3 (z i - z (i - 1)) ((z (i + 1) - z (i - 1)) / 2) (z (i + 1) - z i) := by rfl

/-- Left interface reconstruction $z_{i+1/2, L} = z_i + \tfrac{1}{2} D z_i$. -/
noncomputable def musclLeft (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) : ℝ :=
  z i + (1 / 2 : ℝ) * musclSlope θ z i

/-- Definitional unfolding of `musclLeft`. -/
theorem musclLeft_def (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) :
    musclLeft θ z i = z i + (1 / 2 : ℝ) * musclSlope θ z i := by rfl

/-- Right interface reconstruction $z_{i-1/2, R} = z_i - \tfrac{1}{2} D z_i$. -/
noncomputable def musclRight (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) : ℝ :=
  z i - (1 / 2 : ℝ) * musclSlope θ z i

/-- Definitional unfolding of `musclRight`. -/
theorem musclRight_def (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) :
    musclRight θ z i = z i - (1 / 2 : ℝ) * musclSlope θ z i := by rfl

@[simp, grind =]
theorem musclSlope_zero (z : ℤ → ℝ) (i : ℤ) : musclSlope 0 z i = 0 := by
  simp [musclSlope_def]

@[simp, grind =]
theorem musclLeft_zero (z : ℤ → ℝ) (i : ℤ) : musclLeft 0 z i = z i := by
  simp [musclLeft_def]

@[simp, grind =]
theorem musclRight_zero (z : ℤ → ℝ) (i : ℤ) : musclRight 0 z i = z i := by
  simp [musclRight_def]

/-- Cell-average conservation: $\tfrac{1}{2}(z_{i+1/2,L} + z_{i-1/2,R}) = z_i$. -/
theorem musclLeft_add_musclRight_div_two (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) :
    (musclLeft θ z i + musclRight θ z i) / 2 = z i := by
  rw [musclLeft_def, musclRight_def]; ring

/-- Relation between `musclSlope` and two-argument `minmod`. -/
theorem musclSlope_eq_two_mul_theta_mul_minmod (θ : ℝ) (z : ℤ → ℝ) (i : ℤ) :
    musclSlope θ z i =
      2 * θ * NumericalAnalysis.FiniteVolume.minmod (z i - z (i - 1)) (z (i + 1) - z i) := by
  rw [musclSlope_def, show (z (i + 1) - z (i - 1)) / 2 =
      ((z i - z (i - 1)) + (z (i + 1) - z i)) / 2 by ring, minmod3_midpoint_eq_minmod]

/-- Monotonicity / local extremum bound: for $\theta \in [0, 1]$, both
`musclLeft θ z i` and `musclRight θ z (i + 1)` lie in $[\min(z_i, z_{i+1}), \max(z_i, z_{i+1})]$.
-/
theorem muscl_mem_Icc_min_max {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : ℤ → ℝ) (i : ℤ) :
    (min (z i) (z (i + 1)) ≤ musclLeft θ z i ∧ musclLeft θ z i ≤ max (z i) (z (i + 1))) ∧
    (min (z i) (z (i + 1)) ≤ musclRight θ z (i + 1) ∧
      musclRight θ z (i + 1) ≤ max (z i) (z (i + 1))) := by
  have hL : min (z i) (z (i + 1)) ≤ musclLeft θ z i ∧
      musclLeft θ z i ≤ max (z i) (z (i + 1)) := by
    rw [musclLeft_def, musclSlope_def]
    set m := minmod3 (z i - z (i - 1)) ((z (i + 1) - z (i - 1)) / 2) (z (i + 1) - z i)
    have hEq : z i + (1 / 2 : ℝ) * (2 * θ * m) = z i + θ * m := by ring
    rw [hEq]
    rcases le_total (z i) (z (i + 1)) with hle | hle
    · have h0 : 0 ≤ z (i + 1) - z i := sub_nonneg.mpr hle
      have hm0 : 0 ≤ m := by
        rw [show m = minmod3 (z i - z (i - 1)) ((z (i + 1) - z (i - 1)) / 2) (z (i + 1) - z i)
          from rfl, minmod3_def]
        split_ifs with hp hn
        · exact le_min hp.1.le (le_min hp.2.1.le hp.2.2.le)
        · linarith [hn.2.2]
        · exact le_rfl
      have hm1 : m ≤ z (i + 1) - z i := minmod3_le_right_of_nonneg h0
      constructor
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    · have h0 : z (i + 1) - z i ≤ 0 := sub_nonpos.mpr hle
      have hm0 : m ≤ 0 := by
        rw [show m = minmod3 (z i - z (i - 1)) ((z (i + 1) - z (i - 1)) / 2) (z (i + 1) - z i)
          from rfl, minmod3_def]
        split_ifs with hp hn
        · linarith [hp.2.2]
        · exact max_le hn.1.le (max_le hn.2.1.le hn.2.2.le)
        · exact le_rfl
      have hm1 : z (i + 1) - z i ≤ m := minmod3_ge_right_of_nonpos h0
      constructor
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact le_trans (by nlinarith) (le_max_left _ _)
  have hR : min (z i) (z (i + 1)) ≤ musclRight θ z (i + 1) ∧
      musclRight θ z (i + 1) ≤ max (z i) (z (i + 1)) := by
    rw [musclRight_def, musclSlope_def]
    have hsub : i + 1 - 1 = i := by ring
    rw [hsub]
    set m := minmod3 (z (i + 1) - z i) ((z (i + 1 + 1) - z i) / 2) (z (i + 1 + 1) - z (i + 1))
    have hEq : z (i + 1) - (1 / 2 : ℝ) * (2 * θ * m) = z (i + 1) - θ * m := by ring
    rw [hEq]
    rcases le_total (z i) (z (i + 1)) with hle | hle
    · have h0 : 0 ≤ z (i + 1) - z i := sub_nonneg.mpr hle
      have hm0 : 0 ≤ m := minmod3_nonneg_of_nonneg h0
      have hm1 : m ≤ z (i + 1) - z i := minmod3_le_left_of_nonneg h0
      constructor
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    · have h0 : z (i + 1) - z i ≤ 0 := sub_nonpos.mpr hle
      have hm0 : m ≤ 0 := minmod3_nonpos_of_nonpos h0
      have hm1 : z (i + 1) - z i ≤ m := minmod3_ge_left_of_nonpos h0
      constructor
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact le_trans (by nlinarith) (le_max_left _ _)
  exact ⟨hL, hR⟩

/-- Nonnegativity preservation for `musclLeft` when $\theta \in [0, 1]$. -/
theorem musclLeft_nonneg_of_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℤ → ℝ}
    (hz : ∀ j, 0 ≤ z j) (i : ℤ) : 0 ≤ musclLeft θ z i :=
  (le_min (hz i) (hz (i + 1))).trans (muscl_mem_Icc_min_max hθ0 hθ1 z i).1.1

/-- Nonnegativity preservation for `musclRight` when $\theta \in [0, 1]$. -/
theorem musclRight_nonneg_of_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℤ → ℝ}
    (hz : ∀ j, 0 ≤ z j) (i : ℤ) : 0 ≤ musclRight θ z i := by
  have h := (muscl_mem_Icc_min_max hθ0 hθ1 z (i - 1)).2.1
  rw [show i - 1 + 1 = i by ring] at h
  exact (le_min (hz (i - 1)) (hz i)).trans h

/-- Upper-bound preservation for `musclLeft` when $\theta \in [0, 1]$. -/
theorem musclLeft_le_of_le {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℤ → ℝ}
    (hz : ∀ j, z j ≤ M) (i : ℤ) : musclLeft θ z i ≤ M :=
  (muscl_mem_Icc_min_max hθ0 hθ1 z i).1.2.trans (max_le (hz i) (hz (i + 1)))

/-- Upper-bound preservation for `musclRight` when $\theta \in [0, 1]$. -/
theorem musclRight_le_of_le {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℤ → ℝ}
    (hz : ∀ j, z j ≤ M) (i : ℤ) : musclRight θ z i ≤ M := by
  have h := (muscl_mem_Icc_min_max hθ0 hθ1 z (i - 1)).2.2
  rw [show i - 1 + 1 = i by ring] at h
  exact h.trans (max_le (hz (i - 1)) (hz i))

/-- Slope-bound preservation (`|z| ≤ 1`) under `musclLeft` for $\theta \in [0, 1]$. -/
theorem abs_musclLeft_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℤ → ℝ}
    (hz : ∀ j, |z j| ≤ 1) (i : ℤ) : |musclLeft θ z i| ≤ 1 := by
  have h := (muscl_mem_Icc_min_max hθ0 hθ1 z i).1
  rw [abs_le]
  exact ⟨(le_min (abs_le.mp (hz i)).1 (abs_le.mp (hz (i + 1))).1).trans h.1,
    h.2.trans (max_le (abs_le.mp (hz i)).2 (abs_le.mp (hz (i + 1))).2)⟩

/-- Slope-bound preservation (`|z| ≤ 1`) under `musclRight` for $\theta \in [0, 1]$. -/
theorem abs_musclRight_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ℤ → ℝ}
    (hz : ∀ j, |z j| ≤ 1) (i : ℤ) : |musclRight θ z i| ≤ 1 := by
  have h := (muscl_mem_Icc_min_max hθ0 hθ1 z (i - 1)).2
  rw [show i - 1 + 1 = i by ring] at h
  rw [abs_le]
  exact ⟨(le_min (abs_le.mp (hz (i - 1))).1 (abs_le.mp (hz i)).1).trans h.1,
    h.2.trans (max_le (abs_le.mp (hz (i - 1))).2 (abs_le.mp (hz i)).2)⟩

/-- Cell-level monotonicity separation for a nondecreasing sequence $B$: for all
$\theta \in [0, 1]$, both reconstructed values at the left cell face $i - 1/2$ are $\le B_i$,
and both reconstructed values at the right cell face $i + 1/2$ are $\ge B_i$. -/
theorem muscl_monotone_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {B : ℤ → ℝ}
    (hB : Monotone B) (i : ℤ) :
    musclLeft θ B (i - 1) ≤ B i ∧ musclRight θ B i ≤ B i ∧
    B i ≤ musclLeft θ B i ∧ B i ≤ musclRight θ B (i + 1) := by
  have h1 := (muscl_mem_Icc_min_max hθ0 hθ1 B (i - 1))
  have h2 := (muscl_mem_Icc_min_max hθ0 hθ1 B i)
  have hmono1 : B (i - 1) ≤ B i := hB (by omega)
  have hmono2 : B i ≤ B (i + 1) := hB (by omega)
  rw [show i - 1 + 1 = i by ring] at h1
  refine ⟨h1.1.2.trans (max_le hmono1 le_rfl), h1.2.2.trans (max_le hmono1 le_rfl),
    (le_min le_rfl hmono2).trans h2.1.1, (le_min le_rfl hmono2).trans h2.2.1⟩

end Minmod3

/-! ### 2. Numerical Fluxes $G$ and $H$ and Exchange Source Term -/

section Fluxes

/-- Numerical flux $G$ for the Eikonal standing-layer equation:
$G(a, b, c, d) = \max\{(|\max(a, 0)| - 1)b,\; (|\min(c, 0)| - 1)d\}$. -/
noncomputable def fluxG (a b c d : ℝ) : ℝ :=
  max ((|max a 0| - 1) * b) ((|min c 0| - 1) * d)

/-- Definitional unfolding of `fluxG`. -/
theorem fluxG_def (a b c d : ℝ) :
    fluxG a b c d = max ((|max a 0| - 1) * b) ((|min c 0| - 1) * d) := by rfl

/-- Simplified positive-part form of `fluxG`: $|\max(a, 0)| = \max(a, 0)$ and
$|\min(c, 0)| = -\min(c, 0) = \max(-c, 0)$. -/
theorem fluxG_eq_max_parts (a b c d : ℝ) :
    fluxG a b c d = max ((max a 0 - 1) * b) ((max (-c) 0 - 1) * d) := by
  rw [fluxG_def, abs_of_nonneg (le_max_right a 0), abs_of_nonpos (min_le_right c 0)]
  have hmc : -min c 0 = max (-c) 0 := by
    rcases le_total c 0 with hc | hc
    · rw [min_eq_left hc, max_eq_left (by linarith)]
    · rw [min_eq_right hc, max_eq_right (by linarith), neg_zero]
  rw [hmc]

/-- Whenever $|a| \le 1$, $|c| \le 1$, and $b, d \ge 0$, the standing-layer flux satisfies
$G(a, b, c, d) \le 0$. -/
theorem fluxG_nonpos_of_abs_le_one {a b c d : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) : fluxG a b c d ≤ 0 := by
  rw [fluxG_eq_max_parts]
  have h1 : max a 0 - 1 ≤ 0 := by
    have := (abs_le.mp ha).2
    linarith [max_le this (by norm_num : (0 : ℝ) ≤ 1)]
  have h2 : max (-c) 0 - 1 ≤ 0 := by
    have := (abs_le.mp hc).1
    linarith [max_le (show -c ≤ 1 by linarith) (by norm_num : (0 : ℝ) ≤ 1)]
  exact max_le (mul_nonpos_of_nonpos_of_nonneg h1 hb) (mul_nonpos_of_nonpos_of_nonneg h2 hd)

/-- Monotonicity of `fluxG` in its first argument $a$ for $b \ge 0$. -/
theorem fluxG_mono_left {a₁ a₂ b c d : ℝ} (hb : 0 ≤ b) (ha : a₁ ≤ a₂) :
    fluxG a₁ b c d ≤ fluxG a₂ b c d := by
  rw [fluxG_eq_max_parts, fluxG_eq_max_parts]
  exact max_le_max_right _ (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (max_le_max_right 0 ha) 1) hb)

/-- Antitonicity of `fluxG` in its third argument $c$ for $d \ge 0$. -/
theorem fluxG_antitone_right {a b c₁ c₂ d : ℝ} (hd : 0 ≤ d) (hc : c₁ ≤ c₂) :
    fluxG a b c₂ d ≤ fluxG a b c₁ d := by
  rw [fluxG_eq_max_parts, fluxG_eq_max_parts]
  exact max_le_max_left _ (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (max_le_max_right 0 (neg_le_neg hc)) 1) hd)

/-- Lipschitz increment bound for `fluxG` in $a$: for $a_1 \le a_2$ and $b \ge 0$,
$G(a_2, b, c, d) - G(a_1, b, c, d) \le b(a_2 - a_1)$. -/
theorem fluxG_sub_le_left {a₁ a₂ b c d : ℝ} (hb : 0 ≤ b) (ha : a₁ ≤ a₂) :
    fluxG a₂ b c d - fluxG a₁ b c d ≤ b * (a₂ - a₁) := by
  rw [fluxG_eq_max_parts, fluxG_eq_max_parts]
  have hdiff : max a₂ 0 - max a₁ 0 ≤ a₂ - a₁ := by
    rcases le_total a₁ 0 with h1 | h1 <;> rcases le_total a₂ 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]
  have hmul : (max a₂ 0 - 1) * b - (max a₁ 0 - 1) * b ≤ b * (a₂ - a₁) := by nlinarith
  have hmax : max ((max a₂ 0 - 1) * b) ((max (-c) 0 - 1) * d) ≤
      max ((max a₁ 0 - 1) * b) ((max (-c) 0 - 1) * d) + b * (a₂ - a₁) := by
    refine max_le ?_ ?_
    · linarith [le_max_left ((max a₁ 0 - 1) * b) ((max (-c) 0 - 1) * d)]
    · have : 0 ≤ b * (a₂ - a₁) := mul_nonneg hb (sub_nonneg.mpr ha)
      linarith [le_max_right ((max a₁ 0 - 1) * b) ((max (-c) 0 - 1) * d)]
  linarith

/-- Lipschitz increment bound for `fluxG` in $c$: for $c_1 \le c_2$ and $d \ge 0$,
$G(a, b, c_1, d) - G(a, b, c_2, d) \le d(c_2 - c_1)$. -/
theorem fluxG_sub_le_right {a b c₁ c₂ d : ℝ} (hd : 0 ≤ d) (hc : c₁ ≤ c₂) :
    fluxG a b c₁ d - fluxG a b c₂ d ≤ d * (c₂ - c₁) := by
  rw [fluxG_eq_max_parts, fluxG_eq_max_parts]
  have hdiff : max (-c₁) 0 - max (-c₂) 0 ≤ c₂ - c₁ := by
    rcases le_total (-c₁) 0 with h1 | h1 <;> rcases le_total (-c₂) 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; linarith
  have hmul : (max (-c₁) 0 - 1) * d - (max (-c₂) 0 - 1) * d ≤ d * (c₂ - c₁) := by nlinarith
  have hmax : max ((max a 0 - 1) * b) ((max (-c₁) 0 - 1) * d) ≤
      max ((max a 0 - 1) * b) ((max (-c₂) 0 - 1) * d) + d * (c₂ - c₁) := by
    refine max_le ?_ ?_
    · have : 0 ≤ d * (c₂ - c₁) := mul_nonneg hd (sub_nonneg.mpr hc)
      linarith [le_max_left ((max a 0 - 1) * b) ((max (-c₂) 0 - 1) * d)]
    · linarith [le_max_right ((max a 0 - 1) * b) ((max (-c₂) 0 - 1) * d)]
  linarith

/-- Evaluation of `fluxG` when `a = 1`, `c = 1`, and `d ≥ 0`: `fluxG 1 b 1 d = 0`. -/
theorem fluxG_one_one {b d : ℝ} (hd : 0 ≤ d) : fluxG 1 b 1 d = 0 := by
  rw [fluxG_eq_max_parts]
  have h1 : (max (1 : ℝ) 0 - 1) * b = 0 := by norm_num
  have h2 : (max (-1 : ℝ) 0 - 1) * d = -d := by norm_num
  rw [h1, h2, max_eq_left (by linarith)]

/-- Evaluation of `fluxG` when `a = -1`, `c = -1`, and `b ≥ 0`: `fluxG (-1) b (-1) d = 0`. -/
theorem fluxG_neg_one_neg_one {b d : ℝ} (hb : 0 ≤ b) : fluxG (-1) b (-1) d = 0 := by
  rw [fluxG_eq_max_parts]
  have h1 : (max (-1 : ℝ) 0 - 1) * b = -b := by norm_num
  have h2 : (max (-(-1 : ℝ)) 0 - 1) * d = 0 := by norm_num
  rw [h1, h2, max_eq_right (by linarith)]

/-- Evaluation of `fluxG` at the peak `a = 1`, `c = -1`: `fluxG 1 b (-1) d = 0`. -/
theorem fluxG_one_neg_one (b d : ℝ) : fluxG 1 b (-1) d = 0 := by
  rw [fluxG_eq_max_parts]
  norm_num

/-- Discontinuous-flux numerical solver $H(a, b, c, d, e_1, e_2)$ for the
rolling-layer advection equation with absorbed source $B$, using strict $c < 0$ in the
first branch so all six $(a, c)$ regions partition $\mathbb{R}^2$ disjointly. -/
noncomputable def fluxH (a b c d e₁ e₂ : ℝ) : ℝ :=
  if a ≤ 0 ∧ c < 0 then -a * b - e₁
  else if 0 < a ∧ 0 ≤ c then -c * d - e₂
  else if 0 < a ∧ c < 0 then (-c * e₁ + a * e₂) / (c - a)
  else if d < b then -a * b - e₁
  else if b < d then -c * d - e₂
  else -(1 / 2 : ℝ) * (a * b + c * d + e₁ + e₂)

/-- Definitional unfolding of `fluxH`. -/
theorem fluxH_def (a b c d e₁ e₂ : ℝ) :
    fluxH a b c d e₁ e₂ =
      if a ≤ 0 ∧ c < 0 then -a * b - e₁
      else if 0 < a ∧ 0 ≤ c then -c * d - e₂
      else if 0 < a ∧ c < 0 then (-c * e₁ + a * e₂) / (c - a)
      else if d < b then -a * b - e₁
      else if b < d then -c * d - e₂
      else -(1 / 2 : ℝ) * (a * b + c * d + e₁ + e₂) := by rfl

/-- First branch of `fluxH`: when `a ≤ 0` and `c < 0`, `fluxH = -a * b - e₁`. -/
theorem fluxH_of_nonpos_of_neg {a c : ℝ} (ha : a ≤ 0) (hc : c < 0) (b d e₁ e₂ : ℝ) :
    fluxH a b c d e₁ e₂ = -a * b - e₁ := by
  simp [fluxH_def, ha, hc]

/-- Second branch of `fluxH`: when `0 < a` and `0 ≤ c`, `fluxH = -c * d - e₂`. -/
theorem fluxH_of_pos_of_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (b d e₁ e₂ : ℝ) :
    fluxH a b c d e₁ e₂ = -c * d - e₂ := by
  simp [fluxH_def, not_le.mpr ha, ha, hc]

/-- Third (transonic peak) branch of `fluxH`: when `0 < a` and `c < 0`,
`fluxH = (-c * e₁ + a * e₂) / (c - a)`. -/
theorem fluxH_of_pos_of_neg {a c : ℝ} (ha : 0 < a) (hc : c < 0) (b d e₁ e₂ : ℝ) :
    fluxH a b c d e₁ e₂ = (-c * e₁ + a * e₂) / (c - a) := by
  simp [fluxH_def, not_le.mpr ha, not_le.mpr hc, ha, hc]

/-- Sharp upper bound on `fluxH` in terms of `min e₁ e₂` (in particular $\ge B_i$ at face
$i + 1/2$ when $B$ is nondecreasing): for $b, d \ge 0$,
$H(a, b, c, d, e_1, e_2) \le \max(-a, 0)\,b - \min(e_1, e_2)$. -/
theorem fluxH_le_upper {a b c d e₁ e₂ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    fluxH a b c d e₁ e₂ ≤ max (-a) 0 * b - min e₁ e₂ := by
  set m := min e₁ e₂
  have he₁ : m ≤ e₁ := min_le_left e₁ e₂
  have he₂ : m ≤ e₂ := min_le_right e₁ e₂
  rw [fluxH_def]
  have hmax : 0 ≤ max (-a) 0 * b := mul_nonneg (le_max_right _ _) hb
  split_ifs with h1 h2 h3 h4 h5
  · have : max (-a) 0 = -a := max_eq_left (by linarith [h1.1])
    rw [this]; linarith
  · have : 0 ≤ c * d := mul_nonneg h2.2 hd
    linarith
  · have hca : 0 < a - c := by linarith [h3.1, h3.2]
    have hnum : (-c) * e₁ + a * e₂ ≥ (a - c) * m := by nlinarith [h3.1, h3.2]
    have hquot : (-c * e₁ + a * e₂) / (c - a) ≤ -m := by
      rw [show c - a = -(a - c) by ring, div_neg, neg_le_neg_iff]
      exact (le_div_iff₀ hca).mpr (by linarith)
    linarith
  · have ha : a ≤ 0 := by
      by_contra h
      push Not at h
      by_cases hc : 0 ≤ c
      · exact h2 ⟨h, hc⟩
      · exact h3 ⟨h, not_le.mp hc⟩
    have : max (-a) 0 = -a := max_eq_left (by linarith)
    rw [this]; linarith
  · have hc : 0 ≤ c := by
      by_contra h
      push Not at h
      by_cases ha : a ≤ 0
      · exact h1 ⟨ha, h⟩
      · exact h3 ⟨not_le.mp ha, h⟩
    have : 0 ≤ c * d := mul_nonneg hc hd
    linarith
  · have ha : a ≤ 0 := by
      by_contra h
      push Not at h
      by_cases hc : 0 ≤ c
      · exact h2 ⟨h, hc⟩
      · exact h3 ⟨h, not_le.mp hc⟩
    have hc : 0 ≤ c := by
      by_contra h
      push Not at h
      exact h1 ⟨ha, h⟩
    have hcd : 0 ≤ c * d := mul_nonneg hc hd
    have hmaxa : max (-a) 0 = -a := max_eq_left (by linarith)
    have hab : 0 ≤ (-a) * b := mul_nonneg (by linarith) hb
    rw [hmaxa]; linarith

/-- Sharp lower bound on `fluxH` in terms of `max e₁ e₂` (in particular $\le B_i$ at face
$i - 1/2$ when $B$ is nondecreasing): for $b, d \ge 0$,
$-\max(c, 0)\,d - \max(e_1, e_2) \le H(a, b, c, d, e_1, e_2)$. -/
theorem fluxH_ge_lower {a b c d e₁ e₂ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    -(max c 0 * d) - max e₁ e₂ ≤ fluxH a b c d e₁ e₂ := by
  set m := max e₁ e₂
  have he₁ : e₁ ≤ m := le_max_left e₁ e₂
  have he₂ : e₂ ≤ m := le_max_right e₁ e₂
  rw [fluxH_def]
  have hmax : 0 ≤ max c 0 * d := mul_nonneg (le_max_right _ _) hd
  split_ifs with h1 h2 h3 h4 h5
  · have : 0 ≤ (-a) * b := mul_nonneg (by linarith [h1.1]) hb
    linarith
  · have : max c 0 = c := max_eq_left h2.2
    rw [this]; linarith
  · have hca : 0 < a - c := by linarith [h3.1, h3.2]
    have hnum : (-c) * e₁ + a * e₂ ≤ (a - c) * m := by nlinarith [h3.1, h3.2]
    have hquot : -m ≤ (-c * e₁ + a * e₂) / (c - a) := by
      rw [show c - a = -(a - c) by ring, div_neg, neg_le_neg_iff]
      exact (div_le_iff₀ hca).mpr (by linarith)
    linarith
  · have ha : a ≤ 0 := by
      by_contra h
      push Not at h
      by_cases hc : 0 ≤ c
      · exact h2 ⟨h, hc⟩
      · exact h3 ⟨h, not_le.mp hc⟩
    have : 0 ≤ (-a) * b := mul_nonneg (by linarith) hb
    linarith
  · have hc : 0 ≤ c := by
      by_contra h
      push Not at h
      by_cases ha : a ≤ 0
      · exact h1 ⟨ha, h⟩
      · exact h3 ⟨not_le.mp ha, h⟩
    have : max c 0 = c := max_eq_left hc
    rw [this]; linarith
  · have ha : a ≤ 0 := by
      by_contra h
      push Not at h
      by_cases hc : 0 ≤ c
      · exact h2 ⟨h, hc⟩
      · exact h3 ⟨h, not_le.mp hc⟩
    have hc : 0 ≤ c := by
      by_contra h
      push Not at h
      exact h1 ⟨ha, h⟩
    have hab : 0 ≤ (-a) * b := mul_nonneg (by linarith) hb
    have hcd : 0 ≤ c * d := mul_nonneg hc hd
    have hmaxc : max c 0 = c := max_eq_left hc
    rw [hmaxc]; linarith

/-- Exchange source term $S(\alpha, v) = v(|\alpha| - 1)$ between the standing and rolling layers.
-/
def exchangeSource (a v : ℝ) : ℝ :=
  v * (|a| - 1)

/-- Definitional unfolding of `exchangeSource`. -/
theorem exchangeSource_def (a v : ℝ) : exchangeSource a v = v * (|a| - 1) := by rfl

@[simp, grind =]
theorem exchangeSource_of_abs_eq_one {a : ℝ} (ha : |a| = 1) (v : ℝ) :
    exchangeSource a v = 0 := by
  simp [exchangeSource_def, ha]

@[simp, grind =]
theorem exchangeSource_zero_right (a : ℝ) : exchangeSource a 0 = 0 := by
  simp [exchangeSource_def]

end Fluxes

/-! ### 3. First-Order, Second-Order SSP-RK2, and Adaptive 1D Schemes -/

section Schemes1D

/-- Cell center $x_i = (i - \tfrac{1}{2})\Delta x$ of cell $C_i = [x_{i-1/2}, x_{i+1/2})$
for grid points $x_{i+1/2} = i \Delta x$. -/
noncomputable def cellCenter1D (dx : ℝ) (i : ℤ) : ℝ :=
  ((i : ℝ) - 1 / 2) * dx

/-- Definitional unfolding of `cellCenter1D`. -/
theorem cellCenter1D_def (dx : ℝ) (i : ℤ) :
    cellCenter1D dx i = ((i : ℝ) - 1 / 2) * dx := by rfl

/-- Cell-centered discrete spatial derivative $\alpha_i = (u_{i+1/2} - u_{i-1/2}) / \Delta x$,
where grid vertex `i` stores $u_{i+1/2}$ (`x_{i+1/2} = i \Delta x`). -/
noncomputable def discreteSlope (dx : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (u i - u (i - 1)) / dx

/-- Definitional unfolding of `discreteSlope`. -/
theorem discreteSlope_def (dx : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    discreteSlope dx u i = (u i - u (i - 1)) / dx := by rfl

/-- First-order scheme update for $u_{i+1/2}$. -/
noncomputable def firstOrderStepU (dx dt : ℝ) (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  u i - dt * fluxG (α i) (v i) (α (i + 1)) (v (i + 1))

/-- Definitional unfolding of `firstOrderStepU`. -/
theorem firstOrderStepU_def (dx dt : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    firstOrderStepU dx dt u v i =
      u i - dt * fluxG (discreteSlope dx u i) (v i)
        (discreteSlope dx u (i + 1)) (v (i + 1)) := by rfl

/-- First-order scheme update for $v_i$. -/
noncomputable def firstOrderStepV (dx dt : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  let lam := dt / dx
  v i - lam * (fluxH (α i) (v i) (α (i + 1)) (v (i + 1)) (B i) (B (i + 1)) -
      fluxH (α (i - 1)) (v (i - 1)) (α i) (v i) (B (i - 1)) (B i)) +
    dt * exchangeSource (α i) (v i)

/-- Definitional unfolding of `firstOrderStepV`. -/
theorem firstOrderStepV_def (dx dt : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    firstOrderStepV dx dt B u v i =
      v i - (dt / dx) *
        (fluxH (discreteSlope dx u i) (v i) (discreteSlope dx u (i + 1)) (v (i + 1))
          (B i) (B (i + 1)) -
        fluxH (discreteSlope dx u (i - 1)) (v (i - 1)) (discreteSlope dx u i) (v i)
          (B (i - 1)) (B i)) +
      dt * exchangeSource (discreteSlope dx u i) (v i) := by rfl

/-- Second-order MUSCL RK step-1 update for $u_{i+1/2}^{n,*}$. -/
noncomputable def rkStep1U (dx dt θ : ℝ) (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  u i - dt * fluxG (musclLeft θ α i) (musclLeft θ v i)
    (musclRight θ α (i + 1)) (musclRight θ v (i + 1))

/-- Definitional unfolding of `rkStep1U`. -/
theorem rkStep1U_def (dx dt θ : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    rkStep1U dx dt θ u v i =
      u i - dt * fluxG (musclLeft θ (discreteSlope dx u) i) (musclLeft θ v i)
        (musclRight θ (discreteSlope dx u) (i + 1)) (musclRight θ v (i + 1)) := by rfl

/-- Second-order MUSCL RK step-1 slope
$\alpha_i^{n,*} = (u_{i+1/2}^{n,*} - u_{i-1/2}^{n,*}) / \Delta x$. -/
noncomputable def rkStep1Alpha (dx dt θ : ℝ) (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  discreteSlope dx (rkStep1U dx dt θ u v) i

/-- Definitional unfolding of `rkStep1Alpha`. -/
theorem rkStep1Alpha_def (dx dt θ : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    rkStep1Alpha dx dt θ u v i = discreteSlope dx (rkStep1U dx dt θ u v) i := by rfl

/-- Flux-difference identity for $\alpha_i^{n,*}$ when $\Delta x \ne 0$:
$\alpha_i^{n,*} = \alpha_i^n - \lambda (G_{i+1/2}^n - G_{i-1/2}^n)$. -/
theorem rkStep1Alpha_eq {dx : ℝ} (hdx : dx ≠ 0) (dt θ : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    rkStep1Alpha dx dt θ u v i =
      discreteSlope dx u i - (dt / dx) *
        (fluxG (musclLeft θ (discreteSlope dx u) i) (musclLeft θ v i)
          (musclRight θ (discreteSlope dx u) (i + 1)) (musclRight θ v (i + 1)) -
        fluxG (musclLeft θ (discreteSlope dx u) (i - 1)) (musclLeft θ v (i - 1))
          (musclRight θ (discreteSlope dx u) i) (musclRight θ v i)) := by
  rw [rkStep1Alpha_def, discreteSlope_def, rkStep1U_def, rkStep1U_def, discreteSlope_def]
  rw [show i - 1 + 1 = i by ring]
  field_simp [hdx]
  ring

/-- Second-order MUSCL RK step-1 update for $v_i^{n,*}$ using the exchange source
$+\Delta t\,v_{i+1/2,L}^n(|\alpha_{i+1/2,L}^n| - 1)$. -/
noncomputable def rkStep1V (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  let lam := dt / dx
  v i - lam *
    (fluxH (musclLeft θ α i) (musclLeft θ v i)
        (musclRight θ α (i + 1)) (musclRight θ v (i + 1))
        (musclLeft θ B i) (musclRight θ B (i + 1)) -
      fluxH (musclLeft θ α (i - 1)) (musclLeft θ v (i - 1))
        (musclRight θ α i) (musclRight θ v i)
        (musclLeft θ B (i - 1)) (musclRight θ B i)) +
    dt * exchangeSource (musclLeft θ α i) (musclLeft θ v i)

/-- Definitional unfolding of `rkStep1V`. -/
theorem rkStep1V_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    rkStep1V dx dt θ B u v i =
      v i - (dt / dx) *
        (fluxH (musclLeft θ (discreteSlope dx u) i) (musclLeft θ v i)
            (musclRight θ (discreteSlope dx u) (i + 1)) (musclRight θ v (i + 1))
            (musclLeft θ B i) (musclRight θ B (i + 1)) -
          fluxH (musclLeft θ (discreteSlope dx u) (i - 1)) (musclLeft θ v (i - 1))
            (musclRight θ (discreteSlope dx u) i) (musclRight θ v i)
            (musclLeft θ B (i - 1)) (musclRight θ B i)) +
        dt * exchangeSource (musclLeft θ (discreteSlope dx u) i) (musclLeft θ v i) := by rfl

/-- Second-order MUSCL RK step-2 update for $u_{i+1/2}^{n,**}$ (applying `rkStep1U` to the
stage-1 state $(u^{n,*}, v^{n,*})$). -/
noncomputable def rkStep2U (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  rkStep1U dx dt θ (rkStep1U dx dt θ u v) (rkStep1V dx dt θ B u v) i

/-- Definitional unfolding of `rkStep2U`. -/
theorem rkStep2U_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    rkStep2U dx dt θ B u v i =
      rkStep1U dx dt θ (rkStep1U dx dt θ u v) (rkStep1V dx dt θ B u v) i := by rfl

/-- Second-order MUSCL RK step-2 update for $v_i^{n,**}$ (applying `rkStep1V` to the stage-1
state $(u^{n,*}, v^{n,*})$). -/
noncomputable def rkStep2V (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  rkStep1V dx dt θ B (rkStep1U dx dt θ u v) (rkStep1V dx dt θ B u v) i

/-- Definitional unfolding of `rkStep2V`. -/
theorem rkStep2V_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    rkStep2V dx dt θ B u v i =
      rkStep1V dx dt θ B (rkStep1U dx dt θ u v) (rkStep1V dx dt θ B u v) i := by rfl

/-- Full SSP-RK2 second-order update for $u_{i+1/2}^{n+1} = \tfrac{1}{2}(u_{i+1/2}^n +
u_{i+1/2}^{n,**})$. -/
noncomputable def secondOrderStepU (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (u i + rkStep2U dx dt θ B u v i)

/-- Definitional unfolding of `secondOrderStepU`. -/
theorem secondOrderStepU_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    secondOrderStepU dx dt θ B u v i = (1 / 2 : ℝ) * (u i + rkStep2U dx dt θ B u v i) := by rfl

/-- Full SSP-RK2 second-order update for $v_i^{n+1} = \tfrac{1}{2}(v_i^n + v_i^{n,**})$. -/
noncomputable def secondOrderStepV (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (v i + rkStep2V dx dt θ B u v i)

/-- Definitional unfolding of `secondOrderStepV`. -/
theorem secondOrderStepV_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    secondOrderStepV dx dt θ B u v i = (1 / 2 : ℝ) * (v i + rkStep2V dx dt θ B u v i) := by rfl

/-- Discrete slope of the full SSP-RK2 second-order update. -/
noncomputable def secondOrderStepAlpha (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  discreteSlope dx (secondOrderStepU dx dt θ B u v) i

/-- Definitional unfolding of `secondOrderStepAlpha`. -/
theorem secondOrderStepAlpha_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    secondOrderStepAlpha dx dt θ B u v i =
      discreteSlope dx (secondOrderStepU dx dt θ B u v) i := by rfl

/-- Linearity of `discreteSlope` on the SSP-RK2 convex average. -/
theorem secondOrderStepAlpha_eq (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    secondOrderStepAlpha dx dt θ B u v i =
      (1 / 2 : ℝ) * (discreteSlope dx u i +
        discreteSlope dx (rkStep2U dx dt θ B u v) i) := by
  rw [secondOrderStepAlpha_def, discreteSlope_def, secondOrderStepU_def, secondOrderStepU_def,
    discreteSlope_def, discreteSlope_def]
  ring

/-- Setting $\theta = 0$ in `rkStep1U` recovers the first-order scheme `firstOrderStepU`. -/
theorem rkStep1U_theta_zero (dx dt : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    rkStep1U dx dt 0 u v i = firstOrderStepU dx dt u v i := by
  simp [rkStep1U_def, firstOrderStepU_def]

/-- Setting $\theta = 0$ in `rkStep1V` recovers the first-order scheme `firstOrderStepV`. -/
theorem rkStep1V_theta_zero (dx dt : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    rkStep1V dx dt 0 B u v i = firstOrderStepV dx dt B u v i := by
  simp [rkStep1V_def, firstOrderStepV_def]

/-! ### 4. Adaptive Second-Order ($\mathrm{SO}\text{-}\Theta$) Scheme (Section 5) -/

/-- Smooth steady-state indicator function $\Theta(x) = \frac{x^2}{x^2 + \Delta x^2}$. -/
noncomputable def smoothIndicator (dx x : ℝ) : ℝ :=
  x ^ 2 / (x ^ 2 + dx ^ 2)

/-- Definitional unfolding of `smoothIndicator`. -/
theorem smoothIndicator_def (dx x : ℝ) :
    smoothIndicator dx x = x ^ 2 / (x ^ 2 + dx ^ 2) := by rfl

@[simp, grind =]
theorem smoothIndicator_zero (dx : ℝ) : smoothIndicator dx 0 = 0 := by
  simp [smoothIndicator_def]

/-- Nonnegativity of `smoothIndicator`. -/
theorem smoothIndicator_nonneg (dx x : ℝ) : 0 ≤ smoothIndicator dx x :=
  div_nonneg (sq_nonneg x) (add_nonneg (sq_nonneg x) (sq_nonneg dx))

/-- Upper bound `smoothIndicator dx x ≤ 1`. -/
theorem smoothIndicator_le_one (dx x : ℝ) : smoothIndicator dx x ≤ 1 := by
  rw [smoothIndicator_def]
  by_cases h : x ^ 2 + dx ^ 2 = 0
  · rw [h, div_zero]; norm_num
  · have hpos : 0 < x ^ 2 + dx ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg x) (sq_nonneg dx)) (Ne.symm h)
    exact (div_le_one hpos).mpr (le_add_of_nonneg_right (sq_nonneg dx))

/-- First-order interface residual
$\mathcal{E}_{i+1/2}^n = \sqrt{(G_{i+1/2}^n)^2 + (H_{i+1/2}^n - H_{i-1/2}^n)^2}$. -/
noncomputable def interfaceResidual (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  let G := fluxG (α i) (v i) (α (i + 1)) (v (i + 1))
  let Hjump := fluxH (α i) (v i) (α (i + 1)) (v (i + 1)) (B i) (B (i + 1)) -
    fluxH (α (i - 1)) (v (i - 1)) (α i) (v i) (B (i - 1)) (B i)
  Real.sqrt (G ^ 2 + Hjump ^ 2)

/-- Definitional unfolding of `interfaceResidual`. -/
theorem interfaceResidual_def (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    interfaceResidual dx B u v i =
      Real.sqrt
        ((fluxG (discreteSlope dx u i) (v i) (discreteSlope dx u (i + 1)) (v (i + 1))) ^ 2 +
          (fluxH (discreteSlope dx u i) (v i) (discreteSlope dx u (i + 1)) (v (i + 1))
              (B i) (B (i + 1)) -
            fluxH (discreteSlope dx u (i - 1)) (v (i - 1)) (discreteSlope dx u i) (v i)
              (B (i - 1)) (B i)) ^ 2) := by rfl

/-- Cell-level steady-state residual
$\mathcal{E}_i^n = \mathcal{E}_{i-1/2}^n + \mathcal{E}_{i+1/2}^n$. -/
noncomputable def cellResidual (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  interfaceResidual dx B u v (i - 1) + interfaceResidual dx B u v i

/-- Definitional unfolding of `cellResidual`. -/
theorem cellResidual_def (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    cellResidual dx B u v i =
      interfaceResidual dx B u v (i - 1) + interfaceResidual dx B u v i := by rfl

/-- Cell-level smooth indicator $\Theta_i^n = \Theta(\mathcal{E}_i^n)$. -/
noncomputable def cellIndicator (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  smoothIndicator dx (cellResidual dx B u v i)

/-- Definitional unfolding of `cellIndicator`. -/
theorem cellIndicator_def (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    cellIndicator dx B u v i = smoothIndicator dx (cellResidual dx B u v i) := by rfl

/-- Bounds $0 \le \Theta_i^n \le 1$ on the cell steady-state indicator. -/
theorem cellIndicator_mem_Icc (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    0 ≤ cellIndicator dx B u v i ∧ cellIndicator dx B u v i ≤ 1 :=
  ⟨smoothIndicator_nonneg _ _, smoothIndicator_le_one _ _⟩

/-- Adaptive left interface reconstruction $z_{i+1/2,L} = z_i + \tfrac{1}{2}\Theta_i D z_i$. -/
noncomputable def adaptiveLeft (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) : ℝ :=
  z i + (1 / 2 : ℝ) * Θ i * musclSlope θ z i

/-- Definitional unfolding of `adaptiveLeft`. -/
theorem adaptiveLeft_def (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) :
    adaptiveLeft θ Θ z i = z i + (1 / 2 : ℝ) * Θ i * musclSlope θ z i := by rfl

/-- Adaptive right interface reconstruction $z_{i-1/2,R} = z_i - \tfrac{1}{2}\Theta_i D z_i$. -/
noncomputable def adaptiveRight (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) : ℝ :=
  z i - (1 / 2 : ℝ) * Θ i * musclSlope θ z i

/-- Definitional unfolding of `adaptiveRight`. -/
theorem adaptiveRight_def (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) :
    adaptiveRight θ Θ z i = z i - (1 / 2 : ℝ) * Θ i * musclSlope θ z i := by rfl

/-- When `Θ i = 0`, `adaptiveLeft` collapses to the cell value `z i`. -/
theorem adaptiveLeft_of_indicator_zero (θ : ℝ) {Θ : ℤ → ℝ} (z : ℤ → ℝ) {i : ℤ} (h : Θ i = 0) :
    adaptiveLeft θ Θ z i = z i := by
  simp [adaptiveLeft_def, h]

/-- When `Θ i = 0`, `adaptiveRight` collapses to the cell value `z i`. -/
theorem adaptiveRight_of_indicator_zero (θ : ℝ) {Θ : ℤ → ℝ} (z : ℤ → ℝ) {i : ℤ} (h : Θ i = 0) :
    adaptiveRight θ Θ z i = z i := by
  simp [adaptiveRight_def, h]

/-- When `Θ i = 1`, `adaptiveLeft` coincides with the standard MUSCL reconstruction `musclLeft`. -/
theorem adaptiveLeft_of_indicator_one (θ : ℝ) {Θ : ℤ → ℝ} (z : ℤ → ℝ) {i : ℤ} (h : Θ i = 1) :
    adaptiveLeft θ Θ z i = musclLeft θ z i := by
  simp [adaptiveLeft_def, musclLeft_def, h]

/-- When `Θ i = 1`, `adaptiveRight` coincides with `musclRight`. -/
theorem adaptiveRight_of_indicator_one (θ : ℝ) {Θ : ℤ → ℝ} (z : ℤ → ℝ) {i : ℤ} (h : Θ i = 1) :
    adaptiveRight θ Θ z i = musclRight θ z i := by
  simp [adaptiveRight_def, musclRight_def, h]

/-- Adaptive RK stage update for $u_{i+1/2}$ with cell indicator field $\Theta$. -/
noncomputable def adaptiveStageU (dx dt θ : ℝ) (Θ u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  u i - dt * fluxG (adaptiveLeft θ Θ α i) (adaptiveLeft θ Θ v i)
    (adaptiveRight θ Θ α (i + 1)) (adaptiveRight θ Θ v (i + 1))

/-- Definitional unfolding of `adaptiveStageU`. -/
theorem adaptiveStageU_def (dx dt θ : ℝ) (Θ u v : ℤ → ℝ) (i : ℤ) :
    adaptiveStageU dx dt θ Θ u v i =
      u i - dt * fluxG (adaptiveLeft θ Θ (discreteSlope dx u) i) (adaptiveLeft θ Θ v i)
        (adaptiveRight θ Θ (discreteSlope dx u) (i + 1)) (adaptiveRight θ Θ v (i + 1)) := by rfl

/-- Adaptive RK stage update for $v_i$ with cell indicator field $\Theta$. -/
noncomputable def adaptiveStageV (dx dt θ : ℝ) (Θ B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  let lam := dt / dx
  v i - lam *
    (fluxH (adaptiveLeft θ Θ α i) (adaptiveLeft θ Θ v i)
        (adaptiveRight θ Θ α (i + 1)) (adaptiveRight θ Θ v (i + 1))
        (adaptiveLeft θ Θ B i) (adaptiveRight θ Θ B (i + 1)) -
      fluxH (adaptiveLeft θ Θ α (i - 1)) (adaptiveLeft θ Θ v (i - 1))
        (adaptiveRight θ Θ α i) (adaptiveRight θ Θ v i)
        (adaptiveLeft θ Θ B (i - 1)) (adaptiveRight θ Θ B i)) +
    dt * exchangeSource (adaptiveLeft θ Θ α i) (adaptiveLeft θ Θ v i)

/-- Definitional unfolding of `adaptiveStageV`. -/
theorem adaptiveStageV_def (dx dt θ : ℝ) (Θ B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveStageV dx dt θ Θ B u v i =
      v i - (dt / dx) *
        (fluxH (adaptiveLeft θ Θ (discreteSlope dx u) i) (adaptiveLeft θ Θ v i)
            (adaptiveRight θ Θ (discreteSlope dx u) (i + 1)) (adaptiveRight θ Θ v (i + 1))
            (adaptiveLeft θ Θ B i) (adaptiveRight θ Θ B (i + 1)) -
          fluxH (adaptiveLeft θ Θ (discreteSlope dx u) (i - 1)) (adaptiveLeft θ Θ v (i - 1))
            (adaptiveRight θ Θ (discreteSlope dx u) i) (adaptiveRight θ Θ v i)
            (adaptiveLeft θ Θ B (i - 1)) (adaptiveRight θ Θ B i)) +
        dt * exchangeSource (adaptiveLeft θ Θ (discreteSlope dx u) i) (adaptiveLeft θ Θ v i) := by
  rfl

/-- Full 1D adaptive $\mathrm{SO}\text{-}\Theta$ update for $u_{i+1/2}^{n+1}$. -/
noncomputable def adaptiveStepU (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let Θ := cellIndicator dx B u v
  let uStar := adaptiveStageU dx dt θ Θ u v
  let vStar := adaptiveStageV dx dt θ Θ B u v
  (1 / 2 : ℝ) * (u i + adaptiveStageU dx dt θ Θ uStar vStar i)

/-- Definitional unfolding of `adaptiveStepU`. -/
theorem adaptiveStepU_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveStepU dx dt θ B u v i =
      (1 / 2 : ℝ) * (u i + adaptiveStageU dx dt θ (cellIndicator dx B u v)
        (adaptiveStageU dx dt θ (cellIndicator dx B u v) u v)
        (adaptiveStageV dx dt θ (cellIndicator dx B u v) B u v) i) := by rfl

/-- Full 1D adaptive $\mathrm{SO}\text{-}\Theta$ update for $v_i^{n+1}$. -/
noncomputable def adaptiveStepV (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let Θ := cellIndicator dx B u v
  let uStar := adaptiveStageU dx dt θ Θ u v
  let vStar := adaptiveStageV dx dt θ Θ B u v
  (1 / 2 : ℝ) * (v i + adaptiveStageV dx dt θ Θ B uStar vStar i)

/-- Definitional unfolding of `adaptiveStepV`. -/
theorem adaptiveStepV_def (dx dt θ : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveStepV dx dt θ B u v i =
      (1 / 2 : ℝ) * (v i + adaptiveStageV dx dt θ (cellIndicator dx B u v) B
        (adaptiveStageU dx dt θ (cellIndicator dx B u v) u v)
        (adaptiveStageV dx dt θ (cellIndicator dx B u v) B u v) i) := by rfl

end Schemes1D

/-! ### 5. One-Dimensional Open and Partially Open Table Boundary Conditions -/

section BoundaryConditions1D

/-- Left boundary numerical flux $H_{1/2}^n = -\alpha_1^n v_1^n - B_1$ for 1D open and
partially open tables. -/
def openTableBoundaryFluxHLeft (α₁ v₁ B₁ : ℝ) : ℝ :=
  -α₁ * v₁ - B₁

/-- Definitional unfolding of `openTableBoundaryFluxHLeft`. -/
theorem openTableBoundaryFluxHLeft_def (α₁ v₁ B₁ : ℝ) :
    openTableBoundaryFluxHLeft α₁ v₁ B₁ = -α₁ * v₁ - B₁ := by rfl

/-- Right boundary numerical flux $H_{M+1/2}^n = -\alpha_M^n v_M^n - B_M$ for the 1D open table
problem $\Gamma_o = \{0, 1\}$. -/
def openTableBoundaryFluxHRight (αM vM BM : ℝ) : ℝ :=
  -αM * vM - BM

/-- Definitional unfolding of `openTableBoundaryFluxHRight`. -/
theorem openTableBoundaryFluxHRight_def (αM vM BM : ℝ) :
    openTableBoundaryFluxHRight αM vM BM = -αM * vM - BM := by rfl

/-- Right wall numerical flux $H_{M+1/2}^n$ for the 1D partially open table problem
$\Gamma_o = \{0\}$. -/
noncomputable def partiallyOpenBoundaryFluxHRight (αM vM BM BMplus1 : ℝ) : ℝ :=
  if αM ≤ 0 then -αM * vM - BM else -BMplus1

/-- Definitional unfolding of `partiallyOpenBoundaryFluxHRight`. -/
theorem partiallyOpenBoundaryFluxHRight_def (αM vM BM BMplus1 : ℝ) :
    partiallyOpenBoundaryFluxHRight αM vM BM BMplus1 =
      if αM ≤ 0 then -αM * vM - BM else -BMplus1 := by rfl

/-- Right wall standing-layer update $u_{M+1/2}^{n+1}$ for the first-order 1D partially open table
scheme: `sourceReachesWall` indicates whether $X_2 = 1$ in $D_f = [X_1, X_2]$. -/
noncomputable def partiallyOpenBoundaryUFirstOrder (sourceReachesWall : Bool)
    (dx uPrev αPrev : ℝ) : ℝ :=
  if sourceReachesWall then uPrev + dx * max αPrev 0 else uPrev

/-- Definitional unfolding of `partiallyOpenBoundaryUFirstOrder`. -/
theorem partiallyOpenBoundaryUFirstOrder_def (sourceReachesWall : Bool)
    (dx uPrev αPrev : ℝ) :
    partiallyOpenBoundaryUFirstOrder sourceReachesWall dx uPrev αPrev =
      if sourceReachesWall then uPrev + dx * max αPrev 0 else uPrev := by rfl

/-- Right wall standing-layer update $u_{M+1/2}^{n+1}$ for the second-order 1D partially open
table scheme, using the reconstructed left slope $\alpha_{M-1/2, L}^n$. -/
noncomputable def partiallyOpenBoundaryUSecondOrder (sourceReachesWall : Bool)
    (dx uPrev αPrevL : ℝ) : ℝ :=
  if sourceReachesWall then uPrev + dx * max αPrevL 0 else uPrev

/-- Definitional unfolding of `partiallyOpenBoundaryUSecondOrder`. -/
theorem partiallyOpenBoundaryUSecondOrder_def (sourceReachesWall : Bool)
    (dx uPrev αPrevL : ℝ) :
    partiallyOpenBoundaryUSecondOrder sourceReachesWall dx uPrev αPrevL =
      if sourceReachesWall then uPrev + dx * max αPrevL 0 else uPrev := by rfl

/-- Boundary condition type for 1D granular flow on $\Omega = (0, 1)$: open table
($\Gamma_o = \{0, 1\}$) or partially open table ($\Gamma_o = \{0\}$ with wall at $x = 1$,
parameterized by whether the source support reaches the wall $X_2 = 1$). -/
inductive TableBC1D : Type
  | openTable
  | partiallyOpen (sourceReachesWall : Bool)
  deriving DecidableEq

/-- Boundary-wired first-order numerical flux $H_{i+1/2}^n$ on the finite grid
$\mathcal{M} = \{0, \dots, M\}$, applying `openTableBoundaryFluxHLeft` at $i = 0$ and
`openTableBoundaryFluxHRight` / `partiallyOpenBoundaryFluxHRight` at $i = M$. -/
noncomputable def firstOrderDomainFluxH (M : ℕ) (bc : TableBC1D) (dx : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  if i = 0 then
    openTableBoundaryFluxHLeft (α 1) (v 1) (B 1)
  else if i = (M : ℤ) then
    match bc with
    | .openTable => openTableBoundaryFluxHRight (α M) (v M) (B M)
    | .partiallyOpen _ => partiallyOpenBoundaryFluxHRight (α M) (v M) (B M) (B (M + 1))
  else
    fluxH (α i) (v i) (α (i + 1)) (v (i + 1)) (B i) (B (i + 1))

/-- Definitional unfolding of `firstOrderDomainFluxH`. -/
theorem firstOrderDomainFluxH_def (M : ℕ) (bc : TableBC1D) (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    firstOrderDomainFluxH M bc dx B u v i =
      if i = 0 then openTableBoundaryFluxHLeft (discreteSlope dx u 1) (v 1) (B 1)
      else if i = (M : ℤ) then match bc with
        | .openTable => openTableBoundaryFluxHRight (discreteSlope dx u M) (v M) (B M)
        | .partiallyOpen _ =>
            partiallyOpenBoundaryFluxHRight (discreteSlope dx u M) (v M) (B M) (B (M + 1))
      else fluxH (discreteSlope dx u i) (v i) (discreteSlope dx u (i + 1))
        (v (i + 1)) (B i) (B (i + 1)) := by rfl

/-- Boundary-wired first-order update $u_{i+1/2}^{n+1}$ on $\{0, \dots, M\}$. -/
noncomputable def firstOrderDomainStepU (M : ℕ) (bc : TableBC1D) (dx dt : ℝ)
    (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ 0 then 0
  else if (M : ℤ) ≤ i then
    match bc with
    | .openTable => 0
    | .partiallyOpen srw =>
        partiallyOpenBoundaryUFirstOrder srw dx (u (M - 1)) (discreteSlope dx u (M - 1))
  else firstOrderStepU dx dt u v i

/-- Definitional unfolding of `firstOrderDomainStepU`. -/
theorem firstOrderDomainStepU_def (M : ℕ) (bc : TableBC1D) (dx dt : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    firstOrderDomainStepU M bc dx dt u v i =
      if i ≤ 0 then 0
      else if (M : ℤ) ≤ i then match bc with
        | .openTable => 0
        | .partiallyOpen srw =>
            partiallyOpenBoundaryUFirstOrder srw dx (u (M - 1)) (discreteSlope dx u (M - 1))
      else firstOrderStepU dx dt u v i := by rfl

/-- Boundary-wired first-order update $v_i^{n+1}$ on cells $\{1, \dots, M\}$. -/
noncomputable def firstOrderDomainStepV (M : ℕ) (bc : TableBC1D) (dx dt : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 1 ≤ i ∧ i ≤ (M : ℤ) then
    v i - (dt / dx) * (firstOrderDomainFluxH M bc dx B u v i -
        firstOrderDomainFluxH M bc dx B u v (i - 1)) +
      dt * exchangeSource (discreteSlope dx u i) (v i)
  else v i

/-- Definitional unfolding of `firstOrderDomainStepV`. -/
theorem firstOrderDomainStepV_def (M : ℕ) (bc : TableBC1D) (dx dt : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) :
    firstOrderDomainStepV M bc dx dt B u v i = if 1 ≤ i ∧ i ≤ (M : ℤ) then
      v i - (dt / dx) * (firstOrderDomainFluxH M bc dx B u v i -
          firstOrderDomainFluxH M bc dx B u v (i - 1)) +
        dt * exchangeSource (discreteSlope dx u i) (v i) else v i := by rfl

/-- First-order open-table boundary values vanish at $i = 0$ and $i = M$. -/
theorem firstOrderDomainStepU_open_bdry (M : ℕ) (dx dt : ℝ) (u v : ℤ → ℝ) :
    firstOrderDomainStepU M .openTable dx dt u v 0 = 0 ∧
    firstOrderDomainStepU M .openTable dx dt u v M = 0 := by
  constructor
  · simp [firstOrderDomainStepU]
  · simp only [firstOrderDomainStepU, le_refl, ↓reduceIte]
    split_ifs <;> rfl

/-- On strict interior cells $2 \le i \le M - 1$, `firstOrderDomainStepV` agrees identically
with `firstOrderStepV`. -/
theorem firstOrderDomainStepV_interior {M : ℕ} {i : ℤ} (hi2 : 2 ≤ i) (hiM : i ≤ (M : ℤ) - 1)
    (bc : TableBC1D) (dx dt : ℝ) (B u v : ℤ → ℝ) :
    firstOrderDomainStepV M bc dx dt B u v i = firstOrderStepV dx dt B u v i := by
  have h1 : 1 ≤ i ∧ i ≤ (M : ℤ) := ⟨by omega, by omega⟩
  have hne : i ≠ 0 ∧ i ≠ (M : ℤ) ∧ i - 1 ≠ 0 ∧ i - 1 ≠ (M : ℤ) :=
    ⟨by omega, by omega, by omega, by omega⟩
  simp [firstOrderDomainStepV, firstOrderDomainFluxH, firstOrderStepV, h1, hne]

/-- Adaptive limited slope on $\{1, \dots, M\}$, setting slopes in the boundary cells
$i = 1$ and $i = M$ to zero per Section 2.3 (`arxive.tex:513,517`). -/
noncomputable def adaptiveSlopeDomain1D (M : ℕ) (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ 1 ∨ (M : ℤ) ≤ i then 0 else Θ i * musclSlope θ z i

/-- Definitional unfolding of `adaptiveSlopeDomain1D`. -/
theorem adaptiveSlopeDomain1D_def (M : ℕ) (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) :
    adaptiveSlopeDomain1D M θ Θ z i =
      if i ≤ 1 ∨ (M : ℤ) ≤ i then 0 else Θ i * musclSlope θ z i := by rfl

/-- Boundary-clamped adaptive left interface value on $\{1, \dots, M\}$. -/
noncomputable def adaptiveLeftDomain1D (M : ℕ) (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) : ℝ :=
  z i + (1 / 2 : ℝ) * adaptiveSlopeDomain1D M θ Θ z i

/-- Definitional unfolding of `adaptiveLeftDomain1D`. -/
theorem adaptiveLeftDomain1D_def (M : ℕ) (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) :
    adaptiveLeftDomain1D M θ Θ z i = z i + (1 / 2 : ℝ) * adaptiveSlopeDomain1D M θ Θ z i := by rfl

/-- Boundary-clamped adaptive right interface value on $\{1, \dots, M\}$. -/
noncomputable def adaptiveRightDomain1D (M : ℕ) (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) : ℝ :=
  z i - (1 / 2 : ℝ) * adaptiveSlopeDomain1D M θ Θ z i

/-- Definitional unfolding of `adaptiveRightDomain1D`. -/
theorem adaptiveRightDomain1D_def (M : ℕ) (θ : ℝ) (Θ z : ℤ → ℝ) (i : ℤ) :
    adaptiveRightDomain1D M θ Θ z i = z i - (1 / 2 : ℝ) * adaptiveSlopeDomain1D M θ Θ z i := by rfl

/-- Boundary-wired 1D steady-state cell indicator $\Theta_i^n$ on $\{1, \dots, M\}$ using
`firstOrderDomainFluxH` at the table endpoints $i = 0$ and $i = M$. -/
noncomputable def cellIndicatorDomain1D (M : ℕ) (bc : TableBC1D) (dx : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  let res : ℤ → ℝ := fun j ↦
    Real.sqrt ((fluxG (α j) (v j) (α (j + 1)) (v (j + 1))) ^ 2 +
      (firstOrderDomainFluxH M bc dx B u v j - firstOrderDomainFluxH M bc dx B u v (j - 1)) ^ 2)
  smoothIndicator dx (res (i - 1) + res i)

/-- Definitional unfolding of `cellIndicatorDomain1D`. -/
theorem cellIndicatorDomain1D_def (M : ℕ) (bc : TableBC1D) (dx : ℝ) (B u v : ℤ → ℝ) (i : ℤ) :
    cellIndicatorDomain1D M bc dx B u v i =
      let res : ℤ → ℝ := fun j ↦ Real.sqrt
        ((fluxG (discreteSlope dx u j) (v j) (discreteSlope dx u (j + 1)) (v (j + 1))) ^ 2 +
          (firstOrderDomainFluxH M bc dx B u v j - firstOrderDomainFluxH M bc dx B u v (j - 1)) ^ 2)
      smoothIndicator dx (res (i - 1) + res i) := by rfl

/-- Boundary-wired adaptive numerical flux $H_{i+1/2}$ on $\{0, \dots, M\}$. -/
noncomputable def adaptiveDomainFluxH (M : ℕ) (bc : TableBC1D) (dx θ : ℝ)
    (Θ B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  if i = 0 then
    openTableBoundaryFluxHLeft (α 1) (v 1) (B 1)
  else if i = (M : ℤ) then
    match bc with
    | .openTable => openTableBoundaryFluxHRight (α M) (v M) (B M)
    | .partiallyOpen _ => partiallyOpenBoundaryFluxHRight (α M) (v M) (B M) (B (M + 1))
  else
    fluxH (adaptiveLeftDomain1D M θ Θ α i) (adaptiveLeftDomain1D M θ Θ v i)
      (adaptiveRightDomain1D M θ Θ α (i + 1)) (adaptiveRightDomain1D M θ Θ v (i + 1))
      (adaptiveLeftDomain1D M θ Θ B i) (adaptiveRightDomain1D M θ Θ B (i + 1))

/-- Definitional unfolding of `adaptiveDomainFluxH`. -/
theorem adaptiveDomainFluxH_def (M : ℕ) (bc : TableBC1D) (dx θ : ℝ)
    (Θ B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveDomainFluxH M bc dx θ Θ B u v i =
      if i = 0 then openTableBoundaryFluxHLeft (discreteSlope dx u 1) (v 1) (B 1)
      else if i = (M : ℤ) then match bc with
        | .openTable => openTableBoundaryFluxHRight (discreteSlope dx u M) (v M) (B M)
        | .partiallyOpen _ =>
            partiallyOpenBoundaryFluxHRight (discreteSlope dx u M) (v M) (B M) (B (M + 1))
      else fluxH (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) i)
        (adaptiveLeftDomain1D M θ Θ v i) (adaptiveRightDomain1D M θ Θ (discreteSlope dx u) (i + 1))
        (adaptiveRightDomain1D M θ Θ v (i + 1)) (adaptiveLeftDomain1D M θ Θ B i)
        (adaptiveRightDomain1D M θ Θ B (i + 1)) := by rfl

/-- Boundary-wired SSP-RK stage update for $u$ on $\{0, \dots, M\}$. -/
noncomputable def adaptiveDomainStageU (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (Θ u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let α := discreteSlope dx u
  if i ≤ 0 then 0
  else if (M : ℤ) ≤ i then
    match bc with
    | .openTable => 0
    | .partiallyOpen srw =>
        partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
          (adaptiveLeftDomain1D M θ Θ α (M - 1))
  else
    u i - dt * fluxG (adaptiveLeftDomain1D M θ Θ α i) (adaptiveLeftDomain1D M θ Θ v i)
      (adaptiveRightDomain1D M θ Θ α (i + 1)) (adaptiveRightDomain1D M θ Θ v (i + 1))

/-- Definitional unfolding of `adaptiveDomainStageU`. -/
theorem adaptiveDomainStageU_def (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (Θ u v : ℤ → ℝ) (i : ℤ) :
    adaptiveDomainStageU M bc dx dt θ Θ u v i =
      if i ≤ 0 then 0
      else if (M : ℤ) ≤ i then match bc with
        | .openTable => 0
        | .partiallyOpen srw => partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
            (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) (M - 1))
      else u i - dt * fluxG (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) i)
        (adaptiveLeftDomain1D M θ Θ v i) (adaptiveRightDomain1D M θ Θ (discreteSlope dx u) (i + 1))
        (adaptiveRightDomain1D M θ Θ v (i + 1)) := by rfl

/-- Boundary-wired SSP-RK stage update for $v$ on cells $\{1, \dots, M\}$. -/
noncomputable def adaptiveDomainStageV (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (Θ B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 1 ≤ i ∧ i ≤ (M : ℤ) then
    v i - (dt / dx) * (adaptiveDomainFluxH M bc dx θ Θ B u v i -
        adaptiveDomainFluxH M bc dx θ Θ B u v (i - 1)) +
      dt * exchangeSource (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) i)
        (adaptiveLeftDomain1D M θ Θ v i)
  else v i

/-- Definitional unfolding of `adaptiveDomainStageV`. -/
theorem adaptiveDomainStageV_def (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (Θ B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveDomainStageV M bc dx dt θ Θ B u v i = if 1 ≤ i ∧ i ≤ (M : ℤ) then
      v i - (dt / dx) * (adaptiveDomainFluxH M bc dx θ Θ B u v i -
          adaptiveDomainFluxH M bc dx θ Θ B u v (i - 1)) +
        dt * exchangeSource (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) i)
          (adaptiveLeftDomain1D M θ Θ v i) else v i := by rfl

/-- Full boundary-wired 1D second-order SSP-RK2 update for $u$ on $\{0, \dots, M\}$. -/
noncomputable def secondOrderDomainStepU (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let Θ : ℤ → ℝ := fun _ ↦ 1
  let uStar := adaptiveDomainStageU M bc dx dt θ Θ u v
  let vStar := adaptiveDomainStageV M bc dx dt θ Θ B u v
  if i ≤ 0 then 0
  else if (M : ℤ) ≤ i then
    match bc with
    | .openTable => 0
    | .partiallyOpen srw =>
        partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
          (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) (M - 1))
  else (1 / 2 : ℝ) * (u i + adaptiveDomainStageU M bc dx dt θ Θ uStar vStar i)

/-- Definitional unfolding of `secondOrderDomainStepU`. -/
theorem secondOrderDomainStepU_def (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) :
    secondOrderDomainStepU M bc dx dt θ B u v i =
      if i ≤ 0 then 0
      else if (M : ℤ) ≤ i then match bc with
        | .openTable => 0
        | .partiallyOpen srw => partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
            (adaptiveLeftDomain1D M θ (fun _ ↦ 1) (discreteSlope dx u) (M - 1))
      else (1 / 2 : ℝ) * (u i + adaptiveDomainStageU M bc dx dt θ (fun _ ↦ 1)
        (adaptiveDomainStageU M bc dx dt θ (fun _ ↦ 1) u v)
        (adaptiveDomainStageV M bc dx dt θ (fun _ ↦ 1) B u v) i) := by rfl

/-- Full boundary-wired 1D second-order SSP-RK2 update for $v$ on cells $\{1, \dots, M\}$. -/
noncomputable def secondOrderDomainStepV (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let Θ : ℤ → ℝ := fun _ ↦ 1
  let uStar := adaptiveDomainStageU M bc dx dt θ Θ u v
  let vStar := adaptiveDomainStageV M bc dx dt θ Θ B u v
  if 1 ≤ i ∧ i ≤ (M : ℤ) then
    (1 / 2 : ℝ) * (v i + adaptiveDomainStageV M bc dx dt θ Θ B uStar vStar i)
  else v i

/-- Definitional unfolding of `secondOrderDomainStepV`. -/
theorem secondOrderDomainStepV_def (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) :
    secondOrderDomainStepV M bc dx dt θ B u v i = if 1 ≤ i ∧ i ≤ (M : ℤ) then
      (1 / 2 : ℝ) * (v i + adaptiveDomainStageV M bc dx dt θ (fun _ ↦ 1) B
        (adaptiveDomainStageU M bc dx dt θ (fun _ ↦ 1) u v)
        (adaptiveDomainStageV M bc dx dt θ (fun _ ↦ 1) B u v) i) else v i := by rfl

/-- Full boundary-wired 1D adaptive $\mathrm{SO}\text{-}\Theta$ update for $u$ on $\{0, \dots, M\}$.
-/
noncomputable def adaptiveDomainStepU (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let Θ := cellIndicatorDomain1D M bc dx B u v
  let uStar := adaptiveDomainStageU M bc dx dt θ Θ u v
  let vStar := adaptiveDomainStageV M bc dx dt θ Θ B u v
  if i ≤ 0 then 0
  else if (M : ℤ) ≤ i then
    match bc with
    | .openTable => 0
    | .partiallyOpen srw =>
        partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
          (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) (M - 1))
  else (1 / 2 : ℝ) * (u i + adaptiveDomainStageU M bc dx dt θ Θ uStar vStar i)

/-- Definitional unfolding of `adaptiveDomainStepU`. -/
theorem adaptiveDomainStepU_def (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveDomainStepU M bc dx dt θ B u v i =
      let Θ := cellIndicatorDomain1D M bc dx B u v
      if i ≤ 0 then 0
      else if (M : ℤ) ≤ i then match bc with
        | .openTable => 0
        | .partiallyOpen srw => partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
            (adaptiveLeftDomain1D M θ Θ (discreteSlope dx u) (M - 1))
      else (1 / 2 : ℝ) * (u i + adaptiveDomainStageU M bc dx dt θ Θ
        (adaptiveDomainStageU M bc dx dt θ Θ u v)
        (adaptiveDomainStageV M bc dx dt θ Θ B u v) i) := by rfl

/-- Full boundary-wired 1D adaptive $\mathrm{SO}\text{-}\Theta$ update for $v$ on cells
$\{1, \dots, M\}$. -/
noncomputable def adaptiveDomainStepV (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  let Θ := cellIndicatorDomain1D M bc dx B u v
  let uStar := adaptiveDomainStageU M bc dx dt θ Θ u v
  let vStar := adaptiveDomainStageV M bc dx dt θ Θ B u v
  if 1 ≤ i ∧ i ≤ (M : ℤ) then
    (1 / 2 : ℝ) * (v i + adaptiveDomainStageV M bc dx dt θ Θ B uStar vStar i)
  else v i

/-- Definitional unfolding of `adaptiveDomainStepV`. -/
theorem adaptiveDomainStepV_def (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveDomainStepV M bc dx dt θ B u v i =
      let Θ := cellIndicatorDomain1D M bc dx B u v
      if 1 ≤ i ∧ i ≤ (M : ℤ) then (1 / 2 : ℝ) * (v i + adaptiveDomainStageV M bc dx dt θ Θ B
        (adaptiveDomainStageU M bc dx dt θ Θ u v)
        (adaptiveDomainStageV M bc dx dt θ Θ B u v) i) else v i := by rfl

/-- When `Θ` vanishes everywhere, `adaptiveDomainStageU` and `adaptiveDomainStageV` collapse
identically to the boundary-wired first-order updates `firstOrderDomainStepU` and
`firstOrderDomainStepV`. -/
theorem adaptiveDomainStage_of_indicator_zero (M : ℕ) (bc : TableBC1D) (dx dt θ : ℝ)
    (B u v : ℤ → ℝ) (i : ℤ) :
    adaptiveDomainStageU M bc dx dt θ (fun _ ↦ 0) u v i =
      firstOrderDomainStepU M bc dx dt u v i ∧
    adaptiveDomainStageV M bc dx dt θ (fun _ ↦ 0) B u v i =
      firstOrderDomainStepV M bc dx dt B u v i := by
  have hL : ∀ z j, adaptiveLeftDomain1D M θ (fun _ ↦ 0) z j = z j := fun z j ↦ by
    simp [adaptiveLeftDomain1D, adaptiveSlopeDomain1D]
  have hR : ∀ z j, adaptiveRightDomain1D M θ (fun _ ↦ 0) z j = z j := fun z j ↦ by
    simp [adaptiveRightDomain1D, adaptiveSlopeDomain1D]
  have hF : ∀ j, adaptiveDomainFluxH M bc dx θ (fun _ ↦ 0) B u v j =
      firstOrderDomainFluxH M bc dx B u v j := fun j ↦ by
    simp [adaptiveDomainFluxH, firstOrderDomainFluxH, hL, hR]
  constructor
  · simp only [adaptiveDomainStageU, firstOrderDomainStepU, hL, hR, firstOrderStepU]
    split_ifs <;> simp [partiallyOpenBoundaryUSecondOrder, partiallyOpenBoundaryUFirstOrder]
  · simp [adaptiveDomainStageV, firstOrderDomainStepV, hL, hF]

/-- Boundary values of `secondOrderDomainStepU` and `adaptiveDomainStepU` for $M \ge 1$:
`0` on open-table endpoints and at $i = 0$, and `partiallyOpenBoundaryUSecondOrder` at the
right wall $i = M$. -/
theorem domainStepU_bdry {M : ℕ} (hM : 1 ≤ M) (dx dt θ : ℝ) (B u v : ℤ → ℝ) (srw : Bool) :
    secondOrderDomainStepU M .openTable dx dt θ B u v 0 = 0 ∧
    secondOrderDomainStepU M .openTable dx dt θ B u v M = 0 ∧
    adaptiveDomainStepU M .openTable dx dt θ B u v 0 = 0 ∧
    adaptiveDomainStepU M .openTable dx dt θ B u v M = 0 ∧
    secondOrderDomainStepU M (.partiallyOpen srw) dx dt θ B u v 0 = 0 ∧
    secondOrderDomainStepU M (.partiallyOpen srw) dx dt θ B u v M =
      partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
        (adaptiveLeftDomain1D M θ (fun _ ↦ 1) (discreteSlope dx u) (M - 1)) ∧
    adaptiveDomainStepU M (.partiallyOpen srw) dx dt θ B u v 0 = 0 ∧
    adaptiveDomainStepU M (.partiallyOpen srw) dx dt θ B u v M =
      partiallyOpenBoundaryUSecondOrder srw dx (u (M - 1))
        (adaptiveLeftDomain1D M θ (cellIndicatorDomain1D M (.partiallyOpen srw) dx B u v)
          (discreteSlope dx u) (M - 1)) := by
  have hM0 : M ≠ 0 := by omega
  refine ⟨by simp [secondOrderDomainStepU], ?_, by simp [adaptiveDomainStepU], ?_,
    by simp [secondOrderDomainStepU], by simp [secondOrderDomainStepU, hM0],
    by simp [adaptiveDomainStepU], by simp [adaptiveDomainStepU, hM0]⟩
  · simp only [secondOrderDomainStepU, le_refl, ↓reduceIte]; split_ifs <;> rfl
  · simp only [adaptiveDomainStepU, le_refl, ↓reduceIte]; split_ifs <;> rfl

end BoundaryConditions1D

end Papers.arxiv_2310_13971
