module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.SecondOrderSolution

/-!
# Counterexamples for Printed Formulas in `arXiv:2312.16872v1`

Explicit, self-contained counterexamples on regular exponential horn channels (`expHornChannel`),
physical two-species electroneutral baths (`TwoSpeciesBoundary.IsPhysical`, `B.L ≠ B.R`), and
perturbed governing solution germs (`IsGoverningSolution`, `HasGoverningExpansion`, `secondState`)
documenting the four formula repairs recorded in `README.md#formalization-notes` for Hamid
Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`).

## Main declarations

* `printedLemJ2_J₁₂`, `printedLemJ2_J₂₂`, `counterexample_lemJ2_fluxes`
* `printedPropCterms_y₂`, `secondState_y_ne_printedPropCterms_y₂`,
  `counterexample_prop_cterms_y₂`, `counterexample_prop_cterms_y₂_germ`
* `printedPropLastJ_A2`, `printedPropLastJ_B2`, `printedPropLastJ_C`, `printedPropLastJ_φa`,
  `secondCoeffC_ne_printedPropLastJ_C`, `secondState_φa_ne_printedPropLastJ_φa`,
  `counterexample_prop_lastJ`, `counterexample_prop_lastJ_germ`
* `counterexample_thm_JLZ_nernst`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 3.2 (`\label{LemJ2}`, lines 527–557): `printedLemJ2_J₁₂`, `printedLemJ2_J₂₂`,
  `counterexample_lemJ2_fluxes`.
* Section 3.2 (`\label{prop-cterms}`, lines 598–602): `printedPropCterms_y₂`,
  `secondState_y_ne_printedPropCterms_y₂`, `counterexample_prop_cterms_y₂`,
  `counterexample_prop_cterms_y₂_germ`.
* Section 3.2 (`\label{prop-lastJ}`, lines 616–679): `printedPropLastJ_A2`,
  `printedPropLastJ_B2`, `printedPropLastJ_C`, `printedPropLastJ_φa`,
  `secondCoeffC_ne_printedPropLastJ_C`, `secondState_φa_ne_printedPropLastJ_φa`,
  `counterexample_prop_lastJ`, `counterexample_prop_lastJ_germ`.
* Section 4.1 (`\label{thm-JLZ}`, lines 722–748): `counterexample_thm_JLZ_nernst`.

## Formalization Notes

Provides compiling disproofs on regular `expHornChannel` geometries and physical two-species baths
for each of the four statement discrepancies documented in `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### 1. Second-Order Outer-Interval Species Fluxes -/

/-- Truncated second-order cation flux expression across `[0, a]` omitting the cubic-log-denominator
reciprocal expansion term `+z₁ z₂² (c₁^L - c₁₀^a) (c₁₁^a + c₂₁^a)² (φ^L - φ₀^a) /
(α H(1) (ln c₁^L - ln c₁₀^a)³ (c₁₀^a)² (z₁ - z₂)²)`. -/
def printedLemJ2_J₁₂ (G : ChannelGeometry) (B : TwoSpeciesBoundary)
    (u₀ u₁ u₂ : GoverningState) : ℝ :=
  (B.z₂ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
      (1 + B.z₁ * (B.φL - u₀.φa) / (Real.log B.c₁L - Real.log u₀.c₁a) -
        B.z₁ * (B.φL - u₀.φa) * (B.c₁L - u₀.c₁a) /
          ((Real.log B.c₁L - Real.log u₀.c₁a) ^ 2 * u₀.c₁a)) -
    (B.z₁ * (B.c₁L - u₀.c₁a) / (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a))) *
      (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        B.z₂ * (B.φL - u₀.φa) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2)) -
    (B.z₁ * B.z₂ * (u₁.c₁a + u₁.c₂a) /
        (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) * (B.z₁ - B.z₂))) *
      (u₁.φa - (B.c₁L - u₀.c₁a) * u₁.φa / ((Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a) -
        1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
        (B.c₁L - u₀.c₁a) /
          (2 * B.z₁ * (B.z₁ - B.z₂) * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2) +
        B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.φL - u₀.φa) * (B.c₁L + u₀.c₁a) /
          (2 * (B.z₁ - B.z₂) * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2)) -
    B.z₁ * B.z₂ * (B.φL - u₀.φa) /
      (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a * G.alpha * G.cumInvArea 1 *
        (Real.log B.c₁L - Real.log u₀.c₁a)) -
    B.z₂ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1)

/-- Definitional unfolding of `printedLemJ2_J₁₂`. -/
theorem printedLemJ2_J₁₂_def (G : ChannelGeometry) (B : TwoSpeciesBoundary)
    (u₀ u₁ u₂ : GoverningState) :
    printedLemJ2_J₁₂ G B u₀ u₁ u₂ =
      (B.z₂ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
          (1 + B.z₁ * (B.φL - u₀.φa) / (Real.log B.c₁L - Real.log u₀.c₁a) -
            B.z₁ * (B.φL - u₀.φa) * (B.c₁L - u₀.c₁a) /
              ((Real.log B.c₁L - Real.log u₀.c₁a) ^ 2 * u₀.c₁a)) -
        (B.z₁ * (B.c₁L - u₀.c₁a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a))) *
          (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            B.z₂ * (B.φL - u₀.φa) /
              (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2)) -
        (B.z₁ * B.z₂ * (u₁.c₁a + u₁.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) * (B.z₁ - B.z₂))) *
          (u₁.φa - (B.c₁L - u₀.c₁a) * u₁.φa / ((Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
            (B.c₁L - u₀.c₁a) /
              (2 * B.z₁ * (B.z₁ - B.z₂) * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2) +
            B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.φL - u₀.φa) * (B.c₁L + u₀.c₁a) /
              (2 * (B.z₁ - B.z₂) * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2)) -
        B.z₁ * B.z₂ * (B.φL - u₀.φa) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a * G.alpha * G.cumInvArea 1 *
            (Real.log B.c₁L - Real.log u₀.c₁a)) -
        B.z₂ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1) := by rfl

/-- Truncated second-order anion flux expression across `[0, a]` omitting the cubic-log-denominator
reciprocal expansion term `+z₁² z₂ (c₂^L - c₂₀^a) (c₁₁^a + c₂₁^a)² (φ^L - φ₀^a) /
(α H(1) (ln c₂^L - ln c₂₀^a)³ (c₂₀^a)² (z₁ - z₂)²)`. -/
def printedLemJ2_J₂₂ (G : ChannelGeometry) (B : TwoSpeciesBoundary)
    (u₀ u₁ u₂ : GoverningState) : ℝ :=
  -(B.z₁ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
      (1 + B.z₂ * (B.φL - u₀.φa) / (Real.log B.c₂L - Real.log u₀.c₂a) -
        B.z₂ * (B.φL - u₀.φa) * (B.c₂L - u₀.c₂a) /
          ((Real.log B.c₂L - Real.log u₀.c₂a) ^ 2 * u₀.c₂a)) -
    (B.z₂ * (B.c₂L - u₀.c₂a) / (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a))) *
      (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
        B.z₁ * (B.φL - u₀.φa) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a)) +
    (B.z₁ * B.z₂ * (u₁.c₁a + u₁.c₂a) /
        (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) * (B.z₁ - B.z₂))) *
      (u₁.φa - (B.c₂L - u₀.c₂a) * u₁.φa / ((Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a) -
        1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
        (B.c₂L - u₀.c₂a) /
          (2 * B.z₁ * (B.z₁ - B.z₂) * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a) -
        B.z₁ * (u₁.c₁a + u₁.c₂a) * (B.φL - u₀.φa) * (B.c₂L + u₀.c₂a) /
          (2 * (B.z₁ - B.z₂) * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a ^ 2)) +
    B.z₁ * B.z₂ * (B.φL - u₀.φa) /
      (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a * G.alpha * G.cumInvArea 1 *
        (Real.log B.c₂L - Real.log u₀.c₂a)) +
    B.z₁ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1)

/-- Definitional unfolding of `printedLemJ2_J₂₂`. -/
theorem printedLemJ2_J₂₂_def (G : ChannelGeometry) (B : TwoSpeciesBoundary)
    (u₀ u₁ u₂ : GoverningState) :
    printedLemJ2_J₂₂ G B u₀ u₁ u₂ =
      -(B.z₁ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
          (1 + B.z₂ * (B.φL - u₀.φa) / (Real.log B.c₂L - Real.log u₀.c₂a) -
            B.z₂ * (B.φL - u₀.φa) * (B.c₂L - u₀.c₂a) /
              ((Real.log B.c₂L - Real.log u₀.c₂a) ^ 2 * u₀.c₂a)) -
        (B.z₂ * (B.c₂L - u₀.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a))) *
          (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
            B.z₁ * (B.φL - u₀.φa) / (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 *
              (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a)) +
        (B.z₁ * B.z₂ * (u₁.c₁a + u₁.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) * (B.z₁ - B.z₂))) *
          (u₁.φa - (B.c₂L - u₀.c₂a) * u₁.φa / ((Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
            (B.c₂L - u₀.c₂a) /
              (2 * B.z₁ * (B.z₁ - B.z₂) * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a) -
            B.z₁ * (u₁.c₁a + u₁.c₂a) * (B.φL - u₀.φa) * (B.c₂L + u₀.c₂a) /
              (2 * (B.z₁ - B.z₂) * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a ^ 2)) +
        B.z₁ * B.z₂ * (B.φL - u₀.φa) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a * G.alpha * G.cumInvArea 1 *
            (Real.log B.c₂L - Real.log u₀.c₂a)) +
        B.z₁ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1) := by rfl

/-- Exhibits a regular channel geometry, physical non-equilibrium bath, and perturbed governing
solution germ `(u, u₀, u₁, u₂)` for which the second-order species fluxes `u₂.J₁` and `u₂.J₂`
differ from the truncated expressions `printedLemJ2_J₁₂` and `printedLemJ2_J₂₂`. -/
theorem counterexample_lemJ2_fluxes :
    ∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary) (u : ℝ → GoverningState)
        (u₀ u₁ u₂ : GoverningState),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
        (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        HasGoverningExpansion u u₀ u₁ u₂ ∧
        u₂.J₁ ≠ printedLemJ2_J₁₂ G B u₀ u₁ u₂ ∧
        u₂.J₂ ≠ printedLemJ2_J₂₂ G B u₀ u₁ u₂ := by
  let G := expHornChannel 0 (1 / 4) (3 / 4)
  let B : TwoSpeciesBoundary := { z₁ := 1, z₂ := -1, L := 2, R := 1, V := 1 }
  have hG : G.IsRegular := isRegular_expHornChannel 0 (by norm_num) (by norm_num) (by norm_num)
  have hB : B.IsPhysical := TwoSpeciesBoundary.isPhysical_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hLR : B.L ≠ B.R := by dsimp [B]; norm_num
  obtain ⟨u, u₂, hu_sol, hu_exp⟩ := exists_smooth_governingSolution_germ_zeroth_first hG hB hLR
  set u₀ := zerothState G B; set u₁ := firstState G B
  have hα : G.alpha = 1 / 4 := by rw [ChannelGeometry.alpha_def]; simp [G]
  have hβ : G.beta = 3 / 4 := by rw [ChannelGeometry.beta_def]; simp [G]
  have hH1 : G.cumInvArea 1 = 1 := by simp [G]
  have hCa : zerothScaleA G B = 7 / 4 := by rw [zerothScaleA_def, hα]; dsimp [B]; norm_num
  have hCb : zerothScaleB G B = 5 / 4 := by rw [zerothScaleB_def, hβ]; dsimp [B]; norm_num
  have hc₁a : u₀.c₁a = 7 / 4 := by dsimp [u₀]; rw [zerothState_c₁a, hCa]; dsimp [B]; norm_num
  have hc₂a : u₀.c₂a = 7 / 4 := by dsimp [u₀]; rw [zerothState_c₂a, hCa]; dsimp [B]; norm_num
  have hc₁L : B.c₁L = 2 := by rw [B.c₁L_def]; dsimp [B]; norm_num
  have hc₂L : B.c₂L = 2 := by rw [B.c₂L_def]; dsimp [B]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD₁ : 0 < Real.log B.c₁L - Real.log u₀.c₁a := by
    rw [hc₁L, hc₁a]; exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hD₂ : 0 < Real.log B.c₂L - Real.log u₀.c₂a := by
    rw [hc₂L, hc₂a]; exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hφ_diff : 0 < u₀.φa - u₀.φb := by
    dsimp [u₀]; rw [zerothState_φa, zerothState_φb, hCa, hCb]; dsimp [B]
    simp only [Real.log_one, sub_zero, mul_one, ← sub_div]
    exact div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))) hlog2
  have hsum1 : u₁.c₁a + u₁.c₂a = (1 / 4) * (u₀.φa - u₀.φb) := by
    dsimp [u₁]; rw [firstState_c₁a, firstState_c₂a, hα]
    change (-1) * (1 / 4) * (u₀.φb - u₀.φa) / (1 - -1) - 1 / (2 * (1 - -1)) +
      (1 * (1 / 4) * (u₀.φb - u₀.φa) / (-1 - 1) - 1 / (2 * (-1 - 1))) = (1 / 4) * (u₀.φa - u₀.φb)
    ring
  have hsum1_pos : 0 < (u₁.c₁a + u₁.c₂a) ^ 2 := by rw [hsum1]; positivity
  have hφL_sub : 0 < B.φL - u₀.φa := by
    rw [B.φL_eq, zerothState_V_sub_φa hG hB hLR, paramLambda_def]
    exact mul_pos hD₁ (by dsimp [B]; rw [Real.log_one, sub_zero]; exact div_pos zero_lt_one hlog2)
  have hc₁_pos : 0 < B.c₁L - u₀.c₁a := by rw [hc₁L, hc₁a]; norm_num
  have hc₂_pos : 0 < B.c₂L - u₀.c₂a := by rw [hc₂L, hc₂a]; norm_num
  refine ⟨G, B, u, u₀, u₁, u₂, hG, hB, hLR, hu_sol, hu_exp, fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · have hrem : u₂.J₁ - printedLemJ2_J₁₂ G B u₀ u₁ u₂ =
        B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) ^ 3 *
            u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
      rw [second_J₁_left_eq hG hB hu_sol hu_exp, printedLemJ2_J₁₂_def]; ring
    have hpos : 0 < B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
        (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) ^ 3 *
          u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) :=
      div_pos (mul_pos (mul_pos (mul_pos (mul_pos hB.z₁_pos (sq_pos_of_ne_zero hB.z₂_neg.ne))
        hc₁_pos) hsum1_pos) hφL_sub) (mul_pos (mul_pos (mul_pos (mul_pos (G.alpha_pos hG)
        (G.cumInvArea_one_pos hG)) (pow_pos hD₁ 3)) (by rw [hc₁a]; positivity))
        (sq_pos_of_pos (B.z₁_sub_z₂_pos hB)))
    linarith
  · have hrem : u₂.J₂ - printedLemJ2_J₂₂ G B u₀ u₁ u₂ =
        B.z₁ ^ 2 * B.z₂ * (B.c₂L - u₀.c₂a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) ^ 3 *
            u₀.c₂a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
      rw [second_J₂_left_eq hG hB hu_sol hu_exp, printedLemJ2_J₂₂_def]; ring
    have hneg : B.z₁ ^ 2 * B.z₂ * (B.c₂L - u₀.c₂a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
        (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) ^ 3 *
          u₀.c₂a ^ 2 * (B.z₁ - B.z₂) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sq_pos_of_pos hB.z₁_pos) hB.z₂_neg) hc₂_pos) hsum1_pos) hφL_sub)
        (mul_pos (mul_pos (mul_pos (mul_pos (G.alpha_pos hG) (G.cumInvArea_one_pos hG))
          (pow_pos hD₂ 3)) (by rw [hc₂a]; positivity)) (sq_pos_of_pos (B.z₁_sub_z₂_pos hB)))
    linarith

/-! ### 2. Second-Order Auxiliary Transit Variable -/

/-- Truncated second-order auxiliary transit variable expression omitting the first-order Cauchy
cross-product term `-J₁₀ (T₀ y₁ + T₁ y₀) / (z₁ T₀² c₁₀^a)`. -/
def printedPropCterms_y₂ (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B; let u₁ := firstState G B; let T₀ := totalFluxCoeff u₀.J₁ u₀.J₂
  (u₁.φa - u₁.φb) * u₀.y / (G.cumInvArea 1 * T₀) -
    (u₁.y / u₀.c₁a) * (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
      u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * T₀) - 1 / (B.z₁ - B.z₂)) +
    (1 / (2 * B.z₁ ^ 2 * (B.z₁ - B.z₂) ^ 2 * T₀)) * (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
    ((u₁.φa - u₁.φb) / (B.z₁ * (B.z₁ - B.z₂) * T₀)) *
      (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) -
    (B.z₁ * B.z₂ / (2 * T₀)) * (T₀ * u₁.y + totalFluxCoeff u₁.J₁ u₁.J₂ * u₀.y) ^ 2 +
    ((u₀.φa - u₀.φb) * u₀.y / (G.cumInvArea 1 * T₀ * u₀.c₁a)) *
      (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
    (u₁.J₁ / (B.z₁ ^ 2 * B.z₂ * T₀ ^ 2)) * (1 / u₀.c₁b - 1 / u₀.c₁a) +
    (u₀.J₁ * (u₀.φa - u₀.φb) / (B.z₁ ^ 2 * B.z₂ * T₀ ^ 3 * G.cumInvArea 1)) *
      (1 / u₀.c₁b - 1 / u₀.c₁a)

/-- Definitional unfolding of `printedPropCterms_y₂`. -/
theorem printedPropCterms_y₂_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    printedPropCterms_y₂ G B =
      let u₀ := zerothState G B; let u₁ := firstState G B; let T₀ := totalFluxCoeff u₀.J₁ u₀.J₂
      (u₁.φa - u₁.φb) * u₀.y / (G.cumInvArea 1 * T₀) -
        (u₁.y / u₀.c₁a) * (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
          u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * T₀) - 1 / (B.z₁ - B.z₂)) +
        (1 / (2 * B.z₁ ^ 2 * (B.z₁ - B.z₂) ^ 2 * T₀)) * (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
        ((u₁.φa - u₁.φb) / (B.z₁ * (B.z₁ - B.z₂) * T₀)) *
          (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) -
        (B.z₁ * B.z₂ / (2 * T₀)) * (T₀ * u₁.y + totalFluxCoeff u₁.J₁ u₁.J₂ * u₀.y) ^ 2 +
        ((u₀.φa - u₀.φb) * u₀.y / (G.cumInvArea 1 * T₀ * u₀.c₁a)) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
        (u₁.J₁ / (B.z₁ ^ 2 * B.z₂ * T₀ ^ 2)) * (1 / u₀.c₁b - 1 / u₀.c₁a) +
        (u₀.J₁ * (u₀.φa - u₀.φb) / (B.z₁ ^ 2 * B.z₂ * T₀ ^ 3 * G.cumInvArea 1)) *
          (1 / u₀.c₁b - 1 / u₀.c₁a) := by rfl

/-- Explicit regular `expHornChannel` and physical bath witness (`z₁ = 2, z₂ = -1, L = 2, R = 1,
V = 0`) on which `(secondState G B).y` differs from `printedPropCterms_y₂ G B`. -/
theorem secondState_y_ne_printedPropCterms_y₂ :
    let G := expHornChannel 0 (1 / 4) (3 / 4)
    let B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := 2, R := 1, V := 0 }
    G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
      (secondState G B).y ≠ printedPropCterms_y₂ G B := by
  dsimp only; set G := expHornChannel 0 (1 / 4) (3 / 4)
  set B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := 2, R := 1, V := 0 }
  have hG : G.IsRegular := isRegular_expHornChannel 0 (by norm_num) (by norm_num) (by norm_num)
  have hB : B.IsPhysical := TwoSpeciesBoundary.isPhysical_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hLR : B.L ≠ B.R := by dsimp [B]; norm_num
  have hα : G.alpha = 1 / 4 := by rw [ChannelGeometry.alpha_def]; simp [G]
  have hβ : G.beta = 3 / 4 := by rw [ChannelGeometry.beta_def]; simp [G]
  have hH1 : G.cumInvArea 1 = 1 := by simp [G]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hc₁a : (zerothState G B).c₁a = 7 / 8 := by
    rw [zerothState_c₁a, zerothScaleA_def, hα]; dsimp [B]; norm_num
  have hc₁b : (zerothState G B).c₁b = 5 / 8 := by
    rw [zerothState_c₁b, zerothScaleB_def, hβ]; dsimp [B]; norm_num
  have hφa0 : (zerothState G B).φa = 0 := by rw [zerothState_φa]; dsimp [B]; simp
  have hφb0 : (zerothState G B).φb = 0 := by rw [zerothState_φb]; dsimp [B]; simp
  have hJ₁0 : (zerothState G B).J₁ = 1 / 2 := by
    rw [zerothState_J₁, hH1]; dsimp [B]; rw [Real.log_one]; field_simp [hlog2]; ring
  have hJ₂0 : (zerothState G B).J₂ = 1 := by
    rw [zerothState_J₂, hH1]; dsimp [B]; rw [Real.log_one]; field_simp [hlog2]; ring
  have hT₀ : totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ = 3 / 2 := by
    rw [totalFluxCoeff_apply, hJ₁0, hJ₂0]; norm_num
  have hT₁ : totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ = 0 := by
    rw [totalFluxCoeff_apply, firstState_J₁, firstState_J₂, hH1]
    dsimp [B]; rw [Real.log_one]; field_simp [hlog2]; ring
  have hy₁ : (firstState G B).y = 8 / 315 := by
    rw [firstState_y, hφa0, hφb0, hT₀, hJ₁0, hJ₂0, hc₁a, hc₁b]; dsimp [B]; norm_num
  refine ⟨hG, hB, hLR, fun h_eq ↦ ?_⟩
  have hrem : (secondState G B).y - printedPropCterms_y₂ G B =
      -(zerothState G B).J₁ *
        (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
          totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) /
        (B.z₁ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 2 *
          (zerothState G B).c₁a) := by
    rw [secondState_y, printedPropCterms_y₂_def]; dsimp only; ring
  rw [h_eq, sub_self, hT₀, hT₁, hJ₁0, hy₁, hc₁a] at hrem; dsimp [B] at hrem; norm_num at hrem

/-- Existential counterexample showing that `(secondState G B).y` differs from the truncated
expression `printedPropCterms_y₂ G B` on a regular channel geometry and physical non-equilibrium
bath. -/
theorem counterexample_prop_cterms_y₂ :
    ∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
        (secondState G B).y ≠ printedPropCterms_y₂ G B :=
  ⟨_, _, secondState_y_ne_printedPropCterms_y₂⟩

/-! ### 3. Second-Order Linear-System Coefficients and Potentials -/

/-- Truncated left second-order cation flux intercept expression omitting the cubic-log-denominator
reciprocal term across `[0, a]`. -/
def printedPropLastJ_A2 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B; let u₁ := firstState G B; let D := Real.log B.c₁L - Real.log u₀.c₁a
  (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
      (1 / B.z₁ + (B.V - u₀.φa) / D - (B.V - u₀.φa) * (B.c₁L - u₀.c₁a) / (D ^ 2 * u₀.c₁a)) -
    (B.z₁ * (B.c₁L - u₀.c₁a) / (G.alpha * G.cumInvArea 1 * D)) *
      (B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) -
    (B.z₁ * B.z₂ * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * D * (B.z₁ - B.z₂) ^ 2)) *
      ((B.z₁ - B.z₂) * u₁.φa - (B.z₁ - B.z₂) * (B.c₁L - u₀.c₁a) * u₁.φa / (D * u₀.c₁a) -
        1 / (2 * B.z₁ * u₀.c₁a) + (B.c₁L - u₀.c₁a) / (2 * B.z₁ * D * u₀.c₁a ^ 2) +
        B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.V - u₀.φa) * (B.c₁L + u₀.c₁a) / (2 * D * u₀.c₁a ^ 2))

/-- Definitional unfolding of `printedPropLastJ_A2`. -/
theorem printedPropLastJ_A2_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    printedPropLastJ_A2 G B =
      let u₀ := zerothState G B; let u₁ := firstState G B; let D := Real.log B.c₁L - Real.log u₀.c₁a
      (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
          (1 / B.z₁ + (B.V - u₀.φa) / D - (B.V - u₀.φa) * (B.c₁L - u₀.c₁a) / (D ^ 2 * u₀.c₁a)) -
        (B.z₁ * (B.c₁L - u₀.c₁a) / (G.alpha * G.cumInvArea 1 * D)) *
          (B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) -
        (B.z₁ * B.z₂ * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * D * (B.z₁ - B.z₂) ^ 2)) *
          ((B.z₁ - B.z₂) * u₁.φa - (B.z₁ - B.z₂) * (B.c₁L - u₀.c₁a) * u₁.φa / (D * u₀.c₁a) -
            1 / (2 * B.z₁ * u₀.c₁a) + (B.c₁L - u₀.c₁a) / (2 * B.z₁ * D * u₀.c₁a ^ 2) +
            B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.V - u₀.φa) * (B.c₁L + u₀.c₁a) /
              (2 * D * u₀.c₁a ^ 2)) := by rfl

/-- Truncated right second-order cation flux intercept expression omitting the cubic-log-denominator
reciprocal term across `[b, 1]`. -/
def printedPropLastJ_B2 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B; let u₁ := firstState G B; let Db := Real.log u₀.c₁b - Real.log B.c₁R
  (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
      (1 / B.z₁ + u₀.φb / Db - u₀.φb * (u₀.c₁b - B.c₁R) / (Db ^ 2 * u₀.c₁b)) +
    (B.z₁ * (u₀.c₁b - B.c₁R) / ((1 - G.beta) * G.cumInvArea 1 * Db)) *
      (B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2)) -
    (B.z₁ * B.z₂ * (u₀.φb - u₀.φa) / (G.cumInvArea 1 * Db * (B.z₁ - B.z₂) ^ 2)) *
      ((B.z₁ - B.z₂) * u₁.φb - (B.z₁ - B.z₂) * (u₀.c₁b - B.c₁R) * u₁.φb / (Db * u₀.c₁b) -
        1 / (2 * B.z₁ * u₀.c₁b) + (u₀.c₁b - B.c₁R) / (2 * B.z₁ * Db * u₀.c₁b ^ 2) +
        B.z₂ * (u₁.c₁b + u₁.c₂b) * u₀.φb * (B.c₁R + u₀.c₁b) / (2 * Db * u₀.c₁b ^ 2))

/-- Definitional unfolding of `printedPropLastJ_B2`. -/
theorem printedPropLastJ_B2_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    printedPropLastJ_B2 G B =
      let u₀ := zerothState G B; let u₁ := firstState G B
      let Db := Real.log u₀.c₁b - Real.log B.c₁R
      (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
          (1 / B.z₁ + u₀.φb / Db - u₀.φb * (u₀.c₁b - B.c₁R) / (Db ^ 2 * u₀.c₁b)) +
        (B.z₁ * (u₀.c₁b - B.c₁R) / ((1 - G.beta) * G.cumInvArea 1 * Db)) *
          (B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2)) -
        (B.z₁ * B.z₂ * (u₀.φb - u₀.φa) / (G.cumInvArea 1 * Db * (B.z₁ - B.z₂) ^ 2)) *
          ((B.z₁ - B.z₂) * u₁.φb - (B.z₁ - B.z₂) * (u₀.c₁b - B.c₁R) * u₁.φb / (Db * u₀.c₁b) -
            1 / (2 * B.z₁ * u₀.c₁b) + (u₀.c₁b - B.c₁R) / (2 * B.z₁ * Db * u₀.c₁b ^ 2) +
            B.z₂ * (u₁.c₁b + u₁.c₂b) * u₀.φb * (B.c₁R + u₀.c₁b) /
              (2 * Db * u₀.c₁b ^ 2)) := by rfl

/-- Truncated middle-layer potential coupling constant expression omitting the propagated `y₂`
cross-term `-z₂ J₁₀ V (T₀ y₁ + T₁ y₀) / (T₀ c₁₀^a (ln L - ln R))`. -/
def printedPropLastJ_C (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B; let u₁ := firstState G B
  let T₀ := totalFluxCoeff u₀.J₁ u₀.J₂; let T₁ := totalFluxCoeff u₁.J₁ u₁.J₂
  let I₁ := currentCoeff B.z₁ B.z₂ u₁.J₁ u₁.J₂; let dLR := Real.log B.L - Real.log B.R;
  -(B.z₁ ^ 2 * u₁.c₁a + B.z₂ ^ 2 * u₁.c₂a) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
    (B.z₁ ^ 2 * u₁.c₁b + B.z₂ ^ 2 * u₁.c₂b) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) +
    (B.z₁ + B.z₂) * (u₀.c₁b ^ 2 - u₀.c₁a ^ 2) /
      (12 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a * u₀.c₁b) ^ 2) - I₁ * u₁.y +
    ((B.z₁ - B.z₂) * (B.L - B.R) * B.V * u₁.y / (G.cumInvArea 1 * dLR * u₀.c₁a)) *
      (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
        u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * T₀) - 1 / (B.z₁ - B.z₂)) +
    (B.z₂ * B.V / (2 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * dLR)) * (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
    (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) * B.V / dLR) *
      ((1 / (B.z₁ * (B.z₁ - B.z₂))) * (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) +
        u₀.y / G.cumInvArea 1) -
    (B.z₁ ^ 2 * B.z₂ ^ 2 * B.V / (2 * dLR)) * (T₀ * u₁.y + T₁ * u₀.y) ^ 2 +
    (B.z₁ * B.z₂ * B.V * (u₀.φa - u₀.φb) * u₀.y / (G.cumInvArea 1 * u₀.c₁a * dLR)) *
      (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
    (u₁.J₁ * B.V / (B.z₁ * T₀ * dLR)) * (1 / u₀.c₁b - 1 / u₀.c₁a) +
    (u₀.J₁ * (u₀.φa - u₀.φb) * B.V / (B.z₁ * T₀ ^ 2 * G.cumInvArea 1 * dLR)) *
      (1 / u₀.c₁b - 1 / u₀.c₁a)

/-- Definitional unfolding of `printedPropLastJ_C`. -/
theorem printedPropLastJ_C_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    printedPropLastJ_C G B =
      let u₀ := zerothState G B; let u₁ := firstState G B
      let T₀ := totalFluxCoeff u₀.J₁ u₀.J₂; let T₁ := totalFluxCoeff u₁.J₁ u₁.J₂
      let I₁ := currentCoeff B.z₁ B.z₂ u₁.J₁ u₁.J₂; let dLR := Real.log B.L - Real.log B.R;
      -(B.z₁ ^ 2 * u₁.c₁a + B.z₂ ^ 2 * u₁.c₂a) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
        (B.z₁ ^ 2 * u₁.c₁b + B.z₂ ^ 2 * u₁.c₂b) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) +
        (B.z₁ + B.z₂) * (u₀.c₁b ^ 2 - u₀.c₁a ^ 2) /
          (12 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a * u₀.c₁b) ^ 2) - I₁ * u₁.y +
        ((B.z₁ - B.z₂) * (B.L - B.R) * B.V * u₁.y / (G.cumInvArea 1 * dLR * u₀.c₁a)) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
            u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * T₀) - 1 / (B.z₁ - B.z₂)) +
        (B.z₂ * B.V / (2 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * dLR)) *
          (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
        (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) * B.V / dLR) *
          ((1 / (B.z₁ * (B.z₁ - B.z₂))) * (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) +
            u₀.y / G.cumInvArea 1) -
        (B.z₁ ^ 2 * B.z₂ ^ 2 * B.V / (2 * dLR)) * (T₀ * u₁.y + T₁ * u₀.y) ^ 2 +
        (B.z₁ * B.z₂ * B.V * (u₀.φa - u₀.φb) * u₀.y / (G.cumInvArea 1 * u₀.c₁a * dLR)) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
        (u₁.J₁ * B.V / (B.z₁ * T₀ * dLR)) * (1 / u₀.c₁b - 1 / u₀.c₁a) +
        (u₀.J₁ * (u₀.φa - u₀.φb) * B.V / (B.z₁ * T₀ ^ 2 * G.cumInvArea 1 * dLR)) *
          (1 / u₀.c₁b - 1 / u₀.c₁a) := by rfl

/-- Second-order electric potential expression at `x = a` formed from the truncated coefficients
`printedPropLastJ_A2`, `printedPropLastJ_B2`, and `printedPropLastJ_C`. -/
def printedPropLastJ_φa (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (secondCoeffB1 G B * printedPropLastJ_C G B -
      (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * printedPropLastJ_A2 G B -
      B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
        (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
      printedPropLastJ_B2 G B - printedPropLastJ_A2 G B) /
    secondCoeffDenom G B

/-- Definitional unfolding of `printedPropLastJ_φa`. -/
theorem printedPropLastJ_φa_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    printedPropLastJ_φa G B =
      (secondCoeffB1 G B * printedPropLastJ_C G B -
          (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * printedPropLastJ_A2 G B -
          B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
            (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
          printedPropLastJ_B2 G B - printedPropLastJ_A2 G B) /
        secondCoeffDenom G B := by rfl

/-- Explicit regular `expHornChannel` and physical bath witness (`z₁ = 1, z₂ = -1, L = 2, R = 1,
V = ln 2`) on which `secondCoeffC G B` differs from `printedPropLastJ_C G B`. -/
theorem secondCoeffC_ne_printedPropLastJ_C :
    let G := expHornChannel 0 (1 / 10) (9 / 10)
    let B : TwoSpeciesBoundary := { z₁ := 1, z₂ := -1, L := 2, R := 1, V := Real.log 2 }
    G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
      secondCoeffC G B ≠ printedPropLastJ_C G B := by
  dsimp only; set G := expHornChannel 0 (1 / 10) (9 / 10)
  set B : TwoSpeciesBoundary := { z₁ := 1, z₂ := -1, L := 2, R := 1, V := Real.log 2 }
  have hG : G.IsRegular := isRegular_expHornChannel 0 (by norm_num) (by norm_num) (by norm_num)
  have hB : B.IsPhysical := TwoSpeciesBoundary.isPhysical_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hLR : B.L ≠ B.R := by dsimp [B]; norm_num
  have hα : G.alpha = 1 / 10 := by rw [ChannelGeometry.alpha_def]; simp [G]
  have hβ : G.beta = 9 / 10 := by rw [ChannelGeometry.beta_def]; simp [G]
  have hH1 : G.cumInvArea 1 = 1 := by simp [G]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hCa : zerothScaleA G B = 19 / 10 := by rw [zerothScaleA_def, hα]; dsimp [B]; norm_num
  have hCb : zerothScaleB G B = 11 / 10 := by rw [zerothScaleB_def, hβ]; dsimp [B]; norm_num
  have hc₁a : (zerothState G B).c₁a = 19 / 10 := by rw [zerothState_c₁a, hCa]; dsimp [B]; norm_num
  have hc₁b : (zerothState G B).c₁b = 11 / 10 := by rw [zerothState_c₁b, hCb]; dsimp [B]; norm_num
  have hlog_ab : Real.log (19 / 10 : ℝ) - Real.log (11 / 10 : ℝ) = Real.log (19 / 11) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hφ_diff : (zerothState G B).φa - (zerothState G B).φb = Real.log (19 / 11) := by
    rw [zerothState_φa, zerothState_φb, hCa, hCb]; dsimp [B]
    rw [Real.log_one, sub_zero, sub_zero]; field_simp [hlog2]; linarith [hlog_ab]
  have hy₀ : (zerothState G B).y = (1 / 2) * Real.log (19 / 11) := by
    rw [zerothState_y, hH1, hCa, hCb]; dsimp [B]
    rw [show (19 / 10 : ℝ) / (11 / 10) = 19 / 11 by norm_num]; ring
  have hJ₁0 : (zerothState G B).J₁ = 2 := by
    rw [zerothState_J₁, hH1]; dsimp [B]; rw [Real.log_one]; field_simp [hlog2]; ring
  have hJ₂0 : (zerothState G B).J₂ = 0 := by
    rw [zerothState_J₂, hH1]; dsimp [B]; rw [Real.log_one]; ring
  have hT₀ : totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ = 2 := by
    rw [totalFluxCoeff_apply, hJ₁0, hJ₂0]; norm_num
  have hT₁ : totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ = -Real.log (19 / 11) := by
    rw [totalFluxCoeff_apply, firstState_J₁, firstState_J₂, hH1]
    have hAB : paramA G B * paramB G B = -Real.log (19 / 11) := by
      rw [paramB_def, ← mul_assoc, mul_one_div_cancel (paramA_ne_zero hG hB hLR), one_mul, hCb, hCa,
        Real.log_div (by norm_num) (by norm_num)]
      linarith [hlog_ab]
    simp only [show B.z₁ = 1 from rfl, show B.z₂ = -1 from rfl, show B.L = 2 from rfl,
      show B.R = 1 from rfl, show B.V = Real.log 2 from rfl, Real.log_one, sub_zero]
    rw [← hAB]; field_simp [hlog2]; ring
  have hy₁ : (firstState G B).y =
      (15 / 418) * Real.log (19 / 11) + (1 / 4) * Real.log (19 / 11) ^ 2 - 20 / 209 := by
    rw [firstState_y, hφ_diff, hT₀, hc₁a, hc₁b, hJ₁0, hJ₂0, hα, hβ, B.c₁L_def, B.c₁R_def, hlog_ab]
    dsimp [B]; ring
  have hK₁_neg : totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
      totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y < 0 := by
    rw [hT₀, hy₁, hT₁, hy₀]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19 / 11)]
  refine ⟨hG, hB, hLR, fun h_eq ↦ ?_⟩
  have hrem : secondCoeffC G B - printedPropLastJ_C G B =
      -B.z₂ * (zerothState G B).J₁ * B.V *
        (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
          totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) /
        (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (zerothState G B).c₁a *
          (Real.log B.L - Real.log B.R)) := by
    rw [secondCoeffC_def, printedPropLastJ_C_def]; dsimp only; ring
  rw [h_eq, sub_self] at hrem
  have hdLR : Real.log B.L - Real.log B.R = Real.log 2 := by dsimp [B]; rw [Real.log_one, sub_zero]
  have hne : -B.z₂ * (zerothState G B).J₁ * B.V *
      (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
        totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) /
      (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (zerothState G B).c₁a *
        (Real.log B.L - Real.log B.R)) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ hK₁_neg.ne) ?_
    · rw [hJ₁0, show B.z₂ = -1 from rfl, show B.V = Real.log 2 from rfl]
      exact mul_ne_zero (by norm_num) hlog2
    · rw [hT₀, hc₁a, hdLR]
      exact mul_ne_zero (by norm_num) hlog2
  exact hne hrem.symm

/-- Explicit regular `expHornChannel` and physical bath witness (`z₁ = 1, z₂ = -1, L = 2, R = 1,
V = -ln 2`) on which `secondCoeffA2 G B ≠ printedPropLastJ_A2 G B`,
`secondCoeffB2 G B ≠ printedPropLastJ_B2 G B`, and `(secondState G B).φa ≠ printedPropLastJ_φa G B`
simultaneously. -/
theorem secondState_φa_ne_printedPropLastJ_φa :
    let G := expHornChannel 0 (1 / 4) (3 / 4)
    let B : TwoSpeciesBoundary := { z₁ := 1, z₂ := -1, L := 2, R := 1, V := -Real.log 2 }
    G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
      secondCoeffA2 G B ≠ printedPropLastJ_A2 G B ∧
      secondCoeffB2 G B ≠ printedPropLastJ_B2 G B ∧
      (secondState G B).φa ≠ printedPropLastJ_φa G B := by
  dsimp only; set G := expHornChannel 0 (1 / 4) (3 / 4)
  set B : TwoSpeciesBoundary := { z₁ := 1, z₂ := -1, L := 2, R := 1, V := -Real.log 2 }
  have hG : G.IsRegular := isRegular_expHornChannel 0 (by norm_num) (by norm_num) (by norm_num)
  have hB : B.IsPhysical := TwoSpeciesBoundary.isPhysical_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hLR : B.L ≠ B.R := by dsimp [B]; norm_num
  have hα : G.alpha = 1 / 4 := by rw [ChannelGeometry.alpha_def]; simp [G]
  have hβ : G.beta = 3 / 4 := by rw [ChannelGeometry.beta_def]; simp [G]
  have hH1 : G.cumInvArea 1 = 1 := by simp [G]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hCa : zerothScaleA G B = 7 / 4 := by rw [zerothScaleA_def, hα]; dsimp [B]; norm_num
  have hCb : zerothScaleB G B = 5 / 4 := by rw [zerothScaleB_def, hβ]; dsimp [B]; norm_num
  have hc₁a : (zerothState G B).c₁a = 7 / 4 := by rw [zerothState_c₁a, hCa]; dsimp [B]; norm_num
  have hc₁b : (zerothState G B).c₁b = 5 / 4 := by rw [zerothState_c₁b, hCb]; dsimp [B]; norm_num
  have hc₁L : B.c₁L = 2 := by rw [B.c₁L_def]; dsimp [B]; norm_num
  have hc₁R : B.c₁R = 1 := by rw [B.c₁R_def]; dsimp [B]; norm_num
  set Da := Real.log B.c₁L - Real.log (zerothState G B).c₁a with hDa_def
  set Db := Real.log (zerothState G B).c₁b - Real.log B.c₁R with hDb_def
  have hDa_eq : Da = Real.log (8 / 7) := by
    rw [hDa_def, hc₁L, hc₁a, ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hDb_eq : Db = Real.log (5 / 4) := by rw [hDb_def, hc₁b, hc₁R, Real.log_one, sub_zero]
  have hDa_pos : 0 < Da := by rw [hDa_eq]; exact Real.log_pos (by norm_num)
  have hDb_pos : 0 < Db := by rw [hDb_eq]; exact Real.log_pos (by norm_num)
  have hlam : paramLambda B = -1 := by
    rw [paramLambda_def]; dsimp [B]; rw [Real.log_one, sub_zero]; field_simp [hlog2]
  have hV_φa : B.V - (zerothState G B).φa = -Da := by
    rw [zerothState_V_sub_φa hG hB hLR, hlam, ← hDa_def]; ring
  have hφb : (zerothState G B).φb = -Db := by
    rw [zerothState_φb_eq_mul_paramLambda hG hB, hlam, ← hDb_def]; ring
  have hφ_diff_ne : (zerothState G B).φa - (zerothState G B).φb ≠ 0 := by
    rw [zerothState_φa, zerothState_φb, hCa, hCb]; dsimp [B]; rw [Real.log_one, sub_zero, sub_zero]
    intro h0; field_simp [hlog2] at h0
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) < 7 / 4)]
  set S := ((firstState G B).c₁a + (firstState G B).c₂a) ^ 2 with hS_def
  have hsum_a : (firstState G B).c₁a + (firstState G B).c₂a =
      (1 / 4) * ((zerothState G B).φa - (zerothState G B).φb) := by
    rw [firstState_c₁a, firstState_c₂a, hα]
    change (-1) * (1 / 4) * ((zerothState G B).φb - (zerothState G B).φa) / (1 - -1) -
        1 / (2 * (1 - -1)) +
      (1 * (1 / 4) * ((zerothState G B).φb - (zerothState G B).φa) / (-1 - 1) -
        1 / (2 * (-1 - 1))) = (1 / 4) * ((zerothState G B).φa - (zerothState G B).φb)
    ring
  have hsum_b_sq : ((firstState G B).c₁b + (firstState G B).c₂b) ^ 2 = S := by
    rw [hS_def, hsum_a, firstState_c₁b, firstState_c₂b, hβ]
    change ((-1) * (1 - 3 / 4) * ((zerothState G B).φa - (zerothState G B).φb) / (1 - -1) -
        1 / (2 * (1 - -1)) +
      (1 * (1 - 3 / 4) * ((zerothState G B).φa - (zerothState G B).φb) / (-1 - 1) -
        1 / (2 * (-1 - 1)))) ^ 2 = ((1 / 4) * ((zerothState G B).φa - (zerothState G B).φb)) ^ 2
    ring
  have hS_pos : 0 < S := by
    rw [hS_def, hsum_a]; exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hφ_diff_ne)
  have hΔA : secondCoeffA2 G B - printedPropLastJ_A2 G B = -S / ((7 / 2) * Da) ^ 2 := by
    rw [secondCoeffA2_def, printedPropLastJ_A2_def]; dsimp only
    rw [add_sub_cancel_left, ← hDa_def, ← hS_def, hV_φa, hc₁L, hc₁a, hα, hH1]
    change 1 * (-1) ^ 2 * (2 - 7 / 4) * S * (-Da) /
        ((1 / 4) * 1 * Da ^ 3 * (7 / 4) ^ 2 * (1 - -1) ^ 2) = -S / ((7 / 2) * Da) ^ 2
    field_simp [hDa_pos.ne']; ring
  have hΔB : secondCoeffB2 G B - printedPropLastJ_B2 G B = -S / ((5 / 2) * Db) ^ 2 := by
    rw [secondCoeffB2_def, printedPropLastJ_B2_def]; dsimp only
    rw [add_sub_cancel_left, ← hDb_def, hsum_b_sq, hφb, hc₁b, hc₁R, hβ, hH1]
    change 1 * (-1) ^ 2 * (5 / 4 - 1) * S * (-Db) /
        ((1 - 3 / 4) * 1 * Db ^ 3 * (5 / 4) ^ 2 * (1 - -1) ^ 2) = -S / ((5 / 2) * Db) ^ 2
    field_simp [hDb_pos.ne']; ring
  have hJ₁0 : (zerothState G B).J₁ = 0 := by rw [zerothState_J₁]; dsimp [B]; rw [Real.log_one]; ring
  have hΔC : secondCoeffC G B = printedPropLastJ_C G B := by
    rw [secondCoeffC_def, printedPropLastJ_C_def]; dsimp only; rw [hJ₁0]; ring
  have hΔA_neg : secondCoeffA2 G B - printedPropLastJ_A2 G B < 0 := by
    rw [hΔA]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hS_pos) (by positivity)
  have hΔB_neg : secondCoeffB2 G B - printedPropLastJ_B2 G B < 0 := by
    rw [hΔB]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hS_pos) (by positivity)
  have hDa_ub : (7 / 2) * Da ≤ 1 / 2 := by
    rw [hDa_eq]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
  have hDb_lb : 1 / 2 ≤ (5 / 2) * Db := by
    rw [hDb_eq, show (5 / 4 : ℝ) = (4 / 5)⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  have hB_le_A : S / ((5 / 2) * Db) ^ 2 ≤ S / ((7 / 2) * Da) ^ 2 :=
    div_le_div_of_nonneg_left hS_pos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (hDa_ub.trans hDb_lb) 2)
  refine ⟨hG, hB, hLR, fun h ↦ hΔA_neg.ne (sub_eq_zero.mpr h),
    fun h ↦ hΔB_neg.ne (sub_eq_zero.mpr h), fun hφ_eq ↦ ?_⟩
  have hden_neg := secondCoeffDenom_neg hG hB hLR
  have hnum_zero : (secondState G B).φa * secondCoeffDenom G B -
      printedPropLastJ_φa G B * secondCoeffDenom G B = 0 := by rw [hφ_eq, sub_self]
  rw [secondState_φa, printedPropLastJ_φa_def, div_mul_cancel₀ _ hden_neg.ne,
    div_mul_cancel₀ _ hden_neg.ne, hΔC] at hnum_zero
  have hcomb : (secondCoeffB1 G B * printedPropLastJ_C G B -
        (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * secondCoeffA2 G B -
        B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
          (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
        secondCoeffB2 G B - secondCoeffA2 G B) -
      (secondCoeffB1 G B * printedPropLastJ_C G B -
        (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * printedPropLastJ_A2 G B -
        B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
          (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
        printedPropLastJ_B2 G B - printedPropLastJ_A2 G B) =
      (1 + (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B) *
        (-(secondCoeffA2 G B - printedPropLastJ_A2 G B)) -
        (-(secondCoeffB2 G B - printedPropLastJ_B2 G B)) := by ring
  rw [hcomb, hΔA, hΔB, neg_div, neg_neg, neg_div, neg_neg] at hnum_zero
  have hfac_gt : 1 < 1 + (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B := by
    linarith [mul_pos (mul_pos (B.z₁_sub_z₂_pos hB) (zerothState_y_pos hG hB hLR))
      (secondCoeffB1_pos hG hB hLR)]
  have hpos_A : 0 < S / ((7 / 2) * Da) ^ 2 := by positivity
  nlinarith

/-- Existential counterexample showing that on regular channel geometries and physical
non-equilibrium baths, `secondCoeffA2`, `secondCoeffB2`, and `(secondState G B).φa` differ from
their truncated counterparts `printedPropLastJ_A2`, `printedPropLastJ_B2`, and
`printedPropLastJ_φa`, and likewise `secondCoeffC` differs from `printedPropLastJ_C`. -/
theorem counterexample_prop_lastJ :
    (∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
        secondCoeffA2 G B ≠ printedPropLastJ_A2 G B ∧
        secondCoeffB2 G B ≠ printedPropLastJ_B2 G B ∧
        (secondState G B).φa ≠ printedPropLastJ_φa G B) ∧
    (∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
        secondCoeffC G B ≠ printedPropLastJ_C G B) :=
  ⟨⟨_, _, secondState_φa_ne_printedPropLastJ_φa⟩, ⟨_, _, secondCoeffC_ne_printedPropLastJ_C⟩⟩

/-- Governing-germ counterexample showing that the quadratic transit coefficient `u₂.y` of a smooth
perturbed governing solution germ `u` differs from `printedPropCterms_y₂ G B`. -/
theorem counterexample_prop_cterms_y₂_germ :
    ∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary) (u : ℝ → GoverningState)
        (u₀ u₁ u₂ : GoverningState),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
        (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        HasGoverningExpansion u u₀ u₁ u₂ ∧
        u₂.y ≠ printedPropCterms_y₂ G B := by
  obtain ⟨G, B, hG, hB, hLR, hne⟩ := counterexample_prop_cterms_y₂
  obtain ⟨u, hu_sol, hu_exp, -⟩ := exists_smooth_governingSolution_full_expansion hG hB hLR
  exact ⟨G, B, u, zerothState G B, firstState G B, secondState G B, hG, hB, hLR, hu_sol, hu_exp,
    hne⟩

/-- Governing-germ counterexample showing that the quadratic potential coefficient `u₂.φa` of a
smooth perturbed governing solution germ `u` differs from `printedPropLastJ_φa G B` (with
`secondCoeffA2 ≠ printedPropLastJ_A2` and `secondCoeffB2 ≠ printedPropLastJ_B2`). -/
theorem counterexample_prop_lastJ_germ :
    ∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary) (u : ℝ → GoverningState)
        (u₀ u₁ u₂ : GoverningState),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧
        (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        HasGoverningExpansion u u₀ u₁ u₂ ∧
        secondCoeffA2 G B ≠ printedPropLastJ_A2 G B ∧
        secondCoeffB2 G B ≠ printedPropLastJ_B2 G B ∧
        u₂.φa ≠ printedPropLastJ_φa G B := by
  obtain ⟨⟨G, B, hG, hB, hLR, hA2, hB2, hφa⟩, -⟩ := counterexample_prop_lastJ
  obtain ⟨u, hu_sol, hu_exp, -⟩ := exists_smooth_governingSolution_full_expansion hG hB hLR
  exact ⟨G, B, u, zerothState G B, firstState G B, secondState G B, hG, hB, hLR, hu_sol, hu_exp,
    hA2, hB2, hφa⟩

/-! ### 4. Nernst Equilibrium Zero Inside Critical-Voltage Intervals -/

/-- Exhibits a regular `expHornChannel` and physical bath with `paramB G B ≠ 1` and
`criticalVoltage1 G B < 0 < criticalVoltage2 G B` at the cation Nernst potential `B.V = -1` inside
`(criticalVoltage1 G B, criticalVoltage2 G B)` for which `(zerothState G B).J₁ = 0`, so neither
`J₁₀ * J₁₁ < 0` nor eventual strict flux reduction `|J₁(Q₀)| < |J₁₀|` holds for small `Q₀ > 0`. -/
theorem counterexample_thm_JLZ_nernst :
    ∃ (G : ChannelGeometry) (B : TwoSpeciesBoundary) (u : ℝ → GoverningState),
      G.IsRegular ∧ B.IsPhysical ∧ B.L ≠ B.R ∧ paramB G B ≠ 1 ∧
        criticalVoltage1 G B < 0 ∧ 0 < criticalVoltage2 G B ∧
        criticalVoltage1 G B < B.V ∧ B.V < criticalVoltage2 G B ∧
        (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        (∃ u₂, HasGoverningExpansion u (zerothState G B) (firstState G B) u₂) ∧
        ¬ ((zerothState G B).J₁ * (firstState G B).J₁ < 0) ∧
        ¬ (∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(u Q₀).J₁| < |(zerothState G B).J₁|) := by
  let G := expHornChannel 0 (1 / 10) (2 / 10)
  let B : TwoSpeciesBoundary := { z₁ := 2, z₂ := -1, L := Real.exp 2, R := 1, V := -1 }
  obtain ⟨hG, hB, hLR, hBne, hVq1, hVq2⟩ := expHornChannel_criticalVoltage_case_i (-1)
  change G.IsRegular at hG; change B.IsPhysical at hB; change B.L ≠ B.R at hLR
  change paramB G B ≠ 1 at hBne; change criticalVoltage1 G B < 0 at hVq1
  change 0 < criticalVoltage2 G B at hVq2
  have hexp_gt3 : (3 : ℝ) < Real.exp 2 :=
    by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp_gt1 : B.R < B.L := by dsimp [B]; linarith
  have hlog : Real.log B.L - Real.log B.R = 2 := by
    dsimp [B]; rw [Real.log_exp, Real.log_one, sub_zero]
  have hα : G.alpha = 1 / 10 := by rw [ChannelGeometry.alpha_def]; simp [G]
  have hB_gt1 : 1 < paramB G B := by
    have hcrit := hVq1; rw [criticalVoltage1_def, hlog] at hcrit; dsimp [B] at hcrit
    by_contra! hle
    linarith [div_nonneg_of_nonpos (by norm_num : -(2 : ℝ) ≤ 0)
      (by linarith : (-1 : ℝ) * (1 - paramB G B) ≤ 0)]
  have hB_lt3 : paramB G B < 3 := by
    have hup := paramB_le_zerothScaleA_mul_of_gt hG hB hexp_gt1
    rw [zerothScaleA_def, hα, hlog] at hup; dsimp [B] at hup
    have hsub : 0 < Real.exp 2 - 1 := by linarith
    refine hup.trans_lt ?_
    rw [show ((1 - 1 / 10 : ℝ) * Real.exp 2 + 1 / 10 * 1) * (2 / (Real.exp 2 - 1)) =
        (9 * Real.exp 2 + 1) / (5 * (Real.exp 2 - 1)) by field_simp [hsub.ne']; ring,
      div_lt_iff₀ (by positivity)]
    linarith
  have hVq1_lt : criticalVoltage1 G B < B.V := by
    rw [criticalVoltage1_def, hlog]; dsimp [B]
    rw [show -(2 : ℝ) / (-1 * (1 - paramB G B)) = -2 / (paramB G B - 1) by ring,
      div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨u, u₂, hu_sol, hu_exp⟩ := exists_smooth_governingSolution_germ_zeroth_first hG hB hLR
  have hJ₁0 : (zerothState G B).J₁ = 0 := by
    rw [zerothState_J₁, show B.z₁ * B.V + Real.log B.L - Real.log B.R = 0 by
      rw [add_sub_assoc, hlog]; dsimp [B]; norm_num, mul_zero]
  refine ⟨G, B, u, hG, hB, hLR, hBne, hVq1, hVq2, hVq1_lt, by dsimp [B]; linarith,
    hu_sol, ⟨u₂, hu_exp⟩, ?_, ?_⟩
  · rw [hJ₁0, zero_mul]; exact lt_irrefl 0
  · intro hev; rw [hJ₁0, abs_zero] at hev
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨Q₀, hQ₀⟩ := hev.exists
    linarith [abs_nonneg (u Q₀).J₁]

end Papers.arxiv_2312_16872

end
end
