module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.FirstOrder
public import Papers.arxiv_2312_16872.SecondOrderFluxExpansion
public import Papers.arxiv_2312_16872.ChannelSignAnalysis

/-!
# Second-Order Perturbation Solution and Governing Flux Regimes

Complete derivation and uniqueness of the closed-form second-order perturbation state
`secondState G B` together with the full three-order governing expansion characterization and
small-positive-charge species-flux magnitude corollaries for Hamid Mofidi, *"Ion Flow Dynamics
with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`), proved under standard Lean axioms.

## Main declarations

* `second_totalFlux_eq`, `totalFluxCoeff_secondState`, `second_c₁a_add_c₂a_eq`,
  `second_c₁b_add_c₂b_eq`, `second_c₁a_prop_cterms_eq`, `second_c₂a_prop_cterms_eq`,
  `second_c₁b_prop_cterms_eq`, `second_c₂b_prop_cterms_eq`, `second_c₁a_eq`, `second_c₂a_eq`,
  `second_c₁b_eq`, `second_c₂b_eq`, `second_y_prop_cterms_eq`, `second_y_eq`
* `second_J₁_prop_lastJ_eq`, `second_J₁_eq_linear_a`, `second_J₁_eq_linear_b`,
  `second_J₂_prop_lastJ_eq`, `second_J₂_eq_linear_a`, `second_J₂_eq_linear_b`,
  `second_φb_linear_eq`, `second_φa_eq`, `second_φa_prop_lastJ_eq`, `second_φb_eq`,
  `second_φam_eq`, `second_φbm_eq`, `second_J₁_closed_eq`, `second_J₂_closed_eq`,
  `second_eq_secondState`
* `governing_expansion_eq_states`, `exists_smooth_governingSolution_full_expansion`,
  `hasQuadExpansion_governing_scaledIonicCurrent`,
  `governing_flux_abs_case_i1`–`governing_flux_abs_case_ii3`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 3.2 (`\label{prop-cterms}`, lines 590–610): `second_totalFlux_eq`,
  `second_c₁a_add_c₂a_eq`, `second_c₁b_add_c₂b_eq`, `second_c₁a_prop_cterms_eq`–`second_y_eq`.
* Section 3.2 (`\label{prop-lastJ}`, lines 616–686; lines 688–697):
  `second_J₁_prop_lastJ_eq`–`second_eq_secondState`.
* Section 4 (`\label{sec-num}`, lines 703–712; `\label{thm-JLZ}`, lines 722–748):
  `governing_expansion_eq_states`, `exists_smooth_governingSolution_full_expansion`,
  `hasQuadExpansion_governing_scaledIonicCurrent`,
  `governing_flux_abs_case_i1`–`governing_flux_abs_case_ii3`.

## Formalization Notes

* In `\label{prop-cterms}` (lines 598–602) and `\label{prop-lastJ}` (lines 619–676) of
  `arXiv:2312.16872v1`, `second_y_prop_cterms_eq`, `second_y_eq`, `second_J₁_prop_lastJ_eq`,
  `second_J₂_prop_lastJ_eq`, and `second_φb_linear_eq` include the first-order Cauchy cross-term
  $-J_{10}(T_0 y_1 + T_1 y_0) / (z_1 T_0^2 c_{10}^a)$ in $y_2$ and the cubic-log-denominator
  reciprocal-expansion terms in $J_{12}$, $J_{22}$, $\mathcal{A}_2$, and $\mathcal{B}_2$; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### Second-Order Interface Concentrations and Transit Variable -/

section SecondOrderConcentrationsAndTransit

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

/-- Second-order total species flux identity `J₁₂ + J₂₂ = (φ₁^b - φ₁^a) / H(1)`. -/
theorem second_totalFlux_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    totalFluxCoeff u₂.J₁ u₂.J₂ = (u₁.φb - u₁.φa) / G.cumInvArea 1 := by
  have hlhs := (hu_exp.J₁.add hu_exp.J₂).const_mul (G.cumInvArea 1)
  have hrhs := (HasQuadExpansion.const (((B.z₂ - B.z₁) / B.z₂) * (B.c₁L - B.c₁R))).sub
    (HasQuadExpansion.id.mul (hu_exp.φa.sub hu_exp.φb))
  have hquad := ((hlhs.congr (hu_sol.mono fun _ hq ↦ hq.totalFlux_global_eq hG hB)).unique
    hrhs).2.2
  rw [totalFluxCoeff_apply, eq_div_iff (G.cumInvArea_one_pos hG).ne']
  linarith

/-- Total species flux `J₁₂ + J₂₂` of `secondState G B` equals `((firstState G B).φb -
(firstState G B).φa) / H(1)`. -/
theorem totalFluxCoeff_secondState (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    totalFluxCoeff (secondState G B).J₁ (secondState G B).J₂ =
      ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1 := by
  rw [totalFluxCoeff_apply, secondState_J₁, secondState_J₂, secondCoeffA3_def]; ring

/-- Second-order total ionic concentration sum at `x = a`:
`c₁₂^a + c₂₂^a = α (φ₁^a - φ₁^b) + 1 / (8 z₁ c₁₀^a (z₁ - z₂))`. -/
theorem second_c₁a_add_c₂a_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₁a + u₂.c₂a =
      G.alpha * (u₁.φa - u₁.φb) + 1 / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂)) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hz₁ := hB.z₁_pos.ne'; have hz₂ := hB.z₂_neg.ne
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'
  have hzdiff' := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  have hH1 := (G.cumInvArea_one_pos hG).ne'; have hα := (G.alpha_pos hG).ne'
  have hT₂ := second_totalFlux_eq hG hB hu_sol hu_exp; rw [totalFluxCoeff_apply] at hT₂
  have hL_quad := (((hu_exp.J₁.add hu_exp.J₂).congr
    (hu_sol.mono fun _ hq ↦ hq.totalFlux_eq_left hG hB)).unique
      (((HasQuadExpansion.const B.c₁L).sub (hasQuadExpansion_c₁al hB hu_sol hu_exp)).const_mul
        ((B.z₂ - B.z₁) / (B.z₂ * G.cumInvArea G.a)))).2.2
  rw [hT₂, ← G.alpha_mul_cumInvArea_one hG] at hL_quad
  field_simp [hz₁, hz₂, hzdiff, hzdiff', hH1, hα, hu₀.c₁a_pos.ne'] at hL_quad ⊢
  exact mul_left_cancel₀ (mul_ne_zero hz₂ hzdiff) (by linear_combination hL_quad)

/-- Second-order total ionic concentration sum at `x = b`:
`c₁₂^b + c₂₂^b = (1 - β) (φ₁^b - φ₁^a) + 1 / (8 z₁ c₁₀^b (z₁ - z₂))`. -/
theorem second_c₁b_add_c₂b_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₁b + u₂.c₂b =
      (1 - G.beta) * (u₁.φb - u₁.φa) + 1 / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂)) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hz₁ := hB.z₁_pos.ne'; have hz₂ := hB.z₂_neg.ne
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'
  have hzdiff' := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  have hH1 := (G.cumInvArea_one_pos hG).ne'; have hβ := (G.one_sub_beta_pos hG).ne'
  have hT₂ := second_totalFlux_eq hG hB hu_sol hu_exp; rw [totalFluxCoeff_apply] at hT₂
  have hR_quad := (((hu_exp.J₁.add hu_exp.J₂).congr
    (hu_sol.mono fun _ hq ↦ hq.totalFlux_eq_right hG hB)).unique
      (((hasQuadExpansion_c₁br hB hu_sol hu_exp).sub (HasQuadExpansion.const B.c₁R)).const_mul
        ((B.z₂ - B.z₁) / (B.z₂ * (G.cumInvArea 1 - G.cumInvArea G.b))))).2.2
  rw [hT₂, ← G.one_sub_beta_mul_cumInvArea_one hG] at hR_quad
  field_simp [hz₁, hz₂, hzdiff, hzdiff', hH1, hβ, hu₀.c₁b_pos.ne'] at hR_quad ⊢
  exact mul_left_cancel₀ (mul_ne_zero hz₂ hzdiff) (by linear_combination -hR_quad)

private lemma solve_second_conc {z₁ z₂ c₁₂ c₂₂ c₁₀ W : ℝ}
    (hz₁ : z₁ ≠ 0) (hzdiff : z₁ - z₂ ≠ 0) (hc₁₀ : c₁₀ ≠ 0)
    (hsum : c₁₂ + c₂₂ = W + 1 / (8 * z₁ * c₁₀ * (z₁ - z₂)))
    (hcb : z₁ * c₁₂ + z₂ * c₂₂ = -(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀)) :
    c₁₂ = -(z₁ + 4 * z₂) / (24 * z₁ * (z₁ - z₂) ^ 2 * c₁₀) - W * z₂ / (z₁ - z₂) ∧
      c₂₂ = (4 * z₁ + z₂) / (24 * z₁ * (z₁ - z₂) ^ 2 * c₁₀) + W * z₁ / (z₁ - z₂) := by
  have h1 : (z₁ - z₂) * c₁₂ =
      -(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀) - z₂ * (W + 1 / (8 * z₁ * c₁₀ * (z₁ - z₂))) := by
    linear_combination hcb - z₂ * hsum
  have h2 : (z₁ - z₂) * c₂₂ =
      z₁ * (W + 1 / (8 * z₁ * c₁₀ * (z₁ - z₂))) - (-(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀)) := by
    linear_combination z₁ * hsum - hcb
  refine ⟨?_, ?_⟩
  · rw [← mul_div_cancel_left₀ c₁₂ hzdiff, h1]; field_simp [hz₁, hzdiff, hc₁₀]; ring
  · rw [← mul_div_cancel_left₀ c₂₂ hzdiff, h2]; field_simp [hz₁, hzdiff, hc₁₀]; ring

/-- Explicit formula for the second-order cation concentration `c₁₂^a` at `x = a` in terms of
`u₀.c₁a` and `u₁.φa - u₁.φb`. -/
theorem second_c₁a_prop_cterms_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₁a = -(B.z₁ + 4 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a) -
      (u₁.φa - u₁.φb) * G.alpha * B.z₂ / (B.z₁ - B.z₂) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have h := (solve_second_conc hB.z₁_pos.ne' (B.z₁_sub_z₂_pos hB).ne' hu₀.c₁a_pos.ne'
    (second_c₁a_add_c₂a_eq hG hB hu_sol hu_exp) (second_charge_balance_a hB hu_sol hu_exp)).1
  rw [h]; ring

/-- Explicit formula for the second-order anion concentration `c₂₂^a` at `x = a` in terms of
`u₀.c₁a` and `u₁.φa - u₁.φb`. -/
theorem second_c₂a_prop_cterms_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₂a = (4 * B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a) +
      (u₁.φa - u₁.φb) * G.alpha * B.z₁ / (B.z₁ - B.z₂) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have h := (solve_second_conc hB.z₁_pos.ne' (B.z₁_sub_z₂_pos hB).ne' hu₀.c₁a_pos.ne'
    (second_c₁a_add_c₂a_eq hG hB hu_sol hu_exp) (second_charge_balance_a hB hu_sol hu_exp)).2
  rw [h]; ring

/-- Explicit formula for the second-order cation concentration `c₁₂^b` at `x = b` in terms of
`u₀.c₁b` and `u₁.φa - u₁.φb`. -/
theorem second_c₁b_prop_cterms_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₁b = -(B.z₁ + 4 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b) +
      (u₁.φa - u₁.φb) * (1 - G.beta) * B.z₂ / (B.z₁ - B.z₂) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have h := (solve_second_conc hB.z₁_pos.ne' (B.z₁_sub_z₂_pos hB).ne' hu₀.c₁b_pos.ne'
    (second_c₁b_add_c₂b_eq hG hB hu_sol hu_exp) (second_charge_balance_b hB hu_sol hu_exp)).1
  rw [h]; ring

/-- Explicit formula for the second-order anion concentration `c₂₂^b` at `x = b` in terms of
`u₀.c₁b` and `u₁.φa - u₁.φb`. -/
theorem second_c₂b_prop_cterms_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₂b = (4 * B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b) -
      (u₁.φa - u₁.φb) * (1 - G.beta) * B.z₁ / (B.z₁ - B.z₂) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have h := (solve_second_conc hB.z₁_pos.ne' (B.z₁_sub_z₂_pos hB).ne' hu₀.c₁b_pos.ne'
    (second_c₁b_add_c₂b_eq hG hB hu_sol hu_exp) (second_charge_balance_b hB hu_sol hu_exp)).2
  rw [h]; ring

/-- Closed-form characterization `u₂.c₁a = (secondState G B).c₁a` at `x = a`. -/
theorem second_c₁a_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₁a = (secondState G B).c₁a := by
  rw [second_c₁a_prop_cterms_eq hG hB hu_sol hu_exp, zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp, secondState_c₁a]

/-- Closed-form characterization `u₂.c₂a = (secondState G B).c₂a` at `x = a`. -/
theorem second_c₂a_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₂a = (secondState G B).c₂a := by
  rw [second_c₂a_prop_cterms_eq hG hB hu_sol hu_exp, zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp, secondState_c₂a]

/-- Closed-form characterization `u₂.c₁b = (secondState G B).c₁b` at `x = b`. -/
theorem second_c₁b_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₁b = (secondState G B).c₁b := by
  rw [second_c₁b_prop_cterms_eq hG hB hu_sol hu_exp, zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp, secondState_c₁b]

/-- Closed-form characterization `u₂.c₂b = (secondState G B).c₂b` at `x = b`. -/
theorem second_c₂b_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.c₂b = (secondState G B).c₂b := by
  rw [second_c₂b_prop_cterms_eq hG hB hu_sol hu_exp, zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp, secondState_c₂b]

private lemma hasQuadExpansion_id_mul_div {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ z : ℝ}
    (hz : z ≠ 0) (hb₀ : b₀ ≠ 0) (hf : HasQuadExpansion f a₀ a₁ a₂)
    (hg : HasQuadExpansion g b₀ b₁ b₂) :
    HasQuadExpansion (fun q ↦ q * f q / (z * g q))
      0 (a₀ / (z * b₀)) ((a₁ * b₀ - a₀ * b₁) / (z * b₀ ^ 2)) := by
  convert HasQuadExpansion.id.mul (hf.div (hg.const_mul z) (mul_ne_zero hz hb₀)) using 1
  · ext q; exact mul_div_assoc q (f q) (z * g q)
  · ring
  · ring
  · field_simp [hz, hb₀]; ring

/-- Explicit formula for the second-order auxiliary transit variable `y₂` across `(a, b)` in terms
of `u₀` and `u₁`, incorporating the first-order Cauchy cross-term
`-J₁₀ (T₀ y₁ + T₁ y₀) / (z₁ T₀² c₁₀^a)`. -/
theorem second_y_prop_cterms_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.y =
      (u₁.φa - u₁.φb) * u₀.y / (G.cumInvArea 1 * totalFluxCoeff u₀.J₁ u₀.J₂) -
        (u₁.y / u₀.c₁a) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
            u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * totalFluxCoeff u₀.J₁ u₀.J₂) -
            1 / (B.z₁ - B.z₂)) +
        (1 / (2 * B.z₁ ^ 2 * (B.z₁ - B.z₂) ^ 2 * totalFluxCoeff u₀.J₁ u₀.J₂)) *
          (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
        ((u₁.φa - u₁.φb) / (B.z₁ * (B.z₁ - B.z₂) * totalFluxCoeff u₀.J₁ u₀.J₂)) *
          (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) -
        (B.z₁ * B.z₂ / (2 * totalFluxCoeff u₀.J₁ u₀.J₂)) *
          (totalFluxCoeff u₀.J₁ u₀.J₂ * u₁.y + totalFluxCoeff u₁.J₁ u₁.J₂ * u₀.y) ^ 2 +
        ((u₀.φa - u₀.φb) * u₀.y /
            (G.cumInvArea 1 * totalFluxCoeff u₀.J₁ u₀.J₂ * u₀.c₁a)) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
        (u₁.J₁ / (B.z₁ ^ 2 * B.z₂ * totalFluxCoeff u₀.J₁ u₀.J₂ ^ 2)) *
          (1 / u₀.c₁b - 1 / u₀.c₁a) +
        (u₀.J₁ * (u₀.φa - u₀.φb) /
            (B.z₁ ^ 2 * B.z₂ * totalFluxCoeff u₀.J₁ u₀.J₂ ^ 3 * G.cumInvArea 1)) *
          (1 / u₀.c₁b - 1 / u₀.c₁a) -
        u₀.J₁ * (totalFluxCoeff u₀.J₁ u₀.J₂ * u₁.y + totalFluxCoeff u₁.J₁ u₁.J₂ * u₀.y) /
          (B.z₁ * totalFluxCoeff u₀.J₁ u₀.J₂ ^ 2 * u₀.c₁a) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  have hz₁ := hB.z₁_pos.ne'; have hz₂ := hB.z₂_neg.ne
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'; have hH1 := (G.cumInvArea_one_pos hG).ne'
  have hc₁a_ne := hu₀.c₁a_pos.ne'; have hc₁b_ne := hu₀.c₁b_pos.ne'
  have hT₀_raw := hu₀.totalFlux_ne_zero
  have hE₀ : Real.exp (B.z₁ * B.z₂ * (totalFluxCoeff u₀.J₁ u₀.J₂ * u₀.y)) =
      u₀.c₁b / u₀.c₁a := by
    have hm := hu₀.c₁bm_eq
    rw [show u₀.c₁bm B.z₁ = u₀.c₁b by rw [hu₀_eq, zerothState_c₁bm],
      show u₀.c₁am B.z₁ = u₀.c₁a by rw [hu₀_eq, zerothState_c₁am],
      zero_mul, zero_div, zero_mul, sub_zero, ← totalFluxCoeff_apply,
      mul_assoc (B.z₁ * B.z₂)] at hm
    rwa [eq_div_iff hc₁a_ne, eq_comm]
  have hexpK := ((hasQuadExpansion_totalFlux_mul_y hu_exp).const_mul (B.z₁ * B.z₂)).exp
  have hquot := hasQuadExpansion_id_mul_div hz₁ hT₀_raw hu_exp.J₁ (hu_exp.J₁.add hu_exp.J₂)
  have hrhs := (hexpK.mul (hasQuadExpansion_c₁am hB hu_sol hu_exp)).sub
    (hquot.mul ((HasQuadExpansion.const 1).sub hexpK))
  have hquad := (((hasQuadExpansion_c₁bm hB hu_sol hu_exp).congr
    (hu_sol.mono fun _ hq ↦ by simpa only [mul_assoc] using hq.c₁bm_eq)).unique hrhs).2.2
  rw [hE₀, ← totalFluxCoeff_apply u₀.J₁ u₀.J₂, ← totalFluxCoeff_apply u₁.J₁ u₁.J₂] at hquad
  have hT₁ : totalFluxCoeff u₁.J₁ u₁.J₂ = (u₀.φb - u₀.φa) / G.cumInvArea 1 := by
    rw [first_totalFlux_eq hG hB hu_sol hu_exp, hu₀_eq]
  have hc₁a1 : u₁.c₁a = B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
      1 / (2 * (B.z₁ - B.z₂)) := by
    rw [first_c₁a_eq hG hB hu_sol hu_exp, hu₀_eq]
  rw [second_totalFlux_eq hG hB hu_sol hu_exp, second_c₁a_prop_cterms_eq hG hB hu_sol hu_exp,
    second_c₁b_prop_cterms_eq hG hB hu_sol hu_exp, hc₁a1, hT₁] at hquad
  rw [hT₁]
  set T₀ := totalFluxCoeff u₀.J₁ u₀.J₂ with hT₀_def
  set c₁a := u₀.c₁a; set c₁b := u₀.c₁b; set φa₀ := u₀.φa; set φb₀ := u₀.φb
  set y₀ := u₀.y; set J₁₀ := u₀.J₁; set φa₁ := u₁.φa; set φb₁ := u₁.φb
  set y₁ := u₁.y; set J₁₁ := u₁.J₁; set y₂ := u₂.y
  set z₁ := B.z₁; set z₂ := B.z₂; set α := G.alpha; set β := G.beta; set H1 := G.cumInvArea 1
  have hT₀_ne : T₀ ≠ 0 := by rwa [hT₀_def, totalFluxCoeff_apply]
  have hden_ne : z₁ * z₂ * T₀ * c₁b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hz₁ hz₂) hT₀_ne) hc₁b_ne
  refine mul_left_cancel₀ hden_ne ?_
  field_simp [hz₁, hz₂, hzdiff, hH1, hc₁a_ne, hc₁b_ne, hT₀_ne] at hquad ⊢
  linear_combination -hquad / 24

/-- Closed-form characterization `u₂.y = (secondState G B).y` of the second-order auxiliary transit
variable across `(a, b)`. -/
theorem second_y_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.y = (secondState G B).y := by
  rw [second_y_prop_cterms_eq hG hB hu_sol hu_exp, zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp, secondState_y]

end SecondOrderConcentrationsAndTransit

/-! ### Second-Order Species Fluxes and Interface Potentials -/

section SecondOrderFluxesAndPotentials

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

private lemma first_sum_ab_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₁a + u₁.c₂a = G.alpha * (u₀.φa - u₀.φb) ∧
      u₁.c₁b + u₁.c₂b = (1 - G.beta) * (u₀.φb - u₀.φa) := by
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'
  have hzdiff' := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  rw [first_c₁a_eq hG hB hu_sol hu_exp, first_c₂a_eq hG hB hu_sol hu_exp,
    first_c₁b_eq hG hB hu_sol hu_exp, first_c₂b_eq hG hB hu_sol hu_exp, hu₀_eq]
  exact ⟨by field_simp [hzdiff, hzdiff']; ring, by field_simp [hzdiff, hzdiff']; ring⟩

/-- Left-interval formula for the second-order cation flux `J₁₂` in terms of `u₀`, `u₁`, and
`u₂.φa`, including the cubic-log-denominator reciprocal term. -/
theorem second_J₁_prop_lastJ_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₁ =
      (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
          (1 / B.z₁ + (B.V - u₀.φa) / (Real.log B.c₁L - Real.log u₀.c₁a) -
            (B.V - u₀.φa) * (B.c₁L - u₀.c₁a) /
              ((Real.log B.c₁L - Real.log u₀.c₁a) ^ 2 * u₀.c₁a)) -
        (B.z₁ * (B.c₁L - u₀.c₁a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a))) *
          (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) -
        (B.z₁ * B.z₂ * (u₀.φa - u₀.φb) /
            (G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) * (B.z₁ - B.z₂) ^ 2)) *
          ((B.z₁ - B.z₂) * u₁.φa -
            (B.z₁ - B.z₂) * (B.c₁L - u₀.c₁a) * u₁.φa /
              ((Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a) -
            1 / (2 * B.z₁ * u₀.c₁a) +
            (B.c₁L - u₀.c₁a) /
              (2 * B.z₁ * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2) +
            B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.V - u₀.φa) * (B.c₁L + u₀.c₁a) /
              (2 * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2)) +
        B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.V - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) ^ 3 *
            u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hc₁al := hasQuadExpansion_c₁al hB hu_sol hu_exp
  set D := Real.log B.c₁L - Real.log u₀.c₁a with hD_def
  have hD : D ≠ 0 := sub_ne_zero.mpr (hc₁al.eval_zero ▸ hu_sol.self_of_nhds.log_c₁L_ne)
  have hsum1 := (first_sum_ab_eq hG hB hu_sol hu_exp).1
  rw [second_J₁_left_eq hG hB hu_sol hu_exp, B.φL_eq, ← hD_def,
    second_c₁a_add_c₂a_eq hG hB hu_sol hu_exp, hsum1]
  field_simp [hB.z₁_pos.ne', (B.z₁_sub_z₂_pos hB).ne', hu₀.c₁a_pos.ne', (G.alpha_pos hG).ne',
    (G.cumInvArea_one_pos hG).ne', hD]
  ring

/-- Left linear cation flux-potential relation `J₁₂ = 𝒜₁ φ₂^a + 𝒜₂`. -/
theorem second_J₁_eq_linear_a (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₁ = secondCoeffA1 G B * u₂.φa + secondCoeffA2 G B := by
  rw [second_J₁_prop_lastJ_eq hG hB hu_sol hu_exp, zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp, secondCoeffA1_def, secondCoeffA2_def]
  dsimp only
  ring

/-- Right linear cation flux-potential relation `J₁₂ = ℬ₁ φ₂^b + ℬ₂`. -/
theorem second_J₁_eq_linear_b (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₁ = secondCoeffB1 G B * u₂.φb + secondCoeffB2 G B := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  have hu₁_eq := first_eq_firstState hG hB hu_sol hu_exp
  have hc₁br := hasQuadExpansion_c₁br hB hu_sol hu_exp
  have hsum1 := (first_sum_ab_eq hG hB hu_sol hu_exp).2
  have hsum1' : (firstState G B).c₁b + (firstState G B).c₂b =
      (1 - G.beta) * ((zerothState G B).φb - (zerothState G B).φa) := by
    rwa [← hu₁_eq, ← hu₀_eq]
  rw [second_J₁_right_eq hG hB hu_sol hu_exp, B.φR_eq, sub_zero,
    second_c₁b_add_c₂b_eq hG hB hu_sol hu_exp, hsum1, hu₀_eq, hu₁_eq,
    secondCoeffB1_def, secondCoeffB2_def]
  dsimp only
  rw [hsum1']
  set Db := Real.log (zerothState G B).c₁b - Real.log B.c₁R with hDb_def
  have hDb : Db ≠ 0 := by
    rw [hDb_def, ← hu₀_eq]
    exact sub_ne_zero.mpr (hc₁br.eval_zero ▸ hu_sol.self_of_nhds.log_c₁br_ne)
  have hc₁b_ne : (zerothState G B).c₁b ≠ 0 := hu₀_eq ▸ hu₀.c₁b_pos.ne'
  field_simp [hB.z₁_pos.ne', (B.z₁_sub_z₂_pos hB).ne', hc₁b_ne, (G.one_sub_beta_pos hG).ne',
    (G.cumInvArea_one_pos hG).ne', hDb]
  ring

/-- Left-interval formula for the second-order anion flux `J₂₂` in terms of `u₀`, `u₁`, and
`u₂.φa`, including the cubic-log-denominator reciprocal term. -/
theorem second_J₂_prop_lastJ_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₂ =
      (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / (G.cumInvArea 1 * (B.z₂ - B.z₁))) *
          (1 / B.z₂ + (B.V - u₀.φa) / (Real.log B.c₁L - Real.log u₀.c₁a) -
            (B.V - u₀.φa) * (B.c₁L - u₀.c₁a) /
              ((Real.log B.c₁L - Real.log u₀.c₁a) ^ 2 * u₀.c₁a)) +
        (B.z₁ * (B.c₁L - u₀.c₁a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a))) *
          (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) +
        (B.z₁ * B.z₂ * (u₀.φa - u₀.φb) /
            (G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) * (B.z₁ - B.z₂) ^ 2)) *
          ((B.z₁ - B.z₂) * u₁.φa -
            (B.z₁ - B.z₂) * (B.c₁L - u₀.c₁a) * u₁.φa /
              ((Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a) -
            1 / (2 * B.z₁ * u₀.c₁a) +
            (B.c₁L - u₀.c₁a) /
              (2 * B.z₁ * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2) +
            B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.V - u₀.φa) * (B.c₁L + u₀.c₁a) /
              (2 * (Real.log B.c₁L - Real.log u₀.c₁a) * u₀.c₁a ^ 2)) -
        B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.V - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) ^ 3 *
            u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hc₁al := hasQuadExpansion_c₁al hB hu_sol hu_exp
  set D := Real.log B.c₁L - Real.log u₀.c₁a with hD_def
  have hD : D ≠ 0 := sub_ne_zero.mpr (hc₁al.eval_zero ▸ hu_sol.self_of_nhds.log_c₁L_ne)
  have hT₂ := second_totalFlux_eq hG hB hu_sol hu_exp; rw [totalFluxCoeff_apply] at hT₂
  have hJ₂ : u₂.J₂ = (u₁.φb - u₁.φa) / G.cumInvArea 1 - u₂.J₁ := by linarith
  rw [hJ₂, second_J₁_prop_lastJ_eq hG hB hu_sol hu_exp, ← hD_def]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (B.z₁_sub_z₂_pos hB).ne',
    (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne, hu₀.c₁a_pos.ne', (G.alpha_pos hG).ne',
    (G.cumInvArea_one_pos hG).ne', hD]
  ring

/-- Left linear anion flux-potential relation `J₂₂ = -𝒜₁ φ₂^a + 𝒜₃`. -/
theorem second_J₂_eq_linear_a (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₂ = -secondCoeffA1 G B * u₂.φa + secondCoeffA3 G B := by
  have hT₂ := second_totalFlux_eq hG hB hu_sol hu_exp
  rw [totalFluxCoeff_apply, first_eq_firstState hG hB hu_sol hu_exp] at hT₂
  have hJ₂ : u₂.J₂ = ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1 - u₂.J₁ := by
    linarith
  rw [hJ₂, second_J₁_eq_linear_a hG hB hu_sol hu_exp, secondCoeffA3_def]; ring

/-- Right linear anion flux-potential relation `J₂₂ = -ℬ₁ φ₂^b + ℬ₃`. -/
theorem second_J₂_eq_linear_b (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₂ = -secondCoeffB1 G B * u₂.φb + secondCoeffB3 G B := by
  have hT₂ := second_totalFlux_eq hG hB hu_sol hu_exp
  rw [totalFluxCoeff_apply, first_eq_firstState hG hB hu_sol hu_exp] at hT₂
  have hJ₂ : u₂.J₂ = ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1 - u₂.J₁ := by
    linarith
  rw [hJ₂, second_J₁_eq_linear_b hG hB hu_sol hu_exp, secondCoeffB3_def]; ring

/-- Middle-layer potential coupling identity expressing `φ₂^b` linearly in terms of `φ₂^a`,
`secondCoeffC G B`, `secondCoeffA1 G B`, and `secondCoeffA2 G B`. -/
theorem second_φb_linear_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φb = (1 - (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA1 G B) * u₂.φa +
      secondCoeffC G B - (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA2 G B -
      B.z₂ * (zerothState G B).y *
        (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hLR := hu₀.L_ne_R_zero hG hB
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  have hu₁_eq := first_eq_firstState hG hB hu_sol hu_exp
  have hz₁ := hB.z₁_pos.ne'; have hz₂ := hB.z₂_neg.ne
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'; have hH1 := (G.cumInvArea_one_pos hG).ne'
  have hc₁a_ne := (zerothState_c₁a_pos hG hB).ne'
  have hc₁b_ne := (zerothState_c₁b_pos hG hB).ne'
  have hIq := (hu_exp.J₁.const_mul B.z₁).add (hu_exp.J₂.const_mul B.z₂)
  have hφm_quad := ((hu_exp.φbm.congr (hu_sol.mono fun _ hq ↦ hq.φbm_eq)).unique
    (hu_exp.φam.sub (hIq.mul hu_exp.y))).2.2
  have hja := second_potential_jump_a hB hu_sol hu_exp
  have hjb := second_potential_jump_b hB hu_sol hu_exp
  have hT₂ := second_totalFlux_eq hG hB hu_sol hu_exp; rw [totalFluxCoeff_apply, hu₁_eq] at hT₂
  have hI₂ : B.z₁ * u₂.J₁ + B.z₂ * u₂.J₂ =
      (B.z₁ - B.z₂) * (secondCoeffA1 G B * u₂.φa + secondCoeffA2 G B) +
        B.z₂ * (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) := by
    rw [show B.z₁ * u₂.J₁ + B.z₂ * u₂.J₂ =
        (B.z₁ - B.z₂) * u₂.J₁ + B.z₂ * (u₂.J₁ + u₂.J₂) by ring,
      hT₂, second_J₁_eq_linear_a hG hB hu_sol hu_exp]
  have hφb_split : u₂.φb =
      (1 - (B.z₁ - B.z₂) * u₀.y * secondCoeffA1 G B) * u₂.φa +
        (-(u₂.φa - u₂.φam) + (u₂.φb - u₂.φbm) -
          (B.z₁ * u₁.J₁ + B.z₂ * u₁.J₂) * u₁.y -
          (B.z₁ * u₀.J₁ + B.z₂ * u₀.J₂) * u₂.y) -
        (B.z₁ - B.z₂) * u₀.y * secondCoeffA2 G B -
        B.z₂ * u₀.y * (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) := by
    rw [hI₂] at hφm_quad; linarith
  rw [hφb_split, hja, hjb, second_y_eq hG hB hu_sol hu_exp, hu₀_eq, hu₁_eq]
  suffices hC :
      -((B.z₁ ^ 2 * (firstState G B).c₁a + B.z₂ ^ 2 * (firstState G B).c₂a) /
            (2 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) ^ 2) -
          (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) ^ 2)) +
        ((B.z₁ ^ 2 * (firstState G B).c₁b + B.z₂ ^ 2 * (firstState G B).c₂b) /
            (2 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) ^ 2) -
          (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) ^ 2)) -
        (B.z₁ * (firstState G B).J₁ + B.z₂ * (firstState G B).J₂) * (firstState G B).y -
        (B.z₁ * (zerothState G B).J₁ + B.z₂ * (zerothState G B).J₂) * (secondState G B).y =
      secondCoeffC G B by rw [hC]
  have hI₀ := currentCoeff_zerothState_eq_mul_paramLambda hG hB hLR
  rw [currentCoeff_apply, paramLambda_def] at hI₀
  have hBLR : (B.z₁ - B.z₂) * (B.L - B.R) =
      -B.z₁ * B.z₂ * G.cumInvArea 1 *
        totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ := by
    rw [totalFluxCoeff_zerothState hG hB hLR]; field_simp [hz₁, hz₂, hH1]; ring
  rw [hI₀, secondState_y, secondCoeffC_def]
  dsimp only
  rw [currentCoeff_apply, hBLR]
  set v₀ := zerothState G B; set v₁ := firstState G B
  set T₀ := totalFluxCoeff v₀.J₁ v₀.J₂ with hT₀_def
  set dLR := Real.log B.L - Real.log B.R
  have hT₀_ne : T₀ ≠ 0 := by
    rw [hT₀_def, totalFluxCoeff_apply, ← hu₀_eq]; exact hu₀.totalFlux_ne_zero
  have hdLR_ne : dLR ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  field_simp [hz₁, hz₂, hzdiff, hH1, hc₁a_ne, hc₁b_ne, hT₀_ne, hdLR_ne]
  ring

/-- Closed-form characterization `u₂.φa = (secondState G B).φa` of the second-order electric
potential at `x = a`. -/
theorem second_φa_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φa = (secondState G B).φa := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  have hJa := second_J₁_eq_linear_a hG hB hu_sol hu_exp
  have hJb := second_J₁_eq_linear_b hG hB hu_sol hu_exp
  rw [second_φb_linear_eq hG hB hu_sol hu_exp] at hJb
  have heq : secondCoeffDenom G B * u₂.φa =
      secondCoeffB1 G B * secondCoeffC G B -
        (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * secondCoeffA2 G B -
        B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
          (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
        secondCoeffB2 G B - secondCoeffA2 G B := by
    rw [secondCoeffDenom_def]; linarith
  rw [secondState_φa, eq_div_iff (secondCoeffDenom_ne_zero hG hB hLR)]
  linarith

/-- Explicit rational formula for the second-order electric potential `φ₂^a` at `x = a` in terms of
the linear-system coefficients `secondCoeffB1`, `secondCoeffC`, `secondCoeffA2`, `secondCoeffB2`,
and `secondCoeffDenom`. -/
theorem second_φa_prop_lastJ_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φa =
      (secondCoeffB1 G B * secondCoeffC G B -
          (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * secondCoeffA2 G B -
          B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
            (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
          secondCoeffB2 G B - secondCoeffA2 G B) /
        secondCoeffDenom G B := by
  rw [second_φa_eq hG hB hu_sol hu_exp, secondState_φa]

/-- Closed-form characterization `u₂.φb = (secondState G B).φb` of the second-order electric
potential at `x = b`. -/
theorem second_φb_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φb = (secondState G B).φb := by
  rw [second_φb_linear_eq hG hB hu_sol hu_exp, second_φa_eq hG hB hu_sol hu_exp, secondState_φb]

/-- Closed-form characterization `u₂.φam = (secondState G B).φam` of the second-order middle-layer
potential at `x = a⁺`. -/
theorem second_φam_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φam = (secondState G B).φam := by
  have hj := second_potential_jump_a hB hu_sol hu_exp
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, first_eq_firstState hG hB hu_sol hu_exp,
    second_φa_eq hG hB hu_sol hu_exp] at hj
  rw [secondState_φam]; linarith

/-- Closed-form characterization `u₂.φbm = (secondState G B).φbm` of the second-order middle-layer
potential at `x = b⁻`. -/
theorem second_φbm_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φbm = (secondState G B).φbm := by
  have hj := second_potential_jump_b hB hu_sol hu_exp
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, first_eq_firstState hG hB hu_sol hu_exp,
    second_φb_eq hG hB hu_sol hu_exp] at hj
  rw [secondState_φbm]; linarith

/-- Closed-form characterization `u₂.J₁ = (secondState G B).J₁` of the second-order cation flux. -/
theorem second_J₁_closed_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₁ = (secondState G B).J₁ := by
  rw [second_J₁_eq_linear_a hG hB hu_sol hu_exp, second_φa_eq hG hB hu_sol hu_exp, secondState_J₁]

/-- Closed-form characterization `u₂.J₂ = (secondState G B).J₂` of the second-order anion flux. -/
theorem second_J₂_closed_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₂ = (secondState G B).J₂ := by
  rw [second_J₂_eq_linear_a hG hB hu_sol hu_exp, second_φa_eq hG hB hu_sol hu_exp, secondState_J₂]

/-- Uniqueness and closed-form characterization `u₂ = secondState G B` of the complete eleven-field
second-order perturbation state for any regular channel geometry `G` and physical bath `B`. -/
theorem second_eq_secondState (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂ = secondState G B :=
  GoverningState.ext
    (second_φa_eq hG hB hu_sol hu_exp)
    (second_φb_eq hG hB hu_sol hu_exp)
    (second_φam_eq hG hB hu_sol hu_exp)
    (second_φbm_eq hG hB hu_sol hu_exp)
    (second_c₁a_eq hG hB hu_sol hu_exp)
    (second_c₂a_eq hG hB hu_sol hu_exp)
    (second_c₁b_eq hG hB hu_sol hu_exp)
    (second_c₂b_eq hG hB hu_sol hu_exp)
    (second_y_eq hG hB hu_sol hu_exp)
    (second_J₁_closed_eq hG hB hu_sol hu_exp)
    (second_J₂_closed_eq hG hB hu_sol hu_exp)

end SecondOrderFluxesAndPotentials

/-! ### Full Three-Order Governing Expansion and Small-Charge Flux Magnitude Regimes -/

section FullExpansionAndFluxRegimes

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

/-- Simultaneous uniqueness and closed-form characterization of the zeroth-, first-, and
second-order perturbation states `(u₀, u₁, u₂)` of any governing solution germ around `Q₀ = 0`. -/
theorem governing_expansion_eq_states (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀ = zerothState G B ∧ u₁ = firstState G B ∧ u₂ = secondState G B :=
  ⟨zeroth_eq_zerothState hG hB hu_sol hu_exp,
    first_eq_firstState hG hB hu_sol hu_exp,
    second_eq_secondState hG hB hu_sol hu_exp⟩

/-- Existence of a smooth (`ContDiffAt ℝ ⊤`) perturbed governing solution germ `u` around `Q₀ = 0`
whose quadratic asymptotic expansion is given explicitly by `(zerothState G B, firstState G B,
secondState G B)` for any regular channel geometry `G` and physical bath `B` with `B.L ≠ B.R`. -/
theorem exists_smooth_governingSolution_full_expansion
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    ∃ u : ℝ → GoverningState,
      (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        HasGoverningExpansion u (zerothState G B) (firstState G B) (secondState G B) ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).φa) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).φb) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).φam) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).φbm) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₁a) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₂a) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₁b) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₂b) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).y) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).J₁) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).J₂) 0 := by
  obtain ⟨u, u₀, u₁, u₂, hu_sol, hu_exp, hcd⟩ := exists_smooth_governingSolution_germ hG hB hLR
  obtain ⟨rfl, rfl, rfl⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact ⟨u, hu_sol, hu_exp, hcd⟩

/-- Quadratic expansion of the diffusion-weighted total ionic current `ℐ(Q₀)` of any governing
solution germ around `Q₀ = 0` in terms of `zerothState G B`, `firstState G B`, and
`secondState G B`. -/
theorem hasQuadExpansion_governing_scaledIonicCurrent (D₁ D₂ : ℝ)
    (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (scaledIonicCurrent B.z₁ B.z₂ D₁ D₂ u)
      (scaledCurrentCoeff B.z₁ B.z₂ D₁ D₂ (zerothState G B).J₁ (zerothState G B).J₂)
      (scaledCurrentCoeff B.z₁ B.z₂ D₁ D₂ (firstState G B).J₁ (firstState G B).J₂)
      (scaledCurrentCoeff B.z₁ B.z₂ D₁ D₂ (secondState G B).J₁ (secondState G B).J₂) := by
  obtain ⟨rfl, rfl, rfl⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact hasQuadExpansion_scaledIonicCurrent B.z₁ B.z₂ D₁ D₂ hu_exp

/-- Small-positive-`Q₀` governing species-flux magnitude comparison when `Vq1 < 0 < Vq2` and
`Vq1 < V < Vq2` away from the Nernst potentials: `|(u Q₀).J₁| < |u₀.J₁|` and
`|u₀.J₂| < |(u Q₀).J₂|`. -/
theorem governing_flux_abs_case_i1 (hG : G.IsRegular) (hB : B.IsPhysical)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV1 : criticalVoltage1 G B < B.V) (hV2 : B.V < criticalVoltage2 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(u Q₀).J₁| < |u₀.J₁| ∧ |u₀.J₂| < |(u Q₀).J₂| := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  obtain ⟨rfl, rfl, _⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact eventually_flux_abs_case_i1 hG hB hLR hBne hVq1 hVq2 hV1 hV2 hN1 hN2 hu_exp.J₁ hu_exp.J₂

/-- Small-positive-`Q₀` governing species-flux magnitude comparison when `Vq1 < 0 < Vq2` and
`V < Vq1` away from the Nernst potentials: `|u₀.J₁| < |(u Q₀).J₁|` and
`|u₀.J₂| < |(u Q₀).J₂|`. -/
theorem governing_flux_abs_case_i2 (hG : G.IsRegular) (hB : B.IsPhysical)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : B.V < criticalVoltage1 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |u₀.J₁| < |(u Q₀).J₁| ∧ |u₀.J₂| < |(u Q₀).J₂| := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  obtain ⟨rfl, rfl, _⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact eventually_flux_abs_case_i2 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2 hu_exp.J₁ hu_exp.J₂

/-- Small-positive-`Q₀` governing species-flux magnitude comparison when `Vq1 < 0 < Vq2` and
`Vq2 < V` away from the Nernst potentials: `|(u Q₀).J₁| < |u₀.J₁|` and
`|(u Q₀).J₂| < |u₀.J₂|`. -/
theorem governing_flux_abs_case_i3 (hG : G.IsRegular) (hB : B.IsPhysical)
    (hBne : paramB G B ≠ 1) (hVq1 : criticalVoltage1 G B < 0) (hVq2 : 0 < criticalVoltage2 G B)
    (hV : criticalVoltage2 G B < B.V)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(u Q₀).J₁| < |u₀.J₁| ∧ |(u Q₀).J₂| < |u₀.J₂| := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  obtain ⟨rfl, rfl, _⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact eventually_flux_abs_case_i3 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2 hu_exp.J₁ hu_exp.J₂

/-- Small-positive-`Q₀` governing species-flux magnitude comparison when `Vq2 < 0 < Vq1` and
`Vq2 < V < Vq1` away from the Nernst potentials: `|(u Q₀).J₁| < |u₀.J₁|` and
`|u₀.J₂| < |(u Q₀).J₂|`. -/
theorem governing_flux_abs_case_ii1 (hG : G.IsRegular) (hB : B.IsPhysical)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV2 : criticalVoltage2 G B < B.V) (hV1 : B.V < criticalVoltage1 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(u Q₀).J₁| < |u₀.J₁| ∧ |u₀.J₂| < |(u Q₀).J₂| := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  obtain ⟨rfl, rfl, _⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact eventually_flux_abs_case_ii1 hG hB hLR hBne hVq1 hVq2 hV2 hV1 hN1 hN2 hu_exp.J₁ hu_exp.J₂

/-- Small-positive-`Q₀` governing species-flux magnitude comparison when `Vq2 < 0 < Vq1` and
`Vq1 < V` away from the Nernst potentials: `|u₀.J₁| < |(u Q₀).J₁|` and
`|u₀.J₂| < |(u Q₀).J₂|`. -/
theorem governing_flux_abs_case_ii2 (hG : G.IsRegular) (hB : B.IsPhysical)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : criticalVoltage1 G B < B.V)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |u₀.J₁| < |(u Q₀).J₁| ∧ |u₀.J₂| < |(u Q₀).J₂| := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  obtain ⟨rfl, rfl, _⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact eventually_flux_abs_case_ii2 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2 hu_exp.J₁ hu_exp.J₂

/-- Small-positive-`Q₀` governing species-flux magnitude comparison when `Vq2 < 0 < Vq1` and
`V < Vq2` away from the Nernst potentials: `|(u Q₀).J₁| < |u₀.J₁|` and
`|(u Q₀).J₂| < |u₀.J₂|`. -/
theorem governing_flux_abs_case_ii3 (hG : G.IsRegular) (hB : B.IsPhysical)
    (hBne : paramB G B ≠ 1) (hVq1 : 0 < criticalVoltage1 G B) (hVq2 : criticalVoltage2 G B < 0)
    (hV : B.V < criticalVoltage2 G B)
    (hN1 : B.z₁ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hN2 : B.z₂ * B.V + Real.log B.L - Real.log B.R ≠ 0)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∀ᶠ Q₀ in 𝓝[>] (0 : ℝ), |(u Q₀).J₁| < |u₀.J₁| ∧ |(u Q₀).J₂| < |u₀.J₂| := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  obtain ⟨rfl, rfl, _⟩ := governing_expansion_eq_states hG hB hu_sol hu_exp
  exact eventually_flux_abs_case_ii3 hG hB hLR hBne hVq1 hVq2 hV hN1 hN2 hu_exp.J₁ hu_exp.J₂

end FullExpansionAndFluxRegimes

end Papers.arxiv_2312_16872

end

end
