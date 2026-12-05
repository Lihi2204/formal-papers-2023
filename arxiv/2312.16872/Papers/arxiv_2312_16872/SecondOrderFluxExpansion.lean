module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.InterfaceSecondOrder

/-!
# Second-Order Outer-Interval Nernst–Planck Flux Asymptotic Expansions

Second-order species-flux perturbation expansions across the outer uncharged subintervals $[0, a]$
and $[b, 1]$ together with the transit-weighted total-flux product expansion $(J_1 + J_2) y$ for
Section 3.2 of Hamid Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent Charge"*
(`arXiv:2312.16872v1`).

## Main declarations

* `hasQuadExpansion_φal`, `hasQuadExpansion_φbr`, `hasQuadExpansion_totalFlux_mul_y`
* `second_J₁_left_of_φal`, `second_J₂_left_of_φal`,
  `second_J₁_right_of_φbr`, `second_J₂_right_of_φbr`
* `second_J₁_left_eq`, `second_J₂_left_eq`, `second_J₁_right_eq`, `second_J₂_right_eq`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 3.2 (`\label{LemQuad2}`, lines 482–495): `hasQuadExpansion_φal`, `hasQuadExpansion_φbr`.
* Section 3.2 (`\label{LemJ2}`, lines 527–557): `hasQuadExpansion_totalFlux_mul_y`,
  `second_J₁_left_of_φal`, `second_J₂_left_of_φal`, `second_J₁_right_of_φbr`,
  `second_J₂_right_of_φbr`, `second_J₁_left_eq`, `second_J₂_left_eq`,
  `second_J₁_right_eq`, `second_J₂_right_eq`.

## Formalization Notes

* In `\label{LemJ2}` (lines 530–550 of `arXiv:2312.16872v1`), expanding the reciprocal log-ratio
  $(\ln c_k^L - \ln c_k^{a,l})^{-1}$ to order $Q_0^2$ contributes the cubic-log-denominator
  geometric-series term
  $+z_1 z_2^2 (c_1^L - c_{10}^a) (c_{11}^a + c_{21}^a)^2 (\phi^L - \phi_0^a) /
    (\alpha H(1) (\ln c_1^L - \ln c_{10}^a)^3 (c_{10}^a)^2 (z_1 - z_2)^2)$
  in $J_{12}$ and
  $+z_1^2 z_2 (c_2^L - c_{20}^a) (c_{11}^a + c_{21}^a)^2 (\phi^L - \phi_0^a) /
    (\alpha H(1) (\ln c_2^L - \ln c_{20}^a)^3 (c_{20}^a)^2 (z_1 - z_2)^2)$
  in $J_{22}$ (and the symmetric cubic-log-denominator terms across $[b, 1]$), omitted from the
  printed display; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### Transit-Weighted Total-Flux Product Expansion (`K₁`, `K₂`) -/

/-- Quadratic expansion of the transit-weighted total species flux `((u q).J₁ + (u q).J₂) * (u q).y`
with linear coefficient `K₁ = T₀ y₁ + T₁ y₀` and quadratic coefficient
`K₂ = T₂ y₀ + T₁ y₁ + T₀ y₂`. -/
theorem hasQuadExpansion_totalFlux_mul_y {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ ((u q).J₁ + (u q).J₂) * (u q).y)
      (totalFluxCoeff u₀.J₁ u₀.J₂ * u₀.y)
      (totalFluxCoeff u₀.J₁ u₀.J₂ * u₁.y + totalFluxCoeff u₁.J₁ u₁.J₂ * u₀.y)
      (totalFluxCoeff u₂.J₁ u₂.J₂ * u₀.y + totalFluxCoeff u₁.J₁ u₁.J₂ * u₁.y +
        totalFluxCoeff u₀.J₁ u₀.J₂ * u₂.y) := by
  simp only [totalFluxCoeff_apply]
  convert (hu_exp.J₁.add hu_exp.J₂).mul hu_exp.y using 1
  ring

/-! ### Generic Outer-Interval Nernst–Planck Flux Quadratic Expansion -/

private lemma hasQuadExpansion_outerFlux (cB φB z H : ℝ) (hH : H ≠ 0)
    {c φ : ℝ → ℝ} {c₀ c₁ c₂ φ₀ φ₁ φ₂ : ℝ} (hc₀ : 0 < c₀)
    (hD : Real.log cB - Real.log c₀ ≠ 0)
    (hc : HasQuadExpansion c c₀ c₁ c₂) (hφ : HasQuadExpansion φ φ₀ φ₁ φ₂) :
    HasQuadExpansion
      (fun q ↦ ((cB - c q) / H) * (1 + z * (φB - φ q) / (Real.log cB - Real.log (c q))))
      (((cB - c₀) / H) * (1 + z * (φB - φ₀) / (Real.log cB - Real.log c₀)))
      (-(c₁ / H) * (1 + z * (φB - φ₀) / (Real.log cB - Real.log c₀)) +
        ((cB - c₀) / H) *
          ((-z * φ₁ * (Real.log cB - Real.log c₀) + z * (φB - φ₀) * (c₁ / c₀)) /
            (Real.log cB - Real.log c₀) ^ 2))
      (-(c₂ / H) * (1 + z * (φB - φ₀) / (Real.log cB - Real.log c₀) -
            z * (φB - φ₀) * (cB - c₀) / ((Real.log cB - Real.log c₀) ^ 2 * c₀)) -
        (z * (cB - c₀) / (H * (Real.log cB - Real.log c₀))) * φ₂ +
        (z * c₁ * φ₁ / (H * (Real.log cB - Real.log c₀))) *
          (1 - (cB - c₀) / ((Real.log cB - Real.log c₀) * c₀)) -
        z * c₁ ^ 2 * (φB - φ₀) * (cB + c₀) /
          (2 * H * (Real.log cB - Real.log c₀) ^ 2 * c₀ ^ 2) +
        z * c₁ ^ 2 * (cB - c₀) * (φB - φ₀) /
          (H * (Real.log cB - Real.log c₀) ^ 3 * c₀ ^ 2)) := by
  have hfac1 : HasQuadExpansion (fun q ↦ (cB - c q) / H)
      ((cB - c₀) / H) (-(c₁ / H)) (-(c₂ / H)) := by
    convert ((HasQuadExpansion.const cB).sub hc).const_mul H⁻¹ using 1
    · ext q; exact div_eq_inv_mul (cB - c q) H
    · exact div_eq_inv_mul (cB - c₀) H
    · ring
    · ring
  have hnum : HasQuadExpansion (fun q ↦ z * (φB - φ q)) (z * (φB - φ₀)) (-z * φ₁) (-z * φ₂) := by
    convert ((HasQuadExpansion.const φB).sub hφ).const_mul z using 1 <;> ring
  have hden := (HasQuadExpansion.const (Real.log cB)).sub (hc.log hc₀)
  have hfac2 := (HasQuadExpansion.const 1).add (hnum.div hden hD)
  convert hfac1.mul hfac2 using 1
  · field_simp [hH, hD, hc₀.ne']; ring
  · field_simp [hH, hD, hc₀.ne']; ring

/-! ### Closed-Form Boundary-Layer Potential Expansions and Second-Order Outer Fluxes -/

section SecondOrderFluxes

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

private lemma first_c₁a_c₁b_aux (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₁a = B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (2 * (B.z₁ - B.z₂)) ∧
      u₁.c₁b = B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) / (B.z₁ - B.z₂) -
        1 / (2 * (B.z₁ - B.z₂)) := by
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hdiff : B.z₁ - B.z₂ ≠ 0 := (B.z₁_sub_z₂_pos hB).ne'
  have hdiff' : B.z₂ - B.z₁ ≠ 0 := sub_ne_zero.mpr (hB.z₂_neg.trans hB.z₁_pos).ne
  have hT := hu_exp.J₁.add hu_exp.J₂
  obtain ⟨_, hT₁_glob, _⟩ := (hT.const_mul (G.cumInvArea 1)).unique
    (((HasQuadExpansion.const (((B.z₂ - B.z₁) / B.z₂) * (B.c₁L - B.c₁R))).sub
      (HasQuadExpansion.id.mul (hu_exp.φa.sub hu_exp.φb))).congr
      (hu_sol.mono fun q hq ↦ (hq.totalFlux_global_eq hG hB).symm))
  have hleft_ev : ∀ᶠ q in 𝓝 0, G.cumInvArea G.a * ((u q).J₁ + (u q).J₂) =
      ((B.z₂ - B.z₁) / B.z₂) * (B.c₁L - (u q).c₁al B.z₁ B.z₂) :=
    hu_sol.mono fun q hq ↦ by
      rw [hq.totalFlux_eq_left hG hB]; field_simp [hz₂, (G.cumInvArea_a_pos hG).ne']
  obtain ⟨_, h1_a, _⟩ := (hT.const_mul (G.cumInvArea G.a)).unique
    ((((HasQuadExpansion.const B.c₁L).sub (hasQuadExpansion_c₁al hB hu_sol hu_exp)).const_mul
      ((B.z₂ - B.z₁) / B.z₂)).congr (hleft_ev.mono fun _ hq ↦ hq.symm))
  have hsum_a : u₁.c₁a + u₁.c₂a = G.alpha * (u₀.φa - u₀.φb) := by
    rw [← G.alpha_mul_cumInvArea_one hG, mul_assoc, hT₁_glob] at h1_a
    field_simp [hz₂, hdiff'] at h1_a; exact mul_left_cancel₀ hz₂ (by linear_combination h1_a)
  have helec1_a := (interface_zeroth_first_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.2.2
  have hright_ev : ∀ᶠ q in 𝓝 0,
      (G.cumInvArea 1 - G.cumInvArea G.b) * ((u q).J₁ + (u q).J₂) =
        ((B.z₂ - B.z₁) / B.z₂) * ((u q).c₁br B.z₁ B.z₂ - B.c₁R) :=
    hu_sol.mono fun q hq ↦ by
      rw [hq.totalFlux_eq_right hG hB]
      field_simp [hz₂, (sub_pos.mpr (G.cumInvArea_b_lt_one hG)).ne']
  obtain ⟨_, h1_b, _⟩ := (hT.const_mul (G.cumInvArea 1 - G.cumInvArea G.b)).unique
    ((((hasQuadExpansion_c₁br hB hu_sol hu_exp).sub (HasQuadExpansion.const B.c₁R)).const_mul
      ((B.z₂ - B.z₁) / B.z₂)).congr (hright_ev.mono fun _ hq ↦ hq.symm))
  have hsum_b : u₁.c₁b + u₁.c₂b = (1 - G.beta) * (u₀.φb - u₀.φa) := by
    rw [← G.one_sub_beta_mul_cumInvArea_one hG, mul_assoc, hT₁_glob] at h1_b
    field_simp [hz₂, hdiff'] at h1_b; exact mul_left_cancel₀ hz₂ (by linear_combination -h1_b)
  have helec1_b := (interface_zeroth_first_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.2.2
  refine ⟨?_, ?_⟩ <;> field_simp [hdiff]
  · linear_combination 2 * helec1_a - 2 * B.z₂ * hsum_a
  · linear_combination 2 * helec1_b - 2 * B.z₂ * hsum_b

/-- Closed-form quadratic expansion of the left-layer electric potential `φ^{a,l}` at `x = a`. -/
theorem hasQuadExpansion_φal (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φal B.z₁ B.z₂)
      u₀.φa (u₁.φa - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a))
      (u₂.φa + B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
          (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) := by
  have hc₁₀ : 0 < u₀.c₁a := hu_exp.c₁a.eval_zero ▸ hu_sol.self_of_nhds.c₁a_pos
  convert hasQuadExpansion_φal_of_c₁a hB hu_sol hu_exp using 1
  rw [(first_c₁a_c₁b_aux hG hB hu_sol hu_exp).1]
  field_simp [hB.z₁_pos.ne', hc₁₀.ne', (B.z₁_sub_z₂_pos hB).ne']; ring

/-- Closed-form quadratic expansion of the right-layer electric potential `φ^{b,r}` at `x = b`. -/
theorem hasQuadExpansion_φbr (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φbr B.z₁ B.z₂)
      u₀.φb (u₁.φb - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b))
      (u₂.φb + B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) /
          (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2)) := by
  have hc₁₀ : 0 < u₀.c₁b := hu_exp.c₁b.eval_zero ▸ hu_sol.self_of_nhds.c₁b_pos
  convert hasQuadExpansion_φbr_of_c₁b hB hu_sol hu_exp using 1
  rw [(first_c₁a_c₁b_aux hG hB hu_sol hu_exp).2]
  field_simp [hB.z₁_pos.ne', hc₁₀.ne', (B.z₁_sub_z₂_pos hB).ne']; ring

/-- Second-order cation flux `u₂.J₁` from `[0, a]` expressed in terms of any quadratic coefficient
`φ₂al` of `φ^{a,l}`, including the cubic-log-denominator reciprocal term. -/
theorem second_J₁_left_of_φal {φ₂al : ℝ} (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂)
    (hφal : HasQuadExpansion (fun q ↦ (u q).φal B.z₁ B.z₂)
      u₀.φa (u₁.φa - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a)) φ₂al) :
    u₂.J₁ =
      (B.z₂ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
          (1 + B.z₁ * (B.φL - u₀.φa) / (Real.log B.c₁L - Real.log u₀.c₁a) -
            B.z₁ * (B.φL - u₀.φa) * (B.c₁L - u₀.c₁a) /
              ((Real.log B.c₁L - Real.log u₀.c₁a) ^ 2 * u₀.c₁a)) -
        (B.z₁ * (B.c₁L - u₀.c₁a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a))) *
          (φ₂al - B.z₂ * (B.φL - u₀.φa) /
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
        B.z₂ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1) +
        B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) ^ 3 *
            u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
  have hu0 := hu_sol.self_of_nhds
  have hc₁a0 : 0 < u₀.c₁a := hu_exp.c₁a.eval_zero ▸ hu0.c₁a_pos
  have hc₁al := hasQuadExpansion_c₁al hB hu_sol hu_exp
  have hD : Real.log B.c₁L - Real.log u₀.c₁a ≠ 0 :=
    sub_ne_zero.mpr (hc₁al.eval_zero ▸ hu0.log_c₁L_ne)
  have hout := (hasQuadExpansion_outerFlux B.c₁L B.φL B.z₁ (G.cumInvArea G.a)
    (G.cumInvArea_a_pos hG).ne' hc₁a0 hD hc₁al hφal).congr
    (hu_sol.mono fun _ hq ↦ hq.J₁_eq_left.symm)
  obtain ⟨_, _, hJ₂⟩ := hu_exp.J₁.unique hout
  rw [hJ₂, ← G.alpha_mul_cumInvArea_one hG]
  have hdiff : B.z₁ - B.z₂ ≠ 0 := (B.z₁_sub_z₂_pos hB).ne'
  have hdiff' : B.z₂ - B.z₁ ≠ 0 := sub_ne_zero.mpr (hB.z₂_neg.trans hB.z₁_pos).ne
  field_simp [hB.z₁_pos.ne', hc₁a0.ne', hdiff, hdiff', hD, (G.alpha_pos hG).ne',
    (G.cumInvArea_one_pos hG).ne']
  ring

/-- Second-order anion flux `u₂.J₂` from `[0, a]` expressed in terms of any quadratic coefficient
`φ₂al` of `φ^{a,l}`, including the cubic-log-denominator reciprocal term. -/
theorem second_J₂_left_of_φal {φ₂al : ℝ} (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂)
    (hφal : HasQuadExpansion (fun q ↦ (u q).φal B.z₁ B.z₂)
      u₀.φa (u₁.φa - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a)) φ₂al) :
    u₂.J₂ =
      -(B.z₁ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
          (1 + B.z₂ * (B.φL - u₀.φa) / (Real.log B.c₂L - Real.log u₀.c₂a) -
            B.z₂ * (B.φL - u₀.φa) * (B.c₂L - u₀.c₂a) /
              ((Real.log B.c₂L - Real.log u₀.c₂a) ^ 2 * u₀.c₂a)) -
        (B.z₂ * (B.c₂L - u₀.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a))) *
          (φ₂al + B.z₁ * (B.φL - u₀.φa) /
            (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 *
              (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a)) +
        (B.z₁ * B.z₂ * (u₁.c₁a + u₁.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) * (B.z₁ - B.z₂))) *
          (u₁.φa - (B.c₂L - u₀.c₂a) * u₁.φa / ((Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
            (B.c₂L - u₀.c₂a) /
              (2 * B.z₁ * (B.z₁ - B.z₂) *
                (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a) -
            B.z₁ * (u₁.c₁a + u₁.c₂a) * (B.φL - u₀.φa) * (B.c₂L + u₀.c₂a) /
              (2 * (B.z₁ - B.z₂) * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a ^ 2)) +
        B.z₁ * B.z₂ * (B.φL - u₀.φa) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a * G.alpha * G.cumInvArea 1 *
            (Real.log B.c₂L - Real.log u₀.c₂a)) +
        B.z₁ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1) +
        B.z₁ ^ 2 * B.z₂ * (B.c₂L - u₀.c₂a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) ^ 3 *
            u₀.c₂a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
  have hu0 := hu_sol.self_of_nhds
  have hc₁a0 : 0 < u₀.c₁a := hu_exp.c₁a.eval_zero ▸ hu0.c₁a_pos
  have hc₂a0 : 0 < u₀.c₂a := hu_exp.c₂a.eval_zero ▸ hu0.c₂a_pos
  have hc₂al := hasQuadExpansion_c₂al hB hu_sol hu_exp
  set D := Real.log B.c₂L - Real.log u₀.c₂a
  have hD_def : Real.log B.c₂L - Real.log u₀.c₂a = D := rfl
  have hD : D ≠ 0 := sub_ne_zero.mpr (hc₂al.eval_zero ▸ hu0.log_c₂L_ne)
  have hout := (hasQuadExpansion_outerFlux B.c₂L B.φL B.z₂ (G.cumInvArea G.a)
    (G.cumInvArea_a_pos hG).ne' hc₂a0 hD hc₂al hφal).congr
    (hu_sol.mono fun _ hq ↦ hq.J₂_eq_left.symm)
  obtain ⟨_, _, hJ₂⟩ := hu_exp.J₂.unique hout
  have helec0 := (interface_zeroth_first_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.1
  have hc₂a_eq : u₀.c₂a = -B.z₁ * u₀.c₁a / B.z₂ := by rw [eq_div_iff hB.z₂_neg.ne]; linarith
  rw [hJ₂, ← G.alpha_mul_cumInvArea_one hG, hD_def, hc₂a_eq]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, hc₁a0.ne', (B.z₁_sub_z₂_pos hB).ne', hD,
    (G.alpha_pos hG).ne', (G.cumInvArea_one_pos hG).ne']
  ring

/-- Second-order cation flux `u₂.J₁` from `[b, 1]` expressed in terms of any quadratic coefficient
`φ₂br` of `φ^{b,r}`, including the cubic-log-denominator reciprocal term. -/
theorem second_J₁_right_of_φbr {φ₂br : ℝ} (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂)
    (hφbr : HasQuadExpansion (fun q ↦ (u q).φbr B.z₁ B.z₂)
      u₀.φb (u₁.φb - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b)) φ₂br) :
    u₂.J₁ =
      -(B.z₂ * (u₂.c₁b + u₂.c₂b) / ((B.z₁ - B.z₂) * (1 - G.beta) * G.cumInvArea 1)) *
          (1 + B.z₁ * (u₀.φb - B.φR) / (Real.log u₀.c₁b - Real.log B.c₁R) -
            B.z₁ * (u₀.φb - B.φR) * (u₀.c₁b - B.c₁R) /
              ((Real.log u₀.c₁b - Real.log B.c₁R) ^ 2 * u₀.c₁b)) +
        (B.z₁ * (u₀.c₁b - B.c₁R) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₁b - Real.log B.c₁R))) *
          (φ₂br - B.z₂ * (u₀.φb - B.φR) /
            (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b ^ 2)) -
        (B.z₁ * B.z₂ * (u₁.c₁b + u₁.c₂b) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₁b - Real.log B.c₁R) * (B.z₁ - B.z₂))) *
          (u₁.φb - (u₀.c₁b - B.c₁R) * u₁.φb / ((Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) +
            (u₀.c₁b - B.c₁R) /
              (2 * B.z₁ * (B.z₁ - B.z₂) * (Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b ^ 2) +
            B.z₂ * (u₁.c₁b + u₁.c₂b) * (u₀.φb - B.φR) * (B.c₁R + u₀.c₁b) /
              (2 * (B.z₁ - B.z₂) * (Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b ^ 2)) +
        B.z₁ * B.z₂ * (u₀.φb - B.φR) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b * (1 - G.beta) * G.cumInvArea 1 *
            (Real.log u₀.c₁b - Real.log B.c₁R)) +
        B.z₂ / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂) ^ 2 * (1 - G.beta) * G.cumInvArea 1) +
        B.z₁ * B.z₂ ^ 2 * (u₀.c₁b - B.c₁R) * (u₁.c₁b + u₁.c₂b) ^ 2 * (u₀.φb - B.φR) /
          ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₁b - Real.log B.c₁R) ^ 3 *
            u₀.c₁b ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
  have hu0 := hu_sol.self_of_nhds
  have hc₁b0 : 0 < u₀.c₁b := hu_exp.c₁b.eval_zero ▸ hu0.c₁b_pos
  have hc₁br := hasQuadExpansion_c₁br hB hu_sol hu_exp
  have hDb : Real.log u₀.c₁b - Real.log B.c₁R ≠ 0 :=
    sub_ne_zero.mpr (hc₁br.eval_zero ▸ hu0.log_c₁br_ne)
  have hD_neg : Real.log B.c₁R - Real.log u₀.c₁b ≠ 0 := fun h ↦ hDb (by linarith)
  have hHb_pos : 0 < G.cumInvArea 1 - G.cumInvArea G.b := sub_pos.mpr (G.cumInvArea_b_lt_one hG)
  have hev : (fun q ↦ -(((B.c₁R - (u q).c₁br B.z₁ B.z₂) / (G.cumInvArea 1 - G.cumInvArea G.b)) *
      (1 + B.z₁ * (B.φR - (u q).φbr B.z₁ B.z₂) /
        (Real.log B.c₁R - Real.log ((u q).c₁br B.z₁ B.z₂))))) =ᶠ[𝓝 0] fun q ↦ (u q).J₁ :=
    hu_sol.mono fun q hq ↦ by
      dsimp only
      have hlog_ne : Real.log ((u q).c₁br B.z₁ B.z₂) - Real.log B.c₁R ≠ 0 :=
        sub_ne_zero.mpr hq.log_c₁br_ne
      have hlog_ne' : Real.log B.c₁R - Real.log ((u q).c₁br B.z₁ B.z₂) ≠ 0 :=
        fun h ↦ hlog_ne (by linarith)
      rw [hq.J₁_eq_right]; field_simp [hHb_pos.ne', hlog_ne, hlog_ne']; ring
  have hout := (hasQuadExpansion_outerFlux B.c₁R B.φR B.z₁ (G.cumInvArea 1 - G.cumInvArea G.b)
    hHb_pos.ne' hc₁b0 hD_neg hc₁br hφbr).neg.congr hev
  obtain ⟨_, _, hJ₂⟩ := hu_exp.J₁.unique hout
  rw [hJ₂, ← G.one_sub_beta_mul_cumInvArea_one hG,
    show Real.log B.c₁R - Real.log u₀.c₁b = -(Real.log u₀.c₁b - Real.log B.c₁R) by ring]
  have hdiff : B.z₁ - B.z₂ ≠ 0 := (B.z₁_sub_z₂_pos hB).ne'
  have hdiff' : B.z₂ - B.z₁ ≠ 0 := sub_ne_zero.mpr (hB.z₂_neg.trans hB.z₁_pos).ne
  field_simp [hB.z₁_pos.ne', hc₁b0.ne', hdiff, hdiff', hDb, (G.one_sub_beta_pos hG).ne',
    (G.cumInvArea_one_pos hG).ne']
  ring

/-- Second-order anion flux `u₂.J₂` from `[b, 1]` expressed in terms of any quadratic coefficient
`φ₂br` of `φ^{b,r}`, including the cubic-log-denominator reciprocal term. -/
theorem second_J₂_right_of_φbr {φ₂br : ℝ} (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂)
    (hφbr : HasQuadExpansion (fun q ↦ (u q).φbr B.z₁ B.z₂)
      u₀.φb (u₁.φb - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b)) φ₂br) :
    u₂.J₂ =
      (B.z₁ * (u₂.c₁b + u₂.c₂b) / ((B.z₁ - B.z₂) * (1 - G.beta) * G.cumInvArea 1)) *
          (1 + B.z₂ * (u₀.φb - B.φR) / (Real.log u₀.c₂b - Real.log B.c₂R) -
            B.z₂ * (u₀.φb - B.φR) * (u₀.c₂b - B.c₂R) /
              ((Real.log u₀.c₂b - Real.log B.c₂R) ^ 2 * u₀.c₂b)) +
        (B.z₂ * (u₀.c₂b - B.c₂R) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₂b - Real.log B.c₂R))) *
          (φ₂br + B.z₁ * (u₀.φb - B.φR) /
            (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 *
              (Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₁b * u₀.c₂b)) +
        (B.z₁ * B.z₂ * (u₁.c₁b + u₁.c₂b) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₂b - Real.log B.c₂R) * (B.z₁ - B.z₂))) *
          (u₁.φb - (u₀.c₂b - B.c₂R) * u₁.φb / ((Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₂b) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) +
            (u₀.c₂b - B.c₂R) /
              (2 * B.z₁ * (B.z₁ - B.z₂) *
                (Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₁b * u₀.c₂b) -
            B.z₁ * (u₁.c₁b + u₁.c₂b) * (u₀.φb - B.φR) * (B.c₂R + u₀.c₂b) /
              (2 * (B.z₁ - B.z₂) * (Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₂b ^ 2)) -
        B.z₁ * B.z₂ * (u₀.φb - B.φR) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b * (1 - G.beta) * G.cumInvArea 1 *
            (Real.log u₀.c₂b - Real.log B.c₂R)) -
        B.z₁ / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂) ^ 2 * (1 - G.beta) * G.cumInvArea 1) +
        B.z₁ ^ 2 * B.z₂ * (u₀.c₂b - B.c₂R) * (u₁.c₁b + u₁.c₂b) ^ 2 * (u₀.φb - B.φR) /
          ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₂b - Real.log B.c₂R) ^ 3 *
            u₀.c₂b ^ 2 * (B.z₁ - B.z₂) ^ 2) := by
  have hu0 := hu_sol.self_of_nhds
  have hc₁b0 : 0 < u₀.c₁b := hu_exp.c₁b.eval_zero ▸ hu0.c₁b_pos
  have hc₂b0 : 0 < u₀.c₂b := hu_exp.c₂b.eval_zero ▸ hu0.c₂b_pos
  have hc₂br := hasQuadExpansion_c₂br hB hu_sol hu_exp
  set Db := Real.log u₀.c₂b - Real.log B.c₂R
  have hDb : Db ≠ 0 := sub_ne_zero.mpr (hc₂br.eval_zero ▸ hu0.log_c₂br_ne)
  have hD_neg : Real.log B.c₂R - Real.log u₀.c₂b ≠ 0 := fun h ↦ hDb (by linarith)
  have hHb_pos : 0 < G.cumInvArea 1 - G.cumInvArea G.b := sub_pos.mpr (G.cumInvArea_b_lt_one hG)
  have hev : (fun q ↦ -(((B.c₂R - (u q).c₂br B.z₁ B.z₂) / (G.cumInvArea 1 - G.cumInvArea G.b)) *
      (1 + B.z₂ * (B.φR - (u q).φbr B.z₁ B.z₂) /
        (Real.log B.c₂R - Real.log ((u q).c₂br B.z₁ B.z₂))))) =ᶠ[𝓝 0] fun q ↦ (u q).J₂ :=
    hu_sol.mono fun q hq ↦ by
      dsimp only
      have hlog_ne : Real.log ((u q).c₂br B.z₁ B.z₂) - Real.log B.c₂R ≠ 0 :=
        sub_ne_zero.mpr hq.log_c₂br_ne
      have hlog_ne' : Real.log B.c₂R - Real.log ((u q).c₂br B.z₁ B.z₂) ≠ 0 :=
        fun h ↦ hlog_ne (by linarith)
      rw [hq.J₂_eq_right]; field_simp [hHb_pos.ne', hlog_ne, hlog_ne']; ring
  have hout := (hasQuadExpansion_outerFlux B.c₂R B.φR B.z₂ (G.cumInvArea 1 - G.cumInvArea G.b)
    hHb_pos.ne' hc₂b0 hD_neg hc₂br hφbr).neg.congr hev
  obtain ⟨_, _, hJ₂⟩ := hu_exp.J₂.unique hout
  have helec0 := (interface_zeroth_first_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.1
  have hc₂b_eq : u₀.c₂b = -B.z₁ * u₀.c₁b / B.z₂ := by rw [eq_div_iff hB.z₂_neg.ne]; linarith
  rw [hJ₂, ← G.one_sub_beta_mul_cumInvArea_one hG,
    show Real.log B.c₂R - Real.log u₀.c₂b = -Db by dsimp [Db]; ring, hc₂b_eq]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, hc₁b0.ne', (B.z₁_sub_z₂_pos hB).ne', hDb,
    (G.one_sub_beta_pos hG).ne', (G.cumInvArea_one_pos hG).ne']
  ring

/-- Complete second-order cation flux formula on `[0, a]` in small permanent charge `Q₀`,
incorporating the cubic-log-denominator reciprocal expansion term. -/
theorem second_J₁_left_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₁ =
      (B.z₂ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
          (1 + B.z₁ * (B.φL - u₀.φa) / (Real.log B.c₁L - Real.log u₀.c₁a) -
            B.z₁ * (B.φL - u₀.φa) * (B.c₁L - u₀.c₁a) /
              ((Real.log B.c₁L - Real.log u₀.c₁a) ^ 2 * u₀.c₁a)) -
        (B.z₁ * (B.c₁L - u₀.c₁a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a))) *
          (u₂.φa +
            B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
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
        B.z₂ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1) +
        B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log u₀.c₁a) ^ 3 *
            u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) :=
  second_J₁_left_of_φal hG hB hu_sol hu_exp (hasQuadExpansion_φal hG hB hu_sol hu_exp)

/-- Complete second-order anion flux formula on `[0, a]` in small permanent charge `Q₀`,
incorporating the cubic-log-denominator reciprocal expansion term. -/
theorem second_J₂_left_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₂ =
      -(B.z₁ * (u₂.c₁a + u₂.c₂a) / ((B.z₁ - B.z₂) * G.alpha * G.cumInvArea 1)) *
          (1 + B.z₂ * (B.φL - u₀.φa) / (Real.log B.c₂L - Real.log u₀.c₂a) -
            B.z₂ * (B.φL - u₀.φa) * (B.c₂L - u₀.c₂a) /
              ((Real.log B.c₂L - Real.log u₀.c₂a) ^ 2 * u₀.c₂a)) -
        (B.z₂ * (B.c₂L - u₀.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a))) *
          (u₂.φa +
            B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
            B.z₁ * (B.φL - u₀.φa) /
              (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 *
                (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a)) +
        (B.z₁ * B.z₂ * (u₁.c₁a + u₁.c₂a) /
            (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) * (B.z₁ - B.z₂))) *
          (u₁.φa - (B.c₂L - u₀.c₂a) * u₁.φa / ((Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
            (B.c₂L - u₀.c₂a) /
              (2 * B.z₁ * (B.z₁ - B.z₂) *
                (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₁a * u₀.c₂a) -
            B.z₁ * (u₁.c₁a + u₁.c₂a) * (B.φL - u₀.φa) * (B.c₂L + u₀.c₂a) /
              (2 * (B.z₁ - B.z₂) * (Real.log B.c₂L - Real.log u₀.c₂a) * u₀.c₂a ^ 2)) +
        B.z₁ * B.z₂ * (B.φL - u₀.φa) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a * G.alpha * G.cumInvArea 1 *
            (Real.log B.c₂L - Real.log u₀.c₂a)) +
        B.z₁ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2 * G.alpha * G.cumInvArea 1) +
        B.z₁ ^ 2 * B.z₂ * (B.c₂L - u₀.c₂a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.φL - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * (Real.log B.c₂L - Real.log u₀.c₂a) ^ 3 *
            u₀.c₂a ^ 2 * (B.z₁ - B.z₂) ^ 2) :=
  second_J₂_left_of_φal hG hB hu_sol hu_exp (hasQuadExpansion_φal hG hB hu_sol hu_exp)

/-- Complete second-order cation flux formula on `[b, 1]` in small permanent charge `Q₀`,
incorporating the cubic-log-denominator reciprocal expansion term. -/
theorem second_J₁_right_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₁ =
      -(B.z₂ * (u₂.c₁b + u₂.c₂b) / ((B.z₁ - B.z₂) * (1 - G.beta) * G.cumInvArea 1)) *
          (1 + B.z₁ * (u₀.φb - B.φR) / (Real.log u₀.c₁b - Real.log B.c₁R) -
            B.z₁ * (u₀.φb - B.φR) * (u₀.c₁b - B.c₁R) /
              ((Real.log u₀.c₁b - Real.log B.c₁R) ^ 2 * u₀.c₁b)) +
        (B.z₁ * (u₀.c₁b - B.c₁R) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₁b - Real.log B.c₁R))) *
          (u₂.φb +
            B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
            B.z₂ * (u₀.φb - B.φR) /
              (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b ^ 2)) -
        (B.z₁ * B.z₂ * (u₁.c₁b + u₁.c₂b) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₁b - Real.log B.c₁R) * (B.z₁ - B.z₂))) *
          (u₁.φb - (u₀.c₁b - B.c₁R) * u₁.φb / ((Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) +
            (u₀.c₁b - B.c₁R) /
              (2 * B.z₁ * (B.z₁ - B.z₂) * (Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b ^ 2) +
            B.z₂ * (u₁.c₁b + u₁.c₂b) * (u₀.φb - B.φR) * (B.c₁R + u₀.c₁b) /
              (2 * (B.z₁ - B.z₂) * (Real.log u₀.c₁b - Real.log B.c₁R) * u₀.c₁b ^ 2)) +
        B.z₁ * B.z₂ * (u₀.φb - B.φR) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b * (1 - G.beta) * G.cumInvArea 1 *
            (Real.log u₀.c₁b - Real.log B.c₁R)) +
        B.z₂ / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂) ^ 2 * (1 - G.beta) * G.cumInvArea 1) +
        B.z₁ * B.z₂ ^ 2 * (u₀.c₁b - B.c₁R) * (u₁.c₁b + u₁.c₂b) ^ 2 * (u₀.φb - B.φR) /
          ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₁b - Real.log B.c₁R) ^ 3 *
            u₀.c₁b ^ 2 * (B.z₁ - B.z₂) ^ 2) :=
  second_J₁_right_of_φbr hG hB hu_sol hu_exp (hasQuadExpansion_φbr hG hB hu_sol hu_exp)

/-- Complete second-order anion flux formula on `[b, 1]` in small permanent charge `Q₀`,
incorporating the cubic-log-denominator reciprocal expansion term. -/
theorem second_J₂_right_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.J₂ =
      (B.z₁ * (u₂.c₁b + u₂.c₂b) / ((B.z₁ - B.z₂) * (1 - G.beta) * G.cumInvArea 1)) *
          (1 + B.z₂ * (u₀.φb - B.φR) / (Real.log u₀.c₂b - Real.log B.c₂R) -
            B.z₂ * (u₀.φb - B.φR) * (u₀.c₂b - B.c₂R) /
              ((Real.log u₀.c₂b - Real.log B.c₂R) ^ 2 * u₀.c₂b)) +
        (B.z₂ * (u₀.c₂b - B.c₂R) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₂b - Real.log B.c₂R))) *
          (u₂.φb +
            B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) +
            B.z₁ * (u₀.φb - B.φR) /
              (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 *
                (Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₁b * u₀.c₂b)) +
        (B.z₁ * B.z₂ * (u₁.c₁b + u₁.c₂b) /
            ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₂b - Real.log B.c₂R) * (B.z₁ - B.z₂))) *
          (u₁.φb - (u₀.c₂b - B.c₂R) * u₁.φb / ((Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₂b) -
            1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) +
            (u₀.c₂b - B.c₂R) /
              (2 * B.z₁ * (B.z₁ - B.z₂) *
                (Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₁b * u₀.c₂b) -
            B.z₁ * (u₁.c₁b + u₁.c₂b) * (u₀.φb - B.φR) * (B.c₂R + u₀.c₂b) /
              (2 * (B.z₁ - B.z₂) * (Real.log u₀.c₂b - Real.log B.c₂R) * u₀.c₂b ^ 2)) -
        B.z₁ * B.z₂ * (u₀.φb - B.φR) /
          (8 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b * (1 - G.beta) * G.cumInvArea 1 *
            (Real.log u₀.c₂b - Real.log B.c₂R)) -
        B.z₁ / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂) ^ 2 * (1 - G.beta) * G.cumInvArea 1) +
        B.z₁ ^ 2 * B.z₂ * (u₀.c₂b - B.c₂R) * (u₁.c₁b + u₁.c₂b) ^ 2 * (u₀.φb - B.φR) /
          ((1 - G.beta) * G.cumInvArea 1 * (Real.log u₀.c₂b - Real.log B.c₂R) ^ 3 *
            u₀.c₂b ^ 2 * (B.z₁ - B.z₂) ^ 2) :=
  second_J₂_right_of_φbr hG hB hu_sol hu_exp (hasQuadExpansion_φbr hG hB hu_sol hu_exp)

end SecondOrderFluxes

end Papers.arxiv_2312_16872

end

end
