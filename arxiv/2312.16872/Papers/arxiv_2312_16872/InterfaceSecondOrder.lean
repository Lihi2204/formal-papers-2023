module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.ZerothFirstDefs

/-!
# Second-Order Interface Matching and Auxiliary Boundary-Layer Expansions

Second-order interface perturbation identities and boundary-layer quadratic asymptotic expansions
in small permanent charge $Q_0$ for Section 3.2 of Hamid Mofidi, *"Ion Flow Dynamics with
Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`): a reusable single-interface Taylor-jet
engine yielding the second-order charge-balance and potential-jump relations at $x = a$ and
$x = b$, together with quadratic expansions for the interface charge ratio, its logarithm, and all
eight auxiliary boundary-layer potentials and concentrations.

## Main declarations

* `interface_zeroth_first_coeffs`, `interface_second_order_coeffs`,
  `IsGoverningSolution.matching_conc_rpow_a`, `IsGoverningSolution.matching_conc_rpow_b`
* `second_potential_jump_charge_eq_a`, `second_potential_jump_charge_eq_b`,
  `second_charge_balance_a`, `second_potential_jump_a`,
  `second_charge_balance_b`, `second_potential_jump_b`
* `hasQuadExpansion_chargeRatio_a`, `hasQuadExpansion_log_chargeRatio_a`,
  `hasQuadExpansion_φal_of_c₁a`, `hasQuadExpansion_φbr_of_c₁b`,
  `hasQuadExpansion_c₁al`, `hasQuadExpansion_c₁br`, `hasQuadExpansion_c₂al`,
  `hasQuadExpansion_c₂br`, `hasQuadExpansion_c₁am`, `hasQuadExpansion_c₁bm`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 3.2 (`\label{LemQuad1}`, `\eqref{phi2^a}`, `\eqref{c1a-rep}`, lines 451–475):
  `interface_zeroth_first_coeffs`, `interface_second_order_coeffs`,
  `IsGoverningSolution.matching_conc_rpow_a`, `IsGoverningSolution.matching_conc_rpow_b`,
  `second_potential_jump_charge_eq_a`, `second_potential_jump_charge_eq_b`,
  `second_charge_balance_a`, `second_potential_jump_a`, `second_charge_balance_b`,
  `second_potential_jump_b`.
* Section 3.2 (`\label{LemQuad2}`, line 494, and lines 510–520):
  `hasQuadExpansion_chargeRatio_a`, `hasQuadExpansion_log_chargeRatio_a`,
  `hasQuadExpansion_φal_of_c₁a`, `hasQuadExpansion_φbr_of_c₁b`,
  `hasQuadExpansion_c₁al`, `hasQuadExpansion_c₁br`, `hasQuadExpansion_c₂al`,
  `hasQuadExpansion_c₂br`, `hasQuadExpansion_c₁am`, `hasQuadExpansion_c₁bm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### Single-Interface Asymptotic Expansion Engine -/

private lemma comp_zero_hasQuadExpansion {f g : ℝ → ℝ} {a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hg_diff : ContDiffAt ℝ 3 g 0) (hg : HasQuadExpansion g b₀ b₁ b₂)
    (hf : HasQuadExpansion f 0 a₁ a₂) :
    HasQuadExpansion (fun q ↦ g (f q)) b₀ (b₁ * a₁) (b₁ * a₂ + b₂ * a₁ ^ 2) := by
  obtain ⟨hb₀, hb₁, hb₂⟩ := hg.unique (HasQuadExpansion.of_contDiffAt_zero hg_diff)
  subst hb₀ hb₁ hb₂
  exact hf.comp_contDiffAt hg_diff

private lemma interface_all_coeffs {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁)
    {c₁ c₂ Δ : ℝ → ℝ} {c₁₀ c₁₁ c₁₂ c₂₀ c₂₁ c₂₂ Δ₀ Δ₁ Δ₂ : ℝ}
    (hc₁ : HasQuadExpansion c₁ c₁₀ c₁₁ c₁₂) (hc₂ : HasQuadExpansion c₂ c₂₀ c₂₁ c₂₂)
    (hΔ : HasQuadExpansion Δ Δ₀ Δ₁ Δ₂)
    (hpos₁ : ∀ᶠ q in 𝓝 0, 0 < c₁ q) (hpos₂ : ∀ᶠ q in 𝓝 0, 0 < c₂ q)
    (hcharge : ∀ᶠ q in 𝓝 0,
      z₁ * c₁ q * Real.exp (z₁ * Δ q) + z₂ * c₂ q * Real.exp (z₂ * Δ q) + q = 0)
    (hmatch : ∀ᶠ q in 𝓝 0,
      ((z₂ - z₁) / z₂) *
          ((1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂))) =
        c₁ q * Real.exp (z₁ * Δ q) + c₂ q * Real.exp (z₂ * Δ q) + q * Δ q) :
    (Δ₀ = 0 ∧ z₁ * c₁₀ + z₂ * c₂₀ = 0 ∧
        Δ₁ = -1 / (2 * z₁ * (z₁ - z₂) * c₁₀) ∧ z₁ * c₁₁ + z₂ * c₂₁ = -1 / 2) ∧
      (Δ₂ = -(z₁ * c₁₂ + z₂ * c₂₂) / (z₁ * (z₁ - z₂) * c₁₀) +
          (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
          (z₁ ^ 3 * c₁₀ + z₂ ^ 3 * c₂₀) / (8 * (z₁ * (z₁ - z₂) * c₁₀) ^ 3) ∧
        z₁ * c₁₂ + z₂ * c₂₂ = -(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀) ∧
        Δ₂ = (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
          (z₁ + z₂) / (12 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2)) := by
  have hc₁₀ : 0 < c₁₀ := hc₁.eval_zero ▸ hpos₁.self_of_nhds
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  set X : ℝ → ℝ := fun q ↦ z₁ * c₁ q * Real.exp (z₁ * Δ q)
  set τ : ℝ → ℝ := fun q ↦ q / X q
  have hX0_pos : 0 < X 0 := by
    dsimp [X]; rw [hc₁.eval_zero]; exact mul_pos (mul_pos hz₁ hc₁₀) (Real.exp_pos _)
  have hcont_X : ContinuousAt X 0 :=
    (hc₁.continuousAt_zero.const_mul z₁).mul (hΔ.continuousAt_zero.const_mul z₁).rexp
  have hcont_τ : ContinuousAt τ 0 := continuousAt_id.div hcont_X hX0_pos.ne'
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_tend : Filter.Tendsto τ (𝓝 0) (𝓝 0) := by simpa [hτ0] using hcont_τ.tendsto
  have hall := hpos₁.and (hpos₂.and (hcharge.and hmatch))
  have hev_ne : Δ =ᶠ[𝓝[≠] (0 : ℝ)] fun q ↦ interfacePotentialJump z₁ z₂ (τ q) := by
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with q ⟨hq1, hq2, hqc, hqm⟩ hq_ne
    exact governing_interface_jump_eq hz₂ hz₁ hq1 hq2 hq_ne hqc hqm
  have hJ_tend : Filter.Tendsto (interfacePotentialJump z₁ z₂) (𝓝 0) (𝓝 0) := by
    simpa [interfacePotentialJump_zero hz₂ hz₁] using
      (contDiffAt_interfacePotentialJump z₁ z₂).continuousAt.tendsto
  have hΔ₀ : Δ₀ = 0 := tendsto_nhds_unique
    (by simpa [hΔ.eval_zero] using hΔ.continuousAt_zero.tendsto.mono_left nhdsWithin_le_nhds)
    (((hJ_tend.comp hτ_tend).mono_left nhdsWithin_le_nhds).congr' hev_ne.symm)
  have hΔ_eq : Δ =ᶠ[𝓝 0] fun q ↦ interfacePotentialJump z₁ z₂ (τ q) := by
    filter_upwards [hall] with q ⟨hq1, hq2, hqc, hqm⟩
    rcases eq_or_ne q 0 with rfl | hq_ne
    · simp [τ, hΔ.eval_zero, hΔ₀, interfacePotentialJump_zero hz₂ hz₁]
    · exact governing_interface_jump_eq hz₂ hz₁ hq1 hq2 hq_ne hqc hqm
  have hΔ0 : HasQuadExpansion Δ 0 Δ₁ Δ₂ := hΔ₀ ▸ hΔ
  have hX : HasQuadExpansion X (z₁ * c₁₀) (z₁ * c₁₀ * (z₁ * Δ₁) + z₁ * c₁₁)
      (z₁ * c₁₀ * (z₁ * Δ₂ + (z₁ * Δ₁) ^ 2 / 2) +
        (z₁ * c₁₁) * (z₁ * Δ₁) + (z₁ * c₁₂) * 1) := by
    simpa [X, mul_zero, Real.exp_zero] using (hc₁.const_mul z₁).mul (hΔ0.const_mul z₁).exp
  have hτ := HasQuadExpansion.id.div hX (mul_pos hz₁ hc₁₀).ne'
  rw [zero_div] at hτ
  have hcomp := (comp_zero_hasQuadExpansion
    ((contDiffAt_interfacePotentialJump z₁ z₂).of_le (by norm_num))
    (hasQuadExpansion_interfacePotentialJump hz₂ hz₁) hτ).congr hΔ_eq.symm
  obtain ⟨_, hΔ₁_raw, hΔ₂_jump⟩ := hΔ0.unique hcomp
  have hΔ₁ : Δ₁ = -1 / (2 * z₁ * (z₁ - z₂) * c₁₀) := by
    rw [hΔ₁_raw]; field_simp [hz₁.ne', hc₁₀.ne', hdiff]; ring
  have hY : HasQuadExpansion (fun q ↦ z₂ * c₂ q * Real.exp (z₂ * Δ q))
      (z₂ * c₂₀) (z₂ * c₂₀ * (z₂ * Δ₁) + z₂ * c₂₁)
      (z₂ * c₂₀ * (z₂ * Δ₂ + (z₂ * Δ₁) ^ 2 / 2) +
        (z₂ * c₂₁) * (z₂ * Δ₁) + (z₂ * c₂₂) * 1) := by
    simpa [mul_zero, Real.exp_zero] using (hc₂.const_mul z₂).mul (hΔ0.const_mul z₂).exp
  obtain ⟨h0, h1, h2⟩ := ((hX.add hY).add HasQuadExpansion.id).unique
    ((HasQuadExpansion.const 0).congr (hcharge.mono fun _ hq ↦ hq.symm))
  have helec0 : z₁ * c₁₀ + z₂ * c₂₀ = 0 := by linarith
  have hc₂₀_eq : c₂₀ = -z₁ * c₁₀ / z₂ := by rw [eq_div_iff hz₂.ne]; linarith
  have helec1 : z₁ * c₁₁ + z₂ * c₂₁ = -1 / 2 := by
    rw [show z₂ * c₂₀ = -z₁ * c₁₀ by linarith, hΔ₁] at h1
    field_simp [hz₁.ne', hc₁₀.ne', hdiff] at h1
    have h1' := mul_left_cancel₀ hdiff (show (z₁ - z₂) * (2 * (z₁ * c₁₁ + z₂ * c₂₁) + 1) =
      (z₁ - z₂) * 0 by linear_combination h1)
    linarith
  have hc₂₁_eq : c₂₁ = (-1 / 2 - z₁ * c₁₁) / z₂ := by rw [eq_div_iff hz₂.ne]; linarith
  have hΔ₂_simp : Δ₂ = (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
      (z₁ + z₂) / (12 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) := by
    rw [hΔ₂_jump, hΔ₁, hc₂₁_eq]; field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hdiff]; ring
  have hden_ne : z₁ * (z₁ - z₂) * c₁₀ ≠ 0 := mul_ne_zero (mul_ne_zero hz₁.ne' hdiff) hc₁₀.ne'
  have hΔ₂_cb : Δ₂ = -(z₁ * c₁₂ + z₂ * c₂₂) / (z₁ * (z₁ - z₂) * c₁₀) +
      (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
      (z₁ ^ 3 * c₁₀ + z₂ ^ 3 * c₂₀) / (8 * (z₁ * (z₁ - z₂) * c₁₀) ^ 3) := by
    have hcoeff : z₁ ^ 2 * c₁₀ + z₂ ^ 2 * c₂₀ = z₁ * (z₁ - z₂) * c₁₀ := by
      rw [hc₂₀_eq]; field_simp [hz₂.ne]; ring
    have hlin : z₁ * (z₁ - z₂) * c₁₀ * Δ₂ = -(z₁ * c₁₂ + z₂ * c₂₂) -
        (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) * Δ₁ - (z₁ ^ 3 * c₁₀ + z₂ ^ 3 * c₂₀) * Δ₁ ^ 2 / 2 := by
      rw [← hcoeff]; linarith
    rw [← mul_div_cancel_left₀ Δ₂ hden_ne, hlin, hΔ₁]; field_simp [hden_ne]; ring
  have hcharge2 : z₁ * c₁₂ + z₂ * c₂₂ = -(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀) := by
    have hS : (z₁ * c₁₂ + z₂ * c₂₂) / (z₁ * (z₁ - z₂) * c₁₀) =
        -Δ₂ + (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
          (z₁ ^ 3 * c₁₀ + z₂ ^ 3 * c₂₀) / (8 * (z₁ * (z₁ - z₂) * c₁₀) ^ 3) := by
      rw [neg_div] at hΔ₂_cb; linarith
    rw [← div_mul_cancel₀ (z₁ * c₁₂ + z₂ * c₂₂) hden_ne, hS, hΔ₂_simp, hc₂₀_eq]
    field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hdiff]; ring
  exact ⟨⟨hΔ₀, helec0, hΔ₁, helec1⟩, ⟨hΔ₂_cb, hcharge2, hΔ₂_simp⟩⟩

/-- Zeroth- and first-order single-interface perturbation relations: for opposite-signed valences
`z₂ < 0 < z₁` and positive concentration germs `c₁, c₂` with potential jump `Δ` satisfying the
interface charge-balance and concentration-matching equations near `0`, `Δ₀ = 0`,
`z₁ c₁₀ + z₂ c₂₀ = 0`, `Δ₁ = -1 / (2 z₁ (z₁ - z₂) c₁₀)`, and `z₁ c₁₁ + z₂ c₂₁ = -1 / 2`. -/
theorem interface_zeroth_first_coeffs {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁)
    {c₁ c₂ Δ : ℝ → ℝ} {c₁₀ c₁₁ c₁₂ c₂₀ c₂₁ c₂₂ Δ₀ Δ₁ Δ₂ : ℝ}
    (hc₁ : HasQuadExpansion c₁ c₁₀ c₁₁ c₁₂) (hc₂ : HasQuadExpansion c₂ c₂₀ c₂₁ c₂₂)
    (hΔ : HasQuadExpansion Δ Δ₀ Δ₁ Δ₂)
    (hpos₁ : ∀ᶠ q in 𝓝 0, 0 < c₁ q) (hpos₂ : ∀ᶠ q in 𝓝 0, 0 < c₂ q)
    (hcharge : ∀ᶠ q in 𝓝 0,
      z₁ * c₁ q * Real.exp (z₁ * Δ q) + z₂ * c₂ q * Real.exp (z₂ * Δ q) + q = 0)
    (hmatch : ∀ᶠ q in 𝓝 0,
      ((z₂ - z₁) / z₂) *
          ((1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂))) =
        c₁ q * Real.exp (z₁ * Δ q) + c₂ q * Real.exp (z₂ * Δ q) + q * Δ q) :
    Δ₀ = 0 ∧ z₁ * c₁₀ + z₂ * c₂₀ = 0 ∧
      Δ₁ = -1 / (2 * z₁ * (z₁ - z₂) * c₁₀) ∧ z₁ * c₁₁ + z₂ * c₂₁ = -1 / 2 :=
  (interface_all_coeffs hz₂ hz₁ hc₁ hc₂ hΔ hpos₁ hpos₂ hcharge hmatch).1

/-- Second-order single-interface perturbation identities: under the single-interface charge-balance
and concentration-matching equations near `0`, `Δ₂` satisfies both the unreduced second-order
charge-balance formula and the simplified interface potential-jump formula, and the second-order
ionic charge sum satisfies `z₁ c₁₂ + z₂ c₂₂ = -(z₁ + z₂) / (24 z₁ (z₁ - z₂) c₁₀)`. -/
theorem interface_second_order_coeffs {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁)
    {c₁ c₂ Δ : ℝ → ℝ} {c₁₀ c₁₁ c₁₂ c₂₀ c₂₁ c₂₂ Δ₀ Δ₁ Δ₂ : ℝ}
    (hc₁ : HasQuadExpansion c₁ c₁₀ c₁₁ c₁₂) (hc₂ : HasQuadExpansion c₂ c₂₀ c₂₁ c₂₂)
    (hΔ : HasQuadExpansion Δ Δ₀ Δ₁ Δ₂)
    (hpos₁ : ∀ᶠ q in 𝓝 0, 0 < c₁ q) (hpos₂ : ∀ᶠ q in 𝓝 0, 0 < c₂ q)
    (hcharge : ∀ᶠ q in 𝓝 0,
      z₁ * c₁ q * Real.exp (z₁ * Δ q) + z₂ * c₂ q * Real.exp (z₂ * Δ q) + q = 0)
    (hmatch : ∀ᶠ q in 𝓝 0,
      ((z₂ - z₁) / z₂) *
          ((1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂))) =
        c₁ q * Real.exp (z₁ * Δ q) + c₂ q * Real.exp (z₂ * Δ q) + q * Δ q) :
    Δ₂ = -(z₁ * c₁₂ + z₂ * c₂₂) / (z₁ * (z₁ - z₂) * c₁₀) +
        (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
        (z₁ ^ 3 * c₁₀ + z₂ ^ 3 * c₂₀) / (8 * (z₁ * (z₁ - z₂) * c₁₀) ^ 3) ∧
      z₁ * c₁₂ + z₂ * c₂₂ = -(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀) ∧
      Δ₂ = (z₁ ^ 2 * c₁₁ + z₂ ^ 2 * c₂₁) / (2 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) -
        (z₁ + z₂) / (12 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2) :=
  (interface_all_coeffs hz₂ hz₁ hc₁ hc₂ hΔ hpos₁ hpos₂ hcharge hmatch).2

/-! ### Governing Interface Matching and Second-Order Potential Jumps at `x = a` and `x = b` -/

/-- Explicit power-product interface concentration-matching equation at `x = a` for any governing
solution `u`. -/
theorem IsGoverningSolution.matching_conc_rpow_a {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    {Q₀ : ℝ} {u : GoverningState} (hu : IsGoverningSolution G B Q₀ u) :
    ((B.z₂ - B.z₁) / B.z₂) *
        ((1 / B.z₁) * (B.z₁ * u.c₁a) ^ (-B.z₂ / (B.z₁ - B.z₂)) *
          (-B.z₂ * u.c₂a) ^ (B.z₁ / (B.z₁ - B.z₂))) =
      u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) +
        u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) + Q₀ * (u.φa - u.φam) := by
  simpa [u.c₁al_def] using hu.matching_conc_a

/-- Explicit power-product interface concentration-matching equation at `x = b` for any governing
solution `u`. -/
theorem IsGoverningSolution.matching_conc_rpow_b {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    {Q₀ : ℝ} {u : GoverningState} (hu : IsGoverningSolution G B Q₀ u) :
    ((B.z₂ - B.z₁) / B.z₂) *
        ((1 / B.z₁) * (B.z₁ * u.c₁b) ^ (-B.z₂ / (B.z₁ - B.z₂)) *
          (-B.z₂ * u.c₂b) ^ (B.z₁ / (B.z₁ - B.z₂))) =
      u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) +
        u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) + Q₀ * (u.φb - u.φbm) := by
  simpa [u.c₁br_def] using hu.matching_conc_b

section GoverningInterfaceSecond

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

/-- Second-order potential jump `u₂.φa - u₂.φam` at `x = a` expressed directly from the interface
charge-balance expansion in terms of `z₁ u₂.c₁a + z₂ u₂.c₂a`, `z₁² u₁.c₁a + z₂² u₁.c₂a`, and
`z₁³ u₀.c₁a + z₂³ u₀.c₂a`. -/
theorem second_potential_jump_charge_eq_a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φa - u₂.φam = -(B.z₁ * u₂.c₁a + B.z₂ * u₂.c₂a) / (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) +
      (B.z₁ ^ 2 * u₁.c₁a + B.z₂ ^ 2 * u₁.c₂a) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
      (B.z₁ ^ 3 * u₀.c₁a + B.z₂ ^ 3 * u₀.c₂a) / (8 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 3) :=
  (interface_second_order_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).1

/-- Second-order potential jump `u₂.φb - u₂.φbm` at `x = b` expressed directly from the interface
charge-balance expansion in terms of `z₁ u₂.c₁b + z₂ u₂.c₂b`, `z₁² u₁.c₁b + z₂² u₁.c₂b`, and
`z₁³ u₀.c₁b + z₂³ u₀.c₂b`. -/
theorem second_potential_jump_charge_eq_b (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φb - u₂.φbm = -(B.z₁ * u₂.c₁b + B.z₂ * u₂.c₂b) / (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) +
      (B.z₁ ^ 2 * u₁.c₁b + B.z₂ ^ 2 * u₁.c₂b) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
      (B.z₁ ^ 3 * u₀.c₁b + B.z₂ ^ 3 * u₀.c₂b) / (8 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 3) :=
  (interface_second_order_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).1

/-- Second-order interface charge-density relation at `x = a`:
`z₁ u₂.c₁a + z₂ u₂.c₂a = -(z₁ + z₂) / (24 z₁ (z₁ - z₂) u₀.c₁a)`. -/
theorem second_charge_balance_a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    B.z₁ * u₂.c₁a + B.z₂ * u₂.c₂a =
      -(B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) :=
  (interface_second_order_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.1

/-- Second-order interface potential jump at `x = a` in terms of zeroth- and first-order
interface concentrations. -/
theorem second_potential_jump_a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φa - u₂.φam =
      (B.z₁ ^ 2 * u₁.c₁a + B.z₂ ^ 2 * u₁.c₂a) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) :=
  (interface_second_order_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.2

/-- Second-order interface charge-density relation at `x = b`:
`z₁ u₂.c₁b + z₂ u₂.c₂b = -(z₁ + z₂) / (24 z₁ (z₁ - z₂) u₀.c₁b)`. -/
theorem second_charge_balance_b (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    B.z₁ * u₂.c₁b + B.z₂ * u₂.c₂b =
      -(B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) :=
  (interface_second_order_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.1

/-- Second-order interface potential jump at `x = b` in terms of zeroth- and first-order
interface concentrations. -/
theorem second_potential_jump_b (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₂.φb - u₂.φbm =
      (B.z₁ ^ 2 * u₁.c₁b + B.z₂ ^ 2 * u₁.c₂b) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
        (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) :=
  (interface_second_order_coeffs hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.2

end GoverningInterfaceSecond

/-! ### Auxiliary Boundary-Layer Quadratic Expansions -/

private lemma interface_layer_jets {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁)
    {c₁ c₂ Δ φ : ℝ → ℝ} {c₁₀ c₁₁ c₁₂ c₂₀ c₂₁ c₂₂ Δ₀ Δ₁ Δ₂ φ₀ φ₁ φ₂ : ℝ}
    (hc₁ : HasQuadExpansion c₁ c₁₀ c₁₁ c₁₂) (hc₂ : HasQuadExpansion c₂ c₂₀ c₂₁ c₂₂)
    (hΔ : HasQuadExpansion Δ Δ₀ Δ₁ Δ₂) (hφ : HasQuadExpansion φ φ₀ φ₁ φ₂)
    (hpos₁ : ∀ᶠ q in 𝓝 0, 0 < c₁ q) (hpos₂ : ∀ᶠ q in 𝓝 0, 0 < c₂ q)
    (hcharge : ∀ᶠ q in 𝓝 0,
      z₁ * c₁ q * Real.exp (z₁ * Δ q) + z₂ * c₂ q * Real.exp (z₂ * Δ q) + q = 0)
    (hmatch : ∀ᶠ q in 𝓝 0,
      ((z₂ - z₁) / z₂) *
          ((1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂))) =
        c₁ q * Real.exp (z₁ * Δ q) + c₂ q * Real.exp (z₂ * Δ q) + q * Δ q) :
    HasQuadExpansion (fun q ↦ (-z₂ * c₂ q) / (z₁ * c₁ q))
        1 (1 / (2 * z₁ * c₁₀))
        ((-12 * z₁ * (z₁ - z₂) * c₁₁ + z₁ + z₂) / (24 * z₁ ^ 2 * (z₁ - z₂) * c₁₀ ^ 2)) ∧
      HasQuadExpansion (fun q ↦ Real.log ((-z₂ * c₂ q) / (z₁ * c₁ q)))
        0 (1 / (2 * z₁ * c₁₀))
        (-(12 * z₁ * (z₁ - z₂) * c₁₁ + 2 * (z₁ - 2 * z₂)) /
          (24 * z₁ ^ 2 * (z₁ - z₂) * c₁₀ ^ 2)) ∧
      HasQuadExpansion (fun q ↦ φ q - (1 / (z₁ - z₂)) * Real.log ((-z₂ * c₂ q) / (z₁ * c₁ q)))
        φ₀ (φ₁ - 1 / (2 * z₁ * (z₁ - z₂) * c₁₀))
        (φ₂ + (12 * z₁ * (z₁ - z₂) * c₁₁ + 2 * (z₁ - 2 * z₂)) /
          (24 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2)) ∧
      HasQuadExpansion
        (fun q ↦ (1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂)))
        c₁₀ (z₂ * (c₁₁ + c₂₁) / (z₂ - z₁))
        (z₂ * (c₁₂ + c₂₂) / (z₂ - z₁) + z₂ / (8 * z₁ * c₁₀ * (z₁ - z₂) ^ 2)) ∧
      HasQuadExpansion
        (fun q ↦ -(1 / z₂) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂)))
        c₂₀ (z₁ * (c₁₁ + c₂₁) / (z₁ - z₂))
        (z₁ * (c₁₂ + c₂₂) / (z₁ - z₂) - z₁ / (8 * z₁ * c₁₀ * (z₁ - z₂) ^ 2)) ∧
      HasQuadExpansion (fun q ↦ Real.exp (z₁ * Δ q) * c₁ q)
        c₁₀ (c₁₁ - 1 / (2 * (z₁ - z₂)))
        (c₁₂ + (z₁ - 8 * z₂) / (24 * z₁ * (z₁ - z₂) ^ 2 * c₁₀)) := by
  have hc₁₀ : 0 < c₁₀ := hc₁.eval_zero ▸ hpos₁.self_of_nhds
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  have hdiff' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (hz₂.trans hz₁).ne
  obtain ⟨⟨hΔ₀, helec0, hΔ₁, helec1⟩, ⟨_, hcharge2, hΔ₂⟩⟩ :=
    interface_all_coeffs hz₂ hz₁ hc₁ hc₂ hΔ hpos₁ hpos₂ hcharge hmatch
  have hc₂₀_eq : c₂₀ = -z₁ * c₁₀ / z₂ := by rw [eq_div_iff hz₂.ne]; linarith
  have hc₂₁_eq : c₂₁ = (-1 / 2 - z₁ * c₁₁) / z₂ := by rw [eq_div_iff hz₂.ne]; linarith
  have hc₂₂_eq : c₂₂ = (-(z₁ + z₂) / (24 * z₁ * (z₁ - z₂) * c₁₀) - z₁ * c₁₂) / z₂ := by
    rw [eq_div_iff hz₂.ne]; linarith
  have hX0_pos : 0 < z₁ * c₁₀ := mul_pos hz₁ hc₁₀
  have hrat : HasQuadExpansion (fun q ↦ (-z₂ * c₂ q) / (z₁ * c₁ q))
      1 (1 / (2 * z₁ * c₁₀))
      ((-12 * z₁ * (z₁ - z₂) * c₁₁ + z₁ + z₂) / (24 * z₁ ^ 2 * (z₁ - z₂) * c₁₀ ^ 2)) := by
    convert (hc₂.const_mul (-z₂)).div (hc₁.const_mul z₁) hX0_pos.ne' using 1
    · rw [hc₂₀_eq]; field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne']
    · rw [hc₂₀_eq, hc₂₁_eq]; field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne']; ring
    · rw [hc₂₀_eq, hc₂₁_eq, hc₂₂_eq]; field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hdiff]; ring
  have hlog : HasQuadExpansion (fun q ↦ Real.log ((-z₂ * c₂ q) / (z₁ * c₁ q)))
      0 (1 / (2 * z₁ * c₁₀))
      (-(12 * z₁ * (z₁ - z₂) * c₁₁ + 2 * (z₁ - 2 * z₂)) /
        (24 * z₁ ^ 2 * (z₁ - z₂) * c₁₀ ^ 2)) := by
    convert hrat.log zero_lt_one using 1
    · simp
    · ring
    · field_simp [hz₁.ne', hc₁₀.ne', hdiff]; ring
  have hφ_layer : HasQuadExpansion
      (fun q ↦ φ q - (1 / (z₁ - z₂)) * Real.log ((-z₂ * c₂ q) / (z₁ * c₁ q)))
      φ₀ (φ₁ - 1 / (2 * z₁ * (z₁ - z₂) * c₁₀))
      (φ₂ + (12 * z₁ * (z₁ - z₂) * c₁₁ + 2 * (z₁ - 2 * z₂)) /
        (24 * (z₁ * (z₁ - z₂) * c₁₀) ^ 2)) := by
    convert hφ.sub (hlog.const_mul (1 / (z₁ - z₂))) using 1
    · ring
    · field_simp [hz₁.ne', hc₁₀.ne', hdiff]
    · field_simp [hz₁.ne', hc₁₀.ne', hdiff]; ring
  set p₁ := -z₂ / (z₁ - z₂)
  set p₂ := z₁ / (z₁ - z₂)
  have hu₁ : HasQuadExpansion (fun q ↦ c₁ q / c₁₀) 1 (c₁₁ / c₁₀) (c₁₂ / c₁₀) := by
    convert hc₁.const_mul c₁₀⁻¹ using 1 <;> simp [div_eq_inv_mul, hc₁₀.ne']
  have hu₂ : HasQuadExpansion (fun q ↦ (-z₂ * c₂ q) / (z₁ * c₁₀))
      1 ((-z₂ * c₂₁) / (z₁ * c₁₀)) ((-z₂ * c₂₂) / (z₁ * c₁₀)) := by
    convert (hc₂.const_mul (-z₂)).const_mul (z₁ * c₁₀)⁻¹ using 1
    · ext q; exact div_eq_inv_mul (-z₂ * c₂ q) (z₁ * c₁₀)
    · rw [hc₂₀_eq]; field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne']
    all_goals exact div_eq_inv_mul _ _
  have hc₁_norm : HasQuadExpansion
      (fun q ↦ c₁₀ * ((c₁ q / c₁₀) ^ p₁ * ((-z₂ * c₂ q) / (z₁ * c₁₀)) ^ p₂))
      c₁₀ (z₂ * (c₁₁ + c₂₁) / (z₂ - z₁))
      (z₂ * (c₁₂ + c₂₂) / (z₂ - z₁) + z₂ / (8 * z₁ * c₁₀ * (z₁ - z₂) ^ 2)) := by
    convert ((hu₁.rpow zero_lt_one p₁).mul (hu₂.rpow zero_lt_one p₂)).const_mul c₁₀ using 1
    · simp
    · simp only [Real.one_rpow, mul_one]; dsimp [p₁, p₂]
      field_simp [hz₁.ne', hc₁₀.ne', hdiff, hdiff']; ring
    · simp only [Real.one_rpow, mul_one]; dsimp [p₁, p₂]; rw [hc₂₁_eq, hc₂₂_eq]
      field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hdiff, hdiff']; ring
  have hc₁_layer : HasQuadExpansion
      (fun q ↦ (1 / z₁) * (z₁ * c₁ q) ^ p₁ * (-z₂ * c₂ q) ^ p₂)
      c₁₀ (z₂ * (c₁₁ + c₂₁) / (z₂ - z₁))
      (z₂ * (c₁₂ + c₂₂) / (z₂ - z₁) + z₂ / (8 * z₁ * c₁₀ * (z₁ - z₂) ^ 2)) := by
    refine hc₁_norm.congr ((hpos₁.and hpos₂).mono fun q ⟨hq1, hq2⟩ ↦ ?_)
    dsimp only
    have hp_sum : p₁ + p₂ = 1 := by dsimp [p₁, p₂]; field_simp [hdiff]; ring
    have hrpow_cancel : (z₁ * c₁₀) ^ p₁ * (z₁ * c₁₀) ^ p₂ = z₁ * c₁₀ := by
      rw [← Real.rpow_add hX0_pos, hp_sum, Real.rpow_one]
    have h1 : z₁ * c₁₀ * (c₁ q / c₁₀) = z₁ * c₁ q := by field_simp [hc₁₀.ne']
    have h2 : z₁ * c₁₀ * ((-z₂ * c₂ q) / (z₁ * c₁₀)) = -z₂ * c₂ q :=
      mul_div_cancel₀ _ hX0_pos.ne'
    calc c₁₀ * ((c₁ q / c₁₀) ^ p₁ * ((-z₂ * c₂ q) / (z₁ * c₁₀)) ^ p₂)
        = (1 / z₁) * ((z₁ * c₁₀) ^ p₁ * (z₁ * c₁₀) ^ p₂) *
            (c₁ q / c₁₀) ^ p₁ * ((-z₂ * c₂ q) / (z₁ * c₁₀)) ^ p₂ := by
          rw [hrpow_cancel]; field_simp [hz₁.ne']
      _ = (1 / z₁) * ((z₁ * c₁₀) ^ p₁ * (c₁ q / c₁₀) ^ p₁) *
            ((z₁ * c₁₀) ^ p₂ * ((-z₂ * c₂ q) / (z₁ * c₁₀)) ^ p₂) := by ring
      _ = (1 / z₁) * (z₁ * c₁ q) ^ p₁ * (-z₂ * c₂ q) ^ p₂ := by
          rw [← Real.mul_rpow hX0_pos.le (div_pos hq1 hc₁₀).le,
            ← Real.mul_rpow hX0_pos.le (div_pos (mul_pos (neg_pos.mpr hz₂) hq2) hX0_pos).le,
            h1, h2]
  have hc₂_layer : HasQuadExpansion
      (fun q ↦ -(1 / z₂) * (z₁ * c₁ q) ^ p₁ * (-z₂ * c₂ q) ^ p₂)
      c₂₀ (z₁ * (c₁₁ + c₂₁) / (z₁ - z₂))
      (z₁ * (c₁₂ + c₂₂) / (z₁ - z₂) - z₁ / (8 * z₁ * c₁₀ * (z₁ - z₂) ^ 2)) := by
    convert hc₁_layer.const_mul (-(z₁ / z₂)) using 1
    · ext q; field_simp [hz₁.ne', hz₂.ne]
    · rw [hc₂₀_eq]; field_simp [hz₂.ne]
    · field_simp [hz₂.ne, hdiff, hdiff']; ring
    · field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hdiff, hdiff']; ring
  have hΔ0 : HasQuadExpansion Δ 0 Δ₁ Δ₂ := hΔ₀ ▸ hΔ
  have hcm_layer : HasQuadExpansion (fun q ↦ Real.exp (z₁ * Δ q) * c₁ q)
      c₁₀ (c₁₁ - 1 / (2 * (z₁ - z₂)))
      (c₁₂ + (z₁ - 8 * z₂) / (24 * z₁ * (z₁ - z₂) ^ 2 * c₁₀)) := by
    convert (hΔ0.const_mul z₁).exp.mul hc₁ using 1
    · simp
    · simp only [mul_zero, Real.exp_zero, one_mul]; rw [hΔ₁]
      field_simp [hz₁.ne', hc₁₀.ne', hdiff]; ring
    · simp only [mul_zero, Real.exp_zero, one_mul]; rw [hΔ₁, hΔ₂, hc₂₁_eq]
      field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hdiff]; ring
  exact ⟨hrat, hlog, hφ_layer, hc₁_layer, hc₂_layer, hcm_layer⟩

section GoverningLayerJets

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

/-- Quadratic expansion of the dimensionless anion-to-cation charge ratio
`(-z₂ c₂^a) / (z₁ c₁^a)` at `x = a` around its electroneutral value `1`. -/
theorem hasQuadExpansion_chargeRatio_a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (-B.z₂ * (u q).c₂a) / (B.z₁ * (u q).c₁a))
      1 (1 / (2 * B.z₁ * u₀.c₁a))
      ((-12 * B.z₁ * (B.z₁ - B.z₂) * u₁.c₁a + B.z₁ + B.z₂) /
        (24 * B.z₁ ^ 2 * (B.z₁ - B.z₂) * u₀.c₁a ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) hu_exp.φa (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).1

/-- Maclaurin-derived quadratic expansion of `ln ((-z₂ c₂^a) / (z₁ c₁^a))` at `x = a`. -/
theorem hasQuadExpansion_log_chargeRatio_a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ Real.log ((-B.z₂ * (u q).c₂a) / (B.z₁ * (u q).c₁a)))
      0 (1 / (2 * B.z₁ * u₀.c₁a))
      (-(12 * B.z₁ * (B.z₁ - B.z₂) * u₁.c₁a + 2 * (B.z₁ - 2 * B.z₂)) /
        (24 * B.z₁ ^ 2 * (B.z₁ - B.z₂) * u₀.c₁a ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) hu_exp.φa (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.1

/-- Quadratic expansion of the left-layer potential `φ^{a,l}` in terms of `u₁.c₁a`. -/
theorem hasQuadExpansion_φal_of_c₁a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φal B.z₁ B.z₂)
      u₀.φa (u₁.φa - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a))
      (u₂.φa + (12 * B.z₁ * (B.z₁ - B.z₂) * u₁.c₁a + 2 * (B.z₁ - 2 * B.z₂)) /
        (24 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) hu_exp.φa (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.2.1.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).φal_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of the right-layer potential `φ^{b,r}` in terms of `u₁.c₁b`. -/
theorem hasQuadExpansion_φbr_of_c₁b (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φbr B.z₁ B.z₂)
      u₀.φb (u₁.φb - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b))
      (u₂.φb + (12 * B.z₁ * (B.z₁ - B.z₂) * u₁.c₁b + 2 * (B.z₁ - 2 * B.z₂)) /
        (24 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) hu_exp.φb (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.2.1.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).φbr_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of the left-layer cation concentration `c₁^{a,l}` at `x = a`. -/
theorem hasQuadExpansion_c₁al (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁al B.z₁ B.z₂)
      u₀.c₁a (B.z₂ * (u₁.c₁a + u₁.c₂a) / (B.z₂ - B.z₁))
      (B.z₂ * (u₂.c₁a + u₂.c₂a) / (B.z₂ - B.z₁) +
        B.z₂ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) hu_exp.φa (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.2.2.1.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).c₁al_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of the right-layer cation concentration `c₁^{b,r}` at `x = b`. -/
theorem hasQuadExpansion_c₁br (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁br B.z₁ B.z₂)
      u₀.c₁b (B.z₂ * (u₁.c₁b + u₁.c₂b) / (B.z₂ - B.z₁))
      (B.z₂ * (u₂.c₁b + u₂.c₂b) / (B.z₂ - B.z₁) +
        B.z₂ / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂) ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) hu_exp.φb (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.2.2.1.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).c₁br_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of the left-layer anion concentration `c₂^{a,l}` at `x = a`. -/
theorem hasQuadExpansion_c₂al (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₂al B.z₁ B.z₂)
      u₀.c₂a (B.z₁ * (u₁.c₁a + u₁.c₂a) / (B.z₁ - B.z₂))
      (B.z₁ * (u₂.c₁a + u₂.c₂a) / (B.z₁ - B.z₂) -
        B.z₁ / (8 * B.z₁ * u₀.c₁a * (B.z₁ - B.z₂) ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) hu_exp.φa (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.2.2.2.1.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).c₂al_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of the right-layer anion concentration `c₂^{b,r}` at `x = b`. -/
theorem hasQuadExpansion_c₂br (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₂br B.z₁ B.z₂)
      u₀.c₂b (B.z₁ * (u₁.c₁b + u₁.c₂b) / (B.z₁ - B.z₂))
      (B.z₁ * (u₂.c₁b + u₂.c₂b) / (B.z₁ - B.z₂) -
        B.z₁ / (8 * B.z₁ * u₀.c₁b * (B.z₁ - B.z₂) ^ 2)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) hu_exp.φb (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.2.2.2.1.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).c₂br_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of the middle-layer cation concentration `c₁^{a,m}` at `x = a`. -/
theorem hasQuadExpansion_c₁am (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁am B.z₁)
      u₀.c₁a (u₁.c₁a - 1 / (2 * (B.z₁ - B.z₂)))
      (u₂.c₁a + (B.z₁ - 8 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁a)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a
    (hu_exp.φa.sub hu_exp.φam) hu_exp.φa (hu_sol.mono fun _ hq ↦ hq.c₁a_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂a_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_a)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_a)).2.2.2.2.2.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).c₁am_def B.z₁).symm)

/-- Quadratic expansion of the middle-layer cation concentration `c₁^{b,m}` at `x = b`. -/
theorem hasQuadExpansion_c₁bm (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁bm B.z₁)
      u₀.c₁b (u₁.c₁b - 1 / (2 * (B.z₁ - B.z₂)))
      (u₂.c₁b + (B.z₁ - 8 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * u₀.c₁b)) :=
  (interface_layer_jets hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b
    (hu_exp.φb.sub hu_exp.φbm) hu_exp.φb (hu_sol.mono fun _ hq ↦ hq.c₁b_pos)
    (hu_sol.mono fun _ hq ↦ hq.c₂b_pos) (hu_sol.mono fun _ hq ↦ hq.charge_balance_b)
    (hu_sol.mono fun _ hq ↦ hq.matching_conc_rpow_b)).2.2.2.2.2.congr
    (Filter.Eventually.of_forall fun q ↦ ((u q).c₁bm_def B.z₁).symm)

end GoverningLayerJets

end Papers.arxiv_2312_16872

end

end
