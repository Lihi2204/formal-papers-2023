module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.ZerothOrder

/-!
# First-Order Perturbation Solution in Small Permanent Charge

Derivation of all twelve first-order boundary-layer and middle-layer matching relations together
with `firstState G B` and all nine primary component formulas in small permanent charge $Q_0$ for
Hamid Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`),
proved under standard Lean axioms.

## Main declarations

* `first_charge_balance_a`, `first_φam_eq`, `first_charge_balance_b`, `first_φbm_eq`,
  `hasQuadExpansion_φal_first`, `first_φal_simplified`, `hasQuadExpansion_c₁al_first`,
  `hasQuadExpansion_c₂al_first`, `hasQuadExpansion_c₁am_first`, `hasQuadExpansion_c₁bm_first`,
  `hasQuadExpansion_φbr_first`, `first_φbr_simplified`, `hasQuadExpansion_c₁br_first`,
  `hasQuadExpansion_c₂br_first`, `deriv_layer_left_zero`, `deriv_layer_right_zero`
* `first_totalFlux_eq`, `first_eq_firstState`, `first_c₁a_eq`, `first_c₂a_eq`, `first_c₁b_eq`,
  `first_c₂b_eq`, `first_φa_eq`, `first_φb_eq`, `first_y_eq`, `first_J₁_eq`, `first_J₂_eq`,
  `exists_smooth_governingSolution_germ_zeroth_first`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):
* Section 3.1 (`\label{lem-1st}`, lines 398–409):
  `first_charge_balance_a`..`deriv_layer_right_zero`.
* Section 3.1 (`\label{prop-first}`, `\eqref{AB-LR}`, lines 412–442): `first_totalFlux_eq`,
  `first_eq_firstState`, `first_c₁a_eq`..`first_J₂_eq`,
  `exists_smooth_governingSolution_germ_zeroth_first`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped Topology

namespace Papers.arxiv_2312_16872

private def InterfaceFirstOrder (z₁ z₂ : ℝ) (c₁ c₂ φ φm : ℝ → ℝ)
    (c₁₀ c₁₁ c₂₀ c₂₁ φ₀ φ₁ φm₁ : ℝ) : Prop :=
  (z₁ * c₁₁ + z₂ * c₂₁ = -1 / 2) ∧ (φm₁ = φ₁ + 1 / (2 * z₁ * (z₁ - z₂) * c₁₀)) ∧
    (∃ a₂, HasQuadExpansion
      (fun q ↦ φ q - (1 / (z₁ - z₂)) * Real.log ((-z₂ * c₂ q) / (z₁ * c₁ q)))
      φ₀ (φ₁ - (c₁₀ * c₂₁ - c₂₀ * c₁₁) / ((z₁ - z₂) * c₁₀ * c₂₀)) a₂) ∧
    (φ₁ - (c₁₀ * c₂₁ - c₂₀ * c₁₁) / ((z₁ - z₂) * c₁₀ * c₂₀) =
      φ₁ - 1 / (2 * z₁ * (z₁ - z₂) * c₁₀)) ∧
    (∃ a₂, HasQuadExpansion
      (fun q ↦ (1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂)))
      c₁₀ (z₂ * (c₁₁ + c₂₁) / (z₂ - z₁)) a₂) ∧
    (∃ a₂, HasQuadExpansion
      (fun q ↦ -(1 / z₂) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂)))
      c₂₀ (z₁ * (c₁₁ + c₂₁) / (z₁ - z₂)) a₂) ∧
    (∃ a₂, HasQuadExpansion (fun q ↦ Real.exp (z₁ * (φ q - φm q)) * c₁ q)
      c₁₀ (c₁₁ - 1 / (2 * (z₁ - z₂))) a₂)

private lemma single_interface_first_order {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁)
    {c₁ c₂ φ φm : ℝ → ℝ} {c₁₀ c₁₁ c₁₂ c₂₀ c₂₁ c₂₂ φ₀ φ₁ φ₂ φm₀ φm₁ φm₂ : ℝ}
    (hc₁ : HasQuadExpansion c₁ c₁₀ c₁₁ c₁₂) (hc₂ : HasQuadExpansion c₂ c₂₀ c₂₁ c₂₂)
    (hφ : HasQuadExpansion φ φ₀ φ₁ φ₂) (hφm : HasQuadExpansion φm φm₀ φm₁ φm₂) (hφm₀ : φm₀ = φ₀)
    (hgov : ∀ᶠ q in 𝓝 0, 0 < c₁ q ∧ 0 < c₂ q ∧
      z₁ * c₁ q * Real.exp (z₁ * (φ q - φm q)) + z₂ * c₂ q * Real.exp (z₂ * (φ q - φm q)) + q = 0 ∧
      ((z₂ - z₁) / z₂) *
          ((1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂))) =
        c₁ q * Real.exp (z₁ * (φ q - φm q)) + c₂ q * Real.exp (z₂ * (φ q - φm q)) +
          q * (φ q - φm q)) :
    InterfaceFirstOrder z₁ z₂ c₁ c₂ φ φm c₁₀ c₁₁ c₂₀ c₂₁ φ₀ φ₁ φm₁ := by
  have hz₁_ne := hz₁.ne'; have hz₂_ne := hz₂.ne
  have hzdiff := (sub_pos.mpr (hz₂.trans hz₁)).ne'; have hzdiff' := (sub_neg.mpr (hz₂.trans hz₁)).ne
  obtain ⟨hc₁₀_pos, hc₂₀_pos, heq1_0, _⟩ := hgov.self_of_nhds
  rw [hc₁.eval_zero] at hc₁₀_pos heq1_0; rw [hc₂.eval_zero] at hc₂₀_pos heq1_0
  rw [hφ.eval_zero, hφm.eval_zero, hφm₀, sub_self, mul_zero, mul_zero, Real.exp_zero,
    mul_one, mul_one, add_zero] at heq1_0
  have helec₀ : -z₂ * c₂₀ = z₁ * c₁₀ := by linarith
  have hc₂₀_eq : c₂₀ = -(z₁ * c₁₀) / z₂ := by rw [← helec₀]; field_simp [hz₂_ne]
  have hX₀_pos : 0 < z₁ * c₁₀ := mul_pos hz₁ hc₁₀_pos
  set Δ : ℝ → ℝ := fun q ↦ φ q - φm q
  have hΔ : HasQuadExpansion Δ 0 (φ₁ - φm₁) (φ₂ - φm₂) := by
    have h := hφ.sub hφm; rwa [hφm₀, sub_self] at h
  obtain ⟨X₁, _, hX⟩ : ∃ X₁ X₂, HasQuadExpansion (fun q ↦ z₁ * c₁ q * Real.exp (z₁ * Δ q))
      (z₁ * c₁₀) X₁ X₂ := by
    have h := (hc₁.const_mul z₁).mul (hΔ.const_mul z₁).exp
    rw [mul_zero, Real.exp_zero, mul_one] at h; exact ⟨_, _, h⟩
  obtain ⟨_, hτ⟩ : ∃ τ₂, HasQuadExpansion (fun q ↦ q / (z₁ * c₁ q * Real.exp (z₁ * Δ q)))
      0 (1 / (z₁ * c₁₀)) τ₂ := by
    have h := HasQuadExpansion.id.div hX hX₀_pos.ne'
    rw [zero_div, show (1 * (z₁ * c₁₀) - 0 * X₁) / (z₁ * c₁₀) ^ 2 = 1 / (z₁ * c₁₀) by
      field_simp [hX₀_pos.ne']; ring] at h; exact ⟨_, h⟩
  have hΔ_eq : Δ =ᶠ[𝓝 0]
      (fun q ↦ interfacePotentialJump z₁ z₂ (q / (z₁ * c₁ q * Real.exp (z₁ * Δ q)))) := by
    filter_upwards [hgov] with q ⟨hc₁q, hc₂q, hcbq, hmcq⟩
    rcases eq_or_ne q 0 with rfl | hq_ne
    · simp [Δ, hφ.eval_zero, hφm.eval_zero, hφm₀, interfacePotentialJump_zero hz₂ hz₁]
    · exact governing_interface_jump_eq hz₂ hz₁ hc₁q hc₂q hq_ne hcbq hmcq
  have hΔ₁ : φ₁ - φm₁ = -(1 / (2 * z₁ * (z₁ - z₂) * c₁₀)) := by
    have h1 := (hΔ.unique ((hτ.comp_contDiffAt
      ((contDiffAt_interfacePotentialJump z₁ z₂).of_le (by norm_num))).congr hΔ_eq.symm)).2.1
    rw [(hasQuadExpansion_interfacePotentialJump hz₂ hz₁).deriv_zero] at h1
    rw [h1]; field_simp [hz₁_ne, hzdiff, hc₁₀_pos.ne']
  have hcb₁ : z₁ * c₁₁ + z₂ * c₂₁ = -1 / 2 := by
    have hsum := (((hc₁.const_mul z₁).mul (hΔ.const_mul z₁).exp).add
      ((hc₂.const_mul z₂).mul (hΔ.const_mul z₂).exp)).add HasQuadExpansion.id
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul, add_zero] at hsum; rw [heq1_0] at hsum
    have hu := ((hsum.congr (hgov.mono fun _ hq ↦ hq.2.2.1)).unique (HasQuadExpansion.const 0)).2.1
    have hcancel : z₁ * c₁₀ * (z₁ * (φ₁ - φm₁)) + z₂ * c₂₀ * (z₂ * (φ₁ - φm₁)) = -1 / 2 := by
      rw [show z₂ * c₂₀ = -z₁ * c₁₀ by linarith, hΔ₁]
      field_simp [hz₁_ne, hzdiff, hc₁₀_pos.ne']; ring
    linarith
  set R : ℝ → ℝ := fun q ↦ (-z₂ * c₂ q) / (z₁ * c₁ q)
  obtain ⟨_, hR⟩ : ∃ R₂, HasQuadExpansion R 1 ((c₁₀ * c₂₁ - c₂₀ * c₁₁) / (c₁₀ * c₂₀)) R₂ := by
    have hd := (hc₂.const_mul (-z₂)).div (hc₁.const_mul z₁) hX₀_pos.ne'
    rw [helec₀, div_self hX₀_pos.ne',
      show (-z₂ * c₂₁ * (z₁ * c₁₀) - z₁ * c₁₀ * (z₁ * c₁₁)) / (z₁ * c₁₀) ^ 2 =
        (c₁₀ * c₂₁ - c₂₀ * c₁₁) / (c₁₀ * c₂₀) by
        rw [hc₂₀_eq]; field_simp [hz₁_ne, hz₂_ne, hc₁₀_pos.ne']; ring] at hd; exact ⟨_, hd⟩
  have hφl_quad : ∃ a₂, HasQuadExpansion (fun q ↦ φ q - (1 / (z₁ - z₂)) * Real.log (R q))
      φ₀ (φ₁ - (c₁₀ * c₂₁ - c₂₀ * c₁₁) / ((z₁ - z₂) * c₁₀ * c₂₀)) a₂ := by
    have hl := hφ.sub ((hR.log zero_lt_one).const_mul (1 / (z₁ - z₂)))
    rw [Real.log_one, mul_zero, sub_zero, div_one,
      show 1 / (z₁ - z₂) * ((c₁₀ * c₂₁ - c₂₀ * c₁₁) / (c₁₀ * c₂₀)) =
        (c₁₀ * c₂₁ - c₂₀ * c₁₁) / ((z₁ - z₂) * c₁₀ * c₂₀) by
        field_simp [hzdiff, hc₁₀_pos.ne', hc₂₀_pos.ne']] at hl; exact ⟨_, hl⟩
  have hφl_simp : φ₁ - (c₁₀ * c₂₁ - c₂₀ * c₁₁) / ((z₁ - z₂) * c₁₀ * c₂₀) =
      φ₁ - 1 / (2 * z₁ * (z₁ - z₂) * c₁₀) := by
    rw [hc₂₀_eq, show c₂₁ = (-1 / 2 - z₁ * c₁₁) / z₂ by rw [eq_div_iff hz₂_ne]; linarith]
    field_simp [hz₁_ne, hz₂_ne, hzdiff, hc₁₀_pos.ne']; ring
  set p := z₁ / (z₁ - z₂)
  obtain ⟨_, hc₁l_quad⟩ : ∃ a₂, HasQuadExpansion
      (fun q ↦ (1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ p)
      c₁₀ (z₂ * (c₁₁ + c₂₁) / (z₂ - z₁)) a₂ := by
    have hRp := hR.rpow zero_lt_one p; rw [Real.one_rpow, Real.one_rpow, mul_one] at hRp
    have hprod := hc₁.mul hRp
    rw [mul_one, show c₁₀ * (p * ((c₁₀ * c₂₁ - c₂₀ * c₁₁) / (c₁₀ * c₂₀))) + c₁₁ * 1 =
      z₂ * (c₁₁ + c₂₁) / (z₂ - z₁) by
      dsimp [p]; rw [hc₂₀_eq]; field_simp [hz₁_ne, hz₂_ne, hzdiff, hzdiff', hc₁₀_pos.ne']; ring]
      at hprod
    refine ⟨_, hprod.congr ?_⟩
    filter_upwards [hgov] with q ⟨hc₁q, hc₂q, _, _⟩
    have hXq : 0 < z₁ * c₁ q := mul_pos hz₁ hc₁q
    dsimp only [R]; rw [Real.div_rpow (mul_pos (neg_pos.mpr hz₂) hc₂q).le hXq.le p]
    have hX_split : z₁ * c₁ q = (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (z₁ * c₁ q) ^ p := by
      rw [← Real.rpow_add hXq, show -z₂ / (z₁ - z₂) + p = 1 by
        dsimp [p]; field_simp [hzdiff]; ring, Real.rpow_one]
    conv_lhs => arg 1; rw [show c₁ q = (z₁ * c₁ q) / z₁ by field_simp [hz₁_ne], hX_split]
    field_simp [hz₁_ne, (Real.rpow_pos_of_pos hXq p).ne']
  have hc₂l_quad : ∃ a₂, HasQuadExpansion
      (fun q ↦ -(1 / z₂) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ p)
      c₂₀ (z₁ * (c₁₁ + c₂₁) / (z₁ - z₂)) a₂ := by
    have hm := hc₁l_quad.const_mul (-(z₁ / z₂))
    rw [show -(z₁ / z₂) * c₁₀ = c₂₀ by rw [hc₂₀_eq]; ring,
      show -(z₁ / z₂) * (z₂ * (c₁₁ + c₂₁) / (z₂ - z₁)) = z₁ * (c₁₁ + c₂₁) / (z₁ - z₂) by
        field_simp [hz₂_ne, hzdiff, hzdiff']; ring] at hm
    exact ⟨_, hm.congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; field_simp [hz₁_ne, hz₂_ne])⟩
  have hc₁m_quad : ∃ a₂, HasQuadExpansion (fun q ↦ Real.exp (z₁ * Δ q) * c₁ q)
      c₁₀ (c₁₁ - 1 / (2 * (z₁ - z₂))) a₂ := by
    have hm := (hΔ.const_mul z₁).exp.mul hc₁; simp only [mul_zero, Real.exp_zero, one_mul] at hm
    rw [hΔ₁, show c₁₁ + z₁ * -(1 / (2 * z₁ * (z₁ - z₂) * c₁₀)) * c₁₀ =
      c₁₁ - 1 / (2 * (z₁ - z₂)) by field_simp [hz₁_ne, hzdiff, hc₁₀_pos.ne']; ring] at hm
    exact ⟨_, hm⟩
  exact ⟨hcb₁, by linarith, hφl_quad, hφl_simp, ⟨_, hc₁l_quad⟩, hc₂l_quad, hc₁m_quad⟩

/-! ### First-Order Boundary-Layer and Middle-Layer Relations -/

section FirstOrderIntermediate

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

private lemma interface_a_bundle (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    InterfaceFirstOrder B.z₁ B.z₂ (fun q ↦ (u q).c₁a) (fun q ↦ (u q).c₂a) (fun q ↦ (u q).φa)
      (fun q ↦ (u q).φam) u₀.c₁a u₁.c₁a u₀.c₂a u₁.c₂a u₀.φa u₁.φa u₁.φam :=
  single_interface_first_order hB.z₂_neg hB.z₁_pos hu_exp.c₁a hu_exp.c₂a hu_exp.φa hu_exp.φam
    (zeroth_φm_eq_φ hB hu_sol hu_exp).1 (hu_sol.mono fun q hq ↦ ⟨hq.c₁a_pos, hq.c₂a_pos,
      hq.charge_balance_a, by have hm := hq.matching_conc_a; rwa [(u q).c₁al_def] at hm⟩)

private lemma interface_b_bundle (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    InterfaceFirstOrder B.z₁ B.z₂ (fun q ↦ (u q).c₁b) (fun q ↦ (u q).c₂b) (fun q ↦ (u q).φb)
      (fun q ↦ (u q).φbm) u₀.c₁b u₁.c₁b u₀.c₂b u₁.c₂b u₀.φb u₁.φb u₁.φbm :=
  single_interface_first_order hB.z₂_neg hB.z₁_pos hu_exp.c₁b hu_exp.c₂b hu_exp.φb hu_exp.φbm
    (zeroth_φm_eq_φ hB hu_sol hu_exp).2 (hu_sol.mono fun q hq ↦ ⟨hq.c₁b_pos, hq.c₂b_pos,
      hq.charge_balance_b, by have hm := hq.matching_conc_b; rwa [(u q).c₁br_def] at hm⟩)

/-- First-order charge-balance relation `z₁ c₁₁^a + z₂ c₂₁^a = -1 / 2` at `x = a`. -/
theorem first_charge_balance_a (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) : B.z₁ * u₁.c₁a + B.z₂ * u₁.c₂a = -1 / 2 :=
  (interface_a_bundle hB hu_sol hu_exp).1

/-- First-order middle-layer electric potential relation at `x = a`. -/
theorem first_φam_eq (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φam = u₁.φa + 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) :=
  (interface_a_bundle hB hu_sol hu_exp).2.1

/-- First-order charge-balance relation `z₁ c₁₁^b + z₂ c₂₁^b = -1 / 2` at `x = b`. -/
theorem first_charge_balance_b (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) : B.z₁ * u₁.c₁b + B.z₂ * u₁.c₂b = -1 / 2 :=
  (interface_b_bundle hB hu_sol hu_exp).1

/-- First-order middle-layer electric potential relation at `x = b`. -/
theorem first_φbm_eq (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φbm = u₁.φb + 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) :=
  (interface_b_bundle hB hu_sol hu_exp).2.1

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).φal B.z₁ B.z₂` up to first-order coefficient. -/
theorem hasQuadExpansion_φal_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).φal B.z₁ B.z₂) u₀.φa
      (u₁.φa - (u₀.c₁a * u₁.c₂a - u₀.c₂a * u₁.c₁a) / ((B.z₁ - B.z₂) * u₀.c₁a * u₀.c₂a)) a₂ :=
  ((interface_a_bundle hB hu_sol hu_exp).2.2.1).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).φal_def B.z₁ B.z₂).symm)

/-- Simplified form of `φ₁^{a,l}` eliminating `c₂₀^a`, `c₁₁^a`, and `c₂₁^a`. -/
theorem first_φal_simplified (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φa - (u₀.c₁a * u₁.c₂a - u₀.c₂a * u₁.c₁a) / ((B.z₁ - B.z₂) * u₀.c₁a * u₀.c₂a) =
      u₁.φa - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) :=
  (interface_a_bundle hB hu_sol hu_exp).2.2.2.1

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).c₁al B.z₁ B.z₂` up to first-order coefficient. -/
theorem hasQuadExpansion_c₁al_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).c₁al B.z₁ B.z₂) u₀.c₁a
      (B.z₂ * (u₁.c₁a + u₁.c₂a) / (B.z₂ - B.z₁)) a₂ :=
  ((interface_a_bundle hB hu_sol hu_exp).2.2.2.2.1).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).c₁al_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).c₂al B.z₁ B.z₂` up to first-order coefficient. -/
theorem hasQuadExpansion_c₂al_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).c₂al B.z₁ B.z₂) u₀.c₂a
      (B.z₁ * (u₁.c₁a + u₁.c₂a) / (B.z₁ - B.z₂)) a₂ :=
  ((interface_a_bundle hB hu_sol hu_exp).2.2.2.2.2.1).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).c₂al_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).c₁am B.z₁` at `x = a⁺` up to first-order coefficient. -/
theorem hasQuadExpansion_c₁am_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).c₁am B.z₁) u₀.c₁a
      (u₁.c₁a - 1 / (2 * (B.z₁ - B.z₂))) a₂ :=
  ((interface_a_bundle hB hu_sol hu_exp).2.2.2.2.2.2).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).c₁am_def B.z₁).symm)

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).c₁bm B.z₁` at `x = b⁻` up to first-order coefficient. -/
theorem hasQuadExpansion_c₁bm_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).c₁bm B.z₁) u₀.c₁b
      (u₁.c₁b - 1 / (2 * (B.z₁ - B.z₂))) a₂ :=
  ((interface_b_bundle hB hu_sol hu_exp).2.2.2.2.2.2).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).c₁bm_def B.z₁).symm)

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).φbr B.z₁ B.z₂` up to first-order coefficient. -/
theorem hasQuadExpansion_φbr_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).φbr B.z₁ B.z₂) u₀.φb
      (u₁.φb - (u₀.c₁b * u₁.c₂b - u₀.c₂b * u₁.c₁b) / ((B.z₁ - B.z₂) * u₀.c₁b * u₀.c₂b)) a₂ :=
  ((interface_b_bundle hB hu_sol hu_exp).2.2.1).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).φbr_def B.z₁ B.z₂).symm)

/-- Simplified form of `φ₁^{b,r}` eliminating `c₂₀^b`, `c₁₁^b`, and `c₂₁^b`. -/
theorem first_φbr_simplified (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φb - (u₀.c₁b * u₁.c₂b - u₀.c₂b * u₁.c₁b) / ((B.z₁ - B.z₂) * u₀.c₁b * u₀.c₂b) =
      u₁.φb - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) :=
  (interface_b_bundle hB hu_sol hu_exp).2.2.2.1

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).c₁br B.z₁ B.z₂` up to first-order coefficient. -/
theorem hasQuadExpansion_c₁br_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).c₁br B.z₁ B.z₂) u₀.c₁b
      (B.z₂ * (u₁.c₁b + u₁.c₂b) / (B.z₂ - B.z₁)) a₂ :=
  ((interface_b_bundle hB hu_sol hu_exp).2.2.2.2.1).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).c₁br_def B.z₁ B.z₂).symm)

/-- Quadratic expansion of `Q₀ ↦ (u Q₀).c₂br B.z₁ B.z₂` up to first-order coefficient. -/
theorem hasQuadExpansion_c₂br_first (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    ∃ a₂ : ℝ, HasQuadExpansion (fun q ↦ (u q).c₂br B.z₁ B.z₂) u₀.c₂b
      (B.z₁ * (u₁.c₁b + u₁.c₂b) / (B.z₁ - B.z₂)) a₂ :=
  ((interface_b_bundle hB hu_sol hu_exp).2.2.2.2.2.1).imp fun _ h ↦
    h.congr (.of_forall fun q ↦ ((u q).c₂br_def B.z₁ B.z₂).symm)

/-- First-order `Q₀`-derivatives at `0` of `φ^{a,l}`, `c₁^{a,l}`, `c₂^{a,l}`, and `c₁^{a,m}`. -/
theorem deriv_layer_left_zero (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    deriv (fun q ↦ (u q).φal B.z₁ B.z₂) 0 =
        u₁.φa - (u₀.c₁a * u₁.c₂a - u₀.c₂a * u₁.c₁a) / ((B.z₁ - B.z₂) * u₀.c₁a * u₀.c₂a) ∧
      deriv (fun q ↦ (u q).c₁al B.z₁ B.z₂) 0 = B.z₂ * (u₁.c₁a + u₁.c₂a) / (B.z₂ - B.z₁) ∧
      deriv (fun q ↦ (u q).c₂al B.z₁ B.z₂) 0 = B.z₁ * (u₁.c₁a + u₁.c₂a) / (B.z₁ - B.z₂) ∧
      deriv (fun q ↦ (u q).c₁am B.z₁) 0 = u₁.c₁a - 1 / (2 * (B.z₁ - B.z₂)) :=
  ⟨(hasQuadExpansion_φal_first hB hu_sol hu_exp).choose_spec.deriv_zero,
    (hasQuadExpansion_c₁al_first hB hu_sol hu_exp).choose_spec.deriv_zero,
    (hasQuadExpansion_c₂al_first hB hu_sol hu_exp).choose_spec.deriv_zero,
    (hasQuadExpansion_c₁am_first hB hu_sol hu_exp).choose_spec.deriv_zero⟩

/-- First-order `Q₀`-derivatives at `0` of `φ^{b,r}`, `c₁^{b,r}`, `c₂^{b,r}`, and `c₁^{b,m}`. -/
theorem deriv_layer_right_zero (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    deriv (fun q ↦ (u q).φbr B.z₁ B.z₂) 0 =
        u₁.φb - (u₀.c₁b * u₁.c₂b - u₀.c₂b * u₁.c₁b) / ((B.z₁ - B.z₂) * u₀.c₁b * u₀.c₂b) ∧
      deriv (fun q ↦ (u q).c₁br B.z₁ B.z₂) 0 = B.z₂ * (u₁.c₁b + u₁.c₂b) / (B.z₂ - B.z₁) ∧
      deriv (fun q ↦ (u q).c₂br B.z₁ B.z₂) 0 = B.z₁ * (u₁.c₁b + u₁.c₂b) / (B.z₁ - B.z₂) ∧
      deriv (fun q ↦ (u q).c₁bm B.z₁) 0 = u₁.c₁b - 1 / (2 * (B.z₁ - B.z₂)) :=
  ⟨(hasQuadExpansion_φbr_first hB hu_sol hu_exp).choose_spec.deriv_zero,
    (hasQuadExpansion_c₁br_first hB hu_sol hu_exp).choose_spec.deriv_zero,
    (hasQuadExpansion_c₂br_first hB hu_sol hu_exp).choose_spec.deriv_zero,
    (hasQuadExpansion_c₁bm_first hB hu_sol hu_exp).choose_spec.deriv_zero⟩

end FirstOrderIntermediate

/-! ### Closed-Form First-Order Perturbation Solution -/

section FirstOrderSolution

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

/-- First-order total species flux identity `J₁₁ + J₂₁ = (φ₀^b - φ₀^a) / H(1)`. -/
theorem first_totalFlux_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    totalFluxCoeff u₁.J₁ u₁.J₂ =
      ((zerothState G B).φb - (zerothState G B).φa) / G.cumInvArea 1 := by
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  have hlhs := (hu_exp.J₁.add hu_exp.J₂).const_mul (G.cumInvArea 1)
  have hrhs := (HasQuadExpansion.const (((B.z₂ - B.z₁) / B.z₂) * (B.c₁L - B.c₁R))).sub
    (HasQuadExpansion.id.mul (hu_exp.φa.sub hu_exp.φb))
  have hlin := ((hlhs.congr (hu_sol.mono fun _ hq ↦ hq.totalFlux_global_eq hG hB)).unique hrhs).2.1
  rw [totalFluxCoeff_apply, ← hu₀_eq, eq_div_iff (G.cumInvArea_one_pos hG).ne']; linarith

private lemma solve_interface_conc {z₁ z₂ c₁ c₂ S : ℝ} (hzdiff : z₁ - z₂ ≠ 0)
    (hzdiff' : z₂ - z₁ ≠ 0) (hsum : c₁ + c₂ = -S) (hcb : z₁ * c₁ + z₂ * c₂ = -1 / 2) :
    c₁ = z₂ * S / (z₁ - z₂) - 1 / (2 * (z₁ - z₂)) ∧
      c₂ = z₁ * S / (z₂ - z₁) - 1 / (2 * (z₂ - z₁)) :=
  ⟨by rw [show c₂ = -S - c₁ by linarith] at hcb; field_simp [hzdiff]; linarith,
   by rw [show c₁ = -S - c₂ by linarith] at hcb; field_simp [hzdiff']; linarith⟩

private lemma first_concentrations_core (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₁a = (firstState G B).c₁a ∧ u₁.c₂a = (firstState G B).c₂a ∧
      u₁.c₁b = (firstState G B).c₁b ∧ u₁.c₂b = (firstState G B).c₂b := by
  have hz₂ := hB.z₂_neg.ne; have hzdiff := (B.z₁_sub_z₂_pos hB).ne'
  have hzdiff' := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  have hH1 := (G.cumInvArea_one_pos hG).ne'
  have hT₁ := first_totalFlux_eq hG hB hu_sol hu_exp; rw [totalFluxCoeff_apply] at hT₁
  obtain ⟨_, hc₁al_q⟩ := hasQuadExpansion_c₁al_first hB hu_sol hu_exp
  have hL_lin := (((hu_exp.J₁.add hu_exp.J₂).congr
    (hu_sol.mono fun _ hq ↦ hq.totalFlux_eq_left hG hB)).unique
      (((HasQuadExpansion.const B.c₁L).sub hc₁al_q).const_mul
        ((B.z₂ - B.z₁) / (B.z₂ * G.cumInvArea G.a)))).2.1
  rw [hT₁] at hL_lin
  have hsum_a : u₁.c₁a + u₁.c₂a = -(G.alpha * ((zerothState G B).φb - (zerothState G B).φa)) := by
    rw [G.alpha_def]; field_simp [hz₂, hzdiff', (G.cumInvArea_a_pos hG).ne', hH1] at hL_lin ⊢
    exact mul_left_cancel₀ hz₂ (by linarith)
  obtain ⟨_, hc₁br_q⟩ := hasQuadExpansion_c₁br_first hB hu_sol hu_exp
  have hR_lin := (((hu_exp.J₁.add hu_exp.J₂).congr
    (hu_sol.mono fun _ hq ↦ hq.totalFlux_eq_right hG hB)).unique
      ((hc₁br_q.sub (HasQuadExpansion.const B.c₁R)).const_mul
        ((B.z₂ - B.z₁) / (B.z₂ * (G.cumInvArea 1 - G.cumInvArea G.b))))).2.1
  rw [hT₁, ← G.one_sub_beta_mul_cumInvArea_one hG] at hR_lin
  have hsum_b : u₁.c₁b + u₁.c₂b =
      -((1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb)) := by
    field_simp [hz₂, hzdiff', (G.one_sub_beta_pos hG).ne', hH1] at hR_lin
    exact mul_left_cancel₀ hz₂ (by linarith)
  obtain ⟨hc₁a, hc₂a⟩ := solve_interface_conc hzdiff hzdiff' hsum_a
    (first_charge_balance_a hB hu_sol hu_exp)
  obtain ⟨hc₁b, hc₂b⟩ := solve_interface_conc hzdiff hzdiff' hsum_b
    (first_charge_balance_b hB hu_sol hu_exp)
  simp only [firstState_c₁a, firstState_c₂a, firstState_c₁b, firstState_c₂b, ← mul_assoc] at *
  exact ⟨hc₁a, hc₂a, hc₁b, hc₂b⟩

private lemma first_transit_relation (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    B.z₁ * B.z₂ * ((u₀.J₁ + u₀.J₂) * u₁.y + (u₁.J₁ + u₁.J₂) * u₀.y) =
      (u₁.c₁b - 1 / (2 * (B.z₁ - B.z₂))) / u₀.c₁b -
        (u₁.c₁a - 1 / (2 * (B.z₁ - B.z₂))) / u₀.c₁a +
        (u₀.J₁ / (B.z₁ * (u₀.J₁ + u₀.J₂))) * (1 / u₀.c₁b - 1 / u₀.c₁a) := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  have hz₁ := hB.z₁_pos.ne'; have hT₀_ne := hu₀.totalFlux_ne_zero
  have hc₁a_ne := hu₀.c₁a_pos.ne'; have hc₁b_ne := hu₀.c₁b_pos.ne'
  obtain ⟨_, hc₁am_q⟩ := hasQuadExpansion_c₁am_first hB hu_sol hu_exp
  obtain ⟨_, hc₁bm_q⟩ := hasQuadExpansion_c₁bm_first hB hu_sol hu_exp
  have hE₀ : Real.exp (B.z₁ * B.z₂ * ((u₀.J₁ + u₀.J₂) * u₀.y)) = u₀.c₁b / u₀.c₁a := by
    have hm := hu₀.c₁bm_eq
    rw [show u₀.c₁bm B.z₁ = u₀.c₁b by rw [hu₀_eq, zerothState_c₁bm],
      show u₀.c₁am B.z₁ = u₀.c₁a by rw [hu₀_eq, zerothState_c₁am],
      zero_mul, zero_div, zero_mul, sub_zero, mul_assoc (B.z₁ * B.z₂)] at hm
    rwa [eq_div_iff hc₁a_ne, eq_comm]
  have hexp_q := (((hu_exp.J₁.add hu_exp.J₂).mul hu_exp.y).const_mul (B.z₁ * B.z₂)).exp
  have hquot_q := (HasQuadExpansion.id.mul hu_exp.J₁).div
    ((hu_exp.J₁.add hu_exp.J₂).const_mul B.z₁) (mul_ne_zero hz₁ hT₀_ne)
  have hrhs := (hexp_q.mul hc₁am_q).sub (hquot_q.mul ((HasQuadExpansion.const 1).sub hexp_q))
  have hlin := ((hc₁bm_q.congr (hu_sol.mono fun _ hq ↦ by
    simpa only [mul_assoc] using hq.c₁bm_eq)).unique hrhs).2.1
  simp only [zero_mul, zero_div, sub_zero] at hlin
  rw [hE₀, show (0 + 1 * u₀.J₁) * (B.z₁ * (u₀.J₁ + u₀.J₂)) / (B.z₁ * (u₀.J₁ + u₀.J₂)) ^ 2 =
    u₀.J₁ / (B.z₁ * (u₀.J₁ + u₀.J₂)) by field_simp [hz₁, hT₀_ne]; ring] at hlin
  field_simp [hc₁a_ne, hc₁b_ne] at hlin ⊢; linarith

private lemma first_y_core (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) : u₁.y = (firstState G B).y := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hLR := hu₀.L_ne_R_zero hG hB; have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  obtain ⟨hc₁a1, _, hc₁b1, _⟩ := first_concentrations_core hG hB hu_sol hu_exp
  have htr := first_transit_relation hG hB hu_sol hu_exp
  rw [hu₀_eq, hc₁a1, hc₁b1, firstState_c₁a, firstState_c₁b,
    ← totalFluxCoeff_apply (zerothState G B).J₁ (zerothState G B).J₂,
    ← totalFluxCoeff_apply u₁.J₁ u₁.J₂, first_totalFlux_eq hG hB hu_sol hu_exp] at htr
  have hz₁ := hB.z₁_pos.ne'; have hz₂ := hB.z₂_neg.ne
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'; have hH1 := (G.cumInvArea_one_pos hG).ne'
  set T₀ := totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ with hT₀_def
  have hT₀_ne : T₀ ≠ 0 := by
    rw [hT₀_def, totalFluxCoeff_apply, ← hu₀_eq]; exact hu₀.totalFlux_ne_zero
  have hcLR_ne : B.c₁L - B.c₁R ≠ 0 := by
    rw [B.c₁L_def, B.c₁R_def, ← sub_div]; exact div_ne_zero (sub_ne_zero.mpr hLR) hz₁
  have h_id : u₁.y =
      (B.z₁ * B.z₂ * (T₀ * u₁.y + (((zerothState G B).φb - (zerothState G B).φa) /
          G.cumInvArea 1) * (zerothState G B).y)) / (B.z₁ * B.z₂ * T₀) +
        (-((((zerothState G B).φb - (zerothState G B).φa) / G.cumInvArea 1) *
          (zerothState G B).y) / T₀) := by field_simp [hz₁, hz₂, hT₀_ne]; ring
  have hc₁a_ne := (zerothState_c₁a_pos hG hB).ne'; have hc₁b_ne := (zerothState_c₁b_pos hG hB).ne'
  have hconv := zerothState_convex_c₁ G hB
  have hlog_ab := log_zerothState_c₁a_sub_log_zerothState_c₁b hG hB
  rw [h_id, htr, firstState_y, ← hT₀_def, add_sub_right_comm]
  set c₁a := (zerothState G B).c₁a; set c₁b := (zerothState G B).c₁b
  refine congrArg₂ (· + ·) ?_ ?_
  · have hJ₂ : (zerothState G B).J₂ = T₀ - (zerothState G B).J₁ := by
      rw [hT₀_def, totalFluxCoeff_apply]; ring
    rw [← hconv, hJ₂]; field_simp [hz₁, hz₂, hzdiff, hT₀_ne, hc₁a_ne, hc₁b_ne]; ring
  · rw [zerothState_y, Real.log_div (zerothScaleA_pos hG hB).ne' (zerothScaleB_pos hG hB).ne',
      ← hlog_ab, show B.L - B.R = B.z₁ * (B.c₁L - B.c₁R) by
        rw [B.c₁L_def, B.c₁R_def]; field_simp [hz₁]]
    field_simp [hz₁, hzdiff, hH1, hT₀_ne, hcLR_ne]; ring

private lemma first_potentials_and_fluxes (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φa = (firstState G B).φa ∧ u₁.φb = (firstState G B).φb ∧
      u₁.J₁ = (firstState G B).J₁ ∧ u₁.J₂ = (firstState G B).J₂ := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hLR := hu₀.L_ne_R_zero hG hB; have hLR_sub : B.L - B.R ≠ 0 := sub_ne_zero.mpr hLR
  have hlogLR_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  obtain ⟨hc₁a1, hc₂a1, hc₁b1, hc₂b1⟩ := first_concentrations_core hG hB hu_sol hu_exp
  have hT₁_tot := first_totalFlux_eq hG hB hu_sol hu_exp; rw [totalFluxCoeff_apply] at hT₁_tot
  have hz₁ := hB.z₁_pos.ne'; have hz₂ := hB.z₂_neg.ne; have hzdiff := (B.z₁_sub_z₂_pos hB).ne'
  have hzdiff' := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  have hH1 := (G.cumInvArea_one_pos hG).ne'
  have hCa_pos := zerothScaleA_pos hG hB; have hCb_pos := zerothScaleB_pos hG hB
  have hc₁a_ne := (zerothState_c₁a_pos hG hB).ne'; have hc₁b_ne := (zerothState_c₁b_pos hG hB).ne'
  have hV_φa := zerothState_V_sub_φa hG hB hLR
  have hφb_lam := zerothState_φb_eq_mul_paramLambda hG hB
  have hKy := zerothState_neg_z₁_z₂_totalFlux_mul_y hG hB hLR; rw [totalFluxCoeff_apply] at hKy
  have hI₀_K₀ := currentCoeff_zerothState_eq_mul_paramLambda hG hB hLR
  rw [currentCoeff_apply, totalFluxCoeff_apply] at hI₀_K₀
  have hφam1 := first_φam_eq hB hu_sol hu_exp; rw [hu₀_eq] at hφam1
  have hφbm1 := first_φbm_eq hB hu_sol hu_exp; rw [hu₀_eq] at hφbm1
  have htr := first_transit_relation hG hB hu_sol hu_exp; rw [hu₀_eq] at htr
  have hJ₁_ratio := zerothState_J₁_div_totalFlux hG hB hLR; rw [totalFluxCoeff_apply] at hJ₁_ratio
  have hIq := (hu_exp.J₁.const_mul B.z₁).add (hu_exp.J₂.const_mul B.z₂)
  have hKq := (hu_exp.J₁.add hu_exp.J₂).const_mul (-B.z₁ * B.z₂)
  obtain ⟨_, hc₁al_q⟩ := hasQuadExpansion_c₁al_first hB hu_sol hu_exp
  obtain ⟨_, hφal_q⟩ := hasQuadExpansion_φal_first hB hu_sol hu_exp
  rw [first_φal_simplified hB hu_sol hu_exp] at hφal_q
  obtain ⟨_, hc₁br_q⟩ := hasQuadExpansion_c₁br_first hB hu_sol hu_exp
  obtain ⟨_, hφbr_q⟩ := hasQuadExpansion_φbr_first hB hu_sol hu_exp
  rw [first_φbr_simplified hB hu_sol hu_exp] at hφbr_q
  have hcurL := (((((HasQuadExpansion.const (Real.log B.c₁L)).sub
    (hc₁al_q.log hu₀.c₁a_pos)).mul hIq).congr
      (hu_sol.mono fun _ hq ↦ hq.current_left_eq hG hB)).unique
        (hKq.mul ((HasQuadExpansion.const B.V).sub hφal_q))).2.1
  have hcurR := (((((hc₁br_q.log hu₀.c₁b_pos).sub
    (HasQuadExpansion.const (Real.log B.c₁R))).mul hIq).congr
      (hu_sol.mono fun _ hq ↦ hq.current_right_eq hG hB)).unique (hKq.mul hφbr_q)).2.1
  have hφbm_lin := ((hu_exp.φbm.congr (hu_sol.mono fun _ hq ↦ hq.φbm_eq)).unique
    (hu_exp.φam.sub (hIq.mul hu_exp.y))).2.1
  rw [hu₀_eq] at hcurL hcurR hφbm_lin
  set c₁a := (zerothState G B).c₁a with hc₁a_def; set c₁b := (zerothState G B).c₁b with hc₁b_def
  set T₀ := (zerothState G B).J₁ + (zerothState G B).J₂ with hT₀_def
  set T₁ := u₁.J₁ + u₁.J₂ with hT₁_def
  set I₀ := B.z₁ * (zerothState G B).J₁ + B.z₂ * (zerothState G B).J₂
  set I₁ := B.z₁ * u₁.J₁ + B.z₂ * u₁.J₂ with hI₁_def
  set K₀ := -B.z₁ * B.z₂ * T₀ with hK₀_def
  set c₁al₁ := B.z₂ * (u₁.c₁a + u₁.c₂a) / (B.z₂ - B.z₁) with hc₁al₁_def
  set c₁br₁ := B.z₂ * (u₁.c₁b + u₁.c₂b) / (B.z₂ - B.z₁) with hc₁br₁_def
  set φal₁ := u₁.φa - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * c₁a) with hφal₁_def
  set φbr₁ := u₁.φb - 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * c₁b) with hφbr₁_def
  set S := ((-B.z₁ * B.z₂ * T₁) * paramLambda B - I₁) / K₀ with hS_def
  have hK₀_eq : K₀ = (B.z₁ - B.z₂) * (B.L - B.R) / G.cumInvArea 1 := by
    have hT₀ := totalFluxCoeff_zerothState hG hB hLR; rw [totalFluxCoeff_apply, ← hT₀_def] at hT₀
    rw [hK₀_def, hT₀]; field_simp [hz₁, hz₂, hH1]; ring
  have hK₀_ne : K₀ ≠ 0 := hK₀_eq ▸ div_ne_zero (mul_ne_zero hzdiff hLR_sub) hH1
  have hc₁al₁_val : c₁al₁ = B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) /
      (B.z₁ - B.z₂) := by
    rw [hc₁al₁_def, hc₁a1, hc₂a1, firstState_c₁a, firstState_c₂a]
    field_simp [hzdiff, hzdiff']; ring
  have hc₁br₁_val : c₁br₁ = B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) /
      (B.z₁ - B.z₂) := by
    rw [hc₁br₁_def, hc₁b1, hc₂b1, firstState_c₁b, firstState_c₂b]
    field_simp [hzdiff, hzdiff']; ring
  have hSL : (Real.log B.c₁L - Real.log c₁a) * S = φal₁ - (c₁al₁ / c₁a) * paramLambda B := by
    rw [hI₀_K₀, hV_φa] at hcurL; rw [hS_def]; field_simp [hK₀_ne, hc₁a_ne] at hcurL ⊢; linarith
  have hSR : (Real.log c₁b - Real.log B.c₁R) * S = -φbr₁ + (c₁br₁ / c₁b) * paramLambda B := by
    rw [hI₀_K₀, hφb_lam] at hcurR; rw [hS_def]; field_simp [hK₀_ne, hc₁b_ne] at hcurR ⊢; linarith
  have hSM : (Real.log c₁a - Real.log c₁b) * S = -(u₁.φam - u₁.φbm) -
      B.z₁ * B.z₂ * (T₀ * u₁.y + T₁ * (zerothState G B).y) * paramLambda B := by
    rw [← hKy, hS_def, show (K₀ * (zerothState G B).y) *
        (((-B.z₁ * B.z₂ * T₁) * paramLambda B - I₁) / K₀) =
        (-B.z₁ * B.z₂ * T₁) * (zerothState G B).y * paramLambda B - I₁ * (zerothState G B).y by
        field_simp [hK₀_ne],
      show I₁ * (zerothState G B).y = (u₁.φam - u₁.φbm) - K₀ * paramLambda B * u₁.y by
        rw [← hI₀_K₀]; linarith [hφbm_lin], hK₀_def]; ring
  have hStot : (Real.log B.c₁L - Real.log B.c₁R) * S = (φal₁ - u₁.φam) + (u₁.φbm - φbr₁) -
      (c₁al₁ / c₁a - c₁br₁ / c₁b +
        B.z₁ * B.z₂ * (T₀ * u₁.y + T₁ * (zerothState G B).y)) * paramLambda B := by
    linarith [hSL, hSM, hSR]
  have hjump_sum : (φal₁ - u₁.φam) + (u₁.φbm - φbr₁) =
      (c₁a - c₁b) / (B.z₁ * (B.z₁ - B.z₂) * c₁a * c₁b) := by
    rw [hφal₁_def, hφbr₁_def, hφam1, hφbm1]; field_simp [hz₁, hzdiff, hc₁a_ne, hc₁b_ne]; ring
  have hbrack : c₁al₁ / c₁a - c₁br₁ / c₁b +
      B.z₁ * B.z₂ * (T₀ * u₁.y + T₁ * (zerothState G B).y) =
      -((c₁a - c₁b) / (B.z₁ * (B.z₁ - B.z₂) * c₁a * c₁b)) *
        (B.z₁ + B.z₂ + B.z₁ * B.z₂ * paramLambda B) := by
    rw [htr, hc₁al₁_val, hc₁br₁_val, hc₁a1, hc₁b1, firstState_c₁a, firstState_c₁b, hJ₁_ratio]
    field_simp [hz₁, hzdiff, hc₁a_ne, hc₁b_ne]; ring
  have hlog_cR_cL := twoSpecies_log_c₁R_sub_log_c₁L hB
  have hlog_cR_cL_ne : Real.log B.c₁R - Real.log B.c₁L ≠ 0 :=
    hlog_cR_cL ▸ neg_ne_zero.mpr hlogLR_ne
  have hS_val : S =
      (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) * (c₁b - c₁a) /
        (B.z₁ * (B.z₁ - B.z₂) * c₁a * c₁b * (Real.log B.c₁R - Real.log B.c₁L)) := by
    rw [hjump_sum, hbrack,
      show Real.log B.c₁L - Real.log B.c₁R = -(Real.log B.c₁R - Real.log B.c₁L) by ring] at hStot
    field_simp [hz₁, hzdiff, hc₁a_ne, hc₁b_ne, hlog_cR_cL_ne] at hStot ⊢; linarith
  have hφa1 : u₁.φa = (firstState G B).φa := by
    rw [firstState_φa, ← hc₁a_def, ← hc₁b_def, show u₁.φa = (Real.log B.c₁L - Real.log c₁a) * S +
      1 / (2 * B.z₁ * (B.z₁ - B.z₂) * c₁a) + (c₁al₁ / c₁a) * paramLambda B by
        rw [hφal₁_def] at hSL; linarith, hS_val, hc₁al₁_val, div_div]; ring
  have hφb1 : u₁.φb = (firstState G B).φb := by
    rw [firstState_φb, ← hc₁a_def, ← hc₁b_def, show u₁.φb = -(Real.log c₁b - Real.log B.c₁R) * S +
      1 / (2 * B.z₁ * (B.z₁ - B.z₂) * c₁b) + (c₁br₁ / c₁b) * paramLambda B by
        rw [hφbr₁_def] at hSR; linarith, hS_val, hc₁br₁_val, div_div]; ring
  have hI₁_eq : I₁ = (-B.z₁ * B.z₂ * T₁) * paramLambda B -
      (-paramA G B * (B.z₁ * B.V + Real.log B.L - Real.log B.R) *
        (B.z₂ * B.V + Real.log B.L - Real.log B.R) /
        (G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) := by
    have hKS : I₁ = (-B.z₁ * B.z₂ * T₁) * paramLambda B - K₀ * S := by
      rw [hS_def]; field_simp [hK₀_ne]; ring
    rw [hKS, hK₀_eq, hS_val, hc₁a_def, hc₁b_def, zerothState_c₁b_sub_c₁a, zerothState_c₁a,
      zerothState_c₁b, hlog_cR_cL, paramLambda_def, paramA_def]
    field_simp [hz₁, hzdiff, hH1, hCa_pos.ne', hCb_pos.ne', hlogLR_ne]; ring
  have hparamA_ne : paramA G B ≠ 0 := by
    rw [paramA_def]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (G.beta_sub_alpha_pos hG).ne'
      (pow_ne_zero 2 hLR_sub))) (mul_ne_zero (mul_ne_zero hCa_pos.ne' hCb_pos.ne') hlogLR_ne)
  have hT₁_AB : T₁ = paramA G B * paramB G B * B.V /
      (G.cumInvArea 1 * (Real.log B.L - Real.log B.R)) := by
    rw [hT₁_tot, zerothState_φb, zerothState_φa, show paramA G B * paramB G B =
      Real.log (zerothScaleB G B) - Real.log (zerothScaleA G B) by
        rw [paramB_def, ← mul_assoc, mul_one_div_cancel hparamA_ne, one_mul,
          Real.log_div hCb_pos.ne' hCa_pos.ne']]; field_simp [hH1, hlogLR_ne]; ring
  refine ⟨hφa1, hφb1, ?_, ?_⟩
  · rw [show u₁.J₁ = (I₁ - B.z₂ * T₁) / (B.z₁ - B.z₂) by
      rw [hI₁_def, hT₁_def]; field_simp [hzdiff]; ring, hI₁_eq, hT₁_AB, paramLambda_def,
      firstState_J₁]; field_simp [hzdiff, hH1, hlogLR_ne]; ring
  · rw [show u₁.J₂ = (I₁ - B.z₁ * T₁) / (B.z₂ - B.z₁) by
      rw [hI₁_def, hT₁_def]; field_simp [hzdiff']; ring, hI₁_eq, hT₁_AB, paramLambda_def,
      firstState_J₂]; field_simp [hzdiff', hH1, hlogLR_ne]; ring

/-- Uniqueness and closed-form characterization `u₁ = firstState G B` of the first-order
perturbation state for any regular channel geometry `G` and physical two-species bath `B`. -/
theorem first_eq_firstState (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) : u₁ = firstState G B := by
  have hu₀_eq := zeroth_eq_zerothState hG hB hu_sol hu_exp
  obtain ⟨hc₁a, hc₂a, hc₁b, hc₂b⟩ := first_concentrations_core hG hB hu_sol hu_exp
  have hy := first_y_core hG hB hu_sol hu_exp
  obtain ⟨hφa, hφb, hJ₁, hJ₂⟩ := first_potentials_and_fluxes hG hB hu_sol hu_exp
  exact GoverningState.ext hφa hφb
    (by rw [first_φam_eq hB hu_sol hu_exp, hu₀_eq, hφa, firstState_φam])
    (by rw [first_φbm_eq hB hu_sol hu_exp, hu₀_eq, hφb, firstState_φbm])
    hc₁a hc₂a hc₁b hc₂b hy hJ₁ hJ₂

/-- Closed-form first-order cation concentration `c₁₁^a` at `x = a`. -/
theorem first_c₁a_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₁a = B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
      1 / (2 * (B.z₁ - B.z₂)) := by rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_c₁a]

/-- Closed-form first-order anion concentration `c₂₁^a` at `x = a`. -/
theorem first_c₂a_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₂a = B.z₁ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₂ - B.z₁) -
      1 / (2 * (B.z₂ - B.z₁)) := by rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_c₂a]

/-- Closed-form first-order cation concentration `c₁₁^b` at `x = b`. -/
theorem first_c₁b_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₁b = B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) / (B.z₁ - B.z₂) -
      1 / (2 * (B.z₁ - B.z₂)) := by rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_c₁b]

/-- Closed-form first-order anion concentration `c₂₁^b` at `x = b`. -/
theorem first_c₂b_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.c₂b = B.z₁ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) / (B.z₂ - B.z₁) -
      1 / (2 * (B.z₂ - B.z₁)) := by rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_c₂b]

/-- Closed-form first-order electric potential `φ₁^a` at `x = a`. -/
theorem first_φa_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φa =
      (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
        ((zerothState G B).c₁b - (zerothState G B).c₁a) *
        (Real.log B.c₁L - Real.log (zerothState G B).c₁a) /
        (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
          (Real.log B.c₁R - Real.log B.c₁L)) +
      1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) +
      (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) /
        ((B.z₁ - B.z₂) * (zerothState G B).c₁a)) * paramLambda B := by
  rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_φa]

/-- Closed-form first-order electric potential `φ₁^b` at `x = b`. -/
theorem first_φb_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.φb =
      (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
        ((zerothState G B).c₁b - (zerothState G B).c₁a) *
        (Real.log B.c₁R - Real.log (zerothState G B).c₁b) /
        (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
          (Real.log B.c₁R - Real.log B.c₁L)) +
      1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) +
      (B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) /
        ((B.z₁ - B.z₂) * (zerothState G B).c₁b)) * paramLambda B := by
  rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_φb]

/-- Closed-form first-order auxiliary transit variable `y₁` across `(a, b)`. -/
theorem first_y_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.y =
      ((1 - G.beta) * B.c₁L + G.alpha * B.c₁R) * ((zerothState G B).φa - (zerothState G B).φb) /
          (B.z₁ * (B.z₁ - B.z₂) * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ *
            (zerothState G B).c₁a * (zerothState G B).c₁b) +
        (Real.log (zerothState G B).c₁a - Real.log (zerothState G B).c₁b) *
          ((zerothState G B).φa - (zerothState G B).φb) /
          (B.z₁ * (B.z₁ - B.z₂) * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ *
            (B.c₁L - B.c₁R)) -
        (B.z₂ * (zerothState G B).J₁ + B.z₁ * (zerothState G B).J₂) *
          ((zerothState G B).c₁a - (zerothState G B).c₁b) /
          (B.z₁ ^ 2 * B.z₂ * (B.z₁ - B.z₂) *
            totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 2 *
            (zerothState G B).c₁a * (zerothState G B).c₁b) := by
  rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_y]

/-- Closed-form first-order cation flux `J₁₁`. -/
theorem first_J₁_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.J₁ =
      (paramA G B * (B.z₂ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
          ((B.z₁ - B.z₂) * G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) *
        (B.z₁ * B.V + Real.log B.L - Real.log B.R) := by
  rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_J₁]

/-- Closed-form first-order anion flux `J₂₁`. -/
theorem first_J₂_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₁.J₂ =
      (paramA G B * (B.z₁ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
          ((B.z₂ - B.z₁) * G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) *
        (B.z₂ * B.V + Real.log B.L - Real.log B.R) := by
  rw [first_eq_firstState hG hB hu_sol hu_exp, firstState_J₂]

/-- Joint smooth-germ existence with closed-form zeroth- and first-order perturbation states for
any regular channel geometry `G` and physical two-species bath `B` with `B.L ≠ B.R`. -/
theorem exists_smooth_governingSolution_germ_zeroth_first
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    ∃ (u : ℝ → GoverningState) (u₂ : GoverningState),
      (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        HasGoverningExpansion u (zerothState G B) (firstState G B) u₂ := by
  obtain ⟨u, u₀, u₁, u₂, hu_sol, hu_exp, _⟩ := exists_smooth_governingSolution_germ hG hB hLR
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, first_eq_firstState hG hB hu_sol hu_exp] at hu_exp
  exact ⟨u, u₂, hu_sol, hu_exp⟩

end FirstOrderSolution
end Papers.arxiv_2312_16872
end
end
