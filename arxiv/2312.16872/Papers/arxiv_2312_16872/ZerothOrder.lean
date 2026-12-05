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
# Zeroth-Order Perturbation Solution in Small Permanent Charge

Derivation and uniqueness of the closed-form zeroth-order perturbation state `zerothState G B` and
all boundary-layer and middle-layer matching identities at `Q₀ = 0` for the two-species quasi-one-
dimensional Poisson–Nernst–Planck governing algebraic system of Hamid Mofidi, *"Ion Flow Dynamics
with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`), proved under standard Lean axioms.

## Main declarations

* `HasGoverningExpansion.eval_zero_eq`, `isGoverningSolution_zero_of_expansion`,
  `IsGoverningSolution.L_ne_R_zero`, `zeroth_φm_eq_φ`, `isGoverningSolution_zero_zerothState`
* `zerothState_c₁a_pos`, `zerothState_c₂a_pos`, `zerothState_c₁b_pos`, `zerothState_c₂b_pos`,
  `zerothState_c₁al`, `zerothState_c₂al`, `zerothState_c₁am`, `zerothState_φal`,
  `zerothState_c₁br`, `zerothState_c₂br`, `zerothState_c₁bm`, `zerothState_φbr`,
  `totalFluxCoeff_zerothState`, `currentCoeff_zerothState`, `log_c₁L_sub_log_zerothState_c₁a`,
  `log_zerothState_c₁b_sub_log_c₁R`, `log_zerothState_c₁a_sub_log_zerothState_c₁b`,
  `zerothState_convex_c₁`, `zerothState_V_sub_φa`, `zerothState_φb_eq_mul_paramLambda`,
  `zerothState_J₁_div_totalFlux`, `zerothState_c₁b_sub_c₁a`, `twoSpecies_log_c₁R_sub_log_c₁L`,
  `currentCoeff_zerothState_eq_mul_paramLambda`, `zerothState_neg_z₁_z₂_totalFlux_mul_y`
* `zeroth_eq_zerothState`, `zeroth_c₁_left_identities`, `zeroth_c₁_right_identities`,
  `zeroth_φ_left_identities`, `zeroth_φ_right_identities`, `zeroth_y_eq`, `zeroth_J₁_eq`,
  `zeroth_J₂_eq`, `zeroth_totalFlux_eq`, `zeroth_current_eq`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 3.1 (`\label{sec-zeroth-first}`, lines 374–394):
  `zeroth_eq_zerothState`, `zeroth_c₁_left_identities`, `zeroth_c₁_right_identities`,
  `zeroth_φ_left_identities`, `zeroth_φ_right_identities`, `zeroth_y_eq`, `zeroth_J₁_eq`,
  `zeroth_J₂_eq`, `zeroth_totalFlux_eq`, `zeroth_current_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### Evaluation at Zero and Uncharged Bath Non-Degeneracy -/

/-- Evaluating a governing state family admitting `HasGoverningExpansion u u₀ u₁ u₂` at `Q₀ = 0`
recovers the zeroth-order state `u₀`. -/
theorem HasGoverningExpansion.eval_zero_eq {u : ℝ → GoverningState}
    {u₀ u₁ u₂ : GoverningState} (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u 0 = u₀ :=
  GoverningState.ext hu_exp.φa.eval_zero hu_exp.φb.eval_zero
    hu_exp.φam.eval_zero hu_exp.φbm.eval_zero
    hu_exp.c₁a.eval_zero hu_exp.c₂a.eval_zero
    hu_exp.c₁b.eval_zero hu_exp.c₂b.eval_zero
    hu_exp.y.eval_zero hu_exp.J₁.eval_zero hu_exp.J₂.eval_zero

/-- If `u` solves `IsGoverningSolution G B Q₀ (u Q₀)` near `Q₀ = 0` and admits quadratic expansion
`(u₀, u₁, u₂)`, then `u₀` solves the uncharged (`Q₀ = 0`) governing system. -/
theorem isGoverningSolution_zero_of_expansion {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    IsGoverningSolution G B 0 u₀ := by
  simpa only [hu_exp.eval_zero_eq] using hu_sol.self_of_nhds

/-- Any solution of the uncharged (`Q₀ = 0`) governing system for a regular channel geometry and
physical two-species bath has distinct left and right bath ionic strengths `B.L ≠ B.R`. -/
theorem IsGoverningSolution.L_ne_R_zero {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    {u : GoverningState} (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu : IsGoverningSolution G B 0 u) : B.L ≠ B.R := by
  intro hLR
  have hglob := hu.totalFlux_global_eq hG hB
  rw [B.c₁L_def, B.c₁R_def, hLR, sub_self, mul_zero, zero_mul, sub_zero] at hglob
  exact mul_ne_zero (G.cumInvArea_one_pos hG).ne' hu.totalFlux_ne_zero hglob

/-! ### Closed-Form Algebraic and Layer Properties of `zerothState` -/

section ZerothStateAPI

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}

/-- Strict positivity `0 < (zerothState G B).c₁a` for regular `G` and physical `B`. -/
theorem zerothState_c₁a_pos (hG : G.IsRegular) (hB : B.IsPhysical) :
    0 < (zerothState G B).c₁a := by
  rw [zerothState_c₁a]
  exact div_pos (zerothScaleA_pos hG hB) hB.z₁_pos

/-- Strict positivity `0 < (zerothState G B).c₂a` for regular `G` and physical `B`. -/
theorem zerothState_c₂a_pos (hG : G.IsRegular) (hB : B.IsPhysical) :
    0 < (zerothState G B).c₂a := by
  rw [zerothState_c₂a]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (zerothScaleA_pos hG hB)) hB.z₂_neg

/-- Strict positivity `0 < (zerothState G B).c₁b` for regular `G` and physical `B`. -/
theorem zerothState_c₁b_pos (hG : G.IsRegular) (hB : B.IsPhysical) :
    0 < (zerothState G B).c₁b := by
  rw [zerothState_c₁b]
  exact div_pos (zerothScaleB_pos hG hB) hB.z₁_pos

/-- Strict positivity `0 < (zerothState G B).c₂b` for regular `G` and physical `B`. -/
theorem zerothState_c₂b_pos (hG : G.IsRegular) (hB : B.IsPhysical) :
    0 < (zerothState G B).c₂b := by
  rw [zerothState_c₂b]
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (zerothScaleB_pos hG hB)) hB.z₂_neg

private lemma zerothState_neg_z₂_mul_c₂a (hB : B.IsPhysical) :
    -B.z₂ * (zerothState G B).c₂a = B.z₁ * (zerothState G B).c₁a := by
  simp only [zerothState_c₂a, zerothState_c₁a]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne]

private lemma zerothState_neg_z₂_mul_c₂b (hB : B.IsPhysical) :
    -B.z₂ * (zerothState G B).c₂b = B.z₁ * (zerothState G B).c₁b := by
  simp only [zerothState_c₂b, zerothState_c₁b]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne]

/-- Left-layer cation concentration `(zerothState G B).c₁al B.z₁ B.z₂` equals
`(zerothState G B).c₁a` for regular `G` and physical `B`. -/
theorem zerothState_c₁al (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).c₁al B.z₁ B.z₂ = (zerothState G B).c₁a :=
  (zerothState G B).c₁al_eq_of_electroneutral hB.z₂_neg hB.z₁_pos
    (zerothState_c₁a_pos hG hB) (zerothState_neg_z₂_mul_c₂a hB)

/-- Left-layer anion concentration `(zerothState G B).c₂al B.z₁ B.z₂` equals
`(zerothState G B).c₂a` for regular `G` and physical `B`. -/
theorem zerothState_c₂al (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).c₂al B.z₁ B.z₂ = (zerothState G B).c₂a := by
  rw [(zerothState G B).c₂al_eq_neg_div_mul_c₁al hB.z₁_pos.ne', zerothState_c₁al hG hB]
  simp only [zerothState_c₁a, zerothState_c₂a]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne]

/-- Middle-layer cation concentration at `x = a⁺` for `zerothState G B` equals
`(zerothState G B).c₁a`. -/
@[simp, grind =]
theorem zerothState_c₁am (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₁am B.z₁ = (zerothState G B).c₁a := by
  rw [(zerothState G B).c₁am_def, zerothState_φa, zerothState_φam, sub_self, mul_zero,
    Real.exp_zero, one_mul]

/-- Left-layer potential `(zerothState G B).φal B.z₁ B.z₂` equals `(zerothState G B).φa` for
regular `G` and physical `B`. -/
theorem zerothState_φal (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).φal B.z₁ B.z₂ = (zerothState G B).φa :=
  (zerothState G B).φal_eq_of_electroneutral hB.z₁_pos.ne'
    (zerothState_c₁a_pos hG hB).ne' (zerothState_neg_z₂_mul_c₂a hB)

/-- Right-layer cation concentration `(zerothState G B).c₁br B.z₁ B.z₂` equals
`(zerothState G B).c₁b` for regular `G` and physical `B`. -/
theorem zerothState_c₁br (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).c₁br B.z₁ B.z₂ = (zerothState G B).c₁b :=
  (zerothState G B).c₁br_eq_of_electroneutral hB.z₂_neg hB.z₁_pos
    (zerothState_c₁b_pos hG hB) (zerothState_neg_z₂_mul_c₂b hB)

/-- Right-layer anion concentration `(zerothState G B).c₂br B.z₁ B.z₂` equals
`(zerothState G B).c₂b` for regular `G` and physical `B`. -/
theorem zerothState_c₂br (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).c₂br B.z₁ B.z₂ = (zerothState G B).c₂b := by
  rw [(zerothState G B).c₂br_eq_neg_div_mul_c₁br hB.z₁_pos.ne', zerothState_c₁br hG hB]
  simp only [zerothState_c₁b, zerothState_c₂b]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne]

/-- Middle-layer cation concentration at `x = b⁻` for `zerothState G B` equals
`(zerothState G B).c₁b`. -/
@[simp, grind =]
theorem zerothState_c₁bm (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₁bm B.z₁ = (zerothState G B).c₁b := by
  rw [(zerothState G B).c₁bm_def, zerothState_φb, zerothState_φbm, sub_self, mul_zero,
    Real.exp_zero, one_mul]

/-- Right-layer potential `(zerothState G B).φbr B.z₁ B.z₂` equals `(zerothState G B).φb` for
regular `G` and physical `B`. -/
theorem zerothState_φbr (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).φbr B.z₁ B.z₂ = (zerothState G B).φb :=
  (zerothState G B).φbr_eq_of_electroneutral hB.z₁_pos.ne'
    (zerothState_c₁b_pos hG hB).ne' (zerothState_neg_z₂_mul_c₂b hB)

/-- Closed-form total species flux `T₀ = J₁₀ + J₂₀` of `zerothState G B` when `B.L ≠ B.R`. -/
theorem totalFluxCoeff_zerothState (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ =
      ((B.z₂ - B.z₁) / (B.z₁ * B.z₂ * G.cumInvArea 1)) * (B.L - B.R) := by
  have hlog_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  rw [totalFluxCoeff_apply, zerothState_J₁, zerothState_J₂]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (G.cumInvArea_one_pos hG).ne', hlog_ne]
  ring

/-- Closed-form ionic electric current `I₀ = z₁ J₁₀ + z₂ J₂₀` of `zerothState G B` when
`B.L ≠ B.R`. -/
theorem currentCoeff_zerothState (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    currentCoeff B.z₁ B.z₂ (zerothState G B).J₁ (zerothState G B).J₂ =
      (B.z₁ - B.z₂) * (B.L - B.R) * B.V /
        (G.cumInvArea 1 * (Real.log B.L - Real.log B.R)) := by
  have hlog_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  rw [currentCoeff_apply, zerothState_J₁, zerothState_J₂]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (G.cumInvArea_one_pos hG).ne', hlog_ne]
  ring

/-- Left logarithmic concentration drop `ln c₁^L - ln c₁₀^a` equals `ln L - ln zerothScaleA`. -/
theorem log_c₁L_sub_log_zerothState_c₁a (hG : G.IsRegular) (hB : B.IsPhysical) :
    Real.log B.c₁L - Real.log (zerothState G B).c₁a =
      Real.log B.L - Real.log (zerothScaleA G B) := by
  rw [B.c₁L_def, zerothState_c₁a, Real.log_div hB.L_pos.ne' hB.z₁_pos.ne',
    Real.log_div (zerothScaleA_pos hG hB).ne' hB.z₁_pos.ne']; ring

/-- Right logarithmic concentration drop `ln c₁₀^b - ln c₁^R` equals `ln zerothScaleB - ln R`. -/
theorem log_zerothState_c₁b_sub_log_c₁R (hG : G.IsRegular) (hB : B.IsPhysical) :
    Real.log (zerothState G B).c₁b - Real.log B.c₁R =
      Real.log (zerothScaleB G B) - Real.log B.R := by
  rw [B.c₁R_def, zerothState_c₁b, Real.log_div (zerothScaleB_pos hG hB).ne' hB.z₁_pos.ne',
    Real.log_div hB.R_pos.ne' hB.z₁_pos.ne']; ring

/-- Middle logarithmic concentration drop `ln c₁₀^a - ln c₁₀^b` equals
`ln zerothScaleA - ln zerothScaleB`. -/
theorem log_zerothState_c₁a_sub_log_zerothState_c₁b (hG : G.IsRegular) (hB : B.IsPhysical) :
    Real.log (zerothState G B).c₁a - Real.log (zerothState G B).c₁b =
      Real.log (zerothScaleA G B) - Real.log (zerothScaleB G B) := by
  rw [zerothState_c₁a, zerothState_c₁b, Real.log_div (zerothScaleA_pos hG hB).ne' hB.z₁_pos.ne',
    Real.log_div (zerothScaleB_pos hG hB).ne' hB.z₁_pos.ne']; ring

/-- Convex combination `(1 - β) c₁₀^a + α c₁₀^b = (1 - β) c₁^L + α c₁^R` for physical `B`. -/
theorem zerothState_convex_c₁ (G : ChannelGeometry) (hB : B.IsPhysical) :
    (1 - G.beta) * (zerothState G B).c₁a + G.alpha * (zerothState G B).c₁b =
      (1 - G.beta) * B.c₁L + G.alpha * B.c₁R := by
  rw [zerothState_c₁a, zerothState_c₁b, zerothScaleA_def, zerothScaleB_def, B.c₁L_def, B.c₁R_def]
  field_simp [hB.z₁_pos.ne']; ring

/-- Left zeroth-order potential drop `V - φ₀^a = (ln c₁^L - ln c₁₀^a) * λ` when `B.L ≠ B.R`. -/
theorem zerothState_V_sub_φa (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    B.V - (zerothState G B).φa =
      (Real.log B.c₁L - Real.log (zerothState G B).c₁a) * paramLambda B := by
  have hlog_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  rw [zerothState_φa, log_c₁L_sub_log_zerothState_c₁a hG hB, paramLambda_def]
  field_simp [hlog_ne]; ring

/-- Right zeroth-order potential `φ₀^b = (ln c₁₀^b - ln c₁^R) * λ` for regular `G` and physical
`B`. -/
theorem zerothState_φb_eq_mul_paramLambda (hG : G.IsRegular) (hB : B.IsPhysical) :
    (zerothState G B).φb =
      (Real.log (zerothState G B).c₁b - Real.log B.c₁R) * paramLambda B := by
  rw [zerothState_φb, log_zerothState_c₁b_sub_log_c₁R hG hB, paramLambda_def]; ring

/-- Zeroth-order cation-to-total-flux ratio `J₁₀ / (z₁ T₀) = -z₂ (1 + z₁ λ) / (z₁ (z₁ - z₂))`
when `B.L ≠ B.R`. -/
theorem zerothState_J₁_div_totalFlux (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    (zerothState G B).J₁ / (B.z₁ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) =
      -B.z₂ * (1 + B.z₁ * paramLambda B) / (B.z₁ * (B.z₁ - B.z₂)) := by
  have hlog_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  rw [totalFluxCoeff_zerothState hG hB hLR, zerothState_J₁, paramLambda_def]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (B.z₁_sub_z₂_pos hB).ne',
    (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne, sub_ne_zero.mpr hLR,
    (G.cumInvArea_one_pos hG).ne', hlog_ne]; ring

/-- Zeroth-order cation concentration difference `c₁₀^b - c₁₀^a = -(β - α) (L - R) / z₁`. -/
theorem zerothState_c₁b_sub_c₁a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₁b - (zerothState G B).c₁a =
      -((G.beta - G.alpha) * (B.L - B.R)) / B.z₁ := by
  rw [zerothState_c₁a, zerothState_c₁b, ← sub_div, ← neg_sub (zerothScaleA G B),
    zerothScaleA_sub_zerothScaleB]

/-- Bath logarithmic concentration difference `ln c₁^R - ln c₁^L = -(ln L - ln R)`. -/
theorem twoSpecies_log_c₁R_sub_log_c₁L (hB : B.IsPhysical) :
    Real.log B.c₁R - Real.log B.c₁L = -(Real.log B.L - Real.log B.R) := by
  rw [B.c₁L_def, B.c₁R_def, Real.log_div hB.R_pos.ne' hB.z₁_pos.ne',
    Real.log_div hB.L_pos.ne' hB.z₁_pos.ne']; ring

/-- Zeroth-order electric current relation `I₀ = (-z₁ z₂ T₀) * λ` when `B.L ≠ B.R`. -/
theorem currentCoeff_zerothState_eq_mul_paramLambda (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) :
    currentCoeff B.z₁ B.z₂ (zerothState G B).J₁ (zerothState G B).J₂ =
      (-B.z₁ * B.z₂ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) *
        paramLambda B := by
  have hlog_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  rw [currentCoeff_zerothState hG hB hLR, totalFluxCoeff_zerothState hG hB hLR, paramLambda_def]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (G.cumInvArea_one_pos hG).ne', hlog_ne]; ring

/-- Zeroth-order transit-log identity `(-z₁ z₂ T₀) * y₀ = ln c₁₀^a - ln c₁₀^b` when `B.L ≠ B.R`. -/
theorem zerothState_neg_z₁_z₂_totalFlux_mul_y (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) :
    (-B.z₁ * B.z₂ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) *
        (zerothState G B).y =
      Real.log (zerothState G B).c₁a - Real.log (zerothState G B).c₁b := by
  rw [totalFluxCoeff_zerothState hG hB hLR, zerothState_y,
    Real.log_div (zerothScaleA_pos hG hB).ne' (zerothScaleB_pos hG hB).ne',
    ← log_zerothState_c₁a_sub_log_zerothState_c₁b hG hB]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (B.z₁_sub_z₂_pos hB).ne', sub_ne_zero.mpr hLR,
    (G.cumInvArea_one_pos hG).ne']; ring

end ZerothStateAPI

/-! ### Derivation of the Zeroth-Order Perturbation Solution -/

section ZerothOrderDerivation

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary}
  {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

/-- Zeroth-order middle-layer potential continuity `u₀.φam = u₀.φa` and `u₀.φbm = u₀.φb` for any
physical bath `B` and governing solution germ `u` around `Q₀ = 0`. -/
theorem zeroth_φm_eq_φ (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.φam = u₀.φa ∧ u₀.φbm = u₀.φb := by
  obtain ⟨φam₀, _, _, φbm₀, _, _, hv_exp, hφam₀, hφbm₀⟩ :=
    exists_hasGoverningExpansion_of_hasPrimaryExpansion hB hu_sol hu_exp.toHasPrimaryExpansion
  have hu₀_eq := (hu_exp.unique hv_exp).1
  exact ⟨(congr_arg GoverningState.φam hu₀_eq).trans hφam₀,
    (congr_arg GoverningState.φbm hu₀_eq).trans hφbm₀⟩

private lemma zeroth_electroneutral_ab (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    -B.z₂ * u₀.c₂a = B.z₁ * u₀.c₁a ∧ -B.z₂ * u₀.c₂b = B.z₁ * u₀.c₁b := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  obtain ⟨hφam, hφbm⟩ := zeroth_φm_eq_φ hB hu_sol hu_exp
  have ha := hu₀.charge_balance_a
  have hb := hu₀.charge_balance_b
  rw [hφam, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, add_zero] at ha
  rw [hφbm, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, add_zero] at hb
  exact ⟨by linarith, by linarith⟩

private lemma zeroth_scales_and_flux (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.J₁ + u₀.J₂ = ((B.z₂ - B.z₁) / (B.z₁ * B.z₂ * G.cumInvArea 1)) * (B.L - B.R) ∧
      B.z₁ * u₀.c₁a = zerothScaleA G B ∧
      B.z₁ * u₀.c₁b = zerothScaleB G B := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  obtain ⟨helec_a, helec_b⟩ := zeroth_electroneutral_ab hB hu_sol hu_exp
  have hc₁al := u₀.c₁al_eq_of_electroneutral hB.z₂_neg hB.z₁_pos hu₀.c₁a_pos helec_a
  have hc₁br := u₀.c₁br_eq_of_electroneutral hB.z₂_neg hB.z₁_pos hu₀.c₁b_pos helec_b
  have hz₁ := hB.z₁_pos.ne'
  have hz₂ := hB.z₂_neg.ne
  have hzdiff : B.z₂ - B.z₁ ≠ 0 := (sub_neg.mpr (hB.z₂_neg.trans hB.z₁_pos)).ne
  have hH1 := (G.cumInvArea_one_pos hG).ne'
  have hHa := (G.cumInvArea_a_pos hG).ne'
  have hH1b := (sub_pos.mpr (G.cumInvArea_b_lt_one hG)).ne'
  have hT : u₀.J₁ + u₀.J₂ =
      ((B.z₂ - B.z₁) / (B.z₁ * B.z₂ * G.cumInvArea 1)) * (B.L - B.R) := by
    have hglob := hu₀.totalFlux_global_eq hG hB
    rw [B.c₁L_def, B.c₁R_def, zero_mul, sub_zero] at hglob
    field_simp [hz₁, hz₂, hH1] at hglob ⊢
    linarith
  have hL := hu₀.totalFlux_eq_left hG hB
  rw [hT, B.c₁L_def, hc₁al] at hL
  have hca : B.z₁ * u₀.c₁a = zerothScaleA G B := by
    rw [zerothScaleA_def, G.alpha_def]
    have hL' := congr_arg (· * (B.z₁ * B.z₂ * G.cumInvArea G.a / (B.z₂ - B.z₁))) hL
    field_simp [hz₁, hz₂, hzdiff, hH1, hHa] at hL' ⊢
    linarith
  have hR := hu₀.totalFlux_eq_right hG hB
  rw [hT, B.c₁R_def, hc₁br] at hR
  have hcb : B.z₁ * u₀.c₁b = zerothScaleB G B := by
    rw [zerothScaleB_def, G.beta_def]
    have hR' := congr_arg
      (· * (B.z₁ * B.z₂ * (G.cumInvArea 1 - G.cumInvArea G.b) / (B.z₂ - B.z₁))) hR
    field_simp [hz₁, hz₂, hzdiff, hH1, hH1b] at hR' ⊢
    linarith
  exact ⟨hT, hca, hcb⟩

/-- Uniqueness and closed-form characterization of the zeroth-order perturbation state: for any
regular channel geometry `G`, physical two-species bath `B`, and governing solution germ `u` near
`Q₀ = 0` with quadratic expansion `(u₀, u₁, u₂)`, the zeroth-order state satisfies
`u₀ = zerothState G B`. -/
theorem zeroth_eq_zerothState (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀ = zerothState G B := by
  have hu₀ := isGoverningSolution_zero_of_expansion hu_sol hu_exp
  have hLR : B.L ≠ B.R := hu₀.L_ne_R_zero hG hB
  have hLR_sub : B.L - B.R ≠ 0 := sub_ne_zero.mpr hLR
  have hlogLR_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos h)
  have hz₁ := hB.z₁_pos.ne'
  have hz₂ := hB.z₂_neg.ne
  have hzdiff := (B.z₁_sub_z₂_pos hB).ne'
  have hH1 := (G.cumInvArea_one_pos hG).ne'
  have hCa_pos := zerothScaleA_pos hG hB
  have hCb_pos := zerothScaleB_pos hG hB
  obtain ⟨hφam, hφbm⟩ := zeroth_φm_eq_φ hB hu_sol hu_exp
  obtain ⟨helec_a, helec_b⟩ := zeroth_electroneutral_ab hB hu_sol hu_exp
  obtain ⟨hT, hca_scale, hcb_scale⟩ := zeroth_scales_and_flux hG hB hu_sol hu_exp
  have hc₁a : u₀.c₁a = zerothScaleA G B / B.z₁ := by rw [← hca_scale]; field_simp [hz₁]
  have hc₂a : u₀.c₂a = -zerothScaleA G B / B.z₂ := by
    have h : -B.z₂ * u₀.c₂a = zerothScaleA G B := helec_a.trans hca_scale
    rw [← h]; field_simp [hz₂]
  have hc₁b : u₀.c₁b = zerothScaleB G B / B.z₁ := by rw [← hcb_scale]; field_simp [hz₁]
  have hc₂b : u₀.c₂b = -zerothScaleB G B / B.z₂ := by
    have h : -B.z₂ * u₀.c₂b = zerothScaleB G B := helec_b.trans hcb_scale
    rw [← h]; field_simp [hz₂]
  have hc₁al := u₀.c₁al_eq_of_electroneutral hB.z₂_neg hB.z₁_pos hu₀.c₁a_pos helec_a
  have hc₁br := u₀.c₁br_eq_of_electroneutral hB.z₂_neg hB.z₁_pos hu₀.c₁b_pos helec_b
  have hφal := u₀.φal_eq_of_electroneutral hz₁ hu₀.c₁a_pos.ne' helec_a
  have hφbr := u₀.φbr_eq_of_electroneutral hz₁ hu₀.c₁b_pos.ne' helec_b
  have hc₁am : u₀.c₁am B.z₁ = u₀.c₁a := by
    rw [u₀.c₁am_def, hφam, sub_self, mul_zero, Real.exp_zero, one_mul]
  have hc₁bm : u₀.c₁bm B.z₁ = u₀.c₁b := by
    rw [u₀.c₁bm_def, hφbm, sub_self, mul_zero, Real.exp_zero, one_mul]
  have hexp_y : Real.exp (B.z₁ * B.z₂ * (u₀.J₁ + u₀.J₂) * u₀.y) =
      zerothScaleB G B / zerothScaleA G B := by
    have hm := hu₀.c₁bm_eq
    rw [hc₁bm, hc₁am, zero_mul, zero_div, zero_mul, sub_zero, hc₁b, hc₁a] at hm
    have hm' := congr_arg (· * (B.z₁ / zerothScaleA G B)) hm
    field_simp [hz₁, hCa_pos.ne'] at hm' ⊢
    linarith
  have hlog_y : B.z₁ * B.z₂ * (u₀.J₁ + u₀.J₂) * u₀.y =
      Real.log (zerothScaleB G B) - Real.log (zerothScaleA G B) := by
    have h := congr_arg Real.log hexp_y
    rwa [Real.log_exp, Real.log_div hCb_pos.ne' hCa_pos.ne'] at h
  have hy : u₀.y = (G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R))) *
      Real.log (zerothScaleA G B / zerothScaleB G B) := by
    have hlog_inv : Real.log (zerothScaleB G B) - Real.log (zerothScaleA G B) =
        -Real.log (zerothScaleA G B / zerothScaleB G B) := by
      rw [Real.log_div hCa_pos.ne' hCb_pos.ne']; ring
    have hlin := hlog_y.trans hlog_inv
    rw [hT] at hlin
    have hcoeff : B.z₁ * B.z₂ * (((B.z₂ - B.z₁) / (B.z₁ * B.z₂ * G.cumInvArea 1)) * (B.L - B.R)) =
        -((B.z₁ - B.z₂) * (B.L - B.R) / G.cumInvArea 1) := by
      field_simp [hz₁, hz₂, hH1]; ring
    rw [hcoeff] at hlin
    have hden_ne : (B.z₁ - B.z₂) * (B.L - B.R) ≠ 0 := mul_ne_zero hzdiff hLR_sub
    field_simp [hH1, hden_ne] at hlin ⊢
    linarith
  have hlog_left : Real.log B.c₁L - Real.log (u₀.c₁al B.z₁ B.z₂) =
      Real.log B.L - Real.log (zerothScaleA G B) := by
    rw [B.c₁L_def, hc₁al, hc₁a, Real.log_div hB.L_pos.ne' hz₁, Real.log_div hCa_pos.ne' hz₁]
    ring
  have hlog_right : Real.log (u₀.c₁br B.z₁ B.z₂) - Real.log B.c₁R =
      Real.log (zerothScaleB G B) - Real.log B.R := by
    rw [B.c₁R_def, hc₁br, hc₁b, Real.log_div hCb_pos.ne' hz₁, Real.log_div hB.R_pos.ne' hz₁]
    ring
  set I₀ := B.z₁ * u₀.J₁ + B.z₂ * u₀.J₂
  set K₀ := -B.z₁ * B.z₂ * (u₀.J₁ + u₀.J₂)
  have hK₀_ne : K₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz₁) hz₂) hu₀.totalFlux_ne_zero
  have hcur_L : (Real.log B.L - Real.log (zerothScaleA G B)) * I₀ = K₀ * (B.V - u₀.φa) := by
    have h := hu₀.current_left_eq hG hB
    rwa [hlog_left, hφal] at h
  have hcur_R : (Real.log (zerothScaleB G B) - Real.log B.R) * I₀ = K₀ * u₀.φb := by
    have h := hu₀.current_right_eq hG hB
    rwa [hlog_right, hφbr] at h
  have hcur_M : (Real.log (zerothScaleA G B) - Real.log (zerothScaleB G B)) * I₀ =
      K₀ * (u₀.φa - u₀.φb) := by
    have hφdiff : I₀ * u₀.y = u₀.φa - u₀.φb := by
      have hm := hu₀.φbm_eq; rw [hφam, hφbm] at hm; dsimp [I₀]; linarith
    have hKy : Real.log (zerothScaleA G B) - Real.log (zerothScaleB G B) = K₀ * u₀.y := by
      dsimp [K₀]; linarith [hlog_y]
    rw [hKy, mul_assoc, mul_comm u₀.y I₀, hφdiff]
  have hcur_tot : (Real.log B.L - Real.log B.R) * I₀ = K₀ * B.V := by
    linarith [hcur_L, hcur_M, hcur_R]
  have hφb : u₀.φb =
      ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
    have hmul : K₀ * ((Real.log B.L - Real.log B.R) * u₀.φb) =
        K₀ * ((Real.log (zerothScaleB G B) - Real.log B.R) * B.V) := by
      calc K₀ * ((Real.log B.L - Real.log B.R) * u₀.φb)
          = (Real.log B.L - Real.log B.R) * (K₀ * u₀.φb) := by ring
        _ = (Real.log B.L - Real.log B.R) *
              ((Real.log (zerothScaleB G B) - Real.log B.R) * I₀) := by rw [← hcur_R]
        _ = (Real.log (zerothScaleB G B) - Real.log B.R) *
              ((Real.log B.L - Real.log B.R) * I₀) := by ring
        _ = (Real.log (zerothScaleB G B) - Real.log B.R) * (K₀ * B.V) := by rw [hcur_tot]
        _ = K₀ * ((Real.log (zerothScaleB G B) - Real.log B.R) * B.V) := by ring
    have hcancel := mul_left_cancel₀ hK₀_ne hmul
    field_simp [hlogLR_ne]
    linarith
  have hφa : u₀.φa =
      ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
    have hcur_MR : (Real.log (zerothScaleA G B) - Real.log B.R) * I₀ = K₀ * u₀.φa := by
      linarith [hcur_M, hcur_R]
    have hmul : K₀ * ((Real.log B.L - Real.log B.R) * u₀.φa) =
        K₀ * ((Real.log (zerothScaleA G B) - Real.log B.R) * B.V) := by
      calc K₀ * ((Real.log B.L - Real.log B.R) * u₀.φa)
          = (Real.log B.L - Real.log B.R) * (K₀ * u₀.φa) := by ring
        _ = (Real.log B.L - Real.log B.R) *
              ((Real.log (zerothScaleA G B) - Real.log B.R) * I₀) := by rw [← hcur_MR]
        _ = (Real.log (zerothScaleA G B) - Real.log B.R) *
              ((Real.log B.L - Real.log B.R) * I₀) := by ring
        _ = (Real.log (zerothScaleA G B) - Real.log B.R) * (K₀ * B.V) := by rw [hcur_tot]
        _ = K₀ * ((Real.log (zerothScaleA G B) - Real.log B.R) * B.V) := by ring
    have hcancel := mul_left_cancel₀ hK₀_ne hmul
    field_simp [hlogLR_ne]
    linarith
  have hI₀ : I₀ = (B.z₁ - B.z₂) * (B.L - B.R) * B.V /
      (G.cumInvArea 1 * (Real.log B.L - Real.log B.R)) := by
    have hK₀_eq : K₀ = (B.z₁ - B.z₂) * (B.L - B.R) / G.cumInvArea 1 := by
      dsimp [K₀]; rw [hT]; field_simp [hz₁, hz₂, hH1]; ring
    rw [hK₀_eq] at hcur_tot
    field_simp [hH1, hlogLR_ne] at hcur_tot ⊢
    linarith
  have hJ₁ : u₀.J₁ =
      ((B.L - B.R) / (B.z₁ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
        (B.z₁ * B.V + Real.log B.L - Real.log B.R) := by
    have hsys : (B.z₁ - B.z₂) * u₀.J₁ = I₀ - B.z₂ * (u₀.J₁ + u₀.J₂) := by dsimp [I₀]; ring
    rw [hI₀, hT] at hsys
    field_simp [hz₁, hz₂, hzdiff, hH1, hlogLR_ne] at hsys ⊢
    exact mul_left_cancel₀ hzdiff (by linarith)
  have hJ₂ : u₀.J₂ =
      -((B.L - B.R) / (B.z₂ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
        (B.z₂ * B.V + Real.log B.L - Real.log B.R) := by
    have hsys : (B.z₁ - B.z₂) * u₀.J₂ = B.z₁ * (u₀.J₁ + u₀.J₂) - I₀ := by dsimp [I₀]; ring
    rw [hI₀, hT] at hsys
    field_simp [hz₁, hz₂, hzdiff, hH1, hlogLR_ne] at hsys ⊢
    exact mul_left_cancel₀ hzdiff (by linarith)
  exact GoverningState.ext (hφa.trans (zerothState_φa G B).symm)
    (hφb.trans (zerothState_φb G B).symm)
    ((hφam.trans hφa).trans (zerothState_φam G B).symm)
    ((hφbm.trans hφb).trans (zerothState_φbm G B).symm)
    (hc₁a.trans (zerothState_c₁a G B).symm) (hc₂a.trans (zerothState_c₂a G B).symm)
    (hc₁b.trans (zerothState_c₁b G B).symm) (hc₂b.trans (zerothState_c₂b G B).symm)
    (hy.trans (zerothState_y G B).symm)
    (hJ₁.trans (zerothState_J₁ G B).symm) (hJ₂.trans (zerothState_J₂ G B).symm)

/-! ### Explicit Zeroth-Order Component and Layer Theorems -/

/-- Zeroth-order concentration and electroneutrality identities at the left permanent-charge
interface `x = a`: `z₁ c₁₀^{a,l} = z₁ c₁₀^{a,m} = z₁ c₁₀^a = (1 - α) L + α R = -z₂ c₂₀^a`. -/
theorem zeroth_c₁_left_identities (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    B.z₁ * u₀.c₁al B.z₁ B.z₂ = zerothScaleA G B ∧
      B.z₁ * u₀.c₁am B.z₁ = zerothScaleA G B ∧
      B.z₁ * u₀.c₁a = zerothScaleA G B ∧
      B.z₁ * u₀.c₁a = -B.z₂ * u₀.c₂a := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_c₁al hG hB, zerothState_c₁am,
    zerothState_c₁a, zerothState_c₂a]
  have hz₁ := hB.z₁_pos.ne'
  have hz₂ := hB.z₂_neg.ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hz₁, hz₂]

/-- Zeroth-order concentration and electroneutrality identities at the right permanent-charge
interface `x = b`: `z₁ c₁₀^{b,m} = z₁ c₁₀^{b,r} = z₁ c₁₀^b = (1 - β) L + β R = -z₂ c₂₀^b`. -/
theorem zeroth_c₁_right_identities (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    B.z₁ * u₀.c₁bm B.z₁ = zerothScaleB G B ∧
      B.z₁ * u₀.c₁br B.z₁ B.z₂ = zerothScaleB G B ∧
      B.z₁ * u₀.c₁b = zerothScaleB G B ∧
      B.z₁ * u₀.c₁b = -B.z₂ * u₀.c₂b := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_c₁bm, zerothState_c₁br hG hB,
    zerothState_c₁b, zerothState_c₂b]
  have hz₁ := hB.z₁_pos.ne'
  have hz₂ := hB.z₂_neg.ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hz₁, hz₂]

/-- Zeroth-order electric potential continuity and closed-form value at `x = a`:
`φ₀^{a,l} = φ₀^{a,m} = φ₀^a = ((ln ((1 - α) L + α R) - ln R) / (ln L - ln R)) * V`. -/
theorem zeroth_φ_left_identities (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.φal B.z₁ B.z₂ =
        ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V ∧
      u₀.φam =
        ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V ∧
      u₀.φa =
        ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_φal hG hB, zerothState_φam,
    zerothState_φa]
  exact ⟨rfl, rfl, rfl⟩

/-- Zeroth-order electric potential continuity and closed-form value at `x = b`:
`φ₀^{b,m} = φ₀^{b,r} = φ₀^b = ((ln ((1 - β) L + β R) - ln R) / (ln L - ln R)) * V`. -/
theorem zeroth_φ_right_identities (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.φbm =
        ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V ∧
      u₀.φbr B.z₁ B.z₂ =
        ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V ∧
      u₀.φb =
        ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_φbm, zerothState_φbr hG hB,
    zerothState_φb]
  exact ⟨rfl, rfl, rfl⟩

/-- Closed-form zeroth-order auxiliary transit variable `y₀` across `(a, b)`. -/
theorem zeroth_y_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.y = (G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R))) *
      Real.log (zerothScaleA G B / zerothScaleB G B) := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_y]

/-- Closed-form zeroth-order cation flux `J₁₀`. -/
theorem zeroth_J₁_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.J₁ = ((B.L - B.R) / (B.z₁ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
      (B.z₁ * B.V + Real.log B.L - Real.log B.R) := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_J₁]

/-- Closed-form zeroth-order anion flux `J₂₀`. -/
theorem zeroth_J₂_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    u₀.J₂ = -((B.L - B.R) / (B.z₂ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
      (B.z₂ * B.V + Real.log B.L - Real.log B.R) := by
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, zerothState_J₂]

/-- Closed-form zeroth-order total species flux `T₀ = J₁₀ + J₂₀`. -/
theorem zeroth_totalFlux_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    totalFluxCoeff u₀.J₁ u₀.J₂ =
      ((B.z₂ - B.z₁) / (B.z₁ * B.z₂ * G.cumInvArea 1)) * (B.L - B.R) := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, totalFluxCoeff_zerothState hG hB hLR]

/-- Closed-form zeroth-order ionic electric current `I₀ = z₁ J₁₀ + z₂ J₂₀`. -/
theorem zeroth_current_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_exp : HasGoverningExpansion u u₀ u₁ u₂) :
    currentCoeff B.z₁ B.z₂ u₀.J₁ u₀.J₂ =
      (B.z₁ - B.z₂) * (B.L - B.R) * B.V /
        (G.cumInvArea 1 * (Real.log B.L - Real.log B.R)) := by
  have hLR := (isGoverningSolution_zero_of_expansion hu_sol hu_exp).L_ne_R_zero hG hB
  rw [zeroth_eq_zerothState hG hB hu_sol hu_exp, currentCoeff_zerothState hG hB hLR]

/-- For any regular channel geometry `G` and physical two-species bath `B` with distinct bath
strengths `B.L ≠ B.R` (and arbitrary applied voltage `B.V`), `zerothState G B` solves the
uncharged (`Q₀ = 0`) governing system `IsGoverningSolution G B 0 (zerothState G B)`. -/
theorem isGoverningSolution_zero_zerothState (hG : G.IsRegular) (hB : B.IsPhysical)
    (hLR : B.L ≠ B.R) :
    IsGoverningSolution G B 0 (zerothState G B) := by
  obtain ⟨u, u₀, u₁, u₂, hu_sol, hu_exp, _⟩ := exists_smooth_governingSolution_germ hG hB hLR
  rw [← zeroth_eq_zerothState hG hB hu_sol hu_exp]
  exact isGoverningSolution_zero_of_expansion hu_sol hu_exp

end ZerothOrderDerivation
end Papers.arxiv_2312_16872
end
end
