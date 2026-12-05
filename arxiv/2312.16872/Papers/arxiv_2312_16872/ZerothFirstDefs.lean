module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.PerturbationGerm

/-!
# Exact Governing Telescoping Identities and Zeroth- and First-Order Coefficient Definitions

Exact nonlinear three-interval telescoping identities for total flux $J_1 + J_2$ and ionic current
$z_1 J_1 + z_2 J_2$ of any solution of `IsGoverningSolution`, together with the closed-form
zeroth-order and first-order perturbation states and auxiliary parameters of Section 3.1 of Hamid
Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`).

## Main declarations

* `IsGoverningSolution.conc_jump_a`, `IsGoverningSolution.conc_jump_b`,
  `IsGoverningSolution.totalFlux_global_eq`, `IsGoverningSolution.current_left_eq`,
  `IsGoverningSolution.current_right_eq`
* `zerothScaleA`, `zerothScaleB`, `zerothState`
* `paramA`, `paramB`, `paramLambda`, `firstState`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 2.3 (`\eqref{Matching}`, `\eqref{Matching2}`): `conc_jump_a`, `conc_jump_b`,
  `totalFlux_global_eq`, `current_left_eq`, `current_right_eq`.
* Section 3.1 (`\label{prop-zeroth}`, `\eqref{AB-LR}`): `zerothScaleA`,
  `zerothScaleB`, `zerothState`, `paramA`, `paramB`, `paramLambda`, `firstState`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_16872

/-! ### Exact Nonlinear Governing Telescoping Identities -/

namespace IsGoverningSolution

variable {G : ChannelGeometry} {B : TwoSpeciesBoundary} {Q₀ : ℝ} {u : GoverningState}

/-- Interface concentration jump relation at `x = a` eliminating `c₂^a exp(z₂ (φ^a - φ^{a,m}))`
between the first and third governing equations. -/
theorem conc_jump_a (hB : B.IsPhysical) (hu : IsGoverningSolution G B Q₀ u) :
    ((B.z₂ - B.z₁) / B.z₂) * (u.c₁al B.z₁ B.z₂ - u.c₁am B.z₁) =
      -Q₀ / B.z₂ + Q₀ * (u.φa - u.φam) := by
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have h1 := hu.charge_balance_a
  have h3 := hu.matching_conc_a
  rw [u.c₁am_def]
  have hc₂ : u.c₂a * Real.exp (B.z₂ * (u.φa - u.φam)) =
      -(B.z₁ * u.c₁a * Real.exp (B.z₁ * (u.φa - u.φam)) + Q₀) / B.z₂ := by
    rw [eq_div_iff hz₂]; linarith
  rw [hc₂] at h3
  have hmul := congr_arg (B.z₂ * ·) h3
  field_simp [hz₂] at hmul ⊢
  linarith

/-- Interface concentration jump relation at `x = b` eliminating `c₂^b exp(z₂ (φ^b - φ^{b,m}))`
between the second and fourth governing equations. -/
theorem conc_jump_b (hB : B.IsPhysical) (hu : IsGoverningSolution G B Q₀ u) :
    ((B.z₂ - B.z₁) / B.z₂) * (u.c₁br B.z₁ B.z₂ - u.c₁bm B.z₁) =
      -Q₀ / B.z₂ + Q₀ * (u.φb - u.φbm) := by
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have h2 := hu.charge_balance_b
  have h4 := hu.matching_conc_b
  rw [u.c₁bm_def]
  have hc₂ : u.c₂b * Real.exp (B.z₂ * (u.φb - u.φbm)) =
      -(B.z₁ * u.c₁b * Real.exp (B.z₁ * (u.φb - u.φbm)) + Q₀) / B.z₂ := by
    rw [eq_div_iff hz₂]; linarith
  rw [hc₂] at h4
  have hmul := congr_arg (B.z₂ * ·) h4
  field_simp [hz₂] at hmul ⊢
  linarith

/-- Global three-interval telescoping identity for total species flux `J₁ + J₂`: for every `Q₀`,
`H(1) * (J₁ + J₂) = ((z₂ - z₁) / z₂) * (c₁^L - c₁^R) - Q₀ * (φ^a - φ^b)`. -/
theorem totalFlux_global_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu : IsGoverningSolution G B Q₀ u) :
    G.cumInvArea 1 * (u.J₁ + u.J₂) =
      ((B.z₂ - B.z₁) / B.z₂) * (B.c₁L - B.c₁R) - Q₀ * (u.φa - u.φb) := by
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hHa : G.cumInvArea G.a ≠ 0 := (G.cumInvArea_a_pos hG).ne'
  have hHba : G.cumInvArea G.b - G.cumInvArea G.a ≠ 0 :=
    (sub_pos.mpr (G.cumInvArea_a_lt_b hG)).ne'
  have hH1b : G.cumInvArea 1 - G.cumInvArea G.b ≠ 0 :=
    (sub_pos.mpr (G.cumInvArea_b_lt_one hG)).ne'
  have hL : G.cumInvArea G.a * (u.J₁ + u.J₂) =
      ((B.z₂ - B.z₁) / B.z₂) * (B.c₁L - u.c₁al B.z₁ B.z₂) := by
    rw [hu.totalFlux_eq_left hG hB]; field_simp [hz₂, hHa]
  have hM : (G.cumInvArea G.b - G.cumInvArea G.a) * (u.J₁ + u.J₂) =
      ((B.z₂ - B.z₁) / B.z₂) * (u.c₁am B.z₁ - u.c₁bm B.z₁) - Q₀ * (u.φam - u.φbm) := by
    rw [hu.totalFlux_eq_middle]; field_simp [hz₂, hHba]; ring
  have hR : (G.cumInvArea 1 - G.cumInvArea G.b) * (u.J₁ + u.J₂) =
      ((B.z₂ - B.z₁) / B.z₂) * (u.c₁br B.z₁ B.z₂ - B.c₁R) := by
    rw [hu.totalFlux_eq_right hG hB]; field_simp [hz₂, hH1b]
  have hja := hu.conc_jump_a hB
  have hjb := hu.conc_jump_b hB
  have hsum : G.cumInvArea 1 * (u.J₁ + u.J₂) =
      G.cumInvArea G.a * (u.J₁ + u.J₂) +
        (G.cumInvArea G.b - G.cumInvArea G.a) * (u.J₁ + u.J₂) +
        (G.cumInvArea 1 - G.cumInvArea G.b) * (u.J₁ + u.J₂) := by ring
  rw [hsum, hL, hM, hR]
  linarith

/-- Exact nonlinear current-potential relation across `[0, a]`:
`(ln c₁^L - ln c₁^{a,l}) * (z₁ J₁ + z₂ J₂) = -z₁ z₂ (J₁ + J₂) * (V - φ^{a,l})`. -/
theorem current_left_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu : IsGoverningSolution G B Q₀ u) :
    (Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂)) * (B.z₁ * u.J₁ + B.z₂ * u.J₂) =
      -B.z₁ * B.z₂ * (u.J₁ + u.J₂) * (B.V - u.φal B.z₁ B.z₂) := by
  have hz₁ : B.z₁ ≠ 0 := hB.z₁_pos.ne'
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hHa : G.cumInvArea G.a ≠ 0 := (G.cumInvArea_a_pos hG).ne'
  have hratio_pos : 0 < -(B.z₁ / B.z₂) :=
    neg_pos.mpr (div_neg_of_pos_of_neg hB.z₁_pos hB.z₂_neg)
  have hc₁L_pos : 0 < B.c₁L := B.c₁L_pos hB
  have hc₁al_pos : 0 < u.c₁al B.z₁ B.z₂ :=
    u.c₁al_pos hB.z₂_neg hB.z₁_pos hu.c₁a_pos hu.c₂a_pos
  have hlog_eq : Real.log B.c₂L - Real.log (u.c₂al B.z₁ B.z₂) =
      Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂) := by
    rw [B.c₂L_eq_neg_div_mul_c₁L hz₁, u.c₂al_eq_neg_div_mul_c₁al hz₁ B.z₂,
      Real.log_mul hratio_pos.ne' hc₁L_pos.ne', Real.log_mul hratio_pos.ne' hc₁al_pos.ne']
    ring
  have hdiff_c : B.c₂L - u.c₂al B.z₁ B.z₂ = -(B.z₁ / B.z₂) * (B.c₁L - u.c₁al B.z₁ B.z₂) := by
    rw [B.c₂L_eq_neg_div_mul_c₁L hz₁, u.c₂al_eq_neg_div_mul_c₁al hz₁ B.z₂]; ring
  have hlog_ne : Real.log B.c₁L - Real.log (u.c₁al B.z₁ B.z₂) ≠ 0 :=
    sub_ne_zero.mpr hu.log_c₁L_ne
  have hT := hu.totalFlux_eq_left hG hB
  conv_lhs => rw [hu.J₁_eq_left, hu.J₂_eq_left, hlog_eq, hdiff_c, B.φL_eq]
  rw [hT]
  field_simp [hz₂, hHa, hlog_ne]
  ring

/-- Exact nonlinear current-potential relation across `[b, 1]`:
`(ln c₁^{b,r} - ln c₁^R) * (z₁ J₁ + z₂ J₂) = -z₁ z₂ (J₁ + J₂) * φ^{b,r}`. -/
theorem current_right_eq (hG : G.IsRegular) (hB : B.IsPhysical)
    (hu : IsGoverningSolution G B Q₀ u) :
    (Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R) * (B.z₁ * u.J₁ + B.z₂ * u.J₂) =
      -B.z₁ * B.z₂ * (u.J₁ + u.J₂) * u.φbr B.z₁ B.z₂ := by
  have hz₁ : B.z₁ ≠ 0 := hB.z₁_pos.ne'
  have hz₂ : B.z₂ ≠ 0 := hB.z₂_neg.ne
  have hH1b : G.cumInvArea 1 - G.cumInvArea G.b ≠ 0 :=
    (sub_pos.mpr (G.cumInvArea_b_lt_one hG)).ne'
  have hratio_pos : 0 < -(B.z₁ / B.z₂) :=
    neg_pos.mpr (div_neg_of_pos_of_neg hB.z₁_pos hB.z₂_neg)
  have hc₁R_pos : 0 < B.c₁R := B.c₁R_pos hB
  have hc₁br_pos : 0 < u.c₁br B.z₁ B.z₂ :=
    u.c₁br_pos hB.z₂_neg hB.z₁_pos hu.c₁b_pos hu.c₂b_pos
  have hlog_eq : Real.log (u.c₂br B.z₁ B.z₂) - Real.log B.c₂R =
      Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R := by
    rw [B.c₂R_eq_neg_div_mul_c₁R hz₁, u.c₂br_eq_neg_div_mul_c₁br hz₁ B.z₂,
      Real.log_mul hratio_pos.ne' hc₁br_pos.ne', Real.log_mul hratio_pos.ne' hc₁R_pos.ne']
    ring
  have hdiff_c : u.c₂br B.z₁ B.z₂ - B.c₂R = -(B.z₁ / B.z₂) * (u.c₁br B.z₁ B.z₂ - B.c₁R) := by
    rw [B.c₂R_eq_neg_div_mul_c₁R hz₁, u.c₂br_eq_neg_div_mul_c₁br hz₁ B.z₂]; ring
  have hlog_ne : Real.log (u.c₁br B.z₁ B.z₂) - Real.log B.c₁R ≠ 0 :=
    sub_ne_zero.mpr hu.log_c₁br_ne
  have hT := hu.totalFlux_eq_right hG hB
  conv_lhs => rw [hu.J₁_eq_right, hu.J₂_eq_right, hlog_eq, hdiff_c, B.φR_eq, sub_zero]
  rw [hT]
  field_simp [hz₂, hH1b, hlog_ne]
  ring

end IsGoverningSolution

/-! ### Zeroth-Order Closed-Form Expressions (Section 3.1) -/

/-- Convex-interpolated zeroth-order ionic charge scale `(1 - α) L + α R` at `x = a`. -/
def zerothScaleA (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (1 - G.alpha) * B.L + G.alpha * B.R

theorem zerothScaleA_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    zerothScaleA G B = (1 - G.alpha) * B.L + G.alpha * B.R := by rfl

/-- Convex-interpolated zeroth-order ionic charge scale `(1 - β) L + β R` at `x = b`. -/
def zerothScaleB (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (1 - G.beta) * B.L + G.beta * B.R

theorem zerothScaleB_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    zerothScaleB G B = (1 - G.beta) * B.L + G.beta * B.R := by rfl

/-- Strict positivity `0 < zerothScaleA G B` for regular `G` and physical `B`. -/
theorem zerothScaleA_pos {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) : 0 < zerothScaleA G B :=
  add_pos (mul_pos (G.one_sub_alpha_pos hG) hB.L_pos) (mul_pos (G.alpha_pos hG) hB.R_pos)

/-- Strict positivity `0 < zerothScaleB G B` for regular `G` and physical `B`. -/
theorem zerothScaleB_pos {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) : 0 < zerothScaleB G B :=
  add_pos (mul_pos (G.one_sub_beta_pos hG) hB.L_pos) (mul_pos (G.beta_pos hG) hB.R_pos)

/-- Difference identity
`zerothScaleA G B - zerothScaleB G B = (G.beta - G.alpha) * (B.L - B.R)`. -/
theorem zerothScaleA_sub_zerothScaleB (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    zerothScaleA G B - zerothScaleB G B = (G.beta - G.alpha) * (B.L - B.R) := by
  rw [zerothScaleA_def, zerothScaleB_def]; ring

/-- Closed-form zeroth-order governing solution state `u₀` at `Q₀ = 0`. -/
def zerothState (G : ChannelGeometry) (B : TwoSpeciesBoundary) : GoverningState where
  φa := ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V
  φb := ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V
  φam := ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V
  φbm := ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V
  c₁a := zerothScaleA G B / B.z₁
  c₂a := -zerothScaleA G B / B.z₂
  c₁b := zerothScaleB G B / B.z₁
  c₂b := -zerothScaleB G B / B.z₂
  y := (G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R))) *
    Real.log (zerothScaleA G B / zerothScaleB G B)
  J₁ := ((B.L - B.R) / (B.z₁ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
    (B.z₁ * B.V + Real.log B.L - Real.log B.R)
  J₂ := -((B.L - B.R) / (B.z₂ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
    (B.z₂ * B.V + Real.log B.L - Real.log B.R)

@[simp, grind =]
theorem zerothState_φa (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).φa =
      ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
  rfl

@[simp, grind =]
theorem zerothState_φb (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).φb =
      ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
  rfl

@[simp, grind =]
theorem zerothState_φam (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).φam =
      ((Real.log (zerothScaleA G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
  rfl

@[simp, grind =]
theorem zerothState_φbm (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).φbm =
      ((Real.log (zerothScaleB G B) - Real.log B.R) / (Real.log B.L - Real.log B.R)) * B.V := by
  rfl

@[simp, grind =]
theorem zerothState_c₁a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₁a = zerothScaleA G B / B.z₁ := by rfl

@[simp, grind =]
theorem zerothState_c₂a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₂a = -zerothScaleA G B / B.z₂ := by rfl

@[simp, grind =]
theorem zerothState_c₁b (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₁b = zerothScaleB G B / B.z₁ := by rfl

@[simp, grind =]
theorem zerothState_c₂b (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).c₂b = -zerothScaleB G B / B.z₂ := by rfl

@[simp, grind =]
theorem zerothState_y (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).y = (G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R))) *
      Real.log (zerothScaleA G B / zerothScaleB G B) := by rfl

@[simp, grind =]
theorem zerothState_J₁ (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).J₁ =
      ((B.L - B.R) / (B.z₁ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
        (B.z₁ * B.V + Real.log B.L - Real.log B.R) := by rfl

@[simp, grind =]
theorem zerothState_J₂ (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (zerothState G B).J₂ =
      -((B.L - B.R) / (B.z₂ * G.cumInvArea 1 * (Real.log B.L - Real.log B.R))) *
        (B.z₂ * B.V + Real.log B.L - Real.log B.R) := by rfl

/-! ### First-Order Parameters and Closed-Form State (`\eqref{AB-LR}`) -/

/-- Auxiliary geometric-bath parameter
`A(L, R) = -(β - α) (L - R)^2 / (((1 - α) L + α R) ((1 - β) L + β R) (ln L - ln R))`. -/
def paramA (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -((G.beta - G.alpha) * (B.L - B.R) ^ 2) /
    (zerothScaleA G B * zerothScaleB G B * (Real.log B.L - Real.log B.R))

theorem paramA_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    paramA G B = -((G.beta - G.alpha) * (B.L - B.R) ^ 2) /
      (zerothScaleA G B * zerothScaleB G B * (Real.log B.L - Real.log B.R)) := by rfl

/-- Auxiliary geometric-bath parameter
`B(L, R) = (1 / A) * ln (((1 - β) L + β R) / ((1 - α) L + α R))`. -/
def paramB (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (1 / paramA G B) * Real.log (zerothScaleB G B / zerothScaleA G B)

theorem paramB_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    paramB G B = (1 / paramA G B) * Real.log (zerothScaleB G B / zerothScaleA G B) := by rfl

/-- Voltage-to-log-concentration ratio `λ(L, R) = V / (ln L - ln R)`. -/
def paramLambda (B : TwoSpeciesBoundary) : ℝ :=
  B.V / (Real.log B.L - Real.log B.R)

theorem paramLambda_def (B : TwoSpeciesBoundary) :
    paramLambda B = B.V / (Real.log B.L - Real.log B.R) := by rfl

/-- Closed-form first-order governing coefficient state `u₁` in small permanent charge `Q₀`. -/
def firstState (G : ChannelGeometry) (B : TwoSpeciesBoundary) : GoverningState where
  φa := (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
      ((zerothState G B).c₁b - (zerothState G B).c₁a) *
      (Real.log B.c₁L - Real.log (zerothState G B).c₁a) /
      (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
        (Real.log B.c₁R - Real.log B.c₁L)) +
    1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) +
    (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) /
      ((B.z₁ - B.z₂) * (zerothState G B).c₁a)) * paramLambda B
  φb := (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
      ((zerothState G B).c₁b - (zerothState G B).c₁a) *
      (Real.log B.c₁R - Real.log (zerothState G B).c₁b) /
      (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
        (Real.log B.c₁R - Real.log B.c₁L)) +
    1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) +
    (B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) /
      ((B.z₁ - B.z₂) * (zerothState G B).c₁b)) * paramLambda B
  φam := (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
      ((zerothState G B).c₁b - (zerothState G B).c₁a) *
      (Real.log B.c₁L - Real.log (zerothState G B).c₁a) /
      (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
        (Real.log B.c₁R - Real.log B.c₁L)) +
    1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) +
    (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) /
      ((B.z₁ - B.z₂) * (zerothState G B).c₁a)) * paramLambda B +
    1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a)
  φbm := (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
      ((zerothState G B).c₁b - (zerothState G B).c₁a) *
      (Real.log B.c₁R - Real.log (zerothState G B).c₁b) /
      (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
        (Real.log B.c₁R - Real.log B.c₁L)) +
    1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) +
    (B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) /
      ((B.z₁ - B.z₂) * (zerothState G B).c₁b)) * paramLambda B +
    1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b)
  c₁a := B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
    1 / (2 * (B.z₁ - B.z₂))
  c₂a := B.z₁ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₂ - B.z₁) -
    1 / (2 * (B.z₂ - B.z₁))
  c₁b := B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) / (B.z₁ - B.z₂) -
    1 / (2 * (B.z₁ - B.z₂))
  c₂b := B.z₁ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) / (B.z₂ - B.z₁) -
    1 / (2 * (B.z₂ - B.z₁))
  y := ((1 - G.beta) * B.c₁L + G.alpha * B.c₁R) * ((zerothState G B).φa - (zerothState G B).φb) /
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
        (zerothState G B).c₁a * (zerothState G B).c₁b)
  J₁ := (paramA G B * (B.z₂ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
      ((B.z₁ - B.z₂) * G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) *
    (B.z₁ * B.V + Real.log B.L - Real.log B.R)
  J₂ := (paramA G B * (B.z₁ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
      ((B.z₂ - B.z₁) * G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) *
    (B.z₂ * B.V + Real.log B.L - Real.log B.R)

@[simp, grind =]
theorem firstState_φa (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).φa =
      (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
        ((zerothState G B).c₁b - (zerothState G B).c₁a) *
        (Real.log B.c₁L - Real.log (zerothState G B).c₁a) /
        (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
          (Real.log B.c₁R - Real.log B.c₁L)) +
      1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) +
      (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) /
        ((B.z₁ - B.z₂) * (zerothState G B).c₁a)) * paramLambda B := by rfl

@[simp, grind =]
theorem firstState_φb (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).φb =
      (1 + B.z₁ * paramLambda B) * (1 + B.z₂ * paramLambda B) *
        ((zerothState G B).c₁b - (zerothState G B).c₁a) *
        (Real.log B.c₁R - Real.log (zerothState G B).c₁b) /
        (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a * (zerothState G B).c₁b *
          (Real.log B.c₁R - Real.log B.c₁L)) +
      1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) +
      (B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) /
        ((B.z₁ - B.z₂) * (zerothState G B).c₁b)) * paramLambda B := by rfl

theorem firstState_φam (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).φam =
      (firstState G B).φa + 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) := by rfl

theorem firstState_φbm (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).φbm =
      (firstState G B).φb + 1 / (2 * B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) := by rfl

@[simp, grind =]
theorem firstState_c₁a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).c₁a =
      B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
        1 / (2 * (B.z₁ - B.z₂)) := by rfl

@[simp, grind =]
theorem firstState_c₂a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).c₂a =
      B.z₁ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₂ - B.z₁) -
        1 / (2 * (B.z₂ - B.z₁)) := by rfl

@[simp, grind =]
theorem firstState_c₁b (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).c₁b =
      B.z₂ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) / (B.z₁ - B.z₂) -
        1 / (2 * (B.z₁ - B.z₂)) := by rfl

@[simp, grind =]
theorem firstState_c₂b (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).c₂b =
      B.z₁ * (1 - G.beta) * ((zerothState G B).φa - (zerothState G B).φb) / (B.z₂ - B.z₁) -
        1 / (2 * (B.z₂ - B.z₁)) := by rfl

@[simp, grind =]
theorem firstState_y (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).y =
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
            (zerothState G B).c₁a * (zerothState G B).c₁b) := by rfl

@[simp, grind =]
theorem firstState_J₁ (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).J₁ =
      (paramA G B * (B.z₂ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
          ((B.z₁ - B.z₂) * G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) *
        (B.z₁ * B.V + Real.log B.L - Real.log B.R) := by rfl

@[simp, grind =]
theorem firstState_J₂ (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (firstState G B).J₂ =
      (paramA G B * (B.z₁ * (1 - paramB G B) * B.V + Real.log B.L - Real.log B.R) /
          ((B.z₂ - B.z₁) * G.cumInvArea 1 * (Real.log B.L - Real.log B.R) ^ 2)) *
        (B.z₂ * B.V + Real.log B.L - Real.log B.R) := by rfl

end Papers.arxiv_2312_16872

end

end
