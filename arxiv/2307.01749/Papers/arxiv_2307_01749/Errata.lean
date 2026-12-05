module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_01749.AugmentedSystem

/-!
# Counterexamples for Typographical Errors in `arXiv:2307.01749`

Formal, standard-Lean-axioms counterexamples witnessing the three typographical statement
discrepancies in `beck_lannes_weynans.tex` (`arXiv:2307.01749`):

1. **Appendix A.2 (L1249-1250)**: The literal display for `Q_±` writes `+ (1 / 2) ζ_±²` instead
   of `- (1 / 2) ζ_±²`, contradicting both the trace ODE (2.8) (L392-393) and the eliminated
   quadratic vector `Q̃` (L1287-1303).
2. **Appendix A.3, Remark `remcontrol` (L1415, L1417)**: The literal display for the control
   force `F_ext` writes `Q_δ` and `Q_i` without tildes instead of `Q̃_δ` and `Q̃_i`, contradicting
   the second row of the eliminated system (A.2).
3. **Section 4.3.1, Proposition 4.1 (L994, L997)**: The literal shifted arguments `ζ(x ∓ ℓ, t)`
   and `q(x ∓ ℓ, t)` invert the contact-point shift sign (as opposed to `x ± ℓ` in L1005-1007),
   violating the transmission condition `⟦q⟧ = 0` of eq. (4.9) (L978).

## Main declarations

- `quadVecLiteral`, `erratum_quadVec_sign_counterexample`, `erratum_quadVec_contradicts_trace_ode`
- `forcedControlForceLiteral`, `erratum_remcontrol_tilde_counterexample`
- `prop41LiteralQ`, `prop41LiteralQ_pos_shift`, `prop41LiteralQ_neg_shift`,
  `erratum_prop41_shift_counterexample`
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

/-! ### Erratum 1: Sign of `± (1/2) ζ_±²` in `Q_±` (Appendix A.2, L1249-1250) -/

/-- Literal quadratic vector from Appendix A.2 (L1245-1250), which prints `+ (1 / 2) ζ_±²` in
the last two entries instead of `- (1 / 2) ζ_±²`. -/
def quadVecLiteral (ℓ α' β hP hM qi δ' ζP ζM : ℝ) : Fin 4 → ℝ :=
  ![-α' * qi * δ' - (1 / (4 * ℓ)) * (((-ℓ * δ' + qi) / hP) ^ 2 - ((ℓ * δ' + qi) / hM) ^ 2),
    β * δ' ^ 2 + (1 / 2) * α' * qi ^ 2 +
      (1 / 4) * (((-ℓ * δ' + qi) / hP) ^ 2 + ((ℓ * δ' + qi) / hM) ^ 2),
    (1 / 2) * ζP ^ 2 - (1 / hP) * (-ℓ * δ' + qi) ^ 2,
    (1 / 2) * ζM ^ 2 - (1 / hM) * (ℓ * δ' + qi) ^ 2]

theorem quadVecLiteral_def (ℓ α' β hP hM qi δ' ζP ζM : ℝ) :
    quadVecLiteral ℓ α' β hP hM qi δ' ζP ζM =
      ![-α' * qi * δ' - (1 / (4 * ℓ)) * (((-ℓ * δ' + qi) / hP) ^ 2 - ((ℓ * δ' + qi) / hM) ^ 2),
        β * δ' ^ 2 + (1 / 2) * α' * qi ^ 2 +
          (1 / 4) * (((-ℓ * δ' + qi) / hP) ^ 2 + ((ℓ * δ' + qi) / hM) ^ 2),
        (1 / 2) * ζP ^ 2 - (1 / hP) * (-ℓ * δ' + qi) ^ 2,
        (1 / 2) * ζM ^ 2 - (1 / hM) * (ℓ * δ' + qi) ^ 2] := by rfl

/-- Counterexample showing that `quadVecLiteral` (Appendix A.2, L1249-1250) is inconsistent
with the eliminated system (A.2) (L1287): at `ℓ = 1, κ = 1, ε = 1, α' = 0, β = 0, δ = 0,
qi = 0, δ' = 0, ζP = 1, ζM = 0` (so `hP = 2 > 0`, `hM = 1 > 0`), the first component of
`E (-L + ε Q_lit + 0)` equals `-3 / 8`, whereas `-L̃ + ε Q̃ + 0` equals `-1 / 8 ≠ -3 / 8`. -/
theorem erratum_quadVec_sign_counterexample :
    let hP := waterDepth 1 1
    let hM := waterDepth 1 0
    let lhs := (elimMatrix 1 hP hM).mulVec
      (-linearVec 1 0 1 0 + (1 : ℝ) • quadVecLiteral 1 0 0 hP hM 0 0 1 0 + forcingVec 0 0 0)
    let rhs := -linearVecTilde 0 1 0 + (1 : ℝ) • quadVecTilde 1 0 0 hP hM 0 0 1 0 +
      forcingVecTilde 1 hP hM 0 0 0
    0 < hP ∧ 0 < hM ∧ lhs 0 = -3 / 8 ∧ rhs 0 = -1 / 8 ∧ lhs ≠ rhs := by
  dsimp only
  have hhP : waterDepth 1 1 = 2 := by rw [waterDepth_apply]; norm_num
  have hhM : waterDepth 1 0 = 1 := by rw [waterDepth_apply]; norm_num
  have hL0 : ((elimMatrix 1 (waterDepth 1 1) (waterDepth 1 0)).mulVec
      (-linearVec 1 0 1 0 + (1 : ℝ) • quadVecLiteral 1 0 0 (waterDepth 1 1) (waterDepth 1 0)
        0 0 1 0 + forcingVec 0 0 0)) 0 = -3 / 8 := by
    rw [hhP, hhM, Matrix.mulVec, dotProduct, Fin.sum_univ_four, elimMatrix_def, linearVec_def,
      quadVecLiteral_def, forcingVec_def]
    simp [jumpPair_apply, avgPair_apply]
    norm_num
  have hR0 : (-linearVecTilde 0 1 0 +
      (1 : ℝ) • quadVecTilde 1 0 0 (waterDepth 1 1) (waterDepth 1 0) 0 0 1 0 +
      forcingVecTilde 1 (waterDepth 1 1) (waterDepth 1 0) 0 0 0) 0 = -1 / 8 := by
    rw [hhP, hhM, linearVecTilde_def, quadVecTilde_def, forcingVecTilde_def]
    simp [jumpPair_apply, avgPair_apply]
    norm_num
  refine ⟨by linarith, by linarith, hL0, hR0, ?_⟩
  intro heq
  have h0 := congr_fun heq 0
  linarith

/-- At the same physical state (`ℓ = 1, κ = 1, ε = 1, qi = 0, δ' = 0, ζP = 1, ζM = 0,
qi' = 0, δ'' = 0, ζP'' = -3/2, ζM'' = 0, R_P = 0`), the right-contact trace ODE (2.8) (L392)
holds exactly, while row 3 of `M v + L = ε Q_lit + F` fails (`-1/2 ≠ 1/2`). -/
theorem erratum_quadVec_contradicts_trace_ode :
    let hP := waterDepth 1 1
    let hM := waterDepth 1 0
    ((-3 / 2 : ℝ) + (1 / 1 ^ 2) * 1 +
        (1 / 1 ^ 2) * ((1 / 2) * 1 ^ 2 + ((0 : ℝ) - 1 * 0) ^ 2 / hP) =
      (1 / 1 ^ 2) * 0 + (1 / 1) * ((0 : ℝ) - 1 * 0)) ∧
    ((couplingMatrix 1 1 1 1 hP hM).mulVec ![0, 0, -3 / 2, 0] + linearVec 1 0 1 0) 2 ≠
      ((1 : ℝ) • quadVecLiteral 1 0 0 hP hM 0 0 1 0 + forcingVec 0 0 0) 2 := by
  dsimp only
  have hhP : waterDepth 1 1 = 2 := by rw [waterDepth_apply]; norm_num
  have hhM : waterDepth 1 0 = 1 := by rw [waterDepth_apply]; norm_num
  constructor
  · rw [hhP]; norm_num
  · rw [hhP, hhM, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, couplingMatrix_def, linearVec_def, quadVecLiteral_def,
      forcingVec_def]
    simp
    norm_num

/-! ### Erratum 2: Missing Tildes in Remark `remcontrol` (Appendix A.3, L1415 & L1417) -/

/-- Literal external control force printed in Remark `remcontrol` (Appendix A.3, L1415-1418),
which uses the non-eliminated `quadVec` entries `Q_δ` and `Q_i` instead of `Q̃_δ` and `Q̃_i`. -/
def forcedControlForceLiteral (ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M : ℝ) : ℝ :=
  let hP := waterDepth ε ζP
  let hM := waterDepth ε ζM
  let a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
  let D := couplingDetD ℓ κ α τSq hP hM
  let q := quadVec ℓ α' β hP hM qi δ' ζP ζM
  δ - avgPair (R_P / hP) (R_M / hM) - ε * q 1 - (1 / 4) * (D / a) * δ'' -
    (1 / 2) * (κ / a) * jumpPair (1 / hP) (1 / hM) *
      (ε * q 0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ))

theorem forcedControlForceLiteral_def (ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M : ℝ) :
    forcedControlForceLiteral ℓ κ ε α α' β τSq δ δ' δ'' qi ζP ζM R_P R_M =
      let hP := waterDepth ε ζP
      let hM := waterDepth ε ζM
      let a := α + κ / ℓ * avgPair (1 / hP) (1 / hM)
      let D := couplingDetD ℓ κ α τSq hP hM
      let q := quadVec ℓ α' β hP hM qi δ' ζP ζM
      δ - avgPair (R_P / hP) (R_M / hM) - ε * q 1 - (1 / 4) * (D / a) * δ'' -
        (1 / 2) * (κ / a) * jumpPair (1 / hP) (1 / hM) *
          (ε * q 0 - jumpPair (R_P / hP) (R_M / hM) / (2 * ℓ)) := by rfl

/-- Counterexample showing that the literal formula of Remark `remcontrol` (L1415, L1417)
disagrees with the true control force required by eq. (A.2): at `ℓ = 1, κ = 1, ε = 1, α = 1,
α' = 0, β = 0, τSq = 1, δ = 0, δ' = 0, δ'' = 0, qi = 0, ζP = 1, ζM = 1, R_P = 0, R_M = 0`
(so `hP = hM = 2 > 0`), `forcedControlForceLiteral = 0` whereas `forcedControlForce = -1 / 4`.
Moreover, with `(qi', ζP'', ζM'') = (0, -3/2, -3/2)` solving the 3D forced system (A.6), the
4D system (A.2) holds for `F_ext = -1 / 4` and fails for `F_ext = 0`. -/
theorem erratum_remcontrol_tilde_counterexample :
    let hP := waterDepth 1 1
    let flit := forcedControlForceLiteral 1 1 1 1 0 0 1 0 0 0 0 1 1 0 0
    let ftrue := forcedControlForce 1 1 1 1 0 0 1 0 0 0 0 1 1 0 0
    0 < hP ∧ flit = 0 ∧ ftrue = -1 / 4 ∧ flit ≠ ftrue ∧
    ((couplingMatrixTilde 1 1 1 1 hP hP).mulVec ![0, 0, -3 / 2, -3 / 2] + linearVecTilde 0 1 1 =
      (1 : ℝ) • quadVecTilde 1 0 0 hP hP 0 0 1 1 + forcingVecTilde 1 hP hP ftrue 0 0) ∧
    ((couplingMatrixTilde 1 1 1 1 hP hP).mulVec ![0, 0, -3 / 2, -3 / 2] + linearVecTilde 0 1 1 ≠
      (1 : ℝ) • quadVecTilde 1 0 0 hP hP 0 0 1 1 + forcingVecTilde 1 hP hP flit 0 0) := by
  dsimp only
  have hhP : waterDepth 1 1 = 2 := by rw [waterDepth_apply]; norm_num
  have hlit : forcedControlForceLiteral 1 1 1 1 0 0 1 0 0 0 0 1 1 0 0 = 0 := by
    rw [forcedControlForceLiteral_def]
    dsimp only
    rw [hhP, quadVec_def]
    simp [avgPair_apply, jumpPair_apply]
  have htrue : forcedControlForce 1 1 1 1 0 0 1 0 0 0 0 1 1 0 0 = -1 / 4 := by
    rw [forcedControlForce_def]
    dsimp only
    rw [hhP, quadVecTilde_def]
    simp [avgPair_apply, jumpPair_apply]
    norm_num
  have ha : (1 : ℝ) + 1 / 1 * avgPair (1 / waterDepth 1 1) (1 / waterDepth 1 1) ≠ 0 := by
    rw [hhP, avgPair_apply]; norm_num
  have h3 : (forcedMatrixTilde 1 1 1 (waterDepth 1 1) (waterDepth 1 1)).mulVec
      ![0, -3 / 2, -3 / 2] = forcedRhs 1 1 1 0 0 0 0 1 1 0 0 := by
    have hrow3 : ∀ (u v : Fin 3 → ℝ), u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2; ext i; fin_cases i <;> assumption
    apply hrow3
    all_goals
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, forcedMatrixTilde_def, forcedRhs_def]
      dsimp only
      rw [hhP, quadVecTilde_def]
      simp [avgPair_apply, jumpPair_apply]
    all_goals norm_num
  have h4_true :
      (couplingMatrixTilde 1 1 1 1 (waterDepth 1 1) (waterDepth 1 1)).mulVec
          ![0, 0, -3 / 2, -3 / 2] + linearVecTilde 0 1 1 =
      (1 : ℝ) • quadVecTilde 1 0 0 (waterDepth 1 1) (waterDepth 1 1) 0 0 1 1 +
        forcingVecTilde 1 (waterDepth 1 1) (waterDepth 1 1)
          (forcedControlForce 1 1 1 1 0 0 1 0 0 0 0 1 1 0 0) 0 0 :=
    (forced_control_force_iff ha).mpr ⟨h3, rfl⟩
  have h4_lit_ne :
      (couplingMatrixTilde 1 1 1 1 (waterDepth 1 1) (waterDepth 1 1)).mulVec
          ![0, 0, -3 / 2, -3 / 2] + linearVecTilde 0 1 1 ≠
      (1 : ℝ) • quadVecTilde 1 0 0 (waterDepth 1 1) (waterDepth 1 1) 0 0 1 1 +
        forcingVecTilde 1 (waterDepth 1 1) (waterDepth 1 1)
          (forcedControlForceLiteral 1 1 1 1 0 0 1 0 0 0 0 1 1 0 0) 0 0 := by
    intro hbad
    have hEq := ((forced_control_force_iff ha).mp hbad).2
    linarith
  refine ⟨by linarith, hlit, htrue, by linarith, h4_true, h4_lit_ne⟩

/-! ### Erratum 3: Shifted Argument Sign in Proposition 4.1 (Section 4.3.1, L994 & L997) -/

/-- Literal discharge `q_lit(y, t)` defined by eq. (4.10) of Proposition 4.1 (L997) with the
printed argument `x ∓ ℓ` on `E_±`: on `y ≥ 0` (covering `E_+ = (ℓ, ∞)` and the right contact
point `y = ℓ`), setting `y = x - ℓ` gives `x = y + ℓ`; on `y < 0` (covering `E_- = (-∞, -ℓ)`
and the left contact point `y = -ℓ`), setting `y = x + ℓ` gives `x = y - ℓ`. -/
def prop41LiteralQ (ℓ k ω ζPc ζMc ζs qPs qMs qc y t : ℝ) : ℝ :=
  if 0 ≤ y then
    let x := y + ℓ
    (ω / 2) * ((ζPc + qc) * Real.cos (k * x - ω * t) - (ζPc - qc) * Real.cos (k * x + ω * t) +
      (ζs + qPs) * Real.sin (k * x - ω * t) - (ζs - qPs) * Real.sin (k * x + ω * t))
  else
    let x := y - ℓ
    (ω / 2) * ((ζMc + qc) * Real.cos (k * x - ω * t) - (ζMc - qc) * Real.cos (k * x + ω * t) +
      (ζs + qMs) * Real.sin (k * x - ω * t) - (ζs - qMs) * Real.sin (k * x + ω * t))

theorem prop41LiteralQ_def (ℓ k ω ζPc ζMc ζs qPs qMs qc y t : ℝ) :
    prop41LiteralQ ℓ k ω ζPc ζMc ζs qPs qMs qc y t =
      if 0 ≤ y then
        let x := y + ℓ
        (ω / 2) * ((ζPc + qc) * Real.cos (k * x - ω * t) - (ζPc - qc) * Real.cos (k * x + ω * t) +
          (ζs + qPs) * Real.sin (k * x - ω * t) - (ζs - qPs) * Real.sin (k * x + ω * t))
      else
        let x := y - ℓ
        (ω / 2) * ((ζMc + qc) * Real.cos (k * x - ω * t) - (ζMc - qc) * Real.cos (k * x + ω * t) +
          (ζs + qMs) * Real.sin (k * x - ω * t) - (ζs - qMs) * Real.sin (k * x + ω * t)) := by rfl

/-- On `x ≥ ℓ` (in particular whenever `x - ℓ ∈ E_+`), `prop41LiteralQ` satisfies the literal
printed formula for `q(x - ℓ, t)` in Proposition 4.1 (L997). -/
theorem prop41LiteralQ_pos_shift {ℓ x : ℝ} (hx : ℓ ≤ x) (k ω ζPc ζMc ζs qPs qMs qc t : ℝ) :
    prop41LiteralQ ℓ k ω ζPc ζMc ζs qPs qMs qc (x - ℓ) t =
      (ω / 2) * ((ζPc + qc) * Real.cos (k * x - ω * t) - (ζPc - qc) * Real.cos (k * x + ω * t) +
        (ζs + qPs) * Real.sin (k * x - ω * t) - (ζs - qPs) * Real.sin (k * x + ω * t)) := by
  rw [prop41LiteralQ_def]
  simp only [show (0 : ℝ) ≤ x - ℓ by linarith, ↓reduceIte]
  have hsub : x - ℓ + ℓ = x := by ring
  rw [hsub]

/-- On `x < -ℓ` (in particular whenever `x + ℓ ∈ E_-`), `prop41LiteralQ` satisfies the literal
printed formula for `q(x + ℓ, t)` in Proposition 4.1 (L997). -/
theorem prop41LiteralQ_neg_shift {ℓ x : ℝ} (hx : x < -ℓ) (k ω ζPc ζMc ζs qPs qMs qc t : ℝ) :
    prop41LiteralQ ℓ k ω ζPc ζMc ζs qPs qMs qc (x + ℓ) t =
      (ω / 2) * ((ζMc + qc) * Real.cos (k * x - ω * t) - (ζMc - qc) * Real.cos (k * x + ω * t) +
        (ζs + qMs) * Real.sin (k * x - ω * t) - (ζs - qMs) * Real.sin (k * x + ω * t)) := by
  rw [prop41LiteralQ_def]
  simp only [show ¬((0 : ℝ) ≤ x + ℓ) by linarith, ↓reduceIte]
  have hadd : x + ℓ - ℓ = x := by ring
  rw [hadd]

/-- Counterexample to the literal shift sign `q(x ∓ ℓ, t)` in Proposition 4.1 (L994, L997):
for `ℓ = 1, κ = 1, k = π / 4, ω = k / √(1 + k²)` (which satisfy `k ≠ 0`, `ω ≠ 0`, and the
dispersion relation `ω² = k² / (1 + κ² k²)`), and parameters
`(ζ_+^c, ζ_-^c, ζ^s, q_+^s, q_-^s, q^c) = (0, 0, 0, 1, 0, 0)` at `t = 0`, the contact-point
jump equals `q_lit(1, 0) - q_lit(-1, 0) = ω * sin(π / 2) = ω ≠ 0`, violating `⟦q⟧ = 0`
(eq. (4.9), L978). -/
theorem erratum_prop41_shift_counterexample :
    let k : ℝ := Real.pi / 4
    let ω : ℝ := k / Real.sqrt (1 + k ^ 2)
    k ≠ 0 ∧ ω ≠ 0 ∧ ω ^ 2 = k ^ 2 / (1 + 1 ^ 2 * k ^ 2) ∧
    jump 1 (fun y => prop41LiteralQ 1 k ω 0 0 0 1 0 0 y 0) = ω ∧
    jump 1 (fun y => prop41LiteralQ 1 k ω 0 0 0 1 0 0 y 0) ≠ 0 := by
  dsimp only
  set k : ℝ := Real.pi / 4
  set ω : ℝ := k / Real.sqrt (1 + k ^ 2)
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  have hdenom_pos : 0 < 1 + k ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + k ^ 2) := Real.sqrt_pos.mpr hdenom_pos
  have hω_pos : 0 < ω := div_pos hk_pos hsqrt_pos
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  have hdisp : ω ^ 2 = k ^ 2 / (1 + 1 ^ 2 * k ^ 2) := by
    dsimp only [ω]
    rw [div_pow, Real.sq_sqrt (le_of_lt hdenom_pos)]
    ring
  have hjump : jump 1 (fun y => prop41LiteralQ 1 k ω 0 0 0 1 0 0 y 0) = ω := by
    rw [jump_apply, prop41LiteralQ_def, prop41LiteralQ_def]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, show ¬((0 : ℝ) ≤ -1) by norm_num, ↓reduceIte]
    have harg : k * (1 + 1) = Real.pi / 2 := by dsimp only [k]; ring
    simp only [zero_add, sub_zero, mul_zero, add_zero, zero_sub, zero_mul]
    rw [harg, Real.sin_pi_div_two]
    ring
  exact ⟨hk_ne, hω_ne, hdisp, hjump, by rw [hjump]; exact hω_ne⟩

end Papers.arxiv_2307_01749
