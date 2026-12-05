module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini, "Secrecy Outage Probability
Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users", arXiv:2308.08811 (v1),
https://arxiv.org/abs/2308.08811v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08811/README.md. -/

public import PaperLib.Probability.Distributions.ExponentialThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases

/-!
# Downlink Untrusted NOMA Channel Model, Decoding Orders, and Power Allocation Bounds

Formalization of Sections II and III of Sapna Thapar, Insha Amin, Deepak Mishra, and Ravikant Saini,
*Secrecy Outage Probability Analysis for Downlink NOMA with Imperfect SIC at Untrusted Users*,
`arXiv:2308.08811v1`:

- **System model and Rayleigh fading power gains**: `Papers.arxiv_2308_08811.pathLossMean`,
  `Papers.arxiv_2308_08811.transmitSnr`, `Papers.arxiv_2308_08811.receivedSnr`,
  `Papers.arxiv_2308_08811.receivedSnrDb`, `Papers.arxiv_2308_08811.IsRayleighFading`, and
  `Papers.arxiv_2308_08811.isRayleighFading_of_properComplexGaussian`.
- **Decoding order matrices**: `Papers.arxiv_2308_08811.IsDecodingOrderMatrix` on
  `Matrix (Fin 2) (Fin 2) (Fin 2)`, inductive `Papers.arxiv_2308_08811.DecodingOrder` (`D₁`,
  `D₂`, `D₃`, `D₄`), `Papers.arxiv_2308_08811.DecodingOrder.toMatrix`,
  `Papers.arxiv_2308_08811.decodingOrderEquiv`, and cardinality
  `Papers.arxiv_2308_08811.card_decodingOrderMatrix` (`= 4`).
- **Linear imperfect-SIC SINRs, Shannon rates, secrecy rates, and optimality of `D₂`**:
  `Papers.arxiv_2308_08811.nomaSinr`, `Papers.arxiv_2308_08811.nomaDataRate`,
  `Papers.arxiv_2308_08811.secrecyRate₁`, `Papers.arxiv_2308_08811.secrecyRate₂`,
  `Papers.arxiv_2308_08811.secrecyRate₁_le_D₂`, and
  `Papers.arxiv_2308_08811.secrecyRate₂_le_D₂`.
- **Power allocation (PA) bounds for positive secrecy rates and linear-threshold reductions**:
  `Papers.arxiv_2308_08811.paLowerBound`, `Papers.arxiv_2308_08811.paUpperBound`,
  `Papers.arxiv_2308_08811.secrecyRate₁_pos_iff`,
  `Papers.arxiv_2308_08811.secrecyRate₂_pos_iff`,
  `Papers.arxiv_2308_08811.both_secrecyRates_pos_iff`,
  `Papers.arxiv_2308_08811.paLowerBound_pos_of_lt`,
  `Papers.arxiv_2308_08811.one_lt_paUpperBound_of_lt`,
  `Papers.arxiv_2308_08811.secrecyRate₁_D₂_lt_iff`,
  `Papers.arxiv_2308_08811.secrecyRate₂_D₂_lt_iff`,
  `Papers.arxiv_2308_08811.secrecyRate₁_D₁_lt_iff`, and
  `Papers.arxiv_2308_08811.secrecyRate₂_D₁_lt_iff`.

## Source correspondence

- `R1.tex`: Section II.A, Section II.B, and Section III.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder

namespace Papers.arxiv_2308_08811

/-! ### Section II.A: Channel Model, Path Loss, and SNR -/

/-- Path-loss mean parameter $\lambda_n = L_p d_n^{-e}$ for path-loss constant `Lp`,
base-station-to-user distance `d`, and path-loss exponent `e`. -/
def pathLossMean (Lp d e : ℝ) : ℝ := Lp * d ^ (-e)

theorem pathLossMean_def (Lp d e : ℝ) : pathLossMean Lp d e = Lp * d ^ (-e) := rfl

/-- Positivity of the path-loss mean parameter for `0 < Lp` and `0 < d`. -/
theorem pathLossMean_pos {Lp d : ℝ} (hLp : 0 < Lp) (hd : 0 < d) (e : ℝ) :
    0 < pathLossMean Lp d e := by
  rw [pathLossMean_def]
  positivity

/-- Increasing distance `d > 0` decreases the path-loss mean parameter `Lp * d ^ (-e)` when
`0 < Lp` and `0 < e`. -/
theorem antitoneOn_pathLossMean {Lp e : ℝ} (hLp : 0 < Lp) (he : 0 < e) :
    AntitoneOn (fun d : ℝ ↦ pathLossMean Lp d e) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hle
  dsimp only
  rw [pathLossMean_def, pathLossMean_def, Real.rpow_neg hd₁.le, Real.rpow_neg hd₂.le]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hd₁ e) ?_) hLp.le
  exact Real.rpow_le_rpow hd₁.le hle he.le

/-- Base-station transmit signal-to-noise ratio $\rho_t = P_t / \sigma^2$. -/
def transmitSnr (Pt σsq : ℝ) : ℝ := Pt / σsq

theorem transmitSnr_def (Pt σsq : ℝ) : transmitSnr Pt σsq = Pt / σsq := rfl

/-- Positivity of transmit SNR for positive transmit power `Pt` and noise variance `σsq`. -/
theorem transmitSnr_pos {Pt σsq : ℝ} (hPt : 0 < Pt) (hσ : 0 < σsq) :
    0 < transmitSnr Pt σsq :=
  div_pos hPt hσ

/-- Average received SNR $\rho_r = \rho_t \lambda$ at a user with mean channel power gain `lam`. -/
def receivedSnr (ρt lam : ℝ) : ℝ := ρt * lam

theorem receivedSnr_def (ρt lam : ℝ) : receivedSnr ρt lam = ρt * lam := rfl

/-- Average received SNR in decibels: $10 \log_{10}(\rho_t \lambda)$. -/
def receivedSnrDb (ρt lam : ℝ) : ℝ := 10 * Real.logb 10 (ρt * lam)

theorem receivedSnrDb_def (ρt lam : ℝ) : receivedSnrDb ρt lam = 10 * Real.logb 10 (ρt * lam) := rfl

/-- Recovering transmit SNR $\rho_t = \rho_r / \lambda$ from positive mean channel power gain
`lam`. -/
theorem transmitSnr_eq_receivedSnr_div (ρt : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ρt = receivedSnr ρt lam / lam := by
  rw [receivedSnr_def, mul_div_cancel_right₀ ρt hlam]

/-- Predicate stating that complex channel gain `h : Ω → ℂ` undergoes Rayleigh fading with
path-loss parameters `(Lp, d, e)`, so `‖h ω‖ ^ 2` has exponential law of rate
`(pathLossMean Lp d e)⁻¹`. -/
def IsRayleighFading {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → ℂ)
    (Lp d e : ℝ) : Prop :=
  HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure (pathLossMean Lp d e)⁻¹) P

@[simp]
theorem isRayleighFading_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → ℂ)
    (Lp d e : ℝ) :
    IsRayleighFading P h Lp d e ↔
      HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure (pathLossMean Lp d e)⁻¹) P :=
  Iff.rfl

/-- A centered proper complex Gaussian channel vector `Z : Ω → ι → ℂ` whose `i`-th diagonal
covariance entry has real part `pathLossMean Lp d e` induces Rayleigh fading on coordinate `i`. -/
theorem isRayleighFading_of_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (i : ι) {Lp d e : ℝ}
    (hvar : (C i i).re = pathLossMean Lp d e) (hpos : 0 < pathLossMean Lp d e) :
    IsRayleighFading P (fun ω ↦ Z ω i) Lp d e := by
  rw [isRayleighFading_def, ← hvar]
  exact hasLaw_normSq_properComplexGaussian hZ hC i (hvar ▸ hpos)

/-- A centered complex random variable whose real and imaginary parts are independent real Gaussians
of variance `pathLossMean Lp d e / 2` undergoes Rayleigh fading with parameters `(Lp, d, e)`. -/
theorem isRayleighFading_of_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → ℂ} {Lp d e : ℝ} (hpos : 0 < pathLossMean Lp d e)
    (hind : IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P)
    (hre : HasLaw (fun ω ↦ (h ω).re) (gaussianReal 0 (pathLossMean Lp d e / 2).toNNReal) P)
    (him : HasLaw (fun ω ↦ (h ω).im) (gaussianReal 0 (pathLossMean Lp d e / 2).toNNReal) P) :
    IsRayleighFading P h Lp d e := by
  rw [isRayleighFading_def]
  exact hasLaw_normSq_complexGaussian hpos hind hre him

/-! ### Section II.B: Decoding Orders for Two-User Untrusted NOMA -/

/-- A $2 \times 2$ matrix `D` over `Fin 2` is a decoding order matrix when each user `m : Fin 2`
(column `m`) decodes the two users' signals at distinct stages (`D 0 m ≠ D 1 m`). -/
def IsDecodingOrderMatrix (D : Matrix (Fin 2) (Fin 2) (Fin 2)) : Prop :=
  D 0 0 ≠ D 1 0 ∧ D 0 1 ≠ D 1 1

@[simp, grind =]
theorem isDecodingOrderMatrix_iff (D : Matrix (Fin 2) (Fin 2) (Fin 2)) :
    IsDecodingOrderMatrix D ↔ D 0 0 ≠ D 1 0 ∧ D 0 1 ≠ D 1 1 :=
  Iff.rfl

/-- Decidability of `IsDecodingOrderMatrix D` for $2 \times 2$ matrices over `Fin 2`. -/
instance instDecidableIsDecodingOrderMatrix (D : Matrix (Fin 2) (Fin 2) (Fin 2)) :
    Decidable (IsDecodingOrderMatrix D) :=
  inferInstanceAs (Decidable (D 0 0 ≠ D 1 0 ∧ D 0 1 ≠ D 1 1))

/-- The four possible two-user NOMA decoding orders $\mathbf{D}_1, \mathbf{D}_2, \mathbf{D}_3,
\mathbf{D}_4$. -/
inductive DecodingOrder : Type
  | D₁ : DecodingOrder
  | D₂ : DecodingOrder
  | D₃ : DecodingOrder
  | D₄ : DecodingOrder
  deriving DecidableEq, Repr

/-- `Fintype` enumeration of the four two-user NOMA decoding orders. -/
instance instFintypeDecodingOrder : Fintype DecodingOrder where
  elems := {.D₁, .D₂, .D₃, .D₄}
  complete o := by cases o <;> simp

/-- Canonical embedding of `DecodingOrder` into $2 \times 2$ decoding matrices over `Fin 2`, where
index `0` represents near user $U_1$ and index `1` represents far user $U_2$:
- `D₁`: `[2, 1; 2, 1]` (both users decode $U_2$ first, then $U_1$),
- `D₂`: `[2, 1; 1, 2]` (both users decode the other user first, then their own signal),
- `D₃`: `[1, 2; 2, 1]` (both users decode their own signal first, then the other user),
- `D₄`: `[1, 2; 1, 2]` (both users decode $U_1$ first, then $U_2$). -/
def DecodingOrder.toMatrix : DecodingOrder → Matrix (Fin 2) (Fin 2) (Fin 2)
  | .D₁ => Matrix.of fun k _ ↦ if k = 0 then 1 else 0
  | .D₂ => Matrix.of fun k m ↦ if k = m then 1 else 0
  | .D₃ => Matrix.of fun k m ↦ if k = m then 0 else 1
  | .D₄ => Matrix.of fun k _ ↦ if k = 0 then 0 else 1

@[simp]
theorem decodingOrder_D₁_apply (k m : Fin 2) :
    DecodingOrder.D₁.toMatrix k m = if k = 0 then 1 else 0 := rfl

@[simp]
theorem decodingOrder_D₂_apply (k m : Fin 2) :
    DecodingOrder.D₂.toMatrix k m = if k = m then 1 else 0 := rfl

@[simp]
theorem decodingOrder_D₃_apply (k m : Fin 2) :
    DecodingOrder.D₃.toMatrix k m = if k = m then 0 else 1 := rfl

@[simp]
theorem decodingOrder_D₄_apply (k m : Fin 2) :
    DecodingOrder.D₄.toMatrix k m = if k = 0 then 0 else 1 := rfl

/-- Every `DecodingOrder` maps to a valid $2 \times 2$ decoding order matrix. -/
theorem DecodingOrder.isDecodingOrderMatrix (o : DecodingOrder) :
    IsDecodingOrderMatrix o.toMatrix := by
  cases o <;> simp [isDecodingOrderMatrix_iff]

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  omega

/-- Explicit bijection between `DecodingOrder` and `{D : Matrix (Fin 2) (Fin 2) (Fin 2) //
IsDecodingOrderMatrix D}`. -/
def decodingOrderEquiv :
    DecodingOrder ≃ {D : Matrix (Fin 2) (Fin 2) (Fin 2) // IsDecodingOrderMatrix D} where
  toFun o := ⟨o.toMatrix, o.isDecodingOrderMatrix⟩
  invFun D :=
    if D.1 0 0 = 1 then
      if D.1 0 1 = 1 then DecodingOrder.D₁ else DecodingOrder.D₂
    else
      if D.1 0 1 = 1 then DecodingOrder.D₃ else DecodingOrder.D₄
  left_inv o := by
    cases o <;> rfl
  right_inv D := by
    rcases D with ⟨D, hD⟩
    rw [isDecodingOrderMatrix_iff] at hD
    ext k m
    fin_cases k <;> fin_cases m <;>
      rcases fin2_eq_zero_or_one (D 0 0) with h00 | h00 <;>
      rcases fin2_eq_zero_or_one (D 0 1) with h01 | h01 <;>
      rcases fin2_eq_zero_or_one (D 1 0) with h10 | h10 <;>
      rcases fin2_eq_zero_or_one (D 1 1) with h11 | h11 <;>
      simp_all

@[simp]
theorem decodingOrderEquiv_apply (o : DecodingOrder) :
    (decodingOrderEquiv o).1 = o.toMatrix := rfl

@[simp]
theorem decodingOrderEquiv_symm_apply
    (D : {D : Matrix (Fin 2) (Fin 2) (Fin 2) // IsDecodingOrderMatrix D}) :
    decodingOrderEquiv.symm D =
      if D.1 0 0 = 1 then
        if D.1 0 1 = 1 then DecodingOrder.D₁ else DecodingOrder.D₂
      else
        if D.1 0 1 = 1 then DecodingOrder.D₃ else DecodingOrder.D₄ := rfl

/-- Total count of valid two-user NOMA decoding orders is `4`. -/
theorem card_decodingOrderMatrix :
    Fintype.card {D : Matrix (Fin 2) (Fin 2) (Fin 2) // IsDecodingOrderMatrix D} = 4 := by
  rw [← Fintype.card_congr decodingOrderEquiv]
  rfl

/-! ### Section III: Linear Imperfect-SIC SINRs, Secrecy Rates, and Optimality of `D₂` -/

/-- Signal-to-interference-plus-noise ratio (SINR) $\Gamma_{nm}$ at receiver $U_m$ (`m : Fin 2`)
when decoding the signal of user $U_n$ (`n : Fin 2`) under decoding matrix `D`, near-user power
allocation `α`, residual interference factor `β`, transmit SNR `ρt`, and instantaneous channel
power gains `g₁ = |h₁|²` and `g₂ = |h₂|²`. -/
def nomaSinr (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) (n m : Fin 2) : ℝ :=
  let g : ℝ := if m = 0 then g₁ else g₂
  let p : ℝ := if n = 0 then α else 1 - α
  let pOther : ℝ := if n = 0 then 1 - α else α
  let ri : ℝ := if D 0 m = n then 1 else β
  (p * g) / (ri * pOther * g + 1 / ρt)

theorem nomaSinr_def (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) (n m : Fin 2) :
    nomaSinr D α β ρt g₁ g₂ n m =
      ((if n = 0 then α else 1 - α) * (if m = 0 then g₁ else g₂)) /
        ((if D 0 m = n then (1 : ℝ) else β) * (if n = 0 then 1 - α else α) *
          (if m = 0 then g₁ else g₂) + 1 / ρt) :=
  rfl

@[simp]
theorem nomaSinr_D₂_one_zero (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 1 0 =
      (1 - α) * g₁ / (α * g₁ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₂_zero_one (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 0 1 =
      α * g₂ / ((1 - α) * g₂ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₂_zero_zero (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 0 0 =
      α * g₁ / (β * (1 - α) * g₁ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₂_one_one (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 1 1 =
      (1 - α) * g₂ / (β * α * g₂ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₁_zero_zero (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₁.toMatrix α β ρt g₁ g₂ 0 0 =
      α * g₁ / (β * (1 - α) * g₁ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₁_zero_one (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₁.toMatrix α β ρt g₁ g₂ 0 1 =
      α * g₂ / (β * (1 - α) * g₂ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₁_one_zero (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₁.toMatrix α β ρt g₁ g₂ 1 0 =
      (1 - α) * g₁ / (α * g₁ + 1 / ρt) := by
  simp [nomaSinr_def]

@[simp]
theorem nomaSinr_D₁_one_one (α β ρt g₁ g₂ : ℝ) :
    nomaSinr DecodingOrder.D₁.toMatrix α β ρt g₁ g₂ 1 1 =
      (1 - α) * g₂ / (α * g₂ + 1 / ρt) := by
  simp [nomaSinr_def]

/-- Nonnegativity of `nomaSinr` on valid system parameters. -/
theorem nomaSinr_nonneg (D : Matrix (Fin 2) (Fin 2) (Fin 2)) {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (n m : Fin 2) :
    0 ≤ nomaSinr D α β ρt g₁ g₂ n m := by
  rw [nomaSinr_def]
  have hp : 0 ≤ if n = 0 then α else 1 - α := by split_ifs <;> linarith
  have hpO : 0 ≤ if n = 0 then 1 - α else α := by split_ifs <;> linarith
  have hg : 0 ≤ if m = 0 then g₁ else g₂ := by split_ifs <;> assumption
  have hri : 0 ≤ if D 0 m = n then (1 : ℝ) else β := by split_ifs <;> linarith
  positivity

/-- Positivity of `1 + nomaSinr` on valid system parameters. -/
theorem one_add_nomaSinr_pos (D : Matrix (Fin 2) (Fin 2) (Fin 2)) {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (n m : Fin 2) :
    0 < 1 + nomaSinr D α β ρt g₁ g₂ n m :=
  add_pos_of_pos_of_nonneg zero_lt_one (nomaSinr_nonneg D hα₀ hα₁ hβ hρ hg₁ hg₂ n m)

/-- Shannon data rate $R_{nm} = \log_2(1 + \Gamma_{nm})$ at user $U_m$ decoding user $U_n$. -/
def nomaDataRate (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) (n m : Fin 2) : ℝ :=
  Real.logb 2 (1 + nomaSinr D α β ρt g₁ g₂ n m)

theorem nomaDataRate_def (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) (n m : Fin 2) :
    nomaDataRate D α β ρt g₁ g₂ n m = Real.logb 2 (1 + nomaSinr D α β ρt g₁ g₂ n m) :=
  rfl

/-- Achievable secrecy rate $R_{s1} = R_{11} - R_{12}$ at near user $U_1$. -/
def secrecyRate₁ (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) : ℝ :=
  nomaDataRate D α β ρt g₁ g₂ 0 0 - nomaDataRate D α β ρt g₁ g₂ 0 1

theorem secrecyRate₁_def (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) :
    secrecyRate₁ D α β ρt g₁ g₂ =
      nomaDataRate D α β ρt g₁ g₂ 0 0 - nomaDataRate D α β ρt g₁ g₂ 0 1 :=
  rfl

/-- Achievable secrecy rate $R_{s2} = R_{22} - R_{21}$ at far user $U_2$. -/
def secrecyRate₂ (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) : ℝ :=
  nomaDataRate D α β ρt g₁ g₂ 1 1 - nomaDataRate D α β ρt g₁ g₂ 1 0

theorem secrecyRate₂_def (D : Matrix (Fin 2) (Fin 2) (Fin 2)) (α β ρt g₁ g₂ : ℝ) :
    secrecyRate₂ D α β ρt g₁ g₂ =
      nomaDataRate D α β ρt g₁ g₂ 1 1 - nomaDataRate D α β ρt g₁ g₂ 1 0 :=
  rfl

private lemma sinr_le_of_ri_ge {num ri₁ ri₂ pOther g invρ : ℝ}
    (hnum : 0 ≤ num) (hri₁ : 0 ≤ ri₁) (hri : ri₁ ≤ ri₂) (hpO : 0 ≤ pOther)
    (hg : 0 ≤ g) (hinv : 0 < invρ) :
    num / (ri₂ * pOther * g + invρ) ≤ num / (ri₁ * pOther * g + invρ) := by
  have hden₁ : 0 < ri₁ * pOther * g + invρ := by positivity
  refine div_le_div_of_nonneg_left hnum hden₁ ?_
  have hmul : ri₁ * pOther * g ≤ ri₂ * pOther * g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hri hpO) hg
  linarith

/-- Decoding order $\mathbf{D}_2$ maximizes the near-user secrecy rate $R_{s1}$ over every
decoding matrix `D` whenever `0 ≤ α ≤ 1`, `0 ≤ β ≤ 1`, `0 < ρt`, `0 ≤ g₁`, and `0 ≤ g₂`. -/
theorem secrecyRate₁_le_D₂ (D : Matrix (Fin 2) (Fin 2) (Fin 2)) {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    secrecyRate₁ D α β ρt g₁ g₂ ≤ secrecyRate₁ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ := by
  rw [secrecyRate₁_def, secrecyRate₁_def, nomaDataRate_def, nomaDataRate_def,
    nomaDataRate_def, nomaDataRate_def]
  have h1α : 0 ≤ 1 - α := by linarith
  have h11 : nomaSinr D α β ρt g₁ g₂ 0 0 ≤
      nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 0 0 := by
    rw [nomaSinr_D₂_zero_zero, nomaSinr_def]
    simp only [Fin.isValue, ↓reduceIte]
    refine sinr_le_of_ri_ge (mul_nonneg hα₀ hg₁) hβ₀ ?_ h1α hg₁ (one_div_pos.2 hρ)
    split_ifs <;> linarith
  have h12 : nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 0 1 ≤
      nomaSinr D α β ρt g₁ g₂ 0 1 := by
    rw [nomaSinr_D₂_zero_one, nomaSinr_def]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    refine le_of_eq_of_le (by ring) (sinr_le_of_ri_ge (ri₁ := if D 0 1 = 0 then (1 : ℝ) else β)
      (ri₂ := 1) (mul_nonneg hα₀ hg₂) ?_ ?_ h1α hg₂ (one_div_pos.2 hρ))
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  have hr11 : Real.logb 2 (1 + nomaSinr D α β ρt g₁ g₂ 0 0) ≤
      Real.logb 2 (1 + nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 0 0) :=
    Real.logb_le_logb_of_le (by norm_num)
      (one_add_nomaSinr_pos D hα₀ hα₁ hβ₀ hρ hg₁ hg₂ 0 0) (by linarith)
  have hr12 : Real.logb 2 (1 + nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 0 1) ≤
      Real.logb 2 (1 + nomaSinr D α β ρt g₁ g₂ 0 1) :=
    Real.logb_le_logb_of_le (by norm_num)
      (one_add_nomaSinr_pos DecodingOrder.D₂.toMatrix hα₀ hα₁ hβ₀ hρ hg₁ hg₂ 0 1) (by linarith)
  linarith

/-- Decoding order $\mathbf{D}_2$ maximizes the far-user secrecy rate $R_{s2}$ over every
decoding matrix `D` whenever `0 ≤ α ≤ 1`, `0 ≤ β ≤ 1`, `0 < ρt`, `0 ≤ g₁`, and `0 ≤ g₂`. -/
theorem secrecyRate₂_le_D₂ (D : Matrix (Fin 2) (Fin 2) (Fin 2)) {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    secrecyRate₂ D α β ρt g₁ g₂ ≤ secrecyRate₂ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ := by
  rw [secrecyRate₂_def, secrecyRate₂_def, nomaDataRate_def, nomaDataRate_def,
    nomaDataRate_def, nomaDataRate_def]
  have h1α : 0 ≤ 1 - α := by linarith
  have h22 : nomaSinr D α β ρt g₁ g₂ 1 1 ≤
      nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 1 1 := by
    rw [nomaSinr_D₂_one_one, nomaSinr_def]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    refine sinr_le_of_ri_ge (mul_nonneg h1α hg₂) hβ₀ ?_ hα₀ hg₂ (one_div_pos.2 hρ)
    split_ifs <;> linarith
  have h21 : nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 1 0 ≤
      nomaSinr D α β ρt g₁ g₂ 1 0 := by
    rw [nomaSinr_D₂_one_zero, nomaSinr_def]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    refine le_of_eq_of_le (by ring) (sinr_le_of_ri_ge (ri₁ := if D 0 0 = 1 then (1 : ℝ) else β)
      (ri₂ := 1) (mul_nonneg h1α hg₁) ?_ ?_ hα₀ hg₁ (one_div_pos.2 hρ))
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  have hr22 : Real.logb 2 (1 + nomaSinr D α β ρt g₁ g₂ 1 1) ≤
      Real.logb 2 (1 + nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 1 1) :=
    Real.logb_le_logb_of_le (by norm_num)
      (one_add_nomaSinr_pos D hα₀ hα₁ hβ₀ hρ hg₁ hg₂ 1 1) (by linarith)
  have hr21 : Real.logb 2 (1 + nomaSinr DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ 1 0) ≤
      Real.logb 2 (1 + nomaSinr D α β ρt g₁ g₂ 1 0) :=
    Real.logb_le_logb_of_le (by norm_num)
      (one_add_nomaSinr_pos DecodingOrder.D₂.toMatrix hα₀ hα₁ hβ₀ hρ hg₁ hg₂ 1 0) (by linarith)
  linarith

/-! ### Section III: Power Allocation Bounds for Positive Secrecy Rates -/

/-- Lower power-allocation threshold
$\frac{|h_1|^2 - |h_2|^2}{|h_1|^2 |h_2|^2 \rho_t (1 - \beta)}$ ensuring positive secrecy rate
for far user $U_2$ under $\mathbf{D}_2$. -/
def paLowerBound (β ρt g₁ g₂ : ℝ) : ℝ :=
  (g₁ - g₂) / (g₁ * g₂ * ρt * (1 - β))

theorem paLowerBound_def (β ρt g₁ g₂ : ℝ) :
    paLowerBound β ρt g₁ g₂ = (g₁ - g₂) / (g₁ * g₂ * ρt * (1 - β)) := rfl

/-- Upper power-allocation threshold
$1 + \frac{|h_1|^2 - |h_2|^2}{|h_1|^2 |h_2|^2 \rho_t (1 - \beta)}$ ensuring positive secrecy rate
for near user $U_1$ under $\mathbf{D}_2$. -/
def paUpperBound (β ρt g₁ g₂ : ℝ) : ℝ :=
  1 + (g₁ - g₂) / (g₁ * g₂ * ρt * (1 - β))

theorem paUpperBound_def (β ρt g₁ g₂ : ℝ) :
    paUpperBound β ρt g₁ g₂ = 1 + (g₁ - g₂) / (g₁ * g₂ * ρt * (1 - β)) := rfl

/-- Under strong-user ordering `g₂ < g₁` with `0 < g₂`, `0 < ρt`, and `β < 1`, the lower PA
threshold is strictly positive. -/
theorem paLowerBound_pos_of_lt {β ρt g₁ g₂ : ℝ} (hβ : β < 1) (hρ : 0 < ρt)
    (hg₂ : 0 < g₂) (hg : g₂ < g₁) :
    0 < paLowerBound β ρt g₁ g₂ := by
  rw [paLowerBound_def]
  have h1 : 0 < g₁ - g₂ := sub_pos.2 hg
  have h2 : 0 < 1 - β := sub_pos.2 hβ
  have hg₁ : 0 < g₁ := lt_trans hg₂ hg
  positivity

/-- Under strong-user ordering `g₂ < g₁` with `0 < g₂`, `0 < ρt`, and `β < 1`, the upper PA
threshold strictly exceeds `1`. -/
theorem one_lt_paUpperBound_of_lt {β ρt g₁ g₂ : ℝ} (hβ : β < 1) (hρ : 0 < ρt)
    (hg₂ : 0 < g₂) (hg : g₂ < g₁) :
    1 < paUpperBound β ρt g₁ g₂ := by
  rw [paUpperBound_def, ← paLowerBound_def]
  linarith [paLowerBound_pos_of_lt hβ hρ hg₂ hg]

/-- Exact characterization of positive near-user secrecy rate under $\mathbf{D}_2$:
$R_{s1} > 0 \iff \alpha < 1 + \frac{g_1 - g_2}{g_1 g_2 \rho_t (1 - \beta)}$. -/
theorem secrecyRate₁_pos_iff {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    0 < secrecyRate₁ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ ↔
      α < paUpperBound β ρt g₁ g₂ := by
  rw [secrecyRate₁_def, nomaDataRate_def, nomaDataRate_def, sub_pos,
    Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
      (one_add_nomaSinr_pos DecodingOrder.D₂.toMatrix hα₀.le hα₁.le hβ₀ hρ hg₁.le hg₂.le 0 1)
      (one_add_nomaSinr_pos DecodingOrder.D₂.toMatrix hα₀.le hα₁.le hβ₀ hρ hg₁.le hg₂.le 0 0)]
  simp only [add_lt_add_iff_left, nomaSinr_D₂_zero_one, nomaSinr_D₂_zero_zero]
  have hd1 : 0 < β * (1 - α) * g₁ + 1 / ρt := by positivity
  have hd2 : 0 < (1 - α) * g₂ + 1 / ρt := by positivity
  have hden : 0 < g₁ * g₂ * ρt * (1 - β) := by
    have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    positivity
  rw [div_lt_div_iff₀ hd2 hd1, paUpperBound_def, ← sub_lt_iff_lt_add', lt_div_iff₀ hden]
  have h_id : (α * g₁ * ((1 - α) * g₂ + 1 / ρt) - α * g₂ * (β * (1 - α) * g₁ + 1 / ρt)) * ρt =
      α * ((1 - α) * (g₁ * g₂ * ρt * (1 - β)) + (g₁ - g₂)) := by
    field_simp [hρ.ne']
    ring
  constructor
  · intro hlt
    have hmul : 0 < (α * g₁ * ((1 - α) * g₂ + 1 / ρt) -
        α * g₂ * (β * (1 - α) * g₁ + 1 / ρt)) * ρt :=
      mul_pos (sub_pos.2 hlt) hρ
    rw [h_id] at hmul
    nlinarith
  · intro hlt
    have hmul : 0 < α * ((1 - α) * (g₁ * g₂ * ρt * (1 - β)) + (g₁ - g₂)) :=
      mul_pos hα₀ (by linarith)
    rw [← h_id] at hmul
    nlinarith [mul_pos_iff.1 hmul]

/-- Exact characterization of positive far-user secrecy rate under $\mathbf{D}_2$:
$R_{s2} > 0 \iff \alpha > \frac{g_1 - g_2}{g_1 g_2 \rho_t (1 - \beta)}$. -/
theorem secrecyRate₂_pos_iff {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    0 < secrecyRate₂ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ ↔
      paLowerBound β ρt g₁ g₂ < α := by
  rw [secrecyRate₂_def, nomaDataRate_def, nomaDataRate_def, sub_pos,
    Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
      (one_add_nomaSinr_pos DecodingOrder.D₂.toMatrix hα₀.le hα₁.le hβ₀ hρ hg₁.le hg₂.le 1 0)
      (one_add_nomaSinr_pos DecodingOrder.D₂.toMatrix hα₀.le hα₁.le hβ₀ hρ hg₁.le hg₂.le 1 1)]
  simp only [add_lt_add_iff_left, nomaSinr_D₂_one_zero, nomaSinr_D₂_one_one]
  have hd1 : 0 < β * α * g₂ + 1 / ρt := by positivity
  have hd2 : 0 < α * g₁ + 1 / ρt := by positivity
  have hden : 0 < g₁ * g₂ * ρt * (1 - β) := by
    have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    positivity
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  rw [div_lt_div_iff₀ hd2 hd1, paLowerBound_def, div_lt_iff₀ hden]
  have h_id : ((1 - α) * g₂ * (α * g₁ + 1 / ρt) - (1 - α) * g₁ * (β * α * g₂ + 1 / ρt)) * ρt =
      (1 - α) * (α * (g₁ * g₂ * ρt * (1 - β)) - (g₁ - g₂)) := by
    field_simp [hρ.ne']
    ring
  constructor
  · intro hlt
    have hmul : 0 < ((1 - α) * g₂ * (α * g₁ + 1 / ρt) -
        (1 - α) * g₁ * (β * α * g₂ + 1 / ρt)) * ρt :=
      mul_pos (sub_pos.2 hlt) hρ
    rw [h_id] at hmul
    nlinarith
  · intro hlt
    have hmul : 0 < (1 - α) * (α * (g₁ * g₂ * ρt * (1 - β)) - (g₁ - g₂)) :=
      mul_pos h1α (by linarith)
    rw [← h_id] at hmul
    nlinarith [mul_pos_iff.1 hmul]

/-- Joint positive secrecy rate feasibility condition for both users under $\mathbf{D}_2$:
$R_{s1} > 0 \land R_{s2} > 0 \iff \mathrm{paLowerBound} < \alpha < \mathrm{paUpperBound}$. -/
theorem both_secrecyRates_pos_iff {α β ρt g₁ g₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hρ : 0 < ρt) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    (0 < secrecyRate₁ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ ∧
      0 < secrecyRate₂ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂) ↔
      (paLowerBound β ρt g₁ g₂ < α ∧ α < paUpperBound β ρt g₁ g₂) := by
  rw [secrecyRate₁_pos_iff hα₀ hα₁ hβ₀ hβ₁ hρ hg₁ hg₂,
    secrecyRate₂_pos_iff hα₀ hα₁ hβ₀ hβ₁ hρ hg₁ hg₂, and_comm]

/-! ### Linear-Threshold Equivalences for Outage Events -/

private lemma div_div_div_eq_mul {p q r s : ℝ} (hq : q ≠ 0) (hs : s ≠ 0) :
    (p / q) / (r / s) = (p * s) / (q * r) := by
  field_simp

private lemma secrecyRate_lt_iff_ratio_lt {Γ₁ Γ₂ rth : ℝ} (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) :
    Real.logb 2 (1 + Γ₁) - Real.logb 2 (1 + Γ₂) < rth ↔
      (1 + Γ₁) / (1 + Γ₂) < (2 : ℝ) ^ rth := by
  have h1 : 0 < 1 + Γ₁ := by linarith
  have h2 : 0 < 1 + Γ₂ := by linarith
  rw [← Real.logb_div h1.ne' h2.ne',
    Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (div_pos h1 h2)]

private lemma lt_iff_of_sq_mul_sub_eq {A B C D ρ : ℝ} (hρ : 0 < ρ)
    (h_diff : (B - A) * ρ ^ 2 = D - C) :
    A < B ↔ C < D := by
  constructor
  · intro hlt
    have hmul : 0 < (B - A) * ρ ^ 2 := mul_pos (sub_pos.2 hlt) (sq_pos_of_pos hρ)
    linarith
  · intro hlt
    have hmul : 0 < (B - A) * ρ ^ 2 := by linarith
    have hsub : 0 < B - A := (mul_pos_iff.1 hmul).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_lt.2 (sq_nonneg ρ)))
    linarith

/-- Linear-threshold form of the near-user outage event $R_{s1} < R_{s1}^{th}$ under
$\mathbf{D}_2$, matching the denominator $D_1$ and numerator $N_1$ of Section IV. -/
theorem secrecyRate₁_D₂_lt_iff {α β ρt g₁ g₂ rth₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    secrecyRate₁ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ < rth₁ ↔
      g₁ * (α * ρt * ((1 - α) * g₂ * ρt + 1) -
        ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * g₂ * ρt + 1) * β * (1 - α) * ρt -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * g₂) <
        ((2 : ℝ) ^ rth₁ - 1) * ((1 - α) * g₂ * ρt + 1) + α * g₂ * ρt * (2 : ℝ) ^ rth₁ := by
  rw [secrecyRate₁_def, nomaDataRate_def, nomaDataRate_def,
    secrecyRate_lt_iff_ratio_lt
      (nomaSinr_nonneg DecodingOrder.D₂.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 0 0)
      (nomaSinr_nonneg DecodingOrder.D₂.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 0 1)]
  simp only [nomaSinr_D₂_zero_zero, nomaSinr_D₂_zero_one]
  have hd1 : 0 < β * (1 - α) * g₁ + 1 / ρt := by positivity
  have hd2 : 0 < (1 - α) * g₂ + 1 / ρt := by positivity
  have hd3 : 0 < g₂ + 1 / ρt := by positivity
  have h1 : 1 + α * g₁ / (β * (1 - α) * g₁ + 1 / ρt) =
      (α * g₁ + β * (1 - α) * g₁ + 1 / ρt) / (β * (1 - α) * g₁ + 1 / ρt) := by
    field_simp [hd1.ne']
    ring
  have h2 : 1 + α * g₂ / ((1 - α) * g₂ + 1 / ρt) =
      (g₂ + 1 / ρt) / ((1 - α) * g₂ + 1 / ρt) := by
    field_simp [hd2.ne']
    ring
  rw [h1, h2, div_div_div_eq_mul hd1.ne' hd2.ne', div_lt_iff₀ (mul_pos hd1 hd3)]
  refine lt_iff_of_sq_mul_sub_eq hρ ?_
  field_simp [hρ.ne']
  ring

/-- Linear-threshold form of the far-user outage event $R_{s2} < R_{s2}^{th}$ under
$\mathbf{D}_2$, matching the denominator $D_2$ and numerator $N_2$ of Section IV. -/
theorem secrecyRate₂_D₂_lt_iff {α β ρt g₁ g₂ rth₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    secrecyRate₂ DecodingOrder.D₂.toMatrix α β ρt g₁ g₂ < rth₂ ↔
      g₂ * ((1 - α) * ρt * (α * g₁ * ρt + 1) -
        ((2 : ℝ) ^ rth₂ - 1) * (α * g₁ * ρt + 1) * β * α * ρt -
        (2 : ℝ) ^ rth₂ * β * α * (1 - α) * ρt ^ 2 * g₁) <
        ((2 : ℝ) ^ rth₂ - 1) * (α * g₁ * ρt + 1) + (1 - α) * g₁ * ρt * (2 : ℝ) ^ rth₂ := by
  rw [secrecyRate₂_def, nomaDataRate_def, nomaDataRate_def,
    secrecyRate_lt_iff_ratio_lt
      (nomaSinr_nonneg DecodingOrder.D₂.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 1 1)
      (nomaSinr_nonneg DecodingOrder.D₂.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 1 0)]
  simp only [nomaSinr_D₂_one_one, nomaSinr_D₂_one_zero]
  have hd1 : 0 < β * α * g₂ + 1 / ρt := by positivity
  have hd2 : 0 < α * g₁ + 1 / ρt := by positivity
  have hd3 : 0 < g₁ + 1 / ρt := by positivity
  have h1 : 1 + (1 - α) * g₂ / (β * α * g₂ + 1 / ρt) =
      ((1 - α) * g₂ + β * α * g₂ + 1 / ρt) / (β * α * g₂ + 1 / ρt) := by
    field_simp [hd1.ne']
    ring
  have h2 : 1 + (1 - α) * g₁ / (α * g₁ + 1 / ρt) =
      (g₁ + 1 / ρt) / (α * g₁ + 1 / ρt) := by
    field_simp [hd2.ne']
    ring
  rw [h1, h2, div_div_div_eq_mul hd1.ne' hd2.ne', div_lt_iff₀ (mul_pos hd1 hd3)]
  refine lt_iff_of_sq_mul_sub_eq hρ ?_
  field_simp [hρ.ne']
  ring

/-- Linear-threshold form of the near-user outage event $R_{s1} < R_{s1}^{th}$ under
conventional decoding order $\mathbf{D}_1$ (`[C]`). -/
theorem secrecyRate₁_D₁_lt_iff {α β ρt g₁ g₂ rth₁ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    secrecyRate₁ DecodingOrder.D₁.toMatrix α β ρt g₁ g₂ < rth₁ ↔
      g₁ * (α * ρt * (β * (1 - α) * g₂ * ρt + 1) -
        ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * g₂ * ρt + 1) * β * (1 - α) * ρt -
        (2 : ℝ) ^ rth₁ * β * α * (1 - α) * ρt ^ 2 * g₂) <
        ((2 : ℝ) ^ rth₁ - 1) * (β * (1 - α) * g₂ * ρt + 1) + α * g₂ * ρt * (2 : ℝ) ^ rth₁ := by
  rw [secrecyRate₁_def, nomaDataRate_def, nomaDataRate_def,
    secrecyRate_lt_iff_ratio_lt
      (nomaSinr_nonneg DecodingOrder.D₁.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 0 0)
      (nomaSinr_nonneg DecodingOrder.D₁.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 0 1)]
  simp only [nomaSinr_D₁_zero_zero, nomaSinr_D₁_zero_one]
  have hd1 : 0 < β * (1 - α) * g₁ + 1 / ρt := by positivity
  have hd2 : 0 < β * (1 - α) * g₂ + 1 / ρt := by positivity
  have hd3 : 0 < α * g₂ + β * (1 - α) * g₂ + 1 / ρt := by positivity
  have h1 : 1 + α * g₁ / (β * (1 - α) * g₁ + 1 / ρt) =
      (α * g₁ + β * (1 - α) * g₁ + 1 / ρt) / (β * (1 - α) * g₁ + 1 / ρt) := by
    field_simp [hd1.ne']
    ring
  have h2 : 1 + α * g₂ / (β * (1 - α) * g₂ + 1 / ρt) =
      (α * g₂ + β * (1 - α) * g₂ + 1 / ρt) / (β * (1 - α) * g₂ + 1 / ρt) := by
    field_simp [hd2.ne']
    ring
  rw [h1, h2, div_div_div_eq_mul hd1.ne' hd2.ne', div_lt_iff₀ (mul_pos hd1 hd3)]
  refine lt_iff_of_sq_mul_sub_eq hρ ?_
  field_simp [hρ.ne']
  ring

/-- Linear-threshold form of the far-user outage event $R_{s2} < R_{s2}^{th}$ under
conventional decoding order $\mathbf{D}_1$ (`[C]`). -/
theorem secrecyRate₂_D₁_lt_iff {α β ρt g₁ g₂ rth₂ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β) (hρ : 0 < ρt) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    secrecyRate₂ DecodingOrder.D₁.toMatrix α β ρt g₁ g₂ < rth₂ ↔
      g₂ * ((1 - α) * ρt * (α * g₁ * ρt + 1) -
        ((2 : ℝ) ^ rth₂ - 1) * (α * g₁ * ρt + 1) * α * ρt -
        (2 : ℝ) ^ rth₂ * α * (1 - α) * ρt ^ 2 * g₁) <
        ((2 : ℝ) ^ rth₂ - 1) * (α * g₁ * ρt + 1) + (1 - α) * g₁ * ρt * (2 : ℝ) ^ rth₂ := by
  rw [secrecyRate₂_def, nomaDataRate_def, nomaDataRate_def,
    secrecyRate_lt_iff_ratio_lt
      (nomaSinr_nonneg DecodingOrder.D₁.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 1 1)
      (nomaSinr_nonneg DecodingOrder.D₁.toMatrix hα₀ hα₁ hβ hρ hg₁ hg₂ 1 0)]
  simp only [nomaSinr_D₁_one_one, nomaSinr_D₁_one_zero]
  have hd1 : 0 < α * g₂ + 1 / ρt := by positivity
  have hd2 : 0 < α * g₁ + 1 / ρt := by positivity
  have hd3 : 0 < g₁ + 1 / ρt := by positivity
  have h1 : 1 + (1 - α) * g₂ / (α * g₂ + 1 / ρt) = (g₂ + 1 / ρt) / (α * g₂ + 1 / ρt) := by
    field_simp [hd1.ne']
    ring
  have h2 : 1 + (1 - α) * g₁ / (α * g₁ + 1 / ρt) = (g₁ + 1 / ρt) / (α * g₁ + 1 / ρt) := by
    field_simp [hd2.ne']
    ring
  rw [h1, h2, div_div_div_eq_mul hd1.ne' hd2.ne', div_lt_iff₀ (mul_pos hd1 hd3)]
  refine lt_iff_of_sq_mul_sub_eq hρ ?_
  field_simp [hρ.ne']
  ring

end Papers.arxiv_2308_08811
