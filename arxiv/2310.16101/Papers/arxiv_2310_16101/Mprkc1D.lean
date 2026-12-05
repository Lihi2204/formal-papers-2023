module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.TemporalQuad1D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# 1D `MPRKC` and `MPRKC-Trap` Schemes: Truncation Error, Lemma 1, and Eq. `(15a)` Erratum

Formalizes the `MPRKC` and `MPRKC-Trap` subsection of Section 2.2.3 (`paper.tex:1126-1305`) of
`arXiv:2310.16101v1` (*Accuracy analysis for explicit-implicit finite volume schemes on cut cell
meshes* by Sandra May and Fabian Laakmann) under standard Lean axioms:

1. **1D `MPRKC` and `MPRKC-Trap` operators** (`paper.tex:1139-1275`): two-stage MUSCL-predictor /
   explicit-trapezoidal-corrector scheme `(15a)-(16)` and flux-bounded `MPRKC-Trap`
   (`Fig: MPRKC-Trap`, implicit Trapezoidal edges `i ∈ {-3, ..., 2}`).
2. **Uniform $O(h^3)$ one-step truncation error**: proven for both fully explicit `MPRKC`
   (`abs_mprkcOneStepError1D_le`) and mixed `MPRKC-Trap` (`abs_mprkcTrapOneStepError1D_le`) on
   $C^3$ advection solutions.
3. **Lemma 1 (algebraic von Neumann stability)** (`paper.tex:1156-1163`): exact 29-term
   positive-coefficient Bernstein decomposition `mprkcBernsteinQ` of `1 - |G|^2`, establishing
   `|G(λ, θ)| ≤ 1` for all `θ` if and only if `0 ≤ λ ≤ 1`.
4. **Source erratum witness for literal Eq. `(15a)`** (`paper.tex:1142`): formalizes the literal
   printed predictor `F_{i+1/2}^M - F_{i+1/2}^M = 0` (`S^{(1)} = S^n`), proving second-order
   truncation error `-(λ h)^2` on `s_0(x) = x^2` and unconditional instability for every `λ > 0`.

## Main declarations

- `Papers.arxiv_2310_16101.mprkcPredictor1D`, `mprkcFluxET1D`, `mprkcStep1D`,
  `mprkcOneStepError1D`, `mprkcTrapFlux1D`, `mprkcTrapPhi1D`, `mprkcTrapOneStepError1D`
- `Papers.arxiv_2310_16101.abs_mprkcOneStepError1D_le`, `abs_mprkcTrapOneStepError1D_le`
- `Papers.arxiv_2310_16101.mprkcAmpFactor`, `mprkcStep1D_fourierMode`, `mprkcBernsteinQ`,
  `one_sub_normSq_mprkcAmpFactor`, `norm_mprkcAmpFactor_le_one`,
  `norm_mprkcAmpFactor_pi_div_two_lt_one`, `mprkcAmpFactor_stable_iff`,
  `mprkcAmpFactor_stable_iff_of_pos`
- `Papers.arxiv_2310_16101.mprkcPredictorLiteralTypo1D`, `mprkcPredictorLiteralTypo1D_eq_self`,
  `mprkcFluxETLiteralTypo1D`, `mprkcStepLiteralTypo1D`, `mprkcOneStepErrorLiteralTypo1D`,
  `mprkcOneStepErrorLiteralTypo1D_sq`, `mprkcLiteralTypoAmpFactor`,
  `exists_one_lt_norm_mprkcLiteralTypoAmpFactor`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{eq: MPRKC}`, `\label{eq: flux explicit}` (L1139-1149): `MPRKC` predictor/corrector.
  - Lemma 1 (L1156-1163): `mprkcAmpFactor_stable_iff`, `mprkcAmpFactor_stable_iff_of_pos`.
  - `\label{Fig: MPRKC-Trap}` (L1166-1275): `mprkcTrapFlux1D`, `abs_mprkcTrapOneStepError1D_le`.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume

/-! ### 1. `MPRKC` and `MPRKC-Trap` Operators -/

/-- Intended MUSCL predictor stage $S_i^{(1)} = S_i^n - \frac{\Delta t}{h}
(F_{i+1/2}^{n+1/2, M} - F_{i-1/2}^{n+1/2, M})$ (`paper.tex:1142`). -/
noncomputable def mprkcPredictor1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) * (musclFlux1D u lam 1 h slope Sn i - musclFlux1D u lam 1 h slope Sn (i - 1))

theorem mprkcPredictor1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn : ℤ → ℝ) (i : ℤ) :
    mprkcPredictor1D u dt lam h slope Sn i =
      Sn i - (dt / h) *
        (musclFlux1D u lam 1 h slope Sn i - musclFlux1D u lam 1 h slope Sn (i - 1)) := by rfl

/-- Explicit-trapezoidal corrector flux $F_{i+1/2}^{n+1/2, ET}$ (`paper.tex:1148`). -/
noncomputable def mprkcFluxET1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  let S1 := mprkcPredictor1D u dt lam h slope Sn
  (u / 2) * (Sn i + slope Sn i * (h / 2) + S1 i + slope S1 i * (h / 2))

theorem mprkcFluxET1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn : ℤ → ℝ) (i : ℤ) :
    mprkcFluxET1D u dt lam h slope Sn i =
      let S1 := mprkcPredictor1D u dt lam h slope Sn
      (u / 2) * (Sn i + slope Sn i * (h / 2) + S1 i + slope S1 i * (h / 2)) := by rfl

/-- Fully explicit `MPRKC` one-step update (`paper.tex:1143`). -/
noncomputable def mprkcStep1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) *
    (mprkcFluxET1D u dt lam h slope Sn i - mprkcFluxET1D u dt lam h slope Sn (i - 1))

theorem mprkcStep1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn : ℤ → ℝ) (i : ℤ) :
    mprkcStep1D u dt lam h slope Sn i =
      Sn i - (dt / h) *
        (mprkcFluxET1D u dt lam h slope Sn i - mprkcFluxET1D u dt lam h slope Sn (i - 1)) := by rfl

/-- One-step truncation error for fully explicit `MPRKC`. -/
noncomputable def mprkcOneStepError1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  mprkcStep1D u dt lam h slope Sn i - Snp1 i

theorem mprkcOneStepError1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    mprkcOneStepError1D u dt lam h slope Sn Snp1 i =
      mprkcStep1D u dt lam h slope Sn i - Snp1 i := by rfl

/-- Flux-bounded `MPRKC-Trap` flux (`Fig: MPRKC-Trap`, `paper.tex:1172-1272`): implicit
Trapezoidal flux on edges $i \in \{-3, \ldots, 2\}$ (enclosing cells $-3, \ldots, 3$) and explicit
`ET` flux elsewhere. -/
noncomputable def mprkcTrapFlux1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  if -3 ≤ i ∧ i ≤ 2 then trapFlux1D u 1 h slope Sn Snp1 i
  else mprkcFluxET1D u dt lam h slope Sn i

theorem mprkcTrapFlux1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    mprkcTrapFlux1D u dt lam h slope Sn Snp1 i =
      if -3 ≤ i ∧ i ≤ 2 then trapFlux1D u 1 h slope Sn Snp1 i
      else mprkcFluxET1D u dt lam h slope Sn i := by rfl

/-- Mixed `MPRKC-Trap` update operator on $\alpha = 1$. -/
noncomputable def mprkcTrapPhi1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) *
    (mprkcTrapFlux1D u dt lam h slope Sn Snp1 i - mprkcTrapFlux1D u dt lam h slope Sn Snp1 (i - 1))

theorem mprkcTrapPhi1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    mprkcTrapPhi1D u dt lam h slope Sn Snp1 i =
      Sn i - (dt / h) *
        (mprkcTrapFlux1D u dt lam h slope Sn Snp1 i -
          mprkcTrapFlux1D u dt lam h slope Sn Snp1 (i - 1)) := by rfl

/-- One-step truncation error for mixed `MPRKC-Trap` on $\alpha = 1$ (`paper.tex:1273-1275`). -/
noncomputable def mprkcTrapOneStepError1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  mprkcTrapPhi1D u dt lam h slope Sn Snp1 i - Snp1 i

theorem mprkcTrapOneStepError1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    mprkcTrapOneStepError1D u dt lam h slope Sn Snp1 i =
      mprkcTrapPhi1D u dt lam h slope Sn Snp1 i - Snp1 i := by rfl

/-! ### 2. Uniform $O(h^3)$ One-Step Truncation Error -/

private theorem mprkcFluxET_add (u dt lam h : ℝ) (U₁ U₂ : ℤ → ℝ) (k : ℤ) :
    mprkcFluxET1D u dt lam h (centralDiff h) (U₁ + U₂) k =
      mprkcFluxET1D u dt lam h (centralDiff h) U₁ k +
        mprkcFluxET1D u dt lam h (centralDiff h) U₂ k := by
  have hpred : mprkcPredictor1D u dt lam h (centralDiff h) (U₁ + U₂) =
      mprkcPredictor1D u dt lam h (centralDiff h) U₁ +
        mprkcPredictor1D u dt lam h (centralDiff h) U₂ := by
    ext m
    simp only [mprkcPredictor1D_def, musclFlux1D_def, centralDiff_def, smul_eq_mul, Pi.add_apply]
    ring
  simp only [mprkcFluxET1D_def, hpred, centralDiff_def, smul_eq_mul, Pi.add_apply]; ring

private theorem mprkcFluxET1D_quad {u dt lam h : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hdt : dt = lam * h / u) (a₀ a₁ a₂ : ℝ) (i k : ℤ) :
    let z₀ := ((i : ℝ) + 1 / 2) * h
    let p := fun x ↦ a₀ + a₁ * (x - z₀) + a₂ * (x - z₀) ^ 2
    mprkcFluxET1D u dt lam h (centralDiff h) (cutCellAverage 1 h p) k =
      quadExactFlux u lam h a₀ a₁ a₂ i k := by
  intro z₀ p
  have hSn : ∀ j : ℤ, cutCellAverage 1 h p j =
      a₀ + a₁ * ((j - i : ℝ) * h) + a₂ * (((j - i : ℝ) * h) ^ 2 + h ^ 2 / 12) := fun j ↦ by
    have hq := quad_cellAvg_shift a₀ a₁ a₂ hh 0 i j
    simp only [sub_zero] at hq; rw [hq]
  have hS1 : ∀ j : ℤ, mprkcPredictor1D u dt lam h (centralDiff h) (cutCellAverage 1 h p) j =
      a₀ + a₁ * (((j - i : ℝ) - lam) * h) +
      a₂ * ((((j - i : ℝ) - lam) * h) ^ 2 + h ^ 2 / 12) := fun j ↦ by
    simp only [mprkcPredictor1D_def, musclFlux1D_def, cutCellWidth_one, centralDiff_def,
      smul_eq_mul]
    rw [hdt, hSn j, hSn (j + 1), hSn (j - 1), hSn (j - 1 + 1), hSn (j - 1 - 1)]
    push_cast; field_simp; ring
  rw [mprkcFluxET1D_def]; dsimp only
  rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul,
    hSn k, hSn (k + 1), hSn (k - 1), hS1 k, hS1 (k + 1), hS1 (k - 1), quadExactFlux_def]
  push_cast; field_simp; ring

private theorem abs_mprkcFluxET1D_le {u dt lam h B : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hdt : dt = lam * h / u) {U : ℤ → ℝ} {i k : ℤ}
    (hk : k = i ∨ k = i - 1) (hU : ∀ j : ℤ, -4 ≤ j - i ∧ j - i ≤ 2 → |U j| ≤ B) :
    |mprkcFluxET1D u dt lam h (centralDiff h) U k| ≤
      |u| * (3 / 2 + (3 / 2) * |lam| * (1 + |1 - lam| / 2)) * B := by
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hu_ne : u ≠ 0 := ne_of_gt hu
  let M_pred := 1 + 2 * |lam| * (1 + |1 - lam| / 2)
  have hmuscl : ∀ m : ℤ, -3 ≤ m - i ∧ m - i ≤ 1 →
      |musclFlux1D u lam 1 h (centralDiff h) U m| ≤ |u| * (1 + |1 - lam| / 2) * B := fun m hm ↦ by
    rw [musclFlux1D_def, cutCellWidth_one, abs_mul]
    have hc := abs_centralDiff_mul_half_le hh_ne (hU (m + 1) (by omega)) (hU (m - 1) (by omega))
    have h1 : |(1 - lam) * centralDiff h U m * (h / 2)| ≤ |1 - lam| / 2 * B := by
      rw [mul_assoc, abs_mul]
      calc |1 - lam| * |centralDiff h U m * (h / 2)| ≤ |1 - lam| * (B / 2) :=
            mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        _ = |1 - lam| / 2 * B := by ring
    have htot : |U m + (1 - lam) * centralDiff h U m * (h / 2)| ≤ (1 + |1 - lam| / 2) * B := by
      linarith [abs_add_le (U m) ((1 - lam) * centralDiff h U m * (h / 2)), hU m (by omega)]
    calc |u| * |U m + (1 - lam) * centralDiff h U m * (h / 2)|
        ≤ |u| * ((1 + |1 - lam| / 2) * B) := mul_le_mul_of_nonneg_left htot (abs_nonneg _)
      _ = |u| * (1 + |1 - lam| / 2) * B := by ring
  have hdt_abs : |dt / h| * |u| = |lam| := by
    rw [← abs_mul, hdt, show lam * h / u / h * u = lam by field_simp]
  have hS1 : ∀ m : ℤ, -2 ≤ m - i ∧ m - i ≤ 1 →
      |mprkcPredictor1D u dt lam h (centralDiff h) U m| ≤ M_pred * B := fun m hm ↦ by
    rw [mprkcPredictor1D_def]
    have hdiff : |musclFlux1D u lam 1 h (centralDiff h) U m -
        musclFlux1D u lam 1 h (centralDiff h) U (m - 1)| ≤
        2 * (|u| * (1 + |1 - lam| / 2) * B) := by
      linarith [abs_sub (musclFlux1D u lam 1 h (centralDiff h) U m)
        (musclFlux1D u lam 1 h (centralDiff h) U (m - 1)),
        hmuscl m (by omega), hmuscl (m - 1) (by omega)]
    have hterm : |(dt / h) * (musclFlux1D u lam 1 h (centralDiff h) U m -
        musclFlux1D u lam 1 h (centralDiff h) U (m - 1))| ≤
        2 * |lam| * (1 + |1 - lam| / 2) * B := by
      rw [abs_mul]
      calc |dt / h| * |musclFlux1D u lam 1 h (centralDiff h) U m -
            musclFlux1D u lam 1 h (centralDiff h) U (m - 1)|
          ≤ |dt / h| * (2 * (|u| * (1 + |1 - lam| / 2) * B)) :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = 2 * (|dt / h| * |u|) * (1 + |1 - lam| / 2) * B := by ring
        _ = 2 * |lam| * (1 + |1 - lam| / 2) * B := by rw [hdt_abs]
    dsimp [M_pred]
    linarith [abs_sub (U m) ((dt / h) * (musclFlux1D u lam 1 h (centralDiff h) U m -
      musclFlux1D u lam 1 h (centralDiff h) U (m - 1))), hU m (by omega)]
  rw [mprkcFluxET1D_def]; dsimp only
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcU := abs_centralDiff_mul_half_le hh_ne (hU (k + 1) (by omega)) (hU (k - 1) (by omega))
  have hcS1 := abs_centralDiff_mul_half_le hh_ne (hS1 (k + 1) (by omega)) (hS1 (k - 1) (by omega))
  have htot : |U k + centralDiff h U k * (h / 2) +
      mprkcPredictor1D u dt lam h (centralDiff h) U k +
      centralDiff h (mprkcPredictor1D u dt lam h (centralDiff h) U) k * (h / 2)| ≤
      (3 / 2 + (3 / 2) * M_pred) * B := by
    have h1 := abs_add_le (U k + centralDiff h U k * (h / 2) +
      mprkcPredictor1D u dt lam h (centralDiff h) U k)
      (centralDiff h (mprkcPredictor1D u dt lam h (centralDiff h) U) k * (h / 2))
    have h2 := abs_add_le (U k + centralDiff h U k * (h / 2))
      (mprkcPredictor1D u dt lam h (centralDiff h) U k)
    have h3 := abs_add_le (U k) (centralDiff h U k * (h / 2))
    linarith [hU k (by omega), hS1 k (by omega)]
  calc |u| / 2 * |U k + centralDiff h U k * (h / 2) +
        mprkcPredictor1D u dt lam h (centralDiff h) U k +
        centralDiff h (mprkcPredictor1D u dt lam h (centralDiff h) U) k * (h / 2)|
      ≤ |u| / 2 * ((3 / 2 + (3 / 2) * M_pred) * B) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = |u| * (3 / 2 + (3 / 2) * |lam| * (1 + |1 - lam| / 2)) * B := by dsimp [M_pred]; ring

/-- Third-order $O(h^3)$ one-step truncation error for fully explicit `MPRKC`
(`paper.tex:1136-1137`). -/
theorem abs_mprkcOneStepError1D_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀)
    {u dt lam h M₃ : ℝ} (hu : 0 < u) (hh : 0 < h) (hdt : dt = lam * h / u)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃) (t₀ : ℝ) (i : ℤ) :
    let Sn := cutCellAverage 1 h (advectionSol1D u t₀ s₀ t₀)
    let Snp1 := cutCellAverage 1 h (advectionSol1D u t₀ s₀ (t₀ + dt))
    let K := 3 / 2 + (3 / 2) * |lam| * (1 + |1 - lam| / 2)
    |mprkcOneStepError1D u dt lam h (centralDiff h) Sn Snp1 i| ≤
      (2 + 2 * |lam| * K) * (5 + |lam|) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 K
  have hK : 3 / 2 ≤ K := by
    dsimp [K]; linarith [show 0 ≤ (3 / 2) * |lam| * (1 + |1 - lam| / 2) by positivity]
  simpa [mprkcOneStepError1D_def, mprkcStep1D_def] using
    abs_switched_oneStepError_le hs₀ hu hh hdt hM₃ hK t₀ (fun _ ↦ False)
      (mprkcFluxET1D u dt lam h (centralDiff h)) (mprkcFluxET_add u dt lam h)
      (fun a₀ a₁ a₂ j k ↦ mprkcFluxET1D_quad (ne_of_gt hu) (ne_of_gt hh) hdt a₀ a₁ a₂ j k)
      (fun _ _ _ _ _ hk hU ↦ abs_mprkcFluxET1D_le hu hh hdt hk hU) i

/-- Third-order $O(h^3)$ one-step truncation error for mixed `MPRKC-Trap` on $\alpha = 1$
(`paper.tex:1273-1275`). -/
theorem abs_mprkcTrapOneStepError1D_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀)
    {u dt lam h M₃ : ℝ} (hu : 0 < u) (hh : 0 < h) (hdt : dt = lam * h / u)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃) (t₀ : ℝ) (i : ℤ) :
    let Sn := cutCellAverage 1 h (advectionSol1D u t₀ s₀ t₀)
    let Snp1 := cutCellAverage 1 h (advectionSol1D u t₀ s₀ (t₀ + dt))
    let K := 3 / 2 + (3 / 2) * |lam| * (1 + |1 - lam| / 2)
    |mprkcTrapOneStepError1D u dt lam h (centralDiff h) Sn Snp1 i| ≤
      (2 + 2 * |lam| * K) * (5 + |lam|) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 K
  have hK : 3 / 2 ≤ K := by
    dsimp [K]; linarith [show 0 ≤ (3 / 2) * |lam| * (1 + |1 - lam| / 2) by positivity]
  simpa [mprkcTrapOneStepError1D_def, mprkcTrapPhi1D_def, mprkcTrapFlux1D_def] using
    abs_switched_oneStepError_le hs₀ hu hh hdt hM₃ hK t₀ (fun k ↦ -3 ≤ k ∧ k ≤ 2)
      (mprkcFluxET1D u dt lam h (centralDiff h)) (mprkcFluxET_add u dt lam h)
      (fun a₀ a₁ a₂ j k ↦ mprkcFluxET1D_quad (ne_of_gt hu) (ne_of_gt hh) hdt a₀ a₁ a₂ j k)
      (fun _ _ _ _ _ hk hU ↦ abs_mprkcFluxET1D_le hu hh hdt hk hU) i

/-! ### 3. Lemma 1: Algebraic Von Neumann Stability Proof for `MPRKC` (`paper.tex:1156-1163`) -/

/-- Von Neumann amplification factor $G_{\mathrm{MPRKC}}(\lambda, \theta)$ of explicit `MPRKC`. -/
noncomputable def mprkcAmpFactor (lam θ : ℝ) : ℂ :=
  let z := Complex.exp (Complex.I * (θ : ℂ))
  let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
  let gM := 1 - (lam : ℂ) * (1 - zm) * (1 + ((1 - lam) / 4 : ℂ) * (z - zm))
  1 - (lam : ℂ) * (1 - zm) * ((1 / 2 : ℂ) * (1 + (1 / 4 : ℂ) * (z - zm)) * (1 + gM))

theorem mprkcAmpFactor_def (lam θ : ℝ) :
    mprkcAmpFactor lam θ =
      let z := Complex.exp (Complex.I * (θ : ℂ))
      let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
      let gM := 1 - (lam : ℂ) * (1 - zm) * (1 + ((1 - lam) / 4 : ℂ) * (z - zm))
      1 - (lam : ℂ) * (1 - zm) * ((1 / 2 : ℂ) * (1 + (1 / 4 : ℂ) * (z - zm)) * (1 + gM)) := by
  rfl

/-- Exact Fourier eigenmode action of `mprkcStep1D`. -/
theorem mprkcStep1D_fourierMode {u dt lam h : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hdt : dt = lam * h / u) (θ : ℝ) (j : ℤ) :
    let c : ℤ → ℝ := fun k ↦ Real.cos (θ * (k : ℝ))
    let s : ℤ → ℝ := fun k ↦ Real.sin (θ * (k : ℝ))
    (mprkcStep1D u dt lam h (centralDiff h) c j : ℂ) +
        Complex.I * (mprkcStep1D u dt lam h (centralDiff h) s j : ℂ) =
      mprkcAmpFactor lam θ * ((c j : ℂ) + Complex.I * (s j : ℂ)) := by
  intro c s
  let e : ℤ → ℂ := fun k ↦ (c k : ℂ) + Complex.I * (s k : ℂ)
  let z := Complex.exp (Complex.I * (θ : ℂ))
  let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
  let gM := 1 - (lam : ℂ) * (1 - zm) * (1 + ((1 - lam) / 4 : ℂ) * (z - zm))
  have hzzm : z * zm = 1 := by
    dsimp [z, zm]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsh : ∀ k : ℤ, e (k + 1) = z * e k ∧ e (k - 1) = zm * e k ∧ e (k - 2) = zm ^ 2 * e k :=
    fun k ↦ by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := fourierMode_shift θ k 1; push_cast at h1; simpa [e, c, s, z] using h1
      · have h1 := fourierMode_shift θ k (-1)
        rw [show Complex.I * ((θ * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) = -(Complex.I * (θ : ℂ)) by
          push_cast; ring] at h1
        simpa [e, c, s, zm, sub_eq_add_neg] using h1
      · have h1 := fourierMode_shift θ k (-2)
        rw [show Complex.exp (Complex.I * ((θ * ((-2 : ℤ) : ℝ) : ℝ) : ℂ)) = zm ^ 2 by
          rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring] at h1
        simpa [e, c, s, sub_eq_add_neg] using h1
  have hpred : ∀ k : ℤ,
      (mprkcPredictor1D u dt lam h (centralDiff h) c k : ℂ) +
        Complex.I * (mprkcPredictor1D u dt lam h (centralDiff h) s k : ℂ) = gM * e k := fun k ↦ by
    have hP : ∀ U : ℤ → ℝ, mprkcPredictor1D u dt lam h (centralDiff h) U k =
        U k - lam * ((U k + (1 - lam) / 4 * (U (k + 1) - U (k - 1))) -
          (U (k - 1) + (1 - lam) / 4 * (U k - U (k - 2)))) := fun U ↦ by
      simp only [mprkcPredictor1D_def, musclFlux1D_def, cutCellWidth_one, centralDiff_def,
        smul_eq_mul]
      rw [hdt, show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega]
      field_simp; ring
    rw [hP c, hP s]; push_cast
    have hcomb :
        ((c k : ℂ) - (lam : ℂ) * (((c k : ℂ) + (1 - (lam : ℂ)) / 4 *
            ((c (k + 1) : ℂ) - (c (k - 1) : ℂ))) -
          ((c (k - 1) : ℂ) + (1 - (lam : ℂ)) / 4 * ((c k : ℂ) - (c (k - 2) : ℂ))))) +
        Complex.I * ((s k : ℂ) - (lam : ℂ) * (((s k : ℂ) + (1 - (lam : ℂ)) / 4 *
            ((s (k + 1) : ℂ) - (s (k - 1) : ℂ))) -
          ((s (k - 1) : ℂ) + (1 - (lam : ℂ)) / 4 * ((s k : ℂ) - (s (k - 2) : ℂ))))) =
        e k - (lam : ℂ) * ((e k + (1 - (lam : ℂ)) / 4 * (e (k + 1) - e (k - 1))) -
          (e (k - 1) + (1 - (lam : ℂ)) / 4 * (e k - e (k - 2)))) := by dsimp [e]; ring
    rw [hcomb, (hsh k).1, (hsh k).2.1, (hsh k).2.2]
    dsimp [gM]
    linear_combination -((lam : ℂ) * ((1 - (lam : ℂ)) / 4) * e k) * hzzm
  have hET : ∀ k : ℤ,
      (mprkcFluxET1D u dt lam h (centralDiff h) c k : ℂ) +
        Complex.I * (mprkcFluxET1D u dt lam h (centralDiff h) s k : ℂ) =
      (u : ℂ) * ((1 / 2 : ℂ) * (1 + (1 / 4 : ℂ) * (z - zm)) * (1 + gM)) * e k := fun k ↦ by
    have hF : ∀ U : ℤ → ℝ, mprkcFluxET1D u dt lam h (centralDiff h) U k =
        (u / 2) * (U k + (U (k + 1) - U (k - 1)) / 4 +
          mprkcPredictor1D u dt lam h (centralDiff h) U k +
          (mprkcPredictor1D u dt lam h (centralDiff h) U (k + 1) -
            mprkcPredictor1D u dt lam h (centralDiff h) U (k - 1)) / 4) := fun U ↦ by
      rw [mprkcFluxET1D_def]; dsimp only
      rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]; field_simp; ring
    rw [hF c, hF s]; push_cast
    set pc := mprkcPredictor1D u dt lam h (centralDiff h) c
    set ps := mprkcPredictor1D u dt lam h (centralDiff h) s
    have hcomb :
        ((u : ℂ) / 2 * ((c k : ℂ) + ((c (k + 1) : ℂ) - (c (k - 1) : ℂ)) / 4 + (pc k : ℂ) +
          ((pc (k + 1) : ℂ) - (pc (k - 1) : ℂ)) / 4)) +
        Complex.I * ((u : ℂ) / 2 * ((s k : ℂ) + ((s (k + 1) : ℂ) - (s (k - 1) : ℂ)) / 4 +
          (ps k : ℂ) + ((ps (k + 1) : ℂ) - (ps (k - 1) : ℂ)) / 4)) =
        (u : ℂ) / 2 * (e k + (e (k + 1) - e (k - 1)) / 4 + ((pc k : ℂ) + Complex.I * (ps k : ℂ)) +
          (((pc (k + 1) : ℂ) + Complex.I * (ps (k + 1) : ℂ)) -
            ((pc (k - 1) : ℂ) + Complex.I * (ps (k - 1) : ℂ))) / 4) := by dsimp [e]; ring
    rw [hcomb, hpred k, hpred (k + 1), hpred (k - 1), (hsh k).1, (hsh k).2.1]; ring
  rw [mprkcStep1D_def, mprkcStep1D_def, mprkcAmpFactor_def]; push_cast
  have hdt_c : (dt : ℂ) / (h : ℂ) * (u : ℂ) = (lam : ℂ) := by
    rw [hdt]; push_cast
    have : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu
    have : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
    field_simp
  set fc := mprkcFluxET1D u dt lam h (centralDiff h) c
  set fs := mprkcFluxET1D u dt lam h (centralDiff h) s
  have hcomb :
      ((c j : ℂ) - (dt : ℂ) / (h : ℂ) * ((fc j : ℂ) - (fc (j - 1) : ℂ))) +
      Complex.I * ((s j : ℂ) - (dt : ℂ) / (h : ℂ) * ((fs j : ℂ) - (fs (j - 1) : ℂ))) =
      e j - (dt : ℂ) / (h : ℂ) * (((fc j : ℂ) + Complex.I * (fs j : ℂ)) -
        ((fc (j - 1) : ℂ) + Complex.I * (fs (j - 1) : ℂ))) := by dsimp [e]; ring
  rw [hcomb, hET j, hET (j - 1), (hsh j).2.1]
  change _ = (1 - (lam : ℂ) * (1 - zm) *
    ((1 / 2 : ℂ) * (1 + (1 / 4 : ℂ) * (z - zm)) * (1 + gM))) * e j
  linear_combination
    -(((1 / 2 : ℂ) * (1 + (1 / 4 : ℂ) * (z - zm)) * (1 + gM)) * (1 - zm) * e j) * hdt_c

/-- 29-term Bernstein polynomial $Q(\lambda, x)$ with strictly positive integer coefficients in
$u = \lambda$, $w = 1 - \lambda$, $y = x$, $z = 1 - x$, certifying $1 - |G_{\mathrm{MPRKC}}|^2 =
4 \lambda x^2 Q(\lambda, x) \ge 0$ on $[0, 1]^2$. -/
def mprkcBernsteinQ (lam x : ℝ) : ℝ :=
  let u := lam; let w := 1 - lam; let y := x; let z := 1 - x
  w ^ 5 * (z ^ 4 + 4 * y * z ^ 3 + 6 * y ^ 2 * z ^ 2 + 4 * y ^ 3 * z + y ^ 4) +
  u * w ^ 4 * (5 * z ^ 4 + 20 * y * z ^ 3 + 28 * y ^ 2 * z ^ 2 + 16 * y ^ 3 * z + 3 * y ^ 4) +
  u ^ 2 * w ^ 3 * (9 * z ^ 4 + 37 * y * z ^ 3 + 53 * y ^ 2 * z ^ 2 + 29 * y ^ 3 * z + 4 * y ^ 4) +
  u ^ 3 * w ^ 2 * (8 * z ^ 4 + 33 * y * z ^ 3 + 48 * y ^ 2 * z ^ 2 + 27 * y ^ 3 * z + 3 * y ^ 4) +
  u ^ 4 * w * (4 * z ^ 4 + 17 * y * z ^ 3 + 25 * y ^ 2 * z ^ 2 + 13 * y ^ 3 * z + y ^ 4) +
  u ^ 5 * (z ^ 4 + 4 * y * z ^ 3 + 5 * y ^ 2 * z ^ 2 + 2 * y ^ 3 * z)

theorem mprkcBernsteinQ_def (lam x : ℝ) :
    mprkcBernsteinQ lam x =
      let u := lam; let w := 1 - lam; let y := x; let z := 1 - x
      w ^ 5 * (z ^ 4 + 4 * y * z ^ 3 + 6 * y ^ 2 * z ^ 2 + 4 * y ^ 3 * z + y ^ 4) +
      u * w ^ 4 *
        (5 * z ^ 4 + 20 * y * z ^ 3 + 28 * y ^ 2 * z ^ 2 + 16 * y ^ 3 * z + 3 * y ^ 4) +
      u ^ 2 * w ^ 3 *
        (9 * z ^ 4 + 37 * y * z ^ 3 + 53 * y ^ 2 * z ^ 2 + 29 * y ^ 3 * z + 4 * y ^ 4) +
      u ^ 3 * w ^ 2 *
        (8 * z ^ 4 + 33 * y * z ^ 3 + 48 * y ^ 2 * z ^ 2 + 27 * y ^ 3 * z + 3 * y ^ 4) +
      u ^ 4 * w * (4 * z ^ 4 + 17 * y * z ^ 3 + 25 * y ^ 2 * z ^ 2 + 13 * y ^ 3 * z + y ^ 4) +
      u ^ 5 * (z ^ 4 + 4 * y * z ^ 3 + 5 * y ^ 2 * z ^ 2 + 2 * y ^ 3 * z) := by rfl

/-- Exact algebraic dissipation identity for `mprkcAmpFactor` (`paper.tex:1161-1162`):
$1 - |G_{\mathrm{MPRKC}}(\lambda, \theta)|^2 = 4 \lambda x^2 Q(\lambda, x)$. -/
theorem one_sub_normSq_mprkcAmpFactor (lam θ : ℝ) :
    let x := (1 - Real.cos θ) / 2
    1 - Complex.normSq (mprkcAmpFactor lam θ) = 4 * lam * x ^ 2 * mprkcBernsteinQ lam x := by
  intro x
  let c := Real.cos θ; let s := Real.sin θ
  have hs2 : s ^ 2 = 4 * x * (1 - x) := by
    have := Real.sin_sq_add_cos_sq θ; dsimp [s, c, x] at this ⊢; nlinarith
  have hc : c = 1 - 2 * x := by dsimp [c, x]; ring
  let A_M := 1 - lam * (2 * x - (1 / 2) * (1 - lam) * (4 * x * (1 - x)))
  let B_M := -lam * (1 + (1 - lam) * x)
  let P_re := (1 + A_M) - (1 / 2) * (4 * x * (1 - x)) * B_M
  let P_im := B_M + (1 / 2) * (1 + A_M)
  let A := 1 - (1 / 2) * lam * (2 * x * P_re - 4 * x * (1 - x) * P_im)
  let B := -(1 / 2) * lam * (P_re + 2 * x * P_im)
  have hgM : 1 - (lam : ℂ) * (1 - ((c : ℂ) - Complex.I * (s : ℂ))) *
      (1 + ((1 - lam) / 4 : ℂ) * (((c : ℂ) + Complex.I * (s : ℂ)) -
        ((c : ℂ) - Complex.I * (s : ℂ)))) = (A_M : ℂ) + Complex.I * ((s * B_M : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [A_M, B_M]; rw [hc]; ring_nf; rw [hs2]; ring
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [A_M, B_M]; rw [hc]; ring
  have hP : (1 + (1 / 4 : ℂ) * (((c : ℂ) + Complex.I * (s : ℂ)) -
      ((c : ℂ) - Complex.I * (s : ℂ)))) * (1 + ((A_M : ℂ) + Complex.I * ((s * B_M : ℝ) : ℂ))) =
      (P_re : ℂ) + Complex.I * ((s * P_im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [P_re, P_im]; ring_nf; rw [hs2]; ring
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [P_re, P_im]; ring
  have hG : mprkcAmpFactor lam θ = (A : ℂ) + Complex.I * ((s * B : ℝ) : ℂ) := by
    rw [mprkcAmpFactor_def]; dsimp only
    rw [exp_I_mul_real, exp_neg_I_mul_real, show Real.cos θ = c from rfl,
      show Real.sin θ = s from rfl, hgM, mul_assoc (1 / 2 : ℂ), hP]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [A, B]; rw [hc]; ring_nf; rw [hs2]; ring
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [A, B]; rw [hc]; ring
  rw [hG, normSq_ofReal_add_I, mprkcBernsteinQ_def]
  have hsq : A ^ 2 + (s * B) ^ 2 = A ^ 2 + 4 * x * (1 - x) * B ^ 2 := by
    rw [mul_pow, hs2]
  rw [hsq]; dsimp only [A, B, P_re, P_im, A_M, B_M]; ring

/-- Lemma 1 (sufficiency, `paper.tex:1156-1163`): for $0 \le \lambda \le 1$, explicit `MPRKC`
satisfies $|G_{\mathrm{MPRKC}}(\lambda, \theta)| \le 1$ for all $\theta \in \mathbb{R}$. -/
theorem norm_mprkcAmpFactor_le_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (θ : ℝ) :
    ‖mprkcAmpFactor lam θ‖ ≤ 1 := by
  have h := one_sub_normSq_mprkcAmpFactor lam θ; dsimp only at h
  have hx0 : 0 ≤ (1 - Real.cos θ) / 2 := by linarith [Real.cos_le_one θ]
  have hx1 : 0 ≤ 1 - (1 - Real.cos θ) / 2 := by linarith [Real.neg_one_le_cos θ]
  have hw : 0 ≤ 1 - lam := sub_nonneg.2 h1
  have hQ : 0 ≤ mprkcBernsteinQ lam ((1 - Real.cos θ) / 2) := by
    rw [mprkcBernsteinQ_def]; dsimp only; positivity
  have hnonneg : 0 ≤ 4 * lam * ((1 - Real.cos θ) / 2) ^ 2 *
      mprkcBernsteinQ lam ((1 - Real.cos θ) / 2) := by positivity
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (mprkcAmpFactor lam θ)]

/-- Strict dissipation of `MPRKC` at $\theta = \pi / 2$ for every $0 < \lambda < 1$. -/
theorem norm_mprkcAmpFactor_pi_div_two_lt_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ‖mprkcAmpFactor lam (Real.pi / 2)‖ < 1 := by
  have h := one_sub_normSq_mprkcAmpFactor lam (Real.pi / 2); dsimp only at h
  rw [Real.cos_pi_div_two, Complex.normSq_eq_norm_sq] at h
  have hw : 0 < 1 - lam := sub_pos.2 h1
  have hQ : 0 < mprkcBernsteinQ lam ((1 - 0) / 2) := by
    rw [mprkcBernsteinQ_def]; dsimp only; norm_num; positivity
  have hpos : 0 < 4 * lam * ((1 - 0) / 2) ^ 2 * mprkcBernsteinQ lam ((1 - 0) / 2) := by positivity
  nlinarith [norm_nonneg (mprkcAmpFactor lam (Real.pi / 2))]

/-- Lemma 1 (full equivalence, `paper.tex:1156-1163`): explicit `MPRKC` is von Neumann stable for
all wavenumbers $\theta \in \mathbb{R}$ if and only if $0 \le \lambda \le 1$. -/
theorem mprkcAmpFactor_stable_iff (lam : ℝ) :
    (∀ θ : ℝ, ‖mprkcAmpFactor lam θ‖ ≤ 1) ↔ 0 ≤ lam ∧ lam ≤ 1 := by
  constructor
  · intro hstab
    have hpi := hstab Real.pi
    have hns := one_sub_normSq_mprkcAmpFactor lam Real.pi; dsimp only at hns
    rw [Real.cos_pi, mprkcBernsteinQ_def, Complex.normSq_eq_norm_sq] at hns
    have hfact : 1 - ‖mprkcAmpFactor lam Real.pi‖ ^ 2 =
        4 * lam * (1 - lam) * ((lam - 1 / 2) ^ 2 + 3 / 4) := by rw [hns]; dsimp only; ring
    have hge : 0 ≤ 4 * lam * (1 - lam) * ((lam - 1 / 2) ^ 2 + 3 / 4) := by
      rw [← hfact]; nlinarith [norm_nonneg (mprkcAmpFactor lam Real.pi)]
    have hpos : 0 < (lam - 1 / 2) ^ 2 + 3 / 4 := by positivity
    have hprod : 0 ≤ lam * (1 - lam) := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩; exact norm_mprkcAmpFactor_le_one h0 h1

/-- Lemma 1 (`paper.tex:1158, 1162`): for $\lambda > 0$, explicit `MPRKC` is von Neumann stable
if and only if $\lambda \le 1$. -/
theorem mprkcAmpFactor_stable_iff_of_pos {lam : ℝ} (h0 : 0 < lam) :
    (∀ θ : ℝ, ‖mprkcAmpFactor lam θ‖ ≤ 1) ↔ lam ≤ 1 := by
  rw [mprkcAmpFactor_stable_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_lt h0, h⟩⟩

/-! ### 4. Source Erratum Witness: Literal Eq. `(15a)` Typo (`paper.tex:1142`) -/

/-- Literal printed Eq. `(15a)` (`paper.tex:1142`): $F_{i+1/2}^M - F_{i+1/2}^M = 0$. -/
noncomputable def mprkcPredictorLiteralTypo1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) * (musclFlux1D u lam 1 h slope Sn i - musclFlux1D u lam 1 h slope Sn i)

@[simp]
theorem mprkcPredictorLiteralTypo1D_eq_self (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) :
    mprkcPredictorLiteralTypo1D u dt lam h slope Sn i = Sn i := by
  simp [mprkcPredictorLiteralTypo1D]

/-- Corrector flux resulting from the literal Eq. `(15a)` typo (`S^{(1)} = S^n`). -/
noncomputable def mprkcFluxETLiteralTypo1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  let S1 := mprkcPredictorLiteralTypo1D u dt lam h slope Sn
  (u / 2) * (Sn i + slope Sn i * (h / 2) + S1 i + slope S1 i * (h / 2))

theorem mprkcFluxETLiteralTypo1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) :
    mprkcFluxETLiteralTypo1D u dt lam h slope Sn i =
      let S1 := mprkcPredictorLiteralTypo1D u dt lam h slope Sn
      (u / 2) * (Sn i + slope Sn i * (h / 2) + S1 i + slope S1 i * (h / 2)) := by rfl

/-- One-step update resulting from the literal Eq. `(15a)` typo. -/
noncomputable def mprkcStepLiteralTypo1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) *
    (mprkcFluxETLiteralTypo1D u dt lam h slope Sn i -
      mprkcFluxETLiteralTypo1D u dt lam h slope Sn (i - 1))

theorem mprkcStepLiteralTypo1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) :
    mprkcStepLiteralTypo1D u dt lam h slope Sn i =
      Sn i - (dt / h) *
        (mprkcFluxETLiteralTypo1D u dt lam h slope Sn i -
          mprkcFluxETLiteralTypo1D u dt lam h slope Sn (i - 1)) := by rfl

/-- One-step truncation error of the literal Eq. `(15a)` typo scheme. -/
noncomputable def mprkcOneStepErrorLiteralTypo1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  mprkcStepLiteralTypo1D u dt lam h slope Sn i - Snp1 i

theorem mprkcOneStepErrorLiteralTypo1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    mprkcOneStepErrorLiteralTypo1D u dt lam h slope Sn Snp1 i =
      mprkcStepLiteralTypo1D u dt lam h slope Sn i - Snp1 i := by rfl

/-- Failure of third-order accuracy for literal Eq. `(15a)`: on $s(t, x) = (x - u t)^2$, the
one-step error is $-(\lambda h)^2 \neq 0$ (second order). -/
theorem mprkcOneStepErrorLiteralTypo1D_sq {u dt lam h : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hdt : dt = lam * h / u) (i : ℤ) :
    let Sn := cutCellAverage 1 h (advectionSol1D u 0 (fun x ↦ x ^ 2) 0)
    let Snp1 := cutCellAverage 1 h (advectionSol1D u 0 (fun x ↦ x ^ 2) dt)
    mprkcOneStepErrorLiteralTypo1D u dt lam h (centralDiff h) Sn Snp1 i = -(lam * h) ^ 2 := by
  intro Sn Snp1
  have hSn : ∀ j : ℤ, Sn j = (((j : ℝ) + 1 / 2) * h) ^ 2 + h ^ 2 / 12 := fun j ↦ by
    have h0 := cutCellAverage_one_quad 0 0 1 0 0 hh j
    have heq : (fun x ↦ 0 + 0 * (x - 0 - 0) + 1 * (x - 0 - 0) ^ 2) =
        advectionSol1D u 0 (fun x ↦ x ^ 2) 0 := by ext x; simp [advectionSol1D_apply]
    rw [heq] at h0; dsimp [Sn]; rw [h0]; ring
  have hSnp1 : ∀ j : ℤ, Snp1 j = ((((j : ℝ) + 1 / 2) * h) - lam * h) ^ 2 + h ^ 2 / 12 := fun j ↦ by
    have h0 := cutCellAverage_one_quad 0 0 1 0 (lam * h) hh j
    have hudt : u * dt = lam * h := by rw [hdt]; field_simp
    have heq : (fun x ↦ 0 + 0 * (x - lam * h - 0) + 1 * (x - lam * h - 0) ^ 2) =
        advectionSol1D u 0 (fun x ↦ x ^ 2) dt := by
      ext x; rw [advectionSol1D_apply]; simp [hudt]
    rw [heq] at h0; dsimp [Snp1]; rw [h0]; ring
  have hpred_eq : mprkcPredictorLiteralTypo1D u dt lam h (centralDiff h) Sn = Sn := by
    ext j; exact mprkcPredictorLiteralTypo1D_eq_self u dt lam h (centralDiff h) Sn j
  rw [mprkcOneStepErrorLiteralTypo1D_def, mprkcStepLiteralTypo1D_def,
    mprkcFluxETLiteralTypo1D_def, mprkcFluxETLiteralTypo1D_def, hpred_eq]
  simp only [centralDiff_def, smul_eq_mul,
    show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega,
    hSn i, hSn (i + 1), hSn (i - 1), hSn (i - 2), hSnp1 i, hdt]
  push_cast; field_simp; ring

/-- Von Neumann amplification factor of the literal Eq. `(15a)` typo scheme (`S^{(1)} = S^n`). -/
noncomputable def mprkcLiteralTypoAmpFactor (lam θ : ℝ) : ℂ :=
  let z := Complex.exp (Complex.I * (θ : ℂ))
  let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
  1 - (lam : ℂ) * (1 - zm) * (1 + (1 / 4 : ℂ) * (z - zm))

theorem mprkcLiteralTypoAmpFactor_def (lam θ : ℝ) :
    mprkcLiteralTypoAmpFactor lam θ =
      let z := Complex.exp (Complex.I * (θ : ℂ))
      let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
      1 - (lam : ℂ) * (1 - zm) * (1 + (1 / 4 : ℂ) * (z - zm)) := by rfl

/-- Failure of Lemma 1 under literal Eq. `(15a)`: unconditionally unstable for every
$\lambda > 0$. -/
theorem exists_one_lt_norm_mprkcLiteralTypoAmpFactor {lam : ℝ} (hpos : 0 < lam) :
    ∃ θ : ℝ, 1 < ‖mprkcLiteralTypoAmpFactor lam θ‖ := by
  let x := lam / (2 * (1 + lam))
  have hx_pos : 0 < x := by positivity
  have hx_lt_half : x < 1 / 2 := by
    dsimp [x]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hx_lt_lam : x < lam / 2 := by
    dsimp [x]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let θ := Real.arccos (1 - 2 * x)
  refine ⟨θ, ?_⟩
  have hcos : Real.cos θ = 1 - 2 * x := Real.cos_arccos (by linarith) (by linarith)
  let s := Real.sin θ
  have hs2 : s ^ 2 = 4 * x * (1 - x) := by
    have := Real.sin_sq_add_cos_sq θ; dsimp [s] at this ⊢; rw [hcos] at this; nlinarith
  let A := 1 - 2 * lam * x + 2 * lam * x * (1 - x)
  let B := -lam * (1 + x)
  have hG : mprkcLiteralTypoAmpFactor lam θ = (A : ℂ) + Complex.I * ((s * B : ℝ) : ℂ) := by
    rw [mprkcLiteralTypoAmpFactor_def]; dsimp only
    rw [exp_I_mul_real, exp_neg_I_mul_real]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [A, B, s]; rw [hcos]; ring_nf
      rw [show Real.sin θ ^ 2 = 4 * x * (1 - x) from hs2]; ring
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      dsimp [A, B, s]; rw [hcos]; ring
  have hns : 1 - Complex.normSq (mprkcLiteralTypoAmpFactor lam θ) =
      4 * lam * x * (lam * x ^ 2 - lam * x - lam + x) := by
    rw [hG, normSq_ofReal_add_I, mul_pow, hs2]; dsimp [A, B]; ring
  have hfac : lam * x ^ 2 - lam * x - lam + x < 0 := by
    have : lam * x ^ 2 - lam * x = -lam * x * (1 - x) := by ring
    nlinarith
  have hlt0 : 1 - ‖mprkcLiteralTypoAmpFactor lam θ‖ ^ 2 < 0 := by
    rw [← Complex.normSq_eq_norm_sq, hns]
    have h4 : 0 < 4 * lam * x := by positivity
    nlinarith
  nlinarith [norm_nonneg (mprkcLiteralTypoAmpFactor lam θ)]

end Papers.arxiv_2310_16101
