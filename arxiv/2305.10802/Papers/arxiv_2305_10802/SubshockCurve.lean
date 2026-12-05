module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Ruggeri, Shigeru Taniguchi, "Effect
   of the dynamic pressure on the shock structure and sub-shocks formation in a mixture of
   polyatomic gases", arXiv:2305.10802 (v1), https://arxiv.org/abs/2305.10802v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10802.Model
public import Papers.arxiv_2305_10802.Equilibrium
public import Papers.arxiv_2305_10802.RankineHugoniot

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Shock Formation Curve, Sonic Threshold $c_0^*$, and Asymptote $c_{\mathrm{asym}}$

Formalizes Section 4 (`\eqref{state}`, lines 384–392) and the equilibrium adiabatic index
parameterization (`\eqref{equ:avgTemp2}`) of Ruggeri–Taniguchi (`arXiv:2305.10802v1`).

## Main declarations

- `mixGamma`, `avgGamma_eq_mixGamma`, `mixGamma_gt_one`, `mixGamma_lt_five_thirds`: mass-ratio
  parameterization of $\gamma_0(c_0)$ (`\eqref{equ:avgTemp2}`) and its bounds.
- `qM20`, `m20_sq_sub_one_eq`, `c0Star`, `c0Star_mem_Ioo`, `m20_c0Star_eq_one`,
  `m20_gt_one_of_lt_c0Star`, `m20_lt_one_of_c0Star_lt`, `existsUnique_c0Star`,
  `m20_gt_one_of_ge_caseA_threshold`: exact quadratic analysis of $M_{20}(c_0, \mu) \gtrless 1$.
- `qAsym`, `ten_mul_massRatio_sub_eq`, `qAsym_gt_qM20`, `qAsym_pos_of_gt_asymThreshold`, `cAsym`,
  `cAsym_mem_Ioc`, `c0Star_lt_cAsym`, `qAsym_cAsym_eq_zero`, `existsUnique_cAsym`: asymptote
  numerator `qAsym` and unique asymptote concentration $c_{\mathrm{asym}}(\mu)$.
- `postShockCharMach_gt_self_iff`, `postShockCharMach_eq_self_iff`,
  `postShockCharMach_lt_self_iff`, `m20StarSq`, `m20Star`, `one_lt_m20Star`,
  `m2I_m20Star_eq_self`, `m2I_gt_self_iff_m20Star_lt`, `m2I_lt_self_of_qAsym_nonpos`,
  `m2I_gt_self_of_one_le_m20`, `caseA_subshock2_crossing_iff`, `caseB_subshock2_crossing_iff`:
  closed-form post-shock sonic curve $M_{20}^*(c_0)$ and `\eqref{state}`.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  - Section 4 (`\eqref{state}`, lines 384–392): `c0Star`, `m20Star`, `caseA_subshock2_crossing_iff`,
    `caseB_subshock2_crossing_iff`, and asymptote threshold `cAsym`.

## Formalization Notes

- Section 4 (`\eqref{state}`, line 388) states the Case A crossing condition $M_0 > M_{20}^*$ for
  all $c_0 \in (c_0^*, 1)$, omitting the asymptote condition $c_0 < c_{\mathrm{asym}}$ in Case
  $\mathrm{A}_1$ (captured via `0 < qAsym γ₁ γ₂ μ c₀` in `caseA_subshock2_crossing_iff`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

section MixtureAdiabaticIndex

/-- Equilibrium mixture adiabatic index $\gamma_0$ in terms of $\mu = m_1/m_2$ and $c_0$. -/
def mixGamma (γ₁ γ₂ μ c₀ : ℝ) : ℝ :=
  1 + (c₀ + (1 - c₀) * μ) / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1))
/-- Defining equation of `mixGamma`. -/
theorem mixGamma_def (γ₁ γ₂ μ c₀ : ℝ) : mixGamma γ₁ γ₂ μ c₀ =
    1 + (c₀ + (1 - c₀) * μ) / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1)) := by rfl

private lemma mixDen_pos {μ c₀ : ℝ} (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    0 < c₀ + (1 - c₀) * μ := by rcases hc₀.eq_or_lt with rfl | hc <;> nlinarith

private lemma mixEnergy_pos {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : 0 < (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ := by
  have hA : 0 < (γ₁ - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ₁)
  have hB : 0 < (γ₂ - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ₂)
  rcases hc₀.eq_or_lt with rfl | hc
  · nlinarith
  · have := mul_pos hA hc; have := mul_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hc₁)) hμ.le
    linarith

private lemma inv_gt_three_halves {γ : ℝ} (hγ : 1 < γ) (hγ' : γ < 5 / 3) :
    (3 / 2 : ℝ) < (γ - 1)⁻¹ := by rw [lt_inv_comm₀ (by positivity) (sub_pos.mpr hγ)]; linarith

/-- Identification of `avgGamma m₁ m₂ γ₁ γ₂ c₀` with `mixGamma γ₁ γ₂ (m₁ / m₂) c₀`. -/
theorem avgGamma_eq_mixGamma {m₁ m₂ γ₁ γ₂ c₀ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    avgGamma m₁ m₂ γ₁ γ₂ c₀ = mixGamma γ₁ γ₂ (m₁ / m₂) c₀ := by
  rw [mixGamma_def]; linarith [avgGamma_sub_one_eq (γ₁ := γ₁) (γ₂ := γ₂) hm₁ hm₂ hc₀ hc₁]

/-- Endpoint value `mixGamma γ₁ γ₂ μ 0 = γ₂`. -/
theorem mixGamma_zero {γ₁ γ₂ μ : ℝ} (hγ₂ : γ₂ ≠ 1) (hμ : μ ≠ 0) : mixGamma γ₁ γ₂ μ 0 = γ₂ := by
  rw [mixGamma_def]; field_simp [sub_ne_zero.mpr hγ₂, hμ]; ring

/-- Endpoint value `mixGamma γ₁ γ₂ μ 1 = γ₁`. -/
theorem mixGamma_one {γ₁ γ₂ μ : ℝ} (hγ₁ : γ₁ ≠ 1) : mixGamma γ₁ γ₂ μ 1 = γ₁ := by
  rw [mixGamma_def]; field_simp [sub_ne_zero.mpr hγ₁]; ring

/-- Lower bound $1 < \gamma_0$ for `mixGamma`. -/
theorem mixGamma_gt_one {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : 1 < mixGamma γ₁ γ₂ μ c₀ := by
  rw [mixGamma_def]; have hD := mixDen_pos hμ hc₀ hc₁
  have hE : 0 < c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) := by
    rw [show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) =
      (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ by ring]
    exact mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  linarith [div_pos hD hE]

/-- Upper bound $\gamma_0 < 5/3$ for `mixGamma`. -/
theorem mixGamma_lt_five_thirds {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    mixGamma γ₁ γ₂ μ c₀ < 5 / 3 := by
  rw [mixGamma_def]
  have hA := inv_gt_three_halves hγ₁ hγ₁'; have hB := inv_gt_three_halves hγ₂ hγ₂'
  set D := c₀ + (1 - c₀) * μ; set E := (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ
  have hE := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hlt : (3 / 2 : ℝ) * D < E := by
    rcases hc₀.eq_or_lt with rfl | hc
    · dsimp only [D, E]; nlinarith
    · have := mul_pos (by linarith : 0 < (γ₁ - 1)⁻¹ - 3 / 2) hc
      have := mul_nonneg (by linarith : 0 ≤ (γ₂ - 1)⁻¹ - 3 / 2)
        (mul_nonneg (sub_nonneg.mpr hc₁) hμ.le)
      dsimp only [D, E]; linarith
  rw [show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) = E by dsimp only [E]; ring]
  linarith [(div_lt_iff₀ hE).mpr (by linarith : D < 2 / 3 * E)]

end MixtureAdiabaticIndex

section QuadraticRootHelper

private lemma mul_pos_iff_of_neg_l {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun _ ↦ by nlinarith, fun hb ↦ mul_pos_of_neg_of_neg ha hb⟩
private lemma mul_neg_iff_of_neg_l {a b : ℝ} (ha : a < 0) : a * b < 0 ↔ 0 < b :=
  ⟨fun _ ↦ by nlinarith, fun hb ↦ mul_neg_of_neg_of_pos ha hb⟩
private lemma mul_neg_iff_of_pos_l {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun _ ↦ by nlinarith, fun hb ↦ mul_neg_of_pos_of_neg ha hb⟩
private lemma mul_neg_iff_of_pos_r {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 :=
  ⟨fun _ ↦ by nlinarith, fun ha ↦ mul_neg_of_neg_of_pos ha hb⟩

private lemma homogQuad_neg_pos_iff {a b c μ : ℝ} (ha : a < 0) (hc : 0 < c) (hμ : 0 < μ) :
    let u := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    let cStar := μ * u / (1 + μ * u)
    0 < u ∧ cStar ∈ Set.Ioo 0 1 ∧ (∀ c₀ ∈ Set.Ico (0 : ℝ) 1,
      (a * c₀ ^ 2 + b * c₀ * ((1 - c₀) * μ) + c * ((1 - c₀) * μ) ^ 2 = 0 ↔ c₀ = cStar) ∧
      (0 < a * c₀ ^ 2 + b * c₀ * ((1 - c₀) * μ) + c * ((1 - c₀) * μ) ^ 2 ↔ c₀ < cStar) ∧
      (a * c₀ ^ 2 + b * c₀ * ((1 - c₀) * μ) + c * ((1 - c₀) * μ) ^ 2 < 0 ↔ cStar < c₀)) := by
  dsimp only; set Δ := b ^ 2 - 4 * a * c; set s := Real.sqrt Δ
  set u := (-b - s) / (2 * a); set v := (-b + s) / (2 * a); set cStar := μ * u / (1 + μ * u)
  have hΔ : 0 < Δ := by dsimp only [Δ]; nlinarith
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have habs : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (by dsimp only [Δ]; nlinarith)
  have hu : 0 < u := div_pos_of_neg_of_neg (by linarith [neg_le_abs b]) (by linarith)
  have hv : v < 0 := div_neg_of_pos_of_neg (by linarith [le_abs_self b]) (by linarith)
  have hden_star : 0 < 1 + μ * u := by positivity
  refine ⟨hu, ⟨div_pos (mul_pos hμ hu) hden_star,
    (div_lt_one hden_star).mpr (by linarith [mul_pos hμ hu])⟩, fun c₀ hc₀ ↦ ?_⟩
  set y := (1 - c₀) * μ; have hy : 0 < y := mul_pos (sub_pos.mpr hc₀.2) hμ
  set t := c₀ / y; have ht : 0 ≤ t := div_nonneg hc₀.1 hy.le
  have hfac : a * c₀ ^ 2 + b * c₀ * y + c * y ^ 2 = y ^ 2 * a * (t - u) * (t - v) := by
    have hq : a * t ^ 2 + b * t + c = a * (t - u) * (t - v) := by
      dsimp only [u, v]; have ha0 : a ≠ 0 := ha.ne
      rw [show a * t ^ 2 + b * t + c =
        ((2 * a * t + b) ^ 2 - Δ) / (4 * a) by dsimp only [Δ]; field_simp; ring, ← hs_sq]
      field_simp; ring
    rw [← show y ^ 2 * (a * t ^ 2 + b * t + c) = a * c₀ ^ 2 + b * c₀ * y + c * y ^ 2 by
      dsimp only [t]; field_simp [hy.ne'], hq]; ring
  have hK : y ^ 2 * a * (t - v) * ((1 + μ * u) / y) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hy) ha) (by linarith)) (div_pos hden_star hy)
  have hprod : a * c₀ ^ 2 + b * c₀ * y + c * y ^ 2 =
      (y ^ 2 * a * (t - v) * ((1 + μ * u) / y)) * (c₀ - cStar) := by
    rw [hfac, show t - u = (1 + μ * u) / y * (c₀ - cStar) by
      dsimp only [t, cStar, y]; field_simp [hy.ne', hden_star.ne', hμ.ne',
        (sub_pos.mpr hc₀.2).ne']; ring]; ring
  rw [hprod, mul_eq_zero, mul_pos_iff_of_neg_l hK, mul_neg_iff_of_neg_l hK]
  exact ⟨⟨fun h ↦ sub_eq_zero.mp (h.resolve_left hK.ne), fun h ↦ Or.inr (sub_eq_zero.mpr h)⟩,
    sub_neg, sub_pos⟩

end QuadraticRootHelper

section M20Threshold

/-- Quadratic numerator `qM20` governing $M_{20}^2 - 1$: $5 \mu E - 3 D (D + E)$. -/
def qM20 (γ₁ γ₂ μ c₀ : ℝ) : ℝ :=
  let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
  let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ; 5 * μ * E - 3 * D * (D + E)
/-- Defining equation of `qM20`. -/
theorem qM20_def (γ₁ γ₂ μ c₀ : ℝ) : qM20 γ₁ γ₂ μ c₀ =
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    5 * μ * E - 3 * D * (D + E) := by rfl

/-- Exact decomposition $M_{20}^2 - 1 = \frac{q_{M_{20}}}{3 D (D + E)}$ under `mixGamma`. -/
theorem m20_sq_sub_one_eq {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ ^ 2 - 1 = qM20 γ₁ γ₂ μ c₀ / (3 * D * (D + E)) := by
  dsimp only; set D := c₀ + (1 - c₀) * μ; set E := (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ
  have hD : 0 < D := mixDen_pos hμ hc₀ hc₁; have hE : 0 < E := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hγ₀ : 0 < mixGamma γ₁ γ₂ μ c₀ := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁)
  rw [m20_def, Real.sq_sqrt (by positivity), mixGamma_def, qM20_def]
  change 5 * μ / (3 * (1 + D / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1))) * D) - 1 =
    (5 * μ * E - 3 * D * (D + E)) / (3 * D * (D + E))
  rw [show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) = E by dsimp only [E]; ring]
  field_simp [hD.ne', hE.ne', (add_pos hD hE).ne']; ring

/-- Positivity of $M_{20}$ under `mixGamma`. -/
theorem m20_mixGamma_pos {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : 0 < m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  rw [m20_def]; have := mixDen_pos hμ hc₀ hc₁
  have := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁)
  exact Real.sqrt_pos.mpr (by positivity)

private lemma m20_sign_iff {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let m := m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀; let q := qM20 γ₁ γ₂ μ c₀
    (m < 1 ↔ q < 0) ∧ (m = 1 ↔ q = 0) ∧ (1 < m ↔ 0 < q) := by
  dsimp only; set m := m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀; set q := qM20 γ₁ γ₂ μ c₀
  have hm := m20_mixGamma_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hD := mixDen_pos hμ hc₀ hc₁; have hE := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  set K := 3 * (c₀ + (1 - c₀) * μ) *
    ((c₀ + (1 - c₀) * μ) + ((γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ))
  have hK : 0 < K := by positivity
  have heq := m20_sq_sub_one_eq hγ₁ hγ₂ hμ hc₀ hc₁; dsimp only at heq
  have hmul : (m - 1) * ((m + 1) * K) = q := by nlinarith [(div_eq_iff hK.ne').mp heq.symm]
  have hpos : 0 < (m + 1) * K := by positivity
  rw [← hmul, mul_neg_iff_of_pos_r hpos, mul_eq_zero, or_iff_left hpos.ne',
    mul_pos_iff_of_pos_right hpos, sub_neg, sub_eq_zero, sub_pos]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Positivity of `qM20` at $c_0 = 0$ for $1 < \gamma_2 < 5/3$ and $\mu > 0$. -/
theorem qM20_zero {γ₁ γ₂ μ : ℝ} (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : 0 < μ) :
    0 < qM20 γ₁ γ₂ μ 0 := by
  rw [qM20_def]; have hB := inv_gt_three_halves hγ₂ hγ₂'
  rw [show (let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹; let D := (0 : ℝ) + (1 - 0) * μ
    let E := A * 0 + B * (1 - 0) * μ; 5 * μ * E - 3 * D * (D + E)) =
      μ ^ 2 * (2 * (γ₂ - 1)⁻¹ - 3) by ring]
  exact mul_pos (sq_pos_of_pos hμ) (by linarith)

/-- Evaluation of `qM20` at $c_0 = 1$: $\frac{5\mu - 3\gamma_1}{\gamma_1 - 1}$. -/
theorem qM20_one {γ₁ γ₂ μ : ℝ} (hγ₁ : γ₁ ≠ 1) :
    qM20 γ₁ γ₂ μ 1 = (5 * μ - 3 * γ₁) / (γ₁ - 1) := by
  rw [qM20_def]; dsimp only; field_simp [sub_ne_zero.mpr hγ₁]; ring

/-- Homogeneous quadratic expansion of `qM20` in $c_0$ and $(1 - c_0)\mu$. -/
theorem qM20_eq_quad {γ₁ γ₂ μ : ℝ} (hγ₁ : γ₁ ≠ 1) (c₀ : ℝ) :
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let C₂ := (5 * μ - 3 * γ₁) / (γ₁ - 1); let C₁ := 2 * A + (5 * μ - 3) * B - 6
    let C₀ := 2 * B - 3
    qM20 γ₁ γ₂ μ c₀ = C₂ * c₀ ^ 2 + C₁ * c₀ * ((1 - c₀) * μ) + C₀ * ((1 - c₀) * μ) ^ 2 := by
  dsimp only; rw [qM20_def]
  rw [show (5 * μ - 3 * γ₁) / (γ₁ - 1) = (5 * μ - 3) * (γ₁ - 1)⁻¹ - 3 by
    field_simp [sub_ne_zero.mpr hγ₁]; ring]; ring

/-- Closed-form threshold $c_0^*(\mu)$ solving $M_{20}(c_0^*, \mu) = 1$ for
$0 < \mu \le \frac{3}{5}\gamma_1$. -/
def c0Star (γ₁ γ₂ μ : ℝ) : ℝ :=
  if μ = 3 / 5 * γ₁ then 1 else
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹; let C₂ := (5 * μ - 3 * γ₁) / (γ₁ - 1)
    let C₁ := 2 * A + (5 * μ - 3) * B - 6; let C₀ := 2 * B - 3
    let u := (-C₁ - Real.sqrt (C₁ ^ 2 - 4 * C₂ * C₀)) / (2 * C₂); μ * u / (1 + μ * u)
/-- Defining equation of `c0Star`. -/
theorem c0Star_def (γ₁ γ₂ μ : ℝ) : c0Star γ₁ γ₂ μ =
    if μ = 3 / 5 * γ₁ then 1 else
      let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹; let C₂ := (5 * μ - 3 * γ₁) / (γ₁ - 1)
      let C₁ := 2 * A + (5 * μ - 3) * B - 6; let C₀ := 2 * B - 3
      let u := (-C₁ - Real.sqrt (C₁ ^ 2 - 4 * C₂ * C₀)) / (2 * C₂); μ * u / (1 + μ * u) := by rfl

/-- Boundary value `c0Star γ₁ γ₂ (3 / 5 * γ₁) = 1` in Case $\mathrm{A}_4$. -/
theorem c0Star_eq_one {γ₁ γ₂ μ : ℝ} (hμ : μ = 3 / 5 * γ₁) : c0Star γ₁ γ₂ μ = 1 := by
  rw [c0Star_def]; split_ifs; rfl

private lemma c0Star_quad_spec {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 5 * γ₁) :
    c0Star γ₁ γ₂ μ ∈ Set.Ioo 0 1 ∧ ∀ c₀ ∈ Set.Ico (0 : ℝ) 1,
      (qM20 γ₁ γ₂ μ c₀ = 0 ↔ c₀ = c0Star γ₁ γ₂ μ) ∧
      (0 < qM20 γ₁ γ₂ μ c₀ ↔ c₀ < c0Star γ₁ γ₂ μ) ∧
      (qM20 γ₁ γ₂ μ c₀ < 0 ↔ c0Star γ₁ γ₂ μ < c₀) := by
  have hC₂ : (5 * μ - 3 * γ₁) / (γ₁ - 1) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hγ₁)
  have hB := inv_gt_three_halves hγ₂ hγ₂'
  have hspec := homogQuad_neg_pos_iff (b := 2 * (γ₁ - 1)⁻¹ + (5 * μ - 3) * (γ₂ - 1)⁻¹ - 6)
    hC₂ (by linarith : 0 < 2 * (γ₂ - 1)⁻¹ - 3) hμ₀; dsimp only at hspec
  have hcStar : c0Star γ₁ γ₂ μ = let C₂ := (5 * μ - 3 * γ₁) / (γ₁ - 1)
      let C₁ := 2 * (γ₁ - 1)⁻¹ + (5 * μ - 3) * (γ₂ - 1)⁻¹ - 6; let C₀ := 2 * (γ₂ - 1)⁻¹ - 3
      let u := (-C₁ - Real.sqrt (C₁ ^ 2 - 4 * C₂ * C₀)) / (2 * C₂); μ * u / (1 + μ * u) := by
    rw [c0Star_def, ite_eq_right_iff.mpr fun h ↦ absurd h hμ₁.ne]
  rw [← hcStar] at hspec
  refine ⟨hspec.2.1, fun c₀ hc₀ ↦ ?_⟩; rw [qM20_eq_quad hγ₁.ne' c₀]; exact hspec.2.2 c₀ hc₀

/-- Strict interior membership $c_0^*(\mu) \in (0, 1)$ when $0 < \mu < \frac{3}{5}\gamma_1$. -/
theorem c0Star_mem_Ioo {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 5 * γ₁) : c0Star γ₁ γ₂ μ ∈ Set.Ioo 0 1 :=
  (c0Star_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).1

/-- For $\mu \ge \frac{3}{5}\gamma_1$, $M_{20}(\gamma_0(c_0), c_0) > 1$ on $c_0 \in [0, 1)$. -/
theorem m20_gt_one_of_ge_caseA_threshold {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hγ₂' : γ₂ < 5 / 3) (hμ : 3 / 5 * γ₁ ≤ μ) (hc₀ : c₀ ∈ Set.Ico (0 : ℝ) 1) :
    1 < m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  have hμ₀ : 0 < μ := by linarith
  rw [(m20_sign_iff hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2.le).2.2, qM20_eq_quad hγ₁.ne' c₀]
  set A := (γ₁ - 1)⁻¹; set B := (γ₂ - 1)⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr hγ₁); have hB := inv_gt_three_halves hγ₂ hγ₂'
  have hC₂ : 0 ≤ (5 * μ - 3 * γ₁) / (γ₁ - 1) := div_nonneg (by linarith) (sub_pos.mpr hγ₁).le
  have h5μ : 3 / A ≤ 5 * μ - 3 := by
    have : 3 / A = 3 * (γ₁ - 1) := by dsimp only [A]; rw [div_inv_eq_mul]
    linarith
  have hC₁ : 0 < 2 * A + (5 * μ - 3) * B - 6 := by
    have := mul_le_mul_of_nonneg_right h5μ (by linarith : 0 ≤ B)
    have := mul_lt_mul_of_pos_left hB (div_pos (by norm_num : (0 : ℝ) < 3) hA)
    have : 0 ≤ (2 * A - 3) ^ 2 / (2 * A) := div_nonneg (sq_nonneg _) (by linarith)
    have : 2 * A + 3 / A * (3 / 2) - 6 = (2 * A - 3) ^ 2 / (2 * A) := by field_simp [hA.ne']; ring
    linarith
  have hy : 0 < (1 - c₀) * μ := mul_pos (sub_pos.mpr hc₀.2) hμ₀
  have := mul_nonneg hC₂ (sq_nonneg c₀); have := mul_nonneg (mul_nonneg hC₁.le hc₀.1) hy.le
  have := mul_pos (by linarith : 0 < 2 * B - 3) (sq_pos_of_pos hy); linarith

/-- At $c_0 = c_0^*(\mu)$ with $0 < \mu \le \frac{3}{5}\gamma_1$, $M_{20}(c_0^*, \mu) = 1$. -/
theorem m20_c0Star_eq_one {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 5 * γ₁) :
    m20 μ (mixGamma γ₁ γ₂ μ (c0Star γ₁ γ₂ μ)) (c0Star γ₁ γ₂ μ) = 1 := by
  rcases hμ₁.eq_or_lt with rfl | hlt
  · rw [c0Star_eq_one rfl, (m20_sign_iff hγ₁ hγ₂ hμ₀ zero_le_one le_rfl).2.1, qM20_one hγ₁.ne']
    ring
  · have hm := c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hlt
    rw [(m20_sign_iff hγ₁ hγ₂ hμ₀ hm.1.le hm.2.le).2.1]
    exact ((c0Star_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hlt).2 _ ⟨hm.1.le, hm.2⟩).1.mpr rfl

/-- Sub-threshold positivity $M_{20} > 1$ for $c_0 \in [0, c_0^*(\mu))$. -/
theorem m20_gt_one_of_lt_c0Star {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 5 * γ₁)
    (hc₀ : c₀ ∈ Set.Ico 0 (c0Star γ₁ γ₂ μ)) : 1 < m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  rcases hμ₁.eq_or_lt with rfl | hlt
  · rw [c0Star_eq_one rfl] at hc₀; exact m20_gt_one_of_ge_caseA_threshold hγ₁ hγ₂ hγ₂' le_rfl hc₀
  · have hc₁ := lt_trans hc₀.2 (c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hlt).2
    rw [(m20_sign_iff hγ₁ hγ₂ hμ₀ hc₀.1 hc₁.le).2.2]
    exact ((c0Star_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hlt).2 c₀ ⟨hc₀.1, hc₁⟩).2.1.mpr hc₀.2

/-- Super-threshold negativity $M_{20} < 1$ for $c_0 \in (c_0^*(\mu), 1]$. -/
theorem m20_lt_one_of_c0Star_lt {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 5 * γ₁)
    (hc₀ : c₀ ∈ Set.Ioc (c0Star γ₁ γ₂ μ) 1) : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1 := by
  have hc₀_ge : 0 ≤ c₀ := le_of_lt (lt_trans (c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).1 hc₀.1)
  rw [(m20_sign_iff hγ₁ hγ₂ hμ₀ hc₀_ge hc₀.2).1]
  rcases hc₀.2.eq_or_lt with rfl | hc₁
  · rw [qM20_one hγ₁.ne']; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hγ₁)
  · exact ((c0Star_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).2 c₀ ⟨hc₀_ge, hc₁⟩).2.2.mpr hc₀.1

/-- Existence and uniqueness of $c_0^* \in (0, 1)$ solving $M_{20}(c_0, \mu) = 1$. -/
theorem existsUnique_c0Star {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 5 * γ₁) :
    ∃! c₀ ∈ Set.Ioo (0 : ℝ) 1, m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ = 1 := by
  refine ⟨c0Star γ₁ γ₂ μ, ⟨c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hμ₁,
    m20_c0Star_eq_one hγ₁ hγ₂ hγ₂' hμ₀ hμ₁.le⟩, ?_⟩
  rintro c₀ ⟨hc₀, heq⟩
  rcases lt_trichotomy c₀ (c0Star γ₁ γ₂ μ) with hlt | rfl | hgt
  · linarith [m20_gt_one_of_lt_c0Star hγ₁ hγ₂ hγ₂' hμ₀ hμ₁.le ⟨hc₀.1.le, hlt⟩]
  · rfl
  · linarith [m20_lt_one_of_c0Star_lt hγ₁ hγ₂ hγ₂' hμ₀ hμ₁ ⟨hgt, hc₀.2.le⟩]

end M20Threshold

section AsymptoteAnalysis

/-- Numerator `qAsym` governing $10 \frac{m_0}{m_2} - 3(\gamma_0 - 1)$: $10 \mu E - 3 D^2$. -/
def qAsym (γ₁ γ₂ μ c₀ : ℝ) : ℝ :=
  let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
  let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ; 10 * μ * E - 3 * D ^ 2
/-- Defining equation of `qAsym`. -/
theorem qAsym_def (γ₁ γ₂ μ c₀ : ℝ) : qAsym γ₁ γ₂ μ c₀ =
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    10 * μ * E - 3 * D ^ 2 := by rfl

/-- Exact denominator identity $10 \frac{\mu}{D} - 3(\gamma_0 - 1) = \frac{q_{\mathrm{asym}}}
{D E}$. -/
theorem ten_mul_massRatio_sub_eq {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    10 * (μ / D) - 3 * (mixGamma γ₁ γ₂ μ c₀ - 1) = qAsym γ₁ γ₂ μ c₀ / (D * E) := by
  dsimp only; set D := c₀ + (1 - c₀) * μ; set E := (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ
  have hD : 0 < D := mixDen_pos hμ hc₀ hc₁; have hE : 0 < E := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  rw [mixGamma_def, qAsym_def]
  change 10 * (μ / D) - 3 * (1 + D / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1)) - 1) =
    (10 * μ * E - 3 * D ^ 2) / (D * E)
  rw [show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) = E by dsimp only [E]; ring]
  field_simp [hD.ne', hE.ne']; ring

/-- Strict ordering $q_{M_{20}} < q_{\mathrm{asym}}$ on $c_0 \in [0, 1]$. -/
theorem qAsym_gt_qM20 {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : qM20 γ₁ γ₂ μ c₀ < qAsym γ₁ γ₂ μ c₀ := by
  have hD := mixDen_pos hμ hc₀ hc₁; have hE := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hdiff : qAsym γ₁ γ₂ μ c₀ - qM20 γ₁ γ₂ μ c₀ = (5 * μ + 3 * (c₀ + (1 - c₀) * μ)) *
      ((γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ) := by
    rw [qAsym_def, qM20_def]; dsimp only; ring
  have hpos : 0 < (5 * μ + 3 * (c₀ + (1 - c₀) * μ)) *
      ((γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ) := by positivity
  linarith

private lemma qAsym_eq_quad {γ₁ γ₂ μ : ℝ} (hγ₁ : γ₁ ≠ 1) (c₀ : ℝ) :
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let K₂ := (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1); let K₁ := 10 * μ * B + 10 * A - 6
    let K₀ := 10 * B - 3
    qAsym γ₁ γ₂ μ c₀ = K₂ * c₀ ^ 2 + K₁ * c₀ * ((1 - c₀) * μ) + K₀ * ((1 - c₀) * μ) ^ 2 := by
  dsimp only; rw [qAsym_def]
  rw [show (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1) = 10 * μ * (γ₁ - 1)⁻¹ - 3 by
    field_simp [sub_ne_zero.mpr hγ₁]]; ring

/-- When $\mu > \frac{3}{10}(\gamma_1 - 1)$, $q_{\mathrm{asym}} > 0$ on all of $[0, 1]$. -/
theorem qAsym_pos_of_gt_asymThreshold {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : 3 / 10 * (γ₁ - 1) < μ)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) : 0 < qAsym γ₁ γ₂ μ c₀ := by
  have hμ₀ : 0 < μ := lt_trans (mul_pos (by norm_num) (sub_pos.mpr hγ₁)) hμ
  rw [qAsym_eq_quad hγ₁.ne' c₀]
  have hA := inv_gt_three_halves hγ₁ hγ₁'; have hB := inv_gt_three_halves hγ₂ hγ₂'
  have hK₂ : 0 < (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1) := div_pos (by linarith) (sub_pos.mpr hγ₁)
  have hK₁ : 0 < 10 * μ * (γ₂ - 1)⁻¹ + 10 * (γ₁ - 1)⁻¹ - 6 := by nlinarith
  have hK₀ : 0 < 10 * (γ₂ - 1)⁻¹ - 3 := by linarith
  rcases hc₀.1.eq_or_lt with rfl | hc
  · nlinarith [sq_pos_of_pos (by linarith : 0 < (1 - (0 : ℝ)) * μ)]
  · have hy : 0 ≤ (1 - c₀) * μ := mul_nonneg (sub_nonneg.mpr hc₀.2) hμ₀.le
    have := mul_pos hK₂ (sq_pos_of_pos hc); have := mul_nonneg (mul_nonneg hK₁.le hc.le) hy
    have := mul_nonneg hK₀.le (sq_nonneg ((1 - c₀) * μ)); linarith

/-- Closed-form asymptote $c_{\mathrm{asym}}(\mu)$ solving $q_{\mathrm{asym}} = 0$ for
$0 < \mu \le \frac{3}{10}(\gamma_1 - 1)$. -/
def cAsym (γ₁ γ₂ μ : ℝ) : ℝ :=
  if μ = 3 / 10 * (γ₁ - 1) then 1 else
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹; let K₂ := (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1)
    let K₁ := 10 * μ * B + 10 * A - 6; let K₀ := 10 * B - 3
    let u := (-K₁ - Real.sqrt (K₁ ^ 2 - 4 * K₂ * K₀)) / (2 * K₂); μ * u / (1 + μ * u)
/-- Defining equation of `cAsym`. -/
theorem cAsym_def (γ₁ γ₂ μ : ℝ) : cAsym γ₁ γ₂ μ =
    if μ = 3 / 10 * (γ₁ - 1) then 1 else
      let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹; let K₂ := (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1)
      let K₁ := 10 * μ * B + 10 * A - 6; let K₀ := 10 * B - 3
      let u := (-K₁ - Real.sqrt (K₁ ^ 2 - 4 * K₂ * K₀)) / (2 * K₂); μ * u / (1 + μ * u) := by rfl

/-- Boundary value `cAsym γ₁ γ₂ (3 / 10 * (γ₁ - 1)) = 1`. -/
theorem cAsym_eq_one {γ₁ γ₂ μ : ℝ} (hμ : μ = 3 / 10 * (γ₁ - 1)) : cAsym γ₁ γ₂ μ = 1 := by
  rw [cAsym_def]; split_ifs; rfl

private lemma cAsym_quad_spec {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 10 * (γ₁ - 1)) :
    cAsym γ₁ γ₂ μ ∈ Set.Ioo 0 1 ∧ ∀ c₀ ∈ Set.Ico (0 : ℝ) 1,
      (qAsym γ₁ γ₂ μ c₀ = 0 ↔ c₀ = cAsym γ₁ γ₂ μ) ∧
      (0 < qAsym γ₁ γ₂ μ c₀ ↔ c₀ < cAsym γ₁ γ₂ μ) ∧
      (qAsym γ₁ γ₂ μ c₀ < 0 ↔ cAsym γ₁ γ₂ μ < c₀) := by
  have hK₂ : (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hγ₁)
  have hB := inv_gt_three_halves hγ₂ hγ₂'
  have hspec := homogQuad_neg_pos_iff (b := 10 * μ * (γ₂ - 1)⁻¹ + 10 * (γ₁ - 1)⁻¹ - 6)
    hK₂ (by linarith : 0 < 10 * (γ₂ - 1)⁻¹ - 3) hμ₀; dsimp only at hspec
  have hcAsym : cAsym γ₁ γ₂ μ = let K₂ := (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1)
      let K₁ := 10 * μ * (γ₂ - 1)⁻¹ + 10 * (γ₁ - 1)⁻¹ - 6; let K₀ := 10 * (γ₂ - 1)⁻¹ - 3
      let u := (-K₁ - Real.sqrt (K₁ ^ 2 - 4 * K₂ * K₀)) / (2 * K₂); μ * u / (1 + μ * u) := by
    rw [cAsym_def, ite_eq_right_iff.mpr fun h ↦ absurd h hμ₁.ne]
  rw [← hcAsym] at hspec
  refine ⟨hspec.2.1, fun c₀ hc₀ ↦ ?_⟩; rw [qAsym_eq_quad hγ₁.ne' c₀]; exact hspec.2.2 c₀ hc₀

/-- Strict interior membership $c_{\mathrm{asym}}(\mu) \in (0, 1)$. -/
theorem cAsym_mem_Ioo {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 10 * (γ₁ - 1)) : cAsym γ₁ γ₂ μ ∈ Set.Ioo 0 1 :=
  (cAsym_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).1

/-- Membership $c_{\mathrm{asym}}(\mu) \in (0, 1]$ for
$0 < \mu \le \frac{3}{10}(\gamma_1 - 1)$. -/
theorem cAsym_mem_Ioc {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 10 * (γ₁ - 1)) : cAsym γ₁ γ₂ μ ∈ Set.Ioc 0 1 := by
  rcases hμ₁.eq_or_lt with rfl | hlt
  · rw [cAsym_eq_one rfl]; exact ⟨zero_lt_one, le_rfl⟩
  · have h := cAsym_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hlt; exact ⟨h.1, h.2.le⟩

/-- Vanishing $q_{\mathrm{asym}}(c_{\mathrm{asym}}) = 0$. -/
theorem qAsym_cAsym_eq_zero {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 10 * (γ₁ - 1)) : qAsym γ₁ γ₂ μ (cAsym γ₁ γ₂ μ) = 0 := by
  rcases hμ₁.eq_or_lt with hEq | hlt
  · rw [cAsym_eq_one hEq, qAsym_eq_quad hγ₁.ne' 1, hEq]; ring
  · have hm := cAsym_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hlt
    exact ((cAsym_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hlt).2 _ ⟨hm.1.le, hm.2⟩).1.mpr rfl

/-- Positivity $q_{\mathrm{asym}} > 0$ on $[0, c_{\mathrm{asym}})$. -/
theorem qAsym_pos_of_lt_cAsym {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 10 * (γ₁ - 1))
    (hc₀ : c₀ ∈ Set.Ico 0 (cAsym γ₁ γ₂ μ)) : 0 < qAsym γ₁ γ₂ μ c₀ := by
  rcases hμ₁.eq_or_lt with hEq | hlt
  · rw [cAsym_eq_one hEq] at hc₀; rw [qAsym_eq_quad hγ₁.ne' c₀]
    have hK₂ : (10 * μ - 3 * (γ₁ - 1)) / (γ₁ - 1) = 0 := by rw [hEq]; ring
    have hA := inv_gt_three_halves hγ₁ hγ₁'; have hB := inv_gt_three_halves hγ₂ hγ₂'
    have hK₁ : 0 < 10 * μ * (γ₂ - 1)⁻¹ + 10 * (γ₁ - 1)⁻¹ - 6 := by nlinarith
    have hy : 0 < (1 - c₀) * μ := mul_pos (sub_pos.mpr hc₀.2) hμ₀
    have := mul_nonneg (mul_nonneg hK₁.le hc₀.1) hy.le
    have := mul_pos (by linarith : 0 < 10 * (γ₂ - 1)⁻¹ - 3) (sq_pos_of_pos hy)
    rw [hK₂, zero_mul, zero_add]; linarith
  · have hm := cAsym_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hlt
    exact ((cAsym_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hlt).2 c₀ ⟨hc₀.1, lt_trans hc₀.2 hm.2⟩).2.1.mpr hc₀.2

/-- Negativity $q_{\mathrm{asym}} < 0$ on $(c_{\mathrm{asym}}, 1]$. -/
theorem qAsym_neg_of_cAsym_lt {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 3 / 10 * (γ₁ - 1)) (hc₀ : c₀ ∈ Set.Ioc (cAsym γ₁ γ₂ μ) 1) :
    qAsym γ₁ γ₂ μ c₀ < 0 := by
  have hc₀_ge : 0 ≤ c₀ := le_of_lt (lt_trans (cAsym_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).1 hc₀.1)
  rcases hc₀.2.eq_or_lt with rfl | hc₁
  · rw [qAsym_eq_quad hγ₁.ne' 1]
    simpa [sub_zero, mul_zero, zero_mul, add_zero] using
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hγ₁)
  · exact ((cAsym_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).2 c₀ ⟨hc₀_ge, hc₁⟩).2.2.mpr hc₀.1

/-- Strict ordering $c_0^*(\mu) < c_{\mathrm{asym}}(\mu)$. -/
theorem c0Star_lt_cAsym {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 10 * (γ₁ - 1)) : c0Star γ₁ γ₂ μ < cAsym γ₁ γ₂ μ := by
  have hltA : μ < 3 / 5 * γ₁ := by linarith
  have hstar := c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hltA
  rcases hμ₁.eq_or_lt with hEq | hlt
  · rw [cAsym_eq_one hEq]; exact hstar.2
  · have hqM := ((c0Star_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hltA).2 _ ⟨hstar.1.le, hstar.2⟩).1.mpr rfl
    have hqA : 0 < qAsym γ₁ γ₂ μ (c0Star γ₁ γ₂ μ) := by
      linarith [qAsym_gt_qM20 hγ₁ hγ₂ hμ₀ hstar.1.le hstar.2.le]
    exact ((cAsym_quad_spec hγ₁ hγ₂ hγ₂' hμ₀ hlt).2 _ ⟨hstar.1.le, hstar.2⟩).2.1.mp hqA

/-- Existence and uniqueness of the asymptote concentration $c_{\mathrm{asym}} \in (0, 1]$. -/
theorem existsUnique_cAsym {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 10 * (γ₁ - 1)) :
    ∃! c₀ ∈ Set.Ioc (0 : ℝ) 1, qAsym γ₁ γ₂ μ c₀ = 0 := by
  refine ⟨cAsym γ₁ γ₂ μ, ⟨cAsym_mem_Ioc hγ₁ hγ₂ hγ₂' hμ₀ hμ₁,
    qAsym_cAsym_eq_zero hγ₁ hγ₂ hγ₂' hμ₀ hμ₁⟩, ?_⟩
  rintro c₀ ⟨hc₀, heq⟩
  rcases lt_trichotomy c₀ (cAsym γ₁ γ₂ μ) with hlt | rfl | hgt
  · linarith [qAsym_pos_of_lt_cAsym hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hμ₁ ⟨hc₀.1.le, hlt⟩]
  · rfl
  · rcases hμ₁.eq_or_lt with hEq | hltμ
    · rw [cAsym_eq_one hEq] at hgt; linarith [hc₀.2]
    · linarith [qAsym_neg_of_cAsym_lt hγ₁ hγ₂ hγ₂' hμ₀ hltμ ⟨hgt, hc₀.2⟩]

end AsymptoteAnalysis

section PostShockSonicCurve

private lemma postShockCharMach_sign_iff {mAlpha0 γ₀ M₀ : ℝ}
    (hm : 0 ≤ mAlpha0) (hγ₀ : 1 < γ₀) (hM₀ : 1 ≤ M₀) :
    let P := (2 * γ₀ * mAlpha0 ^ 2 - γ₀ + 1) * M₀ ^ 2 - ((γ₀ - 1) * mAlpha0 ^ 2 + 2)
    (M₀ < postShockCharMach mAlpha0 γ₀ M₀ ↔ 0 < P) ∧
      (postShockCharMach mAlpha0 γ₀ M₀ = M₀ ↔ P = 0) ∧
      (postShockCharMach mAlpha0 γ₀ M₀ < M₀ ↔ P < 0) := by
  dsimp only; have hγ1 : 0 < γ₀ - 1 := sub_pos.mpr hγ₀
  have hfac2 : 0 < 1 + γ₀ * (2 * M₀ ^ 2 - 1) := by nlinarith [sq_nonneg (M₀ - 1)]
  set rad := (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / ((γ₀ + 1) ^ 2 * M₀ ^ 2)
  set S := mAlpha0 * Real.sqrt rad; set r := (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) * M₀)
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hsub : M₀ - 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) = r := by
    dsimp only [r]; field_simp [(by linarith : γ₀ + 1 ≠ 0), (by linarith : M₀ ≠ 0)]; ring
  have hsq : S ^ 2 - r ^ 2 = (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) ^ 2 * M₀ ^ 2) *
      ((2 * γ₀ * mAlpha0 ^ 2 - γ₀ + 1) * M₀ ^ 2 - ((γ₀ - 1) * mAlpha0 ^ 2 + 2)) := by
    dsimp only [S, r]; rw [mul_pow, Real.sq_sqrt hrad.le]; dsimp only [rad]
    field_simp [(by linarith : γ₀ + 1 ≠ 0), (by linarith : M₀ ≠ 0)]; ring
  have hpos_sum : 0 < S + r :=
    add_pos_of_nonneg_of_pos (mul_nonneg hm (Real.sqrt_nonneg _)) (by positivity)
  have hpos_sc : 0 < (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) ^ 2 * M₀ ^ 2) := by positivity
  have hmul : (postShockCharMach mAlpha0 γ₀ M₀ - M₀) * (S + r) =
      (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) ^ 2 * M₀ ^ 2) *
        ((2 * γ₀ * mAlpha0 ^ 2 - γ₀ + 1) * M₀ ^ 2 - ((γ₀ - 1) * mAlpha0 ^ 2 + 2)) := by
    rw [postShockCharMach_def, show 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + S - M₀ =
      S - (M₀ - 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀)) by ring, hsub,
      show (S - r) * (S + r) = S ^ 2 - r ^ 2 by ring, hsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, ← mul_pos_iff_of_pos_right hpos_sum, hmul, mul_pos_iff_of_pos_left hpos_sc]
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_right hpos_sum.ne', hmul,
      mul_eq_zero_iff_left hpos_sc.ne']
  · rw [← sub_neg, ← mul_neg_iff_of_pos_r hpos_sum, hmul, mul_neg_iff_of_pos_l hpos_sc]

/-- Polynomial characterization of $M_0 < M_{\alpha\mathrm{I}}(M_{\alpha 0}, \gamma_0, M_0)$. -/
theorem postShockCharMach_gt_self_iff {mAlpha0 γ₀ M₀ : ℝ} (hm : 0 ≤ mAlpha0) (hγ₀ : 1 < γ₀)
    (hM₀ : 1 ≤ M₀) : M₀ < postShockCharMach mAlpha0 γ₀ M₀ ↔
      (γ₀ - 1) * mAlpha0 ^ 2 + 2 < (2 * γ₀ * mAlpha0 ^ 2 - γ₀ + 1) * M₀ ^ 2 := by
  rw [(postShockCharMach_sign_iff hm hγ₀ hM₀).1, sub_pos]

/-- Polynomial characterization of $M_{\alpha\mathrm{I}}(M_{\alpha 0}, \gamma_0, M_0) = M_0$. -/
theorem postShockCharMach_eq_self_iff {mAlpha0 γ₀ M₀ : ℝ} (hm : 0 ≤ mAlpha0) (hγ₀ : 1 < γ₀)
    (hM₀ : 1 ≤ M₀) : postShockCharMach mAlpha0 γ₀ M₀ = M₀ ↔
      (2 * γ₀ * mAlpha0 ^ 2 - γ₀ + 1) * M₀ ^ 2 = (γ₀ - 1) * mAlpha0 ^ 2 + 2 := by
  rw [(postShockCharMach_sign_iff hm hγ₀ hM₀).2.1, sub_eq_zero]

/-- Polynomial characterization of $M_{\alpha\mathrm{I}}(M_{\alpha 0}, \gamma_0, M_0) < M_0$. -/
theorem postShockCharMach_lt_self_iff {mAlpha0 γ₀ M₀ : ℝ} (hm : 0 ≤ mAlpha0) (hγ₀ : 1 < γ₀)
    (hM₀ : 1 ≤ M₀) : postShockCharMach mAlpha0 γ₀ M₀ < M₀ ↔
      (2 * γ₀ * mAlpha0 ^ 2 - γ₀ + 1) * M₀ ^ 2 < (γ₀ - 1) * mAlpha0 ^ 2 + 2 := by
  rw [(postShockCharMach_sign_iff hm hγ₀ hM₀).2.2, sub_neg]

/-- Squared post-shock sonic curve $(M_{20}^*)^2$. -/
def m20StarSq (γ₁ γ₂ μ c₀ : ℝ) : ℝ :=
  let γ₀ := mixGamma γ₁ γ₂ μ c₀; let r := μ / (c₀ + (1 - c₀) * μ)
  (5 * (γ₀ - 1) * r + 6 * γ₀) / (γ₀ * (10 * r - 3 * (γ₀ - 1)))
/-- Defining equation of `m20StarSq`. -/
theorem m20StarSq_def (γ₁ γ₂ μ c₀ : ℝ) : m20StarSq γ₁ γ₂ μ c₀ =
    let γ₀ := mixGamma γ₁ γ₂ μ c₀; let r := μ / (c₀ + (1 - c₀) * μ)
    (5 * (γ₀ - 1) * r + 6 * γ₀) / (γ₀ * (10 * r - 3 * (γ₀ - 1))) := by rfl

/-- Post-shock sonic curve $M_{20}^*(c_0) = \sqrt{(M_{20}^*)^2}$. -/
def m20Star (γ₁ γ₂ μ c₀ : ℝ) : ℝ := Real.sqrt (m20StarSq γ₁ γ₂ μ c₀)
/-- Defining equation of `m20Star`. -/
theorem m20Star_def (γ₁ γ₂ μ c₀ : ℝ) :
    m20Star γ₁ γ₂ μ c₀ = Real.sqrt (m20StarSq γ₁ γ₂ μ c₀) := by rfl

/-- Identity $(M_{20}^*)^2 - 1 = -(\gamma_0 + 1) q_{M_{20}} / (\gamma_0 q_{\mathrm{asym}})$. -/
theorem m20StarSq_sub_one_eq {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hq : qAsym γ₁ γ₂ μ c₀ ≠ 0) :
    m20StarSq γ₁ γ₂ μ c₀ - 1 = -(mixGamma γ₁ γ₂ μ c₀ + 1) * qM20 γ₁ γ₂ μ c₀ /
        (mixGamma γ₁ γ₂ μ c₀ * qAsym γ₁ γ₂ μ c₀) := by
  set D := c₀ + (1 - c₀) * μ; set E := (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ
  set γ₀ := mixGamma γ₁ γ₂ μ c₀
  have hD : 0 < D := mixDen_pos hμ hc₀ hc₁; have hE : 0 < E := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hγ₀ : 1 < γ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  have hsub : γ₀ - 1 = D / E := by
    dsimp only [γ₀]; rw [mixGamma_def]
    rw [show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) = E by dsimp only [E]; ring]; ring
  have hden := ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ hc₀ hc₁; dsimp only at hden
  have hnum : 3 * γ₀ - 5 * (μ / D) = -qM20 γ₁ γ₂ μ c₀ / (D * E) := by
    rw [show γ₀ = 1 + (γ₀ - 1) by ring, hsub, qM20_def]
    change 3 * (1 + D / E) - 5 * (μ / D) = -(5 * μ * E - 3 * D * (D + E)) / (D * E)
    field_simp [hD.ne', hE.ne']; ring
  rw [m20StarSq_def]
  change (5 * (γ₀ - 1) * (μ / D) + 6 * γ₀) / (γ₀ * (10 * (μ / D) - 3 * (γ₀ - 1))) - 1 = _
  have hden_ne : γ₀ * (10 * (μ / D) - 3 * (γ₀ - 1)) ≠ 0 := by
    rw [hden]; exact mul_ne_zero (by linarith) (div_ne_zero hq (by positivity))
  rw [div_sub_one hden_ne, show (5 * (γ₀ - 1) * (μ / D) + 6 * γ₀) -
      γ₀ * (10 * (μ / D) - 3 * (γ₀ - 1)) = (γ₀ + 1) * (3 * γ₀ - 5 * (μ / D)) by ring, hnum, hden,
    show (γ₀ + 1) * (-qM20 γ₁ γ₂ μ c₀ / (D * E)) / (γ₀ * (qAsym γ₁ γ₂ μ c₀ / (D * E))) =
      (-(γ₀ + 1) * qM20 γ₁ γ₂ μ c₀ / (D * E)) / (γ₀ * qAsym γ₁ γ₂ μ c₀ / (D * E)) by ring,
    div_div_div_cancel_right₀ (mul_ne_zero hD.ne' hE.ne')]

/-- When $q_{\mathrm{asym}} > 0$ and $M_{20} < 1$, $(M_{20}^*)^2 > 1$. -/
theorem one_lt_m20StarSq {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) : 1 < m20StarSq γ₁ γ₂ μ c₀ := by
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  have hqM := (m20_sign_iff hγ₁ hγ₂ hμ hc₀ hc₁).1.mp hm20
  rw [← sub_pos, m20StarSq_sub_one_eq hγ₁ hγ₂ hμ hc₀ hc₁ hAsym.ne']
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) hqM) (mul_pos (by linarith) hAsym)

/-- When $q_{\mathrm{asym}} > 0$ and $M_{20} < 1$, $M_{20}^* > 1$. -/
theorem one_lt_m20Star {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) : 1 < m20Star γ₁ γ₂ μ c₀ := by
  rw [m20Star_def]
  exact Real.lt_sqrt_of_sq_lt (by simpa using one_lt_m20StarSq hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20)

private lemma m2I_poly_iff {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    let γ₀ := mixGamma γ₁ γ₂ μ c₀; let r := μ / (c₀ + (1 - c₀) * μ)
    let α := γ₀ * (10 * r - 3 * (γ₀ - 1)); let β := 5 * (γ₀ - 1) * r + 6 * γ₀
    (M₀ < m2I μ γ₀ c₀ M₀ ↔ β < α * M₀ ^ 2) ∧ (m2I μ γ₀ c₀ M₀ = M₀ ↔ α * M₀ ^ 2 = β) ∧
      (m2I μ γ₀ c₀ M₀ < M₀ ↔ α * M₀ ^ 2 < β) := by
  dsimp only; set D := c₀ + (1 - c₀) * μ; set γ₀ := mixGamma γ₁ γ₂ μ c₀
  have hD := mixDen_pos hμ hc₀ hc₁; have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  have hm := (m20_mixGamma_pos hγ₁ hγ₂ hμ hc₀ hc₁).le; have h3γ : 0 < 3 * γ₀ := by linarith
  have hm_sq : m20 μ γ₀ c₀ ^ 2 = 5 * μ / (3 * γ₀ * D) := by
    rw [m20_def]; exact Real.sq_sqrt (by positivity)
  have hsc : 3 * γ₀ * ((2 * γ₀ * m20 μ γ₀ c₀ ^ 2 - γ₀ + 1) * M₀ ^ 2 -
      ((γ₀ - 1) * m20 μ γ₀ c₀ ^ 2 + 2)) =
      γ₀ * (10 * (μ / D) - 3 * (γ₀ - 1)) * M₀ ^ 2 - (5 * (γ₀ - 1) * (μ / D) + 6 * γ₀) := by
    rw [hm_sq]; field_simp [hD.ne', (by linarith : γ₀ ≠ 0)]; ring
  rw [m2I_eq_postShockCharMach hμ (by linarith) hc₀ hc₁, postShockCharMach_gt_self_iff hm hγ₀ hM₀,
    postShockCharMach_eq_self_iff hm hγ₀ hM₀, postShockCharMach_lt_self_iff hm hγ₀ hM₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, ← mul_pos_iff_of_pos_left h3γ, hsc, sub_pos]
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_left h3γ.ne', hsc, sub_eq_zero]
  · rw [← sub_neg, ← mul_neg_iff_of_pos_l h3γ, hsc, sub_neg]

private lemma m2I_m20Star_sign_iff {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) (hM₀ : 1 ≤ M₀) :
    (m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ = M₀ ↔ M₀ = m20Star γ₁ γ₂ μ c₀) ∧
      (M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ ↔ m20Star γ₁ γ₂ μ c₀ < M₀) ∧
      (m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ < M₀ ↔ M₀ < m20Star γ₁ γ₂ μ c₀) := by
  have hstar := one_lt_m20Star hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20
  have hD := mixDen_pos hμ hc₀ hc₁; have hE := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  set α := mixGamma γ₁ γ₂ μ c₀ *
    (10 * (μ / (c₀ + (1 - c₀) * μ)) - 3 * (mixGamma γ₁ γ₂ μ c₀ - 1))
  have hα : 0 < α := by
    dsimp only [α]; rw [ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ hc₀ hc₁]
    exact mul_pos (by linarith) (div_pos hAsym (mul_pos hD hE))
  have hβ : 5 * (mixGamma γ₁ γ₂ μ c₀ - 1) * (μ / (c₀ + (1 - c₀) * μ)) +
      6 * mixGamma γ₁ γ₂ μ c₀ = α * m20Star γ₁ γ₂ μ c₀ ^ 2 := by
    have hsq := one_lt_m20StarSq hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20
    rw [m20Star_def, Real.sq_sqrt (by linarith), m20StarSq_def]
    exact (mul_div_cancel₀ _ hα.ne').symm
  have hdiff : M₀ ^ 2 - m20Star γ₁ γ₂ μ c₀ ^ 2 =
      (M₀ - m20Star γ₁ γ₂ μ c₀) * (M₀ + m20Star γ₁ γ₂ μ c₀) := by ring
  have hsum : 0 < M₀ + m20Star γ₁ γ₂ μ c₀ := by linarith
  have hp := m2I_poly_iff hγ₁ hγ₂ hμ hc₀ hc₁ hM₀; dsimp only at hp
  rw [hp.1, hp.2.1, hp.2.2, hβ]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_right_inj' hα.ne', ← sub_eq_zero, hdiff, mul_eq_zero_iff_right hsum.ne', sub_eq_zero]
  · rw [mul_lt_mul_iff_right₀ hα, ← sub_pos, hdiff, mul_pos_iff_of_pos_right hsum, sub_pos]
  · rw [mul_lt_mul_iff_right₀ hα, ← sub_neg, hdiff, mul_neg_iff_of_pos_r hsum, sub_neg]

/-- Exact fixed-point property $M_{2\mathrm{I}}(M_{20}^*) = M_{20}^*$. -/
theorem m2I_m20Star_eq_self {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) :
    m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ (m20Star γ₁ γ₂ μ c₀) = m20Star γ₁ γ₂ μ c₀ :=
  (m2I_m20Star_sign_iff hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20
    (one_lt_m20Star hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20).le).1.mpr rfl

/-- Equivalence $M_{2\mathrm{I}}(M_0) = M_0 \iff M_0 = M_{20}^*(c_0)$ for $M_0 \ge 1$. -/
theorem m2I_eq_self_iff_eq_m20Star {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) (hM₀ : 1 ≤ M₀) :
    m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ = M₀ ↔ M₀ = m20Star γ₁ γ₂ μ c₀ :=
  (m2I_m20Star_sign_iff hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20 hM₀).1

/-- Equivalence $M_{2\mathrm{I}}(M_0) > M_0 \iff M_0 > M_{20}^*(c_0)$ for $M_0 \ge 1$. -/
theorem m2I_gt_self_iff_m20Star_lt {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) (hM₀ : 1 ≤ M₀) :
    M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ ↔ m20Star γ₁ γ₂ μ c₀ < M₀ :=
  (m2I_m20Star_sign_iff hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20 hM₀).2.1

/-- Equivalence $M_{2\mathrm{I}}(M_0) < M_0 \iff M_0 < M_{20}^*(c_0)$ for $M_0 \ge 1$. -/
theorem m2I_lt_self_iff_lt_m20Star {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1) (hM₀ : 1 ≤ M₀) :
    m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ < M₀ ↔ M₀ < m20Star γ₁ γ₂ μ c₀ :=
  (m2I_m20Star_sign_iff hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20 hM₀).2.2

/-- When $q_{\mathrm{asym}} \le 0$, $M_{2\mathrm{I}}(M_0) < M_0$ for all $M_0 \ge 1$. -/
theorem m2I_lt_self_of_qAsym_nonpos {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : qAsym γ₁ γ₂ μ c₀ ≤ 0) (hM₀ : 1 ≤ M₀) :
    m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ < M₀ := by
  have hD := mixDen_pos hμ hc₀ hc₁; have hE := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁; have hsub := sub_pos.mpr hγ₀
  have hα : mixGamma γ₁ γ₂ μ c₀ *
      (10 * (μ / (c₀ + (1 - c₀) * μ)) - 3 * (mixGamma γ₁ γ₂ μ c₀ - 1)) ≤ 0 := by
    rw [ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ hc₀ hc₁]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (div_nonpos_of_nonpos_of_nonneg hAsym (by positivity))
  have hβ : 0 < 5 * (mixGamma γ₁ γ₂ μ c₀ - 1) * (μ / (c₀ + (1 - c₀) * μ)) +
      6 * mixGamma γ₁ γ₂ μ c₀ := by positivity
  rw [(m2I_poly_iff hγ₁ hγ₂ hμ hc₀ hc₁ hM₀).2.2]
  linarith [mul_nonpos_of_nonpos_of_nonneg hα (sq_nonneg M₀)]

/-- When $M_{20} \ge 1$, $M_{2\mathrm{I}}(M_0) > M_0$ for all $M_0 > 1$. -/
theorem m2I_gt_self_of_one_le_m20 {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hm20 : 1 ≤ m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀)
    (hM₀ : 1 < M₀) : M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ := by
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  rw [m2I_eq_postShockCharMach hμ (by linarith) hc₀ hc₁]
  exact postShockCharMach_gt_self hγ₀ hm20 hM₀.le (Or.inl hM₀)

/-- When $M_{20} > 1$, $M_{2\mathrm{I}}(M_0) > M_0$ for all $M_0 \ge 1$. -/
theorem m2I_gt_self_of_one_lt_m20 {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hm20 : 1 < m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀)
    (hM₀ : 1 ≤ M₀) : M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ := by
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  rw [m2I_eq_postShockCharMach hμ (by linarith) hc₀ hc₁]
  exact postShockCharMach_gt_self hγ₀ hm20.le hM₀ (Or.inr hm20)

/-- Formalization of `\eqref{state}` Case A ($\mu \le \frac{3}{5}\gamma_1$): for $M_0 > 1$ and
$c_0 \in (0, 1)$, $M_{20} < M_0 < M_{2\mathrm{I}}$ iff $M_0 > M_{20}$ when $c_0 \le c_0^*(\mu)$,
and iff $q_{\mathrm{asym}} > 0 \land M_0 > M_{20}^*(c_0)$ when $c_0^*(\mu) < c_0$. -/
theorem caseA_subshock2_crossing_iff {γ₁ γ₂ μ c₀ M₀ : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 5 * γ₁)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (hM₀ : 1 < M₀) :
    (m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ ∧ M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀) ↔
      (c₀ ≤ c0Star γ₁ γ₂ μ ∧ m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀) ∨
        (c0Star γ₁ γ₂ μ < c₀ ∧ 0 < qAsym γ₁ γ₂ μ c₀ ∧ m20Star γ₁ γ₂ μ c₀ < M₀) := by
  by_cases hle : c₀ ≤ c0Star γ₁ γ₂ μ
  · have hm20_ge : 1 ≤ m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
      rcases hle.eq_or_lt with rfl | hlt
      · exact (m20_c0Star_eq_one hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).ge
      · exact (m20_gt_one_of_lt_c0Star hγ₁ hγ₂ hγ₂' hμ₀ hμ₁ ⟨hc₀.1.le, hlt⟩).le
    have hgt := m2I_gt_self_of_one_le_m20 hγ₁ hγ₂ hμ₀ hc₀.1.le hc₀.2.le hm20_ge hM₀
    exact ⟨fun ⟨h1, _⟩ ↦ Or.inl ⟨hle, h1⟩,
      fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ ⟨h1, hgt⟩) (fun ⟨hgt_c, _⟩ ↦ by linarith)⟩
  · push Not at hle
    have hlt_th : μ < 3 / 5 * γ₁ := lt_of_le_of_ne hμ₁ fun h ↦ by
      rw [c0Star_eq_one h] at hle; linarith [hc₀.2]
    have hm20_lt := m20_lt_one_of_c0Star_lt hγ₁ hγ₂ hγ₂' hμ₀ hlt_th ⟨hle, hc₀.2.le⟩
    refine ⟨fun ⟨_, hpost⟩ ↦ ?_, ?_⟩
    · have hpos : 0 < qAsym γ₁ γ₂ μ c₀ := by
        by_contra hnp; push Not at hnp
        linarith [m2I_lt_self_of_qAsym_nonpos hγ₁ hγ₂ hμ₀ hc₀.1.le hc₀.2.le hnp hM₀.le]
      exact Or.inr ⟨hle, hpos,
        (m2I_gt_self_iff_m20Star_lt hγ₁ hγ₂ hμ₀ hc₀.1.le hc₀.2.le hpos hm20_lt hM₀.le).mp hpost⟩
    · rintro (⟨_, _⟩ | ⟨_, hpos, hMstar⟩)
      · linarith
      · exact ⟨lt_trans hm20_lt hM₀, (m2I_gt_self_iff_m20Star_lt hγ₁ hγ₂ hμ₀
          hc₀.1.le hc₀.2.le hpos hm20_lt hM₀.le).mpr hMstar⟩

/-- Formalization of `\eqref{state}` Case B ($\mu > \frac{3}{5}\gamma_1$): for $c_0 \in (0, 1)$
and $M_0 > 1$, $M_{2\mathrm{I}}(M_0) > M_0$ unconditionally, so $M_{20} < M_0 < M_{2\mathrm{I}}$
iff $M_0 > M_{20}(c_0, \mu)$. -/
theorem caseB_subshock2_crossing_iff {γ₁ γ₂ μ c₀ M₀ : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : 3 / 5 * γ₁ < μ)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (hM₀ : 1 < M₀) :
    (m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ ∧ M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀) ↔
      m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ := by
  have hm20 := m20_gt_one_of_ge_caseA_threshold hγ₁ hγ₂ hγ₂' hμ.le ⟨hc₀.1.le, hc₀.2⟩
  have hgt := m2I_gt_self_of_one_le_m20 hγ₁ hγ₂ (by linarith) hc₀.1.le hc₀.2.le hm20.le hM₀
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hgt⟩⟩

end PostShockSonicCurve

end Papers.arxiv_2305_10802
