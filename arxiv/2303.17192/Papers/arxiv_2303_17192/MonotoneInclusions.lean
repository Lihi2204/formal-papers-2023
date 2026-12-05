module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Sublinear Convergence
   Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments",
   arXiv:2303.17192, https://arxiv.org/abs/2303.17192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Papers.arxiv_2303_17192.Defs

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Extragradient Method for Monotone Inclusions (Section 4, Option 1)

Formalization of Section 4 (Option 1: Extragradient / EG+ and general one-step estimates) of
Quoc Tran-Dinh's survey *Sublinear Convergence Rates of Extragradient-Type Methods: A Survey on
Classical and Recent Developments* (`arXiv:2303.17192v1`):

- General extragradient inclusion template `\label{eq:EG4NI}`:
  $y^k \in J_{(\eta / \beta) T}(x^k - (\eta / \beta) u^k)$,
  $x^{k+1} \in J_{\eta T}(x^k - \eta F(y^k))$ (`IsEG2Step`,
  `isEG2Step_iff_setResolvent`).
- Lemma 4.1: one-step distance inequality
  `\label{eq:EG4NI_key_est1}` under $3$-cyclic monotonicity of $T$, and one-step residual
  inequality `\label{eq:EG4NI_monotone_est1}` under monotonicity and $L$-Lipschitz continuity of
  $F$ and $\beta = 1$.
- Theorem 4.1(a): best-iterate and last-iterate
  $\mathcal{O}(1/\sqrt{k})$ convergence rates for EG (Option 1, $u^k = F(x^k)$), vanishing limits
  `\label{eq:EG4NI_convergence_01}`, forward–backward residual bounds
  `\label{eq:EG4NI_convergence_02_03}` for both $x^l$ and $y^l$, infinite-dimensional Hilbert
  weak convergence (`egNI_tendsto_toWeakSpace`, scoped to maximally monotone $T$ and monotone
  $F$), and finite-dimensional strong convergence (`egNI_tendsto_finiteDimensional` under closed
  graph of $T$, plus `egNI_tendsto_finiteDimensional_of_maximal` for maximally $3$-cyclically
  monotone $T$, when $\mathrm{zer}(F + T) \ne \emptyset$ and $F$ is star-monotone at every
  solution in $\mathrm{zer}(F + T)$).
  (See `PastExtragradientInclusions.lean` for Option 2.)

## Main declarations

- `Papers.arxiv_2303_17192.IsEG2Step`, `Papers.arxiv_2303_17192.isEG2Step_iff_setResolvent`
- `Papers.arxiv_2303_17192.egNI_key_estimate_dist` (`\label{le:EG4NI_key_estimate}`, eq.
  `\label{eq:EG4NI_key_est1}`)
- `Papers.arxiv_2303_17192.egNI_key_estimate_residual` (`\label{le:EG4NI_key_estimate}`, eq.
  `\label{eq:EG4NI_monotone_est1}`), `Papers.arxiv_2303_17192.egNI_residual_monotone_step`,
  `Papers.arxiv_2303_17192.egNI_residual_sq_le`
- `Papers.arxiv_2303_17192.egNI_best_iterate`, `Papers.arxiv_2303_17192.egNI_last_iterate`
  (Theorem 4.1(a))
- `Papers.arxiv_2303_17192.egNI_fbResidual_rate_and_tendsto`
- `Papers.arxiv_2303_17192.egNI_tendsto_toWeakSpace`,
  `Papers.arxiv_2303_17192.egNI_tendsto_finiteDimensional`,
  `Papers.arxiv_2303_17192.egNI_tendsto_finiteDimensional_of_maximal`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 4:
  - `\label{eq:EG4NI}`, `\label{eq:EG4NI_reform}`: `IsEG2Step`, `isEG2Step_iff_setResolvent`
  - `\label{le:EG4NI_key_estimate}`: `egNI_key_estimate_dist`, `egNI_key_estimate_residual`,
    `egNI_residual_monotone_step`, `egNI_residual_sq_le`
  - `\label{th:EG4NI_convergence}` (Part (a)): `egNI_best_iterate`, `egNI_last_iterate`,
    `egNI_fbResidual_rate_and_tendsto`, `egNI_tendsto_toWeakSpace`,
    `egNI_tendsto_finiteDimensional`, `egNI_tendsto_finiteDimensional_of_maximal`

## Formalization notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for Theorem 4.1:
- $\beta \in (0, 1]$ is needed for the best-iterate descent (the paper only wrote $\beta > 0$),
  and $\beta = 1$ is needed for the last-iterate monotonicity (as used in the proof).
- Star-monotonicity at a single $x^\star$ does not yield convergence (even to any limit) unless it
  holds on all of $\mathrm{zer}(F + T)$.
- In the proof of `\label{eq:EG4NI_th41_proof2}`, the scaling factor $\eta^2$ was dropped from
  $2L^2\eta^2$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section MonotoneInclusions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the extragradient scheme `\label{eq:EG4NI}` / `\label{eq:EG4NI_reform}` for
monotone inclusions:
$\zeta \in T(y)$, $\xi^+ \in T(x^+)$,
$y = x - (\eta / \beta) (u + \zeta)$, and $x^+ = x - \eta (F(y) + \xi^+)$. -/
def IsEG2Step (F : H → H) (T : H → Set H) (η β : ℝ)
    (x y xNext u ζ ξNext : H) : Prop :=
  ζ ∈ T y ∧ ξNext ∈ T xNext ∧
    y = x - (η / β) • (u + ζ) ∧ xNext = x - η • (F y + ξNext)

/-- Definitional unfolding of `IsEG2Step`. -/
theorem isEG2Step_def (F : H → H) (T : H → Set H) (η β : ℝ)
    (x y xNext u ζ ξNext : H) :
    IsEG2Step F T η β x y xNext u ζ ξNext ↔
      ζ ∈ T y ∧ ξNext ∈ T xNext ∧
        y = x - (η / β) • (u + ζ) ∧ xNext = x - η • (F y + ξNext) := Iff.rfl

/-- Equivalence with the resolvent formulation `\label{eq:EG4NI}`:
a step `IsEG2Step` holds if and only if $y \in J_{(\eta/\beta) T}(x - (\eta/\beta) u)$ and
$x^+ \in J_{\eta T}(x - \eta F(y))$ with the corresponding subgradients $\zeta, \xi^+$. -/
theorem isEG2Step_iff_setResolvent {F : H → H} {T : H → Set H} {η β : ℝ} {x y xNext u : H} :
    (∃ ζ ξNext, IsEG2Step F T η β x y xNext u ζ ξNext) ↔
      y ∈ MonotoneOperator.setResolvent T (η / β) (x - (η / β) • u) ∧
      xNext ∈ MonotoneOperator.setResolvent T η (x - η • F y) := by
  simp only [isEG2Step_def, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ζ, ξNext, hζ, hξ, hy, hxNext⟩
    refine ⟨⟨ζ, hζ, ?_⟩, ⟨ξNext, hξ, ?_⟩⟩
    · rw [hy, smul_add]; abel
    · rw [hxNext, smul_add]; abel
  · rintro ⟨⟨ζ, hζ, hy⟩, ⟨ξNext, hξ, hxNext⟩⟩
    refine ⟨ζ, ξNext, hζ, hξ, ?_, ?_⟩
    · have : y = x - (η / β) • u - (η / β) • ζ := eq_sub_of_add_eq hy
      rw [this, smul_add]; abel
    · have : xNext = x - η • F y - η • ξNext := eq_sub_of_add_eq hxNext
      rw [this, smul_add]; abel

/-! ### Lemma 4.1 -/

/-- **Lemma 4.1 (Part 1)** (`\label{le:EG4NI_key_estimate}`, eq. `\label{eq:EG4NI_key_est1}`):
if $(x, y, x^+, u, \zeta, \xi^+)$ satisfies `\label{eq:EG4NI_reform}` and $T$ is $3$-cyclically
monotone, then for any $\gamma > 0$ and any $x^\star \in \mathrm{zer}(F + T)$:
$$\|x^+ - x^\star\|^2 \le \|x - x^\star\|^2 - (1 - \beta) \|x^+ - x\|^2
  - (\beta - \gamma) \|x^+ - y\|^2 - \beta \|x - y\|^2
  + \frac{\eta^2}{\gamma} \|F(y) - u\|^2
  - 2\eta \langle F(y) - F(x^\star), y - x^\star \rangle.$$ -/
theorem egNI_key_estimate_dist {F : H → H} {T : H → Set H} {η β γ : ℝ}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hη : 0 < η) (hβ : β ≠ 0) (hγ : 0 < γ)
    {x y xNext u ζ ξNext xStar : H}
    (hstep : IsEG2Step F T η β x y xNext u ζ ξNext)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T)) :
    ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - β) * ‖xNext - x‖ ^ 2 - (β - γ) * ‖xNext - y‖ ^ 2
      - β * ‖x - y‖ ^ 2 + η ^ 2 / γ * ‖F y - u‖ ^ 2
      - 2 * η * ⟪F y - F xStar, y - xStar⟫_ℝ := by
  obtain ⟨hζ, hξNext, hy, hxNext⟩ := hstep
  have hξStar : -F xStar ∈ T xStar := mem_zeroSet_compositeOp_iff.mp hxStar
  have hcyc := three_cyclic_ineq hT hξNext hξStar hζ
  have hcyc_rew :
      -⟪F xStar + ζ, y - xStar⟫_ℝ ≤ ⟪ξNext - ζ, xNext - xStar⟫_ℝ := by
    have h1 : ⟪ξNext - ζ, xNext - xStar⟫_ℝ =
        ⟪ξNext, xNext - xStar⟫_ℝ - ⟪ζ, xNext - y⟫_ℝ - ⟪ζ, y - xStar⟫_ℝ := by
      have ha : xNext - xStar = (xNext - y) + (y - xStar) := by abel
      rw [inner_sub_left, ha, inner_add_right, inner_add_right]; ring
    have h2 : ⟪-F xStar, xStar - y⟫_ℝ = ⟪F xStar, y - xStar⟫_ℝ := by
      rw [inner_neg_left, show xStar - y = -(y - xStar) by abel, inner_neg_right, neg_neg]
    have h3 : ⟪ζ, y - xNext⟫_ℝ = -⟪ζ, xNext - y⟫_ℝ := by
      rw [show y - xNext = -(xNext - y) by abel, inner_neg_right]
    rw [inner_add_left]
    linarith
  have hdist := norm_sub_sq_step x xNext xStar
  have hdiff : xNext - x = -(η • (F y + ξNext)) := by rw [hxNext]; abel
  have hinner1 : 2 * ⟪xNext - x, xNext - xStar⟫_ℝ =
      -(2 * η * ⟪F y + ζ, xNext - xStar⟫_ℝ) - 2 * η * ⟪ξNext - ζ, xNext - xStar⟫_ℝ := by
    have hsplit : F y + ξNext = (F y + ζ) + (ξNext - ζ) := by abel
    rw [hdiff, hsplit, inner_neg_left, real_inner_smul_left, inner_add_left]; ring
  have hinner_split : ⟪F y + ζ, xNext - xStar⟫_ℝ =
      ⟪F y + ζ, xNext - y⟫_ℝ + ⟪F y + ζ, y - xStar⟫_ℝ := by
    rw [show xNext - xStar = (xNext - y) + (y - xStar) by abel, inner_add_right]
  have hinner_diff : ⟪F y + ζ, y - xStar⟫_ℝ - ⟪F xStar + ζ, y - xStar⟫_ℝ =
      ⟪F y - F xStar, y - xStar⟫_ℝ := by
    rw [← inner_sub_left]; congr 1; abel
  have hstep1 : ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ‖xNext - x‖ ^ 2 - 2 * η * ⟪F y + ζ, xNext - y⟫_ℝ
      - 2 * η * ⟪F y - F xStar, y - xStar⟫_ℝ := by
    have h2η : -(2 * η * ⟪F xStar + ζ, y - xStar⟫_ℝ) ≤
        2 * η * ⟪ξNext - ζ, xNext - xStar⟫_ℝ := by
      have h := mul_le_mul_of_nonneg_left hcyc_rew (show 0 ≤ 2 * η by positivity)
      linarith
    have h2η_split : 2 * η * ⟪F y + ζ, xNext - xStar⟫_ℝ =
        2 * η * ⟪F y + ζ, xNext - y⟫_ℝ + 2 * η * ⟪F y + ζ, y - xStar⟫_ℝ := by
      rw [hinner_split]; ring
    have h2η_diff : 2 * η * ⟪F y + ζ, y - xStar⟫_ℝ - 2 * η * ⟪F xStar + ζ, y - xStar⟫_ℝ =
        2 * η * ⟪F y - F xStar, y - xStar⟫_ℝ := by
      rw [← mul_sub, hinner_diff]
    linarith
  have hu : η • (F y + ζ) = β • (x - y) + η • (F y - u) := by
    have h1 : β • (x - y) = η • (u + ζ) := by
      rw [hy, sub_sub_cancel, smul_smul, mul_div_cancel₀ _ hβ]
    rw [h1, ← smul_add]; congr 1; abel
  have hcross : 2 * η * ⟪F y + ζ, xNext - y⟫_ℝ =
      2 * β * ⟪x - y, xNext - y⟫_ℝ + 2 * ⟪η • (F y - u), xNext - y⟫_ℝ := by
    calc
      2 * η * ⟪F y + ζ, xNext - y⟫_ℝ
        = 2 * ⟪η • (F y + ζ), xNext - y⟫_ℝ := by rw [real_inner_smul_left]; ring
      _ = 2 * β * ⟪x - y, xNext - y⟫_ℝ + 2 * ⟪η • (F y - u), xNext - y⟫_ℝ := by
          rw [hu, inner_add_left, real_inner_smul_left]; ring
  have hpol : 2 * ⟪x - y, xNext - y⟫_ℝ =
      ‖x - y‖ ^ 2 + ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2 :=
    two_inner_sub_sub_eq x y xNext
  have hβpol : 2 * β * ⟪x - y, xNext - y⟫_ℝ =
      β * (‖x - y‖ ^ 2 + ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2) := by
    rw [← hpol]; ring
  have hyoung : -(2 * ⟪η • (F y - u), xNext - y⟫_ℝ) ≤
      γ * ‖xNext - y‖ ^ 2 + η ^ 2 / γ * ‖F y - u‖ ^ 2 := by
    have h1 := two_inner_le_young hγ (xNext - y) (-(η • (F y - u)))
    rw [real_inner_comm, inner_neg_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_right_comm] at h1
    linarith
  linarith

/-- **Lemma 4.1 (Part 2)** (`\label{le:EG4NI_key_estimate}`, eq. `\label{eq:EG4NI_monotone_est1}`):
if $(x, y, x^+, u, \zeta, \xi^+)$ satisfies `\label{eq:EG4NI_reform}` with $\beta = 1$,
$\xi \in T(x)$, $T$ is $3$-cyclically monotone, and $F$ is monotone and $L$-Lipschitz continuous,
then for $w = F(x) + \xi$, $w^+ = F(x^+) + \xi^+$, $\tilde{w} = F(x) + \zeta$,
$\hat{w}^+ = F(y) + \xi^+$, and any $\omega \ge 1$, $\gamma > 0$, $t > 0$:
$$\|w^+\|^2 + (\omega - 1) \|w^+ - \hat{w}^+\|^2 \le \|w\|^2 - (1 - \gamma) \|w - \tilde{w}\|^2
  + \left(\frac{1}{\gamma} + \frac{\omega (1 + t) L^2 \eta^2}{t}\right) \|F(x) - u\|^2
  - (1 - \omega (1 + t) L^2 \eta^2) \|\hat{w}^+ - \tilde{w}\|^2.$$ -/
theorem egNI_key_estimate_residual {F : H → H} {T : H → Set H} {L η ω γ t : ℝ}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hη : 0 < η) (hω : 1 ≤ ω) (hγ : 0 < γ) (ht : 0 < t)
    {x y xNext u ξ ζ ξNext : H} (hξ : ξ ∈ T x)
    (hstep : IsEG2Step F T η 1 x y xNext u ζ ξNext) :
    let w := F x + ξ
    let wNext := F xNext + ξNext
    let wTilde := F x + ζ
    let wHatNext := F y + ξNext
    ‖wNext‖ ^ 2 + (ω - 1) * ‖wNext - wHatNext‖ ^ 2 ≤
      ‖w‖ ^ 2 - (1 - γ) * ‖w - wTilde‖ ^ 2
      + (1 / γ + ω * (1 + t) * L ^ 2 * η ^ 2 / t) * ‖F x - u‖ ^ 2
      - (1 - ω * (1 + t) * L ^ 2 * η ^ 2) * ‖wHatNext - wTilde‖ ^ 2 := by
  intro w wNext wTilde wHatNext
  obtain ⟨hζ, hξNext, hy, hxNext⟩ := hstep
  have hcyc := three_cyclic_ineq hT hξNext hξ hζ
  have hFm : 0 ≤ ⟪F xNext - F x, xNext - x⟫_ℝ := hF_mono xNext x
  have hcomb : 0 ≤ ⟪wNext - wTilde, xNext - x⟫_ℝ + ⟪w - wTilde, x - y⟫_ℝ := by
    have h1 : ⟪wNext - wTilde, xNext - x⟫_ℝ =
        ⟪F xNext - F x, xNext - x⟫_ℝ + ⟪ξNext, xNext - x⟫_ℝ - ⟪ζ, xNext - x⟫_ℝ := by
      have ha : wNext - wTilde = (F xNext - F x) + (ξNext - ζ) := by
        simp only [wNext, wTilde]; abel
      rw [ha, inner_add_left, inner_sub_left ξNext ζ]; ring
    have h2 : ⟪w - wTilde, x - y⟫_ℝ = ⟪ξ, x - y⟫_ℝ - ⟪ζ, x - y⟫_ℝ := by
      have ha : w - wTilde = ξ - ζ := by simp only [w, wTilde]; abel
      rw [ha, inner_sub_left]
    have h3 : ⟪ζ, y - xNext⟫_ℝ = -⟪ζ, xNext - x⟫_ℝ - ⟪ζ, x - y⟫_ℝ := by
      have ha : y - xNext = -((xNext - x) + (x - y)) := by abel
      rw [ha, inner_neg_right, inner_add_right]; ring
    linarith
  have hdx : xNext - x = -(η • wHatNext) := by
    rw [hxNext]; simp only [wHatNext]; abel
  have hdy : x - y = η • (wTilde + (u - F x)) := by
    have hy' : y = x - η • (u + ζ) := by simpa [div_one] using hy
    rw [hy', sub_sub_cancel]; congr 1; simp only [wTilde]; abel
  rw [hdx, hdy, inner_neg_right, real_inner_smul_right, real_inner_smul_right] at hcomb
  have hdivη : 0 ≤ -(⟪wNext - wTilde, wHatNext⟫_ℝ) + ⟪w - wTilde, wTilde + (u - F x)⟫_ℝ :=
    nonneg_of_mul_nonneg_left (by linarith) hη
  have hdivη_exp : 0 ≤ ⟪wTilde, wHatNext⟫_ℝ - ⟪wNext, wHatNext⟫_ℝ + ⟪w, wTilde⟫_ℝ -
      ⟪wTilde, wTilde⟫_ℝ + ⟪w - wTilde, u - F x⟫_ℝ := by
    rw [inner_sub_left wNext wTilde wHatNext, inner_add_right (w - wTilde) wTilde (u - F x),
      inner_sub_left w wTilde wTilde] at hdivη
    linarith
  have hpol :
      2 * (⟪wTilde, wHatNext⟫_ℝ - ⟪wNext, wHatNext⟫_ℝ + ⟪w, wTilde⟫_ℝ - ⟪wTilde, wTilde⟫_ℝ) =
        ‖w‖ ^ 2 - ‖wNext‖ ^ 2 + ‖wNext - wHatNext‖ ^ 2 - ‖wHatNext - wTilde‖ ^ 2 -
          ‖w - wTilde‖ ^ 2 := by
    have h1 := norm_sub_sq_real wHatNext wTilde
    have h2 := norm_sub_sq_real wNext wHatNext
    have h3 := norm_sub_sq_real w wTilde
    rw [real_inner_self_eq_norm_sq, real_inner_comm wTilde wHatNext] at *
    linarith
  have hyoung1 : 2 * ⟪w - wTilde, u - F x⟫_ℝ ≤ γ * ‖w - wTilde‖ ^ 2 + 1 / γ * ‖F x - u‖ ^ 2 := by
    have h1 := two_inner_le_young hγ (w - wTilde) (u - F x)
    rw [norm_sub_rev u (F x)] at h1
    rw [one_div_mul_eq_div]
    exact h1
  have hbase : ‖wNext‖ ^ 2 ≤ ‖w‖ ^ 2 + ‖wNext - wHatNext‖ ^ 2 + 1 / γ * ‖F x - u‖ ^ 2
      - (1 - γ) * ‖w - wTilde‖ ^ 2 - ‖wHatNext - wTilde‖ ^ 2 := by
    linarith
  have hlip : ‖wNext - wHatNext‖ ^ 2 ≤
      (1 + t) * L ^ 2 * η ^ 2 * ‖wHatNext - wTilde‖ ^ 2 +
        (1 + t) * L ^ 2 * η ^ 2 / t * ‖F x - u‖ ^ 2 := by
    have hdiff_w : wNext - wHatNext = F xNext - F y := by
      simp only [wNext, wHatNext]; abel
    have hxy : xNext - y = -(η • ((wHatNext - wTilde) + (F x - u))) := by
      have ha : xNext - y = (xNext - x) + (x - y) := by abel
      rw [ha, hdx, hdy, ← smul_neg, ← smul_add, ← smul_neg]
      congr 1; abel
    have hl := hF_lip.norm_sub_sq_le xNext y
    rw [← hdiff_w, hxy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hl
    have hy2 := norm_add_sq_le_young ht (wHatNext - wTilde) (F x - u)
    have hmul := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ L ^ 2 * η ^ 2 by positivity)
    have halg : L ^ 2 * η ^ 2 * ((1 + t) * ‖wHatNext - wTilde‖ ^ 2 +
          (1 + 1 / t) * ‖F x - u‖ ^ 2) =
        (1 + t) * L ^ 2 * η ^ 2 * ‖wHatNext - wTilde‖ ^ 2 +
          (1 + t) * L ^ 2 * η ^ 2 / t * ‖F x - u‖ ^ 2 := by
      field_simp [ht.ne']; ring
    linarith
  have hω_nn : 0 ≤ ω := by linarith
  have hlip_ω := mul_le_mul_of_nonneg_left hlip hω_nn
  have halg_ω :
      ω * ((1 + t) * L ^ 2 * η ^ 2 * ‖wHatNext - wTilde‖ ^ 2 +
          (1 + t) * L ^ 2 * η ^ 2 / t * ‖F x - u‖ ^ 2) =
        ω * (1 + t) * L ^ 2 * η ^ 2 * ‖wHatNext - wTilde‖ ^ 2 +
          ω * (1 + t) * L ^ 2 * η ^ 2 / t * ‖F x - u‖ ^ 2 := by ring
  linarith

/-- Sharp limit case of Lemma 4.1 (Part 2) for Option 1 ($u = F(x)$, $\beta = 1$, $\omega = 1$):
$$\|w^+\|^2 \le \|w\|^2 - (1 - L^2\eta^2) \|\hat{w}^+ - \tilde{w}\|^2 - \|w - \tilde{w}\|^2.$$ -/
theorem egNI_residual_monotone_step {F : H → H} {T : H → Set H} {L η : ℝ}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hη : 0 < η) {x y xNext ξ ζ ξNext : H} (hξ : ξ ∈ T x)
    (hstep : IsEG2Step F T η 1 x y xNext (F x) ζ ξNext) :
    let w := F x + ξ
    let wNext := F xNext + ξNext
    let wTilde := F x + ζ
    let wHatNext := F y + ξNext
    ‖wNext‖ ^ 2 ≤
      ‖w‖ ^ 2 - (1 - L ^ 2 * η ^ 2) * ‖wHatNext - wTilde‖ ^ 2 - ‖w - wTilde‖ ^ 2 := by
  intro w wNext wTilde wHatNext
  obtain ⟨hζ, hξNext, hy, hxNext⟩ := hstep
  have hcyc := three_cyclic_ineq hT hξNext hξ hζ
  have hFm : 0 ≤ ⟪F xNext - F x, xNext - x⟫_ℝ := hF_mono xNext x
  have hcomb : 0 ≤ ⟪wNext - wTilde, xNext - x⟫_ℝ + ⟪w - wTilde, x - y⟫_ℝ := by
    have h1 : ⟪wNext - wTilde, xNext - x⟫_ℝ =
        ⟪F xNext - F x, xNext - x⟫_ℝ + ⟪ξNext, xNext - x⟫_ℝ - ⟪ζ, xNext - x⟫_ℝ := by
      have ha : wNext - wTilde = (F xNext - F x) + (ξNext - ζ) := by
        simp only [wNext, wTilde]; abel
      rw [ha, inner_add_left, inner_sub_left ξNext ζ]; ring
    have h2 : ⟪w - wTilde, x - y⟫_ℝ = ⟪ξ, x - y⟫_ℝ - ⟪ζ, x - y⟫_ℝ := by
      have ha : w - wTilde = ξ - ζ := by simp only [w, wTilde]; abel
      rw [ha, inner_sub_left]
    have h3 : ⟪ζ, y - xNext⟫_ℝ = -⟪ζ, xNext - x⟫_ℝ - ⟪ζ, x - y⟫_ℝ := by
      have ha : y - xNext = -((xNext - x) + (x - y)) := by abel
      rw [ha, inner_neg_right, inner_add_right]; ring
    linarith
  have hdx : xNext - x = -(η • wHatNext) := by rw [hxNext]; simp only [wHatNext]; abel
  have hdy : x - y = η • wTilde := by
    have hy' : y = x - η • (F x + ζ) := by simpa [div_one] using hy
    rw [hy', sub_sub_cancel]
  rw [hdx, hdy, inner_neg_right, real_inner_smul_right, real_inner_smul_right] at hcomb
  have hdivη : 0 ≤ -(⟪wNext - wTilde, wHatNext⟫_ℝ) + ⟪w - wTilde, wTilde⟫_ℝ :=
    nonneg_of_mul_nonneg_left (by linarith) hη
  rw [inner_sub_left, inner_sub_left] at hdivη
  have hpol :
      2 * (⟪wTilde, wHatNext⟫_ℝ - ⟪wNext, wHatNext⟫_ℝ + ⟪w, wTilde⟫_ℝ - ⟪wTilde, wTilde⟫_ℝ) =
        ‖w‖ ^ 2 - ‖wNext‖ ^ 2 + ‖wNext - wHatNext‖ ^ 2 - ‖wHatNext - wTilde‖ ^ 2 -
          ‖w - wTilde‖ ^ 2 := by
    have h1 := norm_sub_sq_real wHatNext wTilde
    have h2 := norm_sub_sq_real wNext wHatNext
    have h3 := norm_sub_sq_real w wTilde
    rw [real_inner_self_eq_norm_sq, real_inner_comm wTilde wHatNext] at *
    linarith
  have hlip : ‖wNext - wHatNext‖ ^ 2 ≤ L ^ 2 * η ^ 2 * ‖wHatNext - wTilde‖ ^ 2 := by
    have hdiff_w : wNext - wHatNext = F xNext - F y := by simp only [wNext, wHatNext]; abel
    have hxy : xNext - y = -(η • (wHatNext - wTilde)) := by
      have ha : xNext - y = (xNext - x) + (x - y) := by abel
      rw [ha, hdx, hdy, ← smul_neg, ← smul_add, ← smul_neg]
      congr 1; abel
    have hl := hF_lip.norm_sub_sq_le xNext y
    rw [← hdiff_w, hxy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hl
    linarith
  linarith

/-! ### Reusable Residual Upper Bound `\label{eq:EG4NI_th41_proof2}` -/

/-- Corrected residual bound `\label{eq:EG4NI_th41_proof2}`: if $x^+ = x - \eta (F(y) + \xi^+)$
and $F$ is $L$-Lipschitz continuous ($L > 0$, $\eta > 0$), then
$$\eta^2 \|F(x^+) + \xi^+\|^2 \le (3 + 2 L^2 \eta^2) (\|x^+ - y\|^2 + \|x - y\|^2).$$ -/
theorem egNI_residual_sq_le {F : H → H} {L η : ℝ} (hF_lip : IsLipschitzOp L F)
    (hL : 0 < L) (hη : 0 < η) {x y xNext ξNext : H}
    (hxNext : xNext = x - η • (F y + ξNext)) :
    η ^ 2 * ‖F xNext + ξNext‖ ^ 2 ≤
      (3 + 2 * L ^ 2 * η ^ 2) * (‖xNext - y‖ ^ 2 + ‖x - y‖ ^ 2) := by
  have hrew : η • (F xNext + ξNext) = (x - xNext) + η • (F xNext - F y) := by
    have h1 : x - xNext = η • (F y + ξNext) := by rw [hxNext, sub_sub_cancel]
    rw [h1, ← smul_add]; congr 1; abel
  have hnorm_lhs : η ^ 2 * ‖F xNext + ξNext‖ ^ 2 = ‖(x - xNext) + η • (F xNext - F y)‖ ^ 2 := by
    rw [← hrew, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_lhs]
  have ht_pos : 0 < 2 * L ^ 2 * η ^ 2 / 3 := by positivity
  have hy1 := norm_add_sq_le_young ht_pos (x - xNext) (η • (F xNext - F y))
  have hsplit : ‖x - xNext‖ ^ 2 ≤
      (1 + (1 / 2 : ℝ)) * ‖xNext - y‖ ^ 2 + (1 + 1 / (1 / 2 : ℝ)) * ‖x - y‖ ^ 2 := by
    have hre : x - xNext = -(xNext - y) + (x - y) := by abel
    rw [hre]
    have h1 := norm_add_sq_le_young (show (0 : ℝ) < 1 / 2 by norm_num) (-(xNext - y)) (x - y)
    rwa [norm_neg] at h1
  have hlip : ‖η • (F xNext - F y)‖ ^ 2 ≤ L ^ 2 * η ^ 2 * ‖xNext - y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hl := hF_lip.norm_sub_sq_le xNext y
    nlinarith [sq_nonneg η]
  have hmul1 := mul_le_mul_of_nonneg_left hsplit (show 0 ≤ 1 + 2 * L ^ 2 * η ^ 2 / 3 by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hlip
    (show 0 ≤ 1 + 1 / (2 * L ^ 2 * η ^ 2 / 3) by positivity)
  have halg :
      (1 + 2 * L ^ 2 * η ^ 2 / 3) *
          ((1 + (1 / 2 : ℝ)) * ‖xNext - y‖ ^ 2 + (1 + 1 / (1 / 2 : ℝ)) * ‖x - y‖ ^ 2) +
        (1 + 1 / (2 * L ^ 2 * η ^ 2 / 3)) * (L ^ 2 * η ^ 2 * ‖xNext - y‖ ^ 2) =
      (3 + 2 * L ^ 2 * η ^ 2) * (‖xNext - y‖ ^ 2 + ‖x - y‖ ^ 2) := by
    field_simp [hL.ne', hη.ne']; ring
  linarith

/-! ### Theorem 4.1(a): EG Method for Monotone Inclusions -/

private lemma egNI_one_step_descent {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    {x y xNext ζ ξNext : H}
    (hstep : IsEG2Step F T η β x y xNext (F x) ζ ξNext) :
    ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (β - L * η) * (‖xNext - y‖ ^ 2 + ‖x - y‖ ^ 2) := by
  have hkey := egNI_key_estimate_dist hT hη hβ0.ne' (mul_pos hL hη) hstep hxStar
  have hlip := hF_lip.norm_sub_sq_le y x
  rw [norm_sub_rev y x] at hlip
  have hstar := hF_star y
  have hlip_s : η ^ 2 / (L * η) * ‖F y - F x‖ ^ 2 ≤ L * η * ‖x - y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlip (show 0 ≤ η ^ 2 / (L * η) by positivity)
    have heq : η ^ 2 / (L * η) * (L ^ 2 * ‖x - y‖ ^ 2) = L * η * ‖x - y‖ ^ 2 := by
      field_simp [hL.ne', hη.ne']
    linarith
  have h1mβ : 0 ≤ (1 - β) * ‖xNext - x‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

private lemma egNI_sum_xy_le {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hLη : L * η < β)
    {x y ζ ξ : ℕ → H}
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1)))
    (n : ℕ) :
    ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) ≤
      ‖x 0 - xStar‖ ^ 2 / (β - L * η) := by
  have hβmL : 0 < β - L * η := by linarith
  have hstep_xy : ∀ k,
      ‖x (k + 1) - xStar‖ ^ 2 ≤
        ‖x k - xStar‖ ^ 2 - (β - L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) :=
    fun k ↦ egNI_one_step_descent hT hF_lip hF_star hxStar hL hβ0 hβ1 hη (hseq k)
  have htel := sum_le_sub_of_step_le (V := fun k ↦ ‖x k - xStar‖ ^ 2)
    (d := fun k ↦ (β - L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2)) hstep_xy n
  rw [← Finset.mul_sum] at htel
  have hle : (β - L * η) * ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) ≤
      ‖x 0 - xStar‖ ^ 2 := by linarith [sq_nonneg ‖x n - xStar‖]
  exact (le_div_iff₀' hβmL).mpr hle

private lemma egNI_Fyk_sq_le {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hF_lip : IsLipschitzOp L F) (hβ0 : 0 < β) (hη : 0 < η)
    {x y xNext ζ ξNext : H} (hstep : IsEG2Step F T η β x y xNext (F x) ζ ξNext) :
    ‖F y + ζ‖ ^ 2 ≤ 3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) * ‖x - y‖ ^ 2 := by
  have hsub : F y + ζ = (F y - F x) + (β / η) • (x - y) := by
    have h1 : (β / η) • (x - y) = F x + ζ := by
      rw [hstep.2.2.1, sub_sub_cancel, smul_smul, div_mul_div_cancel₀ hη.ne', div_self hβ0.ne',
        one_smul]
    rw [h1]; abel
  rw [hsub]
  have hy := norm_add_sq_le_young (show (0 : ℝ) < 1 / 2 by norm_num)
    (F y - F x) ((β / η) • (x - y))
  have hlip := hF_lip.norm_sub_sq_le y x
  rw [norm_sub_rev y x] at hlip
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hβ0 hη), mul_pow, div_pow] at hy
  have halg : (1 + (1 / 2 : ℝ)) * (L ^ 2 * ‖x - y‖ ^ 2) +
      (1 + 1 / (1 / 2 : ℝ)) * (β ^ 2 / η ^ 2 * ‖x - y‖ ^ 2) =
      3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) * ‖x - y‖ ^ 2 := by
    field_simp [hη.ne']; ring
  linarith

/-- **Theorem 4.1(a)** (`\label{th:EG4NI_convergence}`, best-iterate rate and limits):
for any sequence $(x^k, y^k, \zeta^k, \xi^k)$ generated by `\label{eq:EG4NI}` with Option 1
($u^k = F(x^k)$), $T$ $3$-cyclically monotone, $F$ $L$-Lipschitz and star-monotone at
$x^\star \in \mathrm{zer}(F + T)$, $\beta \in (0, 1]$, and $0 < \eta < \beta / L$:
- Fejér monotonicity `‖x^{k+1} - x*‖ ≤ ‖x^k - x*‖`;
- Best-iterate and average bound `\label{eq:EG4NI_convergence_02}` with repaired constant
  $C_0 = (3 + 2 L^2 \eta^2) / (\eta^2 (\beta - L \eta))$;
- Vanishing limits `\label{eq:EG4NI_convergence_01}`:
  $\|x^k - y^k\| \to 0$, $\|F(y^k) + \zeta^k\| \to 0$, $\|F(x^{k+1}) + \xi^{k+1}\| \to 0$. -/
theorem egNI_best_iterate {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hLη : L * η < β)
    {x y ζ ξ : ℕ → H}
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1))) :
    let C₀ := (3 + 2 * L ^ 2 * η ^ 2) / (η ^ 2 * (β - L * η))
    0 < C₀ ∧
    (∀ k, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖) ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖F (x l) + ξ l‖ ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 (k + 1), ‖F (x j) + ξ j‖ ^ 2) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.Icc 1 (k + 1), ‖F (x j) + ξ j‖ ^ 2) / ((k : ℝ) + 1) ≤
        C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (x (k + 1)) + ξ (k + 1)‖) atTop (𝓝 0) := by
  intro C₀
  have hβmL : 0 < β - L * η := by linarith
  have hC₀_pos : 0 < C₀ := by positivity
  have hfejer : ∀ k, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ := fun k ↦ by
    have hs := egNI_one_step_descent hT hF_lip hF_star hxStar hL hβ0 hβ1 hη (hseq k)
    have hnn : 0 ≤ (β - L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by positivity
    nlinarith [norm_nonneg (x (k + 1) - xStar), norm_nonneg (x k - xStar)]
  have hsum_xy := egNI_sum_xy_le hT hF_lip hF_star hxStar hL hβ0 hβ1 hη hLη hseq
  have hpoint : ∀ l, ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 ≤
      (3 + 2 * L ^ 2 * η ^ 2) / η ^ 2 * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) := fun l ↦ by
    have hr := egNI_residual_sq_le hF_lip hL hη (hseq l).2.2.2
    have hdiv := div_le_div_of_nonneg_right hr (sq_nonneg η)
    have ha : η ^ 2 * ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 / η ^ 2 = ‖F (x (l + 1)) + ξ (l + 1)‖ ^ 2 :=
      by field_simp [hη.ne']
    linarith [show (3 + 2 * L ^ 2 * η ^ 2) * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) / η ^ 2 =
      (3 + 2 * L ^ 2 * η ^ 2) / η ^ 2 * (‖x (l + 1) - y l‖ ^ 2 + ‖x l - y l‖ ^ 2) from by ring]
  have hsum_res : ∀ k,
      ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (x j) + ξ j‖ ^ 2 ≤ C₀ * ‖x 0 - xStar‖ ^ 2 := by
    intro k
    rw [sum_Icc_one_eq_sum_range (fun j ↦ ‖F (x j) + ξ j‖ ^ 2) (k + 1)]
    refine (Finset.sum_le_sum fun l _ ↦ hpoint l).trans ?_
    rw [← Finset.mul_sum]
    have hm := mul_le_mul_of_nonneg_left (hsum_xy (k + 1))
      (show 0 ≤ (3 + 2 * L ^ 2 * η ^ 2) / η ^ 2 by positivity)
    exact hm.trans_eq (by simp only [C₀]; field_simp [hη.ne', hβmL.ne'])
  have havg := fun k ↦ exists_le_avg_of_sum_Icc_le k (hsum_res k)
  have htend_pair : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity) hsum_xy
  have htend_xy_sq : Tendsto (fun k ↦ ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x (k + 1) - y k‖])
      htend_pair
  have htend_xy : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using htend_xy_sq.sqrt
  have htend_res : Tendsto (fun k ↦ ‖F (x (k + 1)) + ξ (k + 1)‖) atTop (𝓝 0) := by
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _) hpoint
      (by simpa using htend_pair.const_mul ((3 + 2 * L ^ 2 * η ^ 2) / η ^ 2))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have htend_Fy : Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖F (y k) + ζ k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ egNI_Fyk_sq_le hF_lip hβ0 hη (hseq k))
        (by simpa using htend_xy_sq.const_mul (3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2)))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact ⟨hC₀_pos, hfejer, havg, htend_xy, htend_Fy, htend_res⟩

/-- **Theorem 4.1(a)** (`\label{th:EG4NI_convergence}`, last-iterate rate
`\label{eq:EG4NI_monotone_est1}`): under monotonicity of $F$ and $\beta = 1$ with
$0 < \eta < 1 / L$, the residual norms $\|F(x^k) + \xi^k\|$ are nonincreasing and satisfy
$\|F(x^k) + \xi^k\| \le \sqrt{C_0} \|x^0 - x^\star\| / \sqrt{k}$ for all $k \ge 1$. -/
theorem egNI_last_iterate {F : H → H} {T : H → Set H} {L η : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hη : 0 < η) (hLη : L * η < 1)
    {x y ζ ξ : ℕ → H} (hξ0 : ξ 0 ∈ T (x 0))
    (hseq : ∀ k, IsEG2Step F T η 1 (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1))) :
    let C₀ := (3 + 2 * L ^ 2 * η ^ 2) / (η ^ 2 * (1 - L * η))
    (∀ k, ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 ≤ ‖F (x k) + ξ k‖ ^ 2) ∧
    (∀ k, 1 ≤ k → ‖F (x k) + ξ k‖ ≤ Real.sqrt C₀ * ‖x 0 - xStar‖ / Real.sqrt (k : ℝ)) := by
  intro C₀
  have hξ_mem : ∀ k, ξ k ∈ T (x k) := fun k ↦ by cases k with
    | zero => exact hξ0 | succ m => exact (hseq m).2.1
  have hmono : ∀ k, ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 ≤ ‖F (x k) + ξ k‖ ^ 2 := fun k ↦ by
    have hm := egNI_residual_monotone_step hT hF_mono hF_lip hη (hξ_mem k) (hseq k)
    have h1mL : 0 ≤ 1 - L ^ 2 * η ^ 2 := by nlinarith [mul_nonneg hL.le hη.le]
    linarith [mul_nonneg h1mL (sq_nonneg ‖F (y k) + ξ (k + 1) - (F (x k) + ζ k)‖),
      sq_nonneg ‖F (x k) + ξ k - (F (x k) + ζ k)‖]
  have hantitone : Antitone (fun k ↦ ‖F (x k) + ξ k‖ ^ 2) := antitone_nat_of_succ_le hmono
  have hbest := egNI_best_iterate hT hF_lip (isFunStarMonotoneAt_of_isMonotoneOperator hF_mono _)
    hxStar hL zero_lt_one le_rfl hη hLη hseq
  refine ⟨hmono, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hC₀_pos, _, havg_all, _, _, _⟩ := hbest
  obtain ⟨_, _, _, havg_le⟩ := havg_all m
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard : ((Finset.Icc 1 (m + 1)).card : ℝ) = (m : ℝ) + 1 := by simp [Nat.card_Icc]
  have hle_sum : ((m : ℝ) + 1) * ‖F (x (m + 1)) + ξ (m + 1)‖ ^ 2 ≤
      ∑ j ∈ Finset.Icc 1 (m + 1), ‖F (x j) + ξ j‖ ^ 2 := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ hantitone (Finset.mem_Icc.mp hj).2
  have hsqrt := Real.sqrt_le_sqrt (((le_div_iff₀' hmpos).mpr hle_sum).trans havg_le)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (mul_nonneg hC₀_pos.le (sq_nonneg _)),
    Real.sqrt_mul hC₀_pos.le, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  simpa [Nat.cast_add, Nat.cast_one] using hsqrt

/-- Forward–backward residual rate and convergence for EG
(`\label{eq:EG4NI_convergence_02_03}`, Theorem 4.1(a)):
when $T$ is maximally monotone on a real Hilbert space $H$ (and $3$-cyclically monotone), under the
hypotheses of `egNI_best_iterate`, both $G_{\eta\Phi}(x^l)$ and $G_{\eta\Phi}(y^l)$ achieve the
$\mathcal{O}(1/\sqrt{k})$ best-iterate rate on $\{1, \dots, k + 1\}$ and converge to $0$. -/
theorem egNI_fbResidual_rate_and_tendsto [CompleteSpace H]
    {F : H → H} {T : H → Set H} {L η β : ℝ} {xStar : H}
    (hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hT_max : MonotoneOperator.IsMaximalMonotone T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hLη : L * η < β)
    {x y ζ ξ : ℕ → H}
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1))) :
    let C₀ := (3 + 2 * L ^ 2 * η ^ 2) / (η ^ 2 * (β - L * η))
    let Cy := 3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2 * (β - L * η))
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (x k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (y k)‖) atTop (𝓝 0) := by
  intro C₀ Cy
  have hβmL : 0 < β - L * η := by linarith
  obtain ⟨_, _, havg_x, _, htend_Fy, htend_Fx⟩ :=
    egNI_best_iterate hT_cyc hF_lip hF_star hxStar hL hβ0 hβ1 hη hLη hseq
  have hsum_xy := egNI_sum_xy_le hT_cyc hF_lip hF_star hxStar hL hβ0 hβ1 hη hLη hseq
  have hrate_x : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ C₀ * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, _, _, hle_avg⟩ := havg_x k
    have hsum_res : ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (x j) + ξ j‖ ^ 2 ≤ C₀ * ‖x 0 - xStar‖ ^ 2 := by
      rwa [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hle_avg
    have hsum_fb : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (x j)‖ ^ 2 ≤
        C₀ * ‖x 0 - xStar‖ ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hsum_res
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hb := norm_fbResidual_le (F := F) hT_max hη (hseq m).2.1
      nlinarith [norm_nonneg (fbResidual F T η (x (m + 1)))]
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_Icc_le k hsum_fb
    exact ⟨l, hl, hmin.trans hle⟩
  have hrate_y : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have hsub : Finset.Icc 1 (k + 1) ⊆ Finset.range (k + 2) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    have h1 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (y j)‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      have hb := norm_fbResidual_le (F := F) hT_max hη (hseq j).1
      nlinarith [norm_nonneg (fbResidual F T η (y j))]
    have h2 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 ≤
        ∑ j ∈ Finset.range (k + 2), ‖F (y j) + ζ j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have h3 : ∑ j ∈ Finset.range (k + 2), ‖F (y j) + ζ j‖ ^ 2 ≤
        3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) *
          ∑ j ∈ Finset.range (k + 2), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (egNI_Fyk_sq_le hF_lip hβ0 hη (hseq j)).trans
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x (j + 1) - y j‖]) (by positivity))
    have h4 : 3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) *
          ∑ j ∈ Finset.range (k + 2), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2) ≤
        Cy * ‖x 0 - xStar‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hsum_xy (k + 2)) (by positivity)).trans_eq
        (by simp only [Cy]; field_simp [hη.ne', hβmL.ne'])
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_Icc_le k (h1.trans (h2.trans (h3.trans h4)))
    exact ⟨l, hl, hmin.trans hle⟩
  have ht_x_succ : Tendsto (fun k ↦ ‖fbResidual F T η (x (k + 1))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_fbResidual_le hT_max hη (hseq k).2.1)
      htend_Fx
  exact ⟨hrate_x, hrate_y, (tendsto_add_atTop_iff_nat 1).mp ht_x_succ,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_fbResidual_le hT_max hη (hseq k).1)
      htend_Fy⟩

/-- Infinite-dimensional Hilbert-space weak convergence extension for EG (`\label{eq:EG4NI}`,
Option 1) beyond the finite-dimensional survey setting: when $T$ is maximally monotone and
$3$-cyclically monotone, $F$ is monotone and $L$-Lipschitz continuous (yielding Minty weak-strong
demiclosedness of $F + T$), $\mathrm{zer}(F + T) \ne \emptyset$, $\beta \in (0, 1]$, and
$0 < L \eta < \beta$, then $(x^k)$ converges weakly to a unique $x^\star \in \mathrm{zer}(F + T)$.
-/
theorem egNI_tendsto_toWeakSpace [CompleteSpace H] {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hT_max : MonotoneOperator.IsMaximalMonotone T)
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hLη : L * η < β)
    {x y ζ ξ : ℕ → H}
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1))) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hfejer : Metric.IsFejerMonotone (MonotoneOperator.zeroSet (compositeOp F T)) x := by
    intro z hz k
    rw [dist_eq_norm, dist_eq_norm]
    have hstep := egNI_one_step_descent hT_cyc hF_lip
      (isFunStarMonotoneAt_of_isMonotoneOperator hF_mono z) hz hL hβ0 hβ1 hη (hseq k)
    have hnn : 0 ≤ (β - L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by
      have : 0 < β - L * η := by linarith
      positivity
    nlinarith [norm_nonneg (x (k + 1) - z), norm_nonneg (x k - z)]
  obtain ⟨z₀, hz₀⟩ := hne
  have hsum_xy := egNI_sum_xy_le hT_cyc hF_lip
    (isFunStarMonotoneAt_of_isMonotoneOperator hF_mono z₀) hz₀ hL hβ0 hβ1 hη hLη hseq
  have htend_pair : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity) hsum_xy
  have ht1 : Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x k - y k‖]) htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  have ht2 : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x (k + 1) - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  have htend_step : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun k ↦ ‖x (k + 1) - y k‖ + ‖x k - y k‖) (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        calc
          ‖x (k + 1) - x k‖ = ‖(x (k + 1) - y k) - (x k - y k)‖ := by
            rw [sub_sub_sub_cancel_right]
          _ ≤ ‖x (k + 1) - y k‖ + ‖x k - y k‖ := norm_sub_le _ _)
      (by simpa using ht1.add ht2)
  have htend_res : Tendsto (fun k ↦ F (x (k + 1)) + ξ (k + 1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (egNI_best_iterate hT_cyc hF_lip
      (isFunStarMonotoneAt_of_isMonotoneOperator hF_mono z₀) hz₀ hL hβ0 hβ1 hη hLη hseq).2.2.2.2.2
  have hΦ_max : MonotoneOperator.IsMaximalMonotone (compositeOp F T) := by
    have h := hT_max.add_ofFun_of_lipschitzWith hF_mono
      ((isLipschitzOp_iff_lipschitzWith hL.le).mp hF_lip)
    rwa [MonotoneOperator.opAdd_comm] at h
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace ⟨z₀, hz₀⟩ fun φ hφ z hz_weak ↦ ?_
  have hz_succ_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k + 1))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hfx := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak) f
    have hfdiff : Tendsto (fun k ↦ f (x (φ k + 1) - x (φ k))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ f.le_opNorm _) (by simpa using (htend_step.comp hφ.tendsto_atTop).const_mul ‖f‖))
    simpa using (hfx.add hfdiff).congr fun k ↦ by rw [← map_add, add_sub_cancel]
  exact MonotoneOperator.mem_zeroSet_iff.mpr <| hΦ_max.mem_of_tendsto_toWeakSpace_of_tendsto
    hz_succ_weak (htend_res.comp hφ.tendsto_atTop)
    fun k ↦ mem_compositeOp_iff.mpr ⟨ξ (φ k + 1), (hseq (φ k)).2.1, rfl⟩

/-- Strong convergence of the extragradient iterates `\label{eq:EG4NI}` (Option 1) in a
finite-dimensional real inner product space (`\label{th:EG4NI_convergence}`, Part (a)) when $T$ is
$3$-cyclically monotone with closed graph, $\mathrm{zer}(F + T) \ne \emptyset$, and $F$ is
star-monotone at every solution in $\mathrm{zer}(F + T)$. -/
theorem egNI_tendsto_finiteDimensional [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hT_closed : IsClosed (MonotoneOperator.graph T))
    (hF_lip : IsLipschitzOp L F)
    (hF_star : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hLη : L * η < β)
    {x y ζ ξ : ℕ → H}
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1))) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨_, _, _, _, _, htend_res⟩ :=
    egNI_best_iterate hT_cyc hF_lip (hF_star z₀ hz₀) hz₀ hL hβ0 hβ1 hη hLη hseq
  have hnorm_conv : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x (k + 1) - z‖ ^ 2) atTop (𝓝 l) := fun z hz ↦ by
    have hanti : Antitone (fun k ↦ ‖x k - z‖ ^ 2) := antitone_nat_of_succ_le fun k ↦ by
      have hs := egNI_one_step_descent hT_cyc hF_lip (hF_star z hz) hz hL hβ0 hβ1 hη (hseq k)
      have hnn : 0 ≤ (β - L * η) * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by
        have h1 : 0 < β - L * η := by linarith
        positivity
      linarith
    exact ⟨⨅ k, ‖x k - z‖ ^ 2, (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩)⟩
  obtain ⟨xBar, ⟨hxBar_mem, hxBar_shift⟩, huniq⟩ :=
    tendsto_of_norm_sub_converges_tendsto_residual hT_closed hF_lip ⟨z₀, hz₀⟩
      (u := fun k ↦ x (k + 1)) (p := fun k ↦ x (k + 1)) (w := fun k ↦ ξ (k + 1))
      hnorm_conv (by simp) (fun k ↦ (hseq k).2.1) htend_res
  exact ⟨xBar, ⟨hxBar_mem, (tendsto_add_atTop_iff_nat 1).mp hxBar_shift⟩,
    fun y' ⟨hy'_mem, hy'_lim⟩ ↦ huniq y' ⟨hy'_mem, (tendsto_add_atTop_iff_nat 1).mpr hy'_lim⟩⟩

/-- Strong convergence of the extragradient iterates `\label{eq:EG4NI}` (Option 1) in a
finite-dimensional real inner product space under maximal $3$-cyclic monotonicity of $T$
(`\label{th:EG4NI_convergence}`, Part (a)). -/
theorem egNI_tendsto_finiteDimensional_of_maximal [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hT_max : IsMaximalKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F)
    (hF_star : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hLη : L * η < β)
    {x y ζ ξ : ℕ → H}
    (hseq : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1))) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto x atTop (𝓝 xBar) :=
  egNI_tendsto_finiteDimensional hT_max.1 hT_max.isClosed_graph hF_lip hF_star hne hL hβ0 hβ1 hη
    hLη hseq

end MonotoneInclusions

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for `MonotoneInclusions.lean`
with `F = id`, `T = MonotoneOperator.ofFun id`, `L = 1`, `β = 1`, `η = 1 / 2`, `xStar = 0`,
and `x 0 = 1`. -/
theorem egNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1
    let β : ℝ := 1
    let η : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let ω : ℝ := 2
    let t : ℝ := 1
    let xStar : ℝ := 0
    let x : ℕ → ℝ := fun k ↦ (5 / 9 : ℝ) ^ k
    let y : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) * x k
    let ζ : ℕ → ℝ := y
    let ξ : ℕ → ℝ := x
    x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ (∀ k, x (k + 1) ≠ x k) ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMaximalKCyclicallyMonotone 3 T ∧
    MonotoneOperator.IsMaximalMonotone T ∧
    IsClosed (MonotoneOperator.graph T) ∧
    IsMonotoneOperator F ∧
    IsLipschitzOp L F ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z) ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty ∧
    (0 : ℝ) < L ∧ 0 < β ∧ β ≤ 1 ∧ β ≠ 0 ∧ 0 < η ∧ L * η < β ∧ L * η < 1 ∧
    0 < γ ∧ 1 ≤ ω ∧ 0 < t ∧
    ξ 0 ∈ T (x 0) ∧
    ∀ k : ℕ, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) (ξ (k + 1)) := by
  intro F T L β η γ ω t xStar x y ζ ξ
  have hT_max_cyc : IsMaximalKCyclicallyMonotone 3 T :=
    isMaximalKCyclicallyMonotone_ofFun_id 3 (by norm_num)
  have hT_max : MonotoneOperator.IsMaximalMonotone T := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hF_mono : IsMonotoneOperator F := fun u v ↦ by
    simp only [F, id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (u - v)]
  have hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar])
  refine ⟨by norm_num [x], by norm_num [F, x], fun k ↦ ?_, hT_max_cyc.1, hT_max_cyc, hT_max,
    hT_max_cyc.isClosed_graph, hF_mono, fun u v ↦ by simp [F, L],
    fun z _ ↦ isFunStarMonotoneAt_of_isMonotoneOperator hF_mono z, hxStar, ⟨xStar, hxStar⟩,
    by norm_num [L], by norm_num [β], by norm_num [β], by norm_num [β], by norm_num [η],
    by norm_num [L, η, β], by norm_num [L, η], by norm_num [γ], by norm_num [ω], by norm_num [t],
    rfl, fun k ↦ ⟨rfl, rfl, ?_, ?_⟩⟩
  · have hpos : (0 : ℝ) < (5 / 9 : ℝ) ^ k := by positivity
    dsimp only [x]; rw [pow_succ']; linarith
  · dsimp only [x, y, ζ, F, id_eq, η, β]; norm_num; ring
  · dsimp only [x, y, ξ, F, id_eq, η]; rw [pow_succ']; ring

end Witnesses

end Papers.arxiv_2303_17192
