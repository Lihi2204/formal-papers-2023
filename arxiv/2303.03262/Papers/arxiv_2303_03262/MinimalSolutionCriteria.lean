module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, "The
   mathematical foundations of the asymptotic iteration method", arXiv:2303.03262 (v1),
   https://arxiv.org/abs/2303.03262, DOI: https://doi.org/10.1002/mma.9154. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03262.ContinuedFractionCriteria
public import PaperLib.Analysis.DifferenceEquation.Basic
public import PaperLib.Analysis.DifferenceEquation.PoincarePerron
public import PaperLib.Analysis.DifferenceEquation.BoundedVariation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal-Solution Criteria and Asymptotic Regimes (Section 4.2, Cases 1–3)

Formalization of the normalized gauge substitution and minimal-solution criteria (Cases 1–3) in
Section 4.2 of Davide Batic and Marek Nowakowski, *The mathematical foundations of the asymptotic
iteration method* (`arXiv:2303.03262`), together with Pincherle / AIM ODE corollaries, repaired
statements, and verified counterexamples to the compiled source discrepancies.

## Main declarations

* `aimNormGauge`, `aimNormParam`, `aimNormDev`, `aimNormRootPos`, `aimNormRootNeg`,
  `aimNormGauge_isOrderTwoSolFrom_iff`, `aimNormGauge_isMinimalSol_extendFromTail`,
  `aimNormGauge_preserves_minimal`, `erratum_kk_substitution_counterexample`: normalized gauge
  substitution and golden-ratio AIM ODE erratum counterexample.
* `abs_aimNormRootNeg_lt_pos`, `case_1a_poincare_perron`, `case_1a_aim`, `case_1b_ell1`,
  `case_1b_aim`, `case_1c_repaired_ell2`, `case_1c_aim`, `case_1c_erratum_counterexample`,
  `case_1_erratum_qTilde_zero_counterexample`: Case 1(a)–(c) criteria (`qTilde < 1`) and erratum
  counterexamples.
* `case_2_coffman`, `case_2_aim`: Case 2 (`qTilde = 1`, Coffman's double-root theorem).
* `case_3_not_exists_minimal`, `case_3_bounded_variation_basis`, `case_3_aim`,
  `case_3_erratum_aim_ode_counterexample`, `case_3_erratum_nonconst_counterexample`: Case 3
  (`1 < qTilde`, bounded variation) oscillatory basis and non-existence of minimal solutions.

## Source correspondence

- `main.tex`, Section 4.2: normalized substitution (`\ref{KK}`–
  `\ref{adef}`, lines 528–547); Case 1(a)–(c) (lines 550–608); Case 2 (lines 610–614); Case 3
  (lines 616–628).

## Formalization Notes

- Lines 530–547 (`\ref{KK}`–`\ref{adef}`): `(-1/2)^(n-1)`, unshifted product, wrong `+4` sign on
  `y_{n+2}`, and `q = +4 > 1` on `p ≡ 1, q ≡ 1` (`erratum_kk_substitution_counterexample`).
- Lines 579–607 (Case 1(b)–(c)): missing `q ≠ 0` and swapped `∓`/`±` in line 605
  (`case_1c_erratum_counterexample`, `case_1_erratum_qTilde_zero_counterexample`).
- Lines 616–628 (Case 3): line 628 claims a minimal solution exists when `q > 1` under bounded
  variation, whereas no real or complex minimal solution exists (`case_3_not_exists_minimal`,
  `case_3_erratum_aim_ode_counterexample`, `case_3_erratum_nonconst_counterexample`).
-/

public section

open Filter DifferenceEquation Set Topology
open scoped ContDiff

namespace Papers.arxiv_2303_03262

/-! ### 1. Normalized Gauge Substitution and Erratum Counterexample -/

/-- Normalizing gauge factor `(1 / 2) ^ n * ∏ j ∈ Finset.Ico n₀ n, p (j - 1)`. -/
@[expose] noncomputable def aimNormGauge (p : ℕ → ℝ) (n₀ n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * ∏ j ∈ Finset.Ico n₀ n, p (j - 1)

/-- Definitional formula for `aimNormGauge`. -/
theorem aimNormGauge_def (p : ℕ → ℝ) (n₀ n : ℕ) :
    aimNormGauge p n₀ n = (1 / 2 : ℝ) ^ n * ∏ j ∈ Finset.Ico n₀ n, p (j - 1) :=
  rfl

/-- Normalized characteristic parameter `-4 * q n / (p (n - 1) * p n)`. -/
@[expose] noncomputable def aimNormParam (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  -4 * q n / (p (n - 1) * p n)

/-- Definitional formula for `aimNormParam`. -/
theorem aimNormParam_def (p q : ℕ → ℝ) (n : ℕ) :
    aimNormParam p q n = -4 * q n / (p (n - 1) * p n) :=
  rfl

/-- Deviation `aimNormParam p q n - qTilde` from the limiting value `qTilde`. -/
@[expose] noncomputable def aimNormDev (p q : ℕ → ℝ) (qTilde : ℝ) (n : ℕ) : ℝ :=
  aimNormParam p q n - qTilde

/-- Definitional formula for `aimNormDev`. -/
theorem aimNormDev_def (p q : ℕ → ℝ) (qTilde : ℝ) (n : ℕ) :
    aimNormDev p q qTilde n = aimNormParam p q n - qTilde :=
  rfl

/-- Positive branch characteristic root `1 + √(1 - qTilde)` of `r^2 - 2 r + qTilde = 0`. -/
@[expose] noncomputable def aimNormRootPos (qTilde : ℝ) : ℝ :=
  1 + Real.sqrt (1 - qTilde)

/-- Definitional formula for `aimNormRootPos`. -/
theorem aimNormRootPos_def (qTilde : ℝ) :
    aimNormRootPos qTilde = 1 + Real.sqrt (1 - qTilde) :=
  rfl

/-- Negative branch characteristic root `1 - √(1 - qTilde)` of `r^2 - 2 r + qTilde = 0`. -/
@[expose] noncomputable def aimNormRootNeg (qTilde : ℝ) : ℝ :=
  1 - Real.sqrt (1 - qTilde)

/-- Definitional formula for `aimNormRootNeg`. -/
theorem aimNormRootNeg_def (qTilde : ℝ) :
    aimNormRootNeg qTilde = 1 - Real.sqrt (1 - qTilde) :=
  rfl

/-- Nonvanishing of `aimNormGauge p n₀ n` for all `n` when `∀ m ≥ n₀, p (m - 1) ≠ 0`. -/
theorem aimNormGauge_ne_zero {p : ℕ → ℝ} {n₀ : ℕ} (hp : ∀ m : ℕ, n₀ ≤ m → p (m - 1) ≠ 0)
    (n : ℕ) : aimNormGauge p n₀ n ≠ 0 := by
  rw [aimNormGauge_def]
  refine mul_ne_zero (pow_ne_zero n (by norm_num)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hp j (Finset.mem_Ico.mp hj).1

/-- Index-shifted product form of `aimNormGauge` for `1 ≤ n₀ ≤ n`:
`aimNormGauge p n₀ n = (1 / 2) ^ n * ∏ j ∈ Finset.Ico (n₀ - 1) (n - 1), p j`. -/
theorem aimNormGauge_eq_prod_sub_one (p : ℕ → ℝ) {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) :
    aimNormGauge p n₀ n = (1 / 2 : ℝ) ^ n * ∏ j ∈ Finset.Ico (n₀ - 1) (n - 1), p j := by
  rw [aimNormGauge_def]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
      by have := Finset.mem_Ico.mp hj; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
      by have := Finset.mem_Ico.mp hk; omega⟩, by omega⟩)
    fun _ _ ↦ rfl

/-- One-step scaling identity for `aimNormGauge` at `n ≥ n₀`. -/
theorem aimNormGauge_succ (p : ℕ → ℝ) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    aimNormGauge p n₀ (n + 1) = (1 / 2 : ℝ) * p (n - 1) * aimNormGauge p n₀ n := by
  rw [aimNormGauge_def, aimNormGauge_def, pow_succ', Finset.prod_Ico_succ_top hn]; ring

/-- Two-step scaling identity for `aimNormGauge` at `n ≥ n₀` when `1 ≤ n₀`. -/
theorem aimNormGauge_succ_succ (p : ℕ → ℝ) {n₀ n : ℕ} (_hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) :
    aimNormGauge p n₀ (n + 2) = (1 / 4 : ℝ) * p n * p (n - 1) * aimNormGauge p n₀ n := by
  rw [aimNormGauge_succ p (by omega : n₀ ≤ n + 1), aimNormGauge_succ p hn,
    Nat.add_sub_cancel]; ring

private lemma aimNormGauge_step_of_norm {p q : ℕ → ℝ} {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n)
    (hp1 : p (n - 1) ≠ 0) (hp2 : p n ≠ 0) {Y : ℕ → ℝ}
    (hstep : Y (n + 2) = 2 * Y (n + 1) + -aimNormParam p q n * Y n) :
    aimNormGauge p n₀ (n + 2) * Y (n + 2) =
      p n * (aimNormGauge p n₀ (n + 1) * Y (n + 1)) + q n * (aimNormGauge p n₀ n * Y n) := by
  rw [aimNormGauge_succ_succ p hn₀ hn, aimNormGauge_succ p hn]
  rw [aimNormParam_def] at hstep
  calc (1 / 4 : ℝ) * p n * p (n - 1) * aimNormGauge p n₀ n * Y (n + 2)
    _ = (1 / 4 : ℝ) * p n * p (n - 1) * aimNormGauge p n₀ n *
          (2 * Y (n + 1) + -(-4 * q n / (p (n - 1) * p n)) * Y n) := by rw [hstep]
    _ = p n * ((1 / 2 : ℝ) * p (n - 1) * aimNormGauge p n₀ n * Y (n + 1)) +
          q n * (aimNormGauge p n₀ n * Y n) := by field_simp [hp1, hp2]; ring

/-- Exact equivalence between tail solutions of `x (n + 2) = p n * x (n + 1) + q n * x n`
under `x n = aimNormGauge p n₀ n * Y n` and the normalized recurrence
`Y (n + 2) = 2 * Y (n + 1) - aimNormParam p q n * Y n` from `n₀ ≥ 1` onward. -/
theorem aimNormGauge_isOrderTwoSolFrom_iff {p q : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (Y : ℕ → ℝ) :
    IsOrderTwoSolFrom p q n₀ (fun n ↦ aimNormGauge p n₀ n * Y n) ↔
      IsOrderTwoSolFrom (fun _ ↦ 2) (fun n ↦ -aimNormParam p q n) n₀ Y := by
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 :=
    aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hstep := h n hn; dsimp only at hstep ⊢
    rw [aimNormGauge_succ_succ p hn₀ hn, aimNormGauge_succ p hn] at hstep
    obtain ⟨hp1, hp2⟩ := hp n hn
    have hmul : aimNormGauge p n₀ n * (Y (n + 2) * (p (n - 1) * p n)) =
        aimNormGauge p n₀ n * (2 * Y (n + 1) * (p (n - 1) * p n) + 4 * q n * Y n) := by
      linear_combination 4 * hstep
    have hcancel := mul_left_cancel₀ (hG n) hmul
    rw [aimNormParam_def]; field_simp [hp1, hp2]; linarith
  · exact aimNormGauge_step_of_norm hn₀ hn (hp n hn).1 (hp n hn).2 (h n hn)

/-- Tail-shifted gauge preservation: for `1 ≤ n₀ ≤ N`, a normalized tail solution `Y` from `N`
lifts via `aimNormGauge p n₀` to a tail solution of `(p, q)` from `N`. -/
theorem aimNormGauge_isOrderTwoSolFrom_of_le {p q : ℕ → ℝ} {n₀ N : ℕ} (hn₀ : 1 ≤ n₀)
    (hn₀N : n₀ ≤ N) (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) {Y : ℕ → ℝ}
    (hY : IsOrderTwoSolFrom (fun _ ↦ 2) (fun n ↦ -aimNormParam p q n) N Y) :
    IsOrderTwoSolFrom p q N (fun n ↦ aimNormGauge p n₀ n * Y n) := fun n hn ↦
  aimNormGauge_step_of_norm hn₀ (le_trans hn₀N hn) (hp n (le_trans hn₀N hn)).1
    (hp n (le_trans hn₀N hn)).2 (hY n hn)

/-- Backward extension of a subdominant normalized tail pair `(Y, U)` from `N ≥ n₀` yields a
global minimal solution for `(p, q)` via `extendFromTail p q N`. -/
theorem aimNormGauge_isMinimalSol_extendFromTail {p q Y U : ℕ → ℝ} {n₀ N : ℕ}
    (hn₀ : 1 ≤ n₀) (hn₀N : n₀ ≤ N)
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (hq : ∀ k < N, q k ≠ 0)
    (hY : IsOrderTwoSolFrom (fun _ ↦ 2) (fun n ↦ -aimNormParam p q n) N Y)
    (hU : IsOrderTwoSolFrom (fun _ ↦ 2) (fun n ↦ -aimNormParam p q n) N U)
    (hYnz : ∃ n : ℕ, N ≤ n ∧ Y n ≠ 0) (hUev : ∀ᶠ n in atTop, U n ≠ 0)
    (hlim : Tendsto (fun n ↦ Y n / U n) atTop (𝓝 0)) :
    IsMinimalSol p q (extendFromTail p q N (fun n ↦ aimNormGauge p n₀ n * Y n)) := by
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  obtain ⟨m, hmN, hmY⟩ := hYnz
  refine isMinimalSol_extendFromTail hq (aimNormGauge_isOrderTwoSolFrom_of_le hn₀ hn₀N hp hY)
    (aimNormGauge_isOrderTwoSolFrom_of_le hn₀ hn₀N hp hU) ⟨m, hmN, mul_ne_zero (hG m) hmY⟩
    (hUev.mono fun n hn ↦ mul_ne_zero (hG n) hn)
    (hlim.congr fun n ↦ (mul_div_mul_left _ _ (hG n)).symm)

/-- A global minimal solution `Y` of `Y (n + 2) = 2 * Y (n + 1) - aimNormParam p q n * Y n` with
`∃ n ≥ N, Y n ≠ 0` lifts via `aimNormGauge p n₀` and `extendFromTail p q N` to a global minimal
solution of `(p, q)` whenever `1 ≤ n₀ ≤ N`, `∀ n ≥ n₀, p (n - 1) ≠ 0 ∧ p n ≠ 0`, and
`∀ k < N, q k ≠ 0`. -/
theorem aimNormGauge_preserves_minimal {p q Y : ℕ → ℝ} {n₀ N : ℕ} (hn₀ : 1 ≤ n₀)
    (hn₀N : n₀ ≤ N) (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0)
    (hq : ∀ k < N, q k ≠ 0)
    (hY : IsMinimalSol (fun _ ↦ 2) (fun n ↦ -aimNormParam p q n) Y)
    (hYnz : ∃ n : ℕ, N ≤ n ∧ Y n ≠ 0) :
    IsMinimalSol p q (extendFromTail p q N (fun n ↦ aimNormGauge p n₀ n * Y n)) := by
  have hpick : ∃ U : ℕ → ℝ, IsOrderTwoSol (fun _ ↦ 2) (fun k ↦ -aimNormParam p q k) U ∧
      ∀ c : ℝ, ∃ n : ℕ, U n ≠ c * Y n := by
    by_cases h0 : Y 0 = 0
    · exact ⟨cfNum _ _, isOrderTwoSol_cfNum _ _, fun c ↦ ⟨0, by simp [h0]⟩⟩
    · refine ⟨cfDen _ _, isOrderTwoSol_cfDen _ _, fun c ↦ ?_⟩
      by_cases hc : c = 0
      · exact ⟨1, by simp [hc]⟩
      · exact ⟨0, by simp [Ne.symm (mul_ne_zero hc h0)]⟩
  obtain ⟨U, hUsol, hUnp⟩ := hpick
  obtain ⟨hUev, hlim⟩ := hY.2.2 U hUsol hUnp
  exact aimNormGauge_isMinimalSol_extendFromTail hn₀ hn₀N hp hq
    (hY.isOrderTwoSol.isOrderTwoSolFrom N) (hUsol.isOrderTwoSolFrom N) hYnz hUev hlim

/-- **Golden-ratio AIM ODE counterexample for unshifted and sign-reversed gauge substitutions**:
on the smooth AIM ODE `λ₀ ≡ 1, s₀ ≡ 1` (`p_n ≡ 1, q_n ≡ 1`), (i) substituting `y ≡ 1` into the
alternating unshifted ansatz `(-1 / 2) ^ (n - 1) * (∏ j ∈ Finset.Ico n₀ (n - 1), p j) * 1` fails
`x (n + 2) = p n * x (n + 1) + q n * x n` for all `n ≥ 1`, (ii) the sign-reversed expression
`1 - 2 * 1 + (4 * q n / (p (n - 1) * p n)) * 1` is nonzero whereas `aimNormParam p q n = -4 < 1`
and `4 * q n / (p (n - 1) * p n) → 4 > 1`, (iii) the recurrence admits minimal solution
`((1 - √5) / 2) ^ n` and dominant solution `((1 + √5) / 2) ^ n`, and (iv) the unshifted positive
gauge `(1 / 2) ^ n * ∏ j ∈ Finset.Ico 1 (n - 1), pVar j` fails on non-constant `pVar` at `n = 1`.
-/
theorem erratum_kk_substitution_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ 1
    let p : ℕ → ℝ := fun n ↦ aimP lam₀ s₀ n 0
    let q : ℕ → ℝ := fun n ↦ aimQ lam₀ s₀ n 0
    let xSrc : ℕ → ℝ → (ℕ → ℝ) := fun n₀ _ n ↦
      (-1 / 2 : ℝ) ^ (n - 1) * (∏ j ∈ Finset.Ico n₀ (n - 1), p j) * 1
    let pVar : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 1
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ n : ℕ, ∀ x : ℝ, aimP lam₀ s₀ n x = 1 ∧ aimQ lam₀ s₀ n x = 1) ∧
      (∀ n₀ : ℕ, ∀ n : ℕ, 1 ≤ n →
        xSrc n₀ 0 (n + 2) - p n * xSrc n₀ 0 (n + 1) - q n * xSrc n₀ 0 n ≠ 0) ∧
      (∀ n : ℕ, (1 : ℝ) - 2 * 1 + (4 * q n / (p (n - 1) * p n)) * 1 ≠ 0) ∧
      (∀ n : ℕ, aimNormParam p q n = -4 ∧ aimNormParam p q n < 1) ∧
      Tendsto (fun n ↦ 4 * q n / (p (n - 1) * p n)) atTop (𝓝 (4 : ℝ)) ∧
      (1 : ℝ) < 4 ∧
      (IsMinimalSol p q (fun n ↦ ((1 - Real.sqrt 5) / 2) ^ n) ∧
        IsOrderTwoSol p q (fun n ↦ ((1 + Real.sqrt 5) / 2) ^ n)) ∧
      (let xUnshift : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * (∏ j ∈ Finset.Ico 1 (n - 1), pVar j) * 1
        ; xUnshift 3 ≠ pVar 1 * xUnshift 2 + q 1 * xUnshift 1) := by
  intro lam₀ s₀ p q xSrc pVar
  have hpq_fn : ∀ n : ℕ, aimP lam₀ s₀ n = (fun _ ↦ 1) ∧ aimQ lam₀ s₀ n = (fun _ ↦ 1) := by
    intro n; induction n with
    | zero => exact ⟨aimP_zero _ _, aimQ_zero _ _⟩
    | succ n ih => exact ⟨by ext x; simp [ih.1, ih.2], by ext x; simp [ih.1, ih.2]⟩
  have hpq : ∀ n : ℕ, ∀ x : ℝ, aimP lam₀ s₀ n x = 1 ∧ aimQ lam₀ s₀ n x = 1 := fun n x ↦
    ⟨congrFun (hpq_fn n).1 x, congrFun (hpq_fn n).2 x⟩
  have hp1 : ∀ n : ℕ, p n = 1 := fun n ↦ (hpq n 0).1
  have hq1 : ∀ n : ℕ, q n = 1 := fun n ↦ (hpq n 0).2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let r₁ : ℝ := (1 - Real.sqrt 5) / 2; let r₂ : ℝ := (1 + Real.sqrt 5) / 2
  have hr₁_sq : r₁ ^ 2 = r₁ + 1 := by
    dsimp only [r₁]; linarith [show ((1 - Real.sqrt 5) / 2) ^ 2 =
      (1 - 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]
  have hr₂_sq : r₂ ^ 2 = r₂ + 1 := by
    dsimp only [r₂]; linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 =
      (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]
  have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, h5]
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have hψ : IsOrderTwoSol p q (fun n ↦ r₁ ^ n) := fun n ↦ by
    dsimp only; rw [hp1 n, hq1 n, one_mul, one_mul, pow_add, hr₁_sq]; ring
  have hu : IsOrderTwoSol p q (fun n ↦ r₂ ^ n) := fun n ↦ by
    dsimp only; rw [hp1 n, hq1 n, one_mul, one_mul, pow_add, hr₂_sq]; ring
  have hdiv : Tendsto (fun n ↦ r₁ ^ n / r₂ ^ n) atTop (𝓝 0) := by
    have hnorm : ‖r₁ / r₂‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hr₂_pos, div_lt_one hr₂_pos, abs_lt]
      dsimp only [r₁, r₂]; constructor <;> linarith
    simpa only [div_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have hmin : IsMinimalSol p q (fun n ↦ r₁ ^ n) := isMinimalSol_of_tendsto_div_zero hψ hu
    ⟨0, by simp⟩ (Eventually.of_forall fun n ↦ pow_ne_zero n hr₂_pos.ne') hdiv
  refine ⟨contDiffOn_const, contDiffOn_const, hpq, ?_, fun n ↦ by rw [hp1, hp1, hq1]; norm_num,
    fun n ↦ by rw [aimNormParam_def, hp1, hp1, hq1]; norm_num, ?_, by norm_num, ⟨hmin, hu⟩, ?_⟩
  · intro n₀ n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [xSrc, hp1, hq1, Finset.prod_const_one, mul_one, one_mul]
    rw [show m + 1 + 2 - 1 = m + 2 by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 - 1 = m by omega, pow_add, pow_add]
    intro heq; have hmul : (-1 / 2 : ℝ) ^ m * (-1 / 4 : ℝ) = 0 := by linear_combination heq
    exact absurd (mul_eq_zero.mp hmul |>.resolve_left (pow_ne_zero m (by norm_num))) (by norm_num)
  · simpa only [show (fun n : ℕ ↦ 4 * q n / (p (n - 1) * p n)) = fun _ ↦ (4 : ℝ) from
      funext fun n ↦ by rw [hp1, hp1, hq1]; norm_num] using tendsto_const_nhds
  · intro xUnshift heq
    have h3 : ∏ j ∈ Finset.Ico 1 2, pVar j = 1 := by
      rw [Finset.prod_Ico_succ_top (le_refl 1), Finset.Ico_self, Finset.prod_empty, one_mul]
      simp [pVar]
    dsimp only [xUnshift] at heq
    rw [show 3 - 1 = 2 by rfl, show 2 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl, h3,
      Finset.Ico_self, show Finset.Ico 1 0 = ∅ from Finset.Ico_eq_empty (by omega),
      Finset.prod_empty] at heq
    simp only [pVar, hq1] at heq; norm_num at heq

/-! ### 2. Case 1(a)–(c): Distinct Real Roots (`qTilde < 1`) -/

/-- Unconditional strict root separation: for every `qTilde < 1`,
`|1 - √(1 - qTilde)| < |1 + √(1 - qTilde)|`. -/
theorem abs_aimNormRootNeg_lt_pos {qTilde : ℝ} (hq : qTilde < 1) :
    |aimNormRootNeg qTilde| < |aimNormRootPos qTilde| := by
  have hs : 0 < Real.sqrt (1 - qTilde) := Real.sqrt_pos.mpr (sub_pos.mpr hq)
  rw [aimNormRootNeg_def, aimNormRootPos_def,
    abs_of_pos (by linarith : 0 < 1 + Real.sqrt (1 - qTilde)), abs_lt]
  constructor <;> linarith

private lemma aimNormRoot_add (qTilde : ℝ) :
    aimNormRootNeg qTilde + aimNormRootPos qTilde = 2 := by
  rw [aimNormRootNeg_def, aimNormRootPos_def]; ring

private lemma aimNormRoot_neg_mul {qTilde : ℝ} (hq : qTilde ≤ 1) :
    -(aimNormRootNeg qTilde * aimNormRootPos qTilde) = -qTilde := by
  rw [aimNormRootNeg_def, aimNormRootPos_def]
  have hsq : Real.sqrt (1 - qTilde) ^ 2 = 1 - qTilde := Real.sq_sqrt (sub_nonneg.mpr hq)
  linarith [show (1 - Real.sqrt (1 - qTilde)) * (1 + Real.sqrt (1 - qTilde)) =
    1 - Real.sqrt (1 - qTilde) ^ 2 by ring]

private lemma aimNormRoot_sub (qTilde : ℝ) :
    aimNormRootPos qTilde - aimNormRootNeg qTilde = 2 * Real.sqrt (1 - qTilde) := by
  rw [aimNormRootPos_def, aimNormRootNeg_def]; ring

private lemma isOrderTwoSolFrom_shift_right {p q x : ℕ → ℝ} {d N : ℕ}
    (hx : IsOrderTwoSolFrom (fun k ↦ p (d + k)) (fun k ↦ q (d + k)) N x) :
    IsOrderTwoSolFrom p q (d + N) (fun n ↦ x (n - d)) := by
  intro n hn
  dsimp only
  rw [show n + 2 - d = n - d + 2 by omega, show n + 1 - d = n - d + 1 by omega]
  simpa only [show d + (n - d) = n by omega] using hx (n - d) (by omega)

private lemma prod_Ico_shift_add {K : Type*} [CommMonoid K] (f : ℕ → K) (d N n : ℕ) :
    ∏ k ∈ Finset.Ico N (n - d), f (d + k) = ∏ k ∈ Finset.Ico (d + N) n, f k := by
  by_cases h : d + N ≤ n
  · exact Finset.prod_bij (fun k _ ↦ d + k)
      (fun _ hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - d, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
        by have := Finset.mem_Ico.mp hk; omega⟩, by have := Finset.mem_Ico.mp hk; omega⟩)
      fun _ _ ↦ rfl
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega),
      Finset.prod_empty, Finset.prod_empty]

private lemma tendsto_sub_atTop (d : ℕ) : Tendsto (fun n : ℕ ↦ n - d) atTop atTop :=
  tendsto_atTop_atTop.mpr fun m ↦ ⟨d + m, fun n hn ↦ by omega⟩

private lemma aimNormRootNeg_ne_zero {qTilde : ℝ} (hq : qTilde ≤ 1) (hne : qTilde ≠ 0) :
    aimNormRootNeg qTilde ≠ 0 := fun h0 ↦ by
  have h := aimNormRoot_neg_mul hq; rw [h0, zero_mul, neg_zero] at h
  exact hne (neg_eq_zero.mp h.symm)

private lemma gaugeLiftPair {p q ψ' u' : ℕ → ℝ} {n₀ N' : ℕ} (hn₀ : 1 ≤ n₀)
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (hq : ∀ n : ℕ, q n ≠ 0)
    (hψ' : IsOrderTwoSolFrom (fun _ ↦ 2) (fun k ↦ -aimNormParam p q (n₀ + k)) N' ψ')
    (hu' : IsOrderTwoSolFrom (fun _ ↦ 2) (fun k ↦ -aimNormParam p q (n₀ + k)) N' u')
    (hψ'nz : ∀ k : ℕ, N' ≤ k → ψ' k ≠ 0) (hu'nz : ∀ k : ℕ, N' ≤ k → u' k ≠ 0)
    (hdiv' : Tendsto (fun k : ℕ ↦ ψ' k / u' k) atTop (𝓝 0)) :
    let N := n₀ + N'
    let ψ := extendFromTail p q N (fun n ↦ aimNormGauge p n₀ n * ψ' (n - n₀))
    let u := extendFromTail p q N (fun n ↦ aimNormGauge p n₀ n * u' (n - n₀))
    IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ IsMinimalSol p q ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      (∀ n : ℕ, N ≤ n → ψ n = aimNormGauge p n₀ n * ψ' (n - n₀)) ∧
      (∀ n : ℕ, N ≤ n → u n = aimNormGauge p n₀ n * u' (n - n₀)) ∧
      Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) ∧
      (ψ 0 ≠ 0 → Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  intro N ψ u
  let ψ₀ : ℕ → ℝ := fun n ↦ aimNormGauge p n₀ n * ψ' (n - n₀)
  let u₀ : ℕ → ℝ := fun n ↦ aimNormGauge p n₀ n * u' (n - n₀)
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  have hψ_sol : IsOrderTwoSol p q ψ := isOrderTwoSol_extendFromTail (fun k _ ↦ hq k)
    (aimNormGauge_isOrderTwoSolFrom_of_le hn₀ (Nat.le_add_right n₀ N') hp
      (isOrderTwoSolFrom_shift_right hψ'))
  have hu_sol : IsOrderTwoSol p q u := isOrderTwoSol_extendFromTail (fun k _ ↦ hq k)
    (aimNormGauge_isOrderTwoSolFrom_of_le hn₀ (Nat.le_add_right n₀ N') hp
      (isOrderTwoSolFrom_shift_right hu'))
  have hψ_eq : ∀ n : ℕ, N ≤ n → ψ n = ψ₀ n := fun n hn ↦ extendFromTail_eq_of_le p q N ψ₀ hn
  have hu_eq : ∀ n : ℕ, N ≤ n → u n = u₀ n := fun n hn ↦ extendFromTail_eq_of_le p q N u₀ hn
  have hψ_nz : ∀ n : ℕ, N ≤ n → ψ n ≠ 0 := fun n hn ↦ by
    rw [hψ_eq n hn]; exact mul_ne_zero (hG n) (hψ'nz (n - n₀) (by omega))
  have hu_nz : ∀ n : ℕ, N ≤ n → u n ≠ 0 := fun n hn ↦ by
    rw [hu_eq n hn]; exact mul_ne_zero (hG n) (hu'nz (n - n₀) (by omega))
  have hdiv : Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) := by
    refine (hdiv'.comp (tendsto_sub_atTop n₀)).congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hψ_eq n hn, hu_eq n hn]; dsimp only [ψ₀, u₀]
    rw [mul_div_mul_left _ _ (hG n)]
  have hψ_min : IsMinimalSol p q ψ := isMinimalSol_of_tendsto_div_zero hψ_sol hu_sol
    ⟨N, hψ_nz N le_rfl⟩ (eventually_atTop.mpr ⟨N, hu_nz⟩) hdiv
  exact ⟨hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, hψ_eq, hu_eq, hdiv,
    fun hψ0 ↦ (theorem_4_3_repaired_pincherle hψ_min hψ0).2⟩

/-- **Poincaré–Perron minimal-solution criterion (`qTilde < 1`)**: when `qTilde < 1`, `p` never
vanishes from `n₀` onward, `q` never vanishes, and `aimNormParam p q → qTilde`, there exist a
minimal solution `ψ` and a dominant solution `u` with normalized ratio limits
`aimNormRootNeg qTilde / 2` and `aimNormRootPos qTilde / 2`, subdominant ratio `ψ n / u n → 0`,
and Pincherle convergence `aimApprox p q → -(ψ 1 / ψ 0)` whenever `ψ 0 ≠ 0`. -/
theorem case_1a_poincare_perron {p q : ℕ → ℝ} {n₀ : ℕ} {qTilde : ℝ} (hqTilde : qTilde < 1)
    (hp : ∀ n : ℕ, n₀ ≤ n → p n ≠ 0) (hq : ∀ n : ℕ, q n ≠ 0)
    (hlim : Tendsto (aimNormParam p q) atTop (𝓝 qTilde)) :
    ∃ (N : ℕ) (ψ u : ℕ → ℝ),
      IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ IsMinimalSol p q ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ (n + 1) / (p (n - 1) * ψ n)) atTop (𝓝 (aimNormRootNeg qTilde / 2)) ∧
      Tendsto (fun n : ℕ ↦ u (n + 1) / (p (n - 1) * u n)) atTop (𝓝 (aimNormRootPos qTilde / 2)) ∧
      Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) ∧
      (ψ 0 ≠ 0 → Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  let n₁ : ℕ := n₀ + 1
  have hn₁ : 1 ≤ n₁ := by omega
  have hp₁ : ∀ n : ℕ, n₁ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0 := fun n hn ↦
    ⟨hp (n - 1) (by omega), hp n (by omega)⟩
  have hβ_tend : Tendsto (fun k ↦ -aimNormParam p q (n₁ + k)) atTop (𝓝 (-qTilde)) := by
    simpa only [Function.comp_def, Nat.add_comm] using
      (hlim.comp (tendsto_add_atTop_nat n₁)).neg
  obtain ⟨N', ψ', u', hψ'_sol, hu'_sol, _, ⟨ρ, hρ_tend, hψ'_succ, _, hψ'_nz⟩,
    hu'_nz, hu'_rat, hdiv', _⟩ := exists_poincare_perron_tail (K := ℝ) (α := fun _ ↦ 2)
      (β := fun k ↦ -aimNormParam p q (n₁ + k)) tendsto_const_nhds hβ_tend
      (aimNormRoot_add qTilde) (aimNormRoot_neg_mul hqTilde.le)
      (by simpa only [Real.norm_eq_abs] using abs_aimNormRootNeg_lt_pos hqTilde)
  have hψ'_nz' : ∀ k : ℕ, N' ≤ k → ψ' k ≠ 0 := hψ'_nz (Or.inr fun k _ ↦ by
    obtain ⟨hp1, hp2⟩ := hp₁ (n₁ + k) (Nat.le_add_right n₁ k)
    rw [aimNormParam_def]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num)
      (hq (n₁ + k))) (mul_ne_zero hp1 hp2)))
  obtain ⟨hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, hψ_eq, hu_eq, hdiv, hpinch⟩ :=
    gaugeLiftPair hn₁ hp₁ hq hψ'_sol hu'_sol hψ'_nz' hu'_nz hdiv'
  have hG : ∀ n : ℕ, aimNormGauge p n₁ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp₁ m hm).1
  let N := n₁ + N'
  refine ⟨N, _, _, hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, ?_, ?_, hdiv, hpinch⟩
  · refine ((hρ_tend.comp (tendsto_sub_atTop n₁)).div_const 2).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hnn₁ : n₁ ≤ n := le_trans (Nat.le_add_right n₁ N') hn
    dsimp only [Function.comp_apply]
    rw [hψ_eq (n + 1) (Nat.le_succ_of_le hn), hψ_eq n hn, aimNormGauge_succ p hnn₁,
      show n + 1 - n₁ = n - n₁ + 1 by omega, hψ'_succ (n - n₁) (by omega)]
    field_simp [(hp₁ n hnn₁).1, hG n, hψ'_nz' (n - n₁) (by omega)]
  · refine ((hu'_rat.comp (tendsto_sub_atTop n₁)).div_const 2).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hnn₁ : n₁ ≤ n := le_trans (Nat.le_add_right n₁ N') hn
    dsimp only [Function.comp_apply]
    rw [hu_eq (n + 1) (Nat.le_succ_of_le hn), hu_eq n hn, aimNormGauge_succ p hnn₁,
      show n + 1 - n₁ = n - n₁ + 1 by omega]
    field_simp [(hp₁ n hnn₁).1, hG n, hu'_nz (n - n₁) (by omega)]

private lemma aim_pincherle_of_minimal {I : Set ℝ} (hI : IsOpen I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {x : ℝ} (hxI : x ∈ I)
    {ψ : ℕ → ℝ} (hmin : IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ)
    (hψ0 : ψ 0 ≠ 0) :
    (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
        atTop (𝓝 (-(ψ 1 / ψ 0))) := by
  obtain ⟨hden, hlim⟩ := theorem_4_3_repaired_pincherle hmin hψ0
  refine ⟨hden.mono fun n hn ↦ by
    rwa [← aimPartDen_eq_aimLambda hI hlam hs n (fun k _ ↦ hq_ne k) hxI], ?_⟩
  have heq : (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
      aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) :=
    funext fun n ↦ (aimApprox_eq_aimRatio hI hlam hs n (fun k _ ↦ hq_ne k) hxI).symm
  exact heq ▸ hlim

/-- **Pointwise AIM ODE Poincaré–Perron criterion (`qTilde x < 1`)**: pointwise specialization of
`case_1a_poincare_perron` yielding minimal and dominant solutions and AIM ratio convergence on
`ℐ ⊆ I` whenever `ψ 0 ≠ 0`. -/
theorem case_1a_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {n₀ : ℕ} {qTilde : ℝ → ℝ} (hqTilde : ∀ x ∈ ℐ, qTilde x < 1)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, n₀ ≤ n → aimP lam₀ s₀ n x ≠ 0)
    (hlim : ∀ x ∈ ℐ, Tendsto
      (aimNormParam (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x))
      atTop (𝓝 (qTilde x))) :
    ∀ x ∈ ℐ, ∃ (N : ℕ) (ψ u : ℕ → ℝ),
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) u ∧
      IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ (n + 1) / (aimP lam₀ s₀ (n - 1) x * ψ n)) atTop
        (𝓝 (aimNormRootNeg (qTilde x) / 2)) ∧
      Tendsto (fun n : ℕ ↦ u (n + 1) / (aimP lam₀ s₀ (n - 1) x * u n)) atTop
        (𝓝 (aimNormRootPos (qTilde x) / 2)) ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  intro x hx; have hxI : x ∈ I := hℐ hx
  obtain ⟨N, ψ, u, hψ, hu, hmin, hψnz, hunz, hψr, hur, _, _⟩ :=
    case_1a_poincare_perron (hqTilde x hx) (hp x hx) (fun k ↦ hq_ne k x hxI) (hlim x hx)
  exact ⟨N, ψ, u, hψ, hu, hmin, hψnz, hunz, hψr, hur,
    fun hψ0 ↦ aim_pincherle_of_minimal hI hlam hs hq_ne hxI hmin hψ0⟩

/-- **Summable-deviation Levinson–Elaydi criterion (`qTilde < 1`, `qTilde ≠ 0`)**: under `1 ≤ n₀`,
nonvanishing `p` from `n₀ - 1` and global nonvanishing `q`, and `∑ |aimNormDev p q qTilde n| < ∞`,
there exist global minimal `ψ` and dominant `u` with nonzero limits against
`aimNormGauge p n₀ n * aimNormRootNeg qTilde ^ n` and
`aimNormGauge p n₀ n * aimNormRootPos qTilde ^ n`, `ψ n / u n → 0`, and Pincherle convergence
whenever `ψ 0 ≠ 0`. -/
theorem case_1b_ell1 {p q : ℕ → ℝ} {n₀ : ℕ} {qTilde : ℝ} (hn₀ : 1 ≤ n₀)
    (hqTilde : qTilde < 1) (hqTilde_ne : qTilde ≠ 0)
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (hq : ∀ n : ℕ, q n ≠ 0)
    (hsum : Summable fun n : ℕ ↦ |aimNormDev p q qTilde n|) :
    ∃ (N : ℕ) (ψ u : ℕ → ℝ) (L₁ L₂ : ℝ), L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ IsMinimalSol p q ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge p n₀ n * aimNormRootNeg qTilde ^ n))
        atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦ u n / (aimNormGauge p n₀ n * aimNormRootPos qTilde ^ n))
        atTop (𝓝 L₂) ∧
      Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) ∧
      (ψ 0 ≠ 0 → Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  have hr₁_ne := aimNormRootNeg_ne_zero hqTilde.le hqTilde_ne
  have hr₂_ne : aimNormRootPos qTilde ≠ 0 := by
    rw [aimNormRootPos_def]; linarith [Real.sqrt_nonneg (1 - qTilde)]
  have hβ_sum : Summable fun k : ℕ ↦ ‖-aimNormParam p q (n₀ + k) - -qTilde‖ := by
    have hshift : Summable fun k : ℕ ↦ |aimNormDev p q qTilde (n₀ + k)| := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff n₀).mpr hsum
    exact hshift.congr fun k ↦ by
      rw [Real.norm_eq_abs, aimNormDev_def, show -aimNormParam p q (n₀ + k) - -qTilde =
        -(aimNormParam p q (n₀ + k) - qTilde) by ring, abs_neg]
  obtain ⟨N', ψ', u', c₁, c₂, hc₁, hc₂, hψ'_sol, hu'_sol, hψ'_nz, hu'_nz,
    hψ'_lim, hu'_lim, hdiv', _⟩ := exists_asymptotic_pow_of_summable (K := ℝ) (α := fun _ ↦ 2)
      (β := fun k ↦ -aimNormParam p q (n₀ + k)) (a := 2) (b := -qTilde)
      (aimNormRoot_add qTilde) (aimNormRoot_neg_mul hqTilde.le)
      (by simpa only [Real.norm_eq_abs] using abs_aimNormRootNeg_lt_pos hqTilde) hr₁_ne
      (by simpa only [sub_self, norm_zero] using summable_zero) hβ_sum
  obtain ⟨hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, hψ_eq, hu_eq, hdiv, hpinch⟩ :=
    gaugeLiftPair hn₀ hp hq hψ'_sol hu'_sol hψ'_nz hu'_nz hdiv'
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  let N := n₀ + N'
  refine ⟨N, _, _, c₁ / aimNormRootNeg qTilde ^ n₀, c₂ / aimNormRootPos qTilde ^ n₀,
    div_ne_zero hc₁ (pow_ne_zero n₀ hr₁_ne), div_ne_zero hc₂ (pow_ne_zero n₀ hr₂_ne),
    hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, ?_, ?_, hdiv, hpinch⟩
  · refine ((hψ'_lim.comp (tendsto_sub_atTop n₀)).div_const (aimNormRootNeg qTilde ^ n₀)).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hnn₀ : n₀ ≤ n := le_trans (Nat.le_add_right n₀ N') hn
    dsimp only [Function.comp_apply]; rw [hψ_eq n hn]
    have hpow : aimNormRootNeg qTilde ^ (n - n₀) * aimNormRootNeg qTilde ^ n₀ =
        aimNormRootNeg qTilde ^ n := by rw [← pow_add, Nat.sub_add_cancel hnn₀]
    rw [div_div, hpow]; field_simp [hG n, pow_ne_zero n hr₁_ne]
  · refine ((hu'_lim.comp (tendsto_sub_atTop n₀)).div_const (aimNormRootPos qTilde ^ n₀)).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hnn₀ : n₀ ≤ n := le_trans (Nat.le_add_right n₀ N') hn
    dsimp only [Function.comp_apply]; rw [hu_eq n hn]
    have hpow : aimNormRootPos qTilde ^ (n - n₀) * aimNormRootPos qTilde ^ n₀ =
        aimNormRootPos qTilde ^ n := by rw [← pow_add, Nat.sub_add_cancel hnn₀]
    rw [div_div, hpow]; field_simp [hG n, pow_ne_zero n hr₂_ne]

/-- **Pointwise AIM ODE summable-deviation criterion (`qTilde x < 1`, `qTilde x ≠ 0`)**: pointwise
specialization of `case_1b_ell1` and AIM ratio convergence on `ℐ ⊆ I`. -/
theorem case_1b_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {qTilde : ℝ → ℝ}
    (hqTilde : ∀ x ∈ ℐ, qTilde x < 1 ∧ qTilde x ≠ 0)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, n₀ ≤ n → aimP lam₀ s₀ (n - 1) x ≠ 0 ∧ aimP lam₀ s₀ n x ≠ 0)
    (hsum : ∀ x ∈ ℐ, Summable fun n : ℕ ↦
      |aimNormDev (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (qTilde x) n|) :
    ∀ x ∈ ℐ, ∃ (N : ℕ) (ψ u : ℕ → ℝ) (L₁ L₂ : ℝ), L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) u ∧
      IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n *
        aimNormRootNeg (qTilde x) ^ n)) atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦ u n / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n *
        aimNormRootPos (qTilde x) ^ n)) atTop (𝓝 L₂) ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  intro x hx; have hxI : x ∈ I := hℐ hx
  obtain ⟨N, ψ, u, L₁, L₂, hL₁, hL₂, hψ, hu, hmin, hψnz, hunz, hψa, hua, _, _⟩ :=
    case_1b_ell1 hn₀ (hqTilde x hx).1 (hqTilde x hx).2 (hp x hx)
      (fun k ↦ hq_ne k x hxI) (hsum x hx)
  exact ⟨N, ψ, u, L₁, L₂, hL₁, hL₂, hψ, hu, hmin, hψnz, hunz, hψa, hua,
    fun hψ0 ↦ aim_pincherle_of_minimal hI hlam hs hq_ne hxI hmin hψ0⟩

/-- **Square-summable-deviation Levinson–Elaydi criterion (`qTilde < 1`, `qTilde ≠ 0`)**: under
`1 ≤ n₀`, nonvanishing `p` from `n₀ - 1` and global nonvanishing `q`, and
`∑ |aimNormDev p q qTilde n| ^ 2 < ∞`, there exist minimal `ψ` and dominant `u` with nonzero
product-gauge limits, `ψ n / u n → 0`, and Pincherle convergence whenever `ψ 0 ≠ 0`. -/
theorem case_1c_repaired_ell2 {p q : ℕ → ℝ} {n₀ : ℕ} {qTilde : ℝ} (hn₀ : 1 ≤ n₀)
    (hqTilde : qTilde < 1) (hqTilde_ne : qTilde ≠ 0)
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (hq : ∀ n : ℕ, q n ≠ 0)
    (hsum : Summable fun n : ℕ ↦ |aimNormDev p q qTilde n| ^ 2) :
    ∃ (N : ℕ) (ψ u : ℕ → ℝ) (L₁ L₂ : ℝ), L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ IsMinimalSol p q ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge p n₀ n * ∏ k ∈ Finset.Ico N n,
        (1 - Real.sqrt (1 - qTilde) + aimNormDev p q qTilde k / (2 * Real.sqrt (1 - qTilde)))))
        atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦ u n / (aimNormGauge p n₀ n * ∏ k ∈ Finset.Ico N n,
        (1 + Real.sqrt (1 - qTilde) - aimNormDev p q qTilde k / (2 * Real.sqrt (1 - qTilde)))))
        atTop (𝓝 L₂) ∧
      Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) ∧
      (ψ 0 ≠ 0 → Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  have hr₁_ne := aimNormRootNeg_ne_zero hqTilde.le hqTilde_ne
  have hβ_sum : Summable fun k : ℕ ↦ ‖-aimNormParam p q (n₀ + k) - -qTilde‖ ^ 2 := by
    have hshift : Summable fun k : ℕ ↦ |aimNormDev p q qTilde (n₀ + k)| ^ 2 := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff n₀).mpr hsum
    exact hshift.congr fun k ↦ by
      rw [Real.norm_eq_abs, aimNormDev_def, show -aimNormParam p q (n₀ + k) - -qTilde =
        -(aimNormParam p q (n₀ + k) - qTilde) by ring, abs_neg]
  obtain ⟨N', ψ', u', L₁, L₂, hL₁, hL₂, hψ'_sol, hu'_sol, hψ'_nz, hu'_nz,
    hψ'_lim, hu'_lim, hdiv', _⟩ := exists_asymptotic_prod_of_summable_sq (K := ℝ) (α := fun _ ↦ 2)
      (β := fun k ↦ -aimNormParam p q (n₀ + k)) (a := 2) (b := -qTilde)
      (aimNormRoot_add qTilde) (aimNormRoot_neg_mul hqTilde.le)
      (by simpa only [Real.norm_eq_abs] using abs_aimNormRootNeg_lt_pos hqTilde) hr₁_ne
      (by simpa only [sub_self, norm_zero, sq, mul_zero] using summable_zero) hβ_sum
  obtain ⟨hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, hψ_eq, hu_eq, hdiv, hpinch⟩ :=
    gaugeLiftPair hn₀ hp hq hψ'_sol hu'_sol hψ'_nz hu'_nz hdiv'
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  have hf1 : ∀ k : ℕ, aimNormRootNeg qTilde - (-aimNormParam p q k - -qTilde +
      aimNormRootNeg qTilde * (2 - 2)) / (aimNormRootPos qTilde - aimNormRootNeg qTilde) =
      1 - Real.sqrt (1 - qTilde) + aimNormDev p q qTilde k / (2 * Real.sqrt (1 - qTilde)) :=
    fun k ↦ by rw [aimNormRoot_sub, aimNormRootNeg_def, aimNormDev_def]; ring
  have hf2 : ∀ k : ℕ, aimNormRootPos qTilde + (-aimNormParam p q k - -qTilde +
      aimNormRootPos qTilde * (2 - 2)) / (aimNormRootPos qTilde - aimNormRootNeg qTilde) =
      1 + Real.sqrt (1 - qTilde) - aimNormDev p q qTilde k / (2 * Real.sqrt (1 - qTilde)) :=
    fun k ↦ by rw [aimNormRoot_sub, aimNormRootPos_def, aimNormDev_def]; ring
  let N := n₀ + N'
  refine ⟨N, _, _, L₁, L₂, hL₁, hL₂, hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, ?_, ?_, hdiv, hpinch⟩
  · refine (hψ'_lim.comp (tendsto_sub_atTop n₀)).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hψ_eq n hn, mul_div_mul_left _ _ (hG n)]
    congr 1; rw [← prod_Ico_shift_add]; exact Finset.prod_congr rfl fun k _ ↦ hf1 (n₀ + k)
  · refine (hu'_lim.comp (tendsto_sub_atTop n₀)).congr'
      ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hu_eq n hn, mul_div_mul_left _ _ (hG n)]
    congr 1; rw [← prod_Ico_shift_add]; exact Finset.prod_congr rfl fun k _ ↦ hf2 (n₀ + k)

/-- **Pointwise AIM ODE square-summable-deviation criterion (`qTilde x < 1`, `qTilde x ≠ 0`)**:
pointwise specialization of `case_1c_repaired_ell2` and AIM ratio convergence on `ℐ ⊆ I`. -/
theorem case_1c_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {qTilde : ℝ → ℝ}
    (hqTilde : ∀ x ∈ ℐ, qTilde x < 1 ∧ qTilde x ≠ 0)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, n₀ ≤ n → aimP lam₀ s₀ (n - 1) x ≠ 0 ∧ aimP lam₀ s₀ n x ≠ 0)
    (hsum : ∀ x ∈ ℐ, Summable fun n : ℕ ↦
      |aimNormDev (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (qTilde x) n| ^ 2) :
    ∀ x ∈ ℐ, ∃ (N : ℕ) (ψ u : ℕ → ℝ) (L₁ L₂ : ℝ), L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) u ∧
      IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n *
        ∏ k ∈ Finset.Ico N n, (1 - Real.sqrt (1 - qTilde x) +
          aimNormDev (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (qTilde x) k /
            (2 * Real.sqrt (1 - qTilde x))))) atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦ u n / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n *
        ∏ k ∈ Finset.Ico N n, (1 + Real.sqrt (1 - qTilde x) -
          aimNormDev (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (qTilde x) k /
            (2 * Real.sqrt (1 - qTilde x))))) atTop (𝓝 L₂) ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  intro x hx; have hxI : x ∈ I := hℐ hx
  obtain ⟨N, ψ, u, L₁, L₂, hL₁, hL₂, hψ, hu, hmin, hψnz, hunz, hψa, hua, _, _⟩ :=
    case_1c_repaired_ell2 hn₀ (hqTilde x hx).1 (hqTilde x hx).2 (hp x hx)
      (fun k ↦ hq_ne k x hxI) (hsum x hx)
  exact ⟨N, ψ, u, L₁, L₂, hL₁, hL₂, hψ, hu, hmin, hψnz, hunz, hψa, hua,
    fun hψ0 ↦ aim_pincherle_of_minimal hI hlam hs hq_ne hxI hmin hψ0⟩

/-- **Counterexample to swapped-branch product asymptotics (`qTilde ≠ 0`)**: on `p ≡ 4`,
`q ≡ -3` (`∀ n, p n ≠ 0 ∧ q n ≠ 0` and `qTilde = 3 / 4 < 1`), the positive-root product ansatz
`xSrcMinus` grows as `3 ^ (n - n₀)` relative to the negative-root ansatz `xSrcPlus` and fails the
recurrence `(p, q)`, while `1` is minimal and `3 ^ n` solves `(p, q)` (note
`case_1_erratum_qTilde_zero_counterexample` handles `qTilde = 0` with `∀ n, q n ≠ 0`). -/
theorem case_1c_erratum_counterexample :
    let p : ℕ → ℝ := fun _ ↦ 4
    let q : ℕ → ℝ := fun _ ↦ -3
    let qTilde : ℝ := 3 / 4
    let xSrcPlus : ℕ → ℕ → ℝ := fun n₀ n ↦ (-1 / 2 : ℝ) ^ n *
      (∏ j ∈ Finset.Ico n₀ (n - 1), p j) * ∏ j ∈ Finset.Ico n₀ n,
        (1 - Real.sqrt (1 - qTilde) + aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde)))
    let xSrcMinus : ℕ → ℕ → ℝ := fun n₀ n ↦ (-1 / 2 : ℝ) ^ n *
      (∏ j ∈ Finset.Ico n₀ (n - 1), p j) * ∏ j ∈ Finset.Ico n₀ n,
        (1 + Real.sqrt (1 - qTilde) - aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde)))
    (∀ n : ℕ, p n ≠ 0 ∧ q n ≠ 0) ∧
      (∀ n : ℕ, aimNormParam p q n = qTilde) ∧ qTilde < 1 ∧
      (∀ n : ℕ, aimNormDev p q qTilde n = 0) ∧
      IsMinimalSol p q (fun _ ↦ 1) ∧ IsOrderTwoSol p q (fun n ↦ (3 : ℝ) ^ n) ∧
      (∀ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → |xSrcMinus n₀ n / xSrcPlus n₀ n| = (3 : ℝ) ^ (n - n₀)) ∧
      (∀ n₀ : ℕ, Tendsto (fun n ↦ |xSrcMinus n₀ n / xSrcPlus n₀ n|) atTop atTop) ∧
      (∀ n₀ : ℕ, ¬ IsOrderTwoSol p q (xSrcMinus n₀)) := by
  intro p q qTilde xSrcPlus xSrcMinus
  have hparam : ∀ n : ℕ, aimNormParam p q n = qTilde := fun n ↦ by
    rw [aimNormParam_def]; dsimp only [p, q, qTilde]; norm_num
  have hdev : ∀ n : ℕ, aimNormDev p q qTilde n = 0 := fun n ↦ by
    rw [aimNormDev_def, hparam n, sub_self]
  have hsqrt : Real.sqrt (1 - qTilde) = 1 / 2 := by
    dsimp only [qTilde]; rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu : IsOrderTwoSol p q (fun n ↦ (3 : ℝ) ^ n) := fun n ↦ by
    dsimp only [p, q]; rw [pow_add]; ring
  have hmin : IsMinimalSol p q (fun _ ↦ 1) := isMinimalSol_of_tendsto_div_zero
    (fun n ↦ by dsimp only [p, q]; norm_num) hu ⟨0, one_ne_zero⟩
    (Eventually.of_forall fun n ↦ pow_ne_zero n (by norm_num))
    (by simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1))
  have hfacP : ∀ j : ℕ, 1 - Real.sqrt (1 - qTilde) +
      aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde)) = 1 / 2 := fun j ↦ by
    rw [hdev j, hsqrt]; norm_num
  have hfacM : ∀ j : ℕ, 1 + Real.sqrt (1 - qTilde) -
      aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde)) = 3 / 2 := fun j ↦ by
    rw [hdev j, hsqrt]; norm_num
  have hrat_eq : ∀ n₀ n : ℕ, n₀ ≤ n →
      |xSrcMinus n₀ n / xSrcPlus n₀ n| = (3 : ℝ) ^ (n - n₀) := fun n₀ n hn ↦ by
    dsimp only [xSrcMinus, xSrcPlus]
    have hprodP : ∏ j ∈ Finset.Ico n₀ n, (1 - Real.sqrt (1 - qTilde) +
        aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde))) = (1 / 2 : ℝ) ^ (n - n₀) := by
      rw [Finset.prod_congr rfl fun j _ ↦ hfacP j, Finset.prod_const, Nat.card_Ico]
    have hprodM : ∏ j ∈ Finset.Ico n₀ n, (1 + Real.sqrt (1 - qTilde) -
        aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde))) = (3 / 2 : ℝ) ^ (n - n₀) := by
      rw [Finset.prod_congr rfl fun j _ ↦ hfacM j, Finset.prod_const, Nat.card_Ico]
    have hpre : (-1 / 2 : ℝ) ^ n * ∏ j ∈ Finset.Ico n₀ (n - 1), p j ≠ 0 := mul_ne_zero
      (pow_ne_zero n (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        dsimp only [p]; norm_num)
    rw [hprodP, hprodM, mul_div_mul_left _ _ hpre, ← div_pow,
      show (3 / 2 : ℝ) / (1 / 2) = 3 by norm_num, abs_of_nonneg (pow_nonneg (by norm_num) _)]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, hparam, by norm_num, hdev, hmin, hu, hrat_eq,
    fun n₀ ↦ ?_, fun n₀ hsol ↦ ?_⟩
  · exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp
      (tendsto_sub_atTop n₀)).congr' ((eventually_ge_atTop n₀).mono fun n hn ↦
        (hrat_eq n₀ n hn).symm)
  · have h0 := hsol (n₀ + 1)
    have hconstP : ∀ m : ℕ, ∏ j ∈ Finset.Ico n₀ (n₀ + m), p j = (4 : ℝ) ^ m := fun m ↦ by
      simp [p, Finset.prod_const, Nat.card_Ico]
    have hconstM : ∀ m : ℕ, ∏ j ∈ Finset.Ico n₀ (n₀ + m), (1 + Real.sqrt (1 - qTilde) -
        aimNormDev p q qTilde j / (2 * Real.sqrt (1 - qTilde))) = (3 / 2 : ℝ) ^ m := fun m ↦ by
      rw [Finset.prod_congr rfl fun j _ ↦ hfacM j, Finset.prod_const, Nat.card_Ico,
        Nat.add_sub_cancel_left]
    dsimp only [xSrcMinus] at h0
    rw [show n₀ + 1 + 2 - 1 = n₀ + 2 by omega, show n₀ + 1 + 1 - 1 = n₀ + 1 by omega,
      show n₀ + 1 - 1 = n₀ + 0 by omega, show n₀ + 1 + 2 = n₀ + 3 by omega,
      show n₀ + 1 + 1 = n₀ + 2 by omega, hconstP 0, hconstP 1, hconstP 2,
      hconstM 1, hconstM 2, hconstM 3, pow_add, pow_add, pow_add] at h0
    dsimp only [p, q] at h0
    have hmul : (-1 / 2 : ℝ) ^ n₀ * (-18 : ℝ) = 0 := by linear_combination h0
    exact absurd (mul_eq_zero.mp hmul |>.resolve_left (pow_ne_zero n₀ (by norm_num)))
      (by norm_num)

/-- **Counterexample with nonvanishing `q` showing `qTilde ≠ 0` is essential for power and product
asymptotics**: (i) `p ≡ 1`, `q n = (1 / 2) ^ n` satisfies `∀ n, p n ≠ 0 ∧ q n ≠ 0` and
`∑ |aimNormDev p q 0 n| < ∞`, yet `aimNormRootNeg 0 ^ n = 0` for `n ≥ 1`, so
`ψ n / (aimNormGauge p 1 n * aimNormRootNeg 0 ^ n)` cannot converge to any `L ≠ 0`; (ii) `p ≡ 1`,
`q n = 1 / (n + 1)` satisfies `∀ n, p n ≠ 0 ∧ q n ≠ 0` and `∑ |aimNormDev p q 0 n| ^ 2 < ∞`, yet
for every minimal solution `ψ` and every `N`, the ratio against the `qTilde = 0` product gauge
converges to `0`. -/
theorem case_1_erratum_qTilde_zero_counterexample :
    (let p : ℕ → ℝ := fun _ ↦ 1
     let q : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
     (∀ n : ℕ, p n ≠ 0 ∧ q n ≠ 0) ∧
       Tendsto (aimNormParam p q) atTop (𝓝 (0 : ℝ)) ∧
       Summable (fun n : ℕ ↦ |aimNormDev p q 0 n|) ∧
       (∀ ψ : ℕ → ℝ, ∀ L : ℝ, L ≠ 0 →
         ¬ Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge p 1 n * aimNormRootNeg 0 ^ n))
           atTop (𝓝 L))) ∧
    (let p : ℕ → ℝ := fun _ ↦ 1
     let q : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
     (∀ n : ℕ, p n ≠ 0 ∧ q n ≠ 0) ∧
       Tendsto (aimNormParam p q) atTop (𝓝 (0 : ℝ)) ∧
       Summable (fun n : ℕ ↦ |aimNormDev p q 0 n| ^ 2) ∧
       (∀ ψ : ℕ → ℝ, IsMinimalSol p q ψ → ∀ N : ℕ,
         Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge p 1 n * ∏ k ∈ Finset.Ico N n,
           (1 - Real.sqrt (1 - 0) + aimNormDev p q 0 k / (2 * Real.sqrt (1 - 0)))))
           atTop (𝓝 0))) := by
  refine ⟨?_, ?_⟩
  · intro p q
    have hparam : ∀ n : ℕ, aimNormParam p q n = -4 * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [aimNormParam_def]; dsimp only [p, q]; ring
    have htend : Tendsto (aimNormParam p q) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).const_mul (-4)).congr fun n ↦ (hparam n).symm
    have hsum : Summable fun n : ℕ ↦ |aimNormDev p q 0 n| := by
      refine ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_left 4).congr fun n ↦ ?_
      rw [aimNormDev_def, hparam n, sub_zero, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (pow_nonneg (by norm_num) n)]
    refine ⟨fun n ↦ ⟨one_ne_zero, pow_ne_zero n (by norm_num)⟩, htend, hsum, fun ψ L hL hlim ↦ ?_⟩
    have hr0 : aimNormRootNeg 0 = 0 := by rw [aimNormRootNeg_def]; norm_num
    have hzero : Tendsto (fun n : ℕ ↦ ψ n / (aimNormGauge p 1 n * aimNormRootNeg 0 ^ n))
        atTop (𝓝 0) := tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only; rw [hr0, zero_pow (by omega : n ≠ 0), mul_zero, div_zero]
    exact hL (tendsto_nhds_unique hlim hzero)
  · intro p q
    have hparam : ∀ n : ℕ, aimNormParam p q n = -4 / ((n : ℝ) + 1) := fun n ↦ by
      rw [aimNormParam_def]; dsimp only [p, q]; ring
    have htend : Tendsto (aimNormParam p q) atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (-4 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ))).const_mul (-4 : ℝ)
      exact h0.congr fun n ↦ by rw [hparam n]; ring
    have hq_tend : Tendsto q atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsum_sq : Summable fun n : ℕ ↦ |aimNormDev p q 0 n| ^ 2 := by
      have hp2 : Summable fun n : ℕ ↦ 16 * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
        (((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).comp_injective
          Nat.succ_injective).mul_left 16
      exact hp2.congr fun n ↦ by
        rw [aimNormDev_def, hparam n, sub_zero, sq_abs, div_pow]; push_cast; norm_num; ring
    refine ⟨fun n ↦ ⟨one_ne_zero, div_ne_zero one_ne_zero (by positivity)⟩, htend, hsum_sq, ?_⟩
    intro ψ hψ N
    obtain ⟨N₀, ψ₀, _, _, _, _, ⟨ρ, hρ_tend, hψ₀_succ, hρ_eq, hψ₀_nz⟩, hu₀_nz, _,
      hdiv₀, hmin₀⟩ :=
      exists_poincare_perron_tail (K := ℝ) (α := p) (β := q) tendsto_const_nhds hq_tend
        (zero_add 1) (by simp) (by norm_num)
    have hψ_min₀ : IsMinimalSol p q (extendFromTail p q N₀ ψ₀) :=
      hmin₀ fun k _ ↦ div_ne_zero one_ne_zero (by positivity)
    obtain ⟨c, _, rfl⟩ := hψ_min₀.unique_up_to_const hψ
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hρ_tend.norm.eventually (gt_mem_nhds (by norm_num :
      ‖(0 : ℝ)‖ < 1 / 2)))
    let M : ℕ := max (max N₀ N) (max M₀ 1)
    have hMN₀ : N₀ ≤ M := le_trans (le_max_left N₀ N) (le_max_left _ _)
    have hMN : N ≤ M := le_trans (le_max_right N₀ N) (le_max_left _ _)
    have hstep_pos : ∀ k : ℕ, M ≤ k → (1 : ℝ) + 2 / (3 * ((k : ℝ) + 2)) ≤ 1 - ρ (k + 1) := by
      intro k hk
      have hρk2 : |ρ (k + 2)| < 1 / 2 := by
        simpa only [Real.norm_eq_abs] using hM₀ (k + 2) (by omega)
      have hden_pos : 0 < 1 - ρ (k + 2) := by linarith [(abs_lt.mp hρk2).2]
      have hden_lt : 1 - ρ (k + 2) < 3 / 2 := by linarith [(abs_lt.mp hρk2).1]
      have hrec := (hρ_eq (k + 1) (by omega)).2
      dsimp only [p, q] at hrec
      have hneg : ρ (k + 1) = -(1 / (((k + 1 : ℕ) : ℝ) + 1)) / (1 - ρ (k + 2)) := hrec
      have hbound : 2 / (3 * ((k : ℝ) + 2)) ≤ -ρ (k + 1) := by
        rw [hneg, neg_div, neg_neg]
        have hcast : (1 : ℝ) / ((k : ℝ) + 2) = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast; ring
        have h1 : (1 / ((k : ℝ) + 2)) / (3 / 2) ≤
            (1 / (((k + 1 : ℕ) : ℝ) + 1)) / (1 - ρ (k + 2)) := by
          rw [hcast]
          exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
        have h2 : (1 / ((k : ℝ) + 2)) / (3 / 2) = 2 / (3 * ((k : ℝ) + 2)) := by field_simp
        linarith
      linarith
    let f : ℕ → ℝ := fun k ↦
      1 - Real.sqrt (1 - 0) + aimNormDev p q 0 k / (2 * Real.sqrt (1 - 0))
    have hf_eq : ∀ k : ℕ, f k = -2 / ((k : ℝ) + 1) := fun k ↦ by
      dsimp only [f]; rw [aimNormDev_def, hparam k]; norm_num; ring
    have hprod_ge : ∀ d : ℕ, 1 + ∑ j ∈ Finset.range d, 2 / (3 * ((M + j : ℕ) : ℝ) + 6) ≤
        ∏ j ∈ Finset.range d, (1 + 2 / (3 * ((M + j : ℕ) : ℝ) + 6)) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have h1 : 0 ≤ ∑ j ∈ Finset.range d, 2 / (3 * ((M + j : ℕ) : ℝ) + 6) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have h2 : 0 ≤ 2 / (3 * ((M + d : ℕ) : ℝ) + 6) := by positivity
        nlinarith
    have hsum_atTop :
        Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.range d, 2 / (3 * ((M + j : ℕ) : ℝ) + 6))
          atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B; by_contra hnot; push Not at hnot
      have hsummable : Summable fun j : ℕ ↦ 2 / (3 * ((M + j : ℕ) : ℝ) + 6) := by
        refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := B) fun d ↦ ?_
        obtain ⟨m, hm1, hm2⟩ := hnot d
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm1)
          fun _ _ _ ↦ by positivity).trans hm2.le
      have hshift_sum : Summable fun j : ℕ ↦ 1 / (((M + 2 + j : ℕ) : ℝ) ^ 1) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
          (hsummable.mul_left (3 / 2))
        have h1 : 1 / (((M + 2 + j : ℕ) : ℝ) ^ 1) ≤ 1 / ((M + j : ℝ) + 2) := by
          rw [pow_one]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have h2 : (3 / 2 : ℝ) * (2 / (3 * ((M + j : ℕ) : ℝ) + 6)) = 1 / ((M + j : ℝ) + 2) := by
          push_cast; field_simp; ring
        linarith
      exact absurd ((Real.summable_one_div_nat_pow (p := 1)).mp
        ((summable_nat_add_iff (M + 2)).mp (by simpa only [Nat.add_comm] using hshift_sum)))
        (by norm_num)
    let A : ℕ → ℝ := fun n ↦
      |(c * extendFromTail p q N₀ ψ₀ n) / (aimNormGauge p 1 n * ∏ k ∈ Finset.Ico N n, f k)|
    have hA_step : ∀ k : ℕ, M ≤ k → A (k + 1) ≤ A k / (1 + 2 / (3 * ((k : ℝ) + 2))) := by
      intro k hk; have hkN₀ : N₀ ≤ k := le_trans hMN₀ hk; have hkN : N ≤ k := le_trans hMN hk
      have hG : aimNormGauge p 1 k ≠ 0 :=
        aimNormGauge_ne_zero (p := p) (n₀ := 1) (fun _ _ ↦ by dsimp only [p]; norm_num) k
      have hP : ∏ j ∈ Finset.Ico N k, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [hf_eq j]; exact div_ne_zero (by norm_num) (by positivity)
      have hψk : extendFromTail p q N₀ ψ₀ (k + 1) = ρ k * extendFromTail p q N₀ ψ₀ k := by
        rw [extendFromTail_eq_of_le p q N₀ ψ₀ (Nat.le_succ_of_le hkN₀),
          extendFromTail_eq_of_le p q N₀ ψ₀ hkN₀]; exact hψ₀_succ k hkN₀
      have hρk_eq : ρ k = -(1 / ((k : ℝ) + 1)) / (1 - ρ (k + 1)) := (hρ_eq k hkN₀).2
      have hden_pos : 0 < 1 - ρ (k + 1) := by
        have h0 : 0 < (1 : ℝ) + 2 / (3 * ((k : ℝ) + 2)) := by positivity
        linarith [hstep_pos k hk]
      have hA_eq : A (k + 1) = A k / (1 - ρ (k + 1)) := by
        dsimp only [A]
        rw [hψk, aimNormGauge_succ p (by omega : 1 ≤ k), Finset.prod_Ico_succ_top hkN,
          show p (k - 1) = 1 from rfl, mul_one, hf_eq k, hρk_eq]
        have hfac_eq : c * (-(1 / ((k : ℝ) + 1)) / (1 - ρ (k + 1)) * extendFromTail p q N₀ ψ₀ k) /
            (1 / 2 * aimNormGauge p 1 k * ((∏ j ∈ Finset.Ico N k, f j) * (-2 / ((k : ℝ) + 1)))) =
            (c * extendFromTail p q N₀ ψ₀ k / (aimNormGauge p 1 k * ∏ j ∈ Finset.Ico N k, f j)) /
              (1 - ρ (k + 1)) := by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hG, hP, hk1, hden_pos.ne']
        rw [hfac_eq, abs_div, abs_of_pos hden_pos]
      rw [hA_eq]; exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (hstep_pos k hk)
    have hA_bound : ∀ d : ℕ,
        A (M + d) ≤ A M / (1 + ∑ j ∈ Finset.range d, 2 / (3 * ((M + j : ℕ) : ℝ) + 6)) := by
      intro d
      have hrec : ∀ e : ℕ,
          A (M + e) ≤ A M / ∏ j ∈ Finset.range e, (1 + 2 / (3 * ((M + j : ℕ) : ℝ) + 6)) := by
        intro e; induction e with
        | zero => simp
        | succ e ih =>
          rw [Nat.add_succ, Finset.prod_range_succ, ← div_div]
          have hfac : 0 < 1 + 2 / (3 * ((M + e : ℕ) : ℝ) + 6) := by positivity
          have hstep_e := hA_step (M + e) (Nat.le_add_right M e)
          rw [show 3 * (((M + e : ℕ) : ℝ) + 2) = 3 * ((M + e : ℕ) : ℝ) + 6 by ring] at hstep_e
          exact hstep_e.trans (div_le_div_of_nonneg_right ih hfac.le)
      have hden_pos : 0 < 1 + ∑ j ∈ Finset.range d, 2 / (3 * ((M + j : ℕ) : ℝ) + 6) := by
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range d) ↦
          show 0 ≤ 2 / (3 * ((M + j : ℕ) : ℝ) + 6) by positivity]
      exact (hrec d).trans (div_le_div_of_nonneg_left (abs_nonneg _) hden_pos (hprod_ge d))
    have hA_tend : Tendsto A atTop (𝓝 0) := (tendsto_add_atTop_iff_nat M).mp <| by
      simpa only [Nat.add_comm M] using squeeze_zero (fun _ ↦ abs_nonneg _) hA_bound
        (tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop hsum_atTop))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs, A] using hA_tend)

/-! ### 3. Case 2: Double Root (`qTilde = 1`, Coffman's Theorem) -/

/-- **Coffman double-root minimal-solution criterion (`qTilde = 1`)**: assuming `1 ≤ n₀`,
`∀ n ≥ n₀, p (n - 1) ≠ 0 ∧ p n ≠ 0`, `∀ n, q n ≠ 0`, and `∑ n * |aimNormDev p q 1 n| < ∞`,
backward extension yields a global minimal solution `ψ` and a dominant solution `u` satisfying
`ψ n / aimNormGauge p n₀ n → 1`, `u n / (n * aimNormGauge p n₀ n) → 1`, `ψ n / u n → 0`, and
Pincherle convergence whenever `ψ 0 ≠ 0`. -/
theorem case_2_coffman {p q : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (hq : ∀ n : ℕ, q n ≠ 0)
    (hsum : Summable fun n : ℕ ↦ (n : ℝ) * |aimNormDev p q 1 n|) :
    ∃ (N : ℕ) (ψ u : ℕ → ℝ),
      IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ IsMinimalSol p q ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / aimNormGauge p n₀ n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) * aimNormGauge p n₀ n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ψ n / u n) atTop (𝓝 0) ∧
      (ψ 0 ≠ 0 → Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  let e : ℕ → ℝ := fun k ↦ aimNormDev p q 1 (n₀ + k)
  have he_sum : Summable fun k : ℕ ↦ (k : ℝ) * |e k| := by
    have hshift : Summable fun k : ℕ ↦ ((n₀ + k : ℕ) : ℝ) * |aimNormDev p q 1 (n₀ + k)| := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff n₀).mpr hsum
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left k n₀))
        (abs_nonneg _)) hshift
  obtain ⟨N', ψ', u', hψ'_sol, hu'_sol, hψ'_nz, hu'_nz, hψ'_lim, hu'_lim, hdiv', _⟩ :=
    exists_coffman_tail (K := ℝ) he_sum
  have hβ_eq : (fun k ↦ -(1 + e k)) = fun k ↦ -aimNormParam p q (n₀ + k) := funext fun k ↦ by
    dsimp only [e]; rw [aimNormDev_def]; ring
  obtain ⟨hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, hψ_eq, hu_eq, hdiv, hpinch⟩ :=
    gaugeLiftPair hn₀ hp hq (hβ_eq ▸ hψ'_sol) (hβ_eq ▸ hu'_sol) hψ'_nz hu'_nz hdiv'
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  have hsub_shift : Tendsto (fun n : ℕ ↦ n - n₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨n₀ + m, fun n hn ↦ by omega⟩
  let N := n₀ + N'
  refine ⟨N, _, _, hψ_sol, hu_sol, hψ_min, hψ_nz, hu_nz, ?_, ?_, hdiv, hpinch⟩
  · refine (hψ'_lim.comp hsub_shift).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [Function.comp_apply]; rw [hψ_eq n hn, mul_div_cancel_left₀ _ (hG n)]
  · have hcast_rat : Tendsto (fun n : ℕ ↦ ((n - n₀ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (n₀ : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ((eventually_ge_atTop (max n₀ 1)).mono fun n hn ↦ ?_)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub (le_trans (le_max_left _ _) hn), sub_div, div_self hn0]
    have hprod : Tendsto (fun n : ℕ ↦
        (u' (n - n₀) / ((n - n₀ : ℕ) : ℝ)) * (((n - n₀ : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, one_mul] using (hu'_lim.comp hsub_shift).mul hcast_rat
    refine hprod.congr' ((eventually_ge_atTop (max N (n₀ + 1))).mono fun n hn ↦ ?_)
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    dsimp only; rw [hu_eq n hnN]
    field_simp [hG n, Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : n - n₀ ≠ 0)]

/-- **Pointwise AIM ODE Coffman double-root criterion (`qTilde = 1`)**: under smooth `lam₀, s₀` on
an open set `I` with nonvanishing `aimQ` on `I`, at every `x ∈ ℐ ⊆ I` where `aimP` never vanishes
from `n₀ - 1` and `∑ n * |aimNormDev ... 1 n| < ∞`, there exist a minimal solution `ψ` and
dominant `u` with Coffman asymptotics and AIM ratio convergence whenever `ψ 0 ≠ 0`. -/
theorem case_2_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, n₀ ≤ n → aimP lam₀ s₀ (n - 1) x ≠ 0 ∧ aimP lam₀ s₀ n x ≠ 0)
    (hsum : ∀ x ∈ ℐ, Summable fun n : ℕ ↦
      (n : ℝ) * |aimNormDev (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) 1 n|) :
    ∀ x ∈ ℐ, ∃ (N : ℕ) (ψ u : ℕ → ℝ),
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) u ∧
      IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ ∧
      (∀ n : ℕ, N ≤ n → ψ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ n / aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) * aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n))
        atTop (𝓝 1) ∧
      (ψ 0 ≠ 0 → (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n : ℕ ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ 1 / ψ 0)))) := by
  intro x hx; have hxI : x ∈ I := hℐ hx
  obtain ⟨N, ψ, u, hψ, hu, hmin, hψnz, hunz, hψa, hua, _, _⟩ :=
    case_2_coffman hn₀ (hp x hx) (fun k ↦ hq_ne k x hxI) (hsum x hx)
  exact ⟨N, ψ, u, hψ, hu, hmin, hψnz, hunz, hψa, hua,
    fun hψ0 ↦ aim_pincherle_of_minimal hI hlam hs hq_ne hxI hmin hψ0⟩

/-! ### 4. Case 3: Bounded-Variation Oscillatory Regime (`qTilde > 1`) -/

private lemma shiftedBVParams {p q : ℕ → ℝ} {n₀ : ℕ} {qTilde : ℝ}
    (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0) (hq : ∀ n : ℕ, q n ≠ 0)
    (hlim : Tendsto (aimNormParam p q) atTop (𝓝 qTilde))
    (hvar : Summable fun n : ℕ ↦ |aimNormDev p q qTilde (n + 1) - aimNormDev p q qTilde n|) :
    let c := fun k : ℕ ↦ aimNormParam p q (n₀ + k)
    Tendsto c atTop (𝓝 qTilde) ∧ Summable (fun k : ℕ ↦ |c (k + 1) - c k|) ∧
      (∀ k : ℕ, c k ≠ 0) := by
  intro c
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · simpa only [Function.comp_def, Nat.add_comm] using hlim.comp (tendsto_add_atTop_nat n₀)
  · have hsh : Summable fun k : ℕ ↦
        |aimNormDev p q qTilde (n₀ + k + 1) - aimNormDev p q qTilde (n₀ + k)| := by
      simpa only [Nat.add_comm, Nat.add_assoc] using (summable_nat_add_iff n₀).mpr hvar
    exact hsh.congr fun k ↦ by
      dsimp only [c]; rw [aimNormDev_def, aimNormDev_def, show n₀ + (k + 1) = n₀ + k + 1 by omega]
      ring_nf
  · obtain ⟨hp1, hp2⟩ := hp (n₀ + k) (Nat.le_add_right n₀ k)
    dsimp only [c]; rw [aimNormParam_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hq (n₀ + k))) (mul_ne_zero hp1 hp2)

private lemma bvRootPos_eq_polar {c : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ c m) :
    DifferenceEquation.bvRootPos c m = (Real.sqrt (c m) : ℂ) *
      Complex.exp ((Real.arctan (Real.sqrt (c m - 1)) : ℂ) * Complex.I) := by
  have hs_pos : 0 < Real.sqrt (c m) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  have h1sq : 1 + Real.sqrt (c m - 1) ^ 2 = c m := by rw [Real.sq_sqrt (sub_nonneg.mpr hm)]; ring
  have hcos : Real.sqrt (c m) * Real.cos (Real.arctan (Real.sqrt (c m - 1))) = 1 := by
    rw [Real.cos_arctan, h1sq]; field_simp [hs_pos.ne']
  have hsin : Real.sqrt (c m) * Real.sin (Real.arctan (Real.sqrt (c m - 1))) =
      Real.sqrt (c m - 1) := by rw [Real.sin_arctan, h1sq]; field_simp [hs_pos.ne']
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [DifferenceEquation.bvRootPos_def, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    exact hcos.symm
  · simp only [DifferenceEquation.bvRootPos_def, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_one]
    exact hsin.symm

private lemma prod_bvRootPos_eq_polar {c : ℕ → ℝ} {N k : ℕ} (hc : ∀ m ∈ Finset.Ico N k, 1 ≤ c m) :
    ∏ m ∈ Finset.Ico N k, DifferenceEquation.bvRootPos c m =
      ((∏ m ∈ Finset.Ico N k, Real.sqrt (c m) : ℝ) : ℂ) *
        Complex.exp (((∑ m ∈ Finset.Ico N k, Real.arctan (Real.sqrt (c m - 1)) : ℝ) : ℂ) *
          Complex.I) := by
  have h1 : ∏ m ∈ Finset.Ico N k, DifferenceEquation.bvRootPos c m =
      ∏ m ∈ Finset.Ico N k, ((Real.sqrt (c m) : ℂ) *
        Complex.exp ((Real.arctan (Real.sqrt (c m - 1)) : ℂ) * Complex.I)) :=
    Finset.prod_congr rfl fun m hm ↦ bvRootPos_eq_polar (hc m hm)
  rw [h1, Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum, Complex.ofReal_sum,
    Finset.sum_mul]

private lemma isOrderTwoSol_eq_zero_of_tail_zero {p q ψ : ℕ → ℝ} {n₀ : ℕ}
    (hψ : IsOrderTwoSol p q ψ) (hq : ∀ n : ℕ, q n ≠ 0)
    (htail : ∀ k : ℕ, ψ (n₀ + k) = 0) : ∀ n : ℕ, ψ n = 0 := by
  have hbelow : ∀ d : ℕ, d ≤ n₀ → ψ (n₀ - d) = 0 ∧ ψ (n₀ - d + 1) = 0 := by
    intro d; induction d with
    | zero => intro _; exact ⟨by simpa using htail 0, by simpa using htail 1⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hd)
      have hsub1 : n₀ - (d + 1) + 1 = n₀ - d := by omega
      have hsub2 : n₀ - (d + 1) + 2 = n₀ - d + 1 := by omega
      have hrec := hψ (n₀ - (d + 1))
      rw [hsub2, hsub1, h1, h2, mul_zero, zero_add] at hrec
      exact ⟨(mul_eq_zero.mp hrec.symm).resolve_left (hq _), by rwa [hsub1]⟩
  intro n; rcases le_or_gt n₀ n with hn | hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact htail k
  · have h := (hbelow (n₀ - n) (by omega)).1
    rwa [Nat.sub_sub_self hn.le] at h

/-- **Non-existence of minimal solutions in the bounded-variation oscillatory regime
(`1 < qTilde`)**: when `1 ≤ n₀`, `1 < qTilde`, `∀ n ≥ n₀, p (n - 1) ≠ 0 ∧ p n ≠ 0`,
`∀ n, q n ≠ 0`, `aimNormParam p q → qTilde`, and
`∑ |aimNormDev p q qTilde (n + 1) - aimNormDev p q qTilde n| < ∞`, the recurrence `(p, q)` admits
no minimal solution. -/
theorem case_3_not_exists_minimal {p q : ℕ → ℝ} {n₀ : ℕ} {qTilde : ℝ} (hn₀ : 1 ≤ n₀)
    (hqTilde : 1 < qTilde) (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0)
    (hq : ∀ n : ℕ, q n ≠ 0) (hlim : Tendsto (aimNormParam p q) atTop (𝓝 qTilde))
    (hvar : Summable fun n : ℕ ↦ |aimNormDev p q qTilde (n + 1) - aimNormDev p q qTilde n|) :
    ¬ ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨hc_tend, hc_var, hc_nz⟩ := shiftedBVParams hp hq hlim hvar
  let c : ℕ → ℝ := fun k ↦ aimNormParam p q (n₀ + k)
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  let Y : ℕ → ℝ := fun k ↦ ψ (n₀ + k) / aimNormGauge p n₀ (n₀ + k)
  have hY_sol : IsOrderTwoSol (fun _ ↦ (2 : ℝ)) (fun k ↦ -c k) Y := by
    have hiff := (@aimNormGauge_isOrderTwoSolFrom_iff p q n₀ hn₀ hp fun n ↦ Y (n - n₀)).mp ?_
    · intro k; simpa only [Y, show n₀ + k + 2 - n₀ = k + 2 by omega,
        show n₀ + k + 1 - n₀ = k + 1 by omega, show n₀ + k - n₀ = k by omega] using
        hiff (n₀ + k) (Nat.le_add_right n₀ k)
    · intro n hn; dsimp only [Y]; rw [show n₀ + (n - n₀) = n by omega,
        show n₀ + (n + 1 - n₀) = n + 1 by omega, show n₀ + (n + 2 - n₀) = n + 2 by omega,
        mul_div_cancel₀ _ (hG n), mul_div_cancel₀ _ (hG (n + 1)), mul_div_cancel₀ _ (hG (n + 2))]
      exact hψ.isOrderTwoSol n
  have hY_ne : ∃ k : ℕ, Y k ≠ 0 := by
    by_contra h0; push Not at h0
    have htail : ∀ k : ℕ, ψ (n₀ + k) = 0 := fun k ↦
      (div_eq_zero_iff.mp (h0 k)).resolve_right (hG _)
    exact hψ.exists_ne_zero.elim fun m hm ↦
      hm (isOrderTwoSol_eq_zero_of_tail_zero hψ.isOrderTwoSol hq htail m)
  have hY_min : IsMinimalSol (fun _ ↦ (2 : ℝ)) (fun k ↦ -c k) Y := by
    refine ⟨hY_sol, hY_ne, fun U hU hUnp ↦ ?_⟩
    let u₀ : ℕ → ℝ := fun n ↦ aimNormGauge p n₀ n * U (n - n₀)
    let u : ℕ → ℝ := extendFromTail p q n₀ u₀
    have hu_sol : IsOrderTwoSol p q u := isOrderTwoSol_extendFromTail (fun k _ ↦ hq k)
      ((@aimNormGauge_isOrderTwoSolFrom_iff p q n₀ hn₀ hp fun n ↦ U (n - n₀)).mpr
        (Nat.add_zero n₀ ▸ isOrderTwoSolFrom_shift_right (d := n₀) (hU.isOrderTwoSolFrom 0)))
    have hu_np : ∀ d : ℝ, ∃ n : ℕ, u n ≠ d * ψ n := fun d ↦ by
      obtain ⟨k, hk⟩ := hUnp d
      refine ⟨n₀ + k, fun heq ↦ hk ?_⟩
      dsimp only [u] at heq
      rw [extendFromTail_eq_of_le p q n₀ u₀ (Nat.le_add_right n₀ k)] at heq
      dsimp only [u₀] at heq; rw [show n₀ + k - n₀ = k by omega] at heq
      have hψeq : ψ (n₀ + k) = aimNormGauge p n₀ (n₀ + k) * Y k := by
        dsimp only [Y]; rw [mul_div_cancel₀ _ (hG _)]
      rw [hψeq] at heq; exact mul_left_cancel₀ (hG _) (by linear_combination heq)
    obtain ⟨hu_ev, hdiv⟩ := hψ.2.2 u hu_sol hu_np
    have hsub_shift : Tendsto (fun k : ℕ ↦ n₀ + k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun k hk ↦ by omega⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hsub_shift.eventually hu_ev] with k hk
      dsimp only [u] at hk; rw [extendFromTail_eq_of_le p q n₀ u₀ (Nat.le_add_right n₀ k)] at hk
      dsimp only [u₀] at hk; rw [show n₀ + k - n₀ = k by omega] at hk
      exact right_ne_zero_of_mul hk
    · refine (hdiv.comp hsub_shift).congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only [u, Y, Function.comp_apply]
      rw [extendFromTail_eq_of_le p q n₀ u₀ (Nat.le_add_right n₀ k)]
      dsimp only [u₀]; rw [show n₀ + k - n₀ = k by omega]; field_simp [hG (n₀ + k)]
  exact DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_real
    hqTilde hc_tend hc_var hc_nz ⟨Y, hY_min⟩

/-- **Bounded-variation oscillatory basis (`1 < qTilde`)**: under `1 ≤ n₀`, `1 < qTilde`,
`∀ n ≥ n₀, p (n - 1) ≠ 0 ∧ p n ≠ 0`, `∀ n, q n ≠ 0`, `aimNormParam p q → qTilde`, and
`∑ |aimNormDev p q qTilde (n + 1) - aimNormDev p q qTilde n| < ∞`, there exist `N`, constants
`0 < C₁ ≤ C₂`, and linearly independent global solutions `(x₁, x₂)` satisfying trigonometric
polar asymptotics with `∏ √(aimNormParam p q k)` and `∑ arctan √(aimNormParam p q k - 1)`,
two-sided quadratic ratio bounds between `C₁` and `C₂` from `N` onward, and non-existence of
minimal solutions for `(p, q)`. -/
theorem case_3_bounded_variation_basis {p q : ℕ → ℝ} {n₀ : ℕ} {qTilde : ℝ} (hn₀ : 1 ≤ n₀)
    (hqTilde : 1 < qTilde) (hp : ∀ n : ℕ, n₀ ≤ n → p (n - 1) ≠ 0 ∧ p n ≠ 0)
    (hq : ∀ n : ℕ, q n ≠ 0) (hlim : Tendsto (aimNormParam p q) atTop (𝓝 qTilde))
    (hvar : Summable fun n : ℕ ↦ |aimNormDev p q qTilde (n + 1) - aimNormDev p q qTilde n|) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℝ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧
      IsOrderTwoSol p q x₁ ∧ IsOrderTwoSol p q x₂ ∧ casoratian x₁ x₂ 0 ≠ 0 ∧
      (∀ n : ℕ, N ≤ n → 1 < aimNormParam p q n) ∧
      Tendsto (fun n : ℕ ↦
        x₁ n / (aimNormGauge p n₀ n * ∏ k ∈ Finset.Ico N n, Real.sqrt (aimNormParam p q k)) -
          Real.cos (∑ k ∈ Finset.Ico N n, Real.arctan (Real.sqrt (aimNormParam p q k - 1))))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        x₂ n / (aimNormGauge p n₀ n * ∏ k ∈ Finset.Ico N n, Real.sqrt (aimNormParam p q k)) -
          Real.sin (∑ k ∈ Finset.Ico N n, Real.arctan (Real.sqrt (aimNormParam p q k - 1))))
        atTop (𝓝 0) ∧
      (∀ n : ℕ, N ≤ n →
        C₁ ≤ (x₁ n ^ 2 + x₂ n ^ 2) /
          (aimNormGauge p n₀ n ^ 2 * ∏ k ∈ Finset.Ico N n, aimNormParam p q k) ∧
        (x₁ n ^ 2 + x₂ n ^ 2) /
          (aimNormGauge p n₀ n ^ 2 * ∏ k ∈ Finset.Ico N n, aimNormParam p q k) ≤ C₂) ∧
      (¬ ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ) := by
  obtain ⟨hc_tend, hc_var, hc_nz⟩ := shiftedBVParams hp hq hlim hvar
  let c : ℕ → ℝ := fun k ↦ aimNormParam p q (n₀ + k)
  obtain ⟨N', yPos, yNeg, hyPos, _, hstar, hW, hyPos_asymp, _⟩ :=
    DifferenceEquation.exists_boundedVariation_asymptotic_global hqTilde hc_tend hc_var hc_nz
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hc_tend.eventually (lt_mem_nhds hqTilde))
  have hnorm_raw : Tendsto (fun k : ℕ ↦
      ‖yPos k / ∏ m ∈ Finset.Ico N' k, DifferenceEquation.bvRootPos c m‖ ^ 2) atTop (𝓝 1) := by
    simpa only [norm_one, one_pow] using (hyPos_asymp.norm).pow 2
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hnorm_raw.eventually (Icc_mem_nhds
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)))
  let N₂ : ℕ := max N' (max M₁ M₂)
  let z₀ : ℂ := ∏ m ∈ Finset.Ico N' N₂, DifferenceEquation.bvRootPos c m
  have hz₀ : z₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦
    DifferenceEquation.bvRootPos_ne_zero c m
  let y : ℕ → ℂ := fun k ↦ yPos k / z₀
  have hy_sol : IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun k ↦ -(c k : ℂ)) y := fun k ↦ by
    simp only [y, div_eq_mul_inv]; linear_combination (hyPos k) * z₀⁻¹
  have hy_rat_eq : ∀ k : ℕ, N₂ ≤ k →
      y k / ∏ m ∈ Finset.Ico N₂ k, DifferenceEquation.bvRootPos c m =
        yPos k / ∏ m ∈ Finset.Ico N' k, DifferenceEquation.bvRootPos c m := fun k hk ↦ by
    have hsplit : ∏ m ∈ Finset.Ico N' k, DifferenceEquation.bvRootPos c m =
        z₀ * ∏ m ∈ Finset.Ico N₂ k, DifferenceEquation.bvRootPos c m :=
      (Finset.prod_Ico_consecutive _ (le_max_left N' _) hk).symm
    dsimp only [y]; rw [hsplit, div_div, mul_comm z₀]
  have hy_asymp : Tendsto (fun k ↦ y k / ∏ m ∈ Finset.Ico N₂ k, DifferenceEquation.bvRootPos c m)
      atTop (𝓝 1) :=
    hyPos_asymp.congr' ((eventually_ge_atTop N₂).mono fun k hk ↦ (hy_rat_eq k hk).symm)
  let Y₁ : ℕ → ℝ := fun k ↦ (y k).re; let Y₂ : ℕ → ℝ := fun k ↦ (y k).im
  have hY₁_sol : IsOrderTwoSol (fun _ ↦ (2 : ℝ)) (fun k ↦ -c k) Y₁ := fun k ↦ by
    simpa only [Y₁, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      neg_zero] using congrArg Complex.re (hy_sol k)
  have hY₂_sol : IsOrderTwoSol (fun _ ↦ (2 : ℝ)) (fun k ↦ -c k) Y₂ := fun k ↦ by
    simpa only [Y₂, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      neg_zero] using congrArg Complex.im (hy_sol k)
  have hW_Y : casoratian Y₁ Y₂ 0 ≠ 0 := fun h0 ↦ by
    have hy_star : casoratian y (fun k ↦ star (y k)) 0 =
        -2 * Complex.I * ((casoratian Y₁ Y₂ 0 : ℝ) : ℂ) := by
      have h1 : ∀ k, y k = (Y₁ k : ℂ) + (Y₂ k : ℂ) * Complex.I := fun k ↦
        (Complex.re_add_im (y k)).symm
      have h2 : ∀ k, star (y k) = (Y₁ k : ℂ) - (Y₂ k : ℂ) * Complex.I := fun k ↦ by
        rw [h1 k, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I]; ring
      rw [casoratian_def, casoratian_def, h2 0, h2 1, h1 0, h1 1]; push_cast; ring
    have hy_pos : casoratian y (fun k ↦ star (y k)) 0 =
        casoratian yPos yNeg 0 / (z₀ * star z₀) := by
      rw [casoratian_def, casoratian_def]; dsimp only [y]; simp only [hstar, star_div₀]
      field_simp [hz₀, star_ne_zero.mpr hz₀]
    rw [h0, Complex.ofReal_zero, mul_zero] at hy_star
    exact hW ((div_eq_zero_iff.mp (hy_pos.symm.trans hy_star)).resolve_right
      (mul_ne_zero hz₀ (star_ne_zero.mpr hz₀)))
  have hG : ∀ n : ℕ, aimNormGauge p n₀ n ≠ 0 := aimNormGauge_ne_zero fun m hm ↦ (hp m hm).1
  let x₁ : ℕ → ℝ := extendFromTail p q n₀ fun n ↦ aimNormGauge p n₀ n * Y₁ (n - n₀)
  let x₂ : ℕ → ℝ := extendFromTail p q n₀ fun n ↦ aimNormGauge p n₀ n * Y₂ (n - n₀)
  have hx₁_sol : IsOrderTwoSol p q x₁ := isOrderTwoSol_extendFromTail (fun k _ ↦ hq k)
    ((@aimNormGauge_isOrderTwoSolFrom_iff p q n₀ hn₀ hp _).mpr
      (Nat.add_zero n₀ ▸ isOrderTwoSolFrom_shift_right (d := n₀) (hY₁_sol.isOrderTwoSolFrom 0)))
  have hx₂_sol : IsOrderTwoSol p q x₂ := isOrderTwoSol_extendFromTail (fun k _ ↦ hq k)
    ((@aimNormGauge_isOrderTwoSolFrom_iff p q n₀ hn₀ hp _).mpr
      (Nat.add_zero n₀ ▸ isOrderTwoSolFrom_shift_right (d := n₀) (hY₂_sol.isOrderTwoSolFrom 0)))
  have hx₁_eq : ∀ n : ℕ, n₀ ≤ n → x₁ n = aimNormGauge p n₀ n * Y₁ (n - n₀) := fun n hn ↦
    extendFromTail_eq_of_le p q n₀ _ hn
  have hx₂_eq : ∀ n : ℕ, n₀ ≤ n → x₂ n = aimNormGauge p n₀ n * Y₂ (n - n₀) := fun n hn ↦
    extendFromTail_eq_of_le p q n₀ _ hn
  have hW_x : casoratian x₁ x₂ 0 ≠ 0 := fun h0 ↦ by
    have hprod := casoratian_eq_prod_of_isOrderTwoSol hx₁_sol hx₂_sol n₀
    rw [h0, mul_zero, casoratian_def, hx₁_eq n₀ le_rfl, hx₁_eq (n₀ + 1) (Nat.le_succ n₀),
      hx₂_eq n₀ le_rfl, hx₂_eq (n₀ + 1) (Nat.le_succ n₀), Nat.sub_self, Nat.add_sub_cancel_left]
      at hprod
    have hfac : aimNormGauge p n₀ n₀ * aimNormGauge p n₀ (n₀ + 1) * casoratian Y₁ Y₂ 0 = 0 := by
      rw [casoratian_def, zero_add]; linear_combination hprod
    exact (mul_eq_zero.mp hfac).elim (mul_ne_zero (hG n₀) (hG (n₀ + 1))) hW_Y
  let N : ℕ := n₀ + N₂
  have hc_gt1 : ∀ n : ℕ, N ≤ n → 1 < aimNormParam p q n := fun n hn ↦ by
    simpa only [c, show n₀ + (n - n₀) = n by omega] using hM₁ (n - n₀)
      (le_trans (le_max_left M₁ M₂) (le_trans (le_max_right N' _) (by omega)))
  have hsub_shift : Tendsto (fun n : ℕ ↦ n - n₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨n₀ + m, fun n hn ↦ by omega⟩
  have hexp_diff : Tendsto (fun k : ℕ ↦
      y k / ((∏ m ∈ Finset.Ico N₂ k, Real.sqrt (c m) : ℝ) : ℂ) -
        Complex.exp (((∑ m ∈ Finset.Ico N₂ k, Real.arctan (Real.sqrt (c m - 1)) : ℝ) : ℂ) *
          Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm1 : Tendsto (fun k : ℕ ↦
        ‖(y k / ∏ m ∈ Finset.Ico N₂ k, DifferenceEquation.bvRootPos c m) - 1‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa only [sub_self] using hy_asymp.sub_const 1)
    refine hnorm1.congr' ((eventually_ge_atTop N₂).mono fun k hk ↦ ?_)
    have hP_pos : ∀ m ∈ Finset.Ico N₂ k, 1 ≤ c m := fun m hm ↦
      (hM₁ m (le_trans (le_max_left M₁ M₂) (le_trans (le_max_right N' _)
        (Finset.mem_Ico.mp hm).1))).le
    have hprod_ne : (∏ m ∈ Finset.Ico N₂ k, Real.sqrt (c m) : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
        (hP_pos m hm))).ne'
    have h_eq : y k / ((∏ m ∈ Finset.Ico N₂ k, Real.sqrt (c m) : ℝ) : ℂ) -
        Complex.exp (((∑ m ∈ Finset.Ico N₂ k, Real.arctan (Real.sqrt (c m - 1)) : ℝ) : ℂ) *
          Complex.I) = ((y k / ∏ m ∈ Finset.Ico N₂ k, DifferenceEquation.bvRootPos c m) - 1) *
          Complex.exp (((∑ m ∈ Finset.Ico N₂ k, Real.arctan (Real.sqrt (c m - 1)) : ℝ) : ℂ) *
            Complex.I) := by
      rw [prod_bvRootPos_eq_polar hP_pos]
      field_simp [Complex.ofReal_ne_zero.mpr hprod_ne, Complex.exp_ne_zero _]
    dsimp only; rw [h_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hP_eq : ∀ n : ℕ, ∏ m ∈ Finset.Ico N₂ (n - n₀), Real.sqrt (c m) =
      ∏ k ∈ Finset.Ico N n, Real.sqrt (aimNormParam p q k) := fun n ↦ by
    simpa only [c] using prod_Ico_shift_add (fun k ↦ Real.sqrt (aimNormParam p q k)) n₀ N₂ n
  have hS_eq : ∀ n : ℕ, ∑ m ∈ Finset.Ico N₂ (n - n₀), Real.arctan (Real.sqrt (c m - 1)) =
      ∑ k ∈ Finset.Ico N n, Real.arctan (Real.sqrt (aimNormParam p q k - 1)) := fun n ↦
    Finset.sum_bij (fun m _ ↦ n₀ + m)
      (fun m hm ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hm; omega,
        by have := Finset.mem_Ico.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - n₀, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
        by have := Finset.mem_Ico.mp hk; omega⟩, by have := Finset.mem_Ico.mp hk; omega⟩)
      fun _ _ ↦ rfl
  refine ⟨N, x₁, x₂, 1 / 2, 3 / 2, by norm_num, by norm_num, hx₁_sol, hx₂_sol, hW_x, hc_gt1,
    ?_, ?_, ?_, case_3_not_exists_minimal hn₀ hqTilde hp hq hlim hvar⟩
  · have hre := (Complex.continuous_re.tendsto 0).comp (hexp_diff.comp hsub_shift)
    rw [Complex.zero_re] at hre
    refine hre.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hx₁_eq n (le_trans (Nat.le_add_right n₀ N₂) hn), mul_div_mul_left _ _ (hG n),
      ← hP_eq n, ← hS_eq n, Complex.sub_re, Complex.div_ofReal_re, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · have him := (Complex.continuous_im.tendsto 0).comp (hexp_diff.comp hsub_shift)
    rw [Complex.zero_im] at him
    refine him.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hx₂_eq n (le_trans (Nat.le_add_right n₀ N₂) hn), mul_div_mul_left _ _ (hG n),
      ← hP_eq n, ← hS_eq n, Complex.sub_im, Complex.div_ofReal_im, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · intro n hn
    have hnn₀ : n₀ ≤ n := le_trans (Nat.le_add_right n₀ N₂) hn
    have hkN₂ : N₂ ≤ n - n₀ := by omega
    have hP_pos : ∀ m ∈ Finset.Ico N₂ (n - n₀), 1 ≤ c m := fun m hm ↦
      (hM₁ m (le_trans (le_max_left M₁ M₂) (le_trans (le_max_right N' _)
        (Finset.mem_Ico.mp hm).1))).le
    have hnorm_prod : ‖∏ m ∈ Finset.Ico N₂ (n - n₀), DifferenceEquation.bvRootPos c m‖ ^ 2 =
        ∏ m ∈ Finset.Ico N₂ (n - n₀), c m := by
      rw [prod_bvRootPos_eq_polar hP_pos, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
        ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun m hm ↦ Real.sq_sqrt (le_trans zero_le_one (hP_pos m hm))
    have hnorm_y : Y₁ (n - n₀) ^ 2 + Y₂ (n - n₀) ^ 2 = ‖y (n - n₀)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [Y₁, Y₂]; ring
    have hrat_eq : (x₁ n ^ 2 + x₂ n ^ 2) /
          (aimNormGauge p n₀ n ^ 2 * ∏ k ∈ Finset.Ico N n, aimNormParam p q k) =
        ‖yPos (n - n₀) / ∏ m ∈ Finset.Ico N' (n - n₀), DifferenceEquation.bvRootPos c m‖ ^ 2 := by
      rw [hx₁_eq n hnn₀, hx₂_eq n hnn₀,
        show (aimNormGauge p n₀ n * Y₁ (n - n₀)) ^ 2 + (aimNormGauge p n₀ n * Y₂ (n - n₀)) ^ 2 =
          aimNormGauge p n₀ n ^ 2 * (Y₁ (n - n₀) ^ 2 + Y₂ (n - n₀) ^ 2) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 (hG n)), hnorm_y,
        ← show ∏ m ∈ Finset.Ico N₂ (n - n₀), c m = ∏ k ∈ Finset.Ico N n, aimNormParam p q k from
          by simpa only [c] using prod_Ico_shift_add (aimNormParam p q) n₀ N₂ n,
        ← hnorm_prod, ← div_pow, ← norm_div, hy_rat_eq (n - n₀) hkN₂]
    exact hrat_eq ▸ hM₂ (n - n₀)
      (le_trans (le_max_right M₁ M₂) (le_trans (le_max_right N' _) hkN₂))

/-- **Pointwise AIM ODE bounded-variation oscillatory criterion (`1 < qTilde x`)**: for `C^∞`
`lam₀, s₀` on open `I` with nonvanishing `aimQ`, `aimP, aimQ` stay `C^∞` on `I`; on `ℐ ⊆ I` where
`1 < qTilde x`, `aimP ≠ 0` from `n₀ - 1`, `aimNormParam → qTilde x`, and `∑ |Δ aimNormDev| < ∞`,
there exists an oscillatory basis `(x₁, x₂)` with no minimal solution, and `aimS / aimLambda`
diverges whenever `aimLambda` is eventually nonzero. -/
theorem case_3_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {qTilde : ℝ → ℝ}
    (hqTilde : ∀ x ∈ ℐ, 1 < qTilde x)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, n₀ ≤ n → aimP lam₀ s₀ (n - 1) x ≠ 0 ∧ aimP lam₀ s₀ n x ≠ 0)
    (hlim : ∀ x ∈ ℐ, Tendsto (aimNormParam (fun k ↦ aimP lam₀ s₀ k x)
      (fun k ↦ aimQ lam₀ s₀ k x)) atTop (𝓝 (qTilde x)))
    (hvar : ∀ x ∈ ℐ, Summable fun n : ℕ ↦ |aimNormDev (fun k ↦ aimP lam₀ s₀ k x)
      (fun k ↦ aimQ lam₀ s₀ k x) (qTilde x) (n + 1) -
      aimNormDev (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (qTilde x) n|) :
    (∀ n : ℕ, ContDiffOn ℝ ∞ (aimP lam₀ s₀ n) I ∧ ContDiffOn ℝ ∞ (aimQ lam₀ s₀ n) I) ∧
      ∀ x ∈ ℐ, ∃ (N : ℕ) (x₁ x₂ : ℕ → ℝ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧
        IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) x₁ ∧
        IsOrderTwoSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) x₂ ∧
        casoratian x₁ x₂ 0 ≠ 0 ∧ (∀ n : ℕ, N ≤ n →
          1 < aimNormParam (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n) ∧
        Tendsto (fun n : ℕ ↦ x₁ n / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n *
            ∏ k ∈ Finset.Ico N n, Real.sqrt (aimNormParam (fun k ↦ aimP lam₀ s₀ k x)
              (fun k ↦ aimQ lam₀ s₀ k x) k)) - Real.cos (∑ k ∈ Finset.Ico N n,
            Real.arctan (Real.sqrt (aimNormParam (fun k ↦ aimP lam₀ s₀ k x)
              (fun k ↦ aimQ lam₀ s₀ k x) k - 1)))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ x₂ n / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x) n₀ n *
            ∏ k ∈ Finset.Ico N n, Real.sqrt (aimNormParam (fun k ↦ aimP lam₀ s₀ k x)
              (fun k ↦ aimQ lam₀ s₀ k x) k)) - Real.sin (∑ k ∈ Finset.Ico N n,
            Real.arctan (Real.sqrt (aimNormParam (fun k ↦ aimP lam₀ s₀ k x)
              (fun k ↦ aimQ lam₀ s₀ k x) k - 1)))) atTop (𝓝 0) ∧
        (∀ n : ℕ, N ≤ n → C₁ ≤ (x₁ n ^ 2 + x₂ n ^ 2) / (aimNormGauge (fun k ↦ aimP lam₀ s₀ k x)
            n₀ n ^ 2 * ∏ k ∈ Finset.Ico N n, aimNormParam (fun k ↦ aimP lam₀ s₀ k x)
            (fun k ↦ aimQ lam₀ s₀ k x) k) ∧ (x₁ n ^ 2 + x₂ n ^ 2) / (aimNormGauge
            (fun k ↦ aimP lam₀ s₀ k x) n₀ n ^ 2 * ∏ k ∈ Finset.Ico N n, aimNormParam
            (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) k) ≤ C₂) ∧
        (¬ ∃ ψ : ℕ → ℝ, IsMinimalSol (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) ψ) ∧
        ((∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) → ¬ ∃ L : ℝ,
          Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 L)) := by
  refine ⟨fun n ↦ ⟨aimP_contDiffOn hI hlam hs n fun k _ ↦ hq_ne k,
      aimQ_contDiffOn hI hlam hs n fun k _ ↦ hq_ne k⟩, fun x hx ↦ ?_⟩
  have hxI : x ∈ I := hℐ hx
  obtain ⟨N, x₁, x₂, C₁, C₂, hC₁, hC₁₂, hx₁, hx₂, hW, hgt, hcos, hsin, hbd, hno⟩ :=
    case_3_bounded_variation_basis hn₀ (hqTilde x hx) (hp x hx) (fun k ↦ hq_ne k x hxI)
      (hlim x hx) (hvar x hx)
  refine ⟨N, x₁, x₂, C₁, C₂, hC₁, hC₁₂, hx₁, hx₂, hW, hgt, hcos, hsin, hbd, hno, ?_⟩
  rintro hden ⟨L, hlim_rat⟩
  exact hno ⟨_, theorem_4_3_converse_pincherle (hden.mono fun n hn ↦ by
      rwa [aimPartDen_eq_aimLambda hI hlam hs n (fun k _ ↦ hq_ne k) hxI])
    (hlim_rat.congr fun n ↦ (aimApprox_eq_aimRatio hI hlam hs n
      (fun k _ ↦ hq_ne k) hxI).symm)⟩

/-- **Smooth AIM ODE counterexample in the oscillatory regime (`1 < qTilde`)**: for `λ₀ ≡ 1` and
`s₀ ≡ -1` (`p_n ≡ 1`, `q_n ≡ -1`), we have `aimNormParam p q n = 4 > 1` and
`aimNormDev p q 4 n = 0` for all `n`, every complex square root `z` of `1 - 4` satisfies
`z.re = 0` and `‖1 + z‖ = ‖1 - z‖`, and `(p, q)` admits no minimal solution. -/
theorem case_3_erratum_aim_ode_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ -1
    let p : ℕ → ℝ := fun n ↦ aimP lam₀ s₀ n 0
    let q : ℕ → ℝ := fun n ↦ aimQ lam₀ s₀ n 0
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ n : ℕ, p n = 1 ∧ q n = -1) ∧
      (∀ n : ℕ, aimNormParam p q n = 4) ∧ (1 : ℝ) < 4 ∧
      (∀ n : ℕ, aimNormDev p q 4 n = 0) ∧
      (∀ z : ℂ, z ^ 2 = ((1 - 4 : ℝ) : ℂ) → z.re = 0 ∧ ‖1 + z‖ = ‖1 - z‖) ∧
      (¬ ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ) := by
  intro lam₀ s₀ p q
  have hpq_fn : ∀ n : ℕ, aimP lam₀ s₀ n = (fun _ ↦ 1) ∧ aimQ lam₀ s₀ n = (fun _ ↦ -1) := by
    intro n; induction n with
    | zero => exact ⟨aimP_zero _ _, aimQ_zero _ _⟩
    | succ n ih => exact ⟨by ext x; simp [ih.1, ih.2], by ext x; simp [ih.1, ih.2]⟩
  have hpq0 : ∀ n : ℕ, p n = 1 ∧ q n = -1 := fun n ↦
    ⟨congrFun (hpq_fn n).1 0, congrFun (hpq_fn n).2 0⟩
  have hparam : ∀ n : ℕ, aimNormParam p q n = 4 := fun n ↦ by
    rw [aimNormParam_def, (hpq0 (n - 1)).1, (hpq0 n).1, (hpq0 n).2]; norm_num
  have hdev : ∀ n : ℕ, aimNormDev p q 4 n = 0 := fun n ↦ by
    rw [aimNormDev_def, hparam n, sub_self]
  refine ⟨contDiffOn_const, contDiffOn_const, hpq0, hparam, by norm_num, hdev, ?_, ?_⟩
  · intro z hz
    have hre : z.re ^ 2 - z.im ^ 2 = -3 := by
      have h := congrArg Complex.re hz
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at h ⊢; linarith
    have him : z.re * z.im = 0 := by
      have h := congrArg Complex.im hz
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at h; linarith
    have hz_re : z.re = 0 := (mul_eq_zero.mp him).elim id fun h ↦ by
      exfalso; rw [h] at hre; nlinarith [sq_nonneg z.re]
    have hsq : ‖1 + z‖ ^ 2 = ‖1 - z‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hz_re]
      ring
    exact ⟨hz_re, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq⟩
  · exact case_3_not_exists_minimal (n₀ := 1) (qTilde := 4) le_rfl (by norm_num)
      (fun n _ ↦ ⟨by rw [(hpq0 _).1]; norm_num, by rw [(hpq0 _).1]; norm_num⟩)
      (fun n ↦ by rw [(hpq0 n).2]; norm_num)
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (4 : ℝ)) atTop (𝓝 4)).congr
        fun n ↦ (hparam n).symm)
      ((summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr
        fun n ↦ by rw [hdev, hdev, sub_self, abs_zero])

/-- **Non-constant bounded-variation oscillatory counterexample (`1 < qTilde`)**: for `p ≡ 1` and
`q n = -1 / 2 - 1 / (n + 4)`, we have `∀ n, p n ≠ 0 ∧ q n ≠ 0`, `q 0 ≠ q 1`,
`aimNormParam p q → 2 > 1`, and `∑ |aimNormDev p q 2 (n + 1) - aimNormDev p q 2 n| < ∞`, yet
`(p, q)` admits no minimal solution. -/
theorem case_3_erratum_nonconst_counterexample :
    let p : ℕ → ℝ := fun _ ↦ 1
    let q : ℕ → ℝ := fun n ↦ -(1 / 2 : ℝ) - 1 / ((n : ℝ) + 4)
    (∀ n : ℕ, p n ≠ 0 ∧ q n ≠ 0) ∧ q 0 ≠ q 1 ∧
      Tendsto (aimNormParam p q) atTop (𝓝 (2 : ℝ)) ∧ (1 : ℝ) < 2 ∧
      Summable (fun n : ℕ ↦ |aimNormDev p q 2 (n + 1) - aimNormDev p q 2 n|) ∧
      (¬ ∃ ψ : ℕ → ℝ, IsMinimalSol p q ψ) := by
  intro p q
  have hp_nz : ∀ n : ℕ, p n ≠ 0 := fun _ ↦ one_ne_zero
  have hq_nz : ∀ n : ℕ, q n ≠ 0 := fun n ↦ by
    dsimp only [q]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
  have hparam : ∀ n : ℕ, aimNormParam p q n = 2 + 4 / ((n : ℝ) + 4) := fun n ↦ by
    rw [aimNormParam_def]; dsimp only [p, q]; ring
  have hlim : Tendsto (aimNormParam p q) atTop (𝓝 (2 : ℝ)) := by
    have h14 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ))).comp
        (tendsto_add_atTop_nat 3) |>.congr fun n ↦ by
          dsimp only [Function.comp_apply]; push_cast; ring
    have h0 : Tendsto (fun n : ℕ ↦ 2 + (4 : ℝ) * (1 / ((n : ℝ) + 4))) atTop (𝓝 2) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (h14.const_mul (4 : ℝ))
    exact h0.congr fun n ↦ by rw [hparam n]; ring
  have hvar : Summable fun n : ℕ ↦ |aimNormDev p q 2 (n + 1) - aimNormDev p q 2 n| := by
    refine summable_of_sum_range_le (c := 1) (fun _ ↦ abs_nonneg _) fun M ↦ ?_
    have hstep : ∀ k : ℕ, |aimNormDev p q 2 (k + 1) - aimNormDev p q 2 k| =
        4 / ((k : ℝ) + 4) - 4 / ((k : ℝ) + 5) := fun k ↦ by
      rw [aimNormDev_def, aimNormDev_def, hparam (k + 1), hparam k]
      rw [show (2 + 4 / (((k + 1 : ℕ) : ℝ) + 4) - 2) - (2 + 4 / ((k : ℝ) + 4) - 2) =
        -(4 / ((k : ℝ) + 4) - 4 / ((k : ℝ) + 5)) by push_cast; ring, abs_neg, abs_of_nonneg]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
    have htel : ∑ k ∈ Finset.range M, (4 / ((k : ℝ) + 4) - 4 / ((k : ℝ) + 5)) =
        1 - 4 / ((M : ℝ) + 4) := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hstep k, htel]
    linarith [show (0 : ℝ) ≤ 4 / ((M : ℝ) + 4) by positivity]
  refine ⟨fun n ↦ ⟨hp_nz n, hq_nz n⟩, by dsimp only [q]; norm_num, hlim, by norm_num, hvar,
    case_3_not_exists_minimal (n₀ := 1) le_rfl (by norm_num)
      (fun _ _ ↦ ⟨one_ne_zero, one_ne_zero⟩) hq_nz hlim hvar⟩

end Papers.arxiv_2303_03262
