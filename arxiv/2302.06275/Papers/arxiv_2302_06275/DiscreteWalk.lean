module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.SojournGrid

/-!
# Discrete Heterogeneous Sojourn-Time Random Walk

Discrete Markovian evolution, initial cell averages, difference quotients, and uniform
estimates for Sections 2–3 of Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee,
*Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Markov transition operator**: `markovStep`, `markovStep_add`, `markovStep_sub`,
  `markovStep_smul`, `markovStep_nonneg`, `summable_markovStep`, `tsum_markovStep`,
  `abs_markovStep_le`, `tsum_abs_markovStep_le`.
- **Initial cell averages and discrete evolution**:
  `discreteInitProb`, `discreteTildeP`, `discreteInitW`, `discreteInitV`, `discreteW`,
  `discreteInitW_eq_discreteInitProb_div`, `discreteW_eq_discreteTildeP_div`,
  `tsum_discreteInitProb_eq`, `summable_discreteInitW_of_integrable`,
  `two_mul_eps_mul_tsum_discreteW_eq`.
- **Difference quotients and discrete PDE identities**:
  `diffQuotL`, `diffQuotQ`, `diffQuotQ_eq`, `discreteW_sub_prev`,
  `discreteW_sub_div_sq_eq_diffQuotQ`, `diffQuotL_succ`, `diffQuotQ_succ`, `diffQuotQ_succ_eq`.
- **Uniform estimates (`Lemma \ref{uniform_est}`)**:
  `tsum_discreteW_eq_init`, `abs_discreteW_le`, `abs_discreteW_le_sSup`, `abs_diffQuotL_le`,
  `abs_diffQuotL_le_sSup`, `abs_diffQuotQ_le`, `abs_diffQuotQ_le_sSup`.

## Source correspondence

- `SojournTime_arxiv.tex` (Sections 2–3).
- `\eqref{initial}`, `\eqref{RW3}`, `\eqref{RW4}`: `discreteInitProb`, `discreteTildeP`,
  `discreteInitW`, `discreteInitV`, `discreteW`, `discreteInitW_eq_discreteInitProb_div`.
- `\eqref{Qjl}`, `\eqref{wjl}`, `\eqref{RW1w}`, `\eqref{eq:L}`, `\eqref{eq:Q}`:
  `diffQuotL`, `diffQuotQ`, `diffQuotQ_eq`, `discreteW_sub_prev`,
  `discreteW_sub_div_sq_eq_diffQuotQ`, `diffQuotL_succ`, `diffQuotQ_succ`.
- `Lemma \ref{uniform_est}`: `tsum_discreteW_eq_init`, `abs_discreteW_le_sSup`,
  `abs_diffQuotL_le_sSup`, `abs_diffQuotQ_le_sSup`.

## Formalization Notes

- In `Lemma \ref{uniform_est}`(1), `\eqref{RW4}` preserves `∑_j w_ℓ^j` directly; multiplying by
  `2 * ε` yields `∫ τ w_0`, whereas `\eqref{RW3}` preserves `∑_j \tilde p_ℓ^j = ∫ v_0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2302_06275

/-! ### Markov Step Operator -/

section MarkovStep

/-- One step of the reduced Markovian transition operator on `ℤ → ℝ`, appearing in `\eqref{RW3}`,
`\eqref{RW4}`, and `\eqref{eq:Q}`. -/
def markovStep (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if j < 0 then (1 / 4 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u j + (1 / 4 : ℝ) * u (j + 1)
  else if j = 0 then (1 / 4 : ℝ) * u (-1) + (1 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * u 1
  else (1 / 2 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u (j + 1)

/-- Definitional unfolding lemma for `markovStep`. -/
theorem markovStep_def (u : ℤ → ℝ) (j : ℤ) :
    markovStep u j =
      if j < 0 then (1 / 4 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u j + (1 / 4 : ℝ) * u (j + 1)
      else if j = 0 then (1 / 4 : ℝ) * u (-1) + (1 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * u 1
      else (1 / 2 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u (j + 1) :=
  rfl

@[simp]
theorem markovStep_of_neg (u : ℤ → ℝ) {j : ℤ} (hj : j < 0) :
    markovStep u j = (1 / 4 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u j + (1 / 4 : ℝ) * u (j + 1) := by
  simp [markovStep_def, hj]

@[simp]
theorem markovStep_zero (u : ℤ → ℝ) :
    markovStep u 0 = (1 / 4 : ℝ) * u (-1) + (1 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * u 1 := by
  simp [markovStep_def]

@[simp]
theorem markovStep_of_pos (u : ℤ → ℝ) {j : ℤ} (hj : 0 < j) :
    markovStep u j = (1 / 2 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u (j + 1) := by
  simp [markovStep_def, hj.not_gt, hj.ne']

/-- Additivity of `markovStep`. -/
theorem markovStep_add (u v : ℤ → ℝ) (j : ℤ) :
    markovStep (fun k ↦ u k + v k) j = markovStep u j + markovStep v j := by
  rw [markovStep_def, markovStep_def, markovStep_def]
  split_ifs <;> ring

/-- Difference linearity of `markovStep`. -/
theorem markovStep_sub (u v : ℤ → ℝ) (j : ℤ) :
    markovStep (fun k ↦ u k - v k) j = markovStep u j - markovStep v j := by
  rw [markovStep_def, markovStep_def, markovStep_def]
  split_ifs <;> ring

/-- Scalar homogeneity of `markovStep`. -/
theorem markovStep_smul (c : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    markovStep (fun k ↦ c * u k) j = c * markovStep u j := by
  rw [markovStep_def, markovStep_def]
  split_ifs <;> ring

/-- Nonnegativity preservation of `markovStep`. -/
theorem markovStep_nonneg {u : ℤ → ℝ} (hu : ∀ k, 0 ≤ u k) (j : ℤ) : 0 ≤ markovStep u j := by
  rw [markovStep_def]
  split_ifs <;> nlinarith [hu (j - 1), hu j, hu (j + 1), hu (-1), hu 0, hu 1]

private def wLeft (k : ℤ) : ℝ :=
  if k < 0 then 1 / 4 else 1 / 2

private def wMid (k : ℤ) : ℝ :=
  if k < 0 then 1 / 2 else if k = 0 then 1 / 4 else 0

private def wRight (k : ℤ) : ℝ :=
  if k ≤ 0 then 1 / 4 else 1 / 2

private lemma wLeft_add_wMid_add_wRight (k : ℤ) : wLeft k + wMid k + wRight k = 1 := by
  unfold wLeft wMid wRight
  split_ifs <;> first | omega | norm_num

private lemma wLeft_nonneg (k : ℤ) : 0 ≤ wLeft k := by
  unfold wLeft; split_ifs <;> norm_num

private lemma wMid_nonneg (k : ℤ) : 0 ≤ wMid k := by
  unfold wMid; split_ifs <;> norm_num

private lemma wRight_nonneg (k : ℤ) : 0 ≤ wRight k := by
  unfold wRight; split_ifs <;> norm_num

private lemma wLeft_le_one (k : ℤ) : wLeft k ≤ 1 := by
  unfold wLeft; split_ifs <;> norm_num

private lemma wMid_le_one (k : ℤ) : wMid k ≤ 1 := by
  unfold wMid; split_ifs <;> norm_num

private lemma wRight_le_one (k : ℤ) : wRight k ≤ 1 := by
  unfold wRight; split_ifs <;> norm_num

private lemma markovStep_eq_weighted_decomp (u : ℤ → ℝ) (j : ℤ) :
    markovStep u j =
      wLeft (j - 1) * u (j - 1) + wMid j * u j + wRight (j + 1) * u (j + 1) := by
  rw [markovStep_def]
  unfold wLeft wMid wRight
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hj1 : j - 1 < 0 := by omega
    have hj2 : j + 1 ≤ 0 := by omega
    simp only [hj, hj1, hj2, ↓reduceIte]
  · norm_num
  · have hj1 : ¬j - 1 < 0 := by omega
    have hj2 : ¬j + 1 ≤ 0 := by omega
    simp only [hj.not_gt, hj.ne', hj1, hj2, ↓reduceIte]
    ring

private lemma summable_of_le_one_mul_abs {c : ℤ → ℝ} (hc0 : ∀ k, 0 ≤ c k)
    (hc1 : ∀ k, c k ≤ 1) {u : ℤ → ℝ} (hu : Summable u) :
    Summable (fun k ↦ c k * u k) := by
  refine Summable.of_norm_bounded hu.abs fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 k)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc1 k)

/-- `markovStep` preserves summability on `ℤ`. -/
theorem summable_markovStep {u : ℤ → ℝ} (hu : Summable u) : Summable (markovStep u) := by
  have hL : Summable (fun j : ℤ ↦ wLeft (j - 1) * u (j - 1)) :=
    (Equiv.summable_iff (Equiv.subRight (1 : ℤ))).mpr
      (summable_of_le_one_mul_abs wLeft_nonneg wLeft_le_one hu)
  have hM : Summable (fun j : ℤ ↦ wMid j * u j) :=
    summable_of_le_one_mul_abs wMid_nonneg wMid_le_one hu
  have hR : Summable (fun j : ℤ ↦ wRight (j + 1) * u (j + 1)) :=
    (Equiv.summable_iff (Equiv.addRight (1 : ℤ))).mpr
      (summable_of_le_one_mul_abs wRight_nonneg wRight_le_one hu)
  have hmk : markovStep u = fun j ↦
      wLeft (j - 1) * u (j - 1) + wMid j * u j + wRight (j + 1) * u (j + 1) :=
    funext (markovStep_eq_weighted_decomp u)
  rw [hmk]
  exact (hL.add hM).add hR

/-- `markovStep` preserves total sums on `ℤ`. -/
theorem tsum_markovStep {u : ℤ → ℝ} (hu : Summable u) : ∑' j, markovStep u j = ∑' j, u j := by
  have hsL : Summable (fun k : ℤ ↦ wLeft k * u k) :=
    summable_of_le_one_mul_abs wLeft_nonneg wLeft_le_one hu
  have hsM : Summable (fun k : ℤ ↦ wMid k * u k) :=
    summable_of_le_one_mul_abs wMid_nonneg wMid_le_one hu
  have hsR : Summable (fun k : ℤ ↦ wRight k * u k) :=
    summable_of_le_one_mul_abs wRight_nonneg wRight_le_one hu
  have hL : Summable (fun j : ℤ ↦ wLeft (j - 1) * u (j - 1)) :=
    (Equiv.summable_iff (Equiv.subRight (1 : ℤ))).mpr hsL
  have hR : Summable (fun j : ℤ ↦ wRight (j + 1) * u (j + 1)) :=
    (Equiv.summable_iff (Equiv.addRight (1 : ℤ))).mpr hsR
  have hmk : markovStep u = fun j ↦
      wLeft (j - 1) * u (j - 1) + wMid j * u j + wRight (j + 1) * u (j + 1) :=
    funext (markovStep_eq_weighted_decomp u)
  rw [hmk, (hL.add hsM).tsum_add hR, hL.tsum_add hsM]
  have eL : (∑' j : ℤ, wLeft (j - 1) * u (j - 1)) = ∑' k : ℤ, wLeft k * u k :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ wLeft k * u k)
  have eR : (∑' j : ℤ, wRight (j + 1) * u (j + 1)) = ∑' k : ℤ, wRight k * u k :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun k ↦ wRight k * u k)
  rw [eL, eR, ← hsL.tsum_add hsM, ← (hsL.add hsM).tsum_add hsR]
  refine tsum_congr fun k ↦ ?_
  calc
    wLeft k * u k + wMid k * u k + wRight k * u k
      = (wLeft k + wMid k + wRight k) * u k := by ring
    _ = 1 * u k := by rw [wLeft_add_wMid_add_wRight]
    _ = u k := one_mul _

/-- Pointwise absolute value contraction for `markovStep`. -/
theorem abs_markovStep_le_markovStep_abs (u : ℤ → ℝ) (j : ℤ) :
    |markovStep u j| ≤ markovStep (fun k ↦ |u k|) j := by
  rw [markovStep_def, markovStep_def]
  split_ifs
  · calc
      |(1 / 4 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u j + (1 / 4 : ℝ) * u (j + 1)|
        ≤ |(1 / 4 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u j| + |(1 / 4 : ℝ) * u (j + 1)| :=
          abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * u (j - 1)| + |(1 / 2 : ℝ) * u j| + |(1 / 4 : ℝ) * u (j + 1)| := by
          gcongr; exact abs_add_le _ _
      _ = (1 / 4 : ℝ) * |u (j - 1)| + (1 / 2 : ℝ) * |u j| + (1 / 4 : ℝ) * |u (j + 1)| := by
          simp [abs_mul]
  · calc
      |(1 / 4 : ℝ) * u (-1) + (1 / 4 : ℝ) * u 0 + (1 / 2 : ℝ) * u 1|
        ≤ |(1 / 4 : ℝ) * u (-1) + (1 / 4 : ℝ) * u 0| + |(1 / 2 : ℝ) * u 1| := abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * u (-1)| + |(1 / 4 : ℝ) * u 0| + |(1 / 2 : ℝ) * u 1| := by
          gcongr; exact abs_add_le _ _
      _ = (1 / 4 : ℝ) * |u (-1)| + (1 / 4 : ℝ) * |u 0| + (1 / 2 : ℝ) * |u 1| := by
          simp [abs_mul]
  · calc
      |(1 / 2 : ℝ) * u (j - 1) + (1 / 2 : ℝ) * u (j + 1)|
        ≤ |(1 / 2 : ℝ) * u (j - 1)| + |(1 / 2 : ℝ) * u (j + 1)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |u (j - 1)| + (1 / 2 : ℝ) * |u (j + 1)| := by simp [abs_mul]

/-- Uniform bound preservation for `markovStep`. -/
theorem abs_markovStep_le {u : ℤ → ℝ} {M : ℝ} (hu : ∀ k, |u k| ≤ M) (j : ℤ) :
    |markovStep u j| ≤ M := by
  refine (abs_markovStep_le_markovStep_abs u j).trans ?_
  rw [markovStep_def]
  split_ifs <;> linarith [hu (j - 1), hu j, hu (j + 1), hu (-1), hu 0, hu 1]

/-- `ℓ¹` contraction for `markovStep`. -/
theorem tsum_abs_markovStep_le {u : ℤ → ℝ} (hu : Summable u) :
    ∑' j, |markovStep u j| ≤ ∑' j, |u j| := by
  have hs : Summable (markovStep (fun k ↦ |u k|)) := summable_markovStep hu.abs
  have hle : ∑' j, |markovStep u j| ≤ ∑' j, markovStep (fun k ↦ |u k|) j :=
    (summable_markovStep hu).abs.tsum_le_tsum (abs_markovStep_le_markovStep_abs u) hs
  exact hle.trans_eq (tsum_markovStep hu.abs)

end MarkovStep

/-! ### Initial Cell Averages and Discrete Recursions -/

section InitialAndRecursions

/-- Initial discrete probability mass `\tilde p_0^j = ∫_{y^j}^{y^{j+1}} v_0(x) dx`. -/
def discreteInitProb (v₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) : ℝ :=
  ∫ x in gridY ε j..gridY ε (j + 1), v₀ x

/-- Definitional unfolding lemma for `discreteInitProb`. -/
theorem discreteInitProb_def (v₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) :
    discreteInitProb v₀ ε j = ∫ x in gridY ε j..gridY ε (j + 1), v₀ x :=
  rfl

/-- Nonnegativity of `discreteInitProb` when `v₀ ≥ 0` and `0 ≤ ε`. -/
theorem discreteInitProb_nonneg {v₀ : ℝ → ℝ} (hv₀ : ∀ x, 0 ≤ v₀ x) {ε : ℝ} (hε : 0 ≤ ε)
    (j : ℤ) : 0 ≤ discreteInitProb v₀ ε j := by
  rw [discreteInitProb_def]
  have hle : gridY ε j ≤ gridY ε (j + 1) := by
    have hsub : 0 ≤ gridY ε (j + 1) - gridY ε j := by
      rw [gridY_succ_sub]; split_ifs <;> linarith
    linarith
  exact intervalIntegral.integral_nonneg hle fun x _ ↦ hv₀ x

/-- `HasSum` identity for `discreteInitProb` over `ℤ`. -/
theorem hasSum_discreteInitProb {v₀ : ℝ → ℝ} (hv₀ : Integrable v₀) {ε : ℝ} (hε : 0 < ε) :
    HasSum (discreteInitProb v₀ ε) (∫ x, v₀ x) :=
  hasSum_integral_gridY hv₀ hε

/-- Summability of `discreteInitProb` when `v₀` is integrable and `0 < ε`. -/
theorem summable_discreteInitProb {v₀ : ℝ → ℝ} (hv₀ : Integrable v₀) {ε : ℝ} (hε : 0 < ε) :
    Summable (discreteInitProb v₀ ε) :=
  (hasSum_discreteInitProb hv₀ hε).summable

/-- Total initial discrete mass `∑' j, \tilde p_0^j = ∫ x, v₀ x`. -/
theorem tsum_discreteInitProb_eq {v₀ : ℝ → ℝ} (hv₀ : Integrable v₀) {ε : ℝ} (hε : 0 < ε) :
    ∑' j : ℤ, discreteInitProb v₀ ε j = ∫ x, v₀ x :=
  (hasSum_discreteInitProb hv₀ hε).tsum_eq

/-- Discrete cell probability `\tilde p_ℓ^j` evolved by `\eqref{RW3}`. -/
def discreteTildeP (v₀ : ℝ → ℝ) (ε : ℝ) : ℕ → ℤ → ℝ
  | 0, j => discreteInitProb v₀ ε j
  | ℓ + 1, j => markovStep (discreteTildeP v₀ ε ℓ) j

@[simp]
theorem discreteTildeP_zero (v₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) :
    discreteTildeP v₀ ε 0 j = discreteInitProb v₀ ε j :=
  rfl

/-- One-step recursion `discreteTildeP v₀ ε (ℓ + 1) j = markovStep (discreteTildeP v₀ ε ℓ) j`. -/
theorem discreteTildeP_succ (v₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    discreteTildeP v₀ ε (ℓ + 1) j = markovStep (discreteTildeP v₀ ε ℓ) j :=
  rfl

/-- Explicit 3-case recurrence `\eqref{RW3}` for `discreteTildeP`. -/
theorem discreteTildeP_succ_eq (v₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    discreteTildeP v₀ ε (ℓ + 1) j =
      if j < 0 then
        (1 / 4 : ℝ) * (discreteTildeP v₀ ε ℓ (j - 1) + 2 * discreteTildeP v₀ ε ℓ j +
          discreteTildeP v₀ ε ℓ (j + 1))
      else if j = 0 then
        (1 / 4 : ℝ) * (discreteTildeP v₀ ε ℓ (-1) + discreteTildeP v₀ ε ℓ 0 +
          2 * discreteTildeP v₀ ε ℓ 1)
      else
        (1 / 4 : ℝ) * (2 * discreteTildeP v₀ ε ℓ (j - 1) + 2 * discreteTildeP v₀ ε ℓ (j + 1)) := by
  rw [discreteTildeP_succ, markovStep_def]
  split_ifs <;> ring

/-- Nonnegativity of `discreteTildeP` for nonnegative initial density. -/
theorem discreteTildeP_nonneg {v₀ : ℝ → ℝ} (hv₀ : ∀ x, 0 ≤ v₀ x) {ε : ℝ} (hε : 0 ≤ ε)
    (ℓ : ℕ) (j : ℤ) : 0 ≤ discreteTildeP v₀ ε ℓ j := by
  induction ℓ generalizing j with
  | zero => exact discreteInitProb_nonneg hv₀ hε j
  | succ ℓ ih => exact markovStep_nonneg ih j

/-- Summability of `discreteTildeP` at every step `ℓ`. -/
theorem summable_discreteTildeP_of_integrable {v₀ : ℝ → ℝ} (hv₀ : Integrable v₀)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) : Summable (discreteTildeP v₀ ε ℓ) := by
  induction ℓ with
  | zero => exact summable_discreteInitProb hv₀ hε
  | succ ℓ ih => exact summable_markovStep ih

/-- Mass conservation `∑' j, \tilde p_ℓ^j = ∫ x, v₀ x` for all `ℓ`. -/
theorem tsum_discreteTildeP_eq {v₀ : ℝ → ℝ} (hv₀ : Integrable v₀) {ε : ℝ} (hε : 0 < ε)
    (ℓ : ℕ) : ∑' j : ℤ, discreteTildeP v₀ ε ℓ j = ∫ x, v₀ x := by
  induction ℓ with
  | zero => exact tsum_discreteInitProb_eq hv₀ hε
  | succ ℓ ih =>
    rw [← ih]
    exact tsum_markovStep (summable_discreteTildeP_of_integrable hv₀ hε ℓ)

/-- Initial discrete density `w_0^j = (y^{j+1} - y^j)⁻¹ * ∫_{y^j}^{y^{j+1}} w_0(x) dx`. -/
def discreteInitW (w₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) : ℝ :=
  (gridY ε (j + 1) - gridY ε j)⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x

/-- Definitional unfolding lemma for `discreteInitW`. -/
theorem discreteInitW_def (w₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) :
    discreteInitW w₀ ε j =
      (gridY ε (j + 1) - gridY ε j)⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x :=
  rfl

/-- Evaluation of `discreteInitW` for `j < 0`. -/
theorem discreteInitW_of_neg (w₀ : ℝ → ℝ) (ε : ℝ) {j : ℤ} (hj : j < 0) :
    discreteInitW w₀ ε j = (2 * ε)⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x := by
  rw [discreteInitW_def, gridY_succ_sub]
  simp [hj]

/-- Evaluation of `discreteInitW` for `0 ≤ j`. -/
theorem discreteInitW_of_nonneg (w₀ : ℝ → ℝ) (ε : ℝ) {j : ℤ} (hj : 0 ≤ j) :
    discreteInitW w₀ ε j = ε⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x := by
  rw [discreteInitW_def, gridY_succ_sub]
  simp [hj.not_gt]

/-- Initial cell-averaged probability density `v_0^j = (y^{j+1} - y^j)⁻¹ * \tilde p_0^j`. -/
def discreteInitV (v₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) : ℝ :=
  (gridY ε (j + 1) - gridY ε j)⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), v₀ x

/-- Definitional unfolding lemma for `discreteInitV`. -/
theorem discreteInitV_def (v₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) :
    discreteInitV v₀ ε j =
      (gridY ε (j + 1) - gridY ε j)⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), v₀ x :=
  rfl

/-- Two-case cell formula for `v_0^j` in terms of `\tilde p_0^j`. -/
theorem discreteInitV_eq_discreteInitProb_div (v₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) :
    discreteInitV v₀ ε j =
      (if j < 0 then (2 * ε)⁻¹ else ε⁻¹) * discreteInitProb v₀ ε j := by
  rw [discreteInitV_def, discreteInitProb_def, gridY_succ_sub]
  split_ifs <;> rfl

/-- Discrete transformed density `w_ℓ^j` evolved by `\eqref{RW4}`. -/
def discreteW (w₀ : ℝ → ℝ) (ε : ℝ) : ℕ → ℤ → ℝ
  | 0, j => discreteInitW w₀ ε j
  | ℓ + 1, j => markovStep (discreteW w₀ ε ℓ) j

@[simp]
theorem discreteW_zero (w₀ : ℝ → ℝ) (ε : ℝ) (j : ℤ) :
    discreteW w₀ ε 0 j = discreteInitW w₀ ε j :=
  rfl

/-- One-step recursion `discreteW w₀ ε (ℓ + 1) j = markovStep (discreteW w₀ ε ℓ) j`. -/
theorem discreteW_succ (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    discreteW w₀ ε (ℓ + 1) j = markovStep (discreteW w₀ ε ℓ) j :=
  rfl

/-- Explicit 3-case recurrence `\eqref{RW4}` for `discreteW`. -/
theorem discreteW_succ_eq (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    discreteW w₀ ε (ℓ + 1) j =
      if j < 0 then
        (1 / 4 : ℝ) * discreteW w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * discreteW w₀ ε ℓ j +
          (1 / 4 : ℝ) * discreteW w₀ ε ℓ (j + 1)
      else if j = 0 then
        (1 / 4 : ℝ) * discreteW w₀ ε ℓ (-1) + (1 / 4 : ℝ) * discreteW w₀ ε ℓ 0 +
          (1 / 2 : ℝ) * discreteW w₀ ε ℓ 1
      else
        (1 / 2 : ℝ) * discreteW w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * discreteW w₀ ε ℓ (j + 1) :=
  rfl

/-- Nonnegativity of `discreteW` for nonnegative initial density `w₀` and `0 ≤ ε`. -/
theorem discreteW_nonneg {w₀ : ℝ → ℝ} (hw₀ : ∀ x, 0 ≤ w₀ x) {ε : ℝ} (hε : 0 ≤ ε)
    (ℓ : ℕ) (j : ℤ) : 0 ≤ discreteW w₀ ε ℓ j := by
  induction ℓ generalizing j with
  | zero =>
    rw [discreteW_zero, discreteInitW_def]
    have hle : gridY ε j ≤ gridY ε (j + 1) := by
      have hsub : 0 ≤ gridY ε (j + 1) - gridY ε j := by
        rw [gridY_succ_sub]; split_ifs <;> linarith
      linarith
    have hinv : 0 ≤ (gridY ε (j + 1) - gridY ε j)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hle)
    exact mul_nonneg hinv (intervalIntegral.integral_nonneg hle fun x _ ↦ hw₀ x)
  | succ ℓ ih => exact markovStep_nonneg ih j

/-- Fundamental coupling identity `w_0^j = \tilde p_0^j / (2ε)` when `w₀ = v₀ / τ`. -/
theorem discreteInitW_eq_discreteInitProb_div (v₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    discreteInitW (fun x ↦ v₀ x / tauSojourn x) ε j = discreteInitProb v₀ ε j / (2 * ε) := by
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  rw [discreteInitProb_def, div_eq_inv_mul]
  by_cases hj : j < 0
  · rw [discreteInitW_of_neg _ _ hj]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
    have hxneg : x < 0 := hx.2.trans_le (by
      simpa [gridY_zero] using (strictMono_gridY hε).monotone (by omega : j + 1 ≤ 0))
    rw [tauSojourn_of_neg hxneg, div_one]
  · have hnn : 0 ≤ j := Int.not_lt.mp hj
    rw [discreteInitW_of_nonneg _ _ hnn]
    have hcongr :
        ∫ x in gridY ε j..gridY ε (j + 1), v₀ x / tauSojourn x =
          ∫ x in gridY ε j..gridY ε (j + 1), (2 : ℝ)⁻¹ * v₀ x := by
      refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
      have hxpos : 0 < x := (gridY_nonneg_of_nonneg hε.le hnn).trans_lt hx.1
      rw [tauSojourn_of_pos hxpos, div_eq_inv_mul, mul_comm]
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring

/-- Propagates `w_ℓ^j = \tilde p_ℓ^j / (2ε)` to all steps `ℓ : ℕ`. -/
theorem discreteW_eq_discreteTildeP_div (v₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (j : ℤ) :
    discreteW (fun x ↦ v₀ x / tauSojourn x) ε ℓ j = discreteTildeP v₀ ε ℓ j / (2 * ε) := by
  induction ℓ generalizing j with
  | zero => exact discreteInitW_eq_discreteInitProb_div v₀ hε j
  | succ ℓ ih =>
    rw [discreteW_succ, discreteTildeP_succ]
    have hfun : discreteW (fun x ↦ v₀ x / tauSojourn x) ε ℓ =
        fun k ↦ (2 * ε)⁻¹ * discreteTildeP v₀ ε ℓ k := by
      funext k
      rw [ih k, div_eq_inv_mul]
    rw [hfun, markovStep_smul, div_eq_inv_mul]

/-- Weighted cell-integral identity `2ε w_0^j = ∫_{y^j}^{y^{j+1}} τ(y) w_0(y) dy`. -/
theorem two_mul_eps_mul_discreteInitW_eq (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    2 * ε * discreteInitW w₀ ε j =
      ∫ y in gridY ε j..gridY ε (j + 1), tauSojourn y * w₀ y := by
  have hle : gridY ε j ≤ gridY ε (j + 1) := (gridY_lt_succ hε j).le
  by_cases hj : j < 0
  · rw [discreteInitW_of_neg _ _ hj, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun y hy ↦ ?_
    have hyneg : y < 0 := hy.2.trans_le (by
      simpa [gridY_zero] using (strictMono_gridY hε).monotone (by omega : j + 1 ≤ 0))
    rw [tauSojourn_of_neg hyneg, one_mul]
  · have hnn : 0 ≤ j := Int.not_lt.mp hj
    rw [discreteInitW_of_nonneg _ _ hnn]
    have hmul :
        2 * ε * (ε⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x) =
          ∫ x in gridY ε j..gridY ε (j + 1), 2 * w₀ x := by
      rw [intervalIntegral.integral_const_mul]
      calc
        2 * ε * (ε⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x)
          = 2 * (ε * ε⁻¹) * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x := by ring
        _ = 2 * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x := by rw [mul_inv_cancel₀ hε.ne', mul_one]
    rw [hmul]
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun y hy ↦ ?_
    have hypos : 0 < y := (gridY_nonneg_of_nonneg hε.le hnn).trans_lt hy.1
    rw [tauSojourn_of_pos hypos]

/-- Summability of `discreteInitW w₀ ε` when `w₀` is integrable and `0 < ε`. -/
theorem summable_discreteInitW_of_integrable {w₀ : ℝ → ℝ} (hw₀ : Integrable w₀)
    {ε : ℝ} (hε : 0 < ε) : Summable (discreteInitW w₀ ε) := by
  have hτw : Integrable (fun y ↦ tauSojourn y * w₀ y) := by
    refine hw₀.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (tauSojourn_pos y).le]
    exact tauSojourn_le_two y
  have hs : Summable (fun j : ℤ ↦ 2 * ε * discreteInitW w₀ ε j) := by
    simpa only [two_mul_eps_mul_discreteInitW_eq w₀ hε] using
      (hasSum_integral_gridY hτw hε).summable
  simpa only [← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * ε ≠ 0), one_mul] using
    hs.mul_left (2 * ε)⁻¹

/-- Summability of `discreteW w₀ ε ℓ` when `w₀` is integrable and `0 < ε`. -/
theorem summable_discreteW_of_integrable {w₀ : ℝ → ℝ} (hw₀ : Integrable w₀)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) : Summable (discreteW w₀ ε ℓ) := by
  induction ℓ with
  | zero => exact summable_discreteInitW_of_integrable hw₀ hε
  | succ ℓ ih => exact summable_markovStep ih

/-- Exact mass identity `2ε ∑' j, w_ℓ^j = ∫ τ(y) w_0(y) dy` when `w₀` is integrable and `0 < ε`. -/
theorem two_mul_eps_mul_tsum_discreteW_eq {w₀ : ℝ → ℝ} (hw₀ : Integrable w₀)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    2 * ε * ∑' j : ℤ, discreteW w₀ ε ℓ j = ∫ y, tauSojourn y * w₀ y := by
  have hτw : Integrable (fun y ↦ tauSojourn y * w₀ y) := by
    refine hw₀.bdd_mul (c := (2 : ℝ)) aestronglyMeasurable_tauSojourn (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (tauSojourn_pos y).le]
    exact tauSojourn_le_two y
  have hinit : ∑' j : ℤ, discreteW w₀ ε ℓ j = ∑' j : ℤ, discreteInitW w₀ ε j := by
    induction ℓ with
    | zero => rfl
    | succ ℓ ih =>
      rw [← ih]
      exact tsum_markovStep (summable_discreteW_of_integrable hw₀ hε ℓ)
  rw [hinit, ← tsum_mul_left]
  simp_rw [two_mul_eps_mul_discreteInitW_eq w₀ hε]
  exact (hasSum_integral_gridY hτw hε).tsum_eq

end InitialAndRecursions

/-! ### Difference Quotients and Discrete PDE Identities -/

section DifferenceQuotients

/-- First spatial difference quotient `L_ℓ^j = (w_ℓ^{j+1} - w_ℓ^j) / (y^{j+1} - y^j)`. -/
def diffQuotL (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) : ℝ :=
  (discreteW w₀ ε ℓ (j + 1) - discreteW w₀ ε ℓ j) / (gridY ε (j + 1) - gridY ε j)

/-- Definitional unfolding lemma for `diffQuotL`. -/
theorem diffQuotL_def (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    diffQuotL w₀ ε ℓ j =
      (discreteW w₀ ε ℓ (j + 1) - discreteW w₀ ε ℓ j) / (gridY ε (j + 1) - gridY ε j) :=
  rfl

/-- Evaluation of `diffQuotL` for `j < 0`. -/
theorem diffQuotL_of_neg (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) {j : ℤ} (hj : j < 0) :
    diffQuotL w₀ ε ℓ j = (discreteW w₀ ε ℓ (j + 1) - discreteW w₀ ε ℓ j) / (2 * ε) := by
  rw [diffQuotL_def, gridY_succ_sub]
  simp [hj]

/-- Evaluation of `diffQuotL` for `0 ≤ j`. -/
theorem diffQuotL_of_nonneg (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    diffQuotL w₀ ε ℓ j = (discreteW w₀ ε ℓ (j + 1) - discreteW w₀ ε ℓ j) / ε := by
  rw [diffQuotL_def, gridY_succ_sub]
  simp [hj.not_gt]

/-- Two-case formula for `diffQuotL`. -/
theorem diffQuotL_eq (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    diffQuotL w₀ ε ℓ j =
      if j < 0 then (discreteW w₀ ε ℓ (j + 1) - discreteW w₀ ε ℓ j) / (2 * ε)
      else (discreteW w₀ ε ℓ (j + 1) - discreteW w₀ ε ℓ j) / ε := by
  rw [diffQuotL_def, gridY_succ_sub]
  split_ifs <;> rfl

/-- Second-order difference quotient `Q_ℓ^j = (L_ℓ^j - L_ℓ^{j-1}) / (2ε)`. -/
def diffQuotQ (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) : ℝ :=
  (diffQuotL w₀ ε ℓ j - diffQuotL w₀ ε ℓ (j - 1)) / (2 * ε)

/-- Definitional unfolding lemma for `diffQuotQ`. -/
theorem diffQuotQ_def (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    diffQuotQ w₀ ε ℓ j = (diffQuotL w₀ ε ℓ j - diffQuotL w₀ ε ℓ (j - 1)) / (2 * ε) :=
  rfl

/-- Explicit 3-case formula `\eqref{Qjl}` for `diffQuotQ` when `ε ≠ 0`. -/
theorem diffQuotQ_eq {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (j : ℤ) :
    diffQuotQ w₀ ε ℓ j =
      if j < 0 then
        ((1 / 4 : ℝ) * discreteW w₀ ε ℓ (j - 1) - (1 / 2 : ℝ) * discreteW w₀ ε ℓ j +
          (1 / 4 : ℝ) * discreteW w₀ ε ℓ (j + 1)) / ε ^ 2
      else if j = 0 then
        ((1 / 4 : ℝ) * discreteW w₀ ε ℓ (-1) - (3 / 4 : ℝ) * discreteW w₀ ε ℓ 0 +
          (1 / 2 : ℝ) * discreteW w₀ ε ℓ 1) / ε ^ 2
      else
        ((1 / 2 : ℝ) * discreteW w₀ ε ℓ (j - 1) - discreteW w₀ ε ℓ j +
          (1 / 2 : ℝ) * discreteW w₀ ε ℓ (j + 1)) / ε ^ 2 := by
  rw [diffQuotQ_def]
  split_ifs with hj hj0
  · have hjm : j - 1 < 0 := by omega
    rw [diffQuotL_of_neg _ _ _ hj, diffQuotL_of_neg _ _ _ hjm, sub_add_cancel]
    field_simp [hε]
    ring
  · subst hj0
    have hm1 : (-1 : ℤ) < 0 := by omega
    rw [diffQuotL_of_nonneg _ _ _ le_rfl, show (0 : ℤ) - 1 = -1 by ring,
      diffQuotL_of_neg _ _ _ hm1]
    norm_num
    field_simp [hε]
    ring
  · have hnn : 0 ≤ j := Int.not_lt.mp hj
    have hm1 : 0 ≤ j - 1 := by omega
    rw [diffQuotL_of_nonneg _ _ _ hnn, diffQuotL_of_nonneg _ _ _ hm1, sub_add_cancel]
    field_simp [hε]
    ring

/-- Explicit one-step temporal difference `\eqref{wjl}` for `discreteW`. -/
theorem discreteW_sub_prev (w₀ : ℝ → ℝ) (ε : ℝ) (ℓ : ℕ) (j : ℤ) :
    discreteW w₀ ε (ℓ + 1) j - discreteW w₀ ε ℓ j =
      if j < 0 then
        (1 / 4 : ℝ) * discreteW w₀ ε ℓ (j - 1) - (1 / 2 : ℝ) * discreteW w₀ ε ℓ j +
          (1 / 4 : ℝ) * discreteW w₀ ε ℓ (j + 1)
      else if j = 0 then
        (1 / 4 : ℝ) * discreteW w₀ ε ℓ (-1) - (3 / 4 : ℝ) * discreteW w₀ ε ℓ 0 +
          (1 / 2 : ℝ) * discreteW w₀ ε ℓ 1
      else
        (1 / 2 : ℝ) * discreteW w₀ ε ℓ (j - 1) - discreteW w₀ ε ℓ j +
          (1 / 2 : ℝ) * discreteW w₀ ε ℓ (j + 1) := by
  rw [discreteW_succ_eq]
  split_ifs with h1 h2
  · ring
  · subst h2; ring
  · ring

/-- Discrete parabolic scheme identity `\eqref{RW1w}`:
`(w_{ℓ+1}^j - w_ℓ^j) / ε^2 = Q_ℓ^j`. -/
theorem discreteW_sub_div_sq_eq_diffQuotQ {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (j : ℤ) :
    (discreteW w₀ ε (ℓ + 1) j - discreteW w₀ ε ℓ j) / ε ^ 2 = diffQuotQ w₀ ε ℓ j := by
  rw [discreteW_sub_prev, diffQuotQ_eq hε]
  split_ifs <;> ring

/-- Explicit recurrence `\eqref{eq:L}` for `diffQuotL`. -/
theorem diffQuotL_succ {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (j : ℤ) :
    diffQuotL w₀ ε (ℓ + 1) j =
      if j < 0 then
        (1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotL w₀ ε ℓ j +
          (1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j + 1)
      else
        (1 / 2 : ℝ) * diffQuotL w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotL w₀ ε ℓ (j + 1) := by
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte, diffQuotL_of_neg _ _ _ hj,
      diffQuotL_of_neg _ _ _ (by omega : j - 1 < 0)]
    rcases Int.lt_or_eq_of_le (Int.add_one_le_iff.mpr hj) with hj1 | hj1
    · rw [discreteW_succ_eq, discreteW_succ_eq, diffQuotL_of_neg _ _ _ hj1]
      simp only [hj1, hj, sub_add_cancel, add_sub_cancel_right, ↓reduceIte]
      field_simp [hε]
      ring
    · have hjval : j = -1 := by omega
      subst hjval
      norm_num
      rw [discreteW_succ_eq, discreteW_succ_eq, diffQuotL_of_nonneg _ _ _ le_rfl]
      norm_num
      field_simp [hε]
      ring
  · have hnn : 0 ≤ j := Int.not_lt.mp hj
    simp only [hj, ↓reduceIte, diffQuotL_of_nonneg _ _ _ hnn,
      diffQuotL_of_nonneg _ _ _ (by omega : 0 ≤ j + 1)]
    rcases eq_or_lt_of_le hnn with rfl | hpos
    · rw [discreteW_succ_eq, discreteW_succ_eq,
        diffQuotL_of_neg _ _ _ (by omega : (0 : ℤ) - 1 < 0)]
      norm_num
      field_simp [hε]
      ring
    · rw [discreteW_succ_eq, discreteW_succ_eq,
        diffQuotL_of_nonneg _ _ _ (by omega : 0 ≤ j - 1)]
      simp only [show ¬(j + 1 < 0) by omega, show j + 1 ≠ 0 by omega,
        hj, hpos.ne', sub_add_cancel, add_sub_cancel_right, ↓reduceIte]
      field_simp [hε]
      ring

/-- `markovStep` recurrence `\eqref{eq:Q}` for `diffQuotQ`. -/
theorem diffQuotQ_succ {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (j : ℤ) :
    diffQuotQ w₀ ε (ℓ + 1) j = markovStep (diffQuotQ w₀ ε ℓ) j := by
  rw [diffQuotQ_def, diffQuotL_succ hε, diffQuotL_succ hε, markovStep_def]
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hjm : j - 1 < 0 := by omega
    simp only [hj, hjm, ↓reduceIte, diffQuotQ_def, sub_add_cancel, add_sub_cancel_right]
    field_simp [hε]
    ring
  · simp only [show ¬((0 : ℤ) < 0) by omega, show (0 : ℤ) - 1 < 0 by omega,
      ↓reduceIte, diffQuotQ_def]
    norm_num
    field_simp [hε]
    ring
  · have hjm : ¬j - 1 < 0 := by omega
    simp only [hj.not_gt, hj.ne', hjm, ↓reduceIte, diffQuotQ_def, sub_add_cancel,
      add_sub_cancel_right]
    field_simp [hε]
    ring

/-- Expanded 3-case recurrence `\eqref{eq:Q}` for `diffQuotQ`. -/
theorem diffQuotQ_succ_eq {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (j : ℤ) :
    diffQuotQ w₀ ε (ℓ + 1) j =
      if j < 0 then
        (1 / 4 : ℝ) * diffQuotQ w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ j +
          (1 / 4 : ℝ) * diffQuotQ w₀ ε ℓ (j + 1)
      else if j = 0 then
        (1 / 4 : ℝ) * diffQuotQ w₀ ε ℓ (-1) + (1 / 4 : ℝ) * diffQuotQ w₀ ε ℓ 0 +
          (1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ 1
      else
        (1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (j + 1) :=
  diffQuotQ_succ hε ℓ j

end DifferenceQuotients

/-! ### Uniform Estimates (`Lemma \ref{uniform_est}`) -/

section UniformEstimates

/-- `Lemma \ref{uniform_est}`(1): total sum conservation `∑' j, w_ℓ^j = ∑' j, w_0^j`. -/
theorem tsum_discreteW_eq_init {w₀ : ℝ → ℝ} {ε : ℝ}
    (hs : Summable (discreteW w₀ ε 0)) (ℓ : ℕ) :
    ∑' j : ℤ, discreteW w₀ ε ℓ j = ∑' j : ℤ, discreteW w₀ ε 0 j := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    have hsℓ : Summable (discreteW w₀ ε ℓ) := by
      clear ih
      induction ℓ with
      | zero => exact hs
      | succ k ihk => exact summable_markovStep ihk
    rw [← ih]
    exact tsum_markovStep hsℓ

/-- `Lemma \ref{uniform_est}`(2) for `w`: uniform bound by an initial upper bound `M`. -/
theorem abs_discreteW_le {w₀ : ℝ → ℝ} {ε M : ℝ}
    (hM : ∀ k, |discreteW w₀ ε 0 k| ≤ M) (ℓ : ℕ) (j : ℤ) :
    |discreteW w₀ ε ℓ j| ≤ M := by
  induction ℓ generalizing j with
  | zero => exact hM j
  | succ ℓ ih => exact abs_markovStep_le ih j

/-- `Lemma \ref{uniform_est}`(2) for `w` in `sSup` form. -/
theorem abs_discreteW_le_sSup {w₀ : ℝ → ℝ} {ε : ℝ}
    (hb : BddAbove (range fun k ↦ |discreteW w₀ ε 0 k|)) (ℓ : ℕ) (j : ℤ) :
    |discreteW w₀ ε ℓ j| ≤ sSup (range fun k ↦ |discreteW w₀ ε 0 k|) :=
  abs_discreteW_le (fun k ↦ le_csSup hb (mem_range_self k)) ℓ j

/-- `Lemma \ref{uniform_est}`(2) for `L`: uniform bound by an initial upper bound `M`. -/
theorem abs_diffQuotL_le {w₀ : ℝ → ℝ} {ε M : ℝ} (hε : ε ≠ 0)
    (hM : ∀ k, |diffQuotL w₀ ε 0 k| ≤ M) (ℓ : ℕ) (j : ℤ) :
    |diffQuotL w₀ ε ℓ j| ≤ M := by
  induction ℓ generalizing j with
  | zero => exact hM j
  | succ ℓ ih =>
    rw [diffQuotL_succ hε]
    split_ifs
    · calc
        |(1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotL w₀ ε ℓ j +
            (1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j + 1)|
          ≤ |(1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotL w₀ ε ℓ j| +
              |(1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j + 1)| := abs_add_le _ _
        _ ≤ |(1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j - 1)| + |(1 / 2 : ℝ) * diffQuotL w₀ ε ℓ j| +
              |(1 / 4 : ℝ) * diffQuotL w₀ ε ℓ (j + 1)| := by
            gcongr; exact abs_add_le _ _
        _ = (1 / 4 : ℝ) * |diffQuotL w₀ ε ℓ (j - 1)| + (1 / 2 : ℝ) * |diffQuotL w₀ ε ℓ j| +
              (1 / 4 : ℝ) * |diffQuotL w₀ ε ℓ (j + 1)| := by simp [abs_mul]
        _ ≤ M := by linarith [ih (j - 1), ih j, ih (j + 1)]
    · calc
        |(1 / 2 : ℝ) * diffQuotL w₀ ε ℓ (j - 1) + (1 / 2 : ℝ) * diffQuotL w₀ ε ℓ (j + 1)|
          ≤ |(1 / 2 : ℝ) * diffQuotL w₀ ε ℓ (j - 1)| +
              |(1 / 2 : ℝ) * diffQuotL w₀ ε ℓ (j + 1)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |diffQuotL w₀ ε ℓ (j - 1)| +
              (1 / 2 : ℝ) * |diffQuotL w₀ ε ℓ (j + 1)| := by simp [abs_mul]
        _ ≤ M := by linarith [ih (j - 1), ih (j + 1)]

/-- `Lemma \ref{uniform_est}`(2) for `L` in `sSup` form. -/
theorem abs_diffQuotL_le_sSup {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hb : BddAbove (range fun k ↦ |diffQuotL w₀ ε 0 k|)) (ℓ : ℕ) (j : ℤ) :
    |diffQuotL w₀ ε ℓ j| ≤ sSup (range fun k ↦ |diffQuotL w₀ ε 0 k|) :=
  abs_diffQuotL_le hε (fun k ↦ le_csSup hb (mem_range_self k)) ℓ j

/-- `Lemma \ref{uniform_est}`(2) for `Q`: uniform bound by an initial upper bound `M`. -/
theorem abs_diffQuotQ_le {w₀ : ℝ → ℝ} {ε M : ℝ} (hε : ε ≠ 0)
    (hM : ∀ k, |diffQuotQ w₀ ε 0 k| ≤ M) (ℓ : ℕ) (j : ℤ) :
    |diffQuotQ w₀ ε ℓ j| ≤ M := by
  induction ℓ generalizing j with
  | zero => exact hM j
  | succ ℓ ih =>
    rw [diffQuotQ_succ hε]
    exact abs_markovStep_le ih j

/-- `Lemma \ref{uniform_est}`(2) for `Q` in `sSup` form. -/
theorem abs_diffQuotQ_le_sSup {w₀ : ℝ → ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (hb : BddAbove (range fun k ↦ |diffQuotQ w₀ ε 0 k|)) (ℓ : ℕ) (j : ℤ) :
    |diffQuotQ w₀ ε ℓ j| ≤ sSup (range fun k ↦ |diffQuotQ w₀ ε 0 k|) :=
  abs_diffQuotQ_le hε (fun k ↦ le_csSup hb (mem_range_self k)) ℓ j

end UniformEstimates

end Papers.arxiv_2302_06275
