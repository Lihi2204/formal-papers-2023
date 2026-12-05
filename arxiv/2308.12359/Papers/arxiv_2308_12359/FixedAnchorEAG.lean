module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James K. Alcala, Yat Tin Chow, Mahesh
   Sunkula, "Moving Anchor Extragradient Methods For Smooth Structured Minimax Problems",
   arXiv:2308.12359v3, https://arxiv.org/abs/2308.12359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_12359/README.md.
-/

public import Papers.arxiv_2308_12359.Preliminaries

/-!
# EAG-V Parameter Sequences, Yoon–Ryu Inequality, and Fixed-Anchor EAG-V

Formalization of Section 3 of `main.tex` (`arXiv:2308.12359v3`):

- General EAG parameter recurrences (`eagGenB`, `eagGenAlpha`, `eagGenA`) and standard
  varying-step EAG-V specializations (`eagvBeta`, `eagvB`, `eagvAlpha`, `eagvA`, `eagvAlphaInf`),
  with positivity, antitonicity, positive lower bound `(2 / 7) * α₀ ≤ eagvAlphaInf R α₀`,
  and convergence `Tendsto (eagvAlpha R α₀) atTop (𝓝 (eagvAlphaInf R α₀))` for
  `α₀ ∈ Set.Ioo 0 (3 / (4 * R))`.
- The Yoon–Ryu sum-of-squares algebraic step inequality (`yoonRyu_sos_step_nonneg`).
- Fixed-anchor EAG / EAG-V (`eagFixedHalf`, `eagFixedIter`, `eagvFixedIter`,
  `eagFixedLyapunov`), Lyapunov monotonicity (`eagFixedLyapunov_antitone`,
  `eagFixedLyapunov_antitone_of_monotone`), and explicit `O(1 / k^2)` squared-gradient rate
  (`eagvFixedIter_convergence_rate`, `hamiltonian_eagvFixedIter_le`).
- Shared Young-inequality bound (`young_eagv_inner_bound`) used across both fixed-anchor and
  moving-anchor EAG-V convergence proofs.

## Main declarations

- **EAG / EAG-V parameters**: `eagGenB`, `eagGenAlpha`, `eagGenA`, `eagvBeta`, `eagvB`,
  `eagvAlpha`, `eagvA`, `eagvAlphaInf`, `eagvAlpha_invariant`, `eagvAlpha_antitone`,
  `eagvAlpha_pos`, `eagvAlphaInf_pos`, `tendsto_eagvAlpha_eagvAlphaInf`.
- **Yoon–Ryu inequality & fixed-anchor EAG-V**: `yoonRyu_sos_step_nonneg`,
  `young_eagv_inner_bound`, `eagFixedHalf`, `eagFixedIter`, `eagvFixedIter`, `eagFixedLyapunov`,
  `eagFixedLyapunov_succ_le_of_monotone`, `eagFixedLyapunov_antitone_of_monotone`,
  `eagFixedLyapunov_antitone`, `eagvFixedIter_convergence_rate_of_monotone`,
  `eagvFixedIter_convergence_rate`, `hamiltonian_eagvFixedIter_le`,
  `not_norm_fderiv_saddleOp_sq_le_eagv_bound`.

## Source correspondence

From `main.tex` (`arXiv:2308.12359v3`), Section 3 (lines 157–202):

- `eagvBeta`, `eagvAlpha`, `eagvAlphaInf`: EAG-V anchor and step-size sequences.
- `eagFixedIter`, `eagvFixedIter`, `eagFixedLyapunov`, `eagFixedLyapunov_antitone`: Lemma 3.2.
- `eagvFixedIter_convergence_rate`, `hamiltonian_eagvFixedIter_le`,
  `not_norm_fderiv_saddleOp_sq_le_eagv_bound`: Theorem 3.1 (line 177; bounding
  `‖G(z^k)‖² = ‖∇ L(z^k)‖²` and refuting the literal `‖∇ G(z^k)‖²` typography; see `README.md`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_12359

/-! ### General EAG and varying-step EAG-V parameter sequences -/

section EagParameters

/-- General EAG weight sequence `B_k`, given recursively by `B_0 = 1` and
`B_{k+1} = B_k / (1 - β_k)`. -/
def eagGenB (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => eagGenB β k / (1 - β k)

/-- Definitional equation for `eagGenB`. -/
theorem eagGenB_def (β : ℕ → ℝ) :
    ∀ k : ℕ, eagGenB β k = match k with | 0 => 1 | m + 1 => eagGenB β m / (1 - β m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `eagGenB β 0 = 1`. -/
@[simp, grind =]
theorem eagGenB_zero (β : ℕ → ℝ) : eagGenB β 0 = 1 := rfl

/-- Recursive step `eagGenB β (k + 1) = eagGenB β k / (1 - β k)`. -/
@[simp, grind =]
theorem eagGenB_succ (β : ℕ → ℝ) (k : ℕ) :
    eagGenB β (k + 1) = eagGenB β k / (1 - β k) := rfl

/-- Strict positivity of `eagGenB β k` whenever `∀ j, β j < 1`. -/
theorem eagGenB_pos {β : ℕ → ℝ} (hβ : ∀ j : ℕ, β j < 1) (k : ℕ) : 0 < eagGenB β k := by
  induction k with
  | zero => simp
  | succ k ih => exact div_pos ih (sub_pos.2 (hβ k))

/-- Nonnegativity of `eagGenB β k` whenever `∀ j, β j < 1`. -/
theorem eagGenB_nonneg {β : ℕ → ℝ} (hβ : ∀ j : ℕ, β j < 1) (k : ℕ) : 0 ≤ eagGenB β k :=
  (eagGenB_pos hβ k).le

/-- General EAG step-size sequence `α_k` defined recursively from `α₀`, smoothness constant `R`,
and anchor schedule `β`. -/
def eagGenAlpha (β : ℕ → ℝ) (R α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    let αk := eagGenAlpha β R α₀ k
    αk * β (k + 1) * (1 - αk ^ 2 * R ^ 2 - β k ^ 2) /
      (β k * (1 - β k) * (1 - αk ^ 2 * R ^ 2))

/-- Definitional unfolding of `eagGenAlpha`. -/
theorem eagGenAlpha_def (β : ℕ → ℝ) (R α₀ : ℝ) :
    ∀ k : ℕ, eagGenAlpha β R α₀ k = match k with
      | 0 => α₀
      | m + 1 =>
        let αm := eagGenAlpha β R α₀ m
        αm * β (m + 1) * (1 - αm ^ 2 * R ^ 2 - β m ^ 2) /
          (β m * (1 - β m) * (1 - αm ^ 2 * R ^ 2))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial step size `eagGenAlpha β R α₀ 0 = α₀`. -/
@[simp, grind =]
theorem eagGenAlpha_zero (β : ℕ → ℝ) (R α₀ : ℝ) : eagGenAlpha β R α₀ 0 = α₀ := rfl

/-- Recursive step for `eagGenAlpha`. -/
@[simp, grind =]
theorem eagGenAlpha_succ (β : ℕ → ℝ) (R α₀ : ℝ) (k : ℕ) :
    eagGenAlpha β R α₀ (k + 1) =
      eagGenAlpha β R α₀ k * β (k + 1) * (1 - eagGenAlpha β R α₀ k ^ 2 * R ^ 2 - β k ^ 2) /
        (β k * (1 - β k) * (1 - eagGenAlpha β R α₀ k ^ 2 * R ^ 2)) :=
  rfl

/-- General EAG Lyapunov coefficient `A_k = α_k / (2 * β_k) * B_k`. -/
def eagGenA (β α : ℕ → ℝ) (k : ℕ) : ℝ :=
  α k / (2 * β k) * eagGenB β k

/-- Definitional unfolding of `eagGenA`. -/
theorem eagGenA_def (β α : ℕ → ℝ) (k : ℕ) :
    eagGenA β α k = α k / (2 * β k) * eagGenB β k := rfl

/-- Pointwise evaluation formula for `eagGenA`. -/
@[simp, grind =]
theorem eagGenA_apply (β α : ℕ → ℝ) (k : ℕ) :
    eagGenA β α k = α k / (2 * β k) * eagGenB β k := rfl

/-- Recurrence identity for `eagGenA` along `eagGenAlpha`. -/
theorem eagGenA_succ_eq {β : ℕ → ℝ} {R α₀ : ℝ} {k : ℕ}
    (hβk : β k ≠ 0) (hβk1 : β (k + 1) ≠ 0) (h1β : 1 - β k ≠ 0)
    (hr : 1 - eagGenAlpha β R α₀ k ^ 2 * R ^ 2 ≠ 0) :
    eagGenA β (eagGenAlpha β R α₀) (k + 1) =
      eagGenA β (eagGenAlpha β R α₀) k *
        (1 - eagGenAlpha β R α₀ k ^ 2 * R ^ 2 - β k ^ 2) /
        ((1 - β k) ^ 2 * (1 - eagGenAlpha β R α₀ k ^ 2 * R ^ 2)) := by
  simp only [eagGenA_apply, eagGenAlpha_succ, eagGenB_succ]
  field_simp

/-- Standard EAG-V anchor schedule `β_k = 1 / (k + 2)`. -/
def eagvBeta (k : ℕ) : ℝ := 1 / (k + 2 : ℝ)

/-- Definitional unfolding of `eagvBeta`. -/
theorem eagvBeta_def (k : ℕ) : eagvBeta k = 1 / (k + 2 : ℝ) := rfl

/-- Pointwise evaluation formula for `eagvBeta`. -/
@[simp, grind =]
theorem eagvBeta_apply (k : ℕ) : eagvBeta k = 1 / (k + 2 : ℝ) := rfl

/-- Membership `eagvBeta k ∈ Set.Ioo 0 1` for every `k : ℕ`. -/
theorem eagvBeta_mem_Ioo (k : ℕ) : eagvBeta k ∈ Set.Ioo 0 1 := by
  rw [eagvBeta_apply]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- Closed-form EAG-V anchor weight `B_k = k + 1`. -/
def eagvB (k : ℕ) : ℝ := (k + 1 : ℝ)

/-- Definitional unfolding of `eagvB`. -/
theorem eagvB_def (k : ℕ) : eagvB k = (k + 1 : ℝ) := rfl

/-- Pointwise evaluation formula for `eagvB`. -/
@[simp, grind =]
theorem eagvB_apply (k : ℕ) : eagvB k = (k + 1 : ℝ) := rfl

/-- Strict positivity `0 < eagvB k`. -/
theorem eagvB_pos (k : ℕ) : 0 < eagvB k := by
  rw [eagvB_apply]
  positivity

/-- Identification `eagGenB eagvBeta k = eagvB k` for all `k : ℕ`. -/
theorem eagGenB_eagvBeta (k : ℕ) : eagGenB eagvBeta k = eagvB k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eagGenB_succ, ih, eagvB_apply, eagvB_apply, eagvBeta_apply]
    push_cast
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hsub : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp
      ring
    rw [hsub]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Standard EAG-V varying step-size sequence `α_k` defined from `α₀` and `R`. -/
def eagvAlpha (R α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 =>
    let αk := eagvAlpha R α₀ k
    αk * (1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (αk ^ 2 * R ^ 2 / (1 - αk ^ 2 * R ^ 2)))

/-- Definitional unfolding of `eagvAlpha`. -/
theorem eagvAlpha_def (R α₀ : ℝ) :
    ∀ k : ℕ, eagvAlpha R α₀ k = match k with
      | 0 => α₀
      | m + 1 =>
        let αm := eagvAlpha R α₀ m
        αm * (1 - 1 / ((m + 1 : ℝ) * (m + 3 : ℝ)) * (αm ^ 2 * R ^ 2 / (1 - αm ^ 2 * R ^ 2)))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial step size `eagvAlpha R α₀ 0 = α₀`. -/
@[simp, grind =]
theorem eagvAlpha_zero (R α₀ : ℝ) : eagvAlpha R α₀ 0 = α₀ := rfl

/-- Recursive step for `eagvAlpha`. -/
@[simp, grind =]
theorem eagvAlpha_succ (R α₀ : ℝ) (k : ℕ) :
    eagvAlpha R α₀ (k + 1) =
      eagvAlpha R α₀ k *
        (1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) *
          (eagvAlpha R α₀ k ^ 2 * R ^ 2 / (1 - eagvAlpha R α₀ k ^ 2 * R ^ 2))) :=
  rfl

/-- Alternative form of the `eagvAlpha` recurrence used in the algorithm display when
`1 - α_k^2 R^2 ≠ 0`. -/
theorem eagvAlpha_succ_eq_alt {R α₀ : ℝ} {k : ℕ}
    (hs : 1 - eagvAlpha R α₀ k ^ 2 * R ^ 2 ≠ 0) :
    eagvAlpha R α₀ (k + 1) =
      eagvAlpha R α₀ k / (1 - eagvAlpha R α₀ k ^ 2 * R ^ 2) *
        (1 - (k + 2 : ℝ) ^ 2 / ((k + 1 : ℝ) * (k + 3 : ℝ)) *
          (eagvAlpha R α₀ k ^ 2 * R ^ 2)) := by
  rw [eagvAlpha_succ]
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Step equivalence between `eagvAlpha` and `eagGenAlpha eagvBeta` when `1 - x^2 R^2 ≠ 0`. -/
theorem eagGenAlpha_eagvBeta_step {R x : ℝ} {k : ℕ} (hs : 1 - x ^ 2 * R ^ 2 ≠ 0) :
    x * eagvBeta (k + 1) * (1 - x ^ 2 * R ^ 2 - eagvBeta k ^ 2) /
      (eagvBeta k * (1 - eagvBeta k) * (1 - x ^ 2 * R ^ 2)) =
    x * (1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2))) := by
  simp only [eagvBeta_apply]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have hsub : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    field_simp
    ring
  rw [hsub]
  field_simp
  ring

/-- Exact equality `eagGenAlpha eagvBeta R α₀ k = eagvAlpha R α₀ k` when all
`1 - (eagvAlpha R α₀ j)^2 * R^2 ≠ 0`. -/
theorem eagGenAlpha_eagvBeta_of_ne {R α₀ : ℝ}
    (hne : ∀ j : ℕ, 1 - eagvAlpha R α₀ j ^ 2 * R ^ 2 ≠ 0) (k : ℕ) :
    eagGenAlpha eagvBeta R α₀ k = eagvAlpha R α₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eagGenAlpha_succ, ih, eagvAlpha_succ]
    exact eagGenAlpha_eagvBeta_step (hne k)

/-- Standard EAG-V Lyapunov quadratic weight `A_k = α_k * (k + 2) * (k + 1) / 2`. -/
def eagvA (R α₀ : ℝ) (k : ℕ) : ℝ :=
  eagvAlpha R α₀ k * (k + 2 : ℝ) * (k + 1 : ℝ) / 2

/-- Definitional unfolding of `eagvA`. -/
theorem eagvA_def (R α₀ : ℝ) (k : ℕ) :
    eagvA R α₀ k = eagvAlpha R α₀ k * (k + 2 : ℝ) * (k + 1 : ℝ) / 2 := rfl

/-- Pointwise evaluation formula for `eagvA`. -/
@[simp, grind =]
theorem eagvA_apply (R α₀ : ℝ) (k : ℕ) :
    eagvA R α₀ k = eagvAlpha R α₀ k * (k + 2 : ℝ) * (k + 1 : ℝ) / 2 := rfl

/-- Initial value `eagvA R α₀ 0 = α₀`. -/
@[grind =]
theorem eagvA_zero (R α₀ : ℝ) : eagvA R α₀ 0 = α₀ := by
  simp [eagvA_apply]

/-- Identification `eagGenA eagvBeta (eagvAlpha R α₀) k = eagvA R α₀ k`. -/
theorem eagGenA_eagvBeta (R α₀ : ℝ) (k : ℕ) :
    eagGenA eagvBeta (eagvAlpha R α₀) k = eagvA R α₀ k := by
  rw [eagGenA_apply, eagGenB_eagvBeta, eagvBeta_apply, eagvB_apply, eagvA_apply]
  have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Asymptotic step-size limit `α_∞ := sInf (Set.range (eagvAlpha R α₀))`. -/
def eagvAlphaInf (R α₀ : ℝ) : ℝ :=
  sInf (Set.range (eagvAlpha R α₀))

/-- Definitional unfolding of `eagvAlphaInf`. -/
theorem eagvAlphaInf_def (R α₀ : ℝ) :
    eagvAlphaInf R α₀ = sInf (Set.range (eagvAlpha R α₀)) := rfl

private theorem eagvAlpha_step_bounds {R x : ℝ} {k : ℕ} (hR : 0 ≤ R) (hx_nn : 0 ≤ x)
    (hx_ub : x * R ≤ 3 / 4) :
    (1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (9 / 7) ≤
        1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2))) ∧
      (1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2)) ≤ 1) ∧
      (0 < 1 - 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2))) := by
  have hs_nn : 0 ≤ x ^ 2 * R ^ 2 := mul_nonneg (sq_nonneg x) (sq_nonneg R)
  have hxr_nn : 0 ≤ x * R := mul_nonneg hx_nn hR
  have hs_ub : x ^ 2 * R ^ 2 ≤ 9 / 16 := by
    have hmul : (x * R) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := sq_le_sq' (by linarith) hx_ub
    linarith [show x ^ 2 * R ^ 2 = (x * R) ^ 2 by ring]
  have hdenom_pos : 0 < 1 - x ^ 2 * R ^ 2 := by linarith
  have hfrac_nn : 0 ≤ x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2) := div_nonneg hs_nn hdenom_pos.le
  have hfrac_ub : x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2) ≤ 9 / 7 := by
    rw [div_le_div_iff₀ hdenom_pos (by norm_num)]
    linarith
  have hk_ge : (3 : ℝ) ≤ (k + 1 : ℝ) * (k + 3 : ℝ) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hinv_nn : 0 ≤ 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) := by positivity
  have hinv_le : 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) ≤ 1 / 3 := by
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) hk_ge
  have hmul_le := mul_le_mul_of_nonneg_left hfrac_ub hinv_nn
  have hmul_le_37 : 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (9 / 7) ≤ 3 / 7 := by nlinarith
  have hmul_nn : 0 ≤ 1 / ((k + 1 : ℝ) * (k + 3 : ℝ)) * (x ^ 2 * R ^ 2 / (1 - x ^ 2 * R ^ 2)) :=
    mul_nonneg hinv_nn hfrac_nn
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Invariant bounds for `eagvAlpha R α₀` when `0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`:
every step size satisfies `0 < eagvAlpha R α₀ k`, `eagvAlpha R α₀ k ≤ α₀`, and
`eagvAlpha R α₀ (k + 1) ≤ eagvAlpha R α₀ k`. -/
theorem eagvAlpha_invariant {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4) :
    ∀ k : ℕ, 0 < eagvAlpha R α₀ k ∧ eagvAlpha R α₀ k ≤ α₀ ∧
      eagvAlpha R α₀ (k + 1) ≤ eagvAlpha R α₀ k := by
  intro k
  induction k with
  | zero =>
    have hstep := eagvAlpha_step_bounds (k := 0) hR hα₀.le hαR
    refine ⟨hα₀, le_rfl, ?_⟩
    rw [eagvAlpha_succ, eagvAlpha_zero]
    exact mul_le_of_le_one_right hα₀.le hstep.2.1
  | succ k ih =>
    have hxk_ub : eagvAlpha R α₀ k * R ≤ 3 / 4 :=
      (mul_le_mul_of_nonneg_right ih.2.1 hR).trans hαR
    have hstepk := eagvAlpha_step_bounds (k := k) hR ih.1.le hxk_ub
    have hpos : 0 < eagvAlpha R α₀ (k + 1) := by
      rw [eagvAlpha_succ]
      exact mul_pos ih.1 hstepk.2.2
    have hle : eagvAlpha R α₀ (k + 1) ≤ α₀ := ih.2.2.trans ih.2.1
    have hxk1_ub : eagvAlpha R α₀ (k + 1) * R ≤ 3 / 4 :=
      (mul_le_mul_of_nonneg_right hle hR).trans hαR
    have hstepk1 := eagvAlpha_step_bounds (k := k + 1) hR hpos.le hxk1_ub
    refine ⟨hpos, hle, ?_⟩
    rw [eagvAlpha_succ]
    exact mul_le_of_le_one_right hpos.le hstepk1.2.1

/-- Positivity `0 < eagvAlpha R α₀ k` when `0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem eagvAlpha_pos {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4)
    (k : ℕ) : 0 < eagvAlpha R α₀ k :=
  (eagvAlpha_invariant hR hα₀ hαR k).1

/-- Upper bound `eagvAlpha R α₀ k ≤ α₀` when `0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem eagvAlpha_le_init {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4)
    (k : ℕ) : eagvAlpha R α₀ k ≤ α₀ :=
  (eagvAlpha_invariant hR hα₀ hαR k).2.1

/-- Strict smoothness-product bound `eagvAlpha R α₀ k * R < 1` when `0 ≤ R`, `0 < α₀`, and
`α₀ * R ≤ 3 / 4`. -/
theorem eagvAlpha_mul_lt_one {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4)
    (k : ℕ) : eagvAlpha R α₀ k * R < 1 := by
  have h1 : eagvAlpha R α₀ k * R ≤ α₀ * R :=
    mul_le_mul_of_nonneg_right (eagvAlpha_le_init hR hα₀ hαR k) hR
  linarith

/-- Identification `eagGenAlpha eagvBeta R α₀ k = eagvAlpha R α₀ k` when `0 ≤ R`, `0 < α₀`, and
`α₀ * R ≤ 3 / 4`. -/
theorem eagGenAlpha_eagvBeta {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4)
    (k : ℕ) : eagGenAlpha eagvBeta R α₀ k = eagvAlpha R α₀ k := by
  refine eagGenAlpha_eagvBeta_of_ne (fun j ↦ ?_) k
  have hlt := eagvAlpha_mul_lt_one hR hα₀ hαR j
  have hnn : 0 ≤ eagvAlpha R α₀ j * R := mul_nonneg (eagvAlpha_pos hR hα₀ hαR j).le hR
  nlinarith [show eagvAlpha R α₀ j ^ 2 * R ^ 2 = (eagvAlpha R α₀ j * R) ^ 2 by ring]

/-- Membership `eagvAlpha R α₀ k ∈ Set.Ioo 0 (1 / R)` when `0 < R` and
`α₀ ∈ Set.Ioo 0 (3 / (4 * R))`. -/
theorem eagvAlpha_mem_Ioo {R α₀ : ℝ} (hR : 0 < R) (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R)))
    (k : ℕ) : eagvAlpha R α₀ k ∈ Set.Ioo 0 (1 / R) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  refine ⟨eagvAlpha_pos hR.le hα₀.1 hαR k, ?_⟩
  rw [lt_div_iff₀ hR]
  exact eagvAlpha_mul_lt_one hR.le hα₀.1 hαR k

/-- Antitonicity `Antitone (eagvAlpha R α₀)` when `0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem eagvAlpha_antitone {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4) :
    Antitone (eagvAlpha R α₀) :=
  antitone_nat_of_succ_le fun k ↦ (eagvAlpha_invariant hR hα₀ hαR k).2.2

private theorem two_sevenths_ratio_le_eagvAlpha {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀)
    (hαR : α₀ * R ≤ 3 / 4) :
    ∀ k : ℕ, 1 ≤ k →
      (2 / 7 : ℝ) * ((k + 3 : ℝ) / (k + 1 : ℝ)) * α₀ ≤ eagvAlpha R α₀ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := eagvAlpha_step_bounds (k := 0) hR hα₀.le hαR
      rw [eagvAlpha_succ, eagvAlpha_zero]
      norm_num at h0 ⊢
      nlinarith [h0.1]
    · have ihm := ih hm
      have hxm := eagvAlpha_invariant hR hα₀ hαR m
      have hxm_ub : eagvAlpha R α₀ m * R ≤ 3 / 4 :=
        (mul_le_mul_of_nonneg_right hxm.2.1 hR).trans hαR
      have hstep := eagvAlpha_step_bounds (k := m) hR hxm.1.le hxm_ub
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hcmp :
          (m + 1 : ℝ) * (m + 4 : ℝ) / ((m + 2 : ℝ) * (m + 3 : ℝ)) ≤
            1 - 1 / ((m + 1 : ℝ) * (m + 3 : ℝ)) * (9 / 7) := by
        have hid1 :
            (m + 1 : ℝ) * (m + 4 : ℝ) / ((m + 2 : ℝ) * (m + 3 : ℝ)) =
              1 - 2 / ((m + 2 : ℝ) * (m + 3 : ℝ)) := by
          have d1 : (m + 2 : ℝ) ≠ 0 := by positivity
          have d2 : (m + 3 : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        rw [hid1]
        have hfrac :
            1 / ((m + 1 : ℝ) * (m + 3 : ℝ)) * (9 / 7) ≤ 2 / ((m + 2 : ℝ) * (m + 3 : ℝ)) := by
          rw [mul_comm, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hstep_lb := hcmp.trans hstep.1
      have hprod := mul_le_mul ihm hstep_lb (by positivity) hxm.1.le
      have htel :
          (2 / 7 : ℝ) * ((m + 3 : ℝ) / (m + 1 : ℝ)) * α₀ *
            ((m + 1 : ℝ) * (m + 4 : ℝ) / ((m + 2 : ℝ) * (m + 3 : ℝ))) =
          (2 / 7 : ℝ) * (((m + 1 : ℕ) + 3 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * α₀ := by
        push_cast
        have p1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have p2 : (m + 2 : ℝ) ≠ 0 := by positivity
        have p3 : (m + 3 : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      rw [htel, ← eagvAlpha_succ] at hprod
      exact hprod

/-- Uniform positive lower bound `(2 / 7) * α₀ ≤ eagvAlpha R α₀ k` for all `k : ℕ` whenever
`0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem two_sevenths_mul_le_eagvAlpha {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀)
    (hαR : α₀ * R ≤ 3 / 4) (k : ℕ) : (2 / 7 : ℝ) * α₀ ≤ eagvAlpha R α₀ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [eagvAlpha_zero]
    linarith
  · have h := two_sevenths_ratio_le_eagvAlpha hR hα₀ hαR k hk
    have hge1 : (1 : ℝ) ≤ (k + 3 : ℝ) / (k + 1 : ℝ) := by
      rw [one_le_div (by positivity)]
      linarith
    have hmul : (2 / 7 : ℝ) * α₀ ≤ (2 / 7 : ℝ) * ((k + 3 : ℝ) / (k + 1 : ℝ)) * α₀ := by
      nlinarith
    exact hmul.trans h

/-- Lower-bound property `eagvAlphaInf R α₀ ≤ eagvAlpha R α₀ k` for all `k : ℕ` when `0 ≤ R`,
`0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem eagvAlphaInf_le {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4)
    (k : ℕ) : eagvAlphaInf R α₀ ≤ eagvAlpha R α₀ k := by
  refine csInf_le ⟨(2 / 7 : ℝ) * α₀, ?_⟩ ⟨k, rfl⟩
  rintro _ ⟨j, rfl⟩
  exact two_sevenths_mul_le_eagvAlpha hR hα₀ hαR j

/-- Uniform positive lower bound `(2 / 7) * α₀ ≤ eagvAlphaInf R α₀`. -/
theorem two_sevenths_mul_le_eagvAlphaInf {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀)
    (hαR : α₀ * R ≤ 3 / 4) : (2 / 7 : ℝ) * α₀ ≤ eagvAlphaInf R α₀ := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨j, rfl⟩
  exact two_sevenths_mul_le_eagvAlpha hR hα₀ hαR j

/-- Strict positivity `0 < eagvAlphaInf R α₀` whenever `0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem eagvAlphaInf_pos {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4) :
    0 < eagvAlphaInf R α₀ :=
  lt_of_lt_of_le (by positivity) (two_sevenths_mul_le_eagvAlphaInf hR hα₀ hαR)

/-- Upper bound `eagvAlphaInf R α₀ ≤ α₀` when `0 ≤ R`, `0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem eagvAlphaInf_le_init {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀) (hαR : α₀ * R ≤ 3 / 4) :
    eagvAlphaInf R α₀ ≤ α₀ :=
  (eagvAlphaInf_le hR hα₀ hαR 0).trans (by rw [eagvAlpha_zero])

/-- Convergence `Tendsto (eagvAlpha R α₀) atTop (𝓝 (eagvAlphaInf R α₀))` whenever `0 ≤ R`,
`0 < α₀`, and `α₀ * R ≤ 3 / 4`. -/
theorem tendsto_eagvAlpha_eagvAlphaInf {R α₀ : ℝ} (hR : 0 ≤ R) (hα₀ : 0 < α₀)
    (hαR : α₀ * R ≤ 3 / 4) :
    Tendsto (eagvAlpha R α₀) atTop (𝓝 (eagvAlphaInf R α₀)) := by
  rw [eagvAlphaInf_def, sInf_range]
  exact tendsto_atTop_ciInf (eagvAlpha_antitone hR hα₀ hαR)
    ⟨(2 / 7 : ℝ) * α₀, Set.forall_mem_range.2 (two_sevenths_mul_le_eagvAlpha hR hα₀ hαR)⟩

end EagParameters

/-! ### Core Yoon–Ryu sum-of-squares step inequality -/

section YoonRyuSOS

/-- **Core Yoon–Ryu sum-of-squares algebraic step inequality**: in any real inner product space `Z`,
for `g₀ gHalf g₁ : Z` and scalars `αₖ βₖ Bₖ R : ℝ` with `0 < αₖ`, `0 ≤ R`, `αₖ * R < 1`,
`0 < βₖ`, `βₖ < 1`, `0 ≤ Bₖ`, and `‖g₁ - gHalf‖ ≤ αₖ * R * ‖g₀ - gHalf‖`, setting
`Aₖ = αₖ / (2 * βₖ) * Bₖ`, `Bₖ₁ = Bₖ / (1 - βₖ)`, and
`Aₖ₁ = Aₖ * (1 - αₖ^2 * R^2 - βₖ^2) / ((1 - βₖ)^2 * (1 - αₖ^2 * R^2))`,
`0 ≤ Aₖ * ‖g₀‖^2 - Aₖ₁ * ‖g₁‖^2 + αₖ * Bₖ₁ * ⟪gHalf, g₁⟫ - (αₖ * Bₖ / βₖ) * ⟪gHalf, g₀ - g₁⟫`. -/
theorem yoonRyu_sos_step_nonneg {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (g₀ gHalf g₁ : Z) {αₖ βₖ Bₖ R : ℝ} (hα : 0 < αₖ) (hR : 0 ≤ R) (hαR : αₖ * R < 1)
    (hβ0 : 0 < βₖ) (hβ1 : βₖ < 1) (hB : 0 ≤ Bₖ)
    (hlip : ‖g₁ - gHalf‖ ≤ αₖ * R * ‖g₀ - gHalf‖) :
    let Aₖ := αₖ / (2 * βₖ) * Bₖ
    let Bₖ₁ := Bₖ / (1 - βₖ)
    let Aₖ₁ := Aₖ * (1 - αₖ ^ 2 * R ^ 2 - βₖ ^ 2) /
      ((1 - βₖ) ^ 2 * (1 - αₖ ^ 2 * R ^ 2))
    0 ≤ Aₖ * ‖g₀‖ ^ 2 - Aₖ₁ * ‖g₁‖ ^ 2 + αₖ * Bₖ₁ * ⟪gHalf, g₁⟫ -
      (αₖ * Bₖ / βₖ) * ⟪gHalf, g₀ - g₁⟫ := by
  intro Aₖ Bₖ₁ Aₖ₁
  have h1β_pos : 0 < 1 - βₖ := sub_pos.2 hβ1
  have hr_nn : 0 ≤ αₖ * R := mul_nonneg hα.le hR
  set r : ℝ := αₖ ^ 2 * R ^ 2
  have hr_eq : r = (αₖ * R) ^ 2 := by ring
  have hr_lt : r < 1 := by
    rw [hr_eq]
    nlinarith
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt
  have hA_nn : 0 ≤ Aₖ := mul_nonneg (div_nonneg hα.le (by positivity)) hB
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hg1 : g₁ = gHalf := by
      have h0 : ‖g₁ - gHalf‖ ≤ 0 := by simpa using hlip
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    subst hg1
    have hcoeff_id :
        Aₖ * ‖g₀‖ ^ 2 - Aₖ₁ * ‖g₁‖ ^ 2 + αₖ * Bₖ₁ * ⟪g₁, g₁⟫ -
          (αₖ * Bₖ / βₖ) * ⟪g₁, g₀ - g₁⟫ =
        Aₖ * ‖g₀ - g₁‖ ^ 2 := by
      have hid1 : ‖g₀ - g₁‖ ^ 2 = ‖g₀‖ ^ 2 - 2 * ⟪g₀, g₁⟫ + ‖g₁‖ ^ 2 := norm_sub_sq_real g₀ g₁
      have hsym : ⟪g₁, g₀⟫ = ⟪g₀, g₁⟫ := real_inner_comm g₀ g₁
      have hself : ⟪g₁, g₁⟫ = ‖g₁‖ ^ 2 := real_inner_self_eq_norm_sq g₁
      rw [hid1, inner_sub_right, hsym, hself]
      dsimp only [Aₖ, Bₖ₁, Aₖ₁]
      rw [show αₖ ^ 2 * (0 : ℝ) ^ 2 = 0 by ring]
      field_simp [hβ0.ne', h1β_pos.ne']
      ring
    rw [hcoeff_id]
    exact mul_nonneg hA_nn (sq_nonneg _)
  · have hr_pos : 0 < r := mul_pos (sq_pos_of_pos hα) (sq_pos_of_pos hR_pos)
    set c : ℝ := (1 - βₖ - r) / ((1 - βₖ) * (1 - r))
    have hnorm_diff :
        ‖g₀ - gHalf‖ ^ 2 - (1 / r) * ‖g₁ - gHalf‖ ^ 2 +
          ((1 - r) / r) * ‖gHalf - c • g₁‖ ^ 2 =
        ‖g₀‖ ^ 2 - ((1 - r - βₖ ^ 2) / ((1 - βₖ) ^ 2 * (1 - r))) * ‖g₁‖ ^ 2 -
          2 * ⟪gHalf, g₀⟫ + (2 / (1 - βₖ)) * ⟪gHalf, g₁⟫ := by
      rw [norm_sub_sq_real g₀ gHalf, norm_sub_sq_real g₁ gHalf, norm_sub_sq_real gHalf (c • g₁),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm g₀ gHalf, real_inner_comm g₁ gHalf]
      dsimp only [c]
      field_simp [hr_pos.ne', h1r_pos.ne', h1β_pos.ne']
      ring
    have hnorm_nn :
        0 ≤ ‖g₀ - gHalf‖ ^ 2 - (1 / r) * ‖g₁ - gHalf‖ ^ 2 +
          ((1 - r) / r) * ‖gHalf - c • g₁‖ ^ 2 := by
      have hsq : ‖g₁ - gHalf‖ ^ 2 ≤ r * ‖g₀ - gHalf‖ ^ 2 := by
        have hmul_sq : ‖g₁ - gHalf‖ ^ 2 ≤ (αₖ * R * ‖g₀ - gHalf‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (g₁ - gHalf), hlip]) hlip
        linarith [show (αₖ * R * ‖g₀ - gHalf‖) ^ 2 = r * ‖g₀ - gHalf‖ ^ 2 by rw [hr_eq]; ring]
      have h1 : 0 ≤ ‖g₀ - gHalf‖ ^ 2 - (1 / r) * ‖g₁ - gHalf‖ ^ 2 := by
        have hdiv : (1 / r) * ‖g₁ - gHalf‖ ^ 2 ≤ (1 / r) * (r * ‖g₀ - gHalf‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hcancel : (1 / r) * (r * ‖g₀ - gHalf‖ ^ 2) = ‖g₀ - gHalf‖ ^ 2 := by
          field_simp [hr_pos.ne']
        linarith
      exact add_nonneg h1 (mul_nonneg (div_nonneg h1r_pos.le hr_pos.le) (sq_nonneg _))
    have hscale := mul_le_mul_of_nonneg_left (hnorm_diff ▸ hnorm_nn) hA_nn
    rw [mul_zero] at hscale
    have hexpand :
        Aₖ * (‖g₀‖ ^ 2 - ((1 - r - βₖ ^ 2) / ((1 - βₖ) ^ 2 * (1 - r))) * ‖g₁‖ ^ 2 -
          2 * ⟪gHalf, g₀⟫ + (2 / (1 - βₖ)) * ⟪gHalf, g₁⟫) =
        Aₖ * ‖g₀‖ ^ 2 - Aₖ₁ * ‖g₁‖ ^ 2 + αₖ * Bₖ₁ * ⟪gHalf, g₁⟫ -
          (αₖ * Bₖ / βₖ) * ⟪gHalf, g₀ - g₁⟫ := by
      rw [inner_sub_right]
      dsimp only [Aₖ, Bₖ₁, Aₖ₁, r]
      field_simp [hβ0.ne', h1β_pos.ne', h1r_pos.ne']
      ring
    linarith [hscale, hexpand]

end YoonRyuSOS

/-! ### Shared Young-inequality bound and Section 3 fixed-anchor EAG / EAG-V -/

section FixedAnchorEAG

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Shared Young-inequality extraction bound used in both fixed-anchor and moving-anchor
`O(1 / k^2)` rate proofs. -/
theorem young_eagv_inner_bound (k : ℕ) {αInf : ℝ} (hα : 0 < αInf) (a b : ℝ) :
    (k + 1 : ℝ) * (a * b) ≤
      αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * a ^ 2 +
        (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) * b ^ 2 := by
  have hk1_pos : (0 : ℝ) < k + 1 := by positivity
  have hk2_pos : (0 : ℝ) < k + 2 := by positivity
  have hden_pos : 0 < 4 * αInf * (k + 2 : ℝ) := by positivity
  have hsq : 0 ≤ (k + 1 : ℝ) * (αInf * (k + 2 : ℝ) * a - 2 * b) ^ 2 :=
    mul_nonneg hk1_pos.le (sq_nonneg _)
  have hid :
      (4 * αInf * (k + 2 : ℝ)) *
          (αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * a ^ 2 +
            (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) * b ^ 2 -
            (k + 1 : ℝ) * (a * b)) =
        (k + 1 : ℝ) * (αInf * (k + 2 : ℝ) * a - 2 * b) ^ 2 := by
    field_simp [hα.ne', hk2_pos.ne']
    ring
  have hmul_nn :
      0 ≤ (4 * αInf * (k + 2 : ℝ)) *
        (αInf / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * a ^ 2 +
          (k + 1 : ℝ) / (αInf * (k + 2 : ℝ)) * b ^ 2 -
          (k + 1 : ℝ) * (a * b)) := by
    rw [hid]
    exact hsq
  have hnonneg := nonneg_of_mul_nonneg_right hmul_nn hden_pos
  linarith

/-- General fixed-anchor EAG half-step
`z^{k+1/2} = z^k + β_k • (z⁰ - z^k) - α_k • G (z^k)`. -/
def eagFixedHalf (G : Z → Z) (β α : ℕ → ℝ) (z₀ : Z) (z : Z) (k : ℕ) : Z :=
  z + β k • (z₀ - z) - α k • G z

/-- Definitional unfolding of `eagFixedHalf`. -/
theorem eagFixedHalf_def (G : Z → Z) (β α : ℕ → ℝ) (z₀ z : Z) (k : ℕ) :
    eagFixedHalf G β α z₀ z k = z + β k • (z₀ - z) - α k • G z := rfl

/-- Pointwise evaluation formula for `eagFixedHalf`. -/
@[simp, grind =]
theorem eagFixedHalf_apply (G : Z → Z) (β α : ℕ → ℝ) (z₀ z : Z) (k : ℕ) :
    eagFixedHalf G β α z₀ z k = z + β k • (z₀ - z) - α k • G z := rfl

/-- General fixed-anchor EAG iterate sequence `z^k`. -/
def eagFixedIter (G : Z → Z) (β α : ℕ → ℝ) (z₀ : Z) : ℕ → Z
  | 0 => z₀
  | k + 1 =>
    let zk := eagFixedIter G β α z₀ k
    zk + β k • (z₀ - zk) - α k • G (eagFixedHalf G β α z₀ zk k)

/-- Stepwise definitional equation for `eagFixedIter`. -/
theorem eagFixedIter_def (G : Z → Z) (β α : ℕ → ℝ) (z₀ : Z) :
    ∀ k : ℕ, eagFixedIter G β α z₀ k = match k with
      | 0 => z₀
      | m + 1 =>
        let zm := eagFixedIter G β α z₀ m
        zm + β m • (z₀ - zm) - α m • G (eagFixedHalf G β α z₀ zm m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial iterate `eagFixedIter G β α z₀ 0 = z₀`. -/
@[simp, grind =]
theorem eagFixedIter_zero (G : Z → Z) (β α : ℕ → ℝ) (z₀ : Z) :
    eagFixedIter G β α z₀ 0 = z₀ := rfl

/-- Recursive iterate update for `eagFixedIter`. -/
@[simp, grind =]
theorem eagFixedIter_succ (G : Z → Z) (β α : ℕ → ℝ) (z₀ : Z) (k : ℕ) :
    eagFixedIter G β α z₀ (k + 1) =
      eagFixedIter G β α z₀ k + β k • (z₀ - eagFixedIter G β α z₀ k) -
        α k • G (eagFixedHalf G β α z₀ (eagFixedIter G β α z₀ k) k) := rfl

/-- Varying-step fixed-anchor EAG-V iterate sequence (`β_k = 1 / (k + 2)`, `α_k = eagvAlpha`). -/
def eagvFixedIter (G : Z → Z) (R α₀ : ℝ) (z₀ : Z) : ℕ → Z :=
  eagFixedIter G eagvBeta (eagvAlpha R α₀) z₀

/-- Definitional unfolding of `eagvFixedIter`. -/
theorem eagvFixedIter_def (G : Z → Z) (R α₀ : ℝ) (z₀ : Z) :
    eagvFixedIter G R α₀ z₀ = eagFixedIter G eagvBeta (eagvAlpha R α₀) z₀ := rfl

/-- Initial iterate `eagvFixedIter G R α₀ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem eagvFixedIter_zero (G : Z → Z) (R α₀ : ℝ) (z₀ : Z) :
    eagvFixedIter G R α₀ z₀ 0 = z₀ := rfl

/-- Yoon–Ryu fixed-anchor EAG Lyapunov functional
`V_k = A_k ‖G(z^k)‖² + B_k ⟪G(z^k), z^k - z⁰⟫`. -/
def eagFixedLyapunov (G : Z → Z) (A B : ℕ → ℝ) (z₀ : Z) (z : ℕ → Z) (k : ℕ) : ℝ :=
  A k * ‖G (z k)‖ ^ 2 + B k * ⟪G (z k), z k - z₀⟫

/-- Definitional unfolding of `eagFixedLyapunov`. -/
theorem eagFixedLyapunov_def (G : Z → Z) (A B : ℕ → ℝ) (z₀ : Z) (z : ℕ → Z) (k : ℕ) :
    eagFixedLyapunov G A B z₀ z k = A k * ‖G (z k)‖ ^ 2 + B k * ⟪G (z k), z k - z₀⟫ := rfl

/-- Pointwise evaluation formula for `eagFixedLyapunov`. -/
@[simp, grind =]
theorem eagFixedLyapunov_apply (G : Z → Z) (A B : ℕ → ℝ) (z₀ : Z) (z : ℕ → Z) (k : ℕ) :
    eagFixedLyapunov G A B z₀ z k = A k * ‖G (z k)‖ ^ 2 + B k * ⟪G (z k), z k - z₀⟫ := rfl

/-- Initial value `eagFixedLyapunov G A B z₀ z 0 = A 0 * ‖G (z 0)‖ ^ 2` when `z 0 = z₀`. -/
theorem eagFixedLyapunov_zero_of_eq (G : Z → Z) (A B : ℕ → ℝ) {z₀ : Z} {z : ℕ → Z}
    (hz : z 0 = z₀) :
    eagFixedLyapunov G A B z₀ z 0 = A 0 * ‖G z₀‖ ^ 2 := by
  simp [hz]

/-- One-step monotonicity of the fixed-anchor EAG Lyapunov functional for any monotone
`R`-Lipschitz operator `G : Z → Z`. -/
theorem eagFixedLyapunov_succ_le_of_monotone {G : Z → Z} {β : ℕ → ℝ} {R α₀ : ℝ} (z₀ : Z)
    (hR : 0 ≤ R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ u v : Z, ‖G u - G v‖ ≤ R * ‖u - v‖)
    (hβ : ∀ k : ℕ, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k : ℕ, eagGenAlpha β R α₀ k ∈ Set.Ioo 0 (1 / R)) (k : ℕ) :
    eagFixedLyapunov G (eagGenA β (eagGenAlpha β R α₀)) (eagGenB β) z₀
      (eagFixedIter G β (eagGenAlpha β R α₀) z₀) (k + 1) ≤
    eagFixedLyapunov G (eagGenA β (eagGenAlpha β R α₀)) (eagGenB β) z₀
      (eagFixedIter G β (eagGenAlpha β R α₀) z₀) k := by
  set α := eagGenAlpha β R α₀
  set B := eagGenB β
  set A := eagGenA β α
  set z := eagFixedIter G β α z₀
  set zk := z k
  set zHalf := eagFixedHalf G β α z₀ zk k
  set zk1 := z (k + 1)
  have hβk0 : 0 < β k := (hβ k).1
  have hβk1 : β k < 1 := (hβ k).2
  have hβk1_0 : 0 < β (k + 1) := (hβ (k + 1)).1
  have h1β_pos : 0 < 1 - β k := sub_pos.2 hβk1
  have hBk_nn : 0 ≤ B k := eagGenB_nonneg (fun j ↦ (hβ j).2) k
  have hαk_pos : 0 < α k := (hα k).1
  have hαR_lt : α k * R < 1 := by
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · simp
    · exact (lt_div_iff₀ hR_pos).1 (hα k).2
  have hr_ne : 1 - α k ^ 2 * R ^ 2 ≠ 0 := by
    have hsq : α k ^ 2 * R ^ 2 = (α k * R) ^ 2 := by ring
    nlinarith [mul_nonneg hαk_pos.le hR]
  have hzk1_eq : zk1 = zk + β k • (z₀ - zk) - α k • G zHalf := rfl
  have hdiff_half : zHalf - zk1 = α k • (G zHalf - G zk) := by
    rw [hzk1_eq]
    dsimp only [zHalf]
    rw [eagFixedHalf_apply]
    module
  have hdiff_z : zk - zk1 = β k • (zk - z₀) + α k • G zHalf := by
    rw [hzk1_eq]
    module
  have hdiff_z0 : z₀ - zk1 = (1 - β k) • (z₀ - zk) + α k • G zHalf := by
    rw [hzk1_eq]
    module
  have hlip_step : ‖G zk1 - G zHalf‖ ≤ α k * R * ‖G zk - G zHalf‖ := by
    calc ‖G zk1 - G zHalf‖
        ≤ R * ‖zk1 - zHalf‖ := hG_lip zk1 zHalf
      _ = R * ‖zHalf - zk1‖ := by rw [norm_sub_rev]
      _ = R * (α k * ‖G zHalf - G zk‖) := by
        rw [hdiff_half, norm_smul, Real.norm_of_nonneg hαk_pos.le]
      _ = α k * R * ‖G zk - G zHalf‖ := by
        rw [norm_sub_rev]
        ring
  have hsos := yoonRyu_sos_step_nonneg (G zk) (G zHalf) (G zk1)
    hαk_pos hR hαR_lt hβk0 hβk1 hBk_nn hlip_step
  have hAk1 :
      A (k + 1) =
        A k * (1 - α k ^ 2 * R ^ 2 - β k ^ 2) / ((1 - β k) ^ 2 * (1 - α k ^ 2 * R ^ 2)) :=
    eagGenA_succ_eq hβk0.ne' hβk1_0.ne' h1β_pos.ne' hr_ne
  have hBk1 : B (k + 1) = B k / (1 - β k) := eagGenB_succ β k
  have hmono_term : 0 ≤ (B k / β k) * ⟪G zk - G zk1, zk - zk1⟫ :=
    mul_nonneg (div_nonneg hBk_nn hβk0.le) (hG_mono zk zk1)
  have hin1 : ⟪G zk1, zk1 - z₀⟫ = (1 - β k) * ⟪G zk1, zk - z₀⟫ - α k * ⟪G zHalf, G zk1⟫ := by
    rw [show zk1 - z₀ = -(z₀ - zk1) by abel, hdiff_z0, inner_neg_right, inner_add_right,
      inner_smul_right, inner_smul_right,
      show z₀ - zk = -(zk - z₀) by abel, inner_neg_right, real_inner_comm (G zk1) (G zHalf)]
    ring
  have hin2 :
      ⟪G zk - G zk1, zk - zk1⟫ =
        β k * ⟪G zk, zk - z₀⟫ - β k * ⟪G zk1, zk - z₀⟫ + α k * ⟪G zHalf, G zk - G zk1⟫ := by
    rw [hdiff_z, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left,
      real_inner_comm (G zk - G zk1) (G zHalf)]
    ring
  have hB_cancel : B (k + 1) * (1 - β k) = B k := by
    rw [hBk1]
    exact div_mul_cancel₀ _ h1β_pos.ne'
  have hB_eq :
      B k / β k * (β k * ⟪G zk, zk - z₀⟫ - β k * ⟪G zk1, zk - z₀⟫ +
          α k * ⟪G zHalf, G zk - G zk1⟫) =
        B k * ⟪G zk, zk - z₀⟫ - B (k + 1) * (1 - β k) * ⟪G zk1, zk - z₀⟫ +
          (α k * B k / β k) * ⟪G zHalf, G zk - G zk1⟫ := by
    rw [hB_cancel]
    field_simp [hβk0.ne']
  have hB_eq2 : B (k + 1) * (α k * ⟪G zHalf, G zk1⟫) = α k * B (k + 1) * ⟪G zHalf, G zk1⟫ := by
    ring
  have hlin_id :
      eagFixedLyapunov G A B z₀ z k - eagFixedLyapunov G A B z₀ z (k + 1) -
          (B k / β k) * ⟪G zk - G zk1, zk - zk1⟫ =
        A k * ‖G zk‖ ^ 2 - A (k + 1) * ‖G zk1‖ ^ 2 + α k * B (k + 1) * ⟪G zHalf, G zk1⟫ -
          (α k * B k / β k) * ⟪G zHalf, G zk - G zk1⟫ := by
    rw [eagFixedLyapunov_apply, eagFixedLyapunov_apply]
    change A k * ‖G zk‖ ^ 2 + B k * ⟪G zk, zk - z₀⟫ -
        (A (k + 1) * ‖G zk1‖ ^ 2 + B (k + 1) * ⟪G zk1, zk1 - z₀⟫) -
        B k / β k * ⟪G zk - G zk1, zk - zk1⟫ = _
    rw [hin1, hin2, hB_eq, mul_sub (B (k + 1)), hB_eq2]
    ring
  have hsos' :
      0 ≤ A k * ‖G zk‖ ^ 2 - A (k + 1) * ‖G zk1‖ ^ 2 + α k * B (k + 1) * ⟪G zHalf, G zk1⟫ -
        (α k * B k / β k) * ⟪G zHalf, G zk - G zk1⟫ := by
    dsimp only at hsos
    rw [hAk1, hBk1]
    dsimp only [A]
    rw [eagGenA_apply]
    exact hsos
  linarith [hsos', hmono_term, hlin_id]

/-- **Fixed-anchor EAG Lyapunov monotonicity (operator-level)**: for any monotone `R`-Lipschitz
operator `G : Z → Z`, `β` in `(0, 1)`, and `α = eagGenAlpha β R α₀` in `(0, 1 / R)`, the
Yoon–Ryu Lyapunov functional is antitone. -/
theorem eagFixedLyapunov_antitone_of_monotone {G : Z → Z} {β : ℕ → ℝ} {R α₀ : ℝ} (z₀ : Z)
    (hR : 0 ≤ R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ u v : Z, ‖G u - G v‖ ≤ R * ‖u - v‖)
    (hβ : ∀ k : ℕ, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k : ℕ, eagGenAlpha β R α₀ k ∈ Set.Ioo 0 (1 / R)) :
    Antitone (eagFixedLyapunov G (eagGenA β (eagGenAlpha β R α₀)) (eagGenB β) z₀
      (eagFixedIter G β (eagGenAlpha β R α₀) z₀)) :=
  antitone_nat_of_succ_le (eagFixedLyapunov_succ_le_of_monotone z₀ hR hG_mono hG_lip hβ hα)

/-- **Fixed-anchor EAG Lyapunov monotonicity (saddle-function level)**: for any `R`-smooth
convex-concave function `L : WithLp 2 (X × Y) → ℝ`, `β` in `(0, 1)`, and
`α = eagGenAlpha β R α₀` in `(0, 1 / R)`, the fixed-anchor EAG Lyapunov functional is antitone. -/
theorem eagFixedLyapunov_antitone {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : WithLp 2 (X × Y) → ℝ} {β : ℕ → ℝ} {R α₀ : ℝ} (z₀ : WithLp 2 (X × Y))
    (hR : 0 ≤ R) (hL_smooth : IsSmoothSaddle R L) (hL_cc : IsConvexConcave L)
    (hβ : ∀ k : ℕ, β k ∈ Set.Ioo 0 1)
    (hα : ∀ k : ℕ, eagGenAlpha β R α₀ k ∈ Set.Ioo 0 (1 / R)) :
    Antitone (eagFixedLyapunov (saddleOp L) (eagGenA β (eagGenAlpha β R α₀)) (eagGenB β) z₀
      (eagFixedIter (saddleOp L) β (eagGenAlpha β R α₀) z₀)) :=
  eagFixedLyapunov_antitone_of_monotone z₀ hR
    (isMonotoneOperator_saddleOp hL_smooth.differentiable hL_cc)
    hL_smooth.lipschitz_saddleOp hβ hα

/-- Operator-level `O(1 / k^2)` squared-operator-norm convergence rate for fixed-anchor EAG-V. -/
theorem eagvFixedIter_convergence_rate_of_monotone {G : Z → Z} {R α₀ : ℝ} (z₀ zStar : Z)
    (hR : 0 < R) (hG_mono : IsMonotoneOperator G)
    (hG_lip : ∀ u v : Z, ‖G u - G v‖ ≤ R * ‖u - v‖) (hzStar : G zStar = 0)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (k : ℕ) :
    ‖G (eagvFixedIter G R α₀ z₀ k)‖ ^ 2 ≤
      4 * (1 + α₀ * eagvAlphaInf R α₀ * R ^ 2) / eagvAlphaInf R α₀ ^ 2 *
        (‖z₀ - zStar‖ ^ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
  have hαR : α₀ * R ≤ 3 / 4 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * R)).1 hα₀.2
    linarith
  have hα_pos : 0 < eagvAlphaInf R α₀ := eagvAlphaInf_pos hR.le hα₀.1 hαR
  have hα_le : eagvAlphaInf R α₀ ≤ eagvAlpha R α₀ k := eagvAlphaInf_le hR.le hα₀.1 hαR k
  have hV_anti :
      Antitone (eagFixedLyapunov G (eagGenA eagvBeta (eagGenAlpha eagvBeta R α₀))
        (eagGenB eagvBeta) z₀ (eagFixedIter G eagvBeta (eagGenAlpha eagvBeta R α₀) z₀)) :=
    eagFixedLyapunov_antitone_of_monotone z₀ hR.le hG_mono hG_lip eagvBeta_mem_Ioo
      (fun j ↦ by
        rw [eagGenAlpha_eagvBeta hR.le hα₀.1 hαR]
        exact eagvAlpha_mem_Ioo hR hα₀ j)
  have hVk_le_V0 :
      eagFixedLyapunov G (eagvA R α₀) eagvB z₀ (eagvFixedIter G R α₀ z₀) k ≤
        eagFixedLyapunov G (eagvA R α₀) eagvB z₀ (eagvFixedIter G R α₀ z₀) 0 := by
    have hle := hV_anti (Nat.zero_le k)
    have hαeq : eagGenAlpha eagvBeta R α₀ = eagvAlpha R α₀ :=
      funext (eagGenAlpha_eagvBeta hR.le hα₀.1 hαR)
    have hid : ∀ j : ℕ,
        eagFixedLyapunov G (eagGenA eagvBeta (eagGenAlpha eagvBeta R α₀)) (eagGenB eagvBeta) z₀
          (eagFixedIter G eagvBeta (eagGenAlpha eagvBeta R α₀) z₀) j =
        eagFixedLyapunov G (eagvA R α₀) eagvB z₀ (eagvFixedIter G R α₀ z₀) j := fun j ↦ by
      simp only [eagFixedLyapunov_apply]
      rw [hαeq, eagGenA_eagvBeta, eagGenB_eagvBeta]
      rfl
    simpa only [hid] using hle
  have hV0_ub :
      eagFixedLyapunov G (eagvA R α₀) eagvB z₀ (eagvFixedIter G R α₀ z₀) 0 ≤
        α₀ * R ^ 2 * ‖z₀ - zStar‖ ^ 2 := by
    rw [eagFixedLyapunov_zero_of_eq _ _ _ (eagvFixedIter_zero G R α₀ z₀), eagvA_zero]
    have hG0 : ‖G z₀‖ ≤ R * ‖z₀ - zStar‖ := by
      simpa only [hzStar, sub_zero] using hG_lip z₀ zStar
    have hG0_sq : ‖G z₀‖ ^ 2 ≤ (R * ‖z₀ - zStar‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (G z₀), hG0]) hG0
    have hmul := mul_le_mul_of_nonneg_left hG0_sq hα₀.1.le
    linarith [show α₀ * (R * ‖z₀ - zStar‖) ^ 2 = α₀ * R ^ 2 * ‖z₀ - zStar‖ ^ 2 by ring]
  set zk := eagvFixedIter G R α₀ z₀ k
  have hmono_k : 0 ≤ ⟪G zk, zk - zStar⟫ := by
    simpa only [hzStar, sub_zero] using hG_mono zk zStar
  have hsplit_in : ⟪G zk, zk - z₀⟫ = ⟪G zk, zk - zStar⟫ - ⟪G zk, z₀ - zStar⟫ := by
    rw [show zk - z₀ = (zk - zStar) - (z₀ - zStar) by abel, inner_sub_right]
  have hcs : ⟪G zk, z₀ - zStar⟫ ≤ ‖G zk‖ * ‖z₀ - zStar‖ := real_inner_le_norm (G zk) (z₀ - zStar)
  have hyoung := young_eagv_inner_bound k hα_pos ‖G zk‖ ‖z₀ - zStar‖
  have hk_ratio : (k + 1 : ℝ) / (eagvAlphaInf R α₀ * (k + 2 : ℝ)) ≤ 1 / eagvAlphaInf R α₀ := by
    rw [div_le_div_iff₀ (mul_pos hα_pos (by positivity)) hα_pos]
    nlinarith [hα_pos]
  have hVk_lb :
      eagvAlphaInf R α₀ / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * ‖G zk‖ ^ 2 -
          1 / eagvAlphaInf R α₀ * ‖z₀ - zStar‖ ^ 2 ≤
        eagFixedLyapunov G (eagvA R α₀) eagvB z₀ (eagvFixedIter G R α₀ z₀) k := by
    rw [eagFixedLyapunov_apply, eagvA_apply, eagvB_apply, hsplit_in]
    have hA_lb :
        eagvAlphaInf R α₀ / 2 * (k + 1 : ℝ) * (k + 2 : ℝ) ≤
          eagvAlpha R α₀ k * (k + 2 : ℝ) * (k + 1 : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hα_le
        (by positivity : 0 ≤ (k + 2 : ℝ) * (k + 1 : ℝ) / 2)
      linarith
    have hG_lb := mul_le_mul_of_nonneg_right hA_lb (sq_nonneg ‖G zk‖)
    have hB_in : 0 ≤ (k + 1 : ℝ) * ⟪G zk, zk - zStar⟫ := mul_nonneg (by positivity) hmono_k
    have hB_cs := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (k + 1 : ℝ))
    have hrem_le := mul_le_mul_of_nonneg_right hk_ratio (sq_nonneg ‖z₀ - zStar‖)
    nlinarith
  have hmain :
      eagvAlphaInf R α₀ / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) * ‖G zk‖ ^ 2 ≤
        (α₀ * R ^ 2 + 1 / eagvAlphaInf R α₀) * ‖z₀ - zStar‖ ^ 2 := by
    linarith [hVk_lb, hVk_le_V0, hV0_ub]
  have hdenom_pos : 0 < eagvAlphaInf R α₀ / 4 * (k + 1 : ℝ) * (k + 2 : ℝ) := by positivity
  have hdiv :
      ‖G zk‖ ^ 2 ≤
        (α₀ * R ^ 2 + 1 / eagvAlphaInf R α₀) * ‖z₀ - zStar‖ ^ 2 /
          (eagvAlphaInf R α₀ / 4 * (k + 1 : ℝ) * (k + 2 : ℝ)) := by
    rw [le_div_iff₀' hdenom_pos]
    exact hmain
  have hrhs_eq :
      (α₀ * R ^ 2 + 1 / eagvAlphaInf R α₀) * ‖z₀ - zStar‖ ^ 2 /
          (eagvAlphaInf R α₀ / 4 * (k + 1 : ℝ) * (k + 2 : ℝ)) =
        4 * (1 + α₀ * eagvAlphaInf R α₀ * R ^ 2) / eagvAlphaInf R α₀ ^ 2 *
          (‖z₀ - zStar‖ ^ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
    have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2_ne : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hα_pos.ne', hk1_ne, hk2_ne]
    ring
  linarith [hdiv, hrhs_eq]

/-- **Fixed-anchor EAG-V convergence rate**: for `R`-smooth convex-concave `L`, saddle point
`zStar`, `0 < R`, and `α₀ ∈ (0, 3 / (4 * R))`,
`‖saddleOp L (z^k)‖² ≤ 4 * (1 + α₀ * α∞ * R²) / α∞² * ‖z₀ - zStar‖² / ((k+1)*(k+2))`. -/
theorem eagvFixedIter_convergence_rate {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : WithLp 2 (X × Y) → ℝ} {R α₀ : ℝ}
    (z₀ zStar : WithLp 2 (X × Y)) (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L)
    (hL_cc : IsConvexConcave L) (hzStar : IsSaddlePoint L zStar)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (k : ℕ) :
    ‖saddleOp L (eagvFixedIter (saddleOp L) R α₀ z₀ k)‖ ^ 2 ≤
      4 * (1 + α₀ * eagvAlphaInf R α₀ * R ^ 2) / eagvAlphaInf R α₀ ^ 2 *
        (‖z₀ - zStar‖ ^ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ))) :=
  eagvFixedIter_convergence_rate_of_monotone z₀ zStar hR
    (isMonotoneOperator_saddleOp hL_smooth.differentiable hL_cc)
    hL_smooth.lipschitz_saddleOp
    (saddleOp_eq_zero_of_isSaddlePoint (hL_smooth.differentiable zStar) hzStar)
    hα₀ k

/-- Hamiltonian `O(1 / k^2)` convergence bound for fixed-anchor EAG-V. -/
theorem hamiltonian_eagvFixedIter_le {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : WithLp 2 (X × Y) → ℝ} {R α₀ : ℝ}
    (z₀ zStar : WithLp 2 (X × Y)) (hR : 0 < R) (hL_smooth : IsSmoothSaddle R L)
    (hL_cc : IsConvexConcave L) (hzStar : IsSaddlePoint L zStar)
    (hα₀ : α₀ ∈ Set.Ioo 0 (3 / (4 * R))) (k : ℕ) :
    hamiltonian L (eagvFixedIter (saddleOp L) R α₀ z₀ k) ≤
      4 * (1 + α₀ * eagvAlphaInf R α₀ * R ^ 2) / eagvAlphaInf R α₀ ^ 2 *
        (‖z₀ - zStar‖ ^ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
  rw [hamiltonian_eq_norm_saddleOp_sq (hL_smooth.differentiable _)]
  exact eagvFixedIter_convergence_rate z₀ zStar hR hL_smooth hL_cc hzStar hα₀ k

private def saddleRot : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun z := WithLp.toLp 2 (z.snd, -z.fst)
  map_add' _ _ := WithLp.ofLp_injective 2 (by ext <;> simp [add_comm])
  map_smul' _ _ := WithLp.ofLp_injective 2 (by ext <;> simp)
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    change ‖WithLp.toLp 2 (z.snd, -z.fst)‖ ^ 2 = ‖z‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

/-- Counterexample refuting the literal `‖∇ G(z^k)‖²` bound for fixed-anchor EAG-V: on the
`1`-smooth convex-concave function `L = almostBilinear 0` on `WithLp 2 (ℝ × ℝ)` with unique
saddle point `zStar = 0`, initial iterate `z₀ = 0`, and `α₀ = 1 / 2 ∈ Set.Ioo 0 (3 / (4 * 1))`,
every iterate stays at `0`, `fderiv ℝ (saddleOp L) 0` maps the unit vector `(0, 1)` to the unit
vector `(1, 0)` so `1 ≤ ‖fderiv ℝ (saddleOp L) (z^k)‖ ^ 2`, whereas the right-hand side is `0`. -/
theorem not_norm_fderiv_saddleOp_sq_le_eagv_bound :
    let L := almostBilinear 0
    let R : ℝ := 1
    let α₀ : ℝ := 1 / 2
    let z₀ : WithLp 2 (ℝ × ℝ) := 0
    let zStar : WithLp 2 (ℝ × ℝ) := 0
    0 < R ∧ IsSmoothSaddle R L ∧ IsConvexConcave L ∧ IsSaddlePoint L zStar ∧
      α₀ ∈ Set.Ioo 0 (3 / (4 * R)) ∧
      fderiv ℝ (saddleOp L) 0 (WithLp.toLp 2 (0, 1)) = WithLp.toLp 2 (1, 0) ∧
      ∀ k : ℕ,
        eagvFixedIter (saddleOp L) R α₀ z₀ k = 0 ∧
        1 ≤ ‖fderiv ℝ (saddleOp L) (eagvFixedIter (saddleOp L) R α₀ z₀ k)‖ ^ 2 ∧
        ¬ (‖fderiv ℝ (saddleOp L) (eagvFixedIter (saddleOp L) R α₀ z₀ k)‖ ^ 2 ≤
          4 * (1 + α₀ * eagvAlphaInf R α₀ * R ^ 2) / eagvAlphaInf R α₀ ^ 2 *
            (‖z₀ - zStar‖ ^ 2 / ((k + 1 : ℝ) * (k + 2 : ℝ)))) := by
  dsimp only
  let T : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := saddleRot.toContinuousLinearMap
  have hG_eq : saddleOp (almostBilinear 0) = ⇑T := by
    ext z; rw [saddleOp_almostBilinear]
    exact WithLp.ofLp_injective 2 (by ext <;> simp [T, saddleRot])
  have hfderiv : fderiv ℝ (saddleOp (almostBilinear 0)) 0 = T := hG_eq ▸ T.fderiv
  let u : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
  have hu_norm : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [u]
  have hTu : T u = WithLp.toLp 2 (1, 0) :=
    WithLp.ofLp_injective 2 (by ext <;> simp [T, saddleRot, u])
  have hT_ge : 1 ≤ ‖T‖ := by
    have hle := T.le_opNorm u
    have hTu_norm : ‖T u‖ = 1 := (saddleRot.norm_map u).trans hu_norm
    rwa [hTu_norm, hu_norm, mul_one] at hle
  have hiter : ∀ k : ℕ, eagvFixedIter (saddleOp (almostBilinear 0)) 1 (1 / 2) 0 k = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [eagvFixedIter_def, eagFixedIter_succ, ← eagvFixedIter_def, ih, eagFixedHalf_apply]
      simp [saddleOp_almostBilinear_zero]
  refine ⟨zero_lt_one, isSmoothSaddle_almostBilinear_zero, isConvexConcave_almostBilinear le_rfl,
    isSaddlePoint_almostBilinear_zero le_rfl, ⟨by norm_num, by norm_num⟩, hfderiv ▸ hTu, fun k ↦ ?_⟩
  have hk := hiter k
  refine ⟨hk, ?_, ?_⟩
  · rw [hk, hfderiv]; nlinarith
  · rw [hk, hfderiv]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, not_le]
    nlinarith

end FixedAnchorEAG

end Papers.arxiv_2308_12359

end
