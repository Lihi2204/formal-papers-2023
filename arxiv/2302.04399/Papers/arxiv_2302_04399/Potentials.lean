module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2302_04399.Defs

/-!
# Hyperbolic Cosine Potential Functions and Basic Properties

This module formalizes the per-bin and aggregate exponential and hyperbolic cosine potential
functions `Φ`, `Ψ`, and `Γ` (Section 3, equation (2), lines 445–454) of Dimitrios Los and Thomas
Sauerwald, *Balanced Allocations in Batches: The Tower of Two Choices* (`arXiv:2302.04399`), along
with their foundational algebraic and analytic properties under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.04399».phiBin`,
  `Papers.«arxiv-2302.04399».psiBin`,
  `Papers.«arxiv-2302.04399».gammaBin`,
  `Papers.«arxiv-2302.04399».phiPotential`,
  `Papers.«arxiv-2302.04399».psiPotential`,
  `Papers.«arxiv-2302.04399».gammaPotential`: per-bin and aggregate exponential and hyperbolic
  cosine potentials.
* `Papers.«arxiv-2302.04399».gammaBin_mono_gamma`,
  `Papers.«arxiv-2302.04399».gammaPotential_mono_gamma`,
  `Papers.«arxiv-2302.04399».abs_le_log_div_of_gammaPotential_le`,
  `Papers.«arxiv-2302.04399».gap_le_log_div_of_gammaPotential_le`,
  `Papers.«arxiv-2302.04399».card_ge_le_phiPotential_mul_exp_neg`,
  `Papers.«arxiv-2302.04399».card_ge_le_gammaPotential_mul_exp_neg`: positivity, sorting
  invariance, smoothing-parameter monotonicity, load/gap extraction, bin-count Markov bounds,
  continuity, measurability, and integrability lemmas.

## Source correspondence

* `main.tex`, Section 3, equation (2) (lines 445–454): `phiBin`,
  `psiBin`, `gammaBin`, `phiPotential`, `psiPotential`, `gammaPotential`, and basic potential
  properties.

## Formalization notes

None.
-/

public noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators

namespace Papers.arxiv_2302_04399

/-! ### Hyperbolic Cosine Potential Definitions and Basic Properties -/

/-- The per-bin overload exponential potential `Φ_i(γ) = e^{γ y_i}` (Section 3, lines 447–451). -/
@[expose]
def phiBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (γ * y i)

theorem phiBin_def {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    phiBin γ y = fun i ↦ Real.exp (γ * y i) :=
  rfl

@[simp, grind =]
theorem phiBin_apply {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    phiBin γ y i = Real.exp (γ * y i) :=
  rfl

/-- The per-bin underload exponential potential `Ψ_i(γ) = e^{-γ y_i}`
(Section 3, lines 447–451). -/
@[expose]
def psiBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (-γ * y i)

theorem psiBin_def {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    psiBin γ y = fun i ↦ Real.exp (-γ * y i) :=
  rfl

@[simp, grind =]
theorem psiBin_apply {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    psiBin γ y i = Real.exp (-γ * y i) :=
  rfl

/-- The per-bin hyperbolic cosine potential `Γ_i(γ) = Φ_i(γ) + Ψ_i(γ) = e^{γ y_i} + e^{-γ y_i}`
(Section 3, line 451). -/
@[expose]
def gammaBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  phiBin γ y i + psiBin γ y i

theorem gammaBin_def {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    gammaBin γ y = fun i ↦ phiBin γ y i + psiBin γ y i :=
  rfl

@[simp, grind =]
theorem gammaBin_apply {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gammaBin γ y i = Real.exp (γ * y i) + Real.exp (-γ * y i) :=
  rfl

theorem gammaBin_eq_add {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gammaBin γ y i = phiBin γ y i + psiBin γ y i :=
  rfl

/-- The overload potential `Φ(γ) = ∑_{i=1}^n e^{γ y_i}` (Section 3, equation (2), line 447). -/
@[expose]
def phiPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, phiBin γ y i

theorem phiPotential_def {n : ℕ} :
    phiPotential (n := n) = fun γ y ↦ ∑ i : Fin n, phiBin γ y i :=
  rfl

@[simp, grind =]
theorem phiPotential_apply {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    phiPotential γ y = ∑ i : Fin n, Real.exp (γ * y i) :=
  rfl

theorem phiPotential_eq_sum_phiBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    phiPotential γ y = ∑ i : Fin n, phiBin γ y i :=
  rfl

/-- The underload potential `Ψ(γ) = ∑_{i=1}^n e^{-γ y_i}` (Section 3, equation (2), line 447). -/
@[expose]
def psiPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, psiBin γ y i

theorem psiPotential_def {n : ℕ} :
    psiPotential (n := n) = fun γ y ↦ ∑ i : Fin n, psiBin γ y i :=
  rfl

@[simp, grind =]
theorem psiPotential_apply {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    psiPotential γ y = ∑ i : Fin n, Real.exp (-γ * y i) :=
  rfl

theorem psiPotential_eq_sum_psiBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    psiPotential γ y = ∑ i : Fin n, psiBin γ y i :=
  rfl

/-- The hyperbolic cosine potential `Γ(γ) = Φ(γ) + Ψ(γ) = ∑_{i=1}^n (e^{γ y_i} + e^{-γ y_i})`
(Section 3, equation (2), line 447). -/
@[expose]
def gammaPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) : ℝ :=
  phiPotential γ y + psiPotential γ y

theorem gammaPotential_def {n : ℕ} :
    gammaPotential (n := n) = fun γ y ↦ phiPotential γ y + psiPotential γ y :=
  rfl

@[simp, grind =]
theorem gammaPotential_apply {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    gammaPotential γ y =
      (∑ i : Fin n, Real.exp (γ * y i)) + ∑ i : Fin n, Real.exp (-γ * y i) :=
  rfl

theorem gammaPotential_eq_add {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    gammaPotential γ y = phiPotential γ y + psiPotential γ y :=
  rfl

theorem gammaPotential_eq_sum_gammaBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    gammaPotential γ y = ∑ i : Fin n, gammaBin γ y i := by
  simp [sum_add_distrib]

theorem phiBin_pos {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 < phiBin γ y i :=
  Real.exp_pos _

theorem phiBin_nonneg {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 ≤ phiBin γ y i :=
  (phiBin_pos γ y i).le

theorem psiBin_pos {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 < psiBin γ y i :=
  Real.exp_pos _

theorem psiBin_nonneg {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 ≤ psiBin γ y i :=
  (psiBin_pos γ y i).le

theorem gammaBin_pos {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 < gammaBin γ y i :=
  add_pos (phiBin_pos γ y i) (psiBin_pos γ y i)

theorem gammaBin_nonneg {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    0 ≤ gammaBin γ y i :=
  (gammaBin_pos γ y i).le

theorem two_le_gammaBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    2 ≤ gammaBin γ y i := by
  simp only [gammaBin_apply, neg_mul]
  have hprod : Real.exp (γ * y i) * Real.exp (-(γ * y i)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp (γ * y i) - 1) ^ 2 * Real.exp (-(γ * y i)) :=
    mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  nlinarith

theorem phiPotential_nonneg {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    0 ≤ phiPotential γ y := by
  rw [phiPotential_eq_sum_phiBin]
  exact sum_nonneg fun i _ ↦ phiBin_nonneg γ y i

theorem psiPotential_nonneg {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    0 ≤ psiPotential γ y := by
  rw [psiPotential_eq_sum_psiBin]
  exact sum_nonneg fun i _ ↦ psiBin_nonneg γ y i

theorem gammaPotential_nonneg {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    0 ≤ gammaPotential γ y :=
  add_nonneg (phiPotential_nonneg γ y) (psiPotential_nonneg γ y)

theorem phiBin_le_phiPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    phiBin γ y i ≤ phiPotential γ y := by
  rw [phiPotential_eq_sum_phiBin]
  exact single_le_sum (fun j _ ↦ phiBin_nonneg γ y j) (Finset.mem_univ i)

theorem psiBin_le_psiPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    psiBin γ y i ≤ psiPotential γ y := by
  rw [psiPotential_eq_sum_psiBin]
  exact single_le_sum (fun j _ ↦ psiBin_nonneg γ y j) (Finset.mem_univ i)

theorem gammaBin_le_gammaPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gammaBin γ y i ≤ gammaPotential γ y := by
  rw [gammaPotential_eq_sum_gammaBin]
  exact single_le_sum (fun j _ ↦ gammaBin_nonneg γ y j) (Finset.mem_univ i)

theorem phiPotential_le_gammaPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    phiPotential γ y ≤ gammaPotential γ y := by
  rw [gammaPotential_eq_add]
  linarith [psiPotential_nonneg γ y]

theorem psiPotential_le_gammaPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    psiPotential γ y ≤ gammaPotential γ y := by
  rw [gammaPotential_eq_add]
  linarith [phiPotential_nonneg γ y]

theorem two_mul_le_gammaPotential {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    2 * (n : ℝ) ≤ gammaPotential γ y := by
  rw [gammaPotential_eq_sum_gammaBin]
  calc
    2 * (n : ℝ) = ∑ _i : Fin n, (2 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, gammaBin γ y i := sum_le_sum fun i _ ↦ two_le_gammaBin γ y i

theorem phiPotential_zero {n : ℕ} (γ : ℝ) :
    phiPotential γ (0 : Fin n → ℝ) = (n : ℝ) := by
  simp

theorem psiPotential_zero {n : ℕ} (γ : ℝ) :
    psiPotential γ (0 : Fin n → ℝ) = (n : ℝ) := by
  simp

theorem gammaPotential_zero {n : ℕ} (γ : ℝ) :
    gammaPotential γ (0 : Fin n → ℝ) = 2 * (n : ℝ) := by
  simp [two_mul]

theorem antitone_phiBin {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {y : Fin n → ℝ} (hy : Antitone y) :
    Antitone (phiBin γ y) := fun _ _ hij ↦
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hy hij) hγ)

theorem monotone_psiBin {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {y : Fin n → ℝ} (hy : Antitone y) :
    Monotone (psiBin γ y) := fun _ _ hij ↦ by
  simp only [psiBin_apply, neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hy hij) hγ))

theorem phiPotential_sortDesc {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    phiPotential γ (sortDesc y) = phiPotential γ y := by
  simp only [phiPotential_apply]
  exact sum_comp_sortDesc (fun v ↦ Real.exp (γ * v)) y

theorem psiPotential_sortDesc {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    psiPotential γ (sortDesc y) = psiPotential γ y := by
  simp only [psiPotential_apply]
  exact sum_comp_sortDesc (fun v ↦ Real.exp (-γ * v)) y

theorem gammaPotential_sortDesc {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) :
    gammaPotential γ (sortDesc y) = gammaPotential γ y := by
  rw [gammaPotential_eq_add, gammaPotential_eq_add, phiPotential_sortDesc, psiPotential_sortDesc]

theorem phiPotential_batchSortedUpdate {n b : ℕ} (γ : ℝ) (y : Fin n → ℝ)
    (bins : Fin b → Fin n) (weights : Fin b → ℝ) (r : ℕ) :
    phiPotential γ (batchSortedUpdate y bins weights r) =
      phiPotential γ (batchRawUpdate y bins weights r) := by
  rw [batchSortedUpdate_def, phiPotential_sortDesc]

theorem psiPotential_batchSortedUpdate {n b : ℕ} (γ : ℝ) (y : Fin n → ℝ)
    (bins : Fin b → Fin n) (weights : Fin b → ℝ) (r : ℕ) :
    psiPotential γ (batchSortedUpdate y bins weights r) =
      psiPotential γ (batchRawUpdate y bins weights r) := by
  rw [batchSortedUpdate_def, psiPotential_sortDesc]

theorem gammaPotential_batchSortedUpdate {n b : ℕ} (γ : ℝ) (y : Fin n → ℝ)
    (bins : Fin b → Fin n) (weights : Fin b → ℝ) (r : ℕ) :
    gammaPotential γ (batchSortedUpdate y bins weights r) =
      gammaPotential γ (batchRawUpdate y bins weights r) := by
  rw [batchSortedUpdate_def, gammaPotential_sortDesc]

private lemma gammaBin_eq_abs {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gammaBin γ y i = Real.exp (γ * |y i|) + Real.exp (-(γ * |y i|)) := by
  simp only [gammaBin_apply, neg_mul]
  rcases le_or_gt 0 (y i) with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, mul_neg, neg_neg, add_comm]

theorem gammaBin_mono_gamma {n : ℕ} {γ₁ γ₂ : ℝ} (h0 : 0 ≤ γ₂) (hle : γ₂ ≤ γ₁)
    (y : Fin n → ℝ) (i : Fin n) :
    gammaBin γ₂ y i ≤ gammaBin γ₁ y i := by
  rw [gammaBin_eq_abs γ₂ y i, gammaBin_eq_abs γ₁ y i]
  set a : ℝ := γ₂ * |y i|
  set b : ℝ := γ₁ * |y i|
  have ha0 : 0 ≤ a := mul_nonneg h0 (abs_nonneg _)
  have hab : a ≤ b := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-(a + b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : 0 ≤ (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hexp_ab : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add, neg_add]
  have h_inv_a : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_inv_b : Real.exp b * Real.exp (-b) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) := by
    rw [hexp_ab]
    calc
      (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a))
        = Real.exp b - Real.exp (-a) * (Real.exp b * Real.exp (-b)) - Real.exp a +
            (Real.exp a * Real.exp (-a)) * Real.exp (-b) := by
          rw [h_inv_a, h_inv_b]; ring
      _ = (Real.exp b - Real.exp a) * (1 - Real.exp (-a) * Real.exp (-b)) := by ring
  linarith

theorem gammaPotential_mono_gamma {n : ℕ} {γ₁ γ₂ : ℝ} (h0 : 0 ≤ γ₂) (hle : γ₂ ≤ γ₁)
    (y : Fin n → ℝ) :
    gammaPotential γ₂ y ≤ gammaPotential γ₁ y := by
  rw [gammaPotential_eq_sum_gammaBin, gammaPotential_eq_sum_gammaBin]
  exact sum_le_sum fun i _ ↦ gammaBin_mono_gamma h0 hle y i

theorem exp_mul_abs_le_gammaBin {n : ℕ} (γ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    Real.exp (γ * |y i|) ≤ gammaBin γ y i := by
  rw [gammaBin_eq_abs]
  linarith [Real.exp_pos (-(γ * |y i|))]

theorem abs_le_log_div_of_gammaPotential_le {n : ℕ} {γ M : ℝ} {y : Fin n → ℝ}
    (hγ : 0 < γ) (hM : gammaPotential γ y ≤ M) (i : Fin n) :
    |y i| ≤ Real.log M / γ := by
  have hexp_le : Real.exp (γ * |y i|) ≤ M :=
    (exp_mul_abs_le_gammaBin γ y i).trans ((gammaBin_le_gammaPotential γ y i).trans hM)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, ← le_div_iff₀' hγ] at hlog
  exact hlog

theorem gap_le_log_div_of_gammaPotential_le {n : ℕ} (hn : 1 ≤ n) {γ M : ℝ} {x : Fin n → ℝ}
    (hγ : 0 < γ) (hM : gammaPotential γ (sortedNormalizedLoad x) ≤ M) :
    gap x ≤ Real.log M / γ := by
  have hn0 : 0 < n := by omega
  rw [gap_eq_sortedNormalizedLoad_zero hn0 x]
  exact (le_abs_self _).trans
    (abs_le_log_div_of_gammaPotential_le hγ hM ⟨0, hn0⟩)

theorem card_ge_le_phiPotential_mul_exp_neg {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (y : Fin n → ℝ) (z : ℝ) :
    ((Finset.univ.filter (fun i : Fin n ↦ z ≤ y i)).card : ℝ) ≤
      phiPotential γ y * Real.exp (-γ * z) := by
  let S := Finset.univ.filter (fun i : Fin n ↦ z ≤ y i)
  have hle : (S.card : ℝ) * Real.exp (γ * z) ≤ phiPotential γ y := by
    rw [phiPotential_eq_sum_phiBin]
    calc
      (S.card : ℝ) * Real.exp (γ * z)
        = ∑ _i ∈ S, Real.exp (γ * z) := by simp
      _ ≤ ∑ i ∈ S, phiBin γ y i := sum_le_sum fun i hi ↦ by
          simp only [S, mem_filter, Finset.mem_univ, true_and] at hi
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hγ)
      _ ≤ ∑ i : Fin n, phiBin γ y i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ phiBin_nonneg γ y i
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-γ * z))
  rwa [mul_assoc, ← Real.exp_add, show γ * z + -γ * z = 0 by ring, Real.exp_zero, mul_one] at hmul

theorem card_ge_le_gammaPotential_mul_exp_neg {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (y : Fin n → ℝ) (z : ℝ) :
    ((Finset.univ.filter (fun i : Fin n ↦ z ≤ y i)).card : ℝ) ≤
      gammaPotential γ y * Real.exp (-γ * z) :=
  (card_ge_le_phiPotential_mul_exp_neg hγ y z).trans
    (mul_le_mul_of_nonneg_right (phiPotential_le_gammaPotential γ y) (Real.exp_nonneg _))

theorem continuous_phiBin {n : ℕ} (γ : ℝ) (i : Fin n) :
    Continuous (fun y : Fin n → ℝ ↦ phiBin γ y i) := by
  simp only [phiBin_apply]
  fun_prop

theorem continuous_psiBin {n : ℕ} (γ : ℝ) (i : Fin n) :
    Continuous (fun y : Fin n → ℝ ↦ psiBin γ y i) := by
  simp only [psiBin_apply]
  fun_prop

theorem continuous_gammaBin {n : ℕ} (γ : ℝ) (i : Fin n) :
    Continuous (fun y : Fin n → ℝ ↦ gammaBin γ y i) :=
  (continuous_phiBin γ i).add (continuous_psiBin γ i)

theorem continuous_phiPotential {n : ℕ} (γ : ℝ) :
    Continuous (phiPotential (n := n) γ) := by
  rw [show phiPotential (n := n) γ = fun y ↦ ∑ i : Fin n, Real.exp (γ * y i) from
    funext (phiPotential_apply γ)]
  fun_prop

theorem continuous_psiPotential {n : ℕ} (γ : ℝ) :
    Continuous (psiPotential (n := n) γ) := by
  rw [show psiPotential (n := n) γ = fun y ↦ ∑ i : Fin n, Real.exp (-γ * y i) from
    funext (psiPotential_apply γ)]
  fun_prop

theorem continuous_gammaPotential {n : ℕ} (γ : ℝ) :
    Continuous (gammaPotential (n := n) γ) :=
  (continuous_phiPotential γ).add (continuous_psiPotential γ)

theorem measurable_phiBin {n : ℕ} (γ : ℝ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ phiBin γ y i) :=
  (continuous_phiBin γ i).measurable

theorem measurable_psiBin {n : ℕ} (γ : ℝ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ psiBin γ y i) :=
  (continuous_psiBin γ i).measurable

theorem measurable_gammaBin {n : ℕ} (γ : ℝ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ gammaBin γ y i) :=
  (continuous_gammaBin γ i).measurable

theorem measurable_phiPotential {n : ℕ} (γ : ℝ) :
    Measurable (phiPotential (n := n) γ) :=
  (continuous_phiPotential γ).measurable

theorem measurable_psiPotential {n : ℕ} (γ : ℝ) :
    Measurable (psiPotential (n := n) γ) :=
  (continuous_psiPotential γ).measurable

theorem measurable_gammaPotential {n : ℕ} (γ : ℝ) :
    Measurable (gammaPotential (n := n) γ) :=
  (continuous_gammaPotential γ).measurable

theorem integrable_phiBin_of_integrable_gammaPotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {γ : ℝ} {z : Ω → Fin n → ℝ}
    (hz : Measurable z) (hInt : Integrable (fun ω ↦ gammaPotential γ (z ω)) P) (i : Fin n) :
    Integrable (fun ω ↦ phiBin γ (z ω) i) P := by
  refine hInt.mono' ((measurable_phiBin γ i).comp hz).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (phiBin_nonneg γ (z ω) i)]
  exact (phiBin_le_phiPotential γ (z ω) i).trans (phiPotential_le_gammaPotential γ (z ω))

theorem integrable_psiBin_of_integrable_gammaPotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {γ : ℝ} {z : Ω → Fin n → ℝ}
    (hz : Measurable z) (hInt : Integrable (fun ω ↦ gammaPotential γ (z ω)) P) (i : Fin n) :
    Integrable (fun ω ↦ psiBin γ (z ω) i) P := by
  refine hInt.mono' ((measurable_psiBin γ i).comp hz).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (psiBin_nonneg γ (z ω) i)]
  exact (psiBin_le_psiPotential γ (z ω) i).trans (psiPotential_le_gammaPotential γ (z ω))

theorem integrable_phiPotential_of_integrable_gammaPotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {γ : ℝ} {z : Ω → Fin n → ℝ}
    (hz : Measurable z) (hInt : Integrable (fun ω ↦ gammaPotential γ (z ω)) P) :
    Integrable (fun ω ↦ phiPotential γ (z ω)) P := by
  simp only [phiPotential_eq_sum_phiBin]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_phiBin_of_integrable_gammaPotential hz hInt i

theorem integrable_psiPotential_of_integrable_gammaPotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {γ : ℝ} {z : Ω → Fin n → ℝ}
    (hz : Measurable z) (hInt : Integrable (fun ω ↦ gammaPotential γ (z ω)) P) :
    Integrable (fun ω ↦ psiPotential γ (z ω)) P := by
  simp only [psiPotential_eq_sum_psiBin]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_psiBin_of_integrable_gammaPotential hz hInt i

end Papers.arxiv_2302_04399
