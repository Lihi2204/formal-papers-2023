module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski,
   Agnieszka Tatarczuk, "An Improved Deterministic Algorithm for the Online Min-Sum Set Cover
   Problem", arXiv:2306.17755, https://arxiv.org/abs/2306.17755. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17755.Algorithm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Functions, Parameter Relations, and Position-Increment Lemmas

This module formalizes Section 3.2–3.3 of Basiak, Bienkowski, and Tatarczuk (`arXiv:2306.17755`):
the dyadic position decomposition `π(z) = 2^{p(z)} + q(z)`, the parameter constraints
(Fact 1, `fact:constants`), the potential functions `Φ` and `Ψ` (Equations `eq:def_phi` and
`eq:def_psi`), non-negativity (Lemma 4, `lem:non_negative`), and the single-element increment
bounds for `DLM` (Lemma 5, `lem:elem_back_change`) and `OFF` (Lemma 6, `lem:opt_increments_elems`).

## Main definitions

* `Papers.arxiv_2306_17755.binExp`, `Papers.arxiv_2306_17755.binRem`: dyadic split
  `m = 2 ^ binExp m + binRem m` with `binRem m < 2 ^ binExp m`.
* `Papers.arxiv_2306_17755.PotentialParams`, `Papers.arxiv_2306_17755.canonicalKappa`,
  `Papers.arxiv_2306_17755.canonicalParams`: valid potential parameter tuples `(α, β, γ, κ)` and
  the paper's canonical choice (Fact 1).
* `Papers.arxiv_2306_17755.phiVal`, `Papers.arxiv_2306_17755.psiVal`,
  `Papers.arxiv_2306_17755.phiElem`, `Papers.arxiv_2306_17755.psiElem`,
  `Papers.arxiv_2306_17755.phi`, `Papers.arxiv_2306_17755.psi`: element and total potentials.
* `Papers.arxiv_2306_17755.IsSafe`: safety predicate `p(w) ≤ p*(w) + κ - 1`.

## Main results

* `Papers.arxiv_2306_17755.canonicalParams`: Fact 1 (`fact:constants`).
* `Papers.arxiv_2306_17755.phiElem_nonneg`, `Papers.arxiv_2306_17755.psiElem_nonneg`,
  `Papers.arxiv_2306_17755.phi_nonneg`, `Papers.arxiv_2306_17755.psi_nonneg`:
  Lemma 4 (`lem:non_negative`).
* `Papers.arxiv_2306_17755.elem_back_change_safe`,
  `Papers.arxiv_2306_17755.elem_back_change_unsafe`: Lemma 5 (`lem:elem_back_change`).
* `Papers.arxiv_2306_17755.opt_increments_elems`: Lemma 6 (`lem:opt_increments_elems`).
* `Papers.arxiv_2306_17755.phi_init_same_eq_zero`,
  `Papers.arxiv_2306_17755.psi_init_same_eq_zero`,
  `Papers.arxiv_2306_17755.phi_add_psi_init_le`: initial potential values and universal upper
  bound.
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.ListUpdate

/-! ### Dyadic decomposition `m = 2 ^ p + q` -/

/-- Dyadic exponent `p(m) = ⌊log₂ m⌋` for positive integer positions `m`. -/
@[expose]
def binExp (m : ℕ) : ℕ :=
  Nat.log 2 m

/-- Dyadic remainder `q(m) = m - 2 ^ p(m)` satisfying `0 ≤ q(m) < 2 ^ p(m)` for `m ≥ 1`. -/
@[expose]
def binRem (m : ℕ) : ℕ :=
  m - 2 ^ Nat.log 2 m

/-- For `m ≥ 1`, `2 ^ binExp m ≤ m`. -/
theorem pow_binExp_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ binExp m ≤ m :=
  Nat.pow_log_le_self 2 (by omega)

/-- For every `m`, `m < 2 ^ (binExp m + 1)`. -/
theorem lt_pow_succ_binExp (m : ℕ) : m < 2 ^ (binExp m + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) m

/-- For `m ≥ 1`, `2 ^ binExp m + binRem m = m`. -/
theorem pow_binExp_add_binRem {m : ℕ} (hm : 1 ≤ m) : 2 ^ binExp m + binRem m = m := by
  have hle := pow_binExp_le hm
  simp only [binExp, binRem] at hle ⊢
  omega

/-- For `m ≥ 1`, `binRem m < 2 ^ binExp m`. -/
theorem binRem_lt_pow_binExp {m : ℕ} (hm : 1 ≤ m) : binRem m < 2 ^ binExp m := by
  have hlt := lt_pow_succ_binExp m
  have hsum := pow_binExp_add_binRem hm
  rw [pow_succ'] at hlt
  omega

/-- For every `m`, `binRem m ≤ m`. -/
theorem binRem_le_self (m : ℕ) : binRem m ≤ m :=
  Nat.sub_le _ _

@[simp]
theorem binExp_one : binExp 1 = 0 := by
  simp only [binExp, Nat.log_one_right]

@[simp]
theorem binRem_one : binRem 1 = 0 := by
  simp only [binRem, Nat.log_one_right, pow_zero, Nat.sub_self]

/-- `binExp` is monotone. -/
theorem binExp_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : binExp m₁ ≤ binExp m₂ :=
  Nat.log_mono_right h

/-- Dyadic behavior when incrementing a positive position `m` by `1`: either `p` stays constant
and `q` increments by `1`, or `q = 2^p - 1`, `p` increments by `1`, and `q'` resets to `0`. -/
theorem binExp_succ_cases {m : ℕ} (hm : 1 ≤ m) :
    (binExp (m + 1) = binExp m ∧ binRem (m + 1) = binRem m + 1) ∨
      (binExp (m + 1) = binExp m + 1 ∧ binRem (m + 1) = 0 ∧ binRem m + 1 = 2 ^ binExp m) := by
  have hsum := pow_binExp_add_binRem hm
  have hlt := binRem_lt_pow_binExp hm
  by_cases hfull : binRem m + 1 = 2 ^ binExp m
  · right
    have hm1 : m + 1 = 2 ^ (binExp m + 1) := by
      rw [pow_succ']
      omega
    have hexp : binExp (m + 1) = binExp m + 1 := by
      rw [binExp, hm1, Nat.log_pow (by norm_num)]
    refine ⟨hexp, ?_, hfull⟩
    simp only [binRem]
    change (m + 1) - 2 ^ binExp (m + 1) = 0
    rw [hexp, hm1, Nat.sub_self]
  · left
    have hlt2 : m + 1 < 2 ^ (binExp m + 1) := by
      rw [pow_succ']
      omega
    have hexp : binExp (m + 1) = binExp m := by
      refine le_antisymm ?_ (binExp_mono (Nat.le_succ m))
      have hlog : Nat.log 2 (m + 1) < binExp m + 1 :=
        Nat.log_lt_of_lt_pow (by omega) hlt2
      simp only [binExp] at hlog ⊢
      omega
    refine ⟨hexp, ?_⟩
    have hsum1 := pow_binExp_add_binRem (by omega : 1 ≤ m + 1)
    rw [hexp] at hsum1
    omega

/-! ### Potential parameters and Fact 1 (`fact:constants`) -/

/-- Potential function parameters `(α, β, γ, κ)` satisfying the four relations of Fact 1
(`fact:constants`). -/
@[ext]
structure PotentialParams (r : ℕ) where
  /-- Linear budget weight in the low-exponent branch of `Φ`. -/
  α : ℝ
  /-- Linear position weight in the high-exponent branch of `Φ` and in `Ψ`. -/
  β : ℝ
  /-- Budget credit weight in the high-exponent branch of `Φ`. -/
  γ : ℝ
  /-- Exponent threshold `κ`. -/
  κ : ℕ
  /-- `α ≥ 2`. -/
  hα : 2 ≤ α
  /-- `γ ≥ (3 + α) * r`. -/
  hγ : (3 + α) * (r : ℝ) ≤ γ
  /-- `β ≥ 3 + α + (3 / 2) * γ`. -/
  hβ : 3 + α + (3 / 2 : ℝ) * γ ≤ β
  /-- `2 ^ κ ≥ 6 * β`. -/
  hκ : 6 * β ≤ (2 : ℝ) ^ κ

namespace PotentialParams

variable {r : ℕ} (P : PotentialParams r)

/-- `0 ≤ P.α`. -/
theorem α_nonneg : 0 ≤ P.α := by linarith [P.hα]

/-- `0 ≤ P.γ`. -/
theorem γ_nonneg : 0 ≤ P.γ := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h3a : (0 : ℝ) ≤ 3 + P.α := by linarith [P.hα]
  nlinarith [P.hγ]

/-- `5 ≤ P.β`. -/
theorem five_le_β : 5 ≤ P.β := by
  linarith [P.hα, P.hβ, P.γ_nonneg]

/-- `0 ≤ P.β`. -/
theorem β_nonneg : 0 ≤ P.β := by linarith [P.five_le_β]

/-- `1 ≤ P.κ` (in fact `2 ^ P.κ ≥ 30`). -/
theorem one_le_κ : 1 ≤ P.κ := by
  by_contra h
  have h0 : P.κ = 0 := by omega
  have hbound := P.hκ
  rw [h0, pow_zero] at hbound
  linarith [P.five_le_β]

end PotentialParams

/-- Canonical exponent threshold `κ = ⌈log₂(6β)⌉ = ⌈log₂(45r + 30)⌉` (Fact 1). -/
@[expose]
def canonicalKappa (r : ℕ) : ℕ :=
  Nat.clog 2 (45 * r + 30)

/-- **Fact 1 (`fact:constants`)**: The canonical parameter choice `α = 2`, `γ = 5r`,
`β = 7.5r + 5`, `κ = ⌈log₂(6β)⌉ = canonicalKappa r` satisfies all four inequalities of Fact 1. -/
noncomputable def canonicalParams (r : ℕ) : PotentialParams r where
  α := 2
  β := (15 / 2 : ℝ) * (r : ℝ) + 5
  γ := 5 * (r : ℝ)
  κ := canonicalKappa r
  hα := le_refl 2
  hγ := by ring_nf; exact le_refl _
  hβ := by ring_nf; exact le_refl _
  hκ := by
    have hnat : 45 * r + 30 ≤ 2 ^ canonicalKappa r :=
      Nat.le_pow_clog (by norm_num) (45 * r + 30)
    have hreal : ((45 * r + 30 : ℕ) : ℝ) ≤ ((2 ^ canonicalKappa r : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith

/-- `(canonicalParams r).α = 2`. -/
theorem canonicalParams_α (r : ℕ) : (canonicalParams r).α = 2 := by rfl

/-- `(canonicalParams r).β = 15 / 2 * r + 5`. -/
theorem canonicalParams_β (r : ℕ) : (canonicalParams r).β = (15 / 2 : ℝ) * (r : ℝ) + 5 := by rfl

/-- `(canonicalParams r).γ = 5 * r`. -/
theorem canonicalParams_γ (r : ℕ) : (canonicalParams r).γ = 5 * (r : ℝ) := by rfl

/-- `(canonicalParams r).κ = canonicalKappa r`. -/
theorem canonicalParams_κ (r : ℕ) : (canonicalParams r).κ = canonicalKappa r := by rfl

/-- Explicit upper bound `2 ^ canonicalKappa r < 90 r + 60`. -/
theorem two_pow_canonicalKappa_lt (r : ℕ) :
    2 ^ canonicalKappa r < 90 * r + 60 := by
  rw [canonicalKappa]
  have hgt : 1 < 45 * r + 30 := by omega
  have hpos : 0 < Nat.clog 2 (45 * r + 30) := Nat.clog_pos (by norm_num) hgt
  have hlt : 2 ^ (Nat.clog 2 (45 * r + 30) - 1) < 45 * r + 30 :=
    Nat.pow_pred_clog_lt_self 2 hgt
  generalize Nat.clog 2 (45 * r + 30) = k at hpos hlt ⊢
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [Nat.succ_sub_one] at hlt
  rw [pow_succ']
  omega

/-! ### Element potentials `Φ_z`, `Ψ_z` and total potentials `Φ`, `Ψ` -/

/-- Element potential `Φ_z` as a function of `DLM` position `m`, `OFF` position `mStar`, and
budget `bw` (Equation `eq:def_phi`). -/
@[expose]
noncomputable def phiVal {r : ℕ} (P : PotentialParams r) (m mStar : ℕ) (bw : ℚ) : ℝ :=
  if binExp m ≤ binExp mStar + P.κ then
    P.α * (bw : ℝ)
  else
    P.β * (m : ℝ) - P.γ * (bw : ℝ)

/-- Low-exponent branch of `phiVal`. -/
theorem phiVal_of_le {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} (bw : ℚ)
    (h : binExp m ≤ binExp mStar + P.κ) :
    phiVal P m mStar bw = P.α * (bw : ℝ) := by
  simp only [phiVal, h, ↓reduceIte]

/-- High-exponent branch of `phiVal`. -/
theorem phiVal_of_gt {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} (bw : ℚ)
    (h : binExp mStar + P.κ < binExp m) :
    phiVal P m mStar bw = P.β * (m : ℝ) - P.γ * (bw : ℝ) := by
  simp only [phiVal, not_le.2 h, ↓reduceIte]

/-- At position `1` with zero budget, `phiVal P 1 mStar 0 = 0`. -/
@[simp]
theorem phiVal_one_zero {r : ℕ} (P : PotentialParams r) (mStar : ℕ) :
    phiVal P 1 mStar 0 = 0 := by
  rw [phiVal_of_le P 0 (by simp only [binExp_one, Nat.zero_le]), Rat.cast_zero, mul_zero]

/-- Element potential `Ψ_z` as a function of `DLM` position `m` and `OFF` position `mStar`
(Equation `eq:def_psi`). -/
@[expose]
noncomputable def psiVal {r : ℕ} (P : PotentialParams r) (m mStar : ℕ) : ℝ :=
  if binExp m < binExp mStar + P.κ then
    0
  else
    2 * P.β * (binRem m : ℝ)

/-- Low-exponent branch of `psiVal`. -/
theorem psiVal_of_lt {r : ℕ} (P : PotentialParams r) {m mStar : ℕ}
    (h : binExp m < binExp mStar + P.κ) :
    psiVal P m mStar = 0 := by
  simp only [psiVal, h, ↓reduceIte]

/-- High-exponent branch of `psiVal`. -/
theorem psiVal_of_ge {r : ℕ} (P : PotentialParams r) {m mStar : ℕ}
    (h : binExp mStar + P.κ ≤ binExp m) :
    psiVal P m mStar = 2 * P.β * (binRem m : ℝ) := by
  simp only [psiVal, not_lt.2 h, ↓reduceIte]

/-- At position `1`, `psiVal P 1 mStar = 0`. -/
@[simp]
theorem psiVal_one {r : ℕ} (P : PotentialParams r) (mStar : ℕ) :
    psiVal P 1 mStar = 0 := by
  simp only [psiVal, binExp_one, binRem_one, Nat.cast_zero, mul_zero, ite_self]

/-- Element potential `Φ_z` for element `z` with `DLM` list `l`, `OFF` list `lOff`, and budgets
`b`. -/
@[expose]
noncomputable def phiElem {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (b : α → ℚ) (z : α) : ℝ :=
  phiVal P (pos l z) (pos lOff z) (b z)

/-- Evaluation of `phiElem` in terms of `phiVal`. -/
theorem phiElem_eq_phiVal {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (b : α → ℚ) (z : α) :
    phiElem P l lOff b z = phiVal P (pos l z) (pos lOff z) (b z) := rfl

/-- Change in `phiElem` when element `z`'s budget increases by `δ` at fixed positions. -/
theorem phiElem_budget_add_sub {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) {b₁ b₂ : α → ℚ} {z : α} {δ : ℝ} (hb : (b₂ z : ℝ) = (b₁ z : ℝ) + δ) :
    phiElem P l lOff b₂ z - phiElem P l lOff b₁ z =
      if binExp (pos l z) ≤ binExp (pos lOff z) + P.κ then P.α * δ else -P.γ * δ := by
  simp only [phiElem, phiVal, hb]
  split_ifs <;> ring

/-- Element potential `Ψ_z` for element `z` with `DLM` list `l` and `OFF` list `lOff`. -/
@[expose]
noncomputable def psiElem {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (z : α) : ℝ :=
  psiVal P (pos l z) (pos lOff z)

/-- Evaluation of `psiElem` in terms of `psiVal`. -/
theorem psiElem_eq_psiVal {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (z : α) :
    psiElem P l lOff z = psiVal P (pos l z) (pos lOff z) := rfl

/-- Total potential `Φ = ∑_{z ∈ α} Φ_z`. -/
@[expose]
noncomputable def phi {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (b : α → ℚ) : ℝ :=
  ∑ z : α, phiElem P l lOff b z

/-- Difference of total `Φ` potentials decomposes pointwise over elements. -/
theorem phi_sub_eq_sum {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l₁ l₂ lOff₁ lOff₂ : List α) (b₁ b₂ : α → ℚ) :
    phi P l₁ lOff₁ b₁ - phi P l₂ lOff₂ b₂ =
      ∑ z : α, (phiElem P l₁ lOff₁ b₁ z - phiElem P l₂ lOff₂ b₂ z) := by
  simp only [phi, Finset.sum_sub_distrib]

/-- Total potential `Ψ = ∑_{z ∈ α} Ψ_z`. -/
@[expose]
noncomputable def psi {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) : ℝ :=
  ∑ z : α, psiElem P l lOff z

/-- Difference of total `Ψ` potentials decomposes pointwise over elements. -/
theorem psi_sub_eq_sum {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l₁ l₂ lOff₁ lOff₂ : List α) :
    psi P l₁ lOff₁ - psi P l₂ lOff₂ =
      ∑ z : α, (psiElem P l₁ lOff₁ z - psiElem P l₂ lOff₂ z) := by
  simp only [psi, Finset.sum_sub_distrib]

/-- Safety predicate (Section 3.3): `w` is *safe* if `p(w) ≤ p*(w) + κ - 1` (equivalently
`binExp (pos l w) < binExp (pos lOff w) + P.κ`). -/
@[expose]
def IsSafe {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (w : α) : Prop :=
  binExp (pos l w) < binExp (pos lOff w) + P.κ

/-- Characterization of `IsSafe` in terms of binary exponents of positions. -/
theorem isSafe_iff {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (w : α) :
    IsSafe P l lOff w ↔ binExp (pos l w) < binExp (pos lOff w) + P.κ := Iff.rfl

/-! ### Lemma 4 (`lem:non_negative`) -/

/-- **Lemma 4 (numeric `Φ`, `lem:non_negative`)**: `phiVal P m mStar bw ≥ 0` whenever
`0 ≤ bw ≤ (3/2) * m`. -/
theorem phiVal_nonneg {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} {bw : ℚ}
    (hb0 : 0 ≤ bw) (hble : bw ≤ (3 / 2 : ℚ) * m) :
    0 ≤ phiVal P m mStar bw := by
  have hb0R : (0 : ℝ) ≤ (bw : ℝ) := by exact_mod_cast hb0
  have hbleR : (bw : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hble
    push_cast at h
    exact h
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  simp only [phiVal]
  split_ifs
  · exact mul_nonneg P.α_nonneg hb0R
  · have hγ := P.γ_nonneg
    have hβ := P.hβ
    have hα := P.hα
    nlinarith

/-- **Lemma 4 (numeric `Ψ`, `lem:non_negative`)**: `psiVal P m mStar ≥ 0` unconditionally. -/
theorem psiVal_nonneg {r : ℕ} (P : PotentialParams r) (m mStar : ℕ) :
    0 ≤ psiVal P m mStar := by
  simp only [psiVal]
  split_ifs
  · exact le_refl 0
  · have hβ := P.β_nonneg
    have hq : (0 : ℝ) ≤ (binRem m : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Lemma 4 (`Φ_z ≥ 0`, `lem:non_negative`)**: Under `BudgetLtThreeHalvesPos st`,
`phiElem P st.list lOff st.budget z ≥ 0`. -/
theorem phiElem_nonneg {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    {st : DLMState α} (hb : BudgetLtThreeHalvesPos st) (lOff : List α) (z : α) :
    0 ≤ phiElem P st.list lOff st.budget z :=
  phiVal_nonneg P (hb.nonneg z) (le_of_lt (hb.lt_three_halves z))

/-- **Lemma 4 (`Ψ_z ≥ 0`, `lem:non_negative`)**: `psiElem P l lOff z ≥ 0` unconditionally. -/
theorem psiElem_nonneg {α : Type} [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) (z : α) : 0 ≤ psiElem P l lOff z :=
  psiVal_nonneg P (pos l z) (pos lOff z)

/-- **Lemma 4 (total `Φ ≥ 0`, `lem:non_negative`)**. -/
theorem phi_nonneg {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    {st : DLMState α} (hb : BudgetLtThreeHalvesPos st) (lOff : List α) :
    0 ≤ phi P st.list lOff st.budget :=
  Finset.sum_nonneg fun z _ => phiElem_nonneg P hb lOff z

/-- **Lemma 4 (total `Ψ ≥ 0`, `lem:non_negative`)**. -/
theorem psi_nonneg {α : Type} [Fintype α] [DecidableEq α] {r : ℕ} (P : PotentialParams r)
    (l lOff : List α) : 0 ≤ psi P l lOff :=
  Finset.sum_nonneg fun z _ => psiElem_nonneg P l lOff z

/-! ### Lemma 5 (`lem:elem_back_change`) -/

/-- **Lemma 5 (safe case, `lem:elem_back_change`)**: If `w` is safe (`p(w) < p*(w) + κ`) before
its `DLM` position increments by `1`, then `ΔΦ_w + ΔΨ_w ≤ 0`. -/
theorem elem_back_change_safe {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} {bw : ℚ}
    (hm : 1 ≤ m) (hsafe : binExp m < binExp mStar + P.κ) :
    (phiVal P (m + 1) mStar bw - phiVal P m mStar bw) +
      (psiVal P (m + 1) mStar - psiVal P m mStar) ≤ 0 := by
  rcases binExp_succ_cases hm with ⟨hp, hq⟩ | ⟨hp, hq0, _⟩
  · simp only [phiVal, psiVal]
    split_ifs <;> try omega
    linarith
  · simp only [phiVal, psiVal, hq0, Nat.cast_zero, mul_zero, ite_self]
    split_ifs <;> try omega
    linarith

/-- **Lemma 5 (unsafe / general case, `lem:elem_back_change`)**: When the `DLM` position of an
element `w` with `0 ≤ b(w)` increments by `1`, `ΔΦ_w + ΔΨ_w ≤ 3 * β`. -/
theorem elem_back_change_unsafe {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} {bw : ℚ}
    (hm : 1 ≤ m) (hb0 : 0 ≤ bw) :
    (phiVal P (m + 1) mStar bw - phiVal P m mStar bw) +
      (psiVal P (m + 1) mStar - psiVal P m mStar) ≤ 3 * P.β := by
  by_cases hsafe : binExp m < binExp mStar + P.κ
  · have h0 := elem_back_change_safe (mStar := mStar) (bw := bw) P hm hsafe
    linarith [P.β_nonneg]
  · push Not at hsafe
    have hb0R : (0 : ℝ) ≤ (bw : ℝ) := by exact_mod_cast hb0
    have hα := P.α_nonneg
    have hβ := P.β_nonneg
    have hγ := P.γ_nonneg
    rcases binExp_succ_cases hm with ⟨hp, hq⟩ | ⟨hp, hq0, hqfull⟩
    · -- Subcase: p(m + 1) = p(m), q(m + 1) = q(m) + 1
      simp only [phiVal, psiVal, hq, Nat.cast_add, Nat.cast_one]
      split_ifs <;> try omega
      · linarith
      · linarith
    · -- Subcase: p(m + 1) = p(m) + 1, q(m + 1) = 0, q(m) + 1 = 2 ^ p(m)
      have hm1 : m + 1 = 2 * 2 ^ binExp m := by
        have hsum := pow_binExp_add_binRem hm
        omega
      have hm1R : (m : ℝ) + 1 = 2 * (2 ^ binExp m : ℝ) := by
        have h : ((m + 1 : ℕ) : ℝ) = ((2 * 2 ^ binExp m : ℕ) : ℝ) := by exact_mod_cast hm1
        push_cast at h
        exact h
      have hqR : (binRem m : ℝ) + 1 = (2 ^ binExp m : ℝ) := by
        have h : ((binRem m + 1 : ℕ) : ℝ) = ((2 ^ binExp m : ℕ) : ℝ) := by exact_mod_cast hqfull
        push_cast at h
        exact h
      have hαb : 0 ≤ P.α * (bw : ℝ) := mul_nonneg hα hb0R
      have hγb : 0 ≤ P.γ * (bw : ℝ) := mul_nonneg hγ hb0R
      have hq0R : (0 : ℝ) ≤ (binRem m : ℝ) := Nat.cast_nonneg _
      simp only [phiVal, psiVal, hq0, Nat.cast_zero, mul_zero, Nat.cast_add, Nat.cast_one]
      split_ifs <;> try omega
      · nlinarith
      · nlinarith

/-! ### Lemma 6 (`lem:opt_increments_elems`) -/

/-- **Lemma 6 (`ΔΦ_w ≤ 0`, `lem:opt_increments_elems`)**: When the `OFF` position of an element
`w` with `0 ≤ b(w) ≤ π(w)` increments by `1`, `ΔΦ_w ≤ 0`. -/
theorem opt_increments_phiVal {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} {bw : ℚ}
    (hb0 : 0 ≤ bw) (hble : bw ≤ m) :
    phiVal P m (mStar + 1) bw - phiVal P m mStar bw ≤ 0 := by
  have hb0R : (0 : ℝ) ≤ (bw : ℝ) := by exact_mod_cast hb0
  have hbleR : (bw : ℝ) ≤ (m : ℝ) := by exact_mod_cast hble
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmono : binExp mStar ≤ binExp (mStar + 1) := binExp_mono (Nat.le_succ mStar)
  simp only [phiVal]
  split_ifs with h1 h2 h2
  · linarith
  · have hα := P.α_nonneg
    have hγ := P.γ_nonneg
    have hβ := P.hβ
    nlinarith
  · omega
  · linarith

/-- **Lemma 6 (`ΔΨ_w ≤ 0`, `lem:opt_increments_elems`)**: When the `OFF` position of an element
`w` increments by `1`, `ΔΨ_w ≤ 0`. -/
theorem opt_increments_psiVal {r : ℕ} (P : PotentialParams r) (m mStar : ℕ) :
    psiVal P m (mStar + 1) - psiVal P m mStar ≤ 0 := by
  have hmono : binExp mStar ≤ binExp (mStar + 1) := binExp_mono (Nat.le_succ mStar)
  simp only [psiVal]
  split_ifs with h1 h2 h2
  · linarith
  · have hβ := P.β_nonneg
    have hq : (0 : ℝ) ≤ (binRem m : ℝ) := Nat.cast_nonneg _
    nlinarith
  · omega
  · linarith

/-- **Lemma 6 (combined, `lem:opt_increments_elems`)**: Incrementing the `OFF` position of `w`
by `1` (under `0 ≤ b(w) ≤ π(w)`) yields `ΔΦ_w ≤ 0` and `ΔΨ_w ≤ 0`. -/
theorem opt_increments_elems {r : ℕ} (P : PotentialParams r) {m mStar : ℕ} {bw : ℚ}
    (hb0 : 0 ≤ bw) (hble : bw ≤ m) :
    phiVal P m (mStar + 1) bw - phiVal P m mStar bw ≤ 0 ∧
      psiVal P m (mStar + 1) - psiVal P m mStar ≤ 0 :=
  ⟨opt_increments_phiVal P hb0 hble, opt_increments_psiVal P m mStar⟩

/-! ### Initial potential values -/

/-- When `DLM` and `OFF` start from the same list `l₀` and zero budgets, `Φ^0 = 0`. -/
theorem phi_init_same_eq_zero {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}
    (P : PotentialParams r) (l₀ : List α) :
    phi P l₀ l₀ (DLMState.init l₀).budget = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have hle : binExp (pos l₀ z) ≤ binExp (pos l₀ z) + P.κ := Nat.le_add_right _ _
  simp only [phiElem, phiVal, DLMState.init_budget, hle, ↓reduceIte, Rat.cast_zero, mul_zero]

/-- When `DLM` and `OFF` start from the same list `l₀`, `Ψ^0 = 0`. -/
theorem psi_init_same_eq_zero {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}
    (P : PotentialParams r) (l₀ : List α) :
    psi P l₀ l₀ = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  have hlt : binExp (pos l₀ z) < binExp (pos l₀ z) + P.κ :=
    Nat.lt_add_of_pos_right P.one_le_κ
  simp only [psiElem, psiVal, hlt, ↓reduceIte]

/-- Universal upper bound on the initial potential `Φ^0 + Ψ^0` for arbitrary initial lists `l₀`
and `lOff` (with zero initial budgets): `Φ^0 + Ψ^0 ≤ 3 β * n(n+1)/2`, independent of `l₀` and
`lOff`. -/
theorem phi_add_psi_init_le {α : Type} [Fintype α] [DecidableEq α] {r : ℕ}
    (P : PotentialParams r) {l₀ : List α} (hl₀ : IsArrangement l₀) (lOff : List α) :
    phi P l₀ lOff (DLMState.init l₀).budget + psi P l₀ lOff ≤
      3 * P.β * ((Fintype.card α * (Fintype.card α + 1) : ℕ) : ℝ) / 2 := by
  have hβ := P.β_nonneg
  have hpt : ∀ z : α,
      phiElem P l₀ lOff (DLMState.init l₀).budget z + psiElem P l₀ lOff z ≤
        3 * P.β * (pos l₀ z : ℝ) := by
    intro z
    have hp0 : (0 : ℝ) ≤ (pos l₀ z : ℝ) := Nat.cast_nonneg _
    have hqle : (binRem (pos l₀ z) : ℝ) ≤ (pos l₀ z : ℝ) := by
      exact_mod_cast binRem_le_self (pos l₀ z)
    have hphi : phiElem P l₀ lOff (DLMState.init l₀).budget z ≤ P.β * (pos l₀ z : ℝ) := by
      simp only [phiElem, phiVal, DLMState.init_budget, Rat.cast_zero, mul_zero, sub_zero]
      split_ifs
      · exact mul_nonneg hβ hp0
      · exact le_refl _
    have hpsi : psiElem P l₀ lOff z ≤ 2 * P.β * (pos l₀ z : ℝ) := by
      simp only [psiElem, psiVal]
      split_ifs
      · nlinarith
      · nlinarith
    linarith
  have hsum :
      phi P l₀ lOff (DLMState.init l₀).budget + psi P l₀ lOff ≤
        3 * P.β * (∑ z : α, (pos l₀ z : ℝ)) := by
    rw [phi, psi, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hpt z
  have htwo : 2 * (∑ z : α, (pos l₀ z : ℝ)) =
      ((Fintype.card α * (Fintype.card α + 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_two, ← Nat.cast_mul, two_mul_sum_pos hl₀]
  have hhalf : (∑ z : α, (pos l₀ z : ℝ)) =
      ((Fintype.card α * (Fintype.card α + 1) : ℕ) : ℝ) / 2 := by linarith
  rw [hhalf] at hsum
  nlinarith

end Papers.arxiv_2306_17755
