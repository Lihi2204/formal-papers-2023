module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Zaborniak, Ulrike Stege, "Discrete
   quadratic model QUBO solution landscapes", arXiv:2305.00568,
   https://arxiv.org/abs/2305.00568. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QUBO-Encoded Discrete Quadratic Models

This module defines the mathematical objects of Sections 2 and 3 of
*Discrete quadratic model QUBO solution landscapes* by Tristan Zaborniak and Ulrike Stege
(`arXiv:2305.00568`):

- Discrete quadratic models (`DQM`) on `k` discrete variables with `l` states each (Eqs. 1–3).
- Strict (and weak) 1-local Hamming minima (`IsHammingLocalMin`, `IsWeakHammingLocalMin`) on
  binary spaces `ι → Bool` using `Mathlib.InformationTheory.Hamming.hammingDist` (Section 3,
  line 232).
- Generic penalized QUBO objective functions `quboEnergy` and exact global-minimum penalty
  thresholds `gammaStar` (Eq. 8–9) and `gammaDagger` (Section 3, line 236).
- One-hot QUBO encodings (`OHVec`, `ohCost`, `ohPenalty`, `ohEnergy`, `IsOHValid`, `ohEncode`;
  Section 2.1, Eqs. 4–5).
- Domain-wall QUBO encodings (`DWVec`, `dwSubvar`, `dwCost`, `dwPenalty`, `dwEnergy`,
  `IsDWValid`, `dwEncode`, `dwDomainWalls`; Section 2.2, Eqs. 6–7).
-/

public section

namespace Papers.arxiv_2305_00568

open Finset Function
open scoped BigOperators

/-! ### Boolean-to-real conversion -/

/-- Numerical value `0` or `1` in `ℝ` of a binary variable `b : Bool`. -/
@[expose] def bitVal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bitVal_false : bitVal false = 0 := rfl

@[simp] theorem bitVal_true : bitVal true = 1 := rfl

@[simp] theorem bitVal_sq (b : Bool) : bitVal b ^ 2 = bitVal b := by
  cases b <;> norm_num

@[simp] theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by
  cases b <;> norm_num

theorem bitVal_nonneg (b : Bool) : 0 ≤ bitVal b := by
  cases b <;> norm_num

theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> norm_num

@[simp] theorem bitVal_not (b : Bool) : bitVal (!b) = 1 - bitVal b := by
  cases b <;> norm_num

theorem bitVal_eq_toNat (b : Bool) : bitVal b = (b.toNat : ℝ) := by
  cases b <;> norm_num

/-! ### Hamming-1 local minima -/

/-- A binary vector `x : ι → Bool` is a (strict) 1-local minimum of `f` if `f x < f y` for all
1-local Hamming neighbors `y` (`hammingDist x y = 1`), matching `arXiv:2305.00568` Section 3
(`main.tex:232`). -/
def IsHammingLocalMin {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) : Prop :=
  ∀ y : ι → Bool, hammingDist x y = 1 → f x < f y

/-- A binary vector `x : ι → Bool` is a weak (non-strict) 1-local minimum of `f` if `f x ≤ f y`
for all 1-local Hamming neighbors `y` (`hammingDist x y = 1`). -/
def IsWeakHammingLocalMin {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) : Prop :=
  ∀ y : ι → Bool, hammingDist x y = 1 → f x ≤ f y

theorem isHammingLocalMin_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} {x : ι → Bool} :
    IsHammingLocalMin f x ↔ ∀ y : ι → Bool, hammingDist x y = 1 → f x < f y :=
  Iff.rfl

theorem isWeakHammingLocalMin_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} {x : ι → Bool} :
    IsWeakHammingLocalMin f x ↔ ∀ y : ι → Bool, hammingDist x y = 1 → f x ≤ f y :=
  Iff.rfl

/-- Strict 1-local minimum characterized by single-bit flips `Function.update x i (!x i)`. -/
theorem isHammingLocalMin_iff_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x : ι → Bool} :
    IsHammingLocalMin f x ↔ ∀ i : ι, f x < f (update x i (!x i)) := by
  constructor
  · intro h i
    exact h (update x i (!x i)) (hammingDist_update_of_ne (by simp))
  · intro h y hy
    obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.mp hy
    have hy' : update x i (!x i) = y := update_not_eq_of_hammingDist_le_one (le_of_eq hy) hi
    rw [← hy']
    exact h i

/-- Weak 1-local minimum characterized by single-bit flips `Function.update x i (!x i)`. -/
theorem isWeakHammingLocalMin_iff_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x : ι → Bool} :
    IsWeakHammingLocalMin f x ↔ ∀ i : ι, f x ≤ f (update x i (!x i)) := by
  constructor
  · intro h i
    exact h (update x i (!x i)) (hammingDist_update_of_ne (by simp))
  · intro h y hy
    obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.mp hy
    have hy' : update x i (!x i) = y := update_not_eq_of_hammingDist_le_one (le_of_eq hy) hi
    rw [← hy']
    exact h i

theorem IsHammingLocalMin.toWeak {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} {x : ι → Bool}
    (h : IsHammingLocalMin f x) : IsWeakHammingLocalMin f x :=
  fun y hy ↦ le_of_lt (h y hy)

theorem not_isHammingLocalMin_of_lt {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    {x y : ι → Bool} (hxy : hammingDist x y = 1) (hlt : f y < f x) :
    ¬IsHammingLocalMin f x :=
  fun h ↦ not_lt_of_gt hlt (h y hxy)

theorem not_isWeakHammingLocalMin_of_lt {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    {x y : ι → Bool} (hxy : hammingDist x y = 1) (hlt : f y < f x) :
    ¬IsWeakHammingLocalMin f x :=
  fun h ↦ not_le_of_gt hlt (h y hxy)

/-! ### Discrete quadratic models (DQMs) -/

/-- A discrete quadratic model (DQM) over `k` discrete variables, each taking `l` values,
parametrized by its interaction tensor `C_{(i, j, α, β)}` (Eq. 3 of `arXiv:2305.00568`). -/
@[ext]
structure DQM (k l : ℕ) where
  /-- Linear (when `i = j` and `α = β`) and quadratic interaction coefficients
  `C_{(i, j, α, β)}`. -/
  coeff : Fin k → Fin k → Fin l → Fin l → ℝ

/-- A DQM is in standard form (corresponding directly to Eq. 1) if `C_{(i, j, α, β)} = 0`
whenever `i < j`, and intra-register terms `i = j` are purely diagonal (`α = β`). -/
def DQM.IsStandard {k l : ℕ} (M : DQM k l) : Prop :=
  (∀ i j α β, i < j → M.coeff i j α β = 0) ∧
    (∀ i α β, α ≠ β → M.coeff i i α β = 0)

theorem DQM.isStandard_iff {k l : ℕ} {M : DQM k l} :
    M.IsStandard ↔
      (∀ i j α β, i < j → M.coeff i j α β = 0) ∧
        (∀ i α β, α ≠ β → M.coeff i i α β = 0) :=
  Iff.rfl

/-- The DQM objective value `H_{DQM}(d) = ∑_{i ≥ j} C_{(i, j, d_i, d_j)}` on a discrete
assignment `d : Fin k → Fin l` (Eq. 3). -/
def dqmEval {k l : ℕ} (M : DQM k l) (d : Fin k → Fin l) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if j ≤ i then M.coeff i j (d i) (d j) else 0

/-- Construct a purely diagonal DQM (single-variable linear terms only) from weights
`w : Fin k → Fin l → ℝ`. -/
def DQM.ofDiagonal {k l : ℕ} (w : Fin k → Fin l → ℝ) : DQM k l where
  coeff i j α β := if i = j ∧ α = β then w i α else 0

theorem DQM.ofDiagonal_coeff {k l : ℕ} (w : Fin k → Fin l → ℝ)
    (i j : Fin k) (α β : Fin l) :
    (DQM.ofDiagonal w).coeff i j α β = if i = j ∧ α = β then w i α else 0 := by
  rfl

theorem DQM.ofDiagonal_isStandard {k l : ℕ} (w : Fin k → Fin l → ℝ) :
    (DQM.ofDiagonal w).IsStandard := by
  refine ⟨fun i j α β hij ↦ ?_, fun i α β hαβ ↦ ?_⟩
  · simp [DQM.ofDiagonal_coeff, ne_of_lt hij]
  · simp [DQM.ofDiagonal_coeff, hαβ]

/-! ### Generic penalized QUBO objective and global-minimum threshold `γ*` -/

/-- Penalized QUBO objective `f(x) = c(x) + γ · p(x)` (Eq. 8). -/
@[expose] def quboEnergy {ι : Type*} (c p : (ι → Bool) → ℝ) (γ : ℝ) (x : ι → Bool) : ℝ :=
  c x + γ * p x

/-- Finset of valid solutions `{x | p x = 0}` for a penalty function `p`. -/
noncomputable def validFinset {ι : Type*} [Fintype ι] (p : (ι → Bool) → ℝ) :
    Finset (ι → Bool) := by
  classical exact Finset.univ.filter fun x ↦ p x = 0

/-- Finset of invalid solutions `{x | p x ≠ 0}` for a penalty function `p`. -/
noncomputable def invalidFinset {ι : Type*} [Fintype ι] (p : (ι → Bool) → ℝ) :
    Finset (ι → Bool) := by
  classical exact Finset.univ.filter fun x ↦ p x ≠ 0

theorem mem_validFinset {ι : Type*} [Fintype ι] {p : (ι → Bool) → ℝ} {x : ι → Bool} :
    x ∈ validFinset p ↔ p x = 0 := by
  classical simp [validFinset]

theorem mem_invalidFinset {ι : Type*} [Fintype ι] {p : (ι → Bool) → ℝ} {x : ι → Bool} :
    x ∈ invalidFinset p ↔ p x ≠ 0 := by
  classical simp [invalidFinset]

/-- Minimum cost `c(x*) = min_{x ∈ S} c(x)` attained over valid solutions. -/
noncomputable def optValidCost {ι : Type*} [Fintype ι] (c p : (ι → Bool) → ℝ)
    (hVal : (validFinset p).Nonempty) : ℝ :=
  (validFinset p).inf' hVal c

theorem optValidCost_le {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hVal : (validFinset p).Nonempty) {x : ι → Bool} (hx : p x = 0) :
    optValidCost c p hVal ≤ c x :=
  Finset.inf'_le c (mem_validFinset.mpr hx)

theorem exists_optValid {ι : Type*} [Fintype ι] (c p : (ι → Bool) → ℝ)
    (hVal : (validFinset p).Nonempty) :
    ∃ x : ι → Bool, p x = 0 ∧ c x = optValidCost c p hVal := by
  obtain ⟨x, hx, hcx⟩ := Finset.exists_mem_eq_inf' hVal c
  exact ⟨x, mem_validFinset.mp hx, hcx.symm⟩

theorem optValidCost_eq_of_bounds {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hVal : (validFinset p).Nonempty) {v : ℝ}
    (hle : ∀ x : ι → Bool, p x = 0 → v ≤ c x)
    (hex : ∃ x : ι → Bool, p x = 0 ∧ c x = v) :
    optValidCost c p hVal = v := by
  apply le_antisymm
  · rcases hex with ⟨x, hx, hcx⟩
    rw [← hcx]
    exact optValidCost_le hVal hx
  · rw [optValidCost, Finset.le_inf'_iff]
    intro x hx
    exact hle x (mem_validFinset.mp hx)

/-- The global-minimum penalty threshold `γ* = max_{x' ∈ S'} (c(x*) - c(x')) / p(x')` (Eq. 9). -/
noncomputable def gammaStar {ι : Type*} [Fintype ι] (c p : (ι → Bool) → ℝ)
    (hVal : (validFinset p).Nonempty) (hInv : (invalidFinset p).Nonempty) : ℝ :=
  (invalidFinset p).sup' hInv fun x' ↦ (optValidCost c p hVal - c x') / p x'

theorem gammaStar_eq_of_bounds {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hVal : (validFinset p).Nonempty) (hInv : (invalidFinset p).Nonempty) {v : ℝ}
    (hle : ∀ x' : ι → Bool, p x' ≠ 0 → (optValidCost c p hVal - c x') / p x' ≤ v)
    (hex : ∃ x' : ι → Bool, p x' ≠ 0 ∧ (optValidCost c p hVal - c x') / p x' = v) :
    gammaStar c p hVal hInv = v := by
  apply le_antisymm
  · rw [gammaStar, Finset.sup'_le_iff]
    intro x' hx'
    exact hle x' (mem_invalidFinset.mp hx')
  · rcases hex with ⟨x', hx', hval⟩
    rw [← hval]
    exact Finset.le_sup' (f := fun x' ↦ (optValidCost c p hVal - c x') / p x')
      (mem_invalidFinset.mpr hx')

/-- Exact characterization of `γ > γ*`: every invalid solution has strictly higher energy than
the optimal valid energy `c(x*)` (Eq. 9). -/
theorem gammaStar_lt_iff {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hVal : (validFinset p).Nonempty)
    (hInv : (invalidFinset p).Nonempty) {γ : ℝ} :
    gammaStar c p hVal hInv < γ ↔
      ∀ x' : ι → Bool, p x' ≠ 0 → optValidCost c p hVal < quboEnergy c p γ x' := by
  rw [gammaStar, Finset.sup'_lt_iff]
  constructor
  · intro h x' hx'
    have hpos : 0 < p x' := lt_of_le_of_ne (hp x') (Ne.symm hx')
    have hlt := h x' (mem_invalidFinset.mpr hx')
    have hmul : optValidCost c p hVal - c x' < γ * p x' := (div_lt_iff₀ hpos).mp hlt
    dsimp [quboEnergy]
    linarith
  · intro h x' hx'
    have hx'ne : p x' ≠ 0 := mem_invalidFinset.mp hx'
    have hpos : 0 < p x' := lt_of_le_of_ne (hp x') (Ne.symm hx'ne)
    have hlt := h x' hx'ne
    rw [div_lt_iff₀ hpos]
    dsimp [quboEnergy] at hlt
    linarith

/-- For `γ > γ*`, any optimal valid solution `x*` is a global minimum of `f(x) = c(x) + γ p(x)`
and strictly beats every invalid solution. -/
theorem quboEnergy_optValid_le_of_gt_gammaStar {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hVal : (validFinset p).Nonempty)
    (hInv : (invalidFinset p).Nonempty) {xStar : ι → Bool}
    (hxVal : p xStar = 0) (hxOpt : c xStar = optValidCost c p hVal)
    {γ : ℝ} (hγ : gammaStar c p hVal hInv < γ) :
    (∀ x : ι → Bool, quboEnergy c p γ xStar ≤ quboEnergy c p γ x) ∧
      (∀ x' : ι → Bool, p x' ≠ 0 → quboEnergy c p γ xStar < quboEnergy c p γ x') := by
  have hstrict : ∀ x' : ι → Bool, p x' ≠ 0 → quboEnergy c p γ xStar < quboEnergy c p γ x' := by
    intro x' hx'
    have h1 := (gammaStar_lt_iff hp hVal hInv).mp hγ x' hx'
    simpa [quboEnergy, hxVal, hxOpt] using h1
  refine ⟨fun x ↦ ?_, hstrict⟩
  by_cases hx : p x = 0
  · simp only [quboEnergy, hxVal, hx, mul_zero, add_zero, hxOpt]
    exact optValidCost_le hVal hx
  · exact le_of_lt (hstrict x hx)

/-- If `γ < γ*`, then some invalid solution achieves strictly lower energy than `c(x*)`. -/
theorem exists_invalid_lt_of_lt_gammaStar {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hVal : (validFinset p).Nonempty)
    (hInv : (invalidFinset p).Nonempty) {γ : ℝ} (hγ : γ < gammaStar c p hVal hInv) :
    ∃ x' : ι → Bool, p x' ≠ 0 ∧ quboEnergy c p γ x' < optValidCost c p hVal := by
  by_contra h
  push Not at h
  have hle : gammaStar c p hVal hInv ≤ γ := by
    rw [gammaStar, Finset.sup'_le_iff]
    intro x' hx'
    have hx'ne : p x' ≠ 0 := mem_invalidFinset.mp hx'
    have hpos : 0 < p x' := lt_of_le_of_ne (hp x') (Ne.symm hx'ne)
    have hge := h x' hx'ne
    rw [div_le_iff₀ hpos]
    dsimp [quboEnergy] at hge
    linarith
  linarith

/-- Threshold `γ† = max_{x ∈ S, x' ∈ S'} (c(x) - c(x')) / p(x')` above which every valid solution
has strictly lower energy than every invalid solution (Section 3, line 236). -/
noncomputable def gammaDagger {ι : Type*} [Fintype ι] (c p : (ι → Bool) → ℝ)
    (hVal : (validFinset p).Nonempty) (hInv : (invalidFinset p).Nonempty) : ℝ :=
  (validFinset p).sup' hVal fun x ↦
    (invalidFinset p).sup' hInv fun x' ↦ (c x - c x') / p x'

theorem gammaDagger_lt_iff {ι : Type*} [Fintype ι] {c p : (ι → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hVal : (validFinset p).Nonempty)
    (hInv : (invalidFinset p).Nonempty) {γ : ℝ} :
    gammaDagger c p hVal hInv < γ ↔
      ∀ x : ι → Bool, p x = 0 → ∀ x' : ι → Bool, p x' ≠ 0 →
        quboEnergy c p γ x < quboEnergy c p γ x' := by
  simp only [gammaDagger, Finset.sup'_lt_iff, mem_validFinset, mem_invalidFinset]
  constructor
  · intro h x hx x' hx'
    have hpos : 0 < p x' := lt_of_le_of_ne (hp x') (Ne.symm hx')
    have hmul : c x - c x' < γ * p x' := (div_lt_iff₀ hpos).mp (h x hx x' hx')
    simp only [quboEnergy, hx, mul_zero, add_zero]
    linarith
  · intro h x hx x' hx'
    have hpos : 0 < p x' := lt_of_le_of_ne (hp x') (Ne.symm hx')
    have hlt := h x hx x' hx'
    simp only [quboEnergy, hx, mul_zero, add_zero] at hlt
    rw [div_lt_iff₀ hpos]
    linarith

/-! ### One-hot encoding definitions (Section 2.1, Eqs. 4–5) -/

/-- Binary solution space `{0, 1}^{k l}` for a one-hot QUBO-encoded DQM. -/
abbrev OHVec (k l : ℕ) : Type := Fin k × Fin l → Bool

/-- Number `N_i = ∑_α b_{i, α}` of `1`-bits in register `i` of a one-hot vector `x`. -/
def ohRegSum {k l : ℕ} (x : OHVec k l) (i : Fin k) : ℕ :=
  ∑ α : Fin l, (x (i, α)).toNat

theorem ohRegSum_eq_card {k l : ℕ} (x : OHVec k l) (i : Fin k) :
    ohRegSum x i = #{α : Fin l | x (i, α) = true} := by
  rw [ohRegSum, Finset.card_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  cases x (i, α) <;> rfl

theorem ohRegSum_le {k l : ℕ} (x : OHVec k l) (i : Fin k) : ohRegSum x i ≤ l := by
  rw [ohRegSum_eq_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem ohRegSum_eq_zero_iff {k l : ℕ} {x : OHVec k l} {i : Fin k} :
    ohRegSum x i = 0 ↔ ∀ α : Fin l, x (i, α) = false := by
  rw [ohRegSum_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem exists_true_of_ohRegSum_pos {k l : ℕ} {x : OHVec k l} {i : Fin k}
    (h : 0 < ohRegSum x i) : ∃ α : Fin l, x (i, α) = true := by
  rw [ohRegSum_eq_card, Finset.card_pos] at h
  obtain ⟨α, hα⟩ := h
  exact ⟨α, (Finset.mem_filter.mp hα).2⟩

theorem ohRegSum_update_ne {k l : ℕ} (x : OHVec k l) {i i' : Fin k} (α' : Fin l) (v : Bool)
    (hii' : i ≠ i') :
    ohRegSum (update x (i', α') v) i = ohRegSum x i := by
  unfold ohRegSum
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hne : (i, α) ≠ (i', α') := fun h ↦ hii' (congrArg Prod.fst h)
  rw [update_of_ne hne]

theorem ohRegSum_update_false {k l : ℕ} (x : OHVec k l) (i : Fin k) (α : Fin l)
    (h : x (i, α) = false) :
    ohRegSum (update x (i, α) true) i = ohRegSum x i + 1 := by
  unfold ohRegSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    ← Finset.add_sum_erase _ (fun β ↦ (x (i, β)).toNat) (Finset.mem_univ α)]
  rw [update_self, h]
  have hrest :
      ∑ β ∈ Finset.univ.erase α, (update x (i, α) true (i, β)).toNat =
        ∑ β ∈ Finset.univ.erase α, (x (i, β)).toNat := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne : (i, β) ≠ (i, α) := fun heq ↦ (Finset.ne_of_mem_erase hβ) (congrArg Prod.snd heq)
    rw [update_of_ne hne]
  rw [hrest]
  simp [Nat.add_comm]

theorem ohRegSum_update_true {k l : ℕ} (x : OHVec k l) (i : Fin k) (α : Fin l)
    (h : x (i, α) = true) :
    ohRegSum (update x (i, α) false) i + 1 = ohRegSum x i := by
  have hinv := ohRegSum_update_false (update x (i, α) false) i α (by simp)
  have heq : update (update x (i, α) false) (i, α) true = x := by
    funext p
    by_cases hp : p = (i, α)
    · subst hp; simp [h]
    · simp [update_of_ne hp]
  rw [heq] at hinv
  exact hinv.symm

/-- Real-valued sum of bits in register `i` equals `ohRegSum x i`. -/
theorem sum_bitVal_eq_ohRegSum {k l : ℕ} (x : OHVec k l) (i : Fin k) :
    ∑ α : Fin l, bitVal (x (i, α)) = (ohRegSum x i : ℝ) := by
  simp [ohRegSum, bitVal_eq_toNat]

/-- One-hot penalty function `H_{OH}^P(x) = ∑_i (∑_α b_{i, α} - 1)^2` (Eq. 4). -/
def ohPenalty {k l : ℕ} (x : OHVec k l) : ℝ :=
  ∑ i : Fin k, ((∑ α : Fin l, bitVal (x (i, α))) - 1) ^ 2

theorem ohPenalty_eq_sum_ohRegSum {k l : ℕ} (x : OHVec k l) :
    ohPenalty x = ∑ i : Fin k, ((ohRegSum x i : ℝ) - 1) ^ 2 := by
  simp only [ohPenalty, sum_bitVal_eq_ohRegSum]

theorem ohPenalty_nonneg {k l : ℕ} (x : OHVec k l) : 0 ≤ ohPenalty x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Validity predicate for one-hot vectors: every register contains exactly one `1`-bit. -/
def IsOHValid {k l : ℕ} (x : OHVec k l) : Prop :=
  ∀ i : Fin k, ohRegSum x i = 1

theorem isOHValid_iff {k l : ℕ} {x : OHVec k l} :
    IsOHValid x ↔ ∀ i : Fin k, ohRegSum x i = 1 :=
  Iff.rfl

instance instDecidablePredIsOHValid {k l : ℕ} : DecidablePred (@IsOHValid k l) :=
  fun x ↦ decidable_of_iff (∀ i : Fin k, ohRegSum x i = 1) isOHValid_iff.symm

/-- A one-hot vector has zero penalty if and only if it is valid (Section 2.1). -/
theorem ohPenalty_eq_zero_iff {k l : ℕ} {x : OHVec k l} :
    ohPenalty x = 0 ↔ IsOHValid x := by
  rw [ohPenalty_eq_sum_ohRegSum,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i
    have hi : ((ohRegSum x i : ℝ) - 1) ^ 2 = 0 := h i (Finset.mem_univ i)
    have hsub : (ohRegSum x i : ℝ) - 1 = 0 := sq_eq_zero_iff.mp hi
    have hreal : (ohRegSum x i : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_injective hreal
  · intro h i _
    simp [h i]

theorem ohPenalty_pos_iff {k l : ℕ} {x : OHVec k l} :
    0 < ohPenalty x ↔ ¬IsOHValid x := by
  rw [lt_iff_le_and_ne, and_iff_right (ohPenalty_nonneg x), ne_comm]
  exact not_congr ohPenalty_eq_zero_iff

/-- One-hot encoding of a discrete assignment `d : Fin k → Fin l` (Eq. 2). -/
def ohEncode {k l : ℕ} (d : Fin k → Fin l) : OHVec k l :=
  fun p ↦ decide (d p.1 = p.2)

theorem ohEncode_apply {k l : ℕ} (d : Fin k → Fin l) (i : Fin k) (α : Fin l) :
    ohEncode d (i, α) = decide (d i = α) := by
  rfl

/-- One-hot QUBO cost function `c_{OH}(x) = ∑_{i ≥ j} ∑_{α, β} C_{(i,j,α,β)} b_{i,α} b_{j,β}`
(Eq. 5). -/
def ohCost {k l : ℕ} (M : DQM k l) (x : OHVec k l) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    if j ≤ i then
      ∑ α : Fin l, ∑ β : Fin l, M.coeff i j α β * bitVal (x (i, α)) * bitVal (x (j, β))
    else 0

theorem ohCost_of_isStandard {k l : ℕ} {M : DQM k l} (hM : M.IsStandard) (x : OHVec k l) :
    ohCost M x =
      (∑ i : Fin k, ∑ α : Fin l, M.coeff i i α α * bitVal (x (i, α))) +
      ∑ i : Fin k, ∑ j : Fin k,
        if j < i then
          ∑ α : Fin l, ∑ β : Fin l, M.coeff i j α β * bitVal (x (i, α)) * bitVal (x (j, β))
        else 0 := by
  unfold ohCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      (if i ≤ i then
        ∑ α : Fin l, ∑ β : Fin l, M.coeff i i α β * bitVal (x (i, α)) * bitVal (x (i, β))
      else 0) = ∑ α : Fin l, M.coeff i i α α * bitVal (x (i, α)) := by
    simp only [le_refl, ↓reduceIte]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · rw [mul_assoc, bitVal_mul_self]
    · intro β _ hβα
      rw [hM.2 i α β (Ne.symm hβα), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  by_cases hle : j ≤ i
  · have hlt : j < i := lt_of_le_of_ne hle hji
    simp [hle, hlt]
  · have hlt : ¬(j < i) := fun h ↦ hle (le_of_lt h)
    simp [hle, hlt]

theorem ohCost_ofDiagonal {k l : ℕ} (w : Fin k → Fin l → ℝ) (x : OHVec k l) :
    ohCost (DQM.ofDiagonal w) x = ∑ i : Fin k, ∑ α : Fin l, w i α * bitVal (x (i, α)) := by
  rw [ohCost_of_isStandard (DQM.ofDiagonal_isStandard w)]
  have h2 :
      (∑ i : Fin k, ∑ j : Fin k,
        if j < i then
          ∑ α : Fin l, ∑ β : Fin l,
            (DQM.ofDiagonal w).coeff i j α β * bitVal (x (i, α)) * bitVal (x (j, β))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hji
    · refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
      simp [DQM.ofDiagonal_coeff, ne_of_gt hji]
    · rfl
  rw [h2, add_zero]
  simp [DQM.ofDiagonal_coeff]

theorem ohCost_ohEncode {k l : ℕ} (M : DQM k l) (d : Fin k → Fin l) :
    ohCost M (ohEncode d) = dqmEval M d := by
  unfold ohCost dqmEval
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · rw [Finset.sum_eq_single (d i)]
    · rw [Finset.sum_eq_single (d j)]
      · simp [ohEncode_apply]
      · intro β _ hβ
        simp [ohEncode_apply, Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ (d j)) h
    · intro α _ hα
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      simp [ohEncode_apply, Ne.symm hα]
    · intro h; exact absurd (Finset.mem_univ (d i)) h
  · rfl

/-- Overall one-hot QUBO-encoded DQM energy `f_{OH}(x) = c_{OH}(x) + γ_{OH} p_{OH}(x)`
(Eq. 5). -/
@[expose] def ohEnergy {k l : ℕ} (M : DQM k l) (γ : ℝ) (x : OHVec k l) : ℝ :=
  quboEnergy (ohCost M) ohPenalty γ x

theorem ohEnergy_eq {k l : ℕ} (M : DQM k l) (γ : ℝ) (x : OHVec k l) :
    ohEnergy M γ x = ohCost M x + γ * ohPenalty x := by
  rfl

theorem ohEnergy_of_valid {k l : ℕ} (M : DQM k l) (γ : ℝ) {x : OHVec k l} (hx : IsOHValid x) :
    ohEnergy M γ x = ohCost M x := by
  rw [ohEnergy_eq, ohPenalty_eq_zero_iff.mpr hx, mul_zero, add_zero]

/-! ### Domain-wall encoding definitions (Section 2.2, Eqs. 6–7) -/

/-- Binary solution space `{0, 1}^{k (l - 1)}` for a domain-wall QUBO-encoded DQM. -/
abbrev DWVec (k l : ℕ) : Type := Fin k × Fin (l - 1) → Bool

/-- Previous-index bit `b_{i, α - 1}` in register `i` for `α : Fin l`, enforcing the left
boundary condition `b_{i, -1} = 1` (`true`). -/
def dwPrevBit {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin l) : Bool :=
  if h : 0 < α.val then x (i, ⟨α.val - 1, by omega⟩) else true

theorem dwPrevBit_of_zero {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin l} (h : α.val = 0) :
    dwPrevBit x i α = true := by
  simp [dwPrevBit, h]

theorem dwPrevBit_of_pos {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin l} (h : 0 < α.val) :
    dwPrevBit x i α = x (i, ⟨α.val - 1, by omega⟩) := by
  simp [dwPrevBit, h]

/-- Current-index bit `b_{i, α}` in register `i` for `α : Fin l`, enforcing the right boundary
condition `b_{i, l - 1} = 0` (`false`). -/
def dwCurrBit {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin l) : Bool :=
  if h : α.val < l - 1 then x (i, ⟨α.val, h⟩) else false

theorem dwCurrBit_of_lt {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin l} (h : α.val < l - 1) :
    dwCurrBit x i α = x (i, ⟨α.val, h⟩) := by
  simp [dwCurrBit, h]

theorem dwCurrBit_of_last {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin l} (h : α.val = l - 1) :
    dwCurrBit x i α = false := by
  simp [dwCurrBit, h]

/-- Domain-wall sub-variable `x_{i, α} = b_{i, α - 1} - b_{i, α}` (Section 2.2, Eq. 7). -/
def dwSubvar {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin l) : ℝ :=
  bitVal (dwPrevBit x i α) - bitVal (dwCurrBit x i α)

theorem dwSubvar_eq {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin l) :
    dwSubvar x i α = bitVal (dwPrevBit x i α) - bitVal (dwCurrBit x i α) := by
  rfl

/-- Previous-index bit `b_{i, α - 1}` for an active register index `α : Fin (l - 1)`, enforcing
`b_{i, -1} = 1`. -/
def dwRegPrevBit {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1)) : Bool :=
  if h : 0 < α.val then x (i, ⟨α.val - 1, by omega⟩) else true

theorem dwRegPrevBit_of_zero {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin (l - 1)}
    (h : α.val = 0) :
    dwRegPrevBit x i α = true := by
  simp [dwRegPrevBit, h]

theorem dwRegPrevBit_of_pos {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin (l - 1)}
    (h : 0 < α.val) :
    dwRegPrevBit x i α = x (i, ⟨α.val - 1, by omega⟩) := by
  simp [dwRegPrevBit, h]

/-- Domain-wall penalty contribution of register `i`:
`∑_α (b_{i, α} - b_{i, α} b_{i, α - 1})` (Eq. 6). -/
def dwRegPenalty {k l : ℕ} (x : DWVec k l) (i : Fin k) : ℝ :=
  ∑ α : Fin (l - 1),
    (bitVal (x (i, α)) - bitVal (x (i, α)) * bitVal (dwRegPrevBit x i α))

/-- Number of `01` upward transitions in register `i` (integer count equal to `dwRegPenalty`). -/
def dwRegPenaltyNat {k l : ℕ} (x : DWVec k l) (i : Fin k) : ℕ :=
  #{α : Fin (l - 1) | dwRegPrevBit x i α = false ∧ x (i, α) = true}

/-- Number of `10` domain walls in register `i` of `(1, b_{i,0}, ..., b_{i,l-2}, 0)`. -/
def dwDomainWalls {k l : ℕ} (x : DWVec k l) (i : Fin k) : ℕ :=
  #{α : Fin l | dwPrevBit x i α = true ∧ dwCurrBit x i α = false}

/-- Each summand `b_{i, α} - b_{i, α} b_{i, α - 1}` is the indicator of a `01` transition. -/
theorem dwRegPenalty_term_eq {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1)) :
    bitVal (x (i, α)) - bitVal (x (i, α)) * bitVal (dwRegPrevBit x i α) =
      if dwRegPrevBit x i α = false ∧ x (i, α) = true then 1 else 0 := by
  cases h1 : dwRegPrevBit x i α <;> cases h2 : x (i, α) <;> simp

theorem dwRegPenalty_eq_nat {k l : ℕ} (x : DWVec k l) (i : Fin k) :
    dwRegPenalty x i = (dwRegPenaltyNat x i : ℝ) := by
  unfold dwRegPenalty dwRegPenaltyNat
  simp_rw [dwRegPenalty_term_eq]
  rw [Finset.sum_boole]

theorem dwRegPenalty_nonneg {k l : ℕ} (x : DWVec k l) (i : Fin k) : 0 ≤ dwRegPenalty x i := by
  rw [dwRegPenalty_eq_nat]
  exact Nat.cast_nonneg _

/-- Domain-wall penalty function `H_{DW}^P(x) = ∑_i ∑_α (b_{i, α} - b_{i, α} b_{i, α - 1})`
(Eq. 6). -/
def dwPenalty {k l : ℕ} (x : DWVec k l) : ℝ :=
  ∑ i : Fin k, dwRegPenalty x i

/-- Integer domain-wall penalty count `∑_i dwRegPenaltyNat x i`. -/
def dwPenaltyNat {k l : ℕ} (x : DWVec k l) : ℕ :=
  ∑ i : Fin k, dwRegPenaltyNat x i

theorem dwPenalty_eq_nat {k l : ℕ} (x : DWVec k l) :
    dwPenalty x = (dwPenaltyNat x : ℝ) := by
  simp [dwPenalty, dwPenaltyNat, dwRegPenalty_eq_nat]

theorem dwPenalty_nonneg {k l : ℕ} (x : DWVec k l) : 0 ≤ dwPenalty x :=
  Finset.sum_nonneg fun i _ ↦ dwRegPenalty_nonneg x i

/-- Validity predicate for domain-wall vectors: every register is monotone non-increasing
(a prefix of `1`-bits followed by `0`-bits, i.e., zero `01` transitions). -/
def IsDWValid {k l : ℕ} (x : DWVec k l) : Prop :=
  ∀ (i : Fin k) (α β : Fin (l - 1)), α ≤ β → x (i, β) = true → x (i, α) = true

theorem isDWValid_iff {k l : ℕ} {x : DWVec k l} :
    IsDWValid x ↔
      ∀ (i : Fin k) (α β : Fin (l - 1)), α ≤ β → x (i, β) = true → x (i, α) = true :=
  Iff.rfl

instance instDecidablePredIsDWValid {k l : ℕ} : DecidablePred (@IsDWValid k l) :=
  fun x ↦
    decidable_of_iff
      (∀ (i : Fin k) (α β : Fin (l - 1)), α ≤ β → x (i, β) = true → x (i, α) = true)
      isDWValid_iff.symm

/-- A register has zero `01` transitions if and only if it is monotone non-increasing. -/
theorem dwRegPenaltyNat_eq_zero_iff {k l : ℕ} {x : DWVec k l} {i : Fin k} :
    dwRegPenaltyNat x i = 0 ↔
      ∀ α β : Fin (l - 1), α ≤ β → x (i, β) = true → x (i, α) = true := by
  rw [dwRegPenaltyNat, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h α β hαβ hβ
    have hstep : ∀ d : ℕ, ∀ hbd : α.val + d < l - 1,
        x (i, ⟨α.val + d, hbd⟩) = true → x (i, α) = true := by
      intro d
      induction d with
      | zero =>
        intro _ hx
        simpa using hx
      | succ d ih =>
        intro hbd hx
        have hpos : 0 < α.val + d + 1 := by omega
        let idx : Fin (l - 1) := ⟨α.val + d + 1, hbd⟩
        have hmem := h (Finset.mem_univ idx)
        have hprev_eq : dwRegPrevBit x i idx = x (i, ⟨α.val + d, by omega⟩) := by
          simp [dwRegPrevBit, idx, hpos]
        have hprev_true : x (i, ⟨α.val + d, by omega⟩) = true := by
          cases hprev : x (i, ⟨α.val + d, by omega⟩)
          · exfalso
            exact hmem ⟨by rw [hprev_eq, hprev], hx⟩
          · rfl
        exact ih (by omega) hprev_true
    have hdiff : α.val + (β.val - α.val) = β.val := Nat.add_sub_of_le hαβ
    have hbd : α.val + (β.val - α.val) < l - 1 := by omega
    have heq : (⟨α.val + (β.val - α.val), hbd⟩ : Fin (l - 1)) = β := Fin.ext hdiff
    have hβ' : x (i, ⟨α.val + (β.val - α.val), hbd⟩) = true := by rwa [heq]
    exact hstep (β.val - α.val) hbd hβ'
  · intro h α _ ⟨hprev, hcurr⟩
    by_cases hpos : 0 < α.val
    · have hprev' : x (i, ⟨α.val - 1, by omega⟩) = false := by
        simpa [dwRegPrevBit, hpos] using hprev
      have htrue : x (i, ⟨α.val - 1, by omega⟩) = true :=
        h ⟨α.val - 1, by omega⟩ α (by exact Nat.sub_le _ _) hcurr
      rw [hprev'] at htrue
      exact Bool.false_ne_true htrue
    · simp [dwRegPrevBit, hpos] at hprev

/-- A domain-wall vector has zero penalty if and only if it is valid (Section 2.2). -/
theorem dwPenalty_eq_zero_iff {k l : ℕ} {x : DWVec k l} :
    dwPenalty x = 0 ↔ IsDWValid x := by
  rw [dwPenalty_eq_nat, Nat.cast_eq_zero, dwPenaltyNat, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, dwRegPenaltyNat_eq_zero_iff, IsDWValid]

theorem dwPenalty_pos_iff {k l : ℕ} {x : DWVec k l} :
    0 < dwPenalty x ↔ ¬IsDWValid x := by
  rw [lt_iff_le_and_ne, and_iff_right (dwPenalty_nonneg x), ne_comm]
  exact not_congr dwPenalty_eq_zero_iff

/-- Domain-wall encoding of a discrete assignment `d : Fin k → Fin l`: bit `(i, α)` is `1`
iff `α < d i` (Section 2.2). -/
def dwEncode {k l : ℕ} (d : Fin k → Fin l) : DWVec k l :=
  fun p ↦ decide (p.2.val < (d p.1).val)

theorem dwEncode_apply {k l : ℕ} (d : Fin k → Fin l) (i : Fin k) (α : Fin (l - 1)) :
    dwEncode d (i, α) = decide (α.val < (d i).val) := by
  rfl

/-- Domain-wall QUBO cost function
`c_{DW}(x) = ∑_{i ≥ j} ∑_{α, β} C_{(i,j,α,β)} (b_{i,α-1} - b_{i,α}) (b_{j,β-1} - b_{j,β})`
(Eq. 7). -/
def dwCost {k l : ℕ} (M : DQM k l) (x : DWVec k l) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    if j ≤ i then
      ∑ α : Fin l, ∑ β : Fin l, M.coeff i j α β * dwSubvar x i α * dwSubvar x j β
    else 0

theorem dwCost_of_isStandard {k l : ℕ} {M : DQM k l} (hM : M.IsStandard) (x : DWVec k l) :
    dwCost M x =
      (∑ i : Fin k, ∑ α : Fin l, M.coeff i i α α * (dwSubvar x i α) ^ 2) +
      ∑ i : Fin k, ∑ j : Fin k,
        if j < i then
          ∑ α : Fin l, ∑ β : Fin l, M.coeff i j α β * dwSubvar x i α * dwSubvar x j β
        else 0 := by
  unfold dwCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag :
      (if i ≤ i then
        ∑ α : Fin l, ∑ β : Fin l, M.coeff i i α β * dwSubvar x i α * dwSubvar x i β
      else 0) = ∑ α : Fin l, M.coeff i i α α * (dwSubvar x i α) ^ 2 := by
    simp only [le_refl, ↓reduceIte]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · ring
    · intro β _ hβα
      rw [hM.2 i α β (Ne.symm hβα), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  by_cases hle : j ≤ i
  · have hlt : j < i := lt_of_le_of_ne hle hji
    simp [hle, hlt]
  · have hlt : ¬(j < i) := fun h ↦ hle (le_of_lt h)
    simp [hle, hlt]

theorem dwCost_ofDiagonal {k l : ℕ} (w : Fin k → Fin l → ℝ) (x : DWVec k l) :
    dwCost (DQM.ofDiagonal w) x =
      ∑ i : Fin k, ∑ α : Fin l, w i α * (dwSubvar x i α) ^ 2 := by
  rw [dwCost_of_isStandard (DQM.ofDiagonal_isStandard w)]
  have h2 :
      (∑ i : Fin k, ∑ j : Fin k,
        if j < i then
          ∑ α : Fin l, ∑ β : Fin l,
            (DQM.ofDiagonal w).coeff i j α β * dwSubvar x i α * dwSubvar x j β
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hji
    · refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
      simp [DQM.ofDiagonal_coeff, ne_of_gt hji]
    · rfl
  rw [h2, add_zero]
  simp [DQM.ofDiagonal_coeff]

theorem dwSubvar_dwEncode {k l : ℕ} (d : Fin k → Fin l) (i : Fin k) (α : Fin l) :
    dwSubvar (dwEncode d) i α = if d i = α then 1 else 0 := by
  rw [dwSubvar]
  have hprev : dwPrevBit (dwEncode d) i α = decide (α.val ≤ (d i).val) := by
    by_cases h0 : 0 < α.val
    · rw [dwPrevBit_of_pos _ _ h0, dwEncode_apply]
      congr 1
      exact propext ⟨fun h ↦ by dsimp only at h; omega, fun h ↦ by dsimp only; omega⟩
    · rw [dwPrevBit_of_zero _ _ (by omega)]
      have : α.val ≤ (d i).val := by omega
      simp [this]
  have hcurr : dwCurrBit (dwEncode d) i α = decide (α.val < (d i).val) := by
    by_cases hlt : α.val < l - 1
    · rw [dwCurrBit_of_lt _ _ hlt, dwEncode_apply]
    · rw [dwCurrBit_of_last _ _ (by omega)]
      have : ¬(α.val < (d i).val) := by omega
      simp [this]
  rw [hprev, hcurr]
  by_cases heq : d i = α
  · subst heq
    simp
  · have hne : α.val ≠ (d i).val := fun h ↦ heq (Fin.ext h.symm)
    by_cases hlt : α.val < (d i).val
    · have hle : α.val ≤ (d i).val := le_of_lt hlt
      simp [heq, hlt, hle]
    · have hnle : ¬(α.val ≤ (d i).val) := by omega
      simp [heq, hlt, hnle]

theorem dwCost_dwEncode {k l : ℕ} (M : DQM k l) (d : Fin k → Fin l) :
    dwCost M (dwEncode d) = dqmEval M d := by
  unfold dwCost dqmEval
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · rw [Finset.sum_eq_single (d i)]
    · rw [Finset.sum_eq_single (d j)]
      · simp [dwSubvar_dwEncode]
      · intro β _ hβ
        simp [dwSubvar_dwEncode, Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ (d j)) h
    · intro α _ hα
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      simp [dwSubvar_dwEncode, Ne.symm hα]
    · intro h; exact absurd (Finset.mem_univ (d i)) h
  · rfl

theorem dwPenalty_eq_sum_reg {k l : ℕ} (x : DWVec k l) :
    dwPenalty x = ∑ i : Fin k, dwRegPenalty x i := by
  rfl

theorem dwRegPenaltyNat_eq_card {k l : ℕ} (x : DWVec k l) (i : Fin k) :
    dwRegPenaltyNat x i = #{α : Fin (l - 1) | dwRegPrevBit x i α = false ∧ x (i, α) = true} := by
  rfl

theorem dwDomainWalls_eq_card {k l : ℕ} (x : DWVec k l) (i : Fin k) :
    dwDomainWalls x i = #{α : Fin l | dwPrevBit x i α = true ∧ dwCurrBit x i α = false} := by
  rfl

/-- Overall domain-wall QUBO-encoded DQM energy `f_{DW}(x) = c_{DW}(x) + γ_{DW} p_{DW}(x)`
(Eq. 7). -/
@[expose] def dwEnergy {k l : ℕ} (M : DQM k l) (γ : ℝ) (x : DWVec k l) : ℝ :=
  quboEnergy (dwCost M) dwPenalty γ x

theorem dwEnergy_eq {k l : ℕ} (M : DQM k l) (γ : ℝ) (x : DWVec k l) :
    dwEnergy M γ x = dwCost M x + γ * dwPenalty x := by
  rfl

theorem dwEnergy_of_valid {k l : ℕ} (M : DQM k l) (γ : ℝ) {x : DWVec k l} (hx : IsDWValid x) :
    dwEnergy M γ x = dwCost M x := by
  rw [dwEnergy_eq, dwPenalty_eq_zero_iff.mpr hx, mul_zero, add_zero]

end Papers.arxiv_2305_00568
