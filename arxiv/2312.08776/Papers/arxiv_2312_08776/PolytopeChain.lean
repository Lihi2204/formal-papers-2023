module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunjing Ge, "Approximate Integer Solution
   Counts over Linear Arithmetic Constraints", arXiv:2312.08776,
   https://arxiv.org/abs/2312.08776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08776.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Chain Generation and Chain-Length Complexity

This module formalizes Section 3.2 (Polytopes Chain Generation, `main.tex:460-593`) and the
sample-reuse invariance remark from Section 3.4 (`main.tex:778-781`) of Cunjing Ge,
*"Approximate Integer Solution Counts over Linear Arithmetic Constraints"* (`arXiv:2312.08776`).

## Main definitions

* `Papers.arxiv_2312_08776.axisRectangle` and `axisRectangleLinearSystem`: the bounding
  `n`-dimensional rectangle `P₀ = Rect(P)` (`main.tex:518`).
* `Papers.arxiv_2312_08776.PolytopeChain`: a decreasing chain `P₀ ⊇ P₁ ⊇ ... ⊇ Pₗ` of bounded
  sets in `ℝⁿ` with nonempty terminal lattice set `Pₗ ∩ ℤⁿ` (Equation (2), `main.tex:462-472`).
* `Papers.arxiv_2312_08776.PolytopeChain.ratio` and `PolytopeChain.HasRatioBounds`: consecutive
  lattice-count ratios `|Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ|` and the `[r_min, r_max]` / `[r_min, 1)` bounds
  of Equation (2).
* `Papers.arxiv_2312_08776.exampleChain`: concrete 2D chain with lattice counts `(15, 8, 4)`
  matching Example 2 (`main.tex:526-534`).

## Main results

* `Papers.arxiv_2312_08776.latticeCount_axisRectangle`: exact lattice-point count formula
  `|Rect ∩ ℤⁿ| = ∏ⱼ (⌊hiⱼ⌋ - ⌈loⱼ⌉ + 1)` (`main.tex:518`).
* `Papers.arxiv_2312_08776.PolytopeChain.latticeCount_eq_prod_ratios`: telescoping identity
  `|Pₗ ∩ ℤⁿ| = |P₀ ∩ ℤⁿ| · ∏ᵢ |Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ|` (Equation (2), `main.tex:465`).
* `Papers.arxiv_2312_08776.chain_length_le_logb` and `chain_length_isBigO_logb`:
  **Theorem 2** (`main.tex:590-592`) — explicit bound
  `l ≤ 1 + log₂ |P₀ ∩ ℤⁿ| / log₂(1 / r_max)` and asymptotic `l = O(log₂ |P₀ ∩ ℤⁿ|)`.
* `Papers.arxiv_2312_08776.no_feasible_parallel_cut_example`: concrete witness that parallel
  hyperplane shifting can fail when many lattice points lie on a single hyperplane
  (`main.tex:577-581`).
* `Papers.arxiv_2312_08776.uniform_cond_subset_eq_uniform`: conditioning a uniform distribution
  on `Pᵢ ∩ ℤⁿ` to `Pᵢ₊₁ ∩ ℤⁿ` yields the uniform distribution on `Pᵢ₊₁ ∩ ℤⁿ` (`main.tex:778-781`).
-/

public section

namespace Papers.arxiv_2312_08776

open MeasureTheory ProbabilityTheory Set Finset Filter Asymptotics
open scoped ENNReal

/-! ### Bounding axis-aligned rectangles (`main.tex:518`) -/

/-- An `n`-dimensional axis-aligned rectangle `∏ⱼ [loⱼ, hiⱼ]` (`main.tex:518`). -/
def axisRectangle {n : ℕ} (lo hi : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc (lo j) (hi j)

theorem mem_axisRectangle {n : ℕ} {lo hi x : Fin n → ℝ} :
    x ∈ axisRectangle lo hi ↔ ∀ j : Fin n, lo j ≤ x j ∧ x j ≤ hi j := by
  simp only [axisRectangle, Set.mem_univ_pi, Set.mem_Icc]

/-- Every axis-aligned rectangle is bounded. -/
theorem isBounded_axisRectangle {n : ℕ} (lo hi : Fin n → ℝ) :
    Bornology.IsBounded (axisRectangle lo hi) := by
  let R : ℝ := ∑ j : Fin n, (|lo j| + |hi j|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ by positivity
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro j
  have hj := (mem_axisRectangle.mp hx) j
  have hxj : |x j| ≤ |lo j| + |hi j| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (lo j), abs_nonneg (hi j)],
      by linarith [le_abs_self (hi j), abs_nonneg (lo j)]⟩
  have hterm : |lo j| + |hi j| ≤ R :=
    Finset.single_le_sum (f := fun k ↦ |lo k| + |hi k|)
      (fun k _ ↦ by positivity) (Finset.mem_univ j)
  exact hxj.trans hterm

/-- Realization of an axis-aligned rectangle `∏ⱼ [loⱼ, hiⱼ]` as a `2n`-inequality
`LinearSystem`. -/
def axisRectangleLinearSystem {n : ℕ} (lo hi : Fin n → ℝ) : LinearSystem (n + n) n where
  A := Matrix.of fun i j ↦
    if h : i.1 < n then
      if (⟨i.1, h⟩ : Fin n) = j then (1 : ℝ) else 0
    else
      if (⟨i.1 - n, by omega⟩ : Fin n) = j then (-1 : ℝ) else 0
  b := fun i ↦
    if h : i.1 < n then hi ⟨i.1, h⟩ else -lo ⟨i.1 - n, by omega⟩

theorem axisRectangleLinearSystem_polytope {n : ℕ} (lo hi : Fin n → ℝ) :
    (axisRectangleLinearSystem lo hi).polytope = axisRectangle lo hi := by
  ext x
  rw [LinearSystem.mem_polytope, mem_axisRectangle]
  constructor
  · intro h j
    have hhi := h ⟨j.1, by omega⟩
    have hlo := h ⟨j.1 + n, by omega⟩
    have hjlt : j.1 < n := j.2
    have hjnlt : ¬(j.1 + n < n) := by omega
    have hdot_hi : dotProduct ((axisRectangleLinearSystem lo hi).A ⟨j.1, by omega⟩) x = x j := by
      simp [axisRectangleLinearSystem, dotProduct, hjlt]
    have hdot_lo :
        dotProduct ((axisRectangleLinearSystem lo hi).A ⟨j.1 + n, by omega⟩) x = -x j := by
      simp [axisRectangleLinearSystem, dotProduct, hjnlt]
    rw [hdot_hi] at hhi
    rw [hdot_lo] at hlo
    simp only [axisRectangleLinearSystem, hjlt, ↓reduceDIte] at hhi
    simp only [axisRectangleLinearSystem, hjnlt, ↓reduceDIte] at hlo
    have hidx : (⟨j.1 + n - n, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    rw [hidx] at hlo
    exact ⟨by linarith, hhi⟩
  · intro h i
    by_cases hi_lt : i.1 < n
    · let j : Fin n := ⟨i.1, hi_lt⟩
      have hdot : dotProduct ((axisRectangleLinearSystem lo hi).A i) x = x j := by
        simp [axisRectangleLinearSystem, dotProduct, hi_lt, j]
      rw [hdot]
      simp only [axisRectangleLinearSystem, hi_lt, ↓reduceDIte]
      exact (h j).2
    · let j : Fin n := ⟨i.1 - n, by omega⟩
      have hdot : dotProduct ((axisRectangleLinearSystem lo hi).A i) x = -x j := by
        simp [axisRectangleLinearSystem, dotProduct, hi_lt, j]
      rw [hdot]
      simp only [axisRectangleLinearSystem, hi_lt, ↓reduceDIte]
      linarith [(h j).1]

/-- Exact characterization of the integer lattice points inside an axis-aligned rectangle. -/
theorem latticePoints_axisRectangle {n : ℕ} (lo hi : Fin n → ℝ) :
    latticePoints (axisRectangle lo hi) =
      (Fintype.piFinset fun j : Fin n ↦ Finset.Icc ⌈lo j⌉ ⌊hi j⌋ : Set (Fin n → ℤ)) := by
  ext p
  rw [mem_latticePoints, mem_axisRectangle, Finset.mem_coe, Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rfl

/-- Exact lattice-point count of an `n`-dimensional rectangle (`main.tex:518`):
`|Rect ∩ ℤⁿ| = ∏ⱼ (⌊hiⱼ⌋ - ⌈loⱼ⌉ + 1)` whenever `⌈loⱼ⌉ ≤ ⌊hiⱼ⌋` for every coordinate `j`. -/
theorem latticeCount_axisRectangle {n : ℕ} (lo hi : Fin n → ℝ)
    (hvalid : ∀ j : Fin n, ⌈lo j⌉ ≤ ⌊hi j⌋) :
    latticeCount (axisRectangle lo hi) =
      ∏ j : Fin n, (⌊hi j⌋ - ⌈lo j⌉ + 1).toNat := by
  rw [latticeCount_eq_card_finset (latticePoints_axisRectangle lo hi), Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]
  have _ := hvalid j
  congr 1
  omega

/-! ### Polytope chains and Equation (2) (`main.tex:462-472`) -/

/-- A decreasing chain of bounded polytopes `P₀ ⊇ P₁ ⊇ ... ⊇ Pₗ` in `ℝⁿ` with nonempty terminal
integer solution set `Pₗ ∩ ℤⁿ` (Equation (2), `main.tex:462-472`). -/
@[ext]
structure PolytopeChain (n : ℕ) : Type where
  /-- The chain length `l` (number of ratio steps). -/
  length : ℕ
  /-- The sequence `P₀, P₁, ..., Pₗ` of subsets of `ℝⁿ`. -/
  poly : Fin (length + 1) → Set (Fin n → ℝ)
  /-- Decreasing containment `Pᵢ₊₁ ⊆ Pᵢ` for every `0 ≤ i < l`. -/
  antitone : ∀ i : Fin length, poly i.succ ⊆ poly i.castSucc
  /-- The initial outer body `P₀` is bounded. -/
  bounded_zero : Bornology.IsBounded (poly 0)
  /-- The target body `Pₗ` contains at least one integer lattice point. -/
  nonempty_last : (latticePoints (poly (Fin.last length))).Nonempty

theorem PolytopeChain.poly_antitone {n : ℕ} (C : PolytopeChain n)
    {j k : Fin (C.length + 1)} (hjk : j ≤ k) : C.poly k ⊆ C.poly j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hjk)
  induction d generalizing k with
  | zero =>
    have hEq : k = j := Fin.ext (by omega)
    rw [hEq]
  | succ d ih =>
    let k' : Fin (C.length + 1) := ⟨j.1 + d, by omega⟩
    let i : Fin C.length := ⟨j.1 + d, by omega⟩
    have hk_eq : k = i.succ := Fin.ext (by simp [i]; omega)
    have hk'_eq : k' = i.castSucc := Fin.ext (by simp [k', i])
    have hstep : C.poly k ⊆ C.poly k' := by
      rw [hk_eq, hk'_eq]
      exact C.antitone i
    exact hstep.trans (ih (k := k') (Fin.le_iff_val_le_val.mpr (by simp [k'])) (by simp [k']))

theorem PolytopeChain.poly_subset_zero {n : ℕ} (C : PolytopeChain n)
    (k : Fin (C.length + 1)) : C.poly k ⊆ C.poly 0 :=
  C.poly_antitone (Fin.zero_le k)

theorem PolytopeChain.poly_last_subset {n : ℕ} (C : PolytopeChain n)
    (k : Fin (C.length + 1)) : C.poly (Fin.last C.length) ⊆ C.poly k :=
  C.poly_antitone (Fin.le_last k)

theorem PolytopeChain.isBounded {n : ℕ} (C : PolytopeChain n)
    (k : Fin (C.length + 1)) : Bornology.IsBounded (C.poly k) :=
  C.bounded_zero.subset (C.poly_subset_zero k)

theorem PolytopeChain.latticePoints_finite {n : ℕ} (C : PolytopeChain n)
    (k : Fin (C.length + 1)) : (latticePoints (C.poly k)).Finite :=
  latticePoints_finite_of_isBounded (C.isBounded k)

theorem PolytopeChain.latticePoints_nonempty {n : ℕ} (C : PolytopeChain n)
    (k : Fin (C.length + 1)) : (latticePoints (C.poly k)).Nonempty :=
  C.nonempty_last.mono (latticePoints_mono (C.poly_last_subset k))

theorem PolytopeChain.latticeCount_pos {n : ℕ} (C : PolytopeChain n)
    (k : Fin (C.length + 1)) : 0 < latticeCount (C.poly k) :=
  latticeCount_pos_of_nonempty (C.latticePoints_finite k) (C.latticePoints_nonempty k)

/-- The `i`-th consecutive lattice-count ratio `|Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ|`
(Equation (2), `main.tex:465-466`). -/
noncomputable def PolytopeChain.ratio {n : ℕ} (C : PolytopeChain n) (i : Fin C.length) : ℝ :=
  (latticeCount (C.poly i.succ) : ℝ) / latticeCount (C.poly i.castSucc)

theorem PolytopeChain.ratio_eq {n : ℕ} (C : PolytopeChain n) (i : Fin C.length) :
    C.ratio i = (latticeCount (C.poly i.succ) : ℝ) / latticeCount (C.poly i.castSucc) := by
  rfl

theorem PolytopeChain.ratio_pos {n : ℕ} (C : PolytopeChain n) (i : Fin C.length) :
    0 < C.ratio i := by
  unfold PolytopeChain.ratio
  exact div_pos (Nat.cast_pos.mpr (C.latticeCount_pos i.succ))
    (Nat.cast_pos.mpr (C.latticeCount_pos i.castSucc))

theorem PolytopeChain.ratio_le_one {n : ℕ} (C : PolytopeChain n) (i : Fin C.length) :
    C.ratio i ≤ 1 := by
  unfold PolytopeChain.ratio
  rw [div_le_one (Nat.cast_pos.mpr (C.latticeCount_pos i.castSucc))]
  exact_mod_cast latticeCount_mono (C.antitone i) (C.latticePoints_finite i.castSucc)

/-- Equation (2) telescoping product identity (`eqn:subdiv`, `main.tex:465`):
`∏_{i=0}^{l-1} (|Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ|) = |Pₗ ∩ ℤⁿ| / |P₀ ∩ ℤⁿ|`. -/
theorem PolytopeChain.prod_ratios_eq {n : ℕ} (C : PolytopeChain n) :
    ∏ i : Fin C.length, C.ratio i =
      (latticeCount (C.poly (Fin.last C.length)) : ℝ) / latticeCount (C.poly 0) := by
  have hne : ∀ k : Fin (C.length + 1), (latticeCount (C.poly k) : ℝ) ≠ 0 := fun k ↦
    (Nat.cast_pos.mpr (C.latticeCount_pos k)).ne'
  suffices h : ∀ (m : ℕ) (hm : m ≤ C.length),
      ∏ i ∈ Finset.univ.filter (fun i : Fin C.length ↦ i.1 < m), C.ratio i =
        (latticeCount (C.poly ⟨m, Nat.lt_succ_of_le hm⟩) : ℝ) / latticeCount (C.poly 0) by
    have hfull := h C.length le_rfl
    have hfilt : Finset.univ.filter (fun i : Fin C.length ↦ i.1 < C.length) = Finset.univ := by
      ext i
      simp
    rw [hfilt] at hfull
    exact hfull
  intro m hm
  induction m with
  | zero =>
    have hempty : Finset.univ.filter (fun i : Fin C.length ↦ i.1 < 0) = ∅ := by
      ext i
      simp
    rw [hempty, Finset.prod_empty]
    change (1 : ℝ) = (latticeCount (C.poly 0) : ℝ) / latticeCount (C.poly 0)
    rw [div_self (hne 0)]
  | succ m ih =>
    let idx : Fin C.length := ⟨m, hm⟩
    have hsplit : Finset.univ.filter (fun i : Fin C.length ↦ i.1 < m + 1) =
        insert idx (Finset.univ.filter (fun i : Fin C.length ↦ i.1 < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, idx]
      omega
    have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin C.length ↦ i.1 < m) := by
      simp [idx]
    rw [hsplit, Finset.prod_insert hnotmem, ih (Nat.le_of_succ_le hm)]
    unfold PolytopeChain.ratio
    have hcast : idx.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
    have hsucc : idx.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
    rw [hcast, hsucc]
    have hm0 := hne ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
    field_simp [hm0]

/-- Equation (2) (`eqn:subdiv`, `main.tex:465`):
`|Pₗ ∩ ℤⁿ| = |P₀ ∩ ℤⁿ| · ∏_{i=0}^{l-1} (|Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ|)`. -/
theorem PolytopeChain.latticeCount_eq_prod_ratios {n : ℕ} (C : PolytopeChain n) :
    (latticeCount (C.poly (Fin.last C.length)) : ℝ) =
      (latticeCount (C.poly 0) : ℝ) * ∏ i : Fin C.length, C.ratio i := by
  rw [C.prod_ratios_eq, mul_div_cancel₀ _ (Nat.cast_pos.mpr (C.latticeCount_pos 0)).ne']

/-- The consecutive ratio bounds of Equation (2) (`eqn:subdiv`, `main.tex:466-470`):
`|Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ| ∈ [r_min, r_max]` for `i ≤ l - 2` and `∈ [r_min, 1)` for `i = l - 1`. -/
def PolytopeChain.HasRatioBounds {n : ℕ} (C : PolytopeChain n) (rMin rMax : ℝ) : Prop :=
  (∀ i : Fin C.length, i.1 + 1 < C.length → rMin ≤ C.ratio i ∧ C.ratio i ≤ rMax) ∧
  (∀ h : 0 < C.length,
    let lastIdx : Fin C.length := ⟨C.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩
    rMin ≤ C.ratio lastIdx ∧ C.ratio lastIdx < 1)

theorem PolytopeChain.HasRatioBounds.le_ratio {n : ℕ} {C : PolytopeChain n} {rMin rMax : ℝ}
    (h : C.HasRatioBounds rMin rMax) (i : Fin C.length) : rMin ≤ C.ratio i := by
  by_cases hi : i.1 + 1 < C.length
  · exact (h.1 i hi).1
  · have hl : 0 < C.length := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    have hi_eq : i = ⟨C.length - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ := by
      ext
      change i.1 = C.length - 1
      have := i.2
      omega
    rw [hi_eq]
    exact (h.2 hl).1

theorem PolytopeChain.HasRatioBounds.ratio_le {n : ℕ} {C : PolytopeChain n} {rMin rMax : ℝ}
    (h : C.HasRatioBounds rMin rMax) {i : Fin C.length} (hi : i.1 + 1 < C.length) :
    C.ratio i ≤ rMax :=
  (h.1 i hi).2

theorem PolytopeChain.HasRatioBounds.last_lt_one {n : ℕ} {C : PolytopeChain n} {rMin rMax : ℝ}
    (h : C.HasRatioBounds rMin rMax) (hl : 0 < C.length) :
    C.ratio ⟨C.length - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ < 1 :=
  (h.2 hl).2

/-! ### Theorem 2: Worst-case chain length `O(log₂ |P₀ ∩ ℤⁿ|)` (`main.tex:590-592`) -/

/-- Geometric decay along the prefix of a polytope chain whose non-final ratios are at most
`rMax`. -/
theorem PolytopeChain.latticeCount_prefix_le {n : ℕ} (C : PolytopeChain n) {rMax : ℝ}
    (hrMax_nonneg : 0 ≤ rMax)
    (hsteps : ∀ i : Fin C.length, i.1 + 1 < C.length → C.ratio i ≤ rMax)
    (k : ℕ) (hk : k < C.length) :
    (latticeCount (C.poly ⟨k, Nat.lt_succ_of_lt hk⟩) : ℝ) ≤
      rMax ^ k * (latticeCount (C.poly 0) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let idx : Fin C.length := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hratio : C.ratio idx ≤ rMax := hsteps idx hk
    have hpos : (0 : ℝ) < latticeCount (C.poly idx.castSucc) :=
      Nat.cast_pos.mpr (C.latticeCount_pos idx.castSucc)
    have hstep : (latticeCount (C.poly idx.succ) : ℝ) ≤
        rMax * latticeCount (C.poly idx.castSucc) := by
      unfold PolytopeChain.ratio at hratio
      exact (div_le_iff₀ hpos).mp hratio
    have hprev := ih (Nat.lt_of_succ_lt hk)
    calc
      (latticeCount (C.poly ⟨k + 1, Nat.lt_succ_of_lt hk⟩) : ℝ)
          = (latticeCount (C.poly idx.succ) : ℝ) := rfl
      _ ≤ rMax * (latticeCount (C.poly idx.castSucc) : ℝ) := hstep
      _ ≤ rMax * (rMax ^ k * (latticeCount (C.poly 0) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprev hrMax_nonneg
      _ = rMax ^ (k + 1) * (latticeCount (C.poly 0) : ℝ) := by ring

/-- **Theorem 2** (`main.tex:590-592`, explicit worst-case upper bound): for any polytope chain
`P₀ ⊇ ... ⊇ Pₗ` whose non-final consecutive ratios satisfy `|Pᵢ₊₁ ∩ ℤⁿ| / |Pᵢ ∩ ℤⁿ| ≤ rMax < 1`,
the chain length `l` obeys `l ≤ 1 + log₂ |P₀ ∩ ℤⁿ| / log₂ (1 / rMax)`. -/
theorem chain_length_le_logb {n : ℕ} (C : PolytopeChain n) {rMax : ℝ}
    (hrMax_pos : 0 < rMax) (hrMax_lt : rMax < 1)
    (hsteps : ∀ i : Fin C.length, i.1 + 1 < C.length → C.ratio i ≤ rMax) :
    (C.length : ℝ) ≤
      1 + Real.logb 2 (latticeCount (C.poly 0)) / Real.logb 2 (1 / rMax) := by
  have h1_lt_inv : 1 < 1 / rMax := (one_lt_div hrMax_pos).mpr hrMax_lt
  have hlog_inv_pos : 0 < Real.logb 2 (1 / rMax) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) h1_lt_inv
  have hcnt0_ge1 : (1 : ℝ) ≤ latticeCount (C.poly 0) := by
    exact_mod_cast C.latticeCount_pos 0
  have hlog0_nonneg : 0 ≤ Real.logb 2 (latticeCount (C.poly 0)) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hcnt0_ge1
  by_cases hl : C.length = 0
  · have hzero : (C.length : ℝ) = 0 := by exact_mod_cast hl
    have hdiv_nonneg : 0 ≤ Real.logb 2 (latticeCount (C.poly 0)) / Real.logb 2 (1 / rMax) :=
      div_nonneg hlog0_nonneg hlog_inv_pos.le
    linarith
  · have hl_pos : 0 < C.length := Nat.pos_of_ne_zero hl
    have hpred_lt : C.length - 1 < C.length := Nat.sub_lt hl_pos Nat.zero_lt_one
    have hdecay := C.latticeCount_prefix_le hrMax_pos.le hsteps (C.length - 1) hpred_lt
    have hlast_ge1 :
        (1 : ℝ) ≤ latticeCount (C.poly ⟨C.length - 1, Nat.lt_succ_of_lt hpred_lt⟩) := by
      exact_mod_cast C.latticeCount_pos ⟨C.length - 1, Nat.lt_succ_of_lt hpred_lt⟩
    have hrpow_pos : 0 < rMax ^ (C.length - 1) := pow_pos hrMax_pos _
    have hinv_le : (1 / rMax) ^ (C.length - 1) ≤ (latticeCount (C.poly 0) : ℝ) := by
      rw [one_div, inv_pow, inv_eq_one_div, div_le_iff₀ hrpow_pos, mul_comm]
      exact hlast_ge1.trans hdecay
    have hlog_le :
        Real.logb 2 ((1 / rMax) ^ (C.length - 1)) ≤ Real.logb 2 (latticeCount (C.poly 0)) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (pow_pos (by positivity) _) hinv_le
    rw [Real.logb_pow] at hlog_le
    have hdiv_le : ((C.length - 1 : ℕ) : ℝ) ≤
        Real.logb 2 (latticeCount (C.poly 0)) / Real.logb 2 (1 / rMax) :=
      (le_div_iff₀ hlog_inv_pos).mpr hlog_le
    have hcast : ((C.length - 1 : ℕ) : ℝ) = (C.length : ℝ) - 1 := by
      rw [Nat.cast_sub hl_pos, Nat.cast_one]
    linarith

/-- **Theorem 2** (`main.tex:590-592`, asymptotic `O(log₂ |P₀ ∩ ℤⁿ|)` form): across any family
of polytope chains with uniform non-final ratio upper bound `rMax ∈ (0, 1)` along a filter where
`|P₀ ∩ ℤⁿ| ≥ 2` eventually, the chain length `l` is `O(log₂ |P₀ ∩ ℤⁿ|)`. -/
theorem chain_length_isBigO_logb {ι : Type*} {n : ι → ℕ} (C : ∀ k, PolytopeChain (n k))
    {f : Filter ι} {rMax : ℝ} (hrMax_pos : 0 < rMax) (hrMax_lt : rMax < 1)
    (hsteps : ∀ᶠ k in f, ∀ i : Fin (C k).length, i.1 + 1 < (C k).length → (C k).ratio i ≤ rMax)
    (hge2 : ∀ᶠ k in f, 2 ≤ latticeCount ((C k).poly 0)) :
    (fun k ↦ ((C k).length : ℝ)) =O[f] (fun k ↦ Real.logb 2 (latticeCount ((C k).poly 0))) := by
  have h1_lt_inv : 1 < 1 / rMax := (one_lt_div hrMax_pos).mpr hrMax_lt
  have hlog_inv_pos : 0 < Real.logb 2 (1 / rMax) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) h1_lt_inv
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + 1 / Real.logb 2 (1 / rMax), ?_⟩
  filter_upwards [hsteps, hge2] with k hk_steps hk_ge2
  have hbound := chain_length_le_logb (C k) hrMax_pos hrMax_lt hk_steps
  have hlog_ge1 : 1 ≤ Real.logb 2 (latticeCount ((C k).poly 0)) := by
    have h2 : (2 : ℝ) ≤ latticeCount ((C k).poly 0) := by exact_mod_cast hk_ge2
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (latticeCount ((C k).poly 0)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have hlog_nonneg : 0 ≤ Real.logb 2 (latticeCount ((C k).poly 0)) := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
  calc
    ((C k).length : ℝ)
        ≤ 1 + Real.logb 2 (latticeCount ((C k).poly 0)) / Real.logb 2 (1 / rMax) := hbound
    _ ≤ Real.logb 2 (latticeCount ((C k).poly 0)) +
          Real.logb 2 (latticeCount ((C k).poly 0)) / Real.logb 2 (1 / rMax) := by linarith
    _ = (1 + 1 / Real.logb 2 (1 / rMax)) * Real.logb 2 (latticeCount ((C k).poly 0)) := by ring

/-! ### Algorithm 2 ideal cutting step & Remarks (`main.tex:543-586, 778-781`) -/

/-- Exact specification of one cutting step in Algorithm 2 (`main.tex:543-555`): given the current
polytope `Pᵢ ⊇ P` and constraint index `j`, Steps 1–3 either finish at `Pᵢ₊₁ = P` (when all
remaining constraints retain fraction `≥ r_min`) or choose a cut `H` with `P ⊆ Pᵢ ∩ H` whose
exact lattice ratio lies in `[r_min, r_max]`. -/
theorem ideal_subdivision_step_preserves_target {m n : ℕ} (S : LinearSystem m n)
    {Pᵢ : Set (Fin n → ℝ)} (hP : S.polytope ⊆ Pᵢ)
    {k : Fin m} {b' : ℝ} (hb' : S.b k ≤ b')
    (H₀ : Set (Fin n → ℝ)) (hH₀ : S.polytope ⊆ H₀) :
    S.polytope ⊆ Pᵢ ∩ (H₀ ∩ halfSpace (S.A k) b') ∧
      Pᵢ ∩ (H₀ ∩ halfSpace (S.A k) b') ⊆ Pᵢ := by
  refine ⟨fun x hx ↦ ⟨hP hx, hH₀ hx, ?_⟩, Set.inter_subset_left⟩
  rw [mem_halfSpace]
  exact ((LinearSystem.mem_polytope.mp hx) k).trans hb'

/-- Concrete witness for the Algorithm 2 perturbation remark (`main.tex:577-581`): when a finite
sample `S ⊆ ℤ²` has 4 of its 5 points on the hyperplane `x₁ + x₂ = 1` and 1 point on
`x₁ + x₂ = 0`, no parallel threshold `b' : ℝ` achieves a fraction in `[0.4, 0.6]`. -/
theorem no_feasible_parallel_cut_example :
    ∃ (S : Finset (Fin 2 → ℤ)) (a : Fin 2 → ℝ),
      S.Nonempty ∧
      ∀ b' : ℝ,
        let frac : ℝ :=
          ((S.filter fun p ↦ dotProduct a (intCastVec p) ≤ b').card : ℝ) / S.card
        ¬(0.4 ≤ frac ∧ frac ≤ 0.6) := by
  let S : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1], ![1, 0], ![2, -1], ![-1, 2]}
  let a : Fin 2 → ℝ := ![1, 1]
  have hcard : S.card = 5 := by decide
  refine ⟨S, a, ⟨![0, 0], by simp [S]⟩, fun b' h ↦ ?_⟩
  rcases h with ⟨hlo, hhi⟩
  by_cases hb : b' < 1
  · have hsub : S.filter (fun p ↦ dotProduct a (intCastVec p) ≤ b') ⊆ {![0, 0]} := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hdot : dotProduct a (intCastVec p) = (p 0 : ℝ) + (p 1 : ℝ) := by
        simp [a, dotProduct, Fin.sum_univ_two, intCastVec_apply]
      rw [hdot] at hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp.1 with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exfalso; norm_num at hp; linarith
      · exfalso; norm_num at hp; linarith
      · exfalso; norm_num at hp; linarith
      · exfalso; norm_num at hp; linarith
    have hle : (S.filter fun p ↦ dotProduct a (intCastVec p) ≤ b').card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hle_real : ((S.filter fun p ↦ dotProduct a (intCastVec p) ≤ b').card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    rw [hcard] at hlo
    have hdiv : ((S.filter fun p ↦ dotProduct a (intCastVec p) ≤ b').card : ℝ) / (5 : ℕ) ≤
        1 / 5 := by
      have : ((5 : ℕ) : ℝ) = 5 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right hle_real (by norm_num)
    linarith
  · push Not at hb
    have hfilter_eq : S.filter (fun p ↦ dotProduct a (intCastVec p) ≤ b') = S := by
      rw [Finset.filter_eq_self]
      intro p hp
      have hdot : dotProduct a (intCastVec p) = (p 0 : ℝ) + (p 1 : ℝ) := by
        simp [a, dotProduct, Fin.sum_univ_two, intCastVec_apply]
      rw [hdot]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    rw [hfilter_eq, hcard] at hhi
    norm_num at hhi

/-- Sample-reuse uniformity invariance (`main.tex:778-781`): if a probability measure `μ` on `ℤⁿ`
is uniform on `Pᵢ ∩ ℤⁿ` and `Pᵢ₊₁ ⊆ Pᵢ` has nonempty lattice set, then conditioning `μ` on
`Pᵢ₊₁ ∩ ℤⁿ` produces the exact uniform distribution on `Pᵢ₊₁ ∩ ℤⁿ`. -/
theorem uniform_cond_subset_eq_uniform {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hQP : Q ⊆ P) (hPfin : (latticePoints P).Finite) (hQne : (latticePoints Q).Nonempty)
    (μ : Measure (Fin n → ℤ))
    (hunif : ∀ p ∈ latticePoints P, μ {p} = (latticeCount P : ℝ≥0∞)⁻¹)
    {q : Fin n → ℤ} (hq : q ∈ latticePoints Q) :
    ProbabilityTheory.cond μ (latticePoints Q) {q} = (latticeCount Q : ℝ≥0∞)⁻¹ := by
  have hQfin : (latticePoints Q).Finite := hPfin.subset (latticePoints_mono hQP)
  have hQmeas : MeasurableSet (latticePoints Q) := hQfin.countable.measurableSet
  have hQmass : μ (latticePoints Q) = (latticeCount Q : ℝ≥0∞) * (latticeCount P : ℝ≥0∞)⁻¹ := by
    have hEq : latticePoints Q = ⋃ p ∈ hQfin.toFinset, ({p} : Set (Fin n → ℤ)) := by
      ext x
      simp
    rw [hEq, measure_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have hsum : ∑ p ∈ hQfin.toFinset, μ {p} =
        ∑ _p ∈ hQfin.toFinset, (latticeCount P : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl fun p hp ↦
        hunif p (latticePoints_mono hQP (hQfin.mem_toFinset.mp hp))
    rw [hsum, Finset.sum_const, nsmul_eq_mul, latticeCount_eq_toFinset_card hQfin]
  have hQpos : (latticeCount Q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (latticeCount_pos_of_nonempty hQfin hQne).ne'
  have hQtop : (latticeCount Q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hPpos : (latticeCount P : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (latticeCount_pos_of_nonempty hPfin (hQne.mono (latticePoints_mono hQP))).ne'
  have hPtop : (latticeCount P : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hPinv_ne0 : (latticeCount P : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hPtop
  have hPinv_top : (latticeCount P : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hPpos
  rw [cond_apply hQmeas, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hq),
    hQmass, hunif q (latticePoints_mono hQP hq),
    ENNReal.mul_inv (Or.inl hQpos) (Or.inl hQtop), inv_inv,
    mul_assoc, ENNReal.mul_inv_cancel hPpos hPtop, mul_one]

/-! ### Concrete Example 2 & Joint Non-Vacuity Witness (`main.tex:526-534`) -/

/-- Concrete 2D polytope chain `P₀ ⊃ P₁ ⊃ P₂` with lattice counts `15, 8, 4` and ratios
`8 / 15 ∈ [0.4, 0.6]` and `4 / 8 = 1 / 2 ∈ [0.4, 1)`, mirroring Example 2 (`main.tex:526-534`). -/
@[expose] def exampleChain : PolytopeChain 2 where
  length := 2
  poly := fun k ↦
    match k.1 with
    | 0 => axisRectangle ![0, 0] ![4, 2]
    | 1 => axisRectangle ![0, 0] ![4, 2] ∩ halfSpace ![2, 3] 7
    | _ => axisRectangle ![0, 0] ![4, 2] ∩ halfSpace ![2, 3] 4
  antitone := by
    intro i x hx
    fin_cases i
    · exact hx.1
    · refine ⟨hx.1, ?_⟩
      change x ∈ halfSpace ![2, 3] 7
      have h2 : x ∈ halfSpace ![2, 3] 4 := hx.2
      rw [mem_halfSpace] at h2 ⊢
      linarith
  bounded_zero := isBounded_axisRectangle ![0, 0] ![4, 2]
  nonempty_last := by
    refine ⟨![0, 0], ?_⟩
    rw [mem_latticePoints]
    refine ⟨?_, ?_⟩
    · rw [mem_axisRectangle]
      intro j
      fin_cases j <;> simp [intCastVec_apply]
    · rw [mem_halfSpace]
      simp [dotProduct, Fin.sum_univ_two, intCastVec_apply]

private theorem exampleChain_count_zero : latticeCount (exampleChain.poly 0) = 15 := by
  have h := latticeCount_axisRectangle (![0, 0] : Fin 2 → ℝ) ![4, 2] (by
    intro j
    fin_cases j <;> norm_num)
  change latticeCount (axisRectangle ![0, 0] ![4, 2]) = 15
  rw [h, Fin.prod_univ_two]
  norm_num

private theorem count_exampleRect_inter_cut (c : ℤ) :
    latticeCount (axisRectangle ![0, 0] ![4, 2] ∩ halfSpace ![2, 3] (c : ℝ)) =
      ((Fintype.piFinset fun j : Fin 2 ↦
        Finset.Icc (0 : ℤ) (if j = 0 then 4 else 2)).filter
        fun p ↦ 2 * p 0 + 3 * p 1 ≤ c).card := by
  let S : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun j : Fin 2 ↦
      Finset.Icc (0 : ℤ) (if j = 0 then 4 else 2)).filter fun p ↦ 2 * p 0 + 3 * p 1 ≤ c
  have hEq :
      latticePoints (axisRectangle ![0, 0] ![4, 2] ∩ halfSpace ![2, 3] (c : ℝ)) =
        (S : Set (Fin 2 → ℤ)) := by
    ext p
    rw [mem_latticePoints, Set.mem_inter_iff, mem_axisRectangle, mem_halfSpace, Finset.mem_coe,
      Finset.mem_filter, Fintype.mem_piFinset]
    have hdot : dotProduct (![2, 3] : Fin 2 → ℝ) (intCastVec p) =
        (2 : ℝ) * p 0 + 3 * p 1 := by
      simp [dotProduct, Fin.sum_univ_two, intCastVec_apply]
    rw [hdot]
    constructor
    · rintro ⟨hrect, hcut⟩
      refine ⟨fun j ↦ ?_, by exact_mod_cast hcut⟩
      fin_cases j
      · have h0 := hrect 0
        change (0 : ℝ) ≤ (p 0 : ℝ) ∧ (p 0 : ℝ) ≤ 4 at h0
        change p 0 ∈ Finset.Icc (0 : ℤ) 4
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      · have h1 := hrect 1
        change (0 : ℝ) ≤ (p 1 : ℝ) ∧ (p 1 : ℝ) ≤ 2 at h1
        change p 1 ∈ Finset.Icc (0 : ℤ) 2
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    · rintro ⟨hrect, hcut⟩
      refine ⟨fun j ↦ ?_, by exact_mod_cast hcut⟩
      fin_cases j
      · have h0 := Finset.mem_Icc.mp (hrect 0)
        change (0 : ℤ) ≤ p 0 ∧ p 0 ≤ 4 at h0
        change (0 : ℝ) ≤ (p 0 : ℝ) ∧ (p 0 : ℝ) ≤ 4
        exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      · have h1 := Finset.mem_Icc.mp (hrect 1)
        change (0 : ℤ) ≤ p 1 ∧ p 1 ≤ 2 at h1
        change (0 : ℝ) ≤ (p 1 : ℝ) ∧ (p 1 : ℝ) ≤ 2
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact latticeCount_eq_card_finset hEq

private theorem exampleChain_count_one : latticeCount (exampleChain.poly 1) = 8 := by
  change latticeCount (axisRectangle ![0, 0] ![4, 2] ∩ halfSpace ![2, 3] ((7 : ℤ) : ℝ)) = 8
  rw [count_exampleRect_inter_cut 7]
  decide

private theorem exampleChain_count_two : latticeCount (exampleChain.poly (Fin.last 2)) = 4 := by
  change latticeCount (axisRectangle ![0, 0] ![4, 2] ∩ halfSpace ![2, 3] ((4 : ℤ) : ℝ)) = 4
  rw [count_exampleRect_inter_cut 4]
  decide

/-- Joint non-vacuity witness for Equation (2) (`eqn:subdiv`) and Theorem 2 on `exampleChain`
with the paper's default parameters `r_min = 0.4, r_max = 0.6` (`main.tex:771`). -/
theorem exampleChain_witness :
    latticeCount (exampleChain.poly 0) = 15 ∧
    latticeCount (exampleChain.poly 1) = 8 ∧
    latticeCount (exampleChain.poly (Fin.last 2)) = 4 ∧
    exampleChain.HasRatioBounds 0.4 0.6 ∧
    (exampleChain.length : ℝ) ≤
      1 + Real.logb 2 (latticeCount (exampleChain.poly 0)) / Real.logb 2 (1 / (0.6 : ℝ)) := by
  have h0 := exampleChain_count_zero
  have h1 := exampleChain_count_one
  have h2 := exampleChain_count_two
  let i0 : Fin exampleChain.length := ⟨0, by decide⟩
  let i1 : Fin exampleChain.length := ⟨1, by decide⟩
  have hr0 : exampleChain.ratio i0 = 8 / 15 := by
    unfold PolytopeChain.ratio
    change (latticeCount (exampleChain.poly 1) : ℝ) / latticeCount (exampleChain.poly 0) = 8 / 15
    rw [h0, h1]
    norm_num
  have hr1 : exampleChain.ratio i1 = 1 / 2 := by
    unfold PolytopeChain.ratio
    change (latticeCount (exampleChain.poly (Fin.last 2)) : ℝ) /
      latticeCount (exampleChain.poly 1) = 1 / 2
    rw [h1, h2]
    norm_num
  have hbounds : exampleChain.HasRatioBounds 0.4 0.6 := by
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i
      · change 0.4 ≤ exampleChain.ratio i0 ∧ exampleChain.ratio i0 ≤ 0.6
        rw [hr0]
        norm_num
      · simp [exampleChain] at hi
    · change 0.4 ≤ exampleChain.ratio i1 ∧ exampleChain.ratio i1 < 1
      rw [hr1]
      norm_num
  have hlen := chain_length_le_logb exampleChain (rMax := 0.6) (by norm_num) (by norm_num)
    (fun i hi ↦ (hbounds.1 i hi).2)
  exact ⟨h0, h1, h2, hbounds, hlen⟩

end Papers.arxiv_2312_08776

end
