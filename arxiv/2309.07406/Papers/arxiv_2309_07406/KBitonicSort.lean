module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuheng Su, Zhili Chen, "Secure and
   Scalable Circuit-based Protocol for Multi-Party Private Set Intersection", arXiv:2309.07406,
   https://arxiv.org/abs/2309.07406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2309_07406.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: `k`-Bitonic Sort (`KBS`), Exact Comparison Count, and Boolean Circuit

This module formalizes Section 4.1 and Algorithm 1 (`KBS(V, N, U)`) of `arXiv:2309.07406`
(adapted from Gao–Hwang–Lin 1999):

* Functional specification of Algorithm 1 (`kbs`) on power-of-two arrays `Fin (2 ^ p) → α`
  matching Lines 1–21 verbatim (odd-even splitting `Y[i, j] = V[2i + j]`, recursive calls,
  row-wise compare-exchange `C_0[i, *] = Q(B[i, *])`, merge depth `d`, and stride-`2^(d - t)`
  diagonal compare-exchange passes).
* Permutation preservation (`kbs_perm`) and full sorting correctness (`monotone_kbs`) proved via
  the zero-one principle (`kbs_threshold`) and an exact two-column gap invariant (`HasGap`).
* Theory of `k`-bitonic sequences (`IsKBitonic`): concatenating `m` sorted lists in alternating
  ascending/descending order yields a `⌈m / 2⌉`-bitonic sequence (`isKBitonic_alternating`),
  odd-even splitting preserves `k`-bitonicity (`isKBitonic_evenHalf`, `isKBitonic_oddHalf`),
  and the Gao–Hwang–Lin tightened merge (`kbsTight`) sorts every `k`-bitonic sequence.
* Exact comparison count of Algorithm 1 (Section 4.1, L725):
  `kbsComparisons k p = (N / 4) * log₂ N * log₂ (N / 2) + N - 1` for `N = 2 ^ p` (`p ≥ 1`).
* Genuine Zhegalkin Boolean circuit realization `kbsCircuit k p σ` built from `twoSorterCircuit σ`
  with exact evaluation agreement (`eval_kbsCircuit`) and exact non-free gate count
  `2 * σ * kbsComparisons k p` (L725).

## Main definitions

* `Papers.arxiv_2309_07406.cePair`, `kbs`, `kbsTight`: compare-exchange, Algorithm 1, and
  tightened `k`-bitonic sort.
* `Papers.arxiv_2309_07406.boolRuns`, `IsKBitonic`: `k`-bitonic sequence predicate via Boolean
  run counts.
* `Papers.arxiv_2309_07406.kbsComparisons`: exact comparison count of Algorithm 1.
* `Papers.arxiv_2309_07406.kbsCircuit`: Boolean sorting network circuit over
  `Zhegalkin.signature`.

## Main results

* `Papers.arxiv_2309_07406.kbs_perm`, `monotone_kbs`: permutation and sorting correctness of
  Algorithm 1.
* `Papers.arxiv_2309_07406.isKBitonic_alternating`, `monotone_kbsTight`: `k`-bitonic
  construction from `m` locally sorted sets (`k = ⌈m / 2⌉`) and tightened sorting correctness.
* `Papers.arxiv_2309_07406.kbsComparisons_real_eq`: exact L725 comparison count formula.
* `Papers.arxiv_2309_07406.eval_kbsCircuit`, `andCost_kbsCircuit`: functional equivalence and
  exact non-free gate count `2 * σ * kbsComparisons k p`.
-/

public section

namespace Papers.arxiv_2309_07406

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Zhegalkin

private theorem finProdFinEquiv_val {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-! ### Compare-exchange and odd-even indexing (`Y[i, j] = V[2i + j]`) -/

/-- Compare-exchange operation `Q(a, b)` ordering two elements by `key` (Section 4.1, L696). -/
def cePair {α κ : Type*} [LinearOrder κ] (key : α → κ) (a b : α) : α × α :=
  if key b < key a then (b, a) else (a, b)

/-- Even-indexed half `Y[i, 0] = V[2i]` of a length-`2 ^ (p + 1)` sequence
(Algorithm 1, L704). -/
def evenHalf {α : Type*} {p : ℕ} (v : Fin (2 ^ (p + 1)) → α) : Fin (2 ^ p) → α :=
  fun i => v (finProdFinEquiv (i, (0 : Fin 2)))

/-- Odd-indexed half `Y[i, 1] = V[2i + 1]` of a length-`2 ^ (p + 1)` sequence
(Algorithm 1, L704). -/
def oddHalf {α : Type*} {p : ℕ} (v : Fin (2 ^ (p + 1)) → α) : Fin (2 ^ p) → α :=
  fun i => v (finProdFinEquiv (i, (1 : Fin 2)))

/-- Row-wise compare-exchange `C₀[i, *] = Q(b₀ i, b₁ i)` (Algorithm 1, L708–710). -/
def rowCompareStep {α κ : Type*} [LinearOrder κ] (key : α → κ) {h : ℕ}
    (b0 b1 : Fin h → α) : Fin h → α × α :=
  fun i => cePair key (b0 i) (b1 i)

/-- Single stride-`δ` diagonal compare-exchange pass (Algorithm 1, L717–719):
for every `i < h - δ`, compare-exchanges `(c i).2` and `(c (i + δ)).1`. -/
def strideStep {α κ : Type*} [LinearOrder κ] (key : α → κ) {h : ℕ} (δ : ℕ)
    (c : Fin h → α × α) : Fin h → α × α :=
  fun j =>
    (if hge : δ ≤ j.val then (cePair key (c ⟨j.val - δ, by omega⟩).2 (c j).1).2 else (c j).1,
     if hlt : j.val + δ < h then (cePair key (c j).2 (c ⟨j.val + δ, hlt⟩).1).1 else (c j).2)

/-- Stride loop (Algorithm 1, L715–720): applies `strideStep` for strides
`δ = 2 ^ (d - 1), 2 ^ (d - 2), ..., 2 ^ 0`. -/
def strideLoop {α κ : Type*} [LinearOrder κ] (key : α → κ) {h : ℕ} :
    ℕ → (Fin h → α × α) → Fin h → α × α
  | 0, c => c
  | d + 1, c => strideLoop key d (strideStep key (2 ^ d) c)

/-- Flatten a two-column matrix `C[0 : h - 1, 0 : 1]` into `U[2i + j] = C[i, j]`
(Algorithm 1, L721). -/
def interleave {α : Type*} {p : ℕ} (c : Fin (2 ^ p) → α × α) : Fin (2 ^ (p + 1)) → α :=
  fun idx =>
    let ij := finProdFinEquiv.symm idx
    if ij.2 = 0 then (c ij.1).1 else (c ij.1).2

/-- Value of `evenHalf v` at index `i`. -/
theorem evenHalf_eq_at {α : Type*} {p : ℕ} (v : Fin (2 ^ (p + 1)) → α) (i : Fin (2 ^ p)) :
    evenHalf v i = v (finProdFinEquiv (i, (0 : Fin 2))) := by rfl

/-- Value of `oddHalf v` at index `i`. -/
theorem oddHalf_eq_at {α : Type*} {p : ℕ} (v : Fin (2 ^ (p + 1)) → α) (i : Fin (2 ^ p)) :
    oddHalf v i = v (finProdFinEquiv (i, (1 : Fin 2))) := by rfl

/-- Value of `interleave c` at pair index `finProdFinEquiv (i, r)`. -/
theorem interleave_pair {α : Type*} {p : ℕ} (c : Fin (2 ^ p) → α × α) (i : Fin (2 ^ p))
    (r : Fin 2) : interleave c (finProdFinEquiv (i, r)) = if r = 0 then (c i).1 else (c i).2 := by
  simp only [interleave, Equiv.symm_apply_apply]

/-- Extracting the even half after `interleave` recovers the first column. -/
@[simp]
theorem evenHalf_interleave {α : Type*} {p : ℕ} (c : Fin (2 ^ p) → α × α) (i : Fin (2 ^ p)) :
    evenHalf (interleave c) i = (c i).1 := by
  simp only [evenHalf, interleave, Equiv.symm_apply_apply, ↓reduceIte]

/-- Extracting the odd half after `interleave` recovers the second column. -/
@[simp]
theorem oddHalf_interleave {α : Type*} {p : ℕ} (c : Fin (2 ^ p) → α × α) (i : Fin (2 ^ p)) :
    oddHalf (interleave c) i = (c i).2 := by
  simp only [oddHalf, interleave, Equiv.symm_apply_apply, Fin.reduceEq, ↓reduceIte]

/-- Merge depth `d` of Algorithm 1 (L711–714) for `N = 2 ^ (p + 1)`:
`d = ⌈log₂ N⌉ = p + 1`, decremented by `1` when `N ≤ 2 * k`. -/
def kbsMergeDepth (k p : ℕ) : ℕ :=
  if 2 ^ (p + 1) ≤ 2 * k then p else p + 1

/-- Tightened Gao–Hwang–Lin `k`-bitonic merge depth `min (Nat.clog 2 k) p` for
`N = 2 ^ (p + 1)`. -/
def kbsTightDepth (k p : ℕ) : ℕ :=
  min (Nat.clog 2 k) p

/-- Generic odd-even merge-sort skeleton parameterized by merge depth schedule `depthFn`. -/
private def kbsGen {α κ : Type*} [LinearOrder κ] (key : α → κ) (depthFn : ℕ → ℕ) :
    (p : ℕ) → (Fin (2 ^ p) → α) → Fin (2 ^ p) → α
  | 0, v => v
  | p + 1, v =>
    let b0 := kbsGen key depthFn p (evenHalf v)
    let b1 := kbsGen key depthFn p (oddHalf v)
    let c0 := rowCompareStep key b0 b1
    let cd := strideLoop key (depthFn p) c0
    interleave cd

/-- Algorithm 1 (`KBS(V, N, U)`, Section 4.1 L698–723) for `N = 2 ^ p`. -/
def kbs {α κ : Type*} [LinearOrder κ] (key : α → κ) (k : ℕ) :
    (p : ℕ) → (Fin (2 ^ p) → α) → Fin (2 ^ p) → α :=
  kbsGen key (kbsMergeDepth k)

/-- Tightened `k`-bitonic sort using merge depth `min (⌈log₂ k⌉) p`. -/
def kbsTight {α κ : Type*} [LinearOrder κ] (key : α → κ) (k : ℕ) :
    (p : ℕ) → (Fin (2 ^ p) → α) → Fin (2 ^ p) → α :=
  kbsGen key (kbsTightDepth k)

/-- Base case `p = 0` of Algorithm 1 (`N = 1`, L701–703). -/
@[simp]
theorem kbs_zero {α κ : Type*} [LinearOrder κ] (key : α → κ) (k : ℕ) (v : Fin (2 ^ 0) → α) :
    kbs key k 0 v = v := by rfl

/-- Recursive step `p + 1` of Algorithm 1 (L704–721). -/
theorem kbs_succ {α κ : Type*} [LinearOrder κ] (key : α → κ) (k p : ℕ)
    (v : Fin (2 ^ (p + 1)) → α) :
    kbs key k (p + 1) v =
      interleave (strideLoop key (kbsMergeDepth k p)
        (rowCompareStep key (kbs key k p (evenHalf v)) (kbs key k p (oddHalf v)))) := by rfl

/-! ### Permutation preservation (`kbs_perm`, `kbsTight_perm`) -/

private theorem count_ofFn_eq_sum {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = ∑ i : Fin n, if f i = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    by_cases hx : f 0 = x <;> simp [hx, Nat.add_comm]

private theorem sum_interleave {α : Type*} {p : ℕ} (c : Fin (2 ^ p) → α × α) (g : α → ℕ) :
    ∑ idx : Fin (2 ^ (p + 1)), g (interleave c idx) =
      ∑ i : Fin (2 ^ p), (g (c i).1 + g (c i).2) := by
  calc ∑ idx : Fin (2 ^ (p + 1)), g (interleave c idx)
      = ∑ ij : Fin (2 ^ p) × Fin 2, g (interleave c (finProdFinEquiv ij)) :=
        (Equiv.sum_comp (finProdFinEquiv (m := 2 ^ p) (n := 2)) _).symm
    _ = ∑ i : Fin (2 ^ p), (g (c i).1 + g (c i).2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [interleave, Fin.sum_univ_two]

private theorem sum_even_add_odd {α : Type*} {p : ℕ} (v : Fin (2 ^ (p + 1)) → α) (g : α → ℕ) :
    (∑ i : Fin (2 ^ p), g (evenHalf v i)) + (∑ i : Fin (2 ^ p), g (oddHalf v i)) =
      ∑ idx : Fin (2 ^ (p + 1)), g (v idx) := by
  calc (∑ i : Fin (2 ^ p), g (evenHalf v i)) + (∑ i : Fin (2 ^ p), g (oddHalf v i))
      = ∑ i : Fin (2 ^ p), ∑ b : Fin 2, g (v (finProdFinEquiv (i, b))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [evenHalf, oddHalf, Fin.sum_univ_two]
    _ = ∑ ij : Fin (2 ^ p) × Fin 2, g (v (finProdFinEquiv ij)) :=
        (Fintype.sum_prod_type (fun ij : Fin (2 ^ p) × Fin 2 => g (v (finProdFinEquiv ij)))).symm
    _ = ∑ idx : Fin (2 ^ (p + 1)), g (v idx) :=
        Equiv.sum_comp (finProdFinEquiv (m := 2 ^ p) (n := 2)) (fun idx => g (v idx))

private theorem sum_cePair {α κ : Type*} [LinearOrder κ] (key : α → κ) (g : α → ℕ) (a b : α) :
    g (cePair key a b).1 + g (cePair key a b).2 = g a + g b := by
  unfold cePair
  split_ifs <;> simp [Nat.add_comm]

private theorem sum_shift_fin {h : ℕ} (δ : ℕ) (f : ∀ i : Fin h, i.val + δ < h → ℕ) :
    (∑ j : Fin h, if hge : δ ≤ j.val then f ⟨j.val - δ, by omega⟩ (by dsimp; omega) else 0) =
    (∑ i : Fin h, if hlt : i.val + δ < h then f i hlt else 0) := by
  conv_lhs =>
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin h => δ ≤ j.val)
      (fun j _ hne => by by_contra hge; exact hne (dite_eq_right_iff.mpr fun h => absurd h hge))]
  conv_rhs =>
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin h => i.val + δ < h)
      (fun i _ hne => by by_contra hlt; exact hne (dite_eq_right_iff.mpr fun h => absurd h hlt))]
  refine Finset.sum_bij'
    (fun j _ => ⟨j.val - δ, by have := j.isLt; omega⟩)
    (fun i hi => ⟨i.val + δ, (Finset.mem_filter.mp hi).2⟩)
    (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
    (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩)
    (fun j hj => Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega))
    (fun i _ => Fin.ext (by dsimp; omega))
    (fun j hj => by
      have hge := (Finset.mem_filter.mp hj).2
      have hlt : (⟨j.val - δ, by have := j.isLt; omega⟩ : Fin h).val + δ < h := by dsimp; omega
      simp only [hge, hlt, ↓reduceDIte])

private theorem sum_strideStep {α κ : Type*} [LinearOrder κ] (key : α → κ) {h : ℕ} (δ : ℕ)
    (c : Fin h → α × α) (g : α → ℕ) :
    ∑ j : Fin h, (g (strideStep key δ c j).1 + g (strideStep key δ c j).2) =
      ∑ j : Fin h, (g (c j).1 + g (c j).2) := by
  simp only [strideStep, Finset.sum_add_distrib]
  have hL : ∑ j : Fin h, g (if hge : δ ≤ j.val then
      (cePair key (c ⟨j.val - δ, by omega⟩).2 (c j).1).2 else (c j).1) =
      (∑ j : Fin h, if δ ≤ j.val then 0 else g (c j).1) +
      (∑ j : Fin h, if hge : δ ≤ j.val then
        g (cePair key (c ⟨j.val - δ, by omega⟩).2 (c j).1).2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
  have hR : ∑ j : Fin h, g (if hlt : j.val + δ < h then
      (cePair key (c j).2 (c ⟨j.val + δ, hlt⟩).1).1 else (c j).2) =
      (∑ j : Fin h, if j.val + δ < h then 0 else g (c j).2) +
      (∑ j : Fin h, if hlt : j.val + δ < h then
        g (cePair key (c j).2 (c ⟨j.val + δ, hlt⟩).1).1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
  have hshift :
      (∑ j : Fin h, if hge : δ ≤ j.val then
        g (cePair key (c ⟨j.val - δ, by omega⟩).2 (c j).1).2 else 0) =
      (∑ i : Fin h, if hlt : i.val + δ < h then
        g (cePair key (c i).2 (c ⟨i.val + δ, hlt⟩).1).2 else 0) := by
    trans (∑ j : Fin h, if hge : δ ≤ j.val then
      g (cePair key (c ⟨j.val - δ, by omega⟩).2
        (c ⟨(⟨j.val - δ, by omega⟩ : Fin h).val + δ, by dsimp; omega⟩).1).2 else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hge : δ ≤ j.val
      · simp only [hge, ↓reduceDIte]
        have hjeq : (⟨j.val - δ + δ, by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
        simp only [hjeq]
      · simp only [hge, ↓reduceDIte]
    · exact sum_shift_fin δ fun i hlt => g (cePair key (c i).2 (c ⟨i.val + δ, hlt⟩).1).2
  have hshift1 :
      (∑ j : Fin h, if δ ≤ j.val then g (c j).1 else 0) =
      (∑ i : Fin h, if hlt : i.val + δ < h then g (c ⟨i.val + δ, hlt⟩).1 else 0) := by
    trans (∑ j : Fin h, if hge : δ ≤ j.val then
      g (c ⟨(⟨j.val - δ, by omega⟩ : Fin h).val + δ, by dsimp; omega⟩).1 else 0)
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hge : δ ≤ j.val
      · simp only [hge, ↓reduceDIte, ↓reduceIte]
        have hjeq : (⟨j.val - δ + δ, by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
        simp only [hjeq]
      · simp only [hge, ↓reduceDIte, ↓reduceIte]
    · exact sum_shift_fin δ fun i hlt => g (c ⟨i.val + δ, hlt⟩).1
  have hpair :
      (∑ i : Fin h, if hlt : i.val + δ < h then
        g (cePair key (c i).2 (c ⟨i.val + δ, hlt⟩).1).2 else 0) +
      (∑ i : Fin h, if hlt : i.val + δ < h then
        g (cePair key (c i).2 (c ⟨i.val + δ, hlt⟩).1).1 else 0) =
      (∑ i : Fin h, if i.val + δ < h then g (c i).2 else 0) +
      (∑ j : Fin h, if δ ≤ j.val then g (c j).1 else 0) := by
    rw [hshift1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : i.val + δ < h
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have hs := sum_cePair key g (c i).2 (c ⟨i.val + δ, hlt⟩).1
      omega
    · simp [hlt]
  have h1 : (∑ j : Fin h, if δ ≤ j.val then 0 else g (c j).1) +
      (∑ j : Fin h, if δ ≤ j.val then g (c j).1 else 0) =
      ∑ j : Fin h, g (c j).1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
  have h2 : (∑ j : Fin h, if j.val + δ < h then 0 else g (c j).2) +
      (∑ i : Fin h, if i.val + δ < h then g (c i).2 else 0) =
      ∑ j : Fin h, g (c j).2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
  rw [hL, hR, hshift]
  omega

private theorem sum_strideLoop {α κ : Type*} [LinearOrder κ] (key : α → κ) {h : ℕ} (d : ℕ)
    (c : Fin h → α × α) (g : α → ℕ) :
    ∑ j : Fin h, (g (strideLoop key d c j).1 + g (strideLoop key d c j).2) =
      ∑ j : Fin h, (g (c j).1 + g (c j).2) := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    simp only [strideLoop, ih, sum_strideStep]

private theorem kbsGen_perm {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (depthFn : ℕ → ℕ) :
    ∀ (p : ℕ) (v : Fin (2 ^ p) → α), (List.ofFn (kbsGen key depthFn p v)).Perm (List.ofFn v) := by
  classical
  intro p
  induction p with
  | zero => intro v; exact List.Perm.refl _
  | succ p ih =>
    intro v
    rw [List.perm_iff_count]
    intro x
    rw [count_ofFn_eq_sum, count_ofFn_eq_sum]
    let g : α → ℕ := fun a => if a = x then 1 else 0
    have h0 := List.perm_iff_count.mp (ih (evenHalf v)) x
    have h1 := List.perm_iff_count.mp (ih (oddHalf v)) x
    rw [count_ofFn_eq_sum, count_ofFn_eq_sum] at h0 h1
    change ∑ idx : Fin (2 ^ (p + 1)), g (interleave (strideLoop key (depthFn p)
        (rowCompareStep key (kbsGen key depthFn p (evenHalf v))
          (kbsGen key depthFn p (oddHalf v)))) idx) =
      ∑ idx : Fin (2 ^ (p + 1)), g (v idx)
    calc
      ∑ idx : Fin (2 ^ (p + 1)), g (interleave _ idx)
        = ∑ i : Fin (2 ^ p), (g (strideLoop key (depthFn p) _ i).1 +
            g (strideLoop key (depthFn p) _ i).2) := sum_interleave _ g
      _ = ∑ i : Fin (2 ^ p), (g (rowCompareStep key _ _ i).1 +
            g (rowCompareStep key _ _ i).2) := sum_strideLoop key (depthFn p) _ g
      _ = (∑ i : Fin (2 ^ p), g (kbsGen key depthFn p (evenHalf v) i)) +
            (∑ i : Fin (2 ^ p), g (kbsGen key depthFn p (oddHalf v) i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => sum_cePair key g _ _
      _ = (∑ i : Fin (2 ^ p), g (evenHalf v i)) + (∑ i : Fin (2 ^ p), g (oddHalf v i)) := by
            rw [h0, h1]
      _ = ∑ idx : Fin (2 ^ (p + 1)), g (v idx) := sum_even_add_odd v g

/-- Algorithm 1 (`kbs`) outputs a permutation of its input array. -/
theorem kbs_perm {α κ : Type*} [LinearOrder κ] (key : α → κ) (k p : ℕ)
    (v : Fin (2 ^ p) → α) :
    (List.ofFn (kbs key k p v)).Perm (List.ofFn v) :=
  kbsGen_perm key (kbsMergeDepth k) p v

/-- Tightened `k`-bitonic sort (`kbsTight`) outputs a permutation of its input array. -/
theorem kbsTight_perm {α κ : Type*} [LinearOrder κ] (key : α → κ) (k p : ℕ)
    (v : Fin (2 ^ p) → α) :
    (List.ofFn (kbsTight key k p v)).Perm (List.ofFn v) :=
  kbsGen_perm key (kbsTightDepth k) p v

/-! ### Zero-one principle and two-column gap invariant (`HasGap`) -/

/-- Threshold map `a ↦ decide (pivot ≤ key a)` for the zero-one principle. -/
private def thr {α κ : Type*} [LinearOrder κ] (key : α → κ) (pivot : κ) (a : α) : Bool :=
  decide (pivot ≤ key a)

private theorem thr_cePair {α κ : Type*} [LinearOrder κ] (key : α → κ) (pivot : κ) (a b : α) :
    (thr key pivot (cePair key a b).1, thr key pivot (cePair key a b).2) =
      cePair id (thr key pivot a) (thr key pivot b) := by
  unfold cePair thr
  by_cases h : key b < key a
  · by_cases ha : pivot ≤ key a <;> by_cases hb : pivot ≤ key b
    · simp [h, ha, hb]
    · simp [h, ha, hb]
    · exact False.elim (ha (hb.trans h.le))
    · simp [h, ha, hb]
  · by_cases ha : pivot ≤ key a <;> by_cases hb : pivot ≤ key b
    · simp [h, ha, hb]
    · exact False.elim (hb (ha.trans (le_of_not_gt h)))
    · simp [h, ha, hb]
    · simp [h, ha, hb]

private theorem thr_strideStep {α κ : Type*} [LinearOrder κ] (key : α → κ) (pivot : κ)
    {h : ℕ} (δ : ℕ) (c : Fin h → α × α) :
    (fun j => (thr key pivot (strideStep key δ c j).1, thr key pivot (strideStep key δ c j).2)) =
      strideStep id δ (fun j => (thr key pivot (c j).1, thr key pivot (c j).2)) := by
  funext j
  simp only [strideStep]
  refine Prod.ext ?_ ?_
  · dsimp only
    by_cases hge : δ ≤ j.val
    · simp only [hge, ↓reduceDIte]
      exact congrArg Prod.snd (thr_cePair key pivot _ _)
    · simp only [hge, ↓reduceDIte]
  · dsimp only
    by_cases hlt : j.val + δ < h
    · simp only [hlt, ↓reduceDIte]
      exact congrArg Prod.fst (thr_cePair key pivot _ _)
    · simp only [hlt, ↓reduceDIte]

private theorem thr_strideLoop {α κ : Type*} [LinearOrder κ] (key : α → κ) (pivot : κ)
    {h : ℕ} (d : ℕ) (c : Fin h → α × α) :
    (fun j => (thr key pivot (strideLoop key d c j).1, thr key pivot (strideLoop key d c j).2)) =
      strideLoop id d (fun j => (thr key pivot (c j).1, thr key pivot (c j).2)) := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    simp only [strideLoop, ih, thr_strideStep]

private theorem thr_kbsGen {α κ : Type*} [LinearOrder κ] (key : α → κ) (pivot : κ)
    (depthFn : ℕ → ℕ) : ∀ (p : ℕ) (v : Fin (2 ^ p) → α),
    thr key pivot ∘ kbsGen key depthFn p v = kbsGen id depthFn p (thr key pivot ∘ v)
  | 0, _ => rfl
  | p + 1, v => by
    funext idx
    have ih0 := thr_kbsGen key pivot depthFn p (evenHalf v)
    have ih1 := thr_kbsGen key pivot depthFn p (oddHalf v)
    have hrow : (fun i => (thr key pivot (rowCompareStep key (kbsGen key depthFn p (evenHalf v))
        (kbsGen key depthFn p (oddHalf v)) i).1,
      thr key pivot (rowCompareStep key (kbsGen key depthFn p (evenHalf v))
        (kbsGen key depthFn p (oddHalf v)) i).2)) =
        rowCompareStep id (kbsGen id depthFn p (evenHalf (thr key pivot ∘ v)))
          (kbsGen id depthFn p (oddHalf (thr key pivot ∘ v))) := by
      funext i
      simp only [rowCompareStep]
      rw [thr_cePair]
      have he : thr key pivot (kbsGen key depthFn p (evenHalf v) i) =
          kbsGen id depthFn p (evenHalf (thr key pivot ∘ v)) i := congrFun ih0 i
      have ho : thr key pivot (kbsGen key depthFn p (oddHalf v) i) =
          kbsGen id depthFn p (oddHalf (thr key pivot ∘ v)) i := congrFun ih1 i
      rw [he, ho]
    have hloop := thr_strideLoop key pivot (depthFn p)
      (rowCompareStep key (kbsGen key depthFn p (evenHalf v))
        (kbsGen key depthFn p (oddHalf v)))
    rw [hrow] at hloop
    simp only [Function.comp_apply, kbsGen, interleave]
    split_ifs with h2
    · exact congrArg Prod.fst (congrFun hloop _)
    · exact congrArg Prod.snd (congrFun hloop _)

/-- Two-column gap invariant for Boolean matrices `c : Fin h → Bool × Bool`:
column 0 has `b` leading `false`s followed by `true`s, column 1 has `a` leading `false`s
followed by `true`s, with `a ≤ b ≤ h`. -/
private def HasGap {h : ℕ} (a b : ℕ) (c : Fin h → Bool × Bool) : Prop :=
  a ≤ b ∧ b ≤ h ∧ ∀ i : Fin h, (c i).1 = decide (b ≤ i.val) ∧ (c i).2 = decide (a ≤ i.val)

private theorem card_filter_fin_lt {h z : ℕ} (hz : z ≤ h) :
    (Finset.univ.filter fun i : Fin h => i.val < z).card = z := by
  have hbij : (Finset.univ.filter fun i : Fin h => i.val < z) =
      (Finset.range z).attach.image fun x => ⟨x.1, by
        have := Finset.mem_range.mp x.2; omega⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨m, hm, hmi⟩ => by rw [← hmi]; exact hm⟩
  rw [hbij, Finset.card_image_of_injective _
      (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
    Finset.card_attach, Finset.card_range]

private theorem monotone_bool_exists_zeroCount {h : ℕ} (u : Fin h → Bool) (hu : Monotone u) :
    ∃ z ≤ h, ∀ i : Fin h, u i = decide (z ≤ i.val) := by
  let s := Finset.univ.filter (fun i : Fin h => u i = false)
  refine ⟨s.card, (Finset.card_le_univ s).trans (by simp), fun i => ?_⟩
  have hlt_iff (j : Fin h) : u j = false ↔ j.val < s.card := by
    have hsub : ∀ j : Fin h, u j = false → ∀ k : Fin h, k.val ≤ j.val → u k = false := by
      intro j hj k hkj
      have hle := hu (show k ≤ j from hkj)
      rw [hj] at hle
      exact Bool.eq_false_iff.mpr fun ht => by rw [ht] at hle; exact Bool.noConfusion (hle rfl)
    constructor
    · intro hj
      have hinc : (Finset.univ.filter fun k : Fin h => k.val < j.val + 1) ⊆ s := fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hk ⊢
        exact hsub j hj k (by omega)
      have hcard := Finset.card_le_card hinc
      rw [card_filter_fin_lt (by omega)] at hcard
      omega
    · intro hlt
      by_contra hne
      have htrue : u j = true := Bool.eq_true_of_not_eq_false hne
      have hinc : s ⊆ Finset.univ.filter fun k : Fin h => k.val < j.val := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hk ⊢
        by_contra hge
        have hle := hu (show j ≤ k from Nat.le_of_not_lt hge)
        rw [htrue, hk] at hle
        exact Bool.noConfusion (hle rfl)
      have hcard := Finset.card_le_card hinc
      rw [card_filter_fin_lt (by omega)] at hcard
      omega
  cases hui : u i with
  | false =>
    have := (hlt_iff i).mp hui
    simp [show ¬ s.card ≤ i.val by omega]
  | true =>
    have hnot : ¬ i.val < s.card := fun h => by
      have := (hlt_iff i).mpr h
      rw [hui] at this
      cases this
    simp [show s.card ≤ i.val by omega]

private theorem hasGap_rowCompareStep {h : ℕ} {b0 b1 : Fin h → Bool} {z0 z1 : ℕ}
    (hz0 : z0 ≤ h) (hz1 : z1 ≤ h)
    (hb0 : ∀ i : Fin h, b0 i = decide (z0 ≤ i.val))
    (hb1 : ∀ i : Fin h, b1 i = decide (z1 ≤ i.val)) :
    HasGap (min z0 z1) (max z0 z1) (rowCompareStep id b0 b1) := by
  refine ⟨min_le_max, max_le hz0 hz1, fun i => ?_⟩
  simp only [rowCompareStep, cePair, id_eq, hb0 i, hb1 i, max_le_iff, min_le_iff]
  by_cases h0 : z0 ≤ i.val <;> by_cases h1 : z1 ≤ i.val <;>
    simp only [h0, h1, decide_true, decide_false, and_true, and_false, or_true, or_false] <;> decide

private theorem hasGap_strideStep {h a b δ : ℕ} {c : Fin h → Bool × Bool}
    (hc : HasGap a b c) (hgap : b - a ≤ 2 * δ) :
    ∃ a' b', HasGap a' b' (strideStep id δ c) ∧ b' - a' ≤ δ := by
  rcases hc with ⟨hab, hbh, hval⟩
  by_cases hle : b - a ≤ δ
  · refine ⟨a, b, ⟨hab, hbh, fun j => ?_⟩, hle⟩
    simp only [strideStep, cePair, id_eq]
    constructor
    · by_cases hge : δ ≤ j.val
      · simp only [hge, ↓reduceDIte, (hval ⟨j.val - δ, by omega⟩).2, (hval j).1]
        by_cases hj : b ≤ j.val
        · by_cases ha : a ≤ j.val - δ <;> simp only [hj, ha, decide_true, decide_false] <;> decide
        · have hnot : ¬ a ≤ j.val - δ := by omega
          simp only [hj, hnot, decide_false]; decide
      · simp only [hge, ↓reduceDIte, (hval j).1]
    · by_cases hlt : j.val + δ < h
      · simp only [hlt, ↓reduceDIte, (hval j).2, (hval ⟨j.val + δ, hlt⟩).1]
        by_cases hj : a ≤ j.val
        · have hb' : b ≤ j.val + δ := by omega
          simp only [hj, hb', decide_true]; decide
        · by_cases hb' : b ≤ j.val + δ <;> simp only [hj, hb', decide_true, decide_false] <;> decide
      · simp only [hlt, ↓reduceDIte, (hval j).2]
  · refine ⟨b - δ, a + δ, ⟨by omega, by omega, fun j => ?_⟩, by omega⟩
    simp only [strideStep, cePair, id_eq]
    constructor
    · by_cases hge : δ ≤ j.val
      · simp only [hge, ↓reduceDIte, (hval ⟨j.val - δ, by omega⟩).2, (hval j).1]
        by_cases hj1 : a + δ ≤ j.val
        · have h1 : a ≤ j.val - δ := by omega
          by_cases hj2 : b ≤ j.val <;>
            simp only [hj1, h1, hj2, decide_true, decide_false] <;> decide
        · have h1 : ¬ a ≤ j.val - δ := by omega
          have h2 : ¬ b ≤ j.val := by omega
          simp only [hj1, h1, h2, decide_false]; decide
      · simp only [hge, ↓reduceDIte, (hval j).1]
        have h1 : ¬ b ≤ j.val := by omega
        have h2 : ¬ a + δ ≤ j.val := by omega
        simp [h1, h2]
    · by_cases hlt : j.val + δ < h
      · simp only [hlt, ↓reduceDIte, (hval j).2, (hval ⟨j.val + δ, hlt⟩).1]
        by_cases hj1 : b - δ ≤ j.val
        · have h1 : a ≤ j.val := by omega
          have h2 : b ≤ j.val + δ := by omega
          simp only [hj1, h1, h2, decide_true]; decide
        · have h2 : ¬ b ≤ j.val + δ := by omega
          by_cases h1 : a ≤ j.val <;>
            simp only [hj1, h1, h2, decide_true, decide_false] <;> decide
      · simp only [hlt, ↓reduceDIte, (hval j).2]
        have h1 : a ≤ j.val := by omega
        have h2 : b - δ ≤ j.val := by omega
        simp [h1, h2]

private theorem hasGap_strideLoop {h : ℕ} :
    ∀ (d a b : ℕ) (c : Fin h → Bool × Bool),
      HasGap a b c → b - a ≤ 2 ^ d →
      ∃ a' b', HasGap a' b' (strideLoop id d c) ∧ b' - a' ≤ 1
  | 0, a, b, c, hc, hgap => ⟨a, b, hc, hgap⟩
  | d + 1, a, b, c, hc, hgap => by
    have hgap' : b - a ≤ 2 * 2 ^ d := by rw [Nat.pow_succ] at hgap; omega
    obtain ⟨a₁, b₁, hc₁, hle₁⟩ := hasGap_strideStep hc hgap'
    exact hasGap_strideLoop d a₁ b₁ (strideStep id (2 ^ d) c) hc₁ hle₁

private theorem monotone_interleave_of_hasGap {p a b : ℕ} {c : Fin (2 ^ p) → Bool × Bool}
    (hc : HasGap a b c) (hgap : b - a ≤ 1) :
    Monotone (interleave c) := by
  rcases hc with ⟨hab, _, hval⟩
  intro x y hxy
  obtain ⟨⟨x1, x2⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨y1, y2⟩, rfl⟩ := finProdFinEquiv.surjective y
  have hle : 2 * x1.val + x2.val ≤ 2 * y1.val + y2.val := by
    have hxy' : (finProdFinEquiv (x1, x2)).val ≤ (finProdFinEquiv (y1, y2)).val := hxy
    rw [finProdFinEquiv_val, finProdFinEquiv_val] at hxy'
    omega
  have hx2 : x2.val < 2 := x2.isLt
  have hy2 : y2.val < 2 := y2.isLt
  simp only [interleave, Equiv.symm_apply_apply]
  split_ifs with h1 h2 h2
  · rw [(hval x1).1, (hval y1).1]
    have : x2.val = 0 := congrArg Fin.val h1
    have : y2.val = 0 := congrArg Fin.val h2
    by_cases hbx : b ≤ x1.val
    · simp [hbx, show b ≤ y1.val by omega]
    · simp [hbx]
  · rw [(hval x1).1, (hval y1).2]
    have : x2.val = 0 := congrArg Fin.val h1
    by_cases hbx : b ≤ x1.val
    · simp [hbx, show a ≤ y1.val by omega]
    · simp [hbx]
  · rw [(hval x1).2, (hval y1).1]
    have : x2.val = 1 := by have : x2.val ≠ 0 := fun h0 => h1 (Fin.ext h0); omega
    have : y2.val = 0 := congrArg Fin.val h2
    by_cases hax : a ≤ x1.val
    · simp [hax, show b ≤ y1.val by omega]
    · simp [hax]
  · rw [(hval x1).2, (hval y1).2]
    have : x2.val = 1 := by have : x2.val ≠ 0 := fun h0 => h1 (Fin.ext h0); omega
    by_cases hax : a ≤ x1.val
    · simp [hax, show a ≤ y1.val by omega]
    · simp [hax]

private theorem monotone_kbs_bool (k : ℕ) :
    ∀ (p : ℕ) (v : Fin (2 ^ p) → Bool), Monotone (kbs id k p v)
  | 0, v => fun i j _ => by
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [hij]
  | p + 1, v => by
    have hm0 := monotone_kbs_bool k p (evenHalf v)
    have hm1 := monotone_kbs_bool k p (oddHalf v)
    obtain ⟨z0, hz0, hb0⟩ := monotone_bool_exists_zeroCount _ hm0
    obtain ⟨z1, hz1, hb1⟩ := monotone_bool_exists_zeroCount _ hm1
    have hgap0 := hasGap_rowCompareStep hz0 hz1 hb0 hb1
    have hdiff : max z0 z1 - min z0 z1 ≤ 2 ^ (kbsMergeDepth k p) := by
      have h1 : max z0 z1 - min z0 z1 ≤ 2 ^ p := by omega
      have h2 : p ≤ kbsMergeDepth k p := by
        unfold kbsMergeDepth
        split_ifs <;> omega
      exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
    obtain ⟨a', b', hc', hle'⟩ := hasGap_strideLoop (kbsMergeDepth k p) _ _ _ hgap0 hdiff
    exact monotone_interleave_of_hasGap hc' hle'

/-- **Sorting correctness of Algorithm 1 (`KBS`)** (Section 4.1, L698–723):
for every linear order `κ`, key projection `key : α → κ`, parameter `k`, and power-of-two array
`v : Fin (2 ^ p) → α`, `kbs key k p v` is monotonically nondecreasing in `key`. -/
theorem monotone_kbs {α κ : Type*} [LinearOrder κ] (key : α → κ) (k p : ℕ)
    (v : Fin (2 ^ p) → α) :
    Monotone (key ∘ kbs key k p v) := by
  intro i j hij
  by_contra hlt
  have hgt : key (kbs key k p v j) < key (kbs key k p v i) := lt_of_not_ge hlt
  let pivot := key (kbs key k p v i)
  have hmono := monotone_kbs_bool k p (thr key pivot ∘ v) hij
  have heq := thr_kbsGen key pivot (kbsMergeDepth k) p v
  have hi : thr key pivot (kbs key k p v i) = true := by simp [thr, pivot]
  have hj : thr key pivot (kbs key k p v j) = false := by simp [thr, pivot, not_le.mpr hgt]
  have hci : kbs id k p (thr key pivot ∘ v) i = true := by
    change kbsGen id (kbsMergeDepth k) p (thr key pivot ∘ v) i = true
    rw [← congrFun heq i]; exact hi
  have hcj : kbs id k p (thr key pivot ∘ v) j = false := by
    change kbsGen id (kbsMergeDepth k) p (thr key pivot ∘ v) j = false
    rw [← congrFun heq j]; exact hj
  rw [hci, hcj] at hmono
  exact Bool.noConfusion (hmono rfl)

/-! ### `k`-Bitonic sequences (`IsKBitonic`) and tightened Gao–Hwang–Lin merge (`kbsTight`) -/

/-- Number of maximal contiguous `true`-runs in a Boolean array `v : Fin n → Bool`, counted by
their starting positions. -/
def boolRuns {n : ℕ} (v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    v i = true ∧ ∀ h : 0 < i.val, v ⟨i.val - 1, by omega⟩ = false).card

/-- A sequence `v : Fin n → α` is `k`-bitonic with respect to `key` if every thresholded Boolean
projection `i ↦ decide (pivot ≤ key (v i))` has at most `k` maximal `true`-runs
(Section 4.1, L694–696). -/
def IsKBitonic {α κ : Type*} [LinearOrder κ] (key : α → κ) (k : ℕ) {n : ℕ}
    (v : Fin n → α) : Prop :=
  ∀ pivot : κ, boolRuns (fun i => decide (pivot ≤ key (v i))) ≤ k

/-- Concatenating `m` locally sorted lists of length `n` in alternating ascending/descending order
yields a `⌈m / 2⌉`-bitonic sequence (Section 4.1, L694). -/
theorem isKBitonic_alternating {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {m n : ℕ} (lists : Fin m → Fin n → α)
    (heven : ∀ i : Fin m, i.val % 2 = 0 → Monotone (key ∘ lists i))
    (hodd : ∀ i : Fin m, i.val % 2 = 1 → Antitone (key ∘ lists i)) :
    IsKBitonic key ((m + 1) / 2)
      (fun idx : Fin (m * n) =>
        let p := finProdFinEquiv.symm idx
        lists p.1 p.2) := by
  intro pivot
  let b : Fin (m * n) → Bool := fun idx =>
    let p := finProdFinEquiv.symm idx
    decide (pivot ≤ key (lists p.1 p.2))
  let S := Finset.univ.filter fun idx : Fin (m * n) =>
    b idx = true ∧ ∀ h : 0 < idx.val, b ⟨idx.val - 1, by omega⟩ = false
  have hcard : S.card ≤ (Finset.univ : Finset (Fin ((m + 1) / 2))).card := by
    refine Finset.card_le_card_of_injOn
      (fun idx => ⟨(finProdFinEquiv.symm idx).1.val / 2, by
        have := (finProdFinEquiv.symm idx).1.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hq : (finProdFinEquiv.symm x).1.val / 2 = (finProdFinEquiv.symm y).1.val / 2 :=
      congrArg Fin.val hxy
    have hlt_contra : ∀ (u w : Fin (m * n)),
        (b u = true ∧ ∀ h : 0 < u.val, b ⟨u.val - 1, by omega⟩ = false) →
        (b w = true ∧ ∀ h : 0 < w.val, b ⟨w.val - 1, by omega⟩ = false) →
        (finProdFinEquiv.symm u).1.val / 2 = (finProdFinEquiv.symm w).1.val / 2 →
        u.val < w.val → False := by
      intro u w hu hw hquw hlt
      obtain ⟨pu, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨pw, rfl⟩ := finProdFinEquiv.surjective w
      simp only [Equiv.symm_apply_apply] at hquw
      have huval : (finProdFinEquiv pu).val = pu.1.val * n + pu.2.val := finProdFinEquiv_val _ _
      have hwval : (finProdFinEquiv pw).val = pw.1.val * n + pw.2.val := finProdFinEquiv_val _ _
      have hwpos : 0 < (finProdFinEquiv pw).val := by omega
      have hprev := hw.2 hwpos
      have hu_true : pivot ≤ key (lists pu.1 pu.2) := by
        have h := hu.1; simp only [b, Equiv.symm_apply_apply, decide_eq_true_eq] at h; exact h
      have hw_true : pivot ≤ key (lists pw.1 pw.2) := by
        have h := hw.1; simp only [b, Equiv.symm_apply_apply, decide_eq_true_eq] at h; exact h
      have hpu_le : pu.1.val ≤ pw.1.val := by
        have := pu.2.isLt
        have := pw.2.isLt
        by_contra hgt
        push Not at hgt
        have : (pw.1.val + 1) * n ≤ pu.1.val * n := Nat.mul_le_mul_right n hgt
        linarith
      by_cases hsame : pu.1 = pw.1
      · have hpu2_lt : pu.2.val < pw.2.val := by rw [hsame] at huval; omega
        have hprev_eq : (⟨(finProdFinEquiv pw).val - 1, by omega⟩ : Fin (m * n)) =
            finProdFinEquiv (pw.1, ⟨pw.2.val - 1, by omega⟩) := by
          apply Fin.ext
          change (finProdFinEquiv pw).val - 1 =
            (finProdFinEquiv (pw.1, ⟨pw.2.val - 1, by omega⟩)).val
          rw [hwval, finProdFinEquiv_val]; simp only; omega
        rw [hprev_eq] at hprev
        have hbprev : decide (pivot ≤ key (lists pw.1 ⟨pw.2.val - 1, by omega⟩)) = false := by
          simp only [b, Equiv.symm_apply_apply] at hprev; exact hprev
        rcases Nat.mod_two_eq_zero_or_one pw.1.val with hev | hod
        · have hge := heven pw.1 hev (show pu.2 ≤ ⟨pw.2.val - 1, by omega⟩ from by
            change pu.2.val ≤ pw.2.val - 1; omega)
          rw [hsame] at hu_true
          have : pivot ≤ key (lists pw.1 ⟨pw.2.val - 1, by omega⟩) := hu_true.trans hge
          simp [this] at hbprev
        · have hge := hodd pw.1 hod (show ⟨pw.2.val - 1, by omega⟩ ≤ pw.2 from by
            change pw.2.val - 1 ≤ pw.2.val; omega)
          have : pivot ≤ key (lists pw.1 ⟨pw.2.val - 1, by omega⟩) := hw_true.trans hge
          simp [this] at hbprev
      · have hne : pu.1.val ≠ pw.1.val := fun h => hsame (Fin.ext h)
        have hev : pu.1.val % 2 = 0 := by omega
        have hod : pw.1.val % 2 = 1 := by omega
        have hsucc : pw.1.val = pu.1.val + 1 := by omega
        by_cases hj0 : pw.2.val = 0
        · have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := pw.2.isLt; omega)
          have hprev_eq : (⟨(finProdFinEquiv pw).val - 1, by omega⟩ : Fin (m * n)) =
              finProdFinEquiv (pu.1, ⟨n - 1, by omega⟩) := by
            apply Fin.ext
            change (finProdFinEquiv pw).val - 1 = (finProdFinEquiv (pu.1, ⟨n - 1, by omega⟩)).val
            rw [hwval, finProdFinEquiv_val, hsucc, hj0, Nat.add_mul, one_mul]
            simp only; omega
          rw [hprev_eq] at hprev
          have hbprev : decide (pivot ≤ key (lists pu.1 ⟨n - 1, by omega⟩)) = false := by
            simp only [b, Equiv.symm_apply_apply] at hprev; exact hprev
          have hge := heven pu.1 hev (show pu.2 ≤ ⟨n - 1, by omega⟩ from by
            change pu.2.val ≤ n - 1; have := pu.2.isLt; omega)
          have : pivot ≤ key (lists pu.1 ⟨n - 1, by omega⟩) := hu_true.trans hge
          simp [this] at hbprev
        · have hprev_eq : (⟨(finProdFinEquiv pw).val - 1, by omega⟩ : Fin (m * n)) =
              finProdFinEquiv (pw.1, ⟨pw.2.val - 1, by omega⟩) := by
            apply Fin.ext
            change (finProdFinEquiv pw).val - 1 =
              (finProdFinEquiv (pw.1, ⟨pw.2.val - 1, by omega⟩)).val
            rw [hwval, finProdFinEquiv_val]; simp only; omega
          rw [hprev_eq] at hprev
          have hbprev : decide (pivot ≤ key (lists pw.1 ⟨pw.2.val - 1, by omega⟩)) = false := by
            simp only [b, Equiv.symm_apply_apply] at hprev; exact hprev
          have hge := hodd pw.1 hod (show ⟨pw.2.val - 1, by omega⟩ ≤ pw.2 from by
            change pw.2.val - 1 ≤ pw.2.val; omega)
          have : pivot ≤ key (lists pw.1 ⟨pw.2.val - 1, by omega⟩) := hw_true.trans hge
          simp [this] at hbprev
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact False.elim (hlt_contra x y hx' hy' hq hlt)
    · exact Fin.ext heq
    · exact False.elim (hlt_contra y x hy' hx' hq.symm hgt)
  simpa only [boolRuns, S, b, Finset.card_univ, Fintype.card_fin] using hcard

private theorem boolRuns_evenHalf_le {p : ℕ} (v : Fin (2 ^ (p + 1)) → Bool) :
    boolRuns (evenHalf v) ≤ boolRuns v := by
  let SE := Finset.univ.filter fun i : Fin (2 ^ p) =>
    evenHalf v i = true ∧ ∀ h : 0 < i.val, evenHalf v ⟨i.val - 1, by omega⟩ = false
  let SV := Finset.univ.filter fun j : Fin (2 ^ (p + 1)) =>
    v j = true ∧ ∀ h : 0 < j.val, v ⟨j.val - 1, by omega⟩ = false
  have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; ring
  have hmap : ∀ i ∈ SE, ∃ j ∈ SV, j.val = 2 * i.val ∨ (0 < i.val ∧ j.val = 2 * i.val - 1) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hilt : i.val < 2 ^ p := i.isLt
    have h2i_lt : 2 * i.val < 2 ^ (p + 1) := by omega
    have h2i : (finProdFinEquiv (i, (0 : Fin 2))).val = 2 * i.val := by
      rw [finProdFinEquiv_val]; dsimp; omega
    have hcur : v ⟨2 * i.val, h2i_lt⟩ = true := by
      have hidx : (finProdFinEquiv (i, (0 : Fin 2)) : Fin (2 ^ (p + 1))) =
          ⟨2 * i.val, h2i_lt⟩ := Fin.ext h2i
      have h1 : v (finProdFinEquiv (i, (0 : Fin 2))) = true := hi'.1
      rwa [hidx] at h1
    by_cases h0 : i.val = 0
    · refine ⟨⟨0, by positivity⟩, ?_, Or.inl (by dsimp; omega)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun h => by dsimp at h; omega⟩
      have heq : (⟨2 * i.val, h2i_lt⟩ : Fin (2 ^ (p + 1))) =
          ⟨0, by positivity⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at hcur
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
      have hprev_lt : 2 * i.val - 2 < 2 ^ (p + 1) := by omega
      have hprev : v ⟨2 * i.val - 2, hprev_lt⟩ = false := by
        have hidx : (finProdFinEquiv ((⟨i.val - 1, by omega⟩ : Fin (2 ^ p)), (0 : Fin 2)) :
            Fin (2 ^ (p + 1))) = ⟨2 * i.val - 2, hprev_lt⟩ := by
          apply Fin.ext; rw [finProdFinEquiv_val]; dsimp; omega
        have h2 : v (finProdFinEquiv ((⟨i.val - 1, by omega⟩ : Fin (2 ^ p)), (0 : Fin 2))) =
            false := hi'.2 hpos
        rwa [hidx] at h2
      cases hmid : v ⟨2 * i.val - 1, by omega⟩ with
      | false =>
        refine ⟨⟨2 * i.val, h2i_lt⟩, ?_, Or.inl rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcur, fun _ => hmid⟩
      | true =>
        refine ⟨⟨2 * i.val - 1, by omega⟩, ?_, Or.inr ⟨hpos, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid, fun _ => ?_⟩
        have heq : (⟨2 * i.val - 1 - 1, by omega⟩ : Fin (2 ^ (p + 1))) =
            ⟨2 * i.val - 2, hprev_lt⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hprev
  classical
  change SE.card ≤ SV.card
  refine Finset.card_le_card_of_injOn
    (fun i => if hi : i ∈ SE then (hmap i hi).choose else ⟨0, by positivity⟩)
    (fun i hi => by
      have hi' : i ∈ SE := Finset.mem_coe.mp hi
      exact Finset.mem_coe.mpr (by simp only [hi', ↓reduceDIte]; exact (hmap i hi').choose_spec.1))
    ?_
  intro i₁ hi₁ i₂ hi₂ heq
  have hi₁' : i₁ ∈ SE := Finset.mem_coe.mp hi₁
  have hi₂' : i₂ ∈ SE := Finset.mem_coe.mp hi₂
  simp only [hi₁', hi₂', ↓reduceDIte] at heq
  have h1 := (hmap i₁ hi₁').choose_spec.2
  have h2 := (hmap i₂ hi₂').choose_spec.2
  have hval := congrArg Fin.val heq
  ext
  rcases h1 with h1 | ⟨_, h1⟩ <;> rcases h2 with h2 | ⟨_, h2⟩ <;> omega

private theorem boolRuns_oddHalf_le {p : ℕ} (v : Fin (2 ^ (p + 1)) → Bool) :
    boolRuns (oddHalf v) ≤ boolRuns v := by
  let SO := Finset.univ.filter fun i : Fin (2 ^ p) =>
    oddHalf v i = true ∧ ∀ h : 0 < i.val, oddHalf v ⟨i.val - 1, by omega⟩ = false
  let SV := Finset.univ.filter fun j : Fin (2 ^ (p + 1)) =>
    v j = true ∧ ∀ h : 0 < j.val, v ⟨j.val - 1, by omega⟩ = false
  have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ]; ring
  have hmap : ∀ i ∈ SO, ∃ j ∈ SV, j.val = 2 * i.val + 1 ∨ j.val = 2 * i.val := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hilt : i.val < 2 ^ p := i.isLt
    have h2i1_lt : 2 * i.val + 1 < 2 ^ (p + 1) := by omega
    have h2i1 : (finProdFinEquiv (i, (1 : Fin 2))).val = 2 * i.val + 1 := by
      rw [finProdFinEquiv_val]; dsimp; omega
    have hcur : v ⟨2 * i.val + 1, h2i1_lt⟩ = true := by
      have hidx : (finProdFinEquiv (i, (1 : Fin 2)) : Fin (2 ^ (p + 1))) =
          ⟨2 * i.val + 1, h2i1_lt⟩ := Fin.ext h2i1
      have h1 : v (finProdFinEquiv (i, (1 : Fin 2))) = true := hi'.1
      rwa [hidx] at h1
    by_cases h0 : i.val = 0
    · cases hv0 : v ⟨0, by positivity⟩ with
      | false =>
        have h1lt : 1 < 2 ^ (p + 1) := by have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; omega
        refine ⟨⟨1, h1lt⟩, ?_, Or.inl (by dsimp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun _ => hv0⟩
        have heq : (⟨2 * i.val + 1, h2i1_lt⟩ : Fin (2 ^ (p + 1))) =
            ⟨1, h1lt⟩ := Fin.ext (by dsimp; omega)
        rwa [heq] at hcur
      | true =>
        refine ⟨⟨0, by positivity⟩, ?_, Or.inr (by dsimp; omega)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, fun h => by dsimp at h; omega⟩
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero h0
      have hprev_lt : 2 * i.val - 1 < 2 ^ (p + 1) := by omega
      have hprev : v ⟨2 * i.val - 1, hprev_lt⟩ = false := by
        have hidx : (finProdFinEquiv ((⟨i.val - 1, by omega⟩ : Fin (2 ^ p)), (1 : Fin 2)) :
            Fin (2 ^ (p + 1))) = ⟨2 * i.val - 1, hprev_lt⟩ := by
          apply Fin.ext; rw [finProdFinEquiv_val]; dsimp; omega
        have h2 : v (finProdFinEquiv ((⟨i.val - 1, by omega⟩ : Fin (2 ^ p)), (1 : Fin 2))) =
            false := hi'.2 hpos
        rwa [hidx] at h2
      cases hmid : v ⟨2 * i.val, by omega⟩ with
      | false =>
        refine ⟨⟨2 * i.val + 1, h2i1_lt⟩, ?_, Or.inl rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcur, fun _ => hmid⟩
      | true =>
        refine ⟨⟨2 * i.val, by omega⟩, ?_, Or.inr rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid, fun _ => hprev⟩
  classical
  change SO.card ≤ SV.card
  refine Finset.card_le_card_of_injOn
    (fun i => if hi : i ∈ SO then (hmap i hi).choose else ⟨0, by positivity⟩)
    (fun i hi => by
      have hi' : i ∈ SO := Finset.mem_coe.mp hi
      exact Finset.mem_coe.mpr (by simp only [hi', ↓reduceDIte]; exact (hmap i hi').choose_spec.1))
    ?_
  intro i₁ hi₁ i₂ hi₂ heq
  have hi₁' : i₁ ∈ SO := Finset.mem_coe.mp hi₁
  have hi₂' : i₂ ∈ SO := Finset.mem_coe.mp hi₂
  simp only [hi₁', hi₂', ↓reduceDIte] at heq
  have h1 := (hmap i₁ hi₁').choose_spec.2
  have h2 := (hmap i₂ hi₂').choose_spec.2
  have hval := congrArg Fin.val heq
  ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- Odd-even splitting preserves `k`-bitonicity on the even half (Section 4.1, L696). -/
theorem isKBitonic_evenHalf {α κ : Type*} [LinearOrder κ] {key : α → κ} {k p : ℕ}
    {v : Fin (2 ^ (p + 1)) → α} (hv : IsKBitonic key k v) :
    IsKBitonic key k (evenHalf v) :=
  fun pivot => (boolRuns_evenHalf_le (fun idx => decide (pivot ≤ key (v idx)))).trans (hv pivot)

/-- Odd-even splitting preserves `k`-bitonicity on the odd half (Section 4.1, L696). -/
theorem isKBitonic_oddHalf {α κ : Type*} [LinearOrder κ] {key : α → κ} {k p : ℕ}
    {v : Fin (2 ^ (p + 1)) → α} (hv : IsKBitonic key k v) :
    IsKBitonic key k (oddHalf v) :=
  fun pivot => (boolRuns_oddHalf_le (fun idx => decide (pivot ≤ key (v idx)))).trans (hv pivot)

private theorem boolEnds_eq_boolRuns {n : ℕ} (v : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n =>
      v i = true ∧ ∀ h : i.val + 1 < n, v ⟨i.val + 1, h⟩ = false).card = boolRuns v := by
  cases n with
  | zero => simp [boolRuns]
  | succ m =>
    let en (i : Fin (m + 1)) : ℤ :=
      if v i = true ∧ ∀ h : i.val + 1 < m + 1, v ⟨i.val + 1, h⟩ = false then 1 else 0
    let st (i : Fin (m + 1)) : ℤ :=
      if v i = true ∧ ∀ h : 0 < i.val, v ⟨i.val - 1, by omega⟩ = false then 1 else 0
    let val (i : Fin (m + 1)) : ℤ := if v i = true then 1 else 0
    have hstep : ∀ i : Fin m, en i.castSucc - st i.succ = val i.castSucc - val i.succ := by
      intro i
      have h1 : (∀ h : i.castSucc.val + 1 < m + 1, v ⟨i.castSucc.val + 1, h⟩ = false) ↔
          v i.succ = false := ⟨fun H => H (by simp), fun H _ => H⟩
      have h2 : (∀ h : 0 < i.succ.val, v ⟨i.succ.val - 1, by omega⟩ = false) ↔
          v i.castSucc = false := ⟨fun H => H (by simp), fun H _ => H⟩
      simp only [en, st, val, h1, h2]
      cases v i.castSucc <;> cases v i.succ <;> decide
    have hlast : en (Fin.last m) = val (Fin.last m) := by simp [en, val]
    have hfirst : st 0 = val 0 := by simp [st, val]
    have htele : (∑ i : Fin (m + 1), en i) - (∑ i : Fin (m + 1), st i) = 0 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, hlast, hfirst]
      have hsum : (∑ i : Fin m, en i.castSucc) - (∑ i : Fin m, st i.succ) =
          (∑ i : Fin m, val i.castSucc) - (∑ i : Fin m, val i.succ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hstep i
      have hval_eq : (∑ i : Fin m, val i.castSucc) + val (Fin.last m) =
          val 0 + (∑ i : Fin m, val i.succ) := by
        rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_succ]
      omega
    have hcard_en : ((Finset.univ.filter fun i : Fin (m + 1) =>
        v i = true ∧ ∀ h : i.val + 1 < m + 1, v ⟨i.val + 1, h⟩ = false).card : ℤ) =
        ∑ i : Fin (m + 1), en i := by
      simp [en, Finset.sum_boole]
    have hcard_st : ((boolRuns v : ℕ) : ℤ) = ∑ i : Fin (m + 1), st i := by
      simp [boolRuns, st, Finset.sum_boole]
    omega

private theorem zeroCount_imbalance_le_boolRuns {p : ℕ} (v : Fin (2 ^ (p + 1)) → Bool) :
    let z0 := (Finset.univ.filter fun i : Fin (2 ^ p) => evenHalf v i = false).card
    let z1 := (Finset.univ.filter fun i : Fin (2 ^ p) => oddHalf v i = false).card
    max z0 z1 - min z0 z1 ≤ boolRuns v := by
  intro z0 z1
  have hz0 : (z0 : ℤ) = ∑ i : Fin (2 ^ p), if evenHalf v i = false then 1 else 0 := by
    simp [z0, Finset.sum_boole]
  have hz1 : (z1 : ℤ) = ∑ i : Fin (2 ^ p), if oddHalf v i = false then 1 else 0 := by
    simp [z1, Finset.sum_boole]
  have hdiff : (z0 : ℤ) - (z1 : ℤ) =
      (∑ i : Fin (2 ^ p), if evenHalf v i = false ∧ oddHalf v i = true then (1 : ℤ) else 0) -
      (∑ i : Fin (2 ^ p), if evenHalf v i = true ∧ oddHalf v i = false then (1 : ℤ) else 0) := by
    rw [hz0, hz1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases evenHalf v i <;> cases oddHalf v i <;> decide
  have hpos_le :
      (Finset.univ.filter fun i : Fin (2 ^ p) =>
        evenHalf v i = false ∧ oddHalf v i = true).card ≤ boolRuns v := by
    unfold boolRuns
    refine Finset.card_le_card_of_injOn (fun i => finProdFinEquiv (i, (1 : Fin 2)))
      (fun i hi => ?_) (fun a _ b _ h => congrArg Prod.fst (finProdFinEquiv.injective h))
    have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2, fun _ => ?_⟩)
    have hidx : (⟨(finProdFinEquiv (i, (1 : Fin 2))).val - 1, by omega⟩ : Fin (2 ^ (p + 1))) =
        (finProdFinEquiv (i, (0 : Fin 2)) : Fin (2 ^ (p + 1))) := by
      have h0 := finProdFinEquiv_val i (0 : Fin 2)
      have h1 := finProdFinEquiv_val i (1 : Fin 2)
      apply Fin.ext
      change (finProdFinEquiv (i, (1 : Fin 2))).val - 1 = (finProdFinEquiv (i, (0 : Fin 2))).val
      dsimp at h0 h1; omega
    rw [hidx]
    exact hi'.1
  have hneg_le :
      (Finset.univ.filter fun i : Fin (2 ^ p) =>
        evenHalf v i = true ∧ oddHalf v i = false).card ≤ boolRuns v := by
    rw [← boolEnds_eq_boolRuns v]
    refine Finset.card_le_card_of_injOn (fun i => finProdFinEquiv (i, (0 : Fin 2)))
      (fun i hi => ?_) (fun a _ b _ h => congrArg Prod.fst (finProdFinEquiv.injective h))
    have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1, fun hlt => ?_⟩)
    have hidx : (⟨(finProdFinEquiv (i, (0 : Fin 2))).val + 1, hlt⟩ : Fin (2 ^ (p + 1))) =
        (finProdFinEquiv (i, (1 : Fin 2)) : Fin (2 ^ (p + 1))) := by
      have h0 := finProdFinEquiv_val i (0 : Fin 2)
      have h1 := finProdFinEquiv_val i (1 : Fin 2)
      apply Fin.ext
      change (finProdFinEquiv (i, (0 : Fin 2))).val + 1 = (finProdFinEquiv (i, (1 : Fin 2))).val
      dsimp at h0 h1; omega
    rw [hidx]
    exact hi'.2
  have hpos_z : (∑ i : Fin (2 ^ p),
      if evenHalf v i = false ∧ oddHalf v i = true then (1 : ℤ) else 0) ≤ boolRuns v := by
    simpa [Finset.sum_boole] using (Int.ofNat_le.mpr hpos_le)
  have hneg_z : (∑ i : Fin (2 ^ p),
      if evenHalf v i = true ∧ oddHalf v i = false then (1 : ℤ) else 0) ≤ boolRuns v := by
    simpa [Finset.sum_boole] using (Int.ofNat_le.mpr hneg_le)
  have hpos0 : (0 : ℤ) ≤ ∑ i : Fin (2 ^ p),
      if evenHalf v i = false ∧ oddHalf v i = true then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hneg0 : (0 : ℤ) ≤ ∑ i : Fin (2 ^ p),
      if evenHalf v i = true ∧ oddHalf v i = false then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  omega

private theorem zeroCount_of_perm_decide {h z : ℕ} {u v : Fin h → Bool}
    (hperm : (List.ofFn u).Perm (List.ofFn v)) (hz : z ≤ h)
    (hu : ∀ i : Fin h, u i = decide (z ≤ i.val)) :
    z = (Finset.univ.filter fun i : Fin h => v i = false).card := by
  have hc := List.perm_iff_count.mp hperm false
  rw [count_ofFn_eq_sum, count_ofFn_eq_sum] at hc
  have hl : (∑ i : Fin h, if u i = false then 1 else 0) = z := by
    rw [← card_filter_fin_lt hz, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i]; by_cases hlt : i.val < z <;> simp [hlt, show (z ≤ i.val) ↔ ¬ i.val < z by omega]
  have hr : (∑ i : Fin h, if v i = false then 1 else 0) =
      (Finset.univ.filter fun i : Fin h => v i = false).card := by simp [Finset.sum_boole]
  omega

private theorem monotone_kbsTight_bool (k : ℕ) :
    ∀ (p : ℕ) (v : Fin (2 ^ p) → Bool), boolRuns v ≤ k → Monotone (kbsTight id k p v)
  | 0, _, _ => fun i j _ => by
      rw [Fin.ext (by have := i.isLt; have := j.isLt; omega : i.val = j.val)]
  | p + 1, v, hv => by
    obtain ⟨z0, hz0, hb0⟩ := monotone_bool_exists_zeroCount _
      (monotone_kbsTight_bool k p (evenHalf v) ((boolRuns_evenHalf_le v).trans hv))
    obtain ⟨z1, hz1, hb1⟩ := monotone_bool_exists_zeroCount _
      (monotone_kbsTight_bool k p (oddHalf v) ((boolRuns_oddHalf_le v).trans hv))
    have himb : max z0 z1 - min z0 z1 ≤ k := by
      rw [zeroCount_of_perm_decide (kbsTight_perm id k p (evenHalf v)) hz0 hb0,
        zeroCount_of_perm_decide (kbsTight_perm id k p (oddHalf v)) hz1 hb1]
      exact (zeroCount_imbalance_le_boolRuns v).trans hv
    have hdiff : max z0 z1 - min z0 z1 ≤ 2 ^ (kbsTightDepth k p) := by
      unfold kbsTightDepth
      rcases le_total (Nat.clog 2 k) p with hle | hle
      · rw [min_eq_left hle]; exact himb.trans (Nat.le_pow_clog (by decide) k)
      · rw [min_eq_right hle]; omega
    obtain ⟨a', b', hc', hle'⟩ :=
      hasGap_strideLoop (kbsTightDepth k p) _ _ _ (hasGap_rowCompareStep hz0 hz1 hb0 hb1) hdiff
    exact monotone_interleave_of_hasGap hc' hle'

/-- **Gao–Hwang–Lin `k`-bitonic sorting correctness** (`kbsTight`): any `k`-bitonic sequence of
length `2 ^ p` is sorted by merge depth `min (⌈log₂ k⌉) p`. -/
theorem monotone_kbsTight {α κ : Type*} [LinearOrder κ] (key : α → κ) {k p : ℕ}
    {v : Fin (2 ^ p) → α} (hv : IsKBitonic key k v) :
    Monotone (key ∘ kbsTight key k p v) := by
  intro i j hij; by_contra hlt
  have hgt : key (kbsTight key k p v j) < key (kbsTight key k p v i) := lt_of_not_ge hlt
  let pivot := key (kbsTight key k p v i)
  have hmono := monotone_kbsTight_bool k p (thr key pivot ∘ v) (hv pivot) hij
  have heq := thr_kbsGen key pivot (kbsTightDepth k) p v
  have hci : kbsTight id k p (thr key pivot ∘ v) i = true := by
    change kbsGen id (kbsTightDepth k) p (thr key pivot ∘ v) i = true
    rw [← congrFun heq i]; simp [thr, pivot, kbsTight]
  have hcj : kbsTight id k p (thr key pivot ∘ v) j = false := by
    change kbsGen id (kbsTightDepth k) p (thr key pivot ∘ v) j = false
    rw [← congrFun heq j]
    simp only [Function.comp_apply, thr, pivot, decide_eq_false_iff_not, not_le]
    exact hgt
  rw [hci, hcj] at hmono; exact Bool.noConfusion (hmono rfl)

/-! ### Exact comparison count of Algorithm 1 (Section 4.1, L725) -/

/-- Number of compare-exchange operations in `strideLoop` of depth `d` on `h` rows. -/
def strideLoopComparisons (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => (h - 2 ^ d) + strideLoopComparisons h d

/-- Exact number of compare-exchange operations performed by Algorithm 1 (`KBS`) on `N = 2 ^ p`
elements (Section 4.1, L725). -/
def kbsComparisons (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    2 * kbsComparisons k p + 2 ^ p + strideLoopComparisons (2 ^ p) (kbsMergeDepth k p)

private theorem strideLoopComparisons_pow (p : ℕ) :
    2 ^ p + strideLoopComparisons (2 ^ p) p = p * 2 ^ p + 1 := by
  have haux : ∀ d ≤ p, strideLoopComparisons (2 ^ p) d = d * 2 ^ p - (2 ^ d - 1) := by
    intro d; induction d with
    | zero => intro _; simp [strideLoopComparisons]
    | succ d ih =>
      intro hd; simp only [strideLoopComparisons, ih (by omega)]
      have h1 : 2 ^ d ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h3 : 2 ^ d - 1 ≤ d * 2 ^ p := by
        cases d with
        | zero => simp
        | succ d' => have := Nat.mul_le_mul_right (2 ^ p) (show 1 ≤ d' + 1 by omega); omega
      rw [Nat.pow_succ]
      have : (d + 1) * 2 ^ p = d * 2 ^ p + 2 ^ p := by ring
      omega
  rw [haux p le_rfl]; have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  cases p with
  | zero => simp
  | succ p' =>
    have := Nat.le_mul_of_pos_left (2 ^ (p' + 1)) (show 0 < p' + 1 by omega)
    omega

private theorem kbsComparisons_succ_eq (k p : ℕ) :
    kbsComparisons k (p + 1) = 2 * kbsComparisons k p + p * 2 ^ p + 1 := by
  have hdepth : strideLoopComparisons (2 ^ p) (kbsMergeDepth k p) =
      strideLoopComparisons (2 ^ p) p := by
    unfold kbsMergeDepth; split_ifs <;> simp [strideLoopComparisons]
  simp only [kbsComparisons, hdepth]; have := strideLoopComparisons_pow p; omega

/-- Exact integer identity for Algorithm 1's comparison count (L725):
`4 * kbsComparisons k p = 2 ^ p * p * (p - 1) + 4 * (2 ^ p - 1)`. -/
theorem four_mul_kbsComparisons (k p : ℕ) :
    4 * kbsComparisons k p = 2 ^ p * p * (p - 1) + 4 * (2 ^ p - 1) := by
  induction p with
  | zero => simp [kbsComparisons]
  | succ p ih =>
    rw [kbsComparisons_succ_eq]
    cases p with
    | zero => simp [kbsComparisons]
    | succ p' =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hpow : 2 ^ (p' + 2) = 2 * 2 ^ (p' + 1) := by rw [Nat.pow_succ]; ring
      have hpow1 : 2 ^ (p' + 1) ≥ 1 := Nat.one_le_two_pow
      have hsub2 : 2 ^ (p' + 2) - 1 = 2 * (2 ^ (p' + 1) - 1) + 1 := by omega
      rw [hsub2, hpow]
      have h4 : 4 * (2 * kbsComparisons k (p' + 1) + (p' + 1) * 2 ^ (p' + 1) + 1) =
          2 * (4 * kbsComparisons k (p' + 1)) + 4 * (p' + 1) * 2 ^ (p' + 1) + 4 := by ring
      rw [h4, ih]; ring

/-- **Exact real comparison count of Algorithm 1 (`KBS`)** (Section 4.1, L725):
for `N = 2 ^ p` (`p ≥ 1`), `kbsComparisons k p = (N / 4) * log₂ N * log₂ (N / 2) + N - 1`. -/
theorem kbsComparisons_real_eq (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    let N : ℝ := (2 ^ p : ℕ)
    (kbsComparisons k p : ℝ) =
      (N / 4) * Real.logb 2 N * Real.logb 2 (N / 2) + N - 1 := by
  dsimp only
  have hlogN : Real.logb 2 ((2 ^ p : ℕ) : ℝ) = (p : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogHalf : Real.logb 2 (((2 ^ p : ℕ) : ℝ) / 2) = ((p - 1 : ℕ) : ℝ) := by
    have hdiv : ((2 ^ p : ℕ) : ℝ) / 2 = (2 : ℝ) ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ p' =>
        rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
    rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogN, hlogHalf]
  have hnat := four_mul_kbsComparisons k p
  have hcast : (4 : ℝ) * (kbsComparisons k p : ℝ) =
      ((2 ^ p : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ) + 4 * (((2 ^ p : ℕ) : ℝ) - 1) := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hq := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub h1] at hq
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  linarith

/-! ### Boolean circuit realization of Algorithm 1 (`kbsCircuit`, L725) -/

/-- Row-wise compare-exchange circuit layer applying `twoSorterCircuit σ` to `h` pairs of
`σ`-bit records (`2 * h * σ` wires, `2 * σ * h` non-free AND gates). -/
def rowCompareCircuit (h σ : ℕ) : Circuit Zhegalkin.signature (h * (σ + σ)) (h * (σ + σ)) :=
  (twoSorterCircuit σ).replicate h

/-- Non-free gate count of `rowCompareCircuit h σ`: exactly `2 * σ * h`. -/
@[simp]
theorem andCost_rowCompareCircuit (h σ : ℕ) :
    (rowCompareCircuit h σ).program.cost andCost = 2 * σ * h := by
  simp only [rowCompareCircuit, Circuit.cost_program_replicate, andCost_twoSorterCircuit,
    Nat.mul_comm]

private def strideStepGather (h δ σ : ℕ) (hlt : δ < h) :
    Fin ((h - δ) * (σ + σ) + δ * (σ + σ)) → Fin (h * (σ + σ)) :=
  Fin.addCases
    (fun idx =>
      let p := finProdFinEquiv.symm idx
      Fin.addCases (fun b => finProdFinEquiv (⟨p.1.val, by omega⟩, Fin.natAdd σ b))
        (fun b => finProdFinEquiv (⟨p.1.val + δ, by omega⟩, Fin.castAdd σ b)) p.2)
    (fun idx =>
      let p := finProdFinEquiv.symm idx
      Fin.addCases (fun b => finProdFinEquiv (⟨p.1.val, by omega⟩, Fin.castAdd σ b))
        (fun b => finProdFinEquiv (⟨p.1.val + (h - δ), by omega⟩, Fin.natAdd σ b)) p.2)

private def strideStepScatter (h δ σ : ℕ) :
    Fin (h * (σ + σ)) → Fin ((h - δ) * (σ + σ) + δ * (σ + σ)) := fun idx =>
  let p := finProdFinEquiv.symm idx
  Fin.addCases
    (fun b =>
      if hge : δ ≤ p.1.val then
        Fin.castAdd (δ * (σ + σ)) (finProdFinEquiv (⟨p.1.val - δ, by omega⟩, Fin.natAdd σ b))
      else
        Fin.natAdd ((h - δ) * (σ + σ)) (finProdFinEquiv (⟨p.1.val, by omega⟩, Fin.castAdd σ b)))
    (fun b =>
      if hact : p.1.val < h - δ then
        Fin.castAdd (δ * (σ + σ)) (finProdFinEquiv (⟨p.1.val, hact⟩, Fin.castAdd σ b))
      else
        Fin.natAdd ((h - δ) * (σ + σ))
          (finProdFinEquiv (⟨p.1.val - (h - δ), by omega⟩, Fin.natAdd σ b)))
    p.2

/-- Single stride-`δ` diagonal compare-exchange circuit layer on `h` pairs of `σ`-bit records,
using `(h - δ) * (2 * σ)` non-free AND gates. -/
def strideStepCircuit (h δ σ : ℕ) : Circuit Zhegalkin.signature (h * (σ + σ)) (h * (σ + σ)) :=
  if hlt : δ < h then
    let core := ((twoSorterCircuit σ).replicate (h - δ)).parallel
      (Circuit.id Zhegalkin.signature (δ * (σ + σ)))
    (Circuit.wiring Zhegalkin.signature (strideStepScatter h δ σ)).comp
      (core.comp (Circuit.wiring Zhegalkin.signature (strideStepGather h δ σ hlt)))
  else
    Circuit.id Zhegalkin.signature (h * (σ + σ))

/-- Exact non-free gate count of `strideStepCircuit h δ σ`: `2 * σ * (h - δ)`. -/
@[simp]
theorem andCost_strideStepCircuit (h δ σ : ℕ) :
    (strideStepCircuit h δ σ).program.cost andCost = 2 * σ * (h - δ) := by
  by_cases hlt : δ < h
  · have hsc : strideStepCircuit h δ σ =
        (Circuit.wiring Zhegalkin.signature (strideStepScatter h δ σ)).comp
          ((((twoSorterCircuit σ).replicate (h - δ)).parallel
            (Circuit.id Zhegalkin.signature (δ * (σ + σ)))).comp
            (Circuit.wiring Zhegalkin.signature (strideStepGather h δ σ hlt))) := by
      simp [strideStepCircuit, hlt]
    rw [hsc]
    simp only [Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_parallel, Circuit.cost_program_replicate,
      andCost_twoSorterCircuit, zero_add, add_zero, Nat.mul_comm]
  · have hsc : strideStepCircuit h δ σ = Circuit.id Zhegalkin.signature (h * (σ + σ)) := by
      simp [strideStepCircuit, hlt]
    have hzero : h - δ = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
    rw [hsc]
    simp only [Circuit.cost_program_wiring, hzero, mul_zero]

/-- Evaluating `strideStepCircuit h δ σ` matches `strideStep bitStringToNat δ` on every row. -/
theorem eval_strideStepCircuit (h δ σ : ℕ) (c : Fin h → BitString σ × BitString σ) :
    let pack (u : Fin h → BitString σ × BitString σ) : BitString (h * (σ + σ)) :=
      BitString.blocksEquiv.symm fun i => Fin.append (u i).1 (u i).2
    (strideStepCircuit h δ σ).eval Zhegalkin.interpretation (pack c) =
      pack (strideStep bitStringToNat δ c) := by
  intro pack
  by_cases hlt : δ < h
  · have hblk : ∀ i : Fin (h - δ),
        BitString.block ((pack c ∘ strideStepGather h δ σ hlt) ∘ Fin.castAdd (δ * (σ + σ))) i =
          Fin.append (c ⟨i.val, by omega⟩).2 (c ⟨i.val + δ, by omega⟩).1 := by
      intro i
      funext k
      cases k using Fin.addCases with
      | left k =>
        simp only [BitString.block_apply, Function.comp_apply, strideStepGather, Fin.addCases_left,
          Equiv.symm_apply_apply, pack, BitString.blocksEquiv_symm_apply, Fin.append_right,
          Fin.append_left]
      | right k =>
        simp only [BitString.block_apply, Function.comp_apply, strideStepGather, Fin.addCases_left,
          Fin.addCases_right, Equiv.symm_apply_apply, pack, BitString.blocksEquiv_symm_apply,
          Fin.append_left, Fin.append_right]
    funext idx
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    simp only [strideStepCircuit, hlt, ↓reduceDIte, Circuit.eval_comp, Circuit.eval_wiring,
      Circuit.eval_parallel, Function.comp_apply, strideStepScatter, Equiv.symm_apply_apply]
    cases b using Fin.addCases with
    | left b =>
      simp only [Fin.addCases_left, pack, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
        Fin.append_left]
      by_cases hge : δ ≤ j.val
      · simp only [hge, ↓reduceDIte, Fin.append_left, Circuit.eval_replicate_apply]
        have hblk' := hblk ⟨j.val - δ, by omega⟩
        simp only [pack] at hblk'
        rw [hblk', eval_twoSorterCircuit]
        have hjeq : (⟨j.val - δ + δ, by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
        simp only [hjeq, strideStep, hge, ↓reduceDIte, cePair]
        split_ifs <;> simp only [Fin.append_right]
      · simp only [hge, ↓reduceDIte, Fin.append_right, Function.comp_apply, id_eq,
          strideStepGather, Fin.addCases_right, Equiv.symm_apply_apply, Fin.addCases_left,
          BitString.blocksEquiv_symm_apply, Fin.append_left, strideStep]
    | right b =>
      simp only [Fin.addCases_right, pack, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
        Fin.append_right]
      by_cases hact : j.val < h - δ
      · have hjlt : j.val + δ < h := by omega
        simp only [hact, ↓reduceDIte, Fin.append_left, Circuit.eval_replicate_apply]
        have hblk' := hblk ⟨j.val, hact⟩
        simp only [pack] at hblk'
        rw [hblk', eval_twoSorterCircuit]
        simp only [strideStep, hjlt, ↓reduceDIte, cePair]
        split_ifs <;> simp only [Fin.append_left]
      · have hjnot : ¬ j.val + δ < h := by omega
        simp only [hact, ↓reduceDIte, Fin.append_right, Function.comp_apply, id_eq,
          strideStepGather, Fin.addCases_right, Equiv.symm_apply_apply,
          BitString.blocksEquiv_symm_apply, strideStep, hjnot]
        have hjeq : (⟨j.val - (h - δ) + (h - δ), by omega⟩ : Fin h) = j := Fin.ext (by dsimp; omega)
        rw [hjeq]
  · simp only [strideStepCircuit, hlt, ↓reduceDIte, Circuit.eval_wiring,
      Function.comp_id]
    have hnoop : strideStep bitStringToNat δ c = c := by
      funext j
      have h1 : ¬ δ ≤ j.val := by have := j.isLt; omega
      have h2 : ¬ j.val + δ < h := by omega
      simp [strideStep, h1, h2]
    rw [hnoop]

/-- Stride loop circuit of depth `d` on `h` pairs of `σ`-bit records. -/
def strideLoopCircuit (h : ℕ) : (d σ : ℕ) →
    Circuit Zhegalkin.signature (h * (σ + σ)) (h * (σ + σ))
  | 0, σ => Circuit.id Zhegalkin.signature (h * (σ + σ))
  | d + 1, σ => (strideLoopCircuit h d σ).comp (strideStepCircuit h (2 ^ d) σ)

/-- Exact non-free gate count of `strideLoopCircuit h d σ`. -/
@[simp]
theorem andCost_strideLoopCircuit (h : ℕ) :
    (d σ : ℕ) → (strideLoopCircuit h d σ).program.cost andCost =
      2 * σ * strideLoopComparisons h d
  | 0, σ => by
    simp [strideLoopCircuit, strideLoopComparisons]
  | d + 1, σ => by
    simp only [strideLoopCircuit, strideLoopComparisons, Circuit.cost_program_comp,
      andCost_strideStepCircuit, andCost_strideLoopCircuit h d σ]
    ring

/-- Evaluating `strideLoopCircuit h d σ` matches `strideLoop bitStringToNat d`. -/
theorem eval_strideLoopCircuit (h : ℕ) :
    (d σ : ℕ) → (c : Fin h → BitString σ × BitString σ) →
      (strideLoopCircuit h d σ).eval Zhegalkin.interpretation
        (BitString.blocksEquiv.symm fun i => Fin.append (c i).1 (c i).2) =
      BitString.blocksEquiv.symm fun i =>
        Fin.append (strideLoop bitStringToNat d c i).1 (strideLoop bitStringToNat d c i).2
  | 0, _, _ => by simp [strideLoopCircuit, strideLoop, Circuit.eval_wiring]
  | d + 1, σ, c => by
    simp only [strideLoopCircuit, strideLoop, Circuit.eval_comp, eval_strideStepCircuit,
      eval_strideLoopCircuit h d σ]

private def kbsSplitWire (p σ : ℕ) : Fin (2 ^ p * σ + 2 ^ p * σ) → Fin (2 ^ (p + 1) * σ) :=
  Fin.addCases
    (fun idx =>
      let ib := finProdFinEquiv.symm idx
      finProdFinEquiv (finProdFinEquiv (ib.1, 0), ib.2))
    (fun idx =>
      let ib := finProdFinEquiv.symm idx
      finProdFinEquiv (finProdFinEquiv (ib.1, 1), ib.2))

/-- Genuine Zhegalkin Boolean circuit realization of Algorithm 1 (`KBS`) on `2 ^ p` records of
`σ` bits each (Section 4.1, L698–725). -/
def kbsCircuit (k : ℕ) : (p σ : ℕ) →
    Circuit Zhegalkin.signature (2 ^ p * σ) (2 ^ p * σ)
  | 0, σ => Circuit.id Zhegalkin.signature (2 ^ 0 * σ)
  | p + 1, σ =>
    let pairWire : Fin (2 ^ p * (σ + σ)) → Fin (2 ^ p * σ + 2 ^ p * σ) := fun idx =>
      let ib := finProdFinEquiv.symm idx
      Fin.addCases (fun b => Fin.castAdd (2 ^ p * σ) (finProdFinEquiv (ib.1, b)))
        (fun b => Fin.natAdd (2 ^ p * σ) (finProdFinEquiv (ib.1, b))) ib.2
    let unpairWire : Fin (2 ^ (p + 1) * σ) → Fin (2 ^ p * (σ + σ)) := fun idx =>
      let jb := finProdFinEquiv.symm idx
      let ij := finProdFinEquiv.symm jb.1
      if ij.2 = 0 then finProdFinEquiv (ij.1, Fin.castAdd σ jb.2)
      else finProdFinEquiv (ij.1, Fin.natAdd σ jb.2)
    let recStage := ((kbsCircuit k p σ).parallel (kbsCircuit k p σ)).comp
      (Circuit.wiring Zhegalkin.signature (kbsSplitWire p σ))
    let mergeStage := (strideLoopCircuit (2 ^ p) (kbsMergeDepth k p) σ).comp
      ((rowCompareCircuit (2 ^ p) σ).comp (Circuit.wiring Zhegalkin.signature pairWire))
    (Circuit.wiring Zhegalkin.signature unpairWire).comp (mergeStage.comp recStage)

/-- **Functional equivalence of `kbsCircuit` and Algorithm 1 (`kbs`)** on `2 ^ p` `σ`-bit
records. -/
theorem eval_kbsCircuit (k : ℕ) :
    (p σ : ℕ) → (v : Fin (2 ^ p) → BitString σ) →
      (kbsCircuit k p σ).eval Zhegalkin.interpretation (BitString.blocksEquiv.symm v) =
        BitString.blocksEquiv.symm (kbs bitStringToNat k p v)
  | 0, _, _ => by simp [kbsCircuit, kbs_zero, Circuit.eval_wiring]
  | p + 1, σ, v => by
    have hsplitL : (BitString.blocksEquiv.symm v ∘ kbsSplitWire p σ) ∘ Fin.castAdd (2 ^ p * σ) =
        BitString.blocksEquiv.symm (evenHalf v) := by
      funext idx
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [Function.comp_apply, kbsSplitWire, Fin.addCases_left, Equiv.symm_apply_apply,
        BitString.blocksEquiv_symm_apply, evenHalf]
    have hsplitR : (BitString.blocksEquiv.symm v ∘ kbsSplitWire p σ) ∘ Fin.natAdd (2 ^ p * σ) =
        BitString.blocksEquiv.symm (oddHalf v) := by
      funext idx
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [Function.comp_apply, kbsSplitWire, Fin.addCases_right, Equiv.symm_apply_apply,
        BitString.blocksEquiv_symm_apply, oddHalf]
    let b0 := kbs bitStringToNat k p (evenHalf v)
    let b1 := kbs bitStringToNat k p (oddHalf v)
    have hpair : (Fin.append (BitString.blocksEquiv.symm b0) (BitString.blocksEquiv.symm b1)) ∘
        (fun idx : Fin (2 ^ p * (σ + σ)) =>
          let ib := finProdFinEquiv.symm idx
          Fin.addCases (fun b => Fin.castAdd (2 ^ p * σ) (finProdFinEquiv (ib.1, b)))
            (fun b => Fin.natAdd (2 ^ p * σ) (finProdFinEquiv (ib.1, b))) ib.2) =
        BitString.blocksEquiv.symm (fun i => Fin.append (b0 i) (b1 i)) := by
      funext idx
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
      cases b using Fin.addCases with
      | left b =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.addCases_left,
          Fin.append_left, BitString.blocksEquiv_symm_apply]
      | right b =>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.addCases_right,
          Fin.append_right, BitString.blocksEquiv_symm_apply]
    have hrow : (rowCompareCircuit (2 ^ p) σ).eval Zhegalkin.interpretation
        (BitString.blocksEquiv.symm (fun i => Fin.append (b0 i) (b1 i))) =
        BitString.blocksEquiv.symm (fun i =>
          Fin.append (rowCompareStep bitStringToNat b0 b1 i).1
            (rowCompareStep bitStringToNat b0 b1 i).2) := by
      funext idx
      obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [rowCompareCircuit, Circuit.eval_replicate_apply, BitString.block_blocksEquiv_symm,
        eval_twoSorterCircuit, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
        rowCompareStep, cePair]
      split_ifs <;> rfl
    rw [kbs_succ, kbsCircuit]
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel,
      hsplitL, hsplitR, eval_kbsCircuit k p σ]
    change (strideLoopCircuit (2 ^ p) (kbsMergeDepth k p) σ).eval Zhegalkin.interpretation
        ((rowCompareCircuit (2 ^ p) σ).eval Zhegalkin.interpretation
          (Fin.append (BitString.blocksEquiv.symm b0) (BitString.blocksEquiv.symm b1) ∘ _)) ∘ _ = _
    rw [hpair, hrow, eval_strideLoopCircuit]
    funext idx
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply, BitString.blocksEquiv_symm_apply,
      interleave]
    split_ifs <;> simp only [Equiv.symm_apply_apply, Fin.append_left, Fin.append_right] <;> rfl

/-- **Exact non-free gate count of `kbsCircuit k p σ`** (Section 4.1, L725):
`2 * σ * kbsComparisons k p`. -/
@[simp]
theorem andCost_kbsCircuit (k : ℕ) :
    (p σ : ℕ) → (kbsCircuit k p σ).program.cost andCost = 2 * σ * kbsComparisons k p
  | 0, σ => by
    simp only [kbsCircuit, kbsComparisons, Circuit.cost_program_wiring, mul_zero]
  | p + 1, σ => by
    simp only [kbsCircuit, kbsComparisons, Circuit.cost_program_comp, Circuit.cost_program_parallel,
      Circuit.cost_program_wiring, andCost_kbsCircuit k p σ, andCost_rowCompareCircuit,
      andCost_strideLoopCircuit, zero_add, add_zero]
    ring

/-- **Real-valued non-free gate formula for `kbsCircuit`** (Section 4.1, L725):
for `N = 2 ^ p` (`p ≥ 1`), the non-free gate count equals
`2 * σ * ((N / 4) * log₂ N * log₂ (N / 2) + N - 1)`. -/
theorem andCost_kbsCircuit_real_eq (k : ℕ) {p : ℕ} (hp : 1 ≤ p) (σ : ℕ) :
    let N : ℝ := (2 ^ p : ℕ)
    ((kbsCircuit k p σ).program.cost andCost : ℝ) =
      2 * (σ : ℝ) * ((N / 4) * Real.logb 2 N * Real.logb 2 (N / 2) + N - 1) := by
  dsimp only
  rw [andCost_kbsCircuit, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, kbsComparisons_real_eq k hp]

/-- Non-degenerate concrete witness for `kbs` and `kbsCircuit` (`k = 2, p = 3, N = 8, σ = 4`):
verifies `kbsComparisons 2 3 = 19` and `andCost (kbsCircuit 2 3 4) = 152`. -/
theorem kbs_nonvacuity_witness :
    kbsComparisons 2 3 = 19 ∧ (kbsCircuit 2 3 4).program.cost andCost = 152 := by
  have h4 := four_mul_kbsComparisons 2 3
  have hcmp : kbsComparisons 2 3 = 19 := by omega
  refine ⟨hcmp, ?_⟩
  rw [andCost_kbsCircuit, hcmp]

end Papers.arxiv_2309_07406
