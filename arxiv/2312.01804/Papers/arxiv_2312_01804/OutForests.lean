module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2312_01804.Encoding
public import Papers.arxiv_2312_01804.OutForestsCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Dynamic Programming on Out-Forests for Constant `k` (Theorem 8)

This module completes **Theorem 8 (`th:same-tree-const-MINMAX`)** of arXiv:2312.01804: for any
constant number `k` of agents, `CG Min-Max Dissatisfaction` is solvable in polynomial time when
the preference graph is an out-forest (`MinMaxOutForest k ∈ P encMinMax`).

Using the exact subtree dissatisfaction-profile recurrences from `OutForestsCore`, we implement a
bottom-up polynomial-time DP decider `outForestDecider k` representing each `DP[u]` as a Boolean
array of `(n + 1)^k` cells and prove its exact correctness and polynomial-time computability.

## Main definitions

* `Papers.arxiv_2312_01804.profileSpace`, `Papers.arxiv_2312_01804.idxOfVec`,
  `Papers.arxiv_2312_01804.mergeDP`, `Papers.arxiv_2312_01804.rootStepDP`,
  `Papers.arxiv_2312_01804.forestDPStep`, `Papers.arxiv_2312_01804.outForestDecider`:
  polynomial-time DP over `(n + 1)^k` profiles.

## Main results

* `Papers.arxiv_2312_01804.outForestDecider_eq_true_iff`: exact correctness of the DP decider.
* `Papers.arxiv_2312_01804.computableInPolyTime_outForestDecider`: polynomial-time bound.
* `Papers.arxiv_2312_01804.minMaxOutForest_mem_P`: **Theorem 8 (`th:same-tree-const-MINMAX`)** —
  `MinMaxOutForest k ∈ P encMinMax` for every constant `k`.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable Polynomial-Time DP for Constant `k` (`MinMaxOutForest k ∈ P`) -/

/-- All length-`k` lists of naturals in `{0, ..., n}`, ordered lexicographically
(`(n + 1)^k` items). -/
def profileSpace (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range (n + 1)).flatMap fun x => (profileSpace n k).map fun tl => x :: tl

/-- Base-`(n + 1)` index of a length-`k` profile vector `v` in `profileSpace n k`. -/
def idxOfVec (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: tl => x * (n + 1) ^ tl.length + idxOfVec n tl

/-- Pointwise `≤` on two equal-length lists of naturals. -/
def vecLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && vecLe as bs
  | _, _ => false

/-- Pointwise truncated subtraction on lists of naturals. -/
def vecSub : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a - b) :: vecSub as bs
  | _, _ => []

/-- Pointwise decrement `(· - 1)` on a profile vector. -/
def vecDec (v : List ℕ) : List ℕ := v.map (· - 1)

/-- Replace entry `j` of a list `v` with value `val`. -/
def vecSet (v : List ℕ) (j val : ℕ) : List ℕ :=
  (List.range v.length).map fun i => if i == j then val else v.getD i 0

/-- Bit-vector representing the singleton profile `{0^k}` (index `0` is `true`, rest `false`). -/
def zeroDP (k n : ℕ) : List Bool :=
  (List.range ((n + 1) ^ k)).map fun i => i == 0

/-- Minkowski sum of two `(n + 1)^k`-bit profile tables `B₁, B₂`. -/
def mergeDP (k n : ℕ) (B₁ B₂ : List Bool) : List Bool :=
  (profileSpace n k).map fun v =>
    (profileSpace n k).any fun v₁ =>
      B₁.getD (idxOfVec n v₁) false && vecLe v₁ v && B₂.getD (idxOfVec n (vecSub v v₁)) false

/-- Root transition `DP[u]` from the merged child table `B_children` of length `(n + 1)^k`. -/
def rootStepDP (k n : ℕ) (B : List Bool) : List Bool :=
  (profileSpace n k).map fun v =>
    (v.all (fun x => decide (0 < x)) && B.getD (idxOfVec n (vecDec v)) false) ||
    ((List.range k).any fun j₀ =>
      v.getD j₀ 0 == 0 &&
      (List.range k).all (fun j => j == j₀ || decide (0 < v.getD j 0)) &&
      (List.range (n + 1)).any fun d0 =>
        B.getD (idxOfVec n (vecSet (vecDec v) j₀ d0)) false)

/-- One synchronous bottom-up DP sweep over all `n` vertices of `G`. -/
def forestDPStep (k : ℕ) (G : DigraphRep) (tbl : List (List Bool)) : List (List Bool) :=
  let n := G.numVertices
  (List.range n).map fun u =>
    let children := (List.range n).filter fun w => G.adjBool u w
    let merged := children.foldl (fun acc w => mergeDP k n acc (tbl.getD w [])) (zeroDP k n)
    rootStepDP k n merged

/-- Bottom-up DP table after `n` synchronous sweeps. -/
private def forestDPTable (k : ℕ) (G : DigraphRep) : List (List Bool) :=
  let n := G.numVertices
  (forestDPStep k G)^[n] (List.replicate n (List.replicate ((n + 1) ^ k) false))

/-- Final merged DP bit-vector across all source vertices of `G`. -/
private def forestFinalB (k : ℕ) (G : DigraphRep) : List Bool :=
  let n := G.numVertices
  let tbl := forestDPTable k G
  let srcs := (List.range n).filter fun r => G.inDegBool r == 0
  srcs.foldl (fun acc r => mergeDP k n acc (tbl.getD r [])) (zeroDP k n)

/-- Full polynomial-time DP decider for `MinMaxOutForest k` (Theorem 8). -/
def outForestDecider (k : ℕ) (inst : MinMaxInstance) : Bool :=
  let G := inst.graph
  let n := G.numVertices
  decide (inst.numAgents = k) && G.isOutForestBool &&
    let finalB := forestFinalB k G
    (profileSpace n k).any fun v =>
      finalB.getD (idxOfVec n v) false && v.all fun x => decide (x ≤ inst.threshold)

/-! ### Correctness of `profileSpace`, `idxOfVec`, and `outForestDecider` -/

private theorem length_profileSpace (n k : ℕ) :
    (profileSpace n k).length = (n + 1) ^ k := by
  induction k with
  | zero => simp [profileSpace]
  | succ k ih =>
    simp only [profileSpace, List.length_flatMap,
      List.length_map, ih, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      Nat.pow_succ, Nat.mul_comm]

private theorem mem_profileSpace_iff {n k : ℕ} {v : List ℕ} :
    v ∈ profileSpace n k ↔ v.length = k ∧ ∀ x ∈ v, x ≤ n := by
  induction k generalizing v with
  | zero =>
    simp only [profileSpace, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨h, _⟩; exact h
  | succ k ih =>
    simp only [profileSpace, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨hlen, hbd⟩ := ih.mp htl
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hbd y hy'
    · rintro ⟨hlen, hbd⟩
      cases v with
      | nil => simp at hlen
      | cons x tl =>
        have hx : x ≤ n := hbd x (List.mem_cons_self ..)
        have htl : tl ∈ profileSpace n k :=
          ih.mpr ⟨by simpa using hlen, fun y hy => hbd y (List.mem_cons_of_mem _ hy)⟩
        exact ⟨x, by omega, tl, htl, rfl⟩

private theorem idxOfVec_lt {n : ℕ} {v : List ℕ} (hbd : ∀ x ∈ v, x ≤ n) :
    idxOfVec n v < (n + 1) ^ v.length := by
  induction v with
  | nil => simp [idxOfVec]
  | cons x tl ih =>
    have hx : x ≤ n := hbd x (List.mem_cons_self ..)
    have htl := ih (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
    simp only [idxOfVec, List.length_cons, Nat.pow_succ]
    have hmul : (x + 1) * (n + 1) ^ tl.length ≤ (n + 1) * (n + 1) ^ tl.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (x + 1) * (n + 1) ^ tl.length = x * (n + 1) ^ tl.length + (n + 1) ^ tl.length := by
      ring
    rw [Nat.mul_comm ((n + 1) ^ tl.length) (n + 1)]
    omega

private theorem length_flatMap_range {α : Type*} (m L : ℕ) (f : ℕ → List α)
    (hf : ∀ a < m, (f a).length = L) :
    ((List.range m).flatMap f).length = m * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m),
      Nat.add_mul, Nat.one_mul]

private theorem getElem_flatMap_range {α : Type*} (m L : ℕ) (f : ℕ → List α)
    (hf : ∀ a < m, (f a).length = L) {a b : ℕ} (ha : a < m) (hb : b < L) :
    ((List.range m).flatMap f)[a * L + b]'(by
      rw [length_flatMap_range m L f hf]
      have h1 : (a + 1) * L ≤ m * L := Nat.mul_le_mul_right L ha
      have h2 : (a + 1) * L = a * L + L := by ring
      omega) = (f a)[b]'(by rw [hf a ha]; exact hb) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_m : ((List.range m).flatMap f).length = m * L :=
      length_flatMap_range m L f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    by_cases hlt : a < m
    · have hlt_idx : a * L + b < m * L := by
        have h1 : (a + 1) * L ≤ m * L := Nat.mul_le_mul_right L hlt
        have h2 : (a + 1) * L = a * L + L := by ring
        omega
      rw [List.getElem_append_left (by omega)]
      exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) hlt
    · have ham : a = m := by omega
      subst ham
      rw [List.getElem_append_right (by omega)]
      simp [hlen_m]

private theorem getElem_profileSpace_idxOfVec {n k : ℕ} {v : List ℕ}
    (hv : v ∈ profileSpace n k) :
    (profileSpace n k)[idxOfVec n v]'(by
      rw [length_profileSpace, ← (mem_profileSpace_iff.mp hv).1]
      exact idxOfVec_lt (mem_profileSpace_iff.mp hv).2) = v := by
  induction k generalizing v with
  | zero =>
    obtain ⟨h0, _⟩ := mem_profileSpace_iff.mp hv
    have hv0 : v = [] := List.length_eq_zero_iff.mp h0
    subst hv0; rfl
  | succ k ih =>
    obtain ⟨hlen, hbd⟩ := mem_profileSpace_iff.mp hv
    cases v with
    | nil => simp at hlen
    | cons x tl =>
      have hx : x < n + 1 := by have := hbd x (List.mem_cons_self ..); omega
      have htl_len : tl.length = k := by simpa using hlen
      have htl_mem : tl ∈ profileSpace n k :=
        mem_profileSpace_iff.mpr ⟨htl_len, fun y hy => hbd y (List.mem_cons_of_mem _ hy)⟩
      have htl_idx : idxOfVec n tl < (n + 1) ^ k :=
        htl_len ▸ idxOfVec_lt (mem_profileSpace_iff.mp htl_mem).2
      have hres := getElem_flatMap_range (n + 1) ((n + 1) ^ k)
        (fun a => (profileSpace n k).map fun t => a :: t)
        (fun _ _ => by simp [length_profileSpace]) hx htl_idx
      simp only [profileSpace, idxOfVec, htl_len]
      rw [hres, List.getElem_map, ih htl_mem]

private theorem map_profileSpace_getD {n k : ℕ} (f : List ℕ → Bool) {v : List ℕ}
    (hv : v ∈ profileSpace n k) :
    ((profileSpace n k).map f).getD (idxOfVec n v) false = f v := by
  have hlt : idxOfVec n v < (profileSpace n k).length := by
    rw [length_profileSpace, ← (mem_profileSpace_iff.mp hv).1]
    exact idxOfVec_lt (mem_profileSpace_iff.mp hv).2
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, getElem_profileSpace_idxOfVec hv]

private theorem vecLe_eq_true_iff {u v : List ℕ} (hlen : u.length = v.length) :
    vecLe u v = true ↔ ∀ i < u.length, u.getD i 0 ≤ v.getD i 0 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [vecLe]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [vecLe, Bool.and_eq_true, decide_eq_true_eq, ih (by simpa using hlen),
        List.length_cons]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ i => exact hrest i (by omega)
      · intro h
        exact ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i + 1) (by omega)⟩

private theorem length_vecSub {u v : List ℕ} (hlen : u.length = v.length) :
    (vecSub u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [vecSub]
  | cons a as ih => cases v with
    | nil => simp at hlen
    | cons b bs => simp [vecSub, ih (by simpa using hlen)]

private theorem vecSub_getD {u v : List ℕ} (hlen : u.length =
    v.length) {i : ℕ} (hi : i < u.length) :
    (vecSub u v).getD i 0 = u.getD i 0 - v.getD i 0 := by
  induction u generalizing v i with
  | nil => simp at hi
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by simpa using hlen) (by simpa using hi)

/-- Canonical conversion between `Fin k → ℕ` and length-`k` lists `List.ofFn d`. -/
private def fnToVec {k : ℕ} (d : Fin k → ℕ) : List ℕ := List.ofFn d

private theorem fnToVec_mem_profileSpace {k n : ℕ} {d : Fin k → ℕ} (hbd : ∀ j : Fin k, d j ≤ n) :
    fnToVec d ∈ profileSpace n k := by
  rw [mem_profileSpace_iff]
  refine ⟨by simp [fnToVec], fun x hx => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact hbd j

private theorem fnToVec_getD {k : ℕ} (d : Fin k → ℕ) (j : Fin k) :
    (fnToVec d).getD j.val 0 = d j := by
  rw [fnToVec, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]

/-- Exact semantics of a DP bit-vector `B` on a successor-closed subset `S`: for every `d` bounded
by `n`, bit `idxOfVec n (fnToVec d)` is `true` iff `d ∈ ProfileSet G.toDigraph k S`. -/
private def RepresentsProfiles (k : ℕ) (G : DigraphRep) (S : Finset (Fin G.numVertices))
    (B : List Bool) : Prop :=
  ∀ d : Fin k → ℕ, (∀ j : Fin k, d j ≤ G.numVertices) →
    (B.getD (idxOfVec G.numVertices (fnToVec d)) false = true ↔ d ∈ ProfileSet G.toDigraph k S)

private theorem representsProfiles_zeroDP (k : ℕ) (G : DigraphRep) :
    RepresentsProfiles k G ∅ (zeroDP k G.numVertices) := by
  intro d hbd
  rw [mem_profileSet_empty_iff]
  have hlt : idxOfVec G.numVertices (fnToVec d) < (G.numVertices + 1) ^ k := by
    simpa [fnToVec] using idxOfVec_lt (mem_profileSpace_iff.mp (fnToVec_mem_profileSpace hbd)).2
  unfold zeroDP
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range, beq_iff_eq]
  have hzero : ∀ (L : List ℕ), idxOfVec G.numVertices L = 0 ↔ ∀ x ∈ L, x = 0 := by
    intro L; induction L with
    | nil => simp [idxOfVec]
    | cons a l ih =>
      simp only [idxOfVec, Nat.add_eq_zero_iff, Nat.mul_eq_zero, List.mem_cons, forall_eq_or_imp]
      have hpow : (G.numVertices + 1) ^ l.length ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
      simp [ih]
  rw [hzero]
  constructor
  · intro h j; exact h (d j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact h j

private theorem representsProfiles_mergeDP {k : ℕ} {G : DigraphRep}
    {S₁ S₂ : Finset (Fin G.numVertices)} {B₁ B₂ : List Bool}
    (hdisj : Disjoint S₁ S₂) (hS₁ : IsSuccClosed G.toDigraph S₁)
    (hS₂ : IsSuccClosed G.toDigraph S₂)
    (hB₁ : RepresentsProfiles k G S₁ B₁) (hB₂ : RepresentsProfiles k G S₂ B₂) :
    RepresentsProfiles k G (S₁ ∪ S₂) (mergeDP k G.numVertices B₁ B₂) := by
  intro d hbd
  rw [mergeDP, map_profileSpace_getD _ (fnToVec_mem_profileSpace hbd),
    mem_profileSet_union_iff hdisj hS₁ hS₂, List.any_eq_true]
  constructor
  · rintro ⟨v₁, hv₁_mem, hand⟩
    simp only [Bool.and_eq_true] at hand
    obtain ⟨⟨hB1_t, hle_t⟩, hB2_t⟩ := hand
    obtain ⟨hv₁_len, hv₁_bd⟩ := mem_profileSpace_iff.mp hv₁_mem
    let d₁ : Fin k → ℕ := fun j => v₁.getD j.val 0
    let d₂ : Fin k → ℕ := fun j => d j - d₁ j
    have hv₁_eq : fnToVec d₁ = v₁ := by
      apply List.ext_getElem (by simp [fnToVec, hv₁_len])
      intro i hi1 hi2
      simp only [fnToVec, List.getElem_ofFn, d₁]
      exact List.getD_eq_getElem _ _ hi2
    have hd₁_bd : ∀ j : Fin k, d₁ j ≤ G.numVertices := fun j => by
      dsimp only [d₁]; rw [List.getD_eq_getElem _ _ (by omega)]
      exact hv₁_bd _ (List.getElem_mem _)
    have hd₂_bd : ∀ j : Fin k, d₂ j ≤ G.numVertices := fun j => (Nat.sub_le _ _).trans (hbd j)
    have hsub_eq : vecSub (fnToVec d) v₁ = fnToVec d₂ := by
      have hlen_eq : (fnToVec d).length = v₁.length := by simp [fnToVec, hv₁_len]
      apply List.ext_getElem (by rw [length_vecSub hlen_eq]; simp [fnToVec])
      intro i hi1 hi2
      have hi_k : i < k := by simpa [fnToVec] using hi2
      have h1 := vecSub_getD hlen_eq (by simpa [fnToVec] using hi_k)
      rw [List.getD_eq_getElem _ _ hi1, fnToVec_getD d ⟨i, hi_k⟩] at h1
      simpa [fnToVec, d₂, d₁] using h1
    have hle_pt : ∀ j : Fin k, d₁ j ≤ d j := by
      have hlen_eq : v₁.length = (fnToVec d).length := by simp [fnToVec, hv₁_len]
      have h := (vecLe_eq_true_iff hlen_eq).mp hle_t
      intro j
      have hj := h j.val (by omega)
      rwa [fnToVec_getD d j] at hj
    rw [← hv₁_eq] at hB1_t
    rw [hsub_eq] at hB2_t
    exact ⟨d₁, (hB₁ d₁ hd₁_bd).mp hB1_t, d₂, (hB₂ d₂ hd₂_bd).mp hB2_t,
      fun j => by dsimp only [d₂]; have := hle_pt j; omega⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, hsum⟩
    have hd₁_bd : ∀ j : Fin k, d₁ j ≤ G.numVertices := fun j => by
      have h1 := hsum j; have h2 := hbd j; omega
    have hd₂_bd : ∀ j : Fin k, d₂ j ≤ G.numVertices := fun j => by
      have h1 := hsum j; have h2 := hbd j; omega
    refine ⟨fnToVec d₁, fnToVec_mem_profileSpace hd₁_bd, ?_⟩
    simp only [Bool.and_eq_true]
    have hle_t : vecLe (fnToVec d₁) (fnToVec d) = true := by
      rw [vecLe_eq_true_iff (by simp [fnToVec])]
      intro i hi
      have hik : i < k := by simpa [fnToVec] using hi
      rw [fnToVec_getD d₁ ⟨i, hik⟩, fnToVec_getD d ⟨i, hik⟩, hsum ⟨i, hik⟩]
      omega
    have hsub_eq : vecSub (fnToVec d) (fnToVec d₁) = fnToVec d₂ := by
      have hlen_eq : (fnToVec d).length = (fnToVec d₁).length := by simp [fnToVec]
      apply List.ext_getElem (by rw [length_vecSub hlen_eq]; simp [fnToVec])
      intro i hi1 hi2
      have hik : i < k := by simpa [fnToVec] using hi2
      have h1 := vecSub_getD hlen_eq (by simpa [fnToVec] using hik)
      rw [List.getD_eq_getElem _ _ hi1, fnToVec_getD d ⟨i, hik⟩, fnToVec_getD d₁ ⟨i, hik⟩,
        hsum ⟨i, hik⟩] at h1
      simpa [fnToVec] using h1
    rw [hsub_eq]
    exact ⟨⟨(hB₁ d₁ hd₁_bd).mpr hd₁, hle_t⟩, (hB₂ d₂ hd₂_bd).mpr hd₂⟩

private theorem representsProfiles_rootStepDP {k : ℕ} {G : DigraphRep}
    (hG : IsOutForest G.toDigraph)
    (u : Fin G.numVertices) {B : List Bool}
    (hB : RepresentsProfiles k G ((outNeighbors G.toDigraph u).biUnion (succClosed G.toDigraph)) B)
      :
    RepresentsProfiles k G (succClosed G.toDigraph u) (rootStepDP k G.numVertices B) := by
  intro d hbd
  set C := (outNeighbors G.toDigraph u).biUnion (succClosed G.toDigraph)
  have hspec := mem_profileSet_succClosed_iff hG k u d
  dsimp only at hspec
  rw [rootStepDP, map_profileSpace_getD _ (fnToVec_mem_profileSpace hbd), hspec]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, beq_iff_eq]
  have hdec_eq : vecDec (fnToVec d) = fnToVec (fun j => d j - 1) := by
    simp [vecDec, fnToVec, List.map_ofFn, Function.comp_def]
  have hset_eq : ∀ (j₀ : Fin k) (d0 : ℕ),
      vecSet (vecDec (fnToVec d)) j₀.val d0 =
        fnToVec (fun j => if j = j₀ then d0 else d j - 1) := by
    intro j₀ d0
    apply List.ext_getElem (by simp [vecSet, vecDec, fnToVec])
    intro i hi1 hi2
    have hik : i < k := by simpa [fnToVec] using hi2
    simp only [vecSet, fnToVec, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [vecDec, hik])]
    by_cases hij : i = j₀.val
    · have hj : (⟨i, hik⟩ : Fin k) = j₀ := Fin.ext hij
      simp [hij]
    · have hj : (⟨i, hik⟩ : Fin k) ≠ j₀ := fun h => hij (congrArg Fin.val h)
      simp [hij, hj, vecDec]
  constructor
  · rintro (⟨hpos, hB_t⟩ | ⟨j₀, hj₀_lt, ⟨hj₀_zero, hrest_pos⟩, d0, hd0_lt, hB_t⟩)
    · rw [hdec_eq] at hB_t
      have hd_bd : ∀ j : Fin k, d j - 1 ≤ G.numVertices := fun j => (Nat.sub_le _ _).trans (hbd j)
      refine ⟨fun j => d j - 1, (hB _ hd_bd).mp hB_t, Or.inl fun j => ?_⟩
      have hjp : 0 < d j := hpos (d j) (by simp only [fnToVec]; exact List.mem_ofFn.mpr ⟨j, rfl⟩)
      dsimp only; omega
    · let j₀F : Fin k := ⟨j₀, hj₀_lt⟩
      rw [hset_eq j₀F d0] at hB_t
      have hd_bd : ∀ j : Fin k, (if j = j₀F then d0 else d j - 1) ≤ G.numVertices := fun j => by
        split_ifs
        · omega
        · exact (Nat.sub_le _ _).trans (hbd j)
      refine ⟨fun j => if j = j₀F then d0 else d j - 1, (hB _ hd_bd).mp hB_t,
        Or.inr ⟨j₀F, ?_, fun j hj => ?_⟩⟩
      · rwa [fnToVec_getD d j₀F] at hj₀_zero
      · have hne : j.val ≠ j₀ := fun h => hj (Fin.ext h)
        have hjp : 0 < d j := by
          have h1 := hrest_pos j.val j.isLt
          rcases h1 with h | h
          · exact absurd h hne
          · rwa [fnToVec_getD d j] at h
        dsimp only
        rw [ite_eq_right hj]; omega
  · rintro ⟨dS, hdS, hall | ⟨j₀, hj₀, hrest⟩⟩
    · left
      have hpos : ∀ x ∈ fnToVec d, 0 < x := by
        intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; rw [hall j]; omega
      have hdec_dS : vecDec (fnToVec d) = fnToVec dS := by
        rw [hdec_eq]; congr 1; funext j; rw [hall j]; simp
      have hdS_bd : ∀ j : Fin k, dS j ≤ G.numVertices := fun j => by
        have := hall j; have := hbd j; omega
      exact ⟨hpos, hdec_dS ▸ (hB dS hdS_bd).mpr hdS⟩
    · right
      have hdS_bd : ∀ j : Fin k, dS j ≤ G.numVertices := fun j => by
        simpa [Fintype.card_fin] using le_card_of_mem_profileSet hdS j
      refine ⟨j₀.val, j₀.isLt, ⟨by rw [fnToVec_getD d j₀]; exact hj₀, fun j hj => ?_⟩,
        dS j₀, Nat.lt_succ_of_le (hdS_bd j₀), ?_⟩
      · by_cases heq : j = j₀.val
        · exact Or.inl heq
        · right
          have hne : (⟨j, hj⟩ : Fin k) ≠ j₀ := fun h => heq (congrArg Fin.val h)
          rw [fnToVec_getD d ⟨j, hj⟩, hrest ⟨j, hj⟩ hne]; omega
      · have hset_dS : vecSet (vecDec (fnToVec d)) j₀.val (dS j₀) = fnToVec dS := by
          rw [hset_eq j₀ (dS j₀)]
          congr 1; funext j
          by_cases hj : j = j₀
          · subst hj; simp
          · rw [ite_eq_right hj, hrest j hj]; simp
        exact hset_dS ▸ (hB dS hdS_bd).mpr hdS

private theorem representsProfiles_foldl_merge {k : ℕ} {G : DigraphRep}
    (L : List ℕ) (hL_nodup : L.Nodup) (hL_lt : ∀ x ∈ L, x < G.numVertices)
    (getB : ℕ → List Bool)
    (hdisj : L.Pairwise fun x y =>
      ∀ (hx : x < G.numVertices) (hy : y < G.numVertices),
        Disjoint (succClosed G.toDigraph ⟨x, hx⟩) (succClosed G.toDigraph ⟨y, hy⟩))
    (hrep : ∀ x (hx : x ∈ L),
      RepresentsProfiles k G (succClosed G.toDigraph ⟨x, hL_lt x hx⟩) (getB x)) :
    let S_all : Finset (Fin G.numVertices) :=
      (Finset.univ.filter fun v : Fin G.numVertices => v.val ∈ L).biUnion (succClosed G.toDigraph)
    RepresentsProfiles k G S_all
      (L.foldl (fun acc x => mergeDP k G.numVertices acc (getB x)) (zeroDP k G.numVertices)) := by
  classical
  -- Generalize accumulator `(S0, B0)` for clean induction on `L`.
  suffices ∀ (L : List ℕ) (hL_nodup : L.Nodup) (hL_lt : ∀ x ∈ L, x < G.numVertices)
      (S0 : Finset (Fin G.numVertices)) (B0 : List Bool),
      IsSuccClosed G.toDigraph S0 →
      RepresentsProfiles k G S0 B0 →
      (∀ x (hx : x ∈ L), Disjoint S0 (succClosed G.toDigraph ⟨x, hL_lt x hx⟩)) →
      (L.Pairwise fun x y =>
        ∀ (hx : x < G.numVertices) (hy : y < G.numVertices),
          Disjoint (succClosed G.toDigraph ⟨x, hx⟩) (succClosed G.toDigraph ⟨y, hy⟩)) →
      (∀ x (hx : x ∈ L),
        RepresentsProfiles k G (succClosed G.toDigraph ⟨x, hL_lt x hx⟩) (getB x)) →
      RepresentsProfiles k G
        (S0 ∪ (Finset.univ.filter fun v : Fin G.numVertices => v.val ∈ L).biUnion
          (succClosed G.toDigraph))
        (L.foldl (fun acc x => mergeDP k G.numVertices acc (getB x)) B0) by
    have h := this L hL_nodup hL_lt ∅ (zeroDP k G.numVertices)
      (isSuccClosed_empty _) (representsProfiles_zeroDP k G)
      (fun _ _ => Finset.disjoint_empty_left _) hdisj hrep
    simpa only [Finset.empty_union] using h
  intro L
  induction L with
  | nil =>
    intro _ _ S0 B0 _ hB0 _ _ _
    have hempty : (Finset.univ.filter fun v : Fin G.numVertices => v.val ∈ ([] : List ℕ)).biUnion
        (succClosed G.toDigraph) = ∅ := by ext v; simp
    simpa [hempty] using hB0
  | cons a l ih =>
    intro hnd hlt S0 B0 hS0 hB0 hdisj0 hpw hrep_a
    have ha_lt : a < G.numVertices := hlt a (List.mem_cons_self ..)
    have hnd_l : l.Nodup := (List.nodup_cons.mp hnd).2
    have hlt_l : ∀ x ∈ l, x < G.numVertices := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hpw_cons := List.pairwise_cons.mp hpw
    let S1 := S0 ∪ succClosed G.toDigraph ⟨a, ha_lt⟩
    have hS1_succ : IsSuccClosed G.toDigraph S1 :=
      isSuccClosed_union hS0 (isSuccClosed_succClosed G.toDigraph ⟨a, ha_lt⟩)
    have hB1 : RepresentsProfiles k G S1 (mergeDP k G.numVertices B0 (getB a)) :=
      representsProfiles_mergeDP (hdisj0 a (List.mem_cons_self ..)) hS0
        (isSuccClosed_succClosed G.toDigraph ⟨a, ha_lt⟩) hB0 (hrep_a a (List.mem_cons_self ..))
    have hdisj1 : ∀ x (hx : x ∈ l), Disjoint S1 (succClosed G.toDigraph ⟨x, hlt_l x hx⟩) := by
      intro x hx
      exact Finset.disjoint_union_left.mpr
        ⟨hdisj0 x (List.mem_cons_of_mem _ hx), hpw_cons.1 x hx ha_lt (hlt_l x hx)⟩
    have hres := ih hnd_l hlt_l S1 (mergeDP k G.numVertices B0 (getB a)) hS1_succ hB1 hdisj1
      hpw_cons.2 (fun x hx => hrep_a x (List.mem_cons_of_mem _ hx))
    have hSun : S0 ∪ (Finset.univ.filter fun v : Fin G.numVertices => v.val ∈ a :: l).biUnion
        (succClosed G.toDigraph) =
        S1 ∪ (Finset.univ.filter fun v : Fin G.numVertices => v.val ∈ l).biUnion
          (succClosed G.toDigraph) := by
      ext v
      simp only [S1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_cons]
      constructor
      · rintro (hv | ⟨w, rfl | hwl, hwv⟩)
        · exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr (by simpa [Fin.eta] using hwv))
        · exact Or.inr ⟨w, hwl, hwv⟩
      · rintro ((hv | hva) | ⟨w, hwl, hwv⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨⟨a, ha_lt⟩, Or.inl rfl, hva⟩
        · exact Or.inr ⟨w, Or.inr hwl, hwv⟩
    rw [hSun]
    exact hres

/-- Exact correctness of `outForestDecider k`: accepts iff `inst ∈ MinMaxOutForest k`. -/
theorem outForestDecider_eq_true_iff (k : ℕ) (inst : MinMaxInstance) :
    outForestDecider k inst = true ↔ inst ∈ MinMaxOutForest k := by
  classical
  rw [mem_minMaxOutForest_iff, mem_minMaxProblem_iff]
  unfold outForestDecider
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    DigraphRep.isOutForestBool_eq_true_iff]
  set G := inst.graph
  set n := G.numVertices
  -- Prove that after `t` rounds of `forestDPStep`, every vertex `u` with `(succClosed G u).card ≤
  -- t`
  -- has `tbl.getD u.val []` representing `ProfileSet G.toDigraph k (succClosed G u)`!
  have hdp_exact : IsOutForest G.toDigraph →
      ∀ u : Fin n,
        RepresentsProfiles k G (succClosed G.toDigraph u) ((forestDPTable k G).getD u.val []) := by
    intro hF
    have hDAG := (isOutForest_iff.mp hF).1
    suffices ∀ t (u : Fin n), (succClosed G.toDigraph u).card ≤ t →
        RepresentsProfiles k G (succClosed G.toDigraph u)
          (((forestDPStep k G)^[t]
            (List.replicate n (List.replicate ((n + 1) ^ k) false))).getD u.val []) by
      intro u
      exact this n u ((Finset.card_le_univ _).trans (by simp [n]))
    intro t
    induction t with
    | zero =>
      intro u hcard
      have hpos : 0 < (succClosed G.toDigraph u).card :=
        Finset.card_pos.mpr ⟨u, mem_succClosed.mpr (reaches_refl _ u)⟩
      omega
    | succ t ih =>
      intro u hcard
      rw [Function.iterate_succ_apply']
      set prev := (forestDPStep k G)^[t] (List.replicate n (List.replicate ((n + 1) ^ k) false))
      have hget_u : (forestDPStep k G prev).getD u.val [] =
          rootStepDP k n (((List.range n).filter fun w => G.adjBool u.val w).foldl
            (fun acc w => mergeDP k n acc (prev.getD w [])) (zeroDP k n)) := by
        unfold forestDPStep
        have hu_lt : u.val < G.numVertices := u.isLt
        rw [List.getD_eq_getElem _ _ (by simp [hu_lt]), List.getElem_map, List.getElem_range]
      rw [hget_u]
      set children := (List.range n).filter fun w => G.adjBool u.val w
      have hch_lt : ∀ w ∈ children, w < n := fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1
      have hch_adj : ∀ w (hw : w ∈ children), G.toDigraph.Adj u ⟨w, hch_lt w hw⟩ := fun w hw =>
        (G.adjBool_fin_eq_true_iff u ⟨w, hch_lt w hw⟩).mp (List.mem_filter.mp hw).2
      have hch_card_le : ∀ w (hw : w ∈ children), (succClosed G.toDigraph ⟨w, hch_lt w hw⟩).card ≤
        t := by
        intro w hw
        have hssub : succClosed G.toDigraph ⟨w, hch_lt w hw⟩ ⊂ succClosed G.toDigraph u := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => mem_succClosed.mpr
            (reaches_trans (reaches_single (hch_adj w hw)) (mem_succClosed.mp hx)), fun heq => ?_⟩
          have hu_in : u ∈ succClosed G.toDigraph ⟨w, hch_lt w hw⟩ :=
            heq ▸ mem_succClosed.mpr (reaches_refl _ u)
          exact (isDAG_iff.mp hDAG) u (strictReaches_of_strictReaches_of_reaches
            (strictReaches_single (hch_adj w hw)) (mem_succClosed.mp hu_in))
        have hlt := Finset.card_lt_card hssub
        omega
      have hmerged := representsProfiles_foldl_merge (k := k) (G := G) children
        (List.nodup_range.filter _) hch_lt (fun w => prev.getD w [])
        (by
          refine (List.nodup_range.filter _).pairwise_of_forall_ne fun x hx y hy hne => ?_
          intro hxlt hylt
          have hdecomp := (outForest_succClosed_decomp hF u).2.1
          exact hdecomp (mem_outNeighbors.mpr (hch_adj x hx)) (mem_outNeighbors.mpr (hch_adj y hy))
            (fun h => hne (congrArg Fin.val h)))
        (fun w hw => ih ⟨w, hch_lt w hw⟩ (hch_card_le w hw))
      have hfilt_eq : (Finset.univ.filter fun v : Fin n => v.val ∈ children) =
          outNeighbors G.toDigraph u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, children, List.mem_filter,
          List.mem_range, v.isLt, mem_outNeighbors, G.adjBool_fin_eq_true_iff]
      rw [hfilt_eq] at hmerged
      exact representsProfiles_rootStepDP hF u hmerged
  -- Now relate `forestFinalB k G` to `ProfileSet G.toDigraph k Finset.univ`!
  have hfinal_iff : IsOutForest G.toDigraph →
      (((profileSpace n k).any fun v =>
        (forestFinalB k G).getD (idxOfVec n v) false &&
          v.all fun x => decide (x ≤ inst.threshold)) = true ↔
        MinMaxFeasible G.toDigraph k inst.threshold) := by
    intro hF
    set tbl := forestDPTable k G
    set srcs := (List.range n).filter fun r => G.inDegBool r == 0
    have hsrcs_lt : ∀ r ∈ srcs, r < n := fun r hr => List.mem_range.mp (List.mem_filter.mp hr).1
    have hsrcs_mem : ∀ r : Fin n, r.val ∈ srcs ↔ r ∈ sources G.toDigraph := fun r => by
      simp only [srcs, List.mem_filter, List.mem_range, r.isLt, true_and, beq_iff_eq,
        G.inDegBool_eq, inDegree_eq_card_inNeighbors, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem, mem_inNeighbors, mem_sources, isSource_iff]
      rfl
    have hrep_final := representsProfiles_foldl_merge (k := k) (G := G) srcs
      (List.nodup_range.filter _) hsrcs_lt (fun r => tbl.getD r [])
      (by
        refine (List.nodup_range.filter _).pairwise_of_forall_ne fun x hx y hy hne => ?_
        intro hxlt hylt
        exact (outForest_sources_decomp hF).1 ((hsrcs_mem ⟨x, hxlt⟩).mp hx)
          ((hsrcs_mem ⟨y, hylt⟩).mp hy) (fun h => hne (congrArg Fin.val h)))
      (fun r hr => hdp_exact hF ⟨r, hsrcs_lt r hr⟩)
    have hS_univ : (Finset.univ.filter fun v : Fin n => v.val ∈ srcs).biUnion
        (succClosed G.toDigraph) = Finset.univ := by
      have hf : (Finset.univ.filter fun v : Fin n => v.val ∈ srcs) = sources G.toDigraph := by
        ext v; simp [hsrcs_mem]
      rw [hf, (outForest_sources_decomp hF).2]
    rw [hS_univ] at hrep_final
    rw [minMaxFeasible_iff_exists_profile, List.any_eq_true]
    constructor
    · rintro ⟨v, hv_mem, hand⟩
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hand
      obtain ⟨hv_len, hv_bd⟩ := mem_profileSpace_iff.mp hv_mem
      let d : Fin k → ℕ := fun j => v.getD j.val 0
      have hv_eq : fnToVec d = v := by
        apply List.ext_getElem (by simp [fnToVec, hv_len])
        intro i hi1 hi2
        simp only [fnToVec, List.getElem_ofFn, d]
        exact List.getD_eq_getElem _ _ hi2
      have hd_bd : ∀ j : Fin k, d j ≤ n := fun j => by
        dsimp only [d]; rw [List.getD_eq_getElem _ _ (by omega)]; exact hv_bd _ (List.getElem_mem _)
      have hand' := hand
      rw [← hv_eq] at hand'
      exact ⟨d, (hrep_final d hd_bd).mp hand'.1, fun j =>
        hand.2 (d j) (by rw [← hv_eq]; exact List.mem_ofFn.mpr ⟨j, rfl⟩)⟩
    · rintro ⟨d, hd_prof, hd_le⟩
      have hd_bd : ∀ j : Fin k, d j ≤ n := fun j => by
        simpa [Fintype.card_fin, n] using le_card_of_mem_profileSet hd_prof j
      refine ⟨fnToVec d, fnToVec_mem_profileSpace hd_bd, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨(hrep_final d hd_bd).mpr hd_prof, fun x hx => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hd_le j⟩
  constructor
  · rintro ⟨⟨hk_eq, hF⟩, hres⟩
    exact ⟨hk_eq, hF, (isOutForest_iff.mp hF).1, hk_eq ▸ (hfinal_iff hF).mp hres⟩
  · rintro ⟨hk_eq, hF, _, hfeas⟩
    exact ⟨⟨hk_eq, hF⟩, (hfinal_iff hF).mpr (hk_eq ▸ hfeas)⟩

/-! ### Polynomial-Time Computability of `outForestDecider k` (Constant `k`) -/

private theorem computableInPolyTime_profileSpace (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => profileSpace n k) encUnary (encList (encList encUnary)) := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    have hr : ComputableInPolyTime (fun n : ℕ => List.range (n + 1)) encUnary (encList encUnary) :=
      range.comp (unary_add' id' (const 1))
    have hcons_map : ComputableInPolyTime
        (fun p : ℕ × ℕ => (profileSpace p.1 k).map fun tl => p.2 :: tl)
        (encPair encUnary encUnary) (encList (encList encUnary)) :=
      mapWith (f := fun q : ℕ × List ℕ => q.1 :: q.2) (cons encUnary) (snd _ _) (ih.comp (fst _ _))
    exact flatMapWith hcons_map id' hr

private theorem computableInPolyTime_idxOfVec_fixed (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ => idxOfVec p.1 (p.2.take k))
      (encPair encUnary (encList encUnary)) encUnary := by
  induction k with
  | zero =>
    have heq : (fun p : ℕ × List ℕ => idxOfVec p.1 (p.2.take 0)) = fun _ => 0 := by
      funext p; simp [idxOfVec]
    rw [heq]; exact const 0
  | succ k ih =>
    have hhead : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.headD 0)
        (encPair encUnary (encList encUnary)) encUnary := (headD 0).comp (snd _ _)
    have htail : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.tail)
        (encPair encUnary (encList encUnary)) (encList encUnary) :=
      (listTail encUnary).comp (snd _ _)
    have hpow_le : ∀ m : ℕ, ComputableInPolyTime
        (fun p : ℕ × List ℕ => (p.1 + 1) ^ min p.2.tail.length m)
        (encPair encUnary (encList encUnary)) encUnary := by
      intro m; induction m with
      | zero =>
        have heq : (fun p : ℕ × List ℕ => (p.1 + 1) ^ min p.2.tail.length 0) = fun _ => 1 := by
          funext p; simp
        rw [heq]; exact const 1
      | succ m ihm =>
        have hgt : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (m < p.2.tail.length))
            (encPair encUnary (encList encUnary)) encBool :=
          unary_lt' (const m) ((length_list encUnary).comp htail)
        have hstep := hgt.ite (unary_mul' ihm (unary_add' (fst _ _) (const 1))) ihm
        have heq : (fun p : ℕ × List ℕ =>
            if decide (m < p.2.tail.length) then (p.1 + 1) ^ min p.2.tail.length m * (p.1 + 1)
            else (p.1 + 1) ^ min p.2.tail.length m) =
            (fun p : ℕ × List ℕ => (p.1 + 1) ^ min p.2.tail.length (m + 1)) := by
          funext p
          by_cases h : m < p.2.tail.length
          · rw [decide_eq_true h]
            simp only [↓reduceIte]
            rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.pow_succ]
          · rw [decide_eq_false h]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        rwa [heq] at hstep
    have hrec : ComputableInPolyTime
        (fun p : ℕ × List ℕ => idxOfVec p.1 (p.2.tail.take k))
        (encPair encUnary (encList encUnary)) encUnary :=
      ih.comp ((fst _ _).prod htail)
    have hempty : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.isEmpty)
        (encPair encUnary (encList encUnary)) encBool := (listIsEmpty' encUnary).comp (snd _ _)
    have hstep := hempty.ite (const 0) (unary_add' (unary_mul' hhead (hpow_le k)) hrec)
    have heq : (fun p : ℕ × List ℕ =>
        if p.2.isEmpty then 0
        else p.2.headD 0 * (p.1 + 1) ^ min p.2.tail.length k + idxOfVec p.1 (p.2.tail.take k)) =
        (fun p : ℕ × List ℕ => idxOfVec p.1 (p.2.take (k + 1))) := by
      funext ⟨n, l⟩
      cases l with
      | nil => simp [idxOfVec]
      | cons x tl => simp [idxOfVec, List.length_take, Nat.min_comm]
    rwa [heq] at hstep

private theorem computableInPolyTime_vecLe :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => vecLe p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) encBool := by
  have hlen_eq : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.length == p.2.length)
      (encPair (encList encUnary) (encList encUnary)) encBool :=
    unary_beq ((length_list encUnary).comp (fst _ _)) ((length_list encUnary).comp (snd _ _))
  have hr : ComputableInPolyTime (fun p : List ℕ × List ℕ => List.range p.1.length)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) :=
    range.comp ((length_list encUnary).comp (fst _ _))
  have hall_test : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => decide (q.1.1.getD q.2 0 ≤ q.1.2.getD q.2 0))
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encBool :=
    unary_le'
      (listGetDWithInput ((fst _ _).comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) 0)
  have hall := allWithInput
    (test := fun p i => decide (p.1.getD i 0 ≤ p.2.getD i 0)) hr hall_test
  have hboth := bool_and' hlen_eq hall
  have heq : (fun p : List ℕ × List ℕ =>
      (p.1.length == p.2.length) &&
        (List.range p.1.length).all fun i => decide (p.1.getD i 0 ≤ p.2.getD i 0)) =
      (fun p : List ℕ × List ℕ => vecLe p.1 p.2) := by
    funext ⟨u, v⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hlen, hpt⟩; exact (vecLe_eq_true_iff hlen).mpr hpt
    · intro h
      have hlen : u.length = v.length := by
        clear hboth hall hall_test hr hlen_eq
        induction u generalizing v with
        | nil => cases v <;> simp_all [vecLe]
        | cons a as ih => cases v with
          | nil => simp [vecLe] at h
          | cons b bs =>
            simp only [vecLe, Bool.and_eq_true] at h
            simp [ih bs h.2]
      exact ⟨hlen, (vecLe_eq_true_iff hlen).mp h⟩
  rwa [heq] at hboth

private theorem computableInPolyTime_vecSub :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => vecSub p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  have hzip : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.zip p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList (encPair encUnary encUnary)) :=
    zip encUnary encUnary
  have hmap := mapWith (f := fun q : ℕ × (ℕ × ℕ) => q.2.1 - q.2.2)
    (unary_sub' ((fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
      ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))) (const 0) hzip
  have heq : (fun p : List ℕ × List ℕ => (p.1.zip p.2).map fun ab => ab.1 - ab.2) =
      (fun p : List ℕ × List ℕ => vecSub p.1 p.2) := by
    funext ⟨u, v⟩
    induction u generalizing v with
    | nil => simp [vecSub]
    | cons a as ih => cases v with
      | nil => simp [vecSub]
      | cons b bs => simp [vecSub, ih]
  rwa [heq] at hmap

private theorem computableInPolyTime_zeroDP (k : ℕ) :
    ComputableInPolyTime (zeroDP k) encUnary encBits := by
  have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encUnary encUnary :=
    (unary_pow k).comp (unary_add' id' (const 1))
  exact mapToBitsWithInput (range.comp hpow) (unary_beq (snd _ _) (const 0))

private theorem computableInPolyTime_mergeDP (k : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => mergeDP k p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  let encP := encPair (encPair encUnary encBits) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encP encUnary :=
    by fun_prop
  have hps : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => profileSpace p.1.1 k)
      encP (encList (encList encUnary)) := (computableInPolyTime_profileSpace k).comp hn
  have htest : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ =>
        r.1.1.1.2.getD (idxOfVec r.1.1.1.1 (r.2.take k)) false &&
          vecLe r.2 r.1.2 &&
          r.1.1.2.getD (idxOfVec r.1.1.1.1 ((vecSub r.1.2 r.2).take k)) false)
      (encPair (encPair encP (encList encUnary)) (encList encUnary)) encBool := by
    let encR := encPair (encPair encP (encList encUnary)) (encList encUnary)
    have hnR : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ => r.1.1.1.1) encR encUnary :=
      by fun_prop
    have hB1 : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ => r.1.1.1.2) encR encBits :=
      by fun_prop
    have hB2 : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ => r.1.1.2) encR encBits :=
      by fun_prop
    have hv : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ => r.1.2) encR
        (encList encUnary) := by fun_prop
    have hv1 : ComputableInPolyTime
        (fun r : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ => r.2) encR
        (encList encUnary) := by fun_prop
    have hidx1 := (computableInPolyTime_idxOfVec_fixed k).comp (hnR.prod hv1)
    have hsub := computableInPolyTime_vecSub.comp (hv.prod hv1)
    have hidx2 := (computableInPolyTime_idxOfVec_fixed k).comp (hnR.prod hsub)
    exact bool_and'
      (bool_and' (bitsGetDWithInput hB1 hidx1 false)
        (computableInPolyTime_vecLe.comp (hv1.prod hv)))
      (bitsGetDWithInput hB2 hidx2 false)
  have hps_fst : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × List ℕ => profileSpace q.1.1.1 k)
      (encPair encP (encList encUnary)) (encList (encList encUnary)) :=
    hps.comp (fst _ _)
  have hany : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × List ℕ =>
        (profileSpace q.1.1.1 k).any fun v₁ =>
          q.1.1.2.getD (idxOfVec q.1.1.1 (v₁.take k)) false &&
            vecLe v₁ q.2 &&
            q.1.2.getD (idxOfVec q.1.1.1 ((vecSub q.2 v₁).take k)) false)
      (encPair encP (encList encUnary)) encBool :=
    anyWithInput
      (test := fun (q : ((ℕ × List Bool) × List Bool) × List ℕ) (v₁ : List ℕ) =>
        q.1.1.2.getD (idxOfVec q.1.1.1 (v₁.take k)) false &&
          vecLe v₁ q.2 &&
          q.1.2.getD (idxOfVec q.1.1.1 ((vecSub q.2 v₁).take k)) false)
      hps_fst htest
  have hmap := mapToBitsWithInput
    (f := fun (p : (ℕ × List Bool) × List Bool) (v : List ℕ) =>
      (profileSpace p.1.1 k).any fun v₁ =>
        p.1.2.getD (idxOfVec p.1.1 (v₁.take k)) false && vecLe v₁ v &&
          p.2.getD (idxOfVec p.1.1 ((vecSub v v₁).take k)) false)
    hps hany
  have heq : (fun p : (ℕ × List Bool) × List Bool =>
      (profileSpace p.1.1 k).map fun v =>
        (profileSpace p.1.1 k).any fun v₁ =>
          p.1.2.getD (idxOfVec p.1.1 (v₁.take k)) false && vecLe v₁ v &&
            p.2.getD (idxOfVec p.1.1 ((vecSub v v₁).take k)) false) =
      (fun p : (ℕ × List Bool) × List Bool => mergeDP k p.1.1 p.1.2 p.2) := by
    funext ⟨⟨n, B1⟩, B2⟩
    unfold mergeDP
    refine List.map_congr_left fun v hv => ?_
    have hv_len := (mem_profileSpace_iff.mp hv).1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    refine exists_congr fun v₁ => and_congr_right fun hv₁ => ?_
    have hv₁_len := (mem_profileSpace_iff.mp hv₁).1
    have hsub_len : (vecSub v v₁).length = k := by
      rw [length_vecSub (hv_len.trans hv₁_len.symm), hv_len]
    rw [List.take_of_length_le hv₁_len.le, List.take_of_length_le hsub_len.le]
  rwa [heq] at hmap

private theorem computableInPolyTime_rootStepDP (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => rootStepDP k p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := fst _ _
  have hps : ComputableInPolyTime (fun p : ℕ × List Bool => profileSpace p.1 k)
      encP (encList (encList encUnary)) := (computableInPolyTime_profileSpace k).comp hn
  have hdec : ComputableInPolyTime vecDec (encList encUnary) (encList encUnary) :=
    mapWith (f := fun q : ℕ × ℕ => q.2 - 1)
      (unary_sub' (snd encUnary encUnary) (const 1)) (const 0) id'
  have hset : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => vecSet q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) := by
    let encQ := encPair (encPair (encList encUnary) encUnary) encUnary
    have hr : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => List.range q.1.1.length)
        encQ (encList encUnary) :=
      range.comp ((length_list encUnary).comp ((fst _ _).comp (fst _ _)))
    have hbody : ComputableInPolyTime
        (fun r : ((List ℕ × ℕ) × ℕ) × ℕ =>
          if r.2 == r.1.1.2 then r.1.2 else r.1.1.1.getD r.2 0)
        (encPair encQ encUnary) encUnary :=
      (unary_beq (snd _ _) ((snd _ _).comp ((fst _ _).comp (fst _ _)))).ite
        ((snd _ _).comp (fst _ _))
        (listGetDWithInput ((fst _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
    exact mapWith hbody id' hr
  have hbranch1 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List ℕ =>
        q.2.all (fun x => decide (0 < x)) &&
          q.1.2.getD (idxOfVec q.1.1 ((vecDec q.2).take k)) false)
      (encPair encP (encList encUnary)) encBool := by
    have hall : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List ℕ => q.2.all fun x => decide (0 < x))
        (encPair encP (encList encUnary)) encBool :=
      allWithInput (test := fun (_ : (ℕ × List Bool) × List ℕ) (x : ℕ) => decide (0 < x))
        (snd encP (encList encUnary)) (unary_lt' (const 0) (snd _ _))
    have hidx : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List ℕ => idxOfVec q.1.1 ((vecDec q.2).take k))
        (encPair encP (encList encUnary)) encUnary :=
      (computableInPolyTime_idxOfVec_fixed k).comp
        (((fst encUnary encBits).comp (fst encP (encList encUnary))).prod
          (hdec.comp (snd encP (encList encUnary))))
    exact bool_and' hall
      (bitsGetDWithInput ((snd encUnary encBits).comp (fst encP (encList encUnary))) hidx false)
  have hbranch2 : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List ℕ =>
        (List.range k).any fun j₀ =>
          q.2.getD j₀ 0 == 0 &&
          (List.range k).all (fun j => j == j₀ || decide (0 < q.2.getD j 0)) &&
          (List.range (q.1.1 + 1)).any fun d0 =>
            q.1.2.getD (idxOfVec q.1.1 ((vecSet (vecDec q.2) j₀ d0).take k)) false)
      (encPair encP (encList encUnary)) encBool := by
    let encR := encPair (encPair encP (encList encUnary)) encUnary
    have hget0 : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List ℕ) × ℕ => r.1.2.getD r.2 0 == 0) encR encBool :=
      unary_beq (listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) 0) (const 0)
    have hall_j : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List ℕ) × ℕ =>
          (List.range k).all fun j => j == r.2 || decide (0 < r.1.2.getD j 0)) encR encBool :=
      allWithInput
        (test := fun (r : ((ℕ × List Bool) × List ℕ) × ℕ) (j : ℕ) =>
          j == r.2 || decide (0 < r.1.2.getD j 0))
        (const (List.range k))
        (bool_or' (unary_beq (snd _ _) ((snd _ _).comp (fst _ _)))
          (unary_lt' (const 0)
            (listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)))
    have hany_d0 : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List ℕ) × ℕ =>
          (List.range (r.1.1.1 + 1)).any fun d0 =>
            r.1.1.2.getD (idxOfVec r.1.1.1 ((vecSet (vecDec r.1.2) r.2 d0).take k)) false)
        encR encBool := by
      have hrd : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × List ℕ) × ℕ => List.range (r.1.1.1 + 1))
          encR (encList encUnary) :=
        range.comp (unary_add' ((fst _ _).comp ((fst _ _).comp (fst _ _))) (const 1))
      have hvset : ComputableInPolyTime
          (fun s : (((ℕ × List Bool) × List ℕ) × ℕ) × ℕ => vecSet (vecDec s.1.1.2) s.1.2 s.2)
          (encPair encR encUnary) (encList encUnary) :=
        hset.comp (((hdec.comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
          ((snd _ _).comp (fst _ _))).prod (snd _ _))
      have hidx := (computableInPolyTime_idxOfVec_fixed k).comp
        (((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod hvset)
      have hbit := bitsGetDWithInput
        ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) hidx false
      exact anyWithInput
        (test := fun r d0 =>
          r.1.1.2.getD (idxOfVec r.1.1.1 ((vecSet (vecDec r.1.2) r.2 d0).take k)) false)
        hrd hbit
    exact anyWithInput
      (test := fun (q : (ℕ × List Bool) × List ℕ) (j₀ : ℕ) =>
        q.2.getD j₀ 0 == 0 &&
        (List.range k).all (fun j => j == j₀ || decide (0 < q.2.getD j 0)) &&
        (List.range (q.1.1 + 1)).any fun d0 =>
          q.1.2.getD (idxOfVec q.1.1 ((vecSet (vecDec q.2) j₀ d0).take k)) false)
      (const (List.range k)) (bool_and' (bool_and' hget0 hall_j) hany_d0)
  have hmap := mapToBitsWithInput
    (f := fun (p : ℕ × List Bool) (v : List ℕ) =>
      (v.all (fun x => decide (0 < x)) && p.2.getD (idxOfVec p.1 ((vecDec v).take k)) false) ||
      ((List.range k).any fun j₀ =>
        v.getD j₀ 0 == 0 &&
        (List.range k).all (fun j => j == j₀ || decide (0 < v.getD j 0)) &&
        (List.range (p.1 + 1)).any fun d0 =>
          p.2.getD (idxOfVec p.1 ((vecSet (vecDec v) j₀ d0).take k)) false))
    hps (bool_or' hbranch1 hbranch2)
  have heq : (fun p : ℕ × List Bool =>
      (profileSpace p.1 k).map fun v =>
        (v.all (fun x => decide (0 < x)) && p.2.getD (idxOfVec p.1 ((vecDec v).take k)) false) ||
        ((List.range k).any fun j₀ =>
          v.getD j₀ 0 == 0 &&
          (List.range k).all (fun j => j == j₀ || decide (0 < v.getD j 0)) &&
          (List.range (p.1 + 1)).any fun d0 =>
            p.2.getD (idxOfVec p.1 ((vecSet (vecDec v) j₀ d0).take k)) false)) =
      (fun p : ℕ × List Bool => rootStepDP k p.1 p.2) := by
    funext ⟨n, B⟩
    unfold rootStepDP
    refine List.map_congr_left fun v hv => ?_
    have hv_len := (mem_profileSpace_iff.mp hv).1
    have hdec_len : (vecDec v).length = k := by simp [vecDec, hv_len]
    rw [List.take_of_length_le hdec_len.le]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    refine exists_congr fun j₀ => and_congr_right fun _ => ?_
    simp only [Bool.and_eq_true]
    refine and_congr_right fun _ => ?_
    simp only [List.any_eq_true]
    refine exists_congr fun d0 => and_congr_right fun _ => ?_
    have hset_len : (vecSet (vecDec v) j₀ d0).length = k := by simp [vecSet, hdec_len]
    rw [List.take_of_length_le hset_len.le]
  rwa [heq] at hmap

private theorem length_mergeDP (k n : ℕ) (B₁ B₂ : List Bool) :
    (mergeDP k n B₁ B₂).length = (n + 1) ^ k := by
  simp [mergeDP, length_profileSpace]

private theorem length_rootStepDP (k n : ℕ) (B : List Bool) :
    (rootStepDP k n B).length = (n + 1) ^ k := by
  simp [rootStepDP, length_profileSpace]

private theorem computableInPolyTime_forestDPStep (k : ℕ) :
    ComputableInPolyTime (fun p : DigraphRep × List (List Bool) => forestDPStep k p.1 p.2)
      (encPair encDigraphRep (encList encBits)) (encList encBits) := by
  let encP := encPair encDigraphRep (encList encBits)
  have hn : ComputableInPolyTime (fun p : DigraphRep × List (List Bool) => p.1.numVertices)
      encP encUnary := by fun_prop
  have hr :
      ComputableInPolyTime (fun p : DigraphRep × List (List Bool) => List.range p.1.numVertices)
        encP (encList encUnary) := range.comp hn
  have hu_step : ComputableInPolyTime
      (fun q : (DigraphRep × List (List Bool)) × ℕ =>
        let n := q.1.1.numVertices
        let children := (List.range n).filter fun w => q.1.1.adjBool q.2 w
        let merged := children.foldl (fun acc w => mergeDP k n acc (q.1.2.getD w [])) (zeroDP k n)
        rootStepDP k n merged)
      (encPair encP encUnary) encBits := by
    let encQ := encPair encP encUnary
    have hnQ :
        ComputableInPolyTime (fun q : (DigraphRep × List (List Bool)) × ℕ => q.1.1.numVertices)
          encQ encUnary := by fun_prop
    have hch : ComputableInPolyTime
        (fun q : (DigraphRep × List (List Bool)) × ℕ =>
          (List.range q.1.1.numVertices).filter fun w => q.1.1.adjBool q.2 w)
        encQ (encList encUnary) :=
      filterWith
        (computableInPolyTime_adjBool_unary.comp
          ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
            ((snd _ _).comp (fst _ _))).prod (snd _ _)))
        id' (range.comp hnQ)
    have hinit := (computableInPolyTime_zeroDP k).comp hnQ
    have hstep_fold : ComputableInPolyTime
        (fun r : (((DigraphRep × List (List Bool)) × ℕ) × List Bool) × ℕ =>
          mergeDP k r.1.1.1.1.numVertices r.1.2 (r.1.1.1.2.getD r.2 []))
        (encPair (encPair encQ encBits) encUnary) encBits :=
      (computableInPolyTime_mergeDP k).comp
        (((hnQ.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod
          (listGetDWithInput ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
            (snd _ _) []))
    have hpowQ : ComputableInPolyTime
        (fun q : (DigraphRep × List (List Bool)) × ℕ => (q.1.1.numVertices + 1) ^ k)
        encQ encUnary := ((unary_pow k).comp (unary_add' id' (const 1))).comp hnQ
    have hmerged : ComputableInPolyTime
        (fun q : (DigraphRep × List (List Bool)) × ℕ =>
          ((List.range q.1.1.numVertices).filter fun w => q.1.1.adjBool q.2 w).foldl
            (fun acc w => mergeDP k q.1.1.numVertices acc (q.1.2.getD w []))
            (zeroDP k q.1.1.numVertices))
        encQ encBits := by
      refine foldlWithInput_of_bounded_growth hinit ⟨hch, hstep_fold, inferInstance, inferInstance⟩
        (growth := fun q => (q.1.1.numVertices + 1) ^ k) ⟨hpowQ.polyBounded, ?_⟩
      intro q acc w _
      simp only [encBits_apply, length_mergeDP]
      omega
    exact (computableInPolyTime_rootStepDP k).comp (hnQ.prod hmerged)
  exact mapWith hu_step id' hr

private theorem length_encList_encBits_forestDPStep (k : ℕ) (G : DigraphRep)
    (tbl : List (List Bool)) :
    (encList encBits (forestDPStep k G tbl)).length =
      G.numVertices * (2 * (G.numVertices + 1) ^ k + 1) := by
  have haux : ∀ (L : List (List Bool)) (m : ℕ), (∀ b ∈ L, b.length = m) →
      (encList encBits L).length = L.length * (2 * m + 1) := by
    intro L m hL
    induction L with
    | nil => simp [encList_nil]
    | cons b ls ih =>
      simp only [encList_cons, List.length_append, length_frame, encBits_apply, List.length_cons,
        ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), hL b (List.mem_cons_self ..)]
      ring
  have h := haux (forestDPStep k G tbl) ((G.numVertices + 1) ^ k) (fun b hb => by
    simp only [forestDPStep, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact length_rootStepDP k G.numVertices _)
  simpa [forestDPStep] using h

/-- `outForestDecider k` is computable in polynomial time for every constant `k`. -/
theorem computableInPolyTime_outForestDecider (k : ℕ) :
    ComputableInPolyTime (outForestDecider k) encMinMax encBool := by
  have hG : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph)
      encMinMax encDigraphRep := by fun_prop
  have hn : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph.numVertices)
      encMinMax encUnary := by fun_prop
  have hk_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.numAgents)
      encMinMax encNat := by fun_prop
  have hd_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.threshold)
      encMinMax encNat := by fun_prop
  have hk_eq : ComputableInPolyTime (fun inst : MinMaxInstance => decide (inst.numAgents = k))
      encMinMax encBool := by
    have hboth := bool_and' (binary_le' hk_b (const k)) (binary_le' (const k) hk_b)
    have heq : (fun inst : MinMaxInstance =>
        decide (inst.numAgents ≤ k) && decide (k ≤ inst.numAgents)) =
        (fun inst : MinMaxInstance => decide (inst.numAgents = k)) := by
      funext inst; apply Bool.eq_iff_iff.mpr; simp; omega
    rwa [heq] at hboth
  have hF := computableInPolyTime_isOutForestBool.comp hG
  have hpow : ComputableInPolyTime (fun G : DigraphRep => (G.numVertices + 1) ^ k)
      encDigraphRep encUnary :=
    ((unary_pow k).comp (unary_add' id' (const 1))).comp (by fun_prop)
  have htbl_G : ComputableInPolyTime (forestDPTable k) encDigraphRep (encList encBits) := by
    have hnG : ComputableInPolyTime (fun G : DigraphRep => G.numVertices)
        encDigraphRep encUnary := by fun_prop
    have hzeroBit : ComputableInPolyTime
        (fun G : DigraphRep => List.replicate ((G.numVertices + 1) ^ k) false)
        encDigraphRep encBits := by
      have hrange_pow : ComputableInPolyTime
          (fun G : DigraphRep => List.range ((G.numVertices + 1) ^ k))
          encDigraphRep (encList encUnary) := range.comp hpow
      have hmap : ComputableInPolyTime
          (fun G : DigraphRep => (List.range ((G.numVertices + 1) ^ k)).map fun _ => false)
          encDigraphRep encBits :=
        mapToBitsWithInput (f := fun (_ : DigraphRep) (_ : ℕ) => false) hrange_pow (const false)
      have heq : (fun G : DigraphRep => (List.range ((G.numVertices + 1) ^ k)).map fun _ => false) =
          (fun G : DigraphRep => List.replicate ((G.numVertices + 1) ^ k) false) := by
        funext G; simp [List.map_const']
      rwa [heq] at hmap
    have hinit : ComputableInPolyTime
        (fun G : DigraphRep =>
          List.replicate G.numVertices (List.replicate ((G.numVertices + 1) ^ k) false))
        encDigraphRep (encList encBits) := by
      have hmap : ComputableInPolyTime
          (fun G : DigraphRep =>
            (List.range G.numVertices).map fun _ => List.replicate ((G.numVertices + 1) ^ k) false)
          encDigraphRep (encList encBits) :=
        mapWith (f := fun q : List Bool × ℕ => q.1) (fst _ _) hzeroBit (range.comp hnG)
      have heq : (fun G : DigraphRep =>
          (List.range G.numVertices).map fun _ => List.replicate ((G.numVertices + 1) ^ k) false) =
          (fun G : DigraphRep =>
            List.replicate G.numVertices (List.replicate ((G.numVertices + 1) ^ k) false)) := by
        funext G; simp [List.map_const']
      rwa [heq] at hmap
    have hgrow : ComputableInPolyTime
        (fun G : DigraphRep => G.numVertices * (2 * (G.numVertices + 1) ^ k + 1))
        encDigraphRep encUnary :=
      unary_mul' hnG (unary_add' (unary_mul' (const 2) hpow) (const 1))
    refine iterateWithInput_of_bounded_growth hnG hinit (computableInPolyTime_forestDPStep k)
      (growth := fun G => G.numVertices * (2 * (G.numVertices + 1) ^ k + 1))
      ⟨hgrow.polyBounded, ?_⟩
    intro G tbl
    rw [length_encList_encBits_forestDPStep]
    omega
  have hfinalB_G : ComputableInPolyTime (forestFinalB k) encDigraphRep encBits := by
    have hnG : ComputableInPolyTime (fun G : DigraphRep => G.numVertices)
        encDigraphRep encUnary := by fun_prop
    have hsrcs : ComputableInPolyTime
        (fun G : DigraphRep => (List.range G.numVertices).filter fun r => G.inDegBool r == 0)
        encDigraphRep (encList encUnary) :=
      filterWith
        (unary_beq (computableInPolyTime_inDegBool.comp ((fst _ _).prod (snd _ _))) (const 0))
        id' (range.comp hnG)
    have hstep_f : ComputableInPolyTime
        (fun r : (DigraphRep × List Bool) × ℕ =>
          mergeDP k r.1.1.numVertices r.1.2 ((forestDPTable k r.1.1).getD r.2 []))
        (encPair (encPair encDigraphRep encBits) encUnary) encBits :=
      (computableInPolyTime_mergeDP k).comp
        (((hnG.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod
          (listGetDWithInput (htbl_G.comp ((fst _ _).comp (fst _ _))) (snd _ _) []))
    refine foldlWithInput_of_bounded_growth ((computableInPolyTime_zeroDP k).comp hnG)
      ⟨hsrcs, hstep_f, inferInstance, inferInstance⟩
      (growth := fun G => (G.numVertices + 1) ^ k) ⟨hpow.polyBounded, ?_⟩
    intro G acc r _
    simp only [encBits_apply, length_mergeDP]
    omega
  have hfinalB : ComputableInPolyTime (fun inst : MinMaxInstance => forestFinalB k inst.graph)
      encMinMax encBits := hfinalB_G.comp hG
  have hps :
      ComputableInPolyTime (fun inst : MinMaxInstance => profileSpace inst.graph.numVertices k)
        encMinMax (encList (encList encUnary)) := (computableInPolyTime_profileSpace k).comp hn
  have hchk_test : ComputableInPolyTime
      (fun q : MinMaxInstance × List ℕ =>
        (forestFinalB k q.1.graph).getD (idxOfVec q.1.graph.numVertices (q.2.take k)) false &&
          q.2.all fun x => decide (x ≤ q.1.threshold))
      (encPair encMinMax (encList encUnary)) encBool := by
    have hidx := (computableInPolyTime_idxOfVec_fixed k).comp ((hn.comp (fst _ _)).prod (snd _ _))
    have hbit := bitsGetDWithInput (hfinalB.comp (fst _ _)) hidx false
    have hall := allWithInput
      (test := fun (q : MinMaxInstance × List ℕ) (x : ℕ) => decide (x ≤ q.1.threshold))
      (snd _ _) (binary_le' (unary_to_binary.comp (snd _ _)) (hd_b.comp ((fst _ _).comp (fst _ _))))
    exact bool_and' hbit hall
  have hany : ComputableInPolyTime
      (fun inst : MinMaxInstance =>
        (profileSpace inst.graph.numVertices k).any fun v =>
          (forestFinalB k inst.graph).getD (idxOfVec inst.graph.numVertices (v.take k)) false &&
            v.all fun x => decide (x ≤ inst.threshold))
      encMinMax encBool :=
    anyWithInput
      (test := fun (inst : MinMaxInstance) (v : List ℕ) =>
        (forestFinalB k inst.graph).getD (idxOfVec inst.graph.numVertices (v.take k)) false &&
          v.all fun x => decide (x ≤ inst.threshold))
      hps hchk_test
  have heq : (fun inst : MinMaxInstance =>
      (profileSpace inst.graph.numVertices k).any fun v =>
        (forestFinalB k inst.graph).getD (idxOfVec inst.graph.numVertices (v.take k)) false &&
          v.all fun x => decide (x ≤ inst.threshold)) =
      (fun inst : MinMaxInstance =>
        (profileSpace inst.graph.numVertices k).any fun v =>
          (forestFinalB k inst.graph).getD (idxOfVec inst.graph.numVertices v) false &&
            v.all fun x => decide (x ≤ inst.threshold)) := by
    funext inst
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [List.take_of_length_le (mem_profileSpace_iff.mp hv).1.le]
  rw [heq] at hany
  exact bool_and' (bool_and' hk_eq hF) hany

/-- **Theorem 8 (`th:same-tree-const-MINMAX`)**: for any constant number `k` of agents,
`CG Min-Max Dissatisfaction` is solvable in polynomial time when the preference graph is an
out-forest. -/
theorem minMaxOutForest_mem_P (k : ℕ) : MinMaxOutForest k ∈ P encMinMax :=
  ⟨outForestDecider k, computableInPolyTime_outForestDecider k,
    fun inst => (outForestDecider_eq_true_iff k inst).symm⟩

end Papers.arxiv_2312_01804
