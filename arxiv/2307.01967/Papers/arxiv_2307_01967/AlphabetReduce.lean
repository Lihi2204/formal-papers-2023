module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Papers.arxiv_2307_01967.Defs

import Mathlib.Data.List.Lex
import Mathlib.Data.List.Perm.Basic

/-!
# Linear-Time Polynomial-Alphabet Rank Reduction (`O(c · n)`)

Implements the pure specification of stable counting sort (`stableCountingSort`), `c`-pass
base-`B` LSD radix sorting of indices (`radixSortIndices`), and order-preserving dense
alphabet reduction (`reduceAlphabet`) mapping any string `T : List ℕ` of length `n` over a
polynomial integer alphabet `Σ ⊆ [0, (n + 1)^c)` to a string `T' : List ℕ` of length `n` with
entries in `{1, …, n}` satisfying `T'[i] < T'[j] ↔ T[i] < T[j]` and `T'[i] = T'[j] ↔ T[i] = T[j]`.

This bridges polynomial integer alphabets `σ ≤ n^O(1)` (`main.tex:159-160`) to linear-time DC3
suffix array construction and edge-sorted DAWG construction.

## Main definitions

* `Papers.arxiv_2307_01967.stableCountingSort`: stable bucket sort of `xs : List α` by keys
  `key : α → ℕ` in `[0, bound)`.
* `Papers.arxiv_2307_01967.radixSortIndices`: `c`-pass base-`B` LSD radix sort of
  `List.range n` by `key : ℕ → ℕ`.
* `Papers.arxiv_2307_01967.assignRanks`, `reduceAlphabet`: maps `T : List ℕ` (with entries
  `< (|T| + 1)^c`) to its order-preserving 1-based dense rank string in `[1, |T|]`.

## Main results

* `stableCountingSort_perm`, `stableCountingSort_pairwise`: permutation, monotonicity, and
  stability of `stableCountingSort`.
* `radixSortIndices_perm`, `radixSortIndices_pairwise`: correctness of `c`-pass LSD radix sort.
* `length_reduceAlphabet`, `reduceAlphabet_pos`, `reduceAlphabet_le_length`,
  `reduceAlphabet_lt_iff`, `reduceAlphabet_eq_iff`: exact order-isomorphism of `reduceAlphabet`.
* `isSuffixArray_reduceAlphabet_iff`, `lcpArray_reduceAlphabet`: suffix array and LCP invariance
  under `reduceAlphabet`.
-/

public section

namespace Papers.arxiv_2307_01967

/-! ## Stable Counting Sort -/

/-- Stable bucket sort of `xs : List α` by integer key `key : α → ℕ` with keys `< bound`.
Extensionally identical to the `O(|xs| + bound)` two-pass prefix-sum counting sort on Word-RAM. -/
def stableCountingSort {α : Type*} (bound : ℕ) (key : α → ℕ) (xs : List α) : List α :=
  (List.range bound).flatMap fun k => xs.filter fun x => decide (key x = k)

private theorem stableCountingSort_succ {α : Type*} (bound : ℕ) (key : α → ℕ) (xs : List α) :
    stableCountingSort (bound + 1) key xs =
      stableCountingSort bound key xs ++ xs.filter (fun x => decide (key x = bound)) := by
  unfold stableCountingSort
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem stableCountingSort_filter_lt {α : Type*} (b : ℕ) (key : α → ℕ) (xs : List α) :
    stableCountingSort b key xs =
      stableCountingSort b key (xs.filter fun x => decide (key x < b)) := by
  unfold stableCountingSort
  have hcongr : ∀ k ∈ List.range b,
      xs.filter (fun x => decide (key x = k)) =
      (xs.filter (fun x => decide (key x < b))).filter (fun x => decide (key x = k)) := by
    intro k hk
    rw [List.mem_range] at hk
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases heq : key x = k
    · simp [heq, hk]
    · simp [heq]
  have h1 : ∀ (l : List ℕ) (f g : ℕ → List α), (∀ k ∈ l, f k = g k) →
      l.flatMap f = l.flatMap g := by
    intro l f g h
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun k hk => h k (List.mem_cons_of_mem a hk))]
  exact h1 (List.range b) _ _ hcongr

/-- Membership in `stableCountingSort`: `x ∈ stableCountingSort bound key xs` iff `x ∈ xs` and
`key x < bound`. -/
theorem mem_stableCountingSort_iff {α : Type*} {bound : ℕ} {key : α → ℕ} {xs : List α} {x : α} :
    x ∈ stableCountingSort bound key xs ↔ x ∈ xs ∧ key x < bound := by
  unfold stableCountingSort
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hx, rfl⟩; exact ⟨hx, hk⟩
  · rintro ⟨hx, hk⟩; exact ⟨key x, hk, hx, rfl⟩

private theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [Bool.not_true, ↓reduceIte, List.cons_append]
      exact ih.cons a

/-- `stableCountingSort` is a permutation of `xs` whenever all keys lie in `[0, bound)`. -/
theorem stableCountingSort_perm {α : Type*} {bound : ℕ} {key : α → ℕ} {xs : List α}
    (hbound : ∀ x ∈ xs, key x < bound) :
    (stableCountingSort bound key xs).Perm xs := by
  induction bound generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [stableCountingSort]
    | cons x _ => exact absurd (hbound x List.mem_cons_self) (Nat.not_lt_zero _)
  | succ b ih =>
    rw [stableCountingSort_succ, stableCountingSort_filter_lt]
    have hlt : ∀ x ∈ xs.filter (fun x => decide (key x < b)), key x < b := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
    have hperm_lt := ih hlt
    have hsplit : (xs.filter (fun x => decide (key x < b)) ++
        xs.filter (fun x => decide (key x = b))).Perm xs := by
      have hpart := perm_filter_append_filter_not (fun x => decide (key x < b)) xs
      have heq : xs.filter (fun x => !decide (key x < b)) =
          xs.filter (fun x => decide (key x = b)) := by
        apply List.filter_congr
        intro x hx
        have hxb := hbound x hx
        by_cases h : key x < b
        · simp [h, show key x ≠ b by omega]
        · simp [show key x = b by omega]
      exact heq ▸ hpart
    exact (hperm_lt.append_right _).trans hsplit

/-- Length preservation of `stableCountingSort`. -/
theorem length_stableCountingSort {α : Type*} {bound : ℕ} {key : α → ℕ} {xs : List α}
    (hbound : ∀ x ∈ xs, key x < bound) :
    (stableCountingSort bound key xs).length = xs.length :=
  (stableCountingSort_perm hbound).length_eq

/-- Monotonicity and stability of `stableCountingSort`: if `xs.Pairwise R`, then
`stableCountingSort bound key xs` is pairwise ordered by
`key a < key b ∨ (key a = key b ∧ R a b)`. -/
theorem stableCountingSort_pairwise {α : Type*} {R : α → α → Prop} {bound : ℕ} {key : α → ℕ}
    {xs : List α} (hR : xs.Pairwise R) :
    (stableCountingSort bound key xs).Pairwise
      (fun a b => key a < key b ∨ (key a = key b ∧ R a b)) := by
  induction bound with
  | zero => simp [stableCountingSort]
  | succ b ih =>
    rw [stableCountingSort_succ, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · have hf := hR.filter (fun x => decide (key x = b))
      rw [List.pairwise_iff_getElem] at hf ⊢
      intro i j hi hj hij
      have hmem_i := List.getElem_mem hi
      have hmem_j := List.getElem_mem hj
      simp only [List.mem_filter, decide_eq_true_eq] at hmem_i hmem_j
      exact Or.inr ⟨hmem_i.2.trans hmem_j.2.symm, hf i j hi hj hij⟩
    · intro a ha c hc
      have ha' := (mem_stableCountingSort_iff.mp ha).2
      have hc' : key c = b := of_decide_eq_true (List.mem_filter.mp hc).2
      exact Or.inl (by omega)

/-! ## Multi-Pass Base-`B` LSD Radix Sort -/

/-- `c`-pass base-`B` LSD radix sort starting from an initial list `xs` by `key : α → ℕ`. -/
def radixSortLoop {α : Type*} (B : ℕ) (key : α → ℕ) : ℕ → List α → List α
  | 0, xs => xs
  | p + 1, xs =>
    let xs' := radixSortLoop B key p xs
    stableCountingSort B (fun x => (key x / B ^ p) % B) xs'

/-- `c`-pass base-`B` LSD radix sort of `List.range n` by `key : ℕ → ℕ`. -/
def radixSortIndices (B c n : ℕ) (key : ℕ → ℕ) : List ℕ :=
  radixSortLoop B key c (List.range n)

/-- `radixSortLoop` preserves permutation for any base `B ≥ 1`. -/
theorem radixSortLoop_perm {α : Type*} {B : ℕ} (hB : 0 < B) (key : α → ℕ) (c : ℕ) (xs : List α) :
    (radixSortLoop B key c xs).Perm xs := by
  induction c with
  | zero => exact List.Perm.refl _
  | succ p ih =>
    unfold radixSortLoop
    exact (stableCountingSort_perm fun _ _ => Nat.mod_lt _ hB).trans ih

/-- Exact LSD radix-sort invariant: after `p` passes in base `B ≥ 1`, the output is stably ordered
by `key x % B ^ p`. -/
theorem radixSortLoop_pairwise {α : Type*} {R : α → α → Prop} {B : ℕ} (hB : 0 < B)
    (key : α → ℕ) (p : ℕ) {xs : List α} (hR : xs.Pairwise R) :
    (radixSortLoop B key p xs).Pairwise
      (fun a b => key a % B ^ p < key b % B ^ p ∨ (key a % B ^ p = key b % B ^ p ∧ R a b)) := by
  induction p with
  | zero =>
    simpa [radixSortLoop, Nat.mod_one] using hR
  | succ p ih =>
    unfold radixSortLoop
    have hstep := stableCountingSort_pairwise (bound := B)
      (key := fun x => (key x / B ^ p) % B) ih
    refine hstep.imp fun {a b} hab => ?_
    have hdecomp : ∀ x, key x % B ^ (p + 1) = ((key x / B ^ p) % B) * B ^ p + key x % B ^ p := by
      intro x
      have h1 : B ^ (p + 1) = B ^ p * B := Nat.pow_succ B p
      rw [h1, Nat.mod_mul, Nat.mul_comm (B ^ p), Nat.add_comm]
    have hmod_lt_a : key a % B ^ p < B ^ p := Nat.mod_lt _ (Nat.pow_pos hB)
    rw [hdecomp a, hdecomp b]
    rcases hab with hlt | ⟨heq, hprev⟩
    · left
      calc
        key a / B ^ p % B * B ^ p + key a % B ^ p
            < key a / B ^ p % B * B ^ p + B ^ p := Nat.add_lt_add_left hmod_lt_a _
        _ = (key a / B ^ p % B + 1) * B ^ p := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ key b / B ^ p % B * B ^ p := Nat.mul_le_mul_right _ hlt
        _ ≤ key b / B ^ p % B * B ^ p + key b % B ^ p := Nat.le_add_right _ _
    · rw [heq]
      rcases hprev with hlt' | ⟨heq', hr⟩
      · exact Or.inl (Nat.add_lt_add_left hlt' _)
      · exact Or.inr ⟨congrArg _ heq', hr⟩

/-- `radixSortIndices B c n key` is a permutation of `List.range n` for `B ≥ 1`. -/
theorem radixSortIndices_perm {B : ℕ} (hB : 0 < B) (c n : ℕ) (key : ℕ → ℕ) :
    (radixSortIndices B c n key).Perm (List.range n) :=
  radixSortLoop_perm hB key c (List.range n)

/-- When all keys on `[0, n)` are `< B ^ c`, `radixSortIndices B c n key` sorts `0, …, n - 1`
in nondecreasing key order (breaking ties by ascending index). -/
theorem radixSortIndices_pairwise {B c n : ℕ} (hB : 0 < B) {key : ℕ → ℕ}
    (hkey : ∀ i < n, key i < B ^ c) :
    (radixSortIndices B c n key).Pairwise
      (fun i j => key i < key j ∨ (key i = key j ∧ i < j)) := by
  have hrange : (List.range n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]; exact hij
  have hpw := radixSortLoop_pairwise hB key c hrange
  have hmem_lt : ∀ i ∈ radixSortIndices B c n key, key i < B ^ c := fun i hi =>
    hkey i (List.mem_range.mp ((radixSortIndices_perm hB c n key).mem_iff.mp hi))
  unfold radixSortIndices at hmem_lt ⊢
  rw [List.pairwise_iff_getElem] at hpw ⊢
  intro i j hi hj hij
  have ha := hmem_lt _ (List.getElem_mem hi)
  have hb := hmem_lt _ (List.getElem_mem hj)
  have h := hpw i j hi hj hij
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-! ## Dense Order-Preserving Alphabet Reduction -/

/-- Assign 1-based dense ranks to a sorted index list `sortedIdx` by scanning left-to-right and
incrementing the rank whenever `T.getD idx 0` changes. Returns an `Array ℕ` of length `T.length`. -/
def assignRanks (T : List ℕ) (sortedIdx : List ℕ) : Array ℕ :=
  match sortedIdx with
  | [] => Array.replicate T.length 0
  | i₀ :: rest => go rest (T.getD i₀ 0) 1 ((Array.replicate T.length 0).set! i₀ 1)
where
  /-- Linear rank-assignment pass over sorted positions. -/
  go : List ℕ → ℕ → ℕ → Array ℕ → Array ℕ
    | [], _, _, arr => arr
    | i :: rest, prevKey, curRank, arr =>
      let k := T.getD i 0
      let r := if k = prevKey then curRank else curRank + 1
      go rest k r (arr.set! i r)

/-- Order-preserving `c`-pass base-`(n + 1)` dense alphabet reduction of `T : List ℕ` into
`{1, …, |T|}`. -/
def reduceAlphabet (c : ℕ) (T : List ℕ) : List ℕ :=
  let n := T.length
  let sortedIdx := radixSortIndices (n + 1) c n (fun i => T.getD i 0)
  (assignRanks T sortedIdx).toList

private theorem size_assignRanks_go (T : List ℕ) (l : List ℕ) (pk cr : ℕ) (arr : Array ℕ) :
    (assignRanks.go T l pk cr arr).size = arr.size := by
  induction l generalizing pk cr arr with
  | nil => rfl
  | cons i rest ih =>
    unfold assignRanks.go
    rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

private theorem assignRanks_go_getElem?_of_not_mem (T : List ℕ) (l : List ℕ) (pk cr : ℕ)
    (arr : Array ℕ) {x : ℕ} (hx : x ∉ l) :
    (assignRanks.go T l pk cr arr)[x]? = arr[x]? := by
  induction l generalizing pk cr arr with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mem_cons, not_or] at hx
    unfold assignRanks.go
    rw [ih _ _ _ hx.2, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp only [Ne.symm hx.1, ↓reduceIte]

/-- Key invariant of `assignRanks.go`: on a nodup sorted list `l` whose first key is `≥ pk`,
every entry `i ∈ l` receives a rank `r` with `cr ≤ r ≤ cr + l.length`, and ranks strictly
preserve key order among `l` and relative to `pk`/`cr`. -/
private theorem assignRanks_go_spec (T : List ℕ) (l : List ℕ) (pk cr : ℕ) (arr : Array ℕ)
    (hsize : arr.size = T.length)
    (hnod : l.Nodup)
    (hlt_len : ∀ x ∈ l, x < T.length)
    (hge_pk : ∀ x ∈ l, pk ≤ T.getD x 0)
    (hsort : l.Pairwise (fun a b => T.getD a 0 ≤ T.getD b 0)) :
    let out := assignRanks.go T l pk cr arr
    (∀ x ∈ l, ∃ r, out[x]? = some r ∧ cr ≤ r ∧ r ≤ cr + l.length ∧
      (pk = T.getD x 0 → r = cr) ∧ (pk < T.getD x 0 → cr < r)) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
      ∀ ri rj, out[l[i]]? = some ri → out[l[j]]? = some rj →
        (T.getD l[i] 0 = T.getD l[j] 0 → ri = rj) ∧
        (T.getD l[i] 0 < T.getD l[j] 0 → ri < rj)) := by
  induction l generalizing pk cr arr with
  | nil =>
    refine ⟨fun _ h => absurd h (List.not_mem_nil), fun _ _ _ hj => by simp at hj⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnod
    rw [List.pairwise_cons] at hsort
    have ha_lt : a < T.length := hlt_len a List.mem_cons_self
    have ha_pk : pk ≤ T.getD a 0 := hge_pk a List.mem_cons_self
    let ka := T.getD a 0
    let ra := if ka = pk then cr else cr + 1
    let arr' := arr.set! a ra
    have hsize' : arr'.size = T.length := by
      simp only [arr', Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsize]
    obtain ⟨hmem_rest, hord_rest⟩ := ih ka ra arr' hsize' hnod.2
      (fun x hx => hlt_len x (List.mem_cons_of_mem a hx)) hsort.1 hsort.2
    have ha_val : (assignRanks.go T (a :: rest) pk cr arr)[a]? = some ra := by
      unfold assignRanks.go
      rw [assignRanks_go_getElem?_of_not_mem _ _ _ _ _ hnod.1]
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt (hsize ▸ ha_lt)]
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_r
      · refine ⟨ra, ha_val, ?_, ?_, ?_, ?_⟩
        · dsimp only [ra]; split_ifs <;> omega
        · dsimp only [ra]; simp only [List.length_cons]; split_ifs <;> omega
        · intro heq; dsimp only [ra, ka]; simp only [heq.symm, ↓reduceIte]
        · intro hlt; dsimp only [ra, ka]; have hne : T.getD x 0 ≠ pk := by omega
          simp only [hne, ↓reduceIte]; omega
      · obtain ⟨rx, hrx, hge_ra, hle_ra, heq_ka, hlt_ka⟩ := hmem_rest x hx_r
        have hra_ge : cr ≤ ra := by dsimp only [ra]; split_ifs <;> omega
        have hra_le : ra ≤ cr + 1 := by dsimp only [ra]; split_ifs <;> omega
        refine ⟨rx, hrx, by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro hpk_x
          have hka_eq : ka = pk := by
            have := hsort.1 x hx_r; dsimp only [ka]; omega
          have hra_eq : ra = cr := by dsimp only [ra]; simp [hka_eq]
          rw [heq_ka (by omega), hra_eq]
        · intro hpk_x
          by_cases hka_eq : ka = pk
          · have hlt' : ka < T.getD x 0 := by omega
            have := hlt_ka hlt'; omega
          · have hra_gt : cr < ra := by dsimp only [ra]; simp [hka_eq]
            omega
    · intro i j hi hj hij ri rj hri hrj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero] at hri
          simp only [List.getElem_cons_succ] at hrj
          have hri_eq : ri = ra := Option.some.inj (hri.symm.trans ha_val)
          subst hri_eq
          have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
          obtain ⟨rx, hrx, _, _, heq_ka, hlt_ka⟩ := hmem_rest rest[j'] (List.getElem_mem hj')
          have hrj_eq : rj = rx := Option.some.inj (hrj.symm.trans hrx)
          subst hrj_eq
          exact ⟨fun h => (heq_ka h).symm, fun h => hlt_ka h⟩
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ] at hri hrj
          exact hord_rest i' j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hj; omega) (by omega) ri rj hri hrj

/-- Length preservation: `(reduceAlphabet c T).length = T.length`. -/
theorem length_reduceAlphabet (c : ℕ) (T : List ℕ) : (reduceAlphabet c T).length = T.length := by
  dsimp only [reduceAlphabet, assignRanks]
  cases radixSortIndices (T.length + 1) c T.length (fun i => T.getD i 0) with
  | nil => simp
  | cons i₀ rest =>
    rw [Array.length_toList, size_assignRanks_go, Array.set!_eq_setIfInBounds,
      Array.size_setIfInBounds, Array.size_replicate]

/-- Exact characterization of `reduceAlphabet c T`: whenever every character of `T` lies in
`[0, (|T| + 1)^c)`, every entry of `reduceAlphabet c T` lies in `[1, |T|]`, and `reduceAlphabet c T`
strictly preserves `<` and `=` between all positions of `T`. -/
theorem reduceAlphabet_spec {c : ℕ} {T : List ℕ}
    (hbound : ∀ x ∈ T, x < (T.length + 1) ^ c) :
    (∀ i (hi : i < T.length),
      1 ≤ (reduceAlphabet c T)[i]'(by rw [length_reduceAlphabet]; exact hi) ∧
      (reduceAlphabet c T)[i]'(by rw [length_reduceAlphabet]; exact hi) ≤ T.length) ∧
    (∀ i j (hi : i < T.length) (hj : j < T.length),
      ((reduceAlphabet c T)[i]'(by rw [length_reduceAlphabet]; exact hi) <
       (reduceAlphabet c T)[j]'(by rw [length_reduceAlphabet]; exact hj) ↔ T[i] < T[j]) ∧
      ((reduceAlphabet c T)[i]'(by rw [length_reduceAlphabet]; exact hi) =
       (reduceAlphabet c T)[j]'(by rw [length_reduceAlphabet]; exact hj) ↔ T[i] = T[j])) := by
  let n := T.length
  let key : ℕ → ℕ := fun i => T.getD i 0
  have hkey : ∀ i < n, key i < (n + 1) ^ c := fun i hi => by
    have hget : key i = T[i] := by
      simp [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget]
    exact hbound T[i] (List.getElem_mem hi)
  let sortedIdx := radixSortIndices (n + 1) c n key
  have hperm : sortedIdx.Perm (List.range n) := radixSortIndices_perm (Nat.succ_pos n) c n key
  have hnod : sortedIdx.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlen_s : sortedIdx.length = n := by rw [hperm.length_eq, List.length_range]
  have hpw : sortedIdx.Pairwise (fun a b => key a ≤ key b) :=
    (radixSortIndices_pairwise (Nat.succ_pos n) hkey).imp fun h => by
      rcases h with hlt | ⟨heq, _⟩ <;> omega
  have hmem_idx : ∀ x, x ∈ sortedIdx ↔ x < n := fun x => by
    rw [hperm.mem_iff, List.mem_range]
  have hget_key : ∀ i (hi : i < n), key i = T[i] := fun i hi => by
    simp [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  -- Extract bounds and order on `assignRanks T sortedIdx`
  have hout_spec :
      let out := assignRanks T sortedIdx
      out.size = n ∧
      (∀ i < n, ∃ r, out[i]? = some r ∧ 1 ≤ r ∧ r ≤ n) ∧
      (∀ i j (hi : i < n) (hj : j < n),
        ∀ ri rj, out[i]? = some ri → out[j]? = some rj →
          (T[i] = T[j] → ri = rj) ∧ (T[i] < T[j] → ri < rj)) := by
    cases hs : sortedIdx with
    | nil =>
      have hn0 : n = 0 := by rw [← hlen_s, hs]; rfl
      refine ⟨by simp [assignRanks, n], fun i hi => by omega, fun i _ hi => by omega⟩
    | cons i₀ rest =>
      rw [hs] at hnod hlen_s hpw hmem_idx
      rw [List.nodup_cons] at hnod
      rw [List.pairwise_cons] at hpw
      have hi₀_lt : i₀ < n := (hmem_idx i₀).mp List.mem_cons_self
      let arr₀ := (Array.replicate n 0).set! i₀ 1
      have hsize₀ : arr₀.size = n := by
        simp [arr₀, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      obtain ⟨hrest_mem, hrest_ord⟩ := assignRanks_go_spec T rest (key i₀) 1 arr₀ hsize₀
        hnod.2 (fun x hx => (hmem_idx x).mp (List.mem_cons_of_mem i₀ hx)) hpw.1 hpw.2
      have hout_eq : assignRanks T (i₀ :: rest) = assignRanks.go T rest (key i₀) 1 arr₀ := rfl
      have hout_size : (assignRanks T (i₀ :: rest)).size = n := by
        rw [hout_eq, size_assignRanks_go, hsize₀]
      have hi₀_val : (assignRanks T (i₀ :: rest))[i₀]? = some 1 := by
        rw [hout_eq, assignRanks_go_getElem?_of_not_mem _ _ _ _ _ hnod.1]
        dsimp only [arr₀]
        rw [Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_self_of_lt (by rw [Array.size_replicate]; exact hi₀_lt)]
      have hpos_val : ∀ x, x < n →
          ∃ r, (assignRanks T (i₀ :: rest))[x]? = some r ∧ 1 ≤ r ∧ r ≤ n := by
        intro x hx
        rcases List.mem_cons.mp ((hmem_idx x).mpr hx) with rfl | hx_r
        · exact ⟨1, hi₀_val, le_rfl, by omega⟩
        · obtain ⟨r, hr, h1, h2, _, _⟩ := hrest_mem x hx_r
          exact ⟨r, hr, h1, by simp only [List.length_cons] at hlen_s; omega⟩
      have hord_pos : ∀ p q (hp : p < (i₀ :: rest).length) (hq : q < (i₀ :: rest).length),
          p < q → ∀ rp rq, (assignRanks T (i₀ :: rest))[(i₀ :: rest)[p]]? = some rp →
            (assignRanks T (i₀ :: rest))[(i₀ :: rest)[q]]? = some rq →
            (key (i₀ :: rest)[p] = key (i₀ :: rest)[q] → rp = rq) ∧
            (key (i₀ :: rest)[p] < key (i₀ :: rest)[q] → rp < rq) := by
        intro p q hp hq hpq rp rq hrp hrq
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            simp only [List.getElem_cons_zero] at hrp ⊢
            simp only [List.getElem_cons_succ] at hrq ⊢
            have hrp1 : rp = 1 := Option.some.inj (hrp.symm.trans hi₀_val)
            subst hrp1
            have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
            obtain ⟨rx, hrx, _, _, heq_k, hlt_k⟩ := hrest_mem rest[q'] (List.getElem_mem hq')
            have hrq_eq : rq = rx := Option.some.inj (hrq.symm.trans hrx)
            subst hrq_eq
            exact ⟨fun h => (heq_k h).symm, fun h => hlt_k h⟩
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            simp only [List.getElem_cons_succ] at hrp hrq ⊢
            exact hrest_ord p' q' (by simp only [List.length_cons] at hp; omega)
              (by simp only [List.length_cons] at hq; omega) (by omega) rp rq hrp hrq
      refine ⟨hout_size, hpos_val, fun i j hi hj ri rj hri hrj => ?_⟩
      obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem ((hmem_idx i).mpr hi)
      obtain ⟨q, hq, hqj⟩ := List.getElem_of_mem ((hmem_idx j).mpr hj)
      have hpw_ij : ∀ a b (ha : a < (i₀ :: rest).length) (hb : b < (i₀ :: rest).length),
          a < b → key (i₀ :: rest)[a] ≤ key (i₀ :: rest)[b] := by
        have hpw_all : (i₀ :: rest).Pairwise (fun a b => key a ≤ key b) :=
          List.pairwise_cons.mpr hpw
        exact List.pairwise_iff_getElem.mp hpw_all
      rw [← hget_key i hi, ← hget_key j hj]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have h := hord_pos p q hp hq hpq ri rj (hpi.symm ▸ hri) (hqj.symm ▸ hrj)
        rwa [hpi, hqj] at h
      · have hij_eq : i = j := hpi.symm.trans hqj
        subst hij_eq
        have hrr : ri = rj := Option.some.inj (hri.symm.trans hrj)
        exact ⟨fun _ => hrr, fun h => absurd h (lt_irrefl _)⟩
      · have hle := hpw_ij q p hq hp hqp
        rw [hpi, hqj] at hle
        obtain ⟨heq_qp, _⟩ := hord_pos q p hq hp hqp rj ri (hqj.symm ▸ hrj) (hpi.symm ▸ hri)
        rw [hpi, hqj] at heq_qp
        exact ⟨fun h => (heq_qp h.symm).symm, fun h => absurd h (not_lt.mpr hle)⟩
  obtain ⟨hsize_o, hbounds_o, hord_o⟩ := hout_spec
  have hget_red : ∀ i (hi : i < n),
      (assignRanks T sortedIdx)[i]? =
        some ((reduceAlphabet c T)[i]'(by rw [length_reduceAlphabet]; exact hi)) := by
    intro i hi
    have hlt_a : i < (assignRanks T sortedIdx).size := hsize_o ▸ hi
    rw [Array.getElem?_eq_getElem hlt_a]
    rfl
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · obtain ⟨r, hr, h1, h2⟩ := hbounds_o i hi
    have heq := Option.some.inj ((hget_red i hi).symm.trans hr)
    rw [heq]; exact ⟨h1, h2⟩
  · obtain ⟨heq_ij, hlt_ij⟩ := hord_o i j hi hj _ _ (hget_red i hi) (hget_red j hj)
    obtain ⟨heq_ji, hlt_ji⟩ := hord_o j i hj hi _ _ (hget_red j hj) (hget_red i hi)
    constructor
    · constructor
      · intro hlt
        rcases lt_trichotomy T[i] T[j] with h | h | h
        · exact h
        · exact absurd (heq_ij h) (ne_of_lt hlt)
        · exact absurd (hlt_ji h) (lt_asymm hlt)
      · exact hlt_ij
    · constructor
      · intro heq
        rcases lt_trichotomy T[i] T[j] with h | h | h
        · exact absurd heq (ne_of_lt (hlt_ij h))
        · exact h
        · exact absurd heq.symm (ne_of_lt (hlt_ji h))
      · exact heq_ij

/-- Order-preserving character maps preserve suffix lexicographic order. -/
theorem drop_lt_iff_of_orderIso {A B : List ℕ} (hlen : A.length = B.length)
    (hiso : ∀ i j (hi : i < A.length) (hj : j < A.length),
      (A[i] < A[j] ↔ B[i] < B[j]) ∧ (A[i] = A[j] ↔ B[i] = B[j]))
    {i j : ℕ} : A.drop i < A.drop j ↔ B.drop i < B.drop j := by
  have hgo : ∀ k, ∀ i j, A.length - i + (A.length - j) ≤ k →
      (A.drop i < A.drop j ↔ B.drop i < B.drop j) := by
    intro k
    induction k with
    | zero =>
      intro i j hle
      have hi : A.length ≤ i := by omega
      have hj : A.length ≤ j := by omega
      simp [List.drop_of_length_le hi, List.drop_of_length_le hj,
        List.drop_of_length_le (hlen ▸ hi), List.drop_of_length_le (hlen ▸ hj)]
    | succ k ih =>
      intro i j hle
      by_cases hi : i < A.length
      · by_cases hj : j < A.length
        · have hiB : i < B.length := hlen ▸ hi
          have hjB : j < B.length := hlen ▸ hj
          rw [List.drop_eq_getElem_cons (l := A) (i := i) hi,
            List.drop_eq_getElem_cons (l := A) (i := j) hj,
            List.drop_eq_getElem_cons (l := B) (i := i) hiB,
            List.drop_eq_getElem_cons (l := B) (i := j) hjB]
          have hcons : ∀ {a b : ℕ} {u v : List ℕ},
              (a :: u < b :: v) ↔ a < b ∨ (a = b ∧ u < v) := by
            intro a b u v
            constructor
            · intro h; cases h with
              | rel hlt => exact Or.inl hlt
              | cons htail => exact Or.inr ⟨rfl, htail⟩
            · rintro (hlt | ⟨rfl, htail⟩)
              · exact List.Lex.rel hlt
              · exact List.Lex.cons htail
          rw [hcons, hcons, (hiso i j hi hj).1, (hiso i j hi hj).2,
            ih (i + 1) (j + 1) (by omega)]
        · have hjA : A.length ≤ j := not_lt.mp hj
          have hjB : B.length ≤ j := hlen ▸ hjA
          rw [List.drop_eq_getElem_cons (l := A) (i := i) hi,
            List.drop_of_length_le (l := A) (i := j) hjA,
            List.drop_eq_getElem_cons (l := B) (i := i) (hlen ▸ hi),
            List.drop_of_length_le (l := B) (i := j) hjB]
          simp
      · have hiA : A.length ≤ i := not_lt.mp hi
        have hiB : B.length ≤ i := hlen ▸ hiA
        by_cases hj : j < A.length
        · rw [List.drop_of_length_le (l := A) (i := i) hiA,
            List.drop_eq_getElem_cons (l := A) (i := j) hj,
            List.drop_of_length_le (l := B) (i := i) hiB,
            List.drop_eq_getElem_cons (l := B) (i := j) (hlen ▸ hj)]
          exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
        · have hjA : A.length ≤ j := not_lt.mp hj
          have hjB : B.length ≤ j := hlen ▸ hjA
          rw [List.drop_of_length_le (l := A) (i := i) hiA,
            List.drop_of_length_le (l := A) (i := j) hjA,
            List.drop_of_length_le (l := B) (i := i) hiB,
            List.drop_of_length_le (l := B) (i := j) hjB]
  exact hgo (A.length - i + (A.length - j)) i j le_rfl

/-- Suffix array invariance under `reduceAlphabet`: `sa` is the suffix array of `T` iff it is the
suffix array of `reduceAlphabet c T` (when all characters of `T` are `< (|T| + 1)^c`). -/
theorem isSuffixArray_reduceAlphabet_iff {c : ℕ} {T sa : List ℕ}
    (hbound : ∀ x ∈ T, x < (T.length + 1) ^ c) :
    Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray (reduceAlphabet c T) sa ↔
      Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray T sa := by
  have hlen := length_reduceAlphabet c T
  have hiso := (reduceAlphabet_spec hbound).2
  have hiso' : ∀ i j (hi : i < (reduceAlphabet c T).length) (hj : j < (reduceAlphabet c T).length),
      ((reduceAlphabet c T)[i] < (reduceAlphabet c T)[j] ↔ T[i]'(hlen ▸ hi) < T[j]'(hlen ▸ hj)) ∧
      ((reduceAlphabet c T)[i] = (reduceAlphabet c T)[j] ↔ T[i]'(hlen ▸ hi) = T[j]'(hlen ▸ hj)) :=
    fun i j hi hj => hiso i j (hlen ▸ hi) (hlen ▸ hj)
  simp only [Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff, hlen]
  constructor <;> rintro ⟨hperm, hpw⟩ <;> refine ⟨hperm, hpw.imp fun h => ?_⟩
  · exact (drop_lt_iff_of_orderIso hlen hiso').mp h
  · exact (drop_lt_iff_of_orderIso hlen hiso').mpr h

/-- LCP length invariance under order-preserving character maps. -/
theorem lcpLen_eq_of_orderIso {A B : List ℕ} (hlen : A.length = B.length)
    (heq_iso : ∀ i j (hi : i < A.length) (hj : j < A.length), A[i] = A[j] ↔ B[i] = B[j])
    (i j : ℕ) : List.lcpLen (A.drop i) (A.drop j) = List.lcpLen (B.drop i) (B.drop j) := by
  have hgo : ∀ k, ∀ i j, A.length - i + (A.length - j) ≤ k →
      List.lcpLen (A.drop i) (A.drop j) = List.lcpLen (B.drop i) (B.drop j) := by
    intro k
    induction k with
    | zero =>
      intro i j hle
      have hi : A.length ≤ i := by omega
      have hj : A.length ≤ j := by omega
      simp [List.drop_of_length_le hi, List.drop_of_length_le hj,
        List.drop_of_length_le (hlen ▸ hi), List.drop_of_length_le (hlen ▸ hj)]
    | succ k ih =>
      intro i j hle
      by_cases hi : i < A.length
      · by_cases hj : j < A.length
        · rw [List.drop_eq_getElem_cons (l := A) (i := i) hi,
            List.drop_eq_getElem_cons (l := A) (i := j) hj,
            List.drop_eq_getElem_cons (l := B) (i := i) (hlen ▸ hi),
            List.drop_eq_getElem_cons (l := B) (i := j) (hlen ▸ hj),
            List.lcpLen_cons_cons, List.lcpLen_cons_cons]
          by_cases hA : A[i] = A[j]
          · have hB := (heq_iso i j hi hj).mp hA
            simp only [hA, hB, ↓reduceIte, ih (i + 1) (j + 1) (by omega)]
          · have hB : B[i]'(hlen ▸ hi) ≠ B[j]'(hlen ▸ hj) := fun h => hA ((heq_iso i j hi hj).mpr h)
            simp only [hA, hB, ↓reduceIte]
        · have hjA : A.length ≤ j := not_lt.mp hj
          rw [List.drop_eq_getElem_cons (l := A) (i := i) hi,
            List.drop_of_length_le (l := A) (i := j) hjA,
            List.drop_eq_getElem_cons (l := B) (i := i) (hlen ▸ hi),
            List.drop_of_length_le (l := B) (i := j) (hlen ▸ hjA),
            List.lcpLen_nil_right, List.lcpLen_nil_right]
      · have hiA : A.length ≤ i := not_lt.mp hi
        rw [List.drop_of_length_le (l := A) (i := i) hiA,
          List.drop_of_length_le (l := B) (i := i) (hlen ▸ hiA),
          List.lcpLen_nil_left, List.lcpLen_nil_left]
  exact hgo (A.length - i + (A.length - j)) i j le_rfl

/-- LCP array invariance under `reduceAlphabet`. -/
theorem lcpArray_reduceAlphabet {c : ℕ} {T sa : List ℕ}
    (hbound : ∀ x ∈ T, x < (T.length + 1) ^ c) :
    Cslib.Algorithms.Lean.SuffixArray.lcpArray (reduceAlphabet c T) sa =
      Cslib.Algorithms.Lean.SuffixArray.lcpArray T sa := by
  have hlen := length_reduceAlphabet c T
  have hiso := (reduceAlphabet_spec hbound).2
  apply List.ext_getElem (by simp)
  intro r hr1 hr2
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [Cslib.Algorithms.Lean.SuffixArray.getElem_lcpArray_zero _ _ hr1,
      Cslib.Algorithms.Lean.SuffixArray.getElem_lcpArray_zero _ _ hr2]
  · rw [Cslib.Algorithms.Lean.SuffixArray.getElem_lcpArray_of_pos _ _ hr1 hr0,
      Cslib.Algorithms.Lean.SuffixArray.getElem_lcpArray_of_pos _ _ hr2 hr0]
    exact lcpLen_eq_of_orderIso hlen (fun i j hi hj => (hiso i j (hlen ▸ hi) (hlen ▸ hj)).2) _ _

end Papers.arxiv_2307_01967
