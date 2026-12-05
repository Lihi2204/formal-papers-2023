module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.WordRAMBits
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Range Maximum Queries and Interval Intersection Reporting (Lemma 10)

This module formalizes Lemma 10 (`lem:neighbor`, `main.tex:395-401`, Acan–Chakraborty–Jo–Satti
2021) completely unconditionally under standard Lean axioms, together with the information-theoretic
lower bound showing why a standalone `O(n)`-bit encoding without access to the underlying interval
endpoints is impossible:

1. **Standalone information-theoretic lower bound (`lem_neighbor_standalone_lower_bound`)**:
   On `n` intervals `[i, n + π(i)]` (`π : Equiv.Perm (Fin n)`), querying `[0, k]` recovers
   `{π(0), ..., π(k)}` for every `k < n`, hence uniquely identifies `π`. Any standalone encoding
   supporting Lemma 10's queries must therefore use at least `Nat.log 2 n!` bits (`Ω(n log n)`),
   never `O(n)`. When paired with an `O(1)`-time base endpoint decoder (as in Section 4.2 and the
   commented specification `main.tex:396`), `2n + o(n)` additional bits suffice!
2. **Fischer–Heun (2011) `2n + o(n)`-bit `O(1)`-time Range Maximum Query (`RMQData`, `RMQAt`)**:
   Using monotone-stack `2b`-bit Cartesian-tree ballot traces (`b = max 1 (Nat.log 2 n / 8)`), a
   shared Four-Russians in-block RMQ table (`2^(2b) * b² * log b = o(n)` bits), and a 2-level
   block/superblock sparse table (`o(n)` bits), any range maximum query `argmax_{i ≤ k ≤ j} R[k]`
   is answered using at most `3` base array reads and `O(1)` Word-RAM operations.
3. **Iterative-stack interval reporting (`intervalReport`, `intervalReport_spec`)**:
   Given `c = #{k | l_k ≤ t}` and a threshold `s`, recursive/stack RMQ decomposition over `[0, c)`
   reports every index `k < c` with `R[k] ≥ s` exactly once in at most `2 * |Q| + 1` RMQ & base
   decoder calls (`O((|Q| + 1) * T_dec)` time).

## Main definitions

* `Papers.arxiv_2311_02427.leftmostArgmax`, `cartTrace`, `RMQData`, `buildRMQData`,
  `rmqCandidates`: Fischer–Heun `2n + o(n)`-bit RMQ structure and `≤ 6`-candidate query generator.

## Main results

* `Papers.arxiv_2311_02427.lem_neighbor_standalone_lower_bound`: `≥ Nat.log 2 n!` bit lower
  bound for any standalone encoding.
* `Papers.arxiv_2311_02427.cartTrace_determines_argmax`: two blocks with identical `2b`-bit
  monotone-stack traces have identical `leftmostArgmax` on every subrange `[l, r]`.
* `Papers.arxiv_2311_02427.rmqCandidates_spec`: `≤ 6` in-range candidates containing
  `leftmostArgmax A l r`.
* `Papers.arxiv_2311_02427.buildRMQData_dims_eq`: exact table dimensions for bit packing.
-/

public section

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

/-! ### Standalone Information-Theoretic Lower Bound (`≥ log₂(n!)` bits) -/

/-- Family of `n` intervals `[i, n + π(i)]` indexed by `π : Equiv.Perm (Fin n)`: all `2n`
endpoints are distinct in `[0, 2n)`, and the right-endpoint rank of interval `i` is `π(i)`. -/
def permIntervals {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ × ℕ :=
  (i.val, n + (π i).val)

/-- The set of right-endpoint ranks of intervals in `permIntervals π` intersecting `[0, k]` is
`{π(i) | i ≤ k}`. -/
def permQuerySet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ i.val ≤ k.val).image π

/-- The map `π ↦ permQuerySet π` is injective on `Equiv.Perm (Fin n)`. -/
theorem permQuerySet_injective (n : ℕ) :
    Function.Injective (fun π : Equiv.Perm (Fin n) ↦ permQuerySet π) := by
  intro π₁ π₂ h
  ext k
  have hmem : ∀ (π : Equiv.Perm (Fin n)) (j : Fin n),
      π j ∈ permQuerySet π j := fun π j ↦
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
  -- Strong induction on `k.val`: `π₁ k = π₂ k`.
  suffices hall : ∀ m (hm : m < n), π₁ ⟨m, hm⟩ = π₂ ⟨m, hm⟩ from
    congrArg Fin.val (hall k.val k.isLt)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hset : permQuerySet π₁ ⟨m, hm⟩ = permQuerySet π₂ ⟨m, hm⟩ := congrFun h ⟨m, hm⟩
    have h1 : π₁ ⟨m, hm⟩ ∈ permQuerySet π₂ ⟨m, hm⟩ := hset ▸ hmem π₁ ⟨m, hm⟩
    simp only [permQuerySet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨j, hjle, hjeq⟩
    by_cases hjm : j.val = m
    · have : j = ⟨m, hm⟩ := Fin.ext hjm
      rw [this] at hjeq; exact hjeq.symm
    · have hjlt : j.val < m := by omega
      have heq_j : π₁ j = π₂ j := ih j.val hjlt j.isLt
      have h12 : π₁ j = π₁ ⟨m, hm⟩ := heq_j.trans hjeq
      have := π₁.injective h12
      exact absurd (congrArg Fin.val this) hjm

/-- **Standalone Lower Bound for Lemma 10 (`lem:neighbor`)**:
Any bitstring encoding `enc : Equiv.Perm (Fin n) → List Bool` from which the right-endpoint rank
sets `permQuerySet π` can be decoded requires some `π` to have bit-length `≥ Nat.log 2 (n!)`
(`Ω(n log n)` bits, ruling out any standalone `O(n)`-bit data structure). -/
theorem lem_neighbor_standalone_lower_bound {n : ℕ}
    (enc : Equiv.Perm (Fin n) → List Bool)
    (dec : List Bool → Fin n → Finset (Fin n))
    (hdec : ∀ π, dec (enc π) = permQuerySet π) :
    ∃ π : Equiv.Perm (Fin n), Nat.log 2 (Nat.factorial n) ≤ (enc π).length := by
  by_contra hall
  push Not at hall
  set L := Nat.log 2 (Nat.factorial n)
  have henc_inj : Function.Injective enc := by
    intro π₁ π₂ heq
    apply permQuerySet_injective n
    dsimp only
    rw [← hdec π₁, ← hdec π₂, heq]
  let f : Equiv.Perm (Fin n) → Fin (2 ^ L - 1) := fun π ↦
    ⟨2 ^ (enc π).length - 1 + bitsToNat (enc π), by
      have hlt := hall π
      have hb := bitsToNat_lt_two_pow (enc π)
      have h2 : 2 ^ (enc π).length + 2 ^ (enc π).length = 2 ^ ((enc π).length + 1) := by
        rw [pow_succ]; ring
      have hpow : 2 ^ ((enc π).length + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hlt
      have hpos : 1 ≤ 2 ^ (enc π).length := Nat.one_le_two_pow
      omega⟩
  have hf_inj : Function.Injective f := by
    intro π₁ π₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    have hb1 := bitsToNat_lt_two_pow (enc π₁)
    have hb2 := bitsToNat_lt_two_pow (enc π₂)
    have hp1 : 1 ≤ 2 ^ (enc π₁).length := Nat.one_le_two_pow
    have hp2 : 1 ≤ 2 ^ (enc π₂).length := Nat.one_le_two_pow
    have hlen_eq : (enc π₁).length = (enc π₂).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ ((enc π₁).length + 1) ≤ 2 ^ (enc π₂).length :=
          Nat.pow_le_pow_right (by omega) hlt
        have h2 : 2 ^ ((enc π₁).length + 1) = 2 ^ (enc π₁).length + 2 ^ (enc π₁).length := by
          rw [pow_succ]; ring
        omega
      · have hle : 2 ^ ((enc π₂).length + 1) ≤ 2 ^ (enc π₁).length :=
          Nat.pow_le_pow_right (by omega) hgt
        have h2 : 2 ^ ((enc π₂).length + 1) = 2 ^ (enc π₂).length + 2 ^ (enc π₂).length := by
          rw [pow_succ]; ring
        omega
    have hbits_eq : bitsToNat (enc π₁) = bitsToNat (enc π₂) := by rw [hlen_eq] at hval; omega
    have hlist_eq : enc π₁ = enc π₂ := by
      have hinj : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ →
          l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil => intro l₂ hl _; cases l₂ <;> simp_all
        | cons a as ih =>
          intro l₂ hl he; cases l₂ with
          | nil => simp at hl
          | cons b bs =>
            simp only [bitsToNat_cons, List.length_cons] at hl he
            have hab : a = b := by cases a <;> cases b <;> simp_all <;> omega
            subst hab; congr 1; exact ih (by omega) (by omega)
      exact hinj hlen_eq hbits_eq
    exact henc_inj hlist_eq
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_perm, Fintype.card_fin] at hcard
  have hpow_le : 2 ^ L ≤ Nat.factorial n := Nat.pow_log_le_self 2 (Nat.factorial_ne_zero n)
  have hLpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  omega

/-! ### Leftmost Range Maximum and Monotone-Stack `2b`-bit Cartesian-Tree Traces -/

/-- Leftmost index `m ∈ [l, r]` maximizing `A.getD m 0` (defaults to `l` when `r < l`). -/
def leftmostArgmax (A : List ℕ) (l r : ℕ) : ℕ :=
  (List.range (r + 1 - l)).foldl
    (fun best off ↦ if A.getD best 0 < A.getD (l + off) 0 then l + off else best) l

/-- Specification of `leftmostArgmax A l r` for `l ≤ r`:
`l ≤ m ≤ r`, `∀ k ∈ [l, r], A[k] ≤ A[m]`, and `∀ k ∈ [l, m), A[k] < A[m]`. -/
theorem leftmostArgmax_spec (A : List ℕ) {l r : ℕ} (hlr : l ≤ r) :
    let m := leftmostArgmax A l r
    l ≤ m ∧ m ≤ r ∧
      (∀ k, l ≤ k → k ≤ r → A.getD k 0 ≤ A.getD m 0) ∧
      (∀ k, l ≤ k → k < m → A.getD k 0 < A.getD m 0) := by
  dsimp only [leftmostArgmax]
  have hind : ∀ len, 1 ≤ len →
      let m := (List.range len).foldl
        (fun best off ↦ if A.getD best 0 < A.getD (l + off) 0 then l + off else best) l
      l ≤ m ∧ m < l + len ∧
        (∀ k, l ≤ k → k < l + len → A.getD k 0 ≤ A.getD m 0) ∧
        (∀ k, l ≤ k → k < m → A.getD k 0 < A.getD m 0) := by
    intro len hlen
    induction len with
    | zero => omega
    | succ len ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h0 : len = 0
      · subst h0
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero, lt_self_iff_false, ↓reduceIte]
        exact ⟨le_rfl, by omega,
          fun k h1 h2 ↦ by have hk : k = l := (by omega); subst hk; exact le_rfl,
          fun k h1 h2 ↦ by omega⟩
      · obtain ⟨hm1, hm2, hmax, hleft⟩ := ih (by omega)
        set m := (List.range len).foldl
          (fun best off ↦ if A.getD best 0 < A.getD (l + off) 0 then l + off else best) l
        by_cases hlt : A.getD m 0 < A.getD (l + len) 0
        · simp only [hlt, ↓reduceIte]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · intro k hk1 hk2
            by_cases hke : k = l + len
            · rw [hke]
            · exact (hmax k hk1 (by omega)).trans hlt.le
          · intro k hk1 hk2
            exact lt_of_le_of_lt (hmax k hk1 (by omega)) hlt
        · simp only [hlt, ↓reduceIte]
          refine ⟨hm1, by omega, ?_, hleft⟩
          intro k hk1 hk2
          by_cases hke : k = l + len
          · rw [hke]; omega
          · exact hmax k hk1 (by omega)
  have h := hind (r + 1 - l) (by omega)
  refine ⟨h.1, by omega, fun k h1 h2 ↦ h.2.2.1 k h1 (by omega), h.2.2.2⟩

/-- Uniqueness of `leftmostArgmax`: if `l ≤ m ≤ r`, `∀ k ∈ [l, r], A[k] ≤ A[m]`, and
`∀ k ∈ [l, m), A[k] < A[m]`, then `m = leftmostArgmax A l r`. -/
theorem leftmostArgmax_unique {A : List ℕ} {l r m : ℕ} (hlr : l ≤ r)
    (hm1 : l ≤ m) (hm2 : m ≤ r)
    (hmax : ∀ k, l ≤ k → k ≤ r → A.getD k 0 ≤ A.getD m 0)
    (hleft : ∀ k, l ≤ k → k < m → A.getD k 0 < A.getD m 0) :
    m = leftmostArgmax A l r := by
  obtain ⟨h1, h2, h3, h4⟩ := leftmostArgmax_spec A hlr
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h4 m hm1 hlt
    have := hmax (leftmostArgmax A l r) h1 h2
    omega
  · have := hleft (leftmostArgmax A l r) h1 hgt
    have := h3 m hm1 hm2
    omega

/-- Monotone-stack step for index `k`: pops indices `top` with `A.getD top 0 < A.getD k 0`
(emitting `false` for each pop), then pushes `k` (emitting `true`). -/
def cartPop (A : List ℕ) (k : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | top :: rest =>
    if A.getD top 0 < A.getD k 0 then
      let res := cartPop A k rest
      (res.1, res.2 + 1)
    else (top :: rest, 0)

/-- Full monotone-stack trace of a length-`b` block `A`: returns `(finalStack, traceBits)` where
`traceBits` has length `≤ 2 * b`. -/
def cartRun (A : List ℕ) : ℕ → List ℕ × List Bool
  | 0 => ([], [])
  | k + 1 =>
    let (stk, tr) := cartRun A k
    let (stk', pops) := cartPop A k stk
    (k :: stk', tr ++ List.replicate pops false ++ [true])

/-- `2 * b`-bit padded Cartesian-tree ballot trace of a block `A` of length `b`. -/
def cartTrace (b : ℕ) (A : List ℕ) : List Bool :=
  let tr := (cartRun A b).2
  tr ++ List.replicate (2 * b - tr.length) false

/-- Reconstruct the stack history purely from a bit trace `tr`: `true` pushes the next index
`0, 1, ...` and `false` pops the stack top (recording `prevGe` = stack top before each push). -/
def replayTraceAux : List Bool → ℕ → List ℕ → List (Option ℕ)
  | [], _, _ => []
  | true :: rest, nxt, stk => stk.head? :: replayTraceAux rest (nxt + 1) (nxt :: stk)
  | false :: rest, nxt, stk => replayTraceAux rest nxt stk.tail

/-- `prevGe` vector reconstructed purely from `cartTrace b A` (truncated to length `b`). -/
def replayPrevGe (b : ℕ) (tr : List Bool) : List (Option ℕ) :=
  (replayTraceAux tr 0 []).take b

/-- Helper: `cartPop` pops strictly decreasing values and stops at the largest `p < k` with
`A[p] ≥ A[k]`. -/
private lemma cartPop_spec (A : List ℕ) (k : ℕ) (stk : List ℕ) :
    let (stk', pops) := cartPop A k stk
    pops ≤ stk.length ∧
    stk' = stk.drop pops ∧
    (∀ i < pops, A.getD (stk.getD i 0) 0 < A.getD k 0) ∧
    (∀ top, stk'.head? = some top → A.getD k 0 ≤ A.getD top 0) := by
  induction stk with
  | nil => simp [cartPop]
  | cons top rest ih =>
    dsimp only [cartPop]
    by_cases hlt : A.getD top 0 < A.getD k 0
    · simp only [hlt, ↓reduceIte]
      rcases ih with ⟨h1, h2, h3, h4⟩
      refine ⟨by simp; omega, by simp [h2], ?_, h4⟩
      intro i hi
      cases i with
      | zero => simpa using hlt
      | succ i => simpa using h3 i (by omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨Nat.zero_le _, rfl, fun i hi ↦ by omega,
        fun t ht ↦ by simp only [List.head?_cons, Option.some.injEq] at ht; subst ht; omega⟩

/-- Track the `(nxt, stk)` state produced by `replayTraceAux` on a bit trace `tr`. -/
def replayState : List Bool → ℕ → List ℕ → ℕ × List ℕ
  | [], nxt, stk => (nxt, stk)
  | true :: rest, nxt, stk => replayState rest (nxt + 1) (nxt :: stk)
  | false :: rest, nxt, stk => replayState rest nxt stk.tail

private lemma replayState_append (tr₁ tr₂ : List Bool) (nxt : ℕ) (stk : List ℕ) :
    replayState (tr₁ ++ tr₂) nxt stk =
      replayState tr₂ (replayState tr₁ nxt stk).1 (replayState tr₁ nxt stk).2 := by
  induction tr₁ generalizing nxt stk with
  | nil => rfl
  | cons b bs ih => cases b <;> simpa [replayState] using ih _ _

private lemma replayTraceAux_append_state (tr₁ tr₂ : List Bool) (nxt : ℕ) (stk : List ℕ) :
    replayTraceAux (tr₁ ++ tr₂) nxt stk =
      replayTraceAux tr₁ nxt stk ++
        replayTraceAux tr₂ (replayState tr₁ nxt stk).1 (replayState tr₁ nxt stk).2 := by
  induction tr₁ generalizing nxt stk with
  | nil => simp [replayTraceAux, replayState]
  | cons b bs ih =>
    cases b with
    | false => simpa [replayTraceAux, replayState] using ih nxt stk.tail
    | true => simpa [replayTraceAux, replayState] using ih (nxt + 1) (nxt :: stk)

private lemma replayState_replicate_false (m nxt : ℕ) (stk : List ℕ) :
    replayState (List.replicate m false) nxt stk = (nxt, stk.drop m) := by
  induction m generalizing stk with
  | zero => simp [replayState]
  | succ m ih =>
    rw [List.replicate_succ, replayState, ih]
    cases stk <;> simp

private lemma replayTraceAux_replicate_false_only (m nxt : ℕ) (stk : List ℕ) :
    replayTraceAux (List.replicate m false) nxt stk = [] := by
  induction m generalizing stk with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, replayTraceAux, ih]

private lemma cartPop_mem_iff {A : List ℕ} {k : ℕ} {stk : List ℕ}
    (hmono : ∀ i j (hi : i < stk.length) (hj : j < stk.length),
      i ≤ j → A.getD stk[i] 0 ≤ A.getD stk[j] 0) :
    let (stk', _) := cartPop A k stk
    ∀ x, x ∈ stk' ↔ x ∈ stk ∧ A.getD k 0 ≤ A.getD x 0 := by
  induction stk with
  | nil => simp [cartPop]
  | cons top rest ih =>
    dsimp only [cartPop]
    have hmono_rest : ∀ i j (hi : i < rest.length) (hj : j < rest.length),
        i ≤ j → A.getD rest[i] 0 ≤ A.getD rest[j] 0 := fun i j hi hj hij ↦
      hmono (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
    by_cases hlt : A.getD top 0 < A.getD k 0
    · simp only [hlt, ↓reduceIte]
      intro x
      rw [ih hmono_rest x]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨hx, hle⟩; exact ⟨Or.inr hx, hle⟩
      · rintro ⟨rfl | hx, hle⟩
        · omega
        · exact ⟨hx, hle⟩
    · simp only [hlt, ↓reduceIte]
      intro x
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have h0 : A.getD (top :: rest)[0] 0 ≤ A.getD (top :: rest)[i] 0 :=
          hmono 0 i (by simp) hi (Nat.zero_le i)
        simp only [List.getElem_cons_zero] at h0
        omega
      · exact fun h ↦ h.1

/-- Existence of a rightmost witness `< k` satisfying a predicate `P`. -/
private lemma exists_max_lt {k : ℕ} {P : ℕ → Prop} (h : ∃ p < k, P p) :
    ∃ r < k, P r ∧ ∀ y, r < y → y < k → ¬ P y := by
  induction k with
  | zero => rcases h with ⟨p, hp, _⟩; exact absurd hp (Nat.not_lt_zero p)
  | succ k ih =>
    by_cases hk : P k
    · exact ⟨k, by omega, hk, fun y hy1 hy2 ↦ by omega⟩
    · have h' : ∃ p < k, P p := by
        rcases h with ⟨p, hp, hpp⟩
        by_cases hpk : p = k
        · exact absurd (hpk ▸ hpp) hk
        · exact ⟨p, by omega, hpp⟩
      rcases ih h' with ⟨r, hr, hpr, hmax⟩
      refine ⟨r, by omega, hpr, fun y hy1 hy2 hpy ↦ ?_⟩
      by_cases hyk : y = k
      · exact hk (hyk ▸ hpy)
      · exact hmax y hy1 (by omega) hpy

/-- Full monotone-stack invariant of `cartRun A k`:
1. `tr.length + stk.length = 2 * k`
2. `replayState tr 0 [] = (k, stk)`
3. `(replayTraceAux tr 0 []).length = k`
4. `stk.Pairwise (· > ·)`
5. `x ∈ stk ↔ x < k ∧ ∀ y, x < y → y < k → A[y] ≤ A[x]`
6. Entry `j` of `replayTraceAux tr 0 []` is the exact `prevGe` of `j` in `A`. -/
private lemma cartRun_invariant (A : List ℕ) (k : ℕ) :
    let (stk, tr) := cartRun A k
    tr.length + stk.length = 2 * k ∧
    replayState tr 0 [] = (k, stk) ∧
    (replayTraceAux tr 0 []).length = k ∧
    stk.Pairwise (· > ·) ∧
    (∀ x, x ∈ stk ↔ x < k ∧ ∀ y, x < y → y < k → A.getD y 0 ≤ A.getD x 0) ∧
    (∀ j (_hj : j < k),
      match (replayTraceAux tr 0 []).getD j none with
      | none => ∀ p < j, A.getD p 0 < A.getD j 0
      | some q => q < j ∧ A.getD j 0 ≤ A.getD q 0 ∧
          ∀ p, q < p → p < j → A.getD p 0 < A.getD j 0) := by
  induction k with
  | zero =>
    simp [cartRun, replayState, replayTraceAux]
  | succ k ih =>
    rcases ih with ⟨hlen, hst, hrlen, hpair, hmem, hprev⟩
    dsimp only [cartRun]
    set stk := (cartRun A k).1 with hstk_def
    set tr := (cartRun A k).2 with htr_def
    rcases hpop_eq : cartPop A k stk with ⟨stk', pops⟩
    have hpop := cartPop_spec A k stk
    rw [hpop_eq] at hpop
    rcases hpop with ⟨hpops_le, hstk'_eq, _, htop_ge⟩
    -- Weak monotonicity of `A` along `stk` (from `hpair` and `hmem`).
    have hmono : ∀ i j (hi : i < stk.length) (hj : j < stk.length),
        i ≤ j → A.getD stk[i] 0 ≤ A.getD stk[j] 0 := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hgt : stk[i] > stk[j] := (List.pairwise_iff_getElem.mp hpair) i j hi hj hlt
        have hxi := (hmem stk[i]).mp (List.getElem_mem hi)
        have hxj := (hmem stk[j]).mp (List.getElem_mem hj)
        exact hxj.2 stk[i] hgt hxi.1
    have hmem' : ∀ x, x ∈ stk' ↔ x ∈ stk ∧ A.getD k 0 ≤ A.getD x 0 := by
      have h := cartPop_mem_iff (A := A) (k := k) hmono
      rwa [hpop_eq] at h
    have hstk'_len : stk'.length = stk.length - pops := by rw [hstk'_eq, List.length_drop]
    have hst_mid : replayState (tr ++ List.replicate pops false) 0 [] = (k, stk') := by
      rw [replayState_append, hst, replayState_replicate_false, ← hstk'_eq]
    have hst_new : replayState (tr ++ List.replicate pops false ++ [true]) 0 [] =
        (k + 1, k :: stk') := by
      rw [replayState_append, hst_mid]; rfl
    have htr_new : replayTraceAux (tr ++ List.replicate pops false ++ [true]) 0 [] =
        replayTraceAux tr 0 [] ++ [stk'.head?] := by
      rw [replayTraceAux_append_state, replayTraceAux_append_state, hst, hst_mid,
        replayTraceAux_replicate_false_only, List.append_nil]
      rfl
    refine ⟨?_, hst_new, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
      omega
    · rw [htr_new, List.length_append, hrlen, List.length_singleton]
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, by rw [hstk'_eq]; exact hpair.drop⟩
      have := (hmem' x).mp hx
      exact ((hmem x).mp this.1).1
    · intro x
      rw [List.mem_cons, hmem']
      constructor
      · rintro (rfl | ⟨hx, hle⟩)
        · exact ⟨by omega, fun y hy1 hy2 ↦ by omega⟩
        · obtain ⟨hxk, hxy⟩ := (hmem x).mp hx
          refine ⟨by omega, fun y hy1 hy2 ↦ ?_⟩
          by_cases hyk : y = k
          · exact hyk ▸ hle
          · exact hxy y hy1 (by omega)
      · rintro ⟨hx, hxy⟩
        by_cases hxk : x = k
        · exact Or.inl hxk
        · refine Or.inr ⟨(hmem x).mpr ⟨by omega, fun y hy1 hy2 ↦ hxy y hy1 (by omega)⟩,
            hxy k (by omega) (by omega)⟩
    · intro j hj
      rw [htr_new]
      by_cases hjk : j < k
      · have hget : (replayTraceAux tr 0 [] ++ [stk'.head?]).getD j none =
            (replayTraceAux tr 0 []).getD j none := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
        rw [hget]
        exact hprev j hjk
      · have hje : j = k := by omega
        rw [hje]
        have hget : (replayTraceAux tr 0 [] ++ [stk'.head?]).getD k none = stk'.head? := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hrlen, Nat.sub_self]
          simp
        rw [hget]
        cases hhd : stk'.head? with
        | none =>
          intro p hp
          by_contra hle
          push Not at hle
          obtain ⟨r, hrk, hge, hmax⟩ :=
            exists_max_lt (k := k) (P := fun p ↦ A.getD k 0 ≤ A.getD p 0) ⟨p, hp, hle⟩
          have hr_stk : r ∈ stk := (hmem r).mpr ⟨hrk, fun y hy1 hy2 ↦ by
            by_contra hgt; push Not at hgt
            exact hmax y hy1 hy2 (hge.trans hgt.le)⟩
          have hr_stk' : r ∈ stk' := (hmem' r).mpr ⟨hr_stk, hge⟩
          cases stk' with
          | nil => simp at hr_stk'
          | cons _ _ => simp at hhd
        | some q =>
          have hq_mem : q ∈ stk' := List.mem_of_head? hhd
          have hq_k : q < k := ((hmem q).mp ((hmem' q).mp hq_mem).1).1
          have hq_ge : A.getD k 0 ≤ A.getD q 0 := htop_ge q hhd
          refine ⟨hq_k, hq_ge, fun p hp1 hp2 ↦ ?_⟩
          by_contra hle
          push Not at hle
          obtain ⟨r, hrk, hge, hmax⟩ :=
            exists_max_lt (k := k) (P := fun p ↦ q < p ∧ A.getD k 0 ≤ A.getD p 0)
              ⟨p, hp2, hp1, hle⟩
          have hr_stk : r ∈ stk := (hmem r).mpr ⟨hrk, fun y hy1 hy2 ↦ by
            by_contra hgt; push Not at hgt
            exact hmax y hy1 hy2 ⟨by omega, hge.2.trans hgt.le⟩⟩
          have hr_stk' : r ∈ stk' := (hmem' r).mpr ⟨hr_stk, hge.2⟩
          cases hstk'_cons : stk' with
          | nil => simp [hstk'_cons] at hhd
          | cons hd tl =>
            rw [hstk'_cons] at hhd hr_stk'
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            have hpair' : (hd :: tl).Pairwise (· > ·) := by
              rw [← hstk'_cons, hstk'_eq]; exact hpair.drop
            rw [List.mem_cons] at hr_stk'
            rcases hr_stk' with rfl | hrtl
            · exact absurd hge.1 (lt_irrefl _)
            · have := (List.pairwise_cons.mp hpair').1 r hrtl
              omega

/-- Length of `cartTrace b A` is exactly `2 * b`. -/
theorem cartTrace_length (b : ℕ) (A : List ℕ) : (cartTrace b A).length = 2 * b := by
  have h := (cartRun_invariant A b).1
  dsimp only [cartTrace]
  simp only [List.length_append, List.length_replicate]
  omega

/-- Test whether a `prevGe` entry is `< l` (with `none` treated as `-1 < l`). -/
def prevGeLt (o : Option ℕ) (l : ℕ) : Bool :=
  match o with
  | none => true
  | some q => decide (q < l)

/-- Recover `leftmostArgmax` on `[l, r]` purely from a `2 * b`-bit ballot trace `tr`. -/
def rmqFromTrace (b : ℕ) (tr : List Bool) (l r : ℕ) : ℕ :=
  let pg := replayPrevGe b tr
  (List.range (r + 1 - l)).foldl
    (fun best off ↦ if prevGeLt (pg.getD (l + off) none) l then l + off else best) l

/-- `rmqFromTrace` on `cartTrace b A` recovers `leftmostArgmax A l r` for every `l ≤ r < b`. -/
theorem rmqFromTrace_cartTrace_eq (A : List ℕ) {b l r : ℕ} (hlr : l ≤ r) (hr : r < b) :
    rmqFromTrace b (cartTrace b A) l r = leftmostArgmax A l r := by
  obtain ⟨hlen, hst, hrlen, _, _, hprev⟩ := cartRun_invariant A b
  set tr := (cartRun A b).2 with htr_def
  have hpg : replayPrevGe b (cartTrace b A) = replayTraceAux tr 0 [] := by
    dsimp only [replayPrevGe, cartTrace]
    rw [← htr_def, replayTraceAux_append_state, replayTraceAux_replicate_false_only,
      List.append_nil, List.take_of_length_le (by omega)]
  set m := leftmostArgmax A l r with hm_def
  obtain ⟨hm1, hm2, hmax, hleft⟩ := leftmostArgmax_spec A hlr
  rw [← hm_def] at hm1 hm2 hmax hleft
  have hlt_m : prevGeLt ((replayTraceAux tr 0 []).getD m none) l = true := by
    have hm_prev := hprev m (by omega)
    cases hget : (replayTraceAux tr 0 []).getD m none with
    | none => rfl
    | some q =>
      rw [hget] at hm_prev
      dsimp only [prevGeLt]
      rw [decide_eq_true_iff]
      by_contra hql
      push Not at hql
      have := hleft q hql hm_prev.1
      omega
  have hge_after : ∀ k, m < k → k ≤ r →
      prevGeLt ((replayTraceAux tr 0 []).getD k none) l = false := by
    intro k hk1 hk2
    have hk_prev := hprev k (by omega)
    cases hget : (replayTraceAux tr 0 []).getD k none with
    | none =>
      rw [hget] at hk_prev
      have := hk_prev m hk1
      have := hmax k (by omega) hk2
      omega
    | some q =>
      rw [hget] at hk_prev
      dsimp only [prevGeLt]
      rw [decide_eq_false_iff_not]
      intro hql
      have := hk_prev.2.2 m (by omega) hk1
      have := hmax k (by omega) hk2
      omega
  dsimp only [rmqFromTrace]
  rw [hpg]
  have hsplit : r + 1 - l = (m - l) + 1 + (r - m) := by omega
  have hfold_tail : ∀ d (init : ℕ),
      (∀ t < d, prevGeLt ((replayTraceAux tr 0 []).getD (m + 1 + t) none) l = false) →
      (List.range d).foldl
        (fun best off ↦
          if prevGeLt ((replayTraceAux tr 0 []).getD (m + 1 + off) none) l then m + 1 + off
          else best) init = init := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro init hall
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih init (fun t ht ↦ hall t (by omega)), hall d (by omega)]
      rfl
  have hrange_split : List.range (r + 1 - l) =
      List.range (m - l) ++ [m - l] ++ (List.range (r - m)).map (fun t ↦ m - l + 1 + t) := by
    rw [hsplit, List.range_add, List.range_succ]
  rw [hrange_split, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hml : l + (m - l) = m := by omega
  rw [hml, hlt_m, List.foldl_map]
  simp only [↓reduceIte]
  have hfn : (fun best t ↦
      if prevGeLt ((replayTraceAux tr 0 []).getD (l + (m - l + 1 + t)) none) l
      then l + (m - l + 1 + t) else best) =
      (fun best off ↦
        if prevGeLt ((replayTraceAux tr 0 []).getD (m + 1 + off) none) l
        then m + 1 + off else best) := by
    funext best t
    have hidx : l + (m - l + 1 + t) = m + 1 + t := by omega
    rw [hidx]
  rw [hfn]
  exact hfold_tail (r - m) m (fun t ht ↦ hge_after (m + 1 + t) (by omega) (by omega))

/-- Two blocks with identical `2 * b`-bit Cartesian-tree ballot traces have identical
`leftmostArgmax` on every subrange `[l, r] ⊆ [0, b)`. -/
theorem cartTrace_determines_argmax {b l r : ℕ} (A B : List ℕ) (hlr : l ≤ r) (hr : r < b)
    (htr : cartTrace b A = cartTrace b B) :
    leftmostArgmax A l r = leftmostArgmax B l r := by
  rw [← rmqFromTrace_cartTrace_eq A hlr hr, htr, rmqFromTrace_cartTrace_eq B hlr hr]

/-- Covering lemma: if `[l, r]` is covered by subintervals `[a, b] ⊆ [l, r]` whose
`leftmostArgmax` values lie in a candidate list `cands`, then `leftmostArgmax A l r ∈ cands`. -/
theorem leftmostArgmax_mem_of_cover {A : List ℕ} {l r : ℕ} {cands : List ℕ} (hlr : l ≤ r)
    (hcov : ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ r ∧
      a ≤ leftmostArgmax A l r ∧ leftmostArgmax A l r ≤ b ∧
      leftmostArgmax A a b ∈ cands) :
    leftmostArgmax A l r ∈ cands := by
  rcases hcov with ⟨a, b, hla, hab, hbr, ham, hmb, hmem⟩
  obtain ⟨_, _, hmax, hleft⟩ := leftmostArgmax_spec A hlr
  have heq : leftmostArgmax A l r = leftmostArgmax A a b :=
    leftmostArgmax_unique hab ham hmb
      (fun k h1 h2 ↦ hmax k (by omega) (by omega))
      (fun k h1 h2 ↦ hleft k (by omega) h2)
  rwa [heq]

/-- Shifting a slice of `A` preserves `leftmostArgmax`. -/
theorem leftmostArgmax_drop_take (A : List ℕ) (off len l r : ℕ) (hlr : l ≤ r) (hr : r < len) :
    off + leftmostArgmax ((A.drop off).take len) l r = leftmostArgmax A (off + l) (off + r) := by
  set B := (A.drop off).take len
  obtain ⟨h1, h2, h3, h4⟩ := leftmostArgmax_spec B hlr
  have hget : ∀ k < len, B.getD k 0 = A.getD (off + k) 0 := by
    intro k hk
    dsimp only [B]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
  apply leftmostArgmax_unique (by omega) (by omega) (by omega)
  · intro k hk1 hk2
    have hke : k = off + (k - off) := by omega
    rw [hke, ← hget (k - off) (by omega), ← hget _ (by omega)]
    exact h3 (k - off) (by omega) (by omega)
  · intro k hk1 hk2
    have hke : k = off + (k - off) := by omega
    rw [hke, ← hget (k - off) (by omega), ← hget _ (by omega)]
    exact h4 (k - off) (by omega) (by omega)

/-! ### Fischer–Heun `2n + o(n)`-Bit Range Maximum Query Data Structure -/

/-- Fischer–Heun `2n + o(n)`-bit 2-level RMQ data structure on an array of length `n`. -/
structure RMQData where
  /-- Input array length `n`. -/
  n : ℕ
  /-- Micro-block width `b = max 1 (⌊log₂ n / 8⌋)`. -/
  b : ℕ
  /-- Number of micro-blocks `⌈n / b⌉`. -/
  numBlocks : ℕ
  /-- Number of micro-blocks per superblock `s = max 1 (⌊log₂ n⌋²)`. -/
  s : ℕ
  /-- Number of superblocks `⌈numBlocks / s⌉`. -/
  numSupers : ℕ
  /-- Sparse-table level count `⌊log₂ s⌋ + 1` inside each superblock. -/
  kMini : ℕ
  /-- Sparse-table level count `⌊log₂ numSupers⌋ + 1` across superblocks. -/
  kSuper : ℕ
  /-- Bit width `bitWidth (s * b)` for in-superblock offsets. -/
  wMini : ℕ
  /-- Bit width `bitWidth n` for global superblock indices. -/
  wSuper : ℕ
  /-- Bit width `bitWidth b` for within-block offsets. -/
  wOff : ℕ
  /-- Packed `2 * b`-bit Cartesian-tree ballot trace for each block `bl < numBlocks`. -/
  blockTraces : List ℕ
  /-- Shared Four-Russians in-block RMQ table indexed by `(code * b + l) * b + r`. -/
  fourRussians : List ℕ
  /-- In-superblock suffix argmax offset `< s * b` for each block `bl < numBlocks`. -/
  miniSuf : List ℕ
  /-- In-superblock prefix argmax offset `< s * b` for each block `bl < numBlocks`. -/
  miniPref : List ℕ
  /-- In-superblock sparse table indexed by `bl * kMini + k` storing offset `< s * b`. -/
  miniST : List ℕ
  /-- Superblock sparse table indexed by `sb * kSuper + k` storing global index `< n`. -/
  superST : List ℕ

/-- Build the Fischer–Heun `2n + o(n)`-bit RMQ structure for array `A` (length `n = A.length`). -/
def buildRMQData (A : List ℕ) : RMQData :=
  let n := A.length
  let b := max 1 (Nat.log 2 n / 8)
  let numBlocks := (n + b - 1) / b
  let s := max 1 ((Nat.log 2 n) ^ 2)
  let numSupers := (numBlocks + s - 1) / s
  let kMini := Nat.log 2 s + 1
  let kSuper := Nat.log 2 numSupers + 1
  let wMini := bitWidth (s * b)
  let wSuper := bitWidth n
  let wOff := bitWidth b
  let blockTraces := (List.range numBlocks).map fun bl ↦
    bitsToNat (cartTrace b ((A.drop (bl * b)).take b))
  let fourRussians := (List.range (2 ^ (2 * b) * b * b)).map fun idx ↦
    let r := idx % b
    let q1 := idx / b
    let l := q1 % b
    let code := q1 / b
    if l ≤ r then rmqFromTrace b (natToBits (2 * b) code) l r else 0
  let miniSuf := (List.range numBlocks).map fun bl ↦
    let sb := bl / s
    let sbStart := sb * (s * b)
    let endIdx := min ((sb + 1) * (s * b)) n - 1
    leftmostArgmax A (bl * b) endIdx - sbStart
  let miniPref := (List.range numBlocks).map fun bl ↦
    let sb := bl / s
    let sbStart := sb * (s * b)
    let endIdx := min ((bl + 1) * b) n - 1
    leftmostArgmax A sbStart endIdx - sbStart
  let miniST := (List.range (numBlocks * kMini)).map fun idx ↦
    let bl := idx / kMini
    let k := idx % kMini
    let sb := bl / s
    let sbStart := sb * (s * b)
    let rightBl := min (bl + 2 ^ k) ((sb + 1) * s)
    let endIdx := min (rightBl * b) n - 1
    leftmostArgmax A (bl * b) endIdx - sbStart
  let superST := (List.range (numSupers * kSuper)).map fun idx ↦
    let sb := idx / kSuper
    let k := idx % kSuper
    let rightSb := min (sb + 2 ^ k) numSupers
    let endIdx := min (rightSb * (s * b)) n - 1
    leftmostArgmax A (sb * (s * b)) endIdx
  { n, b, numBlocks, s, numSupers, kMini, kSuper, wMini, wSuper, wOff,
    blockTraces, fourRussians, miniSuf, miniPref, miniST, superST }

/-- Pure `O(1)`-time RMQ candidate generator (reads ZERO entries of `A`, returns `≤ 6` indices). -/
def rmqCandidates (D : RMQData) (l r : ℕ) : List ℕ :=
  let bl := l / D.b
  let br := r / D.b
  let offL := l % D.b
  let offR := r % D.b
  let codeL := D.blockTraces.getD bl 0
  if bl = br then
    let o := D.fourRussians.getD ((codeL * D.b + offL) * D.b + offR) 0
    [bl * D.b + o]
  else
    let oL := D.fourRussians.getD ((codeL * D.b + offL) * D.b + (D.b - 1)) 0
    let cL := bl * D.b + oL
    let codeR := D.blockTraces.getD br 0
    let oR := D.fourRussians.getD ((codeR * D.b + 0) * D.b + offR) 0
    let cR := br * D.b + oR
    if bl + 1 = br then
      [cL, cR]
    else
      let bl1 := bl + 1
      let br1 := br - 1
      let sb1 := bl1 / D.s
      let sb2 := br1 / D.s
      if sb1 = sb2 then
        let k := Nat.log 2 (br1 - bl1 + 1)
        let base := sb1 * (D.s * D.b)
        let m1 := base + D.miniST.getD (bl1 * D.kMini + k) 0
        let m2 := base + D.miniST.getD ((br1 + 1 - 2 ^ k) * D.kMini + k) 0
        [cL, m1, m2, cR]
      else
        let mSuf := sb1 * (D.s * D.b) + D.miniSuf.getD bl1 0
        let mPref := sb2 * (D.s * D.b) + D.miniPref.getD br1 0
        if sb1 + 1 = sb2 then
          [cL, mSuf, mPref, cR]
        else
          let sL := sb1 + 1
          let sR := sb2 - 1
          let ks := Nat.log 2 (sR - sL + 1)
          let ms1 := D.superST.getD (sL * D.kSuper + ks) 0
          let ms2 := D.superST.getD ((sR + 1 - 2 ^ ks) * D.kSuper + ks) 0
          [cL, mSuf, ms1, ms2, mPref, cR]

/-- Pick the leftmost-maximizing index among a nonempty list of candidates using oracle `f`. -/
def bestCandidate (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs =>
    cs.foldl (fun best x ↦
      if f best < f x ∨ (f best = f x ∧ x < best) then x else best) c

/-- Exactness of `bestCandidate` when `leftmostArgmax A l r` is in `cands ⊆ [l, r]`. -/
theorem bestCandidate_eq_leftmostArgmax {A : List ℕ} {l r : ℕ} {cands : List ℕ} (hlr : l ≤ r)
    (hmem : leftmostArgmax A l r ∈ cands)
    (hsub : ∀ c ∈ cands, l ≤ c ∧ c ≤ r) :
    bestCandidate (fun i ↦ A.getD i 0) cands = leftmostArgmax A l r := by
  set m := leftmostArgmax A l r with hm_def
  obtain ⟨hm1, hm2, hmax, hleft⟩ := leftmostArgmax_spec A hlr
  rw [← hm_def] at hm1 hm2 hmax hleft
  have hstep : ∀ (cs : List ℕ) (init : ℕ),
      (l ≤ init ∧ init ≤ r) → (∀ c ∈ cs, l ≤ c ∧ c ≤ r) →
      (init = m ∨ m ∈ cs) →
      cs.foldl (fun best x ↦
        if A.getD best 0 < A.getD x 0 ∨ (A.getD best 0 = A.getD x 0 ∧ x < best)
        then x else best) init = m := by
    intro cs
    induction cs with
    | nil =>
      intro init _ _ h
      rcases h with rfl | h
      · rfl
      · simp at h
    | cons x xs ih =>
      intro init hinit hxs hor
      rw [List.foldl_cons]
      have hx := hxs x (by simp)
      have hxs' : ∀ c ∈ xs, l ≤ c ∧ c ≤ r := fun c hc ↦ hxs c (by simp [hc])
      by_cases hcond :
          A.getD init 0 < A.getD x 0 ∨ (A.getD init 0 = A.getD x 0 ∧ x < init)
      · simp only [hcond, ↓reduceIte]
        apply ih x hx hxs'
        rcases hor with rfl | hmx
        · rcases hcond with hlt | ⟨heq, hxlt⟩
          · have := hmax x hx.1 hx.2; omega
          · have := hleft x hx.1 hxlt; omega
        · rw [List.mem_cons] at hmx
          rcases hmx with rfl | hmx'
          · exact Or.inl rfl
          · exact Or.inr hmx'
      · simp only [hcond, ↓reduceIte]
        apply ih init hinit hxs'
        rcases hor with rfl | hmx
        · exact Or.inl rfl
        · rw [List.mem_cons] at hmx
          rcases hmx with rfl | hmx'
          · left
            by_contra hne
            have h1 := hmax init hinit.1 hinit.2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hleft init hinit.1 hlt; exact hcond (Or.inl this)
            · rcases eq_or_lt_of_le h1 with heq | hlt2
              · exact hcond (Or.inr ⟨heq, hgt⟩)
              · exact hcond (Or.inl hlt2)
          · exact Or.inr hmx'
  cases cands with
  | nil => simp at hmem
  | cons c cs =>
    dsimp only [bestCandidate]
    apply hstep cs c (hsub c (by simp)) (fun x hx ↦ hsub x (by simp [hx]))
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hcs
    · exact Or.inl rfl
    · exact Or.inr hcs

private lemma natToBits_bitsToNat_id (l : List Bool) : natToBits l.length (bitsToNat l) = l := by
  have hinj : ∀ {l₁ l₂ : List Bool}, l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ →
      l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ hl _; cases l₂ <;> simp_all
    | cons a as ih =>
      intro l₂ hl he; cases l₂ with
      | nil => simp at hl
      | cons c cs =>
        simp only [bitsToNat_cons, List.length_cons] at hl he
        have hac : a = c := by cases a <;> cases c <;> simp_all <;> omega
        subst hac; congr 1; exact ih (by omega) (by cases a <;> simp at he <;> omega)
  exact hinj (length_natToBits _ _) (bitsToNat_natToBits_of_lt (bitsToNat_lt_two_pow l))

private lemma rmq_four_eq (A : List ℕ) {bl u v : ℕ}
    (hbl : bl < (buildRMQData A).numBlocks) (huv : u ≤ v) (hv : v < (buildRMQData A).b) :
    bl * (buildRMQData A).b + (buildRMQData A).fourRussians.getD
        (((buildRMQData A).blockTraces.getD bl 0 * (buildRMQData A).b + u) *
          (buildRMQData A).b + v) 0 =
      leftmostArgmax A (bl * (buildRMQData A).b + u) (bl * (buildRMQData A).b + v) := by
  dsimp only [buildRMQData] at hbl hv ⊢
  set b := max 1 (Nat.log 2 A.length / 8)
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  set code := bitsToNat (cartTrace b ((A.drop (bl * b)).take b))
  have hcode_eq : ((List.range ((A.length + b - 1) / b)).map fun j ↦
      bitsToNat (cartTrace b ((A.drop (j * b)).take b))).getD bl 0 = code := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hbl]; rfl
  have hcode_lt : code < 2 ^ (2 * b) := by
    have := bitsToNat_lt_two_pow (cartTrace b ((A.drop (bl * b)).take b))
    rwa [cartTrace_length] at this
  have hidx_lt : (code * b + u) * b + v < 2 ^ (2 * b) * b * b := by
    have h1 : code * b + u < 2 ^ (2 * b) * b := by
      have : (code + 1) * b ≤ 2 ^ (2 * b) * b := Nat.mul_le_mul_right b hcode_lt
      have : (code + 1) * b = code * b + b := by ring
      omega
    have h2 : (code * b + u + 1) * b ≤ 2 ^ (2 * b) * b * b := Nat.mul_le_mul_right b h1
    have h3 : (code * b + u + 1) * b = (code * b + u) * b + b := by ring
    omega
  rw [hcode_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_lt]
  simp only [Option.map_some, Option.getD_some]
  have hmod1 : ((code * b + u) * b + v) % b = v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  have hdiv1 : ((code * b + u) * b + v) / b = code * b + u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt hv, Nat.zero_add]
  have hmod2 : (code * b + u) % b = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv2 : (code * b + u) / b = code := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hmod1, hdiv1, hmod2, hdiv2]; simp only [huv, ↓reduceIte]
  have hnat : natToBits (2 * b) code = cartTrace b ((A.drop (bl * b)).take b) := by
    have := natToBits_bitsToNat_id (cartTrace b ((A.drop (bl * b)).take b))
    rwa [cartTrace_length] at this
  rw [hnat, rmqFromTrace_cartTrace_eq _ huv hv, leftmostArgmax_drop_take _ _ _ _ _ huv hv]

private lemma rmq_miniST_eq (A : List ℕ) {bl k : ℕ}
    (hbl : bl < (buildRMQData A).numBlocks) (hk : k < (buildRMQData A).kMini)
    (hsb_le : bl + 2 ^ k ≤ (bl / (buildRMQData A).s + 1) * (buildRMQData A).s)
    (hbn : (bl + 2 ^ k) * (buildRMQData A).b ≤ A.length) :
    (bl / (buildRMQData A).s) * ((buildRMQData A).s * (buildRMQData A).b) +
      (buildRMQData A).miniST.getD (bl * (buildRMQData A).kMini + k) 0 =
      leftmostArgmax A (bl * (buildRMQData A).b) ((bl + 2 ^ k) * (buildRMQData A).b - 1) := by
  dsimp only [buildRMQData] at hbl hk hsb_le hbn ⊢
  set b := max 1 (Nat.log 2 A.length / 8)
  set numBlocks := (A.length + b - 1) / b
  set s := max 1 ((Nat.log 2 A.length) ^ 2)
  set kMini := Nat.log 2 s + 1
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hidx : bl * kMini + k < numBlocks * kMini := by
    have h1 : (bl + 1) * kMini ≤ numBlocks * kMini := Nat.mul_le_mul_right kMini hbl
    have h2 : (bl + 1) * kMini = bl * kMini + kMini := by ring
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some]
  have hkpos : 0 < kMini := Nat.succ_pos _
  have hd : (bl * kMini + k) / kMini = bl := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hm : (bl * kMini + k) % kMini = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  rw [hd, hm, Nat.min_eq_left hsb_le, Nat.min_eq_left hbn]
  have hstart : (bl / s) * (s * b) ≤ bl * b := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self bl s)
  have hle_end : bl * b ≤ (bl + 2 ^ k) * b - 1 := by
    have : bl * b + b ≤ (bl + 2 ^ k) * b := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left b Nat.one_le_two_pow) _
    omega
  have hm1 := (leftmostArgmax_spec A hle_end).1
  omega

private lemma rmq_miniSuf_eq (A : List ℕ) {bl : ℕ}
    (hbl : bl < (buildRMQData A).numBlocks)
    (hbn : ((bl / (buildRMQData A).s + 1) * (buildRMQData A).s) * (buildRMQData A).b ≤ A.length) :
    (bl / (buildRMQData A).s) * ((buildRMQData A).s * (buildRMQData A).b) +
      (buildRMQData A).miniSuf.getD bl 0 =
      leftmostArgmax A (bl * (buildRMQData A).b)
        ((bl / (buildRMQData A).s + 1) * ((buildRMQData A).s * (buildRMQData A).b) - 1) := by
  dsimp only [buildRMQData] at hbl hbn ⊢
  set b := max 1 (Nat.log 2 A.length / 8)
  set s := max 1 ((Nat.log 2 A.length) ^ 2)
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs_pos : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hbl]
  simp only [Option.map_some, Option.getD_some]
  have hmul : (bl / s + 1) * (s * b) = ((bl / s + 1) * s) * b := by ring
  rw [hmul, Nat.min_eq_left hbn, ← hmul]
  have hbl_lt_sb : bl < (bl / s + 1) * s := by have := Nat.lt_div_mul_add (a := bl) hs_pos; linarith
  have hstart : (bl / s) * (s * b) ≤ bl * b := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self bl s)
  have hle_end : bl * b ≤ (bl / s + 1) * (s * b) - 1 := by
    have h1 : (bl + 1) * b ≤ ((bl / s + 1) * s) * b := Nat.mul_le_mul_right b hbl_lt_sb
    have h2 : (bl + 1) * b = bl * b + b := by ring
    omega
  have hm1 := (leftmostArgmax_spec A hle_end).1
  omega

private lemma rmq_miniPref_eq (A : List ℕ) {bl : ℕ}
    (hbl : bl < (buildRMQData A).numBlocks) (hbn : (bl + 1) * (buildRMQData A).b ≤ A.length) :
    (bl / (buildRMQData A).s) * ((buildRMQData A).s * (buildRMQData A).b) +
      (buildRMQData A).miniPref.getD bl 0 =
      leftmostArgmax A ((bl / (buildRMQData A).s) * ((buildRMQData A).s * (buildRMQData A).b))
        ((bl + 1) * (buildRMQData A).b - 1) := by
  dsimp only [buildRMQData] at hbl hbn ⊢
  set b := max 1 (Nat.log 2 A.length / 8)
  set s := max 1 ((Nat.log 2 A.length) ^ 2)
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hbl]
  simp only [Option.map_some, Option.getD_some, Nat.min_eq_left hbn]
  have hstart : (bl / s) * (s * b) ≤ bl * b := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self bl s)
  have hle_end : (bl / s) * (s * b) ≤ (bl + 1) * b - 1 := by
    have : (bl + 1) * b = bl * b + b := by ring
    omega
  have hm1 := (leftmostArgmax_spec A hle_end).1
  omega

private lemma rmq_superST_eq (A : List ℕ) {sb k : ℕ}
    (hsb : sb < (buildRMQData A).numSupers) (hk : k < (buildRMQData A).kSuper)
    (hsb_le : sb + 2 ^ k ≤ (buildRMQData A).numSupers)
    (hbn : (sb + 2 ^ k) * ((buildRMQData A).s * (buildRMQData A).b) ≤ A.length) :
    (buildRMQData A).superST.getD (sb * (buildRMQData A).kSuper + k) 0 =
      leftmostArgmax A (sb * ((buildRMQData A).s * (buildRMQData A).b))
        ((sb + 2 ^ k) * ((buildRMQData A).s * (buildRMQData A).b) - 1) := by
  dsimp only [buildRMQData] at hsb hk hsb_le hbn ⊢
  set b := max 1 (Nat.log 2 A.length / 8)
  set numBlocks := (A.length + b - 1) / b
  set s := max 1 ((Nat.log 2 A.length) ^ 2)
  set numSupers := (numBlocks + s - 1) / s
  set kSuper := Nat.log 2 numSupers + 1
  have hidx : sb * kSuper + k < numSupers * kSuper := by
    have h1 : (sb + 1) * kSuper ≤ numSupers * kSuper := Nat.mul_le_mul_right kSuper hsb
    have h2 : (sb + 1) * kSuper = sb * kSuper + kSuper := by ring
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some]
  have hkpos : 0 < kSuper := Nat.succ_pos _
  have hd : (sb * kSuper + k) / kSuper = sb := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hm : (sb * kSuper + k) % kSuper = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  rw [hd, hm, Nat.min_eq_left hsb_le, Nat.min_eq_left hbn]

private lemma nat_lt_div_succ_mul {a c : ℕ} (hc : 0 < c) : a < (a / c + 1) * c := by
  have h1 := Nat.lt_div_mul_add (a := a) hc
  have h2 : (a / c + 1) * c = a / c * c + c := by ring
  omega

/-- Every candidate generated by `rmqCandidates (buildRMQData A) l r` lies in `[l, r]`,
`(rmqCandidates ...).length ≤ 6`, and `leftmostArgmax A l r` is among them. -/
theorem rmqCandidates_spec (A : List ℕ) {l r : ℕ} (hlr : l ≤ r) (hr : r < A.length) :
    let cands := rmqCandidates (buildRMQData A) l r
    1 ≤ cands.length ∧ cands.length ≤ 6 ∧
    (∀ c ∈ cands, l ≤ c ∧ c ≤ r) ∧
    leftmostArgmax A l r ∈ cands := by
  set D := buildRMQData A
  have hb_eq : D.b = max 1 (Nat.log 2 A.length / 8) := rfl
  have hnb_eq : D.numBlocks = (A.length + D.b - 1) / D.b := rfl
  have hs_eq : D.s = max 1 ((Nat.log 2 A.length) ^ 2) := rfl
  have hns_eq : D.numSupers = (D.numBlocks + D.s - 1) / D.s := rfl
  have hkm_eq : D.kMini = Nat.log 2 D.s + 1 := rfl
  have hks_eq : D.kSuper = Nat.log 2 D.numSupers + 1 := rfl
  have hb_pos : 0 < D.b := by rw [hb_eq]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs_pos : 0 < D.s := by rw [hs_eq]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  dsimp only [rmqCandidates]
  set bl := l / D.b
  set br := r / D.b
  have hbl_lt : bl < D.numBlocks := by
    rw [hnb_eq]; have h1 : bl * D.b ≤ l := Nat.div_mul_le_self l D.b
    have h2 : (bl + 1) * D.b = bl * D.b + D.b := by ring
    exact (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.succ_eq_add_one]; omega)
  have hbr_lt : br < D.numBlocks := by
    rw [hnb_eq]; have h1 : br * D.b ≤ r := Nat.div_mul_le_self r D.b
    have h2 : (br + 1) * D.b = br * D.b + D.b := by ring
    exact (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.succ_eq_add_one]; omega)
  have hfour : ∀ u0 u v, u0 < D.numBlocks → u ≤ v → v < D.b →
      u0 * D.b + D.fourRussians.getD ((D.blockTraces.getD u0 0 * D.b + u) * D.b + v) 0 =
        leftmostArgmax A (u0 * D.b + u) (u0 * D.b + v) :=
    fun _ _ _ hbl huv hv ↦ rmq_four_eq A hbl huv hv
  have hminiST : ∀ u0 k, u0 < D.numBlocks → k < D.kMini → u0 + 2 ^ k ≤ (u0 / D.s + 1) * D.s →
      (u0 + 2 ^ k) * D.b ≤ A.length →
      (u0 / D.s) * (D.s * D.b) + D.miniST.getD (u0 * D.kMini + k) 0 =
        leftmostArgmax A (u0 * D.b) ((u0 + 2 ^ k) * D.b - 1) :=
    fun _ _ hbl hk h1 h2 ↦ rmq_miniST_eq A hbl hk h1 h2
  have hminiSuf : ∀ u0, u0 < D.numBlocks → ((u0 / D.s + 1) * D.s) * D.b ≤ A.length →
      (u0 / D.s) * (D.s * D.b) + D.miniSuf.getD u0 0 =
        leftmostArgmax A (u0 * D.b) ((u0 / D.s + 1) * (D.s * D.b) - 1) :=
    fun _ hbl h1 ↦ rmq_miniSuf_eq A hbl h1
  have hminiPref : ∀ u0, u0 < D.numBlocks → (u0 + 1) * D.b ≤ A.length →
      (u0 / D.s) * (D.s * D.b) + D.miniPref.getD u0 0 =
        leftmostArgmax A ((u0 / D.s) * (D.s * D.b)) ((u0 + 1) * D.b - 1) :=
    fun _ hbl h1 ↦ rmq_miniPref_eq A hbl h1
  have hsuperST : ∀ sb k, sb < D.numSupers → k < D.kSuper → sb + 2 ^ k ≤ D.numSupers →
      (sb + 2 ^ k) * (D.s * D.b) ≤ A.length →
      D.superST.getD (sb * D.kSuper + k) 0 =
        leftmostArgmax A (sb * (D.s * D.b)) ((sb + 2 ^ k) * (D.s * D.b) - 1) :=
    fun _ _ hsb hk h1 h2 ↦ rmq_superST_eq A hsb hk h1 h2
  have hl_eq : bl * D.b + l % D.b = l := by
    have := Nat.div_add_mod l D.b; rw [Nat.mul_comm] at this; exact this
  have hr_eq : br * D.b + r % D.b = r := by
    have := Nat.div_add_mod r D.b; rw [Nat.mul_comm] at this; exact this
  have hbl_le_br : bl ≤ br := Nat.div_le_div_right hlr
  by_cases hsame : bl = br
  · simp only [eq_true hsame, ↓reduceIte]
    have hoff_le : l % D.b ≤ r % D.b := by rw [← hsame] at hr_eq; omega
    have hoff_lt : r % D.b < D.b := Nat.mod_lt r hb_pos
    have hval := hfour bl (l % D.b) (r % D.b) hbl_lt hoff_le hoff_lt
    have hr_eq' : bl * D.b + r % D.b = r := hsame ▸ hr_eq
    rw [hl_eq, hr_eq'] at hval
    have hm := leftmostArgmax_spec A hlr
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; rw [hval]; exact ⟨hm.1, hm.2.1⟩
    · simp only [List.mem_singleton]; exact hval.symm
  · simp only [eq_false hsame, ↓reduceIte]
    have hbl_lt_br : bl < br := by omega
    have hoffL_lt : l % D.b < D.b := Nat.mod_lt l hb_pos
    have hoffR_lt : r % D.b < D.b := Nat.mod_lt r hb_pos
    have hcL_eq : bl * D.b +
        D.fourRussians.getD ((D.blockTraces.getD bl 0 * D.b + l % D.b) * D.b + (D.b - 1)) 0 =
        leftmostArgmax A l ((bl + 1) * D.b - 1) := by
      have h := hfour bl (l % D.b) (D.b - 1) hbl_lt (by omega) (by omega)
      have he : bl * D.b + (D.b - 1) = (bl + 1) * D.b - 1 := by
        have : (bl + 1) * D.b = bl * D.b + D.b := by ring
        omega
      rwa [hl_eq, he] at h
    have hcR_eq : br * D.b +
        D.fourRussians.getD ((D.blockTraces.getD br 0 * D.b + 0) * D.b + r % D.b) 0 =
        leftmostArgmax A (br * D.b) r := by
      have h := hfour br 0 (r % D.b) hbr_lt (Nat.zero_le _) hoffR_lt
      rwa [Nat.add_zero, hr_eq] at h
    have hL_le : l ≤ (bl + 1) * D.b - 1 := by
      have : (bl + 1) * D.b = bl * D.b + D.b := by ring
      omega
    have hL_r : (bl + 1) * D.b - 1 ≤ r := by
      have : (bl + 1) * D.b ≤ br * D.b := Nat.mul_le_mul_right D.b hbl_lt_br
      omega
    have hR_le : br * D.b ≤ r := by omega
    have hR_l : l ≤ br * D.b := by
      have : (bl + 1) * D.b ≤ br * D.b := Nat.mul_le_mul_right D.b hbl_lt_br
      omega
    have hcL_rng : l ≤ leftmostArgmax A l ((bl + 1) * D.b - 1) ∧
        leftmostArgmax A l ((bl + 1) * D.b - 1) ≤ r := by
      have h := leftmostArgmax_spec A hL_le; exact ⟨h.1, h.2.1.trans hL_r⟩
    have hcR_rng : l ≤ leftmostArgmax A (br * D.b) r ∧ leftmostArgmax A (br * D.b) r ≤ r := by
      have h := leftmostArgmax_spec A hR_le; exact ⟨hR_l.trans h.1, h.2.1⟩
    set m := leftmostArgmax A l r
    obtain ⟨hm1, hm2, _, _⟩ := leftmostArgmax_spec A hlr
    by_cases hadj : bl + 1 = br
    · simp only [eq_true hadj, ↓reduceIte]
      refine ⟨by simp, by simp, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [hcL_eq]; exact hcL_rng
        · rw [hcR_eq]; exact hcR_rng
      · apply leftmostArgmax_mem_of_cover hlr
        by_cases hml : m ≤ (bl + 1) * D.b - 1
        · exact ⟨l, (bl + 1) * D.b - 1, le_rfl, hL_le, hL_r, hm1, hml,
            by simp only [List.mem_cons, hcL_eq, true_or]⟩
        · exact ⟨br * D.b, r, hR_l, hR_le, le_rfl, by rw [← hadj]; omega, hm2,
            by simp only [List.mem_cons, List.not_mem_nil, or_false, hcR_eq, or_true]⟩
    · simp only [eq_false hadj, ↓reduceIte]
      have hbl_nonneg : 0 ≤ bl := Nat.zero_le bl
      have hbr_ge2 : 2 ≤ br := by omega
      set bl1 := bl + 1
      set br1 := br - 1
      have hbl1_le_br1 : bl1 ≤ br1 := by omega
      have hbr1_lt : br1 < D.numBlocks := lt_of_le_of_lt (Nat.sub_le _ _) hbr_lt
      have hbl1_lt : bl1 < D.numBlocks := lt_of_le_of_lt hbl1_le_br1 hbr1_lt
      have hbr1_add : br1 + 1 = br := Nat.sub_add_cancel (by omega)
      have hbr1_bn : (br1 + 1) * D.b ≤ A.length := by rw [hbr1_add]; omega
      set sb1 := bl1 / D.s
      set sb2 := br1 / D.s
      have hsb1_le_sb2 : sb1 ≤ sb2 := Nat.div_le_div_right hbl1_le_br1
      by_cases hsame_sb : sb1 = sb2
      · simp only [eq_true hsame_sb, ↓reduceIte]
        set k := Nat.log 2 (br1 - bl1 + 1)
        have hlen_le_s : br1 - bl1 + 1 ≤ D.s := by
          have h1 : sb1 * D.s ≤ bl1 := Nat.div_mul_le_self bl1 D.s
          have h2 : br1 < (sb1 + 1) * D.s := hsame_sb ▸ nat_lt_div_succ_mul hs_pos
          have h3 : (sb1 + 1) * D.s = sb1 * D.s + D.s := by ring
          omega
        have hk_lt : k < D.kMini := by
          rw [hkm_eq]; exact Nat.lt_succ_of_le (Nat.log_mono_right hlen_le_s)
        have hpow_le : 2 ^ k ≤ br1 - bl1 + 1 := Nat.pow_log_le_self 2 (by omega)
        have hpow_gt : br1 - bl1 + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
        have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hsb_bound1 : bl1 + 2 ^ k ≤ (sb1 + 1) * D.s := by
          have h2 : br1 < (sb1 + 1) * D.s := hsame_sb ▸ nat_lt_div_succ_mul hs_pos
          omega
        have hm1_eq : sb1 * (D.s * D.b) + D.miniST.getD (bl1 * D.kMini + k) 0 =
            leftmostArgmax A (bl1 * D.b) ((bl1 + 2 ^ k) * D.b - 1) :=
          hminiST bl1 k hbl1_lt hk_lt hsb_bound1
            (le_trans (Nat.mul_le_mul_right D.b (by omega)) hbr1_bn)
        set bl2 := br1 + 1 - 2 ^ k
        have hbl2_sb : bl2 / D.s = sb1 := by
          have h1 : sb1 * D.s ≤ bl1 := Nat.div_mul_le_self bl1 D.s
          have h2 : br1 < (sb1 + 1) * D.s := hsame_sb ▸ nat_lt_div_succ_mul hs_pos
          have h3 : sb1 * D.s ≤ bl2 := by omega
          have h4 : bl2 < (sb1 + 1) * D.s := by omega
          exact le_antisymm
            (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs_pos).mpr h4))
            ((Nat.le_div_iff_mul_le hs_pos).mpr h3)
        have hbl2_add : bl2 + 2 ^ k = br1 + 1 := Nat.sub_add_cancel (by omega)
        have hm2_eq : sb1 * (D.s * D.b) + D.miniST.getD (bl2 * D.kMini + k) 0 =
            leftmostArgmax A (bl2 * D.b) ((br1 + 1) * D.b - 1) := by
          have h2 : br1 < (sb1 + 1) * D.s := hsame_sb ▸ nat_lt_div_succ_mul hs_pos
          have h := hminiST bl2 k (by omega) hk_lt
            (by rw [hbl2_sb, hbl2_add]; omega) (by rw [hbl2_add]; exact hbr1_bn)
          rwa [hbl2_sb, hbl2_add] at h
        have ha1 : l ≤ bl1 * D.b := by omega
        have hb1 : (bl1 + 2 ^ k) * D.b - 1 ≤ r := by
          have : (bl1 + 2 ^ k) * D.b ≤ br * D.b := Nat.mul_le_mul_right D.b (by omega)
          omega
        have hab1 : bl1 * D.b ≤ (bl1 + 2 ^ k) * D.b - 1 := by
          have : bl1 * D.b + D.b ≤ (bl1 + 2 ^ k) * D.b := by
            calc bl1 * D.b + D.b = bl1 * D.b + 1 * D.b := by ring
              _ ≤ bl1 * D.b + 2 ^ k * D.b :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right D.b hpow_pos) _
              _ = (bl1 + 2 ^ k) * D.b := by ring
          omega
        have ha2 : l ≤ bl2 * D.b := by
          have : bl1 * D.b ≤ bl2 * D.b := Nat.mul_le_mul_right D.b (by omega)
          omega
        have hb2 : (br1 + 1) * D.b - 1 ≤ r := by rw [hbr1_add]; omega
        have hab2 : bl2 * D.b ≤ (br1 + 1) * D.b - 1 := by
          have h1 : (bl2 + 1) * D.b ≤ (br1 + 1) * D.b := Nat.mul_le_mul_right D.b (by omega)
          have h2 : (bl2 + 1) * D.b = bl2 * D.b + D.b := by ring
          omega
        refine ⟨by simp, by simp, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl
          · rw [hcL_eq]; exact hcL_rng
          · rw [hm1_eq]; have h := leftmostArgmax_spec A hab1
            exact ⟨ha1.trans h.1, h.2.1.trans hb1⟩
          · rw [hm2_eq]; have h := leftmostArgmax_spec A hab2
            exact ⟨ha2.trans h.1, h.2.1.trans hb2⟩
          · rw [hcR_eq]; exact hcR_rng
        · apply leftmostArgmax_mem_of_cover hlr
          by_cases hml : m ≤ bl1 * D.b - 1
          · exact ⟨l, bl1 * D.b - 1, le_rfl, hL_le, hL_r, hm1, hml,
              by simp only [List.mem_cons, hcL_eq, true_or]⟩
          · by_cases hmr : br * D.b ≤ m
            · exact ⟨br * D.b, r, hR_l, hR_le, le_rfl, hmr, hm2,
                by simp only [List.mem_cons, List.not_mem_nil, or_false, hcR_eq, or_true]⟩
            · by_cases hm_mid : m ≤ (bl1 + 2 ^ k) * D.b - 1
              · exact ⟨bl1 * D.b, (bl1 + 2 ^ k) * D.b - 1, ha1, hab1, hb1,
                  by omega, hm_mid,
                  by simp only [List.mem_cons, hm1_eq, true_or, or_true]⟩
              · have hcov2 : bl2 * D.b ≤ m := by
                  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                  have hle : bl2 ≤ bl1 + 2 ^ k := by omega
                  have : bl2 * D.b ≤ (bl1 + 2 ^ k) * D.b := Nat.mul_le_mul_right D.b hle
                  omega
                have hcov2r : m ≤ (br1 + 1) * D.b - 1 := by rw [hbr1_add]; omega
                exact ⟨bl2 * D.b, (br1 + 1) * D.b - 1, ha2, hab2, hb2, hcov2, hcov2r,
                  by simp only [List.mem_cons, hm2_eq, true_or, or_true]⟩
      · simp only [eq_false hsame_sb, ↓reduceIte]
        have hsb1_lt_sb2 : sb1 < sb2 := by omega
        have hsb1_bn : ((sb1 + 1) * D.s) * D.b ≤ A.length := by
          have h1 : (sb1 + 1) * D.s ≤ sb2 * D.s := Nat.mul_le_mul_right D.s hsb1_lt_sb2
          have h2 : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
          exact le_trans (Nat.mul_le_mul_right D.b (by omega)) hbr1_bn
        have hmSuf_eq : sb1 * (D.s * D.b) + D.miniSuf.getD bl1 0 =
            leftmostArgmax A (bl1 * D.b) ((sb1 + 1) * (D.s * D.b) - 1) :=
          hminiSuf bl1 hbl1_lt hsb1_bn
        have hmPref_eq : sb2 * (D.s * D.b) + D.miniPref.getD br1 0 =
            leftmostArgmax A (sb2 * (D.s * D.b)) ((br1 + 1) * D.b - 1) :=
          hminiPref br1 hbr1_lt hbr1_bn
        have haSuf : l ≤ bl1 * D.b := by omega
        have habSuf : bl1 * D.b ≤ (sb1 + 1) * (D.s * D.b) - 1 := by
          have h1 : bl1 < (sb1 + 1) * D.s := nat_lt_div_succ_mul hs_pos
          have h2 : (bl1 + 1) * D.b ≤ ((sb1 + 1) * D.s) * D.b := Nat.mul_le_mul_right D.b h1
          have h3 : (sb1 + 1) * (D.s * D.b) = ((sb1 + 1) * D.s) * D.b := by ring
          have h4 : (bl1 + 1) * D.b = bl1 * D.b + D.b := by ring
          omega
        have hbSuf : (sb1 + 1) * (D.s * D.b) - 1 ≤ r := by
          have h1 : (sb1 + 1) * D.s ≤ sb2 * D.s := Nat.mul_le_mul_right D.s hsb1_lt_sb2
          have h2 : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
          have h3 : (sb1 + 1) * (D.s * D.b) = ((sb1 + 1) * D.s) * D.b := by ring
          have h4 : ((sb1 + 1) * D.s) * D.b ≤ br * D.b := Nat.mul_le_mul_right D.b (by omega)
          omega
        have haPref : l ≤ sb2 * (D.s * D.b) := by
          have h1 : bl1 < (sb1 + 1) * D.s := nat_lt_div_succ_mul hs_pos
          have h2 : (sb1 + 1) * D.s ≤ sb2 * D.s := Nat.mul_le_mul_right D.s hsb1_lt_sb2
          have h3 : sb2 * (D.s * D.b) = (sb2 * D.s) * D.b := by ring
          have h4 : bl1 * D.b ≤ (sb2 * D.s) * D.b := Nat.mul_le_mul_right D.b (by omega)
          omega
        have habPref : sb2 * (D.s * D.b) ≤ (br1 + 1) * D.b - 1 := by
          have h1 : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
          have h2 : (sb2 * D.s) * D.b ≤ br1 * D.b := Nat.mul_le_mul_right D.b h1
          have h3 : sb2 * (D.s * D.b) = (sb2 * D.s) * D.b := by ring
          have h4 : (br1 + 1) * D.b = br1 * D.b + D.b := by ring
          omega
        have hbPref : (br1 + 1) * D.b - 1 ≤ r := by rw [hbr1_add]; omega
        have hmSuf_rng : l ≤ leftmostArgmax A (bl1 * D.b) ((sb1 + 1) * (D.s * D.b) - 1) ∧
            leftmostArgmax A (bl1 * D.b) ((sb1 + 1) * (D.s * D.b) - 1) ≤ r := by
          have h := leftmostArgmax_spec A habSuf; exact ⟨haSuf.trans h.1, h.2.1.trans hbSuf⟩
        have hmPref_rng : l ≤ leftmostArgmax A (sb2 * (D.s * D.b)) ((br1 + 1) * D.b - 1) ∧
            leftmostArgmax A (sb2 * (D.s * D.b)) ((br1 + 1) * D.b - 1) ≤ r := by
          have h := leftmostArgmax_spec A habPref; exact ⟨haPref.trans h.1, h.2.1.trans hbPref⟩
        by_cases hadj_sb : sb1 + 1 = sb2
        · simp only [eq_true hadj_sb, ↓reduceIte]
          refine ⟨by simp, by simp, ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl
            · rw [hcL_eq]; exact hcL_rng
            · rw [hmSuf_eq]; exact hmSuf_rng
            · rw [hmPref_eq]; exact hmPref_rng
            · rw [hcR_eq]; exact hcR_rng
          · apply leftmostArgmax_mem_of_cover hlr
            by_cases hml : m ≤ bl1 * D.b - 1
            · exact ⟨l, bl1 * D.b - 1, le_rfl, hL_le, hL_r, hm1, hml,
                by simp only [List.mem_cons, hcL_eq, true_or]⟩
            · by_cases hmr : br * D.b ≤ m
              · exact ⟨br * D.b, r, hR_l, hR_le, le_rfl, hmr, hm2,
                  by simp only [List.mem_cons, List.not_mem_nil, or_false, hcR_eq, or_true]⟩
              · by_cases hms : m ≤ (sb1 + 1) * (D.s * D.b) - 1
                · exact ⟨bl1 * D.b, (sb1 + 1) * (D.s * D.b) - 1, haSuf, habSuf, hbSuf,
                    by omega, hms,
                    by simp only [List.mem_cons, hmSuf_eq, true_or, or_true]⟩
                · exact ⟨sb2 * (D.s * D.b), (br1 + 1) * D.b - 1, haPref, habPref, hbPref,
                    by rw [← hadj_sb]; omega, by rw [hbr1_add]; omega,
                    by simp only [List.mem_cons, hmPref_eq, true_or, or_true]⟩
        · simp only [eq_false hadj_sb, ↓reduceIte]
          have hsb1_nonneg : 0 ≤ sb1 := Nat.zero_le sb1
          have hsb2_ge2 : 2 ≤ sb2 := by omega
          set sL := sb1 + 1
          set sR := sb2 - 1
          set ks := Nat.log 2 (sR - sL + 1)
          have hsL_le_sR : sL ≤ sR := by omega
          have hsb2_lt : sb2 < D.numSupers := by
            rw [hns_eq]; have : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
            have : (sb2 + 1) * D.s = sb2 * D.s + D.s := by ring
            exact (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [Nat.succ_eq_add_one]; omega)
          have hlen_le_ns : sR - sL + 1 ≤ D.numSupers := by omega
          have hks_lt : ks < D.kSuper := by
            rw [hks_eq]; exact Nat.lt_succ_of_le (Nat.log_mono_right hlen_le_ns)
          have hpow_le : 2 ^ ks ≤ sR - sL + 1 := Nat.pow_log_le_self 2 (by omega)
          have hpow_gt : sR - sL + 1 < 2 ^ (ks + 1) := Nat.lt_pow_succ_log_self (by omega) _
          have hpow_pos : 1 ≤ 2 ^ ks := Nat.one_le_two_pow
          have hsb2_bn : sb2 * (D.s * D.b) ≤ A.length := by
            have h1 : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
            have h2 : sb2 * (D.s * D.b) = (sb2 * D.s) * D.b := by ring
            rw [h2]; exact le_trans (Nat.mul_le_mul_right D.b (by omega)) hbr1_bn
          have hms1_eq : D.superST.getD (sL * D.kSuper + ks) 0 =
              leftmostArgmax A (sL * (D.s * D.b)) ((sL + 2 ^ ks) * (D.s * D.b) - 1) :=
            hsuperST sL ks (by omega) hks_lt (by omega)
              (le_trans (Nat.mul_le_mul_right (D.s * D.b) (by omega)) hsb2_bn)
          set sL2 := sR + 1 - 2 ^ ks
          have hsL2_add : sL2 + 2 ^ ks = sb2 := by
            have h1 : sR + 1 = sb2 := Nat.sub_add_cancel (by omega)
            have h2 : 2 ^ ks ≤ sR + 1 := by omega
            rw [Nat.sub_add_cancel h2, h1]
          have hms2_eq : D.superST.getD (sL2 * D.kSuper + ks) 0 =
              leftmostArgmax A (sL2 * (D.s * D.b)) (sb2 * (D.s * D.b) - 1) := by
            have h := hsuperST sL2 ks (by omega) hks_lt (by omega)
              (by rw [hsL2_add]; exact hsb2_bn)
            rwa [hsL2_add] at h
          have hsb_pos : 0 < D.s * D.b := Nat.mul_pos hs_pos hb_pos
          have haS1 : l ≤ sL * (D.s * D.b) := by
            have : bl1 * D.b ≤ sL * (D.s * D.b) := by
              have h1 : bl1 < sL * D.s := nat_lt_div_succ_mul hs_pos
              have h2 : sL * (D.s * D.b) = (sL * D.s) * D.b := by ring
              rw [h2]; exact Nat.mul_le_mul_right D.b (by omega)
            omega
          have habS1 : sL * (D.s * D.b) ≤ (sL + 2 ^ ks) * (D.s * D.b) - 1 := by
            have : sL * (D.s * D.b) + D.s * D.b ≤ (sL + 2 ^ ks) * (D.s * D.b) := by
              calc sL * (D.s * D.b) + D.s * D.b = sL * (D.s * D.b) + 1 * (D.s * D.b) := by ring
                _ ≤ sL * (D.s * D.b) + 2 ^ ks * (D.s * D.b) :=
                    Nat.add_le_add_left (Nat.mul_le_mul_right (D.s * D.b) hpow_pos) _
                _ = (sL + 2 ^ ks) * (D.s * D.b) := by ring
            omega
          have hbS1 : (sL + 2 ^ ks) * (D.s * D.b) - 1 ≤ r := by
            have : (sL + 2 ^ ks) * (D.s * D.b) ≤ sb2 * (D.s * D.b) :=
              Nat.mul_le_mul_right _ (by omega)
            have : sb2 * (D.s * D.b) ≤ br * D.b := by
              have h1 : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
              have h2 : sb2 * (D.s * D.b) = (sb2 * D.s) * D.b := by ring
              rw [h2]; exact Nat.mul_le_mul_right D.b (by omega)
            omega
          have haS2 : l ≤ sL2 * (D.s * D.b) :=
            le_trans haS1 (Nat.mul_le_mul_right _ (by omega))
          have habS2 : sL2 * (D.s * D.b) ≤ sb2 * (D.s * D.b) - 1 := by
            have h1 : (sL2 + 1) * (D.s * D.b) ≤ sb2 * (D.s * D.b) :=
              Nat.mul_le_mul_right (D.s * D.b) (by omega)
            have h2 : (sL2 + 1) * (D.s * D.b) = sL2 * (D.s * D.b) + D.s * D.b := by ring
            omega
          have hbS2 : sb2 * (D.s * D.b) - 1 ≤ r := by
            have : sb2 * (D.s * D.b) ≤ br * D.b := by
              have h1 : sb2 * D.s ≤ br1 := Nat.div_mul_le_self br1 D.s
              have h2 : sb2 * (D.s * D.b) = (sb2 * D.s) * D.b := by ring
              rw [h2]; exact Nat.mul_le_mul_right D.b (by omega)
            omega
          refine ⟨by simp, by simp, ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hcL_eq]; exact hcL_rng
            · rw [hmSuf_eq]; exact hmSuf_rng
            · rw [hms1_eq]; have h := leftmostArgmax_spec A habS1
              exact ⟨haS1.trans h.1, h.2.1.trans hbS1⟩
            · rw [hms2_eq]; have h := leftmostArgmax_spec A habS2
              exact ⟨haS2.trans h.1, h.2.1.trans hbS2⟩
            · rw [hmPref_eq]; exact hmPref_rng
            · rw [hcR_eq]; exact hcR_rng
          · apply leftmostArgmax_mem_of_cover hlr
            by_cases hml : m ≤ bl1 * D.b - 1
            · exact ⟨l, bl1 * D.b - 1, le_rfl, hL_le, hL_r, hm1, hml,
                by simp only [List.mem_cons, hcL_eq, true_or]⟩
            · by_cases hmr : br * D.b ≤ m
              · exact ⟨br * D.b, r, hR_l, hR_le, le_rfl, hmr, hm2,
                  by simp only [List.mem_cons, List.not_mem_nil, or_false, hcR_eq, or_true]⟩
              · by_cases hms : m ≤ sL * (D.s * D.b) - 1
                · exact ⟨bl1 * D.b, sL * (D.s * D.b) - 1, haSuf, habSuf, hbSuf,
                    by omega, hms,
                    by simp only [List.mem_cons, hmSuf_eq, true_or, or_true]⟩
                · by_cases hmp : sb2 * (D.s * D.b) ≤ m
                  · exact ⟨sb2 * (D.s * D.b), (br1 + 1) * D.b - 1, haPref, habPref, hbPref, hmp,
                      by rw [hbr1_add]; omega,
                      by simp only [List.mem_cons, hmPref_eq, true_or, or_true]⟩
                  · by_cases hms1 : m ≤ (sL + 2 ^ ks) * (D.s * D.b) - 1
                    · exact ⟨sL * (D.s * D.b), (sL + 2 ^ ks) * (D.s * D.b) - 1, haS1, habS1, hbS1,
                        by omega, hms1, by simp only [List.mem_cons, hms1_eq, true_or, or_true]⟩
                    · have hcov2 : sL2 * (D.s * D.b) ≤ m := by
                        have h2k : 2 ^ (ks + 1) = 2 ^ ks + 2 ^ ks := by rw [pow_succ]; ring
                        have hle : sL2 ≤ sL + 2 ^ ks := by omega
                        have : sL2 * (D.s * D.b) ≤ (sL + 2 ^ ks) * (D.s * D.b) :=
                          Nat.mul_le_mul_right _ hle
                        omega
                      exact ⟨sL2 * (D.s * D.b), sb2 * (D.s * D.b) - 1, haS2, habS2, hbS2, hcov2,
                        by omega, by simp only [List.mem_cons, hms2_eq, true_or, or_true]⟩

/-- Exposed parameter and array-length equations for `buildRMQData A` used by `IntervalRMQCode`. -/
theorem buildRMQData_dims_eq (A : List ℕ) :
    let D := buildRMQData A
    let b := max 1 (Nat.log 2 A.length / 8)
    let numBlocks := (A.length + b - 1) / b
    let s := max 1 ((Nat.log 2 A.length) ^ 2)
    let numSupers := (numBlocks + s - 1) / s
    D.b = b ∧ D.numBlocks = numBlocks ∧ D.s = s ∧ D.numSupers = numSupers ∧
    D.kMini = Nat.log 2 s + 1 ∧ D.kSuper = Nat.log 2 numSupers + 1 ∧
    D.wMini = bitWidth (s * b) ∧ D.wSuper = bitWidth A.length ∧ D.wOff = bitWidth b ∧
    D.blockTraces.length = numBlocks ∧ D.fourRussians.length = 2 ^ (2 * b) * b * b ∧
    D.miniSuf.length = numBlocks ∧ D.miniPref.length = numBlocks ∧
    D.miniST.length = numBlocks * (Nat.log 2 s + 1) ∧
    D.superST.length = numSupers * (Nat.log 2 numSupers + 1) := by
  dsimp only [buildRMQData]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp, by simp, by simp, by simp, by simp, by simp⟩

end Papers.arxiv_2311_02427
