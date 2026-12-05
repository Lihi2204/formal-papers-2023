module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness Language and Polynomial-State PNFA Construction for Theorem 3

Constructs the block-disjointness witness language `hsLanguage m k` over the fixed 4-letter
alphabet `Fin 4` (`0`, `1`, `2 = $`, `3 = #`) and an explicit linear-ambiguity PNFA
`hsPNFA m k hk` accepting `hsLanguage m k` with `O(k * m^2)` states.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Block Encoding and Witness Language `hsLanguage` -/

/-- A pair of subsets of `Fin (2 * m + 1)`. -/
abbrev SetPair (m : ℕ) := Finset (Fin (2 * m + 1)) × Finset (Fin (2 * m + 1))

/-- A `k`-block of pairs of subsets of `Fin (2 * m + 1)`. -/
abbrev Block (m k : ℕ) := Fin k → SetPair m

/-- Bit-vector encoding of a subset `X ⊆ Fin (2 * m + 1)` over `Fin 4` using letters `0` and `1`. -/
def encSet {m : ℕ} (X : Finset (Fin (2 * m + 1))) : List (Fin 4) :=
  (List.finRange (2 * m + 1)).map fun i => if i ∈ X then (1 : Fin 4) else (0 : Fin 4)

/-- Encoding of a pair `(X, Y)` as `encSet X ++ [2] ++ encSet Y ++ [2]` (length `4 * m + 4`). -/
def encPair {m : ℕ} (p : SetPair m) : List (Fin 4) :=
  encSet p.1 ++ [2] ++ encSet p.2 ++ [2]

/-- Encoding of a `k`-block `W` as the concatenation of `encPair (W i)` followed by `[3]`. -/
def encBlock {m k : ℕ} (W : Block m k) : List (Fin 4) :=
  (List.finRange k).flatMap (fun i => encPair (W i)) ++ [3]

/-- Encoding of a list of blocks. -/
def encBlocks {m k : ℕ} (Ws : List (Block m k)) : List (Fin 4) :=
  Ws.flatMap encBlock

/-- A block is *good* if every coordinate pair `(X_i, Y_i)` intersects (`¬ Disjoint X_i Y_i`). -/
def IsGoodBlock {m k : ℕ} (W : Block m k) : Prop :=
  ∀ i : Fin k, ¬ Disjoint (W i).1 (W i).2

theorem isGoodBlock_iff {m k : ℕ} {W : Block m k} :
    IsGoodBlock W ↔ ∀ i : Fin k, ¬ Disjoint (W i).1 (W i).2 :=
  Iff.rfl

/-- A block is *bad* if at least one coordinate pair is disjoint. -/
def IsBadBlock {m k : ℕ} (W : Block m k) : Prop :=
  ∃ i : Fin k, Disjoint (W i).1 (W i).2

theorem isBadBlock_iff {m k : ℕ} {W : Block m k} :
    IsBadBlock W ↔ ∃ i : Fin k, Disjoint (W i).1 (W i).2 :=
  Iff.rfl

theorem isBadBlock_iff_not_isGoodBlock {m k : ℕ} {W : Block m k} :
    IsBadBlock W ↔ ¬ IsGoodBlock W := by
  simp [isBadBlock_iff, isGoodBlock_iff]

/-- The witness language `L_{m, k}`: encodings of block sequences containing at least one good
block. -/
def hsLanguage (m k : ℕ) : Language (Fin 4) :=
  {w | ∃ Ws : List (Block m k), (∃ W ∈ Ws, IsGoodBlock W) ∧ w = encBlocks Ws}

theorem mem_hsLanguage_iff {m k : ℕ} {w : List (Fin 4)} :
    w ∈ hsLanguage m k ↔ ∃ Ws : List (Block m k), (∃ W ∈ Ws, IsGoodBlock W) ∧ w = encBlocks Ws :=
  Iff.rfl

theorem encSet_length {m : ℕ} (X : Finset (Fin (2 * m + 1))) :
    (encSet X).length = 2 * m + 1 := by
  simp [encSet]

theorem encPair_length {m : ℕ} (p : SetPair m) :
    (encPair p).length = 4 * m + 4 := by
  simp [encPair, encSet_length]
  omega

theorem encPair_eq {m : ℕ} (p : SetPair m) :
    encPair p = encSet p.1 ++ [2] ++ encSet p.2 ++ [2] := by
  rfl

theorem encBlock_eq {m k : ℕ} (W : Block m k) :
    encBlock W = (List.finRange k).flatMap (fun i => encPair (W i)) ++ [3] := by
  rfl

theorem encBlocks_nil {m k : ℕ} : encBlocks ([] : List (Block m k)) = [] := by
  rfl

theorem encBlocks_cons {m k : ℕ} (W : Block m k) (Ws : List (Block m k)) :
    encBlocks (W :: Ws) = encBlock W ++ encBlocks Ws := by
  simp [encBlocks]

theorem encBlocks_append {m k : ℕ} (Ws₁ Ws₂ : List (Block m k)) :
    encBlocks (Ws₁ ++ Ws₂) = encBlocks Ws₁ ++ encBlocks Ws₂ := by
  simp [encBlocks]

private theorem encSet_getElem {m : ℕ} (X : Finset (Fin (2 * m + 1)))
    {p : ℕ} (hp : p < 2 * m + 1) :
    (encSet X)[p]'(by rw [encSet_length]; exact hp) =
      if (⟨p, hp⟩ : Fin (2 * m + 1)) ∈ X then (1 : Fin 4) else (0 : Fin 4) := by
  simp [encSet]

private theorem encSet_injective {m : ℕ} :
    Function.Injective (encSet (m := m)) := by
  intro X Y h
  ext i
  have hget : (encSet X)[i.1]'(by rw [encSet_length]; exact i.2) =
      (encSet Y)[i.1]'(by rw [encSet_length]; exact i.2) := by
    simp [h]
  rw [encSet_getElem X i.2, encSet_getElem Y i.2] at hget
  by_cases hX : i ∈ X <;> by_cases hY : i ∈ Y <;> simp [hX, hY] at hget ⊢

private theorem encPair_injective {m : ℕ} :
    Function.Injective (encPair (m := m)) := by
  intro p q h
  have h1 : encSet p.1 ++ ([2] ++ encSet p.2 ++ [2]) =
      encSet q.1 ++ ([2] ++ encSet q.2 ++ [2]) := by
    simpa [encPair, List.append_assoc] using h
  have hlen1 : (encSet p.1).length = (encSet q.1).length := by simp [encSet_length]
  obtain ⟨hleft, hright⟩ := List.append_inj h1 hlen1
  have h2 : encSet p.2 ++ [2] = encSet q.2 ++ [2] := by
    simpa [List.append_assoc] using hright
  have hlen2 : (encSet p.2).length = (encSet q.2).length := by simp [encSet_length]
  obtain ⟨hmid, _⟩ := List.append_inj h2 hlen2
  exact Prod.ext (encSet_injective hleft) (encSet_injective hmid)

private theorem encBlock_injective {m k : ℕ} :
    Function.Injective (encBlock (m := m) (k := k)) := by
  intro W₁ W₂ h
  have hflat : (List.finRange k).flatMap (fun i => encPair (W₁ i)) =
      (List.finRange k).flatMap (fun i => encPair (W₂ i)) := by
    have := List.append_inj_left' h rfl
    exact this
  have hlist : ∀ (L : List (Fin k)),
      L.flatMap (fun i => encPair (W₁ i)) = L.flatMap (fun i => encPair (W₂ i)) →
      ∀ i ∈ L, W₁ i = W₂ i := by
    intro L
    induction L with
    | nil => intro _ i hi; simp at hi
    | cons j L ih =>
      intro heq i hi
      simp only [List.flatMap_cons] at heq
      have hlen : (encPair (W₁ j)).length = (encPair (W₂ j)).length := by simp [encPair_length]
      obtain ⟨hhead, htail⟩ := List.append_inj heq hlen
      rcases List.mem_cons.mp hi with rfl | hiL
      · exact encPair_injective hhead
      · exact ih htail i hiL
  funext i
  exact hlist (List.finRange k) hflat i (List.mem_finRange i)

theorem encBlocks_injective {m k : ℕ} :
    Function.Injective (encBlocks (m := m) (k := k)) := by
  intro Ws₁
  induction Ws₁ with
  | nil =>
    intro Ws₂ h
    cases Ws₂ with
    | nil => rfl
    | cons W Ws₂ =>
      simp only [encBlocks_nil, encBlocks_cons, encBlock_eq] at h
      have hlen := congrArg List.length h
      simp at hlen
  | cons W₁ Ws₁ ih =>
    intro Ws₂ h
    cases Ws₂ with
    | nil =>
      simp only [encBlocks_nil, encBlocks_cons, encBlock_eq] at h
      have hlen := congrArg List.length h
      simp at hlen
    | cons W₂ Ws₂ =>
      simp only [encBlocks_cons] at h
      have hlen : (encBlock W₁).length = (encBlock W₂).length := by
        simp [encBlock, List.length_flatMap, encPair_length]
      obtain ⟨hhead, htail⟩ := List.append_inj h hlen
      rw [encBlock_injective hhead, ih htail]

/-! ## 2. Polynomial-State PNFA `hsPNFA` -/

/-- States of the polynomial-size linear-ambiguity PNFA `hsPNFA m k hk`. -/
inductive HSState (m k : ℕ) where
  | pre (i : Fin k) (p : Fin (4 * m + 4))
  | preHash
  | midWait (i : Fin k)
  | midRun (i : Fin k) (u : Fin (2 * m + 1)) (p : Fin (4 * m + 4))
  | midHash
  | post (i : Fin k) (p : Fin (4 * m + 4))
  | postHash
  deriving DecidableEq

/-- Equivalence embedding `HSState m k` into a sum of products of `Fin` types for `Fintype`. -/
def hsStateEquiv (m k : ℕ) :
    HSState m k ≃
      (Fin k × Fin (4 * m + 4)) ⊕ Unit ⊕ Fin k ⊕
        (Fin k × Fin (2 * m + 1) × Fin (4 * m + 4)) ⊕ Unit ⊕
        (Fin k × Fin (4 * m + 4)) ⊕ Unit where
  toFun
    | .pre i p => .inl (i, p)
    | .preHash => .inr (.inl ())
    | .midWait i => .inr (.inr (.inl i))
    | .midRun i u p => .inr (.inr (.inr (.inl (i, u, p))))
    | .midHash => .inr (.inr (.inr (.inr (.inl ()))))
    | .post i p => .inr (.inr (.inr (.inr (.inr (.inl (i, p))))))
    | .postHash => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl (i, p) => .pre i p
    | .inr (.inl ()) => .preHash
    | .inr (.inr (.inl i)) => .midWait i
    | .inr (.inr (.inr (.inl (i, u, p)))) => .midRun i u p
    | .inr (.inr (.inr (.inr (.inl ())))) => .midHash
    | .inr (.inr (.inr (.inr (.inr (.inl (i, p)))))) => .post i p
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .postHash
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨i, p⟩ | ⟨⟩ | i | ⟨i, u, p⟩ | ⟨⟩ | ⟨i, p⟩ | ⟨⟩ <;> rfl

instance instFintypeHSState (m k : ℕ) : Fintype (HSState m k) :=
  Fintype.ofEquiv _ (hsStateEquiv m k).symm

theorem card_hsState (m k : ℕ) :
    Fintype.card (HSState m k) = k * (2 * m + 3) * (4 * m + 4) + k + 3 := by
  rw [Fintype.card_congr (hsStateEquiv m k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- Helper: is letter `a : Fin 4` valid at position `p : Fin (4 * m + 4)` of an `encPair`? -/
private def validPairChar (m : ℕ) (p : Fin (4 * m + 4)) (a : Fin 4) : Prop :=
  if p.1 = 2 * m + 1 ∨ p.1 = 4 * m + 3 then a = 2 else a = 0 ∨ a = 1

private instance instDecidableValidPairChar (m : ℕ) (p : Fin (4 * m + 4)) (a : Fin 4) :
    Decidable (validPairChar m p a) := by
  unfold validPairChar
  infer_instance

/-- Helper: does letter `a : Fin 4` match a pair character AND have bit `1` at witness `u`? -/
private def validMidChar (m : ℕ) (u : Fin (2 * m + 1)) (p : Fin (4 * m + 4)) (a : Fin 4) : Prop :=
  validPairChar m p a ∧ (p.1 = u.1 ∨ p.1 = 2 * m + 2 + u.1 → a = 1)

private instance instDecidableValidMidChar (m : ℕ) (u : Fin (2 * m + 1))
    (p : Fin (4 * m + 4)) (a : Fin 4) : Decidable (validMidChar m u p a) := by
  unfold validMidChar
  infer_instance

/-- Transition function of `hsPNFA m k hk`. -/
private def hsStep (m k : ℕ) (hk : 0 < k) (s : HSState m k) (a : Fin 4) : Set (HSState m k) :=
  match s with
  | .pre i p =>
    if validPairChar m p a then
      if hp : p.1 + 1 < 4 * m + 4 then {.pre i ⟨p.1 + 1, hp⟩}
      else if hi : i.1 + 1 < k then {.pre ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩}
      else {.preHash}
    else ∅
  | .preHash =>
    if a = 3 then {.pre ⟨0, hk⟩ ⟨0, by omega⟩, .midWait ⟨0, hk⟩} else ∅
  | .midWait i =>
    if a = 0 ∨ a = 1 then
      {t | ∃ u : Fin (2 * m + 1), (u.1 = 0 → a = 1) ∧ t = .midRun i u ⟨1, by omega⟩}
    else ∅
  | .midRun i u p =>
    if p.1 = 0 then ∅
    else if validMidChar m u p a then
      if hp : p.1 + 1 < 4 * m + 4 then {.midRun i u ⟨p.1 + 1, hp⟩}
      else if hi : i.1 + 1 < k then {.midWait ⟨i.1 + 1, hi⟩}
      else {.midHash}
    else ∅
  | .midHash =>
    if a = 3 then {.post ⟨0, hk⟩ ⟨0, by omega⟩} else ∅
  | .post i p =>
    if validPairChar m p a then
      if hp : p.1 + 1 < 4 * m + 4 then {.post i ⟨p.1 + 1, hp⟩}
      else if hi : i.1 + 1 < k then {.post ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩}
      else {.postHash}
    else ∅
  | .postHash =>
    if a = 3 then {.post ⟨0, hk⟩ ⟨0, by omega⟩} else ∅

/-- The polynomial-size PNFA `hsPNFA m k hk` accepting `hsLanguage m k`. -/
def hsPNFA (m k : ℕ) (hk : 0 < k) : NFA (Fin 4) (HSState m k) where
  step := hsStep m k hk
  start := {.pre ⟨0, hk⟩ ⟨0, by omega⟩, .midWait ⟨0, hk⟩}
  accept := {.post ⟨0, hk⟩ ⟨0, by omega⟩}

/-! ## 3. Exact Analysis of Single-Pair, Single-Block, and Multi-Block Runs -/

/-- Exact indexing lemma for `encPair pair`. -/
private theorem encPair_getElem_lt1 {m : ℕ} (pair : SetPair m) {idx : ℕ} (h : idx < 2 * m + 1) :
    (encPair pair)[idx]'(by rw [encPair_length]; omega) =
      if (⟨idx, h⟩ : Fin (2 * m + 1)) ∈ pair.1 then (1 : Fin 4) else (0 : Fin 4) := by
  have h1 : idx < (encSet pair.1 ++ [2] ++ encSet pair.2).length := by
    simp [encSet_length]; omega
  have h2 : idx < (encSet pair.1 ++ [2]).length := by simp [encSet_length]; omega
  have h3 : idx < (encSet pair.1).length := by rw [encSet_length]; exact h
  simp only [encPair]
  rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_left h3]
  exact encSet_getElem pair.1 h

private theorem encPair_getElem_sep1 {m : ℕ} (pair : SetPair m) :
    (encPair pair)[2 * m + 1]'(by rw [encPair_length]; omega) = 2 := by
  have h1 : 2 * m + 1 < (encSet pair.1 ++ [2] ++ encSet pair.2).length := by
    simp [encSet_length]
  have h2 : 2 * m + 1 < (encSet pair.1 ++ [2]).length := by simp [encSet_length]
  have h3 : (encSet pair.1).length ≤ 2 * m + 1 := by rw [encSet_length]
  simp only [encPair]
  rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_right h3]
  simp [encSet_length]

private theorem encPair_getElem_lt2 {m : ℕ} (pair : SetPair m) {idx : ℕ}
    (hlo : 2 * m + 2 ≤ idx) (hhi : idx < 4 * m + 3) :
    (encPair pair)[idx]'(by rw [encPair_length]; omega) =
      if (⟨idx - (2 * m + 2), by omega⟩ : Fin (2 * m + 1)) ∈ pair.2 then (1 : Fin 4)
      else (0 : Fin 4) := by
  have h1 : idx < (encSet pair.1 ++ [2] ++ encSet pair.2).length := by
    simp [encSet_length]; omega
  have h2 : (encSet pair.1 ++ [2]).length ≤ idx := by simp [encSet_length]; omega
  simp only [encPair]
  rw [List.getElem_append_left h1, List.getElem_append_right h2]
  have hlen : (encSet pair.1 ++ [2]).length = 2 * m + 2 := by simp [encSet_length]
  simp only [hlen]
  exact encSet_getElem pair.2 (by omega)

private theorem encPair_getElem_sep2 {m : ℕ} (pair : SetPair m) :
    (encPair pair)[4 * m + 3]'(by rw [encPair_length]; omega) = 2 := by
  have h1 : (encSet pair.1 ++ [2] ++ encSet pair.2).length ≤ 4 * m + 3 := by
    simp [encSet_length]; omega
  simp only [encPair]
  rw [List.getElem_append_right h1]
  simp

/-- A word `w` of length `4 * m + 4` whose every character satisfies `validPairChar m` is
`encPair p` for a unique pair `p : SetPair m`. -/
private theorem exists_encPair_of_validChars {m : ℕ} {w : List (Fin 4)}
    (hlen : w.length = 4 * m + 4)
    (hvalid : ∀ p : Fin (4 * m + 4), validPairChar m p (w[p.1]'(by omega))) :
    ∃ pair : SetPair m, w = encPair pair := by
  classical
  let X : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun u => w[u.1]'(by omega) = 1
  let Y : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter fun u => w[2 * m + 2 + u.1]'(by omega) = 1
  refine ⟨(X, Y), ?_⟩
  apply List.ext_getElem
  · rw [hlen, encPair_length]
  · intro idx h1 h2
    have hidx : idx < 4 * m + 4 := by omega
    have hv := hvalid ⟨idx, hidx⟩
    unfold validPairChar at hv
    by_cases hlt1 : idx < 2 * m + 1
    · have hnot : ¬ (idx = 2 * m + 1 ∨ idx = 4 * m + 3) := by omega
      simp only [hnot, ↓reduceIte] at hv
      rw [encPair_getElem_lt1 (X, Y) hlt1]
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with h0 | h1'
      · simp [h0]
      · simp [h1']
    · by_cases heq1 : idx = 2 * m + 1
      · subst heq1
        simp only [true_or, ↓reduceIte] at hv
        rw [hv, encPair_getElem_sep1]
      · by_cases hlt2 : idx < 4 * m + 3
        · have hnot : ¬ (idx = 2 * m + 1 ∨ idx = 4 * m + 3) := by omega
          simp only [hnot, ↓reduceIte] at hv
          have hadd : 2 * m + 2 + (idx - (2 * m + 2)) = idx := by omega
          rw [encPair_getElem_lt2 (X, Y) (by omega) hlt2]
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, hadd]
          rcases hv with h0 | h1'
          · simp [h0]
          · simp [h1']
        · have heq2 : idx = 4 * m + 3 := by omega
          subst heq2
          simp only [or_true, ↓reduceIte] at hv
          rw [hv, encPair_getElem_sep2]

private theorem encPair_validChars {m : ℕ} (pair : SetPair m) (p : Fin (4 * m + 4)) :
    validPairChar m p ((encPair pair)[p.1]'(by rw [encPair_length]; exact p.2)) := by
  unfold validPairChar
  by_cases hlt1 : p.1 < 2 * m + 1
  · have hnot : ¬ (p.1 = 2 * m + 1 ∨ p.1 = 4 * m + 3) := by omega
    simp only [hnot, ↓reduceIte]
    rw [encPair_getElem_lt1 pair hlt1]
    split_ifs <;> simp
  · by_cases heq1 : p.1 = 2 * m + 1
    · simp only [heq1, true_or, ↓reduceIte]
      exact encPair_getElem_sep1 pair
    · by_cases hlt2 : p.1 < 4 * m + 3
      · have hnot : ¬ (p.1 = 2 * m + 1 ∨ p.1 = 4 * m + 3) := by omega
        simp only [hnot, ↓reduceIte]
        rw [encPair_getElem_lt2 pair (by omega) hlt2]
        split_ifs <;> simp
      · have heq2 : p.1 = 4 * m + 3 := by omega
        simp only [heq2, or_true, ↓reduceIte]
        exact encPair_getElem_sep2 pair

private theorem encPair_bit_one_iff_mem {m : ℕ} (pair : SetPair m) (u : Fin (2 * m + 1)) :
    ((encPair pair)[u.1]'(by rw [encPair_length]; omega) = 1 ↔ u ∈ pair.1) ∧
      ((encPair pair)[2 * m + 2 + u.1]'(by rw [encPair_length]; omega) = 1 ↔ u ∈ pair.2) := by
  constructor
  · rw [encPair_getElem_lt1 pair u.2]
    by_cases h : u ∈ pair.1 <;> simp [h]
  · rw [encPair_getElem_lt2 pair (by omega) (by omega)]
    have hsub : (⟨2 * m + 2 + u.1 - (2 * m + 2), by omega⟩ : Fin (2 * m + 1)) = u :=
      Fin.ext (by dsimp only; omega)
    rw [hsub]
    by_cases h : u ∈ pair.2 <;> simp [h]

/-! ### Phase membership predicates and determinism helpers -/

private def isPostState {m k : ℕ} : HSState m k → Prop
  | .post _ _ => True
  | .postHash => True
  | _ => False

private theorem isPostState_post {m k : ℕ} (i : Fin k) (p : Fin (4 * m + 4)) :
    isPostState (.post i p) := trivial

private def isPreState {m k : ℕ} : HSState m k → Prop
  | .pre _ _ => True
  | .preHash => True
  | _ => False

private theorem post_step_closed {m k : ℕ} (hk : 0 < k) {s t : HSState m k} {a : Fin 4}
    (hs : isPostState s) (ht : t ∈ (hsPNFA m k hk).step s a) : isPostState t := by
  cases s with
  | post i p =>
    simp only [hsPNFA, hsStep] at ht
    split_ifs at ht <;> simp_all [isPostState]
  | postHash =>
    simp only [hsPNFA, hsStep] at ht
    split_ifs at ht <;> simp_all [isPostState]
  | _ => exact False.elim hs

private theorem post_step_det {m k : ℕ} (hk : 0 < k) {s t₁ t₂ : HSState m k} {a : Fin 4}
    (hs : isPostState s) (h1 : t₁ ∈ (hsPNFA m k hk).step s a)
    (h2 : t₂ ∈ (hsPNFA m k hk).step s a) : t₁ = t₂ := by
  cases s with
  | post i p =>
    simp only [hsPNFA, hsStep] at h1 h2
    split_ifs at h1 h2 <;> simp_all
  | postHash =>
    simp only [hsPNFA, hsStep] at h1 h2
    split_ifs at h1 h2 <;> simp_all
  | _ => exact False.elim hs

private theorem post_pathCount_le_one {m k : ℕ} (hk : 0 < k) {s t : HSState m k}
    (hs : isPostState s) (w : List (Fin 4)) :
    pathCount (hsPNFA m k hk) s t w ≤ 1 := by
  classical
  induction w generalizing s with
  | nil =>
    rw [pathCount_nil]
    split_ifs <;> omega
  | cons a w ih =>
    rw [pathCount_cons]
    by_cases hex : ∃ u, u ∈ (hsPNFA m k hk).step s a
    · obtain ⟨u, hu⟩ := hex
      rw [Finset.sum_eq_single u]
      · simp only [hu, ↓reduceIte, one_mul]
        exact ih (post_step_closed hk hs hu)
      · intro r _ hru
        have hnot : r ∉ (hsPNFA m k hk).step s a := fun hr => hru (post_step_det hk hs hr hu)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ u) h
    · push Not at hex
      have h0 : ∑ u : HSState m k,
          (if u ∈ (hsPNFA m k hk).step s a then 1 else 0) *
            pathCount (hsPNFA m k hk) u t w = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [hex u]
      omega

/-! ### Exact characterization of `pre`, `mid`, and `post` block traversals -/

/-- Deterministically step through `pre` across a single pair `encPair pair`. -/
private theorem pre_evalFrom_encPair {m k : ℕ} (hk : 0 < k) (i : Fin k) (pair : SetPair m) :
    (hsPNFA m k hk).evalFrom {.pre i ⟨0, by omega⟩} (encPair pair) =
      {if hi : i.1 + 1 < k then .pre ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .preHash} := by
  have hstep : ∀ (p : ℕ) (hp : p ≤ 4 * m + 4),
      (hsPNFA m k hk).evalFrom {.pre i ⟨0, by omega⟩} ((encPair pair).take p) =
        if hlt : p < 4 * m + 4 then {.pre i ⟨p, hlt⟩}
        else {if hi : i.1 + 1 < k then .pre ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .preHash} := by
    intro p hp
    induction p with
    | zero => simp
    | succ p ih =>
      have hp' : p < 4 * m + 4 := by omega
      have htake : (encPair pair).take (p + 1) =
          (encPair pair).take p ++ [(encPair pair)[p]'(by rw [encPair_length]; exact hp')] := by
        rw [List.take_succ_eq_append_getElem (by rw [encPair_length]; exact hp')]
      rw [htake, NFA.evalFrom_append, ih (by omega)]
      simp only [hp', ↓reduceDIte]
      rw [NFA.evalFrom_singleton, NFA.stepSet_singleton]
      have hval := encPair_validChars pair ⟨p, hp'⟩
      change hsStep m k hk (.pre i ⟨p, hp'⟩) _ = _
      simp only [hsStep, hval, ↓reduceIte]
      by_cases hlt : p + 1 < 4 * m + 4
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        split_ifs <;> rfl
  have hfull := hstep (4 * m + 4) le_rfl
  rw [List.take_of_length_le (by rw [encPair_length])] at hfull
  simpa using hfull

private theorem post_evalFrom_encPair {m k : ℕ} (hk : 0 < k) (i : Fin k) (pair : SetPair m) :
    (hsPNFA m k hk).evalFrom {.post i ⟨0, by omega⟩} (encPair pair) =
      {if hi : i.1 + 1 < k then .post ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .postHash} := by
  have hstep : ∀ (p : ℕ) (hp : p ≤ 4 * m + 4),
      (hsPNFA m k hk).evalFrom {.post i ⟨0, by omega⟩} ((encPair pair).take p) =
        if hlt : p < 4 * m + 4 then {.post i ⟨p, hlt⟩}
        else {if hi : i.1 + 1 < k then .post ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .postHash} := by
    intro p hp
    induction p with
    | zero => simp
    | succ p ih =>
      have hp' : p < 4 * m + 4 := by omega
      have htake : (encPair pair).take (p + 1) =
          (encPair pair).take p ++ [(encPair pair)[p]'(by rw [encPair_length]; exact hp')] := by
        rw [List.take_succ_eq_append_getElem (by rw [encPair_length]; exact hp')]
      rw [htake, NFA.evalFrom_append, ih (by omega)]
      simp only [hp', ↓reduceDIte]
      rw [NFA.evalFrom_singleton, NFA.stepSet_singleton]
      have hval := encPair_validChars pair ⟨p, hp'⟩
      change hsStep m k hk (.post i ⟨p, hp'⟩) _ = _
      simp only [hsStep, hval, ↓reduceIte]
      by_cases hlt : p + 1 < 4 * m + 4
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        split_ifs <;> rfl
  have hfull := hstep (4 * m + 4) le_rfl
  rw [List.take_of_length_le (by rw [encPair_length])] at hfull
  simpa using hfull

private theorem evalFrom_flatMap_encPair_eq {m k : ℕ} (hk : 0 < k) (W : Block m k)
    (q : Fin k → HSState m k) (qEnd : HSState m k)
    (hstep : ∀ i : Fin k,
      (hsPNFA m k hk).evalFrom {q i} (encPair (W i)) =
        {if hlt : i.1 + 1 < k then q ⟨i.1 + 1, hlt⟩ else qEnd}) :
    (hsPNFA m k hk).evalFrom {q ⟨0, hk⟩} ((List.finRange k).flatMap fun i => encPair (W i)) =
      {qEnd} := by
  have hstage : ∀ (j : ℕ) (hj : j ≤ k),
      (hsPNFA m k hk).evalFrom {q ⟨0, hk⟩}
        (((List.finRange k).take j).flatMap fun i => encPair (W i)) =
        if hlt : j < k then {q ⟨j, hlt⟩} else {qEnd} := by
    intro j hj
    induction j with
    | zero => simp [hk]
    | succ j ih =>
      have hj' : j < k := by omega
      have htake : (List.finRange k).take (j + 1) =
          (List.finRange k).take j ++ [⟨j, hj'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hj'])]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, NFA.evalFrom_append, ih (by omega)]
      simp only [hj', ↓reduceDIte]
      rw [hstep ⟨j, hj'⟩]
      by_cases hlt : j + 1 < k <;> simp [hlt]
  have hfull := hstage k le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  simpa using hfull

private theorem pre_evalFrom_encBlock {m k : ℕ} (hk : 0 < k) (W : Block m k) :
    (hsPNFA m k hk).evalFrom {.pre ⟨0, hk⟩ ⟨0, by omega⟩} (encBlock W) =
      {.pre ⟨0, hk⟩ ⟨0, by omega⟩, .midWait ⟨0, hk⟩} := by
  have hfull := evalFrom_flatMap_encPair_eq hk W
    (fun i => .pre i ⟨0, by omega⟩) .preHash
    (fun i => pre_evalFrom_encPair hk i (W i))
  rw [encBlock_eq, NFA.evalFrom_append, hfull]
  simp [hsPNFA, hsStep]

private theorem post_evalFrom_encBlock {m k : ℕ} (hk : 0 < k) (W : Block m k) :
    (hsPNFA m k hk).evalFrom {.post ⟨0, hk⟩ ⟨0, by omega⟩} (encBlock W) =
      {.post ⟨0, hk⟩ ⟨0, by omega⟩} := by
  have hfull := evalFrom_flatMap_encPair_eq hk W
    (fun i => .post i ⟨0, by omega⟩) .postHash
    (fun i => post_evalFrom_encPair hk i (W i))
  rw [encBlock_eq, NFA.evalFrom_append, hfull]
  simp [hsPNFA, hsStep]

private theorem mid_evalFrom_encPair_of_mem_inter {m k : ℕ} (hk : 0 < k) (i : Fin k)
    (pair : SetPair m) (u : Fin (2 * m + 1)) (hu1 : u ∈ pair.1) (hu2 : u ∈ pair.2) :
    (if hi : i.1 + 1 < k then .midWait ⟨i.1 + 1, hi⟩ else .midHash) ∈
      (hsPNFA m k hk).evalFrom {.midWait i} (encPair pair) := by
  have hbit1 : (encPair pair)[u.1]'(by rw [encPair_length]; omega) = 1 :=
    (encPair_bit_one_iff_mem pair u).1.mpr hu1
  have hbit2 : (encPair pair)[2 * m + 2 + u.1]'(by rw [encPair_length]; omega) = 1 :=
    (encPair_bit_one_iff_mem pair u).2.mpr hu2
  have hstep : ∀ (p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ 4 * m + 4),
      (if hlt : p < 4 * m + 4 then .midRun i u ⟨p, hlt⟩
       else if hi : i.1 + 1 < k then .midWait ⟨i.1 + 1, hi⟩ else .midHash) ∈
      (hsPNFA m k hk).evalFrom {.midWait i} ((encPair pair).take p) := by
    intro p hp1 hp
    induction p, hp1 using Nat.le_induction with
    | base =>
      have h0lt : 0 < (encPair pair).length := by rw [encPair_length]; omega
      have htake : (encPair pair).take 1 = [(encPair pair)[0]'h0lt] := by
        rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt]
        rfl
      rw [htake, NFA.evalFrom_singleton, NFA.stepSet_singleton]
      have hval0 := encPair_validChars pair ⟨0, by omega⟩
      have h01 : (encPair pair)[0]'h0lt = 0 ∨ (encPair pair)[0]'h0lt = 1 := by
        simpa [validPairChar] using hval0
      have hlt1 : 1 < 4 * m + 4 := by omega
      simp only [hlt1, ↓reduceDIte]
      change _ ∈ hsStep m k hk (.midWait i) _
      simp only [hsStep, h01, ↓reduceIte, Set.mem_ofPred_eq]
      refine ⟨u, fun hu0 => ?_, rfl⟩
      simpa [hu0] using hbit1
    | succ p hp1 ih =>
      have hp' : p < 4 * m + 4 := by omega
      have htake : (encPair pair).take (p + 1) =
          (encPair pair).take p ++ [(encPair pair)[p]'(by rw [encPair_length]; exact hp')] := by
        rw [List.take_succ_eq_append_getElem (by rw [encPair_length]; exact hp')]
      rw [htake, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      refine ⟨.midRun i u ⟨p, hp'⟩, by simpa [hp'] using ih (by omega), ?_⟩
      rw [NFA.evalFrom_singleton, NFA.stepSet_singleton]
      have hp0 : p ≠ 0 := by omega
      have hmid : validMidChar m u ⟨p, hp'⟩
          ((encPair pair)[p]'(by rw [encPair_length]; exact hp')) := by
        refine ⟨encPair_validChars pair ⟨p, hp'⟩, ?_⟩
        rintro (heq | heq)
        · subst heq; exact hbit1
        · subst heq; exact hbit2
      change _ ∈ hsStep m k hk (.midRun i u ⟨p, hp'⟩) _
      simp only [hsStep, hp0, ↓reduceIte, hmid]
      by_cases hlt : p + 1 < 4 * m + 4
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        split_ifs <;> simp
  have hfull := hstep (4 * m + 4) (by omega) le_rfl
  rw [List.take_of_length_le (by rw [encPair_length])] at hfull
  simpa using hfull

private theorem mid_evalFrom_encBlock_of_isGood {m k : ℕ} (hk : 0 < k) {W : Block m k}
    (hgood : IsGoodBlock W) :
    .post ⟨0, hk⟩ ⟨0, by omega⟩ ∈
      (hsPNFA m k hk).evalFrom {.midWait ⟨0, hk⟩} (encBlock W) := by
  have hstage : ∀ (j : ℕ) (hj : j ≤ k),
      (if hlt : j < k then .midWait ⟨j, hlt⟩ else .midHash) ∈
      (hsPNFA m k hk).evalFrom {.midWait ⟨0, hk⟩}
        (((List.finRange k).take j).flatMap fun i => encPair (W i)) := by
    intro j hj
    induction j with
    | zero => simp [hk]
    | succ j ih =>
      have hj' : j < k := by omega
      have htake : (List.finRange k).take (j + 1) =
          (List.finRange k).take j ++ [⟨j, hj'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hj'])]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, NFA.evalFrom_append,
        NFA.mem_evalFrom_iff_exists]
      refine ⟨.midWait ⟨j, hj'⟩, by simpa [hj'] using ih (by omega), ?_⟩
      have hndisj := (isGoodBlock_iff.mp hgood) ⟨j, hj'⟩
      rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨u, hu1, hu2⟩ := hndisj
      exact mid_evalFrom_encPair_of_mem_inter hk ⟨j, hj'⟩ (W ⟨j, hj'⟩) u hu1 hu2
  have hfull := hstage k le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  rw [encBlock_eq, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  refine ⟨.midHash, by simpa using hfull, ?_⟩
  simp [hsPNFA, hsStep]

/-! ### Reverse direction (`accepts ⊆ hsLanguage`) and linear ambiguity bound -/

/-- Generic step-by-step decoding of a deterministic chain of length `4 * m + 4`. -/
private theorem chain_pair_split {m k : ℕ} (hk : 0 < k)
    (state : Fin (4 * m + 4) → HSState m k)
    (exit : HSState m k)
    (pred : Fin (4 * m + 4) → Fin 4 → Prop)
    (pMin : ℕ)
    (hstep_eq : ∀ (p : Fin (4 * m + 4)) (a : Fin 4) (s' : HSState m k),
      pMin ≤ p.1 → s' ∈ (hsPNFA m k hk).step (state p) a →
      pred p a ∧ s' = if hlt : p.1 + 1 < 4 * m + 4 then state ⟨p.1 + 1, hlt⟩ else exit) :
    ∀ (d p : ℕ) (_hpMin : pMin ≤ p) (hp : p < 4 * m + 4) (hd : 4 * m + 4 - p = d)
      (w : List (Fin 4)) (t : HSState m k),
      Nonempty ((hsPNFA m k hk).Path (state ⟨p, hp⟩) t w) →
      (∃ hlt : w.length < d, t = state ⟨p + w.length, by omega⟩) ∨
        ∃ (w₁ w₂ : List (Fin 4)) (hw₁len : w₁.length = d),
          w = w₁ ++ w₂ ∧
          (∀ j (hj : j < d), pred ⟨p + j, by omega⟩ (w₁[j]'(by omega))) ∧
          Nonempty ((hsPNFA m k hk).Path exit t w₂) := by
  intro d
  induction d with
  | zero => intro p _ hp hd; omega
  | succ d ih =>
    intro p hpMin hp hd w t ⟨path⟩
    cases path with
    | nil _ =>
      left
      exact ⟨by simp, rfl⟩
    | cons s' _ _ a x hstep path' =>
      obtain ⟨hval, hs'⟩ := hstep_eq ⟨p, hp⟩ a s' hpMin hstep
      by_cases hlt : p + 1 < 4 * m + 4
      · simp only [hlt, ↓reduceDIte] at hs'
        subst hs'
        rcases ih (p + 1) (by omega) hlt (by omega) x t ⟨path'⟩ with
          ⟨hxlt, hteq⟩ | ⟨w₁, w₂, hw₁len, rfl, hw₁val, hpath₂⟩
        · left
          refine ⟨by simp; omega, ?_⟩
          rw [hteq]
          congr 1; apply Fin.ext; simp; omega
        · right
          refine ⟨a :: w₁, w₂, by simp [hw₁len], rfl, fun j hj => ?_, hpath₂⟩
          cases j with
          | zero => simpa using hval
          | succ j' =>
            have hv := hw₁val j' (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hv
      · simp only [hlt, ↓reduceDIte] at hs'
        subst hs'
        have hd0 : d = 0 := by omega
        right
        refine ⟨[a], x, by simp [hd0], rfl, fun j hj => ?_, ⟨path'⟩⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hval

private theorem pre_pair_split {m k : ℕ} (hk : 0 < k) (i : Fin k)
    (w : List (Fin 4)) (t : HSState m k)
    (hpath : Nonempty ((hsPNFA m k hk).Path (.pre i ⟨0, by omega⟩) t w)) :
    (∃ hlt : w.length < 4 * m + 4, t = .pre i ⟨w.length, hlt⟩) ∨
      ∃ (w₁ w₂ : List (Fin 4)) (hw₁len : w₁.length = 4 * m + 4),
        w = w₁ ++ w₂ ∧
        (∀ j (hj : j < 4 * m + 4), validPairChar m ⟨j, hj⟩ (w₁[j]'(by omega))) ∧
        Nonempty ((hsPNFA m k hk).Path
          (if hi : i.1 + 1 < k then .pre ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .preHash) t w₂) := by
  have h := chain_pair_split hk (HSState.pre i)
    (if hi : i.1 + 1 < k then .pre ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .preHash)
    (validPairChar m) 0
    (fun p a s' _ hs => by
      simp only [hsPNFA, hsStep] at hs
      split_ifs at hs with hval hlt hi
      · exact ⟨hval, by simpa [hlt] using hs⟩
      · exact ⟨hval, by simpa [hlt, hi] using hs⟩
      · exact ⟨hval, by simpa [hlt, hi] using hs⟩
      · exact False.elim hs)
    (4 * m + 4) 0 le_rfl (by omega) (by omega) w t hpath
  simpa using h

private theorem post_pair_split {m k : ℕ} (hk : 0 < k) (i : Fin k)
    (w : List (Fin 4)) (t : HSState m k)
    (hpath : Nonempty ((hsPNFA m k hk).Path (.post i ⟨0, by omega⟩) t w)) :
    (∃ hlt : w.length < 4 * m + 4, t = .post i ⟨w.length, hlt⟩) ∨
      ∃ (w₁ w₂ : List (Fin 4)) (hw₁len : w₁.length = 4 * m + 4),
        w = w₁ ++ w₂ ∧
        (∀ j (hj : j < 4 * m + 4), validPairChar m ⟨j, hj⟩ (w₁[j]'(by omega))) ∧
        Nonempty ((hsPNFA m k hk).Path
          (if hi : i.1 + 1 < k then .post ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .postHash) t w₂) := by
  have h := chain_pair_split hk (HSState.post i)
    (if hi : i.1 + 1 < k then .post ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩ else .postHash)
    (validPairChar m) 0
    (fun p a s' _ hs => by
      simp only [hsPNFA, hsStep] at hs
      split_ifs at hs with hval hlt hi
      · exact ⟨hval, by simpa [hlt] using hs⟩
      · exact ⟨hval, by simpa [hlt, hi] using hs⟩
      · exact ⟨hval, by simpa [hlt, hi] using hs⟩
      · exact False.elim hs)
    (4 * m + 4) 0 le_rfl (by omega) (by omega) w t hpath
  simpa using h

private theorem midRun_pair_split {m k : ℕ} (hk : 0 < k) (i : Fin k) (u : Fin (2 * m + 1))
    (w : List (Fin 4)) (t : HSState m k)
    (hpath : Nonempty ((hsPNFA m k hk).Path (.midRun i u ⟨1, by omega⟩) t w)) :
    (∃ hlt : w.length < 4 * m + 3, t = .midRun i u ⟨1 + w.length, by omega⟩) ∨
      ∃ (w₁ w₂ : List (Fin 4)) (hw₁len : w₁.length = 4 * m + 3),
        w = w₁ ++ w₂ ∧
        (∀ j (hj : j < 4 * m + 3), validMidChar m u ⟨1 + j, by omega⟩ (w₁[j]'(by omega))) ∧
        Nonempty ((hsPNFA m k hk).Path
          (if hi : i.1 + 1 < k then .midWait ⟨i.1 + 1, hi⟩ else .midHash) t w₂) := by
  exact chain_pair_split hk (HSState.midRun i u)
    (if hi : i.1 + 1 < k then .midWait ⟨i.1 + 1, hi⟩ else .midHash)
    (validMidChar m u) 1
    (fun p a s' hp1 hs => by
      have hp0 : p.1 ≠ 0 := by omega
      simp only [hsPNFA, hsStep, hp0, ↓reduceIte] at hs
      split_ifs at hs with hval hlt hi
      · exact ⟨hval, by simpa [hlt] using hs⟩
      · exact ⟨hval, by simpa [hlt, hi] using hs⟩
      · exact ⟨hval, by simpa [hlt, hi] using hs⟩
      · exact False.elim hs)
    (4 * m + 3) 1 le_rfl (by omega) (by omega) w t hpath

/-- Any path from `midWait i` to a non-`midRun i` state consumes a single intersecting `encPair`. -/
private theorem midWait_pair_decode {m k : ℕ} (hk : 0 < k) (i : Fin k)
    {w : List (Fin 4)} {t : HSState m k} (ht_post : isPostState t)
    (hpath : Nonempty ((hsPNFA m k hk).Path (.midWait i) t w)) :
    ∃ (pair : SetPair m) (w₂ : List (Fin 4)),
      ¬ Disjoint pair.1 pair.2 ∧ w = encPair pair ++ w₂ ∧
        Nonempty ((hsPNFA m k hk).Path
          (if hi : i.1 + 1 < k then .midWait ⟨i.1 + 1, hi⟩ else .midHash) t w₂) := by
  obtain ⟨path⟩ := hpath
  cases path with
  | nil _ => exact False.elim ht_post
  | cons s' _ _ a x hstep path' =>
    simp only [hsPNFA, hsStep] at hstep
    split_ifs at hstep with ha01
    · obtain ⟨u, hu0, rfl⟩ := hstep
      rcases midRun_pair_split hk i u x t ⟨path'⟩ with
        ⟨_, rfl⟩ | ⟨w₁, w₂, hw₁len, rfl, hw₁val, hpath₂⟩
      · exact False.elim ht_post
      · have hlen : (a :: w₁).length = 4 * m + 4 := by simp [hw₁len]
        have hvalid : ∀ p : Fin (4 * m + 4), validPairChar m p ((a :: w₁)[p.1]'(by omega)) := by
          intro p
          rcases p with ⟨_ | p', hp⟩
          · simp only [List.getElem_cons_zero, validPairChar]
            simp [ha01]
          · have hv := (hw₁val p' (by omega)).1
            simpa [Nat.add_comm 1 p'] using hv
        obtain ⟨pair, hpair⟩ := exists_encPair_of_validChars hlen hvalid
        have hu1 : u ∈ pair.1 := by
          rw [← (encPair_bit_one_iff_mem pair u).1]
          have hget : (encPair pair)[u.1]'(by rw [encPair_length]; omega) =
              (a :: w₁)[u.1]'(by omega) := by simp [← hpair]
          rw [hget]
          rcases u with ⟨_ | u', hu'⟩
          · exact hu0 rfl
          · have hv := (hw₁val u' (by omega)).2 (Or.inl (by dsimp only; omega))
            exact hv
        have hu2 : u ∈ pair.2 := by
          rw [← (encPair_bit_one_iff_mem pair u).2]
          have hget : (encPair pair)[2 * m + 2 + u.1]'(by rw [encPair_length]; omega) =
              (a :: w₁)[2 * m + 2 + u.1]'(by omega) := by simp [← hpair]
          rw [hget]
          have hv := (hw₁val (2 * m + 1 + u.1) (by omega)).2 (Or.inr (by dsimp only; omega))
          have hidx : 2 * m + 2 + u.1 = (2 * m + 1 + u.1) + 1 := by omega
          simp only [hidx, List.getElem_cons_succ]
          exact hv
        refine ⟨pair, w₂, Finset.not_disjoint_iff.mpr ⟨u, hu1, hu2⟩, ?_, hpath₂⟩
        rw [← List.cons_append, hpair]
    · exact False.elim hstep

/-- Any path from `midWait ⟨0, hk⟩` to a post-state consumes a single GOOD block `encBlock W`
and arrives at `post ⟨0, hk⟩ 0`. -/
private theorem mid_block_decode {m k : ℕ} (hk : 0 < k) {w : List (Fin 4)} {t : HSState m k}
    (ht_post : isPostState t)
    (hpath : Nonempty ((hsPNFA m k hk).Path (.midWait ⟨0, hk⟩) t w)) :
    ∃ (W : Block m k) (w₂ : List (Fin 4)),
      IsGoodBlock W ∧ w = encBlock W ++ w₂ ∧
        Nonempty ((hsPNFA m k hk).Path (.post ⟨0, hk⟩ ⟨0, by omega⟩) t w₂) := by
  have hiter : ∀ (r : ℕ) (i : ℕ) (hi : i + r = k) (w' : List (Fin 4)),
      Nonempty ((hsPNFA m k hk).Path
        (if hlt : i < k then .midWait ⟨i, hlt⟩ else .midHash) t w') →
      ∃ (pairs : Fin r → SetPair m) (w₂ : List (Fin 4)),
        (∀ j : Fin r, ¬ Disjoint (pairs j).1 (pairs j).2) ∧
        w' = ((List.finRange r).flatMap fun j => encPair (pairs j)) ++ [3] ++ w₂ ∧
        Nonempty ((hsPNFA m k hk).Path (.post ⟨0, hk⟩ ⟨0, by omega⟩) t w₂) := by
    intro r
    induction r with
    | zero =>
      intro i hi w' ⟨path⟩
      have hnot : ¬ (i < k) := by omega
      simp only [hnot, ↓reduceDIte] at path
      cases path with
      | nil _ => exact False.elim ht_post
      | cons s' _ _ a x hstep path' =>
        simp only [hsPNFA, hsStep] at hstep
        split_ifs at hstep with ha3
        · subst ha3
          simp only [Set.mem_singleton_iff] at hstep
          subst hstep
          refine ⟨Fin.elim0, x, fun j => Fin.elim0 j, ?_, ⟨path'⟩⟩
          simp
        · exact False.elim hstep
    | succ r ih =>
      intro i hi w' hpath'
      have hlt : i < k := by omega
      simp only [hlt, ↓reduceDIte] at hpath'
      obtain ⟨pair, w_rest, hndisj, rfl, hpath_rest⟩ :=
        midWait_pair_decode hk ⟨i, hlt⟩ ht_post hpath'
      obtain ⟨pairs_rest, w₂, hndisj_rest, hw_rest, hpath₂⟩ :=
        ih (i + 1) (by omega) w_rest hpath_rest
      let pairs : Fin (r + 1) → SetPair m := Fin.cons pair pairs_rest
      refine ⟨pairs, w₂, fun j => Fin.cases hndisj hndisj_rest j, ?_, hpath₂⟩
      rw [hw_rest, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp [pairs, List.append_assoc]
  obtain ⟨pairs, w₂, hndisj, hw, hpath₂⟩ := hiter k 0 (by omega) w (by simpa [hk] using hpath)
  refine ⟨pairs, w₂, isGoodBlock_iff.mpr hndisj, ?_, hpath₂⟩
  rw [hw, encBlock_eq, List.append_assoc]

/-- Any path from `post ⟨0, hk⟩ 0` to `post ⟨0, hk⟩ 0` is `encBlocks Ws` for some list `Ws`. -/
private theorem post_blocks_decode {m k : ℕ} (hk : 0 < k) :
    ∀ (n : ℕ) (w : List (Fin 4)), w.length ≤ n →
      Nonempty ((hsPNFA m k hk).Path
        (.post ⟨0, hk⟩ ⟨0, by omega⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w) →
      ∃ Ws : List (Block m k), w = encBlocks Ws := by
  intro n
  induction n with
  | zero =>
    intro w hlen _
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [hw, encBlocks_nil]⟩
  | succ n ih =>
    intro w hlen ⟨path⟩
    cases path with
    | nil _ => exact ⟨[], rfl⟩
    | cons s' _ _ a x hstep path' =>
      have hiter : ∀ (r : ℕ) (i : ℕ) (hi : i + r = k) (w' : List (Fin 4)),
          Nonempty ((hsPNFA m k hk).Path
            (if hlt : i < k then .post ⟨i, hlt⟩ ⟨0, by omega⟩ else .postHash)
            (.post ⟨0, hk⟩ ⟨0, by omega⟩) w') →
          (i = 0 → w' ≠ []) →
          ∃ (pairs : Fin r → SetPair m) (w₂ : List (Fin 4)),
            w' = ((List.finRange r).flatMap fun j => encPair (pairs j)) ++ [3] ++ w₂ ∧
            Nonempty ((hsPNFA m k hk).Path
              (.post ⟨0, hk⟩ ⟨0, by omega⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w₂) := by
        intro r
        induction r with
        | zero =>
          intro i hi w' ⟨p'⟩ _
          have hnot : ¬ (i < k) := by omega
          simp only [hnot, ↓reduceDIte] at p'
          cases p' with
          | cons s'' _ _ b y hs'' p'' =>
            simp only [hsPNFA, hsStep] at hs''
            split_ifs at hs'' with hb3
            · subst hb3
              simp only [Set.mem_singleton_iff] at hs''
              subst hs''
              exact ⟨Fin.elim0, y, by simp, ⟨p''⟩⟩
            · exact False.elim hs''
        | succ r ihr =>
          intro i hi w' hp' hne0
          have hlt : i < k := by omega
          simp only [hlt, ↓reduceDIte] at hp'
          rcases post_pair_split hk ⟨i, hlt⟩ w' (.post ⟨0, hk⟩ ⟨0, by omega⟩) hp' with
            ⟨_, hteq⟩ | ⟨w₁, w_rest, hw₁len, rfl, hw₁val, hpath_rest⟩
          · have hw0 : w'.length = 0 := by
              have := congrArg (fun s => match s with | .post _ p => p.1 | _ => 0) hteq
              simpa using this.symm
            have hi0 : i = 0 := by
              have := congrArg (fun s => match s with | .post j _ => j.1 | _ => 0) hteq
              simpa using this.symm
            exact absurd (List.eq_nil_of_length_eq_zero hw0) (hne0 hi0)
          · obtain ⟨pair, hpair⟩ := exists_encPair_of_validChars hw₁len (fun p => by
              simpa using hw₁val p.1 p.2)
            obtain ⟨pairs_rest, w₂, hw_rest, hpath₂⟩ :=
              ihr (i + 1) (by omega) w_rest hpath_rest (fun h => by omega)
            refine ⟨Fin.cons pair pairs_rest, w₂, ?_, hpath₂⟩
            rw [hpair, hw_rest, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
            simp [List.append_assoc]
      obtain ⟨W, w₂, hw, hpath₂⟩ := hiter k 0 (by omega) (a :: x)
        (by simpa [hk] using (⟨NFA.Path.cons s' _ _ a x hstep path'⟩ :
          Nonempty ((hsPNFA m k hk).Path (.post ⟨0, hk⟩ ⟨0, by omega⟩)
            (.post ⟨0, hk⟩ ⟨0, by omega⟩) (a :: x))))
        (fun _ => List.cons_ne_nil a x)
      have hw₂len : w₂.length ≤ n := by
        have hlen' := congrArg List.length hw
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen' hlen
        omega
      obtain ⟨Ws, rfl⟩ := ih w₂ hw₂len hpath₂
      refine ⟨W :: Ws, ?_⟩
      rw [encBlocks_cons, encBlock_eq, hw, List.append_assoc]

/-- Any path from `pre ⟨0, hk⟩ 0` to a post-state splits at entering `midWait ⟨0, hk⟩` into
a list of prefix blocks followed by a path from `midWait ⟨0, hk⟩`. -/
private theorem pre_to_post_decode {m k : ℕ} (hk : 0 < k) :
    ∀ (n : ℕ) (w : List (Fin 4)) (t : HSState m k), w.length ≤ n → isPostState t →
      Nonempty ((hsPNFA m k hk).Path (.pre ⟨0, hk⟩ ⟨0, by omega⟩) t w) →
      ∃ (Ws : List (Block m k)) (w₂ : List (Fin 4)),
        w = encBlocks Ws ++ w₂ ∧
        Nonempty ((hsPNFA m k hk).Path (.midWait ⟨0, hk⟩) t w₂) := by
  intro n
  induction n with
  | zero =>
    intro w t hlen ht ⟨path⟩
    cases path with
    | nil _ => exact False.elim ht
    | cons _ _ _ _ _ _ _ => simp at hlen
  | succ n ih =>
    intro w t hlen ht hpath
    have hiter : ∀ (r : ℕ) (i : ℕ) (hi : i + r = k) (w' : List (Fin 4)),
        Nonempty ((hsPNFA m k hk).Path
          (if hlt : i < k then .pre ⟨i, hlt⟩ ⟨0, by omega⟩ else .preHash) t w') →
        ∃ (pairs : Fin r → SetPair m) (w₂ : List (Fin 4)),
          w' = ((List.finRange r).flatMap fun j => encPair (pairs j)) ++ [3] ++ w₂ ∧
          (Nonempty ((hsPNFA m k hk).Path (.pre ⟨0, hk⟩ ⟨0, by omega⟩) t w₂) ∨
           Nonempty ((hsPNFA m k hk).Path (.midWait ⟨0, hk⟩) t w₂)) := by
      intro r
      induction r with
      | zero =>
        intro i hi w' ⟨p'⟩
        have hnot : ¬ (i < k) := by omega
        simp only [hnot, ↓reduceDIte] at p'
        cases p' with
        | nil _ => exact False.elim ht
        | cons s'' _ _ b y hs'' p'' =>
          simp only [hsPNFA, hsStep] at hs''
          split_ifs at hs'' with hb3
          · subst hb3
            rcases hs'' with rfl | rfl
            · exact ⟨Fin.elim0, y, by simp, Or.inl ⟨p''⟩⟩
            · exact ⟨Fin.elim0, y, by simp, Or.inr ⟨p''⟩⟩
          · exact False.elim hs''
      | succ r ihr =>
        intro i hi w' hp'
        have hlt : i < k := by omega
        simp only [hlt, ↓reduceDIte] at hp'
        rcases pre_pair_split hk ⟨i, hlt⟩ w' t hp' with
          ⟨_, rfl⟩ | ⟨w₁, w_rest, hw₁len, rfl, hw₁val, hpath_rest⟩
        · exact False.elim ht
        · obtain ⟨pair, hpair⟩ := exists_encPair_of_validChars hw₁len (fun p => by
            simpa using hw₁val p.1 p.2)
          obtain ⟨pairs_rest, w₂, hw_rest, hnext⟩ := ihr (i + 1) (by omega) w_rest hpath_rest
          refine ⟨Fin.cons pair pairs_rest, w₂, ?_, hnext⟩
          rw [hpair, hw_rest, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
          simp [List.append_assoc]
    obtain ⟨W, w₂, hw, hnext⟩ := hiter k 0 (by omega) w (by simpa [hk] using hpath)
    have hw₂len : w₂.length ≤ n := by
      have hlen' := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
      omega
    rcases hnext with hpre | hmid
    · obtain ⟨Ws, w₃, rfl, hmid'⟩ := ih w₂ t hw₂len ht hpre
      refine ⟨W :: Ws, w₃, ?_, hmid'⟩
      rw [encBlocks_cons, encBlock_eq, hw]
      simp [List.append_assoc]
    · refine ⟨[W], w₂, ?_, hmid⟩
      rw [encBlocks_cons, encBlocks_nil, List.append_nil, encBlock_eq, hw]

/-- The polynomial-size NFA `hsPNFA m k hk` accepts `hsLanguage m k`. -/
theorem hsPNFA_accepts (m k : ℕ) (hk : 0 < k) :
    (hsPNFA m k hk).accepts = hsLanguage m k := by
  ext w
  rw [NFA.accepts_iff_exists_path, mem_hsLanguage_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hpath⟩
    simp only [hsPNFA, Set.mem_singleton_iff] at ht
    subst ht
    simp only [hsPNFA, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · obtain ⟨Ws₁, w₂, rfl, hmid⟩ :=
        pre_to_post_decode hk w.length w _ le_rfl (isPostState_post ⟨0, hk⟩ ⟨0, by omega⟩) hpath
      obtain ⟨W, w₃, hgood, rfl, hpost⟩ :=
        mid_block_decode hk (isPostState_post ⟨0, hk⟩ ⟨0, by omega⟩) hmid
      obtain ⟨Ws₂, rfl⟩ := post_blocks_decode hk w₃.length w₃ le_rfl hpost
      refine ⟨Ws₁ ++ [W] ++ Ws₂, ⟨W, by simp, hgood⟩, ?_⟩
      simp [encBlocks_append, encBlocks_cons, List.append_assoc]
    · obtain ⟨W, w₃, hgood, rfl, hpost⟩ :=
        mid_block_decode hk (isPostState_post ⟨0, hk⟩ ⟨0, by omega⟩) hpath
      obtain ⟨Ws₂, rfl⟩ := post_blocks_decode hk w₃.length w₃ le_rfl hpost
      refine ⟨W :: Ws₂, ⟨W, by simp, hgood⟩, ?_⟩
      simp [encBlocks_cons]
  · rintro ⟨Ws, ⟨W, hWmem, hgood⟩, rfl⟩
    obtain ⟨Ws₁, Ws₂, rfl⟩ := List.append_of_mem hWmem
    have hpre_reach : ∀ L : List (Block m k),
        .midWait ⟨0, hk⟩ ∈ (hsPNFA m k hk).evalFrom
          {.pre ⟨0, hk⟩ ⟨0, by omega⟩, .midWait ⟨0, hk⟩} (encBlocks L) := by
      intro L
      induction L with
      | nil => simp [encBlocks_nil]
      | cons B L ih =>
        have hunion : ({.pre ⟨0, hk⟩ ⟨0, by omega⟩, .midWait ⟨0, hk⟩} : Set (HSState m k)) =
            {.pre ⟨0, hk⟩ ⟨0, by omega⟩} ∪ {.midWait ⟨0, hk⟩} := by
          ext s; simp [or_comm]
        rw [encBlocks_cons, NFA.evalFrom_append, hunion, NFA.evalFrom_union]
        have hsub : {.pre ⟨0, hk⟩ ⟨0, by omega⟩, .midWait ⟨0, hk⟩} ⊆
            (hsPNFA m k hk).evalFrom {.pre ⟨0, hk⟩ ⟨0, by omega⟩} (encBlock B) ∪
              (hsPNFA m k hk).evalFrom {.midWait ⟨0, hk⟩} (encBlock B) := by
          rw [pre_evalFrom_encBlock hk B]
          exact Set.subset_union_left
        have hmono : ∀ S T : Set (HSState m k), S ⊆ T → ∀ x : List (Fin 4),
            (hsPNFA m k hk).evalFrom S x ⊆ (hsPNFA m k hk).evalFrom T x := by
          intro S T hST x q hq
          rw [NFA.mem_evalFrom_iff_exists] at hq ⊢
          obtain ⟨r, hr, hrq⟩ := hq
          exact ⟨r, hST hr, hrq⟩
        exact hmono _ _ hsub (encBlocks L) ih
    have hpost_reach : ∀ L : List (Block m k),
        .post ⟨0, hk⟩ ⟨0, by omega⟩ ∈
          (hsPNFA m k hk).evalFrom {.post ⟨0, hk⟩ ⟨0, by omega⟩} (encBlocks L) := by
      intro L
      induction L with
      | nil => simp [encBlocks_nil]
      | cons B L ih =>
        rw [encBlocks_cons, NFA.evalFrom_append, post_evalFrom_encBlock hk B]
        exact ih
    have hmem : .post ⟨0, hk⟩ ⟨0, by omega⟩ ∈
        (hsPNFA m k hk).evalFrom (hsPNFA m k hk).start (encBlocks (Ws₁ ++ W :: Ws₂)) := by
      rw [encBlocks_append, encBlocks_cons, NFA.evalFrom_append, NFA.evalFrom_append,
        NFA.mem_evalFrom_iff_exists]
      refine ⟨.post ⟨0, hk⟩ ⟨0, by omega⟩, ?_, hpost_reach Ws₂⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨.midWait ⟨0, hk⟩, hpre_reach Ws₁, mid_evalFrom_encBlock_of_isGood hk hgood⟩
    rw [NFA.mem_evalFrom_iff_exists] at hmem
    obtain ⟨s, hs, hsp⟩ := hmem
    exact ⟨s, hs, .post ⟨0, hk⟩ ⟨0, by omega⟩, rfl, NFA.mem_evalFrom_iff_nonempty_path.mp hsp⟩

/-! ## 4. Linear Ambiguity Bound (`IsPNFA (hsPNFA m k hk)`) -/

private theorem midRun_pathCount_le_one {m k : ℕ} (hk : 0 < k) (i : Fin k) (u : Fin (2 * m + 1)) :
    ∀ (d p : ℕ) (_hp1 : 1 ≤ p) (hp : p < 4 * m + 4) (_hd : 4 * m + 4 - p = d)
      (w : List (Fin 4)) (t : HSState m k),
      w.length = d →
      pathCount (hsPNFA m k hk) (.midRun i u ⟨p, hp⟩) t w ≤ 1 := by
  classical
  intro d
  induction d with
  | zero => intro p _ hp hd; omega
  | succ d ih =>
    intro p hp1 hp hd w t hwlen
    cases w with
    | nil => simp at hwlen
    | cons a x =>
      rw [pathCount_cons]
      have hp0 : p ≠ 0 := by omega
      by_cases hval : validMidChar m u ⟨p, hp⟩ a
      · by_cases hlt : p + 1 < 4 * m + 4
        · have hstep : ∀ s, s ∈ (hsPNFA m k hk).step (.midRun i u ⟨p, hp⟩) a ↔
              s = .midRun i u ⟨p + 1, hlt⟩ := by
            intro s
            simp [hsPNFA, hsStep, hp0, hval, hlt]
          simp_rw [hstep]
          rw [Finset.sum_eq_single (.midRun i u ⟨p + 1, hlt⟩)]
          · simp only [↓reduceIte, one_mul]
            exact ih (p + 1) (by omega) hlt (by omega) x t (by simp at hwlen; omega)
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hd0 : d = 0 := by omega
          have hxnil : x = [] := List.eq_nil_of_length_eq_zero (by simp at hwlen; omega)
          subst hxnil
          let nxt : HSState m k :=
            if hi : i.1 + 1 < k then .midWait ⟨i.1 + 1, hi⟩ else .midHash
          have hstep : ∀ s, s ∈ (hsPNFA m k hk).step (.midRun i u ⟨p, hp⟩) a ↔ s = nxt := by
            intro s
            simp only [hsPNFA, hsStep, hp0, ↓reduceIte, hval, hlt, ↓reduceDIte, nxt]
            split_ifs <;> simp
          simp_rw [hstep]
          rw [Finset.sum_eq_single nxt]
          · simp only [↓reduceIte, one_mul, pathCount_nil]
            split_ifs <;> omega
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∑ s : HSState m k,
            (if s ∈ (hsPNFA m k hk).step (.midRun i u ⟨p, hp⟩) a then 1 else 0) *
              pathCount (hsPNFA m k hk) s t x = 0 :=
          Finset.sum_eq_zero fun s _ => by simp [hsPNFA, hsStep, hp0, hval]
        omega

private theorem midWait_pair_pathCount_le {m k : ℕ} (hk : 0 < k) (i : Fin k)
    (w : List (Fin 4)) (hwlen : w.length = 4 * m + 4) (t : HSState m k) :
    pathCount (hsPNFA m k hk) (.midWait i) t w ≤ 2 * m + 1 := by
  classical
  cases w with
  | nil => simp at hwlen
  | cons a x =>
    rw [pathCount_cons]
    have hxlen : x.length = 4 * m + 3 := by simp at hwlen; omega
    have hsub :
        ∑ s : HSState m k,
          (if s ∈ (hsPNFA m k hk).step (.midWait i) a then 1 else 0) *
            pathCount (hsPNFA m k hk) s t x ≤
        ∑ u : Fin (2 * m + 1),
          pathCount (hsPNFA m k hk) (.midRun i u ⟨1, by omega⟩) t x := by
      let f : Fin (2 * m + 1) → HSState m k := fun u => .midRun i u ⟨1, by omega⟩
      have hfinj : Function.Injective f := by
        intro u₁ u₂ heq
        injection heq
      have hsupp : ∀ s : HSState m k, s ∉ Finset.univ.image f →
          (if s ∈ (hsPNFA m k hk).step (.midWait i) a then 1 else 0) *
            pathCount (hsPNFA m k hk) s t x = 0 := by
        intro s hs
        by_cases hmem : s ∈ (hsPNFA m k hk).step (.midWait i) a
        · simp only [hsPNFA, hsStep] at hmem
          split_ifs at hmem with ha
          · obtain ⟨u, _, rfl⟩ := hmem
            exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) hs
          · exact False.elim hmem
        · simp [hmem]
      calc ∑ s : HSState m k,
            (if s ∈ (hsPNFA m k hk).step (.midWait i) a then 1 else 0) *
              pathCount (hsPNFA m k hk) s t x
          = ∑ s ∈ Finset.univ.image f,
              (if s ∈ (hsPNFA m k hk).step (.midWait i) a then 1 else 0) *
                pathCount (hsPNFA m k hk) s t x :=
            (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => hsupp s hs).symm
        _ = ∑ u : Fin (2 * m + 1),
              (if f u ∈ (hsPNFA m k hk).step (.midWait i) a then 1 else 0) *
                pathCount (hsPNFA m k hk) (f u) t x :=
            Finset.sum_image fun u₁ _ u₂ _ h => hfinj h
        _ ≤ ∑ u : Fin (2 * m + 1), pathCount (hsPNFA m k hk) (f u) t x :=
            Finset.sum_le_sum fun u _ => by split_ifs <;> omega
    calc ∑ s : HSState m k,
          (if s ∈ (hsPNFA m k hk).step (.midWait i) a then 1 else 0) *
            pathCount (hsPNFA m k hk) s t x
        ≤ ∑ u : Fin (2 * m + 1), pathCount (hsPNFA m k hk) (.midRun i u ⟨1, by omega⟩) t x := hsub
      _ ≤ ∑ _u : Fin (2 * m + 1), 1 := Finset.sum_le_sum fun u _ =>
          midRun_pathCount_le_one hk i u (4 * m + 3) 1 le_rfl (by omega) (by omega) x t hxlen
      _ = 2 * m + 1 := by simp

private theorem midWait_to_post_pathCount_le {m k : ℕ} (hk : 0 < k) (w : List (Fin 4)) :
    pathCount (hsPNFA m k hk) (.midWait ⟨0, hk⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w ≤
      (2 * m + 1) ^ k := by
  classical
  have hiter : ∀ (r : ℕ) (i : ℕ) (hi : i + r = k) (w' : List (Fin 4)),
      pathCount (hsPNFA m k hk)
        (if hlt : i < k then .midWait ⟨i, hlt⟩ else .midHash)
        (.post ⟨0, hk⟩ ⟨0, by omega⟩) w' ≤ (2 * m + 1) ^ r := by
    intro r
    induction r with
    | zero =>
      intro i hi w'
      have hnot : ¬ (i < k) := by omega
      simp only [hnot, ↓reduceDIte, pow_zero]
      cases w' with
      | nil =>
        rw [pathCount_nil]
        simp
      | cons a x =>
        rw [pathCount_cons]
        by_cases ha3 : a = 3
        · have hstep : ∀ s, s ∈ (hsPNFA m k hk).step .midHash a ↔
              s = .post ⟨0, hk⟩ ⟨0, by omega⟩ := by
            intro s; simp [hsPNFA, hsStep, ha3]
          simp_rw [hstep]
          rw [Finset.sum_eq_single (.post ⟨0, hk⟩ ⟨0, by omega⟩)]
          · simp only [↓reduceIte, one_mul]
            exact post_pathCount_le_one hk (isPostState_post ⟨0, hk⟩ ⟨0, by omega⟩) x
          · intro s _ hs; simp only [hs, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : ∑ s : HSState m k,
              (if s ∈ (hsPNFA m k hk).step .midHash a then 1 else 0) *
                pathCount (hsPNFA m k hk) s (.post ⟨0, hk⟩ ⟨0, by omega⟩) x = 0 :=
            Finset.sum_eq_zero fun s _ => by simp [hsPNFA, hsStep, ha3]
          omega
    | succ r ih =>
      intro i hi w'
      have hlt : i < k := by omega
      simp only [hlt, ↓reduceDIte]
      by_cases hlen : 4 * m + 4 ≤ w'.length
      · let w₁ := w'.take (4 * m + 4)
        let w₂ := w'.drop (4 * m + 4)
        have hsplit : w' = w₁ ++ w₂ := (List.take_append_drop _ _).symm
        rw [hsplit, pathCount_append]
        let nxt : HSState m k :=
          if hi' : i + 1 < k then .midWait ⟨i + 1, hi'⟩ else .midHash
        have huniq : ∀ s : HSState m k, s ≠ nxt →
            pathCount (hsPNFA m k hk) (.midWait ⟨i, hlt⟩) s w₁ = 0 := by
          intro s hsne
          by_contra hne0
          obtain ⟨path⟩ := (pathCount_pos_iff_nonempty _ _ _ _).mp (Nat.pos_of_ne_zero hne0)
          have hw₁len : w₁.length = 4 * m + 4 := List.length_take_of_le hlen
          obtain ⟨a, x, hax⟩ := List.exists_cons_of_ne_nil (show w₁ ≠ [] by
            intro h; simp [h] at hw₁len)
          rw [hax] at path hw₁len
          cases path with
          | cons s' _ _ a x hstep path' =>
            simp only [hsPNFA, hsStep] at hstep
            split_ifs at hstep with ha01
            · obtain ⟨u, _, rfl⟩ := hstep
              have hxlen : x.length = 4 * m + 3 := by simp at hw₁len; omega
              rcases midRun_pair_split hk ⟨i, hlt⟩ u x s ⟨path'⟩ with
                ⟨hxlt, _⟩ | ⟨x₁, x₂, hx₁len, hx, _, ⟨p₂⟩⟩
              · omega
              · have hx₂len : x₂.length = 0 := by
                  have := congrArg List.length hx
                  simp [hx₁len] at this
                  omega
                have hx₂ : x₂ = [] := List.eq_nil_of_length_eq_zero hx₂len
                subst hx₂
                cases p₂ with
                | nil _ => exact hsne rfl
            · exact False.elim hstep
        rw [Finset.sum_eq_single nxt]
        · rw [pow_succ']
          exact Nat.mul_le_mul
            (midWait_pair_pathCount_le hk ⟨i, hlt⟩ w₁ (List.length_take_of_le hlen) nxt)
            (ih (i + 1) (by omega) w₂)
        · intro s _ hsne
          rw [huniq s hsne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ nxt) h
      · have h0 : pathCount (hsPNFA m k hk) (.midWait ⟨i, hlt⟩)
            (.post ⟨0, hk⟩ ⟨0, by omega⟩) w' = 0 := by
          by_contra hne
          obtain ⟨pair, w₂, _, hw, _⟩ :=
            midWait_pair_decode hk ⟨i, hlt⟩ (isPostState_post ⟨0, hk⟩ ⟨0, by omega⟩)
              ((pathCount_pos_iff_nonempty _ _ _ _).mp (Nat.pos_of_ne_zero hne))
          have := congrArg List.length hw
          simp [encPair_length] at this
          omega
        rw [h0]
        exact Nat.zero_le _
  simpa [hk] using hiter k 0 (by omega) w

/-- Exact bound on paths from `pre ⟨0, hk⟩ 0` to `post ⟨0, hk⟩ 0`: at most `w.length * (2m+1)^k`. -/
private theorem pre_to_post_pathCount_le {m k : ℕ} (hk : 0 < k) (w : List (Fin 4)) :
    pathCount (hsPNFA m k hk) (.pre ⟨0, hk⟩ ⟨0, by omega⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w ≤
      w.length * (2 * m + 1) ^ k := by
  classical
  have hgen : ∀ (x : List (Fin 4)) (s : HSState m k), isPreState s →
      pathCount (hsPNFA m k hk) s (.post ⟨0, hk⟩ ⟨0, by omega⟩) x ≤
        x.length * (2 * m + 1) ^ k := by
    intro x
    induction x with
    | nil =>
      intro s hs
      rw [pathCount_nil]
      have hne : s ≠ .post ⟨0, hk⟩ ⟨0, by omega⟩ := by
        intro h; subst h; exact hs
      simp only [hne, ↓reduceIte, List.length_nil, zero_mul, le_refl]
    | cons a x ih =>
      intro s hs
      rw [pathCount_cons]
      have hlen : (a :: x).length * (2 * m + 1) ^ k =
          x.length * (2 * m + 1) ^ k + (2 * m + 1) ^ k := by
        simp [Nat.add_one_mul]
      rw [hlen]
      cases s with
      | pre i p =>
        by_cases hval : validPairChar m p a
        · let nxt : HSState m k :=
            if hp : p.1 + 1 < 4 * m + 4 then .pre i ⟨p.1 + 1, hp⟩
            else if hi : i.1 + 1 < k then .pre ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩
            else .preHash
          have hnxt_pre : isPreState nxt := by
            dsimp only [nxt]
            split_ifs <;> trivial
          have hstep : ∀ r, r ∈ (hsPNFA m k hk).step (.pre i p) a ↔ r = nxt := by
            intro r
            simp only [hsPNFA, hsStep, hval, ↓reduceIte, nxt]
            split_ifs <;> simp
          simp_rw [hstep]
          rw [Finset.sum_eq_single nxt]
          · simp only [↓reduceIte, one_mul]
            exact le_trans (ih nxt hnxt_pre) (Nat.le_add_right _ _)
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ nxt) h
        · have h0 : ∑ r : HSState m k,
              (if r ∈ (hsPNFA m k hk).step (.pre i p) a then 1 else 0) *
                pathCount (hsPNFA m k hk) r (.post ⟨0, hk⟩ ⟨0, by omega⟩) x = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [hsPNFA, hsStep, hval]
          omega
      | preHash =>
        by_cases ha3 : a = 3
        · have hstep : ∀ r, r ∈ (hsPNFA m k hk).step .preHash a ↔
              r = .pre ⟨0, hk⟩ ⟨0, by omega⟩ ∨ r = .midWait ⟨0, hk⟩ := by
            intro r; simp [hsPNFA, hsStep, ha3]
          have hne : HSState.pre (m := m) ⟨0, hk⟩ ⟨0, by omega⟩ ≠ HSState.midWait ⟨0, hk⟩ := by
            intro h; cases h
          have hsum :
              ∑ r : HSState m k,
                (if r ∈ (hsPNFA m k hk).step .preHash a then 1 else 0) *
                  pathCount (hsPNFA m k hk) r (.post ⟨0, hk⟩ ⟨0, by omega⟩) x =
              pathCount (hsPNFA m k hk) (.pre ⟨0, hk⟩ ⟨0, by omega⟩)
                  (.post ⟨0, hk⟩ ⟨0, by omega⟩) x +
                pathCount (hsPNFA m k hk) (.midWait ⟨0, hk⟩)
                  (.post ⟨0, hk⟩ ⟨0, by omega⟩) x := by
            rw [← Finset.sum_subset (Finset.subset_univ ({.pre ⟨0, hk⟩ ⟨0, by omega⟩,
              .midWait ⟨0, hk⟩} : Finset (HSState m k)))]
            · rw [Finset.sum_pair hne]
              simp [hstep]
            · intro r _ hr
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              have hnot : r ∉ (hsPNFA m k hk).step .preHash a := by
                rw [hstep]; tauto
              simp [hnot]
          rw [hsum]
          exact Nat.add_le_add (ih (.pre ⟨0, hk⟩ ⟨0, by omega⟩) trivial)
            (midWait_to_post_pathCount_le hk x)
        · have h0 : ∑ r : HSState m k,
              (if r ∈ (hsPNFA m k hk).step .preHash a then 1 else 0) *
                pathCount (hsPNFA m k hk) r (.post ⟨0, hk⟩ ⟨0, by omega⟩) x = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [hsPNFA, hsStep, ha3]
          omega
      | _ => exact False.elim hs
  exact hgen w (.pre ⟨0, hk⟩ ⟨0, by omega⟩) trivial

/-- `hsPNFA m k hk` is polynomially (in fact linearly) ambiguous. -/
theorem hsPNFA_isPNFA (m k : ℕ) (hk : 0 < k) : IsPNFA (hsPNFA m k hk) := by
  classical
  rw [isPNFA_iff]
  refine ⟨Polynomial.C ((2 * m + 1) ^ k) * (Polynomial.X + 1), fun w => ?_⟩
  rw [acceptingRunCount_eq_sum]
  have hstart : ∀ s, s ∈ (hsPNFA m k hk).start ↔
      s = .pre ⟨0, hk⟩ ⟨0, by omega⟩ ∨ s = .midWait ⟨0, hk⟩ := fun s => by
    simp [hsPNFA]
  have hacc : ∀ t, t ∈ (hsPNFA m k hk).accept ↔ t = .post ⟨0, hk⟩ ⟨0, by omega⟩ := fun t => by
    simp [hsPNFA]
  have hne : HSState.pre (m := m) ⟨0, hk⟩ ⟨0, by omega⟩ ≠ HSState.midWait ⟨0, hk⟩ := by
    intro h; cases h
  have hsum :
      ∑ s : HSState m k, ∑ t : HSState m k,
        (if s ∈ (hsPNFA m k hk).start then 1 else 0) *
        (if t ∈ (hsPNFA m k hk).accept then 1 else 0) *
          pathCount (hsPNFA m k hk) s t w =
      pathCount (hsPNFA m k hk) (.pre ⟨0, hk⟩ ⟨0, by omega⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w +
        pathCount (hsPNFA m k hk) (.midWait ⟨0, hk⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w := by
    have hinner : ∀ s : HSState m k,
        ∑ t : HSState m k,
          (if s ∈ (hsPNFA m k hk).start then 1 else 0) *
          (if t ∈ (hsPNFA m k hk).accept then 1 else 0) *
            pathCount (hsPNFA m k hk) s t w =
        (if s ∈ (hsPNFA m k hk).start then 1 else 0) *
          pathCount (hsPNFA m k hk) s (.post ⟨0, hk⟩ ⟨0, by omega⟩) w := by
      intro s
      rw [Finset.sum_eq_single (.post ⟨0, hk⟩ ⟨0, by omega⟩)]
      · simp [hacc]
      · intro t _ ht
        have : t ∉ (hsPNFA m k hk).accept := by rw [hacc]; exact ht
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.subset_univ ({.pre ⟨0, hk⟩ ⟨0, by omega⟩,
      .midWait ⟨0, hk⟩} : Finset (HSState m k)))]
    · rw [Finset.sum_pair hne]
      simp [hstart]
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hnot : s ∉ (hsPNFA m k hk).start := by rw [hstart]; tauto
      simp [hnot]
  rw [hsum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  have h1 := pre_to_post_pathCount_le (m := m) hk w
  have h2 := midWait_to_post_pathCount_le (m := m) hk w
  calc pathCount (hsPNFA m k hk) (.pre ⟨0, hk⟩ ⟨0, by omega⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w +
        pathCount (hsPNFA m k hk) (.midWait ⟨0, hk⟩) (.post ⟨0, hk⟩ ⟨0, by omega⟩) w
      ≤ w.length * (2 * m + 1) ^ k + (2 * m + 1) ^ k := Nat.add_le_add h1 h2
    _ = (2 * m + 1) ^ k * (w.length + 1) := by ring

end Papers.arxiv_2301_03708
