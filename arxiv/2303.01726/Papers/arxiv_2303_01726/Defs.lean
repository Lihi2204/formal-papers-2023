module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Yuto Nakashima, Shunsuke
   Inenaga, "Tight bounds for the sensitivity of CDAWGs with left-end edits", arXiv:2303.01726,
   https://arxiv.org/abs/2303.01726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.TakeDrop

/-!
# Compact Directed Acyclic Word Graphs (CDAWGs): Core Definitions

This module defines the stringology objects and CDAWG structures from Section 2 (Preliminaries)
of Fujimaru, Nakashima, and Inenaga, *Tight bounds for the sensitivity of CDAWGs with left-end
edits* (`arXiv:2303.01726`).

## Main definitions

- `substrings`: finite set $\mathsf{Substr}(T)$ of all substrings (infixes) of `T`.
- `begPos`, `endPos`: sets $\mathsf{BegPos}(u, T)$ and $\mathsf{EndPos}(u, T)$ of beginning
  and ending positions of `u` in `T`.
- `leftExts`, `rightExts`: sets of left- and right-extension characters of `u` in `T`.
- `equivL`, `equivR`, `eqClassL`, `eqClassR`, `longL`, `longR`: left- and right-equivalence
  relations $\equiv^{\mathrm{L}}_T$, $\equiv^{\mathrm{R}}_T$, their equivalence classes, and
  their unique longest representatives.
- `leftMaximal`, `rightMaximal`, `maximalSubstrings`: sets $\mathsf{LeftM}(T)$,
  $\mathsf{RightM}(T)$, and $\mathsf{M}(T) = \mathsf{LeftM}(T) \cap \mathsf{RightM}(T)$.
- `cdawgNodes`, `cdawgEdges`, `cdawgOutEdges`, `outDegree`, `cdawgSize`: the edge-labeled
  directed acyclic graph $\mathsf{CDAWG}(T) = (\mathsf{V}_T, \mathsf{E}_T)$, node out-degrees
  $\mathsf{d}_T(x)$, and edge count $\mathsf{e}(T) = |\mathsf{E}_T|$.
- `asLeftIns`, `asLeftDel`, `asLeftSub`: worst-case additive sensitivities of $\mathsf{e}$
  under left-end insertion, deletion, and substitution.
-/

public section

namespace Papers.arxiv_2303_01726

section BasicStrings

variable {α : Type*} [DecidableEq α]

/-- The finite set `Substr(T)` of all substrings (infixes) of `T`. -/
def substrings (T : List α) : Finset (List α) :=
  (T.tails.flatMap List.inits).toFinset

/-- Membership in `substrings T` is equivalent to `List.IsInfix`. -/
theorem mem_substrings {u T : List α} : u ∈ substrings T ↔ u <:+: T := by
  simp only [substrings, List.mem_toFinset, List.mem_flatMap, List.mem_tails, List.mem_inits]
  constructor
  · rintro ⟨t, ⟨p, rfl⟩, ⟨s, rfl⟩⟩
    exact ⟨p, s, by simp⟩
  · rintro ⟨p, s, rfl⟩
    exact ⟨u ++ s, ⟨p, by simp⟩, ⟨s, rfl⟩⟩

/-- The empty string is a substring of every string. -/
theorem nil_mem_substrings (T : List α) : ([] : List α) ∈ substrings T :=
  mem_substrings.mpr ⟨[], T, by simp⟩

/-- Every string is a substring of itself. -/
theorem self_mem_substrings (T : List α) : T ∈ substrings T :=
  mem_substrings.mpr List.infix_rfl

/-- The set `BegPos(u, T)` of 0-based starting positions of `u` in `T`. -/
def begPos (u T : List α) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter fun i ↦
    i + u.length ≤ T.length ∧ (T.drop i).take u.length = u

/-- The set `EndPos(u, T)` of 0-based ending boundary positions of `u` in `T`, i.e.,
`j = i + |u|` for each `i ∈ BegPos(u, T)`. -/
def endPos (u T : List α) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter fun j ↦
    u.length ≤ j ∧ (T.drop (j - u.length)).take u.length = u

/-- Membership characterization for `begPos u T`. -/
theorem mem_begPos {u T : List α} {i : ℕ} :
    i ∈ begPos u T ↔ i + u.length ≤ T.length ∧ (T.drop i).take u.length = u := by
  simp only [begPos, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨by omega, h⟩

/-- Decomposition characterization of `begPos u T`. -/
theorem mem_begPos_iff_exists {u T : List α} {i : ℕ} :
    i ∈ begPos u T ↔ ∃ p s, T = p ++ u ++ s ∧ p.length = i := by
  rw [mem_begPos]
  constructor
  · rintro ⟨hle, htake⟩
    refine ⟨T.take i, T.drop (i + u.length), ?_, by simp; omega⟩
    calc
      T = T.take i ++ T.drop i := (List.take_append_drop i T).symm
      _ = T.take i ++ ((T.drop i).take u.length ++ (T.drop i).drop u.length) := by
            rw [List.take_append_drop u.length (T.drop i)]
      _ = T.take i ++ u ++ T.drop (i + u.length) := by
            rw [htake, List.drop_drop, List.append_assoc, Nat.add_comm]
  · rintro ⟨p, s, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]

/-- Membership characterization for `endPos u T`. -/
theorem mem_endPos {u T : List α} {j : ℕ} :
    j ∈ endPos u T ↔
      u.length ≤ j ∧ j ≤ T.length ∧ (T.drop (j - u.length)).take u.length = u := by
  simp only [endPos, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h3⟩

/-- Decomposition characterization of `endPos u T`. -/
theorem mem_endPos_iff_exists {u T : List α} {j : ℕ} :
    j ∈ endPos u T ↔ ∃ p s, T = p ++ u ++ s ∧ p.length + u.length = j := by
  rw [mem_endPos]
  constructor
  · rintro ⟨hle1, hle2, htake⟩
    have hmem : j - u.length ∈ begPos u T := by
      rw [mem_begPos]
      exact ⟨by omega, htake⟩
    rcases mem_begPos_iff_exists.mp hmem with ⟨p, s, hT, hp⟩
    exact ⟨p, s, hT, by omega⟩
  · rintro ⟨p, s, rfl, rfl⟩
    have hmem : p.length ∈ begPos u (p ++ u ++ s) :=
      mem_begPos_iff_exists.mpr ⟨p, s, rfl, rfl⟩
    rw [mem_begPos] at hmem
    refine ⟨by omega, by simp, ?_⟩
    simpa only [Nat.add_sub_cancel] using hmem.2

/-- `endPos u T` is the image of `begPos u T` under translation by `u.length`. -/
theorem endPos_eq_image_begPos (u T : List α) :
    endPos u T = (begPos u T).image (· + u.length) := by
  ext j
  simp only [Finset.mem_image, mem_endPos_iff_exists, mem_begPos_iff_exists]
  constructor
  · rintro ⟨p, s, hT, rfl⟩
    exact ⟨p.length, ⟨p, s, hT, rfl⟩, rfl⟩
  · rintro ⟨i, ⟨p, s, hT, rfl⟩, rfl⟩
    exact ⟨p, s, hT, rfl⟩

/-- `|EndPos(u, T)| = |BegPos(u, T)|`. -/
theorem card_endPos_eq_card_begPos (u T : List α) :
    (endPos u T).card = (begPos u T).card := by
  rw [endPos_eq_image_begPos, Finset.card_image_of_injective]
  intro a b h
  dsimp at h
  omega

/-- `BegPos(u, T)` is nonempty iff `u` is a substring of `T`. -/
theorem begPos_nonempty_iff_isInfix {u T : List α} :
    (begPos u T).Nonempty ↔ u <:+: T := by
  constructor
  · rintro ⟨i, hi⟩
    rcases mem_begPos_iff_exists.mp hi with ⟨p, s, rfl, _⟩
    exact ⟨p, s, rfl⟩
  · rintro ⟨p, s, rfl⟩
    exact ⟨p.length, mem_begPos_iff_exists.mpr ⟨p, s, rfl, rfl⟩⟩

/-- `EndPos(u, T)` is nonempty iff `u` is a substring of `T`. -/
theorem endPos_nonempty_iff_isInfix {u T : List α} :
    (endPos u T).Nonempty ↔ u <:+: T := by
  rw [endPos_eq_image_begPos, Finset.image_nonempty, begPos_nonempty_iff_isInfix]

/-- `0 ∈ BegPos(u, T)` iff `u` is a prefix of `T`. -/
theorem zero_mem_begPos_iff_isPrefix {u T : List α} :
    0 ∈ begPos u T ↔ u <+: T := by
  rw [mem_begPos_iff_exists]
  constructor
  · rintro ⟨p, s, rfl, hp⟩
    have : p = [] := List.eq_nil_of_length_eq_zero hp
    subst this
    exact ⟨s, by simp⟩
  · rintro ⟨s, rfl⟩
    exact ⟨[], s, by simp, rfl⟩

/-- `|u| ∈ EndPos(u, T)` iff `u` is a prefix of `T`. -/
theorem length_mem_endPos_iff_isPrefix {u T : List α} :
    u.length ∈ endPos u T ↔ u <+: T := by
  rw [endPos_eq_image_begPos, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact zero_mem_begPos_iff_isPrefix.mp hi
  · intro h
    exact ⟨0, zero_mem_begPos_iff_isPrefix.mpr h, by simp⟩

/-- `|T| ∈ EndPos(u, T)` iff `u` is a suffix of `T`. -/
theorem length_mem_endPos_iff_isSuffix {u T : List α} :
    T.length ∈ endPos u T ↔ u <:+ T := by
  rw [mem_endPos_iff_exists]
  constructor
  · rintro ⟨p, s, hT, hlen⟩
    have hTlen : T.length = p.length + u.length + s.length := by
      rw [hT]; simp; omega
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs
    exact ⟨p, by simpa using hT.symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, [], by simp, by simp⟩

/-- `|T| - |u| ∈ BegPos(u, T)` (with `|u| ≤ |T|`) iff `u` is a suffix of `T`. -/
theorem sub_length_mem_begPos_iff_isSuffix {u T : List α} :
    (u.length ≤ T.length ∧ T.length - u.length ∈ begPos u T) ↔ u <:+ T := by
  rw [← length_mem_endPos_iff_isSuffix, endPos_eq_image_begPos, Finset.mem_image]
  constructor
  · rintro ⟨hle, hi⟩
    exact ⟨T.length - u.length, hi, by omega⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨by omega, by rwa [show T.length - u.length = i by omega]⟩

/-- Two substrings of equal length sharing an ending position are identical. -/
theorem eq_of_mem_endPos_of_length_eq {u v T : List α} {j : ℕ}
    (hu : j ∈ endPos u T) (hv : j ∈ endPos v T) (hlen : u.length = v.length) : u = v := by
  rw [mem_endPos] at hu hv
  rw [← hu.2.2, ← hv.2.2, hlen]

/-- Two substrings of equal length sharing a beginning position are identical. -/
theorem eq_of_mem_begPos_of_length_eq {u v T : List α} {i : ℕ}
    (hu : i ∈ begPos u T) (hv : i ∈ begPos v T) (hlen : u.length = v.length) : u = v := by
  rw [mem_begPos] at hu hv
  rw [← hu.2, ← hv.2, hlen]

/-- If `u` and `v` share an ending position with `|u| ≤ |v|`, then `u` is a suffix of `v`. -/
theorem isSuffix_of_mem_endPos {u v T : List α} {j : ℕ}
    (hu : j ∈ endPos u T) (hv : j ∈ endPos v T) (hle : u.length ≤ v.length) : u <:+ v := by
  rcases mem_endPos_iff_exists.mp hu with ⟨p₁, s₁, hT₁, hj₁⟩
  rcases mem_endPos_iff_exists.mp hv with ⟨p₂, s₂, hT₂, hj₂⟩
  have heq : (p₁ ++ u) ++ s₁ = (p₂ ++ v) ++ s₂ := hT₁.symm.trans hT₂
  have hpref : p₁ ++ u = p₂ ++ v := by
    have hlen : (p₁ ++ u).length = (p₂ ++ v).length := by simp; omega
    exact (List.append_inj heq hlen).1
  have h1 := congrArg (List.drop p₂.length) hpref
  simp only [List.drop_left] at h1
  refine ⟨p₁.drop p₂.length, ?_⟩
  rw [← h1, List.drop_append_of_le_length (by omega)]

/-- If `u` and `v` share a beginning position with `|u| ≤ |v|`, then `u` is a prefix of `v`. -/
theorem isPrefix_of_mem_begPos {u v T : List α} {i : ℕ}
    (hu : i ∈ begPos u T) (hv : i ∈ begPos v T) (hle : u.length ≤ v.length) : u <+: v := by
  rcases mem_begPos_iff_exists.mp hu with ⟨p₁, s₁, hT₁, hi₁⟩
  rcases mem_begPos_iff_exists.mp hv with ⟨p₂, s₂, hT₂, hi₂⟩
  have heq : p₁ ++ (u ++ s₁) = p₂ ++ (v ++ s₂) := by
    simpa [List.append_assoc] using hT₁.symm.trans hT₂
  have hsuf : u ++ s₁ = v ++ s₂ := (List.append_inj heq (by omega)).2
  have h1 := congrArg (List.take v.length) hsuf
  simp only [List.take_left] at h1
  refine ⟨s₁.take (v.length - u.length), ?_⟩
  rw [List.take_append] at h1
  simpa [List.take_of_length_le hle] using h1

/-- The left-extension character set `{ c | c :: u <:+: T }`. -/
def leftExts (u T : List α) : Finset α :=
  T.toFinset.filter fun c ↦ (c :: u) <:+: T

/-- The right-extension character set `{ c | u ++ [c] <:+: T }`. -/
def rightExts (u T : List α) : Finset α :=
  T.toFinset.filter fun c ↦ (u ++ [c]) <:+: T

/-- Membership in `leftExts u T` is equivalent to `(c :: u) <:+: T`. -/
theorem mem_leftExts {c : α} {u T : List α} : c ∈ leftExts u T ↔ (c :: u) <:+: T := by
  simp only [leftExts, Finset.mem_filter, List.mem_toFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨p, s, rfl⟩
    simp

/-- Membership in `rightExts u T` is equivalent to `(u ++ [c]) <:+: T`. -/
theorem mem_rightExts {c : α} {u T : List α} : c ∈ rightExts u T ↔ (u ++ [c]) <:+: T := by
  simp only [rightExts, Finset.mem_filter, List.mem_toFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨p, s, rfl⟩
    simp

/-- Left-equivalence on substrings of `T`: `u ≡^L_T v` iff `EndPos(u, T) = EndPos(v, T)`. -/
def equivL (T u v : List α) : Prop :=
  u <:+: T ∧ v <:+: T ∧ endPos u T = endPos v T

/-- Right-equivalence on substrings of `T`: `u ≡^R_T v` iff `BegPos(u, T) = BegPos(v, T)`. -/
def equivR (T u v : List α) : Prop :=
  u <:+: T ∧ v <:+: T ∧ begPos u T = begPos v T

/-- The `≡^L_T` equivalence class `[x]^L_T` of a substring `x` of `T`. -/
def eqClassL (T x : List α) : Finset (List α) :=
  (substrings T).filter fun u ↦ endPos u T = endPos x T

/-- The `≡^R_T` equivalence class `[x]^R_T` of a substring `x` of `T`. -/
def eqClassR (T x : List α) : Finset (List α) :=
  (substrings T).filter fun u ↦ begPos u T = begPos x T

/-- Membership characterization for `eqClassL T x`. -/
theorem mem_eqClassL {T x u : List α} :
    u ∈ eqClassL T x ↔ u <:+: T ∧ endPos u T = endPos x T := by
  simp [eqClassL, mem_substrings]

/-- Membership characterization for `eqClassR T x`. -/
theorem mem_eqClassR {T x u : List α} :
    u ∈ eqClassR T x ↔ u <:+: T ∧ begPos u T = begPos x T := by
  simp [eqClassR, mem_substrings]

/-- A substring belongs to its own `≡^L_T` class. -/
theorem self_mem_eqClassL {T x : List α} (hx : x <:+: T) : x ∈ eqClassL T x :=
  mem_eqClassL.mpr ⟨hx, rfl⟩

/-- A substring belongs to its own `≡^R_T` class. -/
theorem self_mem_eqClassR {T x : List α} (hx : x <:+: T) : x ∈ eqClassR T x :=
  mem_eqClassR.mpr ⟨hx, rfl⟩

/-- Two substrings have the same `≡^L_T` class iff they have the same `endPos`. -/
theorem eqClassL_eq_iff {T x y : List α} (hx : x <:+: T) :
    eqClassL T x = eqClassL T y ↔ endPos x T = endPos y T := by
  constructor
  · intro h
    have hx' : x ∈ eqClassL T y := h ▸ self_mem_eqClassL hx
    exact (mem_eqClassL.mp hx').2
  · intro h
    ext u
    simp [mem_eqClassL, h]

/-- Two substrings have the same `≡^R_T` class iff they have the same `begPos`. -/
theorem eqClassR_eq_iff {T x y : List α} (hx : x <:+: T) :
    eqClassR T x = eqClassR T y ↔ begPos x T = begPos y T := by
  constructor
  · intro h
    have hx' : x ∈ eqClassR T y := h ▸ self_mem_eqClassR hx
    exact (mem_eqClassR.mp hx').2
  · intro h
    ext u
    simp [mem_eqClassR, h]

omit [DecidableEq α] in
/-- Select the first maximum-length string from a list of strings (defaulting to `[]`). -/
def longestInList (l : List (List α)) : List α :=
  l.foldl (fun acc u ↦ if acc.length < u.length then u else acc) []

omit [DecidableEq α] in
private theorem length_le_foldl_longest (l : List (List α)) (acc : List α) :
    acc.length ≤ (l.foldl (fun a u ↦ if a.length < u.length then u else a) acc).length ∧
      ∀ u ∈ l, u.length ≤
        (l.foldl (fun a u ↦ if a.length < u.length then u else a) acc).length := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hlt
    · have ⟨h1, h2⟩ := ih hd
      exact ⟨le_trans (le_of_lt hlt) h1, fun u hu ↦ hu.elim (fun heq ↦ heq ▸ h1) (h2 u)⟩
    · have ⟨h1, h2⟩ := ih acc
      exact ⟨h1, fun u hu ↦ hu.elim (fun heq ↦ heq ▸ le_trans (by omega) h1) (h2 u)⟩

omit [DecidableEq α] in
private theorem foldl_longest_mem (l : List (List α)) (acc : List α) :
    l.foldl (fun a u ↦ if a.length < u.length then u else a) acc = acc ∨
      l.foldl (fun a u ↦ if a.length < u.length then u else a) acc ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hlt
    · rcases ih hd with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases ih acc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

omit [DecidableEq α] in
private theorem longestInList_mem {l : List (List α)} (hl : l ≠ []) :
    longestInList l ∈ l := by
  rcases foldl_longest_mem l [] with h | h
  · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil l hl
    have hlen := (length_le_foldl_longest l []).2 u hu
    rw [longestInList]
    rw [h] at hlen ⊢
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact hu0 ▸ hu
  · exact h

omit [DecidableEq α] in
private theorem length_le_longestInList {l : List (List α)} {u : List α} (hu : u ∈ l) :
    u.length ≤ (longestInList l).length :=
  (length_le_foldl_longest l []).2 u hu

/-- The unique longest member `long([x]^L_T)` of the left-equivalence class `[x]^L_T`. -/
def longL (T x : List α) : List α :=
  longestInList ((T.tails.flatMap List.inits).filter fun u ↦ endPos u T = endPos x T)

/-- The unique longest member `long([x]^R_T)` of the right-equivalence class `[x]^R_T`. -/
def longR (T x : List α) : List α :=
  longestInList ((T.tails.flatMap List.inits).filter fun u ↦ begPos u T = begPos x T)

private theorem mem_filter_eqClassL_iff {T x u : List α} :
    u ∈ ((T.tails.flatMap List.inits).filter fun v ↦ endPos v T = endPos x T) ↔
      u ∈ eqClassL T x := by
  simp only [List.mem_filter, decide_eq_true_eq, mem_eqClassL]
  have hmem : u ∈ T.tails.flatMap List.inits ↔ u <:+: T := by
    rw [← mem_substrings, substrings, List.mem_toFinset]
  rw [hmem]

private theorem mem_filter_eqClassR_iff {T x u : List α} :
    u ∈ ((T.tails.flatMap List.inits).filter fun v ↦ begPos v T = begPos x T) ↔
      u ∈ eqClassR T x := by
  simp only [List.mem_filter, decide_eq_true_eq, mem_eqClassR]
  have hmem : u ∈ T.tails.flatMap List.inits ↔ u <:+: T := by
    rw [← mem_substrings, substrings, List.mem_toFinset]
  rw [hmem]

/-- For `x <:+: T`, `longL T x` lies in `[x]^L_T`. -/
theorem longL_mem_eqClassL {T x : List α} (hx : x <:+: T) : longL T x ∈ eqClassL T x := by
  apply mem_filter_eqClassL_iff.mp
  apply longestInList_mem
  intro hnil
  have hx' := mem_filter_eqClassL_iff.mpr (self_mem_eqClassL hx)
  rw [hnil] at hx'
  exact List.not_mem_nil hx'

/-- Every member of `[x]^L_T` has length at most `|longL T x|`. -/
theorem length_le_longL {T x u : List α} (hu : u ∈ eqClassL T x) :
    u.length ≤ (longL T x).length :=
  length_le_longestInList (mem_filter_eqClassL_iff.mpr hu)

/-- Uniqueness characterization of `longL T x`. -/
theorem eq_longL_iff {T x u : List α} (hx : x <:+: T) :
    u = longL T x ↔ u ∈ eqClassL T x ∧ ∀ v ∈ eqClassL T x, v.length ≤ u.length := by
  constructor
  · rintro rfl
    exact ⟨longL_mem_eqClassL hx, fun v hv ↦ length_le_longL hv⟩
  · rintro ⟨hu, hmax⟩
    have hlong := longL_mem_eqClassL hx
    have hlen : u.length = (longL T x).length :=
      le_antisymm (length_le_longL hu) (hmax _ hlong)
    obtain ⟨j, hj⟩ := endPos_nonempty_iff_isInfix.mpr hx
    have hju : j ∈ endPos u T := (mem_eqClassL.mp hu).2.symm ▸ hj
    have hjl : j ∈ endPos (longL T x) T := (mem_eqClassL.mp hlong).2.symm ▸ hj
    exact eq_of_mem_endPos_of_length_eq hju hjl hlen

/-- If `x` and `y` have the same `endPos` in `T`, then `longL T x = longL T y`. -/
theorem longL_eq_of_endPos_eq {T x y : List α} (h : endPos x T = endPos y T) :
    longL T x = longL T y := by
  simp only [longL, h]

/-- For `x <:+: T`, `longR T x` lies in `[x]^R_T`. -/
theorem longR_mem_eqClassR {T x : List α} (hx : x <:+: T) : longR T x ∈ eqClassR T x := by
  apply mem_filter_eqClassR_iff.mp
  apply longestInList_mem
  intro hnil
  have hx' := mem_filter_eqClassR_iff.mpr (self_mem_eqClassR hx)
  rw [hnil] at hx'
  exact List.not_mem_nil hx'

/-- Every member of `[x]^R_T` has length at most `|longR T x|`. -/
theorem length_le_longR {T x u : List α} (hu : u ∈ eqClassR T x) :
    u.length ≤ (longR T x).length :=
  length_le_longestInList (mem_filter_eqClassR_iff.mpr hu)

/-- Uniqueness characterization of `longR T x`. -/
theorem eq_longR_iff {T x u : List α} (hx : x <:+: T) :
    u = longR T x ↔ u ∈ eqClassR T x ∧ ∀ v ∈ eqClassR T x, v.length ≤ u.length := by
  constructor
  · rintro rfl
    exact ⟨longR_mem_eqClassR hx, fun v hv ↦ length_le_longR hv⟩
  · rintro ⟨hu, hmax⟩
    have hlong := longR_mem_eqClassR hx
    have hlen : u.length = (longR T x).length :=
      le_antisymm (length_le_longR hu) (hmax _ hlong)
    obtain ⟨i, hi⟩ := begPos_nonempty_iff_isInfix.mpr hx
    have hiu : i ∈ begPos u T := (mem_eqClassR.mp hu).2.symm ▸ hi
    have hil : i ∈ begPos (longR T x) T := (mem_eqClassR.mp hlong).2.symm ▸ hi
    exact eq_of_mem_begPos_of_length_eq hiu hil hlen

/-- If `x` and `y` have the same `begPos` in `T`, then `longR T x = longR T y`. -/
theorem longR_eq_of_begPos_eq {T x y : List α} (h : begPos x T = begPos y T) :
    longR T x = longR T y := by
  simp only [longR, h]

/-- Every member of `[x]^L_T` is a suffix of `longL T x`. -/
theorem isSuffix_longL {T x y : List α} (hx : x <:+: T) (hy : y ∈ eqClassL T x) :
    y <:+ longL T x := by
  obtain ⟨j, hj⟩ := endPos_nonempty_iff_isInfix.mpr hx
  have hjy : j ∈ endPos y T := (mem_eqClassL.mp hy).2.symm ▸ hj
  have hjl : j ∈ endPos (longL T x) T := (mem_eqClassL.mp (longL_mem_eqClassL hx)).2.symm ▸ hj
  exact isSuffix_of_mem_endPos hjy hjl (length_le_longL hy)

/-- Every member of `[x]^R_T` is a prefix of `longR T x`. -/
theorem isPrefix_longR {T x y : List α} (hx : x <:+: T) (hy : y ∈ eqClassR T x) :
    y <+: longR T x := by
  obtain ⟨i, hi⟩ := begPos_nonempty_iff_isInfix.mpr hx
  have hiy : i ∈ begPos y T := (mem_eqClassR.mp hy).2.symm ▸ hi
  have hil : i ∈ begPos (longR T x) T := (mem_eqClassR.mp (longR_mem_eqClassR hx)).2.symm ▸ hi
  exact isPrefix_of_mem_begPos hiy hil (length_le_longR hy)

/-- `LeftM(T) = { long([x]^L_T) | x ∈ Substr(T) }`. -/
def leftMaximal (T : List α) : Finset (List α) :=
  (substrings T).image (longL T)

/-- `RightM(T) = { long([x]^R_T) | x ∈ Substr(T) }`. -/
def rightMaximal (T : List α) : Finset (List α) :=
  (substrings T).image (longR T)

/-- `M(T) = LeftM(T) ∩ RightM(T)`, the set of maximal substrings of `T`. -/
def maximalSubstrings (T : List α) : Finset (List α) :=
  leftMaximal T ∩ rightMaximal T

/-- `u ∈ LeftM(T)` iff `u <:+: T` and `u = longL T u`. -/
theorem mem_leftMaximal_iff_eq_longL {T u : List α} :
    u ∈ leftMaximal T ↔ u <:+: T ∧ u = longL T u := by
  simp only [leftMaximal, Finset.mem_image, mem_substrings]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hlong := longL_mem_eqClassL hx
    have hin : longL T x <:+: T := (mem_eqClassL.mp hlong).1
    have hend : endPos (longL T x) T = endPos x T := (mem_eqClassL.mp hlong).2
    exact ⟨hin, (longL_eq_of_endPos_eq hend).symm⟩
  · rintro ⟨hu, heq⟩
    exact ⟨u, hu, heq.symm⟩

/-- `u ∈ RightM(T)` iff `u <:+: T` and `u = longR T u`. -/
theorem mem_rightMaximal_iff_eq_longR {T u : List α} :
    u ∈ rightMaximal T ↔ u <:+: T ∧ u = longR T u := by
  simp only [rightMaximal, Finset.mem_image, mem_substrings]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hlong := longR_mem_eqClassR hx
    have hin : longR T x <:+: T := (mem_eqClassR.mp hlong).1
    have hbeg : begPos (longR T x) T = begPos x T := (mem_eqClassR.mp hlong).2
    exact ⟨hin, (longR_eq_of_begPos_eq hbeg).symm⟩
  · rintro ⟨hu, heq⟩
    exact ⟨u, hu, heq.symm⟩

/-- Extension characterization of `LeftM(T)`: `u ∈ LeftM(T)` iff `u <:+: T` and either `u <+: T`
or `u` has at least two distinct left-extension characters in `T`. -/
theorem mem_leftMaximal_iff {T u : List α} :
    u ∈ leftMaximal T ↔ u <:+: T ∧ (u <+: T ∨ 2 ≤ (leftExts u T).card) := by
  rw [mem_leftMaximal_iff_eq_longL]
  constructor
  · rintro ⟨hu, heq⟩
    refine ⟨hu, ?_⟩
    by_cases hpref : u <+: T
    · exact Or.inl hpref
    · right
      by_contra hlt
      obtain ⟨j₀, hj₀⟩ := endPos_nonempty_iff_isInfix.mpr hu
      rcases mem_endPos_iff_exists.mp hj₀ with ⟨p₀, s₀, hT₀, _⟩
      have hp₀ne : p₀ ≠ [] := by
        intro hnil
        subst hnil
        exact hpref ⟨s₀, by simpa using hT₀.symm⟩
      obtain ⟨p₀', c₀, rfl⟩ : ∃ p' c, p₀ = p' ++ [c] :=
        ⟨p₀.dropLast, p₀.getLast hp₀ne, (List.dropLast_append_getLast hp₀ne).symm⟩
      have hc₀ : c₀ ∈ leftExts u T :=
        mem_leftExts.mpr ⟨p₀', s₀, by simpa [List.append_assoc] using hT₀.symm⟩
      have huniq : ∀ c ∈ leftExts u T, c = c₀ := by
        intro c hc
        by_contra hne
        have hsub : ({c, c₀} : Finset α) ⊆ leftExts u T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (leftExts u T).card := by
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        omega
      have hend : endPos (c₀ :: u) T = endPos u T := by
        ext j
        simp only [mem_endPos_iff_exists]
        constructor
        · rintro ⟨p, s, hT, hj⟩
          exact ⟨p ++ [c₀], s, by simpa [List.append_assoc] using hT, by simp at hj ⊢; omega⟩
        · rintro ⟨p, s, hT, hj⟩
          have hpne : p ≠ [] := by
            intro hnil
            subst hnil
            exact hpref ⟨s, by simpa using hT.symm⟩
          obtain ⟨p', c, rfl⟩ : ∃ p' c, p = p' ++ [c] :=
            ⟨p.dropLast, p.getLast hpne, (List.dropLast_append_getLast hpne).symm⟩
          have hc : c ∈ leftExts u T :=
            mem_leftExts.mpr ⟨p', s, by simpa [List.append_assoc] using hT.symm⟩
          have hceq : c = c₀ := huniq c hc
          subst hceq
          exact ⟨p', s, by simpa [List.append_assoc] using hT, by simp at hj ⊢; omega⟩
      have hmem : (c₀ :: u) ∈ eqClassL T u :=
        mem_eqClassL.mpr ⟨mem_leftExts.mp hc₀, hend⟩
      have hlen := length_le_longL hmem
      rw [← heq] at hlen
      simp at hlen
      omega
  · rintro ⟨hu, hcond⟩
    refine ⟨hu, ?_⟩
    rw [eq_longL_iff hu]
    refine ⟨self_mem_eqClassL hu, fun v hv ↦ ?_⟩
    by_contra hgt
    have hlt : u.length < v.length := by omega
    obtain ⟨j₀, hj₀⟩ := endPos_nonempty_iff_isInfix.mpr hu
    have hjv : j₀ ∈ endPos v T := (mem_eqClassL.mp hv).2.symm ▸ hj₀
    have hsuf : u <:+ v := isSuffix_of_mem_endPos hj₀ hjv (le_of_lt hlt)
    rcases hsuf with ⟨αp, hαp⟩
    have hαne : αp ≠ [] := by
      intro hnil
      subst hnil
      have : u.length = v.length := by rw [← hαp]; simp
      omega
    obtain ⟨αp', c₀, rfl⟩ : ∃ p' c, αp = p' ++ [c] :=
      ⟨αp.dropLast, αp.getLast hαne, (List.dropLast_append_getLast hαne).symm⟩
    rcases hcond with hpref | htwo
    · have hj : u.length ∈ endPos u T := length_mem_endPos_iff_isPrefix.mpr hpref
      have hj' : u.length ∈ endPos v T := (mem_eqClassL.mp hv).2.symm ▸ hj
      have hle := (mem_endPos.mp hj').1
      omega
    · obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (leftExts u T).card)
      have hall : ∀ c ∈ leftExts u T, c = c₀ := by
        intro c hc
        rcases mem_leftExts.mp hc with ⟨p, s, hT⟩
        have hj : p.length + 1 + u.length ∈ endPos u T :=
          mem_endPos_iff_exists.mpr
            ⟨p ++ [c], s, by simpa [List.append_assoc] using hT.symm, by simp⟩
        have hjv' : p.length + 1 + u.length ∈ endPos v T := (mem_eqClassL.mp hv).2.symm ▸ hj
        have hjcu : p.length + 1 + u.length ∈ endPos (c :: u) T :=
          mem_endPos_iff_exists.mpr ⟨p, s, hT.symm, by simp; omega⟩
        have hjc0u : p.length + 1 + u.length ∈ endPos (c₀ :: u) T := by
          rcases mem_endPos_iff_exists.mp hjv' with ⟨p', s', hT', hlen'⟩
          refine mem_endPos_iff_exists.mpr ⟨p' ++ αp', s', ?_, ?_⟩
          · rw [hT', ← hαp]; simp [List.append_assoc]
          · have hvlen : v.length = αp'.length + 1 + u.length := by
              rw [← hαp]; simp; omega
            simp; omega
        have heq := eq_of_mem_endPos_of_length_eq hjcu hjc0u (by simp)
        exact (List.cons.inj heq).1
      exact hne ((hall c₁ hc₁).trans (hall c₂ hc₂).symm)

/-- Extension characterization of `RightM(T)`: `u ∈ RightM(T)` iff `u <:+: T` and either
`u <:+ T` or `u` has at least two distinct right-extension characters in `T`. -/
theorem mem_rightMaximal_iff {T u : List α} :
    u ∈ rightMaximal T ↔ u <:+: T ∧ (u <:+ T ∨ 2 ≤ (rightExts u T).card) := by
  rw [mem_rightMaximal_iff_eq_longR]
  constructor
  · rintro ⟨hu, heq⟩
    refine ⟨hu, ?_⟩
    by_cases hsuf : u <:+ T
    · exact Or.inl hsuf
    · right
      by_contra hlt
      obtain ⟨i₀, hi₀⟩ := begPos_nonempty_iff_isInfix.mpr hu
      rcases mem_begPos_iff_exists.mp hi₀ with ⟨p₀, s₀, hT₀, _⟩
      have hs₀ne : s₀ ≠ [] := by
        intro hnil
        subst hnil
        exact hsuf ⟨p₀, by simpa using hT₀.symm⟩
      rcases s₀ with _ | ⟨c₀, s₀'⟩
      · exact (hs₀ne rfl).elim
      have hc₀ : c₀ ∈ rightExts u T :=
        mem_rightExts.mpr ⟨p₀, s₀', by simpa [List.append_assoc] using hT₀.symm⟩
      have huniq : ∀ c ∈ rightExts u T, c = c₀ := by
        intro c hc
        by_contra hne
        have hsub : ({c, c₀} : Finset α) ⊆ rightExts u T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (rightExts u T).card := by
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        omega
      have hbeg : begPos (u ++ [c₀]) T = begPos u T := by
        ext i
        simp only [mem_begPos_iff_exists]
        constructor
        · rintro ⟨p, s, hT, hi⟩
          exact ⟨p, c₀ :: s, by simpa [List.append_assoc] using hT, hi⟩
        · rintro ⟨p, s, hT, hi⟩
          have hsne : s ≠ [] := by
            intro hnil
            subst hnil
            exact hsuf ⟨p, by simpa using hT.symm⟩
          rcases s with _ | ⟨c, s'⟩
          · exact (hsne rfl).elim
          have hc : c ∈ rightExts u T :=
            mem_rightExts.mpr ⟨p, s', by simpa [List.append_assoc] using hT.symm⟩
          have hceq : c = c₀ := huniq c hc
          subst hceq
          exact ⟨p, s', by simpa [List.append_assoc] using hT, hi⟩
      have hmem : (u ++ [c₀]) ∈ eqClassR T u :=
        mem_eqClassR.mpr ⟨mem_rightExts.mp hc₀, hbeg⟩
      have hlen := length_le_longR hmem
      rw [← heq] at hlen
      simp at hlen
      omega
  · rintro ⟨hu, hcond⟩
    refine ⟨hu, ?_⟩
    rw [eq_longR_iff hu]
    refine ⟨self_mem_eqClassR hu, fun v hv ↦ ?_⟩
    by_contra hgt
    have hlt : u.length < v.length := by omega
    obtain ⟨i₀, hi₀⟩ := begPos_nonempty_iff_isInfix.mpr hu
    have hiv : i₀ ∈ begPos v T := (mem_eqClassR.mp hv).2.symm ▸ hi₀
    have hpref : u <+: v := isPrefix_of_mem_begPos hi₀ hiv (le_of_lt hlt)
    rcases hpref with ⟨β, hβ⟩
    have hβne : β ≠ [] := by
      intro hnil
      subst hnil
      have : u.length = v.length := by rw [← hβ]; simp
      omega
    rcases β with _ | ⟨c₀, β'⟩
    · exact (hβne rfl).elim
    rcases hcond with hsuf | htwo
    · have ⟨hle, hi⟩ := sub_length_mem_begPos_iff_isSuffix.mpr hsuf
      have hi' : T.length - u.length ∈ begPos v T := (mem_eqClassR.mp hv).2.symm ▸ hi
      have hle' := (mem_begPos.mp hi').1
      omega
    · obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (rightExts u T).card)
      have hall : ∀ c ∈ rightExts u T, c = c₀ := by
        intro c hc
        rcases mem_rightExts.mp hc with ⟨p, s, hT⟩
        have hi : p.length ∈ begPos u T :=
          mem_begPos_iff_exists.mpr
            ⟨p, c :: s, by simpa [List.append_assoc] using hT.symm, rfl⟩
        have hiv' : p.length ∈ begPos v T := (mem_eqClassR.mp hv).2.symm ▸ hi
        have hiuc : p.length ∈ begPos (u ++ [c]) T :=
          mem_begPos_iff_exists.mpr ⟨p, s, hT.symm, rfl⟩
        have hiuc0 : p.length ∈ begPos (u ++ [c₀]) T := by
          rcases mem_begPos_iff_exists.mp hiv' with ⟨p', s', hT', hp'⟩
          refine mem_begPos_iff_exists.mpr ⟨p', β' ++ s', ?_, hp'⟩
          rw [hT', ← hβ]; simp [List.append_assoc]
        have heq := eq_of_mem_begPos_of_length_eq hiuc hiuc0 (by simp)
        exact (List.cons.inj (List.append_cancel_left heq)).1
      exact hne ((hall c₁ hc₁).trans (hall c₂ hc₂).symm)

/-- Membership characterization for `maximalSubstrings T = LeftM(T) ∩ RightM(T)`. -/
theorem mem_maximalSubstrings {T u : List α} :
    u ∈ maximalSubstrings T ↔ u ∈ leftMaximal T ∧ u ∈ rightMaximal T :=
  Finset.mem_inter

/-- Every maximal substring of `T` is a substring of `T`. -/
theorem isInfix_of_mem_maximalSubstrings {T u : List α} (hu : u ∈ maximalSubstrings T) :
    u <:+: T :=
  (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hu).1).1

/-- The empty string is always maximal in `T`. -/
theorem nil_mem_maximalSubstrings (T : List α) : ([] : List α) ∈ maximalSubstrings T := by
  rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
  exact ⟨⟨⟨[], T, by simp⟩, Or.inl List.nil_prefix⟩,
    ⟨⟨[], T, by simp⟩, Or.inl List.nil_suffix⟩⟩

/-- `T` itself is always maximal in `T`. -/
theorem self_mem_maximalSubstrings (T : List α) : T ∈ maximalSubstrings T := by
  rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
  exact ⟨⟨List.infix_rfl, Or.inl List.prefix_rfl⟩, ⟨List.infix_rfl, Or.inl List.suffix_rfl⟩⟩

/-- If `endPos u T = endPos v T`, then `u` and `v` have the same right-extension characters. -/
theorem rightExts_eq_of_endPos_eq {T u v : List α} (h : endPos u T = endPos v T) :
    rightExts u T = rightExts v T := by
  have hsub : ∀ x y : List α, endPos x T = endPos y T →
      ∀ c, (x ++ [c]) <:+: T → (y ++ [c]) <:+: T := by
    intro x y hxy c ⟨p, s, hT⟩
    have hj : p.length + x.length ∈ endPos x T :=
      mem_endPos_iff_exists.mpr ⟨p, c :: s, by simpa [List.append_assoc] using hT.symm, rfl⟩
    have hjy : p.length + x.length ∈ endPos y T := hxy ▸ hj
    rcases mem_endPos_iff_exists.mp hjy with ⟨p', s', hT', hlen'⟩
    have heq : (p ++ x) ++ (c :: s) = (p' ++ y) ++ s' := by
      have h1 : T = (p ++ x) ++ (c :: s) := by simpa [List.append_assoc] using hT.symm
      exact h1.symm.trans hT'
    have hlen : (p ++ x).length = (p' ++ y).length := by simp; omega
    have hs' : c :: s = s' := (List.append_inj heq hlen).2
    refine ⟨p', s, ?_⟩
    rw [← hs'] at hT'
    simpa [List.append_assoc] using hT'.symm
  ext c
  simp only [mem_rightExts]
  exact ⟨hsub u v h c, hsub v u h.symm c⟩

/-- If `endPos u T = endPos v T`, then `u <:+ T ↔ v <:+ T`. -/
theorem isSuffix_iff_of_endPos_eq {T u v : List α} (h : endPos u T = endPos v T) :
    u <:+ T ↔ v <:+ T := by
  rw [← length_mem_endPos_iff_isSuffix, ← length_mem_endPos_iff_isSuffix, h]

/-- If `endPos u T = endPos v T`, then for every string `β`,
`endPos (u ++ β) T = endPos (v ++ β) T`. -/
theorem endPos_append_eq_of_endPos_eq {T u v : List α} (h : endPos u T = endPos v T)
    (β : List α) : endPos (u ++ β) T = endPos (v ++ β) T := by
  have hsub : ∀ x y : List α, endPos x T = endPos y T →
      ∀ j, j ∈ endPos (x ++ β) T → j ∈ endPos (y ++ β) T := by
    intro x y hxy j hj
    rcases mem_endPos_iff_exists.mp hj with ⟨p, s, hT, hlen⟩
    have hjx : p.length + x.length ∈ endPos x T :=
      mem_endPos_iff_exists.mpr ⟨p, β ++ s, by simpa [List.append_assoc] using hT, rfl⟩
    have hjy : p.length + x.length ∈ endPos y T := hxy ▸ hjx
    rcases mem_endPos_iff_exists.mp hjy with ⟨p', s', hT', hlen'⟩
    have heq : (p ++ x) ++ (β ++ s) = (p' ++ y) ++ s' := by
      have h1 : T = (p ++ x) ++ (β ++ s) := by simpa [List.append_assoc] using hT
      exact h1.symm.trans hT'
    have hpx : (p ++ x).length = (p' ++ y).length := by simp; omega
    have hs' : β ++ s = s' := (List.append_inj heq hpx).2
    refine mem_endPos_iff_exists.mpr ⟨p', s, ?_, ?_⟩
    · rw [← hs'] at hT'
      simpa [List.append_assoc] using hT'
    · simp at hlen ⊢; omega
  ext j
  exact ⟨hsub u v h j, hsub v u h.symm j⟩

/-- If `x ∈ RightM(T)`, then `longL T x ∈ M(T)`. -/
theorem longL_mem_maximalSubstrings_of_mem_rightMaximal {T x : List α}
    (hx : x ∈ rightMaximal T) : longL T x ∈ maximalSubstrings T := by
  have hxinf : x <:+: T := (mem_rightMaximal_iff.mp hx).1
  have hlong := longL_mem_eqClassL hxinf
  have hlonginf : longL T x <:+: T := (mem_eqClassL.mp hlong).1
  have hend : endPos (longL T x) T = endPos x T := (mem_eqClassL.mp hlong).2
  rw [mem_maximalSubstrings]
  refine ⟨Finset.mem_image.mpr ⟨x, mem_substrings.mpr hxinf, rfl⟩, ?_⟩
  rw [mem_rightMaximal_iff]
  refine ⟨hlonginf, ?_⟩
  rcases (mem_rightMaximal_iff.mp hx).2 with hsuf | htwo
  · exact Or.inl ((isSuffix_iff_of_endPos_eq hend).mpr hsuf)
  · exact Or.inr (by rwa [rightExts_eq_of_endPos_eq hend])

/-- The node set `V_T = { [x]^L_T | x ∈ RightM(T) }` of `CDAWG(T)`. -/
def cdawgNodes (T : List α) : Finset (Finset (List α)) :=
  (rightMaximal T).image (eqClassL T)

private theorem filter_mem_eqClassL_eq {T x : List α} :
    ((T.tails.flatMap List.inits).filter fun u ↦ u ∈ eqClassL T x) =
      ((T.tails.flatMap List.inits).filter fun u ↦ endPos u T = endPos x T) := by
  apply List.filter_congr
  intro u hu
  have hinf : u <:+: T := by
    rw [← mem_substrings, substrings, List.mem_toFinset]
    exact hu
  simp [mem_eqClassL, hinf]

/-- Fact 1 (`fact:maximal_CDAWG`): one-to-one correspondence between `M(T)` and the nodes
`V_T` of `CDAWG(T)`. -/
def maximal_cdawg_equiv (T : List α) :
    { u // u ∈ maximalSubstrings T } ≃ { v // v ∈ cdawgNodes T } where
  toFun u :=
    ⟨eqClassL T u.1, Finset.mem_image.mpr ⟨u.1, (mem_maximalSubstrings.mp u.2).2, rfl⟩⟩
  invFun v :=
    ⟨longestInList ((T.tails.flatMap List.inits).filter fun u ↦ u ∈ v.1), by
      rcases Finset.mem_image.mp v.2 with ⟨x, hx, hv⟩
      rw [← hv, filter_mem_eqClassL_eq]
      exact longL_mem_maximalSubstrings_of_mem_rightMaximal hx⟩
  left_inv u := by
    apply Subtype.ext
    dsimp only
    rw [filter_mem_eqClassL_eq]
    exact (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp u.2).1).2.symm
  right_inv v := by
    apply Subtype.ext
    dsimp only
    rcases Finset.mem_image.mp v.2 with ⟨x, hx, hv⟩
    rw [← hv, filter_mem_eqClassL_eq]
    have hxinf : x <:+: T := (mem_rightMaximal_iff.mp hx).1
    have hlong := longL_mem_eqClassL hxinf
    exact (eqClassL_eq_iff (mem_eqClassL.mp hlong).1).mpr (mem_eqClassL.mp hlong).2

/-- The number of CDAWG nodes equals `|M(T)|`. -/
theorem card_cdawgNodes_eq_card_maximalSubstrings (T : List α) :
    (cdawgNodes T).card = (maximalSubstrings T).card := by
  simpa using (Fintype.card_congr (maximal_cdawg_equiv T).symm)

/-- The edge set `E_T` of `CDAWG(T)`, obtained by compacting suffix-tree edges and merging
nodes in the same `≡^L_T` equivalence class. Each edge `(v, β, w)` starts at `v = [x]^L_T`
for `x ∈ M(T)`, follows a right-extension character `c ∈ rightExts x T` to `w = longR T (x ++ [c])`
with label `β = w.drop x.length`. -/
def cdawgEdges (T : List α) : Finset (Finset (List α) × List α × Finset (List α)) :=
  (maximalSubstrings T).biUnion fun x ↦
    (rightExts x T).image fun c ↦
      let w := longR T (x ++ [c])
      (eqClassL T x, w.drop x.length, eqClassL T w)

/-- The outgoing edges from node `v` in `CDAWG(T)`. -/
def cdawgOutEdges (T : List α) (v : Finset (List α)) :
    Finset (Finset (List α) × List α × Finset (List α)) :=
  (cdawgEdges T).filter fun e ↦ e.1 = v

/-- Out-degree `d_T(x)` of a string `x` in `T`, equal to the number of distinct characters
immediately following `x` in `T` (and equal to the CDAWG out-degree of `[x]^L_T` for
`x ∈ M(T)`). -/
def outDegree (T x : List α) : ℕ :=
  (rightExts x T).card

/-- `outDegree T x` equals `(rightExts x T).card`. -/
theorem outDegree_eq_card_rightExts (T x : List α) :
    outDegree T x = (rightExts x T).card := by
  rfl

/-- The size `e(T) = |E_T|` of `CDAWG(T)` (number of edges). -/
def cdawgSize (T : List α) : ℕ :=
  (cdawgEdges T).card

/-- `cdawgSize T` equals the cardinality of `cdawgEdges T`. -/
theorem cdawgSize_eq_card_cdawgEdges (T : List α) :
    cdawgSize T = (cdawgEdges T).card := by
  rfl

/-- Relational characterization of `cdawgEdges T`: `(v, β, w) ∈ E_T` iff there exists
`x ∈ RightM(T)` with `v = [x]^L_T`, `β ≠ []`, `x ++ β ∈ RightM(T)` minimal (no proper nonempty
prefix `β'` of `β` has `x ++ β' ∈ RightM(T)`), `w = [x ++ β]^L_T`, and
`∀ y ∈ [x]^L_T, y ++ β ∈ [x ++ β]^L_T`. -/
theorem mem_cdawgEdges_iff {T : List α} {v w : Finset (List α)} {β : List α} :
    (v, β, w) ∈ cdawgEdges T ↔
      ∃ x ∈ rightMaximal T,
        v = eqClassL T x ∧
        β ≠ [] ∧
        x ++ β ∈ rightMaximal T ∧
        (∀ β', β' ≠ [] → β' <+: β → β' ≠ β → x ++ β' ∉ rightMaximal T) ∧
        w = eqClassL T (x ++ β) ∧
        (∀ y ∈ eqClassL T x, y ++ β ∈ eqClassL T (x ++ β)) := by
  simp only [cdawgEdges, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hxM, c, hc, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hxR : x ∈ rightMaximal T := (mem_maximalSubstrings.mp hxM).2
    have hxc : x ++ [c] <:+: T := mem_rightExts.mp hc
    have hlong := longR_mem_eqClassR hxc
    have hpref : x ++ [c] <+: longR T (x ++ [c]) := isPrefix_longR hxc (self_mem_eqClassR hxc)
    rcases hpref with ⟨γ, hγ⟩
    have hdrop : (longR T (x ++ [c])).drop x.length = c :: γ := by
      rw [← hγ, List.append_assoc, List.drop_left]
      rfl
    have hconcat : x ++ (longR T (x ++ [c])).drop x.length = longR T (x ++ [c]) := by
      rw [hdrop, ← hγ, List.append_assoc]; rfl
    refine ⟨x, hxR, rfl, by rw [hdrop]; simp, ?_, ?_, by rw [hconcat], ?_⟩
    · rw [hconcat]
      exact Finset.mem_image.mpr ⟨x ++ [c], mem_substrings.mpr hxc, rfl⟩
    · intro β' hβ'ne hβ'pref hβ'neq hR
      rw [hdrop] at hβ'pref hβ'neq
      rcases β' with _ | ⟨c', β''⟩
      · exact hβ'ne rfl
      have hcc' : c' = c := by
        rcases hβ'pref with ⟨t, ht⟩
        exact (List.cons.inj ht).1
      subst c'
      have hsub1 : begPos (longR T (x ++ [c])) T ⊆ begPos (x ++ c :: β'') T := by
        intro i hi
        rcases mem_begPos_iff_exists.mp hi with ⟨p, s, hT, rfl⟩
        rcases hβ'pref with ⟨t, ht⟩
        refine mem_begPos_iff_exists.mpr ⟨p, t ++ s, ?_, rfl⟩
        rw [hT, ← hγ]
        have h1 : x ++ [c] ++ γ = x ++ (c :: β'') ++ t := by
          have : c :: γ = c :: β'' ++ t := ht.symm
          simpa [List.append_assoc] using congrArg (x ++ ·) this
        rw [h1]
        simp [List.append_assoc]
      have hsub2 : begPos (x ++ c :: β'') T ⊆ begPos (x ++ [c]) T := by
        intro i hi
        rcases mem_begPos_iff_exists.mp hi with ⟨p, s, hT, rfl⟩
        refine mem_begPos_iff_exists.mpr ⟨p, β'' ++ s, ?_, rfl⟩
        simpa [List.append_assoc] using hT
      have hbegEq : begPos (x ++ c :: β'') T = begPos (x ++ [c]) T :=
        le_antisymm hsub2 (by simpa [(mem_eqClassR.mp hlong).2] using hsub1)
      have hlenlt : (x ++ c :: β'').length < (longR T (x ++ [c])).length := by
        rcases hβ'pref with ⟨t, ht⟩
        have htne : t ≠ [] := by
          intro hnil; subst hnil
          exact hβ'neq (by simpa using ht)
        have h1 : (c :: β'').length < (c :: γ).length := by
          rw [← ht]; simp [List.length_pos_of_ne_nil htne]
        rw [← hγ]; simp at h1 ⊢; omega
      have hlong_eq : longR T (x ++ c :: β'') = longR T (x ++ [c]) :=
        longR_eq_of_begPos_eq hbegEq
      have hself := (mem_rightMaximal_iff_eq_longR.mp hR).2
      rw [hlong_eq] at hself
      have hlenEq := congrArg List.length hself
      omega
    · intro y hy
      have hyend : endPos y T = endPos x T := (mem_eqClassL.mp hy).2
      have hend := endPos_append_eq_of_endPos_eq hyend ((longR T (x ++ [c])).drop x.length)
      rw [hconcat] at hend ⊢
      have hne : (endPos (longR T (x ++ [c])) T).Nonempty :=
        endPos_nonempty_iff_isInfix.mpr (mem_eqClassR.mp hlong).1
      have hyinf : y ++ (longR T (x ++ [c])).drop x.length <:+: T :=
        endPos_nonempty_iff_isInfix.mp (hend.symm ▸ hne)
      exact mem_eqClassL.mpr ⟨hyinf, hend⟩
  · rintro ⟨x, hxR, rfl, hβne, hxβR, hmin, rfl, _⟩
    let x' := longL T x
    have hxinf : x <:+: T := (mem_rightMaximal_iff.mp hxR).1
    have hx'M : x' ∈ maximalSubstrings T := longL_mem_maximalSubstrings_of_mem_rightMaximal hxR
    have hx'long := longL_mem_eqClassL hxinf
    have hx'end : endPos x' T = endPos x T := (mem_eqClassL.mp hx'long).2
    rcases β with _ | ⟨c, γ⟩
    · exact (hβne rfl).elim
    have hxβinf : x ++ (c :: γ) <:+: T := (mem_rightMaximal_iff.mp hxβR).1
    have hx'βend : endPos (x' ++ (c :: γ)) T = endPos (x ++ (c :: γ)) T :=
      endPos_append_eq_of_endPos_eq hx'end (c :: γ)
    have hx'βinf : x' ++ (c :: γ) <:+: T :=
      endPos_nonempty_iff_isInfix.mp
        (hx'βend.symm ▸ endPos_nonempty_iff_isInfix.mpr hxβinf)
    have hx'c : x' ++ [c] <:+: T := by
      rcases hx'βinf with ⟨p, s, hT⟩
      exact ⟨p, γ ++ s, by simpa [List.append_assoc] using hT⟩
    have hx'βR : x' ++ (c :: γ) ∈ rightMaximal T := by
      rw [mem_rightMaximal_iff]
      refine ⟨hx'βinf, ?_⟩
      rcases (mem_rightMaximal_iff.mp hxβR).2 with hsuf | htwo
      · exact Or.inl ((isSuffix_iff_of_endPos_eq hx'βend).mpr hsuf)
      · exact Or.inr (by rwa [rightExts_eq_of_endPos_eq hx'βend])
    have hlongEq : longR T (x' ++ [c]) = x' ++ (c :: γ) := by
      have hlong := longR_mem_eqClassR hx'c
      have hlongpref : x' ++ [c] <+: longR T (x' ++ [c]) :=
        isPrefix_longR hx'c (self_mem_eqClassR hx'c)
      rcases hlongpref with ⟨δ, hδ⟩
      have hlongR : longR T (x' ++ [c]) ∈ rightMaximal T :=
        Finset.mem_image.mpr ⟨x' ++ [c], mem_substrings.mpr hx'c, rfl⟩
      obtain ⟨i₀, hi₀⟩ := begPos_nonempty_iff_isInfix.mpr hx'βinf
      have hi₀c : i₀ ∈ begPos (x' ++ [c]) T := by
        rcases mem_begPos_iff_exists.mp hi₀ with ⟨p, s, hT, rfl⟩
        exact mem_begPos_iff_exists.mpr ⟨p, γ ++ s, by simpa [List.append_assoc] using hT, rfl⟩
      have hi₀l : i₀ ∈ begPos (longR T (x' ++ [c])) T := (mem_eqClassR.mp hlong).2.symm ▸ hi₀c
      rcases le_total (x' ++ (c :: γ)).length (longR T (x' ++ [c])).length with hle | hle
      · have hpref1 : x' ++ (c :: γ) <+: longR T (x' ++ [c]) :=
          isPrefix_of_mem_begPos hi₀ hi₀l hle
        have hsub1 : begPos (longR T (x' ++ [c])) T ⊆ begPos (x' ++ (c :: γ)) T := by
          intro i hi
          rcases mem_begPos_iff_exists.mp hi with ⟨p, s, hT, rfl⟩
          rcases hpref1 with ⟨t, ht⟩
          exact mem_begPos_iff_exists.mpr
            ⟨p, t ++ s, by rw [hT, ← ht]; simp [List.append_assoc], rfl⟩
        have hsub2 : begPos (x' ++ (c :: γ)) T ⊆ begPos (x' ++ [c]) T := by
          intro i hi
          rcases mem_begPos_iff_exists.mp hi with ⟨p, s, hT, rfl⟩
          exact mem_begPos_iff_exists.mpr ⟨p, γ ++ s, by simpa [List.append_assoc] using hT, rfl⟩
        have hbeg : begPos (x' ++ (c :: γ)) T = begPos (x' ++ [c]) T :=
          le_antisymm hsub2 (by simpa [(mem_eqClassR.mp hlong).2] using hsub1)
        have hself := (mem_rightMaximal_iff_eq_longR.mp hx'βR).2
        rw [longR_eq_of_begPos_eq hbeg] at hself
        exact hself.symm
      · have hpref2 : longR T (x' ++ [c]) <+: x' ++ (c :: γ) :=
          isPrefix_of_mem_begPos hi₀l hi₀ hle
        have hδpref : c :: δ <+: c :: γ := by
          rcases hpref2 with ⟨t, ht⟩
          rw [← hδ] at ht
          have ht' : x' ++ ((c :: δ) ++ t) = x' ++ (c :: γ) := by
            simpa [List.append_assoc] using ht
          exact ⟨t, List.append_cancel_left ht'⟩
        by_cases heq' : c :: δ = c :: γ
        · rw [← hδ, List.append_assoc]
          simpa using congrArg (x' ++ ·) heq'
        · exfalso
          have hxδend : endPos (x ++ (c :: δ)) T = endPos (x' ++ (c :: δ)) T :=
            endPos_append_eq_of_endPos_eq hx'end.symm (c :: δ)
          have hx'δeq : x' ++ (c :: δ) = longR T (x' ++ [c]) := by
            rw [← hδ, List.append_assoc]; rfl
          have hxδR : x ++ (c :: δ) ∈ rightMaximal T := by
            rw [mem_rightMaximal_iff]
            have hx'δR : x' ++ (c :: δ) ∈ rightMaximal T := hx'δeq.symm ▸ hlongR
            have hxδinf : x ++ (c :: δ) <:+: T :=
              endPos_nonempty_iff_isInfix.mp
                (hxδend.symm ▸ endPos_nonempty_iff_isInfix.mpr (mem_rightMaximal_iff.mp hx'δR).1)
            refine ⟨hxδinf, ?_⟩
            rcases (mem_rightMaximal_iff.mp hx'δR).2 with hsuf | htwo
            · exact Or.inl ((isSuffix_iff_of_endPos_eq hxδend).mpr hsuf)
            · exact Or.inr (by rwa [rightExts_eq_of_endPos_eq hxδend])
          exact hmin (c :: δ) (List.cons_ne_nil c δ) hδpref heq' hxδR
    refine ⟨x', hx'M, c, mem_rightExts.mpr hx'c, ?_⟩
    simp only [Prod.mk.injEq, hlongEq, List.drop_left]
    refine ⟨(eqClassL_eq_iff (mem_eqClassL.mp hx'long).1).mpr hx'end, trivial, ?_⟩
    exact (eqClassL_eq_iff hx'βinf).mpr hx'βend

/-- For `x ∈ M(T)`, the number of outgoing CDAWG edges from `[x]^L_T` equals `outDegree T x`. -/
theorem cdawgOutDegree_eq_outDegree {T x : List α} (hx : x ∈ maximalSubstrings T) :
    (cdawgOutEdges T (eqClassL T x)).card = outDegree T x := by
  have heq : cdawgOutEdges T (eqClassL T x) =
      (rightExts x T).image fun c ↦
        let w := longR T (x ++ [c])
        (eqClassL T x, w.drop x.length, eqClassL T w) := by
    ext ⟨v, β, w⟩
    simp only [cdawgOutEdges, cdawgEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨x', hx', c, hc, h1⟩, hv⟩
      simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hxx' : x' = x := by
        have h2 := (eqClassL_eq_iff (isInfix_of_mem_maximalSubstrings hx')).mp hv
        have hl1 := (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp hx').1).2
        have hl2 := (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp hx).1).2
        rw [hl1, hl2, longL_eq_of_endPos_eq h2]
      subst hxx'
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, h1⟩
      refine ⟨⟨x, hx, c, hc, h1⟩, ?_⟩
      simp only [Prod.mk.injEq] at h1
      exact h1.1.symm
  rw [heq, outDegree, Finset.card_image_of_injOn]
  intro c₁ hc₁ c₂ hc₂ hEq
  simp only [Prod.mk.injEq] at hEq
  have h1 : x ++ [c₁] <+: longR T (x ++ [c₁]) :=
    isPrefix_longR (mem_rightExts.mp hc₁) (self_mem_eqClassR (mem_rightExts.mp hc₁))
  have h2 : x ++ [c₂] <+: longR T (x ++ [c₂]) :=
    isPrefix_longR (mem_rightExts.mp hc₂) (self_mem_eqClassR (mem_rightExts.mp hc₂))
  rcases h1 with ⟨γ₁, hγ₁⟩
  rcases h2 with ⟨γ₂, hγ₂⟩
  have hd1 : (longR T (x ++ [c₁])).drop x.length = c₁ :: γ₁ := by
    rw [← hγ₁, List.append_assoc, List.drop_left]; rfl
  have hd2 : (longR T (x ++ [c₂])).drop x.length = c₂ :: γ₂ := by
    rw [← hγ₂, List.append_assoc, List.drop_left]; rfl
  rw [hd1, hd2] at hEq
  exact (List.cons.inj hEq.2.1).1

/-- The CDAWG size `e(T)` equals the sum of `outDegree T x` over all `x ∈ M(T)`. -/
theorem cdawgSize_eq_sum_outDegree (T : List α) :
    cdawgSize T = ∑ x ∈ maximalSubstrings T, outDegree T x := by
  unfold cdawgSize
  have hdisj : Set.PairwiseDisjoint (↑(maximalSubstrings T) : Set (List α))
      (fun x ↦ (rightExts x T).image fun c ↦
        let w := longR T (x ++ [c])
        (eqClassL T x, w.drop x.length, eqClassL T w)) := by
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨c₂, _, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    have h2 := (eqClassL_eq_iff (isInfix_of_mem_maximalSubstrings hx₂)).mp hEq.1
    have hl1 := (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp hx₁).1).2
    have hl2 := (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp hx₂).1).2
    exact hne (by rw [hl1, hl2, longL_eq_of_endPos_eq h2.symm])
  rw [cdawgEdges, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← cdawgOutDegree_eq_outDegree hx]
  congr 1
  ext ⟨v, β, w⟩
  simp only [cdawgOutEdges, cdawgEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, h1⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    exact ⟨⟨x, hx, c, hc, rfl⟩, rfl⟩
  · rintro ⟨⟨x', hx', c, hc, h1⟩, hv⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    have hxx' : x' = x := by
      have h2 := (eqClassL_eq_iff (isInfix_of_mem_maximalSubstrings hx')).mp hv
      have hl1 := (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp hx').1).2
      have hl2 := (mem_leftMaximal_iff_eq_longL.mp (mem_maximalSubstrings.mp hx).1).2
      rw [hl1, hl2, longL_eq_of_endPos_eq h2]
    subst hxx'
    exact ⟨c, hc, rfl⟩

/-- The set of maximal repeats of `T`: nonempty maximal substrings occurring at least twice. -/
def maximalRepeats (T : List α) : Finset (List α) :=
  (maximalSubstrings T).filter fun x ↦ x ≠ [] ∧ 2 ≤ (begPos x T).card

/-- Membership characterization for `maximalRepeats T`. -/
theorem mem_maximalRepeats {T x : List α} :
    x ∈ maximalRepeats T ↔ x ∈ maximalSubstrings T ∧ x ≠ [] ∧ 2 ≤ (begPos x T).card := by
  simp [maximalRepeats]

end BasicStrings

section SensitivityDefs

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The finite set `Σ^n` of all strings of length `n` over `Σ`. -/
def stringsOfLength (n : ℕ) : Finset (List α) :=
  (Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset α)).image List.ofFn

/-- Membership characterization for `stringsOfLength α n`. -/
theorem mem_stringsOfLength {n : ℕ} {T : List α} :
    T ∈ stringsOfLength α n ↔ T.length = n := by
  simp only [stringsOfLength, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ,
    implies_true, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl
    exact ⟨fun i ↦ T.get i, by simp⟩

/-- Set of additive CDAWG size changes `e(aT) - e(T)` over `T ∈ Σ^n` with `e(T) = e`
and `a ∈ α`. -/
def leftInsDiffs (n e : ℕ) : Finset ℤ :=
  (((stringsOfLength α n).filter fun T ↦ cdawgSize T = e) ×ˢ (Finset.univ : Finset α)).image
    fun p ↦ (cdawgSize (p.2 :: p.1) : ℤ) - (cdawgSize p.1 : ℤ)

/-- Worst-case additive sensitivity `AS_LeftIns(e, n)` for left-end insertions on strings of
length `n` with CDAWG size `e` (valued in `WithBot ℤ`, returning `⊥` when no string of length
`n` has CDAWG size `e`). -/
def asLeftIns (n e : ℕ) : WithBot ℤ :=
  (leftInsDiffs α n e).max

/-- Set of additive CDAWG size changes `e(T[2..n]) - e(T)` over nonempty `T ∈ Σ^n` with
`e(T) = e`. -/
def leftDelDiffs (n e : ℕ) : Finset ℤ :=
  ((stringsOfLength α n).filter fun T ↦ cdawgSize T = e ∧ T ≠ []).image
    fun T ↦ (cdawgSize T.tail : ℤ) - (cdawgSize T : ℤ)

/-- Worst-case additive sensitivity `AS_LeftDel(e, n)` for left-end deletions on nonempty
strings of length `n` with CDAWG size `e`. -/
def asLeftDel (n e : ℕ) : WithBot ℤ :=
  (leftDelDiffs α n e).max

/-- Set of additive CDAWG size changes `e(bT[2..n]) - e(T)` over nonempty `T ∈ Σ^n` with
`e(T) = e` and `b ∈ α \ {T[1]}`. -/
def leftSubDiffs (n e : ℕ) : Finset ℤ :=
  ((((stringsOfLength α n).filter fun T ↦ cdawgSize T = e) ×ˢ (Finset.univ : Finset α)).filter
    fun p ↦ p.1.head?.isSome ∧ p.1.head? ≠ some p.2).image
    fun p ↦ (cdawgSize (p.2 :: p.1.tail) : ℤ) - (cdawgSize p.1 : ℤ)

/-- Worst-case additive sensitivity `AS_LeftSub(e, n)` for left-end substitutions on nonempty
strings of length `n` with CDAWG size `e`. -/
def asLeftSub (n e : ℕ) : WithBot ℤ :=
  (leftSubDiffs α n e).max

private theorem coe_le_finset_max_iff {s : Finset ℤ} {k : ℤ} :
    (k : WithBot ℤ) ≤ s.max ↔ ∃ x ∈ s, k ≤ x := by
  constructor
  · intro h
    cases hmax : s.max with
    | bot =>
      rw [hmax] at h
      exact (not_le_of_gt (WithBot.bot_lt_coe k) h).elim
    | coe m =>
      rw [hmax, WithBot.coe_le_coe] at h
      exact ⟨m, Finset.mem_of_max hmax, h⟩
  · rintro ⟨x, hx, hkx⟩
    exact le_trans (WithBot.coe_le_coe.mpr hkx) (Finset.le_max hx)

/-- Upper-bound characterization for `asLeftIns`. -/
theorem asLeftIns_le_iff {n e : ℕ} {k : ℤ} :
    asLeftIns α n e ≤ k ↔
      ∀ T : List α, T.length = n → cdawgSize T = e → ∀ a : α,
        (cdawgSize (a :: T) : ℤ) - (cdawgSize T : ℤ) ≤ k := by
  simp only [asLeftIns, Finset.max_le_iff, WithBot.coe_le_coe, leftInsDiffs, Finset.mem_image,
    Finset.mem_product, Finset.mem_filter, mem_stringsOfLength, Finset.mem_univ, and_true,
    Prod.exists]
  constructor
  · intro h T hlen he a
    exact h _ ⟨T, a, ⟨hlen, he⟩, rfl⟩
  · rintro h d ⟨T, a, ⟨hlen, he⟩, rfl⟩
    exact h T hlen he a

/-- Lower-bound characterization for `asLeftIns`. -/
theorem le_asLeftIns_iff {n e : ℕ} {k : ℤ} :
    (k : WithBot ℤ) ≤ asLeftIns α n e ↔
      ∃ T : List α, T.length = n ∧ cdawgSize T = e ∧ ∃ a : α,
        k ≤ (cdawgSize (a :: T) : ℤ) - (cdawgSize T : ℤ) := by
  simp only [asLeftIns, coe_le_finset_max_iff, leftInsDiffs, Finset.mem_image, Finset.mem_product,
    Finset.mem_filter, mem_stringsOfLength, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨d, ⟨T, a, ⟨hlen, he⟩, rfl⟩, hk⟩
    exact ⟨T, hlen, he, a, hk⟩
  · rintro ⟨T, hlen, he, a, hk⟩
    exact ⟨_, ⟨T, a, ⟨hlen, he⟩, rfl⟩, hk⟩

/-- Upper-bound characterization for `asLeftDel`. -/
theorem asLeftDel_le_iff {n e : ℕ} {k : ℤ} :
    asLeftDel α n e ≤ k ↔
      ∀ T : List α, T.length = n → cdawgSize T = e → T ≠ [] →
        (cdawgSize T.tail : ℤ) - (cdawgSize T : ℤ) ≤ k := by
  simp only [asLeftDel, Finset.max_le_iff, WithBot.coe_le_coe, leftDelDiffs, Finset.mem_image,
    Finset.mem_filter, mem_stringsOfLength]
  constructor
  · intro h T hlen he hne
    exact h _ ⟨T, ⟨hlen, he, hne⟩, rfl⟩
  · rintro h d ⟨T, ⟨hlen, he, hne⟩, rfl⟩
    exact h T hlen he hne

/-- Lower-bound characterization for `asLeftDel`. -/
theorem le_asLeftDel_iff {n e : ℕ} {k : ℤ} :
    (k : WithBot ℤ) ≤ asLeftDel α n e ↔
      ∃ T : List α, T.length = n ∧ cdawgSize T = e ∧ T ≠ [] ∧
        k ≤ (cdawgSize T.tail : ℤ) - (cdawgSize T : ℤ) := by
  simp only [asLeftDel, coe_le_finset_max_iff, leftDelDiffs, Finset.mem_image, Finset.mem_filter,
    mem_stringsOfLength]
  constructor
  · rintro ⟨d, ⟨T, ⟨hlen, he, hne⟩, rfl⟩, hk⟩
    exact ⟨T, hlen, he, hne, hk⟩
  · rintro ⟨T, hlen, he, hne, hk⟩
    exact ⟨_, ⟨T, ⟨hlen, he, hne⟩, rfl⟩, hk⟩

/-- Upper-bound characterization for `asLeftSub`. -/
theorem asLeftSub_le_iff {n e : ℕ} {k : ℤ} :
    asLeftSub α n e ≤ k ↔
      ∀ (a : α) (S : List α), (a :: S).length = n → cdawgSize (a :: S) = e → ∀ b : α, b ≠ a →
        (cdawgSize (b :: S) : ℤ) - (cdawgSize (a :: S) : ℤ) ≤ k := by
  simp only [asLeftSub, Finset.max_le_iff, WithBot.coe_le_coe, leftSubDiffs, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, mem_stringsOfLength, Finset.mem_univ, and_true,
    Prod.exists]
  constructor
  · intro h a S hlen he b hba
    exact h _ ⟨a :: S, b, ⟨⟨hlen, he⟩, by simp, by simp [Ne.symm hba]⟩, rfl⟩
  · rintro h d ⟨T, b, ⟨⟨hlen, he⟩, hsome, hne⟩, rfl⟩
    rcases T with _ | ⟨a, S⟩
    · simp at hsome
    · have hba : b ≠ a := by
        intro hab
        subst hab
        exact hne rfl
      exact h a S hlen he b hba

/-- Lower-bound characterization for `asLeftSub`. -/
theorem le_asLeftSub_iff {n e : ℕ} {k : ℤ} :
    (k : WithBot ℤ) ≤ asLeftSub α n e ↔
      ∃ (a : α) (S : List α), (a :: S).length = n ∧ cdawgSize (a :: S) = e ∧
        ∃ b : α, b ≠ a ∧ k ≤ (cdawgSize (b :: S) : ℤ) - (cdawgSize (a :: S) : ℤ) := by
  simp only [asLeftSub, coe_le_finset_max_iff, leftSubDiffs, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, mem_stringsOfLength, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨d, ⟨T, b, ⟨⟨hlen, he⟩, hsome, hne⟩, rfl⟩, hk⟩
    rcases T with _ | ⟨a, S⟩
    · simp at hsome
    · have hba : b ≠ a := by
        intro hab
        subst hab
        exact hne rfl
      exact ⟨a, S, hlen, he, b, hba, hk⟩
  · rintro ⟨a, S, hlen, he, b, hba, hk⟩
    exact ⟨_, ⟨a :: S, b, ⟨⟨hlen, he⟩, by simp, by simp [Ne.symm hba]⟩, rfl⟩, hk⟩

end SensitivityDefs

end Papers.arxiv_2303_01726
