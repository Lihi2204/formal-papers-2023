module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Li, J. Deka, K. Deka, D. Li, "An
   Algorithm for the Constrained Longest Common Subsequence and Substring Problem",
   arXiv:2308.01322, https://arxiv.org/abs/2308.01322. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.List.Infix
import Mathlib.Data.List.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Lattice.Nat

/-!
# Constrained Longest Common Subsequence and Substring: Core Definitions

Core mathematical definitions and list-theoretic lemmas for the Constrained Longest Common
Subsequence and Substring (CLCSSeqSStr) problem of R. Li, J. Deka, K. Deka, and D. Li,
*An Algorithm for the Constrained Longest Common Subsequence and Substring Problem*
(`arXiv:2308.01322`, Sections 1–2, `main.tex:40-106`).

## Main definitions

- `Papers.arxiv_2308_01322.IsCommonSubseqSubstr`: a string `Z` that is a subsequence of `X`,
  a substring (infix) of `Y`, and contains `P` as a subsequence.
- `Papers.arxiv_2308_01322.IsOptimalCLCSSeqSStr`: a longest string satisfying
  `IsCommonSubseqSubstr X Y P`.
- `Papers.arxiv_2308_01322.IsSuffixCandidate`: conditions (1)–(3) for `Z[i, j, k]`
  (`main.tex:102-105`): a subsequence of `X_i`, a suffix of `Y_j`, containing `P_k` as a
  subsequence.
- `Papers.arxiv_2308_01322.IsOptimalSuffix`: conditions (1)–(4) for `Z[i, j, k]`
  (`main.tex:102-106`).
- `Papers.arxiv_2308_01322.optSuffixLen`: optimal length of `Z[i, j, k]` in `WithBot ℕ`
  (`⊥` denotes `-∞` when no candidate exists).
- `Papers.arxiv_2308_01322.optCLCSSeqSStrLen`: optimal length of a CLCSSeqSStr solution
  for `(X, Y, P)` in `WithBot ℕ`.

## Main results

- Uniqueness and explicit slice formula (`isOptimalSuffix_unique`,
  `IsOptimalSuffix.eq_take_drop`) for `Z[i, j, k]`.
- Exact characterizations of `optSuffixLen` and `optCLCSSeqSStrLen` in terms of existence and
  optimality, without `[DecidableEq α]`.
- Fundamental append/prefix/suffix/sublist lemmas (`sublist_of_append_singleton_eq`,
  `sublist_of_append_singleton_ne`, `isSuffix_append_singleton_iff`,
  `isInfix_iff_exists_isSuffix_take`) underlying the dynamic programming recurrences.
-/

public section

namespace Papers.arxiv_2308_01322

universe u

variable {α : Type u}

/-! ### List-theoretic helper lemmas -/

/-- Dropping the matching final element from a sublist relation preserves the sublist relation:
if `(l ++ [a]).Sublist (r ++ [a])`, then `l.Sublist r`. -/
theorem sublist_of_append_singleton_eq {l r : List α} {a : α}
    (h : (l ++ [a]).Sublist (r ++ [a])) : l.Sublist r := by
  have hrev : (a :: l.reverse).Sublist (a :: r.reverse) := by
    simpa [List.reverse_append] using h.reverse
  rcases hrev with (_ | ⟨_, h₁⟩ | ⟨_, h₂⟩)
  · exact List.reverse_sublist.mp (List.sublist_of_cons_sublist h₁)
  · exact List.reverse_sublist.mp h₂

/-- If `(l ++ [a]).Sublist (r ++ [b])` with `a ≠ b`, then the trailing `b` of `r ++ [b]` cannot
match the trailing `a`, so `(l ++ [a]).Sublist r`. -/
theorem sublist_of_append_singleton_ne {l r : List α} {a b : α}
    (h : (l ++ [a]).Sublist (r ++ [b])) (hne : a ≠ b) : (l ++ [a]).Sublist r := by
  have hrev : (a :: l.reverse).Sublist (b :: r.reverse) := by
    simpa [List.reverse_append] using h.reverse
  have hrev' : (a :: l.reverse).Sublist r.reverse := List.Sublist.of_cons_of_ne hne hrev
  exact List.reverse_sublist.mp (by simpa [List.reverse_append] using hrev')

/-- A nonempty list `Z` is a suffix of `L ++ [b]` if and only if `Z = Z' ++ [b]` for some
suffix `Z'` of `L`. -/
theorem isSuffix_append_singleton_iff {Z L : List α} {b : α} (hZ : Z ≠ []) :
    Z <:+ L ++ [b] ↔ ∃ Z' : List α, Z = Z' ++ [b] ∧ Z' <:+ L := by
  constructor
  · intro hsuf
    rcases hsuf with ⟨t, ht⟩
    rcases List.eq_nil_or_concat Z with rfl | ⟨Z', c, rfl⟩
    · exact absurd rfl hZ
    · rw [List.concat_eq_append] at ht ⊢
      have hconcat : (t ++ Z') ++ [c] = L ++ [b] := by
        simpa [List.append_assoc] using ht
      have hpre : t ++ Z' = L := List.append_inj_left' hconcat rfl
      have hcb : [c] = [b] := List.append_inj_right' hconcat rfl
      have hcb' : c = b := List.singleton_injective hcb
      subst hcb'
      exact ⟨Z', rfl, ⟨t, hpre⟩⟩
  · rintro ⟨Z', rfl, ⟨t, rfl⟩⟩
    exact ⟨t, by simp [List.append_assoc]⟩

/-- Any suffix `Z` of `L` is uniquely determined by its length via `L.drop (L.length - Z.length)`.
-/
theorem isSuffix_eq_drop {Z L : List α} (h : Z <:+ L) :
    Z = L.drop (L.length - Z.length) := by
  rcases h with ⟨t, rfl⟩
  simp

/-- A list `Z` is a substring (infix) of `Y` if and only if it is a suffix of some prefix
`Y.take j` with `j ≤ Y.length`. -/
theorem isInfix_iff_exists_isSuffix_take {Z Y : List α} :
    Z <:+: Y ↔ ∃ j ≤ Y.length, Z <:+ Y.take j := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨(s ++ Z).length, by simp [Nat.le_add_right], ?_⟩
    exact ⟨s, (List.take_left).symm⟩
  · rintro ⟨j, _, hsuf⟩
    exact hsuf.isInfix.trans (List.take_prefix j Y).isInfix

/-- A nonempty substring `Z` of `Y` is a suffix of `Y.take j` for some `1 ≤ j ≤ Y.length`,
and its final character equals `Y[j - 1]`. -/
theorem exists_pos_isSuffix_take_of_isInfix {Z Y : List α}
    (h : Z <:+: Y) (hZ : Z ≠ []) :
    ∃ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Y.length), Z <:+ Y.take j ∧
      Z.getLast hZ = Y[j - 1]'(by omega) := by
  rcases isInfix_iff_exists_isSuffix_take.mp h with ⟨j, hj, hsuf⟩
  have hpos : 1 ≤ j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    subst hjz
    simp only [List.take_zero, List.suffix_nil] at hsuf
    exact hZ hsuf
  have hjlt : j - 1 < Y.length := by omega
  have htake : Y.take j = Y.take (j - 1) ++ [Y[j - 1]] := by
    have h1 : j = (j - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact List.take_succ_eq_append_getElem hjlt
  rw [htake] at hsuf
  rcases (isSuffix_append_singleton_iff hZ).mp hsuf with ⟨Z', hZeq, _⟩
  refine ⟨j, hpos, hj, htake ▸ hsuf, ?_⟩
  subst hZeq
  simp

/-- A nonempty subsequence `Z` of `X` is a subsequence of `X.take s` for some `1 ≤ s ≤ X.length`
whose last character `X[s - 1]` matches the last character of `Z`. -/
theorem exists_pos_sublist_take_of_sublist {Z X : List α}
    (h : Z.Sublist X) (hZ : Z ≠ []) :
    ∃ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ X.length), Z.Sublist (X.take s) ∧
      Z.getLast hZ = X[s - 1]'(by omega) := by
  induction X using List.reverseRecOn with
  | nil =>
    exact absurd (List.sublist_nil.mp h) hZ
  | append_singleton X' a ih =>
    rcases List.eq_nil_or_concat Z with rfl | ⟨Z', c, rfl⟩
    · exact absurd rfl hZ
    · simp only [List.concat_eq_append] at h hZ ih ⊢
      by_cases hca : c = a
      · subst hca
        refine ⟨X'.length + 1, by omega, by simp, ?_, ?_⟩
        · have hlen : X'.length + 1 = (X' ++ [c]).length := by simp
          rw [hlen, List.take_length]
          exact h
        · simp
      · have hsub' : (Z' ++ [c]).Sublist X' := sublist_of_append_singleton_ne h hca
        rcases ih hsub' with ⟨s, hs1, hsle, hsub, hlast⟩
        refine ⟨s, hs1, by simp; omega, ?_, ?_⟩
        · rwa [List.take_append_of_le_length hsle]
        · have hslt : s - 1 < X'.length := by omega
          rw [hlast, List.getElem_append_left hslt]

/-! ### Core CLCSSeqSStr and prefix-suffix definitions (`main.tex:40-106`) -/

/-- A string `Z` is a valid candidate for the Constrained Longest Common Subsequence and
Substring (CLCSSeqSStr) problem on `(X, Y, P)` (`main.tex:42-44, 84-86`) if `Z` is a subsequence
of `X`, a substring (infix) of `Y`, and contains `P` as a subsequence. -/
@[expose] def IsCommonSubseqSubstr (X Y P Z : List α) : Prop :=
  Z.Sublist X ∧ Z <:+: Y ∧ P.Sublist Z

/-- A string `U` is an optimal solution to the CLCSSeqSStr problem on `(X, Y, P)`
(`main.tex:42-44, 84-86`) if it is a valid candidate of maximum possible length. -/
@[expose] def IsOptimalCLCSSeqSStr (X Y P U : List α) : Prop :=
  IsCommonSubseqSubstr X Y P U ∧ ∀ Z : List α, IsCommonSubseqSubstr X Y P Z → Z.length ≤ U.length

/-- Conditions (1)–(3) for `Z[i, j, k]` (`main.tex:102-105`): `Z` is a subsequence of the prefix
`X_i = X.take i`, a suffix of the prefix `Y_j = Y.take j`, and has the prefix `P_k = P.take k`
as a subsequence. -/
@[expose] def IsSuffixCandidate (X Y P : List α) (i j k : ℕ) (Z : List α) : Prop :=
  Z.Sublist (X.take i) ∧ Z <:+ Y.take j ∧ (P.take k).Sublist Z

/-- Conditions (1)–(4) for `Z[i, j, k]` (`main.tex:102-106`): `Z` satisfies `IsSuffixCandidate`
for `(i, j, k)` and has maximum length among all such strings. -/
@[expose] def IsOptimalSuffix (X Y P : List α) (i j k : ℕ) (Z : List α) : Prop :=
  IsSuffixCandidate X Y P i j k Z ∧
    ∀ W : List α, IsSuffixCandidate X Y P i j k W → W.length ≤ Z.length

/-- Unfolding characterization of `IsCommonSubseqSubstr`. -/
theorem isCommonSubseqSubstr_iff {X Y P Z : List α} :
    IsCommonSubseqSubstr X Y P Z ↔ Z.Sublist X ∧ Z <:+: Y ∧ P.Sublist Z := Iff.rfl

/-- Unfolding characterization of `IsOptimalCLCSSeqSStr`. -/
theorem isOptimalCLCSSeqSStr_iff {X Y P U : List α} :
    IsOptimalCLCSSeqSStr X Y P U ↔
      IsCommonSubseqSubstr X Y P U ∧
        ∀ Z : List α, IsCommonSubseqSubstr X Y P Z → Z.length ≤ U.length := Iff.rfl

/-- Unfolding characterization of `IsSuffixCandidate`. -/
theorem isSuffixCandidate_iff {X Y P : List α} {i j k : ℕ} {Z : List α} :
    IsSuffixCandidate X Y P i j k Z ↔
      Z.Sublist (X.take i) ∧ Z <:+ Y.take j ∧ (P.take k).Sublist Z := Iff.rfl

/-- Unfolding characterization of `IsOptimalSuffix`. -/
theorem isOptimalSuffix_iff {X Y P : List α} {i j k : ℕ} {Z : List α} :
    IsOptimalSuffix X Y P i j k Z ↔
      IsSuffixCandidate X Y P i j k Z ∧
        ∀ W : List α, IsSuffixCandidate X Y P i j k W → W.length ≤ Z.length := Iff.rfl

/-- Every `IsSuffixCandidate` for `(i, j, k)` is a valid `IsCommonSubseqSubstr` for
`(X, Y, P.take k)`. -/
theorem IsSuffixCandidate.to_isCommonSubseqSubstr {X Y P : List α} {i j k : ℕ} {Z : List α}
    (h : IsSuffixCandidate X Y P i j k Z) : IsCommonSubseqSubstr X Y (P.take k) Z :=
  ⟨h.1.trans (List.take_sublist i X), h.2.1.isInfix.trans (List.take_prefix j Y).isInfix, h.2.2⟩

/-- Any candidate for `IsCommonSubseqSubstr X Y P` has length at most `Y.length`. -/
theorem IsCommonSubseqSubstr.length_le_right {X Y P Z : List α}
    (h : IsCommonSubseqSubstr X Y P Z) : Z.length ≤ Y.length :=
  h.2.1.length_le

/-- Any candidate for `IsCommonSubseqSubstr X Y P` has length at most `X.length`. -/
theorem IsCommonSubseqSubstr.length_le_left {X Y P Z : List α}
    (h : IsCommonSubseqSubstr X Y P Z) : Z.length ≤ X.length :=
  h.1.length_le

/-- Any candidate for `IsSuffixCandidate X Y P i j k` has length at least `min k P.length`. -/
theorem IsSuffixCandidate.min_le_length {X Y P : List α} {i j k : ℕ} {Z : List α}
    (h : IsSuffixCandidate X Y P i j k Z) : min k P.length ≤ Z.length := by
  simpa [List.length_take] using h.2.2.length_le

/-- Any candidate for `IsSuffixCandidate X Y P i j k` has length at most `min i X.length`. -/
theorem IsSuffixCandidate.length_le_left {X Y P : List α} {i j k : ℕ} {Z : List α}
    (h : IsSuffixCandidate X Y P i j k Z) : Z.length ≤ min i X.length := by
  simpa [List.length_take] using h.1.length_le

/-- Any candidate for `IsSuffixCandidate X Y P i j k` has length at most `min j Y.length`. -/
theorem IsSuffixCandidate.length_le_right {X Y P : List α} {i j k : ℕ} {Z : List α}
    (h : IsSuffixCandidate X Y P i j k Z) : Z.length ≤ min j Y.length := by
  simpa [List.length_take] using h.2.1.length_le

/-- When `1 ≤ k ≤ P.length`, every `IsSuffixCandidate` is automatically nonempty, reconciling
the nonempty-suffix convention (`main.tex:100`) with `List.IsSuffix` for all `k ≥ 1`. -/
theorem IsSuffixCandidate.ne_nil_of_pos {X Y P : List α} {i j k : ℕ} {Z : List α}
    (h : IsSuffixCandidate X Y P i j k Z) (hk1 : 1 ≤ k) (hkr : k ≤ P.length) : Z ≠ [] := by
  intro hnil
  have hmin := h.min_le_length
  rw [hnil] at hmin
  simp only [List.length_nil] at hmin
  omega

/-- When `1 ≤ k ≤ P.length`, every `IsCommonSubseqSubstr X Y (P.take k)` candidate is nonempty.
-/
theorem IsCommonSubseqSubstr.ne_nil_of_take_pos {X Y P : List α} {k : ℕ} {Z : List α}
    (h : IsCommonSubseqSubstr X Y (P.take k) Z) (hk1 : 1 ≤ k) (hkr : k ≤ P.length) : Z ≠ [] := by
  intro hnil
  have hlen := h.2.2.length_le
  rw [hnil, List.length_take] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The empty string is always a candidate for `(i, j, 0)`. -/
theorem isSuffixCandidate_nil_zero (X Y P : List α) (i j : ℕ) :
    IsSuffixCandidate X Y P i j 0 [] :=
  ⟨List.nil_sublist _, List.nil_suffix, by simp⟩

/-- The empty string is always a candidate for `IsCommonSubseqSubstr X Y []`. -/
theorem isCommonSubseqSubstr_nil_constraint (X Y : List α) :
    IsCommonSubseqSubstr X Y [] [] :=
  ⟨List.nil_sublist _, List.nil_infix, List.nil_sublist _⟩

/-- Every `IsOptimalSuffix` string `Z` for `(i, j, k)` is uniquely determined by its length
as the suffix `(Y.take j).drop ((Y.take j).length - Z.length)`. -/
theorem IsOptimalSuffix.eq_take_drop {X Y P : List α} {i j k : ℕ} {Z : List α}
    (hZ : IsOptimalSuffix X Y P i j k Z) :
    Z = (Y.take j).drop ((Y.take j).length - Z.length) :=
  isSuffix_eq_drop hZ.1.2.1

/-- When `j ≤ Y.length`, an optimal suffix `Z` of length `L` equals `(Y.take j).drop (j - L)`,
matching Section 3's substring reconstruction formula (`main.tex:280`). -/
theorem IsOptimalSuffix.eq_take_drop_of_le {X Y P : List α} {i j k : ℕ} {Z : List α}
    (hZ : IsOptimalSuffix X Y P i j k Z) (hj : j ≤ Y.length) :
    Z = (Y.take j).drop (j - Z.length) := by
  have hlen : (Y.take j).length = j := List.length_take_of_le hj
  simpa [hlen] using hZ.eq_take_drop

/-- Two optimal suffixes for the same `(i, j, k)` have the same length. -/
theorem IsOptimalSuffix.length_eq {X Y P : List α} {i j k : ℕ} {Z₁ Z₂ : List α}
    (h₁ : IsOptimalSuffix X Y P i j k Z₁) (h₂ : IsOptimalSuffix X Y P i j k Z₂) :
    Z₁.length = Z₂.length :=
  le_antisymm (h₂.2 Z₁ h₁.1) (h₁.2 Z₂ h₂.1)

/-- `Z[i, j, k]` is strictly unique whenever it exists: two optimal suffixes for `(i, j, k)`
are equal. -/
theorem isOptimalSuffix_unique {X Y P : List α} {i j k : ℕ} {Z₁ Z₂ : List α}
    (h₁ : IsOptimalSuffix X Y P i j k Z₁) (h₂ : IsOptimalSuffix X Y P i j k Z₂) :
    Z₁ = Z₂ := by
  rw [isSuffix_eq_drop h₁.1.2.1, isSuffix_eq_drop h₂.1.2.1, h₁.length_eq h₂]

/-- Two optimal CLCSSeqSStr solutions for `(X, Y, P)` have the same length. -/
theorem IsOptimalCLCSSeqSStr.length_eq {X Y P U₁ U₂ : List α}
    (h₁ : IsOptimalCLCSSeqSStr X Y P U₁) (h₂ : IsOptimalCLCSSeqSStr X Y P U₂) :
    U₁.length = U₂.length :=
  le_antisymm (h₂.2 U₁ h₁.1) (h₁.2 U₂ h₂.1)

/-! ### Semantic optimal length functions in `WithBot ℕ` -/

/-- Exact semantic optimal length of `Z[i, j, k]` in `WithBot ℕ`: equals `↑L` when an optimal
suffix of length `L` exists, and `⊥` (`-∞`) when no string satisfies conditions (1)–(3). -/
noncomputable def optSuffixLen (X Y P : List α) (i j k : ℕ) : WithBot ℕ := by
  classical
  exact if ∃ Z : List α, IsSuffixCandidate X Y P i j k Z then
    ↑(sSup {L : ℕ | ∃ Z : List α, IsSuffixCandidate X Y P i j k Z ∧ Z.length = L})
  else ⊥

/-- Exact semantic optimal length of a CLCSSeqSStr solution for `(X, Y, P)` in `WithBot ℕ`:
equals `↑L` when a longest solution of length `L` exists, and `⊥` (`-∞`) when none exists. -/
noncomputable def optCLCSSeqSStrLen (X Y P : List α) : WithBot ℕ := by
  classical
  exact if ∃ Z : List α, IsCommonSubseqSubstr X Y P Z then
    ↑(sSup {L : ℕ | ∃ Z : List α, IsCommonSubseqSubstr X Y P Z ∧ Z.length = L})
  else ⊥

/-- Whenever at least one `IsSuffixCandidate` exists, an `IsOptimalSuffix` exists. -/
theorem exists_isOptimalSuffix_of_isSuffixCandidate {X Y P : List α} {i j k : ℕ} {Z : List α}
    (h : IsSuffixCandidate X Y P i j k Z) :
    ∃ Z' : List α, IsOptimalSuffix X Y P i j k Z' := by
  let S : Set ℕ := {L : ℕ | ∃ W : List α, IsSuffixCandidate X Y P i j k W ∧ W.length = L}
  have hne : S.Nonempty := ⟨Z.length, Z, h, rfl⟩
  have hbdd : BddAbove S := ⟨Y.length, by
    rintro L ⟨W, hW, rfl⟩
    exact le_trans hW.length_le_right (min_le_right _ _)⟩
  rcases Nat.sSup_mem hne hbdd with ⟨Z', hZ', hlen⟩
  refine ⟨Z', hZ', fun W hW ↦ ?_⟩
  rw [hlen]
  exact le_csSup hbdd ⟨W, hW, rfl⟩

/-- Whenever at least one `IsCommonSubseqSubstr` exists, an `IsOptimalCLCSSeqSStr` exists. -/
theorem exists_isOptimalCLCSSeqSStr_of_isCommonSubseqSubstr {X Y P Z : List α}
    (h : IsCommonSubseqSubstr X Y P Z) :
    ∃ U : List α, IsOptimalCLCSSeqSStr X Y P U := by
  let S : Set ℕ := {L : ℕ | ∃ W : List α, IsCommonSubseqSubstr X Y P W ∧ W.length = L}
  have hne : S.Nonempty := ⟨Z.length, Z, h, rfl⟩
  have hbdd : BddAbove S := ⟨Y.length, by
    rintro L ⟨W, hW, rfl⟩
    exact hW.length_le_right⟩
  rcases Nat.sSup_mem hne hbdd with ⟨U, hU, hlen⟩
  refine ⟨U, hU, fun W hW ↦ ?_⟩
  rw [hlen]
  exact le_csSup hbdd ⟨W, hW, rfl⟩

/-- `optSuffixLen X Y P i j k = ⊥` if and only if no suffix candidate exists for `(i, j, k)`. -/
theorem optSuffixLen_eq_bot_iff {X Y P : List α} {i j k : ℕ} :
    optSuffixLen X Y P i j k = ⊥ ↔ ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z := by
  classical
  unfold optSuffixLen
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    exact WithBot.coe_ne_bot
  · simp [h]

/-- `optSuffixLen X Y P i j k = ↑L` if and only if there is an optimal suffix of length `L`. -/
theorem optSuffixLen_eq_coe_iff {X Y P : List α} {i j k L : ℕ} :
    optSuffixLen X Y P i j k = (L : WithBot ℕ) ↔
      ∃ Z : List α, IsOptimalSuffix X Y P i j k Z ∧ Z.length = L := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ W : List α, IsSuffixCandidate X Y P i j k W ∧ W.length = n}
  have hbdd : BddAbove S := ⟨Y.length, by
    rintro n ⟨W, hW, rfl⟩
    exact le_trans hW.length_le_right (min_le_right _ _)⟩
  constructor
  · intro h
    unfold optSuffixLen at h
    split_ifs at h with hex
    · have hs : sSup S = L := WithBot.coe_injective h
      rcases hex with ⟨Z₀, hZ₀⟩
      have hne : S.Nonempty := ⟨Z₀.length, Z₀, hZ₀, rfl⟩
      rcases Nat.sSup_mem hne hbdd with ⟨Z, hZ, hZlen⟩
      refine ⟨Z, ⟨hZ, fun W hW ↦ ?_⟩, hZlen.trans hs⟩
      rw [hZlen]
      exact le_csSup hbdd ⟨W, hW, rfl⟩
    · exact absurd h WithBot.bot_ne_coe
  · rintro ⟨Z, hZ, rfl⟩
    have hex : ∃ W : List α, IsSuffixCandidate X Y P i j k W := ⟨Z, hZ.1⟩
    unfold optSuffixLen
    simp only [hex, ↓reduceIte]
    congr 1
    apply le_antisymm
    · exact csSup_le ⟨Z.length, Z, hZ.1, rfl⟩ (by
        rintro n ⟨W, hW, rfl⟩
        exact hZ.2 W hW)
    · exact le_csSup hbdd ⟨Z, hZ.1, rfl⟩

/-- If `Z` is optimal for `(i, j, k)`, then `optSuffixLen X Y P i j k = Z.length`. -/
theorem IsOptimalSuffix.optSuffixLen_eq {X Y P : List α} {i j k : ℕ} {Z : List α}
    (hZ : IsOptimalSuffix X Y P i j k Z) :
    optSuffixLen X Y P i j k = (Z.length : WithBot ℕ) :=
  optSuffixLen_eq_coe_iff.mpr ⟨Z, hZ, rfl⟩

/-- Every suffix candidate `Z` has length at most `optSuffixLen X Y P i j k`. -/
theorem IsSuffixCandidate.coe_length_le_optSuffixLen {X Y P : List α} {i j k : ℕ} {Z : List α}
    (hZ : IsSuffixCandidate X Y P i j k Z) :
    (Z.length : WithBot ℕ) ≤ optSuffixLen X Y P i j k := by
  rcases exists_isOptimalSuffix_of_isSuffixCandidate hZ with ⟨Z', hZ'⟩
  rw [hZ'.optSuffixLen_eq]
  exact WithBot.coe_le_coe.mpr (hZ'.2 Z hZ)

/-- `optCLCSSeqSStrLen X Y P = ⊥` if and only if no valid CLCSSeqSStr string exists. -/
theorem optCLCSSeqSStrLen_eq_bot_iff {X Y P : List α} :
    optCLCSSeqSStrLen X Y P = ⊥ ↔ ¬ ∃ Z : List α, IsCommonSubseqSubstr X Y P Z := by
  classical
  unfold optCLCSSeqSStrLen
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    exact WithBot.coe_ne_bot
  · simp [h]

/-- `optCLCSSeqSStrLen X Y P = ↑L` if and only if there is an optimal CLCSSeqSStr string of
length `L`. -/
theorem optCLCSSeqSStrLen_eq_coe_iff {X Y P : List α} {L : ℕ} :
    optCLCSSeqSStrLen X Y P = (L : WithBot ℕ) ↔
      ∃ U : List α, IsOptimalCLCSSeqSStr X Y P U ∧ U.length = L := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ W : List α, IsCommonSubseqSubstr X Y P W ∧ W.length = n}
  have hbdd : BddAbove S := ⟨Y.length, by
    rintro n ⟨W, hW, rfl⟩
    exact hW.length_le_right⟩
  constructor
  · intro h
    unfold optCLCSSeqSStrLen at h
    split_ifs at h with hex
    · have hs : sSup S = L := WithBot.coe_injective h
      rcases hex with ⟨Z₀, hZ₀⟩
      have hne : S.Nonempty := ⟨Z₀.length, Z₀, hZ₀, rfl⟩
      rcases Nat.sSup_mem hne hbdd with ⟨U, hU, hUlen⟩
      refine ⟨U, ⟨hU, fun W hW ↦ ?_⟩, hUlen.trans hs⟩
      rw [hUlen]
      exact le_csSup hbdd ⟨W, hW, rfl⟩
    · exact absurd h WithBot.bot_ne_coe
  · rintro ⟨U, hU, rfl⟩
    have hex : ∃ W : List α, IsCommonSubseqSubstr X Y P W := ⟨U, hU.1⟩
    unfold optCLCSSeqSStrLen
    simp only [hex, ↓reduceIte]
    congr 1
    apply le_antisymm
    · exact csSup_le ⟨U.length, U, hU.1, rfl⟩ (by
        rintro n ⟨W, hW, rfl⟩
        exact hU.2 W hW)
    · exact le_csSup hbdd ⟨U, hU.1, rfl⟩

/-- If `U` is an optimal CLCSSeqSStr solution, then `optCLCSSeqSStrLen X Y P = U.length`. -/
theorem IsOptimalCLCSSeqSStr.optCLCSSeqSStrLen_eq {X Y P U : List α}
    (hU : IsOptimalCLCSSeqSStr X Y P U) :
    optCLCSSeqSStrLen X Y P = (U.length : WithBot ℕ) :=
  optCLCSSeqSStrLen_eq_coe_iff.mpr ⟨U, hU, rfl⟩

/-- Every valid candidate `Z` has length at most `optCLCSSeqSStrLen X Y P`. -/
theorem IsCommonSubseqSubstr.coe_length_le_optCLCSSeqSStrLen {X Y P Z : List α}
    (hZ : IsCommonSubseqSubstr X Y P Z) :
    (Z.length : WithBot ℕ) ≤ optCLCSSeqSStrLen X Y P := by
  rcases exists_isOptimalCLCSSeqSStr_of_isCommonSubseqSubstr hZ with ⟨U, hU⟩
  rw [hU.optCLCSSeqSStrLen_eq]
  exact WithBot.coe_le_coe.mpr (hU.2 Z hZ)

end Papers.arxiv_2308_01322
