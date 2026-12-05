module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Eisworth, "Galvin’s conjecture and
   weakly precipitous ideals", arXiv:2307.07369, https://arxiv.org/abs/2307.07369, DOI:
   https://doi.org/10.1090/proc/17299. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2307_07369.WinningPairs

import PaperLib.Topology.Metrizable.SierpinskiRat

/-!
# The Raghavan–Todorčević Construction

This module formalizes Section 5 (*The Raghavan–Todorčević Construction*) of Todd Eisworth,
*Galvin's Conjecture and Weakly Precipitous Ideals* (`arXiv:2307.07369`): an `ω`-stage tree
construction over `List ℕ` building, from any winning color pair `(i, j)` for `c` on `X ⊆ ℝ` of
cardinality `ℵ₁`, a subset `Y ⊆ X` homeomorphic to `ℚ` on which `c` assumes only the colors `i` and
`j` (`isWinningColorPair_exists_ratHomeomorph_subset`,
`isWinningColorPair_exists_ratHomeomorph_subset_aleph_one`,
`setIsWinningColorPair_exists_ratHomeomorph_subspace`,
`setIsWinningColorPair_exists_ratHomeomorph_subset`,
`exists_ratHomeomorph_subset_of_isWinningColorPair_finset`).

## Main declarations

- `Papers.arxiv_2307_07369.isWinningColorPair_exists_ratHomeomorph_subset`
- `Papers.arxiv_2307_07369.isWinningColorPair_exists_ratHomeomorph_subset_aleph_one`
- `Papers.arxiv_2307_07369.setIsWinningColorPair_exists_ratHomeomorph_subspace`
- `Papers.arxiv_2307_07369.setIsWinningColorPair_exists_ratHomeomorph_subset`
- `Papers.arxiv_2307_07369.exists_ratHomeomorph_subset_of_isWinningColorPair_finset`

## Source correspondence

- `main.tex` Section 5:
  - `isWinningColorPair_exists_ratHomeomorph_subset`
  - `isWinningColorPair_exists_ratHomeomorph_subset_aleph_one`
  - `setIsWinningColorPair_exists_ratHomeomorph_subspace`
  - `setIsWinningColorPair_exists_ratHomeomorph_subset`
  - `exists_ratHomeomorph_subset_of_isWinningColorPair_finset`

## Formalization notes

- In the proof of `\label{RT}` (Section 5), `\label{winner}`(3) gives that $\langle I_k, I_n\rangle$
  is $\langle i, j\rangle$-saturated for $k > n$ (non-symmetric when $i \neq j$ by
  `exists_disjoint_isStationary_isIdealPairSaturated_not_comm_aleph_one`). Setting
  $J(\sigma_n^\frown\langle m\rangle, n + 1) = I_m$ therefore orders sibling leaves by
  $m_2 > m_1 \implies \sigma_n^\frown\langle m_2\rangle \prec \sigma_n^\frown\langle m_1\rangle$
  (comparing the first index of disagreement via $\sigma(r) > \tau(r)$ while keeping proper
  extensions to the right, as in Raghavan–Todorčević 2020) so condition (c) holds for new leaves;
  also $Q_0 = \{\emptyset\}$ ($B_0 = \emptyset$, $L_0 = \{\emptyset\}$) and new candidate sets are
  intersected with $T(\sigma_n, n)$ so $T(\sigma_n^\frown\langle m\rangle, n + 1) \subseteq
  T(\sigma_n, n)$ holds pointwise.

## Formalization Notes

- None.
-/

@[expose] public section

open Cardinal Filter Order Set Topology TopologicalSpace

namespace Papers.arxiv_2307_07369

open Ideal

section TreeCombinatorics

/-- Strict tree-lexicographic order on `List ℕ` placing proper extensions to the right (`σ ≺ τ`
when `σ <+: τ` and `σ ≠ τ`) and ordering incomparable sequences by `b < a` at their first point of
disagreement (`σ = p ++ a :: s₁`, `τ = p ++ b :: s₂`). -/
private def rtLexLt (σ τ : List ℕ) : Prop :=
  (σ <+: τ ∧ σ ≠ τ) ∨
    ∃ (p : List ℕ) (a b : ℕ) (s₁ s₂ : List ℕ), σ = p ++ a :: s₁ ∧ τ = p ++ b :: s₂ ∧ b < a

private lemma eq_of_append_cons_prefix {p : List ℕ} {a b : ℕ} {s₁ s₂ : List ℕ}
    (h : p ++ a :: s₁ <+: p ++ b :: s₂) : a = b := by
  obtain ⟨t, ht⟩ := h; rw [List.append_assoc, List.cons_append] at ht
  injection List.append_cancel_left ht

private lemma prefix_or_split (σ τ : List ℕ) :
    σ <+: τ ∨ τ <+: σ ∨
      ∃ (p : List ℕ) (a b : ℕ) (s₁ s₂ : List ℕ), σ = p ++ a :: s₁ ∧ τ = p ++ b :: s₂ ∧ a ≠ b := by
  induction σ generalizing τ with
  | nil => exact Or.inl List.nil_prefix
  | cons x xs ih =>
    cases τ with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; rcases ih ys with h1 | h2 | ⟨p, a, b, s₁, s₂, hxs, hys, hab⟩
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h2⟩))
        · exact Or.inr (Or.inr ⟨x :: p, a, b, s₁, s₂,
            by simp only [List.cons_append, hxs], by simp only [List.cons_append, hys], hab⟩)
      · exact Or.inr (Or.inr ⟨[], x, y, xs, ys, rfl, rfl, hxy⟩)

private lemma rtLexLt_irrefl (σ : List ℕ) : ¬ rtLexLt σ σ := by
  rintro (⟨_, hne⟩ | ⟨p, a, b, s₁, s₂, h1, h2, hlt⟩)
  · exact hne rfl
  · exact hlt.ne (eq_of_append_cons_prefix ⟨[], by rw [List.append_nil, ← h1, h2]⟩).symm

private lemma rtLexLt_trichotomous (σ τ : List ℕ) : rtLexLt σ τ ∨ σ = τ ∨ rtLexLt τ σ := by
  rcases prefix_or_split σ τ with h1 | h2 | ⟨p, a, b, s₁, s₂, hσ, hτ, hab⟩
  · exact if heq : σ = τ then Or.inr (Or.inl heq) else Or.inl (Or.inl ⟨h1, heq⟩)
  · exact if heq : σ = τ then Or.inr (Or.inl heq) else Or.inr (Or.inr (Or.inl ⟨h2, Ne.symm heq⟩))
  · exact (lt_or_gt_of_ne hab).elim
      (fun hlt ↦ Or.inr (Or.inr (Or.inr ⟨p, b, a, s₂, s₁, hτ, hσ, hlt⟩)))
      (fun hgt ↦ Or.inl (Or.inr ⟨p, a, b, s₁, s₂, hσ, hτ, hgt⟩))

private lemma split_conflict_of_length_le {σ τ p q : List ℕ} {a b c d : ℕ} {s₁ s₂ t₁ t₂ : List ℕ}
    (hpq : p.length ≤ q.length) (hσ : σ = p ++ a :: s₁) (hτ : τ = p ++ b :: s₂) (hba : b < a)
    (hτ' : τ = q ++ c :: t₁) (hσ' : σ = q ++ d :: t₂) (hdc : d < c) : False := by
  obtain ⟨r, hr⟩ : p <+: q := List.prefix_of_prefix_length_le
    (hσ ▸ List.prefix_append p (a :: s₁)) (hσ' ▸ List.prefix_append q (d :: t₂)) hpq
  subst hr; cases r with
  | nil =>
    rw [List.append_nil] at hσ' hτ'
    have had : a = d := by injection List.append_cancel_left (hσ.symm.trans hσ')
    have hbc : b = c := by injection List.append_cancel_left (hτ.symm.trans hτ')
    omega
  | cons x xs =>
    rw [List.append_assoc, List.cons_append] at hσ' hτ'
    have hax : a = x := by injection List.append_cancel_left (hσ.symm.trans hσ')
    have hbx : b = x := by injection List.append_cancel_left (hτ.symm.trans hτ')
    exact hba.ne (hbx.trans hax.symm)

private lemma rtLexLt_asymm {σ τ : List ℕ} (h1 : rtLexLt σ τ) : ¬ rtLexLt τ σ := by
  intro h2; rcases h1 with ⟨hpref1, hne1⟩ | ⟨p, a, b, s₁, s₂, hσ, hτ, hba⟩
  · rcases h2 with ⟨hpref2, _⟩ | ⟨q, c, d, t₁, t₂, hτ', hσ', hdc⟩
    · exact hne1 (hpref1.eq_of_length (hpref1.length_le.antisymm hpref2.length_le))
    · rw [hσ', hτ'] at hpref1; exact hdc.ne (eq_of_append_cons_prefix hpref1)
  · rcases h2 with ⟨hpref2, _⟩ | ⟨q, c, d, t₁, t₂, hτ', hσ', hdc⟩
    · rw [hτ, hσ] at hpref2; exact hba.ne (eq_of_append_cons_prefix hpref2)
    · exact (le_total p.length q.length).elim
        (fun hpq ↦ split_conflict_of_length_le hpq hσ hτ hba hτ' hσ' hdc)
        (fun hqp ↦ split_conflict_of_length_le hqp hτ' hσ' hdc hσ hτ hba)

private lemma rtLexLt_snoc (σ : List ℕ) (m : ℕ) : rtLexLt σ (σ ++ [m]) :=
  Or.inl ⟨List.prefix_append σ [m], fun h ↦ by
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hlen; omega⟩

private lemma rtLexLt_snoc_snoc_of_lt (σ : List ℕ) {m₁ m₂ : ℕ} (h : m₁ < m₂) :
    rtLexLt (σ ++ [m₂]) (σ ++ [m₁]) := Or.inr ⟨σ, m₂, m₁, [], [], rfl, rfl, h⟩

private lemma rtLexLt_snoc_left_iff {σ τ : List ℕ} (hnot : ¬ σ <+: τ) (m : ℕ) :
    rtLexLt (σ ++ [m]) τ ↔ rtLexLt σ τ := by
  rcases prefix_or_split σ τ with h1 | h2 | ⟨p, a, b, s₁, s₂, hσ, hτ, hab⟩
  · exact (hnot h1).elim
  · have hne : τ ≠ σ := fun heq ↦ hnot (heq ▸ List.prefix_rfl)
    have h2' : τ <+: σ ++ [m] ∧ τ ≠ σ ++ [m] :=
      ⟨h2.trans (List.prefix_append σ [m]), fun heq ↦ hnot (heq ▸ List.prefix_append σ [m])⟩
    exact ⟨fun h ↦ (rtLexLt_asymm (Or.inl h2') h).elim,
      fun h ↦ (rtLexLt_asymm (Or.inl ⟨h2, hne⟩) h).elim⟩
  · have hσm : σ ++ [m] = p ++ a :: (s₁ ++ [m]) := by rw [hσ, List.append_assoc, List.cons_append]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨fun h ↦ (rtLexLt_asymm (Or.inr ⟨p, b, a, s₂, s₁ ++ [m], hτ, hσm, hlt⟩) h).elim,
        fun h ↦ (rtLexLt_asymm (Or.inr ⟨p, b, a, s₂, s₁, hτ, hσ, hlt⟩) h).elim⟩
    · exact ⟨fun _ ↦ Or.inr ⟨p, a, b, s₁, s₂, hσ, hτ, hgt⟩,
        fun _ ↦ Or.inr ⟨p, a, b, s₁ ++ [m], s₂, hσm, hτ, hgt⟩⟩

private lemma rtLexLt_snoc_right_iff {σ τ : List ℕ} (hnot : ¬ σ <+: τ) (m : ℕ) :
    rtLexLt τ (σ ++ [m]) ↔ rtLexLt τ σ := by
  have hne_σ : τ ≠ σ := fun heq ↦ hnot (heq ▸ List.prefix_rfl)
  have hne_σm : τ ≠ σ ++ [m] := fun heq ↦ hnot (heq ▸ List.prefix_append σ [m])
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases rtLexLt_trichotomous τ σ with hlt | heq | hgt
    · exact hlt
    · exact (hne_σ heq).elim
    · exact (rtLexLt_asymm h ((rtLexLt_snoc_left_iff hnot m).mpr hgt)).elim
  · rcases rtLexLt_trichotomous τ (σ ++ [m]) with hlt | heq | hgt
    · exact hlt
    · exact (hne_σm heq).elim
    · exact (rtLexLt_asymm h ((rtLexLt_snoc_left_iff hnot m).mp hgt)).elim

private def revListCode : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (revListCode xs) + 1

private def revListDecode : ℕ → List ℕ
  | 0 => []
  | n + 1 => (Nat.unpair n).1 :: revListDecode (Nat.unpair n).2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

private lemma revListDecode_code : ∀ l : List ℕ, revListDecode (revListCode l) = l
  | [] => by simp [revListCode, revListDecode]
  | x :: xs => by rw [revListCode, revListDecode, Nat.unpair_pair, revListDecode_code xs]

private lemma revListCode_decode : ∀ n : ℕ, revListCode (revListDecode n) = n
  | 0 => by simp [revListCode, revListDecode]
  | n + 1 => by
    have ih := revListCode_decode (Nat.unpair n).2
    rw [revListDecode, revListCode, ih, Nat.pair_unpair]
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

private lemma revListCode_lt_append : ∀ {w v : List ℕ}, w ≠ [] →
    revListCode v < revListCode (w ++ v)
  | [], _, hw => (hw rfl).elim
  | [x], v, _ => (Nat.right_le_pair x (revListCode v)).trans_lt (Nat.lt_succ_self _)
  | x :: y :: ws, _, _ => (revListCode_lt_append (List.cons_ne_nil y ws)).trans
      ((Nat.right_le_pair x _).trans_lt (Nat.lt_succ_self _))

/-- Bijection `ℕ ≃ List ℕ` enumerating every sequence strictly after all of its proper prefixes. -/
private def rtEnum : ℕ ≃ List ℕ where
  toFun n := (revListDecode n).reverse
  invFun l := revListCode l.reverse
  left_inv n := by simp only [List.reverse_reverse, revListCode_decode]
  right_inv l := by simp only [revListDecode_code, List.reverse_reverse]

private lemma rtEnum_zero : rtEnum 0 = [] := by simp [rtEnum, revListDecode]

private lemma symm_lt_of_prefix {n : ℕ} {τ : List ℕ} (hpref : τ <+: rtEnum n)
    (hne : τ ≠ rtEnum n) : rtEnum.symm τ < n := by
  obtain ⟨u, hu⟩ := hpref
  have hu_ne : u ≠ [] := fun h ↦ hne (by rw [← hu, h, List.append_nil])
  have hlt := revListCode_lt_append (v := τ.reverse) (List.reverse_ne_nil_iff.mpr hu_ne)
  rw [← List.reverse_append, hu] at hlt
  simpa only [rtEnum, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, List.reverse_reverse,
    revListCode_decode] using hlt

private lemma dropLast_snoc : ∀ (σ : List ℕ) (m : ℕ), (σ ++ [m]).dropLast = σ
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: xs, m => congrArg (x :: ·) (dropLast_snoc (y :: xs) m)

private lemma prefix_of_prefix_snoc {σ τ : List ℕ} {m : ℕ} (hpref : σ <+: τ ++ [m])
    (hne : σ ≠ τ ++ [m]) : σ <+: τ := by
  obtain ⟨u, hu⟩ := hpref; rcases List.eq_nil_or_concat u with rfl | ⟨u', x, hu'⟩
  · rw [List.append_nil] at hu; exact (hne hu).elim
  · rw [hu', List.concat_eq_append, ← List.append_assoc] at hu
    have hd := congrArg List.dropLast hu; rw [dropLast_snoc, dropLast_snoc] at hd; exact ⟨u', hd⟩

private lemma snoc_eq_snoc_iff {σ₁ σ₂ : List ℕ} {m₁ m₂ : ℕ} :
    σ₁ ++ [m₁] = σ₂ ++ [m₂] ↔ σ₁ = σ₂ ∧ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have h1 : σ₁ = σ₂ := by
    have hd := congrArg List.dropLast h; rwa [dropLast_snoc, dropLast_snoc] at hd
  subst h1; exact ⟨rfl, by injection List.append_cancel_left h⟩

private def rtBranch (n : ℕ) : Set (List ℕ) := {τ | ∃ k < n, τ = rtEnum k}

private def rtNodes (n : ℕ) : Set (List ℕ) :=
  {[]} ∪ {τ | ∃ k < n, τ = rtEnum k ∨ ∃ m : ℕ, τ = rtEnum k ++ [m]}

private def rtLeaves (n : ℕ) : Set (List ℕ) := rtNodes n \ rtBranch n

private lemma rtLeaves_zero : rtLeaves 0 = {[]} := by
  ext τ; simp only [rtLeaves, rtNodes, rtBranch, not_lt_zero, false_and, exists_false, ofPred_false,
    union_empty, sdiff_empty, mem_singleton_iff]

private lemma rtEnum_mem_rtLeaves (n : ℕ) : rtEnum n ∈ rtLeaves n := by
  refine ⟨?_, fun ⟨k, hkn, hkeq⟩ ↦ hkn.ne (rtEnum.injective hkeq).symm⟩
  cases n with
  | zero => exact Or.inl rtEnum_zero
  | succ r =>
    have hne : rtEnum (r + 1) ≠ [] := fun h ↦ by
      have := rtEnum.injective (h.trans rtEnum_zero.symm); omega
    let τ : List ℕ := (rtEnum (r + 1)).dropLast
    let m : ℕ := (rtEnum (r + 1)).getLast hne
    have hconcat : τ ++ [m] = rtEnum (r + 1) := List.dropLast_append_getLast hne
    have hτ_ne : τ ≠ rtEnum (r + 1) := fun heq ↦ by
      have hlen := congrArg List.length (heq.trans hconcat.symm)
      simp only [List.length_append, List.length_singleton] at hlen; omega
    exact Or.inr ⟨rtEnum.symm τ, symm_lt_of_prefix (hconcat ▸ List.prefix_append τ [m]) hτ_ne,
      Or.inr ⟨m, by rw [rtEnum.apply_symm_apply, hconcat]⟩⟩

private lemma snoc_notMem_rtNodes (n m : ℕ) : rtEnum n ++ [m] ∉ rtNodes n := by
  rintro (heq | ⟨k, hkn, hkeq | ⟨m', hm'⟩⟩)
  · rw [mem_singleton_iff, List.append_eq_nil_iff] at heq; exact List.cons_ne_nil m [] heq.2
  · have hlt := symm_lt_of_prefix (hkeq ▸ List.prefix_append (rtEnum n) [m])
      (fun h ↦ hkn.ne (rtEnum.injective h).symm)
    rw [rtEnum.symm_apply_apply] at hlt; omega
  · exact hkn.ne (rtEnum.injective (snoc_eq_snoc_iff.mp hm').1).symm

private lemma not_prefix_of_mem_rtLeaves {n : ℕ} {σ τ : List ℕ} (hσ : σ ∈ rtLeaves n)
    (hτ : τ ∈ rtLeaves n) (hne : σ ≠ τ) : ¬ σ <+: τ := by
  intro hpref; rcases hτ.1 with rfl | ⟨k, hkn, rfl | ⟨m, rfl⟩⟩
  · exact hne (List.prefix_nil.mp hpref)
  · exact hτ.2 ⟨k, hkn, rfl⟩
  · have hσ_pref : σ <+: rtEnum k := prefix_of_prefix_snoc hpref hne
    exact if hσk : σ = rtEnum k then hσ.2 ⟨k, hkn, hσk⟩
      else hσ.2 ⟨rtEnum.symm σ, (symm_lt_of_prefix hσ_pref hσk).trans hkn,
        (rtEnum.apply_symm_apply σ).symm⟩

private lemma rtLeaves_succ (n : ℕ) :
    rtLeaves (n + 1) = (rtLeaves n \ {rtEnum n}) ∪ {τ | ∃ m : ℕ, τ = rtEnum n ++ [m]} := by
  ext τ; refine ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩
  · rcases hτ.1 with rfl | ⟨k, hk_lt, rfl | ⟨m, rfl⟩⟩
    · exact (hτ.2 ⟨0, Nat.zero_lt_succ n, rtEnum_zero.symm⟩).elim
    · exact (hτ.2 ⟨k, hk_lt, rfl⟩).elim
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk_lt with hkn | rfl
      · exact Or.inl ⟨⟨Or.inr ⟨k, hkn, Or.inr ⟨m, rfl⟩⟩, fun ⟨r, hrn, hr⟩ ↦
          hτ.2 ⟨r, Nat.lt_succ_of_lt hrn, hr⟩⟩, fun heq ↦
            hτ.2 ⟨n, Nat.lt_succ_self n, mem_singleton_iff.mp heq⟩⟩
      · exact Or.inr ⟨m, rfl⟩
  · rcases hτ with ⟨hτ_in, hτ_ne⟩ | ⟨m, rfl⟩
    · refine ⟨hτ_in.1.elim Or.inl fun ⟨k, hkn, hk⟩ ↦ Or.inr ⟨k, Nat.lt_succ_of_lt hkn, hk⟩,
        fun ⟨r, hr_lt, hr⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hrn | rfl
      · exact hτ_in.2 ⟨r, hrn, hr⟩
      · exact hτ_ne (mem_singleton_iff.mpr hr)
    · refine ⟨Or.inr ⟨n, Nat.lt_succ_self n, Or.inr ⟨m, rfl⟩⟩, fun ⟨r, hr_lt, hr⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hrn | rfl
      · exact snoc_notMem_rtNodes n m (Or.inr ⟨r, hrn, Or.inl hr⟩)
      · have hlen := congrArg List.length hr
        simp only [List.length_append, List.length_singleton] at hlen; omega

private lemma countable_rtLeaves (n : ℕ) : (rtLeaves n).Countable := by
  have hsub : {τ | ∃ k < n, τ = rtEnum k ∨ ∃ m : ℕ, τ = rtEnum k ++ [m]} =
      ⋃ k : Fin n, ({rtEnum k.1} ∪ Set.range (fun m : ℕ ↦ rtEnum k.1 ++ [m])) := by
    ext τ; simp only [mem_ofPred_eq, mem_iUnion, mem_union, mem_singleton_iff, mem_range]
    exact ⟨fun ⟨k, hkn, hk⟩ ↦ ⟨⟨k, hkn⟩, hk.imp id fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩,
      fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk.imp id fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩⟩
  refine ((countable_singleton []).union ?_).mono sdiff_subset
  rw [hsub]; exact countable_iUnion fun _ ↦ (countable_singleton _).union (countable_range _)

end TreeCombinatorics

section RaghavanTodorcevicTheorem

variable {α κ : Type*} [LinearOrder α] [TopologicalSpace α]

private structure LeafAssignment (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) (n : ℕ) where
  pt : Fin n → α
  ideal : List ℕ → Order.Ideal (Set α)
  cand : List ℕ → Set α
  ideal_mem : ∀ τ ∈ rtLeaves n, ideal τ ∈ 𝕁
  cand_mem : ∀ τ ∈ rtLeaves n, cand τ ∈ (ideal τ).dualFilter
  color_leaf : ∀ (k : Fin n) (τ : List ℕ), τ ∈ rtLeaves n → ∀ b ∈ cand τ,
    (rtLexLt (rtEnum k.1) τ →
      ∃ h : pt k ≠ b, c ⟨s(pt k, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i) ∧
    (rtLexLt τ (rtEnum k.1) →
      ∃ h : pt k ≠ b, c ⟨s(pt k, b), mt Sym2.mk_isDiag_iff.mp h⟩ = j)
  pair_sat : ∀ σ ∈ rtLeaves n, ∀ τ ∈ rtLeaves n, rtLexLt σ τ →
    IsIdealPairSaturated c i j (ideal σ) (ideal τ)

private lemma exists_stage_point {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set α))} (hwin : IsWinningIdealFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) {n : ℕ} (S : LeafAssignment c i j 𝕁 n) :
    ∃ a ∈ S.cand (rtEnum n),
      IsColorWinner c i j 𝕁 (S.ideal (rtEnum n)) a ∧
      ∀ τ ∈ rtLeaves n, τ ≠ rtEnum n →
        (rtLexLt (rtEnum n) τ → IsColorLarge c (S.ideal τ) i (S.cand τ) a) ∧
        (rtLexLt τ (rtEnum n) → IsColorLarge c (S.ideal τ) j (S.cand τ) a) := by
  let σn : List ℕ := rtEnum n; have hσn : σn ∈ rtLeaves n := rtEnum_mem_rtLeaves n
  let Jn : Order.Ideal (Set α) := S.ideal σn
  have hJn_fn : Jn.IsFineNormal := hwin.isFineNormal (S.ideal_mem σn hσn)
  have : CountableInterFilter Jn.dualFilter :=
    isCountablyComplete_iff_countableInterFilter_dualFilter.mp
      (hJn_fn.isCountablyComplete_of_aleph0_lt_cof hcof)
  have : Jn.dualFilter.NeBot := dualFilter_neBot_iff.mpr hJn_fn.ne_top
  have : Countable {τ : List ℕ // τ ∈ rtLeaves n ∧ τ ≠ σn} := countable_coe_iff.mpr
    ((countable_rtLeaves n).mono (s₁ := {τ : List ℕ | τ ∈ rtLeaves n ∧ τ ≠ σn}) fun _ h ↦ h.1)
  let connSet : {τ : List ℕ // τ ∈ rtLeaves n ∧ τ ≠ σn} → Set α := fun τ ↦
    {a : α | (rtLexLt σn τ.1 → IsColorLarge c (S.ideal τ.1) i (S.cand τ.1) a) ∧
      (rtLexLt τ.1 σn → IsColorLarge c (S.ideal τ.1) j (S.cand τ.1) a)}
  have hconn_mem (τ : {τ : List ℕ // τ ∈ rtLeaves n ∧ τ ≠ σn}) : connSet τ ∈ Jn.dualFilter := by
    rcases rtLexLt_trichotomous σn τ.1 with hlt | heq | hgt
    · exact ((S.pair_sat σn hσn τ.1 τ.2.1 hlt).eventually_left_of_mem_dualFilter
        (S.cand_mem τ.1 τ.2.1)).mono fun _ ha ↦ ⟨fun _ ↦ ha, fun h ↦ (rtLexLt_asymm hlt h).elim⟩
    · exact (τ.2.2 heq.symm).elim
    · exact ((S.pair_sat τ.1 τ.2.1 σn hσn hgt).eventually_right_of_mem_dualFilter
        (S.cand_mem τ.1 τ.2.1)).mono fun _ ha ↦ ⟨fun h ↦ (rtLexLt_asymm hgt h).elim, fun _ ↦ ha⟩
  obtain ⟨a, ⟨⟨ha_cand, ha_win⟩, ha_conn⟩⟩ := Filter.nonempty_of_mem <| Filter.inter_mem
    (Filter.inter_mem (S.cand_mem σn hσn) (hwin.eventually_isColorWinner (S.ideal_mem σn hσn)))
    (countable_iInter_mem.mpr hconn_mem)
  refine ⟨a, ha_cand, ha_win, fun τ hτ hne ↦ ?_⟩
  have ha_τ : a ∈ connSet ⟨τ, hτ, hne⟩ := Set.mem_iInter.mp ha_conn ⟨τ, hτ, hne⟩; exact ha_τ

private noncomputable def nextLeafAssignment {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set α))} (hwin : IsWinningIdealFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (n : ℕ) (S : LeafAssignment c i j 𝕁 n) :
    {S' : LeafAssignment c i j 𝕁 (n + 1) //
      (∃ a ∈ S.cand (rtEnum n), S'.pt = Fin.snoc S.pt a ∧
        ∀ U : Set α, IsOpen U → a ∈ U → ∀ᶠ m in Filter.atTop, S'.cand (rtEnum n ++ [m]) ⊆ U) ∧
      (∀ τ ∈ rtLeaves n, τ ≠ rtEnum n → S'.cand τ ⊆ S.cand τ)} := by
  classical
  let σn : List ℕ := rtEnum n; have hσn : σn ∈ rtLeaves n := rtEnum_mem_rtLeaves n
  let hex := exists_stage_point hwin hcof S; let αn : α := hex.choose
  have hα_win : IsColorWinner c i j 𝕁 (S.ideal σn) αn := hex.choose_spec.2.1
  have hα_conn := hex.choose_spec.2.2
  let I_new : ℕ → Order.Ideal (Set α) := hα_win.choose
  let T_new : ℕ → Set α := hα_win.choose_spec.choose
  have hIT_spec := hα_win.choose_spec.choose_spec
  let candNext : List ℕ → Set α := fun τ ↦
    if h : ∃ m : ℕ, τ = σn ++ [m] then T_new h.choose ∩ S.cand σn
    else if rtLexLt σn τ then
      {b ∈ S.cand τ | ∃ hne : αn ≠ b, c ⟨s(αn, b), mt Sym2.mk_isDiag_iff.mp hne⟩ = i}
    else {b ∈ S.cand τ | ∃ hne : αn ≠ b, c ⟨s(αn, b), mt Sym2.mk_isDiag_iff.mp hne⟩ = j}
  have hcandNext_snoc (m : ℕ) : candNext (σn ++ [m]) = T_new m ∩ S.cand σn := by
    have hex_m : ∃ m' : ℕ, σn ++ [m] = σn ++ [m'] := ⟨m, rfl⟩
    dsimp only [candNext]; rw [dite_eq_left hex_m, (snoc_eq_snoc_iff.mp hex_m.choose_spec).2.symm]
  have hcandNext_old_pos : ∀ τ ∈ rtLeaves n, τ ≠ σn → candNext τ ∉ S.ideal τ := by
    intro τ hτ hne; dsimp only [candNext]
    rw [dite_eq_right fun ⟨m, hm⟩ ↦ snoc_notMem_rtNodes n m (hm ▸ hτ.1)]
    rcases rtLexLt_trichotomous σn τ with hlt | heq | hgt
    · rw [ite_eq_left hlt]; exact isColorLarge_iff.mp ((hα_conn τ hτ hne).1 hlt)
    · exact (hne heq.symm).elim
    · rw [ite_eq_right (rtLexLt_asymm hgt)]; exact isColorLarge_iff.mp ((hα_conn τ hτ hne).2 hgt)
  let idealNext : List ℕ → Order.Ideal (Set α) := fun τ ↦
    if h : ∃ m : ℕ, τ = σn ++ [m] then I_new h.choose
    else if hold : τ ∈ rtLeaves n ∧ τ ≠ σn then
      (hwin.exists_restrict_le (S.ideal_mem τ hold.1) (hcandNext_old_pos τ hold.1 hold.2)).choose
    else S.ideal τ
  have hidealNext_snoc (m : ℕ) : idealNext (σn ++ [m]) = I_new m := by
    have hex_m : ∃ m' : ℕ, σn ++ [m] = σn ++ [m'] := ⟨m, rfl⟩
    dsimp only [idealNext]; rw [dite_eq_left hex_m, (snoc_eq_snoc_iff.mp hex_m.choose_spec).2.symm]
  have hidealNext_old (τ : List ℕ) (hold : τ ∈ rtLeaves n ∧ τ ≠ σn) :
      idealNext τ ∈ 𝕁 ∧ (S.ideal τ).restrict (candNext τ) ≤ idealNext τ := by
    dsimp only [idealNext]
    rw [dite_eq_right fun ⟨m, hm⟩ ↦ snoc_notMem_rtNodes n m (hm ▸ hold.1.1), dite_eq_left hold]
    exact (hwin.exists_restrict_le (S.ideal_mem τ hold.1)
      (hcandNext_old_pos τ hold.1 hold.2)).choose_spec
  have hideal_mem : ∀ τ ∈ rtLeaves (n + 1), idealNext τ ∈ 𝕁 := fun τ hτ ↦
    (rtLeaves_succ n ▸ hτ).elim (fun ⟨h1, h2⟩ ↦ (hidealNext_old τ ⟨h1, h2⟩).1)
      fun ⟨m, hm⟩ ↦ hm ▸ (hidealNext_snoc m).symm ▸ (hIT_spec.1 m).1
  have hcand_mem : ∀ τ ∈ rtLeaves (n + 1), candNext τ ∈ (idealNext τ).dualFilter := by
    intro τ hτ; rcases rtLeaves_succ n ▸ hτ with ⟨hτ_in, hτ_ne⟩ | ⟨m, rfl⟩
    · exact mem_dualFilter_iff.mpr ((hidealNext_old τ ⟨hτ_in, hτ_ne⟩).2 (compl_mem_restrict _ _))
    · rw [hcandNext_snoc m, hidealNext_snoc m]
      exact Filter.inter_mem (hIT_spec.2.1 m)
        (mem_dualFilter_iff.mpr ((hIT_spec.1 m).2 (mem_dualFilter_iff.mp (S.cand_mem σn hσn))))
  have hcand_old_sub : ∀ τ ∈ rtLeaves n, τ ≠ σn → candNext τ ⊆ S.cand τ := by
    intro τ hτ _; dsimp only [candNext]
    rw [dite_eq_right fun ⟨m, hm⟩ ↦ snoc_notMem_rtNodes n m (hm ▸ hτ.1)]
    split_ifs <;> exact fun _ hb ↦ hb.1
  have hcolor_leaf (k : Fin (n + 1)) (τ : List ℕ) (hτ : τ ∈ rtLeaves (n + 1)) (b : α)
      (hb : b ∈ candNext τ) :
      (rtLexLt (rtEnum k.1) τ →
        ∃ h : Fin.snoc (α := fun _ ↦ α) S.pt αn k ≠ b,
          c ⟨s(Fin.snoc (α := fun _ ↦ α) S.pt αn k, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i) ∧
      (rtLexLt τ (rtEnum k.1) →
        ∃ h : Fin.snoc (α := fun _ ↦ α) S.pt αn k ≠ b,
          c ⟨s(Fin.snoc (α := fun _ ↦ α) S.pt αn k, b), mt Sym2.mk_isDiag_iff.mp h⟩ = j) := by
    rw [rtLeaves_succ] at hτ; refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp only [Fin.val_last, Fin.snoc_last]; rcases hτ with ⟨hτ_in, _⟩ | ⟨m, rfl⟩
      · dsimp only [candNext] at hb
        rw [dite_eq_right fun ⟨m, hm⟩ ↦ snoc_notMem_rtNodes n m (hm ▸ hτ_in.1)] at hb
        exact ⟨fun hlt ↦ by rw [ite_eq_left hlt] at hb; exact hb.2,
          fun hgt ↦ by rw [ite_eq_right (rtLexLt_asymm hgt)] at hb; exact hb.2⟩
      · rw [hcandNext_snoc m] at hb
        exact ⟨fun _ ↦ hIT_spec.2.2.2.1 m b hb.1,
          fun hgt ↦ (rtLexLt_asymm (rtLexLt_snoc σn m) hgt).elim⟩
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc]; rcases hτ with ⟨hτ_in, hτ_ne⟩ | ⟨m, rfl⟩
      · exact S.color_leaf r τ hτ_in b (hcand_old_sub τ hτ_in hτ_ne hb)
      · rw [hcandNext_snoc m] at hb
        have hnot_pref : ¬ σn <+: rtEnum r.1 := fun hpref ↦
          if heq : σn = rtEnum r.1 then r.2.ne (rtEnum.injective heq).symm
          else by
            have hlt := symm_lt_of_prefix hpref heq
            rw [rtEnum.symm_apply_apply] at hlt; exact lt_asymm r.2 hlt
        rw [rtLexLt_snoc_right_iff hnot_pref m, rtLexLt_snoc_left_iff hnot_pref m]
        exact S.color_leaf r σn hσn b hb.2
  have hpair_sat : ∀ σ ∈ rtLeaves (n + 1), ∀ τ ∈ rtLeaves (n + 1), rtLexLt σ τ →
      IsIdealPairSaturated c i j (idealNext σ) (idealNext τ) := by
    intro σ hσ τ hτ hlt
    have hσ_fn := hwin.isFineNormal (hideal_mem σ hσ)
    have hτ_fn := hwin.isFineNormal (hideal_mem τ hτ)
    rcases rtLeaves_succ n ▸ hσ with ⟨hσ_in, hσ_ne⟩ | ⟨m₁, rfl⟩
    · have hσ_le := ((S.ideal σ).le_restrict _).trans (hidealNext_old σ ⟨hσ_in, hσ_ne⟩).2
      rcases rtLeaves_succ n ▸ hτ with ⟨hτ_in, hτ_ne⟩ | ⟨m₂, rfl⟩
      · exact (S.pair_sat σ hσ_in τ hτ_in hlt).mono hσ_fn hτ_fn hσ_le
          (((S.ideal τ).le_restrict _).trans (hidealNext_old τ ⟨hτ_in, hτ_ne⟩).2)
      · rw [hidealNext_snoc m₂] at hτ_fn ⊢
        have hnot_pref := not_prefix_of_mem_rtLeaves hσn hσ_in (Ne.symm hσ_ne)
        exact (S.pair_sat σ hσ_in σn hσn ((rtLexLt_snoc_right_iff hnot_pref m₂).mp hlt)).mono
          hσ_fn hτ_fn hσ_le (hIT_spec.1 m₂).2
    · rw [hidealNext_snoc m₁] at hσ_fn ⊢
      rcases rtLeaves_succ n ▸ hτ with ⟨hτ_in, hτ_ne⟩ | ⟨m₂, rfl⟩
      · have hnot_pref := not_prefix_of_mem_rtLeaves hσn hτ_in (Ne.symm hτ_ne)
        exact (S.pair_sat σn hσn τ hτ_in ((rtLexLt_snoc_left_iff hnot_pref m₁).mp hlt)).mono
          hσ_fn hτ_fn (hIT_spec.1 m₁).2
          (((S.ideal τ).le_restrict _).trans (hidealNext_old τ ⟨hτ_in, hτ_ne⟩).2)
      · rw [hidealNext_snoc m₂] at hτ_fn ⊢; refine hIT_spec.2.2.1 m₂ m₁ ?_
        rcases lt_trichotomy m₂ m₁ with hlt_m | rfl | hgt_m
        · exact hlt_m
        · exact (rtLexLt_irrefl _ hlt).elim
        · exact (rtLexLt_asymm (rtLexLt_snoc_snoc_of_lt σn hgt_m) hlt).elim
  refine ⟨⟨Fin.snoc S.pt αn, idealNext, candNext, hideal_mem, hcand_mem, hcolor_leaf, hpair_sat⟩,
    ⟨⟨αn, hex.choose_spec.1, rfl, fun U hUo haU ↦ ?_⟩, hcand_old_sub⟩⟩
  exact (hIT_spec.2.2.2.2 U hUo haU).mono fun m hm ↦ by
    change candNext (σn ++ [m]) ⊆ U; rw [hcandNext_snoc m]; exact inter_subset_left.trans hm

/-- **The Raghavan–Todorčević Construction** (polymorphic order-topological form): on any
metrizable linear order `α` satisfying `ℵ₀ < Order.cof α`, if `(i, j)` is a winning pair of colors
for `c : {p : Sym2 α // ¬ p.IsDiag} → κ`, then there exists a subset `Y ⊆ α` homeomorphic to `ℚ`
on which `c` assumes only the colors `i` and `j`. -/
theorem isWinningColorPair_exists_ratHomeomorph_subset [MetrizableSpace α]
    {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ}
    (hwin_pair : IsWinningColorPair c i j) (hcof : ℵ₀ < Order.cof α) :
    ∃ Y : Set α, Nonempty (Y ≃ₜ ℚ) ∧ ∀ a ∈ Y, ∀ b ∈ Y, ∀ h : a ≠ b,
      c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i ∨
        c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = j := by
  obtain ⟨𝕁, ⟨J₀, hJ₀⟩, hwin⟩ := hwin_pair
  let stage0 : LeafAssignment c i j 𝕁 0 :=
    { pt := Fin.elim0, ideal := fun _ ↦ J₀, cand := fun _ ↦ Set.univ
      ideal_mem := fun _ _ ↦ hJ₀, cand_mem := fun _ _ ↦ Filter.univ_mem
      color_leaf := fun k ↦ Fin.elim0 k
      pair_sat := fun σ hσ τ hτ hlt ↦ by
        rw [rtLeaves_zero, mem_singleton_iff] at hσ hτ; subst hσ hτ
        exact (rtLexLt_irrefl [] hlt).elim }
  let stage : ∀ n : ℕ, LeafAssignment c i j 𝕁 n :=
    Nat.rec stage0 (fun n S ↦ (nextLeafAssignment hwin hcof n S).1)
  have hstage_succ (n : ℕ) : stage (n + 1) = (nextLeafAssignment hwin hcof n (stage n)).1 := rfl
  let αSeq : ℕ → α := fun n ↦ (stage (n + 1)).pt (Fin.last n)
  have hαSeq_spec (n : ℕ) : αSeq n ∈ (stage n).cand (rtEnum n) ∧
      (stage (n + 1)).pt = Fin.snoc (stage n).pt (αSeq n) ∧
      ∀ U : Set α, IsOpen U → αSeq n ∈ U →
        ∀ᶠ m in Filter.atTop, (stage (n + 1)).cand (rtEnum n ++ [m]) ⊆ U := by
    obtain ⟨a, ha_cand, hpt_eq, hconv⟩ := (nextLeafAssignment hwin hcof n (stage n)).2.1
    rw [← hstage_succ n] at hpt_eq hconv
    have ha_eq : αSeq n = a := by dsimp only [αSeq]; rw [hpt_eq, Fin.snoc_last]
    rw [ha_eq]; exact ⟨ha_cand, hpt_eq, hconv⟩
  have hpt_prefix : ∀ {k n : ℕ} (hkn : k < n), (stage n).pt ⟨k, hkn⟩ = αSeq k := by
    intro k n hkn; induction n with
    | zero => omega
    | succ r ih =>
      rw [(hαSeq_spec r).2.1]; rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hkr | rfl
      · have hcast : (⟨k, hkn⟩ : Fin (r + 1)) = (⟨k, hkr⟩ : Fin r).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]; exact ih hkr
      · have hlast : (⟨k, hkn⟩ : Fin (k + 1)) = Fin.last k := rfl; rw [hlast, Fin.snoc_last]
  have hpair_color {k n : ℕ} (hkn : k < n) : ∃ h : αSeq k ≠ αSeq n,
      c ⟨s(αSeq k, αSeq n), mt Sym2.mk_isDiag_iff.mp h⟩ = i ∨
        c ⟨s(αSeq k, αSeq n), mt Sym2.mk_isDiag_iff.mp h⟩ = j := by
    have hcol := (stage n).color_leaf ⟨k, hkn⟩ (rtEnum n) (rtEnum_mem_rtLeaves n)
      (αSeq n) (hαSeq_spec n).1
    rw [hpt_prefix hkn] at hcol
    rcases rtLexLt_trichotomous (rtEnum k) (rtEnum n) with hlt | heq | hgt
    · exact let ⟨hne, hi⟩ := hcol.1 hlt; ⟨hne, Or.inl hi⟩
    · exact (hkn.ne (rtEnum.injective heq)).elim
    · exact let ⟨hne, hj⟩ := hcol.2 hgt; ⟨hne, Or.inr hj⟩
  have hαSeq_inj : Function.Injective αSeq := fun k n hkn_eq ↦
    (lt_trichotomy k n).elim (fun hlt ↦ ((hpair_color hlt).choose hkn_eq).elim) fun h ↦
      h.elim id fun hgt ↦ ((hpair_color hgt).choose hkn_eq.symm).elim
  have hcand_shrink {k m r : ℕ} (hkr : k + 1 ≤ r) (hr_le : r ≤ rtEnum.symm (rtEnum k ++ [m])) :
      rtEnum k ++ [m] ∈ rtLeaves r ∧
        (stage r).cand (rtEnum k ++ [m]) ⊆ (stage (k + 1)).cand (rtEnum k ++ [m]) := by
    induction r, hkr using Nat.le_induction with
    | base => exact ⟨by rw [rtLeaves_succ]; exact Or.inr ⟨m, rfl⟩, Subset.rfl⟩
    | succ s _ ih =>
      have hs_lt : s < rtEnum.symm (rtEnum k ++ [m]) := Nat.lt_of_succ_le hr_le
      obtain ⟨hmem_s, hsub_s⟩ := ih hs_lt.le
      have hne_s : rtEnum k ++ [m] ≠ rtEnum s := fun heq ↦ by
        have h := congrArg rtEnum.symm heq; rw [rtEnum.symm_apply_apply] at h; exact hs_lt.ne h.symm
      refine ⟨by rw [rtLeaves_succ]; exact Or.inl ⟨hmem_s, hne_s⟩, ?_⟩
      rw [hstage_succ s]
      exact ((nextLeafAssignment hwin hcof s (stage s)).2.2 _ hmem_s hne_s).trans hsub_s
  let Y : Set α := Set.range αSeq
  have hY_rat : Nonempty (Y ≃ₜ ℚ) := by
    rw [TopologicalSpace.nonempty_subtype_homeomorph_rat_iff_preperfect]
    refine ⟨⟨αSeq 0, 0, rfl⟩, countable_range αSeq, preperfect_iff_nhds.mpr ?_⟩
    rintro _ ⟨k, rfl⟩ U hU; obtain ⟨V, hVU, hVo, hkV⟩ := mem_nhds_iff.mp hU
    obtain ⟨m, hmV⟩ := ((hαSeq_spec k).2.2 V hVo hkV).exists
    let km : ℕ := rtEnum.symm (rtEnum k ++ [m])
    have heq_km : rtEnum km = rtEnum k ++ [m] := rtEnum.apply_symm_apply _
    have hk_lt_km : k < km := by
      have hne : rtEnum k ≠ rtEnum km := fun h ↦ by
        have hlen := congrArg List.length (h.trans heq_km)
        simp only [List.length_append, List.length_singleton] at hlen; omega
      simpa only [rtEnum.symm_apply_apply] using
        symm_lt_of_prefix (heq_km ▸ List.prefix_append (rtEnum k) [m]) hne
    have hcand_sub : (stage km).cand (rtEnum km) ⊆ (stage (k + 1)).cand (rtEnum k ++ [m]) := by
      rw [heq_km]; exact (hcand_shrink (Nat.succ_le_of_lt hk_lt_km) le_rfl).2
    exact ⟨αSeq km, ⟨hVU (hmV (hcand_sub (hαSeq_spec km).1)), ⟨km, rfl⟩⟩,
      hαSeq_inj.ne hk_lt_km.ne'⟩
  refine ⟨Y, hY_rat, ?_⟩; rintro _ ⟨k, rfl⟩ _ ⟨n, rfl⟩ hne
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · exact (hpair_color hlt).choose_spec
  · exact (hne rfl).elim
  · obtain ⟨hne', hcol⟩ := hpair_color hgt
    rwa [show (⟨s(αSeq k, αSeq n), mt Sym2.mk_isDiag_iff.mp hne⟩ : {p : Sym2 α // ¬ p.IsDiag}) =
      ⟨s(αSeq n, αSeq k), mt Sym2.mk_isDiag_iff.mp hne'⟩ from Subtype.ext Sym2.eq_swap]

/-- Specialization of `isWinningColorPair_exists_ratHomeomorph_subset` to
`(ℵ₁ : Cardinal.{u}).ord.ToType` under Context 4.1
(`hemb : ∃ f : (ℵ₁ : Cardinal.{u}).ord.ToType → ℝ, @Topology.IsEmbedding _ _ T _ f`). -/
theorem isWinningColorPair_exists_ratHomeomorph_subset_aleph_one.{u} {κ : Type*}
    (T : TopologicalSpace (ℵ₁ : Cardinal.{u}).ord.ToType)
    {c : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} → κ} {i j : κ}
    (hwin : @IsWinningColorPair _ _ _ T c i j)
    (hemb : ∃ f : (ℵ₁ : Cardinal.{u}).ord.ToType → ℝ, @Topology.IsEmbedding _ _ T _ f) :
    ∃ Y : Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      Nonempty (@Homeomorph Y ℚ (instTopologicalSpaceSubtype) _) ∧
      ∀ a ∈ Y, ∀ b ∈ Y, ∀ h : a ≠ b,
        c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i ∨
          c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = j := by
  let _ := T
  obtain ⟨f, hf⟩ := hemb
  have : MetrizableSpace (ℵ₁ : Cardinal.{u}).ord.ToType := hf.metrizableSpace
  have hcof : ℵ₀ < Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]; exact aleph0_lt_aleph_one
  exact isWinningColorPair_exists_ratHomeomorph_subset hwin hcof

end RaghavanTodorcevicTheorem

section SubspaceRaghavanTodorcevic

private def subtypeImageHomeomorph {E : Type*} [TopologicalSpace E] (X : Set E) (Y₀ : Set X) :
    Y₀ ≃ₜ (Subtype.val '' Y₀ : Set E) where
  toFun y := ⟨y.1.1, y.1, y.2, rfl⟩
  invFun z := ⟨⟨z.1, Subtype.coe_image_subset X Y₀ z.2⟩, by
    rcases z with ⟨_, ⟨w, hwY₀, rfl⟩⟩; exact hwY₀⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The Raghavan–Todorčević Construction** (`\label{RT}`, subspace form on a metrizable ambient
space `E`): if `(i, j)` is a winning pair of colors for `c : {p : Sym2 X // ¬ p.IsDiag} → κ` on
`X : Set E`, then there exists `Y₀ : Set X` homeomorphic to `ℚ` on which `c` assumes only the
colors `i` and `j`. -/
theorem setIsWinningColorPair_exists_ratHomeomorph_subspace.{u} {E : Type u} [TopologicalSpace E]
    [MetrizableSpace E] {κ : Type*} {X : Set E} {c : {p : Sym2 X // ¬ p.IsDiag} → κ} {i j : κ}
    (hwin : SetIsWinningColorPair X c i j) :
    ∃ Y₀ : Set X, Nonempty (Y₀ ≃ₜ ℚ) ∧
      ∀ a ∈ Y₀, ∀ b ∈ Y₀, ∀ h : a ≠ b,
        c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i ∨
          c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = j := by
  obtain ⟨e, hwin_Ω⟩ := hwin
  let _ : TopologicalSpace (ℵ₁ : Cardinal.{u}).ord.ToType :=
    TopologicalSpace.induced e inferInstance
  let he_homeo : (ℵ₁ : Cardinal.{u}).ord.ToType ≃ₜ X :=
    { toEquiv := e, continuous_toFun := continuous_iff_le_induced.mpr le_rfl
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hU
        have hpre : e.invFun ⁻¹' (e ⁻¹' V) = V := by ext x; simp
        rwa [hpre] }
  have : MetrizableSpace (ℵ₁ : Cardinal.{u}).ord.ToType := he_homeo.isEmbedding.metrizableSpace
  have hcof : ℵ₀ < Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]; exact aleph0_lt_aleph_one
  obtain ⟨Z, ⟨hZ_rat⟩, hZ_col⟩ :=
    isWinningColorPair_exists_ratHomeomorph_subset hwin_Ω hcof
  refine ⟨he_homeo '' Z, ⟨(he_homeo.image Z).symm.trans hZ_rat⟩, ?_⟩
  rintro _ ⟨x, hxZ, rfl⟩ _ ⟨y, hyZ, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg he_homeo h)
  have hpair : (⟨s(he_homeo x, he_homeo y), mt Sym2.mk_isDiag_iff.mp hne⟩ :
      {p : Sym2 X // ¬ p.IsDiag}) = sym2OffDiag e ⟨s(x, y), mt Sym2.mk_isDiag_iff.mp hxy⟩ :=
    Subtype.ext rfl
  rw [hpair]; exact hZ_col x hxZ y hyZ hxy

/-- **The Raghavan–Todorčević Construction** (`\label{RT}`, ambient subset form on `X ⊆ ℝ`): if
`(i, j)` is a winning pair of colors for `c : {p : Sym2 X // ¬ p.IsDiag} → κ` on `X : Set ℝ`, then
there exists a subset `Y ⊆ X` homeomorphic to `ℚ` on which `c` assumes only the colors `i` and
`j`. -/
theorem setIsWinningColorPair_exists_ratHomeomorph_subset {κ : Type*} {X : Set ℝ}
    {c : {p : Sym2 X // ¬ p.IsDiag} → κ} {i j : κ} (hwin : SetIsWinningColorPair X c i j) :
    ∃ Y : Set ℝ, ∃ hYX : Y ⊆ X, Nonempty (Y ≃ₜ ℚ) ∧
      ∀ a (ha : a ∈ Y) b (hb : b ∈ Y) (h : a ≠ b),
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = i ∨
        c ⟨s(⟨a, hYX ha⟩, ⟨b, hYX hb⟩),
          mt Sym2.mk_isDiag_iff.mp (Subtype.ext_iff.not.mpr h)⟩ = j := by
  obtain ⟨Y₀, ⟨hY₀_rat⟩, hY₀_col⟩ := setIsWinningColorPair_exists_ratHomeomorph_subspace hwin
  refine ⟨Subtype.val '' Y₀, Subtype.coe_image_subset X Y₀,
    ⟨(subtypeImageHomeomorph X Y₀).symm.trans hY₀_rat⟩, ?_⟩
  rintro _ ⟨a, haY₀, rfl⟩ _ ⟨b, hbY₀, rfl⟩ hne
  exact hY₀_col a haY₀ b hbY₀ (Subtype.ext_iff.not.mpr hne)

/-- **The Raghavan–Todorčević Construction** (`\label{RT}`, 2-element `Finset` coloring form): for
`X : Set ℝ` and `c : {s : Finset X // s.card = 2} → Fin l`, if `(i, j)` is a winning pair of colors
for `c ∘ offDiagEquivFinsetCardTwo X`, then there exists `Y₀ : Set X` homeomorphic to `ℚ`
(with ambient image `Y = Subtype.val '' Y₀ ⊆ X` also homeomorphic to `ℚ`) such that every 2-element
subset `s ⊆ Y₀` satisfies `c s = i ∨ c s = j`. -/
theorem exists_ratHomeomorph_subset_of_isWinningColorPair_finset {l : ℕ} {X : Set ℝ}
    (c : {s : Finset X // s.card = 2} → Fin l) {i j : Fin l}
    (hwin : SetIsWinningColorPair X (c ∘ offDiagEquivFinsetCardTwo X) i j) :
    ∃ Y₀ : Set X, Nonempty (Y₀ ≃ₜ ℚ) ∧
      Nonempty ((Subtype.val '' Y₀ : Set ℝ) ≃ₜ ℚ) ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ Y₀ → c s = i ∨ c s = j := by
  obtain ⟨Y₀, ⟨hY₀_rat⟩, hY₀_col⟩ := setIsWinningColorPair_exists_ratHomeomorph_subspace hwin
  refine ⟨Y₀, ⟨hY₀_rat⟩, ⟨(subtypeImageHomeomorph X Y₀).symm.trans hY₀_rat⟩, ?_⟩
  have hmem := (forall_finsetCardTwo_subset_iff c Y₀ ({i, j} : Set (Fin l))).mpr
    fun a ha b hb h ↦ by
      simpa only [Function.comp_apply, mem_insert_iff, mem_singleton_iff] using
        hY₀_col a ha b hb h
  intro s hs; simpa only [mem_insert_iff, mem_singleton_iff] using hmem s hs

end SubspaceRaghavanTodorcevic

end Papers.arxiv_2307_07369
