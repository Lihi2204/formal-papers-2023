module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louisa F. Barnsley, Michael F. Barnsley,
   "Blowups and Tops of Overlapping Iterated Function Systems", arXiv:2302.10372,
   https://arxiv.org/abs/2302.10372v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10372.Preliminaries
public import Mathlib.Data.List.Lex
public import Mathlib.Order.PiLex

/-!
# Fractal Tops, Shift Invariance, Truncated Top Addresses, and Reversible Top Sequences

This module formalizes under standard Lean axioms the theory of fractal tops, top addresses, the
tops dynamical system, shift invariance, truncated top addresses, and reversible top sequences for
hyperbolic iterated function systems from Louisa F. Barnsley and Michael F. Barnsley, *Blowups and
Tops of Overlapping Iterated Function Systems* (`arXiv:2302.10372v1`):

1. **Fractal-top lexicographical ordering**: over any finite linearly ordered alphabet $\iota$
   (such as $\mathrm{Fin}\,m$), smaller branch indices carry higher fractal-top priority
   ($1 >_{\mathrm{top}} 2 >_{\mathrm{top}} \dots >_{\mathrm{top}} m$). We define `TopLexLe` and
   `TopLexLt` on $\mathbb{N} \to \iota$ and `TopWordLt` and `TopWordLe` on `Dynamics.Word ι`,
   establish linear-order and prepend/append invariances, and characterize `TopLexLt` via
   `Dynamics.seqRestrict`.
2. **Maximum top address of closed symbolic subsets**: coordinatewise construction of the unique
   `TopLexLe`-greatest element `maxTopSeq` of any nonempty closed $C \subseteq (\mathbb{N} \to
   \iota)$ and recursive identity $\max_{\mathrm{top}}(C) = j_0 \, \max_{\mathrm{top}}\{\mathbf{m}
   \mid j_0 \mathbf{m} \in C\}$.
3. **Top address map, top address space, fractal top, and tops dynamical system**: `topAddressMap`
   ($\tau : A \to \Sigma$), `topAddressSet` ($\Sigma_{\mathrm{top}} = \tau(A)$), `fractalTop`,
   `piTop` / `piTopEquiv` ($\pi_{\mathrm{top}} : \Sigma_{\mathrm{top}} \simeq A$), disjoint
   partition `topPartitionPiece` ($A_i = f_i(A) \setminus \bigcup_{j < i} f_j(A)$),
   `topBranchIndex`, and `topsStepMap` ($x \mapsto f_{i(x)}^{-1}(x)$).
4. **Shift invariance and orbit itinerary**: shift conjugacy $\sigma(\tau(x)) = \tau(T(x))$,
   orbit itinerary equality, prepend closure $1\tau(A) \subseteq \tau(A)$, and total shift
   invariance $\Sigma_{\mathrm{top}} = \sigma(\Sigma_{\mathrm{top}})$.
5. **Truncated top addresses and truncated $\pi_{\mathrm{top}}$**: `truncatedTopAddressSet`
   ($\Sigma_{\mathrm{top}, n}$), `piTopWord`, prefix equivalence $x \in \pi_{\mathrm{top}}(w) \iff
   \tau(x)|_{|w|} = w$, disjointness and covering, $\pi_{\mathrm{top}}(i :: w) \subseteq
   f_i(\pi_{\mathrm{top}}(w))$ with equality at `minTopIndex`, and left/right truncation stability.
6. **Reversible top addresses and concrete overlapping systems**: `IsReversibleTopSeq`, universal
   reversibility of `constMinTopSeq`, and analysis of `example3IFS` ($f_0(x) = 2x/3$,
   $f_1(x) = 2x/3 + 1/3$) and `example4IFS` ($f_0(x) = 2x/3$, $f_1(x) = 1 - 2x/3$) on $[0, 1]$.

## Main declarations

- `Papers.arxiv_2302_10372.TopLexLe`, `Papers.arxiv_2302_10372.TopLexLt`,
  `Papers.arxiv_2302_10372.TopWordLt`, `Papers.arxiv_2302_10372.TopWordLe`,
  `Papers.arxiv_2302_10372.topLexLt_iff_exists_seqRestrict`,
  `Papers.arxiv_2302_10372.minTopIndex`, `Papers.arxiv_2302_10372.constMinTopSeq`
- `Papers.arxiv_2302_10372.exists_isGreatest_topLex_of_isClosed`,
  `Papers.arxiv_2302_10372.maxTopSeq`,
  `Papers.arxiv_2302_10372.maxTopSeq_eq_seqPrepend_maxTopSeq`
- `Papers.arxiv_2302_10372.topAddressMap`, `Papers.arxiv_2302_10372.topAddressSet`,
  `Papers.arxiv_2302_10372.fractalTop`, `Papers.arxiv_2302_10372.piTop`,
  `Papers.arxiv_2302_10372.piTopEquiv`, `Papers.arxiv_2302_10372.topPartitionPiece`,
  `Papers.arxiv_2302_10372.topBranchIndex`, `Papers.arxiv_2302_10372.topsStepMap`
- `Papers.arxiv_2302_10372.seqShift_topAddressMap`,
  `Papers.arxiv_2302_10372.topAddressMap_eq_topBranchIndex_iterate`,
  `Papers.arxiv_2302_10372.image_seqPrepend_minTopIndex_subset_topAddressSet`,
  `Papers.arxiv_2302_10372.topAddressSet_eq_image_seqShift`
- `Papers.arxiv_2302_10372.truncatedTopAddressSet`, `Papers.arxiv_2302_10372.piTopWord`,
  `Papers.arxiv_2302_10372.coe_mem_piTopWord_iff`,
  `Papers.arxiv_2302_10372.piTopWord_cons_subset_image`,
  `Papers.arxiv_2302_10372.piTopWord_seqRestrict_subset_image_tail`,
  `Papers.arxiv_2302_10372.image_invBranch_piTopWord_minTopIndex_cons`,
  `Papers.arxiv_2302_10372.tail_and_dropLast_mem_truncatedTopAddressSet`
- `Papers.arxiv_2302_10372.IsReversibleTopSeq`,
  `Papers.arxiv_2302_10372.isReversibleTopSeq_constMinTopSeq`,
  `Papers.arxiv_2302_10372.example3IFS`, `Papers.arxiv_2302_10372.attractor_example3IFS`,
  `Papers.arxiv_2302_10372.isReversibleTopSeq_example3IFS_const_zero`,
  `Papers.arxiv_2302_10372.isReversibleTopSeq_example3IFS_const_one`,
  `Papers.arxiv_2302_10372.example4IFS`, `Papers.arxiv_2302_10372.attractor_example4IFS`,
  `Papers.arxiv_2302_10372.isReversibleTopSeq_example4IFS_const_zero`,
  `Papers.arxiv_2302_10372.isReversibleTopSeq_example4IFS_alt01`,
  `Papers.arxiv_2302_10372.isReversibleTopSeq_example4IFS_alt10`,
  `Papers.arxiv_2302_10372.const_one_not_mem_topAddressSet_example4IFS`

## Source correspondence

- `strichartz-barnsleyF1.tex`:
  - Section 5.1 (`\label{ftopssubsection}`, lines 503–631): `\label{lemma1}`, top address map
    $\tau$, $\Sigma_{\mathrm{top}}$, fractal top, tops dynamical system, `\label{proposition1}`
    shift invariance, $\Sigma_{\mathrm{top}, n}$, $\pi_{\mathrm{top}}(\mathbf{k}|n)$, and
    left/right truncation stability (lines 626–630).
  - Section 5.2 (`\label{topblowupsec}`, lines 731–793): reversible top addresses, universal
    reversibility of $\overline{1}$, and the two one-dimensional overlapping examples.

## Formalization notes

- In Section 5.2, Example 4 (`strichartz-barnsleyF1.tex`, lines 775–777, `arXiv:2302.10372v1`),
  for $f_1(x) = 2x/3$ and $f_2(x) = 1 - 2x/3$ on $[0, 1]$ under fractal-top priority
  ($1 >_{\mathrm{top}} 2$), $\overline{1}$, $\overline{12}$, and $\overline{21}$ belong to
  $\Sigma_{\mathrm{top}}$ and are reversible, whereas $\overline{2} \notin \Sigma_{\mathrm{top}}$
  since $f_{22}([0, 1]) = [1/3, 7/9] \subseteq f_1([0, 1]) \cup f_{21}([0, 1])$. See
  `not_mem_truncatedTopAddressSet_example4IFS_one_one` and
  `const_one_not_mem_topAddressSet_example4IFS`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10372

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

/-! ### 1. Fractal-Top Lexicographical Order on Sequences and Finite Words -/

section TopLexOrder

variable {ι : Type*} [LinearOrder ι]

/-- Fractal-top non-strict order $\mathbf{k} \le_{\mathrm{top}} \mathbf{j}$ on $\mathbb{N} \to
\iota$, defined by `toLex j ≤ toLex k` (smaller branch indices carry higher top priority). -/
def TopLexLe (k j : ℕ → ι) : Prop := toLex j ≤ toLex k

/-- Fractal-top strict order $\mathbf{k} <_{\mathrm{top}} \mathbf{j}$ on $\mathbb{N} \to \iota$,
defined by `toLex j < toLex k`. -/
def TopLexLt (k j : ℕ → ι) : Prop := toLex j < toLex k

/-- Fractal-top strict order $w <_{\mathrm{top}} c$ on finite words (`List.Lex (· < ·) c w`). -/
def TopWordLt (w c : Dynamics.Word ι) : Prop := List.Lex (· < ·) c w

/-- Fractal-top non-strict order $w \le_{\mathrm{top}} c$ on `Dynamics.Word ι`. -/
def TopWordLe (w c : Dynamics.Word ι) : Prop := TopWordLt w c ∨ w = c

lemma topLexLe_def (k j : ℕ → ι) : TopLexLe k j = (toLex j ≤ toLex k) := rfl
lemma topLexLt_def (k j : ℕ → ι) : TopLexLt k j = (toLex j < toLex k) := rfl
lemma topWordLt_def (w c : Dynamics.Word ι) : TopWordLt w c = List.Lex (· < ·) c w := rfl
lemma topWordLe_def (w c : Dynamics.Word ι) : TopWordLe w c = (TopWordLt w c ∨ w = c) := rfl
@[simp] lemma topLexLe_refl (j : ℕ → ι) : TopLexLe j j := le_rfl
@[simp] lemma topLexLt_irrefl (j : ℕ → ι) : ¬ TopLexLt j j := lt_irrefl (toLex j)
lemma topLexLe_trans {l k j : ℕ → ι} (h₁ : TopLexLe l k) (h₂ : TopLexLe k j) : TopLexLe l j :=
  h₂.trans h₁
lemma topLexLe_antisymm {k j : ℕ → ι} (h₁ : TopLexLe k j) (h₂ : TopLexLe j k) : k = j :=
  toLex.injective (le_antisymm h₂ h₁)
lemma topLexLe_total (k j : ℕ → ι) : TopLexLe k j ∨ TopLexLe j k := le_total (toLex j) (toLex k)
lemma topLexLt_trans {l k j : ℕ → ι} (h₁ : TopLexLt l k) (h₂ : TopLexLt k j) : TopLexLt l j :=
  h₂.trans h₁
lemma topLexLt_asymm {k j : ℕ → ι} (h : TopLexLt k j) : ¬ TopLexLt j k := lt_asymm h
lemma TopLexLt.topLexLe {k j : ℕ → ι} (h : TopLexLt k j) : TopLexLe k j := h.le
lemma not_topLexLe_iff_topLexLt {k j : ℕ → ι} : ¬ TopLexLe k j ↔ TopLexLt j k := not_le
lemma not_topLexLt_iff_topLexLe {k j : ℕ → ι} : ¬ TopLexLt k j ↔ TopLexLe j k := not_lt

lemma topLexLt_trichotomy (k j : ℕ → ι) : TopLexLt k j ∨ k = j ∨ TopLexLt j k :=
  (lt_trichotomy (toLex j) (toLex k)).imp id <| Or.imp (fun h ↦ toLex.injective h.symm) id

lemma topLexLe_iff_topLexLt_or_eq {k j : ℕ → ι} : TopLexLe k j ↔ TopLexLt k j ∨ k = j := by
  rw [TopLexLe, TopLexLt, le_iff_lt_or_eq]
  exact or_congr_right ⟨fun h ↦ toLex.injective h.symm, fun h ↦ h ▸ rfl⟩

/-- First-difference characterization of `TopLexLt`. -/
theorem topLexLt_iff {k j : ℕ → ι} :
    TopLexLt k j ↔ ∃ n : ℕ, (∀ m < n, j m = k m) ∧ j n < k n := Iff.rfl
/-- If $j_0 < k_0$, then $\mathbf{j}$ has strictly higher fractal-top priority than $\mathbf{k}$. -/
theorem topLexLt_of_head_lt {k j : ℕ → ι} (h : j 0 < k 0) : TopLexLt k j :=
  ⟨0, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, h⟩
/-- If $\mathbf{k} \le_{\mathrm{top}} \mathbf{j}$, then $j_0 \le k_0$. -/
theorem head_le_of_topLexLe {k j : ℕ → ι} (h : TopLexLe k j) : j 0 ≤ k 0 := by
  by_contra! hlt; exact (topLexLt_of_head_lt hlt).not_ge h

/-- Prepending a common symbol $i \in \iota$ preserves and reflects `TopLexLt`. -/
@[simp, grind =] theorem topLexLt_seqPrepend_iff {i : ι} {k j : ℕ → ι} :
    TopLexLt (Dynamics.seqPrepend i k) (Dynamics.seqPrepend i j) ↔ TopLexLt k j := by
  rw [topLexLt_iff, topLexLt_iff]; constructor
  · rintro ⟨n, heq, hlt⟩; cases n with
    | zero => simp at hlt
    | succ n =>
      exact ⟨n, fun m hm ↦ by simpa using heq (m + 1) (Nat.succ_lt_succ hm), by simpa using hlt⟩
  · rintro ⟨n, heq, hlt⟩; refine ⟨n + 1, fun m hm ↦ ?_, by simpa using hlt⟩
    cases m with | zero => rfl | succ m => simpa using heq m (Nat.succ_lt_succ_iff.mp hm)

/-- Prepending a common symbol $i \in \iota$ preserves and reflects `TopLexLe`. -/
@[simp, grind =] theorem topLexLe_seqPrepend_iff {i : ι} {k j : ℕ → ι} :
    TopLexLe (Dynamics.seqPrepend i k) (Dynamics.seqPrepend i j) ↔ TopLexLe k j := by
  rw [← not_topLexLt_iff_topLexLe, topLexLt_seqPrepend_iff, not_topLexLt_iff_topLexLe]

/-- Prepending a common finite word $w \in \iota^*$ preserves and reflects `TopLexLt`. -/
@[simp] theorem topLexLt_seqAppendWord_iff {w : Dynamics.Word ι} {k j : ℕ → ι} :
    TopLexLt (Dynamics.seqAppendWord w k) (Dynamics.seqAppendWord w j) ↔ TopLexLt k j := by
  induction w with | nil => rfl | cons a u ih =>
    simp only [Dynamics.seqAppendWord_cons, topLexLt_seqPrepend_iff, ih]

/-- Prepending a common finite word $w \in \iota^*$ preserves and reflects `TopLexLe`. -/
@[simp] theorem topLexLe_seqAppendWord_iff {w : Dynamics.Word ι} {k j : ℕ → ι} :
    TopLexLe (Dynamics.seqAppendWord w k) (Dynamics.seqAppendWord w j) ↔ TopLexLe k j := by
  rw [← not_topLexLt_iff_topLexLe, topLexLt_seqAppendWord_iff, not_topLexLt_iff_topLexLe]

@[simp] lemma topWordLt_irrefl (w : Dynamics.Word ι) : ¬ TopWordLt w w :=
  fun h ↦ irrefl_of (List.Lex (· < ·)) w h
@[simp] lemma not_topWordLt_nil_left (c : Dynamics.Word ι) : ¬ TopWordLt [] c :=
  fun h ↦ by cases h
lemma topWordLt_asymm {w c : Dynamics.Word ι} (h : TopWordLt w c) : ¬ TopWordLt c w :=
  Std.Asymm.asymm c w h

lemma topWordLt_trichotomy (w c : Dynamics.Word ι) : TopWordLt w c ∨ w = c ∨ TopWordLt c w := by
  by_cases h₁ : TopWordLt w c; · exact Or.inl h₁
  by_cases h₂ : TopWordLt c w; · exact Or.inr (Or.inr h₂)
  exact Or.inr (Or.inl (Std.Trichotomous.trichotomous c w h₁ h₂).symm)

lemma topWordLt_trans {u w c : Dynamics.Word ι} (h₁ : TopWordLt u w) (h₂ : TopWordLt w c) :
    TopWordLt u c :=
  (IsOrderConnected.conn (lt := List.Lex (· < ·)) c u w h₂).resolve_right (topWordLt_asymm h₁)

@[simp, grind =] lemma topWordLt_singleton_iff {a b : ι} : TopWordLt [b] [a] ↔ a < b :=
  List.lex_singleton_iff a b
lemma topWordLt_of_head_lt {a b : ι} (h : a < b) (w c : Dynamics.Word ι) :
    TopWordLt (b :: w) (a :: c) := List.Lex.rel h
@[simp, grind =] theorem topWordLt_cons_cons_iff {i : ι} {w c : Dynamics.Word ι} :
    TopWordLt (i :: w) (i :: c) ↔ TopWordLt w c := List.lex_cons_iff
@[simp] theorem topWordLt_append_left_iff {p w c : Dynamics.Word ι} :
    TopWordLt (p ++ w) (p ++ c) ↔ TopWordLt w c := by
  induction p with | nil => rfl | cons a u ih =>
    simp only [List.cons_append, topWordLt_cons_cons_iff, ih]

/-- For equal-length words $w, c$, $w <_{\mathrm{top}} c$ is preserved under right extensions. -/
theorem topWordLt_append_right_of_length_eq {w c t₁ t₂ : Dynamics.Word ι}
    (hlen : c.length = w.length) (h : TopWordLt w c) : TopWordLt (w ++ t₁) (c ++ t₂) := by
  induction c generalizing w with
  | nil =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hw; exact (not_topWordLt_nil_left [] h).elim
  | cons a u ih =>
    cases w with
    | nil => simp at hlen
    | cons b v =>
      rcases h with _ | hab | huv
      · exact List.Lex.rel hab
      · exact List.Lex.cons (ih (Nat.succ.inj hlen) huv)

/-- Strict fractal-top dominance on length-$n$ prefixes implies `TopLexLt` on the full addresses. -/
theorem topWordLt_seqRestrict_imp_topLexLt {k c : ℕ → ι} {n : ℕ}
    (h : TopWordLt (Dynamics.seqRestrict k n) (Dynamics.seqRestrict c n)) : TopLexLt k c := by
  induction n generalizing k c with
  | zero => exact (not_topWordLt_nil_left _ h).elim
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ] at h
    by_cases h0 : c 0 = k 0
    · rw [h0, topWordLt_cons_cons_iff] at h
      have hprep : TopLexLt (Dynamics.seqPrepend (k 0) (Dynamics.seqShift k))
          (Dynamics.seqPrepend (k 0) (Dynamics.seqShift c)) := topLexLt_seqPrepend_iff.mpr (ih h)
      rwa [Dynamics.seqPrepend_zero_seqShift, ← h0, Dynamics.seqPrepend_zero_seqShift] at hprep
    · exact (lt_or_gt_of_ne h0).elim topLexLt_of_head_lt
        fun hgt ↦ (hgt.not_ge (List.head_le_of_lt h)).elim

/-- Finite-prefix characterization of `TopLexLt`: $\mathbf{k} <_{\mathrm{top}} \mathbf{c}$ iff
$\mathbf{k}|_n <_{\mathrm{top}} \mathbf{c}|_n$ for some truncation depth $n \in \mathbb{N}$. -/
theorem topLexLt_iff_exists_seqRestrict {k c : ℕ → ι} :
    TopLexLt k c ↔ ∃ n : ℕ, TopWordLt (Dynamics.seqRestrict k n) (Dynamics.seqRestrict c n) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ topWordLt_seqRestrict_imp_topLexLt hn⟩
  rcases topLexLt_iff.mp h with ⟨m, heq, hlt⟩; refine ⟨m + 1, ?_⟩
  rw [Dynamics.seqRestrict_succ_append, Dynamics.seqRestrict_succ_append,
    seqRestrict_eq_seqRestrict_iff.mpr heq, topWordLt_append_left_iff, topWordLt_singleton_iff]
  exact hlt

/-- Monotonicity of `Dynamics.seqRestrict` from `TopLexLe` to `TopWordLe`. -/
theorem topWordLe_seqRestrict_of_topLexLe {k j : ℕ → ι} (h : TopLexLe k j) (n : ℕ) :
    TopWordLe (Dynamics.seqRestrict k n) (Dynamics.seqRestrict j n) :=
  (topWordLt_trichotomy (Dynamics.seqRestrict k n) (Dynamics.seqRestrict j n)).elim Or.inl
    fun h' ↦ h'.elim Or.inr fun hgt ↦ ((topWordLt_seqRestrict_imp_topLexLt hgt).not_ge h).elim

end TopLexOrder

/-- Highest-priority symbol `minTopIndex ι` of a finite nonempty linearly ordered alphabet $\iota$
(corresponding to branch $1$ in $\{1, \dots, m\}$, i.e. `0 : Fin m`). -/
noncomputable def minTopIndex (ι : Type*) [Finite ι] [LinearOrder ι] [Nonempty ι] : ι :=
  let _ : Fintype ι := Fintype.ofFinite ι
  Finset.univ.min' Finset.univ_nonempty

/-- Constant highest-priority infinite address $\overline{1} = (i_{\min}, i_{\min}, \dots)$. -/
noncomputable def constMinTopSeq (ι : Type*) [Finite ι] [LinearOrder ι] [Nonempty ι] : ℕ → ι :=
  fun _ ↦ minTopIndex ι

lemma constMinTopSeq_def (ι : Type*) [Finite ι] [LinearOrder ι] [Nonempty ι] :
    constMinTopSeq ι = fun _ ↦ minTopIndex ι := rfl

section MinTopSymbol

variable {ι : Type*} [Finite ι] [LinearOrder ι] [Nonempty ι]

lemma minTopIndex_le (a : ι) : minTopIndex ι ≤ a := by
  let _ : Fintype ι := Fintype.ofFinite ι; exact Finset.min'_le Finset.univ a (Finset.mem_univ a)
@[simp, grind =] lemma constMinTopSeq_apply (n : ℕ) : constMinTopSeq ι n = minTopIndex ι := rfl
@[simp] lemma seqShift_constMinTopSeq : Dynamics.seqShift (constMinTopSeq ι) = constMinTopSeq ι :=
  rfl
@[simp] lemma seqPrepend_minTopIndex_constMinTopSeq :
    Dynamics.seqPrepend (minTopIndex ι) (constMinTopSeq ι) = constMinTopSeq ι := by
  funext n; cases n <;> rfl
lemma seqRestrict_constMinTopSeq (n : ℕ) :
    Dynamics.seqRestrict (constMinTopSeq ι) n = List.replicate n (minTopIndex ι) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, seqShift_constMinTopSeq, constMinTopSeq_apply, ih,
      List.replicate_succ]

/-- `constMinTopSeq ι` is the global `TopLexLe`-maximum of $\mathbb{N} \to \iota$. -/
theorem topLexLe_constMinTopSeq (k : ℕ → ι) : TopLexLe k (constMinTopSeq ι) :=
  Pi.toLex_monotone fun _ ↦ minTopIndex_le _

end MinTopSymbol

@[simp] lemma minTopIndex_fin (m : ℕ) [NeZero m] : minTopIndex (Fin m) = 0 :=
  (le_antisymm (Fin.zero_le _) (minTopIndex_le 0)).symm
@[simp] lemma constMinTopSeq_fin (m : ℕ) [NeZero m] :
    constMinTopSeq (Fin m) = fun _ ↦ 0 := by funext n; simp

/-! ### 2. Fractal-Top Maximum of Closed Symbolic Subsets -/

section ClosedSetMaxTop

/-- Continuity of `Dynamics.seqPrepend i` for the product topology on $\mathbb{N} \to \iota$. -/
theorem continuous_seqPrepend {ι : Type*} [TopologicalSpace ι] (i : ι) :
    Continuous (Dynamics.seqPrepend i : (ℕ → ι) → (ℕ → ι)) :=
  continuous_pi fun n ↦ by cases n with | zero => exact continuous_const | succ n =>
    exact continuous_apply n

/-- Continuity of `Dynamics.seqShift` for the product topology on $\mathbb{N} \to \iota$. -/
theorem continuous_seqShift {ι : Type*} [TopologicalSpace ι] :
    Continuous (Dynamics.seqShift : (ℕ → ι) → (ℕ → ι)) :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

lemma isClosed_preimage_seqPrepend {ι : Type*} [TopologicalSpace ι] {C : Set (ℕ → ι)}
    (hC_closed : IsClosed C) (i : ι) :
    IsClosed {m : ℕ → ι | Dynamics.seqPrepend i m ∈ C} :=
  hC_closed.preimage (continuous_seqPrepend i)

section DiscreteFiniteAlphabet

variable {ι : Type*} [Finite ι] [LinearOrder ι] [TopologicalSpace ι] [DiscreteTopology ι]

private noncomputable def maxTopPrefixChain (C : Set (ℕ → ι)) (hC_ne : C.Nonempty) :
    ∀ n : ℕ, {w : Dynamics.Word ι // w.length = n ∧ (∃ k ∈ C, Dynamics.seqRestrict k n = w) ∧
      ∀ k ∈ C, ¬ TopWordLt w (Dynamics.seqRestrict k n)}
  | 0 => ⟨[], rfl, let ⟨k₀, hk₀⟩ := hC_ne; ⟨k₀, hk₀, rfl⟩,
      fun _ _ ↦ by rw [Dynamics.seqRestrict_zero]; exact topWordLt_irrefl []⟩
  | n + 1 =>
    let _ : Fintype ι := Fintype.ofFinite ι
    let prev := maxTopPrefixChain C hC_ne n
    let w := prev.1
    let S : Finset ι :=
      @Finset.filter ι (fun a ↦ ∃ k ∈ C, Dynamics.seqRestrict k (n + 1) = w ++ [a])
        (Classical.decPred _) Finset.univ
    have hS_ne : S.Nonempty := by
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := prev.2.2.1
      exact ⟨k₀ n, (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (k₀ n)).mpr
        ⟨Finset.mem_univ _, k₀, hk₀, by rw [Dynamics.seqRestrict_succ_append, hk₀_eq]⟩⟩
    let a := S.min' hS_ne
    have ha_ex : ∃ k ∈ C, Dynamics.seqRestrict k (n + 1) = w ++ [a] :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ a).mp
        (Finset.min'_mem S hS_ne)).2
    ⟨w ++ [a], by rw [List.length_append, prev.2.1, List.length_singleton], ha_ex,
      fun k hk hlt ↦ by
        rw [Dynamics.seqRestrict_succ_append] at hlt
        rcases topWordLt_trichotomy w (Dynamics.seqRestrict k n) with hlt_n | heq_n | hgt_n
        · exact prev.2.2.2 k hk hlt_n
        · rw [← heq_n, topWordLt_append_left_iff, topWordLt_singleton_iff] at hlt
          have hkn : k n ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ
            (k n)).mpr ⟨Finset.mem_univ _, k, hk, by rw [Dynamics.seqRestrict_succ_append, heq_n]⟩
          exact (Finset.min'_le S (k n) hkn).not_gt hlt
        · have hlen_eq : w.length = (Dynamics.seqRestrict k n).length := by
            rw [prev.2.1, Dynamics.length_seqRestrict]
          exact topWordLt_asymm (topWordLt_append_right_of_length_eq hlen_eq hgt_n) hlt⟩

/-- Every nonempty closed subset $C \subseteq (\mathbb{N} \to \iota)$ over a finite linearly ordered
discrete alphabet possesses a `TopLexLe`-greatest element. -/
theorem exists_isGreatest_topLex_of_isClosed {C : Set (ℕ → ι)}
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) : ∃ j ∈ C, ∀ k ∈ C, TopLexLe k j := by
  let chain := maxTopPrefixChain C hC_ne
  let j : ℕ → ι := fun n ↦ (chain (n + 1)).1.getLast
    (by intro hnil; have := (chain (n + 1)).2.1; rw [hnil] at this; simp at this)
  have hchain_succ : ∀ n : ℕ, (chain (n + 1)).1 = (chain n).1 ++ [j n] := fun n ↦ by
    obtain ⟨a, ha⟩ : ∃ a : ι, (chain (n + 1)).1 = (chain n).1 ++ [a] := ⟨_, rfl⟩
    have hj : j n = a := by
      dsimp only [j]
      simp only [ha, List.getLast_append_of_ne_nil _ (List.cons_ne_nil a []),
        List.getLast_singleton]
    rw [ha, hj]
  have hrestrict : ∀ n : ℕ, Dynamics.seqRestrict j n = (chain n).1 := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [Dynamics.seqRestrict_succ_append, ih, hchain_succ]
  have hj_mem : j ∈ C := by
    choose seq hseq_mem hseq_eq using fun n : ℕ ↦ (chain n).2.2.1
    have htend : Tendsto seq atTop (𝓝 j) := by
      rw [tendsto_pi_nhds]; intro m; rw [nhds_discrete, tendsto_pure]
      filter_upwards [Filter.Ici_mem_atTop (m + 1)] with n hn
      have hreq : Dynamics.seqRestrict (seq n) n = Dynamics.seqRestrict j n := by
        rw [hseq_eq n, hrestrict n]
      exact seqRestrict_eq_seqRestrict_iff.mp hreq m (Nat.lt_of_succ_le hn)
    exact hC_closed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
  refine ⟨j, hj_mem, fun k hk ↦ not_topLexLt_iff_topLexLe.mp fun hlt ↦ ?_⟩
  obtain ⟨n, hn⟩ := topLexLt_iff_exists_seqRestrict.mp hlt
  rw [hrestrict n] at hn; exact (chain n).2.2.2 k hk hn

/-- The unique `TopLexLe`-greatest sequence $\max_{\mathrm{top}}\{\mathbf{k} \in C\}$ of a nonempty
closed subset $C \subseteq (\mathbb{N} \to \iota)$. -/
noncomputable def maxTopSeq (C : Set (ℕ → ι)) (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    ℕ → ι := (exists_isGreatest_topLex_of_isClosed hC_closed hC_ne).choose

lemma maxTopSeq_mem {C : Set (ℕ → ι)} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    maxTopSeq C hC_closed hC_ne ∈ C :=
  (exists_isGreatest_topLex_of_isClosed hC_closed hC_ne).choose_spec.1
lemma topLexLe_maxTopSeq {C : Set (ℕ → ι)} (hC_closed : IsClosed C) (hC_ne : C.Nonempty)
    {k : ℕ → ι} (hk : k ∈ C) : TopLexLe k (maxTopSeq C hC_closed hC_ne) :=
  (exists_isGreatest_topLex_of_isClosed hC_closed hC_ne).choose_spec.2 k hk

/-- Uniqueness characterization of `maxTopSeq`: $\max_{\mathrm{top}}(C) = \mathbf{j}$ iff
$\mathbf{j} \in C$ and $\mathbf{k} \le_{\mathrm{top}} \mathbf{j}$ for every $\mathbf{k} \in C$. -/
theorem maxTopSeq_eq_iff {C : Set (ℕ → ι)} (hC_closed : IsClosed C) (hC_ne : C.Nonempty)
    {j : ℕ → ι} : maxTopSeq C hC_closed hC_ne = j ↔ j ∈ C ∧ ∀ k ∈ C, TopLexLe k j :=
  ⟨fun h ↦ h ▸ ⟨maxTopSeq_mem hC_closed hC_ne, fun _ hk ↦ topLexLe_maxTopSeq hC_closed hC_ne hk⟩,
    fun ⟨hj, hmax⟩ ↦ topLexLe_antisymm (hmax _ (maxTopSeq_mem hC_closed hC_ne))
      (topLexLe_maxTopSeq hC_closed hC_ne hj)⟩

lemma nonempty_preimage_seqPrepend_maxTopSeq {C : Set (ℕ → ι)} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) :
    {m : ℕ → ι | Dynamics.seqPrepend (maxTopSeq C hC_closed hC_ne 0) m ∈ C}.Nonempty :=
  ⟨Dynamics.seqShift (maxTopSeq C hC_closed hC_ne), by
    simpa only [Set.mem_ofPred_eq, Dynamics.seqPrepend_zero_seqShift] using
      maxTopSeq_mem hC_closed hC_ne⟩

/-- Recursive decomposition of the fractal-top maximum of a closed set $C \subseteq
(\mathbb{N} \to \iota)$: for $\mathbf{j} = \max_{\mathrm{top}}(C)$,
$\mathbf{j} = j_0 \, \max_{\mathrm{top}}\{\mathbf{m} \in \Sigma \mid j_0 \mathbf{m} \in C\}$. -/
theorem maxTopSeq_eq_seqPrepend_maxTopSeq {C : Set (ℕ → ι)}
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    let j := maxTopSeq C hC_closed hC_ne
    j = Dynamics.seqPrepend (j 0)
      (maxTopSeq {m : ℕ → ι | Dynamics.seqPrepend (j 0) m ∈ C}
        (isClosed_preimage_seqPrepend hC_closed (j 0))
        (nonempty_preimage_seqPrepend_maxTopSeq hC_closed hC_ne)) := by
  intro j
  have hshift_eq : maxTopSeq {m : ℕ → ι | Dynamics.seqPrepend (j 0) m ∈ C}
      (isClosed_preimage_seqPrepend hC_closed (j 0))
      (nonempty_preimage_seqPrepend_maxTopSeq hC_closed hC_ne) = Dynamics.seqShift j := by
    rw [maxTopSeq_eq_iff]
    refine ⟨by simpa only [Set.mem_ofPred_eq, Dynamics.seqPrepend_zero_seqShift] using
        maxTopSeq_mem hC_closed hC_ne, fun m hm ↦ ?_⟩
    have hle : TopLexLe (Dynamics.seqPrepend (j 0) m) j := topLexLe_maxTopSeq hC_closed hC_ne hm
    rw [← Dynamics.seqPrepend_zero_seqShift j] at hle
    exact topLexLe_seqPrepend_iff.mp hle
  rw [hshift_eq, Dynamics.seqPrepend_zero_seqShift]

end DiscreteFiniteAlphabet

end ClosedSetMaxTop

/-! ### 3. Top Address Map, Top Address Space, Fractal Top, and Tops Dynamical System -/

section TopAddressAndDynamics

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- Every coding fiber $\pi^{-1}(\{x\})$ over $x \in A$ contains a `TopLexLe`-greatest address. -/
theorem exists_isGreatest_topLex_codingFiber (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) :
    ∃ j : ℕ → ι, ifsCodingMap hw j = (x : X) ∧
      ∀ k : ℕ → ι, ifsCodingMap hw k = (x : X) → TopLexLe k j := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨j₀, hj₀⟩ := surjective_ifsCodingMap_onto_attractor hw x
  exact exists_isGreatest_topLex_of_isClosed
    (isClosed_singleton.preimage (continuous_ifsCodingMap hw)) ⟨j₀, congr_arg Subtype.val hj₀⟩

/-- Fractal-top address map $\tau : A \to (\mathbb{N} \to \iota)$, sending $x \in A$ to
$\max_{\mathrm{top}}\{\mathbf{k} \in \Sigma \mid \pi(\mathbf{k}) = x\}$. -/
noncomputable def topAddressMap (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : ℕ → ι := (exists_isGreatest_topLex_codingFiber hw x).choose

/-- Right-inverse identity $\pi(\tau(x)) = x$ for every point $x$ in the attractor. -/
@[simp, grind =] theorem ifsCodingMap_topAddressMap (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : ifsCodingMap hw (topAddressMap hw x) = (x : X) :=
  (exists_isGreatest_topLex_codingFiber hw x).choose_spec.1
/-- Maximality of `topAddressMap hw x` in the coding fiber over $x$. -/
theorem topLexLe_topAddressMap (hw : Dynamics.IsHyperbolicIFS F)
    {x : (hw.attractor : Set X)} {k : ℕ → ι} (hk : ifsCodingMap hw k = (x : X)) :
    TopLexLe k (topAddressMap hw x) :=
  (exists_isGreatest_topLex_codingFiber hw x).choose_spec.2 k hk

/-- Uniqueness characterization of `topAddressMap`: $\tau(x) = \mathbf{j}$ iff $\pi(\mathbf{j}) = x$
and $\mathbf{k} \le_{\mathrm{top}} \mathbf{j}$ whenever $\pi(\mathbf{k}) = x$. -/
theorem topAddressMap_eq_iff (hw : Dynamics.IsHyperbolicIFS F)
    {x : (hw.attractor : Set X)} {j : ℕ → ι} :
    topAddressMap hw x = j ↔
      ifsCodingMap hw j = (x : X) ∧ ∀ k : ℕ → ι, ifsCodingMap hw k = (x : X) → TopLexLe k j :=
  ⟨fun h ↦ h ▸ ⟨ifsCodingMap_topAddressMap hw x, fun _ hk ↦ topLexLe_topAddressMap hw hk⟩,
    fun ⟨hj, hmax⟩ ↦ topLexLe_antisymm
      (hmax _ (ifsCodingMap_topAddressMap hw x)) (topLexLe_topAddressMap hw hj)⟩

/-- If $x \in A$ has a unique coding address $\mathbf{j}$, then $\tau(x) = \mathbf{j}$. -/
theorem topAddressMap_eq_of_unique_coding (hw : Dynamics.IsHyperbolicIFS F)
    {x : (hw.attractor : Set X)} {j : ℕ → ι} (hj : ifsCodingMap hw j = (x : X))
    (huniq : ∀ k : ℕ → ι, ifsCodingMap hw k = (x : X) → k = j) : topAddressMap hw x = j :=
  (topAddressMap_eq_iff hw).mpr ⟨hj, fun k hk ↦ (huniq k hk) ▸ topLexLe_refl j⟩
/-- Injectivity of `topAddressMap hw` ($\tau : A \to \Sigma$). -/
theorem injective_topAddressMap (hw : Dynamics.IsHyperbolicIFS F) :
    Function.Injective (topAddressMap hw) := fun x y hxy ↦
  Subtype.ext (by rw [← ifsCodingMap_topAddressMap hw x, ← ifsCodingMap_topAddressMap hw y, hxy])

/-- Projection $\tau(\pi(\mathbf{j}))$ sending $\mathbf{j} \in \Sigma$ to the top address of
$\pi(\mathbf{j}) \in A$. -/
noncomputable def topAddressOfCoding (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) : ℕ → ι :=
  topAddressMap hw ⟨ifsCodingMap hw j, ifsCodingMap_mem_attractor hw j⟩
@[simp] lemma ifsCodingMap_topAddressOfCoding (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) :
    ifsCodingMap hw (topAddressOfCoding hw j) = ifsCodingMap hw j := ifsCodingMap_topAddressMap hw _
lemma topLexLe_topAddressOfCoding (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) :
    TopLexLe j (topAddressOfCoding hw j) := topLexLe_topAddressMap hw rfl

/-- Set $\Sigma_{\mathrm{top}} := \tau(A) \subseteq (\mathbb{N} \to \iota)$ of top addresses. -/
noncomputable def topAddressSet (hw : Dynamics.IsHyperbolicIFS F) : Set (ℕ → ι) :=
  range (topAddressMap hw)
lemma topAddressSet_def (hw : Dynamics.IsHyperbolicIFS F) :
    topAddressSet hw = range (topAddressMap hw) := rfl
@[simp, grind =] lemma mem_topAddressSet_iff (hw : Dynamics.IsHyperbolicIFS F) {j : ℕ → ι} :
    j ∈ topAddressSet hw ↔ ∃ x : (hw.attractor : Set X), topAddressMap hw x = j := Iff.rfl
lemma topAddressMap_mem_topAddressSet (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : topAddressMap hw x ∈ topAddressSet hw := ⟨x, rfl⟩
lemma topAddressOfCoding_mem_topAddressSet (hw : Dynamics.IsHyperbolicIFS F) (j : ℕ → ι) :
    topAddressOfCoding hw j ∈ topAddressSet hw := topAddressMap_mem_topAddressSet hw _

/-- $\mathbf{j} \in \Sigma_{\mathrm{top}}$ iff $\tau(\pi(\mathbf{j})) = \mathbf{j}$. -/
theorem mem_topAddressSet_iff_topAddressOfCoding_eq (hw : Dynamics.IsHyperbolicIFS F) {j : ℕ → ι} :
    j ∈ topAddressSet hw ↔ topAddressOfCoding hw j = j := by
  refine ⟨?_, fun h ↦ h ▸ topAddressOfCoding_mem_topAddressSet hw j⟩
  rintro ⟨x, rfl⟩; unfold topAddressOfCoding; congr 1
  exact Subtype.ext (ifsCodingMap_topAddressMap hw x)

/-- Nonemptiness of $\Sigma_{\mathrm{top}}$. -/
theorem nonempty_topAddressSet (hw : Dynamics.IsHyperbolicIFS F) : (topAddressSet hw).Nonempty :=
  let ⟨a, ha⟩ := hw.attractor.nonempty
  ⟨topAddressMap hw ⟨a, ha⟩, topAddressMap_mem_topAddressSet hw ⟨a, ha⟩⟩

/-- Fractal top $\{(x, \tau(x)) \mid x \in A\} \subseteq X \times (\mathbb{N} \to \iota)$. -/
noncomputable def fractalTop (hw : Dynamics.IsHyperbolicIFS F) : Set (X × (ℕ → ι)) :=
  {p : X × (ℕ → ι) | ∃ hx : p.1 ∈ (hw.attractor : Set X), p.2 = topAddressMap hw ⟨p.1, hx⟩}
lemma fractalTop_def (hw : Dynamics.IsHyperbolicIFS F) :
    fractalTop hw =
      {p : X × (ℕ → ι) | ∃ hx : p.1 ∈ (hw.attractor : Set X), p.2 = topAddressMap hw ⟨p.1, hx⟩} :=
  rfl
@[simp, grind =] lemma mem_fractalTop_iff (hw : Dynamics.IsHyperbolicIFS F) {p : X × (ℕ → ι)} :
    p ∈ fractalTop hw ↔
      ∃ hx : p.1 ∈ (hw.attractor : Set X), p.2 = topAddressMap hw ⟨p.1, hx⟩ := Iff.rfl

/-- Restricted coding map $\pi_{\mathrm{top}} : \Sigma_{\mathrm{top}} \to A$. -/
noncomputable def piTop (hw : Dynamics.IsHyperbolicIFS F) (j : topAddressSet hw) :
    (hw.attractor : Set X) := ⟨ifsCodingMap hw j.1, ifsCodingMap_mem_attractor hw j.1⟩
@[simp, grind =] lemma coe_piTop (hw : Dynamics.IsHyperbolicIFS F) (j : topAddressSet hw) :
    (piTop hw j : X) = ifsCodingMap hw j.1 := rfl
@[simp] lemma piTop_topAddressMap (hw : Dynamics.IsHyperbolicIFS F) (x : (hw.attractor : Set X)) :
    piTop hw ⟨topAddressMap hw x, topAddressMap_mem_topAddressSet hw x⟩ = x :=
  Subtype.ext (ifsCodingMap_topAddressMap hw x)
@[simp] lemma topAddressMap_piTop (hw : Dynamics.IsHyperbolicIFS F) (j : topAddressSet hw) :
    topAddressMap hw (piTop hw j) = j.1 :=
  (mem_topAddressSet_iff_topAddressOfCoding_eq hw).mp j.2

/-- Canonical equivalence $\pi_{\mathrm{top}} : \Sigma_{\mathrm{top}} \simeq A$. -/
noncomputable def piTopEquiv (hw : Dynamics.IsHyperbolicIFS F) :
    topAddressSet hw ≃ (hw.attractor : Set X) where
  toFun := piTop hw
  invFun x := ⟨topAddressMap hw x, topAddressMap_mem_topAddressSet hw x⟩
  left_inv j := Subtype.ext (topAddressMap_piTop hw j)
  right_inv x := piTop_topAddressMap hw x
/-- Bijectivity of $\pi_{\mathrm{top}} : \Sigma_{\mathrm{top}} \to A$. -/
theorem bijective_piTop (hw : Dynamics.IsHyperbolicIFS F) : Function.Bijective (piTop hw) :=
  (piTopEquiv hw).bijective

/-- The $i$-th piece $A_i = f_i(A) \setminus \bigcup_{j < i} f_j(A)$ of the tops partition. -/
noncomputable def topPartitionPiece (hw : Dynamics.IsHyperbolicIFS F) (i : ι) : Set X :=
  F i '' (hw.attractor : Set X) \ ⋃ j < i, F j '' (hw.attractor : Set X)
lemma topPartitionPiece_def (hw : Dynamics.IsHyperbolicIFS F) (i : ι) :
    topPartitionPiece hw i =
      F i '' (hw.attractor : Set X) \ ⋃ j < i, F j '' (hw.attractor : Set X) := rfl
@[simp, grind =] lemma mem_topPartitionPiece_iff (hw : Dynamics.IsHyperbolicIFS F) {i : ι} {x : X} :
    x ∈ topPartitionPiece hw i ↔
      x ∈ F i '' (hw.attractor : Set X) ∧ ∀ j < i, x ∉ F j '' (hw.attractor : Set X) := by
  simp [topPartitionPiece_def]
lemma topPartitionPiece_subset_image (hw : Dynamics.IsHyperbolicIFS F) (i : ι) :
    topPartitionPiece hw i ⊆ F i '' (hw.attractor : Set X) := sdiff_subset
lemma topPartitionPiece_subset_attractor (hw : Dynamics.IsHyperbolicIFS F) (i : ι) :
    topPartitionPiece hw i ⊆ (hw.attractor : Set X) :=
  (topPartitionPiece_subset_image hw i).trans ((isInvariantSet_attractor hw).image_subset i)
@[simp] lemma topPartitionPiece_minTopIndex (hw : Dynamics.IsHyperbolicIFS F) :
    topPartitionPiece hw (minTopIndex ι) = F (minTopIndex ι) '' (hw.attractor : Set X) := by
  ext x; simp [mem_topPartitionPiece_iff, not_lt_of_ge (minTopIndex_le _)]

private lemma exists_mem_topPartitionPiece_le (hw : Dynamics.IsHyperbolicIFS F) {j₀ : ι} {x : X}
    (hx : x ∈ F j₀ '' (hw.attractor : Set X)) : ∃ m ≤ j₀, x ∈ topPartitionPiece hw m := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun j ↦ x ∈ F j '' (hw.attractor : Set X)
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hx⟩⟩
  refine ⟨S.min' hS_ne, Finset.min'_le S j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hx⟩),
    (mem_topPartitionPiece_iff hw).mpr ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2,
      fun k hkm hxk ↦ (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩)).not_gt
        hkm⟩⟩

/-- Partial union identity $\bigcup_{j < i} A_j = \bigcup_{j < i} f_j(A)$. -/
theorem biUnion_lt_topPartitionPiece (hw : Dynamics.IsHyperbolicIFS F) (i : ι) :
    (⋃ j < i, topPartitionPiece hw j) = ⋃ j < i, F j '' (hw.attractor : Set X) := by
  refine Subset.antisymm (iUnion₂_subset fun j hj x hx ↦
    mem_iUnion₂.mpr ⟨j, hj, topPartitionPiece_subset_image hw j hx⟩) fun x hx ↦ ?_
  obtain ⟨j₀, hj₀, hxj₀⟩ := mem_iUnion₂.mp hx
  obtain ⟨m, hm, hxm⟩ := exists_mem_topPartitionPiece_le hw hxj₀
  exact mem_iUnion₂.mpr ⟨m, hm.trans_lt hj₀, hxm⟩

/-- Recursive partition formula $A_i = f_i(A) \setminus \bigcup_{j < i} A_j$. -/
theorem topPartitionPiece_eq_diff_biUnion_lt (hw : Dynamics.IsHyperbolicIFS F) (i : ι) :
    topPartitionPiece hw i =
      F i '' (hw.attractor : Set X) \ ⋃ j < i, topPartitionPiece hw j := by
  rw [biUnion_lt_topPartitionPiece, topPartitionPiece_def]

/-- Pairwise disjointness of the fractal-tops partition pieces $(A_i)_{i \in \iota}$. -/
theorem pairwise_disjoint_topPartitionPiece (hw : Dynamics.IsHyperbolicIFS F) :
    Pairwise (fun i j ↦ Disjoint (topPartitionPiece hw i) (topPartitionPiece hw j)) := by
  intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Set.disjoint_left.mpr fun x hxi hxj ↦
      ((mem_topPartitionPiece_iff hw).mp hxj).2 i hlt ((mem_topPartitionPiece_iff hw).mp hxi).1
  · exact Set.disjoint_left.mpr fun x hxi hxj ↦
      ((mem_topPartitionPiece_iff hw).mp hxi).2 j hgt ((mem_topPartitionPiece_iff hw).mp hxj).1

/-- The fractal-tops partition pieces $(A_i)_{i \in \iota}$ cover the attractor $A$. -/
theorem iUnion_topPartitionPiece (hw : Dynamics.IsHyperbolicIFS F) :
    (⋃ i : ι, topPartitionPiece hw i) = (hw.attractor : Set X) := by
  refine Subset.antisymm (iUnion_subset (topPartitionPiece_subset_attractor hw)) fun x hx ↦ ?_
  rw [← (isInvariantSet_attractor hw).iUnion_image_eq] at hx
  obtain ⟨j₀, hxj₀⟩ := mem_iUnion.mp hx
  obtain ⟨m, _, hxm⟩ := exists_mem_topPartitionPiece_le hw hxj₀
  exact mem_iUnion.mpr ⟨m, hxm⟩

/-- Every point $x \in A$ belongs to a unique partition piece `topPartitionPiece hw i`. -/
theorem existsUnique_mem_topPartitionPiece (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : ∃! i : ι, (x : X) ∈ topPartitionPiece hw i := by
  have hx : (x : X) ∈ ⋃ i : ι, topPartitionPiece hw i := by
    rw [iUnion_topPartitionPiece]; exact x.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦
    Set.disjoint_left.mp (pairwise_disjoint_topPartitionPiece hw hji) hj hi⟩

/-- Unique branch index $i(x) \in \iota$ of the tops dynamical system with $x \in A_{i(x)}$. -/
noncomputable def topBranchIndex (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : ι := (existsUnique_mem_topPartitionPiece hw x).choose
lemma mem_topPartitionPiece_topBranchIndex (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : (x : X) ∈ topPartitionPiece hw (topBranchIndex hw x) :=
  (existsUnique_mem_topPartitionPiece hw x).choose_spec.1
@[simp] theorem topBranchIndex_eq_iff (hw : Dynamics.IsHyperbolicIFS F)
    {x : (hw.attractor : Set X)} {i : ι} :
    topBranchIndex hw x = i ↔ (x : X) ∈ topPartitionPiece hw i :=
  ⟨fun h ↦ h ▸ mem_topPartitionPiece_topBranchIndex hw x,
    fun hi ↦ ((existsUnique_mem_topPartitionPiece hw x).choose_spec.2 i hi).symm⟩

/-- `topBranchIndex hw x` coincides with the initial symbol $\tau(x)_0$ of `topAddressMap hw x`. -/
theorem topBranchIndex_eq_topAddressMap_zero (hw : Dynamics.IsHyperbolicIFS F)
    (x : (hw.attractor : Set X)) : topBranchIndex hw x = topAddressMap hw x 0 := by
  rw [topBranchIndex_eq_iff, mem_topPartitionPiece_iff]; let j := topAddressMap hw x
  have hj_mem : (x : X) ∈ F (j 0) '' (hw.attractor : Set X) := by
    have hx : (x : X) = F (j 0) (ifsCodingMap hw (Dynamics.seqShift j)) := by
      rw [← ifsCodingMap_seqPrepend hw, Dynamics.seqPrepend_zero_seqShift,
        ifsCodingMap_topAddressMap]
    rw [hx]; exact ⟨ifsCodingMap hw (Dynamics.seqShift j), ifsCodingMap_mem_attractor hw _, rfl⟩
  refine ⟨hj_mem, fun k hkj hxk ↦ ?_⟩
  rcases hxk with ⟨y, hy, hxy⟩
  obtain ⟨m, hm⟩ := surjective_ifsCodingMap_onto_attractor hw ⟨y, hy⟩
  have hm' : ifsCodingMap hw m = y := congr_arg Subtype.val hm
  have hcode : ifsCodingMap hw (Dynamics.seqPrepend k m) = (x : X) := by
    rw [ifsCodingMap_seqPrepend, hm', hxy]
  have hle := head_le_of_topLexLe (topLexLe_topAddressMap hw hcode)
  simp only [Dynamics.seqPrepend_zero] at hle; exact hkj.not_ge hle

/-- The tops dynamical map $T : A \to A$ sending $x \in A$ to $f_{i(x)}^{-1}(x)$. -/
noncomputable def topsStepMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) :
    (hw.attractor : Set X) :=
  ⟨invBranch hinv (topBranchIndex hw x) (x : X), by
    obtain ⟨y, hy, hxy⟩ := topPartitionPiece_subset_image hw (topBranchIndex hw x)
      (mem_topPartitionPiece_topBranchIndex hw x)
    rwa [← hxy, invBranch_F_apply]⟩
@[simp, grind =] lemma coe_topsStepMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) :
    (topsStepMap hw hinv x : X) = invBranch hinv (topBranchIndex hw x) (x : X) := rfl
lemma F_topBranchIndex_topsStepMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) :
    F (topBranchIndex hw x) (topsStepMap hw hinv x : X) = (x : X) :=
  F_invBranch_apply hinv (topBranchIndex hw x) (x : X)

end TopAddressAndDynamics

/-! ### 4. Shift Invariance of $\Sigma_{\mathrm{top}}$ and Dynamical Orbit Itinerary -/

section ShiftInvariance

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- Under invertible branches, $\sigma(\tau(x)) = \tau(f_{i(x)}^{-1}(x))$. -/
theorem seqShift_topAddressMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) :
    Dynamics.seqShift (topAddressMap hw x) = topAddressMap hw (topsStepMap hw hinv x) := by
  symm; rw [topAddressMap_eq_iff]
  let j := topAddressMap hw x
  have hj0 : j 0 = topBranchIndex hw x := (topBranchIndex_eq_topAddressMap_zero hw x).symm
  have hcode : ifsCodingMap hw (Dynamics.seqShift j) = (topsStepMap hw hinv x : X) := by
    rw [ifsCodingMap_seqShift hw hinv j, ifsCodingMap_topAddressMap hw x, coe_topsStepMap, hj0]
  refine ⟨hcode, fun l hl ↦ ?_⟩
  have hprep_code : ifsCodingMap hw (Dynamics.seqPrepend (j 0) l) = (x : X) := by
    rw [ifsCodingMap_seqPrepend, hl, hj0, F_topBranchIndex_topsStepMap hw hinv x]
  have hprep_le : TopLexLe (Dynamics.seqPrepend (j 0) l) j := topLexLe_topAddressMap hw hprep_code
  rw [← Dynamics.seqPrepend_zero_seqShift j] at hprep_le
  exact topLexLe_seqPrepend_iff.mp hprep_le

/-- Forward shift invariance $\sigma(\mathbf{j}) \in \Sigma_{\mathrm{top}}$ under invertible
branches. -/
theorem seqShift_mem_topAddressSet (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {j : ℕ → ι} (hj : j ∈ topAddressSet hw) :
    Dynamics.seqShift j ∈ topAddressSet hw := by
  rcases hj with ⟨x, rfl⟩; rw [seqShift_topAddressMap hw hinv x]
  exact topAddressMap_mem_topAddressSet hw _

/-- Iterated shift conjugacy $\sigma^n(\tau(x)) = \tau(T^n(x))$ with `topsStepMap`. -/
theorem seqShift_iterate_topAddressMap (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (n : ℕ) (x : (hw.attractor : Set X)) :
    Dynamics.seqShift^[n] (topAddressMap hw x) =
      topAddressMap hw ((topsStepMap hw hinv)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, seqShift_topAddressMap hw hinv x,
      ih]

/-- The $n$-th symbol of $\tau(x)$ equals `topBranchIndex` of $T^n(x)$ under `topsStepMap`. -/
theorem topAddressMap_apply_eq_topBranchIndex_iterate (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) (n : ℕ) :
    topAddressMap hw x n = topBranchIndex hw ((topsStepMap hw hinv)^[n] x) := by
  simpa only [Dynamics.seqShift_iterate, zero_add, topBranchIndex_eq_topAddressMap_zero] using
    congr_fun (seqShift_iterate_topAddressMap hw hinv n x) 0

/-- `topAddressMap hw x` equals the full orbit itinerary of $x$ under `topsStepMap`. -/
theorem topAddressMap_eq_topBranchIndex_iterate (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) :
    topAddressMap hw x = fun n ↦ topBranchIndex hw ((topsStepMap hw hinv)^[n] x) :=
  funext (topAddressMap_apply_eq_topBranchIndex_iterate hw hinv x)

/-- `constMinTopSeq ι` ($\overline{1}$) is the top address of $\pi(\overline{1})$. -/
theorem topAddressOfCoding_constMinTopSeq (hw : Dynamics.IsHyperbolicIFS F) :
    topAddressOfCoding hw (constMinTopSeq ι) = constMinTopSeq ι :=
  (topAddressMap_eq_iff hw).mpr ⟨rfl, fun k _ ↦ topLexLe_constMinTopSeq k⟩

/-- `constMinTopSeq ι` ($\overline{1}$) belongs to $\Sigma_{\mathrm{top}}$ for every hyperbolic
IFS. -/
theorem constMinTopSeq_mem_topAddressSet (hw : Dynamics.IsHyperbolicIFS F) :
    constMinTopSeq ι ∈ topAddressSet hw :=
  (mem_topAddressSet_iff_topAddressOfCoding_eq hw).mpr (topAddressOfCoding_constMinTopSeq hw)

/-- When $F_{i_{\min}}$ is injective, $\tau(F_{i_{\min}}(x)) = i_{\min}\tau(x)$ for all $x \in
A$. -/
theorem topAddressMap_F_minTopIndex (hw : Dynamics.IsHyperbolicIFS F)
    (hinj : Function.Injective (F (minTopIndex ι))) (x : (hw.attractor : Set X)) :
    topAddressMap hw ⟨F (minTopIndex ι) x.1,
      (isInvariantSet_attractor hw).mapsTo (minTopIndex ι) x.2⟩ =
      Dynamics.seqPrepend (minTopIndex ι) (topAddressMap hw x) := by
  rw [topAddressMap_eq_iff]; refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [ifsCodingMap_seqPrepend, ifsCodingMap_topAddressMap]
  · rcases eq_or_lt_of_le (minTopIndex_le (k 0)) with hk0 | hk0
    · rw [← Dynamics.seqPrepend_zero_seqShift k, ← hk0, topLexLe_seqPrepend_iff]
      have hshift_code : ifsCodingMap hw (Dynamics.seqShift k) = x.1 := hinj <| by
        have hk' : ifsCodingMap hw k = F (minTopIndex ι) x.1 := hk
        rw [← ifsCodingMap_seqPrepend hw, hk0, Dynamics.seqPrepend_zero_seqShift, hk', hk0]
      exact topLexLe_topAddressMap hw hshift_code
    · exact (topLexLt_of_head_lt (by simpa only [Dynamics.seqPrepend_zero] using hk0)).topLexLe

/-- Highest-priority prepend invariance $1\tau(A) \subseteq \tau(A)$ when $F_{i_{\min}}$ is
injective. -/
theorem image_seqPrepend_minTopIndex_subset_topAddressSet (hw : Dynamics.IsHyperbolicIFS F)
    (hinj : Function.Injective (F (minTopIndex ι))) :
    Dynamics.seqPrepend (minTopIndex ι) '' topAddressSet hw ⊆ topAddressSet hw := by
  rintro _ ⟨j, ⟨x, rfl⟩, rfl⟩
  rw [← topAddressMap_F_minTopIndex hw hinj x]; exact topAddressMap_mem_topAddressSet hw _

/-- Total shift invariance $\Sigma_{\mathrm{top}} = \sigma(\Sigma_{\mathrm{top}})$ of the set of
top addresses of an invertible hyperbolic IFS. -/
theorem topAddressSet_eq_image_seqShift (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) :
    topAddressSet hw = Dynamics.seqShift '' topAddressSet hw := by
  refine Subset.antisymm (fun j hj ↦ ⟨Dynamics.seqPrepend (minTopIndex ι) j,
    image_seqPrepend_minTopIndex_subset_topAddressSet hw (hinv (minTopIndex ι)).1 ⟨j, hj, rfl⟩,
    Dynamics.seqShift_seqPrepend (minTopIndex ι) j⟩) ?_
  rintro _ ⟨j, hj, rfl⟩; exact seqShift_mem_topAddressSet hw hinv hj

end ShiftInvariance

/-! ### 5. Truncated Top Addresses, Truncated $\pi_{\mathrm{top}}$, and Truncation Lemmas -/

section TruncatedTopAddresses

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- Set $\Sigma_{\mathrm{top}, n} = \{\mathbf{k}|_n \mid \mathbf{k} \in \Sigma_{\mathrm{top}}\}$
of top addresses truncated to length $n$. -/
noncomputable def truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F) (n : ℕ) :
    Set (Dynamics.Word ι) :=
  {w : Dynamics.Word ι | ∃ k ∈ topAddressSet hw, Dynamics.seqRestrict k n = w}

lemma truncatedTopAddressSet_def (hw : Dynamics.IsHyperbolicIFS F) (n : ℕ) :
    truncatedTopAddressSet hw n =
      {w : Dynamics.Word ι | ∃ k ∈ topAddressSet hw, Dynamics.seqRestrict k n = w} := rfl
@[simp, grind =] lemma mem_truncatedTopAddressSet_iff (hw : Dynamics.IsHyperbolicIFS F) {n : ℕ}
    {w : Dynamics.Word ι} :
    w ∈ truncatedTopAddressSet hw n ↔
      ∃ k ∈ topAddressSet hw, Dynamics.seqRestrict k n = w := Iff.rfl
lemma seqRestrict_mem_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F) {k : ℕ → ι}
    (hk : k ∈ topAddressSet hw) (n : ℕ) :
    Dynamics.seqRestrict k n ∈ truncatedTopAddressSet hw n := ⟨k, hk, rfl⟩
lemma length_of_mem_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F) {n : ℕ}
    {w : Dynamics.Word ι} (hw_mem : w ∈ truncatedTopAddressSet hw n) : w.length = n := by
  rcases hw_mem with ⟨k, _, rfl⟩; exact Dynamics.length_seqRestrict k n
lemma truncatedTopAddressSet_subset_wordsOfLength (hw : Dynamics.IsHyperbolicIFS F) (n : ℕ) :
    truncatedTopAddressSet hw n ⊆ Dynamics.wordsOfLength ι n :=
  fun _ h ↦ length_of_mem_truncatedTopAddressSet hw h
lemma finite_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F) (n : ℕ) :
    (truncatedTopAddressSet hw n).Finite := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine (Dynamics.wordsOfLengthFinset ι n).finite_toSet.subset ?_
  rw [Dynamics.coe_wordsOfLengthFinset]; exact truncatedTopAddressSet_subset_wordsOfLength hw n
@[simp] lemma truncatedTopAddressSet_zero (hw : Dynamics.IsHyperbolicIFS F) :
    truncatedTopAddressSet hw 0 = {[]} := by
  ext w; simp only [mem_truncatedTopAddressSet_iff, Dynamics.seqRestrict_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hw₀⟩ ↦ hw₀.symm,
    fun hw₀ ↦ let ⟨k, hk⟩ := nonempty_topAddressSet hw; ⟨k, hk, hw₀.symm⟩⟩

/-- Every truncated top address set $\Sigma_{\mathrm{top}, n}$ is nonempty. -/
theorem nonempty_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F) (n : ℕ) :
    (truncatedTopAddressSet hw n).Nonempty :=
  let ⟨k, hk⟩ := nonempty_topAddressSet hw
  ⟨Dynamics.seqRestrict k n, seqRestrict_mem_truncatedTopAddressSet hw hk n⟩

/-- Truncated top cell $\pi_{\mathrm{top}}(w) = \{x \in f_w(A) \mid \forall c \in \iota^{|w|},\,
w <_{\mathrm{top}} c \implies x \notin f_c(A)\}$. -/
noncomputable def piTopWord (hw : Dynamics.IsHyperbolicIFS F) (w : Dynamics.Word ι) : Set X :=
  {x ∈ Dynamics.ifsCell F (hw.attractor : Set X) w |
    ∀ c : Dynamics.Word ι, c.length = w.length → TopWordLt w c →
      x ∉ Dynamics.ifsCell F (hw.attractor : Set X) c}
lemma piTopWord_def (hw : Dynamics.IsHyperbolicIFS F) (w : Dynamics.Word ι) :
    piTopWord hw w =
      {x ∈ Dynamics.ifsCell F (hw.attractor : Set X) w |
        ∀ c : Dynamics.Word ι, c.length = w.length → TopWordLt w c →
          x ∉ Dynamics.ifsCell F (hw.attractor : Set X) c} := rfl
@[simp, grind =] lemma mem_piTopWord_iff (hw : Dynamics.IsHyperbolicIFS F) {w : Dynamics.Word ι}
    {x : X} :
    x ∈ piTopWord hw w ↔
      x ∈ Dynamics.ifsCell F (hw.attractor : Set X) w ∧
        ∀ c : Dynamics.Word ι, c.length = w.length → TopWordLt w c →
          x ∉ Dynamics.ifsCell F (hw.attractor : Set X) c := Iff.rfl

/-- At depth $0$, $\pi_{\mathrm{top}}([]) = A$. -/
@[simp] theorem piTopWord_nil (hw : Dynamics.IsHyperbolicIFS F) :
    piTopWord hw [] = (hw.attractor : Set X) := by
  ext x; simp only [mem_piTopWord_iff, Dynamics.ifsCell_nil, List.length_nil,
    List.length_eq_zero_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, fun c hc hlt ↦ (not_topWordLt_nil_left [] (hc ▸ hlt)).elim⟩⟩

/-- At depth $1$, $\pi_{\mathrm{top}}([i]) = A_i$ (`topPartitionPiece hw i`). -/
theorem piTopWord_singleton (hw : Dynamics.IsHyperbolicIFS F) (i : ι) :
    piTopWord hw [i] = topPartitionPiece hw i := by
  ext x; simp only [mem_piTopWord_iff, Dynamics.ifsCell_singleton, List.length_singleton,
    mem_topPartitionPiece_iff]
  refine ⟨fun ⟨hx, hno⟩ ↦ ⟨hx, fun j hji ↦ by
      simpa only [Dynamics.ifsCell_singleton] using hno [j] rfl (topWordLt_singleton_iff.mpr hji)⟩,
    fun ⟨hx, hno⟩ ↦ ⟨hx, fun c hc hlt ↦ ?_⟩⟩
  rcases List.length_eq_one_iff.mp hc with ⟨j, rfl⟩; exact hno j (topWordLt_singleton_iff.mp hlt)

lemma piTopWord_subset_ifsCell (hw : Dynamics.IsHyperbolicIFS F) (w : Dynamics.Word ι) :
    piTopWord hw w ⊆ Dynamics.ifsCell F (hw.attractor : Set X) w := sep_subset _ _
lemma piTopWord_subset_attractor (hw : Dynamics.IsHyperbolicIFS F) (w : Dynamics.Word ι) :
    piTopWord hw w ⊆ (hw.attractor : Set X) :=
  (piTopWord_subset_ifsCell hw w).trans
    (Dynamics.ifsCell_subset_of_mapsTo (isInvariantSet_attractor hw).image_subset w)

/-- For $x \in A$, $x \in \pi_{\mathrm{top}}(w)$ iff $\tau(x)|_{|w|} = w$. -/
theorem coe_mem_piTopWord_iff (hw : Dynamics.IsHyperbolicIFS F) (x : (hw.attractor : Set X))
    (w : Dynamics.Word ι) :
    (x : X) ∈ piTopWord hw w ↔ Dynamics.seqRestrict (topAddressMap hw x) w.length = w := by
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hno⟩
    obtain ⟨m, hm⟩ := surjective_ifsCodingMap_onto_attractor hw ⟨y, hy⟩
    have hm' : ifsCodingMap hw m = y := congr_arg Subtype.val hm
    have hcode : ifsCodingMap hw (Dynamics.seqAppendWord w m) = (x : X) := by
      rw [ifsCodingMap_seqAppendWord, hm', hxy]
    have hle := topWordLe_seqRestrict_of_topLexLe (topLexLe_topAddressMap hw hcode) w.length
    rw [Dynamics.seqRestrict_seqAppendWord] at hle
    rcases hle with hlt | heq
    · refine (hno _ (Dynamics.length_seqRestrict _ _) hlt ?_).elim
      rw [← ifsCodingMap_topAddressMap hw x]
      exact ifsCodingMap_mem_ifsCell_seqRestrict hw (topAddressMap hw x) w.length
    · exact heq.symm
  · intro hrest; refine ⟨?_, fun c hc_len hlt ⟨y, hy, hxy⟩ ↦ ?_⟩
    · rw [← hrest, ← ifsCodingMap_topAddressMap hw x]
      exact ifsCodingMap_mem_ifsCell_seqRestrict hw (topAddressMap hw x) w.length
    · obtain ⟨m, hm⟩ := surjective_ifsCodingMap_onto_attractor hw ⟨y, hy⟩
      have hm' : ifsCodingMap hw m = y := congr_arg Subtype.val hm
      have hcode : ifsCodingMap hw (Dynamics.seqAppendWord c m) = (x : X) := by
        rw [ifsCodingMap_seqAppendWord, hm', hxy]
      have hlt_seq : TopLexLt (topAddressMap hw x) (Dynamics.seqAppendWord c m) :=
        topWordLt_seqRestrict_imp_topLexLt (n := w.length)
          (by rwa [hrest, ← hc_len, Dynamics.seqRestrict_seqAppendWord])
      exact hlt_seq.not_ge (topLexLe_topAddressMap hw hcode)

/-- Ambient-space membership characterization of `piTopWord`. -/
theorem mem_piTopWord_iff_exists_attractor (hw : Dynamics.IsHyperbolicIFS F) {w : Dynamics.Word ι}
    {x : X} :
    x ∈ piTopWord hw w ↔
      ∃ hx : x ∈ (hw.attractor : Set X),
        Dynamics.seqRestrict (topAddressMap hw ⟨x, hx⟩) w.length = w :=
  ⟨fun hx ↦ ⟨piTopWord_subset_attractor hw w hx, (coe_mem_piTopWord_iff hw ⟨x, _⟩ w).mp hx⟩,
    fun ⟨hx, hrest⟩ ↦ (coe_mem_piTopWord_iff hw ⟨x, hx⟩ w).mpr hrest⟩

/-- $\pi_{\mathrm{top}}(w)$ is nonempty iff $w \in \Sigma_{\mathrm{top}, |w|}$. -/
theorem nonempty_piTopWord_iff (hw : Dynamics.IsHyperbolicIFS F) {w : Dynamics.Word ι} :
    (piTopWord hw w).Nonempty ↔ w ∈ truncatedTopAddressSet hw w.length := by
  constructor
  · rintro ⟨x, hx⟩; obtain ⟨hxA, hrest⟩ := (mem_piTopWord_iff_exists_attractor hw).mp hx
    exact ⟨topAddressMap hw ⟨x, hxA⟩, topAddressMap_mem_topAddressSet hw ⟨x, hxA⟩, hrest⟩
  · rintro ⟨k, ⟨x, rfl⟩, hrest⟩; exact ⟨x.1, (coe_mem_piTopWord_iff hw x w).mpr hrest⟩

@[simp] lemma piTopWord_eq_empty_iff (hw : Dynamics.IsHyperbolicIFS F) {w : Dynamics.Word ι} :
    piTopWord hw w = ∅ ↔ w ∉ truncatedTopAddressSet hw w.length := by
  rw [← not_nonempty_iff_eq_empty, nonempty_piTopWord_iff]

/-- Distinct words of equal length yield disjoint truncated top cells. -/
theorem disjoint_piTopWord_of_ne (hw : Dynamics.IsHyperbolicIFS F) {w₁ w₂ : Dynamics.Word ι}
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (piTopWord hw w₁) (piTopWord hw w₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨hxA, h₁⟩ := (mem_piTopWord_iff_exists_attractor hw).mp hx₁
  have h₂ := (coe_mem_piTopWord_iff hw ⟨x, hxA⟩ w₂).mp hx₂
  rw [← hlen, h₁] at h₂; exact hne h₂

/-- At every depth $n \in \mathbb{N}$, $(\pi_{\mathrm{top}}(w))_{w \in \Sigma_{\mathrm{top}, n}}$
covers the attractor $A$. -/
theorem biUnion_truncatedTopAddressSet_piTopWord (hw : Dynamics.IsHyperbolicIFS F) (n : ℕ) :
    (⋃ w ∈ truncatedTopAddressSet hw n, piTopWord hw w) = (hw.attractor : Set X) := by
  refine Subset.antisymm (iUnion₂_subset fun w _ ↦ piTopWord_subset_attractor hw w) fun x hx ↦ ?_
  let w := Dynamics.seqRestrict (topAddressMap hw ⟨x, hx⟩) n
  refine mem_iUnion₂.mpr ⟨w,
    seqRestrict_mem_truncatedTopAddressSet hw (topAddressMap_mem_topAddressSet hw ⟨x, hx⟩) n,
    (coe_mem_piTopWord_iff hw ⟨x, hx⟩ w).mpr (by rw [Dynamics.length_seqRestrict])⟩

/-- Dynamical characterization of depth-$2$ truncated top cells via `topBranchIndex` and
`topsStepMap`. -/
theorem coe_mem_piTopWord_pair_iff (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (x : (hw.attractor : Set X)) (a b : ι) :
    (x : X) ∈ piTopWord hw [a, b] ↔
      topBranchIndex hw x = a ∧ topBranchIndex hw (topsStepMap hw hinv x) = b := by
  rw [coe_mem_piTopWord_iff]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Dynamics.seqRestrict_succ,
    Dynamics.seqRestrict_zero, List.cons.injEq, and_true, seqShift_topAddressMap hw hinv x,
    ← topBranchIndex_eq_topAddressMap_zero]

/-- Prefix-step inclusion $\pi_{\mathrm{top}}(i :: w) \subseteq f_i(\pi_{\mathrm{top}}(w))$. -/
theorem piTopWord_cons_subset_image (hw : Dynamics.IsHyperbolicIFS F) (i : ι)
    (w : Dynamics.Word ι) : piTopWord hw (i :: w) ⊆ F i '' piTopWord hw w := by
  intro y hy; obtain ⟨hy_cell, hy_no⟩ := (mem_piTopWord_iff hw).mp hy
  rw [Dynamics.ifsCell_cons] at hy_cell; rcases hy_cell with ⟨x, hx_cell, rfl⟩
  refine ⟨x, (mem_piTopWord_iff hw).mpr ⟨hx_cell, fun c hc_len hlt hx_c ↦ ?_⟩, rfl⟩
  exact hy_no (i :: c) (by simp [hc_len]) (topWordLt_cons_cons_iff.mpr hlt)
    (by rw [Dynamics.ifsCell_cons]; exact ⟨x, hx_c, rfl⟩)

/-- Prefix-shift inclusion $f_{k_0}(\pi_{\mathrm{top}}(\sigma(\mathbf{k})|_n)) \supseteq
\pi_{\mathrm{top}}(\mathbf{k}|_{n+1})$. -/
theorem piTopWord_seqRestrict_succ_subset_image (hw : Dynamics.IsHyperbolicIFS F) (k : ℕ → ι)
    (n : ℕ) :
    piTopWord hw (Dynamics.seqRestrict k (n + 1)) ⊆
      F (k 0) '' piTopWord hw (Dynamics.seqRestrict (Dynamics.seqShift k) n) := by
  rw [Dynamics.seqRestrict_succ]; exact piTopWord_cons_subset_image hw (k 0) _

/-- Positive-length prefix-shift inclusion
$f_{k_0}(\pi_{\mathrm{top}}((\mathbf{k}|_n).\mathrm{tail})) \supseteq \pi_{\mathrm{top}}
(\mathbf{k}|_n)$ for $n \ge 1$. -/
theorem piTopWord_seqRestrict_subset_image_tail (hw : Dynamics.IsHyperbolicIFS F) (k : ℕ → ι)
    {n : ℕ} (hn : 1 ≤ n) :
    piTopWord hw (Dynamics.seqRestrict k n) ⊆
      F (k 0) '' piTopWord hw (Dynamics.seqRestrict k n).tail := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Dynamics.seqRestrict_succ, List.tail_cons] using
    piTopWord_cons_subset_image hw (k 0) (Dynamics.seqRestrict (Dynamics.seqShift k) m)

/-- At `minTopIndex ι` with injective $F_{i_{\min}}$, $\pi_{\mathrm{top}}(i_{\min} :: w) =
F_{i_{\min}}(\pi_{\mathrm{top}}(w))$. -/
theorem piTopWord_minTopIndex_cons (hw : Dynamics.IsHyperbolicIFS F)
    (hinj : Function.Injective (F (minTopIndex ι))) (w : Dynamics.Word ι) :
    piTopWord hw (minTopIndex ι :: w) = F (minTopIndex ι) '' piTopWord hw w := by
  refine Subset.antisymm (piTopWord_cons_subset_image hw (minTopIndex ι) w) ?_
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨hxA, hrest⟩ := (mem_piTopWord_iff_exists_attractor hw).mp hx
  have hFxA : F (minTopIndex ι) x ∈ (hw.attractor : Set X) :=
    (isInvariantSet_attractor hw).mapsTo (minTopIndex ι) hxA
  refine (coe_mem_piTopWord_iff hw ⟨F (minTopIndex ι) x, hFxA⟩ (minTopIndex ι :: w)).mpr ?_
  rw [topAddressMap_F_minTopIndex hw hinj ⟨x, hxA⟩, List.length_cons,
    Dynamics.seqRestrict_seqPrepend_succ, hrest]

/-- Inverse-branch cancellation $f_1^{-1}(\pi_{\mathrm{top}}(1 :: w)) = \pi_{\mathrm{top}}(w)$ at
`minTopIndex ι` under invertible IFS branches. -/
theorem image_invBranch_piTopWord_minTopIndex_cons (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) (w : Dynamics.Word ι) :
    invBranch hinv (minTopIndex ι) '' piTopWord hw (minTopIndex ι :: w) = piTopWord hw w := by
  rw [piTopWord_minTopIndex_cons hw (hinv (minTopIndex ι)).1 w, image_invBranch_image_F]

/-- Prepending `minTopIndex ι` preserves and reflects membership in `truncatedTopAddressSet` when
$F_{i_{\min}}$ is injective. -/
theorem minTopIndex_cons_mem_truncatedTopAddressSet_iff (hw : Dynamics.IsHyperbolicIFS F)
    (hinj : Function.Injective (F (minTopIndex ι))) {n : ℕ} {w : Dynamics.Word ι} :
    minTopIndex ι :: w ∈ truncatedTopAddressSet hw (n + 1) ↔ w ∈ truncatedTopAddressSet hw n := by
  constructor
  · intro h
    have hlen : w.length = n := Nat.succ.inj (length_of_mem_truncatedTopAddressSet hw h)
    have hne : (piTopWord hw (minTopIndex ι :: w)).Nonempty :=
      (nonempty_piTopWord_iff hw).mpr (by simpa [hlen] using h)
    rw [piTopWord_minTopIndex_cons hw hinj w] at hne
    exact hlen ▸ (nonempty_piTopWord_iff hw).mp hne.of_image
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Dynamics.seqPrepend (minTopIndex ι) k,
      image_seqPrepend_minTopIndex_subset_topAddressSet hw hinj ⟨k, hk, rfl⟩,
      Dynamics.seqRestrict_seqPrepend_succ (minTopIndex ι) k n⟩

/-- Right-truncation stability of $\Sigma_{\mathrm{top}, n}$ for $n \ge 1$. -/
theorem dropLast_mem_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F) {n : ℕ} (hn : 1 ≤ n)
    {w : Dynamics.Word ι} (hw_mem : w ∈ truncatedTopAddressSet hw n) :
    w.dropLast ∈ truncatedTopAddressSet hw (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rcases hw_mem with ⟨k, hk, rfl⟩
  rw [Nat.add_sub_cancel, Dynamics.seqRestrict_succ_append,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil (k m) []), List.dropLast_singleton,
    List.append_nil]
  exact seqRestrict_mem_truncatedTopAddressSet hw hk m

/-- Left-truncation stability of $\Sigma_{\mathrm{top}, n}$ ($n \ge 1$) under invertible
branches. -/
theorem tail_mem_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {n : ℕ} (hn : 1 ≤ n) {w : Dynamics.Word ι}
    (hw_mem : w ∈ truncatedTopAddressSet hw n) : w.tail ∈ truncatedTopAddressSet hw (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rcases hw_mem with ⟨k, hk, rfl⟩
  rw [Nat.add_sub_cancel, Dynamics.seqRestrict_succ, List.tail_cons]
  exact seqRestrict_mem_truncatedTopAddressSet hw (seqShift_mem_topAddressSet hw hinv hk) m

/-- Combined left and right truncation stability of $\Sigma_{\mathrm{top}, n}$ for $1 < n$. -/
theorem tail_and_dropLast_mem_truncatedTopAddressSet (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : ι, Function.Bijective (F i)) {n : ℕ} (hn : 1 < n) {w : Dynamics.Word ι}
    (hw_mem : w ∈ truncatedTopAddressSet hw n) :
    w.tail ∈ truncatedTopAddressSet hw (n - 1) ∧ w.dropLast ∈ truncatedTopAddressSet hw (n - 1) :=
  ⟨tail_mem_truncatedTopAddressSet hw hinv hn.le hw_mem,
    dropLast_mem_truncatedTopAddressSet hw hn.le hw_mem⟩

end TruncatedTopAddresses

/-! ### 6. Reversible Top Addresses and Concrete Overlapping Examples -/

/-- Period-$2$ alternating sequence `altSeq a b = (a, b, a, b, ...)` over an alphabet $\alpha$. -/
def altSeq {α : Type*} (a b : α) (n : ℕ) : α := if n % 2 = 0 then a else b

@[simp, grind =] lemma altSeq_zero {α : Type*} (a b : α) : altSeq a b 0 = a := rfl
@[simp, grind =] lemma altSeq_one {α : Type*} (a b : α) : altSeq a b 1 = b := rfl
@[simp] lemma seqShift_altSeq {α : Type*} (a b : α) :
    Dynamics.seqShift (altSeq a b) = altSeq b a := by
  funext n; simp only [Dynamics.seqShift_apply, altSeq]
  split_ifs with h₁ h₂ h₂ <;> first | omega | rfl

lemma reverse_seqRestrict_altSeq {α : Type*} (a b : α) (n : ℕ) :
    (Dynamics.seqRestrict (altSeq a b) n).reverse =
      if n % 2 = 0 then Dynamics.seqRestrict (altSeq b a) n
      else Dynamics.seqRestrict (altSeq a b) n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    conv_lhs =>
      rw [Dynamics.seqRestrict_succ_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih]
    simp only [altSeq]; split_ifs with hn hsn hsn
    · omega
    · rw [Dynamics.seqRestrict_succ, seqShift_altSeq, altSeq_zero]
    · rw [Dynamics.seqRestrict_succ, seqShift_altSeq, altSeq_zero]
    · omega

section ReversibleTopAddresses

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [Finite ι] [LinearOrder ι] [Nonempty ι] {F : ι → X → X}

/-- An address $\mathbf{i} \in (\mathbb{N} \to \iota)$ is reversible if $\mathbf{i} \in
\Sigma_{\mathrm{top}}$ and $(\mathbf{i}|_n)^{\mathrm{rev}} \in \Sigma_{\mathrm{top}, n}$ for all
$n \in \mathbb{N}$. -/
def IsReversibleTopSeq (hw : Dynamics.IsHyperbolicIFS F) (i : ℕ → ι) : Prop :=
  i ∈ topAddressSet hw ∧ ∀ n : ℕ, (Dynamics.seqRestrict i n).reverse ∈ truncatedTopAddressSet hw n

lemma isReversibleTopSeq_def (hw : Dynamics.IsHyperbolicIFS F) (i : ℕ → ι) :
    IsReversibleTopSeq hw i =
      (i ∈ topAddressSet hw ∧
        ∀ n : ℕ, (Dynamics.seqRestrict i n).reverse ∈ truncatedTopAddressSet hw n) := rfl
@[simp, grind =] lemma isReversibleTopSeq_iff (hw : Dynamics.IsHyperbolicIFS F) {i : ℕ → ι} :
    IsReversibleTopSeq hw i ↔
      i ∈ topAddressSet hw ∧
        ∀ n : ℕ, (Dynamics.seqRestrict i n).reverse ∈ truncatedTopAddressSet hw n := Iff.rfl
lemma IsReversibleTopSeq.mem_topAddressSet {hw : Dynamics.IsHyperbolicIFS F} {i : ℕ → ι}
    (hi : IsReversibleTopSeq hw i) : i ∈ topAddressSet hw := hi.1
lemma IsReversibleTopSeq.reverse_seqRestrict_mem {hw : Dynamics.IsHyperbolicIFS F} {i : ℕ → ι}
    (hi : IsReversibleTopSeq hw i) (n : ℕ) :
    (Dynamics.seqRestrict i n).reverse ∈ truncatedTopAddressSet hw n := hi.2 n

/-- For reversible $\mathbf{i}$ and $k \in \mathbb{N}$, $i_k :: (\mathbf{i}|_k)^{\mathrm{rev}} \in
\Sigma_{\mathrm{top}, k + 1}$. -/
theorem IsReversibleTopSeq.cons_reverse_seqRestrict_mem {hw : Dynamics.IsHyperbolicIFS F}
    {i : ℕ → ι} (hi : IsReversibleTopSeq hw i) (k : ℕ) :
    i k :: (Dynamics.seqRestrict i k).reverse ∈ truncatedTopAddressSet hw (k + 1) := by
  have hrev := hi.reverse_seqRestrict_mem (k + 1)
  rwa [Dynamics.seqRestrict_succ_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append] at hrev

/-- For reversible $\mathbf{i}$ and $k \in \mathbb{N}$, there exists $p \in \Sigma_{\mathrm{top},
k}$ with $i_k :: p \in \Sigma_{\mathrm{top}, k + 1}$. -/
theorem IsReversibleTopSeq.exists_cons_mem_truncatedTopAddressSet {hw : Dynamics.IsHyperbolicIFS F}
    {i : ℕ → ι} (hi : IsReversibleTopSeq hw i) (k : ℕ) :
    ∃ p ∈ truncatedTopAddressSet hw k, i k :: p ∈ truncatedTopAddressSet hw (k + 1) :=
  ⟨(Dynamics.seqRestrict i k).reverse, hi.reverse_seqRestrict_mem k,
    hi.cons_reverse_seqRestrict_mem k⟩

/-- `constMinTopSeq ι` ($\overline{1}$) belongs to $\Sigma_{\mathrm{top}}$ and is reversible for
every hyperbolic IFS. -/
theorem isReversibleTopSeq_constMinTopSeq (hw : Dynamics.IsHyperbolicIFS F) :
    IsReversibleTopSeq hw (constMinTopSeq ι) := by
  refine ⟨constMinTopSeq_mem_topAddressSet hw, fun n ↦ ?_⟩
  rw [seqRestrict_constMinTopSeq, List.reverse_replicate, ← seqRestrict_constMinTopSeq]
  exact seqRestrict_mem_truncatedTopAddressSet hw (constMinTopSeq_mem_topAddressSet hw) n

/-- Any constant sequence `fun _ ↦ a` in $\Sigma_{\mathrm{top}}$ is reversible. -/
theorem isReversibleTopSeq_const_of_mem_topAddressSet {hw : Dynamics.IsHyperbolicIFS F} {a : ι}
    (ha : (fun _ : ℕ ↦ a) ∈ topAddressSet hw) : IsReversibleTopSeq hw (fun _ : ℕ ↦ a) := by
  have hrep : ∀ n : ℕ, Dynamics.seqRestrict (fun _ : ℕ ↦ a) n = List.replicate n a := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Dynamics.seqRestrict_succ]
      change a :: Dynamics.seqRestrict (fun _ : ℕ ↦ a) n = List.replicate (n + 1) a
      rw [ih, List.replicate_succ]
  refine ⟨ha, fun n ↦ ?_⟩
  rw [hrep n, List.reverse_replicate, ← hrep n]
  exact seqRestrict_mem_truncatedTopAddressSet hw ha n

/-- If both alternating addresses $\overline{ab}$ and $\overline{ba}$ belong to
$\Sigma_{\mathrm{top}}$, then $\overline{ab}$ is reversible. -/
theorem isReversibleTopSeq_altSeq_of_mem {hw : Dynamics.IsHyperbolicIFS F} {a b : ι}
    (hab : altSeq a b ∈ topAddressSet hw) (hba : altSeq b a ∈ topAddressSet hw) :
    IsReversibleTopSeq hw (altSeq a b) := by
  refine ⟨hab, fun n ↦ ?_⟩; rw [reverse_seqRestrict_altSeq]; split_ifs
  · exact seqRestrict_mem_truncatedTopAddressSet hw hba n
  · exact seqRestrict_mem_truncatedTopAddressSet hw hab n

end ReversibleTopAddresses

section ConcreteExamples

private lemma mem_piTopWord_pair_real_iff {F : Fin 2 → ℝ → ℝ} (hw : Dynamics.IsHyperbolicIFS F)
    (hinv : ∀ i : Fin 2, Function.Bijective (F i)) (a b : Fin 2) (x : ℝ) :
    x ∈ piTopWord hw [a, b] ↔
      x ∈ (hw.attractor : Set ℝ) ∧ x ∈ topPartitionPiece hw a ∧
        invBranch hinv a x ∈ topPartitionPiece hw b := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, ha, hb⟩ ↦ ?_⟩
  · have hxA := piTopWord_subset_attractor hw [a, b] hx
    obtain ⟨ha, hb⟩ := (coe_mem_piTopWord_pair_iff hw hinv ⟨x, hxA⟩ a b).mp hx
    rw [topBranchIndex_eq_iff, coe_topsStepMap, ha] at hb
    exact ⟨hxA, (topBranchIndex_eq_iff hw).mp ha, hb⟩
  · refine (coe_mem_piTopWord_pair_iff hw hinv ⟨x, hx⟩ a b).mpr ?_
    have ha' : topBranchIndex hw ⟨x, hx⟩ = a := (topBranchIndex_eq_iff hw).mpr ha
    exact ⟨ha', (topBranchIndex_eq_iff hw).mpr (by rwa [coe_topsStepMap, ha'])⟩

private lemma isHyperbolicIFSWith_of_two_thirds {F : Fin 2 → ℝ → ℝ}
    (h : ∀ i : Fin 2, Dynamics.IsContractingSimilarity (2 / 3) (F i)) :
    Dynamics.IsHyperbolicIFSWith (2 / 3) F :=
  ⟨by norm_num, fun i ↦ by
    have hlip := (h i).lipschitzWith
    rwa [show Real.toNNReal (2 / 3) = (2 / 3 : ℝ≥0) by ext; norm_num] at hlip⟩

private lemma image_two_thirds_Icc : (fun x : ℝ ↦ 2 * x / 3) '' Icc 0 1 = Icc 0 (2 / 3) := by
  ext x; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨3 * x / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma twoBranch_attractor_and_partition {F : Fin 2 → ℝ → ℝ}
    (hw : Dynamics.IsHyperbolicIFS F) (h0 : F 0 '' Icc (0 : ℝ) 1 = Icc 0 (2 / 3))
    (h1 : F 1 '' Icc (0 : ℝ) 1 = Icc (1 / 3) 1) :
    (hw.attractor : Set ℝ) = Icc 0 1 ∧
      topPartitionPiece hw 0 = Icc 0 (2 / 3) ∧ topPartitionPiece hw 1 = Ioc (2 / 3) 1 := by
  have hA : (hw.attractor : Set ℝ) = Icc 0 1 := by
    symm; refine eq_attractor_of_isCompact_of_isInvariantSet hw isCompact_Icc
      (nonempty_Icc.mpr zero_le_one) (isInvariantSet_iff.mpr ?_)
    ext x; simp only [mem_iUnion, Fin.exists_fin_two, h0, h1, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun ⟨hx0, hx1⟩ ↦ ⟨hx0, by linarith⟩)
      fun ⟨hx0, hx1⟩ ↦ ⟨by linarith, hx1⟩,
      fun ⟨hx0, hx1⟩ ↦ if hle : x ≤ 2 / 3 then Or.inl ⟨hx0, hle⟩ else Or.inr ⟨by linarith, hx1⟩⟩
  refine ⟨hA, by rw [← minTopIndex_fin 2, topPartitionPiece_minTopIndex, minTopIndex_fin, hA, h0],
    ?_⟩
  ext x; simp only [mem_topPartitionPiece_iff, hA, h1, mem_Icc, mem_Ioc]
  refine ⟨fun ⟨⟨hx1, hx2⟩, hno⟩ ↦ ⟨?_, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith, hx2⟩, fun j hj ↦ ?_⟩⟩
  · by_contra! hle; exact hno 0 (by decide) (by rw [h0]; exact ⟨by linarith, hle⟩)
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [h0, mem_Icc]; intro ⟨_, hle⟩; linarith
    · exact (lt_irrefl _ hj).elim

private lemma isContractingSimilarity_affine {a b : ℝ} (ha : |a| = 2 / 3) :
    Dynamics.IsContractingSimilarity (2 / 3) (fun x : ℝ ↦ a * x + b) :=
  ⟨by norm_num, by norm_num, fun x y ↦ by
    simp only [Real.dist_eq]; rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul, ha]⟩

private lemma bijective_affine {a b : ℝ} (ha : a ≠ 0) : Function.Bijective (fun x ↦ a * x + b) :=
  ⟨fun x y h ↦ mul_left_cancel₀ ha (by linarith), fun y ↦ ⟨(y - b) / a, by field_simp; ring⟩⟩

/-! #### Overlapping Similarity System $f_0(x) = 2x/3$, $f_1(x) = 2x/3 + 1/3$ -/

/-- Overlapping two-branch affine IFS $f_0(x) = 2x/3$, $f_1(x) = 2x/3 + 1/3$ on $\mathbb{R}$. -/
noncomputable def example3IFS (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then 2 * x / 3 else 2 * x / 3 + 1 / 3

@[simp, grind =] lemma example3IFS_zero (x : ℝ) : example3IFS 0 x = 2 * x / 3 := rfl
@[simp, grind =] lemma example3IFS_one (x : ℝ) : example3IFS 1 x = 2 * x / 3 + 1 / 3 := rfl

/-- Each branch of `example3IFS` is a $(2/3)$-contracting similarity on $\mathbb{R}$. -/
theorem isContractingSimilarity_example3IFS (i : Fin 2) :
    Dynamics.IsContractingSimilarity (2 / 3) (example3IFS i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · convert isContractingSimilarity_affine (a := 2 / 3) (b := 0) (by norm_num) using 1
    ext x; simp only [example3IFS_zero]; ring
  · convert isContractingSimilarity_affine (a := 2 / 3) (b := 1 / 3) (by norm_num) using 1
    ext x; simp only [example3IFS_one]; ring

/-- `example3IFS` is hyperbolic with contraction factor $2/3$. -/
theorem isHyperbolicIFSWith_example3IFS : Dynamics.IsHyperbolicIFSWith (2 / 3) example3IFS :=
  isHyperbolicIFSWith_of_two_thirds isContractingSimilarity_example3IFS
/-- `example3IFS` is a hyperbolic IFS on $\mathbb{R}$. -/
theorem isHyperbolicIFS_example3IFS : Dynamics.IsHyperbolicIFS example3IFS :=
  isHyperbolicIFSWith_example3IFS.isHyperbolicIFS

/-- Every branch of `example3IFS` is bijective on $\mathbb{R}$. -/
theorem bijective_example3IFS (i : Fin 2) : Function.Bijective (example3IFS i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · convert bijective_affine (a := 2 / 3) (b := 0) (by norm_num) using 1
    ext x; simp only [example3IFS_zero]; ring
  · convert bijective_affine (a := 2 / 3) (b := 1 / 3) (by norm_num) using 1
    ext x; simp only [example3IFS_one]; ring

@[simp] lemma invBranch_example3IFS_zero (x : ℝ) :
    invBranch bijective_example3IFS 0 x = 3 * x / 2 :=
  (invBranch_apply_eq_iff bijective_example3IFS).mpr (by simp only [example3IFS_zero]; ring)
@[simp] lemma invBranch_example3IFS_one (x : ℝ) :
    invBranch bijective_example3IFS 1 x = (3 * x - 1) / 2 :=
  (invBranch_apply_eq_iff bijective_example3IFS).mpr (by simp only [example3IFS_one]; ring)

private lemma example3IFS_geom :
    (isHyperbolicIFS_example3IFS.attractor : Set ℝ) = Icc 0 1 ∧
      topPartitionPiece isHyperbolicIFS_example3IFS 0 = Icc 0 (2 / 3) ∧
      topPartitionPiece isHyperbolicIFS_example3IFS 1 = Ioc (2 / 3) 1 :=
  twoBranch_attractor_and_partition isHyperbolicIFS_example3IFS image_two_thirds_Icc <| by
    ext x; simp only [mem_image, mem_Icc, example3IFS_one]
    exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨(3 * x - 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- The attractor of `example3IFS` is $[0, 1]$. -/
theorem attractor_example3IFS : (isHyperbolicIFS_example3IFS.attractor : Set ℝ) = Icc 0 1 :=
  example3IFS_geom.1
/-- First tops partition piece $A_0 = [0, 2/3]$ of `example3IFS`. -/
theorem topPartitionPiece_example3IFS_zero :
    topPartitionPiece isHyperbolicIFS_example3IFS 0 = Icc 0 (2 / 3) := example3IFS_geom.2.1
/-- Second tops partition piece $A_1 = (2/3, 1]$ of `example3IFS`. -/
theorem topPartitionPiece_example3IFS_one :
    topPartitionPiece isHyperbolicIFS_example3IFS 1 = Ioc (2 / 3) 1 := example3IFS_geom.2.2

/-- Top address of $1 \in [0, 1]$ under `example3IFS` is `fun _ ↦ 1` (paper's $\overline{2}$). -/
theorem topAddressMap_example3IFS_one :
    topAddressMap isHyperbolicIFS_example3IFS
      ⟨1, by rw [attractor_example3IFS]; exact ⟨zero_le_one, le_rfl⟩⟩ = fun _ ↦ 1 := by
  let p : (isHyperbolicIFS_example3IFS.attractor : Set ℝ) :=
    ⟨1, by rw [attractor_example3IFS]; exact ⟨zero_le_one, le_rfl⟩⟩
  have hbr : topBranchIndex isHyperbolicIFS_example3IFS p = 1 := by
    rw [topBranchIndex_eq_iff, topPartitionPiece_example3IFS_one]; exact ⟨by norm_num, le_rfl⟩
  have hstep : topsStepMap isHyperbolicIFS_example3IFS bijective_example3IFS p = p := by
    apply Subtype.ext; rw [coe_topsStepMap, hbr, invBranch_example3IFS_one]; norm_num
  rw [topAddressMap_eq_topBranchIndex_iterate isHyperbolicIFS_example3IFS bijective_example3IFS p]
  funext n; rw [Function.iterate_fixed hstep n, hbr]

/-- `fun _ ↦ 0` (paper's $\overline{1}$) is a reversible top address of `example3IFS`. -/
theorem isReversibleTopSeq_example3IFS_const_zero :
    IsReversibleTopSeq isHyperbolicIFS_example3IFS (fun _ ↦ 0) := by
  simpa only [← constMinTopSeq_fin 2] using
    isReversibleTopSeq_constMinTopSeq isHyperbolicIFS_example3IFS
/-- `fun _ ↦ 1` (paper's $\overline{2}$) belongs to $\Sigma_{\mathrm{top}}$ for `example3IFS`. -/
theorem const_one_mem_topAddressSet_example3IFS :
    (fun _ : ℕ ↦ (1 : Fin 2)) ∈ topAddressSet isHyperbolicIFS_example3IFS :=
  ⟨⟨1, by rw [attractor_example3IFS]; exact ⟨zero_le_one, le_rfl⟩⟩, topAddressMap_example3IFS_one⟩
/-- `fun _ ↦ 1` (paper's $\overline{2}$) is a reversible top address of `example3IFS`. -/
theorem isReversibleTopSeq_example3IFS_const_one :
    IsReversibleTopSeq isHyperbolicIFS_example3IFS (fun _ ↦ 1) :=
  isReversibleTopSeq_const_of_mem_topAddressSet const_one_mem_topAddressSet_example3IFS

/-- Exact depth-$2$ truncated top cells of `example3IFS` on $[0, 1]$. -/
theorem piTopWord_example3IFS_pairs :
    piTopWord isHyperbolicIFS_example3IFS [0, 0] = Icc 0 (4 / 9) ∧
    piTopWord isHyperbolicIFS_example3IFS [0, 1] = Ioc (4 / 9) (2 / 3) ∧
    piTopWord isHyperbolicIFS_example3IFS [1, 0] = Ioc (2 / 3) (7 / 9) ∧
    piTopWord isHyperbolicIFS_example3IFS [1, 1] = Ioc (7 / 9) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    rw [mem_piTopWord_pair_real_iff isHyperbolicIFS_example3IFS bijective_example3IFS] <;>
    simp only [attractor_example3IFS, topPartitionPiece_example3IFS_zero,
      topPartitionPiece_example3IFS_one, invBranch_example3IFS_zero, invBranch_example3IFS_one,
      mem_Icc, mem_Ioc]
  · exact ⟨fun ⟨_, ⟨hx0, _⟩, ⟨_, h⟩⟩ ↦ ⟨hx0, by linarith⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, ⟨hx0, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · exact ⟨fun ⟨_, ⟨_, hx1⟩, ⟨h, _⟩⟩ ↦ ⟨by linarith, hx1⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hx1⟩, ⟨by linarith, by linarith⟩⟩⟩
  · exact ⟨fun ⟨_, ⟨hx0, _⟩, ⟨_, h⟩⟩ ↦ ⟨hx0, by linarith⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨hx0, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  · exact ⟨fun ⟨_, ⟨_, hx1⟩, ⟨h, _⟩⟩ ↦ ⟨by linarith, hx1⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, hx1⟩, ⟨by linarith, hx1⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- At depth $3$ in `example3IFS`, `[1, 0, 0]` (paper's $211$) does not belong to
$\Sigma_{\mathrm{top}, 3}$. -/
theorem not_mem_truncatedTopAddressSet_example3IFS_one_zero_zero :
    [(1 : Fin 2), 0, 0] ∉ truncatedTopAddressSet isHyperbolicIFS_example3IFS 3 := by
  change [(1 : Fin 2), 0, 0] ∉
    truncatedTopAddressSet isHyperbolicIFS_example3IFS [(1 : Fin 2), 0, 0].length
  rw [← nonempty_piTopWord_iff]; rintro ⟨x, hx⟩
  have hx_cell := piTopWord_subset_ifsCell isHyperbolicIFS_example3IFS [1, 0, 0] hx
  rw [attractor_example3IFS, Dynamics.ifsCell_def] at hx_cell
  rcases hx_cell with ⟨y, ⟨hy0, hy1⟩, rfl⟩
  simp only [Dynamics.wordMap_cons, Dynamics.wordMap_nil, Function.comp_apply, id_eq,
    example3IFS_zero, example3IFS_one] at hx ⊢
  obtain ⟨hxA, hrest⟩ := (mem_piTopWord_iff_exists_attractor isHyperbolicIFS_example3IFS).mp hx
  have hbr0 : topBranchIndex isHyperbolicIFS_example3IFS ⟨_, hxA⟩ = 0 := by
    rw [topBranchIndex_eq_iff, topPartitionPiece_example3IFS_zero, mem_Icc]
    exact ⟨by linarith, by linarith⟩
  rw [topBranchIndex_eq_topAddressMap_zero] at hbr0
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Dynamics.seqRestrict_succ,
    List.cons.injEq] at hrest
  exact Fin.zero_ne_one (hbr0.symm.trans hrest.1)

/-! #### Overlapping Orientation-Reversing System $f_0(x) = 2x/3$, $f_1(x) = 1 - 2x/3$ -/

/-- Overlapping two-branch affine IFS $f_0(x) = 2x/3$, $f_1(x) = 1 - 2x/3$ on $\mathbb{R}$. -/
noncomputable def example4IFS (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then 2 * x / 3 else 1 - 2 * x / 3

@[simp, grind =] lemma example4IFS_zero (x : ℝ) : example4IFS 0 x = 2 * x / 3 := rfl
@[simp, grind =] lemma example4IFS_one (x : ℝ) : example4IFS 1 x = 1 - 2 * x / 3 := rfl

/-- Each branch of `example4IFS` is a $(2/3)$-contracting similarity on $\mathbb{R}$. -/
theorem isContractingSimilarity_example4IFS (i : Fin 2) :
    Dynamics.IsContractingSimilarity (2 / 3) (example4IFS i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact isContractingSimilarity_example3IFS 0
  · convert isContractingSimilarity_affine (a := -(2 / 3)) (b := 1) (by norm_num) using 1
    ext x; simp only [example4IFS_one]; ring

/-- `example4IFS` is hyperbolic with contraction factor $2/3$. -/
theorem isHyperbolicIFSWith_example4IFS : Dynamics.IsHyperbolicIFSWith (2 / 3) example4IFS :=
  isHyperbolicIFSWith_of_two_thirds isContractingSimilarity_example4IFS
/-- `example4IFS` is a hyperbolic IFS on $\mathbb{R}$. -/
theorem isHyperbolicIFS_example4IFS : Dynamics.IsHyperbolicIFS example4IFS :=
  isHyperbolicIFSWith_example4IFS.isHyperbolicIFS

/-- Every branch of `example4IFS` is bijective on $\mathbb{R}$. -/
theorem bijective_example4IFS (i : Fin 2) : Function.Bijective (example4IFS i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact bijective_example3IFS 0
  · convert bijective_affine (a := -(2 / 3)) (b := 1) (by norm_num) using 1
    ext x; simp only [example4IFS_one]; ring

@[simp] lemma invBranch_example4IFS_zero (x : ℝ) :
    invBranch bijective_example4IFS 0 x = 3 * x / 2 :=
  (invBranch_apply_eq_iff bijective_example4IFS).mpr (by simp only [example4IFS_zero]; ring)
@[simp] lemma invBranch_example4IFS_one (x : ℝ) :
    invBranch bijective_example4IFS 1 x = 3 * (1 - x) / 2 :=
  (invBranch_apply_eq_iff bijective_example4IFS).mpr (by simp only [example4IFS_one]; ring)

private lemma example4IFS_geom :
    (isHyperbolicIFS_example4IFS.attractor : Set ℝ) = Icc 0 1 ∧
      topPartitionPiece isHyperbolicIFS_example4IFS 0 = Icc 0 (2 / 3) ∧
      topPartitionPiece isHyperbolicIFS_example4IFS 1 = Ioc (2 / 3) 1 :=
  twoBranch_attractor_and_partition isHyperbolicIFS_example4IFS image_two_thirds_Icc <| by
    ext x; simp only [mem_image, mem_Icc, example4IFS_one]
    exact ⟨fun ⟨y, ⟨hy0, hy1⟩, hyx⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨3 * (1 - x) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- The attractor of `example4IFS` is $[0, 1]$. -/
theorem attractor_example4IFS : (isHyperbolicIFS_example4IFS.attractor : Set ℝ) = Icc 0 1 :=
  example4IFS_geom.1
/-- First tops partition piece $A_0 = [0, 2/3]$ of `example4IFS`. -/
theorem topPartitionPiece_example4IFS_zero :
    topPartitionPiece isHyperbolicIFS_example4IFS 0 = Icc 0 (2 / 3) := example4IFS_geom.2.1
/-- Second tops partition piece $A_1 = (2/3, 1]$ of `example4IFS`. -/
theorem topPartitionPiece_example4IFS_one :
    topPartitionPiece isHyperbolicIFS_example4IFS 1 = Ioc (2 / 3) 1 := example4IFS_geom.2.2

/-- Top addresses of $6/13$ and $9/13$ under `example4IFS` are `altSeq 0 1` ($\overline{12}$) and
`altSeq 1 0` ($\overline{21}$). -/
theorem topAddressMap_example4IFS_periodic_pair :
    topAddressMap isHyperbolicIFS_example4IFS
      ⟨6 / 13, by rw [attractor_example4IFS]; norm_num⟩ = altSeq 0 1 ∧
    topAddressMap isHyperbolicIFS_example4IFS
      ⟨9 / 13, by rw [attractor_example4IFS]; norm_num⟩ = altSeq 1 0 := by
  let p₀ : (isHyperbolicIFS_example4IFS.attractor : Set ℝ) :=
    ⟨6 / 13, by rw [attractor_example4IFS]; norm_num⟩
  let p₁ : (isHyperbolicIFS_example4IFS.attractor : Set ℝ) :=
    ⟨9 / 13, by rw [attractor_example4IFS]; norm_num⟩
  have hbr₀ : topBranchIndex isHyperbolicIFS_example4IFS p₀ = 0 := by
    rw [topBranchIndex_eq_iff, topPartitionPiece_example4IFS_zero]
    change (6 / 13 : ℝ) ∈ Icc 0 (2 / 3); norm_num
  have hbr₁ : topBranchIndex isHyperbolicIFS_example4IFS p₁ = 1 := by
    rw [topBranchIndex_eq_iff, topPartitionPiece_example4IFS_one]
    change (9 / 13 : ℝ) ∈ Ioc (2 / 3) 1; norm_num
  have hstep₀ : topsStepMap isHyperbolicIFS_example4IFS bijective_example4IFS p₀ = p₁ := by
    apply Subtype.ext; rw [coe_topsStepMap, hbr₀, invBranch_example4IFS_zero]
    change 3 * (6 / 13 : ℝ) / 2 = 9 / 13; norm_num
  have hstep₁ : topsStepMap isHyperbolicIFS_example4IFS bijective_example4IFS p₁ = p₀ := by
    apply Subtype.ext; rw [coe_topsStepMap, hbr₁, invBranch_example4IFS_one]
    change 3 * (1 - (9 / 13 : ℝ)) / 2 = 6 / 13; norm_num
  have hiter : ∀ n : ℕ,
      (topsStepMap isHyperbolicIFS_example4IFS bijective_example4IFS)^[n] p₀ =
        (if n % 2 = 0 then p₀ else p₁) ∧
      (topsStepMap isHyperbolicIFS_example4IFS bijective_example4IFS)^[n] p₁ =
        (if n % 2 = 0 then p₁ else p₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
      split_ifs <;> first | omega | exact ⟨hstep₀, hstep₁⟩ | exact ⟨hstep₁, hstep₀⟩
  refine ⟨?_, ?_⟩ <;>
    rw [topAddressMap_eq_topBranchIndex_iterate isHyperbolicIFS_example4IFS
      bijective_example4IFS] <;> funext n
  · rw [(hiter n).1]; split_ifs with h <;> simp [altSeq, h, hbr₀, hbr₁]
  · rw [(hiter n).2]; split_ifs with h <;> simp [altSeq, h, hbr₀, hbr₁]

/-- `fun _ ↦ 0` (paper's $\overline{1}$) is a reversible top address of `example4IFS`. -/
theorem isReversibleTopSeq_example4IFS_const_zero :
    IsReversibleTopSeq isHyperbolicIFS_example4IFS (fun _ ↦ 0) := by
  simpa only [← constMinTopSeq_fin 2] using
    isReversibleTopSeq_constMinTopSeq isHyperbolicIFS_example4IFS
/-- `altSeq 0 1` (paper's $\overline{12}$) is a reversible top address of `example4IFS`. -/
theorem isReversibleTopSeq_example4IFS_alt01 :
    IsReversibleTopSeq isHyperbolicIFS_example4IFS (altSeq 0 1) :=
  isReversibleTopSeq_altSeq_of_mem
    ⟨_, topAddressMap_example4IFS_periodic_pair.1⟩ ⟨_, topAddressMap_example4IFS_periodic_pair.2⟩
/-- `altSeq 1 0` (paper's $\overline{21}$) is a reversible top address of `example4IFS`. -/
theorem isReversibleTopSeq_example4IFS_alt10 :
    IsReversibleTopSeq isHyperbolicIFS_example4IFS (altSeq 1 0) :=
  isReversibleTopSeq_altSeq_of_mem
    ⟨_, topAddressMap_example4IFS_periodic_pair.2⟩ ⟨_, topAddressMap_example4IFS_periodic_pair.1⟩

/-- At depth $2$ in `example4IFS`, the truncated top cell of `[1, 1]` (paper's $22$) is empty. -/
theorem piTopWord_example4IFS_one_one :
    piTopWord isHyperbolicIFS_example4IFS [1, 1] = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]
  rw [mem_piTopWord_pair_real_iff isHyperbolicIFS_example4IFS bijective_example4IFS]
  rintro ⟨_, ha, hb⟩; rw [topPartitionPiece_example4IFS_one, mem_Ioc] at ha hb
  rw [invBranch_example4IFS_one] at hb; linarith [ha.1, hb.1]

/-- At depth $2$ in `example4IFS`, `[1, 1]` (paper's $22$) does not belong to
$\Sigma_{\mathrm{top}, 2}$. -/
theorem not_mem_truncatedTopAddressSet_example4IFS_one_one :
    [(1 : Fin 2), 1] ∉ truncatedTopAddressSet isHyperbolicIFS_example4IFS 2 := by
  change [(1 : Fin 2), 1] ∉
    truncatedTopAddressSet isHyperbolicIFS_example4IFS [(1 : Fin 2), 1].length
  rw [← piTopWord_eq_empty_iff]; exact piTopWord_example4IFS_one_one

/-- Under fractal-top priority ($0 >_{\mathrm{top}} 1$), `fun _ ↦ 1` (paper's $\overline{2}$) does
not belong to $\Sigma_{\mathrm{top}}$ for `example4IFS`. -/
theorem const_one_not_mem_topAddressSet_example4IFS :
    (fun _ : ℕ ↦ (1 : Fin 2)) ∉ topAddressSet isHyperbolicIFS_example4IFS := fun hmem ↦
  not_mem_truncatedTopAddressSet_example4IFS_one_one
    (seqRestrict_mem_truncatedTopAddressSet isHyperbolicIFS_example4IFS hmem 2)

/-- Consequently, `fun _ ↦ 1` (paper's $\overline{2}$) is not reversible for `example4IFS`. -/
theorem not_isReversibleTopSeq_example4IFS_const_one :
    ¬ IsReversibleTopSeq isHyperbolicIFS_example4IFS (fun _ : ℕ ↦ (1 : Fin 2)) :=
  fun h ↦ const_one_not_mem_topAddressSet_example4IFS h.mem_topAddressSet

end ConcreteExamples

end Papers.arxiv_2302_10372
