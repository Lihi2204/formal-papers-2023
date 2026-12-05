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
public import Papers.arxiv_2307_01967.LCPTreeDef
import Mathlib.Data.List.GetD

/-!
# Linear-Time Monotone-Stack LCP-Interval Tree Construction

This module formalizes the linear-time monotone-stack construction of the LCP-interval tree
(suffix tree topology) of a string `R : List ℕ` from its suffix array `sa` and LCP array
`lcpArray R sa` (`Cslib.Algorithms.Lean.SuffixArray.{IsSuffixArray, lcpArray}`).

Applied to `R = T.reverse`, the resulting tree has `numNodes ≤ 2 * R.length` vertices
(for `R.length ≥ 1`) whose non-root nodes stand in exact bijection with the nonempty `endPos`
equivalence classes of `T`, with `parent` arrays encoding the exact suffix links of `DAWG(T)`.

## Main definitions

* `Papers.arxiv_2307_01967.LCPTree`: flat array representation of the LCP-interval tree
  (`numNodes`, `depth`, `parent`, `lb`, `rb`, `rep`, `leafOfRank`).
* `Papers.arxiv_2307_01967.buildLCPTree`: single-pass monotone-stack construction from
  `(n, sa, lcp)`.

## Main results

* `Papers.arxiv_2307_01967.le_lcpLen_sa_iff`: range-minimum characterization of `lcpArray`.
* `Papers.arxiv_2307_01967.buildLCPTree_spec`: complete structural specification of
  `buildLCPTree` (node count `≤ 2 * R.length`, array sizes, interval/depth/parent-depth
  invariants, injectivity of `(lb, rb)`, and surjectivity onto all nonempty prefix-occurrence
  intervals of `R`).
-/

namespace Papers.arxiv_2307_01967

open Cslib.Algorithms.Lean.SuffixArray

/-! ### Array access helpers -/

private theorem getD_setIfInBounds_eq {a : Array ℕ} {i j v d : ℕ} (hi : i < a.size) :
    (a.setIfInBounds i v).getD j d = if j = i then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · have hij : i ≠ j := Ne.symm hji
    simp [hji, hij]

private theorem getD_push_eq {a : Array ℕ} {j v d : ℕ} :
    (a.push v).getD j d = if j = a.size then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases hj : j < a.size
  · have hne : j ≠ a.size := by omega
    simp [hj, hne]
  · by_cases heq : j = a.size
    · subst heq; simp
    · have hgt : a.size ≤ j := by omega
      simp [hj, heq]

private theorem list_getD_eq_getElem {l : List ℕ} {i d : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem not_lt_of_isPrefix {u v : List ℕ} (hp : u <+: v) : ¬(v < u) := by
  induction u generalizing v with
  | nil => intro hlt; cases hlt
  | cons a us ih =>
    cases v with
    | nil => cases hp with | intro t ht => cases ht
    | cons b vs =>
      obtain ⟨t, ht⟩ := hp
      rw [List.cons_append] at ht
      rcases List.cons.inj ht with ⟨rfl, htail⟩
      intro hlt
      exact ih ⟨t, htail⟩ (List.lex_cons_iff.mp hlt)

/-! ### Suffix array and LCP array RMQ lemmas -/

public section

/-- Range-minimum characterization of `lcpArray`: for `i < j < R.length`, `d` is at most the
LCP length of `R.drop sa[i]` and `R.drop sa[j]` iff `d ≤ (lcpArray R sa)[k]` for all
`i < k ≤ j`. -/
theorem le_lcpLen_sa_iff {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {i j d : ℕ} (hij : i < j) (hj : j < R.length) :
    d ≤ List.lcpLen (R.drop (sa[i]'(by rw [hsa.length_eq]; omega)))
        (R.drop (sa[j]'(by rw [hsa.length_eq]; omega))) ↔
      ∀ k (_ : i < k) (_ : k ≤ j),
        d ≤ (lcpArray R sa)[k]'(by rw [length_lcpArray, hsa.length_eq]; omega) := by
  have hlen : sa.length = R.length := hsa.length_eq
  constructor
  · intro hd k hik hkj
    rw [getElem_lcpArray_of_pos R sa _ (by omega)]
    have h1 : R.drop (sa[i]'(by omega)) ≤ R.drop (sa[k - 1]'(by omega)) := by
      rcases eq_or_lt_of_le (show i ≤ k - 1 by omega) with heq | hlt
      · simp [heq]
      · exact le_of_lt (hsa.drop_lt_drop hlt (by omega))
    have h2 : R.drop (sa[k - 1]'(by omega)) ≤ R.drop (sa[k]'(by omega)) :=
      le_of_lt (hsa.drop_lt_drop (by omega) (by omega))
    have h3 : R.drop (sa[k]'(by omega)) ≤ R.drop (sa[j]'(by omega)) := by
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (hsa.drop_lt_drop hlt (by omega))
    have hl1 := List.lcpLen_le_lcpLen_of_le_of_le_left (h1.trans h2) h3
    have hl2 := List.lcpLen_le_lcpLen_of_le_of_le_right h1 h2
    exact le_trans hd (le_trans hl1 hl2)
  · intro hall
    induction j with
    | zero => omega
    | succ j' ih =>
      have hk : d ≤ (lcpArray R sa)[j' + 1]'(by rw [length_lcpArray, hlen]; omega) :=
        hall (j' + 1) hij (le_refl _)
      rw [getElem_lcpArray_of_pos R sa _ (by omega)] at hk
      simp only [Nat.add_sub_cancel] at hk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hk
      · have ih' := ih hlt (by omega) (fun k hik hkj' => hall k hik (by omega))
        rw [List.le_lcpLen_iff] at ih' hk ⊢
        exact ⟨ih'.1, hk.2.1, ih'.2.2.trans hk.2.2⟩

/-- For `0 < r < R.length`, `(lcpArray R sa)[r]` is strictly less than the length
`R.length - sa[r]` of the suffix at rank `r`. -/
theorem getElem_lcpArray_lt_sufLen {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {r : ℕ} (hr0 : 0 < r) (hr : r < R.length) :
    (lcpArray R sa)[r]'(by rw [length_lcpArray, hsa.length_eq]; omega) <
      R.length - sa[r]'(by rw [hsa.length_eq]; omega) := by
  have hlen : sa.length = R.length := hsa.length_eq
  rw [getElem_lcpArray_of_pos R sa _ hr0]
  have hlt : R.drop (sa[r - 1]'(by omega)) < R.drop (sa[r]'(by omega)) :=
    hsa.drop_lt_drop (by omega) (by omega)
  have hle : List.lcpLen (R.drop (sa[r - 1]'(by omega))) (R.drop (sa[r]'(by omega))) ≤
      (R.drop (sa[r]'(by omega))).length := List.lcpLen_le_length_right _ _
  rw [List.length_drop] at hle
  by_contra hge
  have heq : List.lcpLen (R.drop (sa[r - 1]'(by omega))) (R.drop (sa[r]'(by omega))) =
      (R.drop (sa[r]'(by omega))).length := by rw [List.length_drop]; omega
  obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp (le_of_eq heq.symm)
  rw [List.take_length] at htake
  have hpref : R.drop (sa[r]'(by omega)) <+: R.drop (sa[r - 1]'(by omega)) := by
    rw [← htake]; exact List.take_prefix _ _
  exact not_lt_of_isPrefix hpref hlt

/-- For `0 < r < R.length`, `(lcpArray R sa)[r]` is at most the length `R.length - sa[r - 1]` of
the preceding suffix. -/
theorem getElem_lcpArray_le_prev_sufLen {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {r : ℕ} (hr0 : 0 < r) (hr : r < R.length) :
    (lcpArray R sa)[r]'(by rw [length_lcpArray, hsa.length_eq]; omega) ≤
      R.length - sa[r - 1]'(by rw [hsa.length_eq]; omega) := by
  have hlen : sa.length = R.length := hsa.length_eq
  rw [getElem_lcpArray_of_pos R sa _ hr0]
  have hle := List.lcpLen_le_length_left
    (R.drop (sa[r - 1]'(by omega))) (R.drop (sa[r]'(by omega)))
  rwa [List.length_drop] at hle

end

/-! ### Stack-chain helpers -/

private def StackChain (depth parent lb : Array ℕ) : List ℕ → Prop
  | [] => False
  | [u] => u = 0
  | u :: p :: rest =>
      u ≠ 0 ∧ u < depth.size ∧ parent.getD u 0 = p ∧
      depth.getD p 0 < depth.getD u 0 ∧
      (p ≠ 0 → lb.getD p 0 < lb.getD u 0) ∧
      StackChain depth parent lb (p :: rest)

private theorem stackChain_ne_nil {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) : stk ≠ [] := by
  intro h; rw [h] at hc; exact hc

private theorem stackChain_headD_mem {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) : stk.headD 0 ∈ stk := by
  cases stk with
  | nil => cases hc
  | cons a _ => simp

private theorem stackChain_mem_lt {d p l : Array ℕ} {stk : List ℕ}
    (h0 : 0 < d.size) (hc : StackChain d p l stk) : ∀ u ∈ stk, u < d.size := by
  induction stk with
  | nil => cases hc
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [StackChain] at hc
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega
    | cons q rest' =>
      rcases hc with ⟨_, hu, _, _, _, hc'⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hu
      · exact ih hc' x hm

private theorem stackChain_lb_lt_of_mem {d p l : Array ℕ} {u : ℕ} {rest : List ℕ}
    (hc : StackChain d p l (u :: rest)) :
    ∀ w ∈ rest, w ≠ 0 → l.getD w 0 < l.getD u 0 := by
  induction rest generalizing u with
  | nil => intro _ hw; cases hw
  | cons q rest' ih =>
    rcases hc with ⟨_, _, _, _, hlb, hc'⟩
    intro w hw hw0
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hlb hw0
    · have hq0 : q ≠ 0 := by
        cases rest' with
        | nil => cases hm
        | cons _ _ => exact hc'.1
      exact lt_trans (ih hc' w hm hw0) (hlb hq0)

private theorem stackChain_depth_lt_of_mem {d p l : Array ℕ} {u : ℕ} {rest : List ℕ}
    (hc : StackChain d p l (u :: rest)) :
    ∀ w ∈ rest, d.getD w 0 < d.getD u 0 := by
  induction rest generalizing u with
  | nil => intro _ hw; cases hw
  | cons q rest' ih =>
    rcases hc with ⟨_, _, _, hd, _, hc'⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hd
    · exact lt_trans (ih hc' w hm) hd

private theorem stackChain_nodup {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) : stk.Nodup := by
  induction stk with
  | nil => cases hc
  | cons a bs ih =>
    cases bs with
    | nil => exact List.nodup_singleton _
    | cons b bs' =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hc.2.2.2.2.2⟩
      exact lt_irrefl _ (stackChain_depth_lt_of_mem hc a hm)

private theorem stackChain_lb_inj {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) :
    ∀ a ∈ stk, a ≠ 0 → ∀ b ∈ stk, b ≠ 0 → l.getD a 0 = l.getD b 0 → a = b := by
  induction stk with
  | nil => intro _ ha; cases ha
  | cons c cs ih =>
    intro a ha ha0 b hb hb0 hab
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab (ne_of_gt (stackChain_lb_lt_of_mem hc b hb' hb0))
    · exact absurd hab (ne_of_lt (stackChain_lb_lt_of_mem hc a ha' ha0))
    · cases cs with
      | nil => cases ha'
      | cons _ _ => exact ih hc.2.2.2.2.2 a ha' ha0 b hb' hb0 hab

private theorem stackChain_zero_mem {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) : 0 ∈ stk := by
  induction stk with
  | nil => cases hc
  | cons u rest ih =>
    cases rest with
    | nil => simp [StackChain] at hc; simp [hc]
    | cons _ _ => exact List.mem_cons_of_mem u (ih hc.2.2.2.2.2)

private theorem stackChain_parent_mem {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) : ∀ x ∈ stk, x ≠ 0 → p.getD x 0 ∈ stk := by
  induction stk with
  | nil => intro _ hx; cases hx
  | cons a bs ih =>
    intro x hx hx0
    cases bs with
    | nil =>
      simp only [StackChain] at hc
      simp only [List.mem_singleton] at hx
      exact absurd (hx.trans hc) hx0
    | cons b bs' =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hc.2.2.1]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hc.2.2.2.2.2 x hx' hx0)

private theorem stackChain_depth_le_head {d p l : Array ℕ} {stk : List ℕ}
    (hc : StackChain d p l stk) : ∀ u ∈ stk, d.getD u 0 ≤ d.getD (stk.headD 0) 0 := by
  cases stk with
  | nil => cases hc
  | cons t ts =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hts
    · exact le_refl _
    · exact le_of_lt (stackChain_depth_lt_of_mem hc u hts)

private theorem stackChain_mono {d₁ p₁ l₁ d₂ p₂ l₂ : Array ℕ} {stk : List ℕ}
    (hc : StackChain d₁ p₁ l₁ stk) (hsz : d₁.size ≤ d₂.size)
    (hd : ∀ u ∈ stk, d₂.getD u 0 = d₁.getD u 0)
    (hp : ∀ u ∈ stk, p₂.getD u 0 = p₁.getD u 0)
    (hl : ∀ u ∈ stk, l₂.getD u 0 = l₁.getD u 0) :
    StackChain d₂ p₂ l₂ stk := by
  induction stk with
  | nil => cases hc
  | cons u rest ih =>
    cases rest with
    | nil => exact hc
    | cons q rest' =>
      rcases hc with ⟨hu0, hu, hpu, hdu, hlu, hc'⟩
      refine ⟨hu0, by omega, ?_, ?_, ?_,
        ih hc' (fun x hx => hd x (List.mem_cons_of_mem _ hx))
          (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hl x (List.mem_cons_of_mem _ hx))⟩
      · rw [hp u List.mem_cons_self]; exact hpu
      · rw [hd q (List.mem_cons_of_mem _ List.mem_cons_self), hd u List.mem_cons_self]; exact hdu
      · intro hq0
        rw [hl q (List.mem_cons_of_mem _ List.mem_cons_self), hl u List.mem_cons_self]
        exact hlu hq0

private theorem stackChain_append_not_last_par {d p l : Array ℕ} {l₁ l₂ : List ℕ}
    (hc : StackChain d p l (l₁ ++ l₂)) :
    ∀ x ∈ l₁, (hne : l₁ ≠ []) → x ≠ l₁.getLast hne → p.getD x 0 ∈ l₁ := by
  induction l₁ with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
    intro x hx _ hnx
    cases as with
    | nil =>
      simp only [List.mem_singleton] at hx
      exact absurd hx (by simpa using hnx)
    | cons b bs =>
      simp only [List.cons_append] at hc
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hc.2.2.1]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem a
          (ih hc.2.2.2.2.2 x hx' (List.cons_ne_nil b bs) (by simpa using hnx))

private theorem stackChain_append_lb_lt {d p l : Array ℕ} {l₁ l₂ : List ℕ}
    (hc : StackChain d p l (l₁ ++ l₂)) (h1 : l₁ ≠ []) (h2 : l₂ ≠ [])
    (hhd : l₂.headD 0 ≠ 0) :
    l.getD (l₂.headD 0) 0 < l.getD (l₁.getLast h1) 0 := by
  induction l₁ with
  | nil => exact absurd rfl h1
  | cons a as ih =>
    cases as with
    | nil =>
      obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil h2
      simp only [List.singleton_append] at hc
      simp only [List.getLast_singleton, List.headD_cons] at hhd ⊢
      exact hc.2.2.2.2.1 hhd
    | cons c cs =>
      simp only [List.cons_append] at hc
      exact ih hc.2.2.2.2.2 (List.cons_ne_nil c cs)

/-! ### Loop invariants (`LCPInv` and mid-step `MidInv`) -/

private def NodeBasic (R sa : List ℕ) (r : ℕ) (st : LCPTreeState) : Prop :=
  ∀ u, 0 < u → u < st.depth.size →
    0 < st.depth.getD u 0 ∧ st.parent.getD u 0 < st.depth.size ∧
    st.depth.getD (st.parent.getD u 0) 0 < st.depth.getD u 0 ∧
    st.lb.getD u 0 < r ∧ st.rep.getD u 0 = sa.getD (st.lb.getD u 0) 0 ∧
    st.depth.getD u 0 ≤ R.length - st.rep.getD u 0 ∧
    st.lb.getD (st.parent.getD u 0) 0 ≤ st.lb.getD u 0

private def ClosedSpec (R sa : List ℕ) (r : ℕ) (st : LCPTreeState) : Prop :=
  ∀ u, 0 < u → u < st.depth.size → u ∉ st.stack →
    st.lb.getD u 0 ≤ st.rb.getD u 0 ∧ st.rb.getD u 0 + 1 < r ∧
    (∀ k, st.lb.getD u 0 < k → k ≤ st.rb.getD u 0 →
      st.depth.getD u 0 ≤ (lcpArray R sa).getD k 0) ∧
    st.depth.getD (st.parent.getD u 0) 0 =
      max (if st.lb.getD u 0 = 0 then 0 else (lcpArray R sa).getD (st.lb.getD u 0) 0)
        ((lcpArray R sa).getD (st.rb.getD u 0 + 1) 0) ∧
    (st.parent.getD u 0 ∉ st.stack → st.rb.getD u 0 ≤ st.rb.getD (st.parent.getD u 0) 0) ∧
    ((st.lb.getD u 0 = st.rb.getD u 0 ∧
        st.depth.getD u 0 = R.length - sa.getD (st.lb.getD u 0) 0) ∨
      ∃ k, st.lb.getD u 0 < k ∧ k ≤ st.rb.getD u 0 ∧
        (lcpArray R sa).getD k 0 = st.depth.getD u 0)

private def ClosedInj (st : LCPTreeState) : Prop :=
  ∀ u v, 0 < u → u < st.depth.size → u ∉ st.stack →
    0 < v → v < st.depth.size → v ∉ st.stack →
    st.lb.getD u 0 = st.lb.getD v 0 → st.rb.getD u 0 = st.rb.getD v 0 → u = v

private def LeafSpec (R sa : List ℕ) (r : ℕ) (st : LCPTreeState) : Prop :=
  ∀ j < r, let leaf := st.leafOfRank.getD j 0
    0 < leaf ∧ leaf < st.depth.size ∧ st.lb.getD leaf 0 = j ∧
    st.rep.getD leaf 0 = sa.getD j 0 ∧ st.depth.getD leaf 0 = R.length - sa.getD j 0

/-- Full loop invariant after processing ranks `0, …, r - 1` (`0 ≤ r ≤ R.length`). -/
private structure LCPInv (R sa : List ℕ) (r : ℕ) (st : LCPTreeState) : Prop where
  size_pos : 0 < st.depth.size
  size_le : st.depth.size ≤ if r = 0 then 1 else 2 * r
  size_parent : st.parent.size = st.depth.size
  size_lb : st.lb.size = st.depth.size
  size_rb : st.rb.size = st.depth.size
  size_rep : st.rep.size = st.depth.size
  size_leaf : st.leafOfRank.size = R.length
  root_depth : st.depth.getD 0 0 = 0
  root_parent : st.parent.getD 0 0 = 0
  root_lb : st.lb.getD 0 0 = 0
  chain : StackChain st.depth st.parent st.lb st.stack
  top_spec : ∀ _ : 0 < r, let top := st.stack.headD 0
    top ≠ 0 ∧ top = st.leafOfRank.getD (r - 1) 0 ∧
    st.lb.getD top 0 = r - 1 ∧ st.depth.getD top 0 = R.length - sa.getD (r - 1) 0
  leaf_spec : LeafSpec R sa r st
  node_basic : NodeBasic R sa r st
  open_spec : ∀ u ∈ st.stack, u ≠ 0 →
    st.depth.getD (st.parent.getD u 0) 0 =
      (if st.lb.getD u 0 = 0 then 0 else (lcpArray R sa).getD (st.lb.getD u 0) 0) ∧
    (∀ k, st.lb.getD u 0 < k → k < r → st.depth.getD u 0 ≤ (lcpArray R sa).getD k 0) ∧
    ((st.lb.getD u 0 = r - 1 ∧ st.depth.getD u 0 = R.length - sa.getD (r - 1) 0) ∨
      ∃ k, st.lb.getD u 0 < k ∧ k < r ∧ (lcpArray R sa).getD k 0 = st.depth.getD u 0)
  closed_spec : ClosedSpec R sa r st
  closed_inj : ClosedInj st

/-- Intermediate invariant right after `lcpTreePopAndInternal r h st`, just before pushing the
leaf for rank `r`. Factored out so the leaf-push step is proved once for both branches. -/
private structure MidInv (R sa : List ℕ) (r : ℕ) (st : LCPTreeState) : Prop where
  size_pos : 0 < st.depth.size
  size_le : st.depth.size ≤ 2 * r + 1
  size_parent : st.parent.size = st.depth.size
  size_lb : st.lb.size = st.depth.size
  size_rb : st.rb.size = st.depth.size
  size_rep : st.rep.size = st.depth.size
  size_leaf : st.leafOfRank.size = R.length
  root_depth : st.depth.getD 0 0 = 0
  root_parent : st.parent.getD 0 0 = 0
  root_lb : st.lb.getD 0 0 = 0
  chain : StackChain st.depth st.parent st.lb st.stack
  top_depth : st.depth.getD (st.stack.headD 0) 0 = (lcpArray R sa).getD r 0
  leaf_spec : LeafSpec R sa r st
  node_basic : NodeBasic R sa r st
  open_spec : ∀ u ∈ st.stack, u ≠ 0 →
    st.depth.getD (st.parent.getD u 0) 0 =
      (if st.lb.getD u 0 = 0 then 0 else (lcpArray R sa).getD (st.lb.getD u 0) 0) ∧
    (∀ k, st.lb.getD u 0 < k → k < r + 1 → st.depth.getD u 0 ≤ (lcpArray R sa).getD k 0) ∧
    (∃ k, st.lb.getD u 0 < k ∧ k < r + 1 ∧ (lcpArray R sa).getD k 0 = st.depth.getD u 0)
  closed_spec : ClosedSpec R sa (r + 1) st
  closed_inj : ClosedInj st

/-! ### Exact specification of `lcpTreePop`, `lcpTreePopAndInternal`, and `lcpTreePushLeaf` -/

private theorem lcpTreePop_spec (r h lastPop : ℕ) (st : LCPTreeState)
    (hsz_rb : st.rb.size = st.depth.size) (h0 : 0 < st.depth.size)
    (hr0 : st.depth.getD 0 0 = 0) (hc : StackChain st.depth st.parent st.lb st.stack) :
    let res := lcpTreePop r h lastPop st
    ∃ popped : List ℕ,
      st.stack = popped ++ res.1.stack ∧
      res.1.depth = st.depth ∧ res.1.parent = st.parent ∧ res.1.lb = st.lb ∧
      res.1.rep = st.rep ∧ res.1.leafOfRank = st.leafOfRank ∧
      res.1.rb.size = st.rb.size ∧
      StackChain st.depth st.parent st.lb res.1.stack ∧
      res.1.depth.getD (res.1.stack.headD 0) 0 ≤ h ∧
      (∀ u ∈ popped, h < st.depth.getD u 0 ∧ u ≠ 0 ∧ u < st.depth.size) ∧
      (∀ u, res.1.rb.getD u 0 = if u ∈ popped then r - 1 else st.rb.getD u 0) ∧
      (popped = [] → res.2 = lastPop) ∧
      (∀ (hpn : popped ≠ []),
        res.2 = popped.getLast hpn ∧ res.2 ∈ popped ∧
        st.parent.getD res.2 0 = res.1.stack.headD 0) := by
  generalize hstk : st.stack = stk
  induction stk generalizing st lastPop with
  | nil => rw [hstk] at hc; cases hc
  | cons u rest ih =>
    rw [lcpTreePop_of_cons hstk]
    by_cases hgt : h < st.depth.getD u 0
    · simp only [hgt, ↓reduceIte]
      have hu0 : u ≠ 0 := by intro heq; subst heq; omega
      have hrest_ne : rest ≠ [] := by intro hnil; rw [hstk, hnil] at hc; exact hu0 hc
      obtain ⟨p, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
      rw [hstk] at hc
      rcases hc with ⟨_, hu_lt, hpu, _, _, hc_rest⟩
      let st' : LCPTreeState :=
        { st with rb := st.rb.setIfInBounds u (r - 1), stack := p :: rest' }
      obtain ⟨popped', hsp', hd', hp', hlb', hrep', hleaf', hrb_sz', hc', htop', hpop', hrb',
        hnil', hne'⟩ := ih u st' (by simp [st', Array.size_setIfInBounds, hsz_rb])
          h0 hr0 hc_rest rfl
      refine ⟨u :: popped', by simpa [st'] using congrArg (u :: ·) hsp',
        hd', hp', hlb', hrep', hleaf',
        by simpa [st', Array.size_setIfInBounds] using hrb_sz',
        hc', htop', ?_, ?_, by simp, fun _ => ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hgt, hu0, hu_lt⟩
        · exact hpop' x hx'
      · intro x; rw [hrb' x]
        by_cases hxp : x ∈ popped'
        · simp [hxp]
        · simp only [List.mem_cons, hxp, or_false, ↓reduceIte]
          dsimp only [st']; rw [getD_setIfInBounds_eq (by omega)]
      · cases popped' with
        | nil =>
          have hres2 := hnil' rfl
          have hstk_eq : (lcpTreePop r h u st').1.stack = p :: rest' := by
            simpa [st'] using hsp'.symm
          refine ⟨hres2, hres2.symm ▸ List.mem_cons_self, ?_⟩
          rw [hres2, hstk_eq, List.headD_cons]; exact hpu
        | cons q qs =>
          obtain ⟨hlast, hmem, hpar⟩ := hne' (List.cons_ne_nil q qs)
          exact ⟨by simpa using hlast, List.mem_cons_of_mem u hmem, hpar⟩
    · simp only [hgt, ↓reduceIte]
      refine ⟨[], by simp [hstk], trivial, trivial, trivial, trivial, trivial, trivial,
        hc, by rw [hstk, List.headD_cons]; omega,
        by simp, by simp, fun _ => trivial, fun h => absurd rfl h⟩

private theorem midInv_of_popAndInternal {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {r : ℕ} (hr : r < R.length) {st : LCPTreeState} (hinv : LCPInv R sa r st) :
    MidInv R sa r (lcpTreePopAndInternal r ((lcpArray R sa).getD r 0) st) := by
  have hsa_len : sa.length = R.length := hsa.length_eq
  have hlcp_len : (lcpArray R sa).length = R.length := by rw [length_lcpArray, hsa_len]
  set h := (lcpArray R sa).getD r 0
  have hh_eq : h = (lcpArray R sa)[r]'(by omega) := list_getD_eq_getElem (by omega)
  obtain ⟨popped, hsp, hd1, hp1, hlb1, hrep1, hleaf1, hrb1_sz, hc1, htop1_le, hpop_prop,
    hrb1_eq, hpop_nil, hpop_ne⟩ :=
    lcpTreePop_spec r h 0 st hinv.size_rb hinv.size_pos hinv.root_depth hinv.chain
  set res1 := lcpTreePop r h 0 st
  set st1 := res1.1
  set lastPop := res1.2
  set top1 := st1.stack.headD 0
  have htop1_mem : top1 ∈ st1.stack := stackChain_headD_mem hc1
  have htop1_lt : top1 < st.depth.size := stackChain_mem_lt hinv.size_pos hc1 top1 htop1_mem
  have hnd_st : st.stack.Nodup := stackChain_nodup hinv.chain
  have hdisj_pop : ∀ u ∈ popped, u ∉ st1.stack := fun u hu hmem =>
    (List.nodup_append.mp (hsp ▸ hnd_st)).2.2 u hu u hmem rfl
  have hpop_in_st : ∀ u ∈ popped, u ∈ st.stack := fun u hu => hsp ▸ List.mem_append_left _ hu
  have hst1_in_st : ∀ u ∈ st1.stack, u ∈ st.stack := fun u hu => hsp ▸ List.mem_append_right _ hu
  have hst1_lt_V : ∀ u ∈ st1.stack, u < st.depth.size := stackChain_mem_lt hinv.size_pos hc1
  have hpop_r_pos : popped ≠ [] → 0 < r := by
    intro hne; rcases Nat.eq_zero_or_pos r with rfl | hr0
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil popped hne
      have ⟨_, hu0, hu_lt⟩ := hpop_prop u hu
      have := (hinv.node_basic u (by omega) hu_lt).2.2.2.1; omega
    · exact hr0
  have hpop_not_last_par : ∀ u ∈ popped, u ≠ lastPop → st.parent.getD u 0 ∈ popped := by
    intro u hu hne
    have hpn : popped ≠ [] := by intro hn; rw [hn] at hu; cases hu
    obtain ⟨hlast_eq, _, _⟩ := hpop_ne hpn
    exact stackChain_append_not_last_par (hsp ▸ hinv.chain) u hu hpn (hlast_eq ▸ hne)
  -- Shared `open_spec` proof for any `u ∈ st1.stack` (`u ≠ 0`)
  have hst1_open : ∀ u ∈ st1.stack, u ≠ 0 →
      st.depth.getD (st.parent.getD u 0) 0 =
        (if st.lb.getD u 0 = 0 then 0 else (lcpArray R sa).getD (st.lb.getD u 0) 0) ∧
      (∀ k, st.lb.getD u 0 < k → k < r + 1 → st.depth.getD u 0 ≤ (lcpArray R sa).getD k 0) ∧
      (∃ k, st.lb.getD u 0 < k ∧ k < r + 1 ∧ (lcpArray R sa).getD k 0 = st.depth.getD u 0) := by
    intro u hu hu0
    have hu_lt := hst1_lt_V u hu
    obtain ⟨hpar_lcp, hint_lcp, hdmax⟩ := hinv.open_spec u (hst1_in_st u hu) hu0
    have hu_le_h : st.depth.getD u 0 ≤ h := by
      have h1 := stackChain_depth_le_head hc1 u hu
      rw [hd1] at htop1_le
      exact le_trans h1 htop1_le
    refine ⟨hpar_lcp, fun k hk1 hk2 => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
      · exact hint_lcp k hk1 hlt
      · exact hu_le_h
    · rcases hdmax with ⟨hlb_r, hd_r⟩ | ⟨k, hk1, hk2, hkeq⟩
      · have hr0 : 0 < r := by
          have := (hinv.node_basic u (by omega) hu_lt).2.2.2.1; omega
        have hprev := getElem_lcpArray_le_prev_sufLen hsa hr0 hr
        have hsa_prev : sa.getD (r - 1) 0 = sa[r - 1]'(by omega) := list_getD_eq_getElem (by omega)
        have : h ≤ st.depth.getD u 0 := by rw [hd_r, hsa_prev, hh_eq]; exact hprev
        exact ⟨r, by omega, by omega, by omega⟩
      · exact ⟨k, hk1, by omega, hkeq⟩
  -- Shared `closed_inj` proof on `st1`
  have hst1_inj : ∀ u v, 0 < u → u < st.depth.size → u ∉ st1.stack →
      0 < v → v < st.depth.size → v ∉ st1.stack →
      st.lb.getD u 0 = st.lb.getD v 0 → st1.rb.getD u 0 = st1.rb.getD v 0 → u = v := by
    intro u v hu0 hu_lt hu_ns hv0 hv_lt hv_ns hlb_eq hrb_eq
    rw [hrb1_eq, hrb1_eq] at hrb_eq
    by_cases hup : u ∈ popped <;> by_cases hvp : v ∈ popped
    · exact stackChain_lb_inj hinv.chain u (hpop_in_st u hup) (by omega)
        v (hpop_in_st v hvp) (by omega) hlb_eq
    · simp only [hup, hvp, ↓reduceIte] at hrb_eq
      have hv_nst : v ∉ st.stack := by rw [hsp, List.mem_append]; push Not; exact ⟨hvp, hv_ns⟩
      have hlt := (hinv.closed_spec v hv0 hv_lt hv_nst).2.1; omega
    · simp only [hup, hvp, ↓reduceIte] at hrb_eq
      have hu_nst : u ∉ st.stack := by rw [hsp, List.mem_append]; push Not; exact ⟨hup, hu_ns⟩
      have hlt := (hinv.closed_spec u hu0 hu_lt hu_nst).2.1; omega
    · simp only [hup, hvp, ↓reduceIte] at hrb_eq
      have hu_nst : u ∉ st.stack := by rw [hsp, List.mem_append]; push Not; exact ⟨hup, hu_ns⟩
      have hv_nst : v ∉ st.stack := by rw [hsp, List.mem_append]; push Not; exact ⟨hvp, hv_ns⟩
      exact hinv.closed_inj u v hu0 hu_lt hu_nst hv0 hv_lt hv_nst hlb_eq hrb_eq
  rw [lcpTreePopAndInternal_eq]
  change MidInv R sa r (if st1.depth.getD top1 0 < h then _ else st1)
  by_cases hcreate : st1.depth.getD top1 0 < h
  · simp only [hcreate, ↓reduceIte]
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hp
      · rw [hh_eq, getElem_lcpArray_zero R sa (by omega)] at hcreate; omega
      · exact hp
    have hpop_ne_nil : popped ≠ [] := by
      intro hnil
      have hstk_eq : st1.stack = st.stack := by simpa [hnil] using hsp.symm
      obtain ⟨_, _, _, htop_d⟩ := hinv.top_spec hr0
      have hprev := getElem_lcpArray_le_prev_sufLen hsa hr0 hr
      have hsa_prev : sa.getD (r - 1) 0 = sa[r - 1]'(by omega) := list_getD_eq_getElem (by omega)
      rw [hd1, show top1 = st.stack.headD 0 by simp [top1, hstk_eq], htop_d, hsa_prev, hh_eq]
        at hcreate
      omega
    obtain ⟨hlast_eq, hlast_mem, hlast_par⟩ := hpop_ne hpop_ne_nil
    obtain ⟨hlast_gt, hlast_ne0, hlast_lt⟩ := hpop_prop lastPop hlast_mem
    obtain ⟨_, _, _, hlast_lb_lt, hlast_rep_eq, hlast_dle, _⟩ :=
      hinv.node_basic lastPop (by omega) hlast_lt
    obtain ⟨hlast_par_lcp, hlast_int_lcp, _⟩ :=
      hinv.open_spec lastPop (hpop_in_st lastPop hlast_mem) hlast_ne0
    set V := st.depth.size
    have hst1_sz : st1.depth.size = V := by rw [hd1]
    set st2 : LCPTreeState :=
      { depth := st1.depth.push h
        parent := (st1.parent.push top1).setIfInBounds lastPop st1.depth.size
        lb := st1.lb.push (st1.lb.getD lastPop 0)
        rb := st1.rb.push 0
        rep := st1.rep.push (st1.rep.getD lastPop 0)
        leafOfRank := st1.leafOfRank
        stack := st1.depth.size :: st1.stack }
    have hst2_sz : st2.depth.size = V + 1 := by simp [st2, hst1_sz]
    have hst2_d : ∀ u, st2.depth.getD u 0 = if u = V then h else st.depth.getD u 0 := by
      intro u; dsimp only [st2]; rw [getD_push_eq, hst1_sz, hd1]
    have hst2_p : ∀ u, st2.parent.getD u 0 =
        if u = lastPop then V else if u = V then top1 else st.parent.getD u 0 := by
      intro u; dsimp only [st2]
      rw [getD_setIfInBounds_eq (by simp [hp1, hinv.size_parent]; omega),
        getD_push_eq, hp1, hinv.size_parent, hst1_sz]
    have hst2_lb : ∀ u, st2.lb.getD u 0 =
        if u = V then st.lb.getD lastPop 0 else st.lb.getD u 0 := by
      intro u; dsimp only [st2]; rw [getD_push_eq, hlb1, hinv.size_lb]
    have hst2_rb : ∀ u, st2.rb.getD u 0 = if u = V then 0 else st1.rb.getD u 0 := by
      intro u; dsimp only [st2]; rw [getD_push_eq, hrb1_sz, hinv.size_rb]
    have hst2_rep : ∀ u, st2.rep.getD u 0 =
        if u = V then st.rep.getD lastPop 0 else st.rep.getD u 0 := by
      intro u; dsimp only [st2]; rw [getD_push_eq, hrep1, hinv.size_rep]
    have hst1_ne_last : ∀ u ∈ st1.stack, u ≠ lastPop :=
      fun u hu heq => hdisj_pop lastPop hlast_mem (heq ▸ hu)
    have htop1_lb_lt : top1 ≠ 0 → st.lb.getD top1 0 < st.lb.getD lastPop 0 := fun ht0 => by
      have hres := stackChain_append_lb_lt (hsp ▸ hinv.chain) hpop_ne_nil
        (stackChain_ne_nil hc1) ht0
      rwa [← hlast_eq] at hres
    have htop1_lcp : st.depth.getD top1 0 =
        if st.lb.getD lastPop 0 = 0 then 0 else (lcpArray R sa).getD (st.lb.getD lastPop 0) 0 := by
      rw [← hlast_par]; exact hlast_par_lcp
    have hst2_chain : StackChain st2.depth st2.parent st2.lb st2.stack := by
      have hc1_2 : StackChain st2.depth st2.parent st2.lb st1.stack :=
        stackChain_mono hc1 (by omega)
          (fun u hu => by
            rw [hst2_d]; simp only [show u ≠ V by have := hst1_lt_V u hu; omega, ↓reduceIte])
          (fun u hu => by
            rw [hst2_p]
            simp only [hst1_ne_last u hu, show u ≠ V by have := hst1_lt_V u hu; omega, ↓reduceIte])
          (fun u hu => by
            rw [hst2_lb]; simp only [show u ≠ V by have := hst1_lt_V u hu; omega, ↓reduceIte])
      cases hst1_eq : st1.stack with
      | nil => exact absurd hst1_eq (stackChain_ne_nil hc1)
      | cons t ts =>
        have ht_eq : t = top1 := by simp [top1, hst1_eq]
        subst ht_eq
        change StackChain st2.depth st2.parent st2.lb (st1.depth.size :: st1.stack)
        rw [hst1_sz, hst1_eq]
        refine ⟨by omega, by omega, ?_, ?_, ?_, hst1_eq ▸ hc1_2⟩
        · rw [hst2_p]; simp only [show V ≠ lastPop by omega, ↓reduceIte]
        · rw [hst2_d, hst2_d]; simp only [show top1 ≠ V by omega, ↓reduceIte]
          rw [hd1] at hcreate; exact hcreate
        · intro ht0; rw [hst2_lb, hst2_lb]; simp only [show top1 ≠ V by omega, ↓reduceIte]
          exact htop1_lb_lt ht0
    refine
      { size_pos := by omega
        size_le := by have := hinv.size_le; split_ifs at this <;> omega
        size_parent := by simp [st2, Array.size_setIfInBounds, hp1, hinv.size_parent, hst1_sz, V]
        size_lb := by simp [st2, hlb1, hinv.size_lb, hst1_sz, V]
        size_rb := by simp [st2, hrb1_sz, hinv.size_rb, hst1_sz, V]
        size_rep := by simp [st2, hrep1, hinv.size_rep, hst1_sz, V]
        size_leaf := by simp [st2, hleaf1, hinv.size_leaf]
        root_depth := by
          rw [hst2_d]; simp only [show (0 : ℕ) ≠ V by omega, ↓reduceIte]; exact hinv.root_depth
        root_parent := by
          rw [hst2_p]; simp only [hlast_ne0.symm, show (0 : ℕ) ≠ V by omega, ↓reduceIte]
          exact hinv.root_parent
        root_lb := by
          rw [hst2_lb]; simp only [show (0 : ℕ) ≠ V by omega, ↓reduceIte]; exact hinv.root_lb
        chain := hst2_chain
        top_depth := by
          change st2.depth.getD ((st1.depth.size :: st1.stack).headD 0) 0 = h
          rw [List.headD_cons, hst1_sz, hst2_d]; simp only [↓reduceIte]
        leaf_spec := fun j hj => by
          dsimp only
          obtain ⟨hl0, hl_lt, hl_lb, hl_rep, hl_d⟩ := hinv.leaf_spec j hj
          have hlj : st2.leafOfRank.getD j 0 = st.leafOfRank.getD j 0 := by simp [st2, hleaf1]
          rw [hlj, hst2_sz, hst2_lb, hst2_rep, hst2_d]
          simp only [show st.leafOfRank.getD j 0 ≠ V by omega, ↓reduceIte]
          exact ⟨hl0, by omega, hl_lb, hl_rep, hl_d⟩
        node_basic := fun u hu0 hu_lt => by
          rw [hst2_sz] at hu_lt
          by_cases huV : u = V
          · subst huV
            rw [hst2_d, hst2_p, hst2_d, hst2_lb, hst2_rep, hst2_lb]
            simp only [show V ≠ lastPop by omega, ↓reduceIte, show top1 ≠ V by omega, hst2_sz]
            rw [hd1] at hcreate
            have htop1_lb_le : st.lb.getD top1 0 ≤ st.lb.getD lastPop 0 := by
              by_cases ht0 : top1 = 0
              · rw [ht0, hinv.root_lb]; exact Nat.zero_le _
              · exact le_of_lt (htop1_lb_lt ht0)
            exact ⟨by omega, by omega, hcreate, hlast_lb_lt, hlast_rep_eq, by omega, htop1_lb_le⟩
          · obtain ⟨hd0, hpar_lt, hpar_dlt, hlb_lt, hrep_eq, hdle, hpar_lb⟩ :=
              hinv.node_basic u hu0 (by omega)
            rw [hst2_d, hst2_p, hst2_lb, hst2_rep]
            simp only [huV, ↓reduceIte, hst2_sz]
            by_cases hul : u = lastPop
            · subst hul; simp only [↓reduceIte, hst2_d, hst2_lb]
              exact ⟨hd0, by omega, hlast_gt, hlb_lt, hrep_eq, hdle, le_refl _⟩
            · simp only [hul, ↓reduceIte, hst2_d, hst2_lb,
                show st.parent.getD u 0 ≠ V by omega]
              exact ⟨hd0, by omega, hpar_dlt, hlb_lt, hrep_eq, hdle, hpar_lb⟩
        open_spec := fun u hu hu0 => by
          have hu' : u = V ∨ u ∈ st1.stack := by simpa [st2, hst1_sz] using hu
          rcases hu' with rfl | hu_st1
          · rw [hst2_p, hst2_d, hst2_lb, hst2_d]
            simp only [show V ≠ lastPop by omega, ↓reduceIte, show top1 ≠ V by omega]
            refine ⟨htop1_lcp, fun k hk1 hk2 => ?_, ⟨r, hlast_lb_lt, by omega, rfl⟩⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
            · exact le_trans (le_of_lt hlast_gt) (hlast_int_lcp k hk1 hlt)
            · exact le_refl _
          · have hu_lt := hst1_lt_V u hu_st1
            have hpar_lt := (hinv.node_basic u (by omega) hu_lt).2.1
            rw [hst2_p, hst2_d, hst2_lb, hst2_d]
            simp only [hst1_ne_last u hu_st1, show u ≠ V by omega, ↓reduceIte,
              show st.parent.getD u 0 ≠ V by omega]
            exact hst1_open u hu_st1 hu0
        closed_spec := fun u hu0 hu_lt hu_ns => by
          rw [hst2_sz] at hu_lt
          have hu_neV : u ≠ V := fun heq => hu_ns (by simp [st2, hst1_sz, heq])
          have hu_nst1 : u ∉ st1.stack := fun hm => hu_ns (by simp [st2, hst1_sz, hm])
          have hu_old : u < V := by omega
          by_cases hup : u ∈ popped
          · obtain ⟨_, hpar_lt, _, hlb_lt, _, _, _⟩ := hinv.node_basic u hu0 hu_old
            obtain ⟨hpar_lcp, hint_lcp, hdmax⟩ := hinv.open_spec u (hpop_in_st u hup) (by omega)
            rw [hst2_lb, hst2_rb, hrb1_eq, hst2_d, hst2_p]
            simp only [hu_neV, hup, ↓reduceIte]
            have hr_eq : r - 1 + 1 = r := by omega
            refine ⟨by omega, by omega, fun k hk1 hk2 => hint_lcp k hk1 (by omega), ?_, ?_, ?_⟩
            · by_cases hul : u = lastPop
              · subst hul; simp only [↓reduceIte, hst2_d, hr_eq]
                rw [hd1] at hcreate; rw [← htop1_lcp]; change h = max _ h; omega
              · simp only [hul, ↓reduceIte, hst2_d, show st.parent.getD u 0 ≠ V by omega, hr_eq]
                have hpar_gt := (hpop_prop _ (hpop_not_last_par u hup hul)).1
                rw [hpar_lcp] at hpar_gt ⊢; change _ = max _ h; omega
            · intro hpar_ns
              by_cases hul : u = lastPop
              · subst hul; simp only [↓reduceIte] at hpar_ns
                exact absurd (by simp [st2, hst1_sz] : V ∈ st2.stack) hpar_ns
              · simp only [hul, ↓reduceIte]
                rw [hst2_rb, hrb1_eq]
                simp only [show st.parent.getD u 0 ≠ V by omega, hpop_not_last_par u hup hul,
                  ↓reduceIte, le_refl]
            · rcases hdmax with ⟨hlb_r, hd_r⟩ | ⟨k, hk1, hk2, hkeq⟩
              · exact Or.inl ⟨hlb_r, by rw [hlb_r]; exact hd_r⟩
              · exact Or.inr ⟨k, hk1, by omega, hkeq⟩
          · have hu_nst : u ∉ st.stack := by
              rw [hsp, List.mem_append]; push Not; exact ⟨hup, hu_nst1⟩
            have hu_ne_last : u ≠ lastPop := fun heq => hup (heq ▸ hlast_mem)
            obtain ⟨hlb_rb, hrb_lt, hint_lcp, hpar_max, hpar_rb, hdmax⟩ :=
              hinv.closed_spec u hu0 hu_old hu_nst
            have hpar_lt := (hinv.node_basic u hu0 hu_old).2.1
            rw [hst2_lb, hst2_rb, hrb1_eq, hst2_d, hst2_p]
            simp only [hu_neV, hup, hu_ne_last, ↓reduceIte, hst2_d,
              show st.parent.getD u 0 ≠ V by omega]
            refine ⟨hlb_rb, by omega, hint_lcp, hpar_max, fun hpar_ns => ?_, hdmax⟩
            rw [hst2_rb, hrb1_eq]; simp only [show st.parent.getD u 0 ≠ V by omega, ↓reduceIte]
            by_cases hpp : st.parent.getD u 0 ∈ popped
            · simp only [hpp, ↓reduceIte]; omega
            · simp only [hpp, ↓reduceIte]
              have hpar_nst : st.parent.getD u 0 ∉ st.stack := by
                rw [hsp, List.mem_append]; push Not
                exact ⟨hpp, fun hm => hpar_ns (List.mem_cons_of_mem _ hm)⟩
              exact hpar_rb hpar_nst
        closed_inj := fun u v hu0 hu_lt hu_ns hv0 hv_lt hv_ns hlb_eq hrb_eq => by
          rw [hst2_sz] at hu_lt hv_lt
          have hu_neV : u ≠ V := fun h => hu_ns (by simp [st2, hst1_sz, h])
          have hv_neV : v ≠ V := fun h => hv_ns (by simp [st2, hst1_sz, h])
          have hu_nst1 : u ∉ st1.stack := fun hm => hu_ns (by simp [st2, hst1_sz, hm])
          have hv_nst1 : v ∉ st1.stack := fun hm => hv_ns (by simp [st2, hst1_sz, hm])
          rw [hst2_lb, hst2_lb] at hlb_eq; simp only [hu_neV, hv_neV, ↓reduceIte] at hlb_eq
          rw [hst2_rb, hst2_rb] at hrb_eq; simp only [hu_neV, hv_neV, ↓reduceIte] at hrb_eq
          exact hst1_inj u v hu0 (by omega) hu_nst1 hv0 (by omega) hv_nst1 hlb_eq hrb_eq }
  · simp only [hcreate, ↓reduceIte]
    have htop1_eq_h : st.depth.getD top1 0 = h := by rw [hd1] at hcreate htop1_le; omega
    refine
      { size_pos := by rw [hd1]; exact hinv.size_pos
        size_le := by rw [hd1]; have := hinv.size_le; split_ifs at this <;> omega
        size_parent := by rw [hp1, hd1]; exact hinv.size_parent
        size_lb := by rw [hlb1, hd1]; exact hinv.size_lb
        size_rb := by rw [hrb1_sz, hd1]; exact hinv.size_rb
        size_rep := by rw [hrep1, hd1]; exact hinv.size_rep
        size_leaf := by rw [hleaf1]; exact hinv.size_leaf
        root_depth := by rw [hd1]; exact hinv.root_depth
        root_parent := by rw [hp1]; exact hinv.root_parent
        root_lb := by rw [hlb1]; exact hinv.root_lb
        chain := by rw [hd1, hp1, hlb1]; exact hc1
        top_depth := by rw [hd1]; exact htop1_eq_h
        leaf_spec := fun j hj => by
          dsimp only; rw [hleaf1, hd1, hlb1, hrep1]; exact hinv.leaf_spec j hj
        node_basic := fun u hu0 hu_lt => by
          rw [hd1] at hu_lt; rw [hd1, hp1, hlb1, hrep1]; exact hinv.node_basic u hu0 hu_lt
        open_spec := fun u hu hu0 => by
          rw [hd1, hp1, hlb1]; exact hst1_open u hu hu0
        closed_spec := fun u hu0 hu_lt hu_ns => by
          rw [hd1] at hu_lt; rw [hlb1, hd1, hp1, hrb1_eq]
          by_cases hup : u ∈ popped
          · have hr0 : 0 < r := hpop_r_pos (by intro hn; rw [hn] at hup; cases hup)
            obtain ⟨_, _, _, hlb_lt, _, _, _⟩ := hinv.node_basic u hu0 hu_lt
            obtain ⟨hpar_lcp, hint_lcp, hdmax⟩ := hinv.open_spec u (hpop_in_st u hup) (by omega)
            simp only [hup, ↓reduceIte]
            have hr_eq : r - 1 + 1 = r := by omega
            refine ⟨by omega, by omega, fun k hk1 hk2 => hint_lcp k hk1 (by omega), ?_, ?_, ?_⟩
            · rw [hr_eq]
              by_cases hul : u = lastPop
              · subst hul
                have hlast_par' : st.parent.getD lastPop 0 = top1 :=
                  (hpop_ne (by intro hn; rw [hn] at hup; cases hup)).2.2
                have heq : (if st.lb.getD lastPop 0 = 0 then 0
                    else (lcpArray R sa).getD (st.lb.getD lastPop 0) 0) = h := by
                  rw [← hpar_lcp, hlast_par', htop1_eq_h]
                rw [hpar_lcp, heq]; change h = max h h; omega
              · have hpar_gt := (hpop_prop _ (hpop_not_last_par u hup hul)).1
                rw [hpar_lcp] at hpar_gt ⊢; change _ = max _ h; omega
            · intro hpar_ns
              by_cases hul : u = lastPop
              · subst hul
                have hlast_par' : st.parent.getD lastPop 0 = top1 :=
                  (hpop_ne (by intro hn; rw [hn] at hup; cases hup)).2.2
                rw [hlast_par'] at hpar_ns; exact absurd htop1_mem hpar_ns
              · rw [hrb1_eq]
                simp only [hpop_not_last_par u hup hul, ↓reduceIte, le_refl]
            · rcases hdmax with ⟨hlb_r, hd_r⟩ | ⟨k, hk1, hk2, hkeq⟩
              · exact Or.inl ⟨hlb_r, by rw [hlb_r]; exact hd_r⟩
              · exact Or.inr ⟨k, hk1, by omega, hkeq⟩
          · have hu_nst : u ∉ st.stack := by rw [hsp, List.mem_append]; push Not; exact ⟨hup, hu_ns⟩
            obtain ⟨hlb_rb, hrb_lt, hint_lcp, hpar_max, hpar_rb, hdmax⟩ :=
              hinv.closed_spec u hu0 hu_lt hu_nst
            simp only [hup, ↓reduceIte]
            refine ⟨hlb_rb, by omega, hint_lcp, hpar_max, fun hpar_ns => ?_, hdmax⟩
            rw [hrb1_eq]
            by_cases hpp : st.parent.getD u 0 ∈ popped
            · simp only [hpp, ↓reduceIte]; omega
            · simp only [hpp, ↓reduceIte]
              have hpar_nst : st.parent.getD u 0 ∉ st.stack := by
                rw [hsp, List.mem_append]; push Not; exact ⟨hpp, hpar_ns⟩
              exact hpar_rb hpar_nst
        closed_inj := fun u v hu0 hu_lt hu_ns hv0 hv_lt hv_ns hlb_eq hrb_eq => by
          rw [hd1] at hu_lt hv_lt; rw [hlb1] at hlb_eq
          exact hst1_inj u v hu0 hu_lt hu_ns hv0 hv_lt hv_ns hlb_eq hrb_eq }

private theorem lcpInv_of_pushLeaf {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {r : ℕ} (hr : r < R.length) {st2 : LCPTreeState} (hmid : MidInv R sa r st2) :
    LCPInv R sa (r + 1) (lcpTreePushLeaf R.length r (sa.getD r 0) st2) := by
  have hsa_len : sa.length = R.length := hsa.length_eq
  have hlcp_len : (lcpArray R sa).length = R.length := by rw [length_lcpArray, hsa_len]
  set pos := sa.getD r 0
  set sufLen := R.length - pos
  set h := (lcpArray R sa).getD r 0
  set top2 := st2.stack.headD 0
  set V := st2.depth.size
  have hpos_eq : pos = sa[r]'(by omega) := list_getD_eq_getElem (by omega)
  have hpos_lt : pos < R.length := hpos_eq ▸ hsa.getElem_lt (by omega)
  have hsuf_pos : 0 < sufLen := by omega
  have hh_eq : h = (lcpArray R sa)[r]'(by omega) := list_getD_eq_getElem (by omega)
  have hh_lt_suf : h < sufLen := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [hh_eq, getElem_lcpArray_zero R sa (by omega)]; exact hsuf_pos
    · rw [hh_eq, show sufLen = R.length - sa[r]'(by omega) by simp only [sufLen, hpos_eq]]
      exact getElem_lcpArray_lt_sufLen hsa hr0 hr
  have htop2_mem : top2 ∈ st2.stack := stackChain_headD_mem hmid.chain
  have htop2_lt : top2 < V := stackChain_mem_lt hmid.size_pos hmid.chain top2 htop2_mem
  have hst2_lt_V : ∀ u ∈ st2.stack, u < V := stackChain_mem_lt hmid.size_pos hmid.chain
  set sf := lcpTreePushLeaf R.length r pos st2
  have hsf_sz : sf.depth.size = V + 1 := by simp [sf, lcpTreePushLeaf_depth, V]
  have hsf_d : ∀ u, sf.depth.getD u 0 = if u = V then sufLen else st2.depth.getD u 0 := by
    intro u; simp only [sf, lcpTreePushLeaf_depth, getD_push_eq, V, sufLen]
  have hsf_p : ∀ u, sf.parent.getD u 0 = if u = V then top2 else st2.parent.getD u 0 := by
    intro u; simp only [sf, lcpTreePushLeaf_parent, getD_push_eq, hmid.size_parent, V, top2]
  have hsf_lb : ∀ u, sf.lb.getD u 0 = if u = V then r else st2.lb.getD u 0 := by
    intro u; simp only [sf, lcpTreePushLeaf_lb, getD_push_eq, hmid.size_lb, V]
  have hsf_rb : ∀ u, sf.rb.getD u 0 = if u = V then 0 else st2.rb.getD u 0 := by
    intro u; simp only [sf, lcpTreePushLeaf_rb, getD_push_eq, hmid.size_rb, V]
  have hsf_rep : ∀ u, sf.rep.getD u 0 = if u = V then pos else st2.rep.getD u 0 := by
    intro u; simp only [sf, lcpTreePushLeaf_rep, getD_push_eq, hmid.size_rep, V]
  have hsf_leaf : ∀ j, sf.leafOfRank.getD j 0 = if j = r then V else st2.leafOfRank.getD j 0 := by
    intro j
    simp only [sf, lcpTreePushLeaf_leafOfRank,
      getD_setIfInBounds_eq (by rw [hmid.size_leaf]; exact hr), V]
  have hsf_stk : sf.stack = V :: st2.stack := rfl
  have hsf_chain : StackChain sf.depth sf.parent sf.lb sf.stack := by
    rw [hsf_stk]
    have hc_sf : StackChain sf.depth sf.parent sf.lb st2.stack :=
      stackChain_mono hmid.chain (by omega)
        (fun u hu => by rw [hsf_d]; simp [show u ≠ V by have := hst2_lt_V u hu; omega])
        (fun u hu => by rw [hsf_p]; simp [show u ≠ V by have := hst2_lt_V u hu; omega])
        (fun u hu => by rw [hsf_lb]; simp [show u ≠ V by have := hst2_lt_V u hu; omega])
    cases hst2_eq : st2.stack with
    | nil => exact absurd hst2_eq (stackChain_ne_nil hmid.chain)
    | cons t ts =>
      have ht_eq : t = top2 := by simp [top2, hst2_eq]
      subst ht_eq
      refine ⟨by have := hmid.size_pos; omega, by omega, ?_, ?_, ?_, hst2_eq ▸ hc_sf⟩
      · rw [hsf_p]; simp only [↓reduceIte]
      · rw [hsf_d, hsf_d]; simp only [show top2 ≠ V by omega, ↓reduceIte]
        have ht : st2.depth.getD top2 0 = h := hmid.top_depth
        rw [ht]; exact hh_lt_suf
      · intro ht0; rw [hsf_lb, hsf_lb]; simp only [show top2 ≠ V by omega, ↓reduceIte]
        exact (hmid.node_basic top2 (by omega) htop2_lt).2.2.2.1
  refine
    { size_pos := by omega
      size_le := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hsf_sz]
        have := hmid.size_le; omega
      size_parent := by simp [sf, lcpTreePushLeaf_parent, lcpTreePushLeaf_depth, hmid.size_parent]
      size_lb := by simp [sf, lcpTreePushLeaf_lb, lcpTreePushLeaf_depth, hmid.size_lb]
      size_rb := by simp [sf, lcpTreePushLeaf_rb, lcpTreePushLeaf_depth, hmid.size_rb]
      size_rep := by simp [sf, lcpTreePushLeaf_rep, lcpTreePushLeaf_depth, hmid.size_rep]
      size_leaf := by
        simp [sf, lcpTreePushLeaf_leafOfRank, Array.size_setIfInBounds, hmid.size_leaf]
      root_depth := by
        rw [hsf_d]; simp only [show (0 : ℕ) ≠ V by have := hmid.size_pos; omega, ↓reduceIte]
        exact hmid.root_depth
      root_parent := by
        rw [hsf_p]; simp only [show (0 : ℕ) ≠ V by have := hmid.size_pos; omega, ↓reduceIte]
        exact hmid.root_parent
      root_lb := by
        rw [hsf_lb]; simp only [show (0 : ℕ) ≠ V by have := hmid.size_pos; omega, ↓reduceIte]
        exact hmid.root_lb
      chain := hsf_chain
      top_spec := fun _ => by
        dsimp only; rw [hsf_stk, List.headD_cons, hsf_leaf, hsf_lb, hsf_d]
        simp only [show r + 1 - 1 = r by omega, ↓reduceIte, sufLen, pos]
        exact ⟨by have := hmid.size_pos; omega, trivial, trivial, trivial⟩
      leaf_spec := fun j hj => by
        dsimp only; rw [hsf_leaf]
        by_cases hjr : j = r
        · subst hjr; simp only [↓reduceIte, hsf_lb, hsf_rep, hsf_d, hsf_sz, sufLen, pos]
          exact ⟨hmid.size_pos, by omega, trivial, trivial, trivial⟩
        · simp only [hjr, ↓reduceIte]
          obtain ⟨hl0, hl_lt, hl_lb, hl_rep, hl_d⟩ := hmid.leaf_spec j (by omega)
          rw [hsf_lb, hsf_rep, hsf_d]
          simp only [show st2.leafOfRank.getD j 0 ≠ V by omega, ↓reduceIte, hsf_sz]
          exact ⟨hl0, by omega, hl_lb, hl_rep, hl_d⟩
      node_basic := fun u hu0 hu_lt => by
        rw [hsf_sz] at hu_lt
        by_cases huV : u = V
        · subst huV; rw [hsf_d, hsf_p, hsf_d, hsf_lb, hsf_rep, hsf_lb]
          simp only [↓reduceIte, show top2 ≠ V by omega, hsf_sz]
          have ht : st2.depth.getD top2 0 = h := hmid.top_depth
          have htop2_lb : st2.lb.getD top2 0 ≤ r := by
            by_cases ht0 : top2 = 0
            · rw [ht0, hmid.root_lb]; exact Nat.zero_le _
            · exact le_of_lt (hmid.node_basic top2 (by omega) htop2_lt).2.2.2.1
          exact ⟨hsuf_pos, by omega, ht ▸ hh_lt_suf, by omega, rfl, le_refl _, htop2_lb⟩
        · obtain ⟨hd0, hpar_lt, hpar_dlt, hlb_lt, hrep_eq, hdle, hpar_lb⟩ :=
            hmid.node_basic u hu0 (by omega)
          rw [hsf_d, hsf_p, hsf_d, hsf_lb, hsf_rep, hsf_lb]
          simp only [huV, show st2.parent.getD u 0 ≠ V by omega, ↓reduceIte, hsf_sz]
          exact ⟨hd0, by omega, hpar_dlt, by omega, hrep_eq, hdle, hpar_lb⟩
      open_spec := fun u hu hu0 => by
        rw [hsf_stk] at hu
        rcases List.mem_cons.mp hu with rfl | hu_st2
        · rw [hsf_p, hsf_d, hsf_lb, hsf_d]
          simp only [↓reduceIte, show top2 ≠ V by omega, show r + 1 - 1 = r by omega, sufLen, pos]
          have ht : st2.depth.getD top2 0 = (lcpArray R sa).getD r 0 := hmid.top_depth
          refine ⟨?_, fun k hk1 hk2 => by omega, Or.inl ⟨trivial, trivial⟩⟩
          rw [ht]
          rcases Nat.eq_zero_or_pos r with rfl | hr0
          · rw [list_getD_eq_getElem (by omega), getElem_lcpArray_zero R sa (by omega)]; rfl
          · simp only [show r ≠ 0 by omega, ↓reduceIte]
        · have hu_lt := hst2_lt_V u hu_st2
          have hpar_lt := (hmid.node_basic u (by omega) hu_lt).2.1
          obtain ⟨hpar_lcp, hint_lcp, hdmax⟩ := hmid.open_spec u hu_st2 hu0
          rw [hsf_p, hsf_d, hsf_lb, hsf_d]
          simp only [show u ≠ V by omega, show st2.parent.getD u 0 ≠ V by omega, ↓reduceIte]
          exact ⟨hpar_lcp, hint_lcp, Or.inr hdmax⟩
      closed_spec := fun u hu0 hu_lt hu_ns => by
        rw [hsf_sz] at hu_lt; rw [hsf_stk] at hu_ns
        have hu_neV : u ≠ V := fun heq => hu_ns (heq ▸ List.mem_cons_self)
        have hu_nst2 : u ∉ st2.stack := fun hm => hu_ns (List.mem_cons_of_mem _ hm)
        obtain ⟨hlb_rb, hrb_lt, hint_lcp, hpar_max, hpar_rb, hdmax⟩ :=
          hmid.closed_spec u hu0 (by omega) hu_nst2
        have hpar_lt := (hmid.node_basic u hu0 (by omega)).2.1
        rw [hsf_lb, hsf_rb, hsf_d, hsf_p]
        simp only [hu_neV, ↓reduceIte, hsf_d, show st2.parent.getD u 0 ≠ V by omega]
        refine ⟨hlb_rb, hrb_lt, hint_lcp, hpar_max, fun hpar_ns => ?_, hdmax⟩
        rw [hsf_rb]; simp only [show st2.parent.getD u 0 ≠ V by omega, ↓reduceIte]
        exact hpar_rb (fun hm => hpar_ns (by rw [hsf_stk]; exact List.mem_cons_of_mem _ hm))
      closed_inj := fun u v hu0 hu_lt hu_ns hv0 hv_lt hv_ns hlb_eq hrb_eq => by
        rw [hsf_sz] at hu_lt hv_lt; rw [hsf_stk] at hu_ns hv_ns
        have hu_neV : u ≠ V := fun h => hu_ns (h ▸ List.mem_cons_self)
        have hv_neV : v ≠ V := fun h => hv_ns (h ▸ List.mem_cons_self)
        have hu_nst2 : u ∉ st2.stack := fun hm => hu_ns (List.mem_cons_of_mem _ hm)
        have hv_nst2 : v ∉ st2.stack := fun hm => hv_ns (List.mem_cons_of_mem _ hm)
        rw [hsf_lb, hsf_lb] at hlb_eq; simp only [hu_neV, hv_neV, ↓reduceIte] at hlb_eq
        rw [hsf_rb, hsf_rb] at hrb_eq; simp only [hu_neV, hv_neV, ↓reduceIte] at hrb_eq
        exact hmid.closed_inj u v hu0 (by omega) hu_nst2 hv0 (by omega) hv_nst2 hlb_eq hrb_eq }

private theorem lcpInv_init {R sa : List ℕ} : LCPInv R sa 0 (lcpTreeInit R.length) := by
  refine ⟨by simp [lcpTreeInit_depth], by simp [lcpTreeInit_depth],
    by simp [lcpTreeInit_parent, lcpTreeInit_depth],
    by simp [lcpTreeInit_lb, lcpTreeInit_depth],
    by simp [lcpTreeInit_rb, lcpTreeInit_depth],
    by simp [lcpTreeInit_rep, lcpTreeInit_depth],
    by simp [lcpTreeInit_leafOfRank],
    by simp [lcpTreeInit_depth], by simp [lcpTreeInit_parent], by simp [lcpTreeInit_lb],
    by simp [lcpTreeInit_stack, StackChain], fun _ => by omega, fun _ _ => by omega,
    fun _ _ h => by simp [lcpTreeInit_depth] at h; omega,
    fun _ hu hu0 => by
      simp only [lcpTreeInit_stack, List.mem_singleton] at hu; exact absurd hu hu0,
    fun _ _ h => by simp [lcpTreeInit_depth] at h; omega,
    fun _ _ _ h => by simp [lcpTreeInit_depth] at h; omega⟩

private theorem lcpInv_prefix {R sa : List ℕ} (hsa : IsSuffixArray R sa) :
    ∀ r ≤ R.length, LCPInv R sa r (lcpTreePrefix R.length sa (lcpArray R sa) r)
  | 0, _ => lcpInv_init
  | r + 1, hr => lcpInv_of_pushLeaf hsa (by omega)
      (midInv_of_popAndInternal hsa (by omega) (lcpInv_prefix hsa r (by omega)))

private theorem lcpTreeFlush_spec (n : ℕ) (st : LCPTreeState)
    (hsz_rb : st.rb.size = st.depth.size) (hmem_lt : ∀ u ∈ st.stack, u < st.depth.size) :
    let sf := lcpTreeFlush n st
    sf.depth = st.depth ∧ sf.parent = st.parent ∧ sf.lb = st.lb ∧
    sf.rep = st.rep ∧ sf.leafOfRank = st.leafOfRank ∧
    sf.rb.size = st.rb.size ∧ sf.stack = [] ∧
    ∀ u, sf.rb.getD u 0 = if u ∈ st.stack then n - 1 else st.rb.getD u 0 := by
  generalize hstk : st.stack = stk
  induction stk generalizing st with
  | nil =>
    rw [lcpTreeFlush_of_nil hstk]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hstk, fun _ => by simp⟩
  | cons a rest ih =>
    rw [lcpTreeFlush_of_cons hstk]
    let st' : LCPTreeState := { st with rb := st.rb.setIfInBounds a (n - 1), stack := rest }
    have ha_lt : a < st.depth.size := hmem_lt a (hstk ▸ List.mem_cons_self)
    obtain ⟨hd, hp, hlb, hrep, hleaf, hrb_sz, hstk', hrb⟩ := ih st'
      (by simp [st', Array.size_setIfInBounds, hsz_rb])
      (fun u hu => hmem_lt u (hstk ▸ List.mem_cons_of_mem a hu)) rfl
    refine ⟨hd, hp, hlb, hrep, hleaf,
      by simpa [st', Array.size_setIfInBounds] using hrb_sz, hstk', fun u => ?_⟩
    rw [hrb u]
    by_cases hu : u ∈ rest
    · simp [hu]
    · simp only [List.mem_cons, hu, or_false, ↓reduceIte]
      dsimp only [st']; rw [getD_setIfInBounds_eq (by omega)]

/-! ### Single-step node stability, stack persistence, and interval completeness -/

/-- Single-step node behavior under `lcpTreeStep`: `depth`, `lb`, and `rep` are immutable for
existing nodes, an open node survives iff `depth[v] ≤ h`, gets popped with `rb = r - 1` iff
`h < depth[v]`, and a closed node remains closed with unchanged `rb`. -/
private theorem lcpTreeStep_node_behavior {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {r v : ℕ} (hr : r < R.length)
    (hv_lt : v < (lcpTreePrefix R.length sa (lcpArray R sa) r).depth.size) :
    let st := lcpTreePrefix R.length sa (lcpArray R sa) r
    let st' := lcpTreePrefix R.length sa (lcpArray R sa) (r + 1)
    let h := (lcpArray R sa).getD r 0
    v < st'.depth.size ∧
    st'.depth.getD v 0 = st.depth.getD v 0 ∧
    st'.lb.getD v 0 = st.lb.getD v 0 ∧
    st'.rep.getD v 0 = st.rep.getD v 0 ∧
    (v ∈ st.stack → st.depth.getD v 0 ≤ h → v ∈ st'.stack) ∧
    (v ∈ st.stack → h < st.depth.getD v 0 → v ∉ st'.stack ∧ st'.rb.getD v 0 = r - 1) ∧
    (v ∉ st.stack → v ∉ st'.stack ∧ st'.rb.getD v 0 = st.rb.getD v 0) := by
  have hinv := lcpInv_prefix hsa r (by omega)
  set st := lcpTreePrefix R.length sa (lcpArray R sa) r
  set h := (lcpArray R sa).getD r 0
  obtain ⟨popped, hsp, hd1, _, hlb1, hrep1, _, hrb1_sz, hc1, htop1_le, hpop_prop,
    hrb1_eq, _, _⟩ :=
    lcpTreePop_spec r h 0 st hinv.size_rb hinv.size_pos hinv.root_depth hinv.chain
  set st1 := (lcpTreePop r h 0 st).1
  have hnd : st.stack.Nodup := stackChain_nodup hinv.chain
  have hsz1 : st1.depth.size = st.depth.size := hd1 ▸ rfl
  have hstep :
      let st2 := lcpTreePopAndInternal r h st
      v < st2.depth.size ∧
      st2.depth.getD v 0 = st.depth.getD v 0 ∧
      st2.lb.getD v 0 = st.lb.getD v 0 ∧
      st2.rep.getD v 0 = st.rep.getD v 0 ∧
      (st2.rb.size = st2.depth.size) ∧
      (st2.lb.size = st2.depth.size) ∧
      (st2.rep.size = st2.depth.size) ∧
      (v ∈ st2.stack ↔ v ∈ st1.stack) ∧
      st2.rb.getD v 0 = if v ∈ popped then r - 1 else st.rb.getD v 0 := by
    rw [lcpTreePopAndInternal_eq]
    change (let st2 : LCPTreeState := if st1.depth.getD (st1.stack.headD 0) 0 < h then _ else st1
      v < st2.depth.size ∧ st2.depth.getD v 0 = st.depth.getD v 0 ∧
      st2.lb.getD v 0 = st.lb.getD v 0 ∧ st2.rep.getD v 0 = st.rep.getD v 0 ∧
      st2.rb.size = st2.depth.size ∧ st2.lb.size = st2.depth.size ∧
      st2.rep.size = st2.depth.size ∧ (v ∈ st2.stack ↔ v ∈ st1.stack) ∧
      st2.rb.getD v 0 = if v ∈ popped then r - 1 else st.rb.getD v 0)
    by_cases hcr : st1.depth.getD (st1.stack.headD 0) 0 < h
    · simp only [hcr, ↓reduceIte]
      dsimp only [st1] at hsz1 hd1 hlb1 hrep1 hrb1_sz hrb1_eq
      refine ⟨by rw [Array.size_push, hsz1]; omega, ?_, ?_, ?_,
        by rw [Array.size_push, Array.size_push, hrb1_sz, hinv.size_rb, hsz1],
        by rw [Array.size_push, Array.size_push, hlb1, hinv.size_lb, hsz1],
        by rw [Array.size_push, Array.size_push, hrep1, hinv.size_rep, hsz1],
        by simp only [List.mem_cons, hsz1, show v ≠ st.depth.size by omega, false_or]; rfl, ?_⟩
      · rw [getD_push_eq, hsz1, hd1]; simp only [show v ≠ st.depth.size by omega, ↓reduceIte]
      · rw [getD_push_eq, hlb1, hinv.size_lb]
        simp only [show v ≠ st.depth.size by omega, ↓reduceIte]
      · rw [getD_push_eq, hrep1, hinv.size_rep]
        simp only [show v ≠ st.depth.size by omega, ↓reduceIte]
      · rw [getD_push_eq, hrb1_sz, hinv.size_rb]
        simp only [show v ≠ st.depth.size by omega, ↓reduceIte]; exact hrb1_eq v
    · simp only [hcr, ↓reduceIte]
      exact ⟨by rw [hsz1]; exact hv_lt, by rw [hd1], by rw [hlb1], by rw [hrep1],
        by rw [hrb1_sz, hinv.size_rb, hsz1], by rw [hlb1, hinv.size_lb, hsz1],
        by rw [hrep1, hinv.size_rep, hsz1], trivial, hrb1_eq v⟩
  set st2 := lcpTreePopAndInternal r h st
  obtain ⟨hv2, hd2, hlb2, hrep2, hrb2_sz, hlb2_sz, hrep2_sz, hstk2, hrb2⟩ := hstep
  have hsf_eq : lcpTreePrefix R.length sa (lcpArray R sa) (r + 1) =
      lcpTreePushLeaf R.length r (sa.getD r 0) st2 := rfl
  dsimp only
  rw [hsf_eq]
  have hne2 : v ≠ st2.depth.size := by omega
  refine ⟨by simp [lcpTreePushLeaf_depth]; omega,
    by rw [lcpTreePushLeaf_depth, getD_push_eq]; simp [hne2, hd2],
    by rw [lcpTreePushLeaf_lb, getD_push_eq, hlb2_sz]; simp [hne2, hlb2],
    by rw [lcpTreePushLeaf_rep, getD_push_eq, hrep2_sz]; simp [hne2, hrep2],
    ?_, ?_, ?_⟩
  · intro hv_st hle
    have hv_not_pop : v ∉ popped := fun hm => by have := (hpop_prop v hm).1; omega
    have hv_st1 : v ∈ st1.stack :=
      (List.mem_append.mp (hsp ▸ hv_st)).resolve_left hv_not_pop
    exact List.mem_cons_of_mem _ (hstk2.mpr hv_st1)
  · intro hv_st hlt
    have hv_not_st1 : v ∉ st1.stack := fun hm => by
      have hle_t := stackChain_depth_le_head hc1 v hm
      rw [hd1] at htop1_le; omega
    have hv_pop : v ∈ popped := (List.mem_append.mp (hsp ▸ hv_st)).resolve_right hv_not_st1
    refine ⟨by simp [lcpTreePushLeaf_stack, hne2, hstk2, hv_not_st1], ?_⟩
    rw [lcpTreePushLeaf_rb, getD_push_eq, hrb2_sz]; simp [hne2, hrb2, hv_pop]
  · intro hv_nst
    have hv_not_pop : v ∉ popped := fun hm => hv_nst (hsp ▸ List.mem_append_left _ hm)
    have hv_not_st1 : v ∉ st1.stack := fun hm => hv_nst (hsp ▸ List.mem_append_right _ hm)
    refine ⟨by simp [lcpTreePushLeaf_stack, hne2, hstk2, hv_not_st1], ?_⟩
    rw [lcpTreePushLeaf_rb, getD_push_eq, hrb2_sz]; simp [hne2, hrb2, hv_not_pop]

private theorem prefix_node_persist {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {k v : ℕ} (hv_lt : v < (lcpTreePrefix R.length sa (lcpArray R sa) k).depth.size) :
    ∀ m, k ≤ m → m ≤ R.length →
      let stk := lcpTreePrefix R.length sa (lcpArray R sa) k
      let stm := lcpTreePrefix R.length sa (lcpArray R sa) m
      v < stm.depth.size ∧
      stm.depth.getD v 0 = stk.depth.getD v 0 ∧
      stm.lb.getD v 0 = stk.lb.getD v 0 ∧
      (v ∈ stk.stack →
        (∀ t, k ≤ t → t < m → stk.depth.getD v 0 ≤ (lcpArray R sa).getD t 0) →
        v ∈ stm.stack) ∧
      (v ∉ stk.stack → v ∉ stm.stack ∧ stm.rb.getD v 0 = stk.rb.getD v 0) := by
  intro m hkm hm
  induction m with
  | zero =>
    have hkeq : k = 0 := by omega
    subst hkeq; exact ⟨hv_lt, rfl, rfl, fun h _ => h, fun h => ⟨h, rfl⟩⟩
  | succ m' ih =>
    by_cases hkm' : k = m' + 1
    · subst hkm'; exact ⟨hv_lt, rfl, rfl, fun h _ => h, fun h => ⟨h, rfl⟩⟩
    · obtain ⟨hv', hd', hlb', hpers', hcl'⟩ := ih (by omega) (by omega)
      obtain ⟨hv1, hd1, hlb1, _, hpers1, _, hcl1⟩ :=
        lcpTreeStep_node_behavior hsa (r := m') (by omega) hv'
      refine ⟨hv1, hd1.trans hd', hlb1.trans hlb', fun hv hall => ?_, fun hns => ?_⟩
      · have hvm' := hpers' hv (fun t ht1 ht2 => hall t ht1 (by omega))
        exact hpers1 hvm' (hd' ▸ hall m' (by omega) (by omega))
      · obtain ⟨hns', hrb'⟩ := hcl' hns
        obtain ⟨hns1, hrb1⟩ := hcl1 hns'
        exact ⟨hns1, hrb1.trans hrb'⟩

private theorem exists_on_stack_after_step {R sa : List ℕ} (hsa : IsSuffixArray R sa)
    {r : ℕ} (hr : r < R.length) (hh_pos : 0 < (lcpArray R sa).getD r 0) :
    let st' := lcpTreePrefix R.length sa (lcpArray R sa) (r + 1)
    ∃ v ∈ st'.stack, v ≠ 0 ∧ v < st'.depth.size ∧
      st'.depth.getD v 0 = (lcpArray R sa).getD r 0 := by
  have hmid := midInv_of_popAndInternal hsa hr (lcpInv_prefix hsa r (by omega))
  set st2 := lcpTreePopAndInternal r ((lcpArray R sa).getD r 0)
    (lcpTreePrefix R.length sa (lcpArray R sa) r)
  set top2 := st2.stack.headD 0
  have htop2_mem : top2 ∈ st2.stack := stackChain_headD_mem hmid.chain
  have htop2_lt : top2 < st2.depth.size := stackChain_mem_lt hmid.size_pos hmid.chain top2 htop2_mem
  have htop2_ne0 : top2 ≠ 0 := by
    intro h0
    have h1 := hmid.top_depth
    change st2.depth.getD top2 0 = _ at h1
    rw [h0, hmid.root_depth] at h1; omega
  refine ⟨top2, List.mem_cons_of_mem _ htop2_mem, htop2_ne0, ?_, ?_⟩
  · change top2 < (st2.depth.push _).size
    rw [Array.size_push]; omega
  · change (st2.depth.push _).getD top2 0 = _
    rw [getD_push_eq]; simp only [show top2 ≠ st2.depth.size by omega, ↓reduceIte]
    exact hmid.top_depth

/-! ### Main specification of `buildLCPTree` -/

public section

/-- Complete structural specification of `buildLCPTree R.length sa (lcpArray R sa)` for any
nonempty string `R : List ℕ` with suffix array `sa`. -/
theorem buildLCPTree_spec {R sa : List ℕ} (hsa : IsSuffixArray R sa) (hR : 0 < R.length) :
    let t := buildLCPTree R.length sa (lcpArray R sa)
    0 < t.numNodes ∧ t.numNodes ≤ 2 * R.length ∧
    t.depth.size = t.numNodes ∧ t.parent.size = t.numNodes ∧
    t.lb.size = t.numNodes ∧ t.rb.size = t.numNodes ∧
    t.rep.size = t.numNodes ∧ t.leafOfRank.size = R.length ∧
    t.depth.getD 0 0 = 0 ∧ t.parent.getD 0 0 = 0 ∧
    t.lb.getD 0 0 = 0 ∧ t.rb.getD 0 0 = R.length - 1 ∧
    -- Leaf lookup
    (∀ r < R.length, let leaf := t.leafOfRank.getD r 0
      0 < leaf ∧ leaf < t.numNodes ∧ t.lb.getD leaf 0 = r ∧
      t.rep.getD leaf 0 = sa.getD r 0 ∧ t.depth.getD leaf 0 = R.length - sa.getD r 0) ∧
    -- Every non-root node `u` is a valid maximal LCP-interval with exact suffix-link parent
    (∀ u, 0 < u → u < t.numNodes →
      0 < t.depth.getD u 0 ∧ t.parent.getD u 0 < t.numNodes ∧
      t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0 ∧
      t.lb.getD u 0 ≤ t.rb.getD u 0 ∧ t.rb.getD u 0 < R.length ∧
      t.rep.getD u 0 = sa.getD (t.lb.getD u 0) 0 ∧
      t.depth.getD u 0 ≤ R.length - t.rep.getD u 0 ∧
      t.lb.getD (t.parent.getD u 0) 0 ≤ t.lb.getD u 0 ∧
      t.rb.getD u 0 ≤ t.rb.getD (t.parent.getD u 0) 0 ∧
      (∀ k, t.lb.getD u 0 < k → k ≤ t.rb.getD u 0 →
        t.depth.getD u 0 ≤ (lcpArray R sa).getD k 0) ∧
      t.depth.getD (t.parent.getD u 0) 0 =
        max (if t.lb.getD u 0 = 0 then 0 else (lcpArray R sa).getD (t.lb.getD u 0) 0)
          (if t.rb.getD u 0 + 1 < R.length then (lcpArray R sa).getD (t.rb.getD u 0 + 1) 0
            else 0) ∧
      ((t.lb.getD u 0 = t.rb.getD u 0 ∧
          t.depth.getD u 0 = R.length - sa.getD (t.lb.getD u 0) 0) ∨
        ∃ k, t.lb.getD u 0 < k ∧ k ≤ t.rb.getD u 0 ∧
          (lcpArray R sa).getD k 0 = t.depth.getD u 0)) ∧
    -- Injectivity of `(lb, rb)` on non-root nodes
    (∀ u v, 0 < u → u < t.numNodes → 0 < v → v < t.numNodes →
      t.lb.getD u 0 = t.lb.getD v 0 → t.rb.getD u 0 = t.rb.getD v 0 → u = v) ∧
    -- Surjectivity onto all nonempty prefix-occurrence intervals `[a, b]` of `R`
    (∀ a b d, a ≤ b → b < R.length → 0 < d →
      (a = 0 ∨ (lcpArray R sa).getD a 0 < d) →
      (b + 1 = R.length ∨ (lcpArray R sa).getD (b + 1) 0 < d) →
      (∀ k, a < k → k ≤ b → d ≤ (lcpArray R sa).getD k 0) →
      d ≤ R.length - sa.getD a 0 →
      ∃ v, 0 < v ∧ v < t.numNodes ∧ t.lb.getD v 0 = a ∧ t.rb.getD v 0 = b ∧
        d ≤ t.depth.getD v 0) := by
  have hinv := lcpInv_prefix hsa R.length (le_refl _)
  set st := lcpTreePrefix R.length sa (lcpArray R sa) R.length
  obtain ⟨hfd, hfp, hflb, hfrep, hfleaf, hfrb_sz, _, hfrb_eq⟩ :=
    lcpTreeFlush_spec R.length st hinv.size_rb (stackChain_mem_lt hinv.size_pos hinv.chain)
  have hRne : R.length ≠ 0 := by omega
  rw [buildLCPTree_of_ne_zero hRne]
  dsimp only
  have h0_mem : 0 ∈ st.stack := stackChain_zero_mem hinv.chain
  refine ⟨by rw [hfd]; exact hinv.size_pos,
    by rw [hfd]; have := hinv.size_le; simp only [hRne, ↓reduceIte] at this; exact this,
    rfl, by rw [hfp, hfd]; exact hinv.size_parent,
    by rw [hflb, hfd]; exact hinv.size_lb,
    by rw [hfrb_sz, hfd]; exact hinv.size_rb,
    by rw [hfrep, hfd]; exact hinv.size_rep,
    by rw [hfleaf]; exact hinv.size_leaf,
    by rw [hfd]; exact hinv.root_depth,
    by rw [hfp]; exact hinv.root_parent,
    by rw [hflb]; exact hinv.root_lb,
    by rw [hfrb_eq]; simp [h0_mem],
    fun r hr => by rw [hfleaf, hfd, hflb, hfrep]; exact hinv.leaf_spec r hr,
    fun u hu0 hu_lt => ?_,
    fun u v hu0 hu_lt hv0 hv_lt hlb_eq hrb_eq => ?_,
    fun a b d hab hb hd0 hleft hright hmid hda => ?_⟩
  · -- Non-root node `u` invariants
    rw [hfd] at hu_lt
    obtain ⟨hd0', hpar_lt, hpar_dlt, hlb_lt, hrep_eq, hdle, hpar_lb⟩ :=
      hinv.node_basic u hu0 hu_lt
    rw [hfd, hfp, hflb, hfrep, hfrb_eq, hfrb_eq]
    by_cases hu_stk : u ∈ st.stack
    · have hpar_stk : st.parent.getD u 0 ∈ st.stack :=
        stackChain_parent_mem hinv.chain u hu_stk (by omega)
      obtain ⟨hpar_lcp, hint_lcp, hdmax⟩ := hinv.open_spec u hu_stk (by omega)
      simp only [hu_stk, hpar_stk, ↓reduceIte]
      have hrb_end : ¬(R.length - 1 + 1 < R.length) := by omega
      refine ⟨hd0', hpar_lt, hpar_dlt, by omega, by omega, hrep_eq, hdle, hpar_lb, le_refl _,
        fun k hk1 hk2 => hint_lcp k hk1 (by omega),
        by simp only [hrb_end, ↓reduceIte, Nat.max_zero]; exact hpar_lcp, ?_⟩
      rcases hdmax with ⟨hlb_r, hd_r⟩ | ⟨k, hk1, hk2, hkeq⟩
      · exact Or.inl ⟨hlb_r, by rw [hlb_r]; exact hd_r⟩
      · exact Or.inr ⟨k, hk1, by omega, hkeq⟩
    · obtain ⟨hlb_rb, hrb_lt, hint_lcp, hpar_max, hpar_rb, hdmax⟩ :=
        hinv.closed_spec u hu0 hu_lt hu_stk
      simp only [hu_stk, ↓reduceIte]
      have hpar_rb' : st.rb.getD u 0 ≤
          if st.parent.getD u 0 ∈ st.stack then R.length - 1
          else st.rb.getD (st.parent.getD u 0) 0 := by
        split_ifs with hp
        · omega
        · exact hpar_rb hp
      exact ⟨hd0', hpar_lt, hpar_dlt, hlb_rb, by omega, hrep_eq, hdle, hpar_lb, hpar_rb',
        hint_lcp, by simp only [hrb_lt, ↓reduceIte]; exact hpar_max, hdmax⟩
  · -- Injectivity of `(lb, rb)` on non-root nodes
    rw [hfd] at hu_lt hv_lt; rw [hflb] at hlb_eq; rw [hfrb_eq, hfrb_eq] at hrb_eq
    by_cases hu_stk : u ∈ st.stack <;> by_cases hv_stk : v ∈ st.stack
    · exact stackChain_lb_inj hinv.chain u hu_stk (by omega) v hv_stk (by omega) hlb_eq
    · simp only [hu_stk, hv_stk, ↓reduceIte] at hrb_eq
      have := (hinv.closed_spec v hv0 hv_lt hv_stk).2.1; omega
    · simp only [hu_stk, hv_stk, ↓reduceIte] at hrb_eq
      have := (hinv.closed_spec u hu0 hu_lt hu_stk).2.1; omega
    · simp only [hu_stk, hv_stk, ↓reduceIte] at hrb_eq
      exact hinv.closed_inj u v hu0 hu_lt hu_stk hv0 hv_lt hv_stk hlb_eq hrb_eq
  · -- Surjectivity onto `[a, b]`: helper to finish once we have `v` on stack at step `k + 1`
    have finish : ∀ k v, a ≤ k → k ≤ b →
        let stk := lcpTreePrefix R.length sa (lcpArray R sa) (k + 1)
        0 < v → v < stk.depth.size → v ∈ stk.stack →
        stk.lb.getD v 0 = a → d ≤ stk.depth.getD v 0 →
        (∀ t, k + 1 ≤ t → t ≤ b → stk.depth.getD v 0 ≤ (lcpArray R sa).getD t 0) →
        ∃ v', 0 < v' ∧ v' < (lcpTreeFlush R.length st).depth.size ∧
          (lcpTreeFlush R.length st).lb.getD v' 0 = a ∧
          (lcpTreeFlush R.length st).rb.getD v' 0 = b ∧
          d ≤ (lcpTreeFlush R.length st).depth.getD v' 0 := by
      intro k v _ hkb stk hv0 hv_lt hv_mem hv_lb hv_d hv_ge
      obtain ⟨hv_lt_n, hd_n, hlb_n, hpers_n, _⟩ :=
        prefix_node_persist hsa hv_lt R.length (by omega) (le_refl _)
      refine ⟨v, hv0, by rw [hfd]; exact hv_lt_n, by rw [hflb, hlb_n, hv_lb], ?_,
        by rw [hfd, hd_n]; exact hv_d⟩
      by_cases hbend : b + 1 = R.length
      · have hv_st : v ∈ st.stack := hpers_n hv_mem (fun t ht1 ht2 => hv_ge t ht1 (by omega))
        rw [hfrb_eq]; simp only [hv_st, ↓reduceIte]; omega
      · have hblt : (lcpArray R sa).getD (b + 1) 0 < d := hright.resolve_left hbend
        obtain ⟨hv_lt_b1, hd_b1, _, hpers_b1, _⟩ :=
          prefix_node_persist hsa hv_lt (b + 1) (by omega) (by omega)
        have hv_mem_b1 : v ∈ (lcpTreePrefix R.length sa (lcpArray R sa) (b + 1)).stack :=
          hpers_b1 hv_mem (fun t ht1 ht2 => hv_ge t ht1 (by omega))
        obtain ⟨hv_lt_b2, _, _, _, _, hpop_b1, _⟩ :=
          lcpTreeStep_node_behavior hsa (r := b + 1) (by omega) hv_lt_b1
        have hlt_b1 : (lcpArray R sa).getD (b + 1) 0 <
            (lcpTreePrefix R.length sa (lcpArray R sa) (b + 1)).depth.getD v 0 := by
          rw [hd_b1]; exact lt_of_lt_of_le hblt hv_d
        obtain ⟨hv_not_b2, hrb_b2⟩ := hpop_b1 hv_mem_b1 hlt_b1
        obtain ⟨_, _, _, _, hcl_n⟩ :=
          prefix_node_persist hsa hv_lt_b2 R.length (by omega) (le_refl _)
        obtain ⟨hv_not_st, hrb_st⟩ := hcl_n hv_not_b2
        change v ∉ st.stack at hv_not_st
        change st.rb.getD v 0 = _ at hrb_st
        rw [hfrb_eq]; simp only [hv_not_st, ↓reduceIte]; rw [hrb_st, hrb_b2]; omega
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · -- Singleton `[a, a]`: use leaf `top` at step `a + 1`
      have hinv_a := lcpInv_prefix hsa (a + 1) (by omega)
      set sta := lcpTreePrefix R.length sa (lcpArray R sa) (a + 1)
      obtain ⟨hv0, _, hv_lb, hv_d⟩ := hinv_a.top_spec (Nat.succ_pos a)
      have hv_mem : sta.stack.headD 0 ∈ sta.stack := stackChain_headD_mem hinv_a.chain
      have hv_lt : sta.stack.headD 0 < sta.depth.size :=
        stackChain_mem_lt hinv_a.size_pos hinv_a.chain _ hv_mem
      have hv_lb' : sta.lb.getD (sta.stack.headD 0) 0 = a := by
        simpa only [Nat.add_sub_cancel] using hv_lb
      have hv_d' : sta.depth.getD (sta.stack.headD 0) 0 = R.length - sa.getD a 0 := by
        simpa only [Nat.add_sub_cancel] using hv_d
      exact finish a (sta.stack.headD 0) (le_refl a) (le_refl a) (by omega) hv_lt hv_mem
        hv_lb' (by change d ≤ sta.depth.getD (sta.stack.headD 0) 0; rw [hv_d']; exact hda)
        (fun t ht1 ht2 => by omega)
    · -- Non-singleton `a < b`: pick `k ∈ (a, b]` minimizing `(lcpArray R sa).getD k 0`
      have hex_min : ∃ k, a < k ∧ k ≤ b ∧
          ∀ t, a < t → t ≤ b → (lcpArray R sa).getD k 0 ≤ (lcpArray R sa).getD t 0 := by
        have aux : ∀ m, a < m → ∃ k, a < k ∧ k ≤ m ∧
            ∀ t, a < t → t ≤ m → (lcpArray R sa).getD k 0 ≤ (lcpArray R sa).getD t 0 := by
          intro m hm
          induction m with
          | zero => omega
          | succ m' ih =>
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
            · exact ⟨a + 1, by omega, le_refl _, fun t ht1 ht2 => by
                rw [show t = a + 1 by omega]⟩
            · obtain ⟨k, hka, hkm, hkmin⟩ := ih hlt
              by_cases hle : (lcpArray R sa).getD k 0 ≤ (lcpArray R sa).getD (m' + 1) 0
              · exact ⟨k, hka, by omega, fun t ht1 ht2 => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le ht2) with h | rfl
                  · exact hkmin t ht1 (by omega)
                  · exact hle⟩
              · exact ⟨m' + 1, by omega, le_refl _, fun t ht1 ht2 => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le ht2) with h | rfl
                  · exact le_trans (by omega) (hkmin t ht1 (by omega))
                  · exact le_refl _⟩
        exact aux b hab_lt
      obtain ⟨k, hka, hkb, hk_min⟩ := hex_min
      have hdk : d ≤ (lcpArray R sa).getD k 0 := hmid k hka hkb
      set stk := lcpTreePrefix R.length sa (lcpArray R sa) (k + 1)
      obtain ⟨v, hv_mem, hv0, hv_lt_k, hv_d⟩ :=
        exists_on_stack_after_step hsa (r := k) (by omega) (by omega)
      change v ∈ stk.stack at hv_mem
      change v < stk.depth.size at hv_lt_k
      change stk.depth.getD v 0 = (lcpArray R sa).getD k 0 at hv_d
      have hinv_k : LCPInv R sa (k + 1) stk := lcpInv_prefix hsa (k + 1) (by omega)
      have hv_lb_eq : stk.lb.getD v 0 = a := by
        obtain ⟨hpar_lcp, hint_lcp, _⟩ := hinv_k.open_spec v hv_mem hv0
        have hpar_dlt := (hinv_k.node_basic v (by omega) hv_lt_k).2.2.1
        have hlb_lt := (hinv_k.node_basic v (by omega) hv_lt_k).2.2.2.1
        have hge_a : a ≤ stk.lb.getD v 0 := by
          by_contra hlt_a; push Not at hlt_a
          rcases hleft with rfl | halcp
          · omega
          · have := hint_lcp a hlt_a (by omega); omega
        have hle_a : stk.lb.getD v 0 ≤ a := by
          by_contra hgt_a; push Not at hgt_a
          have hne0 : stk.lb.getD v 0 ≠ 0 := by omega
          rw [hpar_lcp] at hpar_dlt
          simp only [hne0, ↓reduceIte] at hpar_dlt
          by_cases heqk : stk.lb.getD v 0 = k
          · rw [heqk, hv_d] at hpar_dlt; exact lt_irrefl _ hpar_dlt
          · have := hk_min (stk.lb.getD v 0) hgt_a (by omega); omega
        omega
      exact finish k v (by omega) hkb (by omega) hv_lt_k hv_mem hv_lb_eq
        (by change d ≤ stk.depth.getD v 0; omega)
        (fun t ht1 ht2 => by
          change stk.depth.getD v 0 ≤ _; rw [hv_d]; exact hk_min t (by omega) ht2)

end

end Papers.arxiv_2307_01967
