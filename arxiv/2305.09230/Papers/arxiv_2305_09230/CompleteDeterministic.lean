module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2305_09230.TightEdges

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Deterministic Lower Bound for Complete Directed Graphs

This module formalizes Section 2 (`thm:complete-deterministic`, `main.tex:79-102`) of David
Eppstein's *Lower Bounds for Non-Adaptive Shortest Path Relaxation* (`arXiv:2305.09230`):

* `complete_deterministic_lower_bound_exact`: any deterministic non-adaptive relaxation sequence
  on the complete loopless directed graph on `n` vertices that is correct on all `{0, 1}` edge
  weightings has length at least `(n^3 - n) / 6`, i.e., `n^3 ≤ 6 * σ.length + n`.
* `complete_deterministic_lower_bound`: asymptotic `(1 / 6 - ε) * n^3` lower bound matching
  Theorem 1 (`thm:complete-deterministic`).
-/

public section

namespace Papers.arxiv_2305_09230

/-- Greedy step induction on the number `r` of remaining vertices on a complete loopless digraph.
For any simple prefix walk `pref` from `s` to `v` disjoint from a set `S` of `r` vertices, the
tail of any `{0, 1}`-correct relaxation sequence `σ` after `hitTime σ pref.edges` has length at
least `r * (r + 1) * (r + 2) / 6`. -/
private theorem complete_greedy_tail_bound {V : Type*} [Finite V] [DecidableEq V]
    {s : V} {σ : List (DirEdge (looplessCompleteDigraph V))}
    (hcorr : IsCorrectOnZeroOne (looplessCompleteDigraph V) s σ) :
    ∀ (r : ℕ) {v : V} (pref : DirWalk (looplessCompleteDigraph V) s v),
      pref.support.Nodup → ∀ (S : Finset V),
      S.card = r → (∀ z ∈ pref.support, z ∉ S) →
      r * (r + 1) * (r + 2) ≤ 6 * (σ.length - hitTime σ pref.edges) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro v pref hnd S hcard hdisj
    have hpref_sub : List.Sublist pref.edges σ :=
      edges_sublist_of_isCorrect_pathWeight pref hnd σ
        ((isCorrectOnZeroOne_iff.1 hcorr) (pathWeight pref) (pathWeight_zero_or_one pref))
    have ht_le : hitTime σ pref.edges ≤ σ.length := hitTime_le_length_of_sublist hpref_sub
    have hv_notMem : v ∉ S := hdisj v pref.end_mem_support
    match r with
    | 0 => simp
    | 1 =>
      obtain ⟨x, hxS⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      have hvx : (looplessCompleteDigraph V).Adj v x := by
        rw [looplessCompleteDigraph_adj]
        rintro rfl
        exact hv_notMem hxS
      have hnd1 : (pref.snoc hvx).support.Nodup := by
        rw [DirWalk.support_snoc, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton x, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rintro rfl
        exact hdisj a ha hxS
      have hsub1 : List.Sublist (pref.edges ++ [⟨v, x, hvx⟩]) σ := by
        rw [← DirWalk.edges_snoc]
        exact edges_sublist_of_isCorrect_pathWeight (pref.snoc hvx) hnd1 σ
          ((isCorrectOnZeroOne_iff.1 hcorr) (pathWeight (pref.snoc hvx)) (pathWeight_zero_or_one _))
      have hx_mem : (⟨v, x, hvx⟩ : DirEdge (looplessCompleteDigraph V)) ∈
          σ.drop (hitTime σ pref.edges) :=
        mem_drop_hitTime_of_sublist_append_singleton hsub1
      obtain ⟨hlt, hle, _⟩ := firstPosAfter_spec hx_mem
      omega
    | r' + 2 =>
      let t := hitTime σ pref.edges
      -- All ordered pairs of distinct vertices in `S`.
      let P : Finset (V × V) := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
      have hP_card : P.card = (r' + 2) * (r' + 1) := by
        have hdiag : ((S ×ˢ S).filter (fun p : V × V ↦ p.1 = p.2)).card = S.card := by
          have heq : (S ×ˢ S).filter (fun p : V × V ↦ p.1 = p.2) = S.image (fun x ↦ (x, x)) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
            · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
        have hdisjP : Disjoint P ((S ×ˢ S).filter (fun p : V × V ↦ p.1 = p.2)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [P, Finset.mem_filter] at hp1 hp2
          exact hp1.2 hp2.2
        have hunionP : P ∪ (S ×ˢ S).filter (fun p : V × V ↦ p.1 = p.2) = S ×ˢ S := by
          ext p
          simp only [P, Finset.mem_union, Finset.mem_filter]
          tauto
        have hsumP : P.card + ((S ×ˢ S).filter (fun p : V × V ↦ p.1 = p.2)).card =
            (S ×ˢ S).card := by
          rw [← Finset.card_union_of_disjoint hdisjP, hunionP]
        rw [hdiag, Finset.card_product, hcard] at hsumP
        nlinarith
      have hP_ne : P.Nonempty := Finset.card_pos.1 (by rw [hP_card]; positivity)
      -- For every `(x, y) ∈ P`, build the two-step extension `pref → x → y`.
      have hsub_pair : ∀ p ∈ P,
          ∃ (hvx : (looplessCompleteDigraph V).Adj v p.1)
            (hxy : (looplessCompleteDigraph V).Adj p.1 p.2),
            ((pref.snoc hvx).snoc hxy).support.Nodup ∧
            List.Sublist (pref.edges ++ [⟨v, p.1, hvx⟩, ⟨p.1, p.2, hxy⟩]) σ := by
        intro ⟨x, y⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hxS, hyS⟩, hxy_ne⟩
        have hvx : (looplessCompleteDigraph V).Adj v x := by
          rw [looplessCompleteDigraph_adj]; rintro rfl; exact hv_notMem hxS
        have hxy : (looplessCompleteDigraph V).Adj x y := by
          rw [looplessCompleteDigraph_adj]; exact hxy_ne
        have hnd1 : (pref.snoc hvx).support.Nodup := by
          rw [DirWalk.support_snoc, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton x, fun a ha b hb ↦ ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          rintro rfl; exact hdisj a ha hxS
        have hnd2 : ((pref.snoc hvx).snoc hxy).support.Nodup := by
          rw [DirWalk.support_snoc, List.nodup_append]
          refine ⟨hnd1, List.nodup_singleton y, fun a ha b hb ↦ ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          rw [DirWalk.support_snoc, List.mem_append, List.mem_singleton] at ha
          rintro rfl
          rcases ha with ha | rfl
          · exact hdisj a ha hyS
          · exact hxy_ne rfl
        have hsub2 := edges_sublist_of_isCorrect_pathWeight ((pref.snoc hvx).snoc hxy) hnd2 σ
          ((isCorrectOnZeroOne_iff.1 hcorr) (pathWeight _) (pathWeight_zero_or_one _))
        rw [DirWalk.edges_snoc, DirWalk.edges_snoc, List.append_assoc] at hsub2
        exact ⟨hvx, hxy, hnd2, hsub2⟩
      -- Score function for greedy maximization: hitting time of the even edge `(x, y)`.
      let score : V × V → ℕ := fun p ↦
        if h : p ∈ P then
          let hvx : (looplessCompleteDigraph V).Adj v p.1 := (hsub_pair p h).choose
          let hxy : (looplessCompleteDigraph V).Adj p.1 p.2 := (hsub_pair p h).choose_spec.choose
          hitTimeFrom σ t [⟨v, p.1, hvx⟩, ⟨p.1, p.2, hxy⟩]
        else 0
      obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := Finset.exists_max_image P score hP_ne
      let t' := score pmax
      -- Unpack the greedy maximizer `pmax = (x*, y*)`.
      have hvx_max : (looplessCompleteDigraph V).Adj v pmax.1 := (hsub_pair pmax hpmax_mem).choose
      have hxy_max : (looplessCompleteDigraph V).Adj pmax.1 pmax.2 :=
        (hsub_pair pmax hpmax_mem).choose_spec.choose
      have hnd_max : ((pref.snoc hvx_max).snoc hxy_max).support.Nodup :=
        (hsub_pair pmax hpmax_mem).choose_spec.choose_spec.1
      have hsub_max :
          List.Sublist (pref.edges ++ [⟨v, pmax.1, hvx_max⟩, ⟨pmax.1, pmax.2, hxy_max⟩]) σ :=
        (hsub_pair pmax hpmax_mem).choose_spec.choose_spec.2
      have ht'_eq : t' = hitTime σ ((pref.snoc hvx_max).snoc hxy_max).edges := by
        simp only [t', score, dite_eq_left hpmax_mem, DirWalk.edges_snoc, List.append_assoc,
          hitTime_append, t]
        rfl
      have ht'_le : t' ≤ σ.length := by
        rw [ht'_eq, DirWalk.edges_snoc, DirWalk.edges_snoc, List.append_assoc]
        exact hitTime_le_length_of_sublist hsub_max
      have ht_le_t' : t ≤ t' := by
        have hdrop : List.Sublist [⟨v, pmax.1, hvx_max⟩, ⟨pmax.1, pmax.2, hxy_max⟩] (σ.drop t) := by
          have := sublist_drop_hitTime_of_sublist_append (t₁ := pref.edges)
            (t₂ := [⟨v, pmax.1, hvx_max⟩, ⟨pmax.1, pmax.2, hxy_max⟩]) (Nat.zero_le _)
            (by simpa using hsub_max)
          rwa [← hitTime_eq_hitTimeFrom] at this
        have hstart := start_le_hitTimeFrom_of_sublist ht_le hdrop
        simpa only [t', score, dite_eq_left hpmax_mem, t] using hstart
      -- Every edge `(v, x)` (`x ∈ S`) and `(x, y)` (`(x, y) ∈ P`) occurs in `(σ.take t').drop t`.
      let slice := (σ.take t').drop t
      have hslice_len : slice.length = t' - t := by
        simp [slice, List.length_drop, List.length_take_of_le ht'_le]
      have hmem_slice_of_pos : ∀ {pos : ℕ} {e : DirEdge (looplessCompleteDigraph V)},
          t < pos → pos ≤ t' →
          (∃ hlt : pos - 1 < σ.length, σ[pos - 1] = e) → e ∈ slice := by
        intro pos e hlt1 hle2 ⟨hlt, hget⟩
        have hk : pos - 1 - t < slice.length := by rw [hslice_len]; omega
        have hget_slice : slice[pos - 1 - t] = e := by
          simp only [slice, List.getElem_drop, List.getElem_take]
          have : t + (pos - 1 - t) = pos - 1 := by omega
          simpa [this] using hget
        rw [← hget_slice]
        exact List.getElem_mem hk
      -- Construct the Finsets `E₁` (edges from `v` to `S`) and `E₂` (edges within `S`).
      let E₁ : Finset (DirEdge (looplessCompleteDigraph V)) :=
        S.attach.image fun x ↦
          ⟨v, x.1, by rw [looplessCompleteDigraph_adj]; rintro rfl; exact hv_notMem x.2⟩
      let E₂ : Finset (DirEdge (looplessCompleteDigraph V)) :=
        P.attach.image fun p ↦ ⟨p.1.1, p.1.2, by
          rw [looplessCompleteDigraph_adj]
          have hp := p.2; simp only [P, Finset.mem_filter] at hp; exact hp.2⟩
      have hE₁_card : E₁.card = r' + 2 := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hcard]
        intro a b h
        exact Subtype.ext (congrArg DirEdge.dst h)
      have hE₂_card : E₂.card = (r' + 2) * (r' + 1) := by
        rw [Finset.card_image_of_injective, Finset.card_attach, hP_card]
        intro a b h
        exact Subtype.ext (Prod.ext (congrArg DirEdge.src h) (congrArg DirEdge.dst h))
      have hE_disj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_image.1 he₁ with ⟨x, _, rfl⟩
        rcases Finset.mem_image.1 he₂ with ⟨p, _, hp_eq⟩
        have hsrc : p.1.1 = v := congrArg DirEdge.src hp_eq
        have hp_mem := p.2
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp_mem
        exact hv_notMem (hsrc ▸ hp_mem.1.1)
      have hE₁_sub : E₁ ⊆ slice.toFinset := by
        intro e he
        rw [List.mem_toFinset]
        rcases Finset.mem_image.1 he with ⟨⟨x, hxS⟩, _, rfl⟩
        have hne_erase : (S.erase x).Nonempty := Finset.card_pos.1 (by
          rw [Finset.card_erase_of_mem hxS, hcard]; omega)
        obtain ⟨y, hy_erase⟩ := hne_erase
        have hyS : y ∈ S := Finset.mem_of_mem_erase hy_erase
        have hxy_ne : x ≠ y := (Finset.ne_of_mem_erase hy_erase).symm
        have hxyP : (x, y) ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hxS, hyS⟩, hxy_ne⟩
        have hscore_le : score (x, y) ≤ t' := hpmax_ge (x, y) hxyP
        have hvx := (hsub_pair (x, y) hxyP).choose
        have hxy := (hsub_pair (x, y) hxyP).choose_spec.choose
        have hsub_xy := (hsub_pair (x, y) hxyP).choose_spec.choose_spec.2
        have hdrop : List.Sublist [⟨v, x, hvx⟩, ⟨x, y, hxy⟩] (σ.drop t) := by
          have := sublist_drop_hitTime_of_sublist_append (t₁ := pref.edges)
            (t₂ := [⟨v, x, hvx⟩, ⟨x, y, hxy⟩]) (Nat.zero_le _) (by simpa using hsub_xy)
          rwa [← hitTime_eq_hitTimeFrom] at this
        have he1_mem : (⟨v, x, hvx⟩ : DirEdge (looplessCompleteDigraph V)) ∈ σ.drop t :=
          hdrop.subset List.mem_cons_self
        obtain ⟨hpos1_gt, _, hget1⟩ := firstPosAfter_spec he1_mem
        have hdrop2 : List.Sublist [⟨x, y, hxy⟩] (σ.drop (firstPosAfter σ t ⟨v, x, hvx⟩)) := by
          have hdrop' : List.Sublist ([⟨v, x, hvx⟩] ++ [⟨x, y, hxy⟩]) (σ.drop t) := hdrop
          have := sublist_drop_hitTime_of_sublist_append (t₁ := [⟨v, x, hvx⟩])
            (t₂ := [⟨x, y, hxy⟩]) ht_le hdrop'
          simpa using this
        have he2_mem : (⟨x, y, hxy⟩ : DirEdge (looplessCompleteDigraph V)) ∈
            σ.drop (firstPosAfter σ t ⟨v, x, hvx⟩) :=
          hdrop2.subset List.mem_cons_self
        obtain ⟨hpos2_gt, _, _⟩ := firstPosAfter_spec he2_mem
        have hpos1_le_t' : firstPosAfter σ t ⟨v, x, hvx⟩ ≤ t' := by
          have hsc : score (x, y) =
              firstPosAfter σ (firstPosAfter σ t ⟨v, x, hvx⟩) ⟨x, y, hxy⟩ := by
            simp only [score, dite_eq_left hxyP, hitTimeFrom_cons, hitTimeFrom_nil]
          omega
        exact hmem_slice_of_pos hpos1_gt hpos1_le_t' hget1
      have hE₂_sub : E₂ ⊆ slice.toFinset := by
        intro e he
        rw [List.mem_toFinset]
        rcases Finset.mem_image.1 he with ⟨⟨⟨x, y⟩, hxyP⟩, _, rfl⟩
        have hscore_le : score (x, y) ≤ t' := hpmax_ge (x, y) hxyP
        have hvx := (hsub_pair (x, y) hxyP).choose
        have hxy := (hsub_pair (x, y) hxyP).choose_spec.choose
        have hsub_xy := (hsub_pair (x, y) hxyP).choose_spec.choose_spec.2
        have hdrop : List.Sublist [⟨v, x, hvx⟩, ⟨x, y, hxy⟩] (σ.drop t) := by
          have := sublist_drop_hitTime_of_sublist_append (t₁ := pref.edges)
            (t₂ := [⟨v, x, hvx⟩, ⟨x, y, hxy⟩]) (Nat.zero_le _) (by simpa using hsub_xy)
          rwa [← hitTime_eq_hitTimeFrom] at this
        have he1_mem : (⟨v, x, hvx⟩ : DirEdge (looplessCompleteDigraph V)) ∈ σ.drop t :=
          hdrop.subset List.mem_cons_self
        obtain ⟨hpos1_gt, _, _⟩ := firstPosAfter_spec he1_mem
        have hdrop2 : List.Sublist [⟨x, y, hxy⟩] (σ.drop (firstPosAfter σ t ⟨v, x, hvx⟩)) := by
          have hdrop' : List.Sublist ([⟨v, x, hvx⟩] ++ [⟨x, y, hxy⟩]) (σ.drop t) := hdrop
          have := sublist_drop_hitTime_of_sublist_append (t₁ := [⟨v, x, hvx⟩])
            (t₂ := [⟨x, y, hxy⟩]) ht_le hdrop'
          simpa using this
        have he2_mem : (⟨x, y, hxy⟩ : DirEdge (looplessCompleteDigraph V)) ∈
            σ.drop (firstPosAfter σ t ⟨v, x, hvx⟩) :=
          hdrop2.subset List.mem_cons_self
        obtain ⟨hpos2_gt, _, hget2⟩ := firstPosAfter_spec he2_mem
        have hpos2_le_t' : firstPosAfter σ (firstPosAfter σ t ⟨v, x, hvx⟩) ⟨x, y, hxy⟩ ≤ t' := by
          have hsc : score (x, y) =
              firstPosAfter σ (firstPosAfter σ t ⟨v, x, hvx⟩) ⟨x, y, hxy⟩ := by
            simp only [score, dite_eq_left hxyP, hitTimeFrom_cons, hitTimeFrom_nil]
          omega
        exact hmem_slice_of_pos (lt_trans hpos1_gt hpos2_gt) hpos2_le_t' hget2
      have hgap : (r' + 2) ^ 2 ≤ t' - t := by
        have hsubU : E₁ ∪ E₂ ⊆ slice.toFinset := Finset.union_subset hE₁_sub hE₂_sub
        have hcardU := Finset.card_le_card hsubU
        rw [Finset.card_union_of_disjoint hE_disj, hE₁_card, hE₂_card] at hcardU
        have htofin : slice.toFinset.card ≤ slice.length := List.toFinset_card_le slice
        rw [hslice_len] at htofin
        nlinarith
      -- Apply the induction hypothesis to the `r'` remaining vertices after `pmax`.
      let S' := (S.erase pmax.1).erase pmax.2
      have hpmax_S : pmax.1 ∈ S ∧ pmax.2 ∈ S ∧ pmax.1 ≠ pmax.2 := by
        have := hpmax_mem
        simp only [P, Finset.mem_filter, Finset.mem_product] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      have hS'_card : S'.card = r' := by
        have hmem2 : pmax.2 ∈ S.erase pmax.1 :=
          Finset.mem_erase.2 ⟨hpmax_S.2.2.symm, hpmax_S.2.1⟩
        rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hpmax_S.1, hcard]
        omega
      have hS'_disj : ∀ z ∈ ((pref.snoc hvx_max).snoc hxy_max).support, z ∉ S' := by
        intro z hz hzS'
        rw [DirWalk.support_snoc, DirWalk.support_snoc, List.mem_append, List.mem_append,
          List.mem_singleton, List.mem_singleton] at hz
        have h1 : z ≠ pmax.2 := Finset.ne_of_mem_erase hzS'
        have hz1 : z ∈ S.erase pmax.1 := Finset.mem_of_mem_erase hzS'
        have h2 : z ≠ pmax.1 := Finset.ne_of_mem_erase hz1
        have hzS : z ∈ S := Finset.mem_of_mem_erase hz1
        rcases hz with (hzp | rfl) | rfl
        · exact hdisj z hzp hzS
        · exact h2 rfl
        · exact h1 rfl
      have hih := ih r' (by omega) ((pref.snoc hvx_max).snoc hxy_max) hnd_max S' hS'_card hS'_disj
      rw [← ht'_eq] at hih
      have hsplit : σ.length - t = (σ.length - t') + (t' - t) := by omega
      rw [hsplit]
      nlinarith

/-- **Theorem 1 (exact non-asymptotic form)** (`thm:complete-deterministic`, `main.tex:83-102`):
any deterministic non-adaptive relaxation sequence on the complete loopless directed graph on `V`
that computes exact shortest paths on all `{0, 1}` edge weightings has length at least
`(|V|^3 - |V|) / 6`. -/
theorem complete_deterministic_lower_bound_exact {V : Type*} [Fintype V] [DecidableEq V]
    (s : V) (σ : List (DirEdge (looplessCompleteDigraph V)))
    (hcorr : IsCorrectOnZeroOne (looplessCompleteDigraph V) s σ) :
    Fintype.card V ^ 3 ≤ 6 * σ.length + Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨s⟩
  let S := Finset.univ.erase s
  have hS_card : S.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
  have hdisj : ∀ z ∈ (DirWalk.nil : DirWalk (looplessCompleteDigraph V) s s).support, z ∉ S := by
    intro z hz
    rw [DirWalk.support_nil, List.mem_singleton] at hz
    rw [hz]
    exact Finset.notMem_erase s Finset.univ
  have hbound := complete_greedy_tail_bound hcorr (Fintype.card V - 1) .nil
    (by rw [DirWalk.support_nil]; exact List.nodup_singleton s) S hS_card hdisj
  have hhit0 : hitTime σ (DirWalk.nil : DirWalk (looplessCompleteDigraph V) s s).edges = 0 := by
    rw [DirWalk.edges_nil, hitTime_nil]
  rw [hhit0, Nat.sub_zero] at hbound
  have hcard_eq : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  let k := Fintype.card V - 1
  have hcube : (k + 1) ^ 3 = k * (k + 1) * (k + 2) + (k + 1) := by ring
  rw [hcard_eq]
  change (k + 1) ^ 3 ≤ 6 * σ.length + (k + 1)
  rw [hcube]
  have hkbound : k * (k + 1) * (k + 2) ≤ 6 * σ.length := hbound
  omega

/-- Corollary of Theorem 1 for sequences correct on all no-negative-cycle real edge weightings. -/
theorem complete_deterministic_lower_bound_exact_of_all {V : Type*} [Fintype V] [DecidableEq V]
    (s : V) (σ : List (DirEdge (looplessCompleteDigraph V)))
    (hcorr : IsCorrectOnAll (looplessCompleteDigraph V) s σ) :
    Fintype.card V ^ 3 ≤ 6 * σ.length + Fintype.card V :=
  complete_deterministic_lower_bound_exact s σ
    ((isCorrectOnAll_iff_isCorrectOnZeroOne _ s σ).1 hcorr)

/-- Real-valued exact form of Theorem 1: `((n^3 - n) / 6 : ℝ) ≤ σ.length`. -/
theorem complete_deterministic_lower_bound_real {V : Type*} [Fintype V] [DecidableEq V]
    (s : V) (σ : List (DirEdge (looplessCompleteDigraph V)))
    (hcorr : IsCorrectOnZeroOne (looplessCompleteDigraph V) s σ) :
    ((Fintype.card V : ℝ) ^ 3 - (Fintype.card V : ℝ)) / 6 ≤ (σ.length : ℝ) := by
  have h := complete_deterministic_lower_bound_exact s σ hcorr
  have hreal : ((Fintype.card V ^ 3 : ℕ) : ℝ) ≤ ((6 * σ.length + Fintype.card V : ℕ) : ℝ) :=
    Nat.cast_le.2 h
  push_cast at hreal
  linarith

/-- **Theorem 1** (`thm:complete-deterministic`, `main.tex:83-86`):
any deterministic non-adaptive relaxation algorithm for single-source shortest paths on the
complete directed graph on `n` vertices must use at least `(1/6 - o(1)) * n^3` relaxation steps. -/
theorem complete_deterministic_lower_bound
    (src : ∀ n : ℕ, 0 < n → Fin n)
    (alg : ∀ n : ℕ, 0 < n → List (DirEdge (looplessCompleteDigraph (Fin n))))
    (hcorr : ∀ n (hn : 0 < n),
      IsCorrectOnZeroOne (looplessCompleteDigraph (Fin n)) (src n hn) (alg n hn)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ hn : 0 < n, (1 / 6 - ε) * (n : ℝ) ^ 3 ≤ ((alg n hn).length : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (6 * ε))
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  refine ⟨hpos, ?_⟩
  have hexact := complete_deterministic_lower_bound_real (src n hpos) (alg n hpos) (hcorr n hpos)
  rw [Fintype.card_fin] at hexact
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hnN : (1 / (6 * ε)) < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have h6ε : 0 < 6 * ε := by linarith
  have hmul : 1 < 6 * ε * (n : ℝ) := by
    have := (div_lt_iff₀ h6ε).1 hnN
    linarith
  have hsmall : (n : ℝ) / 6 ≤ ε * (n : ℝ) ^ 3 := by
    have h1 : (n : ℝ) ≤ 6 * ε * (n : ℝ) ^ 2 := by nlinarith
    have h2 : (n : ℝ) ≤ 6 * ε * (n : ℝ) ^ 3 := by nlinarith
    linarith
  linarith

end Papers.arxiv_2305_09230
