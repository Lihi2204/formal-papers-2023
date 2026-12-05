module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2310_06826.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Blue-Edge Counts Without Alternating Cycles or Long Alternating Paths

Complete formalization under standard Lean axioms of the two-colored alternating-path extremal
analysis (`\label{lem:alter}`, lines 468–593 and Figures 1–2 of
`ECs_AP_cliques.tex`) in Endre Csóka and András Pongrácz,
*Finding cliques and dense subgraphs using edge queries* (`arXiv:2310.06826`).

## Main declarations

- `Papers.arxiv_2310_06826.isPerfectMatching_top_canonRedMatching`,
  `Papers.arxiv_2310_06826.nonempty_iso_canonRedMatching`,
  `Papers.arxiv_2310_06826.card_edgeSet_le_betaAlt`:
  perfect-matching structure of `canonRedMatching x`, graph isomorphism from any red perfect
  matching on `2x` vertices to `canonRedMatching x`, and the upper bound by `betaAlt k x`.
- `Papers.arxiv_2310_06826.hasAltPathBlueGe_iff_exists_walk_isPath`,
  `Papers.arxiv_2310_06826.hasAltCycle_iff_exists_walk_isCycle`:
  bridges between `SimpleGraph.Walk.IsPath` / `SimpleGraph.Walk.IsCycle` in `R ⊔ B` and
  `HasAltPathBlueGe` / `HasAltCycle`.
- `Papers.arxiv_2310_06826.hasAltPathBlueGe_iff_exists_red_ended`:
  characterization via red-ended alternating paths of `k + 1` red edges and `k` blue edges.
- `Papers.arxiv_2310_06826.betaAlt_zero_right`, `Papers.arxiv_2310_06826.betaAlt_one`,
  `Papers.arxiv_2310_06826.betaAlt_two_le`, `Papers.arxiv_2310_06826.lem_alter_bounds`,
  `Papers.arxiv_2310_06826.lem_alter`:
  base cases and the asymptotic formula `β_k(x) = (1 - 1 / k) x² + O_k(x)`.
-/

public section

namespace Papers.arxiv_2310_06826

open Asymptotics Filter SimpleGraph

/-! ### Indexed Alternating Sequences, Walk/Cycle Bridges, and Red Perfect Matchings -/

private theorem not_adj_of_disjoint {V : Type*} {R B : SimpleGraph V} (h : Disjoint R B)
    {u v : V} (hr : R.Adj u v) (hb : B.Adj u v) : False :=
  h inf_le_left inf_le_right ⟨hr, hb⟩

private theorem not_both_adj_of_not_hasAltCycle {V : Type*} {R B : SimpleGraph V}
    (hcyc : ¬ HasAltCycle R B) {u v : V} (hr : R.Adj u v) (hb : B.Adj u v) : False := by
  apply hcyc; rw [hasAltCycle_iff]
  refine ⟨1, le_rfl, fun _ ↦ u, fun _ ↦ v, ?_, fun _ ↦ hr, fun _ ↦ hb.symm⟩
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Subsingleton.elim i j)
  · exact absurd h hr.ne
  · exact absurd h.symm hr.ne
  · exact congrArg Sum.inr (Subsingleton.elim i j)

private theorem ne_of_injective_sumElim {α β γ : Type*} {u : α → γ} {v : β → γ}
    (hinj : Function.Injective (Sum.elim u v)) (a : α) (b : β) : u a ≠ v b :=
  fun h ↦ nomatch hinj (show Sum.elim u v (.inl a) = Sum.elim u v (.inr b) from h)

private theorem inl_eq_of_injective_sumElim {α β γ : Type*} {u : α → γ} {v : β → γ}
    (hinj : Function.Injective (Sum.elim u v)) {a₁ a₂ : α} (h : u a₁ = u a₂) : a₁ = a₂ :=
  Sum.inl.inj (hinj h)

private theorem inr_eq_of_injective_sumElim {α β γ : Type*} {u : α → γ} {v : β → γ}
    (hinj : Function.Injective (Sum.elim u v)) {b₁ b₂ : β} (h : v b₁ = v b₂) : b₁ = b₂ :=
  Sum.inr.inj (hinj h)

private theorem injective_sumElim_comp {α β γ δ : Type*} {f : γ → δ} (hf : Function.Injective f)
    {u : α → γ} {v : β → γ} (hinj : Function.Injective (Sum.elim u v)) :
    Function.Injective (Sum.elim (f ∘ u) (f ∘ v)) :=
  fun a b h ↦ hinj (hf (by cases a <;> cases b <;> exact h))

private theorem getElem_congr_idx {α : Type*} (ls : List α) (i j : ℕ)
    {hi : i < ls.length} (hj : j < ls.length) (h : i = j) : ls[i]'hi = ls[j]'hj := by subst h; rfl

private theorem getElem_singleton_eq {α : Type*} (z : α) (i : ℕ) (hi : i < [z].length) :
    [z][i]'hi = z := by obtain rfl : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); rfl

private theorem eq_of_nodup_getElem {α : Type*} {ls : List α} (hnd : ls.Nodup)
    {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length) (h : ls[i]'hi = ls[j]'hj) : i = j := by
  have hinj := List.nodup_iff_injective_get.mp hnd
  exact Fin.val_eq_of_eq (@hinj ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using h))

private theorem nat_sSup_le {s : Set ℕ} {M : ℕ} (h : ∀ a ∈ s, a ≤ M) : sSup s ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hne <;> [simp; exact csSup_le hne h]

private theorem blueEdgeCount_pair (n : ℕ) :
    blueEdgeCount .red n = (n - 1) / 2 ∧ blueEdgeCount .blue n = n / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp
    | m + 2 =>
      rw [blueEdgeCount_red_succ_succ, blueEdgeCount_blue_succ_succ, (ih (m + 1) (by omega)).1,
        (ih (m + 1) (by omega)).2]; omega

@[simp] private theorem blueEdgeCount_red (n : ℕ) : blueEdgeCount .red n = (n - 1) / 2 :=
  (blueEdgeCount_pair n).1

@[simp] private theorem blueEdgeCount_blue (n : ℕ) : blueEdgeCount .blue n = n / 2 :=
  (blueEdgeCount_pair n).2

private theorem isAltVertexSeq_iff_getElem {V : Type*} {R B : SimpleGraph V} {c : AltColor}
    {ls : List V} :
    IsAltVertexSeq R B c ls ↔ ls ≠ [] ∧ ∀ (t : ℕ) (ht : t + 1 < ls.length),
      colorAdj R B (if t % 2 = 0 then c else c.flip) ls[t] ls[t + 1] := by
  induction ls generalizing c with
  | nil => simp
  | cons x tail ih =>
    cases tail with
    | nil => simp
    | cons y rest =>
      rw [isAltVertexSeq_cons_cons, ih]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, List.length_cons]
      refine ⟨fun ⟨hxy, hrest⟩ t ht ↦ ?_, fun h ↦ ⟨by simpa using h 0 (by omega), fun t ht ↦ ?_⟩⟩
      · cases t with
        | zero => simpa using hxy
        | succ t' =>
          have hstep := hrest t' (by omega); simp only [List.getElem_cons_succ] at hstep ⊢
          split_ifs with h0 <;> split_ifs at hstep with h1 <;> simp_all <;> omega
      · have hstep := h (t + 1) (by omega); simp only [List.getElem_cons_succ] at hstep
        split_ifs with h0 <;> split_ifs at hstep with h1 <;> simp_all <;> omega

private theorem colorAdj_symm {V : Type*} {R B : SimpleGraph V} {c : AltColor} {u v : V}
    (h : colorAdj R B c u v) : colorAdj R B c v u := by
  cases c with
  | red => exact (colorAdj_red R B v u).mpr ((colorAdj_red R B u v).mp h).symm
  | blue => exact (colorAdj_blue R B v u).mpr ((colorAdj_blue R B u v).mp h).symm

private theorem isAltVertexSeq_reverse_of_odd {V : Type*} {R B : SimpleGraph V} {c : AltColor}
    {ls : List V} (hseq : IsAltVertexSeq R B c ls) (hodd : Odd ls.length) :
    IsAltVertexSeq R B c.flip ls.reverse := by
  obtain ⟨m, hm⟩ := hodd
  have ⟨hne, hstep⟩ := isAltVertexSeq_iff_getElem.mp hseq
  rw [isAltVertexSeq_iff_getElem]
  refine ⟨by simpa using hne, fun t ht ↦ ?_⟩
  rw [List.length_reverse] at ht
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hst := colorAdj_symm (hstep (ls.length - 1 - (t + 1)) (by omega))
  rw [getElem_congr_idx ls (ls.length - 1 - (t + 1) + 1) (ls.length - 1 - t)
    (by omega) (by omega)] at hst
  by_cases ht0 : t % 2 = 0
  · simpa [ht0, show ¬ (ls.length - 1 - (t + 1)) % 2 = 0 by omega] using hst
  · simpa [ht0, show (ls.length - 1 - (t + 1)) % 2 = 0 by omega] using hst

private def redEndedSeq {V : Type*} {m : ℕ} (u v : Fin (m + 1) → V) : List V :=
  List.ofFn fun j : Fin (2 * (m + 1)) ↦
    if j.val % 2 = 0 then u ⟨j.val / 2, by omega⟩ else v ⟨j.val / 2, by omega⟩

@[simp]
private theorem length_redEndedSeq {V : Type*} {m : ℕ} (u v : Fin (m + 1) → V) :
    (redEndedSeq u v).length = 2 * (m + 1) := by
  rw [redEndedSeq, List.length_ofFn]

private theorem nodup_redEndedSeq {V : Type*} {m : ℕ} {u v : Fin (m + 1) → V}
    (hinj : Function.Injective (Sum.elim u v)) : (redEndedSeq u v).Nodup := by
  rw [redEndedSeq, List.nodup_ofFn]
  intro a b hab; dsimp at hab; split_ifs at hab
  · have := congrArg Fin.val (inl_eq_of_injective_sumElim hinj hab); dsimp at this; ext; omega
  · exact absurd hab (ne_of_injective_sumElim hinj _ _)
  · exact absurd hab.symm (ne_of_injective_sumElim hinj _ _)
  · have := congrArg Fin.val (inr_eq_of_injective_sumElim hinj hab); dsimp at this; ext; omega

private theorem isAltVertexSeq_redEndedSeq {V : Type*} {R B : SimpleGraph V} {m : ℕ}
    {u v : Fin (m + 1) → V} (hred : ∀ i, R.Adj (u i) (v i))
    (hblue : ∀ i : Fin m, B.Adj (v i.castSucc) (u i.succ)) :
    IsAltVertexSeq R B .red (redEndedSeq u v) := by
  rw [isAltVertexSeq_iff_getElem]
  have hlen : (redEndedSeq u v).length = 2 * (m + 1) := length_redEndedSeq u v
  refine ⟨by intro h; simp [h] at hlen, fun t ht ↦ ?_⟩
  rw [hlen] at ht; simp only [redEndedSeq, List.getElem_ofFn]
  by_cases htEven : t % 2 = 0
  · simp only [htEven, show ¬ (t + 1) % 2 = 0 by omega, ↓reduceIte, colorAdj_red]
    rw [show (⟨(t + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨t / 2, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    exact hred _
  · simp only [htEven, show (t + 1) % 2 = 0 by omega, ↓reduceIte,
      AltColor.flip_red, colorAdj_blue]
    rw [show (⟨t / 2, by omega⟩ : Fin (m + 1)) = (⟨t / 2, by omega⟩ : Fin m).castSucc from rfl,
      show (⟨(t + 1) / 2, by omega⟩ : Fin (m + 1)) = (⟨t / 2, by omega⟩ : Fin m).succ from
        Fin.ext (by dsimp; omega)]
    exact hblue _

private def walkOfAltSeq {V : Type*} {R B : SimpleGraph V} :
    (c : AltColor) → (ls : List V) → (hne : ls ≠ []) → IsAltVertexSeq R B c ls →
      (R ⊔ B).Walk (ls.head hne) (ls.getLast hne)
  | _, [], hne, _ => absurd rfl hne
  | _, [_], _, _ => Walk.nil
  | c, u :: v :: rest, _, hseq =>
      have ⟨huv, hrest⟩ := (isAltVertexSeq_cons_cons R B c u v rest).mp hseq
      Walk.cons (by cases c with
        | red => exact Or.inl ((colorAdj_red R B u v).mp huv)
        | blue => exact Or.inr ((colorAdj_blue R B u v).mp huv))
        (walkOfAltSeq c.flip (v :: rest) (by simp) hrest)

private theorem support_walkOfAltSeq {V : Type*} {R B : SimpleGraph V} (c : AltColor)
    (ls : List V) (hne : ls ≠ []) (hseq : IsAltVertexSeq R B c ls) :
    (walkOfAltSeq c ls hne hseq).support = ls := by
  induction ls generalizing c with
  | nil => exact absurd rfl hne
  | cons u tail ih =>
    cases tail with | nil => rfl | cons _ _ => exact congrArg (u :: ·) (ih _ _ _)

private theorem mem_edges_walk_exists_adj_idx {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (t : ℕ) (ht : t + 1 < p.support.length), e = s(p.support[t], p.support[t + 1]) := by
  induction p with
  | nil => simp at he
  | @cons a b d hab q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · refine ⟨0, by simp, ?_⟩; cases q <;> rfl
    · obtain ⟨t, ht, rfl⟩ := ih he'
      exact ⟨t + 1, by simp only [Walk.support_cons, List.length_cons]; omega, by simp⟩

/-- Alternating paths with at least `k` blue edges correspond to simple paths in `R ⊔ B` whose
support alternates between `R` and `B` and traverses at least `k` blue edges. -/
theorem hasAltPathBlueGe_iff_exists_walk_isPath {V : Type*} {R B : SimpleGraph V} (k : ℕ) :
    HasAltPathBlueGe R B k ↔
      ∃ (u w : V) (p : (R ⊔ B).Walk u w) (c : AltColor),
        p.IsPath ∧ IsAltVertexSeq R B c p.support ∧ k ≤ blueEdgeCount c p.support.length := by
  rw [hasAltPathBlueGe_iff]
  refine ⟨fun ⟨c, vs, hnodup, hseq, hk⟩ ↦ ?_, fun ⟨_, _, p, c, hp, hseq, hk⟩ ↦ ?_⟩
  · have hne : vs ≠ [] := fun h ↦ isAltVertexSeq_nil R B c (h ▸ hseq)
    let p := walkOfAltSeq c vs hne hseq
    have hsup : p.support = vs := support_walkOfAltSeq c vs hne hseq
    exact ⟨vs.head hne, vs.getLast hne, p, c, Walk.IsPath.mk' (by rw [hsup]; exact hnodup),
      by rw [hsup]; exact hseq, by rw [hsup]; exact hk⟩
  · exact ⟨c, p.support, hp.support_nodup, hseq, hk⟩

/-- When `R` and `B` are edge-disjoint, alternating cycles correspond to simple even-length cycles
in `R ⊔ B` whose edges alternate between `R` and `B`. -/
theorem hasAltCycle_iff_exists_walk_isCycle {V : Type*} {R B : SimpleGraph V}
    (hdisj : Disjoint R B) :
    HasAltCycle R B ↔
      ∃ (w : V) (p : (R ⊔ B).Walk w w) (c : AltColor),
        p.IsCycle ∧ Even p.length ∧ IsAltVertexSeq R B c p.support := by
  constructor
  · rw [hasAltCycle_iff]
    rintro ⟨m, hm, u, v, hinj, hred, hblue⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt; obtain rfl : m = 1 := by omega
      exact not_adj_of_disjoint hdisj (hred 0) (hblue 0).symm
    let tailFn : Fin (2 * m) → V := fun j ↦
      if h1 : j.val + 1 = 2 * m then u ⟨0, by omega⟩
      else if h2 : j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩
      else u ⟨j.val / 2 + 1, by omega⟩
    let tailLs : List V := List.ofFn tailFn
    have hlen : tailLs.length = 2 * m := List.length_ofFn
    have hne : tailLs ≠ [] := by intro h; simp [h] at hlen; omega
    have hnodup : tailLs.Nodup := by
      rw [List.nodup_ofFn]; intro a b hab; simp only [tailFn] at hab
      split_ifs at hab
      · ext; omega
      · exact absurd hab (ne_of_injective_sumElim hinj _ _)
      · have := congrArg Fin.val (inl_eq_of_injective_sumElim hinj hab); dsimp at this; omega
      · exact absurd hab.symm (ne_of_injective_sumElim hinj _ _)
      · have := congrArg Fin.val (inr_eq_of_injective_sumElim hinj hab); dsimp at this; ext; omega
      · exact absurd hab.symm (ne_of_injective_sumElim hinj _ _)
      · have := congrArg Fin.val (inl_eq_of_injective_sumElim hinj hab); dsimp at this; omega
      · exact absurd hab (ne_of_injective_sumElim hinj _ _)
      · have := congrArg Fin.val (inl_eq_of_injective_sumElim hinj hab); dsimp at this; ext; omega
    have hseqTail : IsAltVertexSeq R B .blue tailLs := by
      rw [isAltVertexSeq_iff_getElem]
      refine ⟨hne, fun t ht ↦ ?_⟩
      rw [hlen] at ht; simp only [tailLs, List.getElem_ofFn, tailFn]
      by_cases htLast : t + 1 + 1 = 2 * m
      · simp only [show ¬ t + 1 = 2 * m by omega, htLast, show t % 2 = 0 by omega,
          ↓reduceIte, ↓reduceDIte, colorAdj_blue]
        rw [show (⟨t / 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨0, by omega⟩ : Fin m) = ⟨((m - 1) + 1) % m, Nat.mod_lt _ hm⟩ from
            Fin.ext (by dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self])]
        exact hblue ⟨m - 1, by omega⟩
      · have ht0 : ¬ t + 1 = 2 * m := by omega
        by_cases htEven : t % 2 = 0
        · simp only [ht0, htLast, htEven, show ¬ (t + 1) % 2 = 0 by omega,
            ↓reduceIte, ↓reduceDIte, colorAdj_blue]
          rw [show (⟨(t + 1) / 2 + 1, by omega⟩ : Fin m) = ⟨(t / 2 + 1) % m, Nat.mod_lt _ hm⟩ from
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          exact hblue ⟨t / 2, by omega⟩
        · simp only [ht0, htLast, htEven, show (t + 1) % 2 = 0 by omega,
            ↓reduceIte, ↓reduceDIte, AltColor.flip_blue, colorAdj_red]
          rw [show (⟨(t + 1) / 2, by omega⟩ : Fin m) = ⟨t / 2 + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact hred ⟨t / 2 + 1, by omega⟩
    have hf0 : tailFn ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      simp only [tailFn]; split_ifs <;> first | rfl | omega
    have hfm : tailFn ⟨2 * m - 1, by omega⟩ = u ⟨0, by omega⟩ := by
      simp only [tailFn]; split_ifs <;> first | rfl | omega
    have hhead : tailLs.head hne = v ⟨0, by omega⟩ := by
      rw [List.head_eq_getElem]; simpa [tailLs] using hf0
    have hlast : tailLs.getLast hne = u ⟨0, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simpa [tailLs] using hfm
    let q := (walkOfAltSeq .blue tailLs hne hseqTail).copy hhead hlast
    have hqsup : q.support = tailLs := by simp [q, support_walkOfAltSeq]
    have hnotEdge : s(u ⟨0, by omega⟩, v ⟨0, by omega⟩) ∉ q.edges := by
      intro hedge
      obtain ⟨t, ht, heq⟩ := mem_edges_walk_exists_adj_idx q hedge
      have ht' : t + 1 < 2 * m := by rwa [hqsup, hlen] at ht
      have hgt0 : q.support[t] = tailFn ⟨t, by omega⟩ := by simp [hqsup, tailLs]
      have hgt1 : q.support[t + 1] = tailFn ⟨t + 1, by omega⟩ := by simp [hqsup, tailLs]
      rw [hgt0, hgt1, ← hf0, ← hfm, Sym2.eq_iff] at heq
      have hfnInj : Function.Injective tailFn := List.nodup_ofFn.mp hnodup
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have e1 := Fin.val_eq_of_eq (hfnInj h1); have e2 := Fin.val_eq_of_eq (hfnInj h2);
         dsimp at e1 e2; omega)
    let p := Walk.cons (Or.inl (hred ⟨0, by omega⟩)) q
    refine ⟨u ⟨0, by omega⟩, p, .red,
      (Walk.cons_isCycle_iff q _).mpr ⟨Walk.IsPath.mk' (by rw [hqsup]; exact hnodup), hnotEdge⟩,
      ⟨m, by
        have := q.length_support; rw [hqsup, hlen] at this
        simp only [p, Walk.length_cons]; omega⟩, ?_⟩
    simp only [p, Walk.support_cons, hqsup]
    cases htl : tailLs with
    | nil => exact absurd htl hne
    | cons first rest =>
      obtain rfl : first = v ⟨0, by omega⟩ := by simpa [htl] using hhead
      rw [isAltVertexSeq_cons_cons, colorAdj_red, AltColor.flip_red]
      exact ⟨hred ⟨0, by omega⟩, by rw [← htl]; exact hseqTail⟩
  · rintro ⟨w, p, c, hpCyc, heven, hseq⟩
    suffices hredOnly : ∀ {w : V} (q : (R ⊔ B).Walk w w), q.IsCycle → Even q.length →
        IsAltVertexSeq R B .red q.support → HasAltCycle R B by
      cases c with
      | red => exact hredOnly p hpCyc heven hseq
      | blue =>
        obtain ⟨m, hm⟩ := heven
        refine hredOnly p.reverse hpCyc.reverse (by simpa using ⟨m, hm⟩) ?_
        rw [Walk.support_reverse]
        simpa using isAltVertexSeq_reverse_of_odd hseq ⟨m, by rw [Walk.length_support]; omega⟩
    intro w q hqCyc ⟨m, hmLen⟩ hqSeq
    have h3 : 3 ≤ q.length := hqCyc.three_le_length
    have hm : 1 ≤ m := by omega
    have hlenSup : q.support.length = 2 * m + 1 := by rw [Walk.length_support]; omega
    have hinjIdx : ∀ {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m),
        q.support[a]'(by omega) = q.support[b]'(by omega) → a = b := fun {a b} _ _ hab ↦ by
      have : q.support.dropLast.length = 2 * m := by simp [hlenSup]
      exact eq_of_nodup_getElem hqCyc.nodup_dropLast_support (i := a) (j := b)
        (by omega) (by omega) (by simpa [List.getElem_dropLast] using hab)
    have hfirst : q.support[0]'(by omega) = w := by simp
    have hlast : q.support[2 * m]'(by omega) = w := by
      have hgl : q.support.getLast (by intro h; simp [h] at hlenSup) = w := q.getLast_support
      rw [List.getLast_eq_getElem] at hgl
      rwa [getElem_congr_idx q.support (q.support.length - 1) (2 * m)
        (by omega) (by omega)] at hgl
    have ⟨_, hstep⟩ := isAltVertexSeq_iff_getElem.mp hqSeq
    rw [hasAltCycle_iff]
    refine ⟨m, hm, fun i ↦ q.support[2 * i.val]'(by omega),
      fun i ↦ q.support[2 * i.val + 1]'(by omega), ?_,
      fun i ↦ by simpa using hstep (2 * i.val) (by omega), fun i ↦ ?_⟩
    · rintro (i | i) (j | j) hij <;> have := hinjIdx (by omega) (by omega) hij
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    · dsimp only
      have hb := hstep (2 * i.val + 1) (by omega)
      simp only [show (2 * i.val + 1) % 2 = 1 by omega, reduceCtorEq, ↓reduceIte,
        AltColor.flip_red, colorAdj_blue] at hb
      by_cases hi : i.val + 1 < m
      · rwa [getElem_congr_idx q.support (2 * ((i.val + 1) % m)) (2 * i.val + 1 + 1) (by omega)
          (by simp [Nat.mod_eq_of_lt hi]; omega)]
      · rw [getElem_congr_idx q.support (2 * ((i.val + 1) % m)) 0 (by omega)
            (by rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.mul_zero])]
        have heqEnd : q.support[2 * i.val + 1 + 1]'(by omega) = q.support[0]'(by omega) :=
          (getElem_congr_idx q.support (2 * i.val + 1 + 1) (2 * m) (by omega) (by omega)).trans
            (hlast.trans hfirst.symm)
        rwa [← heqEnd]

/-- The canonical red matching on `Fin (2 * x)` is a perfect matching. -/
theorem isPerfectMatching_top_canonRedMatching (x : ℕ) :
    (⊤ : (canonRedMatching x).Subgraph).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; intro u
  refine ⟨⟨2 * (u.val / 2) + (1 - u.val % 2), by omega⟩, ?_, fun w hw ↦ ?_⟩
  · simp only [Subgraph.top_adj, canonRedMatching_adj, ne_eq, Fin.ext_iff]; omega
  · simp only [Subgraph.top_adj, canonRedMatching_adj, ne_eq, Fin.ext_iff] at hw
    ext; dsimp; omega

private noncomputable def redMate {V : Type*} {R : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (u : V) : V :=
  (Subgraph.isPerfectMatching_iff.mp hR u).choose

private theorem redMate_adj {V : Type*} {R : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (u : V) : R.Adj u (redMate hR u) := by
  have h := (Subgraph.isPerfectMatching_iff.mp hR u).choose_spec.1
  dsimp only at h; rwa [Subgraph.top_adj] at h

private theorem adj_iff_eq_redMate {V : Type*} {R : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) {u w : V} : R.Adj u w ↔ w = redMate hR u :=
  ⟨fun h ↦ (Subgraph.isPerfectMatching_iff.mp hR u).choose_spec.2 w (by simpa using h),
   fun h ↦ h ▸ redMate_adj hR u⟩

private theorem redMate_ne {V : Type*} {R : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (u : V) : redMate hR u ≠ u :=
  (redMate_adj hR u).ne.symm

private theorem redMate_involutive {V : Type*} {R : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (u : V) : redMate hR (redMate hR u) = u :=
  ((adj_iff_eq_redMate hR).mp (redMate_adj hR u).symm).symm

/-- Every graph `R` on a finite type of cardinality `2 * x` whose edges form a perfect matching is
isomorphic to `canonRedMatching x`. -/
theorem nonempty_iso_canonRedMatching {V : Type*} [Fintype V] {x : ℕ}
    (hcard : Fintype.card V = 2 * x) {R : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) :
    Nonempty (R ≃g canonRedMatching x) := by
  classical
  let φ : V ≃ Fin (2 * x) := Fintype.equivFinOfCardEq hcard
  let leftSet : Finset V := Finset.univ.filter fun u ↦ (φ u).val < (φ (redMate hR u)).val
  let rightSet : Finset V := Finset.univ.filter fun u ↦ (φ (redMate hR u)).val < (φ u).val
  have hdisjLR : Disjoint leftSet rightSet := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    simp only [leftSet, rightSet, Finset.mem_filter] at h1 h2; omega
  have hunionLR : leftSet ∪ rightSet = Finset.univ := by
    ext u; simp only [Finset.mem_union, leftSet, rightSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have := Fin.val_ne_of_ne (φ.injective.ne (redMate_ne hR u).symm); omega
  have hcardEq : leftSet.card = rightSet.card := by
    have hEq : rightSet = leftSet.image (redMate hR) := by
      ext v
      simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact ⟨fun hv ↦ ⟨redMate hR v, by simpa [redMate_involutive hR] using hv,
        redMate_involutive hR v⟩, fun ⟨u, hu, huv⟩ ↦ by rwa [← huv, redMate_involutive hR]⟩
    rw [hEq, Finset.card_image_of_injective _ fun a b h ↦ by
      simpa [redMate_involutive hR] using congrArg (redMate hR) h]
  have hleftCard : leftSet.card = x := by
    have hsum := Finset.card_union_of_disjoint hdisjLR
    rw [hunionLR, Finset.card_univ, hcard, ← hcardEq] at hsum; omega
  let ψ : {u // u ∈ leftSet} ≃ Fin x := Fintype.equivFinOfCardEq (by simp [hleftCard])
  let g : Fin (2 * x) → V := fun j ↦
    let u := (ψ.symm ⟨j.val / 2, by omega⟩).val
    if j.val % 2 = 0 then u else redMate hR u
  have hgInj : Function.Injective g := by
    intro j₁ j₂ hj; dsimp [g] at hj
    set u₁ := ψ.symm ⟨j₁.val / 2, by omega⟩; set u₂ := ψ.symm ⟨j₂.val / 2, by omega⟩
    have huR : ∀ u : {w // w ∈ leftSet}, redMate hR u.val ∈ rightSet := fun u ↦ by
      have hL := u.property
      simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      rwa [redMate_involutive hR]
    split_ifs at hj
    · have hidx := congrArg Fin.val (ψ.symm.injective (Subtype.ext hj)); dsimp at hidx; ext; omega
    · exact absurd (hj ▸ huR u₂) (Finset.disjoint_left.mp hdisjLR u₁.property)
    · exact absurd (hj.symm ▸ huR u₁) (Finset.disjoint_left.mp hdisjLR u₂.property)
    · have heqV : u₁.val = u₂.val := by
        simpa [redMate_involutive hR] using congrArg (redMate hR) hj
      have hidx := congrArg Fin.val (ψ.symm.injective (Subtype.ext heqV))
      dsimp at hidx; ext; omega
  let e : Fin (2 * x) ≃ V := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgInj, by simp [hcard]⟩)
  refine ⟨({ toEquiv := e, map_rel_iff' := ?_ } : canonRedMatching x ≃g R).symm⟩
  intro j₁ j₂; change R.Adj (g j₁) (g j₂) ↔ (canonRedMatching x).Adj j₁ j₂
  rw [adj_iff_eq_redMate hR, canonRedMatching_adj]
  let mateJ₁ : Fin (2 * x) := ⟨2 * (j₁.val / 2) + (1 - j₁.val % 2), by omega⟩
  have hgMate : redMate hR (g j₁) = g mateJ₁ := by
    dsimp [g, mateJ₁]
    simp only [show (2 * (j₁.val / 2) + (1 - j₁.val % 2)) / 2 = j₁.val / 2 by omega]
    split_ifs <;> first | rfl | exact redMate_involutive hR _ | omega
  rw [hgMate, hgInj.eq_iff]; simp only [mateJ₁, Fin.ext_iff, ne_eq]; omega

private theorem hasAltCycle_comap {V W : Type*} (e : W ≃ V) (R B : SimpleGraph V) :
    HasAltCycle (R.comap e) (B.comap e) ↔ HasAltCycle R B := by
  rw [hasAltCycle_iff, hasAltCycle_iff]
  exact ⟨fun ⟨m, hm, u, v, hinj, hr, hb⟩ ↦
      ⟨m, hm, e ∘ u, e ∘ v, injective_sumElim_comp e.injective hinj, hr, hb⟩,
    fun ⟨m, hm, u, v, hinj, hr, hb⟩ ↦
      ⟨m, hm, e.symm ∘ u, e.symm ∘ v, injective_sumElim_comp e.symm.injective hinj,
        fun i ↦ by simpa using hr i, fun i ↦ by simpa using hb i⟩⟩

private theorem isAltVertexSeq_map_equiv {V W : Type*} (e : W ≃ V) (R B : SimpleGraph V)
    (c : AltColor) (ls : List W) :
    IsAltVertexSeq (R.comap e) (B.comap e) c ls ↔ IsAltVertexSeq R B c (ls.map e) := by
  rw [isAltVertexSeq_iff_getElem, isAltVertexSeq_iff_getElem]
  simp only [ne_eq, List.map_eq_nil_iff, List.length_map, List.getElem_map]
  exact and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ by
    cases (if t % 2 = 0 then c else c.flip) <;> simp [colorAdj_red, colorAdj_blue]

private theorem hasAltPathBlueGe_comap {V W : Type*} (e : W ≃ V) (R B : SimpleGraph V) (k : ℕ) :
    HasAltPathBlueGe (R.comap e) (B.comap e) k ↔ HasAltPathBlueGe R B k := by
  rw [hasAltPathBlueGe_iff, hasAltPathBlueGe_iff]
  refine ⟨fun ⟨c, vs, hnd, hseq, hk⟩ ↦ ⟨c, vs.map e, hnd.map e.injective,
    (isAltVertexSeq_map_equiv e R B c vs).mp hseq, by simpa using hk⟩,
    fun ⟨c, vs, hnd, hseq, hk⟩ ↦ ⟨c, vs.map e.symm, hnd.map e.symm.injective, ?_,
      by simpa using hk⟩⟩
  rw [isAltVertexSeq_map_equiv]; simpa [List.map_map] using hseq

private theorem ncard_edgeSet_comap {V W : Type*} (e : W ≃ V) (B : SimpleGraph V) :
    (B.comap e).edgeSet.ncard = B.edgeSet.ncard := by
  refine Set.BijOn.ncard_eq (f := Sym2.map e) ⟨?_, (Sym2.map.injective e.injective).injOn, ?_⟩
  · intro z hz; induction z using Sym2.ind with | _ a b => simpa using hz
  · intro z hz; induction z using Sym2.ind with
    | _ a b => exact ⟨s(e.symm a, e.symm b), by simpa using hz, by simp⟩

private theorem le_betaAlt_of_valid {k x : ℕ} {B : SimpleGraph (Fin (2 * x))}
    (hdisj : Disjoint (canonRedMatching x) B) (hcyc : ¬ HasAltCycle (canonRedMatching x) B)
    (hpath : ¬ HasAltPathBlueGe (canonRedMatching x) B k) :
    B.edgeSet.ncard ≤ betaAlt k x := by
  rw [betaAlt_def]; exact le_csSup (Set.toFinite _).bddAbove ⟨B, ⟨hdisj, hcyc, hpath⟩, rfl⟩

/-- On any finite vertex set of size `2 * x`, if `R` is a perfect matching disjoint from `B` with
no alternating cycles and no alternating paths of at least `k` blue edges, then `B` has at most
`betaAlt k x` edges. -/
theorem card_edgeSet_le_betaAlt {V : Type*} [Fintype V] {x k : ℕ}
    (hcard : Fintype.card V = 2 * x) {R B : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (hdisj : Disjoint R B)
    (hcyc : ¬ HasAltCycle R B) (hpath : ¬ HasAltPathBlueGe R B k) :
    B.edgeSet.ncard ≤ betaAlt k x := by
  obtain ⟨φ⟩ := nonempty_iso_canonRedMatching hcard hR
  let e : Fin (2 * x) ≃ V := φ.symm.toEquiv
  have hRcomap : R.comap e = canonRedMatching x := by ext a b; exact φ.symm.map_rel_iff
  rw [← ncard_edgeSet_comap e B]
  refine le_betaAlt_of_valid ?_ (by rwa [← hRcomap, hasAltCycle_comap])
    (by rwa [← hRcomap, hasAltPathBlueGe_comap])
  rw [← hRcomap, disjoint_iff_inf_le]; exact fun _ _ ⟨hr, hb⟩ ↦ not_adj_of_disjoint hdisj hr hb

/-! ### Red-Endpoint Extension of Alternating Paths -/

private theorem even_red_to_redEnded {V : Type*} {R B : SimpleGraph V} {ls : List V} {b k : ℕ}
    (hnd : ls.Nodup) (hseq : IsAltVertexSeq R B .red ls) (hlen : ls.length = 2 * (b + 1))
    (hkb : k ≤ b) :
    ∃ u v : Fin (k + 1) → V, Function.Injective (Sum.elim u v) ∧
      (∀ i, R.Adj (u i) (v i)) ∧ (∀ i : Fin k, B.Adj (v i.castSucc) (u i.succ)) := by
  have ⟨_, hstep⟩ := isAltVertexSeq_iff_getElem.mp hseq
  refine ⟨fun i ↦ ls[2 * i.val]'(by omega), fun i ↦ ls[2 * i.val + 1]'(by omega), ?_,
    fun i ↦ by simpa using hstep (2 * i.val) (by omega), fun i ↦ ?_⟩
  · rintro (i | i) (j | j) hij <;> have h := eq_of_nodup_getElem hnd (by omega) (by omega) hij
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · dsimp only
    have hb := hstep (2 * i.val + 1) (by omega)
    simp only [show (2 * i.val + 1) % 2 = 1 by omega, reduceCtorEq, ↓reduceIte, AltColor.flip_red,
      colorAdj_blue] at hb
    rwa [getElem_congr_idx ls (2 * i.succ.val) (2 * i.val + 1 + 1) (by omega)
      (by simp [Fin.val_succ]; omega)]

private theorem redMate_not_mem_even_red {V : Type*} {R B : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) {ls : List V} (hseq : IsAltVertexSeq R B .red ls)
    (heven : Even ls.length) {x : V} (hx : x ∉ ls) : redMate hR x ∉ ls := by
  intro hmem
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨m, hm⟩ := heven
  have ⟨_, hstep⟩ := isAltVertexSeq_iff_getElem.mp hseq
  let base := 2 * (idx / 2)
  have hr : R.Adj (ls[base]'(by omega)) (ls[base + 1]'(by omega)) := by
    simpa [show base % 2 = 0 by omega] using hstep base (by omega)
  by_cases hpar : idx % 2 = 0
  · rw [getElem_congr_idx ls base idx hidx (by omega), hget, adj_iff_eq_redMate hR,
      redMate_involutive hR] at hr; exact hx (hr ▸ List.getElem_mem _)
  · have hr' := hr.symm
    rw [getElem_congr_idx ls (base + 1) idx hidx (by omega), hget, adj_iff_eq_redMate hR,
      redMate_involutive hR] at hr'; exact hx (hr' ▸ List.getElem_mem _)

private theorem prepend_red_to_blue {V : Type*} {R B : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (hcyc : ¬ HasAltCycle R B)
    {vs : List V} (hnd : vs.Nodup) (hseq : IsAltVertexSeq R B .blue vs) :
    ∃ u₀ : V, (u₀ :: vs).Nodup ∧ IsAltVertexSeq R B .red (u₀ :: vs) := by
  cases vs with
  | nil => exact absurd hseq (isAltVertexSeq_nil R B .blue)
  | cons x₀ ys =>
    let u₀ := redMate hR x₀
    refine ⟨u₀, List.nodup_cons.mpr ⟨?_, hnd⟩,
      (isAltVertexSeq_cons_cons R B .red u₀ x₀ ys).mpr
        ⟨(colorAdj_red R B u₀ x₀).mpr (redMate_adj hR x₀).symm, by simpa using hseq⟩⟩
    simp only [List.mem_cons, not_or]; refine ⟨redMate_ne hR x₀, ?_⟩
    by_cases hysNil : ys = []
    · simp [hysNil]
    · have hysPos : 1 ≤ ys.length := List.length_pos_iff.mpr hysNil
      have ⟨hx₀NotYs, hysNd⟩ := List.nodup_cons.mp hnd
      have ⟨hx₀y₀, hysSeq⟩ : B.Adj x₀ (ys[0]'hysPos) ∧ IsAltVertexSeq R B .red ys := by
        cases ys with
        | nil => exact absurd rfl hysNil
        | cons _ _ =>
          simpa [isAltVertexSeq_cons_cons, colorAdj_blue, AltColor.flip_blue] using hseq
      rcases Nat.even_or_odd ys.length with heven | ⟨m, hodd⟩
      · exact redMate_not_mem_even_red hR hysSeq heven hx₀NotYs
      · cases m with
        | zero =>
          intro hu₀Mem; obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hu₀Mem
          obtain rfl : j = 0 := by omega
          exact not_both_adj_of_not_hasAltCycle hcyc ((adj_iff_eq_redMate hR).mpr hjEq) hx₀y₀
        | succ m' =>
          have hdlLen : ys.dropLast.length = 2 * (m' + 1) := by simp [hodd]
          have ⟨_, hysStep⟩ := isAltVertexSeq_iff_getElem.mp hysSeq
          have hdlSeq : IsAltVertexSeq R B .red ys.dropLast :=
            isAltVertexSeq_iff_getElem.mpr ⟨by intro h; simp [h] at hdlLen,
              fun t ht ↦ by simp only [List.getElem_dropLast]; exact hysStep t (by omega)⟩
          have hu₀NotDl := redMate_not_mem_even_red hR hdlSeq ⟨m' + 1, by omega⟩
            (fun h ↦ hx₀NotYs (List.dropLast_subset _ h))
          intro hu₀Mem; obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hu₀Mem
          by_cases hjLt : j < 2 * (m' + 1)
          · have hmemDl : ys.dropLast[j]'(by omega) ∈ ys.dropLast := List.getElem_mem _
            rw [List.getElem_dropLast, hjEq] at hmemDl; exact hu₀NotDl hmemDl
          · obtain rfl : j = 2 * (m' + 1) := by omega
            apply hcyc; rw [hasAltCycle_iff]
            let cycU : Fin (m' + 2) → V := fun i ↦ ys[2 * i.val]'(by omega)
            let cycV : Fin (m' + 2) → V := fun i ↦
              if h : i.val < m' + 1 then ys[2 * i.val + 1]'(by omega) else x₀
            refine ⟨m' + 2, by omega, cycU, cycV, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
            · rintro (a | a) (b | b) hab
              · exact congrArg Sum.inl (Fin.ext (by
                  have := eq_of_nodup_getElem hysNd (by omega) (by omega) hab; omega))
              · exfalso; dsimp [cycU, cycV] at hab; split_ifs at hab
                · have := eq_of_nodup_getElem hysNd (by omega) (by omega) hab; omega
                · exact hx₀NotYs (hab ▸ List.getElem_mem _)
              · exfalso; dsimp [cycU, cycV] at hab; split_ifs at hab
                · have := eq_of_nodup_getElem hysNd (by omega) (by omega) hab; omega
                · exact hx₀NotYs (hab.symm ▸ List.getElem_mem _)
              · dsimp [cycV] at hab; split_ifs at hab
                · exact congrArg Sum.inr (Fin.ext (by
                    have := eq_of_nodup_getElem hysNd (by omega) (by omega) hab; omega))
                · exact absurd (hab ▸ List.getElem_mem _) hx₀NotYs
                · exact absurd (hab.symm ▸ List.getElem_mem _) hx₀NotYs
                · exact congrArg Sum.inr (Fin.ext (by omega))
            · dsimp [cycU, cycV]; split_ifs with hi
              · simpa using hysStep (2 * i.val) (by omega)
              · rw [getElem_congr_idx ys (2 * i.val) (2 * (m' + 1)) (by omega) (by omega), hjEq]
                exact (redMate_adj hR x₀).symm
            · dsimp [cycU, cycV]; split_ifs with hi
              · have hb := hysStep (2 * i.val + 1) (by omega)
                simp only [show (2 * i.val + 1) % 2 = 1 by omega, reduceCtorEq, ↓reduceIte,
                  AltColor.flip_red, colorAdj_blue] at hb
                rwa [getElem_congr_idx ys (2 * ((i.val + 1) % (m' + 2))) (2 * i.val + 1 + 1)
                  (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
              · rw [getElem_congr_idx ys (2 * ((i.val + 1) % (m' + 2))) 0 hysPos (by
                  rw [show i.val + 1 = m' + 2 by omega, Nat.mod_self, Nat.mul_zero])]
                exact hx₀y₀

/-- When `R` is a perfect matching and `(R, B)` has no alternating cycles, an alternating path
with at least `k` blue edges exists if and only if there exists a red-ended alternating path of
`k + 1` red edges and `k` blue edges. -/
theorem hasAltPathBlueGe_iff_exists_red_ended {V : Type*} {R B : SimpleGraph V}
    (hR : (⊤ : R.Subgraph).IsPerfectMatching) (hcyc : ¬ HasAltCycle R B) {k : ℕ} :
    HasAltPathBlueGe R B k ↔
      ∃ u v : Fin (k + 1) → V,
        Function.Injective (Sum.elim u v) ∧
        (∀ i : Fin (k + 1), R.Adj (u i) (v i)) ∧
        (∀ i : Fin k, B.Adj (v i.castSucc) (u i.succ)) := by
  constructor
  · rw [hasAltPathBlueGe_iff]; rintro ⟨c, vs, hnd, hseq, hk⟩
    suffices hred : ∃ ws : List V, ws.Nodup ∧ IsAltVertexSeq R B .red ws ∧
        k ≤ blueEdgeCount .red ws.length by
      obtain ⟨ws, hwsNd, hwsSeq, hwsK⟩ := hred
      have hwsPos : 1 ≤ ws.length :=
        List.length_pos_iff.mpr fun h ↦ isAltVertexSeq_nil R B .red (h ▸ hwsSeq)
      rw [blueEdgeCount_red] at hwsK
      rcases Nat.even_or_odd ws.length with ⟨m, hm⟩ | ⟨b, hb⟩
      · exact even_red_to_redEnded hwsNd hwsSeq (b := m - 1) (by omega) (by omega)
      · obtain ⟨u₀, hextNd, hextSeq⟩ := prepend_red_to_blue hR hcyc (List.nodup_reverse.mpr hwsNd)
          (by simpa using isAltVertexSeq_reverse_of_odd hwsSeq ⟨b, hb⟩)
        exact even_red_to_redEnded hextNd hextSeq (b := b) (by simp [hb]; omega) (by omega)
    cases c with
    | red => exact ⟨vs, hnd, hseq, hk⟩
    | blue =>
      obtain ⟨u₀, hnd', hseq'⟩ := prepend_red_to_blue hR hcyc hnd hseq
      exact ⟨u₀ :: vs, hnd', hseq', by simp at hk ⊢; omega⟩
  · rintro ⟨u, v, hinj, hred, hblue⟩; rw [hasAltPathBlueGe_iff]
    exact ⟨.red, redEndedSeq u v, nodup_redEndedSeq hinj, isAltVertexSeq_redEndedSeq hred hblue,
      by simp; omega⟩

/-! ### Extremal Lower-Bound Construction -/

private def pairBucket (k x : ℕ) (u : Fin (2 * x)) : ℕ :=
  ((u.val / 2) % k) / 2

private def extremalBlueGraph (k x : ℕ) : SimpleGraph (Fin (2 * x)) where
  Adj u v :=
    u ≠ v ∧
      ((u.val % 2 = 0 ∧ v.val % 2 = 0 ∧ ¬ (pairBucket k x u = k / 2 ∧ pairBucket k x v = k / 2)) ∨
       (u.val % 2 = 1 ∧ v.val % 2 = 0 ∧ pairBucket k x v < pairBucket k x u) ∨
       (u.val % 2 = 0 ∧ v.val % 2 = 1 ∧ pairBucket k x u < pairBucket k x v))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, fun ⟨a, b⟩ ↦ h3 ⟨b, a⟩⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem disjoint_extremalBlueGraph (k x : ℕ) :
    Disjoint (canonRedMatching x) (extremalBlueGraph k x) := by
  rw [disjoint_iff_inf_le]
  intro u v ⟨hr, _, hb⟩
  rw [canonRedMatching_adj] at hr
  have := Fin.val_ne_of_ne hr.2
  have : pairBucket k x u = pairBucket k x v := by simp [pairBucket, hr.1]
  rcases hb with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private def altPsi (k x : ℕ) (v : Fin (2 * x)) : ℕ :=
  if v.val % 2 = 0 then pairBucket k x v else k - 1 - pairBucket k x v

private theorem altPsi_lt_k {k x : ℕ} (hk : 1 ≤ k) (v : Fin (2 * x)) : altPsi k x v < k := by
  have := Nat.mod_lt (v.val / 2) hk
  have : pairBucket k x v = ((v.val / 2) % k) / 2 := rfl
  dsimp [altPsi]; split_ifs <;> omega

private theorem altPsi_strict_step {k x : ℕ} (hk : 1 ≤ k) {v u' v' : Fin (2 * x)}
    (hr' : (canonRedMatching x).Adj u' v') (hb : (extremalBlueGraph k x).Adj v u') :
    altPsi k x v < altPsi k x v' := by
  rw [canonRedMatching_adj] at hr'
  have := Fin.val_ne_of_ne hr'.2
  have hbktEq : pairBucket k x u' = pairBucket k x v' := by simp [pairBucket, hr'.1]
  have := Nat.mod_lt (v.val / 2) hk; have := Nat.mod_lt (u'.val / 2) hk
  have : pairBucket k x v = ((v.val / 2) % k) / 2 := rfl
  have : pairBucket k x u' = ((u'.val / 2) % k) / 2 := rfl
  dsimp [altPsi]
  rcases hb.2 with ⟨hv0, hu'0, hnotTop⟩ | ⟨hv1, hu'0, hlt⟩ | ⟨hv0, hu'1, hlt⟩
  · simp only [hv0, show ¬ v'.val % 2 = 0 by omega, ↓reduceIte, ← hbktEq]; omega
  · simp only [show ¬ v.val % 2 = 0 by omega, show ¬ v'.val % 2 = 0 by omega,
      ↓reduceIte, ← hbktEq]
    omega
  · simp only [hv0, show v'.val % 2 = 0 by omega, ↓reduceIte, ← hbktEq]; exact hlt

private theorem not_hasAltCycle_extremalBlueGraph {k x : ℕ} (hk : 1 ≤ k) :
    ¬ HasAltCycle (canonRedMatching x) (extremalBlueGraph k x) := by
  rw [hasAltCycle_iff]
  rintro ⟨m, hm, u, v, _, hred, hblue⟩
  have hiter : ∀ t : ℕ, altPsi k x (v ⟨0, hm⟩) + t ≤ altPsi k x (v ⟨t % m, Nat.mod_lt _ hm⟩) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      let idx : Fin m := ⟨t % m, Nat.mod_lt _ hm⟩
      let nextIdx : Fin m := ⟨(idx.val + 1) % m, Nat.mod_lt _ hm⟩
      have hstep := altPsi_strict_step hk (hred nextIdx) (hblue idx)
      have hmod : nextIdx = ⟨(t + 1) % m, Nat.mod_lt _ hm⟩ := by
        ext; dsimp [nextIdx, idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      dsimp only [idx] at hstep; rw [hmod] at hstep; omega
  have hmStep := hiter m; simp only [Nat.mod_self] at hmStep; omega

private theorem not_hasAltPathBlueGe_extremalBlueGraph {k x : ℕ} (hk : 1 ≤ k) :
    ¬ HasAltPathBlueGe (canonRedMatching x) (extremalBlueGraph k x) k := by
  rw [hasAltPathBlueGe_iff_exists_red_ended (isPerfectMatching_top_canonRedMatching x)
    (not_hasAltCycle_extremalBlueGraph hk)]
  rintro ⟨u, v, _, hred, hblue⟩
  have hle : ∀ t : ℕ, (ht : t ≤ k) → t ≤ altPsi k x (v ⟨t, by omega⟩) := by
    intro t ht; induction t with
    | zero => omega
    | succ t ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega))
        (altPsi_strict_step hk (hred ⟨t + 1, by omega⟩) (hblue ⟨t, by omega⟩))
  have := hle k le_rfl; have := altPsi_lt_k hk (v ⟨k, by omega⟩); omega

private noncomputable def adjPairs {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Finset (W × W) := by classical exact Finset.univ.filter fun p ↦ G.Adj p.1 p.2

private theorem mem_adjPairs {W : Type*} [Fintype W] {G : SimpleGraph W} {p : W × W} :
    p ∈ adjPairs G ↔ G.Adj p.1 p.2 := by classical simp [adjPairs]

private theorem card_adjPairs_eq_twice_ncard_edgeSet {W : Type*} [Fintype W] (G : SimpleGraph W) :
    (adjPairs G).card = 2 * G.edgeSet.ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  have hbij : adjPairs G =
      Finset.univ.biUnion fun u ↦ (G.neighborFinset u).image fun v ↦ (u, v) := by
    ext ⟨u, v⟩; simp [mem_adjPairs, mem_neighborFinset]
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
      G.card_neighborFinset_eq_degree]
  · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro _ hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
    exact hne (Prod.mk.inj h2).1.symm

private def templatePairs (k : ℕ) : Finset ((Fin k × Bool) × (Fin k × Bool)) :=
  Finset.univ.filter fun p ↦
    (p.1.2 = false ∧ p.2.2 = false ∧ ¬ (p.1.1.val / 2 = k / 2 ∧ p.2.1.val / 2 = k / 2)) ∨
    (p.1.2 = true ∧ p.2.2 = false ∧ p.2.1.val / 2 < p.1.1.val / 2) ∨
    (p.1.2 = false ∧ p.2.2 = true ∧ p.1.1.val / 2 < p.2.1.val / 2)

private theorem card_templatePairs {k : ℕ} (hk : 1 ≤ k) :
    (templatePairs k).card = 2 * k * (k - 1) := by
  let sLL : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p ↦ ¬ (p.1.val / 2 = k / 2 ∧ p.2.val / 2 = k / 2)
  let sRL : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.2.val / 2 < p.1.val / 2
  let sLR : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1.val / 2 < p.2.val / 2
  let sEQ : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1.val / 2 = p.2.val / 2
  have hsplit : (templatePairs k).card = sLL.card + sRL.card + sLR.card := by
    let fPair (b₁ b₂ : Bool) (p : Fin k × Fin k) : (Fin k × Bool) × (Fin k × Bool) :=
      ((p.1, b₁), (p.2, b₂))
    have hinjPair : ∀ b₁ b₂, Function.Injective (fPair b₁ b₂) := fun _ _ _ _ h ↦
      Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).1
    have hEqU : templatePairs k =
        sLL.image (fPair false false) ∪ sRL.image (fPair true false) ∪
          sLR.image (fPair false true) := by
      ext ⟨⟨a, b₁⟩, ⟨c, b₂⟩⟩; cases b₁ <;> cases b₂ <;> simp [templatePairs, sLL, sRL, sLR, fPair]
    have hd1 : Disjoint (sLL.image (fPair false false)) (sRL.image (fPair true false)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        simp [fPair] at h
    have hd2 : Disjoint (sLL.image (fPair false false) ∪ sRL.image (fPair true false))
        (sLR.image (fPair false true)) := Finset.disjoint_left.mpr fun _ hmem h2 ↦ by
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp hmem with h1 | h1 <;>
        (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; simp [fPair] at h)
    rw [hEqU, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (hinjPair _ _),
      Finset.card_image_of_injective _ (hinjPair _ _),
      Finset.card_image_of_injective _ (hinjPair _ _)]
  have htrich : sRL.card + sLR.card + sEQ.card = k * k := by
    have hd1 : Disjoint sRL sLR := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [sRL, sLR, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (sRL ∪ sLR) sEQ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_union, sRL, sLR, sEQ, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have huniv : sRL ∪ sLR ∪ sEQ = Finset.univ := by
      ext p; simp only [Finset.mem_union, sRL, sLR, sEQ, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have hc := Finset.card_union_of_disjoint hd2
    rw [Finset.card_union_of_disjoint hd1, huniv, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hc; exact hc.symm
  let eqBox : Finset (Fin (k / 2) × Bool × Bool) := Finset.univ
  let eqFn : Fin (k / 2) × Bool × Bool → Fin k × Fin k := fun q ↦
    (⟨2 * q.1.val + q.2.1.toNat, by have := q.1.isLt; cases q.2.1 <;> simp <;> omega⟩,
     ⟨2 * q.1.val + q.2.2.toNat, by have := q.1.isLt; cases q.2.2 <;> simp <;> omega⟩)
  have heqFnInj : Function.Injective eqFn := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h; injection h with h1 h2
    have v1 := Fin.val_eq_of_eq h1; have v2 := Fin.val_eq_of_eq h2; dsimp at v1 v2
    obtain rfl : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at v1 <;> first | rfl | omega
    obtain rfl : c₁ = c₂ := by cases c₁ <;> cases c₂ <;> simp at v2 <;> first | rfl | omega
    exact Prod.ext (Fin.ext (by cases b₁ <;> simp at v1 <;> omega)) rfl
  have hmulSub : 2 * k * (k - 1) + 2 * k = 2 * (k * k) := by
    rw [Nat.mul_sub_left_distrib, mul_one, mul_assoc]
    have := Nat.mul_le_mul_left 2 (show k ≤ k * k by nlinarith); omega
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hsLL : sLL.card = k * k := by
      have : sLL = Finset.univ := by
        ext p; simp only [sLL, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := p.1.isLt; omega
      rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hsEQ : sEQ.card = 2 * k := by
      have : sEQ = eqBox.image eqFn := by
        ext ⟨p₁, p₂⟩
        simp only [sEQ, Finset.mem_filter, Finset.mem_univ, true_and, eqBox, Finset.mem_image,
          eqFn, Prod.mk.injEq, Fin.ext_iff]
        refine ⟨fun hdiv ↦ ⟨(⟨p₁.val / 2, by have := p₁.isLt; omega⟩, decide (p₁.val % 2 = 1),
          decide (p₂.val % 2 = 1)), ?_⟩, fun ⟨⟨a, b₁, b₂⟩, ha, hb⟩ ↦ ?_⟩
        · by_cases hp1 : p₁.val % 2 = 1 <;> by_cases hp2 : p₂.val % 2 = 1 <;> simp [hp1, hp2] <;>
            omega
        · cases b₁ <;> cases b₂ <;> simp at ha hb <;> omega
      rw [this, Finset.card_image_of_injective _ heqFnInj, Finset.card_univ]
      simp [Fintype.card_prod]; omega
    nlinarith
  · let topPt : Fin k × Fin k := (⟨2 * m, by omega⟩, ⟨2 * m, by omega⟩)
    have hsLL : sLL.card + 1 = k * k := by
      have : sLL = Finset.univ.erase topPt := by
        ext ⟨p₁, p₂⟩
        simp +zetaDelta only [Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_erase, ne_eq, Prod.mk.injEq, Fin.ext_iff]
        have := p₁.isLt; have := p₂.isLt; omega
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      have : 1 ≤ k * k := by nlinarith
      omega
    have hsEQ : sEQ.card + 1 = 2 * k := by
      have hnotMem : topPt ∉ eqBox.image eqFn := by
        simp +zetaDelta only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
          Fin.ext_iff]
        rintro ⟨⟨a, b₁, _⟩, h1, _⟩; have := a.isLt; cases b₁ <;> simp at h1 <;> omega
      have : sEQ = insert topPt (eqBox.image eqFn) := by
        ext ⟨p₁, p₂⟩
        simp +zetaDelta only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Prod.mk.injEq, Fin.ext_iff]
        refine ⟨fun hdiv ↦ ?_, ?_⟩
        · by_cases htop : p₁.val / 2 = m
          · left; have := p₁.isLt; have := p₂.isLt; omega
          · right; refine ⟨(⟨p₁.val / 2, by have := p₁.isLt; omega⟩, decide (p₁.val % 2 = 1),
              decide (p₂.val % 2 = 1)), ?_⟩
            by_cases hp1 : p₁.val % 2 = 1 <;> by_cases hp2 : p₂.val % 2 = 1 <;>
              simp [hp1, hp2] <;> omega
        · rintro (⟨h1, h2⟩ | ⟨⟨a, b₁, b₂⟩, h1, h2⟩)
          · omega
          · cases b₁ <;> cases b₂ <;> simp at h1 h2 <;> omega
      rw [this, Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ heqFnInj,
        Finset.card_univ]; simp [Fintype.card_prod]; omega
    nlinarith

private theorem lower_bound_extremalBlueGraph {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (1 - 1 / (k : ℝ)) * (x : ℝ) ^ 2 - 3 * (k : ℝ) * (x : ℝ) ≤ (betaAlt k x : ℝ) := by
  classical
  let q := x / k
  have hqkLe : q * k ≤ x := Nat.div_mul_le_self x k
  let vEmb : Fin q × Fin k × Bool → Fin (2 * x) := fun p ↦
    ⟨2 * (p.1.val * k + p.2.1.val) + p.2.2.toNat, by
      have := Nat.mul_le_mul_right k p.1.isLt; have := p.2.1.isLt
      cases p.2.2 <;> simp <;> nlinarith⟩
  have hvEmbInj : Function.Injective vEmb := by
    rintro ⟨m₁, s₁, b₁⟩ ⟨m₂, s₂, b₂⟩ h
    have hv := Fin.val_eq_of_eq h; dsimp [vEmb] at hv
    obtain rfl : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hv <;> first | rfl | omega
    have hms : m₁.val * k + s₁.val = m₂.val * k + s₂.val := by cases b₁ <;> simp at hv <;> omega
    have hdiv : ∀ (m : Fin q) (s : Fin k), (m.val * k + s.val) / k = m.val := fun m s ↦ by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt s.isLt, add_zero]
    have hmEq : m₁.val = m₂.val := by rw [← hdiv m₁ s₁, hms, hdiv m₂ s₂]
    exact Prod.ext (Fin.ext hmEq)
      (Prod.ext (Fin.ext (Nat.add_left_cancel (hmEq ▸ hms))) rfl)
  let pairFn : ((Fin q × Fin q) × ((Fin k × Bool) × (Fin k × Bool))) →
      Fin (2 * x) × Fin (2 * x) :=
    fun p ↦ (vEmb (p.1.1, p.2.1.1, p.2.1.2), vEmb (p.1.2, p.2.2.1, p.2.2.2))
  have hpairFnInj : Function.Injective pairFn := by
    rintro ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h
    injection h with h1 h2; have := hvEmbInj h1; have := hvEmbInj h2; simp_all
  let src := (Finset.univ : Finset (Fin q)).offDiag ×ˢ templatePairs k
  let B := extremalBlueGraph k x
  have hsub : src.image pairFn ⊆ adjPairs B := by
    intro p hp
    simp only [src, Finset.mem_image, Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨⟨m₁, m₂⟩, ⟨⟨s₁, b₁⟩, ⟨s₂, b₂⟩⟩⟩, ⟨hmNe, htmpl⟩, rfl⟩ := hp
    simp only [mem_adjPairs, pairFn]
    have hbkt : ∀ (m : Fin q) (s : Fin k) (b : Bool),
        pairBucket k x (vEmb (m, s, b)) = s.val / 2 := fun m s b ↦ by
      dsimp [pairBucket, vEmb]
      have hdiv2 : (2 * (m.val * k + s.val) + b.toNat) / 2 = m.val * k + s.val := by
        cases b <;> simp; omega
      rw [hdiv2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    have hpar : ∀ (m : Fin q) (s : Fin k) (b : Bool), (vEmb (m, s, b)).val % 2 = b.toNat :=
      fun m s b ↦ by dsimp [vEmb]; cases b <;> simp
    simp only [templatePairs, Finset.mem_filter, Finset.mem_univ, true_and] at htmpl
    refine ⟨fun h ↦ hmNe (congrArg Prod.fst (hvEmbInj h)), ?_⟩
    rw [hpar, hpar, hbkt, hbkt]
    rcases htmpl with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · exact Or.inl ⟨rfl, rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)
  have hcardLe := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hpairFnInj, card_adjPairs_eq_twice_ncard_edgeSet B]
    at hcardLe
  simp only [src, Finset.card_product, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    ← Nat.mul_sub_one, card_templatePairs hk] at hcardLe
  have hcast : ((k * (k - 1) * (q * (q - 1)) : ℕ) : ℝ) ≤ (betaAlt k x : ℝ) := by
    exact_mod_cast (by nlinarith : k * (k - 1) * (q * (q - 1)) ≤ B.edgeSet.ncard).trans
      (le_betaAlt_of_valid (disjoint_extremalBlueGraph k x)
        (not_hasAltCycle_extremalBlueGraph hk) (not_hasAltPathBlueGe_extremalBlueGraph hk))
  have hqq : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ 2 - (q : ℝ) := by
    cases q with | zero => simp | succ q' => push_cast; ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, hqq, Nat.cast_one] at hcast
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have : (q : ℝ) * (k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hqkLe
  have : (x : ℝ) - (k : ℝ) ≤ (q : ℝ) * (k : ℝ) := by
    have : x < (q + 1) * k := by
      dsimp [q]; have := Nat.div_add_mod x k; have := Nat.mod_lt x hk; nlinarith
    have : (x : ℝ) < ((q : ℝ) + 1) * (k : ℝ) := by exact_mod_cast this
    linarith
  by_cases hxk : (x : ℝ) ≤ (k : ℝ)
  · have : (0 : ℝ) ≤ (betaAlt k x : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    have : (x : ℝ) ^ 2 ≤ (k : ℝ) * (x : ℝ) := by nlinarith
    nlinarith
  · push Not at hxk
    have hmul : ((k : ℝ) - 1) / (k : ℝ) * ((x : ℝ) - (k : ℝ)) ^ 2 ≤
        ((k : ℝ) - 1) / (k : ℝ) * ((q : ℝ) * (k : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [show ((k : ℝ) - 1) / (k : ℝ) * ((q : ℝ) * (k : ℝ)) ^ 2 =
        (k : ℝ) * ((k : ℝ) - 1) * (q : ℝ) ^ 2 by field_simp,
      show ((k : ℝ) - 1) / (k : ℝ) * ((x : ℝ) - (k : ℝ)) ^ 2 =
        (1 - 1 / (k : ℝ)) * (x : ℝ) ^ 2 - 2 * ((k : ℝ) - 1) * (x : ℝ) +
          (k : ℝ) * ((k : ℝ) - 1) by field_simp; ring] at hmul
    nlinarith

/-! ### Base Cases, Maximal Endpoint Degrees, and Inductive Upper Bound -/

/-- On zero vertices (`x = 0`), `betaAlt k 0 = 0` for every `k`. -/
@[simp]
theorem betaAlt_zero_right (k : ℕ) : betaAlt k 0 = 0 := by
  rw [betaAlt_def]; refine Nat.eq_zero_of_le_zero (nat_sSup_le ?_)
  rintro _ ⟨B, -, rfl⟩
  have hempty : B.edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ u _ => exact Fin.elim0 u
  simp [hempty]

/-- When `k = 1`, no blue edges can be added without creating a 1-edge blue alternating path, so
`betaAlt 1 x = 0`. -/
@[simp]
theorem betaAlt_one (x : ℕ) : betaAlt 1 x = 0 := by
  rw [betaAlt_def]; refine Nat.eq_zero_of_le_zero (nat_sSup_le ?_)
  rintro _ ⟨B, ⟨-, -, hpath⟩, rfl⟩
  have hempty : B.edgeSet = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet]; intro huv; apply hpath; rw [hasAltPathBlueGe_iff]
      exact ⟨.blue, [u, v], by simp [huv.ne], by simp [huv], by simp⟩
  simp [hempty]

private theorem endpoint_degree_le_of_maximal {V : Type*} [Fintype V]
    {R B : SimpleGraph V} [DecidableRel B.Adj]
    (hcyc : ¬ HasAltCycle R B) {s : ℕ} (hpath : ¬ HasAltPathBlueGe R B (s + 1))
    {u v : Fin (s + 1) → V}
    (hinj : Function.Injective (Sum.elim u v))
    (hred : ∀ i : Fin (s + 1), R.Adj (u i) (v i))
    (hblue : ∀ i : Fin s, B.Adj (v i.castSucc) (u i.succ)) :
    B.degree (u 0) ≤ s ∧ B.degree (v (Fin.last s)) ≤ s := by
  classical
  have hleft : ∀ {u' v' : Fin (s + 1) → V},
      Function.Injective (Sum.elim u' v') → (∀ i, R.Adj (u' i) (v' i)) →
      (∀ i : Fin s, B.Adj (v' i.castSucc) (u' i.succ)) → B.degree (u' 0) ≤ s := by
    intro u' v' hinj' hred' hblue'
    have hsub : B.neighborFinset (u' 0) ⊆ Finset.univ.image fun i : Fin s ↦ u' i.succ := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hwMem : w ∈ redEndedSeq u' v' := by
        by_contra hwNot; apply hpath; rw [hasAltPathBlueGe_iff]
        refine ⟨.blue, w :: redEndedSeq u' v',
          List.nodup_cons.mpr ⟨hwNot, nodup_redEndedSeq hinj'⟩, ?_, by simp; omega⟩
        have hseq := isAltVertexSeq_redEndedSeq (B := B) hred' hblue'
        cases hls : redEndedSeq u' v' with
        | nil => have := length_redEndedSeq u' v'; simp [hls] at this
        | cons first rest =>
          have h0 : (redEndedSeq u' v')[0]'(by simp) = u' 0 := by simp [redEndedSeq]
          obtain rfl : first = u' 0 := by simpa [hls] using h0
          rw [isAltVertexSeq_cons_cons, colorAdj_blue, AltColor.flip_blue]
          exact ⟨hw.symm, hls ▸ hseq⟩
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hwMem
      rw [length_redEndedSeq] at hj; simp only [redEndedSeq, List.getElem_ofFn] at hjEq
      split_ifs at hjEq with hjEven
      · by_cases hj0 : j / 2 = 0
        · rw [show (⟨j / 2, by omega⟩ : Fin (s + 1)) = 0 from Fin.ext hj0] at hjEq
          exact absurd hjEq hw.ne
        · refine Finset.mem_image.mpr ⟨⟨j / 2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [← hjEq]; exact congrArg u' (Fin.ext (by dsimp; omega))
      · exfalso
        by_cases hj0 : j / 2 = 0
        · have hv0 : v' 0 = w := by rw [← hjEq]; exact congrArg v' (Fin.ext hj0.symm)
          exact not_both_adj_of_not_hasAltCycle hcyc (hred' 0) (hv0 ▸ hw)
        · apply hcyc; rw [hasAltCycle_iff]
          let m := j / 2 + 1
          refine ⟨m, by omega, fun i ↦ u' ⟨i.val, by omega⟩, fun i ↦ v' ⟨i.val, by omega⟩, by
            rintro (a | a) (b | b) h
            · have hv := Fin.val_eq_of_eq (inl_eq_of_injective_sumElim hinj' h)
              exact congrArg Sum.inl (Fin.ext hv)
            · exact absurd h (ne_of_injective_sumElim hinj' _ _)
            · exact absurd h.symm (ne_of_injective_sumElim hinj' _ _)
            · have hv := Fin.val_eq_of_eq (inr_eq_of_injective_sumElim hinj' h)
              exact congrArg Sum.inr (Fin.ext hv),
            fun i ↦ hred' ⟨i.val, by omega⟩, fun i ↦ ?_⟩
          dsimp only
          suffices ∀ idx : Fin (s + 1), idx.val = (i.val + 1) % m →
              B.Adj (v' ⟨i.val, by omega⟩) (u' idx) from this _ rfl
          intro idx hidx
          by_cases hi : i.val + 1 < m
          · rw [show idx = (⟨i.val, by omega⟩ : Fin s).succ from
              Fin.ext (by dsimp; rw [hidx, Nat.mod_eq_of_lt hi])]
            exact hblue' ⟨i.val, by omega⟩
          · have h0 : idx = 0 :=
              Fin.ext (by dsimp; rw [hidx, show i.val + 1 = m by omega, Nat.mod_self])
            have hvi : v' ⟨i.val, by omega⟩ = w := by
              rw [← hjEq]; exact congrArg v' (Fin.ext (by dsimp; omega))
            rw [h0, hvi]; exact hw.symm
    rw [← B.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  refine ⟨hleft hinj hred hblue, ?_⟩
  let uRev : Fin (s + 1) → V := fun i ↦ v i.rev
  let vRev : Fin (s + 1) → V := fun i ↦ u i.rev
  have hinjRev : Function.Injective (Sum.elim uRev vRev) := by
    rintro (a | a) (b | b) hab <;> dsimp [uRev, vRev] at hab
    · exact congrArg Sum.inl (Fin.rev_injective (inr_eq_of_injective_sumElim hinj hab))
    · exact absurd hab.symm (ne_of_injective_sumElim hinj _ _)
    · exact absurd hab (ne_of_injective_sumElim hinj _ _)
    · exact congrArg Sum.inr (Fin.rev_injective (inl_eq_of_injective_sumElim hinj hab))
  have h0 : uRev 0 = v (Fin.last s) := by simp [uRev]
  rw [← h0]
  refine hleft hinjRev (fun i ↦ (hred i.rev).symm) fun i ↦ ?_
  dsimp [uRev, vRev]; rw [Fin.rev_castSucc, Fin.rev_succ]; exact (hblue i.rev).symm

private noncomputable def badPairs {x : ℕ} (m : ℕ) (B : SimpleGraph (Fin (2 * x))) :
    Finset (Fin x) := by
  classical exact Finset.univ.filter fun i ↦
    B.degree ⟨2 * i.val, by omega⟩ ≤ m ∨ B.degree ⟨2 * i.val + 1, by omega⟩ ≤ m

private noncomputable def goodVerts {x : ℕ} (m : ℕ) (B : SimpleGraph (Fin (2 * x))) :
    Finset (Fin (2 * x)) :=
  Finset.univ.filter fun u ↦ ⟨u.val / 2, by omega⟩ ∉ badPairs m B

private theorem card_goodVerts {x : ℕ} (m : ℕ) (B : SimpleGraph (Fin (2 * x))) :
    (goodVerts m B).card = 2 * (x - (badPairs m B).card) := by
  let gp : Finset (Fin x) := (badPairs m B)ᶜ
  have hgpCard : gp.card = x - (badPairs m B).card := by rw [Finset.card_compl, Fintype.card_fin]
  let gFn : Fin x × Bool → Fin (2 * x) :=
    fun ⟨i, b⟩ ↦ ⟨2 * i.val + b.toNat, by cases b <;> simp; omega⟩
  have hgFnInj : Function.Injective gFn := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hv := Fin.val_eq_of_eq h; dsimp [gFn] at hv
    obtain rfl : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hv <;> first | rfl | omega
    exact Prod.ext (Fin.ext (by cases b₁ <;> simp at hv <;> omega)) rfl
  have hEq : goodVerts m B = (gp ×ˢ (Finset.univ : Finset Bool)).image gFn := by
    ext u
    simp only [goodVerts, gp, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Finset.mem_image, Finset.mem_product, gFn, Fin.ext_iff]
    refine ⟨fun hu ↦ ⟨(⟨u.val / 2, by omega⟩, decide (u.val % 2 = 1)), hu, ?_⟩, ?_⟩
    · by_cases h1 : u.val % 2 = 1
      · simp [h1]; omega
      · simp [h1]; omega
    · rintro ⟨⟨i, b⟩, hi, hub⟩
      have hdiv : u.val / 2 = i.val := by cases b <;> simp at hub <;> omega
      rwa [show (⟨u.val / 2, by omega⟩ : Fin x) = i from Fin.ext hdiv]
  rw [hEq, Finset.card_image_of_injective _ hgFnInj, Finset.card_product, hgpCard,
    Finset.card_univ, Fintype.card_bool]; ring

private theorem edge_partition_bound {x : ℕ} (m : ℕ) (B : SimpleGraph (Fin (2 * x))) :
    B.edgeSet.ncard ≤
      (B.induce (goodVerts m B : Set (Fin (2 * x)))).edgeSet.ncard +
        (badPairs m B).card * m + (badPairs m B).card.choose 2 +
        2 * (badPairs m B).card * (x - (badPairs m B).card) := by
  classical
  let bp := badPairs m B
  let gv := goodVerts m B
  let d := bp.card
  let lowEnd : Fin x → Fin (2 * x) := fun i ↦
    if B.degree ⟨2 * i.val, by omega⟩ ≤ m then ⟨2 * i.val, by omega⟩
    else ⟨2 * i.val + 1, by omega⟩
  let highEnd : Fin x → Fin (2 * x) := fun i ↦
    if B.degree ⟨2 * i.val, by omega⟩ ≤ m then ⟨2 * i.val + 1, by omega⟩
    else ⟨2 * i.val, by omega⟩
  have hlowInj : Function.Injective lowEnd := fun i j h ↦ Fin.ext (by
    have hdiv : ∀ a : Fin x, (lowEnd a).val / 2 = a.val := fun a ↦ by
      dsimp [lowEnd]; split_ifs <;> simp; omega
    have := congrArg (fun u : Fin (2 * x) ↦ u.val / 2) h; rwa [hdiv, hdiv] at this)
  have hhighInj : Function.Injective highEnd := fun i j h ↦ Fin.ext (by
    have hdiv : ∀ a : Fin x, (highEnd a).val / 2 = a.val := fun a ↦ by
      dsimp [highEnd]; split_ifs <;> simp; omega
    have := congrArg (fun u : Fin (2 * x) ↦ u.val / 2) h; rwa [hdiv, hdiv] at this)
  have hlowDeg : ∀ i ∈ bp, B.degree (lowEnd i) ≤ m := by
    intro i hi
    simp +zetaDelta only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    suffices ∀ v, v = lowEnd i → B.degree v ≤ m from this _ rfl
    intro v hv; dsimp only [lowEnd] at hv; split_ifs at hv with h <;> subst hv
    · exact h
    · exact hi.resolve_left h
  let lowVerts : Finset (Fin (2 * x)) := bp.image lowEnd
  let highVerts : Finset (Fin (2 * x)) := bp.image highEnd
  have hlowCard : lowVerts.card = d := Finset.card_image_of_injective _ hlowInj
  have hhighCard : highVerts.card = d := Finset.card_image_of_injective _ hhighInj
  have hgoodCard : gv.card = 2 * (x - d) := card_goodVerts m B
  have hcover : ∀ u : Fin (2 * x), u ∈ lowVerts ∨ u ∈ highVerts ∨ u ∈ gv := by
    intro u
    let i : Fin x := ⟨u.val / 2, by omega⟩
    by_cases hi : i ∈ bp
    · by_cases hdeg : B.degree ⟨2 * i.val, by omega⟩ ≤ m <;> by_cases huEven : u.val % 2 = 0
      · exact Or.inl (Finset.mem_image.mpr ⟨i, hi, by simp [lowEnd, hdeg, Fin.ext_iff, i]; omega⟩)
      · exact Or.inr (Or.inl
          (Finset.mem_image.mpr ⟨i, hi, by simp [highEnd, hdeg, Fin.ext_iff, i]; omega⟩))
      · exact Or.inr (Or.inl
          (Finset.mem_image.mpr ⟨i, hi, by simp [highEnd, hdeg, Fin.ext_iff, i]; omega⟩))
      · exact Or.inl (Finset.mem_image.mpr ⟨i, hi, by simp [lowEnd, hdeg, Fin.ext_iff, i]; omega⟩)
    · exact Or.inr (Or.inr (by simpa [gv, goodVerts, bp, i] using hi))
  let darts := adjPairs B
  let dLow1 := darts.filter fun p ↦ p.1 ∈ lowVerts
  let dLow2 := darts.filter fun p ↦ p.2 ∈ lowVerts
  let dGG := darts.filter fun p ↦ p.1 ∈ gv ∧ p.2 ∈ gv
  let dHH := highVerts.offDiag
  let dHG := highVerts ×ˢ gv
  let dGH := gv ×ˢ highVerts
  have hdartSub : darts ⊆ dLow1 ∪ dLow2 ∪ dGG ∪ dHH ∪ dHG ∪ dGH := by
    intro ⟨u, v⟩ hp
    have hadj : B.Adj u v := mem_adjPairs.mp hp
    simp only [Finset.mem_union]
    rcases hcover u with huL | huH | huG
    · have : (u, v) ∈ dLow1 := Finset.mem_filter.mpr ⟨hp, huL⟩; tauto
    · rcases hcover v with hvL | hvH | hvG
      · have : (u, v) ∈ dLow2 := Finset.mem_filter.mpr ⟨hp, hvL⟩; tauto
      · have : (u, v) ∈ dHH := Finset.mem_offDiag.mpr ⟨huH, hvH, hadj.ne⟩; tauto
      · have : (u, v) ∈ dHG := Finset.mem_product.mpr ⟨huH, hvG⟩; tauto
    · rcases hcover v with hvL | hvH | hvG
      · have : (u, v) ∈ dLow2 := Finset.mem_filter.mpr ⟨hp, hvL⟩; tauto
      · have : (u, v) ∈ dGH := Finset.mem_product.mpr ⟨huG, hvH⟩; tauto
      · have : (u, v) ∈ dGG := Finset.mem_filter.mpr ⟨hp, huG, hvG⟩; tauto
  have hdLow1 : dLow1.card ≤ d * m := by
    have hEq : dLow1 = lowVerts.biUnion fun u ↦ (B.neighborFinset u).image fun v ↦ (u, v) := by
      ext ⟨u, v⟩; simp [dLow1, darts, mem_adjPairs, mem_neighborFinset, and_comm]
    rw [hEq]
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ m) fun u hu ↦ ?_).trans_eq (by simp [hlowCard]))
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.card_image_le.trans ((B.card_neighborFinset_eq_degree _).trans_le (hlowDeg i hi))
  have hdLow2 : dLow2.card ≤ d * m := by
    rw [Finset.card_bij (s := dLow2) (t := dLow1) (fun p _ ↦ (p.2, p.1))
      (fun ⟨_, _⟩ hp ↦ by
        simp only [dLow2, dLow1, darts, Finset.mem_filter, mem_adjPairs] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by injection h; ext <;> simp_all)
      (fun ⟨u, v⟩ hp ↦ ⟨(v, u), by
        simp only [dLow2, dLow1, darts, Finset.mem_filter, mem_adjPairs] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩, rfl⟩)]
    exact hdLow1
  have hdGG : dGG.card = 2 * (B.induce (gv : Set (Fin (2 * x)))).edgeSet.ncard := by
    let B' := B.induce (gv : Set (Fin (2 * x)))
    rw [← card_adjPairs_eq_twice_ncard_edgeSet B']
    have hEq : dGG = (adjPairs B').image fun p ↦ (p.1.val, p.2.val) := by
      ext ⟨u, v⟩
      simp only [dGG, darts, Finset.mem_filter, mem_adjPairs, Finset.mem_image, Prod.ext_iff]
      exact ⟨fun ⟨hadj, hu, hv⟩ ↦ ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl, rfl⟩,
        fun ⟨⟨⟨_, hu'⟩, ⟨_, hv'⟩⟩, hadj, rfl, rfl⟩ ↦ ⟨hadj, hu', hv'⟩⟩
    rw [hEq, Finset.card_image_of_injective]
    rintro ⟨_, _⟩ ⟨_, _⟩ h; injection h with h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hdHH : dHH.card = 2 * d.choose 2 := by
    obtain ⟨c, hc⟩ : Even (d * (d - 1)) := by
      rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (d - 1), by rw [hr, Nat.add_mul]⟩
      · exact ⟨d * r, by rw [hr, Nat.add_sub_cancel]; ring⟩
    rw [Finset.offDiag_card, hhighCard, ← Nat.mul_sub_one, Nat.choose_two_right, hc]; omega
  have hdHG : dHG.card = 2 * d * (x - d) := by
    rw [Finset.card_product, hhighCard, hgoodCard]; ring
  have hdGH : dGH.card = 2 * d * (x - d) := by
    rw [Finset.card_product, hgoodCard, hhighCard]; ring
  have h2card : 2 * B.edgeSet.ncard ≤
      d * m + d * m + 2 * (B.induce (gv : Set (Fin (2 * x)))).edgeSet.ncard +
        2 * d.choose 2 + 2 * d * (x - d) + 2 * d * (x - d) := by
    rw [← card_adjPairs_eq_twice_ncard_edgeSet B]
    have hle := Finset.card_le_card hdartSub
    linarith [Finset.card_union_le (dLow1 ∪ dLow2 ∪ dGG ∪ dHH ∪ dHG) dGH,
      Finset.card_union_le (dLow1 ∪ dLow2 ∪ dGG ∪ dHH) dHG,
      Finset.card_union_le (dLow1 ∪ dLow2 ∪ dGG) dHH,
      Finset.card_union_le (dLow1 ∪ dLow2) dGG,
      Finset.card_union_le dLow1 dLow2, hdGG, hdHH, hdHG, hdGH]
  dsimp only [bp, gv, d] at h2card; omega

/-- For `k = 2`, every red matching edge has an endpoint of blue degree at most `1`, yielding
`betaAlt 2 x ≤ x.choose 2 + x`. -/
theorem betaAlt_two_le (x : ℕ) : betaAlt 2 x ≤ x.choose 2 + x := by
  classical
  rw [betaAlt_def]
  refine nat_sSup_le ?_
  rintro _ ⟨B, ⟨hdisj, _, hpath⟩, rfl⟩
  have hpart := edge_partition_bound 1 B
  have hbadAll : badPairs 1 B = Finset.univ := by
    ext i
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_contra hnot; push Not at hnot; obtain ⟨hdegL, hdegR⟩ := hnot
    let uL : Fin (2 * x) := ⟨2 * i.val, by omega⟩
    let uR : Fin (2 * x) := ⟨2 * i.val + 1, by omega⟩
    have hrLR : (canonRedMatching x).Adj uL uR := by
      simp only [canonRedMatching_adj, uL, uR, ne_eq, Fin.ext_iff]; omega
    have hcardL : 0 < (B.neighborFinset uL).card := by
      rw [B.card_neighborFinset_eq_degree]; exact Nat.zero_lt_of_lt hdegL
    have hcardR : 1 < (B.neighborFinset uR).card := by
      rw [B.card_neighborFinset_eq_degree]; exact hdegR
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcardL
    obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_ne hcardR w
    rw [mem_neighborFinset] at hw hz
    have hwNeR : w ≠ uR := fun h ↦ not_adj_of_disjoint hdisj hrLR (h ▸ hw)
    have hzNeL : z ≠ uL := fun h ↦ not_adj_of_disjoint hdisj hrLR.symm (h ▸ hz)
    apply hpath; rw [hasAltPathBlueGe_iff]
    refine ⟨.blue, [w, uL, uR, z],
      by simp [hw.ne.symm, hwNeR, hrLR.ne, hzNeL.symm, hzw.symm, hz.ne], ?_, by simp⟩
    rw [isAltVertexSeq_cons_cons, colorAdj_blue, AltColor.flip_blue,
      isAltVertexSeq_cons_cons, colorAdj_red, AltColor.flip_red,
      isAltVertexSeq_cons_cons, colorAdj_blue, AltColor.flip_blue]
    exact ⟨hw.symm, hrLR, hz, isAltVertexSeq_singleton _ _ _ _⟩
  have hindEmpty : (B.induce (goodVerts 1 B : Set (Fin (2 * x)))).edgeSet.ncard = 0 := by
    have he : (B.induce (goodVerts 1 B : Set (Fin (2 * x)))).edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with
      | _ a _ => exact False.elim (by simpa [goodVerts, hbadAll] using a.property)
    rw [he, Set.ncard_empty]
  have hbadCard : (badPairs 1 B).card = x := by simp [hbadAll]
  dsimp only; rw [hindEmpty, hbadCard, Nat.sub_self] at hpart; omega

private theorem betaAlt_step_le {k : ℕ} (hk : 3 ≤ k) (x : ℕ) :
    ∃ d ≤ x, betaAlt k x ≤
      betaAlt (k - 2) (x - d) + d * (k - 1) + d.choose 2 + 2 * d * (x - d) := by
  classical
  let validSet : Set (SimpleGraph (Fin (2 * x))) :=
    {B | Disjoint (canonRedMatching x) B ∧ ¬ HasAltCycle (canonRedMatching x) B ∧
      ¬ HasAltPathBlueGe (canonRedMatching x) B k}
  have hbotMem : (⊥ : SimpleGraph (Fin (2 * x))) ∈ validSet := by
    refine ⟨by simp, ?_, ?_⟩
    · rw [hasAltCycle_iff]; rintro ⟨m, hm, _, _, _, _, hb⟩; exact hb ⟨0, hm⟩
    · rw [hasAltPathBlueGe_iff]; rintro ⟨c, vs, _, hseq, hkB⟩
      have ⟨_, hstep⟩ := isAltVertexSeq_iff_getElem.mp hseq
      cases c <;> simp at hkB <;> [simpa using hstep 1 (by omega); simpa using hstep 0 (by omega)]
  let imgSet := (fun B : SimpleGraph (Fin (2 * x)) ↦ B.edgeSet.ncard) '' validSet
  obtain ⟨B, ⟨hdisj, hcyc, hpath⟩, hBcard⟩ :=
    Nat.sSup_mem (Set.Nonempty.image _ ⟨⊥, hbotMem⟩) (Set.toFinite imgSet).bddAbove
  dsimp only at hBcard
  let d := (badPairs (k - 1) B).card
  refine ⟨d, (Finset.card_le_univ _).trans_eq (Fintype.card_fin x), ?_⟩
  rw [betaAlt_def, ← hBcard]
  have hpart := edge_partition_bound (k - 1) B
  let S : Set (Fin (2 * x)) := (goodVerts (k - 1) B : Set (Fin (2 * x)))
  let R' : SimpleGraph S := (canonRedMatching x).induce S
  let B' : SimpleGraph S := B.induce S
  suffices hB'Le : B'.edgeSet.ncard ≤ betaAlt (k - 2) (x - d) by
    exact hpart.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hB'Le _) _) _)
  have hgoodDeg : ∀ u ∈ goodVerts (k - 1) B, k ≤ B.degree u := by
    intro u hu
    simp only [goodVerts, badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    push Not at hu
    by_cases hpar : u.val % 2 = 0
    · rw [show u = ⟨2 * (u.val / 2), by omega⟩ from Fin.ext (by simp; omega)]
      have := hu.1; omega
    · rw [show u = ⟨2 * (u.val / 2) + 1, by omega⟩ from Fin.ext (by simp; omega)]
      have := hu.2; omega
  have hcardS : Fintype.card S = 2 * (x - d) :=
    (Fintype.card_coe _).trans (card_goodVerts (k - 1) B)
  have hR'pm : (⊤ : R'.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]; intro ⟨u, hu⟩
    let mate : Fin (2 * x) := ⟨2 * (u.val / 2) + (1 - u.val % 2), by omega⟩
    have hmateMem : mate ∈ S := by
      simp only [S, Finset.mem_coe, goodVerts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu ⊢
      rwa [show (⟨mate.val / 2, by omega⟩ : Fin x) = ⟨u.val / 2, by omega⟩ from
        Fin.ext (by dsimp [mate]; omega)]
    refine ⟨⟨mate, hmateMem⟩, ?_, fun ⟨w, _⟩ hw ↦ ?_⟩
    · simp only [Subgraph.top_adj, R', induce_adj, canonRedMatching_adj, ne_eq, Fin.ext_iff, mate]
      omega
    · simp only [Subgraph.top_adj, R', induce_adj, canonRedMatching_adj, ne_eq, Fin.ext_iff] at hw
      ext; dsimp [mate]; omega
  have hdisj' : Disjoint R' B' := by
    rw [disjoint_iff_inf_le]; exact fun _ _ ⟨hr, hb⟩ ↦ not_adj_of_disjoint hdisj hr hb
  have hcyc' : ¬ HasAltCycle R' B' := by
    rw [hasAltCycle_iff]; rintro ⟨m, hm, u, v, hinj, hred, hblue⟩
    apply hcyc; rw [hasAltCycle_iff]
    exact ⟨m, hm, Subtype.val ∘ u, Subtype.val ∘ v,
      injective_sumElim_comp Subtype.val_injective hinj, hred, hblue⟩
  have hnotPathKm1 : ¬ HasAltPathBlueGe R' B' (k - 1) := by
    rw [hasAltPathBlueGe_iff_exists_red_ended hR'pm hcyc']
    rintro ⟨u', v', hinj', hred', hblue'⟩
    have hpathK : ¬ HasAltPathBlueGe (canonRedMatching x) B ((k - 1) + 1) := by
      rwa [show (k - 1) + 1 = k by omega]
    have ⟨hdeg0, _⟩ := endpoint_degree_le_of_maximal hcyc hpathK
      (injective_sumElim_comp Subtype.val_injective hinj') hred' hblue'
    dsimp only [Function.comp_apply] at hdeg0
    have := hgoodDeg (u' 0).val (u' 0).property; omega
  have hnotPathKm2 : ¬ HasAltPathBlueGe R' B' (k - 2) := by
    rw [hasAltPathBlueGe_iff_exists_red_ended hR'pm hcyc']
    rintro ⟨u', v', hinj', hred', hblue'⟩
    have hpathKm1' : ¬ HasAltPathBlueGe R' B' ((k - 2) + 1) := by
      rwa [show (k - 2) + 1 = k - 1 by omega]
    have ⟨hdegU', hdegV'⟩ := endpoint_degree_le_of_maximal hcyc' hpathKm1' hinj' hred' hblue'
    have hout : ∀ z : S, B'.degree z ≤ k - 2 →
        2 ≤ (B.neighborFinset z.val \ goodVerts (k - 1) B).card := fun z hzDeg ↦ by
      have hEq : B.neighborFinset z.val ∩ goodVerts (k - 1) B =
          (B'.neighborFinset z).image Subtype.val := by
        ext w; simp [S, B', mem_neighborFinset, and_comm]
      have hsp := Finset.card_inter_add_card_sdiff (B.neighborFinset z.val) (goodVerts (k - 1) B)
      rw [hEq, Finset.card_image_of_injective _ Subtype.val_injective,
        B'.card_neighborFinset_eq_degree, B.card_neighborFinset_eq_degree] at hsp
      have := hgoodDeg z.val z.property; omega
    let a : Fin (2 * x) := (u' 0).val
    let b : Fin (2 * x) := (v' (Fin.last (k - 2))).val
    obtain ⟨w, hwMem⟩ := Finset.card_pos.mp
      (Nat.lt_of_lt_of_le Nat.zero_lt_two (hout (u' 0) hdegU'))
    obtain ⟨z, hzMem, hzw⟩ := Finset.exists_mem_ne
      (Nat.lt_of_lt_of_le Nat.one_lt_two (hout (v' (Fin.last (k - 2))) hdegV')) w
    rw [Finset.mem_sdiff, mem_neighborFinset] at hwMem hzMem
    let mid := redEndedSeq (Subtype.val ∘ u') (Subtype.val ∘ v')
    have hmidNd : mid.Nodup :=
      nodup_redEndedSeq (injective_sumElim_comp Subtype.val_injective hinj')
    have hmidSeq : IsAltVertexSeq (canonRedMatching x) B .red mid :=
      isAltVertexSeq_redEndedSeq hred' hblue'
    have hmidLen : mid.length = 2 * ((k - 2) + 1) := length_redEndedSeq _ _
    have hmidMemGood : ∀ y ∈ mid, y ∈ goodVerts (k - 1) B := fun y hy ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp hy
      simp only [mid, redEndedSeq, List.getElem_ofFn]; split_ifs <;> exact Subtype.prop _
    have hwNotMid : w ∉ mid := fun h ↦ hwMem.2 (hmidMemGood w h)
    have hzNotMid : z ∉ mid := fun h ↦ hzMem.2 (hmidMemGood z h)
    let full := w :: (mid ++ [z])
    have hfullNd : full.Nodup := by
      rw [List.nodup_cons, List.mem_append, List.mem_singleton]
      exact ⟨not_or.mpr ⟨hwNotMid, hzw.symm⟩,
        hmidNd.append (List.nodup_singleton z) fun y hy1 hy2 ↦
          hzNotMid (List.mem_singleton.mp hy2 ▸ hy1)⟩
    have hfullLen : full.length = 2 * k := by simp [full, hmidLen]; omega
    have hfullSeq : IsAltVertexSeq (canonRedMatching x) B .blue full := by
      have ⟨_, hmidStep⟩ := isAltVertexSeq_iff_getElem.mp hmidSeq
      rw [isAltVertexSeq_iff_getElem]
      refine ⟨by simp [full], fun t ht ↦ ?_⟩
      rw [hfullLen] at ht
      cases t with
      | zero =>
        simp only [Nat.zero_mod, ↓reduceIte, colorAdj_blue, full, List.getElem_cons_zero,
          List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega),
          show mid[0]'(by omega) = a by simp [mid, redEndedSeq, a]]
        exact hwMem.1.symm
      | succ t' =>
        simp only [full, List.getElem_cons_succ]
        by_cases ht'Lt : t' + 1 < mid.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left ht'Lt]
          have hmStep := hmidStep t' ht'Lt
          by_cases hpar : t' % 2 = 0
          · simpa [hpar, show ¬ (t' + 1) % 2 = 0 by omega] using hmStep
          · simpa [hpar, show (t' + 1) % 2 = 0 by omega] using hmStep
        · obtain rfl : t' = 2 * (k - 2) + 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            getElem_singleton_eq]
          simp only [show (2 * (k - 2) + 1 + 1) % 2 = 0 by omega, ↓reduceIte, colorAdj_blue]
          have hlastMid : mid[2 * (k - 2) + 1]'(by omega) = b := by
            simp only [mid, redEndedSeq, List.getElem_ofFn,
              show ¬ (2 * (k - 2) + 1) % 2 = 0 by omega, ↓reduceIte, b, Function.comp_apply]
            exact congrArg (Subtype.val ∘ v') (Fin.ext (by simp [Fin.last]; omega))
          rw [hlastMid]; exact hzMem.1
    apply hpath; rw [hasAltPathBlueGe_iff]
    refine ⟨.blue, full, hfullNd, hfullSeq, ?_⟩
    rw [hfullLen, blueEdgeCount_blue]; omega
  exact card_edgeSet_le_betaAlt hcardS hR'pm hdisj' hcyc' hnotPathKm2

private theorem choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h2 : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    have := Nat.div_mul_le_self (n * (n - 1)) 2
    have := Nat.mul_le_mul_left n (Nat.sub_le n 1); omega
  have : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h2
  linarith

private theorem upper_bound_betaAlt {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ,
      (betaAlt k x : ℝ) ≤ (1 - 1 / (k : ℝ)) * (x : ℝ) ^ 2 + C * (x : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact ⟨0, le_rfl, fun x ↦ by simp⟩
    · by_cases hk2 : k = 2
      · subst hk2; refine ⟨1, zero_le_one, fun x ↦ ?_⟩
        have : (betaAlt 2 x : ℝ) ≤ (x.choose 2 : ℝ) + x := by exact_mod_cast betaAlt_two_le x
        have := choose_two_le_sq_div_two x; norm_num; linarith
      · have hk3 : 3 ≤ k := by omega
        obtain ⟨C₀, hC₀nonneg, hC₀⟩ := ih (k - 2) (by omega) (by omega)
        refine ⟨C₀ + (k : ℝ), by positivity, fun x ↦ ?_⟩
        obtain ⟨d, hdLe, hstep⟩ := betaAlt_step_le hk3 x
        have hcastStep : (betaAlt k x : ℝ) ≤
            (betaAlt (k - 2) (x - d) : ℝ) + ((d * (k - 1) : ℕ) : ℝ) +
              (d.choose 2 : ℝ) + ((2 * d * (x - d) : ℕ) : ℝ) := by exact_mod_cast hstep
        have hih := hC₀ (x - d)
        have hsubCast : ((x - d : ℕ) : ℝ) = (x : ℝ) - (d : ℝ) := Nat.cast_sub hdLe
        rw [hsubCast, show ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 by
          rw [Nat.cast_sub (by omega)]; norm_num] at hih
        have hchooseD := choose_two_le_sq_div_two d
        have hdk : ((d * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) * (x : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul hdLe (Nat.sub_le k 1)).trans_eq (Nat.mul_comm x k)
        have h2d : ((2 * d * (x - d) : ℕ) : ℝ) = 2 * (d : ℝ) * ((x : ℝ) - (d : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_mul, hsubCast]; norm_num
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have : C₀ * ((x : ℝ) - (d : ℝ)) ≤ C₀ * (x : ℝ) := by nlinarith
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have : (0 : ℝ) < (k : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk3]
        have : (1 - 1 / ((k : ℝ) - 2)) * ((x : ℝ) - (d : ℝ)) ^ 2 +
            (d : ℝ) ^ 2 / 2 + 2 * (d : ℝ) * ((x : ℝ) - (d : ℝ)) -
            (1 - 1 / (k : ℝ)) * (x : ℝ) ^ 2 =
            - ((k : ℝ) / (2 * ((k : ℝ) - 2))) * ((d : ℝ) - 2 * (x : ℝ) / (k : ℝ)) ^ 2 := by
          field_simp; ring
        have : 0 ≤ ((k : ℝ) / (2 * ((k : ℝ) - 2))) *
            ((d : ℝ) - 2 * (x : ℝ) / (k : ℝ)) ^ 2 := by positivity
        linarith

/-- Explicit linear-error upper and lower bounds for `betaAlt k x` around `(1 - 1 / k) * x ^ 2`
for every `k ≥ 1`. -/
theorem lem_alter_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ,
      |(betaAlt k x : ℝ) - (1 - 1 / (k : ℝ)) * (x : ℝ) ^ 2| ≤ C * (x : ℝ) := by
  obtain ⟨Cu, hCuNonneg, hCu⟩ := upper_bound_betaAlt hk
  let C := max Cu (3 * (k : ℝ))
  refine ⟨C, le_trans hCuNonneg (le_max_left _ _), fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have := lower_bound_extremalBlueGraph hk x; have : 3 * (k : ℝ) ≤ C := le_max_right _ _
    have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; nlinarith
  · have := hCu x; have : Cu ≤ C := le_max_left _ _
    have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; nlinarith

/-- Asymptotic formula `β_k(x) = (1 - 1 / k) x² + O_k(x)` as `x → ∞` for every `k ≥ 1`. -/
theorem lem_alter {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℕ ↦ (betaAlt k x : ℝ) - (1 - 1 / (k : ℝ)) * (x : ℝ) ^ 2) =O[Filter.atTop]
      (fun x : ℕ ↦ (x : ℝ)) := by
  obtain ⟨C, _, hC⟩ := lem_alter_bounds hk
  refine IsBigO.of_bound C (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)] using hC x

end Papers.arxiv_2310_06826
