module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05916.MainAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Example, Line-689 Counterexample, and Joint Non-Vacuity Witnesses

This module formalizes Example 1 (`figure:sealfonExample`, `main.tex:338-342`), the compiling
counterexample for the literal line-689 starting-set assignment in Algorithm 1 (`main.tex:689`),
and concrete non-degenerate joint non-vacuity witnesses for the headline theorems of
Ebrahimi, Tofighi Mohammadi, and Kermani, *Differentially Private All-Pairs Shortest Distances
for Low Tree-Width Graphs* (`arXiv:2306.05916`):

* `pathGraph` and `pathTreeDecomp`: path graph `P_n` and its canonical width-`1` tree
  decomposition.
* `sealfonPath8Query`, `sealfon_path8_l1_sensitivity_le_two`, and
  `sealfon_path8_l1_sensitivity_eq_two` (**Example 1**, `main.tex:338-342`): proves exact
  `ℓ₁`-sensitivity `2` for Figure 1's 8-vertex path shortcut graph.
* `buildShortcutPlanLiteral689` and `literalLine689_fails_hop_bound`: proves under standard Lean
  axioms that the literal pseudocode assignment `V_i ← V(C_i) ∩ V_0'` on line 689 of `main.tex`
  causes both Lemma 4 and Lemma 5 to fail on `P_500`, whereas the repaired assignment
  `V_i ← (V(C_i) ∪ S) ∩ V_0'` used in `ShortcutPlan.lean` satisfies Lemmas 1–6 and Theorems 1–2.
* `cycle4`, `cycle4TreeDecomp`, `cycle4Weight`, and `main_theorem_joint_witness_cycle4`:
  concrete non-tree width-`2` cyclic graph with non-uniform positive edge weights jointly
  inhabiting all hypotheses of Propositions 1–2, Lemmas 3 & 5–6, and Theorems 1–2.
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph MeasureTheory
open scoped ENNReal BigOperators

section PathGraphAndExampleOne

/-- Path graph `P_n` on vertex set `Fin n` with edges connecting consecutive indices `i` and
`i + 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance instDecidableRelPathGraphAdj (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

lemma pathGraph_adj_iff {n : ℕ} {u v : Fin n} :
    (pathGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
  rfl

private lemma pathGraph_connected (n : ℕ) (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  suffices h : ∀ d : ℕ, ∀ a b : Fin n, a.1 + d = b.1 → (pathGraph n).Reachable a b by
    rcases le_total u.1 v.1 with hle | hle
    · exact h (v.1 - u.1) u v (by omega)
    · exact (h (u.1 - v.1) v u (by omega)).symm
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    exact Reachable.refl _
  | succ d ih =>
    intro a b hab
    let mid : Fin n := ⟨a.1 + 1, by omega⟩
    have hadj : (pathGraph n).Adj a mid := Or.inl rfl
    exact hadj.reachable.trans (ih mid b (by simp [mid]; omega))

private lemma pathGraph_isAcyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  intro v p hp
  have hfin_ne : p.support.toFinset.Nonempty :=
    ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support p)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := p.support.toFinset.exists_max_image (fun x : Fin n => x.1) hfin_ne
  have hm_supp : m ∈ p.support := List.mem_toFinset.mp hm_mem
  let q := p.rotate m hm_supp
  have hq_cyc : q.IsCycle := (Walk.isCycle_rotate hm_supp).mpr hp
  have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
  cases hq_eq : q with
  | nil => rw [hq_eq] at hq_len; simp at hq_len
  | @cons _ a _ hma r =>
    have hr_len : 2 ≤ r.length := by
      rw [hq_eq, Walk.length_cons] at hq_len; omega
    have hrev_len : 2 ≤ r.reverse.length := by rw [Walk.length_reverse]; exact hr_len
    cases hrev_eq : r.reverse with
    | nil => rw [hrev_eq] at hrev_len; simp at hrev_len
    | @cons _ b _ hmb r' =>
      have ha_supp : a ∈ p.support := by
        have : a ∈ q.support := by rw [hq_eq]; simp
        exact (Walk.mem_support_rotate_iff p m hm_supp).mp this
      have hb_supp : b ∈ p.support := by
        have h1 : b ∈ r.reverse.support := by rw [hrev_eq]; simp
        rw [Walk.support_reverse, List.mem_reverse] at h1
        have h2 : b ∈ q.support := by rw [hq_eq]; exact List.mem_cons_of_mem _ h1
        exact (Walk.mem_support_rotate_iff p m hm_supp).mp h2
      have ha_le : a.1 ≤ m.1 := hm_max a (List.mem_toFinset.mpr ha_supp)
      have hb_le : b.1 ≤ m.1 := hm_max b (List.mem_toFinset.mpr hb_supp)
      have ha_eq : a.1 + 1 = m.1 := by
        rcases pathGraph_adj_iff.mp hma with h1 | h2 <;> omega
      have hb_eq : b.1 + 1 = m.1 := by
        rcases pathGraph_adj_iff.mp hmb with h1 | h2 <;> omega
      have hab : a = b := Fin.ext (by omega)
      have hnodup : r.reverse.support.Nodup := by
        have h1 := hq_cyc.support_nodup
        rw [hq_eq, Walk.support_cons, List.tail_cons] at h1
        rw [Walk.support_reverse]
        exact List.nodup_reverse.mpr h1
      rw [hrev_eq, Walk.support_cons] at hnodup
      cases hr'_eq : r' with
      | nil =>
        rw [hrev_eq, hr'_eq] at hrev_len
        simp at hrev_len
      | @cons _ c _ hbc r'' =>
        rw [hr'_eq, Walk.support_cons] at hnodup
        have hnodup_b : (b :: r''.support).Nodup := (List.nodup_cons.mp hnodup).2
        have ha_mem : a ∈ r''.support := Walk.end_mem_support r''
        exact (List.nodup_cons.mp hnodup_b).1 (hab ▸ ha_mem)

/-- `pathGraph n` is a tree for every `n ≥ 1`. -/
theorem pathGraph_isTree (n : ℕ) (hn : 1 ≤ n) : (pathGraph n).IsTree :=
  ⟨pathGraph_connected n hn, pathGraph_isAcyclic n⟩

/-- Canonical width-`1` tree decomposition of `pathGraph n` (`n ≥ 2`) with `n - 1` bags
`{i, i + 1}` for `i ∈ Fin (n - 1)`. -/
def pathTreeDecomp (n : ℕ) (hn : 2 ≤ n) : TreeDecompOn (pathGraph n) Finset.univ 1 where
  numBags := n - 1
  tree := pathGraph (n - 1)
  isTree := pathGraph_isTree (n - 1) (by omega)
  bag t := ({(⟨t.1, by omega⟩ : Fin n), (⟨t.1 + 1, by omega⟩ : Fin n)} : Finset (Fin n))
  bag_subset _ _ _ := Finset.mem_univ _
  bag_card_le _ := Finset.card_le_two
  vertex_cov v _ := by
    by_cases hv : v.1 + 1 < n
    · exact ⟨⟨v.1, by omega⟩, by simp⟩
    · refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      exact Or.inr (by omega)
  edge_cov u v huv := by
    rcases pathGraph_adj_iff.mp huv with h1 | h2
    · refine ⟨⟨u.1, by omega⟩, by simp, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      exact Or.inr (by omega)
    · refine ⟨⟨v.1, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      exact Or.inr (by omega)
  fiber_preconnected v _ := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha hb
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · have hadj : (pathGraph (n - 1)).Adj a b := by
        rw [pathGraph_adj_iff]
        have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        omega
      exact Adj.reachable (G := (pathGraph (n - 1)).induce _) hadj

/-- Every bag of `pathTreeDecomp n hn` has vertex-index diameter at most `1`. -/
lemma pathTreeDecomp_bag_diam_le_one {n : ℕ} (hn : 2 ≤ n) (t : Fin (pathTreeDecomp n hn).numBags)
    {u v : Fin n} (hu : u ∈ (pathTreeDecomp n hn).bag t) (hv : v ∈ (pathTreeDecomp n hn).bag t) :
    Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 1 := by
  have ht : t.1 < n - 1 := t.2
  have hu' : u ∈ ({⟨t.1, by omega⟩, ⟨t.1 + 1, by omega⟩} : Finset (Fin n)) := hu
  have hv' : v ∈ ({⟨t.1, by omega⟩, ⟨t.1 + 1, by omega⟩} : Finset (Fin n)) := hv
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu' hv'
  omega

/-- **Example 1** (`figure:sealfonExample`, `main.tex:338-342`): the 7 blue shortcut edges of
Sealfon's intermediate graph on the 8-vertex path `P_8`:
`w₁, w₂, w₄, w₅, w₇, w₁ + w₂ + w₃, w₅ + w₆`. -/
def sealfonPath8Query (w : Sym2 (Fin 8) → ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => w s(⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩ => w s(⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨2, _⟩ => w s(⟨3, by decide⟩, ⟨4, by decide⟩)
  | ⟨3, _⟩ => w s(⟨4, by decide⟩, ⟨5, by decide⟩)
  | ⟨4, _⟩ => w s(⟨6, by decide⟩, ⟨7, by decide⟩)
  | ⟨5, _⟩ =>
      w s(⟨0, by decide⟩, ⟨1, by decide⟩) +
      w s(⟨1, by decide⟩, ⟨2, by decide⟩) +
      w s(⟨2, by decide⟩, ⟨3, by decide⟩)
  | ⟨6, _⟩ =>
      w s(⟨4, by decide⟩, ⟨5, by decide⟩) +
      w s(⟨5, by decide⟩, ⟨6, by decide⟩)

private lemma path8_edgeFinset_eq :
    (pathGraph 8).edgeFinset =
      {s(⟨0, by decide⟩, ⟨1, by decide⟩),
       s(⟨1, by decide⟩, ⟨2, by decide⟩),
       s(⟨2, by decide⟩, ⟨3, by decide⟩),
       s(⟨3, by decide⟩, ⟨4, by decide⟩),
       s(⟨4, by decide⟩, ⟨5, by decide⟩),
       s(⟨5, by decide⟩, ⟨6, by decide⟩),
       s(⟨6, by decide⟩, ⟨7, by decide⟩)} := by
  decide

/-- **Example 1 (upper bound)** (`main.tex:338-342`): the `ℓ₁`-sensitivity of Sealfon's
intermediate graph on `P_8` (Figure 1) is at most `2`. -/
theorem sealfon_path8_l1_sensitivity_le_two :
    HasL1Sensitivity (NeighboringWeights (pathGraph 8)) sealfonPath8Query 2 := by
  rw [hasL1Sensitivity_iff]
  intro w₁ w₂ hnbr
  have hsum : ∑ e ∈ (pathGraph 8).edgeFinset, |w₁ e - w₂ e| ≤ 1 := hnbr.l1_le_one
  rw [path8_edgeFinset_eq,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  rw [Fin.sum_univ_seven]
  simp only [sealfonPath8Query]
  set d0 := |w₁ s(⟨0, by decide⟩, ⟨1, by decide⟩) - w₂ s(⟨0, by decide⟩, ⟨1, by decide⟩)|
  set d1 := |w₁ s(⟨1, by decide⟩, ⟨2, by decide⟩) - w₂ s(⟨1, by decide⟩, ⟨2, by decide⟩)|
  set d2 := |w₁ s(⟨2, by decide⟩, ⟨3, by decide⟩) - w₂ s(⟨2, by decide⟩, ⟨3, by decide⟩)|
  set d3 := |w₁ s(⟨3, by decide⟩, ⟨4, by decide⟩) - w₂ s(⟨3, by decide⟩, ⟨4, by decide⟩)|
  set d4 := |w₁ s(⟨4, by decide⟩, ⟨5, by decide⟩) - w₂ s(⟨4, by decide⟩, ⟨5, by decide⟩)|
  set d5 := |w₁ s(⟨5, by decide⟩, ⟨6, by decide⟩) - w₂ s(⟨5, by decide⟩, ⟨6, by decide⟩)|
  set d6 := |w₁ s(⟨6, by decide⟩, ⟨7, by decide⟩) - w₂ s(⟨6, by decide⟩, ⟨7, by decide⟩)|
  have h5 : |(w₁ s(⟨0, by decide⟩, ⟨1, by decide⟩) + w₁ s(⟨1, by decide⟩, ⟨2, by decide⟩) +
      w₁ s(⟨2, by decide⟩, ⟨3, by decide⟩)) -
      (w₂ s(⟨0, by decide⟩, ⟨1, by decide⟩) + w₂ s(⟨1, by decide⟩, ⟨2, by decide⟩) +
      w₂ s(⟨2, by decide⟩, ⟨3, by decide⟩))| ≤ d0 + d1 + d2 := by
    have heq : (w₁ s(⟨0, by decide⟩, ⟨1, by decide⟩) + w₁ s(⟨1, by decide⟩, ⟨2, by decide⟩) +
        w₁ s(⟨2, by decide⟩, ⟨3, by decide⟩)) -
        (w₂ s(⟨0, by decide⟩, ⟨1, by decide⟩) + w₂ s(⟨1, by decide⟩, ⟨2, by decide⟩) +
        w₂ s(⟨2, by decide⟩, ⟨3, by decide⟩)) =
        ((w₁ s(⟨0, by decide⟩, ⟨1, by decide⟩) - w₂ s(⟨0, by decide⟩, ⟨1, by decide⟩)) +
         (w₁ s(⟨1, by decide⟩, ⟨2, by decide⟩) - w₂ s(⟨1, by decide⟩, ⟨2, by decide⟩))) +
        (w₁ s(⟨2, by decide⟩, ⟨3, by decide⟩) - w₂ s(⟨2, by decide⟩, ⟨3, by decide⟩)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h6 : |(w₁ s(⟨4, by decide⟩, ⟨5, by decide⟩) + w₁ s(⟨5, by decide⟩, ⟨6, by decide⟩)) -
      (w₂ s(⟨4, by decide⟩, ⟨5, by decide⟩) + w₂ s(⟨5, by decide⟩, ⟨6, by decide⟩))| ≤
      d4 + d5 := by
    have heq : (w₁ s(⟨4, by decide⟩, ⟨5, by decide⟩) + w₁ s(⟨5, by decide⟩, ⟨6, by decide⟩)) -
        (w₂ s(⟨4, by decide⟩, ⟨5, by decide⟩) + w₂ s(⟨5, by decide⟩, ⟨6, by decide⟩)) =
        (w₁ s(⟨4, by decide⟩, ⟨5, by decide⟩) - w₂ s(⟨4, by decide⟩, ⟨5, by decide⟩)) +
        (w₁ s(⟨5, by decide⟩, ⟨6, by decide⟩) - w₂ s(⟨5, by decide⟩, ⟨6, by decide⟩)) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hd0 : 0 ≤ d0 := abs_nonneg _
  have hd1 : 0 ≤ d1 := abs_nonneg _
  have hd2 : 0 ≤ d2 := abs_nonneg _
  have hd3 : 0 ≤ d3 := abs_nonneg _
  have hd4 : 0 ≤ d4 := abs_nonneg _
  have hd5 : 0 ≤ d5 := abs_nonneg _
  have hd6 : 0 ≤ d6 := abs_nonneg _
  linarith

/-- **Example 1 (exact sensitivity = 2)**: increasing the weight of edge `(n₁, n₂)` by `1` changes
two blue edges (`(n₁, n₂)` and `(n₁, n₄)`) by `1` each, witnessing exact `ℓ₁`-sensitivity `2`. -/
theorem sealfon_path8_l1_sensitivity_eq_two :
    l1Sensitivity (NeighboringWeights (pathGraph 8)) sealfonPath8Query = 2 := by
  refine le_antisymm (l1Sensitivity_le (by norm_num) sealfon_path8_l1_sensitivity_le_two) ?_
  let w₁ : Sym2 (Fin 8) → ℝ := fun _ => 0
  let w₂ : Sym2 (Fin 8) → ℝ := fun e => if e = s(⟨0, by decide⟩, ⟨1, by decide⟩) then 1 else 0
  have hnbr : NeighboringWeights (pathGraph 8) w₁ w₂ := by
    rw [neighboringWeights_iff]
    refine ⟨fun _ _ => le_rfl, fun e _ => ?_, ?_⟩
    · dsimp only [w₂]; split_ifs <;> norm_num
    · rw [path8_edgeFinset_eq,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp [w₁, w₂, Fin.ext_iff]
  have hval : ∑ i : Fin 7, |sealfonPath8Query w₁ i - sealfonPath8Query w₂ i| = 2 := by
    rw [Fin.sum_univ_seven]
    simp [sealfonPath8Query, w₁, w₂, Fin.ext_iff]
    norm_num
  rw [← hval]
  exact le_l1Sensitivity_of_neighboring sealfon_path8_l1_sensitivity_le_two hnbr

end PathGraphAndExampleOne

section LiteralLine689Counterexample

/-- Literal transcription of Algorithm 1 (`main.tex:689`), where the recursive starting set is
computed as `V_i := C_verts ∩ V₀'` instead of the intended `V_i := (C_verts ∪ S) ∩ V₀'`. -/
noncomputable def buildShortcutPlanLiteral689 {V : Type*} [DecidableEq V] {p : ℕ}
    (A : Finset V) (H : SimpleGraph V) (D : TreeDecompOn H A p) (V₀ : Finset V) :
    ShortcutPlan V := by
  classical
  exact if hbase : A.card ≤ 6 * (p + 1) then
    .leaf A H V₀
  else
    let t := (findSeparatorBagTimeM D).ret
    let S := D.bag t
    let V₀' := V₀ ∪ S
    let G_rem := (H.induce (A : Set V)).induce {x : A | x.1 ∈ S}ᶜ
    let comps : List G_rem.ConnectedComponent :=
      (Finset.univ : Finset G_rem.ConnectedComponent).toList
    let buildChild : (C : G_rem.ConnectedComponent) → ShortcutPlan V := fun C =>
      let C_verts : Finset V :=
        A.filter fun v => ∃ (hv : v ∈ A) (hns : v ∉ S),
          G_rem.connectedComponentMk ⟨⟨v, hv⟩, hns⟩ = C
      let A_i : Finset V := C_verts ∪ S
      let H_i : SimpleGraph V := componentSubgraph H C_verts S
      have hC_card : 2 * C_verts.card ≤ A.card := by
        have hspec := (findSeparatorBagTimeM_spec D).2.1.two_mul_ncard_le C
        have hcard_A : Nat.card (A : Set V) = A.card := by simp
        rw [hcard_A] at hspec
        have hle : C_verts.card ≤ C.supp.ncard := by
          let g : {y : A // y.1 ∉ S} → V := fun x => x.1.1
          have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
          have h1 : C.supp.ncard = (g '' C.supp).ncard :=
            (Set.ncard_image_of_injective C.supp hginj).symm
          rw [h1]
          have hsub : (C_verts : Set V) ⊆ g '' C.supp := by
            intro v hv
            rw [Finset.mem_coe, Finset.mem_filter] at hv
            obtain ⟨_, hvA, hns, hmk⟩ := hv
            exact ⟨⟨⟨v, hvA⟩, hns⟩, by rw [ConnectedComponent.mem_supp_iff]; exact hmk, rfl⟩
          calc C_verts.card = (C_verts : Set V).ncard := (Set.ncard_coe_finset C_verts).symm
            _ ≤ (g '' C.supp).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      have hS_card : S.card ≤ p + 1 := D.bag_card_le t
      have hAi_lt : A_i.card < A.card := by
        have h1 : A_i.card ≤ C_verts.card + S.card := Finset.card_union_le C_verts S
        omega
      have hHi_le : H_i ≤ H := fun _ _ h => (componentSubgraph_adj_iff.mp h).1
      have hAi_sub : A_i ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ A) (D.bag_subset t)
      have hHi_supp : ∀ ⦃u v : V⦄, H_i.Adj u v → u ∈ A_i ∧ v ∈ A_i := by
        intro u v huv
        rcases (componentSubgraph_adj_iff.mp huv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
        · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
        · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
      let D_i := (reduced_tree_decomposition D hHi_le hAi_sub hHi_supp).1
      -- Literal line 689 of `main.tex`: `V_i ← V(C_i) ∩ V₀'` (omitting `S`).
      let V_i := C_verts ∩ V₀'
      buildShortcutPlanLiteral689 A_i H_i D_i V_i
    .branch A H V₀ S (comps.map buildChild)
termination_by A.card

private lemma pathGraph_walk_index_diff_le {n : ℕ} :
    ∀ {u v : Fin n} (p : (pathGraph n).Walk u v),
      Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ p.length
  | _, _, .nil => by simp
  | a, _, .cons (v := b) hab q => by
    have hstep : Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 1 := by
      rcases pathGraph_adj_iff.mp hab with h1 | h2 <;> omega
    have hih := pathGraph_walk_index_diff_le q
    rw [Walk.length_cons]
    omega

private lemma mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β) (e : β) :
    ∀ l : List α, e ∈ l.foldr (fun ch acc => f ch ∪ acc) ∅ ↔ ∃ ch ∈ l, e ∈ f ch
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
    rw [mem_foldr_union_iff f e t]
    constructor
    · rintro (h | ⟨ch, hmem, he⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨ch, Or.inr hmem, he⟩
    · rintro ⟨ch, rfl | hmem, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨ch, hmem, he⟩

/-- Under literal line 689 (`V_i = C_i ∩ V₀'`) with initial `V₀ = ∅`, every recursive call keeps
`V_i = ∅`, so on any subgraph of `pathGraph n` with bag diameter `≤ 1` and width `1`, every edge
of the resulting shortcut graph has vertex-index span at most `11`. -/
private theorem buildShortcutPlanLiteral689_short_edges {n : ℕ} :
    ∀ (m : ℕ) (A : Finset (Fin n)) (H : SimpleGraph (Fin n)) (D : TreeDecompOn H A 1),
      A.card = m →
      H ≤ pathGraph n →
      (∀ ⦃u v : Fin n⦄, H.Adj u v → u ∈ A ∧ v ∈ A) →
      (∀ (t : Fin D.numBags) ⦃u v : Fin n⦄, u ∈ D.bag t → v ∈ D.bag t →
        Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 1) →
      ∀ ⦃u v : Fin n⦄, (buildShortcutPlanLiteral689 A H D ∅).graphTopology.Adj u v →
        Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 11 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A H D hcard hHle hHsupp hdiam u v huv
    unfold buildShortcutPlanLiteral689 at huv
    split_ifs at huv with hbase
    · rw [ShortcutPlan.graphTopology_adj_iff, ShortcutPlan.graph_leaf,
        ShortcutPlan.shortcutEdges_leaf] at huv
      rcases huv.2 with h1 | h2
      · rcases pathGraph_adj_iff.mp (hHle h1) with h | h <;> omega
      · -- `s(u, v) ∈ leafShortcutPairs A H` implies `H.Reachable u v` with `A.card ≤ 12`.
        have hr : H.Reachable u v := by
          have hr_out := mem_leafShortcutPairs_reachable h2
          have hout : s((s(u, v) : Sym2 (Fin n)).out.1, (s(u, v) : Sym2 (Fin n)).out.2) = s(u, v) :=
            Quot.out_eq s(u, v)
          rcases Sym2.eq_iff.mp hout with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rwa [h1, h2'] at hr_out
          · exact (by rwa [h1, h2'] at hr_out : H.Reachable v u).symm
        obtain ⟨P⟩ := hr
        let Q := P.toPath
        have hQ_nodup : Q.1.support.Nodup := Q.2.support_nodup
        have hQ_sub : Q.1.support.toFinset ⊆ A := by
          intro x hx
          rw [List.mem_toFinset] at hx
          cases hQ : Q.1 with
          | nil => exact (huv.1 rfl).elim
          | @cons a b _ hab r =>
            have hmem_pos : ∀ {y z : Fin n} (w : H.Walk y z), 1 ≤ w.length →
                ∀ t ∈ w.support, t ∈ A := by
              intro y z w
              induction w with
              | nil => intro hlen; simp at hlen
              | @cons y₁ y₂ z₁ h₁₂ w' ihw =>
                intro _ t ht
                simp only [Walk.support_cons, List.mem_cons] at ht
                rcases ht with rfl | ht'
                · exact (hHsupp h₁₂).1
                · cases w' with
                  | nil =>
                    simp only [Walk.support_nil, List.mem_singleton] at ht'
                    rw [ht']; exact (hHsupp h₁₂).2
                  | cons h₂₃ w'' => exact ihw (by simp) t ht'
            rw [hQ] at hx
            exact hmem_pos (Walk.cons hab r) (by simp) x hx
        have hlen_le : Q.1.length + 1 ≤ A.card := by
          have h1 : Q.1.support.length = Q.1.length + 1 := Walk.length_support Q.1
          have h2 : Q.1.support.toFinset.card = Q.1.support.length :=
            List.toFinset_card_of_nodup hQ_nodup
          have h3 : Q.1.support.toFinset.card ≤ A.card := Finset.card_le_card hQ_sub
          omega
        have hdiff := pathGraph_walk_index_diff_le (Q.1.mapLe hHle)
        rw [Walk.length_mapLe] at hdiff
        omega
    · rw [ShortcutPlan.graphTopology_adj_iff, ShortcutPlan.graph_branch,
        ShortcutPlan.shortcutEdges_branch, Finset.mem_union] at huv
      rcases huv.2 with h1 | hloc | hrest
      · rcases pathGraph_adj_iff.mp (hHle h1) with h | h <;> omega
      · have hS_end : u ∈ D.bag (findSeparatorBagTimeM D).ret ∧
            v ∈ D.bag (findSeparatorBagTimeM D).ret := by
          rcases mem_branchShortcutPairs_endpoints hloc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Finset.empty_union] at h1; exact ⟨h1, h2⟩
          · rw [Finset.empty_union] at h1; exact ⟨h2, h1⟩
        have h1 := hdiam (findSeparatorBagTimeM D).ret hS_end.1 hS_end.2
        omega
      · -- Edge comes from some recursive child, where `V_i = C_verts ∩ (∅ ∪ S) = ∅`!
        rw [mem_foldr_union_iff] at hrest
        obtain ⟨ch, hch_mem, hech⟩ := hrest
        rw [List.mem_map] at hch_mem
        obtain ⟨C, _, rfl⟩ := hch_mem
        dsimp only at hech
        let t := (findSeparatorBagTimeM D).ret
        let S := D.bag t
        let G_rem := (H.induce (A : Set (Fin n))).induce {x : A | x.1 ∈ S}ᶜ
        let C_verts : Finset (Fin n) :=
          A.filter fun v => ∃ (hv : v ∈ A) (hns : v ∉ S),
            G_rem.connectedComponentMk ⟨⟨v, hv⟩, hns⟩ = C
        have hC_disj_S : Disjoint C_verts S := by
          rw [Finset.disjoint_left]
          intro x hx
          obtain ⟨_, hns, _⟩ := (Finset.mem_filter.mp hx).2
          exact hns
        have hVi_empty : C_verts ∩ (∅ ∪ S) = ∅ := by
          rw [Finset.empty_union]
          exact Finset.disjoint_iff_inter_eq_empty.mp hC_disj_S
        have hC_card : 2 * C_verts.card ≤ A.card := by
          have hspec := (findSeparatorBagTimeM_spec D).2.1.two_mul_ncard_le C
          have hcard_A : Nat.card (A : Set (Fin n)) = A.card := by simp
          rw [hcard_A] at hspec
          have hle : C_verts.card ≤ C.supp.ncard := by
            let g : {y : A // y.1 ∉ S} → Fin n := fun x => x.1.1
            have hginj : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
            have h1 : C.supp.ncard = (g '' C.supp).ncard :=
              (Set.ncard_image_of_injective C.supp hginj).symm
            rw [h1]
            have hsub : (C_verts : Set (Fin n)) ⊆ g '' C.supp := by
              intro x hx
              rw [Finset.mem_coe, Finset.mem_filter] at hx
              obtain ⟨_, hvA, hns, hmk⟩ := hx
              exact ⟨⟨⟨x, hvA⟩, hns⟩, by rw [ConnectedComponent.mem_supp_iff]; exact hmk, rfl⟩
            calc C_verts.card = (C_verts : Set (Fin n)).ncard := (Set.ncard_coe_finset _).symm
              _ ≤ (g '' C.supp).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
        have hS_card : S.card ≤ 1 + 1 := D.bag_card_le t
        have hAi_lt : (C_verts ∪ S).card < m := by
          have h1 : (C_verts ∪ S).card ≤ C_verts.card + S.card := Finset.card_union_le _ _
          omega
        have hHi_le : componentSubgraph H C_verts S ≤ pathGraph n :=
          fun _ _ h => hHle (componentSubgraph_adj_iff.mp h).1
        have hHi_supp : ∀ ⦃a b : Fin n⦄, (componentSubgraph H C_verts S).Adj a b →
            a ∈ C_verts ∪ S ∧ b ∈ C_verts ∪ S := by
          intro a b hab
          rcases (componentSubgraph_adj_iff.mp hab).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
          · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
          · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
        have hAi_sub : C_verts ∪ S ⊆ A :=
          Finset.union_subset (Finset.filter_subset _ A) (D.bag_subset t)
        have hdiam_i : ∀ (s : Fin (reduced_tree_decomposition D (fun _ _ h =>
            (componentSubgraph_adj_iff.mp h).1) hAi_sub hHi_supp).1.numBags)
            ⦃a b : Fin n⦄,
            a ∈ (reduced_tree_decomposition D (fun _ _ h =>
              (componentSubgraph_adj_iff.mp h).1) hAi_sub hHi_supp).1.bag s →
            b ∈ (reduced_tree_decomposition D (fun _ _ h =>
              (componentSubgraph_adj_iff.mp h).1) hAi_sub hHi_supp).1.bag s →
            Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 1 := by
          intro s a b ha hb
          obtain ⟨t₀, ht₀⟩ := reduced_tree_decomposition_bag_subset D _ hAi_sub hHi_supp s
          exact hdiam t₀ (ht₀ ha) (ht₀ hb)
        have hech' : s(u, v) ∈ (buildShortcutPlanLiteral689 (C_verts ∪ S)
            (componentSubgraph H C_verts S)
            (reduced_tree_decomposition D (fun _ _ h => (componentSubgraph_adj_iff.mp h).1)
              hAi_sub hHi_supp).1 ∅).shortcutEdges := by
          change s(u, v) ∈ (buildShortcutPlanLiteral689 (C_verts ∪ S)
            (componentSubgraph H C_verts S)
            (reduced_tree_decomposition D (fun _ _ h => (componentSubgraph_adj_iff.mp h).1)
              hAi_sub hHi_supp).1 (C_verts ∩ (∅ ∪ S))).shortcutEdges at hech
          rwa [hVi_empty] at hech
        have hadj_ch : (buildShortcutPlanLiteral689 (C_verts ∪ S)
            (componentSubgraph H C_verts S)
            (reduced_tree_decomposition D (fun _ _ h => (componentSubgraph_adj_iff.mp h).1)
              hAi_sub hHi_supp).1 ∅).graphTopology.Adj u v :=
          (ShortcutPlan.graphTopology_adj_iff _).mpr ⟨huv.1, Or.inr hech'⟩
        exact ih _ hAi_lt _ _ _ rfl hHi_le hHi_supp hdiam_i hadj_ch

private lemma walk_index_diff_le_eleven_mul {n : ℕ} {G' : SimpleGraph (Fin n)}
    (hshort : ∀ ⦃a b : Fin n⦄, G'.Adj a b → Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 11) :
    ∀ {u v : Fin n} (p : G'.Walk u v), Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 11 * p.length
  | _, _, .nil => by simp
  | a, _, .cons (v := b) hab q => by
    have h1 := hshort hab
    have h2 := walk_index_diff_le_eleven_mul hshort q
    rw [Walk.length_cons]
    omega

/-- **Counterexample for literal line 689 of `main.tex`** (`V_i ← V(C_i) ∩ V₀'`):
On the 500-vertex path `P_500` with its canonical width-`1` tree decomposition, unit edge weights,
and `V₀ = ∅`, the literal line-689 shortcut graph `G'_lit` has every edge of index span at most
`11`, whereas `2 * max 2 ⌊log_{1.5} 500⌋ ≤ 30` (and `max 2 ⌊log_{1.5} 500⌋ ≤ 15`).
Consequently:
1. No `2 * max 2 ⌊log_{1.5} 500⌋`-hop walk connects vertices `0` and `499` in `G'_lit`, refuting
   Lemma 5 under the literal line-689 assignment.
2. For every vertex `v` of the top separator `S`, no `max 2 ⌊log_{1.5} 500⌋`-hop walk connects `v`
   to both `0` and `499`, refuting Lemma 4 under the literal line-689 assignment. -/
theorem literalLine689_fails_hop_bound :
    let G := pathGraph 500
    let D := pathTreeDecomp 500 (by decide)
    let w : Sym2 (Fin 500) → ℝ := fun _ => 1
    let planLit := buildShortcutPlanLiteral689 Finset.univ G D ∅
    let l₁ := max 2 (Nat.floor (Real.logb (3 / 2) (500 : ℝ)))
    let l₂ := 2 * l₁
    hopDist planLit.graphTopology (planLit.constructGraphWeight w) l₂
        ⟨0, by decide⟩ ⟨499, by decide⟩ ≠
      (G.vertexDist w ⟨0, by decide⟩ ⟨499, by decide⟩ : WithTop ℝ) ∧
    (∃ v ∈ planLit.topSep, ∃ u : Fin 500,
      hopDist planLit.graphTopology (planLit.constructGraphWeight w) l₁ v u ≠
        (G.vertexDist w v u : WithTop ℝ)) := by
  classical
  dsimp only
  set G := pathGraph 500
  set D := pathTreeDecomp 500 (by decide)
  set w : Sym2 (Fin 500) → ℝ := fun _ => 1
  set planLit := buildShortcutPlanLiteral689 Finset.univ G D ∅
  set l₁ := max 2 (Nat.floor (Real.logb (3 / 2) (500 : ℝ)))
  set l₂ := 2 * l₁
  have hshort : ∀ ⦃a b : Fin 500⦄, planLit.graphTopology.Adj a b →
      Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ 11 :=
    buildShortcutPlanLiteral689_short_edges (Finset.univ : Finset (Fin 500)).card Finset.univ G D
      rfl le_rfl (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun t _ _ hu hv => pathTreeDecomp_bag_diam_le_one (by decide) t hu hv)
  -- Show `log_{1.5} 500 < 16`, hence `l₁ ≤ 15` and `l₂ ≤ 30`.
  have hlog_lt : Real.logb (3 / 2) (500 : ℝ) < 16 := by
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)),
      ← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2)]
    refine Real.log_lt_log (by norm_num) ?_
    norm_num
  have hfloor_le : Nat.floor (Real.logb (3 / 2) (500 : ℝ)) ≤ 15 := by
    have hlt : Nat.floor (Real.logb (3 / 2) (500 : ℝ)) < 16 :=
      (Nat.floor_lt (Real.logb_nonneg (by norm_num) (by norm_num))).mpr hlog_lt
    omega
  have hl₁_le : l₁ ≤ 15 := by simp only [l₁]; omega
  have hl₂_le : l₂ ≤ 30 := by simp only [l₂]; omega
  constructor
  · -- Part 1: no `≤ 30`-hop walk from `0` to `499`, so `hopDist = ⊤ ≠ coe`.
    have htop : hopDist planLit.graphTopology (planLit.constructGraphWeight w) l₂
        ⟨0, by decide⟩ ⟨499, by decide⟩ = ⊤ := by
      by_contra hne
      obtain ⟨p, hlen⟩ := (hopDist_ne_top_iff _ _ _ _ _).mp hne
      have hdiff := walk_index_diff_le_eleven_mul hshort p
      change Int.natAbs ((0 : ℤ) - (499 : ℤ)) ≤ 11 * p.length at hdiff
      omega
    rw [htop]
    exact WithTop.top_ne_coe
  · -- Part 2: pick any `v ∈ planLit.topSep` (nonempty since `500 > 12` and bag has size 2).
    have htopSep_eq : planLit.topSep = D.bag (findSeparatorBagTimeM D).ret := by
      simp only [planLit]
      unfold buildShortcutPlanLiteral689
      simp
    have hv_ex : ∃ v : Fin 500, v ∈ planLit.topSep := by
      rw [htopSep_eq]
      set t := (findSeparatorBagTimeM D).ret
      have ht : t.1 < 499 := t.2
      exact ⟨⟨t.1, by omega⟩, Finset.mem_insert_self _ _⟩
    obtain ⟨v, hv⟩ := hv_ex
    have hv_lt : v.1 < 500 := v.2
    refine ⟨v, hv, ?_⟩
    by_cases hv250 : 250 ≤ v.1
    · refine ⟨⟨0, by decide⟩, ?_⟩
      have htop : hopDist planLit.graphTopology (planLit.constructGraphWeight w) l₁
          v ⟨0, by decide⟩ = ⊤ := by
        by_contra hne
        obtain ⟨p, hlen⟩ := (hopDist_ne_top_iff _ _ _ _ _).mp hne
        have hdiff := walk_index_diff_le_eleven_mul hshort p
        change Int.natAbs ((v.1 : ℤ) - (0 : ℤ)) ≤ 11 * p.length at hdiff
        omega
      rw [htop]
      exact WithTop.top_ne_coe
    · refine ⟨⟨499, by decide⟩, ?_⟩
      have htop : hopDist planLit.graphTopology (planLit.constructGraphWeight w) l₁
          v ⟨499, by decide⟩ = ⊤ := by
        by_contra hne
        obtain ⟨p, hlen⟩ := (hopDist_ne_top_iff _ _ _ _ _).mp hne
        have hdiff := walk_index_diff_le_eleven_mul hshort p
        change Int.natAbs ((v.1 : ℤ) - (499 : ℤ)) ≤ 11 * p.length at hdiff
        omega
      rw [htop]
      exact WithTop.top_ne_coe

end LiteralLine689Counterexample

section JointNonVacuityWitness

/-- Non-tree cyclic graph `C_4` on `Fin 4` with edges `0-1-2-3-0`, tree-width `2`. -/
def cycle4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp_all⟩

instance instDecidableRelCycle4Adj : DecidableRel cycle4.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)))

/-- Reduced width-`2` tree decomposition of `cycle4` with two bags `{0, 1, 2}` and `{0, 2, 3}`
connected by a single edge (`pathGraph 2`). -/
def cycle4TreeDecomp : TreeDecompOn cycle4 Finset.univ 2 where
  numBags := 2
  tree := pathGraph 2
  isTree := pathGraph_isTree 2 (by decide)
  bag t := if t = 0 then {0, 1, 2} else {0, 2, 3}
  bag_subset _ _ _ := Finset.mem_univ _
  bag_card_le t := by fin_cases t <;> decide
  vertex_cov v _ := by
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  edge_cov u v huv := by
    fin_cases u <;> fin_cases v <;> simp [cycle4] at huv
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  fiber_preconnected v _ := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · have hadj : (pathGraph 2).Adj a b := by
        fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
      exact Adj.reachable (G := (pathGraph 2).induce _) hadj

/-- `cycle4` has tree-width at most `2`. -/
theorem cycle4_hasTreewidthLe_two : HasTreewidthLe cycle4 2 := by
  refine ⟨2, cycle4TreeDecomp.tree, fun t => (cycle4TreeDecomp.bag t : Set (Fin 4)),
    ⟨cycle4TreeDecomp.isTree, ?_, fun u v hadj => cycle4TreeDecomp.edge_cov hadj,
      fun v => cycle4TreeDecomp.fiber_preconnected v (Finset.mem_univ v)⟩, fun t => ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact cycle4TreeDecomp.vertex_cov v (Finset.mem_univ v)
  · refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset]
    exact cycle4TreeDecomp.bag_card_le t

/-- Non-uniform positive edge weights on `cycle4`:
`w(0,1) = 1`, `w(1,2) = 2`, `w(2,3) = 3`, `w(3,0) = 5`. -/
def cycle4Weight (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 1) then 1
  else if e = s(1, 2) then 2
  else if e = s(2, 3) then 3
  else if e = s(3, 0) then 5
  else 0

lemma cycle4Weight_nonneg : ∀ e ∈ cycle4.edgeSet, 0 ≤ cycle4Weight e := by
  intro e _
  unfold cycle4Weight
  split_ifs <;> norm_num

private lemma walkLength_nonneg_of_nonneg {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) :
    ∀ {u v : V} (p : G.Walk u v), 0 ≤ SimpleGraph.walkLength w p
  | _, _, .nil => by rw [SimpleGraph.walkLength_nil]
  | _, _, .cons hadj q => by
    rw [SimpleGraph.walkLength_cons]
    exact add_nonneg (hw hadj) (walkLength_nonneg_of_nonneg hw q)

lemma cycle4_vertexDist_zero_two : cycle4.vertexDist cycle4Weight 0 2 = 3 := by
  have hw : ∀ ⦃a b : Fin 4⦄, cycle4.Adj a b → 0 ≤ cycle4Weight s(a, b) :=
    fun _ _ h => cycle4Weight_nonneg _ h
  have h01 : cycle4.Adj 0 1 := by decide
  have h12 : cycle4.Adj 1 2 := by decide
  let p02 : cycle4.Walk 0 2 := Walk.cons h01 (Walk.cons h12 Walk.nil)
  have hup : cycle4.vertexDist cycle4Weight 0 2 ≤ 3 := by
    have hle := SimpleGraph.vertexDist_le hw p02
    have hpw : SimpleGraph.walkLength cycle4Weight p02 = 3 := by
      simp [p02, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, cycle4Weight]
      norm_num
    linarith
  have hlow : 3 ≤ cycle4.vertexDist cycle4Weight 0 2 := by
    obtain ⟨q, hpath, hqw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw p02.reachable
    rw [← hqw]
    cases q with
    | @cons _ b _ h0b r =>
      have hb : b = 1 ∨ b = 3 := by fin_cases b <;> simp [cycle4] at h0b ⊢
      rcases hb with rfl | rfl
      · cases r with
        | @cons _ c _ h1c r' =>
          have hc : c = 0 ∨ c = 2 := by fin_cases c <;> simp [cycle4] at h1c ⊢
          have hr'_nn : 0 ≤ SimpleGraph.walkLength cycle4Weight r' :=
            walkLength_nonneg_of_nonneg hw r'
          rcases hc with rfl | rfl
          · exfalso
            have hnd := hpath.support_nodup
            simp [Walk.support_cons] at hnd
          · have h01_w : cycle4Weight s(0, 1) = 1 := by simp [cycle4Weight]
            have h12_w : cycle4Weight s(1, 2) = 2 := by simp [cycle4Weight]
            simp only [SimpleGraph.walkLength_cons, h01_w, h12_w]
            linarith
      · have h03_w : cycle4Weight s(0, 3) = 5 := by simp [cycle4Weight]
        have hr_nn : 0 ≤ SimpleGraph.walkLength cycle4Weight r :=
          walkLength_nonneg_of_nonneg hw r
        simp only [SimpleGraph.walkLength_cons, h03_w]
        linarith
  exact le_antisymm hup hlow

/-- **Joint non-vacuity witness** on the non-tree cyclic graph `C_4` (width `p = 2`, `|V| = 4`,
non-uniform positive weights `cycle4Weight`, `ε = 1`, `γ = 1 / 4`): simultaneously instantiates
**Theorem 1** (`main_theorem` & `main_theorem_of_hasTreewidthLe`), **Theorem 2**
(`apsd_time_complexity`), **Lemma 5** (`distance_preservation_all_pairs`), and **Lemma 6**
(`constructGraph_time_complexity`). -/
theorem main_theorem_joint_witness_cycle4 :
    HasTreewidthLe cycle4 2 ∧
    cycle4.vertexDist cycle4Weight 0 2 = 3 ∧
    IsPureDP (NeighboringWeights cycle4) (apsdMechanism cycle4 cycle4TreeDecomp 1) 1 ∧
    ENNReal.ofReal (3 / 4) ≤
      apsdMechanism cycle4 cycle4TreeDecomp 1 cycle4Weight
        {d : Fin 4 × Fin 4 → ℝ | ∀ u v : Fin 4, cycle4.Reachable u v →
          |d (u, v) - cycle4.vertexDist cycle4Weight u v| ≤
            11600 * Real.log (16 : ℝ) * 4 * (Real.log (4 : ℝ)) ^ 3} ∧
    ENNReal.ofReal (3 / 4) ≤
      apsdMechanism cycle4 cycle4TreeDecomp 1 cycle4Weight
        {d : Fin 4 × Fin 4 → ℝ | ∀ u v : Fin 4, cycle4.Reachable u v →
          |d (u, v) - cycle4.vertexDist cycle4Weight u v| ≤
            46400 * Real.log (4 : ℝ) * 4 * (Real.log (4 : ℝ)) ^ 4} ∧
    ((apsdTimeM cycle4 cycle4TreeDecomp cycle4Weight (fun _ => 0)).time : ℝ) ≤
      54 * (4 : ℝ) ^ 3 * Real.log (4 : ℝ) := by
  have hmain := main_theorem cycle4 cycle4TreeDecomp (ε := 1) zero_lt_one
  have h1 := hmain.2.1 (γ := 1 / 4) (by norm_num) (by norm_num) cycle4Weight_nonneg
  have h2 := hmain.2.2 (γ := 1 / 4) (by norm_num) (by norm_num) cycle4Weight_nonneg
  have htime := apsd_time_complexity cycle4 cycle4TreeDecomp cycle4Weight (fun _ => 0) (by decide)
  norm_num at h1 h2
  have htime' : ((apsdTimeM cycle4 cycle4TreeDecomp cycle4Weight (fun _ => 0)).time : ℝ) ≤
      54 * (4 : ℝ) ^ 3 * Real.log (4 : ℝ) := by
    simpa [Fintype.card_fin] using htime
  exact ⟨cycle4_hasTreewidthLe_two, cycle4_vertexDist_zero_two, hmain.1, h1, h2, htime'⟩

end JointNonVacuityWitness

end Papers.arxiv_2306_05916
