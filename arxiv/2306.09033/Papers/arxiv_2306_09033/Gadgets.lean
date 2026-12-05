module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoham Letzter, Natasha Morrison, "Directed
   cycles with zero weight in Zpk", arXiv:2306.09033, https://arxiv.org/abs/2306.09033, DOI:
   https://doi.org/10.1016/j.jctb.2024.05.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09033.Defs
public import Mathlib.Data.List.Lex
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.PiLex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Gadgets, Useful Sequences, and Extremal Bounds

Formalization of Section 3 (`sec:gad`) of Letzter and Morrison, *Directed cycles with zero weight
in $\mathbb{Z}_p^k$* (`arXiv:2306.09033`), together with the universal finiteness upper bound on
$f(A)$ (yielding $f_p(1) \le 6p$) and the Section 1 lower bound $f_p(k) > (p-1)k$.

## Main declarations

- `hasZeroSumCycle_of_subsumFinset_eq_addSubgroup`, `hasZeroSumCycle_of_subsumFinset_eq_univ`:
  Lemma `lem:sigmall` (rich pairwise vertex-disjoint gadget families produce zero-sum cycles).
- `hasZeroSumCycle_potential_shift`, `exists_weighting_zero_out_edges`: Lemma `lem:zero-vertex`
  (potential shift zeroing all out-edges of a fixed vertex while preserving cycle and gadget
  weights).
- `hasZeroSumCycleProp_six_mul_card`, `exists_hasZeroSumCycleProp`,
  `zeroSumCycleNum_le_six_mul_card`, `fp_one_le`: universal finiteness bound $f(A) \le 6|A|$ and
  base case $f_p(1) \le 6p$.
- `fp_gt_mul_pred`, `fp_ge_mul_pred`: Section 1 lower bound $f_p(k) > (p-1)k$.
- `GadgetSeqValid`, `gadgetSeqVals`, `gadgetSeqVerts`, `gadgetSeqStab`, `gadgetSeqDim`,
  `gadgetSeqProfile`, `IsUseful`, `IsUsefulReduced`, `exists_isUsefulReduced`: useful and reduced
  gadget sequences.
- `useful_edge_weight_mem_stabilizer`: Lemma `lem:gadseq` part (i).
- `gadseq_strict_decreasing_counterexample`: explicit counterexample on `Fin 4` (`p = 5, k = 1,
  t = 2`) showing literal strict decrease in Lemma `lem:gadseq` part (ii) fails without remaining
  vertices outside `{v₀} ∪ ⋃_{j ≤ i} V_j`.
- `useful_dim_pos_of_two_outside`, `useful_dim_strict_decreasing`: sharp repaired Lemma
  `lem:gadseq` part (ii).

## Source correspondence

- Section 1 (`sec:intro`), `zero-cycle4.tex:202`: lower bound $f(\mathbb{Z}_p^k) \ge (p-1)k$.
- Section 3 (`sec:gad`), `zero-cycle4.tex:337-455`: `lem:sigmall`, `lem:zero-vertex`, useful and
  reduced sequences of gadget families, and `lem:gadseq`.
-/

namespace Papers.arxiv_2306_09033

open scoped Pointwise

public section

section BasicGadgetAPI

variable {V A : Type*}

private lemma mem_P_of_head (g : Gadget V) : g.u ∈ g.P :=
  List.mem_of_head? g.hP.head?_eq

private lemma mem_P_of_last (g : Gadget V) : g.v ∈ g.P :=
  List.mem_of_getLast? g.hP.getLast?_eq

private lemma u_mem_verts [DecidableEq V] (g : Gadget V) : g.u ∈ g.verts := by
  rw [Gadget.verts_def]
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr (mem_P_of_head g))

private lemma v_mem_verts [DecidableEq V] (g : Gadget V) : g.v ∈ g.verts := by
  rw [Gadget.verts_def]
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr (mem_P_of_last g))

private lemma verts_nonempty [DecidableEq V] (g : Gadget V) : g.verts.Nonempty :=
  ⟨g.u, u_mem_verts g⟩

private lemma mem_verts_of_mem_P [DecidableEq V] {g : Gadget V} {x : V} (hx : x ∈ g.P) :
    x ∈ g.verts := by
  rw [Gadget.verts_def]
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)

private lemma mem_verts_of_mem_Q [DecidableEq V] {g : Gadget V} {x : V} (hx : x ∈ g.Q) :
    x ∈ g.verts := by
  rw [Gadget.verts_def]
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)

private lemma isDirectedCycle_pair {x y : V} (hxy : x ≠ y) :
    (completeLooplessDigraph V).IsDirectedCycle [x, y] := by
  rw [Digraph.isDirectedCycle_def]
  refine ⟨List.cons_ne_nil x [y], ?_, ?_, ?_⟩
  · simp [hxy]
  · simp [hxy]
  · simp [hxy.symm]

private lemma cycleWeight_pair [AddCommMonoid A] (w : V → V → A) (x y : V) :
    cycleWeight w [x, y] = w x y + w y x := by
  rw [cycleWeight_cons]
  simp

private lemma pathWeight_mem_addSubgroup [AddCommGroup A] {w : V → V → A} {H : AddSubgroup A}
    {P : List V} (hP : (completeLooplessDigraph V).IsDirectedPath P)
    (hw : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → w x y ∈ H) :
    pathWeight w P ∈ H := by
  induction P with
  | nil =>
    rw [pathWeight_nil]
    exact H.zero_mem
  | cons u rest ih =>
    cases rest with
    | nil =>
      rw [pathWeight_singleton]
      exact H.zero_mem
    | cons v rest' =>
      rw [pathWeight_cons_cons]
      have hchain := List.isChain_cons_cons.mp hP.isChain
      have huv : u ≠ v := (completeLooplessDigraph_adj u v).mp hchain.1
      have h1 : w u v ∈ H :=
        hw u List.mem_cons_self v (List.mem_cons_of_mem u List.mem_cons_self) huv
      have hrest : (completeLooplessDigraph V).IsDirectedPath (v :: rest') := by
        rw [Digraph.isDirectedPath_def]
        exact ⟨List.cons_ne_nil v rest', (List.nodup_cons.mp hP.nodup).2, hchain.2⟩
      exact H.add_mem h1 (ih hrest fun a ha b hb hab ↦
        hw a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb) hab)

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {Q : Multiset β}
    (hQ : Q ≤ S.map f) : ∃ R ≤ S, R.map f = Q := by
  induction Q using Multiset.induction generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, rfl⟩
  | cons b Q ih =>
    have hb : b ∈ S.map f := Multiset.mem_of_le hQ (Multiset.mem_cons_self b Q)
    obtain ⟨a, haS, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hQ
    obtain ⟨R, hRS', rfl⟩ := ih hQ
    exact ⟨a ::ₘ R, Multiset.cons_le_cons a hRS', Multiset.map_cons f a R⟩

private lemma exists_subset_isReduced_subsumFinset_eq [AddCommGroup A] [DecidableEq A]
    (w : V → V → A) (G : Finset (Gadget V)) :
    ∃ G' ⊆ G, IsReduced (G'.val.map (Gadget.val w)) ∧
      (G'.val.map (Gadget.val w)).subsumFinset = (G.val.map (Gadget.val w)).subsumFinset := by
  obtain ⟨U', hU'le, hU'red, hU'eq⟩ :=
    exists_reduced_subset_subsumFinset_eq (G.val.map (Gadget.val w))
  obtain ⟨R, hRle, hRmap⟩ := exists_le_of_le_map (Gadget.val w) hU'le
  have hRnodup : R.Nodup := Multiset.nodup_of_le hRle G.nodup
  refine ⟨⟨R, hRnodup⟩, ?_, ?_, ?_⟩
  · intro g hg
    exact Multiset.mem_of_le hRle hg
  · simpa [hRmap] using hU'red
  · simpa [hRmap] using hU'eq

end BasicGadgetAPI

section RichGadgets

variable {V A : Type*}

private lemma flatten_ne_nil_of_forall {Ps : List (List V)} (hPs : Ps ≠ [])
    (hne : ∀ P ∈ Ps, P ≠ []) : Ps.flatten ≠ [] := by
  cases Ps with
  | nil => exact absurd rfl hPs
  | cons P rest =>
    simp only [List.flatten_cons]
    exact List.append_ne_nil_of_left_ne_nil (hne P List.mem_cons_self) _

private lemma flatten_head?_of_forall {P : List V} {Ps : List (List V)} {u : V}
    (hP : P.head? = some u) : (P :: Ps).flatten.head? = some u := by
  cases P with
  | nil => simp at hP
  | cons a rest => simpa using hP

private lemma flatten_getLast?_of_forall :
    ∀ {Ps : List (List V)} {v : V} (hPs : Ps ≠ []),
      (∀ P ∈ Ps, P ≠ []) → (Ps.getLast hPs).getLast? = some v → Ps.flatten.getLast? = some v
  | [], _, hPs, _, _ => absurd rfl hPs
  | [P], v, _, _, hlast => by simpa using hlast
  | P :: Q :: rest, v, _, hne, hlast => by
    have hQr_ne : Q :: rest ≠ [] := List.cons_ne_nil Q rest
    have hQr_flat_ne : (Q :: rest).flatten ≠ [] :=
      flatten_ne_nil_of_forall hQr_ne fun R hR ↦ hne R (List.mem_cons_of_mem P hR)
    rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ hQr_flat_ne]
    exact flatten_getLast?_of_forall hQr_ne
      (fun R hR ↦ hne R (List.mem_cons_of_mem P hR))
      (by simpa [List.getLast_cons hQr_ne] using hlast)

private lemma flatten_isChain_of_disjoint :
    ∀ {Ps : List (List V)},
      (∀ P ∈ Ps, (completeLooplessDigraph V).IsDirectedPath P) →
      Ps.Pairwise List.Disjoint →
      Ps.flatten.IsChain (completeLooplessDigraph V).Adj
  | [], _, _ => by simp
  | [P], hpath, _ => by
    simpa using (hpath P List.mem_cons_self).isChain
  | P :: Q :: rest, hpath, hdisj => by
    rw [List.flatten_cons, List.isChain_append]
    have hP := hpath P List.mem_cons_self
    have hQ := hpath Q (List.mem_cons_of_mem P List.mem_cons_self)
    have hpair := List.pairwise_cons.mp hdisj
    refine ⟨hP.isChain, flatten_isChain_of_disjoint
      (fun R hR ↦ hpath R (List.mem_cons_of_mem P hR)) hpair.2, ?_⟩
    intro x hx y hy
    rw [completeLooplessDigraph_adj]
    have hxP : x ∈ P := List.mem_of_getLast? hx
    have hQne : Q ≠ [] := hQ.ne_nil
    have hyQ : y ∈ Q := by
      have hhead : (Q :: rest).flatten.head? = Q.head? := by
        cases Q with
        | nil => exact absurd rfl hQne
        | cons q qt => rfl
      rw [hhead] at hy
      exact List.mem_of_head? hy
    intro hxy
    subst hxy
    exact hpair.1 Q List.mem_cons_self hxP hyQ

private lemma pathWeight_flatten_finRange [AddCommMonoid A] (w : V → V → A) :
    ∀ (m : ℕ) (R : Fin (m + 1) → List V) (u v : Fin (m + 1) → V),
      (∀ i, (R i).head? = some (u i)) →
      (∀ i, (R i).getLast? = some (v i)) →
      pathWeight w (((List.finRange (m + 1)).map R).flatten) =
        (∑ i : Fin (m + 1), pathWeight w (R i)) +
          ∑ i : Fin m, w (v i.castSucc) (u i.succ)
  | 0, R, u, v, _, _ => by
    simp [List.finRange_succ]
  | m + 1, R, u, v, hu, hv => by
    have hrange : List.finRange (m + 2) = 0 :: (List.finRange (m + 1)).map Fin.succ :=
      List.finRange_succ
    rw [hrange, List.map_cons, List.flatten_cons, List.map_map]
    set L := ((List.finRange (m + 1)).map (R ∘ Fin.succ)).flatten
    have hLhead : L.head? = some (u (Fin.succ 0)) := by
      have hr : List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ := List.finRange_succ
      dsimp only [L]
      rw [hr, List.map_cons]
      exact flatten_head?_of_forall (hu (Fin.succ 0))
    cases hL : L with
    | nil =>
      rw [hL] at hLhead
      simp at hLhead
    | cons q qt =>
      rw [hL] at hLhead
      simp only [List.head?_cons, Option.some.injEq] at hLhead
      subst hLhead
      have hR0ne : R 0 ≠ [] := by
        intro h; have := hu 0; rw [h] at this; simp at this
      have hR0last : (R 0).getLast hR0ne = v 0 := by
        have := hv 0
        rw [List.getLast?_eq_some_getLast hR0ne, Option.some.injEq] at this
        exact this
      rw [pathWeight_append_cons, pathWeight_append_singleton w (R 0) hR0ne, hR0last, ← hL]
      have ih := pathWeight_flatten_finRange w m (R ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
        (fun i ↦ hu i.succ) (fun i ↦ hv i.succ)
      rw [ih, Fin.sum_univ_succ (f := fun i : Fin (m + 2) ↦ pathWeight w (R i)),
        Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦ w (v i.castSucc) (u i.succ))]
      simp only [Function.comp_apply, Fin.castSucc_zero, Fin.castSucc_succ]
      abel

private lemma cycleWeight_flatten_finRange [AddCommMonoid A] (w : V → V → A)
    {m : ℕ} (R : Fin (m + 1) → List V) (u v : Fin (m + 1) → V)
    (hu : ∀ i, (R i).head? = some (u i)) (hv : ∀ i, (R i).getLast? = some (v i)) :
    cycleWeight w (((List.finRange (m + 1)).map R).flatten) =
      (∑ i : Fin (m + 1), pathWeight w (R i)) +
        (∑ i : Fin m, w (v i.castSucc) (u i.succ)) +
        w (v (Fin.last m)) (u 0) := by
  set Ps := (List.finRange (m + 1)).map R
  have hPs_ne : Ps ≠ [] := by
    simp [Ps, List.finRange_succ]
  have hne : ∀ P ∈ Ps, P ≠ [] := by
    intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    intro hnil
    have := hu i
    rw [hnil] at this
    simp at this
  have hhead : Ps.flatten.head? = some (u 0) := by
    have hr : List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ := List.finRange_succ
    dsimp only [Ps]
    rw [hr, List.map_cons]
    exact flatten_head?_of_forall (hu 0)
  have hlast_Ps : Ps.getLast hPs_ne = R (Fin.last m) := by
    have hfr_ne : List.finRange (m + 1) ≠ [] := by simp [List.finRange_succ]
    dsimp only [Ps]
    rw [List.getLast_map hPs_ne]
    congr 1
    rw [List.getLast_eq_getElem]
    simp [Fin.last]
  have hlast : Ps.flatten.getLast? = some (v (Fin.last m)) := by
    refine flatten_getLast?_of_forall hPs_ne hne ?_
    rw [hlast_Ps]
    exact hv (Fin.last m)
  cases hC : Ps.flatten with
  | nil =>
    rw [hC] at hhead
    simp at hhead
  | cons a rest =>
    rw [hC] at hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [cycleWeight_cons, pathWeight_append_singleton w (u 0 :: rest) (List.cons_ne_nil _ _)]
    have hgl : (u 0 :: rest).getLast (List.cons_ne_nil _ _) = v (Fin.last m) := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast
      exact hlast
    rw [hgl, ← hC, pathWeight_flatten_finRange w m R u v hu hv]

/-- Subspace-restricted version of Lemma `lem:sigmall`: if `G` is a nonempty pairwise
vertex-disjoint family of gadgets, every edge between distinct vertices in `⋃ g ∈ G, V(g)` has
weight in an additive subgroup `H`, and every element of `H` occurs as a subset sum of the gadget
values, then the weighting admits a zero-sum directed cycle. -/
theorem hasZeroSumCycle_of_subsumFinset_eq_addSubgroup
    [DecidableEq V] [AddCommGroup A] [DecidableEq A]
    {w : V → V → A} {H : AddSubgroup A} {G : Finset (Gadget V)}
    (hGne : G.Nonempty)
    (hdisj : (G : Set (Gadget V)).Pairwise fun g₁ g₂ ↦ Disjoint g₁.verts g₂.verts)
    (hwH : ∀ x ∈ G.biUnion Gadget.verts, ∀ y ∈ G.biUnion Gadget.verts, x ≠ y → w x y ∈ H)
    (hHsub : ∀ a ∈ H, a ∈ (G.val.map (Gadget.val w)).subsumFinset) :
    HasZeroSumCycle w := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hGne)
  let e : Fin (m + 1) ≃ G := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm])).symm
  let g : Fin (m + 1) → Gadget V := fun i ↦ (e i).val
  have hg_mem : ∀ i, g i ∈ G := fun i ↦ (e i).prop
  have hg_inj : Function.Injective g := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hg_disj : ∀ i j, i ≠ j → Disjoint (g i).verts (g j).verts := fun i j hij ↦
    hdisj (hg_mem i) (hg_mem j) (hg_inj.ne hij)
  have hGval : G.val = (Finset.univ : Finset (Fin (m + 1))).val.map g := by
    have hmap : (Finset.univ : Finset (Fin (m + 1))).map ⟨g, hg_inj⟩ = G := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact hg_mem i
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [g]⟩
    simpa [Finset.map_val] using congrArg Finset.val hmap.symm
  have hmemU : ∀ i, ∀ x ∈ (g i).verts, x ∈ G.biUnion Gadget.verts := fun i x hx ↦
    Finset.mem_biUnion.mpr ⟨g i, hg_mem i, hx⟩
  have hPmemH : ∀ i, pathWeight w (g i).P ∈ H := fun i ↦
    pathWeight_mem_addSubgroup (g i).hP.isDirectedPath fun x hx y hy hxy ↦
      hwH x (hmemU i x (mem_verts_of_mem_P hx)) y (hmemU i y (mem_verts_of_mem_P hy)) hxy
  have hbridgememH : ∀ i : Fin m, w (g i.castSucc).v (g i.succ).u ∈ H := by
    intro i
    have hne : (g i.castSucc).v ≠ (g i.succ).u := by
      intro heq
      have hd := hg_disj i.castSucc i.succ Fin.castSucc_lt_succ.ne
      exact Finset.disjoint_left.mp hd (v_mem_verts (g i.castSucc)) (heq ▸ u_mem_verts (g i.succ))
    exact hwH _ (hmemU _ _ (v_mem_verts _)) _ (hmemU _ _ (u_mem_verts _)) hne
  have hclose_ne : (g (Fin.last m)).v ≠ (g 0).u := by
    by_cases hm0 : m = 0
    · subst hm0
      exact (g 0).huv.symm
    · intro heq
      have hne0 : Fin.last m ≠ (0 : Fin (m + 1)) := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_zero] at this
        exact hm0 this
      have hd := hg_disj (Fin.last m) 0 hne0
      exact Finset.disjoint_left.mp hd (v_mem_verts (g (Fin.last m))) (heq ▸ u_mem_verts (g 0))
  have hclosememH : w (g (Fin.last m)).v (g 0).u ∈ H :=
    hwH _ (hmemU _ _ (v_mem_verts _)) _ (hmemU _ _ (u_mem_verts _)) hclose_ne
  let target : A :=
    -(∑ i : Fin (m + 1), pathWeight w (g i).P) -
      (∑ i : Fin m, w (g i.castSucc).v (g i.succ).u) -
      w (g (Fin.last m)).v (g 0).u
  have htargetH : target ∈ H :=
    H.sub_mem (H.sub_mem (H.neg_mem (H.sum_mem fun i _ ↦ hPmemH i))
      (H.sum_mem fun i _ ↦ hbridgememH i)) hclosememH
  have htarget_mem : target ∈ (Finset.univ.val.map fun i ↦ (g i).val w).subsumFinset := by
    have h := hHsub target htargetH
    rwa [hGval, Multiset.map_map] at h
  rw [Multiset.subsumFinset_map_fin, Finset.mem_image] at htarget_mem
  obtain ⟨I, _, hIsum⟩ := htarget_mem
  let R : Fin (m + 1) → List V := fun i ↦ if i ∈ I then (g i).Q else (g i).P
  have hRpath : ∀ i, (completeLooplessDigraph V).IsDirectedPathFromTo (R i) (g i).u (g i).v := by
    intro i; dsimp only [R]; split_ifs
    · exact (g i).hQ
    · exact (g i).hP
  have hRverts : ∀ i, ∀ x ∈ R i, x ∈ (g i).verts := by
    intro i x hx; dsimp only [R] at hx; split_ifs at hx
    · exact mem_verts_of_mem_Q hx
    · exact mem_verts_of_mem_P hx
  have hRwt : ∀ i, pathWeight w (R i) =
      pathWeight w (g i).P + if i ∈ I then (g i).val w else 0 := by
    intro i; dsimp only [R]; split_ifs
    · rw [Gadget.val_def]; abel
    · rw [add_zero]
  let Ps : List (List V) := (List.finRange (m + 1)).map R
  have hPs_ne : Ps ≠ [] := by simp [Ps, List.finRange_succ]
  have hPs_path : ∀ P ∈ Ps, (completeLooplessDigraph V).IsDirectedPath P := by
    intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    exact (hRpath i).isDirectedPath
  have hPs_disj : Ps.Pairwise List.Disjoint := by
    dsimp only [Ps]
    rw [List.pairwise_map]
    refine (List.nodup_finRange (m + 1)).imp fun {i j} hij x hxi hxj ↦ ?_
    exact Finset.disjoint_left.mp (hg_disj i j hij) (hRverts i x hxi) (hRverts j x hxj)
  rw [hasZeroSumCycle_iff]
  refine ⟨Ps.flatten, ?_, ?_⟩
  · rw [Digraph.isDirectedCycle_def]
    have hne : Ps.flatten ≠ [] :=
      flatten_ne_nil_of_forall hPs_ne fun P hP ↦ (hPs_path P hP).ne_nil
    refine ⟨hne, ?_, flatten_isChain_of_disjoint hPs_path hPs_disj, ?_⟩
    · rw [List.nodup_flatten]
      exact ⟨fun P hP ↦ (hPs_path P hP).nodup, hPs_disj⟩
    · rw [completeLooplessDigraph_adj]
      have hhead : Ps.flatten.head? = some (g 0).u := by
        have hr : List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ := List.finRange_succ
        dsimp only [Ps]
        rw [hr, List.map_cons]
        exact flatten_head?_of_forall (hRpath 0).head?_eq
      have hlast_Ps : Ps.getLast hPs_ne = R (Fin.last m) := by
        dsimp only [Ps]
        rw [List.getLast_map hPs_ne]
        congr 1
        rw [List.getLast_eq_getElem]
        simp [Fin.last]
      have hlast : Ps.flatten.getLast? = some (g (Fin.last m)).v := by
        refine flatten_getLast?_of_forall hPs_ne (fun P hP ↦ (hPs_path P hP).ne_nil) ?_
        rw [hlast_Ps]
        exact (hRpath (Fin.last m)).getLast?_eq
      have hh : Ps.flatten.head hne = (g 0).u := by
        rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead
        exact hhead
      have hl : Ps.flatten.getLast hne = (g (Fin.last m)).v := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
        exact hlast
      rw [hh, hl]
      exact hclose_ne
  · rw [cycleWeight_flatten_finRange w R (fun i ↦ (g i).u) (fun i ↦ (g i).v)
      (fun i ↦ (hRpath i).head?_eq) (fun i ↦ (hRpath i).getLast?_eq)]
    have hsumR : ∑ i : Fin (m + 1), pathWeight w (R i) =
        (∑ i : Fin (m + 1), pathWeight w (g i).P) + ∑ i ∈ I, (g i).val w := by
      simp_rw [hRwt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsumR, hIsum]
    dsimp only [target]
    abel

/-- Lemma `lem:sigmall`: if `G` is a nonempty pairwise vertex-disjoint family of gadgets whose
subset-sum set equals all of `A`, then the weighting `w` admits a zero-sum directed cycle. -/
theorem hasZeroSumCycle_of_subsumFinset_eq_univ
    [DecidableEq V] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {w : V → V → A} {G : Finset (Gadget V)}
    (hGne : G.Nonempty)
    (hdisj : (G : Set (Gadget V)).Pairwise fun g₁ g₂ ↦ Disjoint g₁.verts g₂.verts)
    (hsum : (G.val.map (Gadget.val w)).subsumFinset = Finset.univ) :
    HasZeroSumCycle w :=
  hasZeroSumCycle_of_subsumFinset_eq_addSubgroup (H := ⊤) hGne hdisj
    (fun _ _ _ _ _ ↦ trivial)
    (fun a _ ↦ hsum.symm ▸ Finset.mem_univ a)

/-- Corollary of Lemma `lem:sigmall` for a nontrivial finite abelian group `A`, where nonemptiness
of `G` follows automatically from `Σ(S) = A`. -/
theorem hasZeroSumCycle_of_subsumFinset_eq_univ_of_nontrivial
    [DecidableEq V] [AddCommGroup A] [Fintype A] [DecidableEq A] [Nontrivial A]
    {w : V → V → A} {G : Finset (Gadget V)}
    (hdisj : (G : Set (Gadget V)).Pairwise fun g₁ g₂ ↦ Disjoint g₁.verts g₂.verts)
    (hsum : (G.val.map (Gadget.val w)).subsumFinset = Finset.univ) :
    HasZeroSumCycle w := by
  have hGne : G.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hmem : a ∈ ({0} : Finset A) := by
      have : a ∈ ((∅ : Finset (Gadget V)).val.map (Gadget.val w)).subsumFinset := by
        rw [hsum]; exact Finset.mem_univ a
      simpa using this
    exact ha (Finset.mem_singleton.mp hmem)
  exact hasZeroSumCycle_of_subsumFinset_eq_univ hGne hdisj hsum

end RichGadgets

section ZeroOutEdges

variable {V A : Type*}

/-- Shifting edge weights by a vertex potential `φ` preserves existence of a zero-sum cycle. -/
theorem hasZeroSumCycle_potential_shift [AddCommGroup A] (w : V → V → A) (φ : V → A) :
    HasZeroSumCycle (fun x y ↦ w x y + φ x - φ y) ↔ HasZeroSumCycle w := by
  simp only [hasZeroSumCycle_iff, cycleWeight_potential_shift]

/-- Lemma `lem:zero-vertex`: given a zero-sum-cycle-free weighting `w` and a vertex `v₀`, there
exists a zero-sum-cycle-free weighting `w'` such that `w' v₀ u = 0` for all `u ≠ v₀` and every
gadget has the same value under `w'` as under `w`. -/
theorem exists_weighting_zero_out_edges [AddCommGroup A] (w : V → V → A)
    (hw : ¬ HasZeroSumCycle w) (v₀ : V) :
    ∃ w' : V → V → A,
      (∀ u : V, u ≠ v₀ → w' v₀ u = 0) ∧
      ¬ HasZeroSumCycle w' ∧
      ∀ g : Gadget V, g.val w' = g.val w := by
  classical
  let φ : V → A := fun x ↦ if x = v₀ then 0 else w v₀ x
  refine ⟨fun x y ↦ w x y + φ x - φ y, ?_, ?_, ?_⟩
  · intro u hu
    simp [φ, hu]
  · rwa [hasZeroSumCycle_potential_shift]
  · intro g
    exact Gadget.val_potential_shift w φ g

end ZeroOutEdges

section UniversalAndLowerBounds

/-- Universal finiteness upper bound: every `A`-weighted loopless complete digraph on `6 |A|`
vertices contains a zero-sum directed cycle. -/
theorem hasZeroSumCycleProp_six_mul_card.{u} (A : Type u) [AddCommGroup A] [Fintype A] :
    HasZeroSumCycleProp A (6 * Fintype.card A) := by
  suffices h : ∀ (n : ℕ) (B : Type u) [AddCommGroup B] [Fintype B],
      Fintype.card B = n → HasZeroSumCycleProp B (6 * n) from h (Fintype.card A) A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hn
    classical
    have hn_pos : 0 < n := hn ▸ Fintype.card_pos_iff.mpr ⟨0⟩
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hn1)
      rw [hasZeroSumCycleProp_def]
      intro w
      let v0 : Fin (6 * n) := ⟨0, by omega⟩
      let v1 : Fin (6 * n) := ⟨1, by omega⟩
      have h01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
      rw [hasZeroSumCycle_iff]
      exact ⟨[v0, v1], isDirectedCycle_pair h01, Subsingleton.elim _ _⟩
    · have hn2 : 2 ≤ n := by omega
      have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rw [hasZeroSumCycleProp_def]
      intro w
      by_contra hw
      let V := Fin (6 * n)
      let Valid3 : Finset (Gadget V) → Prop := fun G ↦
        ((G : Set (Gadget V)).Pairwise fun g₁ g₂ ↦ Disjoint g₁.verts g₂.verts) ∧
        ∀ g ∈ G, g.verts.card = 3
      let S : Set ℕ :=
        {m : ℕ | ∃ G : Finset (Gadget V),
          Valid3 G ∧ (G.val.map (Gadget.val w)).subsumFinset.card = m}
      have hSne : S.Nonempty := ⟨1, ∅, ⟨by simp, by simp⟩, by simp⟩
      have hSbdd : BddAbove S := by
        refine ⟨n, ?_⟩
        rintro m ⟨G, _, rfl⟩
        exact (Finset.card_le_univ _).trans_eq hn
      obtain ⟨G₀, hG₀valid, hG₀card⟩ := Nat.sSup_mem hSne hSbdd
      obtain ⟨G, hGsub, hGred, hGeq⟩ := exists_subset_isReduced_subsumFinset_eq w G₀
      have hGvalid : Valid3 G :=
        ⟨hG₀valid.1.mono (Finset.coe_subset.mpr hGsub), fun g hg ↦ hG₀valid.2 g (hGsub hg)⟩
      set U := G.val.map (Gadget.val w)
      have hGmax : ∀ G' : Finset (Gadget V), Valid3 G' →
          (G'.val.map (Gadget.val w)).subsumFinset.card ≤ U.subsumFinset.card := by
        intro G' hG'
        rw [show U.subsumFinset.card = sSup S by rw [hGeq, hG₀card]]
        exact le_csSup hSbdd ⟨G', hG', rfl⟩
      have hGcard_lt : G.card < n := by
        have h := hGred.card_lt_fintype_card
        simpa [U, hn] using h
      set W : Finset V := G.biUnion Gadget.verts
      have hWcard : W.card ≤ 3 * G.card := by
        calc W.card ≤ ∑ g ∈ G, g.verts.card := Finset.card_biUnion_le
          _ = ∑ _g ∈ G, 3 := Finset.sum_congr rfl fun g hg ↦ hGvalid.2 g hg
          _ = 3 * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hWlt : W.card < Fintype.card V := by
        simp only [V, Fintype.card_fin]
        omega
      obtain ⟨v₀, _, hv₀W⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := W) (t := (Finset.univ : Finset V)) (by rw [Finset.card_univ]; exact hWlt)
      obtain ⟨w', hw'0, hw'cyc, hw'val⟩ := exists_weighting_zero_out_edges w hw v₀
      have hmap_w' : ∀ G' : Finset (Gadget V),
          G'.val.map (Gadget.val w') = G'.val.map (Gadget.val w) := fun G' ↦
        Multiset.map_congr rfl fun g _ ↦ hw'val g
      set B : AddSubgroup A := sumsetStabilizer U
      have hw'B : ∀ x y : V, x ∉ insert v₀ W → y ∉ insert v₀ W → x ≠ y → w' x y ∈ B := by
        intro x y hx hy hxy
        by_contra hnot
        have hxv₀ : v₀ ≠ x := fun h ↦ hx (h ▸ Finset.mem_insert_self v₀ W)
        have hyv₀ : v₀ ≠ y := fun h ↦ hy (h ▸ Finset.mem_insert_self v₀ W)
        have hxW : x ∉ W := fun h ↦ hx (Finset.mem_insert_of_mem h)
        have hyW : y ∉ W := fun h ↦ hy (Finset.mem_insert_of_mem h)
        let g₀ : Gadget V := triangleGadget hxv₀ hxy hyv₀
        have hg₀_disj : ∀ g ∈ G, Disjoint g₀.verts g.verts := by
          intro g hg
          rw [triangleGadget_verts, Finset.disjoint_left]
          intro z hz hzg
          have hzW : z ∈ W := Finset.mem_biUnion.mpr ⟨g, hg, hzg⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hv₀W hzW
          · exact hxW hzW
          · exact hyW hzW
        have hg₀_notMem : g₀ ∉ G := fun h ↦
          Finset.disjoint_left.mp (hg₀_disj g₀ h) (u_mem_verts g₀) (u_mem_verts g₀)
        have hvalid' : Valid3 (insert g₀ G) := by
          refine ⟨?_, ?_⟩
          · intro g₁ hg₁ g₂ hg₂ hne
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hg₁ hg₂
            rcases hg₁ with rfl | hg₁ <;> rcases hg₂ with rfl | hg₂
            · exact absurd rfl hne
            · exact hg₀_disj g₂ hg₂
            · exact (hg₀_disj g₁ hg₁).symm
            · exact hGvalid.1 hg₁ hg₂ hne
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · exact triangleGadget_card_verts hxv₀ hxy hyv₀
            · exact hGvalid.2 g hg
        have hg₀_val : g₀.val w = w' x y := by
          rw [← hw'val g₀, triangleGadget_val, hw'0 x hxv₀.symm, hw'0 y hyv₀.symm]
          abel
        have hlt := card_subsumFinset_lt_cons_of_notMem_sumsetStabilizer hnot
        have hle := hGmax (insert g₀ G) hvalid'
        rw [Finset.insert_val_of_notMem hg₀_notMem, Multiset.map_cons, hg₀_val] at hle
        exact not_lt_of_ge hle hlt
      have hBne : B ≠ ⊤ := by
        intro htop
        have huniv : U.subsumFinset = Finset.univ := by
          ext a
          simp only [Finset.mem_univ, iff_true]
          have haB : a ∈ sumsetStabilizer U := by
            rw [← show B = sumsetStabilizer U from rfl, htop]
            trivial
          exact mem_subsumFinset_of_mem_sumsetStabilizer haB
        have huniv' : (G.val.map (Gadget.val w')).subsumFinset = Finset.univ := by
          rwa [hmap_w']
        exact hw'cyc (hasZeroSumCycle_of_subsumFinset_eq_univ_of_nontrivial hGvalid.1 huniv')
      have hB_lt : Fintype.card B < n := by
        have hlt : Fintype.card B < Fintype.card A := by
          refine Fintype.card_lt_of_injective_not_surjective B.subtype Subtype.val_injective ?_
          intro hsurj
          apply hBne
          ext a
          simp only [AddSubgroup.mem_top, iff_true]
          obtain ⟨⟨b, hb⟩, rfl⟩ := hsurj a
          exact hb
        omega
      have hB_dvd : Fintype.card B ∣ n := by
        have hidx := B.index_mul_card
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hn] at hidx
        exact ⟨B.index, by rw [mul_comm, hidx]⟩
      have hB_half : 2 * Fintype.card B ≤ n := by
        obtain ⟨q, hq⟩ := hB_dvd
        have hq2 : 2 ≤ q := by
          by_contra hq'
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl
          · omega
          · rw [mul_one] at hq; omega
        calc 2 * Fintype.card B = Fintype.card B * 2 := mul_comm _ _
          _ ≤ Fintype.card B * q := Nat.mul_le_mul_left _ hq2
          _ = n := hq.symm
      set R : Finset V := Finset.univ \ insert v₀ W
      have hRcard : 6 * Fintype.card B ≤ R.card := by
        have hcard_R : R.card = Fintype.card V - (insert v₀ W).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hins : (insert v₀ W).card ≤ W.card + 1 := Finset.card_insert_le v₀ W
        simp only [V, Fintype.card_fin] at hcard_R
        omega
      have hih : HasZeroSumCycleProp B (6 * Fintype.card B) := ih (Fintype.card B) hB_lt B rfl
      have hihR : HasZeroSumCycleProp B R.card := hih.mono hRcard
      let wB : {x : V // x ∈ R} → {x : V // x ∈ R} → B := fun x y ↦
        if h : x.val = y.val then 0
        else ⟨w' x.val y.val, hw'B x.val y.val
          (Finset.mem_sdiff.mp x.prop).2 (Finset.mem_sdiff.mp y.prop).2 h⟩
      have hcycB : HasZeroSumCycle wB :=
        (hasZeroSumCycleProp_iff_forall_fintype B R.card).mp hihR {x : V // x ∈ R}
          (Fintype.card_coe R) wB
      obtain ⟨C, hC, hCwt⟩ := (hasZeroSumCycle_iff wB).mp hcycB
      have hCwt' : cycleWeight (fun x y : {x : V // x ∈ R} ↦ w' x.val y.val) C = 0 := by
        have hcongr : cycleWeight (fun x y : {x : V // x ∈ R} ↦ w' x.val y.val) C =
            cycleWeight (fun x y : {x : V // x ∈ R} ↦ B.subtype (wB x y)) C := by
          refine cycleWeight_congr (fun x _ y _ hxy ↦ ?_) hC
          simp [wB, hxy]
        rw [hcongr]
        have hhom : cycleWeight (fun x y : {x : V // x ∈ R} ↦ B.subtype (wB x y)) C =
            B.subtype (cycleWeight wB C) := by
          simp only [cycleWeight_def, map_list_sum, List.map_map, Function.comp_def]
        rw [hhom, hCwt, map_zero]
      exact hw'cyc (HasZeroSumCycle.of_injective Subtype.val_injective
        ((hasZeroSumCycle_iff _).mpr ⟨C, hC, hCwt'⟩))

/-- Every finite abelian group has a finite zero-sum cycle number. -/
theorem exists_hasZeroSumCycleProp (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ n : ℕ, HasZeroSumCycleProp A n := by
  have := Fintype.ofFinite A
  exact ⟨6 * Fintype.card A, hasZeroSumCycleProp_six_mul_card A⟩

/-- Universal upper bound $f(A) \le 6|A|$ for every finite abelian group `A`. -/
theorem zeroSumCycleNum_le_six_mul_card (A : Type*) [AddCommGroup A] [Fintype A] :
    zeroSumCycleNum A ≤ 6 * Fintype.card A :=
  zeroSumCycleNum_le (hasZeroSumCycleProp_six_mul_card A)

/-- Base case upper bound $f_p(1) \le 6p$ for every prime `p`. -/
theorem fp_one_le (p : ℕ) [Fact p.Prime] : fp p 1 ≤ 6 * p := by
  rw [fp_def]
  have h := zeroSumCycleNum_le_six_mul_card (Fin 1 → ZMod p)
  simpa [ZMod.card] using h

private lemma pathEdges_append_singleton_map_fst {V : Type*} :
    ∀ (P : List V) (z : V), ((pathEdges (P ++ [z])).map Prod.fst) = P
  | [], _ => by simp
  | [u], _ => by simp
  | u :: v :: rest, z => by
    have ih := pathEdges_append_singleton_map_fst (v :: rest) z
    simp only [List.cons_append, pathEdges_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

private lemma cycleEdges_map_fst {V : Type*} :
    ∀ (C : List V), (cycleEdges C).map Prod.fst = C
  | [] => by simp
  | u :: rest => by
    rw [cycleEdges_cons]
    exact pathEdges_append_singleton_map_fst (u :: rest) u

private lemma cycleWeight_of_fst {V A : Type*} [AddCommMonoid A] (f : V → A) (C : List V) :
    cycleWeight (fun x _ ↦ f x) C = (C.map f).sum := by
  rw [cycleWeight_def]
  conv_rhs => rw [← cycleEdges_map_fst C, List.map_map]
  rfl

/-- Section 1 lower bound (`zero-cycle4.tex:202`): $f_p(k) > (p - 1)k$ for every prime `p` and
every `k : ℕ`. -/
theorem fp_gt_mul_pred (p k : ℕ) [Fact p.Prime] : (p - 1) * k < fp p k := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 0 < p - 1 := by omega
  let block : Fin ((p - 1) * k) → Fin k := fun x ↦
    ⟨x.val / (p - 1), Nat.div_lt_of_lt_mul x.isLt⟩
  let w : Fin ((p - 1) * k) → Fin ((p - 1) * k) → (Fin k → ZMod p) :=
    fun x _ ↦ Pi.single (block x) (1 : ZMod p)
  have hno : ¬ HasZeroSumCycle w := by
    rw [hasZeroSumCycle_iff]
    rintro ⟨C, hC, hCwt⟩
    have hwt_eval : ∀ i : Fin k,
        cycleWeight w C i = ((C.filter fun x ↦ decide (block x = i)).length : ZMod p) := by
      intro i
      have h1 : cycleWeight w C =
          (C.map fun x ↦ (Pi.single (block x) (1 : ZMod p) : Fin k → ZMod p)).sum := by
        dsimp only [w]
        exact cycleWeight_of_fst (fun x ↦ (Pi.single (block x) (1 : ZMod p) : Fin k → ZMod p)) C
      rw [h1]
      clear h1 hC hCwt
      induction C with
      | nil => simp
      | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.filter_cons]
        by_cases hbx : block x = i
        · subst hbx
          simp [Pi.single_eq_same, add_comm]
        · simp [hbx]
    let x₀ := C.head hC.ne_nil
    let i₀ := block x₀
    let F := C.filter fun x ↦ decide (block x = i₀)
    have hF_pos : 0 < F.length := by
      refine List.length_pos_of_mem (a := x₀) ?_
      exact List.mem_filter.mpr ⟨List.head_mem hC.ne_nil, by simp [i₀]⟩
    have hF_nodup : F.Nodup := hC.nodup.filter _
    have hF_le : F.length ≤ p - 1 := by
      rw [← List.toFinset_card_of_nodup hF_nodup]
      let r : Fin ((p - 1) * k) → Fin (p - 1) := fun x ↦ ⟨x.val % (p - 1), Nat.mod_lt _ hp1⟩
      have hinj : Set.InjOn r (F.toFinset : Set (Fin ((p - 1) * k))) := by
        intro x hx y hy hxy
        have hx' : block x = i₀ := by
          have := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
          simpa using this
        have hy' : block y = i₀ := by
          have := (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
          simpa using this
        have hdiv : x.val / (p - 1) = y.val / (p - 1) := by
          simpa [block] using congrArg Fin.val (hx'.trans hy'.symm)
        have hmod : x.val % (p - 1) = y.val % (p - 1) := congrArg Fin.val hxy
        exact Fin.ext (by
          rw [← Nat.div_add_mod x.val (p - 1), ← Nat.div_add_mod y.val (p - 1), hdiv, hmod])
      calc F.toFinset.card = (F.toFinset.image r).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin (p - 1)) := Finset.card_le_univ _
        _ = p - 1 := Fintype.card_fin _
    have hne0 : (F.length : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd hF_pos hdvd
      omega
    have h0 : cycleWeight w C i₀ = 0 := congrFun hCwt i₀
    rw [hwt_eval i₀] at h0
    exact hne0 h0
  by_contra hle
  push Not at hle
  rw [fp_def] at hle
  have hprop : HasZeroSumCycleProp (Fin k → ZMod p) (zeroSumCycleNum (Fin k → ZMod p)) :=
    hasZeroSumCycleProp_zeroSumCycleNum (exists_hasZeroSumCycleProp (Fin k → ZMod p))
  have hm := hprop.mono hle
  rw [hasZeroSumCycleProp_def] at hm
  exact hno (hm w)

/-- Section 1 lower bound (`zero-cycle4.tex:202`): $(p - 1)k \le f_p(k)$ for every prime `p` and
every `k : ℕ`. -/
theorem fp_ge_mul_pred (p k : ℕ) [Fact p.Prime] : (p - 1) * k ≤ fp p k :=
  le_of_lt (fp_gt_mul_pred p k)

end UniversalAndLowerBounds

section UsefulGadgetSequences

variable {V A : Type*}

/-- Validity of a sequence `G : Fin t → Finset (Gadget V)` of gadget families:
(P1) the families and all their gadgets are pairwise vertex-disjoint, and
(P2) every gadget has exactly 3 vertices. -/
def GadgetSeqValid [DecidableEq V] {t : ℕ} (G : Fin t → Finset (Gadget V)) : Prop :=
  (Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧
    ∀ i j : Fin t, ∀ g₁ ∈ G i, ∀ g₂ ∈ G j, (i ≠ j ∨ g₁ ≠ g₂) → Disjoint g₁.verts g₂.verts) ∧
  ∀ i : Fin t, ∀ g ∈ G i, g.verts.card = 3

lemma gadgetSeqValid_def [DecidableEq V] {t : ℕ} (G : Fin t → Finset (Gadget V)) :
    GadgetSeqValid G =
      ((Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧
        ∀ i j : Fin t, ∀ g₁ ∈ G i, ∀ g₂ ∈ G j, (i ≠ j ∨ g₁ ≠ g₂) → Disjoint g₁.verts g₂.verts) ∧
      ∀ i : Fin t, ∀ g ∈ G i, g.verts.card = 3) := by rfl

theorem gadgetSeqValid_iff [DecidableEq V] {t : ℕ} {G : Fin t → Finset (Gadget V)} :
    GadgetSeqValid G ↔
      (Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧
        ∀ i j : Fin t, ∀ g₁ ∈ G i, ∀ g₂ ∈ G j, (i ≠ j ∨ g₁ ≠ g₂) → Disjoint g₁.verts g₂.verts) ∧
      ∀ i : Fin t, ∀ g ∈ G i, g.verts.card = 3 := Iff.rfl

theorem GadgetSeqValid.pairwise_disjoint [DecidableEq V] {t : ℕ} {G : Fin t → Finset (Gadget V)}
    (hG : GadgetSeqValid G) : Pairwise fun i j ↦ Disjoint (G i) (G j) := hG.1.1

theorem GadgetSeqValid.disjoint_verts [DecidableEq V] {t : ℕ} {G : Fin t → Finset (Gadget V)}
    (hG : GadgetSeqValid G) {i j : Fin t} {g₁ g₂ : Gadget V}
    (hg₁ : g₁ ∈ G i) (hg₂ : g₂ ∈ G j) (hne : i ≠ j ∨ g₁ ≠ g₂) :
    Disjoint g₁.verts g₂.verts := hG.1.2 i j g₁ hg₁ g₂ hg₂ hne

theorem GadgetSeqValid.card_verts_eq_three [DecidableEq V] {t : ℕ} {G : Fin t → Finset (Gadget V)}
    (hG : GadgetSeqValid G) {i : Fin t} {g : Gadget V} (hg : g ∈ G i) :
    g.verts.card = 3 := hG.2 i g hg

theorem GadgetSeqValid.pairwise_verts [DecidableEq V] {t : ℕ} {G : Fin t → Finset (Gadget V)}
    (hG : GadgetSeqValid G) (i : Fin t) :
    (G i : Set (Gadget V)).Pairwise fun g₁ g₂ ↦ Disjoint g₁.verts g₂.verts :=
  fun _ hg₁ _ hg₂ hne ↦ hG.disjoint_verts hg₁ hg₂ (Or.inr hne)

/-- The multiset $U_i = \bigmcup_{g \in \mathcal{G}_i} g^*$ of gadget values in the `i`-th
family. -/
def gadgetSeqVals [AddCommGroup A] {t : ℕ} (w : V → V → A)
    (G : Fin t → Finset (Gadget V)) (i : Fin t) : Multiset A :=
  (G i).val.map (Gadget.val w)

lemma gadgetSeqVals_def [AddCommGroup A] {t : ℕ} (w : V → V → A)
    (G : Fin t → Finset (Gadget V)) (i : Fin t) :
    gadgetSeqVals w G i = (G i).val.map (Gadget.val w) := by rfl

/-- The vertex set $V_i = \bigcup_{g \in \mathcal{G}_i} V(g)$ of the `i`-th gadget family. -/
def gadgetSeqVerts [DecidableEq V] {t : ℕ} (G : Fin t → Finset (Gadget V)) (i : Fin t) :
    Finset V :=
  (G i).biUnion Gadget.verts

lemma gadgetSeqVerts_def [DecidableEq V] {t : ℕ} (G : Fin t → Finset (Gadget V)) (i : Fin t) :
    gadgetSeqVerts G i = (G i).biUnion Gadget.verts := by rfl

theorem GadgetSeqValid.disjoint_gadgetSeqVerts [DecidableEq V] {t : ℕ}
    {G : Fin t → Finset (Gadget V)} (hG : GadgetSeqValid G) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (gadgetSeqVerts G i) (gadgetSeqVerts G j) := by
  rw [gadgetSeqVerts_def, gadgetSeqVerts_def, Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨g₁, hg₁, hxg₁⟩ := Finset.mem_biUnion.mp hxi
  obtain ⟨g₂, hg₂, hxg₂⟩ := Finset.mem_biUnion.mp hxj
  exact Finset.disjoint_left.mp (hG.disjoint_verts hg₁ hg₂ (Or.inl hij)) hxg₁ hxg₂

/-- The stabilizer subspace $B_i = \{x \in \mathbb{Z}_p^k : x + \Sigma(U_i) = \Sigma(U_i)\}$. -/
def gadgetSeqStab {p k t : ℕ} [Fact p.Prime] (w : V → V → Fin k → ZMod p)
    (G : Fin t → Finset (Gadget V)) (i : Fin t) : Submodule (ZMod p) (Fin k → ZMod p) :=
  sumsetStabilizerSubmodule (gadgetSeqVals w G i)

lemma gadgetSeqStab_def {p k t : ℕ} [Fact p.Prime] (w : V → V → Fin k → ZMod p)
    (G : Fin t → Finset (Gadget V)) (i : Fin t) :
    gadgetSeqStab w G i = sumsetStabilizerSubmodule (gadgetSeqVals w G i) := by rfl

/-- The dimension $d_i = \dim_{\mathbb{F}_p}(B_i)$ of the `i`-th stabilizer subspace. -/
noncomputable def gadgetSeqDim {p k t : ℕ} [Fact p.Prime] (w : V → V → Fin k → ZMod p)
    (G : Fin t → Finset (Gadget V)) (i : Fin t) : ℕ :=
  Module.finrank (ZMod p) (gadgetSeqStab w G i)

lemma gadgetSeqDim_def {p k t : ℕ} [Fact p.Prime] (w : V → V → Fin k → ZMod p)
    (G : Fin t → Finset (Gadget V)) (i : Fin t) :
    gadgetSeqDim w G i = Module.finrank (ZMod p) (gadgetSeqStab w G i) := by rfl

/-- The subset-sum cardinality profile `[|Σ(U_0)|, ..., |Σ(U_{t-1})|]` of a gadget sequence. -/
def gadgetSeqProfile [AddCommGroup A] [DecidableEq A] {t : ℕ} (w : V → V → A)
    (G : Fin t → Finset (Gadget V)) : List ℕ :=
  (List.finRange t).map fun i ↦ (gadgetSeqVals w G i).subsumFinset.card

lemma gadgetSeqProfile_def [AddCommGroup A] [DecidableEq A] {t : ℕ} (w : V → V → A)
    (G : Fin t → Finset (Gadget V)) :
    gadgetSeqProfile w G =
      (List.finRange t).map fun i ↦ (gadgetSeqVals w G i).subsumFinset.card := by rfl

/-- A sequence of gadget families `G : Fin t → Finset (Gadget V)` is *useful* if it is valid
(satisfies (P1) and (P2)) and maximizes its subset-sum cardinality profile in lexicographic order
(property (P3)). -/
def IsUseful [DecidableEq V] [AddCommGroup A] [DecidableEq A] {t : ℕ}
    (w : V → V → A) (G : Fin t → Finset (Gadget V)) : Prop :=
  GadgetSeqValid G ∧
    ∀ G' : Fin t → Finset (Gadget V), GadgetSeqValid G' →
      ¬ List.Lex (· < ·) (gadgetSeqProfile w G) (gadgetSeqProfile w G')

lemma isUseful_def [DecidableEq V] [AddCommGroup A] [DecidableEq A] {t : ℕ}
    (w : V → V → A) (G : Fin t → Finset (Gadget V)) :
    IsUseful w G =
      (GadgetSeqValid G ∧
        ∀ G' : Fin t → Finset (Gadget V), GadgetSeqValid G' →
          ¬ List.Lex (· < ·) (gadgetSeqProfile w G) (gadgetSeqProfile w G')) := by rfl

/-- A useful sequence of gadget families is *reduced* if each value multiset `U_i` is reduced
(property (P4)). -/
def IsUsefulReduced [DecidableEq V] [AddCommGroup A] [DecidableEq A] {t : ℕ}
    (w : V → V → A) (G : Fin t → Finset (Gadget V)) : Prop :=
  IsUseful w G ∧ ∀ i : Fin t, IsReduced (gadgetSeqVals w G i)

lemma isUsefulReduced_def [DecidableEq V] [AddCommGroup A] [DecidableEq A] {t : ℕ}
    (w : V → V → A) (G : Fin t → Finset (Gadget V)) :
    IsUsefulReduced w G =
      (IsUseful w G ∧ ∀ i : Fin t, IsReduced (gadgetSeqVals w G i)) := by rfl

private lemma list_lex_map_finRange_iff :
    ∀ {t : ℕ} (f g : Fin t → ℕ),
      List.Lex (· < ·) ((List.finRange t).map f) ((List.finRange t).map g) ↔
        ∃ i : Fin t, (∀ j : Fin t, j < i → f j = g j) ∧ f i < g i
  | 0, f, g => by simp
  | t + 1, f, g => by
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.map_map, List.map_map]
    constructor
    · intro h
      generalize ha : f 0 = a at h
      generalize hb : g 0 = b at h
      cases h with
      | rel hlt =>
        subst ha hb
        exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hlt⟩
      | cons hrest =>
        obtain ⟨i, hprefix, hlt⟩ :=
          (list_lex_map_finRange_iff (f ∘ Fin.succ) (g ∘ Fin.succ)).mp hrest
        refine ⟨i.succ, fun j hj ↦ ?_, hlt⟩
        refine Fin.cases (fun _ ↦ ha.trans hb.symm)
          (fun k hk ↦ hprefix k (Fin.succ_lt_succ_iff.mp hk)) j hj
    · rintro ⟨i, hprefix, hlt⟩
      refine Fin.cases ?_ ?_ i hprefix hlt
      · intro _ h0; exact List.Lex.rel h0
      · intro k hpk hk
        rw [hpk 0 (Fin.succ_pos k)]
        refine List.Lex.cons ((list_lex_map_finRange_iff (f ∘ Fin.succ) (g ∘ Fin.succ)).mpr ?_)
        exact ⟨k, fun j hj ↦ hpk j.succ (Fin.succ_lt_succ_iff.mpr hj), hk⟩

theorem lex_gadgetSeqProfile_iff [AddCommGroup A] [DecidableEq A] {t : ℕ}
    (w : V → V → A) (G G' : Fin t → Finset (Gadget V)) :
    List.Lex (· < ·) (gadgetSeqProfile w G) (gadgetSeqProfile w G') ↔
      ∃ i : Fin t,
        (∀ j : Fin t, j < i →
          (gadgetSeqVals w G j).subsumFinset.card = (gadgetSeqVals w G' j).subsumFinset.card) ∧
        (gadgetSeqVals w G i).subsumFinset.card < (gadgetSeqVals w G' i).subsumFinset.card :=
  list_lex_map_finRange_iff _ _

private lemma gadgetSeqValid_empty [DecidableEq V] (t : ℕ) :
    GadgetSeqValid (fun _ : Fin t ↦ (∅ : Finset (Gadget V))) := by
  refine ⟨⟨fun _ _ _ ↦ by simp, fun _ _ _ hg₁ ↦ by simp at hg₁⟩, fun _ _ hg ↦ by simp at hg⟩

private lemma gadgetSeqValid_of_subset [DecidableEq V] {t : ℕ}
    {G G₀ : Fin t → Finset (Gadget V)} (hG₀ : GadgetSeqValid G₀) (hsub : ∀ i, G i ⊆ G₀ i) :
    GadgetSeqValid G := by
  refine ⟨⟨fun i j hij ↦ (hG₀.pairwise_disjoint hij).mono (hsub i) (hsub j),
    fun i j g₁ hg₁ g₂ hg₂ hne ↦ hG₀.disjoint_verts (hsub i hg₁) (hsub j hg₂) hne⟩,
    fun i g hg ↦ hG₀.card_verts_eq_three (hsub i hg)⟩

/-- Every weighting into a finite abelian group admits a useful and reduced sequence of `t` gadget
families. -/
theorem exists_isUsefulReduced [DecidableEq V] [AddCommGroup A] [Finite A] [DecidableEq A]
    (w : V → V → A) (t : ℕ) :
    ∃ G : Fin t → Finset (Gadget V), IsUsefulReduced w G := by
  classical
  have := Fintype.ofFinite A
  let enc : (Fin t → Finset (Gadget V)) → Lex (Fin t → Fin (Fintype.card A + 1)) := fun G ↦
    toLex fun i ↦ ⟨(gadgetSeqVals w G i).subsumFinset.card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let S : Finset (Lex (Fin t → Fin (Fintype.card A + 1))) :=
    Finset.univ.filter fun x ↦ ∃ G, GadgetSeqValid G ∧ enc G = x
  have hSne : S.Nonempty :=
    ⟨enc (fun _ ↦ ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ ∅,
      gadgetSeqValid_empty t, rfl⟩⟩
  let xmax := S.max' hSne
  have hxmax_mem : xmax ∈ S := Finset.max'_mem S hSne
  obtain ⟨G₀, hG₀valid, hG₀enc⟩ := (Finset.mem_filter.mp hxmax_mem).2
  have hG₀useful : IsUseful w G₀ := by
    refine ⟨hG₀valid, fun G' hG'valid hlex ↦ ?_⟩
    obtain ⟨i, hprefix, hlt⟩ := (lex_gadgetSeqProfile_iff w G₀ G').mp hlex
    have henc_lt : enc G₀ < enc G' := ⟨i, fun j hj ↦ Fin.ext (hprefix j hj), hlt⟩
    have hmem' : enc G' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, G', hG'valid, rfl⟩
    have hle : enc G' ≤ xmax := Finset.le_max' S (enc G') hmem'
    rw [← hG₀enc] at hle
    exact not_lt_of_ge hle henc_lt
  have hred_ex : ∀ i : Fin t, ∃ H ⊆ G₀ i, IsReduced (H.val.map (Gadget.val w)) ∧
      (H.val.map (Gadget.val w)).subsumFinset = ((G₀ i).val.map (Gadget.val w)).subsumFinset :=
    fun i ↦ exists_subset_isReduced_subsumFinset_eq w (G₀ i)
  let G : Fin t → Finset (Gadget V) := fun i ↦ Classical.choose (hred_ex i)
  have hG_spec : ∀ i : Fin t, G i ⊆ G₀ i ∧ IsReduced (gadgetSeqVals w G i) ∧
      (gadgetSeqVals w G i).subsumFinset = (gadgetSeqVals w G₀ i).subsumFinset :=
    fun i ↦ Classical.choose_spec (hred_ex i)
  refine ⟨G, ⟨gadgetSeqValid_of_subset hG₀valid (fun i ↦ (hG_spec i).1), ?_⟩,
    fun i ↦ (hG_spec i).2.1⟩
  have hprof : gadgetSeqProfile w G = gadgetSeqProfile w G₀ := by
    simp only [gadgetSeqProfile_def]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [(hG_spec i).2.2]
  rw [hprof]
  exact hG₀useful.2

/-- Potential shifts preserve usefulness of a sequence of gadget families. -/
theorem IsUseful.of_potential_shift [DecidableEq V] [AddCommGroup A] [DecidableEq A] {t : ℕ}
    {w : V → V → A} {G : Fin t → Finset (Gadget V)} (hG : IsUseful w G) (φ : V → A) :
    IsUseful (fun x y ↦ w x y + φ x - φ y) G := by
  have hvals : ∀ G' : Fin t → Finset (Gadget V), ∀ i : Fin t,
      gadgetSeqVals (fun x y ↦ w x y + φ x - φ y) G' i = gadgetSeqVals w G' i := by
    intro G' i
    simp only [gadgetSeqVals_def]
    exact Multiset.map_congr rfl fun g _ ↦ Gadget.val_potential_shift w φ g
  have hprof : ∀ G' : Fin t → Finset (Gadget V),
      gadgetSeqProfile (fun x y ↦ w x y + φ x - φ y) G' = gadgetSeqProfile w G' := by
    intro G'
    simp only [gadgetSeqProfile_def, hvals]
  refine ⟨hG.1, fun G' hG' ↦ ?_⟩
  rw [hprof G, hprof G']
  exact hG.2 G' hG'

/-- Potential shifts preserve usefulness and reducedness of a sequence of gadget families. -/
theorem IsUsefulReduced.of_potential_shift [DecidableEq V] [AddCommGroup A] [DecidableEq A] {t : ℕ}
    {w : V → V → A} {G : Fin t → Finset (Gadget V)} (hG : IsUsefulReduced w G) (φ : V → A) :
    IsUsefulReduced (fun x y ↦ w x y + φ x - φ y) G := by
  refine ⟨hG.1.of_potential_shift φ, fun i ↦ ?_⟩
  have hval : gadgetSeqVals (fun x y ↦ w x y + φ x - φ y) G i = gadgetSeqVals w G i := by
    simp only [gadgetSeqVals_def]
    exact Multiset.map_congr rfl fun g _ ↦ Gadget.val_potential_shift w φ g
  rw [hval]
  exact hG.2 i

end UsefulGadgetSequences

section UsefulSequenceLemma

variable {V : Type*}

/-- Lemma `lem:gadseq` part (i): for a useful sequence `G` and a vertex `v₀ ∉ ⋃_j V_j` with zero
out-edges, every edge `(x, y)` outside `{v₀} ∪ ⋃_{j ≤ i} V_j` has weight in the stabilizer
subspace `B_i`. -/
theorem useful_edge_weight_mem_stabilizer [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : IsUseful w G) {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    {i : Fin t} {x y : V} (hxy : x ≠ y) (hxv₀ : x ≠ v₀) (hyv₀ : y ≠ v₀)
    (hx : ∀ j : Fin t, j ≤ i → x ∉ gadgetSeqVerts G j)
    (hy : ∀ j : Fin t, j ≤ i → y ∉ gadgetSeqVerts G j) :
    w x y ∈ gadgetSeqStab w G i := by
  classical
  by_contra hnot
  rw [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at hnot
  let g₀ : Gadget V := triangleGadget hxv₀.symm hxy hyv₀.symm
  have hg₀_disj : ∀ j : Fin t, j ≤ i → ∀ g ∈ G j, Disjoint g₀.verts g.verts := by
    intro j hj g hg
    rw [triangleGadget_verts, Finset.disjoint_left]
    intro z hz hzg
    have hzV : z ∈ gadgetSeqVerts G j := Finset.mem_biUnion.mpr ⟨g, hg, hzg⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv₀ j hzV
    · exact hx j hj hzV
    · exact hy j hj hzV
  have hg₀_notMem : ∀ j : Fin t, j ≤ i → g₀ ∉ G j := fun j hj hmem ↦
    Finset.disjoint_left.mp (hg₀_disj j hj g₀ hmem) (u_mem_verts g₀) (u_mem_verts g₀)
  let G' : Fin t → Finset (Gadget V) :=
    fun j ↦ if j < i then G j else if j = i then insert g₀ (G i) else ∅
  have hmemG' : ∀ {j : Fin t} {g : Gadget V}, g ∈ G' j → j ≤ i ∧ (g ∈ G j ∨ (j = i ∧ g = g₀)) := by
    intro j g hg
    dsimp only [G'] at hg
    by_cases hlt : j < i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hg
      exact ⟨le_of_lt hlt, Or.inl hg⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hg
      by_cases heq : j = i
      · subst heq
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ⟨le_rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨le_rfl, Or.inl hg⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq] at hg
        exact absurd hg (Finset.notMem_empty g)
  have hG'valid : GadgetSeqValid G' := by
    have hdisj_verts : ∀ j₁ j₂ : Fin t, ∀ g₁ ∈ G' j₁, ∀ g₂ ∈ G' j₂,
        (j₁ ≠ j₂ ∨ g₁ ≠ g₂) → Disjoint g₁.verts g₂.verts := by
      intro j₁ j₂ g₁ hg₁ g₂ hg₂ hne
      obtain ⟨hj₁, h1 | ⟨rfl, rfl⟩⟩ := hmemG' hg₁ <;>
        obtain ⟨hj₂, h2 | ⟨rfl, rfl⟩⟩ := hmemG' hg₂
      · exact hG.1.disjoint_verts h1 h2 hne
      · exact (hg₀_disj j₁ hj₁ g₁ h1).symm
      · exact hg₀_disj j₂ hj₂ g₂ h2
      · exact absurd rfl (hne.resolve_left (not_not.mpr rfl))
    refine ⟨⟨fun j₁ j₂ hjne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦
      Finset.disjoint_left.mp (hdisj_verts j₁ j₂ g hg₁ g hg₂ (Or.inl hjne))
        (u_mem_verts g) (u_mem_verts g), hdisj_verts⟩, fun j g hg ↦ ?_⟩
    obtain ⟨_, h | ⟨_, rfl⟩⟩ := hmemG' hg
    · exact hG.1.card_verts_eq_three h
    · exact triangleGadget_card_verts hxv₀.symm hxy hyv₀.symm
  have hlex : List.Lex (· < ·) (gadgetSeqProfile w G) (gadgetSeqProfile w G') := by
    rw [lex_gadgetSeqProfile_iff]
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp [gadgetSeqVals_def, G', hj]
    · have hG'i : G' i = insert g₀ (G i) := by simp [G']
      have hg₀val : g₀.val w = w x y := by
        rw [triangleGadget_val, hw₀ x hxv₀, hw₀ y hyv₀]
        abel
      have hvals' : gadgetSeqVals w G' i = w x y ::ₘ gadgetSeqVals w G i := by
        rw [gadgetSeqVals_def, hG'i, Finset.insert_val_of_notMem (hg₀_notMem i le_rfl),
          Multiset.map_cons, hg₀val, gadgetSeqVals_def]
      rw [hvals']
      exact card_subsumFinset_lt_cons_of_notMem_sumsetStabilizer hnot
  exact hG.2 G' hG'valid hlex

/-- For `i < j`, every gadget in `G j` has its value in `B_i`. -/
theorem useful_gadget_val_mem_stab [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : IsUseful w G) {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    {i j : Fin t} (hij : i < j) {g : Gadget V} (hg : g ∈ G j) :
    g.val w ∈ gadgetSeqStab w G i := by
  have hmem : ∀ x ∈ g.verts, x ≠ v₀ ∧ ∀ l : Fin t, l ≤ i → x ∉ gadgetSeqVerts G l := by
    intro x hx
    have hxVj : x ∈ gadgetSeqVerts G j := Finset.mem_biUnion.mpr ⟨g, hg, hx⟩
    refine ⟨fun h ↦ hv₀ j (h ▸ hxVj), fun l hli hxl ↦ ?_⟩
    have hlj : l ≠ j := (lt_of_le_of_lt hli hij).ne
    exact Finset.disjoint_left.mp (hG.1.disjoint_gadgetSeqVerts hlj) hxl hxVj
  have hwB : ∀ x ∈ g.verts, ∀ y ∈ g.verts, x ≠ y → w x y ∈ (gadgetSeqStab w G i).toAddSubgroup :=
    fun x hx y hy hxy ↦
      useful_edge_weight_mem_stabilizer hG hv₀ hw₀ hxy (hmem x hx).1 (hmem y hy).1
        (hmem x hx).2 (hmem y hy).2
  have hP : pathWeight w g.P ∈ (gadgetSeqStab w G i).toAddSubgroup :=
    pathWeight_mem_addSubgroup g.hP.isDirectedPath fun x hx y hy hxy ↦
      hwB x (mem_verts_of_mem_P hx) y (mem_verts_of_mem_P hy) hxy
  have hQ : pathWeight w g.Q ∈ (gadgetSeqStab w G i).toAddSubgroup :=
    pathWeight_mem_addSubgroup g.hQ.isDirectedPath fun x hx y hy hxy ↦
      hwB x (mem_verts_of_mem_Q hx) y (mem_verts_of_mem_Q hy) hxy
  rw [Gadget.val_def]
  exact (gadgetSeqStab w G i).sub_mem hQ hP

/-- The stabilizer subspaces `B_0 ≥ B_1 ≥ ... ≥ B_{t-1}` are weakly decreasing. -/
theorem useful_stab_antitone [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : IsUseful w G) {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0) :
    Antitone (gadgetSeqStab w G) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · intro x hx
    rw [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at hx
    have hxsub : x ∈ (gadgetSeqVals w G j).subsumFinset :=
      mem_subsumFinset_of_mem_sumsetStabilizer hx
    obtain ⟨T, hTle, rfl⟩ := Multiset.mem_subsumFinset.mp hxsub
    have hTmem : ∀ a ∈ T, a ∈ (gadgetSeqStab w G i).toAddSubgroup := by
      intro a ha
      have haU : a ∈ gadgetSeqVals w G j := Multiset.mem_of_le hTle ha
      rw [gadgetSeqVals_def, Multiset.mem_map] at haU
      obtain ⟨g, hg, rfl⟩ := haU
      exact useful_gadget_val_mem_stab hG hv₀ hw₀ hlt hg
    exact (gadgetSeqStab w G i).toAddSubgroup.multiset_sum_mem T hTmem

/-- The stabilizer dimensions `d_0 ≥ d_1 ≥ ... ≥ d_{t-1}` are weakly decreasing. -/
theorem useful_dim_antitone [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : IsUseful w G) {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0) :
    Antitone (gadgetSeqDim w G) := fun _ _ hij ↦
  Submodule.finrank_mono (useful_stab_antitone hG hv₀ hw₀ hij)

/-- Every stabilizer dimension is strictly less than `k` when `1 ≤ k` and `w` has no zero-sum
cycle. -/
theorem useful_dim_lt [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hk : 1 ≤ k) (hw : ¬ HasZeroSumCycle w) (hG : IsUseful w G) (i : Fin t) :
    gadgetSeqDim w G i < k := by
  have hle : gadgetSeqDim w G i ≤ k := by
    rw [gadgetSeqDim_def]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (gadgetSeqStab w G i)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have htop : gadgetSeqStab w G i = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← gadgetSeqDim_def, heq, Module.finrank_fin_fun])
  have huniv : (gadgetSeqVals w G i).subsumFinset = Finset.univ := by
    ext a
    simp only [Finset.mem_univ, iff_true]
    have ha : a ∈ gadgetSeqStab w G i := by rw [htop]; trivial
    rw [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at ha
    exact mem_subsumFinset_of_mem_sumsetStabilizer ha
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact hw (hasZeroSumCycle_of_subsumFinset_eq_univ_of_nontrivial
    (hG.1.pairwise_verts i) huniv)

/-- If there exist two distinct vertices outside `{v₀} ∪ ⋃_{j ≤ i} V_j`, then `0 < d_i`. -/
theorem useful_dim_pos_of_two_outside [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hw : ¬ HasZeroSumCycle w) (hG : IsUseful w G)
    {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    {i : Fin t} {x y : V} (hxy : x ≠ y) (hxv₀ : x ≠ v₀) (hyv₀ : y ≠ v₀)
    (hx : ∀ j : Fin t, j ≤ i → x ∉ gadgetSeqVerts G j)
    (hy : ∀ j : Fin t, j ≤ i → y ∉ gadgetSeqVerts G j) :
    0 < gadgetSeqDim w G i := by
  by_contra h0
  have hdim0 : gadgetSeqDim w G i = 0 := Nat.eq_zero_of_not_pos h0
  have hbot : gadgetSeqStab w G i = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rwa [← gadgetSeqDim_def])
  have hwxy : w x y = 0 := by
    have hmem := useful_edge_weight_mem_stabilizer hG hv₀ hw₀ hxy hxv₀ hyv₀ hx hy
    rwa [hbot, Submodule.mem_bot] at hmem
  have hwyx : w y x = 0 := by
    have hmem := useful_edge_weight_mem_stabilizer hG hv₀ hw₀ hxy.symm hyv₀ hxv₀ hy hx
    rwa [hbot, Submodule.mem_bot] at hmem
  exact hw ((hasZeroSumCycle_iff w).mpr
    ⟨[x, y], isDirectedCycle_pair hxy, by rw [cycleWeight_pair, hwxy, hwyx, add_zero]⟩)

/-- Sharp repaired Lemma `lem:gadseq` part (ii): assuming `1 ≤ k`, `¬ HasZeroSumCycle w`,
`IsUseful w G`, `v₀ ∉ ⋃_j V_j` with zero out-edges, and for each `i` with `i.val + 1 < t` there
exist two distinct vertices outside `{v₀} ∪ ⋃_{j ≤ i} V_j`, we have
(a) `0 < d_i` for every `i` with `i.val + 1 < t`,
(b) `d_i < k` for every `i`, and
(c) `StrictAnti (gadgetSeqDim w G)`, i.e. `k > d_0 > d_1 > ... > d_{t-1}`. -/
theorem useful_dim_strict_decreasing [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hk : 1 ≤ k) (hw : ¬ HasZeroSumCycle w) (hG : IsUseful w G)
    {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    (hrem : ∀ i : Fin t, i.val + 1 < t →
      ∃ x y : V, x ≠ y ∧ x ≠ v₀ ∧ y ≠ v₀ ∧
        (∀ j : Fin t, j ≤ i → x ∉ gadgetSeqVerts G j) ∧
        (∀ j : Fin t, j ≤ i → y ∉ gadgetSeqVerts G j)) :
    (∀ i : Fin t, i.val + 1 < t → 0 < gadgetSeqDim w G i) ∧
    (∀ i : Fin t, gadgetSeqDim w G i < k) ∧
    StrictAnti (gadgetSeqDim w G) := by
  have hpos : ∀ i : Fin t, i.val + 1 < t → 0 < gadgetSeqDim w G i := fun i hi ↦ by
    obtain ⟨x, y, hxy, hxv₀, hyv₀, hx, hy⟩ := hrem i hi
    exact useful_dim_pos_of_two_outside hw hG hv₀ hw₀ hxy hxv₀ hyv₀ hx hy
  have hlt_k : ∀ i : Fin t, gadgetSeqDim w G i < k := useful_dim_lt hk hw hG
  have hstep : ∀ (i j : Fin t), i < j → gadgetSeqDim w G j < gadgetSeqDim w G i := by
    intro i j hij
    have hi_lt : i.val + 1 < t := lt_of_le_of_lt hij j.isLt
    have hdi_pos : 0 < gadgetSeqDim w G i := hpos i hi_lt
    have hstab_le : gadgetSeqStab w G j ≤ gadgetSeqStab w G i :=
      useful_stab_antitone hG hv₀ hw₀ (le_of_lt hij)
    have hdim_le : gadgetSeqDim w G j ≤ gadgetSeqDim w G i := Submodule.finrank_mono hstab_le
    refine lt_of_le_of_ne hdim_le fun heq ↦ ?_
    have hstab_eq : gadgetSeqStab w G j = gadgetSeqStab w G i :=
      Submodule.eq_of_le_of_finrank_eq hstab_le heq
    have hBi_ne_bot : gadgetSeqStab w G i ≠ ⊥ := fun hbot ↦ by
      have : gadgetSeqDim w G i = 0 := by rw [gadgetSeqDim_def, hbot, finrank_bot]
      omega
    obtain ⟨a, haBi, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBi_ne_bot
    have hHsub : ∀ x ∈ (gadgetSeqStab w G i).toAddSubgroup,
        x ∈ (gadgetSeqVals w G j).subsumFinset := by
      intro x hx
      have hx' : x ∈ gadgetSeqStab w G j := hstab_eq.symm ▸ hx
      rw [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at hx'
      exact mem_subsumFinset_of_mem_sumsetStabilizer hx'
    have hGjne : (G j).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hamem : a ∈ (gadgetSeqVals w G j).subsumFinset := hHsub a haBi
      rw [gadgetSeqVals_def, h] at hamem
      simp only [Finset.empty_val, Multiset.map_zero, Multiset.subsumFinset_zero,
        Finset.mem_singleton] at hamem
      exact ha0 hamem
    have hwH : ∀ x ∈ (G j).biUnion Gadget.verts, ∀ y ∈ (G j).biUnion Gadget.verts, x ≠ y →
        w x y ∈ (gadgetSeqStab w G i).toAddSubgroup := by
      intro x hx y hy hxy
      have hnot : ∀ z ∈ gadgetSeqVerts G j, ∀ l : Fin t, l ≤ i → z ∉ gadgetSeqVerts G l :=
        fun z hz l hli hzl ↦ Finset.disjoint_left.mp
          (hG.1.disjoint_gadgetSeqVerts (lt_of_le_of_lt hli hij).ne) hzl hz
      exact useful_edge_weight_mem_stabilizer hG hv₀ hw₀ hxy
        (fun h ↦ hv₀ j (h ▸ hx)) (fun h ↦ hv₀ j (h ▸ hy)) (hnot x hx) (hnot y hy)
    exact hw (hasZeroSumCycle_of_subsumFinset_eq_addSubgroup
      (H := (gadgetSeqStab w G i).toAddSubgroup) hGjne (hG.1.pairwise_verts j) hwH hHsub)
  exact ⟨hpos, hlt_k, fun _ _ hij ↦ hstep _ _ hij⟩

/-- Cardinality-form convenience corollary of `useful_dim_strict_decreasing` for finite vertex
sets. -/
theorem useful_dim_strict_decreasing_of_card [Fintype V] [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hk : 1 ≤ k) (hw : ¬ HasZeroSumCycle w) (hG : IsUseful w G)
    {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    (hcard : ∀ i : Fin t, i.val + 1 < t →
      2 ≤ (Finset.univ \
        (insert v₀ ((Finset.univ.filter (· ≤ i)).biUnion (gadgetSeqVerts G)))).card) :
    (∀ i : Fin t, i.val + 1 < t → 0 < gadgetSeqDim w G i) ∧
    (∀ i : Fin t, gadgetSeqDim w G i < k) ∧
    StrictAnti (gadgetSeqDim w G) := by
  refine useful_dim_strict_decreasing hk hw hG hv₀ hw₀ fun i hi ↦ ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two (hcard i hi))
  have hx' := (Finset.mem_sdiff.mp hx).2
  have hy' := (Finset.mem_sdiff.mp hy).2
  refine ⟨x, y, hxy, fun h ↦ hx' (h ▸ Finset.mem_insert_self _ _),
    fun h ↦ hy' (h ▸ Finset.mem_insert_self _ _),
    fun j hj hxj ↦ hx' (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hxj⟩)),
    fun j hj hyj ↦ hy' (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hyj⟩))⟩

/-- Explicit counterexample to the literal statement of Lemma `lem:gadseq` part (ii) without a
hypothesis ensuring remaining vertices outside `{v₀} ∪ ⋃_{j ≤ i} V_j`: on `Fin 4` with `p = 5`,
`k = 1`, `t = 2`, there exist a zero-sum-cycle-free weighting `w`, a vertex `v₀ = 0` with zero
out-edges, and a useful reduced collection `G : Fin 2 → Finset (Gadget (Fin 4))` avoiding `v₀`,
yet `gadgetSeqDim w G 0 = 0 = gadgetSeqDim w G 1`. -/
theorem gadseq_strict_decreasing_counterexample :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (w : Fin 4 → Fin 4 → Fin 1 → ZMod 5) (G : Fin 2 → Finset (Gadget (Fin 4))) (v₀ : Fin 4),
      ¬ HasZeroSumCycle w ∧
      IsUsefulReduced w G ∧
      (∀ j : Fin 2, v₀ ∉ gadgetSeqVerts G j) ∧
      (∀ u : Fin 4, u ≠ v₀ → w v₀ u = 0) ∧
      gadgetSeqDim w G 0 = 0 ∧
      gadgetSeqDim w G 1 = 0 ∧
      ¬ (gadgetSeqDim w G 1 < gadgetSeqDim w G 0) ∧
      ¬ StrictAnti (gadgetSeqDim w G) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let w₀ : Fin 4 → Fin 4 → Fin 1 → ZMod 5 := fun _ _ _ ↦ (1 : ZMod 5)
  let φ : Fin 4 → Fin 1 → ZMod 5 := fun x _ ↦ if x = 0 then 0 else (1 : ZMod 5)
  let w : Fin 4 → Fin 4 → Fin 1 → ZMod 5 := fun x y ↦ w₀ x y + φ x - φ y
  have hw₀_no : ¬ HasZeroSumCycle w₀ := by
    rw [hasZeroSumCycle_iff]
    rintro ⟨C, hC, hCwt⟩
    have hlen_lo : 2 ≤ C.length :=
      hC.two_le_length_of_isLoopless (isLoopless_completeLooplessDigraph (Fin 4))
    have hlen_hi : C.length ≤ 4 := by simpa using hC.nodup.length_le_card
    have hwt : cycleWeight w₀ C 0 = (C.length : ZMod 5) := by
      rw [cycleWeight_of_fst (fun _ _ ↦ (1 : ZMod 5)) C]
      clear hC hCwt hlen_lo hlen_hi
      induction C with
      | nil => simp
      | cons _ rest ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_comm]
    have h0 : (C.length : ZMod 5) = 0 := by rw [← hwt]; exact congrFun hCwt 0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hw_no : ¬ HasZeroSumCycle w := by rwa [hasZeroSumCycle_potential_shift]
  have hw_zero : ∀ u : Fin 4, u ≠ 0 → w 0 u = 0 := fun u hu ↦ by ext i; simp [w, w₀, φ, hu]
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  let g₀ : Gadget (Fin 4) := triangleGadget h12 h23 h13
  let G : Fin 2 → Finset (Gadget (Fin 4)) := fun j ↦ if j = 0 then {g₀} else ∅
  have hg₀_val : g₀.val w = fun _ ↦ (1 : ZMod 5) := by
    rw [Gadget.val_potential_shift, triangleGadget_val]; ext i; simp [w₀]
  have hG0_vals : gadgetSeqVals w G 0 = {(fun _ : Fin 1 ↦ (1 : ZMod 5))} := by
    simp [gadgetSeqVals_def, G, hg₀_val]
  have hG1_vals : gadgetSeqVals w G 1 = 0 := by simp [gadgetSeqVals_def, G]
  have hG0_subsum : (gadgetSeqVals w G 0).subsumFinset =
      {0, (fun _ : Fin 1 ↦ (1 : ZMod 5))} := by
    rw [hG0_vals, show ({(fun _ : Fin 1 ↦ (1 : ZMod 5))} : Multiset _) =
      (fun _ : Fin 1 ↦ (1 : ZMod 5)) ::ₘ 0 from rfl, Multiset.subsumFinset_cons,
      Multiset.subsumFinset_zero]
    ext x
    simp
  have hG0_card : (gadgetSeqVals w G 0).subsumFinset.card = 2 := by
    rw [hG0_subsum, Finset.card_pair]
    intro h
    exact zero_ne_one (congrFun h 0)
  have hG1_card : (gadgetSeqVals w G 1).subsumFinset.card = 1 := by
    rw [hG1_vals, Multiset.subsumFinset_zero, Finset.card_singleton]
  have hGvalid : GadgetSeqValid G := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [G] at hij ⊢
    · intro i j g₁ hg₁ g₂ hg₂ hne
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, G, ↓reduceIte, one_ne_zero, Finset.mem_singleton,
          Finset.notMem_empty] at hg₁ hg₂
      subst hg₁ hg₂; exact absurd rfl (hne.resolve_left (not_not.mpr rfl))
    · intro i g hg
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, G, ↓reduceIte, one_ne_zero, Finset.mem_singleton,
          Finset.notMem_empty] at hg
      subst hg
      exact triangleGadget_card_verts h12 h23 h13
  have hGuseful : IsUseful w G := by
    refine ⟨hGvalid, fun G' hG'valid hlex ↦ ?_⟩
    have hsum_card : 3 * ((G' 0).card + (G' 1).card) ≤ 4 := by
      have hdisj01 : Disjoint (gadgetSeqVerts G' 0) (gadgetSeqVerts G' 1) :=
        hG'valid.disjoint_gadgetSeqVerts (by decide)
      have hcard : ∀ j : Fin 2, (gadgetSeqVerts G' j).card = 3 * (G' j).card := fun j ↦ by
        rw [gadgetSeqVerts_def, Finset.card_biUnion (hG'valid.pairwise_verts j),
          Finset.sum_congr rfl fun g hg ↦ hG'valid.card_verts_eq_three hg,
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hunion : (gadgetSeqVerts G' 0 ∪ gadgetSeqVerts G' 1).card ≤ 4 := by
        simpa using (Finset.card_le_univ (gadgetSeqVerts G' 0 ∪ gadgetSeqVerts G' 1))
      rw [Finset.card_union_of_disjoint hdisj01, hcard 0, hcard 1] at hunion
      omega
    have htotal : (G' 0).card + (G' 1).card ≤ 1 := by omega
    have hle_subsum : ∀ (H : Finset (Gadget (Fin 4))), H.card ≤ 1 →
        (H.val.map (Gadget.val w)).subsumFinset.card ≤ 2 := by
      intro H hH
      by_cases hH0 : H.card = 0
      · rw [Finset.card_eq_zero.mp hH0]; simp
      · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp (by omega : H.card = 1)
        have hsing : ({g} : Finset (Gadget (Fin 4))).val.map (Gadget.val w) = g.val w ::ₘ 0 := rfl
        rw [hsing, Multiset.subsumFinset_cons, Multiset.subsumFinset_zero]
        exact (Finset.card_union_le _ _).trans (by simp)
    rw [lex_gadgetSeqProfile_iff] at hlex
    obtain ⟨i, hprefix, hlt⟩ := hlex
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hprefix hlt
    · have hle2 : (gadgetSeqVals w G' 0).subsumFinset.card ≤ 2 := hle_subsum (G' 0) (by omega)
      rw [hG0_card] at hlt; omega
    · have h0eq : (gadgetSeqVals w G' 0).subsumFinset.card = 2 := by
        have := hprefix 0 (by decide); rw [hG0_card] at this; exact this.symm
      have hG'0_ne : (G' 0).card ≠ 0 := fun h0 ↦ by
        have h' : G' 0 = ∅ := Finset.card_eq_zero.mp h0
        rw [gadgetSeqVals_def, h'] at h0eq; simp at h0eq
      have hG'1_empty : G' 1 = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hG1_card, gadgetSeqVals_def, hG'1_empty] at hlt
      simp at hlt
  have hGred : IsUsefulReduced w G := by
    refine ⟨hGuseful, fun i ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [isReduced_iff_card_subsumFinset]
      intro s hs
      rw [hG0_vals, Multiset.mem_singleton] at hs
      subst hs; rw [hG0_card, hG0_vals]; simp
    · rw [hG1_vals]; exact isReduced_zero
  have hv₀ : ∀ j : Fin 2, (0 : Fin 4) ∉ gadgetSeqVerts G j := fun j ↦ by
    fin_cases j <;> simp [gadgetSeqVerts_def, G, g₀, triangleGadget_verts]
  have hdim0 : gadgetSeqDim w G 0 = 0 := by
    rw [gadgetSeqDim_def, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hcard_le : Fintype.card (gadgetSeqStab w G 0) ≤ 2 := by
      have hsub : (Finset.univ.filter fun y : Fin 1 → ZMod 5 ↦ y ∈ gadgetSeqStab w G 0) ⊆
          (gadgetSeqVals w G 0).subsumFinset := fun y hy ↦ by
        have hy' := (Finset.mem_filter.mp hy).2
        rw [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at hy'
        exact mem_subsumFinset_of_mem_sumsetStabilizer hy'
      have h1 := Finset.card_le_card hsub
      rw [hG0_card] at h1
      simpa [Fintype.card_subtype] using h1
    have hmul : ∀ c : ZMod 5, c • x ∈ gadgetSeqStab w G 0 :=
      fun c ↦ (gadgetSeqStab w G 0).smul_mem c hx
    have hinj : Function.Injective (fun c : ZMod 5 ↦ (⟨c • x, hmul c⟩ : gadgetSeqStab w G 0)) := by
      intro c₁ c₂ h
      have h' : c₁ • x = c₂ • x := congrArg Subtype.val h
      have hsub : (c₁ - c₂) • x = 0 := by rw [sub_smul, h', sub_self]
      rcases smul_eq_zero.mp hsub with hc | hx'
      · exact sub_eq_zero.mp hc
      · exact absurd hx' hx0
    have h5le : 5 ≤ Fintype.card (gadgetSeqStab w G 0) := by
      simpa [ZMod.card] using Fintype.card_le_of_injective _ hinj
    omega
  have hdim1 : gadgetSeqDim w G 1 = 0 := by
    have hle := useful_dim_antitone hGuseful hv₀ hw_zero (show (0 : Fin 2) ≤ 1 by decide)
    omega
  refine ⟨w, G, 0, hw_no, hGred, hv₀, hw_zero, hdim0, hdim1, by omega, fun hanti ↦ ?_⟩
  have hlt := hanti (show (0 : Fin 2) < 1 by decide)
  omega

end UsefulSequenceLemma

end

end Papers.arxiv_2306_09033
