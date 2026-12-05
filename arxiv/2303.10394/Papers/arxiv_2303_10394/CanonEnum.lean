module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.PortGraph
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Nth

/-!
# Canonical Graph Representatives and Enumerations (`arXiv:2303.10394`)

Canonical isomorphism-class representatives and enumerations for Andrzej Pelc,
*"Explorable families of graphs"* (`arXiv:2303.10394`, Sections 2–3):

* Permutation relabeling `relabelAdjList` and computable canonical representative `canonRep`.
* Canonical port-numbered graphs `CanonGraph := { H : FinPortGraph // IsCanonical H }`,
  equipped with `LinearOrder`, `Primcodable`, and finiteness per size bound.
* The canonical enumeration `allGraphsEnum : ℕ ≃o CanonGraph` of all finite connected
  port-numbered graphs, and the canonical enumeration `canonEnum` of any infinite family
  `F : Set CanonGraph`.
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### Tuples, relabeling, and primitive-recursive list order -/

/-- All length-`k` lists of natural numbers strictly less than `n`. -/
def allTuples (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (allTuples n k).flatMap fun l => (List.range n).map fun x => x :: l

/-- Membership characterization for `allTuples`. -/
theorem mem_allTuples_iff (n k : ℕ) (l : List ℕ) :
    l ∈ allTuples n k ↔ l.length = k ∧ ∀ x ∈ l, x < n := by
  induction k generalizing l with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun _ hx => by simp [h] at hx⟩, fun ⟨h, _⟩ => h⟩
  | succ k ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, x, hx, rfl⟩
      obtain ⟨htlen, htlt⟩ := (ih t).1 ht
      refine ⟨by simp [htlen], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hyt
      · exact hx
      · exact htlt y hyt
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons x t =>
        refine ⟨t,
          (ih t).2 ⟨by simp at hlen; omega, fun y hy => hlt y (List.mem_cons_of_mem _ hy)⟩,
          x, hlt x List.mem_cons_self, rfl⟩

private theorem primrec₂_allTuples : Primrec₂ allTuples := by
  have hstep : Primrec₂ fun (n : ℕ) (p : ℕ × List (List ℕ)) =>
      p.2.flatMap fun l => (List.range n).map fun x => x :: l :=
    Primrec₂.mk (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec₂.mk (Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (Primrec₂.mk (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))))
  exact (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun n k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [allTuples, ← ih]

/-- Relabel adjacency list `L` by permutation list `q` (mapping new vertex `v` to old vertex `q[v]`,
and old vertex `w` to new vertex `q.idxOf w`). -/
def relabelAdjList (L : List (List ℕ)) (q : List ℕ) : List (List ℕ) :=
  q.map fun u => (L.getD u []).map fun w => q.idxOf w

private theorem primrec₂_relabelAdjList : Primrec₂ relabelAdjList := by
  have hget : Primrec₂ fun (L : List (List ℕ)) (u : ℕ) => L.getD u [] := Primrec.list_getD []
  have hidx : Primrec₂ fun (p : (List (List ℕ) × List ℕ) × ℕ) (w : ℕ) => p.1.2.idxOf w :=
    Primrec₂.mk (Primrec.list_idxOf.comp Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hrow : Primrec₂ fun (p : List (List ℕ) × List ℕ) (u : ℕ) =>
      (p.1.getD u []).map fun w => p.2.idxOf w :=
    Primrec₂.mk (Primrec.list_map (hget.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) hidx)
  exact Primrec₂.mk (Primrec.list_map Primrec.snd hrow)

private theorem relabelAdjList_length (L : List (List ℕ)) (q : List ℕ) :
    (relabelAdjList L q).length = q.length :=
  List.length_map _

/-- Generic primitive recursiveness of lexicographic `<` on `List α`. -/
private theorem primrecRel_list_lt {α : Type*} [Primcodable α] [LinearOrder α]
    (hlt : PrimrecRel (· < · : α → α → Prop)) :
    PrimrecRel (· < · : List α → List α → Prop) := by
  have hinner : Primrec₂ fun (p : (Option α × Option α) × α) (a : α) => decide (a < p.2) :=
    Primrec₂.mk (hlt.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide
  have hsome : Primrec₂ fun (ab : Option α × Option α) (b : α) =>
      Option.casesOn (motive := fun _ => Bool) ab.1 true fun a => decide (a < b) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.fst) (Primrec.const true) hinner
  have hmatch : Primrec₂ fun (a b : Option α) =>
      match a, b with
      | none, some _ => true
      | some x, some y => decide (x < y)
      | _, none => false := by
    refine Primrec₂.mk ((Primrec.option_casesOn Primrec.snd (Primrec.const false) hsome).of_eq ?_)
    rintro ⟨_ | _, _ | _⟩ <;> rfl
  have hprefix : Primrec₂ fun (p : List α × List α) (i : ℕ) =>
      (List.range i).all fun j => decide (p.1[j]? = p.2[j]?) :=
    Primrec₂.mk (Primrec.list_all (Primrec.list_range.comp Primrec.snd)
      (Primrec₂.mk (Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd)).decide))
  have hdiff : Primrec₂ fun (p : List α × List α) (i : ℕ) =>
      match p.1[i]?, p.2[i]? with
      | none, some _ => true
      | some a, some b => decide (a < b)
      | _, none => false :=
    Primrec₂.mk (hmatch.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have h : Primrec₂ fun (l₁ l₂ : List α) =>
      (List.range l₂.length).any fun i =>
        (List.range i).all (fun j => decide (l₁[j]? = l₂[j]?)) &&
        match l₁[i]?, l₂[i]? with
        | none, some _ => true
        | some a, some b => decide (a < b)
        | _, none => false :=
    Primrec₂.mk (Primrec.list_any (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.mk (Primrec.and.comp (hprefix.comp Primrec.fst Primrec.snd)
        (hdiff.comp Primrec.fst Primrec.snd))))
  refine Primrec₂.primrecRel (h.of_eq fun l₁ l₂ => ?_)
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  change _ ↔ List.Lex (· < ·) l₁ l₂
  constructor
  · rintro ⟨i, hi, hpre, hdiff⟩
    induction l₁ generalizing l₂ i with
    | nil =>
      cases l₂ with
      | nil => simp at hi
      | cons b t₂ => exact List.Lex.nil
    | cons a t₁ ih =>
      cases l₂ with
      | nil => simp at hi
      | cons b t₂ =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, decide_eq_true_eq] at hdiff
          exact List.Lex.rel hdiff
        | succ i =>
          have h0 : (a :: t₁)[0]? = (b :: t₂)[0]? := hpre 0 (Nat.zero_lt_succ i)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
          subst h0
          refine List.Lex.cons (ih (l₂ := t₂) (i := i) (by simp at hi; omega) ?_ ?_)
          · intro j hj
            simpa only [List.getElem?_cons_succ] using hpre (j + 1) (Nat.succ_lt_succ hj)
          · simpa only [List.getElem?_cons_succ] using hdiff
  · intro hlex
    induction hlex with
    | nil =>
      refine ⟨0, by simp, fun j hj => by omega, ?_⟩
      simp
    | @rel a b t₁ t₂ hab =>
      refine ⟨0, by simp, fun j hj => by omega, ?_⟩
      simpa only [List.getElem?_cons_zero, decide_eq_true_eq] using hab
    | @cons a t₁ t₂ _ ih =>
      rcases ih with ⟨i, hi, hpre, hdiff⟩
      refine ⟨i + 1, by simp; omega, fun j hj => ?_, by simpa using hdiff⟩
      cases j with
      | zero => rfl
      | succ j => simpa only [List.getElem?_cons_succ] using hpre j (Nat.lt_of_succ_lt_succ hj)

private theorem primrecRel_list_list_nat_le :
    PrimrecRel (· ≤ · : List (List ℕ) → List (List ℕ) → Prop) := by
  have hlt : PrimrecRel (· < · : List (List ℕ) → List (List ℕ) → Prop) :=
    primrecRel_list_lt (primrecRel_list_lt Primrec.nat_lt)
  exact (hlt.comp Primrec.snd Primrec.fst).not.of_eq fun ⟨l₁, l₂⟩ => not_lt

/-! ### Port isomorphism characterization via permutation relabeling -/

/-- Every permutation `q` of `0, ..., H.size - 1` produces a port-isomorphic `FinPortGraph`. -/
private theorem relabelAdjList_valid_and_iso (H : FinPortGraph) (q : List ℕ)
    (hqlen : q.length = H.size) (hqnd : q.Nodup) (hqlt : ∀ x ∈ q, x < H.size) :
    ∃ H' : FinPortGraph, H'.adjList = relabelAdjList H.adjList q ∧ FinPortGraph.IsPortIso H H' := by
  have hqmem : ∀ x < H.size, x ∈ q := by
    intro x hx
    have hsub : q.toFinset ⊆ Finset.range H.size := by
      intro y hy
      rw [Finset.mem_range]
      exact hqlt y (List.mem_toFinset.1 hy)
    have hcard : q.toFinset.card = (Finset.range H.size).card := by
      rw [List.toFinset_card_of_nodup hqnd, Finset.card_range, hqlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hx)
  let L' := relabelAdjList H.adjList q
  have hL'len : L'.length = H.size := (relabelAdjList_length _ _).trans hqlen
  have hqget_lt : ∀ v (hv : v < L'.length), q[v]'(by omega) < H.adjList.length :=
    fun v hv => hqlt _ (List.getElem_mem (by omega))
  have hrow' : ∀ v (hv : v < L'.length),
      L'[v] = (H.adjList[q[v]'(by omega)]'(hqget_lt v hv)).map (q.idxOf) := by
    intro v hv
    simp only [L', relabelAdjList, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (hqget_lt v hv)]
  let e : Fin H.size ≃ Fin L'.length :=
    { toFun := fun w => ⟨q.idxOf w.val, by
        have hlt := List.idxOf_lt_length_iff.2 (hqmem w.val w.isLt)
        omega⟩
      invFun := fun v => ⟨q[v.val]'(by omega), hqget_lt v.val v.isLt⟩
      left_inv := fun w => Fin.ext (List.getElem_idxOf _)
      right_inv := fun v => Fin.ext (nodup_idxOf_getElem hqnd v.val (by omega)) }
  have he_symm_val : ∀ v : Fin L'.length, (e.symm v).val = q[v.val]'(by omega) := fun _ => rfl
  have hqx_eq : ∀ x : Fin H.size, q[(e x).val]'(by
      have hlt := (e x).isLt; omega) = x.val := fun x => by
    have hlt : q.idxOf x.val < q.length := List.idxOf_lt_length_iff.2 (hqmem x.val x.isLt)
    exact List.getElem_idxOf hlt
  have hvalid : IsValidAdjList L' := by
    have hpos : 0 < L'.length := by have := H.size_pos; omega
    have hmem_lt : ∀ v (hv : v < L'.length), ∀ w ∈ L'[v], w < L'.length := by
      intro v hv w hw
      rw [hrow' v hv, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      have hult := H.valid.mem_lt _ _ u hu
      have hidx := List.idxOf_lt_length_iff.2 (hqmem u hult)
      omega
    have hnodup : ∀ v (hv : v < L'.length), L'[v].Nodup := by
      intro v hv
      rw [hrow' v hv]
      refine (H.valid.nodup _ _).map_on ?_
      intro a ha b hb hab
      have halt := H.valid.mem_lt _ _ a ha
      have hblt := H.valid.mem_lt _ _ b hb
      have heab : e ⟨a, halt⟩ = e ⟨b, hblt⟩ := Fin.ext hab
      exact congrArg Fin.val (e.injective heab)
    have hloopless : ∀ v (hv : v < L'.length), v ∉ L'[v] := by
      intro v hv hmem
      rw [hrow' v hv, List.mem_map] at hmem
      rcases hmem with ⟨u, hu, huq⟩
      have hult := H.valid.mem_lt _ _ u hu
      have he : e ⟨u, hult⟩ = ⟨v, hv⟩ := Fin.ext huq
      have hu_eq : u = q[v]'(by omega) := by
        have := congrArg (fun x => (e.symm x).val) he
        simpa only [Equiv.symm_apply_apply, he_symm_val] using this
      rw [hu_eq] at hu
      exact H.valid.loopless _ _ hu
    have hsymm : ∀ v₁ (hv₁ : v₁ < L'.length) v₂ (hv₂ : v₂ < L'.length),
        v₂ ∈ L'[v₁] → v₁ ∈ L'[v₂] := by
      intro v₁ hv₁ v₂ hv₂ hmem
      rw [hrow' v₁ hv₁, List.mem_map] at hmem
      rcases hmem with ⟨u, hu, huq⟩
      have hult := H.valid.mem_lt _ _ u hu
      have he : e ⟨u, hult⟩ = ⟨v₂, hv₂⟩ := Fin.ext huq
      have hu_eq : u = q[v₂]'(by omega) := by
        have := congrArg (fun x => (e.symm x).val) he
        simpa only [Equiv.symm_apply_apply, he_symm_val] using this
      rw [hu_eq] at hu
      have hrev := H.valid.symm _ _ _ (hqget_lt v₂ hv₂) hu
      rw [hrow' v₂ hv₂, List.mem_map]
      exact ⟨q[v₁]'(by omega), hrev, nodup_idxOf_getElem hqnd v₁ (by omega)⟩
    have hadj_iff : ∀ x y : Fin H.size,
        H.toSimpleGraph.Adj x y ↔ (adjListGraph L').Adj (e x) (e y) := by
      intro x y
      rw [H.toSimpleGraph_adj_iff]
      constructor
      · intro hxy
        have h1 : (e y).val ∈ L'[(e x).val] := by
          rw [hrow' (e x).val (e x).isLt, List.mem_map]
          refine ⟨y.val, ?_, rfl⟩
          simpa only [hqx_eq x] using hxy
        have h2 : (e x).val ∈ L'[(e y).val] := hsymm _ _ _ _ h1
        have hne : e x ≠ e y := fun h => by
          have := e.injective h
          subst this
          exact H.valid.loopless x.val x.isLt hxy
        exact ⟨h1, h2, hne⟩
      · intro h
        have h1 := h.1
        rw [hrow' (e x).val (e x).isLt, List.mem_map] at h1
        rcases h1 with ⟨u, hu, huq⟩
        have hult := H.valid.mem_lt _ _ u hu
        have heq : (⟨u, hult⟩ : Fin H.size) = y := e.injective (Fin.ext huq)
        have huv : u = y.val := congrArg Fin.val heq
        subst huv
        simpa only [hqx_eq x] using hu
    have hconn : (adjListGraph L').Connected := by
      have : Nonempty (Fin L'.length) := ⟨⟨0, hpos⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨p⟩ := H.toSimpleGraph_connected.preconnected (e.symm u) (e.symm v)
      have hmap : ∀ {a b : Fin H.size}, H.toSimpleGraph.Walk a b →
          (adjListGraph L').Reachable (e a) (e b) := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hab _ ih => exact ((hadj_iff _ _).1 hab).reachable.trans ih
      simpa only [Equiv.apply_symm_apply] using hmap p
    exact ⟨hpos, hmem_lt, hnodup, hloopless, hsymm, hconn⟩
  let H' : FinPortGraph := ⟨L', hvalid⟩
  refine ⟨H', rfl, FinPortGraph.isPortIso_iff.2 ⟨{
    toEquiv := e
    adj_iff := fun x y => by
      rw [H.toSimpleGraph_adj_iff, H'.toSimpleGraph_adj_iff]
      constructor
      · intro hxy
        change (e y).val ∈ L'[(e x).val]
        rw [hrow' (e x).val (e x).isLt, List.mem_map]
        exact ⟨y.val, by simpa only [hqx_eq x] using hxy, rfl⟩
      · intro hxy
        change (e y).val ∈ L'[(e x).val] at hxy
        rw [hrow' (e x).val (e x).isLt, List.mem_map] at hxy
        rcases hxy with ⟨u, hu, huq⟩
        have hult := H.valid.mem_lt _ _ u hu
        have huv : u = y.val := congrArg Fin.val (e.injective (Fin.ext huq : e ⟨u, hult⟩ = e y))
        subst huv
        simpa only [hqx_eq x] using hu
    degree_eq := fun x => by
      rw [H.degree_eq_row_length, H'.degree_eq_row_length]
      change H.adjList[x.val].length = L'[(e x).val].length
      rw [hrow' (e x).val (e x).isLt, List.length_map]
      simp only [hqx_eq x]
    port_val_eq := fun x w => by
      rw [H'.port_val_eq_idxOf, H.port_val_eq_idxOf]
      change L'[(e x).val].idxOf (e w.1).val = H.adjList[x.val].idxOf w.1.val
      have hrow_x : L'[(e x).val] = H.adjList[x.val].map q.idxOf := by
        rw [hrow' (e x).val (e x).isLt]
        simp only [hqx_eq x]
      rw [hrow_x]
      have hmem : w.1.val ∈ H.adjList[x.val] := (H.toSimpleGraph_adj_iff x w.1).1 w.2
      have hnd : (H.adjList[x.val].map q.idxOf).Nodup := by
        simpa only [← hrow_x] using hvalid.nodup (e x).val (e x).isLt
      have hidx_lt : H.adjList[x.val].idxOf w.1.val < (H.adjList[x.val].map q.idxOf).length := by
        rw [List.length_map]
        exact List.idxOf_lt_length_iff.2 hmem
      have hget : (H.adjList[x.val].map q.idxOf)[H.adjList[x.val].idxOf w.1.val]'hidx_lt =
          (e w.1).val := by
        rw [List.getElem_map, List.getElem_idxOf]
        rfl
      rw [← hget]
      exact nodup_idxOf_getElem hnd _ hidx_lt
  }⟩⟩

/-- Every `PortIso` between two `FinPortGraph`s arises from a permutation `relabelAdjList`. -/
private theorem eq_relabelAdjList_of_portIso {H₁ H₂ : FinPortGraph}
    (e : PortIso H₁.toPortNumbering H₂.toPortNumbering) :
    ∃ q : List ℕ, q.length = H₁.size ∧ q.Nodup ∧ (∀ x ∈ q, x < H₁.size) ∧
      H₂.adjList = relabelAdjList H₁.adjList q := by
  have hsize : H₁.size = H₂.size := by
    have := Fintype.card_congr e.toEquiv
    simpa only [Fintype.card_fin] using this
  let q : List ℕ := List.ofFn fun v : Fin H₂.size => (e.toEquiv.symm v).val
  have hqlen : q.length = H₁.size := by rw [List.length_ofFn, hsize]
  have hqnd : q.Nodup := by
    rw [List.nodup_ofFn]
    intro a b h
    exact e.toEquiv.symm.injective (Fin.ext h)
  have hqlt : ∀ x ∈ q, x < H₁.size := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨v, rfl⟩
    exact (e.toEquiv.symm v).isLt
  have hidx : ∀ u : Fin H₁.size, q.idxOf u.val = (e.toEquiv u).val := by
    intro u
    have hlt : (e.toEquiv u).val < q.length := by rw [List.length_ofFn]; exact (e.toEquiv u).isLt
    have hget : q[(e.toEquiv u).val]'hlt = u.val := by
      simp only [q, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    rw [← hget]
    exact nodup_idxOf_getElem hqnd (e.toEquiv u).val hlt
  refine ⟨q, hqlen, hqnd, hqlt, ?_⟩
  apply List.ext_getElem
  · rw [relabelAdjList_length, hqlen, hsize]; rfl
  · intro i hi₁ hi₂
    have hi2 : i < H₂.size := hi₁
    let u := e.toEquiv.symm ⟨i, hi2⟩
    have hrow : (relabelAdjList H₁.adjList q)[i]'hi₂ = (H₁.adjList[u.val]).map q.idxOf := by
      simp only [relabelAdjList, List.getElem_map]
      have hqi : q[i]'(by rw [List.length_ofFn]; exact hi2) = u.val := by
        simp only [q, List.getElem_ofFn, u]
      rw [hqi, List.getD_eq_getElem _ _ u.isLt]
      rfl
    rw [hrow]
    have hdeg : H₂.adjList[i].length = H₁.adjList[u.val].length := by
      have hd := e.degree_eq u
      rw [H₁.degree_eq_row_length, H₂.degree_eq_row_length] at hd
      have heu : e.toEquiv u = ⟨i, hi2⟩ := Equiv.apply_symm_apply _ _
      rw [heu] at hd
      exact hd.symm
    apply List.ext_getElem
    · rw [List.length_map]
      exact hdeg
    · intro p hp₁ hp₂
      rw [List.getElem_map]
      have hp_deg : p < H₁.toSimpleGraph.degree u := by
        rw [H₁.degree_eq_row_length]
        rwa [List.length_map] at hp₂
      have hstep := e.map_stepVertex u ⟨p, hp_deg⟩
      have hstep_val := congrArg Fin.val hstep
      rw [H₂.stepVertex_val] at hstep_val
      have hstep1 : (stepVertex H₁.toPortNumbering u ⟨p, hp_deg⟩).val = H₁.adjList[u.val][p] :=
        H₁.stepVertex_val u ⟨p, hp_deg⟩
      have h1 : q.idxOf (H₁.adjList[u.val][p]) =
          (e.toEquiv (stepVertex H₁.toPortNumbering u ⟨p, hp_deg⟩)).val := by
        rw [← hstep1]
        exact hidx _
      rw [h1, hstep_val]
      have heu : (e.toEquiv u).val = i := congrArg Fin.val (Equiv.apply_symm_apply _ _)
      simp only [heu]

/-! ### Canonical representatives (`CanonGraph`) -/

/-- A `FinPortGraph` is canonical if it is the minimum element of its `PortIso` class in the
size-then-lexicographic order. -/
def IsCanonical (H : FinPortGraph) : Prop :=
  ∀ H' : FinPortGraph, FinPortGraph.IsPortIso H H' → H ≤ H'

/-- Computable Boolean checker deciding `IsCanonical H`. -/
def checkCanonicalAdjList (L : List (List ℕ)) : Bool :=
  (allTuples L.length L.length).all fun q =>
    !(decide q.Nodup) || decide (L ≤ relabelAdjList L q)

/-- Correctness of `checkCanonicalAdjList`. -/
theorem checkCanonicalAdjList_iff (H : FinPortGraph) :
    checkCanonicalAdjList H.adjList = true ↔ IsCanonical H := by
  simp only [checkCanonicalAdjList, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, mem_allTuples_iff]
  constructor
  · intro hall H' hIso
    obtain ⟨e⟩ := FinPortGraph.isPortIso_iff.1 hIso
    obtain ⟨q, hqlen, hqnd, hqlt, hqeq⟩ := eq_relabelAdjList_of_portIso e
    have hle : H.adjList ≤ relabelAdjList H.adjList q :=
      (hall q ⟨hqlen, hqlt⟩).resolve_left (not_not.2 hqnd)
    rw [← hqeq] at hle
    have hsize : H.size = H'.size := by
      have := Fintype.card_congr e.toEquiv
      simpa only [Fintype.card_fin] using this
    exact FinPortGraph.le_of_size_eq_adjList_le hsize hle
  · intro hcan q ⟨hqlen, hqlt⟩
    by_cases hnd : q.Nodup
    · right
      obtain ⟨H', hH'adj, hiso⟩ := relabelAdjList_valid_and_iso H q hqlen hnd hqlt
      have hle := hcan H' hiso
      have hsize : H.size = H'.size := by
        change H.adjList.length = H'.adjList.length
        rw [hH'adj, relabelAdjList_length, hqlen]
      rw [FinPortGraph.le_iff_orderKey] at hle
      rw [← hH'adj]
      rcases hle.eq_or_lt with heq | hlt
      · exact le_of_eq (Prod.mk.inj (congrArg ofLex heq)).2
      · rcases Prod.Lex.lt_iff.1 hlt with hlt1 | ⟨_, hlt2⟩
        · exact absurd hlt1 (not_lt.2 hsize.ge)
        · exact le_of_lt hlt2
    · exact Or.inl hnd

/-- Computable decidability of `IsCanonical`. -/
instance instDecidablePredIsCanonical : DecidablePred IsCanonical :=
  fun H => decidable_of_iff (checkCanonicalAdjList H.adjList = true) (checkCanonicalAdjList_iff H)

/-- `IsCanonical` is a primitive recursive predicate on `FinPortGraph`. -/
theorem primrecPred_isCanonical : PrimrecPred IsCanonical := by
  have hchk : Primrec fun L : List (List ℕ) => checkCanonicalAdjList L :=
    Primrec.list_all
      (primrec₂_allTuples.comp Primrec.list_length Primrec.list_length)
      (Primrec₂.mk (Primrec.or.comp
        (Primrec.not.comp (primrecPred_list_nodup_nat.comp Primrec.snd).decide)
        (primrecRel_list_list_nat_le.comp Primrec.fst
          (primrec₂_relabelAdjList.comp Primrec.fst Primrec.snd)).decide))
  refine Primrec.primrecPred ((hchk.comp FinPortGraph.primrec_adjList).of_eq fun H => ?_)
  exact Bool.eq_iff_iff.2 (by
    rw [decide_eq_true_eq]
    exact checkCanonicalAdjList_iff H)

/-- Canonical finite connected port-numbered graphs (one canonical representative per
port-preserving isomorphism class). -/
abbrev CanonGraph := { H : FinPortGraph // IsCanonical H }

/-- `Primcodable` instance on `CanonGraph`. -/
instance instPrimcodableCanonGraph : Primcodable CanonGraph :=
  Primcodable.subtype primrecPred_isCanonical

/-- Underlying `FinPortGraph` extraction from `CanonGraph` is primitive recursive. -/
theorem primrec_canonGraph_val : Primrec (Subtype.val : CanonGraph → FinPortGraph) :=
  Primrec.subtype_val (hp := primrecPred_isCanonical)

/-- A function into `CanonGraph` is primitive recursive iff its underlying `FinPortGraph` is. -/
theorem primrec_canonGraph_iff {α : Type*} [Primcodable α] {f : α → CanonGraph} :
    Primrec f ↔ Primrec fun a => (f a).1 :=
  ⟨fun hf => primrec_canonGraph_val.comp hf,
   fun hf => (Primrec.subtype_val_iff (hp := primrecPred_isCanonical)).1 hf⟩

/-- Two canonical graphs are port-isomorphic if and only if they are equal. -/
theorem canonGraph_isPortIso_iff_eq {G₁ G₂ : CanonGraph} :
    FinPortGraph.IsPortIso G₁.1 G₂.1 ↔ G₁ = G₂ := by
  constructor
  · intro h
    exact Subtype.ext (le_antisymm (G₁.2 G₂.1 h) (G₂.2 G₁.1 (FinPortGraph.isPortIso_symm h)))
  · rintro rfl
    exact FinPortGraph.isPortIso_refl G₁.1

/-- Computable minimum relabeling of an adjacency list `L`. -/
private def minRelabelAdjList (L : List (List ℕ)) : List (List ℕ) :=
  let perms := (allTuples L.length L.length).filter fun q => decide q.Nodup
  (perms.map (relabelAdjList L)).foldl (fun acc x => if x ≤ acc then x else acc) L

private theorem foldl_min_mem_or_init (l : List (List (List ℕ))) (init : List (List ℕ)) :
    l.foldl (fun acc x => if x ≤ acc then x else acc) init = init ∨
      l.foldl (fun acc x => if x ≤ acc then x else acc) init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    dsimp only [List.foldl]
    rcases ih (if a ≤ init then a else init) with h | h
    · rw [h]
      split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem foldl_min_le_init (l : List (List (List ℕ))) (init : List (List ℕ)) :
    l.foldl (fun acc x => if x ≤ acc then x else acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    dsimp only [List.foldl]
    refine (ih _).trans ?_
    split_ifs with h
    · exact h
    · exact le_rfl

private theorem foldl_min_le_mem (l : List (List (List ℕ))) (init y : List (List ℕ))
    (hy : y ∈ l) : l.foldl (fun acc x => if x ≤ acc then x else acc) init ≤ y := by
  induction l generalizing init with
  | nil => cases hy
  | cons a t ih =>
    dsimp only [List.foldl]
    rcases List.mem_cons.1 hy with rfl | hyt
    · refine (foldl_min_le_init t _).trans ?_
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
    · exact ih _ hyt

private theorem minRelabelAdjList_spec (H : FinPortGraph) :
    ∃ H' : FinPortGraph, H'.adjList = minRelabelAdjList H.adjList ∧
      FinPortGraph.IsPortIso H H' ∧ IsCanonical H' := by
  let perms := (allTuples H.adjList.length H.adjList.length).filter fun q => decide q.Nodup
  let cands := perms.map (relabelAdjList H.adjList)
  have hmem : minRelabelAdjList H.adjList = H.adjList ∨ minRelabelAdjList H.adjList ∈ cands :=
    foldl_min_mem_or_init cands H.adjList
  have hbuild : ∃ H' : FinPortGraph,
      H'.adjList = minRelabelAdjList H.adjList ∧ FinPortGraph.IsPortIso H H' := by
    rcases hmem with heq | hin
    · exact ⟨H, heq.symm, FinPortGraph.isPortIso_refl H⟩
    · rw [List.mem_map] at hin
      rcases hin with ⟨q, hq, hqeq⟩
      rw [List.mem_filter, mem_allTuples_iff, decide_eq_true_eq] at hq
      obtain ⟨H', hH'adj, hiso⟩ := relabelAdjList_valid_and_iso H q hq.1.1 hq.2 hq.1.2
      exact ⟨H', hH'adj.trans hqeq, hiso⟩
  obtain ⟨H', hH'adj, hiso⟩ := hbuild
  refine ⟨H', hH'adj, hiso, fun H'' hIso'' => ?_⟩
  obtain ⟨e⟩ := FinPortGraph.isPortIso_iff.1 (FinPortGraph.isPortIso_trans hiso hIso'')
  obtain ⟨q, hqlen, hqnd, hqlt, hqeq⟩ := eq_relabelAdjList_of_portIso e
  have hqmem : H''.adjList ∈ cands := by
    rw [hqeq, List.mem_map]
    exact ⟨q, List.mem_filter.2 ⟨(mem_allTuples_iff _ _ _).2 ⟨hqlen, hqlt⟩,
      by rw [decide_eq_true_eq]; exact hqnd⟩, rfl⟩
  have hle : H'.adjList ≤ H''.adjList := by
    rw [hH'adj]
    exact foldl_min_le_mem cands H.adjList H''.adjList hqmem
  have hsize : H'.size = H''.size := by
    obtain ⟨e'⟩ := FinPortGraph.isPortIso_iff.1 hIso''
    have := Fintype.card_congr e'.toEquiv
    simpa only [Fintype.card_fin] using this
  exact FinPortGraph.le_of_size_eq_adjList_le hsize hle

/-- Canonical representative of any `FinPortGraph` in its port-preserving isomorphism class. -/
def canonRep (H : FinPortGraph) : CanonGraph :=
  have hspec := minRelabelAdjList_spec H
  let H' : FinPortGraph := ⟨minRelabelAdjList H.adjList, by
    rcases hspec with ⟨G, hG, _, _⟩
    rw [← hG]
    exact G.valid⟩
  ⟨H', by
    rcases hspec with ⟨G, hG, _, hcan⟩
    have hEq : H' = G := FinPortGraph.ext hG.symm
    exact hEq ▸ hcan⟩

/-- `canonRep H` is port-isomorphic to `H`. -/
theorem canonRep_isPortIso (H : FinPortGraph) : FinPortGraph.IsPortIso H (canonRep H).1 := by
  rcases minRelabelAdjList_spec H with ⟨G, hG, hiso, _⟩
  have hEq : (canonRep H).1 = G := FinPortGraph.ext hG.symm
  exact hEq ▸ hiso

/-- `canonRep H` has the same size as `H`. -/
theorem canonRep_size (H : FinPortGraph) : (canonRep H).1.size = H.size := by
  obtain ⟨e⟩ := FinPortGraph.isPortIso_iff.1 (canonRep_isPortIso H)
  have h := Fintype.card_congr e.toEquiv
  simpa only [Fintype.card_fin] using h.symm

/-- `canonRep` is primitive recursive. -/
theorem primrec_canonRep : Primrec canonRep := by
  have hperms : Primrec fun L : List (List ℕ) =>
      (allTuples L.length L.length).filter fun q => decide q.Nodup :=
    (Primrec.listFilter primrecPred_list_nodup_nat).comp
      (primrec₂_allTuples.comp Primrec.list_length Primrec.list_length)
  have hcands : Primrec fun L : List (List ℕ) =>
      ((allTuples L.length L.length).filter fun q => decide q.Nodup).map (relabelAdjList L) :=
    Primrec.list_map hperms (Primrec₂.mk (primrec₂_relabelAdjList.comp Primrec.fst Primrec.snd))
  have hstep : Primrec₂ fun (_ : List (List ℕ)) (p : List (List ℕ) × List (List ℕ)) =>
      if p.2 ≤ p.1 then p.2 else p.1 :=
    Primrec₂.mk (Primrec.ite
      (primrecRel_list_list_nat_le.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  have hmin : Primrec minRelabelAdjList := Primrec.list_foldl hcands Primrec.id hstep
  exact primrec_canonGraph_iff.2 (FinPortGraph.primrec_iff_adjList.2
    (hmin.comp FinPortGraph.primrec_adjList))

/-! ### Finiteness per size bound and canonical enumerations -/

private def allListsOfLen {α : Type*} (pool : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => (allListsOfLen pool k).flatMap fun t => pool.map fun x => x :: t

private theorem mem_allListsOfLen {α : Type*} (pool : List α) (k : ℕ) (L : List α)
    (hlen : L.length = k) (hmem : ∀ x ∈ L, x ∈ pool) : L ∈ allListsOfLen pool k := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => exact List.mem_singleton_self _
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases L with
    | nil => simp at hlen
    | cons x t =>
      simp only [allListsOfLen, List.mem_flatMap, List.mem_map]
      exact ⟨t, ih t (by simp at hlen; omega) (fun y hy => hmem y (List.mem_cons_of_mem _ hy)),
        x, hmem x List.mem_cons_self, rfl⟩

/-- For every size bound `n`, there are only finitely many `FinPortGraph`s of size `≤ n`. -/
theorem finite_finPortGraph_size_le (n : ℕ) :
    { H : FinPortGraph | H.size ≤ n }.Finite := by
  let rows (m : ℕ) : List (List ℕ) :=
    (List.range (m + 1)).flatMap fun k => allTuples m k
  let tables (m : ℕ) : List (List (List ℕ)) := allListsOfLen (rows m) m
  let allT : Finset (List (List ℕ)) := ((List.range (n + 1)).flatMap tables).toFinset
  have hsub : FinPortGraph.adjList '' { H : FinPortGraph | H.size ≤ n } ⊆
      (allT : Set (List (List ℕ))) := by
    rintro _ ⟨H, hH, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap]
    refine ⟨H.size, List.mem_range.2 (Nat.lt_succ_of_le hH),
      mem_allListsOfLen (rows H.size) H.size H.adjList rfl ?_⟩
    intro row hrow
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hrow
    have hsub_row : H.adjList[u].toFinset ⊆ Finset.range H.size := by
      intro x hx
      rw [Finset.mem_range]
      exact H.valid.mem_lt u hu x (List.mem_toFinset.1 hx)
    have hlen_le : H.adjList[u].length ≤ H.size := by
      have := Finset.card_le_card hsub_row
      rwa [List.toFinset_card_of_nodup (H.valid.nodup u hu), Finset.card_range] at this
    simp only [rows, List.mem_flatMap, List.mem_range]
    exact ⟨H.adjList[u].length, Nat.lt_succ_of_le hlen_le,
      (mem_allTuples_iff H.size H.adjList[u].length H.adjList[u]).2
        ⟨rfl, fun x hx => H.valid.mem_lt u hu x hx⟩⟩
  exact Set.Finite.of_finite_image (allT.finite_toSet.subset hsub)
    (fun a _ b _ h => FinPortGraph.ext h)

/-- For every size bound `n`, there are only finitely many `CanonGraph`s of size `≤ n`. -/
theorem finite_canonGraph_size_le (n : ℕ) :
    { G : CanonGraph | G.1.size ≤ n }.Finite :=
  (finite_finPortGraph_size_le n).preimage (Subtype.val_injective.injOn)

/-- The star graph on `n + 1` vertices (vertex `0` connected to `1, ..., n`). -/
def starGraph (n : ℕ) : FinPortGraph where
  adjList :=
    (List.range n).map (· + 1) :: List.replicate n [0]
  valid := by
    let L := (List.range n).map (· + 1) :: List.replicate n [0]
    have hlen : L.length = n + 1 := by simp [L]
    have hpos : 0 < L.length := hlen ▸ Nat.zero_lt_succ n
    have hmem_lt : ∀ u (hu : u < L.length), ∀ v ∈ L[u], v < L.length := by
      intro u hu v hv
      cases u with
      | zero =>
        simp only [L, List.getElem_cons_zero, List.mem_map, List.mem_range] at hv
        rcases hv with ⟨k, hk, rfl⟩
        omega
      | succ u =>
        simp only [L, List.getElem_cons_succ, List.getElem_replicate, List.mem_singleton] at hv
        omega
    have hnodup : ∀ u (hu : u < L.length), L[u].Nodup := by
      intro u hu
      cases u with
      | zero =>
        simp only [L, List.getElem_cons_zero]
        exact List.nodup_range.map (fun _ _ h => by omega)
      | succ u =>
        simp only [L, List.getElem_cons_succ, List.getElem_replicate]
        exact List.nodup_singleton 0
    have hloopless : ∀ u (hu : u < L.length), u ∉ L[u] := by
      intro u hu hmem
      cases u with
      | zero =>
        simp only [L, List.getElem_cons_zero, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨k, _, hk⟩
        omega
      | succ u =>
        simp only [L, List.getElem_cons_succ, List.getElem_replicate, List.mem_singleton] at hmem
        omega
    have hsymm : ∀ u (hu : u < L.length) v (hv : v < L.length), v ∈ L[u] → u ∈ L[v] := by
      intro u hu v hv hvu
      cases u with
      | zero =>
        simp only [L, List.getElem_cons_zero, List.mem_map, List.mem_range] at hvu
        rcases hvu with ⟨k, _, rfl⟩
        simp [L]
      | succ u =>
        simp only [L, List.getElem_cons_succ, List.getElem_replicate, List.mem_singleton] at hvu
        subst hvu
        simp only [L, List.getElem_cons_zero, List.mem_map, List.mem_range]
        exact ⟨u, by omega, rfl⟩
    have hconn : (adjListGraph L).Connected := by
      have : Nonempty (Fin L.length) := ⟨⟨0, hpos⟩⟩
      have h0 : ∀ v : Fin L.length, (adjListGraph L).Reachable ⟨0, hpos⟩ v := by
        intro v
        rcases v with ⟨v, hv⟩
        cases v with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ k =>
          refine SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩
          · simp only [L, List.getElem_cons_zero, List.mem_map, List.mem_range]
            exact ⟨k, by omega, rfl⟩
          · simp [L]
          · intro h; exact Nat.zero_ne_add_one k (congrArg Fin.val h)
      exact SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)
    exact ⟨hpos, hmem_lt, hnodup, hloopless, hsymm, hconn⟩

/-- `starGraph n` has `n + 1` vertices. -/
theorem starGraph_size (n : ℕ) : (starGraph n).size = n + 1 := by
  rw [FinPortGraph.size_eq_adjList_length]
  simp [starGraph]

/-- In `starGraph n`, two vertices are adjacent iff one is `0` and the other is nonzero. -/
theorem starGraph_adj_iff (n : ℕ) (u v : Fin (starGraph n).size) :
    (starGraph n).toSimpleGraph.Adj u v ↔
      (u.val = 0 ∧ v.val ≠ 0) ∨ (u.val ≠ 0 ∧ v.val = 0) := by
  have hsz : (starGraph n).size = n + 1 := starGraph_size n
  rw [FinPortGraph.adj_iff]
  have h0 : ∀ h : 0 < (starGraph n).adjList.length,
      (starGraph n).adjList[0]'h = (List.range n).map (· + 1) := fun _ => rfl
  have hs : ∀ (k : ℕ) (h : k + 1 < (starGraph n).adjList.length),
      (starGraph n).adjList[k + 1]'h = [0] := fun k h => by
    have h' : k < n := by simp [starGraph] at h; omega
    exact List.getElem_replicate (n := n) (a := [0]) (i := k) (by simpa using h')
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  cases u with
  | zero =>
    cases v with
    | zero => simp
    | succ k =>
      simp only [h0, hs, List.mem_map, List.mem_range, List.mem_singleton, ne_eq, Fin.mk.injEq]
      exact ⟨fun _ => Or.inl ⟨trivial, Nat.succ_ne_zero k⟩,
        fun _ => ⟨⟨k, by omega, rfl⟩, trivial, Nat.zero_ne_add_one k⟩⟩
  | succ k =>
    cases v with
    | zero =>
      simp only [h0, hs, List.mem_map, List.mem_range, List.mem_singleton, ne_eq, Fin.mk.injEq]
      exact ⟨fun _ => Or.inr ⟨Nat.succ_ne_zero k, trivial⟩,
        fun _ => ⟨trivial, ⟨k, by omega, rfl⟩, Nat.add_one_ne_zero k⟩⟩
    | succ m =>
      simp [hs]

/-- The set of all `CanonGraph`s is infinite. -/
theorem infinite_univ_canonGraph : (Set.univ : Set CanonGraph).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => canonRep (starGraph n)) ?_
    (fun _ => Set.mem_univ _)
  intro a b h
  have hs := congrArg (fun G : CanonGraph => G.1.size) h
  rw [canonRep_size, canonRep_size, starGraph_size, starGraph_size] at hs
  omega

/-- Every initial segment `{ H : CanonGraph | H < G }` is finite. -/
theorem finite_Iio_canonGraph (G : CanonGraph) : { H : CanonGraph | H < G }.Finite :=
  (finite_canonGraph_size_le G.1.size).subset fun _ hlt =>
    FinPortGraph.size_le_of_le (le_of_lt hlt)

/-- The canonical order isomorphism `ℕ ≃o CanonGraph` enumerating all finite connected
port-numbered graphs in increasing size-then-lexicographic order (`{H_i : i ≥ 1}` in Section 3). -/
noncomputable def allGraphsEnum : ℕ ≃o CanonGraph := by
  classical
  let idx : CanonGraph → ℕ := fun G => (finite_Iio_canonGraph G).toFinset.card
  have hidx_strict : StrictMono idx := by
    intro G₁ G₂ hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro H hH
      rw [Set.Finite.mem_toFinset] at hH ⊢
      exact lt_trans hH hlt
    · intro heq
      have hmem : G₁ ∈ (finite_Iio_canonGraph G₂).toFinset :=
        (Set.Finite.mem_toFinset _).2 hlt
      rw [← heq, Set.Finite.mem_toFinset] at hmem
      exact lt_irrefl G₁ hmem
  have hidx_surj : Function.Surjective idx := by
    intro n
    induction n with
    | zero =>
      let G₀ := canonRep (starGraph 0)
      let S := insert G₀ (finite_Iio_canonGraph G₀).toFinset
      let m := S.min' (Finset.insert_nonempty _ _)
      refine ⟨m, ?_⟩
      dsimp only [idx]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro H hH
      rw [Set.Finite.mem_toFinset] at hH
      have hm_le_G₀ : m ≤ G₀ := Finset.min'_le S G₀ (Finset.mem_insert_self _ _)
      have hH_mem : H ∈ S := Finset.mem_insert_of_mem
        ((Set.Finite.mem_toFinset _).2 (lt_of_lt_of_le hH hm_le_G₀))
      exact not_lt_of_ge (Finset.min'_le S H hH_mem) hH
    | succ n ih =>
      obtain ⟨G, hG⟩ := ih
      have habove : { H : CanonGraph | G < H }.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hfin : (Set.univ : Set CanonGraph).Finite := by
          refine ((finite_Iio_canonGraph G).insert G).subset fun H _ => ?_
          rcases lt_trichotomy H G with h1 | rfl | h2
          · exact Set.mem_insert_of_mem _ h1
          · exact Set.mem_insert _ _
          · exfalso
            have : H ∈ (∅ : Set CanonGraph) := hemp ▸ h2
            exact this
        exact infinite_univ_canonGraph hfin
      obtain ⟨U, hGU⟩ := habove
      let S := insert U ((finite_Iio_canonGraph U).toFinset.filter (fun H => G < H))
      let m := S.min' (Finset.insert_nonempty _ _)
      have hGm : G < m := by
        have hm := Finset.min'_mem S (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.1 hm with hmU | hm'
        · exact show G < S.min' (Finset.insert_nonempty _ _) from hmU.symm ▸ hGU
        · exact (Finset.mem_filter.1 hm').2
      refine ⟨m, ?_⟩
      have hset : (finite_Iio_canonGraph m).toFinset =
          insert G (finite_Iio_canonGraph G).toFinset := by
        ext H
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · intro hHm
          rcases lt_trichotomy H G with h1 | rfl | h2
          · exact Or.inr h1
          · exact Or.inl rfl
          · exfalso
            have hm_le_U : m ≤ U := Finset.min'_le S U (Finset.mem_insert_self _ _)
            have hHS : H ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.2
              ⟨(Set.Finite.mem_toFinset _).2 (lt_of_lt_of_le hHm hm_le_U), h2⟩)
            exact not_lt_of_ge (Finset.min'_le S H hHS) hHm
        · rintro (rfl | hHG)
          · exact hGm
          · exact lt_trans hHG hGm
      have hcard : idx m = idx G + 1 := by
        dsimp only [idx]
        rw [hset, Finset.card_insert_of_notMem (by simp [Set.Finite.mem_toFinset])]
      rw [hcard, hG]
  let e := Equiv.ofBijective idx ⟨hidx_strict.injective, hidx_surj⟩
  exact {
    toEquiv := e.symm
    map_rel_iff' := by
      intro a b
      rw [← hidx_strict.le_iff_le]
      change e (e.symm a) ≤ e (e.symm b) ↔ a ≤ b
      simp only [Equiv.apply_symm_apply]
  }

/-- Canonical enumeration of an infinite family `F : Set CanonGraph` in increasing
size-then-lexicographic order (`{G_i : i ≥ 1}` in Section 2, 0-indexed). -/
noncomputable def canonEnum (F : Set CanonGraph) : ℕ → CanonGraph :=
  fun i => allGraphsEnum (Nat.nth (fun n => allGraphsEnum n ∈ F) i)

private theorem infinite_preimage_allGraphsEnum {F : Set CanonGraph} (hInf : F.Infinite) :
    (Set.ofPred fun n => allGraphsEnum n ∈ F).Infinite := by
  intro hfin
  apply hInf
  have hsub : F ⊆ allGraphsEnum '' (Set.ofPred fun n => allGraphsEnum n ∈ F) := by
    intro G hG
    refine ⟨allGraphsEnum.symm G, ?_, OrderIso.apply_symm_apply _ G⟩
    change allGraphsEnum (allGraphsEnum.symm G) ∈ F
    simpa only [OrderIso.apply_symm_apply] using hG
  exact (hfin.image allGraphsEnum).subset hsub

/-- Every element of `canonEnum F` belongs to `F` when `F` is infinite. -/
theorem canonEnum_mem {F : Set CanonGraph} (hInf : F.Infinite) (i : ℕ) :
    canonEnum F i ∈ F :=
  Nat.nth_mem_of_infinite (infinite_preimage_allGraphsEnum hInf) i

/-- `canonEnum F` is strictly increasing in the canonical graph order when `F` is infinite. -/
theorem canonEnum_strictMono {F : Set CanonGraph} (hInf : F.Infinite) :
    StrictMono (canonEnum F) :=
  allGraphsEnum.strictMono.comp (Nat.nth_strictMono (infinite_preimage_allGraphsEnum hInf))

/-- `canonEnum F` has non-decreasing graph sizes when `F` is infinite. -/
theorem canonEnum_size_monotone {F : Set CanonGraph} (hInf : F.Infinite) :
    Monotone (fun i => (canonEnum F i).1.size) :=
  fun _ _ h => FinPortGraph.size_le_of_le ((canonEnum_strictMono hInf).monotone h)

/-- Every `G ∈ F` appears at a unique index in `canonEnum F` when `F` is infinite. -/
theorem exists_canonEnum_eq {F : Set CanonGraph} (_hInf : F.Infinite) {G : CanonGraph}
    (hG : G ∈ F) : ∃ i : ℕ, canonEnum F i = G := by
  classical
  refine ⟨Nat.count (fun n => allGraphsEnum n ∈ F) (allGraphsEnum.symm G), ?_⟩
  dsimp only [canonEnum]
  have hmem : allGraphsEnum (allGraphsEnum.symm G) ∈ F := by
    simpa only [OrderIso.apply_symm_apply] using hG
  rw [Nat.nth_count hmem, OrderIso.apply_symm_apply]

/-- Uniqueness of the canonical enumeration: any strictly increasing enumeration of `F` equals
`canonEnum F`. -/
theorem canonEnum_eq_of_strictMono {F : Set CanonGraph} {f : ℕ → CanonGraph}
    (hMono : StrictMono f) (hRange : Set.range f = F) :
    canonEnum F = f := by
  have hgMono : StrictMono (fun i => allGraphsEnum.symm (f i)) :=
    allGraphsEnum.symm.strictMono.comp hMono
  have hInfF : F.Infinite := by
    rw [← hRange]
    exact Set.infinite_range_of_injective hMono.injective
  have hInfN := infinite_preimage_allGraphsEnum hInfF
  have hmem : ∀ n, allGraphsEnum n ∈ F ↔ ∃ k, allGraphsEnum.symm (f k) = n := by
    intro n
    rw [← hRange]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk, OrderIso.symm_apply_apply]⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg allGraphsEnum hk
      simpa only [OrderIso.apply_symm_apply] using this
  have hEqN : ∀ i, Nat.nth (fun n => allGraphsEnum n ∈ F) i = allGraphsEnum.symm (f i) := by
    intro i
    induction i with
    | zero =>
      have h0 : allGraphsEnum (allGraphsEnum.symm (f 0)) ∈ F :=
        (hmem _).2 ⟨0, rfl⟩
      have hge : allGraphsEnum.symm (f 0) ≤ Nat.nth (fun n => allGraphsEnum n ∈ F) 0 := by
        obtain ⟨k, hk⟩ := (hmem _).1 (Nat.nth_mem_of_infinite hInfN 0)
        rw [← hk]
        exact hgMono.monotone (Nat.zero_le k)
      have hle : Nat.nth (fun n => allGraphsEnum n ∈ F) 0 ≤ allGraphsEnum.symm (f 0) := by
        rw [Nat.nth_zero]
        exact Nat.sInf_le h0
      exact le_antisymm hle hge
    | succ i ih =>
      have hmem_succ : allGraphsEnum (allGraphsEnum.symm (f (i + 1))) ∈ F :=
        (hmem _).2 ⟨i + 1, rfl⟩
      have hle :
          Nat.nth (fun n => allGraphsEnum n ∈ F) (i + 1) ≤ allGraphsEnum.symm (f (i + 1)) := by
        rw [Nat.nth_add_one_le_iff hInfN hmem_succ, ih]
        exact hgMono (Nat.lt_succ_self i)
      have hge :
          allGraphsEnum.symm (f (i + 1)) ≤ Nat.nth (fun n => allGraphsEnum n ∈ F) (i + 1) := by
        obtain ⟨k, hk⟩ := (hmem _).1 (Nat.nth_mem_of_infinite hInfN (i + 1))
        have hlt : allGraphsEnum.symm (f i) < allGraphsEnum.symm (f k) := by
          rw [← ih, hk]
          exact Nat.nth_strictMono hInfN (Nat.lt_succ_self i)
        have hik : i + 1 ≤ k := hgMono.lt_iff_lt.1 hlt
        rw [← hk]
        exact hgMono.monotone hik
      exact le_antisymm hle hge
  funext i
  dsimp only [canonEnum]
  rw [hEqN i, OrderIso.apply_symm_apply]

/-- In any infinite family `F`, all sufficiently late graphs in `canonEnum F` have size `> B`. -/
theorem exists_forall_canonEnum_size_gt {F : Set CanonGraph} (hInf : F.Infinite) (B : ℕ) :
    ∃ m : ℕ, ∀ j > m, B < (canonEnum F j).1.size := by
  have hfin : { j : ℕ | (canonEnum F j).1.size ≤ B }.Finite :=
    (finite_canonGraph_size_le B).preimage (canonEnum_strictMono hInf).injective.injOn
  obtain ⟨m, hm⟩ := hfin.bddAbove
  refine ⟨m, fun j hj => ?_⟩
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (hm hle) hj

end Papers.arxiv_2303_10394

end
