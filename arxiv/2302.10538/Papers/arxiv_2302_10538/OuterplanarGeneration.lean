module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.OuterplanarClosure

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.ThomassenMenger
import PaperLib.Combinatorics.GraphMinor.Treewidth
import Mathlib.Data.Finset.Card
import Papers.arxiv_2302_10538.BilabelledMinors
import Papers.arxiv_2302_10538.LasserreMinors

/-!
# Inductive Generation of $\mathcal{OP}$ and $\mathcal{L}_1 = \mathcal{OP}$

This module formalizes the outerplanar edge-subdivision lemma (Lemma 4.25 / `lem:op-helper`),
inductive generation of bilabelled graphs in $\mathcal{OP}$ (Lemma 4.26 / `lem:generation`),
coincidence $\mathcal{L}_1 = \mathcal{OP}$ (Theorem 4.27 / `cor:op`), and coincidence of
underlying simple graphs of $\mathcal{L}_1$ with outerplanar graphs (Theorem 4.21 / `lem:op`).

## Main declarations

* `Papers.arxiv_2302_10538.exists_subdivideEdge_isOuterplanar`: edge subdivision preserves
  outerplanarity (Lemma 4.25 / `lem:op-helper`).
* `Papers.arxiv_2302_10538.op_generation`: inductive decomposition of $\mathcal{OP}$
  (Lemma 4.26 / `lem:generation`).
* `Papers.arxiv_2302_10538.inLasserre_one_iff_inOP`: $\mathcal{L}_1 = \mathcal{OP}$
  (Theorem 4.27 / `cor:op`).
* `Papers.arxiv_2302_10538.underlyingLasserre_one_iff_isOuterplanar`: underlying simple graphs of
  $\mathcal{L}_1$ coincide with outerplanar graphs (Theorem 4.21 / `lem:op`).

## Source correspondence

Corresponds to Section 4.4 (`sec:t-equals-one`: Theorem 4.21 / `lem:op`, Lemma 4.25 /
`lem:op-helper`, Lemma 4.26 / `lem:generation`, Theorem 4.27 / `cor:op`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open BilabelledGraph (parallelSetoid seriesSetoid)

private lemma joinFin_one_inl : joinFin 1 (.inl 0) = 0 := by decide
private lemma joinFin_one_inr : joinFin 1 (.inr 0) = 1 := by decide
private lemma atomicA_in_ne_out : (atomicA 1 0 1).inLabel 0 ≠ (atomicA 1 0 1).outLabel 0 :=
  (joinFin 1).injective.ne (by simp)


section EdgeSubdivisionHelper

private def subdivideEdgeOpt {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph (Option V) where
  Adj | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(u, v)
      | none, some a => a = u ∨ a = v | some a, none => a = u ∨ a = v | none, none => False
  symm := ⟨by rintro (_ | a) (_ | b) h
              exacts [h, h, h, ⟨h.1.symm, fun e ↦ h.2 (Sym2.eq_swap.trans e)⟩]⟩
  loopless := ⟨by rintro (_ | a) h; exacts [h, G.loopless.irrefl a h.1]⟩

private def subdivideEdgeOptIso {V : Type*} (G : SimpleGraph V) (u v : V) :
    subdivideEdgeOpt G u v ≃g G.subdivideEdge s(u, v) where
  toEquiv := ⟨fun | none => .inr () | some a => .inl a,
    fun | .inl a => some a | .inr () => none,
    fun | none => rfl | some _ => rfl,
    fun | .inl _ => rfl | .inr () => rfl⟩
  map_rel_iff' {x y} := by
    rcases x with _ | a <;> rcases y with _ | b
    · simp [subdivideEdgeOpt]
    · simp [subdivideEdgeOpt, SimpleGraph.subdivideEdge_adj_inr_inl, Sym2.mem_iff, or_comm]
    · simp [subdivideEdgeOpt, SimpleGraph.subdivideEdge_adj_inl_inr, Sym2.mem_iff, or_comm]
    · simp [subdivideEdgeOpt, SimpleGraph.subdivideEdge_adj_inl_inl]

private lemma acyclic_exists_subsingleton_neighbors {W : Type*} [Finite W] [Nonempty W]
    {G : SimpleGraph W} (hG : G.IsAcyclic) : ∃ v : W, {w : W | G.Adj v w}.Subsingleton := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let P (n : ℕ) := ∃ (u v : W) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have h0 : P 0 := let ⟨x⟩ := ‹Nonempty W›; ⟨x, x, .nil, Walk.IsPath.nil, rfl⟩
  have hbd : ∀ n, P n → n < Fintype.card W := fun n ⟨_, _, p, hp, hn⟩ ↦ by
    have := hp.support_nodup.length_le_card; rw [Walk.length_support] at this; omega
  have hex : ∃ n, ¬ P n := ⟨Fintype.card W, fun h ↦ by have := hbd _ h; omega⟩
  have hm0 : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h ↦ Nat.find_spec hex (h ▸ h0)
  obtain ⟨u, v, p, hp, hlen⟩ := not_not.mp (Nat.find_min hex (Nat.sub_lt hm0 zero_lt_one))
  refine ⟨v, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hsupp {w} (hw : G.Adj v w) : w ∈ p.support := by_contra fun hn ↦
    Nat.find_spec hex ⟨u, w, p.concat hw, hp.concat hn hw, by rw [p.length_concat, hlen]; omega⟩
  exact (hG.eq_penultimate_of_adj_end hp hw₁ (hsupp hw₁)).trans
    (hG.eq_penultimate_of_adj_end hp hw₂ (hsupp hw₂)).symm

/-- Lemma `lem:op-helper`: subdividing a suitable edge incident to a non-isolated vertex `u` in
an outerplanar graph preserves outerplanarity. -/
lemma exists_subdivideEdge_isOuterplanar {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : IsOuterplanar F) (u : V) (hnu : ∃ w, F.Adj u w) :
    ∃ v, F.Adj u v ∧ IsOuterplanar (F.subdivideEdge s(u, v)) := by
  classical
  let N : Set V := {w : V | F.Adj u w}
  have : Nonempty N := let ⟨w, hw⟩ := hnu; ⟨⟨w, hw⟩⟩
  let R : Set V := (insert u N)ᶜ
  let Att (C : (F.induce R).ConnectedComponent) : Set N :=
    {v : N | ∃ x : R, (F.induce R).connectedComponentMk x = C ∧ F.Adj x.1 v.1}
  have hN_ne_u {v : N} : v.1 ≠ u := (F.ne_of_adj v.2).symm
  have att_le_two (C : (F.induce R).ConnectedComponent) {v₁ v₂ v₃ : N}
      (h₁ : v₁ ∈ Att C) (h₂ : v₂ ∈ Att C) (h₃ : v₃ ∈ Att C) : v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
    by_contra! hne; obtain ⟨hne12, hne13, hne23⟩ := hne
    let vs : Fin 3 → N | 0 => v₁ | 1 => v₂ | 2 => v₃
    have hvs : Function.Injective vs := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [vs]
    have hxC : ∀ j, ∃ x : R, (F.induce R).connectedComponentMk x = C ∧ F.Adj x.1 (vs j).1
      | 0 => h₁ | 1 => h₂ | 2 => h₃
    let I : Fin 2 → Set V | 0 => {u} | 1 => Subtype.val '' C.supp
    let J : Fin 3 → Set V := fun j ↦ {(vs j).1}
    have hCR {a} (ha : a ∈ Subtype.val '' C.supp) : a ∉ insert u N := fun h ↦
      let ⟨r, _, hr⟩ := ha; r.2 (hr ▸ h)
    apply hF.2; refine isMinor_k23_of_parts (G := F) I J
      (fun i ↦ by fin_cases i
                  exacts [connected_induce_singleton F u, connected_induce_component_supp C])
      (fun _ ↦ connected_induce_singleton F _)
      (Set.disjoint_singleton_left.mpr fun h ↦ hCR h (.inl rfl))
      (fun i j ↦ Set.disjoint_singleton_right.mpr fun h1 ↦ by
        fin_cases i; exacts [hN_ne_u h1, hCR h1 (.inr (vs j).2)])
      (fun _ _ hj ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hj (hvs (Subtype.ext (h1.symm.trans h2))))
      fun i j ↦ by
        fin_cases i; · exact ⟨u, rfl, (vs j).1, rfl, (vs j).2⟩
        · obtain ⟨x, hxC', hxv⟩ := hxC j
          exact ⟨x.1, ⟨x, (ConnectedComponent.mem_supp_iff C x).mpr hxC', rfl⟩, _, rfl, hxv⟩
  let H_u : SimpleGraph N :=
    { Adj := fun a b ↦ a ≠ b ∧ (F.Adj a.1 b.1 ∨ ∃ C, a ∈ Att C ∧ b ∈ Att C)
      symm := ⟨fun _ _ ⟨hn, h⟩ ↦ ⟨hn.symm, h.elim (fun h ↦ .inl h.symm)
        fun ⟨C, ha, hb⟩ ↦ .inr ⟨C, hb, ha⟩⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hHu_acyc : H_u.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_not_isMinor_completeGraph_fin3]; rintro ⟨B_H, hBH⟩
    let toAssign (C : (F.induce R).ConnectedComponent) : Option (Fin 3) :=
      if h : ∃ i : Fin 3, (Att C ∩ B_H i).Nonempty then some h.choose else none
    have hAssign_spec {C i} (h : toAssign C = some i) : (Att C ∩ B_H i).Nonempty := by
      dsimp only [toAssign] at h; split_ifs at h with hex
      cases Option.some.inj h; exact hex.choose_spec
    have hAssign_pair_or {C i j} {a b : N} (hab : a ≠ b) (haC : a ∈ Att C) (haB : a ∈ B_H i)
        (hbC : b ∈ Att C) (hbB : b ∈ B_H j) : toAssign C = some i ∨ toAssign C = some j := by
      have hex : ∃ k : Fin 3, (Att C ∩ B_H k).Nonempty := ⟨i, a, haC, haB⟩
      have hto : toAssign C = some hex.choose := by dsimp only [toAssign]; simp [hex]
      obtain ⟨c, hcC, hcB⟩ := hex.choose_spec
      by_cases hki : hex.choose = i; · exact .inl (hto.trans (congrArg some hki))
      by_cases hkj : hex.choose = j; · exact .inr (hto.trans (congrArg some hkj))
      have hac : a ≠ c := fun h ↦ (hBH.disjoint hki).notMem_of_mem_left hcB (h ▸ haB)
      have hbc : b ≠ c := fun h ↦ (hBH.disjoint hkj).notMem_of_mem_left hcB (h ▸ hbB)
      rcases att_le_two C haC hbC hcC with rfl | rfl | rfl <;> contradiction
    let B3 (i : Fin 3) : Set V :=
      (Subtype.val '' B_H i) ∪ {y | ∃ C, toAssign C = some i ∧ y ∈ Subtype.val '' C.supp}
    have hC_sub_B3 {C i} (hC : toAssign C = some i) {a} (ha : a ∈ C.supp) : a.1 ∈ B3 i :=
      .inr ⟨C, hC, a, ha, rfl⟩
    have hB3_conn (i : Fin 3) : (F.induce (B3 i)).Connected := by
      obtain ⟨v₀, hv₀⟩ := hBH.nonempty i
      let ιC (C) (hC : toAssign C = some i) : F.induce (Subtype.val '' C.supp) →g F.induce (B3 i) :=
        ⟨fun z ↦ ⟨z.1, .inr ⟨C, hC, z.2⟩⟩, fun h ↦ h⟩
      have reach_C {v : N} (hvB : v ∈ B_H i) {C} (hC : toAssign C = some i) (x : R)
          (hxC : (F.induce R).connectedComponentMk x = C) (hxv : F.Adj x.1 v.1) {r : R}
          (hrC : r ∈ C.supp) : (F.induce (B3 i)).Reachable
            ⟨v.1, .inl ⟨v, hvB, rfl⟩⟩ ⟨r.1, .inr ⟨C, hC, r, hrC, rfl⟩⟩ :=
        have mx : x.1 ∈ Subtype.val '' C.supp :=
          ⟨x, (ConnectedComponent.mem_supp_iff C x).mpr hxC, rfl⟩
        (Adj.reachable (G := F.induce (B3 i)) (u := ⟨v.1, .inl ⟨v, hvB, rfl⟩⟩)
          (v := ⟨x.1, .inr ⟨C, hC, mx⟩⟩) hxv.symm).trans
          ⟨((connected_induce_component_supp C).preconnected ⟨x.1, mx⟩ ⟨r.1, r, hrC, rfl⟩).some.map
            (ιC C hC)⟩
      have hH_reach {a b : B_H i} (q : (H_u.induce (B_H i)).Walk a b) :
          (F.induce (B3 i)).Reachable ⟨a.1.1, .inl ⟨a.1, a.2, rfl⟩⟩
            ⟨b.1.1, .inl ⟨b.1, b.2, rfl⟩⟩ := by
        induction q with | nil => exact .refl _ | @cons a₁ a₂ _ hadj _ ih =>
          refine Reachable.trans ?_ ih
          rcases hadj.2 with hFadj | ⟨C, ha₁C, ha₂C⟩; · exact Adj.reachable hFadj
          have hC := (hAssign_pair_or hadj.1 ha₁C a₁.2 ha₂C a₂.2).elim id id
          obtain ⟨x₁, hx₁C, hx₁a⟩ := ha₁C; obtain ⟨x₂, hx₂C, hx₂a⟩ := ha₂C
          exact (reach_C a₁.2 hC x₁ hx₁C hx₁a
            ((ConnectedComponent.mem_supp_iff C x₂).mpr hx₂C)).trans
            (Adj.reachable (G := F.induce (B3 i)) hx₂a)
      refine connected_induce_of_reachable ⟨v₀.1, .inl ⟨v₀, hv₀, rfl⟩⟩ ?_
      rintro ⟨z, ⟨v, hvB, rfl⟩ | ⟨C, hC, r, hrC, rfl⟩⟩
      · exact (hH_reach ((hBH.connected i).preconnected ⟨v, hvB⟩ ⟨v₀, hv₀⟩).some).symm
      · obtain ⟨v, ⟨x, hxC, hxv⟩, hvB⟩ := hAssign_spec hC
        exact (hH_reach ((hBH.connected i).preconnected ⟨v, hvB⟩ ⟨v₀, hv₀⟩).some).symm.trans
          (reach_C hvB hC x hxC hxv hrC)
    let e4 : Fin 4 ≃ Fin 3 ⊕ Unit := ⟨fun i ↦ if h : i.1 < 3 then .inl ⟨i.1, h⟩ else .inr (),
      fun | .inl i => ⟨i.1, by omega⟩ | .inr () => 3,
      fun i ↦ by fin_cases i <;> rfl, fun | .inl i => by fin_cases i <;> rfl | .inr () => rfl⟩
    let B : Fin 3 ⊕ Unit → Set V | .inl i => B3 i | .inr () => {u}
    have hB3_not_u {i : Fin 3} : u ∉ B3 i := by
      rintro (⟨_, _, hv⟩ | ⟨_, _, r, _, hr⟩); exacts [hN_ne_u hv, r.2 (.inl hr)]
    have hB3_disj {i j : Fin 3} (hij : i ≠ j) : Disjoint (B3 i) (B3 j) := by
      rw [Set.disjoint_left]; rintro z (⟨v₁, hv₁, rfl⟩ | ⟨_, hC₁, r₁, hr₁, rfl⟩)
        (⟨v₂, hv₂, h2⟩ | ⟨_, hC₂, r₂, hr₂, h2⟩)
      · exact (hBH.disjoint hij).notMem_of_mem_left hv₁ (Subtype.ext h2 ▸ hv₂)
      · exact r₂.2 (.inr (h2 ▸ v₁.2))
      · exact r₁.2 (.inr (h2.symm ▸ v₂.2))
      · obtain rfl : r₂ = r₁ := Subtype.ext h2
        exact hij (Option.some.inj (hC₁.symm.trans ((((ConnectedComponent.mem_supp_iff _ r₂).mp
          hr₁).symm.trans ((ConnectedComponent.mem_supp_iff _ r₂).mp hr₂)) ▸ hC₂)))
    have hadj_3 {i : Fin 3} : ∃ a ∈ B3 i, ∃ b ∈ ({u} : Set V), F.Adj a b :=
      let ⟨v, hv⟩ := hBH.nonempty i; ⟨v.1, .inl ⟨v, hv, rfl⟩, u, rfl, v.2.symm⟩
    have hadj_ij {i j : Fin 3} (hij : i ≠ j) : ∃ a ∈ B3 i, ∃ b ∈ B3 j, F.Adj a b := by
      obtain ⟨a, ha, b, hb, hab⟩ := hBH.exists_adj hij
      rcases hab.2 with hFadj | ⟨C, haC, hbC⟩
      · exact ⟨a.1, .inl ⟨a, ha, rfl⟩, b.1, .inl ⟨b, hb, rfl⟩, hFadj⟩
      · rcases hAssign_pair_or (fun h : a = b ↦ (hBH.disjoint hij).notMem_of_mem_left ha
            (h ▸ hb)) haC ha hbC hb with hC | hC
        · obtain ⟨x, hxC, hxb⟩ := hbC
          exact ⟨x.1, hC_sub_B3 hC ((ConnectedComponent.mem_supp_iff C x).mpr hxC),
            b.1, .inl ⟨b, hb, rfl⟩, hxb⟩
        · obtain ⟨x, hxC, hxa⟩ := haC
          exact ⟨a.1, .inl ⟨a, ha, rfl⟩, x.1,
            hC_sub_B3 hC ((ConnectedComponent.mem_supp_iff C x).mpr hxC), hxa.symm⟩
    apply hF.1; refine ⟨_, isMinorModel_precomp_iso
      (⟨e4, by simp⟩ : completeGraph (Fin 4) ≃g completeGraph (Fin 3 ⊕ Unit))
      ((isMinorModel_iff (completeGraph (Fin 3 ⊕ Unit)) F B).mpr ⟨
        fun | .inl i => let ⟨v, hv⟩ := hBH.nonempty i; ⟨v.1, .inl ⟨v, hv, rfl⟩⟩
            | .inr () => ⟨u, rfl⟩,
        fun | .inl i => hB3_conn i | .inr () => connected_induce_singleton F u,
        fun | .inl i, .inl j, h => hB3_disj fun e ↦ h (congrArg Sum.inl e)
            | .inl _, .inr (), _ => Set.disjoint_singleton_right.mpr hB3_not_u
            | .inr (), .inl _, _ => Set.disjoint_singleton_left.mpr hB3_not_u
            | .inr (), .inr (), h => absurd rfl h,
        fun | .inl i, .inl j, h => hadj_ij fun e ↦ h (congrArg Sum.inl e)
            | .inl _, .inr (), _ => hadj_3
            | .inr (), .inl j, _ =>
              let ⟨b, hb, a, ha, hba⟩ := hadj_3 (i := j); ⟨a, ha, b, hb, hba.symm⟩
            | .inr (), .inr (), h => absurd rfl h⟩)⟩
  obtain ⟨v, hv_sub⟩ := acyclic_exists_subsingleton_neighbors hHu_acyc
  let F' := subdivideEdgeOpt F u v.1
  have hmap : ∀ a b : V, F'.Adj (some a) (some b) → F.Adj a b := fun _ _ h ↦ h.1
  have hnone_adj : ∀ a b : V, F'.Adj none (some a) → F'.Adj none (some b) → F.Adj a b ∨ a = b := by
    rintro a b (rfl | rfl) (rfl | rfl); exacts [.inr rfl, .inl v.2, .inl v.2.symm, .inr rfl]
  have hF'_none : ∀ y : Option V, F'.Adj none y → y = some u ∨ y = some v.1 := by
    rintro (_ | a) h; exacts [h.elim, h.imp (congrArg some) (congrArg some)]
  refine ⟨v.1, v.2, (Iso.isOuterplanar_iff (subdivideEdgeOptIso F u v.1)).mp ?_⟩
  refine ⟨not_isMinor_k4_option_nbr_clique hF hmap hnone_adj hF'_none, fun ⟨B, hB⟩ ↦ ?_⟩
  by_cases hsing : ∃ j₀ : Fin 3, B (.inr j₀) = {none}
  · obtain ⟨j₀, hj₀⟩ := hsing; have huv_inl := k23_none_inr_branches hF'_none hB hj₀
    let e₂ : Fin 2 ≃ Fin 2 := if _ : some u ∈ B (.inl 0) then Equiv.refl _ else Equiv.swap 0 1
    let eK : completeBipartiteGraph (Fin 2) (Fin 3) ≃g completeBipartiteGraph (Fin 2) (Fin 3) :=
      ⟨Equiv.sumCongr e₂ (Equiv.swap 0 j₀), by rintro (i | j) (i' | j') <;> simp⟩
    let B₂ := fun w ↦ B (eK w)
    have hB₂ : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) F' B₂ :=
      isMinorModel_precomp_iso eK hB
    have hnone0 : B₂ (.inr 0) = {none} := by simpa [B₂, eK] using hj₀
    obtain ⟨hu0, hv1⟩ : some u ∈ B₂ (.inl 0) ∧ some v.1 ∈ B₂ (.inl 1) := by
      dsimp only [B₂, eK, Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_mk, e₂]
      split_ifs with h
      · exact huv_inl.elim id fun ⟨_, hu⟩ ↦
          absurd h ((hB.disjoint (by decide)).notMem_of_mem_right hu)
      · exact huv_inl.elim (fun ⟨hu, _⟩ ↦ absurd hu h) fun ⟨hv, hu⟩ ↦ ⟨hu, hv⟩
    have hno_none {w : Fin 2 ⊕ Fin 3} (hw : w ≠ .inr 0) : none ∉ B₂ w := fun h ↦
      (hB₂.disjoint hw).notMem_of_mem_left h (hnone0 ▸ rfl)
    have hB₂_conn {w : Fin 2 ⊕ Fin 3} (hw : w ≠ .inr 0) :
        (F.induce {a : V | some a ∈ B₂ w}).Connected := by
      obtain ⟨_ | a₀, hz₀⟩ := hB₂.nonempty w; · exact absurd hz₀ (hno_none hw)
      exact connected_induce_of_reachable ⟨a₀, hz₀⟩ fun ⟨b, hb⟩ ↦ reachable_induce_bypass_none hmap
        (fun h _ _ _ _ _ _ ↦ absurd h (hno_none hw)) hz₀ hb
        ((hB₂.connected w).preconnected ⟨some a₀, hz₀⟩ ⟨some b, hb⟩)
    let M (k : Fin 2) : Set V := {a : V | some a ∈ B₂ (.inr k.succ)}
    let S₀ : Set V := {a : V | some a ∈ B₂ (.inl 0)} \ {u}
    let S₁ : Set V := {a : V | some a ∈ B₂ (.inl 1)} \ {v.1}
    have no_dual (i_root i_other : Fin 2) (hne_i : i_root ≠ i_other) (x_root x_other : V)
        (hroot_mem : some x_root ∈ B₂ (.inl i_root))
        (hother_mem : some x_other ∈ B₂ (.inl i_other)) (hadj_ro : F.Adj x_root x_other)
        (D : (F.induce ({a : V | some a ∈ B₂ (.inl i_root)} \ {x_root})).ConnectedComponent)
        (hD0 : ∃ d ∈ D.supp, ∃ m ∈ M 0, F.Adj d.1 m)
        (hD1 : ∃ d ∈ D.supp, ∃ m ∈ M 1, F.Adj d.1 m) : False := by
      let I : Fin 2 → Set V | 0 => Subtype.val '' D.supp | 1 => {a | some a ∈ B₂ (.inl i_other)}
      let J : Fin 3 → Set V | 0 => {x_root} | 1 => M 0 | 2 => M 1
      have hdB {w₁ w₂ : Fin 2 ⊕ Fin 3} (hw : w₁ ≠ w₂) {x : V} (h1 : some x ∈ B₂ w₁)
          (h2 : some x ∈ B₂ w₂) : False := (hB₂.disjoint hw).notMem_of_mem_left h1 h2
      apply hF.2; refine isMinor_k23_of_parts (G := F) I J
        (fun i ↦ by fin_cases i <;> dsimp only [I]
                    exacts [connected_induce_component_supp D, hB₂_conn (by simp)])
        (fun j ↦ by fin_cases j <;> dsimp only [J]
                    exacts [connected_induce_singleton F x_root,
                      hB₂_conn (by simp), hB₂_conn (by simp)])
        (Set.disjoint_left.mpr fun _ ⟨d, _, h⟩ hz ↦
          hdB (fun e ↦ hne_i (Sum.inl.inj e)) d.2.1 (h ▸ hz))
        (fun i j ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          fin_cases i <;> fin_cases j <;> dsimp only [I, J] at h1 h2
          exacts [by rcases h1 with ⟨d, _, rfl⟩; exact d.2.2 h2,
            by rcases h1 with ⟨d, _, rfl⟩; exact hdB (by simp) d.2.1 h2,
            by rcases h1 with ⟨d, _, rfl⟩; exact hdB (by simp) d.2.1 h2,
            hdB (fun e ↦ hne_i.symm (Sum.inl.inj e)) h1 (h2 ▸ hroot_mem),
            hdB (by simp) h1 h2, hdB (by simp) h1 h2])
        (fun j₁ j₂ hj ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [J] at h1 h2
          exacts [hj rfl, hdB (by simp) (h1 ▸ hroot_mem) h2,
            hdB (by simp) (h1 ▸ hroot_mem) h2, hdB (by simp) (h2 ▸ hroot_mem) h1, hj rfl,
            hdB (by decide) h1 h2, hdB (by simp) (h2 ▸ hroot_mem) h1,
            hdB (by decide) h2 h1, hj rfl])
        (fun i j ↦ by
          have adj_other (k : Fin 2) : ∃ a ∈ I 1, ∃ b ∈ J k.succ, F.Adj a b := by
            obtain ⟨x, hx, y, hy, hxy⟩ := hB₂.exists_adj
              (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl i_other) (.inr k.succ))
            rcases x with _ | a; · exact absurd hx (hno_none (by simp))
            rcases y with _ | b; · exact absurd hy (hno_none (by simp))
            fin_cases k <;> exact ⟨a, hx, b, hy, hmap a b hxy⟩
          fin_cases i <;> fin_cases j <;> dsimp only [I, J]
          · obtain ⟨d₀, hd₀⟩ := D.nonempty_supp
            obtain ⟨x, hxS, hxu, hrx, hr⟩ := exists_adj_in_component_sdiff
              (hB₂_conn (by simp : (.inl i_root : Fin 2 ⊕ Fin 3) ≠ .inr 0))
              hroot_mem d₀.2.1 d₀.2.2
            exact ⟨x, ⟨⟨x, hxS, hxu⟩, (ConnectedComponent.mem_supp_iff D _).mpr
              ((ConnectedComponent.eq.mpr hr).trans
                ((ConnectedComponent.mem_supp_iff D d₀).mp hd₀)),
              rfl⟩, x_root, rfl, hrx.symm⟩
          · obtain ⟨d, hd, m, hm, hdm⟩ := hD0; exact ⟨d.1, ⟨d, hd, rfl⟩, m, hm, hdm⟩
          · obtain ⟨d, hd, m, hm, hdm⟩ := hD1; exact ⟨d.1, ⟨d, hd, rfl⟩, m, hm, hdm⟩
          · exact ⟨x_other, hother_mem, x_root, rfl, hadj_ro.symm⟩
          · exact adj_other 0
          · exact adj_other 1)
    let compReach (S A : Set V) : Set V :=
      {y : V | ∃ hy : y ∈ S, ∃ d : S, (F.induce S).Reachable ⟨y, hy⟩ d ∧ ∃ m ∈ A, F.Adj d.1 m}
    let T (k : Fin 2) : Set V := M k ∪ compReach S₀ (M k) ∪ compReach S₁ (M k)
    have hdisj_T : Disjoint (T 0) (T 1) := by
      rw [Set.disjoint_left]; intro y hy0 hy1
      have hMS {k i : Fin 2} {x z : V} (h1 : z ∈ M k) (h2 : z ∈ {a | some a ∈ B₂ (.inl i)} \ {x}) :
          False := (hB₂.disjoint (by simp)).notMem_of_mem_left h2.1 h1
      have hS01 {z} (h1 : z ∈ S₀) (h2 : z ∈ S₁) : False :=
        (hB₂.disjoint (by decide : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)).notMem_of_mem_left h1.1 h2.1
      have hM01 {z} (h1 : z ∈ M 0) (h2 : z ∈ M 1) : False :=
        (hB₂.disjoint (by decide : (.inr (1 : Fin 3) : Fin 2 ⊕ Fin 3) ≠ .inr 2)).notMem_of_mem_left
          h1 h2
      rcases hy0 with (h0 | ⟨hy₀, d₀, hr₀, m₀, hm₀, hdm₀⟩) | ⟨hy₀, d₀, hr₀, m₀, hm₀, hdm₀⟩ <;>
        rcases hy1 with (h1 | ⟨hy₁, d₁, hr₁, m₁, hm₁, hdm₁⟩) | ⟨hy₁, d₁, hr₁, m₁, hm₁, hdm₁⟩
      exacts [hM01 h0 h1, hMS h0 hy₁, hMS h0 hy₁, hMS h1 hy₀,
        let D := (F.induce S₀).connectedComponentMk ⟨y, hy₀⟩
        no_dual 0 1 (by decide) u v.1 hu0 hv1 v.2 D
          ⟨d₀, (ConnectedComponent.mem_supp_iff D d₀).mpr (ConnectedComponent.eq.mpr hr₀.symm),
            m₀, hm₀, hdm₀⟩
          ⟨d₁, (ConnectedComponent.mem_supp_iff D d₁).mpr (ConnectedComponent.eq.mpr hr₁.symm),
            m₁, hm₁, hdm₁⟩,
        hS01 hy₀ hy₁, hMS h1 hy₀, hS01 hy₁ hy₀,
        let D := (F.induce S₁).connectedComponentMk ⟨y, hy₀⟩
        no_dual 1 0 (by decide) v.1 u hv1 hu0 v.2.symm D
          ⟨d₀, (ConnectedComponent.mem_supp_iff D d₀).mpr (ConnectedComponent.eq.mpr hr₀.symm),
            m₀, hm₀, hdm₀⟩
          ⟨d₁, (ConnectedComponent.mem_supp_iff D d₁).mpr (ConnectedComponent.eq.mpr hr₁.symm),
            m₁, hm₁, hdm₁⟩]
    have hu_notT (k : Fin 2) : u ∉ T k := by
      rintro ((h | ⟨h, _⟩) | ⟨h, _⟩); exacts [(hB₂.disjoint (by simp)).notMem_of_mem_left hu0 h,
        h.2 rfl, (hB₂.disjoint (by decide : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)).notMem_of_mem_left
          hu0 h.1]
    have hv_notT (k : Fin 2) : v.1 ∉ T k := by
      rintro ((h | ⟨h, _⟩) | ⟨h, _⟩); exacts [(hB₂.disjoint (by simp)).notMem_of_mem_left hv1 h,
        (hB₂.disjoint (by decide : (.inl 0 : Fin 2 ⊕ Fin 3) ≠ .inl 1)).notMem_of_mem_left h.1 hv1,
        h.2 rfl]
    have h_find_nbr (k : Fin 2) : ∃ w : N, w.1 ∈ T k ∧ H_u.Adj v w := by
      let rec reach_Mk {S : Set V} (hsub : compReach S (M k) ⊆ T k) {m} (hm : m ∈ M k) :
          ∀ {a d : S}, (F.induce S).Walk a d → F.Adj d.1 m →
            ∃ haT : a.1 ∈ T k, ∃ hmT : m ∈ T k, (F.induce (T k)).Reachable ⟨a.1, haT⟩ ⟨m, hmT⟩
        | a, _, .nil, hdm => ⟨hsub ⟨a.2, a, .refl _, m, hm, hdm⟩, .inl (.inl hm), Adj.reachable hdm⟩
        | u₁, _, .cons hu₁₂ q', hdm =>
          let ⟨hu₂T, hmT, hr⟩ := reach_Mk hsub hm q' hdm
          let hu₁T := hsub ⟨u₁.2, _, (Adj.reachable hu₁₂).trans ⟨q'⟩, m, hm, hdm⟩
          ⟨hu₁T, hmT,
            (show (F.induce (T k)).Adj ⟨_, hu₁T⟩ ⟨_, hu₂T⟩ from hu₁₂).reachable.trans hr⟩
      have ex_root (i_root : Fin 2) (x_root : V) (hroot : some x_root ∈ B₂ (.inl i_root))
          (hsub : compReach ({a | some a ∈ B₂ (.inl i_root)} \ {x_root}) (M k) ⊆ T k) :
          ∃ z : V, ∃ hzT : z ∈ T k, F.Adj x_root z ∧
            ∃ m ∈ M k, ∃ hmT : m ∈ T k, (F.induce (T k)).Reachable ⟨z, hzT⟩ ⟨m, hmT⟩ := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hB₂.exists_adj
          (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl i_root) (.inr k.succ))
        rcases x with _ | a; · exact absurd hx (hno_none (by simp))
        rcases y with _ | m; · exact absurd hy (hno_none (by simp))
        by_cases har : a = x_root
        · exact ⟨m, .inl (.inl hy), har ▸ hmap a m hxy, m, hy, .inl (.inl hy), .refl _⟩
        · obtain ⟨z, _, _, hxz, hr⟩ := exists_adj_in_component_sdiff
            (hB₂_conn (by simp : (.inl i_root : Fin 2 ⊕ Fin 3) ≠ .inr 0)) hroot hx har
          obtain ⟨hzT, hmT, hrT⟩ := reach_Mk hsub hy hr.some (hmap a m hxy)
          exact ⟨z, hzT, hxz, m, hy, hmT, hrT⟩
      obtain ⟨z, hzT, hzu, mz, hmz, hmzT, hrz⟩ := ex_root 0 u hu0 (fun _ h ↦ .inl (.inr h))
      obtain ⟨y, hyT, hyv, my, hmy, hmyT, hry⟩ := ex_root 1 v.1 hv1 (fun _ h ↦ .inr h)
      let ιM : F.induce (M k) →g F.induce (T k) := ⟨fun z ↦ ⟨z.1, .inl (.inl z.2)⟩, fun h ↦ h⟩
      have hrm : (F.induce (T k)).Reachable ⟨my, hmyT⟩ ⟨mz, hmzT⟩ :=
        ⟨((hB₂_conn (by simp : (.inr k.succ : Fin 2 ⊕ Fin 3) ≠ .inr 0)).preconnected
          ⟨my, hmy⟩ ⟨mz, hmz⟩).some.map ιM⟩
      obtain ⟨q⟩ := (hry.trans hrm).trans hrz.symm
      let rec hw : ∀ {a b : T k}, (F.induce (T k)).Walk a b → b.1 ∈ N →
          (F.Adj v.1 a.1 ∨ ∃ C : (F.induce R).ConnectedComponent,
            a.1 ∈ Subtype.val '' C.supp ∧ v ∈ Att C) → ∃ w : N, w.1 ∈ T k ∧ H_u.Adj v w
        | a, b, q', hb, hinv => by
          by_cases haN : a.1 ∈ N
          · rcases hinv with hadj | ⟨_, ⟨r, _, hr⟩, _⟩
            · exact ⟨⟨a.1, haN⟩, a.2, ⟨fun h ↦ hv_notT k (congrArg Subtype.val h ▸ a.2), .inl hadj⟩⟩
            · exact absurd (.inr (hr ▸ haN)) r.2
          · cases q' with | nil => exact absurd hb haN | @cons _ a₂ _ ha₁₂ p' =>
              have ha₁R : a.1 ∈ R := fun h ↦ h.elim (fun h ↦ hu_notT k (h ▸ a.2)) haN
              let r₁ : R := ⟨a.1, ha₁R⟩; let C₀ := (F.induce R).connectedComponentMk r₁
              have hvAtt : v ∈ Att C₀ := hinv.elim (fun hadj ↦ ⟨r₁, rfl, hadj.symm⟩)
                fun ⟨C', ⟨r', hr'C, hr'⟩, hvC'⟩ ↦ by
                  have hCeq : C' = C₀ := ((ConnectedComponent.mem_supp_iff C' r₁).mp
                    ((show r' = r₁ from Subtype.ext hr') ▸ hr'C)).symm
                  rwa [← hCeq]
              by_cases ha₂N : a₂.1 ∈ N
              · exact ⟨⟨a₂.1, ha₂N⟩, a₂.2, ⟨fun h ↦ hv_notT k (congrArg Subtype.val h ▸ a₂.2),
                  .inr ⟨C₀, hvAtt, ⟨r₁, rfl, ha₁₂⟩⟩⟩⟩
              · let r₂ : R := ⟨a₂.1, fun h ↦ h.elim (fun h ↦ hu_notT k (h ▸ a₂.2)) ha₂N⟩
                exact hw p' hb (.inr ⟨C₀, ⟨r₂, (ConnectedComponent.mem_supp_iff C₀ r₂).mpr
                  (ConnectedComponent.eq.mpr (Adj.reachable (ha₁₂.symm : (F.induce R).Adj r₂ r₁))),
                  rfl⟩, hvAtt⟩)
      exact hw q hzu (.inl hyv)
    obtain ⟨w₀, hw₀T, hw₀H⟩ := h_find_nbr 0; obtain ⟨w₁, hw₁T, hw₁H⟩ := h_find_nbr 1
    obtain rfl := hv_sub hw₀H hw₁H; exact hdisj_T.notMem_of_mem_left hw₀T hw₁T
  · exact not_isMinor_k23_option_unless_inr_sing hF hmap hnone_adj hF'_none hB
      fun j₀ h ↦ hsing ⟨j₀, h⟩

end EdgeSubdivisionHelper

section GenerationAndCoincidence

private def parallel_iso_right {k l : ℕ} (F₁ : BilabelledGraph k l)
    {F₂ F₂' : BilabelledGraph k l} (e : F₂.Iso F₂') : (F₁.parallel F₂).Iso (F₁.parallel F₂') :=
  (parallel_comm_iso F₁ F₂).trans ((parallel_iso_left e F₁).trans (parallel_comm_iso F₂' F₁))

private def induceBilabelled (F : BilabelledGraph 1 1) (S : Set F.Vertex) (u v : S) :
    BilabelledGraph 1 1 :=
  ⟨S, inferInstance, ⟨fun a b ↦ F.graph.adj a.1 b.1, fun h ↦ F.graph.symm h⟩, fun _ ↦ u, fun _ ↦ v⟩

private def iso_parallel_atomicI_series_atomicJ (K : BilabelledGraph 1 1) :
    (BilabelledGraph.mk K.Vertex K.finite K.graph K.inLabel K.inLabel).Iso
      ((atomicI 1 0 1).parallel (K.series (atomicJ 1))) := by
  let I := atomicI 1 0 1; let M := K.series (atomicJ 1)
  have hJ0 : (atomicJ 1).inLabel 0 = (0 : Fin 2) := joinFin_one_inl
  have hJ1 : (atomicJ 1).outLabel 0 = (1 : Fin 2) := joinFin_one_inr
  have hI : I.inLabel 0 = I.outLabel 0 := Quotient.sound (.rel _ _ ⟨rfl, rfl⟩)
  let mkP : I.Vertex ⊕ M.Vertex → (I.parallel M).Vertex := Quotient.mk (parallelSetoid I M)
  let mkS : K.Vertex ⊕ Fin 2 → M.Vertex := Quotient.mk (K.seriesSetoid (atomicJ 1))
  let fwd : K.Vertex → (I.parallel M).Vertex := fun y ↦ mkP (.inr (mkS (.inl y)))
  let invM : M.Vertex → K.Vertex := Quotient.lift
    (fun | .inl y => y | .inr (j : Fin 2) => if j = 0 then K.outLabel 0 else K.inLabel 0)
    (series_lift_eq (F₁ := K) (F₂ := atomicJ 1) _ fun i ↦ by
      obtain rfl := Subsingleton.elim i 0; rw [hJ0]; rfl)
  let inv : (I.parallel M).Vertex → K.Vertex := Quotient.lift
    (fun | .inl _ => K.inLabel 0 | .inr q => invM q)
    (parallel_lift_eq (F₁ := I) (F₂ := M) _ (fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl)
      (fun j ↦ by
        obtain rfl := Subsingleton.elim j 0
        change _ = invM (mkS (.inr _)); rw [hJ1]; rfl))
  have hright (q : (I.parallel M).Vertex) : fwd (inv q) = q := by
    refine Quotient.inductionOn q fun x ↦ ?_; rcases x with x | m
    · obtain ⟨k, rfl⟩ := Quotient.exists_rep x; fin_cases k
      exacts [(pSoundIn I M 0).symm,
        (pSoundIn I M 0).symm.trans (congrArg (fun z ↦ mkP (.inl z)) hI)]
    · have hM : ∀ y : K.Vertex ⊕ Fin 2, fwd (inv (mkP (.inr (mkS y)))) = mkP (.inr (mkS y)) := by
        rintro (_ | j); · rfl
        fin_cases j
        · exact congrArg (fun z ↦ mkP (.inr z)) ((sSound K (atomicJ 1) 0).trans
            (congrArg (fun z ↦ mkS (.inr z)) hJ0))
        · exact (pSoundIn I M 0).symm.trans ((congrArg (fun z ↦ mkP (.inl z)) hI).trans
            ((pSoundOut I M 0).trans (congrArg (fun z ↦ mkP (.inr z))
              (congrArg (fun z ↦ mkS (.inr z)) hJ1))))
      exact Quotient.inductionOn m hM
  refine ⟨⟨fwd, inv, fun _ ↦ rfl, hright⟩, @fun a b ↦ ⟨fun h ↦ ?_, fun h ↦
    ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, .inl ⟨a, b, rfl, rfl, h⟩⟩⟩⟩⟩,
    fun i ↦ by obtain rfl := Subsingleton.elim i 0; exact (pSoundIn I M 0).symm, fun j ↦ by
      obtain rfl := Subsingleton.elim j 0
      exact (pSoundIn I M 0).symm.trans (congrArg (fun z ↦ mkP (.inl z)) hI)⟩
  rcases h with ⟨_, _, hp, hq, ⟨_, _, rfl, rfl, h'⟩ | ⟨_, _, rfl, rfl, h'⟩⟩; · cases h'
  rcases h' with ⟨_, _, hp', hq', ⟨u, v, rfl, rfl, huv⟩ | ⟨_, _, rfl, rfl, h''⟩⟩
  · obtain rfl : u = a := (congrArg invM hp').trans (congrArg inv hp)
    obtain rfl : v = b := (congrArg invM hq').trans (congrArg inv hq)
    exact huv
  · cases h''

/-- Every `(1, 1)`-bilabelled graph on at most `2` vertices belongs to $\mathcal{L}_1$. -/
lemma inLasserre_one_of_card_le_two {F : BilabelledGraph 1 1} (hcard : Nat.card F.Vertex ≤ 2) :
    InLasserre 1 F := by
  classical
  by_cases hA : IsAtomic F; · exact .atomic hA
  simp only [isAtomic_iff, Set.mem_union, Set.mem_range, not_forall, not_or, not_exists] at hA
  obtain ⟨x, hx_in, hx_out⟩ := hA
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex; rw [Nat.card_eq_fintype_card] at hcard
  have card3 {a b c : F.Vertex} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : False := by
    have := Finset.card_le_univ ({a, b, c} : Finset F.Vertex)
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3] at this; omega
  have heq : F.inLabel 0 = F.outLabel 0 :=
    by_contra fun hne ↦ card3 (Ne.symm (hx_in 0)) (Ne.symm (hx_out 0)) hne
  let K : BilabelledGraph 1 1 := ⟨F.Vertex, F.finite, F.graph, F.inLabel, fun _ ↦ x⟩
  have hK : IsAtomic K := fun y ↦ by_contra fun hy ↦ by
    simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hy
    exact card3 (Ne.symm (hy.1 0)) (Ne.symm (hy.2 0)) (hx_in 0)
  have eF : (BilabelledGraph.mk K.Vertex K.finite K.graph K.inLabel K.inLabel).Iso F :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun j ↦ Subsingleton.elim j 0 ▸ heq⟩
  exact .iso ((iso_parallel_atomicI_series_atomicJ K).symm.trans eF)
    (.parallelAtomic (isAtomic_atomicI 1 0 1) (.series (.atomic hK) (.atomic (isAtomic_atomicJ 1))))

private noncomputable def iso_parallel_atomicA_deleteEdge {F : BilabelledGraph 1 1}
    (hadj : F.toSimpleGraph.Adj (F.inLabel 0) (F.outLabel 0)) :
    F.Iso ((atomicA 1 0 1).parallel (F.deleteEdge (F.inLabel 0) (F.outLabel 0))) := by
  let A := atomicA 1 0 1; let K := F.deleteEdge (F.inLabel 0) (F.outLabel 0)
  let eqv := parallel_atomicA_equiv A K (isAtomic_atomicA 1 0 1) atomicA_in_ne_out
  obtain ⟨hin, hout⟩ := parallel_atomicA_labels A K (isAtomic_atomicA 1 0 1) atomicA_in_ne_out
  refine ⟨eqv.symm, @fun a b ↦ ?_,
    fun i ↦ by obtain rfl := Subsingleton.elim i 0; exact (Equiv.symm_apply_eq eqv).mpr hin.symm,
    fun j ↦ by obtain rfl := Subsingleton.elim j 0; exact (Equiv.symm_apply_eq eqv).mpr hout.symm⟩
  by_cases hab : a = b
  · subst hab
    refine ⟨fun ⟨_, _, hp, hq', hbr⟩ ↦ ?_, fun h ↦ ⟨.inr a, .inr a, rfl, rfl,
      .inr ⟨a, a, rfl, rfl, h, fun hs ↦ hadj.ne <| (Sym2.eq_iff.mp hs).elim
        (fun ⟨h1, h2⟩ ↦ h1.symm.trans h2) (fun ⟨h1, h2⟩ ↦ h2.symm.trans h1)⟩⟩⟩
    rcases hbr with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [absurd (hin.symm.trans ((congrArg eqv (hp.trans hq'.symm)).trans hout)) hadj.ne,
        absurd (hin.symm.trans ((congrArg eqv (hq'.trans hp.symm)).trans hout)) hadj.ne]
    · have hu : u = a :=
        (eqv.apply_symm_apply u).symm.trans ((congrArg eqv hp).trans (eqv.apply_symm_apply a))
      have hv : v = a :=
        (eqv.apply_symm_apply v).symm.trans ((congrArg eqv hq').trans (eqv.apply_symm_apply a))
      exact (congrArg₂ F.graph.adj hu hv).mp huv.1
  · change (A.parallel K).graph.adj (eqv.symm a) (eqv.symm b) ↔ F.graph.adj a b
    rw [show (A.parallel K).graph.adj (eqv.symm a) (eqv.symm b) ↔
      (A.parallel K).toSimpleGraph.Adj (eqv.symm a) (eqv.symm b) from
        ⟨fun h ↦ ⟨eqv.symm.injective.ne hab, h⟩, (·.2)⟩]
    refine (parallel_atomicA_toSimpleGraph_adj_iff A K (isAtomic_atomicA 1 0 1)
      atomicA_in_ne_out a b).trans ?_; dsimp only [K]
    change (F.graph.deleteEdge (F.inLabel 0) (F.outLabel 0)).toSimpleGraph.Adj a b ∨
      (a ≠ b ∧ A.graph.adj (A.inLabel 0) (A.outLabel 0) ∧
        ((a = F.inLabel 0 ∧ b = F.outLabel 0) ∨ (a = F.outLabel 0 ∧ b = F.inLabel 0))) ↔ _
    rw [LoopGraph.toSimpleGraph_deleteEdge F.graph (F.inLabel 0) (F.outLabel 0) a b,
      ← show F.toSimpleGraph.Adj a b ↔ F.graph.adj a b from ⟨(·.2), fun h ↦ ⟨hab, h⟩⟩]
    refine ⟨by rintro (h | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩); exacts [h.1, hadj, hadj.symm], ?_⟩
    intro hab'; by_cases hs : s(a, b) = s(F.inLabel 0, F.outLabel 0)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr ⟨hab'.ne, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩,
        .inr ⟨hab'.ne, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩]
    · exact .inl ⟨hab', hs⟩

private lemma inOP_induce_eq_labels {F : BilabelledGraph 1 1} (hOP : InOP F)
    (S : Set F.Vertex) (x₀ : F.Vertex) (hx₀ : x₀ ∈ S) :
    InOP (induceBilabelled F S ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩) :=
  inOP_of_inLabel_eq_outLabel rfl (hOP.toSimpleGraph_isOuterplanar.of_isMinor
    (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective
      fun _ _ h ↦ ⟨Subtype.val_injective.ne h.1, h.2⟩))

private lemma inOP_induce_via_path {F : BilabelledGraph 1 1} (hOP : InOP F)
    {S : Set F.Vertex} (hu : F.inLabel 0 ∈ S) {x₀ : F.Vertex} (hx₀ : x₀ ∈ S)
    {a : F.Vertex} (hax : F.toSimpleGraph.Adj x₀ a)
    {T : Set F.Vertex} (hTS : Disjoint T S) (hvT : F.outLabel 0 ∈ T) (haT : a ∈ T)
    (hconn : (F.toSimpleGraph.induce T).Connected) :
    InOP (induceBilabelled F S ⟨F.inLabel 0, hu⟩ ⟨x₀, hx₀⟩) := by
  classical
  let K := induceBilabelled F S ⟨F.inLabel 0, hu⟩ ⟨x₀, hx₀⟩
  let B : Option K.Vertex → Set (Option F.Vertex)
    | none => insert none (some '' T) | some z => {some z.1}
  refine hOP.of_isMinor ⟨B, (isMinorModel_iff _ _ _).mpr ⟨
    fun | none => ⟨none, .inl rfl⟩ | some z => ⟨some z.1, rfl⟩,
    fun | some z => connected_induce_singleton _ _ | none => ?_, ?_, ?_⟩⟩
  · refine connected_induce_of_reachable ⟨none, .inl rfl⟩ fun ⟨z, hb⟩ ↦ ?_
    rcases z with _ | b; · exact .refl _
    rcases hb with h | ⟨b', hbT, hbe⟩; · cases h
    obtain rfl := Option.some.inj hbe
    let ιT : F.toSimpleGraph.induce T →g (expansion F).induce (insert none (some '' T)) :=
      ⟨fun y ↦ ⟨some y.1, .inr ⟨y.1, y.2, rfl⟩⟩, fun h ↦ h⟩
    exact (Adj.reachable (G := (expansion F).induce (insert none (some '' T)))
      (u := ⟨none, .inl rfl⟩) (v := ⟨some (F.outLabel 0), .inr ⟨_, hvT, rfl⟩⟩) (.inr rfl)).trans
      ⟨(hconn.preconnected ⟨F.outLabel 0, hvT⟩ ⟨b', hbT⟩).some.map ιT⟩
  · rintro (_ | z₁) (_ | z₂) hne <;> rw [Set.disjoint_left] <;> intro z hz₁ hz₂
    · exact hne rfl
    · rw [Set.mem_singleton_iff] at hz₂; subst hz₂; rcases hz₁ with h | ⟨_, hyT, hy⟩; · cases h
      exact hTS.notMem_of_mem_left (Option.some.inj hy ▸ hyT) z₂.2
    · rw [Set.mem_singleton_iff] at hz₁; subst hz₁; rcases hz₂ with h | ⟨_, hyT, hy⟩; · cases h
      exact hTS.notMem_of_mem_left (Option.some.inj hy ▸ hyT) z₁.2
    · rw [Set.mem_singleton_iff] at hz₁ hz₂
      exact hne (congrArg some (Subtype.ext (Option.some.inj (hz₁.symm.trans hz₂))))
  · rintro (_ | z₁) (_ | z₂) hadj
    · simp at hadj
    · exact hadj.elim (fun hz ↦ ⟨none, .inl rfl, some z₂.1, rfl, .inl (congrArg Subtype.val hz)⟩)
        (fun hz ↦ ⟨some a, .inr ⟨a, haT, rfl⟩, some z₂.1, rfl,
          (congrArg Subtype.val hz).symm ▸ hax.symm⟩)
    · exact hadj.elim (fun hz ↦ ⟨some z₁.1, rfl, none, .inl rfl, .inl (congrArg Subtype.val hz)⟩)
        (fun hz ↦ ⟨some z₁.1, rfl, some a, .inr ⟨a, haT, rfl⟩,
          (congrArg Subtype.val hz).symm ▸ hax⟩)
    · exact ⟨some z₁.1, rfl, some z₂.1, rfl,
        ⟨fun h ↦ hadj.ne (congrArg some (Subtype.ext h)), hadj.2⟩⟩

private lemma exists_interior_walk_of_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) {W : Set V} (huW : u ∈ W) (hvW : v ∈ W)
    (hr : (G.induce W).Reachable ⟨u, huW⟩ ⟨v, hvW⟩) :
    ∃ (a b : ({u, v}ᶜ : Set V)) (q : (G.induce ({u, v}ᶜ : Set V)).Walk a b),
      G.Adj u a.1 ∧ G.Adj v b.1 ∧ ∀ z ∈ q.support, z.1 ∈ W := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with | nil => exact absurd rfl hne | @cons _ x _ hux p' =>
    have hxUV : x.1 ∉ ({u, v} : Set V) :=
      fun h ↦ h.elim (G.ne_of_adj hux).symm fun h ↦ hnadj (h ▸ hux)
    let rec go : ∀ {c : W} (r : (G.induce W).Walk c ⟨v, hvW⟩) (hc : c.1 ∉ ({u, v} : Set V)),
        ⟨u, huW⟩ ∉ r.support → ∃ (b : ({u, v}ᶜ : Set V))
          (q : (G.induce ({u, v}ᶜ : Set V)).Walk ⟨c.1, hc⟩ b),
            G.Adj v b.1 ∧ ∀ z ∈ q.support, z.1 ∈ W
      | _, .nil, hc, _ => absurd (.inr rfl) hc
      | c, .cons (v := y) hcy r', hc, hun => by
        have hun' : ⟨u, huW⟩ ∉ r'.support := fun h ↦ hun (List.mem_cons_of_mem _ h)
        have hyu : y.1 ≠ u := fun h ↦ hun' ((Subtype.ext h : y = ⟨u, huW⟩) ▸ r'.start_mem_support)
        by_cases hyv : y.1 = v
        · exact ⟨⟨c.1, hc⟩, .nil, hyv ▸ hcy.symm, fun z hz ↦ (List.mem_singleton.mp hz) ▸ c.2⟩
        · have hyUV : y.1 ∉ ({u, v} : Set V) := fun h ↦ h.elim hyu hyv
          obtain ⟨b, q, hb, hqW⟩ := go r' hyUV hun'
          exact ⟨b, Walk.cons (G := G.induce ({u, v}ᶜ : Set V)) (v := ⟨y.1, hyUV⟩) hcy q, hb,
            fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ c.2) (hqW z)⟩
    obtain ⟨b, q, hb, hqW⟩ := go p' hxUV (List.nodup_cons.mp hp.support_nodup).1
    exact ⟨⟨x.1, hxUV⟩, b, q, hux, hb, hqW⟩

private lemma exists_adj_x0_of_not_reachable {V : Type*} {G : SimpleGraph V} {x₀ u v : V}
    (hv : v ≠ x₀) (hu : u ≠ x₀) (hr : G.Reachable v u)
    (hnr : ¬ (G.induce {x₀}ᶜ).Reachable ⟨v, hv⟩ ⟨u, hu⟩) :
    ∃ a : ({x₀}ᶜ : Set V), (G.induce {x₀}ᶜ).Reachable ⟨v, hv⟩ a ∧ G.Adj x₀ a.1 := by
  classical
  let rec go : ∀ {a₀ : V} (q : G.Walk a₀ u) (ha : a₀ ≠ x₀),
      (G.induce {x₀}ᶜ).Reachable ⟨v, hv⟩ ⟨a₀, ha⟩ →
      ∃ a : ({x₀}ᶜ : Set V), (G.induce {x₀}ᶜ).Reachable ⟨v, hv⟩ a ∧ G.Adj x₀ a.1
    | _, .nil, ha, hva => absurd hva hnr
    | a₀, .cons (v := b) hab r', ha, hva =>
      if hb : b = x₀ then ⟨⟨a₀, ha⟩, hva, hb ▸ hab.symm⟩
      else go r' hb (hva.trans (Adj.reachable (hab : (G.induce {x₀}ᶜ).Adj ⟨a₀, ha⟩ ⟨b, hb⟩)))
  exact go hr.some hv (.refl _)

private noncomputable def seriesSplitIso {F : BilabelledGraph 1 1} (VK VL : Set F.Vertex)
    (x₀ : F.Vertex) (hxK : x₀ ∈ VK) (hxL : x₀ ∈ VL) (hu : F.inLabel 0 ∈ VK)
    (hv : F.outLabel 0 ∈ VL) (hVL : ∀ y, y ∉ VK → y ∈ VL)
    (hcap : ∀ y ∈ VK, y ∈ VL → y = x₀)
    (hno : ∀ p q : F.Vertex, F.graph.adj p q → (p ∈ VK ∧ q ∈ VK) ∨ (p ∈ VL ∧ q ∈ VL)) :
    F.Iso ((induceBilabelled F VK ⟨F.inLabel 0, hu⟩ ⟨x₀, hxK⟩).series
      (induceBilabelled F VL ⟨x₀, hxL⟩ ⟨F.outLabel 0, hv⟩)) := by
  classical
  let K := induceBilabelled F VK ⟨F.inLabel 0, hu⟩ ⟨x₀, hxK⟩
  let L := induceBilabelled F VL ⟨x₀, hxL⟩ ⟨F.outLabel 0, hv⟩
  let inv : (K.series L).Vertex → F.Vertex := Quotient.lift (fun | .inl p => p.1 | .inr q => q.1)
    (series_lift_eq _ fun i : Fin 1 ↦ Subsingleton.elim i 0 ▸ rfl)
  let fwd : F.Vertex → (K.series L).Vertex := fun y ↦
    if hy : y ∈ VK then Quotient.mk _ (.inl ⟨y, hy⟩) else Quotient.mk _ (.inr ⟨y, hVL y hy⟩)
  have hmk_inl {p : F.Vertex} (hp : p ∈ VK) (hp_eq : p = x₀) :
      Quotient.mk (K.seriesSetoid L) (.inl ⟨p, hp⟩) =
        Quotient.mk (K.seriesSetoid L) (.inr ⟨x₀, hxL⟩) :=
    (congrArg (fun z : K.Vertex ↦ Quotient.mk (K.seriesSetoid L) (.inl z))
      (Subtype.ext hp_eq)).trans (sSound K L 0)
  have hmk_eq {p : F.Vertex} (hpK : p ∈ VK) (hpL : p ∈ VL) :
      Quotient.mk (K.seriesSetoid L) (.inl ⟨p, hpK⟩) =
        Quotient.mk (K.seriesSetoid L) (.inr ⟨p, hpL⟩) :=
    (hmk_inl hpK (hcap p hpK hpL)).trans (congrArg
      (fun z : L.Vertex ↦ Quotient.mk (K.seriesSetoid L) (.inr z))
      (Subtype.ext (hcap p hpK hpL).symm))
  have hleft : ∀ q : (K.series L).Vertex, fwd (inv q) = q := fun q ↦ Quotient.inductionOn q fun
    | .inl ⟨p, hp⟩ => by simp only [inv, Quotient.lift_mk, fwd, hp, ↓reduceDIte]; rfl
    | .inr ⟨q, hq⟩ => by
      by_cases hqV : q ∈ VK <;> simp only [inv, Quotient.lift_mk, fwd, hqV, ↓reduceDIte]
      exacts [hmk_eq hqV hq, rfl]
  have hright : ∀ y : F.Vertex, inv (fwd y) = y := fun y ↦ by
    by_cases hy : y ∈ VK <;> simp only [fwd, hy, ↓reduceDIte, inv, Quotient.lift_mk]
  have hinv_adj {q₁ q₂ : (K.series L).Vertex} (hq : (K.series L).graph.adj q₁ q₂) :
      F.graph.adj (inv q₁) (inv q₂) := by
    rcases hq with ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩⟩ <;> exact h
  refine ⟨⟨fwd, inv, hright, hleft⟩, @fun p q ↦ ⟨fun h ↦ hright p ▸ hright q ▸ hinv_adj h, ?_⟩,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · intro hpq; change (K.series L).graph.adj (fwd p) (fwd q); dsimp only [fwd]
    by_cases hp : p ∈ VK <;> by_cases hq : q ∈ VK <;> simp only [hp, hq, ↓reduceDIte]
    · exact ⟨_, _, rfl, rfl, .inl ⟨⟨p, hp⟩, ⟨q, hq⟩, rfl, rfl, hpq⟩⟩
    · rcases hno p q hpq with ⟨_, hq'⟩ | ⟨hpL, _⟩; · exact absurd hq' hq
      exact ⟨_, _, (hmk_inl hp (hcap p hp hpL)).symm, rfl,
        .inr ⟨⟨x₀, hxL⟩, ⟨q, hVL q hq⟩, rfl, rfl, hcap p hp hpL ▸ hpq⟩⟩
    · rcases hno p q hpq with ⟨hp', _⟩ | ⟨_, hqL⟩; · exact absurd hp' hp
      exact ⟨_, _, rfl, (hmk_inl hq (hcap q hq hqL)).symm,
        .inr ⟨⟨p, hVL p hp⟩, ⟨x₀, hxL⟩, rfl, rfl, hcap q hq hqL ▸ hpq⟩⟩
    · exact ⟨_, _, rfl, rfl, .inr ⟨⟨p, hVL p hp⟩, ⟨q, hVL q hq⟩, rfl, rfl, hpq⟩⟩
  · obtain rfl := Subsingleton.elim i 0
    change fwd (F.inLabel 0) = Quotient.mk (K.seriesSetoid L) (.inl ⟨F.inLabel 0, hu⟩)
    simp only [fwd, hu, ↓reduceDIte]; rfl
  · obtain rfl := Subsingleton.elim j 0
    change fwd (F.outLabel 0) = Quotient.mk (K.seriesSetoid L) (.inr ⟨F.outLabel 0, hv⟩)
    by_cases hvK : F.outLabel 0 ∈ VK <;> simp only [fwd, hvK, ↓reduceDIte]
    exacts [hmk_eq hvK hv, rfl]

private lemma card_subtype_ge_two {V : Type*} [Finite V] {S : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ Nat.card S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact (Finset.card_pair (fun e ↦ hab (congrArg Subtype.val e) : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩))
    |>.symm.trans_le (Finset.card_le_univ _)

private lemma card_subtype_lt {V : Type*} [Finite V] {S : Set V} {b : V} (hb : b ∉ S) :
    Nat.card S < Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (b := b) Subtype.val Subtype.val_injective
    fun ⟨x, h⟩ ↦ hb (h ▸ x.2)

private lemma disjoint_comp_split_iso {F : BilabelledGraph 1 1} (hOP : InOP F)
    (hnreach : ¬ F.toSimpleGraph.Reachable (F.inLabel 0) (F.outLabel 0))
    (hz : ∃ z : F.Vertex, z ≠ F.inLabel 0 ∧ ¬ F.toSimpleGraph.Reachable (F.outLabel 0) z) :
    ∃ K L : BilabelledGraph 1 1, InOP K ∧ InOP L ∧
      2 ≤ Nat.card K.Vertex ∧ Nat.card K.Vertex < Nat.card F.Vertex ∧
      2 ≤ Nat.card L.Vertex ∧ Nat.card L.Vertex < Nat.card F.Vertex ∧
      Nonempty (F.Iso (K.series L)) := by
  classical
  let G := F.toSimpleGraph; let u := F.inLabel 0; let v := F.outLabel 0
  obtain ⟨z₀, hzu, hzR⟩ := hz; let Cv : Set F.Vertex := {y | G.Reachable v y}
  have hv_Cv : v ∈ Cv := .refl _; have hu_Cv : u ∉ Cv := fun h ↦ hnreach h.symm
  have hne : u ≠ v := fun h ↦ hu_Cv (h ▸ hv_Cv)
  let VK := Cvᶜ; let VL := insert u Cv
  let K := induceBilabelled F VK ⟨u, hu_Cv⟩ ⟨u, hu_Cv⟩
  let L := induceBilabelled F VL ⟨u, .inl rfl⟩ ⟨v, .inr hv_Cv⟩
  have hL_OP : InOP L := by
    refine hOP.of_isMinor (SimpleGraph.IsMinor.of_injective_of_adj (f := Option.map Subtype.val)
      (fun a b h ↦ match a, b with
        | none, none => rfl | none, some _ => by cases h | some _, none => by cases h
        | some _, some _ => congrArg some (Subtype.ext (Option.some.inj h)))
      fun a b h ↦ ?_)
    rcases a with _ | a <;> rcases b with _ | b
    · exact h
    · exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · exact ⟨Subtype.val_injective.ne h.1, h.2⟩
  refine ⟨K, L, inOP_induce_eq_labels hOP VK u hu_Cv, hL_OP,
    card_subtype_ge_two (S := VK) hzR hu_Cv hzu, card_subtype_lt (S := VK) (not_not.mpr hv_Cv),
    card_subtype_ge_two (S := VL) (.inl rfl) (.inr hv_Cv) hne,
    card_subtype_lt (S := VL) fun h ↦ h.elim hzu hzR,
    ⟨seriesSplitIso VK VL u hu_Cv (.inl rfl) hu_Cv (.inr hv_Cv)
      (fun _ h ↦ .inr (not_not.mp h)) (fun _ hp1 hp2 ↦ hp2.elim id fun h ↦ absurd h hp1)
      fun p q hpq ↦ by
        by_cases hpq_eq : p = q
        · subst hpq_eq; by_cases hp : p ∈ Cv
          · exact .inr ⟨.inr hp, .inr hp⟩
          · exact .inl ⟨hp, hp⟩
        · have hG : G.Adj p q := ⟨hpq_eq, hpq⟩
          by_cases hp : p ∈ Cv
          · exact .inr ⟨.inr hp, .inr (hp.trans (Adj.reachable hG))⟩
          · exact .inl ⟨hp, fun hq ↦ hp (hq.trans (Adj.reachable hG.symm))⟩⟩⟩

/-- Lemma `lem:generation`: inductive decomposition of bilabelled graphs in $\mathcal{OP}$
on at least `3` vertices. -/
lemma op_generation {F : BilabelledGraph 1 1} (hOP : InOP F)
    (hcard : 3 ≤ Nat.card F.Vertex) :
    (F.inLabel 0 = F.outLabel 0 → ∃ K : BilabelledGraph 1 1, InOP K ∧
      Nat.card K.Vertex ≤ Nat.card F.Vertex ∧ K.inLabel 0 ≠ K.outLabel 0 ∧
      (Nonempty (F.Iso ((atomicI 1 0 1).parallel (K.series (atomicJ 1)))) ∨
       Nonempty (F.Iso ((atomicI 1 0 1).parallel (((atomicA 1 0 1).parallel K).series
         (atomicJ 1)))))) ∧
    (F.toSimpleGraph.Adj (F.inLabel 0) (F.outLabel 0) → ∃ K : BilabelledGraph 1 1,
      InOP K ∧ Nat.card K.Vertex ≤ Nat.card F.Vertex ∧
      K.inLabel 0 ≠ K.outLabel 0 ∧ ¬ K.toSimpleGraph.Adj (K.inLabel 0) (K.outLabel 0) ∧
      Nonempty (F.Iso ((atomicA 1 0 1).parallel K))) ∧
    (F.inLabel 0 ≠ F.outLabel 0 → ¬ F.toSimpleGraph.Adj (F.inLabel 0) (F.outLabel 0) →
      ∃ K L : BilabelledGraph 1 1, InOP K ∧ InOP L ∧
        2 ≤ Nat.card K.Vertex ∧ Nat.card K.Vertex < Nat.card F.Vertex ∧
        2 ≤ Nat.card L.Vertex ∧ Nat.card L.Vertex < Nat.card F.Vertex ∧
        Nonempty (F.Iso (K.series L))) := by
  classical
  let G := F.toSimpleGraph; let u := F.inLabel 0; let v := F.outLabel 0
  have hG_op : IsOuterplanar G := hOP.toSimpleGraph_isOuterplanar
  refine ⟨fun huv ↦ ?_, fun hadj ↦ ?_, fun hne hnadj ↦ ?_⟩
  · by_cases hnu : ∃ w, G.Adj u w
    · obtain ⟨x, hux, hsub⟩ := exists_subdivideEdge_isOuterplanar hG_op u hnu
      let F₁ : BilabelledGraph 1 1 := ⟨F.Vertex, F.finite, F.graph, F.inLabel, fun _ ↦ x⟩
      let K := F₁.deleteEdge u x
      have hK_OP : InOP K := (Iso.isOuterplanar_iff (((⟨Equiv.refl _, @fun
        | none, none => Iff.rfl | none, some _ => Iff.rfl | some _, none => Iff.rfl
        | some a, some b => (LoopGraph.toSimpleGraph_deleteEdge F.graph u x a b).symm⟩ :
        expansion K ≃g subdivideEdgeOpt G u x).trans (subdivideEdgeOptIso G u x)))).mpr hsub
      have eF : F.Iso (BilabelledGraph.mk F₁.Vertex F₁.finite F₁.graph F₁.inLabel F₁.inLabel) :=
        ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun j ↦ Subsingleton.elim j 0 ▸ huv.symm⟩
      exact ⟨K, hK_OP, le_rfl, hux.ne,
        .inr ⟨eF.trans ((iso_parallel_atomicI_series_atomicJ F₁).trans
          (parallel_iso_right (atomicI 1 0 1)
            (series_iso_left (iso_parallel_atomicA_deleteEdge (F := F₁) hux) _)))⟩⟩
    · have : Nontrivial F.Vertex := by
        let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
        rw [Nat.card_eq_fintype_card] at hcard
        exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hxu⟩ := exists_ne u
      let K : BilabelledGraph 1 1 := ⟨F.Vertex, F.finite, F.graph, F.inLabel, fun _ ↦ x⟩
      have hK_OP : InOP K := by
        let U' := {a : F.Vertex // a ≠ u}
        let E₂ : SimpleGraph (Option U') :=
          { Adj := fun | some a, some b => G.Adj a.1 b.1 | none, some a => a.1 = x
                       | some a, none => a.1 = x | none, none => False
            symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
            loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact G.loopless.irrefl a.1 h⟩ }
        have hE₂ : IsOuterplanar E₂ := isOuterplanar_option_of_subsingleton_neighbors
          (fun _ _ ↦ Iff.rfl)
          (fun _ ha _ hb ↦ Subtype.ext (by dsimp only [E₂] at ha hb; exact ha.trans hb.symm))
          (hG_op.of_isMinor (isMinor_induce G {u}ᶜ))
        let E₁ : SimpleGraph (Option (Option U')) :=
          { Adj := fun | some a, some b => E₂.Adj a b | none, some a => a = none
                       | some a, none => a = none | none, none => False
            symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
            loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact E₂.loopless.irrefl a h⟩ }
        have hE₁ : IsOuterplanar E₁ := isOuterplanar_option_of_subsingleton_neighbors
          (fun _ _ ↦ Iff.rfl)
          (fun _ ha _ hb ↦ by dsimp only [E₁] at ha hb; exact ha.trans hb.symm) hE₂
        let e : Option (Option U') ≃ Option K.Vertex :=
          ⟨fun | none => some u | some none => none | some (some a) => some a.1,
           fun | none => some none | some a => if h : a = u then none else some (some ⟨a, h⟩),
           fun | none => by simp | some none => rfl | some (some ⟨_, h⟩) => by simp [h],
           fun | none => rfl | some a => by by_cases h : a = u <;> simp [h]⟩
        refine (Iso.isOuterplanar_iff ⟨e, @fun p q ↦ ?_⟩).mp hE₁
        rcases p with _ | (_ | a) <;> rcases q with _ | (_ | b)
        · exact iff_of_false (G.loopless.irrefl u) id
        · exact iff_of_true (.inl rfl) rfl
        · exact ⟨fun h ↦ absurd ⟨b.1, h⟩ hnu, fun h ↦ absurd h (Option.some_ne_none _)⟩
        · exact iff_of_true (.inl rfl) rfl
        · exact Iff.rfl
        · exact ⟨(·.resolve_left b.2), .inr⟩
        · exact ⟨fun h ↦ absurd ⟨a.1, h.symm⟩ hnu, fun h ↦ absurd h (Option.some_ne_none _)⟩
        · exact ⟨(·.resolve_left a.2), .inr⟩
        · exact Iff.rfl
      have eF : F.Iso (BilabelledGraph.mk K.Vertex K.finite K.graph K.inLabel K.inLabel) :=
        ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun j ↦ Subsingleton.elim j 0 ▸ huv.symm⟩
      exact ⟨K, hK_OP, le_rfl, hxu.symm,
        .inl ⟨eF.trans (iso_parallel_atomicI_series_atomicJ K)⟩⟩
  · refine ⟨F.deleteEdge u v, hOP.of_isMinor (SimpleGraph.IsMinor.of_le fun a b h ↦ match a, b with
        | none, none => h | none, some _ => h | some _, none => h
        | some _, some _ => (LoopGraph.toSimpleGraph_deleteEdge F.graph u v _ _ |>.mp h).1),
      le_rfl, hadj.ne,
      by change ¬ (F.graph.deleteEdge u v).toSimpleGraph.Adj u v
         rw [LoopGraph.toSimpleGraph_deleteEdge]; simp,
      ⟨iso_parallel_atomicA_deleteEdge hadj⟩⟩
  · by_cases hreach : G.Reachable u v
    · let G' := G.induce ({u, v}ᶜ : Set F.Vertex)
      rcases exists_disjoint_paths_or_separator_lt G' {x | G.Adj u x.1} {x | G.Adj v x.1} 2 with
        ⟨a, b, P, ha, hb, _, _, hdisj⟩ | ⟨S, hScard, hSsep⟩
      · let M (k : Fin 2) : Set (Option F.Vertex) := {z | ∃ w ∈ (P k).support, z = some w.1}
        have hM_conn (k : Fin 2) : ((expansion F).induce (M k)).Connected :=
          let f : G'.induce {w | w ∈ (P k).support} →g (expansion F).induce (M k) :=
            ⟨fun w ↦ ⟨some w.1.1, w.1, w.2, rfl⟩, fun h ↦ h⟩
          ((P k).connected_induce_support).map f fun ⟨_, w, hw, hzw⟩ ↦
            ⟨⟨w, hw⟩, Subtype.ext hzw.symm⟩
        have hP_ne (k : Fin 2) {x} (hx : x ∈ M k) : x ≠ some u ∧ x ≠ some v ∧ x ≠ none := by
          rcases hx with ⟨w, _, rfl⟩
          exact ⟨fun h ↦ w.2 (.inl (Option.some.inj h)),
            fun h ↦ w.2 (.inr (Option.some.inj h)), by simp⟩
        have h01_disj {x} (h1 : x ∈ M 0) (h2 : x ∈ M 1) : False := by
          rcases h1 with ⟨w₁, hw₁, rfl⟩; rcases h2 with ⟨w₂, hw₂, h2⟩
          exact hdisj (by decide : (0 : Fin 2) ≠ 1) hw₁
            ((Subtype.ext (Option.some.inj h2) : w₁ = w₂) ▸ hw₂)
        let I : Fin 2 → Set (Option F.Vertex) | 0 => {some u} | 1 => {some v}
        let J : Fin 3 → Set (Option F.Vertex) | 0 => {none} | 1 => M 0 | 2 => M 1
        exfalso; exact hOP.2 (isMinor_k23_of_parts (G := expansion F) I J
          (fun i ↦ by fin_cases i <;> dsimp only [I] <;> exact connected_induce_singleton _ _)
          (fun j ↦ by fin_cases j <;> dsimp only [J]
                      exacts [connected_induce_singleton _ _, hM_conn 0, hM_conn 1])
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Option.some.inj (h1.symm.trans h2)))
          (fun i j ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
            fin_cases i <;> fin_cases j <;> dsimp only [I, J] at hz₁ hz₂
            · cases hz₁.symm.trans hz₂
            · exact (hP_ne 0 hz₂).1 hz₁
            · exact (hP_ne 1 hz₂).1 hz₁
            · cases hz₁.symm.trans hz₂
            · exact (hP_ne 0 hz₂).2.1 hz₁
            · exact (hP_ne 1 hz₂).2.1 hz₁)
          (fun j₁ j₂ hj ↦ Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
            fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [J] at hz₁ hz₂
            exacts [hj rfl, (hP_ne 0 hz₂).2.2 hz₁, (hP_ne 1 hz₂).2.2 hz₁, (hP_ne 0 hz₁).2.2 hz₂,
              hj rfl, h01_disj hz₁ hz₂, (hP_ne 1 hz₁).2.2 hz₂, h01_disj hz₂ hz₁, hj rfl])
          (fun i j ↦ by
            fin_cases i <;> fin_cases j <;> dsimp only [I, J]
            exacts [⟨some u, rfl, none, rfl, .inl rfl⟩,
              ⟨some u, rfl, some (a 0).1, ⟨a 0, (P 0).start_mem_support, rfl⟩, ha 0⟩,
              ⟨some u, rfl, some (a 1).1, ⟨a 1, (P 1).start_mem_support, rfl⟩, ha 1⟩,
              ⟨some v, rfl, none, rfl, .inr rfl⟩,
              ⟨some v, rfl, some (b 0).1, ⟨b 0, (P 0).end_mem_support, rfl⟩, hb 0⟩,
              ⟨some v, rfl, some (b 1).1, ⟨b 1, (P 1).end_mem_support, rfl⟩, hb 1⟩]))
      · obtain ⟨x, hxS⟩ : ∃ x, x ∈ S := by
          let ι : G →g G.induce Set.univ := ⟨fun z ↦ ⟨z, Set.mem_univ z⟩, fun h ↦ h⟩
          obtain ⟨a₀, b₀, q₀, ha₀, hb₀, _⟩ := exists_interior_walk_of_reachable hne hnadj
            (Set.mem_univ u) (Set.mem_univ v) ⟨hreach.some.map ι⟩
          obtain ⟨x, _, hxS⟩ := hSsep ha₀ hb₀ q₀; exact ⟨x, hxS⟩
        have hS_sub : ∀ y ∈ S, y = x := fun y hyS ↦ by_contra fun hyx ↦ by
          have := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hxS, Finset.singleton_subset_iff.mpr hyS⟩)
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hyx]), Finset.card_singleton] at this
          omega
        let x₀ := x.1; have hx₀u : x₀ ≠ u := (x.2 <| .inl ·); have hx₀v : x₀ ≠ v := (x.2 <| .inr ·)
        have hnr_x₀ : ¬ (G.induce {x₀}ᶜ).Reachable ⟨u, hx₀u.symm⟩ ⟨v, hx₀v.symm⟩ := fun hrx₀ ↦ by
          obtain ⟨a₀, b₀, q₀, ha₀, hb₀, hqW⟩ :=
            exists_interior_walk_of_reachable hne hnadj hx₀u.symm hx₀v.symm hrx₀
          obtain ⟨z, hz_supp, hzS⟩ := hSsep ha₀ hb₀ q₀
          exact hqW z hz_supp (congrArg Subtype.val (hS_sub z hzS))
        let Cu : Set F.Vertex :=
          {y | ∃ hy : y ≠ x₀, (G.induce {x₀}ᶜ).Reachable ⟨u, hx₀u.symm⟩ ⟨y, hy⟩}
        let Cv : Set F.Vertex :=
          {y | ∃ hy : y ≠ x₀, (G.induce {x₀}ᶜ).Reachable ⟨v, hx₀v.symm⟩ ⟨y, hy⟩}
        have hu_Cu : u ∈ Cu := ⟨hx₀u.symm, .refl _⟩; have hv_Cv : v ∈ Cv := ⟨hx₀v.symm, .refl _⟩
        have hv_nCu : v ∉ Cu := fun ⟨_, hr⟩ ↦ hnr_x₀ hr
        have hx₀_nCu : x₀ ∉ Cu := fun ⟨h, _⟩ ↦ h rfl
        let VK : Set F.Vertex := insert x₀ Cu; let VL : Set F.Vertex := Cuᶜ
        have hCv_disj_VK : Disjoint Cv VK := Set.disjoint_left.mpr fun _ ⟨hy, h1⟩ h2 ↦
          h2.elim (fun h ↦ hy h) fun ⟨_, h2⟩ ↦ hnr_x₀ (h2.trans h1.symm)
        have hcomp {r₀ : F.Vertex} (hr₀ : r₀ ≠ x₀) :
            {y | ∃ hy : y ≠ x₀, (G.induce {x₀}ᶜ).Reachable ⟨r₀, hr₀⟩ ⟨y, hy⟩} =
              Subtype.val '' ((G.induce {x₀}ᶜ).connectedComponentMk ⟨r₀, hr₀⟩).supp := Set.ext
          fun _ ↦ ⟨fun ⟨hy, hr⟩ ↦ ⟨⟨_, hy⟩, (ConnectedComponent.mem_supp_iff _ _).mpr
            (ConnectedComponent.eq.mpr hr.symm), rfl⟩, fun ⟨⟨_, hy⟩, hyC, rfl⟩ ↦ ⟨hy,
              (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp hyC)).symm⟩⟩
        have hCu_conn : (G.induce Cu).Connected := by
          rw [show Cu = _ from hcomp hx₀u.symm]; exact connected_induce_component_supp _
        have hCv_conn : (G.induce Cv).Connected := by
          rw [show Cv = _ from hcomp hx₀v.symm]; exact connected_induce_component_supp _
        obtain ⟨a, ha_Cv, hax⟩ :=
          exists_adj_x0_of_not_reachable hx₀v.symm hx₀u.symm hreach.symm (fun h ↦ hnr_x₀ h.symm)
        obtain ⟨b, hb_Cu, hbx⟩ := exists_adj_x0_of_not_reachable hx₀u.symm hx₀v.symm hreach hnr_x₀
        let K := induceBilabelled F VK ⟨u, .inr hu_Cu⟩ ⟨x₀, .inl rfl⟩
        let L := induceBilabelled F VL ⟨x₀, hx₀_nCu⟩ ⟨v, hv_nCu⟩
        have hno_cross {p q : F.Vertex} (hp : p ∈ Cu) (hq : q ∉ VK) : ¬ F.graph.adj p q := by
          intro hpq; have hq0 : q ≠ x₀ := fun h ↦ hq (.inl h)
          have hadj : (G.induce {x₀}ᶜ).Adj ⟨p, hp.1⟩ ⟨q, hq0⟩ :=
            ⟨fun h ↦ hq (.inr ((show p = q from h) ▸ hp)), hpq⟩
          exact hq (.inr ⟨hq0, hp.2.trans (Adj.reachable hadj)⟩)
        refine ⟨K, L, inOP_induce_via_path hOP (S := VK) (.inr hu_Cu) (.inl rfl) hax
            hCv_disj_VK hv_Cv ⟨a.2, ha_Cv⟩ hCv_conn,
          (inOP_induce_via_path hOP.swap (S := VL) hv_nCu hx₀_nCu hbx disjoint_compl_right
            hu_Cu ⟨b.2, hb_Cu⟩ hCu_conn).swap,
          card_subtype_ge_two (S := VK) (.inr hu_Cu) (.inl rfl) hx₀u.symm,
          card_subtype_lt (S := VK) fun h ↦ h.elim hx₀v.symm hv_nCu,
          card_subtype_ge_two (S := VL) hx₀_nCu hv_nCu hx₀v,
          card_subtype_lt (S := VL) (· hu_Cu),
          ⟨seriesSplitIso VK VL x₀ (.inl rfl) hx₀_nCu (.inr hu_Cu) hv_nCu
            (fun _ h hC ↦ h (.inr hC)) (fun _ hp hpL ↦ hp.elim id fun h ↦ absurd h hpL)
            fun p q hpq ↦ by
              by_cases hp : p ∈ VK <;> by_cases hq : q ∈ VK
              · exact .inl ⟨hp, hq⟩
              · exact hp.elim (fun h ↦ .inr ⟨h ▸ hx₀_nCu, (hq <| .inr ·)⟩)
                  (absurd hpq <| hno_cross · hq)
              · exact hq.elim (fun h ↦ .inr ⟨(hp <| .inr ·), h ▸ hx₀_nCu⟩)
                  (absurd (F.graph.symm hpq) <| hno_cross · hp)
              · exact .inr ⟨(hp <| .inr ·), (hq <| .inr ·)⟩⟩⟩
    · by_cases hz : ∃ z : F.Vertex, z ≠ u ∧ ¬ G.Reachable v z
      · exact disjoint_comp_split_iso hOP hreach hz
      · push Not at hz; let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
        have h2 : 2 ≤ (Finset.univ.erase u : Finset F.Vertex).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
            ← Nat.card_eq_fintype_card]; omega
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase u).card)
        obtain ⟨z, hz_mem, hzv⟩ : ∃ z ∈ Finset.univ.erase u, z ≠ v :=
          if h : a = v then ⟨b, hb, fun h' ↦ hab (h.trans h'.symm)⟩ else ⟨a, ha, h⟩
        obtain ⟨K', L', hK'OP, hL'OP, hK'2, hK'lt, hL'2, hL'lt, ⟨eSw⟩⟩ :=
          disjoint_comp_split_iso hOP.swap (fun h ↦ hreach h.symm)
            ⟨z, hzv, fun h ↦ hreach (h.trans (hz z (Finset.mem_erase.mp hz_mem).1).symm)⟩
        exact ⟨L'.swap, K'.swap, hL'OP.swap, hK'OP.swap, hL'2, hL'lt, hK'2, hK'lt,
          ⟨(swapIso eSw).trans (series_swap_iso K' L')⟩⟩

/-- Corollary `cor:op`: for `(1, 1)`-bilabelled graphs `F`, `F ∈ L₁` iff `F ∈ OP`. -/
theorem inLasserre_one_iff_inOP {F : BilabelledGraph 1 1} :
    InLasserre 1 F ↔ InOP F := by
  refine ⟨inOP_of_inLasserre_one, fun hOP ↦ ?_⟩
  suffices h : ∀ n (F : BilabelledGraph 1 1), InOP F → Nat.card F.Vertex = n →
      InLasserre 1 F from h _ F hOP rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro F hOP hcard
    by_cases hn : n ≤ 2; · exact inLasserre_one_of_card_le_two (hcard ▸ hn)
    have hof_ne_nadj (K' : BilabelledGraph 1 1) (hK'OP : InOP K')
        (hK'n : Nat.card K'.Vertex ≤ n) (hne' : K'.inLabel 0 ≠ K'.outLabel 0)
        (hnadj' : ¬ K'.toSimpleGraph.Adj (K'.inLabel 0) (K'.outLabel 0)) : InLasserre 1 K' := by
      by_cases hK'2 : Nat.card K'.Vertex ≤ 2; · exact inLasserre_one_of_card_le_two hK'2
      obtain ⟨_, _, h3⟩ := op_generation hK'OP (by omega)
      obtain ⟨K₁, K₂, hK₁OP, hK₂OP, _, h1lt, _, h2lt, ⟨e⟩⟩ := h3 hne' hnadj'
      exact .iso e.symm (.series (ih _ (lt_of_lt_of_le h1lt hK'n) K₁ hK₁OP rfl)
        (ih _ (lt_of_lt_of_le h2lt hK'n) K₂ hK₂OP rfl))
    have hof_ne (K : BilabelledGraph 1 1) (hKOP : InOP K)
        (hKn : Nat.card K.Vertex ≤ n) (hne : K.inLabel 0 ≠ K.outLabel 0) : InLasserre 1 K := by
      by_cases hadj : K.toSimpleGraph.Adj (K.inLabel 0) (K.outLabel 0)
      · by_cases hK2 : Nat.card K.Vertex ≤ 2; · exact inLasserre_one_of_card_le_two hK2
        obtain ⟨_, h2, _⟩ := op_generation hKOP (by omega)
        obtain ⟨K', hK'OP, hK'le, hne', hnadj', ⟨e⟩⟩ := h2 hadj
        exact .iso e.symm (.parallelAtomic (isAtomic_atomicA 1 0 1)
          (hof_ne_nadj K' hK'OP (hK'le.trans hKn) hne' hnadj'))
      · exact hof_ne_nadj K hKOP hKn hne hadj
    by_cases heq : F.inLabel 0 = F.outLabel 0
    · obtain ⟨h1, _, _⟩ := op_generation hOP (hcard ▸ by omega)
      obtain ⟨K, hKOP, hKle, hKne, hIso⟩ := h1 heq
      rcases hIso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact .iso e.symm (.parallelAtomic (isAtomic_atomicI 1 0 1)
          (.series (hof_ne K hKOP (hKle.trans (le_of_eq hcard)) hKne)
            (.atomic (isAtomic_atomicJ 1))))
      · exact .iso e.symm (.parallelAtomic (isAtomic_atomicI 1 0 1)
          (.series (.parallelAtomic (isAtomic_atomicA 1 0 1)
              (hof_ne K hKOP (hKle.trans (le_of_eq hcard)) hKne))
            (.atomic (isAtomic_atomicJ 1))))
    · exact hof_ne F hOP (le_of_eq hcard) heq

/-- Proposition `lem:op`: the class of unlabelled simple graphs underlying $\mathcal{L}_1$
coincides with the class of outerplanar graphs. -/
theorem underlyingLasserre_one_iff_isOuterplanar {U : Type} [Finite U] (F : SimpleGraph U) :
    UnderlyingSimple (InLasserre 1) F ↔ IsOuterplanar F := by
  constructor
  · rintro (hEmpty | ⟨B, hL, _, ⟨e⟩⟩)
    · exact isOuterplanar_of_isEmpty F
    · exact (Iso.isOuterplanar_iff e).mpr (inOP_of_inLasserre_one hL).toSimpleGraph_isOuterplanar
  · intro hF
    by_cases hEmpty : IsEmpty U; · exact .inl hEmpty
    obtain ⟨u⟩ := not_isEmpty_iff.mp hEmpty
    let B := BilabelledGraph.ofSimpleGraph (k := 1) (l := 1) F (fun _ ↦ u) (fun _ ↦ u)
    have hB_eq : B.toSimpleGraph = F := BilabelledGraph.ofSimpleGraph_toSimpleGraph F _ _
    have hB_simp : B.IsSimple := BilabelledGraph.ofSimpleGraph_isSimple F _ _
    exact .inr ⟨B, inLasserre_one_iff_inOP.mpr
      (inOP_of_inLabel_eq_outLabel rfl (hB_eq ▸ hF)), hB_simp,
      ⟨⟨Equiv.refl _, fun {_ _} ↦ by rw [hB_eq]; rfl⟩⟩⟩

end GenerationAndCoincidence

end Papers.arxiv_2302_10538
