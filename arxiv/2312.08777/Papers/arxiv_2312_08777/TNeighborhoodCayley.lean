module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08777.TNeighborhood

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.1: Cayley Construction of $t$-Neighbourhood Flip Graphs (Theorem 6.1)

This module proves Theorem 6.1 (`cayleyTFlip`) of Caro, Lauri, Mifsud, Yuster, and Zarb
(`arXiv:2312.08777v1`), establishing that for all `t < s`, the edge-coloured Cayley graph
`cayleyFlipGraph s` on `ℤ₂^(2^s + s)` is a `([t], (2 ^ s - 1, 2 ^ s))`-flip graph.

## Main declarations

- `Papers.arxiv_2312_08777.cayleyTFlip`: Theorem 6.1 (`CayleyTFlip`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2312_08777

/-- Assemble a vector in `BinVec s` from head coordinates `h : Fin s → ZMod 2` and tail support
`T : Finset (Fin (2 ^ s))`. -/
private def makeVec {s : ℕ} (h : Fin s → ZMod 2) (T : Finset (Fin (2 ^ s))) : BinVec s :=
  fun i ↦ if hi : i.val < s then h ⟨i.val, hi⟩
    else if (⟨i.val - s, by omega⟩ : Fin (2 ^ s)) ∈ T then 1 else 0

private lemma makeVec_tailSupp {s : ℕ} (h : Fin s → ZMod 2) (T : Finset (Fin (2 ^ s))) :
    tailSupp (makeVec h T) = T := by
  ext j
  simp [makeVec, mem_tailSupp_iff]

private lemma makeVec_headZero_iff {s : ℕ} (h : Fin s → ZMod 2) (T : Finset (Fin (2 ^ s))) :
    headZero (makeVec h T) ↔ h = 0 := by
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  constructor
  · intro hh
    ext i
    have hi := i.isLt
    have := hh ⟨i.val, by omega⟩ hi
    simpa [makeVec, hi] using this
  · rintro rfl i hi
    simp [makeVec, hi]

private lemma makeVec_injective {s : ℕ} {h₁ h₂ : Fin s → ZMod 2}
    {T₁ T₂ : Finset (Fin (2 ^ s))} (heq : makeVec h₁ T₁ = makeVec h₂ T₂) :
    h₁ = h₂ ∧ T₁ = T₂ := by
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  refine ⟨?_, ?_⟩
  · ext i
    have hi := i.isLt
    have := congr_fun heq ⟨i.val, by omega⟩
    simpa [makeVec, hi] using this
  · rw [← makeVec_tailSupp h₁ T₁, ← makeVec_tailSupp h₂ T₂, heq]

private lemma makeVec_decomp {s : ℕ} (x : BinVec s) :
    x = makeVec
      (fun i : Fin s ↦ x ⟨i.val, by have := i.isLt; have := Nat.one_le_two_pow (n := s); omega⟩)
      (tailSupp x) := by
  ext i
  simp only [makeVec, mem_tailSupp_iff]
  split_ifs with hi hne
  · rfl
  · have hfix : (⟨s + (i.val - s), by omega⟩ : Fin (2 ^ s + s)) = i := by
      ext; simp; omega
    rw [hfix] at hne
    exact zmod2_eq_one_of_ne_zero hne
  · have hfix : (⟨s + (i.val - s), by omega⟩ : Fin (2 ^ s + s)) = i := by
      ext; simp; omega
    rw [hfix] at hne
    push Not at hne
    exact hne

private lemma card_nondiag_head {s : ℕ} :
    #((Finset.univ : Finset (Fin s → ZMod 2)).sym2.filter fun p ↦ ¬ p.IsDiag) =
      (2 ^ s).choose 2 := by
  have hcard_head : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by simp [ZMod.card]
  refine (Finset.card_bij
    (s := (Finset.univ : Finset (Fin s → ZMod 2)).powersetCard 2)
    (fun S hS ↦
      let l := S.toList
      s(l[0]'(by rw [Finset.length_toList, (Finset.mem_powersetCard.mp hS).2]; omega),
        l[1]'(by rw [Finset.length_toList, (Finset.mem_powersetCard.mp hS).2]; omega)))
    ?_ ?_ ?_).symm.trans ?_
  · intro S hS
    obtain ⟨_, hcard2⟩ := Finset.mem_powersetCard.mp hS
    have hlen : S.toList.length = 2 := by rw [Finset.length_toList, hcard2]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_sym2_iff.mpr fun _ _ ↦ Finset.mem_univ _, ?_⟩
    simp only [Sym2.IsDiag, Sym2.lift_mk]
    intro heq
    have hnodup := S.nodup_toList
    have hidx : (⟨0, by omega⟩ : Fin S.toList.length) = ⟨1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) heq
    simp at hidx
  · intro S₁ hS₁ S₂ hS₂ heq
    obtain ⟨_, hc1⟩ := Finset.mem_powersetCard.mp hS₁
    obtain ⟨_, hc2⟩ := Finset.mem_powersetCard.mp hS₂
    have hl1 : S₁.toList.length = 2 := by rw [Finset.length_toList, hc1]
    have hl2 : S₂.toList.length = 2 := by rw [Finset.length_toList, hc2]
    have hset1 : S₁ = {S₁.toList[0], S₁.toList[1]} := by
      rcases List.length_eq_two.mp hl1 with ⟨a, b, hab⟩
      conv_lhs => rw [← Finset.toList_toFinset S₁]
      simp [hab]
    have hset2 : S₂ = {S₂.toList[0], S₂.toList[1]} := by
      rcases List.length_eq_two.mp hl2 with ⟨a, b, hab⟩
      conv_lhs => rw [← Finset.toList_toFinset S₂]
      simp [hab]
    simp only [Sym2.eq_iff] at heq
    rw [hset1, hset2]
    rcases heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, Finset.pair_comm]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_univ, implies_true,
      true_and] at hp
    induction p using Sym2.inductionOn with
    | hf a b =>
      have hab_ne : a ≠ b := fun h ↦ hp (by subst h; simp [Sym2.IsDiag])
      refine ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair hab_ne⟩, ?_⟩
      have hl : ({a, b} : Finset _).toList.length = 2 := by
        rw [Finset.length_toList, Finset.card_pair hab_ne]
      have hmem0 : ({a, b} : Finset _).toList[0] ∈ ({a, b} : Finset _) :=
        Finset.mem_toList.mp (List.getElem_mem _)
      have hmem1 : ({a, b} : Finset _).toList[1] ∈ ({a, b} : Finset _) :=
        Finset.mem_toList.mp (List.getElem_mem _)
      have hne01 : ({a, b} : Finset _).toList[0] ≠ ({a, b} : Finset _).toList[1] := by
        intro heq
        have hnodup := ({a, b} : Finset _).nodup_toList
        have hidx :
            (⟨0, by omega⟩ : Fin ({a, b} : Finset _).toList.length) = ⟨1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) heq
        simp at hidx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
      simp only [Sym2.eq_iff]
      rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
      · exact False.elim (hne01 (h0.trans h1.symm))
      · left; exact ⟨h0, h1⟩
      · right; exact ⟨h0, h1⟩
      · exact False.elim (hne01 (h0.trans h1.symm))
  · rw [Finset.card_powersetCard, Finset.card_univ, hcard_head]

private lemma sym2_out_eq {α : Type*} {x y : α} (h : x = y) : (s(x, y)).out.1 = x := by
  subst h
  have hm : s((s(x, x)).out.1, (s(x, x)).out.2) = s(x, x) := Quot.out_eq (s(x, x))
  rw [Sym2.eq_iff] at hm
  rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

/-- Exact count of colour-0 edges inside the closed `r`-ball around `0` in `cayleyFlipGraph s`. -/
private lemma cayleyFlipGraph_colorClosedTNeighEdges_zero_eq (s r : ℕ) :
    colorClosedTNeighEdges (cayleyFlipColoring s) 0 r 0 =
      (∑ k ∈ Finset.range r, (2 ^ s).choose k) * (2 ^ s).choose 2 := by
  classical
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  let pairs0 := (Finset.univ.filter fun T : Finset (Fin (2 ^ s)) ↦ #T < r) ×ˢ
    ((Finset.univ : Finset (Fin s → ZMod 2)).sym2.filter fun p ↦ ¬ p.IsDiag)
  have h0_eq : colorClosedTNeighEdges (cayleyFlipColoring s) 0 r 0 = #pairs0 := by
    rw [colorClosedTNeighEdges_eq_card_filter]
    refine Finset.card_bij
      (fun e _ ↦
        ((e.map tailSupp).out.1,
         e.map fun u i ↦ u ⟨i.val, by have := i.isLt; omega⟩)) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_edgeFinset, cayleyFlipGraph_mem_closedTNeigh_zero_iff] at he
      induction e using Sym2.inductionOn with
      | hf u v =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
        rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at he
        have hadj := (cayleyFlipGraph_adj_iff u v).mp he.1.1
        rcases hadj with ⟨h0, _⟩ | ⟨h0, hw⟩
        · have hcol := he.1.2
          change (if headZero (u + v) then (1 : Fin 2) else 0) = 0 at hcol
          simp [h0] at hcol
        · have hts : tailSupp u = tailSupp v := by
            have := tailSupp_add_of_zero (u := u) hw
            rw [← add_assoc, add_self_binVec, zero_add] at this
            exact this.symm
          have hlt_r : #(tailSupp u) < r := by
            rcases he.2.1 with hlt | ⟨huw, hu0⟩
            · exact hlt
            · exfalso
              have hv0 : headZero v := by
                rcases he.2.2 with hlt2 | ⟨_, hv0⟩
                · simp only [tailWeight_def, hts] at huw hlt2; omega
                · exact hv0
              apply h0
              intro i hi
              simp [Pi.add_apply, hu0 i hi, hv0 i hi]
          simp only [pairs0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
            Sym2.map_mk, sym2_out_eq hts]
          refine ⟨hlt_r, Finset.mem_sym2_iff.mpr fun _ _ ↦ Finset.mem_univ _, ?_⟩
          simp only [Sym2.IsDiag, Sym2.lift_mk]
          intro hhead
          apply h0
          intro i hi
          have h1 := congr_fun hhead ⟨i.val, hi⟩
          simp [Pi.add_apply, h1, CharTwo.add_self_eq_zero]
    · intro e₁ he₁ e₂ he₂ heq
      simp only [mem_filter, mem_edgeFinset] at he₁ he₂
      induction e₁ using Sym2.inductionOn with
      | hf u₁ v₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf u₂ v₂ =>
          simp only [Sym2.map_mk, Prod.mk.injEq, Sym2.eq_iff] at heq
          rcases he₁ with ⟨h1, _⟩
          rcases he₂ with ⟨h2, _⟩
          rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at h1 h2
          have hadj1 := (cayleyFlipGraph_adj_iff u₁ v₁).mp h1.1
          have hadj2 := (cayleyFlipGraph_adj_iff u₂ v₂).mp h2.1
          have hts1 : tailSupp u₁ = tailSupp v₁ := by
            rcases hadj1 with ⟨h0, _⟩ | ⟨_, hw⟩
            · have hcol := h1.2
              change (if headZero (u₁ + v₁) then (1 : Fin 2) else 0) = 0 at hcol
              simp [h0] at hcol
            · have := tailSupp_add_of_zero (u := u₁) hw
              rw [← add_assoc, add_self_binVec, zero_add] at this
              exact this.symm
          have hts2 : tailSupp u₂ = tailSupp v₂ := by
            rcases hadj2 with ⟨h0, _⟩ | ⟨_, hw⟩
            · have hcol := h2.2
              change (if headZero (u₂ + v₂) then (1 : Fin 2) else 0) = 0 at hcol
              simp [h0] at hcol
            · have := tailSupp_add_of_zero (u := u₂) hw
              rw [← add_assoc, add_self_binVec, zero_add] at this
              exact this.symm
          have hteq : tailSupp u₁ = tailSupp u₂ := by
            have h := heq.1
            rwa [sym2_out_eq hts1, sym2_out_eq hts2] at h
          rw [Sym2.eq_iff]
          rcases heq with ⟨_, ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩⟩
          · left
            refine ⟨?_, ?_⟩
            · rw [makeVec_decomp u₁, makeVec_decomp u₂, hh1, hteq]
            · rw [makeVec_decomp v₁, makeVec_decomp v₂, hh2, ← hts1, hteq, hts2]
          · right
            refine ⟨?_, ?_⟩
            · rw [makeVec_decomp u₁, makeVec_decomp v₂, hh1, hteq, hts2]
            · rw [makeVec_decomp v₁, makeVec_decomp u₂, hh2, ← hts1, hteq]
    · intro p hp
      rcases p with ⟨T, e_head⟩
      simp only [pairs0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sym2_iff] at hp
      rcases hp with ⟨hTr, _, hnotdiag⟩
      induction e_head using Sym2.inductionOn with
      | hf h₁ h₂ =>
        simp only [Sym2.IsDiag, Sym2.lift_mk] at hnotdiag
        let u := makeVec h₁ T
        let v := makeVec h₂ T
        have huv_head : ¬ headZero (u + v) := by
          intro hh
          apply hnotdiag
          ext i
          have hi := i.isLt
          have := hh ⟨i.val, by omega⟩ hi
          simp only [u, v, makeVec, Pi.add_apply, hi, ↓reduceDIte] at this
          exact add_eq_zero_iff_eq_neg.mp this |>.trans (ZMod.neg_eq_self_mod_two _)
        have huv_wt : tailWeight (u + v) = 0 := by
          have heq : tailSupp (u + v) = ∅ := by
            ext j
            simp [u, v, makeVec, mem_tailSupp_iff, CharTwo.add_self_eq_zero]
          simp [tailWeight_def, heq]
        refine ⟨s(u, v), ?_, ?_⟩
        · simp only [mem_filter, mem_edgeFinset, cayleyFlipGraph_mem_closedTNeigh_zero_iff,
            Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
          refine ⟨⟨(cayleyFlipGraph_adj_iff u v).mpr (Or.inr ⟨huv_head, huv_wt⟩), ?_⟩,
            Or.inl (by rw [tailWeight_def, makeVec_tailSupp]; exact hTr),
            Or.inl (by rw [tailWeight_def, makeVec_tailSupp]; exact hTr)⟩
          change (if headZero (u + v) then (1 : Fin 2) else 0) = 0
          simp [huv_head]
        · simp only [Sym2.map_mk, Prod.mk.injEq]
          have htu : tailSupp u = T := makeVec_tailSupp h₁ T
          have htv : tailSupp v = T := makeVec_tailSupp h₂ T
          refine ⟨(sym2_out_eq (htu.trans htv.symm)).trans htu, ?_⟩
          congr 1 <;> ext i <;> simp [u, v, makeVec, i.isLt]
  rw [h0_eq]
  dsimp only [pairs0]
  rw [Finset.card_product, card_nondiag_head]
  congr 1
  have hbi : (Finset.univ.filter fun T : Finset (Fin (2 ^ s)) ↦ #T < r) =
      (Finset.range r).biUnion (fun k ↦ Finset.univ.powersetCard k) := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/-- Exact count of colour-1 edges inside the closed `r`-ball around `0` in `cayleyFlipGraph s`. -/
private lemma cayleyFlipGraph_colorClosedTNeighEdges_one_eq (s r : ℕ) (hr1 : 1 ≤ r) :
    colorClosedTNeighEdges (cayleyFlipColoring s) 1 r 0 =
      (∑ k ∈ Finset.Ico 1 r, (2 ^ s).choose k * k * 2 ^ s) + (2 ^ s).choose r * r := by
  classical
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  let N := 2 ^ s
  have hcard_head : Fintype.card (Fin s → ZMod 2) = N := by simp [N, ZMod.card]
  let pairs1 := (Finset.univ.filter fun T : Finset (Fin (2 ^ s)) ↦ 1 ≤ #T ∧ #T ≤ r) ×ˢ
    ((Finset.univ : Finset (Fin s → ZMod 2)) ×ˢ (Finset.univ : Finset (Fin (2 ^ s)))) |>.filter
    fun x ↦ x.2.2 ∈ x.1 ∧ (#x.1 = r → x.2.1 = 0)
  have h1_eq : colorClosedTNeighEdges (cayleyFlipColoring s) 1 r 0 = #pairs1 := by
    rw [colorClosedTNeighEdges_eq_card_filter]
    refine (Finset.card_bij
      (fun (x : Finset (Fin (2 ^ s)) × (Fin s → ZMod 2) × Fin (2 ^ s)) _ ↦
        s(makeVec x.2.1 (x.1.erase x.2.2), makeVec x.2.1 x.1)) ?_ ?_ ?_).symm
    · rintro ⟨T, h, a⟩ hx
      simp only [pairs1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨⟨⟨hT1, hTr⟩, _⟩, haT, hhr⟩
      let u := makeVec h (T.erase a)
      let v := makeVec h T
      have huv_head : headZero (u + v) := by
        intro i hi
        simp [u, v, makeVec, hi, CharTwo.add_self_eq_zero]
      have huv_wt : tailWeight (u + v) = 1 := by
        have heq : tailSupp (u + v) = {a} := by
          ext j
          simp only [u, v, mem_tailSupp_iff, makeVec, Finset.mem_singleton, Pi.add_apply,
            Finset.mem_erase, ne_eq]
          by_cases hja : j = a
          · subst hja; simp [haT]
          · by_cases hjT : j ∈ T <;>
              simp [hja, hjT, CharTwo.add_self_eq_zero]
        simp [tailWeight_def, heq]
      simp only [mem_filter, mem_edgeFinset, cayleyFlipGraph_mem_closedTNeigh_zero_iff,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
      refine ⟨⟨(cayleyFlipGraph_adj_iff u v).mpr (Or.inl ⟨huv_head, huv_wt⟩), ?_⟩, ?_, ?_⟩
      · change (if headZero (u + v) then (1 : Fin 2) else 0) = 1
        simp [huv_head]
      · left
        rw [tailWeight_def, makeVec_tailSupp, Finset.card_erase_of_mem haT]
        omega
      · by_cases hTeq : #T = r
        · right
          refine ⟨by rw [tailWeight_def, makeVec_tailSupp]; exact hTeq, ?_⟩
          exact (makeVec_headZero_iff h T).mpr (hhr hTeq)
        · left
          rw [tailWeight_def, makeVec_tailSupp]
          omega
    · rintro ⟨T₁, h₁, a₁⟩ hx₁ ⟨T₂, h₂, a₂⟩ hx₂ heq
      simp only [pairs1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hx₁ hx₂
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨huv, hvu⟩
      · obtain ⟨hh, hT⟩ := makeVec_injective hv
        subst hh; subst hT
        obtain ⟨_, her⟩ := makeVec_injective hu
        have ha_eq : a₁ = a₂ := by
          by_contra hne
          have hmem : a₁ ∈ T₁.erase a₂ := Finset.mem_erase.mpr ⟨hne, hx₁.2.1⟩
          rw [← her] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        subst ha_eq
        rfl
      · exfalso
        have h1 := congr_arg (fun z ↦ #(tailSupp z)) huv
        have h2 := congr_arg (fun z ↦ #(tailSupp z)) hvu
        simp only [makeVec_tailSupp, Finset.card_erase_of_mem hx₁.2.1,
          Finset.card_erase_of_mem hx₂.2.1] at h1 h2
        omega
    · intro e he
      simp only [mem_filter, mem_edgeFinset, cayleyFlipGraph_mem_closedTNeigh_zero_iff] at he
      induction e using Sym2.inductionOn with
      | hf u v =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he
        rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at he
        have hadj := (cayleyFlipGraph_adj_iff u v).mp he.1.1
        rcases hadj with ⟨h0, hw⟩ | ⟨h0, _⟩
        · have hhead_eq : (fun i : Fin s ↦ u ⟨i.val, by have := i.isLt; omega⟩) =
              (fun i : Fin s ↦ v ⟨i.val, by have := i.isLt; omega⟩) := by
            ext i
            have hi_lt := i.isLt
            have hi := h0 ⟨i.val, by omega⟩ hi_lt
            simp only [Pi.add_apply] at hi
            exact add_eq_zero_iff_eq_neg.mp hi |>.trans (ZMod.neg_eq_self_mod_two _)
          have hv_eq : v = u + (u + v) := by
            rw [← add_assoc, add_self_binVec, zero_add]
          obtain ⟨a, ⟨ha_u, hv_ts⟩ | ⟨ha_nu, hv_ts⟩⟩ := tailSupp_add_of_one (u := u) hw
          · rw [← hv_eq] at hv_ts
            let T := tailSupp u
            let h : Fin s → ZMod 2 := fun i ↦ u ⟨i.val, by have := i.isLt; omega⟩
            have hT_le : #T ≤ r := by
              rcases he.2.1 with hlt | ⟨heq, _⟩ <;> simp only [T, tailWeight_def] at * <;> omega
            have hhr : #T = r → h = 0 := by
              intro hTeq
              rcases he.2.1 with hlt | ⟨_, hu0⟩
              · simp only [T, tailWeight_def] at hlt hTeq; omega
              · ext i
                have hi_lt := i.isLt
                have := hu0 ⟨i.val, by omega⟩ hi_lt
                simpa [h] using this
            refine ⟨⟨T, h, a⟩, ?_, ?_⟩
            · simp only [pairs1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              exact ⟨⟨⟨Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, ha_u⟩), hT_le⟩, trivial⟩,
                ha_u, hhr⟩
            · dsimp only
              rw [Sym2.eq_swap]
              congr 1
              · exact (makeVec_decomp u).symm
              · rw [← hv_ts]
                exact ((makeVec_decomp v).trans
                  (congr_arg (fun h' ↦ makeVec h' (tailSupp v)) hhead_eq.symm)).symm
          · rw [← hv_eq] at hv_ts
            let T := tailSupp v
            let h : Fin s → ZMod 2 := fun i ↦ v ⟨i.val, by have := i.isLt; omega⟩
            have hT_le : #T ≤ r := by
              rcases he.2.2 with hlt | ⟨heq, _⟩ <;> simp only [T, tailWeight_def] at * <;> omega
            have hhr : #T = r → h = 0 := by
              intro hTeq
              rcases he.2.2 with hlt | ⟨_, hv0⟩
              · simp only [T, tailWeight_def] at hlt hTeq; omega
              · ext i
                have hi_lt := i.isLt
                have := hv0 ⟨i.val, by omega⟩ hi_lt
                simpa [h] using this
            have haT : a ∈ T := by simp [T, hv_ts]
            have her : T.erase a = tailSupp u := by
              simp [T, hv_ts, Finset.erase_insert ha_nu]
            refine ⟨⟨T, h, a⟩, ?_, ?_⟩
            · simp only [pairs1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              exact ⟨⟨⟨Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, haT⟩), hT_le⟩, trivial⟩,
                haT, hhr⟩
            · congr 1
              · rw [her]
                exact ((makeVec_decomp u).trans
                  (congr_arg (fun h' ↦ makeVec h' (tailSupp u)) hhead_eq)).symm
              · exact (makeVec_decomp v).symm
        · have hcol := he.1.2
          change (if headZero (u + v) then (1 : Fin 2) else 0) = 1 at hcol
          simp [h0] at hcol
  rw [h1_eq]
  let A := (Finset.Ico (1 : ℕ) r).biUnion fun k ↦
    (Finset.univ.powersetCard k).biUnion fun T : Finset (Fin (2 ^ s)) ↦
      (Finset.univ : Finset (Fin s → ZMod 2)).biUnion fun h ↦
        T.image fun a ↦ (T, h, a)
  let B := (Finset.univ.powersetCard r).biUnion fun T : Finset (Fin (2 ^ s)) ↦
    T.image fun a ↦ (T, (0 : Fin s → ZMod 2), a)
  have hpart : pairs1 = A ∪ B := by
    ext ⟨T, h, a⟩
    simp only [pairs1, A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_powersetCard,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, hle⟩, _⟩, haT, hhr⟩
      by_cases hTr : #T = r
      · right
        exact ⟨T, ⟨Finset.subset_univ _, hTr⟩, a, haT, rfl, (hhr hTr).symm, rfl⟩
      · left
        exact ⟨#T, ⟨h1, by omega⟩, T, ⟨Finset.subset_univ _, rfl⟩, h, a, haT, rfl, rfl, rfl⟩
    · rintro (⟨k, ⟨hk1, hkm⟩, T', ⟨_, rfl⟩, h', a', ha', rfl, rfl, rfl⟩ |
        ⟨T', ⟨_, hTr⟩, a', ha', rfl, rfl, rfl⟩)
      · exact ⟨⟨⟨hk1, by omega⟩, trivial⟩, ha', fun hEq ↦ absurd hEq (Nat.ne_of_lt hkm)⟩
      · exact ⟨⟨⟨by omega, by omega⟩, trivial⟩, ha', fun _ ↦ rfl⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨T, h, a⟩ hL hR
    simp only [A, B, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_powersetCard, Finset.mem_univ,
      true_and, Finset.mem_image, Prod.mk.injEq] at hL hR
    rcases hL with ⟨k, ⟨_, hkm⟩, T₁, ⟨_, hk1⟩, _, _, _, rfl, _, _⟩
    rcases hR with ⟨T₂, ⟨_, hr2⟩, _, _, hTeq, _, _⟩
    rw [hTeq] at hr2
    omega
  have hA_card : #A = ∑ k ∈ Finset.Ico 1 r, (2 ^ s).choose k * k * 2 ^ s := by
    dsimp only [A]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_biUnion]
      · have hinner : ∀ T ∈ (Finset.univ : Finset (Fin (2 ^ s))).powersetCard k,
            #((Finset.univ : Finset (Fin s → ZMod 2)).biUnion fun h ↦
              T.image fun a ↦ (T, h, a)) = k * 2 ^ s := by
          intro T hT
          rw [Finset.card_biUnion]
          · simp only [Finset.card_image_of_injective _
                (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
              Finset.sum_const, Finset.card_univ, hcard_head, (Finset.mem_powersetCard.mp hT).2,
              smul_eq_mul, mul_comm, N]
          · intro h₁ _ h₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_image] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩
            rcases hx2 with ⟨_, _, h2⟩
            exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      · intro T₁ _ T₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, rfl⟩
        rcases hx2 with ⟨_, _, _, _, hT⟩
        exact hne (Prod.mk.inj hT).1.symm
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨T₁, ⟨_, hk1⟩, _, _, _, _, rfl⟩
      rcases hx2 with ⟨T₂, ⟨_, hk2⟩, _, _, _, _, hT⟩
      exact hne (hk1.symm.trans ((Prod.mk.inj hT).1 ▸ hk2))
  have hB_card : #B = (2 ^ s).choose r * r := by
    dsimp only [B]
    rw [Finset.card_biUnion]
    · have hinner : ∀ T ∈ (Finset.univ : Finset (Fin (2 ^ s))).powersetCard r,
          #(T.image fun a ↦ (T, (0 : Fin s → ZMod 2), a)) = r := by
        intro T hT
        rw [Finset.card_image_of_injective _
            (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
          (Finset.mem_powersetCard.mp hT).2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hT⟩
      exact hne (Prod.mk.inj hT).1.symm
  rw [hpart, Finset.card_union_of_disjoint hdisj, hA_card, hB_card]

private lemma cayleyFlipGraph_sum_ineq {s t r : ℕ} (hts : t < s) (hr1 : 1 ≤ r) (hrt : r ≤ t) :
    (∑ k ∈ Finset.Ico 1 r, (2 ^ s).choose k * k * 2 ^ s) + (2 ^ s).choose r * r <
      (∑ k ∈ Finset.range r, (2 ^ s).choose k) * (2 ^ s).choose 2 := by
  let N := 2 ^ s
  change (∑ k ∈ Finset.Ico 1 r, N.choose k * k * N) + N.choose r * r <
    (∑ k ∈ Finset.range r, N.choose k) * N.choose 2
  have h2s_bound : 2 * s ≤ N := by
    dsimp only [N]
    clear hts hr1 hrt
    induction s with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ]
      by_cases hk : k = 0
      · subst hk; simp
      · have hk2 : 2 ≤ 2 ^ k := Nat.le_self_pow hk 2
        calc 2 * (k + 1) = 2 * k + 2 := by ring
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hk2
          _ = 2 ^ k * 2 := by ring
  have hN4 : 4 ≤ N := by
    have h2le : 2 ≤ s := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) h2le
  obtain ⟨half, hhalf⟩ := Nat.even_mul_pred_self N
  have hdiv_half : N * (N - 1) / 2 = half := by omega
  induction r, hr1 using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.choose_zero_right, Nat.choose_one_right, mul_one, one_mul,
      Nat.choose_two_right, hdiv_half]
    have h3N : 3 * N ≤ N * (N - 1) := by
      have : 3 ≤ N - 1 := by omega
      have hmul := Nat.mul_le_mul_left N this
      omega
    omega
  | succ m hm1 ih =>
    have hmt : m < t := by omega
    have ih' := ih hmt.le
    rw [Finset.sum_Ico_succ_top hm1, Finset.sum_range_succ, add_mul]
    have hchoose_step : N.choose (m + 1) * (m + 1) = N.choose m * (N - m) := by
      simpa [mul_comm] using Nat.choose_succ_right_eq N m
    have hN_choose2 : N.choose 2 = N * (N - 1) / 2 := Nat.choose_two_right N
    have h2m1_lt_N : 2 * (m + 1) < N := by omega
    have hstep_lt : N.choose m * m * N + N.choose (m + 1) * (m + 1) <
        N.choose m * m + N.choose m * N.choose 2 := by
      rw [hchoose_step, hN_choose2, hdiv_half]
      have hpos : 0 < N.choose m := Nat.choose_pos (by omega)
      have h3 : m * N + (N - m) < half := by
        have h2m1 : 2 * (m + 1) ≤ N - 1 := by omega
        have hmul : 2 * (m + 1) * N ≤ N * (N - 1) := by
          calc 2 * (m + 1) * N = N * (2 * (m + 1)) := by ring
            _ ≤ N * (N - 1) := Nat.mul_le_mul_left N h2m1
        have hNm_lt : N - m < N := by omega
        have hstep1 : 2 * (m * N + (N - m)) < 2 * (m + 1) * N := by nlinarith
        omega
      nlinarith
    rw [hchoose_step]
    omega

/-- **Theorem 6.1 (`CayleyTFlip`)**: For all natural numbers `s` and `t` with `t < s`, there
exists a `([t], (2 ^ s - 1, 2 ^ s))`-flip graph, realized as an edge-coloured Cayley graph on
`ℤ₂^(2^s + s)`. -/
theorem cayleyTFlip {s t : ℕ} (hts : t < s) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsSeqTFlipGraph t ![2 ^ s - 1, 2 ^ s] G := by
  classical
  let G := cayleyFlipGraph s
  let C := cayleyFlipColoring s
  let e : BinVec s ≃ Fin (Fintype.card (BinVec s)) := Fintype.equivFin (BinVec s)
  let G' : SimpleGraph (Fin (Fintype.card (BinVec s))) := G.map e.toEmbedding
  let isoG : G ≃g G' := Iso.map e G
  let C' : G'.EdgeLabeling (Fin 2) := C.pullback isoG.symm.toHom
  have h1s : 1 ≤ s := by omega
  have h2s : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2
  refine ⟨Fintype.card (BinVec s), G', C', le_rfl, ⟨e 0⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro j
    fin_cases j <;> simp; omega
  · intro v j
    let hiso : C.labelGraph j ≃g C'.labelGraph j :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
          constructor
          · rintro ⟨hadj, hcol⟩
            have hadj' : G.Adj a b := isoG.map_rel_iff.mp hadj
            refine ⟨hadj', ?_⟩
            have h1 : (⟨s(isoG.symm (e a), isoG.symm (e b)),
                isoG.symm.map_rel_iff.mpr hadj⟩ : G.edgeSet) = ⟨s(a, b), hadj'⟩ := by
              ext1
              dsimp only
              have ha : isoG.symm (e a) = a := e.symm_apply_apply a
              have hb : isoG.symm (e b) = b := e.symm_apply_apply b
              rw [ha, hb]
            exact (congr_arg C h1).symm.trans hcol
          · rintro ⟨hadj, hcol⟩
            have hadj' : G'.Adj (isoG a) (isoG b) := isoG.map_rel_iff.mpr hadj
            refine ⟨hadj', ?_⟩
            have h1 : (⟨s(isoG.symm (isoG a), isoG.symm (isoG b)),
                isoG.symm.map_rel_iff.mpr hadj'⟩ : G.edgeSet) = ⟨s(a, b), hadj⟩ := by
              ext1
              dsimp only
              have ha : isoG.symm (isoG a) = a := e.symm_apply_apply a
              have hb : isoG.symm (isoG b) = b := e.symm_apply_apply b
              rw [ha, hb]
            exact (congr_arg C h1).trans hcol }
    rw [colorDeg_eq_degree]
    have hd : (C'.labelGraph j).degree v = (C.labelGraph j).degree (e.symm v) := by
      convert hiso.degree_eq (e.symm v)
      exact (e.apply_symm_apply v).symm
    rw [hd, ← colorDeg_eq_degree, cayleyFlipGraph_colorDeg_all (e.symm v) j]
    fin_cases j
    · exact cayleyFlipGraph_colorDeg_zero
    · exact cayleyFlipGraph_colorDeg_one
  · intro r hr1 hrt v i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    have htr : ∀ c : Fin 2, colorClosedTNeighEdges C' c r v = colorClosedTNeighEdges C c r 0 := by
      intro c
      rw [← cayleyFlipGraph_colorClosedTNeighEdges_trans (e.symm v) c r,
        colorClosedTNeighEdges_eq_card_filter, colorClosedTNeighEdges_eq_card_filter]
      refine Finset.card_bij (fun edge _ ↦ edge.map e.symm) ?_ ?_ ?_
      · intro edge hedge
        simp only [mem_filter, mem_edgeFinset] at hedge ⊢
        induction edge using Sym2.inductionOn with
        | hf a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
            mem_closedTNeigh_iff] at hedge ⊢
          rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at hedge ⊢
          have hadj' : G.Adj (e.symm a) (e.symm b) := isoG.symm.map_rel_iff.mpr hedge.1.1
          have hv1 : isoG (e.symm v) = v := e.apply_symm_apply v
          refine ⟨⟨hadj', hedge.1.2⟩, ?_, ?_⟩
          · have hd := isoG.edist_eq (e.symm v) (e.symm a)
            have ha1 : isoG (e.symm a) = a := e.apply_symm_apply a
            rw [hv1, ha1] at hd
            exact hd.symm.trans_le hedge.2.1
          · have hd := isoG.edist_eq (e.symm v) (e.symm b)
            have hb1 : isoG (e.symm b) = b := e.apply_symm_apply b
            rw [hv1, hb1] at hd
            exact hd.symm.trans_le hedge.2.2
      · intro edge₁ _ edge₂ _ h
        exact Sym2.map.injective e.symm.injective h
      · intro edge hedge
        simp only [mem_filter, mem_edgeFinset] at hedge ⊢
        induction edge using Sym2.inductionOn with
        | hf a b =>
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_closedTNeigh_iff] at hedge
          rw [mem_edgeSet, EdgeLabeling.labelGraph_adj] at hedge
          have hadj' : G'.Adj (e a) (e b) := isoG.map_rel_iff.mpr hedge.1.1
          have hv1 : isoG (e.symm v) = v := e.apply_symm_apply v
          refine ⟨s(e a, e b), ?_, ?_⟩
          · simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_closedTNeigh_iff]
            rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
            refine ⟨⟨hadj', ?_⟩, ?_, ?_⟩
            · have hc : C ⟨s(a, b), hedge.1.1⟩ = c := hedge.1.2
              have h1 : (⟨s(isoG.symm (e a), isoG.symm (e b)),
                  isoG.symm.map_rel_iff.mpr hadj'⟩ : G.edgeSet) = ⟨s(a, b), hedge.1.1⟩ := by
                ext1
                dsimp only
                have ha : isoG.symm (e a) = a := e.symm_apply_apply a
                have hb : isoG.symm (e b) = b := e.symm_apply_apply b
                rw [ha, hb]
              exact (congr_arg C h1).trans hc
            · have hd := isoG.edist_eq (e.symm v) a
              rw [hv1] at hd
              exact hd.trans_le hedge.2.1
            · have hd := isoG.edist_eq (e.symm v) b
              rw [hv1] at hd
              exact hd.trans_le hedge.2.2
          · simp [Sym2.map_mk]
    rw [htr ⟨1, by omega⟩, htr ⟨0, by omega⟩]
    change colorClosedTNeighEdges (cayleyFlipColoring s) 1 r 0 <
      colorClosedTNeighEdges (cayleyFlipColoring s) 0 r 0
    rw [cayleyFlipGraph_colorClosedTNeighEdges_one_eq s r hr1,
      cayleyFlipGraph_colorClosedTNeighEdges_zero_eq s r]
    exact cayleyFlipGraph_sum_ineq hts hr1 hrt

end Papers.arxiv_2312_08777
