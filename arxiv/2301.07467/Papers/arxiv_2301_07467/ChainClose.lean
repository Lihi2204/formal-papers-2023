module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v2), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07467.WheelAndChain

/-!
# Closing an $\ell$-Chain into an $\ell'$-Wheel (`arXiv:2301.07467v2`)

This module formalizes under standard Lean axioms Proposition 3.3 (Section 3, Step 3,
`\label{prop:wheel}`) from `arXiv:2301.07467v2`: given a chain `C : Chain G l` and a path
`P : G.Walk u₁ u₂` between vertices `u₁ ∈ (C.nodes i₀).cycle.support` and
`u₂ ∈ (C.nodes j₀).cycle.support` with `i₀ + 3 ≤ j₀` whose internal vertices avoid `C.verts`,
`Chain.closeToWheel` closes the sub-chain between `i₀` and `j₀` into a `Wheel G l'` satisfying
`j₀ - i₀ - 1 ≤ l'` and `W.verts ⊆ C.verts ∪ P.support.toFinset`.

## Main declarations

- `Papers.«arxiv-2301.07467».Chain.closeToWheel`

## Source correspondence

- Section 3, Step 3 (`main.tex`, `arXiv:2301.07467v2`, lines 609–632, Proposition 3.3
  `\label{prop:wheel}`): `Chain.closeToWheel`.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2301_07467

section ChainClose

variable {V : Type*}

private def chainSegList {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (k : Fin l) : List V :=
  (C.nodes k).inV ::
    if hk : k.1 + 1 < l then (C.links k hk).support.dropLast else [(C.nodes k).outV]

private lemma spine_mem_seg {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (k : Fin l)
    {v : V} (hv : v ∈ chainSegList C k) :
    v ∈ (List.flatten (List.ofFn fun j : Fin l ↦
      (C.nodes j).inV ::
        if hj : j.1 + 1 < l then (C.links j hj).support.dropLast else [(C.nodes j).outV])) := by
  rw [List.mem_flatten]
  exact ⟨chainSegList C k, List.mem_ofFn.mpr ⟨k, rfl⟩, hv⟩

private lemma segList_nodup {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (k : Fin l) :
    (chainSegList C k).Nodup :=
  (List.nodup_flatten.mp C.spine_nodup).1 _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

private lemma segList_disjoint {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {a b : Fin l} (hab : a.1 < b.1) : (chainSegList C a).Disjoint (chainSegList C b) := by
  have hpair := (List.nodup_flatten.mp C.spine_nodup).2
  rw [List.ofFn_eq_map, List.pairwise_map] at hpair
  have hpw := List.pairwise_iff_getElem.mp hpair
  have ha : a.1 < (List.finRange l).length := by simp
  have hb : b.1 < (List.finRange l).length := by simp
  have hdisj := hpw a.1 b.1 ha hb hab
  have hfin_a : (List.finRange l)[a.1]'ha = a := by simp
  have hfin_b : (List.finRange l)[b.1]'hb = b := by simp
  rwa [hfin_a, hfin_b] at hdisj

private lemma mem_chainSegList_inV {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (k : Fin l) :
    (C.nodes k).inV ∈ chainSegList C k :=
  List.mem_cons_self

private lemma mem_chainSegList_of_link {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    (k : Fin l) (hk : k.1 + 1 < l) {v : V} (hv : v ∈ (C.links k hk).support.dropLast) :
    v ∈ chainSegList C k :=
  List.mem_cons_of_mem _ (by simp only [hk, ↓reduceDIte]; exact hv)

private lemma outV_mem_seg_or_next {G : SimpleGraph V} {l : ℕ} (C : Chain G l) (k : Fin l) :
    (C.nodes k).outV ∈ chainSegList C k ∨
      ∃ hk : k.1 + 1 < l, (C.nodes k).outV = (C.nodes ⟨k.1 + 1, hk⟩).inV := by
  by_cases hk : k.1 + 1 < l
  · by_cases hnil : (C.links k hk).Nil
    · exact Or.inr ⟨hk, hnil.eq⟩
    · refine Or.inl (mem_chainSegList_of_link C k hk ?_)
      have hdrop : ∀ {x y : V} (p : G.Walk x y),
          ¬p.Nil → x ∈ p.support.dropLast := by
        intro x y p hp
        cases p with
        | nil => exact absurd Walk.Nil.nil hp
        | cons _ q =>
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]
          exact List.mem_cons_self
      exact hdrop (C.links k hk) hnil
  · exact Or.inl (by simp [chainSegList, hk])

private lemma outV_mem_seg_of_lt {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {k m : Fin l} (hkm : k.1 + 1 ≤ m.1) :
    (C.nodes k).outV ∈ chainSegList C k ∨
      (C.nodes k).outV = (C.nodes ⟨k.1 + 1, by omega⟩).inV := by
  rcases outV_mem_seg_or_next C k with hk | ⟨_, h⟩
  · exact Or.inl hk
  · exact Or.inr h

private lemma isPath_append_disjoint_of_mem {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ x ∈ p.support.dropLast, x ∉ q.support) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append]
  refine ⟨hp.support_nodup.sublist (List.dropLast_sublist _), hq.support_nodup, fun a ha b hb ↦ ?_⟩
  rintro rfl
  exact hdisj a ha hb

private def closeStart (i₀ : ℕ) (drop₁ : Bool) : ℕ := if drop₁ then i₀ + 1 else i₀
private def closeEnd (j₀ : ℕ) (drop₂ : Bool) : ℕ := if drop₂ then j₀ - 1 else j₀

private lemma closeStart_le (i₀ : ℕ) (drop₁ : Bool) : closeStart i₀ drop₁ ≤ i₀ + 1 := by
  cases drop₁ <;> simp [closeStart]

private lemma closeStart_ge (i₀ : ℕ) (drop₁ : Bool) : i₀ ≤ closeStart i₀ drop₁ := by
  cases drop₁ <;> simp [closeStart]

private lemma closeEnd_ge (j₀ : ℕ) (drop₂ : Bool) : j₀ - 1 ≤ closeEnd j₀ drop₂ := by
  cases drop₂ <;> simp [closeEnd]

private lemma closeEnd_le (j₀ : ℕ) (drop₂ : Bool) : closeEnd j₀ drop₂ ≤ j₀ := by
  cases drop₂ <;> simp [closeEnd]

private noncomputable def closeNode [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)) :
    CycleNode G :=
  let drop₁ := decide (u₁ = (C.nodes i₀).outV)
  let drop₂ := decide (u₂ = (C.nodes j₀).inV)
  let s := closeStart i₀.1 drop₁
  let e := closeEnd j₀.1 drop₂
  let l' := e - s + 1
  have hk_lt : s + k.1 < l := by
    have hk2 := k.2
    have hj_lt := j₀.2
    have hs := closeStart_le i₀.1 drop₁
    have he := closeEnd_le j₀.1 drop₂
    change k.1 < e - s + 1 at hk2
    change i₀.1 + 3 ≤ j₀.1 at hij
    omega
  let idx : Fin l := ⟨s + k.1, hk_lt⟩
  if hfst : k.1 = 0 ∧ ¬drop₁ then
    have hidx : idx = i₀ := Fin.ext (by
      have h1 : ¬drop₁ := hfst.2
      have h1f : drop₁ = false := Bool.eq_false_iff.mpr h1
      simp [idx, s, closeStart, h1f, hfst.1])
    (C.nodes idx).reroot (hidx ▸ hu₁) (C.nodes idx).outV_mem (by
      have h1 : ¬drop₁ := hfst.2
      simp only [drop₁, decide_eq_true_eq] at h1
      exact hidx ▸ h1)
  else if hlst : k.1 + 1 = l' ∧ ¬drop₂ then
    have hidx : idx = j₀ := Fin.ext (by
      have h2 : ¬drop₂ := hlst.2
      have h2f : drop₂ = false := Bool.eq_false_iff.mpr h2
      have hs := closeStart_le i₀.1 drop₁
      have hlst1 : k.1 + 1 = l' := hlst.1
      simp only [l', e, closeEnd, h2f, Bool.false_eq_true, ↓reduceIte] at hlst1
      change i₀.1 + 3 ≤ j₀.1 at hij
      simp only [idx]; omega)
    (C.nodes idx).reroot (C.nodes idx).cycle.start_mem_support (hidx ▸ hu₂) (by
      have h2 : ¬drop₂ := hlst.2
      simp only [drop₂, decide_eq_true_eq] at h2
      exact Ne.symm (hidx ▸ h2))
  else C.nodes idx

private lemma closeNode_inV [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk_lt : closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 < l) :
    (closeNode C hij hu₁ hu₂ k).inV =
      if k.1 = 0 ∧ ¬decide (u₁ = (C.nodes i₀).outV) then u₁
      else (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt⟩).inV := by
  dsimp only [closeNode]
  split_ifs <;> simp

private lemma closeNode_outV [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk_lt : closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 < l) :
    (closeNode C hij hu₁ hu₂ k).outV =
      if k.1 + 1 = (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
        closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1) ∧
        ¬decide (u₂ = (C.nodes j₀).inV) then u₂
      else (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt⟩).outV := by
  dsimp only [closeNode]
  have hs := closeStart_le i₀.1 (decide (u₁ = (C.nodes i₀).outV))
  have he := closeEnd_ge j₀.1 (decide (u₂ = (C.nodes j₀).inV))
  change i₀.1 + 3 ≤ j₀.1 at hij
  have hl2 : 2 ≤ closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1 := by omega
  split_ifs with h1 h2
  · exfalso; omega
  · simp
  · simp
  · rfl

private lemma mem_support_closeNode_iff [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk_lt : closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 < l) (v : V) :
    v ∈ (closeNode C hij hu₁ hu₂ k).cycle.support ↔
      v ∈ (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1,
        hk_lt⟩).cycle.support := by
  dsimp only [closeNode]
  by_cases h1 : k.1 = 0 ∧ ¬decide (u₁ = (C.nodes i₀).outV)
  · rw [dite_eq_left h1]; exact (C.nodes _).mem_support_reroot_iff _ _ _
  · rw [dite_eq_right h1]
    by_cases h2 : k.1 + 1 = (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
        closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1) ∧
        ¬decide (u₂ = (C.nodes j₀).inV)
    · rw [dite_eq_left h2]; exact (C.nodes _).mem_support_reroot_iff _ _ _
    · rw [dite_eq_right h2]

private noncomputable def closeRightHead [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    G.Walk (closeNode C hij hu₁ hu₂
      ⟨closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
        closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)), by
          have _hs := closeStart_le i₀.1 (decide (u₁ = (C.nodes i₀).outV))
          have _he := closeEnd_ge j₀.1 (decide (u₂ = (C.nodes j₀).inV))
          change i₀.1 + 3 ≤ j₀.1 at hij; omega⟩).outV u₂ :=
  let drop₁ := decide (u₁ = (C.nodes i₀).outV)
  let drop₂ := decide (u₂ = (C.nodes j₀).inV)
  let s := closeStart i₀.1 drop₁
  let e := closeEnd j₀.1 drop₂
  have hs := closeStart_le i₀.1 drop₁
  have he := closeEnd_ge j₀.1 drop₂
  have hle := closeEnd_le j₀.1 drop₂
  have hij' : i₀.1 + 3 ≤ j₀.1 := hij
  have hse_lt : e - s < e - s + 1 := Nat.lt_succ_self (e - s)
  have hk_lt : s + (e - s) < l := by
    have hj_lt : j₀.1 < l := j₀.2
    omega
  have hlast : (closeNode C hij hu₁ hu₂ ⟨e - s, hse_lt⟩).outV =
      if drop₂ then (C.nodes ⟨j₀.1 - 1, by omega⟩).outV else u₂ := by
    rw [closeNode_outV C hij hu₁ hu₂ ⟨e - s, hse_lt⟩ hk_lt]
    by_cases hd2 : drop₂
    · have hcond : ¬(e - s + 1 = e - s + 1 ∧ ¬drop₂) := fun ⟨_, h⟩ ↦ h hd2
      rw [ite_eq_right hcond, ite_eq_left hd2]
      congr 2; ext
      have he_eq : e = j₀.1 - 1 := by simp [e, closeEnd, hd2]
      change s + (e - s) = j₀.1 - 1
      omega
    · have hcond : e - s + 1 = e - s + 1 ∧ ¬drop₂ := ⟨rfl, hd2⟩
      rw [ite_eq_left hcond, ite_eq_right hd2]
  if hd2 : drop₂ then
    (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).copy
      (by rw [hlast, ite_eq_left hd2])
      (by
        have hj0_eq : (⟨(⟨j₀.1 - 1, by omega⟩ : Fin l).1 + 1, by simp; omega⟩ : Fin l) = j₀ :=
          Fin.ext (by simp; omega)
        rw [hj0_eq]
        simp only [drop₂, decide_eq_true_eq] at hd2
        exact hd2.symm)
  else
    Walk.nil.copy (by rw [hlast, ite_eq_right hd2]) rfl

private noncomputable def closeLeftTail [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    G.Walk u₁ (closeNode C hij hu₁ hu₂ ⟨0, Nat.zero_lt_succ _⟩).inV :=
  let drop₁ := decide (u₁ = (C.nodes i₀).outV)
  have h0_lt : closeStart i₀.1 drop₁ + 0 < l := by
    have := closeStart_le i₀.1 drop₁; have := j₀.2; change i₀.1 + 3 ≤ j₀.1 at hij; omega
  have hzero : (closeNode C hij hu₁ hu₂ ⟨0, Nat.zero_lt_succ _⟩).inV =
      if drop₁ then (C.nodes ⟨i₀.1 + 1, by omega⟩).inV else u₁ := by
    rw [closeNode_inV C hij hu₁ hu₂ ⟨0, Nat.zero_lt_succ _⟩ h0_lt]
    by_cases hd1 : drop₁
    · have hcond : ¬((0 : ℕ) = 0 ∧ ¬drop₁) := fun ⟨_, h⟩ ↦ h hd1
      rw [ite_eq_right hcond, ite_eq_left hd1]
      congr 2; ext
      have hd1' : decide (u₁ = (C.nodes i₀).outV) = true := hd1
      change closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 0 = i₀.1 + 1
      simp [closeStart, hd1']
    · have hcond : (0 : ℕ) = 0 ∧ ¬drop₁ := ⟨rfl, hd1⟩
      rw [ite_eq_left hcond, ite_eq_right hd1]
  if hd1 : drop₁ then
    (C.links i₀ (by omega)).copy
      (by simp only [drop₁, decide_eq_true_eq] at hd1; exact hd1.symm)
      (by rw [hzero, ite_eq_left hd1])
  else
    Walk.nil.copy rfl (by rw [hzero, ite_eq_right hd1])

private lemma closeRightHead_isPath [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    (closeRightHead C hij hu₁ hu₂).IsPath := by
  dsimp only [closeRightHead]
  split_ifs
  · simp only [Walk.isPath_copy]; exact C.links_isPath _ _
  · simp only [Walk.isPath_copy]; exact Walk.IsPath.nil

private lemma closeLeftTail_isPath [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    (closeLeftTail C hij hu₁ hu₂).IsPath := by
  dsimp only [closeLeftTail]
  split_ifs
  · simp only [Walk.isPath_copy]; exact C.links_isPath _ _
  · simp only [Walk.isPath_copy]; exact Walk.IsPath.nil

private lemma closeRightHead_dropLast [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    (closeRightHead C hij hu₁ hu₂).support.dropLast =
      if decide (u₂ = (C.nodes j₀).inV) then
        (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support.dropLast
      else [] := by
  dsimp only [closeRightHead]
  split_ifs with h
  · simp only [Walk.support_copy]
  · simp only [Walk.support_copy, Walk.support_nil, List.dropLast_singleton]

private lemma closeLeftTail_dropLast [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    (closeLeftTail C hij hu₁ hu₂).support.dropLast =
      if decide (u₁ = (C.nodes i₀).outV) then
        (C.links i₀ (by omega)).support.dropLast
      else [] := by
  dsimp only [closeLeftTail]
  split_ifs with h
  · simp only [Walk.support_copy]
  · simp only [Walk.support_copy, Walk.support_nil, List.dropLast_singleton]

private lemma closeRightHead_support [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    ∀ v ∈ (closeRightHead C hij hu₁ hu₂).support,
      v ∈ if decide (u₂ = (C.nodes j₀).inV) then
        (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support
      else [u₂] := by
  intro v hv
  dsimp only [closeRightHead] at hv
  split_ifs at hv ⊢
  · simpa using hv
  · simp only [Walk.support_copy, Walk.support_nil] at hv; exact hv

private lemma closeLeftTail_support [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support) :
    ∀ v ∈ (closeLeftTail C hij hu₁ hu₂).support,
      v ∈ if decide (u₁ = (C.nodes i₀).outV) then
        (C.links i₀ (by omega)).support
      else [u₁] := by
  intro v hv
  dsimp only [closeLeftTail] at hv
  split_ifs at hv ⊢
  · exact Walk.support_copy _ _ _ ▸ hv
  · simp only [Walk.support_copy, Walk.support_nil] at hv; exact hv

private noncomputable def closeClosingWalk [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂) :
    G.Walk (closeNode C hij hu₁ hu₂
      ⟨closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
        closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)), by
          have _hs := closeStart_le i₀.1 (decide (u₁ = (C.nodes i₀).outV))
          have _he := closeEnd_ge j₀.1 (decide (u₂ = (C.nodes j₀).inV))
          change i₀.1 + 3 ≤ j₀.1 at hij; omega⟩).outV
      (closeNode C hij hu₁ hu₂ ⟨0, Nat.zero_lt_succ _⟩).inV :=
  ((closeRightHead C hij hu₁ hu₂).append P.reverse).append (closeLeftTail C hij hu₁ hu₂)

private lemma closeClosingWalk_support_subset [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂) {v : V}
    (hv : v ∈ (closeClosingWalk C hij hu₁ hu₂ P).support) :
    v ∈ (closeRightHead C hij hu₁ hu₂).support ∨
      v ∈ P.reverse.support ∨ v ∈ (closeLeftTail C hij hu₁ hu₂).support := by
  have h1 : v ∈ ((closeRightHead C hij hu₁ hu₂).append P.reverse).support ∨
      v ∈ (closeLeftTail C hij hu₁ hu₂).support := by
    rw [closeClosingWalk, Walk.support_append_eq_support_dropLast_append] at hv
    rcases List.mem_append.mp hv with ha | hb
    · exact Or.inl (List.mem_of_mem_dropLast ha)
    · exact Or.inr hb
  rcases h1 with hrhp | hlt
  · rw [Walk.support_append_eq_support_dropLast_append] at hrhp
    rcases List.mem_append.mp hrhp with ha | hb
    · exact Or.inl (List.mem_of_mem_dropLast ha)
    · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hlt)

private noncomputable def closeLinks [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)) :
    G.Walk (closeNode C hij hu₁ hu₂ k).outV
      (closeNode C hij hu₁ hu₂ ⟨(k.1 + 1) %
        (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
          closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1),
        Nat.mod_lt _ (Nat.zero_lt_succ _)⟩).inV :=
  let drop₁ := decide (u₁ = (C.nodes i₀).outV)
  let drop₂ := decide (u₂ = (C.nodes j₀).inV)
  let s := closeStart i₀.1 drop₁
  let e := closeEnd j₀.1 drop₂
  let l' := e - s + 1
  have hs_le : s ≤ i₀.1 + 1 := closeStart_le i₀.1 drop₁
  have hs_ge : i₀.1 ≤ s := closeStart_ge i₀.1 drop₁
  have he_le : e ≤ j₀.1 := closeEnd_le j₀.1 drop₂
  have he_ge : j₀.1 - 1 ≤ e := closeEnd_ge j₀.1 drop₂
  have hij' : i₀.1 + 3 ≤ j₀.1 := hij
  have hk_lt_e : k.1 < e - s + 1 := k.2
  have hj_lt_l : j₀.1 < l := j₀.2
  have hk_lt_l : s + k.1 < l := by omega
  if hk : k.1 + 1 < l' then
    have hmid : (⟨s + k.1, hk_lt_l⟩ : Fin l).1 + 1 < l := by
      change s + k.1 + 1 < l; omega
    have hout : (closeNode C hij hu₁ hu₂ k).outV = (C.nodes ⟨s + k.1, hk_lt_l⟩).outV := by
      rw [closeNode_outV C hij hu₁ hu₂ k hk_lt_l]
      exact ite_eq_right (fun ⟨h, _⟩ ↦ Nat.ne_of_lt hk h)
    have hnxt_lt : s + (⟨k.1 + 1, hk⟩ : Fin l').1 < l := by
      change s + (k.1 + 1) < l; omega
    have hin : (C.nodes ⟨(⟨s + k.1, hk_lt_l⟩ : Fin l).1 + 1, hmid⟩).inV =
        (closeNode C hij hu₁ hu₂ ⟨(k.1 + 1) % l', Nat.mod_lt _ (Nat.zero_lt_succ _)⟩).inV := by
      have hidx : (⟨(k.1 + 1) % l', Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin l') = ⟨k.1 + 1, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hidx, closeNode_inV C hij hu₁ hu₂ ⟨k.1 + 1, hk⟩ hnxt_lt]
      have hne0 : ¬((⟨k.1 + 1, hk⟩ : Fin l').1 = 0 ∧ ¬decide (u₁ = (C.nodes i₀).outV)) := by
        simp
      rw [ite_eq_right hne0]; congr 2
    (C.links ⟨s + k.1, hk_lt_l⟩ hmid).copy hout.symm hin
  else
    have hkl : k = ⟨e - s, Nat.lt_succ_self (e - s)⟩ := Fin.ext (by
      have hk_lt : k.1 < l' := k.2; change k.1 = e - s; omega)
    have hnxt : (⟨(k.1 + 1) % l', Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin l') =
        ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by
      have hk_lt : k.1 < l' := k.2
      have hk1 : k.1 + 1 = l' := by omega
      change (k.1 + 1) % l' = 0
      rw [hk1, Nat.mod_self])
    (closeClosingWalk C hij hu₁ hu₂ P).copy
      (congrArg (fun x ↦ (closeNode C hij hu₁ hu₂ x).outV) hkl.symm)
      (congrArg (fun x ↦ (closeNode C hij hu₁ hu₂ x).inV) hnxt.symm)

private lemma closeLinks_dropLast_mid [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk : k.1 + 1 < closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)
    (hmid : closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 + 1 < l) :
    (closeLinks C hij hu₁ hu₂ P k).support.dropLast =
      (C.links ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1,
        lt_trans (Nat.lt_succ_self _) hmid⟩ hmid).support.dropLast := by
  dsimp only [closeLinks]; rw [dite_eq_left hk]; simp only [Walk.support_copy]

private lemma closeLinks_dropLast_last [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk : ¬(k.1 + 1 < closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)) :
    (closeLinks C hij hu₁ hu₂ P k).support.dropLast =
      (closeClosingWalk C hij hu₁ hu₂ P).support.dropLast := by
  dsimp only [closeLinks]; rw [dite_eq_right hk]; simp only [Walk.support_copy]

private lemma closeLinks_support_mid [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk : k.1 + 1 < closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)
    (hmid : closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 + 1 < l) :
    (closeLinks C hij hu₁ hu₂ P k).support =
      (C.links ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1,
        lt_trans (Nat.lt_succ_self _) hmid⟩ hmid).support := by
  dsimp only [closeLinks]; rw [dite_eq_left hk]; simp only [Walk.support_copy]

private lemma closeLinks_support_last [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂)
    (k : Fin (closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1))
    (hk : ¬(k.1 + 1 < closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)) :
    (closeLinks C hij hu₁ hu₂ P k).support =
      (closeClosingWalk C hij hu₁ hu₂ P).support := by
  dsimp only [closeLinks]; rw [dite_eq_right hk]; simp only [Walk.support_copy]

private lemma closeDisjointCycleSpine [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂)
    (hP_int : ∀ v ∈ P.support, v ∈ C.verts → v = u₁ ∨ v = u₂)
    (hP_rev_mem_ne : ∀ v ∈ P.reverse.support.dropLast, v ≠ u₁)
    (hu1_not_in_seg_gt : ∀ m : Fin l, i₀.1 < m.1 → ¬decide (u₁ = (C.nodes i₀).outV) →
      u₁ ∉ chainSegList C m)
    (hu1_ne_outV_ge : ∀ m : Fin l, i₀.1 < m.1 → u₁ ≠ (C.nodes m).outV)
    (hu2_not_in_seg_lt : ∀ m : Fin l, m.1 < j₀.1 → u₂ ∉ chainSegList C m)
    (hu2_ne_inV_lt : ∀ m : Fin l, m.1 < j₀.1 → u₂ ≠ (C.nodes m).inV)
    (hverts_sub_C : ∀ (k : Fin l) {v : V}, v ∈ (C.nodes k).cycle.support → v ∈ C.verts)
    {l' : ℕ} (hl' : l' = closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)
    (nodes' : Fin l' → CycleNode G)
    (links' : (k : Fin l') → G.Walk (nodes' k).outV
      (nodes' ⟨(k.1 + 1) % l', Nat.mod_lt _ (by omega)⟩).inV)
    (hk_lt_l : ∀ k : Fin l', closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 < l)
    (hk_mid_lt : ∀ {k : Fin l'}, k.1 + 1 < l' →
      (⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt_l k⟩ : Fin l).1 + 1 < l)
    (hnodes'_inV_eq : ∀ k : Fin l', (nodes' k).inV =
      if k.1 = 0 ∧ ¬decide (u₁ = (C.nodes i₀).outV) then u₁
      else (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt_l k⟩).inV)
    (hnodes'_outV_eq : ∀ k : Fin l', (nodes' k).outV =
      if k.1 + 1 = l' ∧ ¬decide (u₂ = (C.nodes j₀).inV) then u₂
      else (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt_l k⟩).outV)
    (hnodes'_mem_supp : ∀ k : Fin l', ∀ v, v ∈ (nodes' k).cycle.support ↔
      v ∈ (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1,
        hk_lt_l k⟩).cycle.support)
    (hlinks'_dl_mid : ∀ (k : Fin l') (hk : k.1 + 1 < l'), (links' k).support.dropLast =
      (C.links ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt_l k⟩
        (hk_mid_lt hk)).support.dropLast)
    (hlinks'_dl_last : ∀ (k : Fin l'), ¬(k.1 + 1 < l') → ∀ v ∈ (links' k).support.dropLast,
      (decide (u₂ = (C.nodes j₀).inV) = true ∧
        v ∈ (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support.dropLast) ∨
      v ∈ P.reverse.support.dropLast ∨
      (decide (u₁ = (C.nodes i₀).outV) = true ∧
        v ∈ (C.links i₀ (by omega)).support.dropLast)) :
    ∀ k : Fin l', ∀ v ∈ (nodes' k).cycle.support,
      v ∈ (List.flatten (List.ofFn fun m : Fin l' ↦
        (nodes' m).inV :: (links' m).support.dropLast)) →
      v = (nodes' k).inV ∨ v = (nodes' k).outV := by
  intro k v hv_cyc hv_sp
  let drop₁ := decide (u₁ = (C.nodes i₀).outV)
  let drop₂ := decide (u₂ = (C.nodes j₀).inV)
  let startNat := closeStart i₀.1 drop₁
  let endNat := closeEnd j₀.1 drop₂
  have hstart_ge : i₀.1 ≤ startNat := closeStart_ge i₀.1 drop₁
  have hstart_le : startNat ≤ i₀.1 + 1 := closeStart_le i₀.1 drop₁
  have hend_ge : j₀.1 - 1 ≤ endNat := closeEnd_ge j₀.1 drop₂
  have hend_le : endNat ≤ j₀.1 := closeEnd_le j₀.1 drop₂
  change i₀.1 + 3 ≤ j₀.1 at hij
  have hv_cyc_C : v ∈ (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).cycle.support :=
    (hnodes'_mem_supp k v).mp hv_cyc
  rw [List.mem_flatten] at hv_sp
  obtain ⟨_, hmem_fn, hv_seg⟩ := hv_sp
  rw [List.mem_ofFn] at hmem_fn
  obtain ⟨m, rfl⟩ := hmem_fn
  have hspC : ∀ {j : Fin l} {x : V}, x ∈ chainSegList C j →
      x ∈ (List.flatten (List.ofFn fun r : Fin l ↦
        (C.nodes r).inV ::
          if hr : r.1 + 1 < l then (C.links r hr).support.dropLast else [(C.nodes r).outV])) :=
    fun h ↦ spine_mem_seg C _ h
  have hv_in_C_or_P : v ∈ (List.flatten (List.ofFn fun r : Fin l ↦
        (C.nodes r).inV ::
          if hr : r.1 + 1 < l then (C.links r hr).support.dropLast else [(C.nodes r).outV])) ∨
      (m.1 = 0 ∧ ¬drop₁ ∧ v = u₁) ∨ (¬(m.1 + 1 < l') ∧ v ∈ P.reverse.support.dropLast) := by
    rcases List.mem_cons.mp hv_seg with hv_m_in | hm_lk
    · rw [hv_m_in, hnodes'_inV_eq m]
      by_cases h1 : m.1 = 0 ∧ ¬drop₁
      · rw [ite_eq_left h1]; exact Or.inr (Or.inl ⟨h1.1, h1.2, rfl⟩)
      · rw [ite_eq_right h1]; exact Or.inl (hspC (mem_chainSegList_inV C _))
    · by_cases hm_mid : m.1 + 1 < l'
      · rw [hlinks'_dl_mid m hm_mid] at hm_lk
        exact Or.inl (hspC (mem_chainSegList_of_link C _ (hk_mid_lt hm_mid) hm_lk))
      · rcases hlinks'_dl_last m hm_mid v hm_lk with ⟨_, h2⟩ | hP_mem | ⟨_, h1⟩
        · exact Or.inl (hspC
            (mem_chainSegList_of_link C ⟨j₀.1 - 1, by omega⟩ (by simp; omega) h2))
        · exact Or.inr (Or.inr ⟨hm_mid, hP_mem⟩)
        · exact Or.inl (hspC (mem_chainSegList_of_link C i₀ (by omega) h1))
  rcases hv_in_C_or_P with hv_spC | ⟨_, hnd1, hv_u1⟩ | ⟨_, hP_mem⟩
  · rcases C.disjoint_cycle_spine ⟨startNat + k.1, hk_lt_l k⟩ v hv_cyc_C hv_spC with
        h_in | h_out
    · by_cases hk1 : k.1 = 0 ∧ ¬drop₁
      · have h1f : drop₁ = false := Bool.eq_false_iff.mpr hk1.2
        have hid : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = i₀ := Fin.ext (by
          simp [startNat, closeStart, h1f, hk1.1])
        have h_in' : v = (C.nodes i₀).inV := h_in.trans (congrArg (fun x ↦ (C.nodes x).inV) hid)
        rcases List.mem_cons.mp hv_seg with hv_m_in | hm_lk
        · have hm_in' : (nodes' m).inV = (C.nodes i₀).inV := hv_m_in.symm.trans h_in'
          rw [hnodes'_inV_eq m] at hm_in'
          by_cases h1 : m.1 = 0 ∧ ¬drop₁
          · rw [ite_eq_left h1] at hm_in'
            left; rw [hnodes'_inV_eq k, ite_eq_left hk1, h_in', hm_in']
          · rw [ite_eq_right h1] at hm_in'
            exfalso
            have hm_le : m.1 = 0 := by
              by_contra hm_ne0
              have hs : startNat = i₀.1 := by simp [startNat, closeStart, h1f]
              have hlt_m : i₀.1 < (⟨startNat + m.1, hk_lt_l m⟩ : Fin l).1 := by
                change i₀.1 < startNat + m.1; omega
              have hmem_m : (C.nodes i₀).inV ∈ chainSegList C ⟨startNat + m.1, hk_lt_l m⟩ := by
                rw [← hm_in']; exact mem_chainSegList_inV C _
              exact segList_disjoint C hlt_m (mem_chainSegList_inV C i₀) hmem_m
            exact h1 ⟨hm_le, hk1.2⟩
        · exfalso
          by_cases hm_mid : m.1 + 1 < l'
          · rw [hlinks'_dl_mid m hm_mid] at hm_lk
            have hmem_seg : (C.nodes i₀).inV ∈ chainSegList C ⟨startNat + m.1, hk_lt_l m⟩ :=
              mem_chainSegList_of_link C _ (hk_mid_lt hm_mid) (h_in' ▸ hm_lk)
            by_cases hm0 : m.1 = 0
            · have hid_m : (⟨startNat + m.1, hk_lt_l m⟩ : Fin l) = i₀ := Fin.ext (by
                simp [startNat, closeStart, h1f, hm0])
              have hm_lk' : (C.nodes i₀).inV ∈ (C.links i₀ (by omega)).support.dropLast := by
                have : ∀ (a b : Fin l) (ha : a.1 + 1 < l) (hb : b.1 + 1 < l), a = b →
                    (C.links a ha).support.dropLast = (C.links b hb).support.dropLast := by
                  rintro a _ ha hb rfl; rfl
                rw [← this _ _ (hk_mid_lt hm_mid) (by omega) hid_m]
                exact h_in' ▸ hm_lk
              have hnd_i0 := segList_nodup C i₀
              simp only [chainSegList, show i₀.1 + 1 < l by omega, ↓reduceDIte,
                List.nodup_cons] at hnd_i0
              exact hnd_i0.1 hm_lk'
            · exact segList_disjoint C (by simp [startNat, closeStart, h1f]; omega)
                (mem_chainSegList_inV C i₀) hmem_seg
          · rcases hlinks'_dl_last m hm_mid _ hm_lk with ⟨_, h2⟩ | hP_mem | ⟨hd1, _⟩
            · exact segList_disjoint C (by simp; omega) (h_in' ▸ mem_chainSegList_inV C i₀)
                (mem_chainSegList_of_link C ⟨j₀.1 - 1, by omega⟩ (by simp; omega) h2)
            · have hvP : (C.nodes i₀).inV ∈ P.support := by
                have hmem_Pr : (C.nodes i₀).inV ∈ P.reverse.support :=
                  List.mem_of_mem_dropLast (h_in' ▸ hP_mem)
                simpa using hmem_Pr
              have hvC : (C.nodes i₀).inV ∈ C.verts :=
                hverts_sub_C i₀ (C.nodes i₀).cycle.start_mem_support
              rcases hP_int _ hvP hvC with h_u1 | h_u2
              · exact hP_rev_mem_ne (C.nodes i₀).inV (h_in' ▸ hP_mem) h_u1
              · exact hu2_not_in_seg_lt i₀ (by omega) (h_u2 ▸ mem_chainSegList_inV C i₀)
            · exact absurd hd1 hk1.2
      · left; rw [hnodes'_inV_eq k, ite_eq_right hk1, h_in]
    · by_cases hk2 : k.1 + 1 = l' ∧ ¬drop₂
      · have h2f : drop₂ = false := Bool.eq_false_iff.mpr hk2.2
        have hl'_eq : l' = endNat - startNat + 1 := hl'
        have hend_j0 : endNat = j₀.1 := by simp [endNat, closeEnd, h2f]
        have hk_eq : k.1 + 1 = j₀.1 - startNat + 1 := by
          have := hk2.1.trans hl'_eq; rwa [hend_j0] at this
        have hid : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = j₀ := Fin.ext (by
          change startNat + k.1 = j₀.1; omega)
        have h_out' : v = (C.nodes j₀).outV :=
          h_out.trans (congrArg (fun x ↦ (C.nodes x).outV) hid)
        rcases List.mem_cons.mp hv_seg with rfl | hm_lk
        · exfalso
          rw [hnodes'_inV_eq m] at h_out'
          by_cases h1 : m.1 = 0 ∧ ¬drop₁
          · rw [ite_eq_left h1] at h_out'
            exact hu1_ne_outV_ge j₀ (by omega) h_out'
          · rw [ite_eq_right h1] at h_out'
            by_cases hm_eq : m.1 = l' - 1
            · have hid_m : (⟨startNat + m.1, hk_lt_l m⟩ : Fin l) = j₀ := Fin.ext (by
                have hm_eq' : m.1 = j₀.1 - startNat := by omega
                change startNat + m.1 = j₀.1; omega)
              have h_eq_inV : (C.nodes ⟨startNat + m.1, hk_lt_l m⟩).inV = (C.nodes j₀).inV :=
                congrArg (fun x ↦ (C.nodes x).inV) hid_m
              exact (C.nodes j₀).ne (h_eq_inV.symm.trans h_out')
            · have hm_lt_l' : m.1 < l' := m.2
              have hlt_m : (⟨startNat + m.1, hk_lt_l m⟩ : Fin l).1 < j₀.1 := by
                change startNat + m.1 < j₀.1; omega
              rcases outV_mem_seg_or_next C j₀ with hj_seg | ⟨hj, hj_eq⟩
              · exact segList_disjoint C hlt_m (mem_chainSegList_inV C _) (h_out' ▸ hj_seg)
              · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, hj⟩ := by
                  rw [hj_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, hj⟩
                exact segList_disjoint C (by change startNat + m.1 < j₀.1 + 1; omega)
                  (mem_chainSegList_inV C _) (h_out' ▸ hj_mem)
        · by_cases hm_mid : m.1 + 1 < l'
          · exfalso
            rw [hlinks'_dl_mid m hm_mid] at hm_lk
            have hlt_m : (⟨startNat + m.1, hk_lt_l m⟩ : Fin l).1 < j₀.1 := by
              change startNat + m.1 < j₀.1; omega
            have hmem_m : v ∈ chainSegList C ⟨startNat + m.1, hk_lt_l m⟩ :=
              mem_chainSegList_of_link C _ (hk_mid_lt hm_mid) hm_lk
            rcases outV_mem_seg_or_next C j₀ with hj_seg | ⟨hj, hj_eq⟩
            · exact segList_disjoint C hlt_m hmem_m (h_out' ▸ hj_seg)
            · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, hj⟩ := by
                rw [hj_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, hj⟩
              exact segList_disjoint C (by change startNat + m.1 < j₀.1 + 1; omega)
                hmem_m (h_out' ▸ hj_mem)
          · rcases hlinks'_dl_last m hm_mid v hm_lk with ⟨hd2, _⟩ | hP_mem | ⟨_, h1⟩
            · exact absurd hd2 hk2.2
            · have hvP : v ∈ P.support := by simpa using List.mem_of_mem_dropLast hP_mem
              have hvC : v ∈ C.verts := hverts_sub_C j₀ (h_out' ▸ (C.nodes j₀).outV_mem)
              rcases hP_int v hvP hvC with h_u1 | h_u2
              · exact absurd (h_u1.symm.trans h_out') (hu1_ne_outV_ge j₀ (by omega))
              · exact Or.inr (by rw [hnodes'_outV_eq k, ite_eq_left hk2]; exact h_u2)
            · exfalso
              have hmem_i0 : v ∈ chainSegList C i₀ :=
                mem_chainSegList_of_link C i₀ (by omega) h1
              rcases outV_mem_seg_or_next C j₀ with hj_seg | ⟨hj, hj_eq⟩
              · exact segList_disjoint C (by omega) hmem_i0 (h_out' ▸ hj_seg)
              · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, hj⟩ := by
                  rw [hj_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, hj⟩
                exact segList_disjoint C (by change i₀.1 < j₀.1 + 1; omega)
                  hmem_i0 (h_out' ▸ hj_mem)
      · right; rw [hnodes'_outV_eq k, ite_eq_right hk2, h_out]
  · have hnd1f : drop₁ = false := Bool.eq_false_iff.mpr hnd1
    have hs_eq : startNat = i₀.1 := by simp [startNat, closeStart, hnd1f]
    have hk0 : k.1 = 0 := by
      by_contra hk_ne0
      have hlt_k : i₀.1 < (⟨startNat + k.1, hk_lt_l k⟩ : Fin l).1 := by
        change i₀.1 < startNat + k.1; omega
      rcases C.disjoint_cycles i₀ ⟨startNat + k.1, hk_lt_l k⟩
          (Fin.ne_of_lt (by exact hlt_k)) u₁ hu₁ (hv_u1 ▸ hv_cyc_C) with ⟨_, h_k⟩
      rcases h_k with h_in | h_out
      · exact hu1_not_in_seg_gt ⟨startNat + k.1, hk_lt_l k⟩ hlt_k hnd1
          (h_in ▸ mem_chainSegList_inV C _)
      · exact hu1_ne_outV_ge ⟨startNat + k.1, hk_lt_l k⟩ hlt_k h_out
    have hk_eq0 : k.1 = 0 ∧ ¬drop₁ := ⟨hk0, hnd1⟩
    left; rw [hnodes'_inV_eq k, ite_eq_left hk_eq0, hv_u1]
  · have hvP : v ∈ P.support := by simpa using List.mem_of_mem_dropLast hP_mem
    have hvC : v ∈ C.verts := hverts_sub_C _ hv_cyc_C
    rcases hP_int v hvP hvC with h_u1 | h_u2
    · exact absurd hP_mem (fun hm ↦ hP_rev_mem_ne v hm h_u1)
    · by_cases hk_last : k.1 + 1 = l'
      · by_cases hd2 : drop₂
        · have hid : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = ⟨j₀.1 - 1, by omega⟩ := Fin.ext (by
            have hk_eq : k.1 + 1 = endNat - startNat + 1 := hk_last.trans hl'
            simp only [endNat, closeEnd, hd2, ↓reduceIte] at hk_eq
            change startNat + k.1 = j₀.1 - 1; omega)
          have hv_cyc_prev : u₂ ∈ (C.nodes ⟨j₀.1 - 1, by omega⟩).cycle.support := by
            have : ∀ a b : Fin l, a = b →
                (u₂ ∈ (C.nodes a).cycle.support ↔ u₂ ∈ (C.nodes b).cycle.support) := by
              rintro a _ rfl; rfl
            exact (this _ _ hid).mp (h_u2 ▸ hv_cyc_C)
          have hlt_j : (⟨j₀.1 - 1, by omega⟩ : Fin l).1 < j₀.1 := by
            change j₀.1 - 1 < j₀.1; omega
          rcases C.disjoint_cycles ⟨j₀.1 - 1, by omega⟩ j₀ (Fin.ne_of_lt (by exact hlt_j))
              u₂ hv_cyc_prev hu₂ with ⟨h_k, _⟩
          rcases h_k with h_in | h_out
          · exact absurd h_in (hu2_ne_inV_lt _ hlt_j)
          · have h_out_k : (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).outV = u₂ := by
              have := congrArg (fun x ↦ (C.nodes x).outV) hid
              exact this.trans h_out.symm
            right
            rw [hnodes'_outV_eq k, ite_eq_right (fun ⟨_, h⟩ ↦ absurd hd2 h), h_out_k, h_u2]
        · have hk_l2 : k.1 + 1 = l' ∧ ¬drop₂ := ⟨hk_last, hd2⟩
          right; rw [hnodes'_outV_eq k, ite_eq_left hk_l2, h_u2]
      · exfalso
        have hl'_eq : l' = endNat - startNat + 1 := hl'
        have hk_ne : k.1 + 1 ≠ endNat - startNat + 1 := fun h ↦ hk_last (h.trans hl'_eq.symm)
        have hk_lt_l' : k.1 < endNat - startNat + 1 := hl'_eq ▸ k.2
        have hlt_k : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l).1 < j₀.1 := by
          change startNat + k.1 < j₀.1; omega
        rcases C.disjoint_cycles ⟨startNat + k.1, hk_lt_l k⟩ j₀
            (Fin.ne_of_lt (by exact hlt_k)) u₂ (h_u2 ▸ hv_cyc_C) hu₂ with ⟨h_k, _⟩
        rcases h_k with h_in | h_out
        · exact hu2_ne_inV_lt _ hlt_k h_in
        · rcases outV_mem_seg_of_lt C (by omega :
              (⟨startNat + k.1, hk_lt_l k⟩ : Fin l).1 + 1 ≤ j₀.1) with hm_seg | hm_eq
          · exact hu2_not_in_seg_lt _ hlt_k (h_out ▸ hm_seg)
          · by_cases heq_j : startNat + k.1 + 1 = j₀.1
            · have heq_f : (⟨startNat + k.1 + 1, by have := j₀.2; omega⟩ : Fin l) = j₀ :=
                Fin.ext heq_j
              have hm_eq' : (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).outV = (C.nodes j₀).inV :=
                hm_eq.trans (congrArg (fun x ↦ (C.nodes x).inV) heq_f)
              have hd2 : drop₂ := by
                simp only [drop₂, decide_eq_true_eq]
                exact h_out.trans hm_eq'
              have hend_j : endNat = j₀.1 - 1 := by simp [endNat, closeEnd, hd2]
              omega
            · have hlt1 : startNat + k.1 + 1 < j₀.1 := by simp at hlt_k; omega
              have hlt1_l : startNat + k.1 + 1 < l := lt_trans hlt1 j₀.2
              exact hu2_ne_inV_lt ⟨startNat + k.1 + 1, hlt1_l⟩ hlt1 (h_out.trans hm_eq)

private lemma closeDisjointCycles [DecidableEq V] {G : SimpleGraph V} {l : ℕ}
    (C : Chain G l) {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (_hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (_hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    {l' : ℕ} (hl' : l' = closeEnd j₀.1 (decide (u₂ = (C.nodes j₀).inV)) -
      closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + 1)
    (nodes' : Fin l' → CycleNode G)
    (hk_lt_l : ∀ k : Fin l', closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1 < l)
    (hnodes'_inV_eq : ∀ k : Fin l', (nodes' k).inV =
      if k.1 = 0 ∧ ¬decide (u₁ = (C.nodes i₀).outV) then u₁
      else (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt_l k⟩).inV)
    (hnodes'_outV_eq : ∀ k : Fin l', (nodes' k).outV =
      if k.1 + 1 = l' ∧ ¬decide (u₂ = (C.nodes j₀).inV) then u₂
      else (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1, hk_lt_l k⟩).outV)
    (hnodes'_mem_supp : ∀ k : Fin l', ∀ v, v ∈ (nodes' k).cycle.support ↔
      v ∈ (C.nodes ⟨closeStart i₀.1 (decide (u₁ = (C.nodes i₀).outV)) + k.1,
        hk_lt_l k⟩).cycle.support) :
    ∀ a b : Fin l', a ≠ b → ∀ v ∈ (nodes' a).cycle.support,
      v ∈ (nodes' b).cycle.support →
      (v = (nodes' a).inV ∨ v = (nodes' a).outV) ∧
      (v = (nodes' b).inV ∨ v = (nodes' b).outV) := by
  intro a b hab v hva hvb
  let drop₁ := decide (u₁ = (C.nodes i₀).outV)
  let drop₂ := decide (u₂ = (C.nodes j₀).inV)
  let startNat := closeStart i₀.1 drop₁
  let endNat := closeEnd j₀.1 drop₂
  have hstart_ge : i₀.1 ≤ startNat := closeStart_ge i₀.1 drop₁
  have hstart_le : startNat ≤ i₀.1 + 1 := closeStart_le i₀.1 drop₁
  have hend_ge : j₀.1 - 1 ≤ endNat := closeEnd_ge j₀.1 drop₂
  have hend_le : endNat ≤ j₀.1 := closeEnd_le j₀.1 drop₂
  change i₀.1 + 3 ≤ j₀.1 at hij
  have hva_C : v ∈ (C.nodes ⟨startNat + a.1, hk_lt_l a⟩).cycle.support :=
    (hnodes'_mem_supp a v).mp hva
  have hvb_C : v ∈ (C.nodes ⟨startNat + b.1, hk_lt_l b⟩).cycle.support :=
    (hnodes'_mem_supp b v).mp hvb
  have hab_C : (⟨startNat + a.1, hk_lt_l a⟩ : Fin l) ≠ ⟨startNat + b.1, hk_lt_l b⟩ :=
    fun h ↦ hab (Fin.ext (by have := Fin.ext_iff.mp h; dsimp only at this; omega))
  have hc := C.disjoint_cycles _ _ hab_C v hva_C hvb_C
  have hconv : ∀ (k k' : Fin l') (hk' : k ≠ k')
      (hv_k : v ∈ (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).cycle.support)
      (hv_k' : v ∈ (C.nodes ⟨startNat + k'.1, hk_lt_l k'⟩).cycle.support),
      v = (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV ∨
      v = (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).outV →
      v = (nodes' k).inV ∨ v = (nodes' k).outV := by
    intro k k' hk' hv_k hv_k' hvo
    have h_ne_k : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) ≠ ⟨startNat + k'.1, hk_lt_l k'⟩ :=
      fun h ↦ hk' (Fin.ext (by have := Fin.ext_iff.mp h; dsimp only at this; omega))
    have h_other := (C.disjoint_cycles _ _ h_ne_k v hv_k hv_k').2
    rcases hvo with h_in | h_out
    · by_cases hk1 : k.1 = 0 ∧ ¬drop₁
      · exfalso
        have h1f : drop₁ = false := Bool.eq_false_iff.mpr hk1.2
        have hid : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = i₀ := Fin.ext (by
          simp [startNat, closeStart, h1f, hk1.1])
        have h_in' : v = (C.nodes i₀).inV := h_in.trans (congrArg (fun x ↦ (C.nodes x).inV) hid)
        have hstart_i0 : startNat = i₀.1 := by simp [startNat, closeStart, h1f]
        have hk'_ne0 : k'.1 ≠ 0 := fun h0 ↦ hk' (Fin.ext (by omega))
        have hlt_k' : i₀.1 < (⟨startNat + k'.1, hk_lt_l k'⟩ : Fin l).1 := by
          change i₀.1 < startNat + k'.1; omega
        rcases h_other with h_in'2 | h_out'2
        · exact segList_disjoint C hlt_k' (h_in' ▸ mem_chainSegList_inV C i₀)
            (h_in'2 ▸ mem_chainSegList_inV C _)
        · rcases outV_mem_seg_or_next C ⟨startNat + k'.1, hk_lt_l k'⟩ with
              h_seg | ⟨h_lt, h_eq⟩
          · exact segList_disjoint C hlt_k' (h_in' ▸ mem_chainSegList_inV C i₀)
              (h_out'2 ▸ h_seg)
          · have hk'_mem : (C.nodes ⟨startNat + k'.1, hk_lt_l k'⟩).outV ∈
                chainSegList C ⟨startNat + k'.1 + 1, h_lt⟩ := by
              rw [h_eq]; exact mem_chainSegList_inV C ⟨startNat + k'.1 + 1, h_lt⟩
            exact segList_disjoint C (by change i₀.1 < startNat + k'.1 + 1; omega)
              (h_in' ▸ mem_chainSegList_inV C i₀) (h_out'2 ▸ hk'_mem)
      · left; rw [hnodes'_inV_eq k, ite_eq_right hk1, h_in]
    · by_cases hk2 : k.1 + 1 = l' ∧ ¬drop₂
      · exfalso
        have h2f : drop₂ = false := Bool.eq_false_iff.mpr hk2.2
        have hl'_eq : l' = endNat - startNat + 1 := hl'
        have hk_eq : k.1 + 1 = endNat - startNat + 1 := hk2.1.trans hl'_eq
        have hend_j0 : endNat = j₀.1 := by simp [endNat, closeEnd, h2f]
        have hid : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = j₀ := Fin.ext (by
          simp only [hend_j0] at hk_eq; change startNat + k.1 = j₀.1; omega)
        have h_out' : v = (C.nodes j₀).outV :=
          h_out.trans (congrArg (fun x ↦ (C.nodes x).outV) hid)
        have hk'_ne : k'.1 + 1 ≠ l' := fun heq ↦ hk' (Fin.ext (by omega))
        have hk'_lt_l' : k'.1 < l' := k'.2
        have hlt_k' : (⟨startNat + k'.1, hk_lt_l k'⟩ : Fin l).1 < j₀.1 := by
          change startNat + k'.1 < j₀.1; omega
        rcases h_other with h_in'2 | h_out'2
        · rcases outV_mem_seg_or_next C j₀ with h_seg | ⟨h_lt, h_eq⟩
          · exact segList_disjoint C hlt_k' (h_in'2 ▸ mem_chainSegList_inV C _)
              (h_out' ▸ h_seg)
          · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, h_lt⟩ := by
              rw [h_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, h_lt⟩
            exact segList_disjoint C (by change startNat + k'.1 < j₀.1 + 1; omega)
              (h_in'2 ▸ mem_chainSegList_inV C _) (h_out' ▸ hj_mem)
        · rcases outV_mem_seg_of_lt C (by omega :
              (⟨startNat + k'.1, hk_lt_l k'⟩ : Fin l).1 + 1 ≤ j₀.1) with hk'_seg | hk'_next
          · rcases outV_mem_seg_or_next C j₀ with h_seg | ⟨h_lt, h_eq⟩
            · exact segList_disjoint C hlt_k' (h_out'2 ▸ hk'_seg) (h_out' ▸ h_seg)
            · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, h_lt⟩ := by
                rw [h_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, h_lt⟩
              exact segList_disjoint C (by change startNat + k'.1 < j₀.1 + 1; omega)
                (h_out'2 ▸ hk'_seg) (h_out' ▸ hj_mem)
          · by_cases heq_j : startNat + k'.1 + 1 = j₀.1
            · have heq_f : (⟨startNat + k'.1 + 1, by have := j₀.2; omega⟩ : Fin l) = j₀ :=
                Fin.ext heq_j
              have hk'_next' : (C.nodes ⟨startNat + k'.1, hk_lt_l k'⟩).outV =
                  (C.nodes j₀).inV :=
                hk'_next.trans (congrArg (fun x ↦ (C.nodes x).inV) heq_f)
              exact (C.nodes j₀).ne ((h_out'.symm.trans (h_out'2.trans hk'_next')).symm)
            · have hk'_lt_j : startNat + k'.1 + 1 < j₀.1 := by simp at hlt_k'; omega
              have hk'_lt1 : startNat + k'.1 + 1 < l := lt_trans hk'_lt_j j₀.2
              have hk'_mem : (C.nodes ⟨startNat + k'.1, hk_lt_l k'⟩).outV ∈
                  chainSegList C ⟨startNat + k'.1 + 1, hk'_lt1⟩ := by
                rw [hk'_next]; exact mem_chainSegList_inV C ⟨startNat + k'.1 + 1, hk'_lt1⟩
              rcases outV_mem_seg_or_next C j₀ with h_seg | ⟨h_lt, h_eq⟩
              · exact segList_disjoint C (by change startNat + k'.1 + 1 < j₀.1; omega)
                  (h_out'2 ▸ hk'_mem) (h_out' ▸ h_seg)
              · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, h_lt⟩ := by
                  rw [h_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, h_lt⟩
                exact segList_disjoint C (by change startNat + k'.1 + 1 < j₀.1 + 1; omega)
                  (h_out'2 ▸ hk'_mem) (h_out' ▸ hj_mem)
      · right; rw [hnodes'_outV_eq k, ite_eq_right hk2, h_out]
  exact ⟨hconv a b hab hva_C hvb_C hc.1, hconv b a hab.symm hvb_C hva_C hc.2⟩

namespace Chain

/-- Closing a chain `C` between `nodes i₀` and `nodes j₀` (`i₀ + 3 ≤ j₀`) using a path `P`
from `u₁ ∈ (nodes i₀).cycle.support` to `u₂ ∈ (nodes j₀).cycle.support` whose internal vertices
avoid all cycle nodes and links in the chain:
- if `u₁ ≠ (nodes i₀).outV`, `(nodes i₀)` is kept with entry `u₁` and exit `(nodes i₀).outV`;
  otherwise `(nodes i₀)` is dropped and `P` absorbs `links i₀`;
- if `u₂ ≠ (nodes j₀).inV`, `(nodes j₀)` is kept with entry `(nodes j₀).inV` and exit `u₂`;
  otherwise `(nodes j₀)` is dropped and `P` absorbs `links (j₀ - 1)`.
The resulting `Wheel G l'` satisfies `j₀ - i₀ - 1 ≤ l'` and
`W.verts ⊆ C.verts ∪ P.support.toFinset`. -/
noncomputable def closeToWheel [DecidableEq V] {G : SimpleGraph V} {l : ℕ} (C : Chain G l)
    {i₀ j₀ : Fin l} (hij : i₀.1 + 3 ≤ j₀.1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ (C.nodes i₀).cycle.support) (hu₂ : u₂ ∈ (C.nodes j₀).cycle.support)
    (P : G.Walk u₁ u₂) (hP : P.IsPath)
    (hP_avoid : ∀ v ∈ P.support, v ∉ C.verts ∨ v = u₁ ∨ v = u₂) :
    Σ l' : ℕ, { W : Wheel G l' // j₀.1 - i₀.1 - 1 ≤ l' ∧
      W.verts ⊆ C.verts ∪ P.support.toFinset } := by
  classical
  let drop₁ : Bool := decide (u₁ = (C.nodes i₀).outV)
  let drop₂ : Bool := decide (u₂ = (C.nodes j₀).inV)
  let startNat : ℕ := closeStart i₀.1 drop₁
  let endNat : ℕ := closeEnd j₀.1 drop₂
  have hstart_ge : i₀.1 ≤ startNat := closeStart_ge i₀.1 drop₁
  have hstart_le : startNat ≤ i₀.1 + 1 := closeStart_le i₀.1 drop₁
  have hend_ge : j₀.1 - 1 ≤ endNat := closeEnd_ge j₀.1 drop₂
  have hend_le : endNat ≤ j₀.1 := closeEnd_le j₀.1 drop₂
  change i₀.1 + 3 ≤ j₀.1 at hij
  have hse : startNat < endNat := by omega
  let l' : ℕ := endNat - startNat + 1
  have hl'2 : 2 ≤ l' := by dsimp [l']; omega
  have hl'0 : 0 < l' := by omega
  have hk_lt_l : ∀ k : Fin l', startNat + k.1 < l := fun k ↦ by
    have hk_lt : k.1 < l' := k.2
    have hj_lt : j₀.1 < l := j₀.2
    dsimp [l'] at hk_lt; omega
  let nodes' : Fin l' → CycleNode G := closeNode C hij hu₁ hu₂
  have hnodes'_inV_eq : ∀ k : Fin l',
      (nodes' k).inV =
        if k.1 = 0 ∧ ¬drop₁ then u₁ else (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV :=
    fun k ↦ closeNode_inV C hij hu₁ hu₂ k (hk_lt_l k)
  have hnodes'_outV_eq : ∀ k : Fin l',
      (nodes' k).outV =
        if k.1 + 1 = l' ∧ ¬drop₂ then u₂ else (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).outV :=
    fun k ↦ closeNode_outV C hij hu₁ hu₂ k (hk_lt_l k)
  have hnodes'_mem_supp : ∀ k : Fin l', ∀ v,
      v ∈ (nodes' k).cycle.support ↔ v ∈ (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).cycle.support :=
    fun k v ↦ mem_support_closeNode_iff C hij hu₁ hu₂ k (hk_lt_l k) v
  have hnodes'_outV_mid : ∀ k : Fin l', k.1 + 1 < l' →
      (nodes' k).outV = (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).outV := by
    intro k hk
    rw [hnodes'_outV_eq, ite_eq_right (fun ⟨h, _⟩ ↦ absurd h (Nat.ne_of_lt hk))]
  have hnodes'_inV_succ : ∀ k : Fin l', ∀ hk : k.1 + 1 < l',
      (nodes' ⟨k.1 + 1, hk⟩).inV = (C.nodes ⟨startNat + k.1 + 1, by
        have := hk_lt_l ⟨k.1 + 1, hk⟩; simp at this; omega⟩).inV := by
    intro k hk
    rw [hnodes'_inV_eq, ite_eq_right (fun ⟨h, _⟩ ↦ by simp at h)]
    have heq : (⟨startNat + (⟨k.1 + 1, hk⟩ : Fin l').1, hk_lt_l ⟨k.1 + 1, hk⟩⟩ : Fin l) =
        ⟨startNat + k.1 + 1, by
          have := hk_lt_l ⟨k.1 + 1, hk⟩; simp at this; omega⟩ := by
      ext; simp [Nat.add_assoc]
    rw [heq]
  have hnodes'_inV_zero : (nodes' ⟨0, hl'0⟩).inV =
      if drop₁ then (C.nodes ⟨i₀.1 + 1, by omega⟩).inV else u₁ := by
    rw [hnodes'_inV_eq]
    by_cases hd1 : drop₁
    · simp only [hd1, ↓reduceIte, startNat, closeStart, Nat.add_zero]
      rw [ite_eq_right (fun h ↦ absurd hd1 (by simpa using h.2))]
    · have hd1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
      simp [hd1f]
  have hnodes'_outV_last : (nodes' ⟨l' - 1, Nat.sub_lt hl'0 zero_lt_one⟩).outV =
      if drop₂ then (C.nodes ⟨j₀.1 - 1, by omega⟩).outV else u₂ := by
    rw [hnodes'_outV_eq]
    have hl1 : (⟨l' - 1, Nat.sub_lt hl'0 zero_lt_one⟩ : Fin l').1 + 1 = l' := by simp; omega
    by_cases hd2 : drop₂
    · simp only [hd2, ↓reduceIte, hl1]
      rw [ite_eq_right (fun h ↦ absurd hd2 (by simpa using h.2))]
      have hend_eq : startNat + (l' - 1) = j₀.1 - 1 := by
        dsimp [l']; simp only [endNat, closeEnd, hd2, ↓reduceIte]; omega
      simp [hend_eq]
    · have hd2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
      simp [hd2f, hl1]
  have hdrop1_eq : drop₁ = true → (C.nodes i₀).outV = u₁ := fun h ↦ by
    simp only [drop₁, decide_eq_true_eq] at h; exact h.symm
  have hdrop2_eq : drop₂ = true → u₂ = (C.nodes j₀).inV := fun h ↦ by
    simp only [drop₂, decide_eq_true_eq] at h; exact h
  let rightHead := closeRightHead C hij hu₁ hu₂
  let leftTail := closeLeftTail C hij hu₁ hu₂
  let closingWalk := closeClosingWalk C hij hu₁ hu₂ P
  have hverts_sub_C : ∀ (k : Fin l) {v : V}, v ∈ (C.nodes k).cycle.support → v ∈ C.verts :=
    fun k _ hv ↦ C.mem_verts_iff.mpr ⟨k, Or.inl hv⟩
  have hlink_sub_C : ∀ (k : Fin l) (hk : k.1 + 1 < l) {v : V},
      v ∈ (C.links k hk).support → v ∈ C.verts :=
    fun k hk _ hv ↦ C.mem_verts_iff.mpr ⟨k, Or.inr ⟨hk, hv⟩⟩
  have hP_int : ∀ v ∈ P.support, v ∈ C.verts → v = u₁ ∨ v = u₂ := fun v hv hvC ↦ by
    rcases hP_avoid v hv with h | h | h
    · exact absurd hvC h
    · exact Or.inl h
    · exact Or.inr h
  have hP_rev_mem_ne : ∀ v ∈ P.reverse.support.dropLast, v ≠ u₁ := by
    intro v hv heq
    subst heq
    have hconcat := Walk.dropLast_support_concat P.reverse
    have hnd := hP.reverse.support_nodup
    rw [← hconcat, List.nodup_append] at hnd
    exact hnd.2.2 v hv v (by simp) rfl
  have hu1_not_in_seg_gt : ∀ m : Fin l, i₀.1 < m.1 → ¬drop₁ → u₁ ∉ chainSegList C m := by
    intro m hm hnd1 hmem
    rcases C.disjoint_cycle_spine i₀ u₁ hu₁ (spine_mem_seg C m hmem) with h | h
    · exact segList_disjoint C hm (h ▸ mem_chainSegList_inV C i₀) hmem
    · simp only [drop₁, decide_eq_true_eq] at hnd1
      exact hnd1 h
  have hu2_not_in_seg_lt : ∀ m : Fin l, m.1 < j₀.1 → u₂ ∉ chainSegList C m := by
    intro m hm hmem
    rcases C.disjoint_cycle_spine j₀ u₂ hu₂ (spine_mem_seg C m hmem) with h | h
    · exact segList_disjoint C hm hmem (h ▸ mem_chainSegList_inV C j₀)
    · rcases outV_mem_seg_or_next C j₀ with hj_seg | ⟨hj, hj_eq⟩
      · exact segList_disjoint C hm hmem (h ▸ hj_seg)
      · have hj_mem : (C.nodes j₀).outV ∈ chainSegList C ⟨j₀.1 + 1, hj⟩ := by
          rw [hj_eq]; exact mem_chainSegList_inV C ⟨j₀.1 + 1, hj⟩
        exact segList_disjoint C (by simp; omega) hmem (h ▸ hj_mem)
  have hu1_ne_inV_ge2 : ∀ m : Fin l, i₀.1 + 2 ≤ m.1 → u₁ ≠ (C.nodes m).inV := by
    intro m hm heq
    have hmem : u₁ ∈ chainSegList C m := heq ▸ mem_chainSegList_inV C m
    rcases C.disjoint_cycle_spine i₀ u₁ hu₁ (spine_mem_seg C m hmem) with h | h
    · exact segList_disjoint C (by omega) (h ▸ mem_chainSegList_inV C i₀) hmem
    · rcases outV_mem_seg_of_lt C (by omega : i₀.1 + 1 ≤ m.1) with hi_seg | hi_next
      · exact segList_disjoint C (by omega) (h ▸ hi_seg) hmem
      · have hi_lt : i₀.1 + 1 < l := by omega
        have hi_mem : (C.nodes i₀).outV ∈ chainSegList C ⟨i₀.1 + 1, hi_lt⟩ := by
          rw [hi_next]; exact mem_chainSegList_inV C ⟨i₀.1 + 1, hi_lt⟩
        exact segList_disjoint C (by simp; omega) (h ▸ hi_mem) hmem
  have hu1_ne_outV_ge : ∀ m : Fin l, i₀.1 < m.1 → u₁ ≠ (C.nodes m).outV := by
    intro m hm heq
    rcases outV_mem_seg_or_next C m with hm_seg | ⟨hm_lt, hm_eq⟩
    · rcases C.disjoint_cycle_spine i₀ u₁ hu₁ (spine_mem_seg C m (heq ▸ hm_seg)) with h | h
      · exact segList_disjoint C hm (h ▸ mem_chainSegList_inV C i₀) (heq ▸ hm_seg)
      · rcases outV_mem_seg_of_lt C (by omega : i₀.1 + 1 ≤ m.1) with hi_seg | hi_next
        · exact segList_disjoint C hm (h ▸ hi_seg) (heq ▸ hm_seg)
        · have hi_lt : i₀.1 + 1 < l := by omega
          by_cases hm1 : m.1 = i₀.1 + 1
          · have hm_fin : m = ⟨i₀.1 + 1, hi_lt⟩ := Fin.ext hm1
            rw [hm_fin] at heq
            exact (C.nodes ⟨i₀.1 + 1, hi_lt⟩).ne (hi_next.symm.trans (h.symm.trans heq))
          · have hi_mem : (C.nodes i₀).outV ∈ chainSegList C ⟨i₀.1 + 1, hi_lt⟩ := by
              rw [hi_next]; exact mem_chainSegList_inV C ⟨i₀.1 + 1, hi_lt⟩
            exact segList_disjoint C (by simp; omega) (h ▸ hi_mem) (heq ▸ hm_seg)
    · exact hu1_ne_inV_ge2 ⟨m.1 + 1, hm_lt⟩ (by simp; omega) (heq.trans hm_eq)
  have hu2_ne_inV_lt : ∀ m : Fin l, m.1 < j₀.1 → u₂ ≠ (C.nodes m).inV := fun m hm heq ↦
    hu2_not_in_seg_lt m hm (heq ▸ mem_chainSegList_inV C m)
  have hrightHead_isPath : rightHead.IsPath := closeRightHead_isPath C hij hu₁ hu₂
  have hleftTail_isPath : leftTail.IsPath := closeLeftTail_isPath C hij hu₁ hu₂
  have hrightHead_dl : rightHead.support.dropLast =
      if drop₂ then (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support.dropLast
      else [] := closeRightHead_dropLast C hij hu₁ hu₂
  have hleftTail_dl : leftTail.support.dropLast =
      if drop₁ then (C.links i₀ (by omega)).support.dropLast else [] :=
    closeLeftTail_dropLast C hij hu₁ hu₂
  have hrightHead_supp : ∀ v ∈ rightHead.support,
      v ∈ if drop₂ then (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support
      else [u₂] := closeRightHead_support C hij hu₁ hu₂
  have hleftTail_supp : ∀ v ∈ leftTail.support,
      v ∈ if drop₁ then (C.links i₀ (by omega)).support else [u₁] :=
    closeLeftTail_support C hij hu₁ hu₂
  have hclosing_isPath : closingWalk.IsPath := by
    have h1 : (rightHead.append P.reverse).IsPath := by
      refine isPath_append_disjoint_of_mem rightHead P.reverse hrightHead_isPath hP.reverse ?_
      intro v hv_rh hv_Pr
      have hv_rh_dl : drop₂ ∧
          v ∈ (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support.dropLast := by
        rw [hrightHead_dl] at hv_rh
        by_cases hd2 : drop₂
        · simp only [hd2, ↓reduceIte] at hv_rh; exact ⟨hd2, hv_rh⟩
        · have hd2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
          simp [hd2f] at hv_rh
      rcases hv_rh_dl with ⟨hd2, h_lk⟩
      have hvC : v ∈ C.verts := hlink_sub_C ⟨j₀.1 - 1, by omega⟩ (by simp; omega)
        (List.mem_of_mem_dropLast h_lk)
      have hvP : v ∈ P.support := by simpa using hv_Pr
      rcases hP_int v hvP hvC with rfl | rfl
      · have hprev : v ∈ chainSegList C ⟨j₀.1 - 1, by omega⟩ :=
          mem_chainSegList_of_link C ⟨j₀.1 - 1, by omega⟩ (by simp; omega) h_lk
        have hi1_lt : i₀.1 + 1 < l := by omega
        rcases C.disjoint_cycle_spine i₀ v hu₁ (spine_mem_seg C _ hprev) with h | h
        · exact segList_disjoint C (by simp; omega)
            (h ▸ mem_chainSegList_inV C i₀) hprev
        · rcases outV_mem_seg_of_lt C (by simp; omega :
              i₀.1 + 1 ≤ (⟨j₀.1 - 1, by omega⟩ : Fin l).1) with hs | hn
          · exact segList_disjoint C (by simp; omega) (h ▸ hs) hprev
          · have hi_mem : (C.nodes i₀).outV ∈ chainSegList C ⟨i₀.1 + 1, hi1_lt⟩ := by
              rw [hn]; exact mem_chainSegList_inV C ⟨i₀.1 + 1, hi1_lt⟩
            exact segList_disjoint C (by simp; omega) (h ▸ hi_mem) hprev
      · have hconc := Walk.dropLast_support_concat
          (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega))
        have hnd_lk := (C.links_isPath ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support_nodup
        rw [← hconc, List.nodup_append] at hnd_lk
        have hj_eq : (⟨(⟨j₀.1 - 1, by omega⟩ : Fin l).1 + 1, by simp; omega⟩ : Fin l) = j₀ :=
          Fin.ext (by simp; omega)
        have h_eq_inV : (C.nodes ⟨(⟨j₀.1 - 1, by omega⟩ : Fin l).1 + 1,
            by simp; omega⟩).inV = (C.nodes j₀).inV := congrArg (fun x ↦ (C.nodes x).inV) hj_eq
        exact hnd_lk.2.2 v h_lk (C.nodes ⟨(⟨j₀.1 - 1, by omega⟩ : Fin l).1 + 1,
          by simp; omega⟩).inV (by simp) (h_eq_inV.trans (hdrop2_eq hd2).symm).symm
    refine isPath_append_disjoint_of_mem (rightHead.append P.reverse) leftTail h1
      hleftTail_isPath ?_
    intro v hv1 hv2
    rw [Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil (Walk.support_ne_nil P.reverse)] at hv1
    rcases List.mem_append.mp hv1 with h_rh | h_Pr
    · rw [hrightHead_dl] at h_rh
      by_cases hd2 : drop₂
      · simp only [hd2, ↓reduceIte] at h_rh
        have hv_prev : v ∈ chainSegList C ⟨j₀.1 - 1, by omega⟩ :=
          mem_chainSegList_of_link C ⟨j₀.1 - 1, by omega⟩ (by simp; omega) h_rh
        have hv_lt_supp := hleftTail_supp v hv2
        by_cases hd1 : drop₁
        · simp only [hd1, ↓reduceIte] at hv_lt_supp
          rw [← Walk.dropLast_support_concat (C.links i₀ (by omega)),
            List.mem_append, List.mem_singleton] at hv_lt_supp
          rcases hv_lt_supp with h_lk1 | rfl
          · exact segList_disjoint C (by simp; omega)
              (mem_chainSegList_of_link C i₀ (by omega) h_lk1) hv_prev
          · exact segList_disjoint C (by simp; omega)
              (mem_chainSegList_inV C ⟨i₀.1 + 1, by omega⟩) hv_prev
        · have hd1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
          simp only [hd1f, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hv_lt_supp
          subst hv_lt_supp
          have hi1_lt : i₀.1 + 1 < l := by omega
          rcases C.disjoint_cycle_spine i₀ v hu₁ (spine_mem_seg C _ hv_prev) with h | h
          · exact segList_disjoint C (by simp; omega)
              (h ▸ mem_chainSegList_inV C i₀) hv_prev
          · rcases outV_mem_seg_of_lt C (by simp; omega :
                i₀.1 + 1 ≤ (⟨j₀.1 - 1, by omega⟩ : Fin l).1) with hs | hn
            · exact segList_disjoint C (by simp; omega) (h ▸ hs) hv_prev
            · have hi_mem : (C.nodes i₀).outV ∈ chainSegList C ⟨i₀.1 + 1, hi1_lt⟩ := by
                rw [hn]; exact mem_chainSegList_inV C ⟨i₀.1 + 1, hi1_lt⟩
              exact segList_disjoint C (by simp; omega) (h ▸ hi_mem) hv_prev
      · have hd2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
        simp [hd2f] at h_rh
    · have hvP : v ∈ P.support := by simpa using List.mem_of_mem_dropLast h_Pr
      have hv_lt_supp := hleftTail_supp v hv2
      by_cases hd1 : drop₁
      · simp only [hd1, ↓reduceIte] at hv_lt_supp
        have hvC : v ∈ C.verts := hlink_sub_C i₀ (by omega) hv_lt_supp
        rcases hP_int v hvP hvC with rfl | rfl
        · exact hP_rev_mem_ne v h_Pr rfl
        · rw [← Walk.dropLast_support_concat (C.links i₀ (by omega)),
            List.mem_append, List.mem_singleton] at hv_lt_supp
          rcases hv_lt_supp with h_lk1 | h_inV1
          · exact hu2_not_in_seg_lt i₀ (by omega)
              (mem_chainSegList_of_link C i₀ (by omega) h_lk1)
          · exact hu2_ne_inV_lt ⟨i₀.1 + 1, by omega⟩ (by simp; omega) h_inV1
      · have hd1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
        simp only [hd1f, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hv_lt_supp
        exact hP_rev_mem_ne v h_Pr hv_lt_supp
  have hclosing_dl_mem : ∀ v ∈ closingWalk.support.dropLast,
      (drop₂ ∧ v ∈ (C.links ⟨j₀.1 - 1, by omega⟩ (by simp; omega)).support.dropLast) ∨
      v ∈ P.reverse.support.dropLast ∨
      (drop₁ ∧ v ∈ (C.links i₀ (by omega)).support.dropLast) := by
    intro v hv
    dsimp only [closingWalk, closeClosingWalk] at hv
    have hdl2 : ∀ {x y z : V} (p : G.Walk x y) (q : G.Walk y z),
        (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
      intro x y z p q
      cases q with
      | nil => simp
      | cons _ _ =>
        rw [Walk.support_append_eq_support_dropLast_append,
          List.dropLast_append_of_ne_nil (Walk.support_ne_nil _)]
    rw [hdl2 (rightHead.append P.reverse) leftTail, hdl2 rightHead P.reverse] at hv
    rcases List.mem_append.mp hv with h1 | h_lt
    · rcases List.mem_append.mp h1 with h_rh | h_Pr
      · rw [hrightHead_dl] at h_rh
        by_cases hd2 : drop₂
        · simp only [hd2, ↓reduceIte] at h_rh; exact Or.inl ⟨hd2, h_rh⟩
        · have hd2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
          simp [hd2f] at h_rh
      · exact Or.inr (Or.inl h_Pr)
    · rw [hleftTail_dl] at h_lt
      by_cases hd1 : drop₁
      · simp only [hd1, ↓reduceIte] at h_lt; exact Or.inr (Or.inr ⟨hd1, h_lt⟩)
      · have hd1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
        simp [hd1f] at h_lt
  have hk_mid_lt : ∀ {k : Fin l'}, k.1 + 1 < l' →
      (⟨startNat + k.1, hk_lt_l k⟩ : Fin l).1 + 1 < l := by
    intro k hk
    have hk_lt_diff : k.1 + 1 < endNat - startNat + 1 := hk
    have hj_lt : j₀.1 < l := j₀.2
    simp; omega
  let links' : (k : Fin l') →
      G.Walk (nodes' k).outV (nodes' ⟨(k.1 + 1) % l', Nat.mod_lt _ hl'0⟩).inV :=
    closeLinks C hij hu₁ hu₂ P
  have hlinks'_isPath : ∀ k : Fin l', (links' k).IsPath := by
    intro k
    dsimp only [links', closeLinks]
    by_cases hk : k.1 + 1 < l'
    · rw [dite_eq_left hk]; simp only [Walk.isPath_copy]; exact C.links_isPath _ _
    · rw [dite_eq_right hk]; simp only [Walk.isPath_copy]; exact hclosing_isPath
  have hlinks'_dl_mid : ∀ (k : Fin l') (hk : k.1 + 1 < l'),
      (links' k).support.dropLast =
        (C.links ⟨startNat + k.1, hk_lt_l k⟩ (hk_mid_lt hk)).support.dropLast :=
    fun k hk ↦ closeLinks_dropLast_mid C hij hu₁ hu₂ P k hk (hk_mid_lt hk)
  have hlinks'_dl_last : ∀ (k : Fin l'), ¬(k.1 + 1 < l') →
      (links' k).support.dropLast = closingWalk.support.dropLast :=
    fun k hk ↦ closeLinks_dropLast_last C hij hu₁ hu₂ P k hk
  let seg' : Fin l' → List V := fun k ↦ (nodes' k).inV :: (links' k).support.dropLast
  have hseg'_nodup : ∀ k : Fin l', (seg' k).Nodup := by
    intro k
    by_cases hk : k.1 + 1 < l'
    · rw [show seg' k = (nodes' k).inV :: (links' k).support.dropLast from rfl,
        hlinks'_dl_mid k hk, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, (C.links_isPath _ _).support_nodup.sublist (List.dropLast_sublist _)⟩
      rw [hnodes'_inV_eq k] at hmem
      split_ifs at hmem with h1
      · have hid : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = i₀ := Fin.ext (by
          have h1' : ¬drop₁ := h1.2
          have h1f : drop₁ = false := Bool.eq_false_iff.mpr h1'
          simp [startNat, closeStart, h1f, h1.1])
        have hmem' : u₁ ∈ (C.links i₀ (by omega)).support.dropLast := by
          have : ∀ (a b : Fin l) (ha : a.1 + 1 < l) (hb : b.1 + 1 < l), a = b →
              (C.links a ha).support.dropLast = (C.links b hb).support.dropLast := by
            rintro a _ ha hb rfl; rfl
          rwa [← this _ _ (hk_mid_lt hk) (by omega) hid]
        rcases C.disjoint_cycle_spine i₀ u₁ hu₁
            (spine_mem_seg C i₀ (mem_chainSegList_of_link C i₀ (by omega) hmem')) with h | h
        · have hnd_i0 := segList_nodup C i₀
          simp only [chainSegList, show i₀.1 + 1 < l by omega, ↓reduceDIte,
            List.nodup_cons] at hnd_i0
          exact hnd_i0.1 (h ▸ hmem')
        · exact absurd h (of_decide_eq_false (Bool.eq_false_iff.mpr h1.2))
      · have hnd_c := segList_nodup C ⟨startNat + k.1, hk_lt_l k⟩
        simp only [chainSegList, hk_mid_lt hk, ↓reduceDIte, List.nodup_cons] at hnd_c
        exact hnd_c.1 hmem
    · rw [show seg' k = (nodes' k).inV :: (links' k).support.dropLast from rfl,
        hlinks'_dl_last k hk, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hclosing_isPath.support_nodup.sublist (List.dropLast_sublist _)⟩
      have hk_last : k.1 = l' - 1 := by
        have hk_lt : k.1 < l' := k.2; omega
      have hinV_k : (nodes' k).inV = (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV := by
        rw [hnodes'_inV_eq k, ite_eq_right (fun ⟨h0, _⟩ ↦ by omega)]
      rw [hinV_k] at hmem
      have hk_eq : k.1 = endNat - startNat := by dsimp [l'] at hk_last; omega
      have hk_idx_eq : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = ⟨endNat, by omega⟩ :=
        Fin.ext (by simp; omega)
      rcases hclosing_dl_mem _ hmem with ⟨hd2, h2⟩ | hP_mem | ⟨hd1, h1⟩
      · have heq_idx : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = ⟨j₀.1 - 1, by omega⟩ := by
          rw [hk_idx_eq]; exact Fin.ext (by simp [endNat, closeEnd, hd2])
        have hinV_eq : (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV =
            (C.nodes ⟨j₀.1 - 1, by omega⟩).inV := congrArg (fun x ↦ (C.nodes x).inV) heq_idx
        rw [hinV_eq] at h2
        have hnd_p := segList_nodup C ⟨j₀.1 - 1, by omega⟩
        simp only [chainSegList, show (⟨j₀.1 - 1, by omega⟩ : Fin l).1 + 1 < l by simp; omega,
          ↓reduceDIte, List.nodup_cons] at hnd_p
        exact hnd_p.1 h2
      · have hP_supp : (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV ∈ P.support := by
          simpa using List.mem_of_mem_dropLast hP_mem
        have hvC : (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV ∈ C.verts :=
          hverts_sub_C _ (C.nodes _).cycle.start_mem_support
        rcases hP_int _ hP_supp hvC with h_u1 | h_u2
        · exact hu1_ne_inV_ge2 ⟨startNat + k.1, hk_lt_l k⟩ (by simp; omega) h_u1.symm
        · by_cases hd2 : drop₂
          · have : endNat = j₀.1 - 1 := by simp [endNat, closeEnd, hd2]
            exact hu2_ne_inV_lt ⟨startNat + k.1, hk_lt_l k⟩ (by simp; omega) h_u2.symm
          · have hd2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
            have heq_j : (⟨startNat + k.1, hk_lt_l k⟩ : Fin l) = j₀ := by
              rw [hk_idx_eq]; exact Fin.ext (by simp [endNat, closeEnd, hd2f])
            rw [heq_j] at h_u2
            exact absurd h_u2.symm (by simp only [drop₂, decide_eq_true_eq] at hd2; exact hd2)
      · have hseg_i0 : (C.nodes ⟨startNat + k.1, hk_lt_l k⟩).inV ∈ chainSegList C i₀ :=
          mem_chainSegList_of_link C i₀ (by omega) h1
        exact segList_disjoint C (by simp; omega) hseg_i0 (mem_chainSegList_inV C _)
  have hseg'_disj : ∀ a b : Fin l', a.1 < b.1 → (seg' a).Disjoint (seg' b) := by
    intro a b hab
    rw [List.disjoint_left]
    intro v hva hvb
    have ha_mid : a.1 + 1 < l' := by have := b.2; omega
    have hva' : (a.1 = 0 ∧ ¬drop₁ ∧ v = u₁) ∨
        v ∈ chainSegList C ⟨startNat + a.1, hk_lt_l a⟩ := by
      rcases List.mem_cons.mp hva with rfl | ha_lk
      · rw [hnodes'_inV_eq a]
        split_ifs with h1
        · exact Or.inl ⟨h1.1, h1.2, rfl⟩
        · exact Or.inr (mem_chainSegList_inV C _)
      · rw [hlinks'_dl_mid a ha_mid] at ha_lk
        exact Or.inr (mem_chainSegList_of_link C _ (hk_mid_lt ha_mid) ha_lk)
    by_cases hb_mid : b.1 + 1 < l'
    · have hvb' : v ∈ chainSegList C ⟨startNat + b.1, hk_lt_l b⟩ := by
        rcases List.mem_cons.mp hvb with rfl | hb_lk
        · rw [hnodes'_inV_eq b, ite_eq_right (fun ⟨h, _⟩ ↦ by omega)]
          exact mem_chainSegList_inV C _
        · rw [hlinks'_dl_mid b hb_mid] at hb_lk
          exact mem_chainSegList_of_link C _ (hk_mid_lt hb_mid) hb_lk
      rcases hva' with ⟨ha0, hnd1, rfl⟩ | hva_seg
      · have hnd1f : drop₁ = false := Bool.eq_false_iff.mpr hnd1
        have hlt_b : i₀.1 < (⟨startNat + b.1, hk_lt_l b⟩ : Fin l).1 := by
          simp; omega
        exact hu1_not_in_seg_gt ⟨startNat + b.1, hk_lt_l b⟩ hlt_b hnd1 hvb'
      · exact segList_disjoint C (by simp; omega) hva_seg hvb'
    · have hvb0 : v = (nodes' b).inV ∨ v ∈ closingWalk.support.dropLast := by
        rw [← hlinks'_dl_last b hb_mid]; exact List.mem_cons.mp hvb
      have hb_inV : (nodes' b).inV = (C.nodes ⟨startNat + b.1, hk_lt_l b⟩).inV := by
        rw [hnodes'_inV_eq b, ite_eq_right (fun ⟨h0, _⟩ ↦ by omega)]
      rcases hvb0 with rfl | hcl
      · rw [hb_inV] at hva'
        rcases hva' with ⟨ha0, hnd1, h_eq⟩ | hva_seg
        · have hnd1f : drop₁ = false := Bool.eq_false_iff.mpr hnd1
          have hlt_b : i₀.1 < (⟨startNat + b.1, hk_lt_l b⟩ : Fin l).1 := by
            simp; omega
          exact hu1_not_in_seg_gt ⟨startNat + b.1, hk_lt_l b⟩ hlt_b hnd1
            (h_eq ▸ mem_chainSegList_inV C _)
        · exact segList_disjoint C (by simp; omega) hva_seg (mem_chainSegList_inV C _)
      · rcases hclosing_dl_mem v hcl with ⟨hd2, h2⟩ | hP_mem | ⟨hd1, h1⟩
        · have hv_prev : v ∈ chainSegList C ⟨j₀.1 - 1, by omega⟩ :=
            mem_chainSegList_of_link C ⟨j₀.1 - 1, by omega⟩ (by simp; omega) h2
          rcases hva' with ⟨ha0, hnd1, rfl⟩ | hva_seg
          · exact hu1_not_in_seg_gt _ (by simp; omega) hnd1 hv_prev
          · have hlt_a : startNat + a.1 < j₀.1 - 1 := by
              have : endNat = j₀.1 - 1 := by simp [endNat, closeEnd, hd2]
              dsimp [l'] at hb_mid; omega
            exact segList_disjoint C (by change startNat + a.1 < j₀.1 - 1; exact hlt_a)
              hva_seg hv_prev
        · have hvP : v ∈ P.support := by simpa using List.mem_of_mem_dropLast hP_mem
          rcases hva' with ⟨_, _, rfl⟩ | hva_seg
          · exact hP_rev_mem_ne v hP_mem rfl
          · have hvC : v ∈ C.verts := by
              rcases (List.mem_cons.mp hva_seg) with rfl | ha_l
              · exact hverts_sub_C _ (C.nodes _).cycle.start_mem_support
              · simp only [hk_mid_lt ha_mid, ↓reduceDIte] at ha_l
                exact hlink_sub_C _ (hk_mid_lt ha_mid) (List.mem_of_mem_dropLast ha_l)
            rcases hP_int v hvP hvC with rfl | rfl
            · exact hP_rev_mem_ne v hP_mem rfl
            · exact hu2_not_in_seg_lt ⟨startNat + a.1, hk_lt_l a⟩ (by
                simp; dsimp [l'] at hb_mid; omega) hva_seg
        · have hv_i0 : v ∈ chainSegList C i₀ :=
            mem_chainSegList_of_link C i₀ (by omega) h1
          rcases hva' with ⟨_, hnd1, _⟩ | hva_seg
          · exact absurd hd1 hnd1
          · have hst : startNat = i₀.1 + 1 := by simp [startNat, closeStart, hd1]
            have hlt_i0 : i₀.1 < (⟨startNat + a.1, hk_lt_l a⟩ : Fin l).1 := by
              change i₀.1 < startNat + a.1; omega
            exact segList_disjoint C hlt_i0 hv_i0 hva_seg
  have hspine_nodup' : (List.flatten (List.ofFn seg')).Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun xs hxs ↦ ?_, ?_⟩
    · rw [List.mem_ofFn] at hxs; obtain ⟨k, rfl⟩ := hxs; exact hseg'_nodup k
    · rw [List.ofFn_eq_map, List.pairwise_map]
      exact (List.pairwise_lt_finRange l').imp (fun {a b} hab ↦ hseg'_disj a b hab)
  have hspine_len3 : 3 ≤ (List.flatten (List.ofFn seg')).length := by
    rw [← List.toFinset_card_of_nodup hspine_nodup']
    have hmem_sp : ∀ k : Fin l', ∀ x ∈ seg' k, x ∈ (List.flatten (List.ofFn seg')).toFinset :=
      fun k x hx ↦ List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨seg' k,
        List.mem_ofFn.mpr ⟨k, rfl⟩, hx⟩)
    have hinV_inj : Injective (fun k : Fin l' ↦ (nodes' k).inV) := by
      intro a b (hab : (nodes' a).inV = (nodes' b).inV)
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact List.disjoint_left.mp (hseg'_disj a b hlt) List.mem_cons_self
          (hab ▸ List.mem_cons_self)
      · exact List.disjoint_left.mp (hseg'_disj b a hlt) List.mem_cons_self
          (hab.symm ▸ List.mem_cons_self)
    by_cases hl3 : 3 ≤ l'
    · calc 3 ≤ Fintype.card (Fin l') := by simpa using hl3
        _ = (Finset.univ.image (fun k : Fin l' ↦ (nodes' k).inV)).card :=
            (Finset.card_image_of_injective Finset.univ hinV_inj).symm
        _ ≤ (List.flatten (List.ofFn seg')).toFinset.card :=
            Finset.card_le_card fun x hx ↦ by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
              exact hmem_sp k _ (by simp [seg'])
    · have hl2_eq : l' = 2 := by omega
      have hdrop_both : drop₁ = true ∧ drop₂ = true := by
        by_contra hnot
        by_cases hd1 : drop₁ <;> by_cases hd2 : drop₂
        · exact hnot ⟨hd1, hd2⟩
        · have h2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
          simp [l', startNat, endNat, closeStart, closeEnd, hd1, h2f] at hl2_eq; omega
        · have h1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
          simp [l', startNat, endNat, closeStart, closeEnd, h1f, hd2] at hl2_eq; omega
        · have h1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
          have h2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
          simp [l', startNat, endNat, closeStart, closeEnd, h1f, h2f] at hl2_eq; omega
      let k0 : Fin l' := ⟨0, hl'0⟩
      let k1 : Fin l' := ⟨l' - 1, Nat.sub_lt hl'0 zero_lt_one⟩
      have hk01 : k0 ≠ k1 := fun h ↦ by have := Fin.ext_iff.mp h; simp [k0, k1] at this; omega
      have hlen_cl : 1 ≤ closingWalk.length := by
        by_contra hlt1
        have hlen0 : closingWalk.length = 0 := by omega
        have h_end_eq := (Walk.length_eq_zero_iff.mp hlen0).eq
        have hcl_end : (closeNode C hij hu₁ hu₂ ⟨endNat - startNat,
            Nat.lt_succ_self _⟩).outV =
            (nodes' ⟨l' - 1, Nat.sub_lt hl'0 zero_lt_one⟩).outV := by congr 2
        have hcl_start : (closeNode C hij hu₁ hu₂ ⟨0, Nat.zero_lt_succ _⟩).inV =
            (nodes' ⟨0, hl'0⟩).inV := rfl
        rw [hcl_end, hcl_start, hnodes'_outV_last, hnodes'_inV_zero] at h_end_eq
        simp only [hdrop_both.1, hdrop_both.2, ↓reduceIte] at h_end_eq
        have hi1_lt : i₀.1 + 1 < l := by omega
        rcases outV_mem_seg_or_next C ⟨j₀.1 - 1, by omega⟩ with hj_seg | ⟨hj_lt, hj_eq⟩
        · exact segList_disjoint C (by simp; omega)
            (h_end_eq ▸ mem_chainSegList_inV C ⟨i₀.1 + 1, hi1_lt⟩) hj_seg
        · have hj_next_eq : (⟨(⟨j₀.1 - 1, by omega⟩ : Fin l).1 + 1, hj_lt⟩ : Fin l) = j₀ :=
            Fin.ext (by simp; omega)
          have hj_eq' : (C.nodes ⟨j₀.1 - 1, by omega⟩).outV = (C.nodes j₀).inV :=
            hj_eq.trans (congrArg (fun x ↦ (C.nodes x).inV) hj_next_eq)
          have hmem_in0 : (C.nodes ⟨i₀.1 + 1, hi1_lt⟩).inV ∈ chainSegList C j₀ := by
            rw [← h_end_eq, hj_eq']; exact mem_chainSegList_inV C j₀
          exact segList_disjoint C (by simp; omega)
            (mem_chainSegList_inV C ⟨i₀.1 + 1, hi1_lt⟩) hmem_in0
      have hdl_len : 0 < (links' k1).support.dropLast.length := by
        rw [hlinks'_dl_last k1 (by simp [k1]; omega), List.length_dropLast, Walk.length_support]
        omega
      obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hdl_len
      have hw_ne0 : w ≠ (nodes' k0).inV := fun heq ↦
        List.disjoint_left.mp (hseg'_disj k0 k1 (by simp [k0, k1]; omega))
          (by simp [seg']) (heq ▸ List.mem_cons_of_mem _ hw)
      have hw_ne1 : w ≠ (nodes' k1).inV := fun heq ↦
        (List.nodup_cons.mp (hseg'_nodup k1)).1 (heq ▸ hw)
      have hin01 : (nodes' k0).inV ≠ (nodes' k1).inV := fun heq ↦ hk01 (hinV_inj heq)
      have hsub3 : ({(nodes' k0).inV, (nodes' k1).inV, w} : Finset V) ⊆
          (List.flatten (List.ofFn seg')).toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hmem_sp k0 _ (by simp [seg'])
        · exact hmem_sp k1 _ (by simp [seg'])
        · exact hmem_sp k1 _ (List.mem_cons_of_mem _ hw)
      calc 3 = ({(nodes' k0).inV, (nodes' k1).inV, w} : Finset V).card := by
            rw [Finset.card_insert_of_notMem (by simp [hin01, hw_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [hw_ne1.symm]), Finset.card_singleton]
        _ ≤ (List.flatten (List.ofFn seg')).toFinset.card := Finset.card_le_card hsub3
  let W : Wheel G l' :=
    { baseRoot := (nodes' ⟨0, hl'0⟩).inV
      baseCycle := (nodes' ⟨0, hl'0⟩).cycle
      baseCycle_isCycle := fun hl0 ↦ absurd hl0 (by omega)
      nodes := nodes'
      links := links'
      links_isPath := hlinks'_isPath
      spine_nodup := hspine_nodup'
      three_le_spine_length := Or.inr hspine_len3
      disjoint_cycle_spine := closeDisjointCycleSpine C hij hu₁ hu₂ P hP_int hP_rev_mem_ne
        hu1_not_in_seg_gt hu1_ne_outV_ge hu2_not_in_seg_lt hu2_ne_inV_lt hverts_sub_C rfl
        nodes' links' hk_lt_l hk_mid_lt hnodes'_inV_eq hnodes'_outV_eq hnodes'_mem_supp
        hlinks'_dl_mid fun m hm v hv ↦ by
          rw [hlinks'_dl_last m hm] at hv; exact hclosing_dl_mem v hv
      disjoint_cycles := closeDisjointCycles C hij hu₁ hu₂ rfl nodes' hk_lt_l
        hnodes'_inV_eq hnodes'_outV_eq hnodes'_mem_supp }
  have hl'_ge : j₀.1 - i₀.1 - 1 ≤ l' := by dsimp [l']; omega
  have hclosing_sub : closingWalk.support.toFinset ⊆ C.verts ∪ P.support.toFinset := by
    intro v hv; rw [List.mem_toFinset] at hv; simp only [Finset.mem_union, List.mem_toFinset]
    rcases closeClosingWalk_support_subset C hij hu₁ hu₂ P hv with hrh | hPr | hlt_mem
    · have hrh_s := hrightHead_supp v hrh
      by_cases hd2 : drop₂
      · simp only [hd2, ↓reduceIte] at hrh_s
        exact Or.inl (hlink_sub_C ⟨j₀.1 - 1, by omega⟩ (by simp; omega) hrh_s)
      · have hd2f : drop₂ = false := Bool.eq_false_iff.mpr hd2
        simp only [hd2f, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hrh_s
        exact Or.inr (hrh_s ▸ P.end_mem_support)
    · exact Or.inr (by simpa using hPr)
    · have hlt_s := hleftTail_supp v hlt_mem
      by_cases hd1 : drop₁
      · simp only [hd1, ↓reduceIte] at hlt_s; exact Or.inl (hlink_sub_C i₀ (by omega) hlt_s)
      · have hd1f : drop₁ = false := Bool.eq_false_iff.mpr hd1
        simp only [hd1f, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hlt_s
        exact Or.inr (hlt_s ▸ P.start_mem_support)
  have hverts_sub : W.verts ⊆ C.verts ∪ P.support.toFinset := by
    intro v hv; rw [W.mem_verts_iff_of_pos hl'0] at hv
    obtain ⟨k, hcyc | hlnk⟩ := hv
    · exact Finset.mem_union_left _
        (hverts_sub_C ⟨startNat + k.1, hk_lt_l k⟩ ((hnodes'_mem_supp k v).mp hcyc))
    · by_cases hk : k.1 + 1 < l'
      · have hlnk_C : v ∈ (C.links ⟨startNat + k.1, hk_lt_l k⟩ (hk_mid_lt hk)).support := by
          change v ∈ (closeLinks C hij hu₁ hu₂ P k).support at hlnk
          rwa [closeLinks_support_mid C hij hu₁ hu₂ P k hk (hk_mid_lt hk)] at hlnk
        exact Finset.mem_union_left _ (hlink_sub_C _ (hk_mid_lt hk) hlnk_C)
      · have hlnk_cl : v ∈ closingWalk.support := by
          change v ∈ (closeLinks C hij hu₁ hu₂ P k).support at hlnk
          rwa [closeLinks_support_last C hij hu₁ hu₂ P k hk] at hlnk
        exact hclosing_sub (List.mem_toFinset.mpr hlnk_cl)
  exact ⟨l', ⟨W, hl'_ge, hverts_sub⟩⟩

end Chain
end ChainClose
end Papers.arxiv_2301_07467
