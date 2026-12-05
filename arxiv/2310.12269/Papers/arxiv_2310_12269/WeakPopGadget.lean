module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.Discrete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weakly-Popular Matching Gadget and Claim 1 (Section 3, Theorem 2)

Defines the algebraic gadget `addZGadget` (`main.tex:249`), proves `claim1_literal_counterexample`
refuting exact equality $|M| = n - l$ in literal Claim 1 (`main.tex:254`), and proves the sharp
inequality form of **Claim 1** (`thm2_claim1`, `main.tex:253-269`).
-/

open Finset

namespace Papers.arxiv_2310_12269

public section

/-! ### Algebraic gadget construction $I \mapsto I'$ (`main.tex:249`) -/

/-- Strict upper bound on all $U$-valuations in `I`, used as the top preference score of each
$u \in U$ for its gadget partner $z_u$. -/
@[expose] def topValU {U W E : Type*} [Fintype E] (I : PrefInstance U W E) : ℝ :=
  1 + ∑ e : E, I.valU e

theorem valU_lt_topValU {U W E : Type*} [Fintype E] (I : PrefInstance U W E) (e : E) :
    I.valU e < topValU I := by
  unfold topValU
  have hle : I.valU e ≤ ∑ e' : E, I.valU e' :=
    Finset.single_le_sum (fun e' _ => I.valU_nonneg e') (Finset.mem_univ e)
  linarith

theorem zero_lt_topValU {U W E : Type*} [Fintype E] (I : PrefInstance U W E) :
    0 < topValU I := by
  unfold topValU
  have h0 : 0 ≤ ∑ e : E, I.valU e := Finset.sum_nonneg fun e _ => I.valU_nonneg e
  linarith

/-- The augmented instance $I'$ of Theorem 2 (`main.tex:249`):
* $U' = U \sqcup U$ (`inl u` $= u$, `inr u` $= z'_u$);
* $W' = W \sqcup U$ (`inl w` $= w$, `inr u` $= z_u$);
* $E' = E \sqcup U \sqcup U$ (`inl e` $= e$, `inr (inl u)` $= (u, z_u)$,
  `inr (inr u)` $= (z'_u, z_u)$). -/
@[expose] def addZGadget {U W E : Type*} [Fintype E] (I : PrefInstance U W E) :
    PrefInstance (U ⊕ U) (W ⊕ U) (E ⊕ U ⊕ U) where
  graph :=
    { uEnd := fun e => match e with
        | .inl e => .inl (I.graph.uEnd e)
        | .inr (.inl u) => .inl u
        | .inr (.inr u) => .inr u
      wEnd := fun e => match e with
        | .inl e => .inl (I.graph.wEnd e)
        | .inr (.inl u) => .inr u
        | .inr (.inr u) => .inr u }
  valU e := match e with
    | .inl e => I.valU e
    | .inr (.inl _) => topValU I
    | .inr (.inr _) => 1
  valW e := match e with
    | .inl e => I.valW e
    | .inr (.inl _) => 2
    | .inr (.inr _) => 1
  emptyU u := match u with
    | .inl u => I.emptyU u
    | .inr _ => -1
  emptyW w := match w with
    | .inl w => I.emptyW w
    | .inr _ => -1
  valU_nonneg e := match e with
    | .inl e => I.valU_nonneg e
    | .inr (.inl _) => le_of_lt (zero_lt_topValU I)
    | .inr (.inr _) => by norm_num
  valW_nonneg e := match e with
    | .inl e => I.valW_nonneg e
    | .inr (.inl _) => by norm_num
    | .inr (.inr _) => by norm_num
  emptyU_nonpos u := match u with
    | .inl u => I.emptyU_nonpos u
    | .inr _ => by norm_num
  emptyW_nonpos w := match w with
    | .inl w => I.emptyW_nonpos w
    | .inr _ => by norm_num

theorem strictAcceptable_addZGadget {U W E : Type*} [Fintype E] {I : PrefInstance U W E}
    (hacc : I.StrictAcceptable) : (addZGadget I).StrictAcceptable :=
  ⟨fun e => match e with
    | .inl e => hacc.1 e
    | .inr (.inl u) => lt_of_le_of_lt (I.emptyU_nonpos u) (zero_lt_topValU I)
    | .inr (.inr _) => by change (-1 : ℝ) < 1; norm_num,
   fun e => match e with
    | .inl e => hacc.2 e
    | .inr (.inl _) => by change (-1 : ℝ) < 2; norm_num
    | .inr (.inr _) => by change (-1 : ℝ) < 1; norm_num⟩

/-! ### Counterexample to literal exact size `n - l` in Claim 1 (`main.tex:254`) -/

/-- Counterexample to the literal equality $|M| = n - l$ in Claim 1 (`main.tex:254`):
for $n = 1$ with a single acceptable edge $e_0 = (u_0, w_0)$ and $l = 1$,
$M' = \{(u_0, z_0)\}$ is weakly-popular in $I'$ of size $1 = 2n - l$, yet every weakly stable
matching in $I$ has size $1 \ne 0 = n - l$. -/
theorem claim1_literal_counterexample :
    ∃ (I : PrefInstance (Fin 1) (Fin 1) (Fin 1)) (M' : Finset (Fin 1 ⊕ Fin 1 ⊕ Fin 1)),
      I.StrictAcceptable ∧
      (addZGadget I).IsWeaklyPopular M' ∧
      M'.card = 2 * 1 - 1 ∧
      ∀ M : Finset (Fin 1), I.IsWeaklyStable M → M.card ≠ 1 - 1 := by
  let I : PrefInstance (Fin 1) (Fin 1) (Fin 1) :=
    { graph := { uEnd := fun _ => 0, wEnd := fun _ => 0 }
      valU := fun _ => 1
      valW := fun _ => 1
      emptyU := fun _ => -1
      emptyW := fun _ => -1
      valU_nonneg := fun _ => by norm_num
      valW_nonneg := fun _ => by norm_num
      emptyU_nonpos := fun _ => by norm_num
      emptyW_nonpos := fun _ => by norm_num }
  let M' : Finset (Fin 1 ⊕ Fin 1 ⊕ Fin 1) := {Sum.inr (Sum.inl 0)}
  have hM' : (addZGadget I).graph.IsMatching M' := by
    constructor <;> (intro e₁ h₁ e₂ h₂ _; simp only [M', mem_singleton] at h₁ h₂; rw [h₁, h₂])
  have hpu : (addZGadget I).graph.partnerU M' (.inl 0) = some (.inr (.inl 0)) :=
    ((addZGadget I).graph.partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw : (addZGadget I).graph.partnerW M' (.inr 0) = some (.inr (.inl 0)) :=
    ((addZGadget I).graph.partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hWPop : (addZGadget I).IsWeaklyPopular M' := by
    refine ⟨hM', fun N hN => ?_⟩
    rw [(addZGadget I).deltaVoteWeak_eq_sum_add, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    by_cases hmem : Sum.inr (Sum.inl (0 : Fin 1)) ∈ N
    · have hnu : (addZGadget I).graph.partnerU N (.inl 0) = some (.inr (.inl 0)) :=
        ((addZGadget I).graph.partnerU_eq_some_iff hN).2 ⟨hmem, rfl⟩
      have hnw : (addZGadget I).graph.partnerW N (.inr 0) = some (.inr (.inl 0)) :=
        ((addZGadget I).graph.partnerW_eq_some_iff hN).2 ⟨hmem, rfl⟩
      have hpu' : (addZGadget I).graph.partnerU M' (.inr 0) = none := by
        rw [(addZGadget I).graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, he, heu⟩; simp only [M', mem_singleton] at he; subst he; cases heu
      have hnu' : (addZGadget I).graph.partnerU N (.inr 0) = none := by
        rw [(addZGadget I).graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, he, heu⟩
        rcases e with e | u | u
        · cases heu
        · cases heu
        · fin_cases u
          have := hN.wEnd_inj (.inr (.inr 0)) he (.inr (.inl 0)) hmem rfl
          cases this
      have hpw' : (addZGadget I).graph.partnerW M' (.inl 0) = none := by
        rw [(addZGadget I).graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, he, hew⟩; simp only [M', mem_singleton] at he; subst he; cases hew
      have hnw' : (addZGadget I).graph.partnerW N (.inl 0) = none := by
        rw [(addZGadget I).graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, he, hew⟩
        rcases e with e | u | u
        · fin_cases e
          have := hN.uEnd_inj (.inl 0) he (.inr (.inl 0)) hmem rfl
          cases this
        · cases hew
        · cases hew
      rw [(addZGadget I).voteWeakU_eq_zero_of_eq (hpu.trans hnu.symm),
          (addZGadget I).voteWeakU_eq_zero_of_eq (hpu'.trans hnu'.symm),
          (addZGadget I).voteWeakW_eq_zero_of_eq (hpw'.trans hnw'.symm),
          (addZGadget I).voteWeakW_eq_zero_of_eq (hpw.trans hnw.symm)]
      omega
    · have hu1 : (addZGadget I).voteWeakU M' N (.inl 0) = 1 := by
        apply (addZGadget I).voteWeakU_eq_one
        · intro h
          exact hmem (((addZGadget I).graph.partnerU_eq_some_iff hN).1 (h.symm.trans hpu)).1
        · rw [hpu, PrefInstance.valOptU_some]
          cases hnu : (addZGadget I).graph.partnerU N (.inl 0) with
          | none =>
            rw [PrefInstance.valOptU_none]
            exact le_of_lt (lt_of_le_of_lt (I.emptyU_nonpos 0) (zero_lt_topValU I))
          | some e =>
            rw [PrefInstance.valOptU_some]
            rcases e with e | u | u
            · exact le_of_lt (valU_lt_topValU I e)
            · exact le_rfl
            · have := ((addZGadget I).graph.partnerU_eq_some_iff hN).1 hnu; cases this.2
      have hw1 : (addZGadget I).voteWeakW M' N (.inr 0) = 1 := by
        apply (addZGadget I).voteWeakW_eq_one
        · intro h
          exact hmem (((addZGadget I).graph.partnerW_eq_some_iff hN).1 (h.symm.trans hpw)).1
        · rw [hpw, PrefInstance.valOptW_some]
          cases hnw : (addZGadget I).graph.partnerW N (.inr 0) with
          | none =>
            rw [PrefInstance.valOptW_none]; change (-1 : ℝ) ≤ 2; norm_num
          | some e =>
            rw [PrefInstance.valOptW_some]
            rcases e with e | u | u
            · have := ((addZGadget I).graph.partnerW_eq_some_iff hN).1 hnw; cases this.2
            · exact le_rfl
            · change (1 : ℝ) ≤ 2; norm_num
      have h1 := (addZGadget I).neg_one_le_voteWeakU M' N (.inr 0)
      have h2 := (addZGadget I).neg_one_le_voteWeakW M' N (.inl 0)
      omega
  refine ⟨I, M', ⟨fun _ => by change (-1 : ℝ) < 1; norm_num,
    fun _ => by change (-1 : ℝ) < 1; norm_num⟩, hWPop, by simp [M'], fun M hStab h0 => ?_⟩
  have hEmpty : M = ∅ := Finset.card_eq_zero.1 h0
  subst hEmpty
  have hpu0 : I.graph.partnerU ∅ (0 : Fin 1) = none := by
    rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]; rintro ⟨_, h, _⟩; cases h
  have hpw0 : I.graph.partnerW ∅ (0 : Fin 1) = none := by
    rw [I.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]; rintro ⟨_, h, _⟩; cases h
  exact hStab.no_blocking 0 ⟨by simp,
    by rw [show I.graph.uEnd 0 = 0 from rfl, hpu0, PrefInstance.valOptU_none]; norm_num,
    by rw [show I.graph.wEnd 0 = 0 from rfl, hpw0, PrefInstance.valOptW_none]; norm_num⟩

/-! ### Claim 1 (`main.tex:253-269`, sharp `≥` form) -/

/-- Helper: every finite `PrefInstance` admits a weakly stable matching (by breaking ties
arbitrarily and running `StrictPrefInstance.galeShapley`). -/
theorem exists_isWeaklyStable {U W E : Type*} [Finite E]
    (I : PrefInstance U W E) :
    ∃ M : Finset E, I.IsWeaklyStable M := by
  classical
  let _ := Fintype.ofFinite E
  let eFin := Fintype.equivFin E
  let tie : E → ℕ := fun e => (eFin e).val
  have htie : Function.Injective tie := fun _ _ h => eFin.injective (Fin.ext h)
  let S : StrictPrefInstance U W E (ℝ ×ₗ ℕ) (ℝ ×ₗ ℕ) :=
    { graph := I.graph
      uKey := fun e => toLex (I.valU e, tie e)
      wKey := fun e => toLex (I.valW e, tie e)
      uKey_inj := fun e₁ e₂ _ h => htie (congrArg (fun x => (ofLex x).2) h)
      wKey_inj := fun e₁ e₂ _ h => htie (congrArg (fun x => (ofLex x).2) h) }
  have hStab := S.isStrictStable_galeShapley
  refine ⟨S.galeShapley, hStab.isMatching, fun e ⟨heNot, hu, hw⟩ => ?_⟩
  apply hStab.no_blocking e
  refine ⟨heNot, ?_, ?_⟩
  · cases hpu : I.graph.partnerU S.galeShapley (I.graph.uEnd e) with
    | none => trivial
    | some f =>
      change S.uKey f < S.uKey e
      rw [hpu, PrefInstance.valOptU_some] at hu
      exact Prod.Lex.lt_iff.2 (Or.inl hu)
  · cases hpw : I.graph.partnerW S.galeShapley (I.graph.wEnd e) with
    | none => trivial
    | some g =>
      change S.wKey g < S.wKey e
      rw [hpw, PrefInstance.valOptW_some] at hw
      exact Prod.Lex.lt_iff.2 (Or.inl hw)

theorem voteWeakU_eq_neg_one_of_lt {U W E : Type*} (I : PrefInstance U W E) (M N : Finset E)
    (u : U) (hlt : I.valOptU u (I.graph.partnerU M u) < I.valOptU u (I.graph.partnerU N u)) :
    I.voteWeakU M N u = -1 :=
  I.voteWeakU_eq_neg_one (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hlt

theorem voteWeakW_eq_neg_one_of_lt {U W E : Type*} (I : PrefInstance U W E) (M N : Finset E)
    (w : W) (hlt : I.valOptW w (I.graph.partnerW M w) < I.valOptW w (I.graph.partnerW N w)) :
    I.voteWeakW M N w = -1 :=
  I.voteWeakW_eq_neg_one (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) hlt

theorem deltaVoteWeak_eq_sum_changed {U W E : Type*} [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E)
    (SU : Finset U) (SW : Finset W)
    (hU : ∀ u ∉ SU, I.graph.partnerU M u = I.graph.partnerU N u)
    (hW : ∀ w ∉ SW, I.graph.partnerW M w = I.graph.partnerW N w) :
    I.deltaVoteWeak M N =
      (∑ u ∈ SU, I.voteWeakU M N u) + (∑ w ∈ SW, I.voteWeakW M N w) := by
  classical
  rw [I.deltaVoteWeak_eq_sum_add]
  congr 1
  · symm
    exact Finset.sum_subset (Finset.subset_univ SU) fun u _ hu =>
      I.voteWeakU_eq_zero_of_eq (hU u hu)
  · symm
    exact Finset.sum_subset (Finset.subset_univ SW) fun w _ hw =>
      I.voteWeakW_eq_zero_of_eq (hW w hw)

/-- **Claim 1 (sharp form)** (`main.tex:253-269`): If $M'$ is a weakly-popular matching in
`addZGadget I`, then $I$ admits a weakly stable matching $M$ with $|M'| \le |U| + |M|$
(equivalently, $|M'| \ge 2|U| - l \implies |M| \ge |U| - l$). -/
theorem thm2_claim1 {U W E : Type*} [Fintype U] [Fintype W] [Fintype E]
    {I : PrefInstance U W E} (hacc : I.StrictAcceptable)
    {M' : Finset (E ⊕ U ⊕ U)} (hM'pop : (addZGadget I).IsWeaklyPopular M') :
    ∃ M : Finset E, I.IsWeaklyStable M ∧ M'.card ≤ Fintype.card U + M.card := by
  classical
  let G' := addZGadget I
  have hM' : G'.graph.IsMatching M' := hM'pop.isMatching
  have hM'max : G'.graph.IsMaximalMatching M' :=
    hM'pop.isMaximalMatching (strictAcceptable_addZGadget hacc)
  let M₀ : Finset E := Finset.univ.filter fun e : E => Sum.inl e ∈ M'
  have hM₀_mem : ∀ e, e ∈ M₀ ↔ Sum.inl e ∈ M' := fun e => by simp [M₀]
  have hM₀ : I.graph.IsMatching M₀ := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      exact Sum.inl.inj (hM'.uEnd_inj (.inl e₁) ((hM₀_mem e₁).1 h₁) (.inl e₂) ((hM₀_mem e₂).1 h₂)
        (congrArg Sum.inl hu))
    · intro e₁ h₁ e₂ h₂ hw
      exact Sum.inl.inj (hM'.wEnd_inj (.inl e₁) ((hM₀_mem e₁).1 h₁) (.inl e₂) ((hM₀_mem e₂).1 h₂)
        (congrArg Sum.inl hw))
  -- Size bound: `M'.card ≤ Fintype.card U + M₀.card`.
  have hCard₀ : M'.card ≤ Fintype.card U + M₀.card := by
    let M'_orig := M'.filter fun d => d.isLeft
    let M'_new := M'.filter fun d => !d.isLeft
    have hsplit : M'.card = M'_orig.card + M'_new.card := by
      have := Finset.card_filter_add_card_filter_not (s := M') (p := fun d => d.isLeft)
      simpa [M'_orig, M'_new] using this.symm
    have hOrigEq : M'_orig = M₀.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext d; rcases d with e | d <;> simp [M'_orig, M₀]
    have hOrigCard : M'_orig.card = M₀.card := by rw [hOrigEq, Finset.card_map]
    have hNewLe : M'_new.card ≤ Fintype.card U := by
      have hinj : Set.InjOn G'.graph.wEnd (M'_new : Set _) :=
        fun d₁ h₁ d₂ h₂ hw => hM'.wEnd_inj d₁ (Finset.mem_of_mem_filter _ h₁)
          d₂ (Finset.mem_of_mem_filter _ h₂) hw
      have hsub : M'_new.image G'.graph.wEnd ⊆
          (Finset.univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro w hw
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hw
        rcases d with e | u | u
        · simp [M'_new] at hd
        · exact Finset.mem_map.2 ⟨u, Finset.mem_univ u, rfl⟩
        · exact Finset.mem_map.2 ⟨u, Finset.mem_univ u, rfl⟩
      calc M'_new.card = (M'_new.image G'.graph.wEnd).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
            Finset.card_le_card hsub
        _ = Fintype.card U := by rw [Finset.card_map, Finset.card_univ]
    omega
  -- Induced subgraph `I_H` on edges whose endpoints are unmatched in `M₀`.
  let E_H := { e : E // ¬ I.graph.MatchedU M₀ (I.graph.uEnd e) ∧
    ¬ I.graph.MatchedW M₀ (I.graph.wEnd e) }
  let I_H : PrefInstance U W E_H :=
    { graph := { uEnd := fun e => I.graph.uEnd e.1, wEnd := fun e => I.graph.wEnd e.1 }
      valU := fun e => I.valU e.1
      valW := fun e => I.valW e.1
      emptyU := I.emptyU
      emptyW := I.emptyW
      valU_nonneg := fun e => I.valU_nonneg e.1
      valW_nonneg := fun e => I.valW_nonneg e.1
      emptyU_nonpos := I.emptyU_nonpos
      emptyW_nonpos := I.emptyW_nonpos }
  obtain ⟨N_H, hNH_stab⟩ := exists_isWeaklyStable I_H
  let M₁ : Finset E := N_H.map ⟨Subtype.val, Subtype.val_injective⟩
  let M : Finset E := M₀ ∪ M₁
  have hM₁_unm : ∀ e ∈ M₁, ¬ I.graph.MatchedU M₀ (I.graph.uEnd e) ∧
      ¬ I.graph.MatchedW M₀ (I.graph.wEnd e) := by
    intro e he
    obtain ⟨⟨e', h'⟩, _, rfl⟩ := Finset.mem_map.1 he
    exact h'
  have hM : I.graph.IsMatching M := by
    constructor
    · intro e₁ h₁ e₂ h₂ hu
      rcases Finset.mem_union.1 h₁ with h₁ | h₁ <;> rcases Finset.mem_union.1 h₂ with h₂ | h₂
      · exact hM₀.uEnd_inj e₁ h₁ e₂ h₂ hu
      · exfalso; exact (hM₁_unm e₂ h₂).1 (BipartiteGraph.matchedU_iff.2 ⟨e₁, h₁, hu⟩)
      · exfalso; exact (hM₁_unm e₁ h₁).1 (BipartiteGraph.matchedU_iff.2 ⟨e₂, h₂, hu.symm⟩)
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.1 h₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.1 h₂
        exact congrArg Subtype.val (hNH_stab.isMatching.uEnd_inj x₁ hx₁ x₂ hx₂ hu)
    · intro e₁ h₁ e₂ h₂ hw
      rcases Finset.mem_union.1 h₁ with h₁ | h₁ <;> rcases Finset.mem_union.1 h₂ with h₂ | h₂
      · exact hM₀.wEnd_inj e₁ h₁ e₂ h₂ hw
      · exfalso; exact (hM₁_unm e₂ h₂).2 (BipartiteGraph.matchedW_iff.2 ⟨e₁, h₁, hw⟩)
      · exfalso; exact (hM₁_unm e₁ h₁).2 (BipartiteGraph.matchedW_iff.2 ⟨e₂, h₂, hw.symm⟩)
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.1 h₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.1 h₂
        exact congrArg Subtype.val (hNH_stab.isMatching.wEnd_inj x₁ hx₁ x₂ hx₂ hw)
  have hCard : M'.card ≤ Fintype.card U + M.card :=
    le_trans hCard₀ (Nat.add_le_add_left (Finset.card_le_card Finset.subset_union_left) _)
  -- Helper: every `z_v` is matched in `M'` (by maximality of `M'`).
  have hZ_matched : ∀ v : U, Sum.inr (Sum.inl v) ∈ M' ∨ Sum.inr (Sum.inr v) ∈ M' := by
    intro v
    by_contra h
    push Not at h
    have huUnm : ¬ G'.graph.MatchedU M' (.inr v) := by
      rw [BipartiteGraph.matchedU_iff]
      rintro ⟨d, hd, hdu⟩
      rcases d with e | v' | v'
      · cases hdu
      · cases hdu
      · cases hdu; exact h.2 hd
    have hwUnm : ¬ G'.graph.MatchedW M' (.inr v) := by
      rw [BipartiteGraph.matchedW_iff]
      rintro ⟨d, hd, hdw⟩
      rcases d with e | v' | v'
      · cases hdw
      · cases hdw; exact h.1 hd
      · cases hdw; exact h.2 hd
    have hmax := (BipartiteGraph.isMaximalMatching_iff.1 hM'max).2 (.inr (.inr v))
    rcases hmax with h1 | h2
    · exact huUnm h1
    · exact hwUnm h2
  -- Helper: if `u` is matched in `M₀` via `e_u`, then `z'_u` is matched to `z_u`.
  have hZ_of_M₀ : ∀ {u : U} {eu : E}, eu ∈ M₀ → I.graph.uEnd eu = u →
      Sum.inr (Sum.inr u) ∈ M' := by
    intro u eu heu hu
    rcases hZ_matched u with h1 | h2
    · exfalso
      have hEq := hM'.uEnd_inj (.inl eu) ((hM₀_mem eu).1 heu) (.inr (.inl u)) h1
        (congrArg Sum.inl hu)
      cases hEq
    · exact h2
  -- Prove `I.IsWeaklyStable M`.
  refine ⟨M, ⟨hM, fun e ⟨heNotM, huBlock, hwBlock⟩ => ?_⟩, hCard⟩
  let u := I.graph.uEnd e
  let w := I.graph.wEnd e
  -- First, at least one of `u, w` is matched in `M₀`, else `e` blocks `N_H` in `I_H`.
  have hOneM₀ : I.graph.MatchedU M₀ u ∨ I.graph.MatchedW M₀ w := by
    by_contra h
    push Not at h
    let eH : E_H := ⟨e, h.1, h.2⟩
    have heHNot : eH ∉ N_H := fun hmem =>
      heNotM (Finset.mem_union_right _ (Finset.mem_map.2 ⟨eH, hmem, rfl⟩))
    have hpuEq : I.graph.partnerU M u = Option.map Subtype.val (I_H.graph.partnerU N_H u) := by
      cases hp : I_H.graph.partnerU N_H u with
      | none =>
        rw [Option.map_none, I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨f, hf, hfu⟩
        rcases Finset.mem_union.1 hf with hf0 | hf1
        · exact h.1 (BipartiteGraph.matchedU_iff.2 ⟨f, hf0, hfu⟩)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hf1
          exact (I_H.graph.partnerU_eq_none_iff.1 hp) (BipartiteGraph.matchedU_iff.2 ⟨x, hx, hfu⟩)
      | some x =>
        rw [Option.map_some, (I.graph.partnerU_eq_some_iff hM)]
        have hx := (I_H.graph.partnerU_eq_some_iff hNH_stab.isMatching).1 hp
        exact ⟨Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, hx.1, rfl⟩), hx.2⟩
    have hpwEq : I.graph.partnerW M w = Option.map Subtype.val (I_H.graph.partnerW N_H w) := by
      cases hp : I_H.graph.partnerW N_H w with
      | none =>
        rw [Option.map_none, I.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨f, hf, hfw⟩
        rcases Finset.mem_union.1 hf with hf0 | hf1
        · exact h.2 (BipartiteGraph.matchedW_iff.2 ⟨f, hf0, hfw⟩)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hf1
          exact (I_H.graph.partnerW_eq_none_iff.1 hp) (BipartiteGraph.matchedW_iff.2 ⟨x, hx, hfw⟩)
      | some x =>
        rw [Option.map_some, (I.graph.partnerW_eq_some_iff hM)]
        have hx := (I_H.graph.partnerW_eq_some_iff hNH_stab.isMatching).1 hp
        exact ⟨Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, hx.1, rfl⟩), hx.2⟩
    apply hNH_stab.no_blocking eH
    refine ⟨heHNot, ?_, ?_⟩
    · change I_H.valOptU u (I_H.graph.partnerU N_H u) < I.valU e
      rw [hpuEq] at huBlock
      cases hp : I_H.graph.partnerU N_H u with
      | none => simpa [hp] using huBlock
      | some x => simpa [hp] using huBlock
    · change I_H.valOptW w (I_H.graph.partnerW N_H w) < I.valW e
      rw [hpwEq] at hwBlock
      cases hp : I_H.graph.partnerW N_H w with
      | none => simpa [hp] using hwBlock
      | some x => simpa [hp] using hwBlock
  -- Case split on whether `w` is matched in `M₀`.
  by_cases hwM₀ : I.graph.MatchedW M₀ w
  · -- `w` is matched in `M₀` via some `ew = (u', w)`.
    obtain ⟨ew, hewM₀, heww⟩ := BipartiteGraph.matchedW_iff.1 hwM₀
    have hewM' : Sum.inl ew ∈ M' := (hM₀_mem ew).1 hewM₀
    let u' := I.graph.uEnd ew
    have hz'u' : Sum.inr (Sum.inr u') ∈ M' := hZ_of_M₀ hewM₀ rfl
    have hpwM : I.graph.partnerW M w = some ew :=
      (I.graph.partnerW_eq_some_iff hM).2 ⟨Finset.mem_union_left _ hewM₀, heww⟩
    rw [hpwM, PrefInstance.valOptW_some] at hwBlock
    have hpwM' : G'.graph.partnerW M' (.inl w) = some (.inl ew) :=
      (G'.graph.partnerW_eq_some_iff hM').2 ⟨hewM', congrArg Sum.inl heww⟩
    -- Now split on `G'.graph.partnerU M' (.inl u)`.
    cases hpuM' : G'.graph.partnerU M' (.inl u) with
    | none =>
      -- Subcase B1: `u` is unmatched in `M'`. Let `N' = insert (.inl e) (M'.erase (.inl ew))`.
      have hneUU' : u ≠ u' := fun hEq =>
        (BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hpuM'))
          ⟨.inl ew, hewM', congrArg Sum.inl hEq.symm⟩
      let N' : Finset (E ⊕ U ⊕ U) := insert (.inl e) (M'.erase (.inl ew))
      have hN' : G'.graph.IsMatching N' := by
        constructor
        · intro d₁ h₁ d₂ h₂ hu'
          rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
            rcases Finset.mem_insert.1 h₂ with rfl | h₂
          · rfl
          · exfalso
            exact (BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hpuM'))
              ⟨d₂, Finset.mem_of_mem_erase h₂, hu'.symm⟩
          · exfalso
            exact (BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hpuM'))
              ⟨d₁, Finset.mem_of_mem_erase h₁, hu'⟩
          · exact hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hu'
        · intro d₁ h₁ d₂ h₂ hw'
          rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
            rcases Finset.mem_insert.1 h₂ with rfl | h₂
          · rfl
          · exfalso
            have hEq := hM'.wEnd_inj d₂ (Finset.mem_of_mem_erase h₂) (.inl ew) hewM'
              (hw'.symm.trans (congrArg Sum.inl heww.symm))
            exact (Finset.mem_erase.1 h₂).1 hEq
          · exfalso
            have hEq := hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁) (.inl ew) hewM'
              (hw'.trans (congrArg Sum.inl heww.symm))
            exact (Finset.mem_erase.1 h₁).1 hEq
          · exact hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hw'
      have hDelta := hM'pop.2 N' hN'
      have hSU : ∀ x ∉ ({Sum.inl u, Sum.inl u'} : Finset (U ⊕ U)),
          G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        cases hp : G'.graph.partnerU M' x with
        | none =>
          symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨d, hd, hdx⟩
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hx.1 hdx.symm
          · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp) ⟨d,
            Finset.mem_of_mem_erase hd, hdx⟩
        | some d =>
          have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
          have hne : d ≠ .inl ew := fun h => hx.2 (by rw [← hd.2, h]; rfl)
          symm; exact (G'.graph.partnerU_eq_some_iff hN').2
            ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
      have hSW : ∀ y ∉ ({Sum.inl w} : Finset (W ⊕ U)),
          G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
        intro y hy
        simp only [Finset.mem_singleton] at hy
        cases hp : G'.graph.partnerW M' y with
        | none =>
          symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨d, hd, hdy⟩
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hy hdy.symm
          · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp) ⟨d,
            Finset.mem_of_mem_erase hd, hdy⟩
        | some d =>
          have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
          have hne : d ≠ .inl ew := fun h =>
            hy (by rw [← hd.2, h]; exact congrArg Sum.inl heww)
          symm; exact (G'.graph.partnerW_eq_some_iff hN').2
            ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
      rw [deltaVoteWeak_eq_sum_changed G' M' N' {Sum.inl u, Sum.inl u'} {Sum.inl w} hSU hSW,
          Finset.sum_pair (fun h => hneUU' (Sum.inl.inj h)), Finset.sum_singleton] at hDelta
      have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
        apply voteWeakU_eq_neg_one_of_lt
        have hnu : G'.graph.partnerU N' (.inl u) = some (.inl e) :=
          (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
        rw [hpuM', hnu, PrefInstance.valOptU_none, PrefInstance.valOptU_some]
        exact hacc.1 e
      have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
        apply voteWeakW_eq_neg_one_of_lt
        have hnw : G'.graph.partnerW N' (.inl w) = some (.inl e) :=
          (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
        rw [hpwM', hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
        exact hwBlock
      have hvu' : G'.voteWeakU M' N' (.inl u') ≤ 1 := G'.voteWeakU_le_one M' N' (.inl u')
      omega
    | some du =>
      have hdu := (G'.graph.partnerU_eq_some_iff hM').1 hpuM'
      rcases du with eu | v | v
      · -- Subcase B2: `u` is matched in `M₀` via `eu`.
        have heuM₀ : eu ∈ M₀ := (hM₀_mem eu).2 hdu.1
        have heuu : I.graph.uEnd eu = u := Sum.inl.inj hdu.2
        have hpuM : I.graph.partnerU M u = some eu :=
          (I.graph.partnerU_eq_some_iff hM).2 ⟨Finset.mem_union_left _ heuM₀, heuu⟩
        rw [hpuM, PrefInstance.valOptU_some] at huBlock
        by_cases hEqUU' : u = u'
        · -- Subcase B2a: `u = u'` (parallel edges `ew` and `e`).
          have hEqE : eu = ew := hM₀.uEnd_inj eu heuM₀ ew hewM₀ (heuu.trans hEqUU')
          subst hEqE
          let N' : Finset (E ⊕ U ⊕ U) := insert (.inl e) (M'.erase (.inl eu))
          have hN' : G'.graph.IsMatching N' := by
            constructor
            · intro d₁ h₁ d₂ h₂ hu'
              rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · exfalso
                have hEq := hM'.uEnd_inj d₂ (Finset.mem_of_mem_erase h₂) (.inl eu) hdu.1
                  (hu'.symm.trans hdu.2.symm)
                exact (Finset.mem_erase.1 h₂).1 hEq
              · exfalso
                have hEq := hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁) (.inl eu) hdu.1
                  (hu'.trans hdu.2.symm)
                exact (Finset.mem_erase.1 h₁).1 hEq
              · exact hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁)
                  d₂ (Finset.mem_of_mem_erase h₂) hu'
            · intro d₁ h₁ d₂ h₂ hw'
              rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · exfalso
                have hEq := hM'.wEnd_inj d₂ (Finset.mem_of_mem_erase h₂) (.inl eu) hewM'
                  (hw'.symm.trans (congrArg Sum.inl heww.symm))
                exact (Finset.mem_erase.1 h₂).1 hEq
              · exfalso
                have hEq := hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁) (.inl eu) hewM'
                  (hw'.trans (congrArg Sum.inl heww.symm))
                exact (Finset.mem_erase.1 h₁).1 hEq
              · exact hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁)
                  d₂ (Finset.mem_of_mem_erase h₂) hw'
          have hDelta := hM'pop.2 N' hN'
          have hSU : ∀ x ∉ ({Sum.inl u} : Finset (U ⊕ U)),
              G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
            intro x hx
            simp only [Finset.mem_singleton] at hx
            cases hp : G'.graph.partnerU M' x with
            | none =>
              symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
              rintro ⟨d, hd, hdx⟩
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hx hdx.symm
              · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp) ⟨d,
                Finset.mem_of_mem_erase hd, hdx⟩
            | some d =>
              have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
              have hne : d ≠ .inl eu := fun h => hx (by rw [← hd.2, h, hdu.2])
              symm; exact (G'.graph.partnerU_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
          have hSW : ∀ y ∉ ({Sum.inl w} : Finset (W ⊕ U)),
              G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
            intro y hy
            simp only [Finset.mem_singleton] at hy
            cases hp : G'.graph.partnerW M' y with
            | none =>
              symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
              rintro ⟨d, hd, hdy⟩
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hy hdy.symm
              · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp) ⟨d,
                Finset.mem_of_mem_erase hd, hdy⟩
            | some d =>
              have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
              have hne : d ≠ .inl eu := fun h =>
                hy (by rw [← hd.2, h]; exact congrArg Sum.inl heww)
              symm; exact (G'.graph.partnerW_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
          rw [deltaVoteWeak_eq_sum_changed G' M' N' {Sum.inl u} {Sum.inl w} hSU hSW,
              Finset.sum_singleton, Finset.sum_singleton] at hDelta
          have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
            apply voteWeakU_eq_neg_one_of_lt
            have hnu : G'.graph.partnerU N' (.inl u) = some (.inl e) :=
              (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
            rw [hpuM', hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            exact huBlock
          have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
            apply voteWeakW_eq_neg_one_of_lt
            have hnw : G'.graph.partnerW N' (.inl w) = some (.inl e) :=
              (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
            rw [hpwM', hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            exact hwBlock
          omega
        · -- Subcase B2b: `u ≠ u'`. Swap `(u, w₁), (u', w), (z'_{u'}, z_{u'})`.
          let w₁ := I.graph.wEnd eu
          have hneWW₁ : w ≠ w₁ := fun h => hEqUU' (by
            have hEq := hM₀.wEnd_inj ew hewM₀ eu heuM₀ (heww.trans h)
            rw [← heuu, ← hEq])
          let base := ((M'.erase (.inl eu)).erase (.inl ew)).erase (.inr (.inr u'))
          let N' : Finset (E ⊕ U ⊕ U) := insert (.inl e) (insert (.inr (.inl u')) base)
          have hbase_mem : ∀ d ∈ base, d ∈ M' ∧ d ≠ .inl eu ∧ d ≠ .inl ew ∧
              d ≠ .inr (.inr u') := fun d hd => by
            simp only [base, Finset.mem_erase] at hd
            exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
          have hN' : G'.graph.IsMatching N' := by
            constructor
            · intro d₁ h₁ d₂ h₂ hu'
              rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · exact False.elim (hEqUU' (Sum.inl.inj hu'))
                · obtain ⟨hm, hneu, _, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hneu (hM'.uEnd_inj d₂ hm (.inl eu) hdu.1
                    (hu'.symm.trans hdu.2.symm)))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · exact False.elim (hEqUU' (Sum.inl.inj hu').symm)
                · obtain ⟨hm, hneu, _, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hneu (hM'.uEnd_inj d₁ hm (.inl eu) hdu.1
                    (hu'.trans hdu.2.symm)))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                  rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · rfl
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnew (hM'.uEnd_inj d₂ hm (.inl ew) hewM' hu'.symm))
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnew (hM'.uEnd_inj d₁ hm (.inl ew) hewM' hu'))
                · exact hM'.uEnd_inj d₁ (hbase_mem d₁ h₁).1 d₂ (hbase_mem d₂ h₂).1 hu'
            · intro d₁ h₁ d₂ h₂ hw'
              rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · cases hw'
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnew (hM'.wEnd_inj d₂ hm (.inl ew) hewM'
                    (hw'.symm.trans (congrArg Sum.inl heww.symm))))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · cases hw'
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnew (hM'.wEnd_inj d₁ hm (.inl ew) hewM'
                    (hw'.trans (congrArg Sum.inl heww.symm))))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                  rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · rfl
                · obtain ⟨hm, _, _, hnz⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnz (hM'.wEnd_inj d₂ hm (.inr (.inr u')) hz'u' hw'.symm))
                · obtain ⟨hm, _, _, hnz⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnz (hM'.wEnd_inj d₁ hm (.inr (.inr u')) hz'u' hw'))
                · exact hM'.wEnd_inj d₁ (hbase_mem d₁ h₁).1 d₂ (hbase_mem d₂ h₂).1 hw'
          have hDelta := hM'pop.2 N' hN'
          let SU : Finset (U ⊕ U) := {Sum.inl u, Sum.inl u', Sum.inr u'}
          let SW : Finset (W ⊕ U) := {Sum.inl w, Sum.inl w₁, Sum.inr u'}
          have hSU : ∀ x ∉ SU, G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
            intro x hx
            simp only [SU, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            cases hp : G'.graph.partnerU M' x with
            | none =>
              symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
              rintro ⟨d, hd, hdx⟩
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hx.1 hdx.symm
              · rcases Finset.mem_insert.1 hd with rfl | hd
                · exact hx.2.1 hdx.symm
                · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp) ⟨d,
                  (hbase_mem d hd).1, hdx⟩
            | some d =>
              have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
              have h1 : d ≠ .inl eu := fun h => hx.1 (by rw [← hd.2, h, hdu.2])
              have h2 : d ≠ .inl ew := fun h => hx.2.1 (by rw [← hd.2, h]; rfl)
              have h3 : d ≠ .inr (.inr u') := fun h => hx.2.2 (by rw [← hd.2, h]; rfl)
              symm; exact (G'.graph.partnerU_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (by simp [base, hd.1, h1, h2, h3])), hd.2⟩
          have hSW : ∀ y ∉ SW, G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
            intro y hy
            simp only [SW, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            cases hp : G'.graph.partnerW M' y with
            | none =>
              symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
              rintro ⟨d, hd, hdy⟩
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hy.1 hdy.symm
              · rcases Finset.mem_insert.1 hd with rfl | hd
                · exact hy.2.2 hdy.symm
                · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp) ⟨d,
                  (hbase_mem d hd).1, hdy⟩
            | some d =>
              have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
              have h1 : d ≠ .inl eu := fun h => hy.2.1 (by rw [← hd.2, h]; rfl)
              have h2 : d ≠ .inl ew :=
                fun h => hy.1 (by rw [← hd.2, h]; exact congrArg Sum.inl heww)
              have h3 : d ≠ .inr (.inr u') := fun h => hy.2.2 (by rw [← hd.2, h]; rfl)
              symm; exact (G'.graph.partnerW_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (by simp [base, hd.1, h1, h2, h3])), hd.2⟩
          rw [deltaVoteWeak_eq_sum_changed G' M' N' SU SW hSU hSW] at hDelta
          have hSumU : ∑ x ∈ SU, G'.voteWeakU M' N' x =
              G'.voteWeakU M' N' (.inl u) + G'.voteWeakU M' N' (.inl u') +
                G'.voteWeakU M' N' (.inr u') := by
            dsimp only [SU]
            rw [Finset.sum_insert (by simp [hEqUU']), Finset.sum_pair (by simp)]
            ring
          have hSumW : ∑ y ∈ SW, G'.voteWeakW M' N' y =
              G'.voteWeakW M' N' (.inl w) + G'.voteWeakW M' N' (.inl w₁) +
                G'.voteWeakW M' N' (.inr u') := by
            dsimp only [SW]
            rw [Finset.sum_insert (by simp [hneWW₁]), Finset.sum_pair (by simp)]
            ring
          rw [hSumU, hSumW] at hDelta
          have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
            apply voteWeakU_eq_neg_one_of_lt
            have hnu : G'.graph.partnerU N' (.inl u) = some (.inl e) :=
              (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
            rw [hpuM', hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            exact huBlock
          have hvu' : G'.voteWeakU M' N' (.inl u') = -1 := by
            apply voteWeakU_eq_neg_one_of_lt
            have hpu' : G'.graph.partnerU M' (.inl u') = some (.inl ew) :=
              (G'.graph.partnerU_eq_some_iff hM').2 ⟨hewM', rfl⟩
            have hnu' : G'.graph.partnerU N' (.inl u') = some (.inr (.inl u')) :=
              (G'.graph.partnerU_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
            rw [hpu', hnu', PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            exact valU_lt_topValU I ew
          have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
            apply voteWeakW_eq_neg_one_of_lt
            have hnw : G'.graph.partnerW N' (.inl w) = some (.inl e) :=
              (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
            rw [hpwM', hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            exact hwBlock
          have hvzu' : G'.voteWeakW M' N' (.inr u') = -1 := by
            apply voteWeakW_eq_neg_one_of_lt
            have hpz : G'.graph.partnerW M' (.inr u') = some (.inr (.inr u')) :=
              (G'.graph.partnerW_eq_some_iff hM').2 ⟨hz'u', rfl⟩
            have hnz : G'.graph.partnerW N' (.inr u') = some (.inr (.inl u')) :=
              (G'.graph.partnerW_eq_some_iff hN').2
                ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
            rw [hpz, hnz, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            change (1 : ℝ) < 2; norm_num
          have h1 := G'.voteWeakU_le_one M' N' (.inr u')
          have h2 := G'.voteWeakW_le_one M' N' (.inl w₁)
          omega
      · -- Subcase B3: `u` is matched to `z_u` in `M'` (so `v = u`).
        have hvuEq : v = u := Sum.inl.inj hdu.2
        subst hvuEq
        have hneUU' : u ≠ u' := fun h => by
          have hEq := hM'.uEnd_inj (.inr (.inl u)) hdu.1 (.inl ew) hewM' (congrArg Sum.inl h)
          cases hEq
        have hz'uUnm : G'.graph.partnerU M' (.inr u) = none := by
          rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨d, hd, hdx⟩
          rcases d with _ | _ | v'
          · cases hdx
          · cases hdx
          · cases hdx
            have hEq := hM'.wEnd_inj (.inr (.inr u)) hd (.inr (.inl u)) hdu.1 rfl
            cases hEq
        let base := ((M'.erase (.inr (.inl u))).erase (.inl ew)).erase (.inr (.inr u'))
        let N' : Finset (E ⊕ U ⊕ U) :=
          insert (.inl e) (insert (.inr (.inr u)) (insert (.inr (.inl u')) base))
        have hbase_mem : ∀ d ∈ base, d ∈ M' ∧ d ≠ .inr (.inl u) ∧ d ≠ .inl ew ∧
            d ≠ .inr (.inr u') := fun d hd => by
          simp only [base, Finset.mem_erase] at hd
          exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
        have hN' : G'.graph.IsMatching N' := by
          constructor
          · intro d₁ h₁ d₂ h₂ hu'
            rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂
            · rfl
            · rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · cases hu'
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · exact False.elim (hneUU' (Sum.inl.inj hu'))
                · obtain ⟨hm, hnz, _, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnz (hM'.uEnd_inj d₂ hm (.inr (.inl u)) hdu.1 hu'.symm))
            · rcases Finset.mem_insert.1 h₁ with rfl | h₁
              · cases hu'
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · exact False.elim (hneUU' (Sum.inl.inj hu').symm)
                · obtain ⟨hm, hnz, _, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnz (hM'.uEnd_inj d₁ hm (.inr (.inl u)) hdu.1 hu'))
            · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · cases hu'
                · exfalso
                  exact (BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hz'uUnm))
                    ⟨d₂, (hbase_mem d₂ h₂).1, hu'.symm⟩
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · cases hu'
                · exfalso
                  exact (BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hz'uUnm))
                    ⟨d₁, (hbase_mem d₁ h₁).1, hu'⟩
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                  rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · rfl
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnew (hM'.uEnd_inj d₂ hm (.inl ew) hewM' hu'.symm))
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnew (hM'.uEnd_inj d₁ hm (.inl ew) hewM' hu'))
                · exact hM'.uEnd_inj d₁ (hbase_mem d₁ h₁).1 d₂ (hbase_mem d₂ h₂).1 hu'
          · intro d₁ h₁ d₂ h₂ hw'
            rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
              rcases Finset.mem_insert.1 h₂ with rfl | h₂
            · rfl
            · rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · cases hw'
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · cases hw'
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnew (hM'.wEnd_inj d₂ hm (.inl ew) hewM'
                    (hw'.symm.trans (congrArg Sum.inl heww.symm))))
            · rcases Finset.mem_insert.1 h₁ with rfl | h₁
              · cases hw'
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · cases hw'
                · obtain ⟨hm, _, hnew, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnew (hM'.wEnd_inj d₁ hm (.inl ew) hewM'
                    (hw'.trans (congrArg Sum.inl heww.symm))))
            · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                rcases Finset.mem_insert.1 h₂ with rfl | h₂
              · rfl
              · rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · exact False.elim (hneUU' (Sum.inr.inj hw'))
                · obtain ⟨hm, hnz, _, _⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnz (hM'.wEnd_inj d₂ hm (.inr (.inl u)) hdu.1 hw'.symm))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁
                · exact False.elim (hneUU' (Sum.inr.inj hw').symm)
                · obtain ⟨hm, hnz, _, _⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnz (hM'.wEnd_inj d₁ hm (.inr (.inl u)) hdu.1 hw'))
              · rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
                  rcases Finset.mem_insert.1 h₂ with rfl | h₂
                · rfl
                · obtain ⟨hm, _, _, hnz⟩ := hbase_mem d₂ h₂
                  exact False.elim (hnz (hM'.wEnd_inj d₂ hm (.inr (.inr u')) hz'u' hw'.symm))
                · obtain ⟨hm, _, _, hnz⟩ := hbase_mem d₁ h₁
                  exact False.elim (hnz (hM'.wEnd_inj d₁ hm (.inr (.inr u')) hz'u' hw'))
                · exact hM'.wEnd_inj d₁ (hbase_mem d₁ h₁).1 d₂ (hbase_mem d₂ h₂).1 hw'
        have hDelta := hM'pop.2 N' hN'
        let SU : Finset (U ⊕ U) := {Sum.inl u, Sum.inr u, Sum.inl u', Sum.inr u'}
        let SW : Finset (W ⊕ U) := {Sum.inl w, Sum.inr u, Sum.inr u'}
        have hSU : ∀ x ∉ SU, G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
          intro x hx
          simp only [SU, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          cases hp : G'.graph.partnerU M' x with
          | none =>
            symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
            rintro ⟨d, hd, hdx⟩
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact hx.1 hdx.symm
            · rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hx.2.1 hdx.symm
              · rcases Finset.mem_insert.1 hd with rfl | hd
                · exact hx.2.2.1 hdx.symm
                · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp) ⟨d,
                  (hbase_mem d hd).1, hdx⟩
          | some d =>
            have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
            have h1 : d ≠ .inr (.inl u) := fun h => hx.1 (by rw [← hd.2, h]; rfl)
            have h2 : d ≠ .inl ew := fun h => hx.2.2.1 (by rw [← hd.2, h]; rfl)
            have h3 : d ≠ .inr (.inr u') := fun h => hx.2.2.2 (by rw [← hd.2, h]; rfl)
            symm; exact (G'.graph.partnerU_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (by simp [base, hd.1, h1, h2, h3]))), hd.2⟩
        have hSW : ∀ y ∉ SW, G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
          intro y hy
          simp only [SW, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          cases hp : G'.graph.partnerW M' y with
          | none =>
            symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
            rintro ⟨d, hd, hdy⟩
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact hy.1 hdy.symm
            · rcases Finset.mem_insert.1 hd with rfl | hd
              · exact hy.2.1 hdy.symm
              · rcases Finset.mem_insert.1 hd with rfl | hd
                · exact hy.2.2 hdy.symm
                · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp) ⟨d,
                  (hbase_mem d hd).1, hdy⟩
          | some d =>
            have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
            have h1 : d ≠ .inr (.inl u) := fun h => hy.2.1 (by rw [← hd.2, h]; rfl)
            have h2 : d ≠ .inl ew := fun h => hy.1 (by rw [← hd.2, h]; exact congrArg Sum.inl heww)
            have h3 : d ≠ .inr (.inr u') := fun h => hy.2.2 (by rw [← hd.2, h]; rfl)
            symm; exact (G'.graph.partnerW_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (by simp [base, hd.1, h1, h2, h3]))), hd.2⟩
        rw [deltaVoteWeak_eq_sum_changed G' M' N' SU SW hSU hSW] at hDelta
        have hSumU : ∑ x ∈ SU, G'.voteWeakU M' N' x =
            G'.voteWeakU M' N' (.inl u) + G'.voteWeakU M' N' (.inr u) +
              G'.voteWeakU M' N' (.inl u') + G'.voteWeakU M' N' (.inr u') := by
          dsimp only [SU]
          rw [Finset.sum_insert (by simp [hneUU']), Finset.sum_insert (by simp [hneUU']),
            Finset.sum_pair (by simp)]
          ring
        have hSumW : ∑ y ∈ SW, G'.voteWeakW M' N' y =
            G'.voteWeakW M' N' (.inl w) + G'.voteWeakW M' N' (.inr u) +
              G'.voteWeakW M' N' (.inr u') := by
          dsimp only [SW]
          rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp [hneUU'])]
          ring
        rw [hSumU, hSumW] at hDelta
        have hvz'u : G'.voteWeakU M' N' (.inr u) = -1 := by
          apply voteWeakU_eq_neg_one_of_lt
          have hnz' : G'.graph.partnerU N' (.inr u) = some (.inr (.inr u)) :=
            (G'.graph.partnerU_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
          rw [hz'uUnm, hnz', PrefInstance.valOptU_none, PrefInstance.valOptU_some]
          change (-1 : ℝ) < 1; norm_num
        have hvu' : G'.voteWeakU M' N' (.inl u') = -1 := by
          apply voteWeakU_eq_neg_one_of_lt
          have hpu' : G'.graph.partnerU M' (.inl u') = some (.inl ew) :=
            (G'.graph.partnerU_eq_some_iff hM').2 ⟨hewM', rfl⟩
          have hnu' : G'.graph.partnerU N' (.inl u') = some (.inr (.inl u')) :=
            (G'.graph.partnerU_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                rfl⟩
          rw [hpu', hnu', PrefInstance.valOptU_some, PrefInstance.valOptU_some]
          exact valU_lt_topValU I ew
        have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
          apply voteWeakW_eq_neg_one_of_lt
          have hnw : G'.graph.partnerW N' (.inl w) = some (.inl e) :=
            (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
          rw [hpwM', hnw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
          exact hwBlock
        have hvzu' : G'.voteWeakW M' N' (.inr u') = -1 := by
          apply voteWeakW_eq_neg_one_of_lt
          have hpz : G'.graph.partnerW M' (.inr u') = some (.inr (.inr u')) :=
            (G'.graph.partnerW_eq_some_iff hM').2 ⟨hz'u', rfl⟩
          have hnz : G'.graph.partnerW N' (.inr u') = some (.inr (.inl u')) :=
            (G'.graph.partnerW_eq_some_iff hN').2
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                rfl⟩
          rw [hpz, hnz, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
          change (1 : ℝ) < 2; norm_num
        have h1 := G'.voteWeakU_le_one M' N' (.inl u)
        have h2 := G'.voteWeakU_le_one M' N' (.inr u')
        have h3 := G'.voteWeakW_le_one M' N' (.inr u)
        omega
      · cases hdu.2
  · -- Case A: `w` is unmatched in `M₀` (hence in `M'`), so `u` MUST be matched in `M₀` via `eu`.
    have huM₀ : I.graph.MatchedU M₀ u := hOneM₀.resolve_right hwM₀
    obtain ⟨eu, heuM₀, heuu⟩ := BipartiteGraph.matchedU_iff.1 huM₀
    have heuM' : Sum.inl eu ∈ M' := (hM₀_mem eu).1 heuM₀
    have hpuM : I.graph.partnerU M u = some eu :=
      (I.graph.partnerU_eq_some_iff hM).2 ⟨Finset.mem_union_left _ heuM₀, heuu⟩
    rw [hpuM, PrefInstance.valOptU_some] at huBlock
    have hpuM' : G'.graph.partnerU M' (.inl u) = some (.inl eu) :=
      (G'.graph.partnerU_eq_some_iff hM').2 ⟨heuM', congrArg Sum.inl heuu⟩
    have hpwM' : G'.graph.partnerW M' (.inl w) = none := by
      rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
      rintro ⟨d, hd, hdw⟩
      rcases d with f | _ | _
      · exact hwM₀ (BipartiteGraph.matchedW_iff.2 ⟨f, (hM₀_mem f).2 hd, Sum.inl.inj hdw⟩)
      · cases hdw
      · cases hdw
    let w₁ := I.graph.wEnd eu
    have hneWW₁ : w ≠ w₁ := fun h => hwM₀ (BipartiteGraph.matchedW_iff.2 ⟨eu, heuM₀, h.symm⟩)
    let N' : Finset (E ⊕ U ⊕ U) := insert (.inl e) (M'.erase (.inl eu))
    have hN' : G'.graph.IsMatching N' := by
      constructor
      · intro d₁ h₁ d₂ h₂ hu'
        rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.1 h₂ with rfl | h₂
        · rfl
        · exfalso
          have hEq := hM'.uEnd_inj d₂ (Finset.mem_of_mem_erase h₂) (.inl eu) heuM'
            (hu'.symm.trans (congrArg Sum.inl heuu.symm))
          exact (Finset.mem_erase.1 h₂).1 hEq
        · exfalso
          have hEq := hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁) (.inl eu) heuM'
            (hu'.trans (congrArg Sum.inl heuu.symm))
          exact (Finset.mem_erase.1 h₁).1 hEq
        · exact hM'.uEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hu'
      · intro d₁ h₁ d₂ h₂ hw'
        rcases Finset.mem_insert.1 h₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.1 h₂ with rfl | h₂
        · rfl
        · exfalso; exact (BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hpwM'))
            ⟨d₂, Finset.mem_of_mem_erase h₂, hw'.symm⟩
        · exfalso; exact (BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hpwM'))
            ⟨d₁, Finset.mem_of_mem_erase h₁, hw'⟩
        · exact hM'.wEnd_inj d₁ (Finset.mem_of_mem_erase h₁) d₂ (Finset.mem_of_mem_erase h₂) hw'
    have hDelta := hM'pop.2 N' hN'
    have hSU : ∀ x ∉ ({Sum.inl u} : Finset (U ⊕ U)),
        G'.graph.partnerU M' x = G'.graph.partnerU N' x := by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      cases hp : G'.graph.partnerU M' x with
      | none =>
        symm; rw [G'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨d, hd, hdx⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hx hdx.symm
        · exact BipartiteGraph.matchedU_iff.2.mt (G'.graph.partnerU_eq_none_iff.1 hp) ⟨d,
          Finset.mem_of_mem_erase hd, hdx⟩
      | some d =>
        have hd := (G'.graph.partnerU_eq_some_iff hM').1 hp
        have hne : d ≠ .inl eu := fun h => hx (by rw [← hd.2, h]; exact congrArg Sum.inl heuu)
        symm; exact (G'.graph.partnerU_eq_some_iff hN').2
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
    have hSW : ∀ y ∉ ({Sum.inl w, Sum.inl w₁} : Finset (W ⊕ U)),
        G'.graph.partnerW M' y = G'.graph.partnerW N' y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      cases hp : G'.graph.partnerW M' y with
      | none =>
        symm; rw [G'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨d, hd, hdy⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hy.1 hdy.symm
        · exact BipartiteGraph.matchedW_iff.2.mt (G'.graph.partnerW_eq_none_iff.1 hp) ⟨d,
          Finset.mem_of_mem_erase hd, hdy⟩
      | some d =>
        have hd := (G'.graph.partnerW_eq_some_iff hM').1 hp
        have hne : d ≠ .inl eu := fun h => hy.2 (by rw [← hd.2, h]; rfl)
        symm; exact (G'.graph.partnerW_eq_some_iff hN').2
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hd.1⟩), hd.2⟩
    rw [deltaVoteWeak_eq_sum_changed G' M' N' {Sum.inl u} {Sum.inl w, Sum.inl w₁} hSU hSW,
        Finset.sum_singleton, Finset.sum_pair (fun h => hneWW₁ (Sum.inl.inj h))] at hDelta
    have hvu : G'.voteWeakU M' N' (.inl u) = -1 := by
      apply voteWeakU_eq_neg_one_of_lt
      have hnu : G'.graph.partnerU N' (.inl u) = some (.inl e) :=
        (G'.graph.partnerU_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
      rw [hpuM', hnu, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
      exact huBlock
    have hvw : G'.voteWeakW M' N' (.inl w) = -1 := by
      apply voteWeakW_eq_neg_one_of_lt
      have hnw : G'.graph.partnerW N' (.inl w) = some (.inl e) :=
        (G'.graph.partnerW_eq_some_iff hN').2 ⟨Finset.mem_insert_self _ _, rfl⟩
      rw [hpwM', hnw, PrefInstance.valOptW_none, PrefInstance.valOptW_some]
      exact hacc.2 e
    have hvw₁ : G'.voteWeakW M' N' (.inl w₁) ≤ 1 := G'.voteWeakW_le_one M' N' (.inl w₁)
    omega

end

end Papers.arxiv_2310_12269
