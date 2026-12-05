module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.Defs
import Mathlib.Tactic.Linarith

/-!
# Automaton Gadgets `D` and `H` for Simulation and History-Determinism Hardness (§3–§4)

Constructs the deterministic parity automaton `buildD G` (`D`) and nondeterministic parity
automaton `buildH G` (`H`, containing a verbatim copy of `D`) associated to a 2-D parity game `G`
in Sections 3–4 (`main.tex:355–407`) of Keya Prakash, *"Checking History-Determinism is NP-hard for
Parity Automata"* (`arXiv:2310.13498`), together with their structural invariants, step-uniqueness
lemmas, and exact language characterization `buildD_language_iff`.

## Main definitions

* `Papers.arxiv_2310_13498.buildD`: deterministic parity automaton `D` for a 2-D parity game.
* `Papers.arxiv_2310_13498.buildH`: nondeterministic parity automaton `H` containing `D`.
* `Papers.arxiv_2310_13498.embedDToH`: verbatim embedding of `D`-steps into `H`-steps.
* `Papers.arxiv_2310_13498.playWord`: the ω-word `(e_i $ f_i)_{i ≥ 0}` associated to a play `ρ`.

## Main results

* `Papers.arxiv_2310_13498.buildD_wellFormed`, `Papers.arxiv_2310_13498.buildD_isDeterministic`,
  `Papers.arxiv_2310_13498.buildH_wellFormed`: structural properties of `D` and `H`.
* `Papers.arxiv_2310_13498.buildD_language_iff`: `L(D)` consists of words `(e_i $ f_i)` for
  plays satisfying `χ₁`.
* `Papers.arxiv_2310_13498.buildH_step_from_adam_unique`,
  `Papers.arxiv_2310_13498.buildH_step_from_eve_dollar`,
  `Papers.arxiv_2310_13498.buildH_step_from_choice_unique`,
  `Papers.arxiv_2310_13498.buildD_step_from_vert`,
  `Papers.arxiv_2310_13498.buildD_step_from_dollar`: local step-characterization lemmas.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Cslib

/-! ### Construction of `D` and `H` (§3, `main.tex:355–383`) -/

/-- Deterministic parity automaton `D` associated to a 2-D parity game `G` (§3).
States `0..n-1` represent `u_D` / `v_D` and `n..2n-1` represent `v_$`. Letters `0..m-1` represent
edges of `G` and letter `m` represents `$`. -/
@[expose] def buildD (G : TwoDimParityGame) : ParityAutomaton :=
  let n := G.owner.length
  let m := G.edges.length
  let dEdgeTrans := G.edges.zipIdx.map fun p ↦
    if G.owner.getD p.1.src false then
      { src := p.1.src, sym := p.2, dst := p.1.dst, prio := p.1.prio1 : Transition }
    else
      { src := p.1.src, sym := p.2, dst := n + p.1.dst, prio := p.1.prio1 : Transition }
  let dDollarTrans := ((List.range n).filter fun v ↦ G.owner.getD v false).map fun v ↦
    { src := n + v, sym := m, dst := v, prio := 0 : Transition }
  { numStates := 2 * n
    alphabetSize := m + 1
    init := G.init
    trans := dEdgeTrans ++ dDollarTrans
    minPrio := 0
    maxPrio := G.maxPrio1 }

/-- Number of states of `buildD G`. -/
@[simp] theorem buildD_numStates (G : TwoDimParityGame) :
    (buildD G).numStates = 2 * G.owner.length := rfl

/-- Alphabet size of `buildD G`. -/
theorem buildD_alphabetSize (G : TwoDimParityGame) :
    (buildD G).alphabetSize = G.edges.length + 1 := rfl

/-- Initial state of `buildD G`. -/
@[simp] theorem buildD_init (G : TwoDimParityGame) :
    (buildD G).init = G.init := rfl

/-- Minimum priority of `buildD G`. -/
@[simp] theorem buildD_minPrio (G : TwoDimParityGame) :
    (buildD G).minPrio = 0 := rfl

/-- Maximum priority of `buildD G`. -/
@[simp] theorem buildD_maxPrio (G : TwoDimParityGame) :
    (buildD G).maxPrio = G.maxPrio1 := rfl

/-- Transition list of `buildD G`. -/
theorem buildD_trans_eq (G : TwoDimParityGame) :
    (buildD G).trans =
      (G.edges.zipIdx.map fun p ↦
        if G.owner.getD p.1.src false then
          { src := p.1.src, sym := p.2, dst := p.1.dst, prio := p.1.prio1 : Transition }
        else
          { src := p.1.src, sym := p.2, dst := G.owner.length + p.1.dst,
            prio := p.1.prio1 : Transition }) ++
      (((List.range G.owner.length).filter fun v ↦ G.owner.getD v false).map fun v ↦
        { src := G.owner.length + v, sym := G.edges.length, dst := v, prio := 0 : Transition }) :=
  rfl

/-- Nondeterministic parity automaton `H` associated to a 2-D parity game `G` (§3).
States `0..2n-1` form a verbatim copy of `buildD G`, states `2n..3n-1` represent `u_H` / `v_H`,
and states `3n..3n+m-1` represent `(v_H, f_i)`. -/
@[expose] def buildH (G : TwoDimParityGame) : ParityAutomaton :=
  let n := G.owner.length
  let m := G.edges.length
  let hAdamTrans := (G.edges.zipIdx.filter fun p ↦ !(G.owner.getD p.1.src false)).map fun p ↦
    { src := 2 * n + p.1.src, sym := p.2, dst := 2 * n + p.1.dst, prio := p.1.prio2 : Transition }
  let hDollarTrans := (G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
    { src := 2 * n + p.1.src, sym := m, dst := 3 * n + p.2, prio := 0 : Transition }
  let hHonestTrans := (G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
    { src := 3 * n + p.2, sym := p.2, dst := 2 * n + p.1.dst, prio := p.1.prio2 : Transition }
  let hDishonestTrans :=
    (G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).flatMap fun p ↦
      (G.edges.zipIdx.filter fun q ↦
        decide (q.1.src = p.1.src) && !(decide (q.2 = p.2))).map fun q ↦
          { src := 3 * n + p.2, sym := q.2, dst := q.1.dst, prio := q.1.prio2 : Transition }
  { numStates := 3 * n + m
    alphabetSize := m + 1
    init := 2 * n + G.init
    trans := (buildD G).trans ++ hAdamTrans ++ hDollarTrans ++ hHonestTrans ++ hDishonestTrans
    minPrio := 0
    maxPrio := if decide (G.maxPrio1 ≤ G.maxPrio2) then G.maxPrio2 else G.maxPrio1 }

/-- Number of states of `buildH G`. -/
@[simp] theorem buildH_numStates (G : TwoDimParityGame) :
    (buildH G).numStates = 3 * G.owner.length + G.edges.length := rfl

/-- Alphabet size of `buildH G`. -/
theorem buildH_alphabetSize (G : TwoDimParityGame) :
    (buildH G).alphabetSize = G.edges.length + 1 := rfl

/-- Initial state of `buildH G`. -/
@[simp] theorem buildH_init (G : TwoDimParityGame) :
    (buildH G).init = 2 * G.owner.length + G.init := rfl

/-- Minimum priority of `buildH G`. -/
@[simp] theorem buildH_minPrio (G : TwoDimParityGame) :
    (buildH G).minPrio = 0 := rfl

/-- Maximum priority of `buildH G`. -/
@[simp] theorem buildH_maxPrio (G : TwoDimParityGame) :
    (buildH G).maxPrio =
      if decide (G.maxPrio1 ≤ G.maxPrio2) then G.maxPrio2 else G.maxPrio1 := rfl

/-- Transition list of `buildH G`. -/
theorem buildH_trans_eq (G : TwoDimParityGame) :
    (buildH G).trans =
      (buildD G).trans ++
      ((G.edges.zipIdx.filter fun p ↦ !(G.owner.getD p.1.src false)).map fun p ↦
        { src := 2 * G.owner.length + p.1.src, sym := p.2,
          dst := 2 * G.owner.length + p.1.dst, prio := p.1.prio2 : Transition }) ++
      ((G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
        { src := 2 * G.owner.length + p.1.src, sym := G.edges.length,
          dst := 3 * G.owner.length + p.2, prio := 0 : Transition }) ++
      ((G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
        { src := 3 * G.owner.length + p.2, sym := p.2,
          dst := 2 * G.owner.length + p.1.dst, prio := p.1.prio2 : Transition }) ++
      ((G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).flatMap fun p ↦
        (G.edges.zipIdx.filter fun q ↦
          decide (q.1.src = p.1.src) && !(decide (q.2 = p.2))).map fun q ↦
            { src := 3 * G.owner.length + p.2, sym := q.2,
              dst := q.1.dst, prio := q.1.prio2 : Transition }) := rfl

/-- `buildD G`'s transitions form a prefix of `buildH G`'s transition list. -/
theorem buildD_trans_length_le_buildH (G : TwoDimParityGame) :
    (buildD G).trans.length ≤ (buildH G).trans.length := by
  simp [buildH]

/-- Indexing into the prefix of `(buildH G).trans` recovers `(buildD G).trans`. -/
theorem buildH_trans_getElem_of_lt_buildD (G : TwoDimParityGame) {i : ℕ}
    (hi : i < (buildD G).trans.length) :
    (buildH G).trans[i]'(Nat.lt_of_lt_of_le hi (buildD_trans_length_le_buildH G)) =
      (buildD G).trans[i]'hi := by
  unfold buildH
  simp only [List.append_assoc]
  exact List.getElem_append_left hi

private theorem mem_zipIdx_iff {α : Type*} {l : List α} {x : α} {i : ℕ} :
    (x, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i]'hi = x := by
  constructor
  · intro h
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx, Nat.zero_add] at heq
    have hki : k = i := congrArg Prod.snd heq
    subst hki
    exact ⟨hk, congrArg Prod.fst heq⟩
  · rintro ⟨hi, rfl⟩
    have hm := List.getElem_mem (l := l.zipIdx) (n := i) (by simpa using hi)
    rwa [List.getElem_zipIdx, Nat.zero_add] at hm

/-- Exact characterization of transitions of `buildD G`. -/
theorem buildD_mem_trans_iff (G : TwoDimParityGame) (t : Transition) :
    t ∈ (buildD G).trans ↔
      (∃ i : Fin G.edges.length,
        t = if G.owner.getD (G.edges[i]).src false then
              { src := (G.edges[i]).src, sym := i.1, dst := (G.edges[i]).dst,
                prio := (G.edges[i]).prio1 }
            else
              { src := (G.edges[i]).src, sym := i.1, dst := G.owner.length + (G.edges[i]).dst,
                prio := (G.edges[i]).prio1 }) ∨
      (∃ v < G.owner.length, G.owner.getD v false = true ∧
        t = { src := G.owner.length + v, sym := G.edges.length, dst := v, prio := 0 }) := by
  unfold buildD
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, Prod.exists]
  constructor
  · rintro (⟨e, i, hmem, rfl⟩ | ⟨v, ⟨hv, ho⟩, rfl⟩)
    · obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.mp hmem
      exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨v, hv, ho, rfl⟩
  · rintro (⟨⟨i, hi⟩, rfl⟩ | ⟨v, hv, ho, rfl⟩)
    · exact Or.inl ⟨G.edges[i]'hi, i, mem_zipIdx_iff.mpr ⟨hi, rfl⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨hv, ho⟩, rfl⟩

/-- Exact characterization of transitions of `buildH G` into its 5 disjoint blocks. -/
theorem buildH_mem_trans_iff (G : TwoDimParityGame) (t : Transition) :
    t ∈ (buildH G).trans ↔
      t ∈ (buildD G).trans ∨
      (∃ i : Fin G.edges.length, G.owner.getD (G.edges[i]).src false = false ∧
        t = { src := 2 * G.owner.length + (G.edges[i]).src, sym := i.1,
              dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 }) ∨
      (∃ i : Fin G.edges.length, G.owner.getD (G.edges[i]).src false = true ∧
        t = { src := 2 * G.owner.length + (G.edges[i]).src, sym := G.edges.length,
              dst := 3 * G.owner.length + i.1, prio := 0 }) ∨
      (∃ i : Fin G.edges.length, G.owner.getD (G.edges[i]).src false = true ∧
        t = { src := 3 * G.owner.length + i.1, sym := i.1,
              dst := 2 * G.owner.length + (G.edges[i]).dst, prio := (G.edges[i]).prio2 }) ∨
      (∃ i : Fin G.edges.length, ∃ j : Fin G.edges.length,
        G.owner.getD (G.edges[i]).src false = true ∧
        (G.edges[j]).src = (G.edges[i]).src ∧ j ≠ i ∧
        t = { src := 3 * G.owner.length + i.1, sym := j.1,
              dst := (G.edges[j]).dst, prio := (G.edges[j]).prio2 }) := by
  unfold buildH
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, Prod.exists,
    Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, or_assoc]
  constructor
  · rintro (hD | ⟨e, i, ⟨hmem, ho⟩, rfl⟩ | ⟨e, i, ⟨hmem, ho⟩, rfl⟩ |
      ⟨e, i, ⟨hmem, ho⟩, rfl⟩ | ⟨e, i, ⟨hmem1, ho1⟩, e', j, ⟨hmem2, hsrc, hne⟩, rfl⟩)
    · exact Or.inl hD
    · obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.mp hmem
      exact Or.inr (Or.inl ⟨⟨i, hi⟩, ho, rfl⟩)
    · obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.mp hmem
      exact Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ho, rfl⟩))
    · obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.mp hmem
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨i, hi⟩, ho, rfl⟩)))
    · obtain ⟨hi, rfl⟩ := mem_zipIdx_iff.mp hmem1
      obtain ⟨hj, rfl⟩ := mem_zipIdx_iff.mp hmem2
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, ho1, hsrc,
        fun h ↦ hne (congrArg Fin.val h), rfl⟩)))
  · rintro (hD | ⟨⟨i, hi⟩, ho, rfl⟩ | ⟨⟨i, hi⟩, ho, rfl⟩ | ⟨⟨i, hi⟩, ho, rfl⟩ |
      ⟨⟨i, hi⟩, ⟨j, hj⟩, ho, hsrc, hne, rfl⟩)
    · exact Or.inl hD
    · exact Or.inr (Or.inl ⟨G.edges[i]'hi, i, ⟨mem_zipIdx_iff.mpr ⟨hi, rfl⟩, ho⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G.edges[i]'hi, i, ⟨mem_zipIdx_iff.mpr ⟨hi, rfl⟩, ho⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨G.edges[i]'hi, i, ⟨mem_zipIdx_iff.mpr ⟨hi, rfl⟩, ho⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨G.edges[i]'hi, i, ⟨mem_zipIdx_iff.mpr ⟨hi, rfl⟩, ho⟩,
         G.edges[j]'hj, j, ⟨mem_zipIdx_iff.mpr ⟨hj, rfl⟩, hsrc, fun h ↦ hne (Fin.ext h)⟩, rfl⟩)))

private theorem getElem_fin_congr_sh {α : Type*} {l : List α} {i j : Fin l.length} (h : i = j) :
    l[i] = l[j] := by subst h; rfl

/-- `buildD G` is deterministic whenever `G` is well-formed. -/
theorem buildD_isDeterministic (G : TwoDimParityGame) :
    (buildD G).IsDeterministic := by
  intro t₁ ht₁ t₂ ht₂ hsrc hsym
  rcases (buildD_mem_trans_iff G t₁).mp ht₁ with ⟨i₁, rfl⟩ | ⟨v₁, _, _, rfl⟩ <;>
  rcases (buildD_mem_trans_iff G t₂).mp ht₂ with ⟨i₂, rfl⟩ | ⟨v₂, _, _, rfl⟩
  · have hi : i₁ = i₂ := Fin.ext (by
      cases h1 : G.owner.getD (G.edges[i₁]).src false <;>
      cases h2 : G.owner.getD (G.edges[i₂]).src false <;>
      rw [h1, h2] at hsym <;> simpa using hsym)
    subst hi; rfl
  · exfalso
    have hi := i₁.2
    cases h1 : G.owner.getD (G.edges[i₁]).src false <;> rw [h1] at hsym <;> simp at hsym <;> omega
  · exfalso
    have hi := i₂.2
    cases h2 : G.owner.getD (G.edges[i₂]).src false <;> rw [h2] at hsym <;> simp at hsym <;> omega
  · have hv : v₁ = v₂ := by dsimp only at hsrc; omega
    subst hv; rfl

private theorem nodup_zipIdx {α : Type*} (l : List α) : (l.zipIdx.map Prod.snd).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.length_map, List.length_zipIdx] at hi hj
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at heq
  exact Fin.ext heq

/-- `buildD G` is well-formed whenever `G` is well-formed. -/
theorem buildD_wellFormed {G : TwoDimParityGame} (hG : G.WellFormed) : (buildD G).WellFormed := by
  have hn : 0 < G.owner.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hG.1
  refine ⟨by change 0 < 2 * G.owner.length; omega, Nat.succ_pos _,
    by change G.init < 2 * G.owner.length; have := hG.1; omega, Nat.zero_le _, ?_, ?_⟩
  · intro t ht
    rcases (buildD_mem_trans_iff G t).mp ht with ⟨i, rfl⟩ | ⟨v, hv, _, rfl⟩
    · have he := hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)
      cases G.owner.getD (G.edges[i]).src false <;>
        exact ⟨by simp only [buildD, Bool.false_eq_true, ↓reduceIte]; omega,
          by simp only [buildD, Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_of_lt i.2,
          by simp only [buildD, Bool.false_eq_true, ↓reduceIte]; omega,
          Nat.zero_le _,
          by simp only [buildD, Bool.false_eq_true, ↓reduceIte]; exact he.2.2.2.1⟩
    · exact ⟨by simp [buildD]; omega, by simp [buildD], by simp [buildD]; omega,
        Nat.zero_le _, Nat.zero_le _⟩
  · unfold buildD
    simp only [List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.Nodup.of_map (fun t : ℕ × ℕ × ℕ ↦ t.2.1) ?_
      rw [List.map_map]
      have hfn : ((fun t : ℕ × ℕ × ℕ ↦ t.2.1) ∘
          (fun t : Transition ↦ (t.src, t.sym, t.dst)) ∘
          fun p : TwoDimEdge × ℕ ↦
            if G.owner.getD p.1.src false = true then
              { src := p.1.src, sym := p.2, dst := p.1.dst, prio := p.1.prio1 : Transition }
            else
              { src := p.1.src, sym := p.2, dst := G.owner.length + p.1.dst,
                prio := p.1.prio1 : Transition }) = Prod.snd := by
        funext p; dsimp only [Function.comp_apply]
        cases G.owner.getD p.1.src false <;> rfl
      rw [hfn]
      exact nodup_zipIdx G.edges
    · refine List.Nodup.map (fun v₁ v₂ h ↦ by simpa using h) ?_
      exact (List.nodup_range (n := G.owner.length)).filter _
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map, Function.comp_apply, List.mem_filter, List.mem_range] at hx hy
      obtain ⟨⟨e, i⟩, hmem, hx⟩ := hx
      obtain ⟨v, _, hy⟩ := hy
      obtain ⟨hi, _⟩ := mem_zipIdx_iff.mp hmem
      have hsym : x.2.1 = G.edges.length := by rw [← hy]
      cases h : G.owner.getD e.src false <;> rw [h] at hx <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
        (rw [← hx] at hsym; dsimp only at hsym; omega)

/-- `buildH G` is well-formed whenever `G` is well-formed. -/
theorem buildH_wellFormed {G : TwoDimParityGame} (hG : G.WellFormed) : (buildH G).WellFormed := by
  have hD := buildD_wellFormed hG
  have hn : 0 < G.owner.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hG.1
  have hmax : (buildH G).maxPrio = max G.maxPrio1 G.maxPrio2 := by
    unfold buildH; dsimp only; by_cases h : G.maxPrio1 ≤ G.maxPrio2
    · simp [h]
    · simp [h, max_eq_left (by omega : G.maxPrio2 ≤ G.maxPrio1)]
  refine ⟨by change 0 < 3 * G.owner.length + G.edges.length; omega, Nat.succ_pos _,
    by change 2 * G.owner.length + G.init < 3 * G.owner.length + G.edges.length
       have := hG.1; omega,
    Nat.zero_le _, ?_, ?_⟩
  · intro t ht
    rcases (buildH_mem_trans_iff G t).mp ht with hDt | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ |
      ⟨i, j, _, _, _, rfl⟩
    · obtain ⟨hs, ha, hd, _, hp⟩ := hD.2.2.2.2.1 t hDt
      exact ⟨by change t.src < 3 * G.owner.length + G.edges.length
                change t.src < 2 * G.owner.length at hs; omega,
        ha, by change t.dst < 3 * G.owner.length + G.edges.length
               change t.dst < 2 * G.owner.length at hd; omega,
        Nat.zero_le _, by rw [hmax]; exact le_max_of_le_left hp⟩
    · have he := hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)
      exact ⟨by dsimp only [buildH]; omega, by dsimp only [buildH]; exact Nat.lt_succ_of_lt i.2,
        by dsimp only [buildH]; omega, Nat.zero_le _,
        by rw [hmax]; exact le_max_of_le_right he.2.2.2.2⟩
    · have he := hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)
      exact ⟨by dsimp only [buildH]; omega, by dsimp only [buildH]; omega,
        by dsimp only [buildH]; have := i.2; omega, Nat.zero_le _, Nat.zero_le _⟩
    · have he := hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)
      exact ⟨by dsimp only [buildH]; have := i.2; omega,
        by dsimp only [buildH]; exact Nat.lt_succ_of_lt i.2,
        by dsimp only [buildH]; omega, Nat.zero_le _,
        by rw [hmax]; exact le_max_of_le_right he.2.2.2.2⟩
    · have he := hG.2.2.1 (G.edges[j]) (List.getElem_mem j.2)
      exact ⟨by dsimp only [buildH]; have := i.2; omega,
        by dsimp only [buildH]; exact Nat.lt_succ_of_lt j.2,
        by dsimp only [buildH]; omega, Nat.zero_le _,
        by rw [hmax]; exact le_max_of_le_right he.2.2.2.2⟩
  · -- Prove `(buildH G).trans.map (src, sym, dst)` is `Nodup` block by block.
    have hzi_nodup : (G.edges.zipIdx).Nodup := List.Nodup.of_map Prod.snd (nodup_zipIdx G.edges)
    have hD_src : ∀ t ∈ (buildD G).trans, t.src < 2 * G.owner.length :=
      fun t ht ↦ (hD.2.2.2.2.1 t ht).1
    unfold buildH
    simp only [List.map_append]
    have hnod1 : (((G.edges.zipIdx.filter fun p ↦ !(G.owner.getD p.1.src false)).map fun p ↦
        { src := 2 * G.owner.length + p.1.src, sym := p.2,
          dst := 2 * G.owner.length + p.1.dst, prio := p.1.prio2 : Transition }).map
        fun t ↦ (t.src, t.sym, t.dst)).Nodup := by
      rw [List.map_map]
      refine List.Nodup.of_map (fun t : ℕ × ℕ × ℕ ↦ t.2.1) ?_
      rw [List.map_map]
      exact (nodup_zipIdx G.edges).sublist (List.Sublist.map _ List.filter_sublist)
    have hnod2 : (((G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
        { src := 2 * G.owner.length + p.1.src, sym := G.edges.length,
          dst := 3 * G.owner.length + p.2, prio := 0 : Transition }).map
        fun t ↦ (t.src, t.sym, t.dst)).Nodup := by
      rw [List.map_map]
      refine List.Nodup.of_map (fun t : ℕ × ℕ × ℕ ↦ t.2.2) ?_
      rw [List.map_map]
      have hfn : ((fun t : ℕ × ℕ × ℕ ↦ t.2.2) ∘ (fun t : Transition ↦ (t.src, t.sym, t.dst)) ∘
          fun p : TwoDimEdge × ℕ ↦
            { src := 2 * G.owner.length + p.1.src, sym := G.edges.length,
              dst := 3 * G.owner.length + p.2, prio := 0 : Transition }) =
          (fun k ↦ 3 * G.owner.length + k) ∘ Prod.snd := rfl
      rw [hfn, ← List.map_map]
      exact ((nodup_zipIdx G.edges).sublist
        (List.Sublist.map _ List.filter_sublist)).map (fun _ _ h ↦ by omega)
    have hnod3 : (((G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).map fun p ↦
        { src := 3 * G.owner.length + p.2, sym := p.2,
          dst := 2 * G.owner.length + p.1.dst, prio := p.1.prio2 : Transition }).map
        fun t ↦ (t.src, t.sym, t.dst)).Nodup := by
      rw [List.map_map]
      refine List.Nodup.of_map (fun t : ℕ × ℕ × ℕ ↦ t.2.1) ?_
      rw [List.map_map]
      exact (nodup_zipIdx G.edges).sublist (List.Sublist.map _ List.filter_sublist)
    have hnod4 : ((((G.edges.zipIdx.filter fun p ↦ G.owner.getD p.1.src false).flatMap fun p ↦
        (G.edges.zipIdx.filter fun q ↦
          decide (q.1.src = p.1.src) && !(decide (q.2 = p.2))).map fun q ↦
            { src := 3 * G.owner.length + p.2, sym := q.2,
              dst := q.1.dst, prio := q.1.prio2 : Transition })).map
        fun t ↦ (t.src, t.sym, t.dst)).Nodup := by
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun p _ ↦ ?_, ?_⟩
      · rw [List.map_map]
        refine List.Nodup.of_map (fun t : ℕ × ℕ × ℕ ↦ t.2.1) ?_
        rw [List.map_map]
        exact (nodup_zipIdx G.edges).sublist (List.Sublist.map _ List.filter_sublist)
      · refine (hzi_nodup.filter _).imp_of_mem ?_
        intro p₁ p₂ hp₁ hp₂ hne
        have hp12 : p₁.2 ≠ p₂.2 := by
          intro h2
          obtain ⟨h1, _⟩ := List.mem_filter.mp hp₁
          obtain ⟨h2m, _⟩ := List.mem_filter.mp hp₂
          obtain ⟨hi1, he1⟩ := mem_zipIdx_iff.mp h1
          obtain ⟨hi2, he2⟩ := mem_zipIdx_iff.mp h2m
          apply hne
          exact Prod.ext (by rw [← he1, ← he2]; congr 1) h2
        intro x hx₁ hx₂
        simp only [List.mem_map, List.mem_filter] at hx₁ hx₂
        obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hx₁
        obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hx₂
        simp only [Prod.mk.injEq] at heq
        exact hp12 (by omega)
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨hD.2.2.2.2.2, hnod1, ?_⟩, hnod2, ?_⟩, hnod3, ?_⟩, hnod4, ?_⟩
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_map, List.mem_filter] at hx hy
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hy
      have := hD_src t ht; simp only [Prod.mk.injEq] at heq; omega
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hx hy
      obtain ⟨_, ⟨⟨e2, i2⟩, _, rfl⟩, rfl⟩ := hy
      rcases hx with ⟨t, ht, heq⟩ | ⟨_, ⟨⟨e1, i1⟩, ⟨hmem1, _⟩, rfl⟩, heq⟩
      · have := hD_src t ht; simp only [Prod.mk.injEq] at heq; omega
      · obtain ⟨hi1, _⟩ := mem_zipIdx_iff.mp hmem1
        simp only [Prod.mk.injEq] at heq; omega
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hx hy
      obtain ⟨_, ⟨⟨e2, i2⟩, _, rfl⟩, rfl⟩ := hy
      rcases hx with (⟨t, ht, heq⟩ | ⟨_, ⟨⟨e1, i1⟩, ⟨hmem1, _⟩, rfl⟩, heq⟩) |
        ⟨_, ⟨⟨e1, i1⟩, ⟨hmem1, _⟩, rfl⟩, heq⟩
      · have := hD_src t ht; simp only [Prod.mk.injEq] at heq; omega
      · obtain ⟨hi1, rfl⟩ := mem_zipIdx_iff.mp hmem1
        have := (hG.2.2.1 (G.edges[i1]'hi1) (List.getElem_mem hi1)).1
        simp only [Prod.mk.injEq] at heq; omega
      · obtain ⟨hi1, rfl⟩ := mem_zipIdx_iff.mp hmem1
        have := (hG.2.2.1 (G.edges[i1]'hi1) (List.getElem_mem hi1)).1
        simp only [Prod.mk.injEq] at heq; omega
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hx hy
      obtain ⟨_, ⟨⟨e2, i2⟩, _, ⟨e2', j2⟩, ⟨_, _, hne⟩, rfl⟩, rfl⟩ := hy
      rcases hx with ((⟨t, ht, heq⟩ | ⟨_, ⟨⟨e1, i1⟩, ⟨hmem1, _⟩, rfl⟩, heq⟩) |
        ⟨_, ⟨⟨e1, i1⟩, ⟨hmem1, _⟩, rfl⟩, heq⟩) | ⟨_, ⟨⟨e1, i1⟩, _, rfl⟩, heq⟩
      · have := hD_src t ht; simp only [Prod.mk.injEq] at heq; omega
      · obtain ⟨hi1, rfl⟩ := mem_zipIdx_iff.mp hmem1
        have := (hG.2.2.1 (G.edges[i1]'hi1) (List.getElem_mem hi1)).1
        simp only [Prod.mk.injEq] at heq; omega
      · obtain ⟨hi1, rfl⟩ := mem_zipIdx_iff.mp hmem1
        have := (hG.2.2.1 (G.edges[i1]'hi1) (List.getElem_mem hi1)).1
        simp only [Prod.mk.injEq] at heq; omega
      · simp only [Prod.mk.injEq] at heq; omega

/-! ### Verbatim Embedding of `D`-Steps into `H` -/

/-- Verbatim embedding of a `buildD G` step into `buildH G` (since `(buildD G).trans` is a prefix
of `(buildH G).trans`). -/
@[expose] def embedDToH (G : TwoDimParityGame) : (buildD G).Step → (buildH G).Step
  | .sink => .sink
  | .trans i => .trans ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp [buildH])⟩

/-- `embedDToH` preserves transition destination state. -/
theorem embedDToH_dst (G : TwoDimParityGame) (s : (buildD G).Step) :
    (embedDToH G s).dst = s.dst := by
  cases s with
  | sink => rfl
  | trans i =>
    simp only [embedDToH, ParityAutomaton.Step.dst_trans]
    have hget : (buildH G).trans[i.1]'(Nat.lt_of_lt_of_le i.2 (by simp [buildH])) =
        (buildD G).trans[i.1]'i.2 := buildH_trans_getElem_of_lt_buildD G i.2
    exact congrArg (fun t ↦ some t.dst) hget

/-- `embedDToH` preserves transition priority. -/
theorem embedDToH_prio (G : TwoDimParityGame) (s : (buildD G).Step) :
    (embedDToH G s).prio = s.prio := by
  cases s with
  | sink => rfl
  | trans i =>
    simp only [embedDToH, ParityAutomaton.Step.prio_trans]
    have hget : (buildH G).trans[i.1]'(Nat.lt_of_lt_of_le i.2 (by simp [buildH])) =
        (buildD G).trans[i.1]'i.2 := buildH_trans_getElem_of_lt_buildD G i.2
    exact congrArg Transition.prio hget

/-- From any state inside `D`'s state space (`none` or `some x` with `x < 2 * G.owner.length`),
`embedDToH G s` is valid in `buildH G` if and only if `s` is valid in `buildD G`. -/
theorem embedDToH_validFrom_iff {G : TwoDimParityGame}
    {q : Option ℕ} (hq : ∀ x, q = some x → x < 2 * G.owner.length) (a : ℕ) (s : (buildD G).Step) :
    (embedDToH G s).ValidFrom q a ↔ s.ValidFrom q a := by
  cases s with
  | sink =>
    cases q with
    | none => simp [embedDToH]
    | some x =>
      have hx : x < 2 * G.owner.length := hq x rfl
      simp only [embedDToH, ParityAutomaton.Step.validFrom_some_sink_iff]
      constructor
      · intro h t ht; exact h t ((buildH_mem_trans_iff G t).mpr (Or.inl ht))
      · intro h t ht hpa
        rcases (buildH_mem_trans_iff G t).mp ht with hDt | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
        · exact h t hDt hpa
        · dsimp only at hpa; omega
        · dsimp only at hpa; omega
        · dsimp only at hpa; omega
        · dsimp only at hpa; omega
  | trans i =>
    have hget : (buildH G).trans[i.1]'(Nat.lt_of_lt_of_le i.2 (by simp [buildH])) =
        (buildD G).trans[i.1]'i.2 := buildH_trans_getElem_of_lt_buildD G i.2
    simp only [embedDToH, ParityAutomaton.Step.validFrom_trans_iff]
    change (q = some ((buildH G).trans[i.1]'(Nat.lt_of_lt_of_le i.2 (by simp [buildH]))).src ∧
        ((buildH G).trans[i.1]'(Nat.lt_of_lt_of_le i.2 (by simp [buildH]))).sym = a) ↔
      (q = some ((buildD G).trans[i.1]'i.2).src ∧ ((buildD G).trans[i.1]'i.2).sym = a)
    rw [hget]

/-! ### 3-Step Padding Lemma and Language of `D` -/

/-- Padding a bounded priority sequence `p` by inserting `0` at every `3k + 1` position preserves
the max-even parity condition. -/
theorem satisfiesParity_triples {p q : ℕ → ℕ} {d : ℕ}
    (hp : ∀ n, p n ≤ d)
    (h0 : ∀ k, q (3 * k) = p (2 * k))
    (h1 : ∀ k, q (3 * k + 1) = 0)
    (h2 : ∀ k, q (3 * k + 2) = p (2 * k + 1)) :
    SatisfiesParity q ↔ SatisfiesParity p := by
  have hq : ∀ n, q n ≤ d := fun n ↦ by
    have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hm with h | h | h
    · rw [show n = 3 * (n / 3) by omega, h0]; exact hp _
    · rw [show n = 3 * (n / 3) + 1 by omega, h1]; exact Nat.zero_le _
    · rw [show n = 3 * (n / 3) + 2 by omega, h2]; exact hp _
  refine satisfiesParity_of_infOcc_pad hp hq (fun _ ↦ Nat.zero_le _) ?_ ?_
  · intro m hmf
    rw [frequently_atTop] at hmf ⊢
    intro K
    obtain ⟨n, hn, hpn⟩ := hmf (2 * K)
    by_cases hev : n % 2 = 0
    · refine ⟨3 * (n / 2), by omega, ?_⟩
      rw [h0, show 2 * (n / 2) = n by omega]; exact hpn
    · refine ⟨3 * (n / 2) + 2, by omega, ?_⟩
      rw [h2, show 2 * (n / 2) + 1 = n by omega]; exact hpn
  · intro m hmf
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      rw [frequently_atTop] at hmf ⊢
      intro K
      obtain ⟨n, hn, hqn⟩ := hmf (3 * K)
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · refine ⟨2 * (n / 3), by omega, ?_⟩
        rw [← h0, show 3 * (n / 3) = n by omega]; exact hqn
      · exfalso; rw [show n = 3 * (n / 3) + 1 by omega, h1] at hqn; exact hm hqn.symm
      · refine ⟨2 * (n / 3) + 1, by omega, ?_⟩
        rw [← h2, show 3 * (n / 3) + 2 = n by omega]; exact hqn

/-- The ω-word `(e_i $ f_i)_{i ≥ 0}` over `Σ = E ∪ {$}` associated to a play `ρ` of `G`. -/
@[expose] def playWord (G : TwoDimParityGame) (ρ : ℕ → Fin G.edges.length) :
    ωSequence (Fin (buildD G).alphabetSize) :=
  ⟨fun n ↦
    if n % 3 = 0 then ⟨(ρ (2 * (n / 3))).1, Nat.lt_succ_of_lt (ρ _).2⟩
    else if n % 3 = 1 then ⟨G.edges.length, Nat.lt_succ_self _⟩
    else ⟨(ρ (2 * (n / 3) + 1)).1, Nat.lt_succ_of_lt (ρ _).2⟩⟩

/-- Letter of `playWord G ρ` at a position `t` with `t % 3 = 0`. -/
theorem playWord_get_mod_zero {G : TwoDimParityGame} {ρ : ℕ → Fin G.edges.length}
    {t : ℕ} (ht : t % 3 = 0) :
    ((playWord G ρ).get t).1 = (ρ (2 * (t / 3))).1 := by
  simp [playWord, ht]

/-- Letter of `playWord G ρ` at a position `t` with `t % 3 = 1` is `$` (`G.edges.length`). -/
theorem playWord_get_mod_one {G : TwoDimParityGame} {ρ : ℕ → Fin G.edges.length}
    {t : ℕ} (ht : t % 3 = 1) :
    ((playWord G ρ).get t).1 = G.edges.length := by
  simp [playWord, ht]

/-- Letter of `playWord G ρ` at a position `t` with `t % 3 = 2`. -/
theorem playWord_get_mod_two {G : TwoDimParityGame} {ρ : ℕ → Fin G.edges.length}
    {t : ℕ} (ht : t % 3 = 2) :
    ((playWord G ρ).get t).1 = (ρ (2 * (t / 3) + 1)).1 := by
  simp [playWord, ht]

private theorem buildD_language_mp {G : TwoDimParityGame} (hG : G.WellFormed)
    (w : ωSequence (Fin (buildD G).alphabetSize)) (hw : w ∈ (buildD G).language) :
    ∃ ρ : ℕ → Fin G.edges.length, G.IsPlay ρ ∧ w = playWord G ρ ∧
      SatisfiesParity fun n ↦ (G.edges[ρ n]).prio1 := by
  set n := G.owner.length
  set m := G.edges.length
  obtain ⟨r, hr, hpar⟩ := hw
  -- Prove by induction that every step `t` of `r` tracks Adam (`t%3=0`), `$` (`t%3=1`), or Eve.
  have hrun_inv : ∀ t,
      (t % 3 = 0 → ∃ i : Fin m, G.owner.getD (G.edges[i]).src false = false ∧
        (buildD G).trans[r t] =
          { src := (G.edges[i]).src, sym := i.1, dst := n + (G.edges[i]).dst,
            prio := (G.edges[i]).prio1 }) ∧
      (t % 3 = 1 → ∃ v < n, G.owner.getD v false = true ∧
        (buildD G).trans[r t] = { src := n + v, sym := m, dst := v, prio := 0 }) ∧
      (t % 3 = 2 → ∃ j : Fin m, G.owner.getD (G.edges[j]).src false = true ∧
        (buildD G).trans[r t] =
          { src := (G.edges[j]).src, sym := j.1, dst := (G.edges[j]).dst,
            prio := (G.edges[j]).prio1 }) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega⟩
      have hsrc : ((buildD G).trans[r 0]).src = G.init := hr.1
      rcases (buildD_mem_trans_iff G ((buildD G).trans[r 0])).mp (List.getElem_mem (r 0).2) with
        ⟨i, heq⟩ | ⟨v, _, _, heq⟩
      · have hsrc_i : (G.edges[i]).src = G.init := by
          rw [heq] at hsrc; cases h : G.owner.getD (G.edges[i]).src false <;> simp_all
        have ho : G.owner.getD (G.edges[i]).src false = false := by
          rw [hsrc_i]
          have h0 := hG.2.1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h0 ⊢
          exact h0
        rw [ho] at heq; exact ⟨i, ho, by simpa using heq⟩
      · exfalso; rw [heq] at hsrc; dsimp only at hsrc; have := hG.1; omega
    | succ t ih =>
      have hlink : ((buildD G).trans[r (t + 1)]).src = ((buildD G).trans[r t]).dst := hr.2.2 t
      rcases (buildD_mem_trans_iff G ((buildD G).trans[r (t + 1)])).mp
          (List.getElem_mem (r (t + 1)).2) with ⟨i, heq⟩ | ⟨v, hv, ho, heq⟩
      · have hsrc_lt : ((buildD G).trans[r (t + 1)]).src < n := by
          have := (hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)).1
          rw [heq]; cases G.owner.getD (G.edges[i]).src false <;> exact this
        have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hmod with ht0 | ht1 | ht2
        · exfalso
          obtain ⟨i0, _, heq0⟩ := ih.1 ht0
          rw [heq0] at hlink; dsimp only at hlink; omega
        · obtain ⟨v0, hv0, ho0, heq0⟩ := ih.2.1 ht1
          rw [heq0] at hlink; dsimp only at hlink
          have hsrc_i : (G.edges[i]).src = v0 := by
            rw [heq] at hlink; cases h : G.owner.getD (G.edges[i]).src false <;> simp_all
          have hoi : G.owner.getD (G.edges[i]).src false = true := hsrc_i.symm ▸ ho0
          rw [hoi] at heq
          exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨i, hoi, by simpa using heq⟩⟩
        · obtain ⟨j0, ho0, heq0⟩ := ih.2.2 ht2
          rw [heq0] at hlink; dsimp only at hlink
          have hsrc_i : (G.edges[i]).src = (G.edges[j0]).dst := by
            rw [heq] at hlink; cases h : G.owner.getD (G.edges[i]).src false <;> simp_all
          have hne := (hG.2.2.1 (G.edges[j0]) (List.getElem_mem j0.2)).2.2.1
          have hoi : G.owner.getD (G.edges[i]).src false = false := by
            rw [hsrc_i]; cases h : G.owner.getD (G.edges[j0]).dst false <;> simp_all
          rw [hoi] at heq
          exact ⟨fun _ ↦ ⟨i, hoi, by simpa using heq⟩, fun h ↦ by omega, fun h ↦ by omega⟩
      · have hsrc_ge : n ≤ ((buildD G).trans[r (t + 1)]).src := by
          rw [heq]; dsimp only; omega
        have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hmod with ht0 | ht1 | ht2
        · exact ⟨fun h ↦ by omega, fun _ ↦ ⟨v, hv, ho, heq⟩, fun h ↦ by omega⟩
        · exfalso; obtain ⟨v0, hv0, _, heq0⟩ := ih.2.1 ht1
          rw [heq0] at hlink; dsimp only at hlink; omega
        · exfalso; obtain ⟨j0, _, heq0⟩ := ih.2.2 ht2
          have := (hG.2.2.1 (G.edges[j0]) (List.getElem_mem j0.2)).2.1
          rw [heq0] at hlink; dsimp only at hlink; omega
  let ρ : ℕ → Fin m := fun k ↦
    if k % 2 = 0 then ((hrun_inv (3 * (k / 2))).1 (by omega)).choose
    else ((hrun_inv (3 * (k / 2) + 2)).2.2 (by omega)).choose
  have hρ_ev : ∀ k, (buildD G).trans[r (3 * k)] =
      { src := (G.edges[ρ (2 * k)]).src, sym := (ρ (2 * k)).1,
        dst := n + (G.edges[ρ (2 * k)]).dst, prio := (G.edges[ρ (2 * k)]).prio1 } := fun k ↦ by
    have hspec := ((hrun_inv (3 * k)).1 (by omega)).choose_spec.2
    have hdef : ρ (2 * k) = ((hrun_inv (3 * k)).1 (by omega)).choose := by simp [ρ]
    have hcongr : ∀ a b : Fin m, a = b →
        ({ src := (G.edges[a]).src, sym := a.1, dst := n + (G.edges[a]).dst,
           prio := (G.edges[a]).prio1 } : Transition) =
        { src := (G.edges[b]).src, sym := b.1, dst := n + (G.edges[b]).dst,
          prio := (G.edges[b]).prio1 } := fun _ _ h ↦ by subst h; rfl
    exact hspec.trans (hcongr _ _ hdef.symm)
  have hρ_odd : ∀ k, (buildD G).trans[r (3 * k + 2)] =
      { src := (G.edges[ρ (2 * k + 1)]).src, sym := (ρ (2 * k + 1)).1,
        dst := (G.edges[ρ (2 * k + 1)]).dst,
        prio := (G.edges[ρ (2 * k + 1)]).prio1 } := fun k ↦ by
    have hspec := ((hrun_inv (3 * k + 2)).2.2 (by omega)).choose_spec.2
    have h1 : (2 * k + 1) / 2 = k := by omega
    have hdef : ρ (2 * k + 1) = ((hrun_inv (3 * k + 2)).2.2 (by omega)).choose := by
      simp [ρ, h1]
    have hcongr : ∀ a b : Fin m, a = b →
        ({ src := (G.edges[a]).src, sym := a.1, dst := (G.edges[a]).dst,
           prio := (G.edges[a]).prio1 } : Transition) =
        { src := (G.edges[b]).src, sym := b.1, dst := (G.edges[b]).dst,
          prio := (G.edges[b]).prio1 } := fun _ _ h ↦ by subst h; rfl
    exact hspec.trans (hcongr _ _ hdef.symm)
  have hplay : G.IsPlay ρ := by
    refine ⟨by have h0 := hr.1; rw [hρ_ev 0] at h0; exact h0, fun k ↦ ?_⟩
    by_cases hev : k % 2 = 0
    · have hk : k = 2 * (k / 2) := by omega
      rw [getElem_fin_congr_sh (congrArg ρ (show k + 1 = 2 * (k / 2) + 1 by omega)),
        getElem_fin_congr_sh (congrArg ρ hk)]
      obtain ⟨v, _, _, hmid⟩ := (hrun_inv (3 * (k / 2) + 1)).2.1 (by omega)
      have hl1 := hr.2.2 (3 * (k / 2))
      have hl2 := hr.2.2 (3 * (k / 2) + 1)
      rw [hmid, hρ_ev (k / 2)] at hl1
      rw [hρ_odd (k / 2), hmid] at hl2
      dsimp only at hl1 hl2; omega
    · have hk : k = 2 * (k / 2) + 1 := by omega
      rw [getElem_fin_congr_sh (congrArg ρ (show k + 1 = 2 * (k / 2 + 1) by omega)),
        getElem_fin_congr_sh (congrArg ρ hk)]
      have hl := hr.2.2 (3 * (k / 2) + 2)
      rw [getElem_fin_congr_sh (congrArg r (show 3 * (k / 2) + 2 + 1 = 3 * (k / 2 + 1) by omega)),
        hρ_ev (k / 2 + 1), hρ_odd (k / 2)] at hl
      exact hl
  have hw : w = playWord G ρ := by
    ext t
    have hsym := hr.2.1 t
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have ht : t = 3 * (t / 3) := by omega
      rw [getElem_fin_congr_sh (congrArg r ht), hρ_ev (t / 3)] at hsym
      simp [playWord, h, ← hsym]
    · obtain ⟨_, _, _, hmid⟩ := (hrun_inv t).2.1 h
      rw [hmid] at hsym
      simp [playWord, h, ← hsym, m]
    · have ht : t = 3 * (t / 3) + 2 := by omega
      rw [getElem_fin_congr_sh (congrArg r ht), hρ_odd (t / 3)] at hsym
      have hne0 : t % 3 ≠ 0 := by omega
      have hne1 : t % 3 ≠ 1 := by omega
      simp [playWord, hne0, hne1, ← hsym]
  have hsat1 : SatisfiesParity fun k ↦ (G.edges[ρ k]).prio1 := by
    refine (satisfiesParity_triples (d := G.maxPrio1)
      (fun k ↦ (hG.2.2.1 (G.edges[ρ k]) (List.getElem_mem (ρ k).2)).2.2.2.1)
      (fun k ↦ by rw [hρ_ev k])
      (fun k ↦ by obtain ⟨_, _, _, hmid⟩ := (hrun_inv (3 * k + 1)).2.1 (by omega); rw [hmid])
      (fun k ↦ by rw [hρ_odd k])).mp hpar
  exact ⟨ρ, hplay, hw, hsat1⟩

private theorem buildD_language_mpr {G : TwoDimParityGame} (hG : G.WellFormed)
    (w : ωSequence (Fin (buildD G).alphabetSize))
    (h : ∃ ρ : ℕ → Fin G.edges.length, G.IsPlay ρ ∧ w = playWord G ρ ∧
      SatisfiesParity fun n ↦ (G.edges[ρ n]).prio1) :
    w ∈ (buildD G).language := by
  set n := G.owner.length
  set m := G.edges.length
  obtain ⟨ρ, hplay, rfl, hsat1⟩ := h
  classical
  have hown_alt : ∀ k,
      (k % 2 = 0 → G.owner.getD (G.edges[ρ k]).src false = false ∧
        G.owner.getD (G.edges[ρ k]).dst false = true) ∧
      (k % 2 = 1 → G.owner.getD (G.edges[ρ k]).src false = true ∧
        G.owner.getD (G.edges[ρ k]).dst false = false) := by
    intro k
    induction k with
    | zero =>
      have h0 : G.owner.getD (G.edges[ρ 0]).src false = false := by
        rw [hplay.1]
        have h := hG.2.1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG.1, Option.getD_some] at h ⊢
        exact h
      have hne := (hG.2.2.1 (G.edges[ρ 0]) (List.getElem_mem (ρ 0).2)).2.2.1
      refine ⟨fun _ ↦ ⟨h0, by cases hd : G.owner.getD (G.edges[ρ 0]).dst false <;> simp_all⟩,
        fun h ↦ by omega⟩
    | succ k ih =>
      have hlink := hplay.2 k
      have hne := (hG.2.2.1 (G.edges[ρ (k + 1)]) (List.getElem_mem (ρ (k + 1)).2)).2.2.1
      by_cases hev : k % 2 = 0
      · have hs : G.owner.getD (G.edges[ρ (k + 1)]).src false = true := hlink ▸ (ih.1 hev).2
        exact ⟨fun h ↦ by omega, fun _ ↦
          ⟨hs, by cases hd : G.owner.getD (G.edges[ρ (k + 1)]).dst false <;> simp_all⟩⟩
      · have hs : G.owner.getD (G.edges[ρ (k + 1)]).src false = false :=
          hlink ▸ (ih.2 (by omega)).2
        exact ⟨fun _ ↦
          ⟨hs, by cases hd : G.owner.getD (G.edges[ρ (k + 1)]).dst false <;> simp_all⟩,
          fun h ↦ by omega⟩
  have hex0 : ∀ k, ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] =
        { src := (G.edges[ρ (2 * k)]).src, sym := (ρ (2 * k)).1,
          dst := n + (G.edges[ρ (2 * k)]).dst, prio := (G.edges[ρ (2 * k)]).prio1 } := fun k ↦ by
    have hm : { src := (G.edges[ρ (2 * k)]).src, sym := (ρ (2 * k)).1,
                dst := n + (G.edges[ρ (2 * k)]).dst,
                prio := (G.edges[ρ (2 * k)]).prio1 : Transition } ∈ (buildD G).trans := by
      rw [buildD_mem_trans_iff]
      left
      refine ⟨ρ (2 * k), ?_⟩
      rw [(hown_alt (2 * k)).1 (by omega) |>.1]
      simp [n]
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    exact ⟨⟨i, hi⟩, heq⟩
  have hex1 : ∀ k, ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] =
        { src := n + (G.edges[ρ (2 * k)]).dst, sym := m,
          dst := (G.edges[ρ (2 * k)]).dst, prio := 0 } := fun k ↦ by
    have hm : { src := n + (G.edges[ρ (2 * k)]).dst, sym := m,
                dst := (G.edges[ρ (2 * k)]).dst, prio := 0 : Transition } ∈ (buildD G).trans := by
      rw [buildD_mem_trans_iff]
      right
      exact ⟨(G.edges[ρ (2 * k)]).dst,
        (hG.2.2.1 (G.edges[ρ (2 * k)]) (List.getElem_mem (ρ (2 * k)).2)).2.1,
        (hown_alt (2 * k)).1 (by omega) |>.2, rfl⟩
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    exact ⟨⟨i, hi⟩, heq⟩
  have hex2 : ∀ k, ∃ idx : Fin (buildD G).trans.length,
      (buildD G).trans[idx] =
        { src := (G.edges[ρ (2 * k + 1)]).src, sym := (ρ (2 * k + 1)).1,
          dst := (G.edges[ρ (2 * k + 1)]).dst, prio := (G.edges[ρ (2 * k + 1)]).prio1 } :=
    fun k ↦ by
      have hm : { src := (G.edges[ρ (2 * k + 1)]).src, sym := (ρ (2 * k + 1)).1,
                  dst := (G.edges[ρ (2 * k + 1)]).dst,
                  prio := (G.edges[ρ (2 * k + 1)]).prio1 : Transition } ∈ (buildD G).trans := by
        rw [buildD_mem_trans_iff]
        left
        refine ⟨ρ (2 * k + 1), ?_⟩
        rw [(hown_alt (2 * k + 1)).2 (by omega) |>.1]
        simp
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
      exact ⟨⟨i, hi⟩, heq⟩
  let r : ℕ → Fin (buildD G).trans.length := fun t ↦
    if t % 3 = 0 then (hex0 (t / 3)).choose
    else if t % 3 = 1 then (hex1 (t / 3)).choose
    else (hex2 (t / 3)).choose
  have hr0 : ∀ k, (buildD G).trans[r (3 * k)] =
      { src := (G.edges[ρ (2 * k)]).src, sym := (ρ (2 * k)).1,
        dst := n + (G.edges[ρ (2 * k)]).dst, prio := (G.edges[ρ (2 * k)]).prio1 } := fun k ↦ by
    have h : r (3 * k) = (hex0 k).choose := by simp [r]
    rw [getElem_fin_congr_sh h]; exact (hex0 k).choose_spec
  have hr1 : ∀ k, (buildD G).trans[r (3 * k + 1)] =
      { src := n + (G.edges[ρ (2 * k)]).dst, sym := m,
        dst := (G.edges[ρ (2 * k)]).dst, prio := 0 } := fun k ↦ by
    have h1 : (3 * k + 1) % 3 = 1 := by omega
    have h2 : (3 * k + 1) / 3 = k := by omega
    have h : r (3 * k + 1) = (hex1 k).choose := by simp [r, h1, h2]
    rw [getElem_fin_congr_sh h]; exact (hex1 k).choose_spec
  have hr2 : ∀ k, (buildD G).trans[r (3 * k + 2)] =
      { src := (G.edges[ρ (2 * k + 1)]).src, sym := (ρ (2 * k + 1)).1,
        dst := (G.edges[ρ (2 * k + 1)]).dst, prio := (G.edges[ρ (2 * k + 1)]).prio1 } :=
    fun k ↦ by
      have h1 : (3 * k + 2) % 3 = 2 := by omega
      have h2 : (3 * k + 2) / 3 = k := by omega
      have h : r (3 * k + 2) = (hex2 k).choose := by simp [r, h1, h2]
      rw [getElem_fin_congr_sh h]; exact (hex2 k).choose_spec
  refine ⟨r, ⟨by rw [hr0 0]; exact hplay.1, fun t ↦ ?_, fun t ↦ ?_⟩, ?_⟩
  · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · rw [getElem_fin_congr_sh (congrArg r (show t = 3 * (t / 3) by omega)), hr0 (t / 3)]
      simp [playWord, h]
    · rw [getElem_fin_congr_sh (congrArg r (show t = 3 * (t / 3) + 1 by omega)), hr1 (t / 3)]
      simp [playWord, h, m]
    · rw [getElem_fin_congr_sh (congrArg r (show t = 3 * (t / 3) + 2 by omega)), hr2 (t / 3)]
      have hne0 : t % 3 ≠ 0 := by omega
      have hne1 : t % 3 ≠ 1 := by omega
      simp [playWord, hne0, hne1]
  · have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · rw [getElem_fin_congr_sh (congrArg r (show t + 1 = 3 * (t / 3) + 1 by omega)),
        getElem_fin_congr_sh (congrArg r (show t = 3 * (t / 3) by omega)),
        hr1 (t / 3), hr0 (t / 3)]
    · rw [getElem_fin_congr_sh (congrArg r (show t + 1 = 3 * (t / 3) + 2 by omega)),
        getElem_fin_congr_sh (congrArg r (show t = 3 * (t / 3) + 1 by omega)),
        hr2 (t / 3), hr1 (t / 3)]
      exact hplay.2 (2 * (t / 3))
    · rw [getElem_fin_congr_sh (congrArg r (show t + 1 = 3 * (t / 3 + 1) by omega)),
        getElem_fin_congr_sh (congrArg r (show t = 3 * (t / 3) + 2 by omega)),
        hr0 (t / 3 + 1), hr2 (t / 3)]
      exact hplay.2 (2 * (t / 3) + 1)
  · exact (satisfiesParity_triples (d := G.maxPrio1)
      (fun k ↦ (hG.2.2.1 (G.edges[ρ k]) (List.getElem_mem (ρ k).2)).2.2.2.1)
      (fun k ↦ by rw [hr0 k]) (fun k ↦ by rw [hr1 k]) (fun k ↦ by rw [hr2 k])).mpr hsat1

/-- Every valid run of `buildD G` corresponds to a play `ρ` of `G` on `playWord G ρ`, with the
same parity acceptance as `χ₁(ρ)`. -/
theorem buildD_language_iff {G : TwoDimParityGame} (hG : G.WellFormed)
    (w : ωSequence (Fin (buildD G).alphabetSize)) :
    w ∈ (buildD G).language ↔
      ∃ ρ : ℕ → Fin G.edges.length, G.IsPlay ρ ∧ w = playWord G ρ ∧
        SatisfiesParity fun n ↦ (G.edges[ρ n]).prio1 :=
  ⟨buildD_language_mp hG w, buildD_language_mpr hG w⟩

/-! ### Local Step Characterization in `buildD` and `buildH` -/

/-- From an Adam vertex copy `2 * n + u` in `buildH G`, every valid step follows either the unique
matching Adam edge or goes to the sink when no outgoing edge matches `a`. -/
theorem buildH_step_from_adam_unique {G : TwoDimParityGame} (hG : G.WellFormed)
    {u : ℕ} (hu : u < G.owner.length) (ho : G.owner.getD u false = false)
    {a : ℕ} {s : (buildH G).Step} (hval : s.ValidFrom (some (2 * G.owner.length + u)) a) :
    (∃ i : Fin G.edges.length, a = i.1 ∧ (G.edges[i]).src = u ∧
      s.dst = some (2 * G.owner.length + (G.edges[i]).dst) ∧ s.prio = (G.edges[i]).prio2) ∨
    (s = .sink ∧ ∀ i : Fin G.edges.length, ¬ (a = i.1 ∧ (G.edges[i]).src = u)) := by
  cases s with
  | trans idx =>
    rcases (buildH_mem_trans_iff G ((buildH G).trans[idx])).mp (List.getElem_mem idx.2) with
      hDt | ⟨i, _, heq⟩ | ⟨i, hoi, heq⟩ | ⟨i, _, heq⟩ | ⟨i, _, _, _, _, heq⟩
    · exfalso
      have hsrc := (Option.some.inj hval.1).symm
      have hlt := ((buildD_wellFormed hG).2.2.2.2.1 _ hDt).1
      change ((buildH G).trans[idx]).src < 2 * G.owner.length at hlt
      omega
    · left
      have hsrc : (G.edges[i]).src = u := by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
      have hsym : a = i.1 := by
        simp only [ParityAutomaton.Step.validFrom_trans_iff, heq] at hval; exact hval.2.symm
      exact ⟨i, hsym, hsrc, by simp [heq], by simp [heq]⟩
    · exfalso
      have hsrc : (G.edges[i]).src = u := by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
      rw [hsrc, ho] at hoi; exact Bool.false_ne_true hoi
    · exfalso
      have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
    · exfalso
      have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
  | sink =>
    right
    refine ⟨rfl, fun i ⟨ha, hsrc⟩ ↦ ?_⟩
    have hm : { src := 2 * G.owner.length + (G.edges[i]).src, sym := i.1,
                dst := 2 * G.owner.length + (G.edges[i]).dst,
                prio := (G.edges[i]).prio2 : Transition } ∈ (buildH G).trans :=
      (buildH_mem_trans_iff G _).mpr (Or.inr (Or.inl ⟨i, hsrc.symm ▸ ho, rfl⟩))
    exact hval _ hm ⟨by dsimp only; omega, ha.symm⟩

/-- From an Eve vertex copy `2 * n + v` in `buildH G`, valid steps on `$` pick an outgoing Eve
edge `j` and move to `3 * n + j`; on any other letter the only valid step is `.sink`. -/
theorem buildH_step_from_eve_dollar {G : TwoDimParityGame} (hG : G.WellFormed)
    {v : ℕ} (hv : v < G.owner.length) (ho : G.owner.getD v false = true)
    {a : ℕ} {s : (buildH G).Step} (hval : s.ValidFrom (some (2 * G.owner.length + v)) a) :
    (a = G.edges.length ∧ ∃ j : Fin G.edges.length, (G.edges[j]).src = v ∧
      s.dst = some (3 * G.owner.length + j.1) ∧ s.prio = 0) ∨
    (s = .sink ∧ a ≠ G.edges.length) := by
  cases s with
  | trans idx =>
    rcases (buildH_mem_trans_iff G ((buildH G).trans[idx])).mp (List.getElem_mem idx.2) with
      hDt | ⟨i, hoi, heq⟩ | ⟨j, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, _, _, heq⟩
    · exfalso
      have hsrc := (Option.some.inj hval.1).symm
      have hlt := ((buildD_wellFormed hG).2.2.2.2.1 _ hDt).1
      change ((buildH G).trans[idx]).src < 2 * G.owner.length at hlt
      omega
    · exfalso
      have hsrc : (G.edges[i]).src = v := by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
      rw [hsrc, ho] at hoi; exact Bool.false_ne_true hoi.symm
    · left
      have hsrc : (G.edges[j]).src = v := by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
      have hsym : a = G.edges.length := by
        simp only [ParityAutomaton.Step.validFrom_trans_iff, heq] at hval; exact hval.2.symm
      exact ⟨hsym, j, hsrc, by simp [heq], by simp [heq]⟩
    · exfalso
      have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
    · exfalso
      have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
  | sink =>
    right
    refine ⟨rfl, fun ha ↦ ?_⟩
    obtain ⟨e, he, hsrc⟩ := hG.2.2.2 v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hm : { src := 2 * G.owner.length + (G.edges[j]'hj).src, sym := G.edges.length,
                dst := 3 * G.owner.length + j, prio := 0 : Transition } ∈ (buildH G).trans :=
      (buildH_mem_trans_iff G _).mpr (Or.inr (Or.inr (Or.inl ⟨⟨j, hj⟩, hsrc.symm ▸ ho, rfl⟩)))
    exact hval _ hm ⟨by dsimp only; omega, ha.symm⟩

/-- From a choice state `3 * n + i` in `buildH G`, valid steps are uniquely determined: honest
replay on `i` stays in `H`, dishonest edge `j ≠ i` jumps to `D`, and all other letters go to
`.sink`. -/
theorem buildH_step_from_choice_unique {G : TwoDimParityGame} (hG : G.WellFormed)
    {i : Fin G.edges.length} (ho : G.owner.getD (G.edges[i]).src false = true)
    {a : ℕ} {s : (buildH G).Step} (hval : s.ValidFrom (some (3 * G.owner.length + i.1)) a) :
    (a = i.1 ∧ s.dst = some (2 * G.owner.length + (G.edges[i]).dst) ∧
      s.prio = (G.edges[i]).prio2) ∨
    (∃ j : Fin G.edges.length, a = j.1 ∧ j ≠ i ∧ (G.edges[j]).src = (G.edges[i]).src ∧
      s.dst = some (G.edges[j]).dst ∧ s.prio = (G.edges[j]).prio2) ∨
    (s = .sink ∧ ∀ j : Fin G.edges.length, ¬ (a = j.1 ∧ (G.edges[j]).src = (G.edges[i]).src)) := by
  cases s with
  | trans idx =>
    rcases (buildH_mem_trans_iff G ((buildH G).trans[idx])).mp (List.getElem_mem idx.2) with
      hDt | ⟨k, _, heq⟩ | ⟨k, _, heq⟩ | ⟨k, _, heq⟩ | ⟨k, j, _, hsrc, hne, heq⟩
    · exfalso
      have hsrc := (Option.some.inj hval.1).symm
      have hlt := ((buildD_wellFormed hG).2.2.2.2.1 _ hDt).1
      change ((buildH G).trans[idx]).src < 2 * G.owner.length at hlt
      omega
    · exfalso
      have hsrc := (Option.some.inj hval.1).symm
      have hlt := (hG.2.2.1 (G.edges[k]) (List.getElem_mem k.2)).1
      rw [heq] at hsrc; dsimp only at hsrc; omega
    · exfalso
      have hsrc := (Option.some.inj hval.1).symm
      have hlt := (hG.2.2.1 (G.edges[k]) (List.getElem_mem k.2)).1
      rw [heq] at hsrc; dsimp only at hsrc; omega
    · left
      have hki : k = i := Fin.ext (by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega)
      subst hki
      exact ⟨by simpa only [heq] using hval.2.symm, by simp [heq], by simp [heq]⟩
    · right; left
      have hki : k = i := Fin.ext (by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega)
      subst hki
      exact ⟨j, by simpa only [heq] using hval.2.symm,
        hne, hsrc, by simp [heq], by simp [heq]⟩
  | sink =>
    right; right
    refine ⟨rfl, fun j ⟨ha, hsrc⟩ ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hm : { src := 3 * G.owner.length + j.1, sym := j.1,
                  dst := 2 * G.owner.length + (G.edges[j]).dst,
                  prio := (G.edges[j]).prio2 : Transition } ∈ (buildH G).trans :=
        (buildH_mem_trans_iff G _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, ho, rfl⟩))))
      exact hval _ hm ⟨rfl, ha.symm⟩
    · have hm : { src := 3 * G.owner.length + i.1, sym := j.1,
                  dst := (G.edges[j]).dst, prio := (G.edges[j]).prio2 : Transition } ∈
          (buildH G).trans :=
        (buildH_mem_trans_iff G _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, ho, hsrc, hji, rfl⟩))))
      exact hval _ hm ⟨rfl, ha.symm⟩

/-- From a vertex state `v < n` in `buildD G`, valid steps follow either the unique matching edge
`i` or `.sink`. -/
theorem buildD_step_from_vert {G : TwoDimParityGame}
    {v : ℕ} (hv : v < G.owner.length) {a : ℕ} {s : (buildD G).Step}
    (hval : s.ValidFrom (some v) a) :
    (∃ i : Fin G.edges.length, a = i.1 ∧ (G.edges[i]).src = v ∧
      s.dst = some (if G.owner.getD v false then (G.edges[i]).dst
        else G.owner.length + (G.edges[i]).dst) ∧
      s.prio = (G.edges[i]).prio1) ∨
    (s = .sink ∧ ∀ i : Fin G.edges.length, ¬ (a = i.1 ∧ (G.edges[i]).src = v)) := by
  cases s with
  | trans idx =>
    rcases (buildD_mem_trans_iff G ((buildD G).trans[idx])).mp (List.getElem_mem idx.2) with
      ⟨i, heq⟩ | ⟨v', _, _, heq⟩
    · left
      have hsrc : (G.edges[i]).src = v := by
        have := (Option.some.inj hval.1).symm
        rw [heq] at this; cases h : G.owner.getD (G.edges[i]).src false <;> simp_all
      have hsym : a = i.1 := by
        have := hval.2.symm; rw [heq] at this
        cases h : G.owner.getD (G.edges[i]).src false <;> simp_all
      refine ⟨i, hsym, hsrc, ?_, ?_⟩
      · simp only [ParityAutomaton.Step.dst_trans, heq, hsrc]
        cases G.owner.getD v false <;> rfl
      · simp only [ParityAutomaton.Step.prio_trans, heq]
        cases G.owner.getD (G.edges[i]).src false <;> rfl
    · exfalso
      have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
  | sink =>
    right
    refine ⟨rfl, fun i ⟨ha, hsrc⟩ ↦ ?_⟩
    have hm := (buildD_mem_trans_iff G _).mpr (Or.inl ⟨i, rfl⟩)
    apply hval _ hm
    cases G.owner.getD (G.edges[i]).src false <;> exact ⟨hsrc, ha.symm⟩

/-- From a dollar-waiting state `n + v` in `buildD G`, `$` moves deterministically to `v` with
priority `0`, while any other letter goes to `.sink`. -/
theorem buildD_step_from_dollar {G : TwoDimParityGame} (hG : G.WellFormed)
    {v : ℕ} (hv : v < G.owner.length) (ho : G.owner.getD v false = true)
    {a : ℕ} {s : (buildD G).Step} (hval : s.ValidFrom (some (G.owner.length + v)) a) :
    (a = G.edges.length ∧ s.dst = some v ∧ s.prio = 0) ∨
    (s = .sink ∧ a ≠ G.edges.length) := by
  cases s with
  | trans idx =>
    rcases (buildD_mem_trans_iff G ((buildD G).trans[idx])).mp (List.getElem_mem idx.2) with
      ⟨i, heq⟩ | ⟨v', _, _, heq⟩
    · exfalso
      have hsrc := (Option.some.inj hval.1).symm
      have hlt := (hG.2.2.1 (G.edges[i]) (List.getElem_mem i.2)).1
      rw [heq] at hsrc; cases h : G.owner.getD (G.edges[i]).src false <;>
        (rw [h] at hsrc; simp only [Bool.false_eq_true, ↓reduceIte] at hsrc; omega)
    · left
      have hvv' : v' = v := by
        have := (Option.some.inj hval.1).symm; rw [heq] at this; dsimp only at this; omega
      subst hvv'
      exact ⟨by simpa only [heq] using hval.2.symm, by simp [heq], by simp [heq]⟩
  | sink =>
    right
    refine ⟨rfl, fun ha ↦ ?_⟩
    have hm := (buildD_mem_trans_iff G _).mpr (Or.inr ⟨v, hv, ho, rfl⟩)
    exact hval _ hm ⟨rfl, ha.symm⟩


end Papers.arxiv_2310_13498
