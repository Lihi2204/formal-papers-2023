module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09833.Encodings
public import Papers.arxiv_2301_09833.TutteBridge

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Tutte's Theorem-Based Hybrid Boolean Encoding (`TutteEncoding`)

Formalizes Section 5.2 and Appendix A of Vardi and Zhang (2023),
`arXiv:2301.09833v2`, on `BicoloredGraph`, `HybridConstraint`, and `oddComponentsCount`:

- **Variable family (`TutteVar`)**: exact variable count `|V|^2 + |E| + (d + 2) * |V|` proved in
  `tutteVar_card` (`mainPaper.tex:390`).
- **Constraint blocks**: `remainingEdgesConstraints`, `connectedComponentConstraints`,
  `validComponentConstraints`, `oddConstraints`, `tutteConditionConstraints`, and `tutteEncoding`.
- **Proposition 3 (`tutteEncoding_isSatisfiable_iff_not_forallPMVC`, `mainPaper.tex:386-388`)**:
  `tutteEncoding G legalF` is satisfiable if and only if `G` violates `FORALL-PMVC` w.r.t. the
  legal coloring set `C` represented by `legalF`.

## Source correspondence

- `mainPaper.tex`:
  - Section 5.2 (`\label{subsec:tutte}`, `mainPaper.tex:351-390`) & Appendix A
    (`mainPaper.tex:544-548`): `TutteVar`, `tutteVar_card`, `remainingEdgesConstraints`,
    `connectedComponentConstraints`, `validComponentConstraints`, `oddConstraints`,
    `tutteConditionConstraints`, `tutteEncoding`,
    `tutteEncoding_isSatisfiable_iff_not_forallPMVC`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Finset PropositionalLogic
open scoped Graph

/-! ### 1. Tutte Encoding Variables and Exact Variable Count -/

/-- Variable type for `TutteEncoding`: vertex color indicators `vc`, Tutte-set indicators
`inTutte`, remaining-edge indicators `remEdge`, component membership `cc`, and odd-component
indicators `oddComp`. -/
inductive TutteVar (V β : Type*) (d : ℕ) (G : BicoloredGraph V β d) : Type _
  | vc (v : V) (i : Fin d)
  | inTutte (v : V)
  | remEdge (e : E(G.toGraph))
  | cc (v : V) (i : V)
  | oddComp (i : V)

/-- Canonical equivalence decomposing `TutteVar V β d G` into finite product and sum types. -/
def tutteVarEquiv (V β : Type*) (d : ℕ) (G : BicoloredGraph V β d) :
    TutteVar V β d G ≃ (V × Fin d) ⊕ V ⊕ E(G.toGraph) ⊕ (V × V) ⊕ V where
  toFun
    | .vc v i => .inl (v, i)
    | .inTutte v => .inr (.inl v)
    | .remEdge e => .inr (.inr (.inl e))
    | .cc v i => .inr (.inr (.inr (.inl (v, i))))
    | .oddComp i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl (v, i) => .vc v i
    | .inr (.inl v) => .inTutte v
    | .inr (.inr (.inl e)) => .remEdge e
    | .inr (.inr (.inr (.inl (v, i)))) => .cc v i
    | .inr (.inr (.inr (.inr i))) => .oddComp i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

noncomputable instance instFintypeTutteVar {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) [Fintype E(G.toGraph)] :
    Fintype (TutteVar V β d G) :=
  Fintype.ofEquiv _ (tutteVarEquiv V β d G).symm

/-- Exact variable count (`mainPaper.tex:390`): `TutteEncoding` uses
`|V|^2 + |E| + (d + 2) * |V|` variables. -/
theorem tutteVar_card {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) [Fintype E(G.toGraph)] :
    Fintype.card (TutteVar V β d G) =
      (Fintype.card V) ^ 2 + Fintype.card E(G.toGraph) + (d + 2) * Fintype.card V := by
  rw [Fintype.card_congr (tutteVarEquiv V β d G)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### 2. Tutte Encoding Constraint Groups -/

/-- `RemainingEdges` constraint group (`mainPaper.tex:356`): `e` remains in
`G[V \ S]_c` iff neither endpoint is in `S` and both endpoint colors agree with `c`. -/
def remainingEdgesConstraints {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) : HybridFormula (TutteVar V β d G) :=
  { c | ∃ (e : E(G.toGraph)) (u v : V), G.toGraph.IsLink e.1 u v ∧
    c = HybridConstraint.prop
      (PropositionalLogic.iff (.var (.remEdge e))
        (.and (.neg (.var (.inTutte u)))
          (.and (.neg (.var (.inTutte v)))
            (.and (.var (.vc u (G.endpointColor e.1 u)))
              (.var (.vc v (G.endpointColor e.1 v))))))) }

theorem remainingEdgesConstraints_def {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d) :
    remainingEdgesConstraints G =
      { c | ∃ (e : E(G.toGraph)) (u v : V), G.toGraph.IsLink e.1 u v ∧
        c = HybridConstraint.prop
          (PropositionalLogic.iff (.var (.remEdge e))
            (.and (.neg (.var (.inTutte u)))
              (.and (.neg (.var (.inTutte v)))
                (.and (.var (.vc u (G.endpointColor e.1 u)))
                  (.var (.vc v (G.endpointColor e.1 v))))))) } := by
  rfl

/-- `ConnectedComponent` (`mainPaper.tex:365`): endpoints of any surviving edge lie in the same
connected component. -/
noncomputable def connectedComponentConstraints {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) : HybridFormula (TutteVar V β d G) :=
  { c | ∃ (e : E(G.toGraph)) (u v : V), G.toGraph.IsLink e.1 u v ∧
    c = HybridConstraint.prop
      (PropositionalLogic.imp (.var (.remEdge e))
        (conjList ((Finset.univ : Finset V).toList.map fun i ↦
          PropositionalLogic.iff (.var (.cc v i)) (.var (.cc u i))))) }

theorem connectedComponentConstraints_def {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) :
    connectedComponentConstraints G =
      { c | ∃ (e : E(G.toGraph)) (u v : V), G.toGraph.IsLink e.1 u v ∧
        c = HybridConstraint.prop
          (PropositionalLogic.imp (.var (.remEdge e))
            (conjList ((Finset.univ : Finset V).toList.map fun i ↦
              PropositionalLogic.iff (.var (.cc v i)) (.var (.cc u i))))) } := by
  rfl

/-- `ValidComponent` (`mainPaper.tex:372`): each vertex belongs either to the Tutte set `S` or to
exact-one connected component index `i ∈ V`. -/
noncomputable def validComponentConstraints {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) : HybridFormula (TutteVar V β d G) :=
  { c | ∃ v : V,
    c = HybridConstraint.exactOne
      (((Finset.univ : Finset V).toList.map fun i ↦ TutteVar.cc v i) ++ [.inTutte v]) }

theorem validComponentConstraints_def {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) :
    validComponentConstraints G =
      { c | ∃ v : V,
        c = HybridConstraint.exactOne
          (((Finset.univ : Finset V).toList.map fun i ↦ TutteVar.cc v i) ++ [.inTutte v]) } := by
  rfl

/-- `Odd` (`mainPaper.tex:377`): `Odd_i ↔ ⨁_{v ∈ V} cc_v^i`. -/
noncomputable def oddConstraints {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) : HybridFormula (TutteVar V β d G) :=
  { c | ∃ i : V,
    c = HybridConstraint.iffXor (.oddComp i)
      ((Finset.univ : Finset V).toList.map fun v ↦ TutteVar.cc v i) }

theorem oddConstraints_def {V β : Type*} [Fintype V] {d : ℕ} (G : BicoloredGraph V β d) :
    oddConstraints G =
      { c | ∃ i : V,
        c = HybridConstraint.iffXor (.oddComp i)
          ((Finset.univ : Finset V).toList.map fun v ↦ TutteVar.cc v i) } := by
  rfl

/-- `TutteCondition` (`mainPaper.tex:381`): `∑_i Odd_i > ∑_v T_v`, encoded as the pseudo-Boolean
inequality `∑_i Odd_i - ∑_v T_v ≥ 1`. -/
noncomputable def tutteConditionConstraints {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) : HybridFormula (TutteVar V β d G) :=
  { HybridConstraint.pseudoBool
      (((Finset.univ : Finset V).toList.map fun i ↦ ((1 : ℤ), TutteVar.oddComp i)) ++
       ((Finset.univ : Finset V).toList.map fun v ↦ ((-1 : ℤ), TutteVar.inTutte v)))
      1 }

theorem tutteConditionConstraints_def {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) :
    tutteConditionConstraints G =
      { HybridConstraint.pseudoBool
          (((Finset.univ : Finset V).toList.map fun i ↦ ((1 : ℤ), TutteVar.oddComp i)) ++
           ((Finset.univ : Finset V).toList.map fun v ↦ ((-1 : ℤ), TutteVar.inTutte v)))
          1 } := by
  rfl

/-- Full `TutteEncoding` formula (`mainPaper.tex:384`). -/
noncomputable def tutteEncoding {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) (legalF : HybridFormula (V × Fin d)) :
    HybridFormula (TutteVar V β d G) :=
  HybridFormula.map (fun p ↦ .vc p.1 p.2) (validColoringFormula V d) ∪
  HybridFormula.map (fun p ↦ .vc p.1 p.2) legalF ∪
  remainingEdgesConstraints G ∪
  connectedComponentConstraints G ∪
  validComponentConstraints G ∪
  oddConstraints G ∪
  tutteConditionConstraints G

theorem tutteEncoding_def {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) (legalF : HybridFormula (V × Fin d)) :
    tutteEncoding G legalF =
      HybridFormula.map (fun p ↦ .vc p.1 p.2) (validColoringFormula V d) ∪
      HybridFormula.map (fun p ↦ .vc p.1 p.2) legalF ∪
      remainingEdgesConstraints G ∪
      connectedComponentConstraints G ∪
      validComponentConstraints G ∪
      oddConstraints G ∪
      tutteConditionConstraints G := by
  rfl

/-! ### 3. Proposition 3 (`prop:tutteencoding`): Correctness of `tutteEncoding` -/

private lemma odd_exists_mem_of_odd_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (hodd : Odd (∑ a ∈ s, f a)) : ∃ a ∈ s, Odd (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hodd
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Nat.odd_add] at hodd
    by_cases hfa : Odd (f a)
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · have hsum : Odd (∑ x ∈ s, f x) := by
        rw [← Nat.not_even_iff_odd]
        exact fun hev ↦ hfa (hodd.mpr hev)
      obtain ⟨b, hbs, hfb⟩ := ih hsum
      exact ⟨b, Finset.mem_insert_of_mem hbs, hfb⟩

/-- Express the integer cardinality of a filtered `Finset` as a `0/1` indicator sum. -/
theorem int_card_filter_eq_sum {α : Type*} (s : Finset α) (p : α → Bool) :
    ((s.filter fun a ↦ p a = true).card : ℤ) =
      ∑ a ∈ s, if p a = true then (1 : ℤ) else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    cases hpa : p a
    · simp only [Finset.filter_insert, hpa, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_insert ha, zero_add, ih]
    · simp only [Finset.filter_insert, hpa, ↓reduceIte, Finset.sum_insert ha]
      have hna : a ∉ s.filter (fun b ↦ p b = true) := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hna, Nat.cast_add, Nat.cast_one, ih]
      omega

/-- Assignment-level characterization of `tutteConditionConstraints G`. -/
theorem satisfies_tutteCondition_iff {V β : Type*} [Fintype V] {d : ℕ}
    {G : BicoloredGraph V β d} (σ : TutteVar V β d G → Bool) :
    SatisfiesFormula σ (tutteConditionConstraints G) ↔
      (Finset.univ.filter fun v : V ↦ σ (.inTutte v) = true).card <
        (Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true).card := by
  classical
  rw [satisfiesFormula_iff]
  simp only [tutteConditionConstraints, Set.mem_singleton_iff, forall_eq,
    HybridConstraint.satisfies_pseudoBool, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  rw [sum_map_univ_toList (fun i : V ↦ if σ (.oddComp i) then (1 : ℤ) else 0),
    sum_map_univ_toList (fun v : V ↦ if σ (.inTutte v) then (-1 : ℤ) else 0)]
  have h1 : (∑ i : V, if σ (.oddComp i) = true then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true).card : ℤ) :=
    (int_card_filter_eq_sum Finset.univ (fun i ↦ σ (.oddComp i))).symm
  have h2 : (∑ v : V, if σ (.inTutte v) = true then (-1 : ℤ) else 0) =
      -((Finset.univ.filter fun v : V ↦ σ (.inTutte v) = true).card : ℤ) := by
    rw [int_card_filter_eq_sum Finset.univ (fun v ↦ σ (.inTutte v)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases σ (.inTutte v) <;> rfl
  rw [h1, h2]
  omega

/-- **Proposition 3 (`\label{prop:tutteencoding}`, `mainPaper.tex:386-388`)**:
`tutteEncoding G legalF` is satisfiable if and only if `G` violates `FORALL-PMVC` w.r.t. the
legal coloring set `C` represented by `legalF`. -/
theorem tutteEncoding_isSatisfiable_iff_not_forallPMVC {V β : Type*} [Fintype V] {d : ℕ}
    (G : BicoloredGraph V β d) {C : Set (V → Fin d)} {legalF : HybridFormula (V × Fin d)}
    (hrep : RepresentsLegalColorings C legalF) :
    IsSatisfiableFormula (tutteEncoding G legalF) ↔ ¬ G.SatisfiesForallPMVC C := by
  classical
  rw [isSatisfiableFormula_iff, BicoloredGraph.satisfiesForallPMVC_iff,
    representsLegalColorings_iff] at *
  constructor
  · rintro ⟨σ, hσ⟩ hforall
    simp only [tutteEncoding, satisfiesFormula_union] at hσ
    rcases hσ with ⟨⟨⟨⟨⟨⟨hval, hleg⟩, hrem⟩, hcc⟩, hvcmp⟩, hodd⟩, htc⟩
    rw [satisfiesFormula_iff] at hrem hcc hvcmp hodd
    rw [satisfiesFormula_map, satisfiesFormula_validColoringFormula_iff] at hval
    obtain ⟨c, hcσ⟩ := hval
    rw [satisfiesFormula_map] at hleg
    have hcC : c ∈ C := (hrep (σ ∘ fun p ↦ .vc p.1 p.2) c hcσ).mp hleg
    let Gc := (G.inducedColorGraph c).toGraph
    let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
    let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
    let S : Finset V := Finset.univ.filter fun v ↦ σ (.inTutte v) = true
    obtain ⟨m, A, hdisjS, hpair, hcov, hconn, hno⟩ := exists_components_deleteVerts Gc hV S
    have hvcmp_spec : ∀ v : V,
        (Finset.univ.filter fun i : V ↦ σ (.cc v i) = true).card +
          (if σ (.inTutte v) = true then 1 else 0) = 1 := fun v ↦ by
      have hk := hvcmp _ ⟨v, rfl⟩
      simp only [HybridConstraint.satisfies_exactK, List.filter_append, List.length_append,
        List.filter_map, List.length_map, Function.comp_def] at hk
      rw [length_filter_univ_toList (fun i ↦ σ (.cc v i))] at hk
      cases htv : σ (.inTutte v) <;> simpa [htv] using hk
    have hnotS_uniq : ∀ {v : V}, v ∉ S →
        ∃! i : V, σ (.cc v i) = true := fun {v} hvS ↦ by
      have hvF : σ (.inTutte v) = false := by
        simpa [S, Finset.mem_filter] using hvS
      have hcard := hvcmp_spec v
      rw [hvF] at hcard
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcard
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
      · have hmem : i₀ ∈ Finset.univ.filter (fun i : V ↦ σ (.cc v i) = true) := by
          rw [hi₀]; exact Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp hmem).2
      · have hmem : i ∈ ({i₀} : Finset V) := by
          rw [← hi₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        exact Finset.mem_singleton.mp hmem
    have hS_none : ∀ {v : V}, v ∈ S → ∀ i : V, σ (.cc v i) = false := fun {v} hvS i ↦ by
      have hvT : σ (.inTutte v) = true := (Finset.mem_filter.mp hvS).2
      have hcard := hvcmp_spec v
      rw [hvT] at hcard
      simp only [↓reduceIte, Nat.add_eq_right] at hcard
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hcard
      have hi := hcard i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Bool.eq_false_iff.mpr hi
    have hadj_cc : ∀ {u v : V}, u ∉ S → v ∉ S → Gc.Adj u v →
        ∀ i : V, σ (.cc v i) = σ (.cc u i) := by
      intro u v huS hvS hadj i
      obtain ⟨e, heGc⟩ := hadj
      have heGcl : Gc.IsLink e u v := heGc
      rw [BicoloredGraph.inducedColorGraph_isLink_iff] at heGcl
      have heE : e ∈ E(G.toGraph) := heGcl.1.edge_mem
      have hrem_e := hrem _ ⟨⟨e, heE⟩, u, v, heGcl.1, rfl⟩
      simp only [HybridConstraint.satisfies_prop, eval_iff, eval_var, eval_and, eval_neg,
        beq_iff_eq] at hrem_e
      have huF : σ (.inTutte u) = false := by simpa [S, Finset.mem_filter] using huS
      have hvF : σ (.inTutte v) = false := by simpa [S, Finset.mem_filter] using hvS
      have hcu : σ (.vc u (G.endpointColor e u)) = true := by
        simpa [heGcl.2.1] using hcσ u (G.endpointColor e u)
      have hcv : σ (.vc v (G.endpointColor e v)) = true := by
        simpa [heGcl.2.2] using hcσ v (G.endpointColor e v)
      have hremT : σ (.remEdge ⟨e, heE⟩) = true := by
        rw [hrem_e]
        simp only [huF, hvF, hcu, hcv, Bool.not_false, Bool.and_self]
      have hcc_e := hcc _ ⟨⟨e, heE⟩, u, v, heGcl.1, rfl⟩
      simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
        Bool.not_eq_true'] at hcc_e
      rcases hcc_e with hnot | hall
      · simp [hremT] at hnot
      · rw [eval_conjList_eq_true_iff] at hall
        have hi := hall (PropositionalLogic.iff (.var (.cc v i)) (.var (.cc u i)))
          (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
        simp only [eval_iff, eval_var, beq_iff_eq] at hi
        exact hi
    have hcomp_idx : ∀ j : Fin m, ∃ i₀ : V, ∀ v ∈ A j, ∀ i : V,
        σ (.cc v i) = true ↔ i = i₀ := by
      intro j
      obtain ⟨x₀⟩ := (hconn j).nonempty
      have hx₀_A : x₀.1.1 ∈ A j := by
        simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using x₀.2
      have hx₀_notS : x₀.1.1 ∉ S := fun h ↦ Finset.disjoint_left.mp (hdisjS j) h hx₀_A
      obtain ⟨i₀, hi₀, hi₀_uniq⟩ := hnotS_uniq hx₀_notS
      refine ⟨i₀, fun v hvA i ↦ ?_⟩
      have hv_coe : (⟨v, hV ▸ Set.mem_univ v⟩ : V(Gc)) ∈
          ((A j).map (vertexSetEmb Gc hV) : Set V(Gc)) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hvA, Subtype.ext (vertexSetEmb_apply Gc hV v)⟩)
      let y : ((A j).map (vertexSetEmb Gc hV) : Set V(Gc)) := ⟨⟨v, hV ▸ Set.mem_univ v⟩, hv_coe⟩
      obtain ⟨p⟩ := (hconn j).preconnected x₀ y
      have hwalk_eq : ∀ {a b : ((A j).map (vertexSetEmb Gc hV) : Set V(Gc))},
          (Gc.toSimpleGraph.induce ((A j).map (vertexSetEmb Gc hV) : Set V(Gc))).Walk a b →
          σ (.cc b.1.1 i) = σ (.cc a.1.1 i) := by
        intro a b p
        induction p with
        | nil => rfl
        | @cons a c b hac _ ih =>
          have haA : a.1.1 ∈ A j := by
            simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using a.2
          have hcA : c.1.1 ∈ A j := by
            simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using c.2
          have haS : a.1.1 ∉ S := fun h ↦ Finset.disjoint_left.mp (hdisjS j) h haA
          have hcS : c.1.1 ∉ S := fun h ↦ Finset.disjoint_left.mp (hdisjS j) h hcA
          have hadj : Gc.Adj a.1.1 c.1.1 := (Gc.toSimpleGraph_adj_iff a.1 c.1).mp hac
          exact ih.trans (hadj_cc haS hcS hadj i)
      have heq : σ (.cc v i) = σ (.cc x₀.1.1 i) := hwalk_eq p
      rw [heq]
      exact ⟨fun h ↦ hi₀_uniq i h, fun h ↦ h ▸ hi₀⟩
    let compIdx : Fin m → V := fun j ↦ (hcomp_idx j).choose
    have hcompIdx_spec : ∀ j : Fin m, ∀ v ∈ A j, ∀ i : V,
        σ (.cc v i) = true ↔ i = compIdx j := fun j ↦ (hcomp_idx j).choose_spec
    let O : V → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ σ (.cc v i) = true
    have hO_eq : ∀ i : V, O i = (Finset.univ.filter fun j : Fin m ↦ compIdx j = i).biUnion A := by
      intro i
      ext v
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hv
        have hv_notS : v ∉ S := fun hS ↦ by rw [hS_none hS i] at hv; cases hv
        rcases hcov v with hS | ⟨j, hj⟩
        · exact (hv_notS hS).elim
        · exact ⟨j, ((hcompIdx_spec j v hj i).mp hv).symm, hj⟩
      · rintro ⟨j, hji, hj⟩
        exact (hcompIdx_spec j v hj i).mpr hji.symm
    have hO_card : ∀ i : V,
        (O i).card = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ compIdx j = i), (A j).card :=
      fun i ↦ by
        rw [hO_eq i, Finset.card_biUnion]
        intro j₁ _ j₂ _ hne
        exact hpair hne
    have hodd_O : ∀ i : V, σ (.oddComp i) = true →
        ∃ j : Fin m, compIdx j = i ∧ Odd (A j).card := by
      intro i hi
      have hxi := hodd _ ⟨i, rfl⟩
      simp only [HybridConstraint.satisfies_iffXor, List.filter_map, List.length_map,
        Function.comp_def] at hxi
      rw [length_filter_univ_toList (fun v ↦ σ (.cc v i))] at hxi
      have hcard_odd : Odd (O i).card := hxi.mp hi
      rw [hO_card i] at hcard_odd
      obtain ⟨j, hjf, hjodd⟩ := odd_exists_mem_of_odd_sum _ _ hcard_odd
      exact ⟨j, (Finset.mem_filter.mp hjf).2, hjodd⟩
    let oddI : Finset V := Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true
    let oddJ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Odd (A j).card
    have hinj : ∀ i ∈ oddI, ∃ j ∈ oddJ, compIdx j = i := fun i hi ↦ by
      have hi' : σ (.oddComp i) = true := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hji, hjodd⟩ := hodd_O i hi'
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjodd⟩, hji⟩
    have hcard_le : oddI.card ≤ oddJ.card := by
      by_cases hm : m = 0
      · subst hm
        have hoddI_empty : oddI = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          exact Fin.elim0 (hinj i hi).choose
        rw [hoddI_empty, Finset.card_empty]
        exact Nat.zero_le _
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        let f : V → Fin m := fun i ↦ if h : i ∈ oddI then (hinj i h).choose else ⟨0, hm_pos⟩
        have hf_maps : Set.MapsTo f oddI oddJ := fun i hi ↦ by
          rw [Finset.mem_coe] at hi ⊢
          simp only [f, hi, ↓reduceDIte]
          exact (hinj i hi).choose_spec.1
        have hf_inj : Set.InjOn f oddI := fun i₁ hi₁ i₂ hi₂ heq ↦ by
          rw [Finset.mem_coe] at hi₁ hi₂
          simp only [f, hi₁, hi₂, ↓reduceDIte] at heq
          have h1 := (hinj i₁ hi₁).choose_spec.2
          have h2 := (hinj i₂ hi₂).choose_spec.2
          rw [← h1, ← h2, heq]
        exact Finset.card_le_card_of_injOn f hf_maps hf_inj
    have hlt_S : S.card < oddI.card := (satisfies_tutteCondition_iff σ).mp htc
    have hodd_count : oddComponentsCount Gc hV S = oddJ.card :=
      oddComponentsCount_eq_card_filter_odd_of_components Gc hV hdisjS hpair hcov hconn
        (fun i j hij u hu v hv hadj ↦ hno hij hu hv hadj)
    have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
      rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV]
      exact ⟨S, by omega⟩
    exact hno_pm ((G.hasPerfectMatchingWithColoring_iff_inducedColorGraph c).mp (hforall c hcC))
  · intro hnot
    push Not at hnot
    obtain ⟨c, hcC, hno_col⟩ := hnot
    let Gc := (G.inducedColorGraph c).toGraph
    let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
    let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
    have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
      rwa [← G.hasPerfectMatchingWithColoring_iff_inducedColorGraph c]
    rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV] at hno_pm
    obtain ⟨S, hS_tutte⟩ := hno_pm
    obtain ⟨m, A, hdisjS, hpair, hcov, hconn, hno⟩ := exists_components_deleteVerts Gc hV S
    have hrep_j : ∀ j : Fin m, ∃ v : V, v ∈ A j := fun j ↦ by
      obtain ⟨x⟩ := (hconn j).nonempty
      have hxA : x.1.1 ∈ A j := by
        simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using x.2
      exact ⟨x.1.1, hxA⟩
    let rep : Fin m → V := fun j ↦ (hrep_j j).choose
    have hrep_mem : ∀ j : Fin m, rep j ∈ A j := fun j ↦ (hrep_j j).choose_spec
    have hrep_inj : Function.Injective rep := fun j₁ j₂ heq ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hpair hne) (hrep_mem j₁) (heq ▸ hrep_mem j₂)
    let σ : TutteVar V β d G → Bool
      | .vc v i => decide (c v = i)
      | .inTutte v => decide (v ∈ S)
      | .remEdge e =>
          decide (∀ u v : V, G.toGraph.IsLink e.1 u v →
            u ∉ S ∧ v ∉ S ∧ G.endpointColor e.1 u = c u ∧ G.endpointColor e.1 v = c v)
      | .cc v i => decide (∃ j : Fin m, rep j = i ∧ v ∈ A j)
      | .oddComp i => decide (∃ j : Fin m, rep j = i ∧ Odd (A j).card)
    refine ⟨σ, ?_⟩
    simp only [tutteEncoding, satisfiesFormula_union]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [satisfiesFormula_map, satisfiesFormula_validColoringFormula_iff]
      exact ⟨c, fun _ _ ↦ rfl⟩
    · rw [satisfiesFormula_map]
      exact (hrep _ c fun _ _ ↦ rfl).mpr hcC
    · rw [satisfiesFormula_iff]
      rintro k ⟨e, u, v, hlink, rfl⟩
      simp only [HybridConstraint.satisfies_prop, eval_iff, eval_var, eval_and, eval_neg,
        beq_iff_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', σ, decide_eq_true_eq,
        decide_eq_false_iff_not]
      constructor
      · intro hall
        obtain ⟨huS, hvS, hcu, hcv⟩ := hall u v hlink
        exact ⟨huS, hvS, hcu.symm, hcv.symm⟩
      · rintro ⟨huS, hvS, hcu, hcv⟩ x y hxy
        rcases Graph.IsLink.eq_and_eq_or_eq_and_eq hlink hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huS, hvS, hcu.symm, hcv.symm⟩
        · exact ⟨hvS, huS, hcv.symm, hcu.symm⟩
    · rw [satisfiesFormula_iff]
      rintro k ⟨e, u, v, hlink, rfl⟩
      simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
        Bool.not_eq_true']
      by_cases hrem : σ (.remEdge e) = true
      · right
        rw [eval_conjList_eq_true_iff]
        rintro _ hmem
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        simp only [eval_iff, eval_var, beq_iff_eq]
        have hall := of_decide_eq_true hrem u v hlink
        obtain ⟨huS, hvS, hcu, hcv⟩ := hall
        rcases hcov u with h | ⟨j₁, hj₁⟩; · exact (huS h).elim
        rcases hcov v with h | ⟨j₂, hj₂⟩; · exact (hvS h).elim
        have hj12 : j₁ = j₂ := by
          by_contra hne
          have hadjGc : Gc.Adj u v :=
            ⟨e.1, (G.inducedColorGraph_isLink_iff c).mpr ⟨hlink, hcu, hcv⟩⟩
          exact hno hne hj₁ hj₂ hadjGc
        subst hj12
        apply Bool.eq_iff_iff.mpr
        simp only [σ, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hji, hvj⟩
          have heq : j = j₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hpair hne) hvj hj₂
          exact ⟨j₁, heq ▸ hji, hj₁⟩
        · rintro ⟨j, hji, huj⟩
          have heq : j = j₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hpair hne) huj hj₁
          exact ⟨j₁, heq ▸ hji, hj₂⟩
      · left; exact Bool.eq_false_iff.mpr hrem
    · rw [satisfiesFormula_iff]
      rintro k ⟨v, rfl⟩
      simp only [HybridConstraint.satisfies_exactK, List.filter_append, List.length_append,
        List.filter_map, List.length_map, Function.comp_def, List.filter_cons, List.filter_nil]
      rw [length_filter_univ_toList (fun i ↦ σ (.cc v i))]
      rcases hcov v with hvS | ⟨j₀, hj₀⟩
      · have hemp : (Finset.univ.filter fun i : V ↦ σ (.cc v i) = true) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq] at hi
          obtain ⟨j, _, hvj⟩ := hi
          exact Finset.disjoint_left.mp (hdisjS j) hvS hvj
        rw [hemp, Finset.card_empty]
        simp [σ, hvS]
      · have hvS : v ∉ S := fun hS ↦ Finset.disjoint_left.mp (hdisjS j₀) hS hj₀
        have hsing : (Finset.univ.filter fun i : V ↦ σ (.cc v i) = true) = {rep j₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, σ,
            decide_eq_true_eq]
          constructor
          · rintro ⟨j, rfl, hvj⟩
            have heq : j = j₀ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hpair hne) hvj hj₀
            exact congrArg rep heq
          · rintro rfl
            exact ⟨j₀, rfl, hj₀⟩
        rw [hsing, Finset.card_singleton]
        simp [σ, hvS]
    · rw [satisfiesFormula_iff]
      rintro k ⟨i, rfl⟩
      simp only [HybridConstraint.satisfies_iffXor, List.filter_map, List.length_map,
        Function.comp_def]
      rw [length_filter_univ_toList (fun v ↦ σ (.cc v i))]
      by_cases hi : ∃ j : Fin m, rep j = i
      · obtain ⟨j, rfl⟩ := hi
        have hset : (Finset.univ.filter fun v : V ↦ σ (.cc v (rep j)) = true) = A j := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq]
          exact ⟨fun ⟨j', hj', hvj'⟩ ↦ hrep_inj hj' ▸ hvj', fun hv ↦ ⟨j, rfl, hv⟩⟩
        rw [hset]
        simp only [σ, decide_eq_true_eq]
        exact ⟨fun ⟨j', hj', hoddj⟩ ↦ hrep_inj hj' ▸ hoddj, fun hoddj ↦ ⟨j, rfl, hoddj⟩⟩
      · have hemp : (Finset.univ.filter fun v : V ↦ σ (.cc v i) = true) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, decide_eq_true_eq] at hv
          exact hi ⟨hv.choose, hv.choose_spec.1⟩
        rw [hemp, Finset.card_empty]
        simp only [σ, decide_eq_true_eq, Nat.not_odd_zero, iff_false]
        rintro ⟨j, hj, _⟩
        exact hi ⟨j, hj⟩
    · rw [satisfies_tutteCondition_iff]
      have hS_eq : (Finset.univ.filter fun v : V ↦ σ (.inTutte v) = true) = S := by
        ext v; simp [σ]
      have hodd_card : (Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true).card =
          (Finset.univ.filter fun j : Fin m ↦ Odd (A j).card).card := by
        let oddJ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Odd (A j).card
        let oddI : Finset V := Finset.univ.filter fun i : V ↦ σ (.oddComp i) = true
        have himg : oddJ.image rep = oddI := by
          ext i
          simp only [oddI, oddJ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            σ, decide_eq_true_eq]
          exact ⟨fun ⟨j, hj, hij⟩ ↦ ⟨j, hij, hj⟩, fun ⟨j, hij, hj⟩ ↦ ⟨j, hj, hij⟩⟩
        change oddI.card = oddJ.card
        rw [← himg, Finset.card_image_of_injective _ hrep_inj]
      have hcount := oddComponentsCount_eq_card_filter_odd_of_components Gc hV hdisjS hpair hcov
        hconn (fun i j hij u hu v hv hadj ↦ hno hij hu hv hadj)
      rw [hS_eq, hodd_card, ← hcount]
      exact hS_tutte

end Papers.arxiv_2301_09833
