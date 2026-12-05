module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Denecker, David S. Warren, "The Logic
   of Logic Programming", arXiv:2304.13430, https://arxiv.org/abs/2304.13430. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2304_13430.Programs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Basic

/-!
# Program Modularization into Component Subdefinitions (Section 4)

This file formalizes Section 4 of Marc Denecker and David S. Warren,
*"The Logic of Logic Programming"* (`arXiv:2304.13430`):

- **Component partitions (`DefPartition`, `main.tex:325–326`)**: Partitioning a formal definition
  `D` into subdefinitions `D_0, …, D_{n-1}` such that each defined predicate is defined in a
  unique module (`existsUnique_module_of_mem_defPreds`).
- **Module-level and predicate-level acyclicity (`ModDepEdge`, `AcyclicModDep`,
  `AcyclicCrossModulePredDep`, `main.tex:325–326`)**: Proof that `AcyclicModDep` implies
  `AcyclicCrossModulePredDep` (`AcyclicModDep.to_acyclicCrossModulePredDep`).
- **General definition modularization**:
  - `satisfiesDef_iff_forall_modules_of_acyclicModDep`: `M ⊨_D D ↔ ∀ i, M ⊨_D D_i` for
    arbitrary (possibly infinite) formal definitions under `AcyclicModDep`.
  - `satisfiesDef_iff_forall_modules_of_finite_defPreds`: same equivalence under the weaker
    `AcyclicCrossModulePredDep` whenever `Def(D)` is finite.
- **Theorem 4.1 (`main.tex:328–336`)**: `LogicProgram.program_modularization_tfae` (and finite-
  predicate variant `LogicProgram.program_modularization_tfae_of_finite_defPreds`), proving the
  three-way equivalence of:
  1. `M ≅_Σ LHM^{CF}(P)`;
  2. `M` satisfies `D` and `H(CF)`;
  3. `M` satisfies `D_0, …, D_{n-1}` and `H(CF)`.
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

universe u v w uα

/-- A partition of a formal definition `D` into `n` component subdefinitions `D_0, …, D_{n-1}`
such that each defined predicate is defined in a unique module (`main.tex:325–326`). -/
structure DefPartition {L : FirstOrder.Language.{u, v}} {α : Type uα}
    (D : FormalDef L α) (n : ℕ) : Type (max u v uα) where
  /-- The component subdefinitions `D_i`. -/
  modules : Fin n → FormalDef L α
  /-- The modules partition all rules of `D`. -/
  union_rules : (⋃ i : Fin n, (modules i).rules) = D.rules
  /-- Distinct modules define disjoint sets of predicates. -/
  disjoint_defs : ∀ i j : Fin n, i ≠ j → Disjoint (modules i).defPreds (modules j).defPreds

namespace DefPartition

variable {L : FirstOrder.Language.{u, v}} {α : Type uα} {D : FormalDef L α} {n : ℕ}

/-- Every rule of a module `D_i` belongs to `D`. -/
theorem module_rules_subset (part : DefPartition D n) (i : Fin n) :
    (part.modules i).rules ⊆ D.rules := by
  intro r hr
  rw [← part.union_rules]
  exact Set.mem_iUnion.mpr ⟨i, hr⟩

/-- Every predicate defined in `D_i` is defined in `D`. -/
theorem module_defPreds_subset (part : DefPartition D n) (i : Fin n) :
    (part.modules i).defPreds ⊆ D.defPreds := by
  intro p hp
  rw [FormalDef.mem_defPreds_iff] at hp ⊢
  obtain ⟨r, hr, hpred⟩ := hp
  exact ⟨r, part.module_rules_subset i hr, hpred⟩

/-- Every defined predicate of `D` is defined in a unique module `D_i` (`main.tex:326`). -/
theorem existsUnique_module_of_mem_defPreds (part : DefPartition D n)
    {p : Σ k, L.Relations k} (hp : p ∈ D.defPreds) :
    ∃! i : Fin n, p ∈ (part.modules i).defPreds := by
  rw [FormalDef.mem_defPreds_iff] at hp
  obtain ⟨r, hr, hpred⟩ := hp
  rw [← part.union_rules, Set.mem_iUnion] at hr
  obtain ⟨i, hri⟩ := hr
  refine ⟨i, (part.modules i).mem_defPreds_iff.mpr ⟨r, hri, hpred⟩, fun j hj ↦ ?_⟩
  by_contra hne
  exact (part.disjoint_defs j i hne).le_bot
    ⟨hj, (part.modules i).mem_defPreds_iff.mpr ⟨r, hri, hpred⟩⟩

/-- Direct module dependency relation (`main.tex:325`): `D_i` feeds into `D_j` (`i ≠ j`) if some
predicate defined in `D_i` occurs as a parameter predicate of `D_j`. -/
def ModDepEdge (part : DefPartition D n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ p, p ∈ (part.modules i).defPreds ∧ p ∈ (part.modules j).paramRels

/-- Characterization of direct module dependency `ModDepEdge`. -/
theorem modDepEdge_iff (part : DefPartition D n) (i j : Fin n) :
    part.ModDepEdge i j ↔
      i ≠ j ∧ ∃ p, p ∈ (part.modules i).defPreds ∧ p ∈ (part.modules j).paramRels :=
  Iff.rfl

/-- Module-level acyclicity (`main.tex:325`): the transitive closure of `ModDepEdge` has no
cycles. -/
def AcyclicModDep (part : DefPartition D n) : Prop :=
  ∀ i : Fin n, ¬ Relation.TransGen part.ModDepEdge i i

/-- Characterization of module-level acyclicity `AcyclicModDep`. -/
theorem acyclicModDep_iff (part : DefPartition D n) :
    part.AcyclicModDep ↔ ∀ i : Fin n, ¬ Relation.TransGen part.ModDepEdge i i :=
  Iff.rfl

/-- Cross-module predicate dependency acyclicity (`main.tex:326`): no cycle in the predicate
dependency graph of `D` passes through two predicates defined in different modules. -/
def AcyclicCrossModulePredDep (part : DefPartition D n) : Prop :=
  ∀ (p q : Σ k, L.Relations k),
    Relation.TransGen D.DepEdge p q → Relation.TransGen D.DepEdge q p →
    ∀ i j : Fin n, p ∈ (part.modules i).defPreds → q ∈ (part.modules j).defPreds → i = j

/-- Characterization of cross-module predicate dependency acyclicity. -/
theorem acyclicCrossModulePredDep_iff (part : DefPartition D n) :
    part.AcyclicCrossModulePredDep ↔
      ∀ (p q : Σ k, L.Relations k),
        Relation.TransGen D.DepEdge p q → Relation.TransGen D.DepEdge q p →
        ∀ i j : Fin n, p ∈ (part.modules i).defPreds → q ∈ (part.modules j).defPreds → i = j :=
  Iff.rfl

/-- Module-level acyclicity implies cross-module predicate dependency acyclicity. -/
theorem AcyclicModDep.to_acyclicCrossModulePredDep {part : DefPartition D n}
    (hacyc : part.AcyclicModDep) : part.AcyclicCrossModulePredDep := by
  have hhead_mem : ∀ {x y : Σ k, L.Relations k},
      Relation.TransGen D.DepEdge x y → y ∈ D.defPreds := by
    intro x y hxy
    cases hxy with
    | single hstep =>
      rw [FormalDef.depEdge_iff] at hstep
      obtain ⟨r, hr, hhead, _⟩ := hstep
      exact D.mem_defPreds_iff.mpr ⟨r, hr, hhead⟩
    | tail _ hstep =>
      rw [FormalDef.depEdge_iff] at hstep
      obtain ⟨r, hr, hhead, _⟩ := hstep
      exact D.mem_defPreds_iff.mpr ⟨r, hr, hhead⟩
  have hpath : ∀ {p q : Σ k, L.Relations k}, Relation.TransGen D.DepEdge p q →
      ∀ i j : Fin n, p ∈ (part.modules i).defPreds → q ∈ (part.modules j).defPreds →
        Relation.ReflTransGen part.ModDepEdge i j := by
    intro p q hpq
    induction hpq with
    | @single b hstep =>
      intro i j hi hj
      by_cases hij : i = j
      · subst hij
        exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨hij, p, hi, ?_⟩
        rw [FormalDef.depEdge_iff] at hstep
        obtain ⟨r, hr, hhead, hbody⟩ := hstep
        rw [← part.union_rules, Set.mem_iUnion] at hr
        obtain ⟨k, hrk⟩ := hr
        have hkj : k = j := by
          have hk : b ∈ (part.modules k).defPreds :=
            (part.modules k).mem_defPreds_iff.mpr ⟨r, hrk, hhead⟩
          exact (part.existsUnique_module_of_mem_defPreds
            (part.module_defPreds_subset j hj)).unique hk hj
        subst hkj
        rw [FormalDef.mem_paramRels_iff]
        refine ⟨⟨r, hrk, hbody⟩, fun hpj ↦ (part.disjoint_defs i k hij).le_bot ⟨hi, hpj⟩⟩
    | @tail b c hpb hbc ih =>
      intro i j hi hj
      have hb : b ∈ D.defPreds := hhead_mem hpb
      obtain ⟨k, hk, _⟩ := part.existsUnique_module_of_mem_defPreds hb
      have h1 := ih i k hi hk
      have h2 : Relation.ReflTransGen part.ModDepEdge k j := by
        by_cases hkj : k = j
        · subst hkj
          exact Relation.ReflTransGen.refl
        · refine Relation.ReflTransGen.single ⟨hkj, b, hk, ?_⟩
          rw [FormalDef.depEdge_iff] at hbc
          obtain ⟨r, hr, hhead, hbody⟩ := hbc
          rw [← part.union_rules, Set.mem_iUnion] at hr
          obtain ⟨m, hrm⟩ := hr
          have hmj : m = j := by
            have hm : c ∈ (part.modules m).defPreds :=
              (part.modules m).mem_defPreds_iff.mpr ⟨r, hrm, hhead⟩
            exact (part.existsUnique_module_of_mem_defPreds
              (part.module_defPreds_subset j hj)).unique hm hj
          subst hmj
          rw [FormalDef.mem_paramRels_iff]
          exact ⟨⟨r, hrm, hbody⟩, fun hbm ↦ (part.disjoint_defs k m hkj).le_bot ⟨hk, hbm⟩⟩
      exact h1.trans h2
  intro p q hpq hqp i j hi hj
  by_contra hij
  have h1 := hpath hpq i j hi hj
  have h2 := hpath hqp j i hj hi
  have h1' : Relation.TransGen part.ModDepEdge i j := by
    cases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with
    | inl h => exact (hij h.symm).elim
    | inr h => exact h
  have h2' : Relation.TransGen part.ModDepEdge j i := by
    cases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with
    | inl h => exact (hij h).elim
    | inr h => exact h
  exact hacyc i (h1'.trans h2')

/-- Forward direction `(2) → (3)` of modularization (holds unconditionally for any partition
with disjoint defined predicates, without requiring acyclicity or finiteness): if `S ⊨_D D`,
then `S ⊨_D D_i` for every module `D_i`. -/
theorem satisfiesDef_modules_of_satisfiesDef (part : DefPartition D n) {M : Type w}
    {S : L.Structure M} (hsat : D.SatisfiesDef S) (i : Fin n) :
    (part.modules i).SatisfiesDef S := by
  rw [FormalDef.satisfiesDef_iff]
  refine ⟨?_, fun N hparam_i hfo_i k p hp xs hxs ↦ ?_⟩
  · rw [FormalDef.satisfiesFO_iff]
    intro r hr
    exact (FormalDef.satisfiesFO_iff.mp hsat.satisfiesFO) r (part.module_rules_subset i hr)
  · let K : L.Structure M := {
      funMap := S.funMap
      RelMap := fun {m} r ys ↦ by
        classical
        exact if ⟨m, r⟩ ∈ (part.modules i).defPreds then S.RelMap r ys ∧ N.RelMap r ys
          else S.RelMap r ys
    }
    have hK_le_S : ∀ {m} (r : L.Relations m) (ys : Fin m → M), K.RelMap r ys → S.RelMap r ys := by
      intro m r ys h
      classical
      change (if ⟨m, r⟩ ∈ (part.modules i).defPreds then S.RelMap r ys ∧ N.RelMap r ys
        else S.RelMap r ys) at h
      split_ifs at h
      · exact h.1
      · exact h
    have hK_param : D.paramVocab.AgreesOn S K := by
      rw [SubVocab.agreesOn_iff]
      refine ⟨fun _ _ _ ↦ rfl, fun {m} r hr ys ↦ ?_⟩
      rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
      have hnoti : ⟨m, r⟩ ∉ (part.modules i).defPreds := fun hi ↦
        hr.2 (part.module_defPreds_subset i hi)
      classical
      change S.RelMap r ys ↔
        (if ⟨m, r⟩ ∈ (part.modules i).defPreds then S.RelMap r ys ∧ N.RelMap r ys
          else S.RelMap r ys)
      simp only [hnoti, ite_false]
    have hK_fo : D.SatisfiesFO K := by
      rw [FormalDef.satisfiesFO_iff]
      intro r hr
      rw [← part.union_rules, Set.mem_iUnion] at hr
      obtain ⟨j, hrj⟩ := hr
      rw [DefRule.holds_iff]
      intro v hbodyK
      have hbodyS : ∀ b ∈ r.body, b.Holds S v := fun b hb ↦
        BodyAtom.Holds.mono_rel (S₁ := K) (S₂ := S) (fun _ _ _ ↦ rfl)
          (fun q _ ys hq ↦ hK_le_S q ys hq) (hbodyK b hb)
      have hheadS : r.head.Holds S v :=
        (DefRule.holds_iff r S).mp ((FormalDef.satisfiesFO_iff.mp hsat.satisfiesFO) r
          (part.module_rules_subset j hrj)) v hbodyS
      have hargs : (fun t ↦ @Term.realize L M K α v (r.head.args t)) =
          (fun t ↦ @Term.realize L M S α v (r.head.args t)) :=
        funext fun t ↦ term_realize_eq_of_agrees (r.head.args t) v (fun _ _ _ ↦ rfl)
      rw [RelAtom.holds_iff, hargs]
      rw [RelAtom.holds_iff] at hheadS
      classical
      change if r.head.pred ∈ (part.modules i).defPreds then
          S.RelMap r.head.rel _ ∧ N.RelMap r.head.rel _
        else S.RelMap r.head.rel _
      by_cases hji : j = i
      · subst hji
        have hdefi : r.head.pred ∈ (part.modules j).defPreds :=
          (part.modules j).mem_defPreds_iff.mpr ⟨r, hrj, rfl⟩
        simp only [hdefi, ite_true]
        refine ⟨hheadS, ?_⟩
        have hbodyN : ∀ b ∈ r.body, b.Holds N v := by
          intro b hb
          refine BodyAtom.Holds.mono_rel (S₁ := K) (S₂ := N)
            (fun f hfm ys ↦ hparam_i.funMap (by
              rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
              exact ⟨r, hrj, r.mem_funSyms_iff.mpr (Or.inr ⟨b, hb, hfm⟩)⟩) ys)
            (fun {m} q hqm ys hq ↦ ?_) (hbodyK b hb)
          change (if ⟨m, q⟩ ∈ (part.modules j).defPreds then S.RelMap q ys ∧ N.RelMap q ys
            else S.RelMap q ys) at hq
          by_cases hqj : ⟨m, q⟩ ∈ (part.modules j).defPreds
          · simp only [hqj, ite_true] at hq
            exact hq.2
          · simp only [hqj, ite_false] at hq
            have hqparam : (part.modules j).paramVocab.relMem q := by
              rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff]
              exact ⟨⟨r, hrj, r.mem_bodyPreds_iff.mpr ⟨b, hb, hqm⟩⟩, hqj⟩
            exact (hparam_i.relMap hqparam ys).mp hq
        have hheadN : r.head.Holds N v :=
          (DefRule.holds_iff r N).mp ((FormalDef.satisfiesFO_iff.mp hfo_i) r hrj) v hbodyN
        rw [RelAtom.holds_iff] at hheadN
        have hargsN : (fun t ↦ @Term.realize L M N α v (r.head.args t)) =
            (fun t ↦ @Term.realize L M S α v (r.head.args t)) := by
          funext t
          exact term_realize_eq_of_agrees (r.head.args t) v (fun f hfm ys ↦
            (hparam_i.funMap (by
              rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
              exact ⟨r, hrj, r.mem_funSyms_iff.mpr
                (Or.inl (r.head.mem_funSyms_iff.mpr ⟨t, hfm⟩))⟩) ys).symm)
        rw [hargsN] at hheadN
        exact hheadN
      · have hnoti : r.head.pred ∉ (part.modules i).defPreds := fun hi ↦
          (part.disjoint_defs j i hji).le_bot
            ⟨(part.modules j).mem_defPreds_iff.mpr ⟨r, hrj, rfl⟩, hi⟩
        simp only [hnoti, ite_false]
        exact hheadS
    have hK_p : K.RelMap p xs :=
      hsat.minimal hK_param hK_fo (part.module_defPreds_subset i hp) hxs
    classical
    change (if ⟨k, p⟩ ∈ (part.modules i).defPreds then S.RelMap p xs ∧ N.RelMap p xs
      else S.RelMap p xs) at hK_p
    simp only [hp, ite_true] at hK_p
    exact hK_p.2

/-- Reverse direction `(3) → (2)` of modularization under module-level acyclicity `AcyclicModDep`
(holds for arbitrary, possibly infinite, formal definitions `D`). -/
theorem satisfiesDef_of_satisfiesDef_modules_of_acyclicModDep (part : DefPartition D n)
    (hacyc : part.AcyclicModDep) {M : Type w} {S : L.Structure M}
    (hmods : ∀ i : Fin n, (part.modules i).SatisfiesDef S) : D.SatisfiesDef S := by
  have hfoD : D.SatisfiesFO S := by
    rw [FormalDef.satisfiesFO_iff]
    intro r hr
    rw [← part.union_rules, Set.mem_iUnion] at hr
    obtain ⟨i, hri⟩ := hr
    exact (FormalDef.satisfiesFO_iff.mp (hmods i).satisfiesFO) r hri
  let S_star : L.Structure M := D.leastExpansion S
  have hstar_sat : D.SatisfiesDef S_star := D.satisfiesDef_leastExpansion S
  have hstar_le_S : ∀ {k} (p : L.Relations k), ⟨k, p⟩ ∈ D.defPreds →
      ∀ xs : Fin k → M, S_star.RelMap p xs → S.RelMap p xs := by
    intro k p hp xs hxs
    have hparam : D.paramVocab.AgreesOn S_star S := (D.leastExpansion_agreesOn_param S).symm
    exact hstar_sat.minimal hparam hfoD hp hxs
  have hwf : WellFounded (Relation.TransGen part.ModDepEdge) := by
    let instTrans : IsTrans (Fin n) (Relation.TransGen part.ModDepEdge) := ⟨fun _ _ _ h1 h2 ↦
      h1.trans h2⟩
    let instIrrefl : Std.Irrefl (Relation.TransGen part.ModDepEdge) := ⟨hacyc⟩
    exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen part.ModDepEdge)
  have hall : ∀ i : Fin n, ∀ {k} (p : L.Relations k), ⟨k, p⟩ ∈ (part.modules i).defPreds →
      ∀ xs : Fin k → M, S.RelMap p xs → S_star.RelMap p xs := by
    intro i
    induction i using hwf.induction with
    | h i ih =>
      let N : L.Structure M := {
        funMap := S.funMap
        RelMap := fun {m} r ys ↦ by
          classical
          exact if ⟨m, r⟩ ∈ (part.modules i).defPreds then S_star.RelMap r ys else S.RelMap r ys
      }
      have hN_param : (part.modules i).paramVocab.AgreesOn S N := by
        rw [SubVocab.agreesOn_iff]
        refine ⟨fun _ _ _ ↦ rfl, fun {m} r hr ys ↦ ?_⟩
        rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
        classical
        change S.RelMap r ys ↔
          (if ⟨m, r⟩ ∈ (part.modules i).defPreds then S_star.RelMap r ys else S.RelMap r ys)
        simp only [hr.2, ite_false]
      have hN_fo : (part.modules i).SatisfiesFO N := by
        rw [FormalDef.satisfiesFO_iff]
        intro r hr
        rw [DefRule.holds_iff]
        intro v hbodyN
        have hbodyStar : ∀ b ∈ r.body, b.Holds S_star v := by
          intro b hb
          refine BodyAtom.Holds.mono_rel (S₁ := N) (S₂ := S_star)
            (fun f _ ys ↦ (D.leastExpansion_funMap S f ys).symm)
            (fun {m} q hqm ys hq ↦ ?_) (hbodyN b hb)
          classical
          change (if ⟨m, q⟩ ∈ (part.modules i).defPreds then S_star.RelMap q ys
            else S.RelMap q ys) at hq
          by_cases hqi : ⟨m, q⟩ ∈ (part.modules i).defPreds
          · simp only [hqi, ite_true] at hq
            exact hq
          · simp only [hqi, ite_false] at hq
            by_cases hqD : ⟨m, q⟩ ∈ D.defPreds
            · obtain ⟨j, hqj, _⟩ := part.existsUnique_module_of_mem_defPreds hqD
              have hji : j ≠ i := fun heq ↦ hqi (heq ▸ hqj)
              have hedge : part.ModDepEdge j i := by
                refine ⟨hji, ⟨m, q⟩, hqj, ?_⟩
                rw [FormalDef.mem_paramRels_iff]
                exact ⟨⟨r, hr, r.mem_bodyPreds_iff.mpr ⟨b, hb, hqm⟩⟩, hqi⟩
              exact ih j (Relation.TransGen.single hedge) q hqj ys hq
            · exact (D.leastExpansion_relMap_of_not_mem S hqD ys).mpr hq
        have hheadStar : r.head.Holds S_star v :=
          (DefRule.holds_iff r S_star).mp ((FormalDef.satisfiesFO_iff.mp hstar_sat.satisfiesFO) r
            (part.module_rules_subset i hr)) v hbodyStar
        have hargs : (fun t ↦ @Term.realize L M N α v (r.head.args t)) =
            (fun t ↦ @Term.realize L M S_star α v (r.head.args t)) :=
          funext fun t ↦ term_realize_eq_of_agrees (r.head.args t) v
            (fun f _ ys ↦ (D.leastExpansion_funMap S f ys).symm)
        rw [RelAtom.holds_iff, hargs]
        rw [RelAtom.holds_iff] at hheadStar
        classical
        change if r.head.pred ∈ (part.modules i).defPreds then S_star.RelMap r.head.rel _
          else S.RelMap r.head.rel _
        have hhead_i : r.head.pred ∈ (part.modules i).defPreds :=
          (part.modules i).mem_defPreds_iff.mpr ⟨r, hr, rfl⟩
        simp only [hhead_i, ite_true]
        exact hheadStar
      intro k p hp xs hxs
      have hNp : N.RelMap p xs := (hmods i).minimal hN_param hN_fo hp hxs
      classical
      change (if ⟨k, p⟩ ∈ (part.modules i).defPreds then S_star.RelMap p xs
        else S.RelMap p xs) at hNp
      simp only [hp, ite_true] at hNp
      exact hNp
  have hag : D.vocab.AgreesOn S S_star := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f _ ys ↦ (D.leastExpansion_funMap S f ys).symm, fun {k} p _ xs ↦ ?_⟩
    by_cases hpD : ⟨k, p⟩ ∈ D.defPreds
    · obtain ⟨i, hpi, _⟩ := part.existsUnique_module_of_mem_defPreds hpD
      exact ⟨hall i p hpi xs, hstar_le_S p hpD xs⟩
    · exact (D.leastExpansion_relMap_of_not_mem S hpD xs).symm
  exact (D.satisfiesDef_iff_of_agrees hag).mpr hstar_sat

/-- Full equivalence of definition modularization under module-level acyclicity `AcyclicModDep`. -/
theorem satisfiesDef_iff_forall_modules_of_acyclicModDep (part : DefPartition D n)
    (hacyc : part.AcyclicModDep) {M : Type w} (S : L.Structure M) :
    D.SatisfiesDef S ↔ ∀ i : Fin n, (part.modules i).SatisfiesDef S :=
  ⟨part.satisfiesDef_modules_of_satisfiesDef,
   part.satisfiesDef_of_satisfiesDef_modules_of_acyclicModDep hacyc⟩

/-- Reverse direction `(3) → (2)` of modularization under the weaker cross-module predicate
acyclicity `AcyclicCrossModulePredDep`, assuming `Def(D)` is finite (covering all finite
logic programs even when the coarse module graph has spurious cycles between independent
predicates). -/
theorem satisfiesDef_of_satisfiesDef_modules_of_finite_defPreds (part : DefPartition D n)
    (hfin : D.defPreds.Finite) (hacyc : part.AcyclicCrossModulePredDep)
    {M : Type w} {S : L.Structure M}
    (hmods : ∀ i : Fin n, (part.modules i).SatisfiesDef S) : D.SatisfiesDef S := by
  have hfoD : D.SatisfiesFO S := by
    rw [FormalDef.satisfiesFO_iff]
    intro r hr
    rw [← part.union_rules, Set.mem_iUnion] at hr
    obtain ⟨i, hri⟩ := hr
    exact (FormalDef.satisfiesFO_iff.mp (hmods i).satisfiesFO) r hri
  let S_star : L.Structure M := D.leastExpansion S
  have hstar_sat : D.SatisfiesDef S_star := D.satisfiesDef_leastExpansion S
  have hstar_le_S : ∀ {k} (p : L.Relations k), ⟨k, p⟩ ∈ D.defPreds →
      ∀ xs : Fin k → M, S_star.RelMap p xs → S.RelMap p xs := by
    intro k p hp xs hxs
    have hparam : D.paramVocab.AgreesOn S_star S := (D.leastExpansion_agreesOn_param S).symm
    exact hstar_sat.minimal hparam hfoD hp hxs
  let strictDep : D.defPreds → D.defPreds → Prop := fun p q ↦
    Relation.TransGen D.DepEdge p.1 q.1 ∧ ¬ Relation.TransGen D.DepEdge q.1 p.1
  have hwf : WellFounded strictDep := by
    have : Finite D.defPreds := hfin.to_subtype
    let instTrans : IsTrans D.defPreds strictDep :=
      ⟨fun a b c ⟨hab, hba⟩ ⟨hbc, hcb⟩ ↦
        ⟨hab.trans hbc, fun hca ↦ hba (hbc.trans hca)⟩⟩
    let instIrrefl : Std.Irrefl strictDep := ⟨fun _ ⟨h, hn⟩ ↦ hn h⟩
    exact Finite.wellFounded_of_trans_of_irrefl strictDep
  have hall : ∀ (p : D.defPreds) (xs : Fin p.1.1 → M),
      S.RelMap p.1.2 xs → S_star.RelMap p.1.2 xs := by
    intro p₀
    induction p₀ using hwf.induction with
    | h p₀ ih =>
      obtain ⟨i, hpi, _⟩ := part.existsUnique_module_of_mem_defPreds p₀.2
      let scc : Set (Σ k, L.Relations k) :=
        { q | q = p₀.1 ∨ (Relation.TransGen D.DepEdge q p₀.1 ∧
            Relation.TransGen D.DepEdge p₀.1 q) }
      have hscc_sub : scc ⊆ (part.modules i).defPreds := by
        intro q hq
        rcases hq with rfl | ⟨hqp, hpq⟩
        · exact hpi
        · have hqD : q ∈ D.defPreds := by
            cases hpq with
            | single hstep =>
              rw [FormalDef.depEdge_iff] at hstep
              obtain ⟨r, hr, hhead, _⟩ := hstep
              exact D.mem_defPreds_iff.mpr ⟨r, hr, hhead⟩
            | tail _ hstep =>
              rw [FormalDef.depEdge_iff] at hstep
              obtain ⟨r, hr, hhead, _⟩ := hstep
              exact D.mem_defPreds_iff.mpr ⟨r, hr, hhead⟩
          obtain ⟨j, hqj, _⟩ := part.existsUnique_module_of_mem_defPreds hqD
          have hji : j = i := hacyc q p₀.1 hqp hpq j i hqj hpi
          exact hji ▸ hqj
      let N : L.Structure M := {
        funMap := S.funMap
        RelMap := fun {m} r ys ↦ by
          classical
          exact if ⟨m, r⟩ ∈ scc then S_star.RelMap r ys else S.RelMap r ys
      }
      have hN_param : (part.modules i).paramVocab.AgreesOn S N := by
        rw [SubVocab.agreesOn_iff]
        refine ⟨fun _ _ _ ↦ rfl, fun {m} r hr ys ↦ ?_⟩
        rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
        have hnot : ⟨m, r⟩ ∉ scc := fun hs ↦ hr.2 (hscc_sub hs)
        classical
        change S.RelMap r ys ↔
          (if ⟨m, r⟩ ∈ scc then S_star.RelMap r ys else S.RelMap r ys)
        simp only [hnot, ite_false]
      have hN_fo : (part.modules i).SatisfiesFO N := by
        rw [FormalDef.satisfiesFO_iff]
        intro r hr
        rw [DefRule.holds_iff]
        intro v hbodyN
        have hargs : (fun t ↦ @Term.realize L M N α v (r.head.args t)) =
            (fun t ↦ @Term.realize L M S α v (r.head.args t)) :=
          funext fun t ↦ term_realize_eq_of_agrees (r.head.args t) v (fun _ _ _ ↦ rfl)
        rw [RelAtom.holds_iff, hargs]
        classical
        change if r.head.pred ∈ scc then S_star.RelMap r.head.rel _ else S.RelMap r.head.rel _
        by_cases hhead_scc : r.head.pred ∈ scc
        · simp only [hhead_scc, ite_true]
          have hbodyStar : ∀ b ∈ r.body, b.Holds S_star v := by
            intro b hb
            refine BodyAtom.Holds.mono_rel (S₁ := N) (S₂ := S_star)
              (fun f _ ys ↦ (D.leastExpansion_funMap S f ys).symm)
              (fun {m} q hqm ys hq ↦ ?_) (hbodyN b hb)
            change (if ⟨m, q⟩ ∈ scc then S_star.RelMap q ys else S.RelMap q ys) at hq
            by_cases hqs : ⟨m, q⟩ ∈ scc
            · simp only [hqs, ite_true] at hq
              exact hq
            · simp only [hqs, ite_false] at hq
              by_cases hqD : ⟨m, q⟩ ∈ D.defPreds
              · have hedge : D.DepEdge ⟨m, q⟩ r.head.pred :=
                  D.depEdge_iff.mpr ⟨r, part.module_rules_subset i hr, rfl,
                    r.mem_bodyPreds_iff.mpr ⟨b, hb, hqm⟩⟩
                have hqp₀ : Relation.TransGen D.DepEdge ⟨m, q⟩ p₀.1 := by
                  rcases hhead_scc with heq | ⟨h1, _⟩
                  · rw [heq] at hedge
                    exact Relation.TransGen.single hedge
                  · exact (Relation.TransGen.single hedge).trans h1
                have hp₀q : ¬ Relation.TransGen D.DepEdge p₀.1 ⟨m, q⟩ := fun hback ↦
                  hqs (Or.inr ⟨hqp₀, hback⟩)
                exact ih ⟨⟨m, q⟩, hqD⟩ ⟨hqp₀, hp₀q⟩ ys hq
              · exact (D.leastExpansion_relMap_of_not_mem S hqD ys).mpr hq
          have hheadStar : r.head.Holds S_star v :=
            (DefRule.holds_iff r S_star).mp ((FormalDef.satisfiesFO_iff.mp hstar_sat.satisfiesFO) r
              (part.module_rules_subset i hr)) v hbodyStar
          rw [RelAtom.holds_iff] at hheadStar
          have hargsStar : (fun t ↦ @Term.realize L M S_star α v (r.head.args t)) =
              (fun t ↦ @Term.realize L M S α v (r.head.args t)) :=
            funext fun t ↦ term_realize_eq_of_agrees (r.head.args t) v
              (fun f _ ys ↦ D.leastExpansion_funMap S f ys)
          rw [hargsStar] at hheadStar
          exact hheadStar
        · simp only [hhead_scc, ite_false]
          have hbodyS : ∀ b ∈ r.body, b.Holds S v := by
            intro b hb
            refine BodyAtom.Holds.mono_rel (S₁ := N) (S₂ := S) (fun _ _ _ ↦ rfl)
              (fun {m} q _ ys hq ↦ ?_) (hbodyN b hb)
            change (if ⟨m, q⟩ ∈ scc then S_star.RelMap q ys else S.RelMap q ys) at hq
            by_cases hqs : ⟨m, q⟩ ∈ scc
            · simp only [hqs, ite_true] at hq
              exact hstar_le_S q (part.module_defPreds_subset i (hscc_sub hqs)) ys hq
            · simp only [hqs, ite_false] at hq
              exact hq
          have hheadS : r.head.Holds S v :=
            (DefRule.holds_iff r S).mp ((FormalDef.satisfiesFO_iff.mp (hmods i).satisfiesFO) r
              hr) v hbodyS
          rw [RelAtom.holds_iff] at hheadS
          exact hheadS
      intro xs hxs
      have hNp : N.RelMap p₀.1.2 xs := (hmods i).minimal hN_param hN_fo hpi hxs
      classical
      change (if p₀.1 ∈ scc then S_star.RelMap p₀.1.2 xs else S.RelMap p₀.1.2 xs) at hNp
      have hp₀_scc : p₀.1 ∈ scc := Or.inl rfl
      simp only [hp₀_scc, ite_true] at hNp
      exact hNp
  have hag : D.vocab.AgreesOn S S_star := by
    rw [SubVocab.agreesOn_iff]
    refine ⟨fun f _ ys ↦ (D.leastExpansion_funMap S f ys).symm, fun {k} p _ xs ↦ ?_⟩
    by_cases hpD : ⟨k, p⟩ ∈ D.defPreds
    · exact ⟨hall ⟨⟨k, p⟩, hpD⟩ xs, hstar_le_S p hpD xs⟩
    · exact (D.leastExpansion_relMap_of_not_mem S hpD xs).symm
  exact (D.satisfiesDef_iff_of_agrees hag).mpr hstar_sat

/-- Full equivalence of definition modularization under `AcyclicCrossModulePredDep` when
`D.defPreds` is finite. -/
theorem satisfiesDef_iff_forall_modules_of_finite_defPreds (part : DefPartition D n)
    (hfin : D.defPreds.Finite) (hacyc : part.AcyclicCrossModulePredDep)
    {M : Type w} (S : L.Structure M) :
    D.SatisfiesDef S ↔ ∀ i : Fin n, (part.modules i).SatisfiesDef S :=
  ⟨part.satisfiesDef_modules_of_satisfiesDef,
   part.satisfiesDef_of_satisfiesDef_modules_of_finite_defPreds hfin hacyc⟩

end DefPartition

namespace LogicProgram

variable {L : FirstOrder.Language.{u, v}} {α : Type uα}

/-- **Theorem 4.1 (`main.tex:328–336`)**: Let `P = {H(CF), D}` be a logic program partitioned into
subdefinitions `D_0, …, D_{n-1}` with disjoint defined predicates and acyclic module dependency
relation (`AcyclicModDep`). For every first-order structure `(M, S)` with non-empty universe `M`
interpreting all symbols of `P` and `CF`, the following three statements are equivalent:
1. `M ≅_Σ LHM^{CF}(P)`;
2. `M` satisfies `D` and `H(CF)`;
3. `M` satisfies `D_0, …, D_{n-1}` and `H(CF)`. -/
theorem program_modularization_tfae (P : LogicProgram L α) {n : ℕ}
    (part : DefPartition P.definition n) (hacyc : part.AcyclicModDep)
    {M : Type w} [Nonempty M] (S : L.Structure M) :
    List.TFAE [
      P.IsoToLHM S,
      P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S,
      (∀ i : Fin n, (part.modules i).SatisfiesDef S) ∧ P.cf.SatisfiesHerbrandAxiom S
    ] := by
  have h12 : P.IsoToLHM S ↔ (P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S) :=
    (P.satisfies_program_iff_iso_lhm S).symm
  have h23 : (P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S) ↔
      ((∀ i : Fin n, (part.modules i).SatisfiesDef S) ∧ P.cf.SatisfiesHerbrandAxiom S) :=
    and_congr_left' (part.satisfiesDef_iff_forall_modules_of_acyclicModDep hacyc S)
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨h12, h23, List.tfae_singleton _⟩

/-- **Theorem 4.1 (finite-predicate cross-module acyclicity form, `main.tex:326–336`)**:
Same three-way equivalence under the weaker predicate-level cross-module acyclicity condition
`AcyclicCrossModulePredDep` whenever `Def(D)` is finite. -/
theorem program_modularization_tfae_of_finite_defPreds (P : LogicProgram L α) {n : ℕ}
    (part : DefPartition P.definition n) (hfin : P.definition.defPreds.Finite)
    (hacyc : part.AcyclicCrossModulePredDep) {M : Type w} [Nonempty M] (S : L.Structure M) :
    List.TFAE [
      P.IsoToLHM S,
      P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S,
      (∀ i : Fin n, (part.modules i).SatisfiesDef S) ∧ P.cf.SatisfiesHerbrandAxiom S
    ] := by
  have h12 : P.IsoToLHM S ↔ (P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S) :=
    (P.satisfies_program_iff_iso_lhm S).symm
  have h23 : (P.definition.SatisfiesDef S ∧ P.cf.SatisfiesHerbrandAxiom S) ↔
      ((∀ i : Fin n, (part.modules i).SatisfiesDef S) ∧ P.cf.SatisfiesHerbrandAxiom S) :=
    and_congr_left' (part.satisfiesDef_iff_forall_modules_of_finite_defPreds hfin hacyc S)
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨h12, h23, List.tfae_singleton _⟩

end LogicProgram

end Papers.arxiv_2304_13430
