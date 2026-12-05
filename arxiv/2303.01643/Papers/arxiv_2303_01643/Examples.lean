module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Merlin Bumpus, Sophie Libkind,
   Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka, "Additive Invariants of Open Petri Nets",
   arXiv:2303.01643, https://arxiv.org/abs/2303.01643, DOI:
   https://doi.org/10.46298/compositionality-7-4. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01643.Decomposition

/-!
# Concrete Examples, Figures, and Errata Witnesses

This module formalizes the concrete Petri nets, atomic examples, boundary and body net examples,
open Petri net and mope net decompositions, arc-count evaluations, and errata witnesses from the
paper, using only standard Lean axioms.

## Main declarations

* `electrolysisNet`: the water electrolysis Petri net `2 H₂O → 2 H₂ + O₂` with its input/output
  arc counts, species roles, atomicity, and body type `{(2, 0), (0, 2), (0, 1)}`.
* `atomicCatalystNet`, `atomicTwoOutsNet`, `nonAtomicExampleNet`: the atomic and non-atomic
  single-transition Petri net examples, together with non-isomorphism proofs against `P_{m,n}`
  and the verification of `PetriNet.pMN 2 2`.
* `boundaryEpsilon_three_isTransitionless`, `bodyNetMN_one_one_countArcs`: concrete checks for
  the boundary net `ε₃` and the body net `P_{1,1}`.
* `examplePetriNet`, `exampleMopeRep`, `exampleMope`: the three-transition mope net example,
  its explicit decomposition `q ≫ g₁ ≫ g₂ ≫ g₃ ≫ q'`, and permutation invariance of the middle
  single-transition factors.
* `exampleOpenRep`, `exampleOpen`, `exampleOpen_alpha_not_p12`: the three-transition non-monic
  open Petri net example, exact `OPetri.countArcs` values, and the errata witness showing that
  transition `α` has `(2, 1)` arcs rather than `(1, 2)` arcs.

## Source correspondence

* `arXiv:2303.01643` (version compiled February 9, 2024):
  - `01-intro.tex:6-34` and `electrolysis.tex` (electrolysis Petri net `2 H₂O → 2 H₂ + O₂`):
    `electrolysisNet`, `electrolysisNet_inputArcs`, `electrolysisNet_outputArcs`,
    `electrolysisNet_isAtomic`, `electrolysisNet_bodyType`.
  - `02-opetri.tex:169-214`, Figure `fig:atomic-examples` (a)–(d) (`atomic-catalyst.tex`,
    `atomic-2outs.tex`, `atomic-Pmn.tex`, `atomic-nonexample.tex`): `atomicCatalystNet`,
    `atomicTwoOutsNet`, `pMN_two_two_isAtomic`, `nonAtomicExampleNet`.
  - `02-opetri.tex`, Figure `fig:boundary_net` (`boundary-net.tex`) and Figure `fig:body_net`
    (`body-net.tex`): `boundaryEpsilon_three_isTransitionless`, `bodyNetMN_one_one_countArcs`.
  - `03-decomposition.tex:118-138`, Figure `fig:example-mope` (`example-mope.tex`), Lemma 3.2,
    and Remark 3.3: `examplePetriNet`, `exampleMopeRep`, `exampleMope`, `exampleMope_decomp`,
    `exampleMope_decomp_perm`, `exampleMope_factors_perm_312`.
  - `03-decomposition.tex:265-275`, `04-invariants.tex:125-128`, Figure `fig:example-petri`
    (`example-net.tex`), and Figure `fig:example-decomposition` (`decomp-net1.eps`):
    `exampleOpenRep`, `exampleOpen`, `exampleOpenRep_not_isMonic`, `exampleOpen_countArcs_2_1`,
    `exampleOpen_countArcs_1_1`, `exampleOpen_countArcs_1_2`, `exampleOpen_countArcs_other`,
    `exampleOpen_alpha_not_p12`.

## Formalization Notes

* `03-decomposition.tex:271` states that both `α` and `γ` in Figure `fig:example-petri` have one
  input arc and two output arcs (so both would give `P_{1,2}` factors). In `example-net.tex` and
  `decomp-net1.eps` (as well as `04-invariants.tex:127`), transition `α` has two input arcs
  (`A → α`, `B → α`) and one output arc (`α → C`), giving `P_{2,1}`, while `γ` has one input arc
  (`D → γ`) and two output arcs (`γ → C`, `γ → D`), giving `P_{1,2}`. This is formally witnessed
  by `exampleOpen_alpha_not_p12`.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib.FintypeCat
  PaperLib.CategoryTheory

attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm
attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
/-! ### Private Finite-Index Helpers -/

section Helpers

private lemma homMk_finObj_injective_iff {m n : ℕ} (f : Fin m → Fin n) :
    Function.Injective (homMk ((finObjEquiv.{0} n).symm ∘ f ∘ finObjEquiv.{0} m) :
      finObj.{0} m ⟶ finObj.{0} n) ↔ Function.Injective f := by
  constructor
  · intro hf i j hij
    have hEq : (homMk ((finObjEquiv.{0} n).symm ∘ f ∘ finObjEquiv.{0} m) :
        finObj.{0} m ⟶ finObj.{0} n) ((finObjEquiv.{0} m).symm i) =
        (homMk ((finObjEquiv.{0} n).symm ∘ f ∘ finObjEquiv.{0} m) :
          finObj.{0} m ⟶ finObj.{0} n) ((finObjEquiv.{0} m).symm j) := by
      change (finObjEquiv.{0} n).symm (f (finObjEquiv.{0} m ((finObjEquiv.{0} m).symm i))) =
        (finObjEquiv.{0} n).symm (f (finObjEquiv.{0} m ((finObjEquiv.{0} m).symm j)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hij]
    exact (finObjEquiv.{0} m).symm.injective (hf hEq)
  · intro hf x y hxy
    have h' : f (finObjEquiv.{0} m x) = f (finObjEquiv.{0} m y) :=
      (finObjEquiv.{0} n).symm.injective hxy
    exact (finObjEquiv.{0} m).injective (hf h')

private lemma finObj_card_subtype {n : ℕ} (p : finObj.{0} n → Prop)
    [DecidablePred fun i : Fin n ↦ p ((finObjEquiv.{0} n).symm i)] :
    Nat.card { x : finObj.{0} n // p x } =
      (Finset.univ.filter fun i : Fin n ↦ p ((finObjEquiv.{0} n).symm i)).card := by
  let _ : Fintype (finObj.{0} n) := Fintype.ofEquiv (Fin n) (finObjEquiv.{0} n).symm
  have e : { x : finObj.{0} n // p x } ≃ { i : Fin n // p ((finObjEquiv.{0} n).symm i) } :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨finObjEquiv.{0} n x, by rwa [Equiv.symm_apply_apply]⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨(finObjEquiv.{0} n).symm i, hi⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma filterMap_finObj_eq_map_list {n : ℕ} {α : Type*} [Fintype (finObj.{0} n)]
    (elem : Fin n → α) :
    (Finset.univ (α := finObj.{0} n)).val.filterMap
        (fun σ ↦ some (elem (finObjEquiv.{0} n σ))) =
      ((List.finRange n).map elem : Multiset α) := by
  have hMap : (Finset.univ (α := finObj.{0} n)).val.filterMap
      (fun σ ↦ some (elem (finObjEquiv.{0} n σ))) =
      (Finset.univ (α := finObj.{0} n)).val.map (elem ∘ finObjEquiv.{0} n) := by
    change Multiset.filterMap (some ∘ (elem ∘ finObjEquiv.{0} n)) _ = _
    rw [Multiset.filterMap_eq_map]
  have hUniv : (Finset.univ : Finset (finObj.{0} n)) =
      Finset.univ.map (finObjEquiv.{0} n).symm.toEmbedding := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
    exact ⟨finObjEquiv.{0} n σ, Equiv.symm_apply_apply _ _⟩
  rw [hMap, hUniv, Finset.map_val, Multiset.map_map]
  have hComp : ((elem ∘ finObjEquiv.{0} n) ∘ (finObjEquiv.{0} n).symm.toEmbedding) = elem := by
    funext i; exact congrArg elem ((finObjEquiv.{0} n).apply_symm_apply i)
  rw [hComp, Finset.val_univ_fin, Multiset.map_coe]

end Helpers

/-! ### Section 1: Electrolysis Example -/

section Electrolysis

/-- The water electrolysis Petri net `ε : 2 H₂O → 2 H₂ + O₂` over species
`{0 = H₂O, 1 = H₂, 2 = O₂}` with a single transition. -/
@[expose] noncomputable def electrolysisNet : PetriNet (finObj.{0} 3) where
  transitions := finObj.{0} 1
  src _ := PetriNet.ofFinFun fun i : Fin 3 ↦ match i.1 with | 0 => 2 | _ => 0
  tgt _ := PetriNet.ofFinFun fun i : Fin 3 ↦ match i.1 with | 1 => 2 | 2 => 1 | _ => 0

/-- Unfolding equation for `electrolysisNet`. -/
theorem electrolysisNet_def :
    electrolysisNet =
      ⟨finObj.{0} 1,
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 3 ↦ match i.1 with | 0 => 2 | _ => 0),
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 3 ↦ match i.1 with | 1 => 2 | 2 => 1 | _ => 0)⟩ :=
  (rfl)

@[simp, grind =] theorem electrolysisNet_transitions :
    electrolysisNet.transitions = finObj.{0} 1 := (rfl)

/-- Source multiplicity values of the electrolysis transition on `H₂O`, `H₂`, and `O₂`. -/
theorem electrolysisNet_src_values (τ : electrolysisNet.transitions) :
    electrolysisNet.src τ ((finObjEquiv.{0} 3).symm 0) = 2 ∧
      electrolysisNet.src τ ((finObjEquiv.{0} 3).symm 1) = 0 ∧
      electrolysisNet.src τ ((finObjEquiv.{0} 3).symm 2) = 0 :=
  ⟨PetriNet.ofFinFun_apply _ 0, PetriNet.ofFinFun_apply _ 1, PetriNet.ofFinFun_apply _ 2⟩

/-- Target multiplicity values of the electrolysis transition on `H₂O`, `H₂`, and `O₂`. -/
theorem electrolysisNet_tgt_values (τ : electrolysisNet.transitions) :
    electrolysisNet.tgt τ ((finObjEquiv.{0} 3).symm 0) = 0 ∧
      electrolysisNet.tgt τ ((finObjEquiv.{0} 3).symm 1) = 2 ∧
      electrolysisNet.tgt τ ((finObjEquiv.{0} 3).symm 2) = 1 :=
  ⟨PetriNet.ofFinFun_apply _ 0, PetriNet.ofFinFun_apply _ 1, PetriNet.ofFinFun_apply _ 2⟩

/-- The electrolysis transition has `2` input arcs. -/
theorem electrolysisNet_inputArcs :
    electrolysisNet.inputArcs (default : finObj.{0} 1) = 2 :=
  (PetriNet.inputArcs_def electrolysisNet (default : finObj.{0} 1)).trans
    ((PetriNet.sum_ofFinFun _).trans (by decide))

/-- The electrolysis transition has `3` output arcs. -/
theorem electrolysisNet_outputArcs :
    electrolysisNet.outputArcs (default : finObj.{0} 1) = 3 :=
  (PetriNet.outputArcs_def electrolysisNet (default : finObj.{0} 1)).trans
    ((PetriNet.sum_ofFinFun _).trans (by decide))

/-- In the electrolysis Petri net, `H₂O` is the input species while `H₂` and `O₂` are the output
species. -/
theorem electrolysisNet_species_roles :
    electrolysisNet.IsInputSpecies (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 0) ∧
      electrolysisNet.IsOutputSpecies (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 1) ∧
      electrolysisNet.IsOutputSpecies (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 2) := by
  have hs := (electrolysisNet_src_values (default : finObj.{0} 1)).1
  have ht := (electrolysisNet_tgt_values (default : finObj.{0} 1)).2
  exact ⟨(PetriNet.isInputSpecies_iff electrolysisNet (default : finObj.{0} 1) _).mpr (by omega),
    (PetriNet.isOutputSpecies_iff electrolysisNet (default : finObj.{0} 1) _).mpr (by omega),
    (PetriNet.isOutputSpecies_iff electrolysisNet (default : finObj.{0} 1) _).mpr (by omega)⟩

/-- The electrolysis Petri net is atomic. -/
theorem electrolysisNet_isAtomic : electrolysisNet.IsAtomic := by
  rw [electrolysisNet_def]
  exact PetriNet.isAtomic_of_finFun _ _ (by decide)

/-- The body type of the electrolysis transition is `{(2, 0), (0, 2), (0, 1)}`. -/
theorem electrolysisNet_bodyType :
    electrolysisNet.bodyType (default : finObj.{0} 1) =
      ({⟨(2, 0), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩} : PetriNet.BodyType) := by
  let _ : Fintype (finObj.{0} 3) := Fintype.ofEquiv (Fin 3) (finObjEquiv.{0} 3).symm
  let f : Fin 3 → ℕ := fun i ↦ match i.1 with | 0 => 2 | _ => 0
  let g : Fin 3 → ℕ := fun i ↦ match i.1 with | 1 => 2 | 2 => 1 | _ => 0
  let elem : Fin 3 → { p : ℕ × ℕ // p ≠ (0, 0) } := fun i ↦
    ⟨(f i, g i), by revert i; decide⟩
  have hEq := PetriNet.bodyType_eq_filterMap_of_eq electrolysisNet (default : finObj.{0} 1)
    (fun σ ↦ some (elem (finObjEquiv.{0} 3 σ)))
    (fun σ _ ↦ by
      have hs : electrolysisNet.src (default : finObj.{0} 1) σ = f (finObjEquiv.{0} 3 σ) :=
        PetriNet.ofFinFun_eval f σ
      have ht : electrolysisNet.tgt (default : finObj.{0} 1) σ = g (finObjEquiv.{0} 3 σ) :=
        PetriNet.ofFinFun_eval g σ
      exact congrArg some (Subtype.ext (Prod.ext hs.symm ht.symm)))
    (fun σ hnp ↦
      absurd (((PetriNet.isAtomic_def _).mp electrolysisNet_isAtomic).2
        (default : finObj.{0} 1) σ) hnp)
  rw [hEq, filterMap_finObj_eq_map_list]
  rfl

end Electrolysis

/-! ### Section 2: Atomic and Non-Atomic Examples -/

section AtomicExamples

/-- Atomic Petri net over species `{A, B, C}` with a catalyst species `B` having both an input arc
to and an output arc from the unique transition. -/
@[expose] noncomputable def atomicCatalystNet : PetriNet (finObj.{0} 3) where
  transitions := finObj.{0} 1
  src _ := PetriNet.ofFinFun fun i : Fin 3 ↦ match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  tgt _ := PetriNet.ofFinFun fun i : Fin 3 ↦ match i.1 with | 1 => 1 | 2 => 1 | _ => 0

/-- Unfolding equation for `atomicCatalystNet`. -/
theorem atomicCatalystNet_def :
    atomicCatalystNet =
      ⟨finObj.{0} 1,
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 3 ↦ match i.1 with | 0 => 1 | 1 => 1 | _ => 0),
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 3 ↦ match i.1 with | 1 => 1 | 2 => 1 | _ => 0)⟩ :=
  (rfl)

@[simp, grind =] theorem atomicCatalystNet_transitions :
    atomicCatalystNet.transitions = finObj.{0} 1 := (rfl)

/-- Species `B` (index `1`) is a catalyst in `atomicCatalystNet`: it is both an input species and
an output species of the unique transition. -/
theorem atomicCatalystNet_catalyst :
    atomicCatalystNet.IsInputSpecies (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 1) ∧
      atomicCatalystNet.IsOutputSpecies (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 1) := by
  have hs : atomicCatalystNet.src (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 1) = 1 :=
    PetriNet.ofFinFun_apply _ 1
  have ht : atomicCatalystNet.tgt (default : finObj.{0} 1) ((finObjEquiv.{0} 3).symm 1) = 1 :=
    PetriNet.ofFinFun_apply _ 1
  exact ⟨(PetriNet.isInputSpecies_iff atomicCatalystNet (default : finObj.{0} 1) _).mpr (by omega),
    (PetriNet.isOutputSpecies_iff atomicCatalystNet (default : finObj.{0} 1) _).mpr (by omega)⟩

/-- `atomicCatalystNet` is atomic. -/
theorem atomicCatalystNet_isAtomic : atomicCatalystNet.IsAtomic := by
  rw [atomicCatalystNet_def]
  exact PetriNet.isAtomic_of_finFun _ _ (by decide)

/-- `atomicCatalystNet` is not isomorphic to `P_{m,n}` for any `m, n : ℕ`, because it contains a
catalyst species. -/
theorem atomicCatalystNet_not_iso_pMN (m n : ℕ) :
    ¬ PetriNet.IsIso atomicCatalystNet (PetriNet.pMN m n) := by
  rintro ⟨e⟩
  let τ : atomicCatalystNet.transitions := (default : finObj.{0} 1)
  let σ : finObj.{0} 3 := (finObjEquiv.{0} 3).symm 1
  have hzero := PetriNet.pMN_src_eq_zero_or_tgt_eq_zero m n (e.transEquiv τ) (e.speciesEquiv σ)
  rw [e.src_apply τ σ, e.tgt_apply τ σ] at hzero
  have hs : atomicCatalystNet.src τ σ = 1 := PetriNet.ofFinFun_apply _ 1
  have ht : atomicCatalystNet.tgt τ σ = 1 := PetriNet.ofFinFun_apply _ 1
  omega

/-- Atomic Petri net over species `{A, B, C}` whose unique transition has single input arcs from
`A` and `B` and two parallel output arcs to `C`. -/
@[expose] noncomputable def atomicTwoOutsNet : PetriNet (finObj.{0} 3) where
  transitions := finObj.{0} 1
  src _ := PetriNet.ofFinFun fun i : Fin 3 ↦ match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  tgt _ := PetriNet.ofFinFun fun i : Fin 3 ↦ match i.1 with | 2 => 2 | _ => 0

/-- Unfolding equation for `atomicTwoOutsNet`. -/
theorem atomicTwoOutsNet_def :
    atomicTwoOutsNet =
      ⟨finObj.{0} 1,
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 3 ↦ match i.1 with | 0 => 1 | 1 => 1 | _ => 0),
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 3 ↦ match i.1 with | 2 => 2 | _ => 0)⟩ := (rfl)

@[simp, grind =] theorem atomicTwoOutsNet_transitions :
    atomicTwoOutsNet.transitions = finObj.{0} 1 := (rfl)

/-- `atomicTwoOutsNet` is atomic. -/
theorem atomicTwoOutsNet_isAtomic : atomicTwoOutsNet.IsAtomic := by
  rw [atomicTwoOutsNet_def]
  exact PetriNet.isAtomic_of_finFun _ _ (by decide)

/-- `atomicTwoOutsNet` is not isomorphic to `P_{m,n}` for any `m, n : ℕ`, because species `C`
receives two output arcs. -/
theorem atomicTwoOutsNet_not_iso_pMN (m n : ℕ) :
    ¬ PetriNet.IsIso atomicTwoOutsNet (PetriNet.pMN m n) := by
  rintro ⟨e⟩
  let τ : atomicTwoOutsNet.transitions := (default : finObj.{0} 1)
  let σ : finObj.{0} 3 := (finObjEquiv.{0} 3).symm 2
  have hle := PetriNet.pMN_tgt_le_one m n (e.transEquiv τ) (e.speciesEquiv σ)
  rw [e.tgt_apply τ σ] at hle
  have ht : atomicTwoOutsNet.tgt τ σ = 2 := PetriNet.ofFinFun_apply _ 2
  omega

/-- `P_{2,2}` is atomic. -/
theorem pMN_two_two_isAtomic : (PetriNet.pMN 2 2).IsAtomic :=
  PetriNet.pMN_isAtomic 2 2

/-- `P_{2,2}` has exactly one transition. -/
theorem pMN_two_two_transitions_card : Nat.card (PetriNet.pMN 2 2).transitions = 1 :=
  ((PetriNet.isAtomic_iff_natCard_eq_one (PetriNet.pMN 2 2)).mp pMN_two_two_isAtomic).1

/-- The unique transition of `P_{2,2}` has `2` input arcs. -/
theorem pMN_two_two_inputArcs (τ : (PetriNet.pMN 2 2).transitions) :
    (PetriNet.pMN 2 2).inputArcs τ = 2 :=
  PetriNet.pMN_inputArcs_eq 2 2 τ

/-- The unique transition of `P_{2,2}` has `2` output arcs. -/
theorem pMN_two_two_outputArcs (τ : (PetriNet.pMN 2 2).transitions) :
    (PetriNet.pMN 2 2).outputArcs τ = 2 :=
  PetriNet.pMN_outputArcs_eq 2 2 τ

/-- Single-transition Petri net over four species `{A, B, C, D}` in which `D` does not participate
in the transition. -/
@[expose] noncomputable def nonAtomicExampleNet : PetriNet (finObj.{0} 4) where
  transitions := finObj.{0} 1
  src _ := PetriNet.ofFinFun fun i : Fin 4 ↦ match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  tgt _ := PetriNet.ofFinFun fun i : Fin 4 ↦ match i.1 with | 2 => 1 | _ => 0

/-- Unfolding equation for `nonAtomicExampleNet`. -/
theorem nonAtomicExampleNet_def :
    nonAtomicExampleNet =
      ⟨finObj.{0} 1,
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 4 ↦ match i.1 with | 0 => 1 | 1 => 1 | _ => 0),
        fun _ ↦ PetriNet.ofFinFun (fun i : Fin 4 ↦ match i.1 with | 2 => 1 | _ => 0)⟩ := (rfl)

@[simp, grind =] theorem nonAtomicExampleNet_transitions :
    nonAtomicExampleNet.transitions = finObj.{0} 1 := (rfl)

/-- Species `D` (index `3`) does not participate in the transition of `nonAtomicExampleNet`. -/
theorem nonAtomicExampleNet_not_participates_D :
    ¬ nonAtomicExampleNet.Participates (default : finObj.{0} 1) ((finObjEquiv.{0} 4).symm 3) := by
  intro hp
  have hor := (PetriNet.participates_iff nonAtomicExampleNet (default : finObj.{0} 1)
    ((finObjEquiv.{0} 4).symm 3)).mp hp
  have hs : nonAtomicExampleNet.src (default : finObj.{0} 1) ((finObjEquiv.{0} 4).symm 3) = 0 :=
    PetriNet.ofFinFun_apply _ 3
  have ht : nonAtomicExampleNet.tgt (default : finObj.{0} 1) ((finObjEquiv.{0} 4).symm 3) = 0 :=
    PetriNet.ofFinFun_apply _ 3
  rcases hor with h | h <;> exact h (by assumption)

/-- `nonAtomicExampleNet` is not atomic because species `D` does not participate. -/
theorem nonAtomicExampleNet_not_isAtomic : ¬ nonAtomicExampleNet.IsAtomic := by
  intro hA
  exact nonAtomicExampleNet_not_participates_D
    (((PetriNet.isAtomic_def _).mp hA).2 (default : finObj.{0} 1) ((finObjEquiv.{0} 4).symm 3))

end AtomicExamples

/-! ### Section 3: Boundary Net and Body Net Examples -/

section BoundaryAndBodyExamples

/-- The boundary net `ε₃` in `MOPetri` is transitionless. -/
theorem boundaryEpsilon_three_isTransitionless :
    MOPetri.isTransitionless (MOPetri.boundaryEpsilon (finObj.{0} 3)) :=
  MOPetri.isTransitionless_boundaryEpsilon (finObj.{0} 3)

/-- The body net `P_{1,1}` has exactly one transition with `1` input arc and `1` output arc. -/
theorem bodyNetMN_one_one_countArcs :
    OPetri.countArcs 1 1 (OPetri.bodyNetMN 1 1) = 1 := by
  rw [OPetri.countArcs_bodyNetMN]
  simp

/-- The body net `P_{1,1}` has no transitions with arc signature other than `(1, 1)`. -/
theorem bodyNetMN_one_one_countArcs_other (m n : ℕ) (h : (m, n) ≠ (1, 1)) :
    OPetri.countArcs m n (OPetri.bodyNetMN 1 1) = 0 := by
  rw [OPetri.countArcs_bodyNetMN]
  have hne : ¬ (m = 1 ∧ n = 1) := fun ⟨hm, hn⟩ ↦ h (Prod.ext hm hn)
  simp [hne]

end BoundaryAndBodyExamples

/-! ### Section 4: Mope Net Example and Explicit Decomposition -/

section ExampleMope

/-- Shared underlying Petri net over species `{0 = A, 1 = B, 2 = C, 3 = D, 4 = E}` and transitions
`{0 = α, 1 = β, 2 = γ}` with `α : A + B → C`, `β : A → C`, and `γ : D → C + D`. -/
@[expose] noncomputable def examplePetriNet : PetriNet (finObj.{0} 5) where
  transitions := finObj.{0} 3
  src τ := PetriNet.ofFinFun fun i : Fin 5 ↦
    match (finObjEquiv.{0} 3 τ).1, i.1 with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 1
    | 2, 3 => 1
    | _, _ => 0
  tgt τ := PetriNet.ofFinFun fun i : Fin 5 ↦
    match (finObjEquiv.{0} 3 τ).1, i.1 with
    | 0, 2 => 1
    | 1, 2 => 1
    | 2, 2 => 1 | 2, 3 => 1
    | _, _ => 0

@[simp, grind =] theorem examplePetriNet_transitions :
    examplePetriNet.transitions = finObj.{0} 3 := (rfl)

/-- Input and output arc counts of transition `α` (index `0`) in `examplePetriNet`: `2` input arcs
(`A → α`, `B → α`) and `1` output arc (`α → C`). -/
theorem examplePetriNet_alpha_arcs :
    examplePetriNet.inputArcs ((finObjEquiv.{0} 3).symm 0) = 2 ∧
      examplePetriNet.outputArcs ((finObjEquiv.{0} 3).symm 0) = 1 := by
  refine ⟨(PetriNet.inputArcs_def examplePetriNet ((finObjEquiv.{0} 3).symm 0)).trans ?_,
    (PetriNet.outputArcs_def examplePetriNet ((finObjEquiv.{0} 3).symm 0)).trans ?_⟩
  · exact (PetriNet.sum_ofFinFun _).trans (by rw [Equiv.apply_symm_apply]; decide)
  · exact (PetriNet.sum_ofFinFun _).trans (by rw [Equiv.apply_symm_apply]; decide)

/-- Input and output arc counts of transition `β` (index `1`) in `examplePetriNet`: `1` input arc
(`A → β`) and `1` output arc (`β → C`). -/
theorem examplePetriNet_beta_arcs :
    examplePetriNet.inputArcs ((finObjEquiv.{0} 3).symm 1) = 1 ∧
      examplePetriNet.outputArcs ((finObjEquiv.{0} 3).symm 1) = 1 := by
  refine ⟨(PetriNet.inputArcs_def examplePetriNet ((finObjEquiv.{0} 3).symm 1)).trans ?_,
    (PetriNet.outputArcs_def examplePetriNet ((finObjEquiv.{0} 3).symm 1)).trans ?_⟩
  · exact (PetriNet.sum_ofFinFun _).trans (by rw [Equiv.apply_symm_apply]; decide)
  · exact (PetriNet.sum_ofFinFun _).trans (by rw [Equiv.apply_symm_apply]; decide)

/-- Input and output arc counts of transition `γ` (index `2`) in `examplePetriNet`: `1` input arc
(`D → γ`) and `2` output arcs (`γ → C`, `γ → D`). -/
theorem examplePetriNet_gamma_arcs :
    examplePetriNet.inputArcs ((finObjEquiv.{0} 3).symm 2) = 1 ∧
      examplePetriNet.outputArcs ((finObjEquiv.{0} 3).symm 2) = 2 := by
  refine ⟨(PetriNet.inputArcs_def examplePetriNet ((finObjEquiv.{0} 3).symm 2)).trans ?_,
    (PetriNet.outputArcs_def examplePetriNet ((finObjEquiv.{0} 3).symm 2)).trans ?_⟩
  · exact (PetriNet.sum_ofFinFun _).trans (by rw [Equiv.apply_symm_apply]; decide)
  · exact (PetriNet.sum_ofFinFun _).trans (by rw [Equiv.apply_symm_apply]; decide)

/-- Representative of the three-transition mope net example with left leg `0 ↦ B, 1 ↦ A, 2 ↦ E`
and right leg `0 ↦ B, 1 ↦ D`. -/
@[expose] noncomputable def exampleMopeRep : OpenPetriRep (finObj.{0} 3) (finObj.{0} 2) where
  cospan :=
    ⟨finObj.{0} 5,
      homMk ((finObjEquiv.{0} 5).symm ∘
        (fun i : Fin 3 ↦ match i.1 with | 0 => (1 : Fin 5) | 1 => 0 | _ => 4) ∘
        finObjEquiv.{0} 3),
      homMk ((finObjEquiv.{0} 5).symm ∘
        (fun i : Fin 2 ↦ match i.1 with | 0 => (1 : Fin 5) | _ => 3) ∘
        finObjEquiv.{0} 2)⟩
  net := examplePetriNet

@[simp, grind =] theorem exampleMopeRep_apex : exampleMopeRep.cospan.apex = finObj.{0} 5 := (rfl)
@[simp, grind =] theorem exampleMopeRep_net : exampleMopeRep.net = examplePetriNet := (rfl)

/-- Both cospan legs of `exampleMopeRep` are injective. -/
theorem exampleMopeRep_isMonic : exampleMopeRep.IsMonic :=
  (OpenPetriRep.isMonic_iff exampleMopeRep).mpr
    ⟨(homMk_finObj_injective_iff _).mpr (by decide),
      (homMk_finObj_injective_iff _).mpr (by decide)⟩

/-- The three-transition mope net example as a morphism in `MOPetri`. -/
noncomputable def exampleMope : MOPetri.of (finObj.{0} 3) ⟶ MOPetri.of (finObj.{0} 2) :=
  MOPetri.mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 2))
    exampleMopeRep exampleMopeRep_isMonic

/-- Unfolding equation for `exampleMope`. -/
theorem exampleMope_def :
    exampleMope = MOPetri.mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 2))
      exampleMopeRep exampleMopeRep_isMonic := (rfl)

/-- Left transitionless factor `Q = (X → S ← S, 0_S)` in the decomposition of `exampleMope`. -/
noncomputable def exampleMopeQ : MOPetri.of (finObj.{0} 3) ⟶ MOPetri.of (finObj.{0} 5) :=
  MOPetri.mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 5))
    (extractLeft exampleMopeRep) (extractLeft_isMonic_of_isMonic exampleMopeRep_isMonic)

/-- Right transitionless factor `Q' = (S → S ← Y, 0_S)` in the decomposition of `exampleMope`. -/
noncomputable def exampleMopeQ' : MOPetri.of (finObj.{0} 5) ⟶ MOPetri.of (finObj.{0} 2) :=
  MOPetri.mk (X := MOPetri.of (finObj.{0} 5)) (Y := MOPetri.of (finObj.{0} 2))
    (extractRight exampleMopeRep) (extractRight_isMonic_of_isMonic exampleMopeRep_isMonic)

/-- Single-transition middle factor `G₁` for transition `α`. -/
noncomputable def exampleMopeG₁ : MOPetri.of (finObj.{0} 5) ⟶ MOPetri.of (finObj.{0} 5) :=
  MOPetri.singleTransNet examplePetriNet ((finObjEquiv.{0} 3).symm 0)

/-- Single-transition middle factor `G₂` for transition `β`. -/
noncomputable def exampleMopeG₂ : MOPetri.of (finObj.{0} 5) ⟶ MOPetri.of (finObj.{0} 5) :=
  MOPetri.singleTransNet examplePetriNet ((finObjEquiv.{0} 3).symm 1)

/-- Single-transition middle factor `G₃` for transition `γ`. -/
noncomputable def exampleMopeG₃ : MOPetri.of (finObj.{0} 5) ⟶ MOPetri.of (finObj.{0} 5) :=
  MOPetri.singleTransNet examplePetriNet ((finObjEquiv.{0} 3).symm 2)

/-- Unfolding equation for `exampleMopeQ`. -/
theorem exampleMopeQ_def :
    exampleMopeQ = MOPetri.mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 5))
      (extractLeft exampleMopeRep) (extractLeft_isMonic_of_isMonic exampleMopeRep_isMonic) := (rfl)

/-- Unfolding equation for `exampleMopeQ'`. -/
theorem exampleMopeQ'_def :
    exampleMopeQ' = MOPetri.mk (X := MOPetri.of (finObj.{0} 5)) (Y := MOPetri.of (finObj.{0} 2))
      (extractRight exampleMopeRep) (extractRight_isMonic_of_isMonic exampleMopeRep_isMonic) :=
  (rfl)

/-- Unfolding equation for `exampleMopeG₁`. -/
theorem exampleMopeG₁_def :
    exampleMopeG₁ = MOPetri.singleTransNet examplePetriNet ((finObjEquiv.{0} 3).symm 0) := (rfl)

/-- Unfolding equation for `exampleMopeG₂`. -/
theorem exampleMopeG₂_def :
    exampleMopeG₂ = MOPetri.singleTransNet examplePetriNet ((finObjEquiv.{0} 3).symm 1) := (rfl)

/-- Unfolding equation for `exampleMopeG₃`. -/
theorem exampleMopeG₃_def :
    exampleMopeG₃ = MOPetri.singleTransNet examplePetriNet ((finObjEquiv.{0} 3).symm 2) := (rfl)

/-- `exampleMopeQ` is transitionless. -/
theorem exampleMopeQ_isTransitionless : MOPetri.isTransitionless exampleMopeQ := by
  refine (MOPetri.isTransitionless_iff exampleMopeQ).mpr ?_
  have hQ : exampleMopeQ.hom = OPetri.mk (X := OPetri.of (finObj.{0} 3))
      (Y := OPetri.of (finObj.{0} 5)) (extractLeft exampleMopeRep) :=
    MOPetri.inclusion_mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 5)) _ _
  rw [hQ]
  exact extractLeft_isTransitionless exampleMopeRep

/-- `exampleMopeQ'` is transitionless. -/
theorem exampleMopeQ'_isTransitionless : MOPetri.isTransitionless exampleMopeQ' := by
  refine (MOPetri.isTransitionless_iff exampleMopeQ').mpr ?_
  have hQ' : exampleMopeQ'.hom = OPetri.mk (X := OPetri.of (finObj.{0} 5))
      (Y := OPetri.of (finObj.{0} 2)) (extractRight exampleMopeRep) :=
    MOPetri.inclusion_mk (X := MOPetri.of (finObj.{0} 5)) (Y := MOPetri.of (finObj.{0} 2)) _ _
  rw [hQ']
  exact extractRight_isTransitionless exampleMopeRep

/-- Explicit atomic decomposition `exampleMope = Q ≫ G₁ ≫ G₂ ≫ G₃ ≫ Q'` in `MOPetri`. -/
theorem exampleMope_decomp :
    exampleMope =
      exampleMopeQ ≫ exampleMopeG₁ ≫ exampleMopeG₂ ≫ exampleMopeG₃ ≫ exampleMopeQ' := by
  let τ₀ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 0
  let τ₁ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 1
  let τ₂ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 2
  let l : List examplePetriNet.transitions := [τ₀, τ₁, τ₂]
  have hl : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    refine ⟨?_, ?_⟩
    · rintro (h | h) <;> exact absurd ((finObjEquiv.{0} 3).symm.injective h) (by decide)
    · intro h; exact absurd ((finObjEquiv.{0} 3).symm.injective h) (by decide)
  have hmem : ∀ τ : examplePetriNet.transitions, τ ∈ l := by
    intro τ
    obtain ⟨i, rfl⟩ := (finObjEquiv.{0} 3).symm.surjective τ
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · omega
  apply InducedWideCategory.Hom.ext
  have hP : exampleMope.hom = OPetri.mk (X := OPetri.of (finObj.{0} 3))
      (Y := OPetri.of (finObj.{0} 2)) exampleMopeRep :=
    MOPetri.inclusion_mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 2)) _ _
  have hQ : exampleMopeQ.hom = OPetri.mk (X := OPetri.of (finObj.{0} 3))
      (Y := OPetri.of (finObj.{0} 5)) (extractLeft exampleMopeRep) :=
    MOPetri.inclusion_mk (X := MOPetri.of (finObj.{0} 3)) (Y := MOPetri.of (finObj.{0} 5)) _ _
  have hQ' : exampleMopeQ'.hom = OPetri.mk (X := OPetri.of (finObj.{0} 5))
      (Y := OPetri.of (finObj.{0} 2)) (extractRight exampleMopeRep) :=
    MOPetri.inclusion_mk (X := MOPetri.of (finObj.{0} 5)) (Y := MOPetri.of (finObj.{0} 2)) _ _
  have h1 : exampleMopeG₁.hom = OPetri.singleTransNet examplePetriNet τ₀ :=
    MOPetri.singleTransNet_hom examplePetriNet τ₀
  have h2 : exampleMopeG₂.hom = OPetri.singleTransNet examplePetriNet τ₁ :=
    MOPetri.singleTransNet_hom examplePetriNet τ₁
  have h3 : exampleMopeG₃.hom = OPetri.singleTransNet examplePetriNet τ₂ :=
    MOPetri.singleTransNet_hom examplePetriNet τ₂
  have hL := (decomp_atomic_idCospan examplePetriNet l hl hmem).symm
  simp only [l, List.map_cons, List.map_nil, listComp_cons, listComp_nil, Category.comp_id] at hL
  have hRHS : (exampleMopeQ ≫ exampleMopeG₁ ≫ exampleMopeG₂ ≫ exampleMopeG₃ ≫ exampleMopeQ').hom =
      exampleMopeQ.hom ≫ (exampleMopeG₁.hom ≫ exampleMopeG₂.hom ≫ exampleMopeG₃.hom) ≫
        exampleMopeQ'.hom := by
    change exampleMopeQ.hom ≫ (exampleMopeG₁.hom ≫ (exampleMopeG₂.hom ≫
      (exampleMopeG₃.hom ≫ exampleMopeQ'.hom))) = _
    simp only [Category.assoc]
  have hMid : OPetri.mk (X := OPetri.of (finObj.{0} 5)) (Y := OPetri.of (finObj.{0} 5))
      (extractMid exampleMopeRep) =
      OPetri.mk (X := OPetri.of (finObj.{0} 5)) (Y := OPetri.of (finObj.{0} 5))
        (OPetri.idCospanRep examplePetriNet) :=
    congrArg (OPetri.mk (X := OPetri.of (finObj.{0} 5)) (Y := OPetri.of (finObj.{0} 5)))
      (extractMid_def exampleMopeRep)
  rw [hP, hRHS, hQ, hQ', h1, h2, h3, hL, ← hMid]
  exact extract_net exampleMopeRep

/-- Order independence of the middle single-transition factors in `exampleMope`: any permutation of
`[α, β, γ]` yields the same composite morphism `G₁ ≫ G₂ ≫ G₃`. -/
theorem exampleMope_decomp_perm (l : List examplePetriNet.transitions)
    (hl : l.Perm [(finObjEquiv.{0} 3).symm 0, (finObjEquiv.{0} 3).symm 1,
      (finObjEquiv.{0} 3).symm 2]) :
    mopeListComp (l.map (MOPetri.singleTransNet examplePetriNet)) =
      exampleMopeG₁ ≫ exampleMopeG₂ ≫ exampleMopeG₃ := by
  let τ₀ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 0
  let τ₁ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 1
  let τ₂ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 2
  have h := mope_decomp_atomic_perm examplePetriNet (l₁ := l) (l₂ := [τ₀, τ₁, τ₂]) hl
  simp only [List.map_cons, List.map_nil, mopeListComp_cons, mopeListComp_nil,
    Category.comp_id] at h
  exact h

/-- Concrete permutation invariance: `G₁ ≫ G₂ ≫ G₃ = G₃ ≫ G₁ ≫ G₂`. -/
theorem exampleMope_factors_perm_312 :
    exampleMopeG₁ ≫ exampleMopeG₂ ≫ exampleMopeG₃ =
      exampleMopeG₃ ≫ exampleMopeG₁ ≫ exampleMopeG₂ := by
  let τ₀ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 0
  let τ₁ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 1
  let τ₂ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 2
  have hPerm : [τ₂, τ₀, τ₁].Perm [τ₀, τ₁, τ₂] :=
    (List.Perm.swap τ₀ τ₂ [τ₁]).trans (List.Perm.cons τ₀ (List.Perm.swap τ₁ τ₂ []))
  have h := exampleMope_decomp_perm [τ₂, τ₀, τ₁] hPerm
  simp only [List.map_cons, List.map_nil, mopeListComp_cons, mopeListComp_nil,
    Category.comp_id] at h
  exact h.symm

/-- Concrete permutation invariance: `G₁ ≫ G₂ ≫ G₃ = G₂ ≫ G₁ ≫ G₃`. -/
theorem exampleMope_factors_perm_213 :
    exampleMopeG₁ ≫ exampleMopeG₂ ≫ exampleMopeG₃ =
      exampleMopeG₂ ≫ exampleMopeG₁ ≫ exampleMopeG₃ := by
  let τ₀ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 0
  let τ₁ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 1
  let τ₂ : examplePetriNet.transitions := (finObjEquiv.{0} 3).symm 2
  have h := exampleMope_decomp_perm [τ₁, τ₀, τ₂] (List.Perm.swap τ₀ τ₁ [τ₂])
  simp only [List.map_cons, List.map_nil, mopeListComp_cons, mopeListComp_nil,
    Category.comp_id] at h
  exact h.symm

end ExampleMope

/-! ### Section 5: Non-Monic Open Petri Net Example and Errata Witness -/

section ExampleOpen

/-- Representative of the three-transition open Petri net example with left leg
`0 ↦ B, 1 ↦ A, 2 ↦ A, 3 ↦ E` (non-injective) and right leg `0 ↦ B, 1 ↦ D`. -/
@[expose] noncomputable def exampleOpenRep : OpenPetriRep (finObj.{0} 4) (finObj.{0} 2) where
  cospan :=
    ⟨finObj.{0} 5,
      homMk ((finObjEquiv.{0} 5).symm ∘
        (fun i : Fin 4 ↦ match i.1 with | 0 => (1 : Fin 5) | 1 => 0 | 2 => 0 | _ => 4) ∘
        finObjEquiv.{0} 4),
      homMk ((finObjEquiv.{0} 5).symm ∘
        (fun i : Fin 2 ↦ match i.1 with | 0 => (1 : Fin 5) | _ => 3) ∘
        finObjEquiv.{0} 2)⟩
  net := examplePetriNet

@[simp, grind =] theorem exampleOpenRep_apex : exampleOpenRep.cospan.apex = finObj.{0} 5 := (rfl)
@[simp, grind =] theorem exampleOpenRep_net : exampleOpenRep.net = examplePetriNet := (rfl)

/-- The three-transition open Petri net example as a morphism in `OPetri`. -/
noncomputable def exampleOpen : OPetri.of (finObj.{0} 4) ⟶ OPetri.of (finObj.{0} 2) :=
  OPetri.mk (X := OPetri.of (finObj.{0} 4)) (Y := OPetri.of (finObj.{0} 2)) exampleOpenRep

/-- Unfolding equation for `exampleOpen`. -/
theorem exampleOpen_def :
    exampleOpen =
      OPetri.mk (X := OPetri.of (finObj.{0} 4)) (Y := OPetri.of (finObj.{0} 2)) exampleOpenRep :=
  (rfl)

/-- `exampleOpenRep` is not monic because indices `1` and `2` of the left interface both map to
species `A`. -/
theorem exampleOpenRep_not_isMonic : ¬ exampleOpenRep.IsMonic := by
  intro hM
  have hInl := ((OpenPetriRep.isMonic_iff exampleOpenRep).mp hM).1
  have hinj := (homMk_finObj_injective_iff
    (fun i : Fin 4 ↦ match i.1 with | 0 => (1 : Fin 5) | 1 => 0 | 2 => 0 | _ => 4)).mp hInl
  have h12 : (1 : Fin 4) = 2 := hinj rfl
  exact absurd h12 (by decide)

/-- Closed-form formula for `OPetri.countArcs m n exampleOpen` summing the three transitions. -/
private lemma exampleOpen_countArcs_formula (m n : ℕ) :
    OPetri.countArcs m n exampleOpen =
      (if (2, 1) = (m, n) then 1 else 0) + (if (1, 1) = (m, n) then 1 else 0) +
        (if (1, 2) = (m, n) then 1 else 0) := by
  classical
  have h1 : OPetri.countArcs m n exampleOpen = PetriNet.countArcs m n examplePetriNet :=
    OPetri.countArcs_mk m n exampleOpenRep
  have h2 : PetriNet.countArcs m n examplePetriNet =
      (Finset.univ.filter fun i : Fin 3 ↦
        examplePetriNet.inputArcs ((finObjEquiv.{0} 3).symm i) = m ∧
          examplePetriNet.outputArcs ((finObjEquiv.{0} 3).symm i) = n).card :=
    (PetriNet.countArcs_def m n examplePetriNet).trans
      (finObj_card_subtype (n := 3)
        (fun τ ↦ examplePetriNet.inputArcs τ = m ∧ examplePetriNet.outputArcs τ = n))
  have hUniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h1, h2, Finset.card_filter, hUniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 := examplePetriNet_alpha_arcs
  have h1' := examplePetriNet_beta_arcs
  have h2' := examplePetriNet_gamma_arcs
  simp only [h0.1, h0.2, h1'.1, h1'.2, h2'.1, h2'.2, Prod.mk.injEq, add_assoc]

/-- `exampleOpen` has exactly `1` transition with `2` input arcs and `1` output arc (namely `α`).
-/
theorem exampleOpen_countArcs_2_1 : OPetri.countArcs 2 1 exampleOpen = 1 := by
  rw [exampleOpen_countArcs_formula]
  decide

/-- `exampleOpen` has exactly `1` transition with `1` input arc and `1` output arc (namely `β`).
-/
theorem exampleOpen_countArcs_1_1 : OPetri.countArcs 1 1 exampleOpen = 1 := by
  rw [exampleOpen_countArcs_formula]
  decide

/-- `exampleOpen` has exactly `1` transition with `1` input arc and `2` output arcs (namely `γ`).
-/
theorem exampleOpen_countArcs_1_2 : OPetri.countArcs 1 2 exampleOpen = 1 := by
  rw [exampleOpen_countArcs_formula]
  decide

/-- For every arc signature `(m, n)` other than `(2, 1)`, `(1, 1)`, and `(1, 2)`, `exampleOpen`
has `0` transitions with `m` input arcs and `n` output arcs. -/
theorem exampleOpen_countArcs_other (m n : ℕ)
    (h21 : (m, n) ≠ (2, 1)) (h11 : (m, n) ≠ (1, 1)) (h12 : (m, n) ≠ (1, 2)) :
    OPetri.countArcs m n exampleOpen = 0 := by
  rw [exampleOpen_countArcs_formula]
  simp [Ne.symm h21, Ne.symm h11, Ne.symm h12]

/-- Witness refuting the prose claim that transition `α` has `1` input arc and `2` output arcs:
in the example Petri net, `α` has `2` input arcs and `1` output arc, and `exampleOpen` has only
`1` transition of signature `(1, 2)` (namely `γ`). -/
theorem exampleOpen_alpha_not_p12 :
    examplePetriNet.inputArcs (finObjEquiv.{0} 3 |>.symm 0) = 2 ∧
      examplePetriNet.outputArcs (finObjEquiv.{0} 3 |>.symm 0) = 1 ∧
      OPetri.countArcs 1 2 exampleOpen = 1 :=
  ⟨examplePetriNet_alpha_arcs.1, examplePetriNet_alpha_arcs.2, exampleOpen_countArcs_1_2⟩

end ExampleOpen

end Papers.arxiv_2303_01643
