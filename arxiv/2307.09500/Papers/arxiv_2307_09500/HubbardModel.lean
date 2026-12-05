module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2307_09500.FockSpace

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.StdBasis

/-!
# `U = ∞` `SU(N)` Hubbard Hamiltonian, Single-Hole Basis, and Hopping Matrix Elements

This module defines the `U = ∞` `SU(N)` Hubbard model on a simple graph `G` with positive hoppings
`t_{ij} > 0` and arbitrary diagonal density interaction `V({n_i})` (Eqs. (1)–(2)), projects onto
the no-double-occupancy (`U = ∞`) subspace via `gutzwillerProj`, proves invariance of
`SingleHoleSubspace`, constructs the canonical single-hole occupation configurations
(`SingleHoleState`) and signed permutation basis states `|σ⟩` (Eqs. (4), (13)), and establishes
the exact negative off-diagonal hopping matrix elements `⟨σ | T_{ij} | τ⟩ = -t_{ij} < 0`
(Eq. (7)).

## Main declarations

* `HubbardParams`: positive symmetric hopping matrix `t` on `G` and arbitrary density-dependent
  potential `Vpot : (V → ℕ) → ℝ`.
* `gutzwillerProj`: orthogonal projector onto the `U = ∞` no-double-occupancy subspace.
* `hoppingOp`, `projHoppingOp`, `totalHoppingOp`, `densityInteractionOp`, `hubbardOp`:
  operators on `FockSpace V N`.
* `SingleHoleState`, `hubbardSingleHoleOp`: canonical single-hole configurations and projected
  Hamiltonian on `SingleHoleSubspace`.
* `permSignFactor`, `signedPermState`, `projHoppingOp_signedPermState_of_hole`: signed
  permutation states `|σ⟩` and exact off-diagonal hopping transitions.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (1)–(4), (6)–(7)) and Section  (Eqs. (11)–(13)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

/-! ### 1. Hubbard model parameters, Gutzwiller projector, and Fock-space operators -/

section HubbardOperators

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Parameters of the `U = ∞` `SU(N)` Hubbard model on a simple graph `G`: symmetric hopping
amplitudes `t i j` that are strictly positive on edges of `G` and zero on non-edges, together with
an arbitrary density-dependent interaction potential `Vpot` (Eqs. (1)–(2)). -/
@[ext]
structure HubbardParams (G : SimpleGraph V) where
  /-- Hopping amplitude `t_{ij}` between sites `i` and `j`. -/
  t : V → V → ℝ
  /-- Symmetry `t_{ij} = t_{ji}` ensuring Hermiticity of the hopping Hamiltonian. -/
  t_symm : ∀ i j, t i j = t j i
  /-- Hopping amplitudes on edges of `G` are strictly positive (`t_{ij} > 0`). -/
  t_pos : ∀ {i j}, G.Adj i j → 0 < t i j
  /-- Hopping amplitudes vanish on non-adjacent site pairs. -/
  t_zero_of_not_adj : ∀ {i j}, ¬ G.Adj i j → t i j = 0
  /-- Arbitrary on-site and multi-site density interaction `V({n_i})` (Eq. (2)). -/
  Vpot : (V → ℕ) → ℝ

/-- The `U = ∞` no-double-occupancy (Gutzwiller) projector onto states with at most one fermion
per site. -/
@[expose] noncomputable def gutzwillerProj : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ (fun S ↦ @ite _ (IsSingleOccupancy S) (Classical.propDecidable _)
    (fockBasis S) 0)

/-- Action of `gutzwillerProj` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem gutzwillerProj_fockBasis (S : Finset (V ×ₗ Fin N)) [Decidable (IsSingleOccupancy S)] :
    gutzwillerProj (fockBasis S) = if IsSingleOccupancy S then fockBasis S else 0 := by
  simp only [gutzwillerProj, Module.Basis.constr_basis]
  congr 1

/-- `gutzwillerProj` is idempotent. -/
theorem gutzwillerProj_comp_self :
    (gutzwillerProj : Module.End ℝ (FockSpace V N)) ∘ₗ gutzwillerProj = gutzwillerProj := by
  classical
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, gutzwillerProj_fockBasis]
  split_ifs with h
  · rw [gutzwillerProj_fockBasis, ite_eq_left h]
  · simp

/-- The bare bond hopping operator
`T_{ij} = -t_{ij} ∑_{a=1}^N (c†_{i,a} c_{j,a} + c†_{j,a} c_{i,a})` for a pair of sites `i, j`
(Eq. (6)). -/
@[expose] noncomputable def hoppingOp (t : V → V → ℝ) (i j : V) :
    Module.End ℝ (FockSpace V N) :=
  (-t i j) • ∑ a : Fin N, (createOp i a ∘ₗ annihilateOp j a + createOp j a ∘ₗ annihilateOp i a)

omit [Fintype V] in
/-- Definitional expansion of `hoppingOp`. -/
theorem hoppingOp_def (t : V → V → ℝ) (i j : V) :
    hoppingOp (N := N) t i j =
      (-t i j) • ∑ a : Fin N,
        (createOp i a ∘ₗ annihilateOp j a + createOp j a ∘ₗ annihilateOp i a) := rfl

omit [Fintype V] in
/-- Evaluation of `hoppingOp t i j` on a Fock state `ψ`. -/
@[simp]
theorem hoppingOp_apply (t : V → V → ℝ) (i j : V) (ψ : FockSpace V N) :
    hoppingOp t i j ψ =
      (-t i j) • ∑ a : Fin N,
        (createOp i a (annihilateOp j a ψ) + createOp j a (annihilateOp i a ψ)) := by
  simp [hoppingOp_def]

/-- The `U = ∞` projected bond hopping operator `P_G T_{ij} P_G` forbidding double occupancy. -/
@[expose] noncomputable def projHoppingOp (t : V → V → ℝ) (i j : V) :
    Module.End ℝ (FockSpace V N) :=
  gutzwillerProj ∘ₗ hoppingOp t i j ∘ₗ gutzwillerProj

/-- Definitional expansion of `projHoppingOp`. -/
theorem projHoppingOp_def (t : V → V → ℝ) (i j : V) :
    projHoppingOp (N := N) t i j =
      gutzwillerProj ∘ₗ hoppingOp t i j ∘ₗ gutzwillerProj := rfl

/-- Total `U = ∞` kinetic hopping operator summed over undirected edges of `G`. -/
@[expose] noncomputable def totalHoppingOp (G : SimpleGraph V) (t : V → V → ℝ) :
    Module.End ℝ (FockSpace V N) :=
  ((1 / 2 : ℝ)) • ∑ i : V, ∑ j : V,
    @ite _ (G.Adj i j) (Classical.propDecidable _) (projHoppingOp t i j) 0

/-- Definitional expansion of `totalHoppingOp`. -/
theorem totalHoppingOp_def (G : SimpleGraph V) (t : V → V → ℝ) :
    (totalHoppingOp G t : Module.End ℝ (FockSpace V N)) =
      ((1 / 2 : ℝ)) • ∑ i : V, ∑ j : V,
        @ite _ (G.Adj i j) (Classical.propDecidable _) (projHoppingOp t i j) 0 := rfl

/-- On-site occupation profile `{n_i}_{i ∈ V}` of a Fock basis configuration `S`. -/
@[expose] def occProfile (S : Finset (V ×ₗ Fin N)) (i : V) : ℕ :=
  (S.filter (fun p ↦ (ofLex p).1 = i)).card

/-- Diagonal density-dependent interaction operator `V({n_i})` (Eq. (2)), acting on each Fock
basis vector `fockBasis S` as scalar multiplication by `Vpot (occProfile S)`. -/
@[expose] noncomputable def densityInteractionOp (Vpot : (V → ℕ) → ℝ) :
    Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ (fun S ↦ Vpot (occProfile S) • fockBasis S)

/-- Action of `densityInteractionOp Vpot` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem densityInteractionOp_fockBasis (Vpot : (V → ℕ) → ℝ) (S : Finset (V ×ₗ Fin N)) :
    densityInteractionOp Vpot (fockBasis S) = Vpot (occProfile S) • fockBasis S := by
  simp [densityInteractionOp]

/-- The full `U = ∞` Hubbard Hamiltonian `H = T + V({n_i})` on `FockSpace V N` (Eq. (1)). -/
@[expose] noncomputable def hubbardOp (G : SimpleGraph V) (params : HubbardParams G) :
    Module.End ℝ (FockSpace V N) :=
  totalHoppingOp G params.t + gutzwillerProj ∘ₗ densityInteractionOp params.Vpot ∘ₗ gutzwillerProj

/-- Definitional expansion of `hubbardOp`. -/
theorem hubbardOp_def (G : SimpleGraph V) (params : HubbardParams G) :
    (hubbardOp G params : Module.End ℝ (FockSpace V N)) =
      totalHoppingOp G params.t +
        gutzwillerProj ∘ₗ densityInteractionOp params.Vpot ∘ₗ gutzwillerProj := rfl

end HubbardOperators

/-! ### 2. Single-hole configurations, basis, and invariance under `H` -/

section SingleHoleBasis

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- A `U = ∞` single-hole configuration on `V` with `N` flavors, recording the partial occupation
`occ : V → Option (Fin N)` having a unique unoccupied hole site `h` (`occ h = none`). -/
@[ext]
structure SingleHoleState (V : Type*) (N : ℕ) where
  /-- Flavor at each site (`none` at the unique hole site, `some a` at occupied sites). -/
  occ : V → Option (Fin N)
  /-- Existence and uniqueness of the empty hole site. -/
  unique_hole : ∃! h : V, occ h = none

/-- The unique unoccupied hole site of a `SingleHoleState`. -/
noncomputable def SingleHoleState.hole (c : SingleHoleState V N) : V :=
  Classical.choose c.unique_hole

omit [Fintype V] [LinearOrder V] in
/-- The occupation at `c.hole` is `none`. -/
@[simp]
theorem SingleHoleState.occ_hole (c : SingleHoleState V N) : c.occ c.hole = none :=
  (Classical.choose_spec c.unique_hole).1

omit [Fintype V] [LinearOrder V] in
/-- Any site `i` with `c.occ i = none` equals `c.hole`. -/
theorem SingleHoleState.eq_hole_of_occ_eq_none (c : SingleHoleState V N) {i : V}
    (hi : c.occ i = none) : i = c.hole :=
  (Classical.choose_spec c.unique_hole).2 i hi

omit [Fintype V] [LinearOrder V] in
/-- Every site `i ≠ c.hole` is occupied (`c.occ i ≠ none`). -/
theorem SingleHoleState.occ_ne_none_of_ne (c : SingleHoleState V N) {i : V}
    (hi : i ≠ c.hole) : c.occ i ≠ none :=
  fun hnone ↦ hi (c.eq_hole_of_occ_eq_none hnone)

/-- Moving a fermion from site `j` (with `c.occ j = some a`) into the hole site `i = c.hole`
produces a new `SingleHoleState` with hole at `j` and flavor `a` at `i`. -/
noncomputable def SingleHoleState.hop (c : SingleHoleState V N) {i j : V}
    (hj : c.occ j ≠ none) (hi : c.hole = i) : SingleHoleState V N where
  occ k := if k = j then none else if k = i then c.occ j else c.occ k
  unique_hole := by
    refine ⟨j, by simp, fun k hk ↦ ?_⟩
    by_cases hkj : k = j
    · exact hkj
    · exfalso
      simp only [hkj, ↓reduceIte] at hk
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte] at hk
        exact hj hk
      · simp only [hki, ↓reduceIte] at hk
        exact hki ((c.eq_hole_of_occ_eq_none hk).trans hi)

omit [Fintype V] in
@[simp]
theorem SingleHoleState.occ_hop_self (c : SingleHoleState V N) {i j : V}
    (hj : c.occ j ≠ none) (hi : c.hole = i) :
    (c.hop hj hi).occ j = none := by
  simp [SingleHoleState.hop]

omit [Fintype V] in
@[simp]
theorem SingleHoleState.occ_hop_target (c : SingleHoleState V N) {i j : V}
    (hj : c.occ j ≠ none) (hi : c.hole = i) :
    (c.hop hj hi).occ i = c.occ j := by
  have hij : i ≠ j := by
    rintro rfl
    rw [← hi, c.occ_hole] at hj
    exact hj rfl
  simp [SingleHoleState.hop, hij]

omit [Fintype V] in
theorem SingleHoleState.occ_hop_of_ne (c : SingleHoleState V N) {i j k : V}
    (hj : c.occ j ≠ none) (hi : c.hole = i) (hki : k ≠ i) (hkj : k ≠ j) :
    (c.hop hj hi).occ k = c.occ k := by
  simp [SingleHoleState.hop, hki, hkj]

omit [Fintype V] in
@[simp]
theorem SingleHoleState.hole_hop (c : SingleHoleState V N) {i j : V}
    (hj : c.occ j ≠ none) (hi : c.hole = i) :
    (c.hop hj hi).hole = j :=
  ((c.hop hj hi).eq_hole_of_occ_eq_none (c.occ_hop_self hj hi)).symm

private lemma ofLex_modeIdx_fst {α : Type*} {M : ℕ} (i : α) (a : Fin M) :
    (ofLex (modeIdx i a)).1 = i := rfl

private lemma ofLex_modeIdx_snd {α : Type*} {M : ℕ} (i : α) (a : Fin M) :
    (ofLex (modeIdx i a)).2 = a := rfl

/-- The finite set of occupied mode indices `modeIdx i a` corresponding to `c`. -/
noncomputable def SingleHoleState.toModeSet (c : SingleHoleState V N) : Finset (V ×ₗ Fin N) :=
  Finset.univ.filter (fun p ↦ c.occ (ofLex p).1 = some (ofLex p).2)

omit [LinearOrder V] in
/-- Membership criterion for `c.toModeSet`. -/
@[simp]
theorem SingleHoleState.mem_toModeSet (c : SingleHoleState V N) (p : V ×ₗ Fin N) :
    p ∈ c.toModeSet ↔ c.occ (ofLex p).1 = some (ofLex p).2 := by
  simp [SingleHoleState.toModeSet]

/-- `c.toModeSet` satisfies `IsSingleHoleConfig`. -/
theorem SingleHoleState.isSingleHoleConfig_toModeSet (c : SingleHoleState V N) :
    IsSingleHoleConfig c.toModeSet := by
  classical
  refine ⟨fun i ↦ ?_, ?_⟩
  · cases hocc : c.occ i with
    | none =>
      have hemp : c.toModeSet.filter (fun p ↦ (ofLex p).1 = i) = ∅ := by
        ext p
        simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2
        rw [h2, hocc] at h1
        cases h1
      simp [hemp]
    | some a =>
      have hsub : c.toModeSet.filter (fun p ↦ (ofLex p).1 = i) ⊆ {modeIdx i a} := by
        intro p hp
        simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet] at hp
        have hpi : (ofLex p).1 = i := hp.2
        have hp1 : c.occ i = some (ofLex p).2 := hpi ▸ hp.1
        have hpa : (ofLex p).2 = a := Option.some.inj (hp1.symm.trans hocc)
        simp only [Finset.mem_singleton]
        exact ofLex_inj.mp (Prod.ext hpi hpa)
      exact (Finset.card_le_card hsub).trans (by simp)
  · have hbij : c.toModeSet.card = (Finset.univ.erase c.hole).card := by
      refine Finset.card_bij (fun p _ ↦ (ofLex p).1) ?_ ?_ ?_
      · intro p hp
        simp only [SingleHoleState.mem_toModeSet] at hp
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        rw [heq, c.occ_hole] at hp
        cases hp
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [SingleHoleState.mem_toModeSet] at hp₁ hp₂
        rw [heq] at hp₁
        have ha : (ofLex p₁).2 = (ofLex p₂).2 := Option.some.inj (hp₁.symm.trans hp₂)
        exact ofLex_inj.mp (Prod.ext heq ha)
      · intro i hi
        have hne : i ≠ c.hole := (Finset.mem_erase.mp hi).1
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hne)
        exact ⟨modeIdx i a, by simp [ofLex_modeIdx_fst, ofLex_modeIdx_snd, ha], rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c.hole⟩
    omega

/-- `toModeSet` of a hopped state `c.hop hj hi` equals
`insert (modeIdx i a) (c.toModeSet.erase (modeIdx j a))` when `c.occ j = some a`. -/
theorem SingleHoleState.toModeSet_hop (c : SingleHoleState V N) {i j : V} {a : Fin N}
    (hj : c.occ j = some a) (hi : c.hole = i) :
    (c.hop (hj ▸ Option.some_ne_none a) hi).toModeSet =
      insert (modeIdx i a) (c.toModeSet.erase (modeIdx j a)) := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    rw [← hi, c.occ_hole] at hj
    cases hj
  ext p
  simp only [SingleHoleState.mem_toModeSet, Finset.mem_insert, Finset.mem_erase,
    SingleHoleState.hop]
  by_cases hpj : (ofLex p).1 = j
  · have hp_ne_i : p ≠ modeIdx i a := fun heq ↦
      hij.symm (hpj.symm.trans (congr_arg (fun q ↦ (ofLex q).1) heq))
    simp only [hpj, ↓reduceIte, hp_ne_i, false_or, hj]
    refine ⟨fun h ↦ (by cases h), ?_⟩
    rintro ⟨hne, hocc⟩
    exact False.elim (hne (ofLex_inj.mp (Prod.ext hpj (Option.some.inj hocc.symm))))
  · by_cases hpi : (ofLex p).1 = i
    · have hij' : ¬ (i = j) := hij
      simp only [hpi, hij', hj, ↓reduceIte]
      refine ⟨fun h ↦ Or.inl (ofLex_inj.mp (Prod.ext hpi (Option.some.inj h.symm))), fun hor ↦ ?_⟩
      rcases hor with rfl | hmem
      · rfl
      · have h1 := hmem.2
        rw [← hi, c.occ_hole] at h1
        cases h1
    · have hp_ne_i : p ≠ modeIdx i a := fun heq ↦
        hpi (congr_arg (fun q ↦ (ofLex q).1) heq)
      have hp_ne_j : p ≠ modeIdx j a := fun heq ↦
        hpj (congr_arg (fun q ↦ (ofLex q).1) heq)
      simp [hpj, hpi, hp_ne_i, hp_ne_j]

omit [LinearOrder V] in
/-- `SingleHoleState.toModeSet` is injective. -/
theorem SingleHoleState.toModeSet_injective :
    Function.Injective (SingleHoleState.toModeSet (V := V) (N := N)) := by
  intro c₁ c₂ hset
  ext i a
  have hiff : modeIdx i a ∈ c₁.toModeSet ↔ modeIdx i a ∈ c₂.toModeSet := by rw [hset]
  simpa [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd] using hiff

/-- Every `S : Finset (V ×ₗ Fin N)` satisfying `IsSingleHoleConfig S` arises as `c.toModeSet` for
a unique `c : SingleHoleState V N`. -/
theorem existsUnique_singleHoleState_of_isSingleHoleConfig {S : Finset (V ×ₗ Fin N)}
    (hS : IsSingleHoleConfig S) :
    ∃! c : SingleHoleState V N, c.toModeSet = S := by
  classical
  let occ : V → Option (Fin N) := fun i ↦
    if h : (S.filter (fun p ↦ (ofLex p).1 = i)).Nonempty then
      some (ofLex h.choose).2
    else none
  have hocc_some : ∀ i a, occ i = some a ↔ modeIdx i a ∈ S := by
    intro i a
    simp only [occ]
    split_ifs with hne
    · simp only [Option.some.injEq]
      refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
      · have hi : (ofLex hne.choose).1 = i := (Finset.mem_filter.mp hne.choose_spec).2
        have hmem := (Finset.mem_filter.mp hne.choose_spec).1
        have heq : modeIdx i a = hne.choose := ofLex_inj.mp (Prod.ext hi.symm h.symm)
        rwa [heq]
      · have hle := hS.1 i
        have h1 : hne.choose ∈ S.filter (fun p ↦ (ofLex p).1 = i) := hne.choose_spec
        have h2 : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
          Finset.mem_filter.mpr ⟨hmem, rfl⟩
        have heq := Finset.card_le_one.mp hle _ h1 _ h2
        exact congr_arg (fun p ↦ (ofLex p).2) heq
    · simp only [false_iff]
      intro hmem
      exact hne ⟨modeIdx i a, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  have hocc_none : ∀ i, occ i = none ↔ i ∉ S.image (fun p ↦ (ofLex p).1) := by
    intro i
    simp only [occ, dite_eq_right_iff, reduceCtorEq, imp_false, Finset.not_nonempty_iff_eq_empty,
      Finset.filter_eq_empty_iff, Finset.mem_image, not_exists, not_and]
  have himg_card : (S.image (fun p ↦ (ofLex p).1)).card = S.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    have h1 : p₁ ∈ S.filter (fun p ↦ (ofLex p).1 = (ofLex p₁).1) :=
      Finset.mem_filter.mpr ⟨hp₁, rfl⟩
    have h2 : p₂ ∈ S.filter (fun p ↦ (ofLex p).1 = (ofLex p₁).1) :=
      Finset.mem_filter.mpr ⟨hp₂, heq.symm⟩
    exact Finset.card_le_one.mp (hS.1 _) _ h1 _ h2
  have hcomp_card : (Finset.univ \ S.image (fun p ↦ (ofLex p).1)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      himg_card, ← hS.2]
    omega
  obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp hcomp_card
  have huniq : ∃! h : V, occ h = none := by
    refine ⟨h₀, ?_, ?_⟩
    · dsimp only
      rw [hocc_none]
      have hmem : h₀ ∈ Finset.univ \ S.image (fun p ↦ (ofLex p).1) :=
        hh₀ ▸ Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp hmem).2
    · intro h hh
      rw [hocc_none] at hh
      have hmem : h ∈ Finset.univ \ S.image (fun p ↦ (ofLex p).1) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩
      rw [hh₀, Finset.mem_singleton] at hmem
      exact hmem
  let c : SingleHoleState V N := ⟨occ, huniq⟩
  have hc_set : c.toModeSet = S := by
    ext p
    rw [SingleHoleState.mem_toModeSet]
    exact hocc_some (ofLex p).1 (ofLex p).2
  exact ⟨c, hc_set, fun c' hc' ↦ SingleHoleState.toModeSet_injective (hc'.trans hc_set.symm)⟩

/-- Action of `gutzwillerProj (createOp i a (annihilateOp j a (fockBasis c.toModeSet)))` for
`i ≠ j`: moves flavor `a` from `j` to `i` when `c.occ j = some a` and `c.hole = i`, and vanishes
otherwise (since double occupancy at `i` is projected out by `gutzwillerProj`). -/
theorem proj_create_annihilate_singleHole (c : SingleHoleState V N) {i j : V} (hij : i ≠ j)
    (a : Fin N) :
    gutzwillerProj (createOp i a (annihilateOp j a (fockBasis c.toModeSet))) =
      if hj : c.occ j = some a ∧ c.hole = i then
        ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx j a)).card +
          ((c.toModeSet.erase (modeIdx j a)).filter (· < modeIdx i a)).card)) •
          fockBasis (c.hop (hj.1 ▸ Option.some_ne_none a) hj.2).toModeSet
      else 0 := by
  classical
  rw [annihilateOp_fockBasis]
  by_cases hmem_j : modeIdx j a ∈ c.toModeSet
  · have hocc_j : c.occ j = some a := by
      simpa [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd] using hmem_j
    simp only [hmem_j, ↓reduceIte, map_smul, createOp_fockBasis]
    by_cases hhole : c.hole = i
    · have hnot_i : modeIdx i a ∉ c.toModeSet.erase (modeIdx j a) := by
        simp only [Finset.mem_erase, SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst,
          ofLex_modeIdx_snd, not_and]
        intro _ hocc_i
        rw [← hhole, c.occ_hole] at hocc_i
        cases hocc_i
      have hcond : c.occ j = some a ∧ c.hole = i := ⟨hocc_j, hhole⟩
      have hset_eq : insert (modeIdx i a) (c.toModeSet.erase (modeIdx j a)) =
          (c.hop (hocc_j ▸ Option.some_ne_none a) hhole).toModeSet :=
        (c.toModeSet_hop hocc_j hhole).symm
      have hsingle : IsSingleOccupancy
          (c.hop (hocc_j ▸ Option.some_ne_none a) hhole).toModeSet :=
        (c.hop (hocc_j ▸ Option.some_ne_none a) hhole).isSingleHoleConfig_toModeSet.1
      rw [ite_eq_right hnot_i, dite_eq_left hcond, map_smul, hset_eq, gutzwillerProj_fockBasis,
        ite_eq_left hsingle, smul_smul, pow_add]
    · have hcond : ¬ (c.occ j = some a ∧ c.hole = i) := fun h ↦ hhole h.2
      rw [dite_eq_right hcond]
      by_cases hmem_i : modeIdx i a ∈ c.toModeSet.erase (modeIdx j a)
      · simp [hmem_i]
      · simp only [hmem_i, ↓reduceIte, map_smul, gutzwillerProj_fockBasis]
        have hi_ne_hole : i ≠ c.hole := fun heq ↦ hhole heq.symm
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hi_ne_hole)
        have hnot_occ : ¬ IsSingleOccupancy
            (insert (modeIdx i a) (c.toModeSet.erase (modeIdx j a))) := by
          intro hocc
          have hle := hocc i
          have hmem1 : modeIdx i a ∈
              (insert (modeIdx i a) (c.toModeSet.erase (modeIdx j a))).filter
                (fun p ↦ (ofLex p).1 = i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
          have hmem2 : modeIdx i b ∈
              (insert (modeIdx i a) (c.toModeSet.erase (modeIdx j a))).filter
                (fun p ↦ (ofLex p).1 = i) := by
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩), rfl⟩
            · intro heq
              exact hij (congr_arg (fun p ↦ (ofLex p).1) heq)
            · simp [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hb]
          have heq := Finset.card_le_one.mp hle _ hmem1 _ hmem2
          have hab : a = b := congr_arg (fun p ↦ (ofLex p).2) heq
          apply hmem_i
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq'
            exact hij (congr_arg (fun p ↦ (ofLex p).1) heq')
          · simp [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hb, hab]
        rw [ite_eq_right hnot_occ]
        simp
  · have hcond : ¬ (c.occ j = some a ∧ c.hole = i) := by
      rintro ⟨hj, _⟩
      exact hmem_j (by simp [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst,
        ofLex_modeIdx_snd, hj])
    simp [hmem_j, hcond]

/-- Evaluation of `projHoppingOp t i j (fockBasis c.toModeSet)` when `i ≠ j`: moves the hole
from `c.hole` to the adjacent endpoint if `c.hole ∈ {i, j}`, and vanishes otherwise. -/
theorem projHoppingOp_fockBasis_singleHole (t : V → V → ℝ) {i j : V} (hij : i ≠ j)
    (c : SingleHoleState V N) :
    projHoppingOp t i j (fockBasis c.toModeSet) =
      if h : c.hole = i then
        let a := (c.occ j).get (Option.isSome_iff_ne_none.mpr (c.occ_ne_none_of_ne (h ▸ hij.symm)))
        ((-t i j) * ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx j a)).card +
          ((c.toModeSet.erase (modeIdx j a)).filter (· < modeIdx i a)).card))) •
          fockBasis (c.hop (c.occ_ne_none_of_ne (h ▸ hij.symm)) h).toModeSet
      else if h' : c.hole = j then
        let a := (c.occ i).get (Option.isSome_iff_ne_none.mpr (c.occ_ne_none_of_ne (h' ▸ hij)))
        ((-t i j) * ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx i a)).card +
          ((c.toModeSet.erase (modeIdx i a)).filter (· < modeIdx j a)).card))) •
          fockBasis (c.hop (c.occ_ne_none_of_ne (h' ▸ hij)) h').toModeSet
      else 0 := by
  classical
  have hsingle : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  dsimp only [projHoppingOp, LinearMap.comp_apply]
  rw [gutzwillerProj_fockBasis, ite_eq_left hsingle, hoppingOp_apply, map_smul, map_sum]
  simp_rw [map_add]
  by_cases hhole_i : c.hole = i
  · rw [dite_eq_left hhole_i]
    have hj_ne : c.occ j ≠ none := c.occ_ne_none_of_ne (hhole_i ▸ hij.symm)
    set a₀ := (c.occ j).get (Option.isSome_iff_ne_none.mpr hj_ne)
    have hocc_j : c.occ j = some a₀ := (Option.some_get (Option.isSome_iff_ne_none.mpr hj_ne)).symm
    have hsum : (∑ a : Fin N,
        (gutzwillerProj (createOp i a (annihilateOp j a (fockBasis c.toModeSet))) +
         gutzwillerProj (createOp j a (annihilateOp i a (fockBasis c.toModeSet))))) =
        ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx j a₀)).card +
          ((c.toModeSet.erase (modeIdx j a₀)).filter (· < modeIdx i a₀)).card)) •
          fockBasis (c.hop hj_ne hhole_i).toModeSet := by
      rw [Finset.sum_eq_single a₀]
      · rw [proj_create_annihilate_singleHole c hij a₀,
          proj_create_annihilate_singleHole c hij.symm a₀]
        have hcond1 : c.occ j = some a₀ ∧ c.hole = i := ⟨hocc_j, hhole_i⟩
        have hcond2 : ¬ (c.occ i = some a₀ ∧ c.hole = j) := fun h ↦ hij (hhole_i.symm.trans h.2)
        rw [dite_eq_left hcond1, dite_eq_right hcond2, add_zero]
      · intro a _ ha_ne
        rw [proj_create_annihilate_singleHole c hij a,
          proj_create_annihilate_singleHole c hij.symm a]
        have hcond1 : ¬ (c.occ j = some a ∧ c.hole = i) := by
          rintro ⟨hj, _⟩
          rw [hocc_j] at hj
          exact ha_ne (Option.some.inj hj.symm)
        have hcond2 : ¬ (c.occ i = some a ∧ c.hole = j) := fun h ↦ hij (hhole_i.symm.trans h.2)
        rw [dite_eq_right hcond1, dite_eq_right hcond2, add_zero]
      · intro hnot
        exact absurd (Finset.mem_univ a₀) hnot
    rw [hsum, smul_smul]
  · rw [dite_eq_right hhole_i]
    by_cases hhole_j : c.hole = j
    · rw [dite_eq_left hhole_j]
      have hi_ne : c.occ i ≠ none := c.occ_ne_none_of_ne (hhole_j ▸ hij)
      set a₀ := (c.occ i).get (Option.isSome_iff_ne_none.mpr hi_ne)
      have hocc_i : c.occ i = some a₀ :=
        (Option.some_get (Option.isSome_iff_ne_none.mpr hi_ne)).symm
      have hsum : (∑ a : Fin N,
          (gutzwillerProj (createOp i a (annihilateOp j a (fockBasis c.toModeSet))) +
           gutzwillerProj (createOp j a (annihilateOp i a (fockBasis c.toModeSet))))) =
          ((-1 : ℝ) ^ ((c.toModeSet.filter (· < modeIdx i a₀)).card +
            ((c.toModeSet.erase (modeIdx i a₀)).filter (· < modeIdx j a₀)).card)) •
            fockBasis (c.hop hi_ne hhole_j).toModeSet := by
        rw [Finset.sum_eq_single a₀]
        · rw [proj_create_annihilate_singleHole c hij a₀,
            proj_create_annihilate_singleHole c hij.symm a₀]
          have hcond1 : ¬ (c.occ j = some a₀ ∧ c.hole = i) := fun h ↦ hhole_i h.2
          have hcond2 : c.occ i = some a₀ ∧ c.hole = j := ⟨hocc_i, hhole_j⟩
          rw [dite_eq_right hcond1, dite_eq_left hcond2, zero_add]
        · intro a _ ha_ne
          rw [proj_create_annihilate_singleHole c hij a,
            proj_create_annihilate_singleHole c hij.symm a]
          have hcond1 : ¬ (c.occ j = some a ∧ c.hole = i) := fun h ↦ hhole_i h.2
          have hcond2 : ¬ (c.occ i = some a ∧ c.hole = j) := by
            rintro ⟨hi, _⟩
            rw [hocc_i] at hi
            exact ha_ne (Option.some.inj hi.symm)
          rw [dite_eq_right hcond1, dite_eq_right hcond2, add_zero]
        · intro hnot
          exact absurd (Finset.mem_univ a₀) hnot
      rw [hsum, smul_smul]
    · rw [dite_eq_right hhole_j]
      have hsum : (∑ a : Fin N,
          (gutzwillerProj (createOp i a (annihilateOp j a (fockBasis c.toModeSet))) +
           gutzwillerProj (createOp j a (annihilateOp i a (fockBasis c.toModeSet))))) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [proj_create_annihilate_singleHole c hij a,
          proj_create_annihilate_singleHole c hij.symm a]
        have hcond1 : ¬ (c.occ j = some a ∧ c.hole = i) := fun h ↦ hhole_i h.2
        have hcond2 : ¬ (c.occ i = some a ∧ c.hole = j) := fun h ↦ hhole_j h.2
        rw [dite_eq_right hcond1, dite_eq_right hcond2, add_zero]
      rw [hsum, smul_zero]

/-- `hubbardOp G params` maps `SingleHoleSubspace` into `SingleHoleSubspace`. -/
theorem hubbardOp_mem_singleHoleSubspace (G : SimpleGraph V) (params : HubbardParams G)
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    hubbardOp G params ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  classical
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  have hsingle : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  rw [hubbardOp_def, LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ ?_
  · rw [totalHoppingOp_def, LinearMap.smul_apply]
    simp only [LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
    split_ifs with hadj
    · have hij : i ≠ j := G.ne_of_adj hadj
      rw [projHoppingOp_fockBasis_singleHole params.t hij c]
      split_ifs with h1 h2
      · exact Submodule.smul_mem _ _
          (fockBasis_mem_singleHoleSubspace (c.hop _ h1).isSingleHoleConfig_toModeSet)
      · exact Submodule.smul_mem _ _
          (fockBasis_mem_singleHoleSubspace (c.hop _ h2).isSingleHoleConfig_toModeSet)
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · dsimp only [LinearMap.comp_apply]
    rw [gutzwillerProj_fockBasis, ite_eq_left hsingle,
      densityInteractionOp_fockBasis, map_smul, gutzwillerProj_fockBasis,
      ite_eq_left hsingle]
    exact Submodule.smul_mem _ _ (fockBasis_mem_singleHoleSubspace c.isSingleHoleConfig_toModeSet)

/-- The `U = ∞` Hubbard Hamiltonian restricted to `SingleHoleSubspace`. -/
@[expose] noncomputable def hubbardSingleHoleOp (G : SimpleGraph V) (params : HubbardParams G) :
    Module.End ℝ (SingleHoleSubspace (V := V) (N := N)) :=
  (hubbardOp G params).restrict (fun _ hψ ↦ hubbardOp_mem_singleHoleSubspace G params hψ)

end SingleHoleBasis

/-! ### 3. Signed permutation basis states `|σ⟩` and hopping matrix elements -/

section SignedPermBasis

variable {V : Type*} [LinearOrder V] {N : ℕ}

/-- Sign prefactor `(-1)^i · sgn(σ)` in Eqs. (4) and (13), where `i = σ⁻¹(0)` is the hole index
in `Fin (M + 1)`. -/
@[expose] noncomputable def permSignFactor {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) : ℝ :=
  ((-1 : ℝ) ^ ((σ.symm 0 : Fin (M + 1)) : ℕ)) * (Equiv.Perm.sign σ : ℝ)

/-- Definitional expansion of `permSignFactor`. -/
theorem permSignFactor_def {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    permSignFactor σ =
      ((-1 : ℝ) ^ ((σ.symm 0 : Fin (M + 1)) : ℕ)) * (Equiv.Perm.sign σ : ℝ) := rfl

/-- When the hole moves from `j = τ⁻¹(0)` to `i` via `σ = τ * Equiv.swap i j` (`i ≠ j`), the
sign prefactor satisfies `permSignFactor σ = (-1)^(i + j - 1) * permSignFactor τ`. -/
theorem permSignFactor_mul_swap {M : ℕ} (τ : Equiv.Perm (Fin (M + 1))) {i j : Fin (M + 1)}
    (hij : i ≠ j) (hj : τ j = 0) :
    permSignFactor (τ * Equiv.swap i j) =
      ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) - 1)) * permSignFactor τ := by
  have hsymm_τ : τ.symm 0 = j := τ.symm_apply_eq.mpr hj.symm
  have hsymm_σ : (τ * Equiv.swap i j).symm 0 = i :=
    (Equiv.symm_apply_eq _).mpr (by simp [hj])
  have hsign_σ : Equiv.Perm.sign (τ * Equiv.swap i j) = - Equiv.Perm.sign τ := by
    rw [map_mul, Equiv.Perm.sign_swap hij, mul_neg_one]
  rw [permSignFactor_def, permSignFactor_def, hsymm_σ, hsymm_τ, hsign_σ, Units.val_neg,
    Int.cast_neg]
  have hpow : ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) - 1)) * ((-1 : ℝ) ^ (j : ℕ)) =
      - ((-1 : ℝ) ^ (i : ℕ)) := by
    rw [← pow_add]
    by_cases hj0 : (j : ℕ) = 0
    · have hi_pos : 1 ≤ (i : ℕ) :=
        Nat.pos_of_ne_zero (fun hi0 ↦ hij (Fin.ext (hi0.trans hj0.symm)))
      have hexp : (i : ℕ) + (j : ℕ) - 1 + (j : ℕ) = (i : ℕ) - 1 := by omega
      rw [hexp]
      conv_rhs => rw [show (i : ℕ) = ((i : ℕ) - 1) + 1 by omega, pow_succ]
      ring
    · have hexp : (i : ℕ) + (j : ℕ) - 1 + (j : ℕ) = ((i : ℕ) + 1) + 2 * ((j : ℕ) - 1) := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_succ]
      ring
  calc
    ((-1 : ℝ) ^ (i : ℕ)) * -(Equiv.Perm.sign τ : ℝ)
        = (- ((-1 : ℝ) ^ (i : ℕ))) * (Equiv.Perm.sign τ : ℝ) := by ring
    _ = (((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) - 1)) * ((-1 : ℝ) ^ (j : ℕ))) *
          (Equiv.Perm.sign τ : ℝ) := by rw [hpow]
    _ = ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) - 1)) *
          (((-1 : ℝ) ^ (j : ℕ)) * (Equiv.Perm.sign τ : ℝ)) := by ring

/-- Single-hole configuration associated with a site numbering `e : Fin (M + 1) ≃o V`, a flavor
assignment `flavor : Fin M → Fin N` on particle labels `1, ..., M`, and a permutation
`σ : Equiv.Perm (Fin (M + 1))` (where `σ k = 0` places the hole at `e k`, and `σ k = m.succ`
places flavor `flavor m` at `e k`). -/
noncomputable def permSingleHoleState {M : ℕ} (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N)
    (σ : Equiv.Perm (Fin (M + 1))) : SingleHoleState V N where
  occ v := Fin.cases none (fun m ↦ some (flavor m)) (σ (e.symm v))
  unique_hole := by
    refine ⟨e (σ.symm 0), by simp, fun v hv ↦ ?_⟩
    dsimp only at hv
    cases hval : σ (e.symm v) using Fin.cases with
    | zero =>
      have heq : e.symm v = σ.symm 0 := ((Equiv.symm_apply_eq σ).mpr hval.symm).symm
      exact e.symm.injective (by simpa using heq)
    | succ m =>
      rw [hval] at hv
      simp at hv

@[simp]
theorem permSingleHoleState_occ {M : ℕ} (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N)
    (σ : Equiv.Perm (Fin (M + 1))) (v : V) :
    (permSingleHoleState e flavor σ).occ v =
      Fin.cases none (fun m ↦ some (flavor m)) (σ (e.symm v)) := by
  simp [permSingleHoleState]

theorem permSingleHoleState_occ_apply {M : ℕ} (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N)
    (σ : Equiv.Perm (Fin (M + 1))) (k : Fin (M + 1)) :
    (permSingleHoleState e flavor σ).occ (e k) =
      Fin.cases none (fun m ↦ some (flavor m)) (σ k) := by
  simp

@[simp]
theorem permSingleHoleState_hole {M : ℕ} (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N)
    (σ : Equiv.Perm (Fin (M + 1))) :
    (permSingleHoleState e flavor σ).hole = e (σ.symm 0) :=
  ((permSingleHoleState e flavor σ).eq_hole_of_occ_eq_none (by simp [permSingleHoleState])).symm

/-- Signed permutation basis state `|σ⟩ = (-1)^i sgn(σ) fockBasis S_σ` (Eqs. (4) and (13)). -/
@[expose] noncomputable def signedPermState [Fintype V] {M : ℕ} (e : Fin (M + 1) ≃o V)
    (flavor : Fin M → Fin N) (σ : Equiv.Perm (Fin (M + 1))) : FockSpace V N :=
  permSignFactor σ • fockBasis (permSingleHoleState e flavor σ).toModeSet

/-- Definitional expansion of `signedPermState`. -/
theorem signedPermState_def [Fintype V] {M : ℕ} (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N)
    (σ : Equiv.Perm (Fin (M + 1))) :
    signedPermState e flavor σ =
      permSignFactor σ • fockBasis (permSingleHoleState e flavor σ).toModeSet := rfl

/-- `signedPermState e flavor σ` lies in `SingleHoleSubspace`. -/
theorem signedPermState_mem_singleHoleSubspace [Fintype V] {M : ℕ} (e : Fin (M + 1) ≃o V)
    (flavor : Fin M → Fin N) (σ : Equiv.Perm (Fin (M + 1))) :
    signedPermState e flavor σ ∈ SingleHoleSubspace (V := V) (N := N) :=
  Submodule.smul_mem _ _
    (fockBasis_mem_singleHoleSubspace (permSingleHoleState e flavor σ).isSingleHoleConfig_toModeSet)

private lemma filter_lt_fin_card {M : ℕ} (i : Fin (M + 1)) :
    (Finset.univ.filter (fun k : Fin (M + 1) ↦ k < i)).card = (i : ℕ) := by
  rw [← Finset.card_range (i : ℕ)]
  refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
    exact Finset.mem_range.mpr hk
  · intro _ _ _ _ heq
    exact Fin.ext heq
  · intro n hn
    rw [Finset.mem_range] at hn
    refine ⟨⟨n, Nat.lt_trans hn i.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hn

/-- **Hopping matrix element on signed permutation states (Eq. (7))**: when `τ` has the hole at
site `e j` (`τ j = 0`) and site `e i` (`i ≠ j`) is occupied (`τ i = m.succ`), applying
`projHoppingOp t (e i) (e j)` to `|τ⟩` produces `(-t (e i) (e j)) • |τ * Equiv.swap i j⟩`. -/
theorem projHoppingOp_signedPermState_of_hole [Fintype V] {M : ℕ} (t : V → V → ℝ)
    (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N) (τ : Equiv.Perm (Fin (M + 1)))
    {i j : Fin (M + 1)} (hij : i ≠ j) (hj : τ j = 0) :
    projHoppingOp t (e i) (e j) (signedPermState e flavor τ) =
      (-t (e i) (e j)) • signedPermState e flavor (τ * Equiv.swap i j) := by
  classical
  set c := permSingleHoleState e flavor τ
  have heij : e i ≠ e j := fun h ↦ hij (e.injective h)
  have hhole_j : c.hole = e j := by
    rw [permSingleHoleState_hole, τ.symm_apply_eq.mpr hj.symm]
  have hnot_i : e i ≠ c.hole := hhole_j ▸ heij
  have hi_ne : c.occ (e i) ≠ none := c.occ_ne_none_of_ne hnot_i
  obtain ⟨m, hm⟩ : ∃ m : Fin M, τ i = m.succ := by
    cases hval : τ i using Fin.cases with
    | zero =>
      exfalso
      exact hij ((τ.symm_apply_eq.mpr hval.symm).symm.trans (τ.symm_apply_eq.mpr hj.symm))
    | succ m => exact ⟨m, rfl⟩
  have hocc_i : c.occ (e i) = some (flavor m) := by
    simp [c, permSingleHoleState, hm]
  rw [signedPermState_def, map_smul, projHoppingOp_fockBasis_singleHole t heij c]
  have hnot_hole_i : ¬ (c.hole = e i) := fun h ↦ heij (h.symm.trans hhole_j)
  rw [dite_eq_right hnot_hole_i, dite_eq_left hhole_j]
  dsimp only
  have ha_eq : (c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne) = flavor m :=
    Option.some.inj ((Option.some_get (Option.isSome_iff_ne_none.mpr hi_ne)).trans hocc_i)
  have hhop_eq : c.hop hi_ne hhole_j = permSingleHoleState e flavor (τ * Equiv.swap i j) := by
    ext v
    by_cases hvi : v = e i
    · subst hvi
      rw [SingleHoleState.occ_hop_self c hi_ne hhole_j]
      simp [permSingleHoleState, hj]
    · by_cases hvj : v = e j
      · subst hvj
        rw [SingleHoleState.occ_hop_target c hi_ne hhole_j, hocc_i]
        simp [permSingleHoleState, hm]
      · rw [SingleHoleState.occ_hop_of_ne c hi_ne hhole_j hvj hvi]
        have h1 : e.symm v ≠ i := fun h ↦ hvi (e.symm.injective (by simpa using h))
        have h2 : e.symm v ≠ j := fun h ↦ hvj (e.symm.injective (by simpa using h))
        simp [c, permSingleHoleState, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcount :
      (c.toModeSet.filter (· < modeIdx (e i)
        ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)))).card +
        ((c.toModeSet.erase (modeIdx (e i)
          ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)))).filter
          (· < modeIdx (e j)
            ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)))).card =
      (i : ℕ) + (j : ℕ) - 1 := by
    have h1 : (c.toModeSet.filter (· < modeIdx (e i)
        ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)))).card =
        (Finset.univ.filter (fun k : Fin (M + 1) ↦ k ≠ j ∧ k < i)).card := by
      refine Finset.card_bij (fun p _ ↦ e.symm (ofLex p).1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.mem_univ,
          true_and] at hp ⊢
        refine ⟨fun heq ↦ ?_, ?_⟩
        · have hv : (ofLex p).1 = e j := e.symm.injective (by simpa using heq)
          rw [hv, ← hhole_j, c.occ_hole] at hp
          cases hp.1
        · have hlt : (ofLex p).1 < e i := by
            have hlex := Prod.Lex.toLex_lt_toLex.mp
              (show toLex ((ofLex p).1, (ofLex p).2) < toLex (e i,
                (c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)) from hp.2)
            rcases hlex with hlt | ⟨heq, _⟩
            · exact hlt
            · exfalso
              have hv : (ofLex p).1 = e i := heq
              have hocc_p : c.occ (e i) = some (ofLex p).2 := hv ▸ hp.1
              rw [hocc_i] at hocc_p
              have hb : (ofLex p).2 = flavor m := Option.some.inj hocc_p.symm
              have hp_eq : p = modeIdx (e i)
                  ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)) :=
                ofLex_inj.mp (Prod.ext heq (hb.trans ha_eq.symm))
              exact lt_irrefl _ (hp_eq ▸ hp.2)
          exact e.lt_iff_lt.mp (by simpa using hlt)
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet] at hp₁ hp₂
        have hv : (ofLex p₁).1 = (ofLex p₂).1 := e.symm.injective heq
        rw [hv] at hp₁
        have hb : (ofLex p₁).2 = (ofLex p₂).2 := Option.some.inj (hp₁.1.symm.trans hp₂.1)
        exact ofLex_inj.mp (Prod.ext hv hb)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkne : e k ≠ c.hole := by
          rw [hhole_j]
          exact fun h ↦ hk.1 (e.injective h)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hkne)
        refine ⟨modeIdx (e k) b, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          by simp [ofLex_modeIdx_fst]⟩
        · simp [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hb]
        · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (e.lt_iff_lt.mpr hk.2))
    have h2 : ((c.toModeSet.erase (modeIdx (e i)
        ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)))).filter
        (· < modeIdx (e j)
          ((c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)))).card =
        (Finset.univ.filter (fun k : Fin (M + 1) ↦ k ≠ i ∧ k ≠ j ∧ k < j)).card := by
      refine Finset.card_bij (fun p _ ↦ e.symm (ofLex p).1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_erase, SingleHoleState.mem_toModeSet,
          Finset.mem_univ, true_and] at hp ⊢
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, ?_⟩
        · have hv : (ofLex p).1 = e i := e.symm.injective (by simpa using heq)
          have hocc_p : c.occ (e i) = some (ofLex p).2 := hv ▸ hp.1.2
          rw [hocc_i] at hocc_p
          have hb : (ofLex p).2 = flavor m := Option.some.inj hocc_p.symm
          exact hp.1.1 (ofLex_inj.mp (Prod.ext hv (hb.trans ha_eq.symm)))
        · have hv : (ofLex p).1 = e j := e.symm.injective (by simpa using heq)
          have hocc_p : c.occ (e j) = some (ofLex p).2 := hv ▸ hp.1.2
          rw [← hhole_j, c.occ_hole] at hocc_p
          cases hocc_p
        · have hlt : (ofLex p).1 < e j := by
            have hlex := Prod.Lex.toLex_lt_toLex.mp
              (show toLex ((ofLex p).1, (ofLex p).2) < toLex (e j,
                (c.occ (e i)).get (Option.isSome_iff_ne_none.mpr hi_ne)) from hp.2)
            rcases hlex with hlt | ⟨heq, _⟩
            · exact hlt
            · exfalso
              have hv : (ofLex p).1 = e j := heq
              have hocc_p : c.occ (e j) = some (ofLex p).2 := hv ▸ hp.1.2
              rw [← hhole_j, c.occ_hole] at hocc_p
              cases hocc_p
          exact e.lt_iff_lt.mp (by simpa using hlt)
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_erase, SingleHoleState.mem_toModeSet] at hp₁ hp₂
        have hv : (ofLex p₁).1 = (ofLex p₂).1 := e.symm.injective heq
        rw [hv] at hp₁
        have hb : (ofLex p₁).2 = (ofLex p₂).2 := Option.some.inj (hp₁.1.2.symm.trans hp₂.1.2)
        exact ofLex_inj.mp (Prod.ext hv hb)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hkne : e k ≠ c.hole := by
          rw [hhole_j]
          exact fun h ↦ hk.2.1 (e.injective h)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne hkne)
        refine ⟨modeIdx (e k) b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩,
          by simp [ofLex_modeIdx_fst]⟩
        · intro heq
          exact hk.1 (e.injective (congr_arg (fun p ↦ (ofLex p).1) heq))
        · simp [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hb]
        · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (e.lt_iff_lt.mpr hk.2.2))
    have hc1 : (Finset.univ.filter (fun k : Fin (M + 1) ↦ k ≠ j ∧ k < i)).card =
        if (j : ℕ) < (i : ℕ) then (i : ℕ) - 1 else (i : ℕ) := by
      have hset : Finset.univ.filter (fun k : Fin (M + 1) ↦ k ≠ j ∧ k < i) =
          (Finset.univ.filter (fun k : Fin (M + 1) ↦ k < i)).erase j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [hset]
      by_cases hji : (j : ℕ) < (i : ℕ)
      · have hjmem : j ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ k < i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
        rw [ite_eq_left hji, Finset.card_erase_of_mem hjmem, filter_lt_fin_card]
      · have hjnot : j ∉ Finset.univ.filter (fun k : Fin (M + 1) ↦ k < i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hji
        rw [ite_eq_right hji, Finset.erase_eq_of_notMem hjnot, filter_lt_fin_card]
    have hc2 : (Finset.univ.filter (fun k : Fin (M + 1) ↦ k ≠ i ∧ k ≠ j ∧ k < j)).card =
        if (i : ℕ) < (j : ℕ) then (j : ℕ) - 1 else (j : ℕ) := by
      have hset : Finset.univ.filter (fun k : Fin (M + 1) ↦ k ≠ i ∧ k ≠ j ∧ k < j) =
          (Finset.univ.filter (fun k : Fin (M + 1) ↦ k < j)).erase i := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        refine ⟨fun ⟨hki, _, hkj⟩ ↦ ⟨hki, hkj⟩, fun ⟨hki, hkj⟩ ↦ ⟨hki, ne_of_lt hkj, hkj⟩⟩
      rw [hset]
      by_cases hij_lt : (i : ℕ) < (j : ℕ)
      · have himem : i ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ k < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt⟩
        rw [ite_eq_left hij_lt, Finset.card_erase_of_mem himem, filter_lt_fin_card]
      · have hinot : i ∉ Finset.univ.filter (fun k : Fin (M + 1) ↦ k < j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hij_lt
        rw [ite_eq_right hij_lt, Finset.erase_eq_of_notMem hinot, filter_lt_fin_card]
    rw [h1, h2, hc1, hc2]
    have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    split_ifs <;> omega
  rw [hcount, hhop_eq, signedPermState_def, smul_smul, smul_smul,
    permSignFactor_mul_swap τ hij hj]
  congr 1
  ring

end SignedPermBasis

end Papers.arxiv_2307_09500
