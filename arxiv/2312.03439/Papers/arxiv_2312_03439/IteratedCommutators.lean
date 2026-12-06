module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Papers.arxiv_2312_03439.IteratedCommutatorsNeg
public import Papers.arxiv_2312_03439.IteratedCommutatorsPos
public import Papers.arxiv_2312_03439.StructureTables

/-!
# Iterated Commutators in Chevalley Groups and Type-$F_4$ Specializations

This module unifies and re-exports the positive-root and negative-root right-normed iterated
commutator formulas from `IteratedCommutatorsPos` and `IteratedCommutatorsNeg` for arbitrary
commutative rings, valid reduced indecomposable crystallographic Dynkin types, and Chevalley data
`D : ChevalleyDatum t ht` under standard Lean axioms, specializes both formulas to arbitrary and
simply connected Chevalley groups of type $F_4$, and provides concrete non-vacuous instantiations
over $\mathbb{Z}$ and `DualNumber ℤ` ($\mathbb{Z}[\varepsilon]/(\varepsilon^2)$).

## Main declarations

* Re-exported from `IteratedCommutatorsPos`: `iteratedCommutator`, `datumSignedRootSubgroup`,
  `signedRootSubgroup`, `rootsOfHeightList`, `datumHigherHeightRootSubgroup`,
  `higherHeightRootSubgroup`, and `iteratedCommutator_pos_eq_mul_higherHeight`.
* Re-exported from `IteratedCommutatorsNeg`: `datumTorusAndHigherHeightSubgroup`,
  `torusAndHigherHeightSubgroup`, `IsQuasiregularIdeal`, `isQuasiregularIdeal_of_sq_eq_bot`, and
  `iteratedCommutator_neg_eq_mul_torus_higherHeight`.
* `Papers.arxiv_2312_03439.f4RootIndexEquiv`: canonical index equivalence between `Fin 48` and
  `Fin DynkinType.F4.numRoots`.
* `Papers.arxiv_2312_03439.f4_datum_iteratedCommutator_pos_eq_mul_higherHeight`,
  `f4_datum_iteratedCommutator_neg_eq_mul_torus_higherHeight`,
  `f4_iteratedCommutator_pos_eq_mul_higherHeight`, and
  `f4_iteratedCommutator_neg_eq_mul_torus_higherHeight`: type-$F_4$ specializations (for arbitrary
  Chevalley data `D` and the simply connected datum) of the positive-root and negative-root
  iterated commutator formulas.
* `Papers.arxiv_2312_03439.f4_iteratedCommutator_pos_int_witness` and
  `f4_iteratedCommutator_neg_dualNumber_witness`: concrete non-vacuous instantiations on type $F_4$
  over $\mathbb{Z}$ and `DualNumber ℤ`.

## Source correspondence

* §3.3 (lines 6102–6135 of `arXiv:2312.03439v1`): definition of $[B, \,_w A]$ and Theorems 6 and 7
  (`iteratedCommutator_pos_eq_mul_higherHeight` in `IteratedCommutatorsPos` and
  `iteratedCommutator_neg_eq_mul_torus_higherHeight` in `IteratedCommutatorsNeg`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_03439

open TauCeti TauCeti.DynkinType

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scBase" => DynkinType.simplyConnectedBase
local notation "scChev" => DynkinType.scChevalleyDatum

/-! ### 1. Type-$F_4$ Root-Index Bridge and Fast Height Evaluation -/

/-- Canonical index equivalence between `Fin 48` and `Fin DynkinType.F4.numRoots`. -/
def f4RootIndexEquiv : Fin 48 ≃ Fin DynkinType.F4.numRoots := Equiv.refl (Fin 48)

private def f4CoeffFast (i : Fin 48) : Fin 4 → ℤ :=
  let v := f4Root4 i
  ![2 * v.1 + 3 * v.2.1 + 2 * v.2.2.1 + v.2.2.2,
    3 * v.1 + 6 * v.2.1 + 4 * v.2.2.1 + 2 * v.2.2.2,
    4 * v.1 + 8 * v.2.1 + 6 * v.2.2.1 + 3 * v.2.2.2,
    2 * v.1 + 4 * v.2.1 + 3 * v.2.2.1 + 2 * v.2.2.2]

private def f4HeightFast (i : Fin 48) : ℤ :=
  let v := f4Root4 i
  11 * v.1 + 21 * v.2.1 + 15 * v.2.2.1 + 8 * v.2.2.2

private theorem f4SimplyConnectedBase_height_eq_fast (i : Fin 48) :
    f4SimplyConnectedBase.height i = f4HeightFast i := by
  have hfast : ∀ r : Fin 48, ∑ j : Fin 4, f4CoeffFast r j = f4HeightFast r := by decide
  have hroot : ∀ r : Fin 48, f4SimplyConnectedRootDatum.root r =
      ∑ j : Fin 4, f4CoeffFast r j • f4SimplyConnectedRootDatum.root (Fin.castAdd 44 j) := by
    simp only [f4SimplyConnectedRootDatum_root]; decide
  let f : Fin 48 → ℤ := fun j ↦ if h : j.val < 4 then f4CoeffFast i ⟨j.val, h⟩ else 0
  have hmem (j : Fin 48) : j ∈ f4SimplyConnectedBase.support ↔ j.val < 4 := by
    rw [f4SimplyConnectedBase_support, mem_f4Support]
  have hsum : f4SimplyConnectedRootDatum.root i =
      ∑ j ∈ f4SimplyConnectedBase.support, f j • f4SimplyConnectedRootDatum.root j := by
    rw [hroot i]
    exact Finset.sum_nbij (Fin.castAdd 44) (fun m _ ↦ (hmem _).mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.castAdd_injective 4 44 h)
      (fun j hj ↦ ⟨⟨j.val, (hmem j).mp (Finset.mem_coe.mp hj)⟩, Finset.mem_univ _, rfl⟩)
      (fun m _ ↦ by simp [f, m.isLt])
  have h1 : f4SimplyConnectedBase.height i = ∑ j : Fin 4, f4CoeffFast i j := by
    rw [f4SimplyConnectedBase.height_eq_sum hsum]
    exact (Finset.sum_nbij (Fin.castAdd 44) (fun m _ ↦ (hmem _).mpr m.isLt)
      (fun _ _ _ _ h ↦ Fin.castAdd_injective 4 44 h)
      (fun j hj ↦ ⟨⟨j.val, (hmem j).mp (Finset.mem_coe.mp hj)⟩, Finset.mem_univ _, rfl⟩)
      (fun m _ ↦ by simp [f, m.isLt])).symm
  exact h1.trans (hfast i)

private theorem f4_rootDatum_base_bridge :
    (∀ r : Fin 48,
      (scBase .F4 valid_F4).height (f4RootIndexEquiv r) = f4SimplyConnectedBase.height r) ∧
    (∀ r : Fin 48,
      f4RootIndexEquiv r ∈ posRoots (scDatum .F4 valid_F4) (scBase .F4 valid_F4) ↔
        r ∈ posRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase) ∧
    (∀ r : Fin 48,
      f4RootIndexEquiv r ∈ negRoots (scDatum .F4 valid_F4) (scBase .F4 valid_F4) ↔
        r ∈ negRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase) ∧
    (∀ r : Fin 48,
      f4RootIndexEquiv r ∈ (scBase .F4 valid_F4).support ↔
        r ∈ f4SimplyConnectedBase.support) ∧
    (∀ α β γ : Fin 48,
      ((scDatum .F4 valid_F4).root (f4RootIndexEquiv γ) =
        (scDatum .F4 valid_F4).root (f4RootIndexEquiv α) +
          (scDatum .F4 valid_F4).root (f4RootIndexEquiv β)) ↔
      (f4SimplyConnectedRootDatum.root γ =
        f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β)) ∧
    (∀ α β : Fin 48,
      ((scDatum .F4 valid_F4).root (f4RootIndexEquiv α) +
        (scDatum .F4 valid_F4).root (f4RootIndexEquiv β) ∈
          Set.range (scDatum .F4 valid_F4).root) ↔
      (f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β ∈
        Set.range f4SimplyConnectedRootDatum.root)) := by
  have aux {P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)} (hP : P₁ = P₂)
      (b₁ : P₁.Base) (b₂ : P₂.Base) (hb : Eq.mp (congrArg (fun P ↦ P.Base) hP) b₁ = b₂) :
      (∀ r, b₁.height r = b₂.height r) ∧
      (∀ r, r ∈ posRoots P₁ b₁ ↔ r ∈ posRoots P₂ b₂) ∧
      (∀ r, r ∈ negRoots P₁ b₁ ↔ r ∈ negRoots P₂ b₂) ∧
      (∀ r, r ∈ b₁.support ↔ r ∈ b₂.support) ∧
      (∀ α β γ, (P₁.root γ = P₁.root α + P₁.root β) ↔ (P₂.root γ = P₂.root α + P₂.root β)) ∧
      (∀ α β, (P₁.root α + P₁.root β ∈ Set.range P₁.root) ↔
        (P₂.root α + P₂.root β ∈ Set.range P₂.root)) := by
    subst hP; subst hb
    exact ⟨fun _ ↦ rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl,
      fun _ _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  exact aux (simplyConnectedRootDatum_F4 valid_F4) (scBase .F4 valid_F4) f4SimplyConnectedBase
    (simplyConnectedBase_F4 valid_F4)

private theorem f4_rootAdd?_eq_none {α β : Fin 48} (h : f4AddRoot α β = none) :
    rootAdd? .F4 valid_F4 (f4RootIndexEquiv α) (f4RootIndexEquiv β) = none := by
  refine rootAdd?_eq_none_iff.mpr ?_
  rw [f4_rootDatum_base_bridge.2.2.2.2.2 α β]
  rintro ⟨γ, hγ⟩
  exact absurd ((f4AddRoot_eq_some_iff_root α β γ).mpr hγ) (by simp [h])

private theorem f4_rootAdd?_eq_some {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    rootAdd? .F4 valid_F4 (f4RootIndexEquiv α) (f4RootIndexEquiv β) =
      some (f4RootIndexEquiv γ) := by
  refine rootAdd?_eq_some_iff.mpr ?_
  rw [f4_rootDatum_base_bridge.2.2.2.2.1 α β γ]
  exact (f4AddRoot_eq_some_iff_root α β γ).mp h

/-! ### 2. Type-$F_4$ Specializations of the Iterated Commutator Formulas -/

/-- Type-$F_4$ specialization of the positive-root iterated commutator formula for an arbitrary
Chevalley datum `D : ChevalleyDatum .F4 valid_F4` over an arbitrary commutative ring `R`. -/
theorem f4_datum_iteratedCommutator_pos_eq_mul_higherHeight
    (D : ChevalleyDatum .F4 valid_F4) (η : ChevalleySignChoice .F4 valid_F4)
    {R : Type*} [CommRing R] {k l : ℕ} {r : Fin k → Fin 48} (hr_inj : Function.Injective r)
    (hr_simple : ∀ i, r i ∈ f4SimplyConnectedBase.support)
    {s : Fin l → Fin 48} (hs_inj : Function.Injective s)
    (hs_pos : ∀ j, s j ∈ posRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase)
    {m : ℤ} (hs_ht : ∀ j, f4SimplyConnectedBase.height (s j) = m)
    (params : Fin l → R) (w : ℕ)
    (outList : List (Fin 48)) (hout_nodup : outList.Nodup)
    (hout_mem : ∀ r', r' ∈ outList ↔ f4SimplyConnectedBase.height r' = m + (w : ℤ)) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      (Finset.univ.image r).map f4RootIndexEquiv.toEmbedding
    let A := ((List.finRange k).map fun i ↦
      datumSignedRootSubgroup D η (f4RootIndexEquiv (r i)) (1 : R)).prod
    let B := ((List.finRange l).map fun j ↦
      datumSignedRootSubgroup D η (f4RootIndexEquiv (s j)) (params j)).prod
    ∃ rem ∈ datumHigherHeightRootSubgroup D R (m + (w : ℤ)),
      iteratedCommutator B A w =
        (outList.map fun r' ↦
          datumSignedRootSubgroup D η (f4RootIndexEquiv r')
            (∑ j : Fin l, params j *
              (numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r')
                (f4RootIndexEquiv (s j)) : R))).prod * rem := by
  dsimp only
  obtain ⟨hht, hpos, _, hsupp, _, _⟩ := f4_rootDatum_base_bridge
  have hout_mem' (q : Fin DynkinType.F4.numRoots) :
      q ∈ outList.map f4RootIndexEquiv ↔ (scBase .F4 valid_F4).height q = m + (w : ℤ) := by
    rw [← f4RootIndexEquiv.apply_symm_apply q,
      List.mem_map_of_injective f4RootIndexEquiv.injective, hht, hout_mem]
  obtain ⟨rem, hrem, heq⟩ := iteratedCommutator_pos_eq_mul_higherHeight D η
    (f4RootIndexEquiv.injective.comp hr_inj) (fun i ↦ (hsupp (r i)).mpr (hr_simple i))
    (f4RootIndexEquiv.injective.comp hs_inj) (fun j ↦ (hpos (s j)).mpr (hs_pos j))
    (fun j ↦ (hht (s j)).trans (hs_ht j)) params w
    (outList.map f4RootIndexEquiv) (hout_nodup.map f4RootIndexEquiv.injective) hout_mem'
  have hΔ_eq : Finset.univ.image (f4RootIndexEquiv ∘ r) =
      (Finset.univ.image r).map f4RootIndexEquiv.toEmbedding := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨r i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, ha⟩ ↦ ⟨i, hi ▸ ha⟩⟩
  rw [List.map_map, hΔ_eq] at heq
  exact ⟨rem, hrem, heq⟩

/-- Type-$F_4$ simply connected specialization of the positive-root iterated commutator formula
over an arbitrary commutative ring `R`. -/
theorem f4_iteratedCommutator_pos_eq_mul_higherHeight
    (η : ChevalleySignChoice .F4 valid_F4) {R : Type*} [CommRing R]
    {k l : ℕ} {r : Fin k → Fin 48} (hr_inj : Function.Injective r)
    (hr_simple : ∀ i, r i ∈ f4SimplyConnectedBase.support)
    {s : Fin l → Fin 48} (hs_inj : Function.Injective s)
    (hs_pos : ∀ j, s j ∈ posRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase)
    {m : ℤ} (hs_ht : ∀ j, f4SimplyConnectedBase.height (s j) = m)
    (params : Fin l → R) (w : ℕ)
    (outList : List (Fin 48)) (hout_nodup : outList.Nodup)
    (hout_mem : ∀ r', r' ∈ outList ↔ f4SimplyConnectedBase.height r' = m + (w : ℤ)) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      (Finset.univ.image r).map f4RootIndexEquiv.toEmbedding
    let A := ((List.finRange k).map fun i ↦
      signedRootSubgroup η (f4RootIndexEquiv (r i)) (1 : R)).prod
    let B := ((List.finRange l).map fun j ↦
      signedRootSubgroup η (f4RootIndexEquiv (s j)) (params j)).prod
    ∃ rem ∈ higherHeightRootSubgroup .F4 valid_F4 R (m + (w : ℤ)),
      iteratedCommutator B A w =
        (outList.map fun r' ↦
          signedRootSubgroup η (f4RootIndexEquiv r')
            (∑ j : Fin l, params j *
              (numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r')
                (f4RootIndexEquiv (s j)) : R))).prod * rem := by
  simp_rw [signedRootSubgroup_def, ← datumSignedRootSubgroup_def,
    higherHeightRootSubgroup_def, ← datumHigherHeightRootSubgroup_def]
  exact f4_datum_iteratedCommutator_pos_eq_mul_higherHeight (scChev .F4 valid_F4) η hr_inj
    hr_simple hs_inj hs_pos hs_ht params w outList hout_nodup hout_mem

/-- Type-$F_4$ specialization of the negative-root iterated commutator formula for an arbitrary
Chevalley datum `D : ChevalleyDatum .F4 valid_F4` over a commutative ring `R` with quasiregular
square-zero ideal `J = Ideal.span (Set.range params)`. -/
theorem f4_datum_iteratedCommutator_neg_eq_mul_torus_higherHeight
    (D : ChevalleyDatum .F4 valid_F4) (η : ChevalleySignChoice .F4 valid_F4)
    {R : Type*} [CommRing R] {k l : ℕ} {r : Fin k → Fin 48} (hr_inj : Function.Injective r)
    (hr_simple : ∀ i, r i ∈ f4SimplyConnectedBase.support)
    {s : Fin l → Fin 48} (hs_inj : Function.Injective s)
    (hs_neg : ∀ j, s j ∈ negRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase)
    {m : ℤ} (hs_ht : ∀ j, f4SimplyConnectedBase.height (s j) = m)
    (params : Fin l → R) {J : Ideal R} (hJ_span : J = Ideal.span (Set.range params))
    (hJ_qr : IsQuasiregularIdeal J) (hJ_sq : J ^ 2 = ⊥)
    {w : ℕ} (hmw : m + (w : ℤ) < 0)
    (outList : List (Fin 48)) (hout_nodup : outList.Nodup)
    (hout_mem : ∀ r', r' ∈ outList ↔ f4SimplyConnectedBase.height r' = m + (w : ℤ)) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      (Finset.univ.image r).map f4RootIndexEquiv.toEmbedding
    let A := ((List.finRange k).map fun i ↦
      datumSignedRootSubgroup D η (f4RootIndexEquiv (r i)) (1 : R)).prod
    let B := ((List.finRange l).map fun j ↦
      datumSignedRootSubgroup D η (f4RootIndexEquiv (s j)) (params j)).prod
    ∃ rem ∈ datumTorusAndHigherHeightSubgroup D R (m + (w : ℤ)),
      iteratedCommutator B A w =
        (outList.map fun r' ↦
          datumSignedRootSubgroup D η (f4RootIndexEquiv r')
            (∑ j : Fin l, params j *
              (numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r')
                (f4RootIndexEquiv (s j)) : R))).prod * rem := by
  dsimp only
  obtain ⟨hht, _, hneg, hsupp, _, _⟩ := f4_rootDatum_base_bridge
  have hout_mem' (q : Fin DynkinType.F4.numRoots) :
      q ∈ outList.map f4RootIndexEquiv ↔ (scBase .F4 valid_F4).height q = m + (w : ℤ) := by
    rw [← f4RootIndexEquiv.apply_symm_apply q,
      List.mem_map_of_injective f4RootIndexEquiv.injective, hht, hout_mem]
  obtain ⟨rem, hrem, heq⟩ := iteratedCommutator_neg_eq_mul_torus_higherHeight D η
    (f4RootIndexEquiv.injective.comp hr_inj) (fun i ↦ (hsupp (r i)).mpr (hr_simple i))
    (f4RootIndexEquiv.injective.comp hs_inj) (fun j ↦ (hneg (s j)).mpr (hs_neg j))
    (fun j ↦ (hht (s j)).trans (hs_ht j)) params hJ_span hJ_qr hJ_sq hmw
    (outList.map f4RootIndexEquiv) (hout_nodup.map f4RootIndexEquiv.injective) hout_mem'
  have hΔ_eq : Finset.univ.image (f4RootIndexEquiv ∘ r) =
      (Finset.univ.image r).map f4RootIndexEquiv.toEmbedding := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨r i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, ha⟩ ↦ ⟨i, hi ▸ ha⟩⟩
  rw [List.map_map, hΔ_eq] at heq
  exact ⟨rem, hrem, heq⟩

/-- Type-$F_4$ simply connected specialization of the negative-root iterated commutator formula
over a commutative ring `R` with quasiregular square-zero ideal
`J = Ideal.span (Set.range params)`. -/
theorem f4_iteratedCommutator_neg_eq_mul_torus_higherHeight
    (η : ChevalleySignChoice .F4 valid_F4) {R : Type*} [CommRing R]
    {k l : ℕ} {r : Fin k → Fin 48} (hr_inj : Function.Injective r)
    (hr_simple : ∀ i, r i ∈ f4SimplyConnectedBase.support)
    {s : Fin l → Fin 48} (hs_inj : Function.Injective s)
    (hs_neg : ∀ j, s j ∈ negRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase)
    {m : ℤ} (hs_ht : ∀ j, f4SimplyConnectedBase.height (s j) = m)
    (params : Fin l → R) {J : Ideal R} (hJ_span : J = Ideal.span (Set.range params))
    (hJ_qr : IsQuasiregularIdeal J) (hJ_sq : J ^ 2 = ⊥)
    {w : ℕ} (hmw : m + (w : ℤ) < 0)
    (outList : List (Fin 48)) (hout_nodup : outList.Nodup)
    (hout_mem : ∀ r', r' ∈ outList ↔ f4SimplyConnectedBase.height r' = m + (w : ℤ)) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      (Finset.univ.image r).map f4RootIndexEquiv.toEmbedding
    let A := ((List.finRange k).map fun i ↦
      signedRootSubgroup η (f4RootIndexEquiv (r i)) (1 : R)).prod
    let B := ((List.finRange l).map fun j ↦
      signedRootSubgroup η (f4RootIndexEquiv (s j)) (params j)).prod
    ∃ rem ∈ torusAndHigherHeightSubgroup .F4 valid_F4 R (m + (w : ℤ)),
      iteratedCommutator B A w =
        (outList.map fun r' ↦
          signedRootSubgroup η (f4RootIndexEquiv r')
            (∑ j : Fin l, params j *
              (numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r')
                (f4RootIndexEquiv (s j)) : R))).prod * rem := by
  simp_rw [signedRootSubgroup_def, ← datumSignedRootSubgroup_def,
    torusAndHigherHeightSubgroup_def, ← datumTorusAndHigherHeightSubgroup_def]
  exact f4_datum_iteratedCommutator_neg_eq_mul_torus_higherHeight (scChev .F4 valid_F4) η hr_inj
    hr_simple hs_inj hs_neg hs_ht params hJ_span hJ_qr hJ_sq hmw outList hout_nodup hout_mem

/-! ### 3. Concrete Non-Vacuous Instantiations over $\mathbb{Z}$ and `DualNumber ℤ` -/

private theorem f4_numberK_pos_chain (η : ChevalleySignChoice .F4 valid_F4) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 8) (f4RootIndexEquiv 3) =
      signedStructureConstant η (f4RootIndexEquiv 3) (f4RootIndexEquiv 2) *
        (signedStructureConstant η (f4RootIndexEquiv 4) (f4RootIndexEquiv 1) *
          signedStructureConstant η (f4RootIndexEquiv 6) (f4RootIndexEquiv 2)) ∧
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 12) (f4RootIndexEquiv 3) = 0 ∧
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 13) (f4RootIndexEquiv 3) = 0 := by
  dsimp only
  obtain ⟨hht, _, _, hsupp, _, _⟩ := f4_rootDatum_base_bridge
  let Δ : Finset (Fin DynkinType.F4.numRoots) :=
    ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
  have hΔ : Δ ⊆ (scBase .F4 valid_F4).support := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
    rw [Equiv.coe_toEmbedding, hsupp a, f4SimplyConnectedBase_support, mem_f4Support]
    fin_cases ha <;> decide
  have step (r' : Fin 48) (hr'3 : r' ≠ 3) (hr'4 : r' ≠ 4) (hr'6 : r' ≠ 6) :
      numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r') (f4RootIndexEquiv 3) =
        signedStructureConstant η (f4RootIndexEquiv 3) (f4RootIndexEquiv 2) *
          (signedStructureConstant η (f4RootIndexEquiv 4) (f4RootIndexEquiv 1) *
            (signedStructureConstant η (f4RootIndexEquiv 6) (f4RootIndexEquiv 2) *
              numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r') (f4RootIndexEquiv 8))) := by
    have h12 : (1 : Fin 48) ≠ 2 := by decide
    have ha31 := f4_rootAdd?_eq_none (α := 3) (β := 1) (by decide)
    have ha32 := f4_rootAdd?_eq_some (α := 3) (β := 2) (γ := 4) (by decide)
    have ha41 := f4_rootAdd?_eq_some (α := 4) (β := 1) (γ := 6) (by decide)
    have ha42 := f4_rootAdd?_eq_none (α := 4) (β := 2) (by decide)
    have ha61 := f4_rootAdd?_eq_none (α := 6) (β := 1) (by decide)
    have ha62 := f4_rootAdd?_eq_some (α := 6) (β := 2) (γ := 8) (by decide)
    rw [numberK_eq_sum_first_step η hΔ (f4RootIndexEquiv.injective.ne hr'3),
      Finset.sum_map, Finset.sum_pair h12]
    dsimp only [Equiv.coe_toEmbedding]
    rw [ha31, ha32]; dsimp only; rw [zero_add,
      numberK_eq_sum_first_step η hΔ (f4RootIndexEquiv.injective.ne hr'4),
      Finset.sum_map, Finset.sum_pair h12]
    dsimp only [Equiv.coe_toEmbedding]
    rw [ha41, ha42]; dsimp only; rw [add_zero,
      numberK_eq_sum_first_step η hΔ (f4RootIndexEquiv.injective.ne hr'6),
      Finset.sum_map, Finset.sum_pair h12]
    dsimp only [Equiv.coe_toEmbedding]
    rw [ha61, ha62]; dsimp only; rw [zero_add]
  have hht_fast (r' : Fin 48) : (scBase .F4 valid_F4).height (f4RootIndexEquiv r') =
      f4HeightFast r' := (hht r').trans (f4SimplyConnectedBase_height_eq_fast r')
  have h8 : (scBase .F4 valid_F4).height (f4RootIndexEquiv 8) = 4 :=
    (hht_fast 8).trans (by decide)
  have h12' : (scBase .F4 valid_F4).height (f4RootIndexEquiv 12) = 4 :=
    (hht_fast 12).trans (by decide)
  have h13' : (scBase .F4 valid_F4).height (f4RootIndexEquiv 13) = 4 :=
    (hht_fast 13).trans (by decide)
  refine ⟨by rw [step 8 (by decide) (by decide) (by decide), numberK_self, mul_one], ?_, ?_⟩
  · rw [step 12 (by decide) (by decide) (by decide), numberK_eq_zero_of_empty η
      (rootDecompositions_eq_empty_of_height_le_of_ne Δ
        (by omega) (f4RootIndexEquiv.injective.ne (by decide))),
      mul_zero, mul_zero, mul_zero]
  · rw [step 13 (by decide) (by decide) (by decide), numberK_eq_zero_of_empty η
      (rootDecompositions_eq_empty_of_height_le_of_ne Δ
        (by omega) (f4RootIndexEquiv.injective.ne (by decide))),
      mul_zero, mul_zero, mul_zero]

/-- Concrete non-vacuous instantiation of the positive-root iterated commutator formula on the
simply connected Chevalley group of type $F_4$ over `ℤ`: for $A = x_b(1) x_c(1)$, $B = x_d(1)$, and
$w = 3$ (along the unique decomposition chain $d \to c+d \to b+c+d \to b+2c+d$, root index `8`),
every hypothesis holds, $K_{8, 3}^{\{b, c\}} \ne 0$, $B \ne 1$, the leading factor at root `8` is
nontrivial, and $[B, \,_3 A]$ equals that single root factor modulo root elements of height $> 4$.
-/
theorem f4_iteratedCommutator_pos_int_witness (η : ChevalleySignChoice .F4 valid_F4) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
    let A := signedRootSubgroup η (f4RootIndexEquiv 1) (1 : ℤ) *
      signedRootSubgroup η (f4RootIndexEquiv 2) (1 : ℤ)
    let B := signedRootSubgroup η (f4RootIndexEquiv 3) (1 : ℤ)
    let K := numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 8) (f4RootIndexEquiv 3)
    K ≠ 0 ∧ B ≠ 1 ∧ signedRootSubgroup η (f4RootIndexEquiv 8) K ≠ 1 ∧
      ∃ rem ∈ higherHeightRootSubgroup .F4 valid_F4 ℤ 4,
        iteratedCommutator B A 3 = signedRootSubgroup η (f4RootIndexEquiv 8) K * rem := by
  dsimp only
  let Δ : Finset (Fin DynkinType.F4.numRoots) :=
    ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
  obtain ⟨hK8, hK12, hK13⟩ := f4_numberK_pos_chain η
  have hN32 : signedStructureConstant η (f4RootIndexEquiv 3) (f4RootIndexEquiv 2) ≠ 0 :=
    (signedStructureConstant_ne_zero_iff η).mpr
      ⟨f4RootIndexEquiv 4, rootAdd?_eq_some_iff.mp (f4_rootAdd?_eq_some (by decide))⟩
  have hN41 : signedStructureConstant η (f4RootIndexEquiv 4) (f4RootIndexEquiv 1) ≠ 0 :=
    (signedStructureConstant_ne_zero_iff η).mpr
      ⟨f4RootIndexEquiv 6, rootAdd?_eq_some_iff.mp (f4_rootAdd?_eq_some (by decide))⟩
  have hN62 : signedStructureConstant η (f4RootIndexEquiv 6) (f4RootIndexEquiv 2) ≠ 0 :=
    (signedStructureConstant_ne_zero_iff η).mpr
      ⟨f4RootIndexEquiv 8, rootAdd?_eq_some_iff.mp (f4_rootAdd?_eq_some (by decide))⟩
  have hK_ne : numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 8) (f4RootIndexEquiv 3) ≠ 0 := by
    rw [hK8]; exact mul_ne_zero hN32 (mul_ne_zero hN41 hN62)
  refine ⟨hK_ne, (signedRootSubgroup_eq_one_iff η _).not.mpr one_ne_zero,
    (signedRootSubgroup_eq_one_iff η _).not.mpr hK_ne, ?_⟩
  let r : Fin 2 → Fin 48 := ![1, 2]
  let s : Fin 1 → Fin 48 := ![3]
  let params : Fin 1 → ℤ := ![1]
  have hr_inj : Function.Injective r := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [r]
  have hr_simple : ∀ i, r i ∈ f4SimplyConnectedBase.support := by
    intro i; rw [f4SimplyConnectedBase_support, mem_f4Support]; fin_cases i <;> decide
  have hs_inj : Function.Injective s := Function.injective_of_subsingleton s
  have hs_pos : ∀ j, s j ∈ posRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase := by
    intro j; fin_cases j; simp [s, mem_posRoots, f4SimplyConnectedBase_isPos_iff_lt]
  have hs_ht : ∀ j, f4SimplyConnectedBase.height (s j) = 1 := by
    intro j; fin_cases j; rw [f4SimplyConnectedBase_height_eq_fast]; decide
  have hout_mem : ∀ r' : Fin 48, r' ∈ ([8, 12, 13] : List (Fin 48)) ↔
      f4SimplyConnectedBase.height r' = 1 + ((3 : ℕ) : ℤ) := by
    intro r'; rw [f4SimplyConnectedBase_height_eq_fast]; revert r'; decide
  obtain ⟨rem, hrem, heq⟩ := f4_iteratedCommutator_pos_eq_mul_higherHeight η hr_inj hr_simple
    hs_inj hs_pos hs_ht params 3 [8, 12, 13] (by decide) hout_mem
  have hr_img : Finset.univ.image r = ({1, 2} : Finset (Fin 48)) := by decide
  have hA_eq : ((List.finRange 2).map fun i ↦
      signedRootSubgroup η (f4RootIndexEquiv (r i)) (1 : ℤ)).prod =
      signedRootSubgroup η (f4RootIndexEquiv 1) (1 : ℤ) *
        signedRootSubgroup η (f4RootIndexEquiv 2) (1 : ℤ) := by
    simp [List.finRange_succ, r]
  have hB_eq : ((List.finRange 1).map fun j ↦
      signedRootSubgroup η (f4RootIndexEquiv (s j)) (params j)).prod =
      signedRootSubgroup η (f4RootIndexEquiv 3) (1 : ℤ) := by
    simp [List.finRange_succ, s, params]
  rw [hr_img, hA_eq, hB_eq] at heq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Fin.sum_univ_one,
    Matrix.cons_val_zero, s, params, Int.cast_id, one_mul, hK12, hK13, signedRootSubgroup_zero,
    mul_one] at heq
  exact ⟨rem, by simpa using hrem, heq⟩

private theorem f4_numberK_neg_chain (η : ChevalleySignChoice .F4 valid_F4) :
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 27) (f4RootIndexEquiv 32) =
      signedStructureConstant η (f4RootIndexEquiv 32) (f4RootIndexEquiv 2) *
        (signedStructureConstant η (f4RootIndexEquiv 30) (f4RootIndexEquiv 1) *
          signedStructureConstant η (f4RootIndexEquiv 28) (f4RootIndexEquiv 2)) ∧
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 24) (f4RootIndexEquiv 32) = 0 ∧
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 25) (f4RootIndexEquiv 32) = 0 ∧
    numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 26) (f4RootIndexEquiv 32) = 0 := by
  dsimp only
  obtain ⟨hht, _, _, hsupp, _, _⟩ := f4_rootDatum_base_bridge
  let Δ : Finset (Fin DynkinType.F4.numRoots) :=
    ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
  have hΔ : Δ ⊆ (scBase .F4 valid_F4).support := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
    rw [Equiv.coe_toEmbedding, hsupp a, f4SimplyConnectedBase_support, mem_f4Support]
    fin_cases ha <;> decide
  have step (r' : Fin 48) (hr'32 : r' ≠ 32) (hr'30 : r' ≠ 30) (hr'28 : r' ≠ 28) :
      numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r') (f4RootIndexEquiv 32) =
        signedStructureConstant η (f4RootIndexEquiv 32) (f4RootIndexEquiv 2) *
          (signedStructureConstant η (f4RootIndexEquiv 30) (f4RootIndexEquiv 1) *
            (signedStructureConstant η (f4RootIndexEquiv 28) (f4RootIndexEquiv 2) *
              numberK .F4 valid_F4 η Δ (f4RootIndexEquiv r') (f4RootIndexEquiv 27))) := by
    have h12 : (1 : Fin 48) ≠ 2 := by decide
    have ha32_1 := f4_rootAdd?_eq_none (α := 32) (β := 1) (by decide)
    have ha32_2 := f4_rootAdd?_eq_some (α := 32) (β := 2) (γ := 30) (by decide)
    have ha30_1 := f4_rootAdd?_eq_some (α := 30) (β := 1) (γ := 28) (by decide)
    have ha30_2 := f4_rootAdd?_eq_none (α := 30) (β := 2) (by decide)
    have ha28_1 := f4_rootAdd?_eq_none (α := 28) (β := 1) (by decide)
    have ha28_2 := f4_rootAdd?_eq_some (α := 28) (β := 2) (γ := 27) (by decide)
    rw [numberK_eq_sum_first_step η hΔ (f4RootIndexEquiv.injective.ne hr'32),
      Finset.sum_map, Finset.sum_pair h12]
    dsimp only [Equiv.coe_toEmbedding]
    rw [ha32_1, ha32_2]; dsimp only; rw [zero_add,
      numberK_eq_sum_first_step η hΔ (f4RootIndexEquiv.injective.ne hr'30),
      Finset.sum_map, Finset.sum_pair h12]
    dsimp only [Equiv.coe_toEmbedding]
    rw [ha30_1, ha30_2]; dsimp only; rw [add_zero,
      numberK_eq_sum_first_step η hΔ (f4RootIndexEquiv.injective.ne hr'28),
      Finset.sum_map, Finset.sum_pair h12]
    dsimp only [Equiv.coe_toEmbedding]
    rw [ha28_1, ha28_2]; dsimp only; rw [zero_add]
  have hht_fast (r' : Fin 48) : (scBase .F4 valid_F4).height (f4RootIndexEquiv r') =
      f4HeightFast r' := (hht r').trans (f4SimplyConnectedBase_height_eq_fast r')
  have h24 : (scBase .F4 valid_F4).height (f4RootIndexEquiv 24) = -1 :=
    (hht_fast 24).trans (by decide)
  have h25 : (scBase .F4 valid_F4).height (f4RootIndexEquiv 25) = -1 :=
    (hht_fast 25).trans (by decide)
  have h26 : (scBase .F4 valid_F4).height (f4RootIndexEquiv 26) = -1 :=
    (hht_fast 26).trans (by decide)
  have h27 : (scBase .F4 valid_F4).height (f4RootIndexEquiv 27) = -1 :=
    (hht_fast 27).trans (by decide)
  refine ⟨by rw [step 27 (by decide) (by decide) (by decide), numberK_self, mul_one], ?_, ?_, ?_⟩
  · rw [step 24 (by decide) (by decide) (by decide), numberK_eq_zero_of_empty η
      (rootDecompositions_eq_empty_of_height_le_of_ne Δ
        (by omega) (f4RootIndexEquiv.injective.ne (by decide))),
      mul_zero, mul_zero, mul_zero]
  · rw [step 25 (by decide) (by decide) (by decide), numberK_eq_zero_of_empty η
      (rootDecompositions_eq_empty_of_height_le_of_ne Δ
        (by omega) (f4RootIndexEquiv.injective.ne (by decide))),
      mul_zero, mul_zero, mul_zero]
  · rw [step 26 (by decide) (by decide) (by decide), numberK_eq_zero_of_empty η
      (rootDecompositions_eq_empty_of_height_le_of_ne Δ
        (by omega) (f4RootIndexEquiv.injective.ne (by decide))),
      mul_zero, mul_zero, mul_zero]

/-- Concrete non-vacuous instantiation of the negative-root iterated commutator formula on the
simply connected Chevalley group of type $F_4$ over `DualNumber ℤ` ($\mathbb{Z}[\varepsilon] /
(\varepsilon^2)$) with square-zero quasiregular ideal $J = \langle \varepsilon \rangle$: for
$A = x_b(1) x_c(1)$, $B = x_{-(b+2c+d)}(\varepsilon)$ (root index `32`, height `-4`), and $w = 3$
($-4 + 3 = -1 < 0$, reaching root index `27` $= -d$), every hypothesis holds jointly, $B \ne 1$,
the leading factor $x_{-d}(\varepsilon K_{27, 32}^{\{b, c\}})$ is nontrivial, and $[B, \,_3 A]$
equals that factor modulo diagonal torus elements and root elements of height $> -1$. -/
theorem f4_iteratedCommutator_neg_dualNumber_witness (η : ChevalleySignChoice .F4 valid_F4) :
    let R := DualNumber ℤ
    let ε : R := DualNumber.eps
    let J : Ideal R := Ideal.span {ε}
    let Δ : Finset (Fin DynkinType.F4.numRoots) :=
      ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
    let A := signedRootSubgroup η (f4RootIndexEquiv 1) (1 : R) *
      signedRootSubgroup η (f4RootIndexEquiv 2) (1 : R)
    let B := signedRootSubgroup η (f4RootIndexEquiv 32) ε
    let K := numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 27) (f4RootIndexEquiv 32)
    J ^ 2 = ⊥ ∧ IsQuasiregularIdeal J ∧ K ≠ 0 ∧ B ≠ 1 ∧
      signedRootSubgroup η (f4RootIndexEquiv 27) (ε * (K : R)) ≠ 1 ∧
      ∃ rem ∈ torusAndHigherHeightSubgroup .F4 valid_F4 R (-1),
        iteratedCommutator B A 3 =
          signedRootSubgroup η (f4RootIndexEquiv 27) (ε * (K : R)) * rem := by
  dsimp only
  let R := DualNumber ℤ
  let ε : R := DualNumber.eps
  let J : Ideal R := Ideal.span {ε}
  let Δ : Finset (Fin DynkinType.F4.numRoots) :=
    ({1, 2} : Finset (Fin 48)).map f4RootIndexEquiv.toEmbedding
  have hJ_sq : J ^ 2 = ⊥ := by
    dsimp only [J, ε]
    rw [Ideal.span_singleton_pow, DualNumber.eps_pow_two, Ideal.span_singleton_eq_bot]
  have hJ_qr : IsQuasiregularIdeal J := isQuasiregularIdeal_of_sq_eq_bot hJ_sq
  obtain ⟨hK27, hK24, hK25, hK26⟩ := f4_numberK_neg_chain η
  have hN32 : signedStructureConstant η (f4RootIndexEquiv 32) (f4RootIndexEquiv 2) ≠ 0 :=
    (signedStructureConstant_ne_zero_iff η).mpr
      ⟨f4RootIndexEquiv 30, rootAdd?_eq_some_iff.mp (f4_rootAdd?_eq_some (by decide))⟩
  have hN30 : signedStructureConstant η (f4RootIndexEquiv 30) (f4RootIndexEquiv 1) ≠ 0 :=
    (signedStructureConstant_ne_zero_iff η).mpr
      ⟨f4RootIndexEquiv 28, rootAdd?_eq_some_iff.mp (f4_rootAdd?_eq_some (by decide))⟩
  have hN28 : signedStructureConstant η (f4RootIndexEquiv 28) (f4RootIndexEquiv 2) ≠ 0 :=
    (signedStructureConstant_ne_zero_iff η).mpr
      ⟨f4RootIndexEquiv 27, rootAdd?_eq_some_iff.mp (f4_rootAdd?_eq_some (by decide))⟩
  have hK_ne : numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 27) (f4RootIndexEquiv 32) ≠ 0 := by
    rw [hK27]; exact mul_ne_zero hN32 (mul_ne_zero hN30 hN28)
  have hε_ne : ε ≠ 0 := fun h ↦ by simpa [ε] using congr_arg TrivSqZeroExt.snd h
  have hεK_snd (m : ℤ) : TrivSqZeroExt.snd (ε * (m : R)) = m := by
    dsimp only [ε]
    rw [DualNumber.snd_mul, ← TrivSqZeroExt.inl_intCast]
    simp
  have hεK_ne :
      ε * (numberK .F4 valid_F4 η Δ (f4RootIndexEquiv 27) (f4RootIndexEquiv 32) : R) ≠ 0 :=
    fun h ↦ hK_ne ((hεK_snd _).symm.trans (by rw [h]; rfl))
  refine ⟨hJ_sq, hJ_qr, hK_ne, (signedRootSubgroup_eq_one_iff η _).not.mpr hε_ne,
    (signedRootSubgroup_eq_one_iff η _).not.mpr hεK_ne, ?_⟩
  let r : Fin 2 → Fin 48 := ![1, 2]
  let s : Fin 1 → Fin 48 := ![32]
  let params : Fin 1 → R := ![ε]
  have hr_inj : Function.Injective r := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [r]
  have hr_simple : ∀ i, r i ∈ f4SimplyConnectedBase.support := by
    intro i; rw [f4SimplyConnectedBase_support, mem_f4Support]; fin_cases i <;> decide
  have hs_inj : Function.Injective s := Function.injective_of_subsingleton s
  have hs_neg : ∀ j, s j ∈ negRoots f4SimplyConnectedRootDatum f4SimplyConnectedBase := by
    intro j; fin_cases j; simp [s, mem_negRoots, f4SimplyConnectedBase_isPos_iff_lt]
  have hs_ht : ∀ j, f4SimplyConnectedBase.height (s j) = -4 := by
    intro j; fin_cases j; rw [f4SimplyConnectedBase_height_eq_fast]; decide
  have hJ_span : J = Ideal.span (Set.range params) := by
    have hrange : Set.range params = {ε} := by
      ext x; simp only [Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_one, params]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [hrange]
  have hout_mem : ∀ r' : Fin 48, r' ∈ ([24, 25, 26, 27] : List (Fin 48)) ↔
      f4SimplyConnectedBase.height r' = -4 + ((3 : ℕ) : ℤ) := by
    intro r'; rw [f4SimplyConnectedBase_height_eq_fast]; revert r'; decide
  obtain ⟨rem, hrem, heq⟩ := f4_iteratedCommutator_neg_eq_mul_torus_higherHeight η hr_inj hr_simple
    hs_inj hs_neg hs_ht params hJ_span hJ_qr hJ_sq (w := 3) (by omega) [24, 25, 26, 27] (by decide)
    hout_mem
  have hr_img : Finset.univ.image r = ({1, 2} : Finset (Fin 48)) := by decide
  have hA_eq : ((List.finRange 2).map fun i ↦
      signedRootSubgroup η (f4RootIndexEquiv (r i)) (1 : R)).prod =
      signedRootSubgroup η (f4RootIndexEquiv 1) (1 : R) *
        signedRootSubgroup η (f4RootIndexEquiv 2) (1 : R) := by
    simp [List.finRange_succ, r]
  have hB_eq : ((List.finRange 1).map fun j ↦
      signedRootSubgroup η (f4RootIndexEquiv (s j)) (params j)).prod =
      signedRootSubgroup η (f4RootIndexEquiv 32) ε := by
    simp [List.finRange_succ, s, params]
  rw [hr_img, hA_eq, hB_eq] at heq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Fin.sum_univ_one,
    Matrix.cons_val_zero, s, params, hK24, hK25, hK26, Int.cast_zero, mul_zero,
    signedRootSubgroup_zero, one_mul, mul_one] at heq
  exact ⟨rem, by simpa using hrem, heq⟩

end Papers.arxiv_2312_03439
