module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v2),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.BaseContinuityDefs

import Mathlib.Tactic.Linarith

/-!
# Weak `csb`-Topology and Hausdorff `cs`-Spaces

Formalization of Section 11b (the weak `csb`-topology and its minimal-logic injective-index
variant) and Section 12 item 7 (Hausdorff `cs`-spaces and `csb` co-separation) of Iosif Petrakis,
"Topologies of open complemented subsets" (`arXiv:2312.17095v2`), under standard Lean axioms:

* Finite preimage-intersection closure (`IsNonemptyPreimageInter`, `preimageFinInterColl`), the
  weak `csb`-base `CSBase.weak` and basic-preimage presentation `CSBase.weakBasic`, uniform
  `csb`-continuity of all defining maps (`CSBUniformContFun.ofWeak`,
  `CSBUniformContFun.ofWeakBasic`), equality of induced `cs`-topologies
  (`CSBase.weakBasic_toCSTopology_eq_weak_toCSTopology`), least `csb`-topology universal
  properties (`CSBase.weak_carrier_le_iff`, `CSBase.weak_toCSTopology_le_toCSTopology_iff`),
  and the initial-lift universal property (`CSBUniformContFun.exists_lift_weakBasic_iff`).
* Minimal-logic (`MIN`) preservation of `(Y_{i₀}, ∅_{Y_{i₀}})` and `(∅_{Y_{i₀}}, Y_{i₀})` under
  an inequality-injection `f_{i₀}` (`CompSubset.preimage_topSubset_of_isIneqInj`,
  `CompSubset.preimage_botSubset_of_isIneqInj`), yielding `CSBase.weakOfInj` without adjoining
  `1_X, 0_X`.
* Hausdorff `cs`-spaces (`CSTopology.IsHausdorff`) and `csb`-spaces (`CSBase.IsHausdorff`),
  co-separation (`CSBase.IsHausdorff.coseparatesPoints`), metric and discrete Hausdorff theorems
  (`CSBase.isHausdorff_ofMetric`, `CSTopology.isHausdorff_discrete`), and the `Bool` sharpness
  counterexample showing why `CompSubset.CanonDisj` rather than `CompSubset.LiteralDisj` is
  essential.

## Main declarations

* `Papers.«arxiv-2312.17095».IsNonemptyPreimageInter`,
  `Papers.«arxiv-2312.17095».preimageFinInterColl`,
  `Papers.«arxiv-2312.17095».CSBase.weakCarrier`, `Papers.«arxiv-2312.17095».CSBase.weak`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.ofWeak`.
* `Papers.«arxiv-2312.17095».CSBase.weakBasicCarrier`,
  `Papers.«arxiv-2312.17095».CSBase.weakBasic`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.ofWeakBasic`,
  `Papers.«arxiv-2312.17095».CSBase.weakBasic_toCSTopology_eq_weak_toCSTopology`,
  `Papers.«arxiv-2312.17095».CSBase.weak_carrier_le_iff`,
  `Papers.«arxiv-2312.17095».CSBase.weak_toCSTopology_le_toCSTopology_iff`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.exists_lift_weakBasic_iff`.
* `Papers.«arxiv-2312.17095».CompSubset.preimage_topSubset_of_isIneqInj`,
  `Papers.«arxiv-2312.17095».CompSubset.preimage_botSubset_of_isIneqInj`,
  `Papers.«arxiv-2312.17095».CSBase.weakOfInjCarrier`,
  `Papers.«arxiv-2312.17095».CSBase.weakOfInj`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.ofWeakOfInj`.
* `Papers.«arxiv-2312.17095».CSTopology.IsHausdorff`,
  `Papers.«arxiv-2312.17095».CSBase.IsHausdorff`,
  `Papers.«arxiv-2312.17095».CSBase.IsHausdorff.coseparatesPoints`,
  `Papers.«arxiv-2312.17095».CSBase.isHausdorff_ofMetric`,
  `Papers.«arxiv-2312.17095».CSTopology.isHausdorff_discrete`,
  `Papers.«arxiv-2312.17095».not_weak_toCSTopology_le_of_isCSContinuous_bool`,
  `Papers.«arxiv-2312.17095».not_exists_literalDisj_discrete_bool`.

## Source correspondence

* `main.tex`, Section 11 (`\label{sec: csbprod}`, lines 4230–4251):
  Proposition `\label{prp: weak}` and the `(\MIN)` injective-index weak base remark (lines
  4250–4251).
* `main.tex`, Section 12 (`\label{sec: concl}`, item 7, lines
  4330–4331): Hausdorff `cs`-spaces and `csb` co-separation.

## Source discrepancies / notes

* In Proposition `\label{prp: weak}` (line 4236),
  `\boldsymbol{\mathcal{T}}_{\boldsymbol{\mathcal{B}}_{i_k}}` is a notation typo for
  `\boldsymbol{\mathcal{T}}_{\boldsymbol{\mathcal{C}}_{i_k}}`, and `CSBase.weak` has covering `β_X`
  and `β_{∅_X}` unconditionally, while `IsCoveringInter` holds when every basic intersection is
  inhabited or co-total (in particular when every open in each `(𝒞 i).toCSTopology` is `1`-tight).
* On line 4230, `(CSBase.weak 𝒞 f hf).toCSTopology` is the least **`csb`-topology**
  (`𝒟.toCSTopology` for `𝒟 : CSBase X`) making every `f i` `cs`-continuous
  (`weak_toCSTopology_le_toCSTopology_iff`). For arbitrary `T : CSTopology X`,
  `(CSBase.weak 𝒞 f hf).carrier ≤ T.carrier` holds iff every `f i` is `cs`-continuous, and
  `G ∈ (CSBase.weak 𝒞 f hf).toCSTopology` implies `G ∈ T` when `G` is `1`-tight (or `T` is closed
  under shrinking negative parts), whereas without `1`-tightness
  `(CSBase.weak 𝒞 f hf).toCSTopology ≤ T` can fail
  (`not_weak_toCSTopology_le_of_isCSContinuous_bool`).
-/

public section

namespace Papers.arxiv_2312_17095

open scoped Papers.arxiv_2312_17095

universe u v w

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

/-! ### Nonempty finite intersections of complemented preimages -/

section PreimageFinInter

variable {X : Type u} [Ineq X] {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)]

/-- Inductive closure under nonempty finite intersections of complemented preimages
`f_i⁻¹(H_i)` with `H_i ∈ P i`. -/
inductive IsNonemptyPreimageInter (f : ∀ i : I, SetoidFun X (Y i))
    (hf : ∀ i : I, (f i).IsStronglyExtensional)
    (P : ∀ i : I, ExtSubset (CompSubset (Y i))) : CompSubset X → Prop where
  /-- A single complemented preimage `f_i⁻¹(H)` with `H ∈ P i`. -/
  | single (i : I) {H : CompSubset (Y i)} (hH : H ∈ P i) :
      IsNonemptyPreimageInter f hf P (CompSubset.preimage (f i) (hf i) H)
  /-- Binary intersection of two nonempty finite intersections of preimages. -/
  | inter {A B : CompSubset X} :
      IsNonemptyPreimageInter f hf P A → IsNonemptyPreimageInter f hf P B →
      IsNonemptyPreimageInter f hf P (A.inter B)

/-- Extensional collection of nonempty finite intersections of preimages `f_i⁻¹(H)` with
`H ∈ P i`. -/
def preimageFinInterColl (f : ∀ i : I, SetoidFun X (Y i))
    (hf : ∀ i : I, (f i).IsStronglyExtensional)
    (P : ∀ i : I, ExtSubset (CompSubset (Y i))) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred (IsNonemptyPreimageInter f hf P)

theorem preimageFinInterColl_def (f : ∀ i : I, SetoidFun X (Y i))
    (hf : ∀ i : I, (f i).IsStronglyExtensional)
    (P : ∀ i : I, ExtSubset (CompSubset (Y i))) (B : CompSubset X) :
    B ∈ preimageFinInterColl f hf P ↔ IsNonemptyPreimageInter f hf P B := by rfl

@[simp, grind =] theorem mem_preimageFinInterColl_iff {f : ∀ i : I, SetoidFun X (Y i)}
    {hf : ∀ i : I, (f i).IsStronglyExtensional}
    {P : ∀ i : I, ExtSubset (CompSubset (Y i))} {B : CompSubset X} :
    B ∈ preimageFinInterColl f hf P ↔ IsNonemptyPreimageInter f hf P B := by rfl

/-- Single preimages `f_i⁻¹(H)` with `H ∈ P i` belong to `preimageFinInterColl`. -/
theorem preimage_mem_preimageFinInterColl (f : ∀ i : I, SetoidFun X (Y i))
    (hf : ∀ i : I, (f i).IsStronglyExtensional)
    (P : ∀ i : I, ExtSubset (CompSubset (Y i))) (i : I) {H : CompSubset (Y i)} (hH : H ∈ P i) :
    CompSubset.preimage (f i) (hf i) H ∈ preimageFinInterColl f hf P :=
  IsNonemptyPreimageInter.single i hH

/-- `preimageFinInterColl` is closed under binary intersections. -/
theorem inter_mem_preimageFinInterColl {f : ∀ i : I, SetoidFun X (Y i)}
    {hf : ∀ i : I, (f i).IsStronglyExtensional}
    {P : ∀ i : I, ExtSubset (CompSubset (Y i))} {A B : CompSubset X}
    (hA : A ∈ preimageFinInterColl f hf P) (hB : B ∈ preimageFinInterColl f hf P) :
    A.inter B ∈ preimageFinInterColl f hf P :=
  IsNonemptyPreimageInter.inter hA hB

/-- Monotonicity of `preimageFinInterColl` in the target collections `P i`. -/
theorem preimageFinInterColl_mono {f : ∀ i : I, SetoidFun X (Y i)}
    {hf : ∀ i : I, (f i).IsStronglyExtensional}
    {P Q : ∀ i : I, ExtSubset (CompSubset (Y i))} (hPQ : ∀ i : I, P i ≤ Q i) :
    preimageFinInterColl f hf P ≤ preimageFinInterColl f hf Q := by
  intro B hB
  induction hB with
  | single i hH => exact IsNonemptyPreimageInter.single i (hPQ i hH)
  | inter _ _ ihA ihB => exact IsNonemptyPreimageInter.inter ihA ihB

private lemma compSubset_iInter_fin_one (g : Fin 1 → CompSubset X) :
    CompSubset.iInter g = g 0 := by
  ext x
  · simp [Fin.forall_fin_one]
  · simp [Fin.exists_fin_one]

private lemma compSubset_iInter_fin_succ {n : ℕ} (g : Fin (n + 1) → CompSubset X) :
    CompSubset.iInter g =
      (CompSubset.iInter fun k : Fin n ↦ g k.castSucc).inter (g (Fin.last n)) := by
  ext x
  · simp only [CompSubset.pos_iInter, CompSubset.pos_inter, ExtSubset.mem_iInter_iff,
      ExtSubset.mem_inter_iff]
    exact Fin.forall_fin_succ'
  · simp only [CompSubset.neg_iInter, CompSubset.neg_inter, ExtSubset.mem_iUnion_iff,
      ExtSubset.mem_union_iff]
    exact Fin.exists_fin_succ'

private lemma compSubset_iInter_fin_add {n₁ n₂ : ℕ} (g₁ : Fin n₁ → CompSubset X)
    (g₂ : Fin n₂ → CompSubset X) :
    (CompSubset.iInter g₁).inter (CompSubset.iInter g₂) =
      CompSubset.iInter (Fin.addCases g₁ g₂) := by
  ext x
  · simp only [CompSubset.pos_inter, CompSubset.pos_iInter, ExtSubset.mem_inter_iff,
      ExtSubset.mem_iInter_iff]
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨k, hk⟩
      by_cases hlt : k < n₁
      · have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k, hlt⟩ := rfl
        rw [hcast, Fin.addCases_left]; exact h₁ ⟨k, hlt⟩
      · have hge : n₁ ≤ k := Nat.le_of_not_lt hlt
        have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) =
            Fin.natAdd n₁ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩ :=
          Fin.ext (Nat.add_sub_cancel' hge).symm
        rw [hcast, Fin.addCases_right]; exact h₂ _
    · intro h
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · have ha := h (Fin.castAdd n₂ a); rwa [Fin.addCases_left] at ha
      · have hb := h (Fin.natAdd n₁ b); rwa [Fin.addCases_right] at hb
  · simp only [CompSubset.neg_inter, CompSubset.neg_iInter, ExtSubset.mem_union_iff,
      ExtSubset.mem_iUnion_iff]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd n₂ a, by rw [Fin.addCases_left]; exact ha⟩
      · exact ⟨Fin.natAdd n₁ b, by rw [Fin.addCases_right]; exact hb⟩
    · rintro ⟨⟨k, hk⟩, hmem⟩
      by_cases hlt : k < n₁
      · have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k, hlt⟩ := rfl
        rw [hcast, Fin.addCases_left] at hmem
        exact Or.inl ⟨⟨k, hlt⟩, hmem⟩
      · have hge : n₁ ≤ k := Nat.le_of_not_lt hlt
        have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) =
            Fin.natAdd n₁ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩ :=
          Fin.ext (Nat.add_sub_cancel' hge).symm
        rw [hcast, Fin.addCases_right] at hmem
        exact Or.inr ⟨_, hmem⟩

/-- Characterization of `IsNonemptyPreimageInter` via explicit positive-length finite
intersections `⋂_{k=1}^n f_{i_k}⁻¹(H_k)`. -/
theorem isNonemptyPreimageInter_iff_exists_iInter_fin (f : ∀ i : I, SetoidFun X (Y i))
    (hf : ∀ i : I, (f i).IsStronglyExtensional)
    (P : ∀ i : I, ExtSubset (CompSubset (Y i))) (B : CompSubset X) :
    IsNonemptyPreimageInter f hf P B ↔
      ∃ (n : ℕ) (_ : 0 < n) (p : Fin n → Σ i : I, CompSubset (Y i)),
        (∀ k : Fin n, (p k).2 ∈ P (p k).1) ∧
          B = CompSubset.iInter fun k ↦ CompSubset.preimage (f (p k).1) (hf (p k).1) (p k).2 := by
  constructor
  · intro hB
    induction hB with
    | @single i H hH =>
        refine ⟨1, Nat.one_pos, fun _ ↦ ⟨i, H⟩, fun _ ↦ hH, ?_⟩
        exact (compSubset_iInter_fin_one fun _ ↦ CompSubset.preimage (f i) (hf i) H).symm
    | inter _ _ ihA ihB =>
        rcases ihA with ⟨n₁, hn₁, p₁, hp₁, heq₁⟩
        rcases ihB with ⟨n₂, hn₂, p₂, hp₂, heq₂⟩
        let p : Fin (n₁ + n₂) → Σ i : I, CompSubset (Y i) := Fin.addCases p₁ p₂
        refine ⟨n₁ + n₂, Nat.add_pos_left hn₁ n₂, p, fun ⟨k, hk⟩ ↦ ?_, ?_⟩
        · by_cases hlt : k < n₁
          · have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k, hlt⟩ := rfl
            have hp : p ⟨k, hk⟩ = p₁ ⟨k, hlt⟩ := hcast ▸ Fin.addCases_left ⟨k, hlt⟩
            rw [hp]; exact hp₁ ⟨k, hlt⟩
          · have hge : n₁ ≤ k := Nat.le_of_not_lt hlt
            have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩ :=
              Fin.ext (Nat.add_sub_cancel' hge).symm
            have hp : p ⟨k, hk⟩ = p₂ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩ :=
              hcast ▸ Fin.addCases_right _
            rw [hp]; exact hp₂ _
        · rw [heq₁, heq₂, compSubset_iInter_fin_add]
          congr 1; funext ⟨k, hk⟩
          by_cases hlt : k < n₁
          · have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨k, hlt⟩ := rfl
            have hp : p ⟨k, hk⟩ = p₁ ⟨k, hlt⟩ := hcast ▸ Fin.addCases_left ⟨k, hlt⟩
            have hleft :
                Fin.addCases
                  (fun k₁ ↦ CompSubset.preimage (f (p₁ k₁).1) (hf (p₁ k₁).1) (p₁ k₁).2)
                  (fun k₂ ↦ CompSubset.preimage (f (p₂ k₂).1) (hf (p₂ k₂).1) (p₂ k₂).2)
                  (Fin.castAdd n₂ ⟨k, hlt⟩) =
                CompSubset.preimage (f (p₁ ⟨k, hlt⟩).1) (hf (p₁ ⟨k, hlt⟩).1)
                  (p₁ ⟨k, hlt⟩).2 :=
              Fin.addCases_left ⟨k, hlt⟩
            rw [hcast, hleft, ← hcast, hp]
          · have hge : n₁ ≤ k := Nat.le_of_not_lt hlt
            have hcast : (⟨k, hk⟩ : Fin (n₁ + n₂)) =
                Fin.natAdd n₁ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩ :=
              Fin.ext (Nat.add_sub_cancel' hge).symm
            have hp : p ⟨k, hk⟩ = p₂ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩ :=
              hcast ▸ Fin.addCases_right _
            have hright :
                Fin.addCases
                  (fun k₁ ↦ CompSubset.preimage (f (p₁ k₁).1) (hf (p₁ k₁).1) (p₁ k₁).2)
                  (fun k₂ ↦ CompSubset.preimage (f (p₂ k₂).1) (hf (p₂ k₂).1) (p₂ k₂).2)
                  (Fin.natAdd n₁ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩) =
                CompSubset.preimage (f (p₂ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩).1)
                  (hf (p₂ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩).1)
                  (p₂ ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩).2 :=
              Fin.addCases_right ⟨k - n₁, Nat.sub_lt_left_of_lt_add hge hk⟩
            rw [hcast, hright, ← hcast, hp]
  · rintro ⟨n, hn, p, hp, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    induction m with
    | zero =>
        rw [compSubset_iInter_fin_one]
        exact IsNonemptyPreimageInter.single (p 0).1 (hp 0)
    | succ m ih =>
        rw [compSubset_iInter_fin_succ]
        exact IsNonemptyPreimageInter.inter
          (ih (Nat.succ_pos m) (fun k : Fin (m + 1) ↦ p k.castSucc)
            (fun k : Fin (m + 1) ↦ hp k.castSucc))
          (IsNonemptyPreimageInter.single (p (Fin.last (m + 1))).1 (hp (Fin.last (m + 1))))

end PreimageFinInter

/-! ### Weak `csb`-topology and uniform continuity (`CSBase.weak`) -/

namespace CSBase

section WeakTopology

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

/-- Carrier of the weak `csb`-base on `X`: nonempty finite intersections of open preimages
`f_{i_k}⁻¹(H_k)` (`H_k ∈ (𝒞 i_k).toCSTopology`), together with `(X, ∅_X)` and `(∅_X, X)`. -/
def weakCarrier : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun B ↦
    B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) ∨
      B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X

theorem weakCarrier_def (B : CompSubset X) :
    B ∈ weakCarrier 𝒞 f hf ↔
      B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) ∨
        B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X := by rfl

@[simp, grind =] theorem mem_weakCarrier_iff {B : CompSubset X} :
    B ∈ weakCarrier 𝒞 f hf ↔
      B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) ∨
        B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X := by rfl

/-- `(X, ∅_X)` belongs to `weakCarrier`. -/
theorem topSubset_mem_weakCarrier : CompSubset.topSubset X ∈ weakCarrier 𝒞 f hf :=
  Or.inr (Or.inl rfl)

/-- `(∅_X, X)` belongs to `weakCarrier`. -/
theorem botSubset_mem_weakCarrier : CompSubset.botSubset X ∈ weakCarrier 𝒞 f hf :=
  Or.inr (Or.inr rfl)

/-- Every open preimage `f_i⁻¹(H)` with `H ∈ (𝒞 i).toCSTopology` belongs to `weakCarrier`. -/
theorem preimage_mem_weakCarrier (i : I) {H : CompSubset (Y i)}
    (hH : H ∈ (𝒞 i).toCSTopology) :
    CompSubset.preimage (f i) (hf i) H ∈ weakCarrier 𝒞 f hf :=
  Or.inl (preimage_mem_preimageFinInterColl f hf (fun j ↦ (𝒞 j).toCSTopology.carrier) i hH)

/-- Every basic preimage `f_i⁻¹(C)` with `C ∈ (𝒞 i).carrier` belongs to `weakCarrier`. -/
theorem preimage_carrier_mem_weakCarrier (i : I) {C : CompSubset (Y i)}
    (hC : C ∈ (𝒞 i).carrier) :
    CompSubset.preimage (f i) (hf i) C ∈ weakCarrier 𝒞 f hf :=
  preimage_mem_weakCarrier 𝒞 f hf i ((𝒞 i).base_mem_toCSTopology hC)

/-- `weakCarrier` is closed under binary intersection. -/
theorem inter_mem_weakCarrier {A B : CompSubset X}
    (hA : A ∈ weakCarrier 𝒞 f hf) (hB : B ∈ weakCarrier 𝒞 f hf) :
    A.inter B ∈ weakCarrier 𝒞 f hf := by
  rcases hA with hA | rfl | rfl
  · rcases hB with hB | rfl | rfl
    · exact Or.inl (inter_mem_preimageFinInterColl hA hB)
    · rw [← CompSubset.inf_eq_inter, ← CompSubset.top_eq_topSubset, inf_top_eq]
      exact Or.inl hA
    · rw [← CompSubset.inf_eq_inter, ← CompSubset.bot_eq_botSubset, inf_bot_eq]
      exact botSubset_mem_weakCarrier 𝒞 f hf
  · rw [CompSubset.topSubset_inter]; exact hB
  · rw [CompSubset.botSubset_inter]; exact botSubset_mem_weakCarrier 𝒞 f hf

/-- Explicit finite-intersection characterization of `weakCarrier`. -/
theorem mem_weakCarrier_iff_fin {B : CompSubset X} :
    B ∈ weakCarrier 𝒞 f hf ↔
      (∃ (n : ℕ) (_ : 0 < n) (p : Fin n → Σ i : I, CompSubset (Y i)),
        (∀ k : Fin n, (p k).2 ∈ (𝒞 (p k).1).toCSTopology) ∧
          B = CompSubset.iInter fun k ↦ CompSubset.preimage (f (p k).1) (hf (p k).1) (p k).2) ∨
        B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X := by
  rw [mem_weakCarrier_iff, mem_preimageFinInterColl_iff,
    isNonemptyPreimageInter_iff_exists_iInter_fin]
  rfl

/-- The weak `csb`-base on `X` induced by `(𝒞 i, f i)` with uniform `β_X` and `β_{∅_X}` and
exact intersection modulus `β_{B, B'}(x) := B ∩ B'`. -/
def weak : CSBase X where
  carrier := weakCarrier 𝒞 f hf
  βX _ := ⟨CompSubset.topSubset X, topSubset_mem_weakCarrier 𝒞 f hf⟩
  βX_congr _ _ _ := rfl
  βEmpty _ := ⟨CompSubset.botSubset X, botSubset_mem_weakCarrier 𝒞 f hf⟩
  βInter B C _ := ⟨B.1.inter C.1, inter_mem_weakCarrier 𝒞 f hf B.2 C.2⟩
  βInter_congr _ _ _ _ _ := rfl
  mem_pos_βX x := ExtSubset.mem_univ x
  mem_pos_βEmpty x := x.2
  βEmpty_le _ := le_rfl
  mem_pos_βInter _ _ z := z.2
  βInter_le _ _ _ := le_rfl

@[simp, grind =] theorem carrier_weak : (weak 𝒞 f hf).carrier = weakCarrier 𝒞 f hf := by rfl

@[simp, grind =] theorem val_weak_βX (x : X) :
    ((weak 𝒞 f hf).βX x).1 = CompSubset.topSubset X := by rfl

@[simp, grind =] theorem val_weak_βEmpty (u : ↥(ExtSubset.extEmpty X)) :
    ((weak 𝒞 f hf).βEmpty u).1 = CompSubset.botSubset X := by rfl

@[simp, grind =] theorem val_weak_βInter (B C : ↥(weak 𝒞 f hf).carrier)
    (z : ↥(B.1.pos.inter C.1.pos)) :
    ((weak 𝒞 f hf).βInter B C z).1 = B.1.inter C.1 := by rfl

/-- `β_X` of `CSBase.weak` is always covering. -/
theorem isCoveringTop_weak : (weak 𝒞 f hf).IsCoveringTop := (weak 𝒞 f hf).isCoveringTop

/-- `β_{∅_X}` of `CSBase.weak` is always covering. -/
theorem isCoveringBot_weak : (weak 𝒞 f hf).IsCoveringBot := (weak 𝒞 f hf).isCoveringBot

/-- Exact criterion for `IsCoveringInter` on `CSBase.weak`: every pairwise intersection of basic
subsets is either inhabited or co-total (`(B ∩ C)⁰ = univ X`). -/
theorem isCoveringInter_weak_iff :
    (weak 𝒞 f hf).IsCoveringInter ↔
      ∀ B C : ↥(weak 𝒞 f hf).carrier,
        (B.1.inter C.1).IsInhabited ∨ (B.1.inter C.1).neg = ExtSubset.univ X := by
  rw [isCoveringInter_iff_iInter_neg_le]
  constructor
  · intro h B C
    by_cases hi : (B.1.inter C.1).IsInhabited
    · exact Or.inl hi
    · refine Or.inr (ExtSubset.ext fun y ↦ ⟨fun _ ↦ ExtSubset.mem_univ y, fun _ ↦ ?_⟩)
      exact h B C (ExtSubset.mem_iInter_iff.mpr fun z ↦ False.elim (hi ⟨z.1, z.2⟩))
  · intro h B C y hy
    rcases h B C with ⟨z, hz⟩ | huniv
    · have hm := ExtSubset.mem_iInter_iff.mp hy ⟨z, hz⟩
      rwa [val_weak_βInter] at hm
    · change y ∈ (B.1.inter C.1).neg
      rw [huniv]
      exact ExtSubset.mem_univ y

omit [IsExtIneq X] in
private lemma isOneTight_of_isNonemptyPreimageInter
    (ht : ∀ (i : I) {H : CompSubset (Y i)}, H ∈ (𝒞 i).toCSTopology → H.IsOneTight)
    {B : CompSubset X}
    (hB : B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier)) :
    B.IsOneTight := by
  induction hB with
  | single i hH =>
      intro x hx
      exact ExtSubset.mem_preimage_iff.mpr
        (ht i hH (f i x) fun hfx ↦ hx (ExtSubset.mem_preimage_iff.mpr hfx))
  | inter _ _ ihA ihB => exact ihA.inter ihB

/-- When every open complemented subset in each `(𝒞 i).toCSTopology` is `1`-tight, `CSBase.weak`
has covering base-moduli `(β_X, β_{∅_X}, β_ℬ)`. -/
theorem isCovering_weak_of_forall_isOneTight
    (ht : ∀ (i : I) {H : CompSubset (Y i)}, H ∈ (𝒞 i).toCSTopology → H.IsOneTight) :
    (weak 𝒞 f hf).IsCovering := by
  refine (weak 𝒞 f hf).isCovering_of_forall_isOneTight fun B hB ↦ ?_
  rw [carrier_weak, mem_weakCarrier_iff] at hB
  rcases hB with hB | rfl | rfl
  · exact isOneTight_of_isNonemptyPreimageInter 𝒞 f hf ht hB
  · intro x hx; exact False.elim (hx (ExtSubset.mem_univ x))
  · intro x _; exact ExtSubset.mem_univ x

end WeakTopology

end CSBase

section WeakUniformCont

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

/-- Each `f i` is uniformly `csb`-continuous from `CSBase.weak 𝒞 f hf` to `𝒞 i` with uniform
modulus `C ↦ (f i)⁻¹(C)`. -/
def CSBUniformContFun.ofWeak (i : I) :
    CSBUniformContFun (CSBase.weak 𝒞 f hf) (𝒞 i) :=
  CSBUniformContFun.ofMod (f i) (hf i)
    (fun C ↦ ⟨CompSubset.preimage (f i) (hf i) C.1, by
      rw [CSBase.carrier_weak]
      exact CSBase.preimage_carrier_mem_weakCarrier 𝒞 f hf i
        ((CSBase.mem_baseRange_iff.mp C.2).1)⟩)
    (fun _ _ hx ↦ ExtSubset.mem_preimage_iff.mpr hx)
    (fun _ ↦ le_rfl)

theorem CSBUniformContFun.ofWeak_apply (i : I) (x : X) :
    CSBUniformContFun.ofWeak 𝒞 f hf i x = f i x := by rfl

@[simp, grind =] theorem CSBUniformContFun.toSetoidFun_ofWeak (i : I) :
    (CSBUniformContFun.ofWeak 𝒞 f hf i).toSetoidFun = f i := by rfl

theorem CSBUniformContFun.val_mod_ofWeak (i : I)
    (C : ↥((𝒞 i).baseRange (CSBUniformContFun.ofWeak 𝒞 f hf i).toSetoidFun)) :
    ((CSBUniformContFun.ofWeak 𝒞 f hf i).mod C).1 = CompSubset.preimage (f i) (hf i) C.1 := by
  rfl

/-- Every `f i` is `cs`-continuous between the `CSTopology` structures induced by `CSBase.weak`
and `𝒞 i`. -/
theorem CSBase.isCSContinuous_weak (i : I) :
    IsCSContinuous (CSBase.weak 𝒞 f hf).toCSTopology (𝒞 i).toCSTopology (f i) :=
  (CSBUniformContFun.ofWeak 𝒞 f hf i).toCSBContFun.isCSContinuous

end WeakUniformCont

/-! ### Basic-preimage weak base (`CSBase.weakBasic`) and universal properties -/

namespace CSBase

section WeakBasicAndUniversal

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

/-- Carrier of the basic-preimage weak base: nonempty finite intersections of preimages
`f_{i_k}⁻¹(C_k)` with `C_k ∈ (𝒞 i_k).carrier`, together with `(X, ∅_X)` and `(∅_X, X)`. -/
def weakBasicCarrier : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun B ↦
    B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).carrier) ∨
      B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X

theorem weakBasicCarrier_def (B : CompSubset X) :
    B ∈ weakBasicCarrier 𝒞 f hf ↔
      B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).carrier) ∨
        B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X := by rfl

@[simp, grind =] theorem mem_weakBasicCarrier_iff {B : CompSubset X} :
    B ∈ weakBasicCarrier 𝒞 f hf ↔
      B ∈ preimageFinInterColl f hf (fun i ↦ (𝒞 i).carrier) ∨
        B = CompSubset.topSubset X ∨ B = CompSubset.botSubset X := by rfl

/-- `(X, ∅_X)` belongs to `weakBasicCarrier`. -/
theorem topSubset_mem_weakBasicCarrier : CompSubset.topSubset X ∈ weakBasicCarrier 𝒞 f hf :=
  Or.inr (Or.inl rfl)

/-- `(∅_X, X)` belongs to `weakBasicCarrier`. -/
theorem botSubset_mem_weakBasicCarrier : CompSubset.botSubset X ∈ weakBasicCarrier 𝒞 f hf :=
  Or.inr (Or.inr rfl)

/-- Every basic preimage `f_i⁻¹(C)` with `C ∈ (𝒞 i).carrier` belongs to `weakBasicCarrier`. -/
theorem preimage_mem_weakBasicCarrier (i : I) {C : CompSubset (Y i)} (hC : C ∈ (𝒞 i).carrier) :
    CompSubset.preimage (f i) (hf i) C ∈ weakBasicCarrier 𝒞 f hf :=
  Or.inl (preimage_mem_preimageFinInterColl f hf (fun j ↦ (𝒞 j).carrier) i hC)

/-- `weakBasicCarrier` is closed under binary intersection. -/
theorem inter_mem_weakBasicCarrier {A B : CompSubset X}
    (hA : A ∈ weakBasicCarrier 𝒞 f hf) (hB : B ∈ weakBasicCarrier 𝒞 f hf) :
    A.inter B ∈ weakBasicCarrier 𝒞 f hf := by
  rcases hA with hA | rfl | rfl
  · rcases hB with hB | rfl | rfl
    · exact Or.inl (inter_mem_preimageFinInterColl hA hB)
    · rw [← CompSubset.inf_eq_inter, ← CompSubset.top_eq_topSubset, inf_top_eq]
      exact Or.inl hA
    · rw [← CompSubset.inf_eq_inter, ← CompSubset.bot_eq_botSubset, inf_bot_eq]
      exact botSubset_mem_weakBasicCarrier 𝒞 f hf
  · rw [CompSubset.topSubset_inter]; exact hB
  · rw [CompSubset.botSubset_inter]; exact botSubset_mem_weakBasicCarrier 𝒞 f hf

/-- Inclusion `weakBasicCarrier 𝒞 f hf ≤ weakCarrier 𝒞 f hf`. -/
theorem weakBasicCarrier_le_weakCarrier :
    weakBasicCarrier 𝒞 f hf ≤ weakCarrier 𝒞 f hf := by
  intro B hB
  rcases hB with hB | htop | hbot
  · exact Or.inl (preimageFinInterColl_mono (fun i _ hC ↦ (𝒞 i).base_mem_toCSTopology hC) hB)
  · exact Or.inr (Or.inl htop)
  · exact Or.inr (Or.inr hbot)

/-- Basic-preimage presentation of the weak `csb`-base on `X` using `C_k ∈ (𝒞 i_k).carrier`. -/
def weakBasic : CSBase X where
  carrier := weakBasicCarrier 𝒞 f hf
  βX _ := ⟨CompSubset.topSubset X, topSubset_mem_weakBasicCarrier 𝒞 f hf⟩
  βX_congr _ _ _ := rfl
  βEmpty _ := ⟨CompSubset.botSubset X, botSubset_mem_weakBasicCarrier 𝒞 f hf⟩
  βInter B C _ := ⟨B.1.inter C.1, inter_mem_weakBasicCarrier 𝒞 f hf B.2 C.2⟩
  βInter_congr _ _ _ _ _ := rfl
  mem_pos_βX x := ExtSubset.mem_univ x
  mem_pos_βEmpty x := x.2
  βEmpty_le _ := le_rfl
  mem_pos_βInter _ _ z := z.2
  βInter_le _ _ _ := le_rfl

@[simp, grind =] theorem carrier_weakBasic :
    (weakBasic 𝒞 f hf).carrier = weakBasicCarrier 𝒞 f hf := by rfl

@[simp, grind =] theorem val_weakBasic_βX (x : X) :
    ((weakBasic 𝒞 f hf).βX x).1 = CompSubset.topSubset X := by rfl

@[simp, grind =] theorem val_weakBasic_βEmpty (u : ↥(ExtSubset.extEmpty X)) :
    ((weakBasic 𝒞 f hf).βEmpty u).1 = CompSubset.botSubset X := by rfl

@[simp, grind =] theorem val_weakBasic_βInter (B C : ↥(weakBasic 𝒞 f hf).carrier)
    (z : ↥(B.1.pos.inter C.1.pos)) :
    ((weakBasic 𝒞 f hf).βInter B C z).1 = B.1.inter C.1 := by rfl

/-- When every basic subset in each `(𝒞 i).carrier` is `1`-tight, `CSBase.weakBasic` has
covering base-moduli. -/
theorem isCovering_weakBasic_of_forall_isOneTight
    (ht : ∀ (i : I) {C : CompSubset (Y i)}, C ∈ (𝒞 i).carrier → C.IsOneTight) :
    (weakBasic 𝒞 f hf).IsCovering := by
  refine (weakBasic 𝒞 f hf).isCovering_of_forall_isOneTight fun B hB ↦ ?_
  rw [carrier_weakBasic, mem_weakBasicCarrier_iff] at hB
  rcases hB with hB | rfl | rfl
  · induction hB with
    | single i hC =>
        intro x hx
        exact ExtSubset.mem_preimage_iff.mpr
          (ht i hC (f i x) fun hfx ↦ hx (ExtSubset.mem_preimage_iff.mpr hfx))
    | inter _ _ ihA ihB => exact ihA.inter ihB
  · intro x hx; exact False.elim (hx (ExtSubset.mem_univ x))
  · intro x _; exact ExtSubset.mem_univ x

end WeakBasicAndUniversal

end CSBase

section WeakBasicCont

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

/-- Each `f i` is uniformly `csb`-continuous from `CSBase.weakBasic 𝒞 f hf` to `𝒞 i` with
uniform modulus `C ↦ (f i)⁻¹(C)`. -/
def CSBUniformContFun.ofWeakBasic (i : I) :
    CSBUniformContFun (CSBase.weakBasic 𝒞 f hf) (𝒞 i) :=
  CSBUniformContFun.ofMod (f i) (hf i)
    (fun C ↦ ⟨CompSubset.preimage (f i) (hf i) C.1, by
      rw [CSBase.carrier_weakBasic]
      exact CSBase.preimage_mem_weakBasicCarrier 𝒞 f hf i
        ((CSBase.mem_baseRange_iff.mp C.2).1)⟩)
    (fun _ _ hx ↦ ExtSubset.mem_preimage_iff.mpr hx)
    (fun _ ↦ le_rfl)

theorem CSBUniformContFun.ofWeakBasic_apply (i : I) (x : X) :
    CSBUniformContFun.ofWeakBasic 𝒞 f hf i x = f i x := by rfl

@[simp, grind =] theorem CSBUniformContFun.toSetoidFun_ofWeakBasic (i : I) :
    (CSBUniformContFun.ofWeakBasic 𝒞 f hf i).toSetoidFun = f i := by rfl

theorem CSBUniformContFun.val_mod_ofWeakBasic (i : I)
    (C : ↥((𝒞 i).baseRange (CSBUniformContFun.ofWeakBasic 𝒞 f hf i).toSetoidFun)) :
    ((CSBUniformContFun.ofWeakBasic 𝒞 f hf i).mod C).1 =
      CompSubset.preimage (f i) (hf i) C.1 := by
  rfl

end WeakBasicCont

namespace CSBase

section TopologyEqAndUniversal

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

private lemma weakBasic_isOpen_of_mem_weakCarrier {B : CompSubset X}
    (hB : B ∈ weakCarrier 𝒞 f hf) : (weakBasic 𝒞 f hf).IsOpen B := by
  rw [mem_weakCarrier_iff] at hB
  rcases hB with hB | rfl | rfl
  · induction hB with
    | @single i H hH =>
        rw [isOpen_def]
        intro x hx
        have hfx : f i x ∈ H.pos := ExtSubset.mem_preimage_iff.mp hx
        have hopen : (𝒞 i).IsOpen H := (𝒞 i).mem_toCSTopology_iff.mp hH
        rcases (isOpen_def _ _).mp hopen (f i x) hfx with ⟨C, hC, hfxC, hCH⟩
        refine ⟨CompSubset.preimage (f i) (hf i) C, ?_, ?_, CompSubset.preimage_mono (hf i) hCH⟩
        · rw [carrier_weakBasic]
          exact preimage_mem_weakBasicCarrier 𝒞 f hf i hC
        · exact ExtSubset.mem_preimage_iff.mpr hfxC
    | inter _ _ ihA ihB => exact ihA.inter ihB
  · exact (weakBasic 𝒞 f hf).isOpen_topSubset
  · exact (weakBasic 𝒞 f hf).isOpen_botSubset

/-- `CSBase.weakBasic` and `CSBase.weak` induce the exact same `CSTopology` on `X`. -/
theorem weakBasic_toCSTopology_eq_weak_toCSTopology :
    (weakBasic 𝒞 f hf).toCSTopology = (weak 𝒞 f hf).toCSTopology := by
  ext G
  simp only [mem_toCSTopology_iff, isOpen_def]
  constructor
  · intro hG x hx
    rcases hG x hx with ⟨B, hB, hxB, hBG⟩
    rw [carrier_weakBasic] at hB
    exact ⟨B, (carrier_weak 𝒞 f hf).symm ▸ weakBasicCarrier_le_weakCarrier 𝒞 f hf hB, hxB, hBG⟩
  · intro hG x hx
    rcases hG x hx with ⟨B, hB, hxB, hBG⟩
    rw [carrier_weak] at hB
    rcases (isOpen_def _ _).mp (weakBasic_isOpen_of_mem_weakCarrier 𝒞 f hf hB) x hxB with
      ⟨B₀, hB₀, hxB₀, hB₀B⟩
    exact ⟨B₀, hB₀, hxB₀, hB₀B.trans hBG⟩

/-- For any `T : CSTopology X`, `(CSBase.weak 𝒞 f hf).carrier ≤ T.carrier` holds iff every `f i`
is `cs`-continuous from `T` to `(𝒞 i).toCSTopology`. -/
theorem weak_carrier_le_iff (T : CSTopology X) :
    (weak 𝒞 f hf).carrier ≤ T.carrier ↔ ∀ i : I, IsCSContinuous T (𝒞 i).toCSTopology (f i) := by
  constructor
  · intro hle i
    refine ⟨hf i, fun H hH ↦ hle ?_⟩
    rw [carrier_weak]
    exact preimage_mem_weakCarrier 𝒞 f hf i hH
  · intro hcont B hB
    rw [carrier_weak, mem_weakCarrier_iff] at hB
    rcases hB with hB | rfl | rfl
    · induction hB with
      | single i hH => exact (hcont i).preimage_mem hH
      | inter _ _ ihA ihB => exact T.inter_mem ihA ihB
    · exact T.topSubset_mem
    · exact T.botSubset_mem

/-- Any `1`-tight element of `(CSBase.weak 𝒞 f hf).toCSTopology` belongs to every `T : CSTopology X`
making all `f i` `cs`-continuous. -/
theorem mem_of_mem_weak_toCSTopology_of_isOneTight (T : CSTopology X)
    (hcont : ∀ i : I, IsCSContinuous T (𝒞 i).toCSTopology (f i))
    {G : CompSubset X} (hG : G ∈ (weak 𝒞 f hf).toCSTopology) (ht : G.IsOneTight) :
    G ∈ T := by
  have hcarrier : (weak 𝒞 f hf).carrier ≤ T.carrier := (weak_carrier_le_iff 𝒞 f hf T).mpr hcont
  rcases ((weak 𝒞 f hf).isOpen_iff_nonempty_openMod G).mp
      ((weak 𝒞 f hf).mem_toCSTopology_iff.mp hG) with ⟨op⟩
  rw [op.isCovering_def.mp (op.isCovering_of_isOneTight ht)]
  exact T.iUnion_mem fun x ↦ hcarrier (op x).2

/-- Least `cs`-topology property for `T : CSTopology X` closed under shrinking negative parts
(holding in particular for every `csb`-topology `𝒟.toCSTopology`). -/
theorem weak_toCSTopology_le_iff_of_shrinkingNeg (T : CSTopology X)
    (hneg : ∀ ⦃U V : CompSubset X⦄, U ∈ T → U.pos = V.pos → U ≤ V → V ∈ T) :
    (weak 𝒞 f hf).toCSTopology ≤ T ↔ ∀ i : I, IsCSContinuous T (𝒞 i).toCSTopology (f i) := by
  constructor
  · intro hle i
    have hci := isCSContinuous_weak 𝒞 f hf i
    exact ⟨hf i, fun _ hH ↦ hle (hci.preimage_mem hH)⟩
  · intro hcont G hG
    have hcarrier : (weak 𝒞 f hf).carrier ≤ T.carrier := (weak_carrier_le_iff 𝒞 f hf T).mpr hcont
    rcases ((weak 𝒞 f hf).isOpen_iff_nonempty_openMod G).mp
        ((weak 𝒞 f hf).mem_toCSTopology_iff.mp hG) with ⟨op⟩
    exact hneg (T.iUnion_mem fun x ↦ hcarrier (op x).2) op.pos_iUnion op.iUnion_le

/-- Least `csb`-topology universal property: for any `𝒟 : CSBase X`,
`(CSBase.weak 𝒞 f hf).toCSTopology ≤ 𝒟.toCSTopology` iff every `f i` is `cs`-continuous from
`𝒟.toCSTopology` to `(𝒞 i).toCSTopology`. -/
theorem weak_toCSTopology_le_toCSTopology_iff (𝒟 : CSBase X) :
    (weak 𝒞 f hf).toCSTopology ≤ 𝒟.toCSTopology ↔
      ∀ i : I, IsCSContinuous 𝒟.toCSTopology (𝒞 i).toCSTopology (f i) :=
  weak_toCSTopology_le_iff_of_shrinkingNeg 𝒞 f hf 𝒟.toCSTopology fun U V hU hpos hUV ↦ by
    rw [mem_toCSTopology_iff, isOpen_def] at hU ⊢
    intro x hx
    rcases hU x (hpos.symm ▸ hx) with ⟨B, hB, hxB, hBU⟩
    exact ⟨B, hB, hxB, hBU.trans hUV⟩

end TopologyEqAndUniversal

end CSBase

section WeakBasicInitialLift

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

private lemma exists_lift_weakBasic_mod
    {Z : Type*} [Ineq Z] [IsExtIneq Z] (ℰ : CSBase Z)
    (htop : CompSubset.topSubset Z ∈ ℰ.carrier)
    (hbot : CompSubset.botSubset Z ∈ ℰ.carrier)
    (hinter : ∀ ⦃E₁ E₂ : CompSubset Z⦄,
      E₁ ∈ ℰ.carrier → E₂ ∈ ℰ.carrier → E₁.inter E₂ ∈ ℰ.carrier)
    (g : SetoidFun Z X) (hg : g.IsStronglyExtensional)
    (F : ∀ i : I, CSBUniformContFun ℰ (𝒞 i))
    (hF : ∀ i : I, (F i).toSetoidFun ≈ (f i).comp g)
    (B : ↥((CSBase.weakBasic 𝒞 f hf).baseRange g)) :
    ∃ E : ↥ℰ.carrier,
      E.1 ≤ CompSubset.preimage g hg B.1 ∧ ∀ z : Z, g z ∈ B.1.pos → z ∈ E.1.pos := by
  have hBmem : B.1 ∈ CSBase.weakBasicCarrier 𝒞 f hf :=
    (CSBase.carrier_weakBasic 𝒞 f hf) ▸ (CSBase.mem_baseRange_iff.mp B.2).1
  rcases (CSBase.mem_weakBasicCarrier_iff 𝒞 f hf).mp hBmem with hB | htopB | hbotB
  · rcases (CSBase.mem_baseRange_iff.mp B.2).2 with ⟨z₀, hz₀⟩
    suffices h : ∀ {A : CompSubset X},
        IsNonemptyPreimageInter f hf (fun i ↦ (𝒞 i).carrier) A →
        (∃ z : Z, g z ∈ A.pos) →
        ∃ E : ↥ℰ.carrier,
          E.1 ≤ CompSubset.preimage g hg A ∧ ∀ z : Z, g z ∈ A.pos → z ∈ E.1.pos from
      h hB ⟨z₀, hz₀⟩
    intro A hA hzA
    induction hA with
    | @single i C hC =>
        rcases hzA with ⟨z₁, hz₁⟩
        have hfgz : (F i) z₁ ≈ f i (g z₁) := hF i z₁
        have hFz₁ : (F i) z₁ ∈ C.pos := C.pos.isExt (Setoid.symm hfgz)
          (ExtSubset.mem_preimage_iff.mp hz₁)
        let CR : ↥((𝒞 i).baseRange (F i).toSetoidFun) :=
          ⟨C, CSBase.mem_baseRange_iff.mpr ⟨hC, z₁, hFz₁⟩⟩
        refine ⟨(F i).mod CR, ?_, fun z hz ↦ ?_⟩
        · have hmod := (F i).mod_le_preimage CR
          have hcongr : CompSubset.preimage (F i).toSetoidFun (F i).isStronglyExtensional C =
              CompSubset.preimage ((f i).comp g) ((hf i).comp hg) C :=
            CompSubset.preimage_congr (hF i) C
          have hcomp : CompSubset.preimage ((f i).comp g) ((hf i).comp hg) C =
              CompSubset.preimage g hg (CompSubset.preimage (f i) (hf i) C) :=
            CompSubset.preimage_comp (f i) (hf i) g hg C
          exact hmod.trans (hcongr.trans hcomp).le
        · have hfg : (F i) z ≈ f i (g z) := hF i z
          have hFz : (F i) z ∈ C.pos := C.pos.isExt (Setoid.symm hfg)
            (ExtSubset.mem_preimage_iff.mp hz)
          exact (F i).mem_pos_mod CR hFz
    | @inter A₁ A₂ _ _ ih₁ ih₂ =>
        rcases hzA with ⟨z₁, hz₁, hz₂⟩
        rcases ih₁ ⟨z₁, hz₁⟩ with ⟨E₁, hE₁le, hE₁pos⟩
        rcases ih₂ ⟨z₁, hz₂⟩ with ⟨E₂, hE₂le, hE₂pos⟩
        refine ⟨⟨E₁.1.inter E₂.1, hinter E₁.2 E₂.2⟩, ?_, fun z hz ↦ ⟨hE₁pos z hz.1, hE₂pos z hz.2⟩⟩
        rw [CompSubset.preimage_inter]
        exact compSubset_le_inter (inf_le_left.trans hE₁le) (inf_le_right.trans hE₂le)
  · refine ⟨⟨CompSubset.topSubset Z, htop⟩, ?_, fun z _ ↦ ExtSubset.mem_univ z⟩
    rw [htopB, CompSubset.preimage_topSubset]
  · refine ⟨⟨CompSubset.botSubset Z, hbot⟩, ?_, fun z hz ↦ ?_⟩
    · rw [hbotB, CompSubset.preimage_botSubset]
    · rw [hbotB, CompSubset.pos_botSubset] at hz
      exact False.elim (ExtSubset.notMem_extEmpty (g z) hz)

/-- Explicit uniform lift of `g : SetoidFun Z X` into `CSBase.weakBasic 𝒞 f hf` from uniform
lifts `(F i)` of `(f i).comp g`. -/
noncomputable def CSBUniformContFun.liftWeakBasic
    {Z : Type*} [Ineq Z] [IsExtIneq Z] (ℰ : CSBase Z)
    (htop : CompSubset.topSubset Z ∈ ℰ.carrier)
    (hbot : CompSubset.botSubset Z ∈ ℰ.carrier)
    (hinter : ∀ ⦃E₁ E₂ : CompSubset Z⦄,
      E₁ ∈ ℰ.carrier → E₂ ∈ ℰ.carrier → E₁.inter E₂ ∈ ℰ.carrier)
    (g : SetoidFun Z X) (hg : g.IsStronglyExtensional)
    (F : ∀ i : I, CSBUniformContFun ℰ (𝒞 i))
    (hF : ∀ i : I, (F i).toSetoidFun ≈ (f i).comp g) :
    CSBUniformContFun ℰ (CSBase.weakBasic 𝒞 f hf) :=
  CSBUniformContFun.ofMod g hg
    (fun B ↦ Classical.choose (exists_lift_weakBasic_mod 𝒞 f hf ℰ htop hbot hinter g hg F hF B))
    (fun B _ hz ↦
      (Classical.choose_spec
        (exists_lift_weakBasic_mod 𝒞 f hf ℰ htop hbot hinter g hg F hF B)).2 _ hz)
    (fun B ↦
      (Classical.choose_spec
        (exists_lift_weakBasic_mod 𝒞 f hf ℰ htop hbot hinter g hg F hF B)).1)

@[simp] theorem CSBUniformContFun.liftWeakBasic_apply
    {Z : Type*} [Ineq Z] [IsExtIneq Z] (ℰ : CSBase Z)
    (htop : CompSubset.topSubset Z ∈ ℰ.carrier)
    (hbot : CompSubset.botSubset Z ∈ ℰ.carrier)
    (hinter : ∀ ⦃E₁ E₂ : CompSubset Z⦄,
      E₁ ∈ ℰ.carrier → E₂ ∈ ℰ.carrier → E₁.inter E₂ ∈ ℰ.carrier)
    (g : SetoidFun Z X) (hg : g.IsStronglyExtensional)
    (F : ∀ i : I, CSBUniformContFun ℰ (𝒞 i))
    (hF : ∀ i : I, (F i).toSetoidFun ≈ (f i).comp g) (z : Z) :
    CSBUniformContFun.liftWeakBasic 𝒞 f hf ℰ htop hbot hinter g hg F hF z = g z := by rfl

/-- Initial-lift universal property (up to setoid equivalence) for `CSBase.weakBasic`:
`g : SetoidFun Z X` lifts to a `CSBUniformContFun ℰ (CSBase.weakBasic 𝒞 f hf)` iff every
`(f i).comp g` lifts to `CSBUniformContFun ℰ (𝒞 i)`. -/
theorem CSBUniformContFun.exists_lift_weakBasic_iff
    {Z : Type*} [Ineq Z] [IsExtIneq Z] (ℰ : CSBase Z)
    (htop : CompSubset.topSubset Z ∈ ℰ.carrier)
    (hbot : CompSubset.botSubset Z ∈ ℰ.carrier)
    (hinter : ∀ ⦃E₁ E₂ : CompSubset Z⦄,
      E₁ ∈ ℰ.carrier → E₂ ∈ ℰ.carrier → E₁.inter E₂ ∈ ℰ.carrier)
    (g : SetoidFun Z X) (hg : g.IsStronglyExtensional) :
    (∃ G : CSBUniformContFun ℰ (CSBase.weakBasic 𝒞 f hf), G.toSetoidFun ≈ g) ↔
      ∀ i : I, ∃ F : CSBUniformContFun ℰ (𝒞 i), F.toSetoidFun ≈ (f i).comp g := by
  constructor
  · rintro ⟨G, hG⟩ i
    refine ⟨(CSBUniformContFun.ofWeakBasic 𝒞 f hf i).comp G, fun z ↦ ?_⟩
    exact (f i).map_equiv (hG z)
  · intro h
    classical
    refine ⟨CSBUniformContFun.liftWeakBasic 𝒞 f hf ℰ htop hbot hinter g hg
        (fun i ↦ Classical.choose (h i)) (fun i ↦ Classical.choose_spec (h i)),
      fun z ↦ Setoid.refl (g z)⟩

/-- Exact-equality form of the initial-lift universal property for `CSBase.weakBasic`. -/
theorem CSBUniformContFun.exists_lift_weakBasic_eq_iff
    {Z : Type*} [Ineq Z] [IsExtIneq Z] (ℰ : CSBase Z)
    (htop : CompSubset.topSubset Z ∈ ℰ.carrier)
    (hbot : CompSubset.botSubset Z ∈ ℰ.carrier)
    (hinter : ∀ ⦃E₁ E₂ : CompSubset Z⦄,
      E₁ ∈ ℰ.carrier → E₂ ∈ ℰ.carrier → E₁.inter E₂ ∈ ℰ.carrier)
    (g : SetoidFun Z X) (hg : g.IsStronglyExtensional) :
    (∃ G : CSBUniformContFun ℰ (CSBase.weakBasic 𝒞 f hf), G.toSetoidFun = g) ↔
      ∀ i : I, ∃ F : CSBUniformContFun ℰ (𝒞 i), F.toSetoidFun = (f i).comp g := by
  constructor
  · rintro ⟨G, rfl⟩ i
    exact ⟨(CSBUniformContFun.ofWeakBasic 𝒞 f hf i).comp G, rfl⟩
  · intro h
    classical
    refine ⟨CSBUniformContFun.liftWeakBasic 𝒞 f hf ℰ htop hbot hinter g hg
        (fun i ↦ Classical.choose (h i))
        (fun i z ↦ by rw [Classical.choose_spec (h i)]),
      rfl⟩

end WeakBasicInitialLift

/-! ### Minimal-logic `(MIN)` injective-index weak base (`CSBase.weakOfInj`) -/

section MinimalInjWeak

/-- Minimal-logic proof (without `False.elim` on `Ineq.irrefl`) that `f⁻¹(1_Y) = 1_X` whenever `f`
is strongly extensional and an inequality-injection. -/
theorem CompSubset.preimage_topSubset_of_isIneqInj {X : Type u} {Y : Type v}
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional) (hinj : f.IsIneqInj) :
    CompSubset.preimage f hf (CompSubset.topSubset Y) = CompSubset.topSubset X :=
  CompSubset.ext
    (ExtSubset.ext fun x ↦ ⟨fun _ ↦ ExtSubset.mem_univ x,
      fun _ ↦ ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_univ (f x))⟩)
    (le_antisymm (ExtSubset.preimage_extEmpty_le hf)
      (ExtSubset.extEmpty_le_preimage_extEmpty_of_isIneqInj hinj))

/-- Minimal-logic proof (without `False.elim` on `Ineq.irrefl`) that `f⁻¹(0_Y) = 0_X` whenever `f`
is strongly extensional and an inequality-injection. -/
theorem CompSubset.preimage_botSubset_of_isIneqInj {X : Type u} {Y : Type v}
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} (hf : f.IsStronglyExtensional) (hinj : f.IsIneqInj) :
    CompSubset.preimage f hf (CompSubset.botSubset Y) = CompSubset.botSubset X :=
  CompSubset.ext
    (le_antisymm (ExtSubset.preimage_extEmpty_le hf)
      (ExtSubset.extEmpty_le_preimage_extEmpty_of_isIneqInj hinj))
    (ExtSubset.ext fun x ↦ ⟨fun _ ↦ ExtSubset.mem_univ x,
      fun _ ↦ ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_univ (f x))⟩)

variable {X : Type u} [Ineq X] [IsExtIneq X]
  {I : Type v} {Y : I → Type w} [∀ i, Ineq (Y i)] [∀ i, IsExtIneq (Y i)]
  (𝒞 : ∀ i : I, CSBase (Y i)) (f : ∀ i : I, SetoidFun X (Y i))
  (hf : ∀ i : I, (f i).IsStronglyExtensional)

/-- Carrier of the injective-index weak base: solely nonempty finite intersections of open
preimages `f_{i_k}⁻¹(H_k)` (`H_k ∈ (𝒞 i_k).toCSTopology`), without adjoining `1_X, 0_X`. -/
def CSBase.weakOfInjCarrier : ExtSubset (CompSubset X) :=
  preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier)

omit [IsExtIneq X] in
theorem CSBase.weakOfInjCarrier_def (B : CompSubset X) :
    B ∈ CSBase.weakOfInjCarrier 𝒞 f hf ↔
      IsNonemptyPreimageInter f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) B := by rfl

omit [IsExtIneq X] in
@[simp, grind =] theorem CSBase.mem_weakOfInjCarrier_iff {B : CompSubset X} :
    B ∈ CSBase.weakOfInjCarrier 𝒞 f hf ↔
      IsNonemptyPreimageInter f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) B := by rfl

/-- Minimal-logic weak base `CSBase.weakOfInj` constructed when `f i₀` is an inequality-injection,
using `β_X(x) := f_{i₀}⁻¹(1_{Y_{i₀}})` and `β_{∅_X}(u) := f_{i₀}⁻¹(0_{Y_{i₀}})`. -/
def CSBase.weakOfInj (i₀ : I) (hinj : (f i₀).IsIneqInj) : CSBase X where
  carrier := CSBase.weakOfInjCarrier 𝒞 f hf
  βX _ := ⟨CompSubset.preimage (f i₀) (hf i₀) (CompSubset.topSubset (Y i₀)),
    preimage_mem_preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) i₀
      (𝒞 i₀).toCSTopology.topSubset_mem⟩
  βX_congr _ _ _ := rfl
  βEmpty _ := ⟨CompSubset.preimage (f i₀) (hf i₀) (CompSubset.botSubset (Y i₀)),
    preimage_mem_preimageFinInterColl f hf (fun i ↦ (𝒞 i).toCSTopology.carrier) i₀
      (𝒞 i₀).toCSTopology.botSubset_mem⟩
  βInter B C _ := ⟨B.1.inter C.1, inter_mem_preimageFinInterColl B.2 C.2⟩
  βInter_congr _ _ _ _ _ := rfl
  mem_pos_βX x := ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_univ (f i₀ x))
  mem_pos_βEmpty u := ExtSubset.extEmpty_le_preimage_extEmpty_of_isIneqInj hinj u.2
  βEmpty_le _ :=
    ⟨ExtSubset.preimage_extEmpty_le (hf i₀),
     fun x _ ↦ ExtSubset.mem_preimage_iff.mpr (ExtSubset.mem_univ (f i₀ x))⟩
  mem_pos_βInter _ _ z := z.2
  βInter_le _ _ _ := le_rfl

@[simp, grind =] theorem CSBase.carrier_weakOfInj (i₀ : I) (hinj : (f i₀).IsIneqInj) :
    (CSBase.weakOfInj 𝒞 f hf i₀ hinj).carrier = CSBase.weakOfInjCarrier 𝒞 f hf := by rfl

/-- Under `hinj : (f i₀).IsIneqInj`, `(CSBase.weakOfInj 𝒞 f hf i₀ hinj).carrier` coincides with
`(CSBase.weak 𝒞 f hf).carrier`. -/
theorem CSBase.carrier_weakOfInj_eq_weak (i₀ : I) (hinj : (f i₀).IsIneqInj) :
    (CSBase.weakOfInj 𝒞 f hf i₀ hinj).carrier = (CSBase.weak 𝒞 f hf).carrier := by
  ext B
  simp only [CSBase.carrier_weakOfInj, CSBase.mem_weakOfInjCarrier_iff,
    CSBase.carrier_weak, CSBase.mem_weakCarrier_iff, mem_preimageFinInterColl_iff]
  refine ⟨Or.inl, fun h ↦ h.elim (fun hB ↦ hB) (fun htb ↦ htb.elim (fun htop ↦ ?_) (fun hbot ↦ ?_))⟩
  · rw [htop, ← CompSubset.preimage_topSubset_of_isIneqInj (hf i₀) hinj]
    exact IsNonemptyPreimageInter.single i₀ (𝒞 i₀).toCSTopology.topSubset_mem
  · rw [hbot, ← CompSubset.preimage_botSubset_of_isIneqInj (hf i₀) hinj]
    exact IsNonemptyPreimageInter.single i₀ (𝒞 i₀).toCSTopology.botSubset_mem

/-- `CSBase.weakOfInj` induces the same `CSTopology` as `CSBase.weak`. -/
theorem CSBase.weakOfInj_toCSTopology_eq_weak_toCSTopology (i₀ : I) (hinj : (f i₀).IsIneqInj) :
    (CSBase.weakOfInj 𝒞 f hf i₀ hinj).toCSTopology = (CSBase.weak 𝒞 f hf).toCSTopology := by
  ext G
  simp only [CSBase.mem_toCSTopology_iff, CSBase.isOpen_def,
    CSBase.carrier_weakOfInj_eq_weak 𝒞 f hf i₀ hinj]

/-- Every `f i` lifts to a `CSBUniformContFun (CSBase.weakOfInj 𝒞 f hf i₀ hinj) (𝒞 i)`. -/
def CSBUniformContFun.ofWeakOfInj (i₀ : I) (hinj : (f i₀).IsIneqInj) (i : I) :
    CSBUniformContFun (CSBase.weakOfInj 𝒞 f hf i₀ hinj) (𝒞 i) :=
  CSBUniformContFun.ofMod (f i) (hf i)
    (fun C ↦ ⟨CompSubset.preimage (f i) (hf i) C.1, by
      rw [CSBase.carrier_weakOfInj, CSBase.mem_weakOfInjCarrier_iff]
      exact IsNonemptyPreimageInter.single i
        ((𝒞 i).base_mem_toCSTopology (CSBase.mem_baseRange_iff.mp C.2).1)⟩)
    (fun _ _ hx ↦ ExtSubset.mem_preimage_iff.mpr hx)
    (fun _ ↦ le_rfl)

theorem CSBUniformContFun.ofWeakOfInj_apply (i₀ : I) (hinj : (f i₀).IsIneqInj)
    (i : I) (x : X) :
    CSBUniformContFun.ofWeakOfInj 𝒞 f hf i₀ hinj i x = f i x := by rfl

@[simp, grind =] theorem CSBUniformContFun.toSetoidFun_ofWeakOfInj (i₀ : I)
    (hinj : (f i₀).IsIneqInj) (i : I) :
    (CSBUniformContFun.ofWeakOfInj 𝒞 f hf i₀ hinj i).toSetoidFun = f i := by rfl

end MinimalInjWeak

/-! ### Hausdorff `cs`-spaces and `csb` co-separation -/

section Hausdorff

/-- A `cs`-topological space `(X, T)` is Hausdorff if distinct canonical points `x ≠ᵢ y` are
separated by `CanonDisj` open complemented subsets `Gx, Gy ∈ T`. -/
def CSTopology.IsHausdorff {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    (T : CSTopology X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ᵢ y → ∃ Gx ∈ T, ∃ Gy ∈ T,
    (CompSubset.canonPoint x).PointMem Gx ∧ (CompSubset.canonPoint y).PointMem Gy ∧
      Gx.CanonDisj Gy

theorem CSTopology.isHausdorff_def {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    (T : CSTopology X) :
    T.IsHausdorff ↔ ∀ ⦃x y : X⦄, x ≠ᵢ y → ∃ Gx ∈ T, ∃ Gy ∈ T,
      (CompSubset.canonPoint x).PointMem Gx ∧ (CompSubset.canonPoint y).PointMem Gy ∧
        Gx.CanonDisj Gy := by rfl

/-- Equivalent elementwise positive-membership formulation of `CSTopology.IsHausdorff`. -/
theorem CSTopology.isHausdorff_iff_mem_pos {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    (T : CSTopology X) :
    T.IsHausdorff ↔ ∀ ⦃x y : X⦄, x ≠ᵢ y →
      ∃ Gx ∈ T, ∃ Gy ∈ T, x ∈ Gx.pos ∧ y ∈ Gy.pos ∧ Gx.CanonDisj Gy := by
  simp only [CSTopology.isHausdorff_def, CompSubset.pointMem_def, CompSubset.canonPoint_le_iff]

/-- Equivalent formulation of `CSTopology.IsHausdorff` quantifying over `p, q ∈ cPoint(X)` with
`p ≠ᵢ q`. -/
theorem CSTopology.isHausdorff_iff_canonPointSet {X : Type u} [Ineq X] [IsExtIneq X]
    [IsSymmIneq X] (T : CSTopology X) :
    T.IsHausdorff ↔ ∀ ⦃p q : CompSubset X⦄,
      p ∈ CompSubset.CanonPointSet X → q ∈ CompSubset.CanonPointSet X → p ≠ᵢ q →
      ∃ Gp ∈ T, ∃ Gq ∈ T, p.PointMem Gp ∧ q.PointMem Gq ∧ Gp.CanonDisj Gq := by
  constructor
  · rintro hT p q hp hq hpq
    rcases CompSubset.mem_CanonPointSet_iff.mp hp with ⟨x, rfl⟩
    rcases CompSubset.mem_CanonPointSet_iff.mp hq with ⟨y, rfl⟩
    exact hT ((CompSubset.canonPoint_ineq_iff x y).mp hpq)
  · intro h x y hxy
    exact h (CompSubset.mem_CanonPointSet_iff.mpr ⟨x, rfl⟩)
      (CompSubset.mem_CanonPointSet_iff.mpr ⟨y, rfl⟩)
      ((CompSubset.canonPoint_ineq_iff x y).mpr hxy)

/-- Finer `cs`-topologies inherit the Hausdorff property. -/
theorem CSTopology.IsHausdorff.mono {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    {T₁ T₂ : CSTopology X} (hle : T₁ ≤ T₂) (hT₁ : T₁.IsHausdorff) : T₂.IsHausdorff := by
  intro x y hxy
  rcases hT₁ hxy with ⟨Gx, hGx, Gy, hGy, hpx, hpy, hdisj⟩
  exact ⟨Gx, hle hGx, Gy, hle hGy, hpx, hpy, hdisj⟩

/-- A `csb`-space `(X, ℬ)` is Hausdorff if its induced `cs`-topology `ℬ.toCSTopology` is
Hausdorff. -/
def CSBase.IsHausdorff {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X] (ℬ : CSBase X) : Prop :=
  ℬ.toCSTopology.IsHausdorff

theorem CSBase.isHausdorff_def {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X] (ℬ : CSBase X) :
    ℬ.IsHausdorff ↔ ℬ.toCSTopology.IsHausdorff := by rfl

/-- In any Hausdorff `csb`-space `(X, ℬ)`, the base co-separates points:
`x ≠ᵢ y → BaseIneq ℬ x y`. -/
theorem CSBase.IsHausdorff.coseparatesPoints {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    {ℬ : CSBase X} (hℬ : ℬ.IsHausdorff) : CoseparatesPoints ℬ.carrier := by
  rw [coseparatesPoints_def]
  intro x y hxy
  rcases (CSTopology.isHausdorff_iff_mem_pos ℬ.toCSTopology).mp hℬ hxy with
    ⟨Gx, hGx, Gy, _, hxGx, hyGy, hdisj⟩
  have hGxOpen : ℬ.IsOpen Gx := (ℬ.mem_toCSTopology_iff).mp hGx
  rcases (CSBase.isOpen_def ℬ Gx).mp hGxOpen x hxGx with ⟨Bx, hBx, hxBx, hBxGx⟩
  have hyGx0 : y ∈ Gx.neg := hdisj.pos_disj_and_le_neg.2.2 hyGy
  exact baseIneq_iff.mpr ⟨Bx, hBx, baseIneqAt_iff.mpr (Or.inl ⟨hxBx, hBxGx.2 hyGx0⟩)⟩

/-- In any Hausdorff `csb`-space `(X, ℬ)`, ambient inequality coincides with base inequality:
`x ≠ᵢ y ↔ BaseIneq ℬ.carrier x y`. -/
theorem CSBase.IsHausdorff.ineq_iff_baseIneq {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    {ℬ : CSBase X} (hℬ : ℬ.IsHausdorff) (x y : X) :
    x ≠ᵢ y ↔ BaseIneq ℬ.carrier x y :=
  ⟨fun hxy ↦ (coseparatesPoints_def ℬ.carrier).mp hℬ.coseparatesPoints hxy, fun h ↦ h.imp_ineq⟩

/-- Every metric `csb`-space `(X, CSBase.ofMetric X)` is Hausdorff. -/
theorem CSBase.isHausdorff_ofMetric (X : Type u) [MetricSpace X] :
    (CSBase.ofMetric X).IsHausdorff := by
  rw [CSBase.isHausdorff_def, CSTopology.isHausdorff_iff_mem_pos]
  intro x y hxy
  have hpos : 0 < dist x y := hxy
  let r : ℝ := dist x y / 2
  have hr : 0 < r := half_pos hpos
  refine ⟨CompSubset.metricBall x r, ?_, CompSubset.metricBall y r, ?_, ?_, ?_, ?_⟩
  · refine (CSBase.ofMetric X).base_mem_toCSTopology ?_
    rw [CSBase.carrier_ofMetric]
    exact CompSubset.metricBall_mem_metricBallSet x hr
  · refine (CSBase.ofMetric X).base_mem_toCSTopology ?_
    rw [CSBase.carrier_ofMetric]
    exact CompSubset.metricBall_mem_metricBallSet y hr
  · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]; exact hr
  · rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, dist_self]; exact hr
  · rw [CompSubset.canonDisj_iff_forall_mem_neg]
    intro z
    rcases le_or_gt r (dist x z) with hxz | hxz
    · exact Or.inl (ExtSubset.mem_metricBallCompl_iff.mpr hxz)
    · refine Or.inr (ExtSubset.mem_metricBallCompl_iff.mpr ?_)
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have hcomm : dist z y = dist y z := dist_comm z y
      have hrdef : dist x y = 2 * r := by dsimp [r]; ring
      linarith

/-- Under `[IsApartness X]`, the discrete `cs`-topology `CSTopology.discrete X` is Hausdorff. -/
theorem CSTopology.isHausdorff_discrete {X : Type u} [Ineq X] [IsExtIneq X] [IsApartness X] :
    (CSTopology.discrete X).IsHausdorff := by
  intro x y hxy
  refine ⟨CompSubset.canonPoint x, CSTopology.mem_discrete _,
    CompSubset.canonPoint y, CSTopology.mem_discrete _, le_rfl, le_rfl, ?_⟩
  rw [CompSubset.canonDisj_iff_forall_mem_neg]
  intro z
  exact (IsCotransIneq.cotrans hxy z).imp
    (fun hzx ↦ ExtSubset.mem_singleton_ineqCompl_iff.mpr hzx)
    (fun hzy ↦ ExtSubset.mem_singleton_ineqCompl_iff.mpr hzy)

end Hausdorff

/-! ### Sharpness counterexamples -/

section Sharpness

/-- Three-element `cs`-topology `{1_Bool, 0_Bool, (∅, ∅)}` on `Bool`. -/
def boolZeroEmptyTop : CSTopology Bool where
  carrier := CompSubset.collOfPred fun G ↦
    G = CompSubset.topSubset Bool ∨ G = CompSubset.botSubset Bool ∨
      G = ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool, ExtSubset.extEmpty_disj _⟩
  topSubset_mem' := Or.inl rfl
  botSubset_mem' := Or.inr (Or.inl rfl)
  inter_mem' {G H} hG hH := by
    let E : CompSubset Bool :=
      ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool, ExtSubset.extEmpty_disj _⟩
    rcases hG with rfl | rfl | hGE
    · rw [CompSubset.topSubset_inter]; exact hH
    · rw [CompSubset.botSubset_inter]; exact Or.inr (Or.inl rfl)
    · rw [hGE]; rcases hH with rfl | rfl | hHE
      · rw [← CompSubset.inf_eq_inter, ← CompSubset.top_eq_topSubset, inf_top_eq]
        exact Or.inr (Or.inr rfl)
      · rw [← CompSubset.inf_eq_inter, ← CompSubset.bot_eq_botSubset, inf_bot_eq]
        exact Or.inr (Or.inl rfl)
      · rw [hHE]; exact Or.inr (Or.inr (by ext x <;> simp))
  iUnion_mem' G hG := by
    let E : CompSubset Bool :=
      ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool, ExtSubset.extEmpty_disj _⟩
    by_cases htop : ∃ i, G i = CompSubset.topSubset Bool
    · rcases htop with ⟨i₀, hi₀⟩
      exact Or.inl <| le_antisymm (CompSubset.le_topSubset _) (compSubset_le_iUnion i₀ hi₀.ge)
    · by_cases hE : ∃ i, G i = E
      · rcases hE with ⟨i₀, hi₀⟩
        refine Or.inr (Or.inr (CompSubset.ext
          (ExtSubset.ext fun x ↦ ?_) (ExtSubset.ext fun x ↦ ?_)))
        · simp only [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff, ExtSubset.notMem_extEmpty,
            iff_false, not_exists]
          intro i hx
          rcases (hG i).resolve_left (fun ht ↦ htop ⟨i, ht⟩) with hbot | hEi
          · rw [hbot] at hx; exact ExtSubset.notMem_extEmpty x hx
          · rw [hEi] at hx; exact ExtSubset.notMem_extEmpty x hx
        · simp only [CompSubset.neg_iUnion, ExtSubset.mem_iInter_iff, ExtSubset.notMem_extEmpty,
            iff_false, not_forall]
          refine ⟨i₀, fun hmem ↦ ?_⟩
          rw [hi₀] at hmem
          exact ExtSubset.notMem_extEmpty x hmem
      · refine Or.inr (Or.inl <| le_antisymm (CompSubset.iUnion_le fun i ↦ ?_)
          (CompSubset.botSubset_le _))
        exact (((hG i).resolve_left fun ht ↦ htop ⟨i, ht⟩).resolve_right
          fun hEi ↦ hE ⟨i, hEi⟩).le

/-- Counterexample on `Bool`: without restricting to `1`-tight subsets or `csb`-topologies,
a general `T : CSTopology X` can make every `f i` `cs`-continuous while failing
`(CSBase.weak 𝒞 f hf).toCSTopology ≤ T`. -/
theorem not_weak_toCSTopology_le_of_isCSContinuous_bool :
    let Y : Unit → Type := fun _ ↦ ℝ
    let 𝒞 : ∀ i : Unit, CSBase (Y i) := fun _ ↦ CSBase.ofMetric ℝ
    let f : ∀ i : Unit, SetoidFun Bool (Y i) := fun _ ↦ SetoidFun.const Bool (0 : ℝ)
    let hf : ∀ i : Unit, (f i).IsStronglyExtensional :=
      fun _ ↦ SetoidFun.isStronglyExtensional_const (0 : ℝ)
    (∀ i : Unit, IsCSContinuous boolZeroEmptyTop (𝒞 i).toCSTopology (f i)) ∧
      ¬ (CSBase.weak 𝒞 f hf).toCSTopology ≤ boolZeroEmptyTop := by
  intro Y 𝒞 f hf
  let E : CompSubset Bool :=
    ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool, ExtSubset.extEmpty_disj _⟩
  refine ⟨fun _ ↦ ⟨hf (), fun H _ ↦ ?_⟩, fun hle ↦ ?_⟩
  · by_cases htpos : (0 : ℝ) ∈ H.pos
    · have heq : CompSubset.preimage (f ()) (hf ()) H = CompSubset.topSubset Bool := by
        apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
        · simp only [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff,
            CompSubset.pos_topSubset, ExtSubset.mem_univ, iff_true]
          exact htpos
        · simp only [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff,
            CompSubset.neg_topSubset, ExtSubset.notMem_extEmpty, iff_false]
          intro htn
          exact Ineq.irrefl (0 : ℝ) (H.disj 0 htpos 0 htn)
      rw [heq]; exact boolZeroEmptyTop.topSubset_mem
    · by_cases htneg : (0 : ℝ) ∈ H.neg
      · have heq : CompSubset.preimage (f ()) (hf ()) H = CompSubset.botSubset Bool := by
          apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
          · simp only [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff,
              CompSubset.pos_botSubset, ExtSubset.notMem_extEmpty, iff_false]
            exact htpos
          · simp only [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff,
              CompSubset.neg_botSubset, ExtSubset.mem_univ, iff_true]
            exact htneg
        rw [heq]; exact boolZeroEmptyTop.botSubset_mem
      · have heq : CompSubset.preimage (f ()) (hf ()) H = E := by
          apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
          · simp only [CompSubset.pos_preimage, ExtSubset.mem_preimage_iff,
              E, ExtSubset.notMem_extEmpty, iff_false]
            exact htpos
          · simp only [CompSubset.neg_preimage, ExtSubset.mem_preimage_iff,
              E, ExtSubset.notMem_extEmpty, iff_false]
            exact htneg
        rw [heq]; exact Or.inr (Or.inr rfl)
  · let G₀ : CompSubset Bool :=
      ⟨ExtSubset.extEmpty Bool, ExtSubset.singleton false, ExtSubset.extEmpty_disj _⟩
    have hG₀weak : G₀ ∈ (CSBase.weak 𝒞 f hf).toCSTopology := by
      rw [CSBase.mem_toCSTopology_iff, CSBase.isOpen_def]
      intro x hx
      exact False.elim (ExtSubset.notMem_extEmpty x hx)
    rcases hle hG₀weak with htop | hbot | hE
    · have hf_mem : false ∈ G₀.pos := by rw [htop]; exact ExtSubset.mem_univ false
      exact ExtSubset.notMem_extEmpty false hf_mem
    · have ht_mem : true ∈ G₀.neg := by rw [hbot]; exact ExtSubset.mem_univ true
      change true ∈ ExtSubset.singleton false at ht_mem
      rw [ExtSubset.mem_singleton_iff] at ht_mem
      cases ht_mem
    · have hf_mem : false ∈ G₀.neg := ExtSubset.mem_singleton_self false
      rw [hE] at hf_mem
      exact ExtSubset.notMem_extEmpty false hf_mem

/-- No pair of inhabited complemented subsets `A, B` can satisfy `A.LiteralDisj B`. -/
theorem not_literalDisj_of_isInhabited {X : Type u} [Ineq X] [IsExtIneq X] [IsSymmIneq X]
    {A B : CompSubset X} (hA : A.IsInhabited) (hB : B.IsInhabited) : ¬ A.LiteralDisj B := by
  rcases hA with ⟨x, hxA⟩
  rcases hB with ⟨y, hyB⟩
  intro hlit
  rcases hlit (CompSubset.compPoint x (ExtSubset.extEmpty X) (ExtSubset.disj_extEmpty _))
      (CompSubset.compPoint_mem_pointSet x (ExtSubset.extEmpty X) (ExtSubset.disj_extEmpty _)) with
    hleA | hleB
  · have hxA0 : x ∈ A.neg := (CompSubset.compPoint_le_compl_iff.mp hleA).1
    exact Ineq.irrefl x (A.disj x hxA x hxA0)
  · have hyempty : y ∈ ExtSubset.extEmpty X :=
      (CompSubset.compPoint_le_compl_iff.mp hleB).2 hyB
    exact ExtSubset.notMem_extEmpty y hyempty

/-- Sharpness witness on `Bool`: even for `CSTopology.discrete Bool`, there do not exist
`Gx, Gy ∈ CSTopology.discrete Bool` with `false ∈ Gx.pos`, `true ∈ Gy.pos`, and
`Gx.LiteralDisj Gy` (showing why Hausdorff separation requires `CanonDisj`). -/
theorem not_exists_literalDisj_discrete_bool :
    ¬ ∃ Gx ∈ CSTopology.discrete Bool, ∃ Gy ∈ CSTopology.discrete Bool,
      false ∈ Gx.pos ∧ true ∈ Gy.pos ∧ Gx.LiteralDisj Gy := by
  rintro ⟨Gx, _, Gy, _, hf, ht, hlit⟩
  exact not_literalDisj_of_isInhabited ⟨false, hf⟩ ⟨true, ht⟩ hlit

end Sharpness

end Papers.arxiv_2312_17095
