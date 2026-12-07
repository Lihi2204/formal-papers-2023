module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v2),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.BaseContinuityDefs
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-!
# Product of `csb`-Spaces and Uniform Base-Moduli

Formalization of Section 11a ("The product of two `csb`-spaces", lines 4175–4231) of Iosif
Petrakis, "Topologies of open complemented subsets" (`arXiv:2312.17095v2`), under standard Lean
axioms:

* Unique factorization of inhabited complemented products (`CompSubset.prod_eq_prod_of_mem_pos`),
  product preimage identities (`CompSubset.preimage_fst`, `CompSubset.preimage_snd`,
  `CompSubset.preimage_prodMk_prod`), and product monotonicity (`CompSubset.prod_mono`).
* Product `cs`-base (`CSBase.prodCarrier`, `CSBase.prod`) with representation-independent
  evaluation `CSBase.val_prod_βInter`, preservation of covering moduli (`CSBase.IsCovering.prod`),
  and product `csb`-space (`CSBSpace.prod`).
* Pointwise `csb`-continuity of canonical projections (`CSBPointwiseContFun.fst`,
  `CSBPointwiseContFun.snd`), `csb`-continuous and pointwise `csb`-continuous pairing
  (`CSBContFun.prodMk`, `CSBPointwiseContFun.prodMk`), limit binary fans, and `HasBinaryProducts`
  for `CSBSpace` (`(csbTop, csbCont)`) and `CSBPointContCat` (`(csbTop, csbPointCont)`).
* Uniform top/bottom base-moduli and intersection-closed bases (`CSBase.IsUniformTop`,
  `CSBase.IsUniformBot`, `CSBase.IsInterClosed`), adjoining `(X, ∅_X)` (`CSBase.withUniformTop`)
  while preserving the induced `CSTopology`, uniformly `csb`-continuous projections
  (`CSBUniformContFun.fst`, `CSBUniformContFun.snd`), and binary products in
  `CSBUnifTopInterCat`.
* Explicit finite counterexamples showing that uniform top/bottom base-moduli and covering bases do
  not suffice for binary products in `CSBUnifTopCat` (`not_uniformCont_diag_fin4`,
  `not_hasBinaryProducts_csbUnifTopCat`).

## Main declarations

* `Papers.«arxiv-2312.17095».CompSubset.prod_eq_prod_of_mem_pos`,
  `Papers.«arxiv-2312.17095».CSBase.prodCarrier`, `Papers.«arxiv-2312.17095».CSBase.prod`,
  `Papers.«arxiv-2312.17095».CSBase.val_prod_βInter`,
  `Papers.«arxiv-2312.17095».CSBase.IsCovering.prod`, `Papers.«arxiv-2312.17095».CSBSpace.prod`.
* `Papers.«arxiv-2312.17095».CSBPointwiseContFun.fst`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.snd`, `Papers.«arxiv-2312.17095».CSBContFun.fst`,
  `Papers.«arxiv-2312.17095».CSBContFun.snd`, `Papers.«arxiv-2312.17095».CSBContFun.prodMk`,
  `Papers.«arxiv-2312.17095».CSBPointwiseContFun.prodMk`,
  `Papers.«arxiv-2312.17095».CSBSpace.instHasBinaryProducts`,
  `Papers.«arxiv-2312.17095».CSBPointContCat.instHasBinaryProducts`.
* `Papers.«arxiv-2312.17095».CSBase.IsUniformTop`, `Papers.«arxiv-2312.17095».CSBase.IsUniformBot`,
  `Papers.«arxiv-2312.17095».CSBase.IsInterClosed`,
  `Papers.«arxiv-2312.17095».CSBase.withUniformTop`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.fst`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.snd`,
  `Papers.«arxiv-2312.17095».CSBUniformContFun.prodMk`,
  `Papers.«arxiv-2312.17095».CSBUnifTopCat`, `Papers.«arxiv-2312.17095».CSBUnifTopInterCat`,
  `Papers.«arxiv-2312.17095».CSBUnifTopInterCat.instHasBinaryProducts`.
* `Papers.«arxiv-2312.17095».not_uniformCont_diag_fin4`,
  `Papers.«arxiv-2312.17095».not_hasBinaryProducts_csbUnifTopCat`.

## Source correspondence

* `main.tex`, Section 11 (`\label{sec: csbprod}`, lines 4175–4231):
  Definition `\label{def: prod1}` (lines 4182–4198), Proposition `\label{prp: pcontproj}` (lines
  4199–4212), Definition `\label{def: uniormbasemod}` (lines 4215–4219), Proposition
  `\label{prp: ucontproj}` (lines 4224–4228), and the closing remark at line 4230.

## Formalization notes

* Line 4230 claims that adjoining `(X, \emptyset_X)` to obtain a uniform base-modulus `\beta_X`
  yields binary products in the category of such spaces with uniformly `csb`-continuous morphisms
  while preserving the induced `CSTopology`, `CSBUnifTopCat.{u}` lacks binary products in
  every universe `u` (`not_hasBinaryProducts_csbUnifTopCat`), and even a uniform, covering `CSBase`
  on `Fin 4` need not make the diagonal `x \mapsto (x, x)` uniformly `csb`-continuous into the
  product base (`not_uniformCont_diag_fin4`). Closing bases under binary intersections
  (`IsInterClosed`) repairs the product pairing (`CSBUniformContFun.prodMk`) and yields binary
  products in `CSBUnifTopInterCat` (`CSBUnifTopInterCat.instHasBinaryProducts`).
-/

public section

namespace Papers.arxiv_2312_17095

open CategoryTheory CategoryTheory.Limits
open scoped Papers.arxiv_2312_17095

universe u v w

/-! ### Complemented product identities and unique factorization -/

section ProductComplementedHelpers

variable {X : Type u} {Y : Type v}

/-- Monotonicity of complemented products in both factors. -/
theorem CompSubset.prod_mono [Ineq X] [Ineq Y] {A₁ A₂ : CompSubset X} {B₁ B₂ : CompSubset Y}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : A₁.prod B₁ ≤ A₂.prod B₂ :=
  ⟨fun _ hp ↦ let ⟨hp1, hp2⟩ := ExtSubset.mem_prod_iff.mp hp
     ExtSubset.mem_prod_iff.mpr ⟨hA.1 hp1, hB.1 hp2⟩,
   fun _ hp ↦ hp.elim
     (fun h ↦ Or.inl (ExtSubset.mem_prod_iff.mpr
       ⟨hA.2 (ExtSubset.mem_prod_iff.mp h).1, ExtSubset.mem_univ _⟩))
     (fun h ↦ Or.inr (ExtSubset.mem_prod_iff.mpr
       ⟨ExtSubset.mem_univ _, hB.2 (ExtSubset.mem_prod_iff.mp h).2⟩))⟩

/-- Complemented preimage along `SetoidFun.fst X Y` equals `G.prod (topSubset Y)`. -/
theorem CompSubset.preimage_fst [Ineq X] [Ineq Y] [IsExtIneq Y] (G : CompSubset X) :
    CompSubset.preimage (SetoidFun.fst X Y) (SetoidFun.isStronglyExtensional_fst X Y) G =
      G.prod (CompSubset.topSubset Y) := by
  ext p
  · simp [ExtSubset.mem_preimage_iff]
  · simp only [neg_preimage, ExtSubset.mem_preimage_iff, SetoidFun.fst_apply, neg_prod,
      neg_topSubset, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff, ExtSubset.mem_univ,
      and_true, true_and]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hy ↦ False.elim (ExtSubset.notMem_extEmpty p.2 hy)⟩

/-- Complemented preimage along `SetoidFun.snd X Y` equals `(topSubset X).prod H`. -/
theorem CompSubset.preimage_snd [Ineq X] [IsExtIneq X] [Ineq Y] (H : CompSubset Y) :
    CompSubset.preimage (SetoidFun.snd X Y) (SetoidFun.isStronglyExtensional_snd X Y) H =
      (CompSubset.topSubset X).prod H := by
  ext p
  · simp [ExtSubset.mem_preimage_iff]
  · simp only [neg_preimage, ExtSubset.mem_preimage_iff, SetoidFun.snd_apply, neg_prod,
      neg_topSubset, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff, ExtSubset.mem_univ,
      and_true, true_and]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ False.elim (ExtSubset.notMem_extEmpty p.1 hx)) id⟩

/-- Unique factorization of inhabited complemented products: if `B₁.prod C₁ = B₁'.prod C₁'` and
`p ∈ (B₁.prod C₁).pos`, then `B₁ = B₁'` and `C₁ = C₁'`. -/
theorem CompSubset.prod_eq_prod_of_mem_pos [Ineq X] [Ineq Y]
    {B₁ B₁' : CompSubset X} {C₁ C₁' : CompSubset Y}
    (h : B₁.prod C₁ = B₁'.prod C₁') {p : X × Y} (hp : p ∈ (B₁.prod C₁).pos) :
    B₁ = B₁' ∧ C₁ = C₁' := by
  have hp' : p ∈ (B₁'.prod C₁').pos := h ▸ hp
  rw [CompSubset.pos_prod, ExtSubset.mem_prod_iff] at hp hp'
  have hp1_not : p.1 ∉ B₁.neg := fun hn ↦ Ineq.irrefl p.1 (B₁.disj p.1 hp.1 p.1 hn)
  have hp1'_not : p.1 ∉ B₁'.neg := fun hn ↦ Ineq.irrefl p.1 (B₁'.disj p.1 hp'.1 p.1 hn)
  have hp2_not : p.2 ∉ C₁.neg := fun hn ↦ Ineq.irrefl p.2 (C₁.disj p.2 hp.2 p.2 hn)
  have hp2'_not : p.2 ∉ C₁'.neg := fun hn ↦ Ineq.irrefl p.2 (C₁'.disj p.2 hp'.2 p.2 hn)
  constructor <;> (apply CompSubset.ext <;> apply ExtSubset.ext <;> intro t)
  · have hpos : (t, p.2) ∈ (B₁.prod C₁).pos ↔ (t, p.2) ∈ (B₁'.prod C₁').pos := by rw [h]
    simp only [CompSubset.pos_prod, ExtSubset.mem_prod_iff] at hpos
    exact ⟨fun ht ↦ (hpos.mp ⟨ht, hp.2⟩).1, fun ht ↦ (hpos.mpr ⟨ht, hp'.2⟩).1⟩
  · have hneg : (t, p.2) ∈ (B₁.prod C₁).neg ↔ (t, p.2) ∈ (B₁'.prod C₁').neg := by rw [h]
    simp only [CompSubset.neg_prod, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
      ExtSubset.mem_univ, and_true, true_and] at hneg
    exact ⟨fun ht ↦ (hneg.mp (Or.inl ht)).elim id fun h' ↦ False.elim (hp2'_not h'),
      fun ht ↦ (hneg.mpr (Or.inl ht)).elim id fun h' ↦ False.elim (hp2_not h')⟩
  · have hpos : (p.1, t) ∈ (B₁.prod C₁).pos ↔ (p.1, t) ∈ (B₁'.prod C₁').pos := by rw [h]
    simp only [CompSubset.pos_prod, ExtSubset.mem_prod_iff] at hpos
    exact ⟨fun ht ↦ (hpos.mp ⟨hp.1, ht⟩).2, fun ht ↦ (hpos.mpr ⟨hp'.1, ht⟩).2⟩
  · have hneg : (p.1, t) ∈ (B₁.prod C₁).neg ↔ (p.1, t) ∈ (B₁'.prod C₁').neg := by rw [h]
    simp only [CompSubset.neg_prod, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
      ExtSubset.mem_univ, and_true, true_and] at hneg
    exact ⟨fun ht ↦ (hneg.mp (Or.inr ht)).elim (fun h' ↦ False.elim (hp1'_not h')) id,
      fun ht ↦ (hneg.mpr (Or.inr ht)).elim (fun h' ↦ False.elim (hp1_not h')) id⟩

end ProductComplementedHelpers

/-! ### Product `CSBase` and `CSBSpace` -/

namespace CSBase

section ProductBase

variable {X : Type u} {Y : Type v} [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]

/-- Product-base carrier `ℬ × 𝒞 := {B × C | B ∈ ℬ, C ∈ 𝒞}` on `X × Y`. -/
def prodCarrier (ℬ : CSBase X) (𝒞 : CSBase Y) : ExtSubset (CompSubset (X × Y)) :=
  CompSubset.collOfPred fun P ↦ ∃ B ∈ ℬ.carrier, ∃ C ∈ 𝒞.carrier, B.prod C = P

theorem prodCarrier_def (ℬ : CSBase X) (𝒞 : CSBase Y) (P : CompSubset (X × Y)) :
    P ∈ ℬ.prodCarrier 𝒞 ↔ ∃ B ∈ ℬ.carrier, ∃ C ∈ 𝒞.carrier, B.prod C = P := by rfl

@[simp, grind =] theorem mem_prodCarrier_iff {ℬ : CSBase X} {𝒞 : CSBase Y}
    {P : CompSubset (X × Y)} :
    P ∈ ℬ.prodCarrier 𝒞 ↔ ∃ B ∈ ℬ.carrier, ∃ C ∈ 𝒞.carrier, B.prod C = P := by rfl

/-- Membership of `B.prod C` in `ℬ.prodCarrier 𝒞`. -/
theorem prod_mem_prodCarrier (ℬ : CSBase X) (𝒞 : CSBase Y) {B : CompSubset X} {C : CompSubset Y}
    (hB : B ∈ ℬ.carrier) (hC : C ∈ 𝒞.carrier) : B.prod C ∈ ℬ.prodCarrier 𝒞 :=
  ⟨B, hB, C, hC, rfl⟩

private noncomputable def prodFst {ℬ : CSBase X} {𝒞 : CSBase Y}
    (P : ↥(ℬ.prodCarrier 𝒞)) : ↥ℬ.carrier :=
  ⟨Classical.choose P.2, (Classical.choose_spec P.2).1⟩

private noncomputable def prodSnd {ℬ : CSBase X} {𝒞 : CSBase Y}
    (P : ↥(ℬ.prodCarrier 𝒞)) : ↥𝒞.carrier :=
  ⟨Classical.choose (Classical.choose_spec P.2).2,
    (Classical.choose_spec (Classical.choose_spec P.2).2).1⟩

private lemma prodFst_prod_prodSnd {ℬ : CSBase X} {𝒞 : CSBase Y} (P : ↥(ℬ.prodCarrier 𝒞)) :
    (prodFst P).1.prod (prodSnd P).1 = P.1 :=
  (Classical.choose_spec (Classical.choose_spec P.2).2).2

private lemma prodFst_mem_pos {ℬ : CSBase X} {𝒞 : CSBase Y} (P : ↥(ℬ.prodCarrier 𝒞))
    {p : X × Y} (hp : p ∈ P.1.pos) : p.1 ∈ (prodFst P).1.pos :=
  (ExtSubset.mem_prod_iff.mp <|
    by rwa [← prodFst_prod_prodSnd P, CompSubset.pos_prod] at hp).1

private lemma prodSnd_mem_pos {ℬ : CSBase X} {𝒞 : CSBase Y} (P : ↥(ℬ.prodCarrier 𝒞))
    {p : X × Y} (hp : p ∈ P.1.pos) : p.2 ∈ (prodSnd P).1.pos :=
  (ExtSubset.mem_prod_iff.mp <|
    by rwa [← prodFst_prod_prodSnd P, CompSubset.pos_prod] at hp).2

private lemma prodFst_eq_of_mem_pos {ℬ : CSBase X} {𝒞 : CSBase Y} (P : ↥(ℬ.prodCarrier 𝒞))
    {B : ↥ℬ.carrier} {C : ↥𝒞.carrier} (h : P.1 = B.1.prod C.1)
    {p : X × Y} (hp : p ∈ P.1.pos) : prodFst P = B ∧ prodSnd P = C := by
  have hprod : (prodFst P).1.prod (prodSnd P).1 = B.1.prod C.1 :=
    (prodFst_prod_prodSnd P).trans h
  have hp' : p ∈ ((prodFst P).1.prod (prodSnd P).1).pos := by
    rw [prodFst_prod_prodSnd P]; exact hp
  rcases CompSubset.prod_eq_prod_of_mem_pos hprod hp' with ⟨hB, hC⟩
  exact ⟨Subtype.ext hB, Subtype.ext hC⟩

private lemma mem_extEmpty_fst {u : ↥(ExtSubset.extEmpty (X × Y))} :
    u.1.1 ∈ ExtSubset.extEmpty X :=
  (ExtSubset.mem_prod_iff.mp (by rw [← extEmpty_eq_prod_extEmpty]; exact u.2)).1

private lemma mem_extEmpty_snd {u : ↥(ExtSubset.extEmpty (X × Y))} :
    u.1.2 ∈ ExtSubset.extEmpty Y :=
  (ExtSubset.mem_prod_iff.mp (by rw [← extEmpty_eq_prod_extEmpty]; exact u.2)).2

/-- Product `cs`-base `ℬ × 𝒞` on `X × Y` with product base-moduli `β_{X × Y}`, `β_{∅_{X × Y}}`,
and `β_{P₁, P₂}`. -/
noncomputable def prod (ℬ : CSBase X) (𝒞 : CSBase Y) : CSBase (X × Y) where
  carrier := ℬ.prodCarrier 𝒞
  βX p := ⟨(ℬ.βX p.1).1.prod (𝒞.βX p.2).1,
    CSBase.prod_mem_prodCarrier ℬ 𝒞 (ℬ.βX_mem p.1) (𝒞.βX_mem p.2)⟩
  βX_congr {_ _} h := Subtype.ext <| congrArg₂ CompSubset.prod
    (congrArg Subtype.val (ℬ.βX_congr h.1)) (congrArg Subtype.val (𝒞.βX_congr h.2))
  βEmpty u := ⟨(ℬ.βEmpty ⟨u.1.1, mem_extEmpty_fst⟩).1.prod
      (𝒞.βEmpty ⟨u.1.2, mem_extEmpty_snd⟩).1,
    CSBase.prod_mem_prodCarrier ℬ 𝒞 (ℬ.βEmpty_mem ⟨u.1.1, mem_extEmpty_fst⟩)
      (𝒞.βEmpty_mem ⟨u.1.2, mem_extEmpty_snd⟩)⟩
  βInter P₁ P₂ z :=
    let B₁ := prodFst P₁; let C₁ := prodSnd P₁; let B₂ := prodFst P₂; let C₂ := prodSnd P₂
    let zX : ↥(B₁.1.pos.inter B₂.1.pos) :=
      ⟨z.1.1, prodFst_mem_pos P₁ z.2.1, prodFst_mem_pos P₂ z.2.2⟩
    let zY : ↥(C₁.1.pos.inter C₂.1.pos) :=
      ⟨z.1.2, prodSnd_mem_pos P₁ z.2.1, prodSnd_mem_pos P₂ z.2.2⟩
    ⟨(ℬ.βInter B₁ B₂ zX).1.prod (𝒞.βInter C₁ C₂ zY).1,
      CSBase.prod_mem_prodCarrier ℬ 𝒞 (ℬ.βInter_mem B₁ B₂ zX) (𝒞.βInter_mem C₁ C₂ zY)⟩
  βInter_congr P₁ P₂ {_ _} h := Subtype.ext <| congrArg₂ CompSubset.prod
    (congrArg Subtype.val (ℬ.βInter_congr (prodFst P₁) (prodFst P₂) h.1))
    (congrArg Subtype.val (𝒞.βInter_congr (prodSnd P₁) (prodSnd P₂) h.2))
  mem_pos_βX p := ExtSubset.mem_prod_iff.mpr ⟨ℬ.mem_pos_βX p.1, 𝒞.mem_pos_βX p.2⟩
  mem_pos_βEmpty u := ExtSubset.mem_prod_iff.mpr
    ⟨ℬ.mem_pos_βEmpty ⟨u.1.1, mem_extEmpty_fst⟩, 𝒞.mem_pos_βEmpty ⟨u.1.2, mem_extEmpty_snd⟩⟩
  βEmpty_le u :=
    (CompSubset.prod_mono (ℬ.βEmpty_le ⟨u.1.1, mem_extEmpty_fst⟩)
      (𝒞.βEmpty_le ⟨u.1.2, mem_extEmpty_snd⟩)).trans
      (CompSubset.botSubset_prod_botSubset (X := X) (Y := Y)).le
  mem_pos_βInter P₁ P₂ z := ExtSubset.mem_prod_iff.mpr
    ⟨ℬ.mem_pos_βInter (prodFst P₁) (prodFst P₂)
        ⟨z.1.1, prodFst_mem_pos P₁ z.2.1, prodFst_mem_pos P₂ z.2.2⟩,
      𝒞.mem_pos_βInter (prodSnd P₁) (prodSnd P₂)
        ⟨z.1.2, prodSnd_mem_pos P₁ z.2.1, prodSnd_mem_pos P₂ z.2.2⟩⟩
  βInter_le P₁ P₂ z := by
    have hle := CompSubset.prod_mono
      (ℬ.βInter_le (prodFst P₁) (prodFst P₂)
        ⟨z.1.1, prodFst_mem_pos P₁ z.2.1, prodFst_mem_pos P₂ z.2.2⟩)
      (𝒞.βInter_le (prodSnd P₁) (prodSnd P₂)
        ⟨z.1.2, prodSnd_mem_pos P₁ z.2.1, prodSnd_mem_pos P₂ z.2.2⟩)
    rw [← CompSubset.prod_inter_prod, prodFst_prod_prodSnd P₁, prodFst_prod_prodSnd P₂] at hle
    exact hle

theorem carrier_prod_def (ℬ : CSBase X) (𝒞 : CSBase Y) :
    (ℬ.prod 𝒞).carrier = ℬ.prodCarrier 𝒞 := by rfl

@[simp, grind =] theorem carrier_prod (ℬ : CSBase X) (𝒞 : CSBase Y) :
    (ℬ.prod 𝒞).carrier = ℬ.prodCarrier 𝒞 := by rfl

@[simp, grind =] theorem val_prod_βX (ℬ : CSBase X) (𝒞 : CSBase Y) (p : X × Y) :
    ((ℬ.prod 𝒞).βX p).1 = (ℬ.βX p.1).1.prod (𝒞.βX p.2).1 := by rfl

theorem val_prod_βEmpty (ℬ : CSBase X) (𝒞 : CSBase Y) (u : ↥(ExtSubset.extEmpty (X × Y)))
    (huX : u.1.1 ∈ ExtSubset.extEmpty X) (huY : u.1.2 ∈ ExtSubset.extEmpty Y) :
    ((ℬ.prod 𝒞).βEmpty u).1 =
      (ℬ.βEmpty ⟨u.1.1, huX⟩).1.prod (𝒞.βEmpty ⟨u.1.2, huY⟩).1 := by rfl

/-- Representation-independent evaluation of the product intersection modulus `(ℬ.prod 𝒞).βInter`
for any factorizations `P₁ = B₁ × C₁` and `P₂ = B₂ × C₂`. -/
theorem val_prod_βInter (ℬ : CSBase X) (𝒞 : CSBase Y)
    {P₁ P₂ : ↥(ℬ.prod 𝒞).carrier} {B₁ B₂ : ↥ℬ.carrier} {C₁ C₂ : ↥𝒞.carrier}
    (h₁ : P₁.1 = B₁.1.prod C₁.1) (h₂ : P₂.1 = B₂.1.prod C₂.1)
    (z : ↥(P₁.1.pos.inter P₂.1.pos))
    (hzX : z.1.1 ∈ B₁.1.pos.inter B₂.1.pos) (hzY : z.1.2 ∈ C₁.1.pos.inter C₂.1.pos) :
    ((ℬ.prod 𝒞).βInter P₁ P₂ z).1 =
      (ℬ.βInter B₁ B₂ ⟨z.1.1, hzX⟩).1.prod (𝒞.βInter C₁ C₂ ⟨z.1.2, hzY⟩).1 := by
  rcases prodFst_eq_of_mem_pos P₁ h₁ z.2.1 with ⟨hB₁, hC₁⟩
  rcases prodFst_eq_of_mem_pos P₂ h₂ z.2.2 with ⟨hB₂, hC₂⟩
  change ((ℬ.βInter (prodFst P₁) (prodFst P₂) _).1.prod
      (𝒞.βInter (prodSnd P₁) (prodSnd P₂) _).1) =
    (ℬ.βInter B₁ B₂ ⟨z.1.1, hzX⟩).1.prod (𝒞.βInter C₁ C₂ ⟨z.1.2, hzY⟩).1
  congr 1 <;> congr 1
  · subst hB₁; subst hB₂; rfl
  · subst hC₁; subst hC₂; rfl

/-- The product base `ℬ.prod 𝒞` preserves `IsCoveringInter`. -/
theorem IsCoveringInter.prod {ℬ : CSBase X} {𝒞 : CSBase Y}
    (hℬ : ℬ.IsCoveringInter) (h𝒞 : 𝒞.IsCoveringInter) : (ℬ.prod 𝒞).IsCoveringInter := by
  rw [isCoveringInter_iff_iInter_neg_le]
  intro P₁ P₂ w hw
  rcases P₁.2 with ⟨B₁, hB₁, C₁, hC₁, hP₁⟩
  rcases P₂.2 with ⟨B₂, hB₂, C₂, hC₂, hP₂⟩
  have hw' : ∀ z : ↥(P₁.1.pos.inter P₂.1.pos), w ∈ ((ℬ.prod 𝒞).βInter P₁ P₂ z).1.neg :=
    ExtSubset.mem_iInter_iff.mp hw
  classical
  have hcov_or : w.1 ∈ B₁.neg.union B₂.neg ∨ w.2 ∈ C₁.neg.union C₂.neg := by
    by_cases hX : ∀ u : ↥(B₁.pos.inter B₂.pos),
        w.1 ∈ (ℬ.βInter ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ u).1.neg
    · exact Or.inl ((ℬ.isCoveringInter_iff_iInter_neg_le.mp hℬ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩)
        (ExtSubset.mem_iInter_iff.mpr hX))
    · push Not at hX
      rcases hX with ⟨u₀, hu₀⟩
      refine Or.inr ((𝒞.isCoveringInter_iff_iInter_neg_le.mp h𝒞 ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩)
        (ExtSubset.mem_iInter_iff.mpr fun v ↦ ?_))
      have hz₁ : (u₀.1, v.1) ∈ P₁.1.pos := by
        rw [← hP₁, CompSubset.pos_prod, ExtSubset.mem_prod_iff]; exact ⟨u₀.2.1, v.2.1⟩
      have hz₂ : (u₀.1, v.1) ∈ P₂.1.pos := by
        rw [← hP₂, CompSubset.pos_prod, ExtSubset.mem_prod_iff]; exact ⟨u₀.2.2, v.2.2⟩
      have hmem := hw' ⟨(u₀.1, v.1), hz₁, hz₂⟩
      have hval := val_prod_βInter ℬ 𝒞 (B₁ := ⟨B₁, hB₁⟩) (B₂ := ⟨B₂, hB₂⟩)
        (C₁ := ⟨C₁, hC₁⟩) (C₂ := ⟨C₂, hC₂⟩) hP₁.symm hP₂.symm
        ⟨(u₀.1, v.1), hz₁, hz₂⟩ u₀.2 v.2
      rw [hval, CompSubset.neg_prod, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
        ExtSubset.mem_prod_iff] at hmem
      exact hmem.elim (fun h ↦ False.elim (hu₀ h.1)) fun h ↦ h.2
  rw [← hP₁, ← hP₂, ExtSubset.mem_union_iff, CompSubset.neg_prod, CompSubset.neg_prod,
    ExtSubset.mem_union_iff, ExtSubset.mem_union_iff, ExtSubset.mem_prod_iff,
    ExtSubset.mem_prod_iff, ExtSubset.mem_prod_iff, ExtSubset.mem_prod_iff]
  rcases hcov_or with (h | h) | (h | h)
  · exact Or.inl (Or.inl ⟨h, ExtSubset.mem_univ _⟩)
  · exact Or.inr (Or.inl ⟨h, ExtSubset.mem_univ _⟩)
  · exact Or.inl (Or.inr ⟨ExtSubset.mem_univ _, h⟩)
  · exact Or.inr (Or.inr ⟨ExtSubset.mem_univ _, h⟩)

/-- The product base `ℬ.prod 𝒞` preserves `IsCovering`. -/
theorem IsCovering.prod {ℬ : CSBase X} {𝒞 : CSBase Y}
    (hℬ : ℬ.IsCovering) (h𝒞 : 𝒞.IsCovering) : (ℬ.prod 𝒞).IsCovering :=
  (isCovering_def _).mpr ⟨(ℬ.prod 𝒞).isCoveringTop, (ℬ.prod 𝒞).isCoveringBot,
    ((isCovering_def _).mp hℬ).2.2.prod ((isCovering_def _).mp h𝒞).2.2⟩

end ProductBase

end CSBase

/-- Product `csb`-space `(X × Y, ℬ_X × ℬ_Y)`. -/
@[expose] noncomputable def CSBSpace.prod (X Y : CSBSpace.{u}) : CSBSpace.{u} :=
  ⟨X.carrier × Y.carrier, X.base.prod Y.base⟩

@[simp] theorem CSBSpace.carrier_prod (X Y : CSBSpace.{u}) :
    (X.prod Y).carrier = (X.carrier × Y.carrier) := by rfl

@[simp] theorem CSBSpace.base_prod (X Y : CSBSpace.{u}) :
    (X.prod Y).base = X.base.prod Y.base := by rfl

/-! ### Projections, pairing, and binary products in `CSBSpace` and `CSBPointContCat` -/

section PointwiseProjections

variable {X : Type u} {Y : Type v} [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]

/-- First projection `pr_X : X × Y → X` as a pointwise `csb`-continuous function with modulus
`ω_{(x, y)}(D) = D × β_Y(y)`. -/
noncomputable def CSBPointwiseContFun.fst (ℬ : CSBase X) (𝒞 : CSBase Y) :
    CSBPointwiseContFun (ℬ.prod 𝒞) ℬ :=
  CSBPointwiseContFun.ofMod (SetoidFun.fst X Y) (SetoidFun.isStronglyExtensional_fst X Y)
    (fun p D ↦ ⟨D.1.prod (𝒞.βX p.2).1, CSBase.mem_baseAt_iff.mpr
      ⟨CSBase.prod_mem_prodCarrier ℬ 𝒞 (ℬ.baseAt_le_carrier p.1 D.2) (𝒞.βX_mem p.2),
        ExtSubset.mem_prod_iff.mpr ⟨CSBase.mem_pos_of_baseAt D, 𝒞.mem_pos_βX p.2⟩⟩⟩)
    (fun {_ _} hpp' D ↦ congrArg (D.1.prod ·) (congrArg Subtype.val (𝒞.βX_congr hpp'.2)))
    (fun p D ↦ by rw [CompSubset.preimage_fst]; exact CompSubset.prod_mono le_rfl (𝒞.βX_le p.2))

theorem CSBPointwiseContFun.fst_apply (ℬ : CSBase X) (𝒞 : CSBase Y) (p : X × Y) :
    CSBPointwiseContFun.fst ℬ 𝒞 p = p.1 := by rfl

@[simp, grind =] theorem CSBPointwiseContFun.toSetoidFun_fst (ℬ : CSBase X) (𝒞 : CSBase Y) :
    (CSBPointwiseContFun.fst ℬ 𝒞).toSetoidFun = SetoidFun.fst X Y := by rfl

@[simp, grind =] theorem CSBPointwiseContFun.val_mod_fst (ℬ : CSBase X) (𝒞 : CSBase Y)
    (p : X × Y) (D : ↥(ℬ.baseAt (CSBPointwiseContFun.fst ℬ 𝒞 p))) :
    ((CSBPointwiseContFun.fst ℬ 𝒞).mod p D).1 = D.1.prod (𝒞.βX p.2).1 := by rfl

/-- Evaluation of the pullback openness modulus of `CSBPointwiseContFun.fst` on `(G, op_G)`:
`op_{pr_X⁻¹(G)}(x, y) = op_G(x) × β_Y(y)`. -/
theorem CSBPointwiseContFun.val_opPull_fst_apply (ℬ : CSBase X) (𝒞 : CSBase Y)
    {G : CompSubset X} (opG : ℬ.OpenMod G)
    (p : ↥(CompSubset.preimage (CSBPointwiseContFun.fst ℬ 𝒞).toSetoidFun
      (CSBPointwiseContFun.fst ℬ 𝒞).isStronglyExtensional G).pos) :
    ((CSBPointwiseContFun.fst ℬ 𝒞).toCSBContFun.opPull opG p).1 =
      (opG ⟨p.1.1, CSBPointwiseContFun.fst_apply ℬ 𝒞 p.1 ▸
        ExtSubset.mem_preimage_iff.mp p.2⟩).1.prod (𝒞.βX p.1.2).1 := by rfl

/-- Second projection `pr_Y : X × Y → Y` as a pointwise `csb`-continuous function with modulus
`ω_{(x, y)}(E) = β_X(x) × E`. -/
noncomputable def CSBPointwiseContFun.snd (ℬ : CSBase X) (𝒞 : CSBase Y) :
    CSBPointwiseContFun (ℬ.prod 𝒞) 𝒞 :=
  CSBPointwiseContFun.ofMod (SetoidFun.snd X Y) (SetoidFun.isStronglyExtensional_snd X Y)
    (fun p E ↦ ⟨(ℬ.βX p.1).1.prod E.1, CSBase.mem_baseAt_iff.mpr
      ⟨CSBase.prod_mem_prodCarrier ℬ 𝒞 (ℬ.βX_mem p.1) (𝒞.baseAt_le_carrier p.2 E.2),
        ExtSubset.mem_prod_iff.mpr ⟨ℬ.mem_pos_βX p.1, CSBase.mem_pos_of_baseAt E⟩⟩⟩)
    (fun {_ _} hpp' E ↦ congrArg (·.prod E.1) (congrArg Subtype.val (ℬ.βX_congr hpp'.1)))
    (fun p E ↦ by rw [CompSubset.preimage_snd]; exact CompSubset.prod_mono (ℬ.βX_le p.1) le_rfl)

theorem CSBPointwiseContFun.snd_apply (ℬ : CSBase X) (𝒞 : CSBase Y) (p : X × Y) :
    CSBPointwiseContFun.snd ℬ 𝒞 p = p.2 := by rfl

@[simp, grind =] theorem CSBPointwiseContFun.toSetoidFun_snd (ℬ : CSBase X) (𝒞 : CSBase Y) :
    (CSBPointwiseContFun.snd ℬ 𝒞).toSetoidFun = SetoidFun.snd X Y := by rfl

@[simp, grind =] theorem CSBPointwiseContFun.val_mod_snd (ℬ : CSBase X) (𝒞 : CSBase Y)
    (p : X × Y) (E : ↥(𝒞.baseAt (CSBPointwiseContFun.snd ℬ 𝒞 p))) :
    ((CSBPointwiseContFun.snd ℬ 𝒞).mod p E).1 = (ℬ.βX p.1).1.prod E.1 := by rfl

/-- Evaluation of the pullback openness modulus of `CSBPointwiseContFun.snd` on `(H, op_H)`:
`op_{pr_Y⁻¹(H)}(x, y) = β_X(x) × op_H(y)`. -/
theorem CSBPointwiseContFun.val_opPull_snd_apply (ℬ : CSBase X) (𝒞 : CSBase Y)
    {H : CompSubset Y} (opH : 𝒞.OpenMod H)
    (p : ↥(CompSubset.preimage (CSBPointwiseContFun.snd ℬ 𝒞).toSetoidFun
      (CSBPointwiseContFun.snd ℬ 𝒞).isStronglyExtensional H).pos) :
    ((CSBPointwiseContFun.snd ℬ 𝒞).toCSBContFun.opPull opH p).1 =
      (ℬ.βX p.1.1).1.prod (opH ⟨p.1.2, CSBPointwiseContFun.snd_apply ℬ 𝒞 p.1 ▸
        ExtSubset.mem_preimage_iff.mp p.2⟩).1 := by rfl

/-- First projection `pr_X : X × Y → X` as a `CSBContFun`. -/
noncomputable def CSBContFun.fst (ℬ : CSBase X) (𝒞 : CSBase Y) :
    CSBContFun (ℬ.prod 𝒞) ℬ := (CSBPointwiseContFun.fst ℬ 𝒞).toCSBContFun

theorem CSBContFun.fst_apply (ℬ : CSBase X) (𝒞 : CSBase Y) (p : X × Y) :
    CSBContFun.fst ℬ 𝒞 p = p.1 := by rfl

@[simp, grind =] theorem CSBContFun.toSetoidFun_fst (ℬ : CSBase X) (𝒞 : CSBase Y) :
    (CSBContFun.fst ℬ 𝒞).toSetoidFun = SetoidFun.fst X Y := by rfl

/-- Second projection `pr_Y : X × Y → Y` as a `CSBContFun`. -/
noncomputable def CSBContFun.snd (ℬ : CSBase X) (𝒞 : CSBase Y) :
    CSBContFun (ℬ.prod 𝒞) 𝒞 := (CSBPointwiseContFun.snd ℬ 𝒞).toCSBContFun

theorem CSBContFun.snd_apply (ℬ : CSBase X) (𝒞 : CSBase Y) (p : X × Y) :
    CSBContFun.snd ℬ 𝒞 p = p.2 := by rfl

@[simp, grind =] theorem CSBContFun.toSetoidFun_snd (ℬ : CSBase X) (𝒞 : CSBase Y) :
    (CSBContFun.snd ℬ 𝒞).toSetoidFun = SetoidFun.snd X Y := by rfl

end PointwiseProjections

private lemma opPull_ofBase_congr {Z : Type w} {X' : Type*} [Ineq Z] [IsExtIneq Z]
    [Ineq X'] [IsExtIneq X'] {𝒟 : CSBase Z} {ℬ' : CSBase X'} (F : CSBContFun 𝒟 ℬ')
    {B₁ B₂ : ↥ℬ'.carrier} (hB : B₁ = B₂) {z z' : Z} (hzz' : z ≈ z')
    (hz₁ : z ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional B₁.1).pos)
    (hz₂ : z' ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional B₂.1).pos) :
    F.opPull (CSBase.OpenMod.ofBase ℬ' B₁) ⟨z, hz₁⟩ =
      F.opPull (CSBase.OpenMod.ofBase ℬ' B₂) ⟨z', hz₂⟩ := by
  subst hB; exact (F.opPull (CSBase.OpenMod.ofBase ℬ' B₁)).map_equiv hzz'

section ProductPairing

variable {Z : Type w} {X : Type u} {Y : Type v}

/-- Pairing `z ↦ (f z, g z)` of two `SetoidFun`s into a product Bishop set. -/
def SetoidFun.prodMk [Setoid Z] [Setoid X] [Setoid Y]
    (f : SetoidFun Z X) (g : SetoidFun Z Y) : SetoidFun Z (X × Y) :=
  ⟨fun z ↦ (f z, g z), fun h ↦ ⟨f.map_equiv h, g.map_equiv h⟩⟩

theorem SetoidFun.prodMk_def [Setoid Z] [Setoid X] [Setoid Y]
    (f : SetoidFun Z X) (g : SetoidFun Z Y) (z : Z) :
    SetoidFun.prodMk f g z = (f z, g z) := by rfl

@[simp, grind =] theorem SetoidFun.prodMk_apply [Setoid Z] [Setoid X] [Setoid Y]
    (f : SetoidFun Z X) (g : SetoidFun Z Y) (z : Z) :
    SetoidFun.prodMk f g z = (f z, g z) := by rfl

/-- Pairing of two strongly extensional `SetoidFun`s is strongly extensional. -/
theorem SetoidFun.isStronglyExtensional_prodMk [Ineq Z] [Ineq X] [Ineq Y]
    {f : SetoidFun Z X} {g : SetoidFun Z Y}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional) :
    (SetoidFun.prodMk f g).IsStronglyExtensional := fun _ _ h ↦
  h.elim (fun hx ↦ hf hx) (fun hy ↦ hg hy)

/-- Preimage of a complemented product `B.prod C` under `(f, g)` equals `f⁻¹(B) ∩ g⁻¹(C)`. -/
theorem CompSubset.preimage_prodMk_prod [Ineq Z] [Ineq X] [Ineq Y]
    {f : SetoidFun Z X} {g : SetoidFun Z Y}
    (hf : f.IsStronglyExtensional) (hg : g.IsStronglyExtensional)
    (B : CompSubset X) (C : CompSubset Y) :
    CompSubset.preimage (SetoidFun.prodMk f g) (SetoidFun.isStronglyExtensional_prodMk hf hg)
        (B.prod C) =
      (CompSubset.preimage f hf B).inter (CompSubset.preimage g hg C) := by
  ext z <;> simp

variable [Ineq Z] [IsExtIneq Z] [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
  {𝒟 : CSBase Z} {ℬ : CSBase X} {𝒞 : CSBase Y}

private lemma prodMk_inter_heq {D₁ D₁' D₂ D₂' : ↥𝒟.carrier} (h₁ : D₁ = D₁') (h₂ : D₂ = D₂')
    {z z' : Z} (hzz' : z ≈ z')
    (hz : z ∈ D₁.1.pos.inter D₂.1.pos) (hz' : z' ∈ D₁'.1.pos.inter D₂'.1.pos) :
    𝒟.βInter D₁ D₂ ⟨z, hz⟩ = 𝒟.βInter D₁' D₂' ⟨z', hz'⟩ := by
  subst h₁; subst h₂; exact 𝒟.βInter_congr D₁ D₂ hzz'

private noncomputable def prodMkOpPull (F : CSBContFun 𝒟 ℬ) (G : CSBContFun 𝒟 𝒞)
    {K : CompSubset (X × Y)} (opK : (ℬ.prod 𝒞).OpenMod K) :
    𝒟.OpenMod (CompSubset.preimage (SetoidFun.prodMk F.toSetoidFun G.toSetoidFun)
      (SetoidFun.isStronglyExtensional_prodMk F.isStronglyExtensional G.isStronglyExtensional)
      K) :=
  let fg := SetoidFun.prodMk F.toSetoidFun G.toSetoidFun
  let hfg := SetoidFun.isStronglyExtensional_prodMk F.isStronglyExtensional G.isStronglyExtensional
  let B := fun (z : ↥(CompSubset.preimage fg hfg K).pos) ↦
    CSBase.prodFst (opK ⟨fg z.1, ExtSubset.mem_preimage_iff.mp z.2⟩)
  let C := fun (z : ↥(CompSubset.preimage fg hfg K).pos) ↦
    CSBase.prodSnd (opK ⟨fg z.1, ExtSubset.mem_preimage_iff.mp z.2⟩)
  let D₁ := fun (z : ↥(CompSubset.preimage fg hfg K).pos) ↦
    F.opPull (CSBase.OpenMod.ofBase ℬ (B z))
      ⟨z.1, ExtSubset.mem_preimage_iff.mpr (CSBase.prodFst_mem_pos _ (opK.mem_pos _))⟩
  let D₂ := fun (z : ↥(CompSubset.preimage fg hfg K).pos) ↦
    G.opPull (CSBase.OpenMod.ofBase 𝒞 (C z))
      ⟨z.1, ExtSubset.mem_preimage_iff.mpr (CSBase.prodSnd_mem_pos _ (opK.mem_pos _))⟩
  { toFun := fun z ↦ 𝒟.βInter (D₁ z) (D₂ z)
      ⟨z.1, (F.opPull (CSBase.OpenMod.ofBase ℬ (B z))).mem_pos _,
        (G.opPull (CSBase.OpenMod.ofBase 𝒞 (C z))).mem_pos _⟩
    map_equiv' := fun {z z'} hzz' ↦ by
      have hP : opK ⟨fg z.1, ExtSubset.mem_preimage_iff.mp z.2⟩ =
          opK ⟨fg z'.1, ExtSubset.mem_preimage_iff.mp z'.2⟩ := opK.map_equiv (fg.map_equiv hzz')
      exact prodMk_inter_heq (opPull_ofBase_congr F (congrArg CSBase.prodFst hP) hzz' _ _)
        (opPull_ofBase_congr G (congrArg CSBase.prodSnd hP) hzz' _ _) hzz' _ _
    mem_pos' := fun z ↦ 𝒟.mem_pos_βInter (D₁ z) (D₂ z) _
    base_le' := fun z ↦ by
      have hz : z.1 ∈ (D₁ z).1.pos.inter (D₂ z).1.pos :=
        ⟨(F.opPull (CSBase.OpenMod.ofBase ℬ (B z))).mem_pos _,
         (G.opPull (CSBase.OpenMod.ofBase 𝒞 (C z))).mem_pos _⟩
      have hle := (𝒟.βInter_le (D₁ z) (D₂ z) ⟨z.1, hz⟩).trans (compSubset_le_inter
        (inf_le_left.trans ((F.opPull (CSBase.OpenMod.ofBase ℬ (B z))).base_le _))
        (inf_le_right.trans ((G.opPull (CSBase.OpenMod.ofBase 𝒞 (C z))).base_le _)))
      have hpre :
          (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional (B z).1).inter
            (CompSubset.preimage G.toSetoidFun G.isStronglyExtensional (C z).1) =
          CompSubset.preimage fg hfg (opK ⟨fg z.1, ExtSubset.mem_preimage_iff.mp z.2⟩).1 :=
        (CompSubset.preimage_prodMk_prod F.isStronglyExtensional G.isStronglyExtensional
          (B z).1 (C z).1).symm.trans
          (congrArg (CompSubset.preimage fg hfg) (CSBase.prodFst_prod_prodSnd _))
      exact hle.trans (hpre ▸ CompSubset.preimage_mono hfg (opK.base_le _)) }

/-- Pairing `(F, G) : CSBContFun 𝒟 (ℬ.prod 𝒞)` of two `csb`-continuous functions. -/
noncomputable def CSBContFun.prodMk (F : CSBContFun 𝒟 ℬ) (G : CSBContFun 𝒟 𝒞) :
    CSBContFun 𝒟 (ℬ.prod 𝒞) where
  toSetoidFun := SetoidFun.prodMk F.toSetoidFun G.toSetoidFun
  isStronglyExtensional :=
    SetoidFun.isStronglyExtensional_prodMk F.isStronglyExtensional G.isStronglyExtensional
  opPull opK := prodMkOpPull F G opK

theorem CSBContFun.prodMk_apply (F : CSBContFun 𝒟 ℬ) (G : CSBContFun 𝒟 𝒞) (z : Z) :
    F.prodMk G z = (F z, G z) := by rfl

@[simp, grind =] theorem CSBContFun.toSetoidFun_prodMk (F : CSBContFun 𝒟 ℬ)
    (G : CSBContFun 𝒟 𝒞) :
    (F.prodMk G).toSetoidFun = SetoidFun.prodMk F.toSetoidFun G.toSetoidFun := by rfl

private noncomputable def prodMkPointwiseMod
    (F : CSBPointwiseContFun 𝒟 ℬ) (G : CSBPointwiseContFun 𝒟 𝒞)
    (z : Z) (P : ↥((ℬ.prod 𝒞).baseAt (F z, G z))) : ↥(𝒟.baseAt z) :=
  let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P.1, (ℬ.prod 𝒞).baseAt_le_carrier _ P.2⟩
  let B : ↥(ℬ.baseAt (F z)) := ⟨(CSBase.prodFst Pc).1, CSBase.mem_baseAt_iff.mpr
    ⟨(CSBase.prodFst Pc).2, CSBase.prodFst_mem_pos Pc (CSBase.mem_pos_of_baseAt P)⟩⟩
  let C : ↥(𝒞.baseAt (G z)) := ⟨(CSBase.prodSnd Pc).1, CSBase.mem_baseAt_iff.mpr
    ⟨(CSBase.prodSnd Pc).2, CSBase.prodSnd_mem_pos Pc (CSBase.mem_pos_of_baseAt P)⟩⟩
  let DF := CSBase.baseAtToCarrier (F.mod z B)
  let DG := CSBase.baseAtToCarrier (G.mod z C)
  ⟨(𝒟.βInter DF DG ⟨z, CSBase.mem_pos_of_baseAt (F.mod z B),
      CSBase.mem_pos_of_baseAt (G.mod z C)⟩).1,
    CSBase.mem_baseAt_iff.mpr ⟨𝒟.βInter_mem DF DG _, 𝒟.mem_pos_βInter DF DG _⟩⟩

private lemma prodMk_isPointwiseCont
    (F : CSBPointwiseContFun 𝒟 ℬ) (G : CSBPointwiseContFun 𝒟 𝒞) :
    IsCSBPointwiseContMod (F.toCSBContFun.prodMk G.toCSBContFun) (prodMkPointwiseMod F G) := by
  intro K opK z; apply Subtype.ext; rw [CSBase.OpenMod.val_applyBaseAt]
  let p : ↥K.pos := ⟨(F z.1, G z.1), ExtSubset.mem_preimage_iff.mp z.2⟩
  let B : ↥ℬ.carrier := CSBase.prodFst (opK p)
  let C : ↥𝒞.carrier := CSBase.prodSnd (opK p)
  have hzF : z.1 ∈ (CompSubset.preimage F.toSetoidFun F.isStronglyExtensional B.1).pos :=
    ExtSubset.mem_preimage_iff.mpr (CSBase.prodFst_mem_pos (opK p) (opK.mem_pos p))
  have hzG : z.1 ∈ (CompSubset.preimage G.toSetoidFun G.isStronglyExtensional C.1).pos :=
    ExtSubset.mem_preimage_iff.mpr (CSBase.prodSnd_mem_pos (opK p) (opK.mem_pos p))
  have hF := congrArg Subtype.val <| F.isPointwiseCont (CSBase.OpenMod.ofBase ℬ B) ⟨z.1, hzF⟩
  have hG := congrArg Subtype.val <| G.isPointwiseCont (CSBase.OpenMod.ofBase 𝒞 C) ⟨z.1, hzG⟩
  rw [CSBase.OpenMod.val_applyBaseAt] at hF hG
  have hDF : F.toCSBContFun.opPull (CSBase.OpenMod.ofBase ℬ B) ⟨z.1, hzF⟩ =
      CSBase.baseAtToCarrier (F.mod z.1 ((CSBase.OpenMod.ofBase ℬ B).applyBaseAt
        ⟨F z.1, ExtSubset.mem_preimage_iff.mp hzF⟩)) := Subtype.ext hF
  have hDG : G.toCSBContFun.opPull (CSBase.OpenMod.ofBase 𝒞 C) ⟨z.1, hzG⟩ =
      CSBase.baseAtToCarrier (G.mod z.1 ((CSBase.OpenMod.ofBase 𝒞 C).applyBaseAt
        ⟨G z.1, ExtSubset.mem_preimage_iff.mp hzG⟩)) := Subtype.ext hG
  let P' : ↥(ℬ.prodCarrier 𝒞) :=
    ⟨(opK.applyBaseAt p).1, (ℬ.prod 𝒞).baseAt_le_carrier _ (opK.applyBaseAt p).2⟩
  have hBeq : (CSBase.OpenMod.ofBase ℬ B).applyBaseAt
      ⟨F z.1, ExtSubset.mem_preimage_iff.mp hzF⟩ = ⟨(CSBase.prodFst P').1,
        CSBase.mem_baseAt_iff.mpr ⟨(CSBase.prodFst P').2,
          CSBase.prodFst_mem_pos P' (CSBase.mem_pos_of_baseAt (opK.applyBaseAt p))⟩⟩ :=
    Subtype.ext (by rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply]; rfl)
  have hCeq : (CSBase.OpenMod.ofBase 𝒞 C).applyBaseAt
      ⟨G z.1, ExtSubset.mem_preimage_iff.mp hzG⟩ = ⟨(CSBase.prodSnd P').1,
        CSBase.mem_baseAt_iff.mpr ⟨(CSBase.prodSnd P').2,
          CSBase.prodSnd_mem_pos P' (CSBase.mem_pos_of_baseAt (opK.applyBaseAt p))⟩⟩ :=
    Subtype.ext (by rw [CSBase.OpenMod.val_applyBaseAt, CSBase.OpenMod.ofBase_apply]; rfl)
  rw [hBeq] at hDF; rw [hCeq] at hDG
  exact congrArg Subtype.val (prodMk_inter_heq hDF hDG (Setoid.refl z.1) _ _)

/-- Pairing `(F, G) : CSBPointwiseContFun 𝒟 (ℬ.prod 𝒞)` of two pointwise `csb`-continuous
functions. -/
noncomputable def CSBPointwiseContFun.prodMk
    (F : CSBPointwiseContFun 𝒟 ℬ) (G : CSBPointwiseContFun 𝒟 𝒞) :
    CSBPointwiseContFun 𝒟 (ℬ.prod 𝒞) where
  toCSBContFun := F.toCSBContFun.prodMk G.toCSBContFun
  mod := prodMkPointwiseMod F G
  isPointwiseCont := prodMk_isPointwiseCont F G

theorem CSBPointwiseContFun.prodMk_apply
    (F : CSBPointwiseContFun 𝒟 ℬ) (G : CSBPointwiseContFun 𝒟 𝒞) (z : Z) :
    F.prodMk G z = (F z, G z) := by rfl

@[simp, grind =] theorem CSBPointwiseContFun.toCSBContFun_prodMk
    (F : CSBPointwiseContFun 𝒟 ℬ) (G : CSBPointwiseContFun 𝒟 𝒞) :
    (F.prodMk G).toCSBContFun = F.toCSBContFun.prodMk G.toCSBContFun := by rfl

/-- Representation-independent evaluation of `(F.prodMk G).mod z P` for any factorization
`P.1 = B.1.prod C.1` with `B : ↥(ℬ.baseAt (F z))` and `C : ↥(𝒞.baseAt (G z))`. -/
theorem CSBPointwiseContFun.val_mod_prodMk
    (F : CSBPointwiseContFun 𝒟 ℬ) (G : CSBPointwiseContFun 𝒟 𝒞)
    (z : Z) {P : ↥((ℬ.prod 𝒞).baseAt ((F.prodMk G) z))}
    {B : ↥(ℬ.baseAt (F z))} {C : ↥(𝒞.baseAt (G z))} (hP : P.1 = B.1.prod C.1) :
    ((F.prodMk G).mod z P).1 =
      (𝒟.βInter (CSBase.baseAtToCarrier (F.mod z B)) (CSBase.baseAtToCarrier (G.mod z C))
        ⟨z, CSBase.mem_pos_of_baseAt (F.mod z B),
          CSBase.mem_pos_of_baseAt (G.mod z C)⟩).1 := by
  let P' : ↥((ℬ.prod 𝒞).baseAt (F z, G z)) := P
  let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P'.1, (ℬ.prod 𝒞).baseAt_le_carrier _ P'.2⟩
  rcases CSBase.prodFst_eq_of_mem_pos (B := CSBase.baseAtToCarrier B)
      (C := CSBase.baseAtToCarrier C) Pc hP (CSBase.mem_pos_of_baseAt P') with ⟨hB, hC⟩
  have hB' : (⟨(CSBase.prodFst Pc).1, CSBase.mem_baseAt_iff.mpr
      ⟨(CSBase.prodFst Pc).2, CSBase.prodFst_mem_pos Pc (CSBase.mem_pos_of_baseAt P')⟩⟩ :
      ↥(ℬ.baseAt (F z))) = B := Subtype.ext (congrArg (fun x : ↥ℬ.carrier ↦ x.1) hB)
  have hC' : (⟨(CSBase.prodSnd Pc).1, CSBase.mem_baseAt_iff.mpr
      ⟨(CSBase.prodSnd Pc).2, CSBase.prodSnd_mem_pos Pc (CSBase.mem_pos_of_baseAt P')⟩⟩ :
      ↥(𝒞.baseAt (G z))) = C := Subtype.ext (congrArg (fun x : ↥𝒞.carrier ↦ x.1) hC)
  exact congrArg Subtype.val (prodMk_inter_heq
    (congrArg (fun X ↦ CSBase.baseAtToCarrier (F.mod z X)) hB')
    (congrArg (fun X ↦ CSBase.baseAtToCarrier (G.mod z X)) hC') (Setoid.refl z) _ _)

end ProductPairing

section BinaryProductsContAndPointCont

/-- Canonical binary fan for `X, Y : CSBSpace.{u}`. -/
noncomputable def CSBSpace.prodBinaryFan (X Y : CSBSpace.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := X.prod Y)
    (CSBSpace.homMk (CSBContFun.fst X.base Y.base))
    (CSBSpace.homMk (CSBContFun.snd X.base Y.base))

/-- Universal property proving `CSBSpace.prodBinaryFan X Y` is a categorical product. -/
noncomputable def CSBSpace.isLimitProdBinaryFan (X Y : CSBSpace.{u}) :
    IsLimit (CSBSpace.prodBinaryFan X Y) :=
  BinaryFan.IsLimit.mk (CSBSpace.prodBinaryFan X Y)
    (fun f g ↦ Quotient.liftOn₂ f g
      (fun F G ↦ CSBSpace.homMk (CSBContFun.prodMk F G))
      fun {_ _ _ _} hF hG ↦ Quotient.sound fun z ↦ ⟨hF z, hG z⟩)
    (fun f g ↦ Quotient.inductionOn₂ f g fun F _ ↦ Quotient.sound fun z ↦ Setoid.refl (F z))
    (fun f g ↦ Quotient.inductionOn₂ f g fun _ G ↦ Quotient.sound fun z ↦ Setoid.refl (G z))
    (fun f g m hm₁ hm₂ ↦ Quotient.inductionOn₃ f g m (fun _ _ _ h₁ h₂ ↦
      Quotient.sound fun z ↦
        ⟨(CSBSpace.homMk_eq_iff _ _).mp h₁ z, (CSBSpace.homMk_eq_iff _ _).mp h₂ z⟩) hm₁ hm₂)

/-- `CSBSpace.{u}` (`(csbTop, csbCont)`) has all binary products. -/
instance CSBSpace.instHasBinaryProducts : HasBinaryProducts CSBSpace.{u} :=
  let _ : ∀ {X Y : CSBSpace.{u}}, HasLimit (pair X Y) := fun {X Y} ↦
    HasLimit.mk ⟨CSBSpace.prodBinaryFan X Y, CSBSpace.isLimitProdBinaryFan X Y⟩
  hasBinaryProducts_of_hasLimit_pair CSBSpace.{u}

/-- Product object in `CSBPointContCat.{u}`. -/
@[expose] noncomputable def CSBPointContCat.prod (X Y : CSBPointContCat.{u}) :
    CSBPointContCat.{u} :=
  ⟨X.toCSBSpace.prod Y.toCSBSpace⟩

/-- Canonical binary fan for `X, Y : CSBPointContCat.{u}`. -/
noncomputable def CSBPointContCat.prodBinaryFan (X Y : CSBPointContCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := CSBPointContCat.prod X Y)
    (CSBPointContCat.homMk (CSBPointwiseContFun.fst X.toCSBSpace.base Y.toCSBSpace.base))
    (CSBPointContCat.homMk (CSBPointwiseContFun.snd X.toCSBSpace.base Y.toCSBSpace.base))

/-- Universal property proving `CSBPointContCat.prodBinaryFan X Y` is a categorical product. -/
noncomputable def CSBPointContCat.isLimitProdBinaryFan (X Y : CSBPointContCat.{u}) :
    IsLimit (CSBPointContCat.prodBinaryFan X Y) :=
  BinaryFan.IsLimit.mk (CSBPointContCat.prodBinaryFan X Y)
    (fun f g ↦ Quotient.liftOn₂ f g
      (fun F G ↦ CSBPointContCat.homMk (CSBPointwiseContFun.prodMk F G))
      fun {_ _ _ _} hF hG ↦ Quotient.sound fun z ↦ ⟨hF z, hG z⟩)
    (fun f g ↦ Quotient.inductionOn₂ f g fun F _ ↦ Quotient.sound fun z ↦ Setoid.refl (F z))
    (fun f g ↦ Quotient.inductionOn₂ f g fun _ G ↦ Quotient.sound fun z ↦ Setoid.refl (G z))
    (fun f g m hm₁ hm₂ ↦ Quotient.inductionOn₃ f g m (fun _ _ _ h₁ h₂ ↦
      Quotient.sound fun z ↦ ⟨(CSBPointContCat.homMk_eq_iff _ _).mp h₁ z,
        (CSBPointContCat.homMk_eq_iff _ _).mp h₂ z⟩) hm₁ hm₂)

/-- `CSBPointContCat.{u}` (`(csbTop, csbPointCont)`) has all binary products. -/
instance CSBPointContCat.instHasBinaryProducts : HasBinaryProducts CSBPointContCat.{u} :=
  let _ : ∀ {X Y : CSBPointContCat.{u}}, HasLimit (pair X Y) := fun {X Y} ↦
    HasLimit.mk ⟨CSBPointContCat.prodBinaryFan X Y, CSBPointContCat.isLimitProdBinaryFan X Y⟩
  hasBinaryProducts_of_hasLimit_pair CSBPointContCat.{u}

end BinaryProductsContAndPointCont

/-! ### Uniform base-moduli, uniform projections, `withUniformTop`, and intersection closure -/

namespace CSBase

section UniformBaseModuli

variable {X : Type u} {Y : Type v} [Ineq X] [IsExtIneq X]

/-- A base-modulus `β_X` is uniform if `(X, ∅_X) ∈ ℬ` and `β_X(x) = (X, ∅_X)` for every
`x : X`. -/
def IsUniformTop (ℬ : CSBase X) : Prop :=
  CompSubset.topSubset X ∈ ℬ.carrier ∧ ∀ x : X, (ℬ.βX x).1 = CompSubset.topSubset X

theorem isUniformTop_def (ℬ : CSBase X) : ℬ.IsUniformTop ↔
    CompSubset.topSubset X ∈ ℬ.carrier ∧ ∀ x : X, (ℬ.βX x).1 = CompSubset.topSubset X := by rfl

/-- A base-modulus `β_{∅_X}` is uniform if `(∅_X, X) ∈ ℬ` and `β_{∅_X}(u) = (∅_X, X)` for
every `u ∈ ∅_X`. -/
def IsUniformBot (ℬ : CSBase X) : Prop :=
  CompSubset.botSubset X ∈ ℬ.carrier ∧
    ∀ u : ↥(ExtSubset.extEmpty X), (ℬ.βEmpty u).1 = CompSubset.botSubset X

theorem isUniformBot_def (ℬ : CSBase X) :
    ℬ.IsUniformBot ↔ CompSubset.botSubset X ∈ ℬ.carrier ∧
      ∀ u : ↥(ExtSubset.extEmpty X), (ℬ.βEmpty u).1 = CompSubset.botSubset X := by rfl

/-- A `CSBase X` is intersection-closed if `B₁ ∩ B₂ ∈ ℬ` for all `B₁, B₂ ∈ ℬ`. -/
def IsInterClosed (ℬ : CSBase X) : Prop :=
  ∀ ⦃B₁ B₂ : CompSubset X⦄, B₁ ∈ ℬ.carrier → B₂ ∈ ℬ.carrier → B₁.inter B₂ ∈ ℬ.carrier

theorem isInterClosed_def (ℬ : CSBase X) : ℬ.IsInterClosed ↔
    ∀ ⦃B₁ B₂ : CompSubset X⦄, B₁ ∈ ℬ.carrier → B₂ ∈ ℬ.carrier → B₁.inter B₂ ∈ ℬ.carrier := by
  rfl

variable [Ineq Y] [IsExtIneq Y]

/-- Product of bases with uniform `β_X`, `β_Y` has uniform `β_{X × Y}`. -/
theorem IsUniformTop.prod {ℬ : CSBase X} {𝒞 : CSBase Y}
    (hℬ : ℬ.IsUniformTop) (h𝒞 : 𝒞.IsUniformTop) : (ℬ.prod 𝒞).IsUniformTop :=
  ⟨by rw [carrier_prod, ← CompSubset.topSubset_prod_topSubset]
      exact CSBase.prod_mem_prodCarrier ℬ 𝒞 hℬ.1 h𝒞.1,
    fun p ↦ by rw [val_prod_βX, hℬ.2 p.1, h𝒞.2 p.2, CompSubset.topSubset_prod_topSubset]⟩

/-- Product of bases with uniform `β_{∅_X}`, `β_{∅_Y}` has uniform `β_{∅_{X × Y}}`. -/
theorem IsUniformBot.prod {ℬ : CSBase X} {𝒞 : CSBase Y}
    (hℬ : ℬ.IsUniformBot) (h𝒞 : 𝒞.IsUniformBot) : (ℬ.prod 𝒞).IsUniformBot :=
  ⟨by rw [carrier_prod, ← CompSubset.botSubset_prod_botSubset]
      exact CSBase.prod_mem_prodCarrier ℬ 𝒞 hℬ.1 h𝒞.1,
    fun u ↦ by
      rw [val_prod_βEmpty ℬ 𝒞 u mem_extEmpty_fst mem_extEmpty_snd,
        hℬ.2 ⟨u.1.1, mem_extEmpty_fst⟩, h𝒞.2 ⟨u.1.2, mem_extEmpty_snd⟩,
        CompSubset.botSubset_prod_botSubset]⟩

/-- Product of intersection-closed bases is intersection-closed. -/
theorem IsInterClosed.prod {ℬ : CSBase X} {𝒞 : CSBase Y}
    (hℬ : ℬ.IsInterClosed) (h𝒞 : 𝒞.IsInterClosed) : (ℬ.prod 𝒞).IsInterClosed := by
  rintro P₁ P₂ ⟨B₁, hB₁, C₁, hC₁, rfl⟩ ⟨B₂, hB₂, C₂, hC₂, rfl⟩
  rw [carrier_prod, CompSubset.prod_inter_prod]
  exact CSBase.prod_mem_prodCarrier ℬ 𝒞 (hℬ hB₁ hB₂) (h𝒞 hC₁ hC₂)

private noncomputable def withUniformTopβInter (ℬ : CSBase X)
    (B₁ B₂ : ↥(ℬ.carrier.union (ExtSubset.singleton (CompSubset.topSubset X))))
    (z : ↥(B₁.1.pos.inter B₂.1.pos)) :
    ↥(ℬ.carrier.union (ExtSubset.singleton (CompSubset.topSubset X))) := by
  classical
  exact if h₁ : B₁.1 ∈ ℬ.carrier then
    if h₂ : B₂.1 ∈ ℬ.carrier then
      ⟨(ℬ.βInter ⟨B₁.1, h₁⟩ ⟨B₂.1, h₂⟩ z).1, Or.inl (ℬ.βInter_mem _ _ _)⟩
    else B₁
  else B₂

private lemma withUniformTop_notMem_eq {ℬ : CSBase X}
    {B : ↥(ℬ.carrier.union (ExtSubset.singleton (CompSubset.topSubset X)))}
    (hnot : B.1 ∉ ℬ.carrier) : B.1 = CompSubset.topSubset X :=
  (CompSubset.equiv_iff_eq _ _).mp (B.2.resolve_left hnot)

/-- Adjoin `(X, ∅_X)` to `ℬ` and replace `β_X` by the constant uniform modulus `x ↦ (X, ∅_X)`. -/
noncomputable def withUniformTop (ℬ : CSBase X) : CSBase X where
  carrier := ℬ.carrier.union (ExtSubset.singleton (CompSubset.topSubset X))
  βX _ := ⟨CompSubset.topSubset X, Or.inr (ExtSubset.mem_singleton_self _)⟩
  βX_congr {_ _} _ := rfl
  βEmpty u := ⟨(ℬ.βEmpty u).1, Or.inl (ℬ.βEmpty_mem u)⟩
  βInter := withUniformTopβInter ℬ
  βInter_congr B₁ B₂ {z z'} h := by
    classical
    dsimp [withUniformTopβInter]; split_ifs with h₁ h₂
    · exact Subtype.ext (congrArg (fun x : ↥ℬ.carrier ↦ x.1)
        (ℬ.βInter_congr ⟨B₁.1, h₁⟩ ⟨B₂.1, h₂⟩ h))
    · rfl
    · rfl
  mem_pos_βX x := ExtSubset.mem_univ x
  mem_pos_βEmpty u := ℬ.mem_pos_βEmpty u
  βEmpty_le u := ℬ.βEmpty_le u
  mem_pos_βInter B₁ B₂ z := by
    classical
    dsimp [withUniformTopβInter]; split_ifs with h₁ h₂
    · exact ℬ.mem_pos_βInter ⟨B₁.1, h₁⟩ ⟨B₂.1, h₂⟩ z
    · exact z.2.1
    · exact z.2.2
  βInter_le B₁ B₂ z := by
    classical
    dsimp [withUniformTopβInter]; split_ifs with h₁ h₂
    · exact ℬ.βInter_le ⟨B₁.1, h₁⟩ ⟨B₂.1, h₂⟩ z
    · exact compSubset_le_inter le_rfl
        (by rw [withUniformTop_notMem_eq h₂]; exact CompSubset.le_topSubset _)
    · exact compSubset_le_inter
        (by rw [withUniformTop_notMem_eq h₁]; exact CompSubset.le_topSubset _) le_rfl

@[simp, grind =] theorem carrier_withUniformTop (ℬ : CSBase X) :
    ℬ.withUniformTop.carrier = ℬ.carrier.union (ExtSubset.singleton (CompSubset.topSubset X)) :=
  by rfl

@[simp, grind =] theorem val_withUniformTop_βX (ℬ : CSBase X) (x : X) :
    (ℬ.withUniformTop.βX x).1 = CompSubset.topSubset X := by rfl

@[simp, grind =] theorem val_withUniformTop_βEmpty (ℬ : CSBase X) (u : ↥(ExtSubset.extEmpty X)) :
    (ℬ.withUniformTop.βEmpty u).1 = (ℬ.βEmpty u).1 := by rfl

private lemma val_withUniformTop_βInter_mem (ℬ : CSBase X)
    (B₁ B₂ : ↥ℬ.withUniformTop.carrier) (h₁ : B₁.1 ∈ ℬ.carrier) (h₂ : B₂.1 ∈ ℬ.carrier)
    (z : ↥(B₁.1.pos.inter B₂.1.pos)) :
    (ℬ.withUniformTop.βInter B₁ B₂ z).1 = (ℬ.βInter ⟨B₁.1, h₁⟩ ⟨B₂.1, h₂⟩ z).1 := by
  classical
  change (withUniformTopβInter ℬ ⟨B₁.1, B₁.2⟩ ⟨B₂.1, B₂.2⟩ z).1 = _; dsimp [withUniformTopβInter]
  rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)]

private lemma val_withUniformTop_βInter_mem_notMem (ℬ : CSBase X)
    (B₁ B₂ : ↥ℬ.withUniformTop.carrier) (h₁ : B₁.1 ∈ ℬ.carrier) (h₂ : B₂.1 ∉ ℬ.carrier)
    (z : ↥(B₁.1.pos.inter B₂.1.pos)) : (ℬ.withUniformTop.βInter B₁ B₂ z).1 = B₁.1 := by
  classical
  change (withUniformTopβInter ℬ ⟨B₁.1, B₁.2⟩ ⟨B₂.1, B₂.2⟩ z).1 = _; dsimp [withUniformTopβInter]
  rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_right_of_eq_false (eq_false h₂)]

private lemma val_withUniformTop_βInter_notMem (ℬ : CSBase X)
    (B₁ B₂ : ↥ℬ.withUniformTop.carrier) (h₁ : B₁.1 ∉ ℬ.carrier)
    (z : ↥(B₁.1.pos.inter B₂.1.pos)) : (ℬ.withUniformTop.βInter B₁ B₂ z).1 = B₂.1 := by
  classical
  change (withUniformTopβInter ℬ ⟨B₁.1, B₁.2⟩ ⟨B₂.1, B₂.2⟩ z).1 = _; dsimp [withUniformTopβInter]
  rw [dite_eq_right_of_eq_false (eq_false h₁)]

/-- `ℬ.withUniformTop` has a uniform top base-modulus. -/
theorem isUniformTop_withUniformTop (ℬ : CSBase X) : ℬ.withUniformTop.IsUniformTop :=
  ⟨Or.inr (ExtSubset.mem_singleton_self _), fun _ ↦ rfl⟩

/-- `ℬ.withUniformTop` preserves `IsUniformBot`. -/
theorem isUniformBot_withUniformTop {ℬ : CSBase X} (h : ℬ.IsUniformBot) :
    ℬ.withUniformTop.IsUniformBot := ⟨Or.inl h.1, fun u ↦ h.2 u⟩

/-- Adjoining `(X, ∅_X)` preserves the induced `cs`-topology `toCSTopology`. -/
theorem toCSTopology_withUniformTop (ℬ : CSBase X) :
    ℬ.withUniformTop.toCSTopology = ℬ.toCSTopology := by
  ext G
  simp only [mem_toCSTopology_iff, isOpen_def, carrier_withUniformTop, ExtSubset.mem_union_iff,
    ExtSubset.mem_singleton_iff, CompSubset.equiv_iff_eq]
  refine ⟨fun hG x hx ↦ ?_, fun hG x hx ↦ ?_⟩
  · rcases hG x hx with ⟨B, hB | rfl, hxB, hBG⟩
    · exact ⟨B, hB, hxB, hBG⟩
    · exact ⟨(ℬ.βX x).1, ℬ.βX_mem x, ℬ.mem_pos_βX x, (ℬ.βX_le x).trans hBG⟩
  · rcases hG x hx with ⟨B, hB, hxB, hBG⟩
    exact ⟨B, Or.inl hB, hxB, hBG⟩

/-- `ℬ.withUniformTop` preserves `IsCovering`. -/
theorem isCovering_withUniformTop {ℬ : CSBase X} (h : ℬ.IsCovering) :
    ℬ.withUniformTop.IsCovering := by
  rw [isCovering_iff_iInter_neg_le]
  intro B₁ B₂ y hy
  have hcov_base : ∀ B : ↥ℬ.carrier,
      ExtSubset.iInter (fun (_ : ↥B.1.pos) ↦ B.1.neg) ≤ B.1.neg := fun B w hw ↦
    ((ℬ.isCovering_iff_iInter_neg_le.mp h B B) (ExtSubset.mem_iInter_iff.mpr fun z ↦
      (ℬ.βInter_le B B z).2 (Or.inl (ExtSubset.mem_iInter_iff.mp hw ⟨z.1, z.2.1⟩)))).elim id id
  have hcov_top :
      ExtSubset.iInter (fun (_ : ↥(CompSubset.topSubset X).pos) ↦ (CompSubset.topSubset X).neg) ≤
        (CompSubset.topSubset X).neg :=
    fun w hw ↦ ℬ.iInter_neg_βX_le_extEmpty (ExtSubset.mem_iInter_iff.mpr fun x ↦
      (ℬ.βX_le x).2 (ExtSubset.mem_iInter_iff.mp hw ⟨x, ExtSubset.mem_univ x⟩))
  by_cases h₁ : B₁.1 ∈ ℬ.carrier
  · by_cases h₂ : B₂.1 ∈ ℬ.carrier
    · refine (ℬ.isCovering_iff_iInter_neg_le.mp h ⟨B₁.1, h₁⟩ ⟨B₂.1, h₂⟩)
        (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_)
      have hz := ExtSubset.mem_iInter_iff.mp hy z
      rwa [val_withUniformTop_βInter_mem ℬ B₁ B₂ h₁ h₂ z] at hz
    · refine Or.inl (hcov_base ⟨B₁.1, h₁⟩ (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_))
      have hz₂ : z.1 ∈ B₂.1.pos := by rw [withUniformTop_notMem_eq h₂]; exact ExtSubset.mem_univ z.1
      have hz := ExtSubset.mem_iInter_iff.mp hy ⟨z.1, z.2, hz₂⟩
      rwa [val_withUniformTop_βInter_mem_notMem ℬ B₁ B₂ h₁ h₂ ⟨z.1, z.2, hz₂⟩] at hz
  · by_cases h₂ : B₂.1 ∈ ℬ.carrier
    · refine Or.inr (hcov_base ⟨B₂.1, h₂⟩ (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_))
      have hz₁ : z.1 ∈ B₁.1.pos := by rw [withUniformTop_notMem_eq h₁]; exact ExtSubset.mem_univ z.1
      have hz := ExtSubset.mem_iInter_iff.mp hy ⟨z.1, hz₁, z.2⟩
      rwa [val_withUniformTop_βInter_notMem ℬ B₁ B₂ h₁ ⟨z.1, hz₁, z.2⟩] at hz
    · have htop₂ : B₂.1 = CompSubset.topSubset X := withUniformTop_notMem_eq h₂
      refine Or.inr (htop₂ ▸ hcov_top (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_))
      have hz₁ : z.1 ∈ B₁.1.pos := by rw [withUniformTop_notMem_eq h₁]; exact ExtSubset.mem_univ z.1
      have hz₂ : z.1 ∈ B₂.1.pos := by rw [htop₂]; exact ExtSubset.mem_univ z.1
      have hz := ExtSubset.mem_iInter_iff.mp hy ⟨z.1, hz₁, hz₂⟩
      rw [val_withUniformTop_βInter_notMem ℬ B₁ B₂ h₁ ⟨z.1, hz₁, hz₂⟩, htop₂] at hz; exact hz

end UniformBaseModuli

end CSBase

section UniformProjectionsAndPairing

variable {X : Type u} {Y : Type v} {Z : Type w}
  [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]

/-- First projection `pr_X : X × Y → X` as a uniformly `csb`-continuous function with modulus
`Ω(C) = C × (Y, ∅_Y)` whenever `β_Y` is uniform. -/
noncomputable def CSBUniformContFun.fst (ℬ : CSBase X) {𝒞 : CSBase Y}
    (hY : 𝒞.IsUniformTop) : CSBUniformContFun (ℬ.prod 𝒞) ℬ :=
  CSBUniformContFun.ofMod (SetoidFun.fst X Y) (SetoidFun.isStronglyExtensional_fst X Y)
    (fun C ↦ ⟨C.1.prod (CompSubset.topSubset Y),
      CSBase.prod_mem_prodCarrier ℬ 𝒞 (ℬ.baseRange_le_carrier _ C.2) hY.1⟩)
    (fun _ _ hx ↦ ExtSubset.mem_prod_iff.mpr ⟨hx, ExtSubset.mem_univ _⟩)
    (fun C ↦ by rw [CompSubset.preimage_fst])

theorem CSBUniformContFun.fst_apply (ℬ : CSBase X) {𝒞 : CSBase Y}
    (hY : 𝒞.IsUniformTop) (p : X × Y) : CSBUniformContFun.fst ℬ hY p = p.1 := by rfl

@[simp, grind =] theorem CSBUniformContFun.toSetoidFun_fst (ℬ : CSBase X) {𝒞 : CSBase Y}
    (hY : 𝒞.IsUniformTop) :
    (CSBUniformContFun.fst ℬ hY).toSetoidFun = SetoidFun.fst X Y := by rfl

@[simp, grind =] theorem CSBUniformContFun.val_mod_fst (ℬ : CSBase X) {𝒞 : CSBase Y}
    (hY : 𝒞.IsUniformTop) (C : ↥(ℬ.baseRange (CSBUniformContFun.fst ℬ hY).toSetoidFun)) :
    ((CSBUniformContFun.fst ℬ hY).mod C).1 = C.1.prod (CompSubset.topSubset Y) := by rfl

/-- Second projection `pr_Y : X × Y → Y` as a uniformly `csb`-continuous function with modulus
`Ω(D) = (X, ∅_X) × D` whenever `β_X` is uniform. -/
noncomputable def CSBUniformContFun.snd {ℬ : CSBase X} (hX : ℬ.IsUniformTop)
    (𝒞 : CSBase Y) : CSBUniformContFun (ℬ.prod 𝒞) 𝒞 :=
  CSBUniformContFun.ofMod (SetoidFun.snd X Y) (SetoidFun.isStronglyExtensional_snd X Y)
    (fun D ↦ ⟨(CompSubset.topSubset X).prod D.1,
      CSBase.prod_mem_prodCarrier ℬ 𝒞 hX.1 (𝒞.baseRange_le_carrier _ D.2)⟩)
    (fun _ _ hy ↦ ExtSubset.mem_prod_iff.mpr ⟨ExtSubset.mem_univ _, hy⟩)
    (fun D ↦ by rw [CompSubset.preimage_snd])

theorem CSBUniformContFun.snd_apply {ℬ : CSBase X} (hX : ℬ.IsUniformTop)
    (𝒞 : CSBase Y) (p : X × Y) : CSBUniformContFun.snd hX 𝒞 p = p.2 := by rfl

@[simp, grind =] theorem CSBUniformContFun.toSetoidFun_snd {ℬ : CSBase X} (hX : ℬ.IsUniformTop)
    (𝒞 : CSBase Y) : (CSBUniformContFun.snd hX 𝒞).toSetoidFun = SetoidFun.snd X Y := by rfl

@[simp, grind =] theorem CSBUniformContFun.val_mod_snd {ℬ : CSBase X} (hX : ℬ.IsUniformTop)
    (𝒞 : CSBase Y) (D : ↥(𝒞.baseRange (CSBUniformContFun.snd hX 𝒞).toSetoidFun)) :
    ((CSBUniformContFun.snd hX 𝒞).mod D).1 = (CompSubset.topSubset X).prod D.1 := by rfl

private lemma baseRange_prodMk_fst [Ineq Z] {ℬ : CSBase X} {𝒞 : CSBase Y}
    {f : SetoidFun Z X} {g : SetoidFun Z Y} (P : ↥((ℬ.prod 𝒞).baseRange (SetoidFun.prodMk f g))) :
    (CSBase.prodFst ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩).1 ∈ ℬ.baseRange f :=
  let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩
  let ⟨z, hz⟩ := (CSBase.mem_baseRange_iff.mp P.2).2
  CSBase.mem_baseRange_iff.mpr ⟨(CSBase.prodFst Pc).2, z, CSBase.prodFst_mem_pos Pc hz⟩

private lemma baseRange_prodMk_snd [Ineq Z] {ℬ : CSBase X} {𝒞 : CSBase Y}
    {f : SetoidFun Z X} {g : SetoidFun Z Y} (P : ↥((ℬ.prod 𝒞).baseRange (SetoidFun.prodMk f g))) :
    (CSBase.prodSnd ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩).1 ∈ 𝒞.baseRange g :=
  let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩
  let ⟨z, hz⟩ := (CSBase.mem_baseRange_iff.mp P.2).2
  CSBase.mem_baseRange_iff.mpr ⟨(CSBase.prodSnd Pc).2, z, CSBase.prodSnd_mem_pos Pc hz⟩

/-- Pairing `(F, G) : CSBUniformContFun 𝒟 (ℬ.prod 𝒞)` when `𝒟` is closed under binary
intersections, via `Ω_{⟨f, g⟩}(B × C) := Ω_f(B) ∩ Ω_g(C)`. -/
noncomputable def CSBUniformContFun.prodMk [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (h𝒟 : 𝒟.IsInterClosed) {ℬ : CSBase X} {𝒞 : CSBase Y}
    (F : CSBUniformContFun 𝒟 ℬ) (G : CSBUniformContFun 𝒟 𝒞) :
    CSBUniformContFun 𝒟 (ℬ.prod 𝒞) :=
  CSBUniformContFun.ofMod
    (SetoidFun.prodMk F.toSetoidFun G.toSetoidFun)
    (SetoidFun.isStronglyExtensional_prodMk F.isStronglyExtensional G.isStronglyExtensional)
    (fun P ↦
      let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩
      let B : ↥(ℬ.baseRange F.toSetoidFun) := ⟨(CSBase.prodFst Pc).1, baseRange_prodMk_fst P⟩
      let C : ↥(𝒞.baseRange G.toSetoidFun) := ⟨(CSBase.prodSnd Pc).1, baseRange_prodMk_snd P⟩
      ⟨(F.mod B).1.inter (G.mod C).1, h𝒟 (F.mod B).2 (G.mod C).2⟩)
    (fun P _ hz ↦
      let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩
      ⟨F.mem_pos_mod _ (CSBase.prodFst_mem_pos Pc hz),
       G.mem_pos_mod _ (CSBase.prodSnd_mem_pos Pc hz)⟩)
    (fun P ↦ by
      let Pc : ↥(ℬ.prodCarrier 𝒞) := ⟨P.1, (ℬ.prod 𝒞).baseRange_le_carrier _ P.2⟩
      let B : ↥(ℬ.baseRange F.toSetoidFun) := ⟨(CSBase.prodFst Pc).1, baseRange_prodMk_fst P⟩
      let C : ↥(𝒞.baseRange G.toSetoidFun) := ⟨(CSBase.prodSnd Pc).1, baseRange_prodMk_snd P⟩
      change (F.mod B).1.inter (G.mod C).1 ≤
        CompSubset.preimage (SetoidFun.prodMk F.toSetoidFun G.toSetoidFun) _ P.1
      rw [← CSBase.prodFst_prod_prodSnd Pc,
        CompSubset.preimage_prodMk_prod F.isStronglyExtensional G.isStronglyExtensional]
      exact compSubset_le_inter (inf_le_left.trans (F.mod_le_preimage B))
        (inf_le_right.trans (G.mod_le_preimage C)))

theorem CSBUniformContFun.prodMk_apply [Ineq Z] [IsExtIneq Z] {𝒟 : CSBase Z}
    (h𝒟 : 𝒟.IsInterClosed) {ℬ : CSBase X} {𝒞 : CSBase Y}
    (F : CSBUniformContFun 𝒟 ℬ) (G : CSBUniformContFun 𝒟 𝒞) (z : Z) :
    CSBUniformContFun.prodMk h𝒟 F G z = (F z, G z) := by rfl

@[simp, grind =] theorem CSBUniformContFun.toSetoidFun_prodMk [Ineq Z] [IsExtIneq Z]
    {𝒟 : CSBase Z} (h𝒟 : 𝒟.IsInterClosed) {ℬ : CSBase X} {𝒞 : CSBase Y}
    (F : CSBUniformContFun 𝒟 ℬ) (G : CSBUniformContFun 𝒟 𝒞) :
    (CSBUniformContFun.prodMk h𝒟 F G).toSetoidFun =
      SetoidFun.prodMk F.toSetoidFun G.toSetoidFun := by rfl

end UniformProjectionsAndPairing

/-! ### Categories `CSBUnifTopCat` and `CSBUnifTopInterCat` -/

/-- Bundled object of `CSBUnifTopCat`: a `CSBSpace` whose top base-modulus `β_X` is uniform. -/
@[ext] structure CSBUnifTopCat : Type (u + 1) where
  /-- The underlying `CSBSpace`. -/
  toCSBSpace : CSBSpace.{u}
  /-- Uniformity of `toCSBSpace.base.βX`. -/
  isUniformTop : toCSBSpace.base.IsUniformTop

namespace CSBUnifTopCat

/-- Construct an object of `CSBUnifTopCat` from `(X, ℬ)` with `ℬ.IsUniformTop`. -/
@[expose] def of (X : Type u) [Ineq X] [IsExtIneq X] (ℬ : CSBase X)
    (h : ℬ.IsUniformTop) : CSBUnifTopCat.{u} := ⟨⟨X, ℬ⟩, h⟩

/-- The category of `csb`-spaces with uniform `β_X` and uniformly `csb`-continuous morphisms
modulo setoid equivalence. -/
instance instCategory : Category.{u} CSBUnifTopCat.{u} where
  Hom X Y := Quotient (CSBUniformContFun.instSetoid X.toCSBSpace.base Y.toCSBSpace.base)
  id X := Quotient.mk' (CSBUniformContFun.id X.toCSBSpace.base)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (CSBUniformContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _

/-- Quotient morphism constructor in `CSBUnifTopCat`. -/
def homMk {X Y : CSBUnifTopCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) : X ⟶ Y := Quotient.mk' F

theorem id_def (X : CSBUnifTopCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (CSBUniformContFun.id X.toCSBSpace.base) := by rfl

@[simp] theorem homMk_id (X : CSBUnifTopCat.{u}) :
    homMk (CSBUniformContFun.id X.toCSBSpace.base) = (𝟙 X : X ⟶ X) := by rfl

@[simp] theorem homMk_comp {X Y Z : CSBUnifTopCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base)
    (G : CSBUniformContFun Y.toCSBSpace.base Z.toCSBSpace.base) :
    homMk F ≫ homMk G = homMk (G.comp F) := by rfl

@[simp, grind =] theorem homMk_eq_iff {X Y : CSBUnifTopCat.{u}}
    (F G : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) :
    homMk F = homMk G ↔ F.toSetoidFun ≈ G.toSetoidFun := Quotient.eq

/-- Faithful forgetful functor `CSBUnifTopCat ⥤ CSBUnifContCat`. -/
def toUnifContFunctor : CSBUnifTopCat.{u} ⥤ CSBUnifContCat.{u} where
  obj X := ⟨X.toCSBSpace⟩
  map f := Quotient.lift (fun F ↦ CSBUnifContCat.homMk F) (fun _ _ h ↦ Quotient.sound h) f
  map_id _ := by rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ by rfl

/-- Faithfulness of `CSBUnifTopCat.toUnifContFunctor`. -/
instance instFaithfulToUnifContFunctor : toUnifContFunctor.{u}.Faithful where
  map_injective {X Y} q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun F₁ F₂ h ↦
    Quotient.sound ((@CSBUnifContCat.homMk_eq_iff ⟨X.toCSBSpace⟩ ⟨Y.toCSBSpace⟩ F₁ F₂).mp h)

end CSBUnifTopCat

/-- Bundled object of `CSBUnifTopInterCat`: a `CSBSpace` whose base has uniform `β_X` and is
closed under binary intersections. -/
@[ext] structure CSBUnifTopInterCat : Type (u + 1) where
  /-- The underlying `CSBSpace`. -/
  toCSBSpace : CSBSpace.{u}
  /-- Uniformity of `toCSBSpace.base.βX`. -/
  isUniformTop : toCSBSpace.base.IsUniformTop
  /-- Closure of `toCSBSpace.base` under binary intersections. -/
  isInterClosed : toCSBSpace.base.IsInterClosed

namespace CSBUnifTopInterCat

/-- Construct an object of `CSBUnifTopInterCat` from `(X, ℬ)` satisfying `IsUniformTop` and
`IsInterClosed`. -/
@[expose] def of (X : Type u) [Ineq X] [IsExtIneq X] (ℬ : CSBase X)
    (htop : ℬ.IsUniformTop) (hinter : ℬ.IsInterClosed) : CSBUnifTopInterCat.{u} :=
  ⟨⟨X, ℬ⟩, htop, hinter⟩

/-- The category of intersection-closed `csb`-spaces with uniform `β_X` and uniformly
`csb`-continuous morphisms modulo setoid equivalence. -/
instance instCategory : Category.{u} CSBUnifTopInterCat.{u} where
  Hom X Y := Quotient (CSBUniformContFun.instSetoid X.toCSBSpace.base Y.toCSBSpace.base)
  id X := Quotient.mk' (CSBUniformContFun.id X.toCSBSpace.base)
  comp f g := Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
    Quotient.sound (CSBUniformContFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
  comp_id f := Quotient.inductionOn f fun _ ↦ Quotient.sound fun _ ↦ Setoid.refl _
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ ↦ Quotient.sound fun _ ↦ Setoid.refl _

/-- Quotient morphism constructor in `CSBUnifTopInterCat`. -/
def homMk {X Y : CSBUnifTopInterCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) : X ⟶ Y := Quotient.mk' F

theorem id_def (X : CSBUnifTopInterCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (CSBUniformContFun.id X.toCSBSpace.base) := by rfl

@[simp] theorem homMk_id (X : CSBUnifTopInterCat.{u}) :
    homMk (CSBUniformContFun.id X.toCSBSpace.base) = (𝟙 X : X ⟶ X) := by rfl

@[simp] theorem homMk_comp {X Y Z : CSBUnifTopInterCat.{u}}
    (F : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base)
    (G : CSBUniformContFun Y.toCSBSpace.base Z.toCSBSpace.base) :
    homMk F ≫ homMk G = homMk (G.comp F) := by rfl

@[simp, grind =] theorem homMk_eq_iff {X Y : CSBUnifTopInterCat.{u}}
    (F G : CSBUniformContFun X.toCSBSpace.base Y.toCSBSpace.base) :
    homMk F = homMk G ↔ F.toSetoidFun ≈ G.toSetoidFun := Quotient.eq

/-- Faithful forgetful functor `CSBUnifTopInterCat ⥤ CSBUnifTopCat`. -/
def toUnifTopFunctor : CSBUnifTopInterCat.{u} ⥤ CSBUnifTopCat.{u} where
  obj X := ⟨X.toCSBSpace, X.isUniformTop⟩
  map f := Quotient.lift (fun F ↦ CSBUnifTopCat.homMk F) (fun _ _ h ↦ Quotient.sound h) f
  map_id _ := by rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ by rfl

/-- Faithfulness of `CSBUnifTopInterCat.toUnifTopFunctor`. -/
instance instFaithfulToUnifTopFunctor : toUnifTopFunctor.{u}.Faithful where
  map_injective {X Y} q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun F₁ F₂ h ↦
    Quotient.sound ((@CSBUnifTopCat.homMk_eq_iff ⟨X.toCSBSpace, X.isUniformTop⟩
      ⟨Y.toCSBSpace, Y.isUniformTop⟩ F₁ F₂).mp h)

/-- Product object in `CSBUnifTopInterCat.{u}`. -/
@[expose] noncomputable def prod (X Y : CSBUnifTopInterCat.{u}) : CSBUnifTopInterCat.{u} :=
  ⟨X.toCSBSpace.prod Y.toCSBSpace, X.isUniformTop.prod Y.isUniformTop,
    X.isInterClosed.prod Y.isInterClosed⟩

/-- Canonical binary fan for `X, Y : CSBUnifTopInterCat.{u}`. -/
noncomputable def prodBinaryFan (X Y : CSBUnifTopInterCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := prod X Y)
    (homMk (CSBUniformContFun.fst X.toCSBSpace.base Y.isUniformTop))
    (homMk (CSBUniformContFun.snd X.isUniformTop Y.toCSBSpace.base))

/-- Universal property proving `CSBUnifTopInterCat.prodBinaryFan X Y` is a categorical
product. -/
noncomputable def isLimitProdBinaryFan (X Y : CSBUnifTopInterCat.{u}) :
    IsLimit (prodBinaryFan X Y) :=
  BinaryFan.IsLimit.mk (prodBinaryFan X Y)
    (fun {Z} f g ↦ Quotient.liftOn₂ f g
      (fun F G ↦ homMk (CSBUniformContFun.prodMk Z.isInterClosed F G))
      fun {_ _ _ _} hF hG ↦ Quotient.sound fun z ↦ ⟨hF z, hG z⟩)
    (fun f g ↦ Quotient.inductionOn₂ f g fun F _ ↦ Quotient.sound fun z ↦ Setoid.refl (F z))
    (fun f g ↦ Quotient.inductionOn₂ f g fun _ G ↦ Quotient.sound fun z ↦ Setoid.refl (G z))
    (fun f g m hm₁ hm₂ ↦ Quotient.inductionOn₃ f g m (fun _ _ _ h₁ h₂ ↦
      Quotient.sound fun z ↦ ⟨(homMk_eq_iff _ _).mp h₁ z, (homMk_eq_iff _ _).mp h₂ z⟩) hm₁ hm₂)

/-- `CSBUnifTopInterCat.{u}` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts CSBUnifTopInterCat.{u} :=
  let _ : ∀ {X Y : CSBUnifTopInterCat.{u}}, HasLimit (pair X Y) := fun {X Y} ↦
    HasLimit.mk ⟨prodBinaryFan X Y, isLimitProdBinaryFan X Y⟩
  hasBinaryProducts_of_hasLimit_pair CSBUnifTopInterCat.{u}
end CSBUnifTopInterCat

/-! ### Source-errata counterexamples for uniform base-moduli and products -/
section Counterexamples

@[instance_reducible] private def uEqIneq (A : Type 0) : Ineq (ULift.{u} A) :=
  Ineq.ofEq (ULift.{u} A)
private lemma uEqIsExtIneq (A : Type 0) : @IsExtIneq (ULift.{u} A) (uEqIneq.{u} A) :=
  isExtIneq_ofEq (ULift.{u} A)

private def uFin4Sub (k : Fin 4) : @CompSubset (ULift.{u} (Fin 4)) (uEqIneq.{u} (Fin 4)) :=
  let _ := uEqIneq.{u} (Fin 4)
  ⟨⟨{x | x.down ≠ k}, fun h hx ↦ h ▸ hx⟩, ⟨{x | x.down = k}, fun h hx ↦ h ▸ hx⟩,
   fun _ hx _ hy hxy ↦ hx (hxy ▸ hy)⟩

private def uFin4Sing (k : Fin 4) : @CompSubset (ULift.{u} (Fin 4)) (uEqIneq.{u} (Fin 4)) :=
  let _ := uEqIneq.{u} (Fin 4)
  ⟨⟨{x | x.down = k}, fun h hx ↦ h ▸ hx⟩, ⟨{x | x.down ≠ k}, fun h hx ↦ h ▸ hx⟩,
   fun _ hx _ hy hxy ↦ hy (hxy ▸ hx)⟩

private def uFin4Base :
    @CSBase (ULift.{u} (Fin 4)) (uEqIneq.{u} (Fin 4)) (uEqIsExtIneq.{u} (Fin 4)) :=
  let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
  { carrier := CompSubset.collOfPred fun B ↦
      B = CompSubset.topSubset (ULift.{u} (Fin 4)) ∨
        B = CompSubset.botSubset (ULift.{u} (Fin 4)) ∨
        B = uFin4Sub 3 ∨ B = uFin4Sub 0 ∨ ∃ k : Fin 4, B = uFin4Sing k
    βX := fun _ ↦ ⟨CompSubset.topSubset (ULift.{u} (Fin 4)), Or.inl rfl⟩
    βX_congr := fun {_ _} _ ↦ rfl
    βEmpty := fun _ ↦ ⟨CompSubset.botSubset (ULift.{u} (Fin 4)), Or.inr (Or.inl rfl)⟩
    βInter := fun _ _ z ↦ ⟨uFin4Sing z.1.down, Or.inr (Or.inr (Or.inr (Or.inr ⟨z.1.down, rfl⟩)))⟩
    βInter_congr := fun _ _ {_ _} h ↦
      Subtype.ext (congrArg (fun x : ULift.{u} (Fin 4) ↦ uFin4Sing x.down) h)
    mem_pos_βX := fun x ↦ ExtSubset.mem_univ x
    mem_pos_βEmpty := fun v ↦ False.elim (ExtSubset.notMem_extEmpty v.1 v.2)
    βEmpty_le := fun _ ↦ le_rfl
    mem_pos_βInter := fun _ _ _ ↦ show _ = _ from rfl
    βInter_le := fun B₁ B₂ z ↦ ⟨fun _ hw ↦ (ULift.ext_iff.mpr hw) ▸ z.2, fun w hw ↦ hw.elim
      (fun h₁ (hw : w.down = z.1.down) ↦
        Ineq.irrefl z.1 (ULift.ext_iff.mpr hw ▸ B₁.1.disj z.1 z.2.1 w h₁))
      (fun h₂ (hw : w.down = z.1.down) ↦
        Ineq.irrefl z.1 (ULift.ext_iff.mpr hw ▸ B₂.1.disj z.1 z.2.2 w h₂))⟩ }

private lemma not_uFin4Base_pos_eq_12 {D : @CompSubset (ULift.{u} (Fin 4)) (uEqIneq.{u} (Fin 4))}
    (hD : let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
      D ∈ uFin4Base.{u}.carrier)
    (h0 : ULift.up (0 : Fin 4) ∉ (@CompSubset.pos _ (uEqIneq.{u} (Fin 4)) D))
    (h1 : ULift.up (1 : Fin 4) ∈ (@CompSubset.pos _ (uEqIneq.{u} (Fin 4)) D))
    (h2 : ULift.up (2 : Fin 4) ∈ (@CompSubset.pos _ (uEqIneq.{u} (Fin 4)) D))
    (h3 : ULift.up (3 : Fin 4) ∉ (@CompSubset.pos _ (uEqIneq.{u} (Fin 4)) D)) : False := by
  let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
  rcases hD with rfl | rfl | rfl | rfl | ⟨k, rfl⟩
  · exact h0 (ExtSubset.mem_univ _)
  · exact ExtSubset.notMem_extEmpty _ h1
  · exact h0 (by decide : (0 : Fin 4) ≠ 3)
  · exact h3 (by decide : (3 : Fin 4) ≠ 0)
  · exact absurd ((h1 : (1 : Fin 4) = k).trans (h2 : (2 : Fin 4) = k).symm) (by decide)

/-- Counterexample on `Fin 4`: a `CSBase` can satisfy `IsUniformTop ∧ IsUniformBot ∧ IsCovering`
while the diagonal map `x ↦ (x, x)` admits no `CSBUniformContFun ℬ (ℬ.prod ℬ)` lift. -/
theorem not_uniformCont_diag_fin4 :
    let _ : Ineq (Fin 4) := Ineq.ofEq (Fin 4); let _ : IsExtIneq (Fin 4) := isExtIneq_ofEq (Fin 4)
    ∃ ℬ : CSBase (Fin 4), ℬ.IsUniformTop ∧ ℬ.IsUniformBot ∧ ℬ.IsCovering ∧
      ¬ ∃ F : CSBUniformContFun ℬ (ℬ.prod ℬ), ∀ x : Fin 4, F x = (x, x) := by
  let _ := Ineq.ofEq (Fin 4); let _ := isExtIneq_ofEq (Fin 4)
  let mkSub (k : Fin 4) : CompSubset (Fin 4) :=
    ⟨⟨{i | i ≠ k}, fun h hi ↦ h ▸ hi⟩, ⟨{i | i = k}, fun h hi ↦ h ▸ hi⟩,
     fun _ hx _ hy h ↦ hx (h ▸ hy)⟩
  let Sk (k : Fin 4) : CompSubset (Fin 4) :=
    ⟨⟨{i | i = k}, fun h hi ↦ h ▸ hi⟩, ⟨{i | i ≠ k}, fun h hi ↦ h ▸ hi⟩,
     fun _ hx _ hy h ↦ hy (h ▸ hx)⟩
  let cF : CSBase (Fin 4) :=
    { carrier := CompSubset.collOfPred fun B ↦ B = CompSubset.topSubset (Fin 4) ∨
        B = CompSubset.botSubset (Fin 4) ∨ B = mkSub 3 ∨ B = mkSub 0 ∨ ∃ k : Fin 4, B = Sk k
      βX := fun _ ↦ ⟨CompSubset.topSubset (Fin 4), Or.inl rfl⟩
      βX_congr := fun {_ _} _ ↦ rfl
      βEmpty := fun _ ↦ ⟨CompSubset.botSubset (Fin 4), Or.inr (Or.inl rfl)⟩
      βInter := fun _ _ z ↦ ⟨Sk z.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨z.1, rfl⟩)))⟩
      βInter_congr := fun _ _ {_ _} h ↦ Subtype.ext (congrArg Sk h)
      mem_pos_βX := fun x ↦ ExtSubset.mem_univ x
      βEmpty_le := fun _ ↦ le_rfl
      mem_pos_βEmpty := fun v ↦ False.elim (ExtSubset.notMem_extEmpty v.1 v.2)
      mem_pos_βInter := fun _ _ _ ↦ rfl
      βInter_le := fun B₁ B₂ z ↦ ⟨fun w (hw : w = z.1) ↦ hw ▸ z.2, fun w hw ↦ hw.elim
        (fun h₁ (hw : w = z.1) ↦ Ineq.irrefl z.1 (B₁.1.disj z.1 z.2.1 z.1 (hw ▸ h₁)))
        (fun h₂ (hw : w = z.1) ↦ Ineq.irrefl z.1 (B₂.1.disj z.1 z.2.2 z.1 (hw ▸ h₂)))⟩ }
  refine ⟨cF, ⟨Or.inl rfl, fun _ ↦ rfl⟩, ⟨Or.inr (Or.inl rfl), fun _ ↦ rfl⟩, ?_, ?_⟩
  · refine cF.isCovering_of_forall_isOneTight fun B hB x hx ↦ ?_
    rcases hB with rfl | rfl | rfl | rfl | ⟨k, rfl⟩
    · exact False.elim (hx (ExtSubset.mem_univ x))
    · exact ExtSubset.mem_univ x
    · exact Classical.not_not.mp hx
    · exact Classical.not_not.mp hx
    · exact fun hxk ↦ hx hxk
  · rintro ⟨F, hF⟩
    let P : CompSubset (Fin 4 × Fin 4) := (mkSub 3).prod (mkSub 0)
    have hP_mem : P ∈ (cF.prod cF).carrier := CSBase.prod_mem_prodCarrier cF cF
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hP1 : F (1 : Fin 4) ∈ P.pos := by
      rw [hF 1, CompSubset.pos_prod, ExtSubset.mem_prod_iff]
      exact ⟨by change (1 : Fin 4) ≠ 3; decide, by change (1 : Fin 4) ≠ 0; decide⟩
    let PR : ↥((cF.prod cF).baseRange F.toSetoidFun) :=
      ⟨P, CSBase.mem_baseRange_iff.mpr ⟨hP_mem, 1, hP1⟩⟩
    have hmem_iff : ∀ x : Fin 4, x ∈ (F.mod PR).1.pos ↔ x ≠ 3 ∧ x ≠ 0 := fun x ↦ by
      rw [F.pos_mod_eq_preimage PR, ExtSubset.mem_preimage_iff, hF x, CompSubset.pos_prod,
        ExtSubset.mem_prod_iff]; rfl
    rcases (F.mod PR).2 with hD | hD | hD | hD | ⟨k, hD⟩
    · exact absurd ((hmem_iff 0).mp (hD ▸ ExtSubset.mem_univ 0)).2 (fun h ↦ h rfl)
    · exact ExtSubset.notMem_extEmpty 1 (hD ▸ (hmem_iff 1).mpr ⟨by decide, by decide⟩)
    · exact absurd ((hmem_iff 0).mp (hD ▸ show (0 : Fin 4) ≠ 3 by decide)).2 (fun h ↦ h rfl)
    · exact absurd ((hmem_iff 3).mp (hD ▸ show (3 : Fin 4) ≠ 0 by decide)).1 (fun h ↦ h rfl)
    · have h1 : (1 : Fin 4) ∈ (Sk k).pos := hD ▸ (hmem_iff 1).mpr ⟨by decide, by decide⟩
      have h2 : (2 : Fin 4) ∈ (Sk k).pos := hD ▸ (hmem_iff 2).mpr ⟨by decide, by decide⟩
      exact absurd ((show (1 : Fin 4) = k from h1).trans (show (2 : Fin 4) = k from h2).symm)
        (by decide)

private def uBoolSing (b : Bool) : @CompSubset (ULift.{u} Bool) (uEqIneq.{u} Bool) :=
  let _ := uEqIneq.{u} Bool
  ⟨⟨{x | x.down = b}, fun h hx ↦ h ▸ hx⟩, ⟨{x | x.down = !b}, fun h hx ↦ h ▸ hx⟩,
   fun x hx y hy hxy ↦ by rcases x with ⟨xb⟩; rcases y with ⟨yb⟩; cases b <;> simp_all⟩

private def uBoolBase :
    @CSBase (ULift.{u} Bool) (uEqIneq.{u} Bool) (uEqIsExtIneq.{u} Bool) :=
  let _ := uEqIneq.{u} Bool; let _ := uEqIsExtIneq.{u} Bool
  { carrier := CompSubset.collOfPred fun C ↦
      C = CompSubset.topSubset (ULift.{u} Bool) ∨ C = CompSubset.botSubset (ULift.{u} Bool) ∨
        C = uBoolSing true ∨ C = uBoolSing false
    βX := fun _ ↦ ⟨CompSubset.topSubset (ULift.{u} Bool), Or.inl rfl⟩
    βX_congr := fun {_ _} _ ↦ rfl
    βEmpty := fun _ ↦ ⟨CompSubset.botSubset (ULift.{u} Bool), Or.inr (Or.inl rfl)⟩
    βInter := fun _ _ z ↦ ⟨uBoolSing z.1.down, by cases z.1.down <;> simp⟩
    βInter_congr := fun _ _ {_ _} h ↦
      Subtype.ext (congrArg (fun x : ULift.{u} Bool ↦ uBoolSing x.down) h)
    mem_pos_βX := fun x ↦ ExtSubset.mem_univ x
    mem_pos_βEmpty := fun v ↦ False.elim (ExtSubset.notMem_extEmpty v.1 v.2)
    βEmpty_le := fun _ ↦ le_rfl
    mem_pos_βInter := fun _ _ _ ↦ show _ = _ from rfl
    βInter_le := fun C₁ C₂ z ↦ ⟨fun _ hw ↦ (ULift.ext_iff.mpr hw) ▸ z.2, fun w hw ↦ by
      rcases z with ⟨⟨zb⟩, h1, h2⟩; rcases w with ⟨wb⟩
      have hne : zb ≠ wb := fun heq ↦ hw.elim
        (fun h₁ ↦ Ineq.irrefl (ULift.up zb) (congrArg ULift.up heq.symm ▸
          C₁.1.disj (ULift.up zb) h1 (ULift.up wb) h₁))
        (fun h₂ ↦ Ineq.irrefl (ULift.up zb) (congrArg ULift.up heq.symm ▸
          C₂.1.disj (ULift.up zb) h2 (ULift.up wb) h₂))
      cases zb <;> cases wb <;> first | rfl | exact absurd rfl hne⟩ }

@[instance_reducible] private def pUnitIneq : Ineq PUnit.{u + 1} := Ineq.ofEq PUnit.{u + 1}
private lemma pUnitIsExtIneq : @IsExtIneq PUnit.{u + 1} pUnitIneq.{u} :=
  isExtIneq_ofEq PUnit.{u + 1}

private def pUnitUnifBase : @CSBase PUnit.{u + 1} pUnitIneq.{u} pUnitIsExtIneq.{u} :=
  let _ := pUnitIneq.{u}; let _ := pUnitIsExtIneq.{u}
  { carrier := CompSubset.collOfPred fun A ↦
      A = CompSubset.topSubset PUnit.{u + 1} ∨ A = CompSubset.botSubset PUnit.{u + 1}
    βX := fun _ ↦ ⟨CompSubset.topSubset PUnit.{u + 1}, Or.inl rfl⟩
    βX_congr := fun {_ _} _ ↦ rfl
    βEmpty := fun _ ↦ ⟨CompSubset.botSubset PUnit.{u + 1}, Or.inr rfl⟩
    βInter := fun _ _ _ ↦ ⟨CompSubset.topSubset PUnit.{u + 1}, Or.inl rfl⟩
    βInter_congr := fun _ _ {_ _} _ ↦ rfl
    mem_pos_βX := fun v ↦ ExtSubset.mem_univ v
    mem_pos_βEmpty := fun v ↦ False.elim (ExtSubset.notMem_extEmpty v.1 v.2)
    βEmpty_le := fun _ ↦ le_rfl
    mem_pos_βInter := fun _ _ z ↦ ExtSubset.mem_univ z.1
    βInter_le := fun A₁ A₂ z ↦ by
      rcases A₁.2 with h₁ | h₁
      · rcases A₂.2 with h₂ | h₂
        · rw [h₁, h₂]; exact compSubset_le_inter le_rfl le_rfl
        · exact False.elim (ExtSubset.notMem_extEmpty z.1 ((congrArg
            (fun S : @CompSubset PUnit.{u + 1} pUnitIneq.{u} ↦ z.1 ∈ S.pos) h₂).mp z.2.2))
      · exact False.elim (ExtSubset.notMem_extEmpty z.1 ((congrArg
          (fun S : @CompSubset PUnit.{u + 1} pUnitIneq.{u} ↦ z.1 ∈ S.pos) h₁).mp z.2.1)) }

private def pUnitConstUnif (X : CSBUnifTopCat.{u}) (x : X.toCSBSpace.carrier) :
    @CSBUniformContFun PUnit.{u + 1} X.toCSBSpace.carrier pUnitIneq.{u} pUnitIsExtIneq.{u}
      X.toCSBSpace.ineq X.toCSBSpace.isExtIneq pUnitUnifBase.{u} X.toCSBSpace.base :=
  let _ := pUnitIneq.{u}; let _ := pUnitIsExtIneq.{u}
  CSBUniformContFun.ofMod (SetoidFun.const PUnit.{u + 1} x)
    (SetoidFun.isStronglyExtensional_const x)
    (fun _ ↦ ⟨CompSubset.topSubset PUnit.{u + 1}, Or.inl rfl⟩) (fun _ v _ ↦ ExtSubset.mem_univ v)
    (fun B ↦ ⟨fun _ _ ↦ let ⟨_, hv⟩ := (CSBase.mem_baseRange_iff.mp B.2).2
        ExtSubset.mem_preimage_iff.mpr hv,
      fun _ hv ↦ let ⟨_, hv'⟩ := (CSBase.mem_baseRange_iff.mp B.2).2
        False.elim (Ineq.irrefl x (B.1.disj x hv' x (ExtSubset.mem_preimage_iff.mp hv)))⟩)

private lemma uEq_top_mem :
    let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
    CompSubset.topSubset (ULift.{u} (Fin 4)) ∈ uFin4Base.{u}.carrier := Or.inl rfl

private lemma uEq_sing_mem (k : Fin 4) :
    let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
    uFin4Sing.{u} k ∈ uFin4Base.{u}.carrier := Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))

private noncomputable def uFin4BoolΩ (k : Fin 4)
    (hkmem : let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
      uFin4Sub.{u} k ∈ uFin4Base.{u}.carrier)
    (C : @CompSubset (ULift.{u} Bool) (uEqIneq.{u} Bool)) :
    let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
    ↥uFin4Base.{u}.carrier :=
  let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4); let _ := uEqIneq.{u} Bool
  @ite _ (ULift.up true ∈ C.pos) (Classical.propDecidable _)
    (@ite _ (ULift.up false ∈ C.pos) (Classical.propDecidable _)
      ⟨CompSubset.topSubset (ULift.{u} (Fin 4)), uEq_top_mem.{u}⟩ ⟨uFin4Sub k, hkmem⟩)
    ⟨uFin4Sing k, uEq_sing_mem.{u} k⟩

private noncomputable def uFin4BoolMap (k : Fin 4) (hk : k = 0 ∨ k = 3) :
    @CSBUniformContFun (ULift.{u} (Fin 4)) (ULift.{u} Bool) (uEqIneq.{u} (Fin 4))
      (uEqIsExtIneq.{u} (Fin 4)) (uEqIneq.{u} Bool) (uEqIsExtIneq.{u} Bool)
      uFin4Base.{u} uBoolBase.{u} := by
  let _ := uEqIneq.{u} (Fin 4); let _ := uEqIsExtIneq.{u} (Fin 4)
  let _ := uEqIneq.{u} Bool; let _ := uEqIsExtIneq.{u} Bool
  let f : SetoidFun (ULift.{u} (Fin 4)) (ULift.{u} Bool) :=
    ⟨fun x ↦ ⟨decide (x.down ≠ k)⟩, fun h ↦ by cases h; rfl⟩
  let hf : f.IsStronglyExtensional := fun x y h hxy ↦ by cases x; cases y; cases hxy; exact h rfl
  have hkmem : uFin4Sub.{u} k ∈ uFin4Base.{u}.carrier := hk.elim
    (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl (h ▸ rfl)))))
    (fun h ↦ Or.inr (Or.inr (Or.inl (h ▸ rfl))))
  have htop : uFin4BoolΩ.{u} k hkmem (CompSubset.topSubset (ULift.{u} Bool)) =
      ⟨CompSubset.topSubset (ULift.{u} (Fin 4)), uEq_top_mem.{u}⟩ := by
    dsimp only [uFin4BoolΩ]; split_ifs with hT hF
    · rfl
    · exact False.elim (hF (ExtSubset.mem_univ _))
    · exact False.elim (hT (ExtSubset.mem_univ _))
  have htrue : uFin4BoolΩ.{u} k hkmem (uBoolSing true) = ⟨uFin4Sub k, hkmem⟩ := by
    dsimp only [uFin4BoolΩ]; split_ifs with hT hF
    · exact False.elim (Bool.noConfusion (hF : false = true))
    · rfl
    · exact False.elim (hT rfl)
  have hfalse : uFin4BoolΩ.{u} k hkmem (uBoolSing false) =
      ⟨uFin4Sing k, uEq_sing_mem.{u} k⟩ := by
    dsimp only [uFin4BoolΩ]; split_ifs with hT hF <;>
      first | rfl | exact False.elim (Bool.noConfusion (hT : true = false))
  refine CSBUniformContFun.ofMod f hf (fun C ↦ uFin4BoolΩ.{u} k hkmem C.1) ?_ ?_
  · intro C x hx
    rcases (CSBase.mem_baseRange_iff.mp C.2).1 with hC | hC | hC | hC
    · rw [hC, htop]; exact ExtSubset.mem_univ x
    · exact False.elim (ExtSubset.notMem_extEmpty _ (hC ▸ hx))
    · rw [hC, htrue]; rw [hC] at hx
      exact show x.down ≠ k from of_decide_eq_true (show decide (x.down ≠ k) = true from hx)
    · rw [hC, hfalse]; rw [hC] at hx
      exact show x.down = k from
        Classical.not_not.mp (of_decide_eq_false (show decide (x.down ≠ k) = false from hx))
  · intro C
    rcases (CSBase.mem_baseRange_iff.mp C.2).1 with hC | hC | hC | hC
    · rw [hC, htop, CompSubset.preimage_topSubset]
    · rcases (CSBase.mem_baseRange_iff.mp C.2).2 with ⟨_, hx₀⟩
      exact False.elim (ExtSubset.notMem_extEmpty _ (hC ▸ hx₀))
    · rw [hC, htrue]
      exact ⟨fun i (hi : i.down ≠ k) ↦ ExtSubset.mem_preimage_iff.mpr (decide_eq_true hi),
        fun i hi ↦ show i.down = k from Classical.not_not.mp (of_decide_eq_false
          (show decide (i.down ≠ k) = false from ExtSubset.mem_preimage_iff.mp hi))⟩
    · rw [hC, hfalse]
      exact ⟨fun i (hi : i.down = k) ↦
          ExtSubset.mem_preimage_iff.mpr (decide_eq_false (not_not.mpr hi)),
        fun i hi ↦ show i.down ≠ k from of_decide_eq_true
          (show decide (i.down ≠ k) = true from ExtSubset.mem_preimage_iff.mp hi)⟩

/-- Counterexample showing `CSBUnifTopCat.{u}` does not have binary products in any universe `u`:
`ULift.{u} Bool` with base `uBoolBase` has no categorical product with itself in
`CSBUnifTopCat.{u}`. -/
theorem not_hasBinaryProducts_csbUnifTopCat : ¬ HasBinaryProducts CSBUnifTopCat.{u} := by
  intro _
  let _ := uEqIneq.{u} Bool; let _ := uEqIsExtIneq.{u} Bool
  let B : CSBUnifTopCat.{u} := @CSBUnifTopCat.of (ULift.{u} Bool) (uEqIneq.{u} Bool)
    (uEqIsExtIneq.{u} Bool) uBoolBase.{u} ⟨Or.inl rfl, fun _ ↦ rfl⟩
  let F4 : CSBUnifTopCat.{u} := @CSBUnifTopCat.of (ULift.{u} (Fin 4)) (uEqIneq.{u} (Fin 4))
    (uEqIsExtIneq.{u} (Fin 4)) uFin4Base.{u} ⟨Or.inl rfl, fun _ ↦ rfl⟩
  let P1 : CSBUnifTopCat.{u} := @CSBUnifTopCat.of PUnit.{u + 1} pUnitIneq.{u} pUnitIsExtIneq.{u}
    pUnitUnifBase.{u} ⟨Or.inl rfl, fun _ ↦ rfl⟩
  let P : CSBUnifTopCat.{u} := B ⨯ B
  let π₁ : P ⟶ B := Limits.prod.fst; let π₂ : P ⟶ B := Limits.prod.snd
  rcases Quotient.exists_rep π₁ with ⟨proj₁, hproj₁⟩
  rcases Quotient.exists_rep π₂ with ⟨proj₂, hproj₂⟩
  let f : CSBUniformContFun F4.toCSBSpace.base B.toCSBSpace.base := uFin4BoolMap.{u} 3 (Or.inr rfl)
  let g : CSBUniformContFun F4.toCSBSpace.base B.toCSBSpace.base := uFin4BoolMap.{u} 0 (Or.inl rfl)
  rcases Quotient.exists_rep
    (Limits.prod.lift (CSBUnifTopCat.homMk f) (CSBUnifTopCat.homMk g)) with ⟨H, hH⟩
  have hπ₁H : ∀ i, proj₁ (H i) = f i := (CSBUnifTopCat.homMk_eq_iff (proj₁.comp H) f).mp
    (by change CSBUnifTopCat.homMk H ≫ CSBUnifTopCat.homMk proj₁ = _
        rw [show CSBUnifTopCat.homMk H = _ from hH,
          show CSBUnifTopCat.homMk proj₁ = π₁ from hproj₁]; exact Limits.prod.lift_fst _ _)
  have hπ₂H : ∀ i, proj₂ (H i) = g i := (CSBUnifTopCat.homMk_eq_iff (proj₂.comp H) g).mp
    (by change CSBUnifTopCat.homMk H ≫ CSBUnifTopCat.homMk proj₂ = _
        rw [show CSBUnifTopCat.homMk H = _ from hH,
          show CSBUnifTopCat.homMk proj₂ = π₂ from hproj₂]; exact Limits.prod.lift_snd _ _)
  let i₀ : ULift.{u} (Fin 4) := ⟨0⟩; let i₁ : ULift.{u} (Fin 4) := ⟨1⟩
  let i₂ : ULift.{u} (Fin 4) := ⟨2⟩; let i₃ : ULift.{u} (Fin 4) := ⟨3⟩
  have hH12 : P.toCSBSpace.ineq.r (H i₁) (H i₂) := by
    let c₁ : P1 ⟶ P := CSBUnifTopCat.homMk (pUnitConstUnif.{u} P (H i₁))
    let c₂ : P1 ⟶ P := CSBUnifTopCat.homMk (pUnitConstUnif.{u} P (H i₂))
    have hc₁ : c₁ ≫ π₁ = c₂ ≫ π₁ := by
      rw [← (show CSBUnifTopCat.homMk proj₁ = π₁ from hproj₁)]
      exact (CSBUnifTopCat.homMk_eq_iff _ _).mpr fun _ ↦ (hπ₁H i₁).trans (hπ₁H i₂).symm
    have hc₂ : c₁ ≫ π₂ = c₂ ≫ π₂ := by
      rw [← (show CSBUnifTopCat.homMk proj₂ = π₂ from hproj₂)]
      exact (CSBUnifTopCat.homMk_eq_iff _ _).mpr fun _ ↦ (hπ₂H i₁).trans (hπ₂H i₂).symm
    exact (CSBUnifTopCat.homMk_eq_iff _ _).mp (Limits.prod.hom_ext hc₁ hc₂) PUnit.unit
  let T : @CompSubset (ULift.{u} Bool) (uEqIneq.{u} Bool) := uBoolSing true
  have hT₁ : (proj₁ (H i₁)).down = true := by rw [congrArg ULift.down (hπ₁H i₁)]; decide
  have hT₂ : (proj₂ (H i₁)).down = true := by rw [congrArg ULift.down (hπ₂H i₁)]; decide
  let TR₁ : ↥(B.toCSBSpace.base.baseRange proj₁.toSetoidFun) :=
    ⟨T, CSBase.mem_baseRange_iff.mpr ⟨Or.inr (Or.inr (Or.inl rfl)), H i₁, hT₁⟩⟩
  let TR₂ : ↥(B.toCSBSpace.base.baseRange proj₂.toSetoidFun) :=
    ⟨T, CSBase.mem_baseRange_iff.mpr ⟨Or.inr (Or.inr (Or.inl rfl)), H i₁, hT₂⟩⟩
  let U₁ := proj₁.mod TR₁; let U₂ := proj₂.mod TR₂
  have hU₁ : H i₁ ∈ U₁.1.pos := proj₁.mem_pos_mod TR₁ (by exact hT₁)
  have hU₂ : H i₁ ∈ U₂.1.pos := proj₂.mem_pos_mod TR₂ (by exact hT₂)
  let R := P.toCSBSpace.base.βInter U₁ U₂ ⟨H i₁, hU₁, hU₂⟩
  have hR₁ : H i₁ ∈ R.1.pos := P.toCSBSpace.base.mem_pos_βInter U₁ U₂ ⟨H i₁, hU₁, hU₂⟩
  have hR₂ : H i₂ ∈ R.1.pos := R.1.pos.isExt hH12 hR₁
  have hR0 : H i₀ ∉ R.1.pos := fun h0 ↦ by
    have h0T : (proj₂ (H i₀)).down = true :=
      (@ExtSubset.mem_preimage_iff P.toCSBSpace.carrier B.toCSBSpace.carrier
        P.toCSBSpace.ineq.toSetoid B.toCSBSpace.ineq.toSetoid proj₂.toSetoidFun T.pos (H i₀)).mp <|
          (proj₂.mod_le_preimage TR₂).1 ((P.toCSBSpace.base.βInter_le U₁ U₂ _).1 h0).2
    rw [congrArg ULift.down (hπ₂H i₀)] at h0T; cases h0T
  have hR3 : H i₃ ∉ R.1.pos := fun h3 ↦ by
    have h3T : (proj₁ (H i₃)).down = true :=
      (@ExtSubset.mem_preimage_iff P.toCSBSpace.carrier B.toCSBSpace.carrier
        P.toCSBSpace.ineq.toSetoid B.toCSBSpace.ineq.toSetoid proj₁.toSetoidFun T.pos (H i₃)).mp <|
          (proj₁.mod_le_preimage TR₁).1 ((P.toCSBSpace.base.βInter_le U₁ U₂ _).1 h3).1
    rw [congrArg ULift.down (hπ₁H i₃)] at h3T; cases h3T
  let RR : ↥(P.toCSBSpace.base.baseRange H.toSetoidFun) :=
    ⟨R.1, CSBase.mem_baseRange_iff.mpr ⟨R.2, i₁, hR₁⟩⟩
  have hmem_iff : ∀ x : ULift.{u} (Fin 4), x ∈ (H.mod RR).1.pos ↔ H x ∈ R.1.pos := fun x ↦ by
    let _ := uEqIneq.{u} (Fin 4)
    rw [H.pos_mod_eq_preimage RR]; exact @ExtSubset.mem_preimage_iff _ _ _ _ H.toSetoidFun R.1.pos x
  exact not_uFin4Base_pos_eq_12 (H.mod RR).2 (fun h0 ↦ hR0 ((hmem_iff i₀).mp h0))
    ((hmem_iff i₁).mpr hR₁) ((hmem_iff i₂).mpr hR₂) (fun h3 ↦ hR3 ((hmem_iff i₃).mp h3))

end Counterexamples
end Papers.arxiv_2312_17095
