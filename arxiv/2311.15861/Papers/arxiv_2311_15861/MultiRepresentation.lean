module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.Continuity
public import PaperLib.Computability.Weihrauch.Multifunction

/-!
# Multi-Representations, Realizers, Translations, Final Topology, and Admissibility

This module formalizes multi-representations of sets, Type-2 computable and continuous realizers,
computable and continuous translations, induced final topologies, sequential continuity of
multi-functions, and Schröder sequential admissibility from Section 2.1 of Emmanuel Rauzy,
*Multi-representation associated to the numbering of a subbasis and formal inclusion relations*
(`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29, 2025), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.MultiRepresentation`: surjective partial multi-functions from Baire
  space `ℕ → ℕ` onto `X`, with `dom`, `preimage`, `IsName`, `IsComputablePoint`,
  `ofRepresentation`, `restrict`, `finalTopology`, and `IsAdmissible`.
- `Papers.arxiv_2311_15861.IsMultiRealizer`, `IsMultiComputable`, `IsMultiContinuous`:
  Type-2 realizability, computability, and continuity for partial maps between multi-represented
  sets, with single-valued `Weihrauch.Representation` bridges.
- `Papers.arxiv_2311_15861.ComputablyTranslates`, `ComputablyEquiv`, `ContinuouslyTranslates`,
  `ContinuouslyEquiv`: computable and continuous translations and equivalences, including fiber
  inclusion and `ContinuousOn` characterizations.
- `Papers.arxiv_2311_15861.IsSeqContinuous`, `IsSeqContinuous.isSingleValued`: sequential
  continuity of partial multi-functions and single-valuedness into `T₀` topological spaces.

## Source correspondence

- `NoteRPZ.tex` Section 2.1 (`sec:Preliminaries`, L473–601), including `lem: T0 and multifunction`
  (L597–601) and `restrict` from Section 4 (`sec: Set and Subset`, L930–938).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability

/-- A multi-representation of `X` is a partial multi-function from Baire space `ℕ → ℕ` to `X`
whose images cover all of `X`. -/
structure MultiRepresentation (X : Type*) extends Multifunction (ℕ → ℕ) X where
  /-- Every element of `X` has at least one name in `ℕ → ℕ`. -/
  surjective : ∀ x : X, ∃ f : ℕ → ℕ, x ∈ toMultifunction f

namespace MultiRepresentation

variable {X : Type*}

/-- Coercion of a multi-representation to its underlying set-valued map `(ℕ → ℕ) → Set X`. -/
instance instCoeFun : CoeFun (MultiRepresentation X) (fun _ ↦ (ℕ → ℕ) → Set X) :=
  ⟨fun ρ ↦ ρ.toMultifunction⟩

@[simp]
theorem coe_mk (F : Multifunction (ℕ → ℕ) X) (h : ∀ x, ∃ f, x ∈ F f) (f : ℕ → ℕ) :
    (MultiRepresentation.mk F h) f = F f := by rfl

/-- Two multi-representations are equal iff they assign the same elements to every stream. -/
@[ext]
theorem ext {ρ₁ ρ₂ : MultiRepresentation X} (h : ∀ f x, x ∈ ρ₁ f ↔ x ∈ ρ₂ f) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr; exact Multifunction.ext h

/-- Every point of `X` belongs to `ρ f` for at least one stream `f : ℕ → ℕ`. -/
theorem exists_mem (ρ : MultiRepresentation X) (x : X) : ∃ f : ℕ → ℕ, x ∈ ρ f :=
  ρ.surjective x

/-- Domain `{f : ℕ → ℕ | (ρ f).Nonempty}` of a multi-representation `ρ`. -/
def dom (ρ : MultiRepresentation X) : Set (ℕ → ℕ) := ρ.toMultifunction.dom

theorem dom_def (ρ : MultiRepresentation X) : ρ.dom = ρ.toMultifunction.dom := by rfl

@[simp, grind =]
theorem mem_dom_iff (ρ : MultiRepresentation X) {f : ℕ → ℕ} : f ∈ ρ.dom ↔ (ρ f).Nonempty :=
  Iff.rfl

/-- Relational preimage `{f : ℕ → ℕ | (ρ f ∩ A).Nonempty}` of a subset `A ⊆ X` under `ρ`. -/
def preimage (ρ : MultiRepresentation X) (A : Set X) : Set (ℕ → ℕ) :=
  {f : ℕ → ℕ | (ρ f ∩ A).Nonempty}

theorem preimage_def (ρ : MultiRepresentation X) (A : Set X) :
    ρ.preimage A = {f : ℕ → ℕ | (ρ f ∩ A).Nonempty} := by rfl

@[simp, grind =]
theorem mem_preimage_iff (ρ : MultiRepresentation X) {A : Set X} {f : ℕ → ℕ} :
    f ∈ ρ.preimage A ↔ (ρ f ∩ A).Nonempty := Iff.rfl

/-- Predicate stating that stream `f` is a `ρ`-name of `x`. -/
def IsName (ρ : MultiRepresentation X) (f : ℕ → ℕ) (x : X) : Prop := x ∈ ρ f

theorem isName_def (ρ : MultiRepresentation X) (f : ℕ → ℕ) (x : X) :
    ρ.IsName f x = (x ∈ ρ f) := by rfl

@[simp, grind =]
theorem isName_iff (ρ : MultiRepresentation X) {f : ℕ → ℕ} {x : X} :
    ρ.IsName f x ↔ x ∈ ρ f := Iff.rfl

/-- Point `x` is `ρ`-computable if it admits a computable stream name `f` with `x ∈ ρ f`. -/
def IsComputablePoint (ρ : MultiRepresentation X) (x : X) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ x ∈ ρ f

theorem isComputablePoint_def (ρ : MultiRepresentation X) (x : X) :
    ρ.IsComputablePoint x = ∃ f : ℕ → ℕ, Computable f ∧ x ∈ ρ f := by rfl

@[grind =]
theorem isComputablePoint_iff (ρ : MultiRepresentation X) {x : X} :
    ρ.IsComputablePoint x ↔ ∃ f : ℕ → ℕ, Computable f ∧ x ∈ ρ f := Iff.rfl

/-- Single-valued `Weihrauch.Representation` viewed as a `MultiRepresentation`. -/
def ofRepresentation (δ : Representation X) : MultiRepresentation X where
  toMultifunction := Multifunction.ofPFun δ.toPFun
  surjective := δ.surjective

theorem ofRepresentation_def (δ : Representation X) :
    ofRepresentation δ = ⟨Multifunction.ofPFun δ.toPFun, δ.surjective⟩ := by rfl

@[simp, grind =]
theorem mem_ofRepresentation_iff (δ : Representation X) {f : ℕ → ℕ} {x : X} :
    x ∈ ofRepresentation δ f ↔ x ∈ δ f := Iff.rfl

@[simp, grind =]
theorem dom_ofRepresentation (δ : Representation X) : (ofRepresentation δ).dom = δ.dom :=
  Multifunction.ofPFun_dom δ.toPFun

@[simp, grind =]
theorem isComputablePoint_ofRepresentation_iff (δ : Representation X) {x : X} :
    (ofRepresentation δ).IsComputablePoint x ↔ δ.IsComputablePoint x := by
  rw [isComputablePoint_iff, Representation.isComputablePoint_iff]
  simp only [mem_ofRepresentation_iff]

/-- Restriction `ρ|_A` of a multi-representation `ρ` of `X` to a subset `A : Set X`. -/
def restrict (ρ : MultiRepresentation X) (A : Set X) : MultiRepresentation A where
  toMultifunction := ⟨fun f ↦ {a : A | a.1 ∈ ρ f}⟩
  surjective a := ρ.surjective a.1

theorem restrict_def (ρ : MultiRepresentation X) (A : Set X) :
    ρ.restrict A = ⟨⟨fun f ↦ {a : A | a.1 ∈ ρ f}⟩, fun a ↦ ρ.surjective a.1⟩ := by rfl

@[simp, grind =]
theorem mem_restrict_iff (ρ : MultiRepresentation X) (A : Set X) {f : ℕ → ℕ} {a : A} :
    a ∈ ρ.restrict A f ↔ a.1 ∈ ρ f := Iff.rfl

@[simp, grind =]
theorem dom_restrict (ρ : MultiRepresentation X) (A : Set X) :
    (ρ.restrict A).dom = ρ.preimage A := by
  ext f
  simp only [mem_dom_iff, mem_preimage_iff, Set.Nonempty, mem_restrict_iff, Subtype.exists,
    Set.mem_inter_iff]
  exact ⟨fun ⟨x, hxA, hxf⟩ ↦ ⟨x, hxf, hxA⟩, fun ⟨x, hxf, hxA⟩ ↦ ⟨x, hxA, hxf⟩⟩

end MultiRepresentation

/-- Partial Baire-space map `F` is a `(ρ₁, ρ₂)`-realizer of partial function `H : X →. Y` if for
every `x ∈ ρ₁ f` and `y ∈ H x`, `F f` terminates with a `ρ₂`-name of `y`. -/
def IsMultiRealizer {X Y : Type*} (ρ₁ : MultiRepresentation X) (ρ₂ : MultiRepresentation Y)
    (H : X →. Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∀ ⦃f : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ ρ₁ f → y ∈ H x → ∃ g ∈ F f, y ∈ ρ₂ g

theorem isMultiRealizer_def {X Y : Type*} (ρ₁ : MultiRepresentation X)
    (ρ₂ : MultiRepresentation Y) (H : X →. Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) :
    IsMultiRealizer ρ₁ ρ₂ H F =
      ∀ ⦃f : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ ρ₁ f → y ∈ H x → ∃ g ∈ F f, y ∈ ρ₂ g := by rfl

@[grind =]
theorem isMultiRealizer_iff {X Y : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {H : X →. Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsMultiRealizer ρ₁ ρ₂ H F ↔
      ∀ ⦃f : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ ρ₁ f → y ∈ H x → ∃ g ∈ F f, y ∈ ρ₂ g := Iff.rfl

/-- Every `(ρ₁, ρ₂)`-realizer `F` of `H` is defined on all streams `f` with
`(ρ₁ f ∩ H.Dom).Nonempty`. -/
theorem IsMultiRealizer.dom_of_nonempty {X Y : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {H : X →. Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsMultiRealizer ρ₁ ρ₂ H F) {f : ℕ → ℕ} (hf : (ρ₁ f ∩ H.Dom).Nonempty) :
    (F f).Dom := by
  obtain ⟨x, hxf, hxH⟩ := hf
  obtain ⟨g, hg, _⟩ := hF hxf (Part.get_mem hxH)
  exact Part.dom_iff_mem.mpr ⟨g, hg⟩

/-- `PFun.id (ℕ → ℕ)` realizes `PFun.id X` with respect to any multi-representation `ρ`. -/
theorem IsMultiRealizer.id {X : Type*} (ρ : MultiRepresentation X) :
    IsMultiRealizer ρ ρ (PFun.id X) (PFun.id (ℕ → ℕ)) := by
  intro f x y hxf hy
  rw [PFun.id_apply, Part.mem_some_iff] at hy
  exact hy ▸ ⟨f, Part.mem_some f, hxf⟩

/-- Multi-realizers compose under `PFun.comp` and Kleisli bind on Baire space. -/
theorem IsMultiRealizer.comp {X Y Z : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {ρ₃ : MultiRepresentation Z} {G : Y →. Z} {H : X →. Y}
    {FG FH : (ℕ → ℕ) →. (ℕ → ℕ)} (hG : IsMultiRealizer ρ₂ ρ₃ G FG)
    (hH : IsMultiRealizer ρ₁ ρ₂ H FH) :
    IsMultiRealizer ρ₁ ρ₃ (G.comp H) (fun f ↦ (FH f).bind FG) := by
  intro f x z hxf hxz
  obtain ⟨y, hyx, hzy⟩ := Part.mem_bind_iff.mp hxz
  obtain ⟨g, hgf, hyg⟩ := hH hxf hyx
  obtain ⟨h, hhg, hzh⟩ := hG hyg hzy
  exact ⟨h, Part.mem_bind_iff.mpr ⟨g, hgf, hhg⟩, hzh⟩

/-- On single-valued representations, `IsMultiRealizer` agrees with `Computability.IsRealizer`. -/
@[simp, grind =]
theorem isMultiRealizer_ofRepresentation_iff {X Y : Type*} {δ₁ : Representation X}
    {δ₂ : Representation Y} {H : X →. Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsMultiRealizer (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) H F ↔ IsRealizer δ₁ δ₂ H F := by
  rw [isMultiRealizer_iff, isRealizer_iff]
  simp only [MultiRepresentation.mem_ofRepresentation_iff]

/-- Characterization of `(ρ₁, ρ₂)`-realizers of `PFun.id X` via fiber inclusion `ρ₁ f ⊆ ρ₂ g`. -/
theorem isMultiRealizer_id_iff_subset {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsMultiRealizer ρ₁ ρ₂ (PFun.id X) F ↔
      ∀ f ∈ ρ₁.dom, ∃ g ∈ F f, ρ₁ f ⊆ ρ₂ g := by
  refine ⟨fun hF f ⟨x₀, hx₀⟩ ↦ ?_, fun hsub f x y hxf hy ↦ ?_⟩
  · obtain ⟨g, hgf, _⟩ := hF hx₀ (Part.mem_some x₀)
    refine ⟨g, hgf, fun z hz ↦ ?_⟩
    obtain ⟨g', hg'f, hzg'⟩ := hF hz (Part.mem_some z)
    exact Part.mem_unique hg'f hgf ▸ hzg'
  · rw [PFun.id_apply, Part.mem_some_iff] at hy
    obtain ⟨g, hgf, hsub_f⟩ := hsub f ⟨x, hxf⟩
    exact hy ▸ ⟨g, hgf, hsub_f hxf⟩

/-- Partial map `H : X →. Y` is `(ρ₁, ρ₂)`-computable if it admits a Type-2 computable realizer. -/
def IsMultiComputable {X Y : Type*} (ρ₁ : MultiRepresentation X) (ρ₂ : MultiRepresentation Y)
    (H : X →. Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsMultiRealizer ρ₁ ρ₂ H F

theorem isMultiComputable_def {X Y : Type*} (ρ₁ : MultiRepresentation X)
    (ρ₂ : MultiRepresentation Y) (H : X →. Y) :
    IsMultiComputable ρ₁ ρ₂ H =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsMultiRealizer ρ₁ ρ₂ H F := by rfl

@[grind =]
theorem isMultiComputable_iff {X Y : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {H : X →. Y} :
    IsMultiComputable ρ₁ ρ₂ H ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsMultiRealizer ρ₁ ρ₂ H F := Iff.rfl

/-- The identity partial map `PFun.id X` is `(ρ, ρ)`-computable. -/
theorem IsMultiComputable.id {X : Type*} (ρ : MultiRepresentation X) :
    IsMultiComputable ρ ρ (PFun.id X) :=
  ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, IsMultiRealizer.id ρ⟩

/-- Composition of multi-computable partial maps is multi-computable. -/
theorem IsMultiComputable.comp {X Y Z : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {ρ₃ : MultiRepresentation Z} {G : Y →. Z} {H : X →. Y}
    (hG : IsMultiComputable ρ₂ ρ₃ G) (hH : IsMultiComputable ρ₁ ρ₂ H) :
    IsMultiComputable ρ₁ ρ₃ (G.comp H) := by
  obtain ⟨FG, hFG_comp, hFG_real⟩ := hG
  obtain ⟨FH, hFH_comp, hFH_real⟩ := hH
  exact ⟨fun f ↦ (FH f).bind FG, hFG_comp.comp hFH_comp, hFG_real.comp hFH_real⟩

/-- Multi-computable partial maps send computable points to computable points. -/
theorem IsMultiComputable.isComputablePoint_of_mem {X Y : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {H : X →. Y} (hH : IsMultiComputable ρ₁ ρ₂ H)
    {x : X} {y : Y} (hx : ρ₁.IsComputablePoint x) (hy : y ∈ H x) :
    ρ₂.IsComputablePoint y := by
  obtain ⟨F, hF_comp, hF_real⟩ := hH
  obtain ⟨f, hf_comp, hxf⟩ := hx
  obtain ⟨g, hgf, hyg⟩ := hF_real hxf hy
  exact ⟨g, hF_comp.computable_of_mem hf_comp hgf, hyg⟩

/-- On single-valued representations, `IsMultiComputable` coincides with `IsComputableMap`. -/
@[simp, grind =]
theorem isMultiComputable_ofRepresentation_iff {X Y : Type*} {δ₁ : Representation X}
    {δ₂ : Representation Y} {H : X →. Y} :
    IsMultiComputable (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) H ↔ IsComputableMap δ₁ δ₂ H := by
  rw [isMultiComputable_iff, isComputableMap_iff]
  simp only [isMultiRealizer_ofRepresentation_iff]

/-- Partial map `H : X →. Y` is `(ρ₁, ρ₂)`-continuous if it admits a Type-2 continuous realizer. -/
def IsMultiContinuous {X Y : Type*} (ρ₁ : MultiRepresentation X) (ρ₂ : MultiRepresentation Y)
    (H : X →. Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ IsMultiRealizer ρ₁ ρ₂ H F

theorem isMultiContinuous_def {X Y : Type*} (ρ₁ : MultiRepresentation X)
    (ρ₂ : MultiRepresentation Y) (H : X →. Y) :
    IsMultiContinuous ρ₁ ρ₂ H =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ IsMultiRealizer ρ₁ ρ₂ H F := by rfl

@[grind =]
theorem isMultiContinuous_iff {X Y : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {H : X →. Y} :
    IsMultiContinuous ρ₁ ρ₂ H ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ IsMultiRealizer ρ₁ ρ₂ H F := Iff.rfl

/-- The identity partial map `PFun.id X` is `(ρ, ρ)`-continuous. -/
theorem IsMultiContinuous.id {X : Type*} (ρ : MultiRepresentation X) :
    IsMultiContinuous ρ ρ (PFun.id X) :=
  ⟨PFun.id (ℕ → ℕ), IsType2Continuous.id, IsMultiRealizer.id ρ⟩

/-- Composition of multi-continuous partial maps is multi-continuous. -/
theorem IsMultiContinuous.comp {X Y Z : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {ρ₃ : MultiRepresentation Z} {G : Y →. Z} {H : X →. Y}
    (hG : IsMultiContinuous ρ₂ ρ₃ G) (hH : IsMultiContinuous ρ₁ ρ₂ H) :
    IsMultiContinuous ρ₁ ρ₃ (G.comp H) := by
  obtain ⟨FG, hFG_cont, hFG_real⟩ := hG
  obtain ⟨FH, hFH_cont, hFH_real⟩ := hH
  exact ⟨fun f ↦ (FH f).bind FG, hFG_cont.comp hFH_cont, hFG_real.comp hFH_real⟩

/-- Every multi-computable partial map is multi-continuous. -/
theorem IsMultiComputable.isMultiContinuous {X Y : Type*} {ρ₁ : MultiRepresentation X}
    {ρ₂ : MultiRepresentation Y} {H : X →. Y} (hH : IsMultiComputable ρ₁ ρ₂ H) :
    IsMultiContinuous ρ₁ ρ₂ H := by
  obtain ⟨F, hF_comp, hF_real⟩ := hH
  exact ⟨F, hF_comp.isType2Continuous, hF_real⟩

/-- On single-valued representations, `IsMultiContinuous` coincides with `IsContinuousMap`. -/
@[simp, grind =]
theorem isMultiContinuous_ofRepresentation_iff {X Y : Type*} {δ₁ : Representation X}
    {δ₂ : Representation Y} {H : X →. Y} :
    IsMultiContinuous (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) H ↔ IsContinuousMap δ₁ δ₂ H := by
  rw [isMultiContinuous_iff, isContinuousMap_iff]
  simp only [isMultiRealizer_ofRepresentation_iff]

/-- Computable translation `ρ₁ ≤ ρ₂` between multi-representations of `X`. -/
def ComputablyTranslates {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) : Prop :=
  IsMultiComputable ρ₁ ρ₂ (PFun.id X)

theorem computablyTranslates_def {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) :
    ComputablyTranslates ρ₁ ρ₂ = IsMultiComputable ρ₁ ρ₂ (PFun.id X) := by rfl

@[grind =]
theorem computablyTranslates_iff {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ComputablyTranslates ρ₁ ρ₂ ↔ IsMultiComputable ρ₁ ρ₂ (PFun.id X) := Iff.rfl

/-- `ρ₁` computably translates to `ρ₂` iff there is a Type-2 computable `F` with `ρ₁ f ⊆ ρ₂ g`
for some `g ∈ F f` on every `f ∈ ρ₁.dom`. -/
theorem computablyTranslates_iff_subset {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ComputablyTranslates ρ₁ ρ₂ ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ ∀ f ∈ ρ₁.dom, ∃ g ∈ F f, ρ₁ f ⊆ ρ₂ g := by
  simp only [computablyTranslates_def, isMultiComputable_iff, isMultiRealizer_id_iff_subset]

/-- Pointwise fiber inclusion `∀ f ∈ ρ₁.dom, ρ₁ f ⊆ ρ₂ f` implies `PFun.id (ℕ → ℕ)` realizes
`PFun.id X` and witnesses `ComputablyTranslates ρ₁ ρ₂`. -/
theorem computablyTranslates_of_subset {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (hsub : ∀ f ∈ ρ₁.dom, ρ₁ f ⊆ ρ₂ f) : ComputablyTranslates ρ₁ ρ₂ :=
  computablyTranslates_iff_subset.mpr
    ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, fun f hf ↦ ⟨f, Part.mem_some f, hsub f hf⟩⟩

/-- Reflexivity of computable translation between multi-representations. -/
@[refl]
theorem ComputablyTranslates.refl {X : Type*} (ρ : MultiRepresentation X) :
    ComputablyTranslates ρ ρ := IsMultiComputable.id ρ

/-- Transitivity of computable translation between multi-representations. -/
theorem ComputablyTranslates.trans {X : Type*} {ρ₁ ρ₂ ρ₃ : MultiRepresentation X}
    (h₁₂ : ComputablyTranslates ρ₁ ρ₂) (h₂₃ : ComputablyTranslates ρ₂ ρ₃) :
    ComputablyTranslates ρ₁ ρ₃ := by
  have h := h₂₃.comp h₁₂
  rwa [PFun.id_comp] at h

/-- Computable translation preserves computable points. -/
theorem ComputablyTranslates.isComputablePoint {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyTranslates ρ₁ ρ₂) {x : X} (hx : ρ₁.IsComputablePoint x) :
    ρ₂.IsComputablePoint x :=
  h.isComputablePoint_of_mem hx (Part.mem_some x)

/-- On single-valued representations, `ComputablyTranslates` coincides with computable identity. -/
@[simp, grind =]
theorem computablyTranslates_ofRepresentation_iff {X : Type*} {δ₁ δ₂ : Representation X} :
    ComputablyTranslates (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) ↔ IsComputableMap δ₁ δ₂ (PFun.id X) := by
  rw [computablyTranslates_def, isMultiComputable_ofRepresentation_iff]

/-- Computable equivalence `ρ₁ ≡ ρ₂` of multi-representations of `X`. -/
def ComputablyEquiv {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) : Prop :=
  ComputablyTranslates ρ₁ ρ₂ ∧ ComputablyTranslates ρ₂ ρ₁

theorem computablyEquiv_def {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) :
    ComputablyEquiv ρ₁ ρ₂ = (ComputablyTranslates ρ₁ ρ₂ ∧ ComputablyTranslates ρ₂ ρ₁) := by rfl

@[grind =]
theorem computablyEquiv_iff {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ComputablyEquiv ρ₁ ρ₂ ↔ ComputablyTranslates ρ₁ ρ₂ ∧ ComputablyTranslates ρ₂ ρ₁ := Iff.rfl

/-- Reflexivity of computable equivalence of multi-representations. -/
@[refl]
theorem ComputablyEquiv.refl {X : Type*} (ρ : MultiRepresentation X) : ComputablyEquiv ρ ρ :=
  ⟨ComputablyTranslates.refl ρ, ComputablyTranslates.refl ρ⟩

/-- Symmetry of computable equivalence of multi-representations. -/
@[symm]
theorem ComputablyEquiv.symm {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyEquiv ρ₁ ρ₂) : ComputablyEquiv ρ₂ ρ₁ := ⟨h.2, h.1⟩

/-- Transitivity of computable equivalence of multi-representations. -/
theorem ComputablyEquiv.trans {X : Type*} {ρ₁ ρ₂ ρ₃ : MultiRepresentation X}
    (h₁₂ : ComputablyEquiv ρ₁ ρ₂) (h₂₃ : ComputablyEquiv ρ₂ ρ₃) : ComputablyEquiv ρ₁ ρ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Computably equivalent multi-representations have the exact same computable points. -/
theorem ComputablyEquiv.isComputablePoint_iff {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyEquiv ρ₁ ρ₂) {x : X} :
    ρ₁.IsComputablePoint x ↔ ρ₂.IsComputablePoint x :=
  ⟨h.1.isComputablePoint, h.2.isComputablePoint⟩

/-- On single-valued representations, `ComputablyEquiv` coincides with
`Weihrauch.Representation.ComputablyEquiv`. -/
@[simp, grind =]
theorem computablyEquiv_ofRepresentation_iff {X : Type*} {δ₁ δ₂ : Representation X} :
    ComputablyEquiv (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) ↔ δ₁.ComputablyEquiv δ₂ := by
  rw [computablyEquiv_iff, Representation.computablyEquiv_iff,
    computablyTranslates_ofRepresentation_iff, computablyTranslates_ofRepresentation_iff]

/-- Continuous translation `ρ₁ ≤_t ρ₂` between multi-representations of `X`. -/
def ContinuouslyTranslates {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) : Prop :=
  IsMultiContinuous ρ₁ ρ₂ (PFun.id X)

theorem continuouslyTranslates_def {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) :
    ContinuouslyTranslates ρ₁ ρ₂ = IsMultiContinuous ρ₁ ρ₂ (PFun.id X) := by rfl

@[grind =]
theorem continuouslyTranslates_iff {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ContinuouslyTranslates ρ₁ ρ₂ ↔ IsMultiContinuous ρ₁ ρ₂ (PFun.id X) := Iff.rfl

/-- `ρ₁` continuously translates to `ρ₂` iff there is a Type-2 continuous `F` with `ρ₁ f ⊆ ρ₂ g`
for some `g ∈ F f` on every `f ∈ ρ₁.dom`. -/
theorem continuouslyTranslates_iff_subset {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ContinuouslyTranslates ρ₁ ρ₂ ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ ∀ f ∈ ρ₁.dom, ∃ g ∈ F f, ρ₁ f ⊆ ρ₂ g := by
  simp only [continuouslyTranslates_def, isMultiContinuous_iff, isMultiRealizer_id_iff_subset]

/-- `ρ₁` continuously translates to `ρ₂` iff there is a total map `G : (ℕ → ℕ) → (ℕ → ℕ)`
continuous on `ρ₁.dom` such that `ρ₁ f ⊆ ρ₂ (G f)` for all `f ∈ ρ₁.dom`. -/
theorem continuouslyTranslates_iff_continuousOn {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ContinuouslyTranslates ρ₁ ρ₂ ↔
      ∃ G : (ℕ → ℕ) → (ℕ → ℕ), ContinuousOn G ρ₁.dom ∧ ∀ f ∈ ρ₁.dom, ρ₁ f ⊆ ρ₂ (G f) := by
  rw [continuouslyTranslates_iff_subset]
  refine ⟨fun ⟨F, hF_cont, hsub⟩ ↦ ?_, fun ⟨G, hG_cont, hsub⟩ ↦ ?_⟩
  · classical
    let G : (ℕ → ℕ) → (ℕ → ℕ) := fun f ↦ if hf : (F f).Dom then (F f).get hf else fun _ ↦ 0
    have hdom : ∀ u : ρ₁.dom, (F u.1).Dom := fun u ↦ by
      obtain ⟨g, hg, _⟩ := hsub u.1 u.2
      exact Part.dom_iff_mem.mpr ⟨g, hg⟩
    refine ⟨G, continuousOn_iff_continuous_domRestrict.mpr ?_, fun f hf ↦ ?_⟩
    · have hres : ρ₁.dom.domRestrict G = fun u : ρ₁.dom ↦ (F u.1).get (hdom u) := by
        ext u n
        simp only [Set.domRestrict, G, hdom u, ↓reduceDIte]
      rw [hres]
      exact hF_cont.continuous_dom.comp (continuous_subtype_val.subtype_mk hdom)
    · obtain ⟨g, hg, hfg⟩ := hsub f hf
      have hfF : (F f).Dom := Part.dom_iff_mem.mpr ⟨g, hg⟩
      have hGf : G f = g := by
        simp only [G, hfF, ↓reduceDIte]
        exact Part.mem_unique (Part.get_mem hfF) hg
      rwa [hGf]
  · obtain ⟨φ, hφ, hext⟩ := exists_isPrefixMonotone_extending_continuous
      (continuousOn_iff_continuous_domRestrict.mp hG_cont)
    exact ⟨evalWordMachine φ, isType2Continuous_iff.mpr ⟨φ, hφ, rfl⟩,
      fun f hf ↦ ⟨G f, hext ⟨f, hf⟩, hsub f hf⟩⟩

/-- Every computable translation is a continuous translation. -/
theorem ComputablyTranslates.continuouslyTranslates {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyTranslates ρ₁ ρ₂) : ContinuouslyTranslates ρ₁ ρ₂ :=
  h.isMultiContinuous

/-- Reflexivity of continuous translation between multi-representations. -/
@[refl]
theorem ContinuouslyTranslates.refl {X : Type*} (ρ : MultiRepresentation X) :
    ContinuouslyTranslates ρ ρ := IsMultiContinuous.id ρ

/-- Transitivity of continuous translation between multi-representations. -/
theorem ContinuouslyTranslates.trans {X : Type*} {ρ₁ ρ₂ ρ₃ : MultiRepresentation X}
    (h₁₂ : ContinuouslyTranslates ρ₁ ρ₂) (h₂₃ : ContinuouslyTranslates ρ₂ ρ₃) :
    ContinuouslyTranslates ρ₁ ρ₃ := by
  have h := h₂₃.comp h₁₂
  rwa [PFun.id_comp] at h

/-- On single-valued representations, `ContinuouslyTranslates` coincides with
`Weihrauch.Representation.Translates`. -/
@[simp, grind =]
theorem continuouslyTranslates_ofRepresentation_iff {X : Type*} {δ₁ δ₂ : Representation X} :
    ContinuouslyTranslates (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) ↔ δ₁.Translates δ₂ := by
  rw [continuouslyTranslates_def, isMultiContinuous_ofRepresentation_iff,
    isContinuousMap_id_iff_translates]

/-- Continuous equivalence `ρ₁ ≡_t ρ₂` of multi-representations of `X`. -/
def ContinuouslyEquiv {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) : Prop :=
  ContinuouslyTranslates ρ₁ ρ₂ ∧ ContinuouslyTranslates ρ₂ ρ₁

theorem continuouslyEquiv_def {X : Type*} (ρ₁ ρ₂ : MultiRepresentation X) :
    ContinuouslyEquiv ρ₁ ρ₂ = (ContinuouslyTranslates ρ₁ ρ₂ ∧ ContinuouslyTranslates ρ₂ ρ₁) := by
  rfl

@[grind =]
theorem continuouslyEquiv_iff {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X} :
    ContinuouslyEquiv ρ₁ ρ₂ ↔ ContinuouslyTranslates ρ₁ ρ₂ ∧ ContinuouslyTranslates ρ₂ ρ₁ :=
  Iff.rfl

/-- Every computable equivalence is a continuous equivalence. -/
theorem ComputablyEquiv.continuouslyEquiv {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyEquiv ρ₁ ρ₂) : ContinuouslyEquiv ρ₁ ρ₂ :=
  ⟨h.1.continuouslyTranslates, h.2.continuouslyTranslates⟩

/-- Reflexivity of continuous equivalence of multi-representations. -/
@[refl]
theorem ContinuouslyEquiv.refl {X : Type*} (ρ : MultiRepresentation X) : ContinuouslyEquiv ρ ρ :=
  ⟨ContinuouslyTranslates.refl ρ, ContinuouslyTranslates.refl ρ⟩

/-- Symmetry of continuous equivalence of multi-representations. -/
@[symm]
theorem ContinuouslyEquiv.symm {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ContinuouslyEquiv ρ₁ ρ₂) : ContinuouslyEquiv ρ₂ ρ₁ := ⟨h.2, h.1⟩

/-- Transitivity of continuous equivalence of multi-representations. -/
theorem ContinuouslyEquiv.trans {X : Type*} {ρ₁ ρ₂ ρ₃ : MultiRepresentation X}
    (h₁₂ : ContinuouslyEquiv ρ₁ ρ₂) (h₂₃ : ContinuouslyEquiv ρ₂ ρ₃) : ContinuouslyEquiv ρ₁ ρ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- On single-valued representations, `ContinuouslyEquiv` coincides with
`Weihrauch.Representation.Equiv`. -/
@[simp, grind =]
theorem continuouslyEquiv_ofRepresentation_iff {X : Type*} {δ₁ δ₂ : Representation X} :
    ContinuouslyEquiv (MultiRepresentation.ofRepresentation δ₁)
      (MultiRepresentation.ofRepresentation δ₂) ↔ δ₁.Equiv δ₂ := by
  rw [continuouslyEquiv_def, continuouslyTranslates_ofRepresentation_iff,
    continuouslyTranslates_ofRepresentation_iff, Representation.equiv_iff]

/-- Final topology `𝓣_ρ` induced by a multi-representation `ρ` of `X`: a subset `A ⊆ X` is open
iff `A = ⋃ f ∈ ρ.preimage A, ρ f` and `{f : ρ.dom | f.1 ∈ ρ.preimage A}` is open in `ρ.dom`. -/
@[instance_reducible]
def MultiRepresentation.finalTopology {X : Type*} (ρ : MultiRepresentation X) :
    TopologicalSpace X where
  IsOpen A := (A = ⋃ f ∈ ρ.preimage A, ρ f) ∧ IsOpen {f : ρ.dom | f.1 ∈ ρ.preimage A}
  isOpen_univ := by
    refine ⟨(Set.eq_univ_of_forall fun x ↦ ?_).symm, ?_⟩
    · obtain ⟨f, hxf⟩ := ρ.exists_mem x
      exact Set.mem_biUnion ⟨x, hxf, trivial⟩ hxf
    · have huniv : {f : ρ.dom | f.1 ∈ ρ.preimage Set.univ} = Set.univ :=
        Set.eq_univ_of_forall fun f ↦ by
          obtain ⟨x, hx⟩ := f.2
          exact ⟨x, hx, trivial⟩
      rw [huniv]
      exact isOpen_univ
  isOpen_inter A B hA hB := by
    have hsatA : ∀ f, f ∈ ρ.preimage A → ρ f ⊆ A := fun f hf x hx ↦
      hA.1.symm ▸ Set.mem_biUnion hf hx
    have hsatB : ∀ f, f ∈ ρ.preimage B → ρ f ⊆ B := fun f hf x hx ↦
      hB.1.symm ▸ Set.mem_biUnion hf hx
    have hpre : ρ.preimage (A ∩ B) = ρ.preimage A ∩ ρ.preimage B := by
      ext f
      simp only [MultiRepresentation.mem_preimage_iff, Set.mem_inter_iff]
      exact ⟨fun ⟨x, hxf, hxAB⟩ ↦ ⟨⟨x, hxf, hxAB.1⟩, ⟨x, hxf, hxAB.2⟩⟩,
        fun ⟨hfA, y, hyf, hyB⟩ ↦ ⟨y, hyf, hsatA f hfA hyf, hyB⟩⟩
    refine ⟨Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun f hf ↦ ?_), ?_⟩
    · obtain ⟨f, hxf⟩ := ρ.exists_mem x
      exact Set.mem_biUnion ⟨x, hxf, hx⟩ hxf
    · rw [hpre] at hf
      exact Set.subset_inter (hsatA f hf.1) (hsatB f hf.2)
    · have hset : {f : ρ.dom | f.1 ∈ ρ.preimage (A ∩ B)} =
          {f : ρ.dom | f.1 ∈ ρ.preimage A} ∩ {f : ρ.dom | f.1 ∈ ρ.preimage B} := by
        ext f; simp [hpre]
      rw [hset]
      exact hA.2.inter hB.2
  isOpen_sUnion S hS := by
    have hpre : ρ.preimage (⋃₀ S) = ⋃ A ∈ S, ρ.preimage A := by
      ext f
      simp only [MultiRepresentation.mem_preimage_iff, Set.mem_iUnion, Set.Nonempty,
        Set.mem_inter_iff, Set.mem_sUnion]
      exact ⟨fun ⟨x, hxf, A, hAS, hxA⟩ ↦ ⟨A, hAS, x, hxf, hxA⟩,
        fun ⟨A, hAS, x, hxf, hxA⟩ ↦ ⟨x, hxf, A, hAS, hxA⟩⟩
    refine ⟨Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun f hf x hxf ↦ ?_), ?_⟩
    · obtain ⟨f, hxf⟩ := ρ.exists_mem x
      exact Set.mem_biUnion ⟨x, hxf, hx⟩ hxf
    · rw [hpre, Set.mem_iUnion₂] at hf
      obtain ⟨A, hAS, hfA⟩ := hf
      exact Set.mem_sUnion_of_mem ((hS A hAS).1.symm ▸ Set.mem_biUnion hfA hxf) hAS
    · have hset : {f : ρ.dom | f.1 ∈ ρ.preimage (⋃₀ S)} =
          ⋃ A ∈ S, {f : ρ.dom | f.1 ∈ ρ.preimage A} := by
        ext f; simp [hpre]
      rw [hset]
      exact isOpen_biUnion fun A hAS ↦ (hS A hAS).2

/-- Openness characterization in `ρ.finalTopology`. -/
theorem MultiRepresentation.isOpen_finalTopology_iff {X : Type*} (ρ : MultiRepresentation X)
    (A : Set X) :
    @IsOpen X ρ.finalTopology A ↔
      (A = ⋃ f ∈ ρ.preimage A, ρ f) ∧ IsOpen {f : ρ.dom | f.1 ∈ ρ.preimage A} := Iff.rfl

/-- Any two points assigned to the same stream `f` by `ρ` are topologically inseparable in
`ρ.finalTopology`. -/
theorem MultiRepresentation.inseparable_of_mem {X : Type*} (ρ : MultiRepresentation X)
    {f : ℕ → ℕ} {y z : X} (hy : y ∈ ρ f) (hz : z ∈ ρ f) :
    @Inseparable X ρ.finalTopology y z := by
  let _ : TopologicalSpace X := ρ.finalTopology
  rw [inseparable_iff_forall_isOpen]
  intro U hU
  have hU_sat := (ρ.isOpen_finalTopology_iff U).mp hU |>.1
  exact ⟨fun hyU ↦ hU_sat.symm ▸ Set.mem_biUnion ⟨y, hy, hyU⟩ hz,
    fun hzU ↦ hU_sat.symm ▸ Set.mem_biUnion ⟨z, hz, hzU⟩ hy⟩

/-- The multi-representation final topology of `ofRepresentation δ` coincides with
`δ.finalTopology`. -/
theorem MultiRepresentation.finalTopology_ofRepresentation_eq {X : Type*}
    (δ : Representation X) :
    (MultiRepresentation.ofRepresentation δ).finalTopology = δ.finalTopology := by
  refine TopologicalSpace.ext_iff.mpr fun A ↦ ?_
  rw [MultiRepresentation.isOpen_finalTopology_iff, Representation.isOpen_finalTopology_iff]
  have hsat : A = ⋃ f ∈ (MultiRepresentation.ofRepresentation δ).preimage A,
      MultiRepresentation.ofRepresentation δ f := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun f hf y hy ↦ ?_)
    · obtain ⟨f, hxf⟩ := δ.exists_mem x
      exact Set.mem_biUnion ⟨x, hxf, hx⟩ hxf
    · obtain ⟨x, hxf, hxA⟩ := hf
      exact Part.mem_unique hy hxf ▸ hxA
  have hdom : (MultiRepresentation.ofRepresentation δ).dom = δ.dom :=
    MultiRepresentation.dom_ofRepresentation δ
  have hopen : IsOpen {f : (MultiRepresentation.ofRepresentation δ).dom |
      f.1 ∈ (MultiRepresentation.ofRepresentation δ).preimage A} ↔
      IsOpen (δ.restrictDom ⁻¹' A) := by
    rw [hdom]
    refine Eq.to_iff (congrArg IsOpen ?_)
    ext f
    change (∃ x, x ∈ δ f.1 ∧ x ∈ A) ↔ δ.restrictDom f ∈ A
    have hf : δ.restrictDom f ∈ δ f.1 := δ.isName_restrictDom f
    exact ⟨fun ⟨x, hxf, hxA⟩ ↦ Part.mem_unique hf hxf ▸ hxA, fun hfA ↦ ⟨δ.restrictDom f, hf, hfA⟩⟩
  exact ⟨fun h ↦ hopen.mp h.2, fun h ↦ ⟨hsat, hopen.mpr h⟩⟩

/-- Sequential continuity of a partial multi-function `F : Multifunction X Y` between topological
spaces: whenever `x n → x_inf`, `y n ∈ F (x n)` for all `n`, and `y_inf ∈ F x_inf`, the output
sequence `y` converges to `y_inf`. -/
def IsSeqContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Multifunction X Y) : Prop :=
  ∀ ⦃x : ℕ → X⦄ ⦃x_inf : X⦄ ⦃y : ℕ → Y⦄ ⦃y_inf : Y⦄,
    Filter.Tendsto x Filter.atTop (nhds x_inf) → (∀ n : ℕ, y n ∈ F (x n)) → y_inf ∈ F x_inf →
      Filter.Tendsto y Filter.atTop (nhds y_inf)

theorem isSeqContinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Multifunction X Y) :
    IsSeqContinuous F =
      ∀ ⦃x : ℕ → X⦄ ⦃x_inf : X⦄ ⦃y : ℕ → Y⦄ ⦃y_inf : Y⦄,
        Filter.Tendsto x Filter.atTop (nhds x_inf) → (∀ n : ℕ, y n ∈ F (x n)) →
          y_inf ∈ F x_inf → Filter.Tendsto y Filter.atTop (nhds y_inf) := by rfl

@[simp, grind =]
theorem isSeqContinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Multifunction X Y} :
    IsSeqContinuous F ↔
      ∀ ⦃x : ℕ → X⦄ ⦃x_inf : X⦄ ⦃y : ℕ → Y⦄ ⦃y_inf : Y⦄,
        Filter.Tendsto x Filter.atTop (nhds x_inf) → (∀ n : ℕ, y n ∈ F (x n)) →
          y_inf ∈ F x_inf → Filter.Tendsto y Filter.atTop (nhds y_inf) := Iff.rfl

/-- Any two outputs in the same fiber `F x` of a sequentially continuous multi-function `F` are
topologically inseparable in `Y`. -/
theorem IsSeqContinuous.inseparable_of_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Multifunction X Y} (hF : IsSeqContinuous F) {x : X} {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ F x) (hy₂ : y₂ ∈ F x) : Inseparable y₁ y₂ := by
  rw [inseparable_iff_forall_isOpen]
  intro U hU
  refine ⟨fun hy₁U ↦ ?_, fun hy₂U ↦ ?_⟩
  · have htend := hF (x := fun _ ↦ x) (y := fun _ ↦ y₂) tendsto_const_nhds (fun _ ↦ hy₂) hy₁
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (hU.mem_nhds hy₁U))
    exact hN N le_rfl
  · have htend := hF (x := fun _ ↦ x) (y := fun _ ↦ y₁) tendsto_const_nhds (fun _ ↦ hy₁) hy₂
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (hU.mem_nhds hy₂U))
    exact hN N le_rfl

/-- Every sequentially continuous multi-function into a `T₀` topological space is single-valued. -/
theorem IsSeqContinuous.isSingleValued {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space Y] {F : Multifunction X Y} (hF : IsSeqContinuous F) : F.IsSingleValued :=
  (Multifunction.isSingleValued_iff F).mpr fun _ _ hy₁ _ hy₂ ↦
    (hF.inseparable_of_mem hy₁ hy₂).eq

/-- Continuous translation from `ρ₁` to a sequentially continuous `ρ₂` transfers sequential
continuity to `ρ₁`. -/
theorem ContinuouslyTranslates.isSeqContinuous {X : Type*} [TopologicalSpace X]
    {ρ₁ ρ₂ : MultiRepresentation X} (h : ContinuouslyTranslates ρ₁ ρ₂)
    (h₂ : IsSeqContinuous ρ₂.toMultifunction) : IsSeqContinuous ρ₁.toMultifunction := by
  obtain ⟨G, hG_cont, hsub⟩ := continuouslyTranslates_iff_continuousOn.mp h
  intro f f_inf y y_inf hf hy hy_inf
  have hf_dom : ∀ n, f n ∈ ρ₁.dom := fun n ↦ ⟨y n, hy n⟩
  have hfinf_dom : f_inf ∈ ρ₁.dom := ⟨y_inf, hy_inf⟩
  have hG_tendsto : Filter.Tendsto (fun n ↦ G (f n)) Filter.atTop (nhds (G f_inf)) :=
    (hG_cont.continuousWithinAt hfinf_dom).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hf
        (Filter.Eventually.of_forall hf_dom))
  exact h₂ hG_tendsto (fun n ↦ hsub (f n) (hf_dom n) (hy n)) (hsub f_inf hfinf_dom hy_inf)

/-- Schröder admissibility of a multi-representation `ρ` of a topological space `X`: `ρ` is
sequentially continuous and maximal under continuous translation among sequentially continuous
multi-representations of `X`. -/
def MultiRepresentation.IsAdmissible {X : Type*} [TopologicalSpace X]
    (ρ : MultiRepresentation X) : Prop :=
  IsSeqContinuous ρ.toMultifunction ∧
    ∀ φ : MultiRepresentation X, IsSeqContinuous φ.toMultifunction → ContinuouslyTranslates φ ρ

theorem MultiRepresentation.isAdmissible_def {X : Type*} [TopologicalSpace X]
    (ρ : MultiRepresentation X) :
    ρ.IsAdmissible =
      (IsSeqContinuous ρ.toMultifunction ∧
        ∀ φ : MultiRepresentation X,
          IsSeqContinuous φ.toMultifunction → ContinuouslyTranslates φ ρ) := by rfl

@[grind =]
theorem MultiRepresentation.isAdmissible_iff {X : Type*} [TopologicalSpace X]
    {ρ : MultiRepresentation X} :
    ρ.IsAdmissible ↔
      IsSeqContinuous ρ.toMultifunction ∧
        ∀ φ : MultiRepresentation X,
          IsSeqContinuous φ.toMultifunction → ContinuouslyTranslates φ ρ := Iff.rfl

/-- Any two admissible multi-representations of the same topological space are continuously
equivalent. -/
theorem MultiRepresentation.IsAdmissible.continuouslyEquiv {X : Type*} [TopologicalSpace X]
    {ρ₁ ρ₂ : MultiRepresentation X} (h₁ : ρ₁.IsAdmissible) (h₂ : ρ₂.IsAdmissible) :
    ContinuouslyEquiv ρ₁ ρ₂ := ⟨h₂.2 ρ₁ h₁.1, h₁.2 ρ₂ h₂.1⟩

/-- Admissibility is preserved under continuous equivalence of multi-representations. -/
theorem ContinuouslyEquiv.isAdmissible_iff {X : Type*} [TopologicalSpace X]
    {ρ₁ ρ₂ : MultiRepresentation X} (h : ContinuouslyEquiv ρ₁ ρ₂) :
    ρ₁.IsAdmissible ↔ ρ₂.IsAdmissible :=
  ⟨fun h₁ ↦ ⟨h.2.isSeqContinuous h₁.1, fun φ hφ ↦ (h₁.2 φ hφ).trans h.1⟩,
   fun h₂ ↦ ⟨h.1.isSeqContinuous h₂.1, fun φ hφ ↦ (h₂.2 φ hφ).trans h.2⟩⟩

end Papers.arxiv_2311_15861
