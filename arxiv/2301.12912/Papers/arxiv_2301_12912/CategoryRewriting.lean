module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Overbeek, Jörg Endrullis, "A PBPO+
   Graph Rewriting Tutorial", arXiv:2301.12912, https://arxiv.org/abs/2301.12912, DOI:
   https://doi.org/10.4204/EPTCS.377.3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial

/-!
# Categorical Graph Rewriting Formalisms (`ToyPO`, `ToyPB`, `DPO`, `PBPO+`, `DPU`)

This module formalizes the category-theoretic rewriting frameworks introduced in Sections 2, 3, 4,
and 6 of Overbeek and Endrullis, *"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`).

## Main definitions

* `ToyPORule`, `ToyPOMatch`, `ToyPOStep` (Definitions 1, 2, 4).
* `IsPushoutComplement`, `DPORule`, `DPOStep` (Section 3, Definition 5).
* `ToyPBRule`, `ToyPBStep` (Definitions 6, 8).
* `PBPORule`, `IsStrongMatch`, `PBPOStep` (Definitions 9, 10, 11).
* `DPURule`, `IsPullbackComplement`, `DPUStep` (Section 6, Definition 17).

## Main results

* `isPushout_iff_universal`, `isPullback_iff_universal`: equivalence between `Mathlib`'s
  `IsPushout`/`IsPullback` and Definitions 3 and 7.
* `toyPOStep_unique_iso`, `toyPBStep_unique_iso`, `pbpoStep_unique_iso`: determinism up to
  isomorphism for `ToyPO`, `ToyPB`, and `PBPO+` rewrite steps.
* `IsStrongMatch.mono_match`: pullback stability of monomorphisms for strong matches (Footnote 1).
* `existsUnique_u_of_strongMatch`, `isPullback_topLeft_of_strongMatch`: existence, uniqueness, and
  pullback characterization of `u : K ⟶ G_K` in a `PBPO+` step (Definition 11, Footnote 2).
* `proposition_4_1`: if `t_L` or `m` is monic, then `u` is monic (Proposition 4.1).
* `isPullback_terminal_unit`, `dpuStep_strictInitial_self`: terminal-object pullback unit law and
  trivial rewriting of strict initial objects in weakened `DPU` (Section 6).
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

universe v u

section CategoricalPreliminaries

variable {C : Type u} [Category.{v} C]

/-- Definition 3 (Pushout): `IsPushout m ρ iG iR` is equivalent to commuting (`m ≫ iG = ρ ≫ iR`)
together with unique mediating morphisms into every competing candidate cospan. -/
theorem isPushout_iff_universal {L G R H : C}
    (m : L ⟶ G) (ρ : L ⟶ R) (iG : G ⟶ H) (iR : R ⟶ H) :
    IsPushout m ρ iG iR ↔
      m ≫ iG = ρ ≫ iR ∧
      ∀ {H' : C} (iG' : G ⟶ H') (iR' : R ⟶ H'),
        m ≫ iG' = ρ ≫ iR' → ∃! x : H ⟶ H', iG ≫ x = iG' ∧ iR ≫ x = iR' := by
  constructor
  · intro h
    refine ⟨h.w, fun iG' iR' hw ↦
      ⟨h.desc iG' iR' hw, ⟨h.inl_desc iG' iR' hw, h.inr_desc iG' iR' hw⟩,
        fun y ⟨hy₁, hy₂⟩ ↦ h.hom_ext (by rw [hy₁, h.inl_desc]) (by rw [hy₂, h.inr_desc])⟩⟩
  · rintro ⟨hw, huniv⟩
    refine IsPushout.of_isColimit' ⟨hw⟩ ?_
    refine PushoutCocone.IsColimit.mk hw
      (fun s ↦ (huniv s.inl s.inr s.condition).choose)
      (fun s ↦ (huniv s.inl s.inr s.condition).choose_spec.1.1)
      (fun s ↦ (huniv s.inl s.inr s.condition).choose_spec.1.2)
      (fun s m' hm₁ hm₂ ↦ (huniv s.inl s.inr s.condition).choose_spec.2 m' ⟨hm₁, hm₂⟩)

/-- Definition 7 (Pullback): `IsPullback iG iR α ρ` is equivalent to commuting (`iG ≫ α = iR ≫ ρ`)
together with unique mediating morphisms from every competing candidate span. -/
theorem isPullback_iff_universal {H G R' L' : C}
    (iG : H ⟶ G) (iR : H ⟶ R') (α : G ⟶ L') (ρ : R' ⟶ L') :
    IsPullback iG iR α ρ ↔
      iG ≫ α = iR ≫ ρ ∧
      ∀ {H' : C} (iG' : H' ⟶ G) (iR' : H' ⟶ R'),
        iG' ≫ α = iR' ≫ ρ → ∃! x : H' ⟶ H, x ≫ iG = iG' ∧ x ≫ iR = iR' := by
  constructor
  · intro h
    refine ⟨h.w, fun iG' iR' hw ↦
      ⟨h.lift iG' iR' hw, ⟨h.lift_fst iG' iR' hw, h.lift_snd iG' iR' hw⟩,
        fun y ⟨hy₁, hy₂⟩ ↦ h.hom_ext (by rw [hy₁, h.lift_fst]) (by rw [hy₂, h.lift_snd])⟩⟩
  · rintro ⟨hw, huniv⟩
    refine IsPullback.of_isLimit' ⟨hw⟩ ?_
    refine PullbackCone.IsLimit.mk hw
      (fun s ↦ (huniv s.fst s.snd s.condition).choose)
      (fun s ↦ (huniv s.fst s.snd s.condition).choose_spec.1.1)
      (fun s ↦ (huniv s.fst s.snd s.condition).choose_spec.1.2)
      (fun s m' hm₁ hm₂ ↦ (huniv s.fst s.snd s.condition).choose_spec.2 m' ⟨hm₁, hm₂⟩)

end CategoricalPreliminaries

section ToyPO

variable (C : Type u) [Category.{v} C]

/-- Definition 1 (ToyPO Rule): a morphism `ρ : L ⟶ R` between pattern objects. -/
@[ext]
structure ToyPORule where
  /-- Left-hand side pattern `L`. -/
  lhs : C
  /-- Right-hand side pattern `R`. -/
  rhs : C
  /-- The rule morphism `ρ : L ⟶ R`. -/
  hom : lhs ⟶ rhs

variable {C}

/-- Definition 2 (Match): a monomorphism (injective morphism) `m : L ↣ G` into a host object. -/
@[ext]
structure ToyPOMatch (ρ : ToyPORule C) where
  /-- The host object `G`. -/
  host : C
  /-- The match morphism `m : L ⟶ G`. -/
  hom : ρ.lhs ⟶ host
  /-- Injectivity (monomorphism) requirement on `m`. -/
  mono : Mono hom

/-- Definition 4 (ToyPO Rewrite Step): `G ⇒_{ToyPO}^{ρ, m} H` holds when there exists a pushout
square completing the span `G ← L → R`. -/
def ToyPOStep (ρ : ToyPORule C) (m : ToyPOMatch ρ) (H : C) : Prop :=
  ∃ (iG : m.host ⟶ H) (iR : ρ.rhs ⟶ H), IsPushout m.hom ρ.hom iG iR

/-- Characterization of `ToyPOStep`. -/
theorem toyPOStep_iff (ρ : ToyPORule C) (m : ToyPOMatch ρ) (H : C) :
    ToyPOStep ρ m H ↔ ∃ (iG : m.host ⟶ H) (iR : ρ.rhs ⟶ H), IsPushout m.hom ρ.hom iG iR :=
  Iff.rfl

/-- ToyPO rewrite steps are deterministic up to isomorphism. -/
theorem toyPOStep_unique_iso {ρ : ToyPORule C} {m : ToyPOMatch ρ} {H₁ H₂ : C}
    (h₁ : ToyPOStep ρ m H₁) (h₂ : ToyPOStep ρ m H₂) : Nonempty (H₁ ≅ H₂) := by
  rcases h₁ with ⟨iG₁, iR₁, hpo₁⟩
  rcases h₂ with ⟨iG₂, iR₂, hpo₂⟩
  exact ⟨hpo₁.isoIsPushout _ _ hpo₂⟩

/-- Whenever pushouts exist in `C`, every ToyPO rule and match induce a ToyPO rewrite step. -/
theorem toyPOStep_exists [HasPushouts C] (ρ : ToyPORule C) (m : ToyPOMatch ρ) :
    ∃ H : C, ToyPOStep ρ m H :=
  ⟨pushout m.hom ρ.hom, pushout.inl m.hom ρ.hom, pushout.inr m.hom ρ.hom,
    IsPushout.of_hasPushout m.hom ρ.hom⟩

end ToyPO

section PushoutComplementAndDPO

variable {C : Type u} [Category.{v} C]

/-- Section 3 (Pushout Complement): morphisms `c₁ : L ⟶ H` and `c₂ : H ⟶ G` forming a pushout
square with `ρ : L ⟶ R` and `m : R ⟶ G`. -/
def IsPushoutComplement {L R G H : C} (ρ : L ⟶ R) (m : R ⟶ G)
    (c₁ : L ⟶ H) (c₂ : H ⟶ G) : Prop :=
  IsPushout ρ c₁ m c₂

/-- Characterization of `IsPushoutComplement`. -/
theorem isPushoutComplement_iff {L R G H : C} (ρ : L ⟶ R) (m : R ⟶ G)
    (c₁ : L ⟶ H) (c₂ : H ⟶ G) :
    IsPushoutComplement ρ m c₁ c₂ ↔ IsPushout ρ c₁ m c₂ :=
  Iff.rfl

variable (C)

/-- Definition 5 (DPO Rewrite Rule): a span `L ←l- K -r→ R`. -/
@[ext]
structure DPORule where
  /-- Left-hand side pattern `L`. -/
  lhs : C
  /-- Interface object `K`. -/
  iface : C
  /-- Right-hand side pattern `R`. -/
  rhs : C
  /-- Left span morphism `l : K ⟶ L`. -/
  left : iface ⟶ lhs
  /-- Right span morphism `r : K ⟶ R`. -/
  right : iface ⟶ rhs

variable {C}

/-- Definition 5 (DPO Rewrite Step): a double pushout diagram from `G_L` to `G_R` along a monic
match `m : L ↣ G_L`. -/
def DPOStep (ρ : DPORule C) (G_L G_R : C) (m : ρ.lhs ⟶ G_L) : Prop :=
  Mono m ∧
  ∃ (D : C) (k : ρ.iface ⟶ D) (gL : D ⟶ G_L) (gR : D ⟶ G_R) (n : ρ.rhs ⟶ G_R),
    IsPushout ρ.left k m gL ∧ IsPushout ρ.right k n gR

/-- Characterization of `DPOStep`. -/
theorem dpoStep_iff (ρ : DPORule C) (G_L G_R : C) (m : ρ.lhs ⟶ G_L) :
    DPOStep ρ G_L G_R m ↔
      Mono m ∧
      ∃ (D : C) (k : ρ.iface ⟶ D) (gL : D ⟶ G_L) (gR : D ⟶ G_R) (n : ρ.rhs ⟶ G_R),
        IsPushout ρ.left k m gL ∧ IsPushout ρ.right k n gR :=
  Iff.rfl

end PushoutComplementAndDPO

section ToyPB

variable (C : Type u) [Category.{v} C]

/-- Definition 6 (ToyPB Rule): a morphism `ρ : R' ⟶ L'` between type objects (written
`L' ← R'` in the tutorial). -/
@[ext]
structure ToyPBRule where
  /-- Left type object `L'`. -/
  lhsType : C
  /-- Right type object `R'`. -/
  rhsType : C
  /-- The rule morphism `ρ : R' ⟶ L'`. -/
  hom : rhsType ⟶ lhsType

variable {C}

/-- Definition 8 (ToyPB Rewrite Step): `G ⇒_{ToyPB}^{ρ, α} H` holds when there exists a pullback
square completing the cospan `G → L' ← R'`. -/
def ToyPBStep (ρ : ToyPBRule C) {G : C} (α : G ⟶ ρ.lhsType) (H : C) : Prop :=
  ∃ (iG : H ⟶ G) (iR : H ⟶ ρ.rhsType), IsPullback iG iR α ρ.hom

/-- Characterization of `ToyPBStep`. -/
theorem toyPBStep_iff (ρ : ToyPBRule C) {G : C} (α : G ⟶ ρ.lhsType) (H : C) :
    ToyPBStep ρ α H ↔ ∃ (iG : H ⟶ G) (iR : H ⟶ ρ.rhsType), IsPullback iG iR α ρ.hom :=
  Iff.rfl

/-- ToyPB rewrite steps are deterministic up to isomorphism. -/
theorem toyPBStep_unique_iso {ρ : ToyPBRule C} {G H₁ H₂ : C} {α : G ⟶ ρ.lhsType}
    (h₁ : ToyPBStep ρ α H₁) (h₂ : ToyPBStep ρ α H₂) : Nonempty (H₁ ≅ H₂) := by
  rcases h₁ with ⟨iG₁, iR₁, hpb₁⟩
  rcases h₂ with ⟨iG₂, iR₂, hpb₂⟩
  exact ⟨hpb₁.isoIsPullback _ _ hpb₂⟩

/-- Whenever pullbacks exist in `C`, every ToyPB rule and adherence morphism induce a ToyPB step. -/
theorem toyPBStep_exists [HasPullbacks C] (ρ : ToyPBRule C) {G : C} (α : G ⟶ ρ.lhsType) :
    ∃ H : C, ToyPBStep ρ α H :=
  ⟨pullback α ρ.hom, pullback.fst α ρ.hom, pullback.snd α ρ.hom,
    IsPullback.of_hasPullback α ρ.hom⟩

end ToyPB

section PBPOPlus

variable (C : Type u) [Category.{v} C]

/-- Definition 9 (PBPO+ Rewrite Rule): a diagram with left-hand pattern `L`, type `L'`, interface
`K`, interface type `K'`, right-hand replacement `R`, morphisms `l : K ⟶ L`, `r : K ⟶ R`,
`tL : L ⟶ L'`, `tK : K ⟶ K'`, `l' : K' ⟶ L'`, such that the left square is a pullback. -/
structure PBPORule where
  /-- Left-hand side pattern `L`. -/
  L : C
  /-- Context type `L'` of the left-hand side pattern. -/
  L' : C
  /-- Interface `K`. -/
  K : C
  /-- Context type `K'` of the interface. -/
  K' : C
  /-- Right-hand side replacement pattern `R`. -/
  R : C
  /-- Interface-to-LHS morphism `l : K ⟶ L`. -/
  l : K ⟶ L
  /-- Interface-to-RHS morphism `r : K ⟶ R`. -/
  r : K ⟶ R
  /-- Context typing `t_L : L ⟶ L'`. -/
  tL : L ⟶ L'
  /-- Interface typing `t_K : K ⟶ K'`. -/
  tK : K ⟶ K'
  /-- Type-level deletion/duplication morphism `l' : K' ⟶ L'`. -/
  l' : K' ⟶ L'
  /-- The left square `(l, t_K, t_L, l')` is a pullback square. -/
  isPullback : IsPullback l tK tL l'

variable {C}

/-- Definition 10 (Strong Match): an adherence morphism `α : G ⟶ L'` establishes a strong match
for context typing `t_L : L ⟶ L'` with match morphism `m : L ⟶ G` when `(𝟙 L, m, t_L, α)` is a
pullback square. -/
def IsStrongMatch {L L' G : C} (tL : L ⟶ L') (m : L ⟶ G) (α : G ⟶ L') : Prop :=
  IsPullback (𝟙 L) m tL α

/-- Characterization of `IsStrongMatch`. -/
theorem isStrongMatch_iff {L L' G : C} (tL : L ⟶ L') (m : L ⟶ G) (α : G ⟶ L') :
    IsStrongMatch tL m α ↔ IsPullback (𝟙 L) m tL α :=
  Iff.rfl

/-- Commutativity of a strong match: `m ≫ α = t_L`. -/
@[reassoc]
theorem IsStrongMatch.comp_eq {L L' G : C} {tL : L ⟶ L'} {m : L ⟶ G} {α : G ⟶ L'}
    (h : IsStrongMatch tL m α) : m ≫ α = tL := by
  simpa only [Category.id_comp] using h.w.symm

/-- Footnote 1 (Section 4): if `t_L` is a monomorphism, any strong match morphism `m` is a
monomorphism (by pullback stability of monomorphisms). -/
theorem IsStrongMatch.mono_match {L L' G : C} {tL : L ⟶ L'} {m : L ⟶ G} {α : G ⟶ L'}
    [Mono tL] (h : IsStrongMatch tL m α) : Mono m :=
  h.mono_snd_of_mono

/-- Definition 11 / [19, Lemma 15]: given a `PBPO+` rule `ρ`, a strong match `(m, α)`, and the
pullback square `IsPullback gL u' α ρ.l'`, there exists a unique morphism `u : ρ.K ⟶ G_K`
satisfying `u ≫ u' = ρ.tK`. Moreover, any such `u` satisfies `u ≫ gL = ρ.l ≫ m`. -/
theorem existsUnique_u_of_strongMatch {ρ : PBPORule C} {G_L G_K : C}
    {m : ρ.L ⟶ G_L} {α : G_L ⟶ ρ.L'} {gL : G_K ⟶ G_L} {u' : G_K ⟶ ρ.K'}
    (hsm : IsStrongMatch ρ.tL m α) (hpb : IsPullback gL u' α ρ.l') :
    ∃! u : ρ.K ⟶ G_K, u ≫ u' = ρ.tK := by
  have hcomm : (ρ.l ≫ m) ≫ α = ρ.tK ≫ ρ.l' := by
    rw [Category.assoc, hsm.comp_eq, ρ.isPullback.w]
  refine ⟨hpb.lift (ρ.l ≫ m) ρ.tK hcomm, hpb.lift_snd _ _ _, ?_⟩
  intro w hw
  have hwgL : w ≫ gL = ρ.l ≫ m := by
    have hcomp : ρ.l ≫ ρ.tL = (w ≫ gL) ≫ α := by
      rw [Category.assoc, hpb.w, ← Category.assoc, hw, ρ.isPullback.w]
    have hl : hsm.lift ρ.l (w ≫ gL) hcomp = ρ.l := by
      simpa only [Category.comp_id] using hsm.lift_fst ρ.l (w ≫ gL) hcomp
    have hm := hsm.lift_snd ρ.l (w ≫ gL) hcomp
    rw [hl] at hm
    exact hm.symm
  exact hpb.hom_ext (by rw [hwgL, hpb.lift_fst]) (by rw [hw, hpb.lift_snd])

/-- Any `u : ρ.K ⟶ G_K` solving `u ≫ u' = ρ.tK` in a `PBPO+` diagram automatically satisfies
`u ≫ gL = ρ.l ≫ m`. -/
@[reassoc]
theorem comp_gL_eq_of_comp_u'_eq {ρ : PBPORule C} {G_L G_K : C}
    {m : ρ.L ⟶ G_L} {α : G_L ⟶ ρ.L'} {gL : G_K ⟶ G_L} {u' : G_K ⟶ ρ.K'} {u : ρ.K ⟶ G_K}
    (hsm : IsStrongMatch ρ.tL m α) (hpb : IsPullback gL u' α ρ.l')
    (hu : u ≫ u' = ρ.tK) : u ≫ gL = ρ.l ≫ m := by
  have hcomp : ρ.l ≫ ρ.tL = (u ≫ gL) ≫ α := by
    rw [Category.assoc, hpb.w, ← Category.assoc, hu, ρ.isPullback.w]
  have hl : hsm.lift ρ.l (u ≫ gL) hcomp = ρ.l := by
    simpa only [Category.comp_id] using hsm.lift_fst ρ.l (u ≫ gL) hcomp
  have hm := hsm.lift_snd ρ.l (u ≫ gL) hcomp
  rw [hl] at hm
  exact hm.symm

/-- Footnote 2 (Section 4): the top-left square `(u, ρ.l, gL, m)` of a `PBPO+` rewrite step is
itself a pullback square (by pullback pasting). -/
theorem isPullback_topLeft_of_strongMatch {ρ : PBPORule C} {G_L G_K : C}
    {m : ρ.L ⟶ G_L} {α : G_L ⟶ ρ.L'} {gL : G_K ⟶ G_L} {u' : G_K ⟶ ρ.K'} {u : ρ.K ⟶ G_K}
    (hsm : IsStrongMatch ρ.tL m α) (hpb : IsPullback gL u' α ρ.l')
    (hu : u ≫ u' = ρ.tK) : IsPullback u ρ.l gL m := by
  have hwgL : u ≫ gL = ρ.l ≫ m := comp_gL_eq_of_comp_u'_eq hsm hpb hu
  have houter : IsPullback (u ≫ u') ρ.l ρ.l' (m ≫ α) := by
    rw [hu, hsm.comp_eq]
    exact ρ.isPullback.flip
  exact IsPullback.of_right houter hwgL hpb.flip

/-- Proposition 4.1 ([19, Lemma 15]): in any `PBPO+` rewrite step diagram, if `t_L` or `m` is a
monomorphism (injective), then `u : K ⟶ G_K` is a monomorphism (injective). -/
theorem proposition_4_1 {ρ : PBPORule C} {G_L G_K : C}
    {m : ρ.L ⟶ G_L} {α : G_L ⟶ ρ.L'} {gL : G_K ⟶ G_L} {u' : G_K ⟶ ρ.K'} {u : ρ.K ⟶ G_K}
    (hsm : IsStrongMatch ρ.tL m α) (hpb : IsPullback gL u' α ρ.l')
    (hu : u ≫ u' = ρ.tK) (hmono : Mono ρ.tL ∨ Mono m) : Mono u := by
  have hm : Mono m := by
    rcases hmono with htL | hm
    · exact hsm.mono_match
    · exact hm
  exact (isPullback_topLeft_of_strongMatch hsm hpb hu).mono_fst_of_mono

/-- Definition 11 (PBPO+ Rewrite Step): `G_L ⇒_{PBPO+}^{ρ, (m, α)} G_R` holds when `(m, α)` is a
strong match for `ρ.tL`, `(gL, u')` is a pullback of `(α, ρ.l')`, `u : K ⟶ G_K` satisfies
`u ≫ u' = ρ.tK` (uniquely by `existsUnique_u_of_strongMatch`), and `(gR, w)` is a pushout of
`(u, ρ.r)`. -/
def PBPOStep (ρ : PBPORule C) {G_L : C} (m : ρ.L ⟶ G_L) (α : G_L ⟶ ρ.L') (G_R : C) : Prop :=
  IsStrongMatch ρ.tL m α ∧
  ∃ (G_K : C) (gL : G_K ⟶ G_L) (u' : G_K ⟶ ρ.K') (u : ρ.K ⟶ G_K)
    (gR : G_K ⟶ G_R) (w : ρ.R ⟶ G_R),
    IsPullback gL u' α ρ.l' ∧ u ≫ u' = ρ.tK ∧ IsPushout u ρ.r gR w

/-- Characterization of `PBPOStep`. -/
theorem pbpoStep_iff (ρ : PBPORule C) {G_L : C} (m : ρ.L ⟶ G_L) (α : G_L ⟶ ρ.L') (G_R : C) :
    PBPOStep ρ m α G_R ↔
      IsStrongMatch ρ.tL m α ∧
      ∃ (G_K : C) (gL : G_K ⟶ G_L) (u' : G_K ⟶ ρ.K') (u : ρ.K ⟶ G_K)
        (gR : G_K ⟶ G_R) (w : ρ.R ⟶ G_R),
        IsPullback gL u' α ρ.l' ∧ u ≫ u' = ρ.tK ∧ IsPushout u ρ.r gR w :=
  Iff.rfl

/-- Every `PBPO+` rewrite step is deterministic up to isomorphism given the rule `ρ`, match `m`,
and adherence morphism `α`. -/
theorem pbpoStep_unique_iso {ρ : PBPORule C} {G_L G_R₁ G_R₂ : C}
    {m : ρ.L ⟶ G_L} {α : G_L ⟶ ρ.L'}
    (h₁ : PBPOStep ρ m α G_R₁) (h₂ : PBPOStep ρ m α G_R₂) : Nonempty (G_R₁ ≅ G_R₂) := by
  rcases h₁ with ⟨hsm, G_K₁, gL₁, u'₁, u₁, gR₁, w₁, hpb₁, hu₁, hpo₁⟩
  rcases h₂ with ⟨_, G_K₂, gL₂, u'₂, u₂, gR₂, w₂, hpb₂, hu₂, hpo₂⟩
  let eK : G_K₁ ≅ G_K₂ := hpb₁.isoIsPullback _ _ hpb₂
  have heu : u₁ ≫ eK.hom = u₂ := by
    have hcomp : (u₁ ≫ eK.hom) ≫ u'₂ = ρ.tK := by
      rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, hu₁]
    exact (existsUnique_u_of_strongMatch hsm hpb₂).unique hcomp hu₂
  have hpo₁' : IsPushout u₂ ρ.r (eK.inv ≫ gR₁) w₁ := by
    refine IsPushout.of_iso hpo₁ (Iso.refl _) eK (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa only [Iso.refl_hom, Category.id_comp] using heu
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact ⟨hpo₁'.isoIsPushout _ _ hpo₂⟩

/-- Whenever `C` has pullbacks and pushouts, any strong match `(m, α)` induces a `PBPO+` step. -/
theorem pbpoStep_exists [HasPullbacks C] [HasPushouts C] (ρ : PBPORule C)
    {G_L : C} (m : ρ.L ⟶ G_L) (α : G_L ⟶ ρ.L') (hsm : IsStrongMatch ρ.tL m α) :
    ∃ G_R : C, PBPOStep ρ m α G_R := by
  have hpb := IsPullback.of_hasPullback α ρ.l'
  obtain ⟨u, hu, _⟩ := existsUnique_u_of_strongMatch hsm hpb
  exact ⟨pushout u ρ.r, hsm, pullback α ρ.l', pullback.fst α ρ.l', pullback.snd α ρ.l', u,
    pushout.inl u ρ.r, pushout.inr u ρ.r, hpb, hu, IsPushout.of_hasPushout u ρ.r⟩

end PBPOPlus

section DoublePullback

variable (C : Type u) [Category.{v} C]

/-- Definition 17 (Double Pullback Rule): a cospan `L -l→ A ←r- R`. -/
@[ext]
structure DPURule where
  /-- Left-hand side object `L`. -/
  lhs : C
  /-- Middle alphabet / sink object `A`. -/
  mid : C
  /-- Right-hand side object `R`. -/
  rhs : C
  /-- Left rule morphism `l : L ⟶ A`. -/
  left : lhs ⟶ mid
  /-- Right rule morphism `r : R ⟶ A`. -/
  right : rhs ⟶ mid

variable {C}

/-- Definition 17 (Pullback Complement): morphisms `q : G ⟶ D` and `u : D ⟶ A` forming a pullback
square with `m : G ⟶ L` and `l : L ⟶ A`. -/
def IsPullbackComplement {G L A D : C} (m : G ⟶ L) (l : L ⟶ A)
    (q : G ⟶ D) (u : D ⟶ A) : Prop :=
  IsPullback m q l u

/-- Characterization of `IsPullbackComplement`. -/
theorem isPullbackComplement_iff {G L A D : C} (m : G ⟶ L) (l : L ⟶ A)
    (q : G ⟶ D) (u : D ⟶ A) :
    IsPullbackComplement m l q u ↔ IsPullback m q l u :=
  Iff.rfl

/-- Definition 17 (Double Pullback Rewrite Step): `G ⇒_{DPU}^{ρ, m} H` holds when there exist a
pullback complement `(q : G ⟶ D, u : D ⟶ A)` for `(m, ρ.left)` and a pullback square
`IsPullback hD hR u ρ.right`. -/
def DPUStep (ρ : DPURule C) {G : C} (m : G ⟶ ρ.lhs) (H : C) : Prop :=
  ∃ (D : C) (q : G ⟶ D) (u : D ⟶ ρ.mid) (hD : H ⟶ D) (hR : H ⟶ ρ.rhs),
    IsPullbackComplement m ρ.left q u ∧ IsPullback hD hR u ρ.right

/-- Characterization of `DPUStep`. -/
theorem dpuStep_iff (ρ : DPURule C) {G : C} (m : G ⟶ ρ.lhs) (H : C) :
    DPUStep ρ m H ↔
      ∃ (D : C) (q : G ⟶ D) (u : D ⟶ ρ.mid) (hD : H ⟶ D) (hR : H ⟶ ρ.rhs),
        IsPullbackComplement m ρ.left q u ∧ IsPullback hD hR u ρ.right :=
  Iff.rfl

/-- Section 6: for any terminal object `T`, the pullback of `A → T ← T` is `A` (terminal object
acts as a unit for the fibered product). -/
theorem isPullback_terminal_unit {T A : C} (hT : IsTerminal T) :
    IsPullback (𝟙 A) (hT.from A) (hT.from A) (𝟙 T) := by
  refine IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

/-- Section 6 (Bauderon & Jacquet [4] comment): in any category with strict initial objects
(`HasStrictInitialObjects C`), every DPU rule rewrites any initial object `I` to `I` (via the
unique occurrence `I ⟶ L`). -/
theorem dpuStep_strictInitial_self [HasStrictInitialObjects C] {I : C} (hinit : IsInitial I)
    (ρ : DPURule C) : ∃ m : I ⟶ ρ.lhs, DPUStep ρ m I := by
  refine ⟨hinit.to ρ.lhs, I, 𝟙 I, hinit.to ρ.mid, 𝟙 I, hinit.to ρ.rhs, ?_, ?_⟩
  · rw [IsPullbackComplement, isPullback_iff_universal]
    refine ⟨hinit.hom_ext _ _, fun {W} iG' iR' _ ↦ ?_⟩
    have hWinit : IsInitial W := IsInitial.ofStrict iR' hinit
    refine ⟨iR', ⟨hWinit.hom_ext _ _, Category.comp_id _⟩, fun y ⟨_, hy₂⟩ ↦ ?_⟩
    simpa only [Category.comp_id] using hy₂
  · rw [isPullback_iff_universal]
    refine ⟨hinit.hom_ext _ _, fun {W} iG' iR' _ ↦ ?_⟩
    have hWinit : IsInitial W := IsInitial.ofStrict iG' hinit
    refine ⟨iG', ⟨Category.comp_id _, hWinit.hom_ext _ _⟩, fun y ⟨hy₁, _⟩ ↦ ?_⟩
    simpa only [Category.comp_id] using hy₁

end DoublePullback

end Papers.arxiv_2301_12912
