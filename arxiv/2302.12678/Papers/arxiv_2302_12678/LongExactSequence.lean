module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarl G. Taxerås Flaten, "Formalising Yoneda
   Ext in Univalent Foundations", arXiv:2302.12678 (v1), https://arxiv.org/abs/2302.12678v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2302_12678.HigherES

/-!
# The Contravariant Long Exact Sequence for Higher Yoneda Ext

This module formalizes Mac Lane's splice-triviality characterization lemmas in degrees `2` and
`n + 2` (`lem53Prelim`, `lem53_pullbackFiber_iff_pushoutFiber`, `lem53_tfae`, `ESIIFamily`,
`lem54_pushoutFiber_iff_esIIFamily`, `RFiber`, `lem55Prelim`, `lem55_step`, `lem55_tfae`) and
deduces the contravariant long exact sequence of pointed sets associated to a short exact sequence
`0 → A → E₀ → B → 0` (`pullbackExtN_projection_comp_inclusion`,
`spliceExtN_comp_pullbackExtN_inclusion`, `pullbackExtN_projection_comp_spliceExtN`,
`les_exact_deg0_proj_injective`, `les_exact_deg0_incl`, `les_exact_deg0_connecting`,
`les_exact_at_connecting`, `les_exact_at_pullback_proj`, `les_exact_at_pullback_incl`,
`thm_les_exact`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12678.lem53PrelimPushoutFiber`,
  `Papers.arxiv_2302_12678.lem53PrelimPullbackFiber`, and
  `Papers.arxiv_2302_12678.lem53Prelim`: functorial transport of pushout and pullback homotopy
  fibres along a generating zig-zag `ESZig` between two-step splices.
* `Papers.arxiv_2302_12678.lem53_pullbackFiber_iff_pushoutFiber` and
  `Papers.arxiv_2302_12678.lem53_tfae`: equivalence between nonemptiness of the pullback fibre,
  nonemptiness of the pushout fibre, and zig-zag triviality of a two-step splice.
* `Papers.arxiv_2302_12678.ESIIFamily` and
  `Papers.arxiv_2302_12678.lem54_pushoutFiber_iff_esIIFamily`: Mac Lane's type-II family
  reformulation and its equivalence with the pushout fibre in degree `1`.
* `Papers.arxiv_2302_12678.RFiber`, `Papers.arxiv_2302_12678.lem55Prelim`,
  `Papers.arxiv_2302_12678.lem55_step`, and `Papers.arxiv_2302_12678.lem55_tfae`: the
  relation fibre `RFiber` and inductive proof of Mac Lane's splice-triviality equivalence in
  all higher degrees.
* `Papers.arxiv_2302_12678.pullbackExtN_projection_comp_inclusion`,
  `Papers.arxiv_2302_12678.spliceExtN_comp_pullbackExtN_inclusion`, and
  `Papers.arxiv_2302_12678.pullbackExtN_projection_comp_spliceExtN`: forward complex
  identities (`comp = pt`) for the contravariant long exact sequence in all degrees.
* `Papers.arxiv_2302_12678.les_exact_deg0_proj_injective`,
  `Papers.arxiv_2302_12678.les_exact_deg0_incl`,
  `Papers.arxiv_2302_12678.les_exact_deg0_connecting`,
  `Papers.arxiv_2302_12678.les_exact_at_connecting`,
  `Papers.arxiv_2302_12678.les_exact_at_pullback_proj`,
  `Papers.arxiv_2302_12678.les_exact_at_pullback_incl`, and
  `Papers.arxiv_2302_12678.thm_les_exact`: exactness of the contravariant long exact sequence of
  pointed sets in all degrees.
* `Papers.arxiv_2302_12678.lem55_rfiber_witness`: concrete witness for the `yext.tex:975`
  fibre-target repair in `lem55_tfae` across degrees `1` and `2` (documented in
  `Papers/arxiv_2302_12678/README.md` under `## Formalization Notes`).

## Source correspondence

* `yext.tex` (`sec:les`, `thm:les`, `lem:5-3-prelim`, `lem:5-3`, lines 875–992): preliminary
  zig-zag fibre maps, Mac Lane's splice-triviality lemmas, `ESIIFamily`, `RFiber`, and the
  contravariant long exact sequence for `ExtN`.

## Formalization notes

* `yext.tex:975` (`arXiv:2302.12678v1`): in Lemma XII.5.5, item (1) prints `\fib{i^*}(E)`
  instead of `\verb~rfiber~_{i^*}(F)`. The intended statement is formalized in `lem55_tfae` and
  illustrated on concrete degree-`1` and degree-`2` extensions in `lem55_rfiber_witness` (see
  `README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

universe u

section HelperLemmas

private theorem pullbackFst_injective {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B)
    (hg : Function.Injective g) (E : AbSES B A) :
    Function.Injective (pullbackFst g E) := by
  intro x₁ x₂ h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply hg
    calc
      g x₁.1.2 = E.projection x₁.1.1 := x₁.2.symm
      _ = E.projection x₂.1.1 := congrArg E.projection h
      _ = g x₂.1.2 := x₂.2

private theorem pullback_self_projection_splits {B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    (pullback E.projection E).Splits :=
  ⟨pullbackLift (𝟙 E.middle) (𝟙 E.middle) (by simp), pullbackLift_projection _ _ _⟩

private theorem pullback_self_projection_esEqrel_trivial {B A : AddCommGrpCat.{u}}
    (E : AbSES B A) :
    ESEqrel 1 E.middle A (ES.trivial 1 E.middle A) (pullback E.projection E) := by
  have hsp : (pullback E.projection E).Splits := pullback_self_projection_splits E
  have hE : Ext1.mk (pullback E.projection E) = Ext1.pt E.middle A :=
    (Ext1.mk_eq_pt_iff_splits _).mpr hsp
  exact Relation.EqvGen.rel _ _ (Ext1.mk_eq_mk_iff.mp hE.symm)

private theorem pullback_zero_splits {B' B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    (pullback (0 : B' ⟶ B) E).Splits :=
  ⟨pullbackLift (0 : B' ⟶ E.middle) (𝟙 B') (by simp), pullbackLift_projection _ _ _⟩

private theorem esEqrel_cons_left {n : ℕ} {B A M : AddCommGrpCat.{u}}
    {F₁ F₂ : ES (n + 1) M A} (h : ESEqrel (n + 1) M A F₁ F₂) (E : AbSES B M) :
    ESEqrel (n + 2) B A ⟨M, F₁, E⟩ ⟨M, F₂, E⟩ := by
  induction h with
  | @rel X Y hxy =>
    have hpull : ESZig X (esPullback (𝟙 M) Y) := by
      cases n with
      | zero =>
        obtain ⟨p⟩ := hxy
        exact ⟨p.comp (pullbackIdIso Y).inv⟩
      | succ k =>
        rcases X with ⟨M₁, F₁₀, E₁₀⟩
        rcases Y with ⟨M₂, F₂₀, E₂₀⟩
        obtain ⟨f, ⟨p⟩, hF⟩ := hxy
        exact ⟨f, ⟨p.comp (pullbackIdIso E₂₀).inv⟩, hF⟩
    exact Relation.EqvGen.rel _ _ ⟨𝟙 M, ⟨(pushoutIdIso E).hom⟩, hpull⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem esEqrel_of_esEqrel_pullback {n : ℕ} {B A M N : AddCommGrpCat.{u}}
    {F : ES (n + 1) M A} {E : AbSES B M} {Y : ES (n + 1) N A} {X : AbSES B N}
    (f : M ⟶ N) (hp : Nonempty (PathDataIso (pushout f E) X))
    (hFY : ESEqrel (n + 1) M A F (esPullback f Y)) :
    ESEqrel (n + 2) B A ⟨M, F, E⟩ ⟨N, Y, X⟩ := by
  refine Relation.EqvGen.trans _ ⟨M, esPullback f Y, E⟩ _ ?_ ?_
  · exact esEqrel_cons_left hFY E
  · exact Relation.EqvGen.rel _ _ ⟨f, hp, esZig_refl (esPullback f Y)⟩

end HelperLemmas

section MacLaneDegreeTwo

/-- Induced map between pushout homotopy fibres arising from a generating zig-zag `ESZig`
between two-step splices `Y ⊙ X` and `F ⊙ E`. -/
noncomputable def lem53PrelimPushoutFiber {C B' B A : AddCommGrpCat.{u}}
    {Y : AbSES B' A} {X : AbSES C B'} {F : AbSES B A} {E : AbSES C B}
    (hz : ESZig (n := 2) (splice Y X) (splice F E)) :
    HomotopyFiber (pushoutFunctor C Y.projection) X →
      HomotopyFiber (pushoutFunctor C F.projection) E := by
  let f : B' ⟶ B := Classical.choose hz
  have hf := Classical.choose_spec hz
  let pX : PathDataIso (pushout f X) E := Classical.choice hf.1
  let pY : PathDataIso Y (pullback f F) := Classical.choice hf.2
  let φ : Y.middle ⟶ F.middle := pY.iso.hom ≫ pullbackFst f F
  have hφ : φ ≫ F.projection = Y.projection ≫ f := by
    dsimp [φ]
    rw [Category.assoc, pullbackFst_projection, ← Category.assoc, pY.comm_right]
  intro gFib
  refine ⟨pushout φ gFib.obj, ?_⟩
  exact (pushoutCompIso φ F.projection gFib.obj).symm ≪≫
    pushoutCongrIso hφ gFib.obj ≪≫
    pushoutCompIso Y.projection f gFib.obj ≪≫
    (pushoutFunctor C f).mapIso gFib.iso ≪≫
    pX.toCatIso

/-- Induced map between pullback homotopy fibres arising from a generating zig-zag `ESZig`
between two-step splices `Y ⊙ X` and `F ⊙ E`. -/
noncomputable def lem53PrelimPullbackFiber {C B' B A : AddCommGrpCat.{u}}
    {Y : AbSES B' A} {X : AbSES C B'} {F : AbSES B A} {E : AbSES C B}
    (hz : ESZig (n := 2) (splice Y X) (splice F E)) :
    HomotopyFiber (pullbackFunctor E.inclusion A) F →
      HomotopyFiber (pullbackFunctor X.inclusion A) Y := by
  let f : B' ⟶ B := Classical.choose hz
  have hf := Classical.choose_spec hz
  let pX : PathDataIso (pushout f X) E := Classical.choice hf.1
  let pY : PathDataIso Y (pullback f F) := Classical.choice hf.2
  let θ : X.middle ⟶ E.middle := pushoutInr f X ≫ pX.iso.hom
  have hθ : X.inclusion ≫ θ = f ≫ E.inclusion := by
    dsimp [θ]
    rw [← Category.assoc, pushoutInr_inclusion, Category.assoc, pX.comm_left]
  intro hFib
  refine ⟨pullback θ hFib.obj, ?_⟩
  exact (pullbackCompIso X.inclusion θ hFib.obj).symm ≪≫
    pullbackCongrIso hθ hFib.obj ≪≫
    pullbackCompIso f E.inclusion hFib.obj ≪≫
    (pullbackFunctor f A).mapIso hFib.iso ≪≫
    pY.inv.toCatIso

/-- Combined transport of pushout and pullback homotopy fibres along a generating zig-zag
`ESZig` between two-step splices `Y ⊙ X` and `F ⊙ E`. -/
noncomputable def lem53Prelim {C B' B A : AddCommGrpCat.{u}}
    {Y : AbSES B' A} {X : AbSES C B'} {F : AbSES B A} {E : AbSES C B}
    (hz : ESZig (n := 2) (splice Y X) (splice F E)) :
    PProd
      (HomotopyFiber (pushoutFunctor C Y.projection) X →
        HomotopyFiber (pushoutFunctor C F.projection) E)
      (HomotopyFiber (pullbackFunctor E.inclusion A) F →
        HomotopyFiber (pullbackFunctor X.inclusion A) Y) :=
  ⟨lem53PrelimPushoutFiber hz, lem53PrelimPullbackFiber hz⟩

private noncomputable def lem53PushoutOfPullback {C B A : AddCommGrpCat.{u}}
    (F : AbSES B A) (E : AbSES C B) (h : HomotopyFiber (pullbackFunctor E.inclusion A) F) :
    HomotopyFiber (pushoutFunctor C F.projection) E := by
  let H : AbSES E.middle A := h.obj
  let φ : pullback E.inclusion H ≅ F := h.iso
  let G : AbSES C F.middle :=
    { middle := H.middle
      inclusion := φ.inv.iso.hom ≫ pullbackFst E.inclusion H
      projection := H.projection ≫ E.projection
      inclusion_injective := fun f₁ f₂ hf ↦ by
        have h1 : pullbackFst E.inclusion H (φ.inv.iso.hom f₁) =
            pullbackFst E.inclusion H (φ.inv.iso.hom f₂) := hf
        have h2 : φ.inv.iso.hom f₁ = φ.inv.iso.hom f₂ :=
          pullbackFst_injective E.inclusion E.inclusion_injective H h1
        have h3 := congrArg φ.hom.iso.hom h2
        have hinv : φ.inv.iso.hom ≫ φ.hom.iso.hom = 𝟙 F.middle :=
          congrArg (fun p : PathDataIso F F ↦ p.iso.hom) φ.inv_hom_id
        simpa [← AddCommGrpCat.comp_apply, hinv] using h3
      projection_surjective := fun c ↦ by
        obtain ⟨e, he⟩ := E.projection_surjective c
        obtain ⟨x, hx⟩ := H.projection_surjective e
        refine ⟨x, ?_⟩
        change E.projection (H.projection x) = c
        rw [hx, he]
      range_inclusion_eq_ker_projection := by
        ext x
        simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
        constructor
        · rintro ⟨f, rfl⟩
          change (φ.inv.iso.hom ≫ pullbackFst E.inclusion H ≫ H.projection ≫ E.projection) f = 0
          rw [pullbackFst_projection_assoc, AbSES.inclusion_comp_projection, Limits.comp_zero,
            Limits.comp_zero]
          rfl
        · intro hx
          obtain ⟨b, hb⟩ := (E.exists_inclusion_eq_iff (H.projection x)).mpr hx
          let y : (pullback E.inclusion H).middle := ⟨(x, b), hb.symm⟩
          refine ⟨φ.hom.iso.hom y, ?_⟩
          have hinv : φ.inv.iso.hom (φ.hom.iso.hom y) = y := by
            have hid : φ.hom.iso.hom ≫ φ.inv.iso.hom = 𝟙 (pullback E.inclusion H).middle :=
              congrArg (fun p : PathDataIso _ _ ↦ p.iso.hom) φ.hom_inv_id
            exact congrArg (fun k : (pullback E.inclusion H).middle ⟶
              (pullback E.inclusion H).middle ↦ k y) hid
          change pullbackFst E.inclusion H (φ.inv.iso.hom (φ.hom.iso.hom y)) = x
          rw [hinv]
          rfl }
  have hleft : G.inclusion ≫ H.projection = F.projection ≫ E.inclusion := by
    dsimp [G]
    rw [Category.assoc, pullbackFst_projection, ← Category.assoc, φ.inv.comm_right]
  exact ⟨G, (pushoutCharacterisationIso H.projection hleft rfl :
    (pushoutFunctor C F.projection).obj G ≅ E)⟩

private noncomputable def lem53PullbackOfPushout {C B A : AddCommGrpCat.{u}}
    (F : AbSES B A) (E : AbSES C B) (g : HomotopyFiber (pushoutFunctor C F.projection) E) :
    HomotopyFiber (pullbackFunctor E.inclusion A) F := by
  let G : AbSES C F.middle := g.obj
  let ψ : pushout F.projection G ≅ E := g.iso
  let H : AbSES E.middle A :=
    { middle := G.middle
      inclusion := F.inclusion ≫ G.inclusion
      projection := pushoutInr F.projection G ≫ ψ.hom.iso.hom
      inclusion_injective := fun a₁ a₂ ha ↦
        F.inclusion_injective (G.inclusion_injective ha)
      projection_surjective := fun e ↦ by
        obtain ⟨⟨b, x⟩, hbx⟩ := QuotientAddGroup.mk_surjective (ψ.inv.iso.hom e)
        obtain ⟨f, hf⟩ := F.projection_surjective b
        refine ⟨x + G.inclusion f, ?_⟩
        have hq : pushoutInr F.projection G (x + G.inclusion f) = ψ.inv.iso.hom e := by
          rw [map_add, pushoutInr_apply]
          have hincl :
              pushoutInr F.projection G (G.inclusion f) =
                (pushout F.projection G).inclusion (F.projection f) :=
            congrArg (fun k : F.middle ⟶ (pushout F.projection G).middle ↦ k f)
              (pushoutInr_inclusion F.projection G)
          rw [hincl, hf, pushout_inclusion_apply, ← hbx]
          change (QuotientAddGroup.mk' (pushoutRelSubgroup F.projection G)) ((0 : B), x) +
              (QuotientAddGroup.mk' (pushoutRelSubgroup F.projection G)) (b, (0 : G.middle)) =
            (QuotientAddGroup.mk' (pushoutRelSubgroup F.projection G)) (b, x)
          rw [← map_add]
          congr 1
          ext <;> simp
        change ψ.hom.iso.hom (pushoutInr F.projection G (x + G.inclusion f)) = e
        rw [hq]
        have hid : ψ.inv.iso.hom ≫ ψ.hom.iso.hom = 𝟙 E.middle :=
          congrArg (fun p : PathDataIso E E ↦ p.iso.hom) ψ.inv_hom_id
        exact congrArg (fun k : E.middle ⟶ E.middle ↦ k e) hid
      range_inclusion_eq_ker_projection := by
        ext x
        simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
        constructor
        · rintro ⟨a, rfl⟩
          change (F.inclusion ≫ G.inclusion ≫ pushoutInr F.projection G ≫ ψ.hom.iso.hom) a = 0
          rw [pushoutInr_inclusion_assoc, ← Category.assoc F.inclusion,
            AbSES.inclusion_comp_projection, Limits.zero_comp]
          rfl
        · intro hx
          have hq0 : pushoutInr F.projection G x = 0 := by
            have hid : ψ.hom.iso.hom ≫ ψ.inv.iso.hom = 𝟙 (pushout F.projection G).middle :=
              congrArg (fun p : PathDataIso _ _ ↦ p.iso.hom) ψ.hom_inv_id
            have h1 := congrArg ψ.inv.iso.hom hx
            rw [map_zero] at h1
            exact (congrArg (fun k : (pushout F.projection G).middle ⟶
              (pushout F.projection G).middle ↦ k (pushoutInr F.projection G x))
              hid).symm.trans h1
          obtain ⟨f, hf⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq0
          have hf_proj : F.projection f = 0 := congrArg Prod.fst hf
          have hf_incl : -G.inclusion f = x := congrArg Prod.snd hf
          have hneg_proj : F.projection (-f) = 0 := by
            rw [map_neg, hf_proj, neg_zero]
          obtain ⟨a, ha⟩ := (F.exists_inclusion_eq_iff (-f)).mpr hneg_proj
          refine ⟨a, ?_⟩
          change G.inclusion (F.inclusion a) = x
          rw [ha, map_neg, hf_incl] }
  have hright : G.inclusion ≫ H.projection = F.projection ≫ E.inclusion := by
    dsimp [H]
    rw [pushoutInr_inclusion_assoc, ψ.hom.comm_left]
  exact ⟨H, (pullbackCharacterisationIso G.inclusion rfl hright :
    F ≅ (pullbackFunctor E.inclusion A).obj H).symm⟩

/-- Equivalence between nonemptiness of the pullback homotopy fibre `HomotopyFiber (i^*) F` and
nonemptiness of the pushout homotopy fibre `HomotopyFiber (q_*) E` for composable short exact
sequences `F` and `E`. -/
theorem lem53_pullbackFiber_iff_pushoutFiber {C B A : AddCommGrpCat.{u}}
    (F : AbSES B A) (E : AbSES C B) :
    Nonempty (HomotopyFiber (pullbackFunctor E.inclusion A) F) ↔
      Nonempty (HomotopyFiber (pushoutFunctor C F.projection) E) :=
  ⟨fun ⟨h⟩ ↦ ⟨lem53PushoutOfPullback F E h⟩, fun ⟨g⟩ ↦ ⟨lem53PullbackOfPushout F E g⟩⟩

private theorem lem53_of_esEqrel {C A : AddCommGrpCat.{u}} {S₁ S₂ : ES 2 C A}
    (h : ESEqrel 2 C A S₁ S₂) :
    Nonempty (HomotopyFiber (pullbackFunctor S₁.2.2.inclusion A) S₁.2.1) ↔
      Nonempty (HomotopyFiber (pullbackFunctor S₂.2.2.inclusion A) S₂.2.1) := by
  induction h with
  | @rel X Y hxy =>
    rcases X with ⟨M₁, Y₁, X₁⟩
    rcases Y with ⟨M₂, Y₂, X₂⟩
    constructor
    · intro h1
      have h2 := (lem53_pullbackFiber_iff_pushoutFiber Y₁ X₁).mp h1
      obtain ⟨g⟩ := h2
      exact (lem53_pullbackFiber_iff_pushoutFiber Y₂ X₂).mpr ⟨lem53PrelimPushoutFiber hxy g⟩
    · rintro ⟨h2⟩
      exact ⟨lem53PrelimPullbackFiber hxy h2⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Three-way equivalence between nonemptiness of the pullback homotopy fibre, nonemptiness of
the pushout homotopy fibre, and zig-zag triviality of the two-step splice `F ⊙ E`. -/
theorem lem53_tfae {C B A : AddCommGrpCat.{u}} (F : AbSES B A) (E : AbSES C B) :
    List.TFAE [Nonempty (HomotopyFiber (pullbackFunctor E.inclusion A) F),
      Nonempty (HomotopyFiber (pushoutFunctor C F.projection) E),
      ESEqrel 2 C A (ES.trivial 2 C A) (splice F E)] := by
  tfae_have 1 ↔ 2 := lem53_pullbackFiber_iff_pushoutFiber F E
  tfae_have 2 → 3 := by
    rintro ⟨G, ψ⟩
    have h1 : ESEqrel 2 C A (ES.trivial 2 C A) (splice (ES.trivial 1 F.middle A) G) :=
      esEqrel_splice_trivial_left G
    have hpull : ESEqrel 1 F.middle A (ES.trivial 1 F.middle A) (pullback F.projection F) :=
      pullback_self_projection_esEqrel_trivial F
    obtain ⟨pF⟩ : Nonempty (PathDataIso (ES.trivial 1 F.middle A) (pullback F.projection F)) :=
      Ext1.mk_eq_mk_iff.mp (ext1_mk_eq_of_esEqrel hpull)
    have hzig : ESZig (n := 2) (splice (ES.trivial 1 F.middle A) G) (splice F E) :=
      ⟨F.projection, ⟨ψ.hom⟩, ⟨pF⟩⟩
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ hzig)
  tfae_have 3 → 1 := by
    intro h
    let Z := AddCommGrpCat.of PUnit.{u + 1}
    let E₀ := AbSES.trivial C Z
    let F₀ := AbSES.trivial Z A
    have hbase : Nonempty (HomotopyFiber (pullbackFunctor E₀.inclusion A) F₀) :=
      ⟨⟨AbSES.trivial E₀.middle A, pullbackTrivialIso E₀.inclusion A⟩⟩
    exact (lem53_of_esEqrel h).mp hbase
  tfae_finish

end MacLaneDegreeTwo

section TypeIIFamily

/-- Mac Lane's type-II family predicate asserting that `F : ES (n + 1) B A` pulls back to a
zig-zag trivial sequence along a homomorphism `α : B' ⟶ B` whose pushout carries `E : AbSES C B`
in its homotopy fibre. -/
def ESIIFamily {n : ℕ} {C B A : AddCommGrpCat.{u}} (F : ES (n + 1) B A) (E : AbSES C B) : Prop :=
  ∃ (B' : AddCommGrpCat.{u}) (α : B' ⟶ B),
    ESEqrel (n + 1) B' A (ES.trivial (n + 1) B' A) (esPullback α F) ∧
      Nonempty (HomotopyFiber (pushoutFunctor C α) E)

/-- Equivalence between nonemptiness of the pushout homotopy fibre `HomotopyFiber (q_*) E` and
`ESIIFamily (n := 0) F E` for composable short exact sequences `F` and `E`. -/
theorem lem54_pushoutFiber_iff_esIIFamily {C B A : AddCommGrpCat.{u}}
    (F : AbSES B A) (E : AbSES C B) :
    Nonempty (HomotopyFiber (pushoutFunctor C F.projection) E) ↔ ESIIFamily (n := 0) F E := by
  constructor
  · intro h
    exact ⟨F.middle, F.projection, pullback_self_projection_esEqrel_trivial F, h⟩
  · rintro ⟨B', α, hpull, ⟨G, ψ⟩⟩
    have hpull' : ESEqrel 1 B' A (abSESPointedGroupoid B' A).pt (pullback α F) := hpull
    have hsp : (pullback α F).Splits :=
      (Ext1.mk_eq_pt_iff_splits _).mp (ext1_mk_eq_of_esEqrel hpull').symm
    obtain ⟨s, hs⟩ := hsp
    let φ : B' ⟶ F.middle := s ≫ pullbackFst α F
    have hφ : φ ≫ F.projection = α := by
      dsimp [φ]
      rw [Category.assoc, pullbackFst_projection, ← Category.assoc, hs, Category.id_comp]
    refine ⟨⟨pushout φ G, ?_⟩⟩
    exact (pushoutCompIso φ F.projection G).symm ≪≫
      pushoutCongrIso hφ G ≪≫
      ψ

end TypeIIFamily

section HigherMacLane

/-- The relation fibre of `g : B' ⟶ B` over `F : ES n B' A` with respect to the zig-zag
equivalence relation `ESEqrel`. -/
def RFiber {n : ℕ} {B' B A : AddCommGrpCat.{u}} (g : B' ⟶ B) (F : ES n B' A) : Type (u + 1) :=
  { H : ES n B A // ESEqrel n B' A (esPullback g H) F }

private theorem nonempty_rfiber_one_iff_homotopyFiber {B' B A : AddCommGrpCat.{u}}
    (g : B' ⟶ B) (F : AbSES B' A) :
    Nonempty (RFiber (n := 1) g F) ↔ Nonempty (HomotopyFiber (pullbackFunctor g A) F) := by
  constructor
  · rintro ⟨⟨H, hH⟩⟩
    obtain ⟨p⟩ := Ext1.mk_eq_mk_iff.mp (ext1_mk_eq_of_esEqrel hH)
    exact ⟨⟨H, p.toCatIso⟩⟩
  · rintro ⟨⟨H, φ⟩⟩
    exact ⟨⟨H, Relation.EqvGen.rel _ _ ⟨φ.hom⟩⟩⟩

/-- Induced map on relation fibres arising from a generating zig-zag `ESZig` between higher
splices `Y ⊙ X` and `F ⊙ E`. -/
noncomputable def lem55PrelimRFiber {m : ℕ} {C B' B A : AddCommGrpCat.{u}}
    {Y : ES (m + 1) B' A} {F : ES (m + 1) B A} {X : AbSES C B'} {E : AbSES C B}
    (hz : ESZig (n := m + 2) (splice Y X) (splice F E)) :
    RFiber E.inclusion F → RFiber X.inclusion Y := by
  let f : B' ⟶ B := Classical.choose hz
  have hf := Classical.choose_spec hz
  let pX : PathDataIso (pushout f X) E := Classical.choice hf.1
  have hYF : ESZig Y (esPullback f F) := hf.2
  let θ : X.middle ⟶ E.middle := pushoutInr f X ≫ pX.iso.hom
  have hθ : X.inclusion ≫ θ = f ≫ E.inclusion := by
    dsimp [θ]
    rw [← Category.assoc, pushoutInr_inclusion, Category.assoc, pX.comm_left]
  rintro ⟨H, hH⟩
  refine ⟨esPullback θ H, ?_⟩
  have h1 : ESEqrel (m + 1) B' A (esPullback X.inclusion (esPullback θ H))
      (esPullback (X.inclusion ≫ θ) H) :=
    Relation.EqvGen.symm _ _ (esPullback_comp_esEqrel X.inclusion θ H)
  have h2 : ESEqrel (m + 1) B' A (esPullback (X.inclusion ≫ θ) H)
      (esPullback f (esPullback E.inclusion H)) := by
    rw [hθ]
    exact esPullback_comp_esEqrel f E.inclusion H
  have h3 : ESEqrel (m + 1) B' A (esPullback f (esPullback E.inclusion H)) (esPullback f F) :=
    esPullback_esEqrel f hH
  have h4 : ESEqrel (m + 1) B' A (esPullback f F) Y :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hYF)
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4))

/-- Induced implication on type-II families arising from a generating zig-zag `ESZig` between
higher splices `Y ⊙ X` and `F ⊙ E`. -/
theorem lem55PrelimESIIFamily {m : ℕ} {C B' B A : AddCommGrpCat.{u}}
    {Y : ES (m + 1) B' A} {F : ES (m + 1) B A} {X : AbSES C B'} {E : AbSES C B}
    (hz : ESZig (n := m + 2) (splice Y X) (splice F E)) :
    ESIIFamily Y X → ESIIFamily F E := by
  obtain ⟨f, ⟨pX⟩, hYF⟩ := hz
  rintro ⟨B'', α, htriv, ⟨G, ψ⟩⟩
  refine ⟨B'', α ≫ f, ?_, ?_⟩
  · have h1 : ESEqrel (m + 1) B'' A (esPullback α Y) (esPullback α (esPullback f F)) :=
      esPullback_esEqrel α (Relation.EqvGen.rel _ _ hYF)
    have h2 : ESEqrel (m + 1) B'' A (esPullback α (esPullback f F)) (esPullback (α ≫ f) F) :=
      Relation.EqvGen.symm _ _ (esPullback_comp_esEqrel α f F)
    exact Relation.EqvGen.trans _ _ _ htriv (Relation.EqvGen.trans _ _ _ h1 h2)
  · refine ⟨⟨G, ?_⟩⟩
    exact pushoutCompIso α f G ≪≫ (pushoutFunctor C f).mapIso ψ ≪≫ pX.toCatIso

/-- Combined transport of relation fibres and type-II families along a generating zig-zag
`ESZig` between higher splices. -/
noncomputable def lem55Prelim {m : ℕ} {C B' B A : AddCommGrpCat.{u}}
    {Y : ES (m + 1) B' A} {F : ES (m + 1) B A} {X : AbSES C B'} {E : AbSES C B}
    (hz : ESZig (n := m + 2) (splice Y X) (splice F E)) :
    PProd (RFiber E.inclusion F → RFiber X.inclusion Y) (ESIIFamily Y X → ESIIFamily F E) :=
  ⟨lem55PrelimRFiber hz, lem55PrelimESIIFamily hz⟩

private theorem lem55_step_mp {m : ℕ} {C B A : AddCommGrpCat.{u}}
    (F : ES (m + 2) B A) (E : AbSES C B) (h : Nonempty (RFiber E.inclusion F)) :
    ESIIFamily (n := m + 1) F E := by
  rcases F with ⟨M, F₁, F₀⟩
  obtain ⟨⟨H, hH⟩⟩ := h
  rcases H with ⟨N, H₁, H₀⟩
  let P := pullback E.inclusion H₀
  let B' := P.middle
  let α : B' ⟶ B := P.projection
  refine ⟨B', α, ?_, ?_⟩
  · have h1 : ESEqrel (m + 2) B' A (esPullback α ⟨M, F₁, F₀⟩)
        (esPullback α ⟨N, H₁, P⟩) :=
      esPullback_esEqrel α hH.symm
    have hsp : (pullback α P).Splits := pullback_self_projection_splits P
    obtain ⟨pP⟩ : Nonempty (PathDataIso (pullback α P) (AbSES.trivial B' N)) :=
      Ext1.mk_eq_mk_iff.mp ((Ext1.mk_eq_pt_iff_splits _).mpr hsp)
    have h2 : ESZig (n := m + 2) (esPullback α ⟨N, H₁, P⟩) (splice H₁ (AbSES.trivial B' N)) :=
      ⟨𝟙 N, ⟨(pushoutIdIso (pullback α P)).hom.comp pP⟩, esPullback_id_esZig H₁⟩
    have h3 : ESEqrel (m + 2) B' A (ES.trivial (m + 2) B' A) (splice H₁ (AbSES.trivial B' N)) :=
      esEqrel_splice_trivial_right H₁
    exact Relation.EqvGen.trans _ _ _ h3
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)))
  · let G : AbSES C B' :=
      { middle := H₀.middle
        inclusion := pullbackFst E.inclusion H₀
        projection := H₀.projection ≫ E.projection
        inclusion_injective := pullbackFst_injective E.inclusion E.inclusion_injective H₀
        projection_surjective := fun c ↦ by
          obtain ⟨e, he⟩ := E.projection_surjective c
          obtain ⟨x, hx⟩ := H₀.projection_surjective e
          refine ⟨x, ?_⟩
          change E.projection (H₀.projection x) = c
          rw [hx, he]
        range_inclusion_eq_ker_projection := by
          ext x
          simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
          constructor
          · rintro ⟨w, rfl⟩
            change (pullbackFst E.inclusion H₀ ≫ H₀.projection ≫ E.projection) w = 0
            rw [pullbackFst_projection_assoc, AbSES.inclusion_comp_projection, Limits.comp_zero]
            rfl
          · intro hx
            obtain ⟨b, hb⟩ := (E.exists_inclusion_eq_iff (H₀.projection x)).mpr hx
            exact ⟨⟨(x, b), hb.symm⟩, rfl⟩ }
    exact ⟨⟨G,
      pushoutCharacterisationIso H₀.projection (pullbackFst_projection E.inclusion H₀) rfl⟩⟩

private def lem55StepRelSubgroup {C B' B M : AddCommGrpCat.{u}}
    {α : B' ⟶ B} {G : AbSES C B'} {E : AbSES C B} (ψ : pushout α G ≅ E)
    (F₀ : AbSES B M) : AddSubgroup (F₀.middle × G.middle × E.middle) where
  carrier := { t : F₀.middle × G.middle × E.middle |
    E.inclusion (F₀.projection t.1) = (pushoutInr α G ≫ ψ.hom.iso.hom) t.2.1 - t.2.2 }
  zero_mem' := by
    change E.inclusion (F₀.projection 0) = (pushoutInr α G ≫ ψ.hom.iso.hom) 0 - 0
    rw [map_zero, map_zero, map_zero, sub_zero]
  add_mem' {t₁ t₂} ht₁ ht₂ := by
    change E.inclusion (F₀.projection (t₁.1 + t₂.1)) =
      (pushoutInr α G ≫ ψ.hom.iso.hom) (t₁.2.1 + t₂.2.1) - (t₁.2.2 + t₂.2.2)
    have h1 : E.inclusion (F₀.projection t₁.1) =
        (pushoutInr α G ≫ ψ.hom.iso.hom) t₁.2.1 - t₁.2.2 := ht₁
    have h2 : E.inclusion (F₀.projection t₂.1) =
        (pushoutInr α G ≫ ψ.hom.iso.hom) t₂.2.1 - t₂.2.2 := ht₂
    simp only [map_add, h1, h2]
    abel
  neg_mem' {t} ht := by
    change E.inclusion (F₀.projection (-t.1)) =
      (pushoutInr α G ≫ ψ.hom.iso.hom) (-t.2.1) - (-t.2.2)
    have h1 : E.inclusion (F₀.projection t.1) =
        (pushoutInr α G ≫ ψ.hom.iso.hom) t.2.1 - t.2.2 := ht
    simp only [map_neg, h1]
    abel

private def lem55StepExtension {C B' B M : AddCommGrpCat.{u}}
    {α : B' ⟶ B} {G : AbSES C B'} {E : AbSES C B} (ψ : pushout α G ≅ E)
    (F₀ : AbSES B M) : AbSES E.middle (pullback α F₀).middle where
  middle := AddCommGrpCat.of (lem55StepRelSubgroup ψ F₀)
  inclusion := AddCommGrpCat.ofHom
    { toFun := fun w ↦ ⟨(w.1.1, G.inclusion w.1.2, 0), by
        change E.inclusion (F₀.projection w.1.1) =
          (pushoutInr α G ≫ ψ.hom.iso.hom) (G.inclusion w.1.2) - 0
        have hcomm : G.inclusion ≫ pushoutInr α G ≫ ψ.hom.iso.hom = α ≫ E.inclusion := by
          rw [pushoutInr_inclusion_assoc, ψ.hom.comm_left]
        have h1 : (pushoutInr α G ≫ ψ.hom.iso.hom) (G.inclusion w.1.2) = E.inclusion (α w.1.2) :=
          congrArg (fun k : B' ⟶ E.middle ↦ k w.1.2) hcomm
        rw [w.2, h1, sub_zero]⟩
      map_zero' := Subtype.ext (Prod.ext rfl (Prod.ext (map_zero _) rfl))
      map_add' := fun w₁ w₂ ↦
        Subtype.ext (Prod.ext rfl (Prod.ext (map_add _ _ _) (add_zero 0).symm)) }
  projection := AddCommGrpCat.ofHom
    { toFun := fun t ↦ t.1.2.2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  inclusion_injective := fun w₁ w₂ h ↦ by
    have h1 : w₁.1.1 = w₂.1.1 := congrArg (fun t : lem55StepRelSubgroup ψ F₀ ↦ t.1.1) h
    have h2 : G.inclusion w₁.1.2 = G.inclusion w₂.1.2 :=
      congrArg (fun t : lem55StepRelSubgroup ψ F₀ ↦ t.1.2.1) h
    exact Subtype.ext (Prod.ext h1 (G.inclusion_injective h2))
  projection_surjective := fun e ↦ by
    have hpH_proj : (pushoutInr α G ≫ ψ.hom.iso.hom) ≫ E.projection = G.projection := by
      rw [Category.assoc, ψ.hom.comm_right, pushoutInr_projection]
    obtain ⟨g, hg⟩ := G.projection_surjective (E.projection e)
    have hdiff : E.projection ((pushoutInr α G ≫ ψ.hom.iso.hom) g - e) = 0 := by
      rw [map_sub]
      have h1 : E.projection ((pushoutInr α G ≫ ψ.hom.iso.hom) g) = G.projection g :=
        congrArg (fun k : G.middle ⟶ C ↦ k g) hpH_proj
      rw [h1, hg, sub_self]
    obtain ⟨b, hb⟩ := (E.exists_inclusion_eq_iff _).mpr hdiff
    obtain ⟨x, hx⟩ := F₀.projection_surjective b
    refine ⟨⟨(x, g, e), ?_⟩, rfl⟩
    change E.inclusion (F₀.projection x) = (pushoutInr α G ≫ ψ.hom.iso.hom) g - e
    rw [hx, hb]
  range_inclusion_eq_ker_projection := by
    ext t
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range, AddMonoidHom.mem_ker,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro he
      have ht : E.inclusion (F₀.projection t.1.1) = (pushoutInr α G ≫ ψ.hom.iso.hom) t.1.2.1 := by
        have h0 : E.inclusion (F₀.projection t.1.1) =
            (pushoutInr α G ≫ ψ.hom.iso.hom) t.1.2.1 - t.1.2.2 := t.2
        rw [he, sub_zero] at h0
        exact h0
      have hpH_proj : (pushoutInr α G ≫ ψ.hom.iso.hom) ≫ E.projection = G.projection := by
        rw [Category.assoc, ψ.hom.comm_right, pushoutInr_projection]
      have hg0 : G.projection t.1.2.1 = 0 := by
        have h1 := congrArg E.projection ht
        rw [E.projection_inclusion] at h1
        have h2 : E.projection ((pushoutInr α G ≫ ψ.hom.iso.hom) t.1.2.1) = G.projection t.1.2.1 :=
          congrArg (fun k : G.middle ⟶ C ↦ k t.1.2.1) hpH_proj
        rw [h2] at h1
        exact h1.symm
      obtain ⟨b', hb'⟩ := (G.exists_inclusion_eq_iff t.1.2.1).mpr hg0
      have hcomm : G.inclusion ≫ pushoutInr α G ≫ ψ.hom.iso.hom = α ≫ E.inclusion := by
        rw [pushoutInr_inclusion_assoc, ψ.hom.comm_left]
      have hxb' : F₀.projection t.1.1 = α b' := by
        apply E.inclusion_injective
        rw [ht, ← hb']
        exact congrArg (fun k : B' ⟶ E.middle ↦ k b') hcomm
      refine ⟨⟨(t.1.1, b'), hxb'⟩, Subtype.ext ?_⟩
      ext
      · rfl
      · exact hb'
      · exact he.symm

private def lem55StepPhi {C B' B M : AddCommGrpCat.{u}}
    {α : B' ⟶ B} {G : AbSES C B'} {E : AbSES C B} (ψ : pushout α G ≅ E)
    (F₀ : AbSES B M) :
    F₀.middle ⟶ (pullback E.inclusion (lem55StepExtension ψ F₀)).middle :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨(⟨(x, 0, -E.inclusion (F₀.projection x)), by
          change E.inclusion (F₀.projection x) =
            (pushoutInr α G ≫ ψ.hom.iso.hom) 0 - (-E.inclusion (F₀.projection x))
          rw [map_zero, zero_sub, neg_neg]⟩, -F₀.projection x), by
        change -E.inclusion (F₀.projection x) = E.inclusion (-F₀.projection x)
        exact (map_neg E.inclusion.hom _).symm⟩
      map_zero' := by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · change -E.inclusion (F₀.projection 0) = 0
              simp
        · change -F₀.projection 0 = 0
          simp
      map_add' := fun x₁ x₂ ↦ by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          ext
          · rfl
          · exact (add_zero 0).symm
          · change -E.inclusion (F₀.projection (x₁ + x₂)) =
              -E.inclusion (F₀.projection x₁) + -E.inclusion (F₀.projection x₂)
            rw [map_add, map_add, neg_add]
        · change -F₀.projection (x₁ + x₂) = -F₀.projection x₁ + -F₀.projection x₂
          rw [map_add, neg_add] }

private theorem lem55_step_mpr {m : ℕ}
    (ih : ∀ {C' B' A' : AddCommGrpCat.{u}} (F₀ : ES (m + 1) B' A') (E₀ : AbSES C' B'),
      List.TFAE [Nonempty (RFiber E₀.inclusion F₀),
        ESIIFamily (n := m) F₀ E₀,
        ESEqrel (m + 2) C' A' (ES.trivial (m + 2) C' A') (splice F₀ E₀)])
    {C B A : AddCommGrpCat.{u}} (F : ES (m + 2) B A) (E : AbSES C B)
    (h : ESIIFamily (n := m + 1) F E) :
    Nonempty (RFiber E.inclusion F) := by
  rcases F with ⟨M, F₁, F₀⟩
  obtain ⟨B', α, htriv, ⟨G, ψ⟩⟩ := h
  let P := pullback α F₀
  have htriv' : ESEqrel (m + 2) B' A (ES.trivial (m + 2) B' A) (splice F₁ P) := htriv
  obtain ⟨⟨K₁, hK₁⟩⟩ : Nonempty (RFiber P.inclusion F₁) :=
    ((ih F₁ P).out 1 3).mpr htriv'
  let H₀base := lem55StepExtension ψ F₀
  let H₀ := pullback (-𝟙 E.middle) H₀base
  let Φ := lem55StepPhi ψ F₀
  have hΦ_left : P.inclusion ≫ (pullback E.inclusion H₀base).inclusion = F₀.inclusion ≫ Φ := by
    ext m₀
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · change (G.inclusion 0 : G.middle) = 0
          exact map_zero G.inclusion.hom
        · change (0 : E.middle) = -E.inclusion (F₀.projection (F₀.inclusion m₀))
          rw [F₀.projection_inclusion, map_zero, neg_zero]
    · change (0 : B) = -F₀.projection (F₀.inclusion m₀)
      rw [F₀.projection_inclusion, neg_zero]
  have hΦ_right : Φ ≫ (pullback E.inclusion H₀base).projection = F₀.projection ≫ (-𝟙 B) := by
    ext x
    rfl
  let iso1 : pushout P.inclusion F₀ ≅ pullback (-𝟙 B) (pullback E.inclusion H₀base) :=
    pushoutPullbackIsoOfSquare Φ hΦ_left.symm hΦ_right
  have hneg_comm : E.inclusion ≫ (-𝟙 E.middle) = (-𝟙 B) ≫ E.inclusion := by
    ext b
    exact (map_neg E.inclusion.hom b).symm
  let iso2 : pullback E.inclusion H₀ ≅ pushout P.inclusion F₀ :=
    (pullbackCompIso E.inclusion (-𝟙 E.middle) H₀base).symm ≪≫
      pullbackCongrIso hneg_comm H₀base ≪≫
      pullbackCompIso (-𝟙 B) E.inclusion H₀base ≪≫
      iso1.symm
  have hrel : ESEqrel (m + 2) B A ⟨M, F₁, F₀⟩ ⟨P.middle, K₁, pullback E.inclusion H₀⟩ :=
    esEqrel_of_esEqrel_pullback P.inclusion ⟨iso2.symm.hom⟩ hK₁.symm
  exact ⟨⟨⟨P.middle, K₁, H₀⟩, hrel.symm⟩⟩

/-- Inductive step for Mac Lane's splice-triviality characterization: if the three conditions
agree in degree `m + 1`, then nonemptiness of the relation fibre `RFiber E.inclusion F` is
equivalent to `ESIIFamily F E` in degree `m + 2`. -/
theorem lem55_step {m : ℕ}
    (ih : ∀ {C' B' A' : AddCommGrpCat.{u}} (F₀ : ES (m + 1) B' A') (E₀ : AbSES C' B'),
      List.TFAE [Nonempty (RFiber E₀.inclusion F₀),
        ESIIFamily (n := m) F₀ E₀,
        ESEqrel (m + 2) C' A' (ES.trivial (m + 2) C' A') (splice F₀ E₀)])
    {C B A : AddCommGrpCat.{u}} (F : ES (m + 2) B A) (E : AbSES C B) :
    Nonempty (RFiber E.inclusion F) ↔ ESIIFamily (n := m + 1) F E :=
  ⟨lem55_step_mp F E, lem55_step_mpr ih F E⟩

private theorem lem55_of_esEqrel {m : ℕ}
    (ih : ∀ {C' B' A' : AddCommGrpCat.{u}} (F₀ : ES (m + 1) B' A') (E₀ : AbSES C' B'),
      List.TFAE [Nonempty (RFiber E₀.inclusion F₀),
        ESIIFamily (n := m) F₀ E₀,
        ESEqrel (m + 2) C' A' (ES.trivial (m + 2) C' A') (splice F₀ E₀)])
    {C A : AddCommGrpCat.{u}} {S₁ S₂ : ES (m + 3) C A} (h : ESEqrel (m + 3) C A S₁ S₂) :
    Nonempty (RFiber S₁.2.2.inclusion S₁.2.1) ↔
      Nonempty (RFiber S₂.2.2.inclusion S₂.2.1) := by
  induction h with
  | @rel X Y hxy =>
    rcases X with ⟨M₁, Y₁, X₁⟩
    rcases Y with ⟨M₂, Y₂, X₂⟩
    constructor
    · intro h1
      have h2 := (lem55_step ih Y₁ X₁).mp h1
      exact (lem55_step ih Y₂ X₂).mpr (lem55PrelimESIIFamily hxy h2)
    · rintro ⟨h2⟩
      exact ⟨lem55PrelimRFiber hxy h2⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih' => exact ih'.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Mac Lane's higher splice-triviality equivalence: for `F : ES (m + 1) B A` and
`E : AbSES C B`, nonemptiness of the relation fibre `RFiber E.inclusion F`, the type-II family
condition `ESIIFamily F E`, and zig-zag triviality of `F ⊙ E` are equivalent. -/
theorem lem55_tfae (m : ℕ) {C B A : AddCommGrpCat.{u}}
    (F : ES (m + 1) B A) (E : AbSES C B) :
    List.TFAE [Nonempty (RFiber E.inclusion F),
      ESIIFamily (n := m) F E,
      ESEqrel (m + 2) C A (ES.trivial (m + 2) C A) (splice F E)] := by
  induction m generalizing C B A with
  | zero =>
    have hbase := lem53_tfae F E
    tfae_have 1 ↔ 2 :=
      (nonempty_rfiber_one_iff_homotopyFiber E.inclusion F).trans
        ((hbase.out 1 2).trans (lem54_pushoutFiber_iff_esIIFamily F E))
    tfae_have 2 ↔ 3 :=
      (lem54_pushoutFiber_iff_esIIFamily F E).symm.trans (hbase.out 2 3)
    tfae_finish
  | succ k ih =>
    tfae_have 1 ↔ 2 := lem55_step (@ih) F E
    tfae_have 2 → 3 := by
      rintro ⟨B', α, htriv, ⟨G, ψ⟩⟩
      have h1 : ESEqrel (k + 3) C A (ES.trivial (k + 3) C A) (splice (ES.trivial (k + 2) B' A) G) :=
        esEqrel_splice_trivial_left G
      have h2 : ESEqrel (k + 3) C A (splice (ES.trivial (k + 2) B' A) G)
          (splice (esPullback α F) G) :=
        splice_esEqrel_left htriv G
      have h3 : ESZig (n := k + 3) (splice (esPullback α F) G) (splice F E) :=
        ⟨α, ⟨ψ.hom⟩, esZig_refl (esPullback α F)⟩
      exact Relation.EqvGen.trans _ _ _ h1
        (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.rel _ _ h3))
    tfae_have 3 → 1 := by
      intro h
      let Z := AddCommGrpCat.of PUnit.{u + 1}
      let E₀ := AbSES.trivial C Z
      let F₀ := ES.trivial (k + 2) Z A
      have hbase : Nonempty (RFiber E₀.inclusion F₀) :=
        ⟨⟨ES.trivial (k + 2) E₀.middle A, esPullback_trivial_esEqrel (k + 2) E₀.inclusion A⟩⟩
      exact (lem55_of_esEqrel (@ih) h).mp hbase
    tfae_finish

end HigherMacLane

section LongExactSequence

private theorem precomp_projection_injective {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    Function.Injective (fun f : B ⟶ G ↦ E₀.projection ≫ f) := by
  intro f₁ f₂ h
  refine AddCommGrpCat.ext fun b ↦ ?_
  obtain ⟨e, rfl⟩ := E₀.projection_surjective b
  exact congrArg (fun k : E₀.middle ⟶ G ↦ k e) h

private theorem precomp_inclusion_eq_zero_iff {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (f : E₀.middle ⟶ G) :
    E₀.inclusion ≫ f = 0 ↔ ∃ h : B ⟶ G, E₀.projection ≫ h = f := by
  constructor
  · intro hf
    exact ⟨(CokernelCofork.IsColimit.desc' E₀.isColimitCokernelCofork f hf).1,
      (CokernelCofork.IsColimit.desc' E₀.isColimitCokernelCofork f hf).2⟩
  · rintro ⟨h, rfl⟩
    rw [← Category.assoc, AbSES.inclusion_comp_projection, Limits.zero_comp]

private theorem pushout_eq_pt_iff_exists_ext {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (φ : A ⟶ G) :
    Ext1.mk (pushout φ E₀) = Ext1.pt B G ↔ ∃ f : E₀.middle ⟶ G, E₀.inclusion ≫ f = φ := by
  rw [Ext1.mk_eq_pt_iff_splits, AbSES.splits_iff_exists_retraction]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨pushoutInr φ E₀ ≫ r, ?_⟩
    rw [← Category.assoc, pushoutInr_inclusion, Category.assoc, hr, Category.comp_id]
  · rintro ⟨f, hf⟩
    refine ⟨pushoutDesc (𝟙 G) f (by simp [hf]), ?_⟩
    exact pushout_inclusion_desc _ _ _

/-- Degree-`0` injectivity in the contravariant long exact sequence: pulling back along
`E₀.projection` is injective on `ExtN 0 B G → ExtN 0 E₀.middle G`. -/
theorem les_exact_deg0_proj_injective {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    Function.Injective (pullbackExtN (n := 0) (A := G) E₀.projection) := by
  intro x₁ x₂ hx
  obtain ⟨f₁, rfl⟩ := ExtN.exists_rep x₁
  obtain ⟨f₂, rfl⟩ := ExtN.exists_rep x₂
  have hx' : E₀.projection ≫ f₁.down = E₀.projection ≫ f₂.down :=
    congrArg (ExtN.ext0Equiv E₀.middle G) hx
  exact congrArg (ExtN.ext0Equiv B G).symm (precomp_projection_injective E₀ G hx')

/-- Degree-`0` exactness at `ExtN 0 E₀.middle G`: `pullbackExtN E₀.inclusion x = ExtN.pt 0 A G` if
and only if `x` lies in the image of `pullbackExtN E₀.projection`. -/
theorem les_exact_deg0_incl {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (x : ExtN 0 E₀.middle G) :
    pullbackExtN E₀.inclusion x = ExtN.pt 0 A G ↔
      ∃ y : ExtN 0 B G, pullbackExtN E₀.projection y = x := by
  obtain ⟨f, rfl⟩ := ExtN.exists_rep x
  have hiff : E₀.inclusion ≫ f.down = 0 ↔ ∃ h : B ⟶ G, E₀.projection ≫ h = f.down :=
    precomp_inclusion_eq_zero_iff E₀ G f.down
  constructor
  · intro hx
    have h0 : E₀.inclusion ≫ f.down = 0 := congrArg (ExtN.ext0Equiv A G) hx
    obtain ⟨h, hh⟩ := hiff.mp h0
    refine ⟨ExtN.mk (n := 0) (ULift.up h), ?_⟩
    exact congrArg (ExtN.ext0Equiv E₀.middle G).symm hh
  · rintro ⟨y, hy⟩
    rw [← hy]
    obtain ⟨h, rfl⟩ := ExtN.exists_rep y
    apply (ExtN.ext0Equiv A G).injective
    change E₀.inclusion ≫ E₀.projection ≫ h.down = 0
    rw [← Category.assoc, AbSES.inclusion_comp_projection, Limits.zero_comp]

/-- Exactness at the domain `ExtN n A G` of the connecting map `- ⊙ E₀` in all degrees `n : ℕ`. -/
theorem les_exact_at_connecting {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (n : ℕ) (x : ExtN n A G) :
    spliceExtN x (Ext1.mk E₀) = ExtN.pt (n + 1) B G ↔
      ∃ y : ExtN n E₀.middle G, pullbackExtN E₀.inclusion y = x := by
  cases n with
  | zero =>
    obtain ⟨φ, rfl⟩ := ExtN.exists_rep x
    have hconn := pushout_eq_pt_iff_exists_ext E₀ G φ.down
    constructor
    · intro hx
      have hx1 : Ext1.mk (pushout φ.down E₀) = Ext1.pt B G :=
        congrArg (ExtN.ext1Equiv B G) hx
      obtain ⟨f, hf⟩ := hconn.mp hx1
      refine ⟨ExtN.mk (n := 0) (ULift.up f), ?_⟩
      exact congrArg (ExtN.ext0Equiv A G).symm hf
    · rintro ⟨y, hy⟩
      obtain ⟨f, rfl⟩ := ExtN.exists_rep y
      have hf : E₀.inclusion ≫ f.down = φ.down :=
        congrArg (ExtN.ext0Equiv A G) hy
      apply (ExtN.ext1Equiv B G).injective
      exact hconn.mpr ⟨f.down, hf⟩
  | succ m =>
    obtain ⟨F, rfl⟩ := ExtN.exists_rep x
    rw [spliceExtN_mk, ← ExtN.mk_trivial, ExtN.mk_eq_mk_iff]
    constructor
    · intro h
      obtain ⟨⟨H, hH⟩⟩ := ((lem55_tfae m F E₀).out 1 3).mpr h.symm
      exact ⟨ExtN.mk H, ExtN.sound hH⟩
    · rintro ⟨y, hy⟩
      obtain ⟨H, rfl⟩ := ExtN.exists_rep y
      have hH : ESEqrel (m + 1) A G (esPullback E₀.inclusion H) F :=
        ExtN.mk_eq_mk_iff.mp hy
      have hrf : Nonempty (RFiber E₀.inclusion F) := ⟨⟨H, hH⟩⟩
      have htriv : ESEqrel (m + 2) B G (ES.trivial (m + 2) B G) (splice F E₀) :=
        ((lem55_tfae m F E₀).out 1 3).mp hrf
      exact htriv.symm

/-- Degree-`0` exactness at `ExtN 0 A G`: `spliceExtN x (Ext1.mk E₀) = ExtN.pt 1 B G` if and only
if `x` lies in the image of `pullbackExtN E₀.inclusion`. -/
theorem les_exact_deg0_connecting {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (x : ExtN 0 A G) :
    spliceExtN x (Ext1.mk E₀) = ExtN.pt 1 B G ↔
      ∃ y : ExtN 0 E₀.middle G, pullbackExtN E₀.inclusion y = x :=
  les_exact_at_connecting E₀ G 0 x

private def lesProjMidSubgroup {B A M : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (X₀ : AbSES B M) : AddSubgroup (X₀.middle × E₀.middle) where
  carrier := { p : X₀.middle × E₀.middle | X₀.projection p.1 = E₀.projection p.2 }
  zero_mem' := by
    change X₀.projection 0 = E₀.projection 0
    simp
  add_mem' {p q} hp hq := by
    change X₀.projection (p.1 + q.1) = E₀.projection (p.2 + q.2)
    simp [show X₀.projection p.1 = E₀.projection p.2 from hp,
      show X₀.projection q.1 = E₀.projection q.2 from hq]
  neg_mem' {p} hp := by
    change X₀.projection (-p.1) = E₀.projection (-p.2)
    simp [show X₀.projection p.1 = E₀.projection p.2 from hp]

private def lesProjMidSES {B A M : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (X₀ : AbSES B M) :
    AbSES B (AddCommGrpCat.of (lesProjMidSubgroup E₀ X₀)) where
  middle := AddCommGrpCat.of (X₀.middle × E₀.middle)
  inclusion := AddCommGrpCat.ofHom (lesProjMidSubgroup E₀ X₀).subtype
  projection := AddCommGrpCat.ofHom
    { toFun := fun p ↦ X₀.projection p.1 - E₀.projection p.2
      map_zero' := by simp
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel }
  inclusion_injective := (lesProjMidSubgroup E₀ X₀).subtype_injective
  projection_surjective := fun b ↦ by
    obtain ⟨x₀, hx₀⟩ := X₀.projection_surjective b
    refine ⟨(x₀, 0), ?_⟩
    change X₀.projection x₀ - E₀.projection 0 = b
    simp [hx₀]
  range_inclusion_eq_ker_projection := by
    ext p
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range, Subtype.exists,
      AddSubgroup.coe_subtype, exists_prop, exists_eq_right, AddMonoidHom.mem_ker,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change p ∈ lesProjMidSubgroup E₀ X₀ ↔ X₀.projection p.1 - E₀.projection p.2 = 0
    exact sub_eq_zero.symm

/-- Exactness at `ExtN (n + 1) B G`: `pullbackExtN E₀.projection x = ExtN.pt (n + 1) E₀.middle G`
if and only if `x` lies in the image of the connecting map `- ⊙ E₀`. -/
theorem les_exact_at_pullback_proj {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (n : ℕ) (x : ExtN (n + 1) B G) :
    pullbackExtN E₀.projection x = ExtN.pt (n + 1) E₀.middle G ↔
      ∃ y : ExtN n A G, spliceExtN y (Ext1.mk E₀) = x := by
  cases n with
  | zero =>
    obtain ⟨X, rfl⟩ := ExtN.exists_rep x
    let X' : AbSES B G := X
    constructor
    · intro hx
      have hx1 : Ext1.mk (pullback E₀.projection X') = Ext1.pt E₀.middle G :=
        congrArg (ExtN.ext1Equiv E₀.middle G) hx
      obtain ⟨s, hs⟩ := (Ext1.mk_eq_pt_iff_splits _).mp hx1
      let h₂ : E₀.middle ⟶ X'.middle := s ≫ pullbackFst E₀.projection X'
      have hh₂_proj : h₂ ≫ X'.projection = E₀.projection := by
        dsimp [h₂]
        rw [Category.assoc, pullbackFst_projection, ← Category.assoc, hs, Category.id_comp]
      have hzero : (E₀.inclusion ≫ h₂) ≫ X'.projection = 0 := by
        rw [Category.assoc, hh₂_proj, AbSES.inclusion_comp_projection]
      let k := KernelFork.IsLimit.lift' X'.isLimitKernelFork (E₀.inclusion ≫ h₂) hzero
      refine ⟨ExtN.mk (n := 0) (ULift.up k.1), ?_⟩
      apply (ExtN.ext1Equiv B G).injective
      exact Ext1.mk_eq_mk_iff.mpr ⟨(pushoutCharacterisationIso h₂ k.2.symm hh₂_proj).hom⟩
    · rintro ⟨y, hy⟩
      rw [← hy, pullbackExtN_spliceExtN]
      have hsp : (pullback E₀.projection E₀).Splits := pullback_self_projection_splits E₀
      have hpt : pullbackExt1 E₀.projection (Ext1.mk E₀) = Ext1.pt E₀.middle A :=
        (Ext1.mk_eq_pt_iff_splits _).mpr hsp
      rw [hpt, spliceExtN_pt_right]
  | succ m =>
    obtain ⟨X, rfl⟩ := ExtN.exists_rep x
    rcases X with ⟨M, X₁, X₀⟩
    constructor
    · intro hx
      have htriv : ESEqrel (m + 2) E₀.middle G (ES.trivial (m + 2) E₀.middle G)
          (splice X₁ (pullback E₀.projection X₀)) :=
        (ExtN.mk_eq_mk_iff.mp hx).symm
      obtain ⟨⟨H₁, hH₁⟩⟩ := ((lem55_tfae m X₁ (pullback E₀.projection X₀)).out 1 3).mpr htriv
      let W := AddCommGrpCat.of (lesProjMidSubgroup E₀ X₀)
      let iM : M ⟶ W := AddCommGrpCat.ofHom
        { toFun := fun m₀ ↦ ⟨(X₀.inclusion m₀, 0), by
            change X₀.projection (X₀.inclusion m₀) = E₀.projection 0
            simp⟩
          map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
          map_add' := fun m₁ m₂ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (add_zero _).symm) }
      let jA : A ⟶ W := AddCommGrpCat.ofHom
        { toFun := fun a ↦ ⟨(0, E₀.inclusion a), by
            change X₀.projection 0 = E₀.projection (E₀.inclusion a)
            simp⟩
          map_zero' := Subtype.ext (Prod.ext rfl (map_zero _))
          map_add' := fun a₁ a₂ ↦ Subtype.ext (Prod.ext (add_zero _).symm (map_add _ _ _)) }
      let jNeg : A ⟶ W := (-𝟙 A) ≫ jA
      let Φ₁ : X₀.middle ⟶ (lesProjMidSES E₀ X₀).middle := AddCommGrpCat.ofHom
        { toFun := fun x₀ ↦ (x₀, 0)
          map_zero' := rfl
          map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm }
      let isoM : pushout iM X₀ ≅ lesProjMidSES E₀ X₀ :=
        pushoutCharacterisationIso Φ₁ (by ext m₀; rfl) (by ext x₀; simp [Φ₁, lesProjMidSES])
      let Φ₂ : E₀.middle ⟶ (lesProjMidSES E₀ X₀).middle := AddCommGrpCat.ofHom
        { toFun := fun e ↦ (0, -e)
          map_zero' := Prod.ext rfl neg_zero
          map_add' := fun e₁ e₂ ↦ Prod.ext (add_zero 0).symm (neg_add e₁ e₂) }
      let isoA : pushout jNeg E₀ ≅ lesProjMidSES E₀ X₀ :=
        pushoutCharacterisationIso Φ₂
          (by
            ext a
            apply Prod.ext
            · rfl
            · change -E₀.inclusion a = E₀.inclusion (-a)
              exact (map_neg E₀.inclusion.hom a).symm)
          (by
            ext e
            change X₀.projection 0 - E₀.projection (-e) = E₀.projection e
            simp)
      let isoPW : W ≅ (pullback E₀.projection X₀).middle :=
        (AddEquiv.refl (lesProjMidSubgroup E₀ X₀)).toAddCommGrpIso
      let H₁' : ES (m + 1) W G := esPullback isoPW.hom H₁
      have hiM_eq : iM ≫ isoPW.hom = (pullback E₀.projection X₀).inclusion := by
        ext m₀
        rfl
      have hH₁'_iM : ESEqrel (m + 1) M G (esPullback iM H₁') X₁ := by
        have h1 : ESEqrel (m + 1) M G (esPullback iM (esPullback isoPW.hom H₁))
            (esPullback (iM ≫ isoPW.hom) H₁) :=
          Relation.EqvGen.symm _ _ (esPullback_comp_esEqrel iM isoPW.hom H₁)
        rw [hiM_eq] at h1
        exact Relation.EqvGen.trans _ _ _ h1 hH₁
      let y' : ExtN (m + 1) A G := ExtN.mk (esPullback jA H₁')
      refine ⟨pullbackExtN (-𝟙 A) y', ?_⟩
      rw [spliceExtN_pullback_eq_spliceExtN_pushout]
      apply ExtN.sound
      have hrel1 : ESEqrel (m + 2) B G
          ⟨A, esPullback jA H₁', pushout (-𝟙 A) E₀⟩
          ⟨W, H₁', pushout jA (pushout (-𝟙 A) E₀)⟩ :=
        Relation.EqvGen.rel _ _ ⟨jA, ⟨PathDataIso.id _⟩, esZig_refl _⟩
      let isoPush : pushout jA (pushout (-𝟙 A) E₀) ≅ pushout iM X₀ :=
        (pushoutCompIso (-𝟙 A) jA E₀).symm ≪≫ isoA ≪≫ isoM.symm
      have hrel2 : ESEqrel (m + 2) B G
          ⟨W, H₁', pushout jA (pushout (-𝟙 A) E₀)⟩
          ⟨W, H₁', pushout iM X₀⟩ :=
        Relation.EqvGen.rel _ _ ⟨𝟙 W, ⟨(pushoutIdIso _).hom.comp isoPush.hom⟩,
          esPullback_id_esZig H₁'⟩
      have hrel3 : ESEqrel (m + 2) B G
          ⟨W, H₁', pushout iM X₀⟩
          ⟨M, X₁, X₀⟩ :=
        Relation.EqvGen.symm _ _ (esEqrel_of_esEqrel_pullback iM ⟨PathDataIso.id _⟩ hH₁'_iM.symm)
      exact Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
    · rintro ⟨y, hy⟩
      rw [← hy, pullbackExtN_spliceExtN]
      have hsp : (pullback E₀.projection E₀).Splits := pullback_self_projection_splits E₀
      have hpt : pullbackExt1 E₀.projection (Ext1.mk E₀) = Ext1.pt E₀.middle A :=
        (Ext1.mk_eq_pt_iff_splits _).mpr hsp
      rw [hpt, spliceExtN_pt_right]

private noncomputable def lesInclLiftQuotient {B A M : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (X₀ : AbSES E₀.middle M) :
    Σ (Y₀ : AbSES B (pullback E₀.inclusion X₀).middle),
      pushout (pullback E₀.inclusion X₀).inclusion X₀ ≅ pullback E₀.projection Y₀ := by
  let P := pullback E₀.inclusion X₀
  let Y₀ : AbSES B P.middle :=
    { middle := X₀.middle
      inclusion := pullbackFst E₀.inclusion X₀
      projection := X₀.projection ≫ E₀.projection
      inclusion_injective := pullbackFst_injective E₀.inclusion E₀.inclusion_injective X₀
      projection_surjective := fun b ↦ by
        obtain ⟨e, he⟩ := E₀.projection_surjective b
        obtain ⟨x₀, hx₀⟩ := X₀.projection_surjective e
        refine ⟨x₀, ?_⟩
        change E₀.projection (X₀.projection x₀) = b
        rw [hx₀, he]
      range_inclusion_eq_ker_projection := by
        ext x₀
        simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
        constructor
        · rintro ⟨w, rfl⟩
          change (pullbackFst E₀.inclusion X₀ ≫ X₀.projection ≫ E₀.projection) w = 0
          rw [pullbackFst_projection_assoc, AbSES.inclusion_comp_projection, Limits.comp_zero]
          rfl
        · intro hx₀
          obtain ⟨a, ha⟩ := (E₀.exists_inclusion_eq_iff (X₀.projection x₀)).mpr hx₀
          exact ⟨⟨(x₀, a), ha.symm⟩, rfl⟩ }
  let Φ : X₀.middle ⟶ (pullback E₀.projection Y₀).middle := AddCommGrpCat.ofHom
    { toFun := fun x₀ ↦ ⟨(x₀, X₀.projection x₀), rfl⟩
      map_zero' := Subtype.ext (Prod.ext rfl (map_zero _))
      map_add' := fun x₁ x₂ ↦ Subtype.ext (Prod.ext rfl (map_add _ _ _)) }
  have hΦ_left : P.inclusion ≫ (pullback E₀.projection Y₀).inclusion = X₀.inclusion ≫ Φ := by
    ext m₀
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (X₀.projection_inclusion m₀).symm
  have hΦ_right : Φ ≫ (pullback E₀.projection Y₀).projection = X₀.projection := by
    ext x₀
    rfl
  exact ⟨Y₀, pushoutCharacterisationIso Φ hΦ_left.symm hΦ_right⟩

/-- Exactness at `ExtN (n + 1) E₀.middle G`: `pullbackExtN E₀.inclusion x = ExtN.pt (n + 1) A G`
if and only if `x` lies in the image of `pullbackExtN E₀.projection`. -/
theorem les_exact_at_pullback_incl {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (n : ℕ) (x : ExtN (n + 1) E₀.middle G) :
    pullbackExtN E₀.inclusion x = ExtN.pt (n + 1) A G ↔
      ∃ y : ExtN (n + 1) B G, pullbackExtN E₀.projection y = x := by
  cases n with
  | zero =>
    obtain ⟨X, rfl⟩ := ExtN.exists_rep x
    let X₀ : AbSES E₀.middle G := X
    constructor
    · intro hx
      have hx1 : Ext1.mk (pullback E₀.inclusion X₀) = Ext1.pt A G :=
        congrArg (ExtN.ext1Equiv A G) hx
      obtain ⟨r, hr⟩ :=
        (AbSES.splits_iff_exists_retraction _).mp ((Ext1.mk_eq_pt_iff_splits _).mp hx1)
      obtain ⟨Y₀, isoY⟩ := lesInclLiftQuotient E₀ X₀
      refine ⟨ExtN.mk (n := 1) (pushout r Y₀), ?_⟩
      apply (ExtN.ext1Equiv E₀.middle G).injective
      have hiso : pullback E₀.projection (pushout r Y₀) ≅ X₀ :=
        (pushoutPullbackIso r E₀.projection Y₀).symm ≪≫
          (pushoutFunctor E₀.middle r).mapIso isoY.symm ≪≫
          (pushoutCompIso (pullback E₀.inclusion X₀).inclusion r X₀).symm ≪≫
          pushoutCongrIso hr X₀ ≪≫
          pushoutIdIso X₀
      exact Ext1.mk_eq_mk_iff.mpr ⟨hiso.hom⟩
    · rintro ⟨y, hy⟩
      rw [← hy, ← pullbackExtN_comp, pullbackExtN_congr E₀.inclusion_comp_projection]
      obtain ⟨Y, rfl⟩ := ExtN.exists_rep y
      let Y₀ : AbSES B G := Y
      apply (ExtN.ext1Equiv A G).injective
      exact (Ext1.mk_eq_pt_iff_splits _).mpr (pullback_zero_splits Y₀)
  | succ m =>
    obtain ⟨X, rfl⟩ := ExtN.exists_rep x
    rcases X with ⟨M, X₁, X₀⟩
    constructor
    · intro hx
      have htriv : ESEqrel (m + 2) A G (ES.trivial (m + 2) A G)
          (splice X₁ (pullback E₀.inclusion X₀)) :=
        (ExtN.mk_eq_mk_iff.mp hx).symm
      obtain ⟨⟨H₁, hH₁⟩⟩ := ((lem55_tfae m X₁ (pullback E₀.inclusion X₀)).out 1 3).mpr htriv
      obtain ⟨Y₀, isoY⟩ := lesInclLiftQuotient E₀ X₀
      refine ⟨ExtN.mk ⟨(pullback E₀.inclusion X₀).middle, H₁, Y₀⟩, ?_⟩
      apply ExtN.sound
      exact Relation.EqvGen.symm _ _
        (esEqrel_of_esEqrel_pullback (pullback E₀.inclusion X₀).inclusion ⟨isoY.hom⟩ hH₁.symm)
    · rintro ⟨y, hy⟩
      rw [← hy, ← pullbackExtN_comp, pullbackExtN_congr E₀.inclusion_comp_projection]
      obtain ⟨Y, rfl⟩ := ExtN.exists_rep y
      rcases Y with ⟨N, Y₁, Y₀⟩
      apply ExtN.sound
      have hsp : (pullback (0 : A ⟶ B) Y₀).Splits := pullback_zero_splits Y₀
      obtain ⟨p0⟩ : Nonempty (PathDataIso (pullback (0 : A ⟶ B) Y₀) (AbSES.trivial A N)) :=
        Ext1.mk_eq_mk_iff.mp ((Ext1.mk_eq_pt_iff_splits _).mpr hsp)
      have hzig : ESZig (n := m + 2) ⟨N, Y₁, pullback (0 : A ⟶ B) Y₀⟩
          (splice Y₁ (AbSES.trivial A N)) :=
        ⟨𝟙 N, ⟨(pushoutIdIso _).hom.comp p0⟩, esPullback_id_esZig Y₁⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hzig)
        (esEqrel_splice_trivial_right Y₁).symm

/-- Forward complex identity at `ExtN n E₀.middle G`: pulling back along `E₀.projection` then
`E₀.inclusion` yields the basepoint `ExtN.pt n A G`. -/
@[simp]
theorem pullbackExtN_projection_comp_inclusion {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (n : ℕ) (y : ExtN n B G) :
    pullbackExtN E₀.inclusion (pullbackExtN E₀.projection y) = ExtN.pt n A G := by
  rw [← pullbackExtN_comp, pullbackExtN_congr E₀.inclusion_comp_projection, pullbackExtN_zero]

/-- Forward complex identity at `ExtN n A G`: pulling back along `E₀.inclusion` then splicing
with `Ext1.mk E₀` yields the basepoint `ExtN.pt (n + 1) B G`. -/
@[simp]
theorem spliceExtN_comp_pullbackExtN_inclusion {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (n : ℕ) (y : ExtN n E₀.middle G) :
    spliceExtN (pullbackExtN E₀.inclusion y) (Ext1.mk E₀) = ExtN.pt (n + 1) B G :=
  (les_exact_at_connecting E₀ G n _).mpr ⟨y, rfl⟩

/-- Pulling back a short exact sequence `E₀` along its own projection yields the split basepoint
in `Ext1`. -/
@[simp]
theorem ext1_mk_pullback_self_projection {B A : AddCommGrpCat.{u}} (E₀ : AbSES B A) :
    Ext1.mk (pullback E₀.projection E₀) = Ext1.pt E₀.middle A :=
  (Ext1.mk_eq_pt_iff_splits _).mpr (pullback_self_projection_splits E₀)

/-- Forward complex identity at `ExtN (n + 1) B G`: splicing with `Ext1.mk E₀` then pulling back
along `E₀.projection` yields the basepoint `ExtN.pt (n + 1) E₀.middle G`. -/
theorem pullbackExtN_projection_comp_spliceExtN {B A : AddCommGrpCat.{u}}
    (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) (n : ℕ) (y : ExtN n A G) :
    pullbackExtN E₀.projection (spliceExtN y (Ext1.mk E₀)) = ExtN.pt (n + 1) E₀.middle G :=
  (les_exact_at_pullback_proj E₀ G n _).mpr ⟨y, rfl⟩

/-- Contravariant long exact sequence of pointed sets associated to a short exact sequence
`0 → A → E₀ → B → 0` and an abelian group `G`, packaging injectivity at `ExtN 0 B G` and
exactness (`ker = im`) at every subsequent spot in all degrees. -/
theorem thm_les_exact {B A : AddCommGrpCat.{u}} (E₀ : AbSES B A) (G : AddCommGrpCat.{u}) :
    Function.Injective (pullbackExtN (n := 0) (A := G) E₀.projection) ∧
      (∀ x : ExtN 0 E₀.middle G,
        pullbackExtN E₀.inclusion x = ExtN.pt 0 A G ↔
          ∃ y : ExtN 0 B G, pullbackExtN E₀.projection y = x) ∧
      (∀ (n : ℕ) (x : ExtN n A G),
        spliceExtN x (Ext1.mk E₀) = ExtN.pt (n + 1) B G ↔
          ∃ y : ExtN n E₀.middle G, pullbackExtN E₀.inclusion y = x) ∧
      (∀ (n : ℕ) (x : ExtN (n + 1) B G),
        pullbackExtN E₀.projection x = ExtN.pt (n + 1) E₀.middle G ↔
          ∃ y : ExtN n A G, spliceExtN y (Ext1.mk E₀) = x) ∧
      (∀ (n : ℕ) (x : ExtN (n + 1) E₀.middle G),
        pullbackExtN E₀.inclusion x = ExtN.pt (n + 1) A G ↔
          ∃ y : ExtN (n + 1) B G, pullbackExtN E₀.projection y = x) :=
  ⟨les_exact_deg0_proj_injective E₀ G,
   les_exact_deg0_incl E₀ G,
   les_exact_at_connecting E₀ G,
   les_exact_at_pullback_proj E₀ G,
   les_exact_at_pullback_incl E₀ G⟩

end LongExactSequence

section LemmaXII55Witness

/-- Concrete witness for the `yext.tex:975` (`arXiv:2302.12678v1`) fibre-target discrepancy in
Lemma XII.5.5, where item (1) prints `\fib{i^*}(E)` instead of `\verb~rfiber~_{i^*}(F)`:
1. For `E₀ := intTwoSES : AbSES (ZMod 2) ℤ` (`0 → ℤ →[2·] ℤ → ℤ/2 → 0`) and
   `F₀ := AbSES.trivial ℤ (ZMod 2) : ES 1 ℤ (ZMod 2)`, the codomain `ES 1 ℤ (ZMod 2)` of
   `esPullback E₀.inclusion` has quotient object `AddCommGrpCat.of ℤ ≠ AddCommGrpCat.of (ZMod 2)`
   (so `E₀ : AbSES (ZMod 2) ℤ` does not lie in the target of `i^*`), while all three clauses of
   `lem55_tfae 0 F₀ E₀` (`Nonempty (RFiber E₀.inclusion F₀)`, `ESIIFamily (n := 0) F₀ E₀`, and
   `ESEqrel 2 (ZMod 2) (ZMod 2) (ES.trivial 2 _ _) (splice F₀ E₀)`) hold.
2. In higher degree `n = 2` (`m = 1`), even when `C = B = A = AddCommGrpCat.of (ZMod 2)` for
   `E₁ := zmodFourSES : AbSES (ZMod 2) (ZMod 2)` and `F₁ := ES.trivial 2 (ZMod 2) (ZMod 2)`,
   `esPullback E₁.inclusion` maps `ES 2 E₁.middle (ZMod 2) → ES 2 (ZMod 2) (ZMod 2)` (so `E₁`
   has degree `1` rather than `2`), while `Nonempty (RFiber E₁.inclusion F₁)`,
   `ESIIFamily (n := 1) F₁ E₁`, and `ESEqrel 3 (ZMod 2) (ZMod 2) (ES.trivial 3 _ _)
   (splice F₁ E₁)` all hold. -/
theorem lem55_rfiber_witness :
    let Z2 := AddCommGrpCat.of (ZMod 2)
    let Z := AddCommGrpCat.of ℤ
    let F₀ : ES 1 Z Z2 := ES.trivial 1 Z Z2
    let F₁ : ES 2 Z2 Z2 := ES.trivial 2 Z2 Z2
    Z ≠ Z2 ∧
      Nonempty (RFiber intTwoSES.inclusion F₀) ∧
      ESIIFamily (n := 0) F₀ intTwoSES ∧
      ESEqrel 2 Z2 Z2 (ES.trivial 2 Z2 Z2) (splice F₀ intTwoSES) ∧
      Nonempty (RFiber zmodFourSES.inclusion F₁) ∧
      ESIIFamily (n := 1) F₁ zmodFourSES ∧
      ESEqrel 3 Z2 Z2 (ES.trivial 3 Z2 Z2) (splice F₁ zmodFourSES) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hcard : Nat.card ℤ = Nat.card (ZMod 2) :=
      congrArg (fun X : AddCommGrpCat.{0} ↦ Nat.card X) h
    simp at hcard
  · exact ((lem55_tfae 0 (ES.trivial 1 (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2)))
      intTwoSES).out 1 3).mpr (esEqrel_splice_trivial_left intTwoSES)
  · exact ((lem55_tfae 0 (ES.trivial 1 (AddCommGrpCat.of ℤ) (AddCommGrpCat.of (ZMod 2)))
      intTwoSES).out 2 3).mpr (esEqrel_splice_trivial_left intTwoSES)
  · exact esEqrel_splice_trivial_left intTwoSES
  · exact ((lem55_tfae 1 (ES.trivial 2 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)))
      zmodFourSES).out 1 3).mpr (esEqrel_splice_trivial_left zmodFourSES)
  · exact ((lem55_tfae 1 (ES.trivial 2 (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)))
      zmodFourSES).out 2 3).mpr (esEqrel_splice_trivial_left zmodFourSES)
  · exact esEqrel_splice_trivial_left zmodFourSES

end LemmaXII55Witness

end Papers.arxiv_2302_12678
