module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00279.ArrowExtensionColimits
public import Papers.arxiv_2310_00279.Normalization

import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Dual Universal Extension Along `Λ : A ⥤ Arrow A`

This module formalizes the dual universal extension along $\Lambda : \mathcal{A} \to
\mathrm{Arr}(\mathcal{A})$ from Section 5 of *Completion under strong
homotopy cokernels* (Enrico M. Vitale, `arXiv:2310.00279`) under standard Lean axioms:

- opposite-duality API (`NullhomotopyFunctor.unop`, `NullhomotopyNatTrans.unop`,
  `NullhomotopyFunctor.opIso`, `NullhomotopyFunctor.unopIso`) and homotopy-kernel preservation
  predicates `PreservesHomotopyKernels` and `SendsHomotopyKernelsToStrong` characterized via
  opposite duality;
- dual enriched finite-limit properties for $(\mathcal{A}, \Theta_*)$, $(\mathrm{Arr}(\mathcal{A}),
  \Theta_\Delta)$, and $\Lambda : \mathcal{A} \to \mathrm{Arr}(\mathcal{A})$
  (`isStrongLimit_ofTerminal`, `hasFiniteLimits_arrow`, `isStrongLimit_arrow`,
  `instPreservesFiniteLimitsLambdaFunctor`);
- the full dual universal extension `arrowExtDual` ($\widetilde{\mathcal{F}}$) along $\Lambda$,
  including `lambdaCompArrowExtDualIso`, `arrowExtDual_sendsHomotopyKernelsToStrong`,
  `arrowExtDual_isStrongLimit`, `arrowExtDual_preservesFiniteLimits`,
  `arrowExtDualIsoOfPreservesHomotopyKernels`, `existsUnique_arrowExtDual_iso`, and the bundled
  dual extension theorem `propExtDual`.

## Main declarations

- `Papers.arxiv_2310_00279.NullhomotopyFunctor.unop`, `NullhomotopyNatTrans.unop`,
  `NullhomotopyFunctor.opIso`, `NullhomotopyFunctor.unopIso`
- `Papers.arxiv_2310_00279.PreservesHomotopyKernels`, `SendsHomotopyKernelsToStrong`,
  `preservesHomotopyKernels_iff_preservesHomotopyCokernels_op`,
  `sendsHomotopyKernelsToStrong_iff_sendsHomotopyCokernelsToStrong_op`
- `Papers.arxiv_2310_00279.IsStrongLimit.of_natIso`, `preservesFiniteLimits_of_isStrongLimit`,
  `isStrongTerminal_ofIsTerminal`, `isStrongPullback_ofIsTerminal`, `isStrongLimit_ofTerminal`,
  `hasFiniteLimits_arrow`, `isStrongTerminal_arrow`, `isStrongPullback_arrow`,
  `isStrongLimit_arrow`, `instPreservesFiniteLimitsLambdaFunctor`
- `Papers.arxiv_2310_00279.arrowExtDual`, `lambdaCompArrowExtDualIso`,
  `arrowExtDual_sendsHomotopyKernelsToStrong`, `arrowExtDual_isStrongLimit`,
  `arrowExtDual_preservesFiniteLimits`, `arrowExtDualIsoOfPreservesHomotopyKernels`,
  `whiskerLeft_lambda_arrowExtDualIsoOfPreserves`, `existsUnique_arrowExtDual_iso`, `propExtDual`

## Source correspondence

Corresponds to `main.tex` (`\label{SecDenorm}`, `arXiv:2310.00279`):
- `\label{TextDual}` -> `PreservesHomotopyKernels`, `SendsHomotopyKernelsToStrong`,
  `isStrongLimit_ofTerminal`, `isStrongLimit_arrow`, `instPreservesFiniteLimitsLambdaFunctor`,
  `arrowExtDual`, `lambdaCompArrowExtDualIso`, `arrowExtDual_sendsHomotopyKernelsToStrong`,
  `arrowExtDual_isStrongLimit`, `arrowExtDualIsoOfPreservesHomotopyKernels`,
  `existsUnique_arrowExtDual_iso`, `propExtDual`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits ZeroObject PaperLib.CategoryTheory

/-! ## Opposite duality for homotopy kernels and nullhomotopy functors -/

section OppositeDuality

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

/-- Unopposite functor `NullhomotopyFunctor Θ₁ Θ₂` induced by
`M : NullhomotopyFunctor Θ₁.op Θ₂.op`. -/
@[expose]
def NullhomotopyFunctor.unop {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁.op Θ₂.op) : NullhomotopyFunctor Θ₁ Θ₂ where
  toFunctor := M.toFunctor.unop
  mapNullhomotopy {_ _ g} φ := M.mapNullhomotopy (g := g.op) φ
  map_whisker {W X Y Z} {g} f φ h := by
    apply eq_of_heq
    have h1 : HEq (M.mapNullhomotopy (g := (f ≫ g ≫ h).op) (Θ₁.whisker f φ h))
        (M.mapNullhomotopy (Θ₁.op.whisker h.op (φ : Θ₁.op.hom g.op) f.op)) := by
      have hw : Θ₁.op.congr (by simp [Category.assoc] : (f ≫ g ≫ h).op = h.op ≫ g.op ≫ f.op)
          (Θ₁.whisker f φ h) = Θ₁.op.whisker h.op (φ : Θ₁.op.hom g.op) f.op := by
        change Θ₁.op.congr _ (Θ₁.whisker f φ h) = Θ₁.congr _ (Θ₁.whisker f φ h)
        rw [NullhomotopyStructure.op_congr]
      rw [← hw, M.map_congr]
      exact (heq_congr_eq _ _).symm
    have h2 : HEq (M.mapNullhomotopy (Θ₁.op.whisker h.op (φ : Θ₁.op.hom g.op) f.op))
        (Θ₂.op.whisker (M.toFunctor.map h.op) (M.mapNullhomotopy (g := g.op) φ)
          (M.toFunctor.map f.op)) := by
      rw [M.map_whisker]
      exact heq_congr_eq _ _
    have h3 : HEq (Θ₂.op.whisker (M.toFunctor.map h.op) (M.mapNullhomotopy (g := g.op) φ)
          (M.toFunctor.map f.op))
        (Θ₂.whisker (M.toFunctor.unop.map f) (M.mapNullhomotopy (g := g.op) φ)
          (M.toFunctor.unop.map h)) := by
      change HEq (Θ₂.congr _ (Θ₂.whisker (M.toFunctor.map f.op).unop
        (M.mapNullhomotopy (g := g.op) φ) (M.toFunctor.map h.op).unop)) _
      exact heq_congr_eq _ _
    exact h1.trans (h2.trans (h3.trans (heq_congr_eq _ _).symm))

@[simp]
lemma NullhomotopyFunctor.unop_toFunctor {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁.op Θ₂.op) : M.unop.toFunctor = M.toFunctor.unop := rfl

@[simp]
lemma NullhomotopyFunctor.unop_mapNullhomotopy {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁.op Θ₂.op) {X Y : A} {g : X ⟶ Y} (φ : Θ₁.hom g) :
    M.unop.mapNullhomotopy φ = M.mapNullhomotopy (g := g.op) φ := rfl

@[simp]
lemma NullhomotopyFunctor.unop_op {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁.op Θ₂.op) : M.unop.op = M :=
  NullhomotopyFunctor.ext_of_toFunctor_eq rfl (fun _ _ _ _ ↦ HEq.rfl)

@[simp]
lemma NullhomotopyFunctor.op_unop {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁ Θ₂) : M.op.unop = M :=
  NullhomotopyFunctor.ext_of_toFunctor_eq rfl (fun _ _ _ _ ↦ HEq.rfl)

/-- Unopposite 2-morphism `G.unop ⟶ F.unop` induced by a 2-morphism `α : F ⟶ G` between
opposite `NullhomotopyFunctor`s. -/
@[expose]
def NullhomotopyNatTrans.unop {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁.op Θ₂.op} (α : NullhomotopyNatTrans F G) :
    NullhomotopyNatTrans G.unop F.unop where
  toNatTrans := NatTrans.unop α.toNatTrans
  naturality_nullhomotopy {X Y g} φ := by
    have h := α.whiskerRight_eq_whiskerLeft (g := g.op) φ
    rw [NullhomotopyStructure.op_whiskerRight, NullhomotopyStructure.op_congr,
      NullhomotopyStructure.op_whiskerLeft] at h
    exact h

@[simp]
lemma NullhomotopyNatTrans.unop_toNatTrans {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁.op Θ₂.op} (α : NullhomotopyNatTrans F G) :
    α.unop.toNatTrans = NatTrans.unop α.toNatTrans := rfl

/-- Opposite isomorphism `F.op ≅ G.op` induced by an isomorphism `e : F ≅ G` of
`NullhomotopyFunctor`s. -/
@[expose]
def NullhomotopyFunctor.opIso {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} (e : F ≅ G) : F.op ≅ G.op where
  hom := NullhomotopyNatTrans.op e.inv
  inv := NullhomotopyNatTrans.op e.hom
  hom_inv_id := by
    apply NullhomotopyNatTrans.hom_ext
    intro X
    exact Quiver.Hom.unop_inj (congrArg (fun τ : F.toFunctor ⟶ F.toFunctor ↦ τ.app X.unop)
      (congrArg NullhomotopyNatTrans.toNatTrans e.hom_inv_id))
  inv_hom_id := by
    apply NullhomotopyNatTrans.hom_ext
    intro X
    exact Quiver.Hom.unop_inj (congrArg (fun τ : G.toFunctor ⟶ G.toFunctor ↦ τ.app X.unop)
      (congrArg NullhomotopyNatTrans.toNatTrans e.inv_hom_id))

/-- Unopposite isomorphism `F.unop ≅ G.unop` induced by an isomorphism `e : F ≅ G` between
opposite `NullhomotopyFunctor`s. -/
@[expose]
def NullhomotopyFunctor.unopIso {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁.op Θ₂.op} (e : F ≅ G) : F.unop ≅ G.unop where
  hom := NullhomotopyNatTrans.unop e.inv
  inv := NullhomotopyNatTrans.unop e.hom
  hom_inv_id := by
    apply NullhomotopyNatTrans.hom_ext
    intro X
    exact Quiver.Hom.op_inj (congrArg (fun τ : F.toFunctor ⟶ F.toFunctor ↦ τ.app (Opposite.op X))
      (congrArg NullhomotopyNatTrans.toNatTrans e.hom_inv_id))
  inv_hom_id := by
    apply NullhomotopyNatTrans.hom_ext
    intro X
    exact Quiver.Hom.op_inj (congrArg (fun τ : G.toFunctor ⟶ G.toFunctor ↦ τ.app (Opposite.op X))
      (congrArg NullhomotopyNatTrans.toNatTrans e.inv_hom_id))

@[simp]
lemma NullhomotopyFunctor.opIso_hom_toNatTrans {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} (e : F ≅ G) :
    (opIso e).hom.toNatTrans = NatTrans.op e.inv.toNatTrans := rfl

@[simp]
lemma NullhomotopyFunctor.opIso_inv_toNatTrans {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} (e : F ≅ G) :
    (opIso e).inv.toNatTrans = NatTrans.op e.hom.toNatTrans := rfl

@[simp]
lemma NullhomotopyFunctor.unopIso_hom_toNatTrans {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁.op Θ₂.op} (e : F ≅ G) :
    (unopIso e).hom.toNatTrans = NatTrans.unop e.inv.toNatTrans := rfl

@[simp]
lemma NullhomotopyFunctor.unopIso_inv_toNatTrans {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁.op Θ₂.op} (e : F ≅ G) :
    (unopIso e).inv.toNatTrans = NatTrans.unop e.hom.toNatTrans := rfl

/-- Opposite duality between homotopy cokernels in `Θ.op` and homotopy kernels in `Θ`. -/
theorem isHomotopyCokernel_op_iff {B : Type u} [Category.{v} B] (Θ : NullhomotopyStructure.{w} B)
    {N X Y : B} (n : N ⟶ X) (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.op.IsHomotopyCokernel g.op n.op ν ↔ Θ.IsHomotopyKernel n g ν := by
  refine ⟨fun h W f φ ↦ ?_, fun h W f φ ↦ ?_⟩
  · obtain ⟨u, ⟨hu, hφ⟩, huq⟩ := h f.op φ
    simp only [NullhomotopyStructure.op_whiskerRight] at hφ
    exact ⟨u.unop, ⟨Quiver.Hom.op_inj hu, hφ⟩, fun v ⟨hv, hvφ⟩ ↦ Quiver.Hom.op_inj
      (huq v.op ⟨Quiver.Hom.unop_inj hv, by
        simp only [NullhomotopyStructure.op_whiskerRight]; exact hvφ⟩)⟩
  · obtain ⟨u, ⟨hu, hφ⟩, huq⟩ := h f.unop φ
    exact ⟨u.op, ⟨Quiver.Hom.unop_inj hu, by
      simp only [NullhomotopyStructure.op_whiskerRight]; exact hφ⟩,
      fun v ⟨hv, hvφ⟩ ↦ Quiver.Hom.unop_inj
        (huq v.unop ⟨Quiver.Hom.op_inj hv, by
          simpa only [NullhomotopyStructure.op_whiskerRight] using hvφ⟩)⟩

/-- Opposite duality between strong homotopy cokernels in `Θ.op` and strong homotopy kernels in
`Θ`. -/
theorem isStrongHomotopyCokernel_op_iff {B : Type u} [Category.{v} B]
    (Θ : NullhomotopyStructure.{w} B) {N X Y : B} (n : N ⟶ X) (g : X ⟶ Y) (ν : Θ.hom (n ≫ g)) :
    Θ.op.IsStrongHomotopyCokernel g.op n.op ν ↔ Θ.IsStrongHomotopyKernel n g ν := by
  rw [NullhomotopyStructure.isStrongHomotopyCokernel_iff,
    NullhomotopyStructure.isStrongHomotopyKernel_iff, isHomotopyCokernel_op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h W f φ e ↦ ?_, fun h W f φ e ↦ ?_⟩
  · obtain ⟨u, hu, huq⟩ := h f.op φ
      (by
        simpa [NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight]
          using e)
    exact ⟨u, by simpa [NullhomotopyStructure.op_whiskerLeft] using hu,
      fun v hv ↦ huq v (by simpa using hv)⟩
  · obtain ⟨u, hu, huq⟩ := h f.unop φ
      (by
        simpa [NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight]
          using e)
    exact ⟨u, by simpa [NullhomotopyStructure.op_whiskerLeft] using hu,
      fun v hv ↦ huq v (by simpa using hv)⟩

/-- Opposite duality between `Θ.op`-strong pushouts and `Θ`-strong pullbacks. -/
theorem isStrongPushout_op_iff {B : Type u} [Category.{v} B] (Θ : NullhomotopyStructure.{w} B)
    {P X Y Z : B} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Θ.op.IsStrongPushout g.op f.op snd.op fst.op ↔ Θ.IsStrongPullback fst snd f g := by
  rw [NullhomotopyStructure.isStrongPushout_iff, NullhomotopyStructure.isStrongPullback_iff,
    IsPushout.op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h W k φ ψ e ↦ ?_, fun h W k φ ψ e ↦ ?_⟩
  · obtain ⟨u, ⟨h1, h2⟩, hq⟩ := h k.op ψ φ
      (by simpa [NullhomotopyStructure.op_whiskerLeft] using e.symm)
    exact ⟨u, ⟨by simpa using h2, by simpa using h1⟩,
      fun v ⟨v1, v2⟩ ↦ hq v ⟨by simpa using v2, by simpa using v1⟩⟩
  · obtain ⟨u, ⟨h1, h2⟩, hq⟩ := h k.unop ψ φ
      (by simpa [NullhomotopyStructure.op_whiskerLeft] using e.symm)
    exact ⟨u, ⟨by simpa using h2, by simpa using h1⟩,
      fun v ⟨v1, v2⟩ ↦ hq v ⟨by simpa using v2, by simpa using v1⟩⟩

section KernelPreservation

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}

/-- A morphism `M : NullhomotopyFunctor Θ₁ Θ₂` preserves homotopy kernels if it sends every
`Θ₁`-homotopy kernel to a `Θ₂`-homotopy kernel. -/
@[expose]
def PreservesHomotopyKernels (M : NullhomotopyFunctor Θ₁ Θ₂) : Prop :=
  ∀ ⦃N X Y : A⦄ {n : N ⟶ X} {g : X ⟶ Y} {ν : Θ₁.hom (n ≫ g)},
    Θ₁.IsHomotopyKernel n g ν →
      Θ₂.IsHomotopyKernel (M.toFunctor.map n) (M.toFunctor.map g)
        (Θ₂.congr (M.toFunctor.map_comp n g) (M.mapNullhomotopy ν))

lemma preservesHomotopyKernels_def (M : NullhomotopyFunctor Θ₁ Θ₂) :
    PreservesHomotopyKernels M =
      (∀ ⦃N X Y : A⦄ {n : N ⟶ X} {g : X ⟶ Y} {ν : Θ₁.hom (n ≫ g)},
        Θ₁.IsHomotopyKernel n g ν →
          Θ₂.IsHomotopyKernel (M.toFunctor.map n) (M.toFunctor.map g)
            (Θ₂.congr (M.toFunctor.map_comp n g) (M.mapNullhomotopy ν))) := rfl

lemma preservesHomotopyKernels_iff (M : NullhomotopyFunctor Θ₁ Θ₂) :
    PreservesHomotopyKernels M ↔
      ∀ ⦃N X Y : A⦄ {n : N ⟶ X} {g : X ⟶ Y} {ν : Θ₁.hom (n ≫ g)},
        Θ₁.IsHomotopyKernel n g ν →
          Θ₂.IsHomotopyKernel (M.toFunctor.map n) (M.toFunctor.map g)
            (Θ₂.congr (M.toFunctor.map_comp n g) (M.mapNullhomotopy ν)) := Iff.rfl

/-- A morphism `M : NullhomotopyFunctor Θ₁ Θ₂` sends homotopy kernels to strong homotopy kernels if
it sends every `Θ₁`-homotopy kernel to a strong `Θ₂`-homotopy kernel. -/
@[expose]
def SendsHomotopyKernelsToStrong (M : NullhomotopyFunctor Θ₁ Θ₂) : Prop :=
  ∀ ⦃N X Y : A⦄ {n : N ⟶ X} {g : X ⟶ Y} {ν : Θ₁.hom (n ≫ g)},
    Θ₁.IsHomotopyKernel n g ν →
      Θ₂.IsStrongHomotopyKernel (M.toFunctor.map n) (M.toFunctor.map g)
        (Θ₂.congr (M.toFunctor.map_comp n g) (M.mapNullhomotopy ν))

lemma sendsHomotopyKernelsToStrong_def (M : NullhomotopyFunctor Θ₁ Θ₂) :
    SendsHomotopyKernelsToStrong M =
      (∀ ⦃N X Y : A⦄ {n : N ⟶ X} {g : X ⟶ Y} {ν : Θ₁.hom (n ≫ g)},
        Θ₁.IsHomotopyKernel n g ν →
          Θ₂.IsStrongHomotopyKernel (M.toFunctor.map n) (M.toFunctor.map g)
            (Θ₂.congr (M.toFunctor.map_comp n g) (M.mapNullhomotopy ν))) := rfl

lemma sendsHomotopyKernelsToStrong_iff (M : NullhomotopyFunctor Θ₁ Θ₂) :
    SendsHomotopyKernelsToStrong M ↔
      ∀ ⦃N X Y : A⦄ {n : N ⟶ X} {g : X ⟶ Y} {ν : Θ₁.hom (n ≫ g)},
        Θ₁.IsHomotopyKernel n g ν →
          Θ₂.IsStrongHomotopyKernel (M.toFunctor.map n) (M.toFunctor.map g)
            (Θ₂.congr (M.toFunctor.map_comp n g) (M.mapNullhomotopy ν)) := Iff.rfl

/-- Sending homotopy kernels to strong homotopy kernels implies preserving homotopy kernels. -/
theorem SendsHomotopyKernelsToStrong.preservesHomotopyKernels
    {M : NullhomotopyFunctor Θ₁ Θ₂} (hM : SendsHomotopyKernelsToStrong M) :
    PreservesHomotopyKernels M :=
  fun _ _ _ _ _ _ hk ↦ ((Θ₂.isStrongHomotopyKernel_iff _ _ _).1 (hM hk)).1

/-- Opposite duality: `M` preserves homotopy kernels if and only if `M.op` preserves homotopy
cokernels. -/
theorem preservesHomotopyKernels_iff_preservesHomotopyCokernels_op
    (M : NullhomotopyFunctor Θ₁ Θ₂) :
    PreservesHomotopyKernels M ↔ PreservesHomotopyCokernels M.op := by
  constructor
  · intro hM X Y Q g q θ hc
    have hk : Θ₁.IsHomotopyKernel q.unop g.unop θ :=
      (isHomotopyCokernel_op_iff Θ₁ q.unop g.unop θ).1 hc
    have hMk := hM hk
    rw [NullhomotopyStructure.op_congr]
    exact (isHomotopyCokernel_op_iff Θ₂ (M.toFunctor.map q.unop) (M.toFunctor.map g.unop) _).2 hMk
  · intro hM N X Y n g ν hk
    have hc : Θ₁.op.IsHomotopyCokernel g.op n.op ν :=
      (isHomotopyCokernel_op_iff Θ₁ n g ν).2 hk
    have hMc := hM hc
    rw [NullhomotopyStructure.op_congr] at hMc
    exact (isHomotopyCokernel_op_iff Θ₂ (M.toFunctor.map n) (M.toFunctor.map g) _).1 hMc

/-- Opposite duality: `M` sends homotopy kernels to strong homotopy kernels if and only if `M.op`
sends homotopy cokernels to strong homotopy cokernels. -/
theorem sendsHomotopyKernelsToStrong_iff_sendsHomotopyCokernelsToStrong_op
    (M : NullhomotopyFunctor Θ₁ Θ₂) :
    SendsHomotopyKernelsToStrong M ↔ SendsHomotopyCokernelsToStrong M.op := by
  constructor
  · intro hM X Y Q g q θ hc
    have hk : Θ₁.IsHomotopyKernel q.unop g.unop θ :=
      (isHomotopyCokernel_op_iff Θ₁ q.unop g.unop θ).1 hc
    have hMk := hM hk
    rw [NullhomotopyStructure.op_congr]
    exact (isStrongHomotopyCokernel_op_iff Θ₂ (M.toFunctor.map q.unop)
      (M.toFunctor.map g.unop) _).2 hMk
  · intro hM N X Y n g ν hk
    have hc : Θ₁.op.IsHomotopyCokernel g.op n.op ν :=
      (isHomotopyCokernel_op_iff Θ₁ n g ν).2 hk
    have hMc := hM hc
    rw [NullhomotopyStructure.op_congr] at hMc
    exact (isStrongHomotopyCokernel_op_iff Θ₂ (M.toFunctor.map n) (M.toFunctor.map g) _).1 hMc

/-- `PreservesHomotopyKernels` is invariant under isomorphisms in `NullhomotopyFunctor Θ₁ Θ₂`. -/
theorem preservesHomotopyKernels_of_iso {M N : NullhomotopyFunctor Θ₁ Θ₂} (e : M ≅ N)
    (hM : PreservesHomotopyKernels M) : PreservesHomotopyKernels N :=
  (preservesHomotopyKernels_iff_preservesHomotopyCokernels_op N).2 <|
    preservesHomotopyCokernels_of_iso (NullhomotopyFunctor.opIso e)
      ((preservesHomotopyKernels_iff_preservesHomotopyCokernels_op M).1 hM)

/-- `SendsHomotopyKernelsToStrong` is invariant under isomorphisms in
`NullhomotopyFunctor Θ₁ Θ₂`. -/
theorem sendsHomotopyKernelsToStrong_of_iso {M N : NullhomotopyFunctor Θ₁ Θ₂} (e : M ≅ N)
    (hM : SendsHomotopyKernelsToStrong M) : SendsHomotopyKernelsToStrong N :=
  (sendsHomotopyKernelsToStrong_iff_sendsHomotopyCokernelsToStrong_op N).2 <|
    sendsHomotopyCokernelsToStrong_of_iso (NullhomotopyFunctor.opIso e)
      ((sendsHomotopyKernelsToStrong_iff_sendsHomotopyCokernelsToStrong_op M).1 hM)

end KernelPreservation

end OppositeDuality

/-! ## Dual enriched finite-limit properties of `(A, Θ_*)` and `(Arrow A, Θ_Δ)` -/

section DualEnrichedLimits

universe w' w wθ v₂ v₁ v u₂ u₁ u

private lemma isEquivalence_arrowOpFunctor (C : Type*) [Category C] :
    (arrowOpFunctor C).IsEquivalence :=
  CategoryTheory.Equivalence.isEquivalence_functor
    { functor := arrowOpFunctor C
      inverse := arrowOpInvFunctor C
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp X := by
        change (arrowOpFunctor C).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.comp_id] }

private lemma heq_mapNullhomotopy_of_heq {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {Θ₁ : NullhomotopyStructure C₁} {Θ₂ : NullhomotopyStructure C₂}
    (M : NullhomotopyFunctor Θ₁ Θ₂) {X Y : C₁} {g₁ g₂ : X ⟶ Y}
    {φ₁ : Θ₁.hom g₁} {φ₂ : Θ₁.hom g₂} (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂) :
    HEq (M.mapNullhomotopy φ₁) (M.mapNullhomotopy φ₂) := by
  subst hg; cases hφ; rfl

/-- Invariance of `IsStrongLimit` under natural isomorphisms of diagrams and compatible cone
isomorphisms. -/
theorem IsStrongLimit.of_natIso {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{wθ} B) {D : Type w} [Category.{w'} D]
    {F₁ F₂ : D ⥤ B} (e : F₁ ≅ F₂) {c₁ : Cone F₁} {c₂ : Cone F₂}
    (hc : c₂ ≅ (Cone.postcompose e.hom).obj c₁) (hs : IsStrongLimit Θ c₁) :
    IsStrongLimit Θ c₂ := by
  have hsOp : IsStrongColimit Θ.op c₁.op := (isStrongLimit_iff_isStrongColimit_op Θ c₁).1 hs
  let eOp : F₁.op ≅ F₂.op := (NatIso.op e).symm
  have hcOp : c₂.op ≅ (Cocone.precompose eOp.inv).obj c₁.op :=
    Cocone.ext
      { hom := hc.inv.hom.op
        inv := hc.hom.hom.op
        hom_inv_id := Quiver.Hom.unop_inj (congrArg ConeMorphism.hom hc.hom_inv_id)
        inv_hom_id := Quiver.Hom.unop_inj (congrArg ConeMorphism.hom hc.inv_hom_id) }
      (fun d ↦ Quiver.Hom.unop_inj (by
        have hw := hc.inv.w d.unop
        simp [eOp, hw]))
  exact (isStrongLimit_iff_isStrongColimit_op Θ c₂).2
    (IsStrongColimit.of_natIso eOp hcOp hsOp)

private lemma isStrongColimit_mapCocone_arrowOp {A : Type u} [Category.{v} A]
    {D : Type w} [Category.{w'} D] {K : D ⥤ (Arrow A)ᵒᵖ} {c : Cocone K}
    (hs : IsStrongColimit (Arrow.nullhomotopyStructure Aᵒᵖ) ((arrowOpFunctor A).mapCocone c)) :
    IsStrongColimit (Arrow.nullhomotopyStructure A).op c := by
  have : (arrowOpFunctor A).IsEquivalence := isEquivalence_arrowOpFunctor A
  refine ⟨⟨isColimitOfReflects (arrowOpFunctor A) hs.1.some⟩, fun X τ t ht ↦ ?_⟩
  let τ' : NaturalNullhomotopy (Arrow.nullhomotopyStructure Aᵒᵖ)
      (K ⋙ arrowOpFunctor A) ((Functor.const D).obj ((arrowOpFunctor A).obj X)) :=
    (arrowOpNullhomotopy A).mapNaturalNullhomotopy τ
  have ht' : ∀ d : D, ((arrowOpFunctor A).mapCocone c).ι.app d ≫ (arrowOpFunctor A).map t =
      τ'.toNatTrans.app d := fun d ↦ by
    change (arrowOpFunctor A).map (c.ι.app d) ≫ (arrowOpFunctor A).map t =
      (arrowOpFunctor A).map (τ.toNatTrans.app d)
    rw [← (arrowOpFunctor A).map_comp, ht d]
  obtain ⟨ψ', hψ', huniq'⟩ := hs.2 ((arrowOpFunctor A).obj X) τ' ((arrowOpFunctor A).map t) ht'
  let ψ : (Arrow.nullhomotopyStructure A).op.hom t :=
    (arrowOpInvNullhomotopy A).mapNullhomotopy ψ'
  have hψeq : (arrowOpNullhomotopy A).mapNullhomotopy ψ = ψ' := rfl
  refine ⟨ψ, fun d ↦ ?_, fun ψbar hψbar ↦ ?_⟩
  · have h1 := hψ' d
    have hmap : HEq ((arrowOpNullhomotopy A).mapNullhomotopy
        ((Arrow.nullhomotopyStructure A).op.whiskerLeft (c.ι.app d) ψ))
        ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft
          ((arrowOpFunctor A).map (c.ι.app d)) ψ') := by
      rw [(arrowOpNullhomotopy A).map_whiskerLeft]
      exact (heq_congr_eq _ _).trans (by rw [hψeq]; rfl)
    have h2 : HEq ((arrowOpNullhomotopy A).mapNullhomotopy
        ((Arrow.nullhomotopyStructure A).op.whiskerLeft (c.ι.app d) ψ))
        ((arrowOpNullhomotopy A).mapNullhomotopy (τ.hom d)) := hmap.trans h1
    have h0 : HEq ((arrowOpNullhomotopy A).mapNullhomotopy
        ((Arrow.nullhomotopyStructure A).op.congr (ht d)
          ((Arrow.nullhomotopyStructure A).op.whiskerLeft (c.ι.app d) ψ)))
        ((arrowOpNullhomotopy A).mapNullhomotopy
          ((Arrow.nullhomotopyStructure A).op.whiskerLeft (c.ι.app d) ψ)) := by
      rw [(arrowOpNullhomotopy A).map_congr]
      exact heq_congr_eq _ _
    exact ((Arrow.nullhomotopyStructure A).op.congr_eq_iff_heq (ht d)).1 <|
      (arrowOp_mapNullhomotopy_bijective A (τ.toNatTrans.app d)).injective <|
      eq_of_heq (h0.trans h2)
  · apply (arrowOp_mapNullhomotopy_bijective A t).injective
    dsimp only
    rw [hψeq]
    refine huniq' ((arrowOpNullhomotopy A).mapNullhomotopy ψbar) fun d ↦ ?_
    have h1 : HEq ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft
        ((arrowOpFunctor A).map (c.ι.app d)) ((arrowOpNullhomotopy A).mapNullhomotopy ψbar))
        ((arrowOpNullhomotopy A).mapNullhomotopy
          ((Arrow.nullhomotopyStructure A).op.whiskerLeft (c.ι.app d) ψbar)) := by
      rw [(arrowOpNullhomotopy A).map_whiskerLeft]
      exact (heq_congr_eq _ _).symm
    exact h1.trans (heq_mapNullhomotopy_of_heq (arrowOpNullhomotopy A) (ht d) (hψbar d))

/-- Any functor whose images of finite limits are `Θ`-strong finite limits automatically preserves
finite limits. -/
theorem preservesFiniteLimits_of_isStrongLimit {C : Type u₁} [Category.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] (Θ : NullhomotopyStructure.{wθ} B) (F : C ⥤ B)
    (hStrong : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ C)
      {c : Cone K}, IsLimit c → IsStrongLimit Θ (F.mapCone c)) :
    PreservesFiniteLimits F where
  preservesFiniteLimits J _ _ :=
    ⟨fun {_} ↦ ⟨fun hc ↦ ((isStrongLimit_iff Θ _).1 (hStrong J _ hc)).1⟩⟩

variable {A : Type u} [Category.{v} A]

/-- In `(A, ofIsTerminal hT)`, the terminal object `T` is `Θ_*`-strong. -/
theorem isStrongTerminal_ofIsTerminal {T : A} (hT : IsTerminal T) :
    IsStrongTerminal (ofIsTerminal hT) hT := by
  rw [isStrongTerminal_iff_isStrongInitial_op]
  have hs := isStrongInitial_ofIsInitial hT.op
  rw [isStrongInitial_iff_isOrthogonal] at hs ⊢
  intro X
  exact (NullhomotopyStructure.isOrthogonal_iff_of_iso (ofIsTerminalOpIsoOfIsInitial hT) _ _).2
    (hs X)

/-- In `(A, ofIsTerminal hT)`, every pullback square is `Θ_*`-strong. -/
theorem isStrongPullback_ofIsTerminal {T : A} (hT : IsTerminal T) {P X Y Z : A}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hp : IsPullback fst snd f g) :
    (ofIsTerminal hT).IsStrongPullback fst snd f g := by
  rw [← isStrongPushout_op_iff]
  exact (NullhomotopyStructure.isStrongPushout_iff_of_iso
    (ofIsTerminalOpIsoOfIsInitial hT) _ _ _ _).2 (isStrongPushout_ofIsInitial hT.op hp.op)

/-- In `(A, ofTerminal A)`, every finite limit cone is `Θ_*`-strong. -/
theorem isStrongLimit_ofTerminal [HasFiniteLimits A] {J : Type w} [SmallCategory J]
    [FinCategory J] (K : J ⥤ A) {c : Cone K} (hc : IsLimit c) :
    IsStrongLimit (ofTerminal A) c := by
  rw [isStrongLimit_iff_isStrongColimit_op]
  exact IsStrongColimit.of_iso (ofTerminalOpIsoOfInitial A).symm
    (isStrongColimit_ofInitial K.op (isLimitEquivIsColimitOp hc))

/-- If `A` has finite limits, then `Arrow A` has finite limits (computed levelwise). -/
theorem hasFiniteLimits_arrow [HasFiniteLimits A] : HasFiniteLimits (Arrow A) :=
  inferInstance

/-- In `(Arrow A, Arrow.nullhomotopyStructure A)`, any terminal object is `Θ_Δ`-strong. -/
theorem isStrongTerminal_arrow [HasTerminal A] {T : Arrow A} (hT : IsTerminal T) :
    IsStrongTerminal (Arrow.nullhomotopyStructure A) hT := by
  rw [isStrongTerminal_iff_isStrongInitial_op, isStrongInitial_iff_isOrthogonal]
  intro X
  have hI : IsInitial ((arrowOpFunctor A).obj (Opposite.op T)) :=
    IsInitial.ofUniqueHom
      (fun Y ↦ (arrowOpFunctor A).map (hT.from ((arrowOpInvFunctor A).obj Y).unop).op)
      (fun Y m ↦ by
        have hm : (arrowOpInvFunctor A).map m =
            (hT.from ((arrowOpInvFunctor A).obj Y).unop).op :=
          Quiver.Hom.unop_inj (hT.hom_ext _ _)
        have hmap := congrArg (arrowOpFunctor A).map hm
        exact (show m = (arrowOpFunctor A).map ((arrowOpInvFunctor A).map m) by
          apply Arrow.hom_ext <;> rfl).trans hmap)
  have hs := (isStrongInitial_iff_isOrthogonal _ _).1 (isStrongInitial_arrow hI)
    ((arrowOpFunctor A).obj X)
  intro h
  have hbij := arrowOp_mapNullhomotopy_bijective A h
  have hO := hs ((arrowOpFunctor A).map h)
  refine ⟨⟨(arrowOpInvNullhomotopy A).mapNullhomotopy hO.1.some⟩,
    ⟨fun φ ψ ↦ hbij.injective (hO.2.elim _ _)⟩⟩

/-- In `(Arrow A, Arrow.nullhomotopyStructure A)`, every pullback square is `Θ_Δ`-strong. -/
theorem isStrongPullback_arrow [HasPullbacks A] {P X Y Z : Arrow A}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hp : IsPullback fst snd f g) :
    (Arrow.nullhomotopyStructure A).IsStrongPullback fst snd f g := by
  have : (arrowOpFunctor A).IsEquivalence := isEquivalence_arrowOpFunctor A
  rw [← isStrongPushout_op_iff]
  have hpOp : IsPushout ((arrowOpFunctor A).map g.op) ((arrowOpFunctor A).map f.op)
      ((arrowOpFunctor A).map snd.op) ((arrowOpFunctor A).map fst.op) :=
    hp.op.map (arrowOpFunctor A)
  have hs := isStrongPushout_arrow hpOp
  refine (NullhomotopyStructure.isStrongPushout_iff _ _ _ _ _).2
    ⟨hp.op, fun W h φ ψ hcompat ↦ ?_⟩
  have hcompat' : HEq ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft
      ((arrowOpFunctor A).map g.op) ((arrowOpNullhomotopy A).mapNullhomotopy φ))
      ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft
      ((arrowOpFunctor A).map f.op) ((arrowOpNullhomotopy A).mapNullhomotopy ψ)) := by
    have hL : HEq ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft ((arrowOpFunctor A).map g.op)
        ((arrowOpNullhomotopy A).mapNullhomotopy φ))
        ((arrowOpNullhomotopy A).mapNullhomotopy
          ((Arrow.nullhomotopyStructure A).op.whiskerLeft g.op φ)) := by
      rw [(arrowOpNullhomotopy A).map_whiskerLeft]; exact (heq_congr_eq _ _).symm
    have hR : HEq ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft ((arrowOpFunctor A).map f.op)
        ((arrowOpNullhomotopy A).mapNullhomotopy ψ))
        ((arrowOpNullhomotopy A).mapNullhomotopy
          ((Arrow.nullhomotopyStructure A).op.whiskerLeft f.op ψ)) := by
      rw [(arrowOpNullhomotopy A).map_whiskerLeft]; exact (heq_congr_eq _ _).symm
    have hw : g.op ≫ snd.op ≫ h = f.op ≫ fst.op ≫ h := by
      rw [← Category.assoc, hp.op.w, Category.assoc]
    exact hL.trans
      ((heq_mapNullhomotopy_of_heq (arrowOpNullhomotopy A) hw hcompat).trans hR.symm)
  let φ' : (Arrow.nullhomotopyStructure Aᵒᵖ).hom
      ((arrowOpFunctor A).map snd.op ≫ (arrowOpFunctor A).map h) :=
    (Arrow.nullhomotopyStructure Aᵒᵖ).congr ((arrowOpFunctor A).map_comp _ _)
      ((arrowOpNullhomotopy A).mapNullhomotopy φ)
  let ψ' : (Arrow.nullhomotopyStructure Aᵒᵖ).hom
      ((arrowOpFunctor A).map fst.op ≫ (arrowOpFunctor A).map h) :=
    (Arrow.nullhomotopyStructure Aᵒᵖ).congr ((arrowOpFunctor A).map_comp _ _)
      ((arrowOpNullhomotopy A).mapNullhomotopy ψ)
  have hcompat'' : HEq ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft
      ((arrowOpFunctor A).map g.op) φ')
      ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft
      ((arrowOpFunctor A).map f.op) ψ') :=
    (heq_whiskerLeft_congr_eq rfl ((arrowOpFunctor A).map_comp _ _).symm
      (heq_congr_eq _ _)).trans <|
      hcompat'.trans
        (heq_whiskerLeft_congr_eq rfl ((arrowOpFunctor A).map_comp _ _) (heq_congr_eq _ _).symm)
  obtain ⟨_, hs2⟩ := (NullhomotopyStructure.isStrongPushout_iff _ _ _ _ _).1 hs
  obtain ⟨lam', ⟨hL', hR'⟩, huniq'⟩ := hs2 ((arrowOpFunctor A).map h) φ' ψ' hcompat''
  let lam : (Arrow.nullhomotopyStructure A).op.hom h :=
    (arrowOpInvNullhomotopy A).mapNullhomotopy lam'
  have hlam : (arrowOpNullhomotopy A).mapNullhomotopy lam = lam' := rfl
  refine ⟨lam, ⟨?_, ?_⟩, fun lbar ⟨hlL, hlR⟩ ↦ ?_⟩
  · apply (arrowOp_mapNullhomotopy_bijective A (snd.op ≫ h)).injective
    dsimp only
    rw [(arrowOpNullhomotopy A).map_whiskerLeft, hlam]
    change (Arrow.nullhomotopyStructure Aᵒᵖ).congr _
      ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft ((arrowOpFunctor A).map snd.op) lam') = _
    rw [hL']
    exact eq_of_heq ((heq_congr_eq _ _).trans (heq_congr_eq _ _))
  · apply (arrowOp_mapNullhomotopy_bijective A (fst.op ≫ h)).injective
    dsimp only
    rw [(arrowOpNullhomotopy A).map_whiskerLeft, hlam]
    change (Arrow.nullhomotopyStructure Aᵒᵖ).congr _
      ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft ((arrowOpFunctor A).map fst.op) lam') = _
    rw [hR']
    exact eq_of_heq ((heq_congr_eq _ _).trans (heq_congr_eq _ _))
  · apply (arrowOp_mapNullhomotopy_bijective A h).injective
    dsimp only
    rw [hlam]
    refine huniq' ((arrowOpNullhomotopy A).mapNullhomotopy lbar) ⟨?_, ?_⟩
    · apply eq_of_heq
      have h1 := congrArg (arrowOpNullhomotopy A).mapNullhomotopy hlL
      rw [(arrowOpNullhomotopy A).map_whiskerLeft] at h1
      change (Arrow.nullhomotopyStructure Aᵒᵖ).congr _
        ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft ((arrowOpFunctor A).map snd.op)
          ((arrowOpNullhomotopy A).mapNullhomotopy lbar)) = _ at h1
      exact (heq_congr_eq _ _).symm.trans ((heq_of_eq h1).trans (heq_congr_eq _ _).symm)
    · apply eq_of_heq
      have h1 := congrArg (arrowOpNullhomotopy A).mapNullhomotopy hlR
      rw [(arrowOpNullhomotopy A).map_whiskerLeft] at h1
      change (Arrow.nullhomotopyStructure Aᵒᵖ).congr _
        ((Arrow.nullhomotopyStructure Aᵒᵖ).whiskerLeft ((arrowOpFunctor A).map fst.op)
          ((arrowOpNullhomotopy A).mapNullhomotopy lbar)) = _ at h1
      exact (heq_congr_eq _ _).symm.trans ((heq_of_eq h1).trans (heq_congr_eq _ _).symm)

/-- In `(Arrow A, Arrow.nullhomotopyStructure A)`, every finite limit cone is `Θ_Δ`-strong. -/
theorem isStrongLimit_arrow [HasFiniteLimits A] {J : Type w} [SmallCategory J] [FinCategory J]
    (K : J ⥤ Arrow A) {c : Cone K} (hc : IsLimit c) :
    IsStrongLimit (Arrow.nullhomotopyStructure A) c := by
  have : (arrowOpFunctor A).IsEquivalence := isEquivalence_arrowOpFunctor A
  rw [isStrongLimit_iff_isStrongColimit_op]
  refine isStrongColimit_mapCocone_arrowOp ?_
  have hcOp : IsColimit ((arrowOpFunctor A).mapCocone c.op) :=
    isColimitOfPreserves (arrowOpFunctor A) (isLimitEquivIsColimitOp hc)
  exact isStrongColimit_arrow (K.op ⋙ arrowOpFunctor A) hcOp

/-- `lambdaFunctor A` preserves finite limits whenever `A` has finite limits. -/
noncomputable instance instPreservesFiniteLimitsLambdaFunctor (A : Type u) [Category.{v} A]
    [HasFiniteLimits A] : PreservesFiniteLimits (lambdaFunctor A) where
  preservesFiniteLimits J _ _ := by
    have : (arrowOpFunctor A).IsEquivalence := isEquivalence_arrowOpFunctor A
    have hComp : PreservesFiniteColimits ((lambdaFunctor A).op ⋙ arrowOpFunctor A) :=
      preservesFiniteColimits_of_natIso (lambdaOpCompArrowOpIsoGamma A).symm
    refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    have hcOp : IsColimit (((lambdaFunctor A).op ⋙ arrowOpFunctor A).mapCocone c.op) :=
      isColimitOfPreserves ((lambdaFunctor A).op ⋙ arrowOpFunctor A)
        (isLimitEquivIsColimitOp hc)
    have hcMap : IsColimit ((arrowOpFunctor A).mapCocone ((lambdaFunctor A).op.mapCocone c.op)) :=
      IsColimit.ofIsoColimit hcOp (Cocone.ext (Iso.refl _) (by simp))
    have hcRefl : IsColimit ((lambdaFunctor A).op.mapCocone c.op) :=
      isColimitOfReflects (arrowOpFunctor A) hcMap
    have hcConeOp : IsColimit ((lambdaFunctor A).mapCone c).op :=
      IsColimit.ofIsoColimit hcRefl (Cocone.ext (Iso.refl _) (by simp))
    exact ⟨isLimitEquivIsColimitOp.symm hcConeOp⟩

end DualEnrichedLimits

/-! ## Universal extension `arrowExtDual` along `Λ : A ⥤ Arrow A` -/

section ArrowExtDual

universe w' w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable (Θ : NullhomotopyStructure.{w} B) (F : A ⥤ B)

private lemma hCokOpOfHKer
    (hKer : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (N : B) (n : N ⟶ F.obj X) (ν : Θ.hom (n ≫ F.map a)),
        Θ.IsStrongHomotopyKernel n (F.map a) ν) :
    ∀ ⦃X Y : Aᵒᵖ⦄ (a : X ⟶ Y),
      ∃ (Q : Bᵒᵖ) (q : F.op.obj Y ⟶ Q) (θ : Θ.op.hom (F.op.map a ≫ q)),
        Θ.op.IsStrongHomotopyCokernel (F.op.map a) q θ := fun _ _ a ↦ by
  obtain ⟨N, n, ν, hN⟩ := hKer a.unop
  exact ⟨Opposite.op N, n.op, ν, (isStrongHomotopyCokernel_op_iff Θ n (F.map a.unop) ν).2 hN⟩

/-- The dual universal extension `(Arrow A, Θ_Δ) → (B, Θ)` along `lambdaFunctor A`, constructed
via opposite duality from `arrowExt` on `F.op`. -/
noncomputable def arrowExtDual
    (hKer : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
      ∃ (N : B) (n : N ⟶ F.obj X) (ν : Θ.hom (n ≫ F.map a)),
        Θ.IsStrongHomotopyKernel n (F.map a) ν) :
    NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ :=
  ((arrowOpNullhomotopy A).comp (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer))).unop

variable (hKer : ∀ ⦃X Y : A⦄ (a : X ⟶ Y),
  ∃ (N : B) (n : N ⟶ F.obj X) (ν : Θ.hom (n ≫ F.map a)),
    Θ.IsStrongHomotopyKernel n (F.map a) ν)

private lemma arrowExtDual_op :
    (arrowExtDual Θ F hKer).op =
      (arrowOpNullhomotopy A).comp (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)) :=
  NullhomotopyFunctor.unop_op _

private lemma preservesHomotopyCokernels_arrowOp {C : Type u₁} [Category.{v₁} C] :
    PreservesHomotopyCokernels (arrowOpNullhomotopy C) := by
  have hinv_map : ∀ {a b : (Arrow C)ᵒᵖ} (k : a ⟶ b),
      (arrowOpInvFunctor C).map ((arrowOpFunctor C).map k) = k :=
    fun _ ↦ Quiver.Hom.unop_inj (by apply Arrow.hom_ext <;> rfl)
  have hmap_inv : ∀ {a b : Arrow Cᵒᵖ} (k : a ⟶ b),
      (arrowOpFunctor C).map ((arrowOpInvFunctor C).map k) = k :=
    fun _ ↦ by apply Arrow.hom_ext <;> rfl
  intro X Y Q g q θ hc Z (h : (arrowOpFunctor C).obj Y ⟶ Z)
    (ψ : (Arrow.nullhomotopyStructure Cᵒᵖ).hom ((arrowOpFunctor C).map g ≫ h))
  change ∃! h' : (arrowOpFunctor C).obj Q ⟶ Z,
    (arrowOpFunctor C).map q ≫ h' = h ∧
      HEq ((Arrow.nullhomotopyStructure Cᵒᵖ).whiskerRight
        ((Arrow.nullhomotopyStructure Cᵒᵖ).congr ((arrowOpFunctor C).map_comp g q)
          ((arrowOpNullhomotopy C).mapNullhomotopy θ)) h') ψ
  let h' : Y ⟶ (arrowOpInvFunctor C).obj Z := (arrowOpInvFunctor C).map h
  have hgh' : (arrowOpInvNullhomotopy C).toFunctor.map ((arrowOpFunctor C).map g ≫ h) = g ≫ h' :=
    ((arrowOpInvFunctor C).map_comp _ _).trans (congrArg (· ≫ h') (hinv_map g))
  let ψ' : (Arrow.nullhomotopyStructure C).op.hom (g ≫ h') :=
    (Arrow.nullhomotopyStructure C).op.congr hgh'
      ((arrowOpInvNullhomotopy C).mapNullhomotopy ψ)
  have h1 : HEq ((arrowOpNullhomotopy C).mapNullhomotopy ψ') ψ :=
    (heq_mapNullhomotopy_of_heq (arrowOpNullhomotopy C) hgh'.symm (heq_congr_eq hgh' _)).trans
      HEq.rfl
  obtain ⟨u, ⟨hu, huψ⟩, huniq⟩ := hc h' ψ'
  refine ⟨(arrowOpFunctor C).map u, ⟨?_, ?_⟩, ?_⟩
  · exact ((arrowOpFunctor C).map_comp q u).symm.trans
      ((congrArg (arrowOpFunctor C).map hu).trans (hmap_inv h))
  · have hstep : HEq ((Arrow.nullhomotopyStructure Cᵒᵖ).whiskerRight
        ((arrowOpNullhomotopy C).mapNullhomotopy θ) ((arrowOpFunctor C).map u))
        ((arrowOpNullhomotopy C).mapNullhomotopy
          ((Arrow.nullhomotopyStructure C).op.whiskerRight θ u)) := by
      rw [(arrowOpNullhomotopy C).map_whiskerRight]
      exact (heq_congr_eq _ _).symm
    have heq : (g ≫ q) ≫ u = g ≫ h' := by rw [Category.assoc, hu]
    have hstep2 := heq_mapNullhomotopy_of_heq (arrowOpNullhomotopy C) heq huψ
    exact (heq_whiskerRight_congr_eq ((arrowOpFunctor C).map_comp g q).symm
      (heq_congr_eq _ _) rfl).trans (hstep.trans (hstep2.trans h1))
  · rintro v ⟨hv, hvψ⟩
    have hv' : q ≫ (arrowOpInvFunctor C).map v = h' := by
      have hmap := congrArg (arrowOpInvFunctor C).map hv
      rw [(arrowOpInvFunctor C).map_comp, hinv_map] at hmap
      exact hmap
    have hvψ' : HEq ((Arrow.nullhomotopyStructure C).op.whiskerRight θ
        ((arrowOpInvFunctor C).map v)) ψ' := by
      have hL : HEq ((arrowOpInvNullhomotopy C).mapNullhomotopy
          ((Arrow.nullhomotopyStructure Cᵒᵖ).whiskerRight
            ((Arrow.nullhomotopyStructure Cᵒᵖ).congr ((arrowOpFunctor C).map_comp g q)
              ((arrowOpNullhomotopy C).mapNullhomotopy θ)) v))
          ((Arrow.nullhomotopyStructure C).op.whiskerRight θ ((arrowOpInvFunctor C).map v)) := by
        rw [(arrowOpInvNullhomotopy C).map_whiskerRight]
        refine (heq_congr_eq _ _).trans ?_
        refine heq_whiskerRight_congr_eq (hinv_map (g ≫ q)) ?_ rfl
        exact (heq_mapNullhomotopy_of_heq (arrowOpInvNullhomotopy C)
          ((arrowOpFunctor C).map_comp g q).symm (heq_congr_eq _ _)).trans HEq.rfl
      have hcomp : ((arrowOpFunctor C).map g ≫ (arrowOpFunctor C).map q) ≫ v =
          (arrowOpFunctor C).map g ≫ h := by rw [Category.assoc, hv]
      have hR := (heq_mapNullhomotopy_of_heq (arrowOpInvNullhomotopy C) hcomp hvψ).trans
        (heq_congr_eq hgh' ((arrowOpInvNullhomotopy C).mapNullhomotopy ψ)).symm
      exact hL.symm.trans hR
    have heq := huniq ((arrowOpInvFunctor C).map v) ⟨hv', hvψ'⟩
    exact (hmap_inv v).symm.trans (congrArg (arrowOpFunctor C).map heq)

private lemma preservesHomotopyCokernels_arrowOpInv {C : Type u₁} [Category.{v₁} C] :
    PreservesHomotopyCokernels (arrowOpInvNullhomotopy C) := by
  have hinv_map : ∀ {a b : (Arrow C)ᵒᵖ} (k : a ⟶ b),
      (arrowOpInvFunctor C).map ((arrowOpFunctor C).map k) = k :=
    fun _ ↦ Quiver.Hom.unop_inj (by apply Arrow.hom_ext <;> rfl)
  have hmap_inv : ∀ {a b : Arrow Cᵒᵖ} (k : a ⟶ b),
      (arrowOpFunctor C).map ((arrowOpInvFunctor C).map k) = k :=
    fun _ ↦ by apply Arrow.hom_ext <;> rfl
  intro X Y Q g q θ hc Z (h : (arrowOpInvFunctor C).obj Y ⟶ Z)
    (ψ : (Arrow.nullhomotopyStructure C).op.hom ((arrowOpInvFunctor C).map g ≫ h))
  change ∃! h' : (arrowOpInvFunctor C).obj Q ⟶ Z,
    (arrowOpInvFunctor C).map q ≫ h' = h ∧
      HEq ((Arrow.nullhomotopyStructure C).op.whiskerRight
        ((Arrow.nullhomotopyStructure C).op.congr ((arrowOpInvFunctor C).map_comp g q)
          ((arrowOpInvNullhomotopy C).mapNullhomotopy θ)) h') ψ
  let h' : Y ⟶ (arrowOpFunctor C).obj Z := (arrowOpFunctor C).map h
  have hgh' : (arrowOpNullhomotopy C).toFunctor.map ((arrowOpInvFunctor C).map g ≫ h) = g ≫ h' :=
    ((arrowOpFunctor C).map_comp _ _).trans (congrArg (· ≫ h') (hmap_inv g))
  let ψ' : (Arrow.nullhomotopyStructure Cᵒᵖ).hom (g ≫ h') :=
    (Arrow.nullhomotopyStructure Cᵒᵖ).congr hgh'
      ((arrowOpNullhomotopy C).mapNullhomotopy ψ)
  have h1 : HEq ((arrowOpInvNullhomotopy C).mapNullhomotopy ψ') ψ :=
    (heq_mapNullhomotopy_of_heq (arrowOpInvNullhomotopy C) hgh'.symm (heq_congr_eq hgh' _)).trans
      HEq.rfl
  obtain ⟨u, ⟨hu, huψ⟩, huniq⟩ := hc h' ψ'
  refine ⟨(arrowOpInvFunctor C).map u, ⟨?_, ?_⟩, ?_⟩
  · exact ((arrowOpInvFunctor C).map_comp q u).symm.trans
      ((congrArg (arrowOpInvFunctor C).map hu).trans (hinv_map h))
  · have hstep : HEq ((Arrow.nullhomotopyStructure C).op.whiskerRight
        ((arrowOpInvNullhomotopy C).mapNullhomotopy θ) ((arrowOpInvFunctor C).map u))
        ((arrowOpInvNullhomotopy C).mapNullhomotopy
          ((Arrow.nullhomotopyStructure Cᵒᵖ).whiskerRight θ u)) := by
      rw [(arrowOpInvNullhomotopy C).map_whiskerRight]
      exact (heq_congr_eq _ _).symm
    have heq : (g ≫ q) ≫ u = g ≫ h' := by rw [Category.assoc, hu]
    have hstep2 := heq_mapNullhomotopy_of_heq (arrowOpInvNullhomotopy C) heq huψ
    exact (heq_whiskerRight_congr_eq ((arrowOpInvFunctor C).map_comp g q).symm
      (heq_congr_eq _ _) rfl).trans (hstep.trans (hstep2.trans h1))
  · rintro v ⟨hv, hvψ⟩
    have hv' : q ≫ (arrowOpFunctor C).map v = h' := by
      have hmap := congrArg (arrowOpFunctor C).map hv
      rw [(arrowOpFunctor C).map_comp, hmap_inv] at hmap
      exact hmap
    have hvψ' : HEq ((Arrow.nullhomotopyStructure Cᵒᵖ).whiskerRight θ
        ((arrowOpFunctor C).map v)) ψ' := by
      have hL : HEq ((arrowOpNullhomotopy C).mapNullhomotopy
          ((Arrow.nullhomotopyStructure C).op.whiskerRight
            ((Arrow.nullhomotopyStructure C).op.congr ((arrowOpInvFunctor C).map_comp g q)
              ((arrowOpInvNullhomotopy C).mapNullhomotopy θ)) v))
          ((Arrow.nullhomotopyStructure Cᵒᵖ).whiskerRight θ ((arrowOpFunctor C).map v)) := by
        rw [(arrowOpNullhomotopy C).map_whiskerRight]
        refine (heq_congr_eq _ _).trans ?_
        refine heq_whiskerRight_congr_eq (hmap_inv (g ≫ q)) ?_ rfl
        exact (heq_mapNullhomotopy_of_heq (arrowOpNullhomotopy C)
          ((arrowOpInvFunctor C).map_comp g q).symm (heq_congr_eq _ _)).trans HEq.rfl
      have hcomp : ((arrowOpInvFunctor C).map g ≫ (arrowOpInvFunctor C).map q) ≫ v =
          (arrowOpInvFunctor C).map g ≫ h := by rw [Category.assoc, hv]
      have hR := (heq_mapNullhomotopy_of_heq (arrowOpNullhomotopy C) hcomp hvψ).trans
        (heq_congr_eq hgh' ((arrowOpNullhomotopy C).mapNullhomotopy ψ)).symm
      exact hL.symm.trans hR
    have heq := huniq ((arrowOpFunctor C).map v) ⟨hv', hvψ'⟩
    exact (hinv_map v).symm.trans (congrArg (arrowOpInvFunctor C).map heq)

private lemma sendsHomotopyCokernelsToStrong_comp {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂]
    [Category C₃] {Θ₁ : NullhomotopyStructure C₁} {Θ₂ : NullhomotopyStructure C₂}
    {Θ₃ : NullhomotopyStructure C₃}
    (M : NullhomotopyFunctor Θ₁ Θ₂) (N : NullhomotopyFunctor Θ₂ Θ₃)
    (hM : PreservesHomotopyCokernels M) (hN : SendsHomotopyCokernelsToStrong N) :
    SendsHomotopyCokernelsToStrong (M.comp N) := by
  intro X Y Q g q θ hc
  have h := hN (hM hc)
  simp only [NullhomotopyFunctor.comp_mapNullhomotopy] at h ⊢
  rw [N.map_congr, NullhomotopyStructure.congr_congr] at h
  exact h

private lemma preservesHomotopyCokernels_comp {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂]
    [Category C₃] {Θ₁ : NullhomotopyStructure C₁} {Θ₂ : NullhomotopyStructure C₂}
    {Θ₃ : NullhomotopyStructure C₃}
    (M : NullhomotopyFunctor Θ₁ Θ₂) (N : NullhomotopyFunctor Θ₂ Θ₃)
    (hM : PreservesHomotopyCokernels M) (hN : PreservesHomotopyCokernels N) :
    PreservesHomotopyCokernels (M.comp N) := by
  intro X Y Q g q θ hc
  have h := hN (hM hc)
  simp only [NullhomotopyFunctor.comp_mapNullhomotopy] at h ⊢
  rw [N.map_congr, NullhomotopyStructure.congr_congr] at h
  exact h

private lemma isStrongPullback_of_iso_cone {P P' X Y Z : B}
    {fst : P ⟶ X} {snd : P ⟶ Y} {fst' : P' ⟶ X} {snd' : P' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (e : P' ≅ P) (h1 : e.hom ≫ fst = fst') (h2 : e.hom ≫ snd = snd')
    (hp : Θ.IsStrongPullback fst snd f g) : Θ.IsStrongPullback fst' snd' f g := by
  obtain ⟨hp0, hpStrong⟩ := (Θ.isStrongPullback_iff fst snd f g).1 hp
  have hp' : IsPullback fst' snd' f g := by
    have hfac1 : ∀ s : PullbackCone f g,
        (hp0.lift s.fst s.snd s.condition ≫ e.inv) ≫ fst' = s.fst := fun s ↦ by
      rw [Category.assoc, ← h1, ← Category.assoc e.inv e.hom fst, e.inv_hom_id,
        Category.id_comp, hp0.lift_fst]
    have hfac2 : ∀ s : PullbackCone f g,
        (hp0.lift s.fst s.snd s.condition ≫ e.inv) ≫ snd' = s.snd := fun s ↦ by
      rw [Category.assoc, ← h2, ← Category.assoc e.inv e.hom snd, e.inv_hom_id,
        Category.id_comp, hp0.lift_snd]
    have huniq : ∀ (s : PullbackCone f g) (m : s.pt ⟶ P'),
        m ≫ fst' = s.fst → m ≫ snd' = s.snd →
          m = hp0.lift s.fst s.snd s.condition ≫ e.inv := fun s m hm1 hm2 ↦ by
      rw [Iso.eq_comp_inv]
      exact hp0.hom_ext (by rw [Category.assoc, h1, hm1, hp0.lift_fst])
        (by rw [Category.assoc, h2, hm2, hp0.lift_snd])
    exact IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk fst' snd' (by rw [← h1, ← h2, Category.assoc, hp0.w, Category.assoc]))
      fun s ↦ ⟨hp0.lift s.fst s.snd s.condition ≫ e.inv, hfac1 s, hfac2 s,
        fun {m} hm1 hm2 ↦ huniq s m hm1 hm2⟩)
  refine (Θ.isStrongPullback_iff fst' snd' f g).2 ⟨hp', fun W h φ ψ hcompat ↦ ?_⟩
  have hL : (h ≫ e.hom) ≫ fst = h ≫ fst' := by rw [Category.assoc, h1]
  have hR : (h ≫ e.hom) ≫ snd = h ≫ snd' := by rw [Category.assoc, h2]
  let φ₁ : Θ.hom ((h ≫ e.hom) ≫ fst) := Θ.congr hL.symm φ
  let ψ₁ : Θ.hom ((h ≫ e.hom) ≫ snd) := Θ.congr hR.symm ψ
  have hcompat₁ : HEq (Θ.whiskerRight φ₁ f) (Θ.whiskerRight ψ₁ g) :=
    (heq_whiskerRight_congr_eq hL (heq_congr_eq _ _) rfl).trans <|
      hcompat.trans (heq_whiskerRight_congr_eq hR.symm (heq_congr_eq _ _).symm rfl)
  obtain ⟨lam₁, ⟨hlamL, hlamR⟩, huniq⟩ := hpStrong (h ≫ e.hom) φ₁ ψ₁ hcompat₁
  have hhe : (h ≫ e.hom) ≫ e.inv = h := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  refine ⟨Θ.congr hhe (Θ.whiskerRight lam₁ e.inv), ⟨?_, ?_⟩, fun lam' ⟨hl', hr'⟩ ↦ ?_⟩
  · apply eq_of_heq
    refine (heq_whiskerRight_congr_eq hhe.symm
      (heq_congr_eq hhe (Θ.whiskerRight lam₁ e.inv)) rfl).trans <|
      (heq_whiskerRight_comp lam₁ e.inv fst').symm.trans ?_
    have hinv : e.inv ≫ fst' = fst := by
      rw [← h1, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    exact (heq_whiskerRight_congr_eq rfl HEq.rfl hinv).trans <|
      (heq_of_eq hlamL).trans (heq_congr_eq _ _)
  · apply eq_of_heq
    refine (heq_whiskerRight_congr_eq hhe.symm
      (heq_congr_eq hhe (Θ.whiskerRight lam₁ e.inv)) rfl).trans <|
      (heq_whiskerRight_comp lam₁ e.inv snd').symm.trans ?_
    have hinv : e.inv ≫ snd' = snd := by
      rw [← h2, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    exact (heq_whiskerRight_congr_eq rfl HEq.rfl hinv).trans <|
      (heq_of_eq hlamR).trans (heq_congr_eq _ _)
  · have hlam'eq : Θ.whiskerRight lam' e.hom = lam₁ := by
      refine huniq (Θ.whiskerRight lam' e.hom) ⟨?_, ?_⟩
      · apply eq_of_heq
        refine (heq_whiskerRight_comp lam' e.hom fst).symm.trans ?_
        exact (heq_whiskerRight_congr_eq rfl HEq.rfl h1).trans <|
          (heq_of_eq hl').trans (heq_congr_eq _ _).symm
      · apply eq_of_heq
        refine (heq_whiskerRight_comp lam' e.hom snd).symm.trans ?_
        exact (heq_whiskerRight_congr_eq rfl HEq.rfl h2).trans <|
          (heq_of_eq hr').trans (heq_congr_eq _ _).symm
    apply eq_of_heq
    rw [← hlam'eq]
    have hstep : HEq (Θ.whiskerRight (Θ.whiskerRight lam' e.hom) e.inv) lam' :=
      (heq_whiskerRight_comp lam' e.hom e.inv).symm.trans <|
        (heq_whiskerRight_congr_eq rfl HEq.rfl e.hom_inv_id).trans (heq_whiskerRight_id lam')
    exact hstep.symm.trans (heq_congr_eq hhe _).symm

private noncomputable def opInitOfTerm [HasTerminal A] (hTerm : IsTerminal (F.obj (⊤_ A))) :
    IsInitial (F.op.obj (⊥_ Aᵒᵖ)) :=
  hTerm.op.ofIso (F.op.mapIso (terminalIsTerminal.op.uniqueUpToIso initialIsInitial))

private lemma opStrongInitOfTerm [HasTerminal A] {hTerm : IsTerminal (F.obj (⊤_ A))}
    (hsTerm : IsStrongTerminal Θ hTerm) :
    IsStrongInitial Θ.op (opInitOfTerm F hTerm) :=
  (isStrongInitial_iff_of_iso hTerm.op (opInitOfTerm F hTerm)
    (F.op.mapIso (terminalIsTerminal.op.uniqueUpToIso initialIsInitial))).1
    ((isStrongTerminal_iff_isStrongInitial_op Θ hTerm).1 hsTerm)

/-- Extension isomorphism `lambdaFunctor A ⋙ (arrowExtDual Θ F hKer).toFunctor ≅ F` when
`F.obj (⊤_ A)` is `Θ`-strong terminal. -/
noncomputable def lambdaCompArrowExtDualIso [HasTerminal A]
    (hTerm : IsTerminal (F.obj (⊤_ A))) (hsTerm : IsStrongTerminal Θ hTerm) :
    lambdaFunctor A ⋙ (arrowExtDual Θ F hKer).toFunctor ≅ F := by
  let eOp : (lambdaFunctor A ⋙ (arrowExtDual Θ F hKer).toFunctor).op ≅ F.op :=
    Functor.isoWhiskerRight (lambdaOpCompArrowOpIsoGamma A)
        (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor ≪≫
      gammaCompArrowExtIso Θ.op F.op (opInitOfTerm F hTerm)
        (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)
  exact (NatIso.unop eOp).symm

/-- If `A` has pullbacks, `Θ` satisfies reduced interchange, and `F` sends pullbacks in `A` to
`Θ`-strong pullbacks in `B`, then `arrowExtDual Θ F hKer` sends every `Θ_Δ`-homotopy kernel to a
strong `Θ`-homotopy kernel. -/
theorem arrowExtDual_sendsHomotopyKernelsToStrong [HasPullbacks A] [IsReducedInterchange Θ]
    (hPull : ∀ ⦃X Y Z : A⦄ (f : X ⟶ Z) (g : Y ⟶ Z),
      Θ.IsStrongPullback (F.map (pullback.fst f g)) (F.map (pullback.snd f g))
        (F.map f) (F.map g)) :
    SendsHomotopyKernelsToStrong (arrowExtDual Θ F hKer) := by
  rw [sendsHomotopyKernelsToStrong_iff_sendsHomotopyCokernelsToStrong_op, arrowExtDual_op]
  have : IsReducedInterchange Θ.op := (isReducedInterchange_op_iff Θ).2 inferInstance
  refine sendsHomotopyCokernelsToStrong_comp (arrowOpNullhomotopy A)
    (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)) preservesHomotopyCokernels_arrowOp ?_
  refine arrowExt_sendsHomotopyCokernelsToStrong Θ.op F.op (hCokOpOfHKer Θ F hKer)
    fun Z X Y f g ↦ ?_
  have hp : IsPullback (pushout.inr f g).unop (pushout.inl f g).unop g.unop f.unop :=
    (IsPushout.of_hasPushout f g).unop
  let e : (pushout f g).unop ≅ pullback g.unop f.unop :=
    hp.isoPullback
  have hs := isStrongPullback_of_iso_cone Θ (F.mapIso e)
    (by rw [Functor.mapIso_hom, ← F.map_comp, hp.isoPullback_hom_fst])
    (by rw [Functor.mapIso_hom, ← F.map_comp, hp.isoPullback_hom_snd])
    (hPull g.unop f.unop)
  exact (isStrongPushout_op_iff Θ (F.map (pushout.inr f g).unop) (F.map (pushout.inl f g).unop)
    (F.map g.unop) (F.map f.unop)).2 hs

/-- If `A` has finite limits, `Θ` satisfies reduced interchange, and `F` sends finite limits to
`Θ`-strong finite limits, then `arrowExtDual Θ F hKer` sends every finite limit cone in `Arrow A`
to a `Θ`-strong limit cone in `B`. -/
theorem arrowExtDual_isStrongLimit [HasFiniteLimits A] [IsReducedInterchange Θ]
    (hLim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cone K}, IsLimit c → IsStrongLimit Θ (F.mapCone c)) :
    ∀ (J : Type w') [SmallCategory J] [FinCategory J] (K : J ⥤ Arrow A)
      {c : Cone K}, IsLimit c →
      IsStrongLimit Θ ((arrowExtDual Θ F hKer).toFunctor.mapCone c) := by
  have : IsReducedInterchange Θ.op := (isReducedInterchange_op_iff Θ).2 inferInstance
  have : (arrowOpFunctor A).IsEquivalence := isEquivalence_arrowOpFunctor A
  have hColimOp : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ Aᵒᵖ)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ.op (F.op.mapCocone c) := by
    intro J _ _ K c hc
    let cUnop : Cone K.leftOp := Cone.mk (Opposite.unop c.pt)
      { app d := (c.ι.app d.unop).unop
        naturality {X Y} f := Quiver.Hom.op_inj (by
          have hw := c.w f.unop
          simp [hw]) }
    let sOp (s : Cone K.leftOp) : Cocone K :=
      Cocone.mk (Opposite.op s.pt)
        { app d := (s.π.app (Opposite.op d)).op
          naturality {_ _} f := Quiver.Hom.unop_inj (by simpa using s.w f.op) }
    have hcUnop : IsLimit cUnop :=
      IsLimit.mk (fun s ↦ (hc.desc (sOp s)).unop)
        (fun s d ↦ Quiver.Hom.op_inj (by
          have hfac := hc.fac (sOp s) d.unop
          simp [cUnop, sOp, hfac]))
        (fun s m hm ↦ Quiver.Hom.op_inj (hc.uniq (sOp s) m.op (fun d ↦ Quiver.Hom.unop_inj (by
          simpa [cUnop, sOp] using hm (Opposite.op d)))))
    have hsUnop : IsStrongLimit Θ (F.mapCone cUnop) := hLim Jᵒᵖ K.leftOp hcUnop
    have hsOp : IsStrongColimit Θ.op (F.mapCone cUnop).op :=
      (isStrongLimit_iff_isStrongColimit_op Θ (F.mapCone cUnop)).1 hsUnop
    let eEq : Jᵒᵖᵒᵖ ≌ J := CategoryTheory.opOpEquivalence J
    have hsW : IsStrongColimit Θ.op ((F.op.mapCocone c).whisker eEq.functor) := by
      let eNat : (K.leftOp ⋙ F).op ≅ eEq.functor ⋙ (K ⋙ F.op) :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [eEq])
      have hcIso : (F.op.mapCocone c).whisker eEq.functor ≅
          (Cocone.precompose eNat.inv).obj (F.mapCone cUnop).op :=
        Cocone.ext (Iso.refl _) (fun d ↦ by simp [eNat, cUnop, eEq])
      exact IsStrongColimit.of_natIso eNat hcIso hsOp
    exact IsStrongColimit.of_equiv eEq hsW
  intro J _ _ K c hc
  rw [isStrongLimit_iff_isStrongColimit_op]
  have hcOp : IsColimit ((arrowOpFunctor A).mapCocone c.op) :=
    isColimitOfPreserves (arrowOpFunctor A) (isLimitEquivIsColimitOp hc)
  have hs := arrowExt_isStrongColimit Θ.op F.op (hCokOpOfHKer Θ F hKer) hColimOp
    (K.op ⋙ arrowOpFunctor A) hcOp
  let eNat : (K.op ⋙ arrowOpFunctor A) ⋙ (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor ≅
      (K ⋙ (arrowExtDual Θ F hKer).toFunctor).op :=
    Iso.refl _
  have hcIso : ((arrowExtDual Θ F hKer).toFunctor.mapCone c).op ≅
      (Cocone.precompose eNat.inv).obj
        ((arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.mapCocone
          ((arrowOpFunctor A).mapCocone c.op)) :=
    Cocone.ext (Iso.refl _) (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  exact IsStrongColimit.of_natIso eNat hcIso hs

/-- `arrowExtDual Θ F hKer` preserves finite limits under the dual hypotheses. -/
theorem arrowExtDual_preservesFiniteLimits [HasFiniteLimits A] [IsReducedInterchange Θ]
    (hLim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cone K}, IsLimit c → IsStrongLimit Θ (F.mapCone c)) :
    PreservesFiniteLimits (arrowExtDual Θ F hKer).toFunctor :=
  preservesFiniteLimits_of_isStrongLimit Θ (arrowExtDual Θ F hKer).toFunctor
    (fun J _ _ K _ hc ↦ arrowExtDual_isStrongLimit Θ F hKer hLim J K hc)

private noncomputable def dualExtIsoData [HasTerminal A]
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (e : lambdaFunctor A ⋙ M.toFunctor ≅ F) :
    gammaFunctor Aᵒᵖ ⋙ ((arrowOpInvNullhomotopy A).comp M.op).toFunctor ≅ F.op :=
  Functor.isoWhiskerRight (lambdaOpCompArrowOpIsoGamma A).symm
      ((arrowOpInvNullhomotopy A).comp M.op).toFunctor ≪≫
    (NatIso.op e).symm

private def whiskerLeftIso {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    {Θ₁ : NullhomotopyStructure C₁} {Θ₂ : NullhomotopyStructure C₂}
    {Θ₃ : NullhomotopyStructure C₃}
    (L : NullhomotopyFunctor Θ₁ Θ₂) {G₁ G₂ : NullhomotopyFunctor Θ₂ Θ₃} (e : G₁ ≅ G₂) :
    L.comp G₁ ≅ L.comp G₂ where
  hom := NullhomotopyNatTrans.whiskerLeft L e.hom
  inv := NullhomotopyNatTrans.whiskerLeft L e.inv
  hom_inv_id := NullhomotopyNatTrans.hom_ext fun a ↦
    congrArg (fun τ : G₁ ⟶ G₁ ↦ τ.toNatTrans.app (L.toFunctor.obj a)) e.hom_inv_id
  inv_hom_id := NullhomotopyNatTrans.hom_ext fun a ↦
    congrArg (fun τ : G₂ ⟶ G₂ ↦ τ.toNatTrans.app (L.toFunctor.obj a)) e.inv_hom_id

/-- Any `M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ` preserving homotopy kernels and
extending `F` along `Λ` is canonically isomorphic to `arrowExtDual Θ F hKer`. -/
noncomputable def arrowExtDualIsoOfPreservesHomotopyKernels [HasTerminal A]
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyKernels M)
    (e : lambdaFunctor A ⋙ M.toFunctor ≅ F) :
    arrowExtDual Θ F hKer ≅ M := by
  have hM' : PreservesHomotopyCokernels ((arrowOpInvNullhomotopy A).comp M.op) :=
    preservesHomotopyCokernels_comp (arrowOpInvNullhomotopy A) M.op
      preservesHomotopyCokernels_arrowOpInv
      ((preservesHomotopyKernels_iff_preservesHomotopyCokernels_op M).1 hM)
  let αOp : arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer) ≅
      (arrowOpInvNullhomotopy A).comp M.op :=
    arrowExtIsoOfPreservesHomotopyCokernels Θ.op F.op (hCokOpOfHKer Θ F hKer)
      ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)
  exact NullhomotopyFunctor.unopIso (whiskerLeftIso (arrowOpNullhomotopy A) αOp)

/-- Compatibility of `arrowExtDualIsoOfPreservesHomotopyKernels` with the extension isomorphisms
along `lambdaFunctor A`. -/
theorem whiskerLeft_lambda_arrowExtDualIsoOfPreserves [HasTerminal A]
    (hTerm : IsTerminal (F.obj (⊤_ A))) (hsTerm : IsStrongTerminal Θ hTerm)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyKernels M)
    (e : lambdaFunctor A ⋙ M.toFunctor ≅ F) :
    Functor.whiskerLeft (lambdaFunctor A)
        (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).hom.toNatTrans ≫ e.hom =
      (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).hom := by
  have hM' : PreservesHomotopyCokernels ((arrowOpInvNullhomotopy A).comp M.op) :=
    preservesHomotopyCokernels_comp (arrowOpInvNullhomotopy A) M.op
      preservesHomotopyCokernels_arrowOpInv
      ((preservesHomotopyKernels_iff_preservesHomotopyCokernels_op M).1 hM)
  have hOp := whiskerLeft_gamma_arrowExtIsoOfPreserves Θ.op F.op (opInitOfTerm F hTerm)
    (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)
    ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)
  apply NatTrans.ext
  funext X
  have hX := congrArg (fun τ ↦ τ.app (Opposite.op X)) hOp
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hX ⊢
  let γX := (lambdaOpCompArrowOpIsoGamma A).hom.app (Opposite.op X)
  let γInv := (lambdaOpCompArrowOpIsoGamma A).inv.app (Opposite.op X)
  obtain ⟨eInvX, heInvX⟩ :
      ∃ k : ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.obj
          (((lambdaFunctor A).op ⋙ arrowOpFunctor A).obj (Opposite.op X)) ⟶
          F.op.obj (Opposite.op X), k = (e.inv.app X).op := ⟨(e.inv.app X).op, rfl⟩
  have hnat : ((arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map γX) ≫
      (arrowExtIsoOfPreservesHomotopyCokernels Θ.op F.op (hCokOpOfHKer Θ F hKer)
        ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)).hom.toNatTrans.app
          ((gammaFunctor Aᵒᵖ).obj (Opposite.op X)) =
      (arrowExtIsoOfPreservesHomotopyCokernels Θ.op F.op (hCokOpOfHKer Θ F hKer)
        ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)).hom.toNatTrans.app
          (((lambdaFunctor A).op ⋙ arrowOpFunctor A).obj (Opposite.op X)) ≫
        ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γX :=
    (arrowExtIsoOfPreservesHomotopyCokernels Θ.op F.op (hCokOpOfHKer Θ F hKer)
      ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)).hom.toNatTrans.naturality
        γX
  have hX' : (arrowExtIsoOfPreservesHomotopyCokernels Θ.op F.op (hCokOpOfHKer Θ F hKer)
      ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)).hom.toNatTrans.app
        (((lambdaFunctor A).op ⋙ arrowOpFunctor A).obj (Opposite.op X)) ≫ eInvX =
      ((arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map γX) ≫
        (gammaCompArrowExtIso Θ.op F.op (opInitOfTerm F hTerm)
          (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)).hom.app (Opposite.op X) := by
    have hd : (dualExtIsoData Θ F M e).hom.app (Opposite.op X) =
        ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γInv ≫ eInvX :=
      congrArg (((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γInv ≫ ·) heInvX.symm
    have h1 := congrArg (((arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map γX) ≫ ·) hX
    rw [hd, ← Category.assoc, hnat, Category.assoc] at h1
    have hcancel : ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γX ≫
        ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γInv = 𝟙 _ := by
      rw [← ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map_comp,
        (lambdaOpCompArrowOpIsoGamma A).hom_inv_id_app (Opposite.op X),
        ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map_id]
    rw [← Category.assoc (((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γX),
      hcancel, Category.id_comp] at h1
    exact h1
  have hinvEq : e.inv.app X ≫
      (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).inv.toNatTrans.app
        ((lambdaFunctor A).obj X) =
      (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv.app X := by
    apply Quiver.Hom.op_inj
    rw [op_comp]
    rw [heInvX] at hX'
    exact hX'
  have hhom : (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).hom.toNatTrans.app
      ((lambdaFunctor A).obj X) ≫
      (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).inv.toNatTrans.app
        ((lambdaFunctor A).obj X) = 𝟙 _ :=
    congrArg (fun τ : (arrowExtDual Θ F hKer).toFunctor ⟶ (arrowExtDual Θ F hKer).toFunctor ↦
      τ.app ((lambdaFunctor A).obj X))
      (congrArg NullhomotopyNatTrans.toNatTrans
        (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).hom_inv_id)
  calc
    (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).hom.toNatTrans.app
        ((lambdaFunctor A).obj X) ≫ e.hom.app X
      = (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).hom.toNatTrans.app
          ((lambdaFunctor A).obj X) ≫ e.hom.app X ≫
          ((lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv.app X ≫
            (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).hom.app X) := by
        rw [(lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv_hom_id_app X, Category.comp_id]
    _ = ((arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).hom.toNatTrans.app
          ((lambdaFunctor A).obj X) ≫ (e.hom.app X ≫ e.inv.app X) ≫
          (arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e).inv.toNatTrans.app
            ((lambdaFunctor A).obj X)) ≫
          (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).hom.app X := by
        rw [← hinvEq]; simp only [Category.assoc]
    _ = (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).hom.app X := by
        rw [e.hom_inv_id_app X]
        dsimp only [Functor.comp_obj]
        rw [Category.id_comp, hhom, Category.id_comp]

/-- Essential uniqueness of `arrowExtDual Θ F hKer`: there is a unique isomorphism
`α : arrowExtDual Θ F hKer ≅ M` compatible with the extension isomorphisms along `lambdaFunctor A`.
-/
theorem existsUnique_arrowExtDual_iso [HasTerminal A]
    (hTerm : IsTerminal (F.obj (⊤_ A))) (hsTerm : IsStrongTerminal Θ hTerm)
    (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
    (hM : PreservesHomotopyKernels M)
    (e : lambdaFunctor A ⋙ M.toFunctor ≅ F) :
    ∃! α : arrowExtDual Θ F hKer ≅ M,
      Functor.whiskerLeft (lambdaFunctor A) α.hom.toNatTrans ≫ e.hom =
        (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).hom := by
  refine ⟨arrowExtDualIsoOfPreservesHomotopyKernels Θ F hKer M hM e,
    whiskerLeft_lambda_arrowExtDualIsoOfPreserves Θ F hKer hTerm hsTerm M hM e,
    fun α hα ↦ ?_⟩
  have hM' : PreservesHomotopyCokernels ((arrowOpInvNullhomotopy A).comp M.op) :=
    preservesHomotopyCokernels_comp (arrowOpInvNullhomotopy A) M.op
      preservesHomotopyCokernels_arrowOpInv
      ((preservesHomotopyKernels_iff_preservesHomotopyCokernels_op M).1 hM)
  let αOp : arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer) ≅
      (arrowOpInvNullhomotopy A).comp M.op :=
    whiskerLeftIso (arrowOpInvNullhomotopy A) (NullhomotopyFunctor.opIso α)
  have hcompatOp :
      Functor.whiskerLeft (gammaFunctor Aᵒᵖ) αOp.hom.toNatTrans ≫ (dualExtIsoData Θ F M e).hom =
        (gammaCompArrowExtIso Θ.op F.op (opInitOfTerm F hTerm)
          (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)).hom := by
    apply NatTrans.ext
    funext X
    cases X with | op X =>
    have hX := congrArg (fun τ ↦ τ.app X) hα
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hX ⊢
    have hinv : e.inv.app X ≫ α.inv.toNatTrans.app ((lambdaFunctor A).obj X) =
        (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv.app X := by
      have hαinv : α.hom.toNatTrans.app ((lambdaFunctor A).obj X) ≫
          α.inv.toNatTrans.app ((lambdaFunctor A).obj X) = 𝟙 _ :=
        congrArg (fun τ : (arrowExtDual Θ F hKer).toFunctor ⟶ (arrowExtDual Θ F hKer).toFunctor ↦
          τ.app ((lambdaFunctor A).obj X)) (congrArg NullhomotopyNatTrans.toNatTrans α.hom_inv_id)
      calc
        e.inv.app X ≫ α.inv.toNatTrans.app ((lambdaFunctor A).obj X)
          = ((lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv.app X ≫
              (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).hom.app X) ≫
              e.inv.app X ≫ α.inv.toNatTrans.app ((lambdaFunctor A).obj X) := by
            rw [(lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv_hom_id_app X,
              Category.id_comp]
        _ = (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv.app X ≫
              (α.hom.toNatTrans.app ((lambdaFunctor A).obj X) ≫ (e.hom.app X ≫ e.inv.app X) ≫
                α.inv.toNatTrans.app ((lambdaFunctor A).obj X)) := by
            rw [← hX]; simp only [Category.assoc]
        _ = (lambdaCompArrowExtDualIso Θ F hKer hTerm hsTerm).inv.app X := by
            rw [e.hom_inv_id_app X]
            dsimp only [Functor.comp_obj]
            rw [Category.id_comp, hαinv, Category.comp_id]
    have hinvOp := congrArg Quiver.Hom.op hinv
    dsimp only [op_comp] at hinvOp
    let γInv := (lambdaOpCompArrowOpIsoGamma A).inv.app (Opposite.op X)
    let γX := (lambdaOpCompArrowOpIsoGamma A).hom.app (Opposite.op X)
    obtain ⟨eInvX, heInvX⟩ :
        ∃ k : ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.obj
            (((lambdaFunctor A).op ⋙ arrowOpFunctor A).obj (Opposite.op X)) ⟶
            F.op.obj (Opposite.op X), k = (e.inv.app X).op := ⟨(e.inv.app X).op, rfl⟩
    have hnat := αOp.hom.toNatTrans.naturality γInv
    have hcancel : (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map γInv ≫
        (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map γX = 𝟙 _ := by
      rw [← (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map_comp,
        (lambdaOpCompArrowOpIsoGamma A).inv_hom_id_app (Opposite.op X),
        (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map_id]
    have hbase : αOp.hom.toNatTrans.app (((lambdaFunctor A).op ⋙ arrowOpFunctor A).obj
        (Opposite.op X)) ≫ eInvX =
        (arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer)).toFunctor.map γX ≫
          (gammaCompArrowExtIso Θ.op F.op (opInitOfTerm F hTerm)
            (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)).hom.app (Opposite.op X) := by
      rw [heInvX]
      exact hinvOp
    have hd : (dualExtIsoData Θ F M e).hom.app (Opposite.op X) =
        ((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γInv ≫ eInvX :=
      congrArg (((arrowOpInvNullhomotopy A).comp M.op).toFunctor.map γInv ≫ ·) heInvX.symm
    rw [hd, ← Category.assoc, ← hnat, Category.assoc, hbase, ← Category.assoc, hcancel]
    exact Category.id_comp _
  have huniq := (existsUnique_arrowExt_iso Θ.op F.op (opInitOfTerm F hTerm)
    (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)
    ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e)).unique hcompatOp
    (whiskerLeft_gamma_arrowExtIsoOfPreserves Θ.op F.op (opInitOfTerm F hTerm)
      (opStrongInitOfTerm Θ F hsTerm) (hCokOpOfHKer Θ F hKer)
      ((arrowOpInvNullhomotopy A).comp M.op) hM' (dualExtIsoData Θ F M e))
  apply Iso.ext
  apply NullhomotopyNatTrans.hom_ext
  intro a
  have ha := congrArg (fun τ : arrowExt Θ.op F.op (hCokOpOfHKer Θ F hKer) ≅
      (arrowOpInvNullhomotopy A).comp M.op ↦
      τ.inv.toNatTrans.app ((arrowOpFunctor A).obj (Opposite.op a))) huniq
  exact Quiver.Hom.op_inj ha

include hKer in
/-- Dual universal extension of a functor `F : A ⥤ B` along `Λ : A ⥤ Arrow A`: if `A` has finite
limits, `(B, Θ)` satisfies reduced interchange, `F` sends finite limits to `Θ`-strong limits, and
every `F.map a` admits a strong `Θ`-kernel, then there exists an essentially unique morphism
`Ftilde : (Arrow A, Θ_Δ) → (B, Θ)` sending `Θ_Δ`-kernels to strong `Θ`-kernels with
`lambdaFunctor A ⋙ Ftilde.toFunctor ≅ F`; moreover, `Ftilde` sends finite limits to `Θ`-strong
limits. -/
theorem propExtDual [HasFiniteLimits A] [IsReducedInterchange Θ]
    (hLim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cone K}, IsLimit c → IsStrongLimit Θ (F.mapCone c)) :
    ∃ (Ftilde : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
      (eF : lambdaFunctor A ⋙ Ftilde.toFunctor ≅ F),
      SendsHomotopyKernelsToStrong Ftilde ∧
      (∀ (J : Type w') [SmallCategory J] [FinCategory J] (K : J ⥤ Arrow A)
        {c : Cone K}, IsLimit c → IsStrongLimit Θ (Ftilde.toFunctor.mapCone c)) ∧
      (∀ (M : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ)
        (eM : lambdaFunctor A ⋙ M.toFunctor ≅ F),
        PreservesHomotopyKernels M →
          ∃! α : Ftilde ≅ M,
            Functor.whiskerLeft (lambdaFunctor A) α.hom.toNatTrans ≫ eM.hom = eF.hom) := by
  have hsTermF0 := hLim (Discrete.{0} PEmpty) (Functor.empty.{0} A) (limit.isLimit _)
  let hTermF : IsTerminal (F.obj (⊤_ A)) :=
    (isLimitEquivIsTerminalOfIsEmpty B _) ((isStrongLimit_iff Θ _).1 hsTermF0).1.some
  have hsTermF : IsStrongTerminal Θ hTermF := by
    have : IsEmpty (Discrete.{0} PEmpty)ᵒᵖ := ⟨fun x ↦ x.unop.as.elim⟩
    rw [isStrongTerminal_iff_isStrongInitial_op]
    have hsOp := (isStrongLimit_iff_isStrongColimit_op Θ _).1 hsTermF0
    exact (isStrongInitial_iff_of_iso _ _ (Iso.refl _)).1
      (IsStrongColimit.isStrongInitial_of_isEmpty hsOp)
  refine ⟨arrowExtDual Θ F hKer, lambdaCompArrowExtDualIso Θ F hKer hTermF hsTermF,
    arrowExtDual_sendsHomotopyKernelsToStrong Θ F hKer (fun X Y Z f g ↦ ?_),
    fun J _ _ K _ hc ↦ arrowExtDual_isStrongLimit Θ F hKer hLim J K hc,
    fun M eM hM ↦ existsUnique_arrowExtDual_iso Θ F hKer hTermF hsTermF M hM eM⟩
  have hp := IsPullback.of_hasPullback f g
  have hs := hLim WalkingCospan (cospan f g) hp.isLimit
  let e : (cospan f g ⋙ F) ≅ cospan (F.map f) (F.map g) := diagramIsoCospan (cospan f g ⋙ F)
  have wF : F.map (pullback.fst f g) ≫ F.map f = F.map (pullback.snd f g) ≫ F.map g := by
    simp only [← F.map_comp, hp.w]
  let cF : PullbackCone (F.map f) (F.map g) :=
    PullbackCone.mk (F.map (pullback.fst f g)) (F.map (pullback.snd f g)) wF
  have hc : cF ≅ (Cone.postcompose e.hom).obj
      (F.mapCone (PullbackCone.mk (pullback.fst f g) (pullback.snd f g) hp.w)) :=
    Cone.ext (Iso.refl _) (by rintro (_ | (_ | _)) <;> simp [e, cF])
  obtain ⟨⟨hcF⟩, hlim⟩ := (isStrongLimit_iff Θ cF).1 (IsStrongLimit.of_natIso Θ e hc hs)
  refine (Θ.isStrongPullback_iff _ _ _ _).2 ⟨⟨⟨wF⟩, ⟨hcF⟩⟩, fun W h φ ψ hcompat ↦ ?_⟩
  let τ : NaturalNullhomotopy Θ ((Functor.const WalkingCospan).obj W)
      (cospan (F.map f) (F.map g)) :=
    { toNatTrans :=
        { app
            | WalkingCospan.one => (h ≫ F.map (pullback.fst f g)) ≫ F.map f
            | WalkingCospan.left => h ≫ F.map (pullback.fst f g)
            | WalkingCospan.right => h ≫ F.map (pullback.snd f g)
          naturality {j j'} u := by
            cases u with
            | id _ => simp
            | term s =>
              cases s with
              | left => simp [Category.assoc]
              | right => simp [Category.assoc, wF] }
      hom
        | WalkingCospan.one => Θ.whiskerRight φ (F.map f)
        | WalkingCospan.left => φ
        | WalkingCospan.right => ψ
      naturality_hom {j j'} u := by
        apply eq_of_heq
        refine HEq.trans ?_ (heq_congr_eq _ _).symm
        cases u with
        | id _ => exact (heq_whiskerRight_id _).trans (heq_whiskerLeft_id _).symm
        | term s =>
          cases s with
          | left => exact (heq_whiskerLeft_id _).symm
          | right => exact hcompat.symm.trans (heq_whiskerLeft_id _).symm }
  have ht : ∀ d, h ≫ cF.π.app d = τ.toNatTrans.app d
    | WalkingCospan.one => by simp [cF, τ, Category.assoc]
    | WalkingCospan.left => by simp [cF, τ]
    | WalkingCospan.right => by simp [cF, τ]
  obtain ⟨lam, hlam, huniq⟩ := hlim W τ h ht
  refine ⟨lam, ⟨eq_of_heq (hlam WalkingCospan.left), eq_of_heq (hlam WalkingCospan.right)⟩,
    fun lam' ⟨hl, hr⟩ ↦ huniq lam' fun d ↦ ?_⟩
  cases d with
  | none =>
    exact (heq_whiskerRight_congr_eq rfl HEq.rfl (by simp [cF])).trans <|
      (heq_whiskerRight_comp lam' (F.map (pullback.fst f g)) (F.map f)).trans (by rw [hl])
  | some s =>
    cases s with
    | left => simpa [cF, τ] using heq_of_eq hl
    | right => simpa [cF, τ] using heq_of_eq hr

end ArrowExtDual

end Papers.arxiv_2310_00279
