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

public import Papers.arxiv_2310_00279.Denormalization
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration

/-!
# Internal Groupoids and the Strict Isomorphism `Grpd(A) ≅ RG(A)`

This module formalizes the first part of the concluding paragraph of
Section 5 of *Completion under strong homotopy cokernels* (Enrico M. Vitale, `arXiv:2310.00279`)
under standard Lean axioms:

- explicit composable-pairs pullback `denorm_isPullback` on `((a.right ⊞ a.left) ⊞ a.left)`,
  the explicit composition `denormComp` ($\mathrm{id} \oplus \nabla$), inversion `denormInv`,
  internal category `denormInternalCategory`, uniqueness `denormComp_unique`, and internal
  groupoid witness `denorm_isInternalGroupoid` on `(denormalizationFunctor A).obj a`;
- Mal'cev composition `reflGraphComp`, inversion `reflGraphInv`, uniqueness `reflGraphComp_unique`
  and `reflGraphInv_unique`, internal groupoid witness `reflGraph_isInternalGroupoid`, internal
  category `reflGraphToInternalCategory`, and automatic functoriality `map_reflGraphComp`,
  `map_reflGraphInv`;
- the category of internal groupoids `InternalGroupoidCat A` and the strict isomorphism of
  categories `InternalGroupoidCat A ≅ InternalReflGraph A` (`internalGroupoidForget`,
  `reflGraphToInternalGroupoid`, `internalGroupoidEquivReflGraph`).

## Main declarations

- `Papers.arxiv_2310_00279.denormPullbackFst`, `denormPullbackSnd`, `denorm_isPullback`,
  `denormComp`, `denormComp_associator`, `denormInv`, `denormInternalCategory`,
  `denormComp_unique`, `denorm_isInternalGroupoid`
- `Papers.arxiv_2310_00279.reflGraphComp`, `reflGraphInv`, `reflGraphComp_unique`,
  `reflGraphInv_unique`, `reflGraph_isInternalGroupoid`, `reflGraphToInternalCategory`,
  `map_reflGraphComp`, `map_reflGraphInv`
- `Papers.arxiv_2310_00279.InternalGroupoidCat`, `InternalNatTrans`,
  `InternalGroupoidCat.instBicategory`, `InternalGroupoidCat.instStrictBicategory`,
  `internalGroupoidForget`, `reflGraphToInternalGroupoid`,
  `internalGroupoidForget_comp_reflGraphToInternalGroupoid`,
  `reflGraphToInternalGroupoid_comp_internalGroupoidForget`,
  `internalGroupoidForget_obj_bijective`, `internalGroupoidForget_map_bijective`,
  `internalGroupoidEquivReflGraph`

## Source correspondence

Corresponds to `main.tex` (`\label{SecDenorm}`, `arXiv:2310.00279`):
- `\label{Text2catStr}` (first part: internal groupoid structure on $\mathcal{D}(a)$, strict
  2-category $\mathrm{Grpd}(\mathcal{A})$, and $\mathrm{Grpd}(\mathcal{A}) \cong
  \mathrm{RG}(\mathcal{A})$) -> all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits ZeroObject PaperLib.CategoryTheory

/-! ## Explicit internal category and groupoid structure on `𝒟(a)` -/

section DenormInternalCategory

universe v u
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]

/-- First pullback projection `(a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left` for composable
pairs in `(denormalizationFunctor A).obj a`. -/
noncomputable def denormPullbackFst (a : Arrow A) :
    (a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left :=
  biprod.fst

/-- Second pullback projection `(a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left` sending
`((x₀, x), y)` to `(x₀ + a(x), y)`. -/
noncomputable def denormPullbackSnd (a : Arrow A) :
    (a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left :=
  biprod.desc (biprod.desc biprod.inl (a.hom ≫ biprod.inl)) biprod.inr

lemma denormPullbackFst_def (a : Arrow A) :
    denormPullbackFst a = biprod.fst := by rfl

lemma denormPullbackSnd_def (a : Arrow A) :
    denormPullbackSnd a =
      biprod.desc (biprod.desc biprod.inl (a.hom ≫ biprod.inl)) biprod.inr := by rfl

@[simp]
lemma denormPullbackSnd_comp_fst (a : Arrow A) :
    denormPullbackSnd a ≫ biprod.fst = biprod.fst ≫ ((denormalizationFunctor A).obj a).c := by
  rw [denormPullbackSnd_def]
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> simp
  · simp

@[simp]
lemma denormPullbackSnd_comp_snd (a : Arrow A) :
    denormPullbackSnd a ≫ biprod.snd = biprod.snd := by
  rw [denormPullbackSnd_def]
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> simp
  · simp

private lemma denormPullbackSnd_eq_desc_c_inl (a : Arrow A) :
    denormPullbackSnd a =
      biprod.desc (((denormalizationFunctor A).obj a).c ≫ biprod.inl) biprod.inr := by
  rw [denormPullbackSnd_def]
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> simp
  · simp

/-- `((a.right ⊞ a.left) ⊞ a.left)` is the pullback of `((denormalizationFunctor A).obj a).c`
and `((denormalizationFunctor A).obj a).d`. -/
theorem denorm_isPullback (a : Arrow A) :
    IsPullback (denormPullbackFst a) (denormPullbackSnd a)
      ((denormalizationFunctor A).obj a).c ((denormalizationFunctor A).obj a).d := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (denormPullbackFst a) (denormPullbackSnd a)
      (by simp [denormPullbackFst_def])) fun s ↦ ?_)
  refine ⟨biprod.lift s.fst (s.snd ≫ biprod.snd), ?_, ?_, ?_⟩
  · simp [denormPullbackFst_def]
  · change biprod.lift s.fst (s.snd ≫ biprod.snd) ≫ denormPullbackSnd a = s.snd
    rw [denormPullbackSnd_eq_desc_c_inl, biprod.lift_desc]
    apply biprod.hom_ext
    · simpa using s.condition
    · simp
  · intro m hm₁ hm₂
    apply biprod.hom_ext
    · simpa [denormPullbackFst_def] using hm₁
    · have h2 := congrArg (· ≫ biprod.snd) hm₂
      simpa [Category.assoc] using h2

/-- Explicit internal composition `id ⊕ ∇ : (a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left`
on `(denormalizationFunctor A).obj a`. -/
noncomputable def denormComp (a : Arrow A) :
    (a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left :=
  biprod.desc (𝟙 (a.right ⊞ a.left)) biprod.inr

lemma denormComp_def (a : Arrow A) :
    denormComp a = biprod.desc (𝟙 (a.right ⊞ a.left)) biprod.inr := by rfl

@[simp]
lemma inl_comp_denormComp (a : Arrow A) :
    biprod.inl ≫ denormComp a = 𝟙 (a.right ⊞ a.left) := by
  simp [denormComp_def]

@[simp]
lemma inr_comp_denormComp (a : Arrow A) :
    biprod.inr ≫ denormComp a = biprod.inr := by
  simp [denormComp_def]

/-- Under the biproduct associator, `denormComp a` is literally `id ⊕ ∇` on
`a.right ⊞ (a.left ⊞ a.left)`. -/
theorem denormComp_associator (a : Arrow A) :
    (biprod.associator a.right a.left a.left).inv ≫ denormComp a =
      biprod.map (𝟙 a.right) (biprod.desc (𝟙 a.left) (𝟙 a.left)) := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext <;> simp [denormComp_def, biprod.associator]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [denormComp_def, biprod.associator]

/-- Explicit internal inversion `a.right ⊞ a.left ⟶ a.right ⊞ a.left` sending `(x₀, x)` to
`(x₀ + a(x), -x)`. -/
noncomputable def denormInv (a : Arrow A) :
    a.right ⊞ a.left ⟶ a.right ⊞ a.left :=
  biprod.desc biprod.inl (a.hom ≫ biprod.inl - biprod.inr)

lemma denormInv_def (a : Arrow A) :
    denormInv a = biprod.desc biprod.inl (a.hom ≫ biprod.inl - biprod.inr) := by rfl

@[simp]
lemma denormInv_comp_fst (a : Arrow A) :
    denormInv a ≫ biprod.fst = ((denormalizationFunctor A).obj a).c := by
  rw [denormInv_def]
  apply biprod.hom_ext' <;> simp

lemma denormInv_comp_c (a : Arrow A) :
    denormInv a ≫ ((denormalizationFunctor A).obj a).c = biprod.fst := by
  rw [denormInv_def]
  apply biprod.hom_ext' <;> simp

private lemma denorm_lift_eq {a : Arrow A} {W : A} (f g : W ⟶ a.right ⊞ a.left)
    (hfg : f ≫ ((denormalizationFunctor A).obj a).c = g ≫ ((denormalizationFunctor A).obj a).d) :
    (denorm_isPullback a).lift f g hfg = biprod.lift f (g ≫ biprod.snd) := by
  apply biprod.hom_ext
  · exact ((denorm_isPullback a).lift_fst f g hfg).trans (biprod.lift_fst _ _).symm
  · have h := congrArg (· ≫ biprod.snd) ((denorm_isPullback a).lift_snd f g hfg)
    rw [Category.assoc, denormPullbackSnd_comp_snd] at h
    simpa using h

private lemma denorm_lift_comp_denormComp {a : Arrow A} {W : A} (f g : W ⟶ a.right ⊞ a.left)
    (hfg : f ≫ ((denormalizationFunctor A).obj a).c = g ≫ ((denormalizationFunctor A).obj a).d) :
    (denorm_isPullback a).lift f g hfg ≫ denormComp a = f + g ≫ biprod.snd ≫ biprod.inr := by
  rw [denorm_lift_eq, denormComp_def]
  apply biprod.hom_ext <;> simp

/-- The internal category on `(denormalizationFunctor A).obj a` with composition `denormComp a`. -/
noncomputable def denormInternalCategory (a : Arrow A) : InternalCategory A where
  obj := a.right
  mor := a.right ⊞ a.left
  compDom := (a.right ⊞ a.left) ⊞ a.left
  src := ((denormalizationFunctor A).obj a).d
  tgt := ((denormalizationFunctor A).obj a).c
  idMor := ((denormalizationFunctor A).obj a).e
  fst := denormPullbackFst a
  snd := denormPullbackSnd a
  isPullback := denorm_isPullback a
  compMor := denormComp a
  id_src := by simp
  id_tgt := by simp
  comp_src := by
    rw [denormComp_def, denormPullbackFst_def]
    apply biprod.hom_ext' <;> simp
  comp_tgt := by
    rw [denormComp_def, denormPullbackSnd_def]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp
    · simp
  id_comp_mor := by
    rw [denorm_lift_comp_denormComp]
    apply biprod.hom_ext <;> simp
  comp_id_mor := by
    rw [denorm_lift_comp_denormComp]
    apply biprod.hom_ext <;> simp
  assoc_mor := by
    intro W f g h hfg hgh
    rw [denorm_lift_comp_denormComp, denorm_lift_comp_denormComp,
      denorm_lift_comp_denormComp, denorm_lift_comp_denormComp]
    simp [Preadditive.add_comp, Category.assoc, add_assoc]

/-- Uniqueness of internal composition on `(denormalizationFunctor A).obj a`: any morphism
`m : (a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left` satisfying the left and right unit laws
must equal `denormComp a`. -/
theorem denormComp_unique (a : Arrow A)
    (m : (a.right ⊞ a.left) ⊞ a.left ⟶ a.right ⊞ a.left)
    (hL : (denorm_isPullback a).lift
        (((denormalizationFunctor A).obj a).d ≫ ((denormalizationFunctor A).obj a).e)
        (𝟙 (a.right ⊞ a.left)) (by simp) ≫ m = 𝟙 (a.right ⊞ a.left))
    (hR : (denorm_isPullback a).lift
        (𝟙 (a.right ⊞ a.left))
        (((denormalizationFunctor A).obj a).c ≫ ((denormalizationFunctor A).obj a).e)
        (by simp) ≫ m = 𝟙 (a.right ⊞ a.left)) :
    m = denormComp a := by
  have huR : (denorm_isPullback a).lift (𝟙 (a.right ⊞ a.left))
      (((denormalizationFunctor A).obj a).c ≫ ((denormalizationFunctor A).obj a).e)
      (by simp) = biprod.inl := by
    rw [denorm_lift_eq]
    apply biprod.hom_ext <;> simp
  have huL : biprod.inr ≫ (denorm_isPullback a).lift
      (((denormalizationFunctor A).obj a).d ≫ ((denormalizationFunctor A).obj a).e)
      (𝟙 (a.right ⊞ a.left)) (by simp) = biprod.inr := by
    rw [denorm_lift_eq]
    apply biprod.hom_ext <;> simp
  apply biprod.hom_ext'
  · rw [inl_comp_denormComp, ← huR]
    exact hR
  · rw [inr_comp_denormComp, ← huL, Category.assoc, hL, Category.comp_id]

end DenormInternalCategory

/-! ## General Mal'cev composition on internal reflexive graphs -/

section MalcevReflGraph

universe v u
variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Canonical Mal'cev inversion on any internal reflexive graph in a preadditive category:
`inv(f) = e(d(f)) - f + e(c(f))`. -/
def reflGraphInv (G : InternalReflGraph A) : G.G₁ ⟶ G.G₁ :=
  G.d ≫ G.e - 𝟙 G.G₁ + G.c ≫ G.e

lemma reflGraphInv_def (G : InternalReflGraph A) :
    reflGraphInv G = G.d ≫ G.e - 𝟙 G.G₁ + G.c ≫ G.e := by rfl

@[simp]
lemma reflGraphInv_d (G : InternalReflGraph A) :
    reflGraphInv G ≫ G.d = G.c := by
  rw [reflGraphInv_def]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, G.ed,
    Category.comp_id, Category.id_comp]
  abel

@[simp]
lemma reflGraphInv_c (G : InternalReflGraph A) :
    reflGraphInv G ≫ G.c = G.d := by
  rw [reflGraphInv_def]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, G.ec,
    Category.comp_id, Category.id_comp]
  abel

/-- Every morphism of internal reflexive graphs in a preadditive category automatically preserves
the canonical Mal'cev inversion. -/
theorem map_reflGraphInv {G H : InternalReflGraph A} (f : G ⟶ H) :
    f.φ₁ ≫ reflGraphInv H = reflGraphInv G ≫ f.φ₁ := by
  rw [reflGraphInv_def, reflGraphInv_def]
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
    Preadditive.sub_comp, Category.assoc, Category.comp_id, Category.id_comp,
    f.comm_d_assoc, f.comm_c_assoc, f.comm_e]

variable [HasPullbacks A]

omit [Preadditive A] in
private lemma assocLeft_fst (G : InternalReflGraph A) (m : pullback G.c G.d ⟶ G.G₁)
    (hm_c : m ≫ G.c = pullback.snd G.c G.d ≫ G.c) :
    G.assocLeft m hm_c ≫ pullback.fst G.c G.d =
      pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ m :=
  pullback.lift_fst _ _ _

omit [Preadditive A] in
private lemma assocLeft_snd (G : InternalReflGraph A) (m : pullback G.c G.d ⟶ G.G₁)
    (hm_c : m ≫ G.c = pullback.snd G.c G.d ≫ G.c) :
    G.assocLeft m hm_c ≫ pullback.snd G.c G.d =
      pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d :=
  pullback.lift_snd _ _ _

omit [Preadditive A] in
private lemma assocRight_fst (G : InternalReflGraph A) (m : pullback G.c G.d ⟶ G.G₁)
    (hm_d : m ≫ G.d = pullback.fst G.c G.d ≫ G.d) :
    G.assocRight m hm_d ≫ pullback.fst G.c G.d =
      pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.fst G.c G.d :=
  pullback.lift_fst _ _ _

omit [Preadditive A] in
private lemma assocRight_snd (G : InternalReflGraph A) (m : pullback G.c G.d ⟶ G.G₁)
    (hm_d : m ≫ G.d = pullback.fst G.c G.d ≫ G.d) :
    G.assocRight m hm_d ≫ pullback.snd G.c G.d =
      pullback.lift (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
        (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
        (by simpa only [Category.assoc] using
          pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) ≫ m :=
  pullback.lift_snd _ _ _

/-- Canonical Mal'cev composition on any internal reflexive graph in a preadditive category
with pullbacks: `m(f, g) = f - e(c(f)) + g`. -/
noncomputable def reflGraphComp (G : InternalReflGraph A) :
    pullback G.c G.d ⟶ G.G₁ :=
  pullback.fst G.c G.d - pullback.fst G.c G.d ≫ G.c ≫ G.e + pullback.snd G.c G.d

lemma reflGraphComp_def (G : InternalReflGraph A) :
    reflGraphComp G =
      pullback.fst G.c G.d - pullback.fst G.c G.d ≫ G.c ≫ G.e + pullback.snd G.c G.d := by rfl

@[simp]
lemma reflGraphComp_d (G : InternalReflGraph A) :
    reflGraphComp G ≫ G.d = pullback.fst G.c G.d ≫ G.d := by
  rw [reflGraphComp_def]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, G.ed, Category.comp_id]
  rw [pullback.condition]
  abel

@[simp]
lemma reflGraphComp_c (G : InternalReflGraph A) :
    reflGraphComp G ≫ G.c = pullback.snd G.c G.d ≫ G.c := by
  rw [reflGraphComp_def]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, G.ec, Category.comp_id]
  abel

@[simp]
lemma lift_comp_reflGraphComp (G : InternalReflGraph A) {W : A} (f g : W ⟶ G.G₁)
    (hfg : f ≫ G.c = g ≫ G.d) :
    pullback.lift f g hfg ≫ reflGraphComp G = f - f ≫ G.c ≫ G.e + g := by
  rw [reflGraphComp_def]
  simp only [Preadditive.comp_add, Preadditive.comp_sub, pullback.lift_fst,
    pullback.lift_fst_assoc, pullback.lift_snd]

@[simp]
lemma unitLeft_comp_reflGraphComp (G : InternalReflGraph A) :
    G.unitLeft ≫ reflGraphComp G = 𝟙 G.G₁ := by
  rw [InternalReflGraph.unitLeft_def, lift_comp_reflGraphComp]
  simp [Category.assoc]

@[simp]
lemma unitRight_comp_reflGraphComp (G : InternalReflGraph A) :
    G.unitRight ≫ reflGraphComp G = 𝟙 G.G₁ := by
  rw [InternalReflGraph.unitRight_def, lift_comp_reflGraphComp]
  simp

lemma assoc_reflGraphComp (G : InternalReflGraph A) :
    G.assocLeft (reflGraphComp G) (reflGraphComp_c G) ≫ reflGraphComp G =
      G.assocRight (reflGraphComp G) (reflGraphComp_d G) ≫ reflGraphComp G := by
  conv_lhs => arg 2; rw [reflGraphComp_def]
  conv_rhs => arg 2; rw [reflGraphComp_def]
  simp only [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc,
    assocLeft_fst, assocLeft_snd, assocRight_fst, assocRight_snd]
  rw [lift_comp_reflGraphComp]
  simp only [Category.assoc, reassoc_of% (reflGraphComp_c G)]
  rw [reflGraphComp_def]
  simp only [Preadditive.comp_add, Preadditive.comp_sub]
  abel

lemma inv_comp_reflGraphComp_left (G : InternalReflGraph A) :
    pullback.lift (reflGraphInv G) (𝟙 G.G₁) (by rw [reflGraphInv_c, Category.id_comp]) ≫
      reflGraphComp G = G.c ≫ G.e := by
  rw [lift_comp_reflGraphComp, ← Category.assoc, reflGraphInv_c, reflGraphInv_def]
  abel

lemma inv_comp_reflGraphComp_right (G : InternalReflGraph A) :
    pullback.lift (𝟙 G.G₁) (reflGraphInv G) (by rw [Category.id_comp, reflGraphInv_d]) ≫
      reflGraphComp G = G.d ≫ G.e := by
  rw [lift_comp_reflGraphComp, Category.id_comp, reflGraphInv_def]
  abel

/-- Uniqueness of internal composition on any internal reflexive graph in a preadditive category
with pullbacks. -/
theorem reflGraphComp_unique (G : InternalReflGraph A) (m : pullback G.c G.d ⟶ G.G₁)
    (hL : G.unitLeft ≫ m = 𝟙 G.G₁) (hR : G.unitRight ≫ m = 𝟙 G.G₁) :
    m = reflGraphComp G := by
  let u : pullback G.c G.d ⟶ pullback G.c G.d :=
    pullback.fst G.c G.d ≫ G.unitRight -
      pullback.fst G.c G.d ≫ G.c ≫ G.e ≫ G.unitLeft +
      pullback.snd G.c G.d ≫ G.unitLeft
  have hu : u = 𝟙 (pullback G.c G.d) := by
    apply pullback.hom_ext
    · simp only [u, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
        InternalReflGraph.unitRight_fst, InternalReflGraph.unitLeft_fst, G.ed_assoc,
        Category.comp_id, Category.id_comp]
      rw [pullback.condition_assoc]
      abel
    · simp only [u, Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
        InternalReflGraph.unitRight_snd, InternalReflGraph.unitLeft_snd,
        Category.comp_id, Category.id_comp]
      abel
  calc
    m = 𝟙 (pullback G.c G.d) ≫ m := (Category.id_comp m).symm
    _ = u ≫ m := by rw [hu]
    _ = reflGraphComp G := by
      simp only [u, reflGraphComp_def, Preadditive.add_comp, Preadditive.sub_comp,
        Category.assoc, hL, hR, Category.comp_id]

/-- Uniqueness of internal inversion on any internal reflexive graph in a preadditive category
with pullbacks. -/
theorem reflGraphInv_unique (G : InternalReflGraph A) (m : pullback G.c G.d ⟶ G.G₁)
    (inv : G.G₁ ⟶ G.G₁)
    (hL : G.unitLeft ≫ m = 𝟙 G.G₁) (hR : G.unitRight ≫ m = 𝟙 G.G₁)
    (hinv_d : inv ≫ G.d = G.c)
    (hinvR : pullback.lift (𝟙 G.G₁) inv (by rw [Category.id_comp, hinv_d]) ≫ m = G.d ≫ G.e) :
    inv = reflGraphInv G := by
  have hm : m = reflGraphComp G := reflGraphComp_unique G m hL hR
  rw [hm, lift_comp_reflGraphComp, Category.id_comp] at hinvR
  rw [reflGraphInv_def]
  calc
    inv = (𝟙 G.G₁ - G.c ≫ G.e + inv) - 𝟙 G.G₁ + G.c ≫ G.e := by abel
    _ = G.d ≫ G.e - 𝟙 G.G₁ + G.c ≫ G.e := by rw [hinvR]

/-- Every internal reflexive graph in a preadditive category with pullbacks is an internal
groupoid. -/
theorem reflGraph_isInternalGroupoid (G : InternalReflGraph A) :
    G.IsInternalGroupoid := by
  rw [InternalReflGraph.isInternalGroupoid_iff]
  exact ⟨reflGraphComp G, reflGraphInv G, reflGraphComp_d G, reflGraphComp_c G,
    reflGraphInv_d G, reflGraphInv_c G, unitLeft_comp_reflGraphComp G,
    unitRight_comp_reflGraphComp G, assoc_reflGraphComp G,
    inv_comp_reflGraphComp_left G, inv_comp_reflGraphComp_right G⟩

/-- The denormalization of every arrow in a preadditive category with binary biproducts and
pullbacks is an internal groupoid. -/
theorem denorm_isInternalGroupoid [HasBinaryBiproducts A] (a : Arrow A) :
    ((denormalizationFunctor A).obj a).IsInternalGroupoid :=
  reflGraph_isInternalGroupoid ((denormalizationFunctor A).obj a)

private lemma of_hasPullback_lift_comp_reflGraphComp (G : InternalReflGraph A) {W : A}
    (u v : W ⟶ G.G₁) (huv : u ≫ G.c = v ≫ G.d) :
    (IsPullback.of_hasPullback G.c G.d).lift u v huv ≫ reflGraphComp G =
      u - u ≫ G.c ≫ G.e + v := by
  have h : (IsPullback.of_hasPullback G.c G.d).lift u v huv = pullback.lift u v huv := by
    apply pullback.hom_ext <;> simp
  rw [h, lift_comp_reflGraphComp]

/-- The canonical `InternalCategory A` associated to an internal reflexive graph in a preadditive
category with pullbacks. -/
noncomputable def reflGraphToInternalCategory (G : InternalReflGraph A) :
    InternalCategory A where
  obj := G.G₀
  mor := G.G₁
  compDom := pullback G.c G.d
  src := G.d
  tgt := G.c
  idMor := G.e
  fst := pullback.fst G.c G.d
  snd := pullback.snd G.c G.d
  isPullback := IsPullback.of_hasPullback G.c G.d
  compMor := reflGraphComp G
  id_src := G.ed
  id_tgt := G.ec
  comp_src := reflGraphComp_d G
  comp_tgt := reflGraphComp_c G
  id_comp_mor := by
    have h : (IsPullback.of_hasPullback G.c G.d).lift (G.d ≫ G.e) (𝟙 G.G₁) (by simp) =
        G.unitLeft := by
      apply pullback.hom_ext <;> simp [InternalReflGraph.unitLeft_def]
    rw [h, unitLeft_comp_reflGraphComp]
  comp_id_mor := by
    have h : (IsPullback.of_hasPullback G.c G.d).lift (𝟙 G.G₁) (G.c ≫ G.e) (by simp) =
        G.unitRight := by
      apply pullback.hom_ext <;> simp [InternalReflGraph.unitRight_def]
    rw [h, unitRight_comp_reflGraphComp]
  assoc_mor := by
    intro W f g h hfg hgh
    rw [of_hasPullback_lift_comp_reflGraphComp, of_hasPullback_lift_comp_reflGraphComp,
      of_hasPullback_lift_comp_reflGraphComp, of_hasPullback_lift_comp_reflGraphComp]
    have hfg_ce : (f - f ≫ G.c ≫ G.e + g) ≫ G.c ≫ G.e = g ≫ G.c ≫ G.e := by
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, G.ec_assoc]
      abel
    rw [hfg_ce]
    abel

/-- Every morphism of internal reflexive graphs in a preadditive category with pullbacks
automatically preserves the canonical Mal'cev composition. -/
theorem map_reflGraphComp {G H : InternalReflGraph A} (f : G ⟶ H) :
    pullback.lift (pullback.fst G.c G.d ≫ f.φ₁) (pullback.snd G.c G.d ≫ f.φ₁)
      (by rw [Category.assoc, f.comm_c, Category.assoc, f.comm_d, pullback.condition_assoc]) ≫
        reflGraphComp H = reflGraphComp G ≫ f.φ₁ := by
  rw [lift_comp_reflGraphComp, reflGraphComp_def]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, f.comm_c_assoc, f.comm_e]

end MalcevReflGraph

/-! ## Category `InternalGroupoidCat A` and strict isomorphism `Grpd(A) ≅ RG(A)` -/

section InternalGroupoidCategory

universe v u

/-- An internal groupoid in a category `A` with pullbacks: an internal reflexive graph equipped
with internal composition and inversion satisfying the groupoid axioms. -/
structure InternalGroupoidCat (A : Type u) [Category.{v} A] [HasPullbacks A] where
  /-- Underlying internal reflexive graph. -/
  toReflGraph : InternalReflGraph A
  /-- Internal composition morphism. -/
  comp : pullback toReflGraph.c toReflGraph.d ⟶ toReflGraph.G₁
  /-- Internal inversion morphism. -/
  inv : toReflGraph.G₁ ⟶ toReflGraph.G₁
  /-- Source of a composite pair is the source of the first morphism. -/
  comp_d : comp ≫ toReflGraph.d = pullback.fst toReflGraph.c toReflGraph.d ≫ toReflGraph.d
  /-- Target of a composite pair is the target of the second morphism. -/
  comp_c : comp ≫ toReflGraph.c = pullback.snd toReflGraph.c toReflGraph.d ≫ toReflGraph.c
  /-- Source of an inverse is its original target. -/
  inv_d : inv ≫ toReflGraph.d = toReflGraph.c
  /-- Target of an inverse is its original source. -/
  inv_c : inv ≫ toReflGraph.c = toReflGraph.d
  /-- Left unit law. -/
  unitLeft_comp : toReflGraph.unitLeft ≫ comp = 𝟙 toReflGraph.G₁
  /-- Right unit law. -/
  unitRight_comp : toReflGraph.unitRight ≫ comp = 𝟙 toReflGraph.G₁
  /-- Associativity law. -/
  assoc_comp :
    toReflGraph.assocLeft comp comp_c ≫ comp = toReflGraph.assocRight comp comp_d ≫ comp
  /-- Left inverse law. -/
  inv_comp_left :
    pullback.lift inv (𝟙 toReflGraph.G₁) (by rw [inv_c, Category.id_comp]) ≫ comp =
      toReflGraph.c ≫ toReflGraph.e
  /-- Right inverse law. -/
  inv_comp_right :
    pullback.lift (𝟙 toReflGraph.G₁) inv (by rw [Category.id_comp, inv_d]) ≫ comp =
      toReflGraph.d ≫ toReflGraph.e

namespace InternalGroupoidCat

variable {A : Type u} [Category.{v} A] [HasPullbacks A]

private lemma grp_assocLeft_fst (G : InternalGroupoidCat A) :
    G.toReflGraph.assocLeft G.comp G.comp_c ≫
      pullback.fst G.toReflGraph.c G.toReflGraph.d =
    pullback.fst (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
      G.toReflGraph.d ≫ G.comp :=
  pullback.lift_fst _ _ _

private lemma grp_assocLeft_snd (G : InternalGroupoidCat A) :
    G.toReflGraph.assocLeft G.comp G.comp_c ≫
      pullback.snd G.toReflGraph.c G.toReflGraph.d =
    pullback.snd (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
      G.toReflGraph.d :=
  pullback.lift_snd _ _ _

private lemma grp_assocRight_fst (G : InternalGroupoidCat A) :
    G.toReflGraph.assocRight G.comp G.comp_d ≫
      pullback.fst G.toReflGraph.c G.toReflGraph.d =
    pullback.fst (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
      G.toReflGraph.d ≫ pullback.fst G.toReflGraph.c G.toReflGraph.d :=
  pullback.lift_fst _ _ _

private lemma grp_assocRight_snd (G : InternalGroupoidCat A) :
    G.toReflGraph.assocRight G.comp G.comp_d ≫
      pullback.snd G.toReflGraph.c G.toReflGraph.d =
    pullback.lift
      (pullback.fst (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
        G.toReflGraph.d ≫ pullback.snd G.toReflGraph.c G.toReflGraph.d)
      (pullback.snd (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
        G.toReflGraph.d)
      (by
        simpa only [Category.assoc] using
          pullback.condition (f := pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
            (g := G.toReflGraph.d)) ≫ G.comp :=
  pullback.lift_snd _ _ _

/-- Extensionality for internal groupoids. -/
lemma ext {G H : InternalGroupoidCat A} (hG : G.toReflGraph = H.toReflGraph)
    (hcomp : HEq G.comp H.comp) (hinv : HEq G.inv H.inv) : G = H := by
  cases G; cases H; dsimp at hG; subst hG; cases hcomp; cases hinv; rfl

/-- The underlying reflexive graph of any `G : InternalGroupoidCat A` satisfies
`InternalReflGraph.IsInternalGroupoid`. -/
theorem isInternalGroupoid (G : InternalGroupoidCat A) : G.toReflGraph.IsInternalGroupoid := by
  rw [InternalReflGraph.isInternalGroupoid_iff]
  exact ⟨G.comp, G.inv, G.comp_d, G.comp_c, G.inv_d, G.inv_c, G.unitLeft_comp, G.unitRight_comp,
    G.assoc_comp, G.inv_comp_left, G.inv_comp_right⟩

/-- Generalized composition of composable morphisms `f, g : W ⟶ G.toReflGraph.G₁`. -/
noncomputable def compGen (G : InternalGroupoidCat A) {W : A} (f g : W ⟶ G.toReflGraph.G₁)
    (hfg : f ≫ G.toReflGraph.c = g ≫ G.toReflGraph.d) : W ⟶ G.toReflGraph.G₁ :=
  pullback.lift f g hfg ≫ G.comp

lemma compGen_def (G : InternalGroupoidCat A) {W : A} (f g : W ⟶ G.toReflGraph.G₁)
    (hfg : f ≫ G.toReflGraph.c = g ≫ G.toReflGraph.d) :
    G.compGen f g hfg = pullback.lift f g hfg ≫ G.comp := by rfl

@[reassoc (attr := simp)]
lemma compGen_d (G : InternalGroupoidCat A) {W : A} (f g : W ⟶ G.toReflGraph.G₁)
    (hfg : f ≫ G.toReflGraph.c = g ≫ G.toReflGraph.d) :
    G.compGen f g hfg ≫ G.toReflGraph.d = f ≫ G.toReflGraph.d := by
  rw [compGen_def, Category.assoc, G.comp_d, pullback.lift_fst_assoc]

@[reassoc (attr := simp)]
lemma compGen_c (G : InternalGroupoidCat A) {W : A} (f g : W ⟶ G.toReflGraph.G₁)
    (hfg : f ≫ G.toReflGraph.c = g ≫ G.toReflGraph.d) :
    G.compGen f g hfg ≫ G.toReflGraph.c = g ≫ G.toReflGraph.c := by
  rw [compGen_def, Category.assoc, G.comp_c, pullback.lift_snd_assoc]

lemma comp_compGen (G : InternalGroupoidCat A) {V W : A} (u : V ⟶ W)
    (f g : W ⟶ G.toReflGraph.G₁) (hfg : f ≫ G.toReflGraph.c = g ≫ G.toReflGraph.d) :
    u ≫ G.compGen f g hfg = G.compGen (u ≫ f) (u ≫ g) (by simp [Category.assoc, hfg]) := by
  rw [compGen_def, compGen_def, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

@[simp]
lemma id_compGen (G : InternalGroupoidCat A) {W : A} (f : W ⟶ G.toReflGraph.G₁) :
    G.compGen (f ≫ G.toReflGraph.d ≫ G.toReflGraph.e) f (by simp) = f := by
  rw [compGen_def]
  have h : pullback.lift (f ≫ G.toReflGraph.d ≫ G.toReflGraph.e) f (by simp) =
      f ≫ G.toReflGraph.unitLeft := by
    apply pullback.hom_ext <;> simp [InternalReflGraph.unitLeft_def]
  rw [h, Category.assoc, G.unitLeft_comp, Category.comp_id]

@[simp]
lemma compGen_id (G : InternalGroupoidCat A) {W : A} (f : W ⟶ G.toReflGraph.G₁) :
    G.compGen f (f ≫ G.toReflGraph.c ≫ G.toReflGraph.e) (by simp) = f := by
  rw [compGen_def]
  have h : pullback.lift f (f ≫ G.toReflGraph.c ≫ G.toReflGraph.e) (by simp) =
      f ≫ G.toReflGraph.unitRight := by
    apply pullback.hom_ext <;> simp [InternalReflGraph.unitRight_def]
  rw [h, Category.assoc, G.unitRight_comp, Category.comp_id]

lemma compGen_assoc (G : InternalGroupoidCat A) {W : A} (f g h : W ⟶ G.toReflGraph.G₁)
    (hfg : f ≫ G.toReflGraph.c = g ≫ G.toReflGraph.d)
    (hgh : g ≫ G.toReflGraph.c = h ≫ G.toReflGraph.d) :
    G.compGen (G.compGen f g hfg) h (by rw [compGen_c, hgh]) =
      G.compGen f (G.compGen g h hgh) (by rw [compGen_d, hfg]) := by
  let t : W ⟶ pullback (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ G.toReflGraph.c)
      G.toReflGraph.d :=
    pullback.lift (pullback.lift f g hfg) h (by simp [hgh])
  have hL : t ≫ G.toReflGraph.assocLeft G.comp G.comp_c =
      pullback.lift (G.compGen f g hfg) h (by rw [compGen_c, hgh]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, grp_assocLeft_fst, ← Category.assoc]
      simp [t, compGen_def]
    · rw [Category.assoc, grp_assocLeft_snd]
      simp [t]
  have hR : t ≫ G.toReflGraph.assocRight G.comp G.comp_d =
      pullback.lift f (G.compGen g h hgh) (by rw [compGen_d, hfg]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, grp_assocRight_fst, ← Category.assoc]
      simp [t]
    · rw [Category.assoc, grp_assocRight_snd, pullback.lift_snd, G.compGen_def, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [t]
  calc
    G.compGen (G.compGen f g hfg) h (by rw [compGen_c, hgh])
      = (t ≫ G.toReflGraph.assocLeft G.comp G.comp_c) ≫ G.comp := by
          rw [hL]
          exact G.compGen_def _ _ _
    _ = t ≫ G.toReflGraph.assocLeft G.comp G.comp_c ≫ G.comp := Category.assoc _ _ _
    _ = t ≫ G.toReflGraph.assocRight G.comp G.comp_d ≫ G.comp := by rw [G.assoc_comp]
    _ = (t ≫ G.toReflGraph.assocRight G.comp G.comp_d) ≫ G.comp := (Category.assoc _ _ _).symm
    _ = G.compGen f (G.compGen g h hgh) (by rw [compGen_d, hfg]) := by
          rw [hR]
          exact (G.compGen_def _ _ _).symm

/-- Underlying `InternalCategory A` of an internal groupoid `G`. -/
noncomputable def toInternalCategory (G : InternalGroupoidCat A) : InternalCategory A where
  obj := G.toReflGraph.G₀
  mor := G.toReflGraph.G₁
  compDom := pullback G.toReflGraph.c G.toReflGraph.d
  src := G.toReflGraph.d
  tgt := G.toReflGraph.c
  idMor := G.toReflGraph.e
  fst := pullback.fst G.toReflGraph.c G.toReflGraph.d
  snd := pullback.snd G.toReflGraph.c G.toReflGraph.d
  isPullback := IsPullback.of_hasPullback G.toReflGraph.c G.toReflGraph.d
  compMor := G.comp
  id_src := G.toReflGraph.ed
  id_tgt := G.toReflGraph.ec
  comp_src := G.comp_d
  comp_tgt := G.comp_c
  id_comp_mor := by
    have h : (IsPullback.of_hasPullback G.toReflGraph.c G.toReflGraph.d).lift
        (G.toReflGraph.d ≫ G.toReflGraph.e) (𝟙 G.toReflGraph.G₁) (by simp) =
        G.toReflGraph.unitLeft := by
      apply pullback.hom_ext <;> simp [InternalReflGraph.unitLeft_def]
    rw [h, G.unitLeft_comp]
  comp_id_mor := by
    have h : (IsPullback.of_hasPullback G.toReflGraph.c G.toReflGraph.d).lift
        (𝟙 G.toReflGraph.G₁) (G.toReflGraph.c ≫ G.toReflGraph.e) (by simp) =
        G.toReflGraph.unitRight := by
      apply pullback.hom_ext <;> simp [InternalReflGraph.unitRight_def]
    rw [h, G.unitRight_comp]
  assoc_mor := by
    intro W f g h hfg hgh
    have hlift : ∀ (u v : W ⟶ G.toReflGraph.G₁) (huv : u ≫ G.toReflGraph.c = v ≫ G.toReflGraph.d),
        (IsPullback.of_hasPullback G.toReflGraph.c G.toReflGraph.d).lift u v huv ≫ G.comp =
          G.compGen u v huv := by
      intro u v huv
      have heq : (IsPullback.of_hasPullback G.toReflGraph.c G.toReflGraph.d).lift u v huv =
          pullback.lift u v huv := by
        apply pullback.hom_ext <;> simp
      rw [heq, compGen_def]
    simpa only [hlift] using G.compGen_assoc f g h hfg hgh

/-- Internal functors (morphisms) between internal groupoids in `A`. -/
structure Hom (G H : InternalGroupoidCat A) where
  /-- Underlying morphism of internal reflexive graphs. -/
  toReflGraphHom : G.toReflGraph ⟶ H.toReflGraph
  /-- Preservation of internal composition. -/
  map_comp :
    pullback.lift (pullback.fst G.toReflGraph.c G.toReflGraph.d ≫ toReflGraphHom.φ₁)
      (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ toReflGraphHom.φ₁)
      (by rw [Category.assoc, toReflGraphHom.comm_c, Category.assoc, toReflGraphHom.comm_d,
        pullback.condition_assoc]) ≫ H.comp = G.comp ≫ toReflGraphHom.φ₁

@[ext]
lemma hom_ext {G H : InternalGroupoidCat A} {f g : Hom G H}
    (h : f.toReflGraphHom = g.toReflGraphHom) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

lemma Hom.map_compGen {G H : InternalGroupoidCat A} (f : Hom G H) {W : A}
    (u v : W ⟶ G.toReflGraph.G₁) (huv : u ≫ G.toReflGraph.c = v ≫ G.toReflGraph.d) :
    G.compGen u v huv ≫ f.toReflGraphHom.φ₁ =
      H.compGen (u ≫ f.toReflGraphHom.φ₁) (v ≫ f.toReflGraphHom.φ₁)
        (by rw [Category.assoc, f.toReflGraphHom.comm_c, Category.assoc, f.toReflGraphHom.comm_d,
          reassoc_of% huv]) := by
  rw [compGen_def, compGen_def, Category.assoc, ← f.map_comp, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- Underlying `InternalFunctor` of a morphism of internal groupoids. -/
noncomputable def Hom.toInternalFunctor {G H : InternalGroupoidCat A} (f : Hom G H) :
    InternalFunctor G.toInternalCategory H.toInternalCategory where
  obj := f.toReflGraphHom.φ₀
  map := f.toReflGraphHom.φ₁
  map_src := f.toReflGraphHom.comm_d
  map_tgt := f.toReflGraphHom.comm_c
  idMor_map := f.toReflGraphHom.comm_e
  compMor_map := by
    have hlift : (IsPullback.of_hasPullback H.toReflGraph.c H.toReflGraph.d).lift
        (pullback.fst G.toReflGraph.c G.toReflGraph.d ≫ f.toReflGraphHom.φ₁)
        (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ f.toReflGraphHom.φ₁)
        (by rw [Category.assoc, f.toReflGraphHom.comm_c, Category.assoc, f.toReflGraphHom.comm_d,
          pullback.condition_assoc]) =
      pullback.lift (pullback.fst G.toReflGraph.c G.toReflGraph.d ≫ f.toReflGraphHom.φ₁)
        (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ f.toReflGraphHom.φ₁)
        (by rw [Category.assoc, f.toReflGraphHom.comm_c, Category.assoc, f.toReflGraphHom.comm_d,
          pullback.condition_assoc]) := by
      apply pullback.hom_ext <;> simp
    dsimp only [toInternalCategory]
    rw [hlift, f.map_comp]

/-- Identity internal functor on an internal groupoid. -/
def Hom.id (G : InternalGroupoidCat A) : Hom G G where
  toReflGraphHom := 𝟙 G.toReflGraph
  map_comp := by
    have h : pullback.lift (pullback.fst G.toReflGraph.c G.toReflGraph.d ≫ 𝟙 G.toReflGraph.G₁)
        (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ 𝟙 G.toReflGraph.G₁)
        (by simp [pullback.condition]) = 𝟙 (pullback G.toReflGraph.c G.toReflGraph.d) := by
      apply pullback.hom_ext <;> simp
    change pullback.lift (pullback.fst G.toReflGraph.c G.toReflGraph.d ≫ 𝟙 G.toReflGraph.G₁)
      (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ 𝟙 G.toReflGraph.G₁) _ ≫ G.comp =
      G.comp ≫ 𝟙 G.toReflGraph.G₁
    rw [h, Category.id_comp, Category.comp_id]

/-- Composition of internal functors between internal groupoids. -/
def Hom.comp {E G H : InternalGroupoidCat A} (f : Hom E G) (g : Hom G H) : Hom E H where
  toReflGraphHom := f.toReflGraphHom ≫ g.toReflGraphHom
  map_comp := by
    have h1 := f.map_comp
    have h2 := g.map_comp
    have hlift :
        pullback.lift (pullback.fst E.toReflGraph.c E.toReflGraph.d ≫
            (f.toReflGraphHom ≫ g.toReflGraphHom).φ₁)
          (pullback.snd E.toReflGraph.c E.toReflGraph.d ≫
            (f.toReflGraphHom ≫ g.toReflGraphHom).φ₁)
          (by rw [Category.assoc, (f.toReflGraphHom ≫ g.toReflGraphHom).comm_c,
            Category.assoc, (f.toReflGraphHom ≫ g.toReflGraphHom).comm_d,
            pullback.condition_assoc]) =
        pullback.lift (pullback.fst E.toReflGraph.c E.toReflGraph.d ≫ f.toReflGraphHom.φ₁)
          (pullback.snd E.toReflGraph.c E.toReflGraph.d ≫ f.toReflGraphHom.φ₁)
          (by rw [Category.assoc, f.toReflGraphHom.comm_c, Category.assoc, f.toReflGraphHom.comm_d,
            pullback.condition_assoc]) ≫
        pullback.lift (pullback.fst G.toReflGraph.c G.toReflGraph.d ≫ g.toReflGraphHom.φ₁)
          (pullback.snd G.toReflGraph.c G.toReflGraph.d ≫ g.toReflGraphHom.φ₁)
          (by rw [Category.assoc, g.toReflGraphHom.comm_c, Category.assoc, g.toReflGraphHom.comm_d,
            pullback.condition_assoc]) := by
      apply pullback.hom_ext <;> simp
    rw [hlift, Category.assoc, h2, ← Category.assoc, h1, Category.assoc]
    rfl

end InternalGroupoidCat

/-- Internal natural transformations (2-cells) between internal functors `f, g : G ⟶ H` in
`InternalGroupoidCat A`. -/
structure InternalNatTrans {A : Type u} [Category.{v} A] [HasPullbacks A]
    {G H : InternalGroupoidCat A} (f g : InternalGroupoidCat.Hom G H) where
  /-- Component morphism `G₀ ⟶ H₁`. -/
  app : G.toReflGraph.G₀ ⟶ H.toReflGraph.G₁
  /-- Source condition `α ≫ H.d = f₀`. -/
  app_d : app ≫ H.toReflGraph.d = f.toReflGraphHom.φ₀
  /-- Target condition `α ≫ H.c = g₀`. -/
  app_c : app ≫ H.toReflGraph.c = g.toReflGraphHom.φ₀
  /-- Internal naturality `f₁ ; (G.c ≫ α) = (G.d ≫ α) ; g₁`. -/
  naturality :
    H.compGen f.toReflGraphHom.φ₁ (G.toReflGraph.c ≫ app)
      (by rw [f.toReflGraphHom.comm_c, Category.assoc, app_d]) =
    H.compGen (G.toReflGraph.d ≫ app) g.toReflGraphHom.φ₁
      (by rw [Category.assoc, app_c, g.toReflGraphHom.comm_d])

namespace InternalNatTrans

variable {A : Type u} [Category.{v} A] [HasPullbacks A]

attribute [reassoc (attr := simp)] app_d app_c

@[ext]
lemma ext {G H : InternalGroupoidCat A} {f g : InternalGroupoidCat.Hom G H}
    {α β : InternalNatTrans f g} (h : α.app = β.app) : α = β := by
  cases α; cases β; dsimp at h; subst h; rfl

/-- Vertical identity internal natural transformation. -/
def vId {G H : InternalGroupoidCat A} (f : InternalGroupoidCat.Hom G H) :
    InternalNatTrans f f where
  app := f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e
  app_d := by simp
  app_c := by simp
  naturality := by
    have h1 : G.toReflGraph.c ≫ f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e =
        f.toReflGraphHom.φ₁ ≫ H.toReflGraph.c ≫ H.toReflGraph.e := by
      rw [← Category.assoc, ← f.toReflGraphHom.comm_c, Category.assoc]
    have h2 : G.toReflGraph.d ≫ f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e =
        f.toReflGraphHom.φ₁ ≫ H.toReflGraph.d ≫ H.toReflGraph.e := by
      rw [← Category.assoc, ← f.toReflGraphHom.comm_d, Category.assoc]
    simp only [h1, h2, InternalGroupoidCat.compGen_id, InternalGroupoidCat.id_compGen]

/-- Vertical composition of internal natural transformations. -/
noncomputable def vComp {G H : InternalGroupoidCat A} {f g h : InternalGroupoidCat.Hom G H}
    (α : InternalNatTrans f g) (β : InternalNatTrans g h) : InternalNatTrans f h where
  app := H.compGen α.app β.app (by rw [α.app_c, β.app_d])
  app_d := by simp
  app_c := by simp
  naturality := by
    calc
      H.compGen f.toReflGraphHom.φ₁
          (G.toReflGraph.c ≫ H.compGen α.app β.app (by rw [α.app_c, β.app_d])) _
        = H.compGen f.toReflGraphHom.φ₁
            (H.compGen (G.toReflGraph.c ≫ α.app) (G.toReflGraph.c ≫ β.app)
              (by rw [Category.assoc, α.app_c, Category.assoc, β.app_d]))
            (by rw [InternalGroupoidCat.compGen_d, Category.assoc, α.app_d,
              f.toReflGraphHom.comm_c]) := by
          simp only [InternalGroupoidCat.comp_compGen]
      _ = H.compGen
            (H.compGen f.toReflGraphHom.φ₁ (G.toReflGraph.c ≫ α.app)
              (by rw [f.toReflGraphHom.comm_c, Category.assoc, α.app_d]))
            (G.toReflGraph.c ≫ β.app)
            (by rw [InternalGroupoidCat.compGen_c, Category.assoc, α.app_c, Category.assoc,
              β.app_d]) :=
          (H.compGen_assoc _ _ _ _ _).symm
      _ = H.compGen
            (H.compGen (G.toReflGraph.d ≫ α.app) g.toReflGraphHom.φ₁
              (by rw [Category.assoc, α.app_c, g.toReflGraphHom.comm_d]))
            (G.toReflGraph.c ≫ β.app)
            (by rw [InternalGroupoidCat.compGen_c, g.toReflGraphHom.comm_c, Category.assoc,
              β.app_d]) := by
          congr 1; exact α.naturality
      _ = H.compGen (G.toReflGraph.d ≫ α.app)
            (H.compGen g.toReflGraphHom.φ₁ (G.toReflGraph.c ≫ β.app)
              (by rw [g.toReflGraphHom.comm_c, Category.assoc, β.app_d]))
            (by rw [InternalGroupoidCat.compGen_d, g.toReflGraphHom.comm_d, Category.assoc,
              α.app_c]) :=
          H.compGen_assoc _ _ _ _ _
      _ = H.compGen (G.toReflGraph.d ≫ α.app)
            (H.compGen (G.toReflGraph.d ≫ β.app) h.toReflGraphHom.φ₁
              (by rw [Category.assoc, β.app_c, h.toReflGraphHom.comm_d]))
            (by simp) := by
          congr 1; exact β.naturality
      _ = H.compGen
            (H.compGen (G.toReflGraph.d ≫ α.app) (G.toReflGraph.d ≫ β.app)
              (by rw [Category.assoc, α.app_c, Category.assoc, β.app_d]))
            h.toReflGraphHom.φ₁
            (by rw [InternalGroupoidCat.compGen_c, Category.assoc, β.app_c,
              h.toReflGraphHom.comm_d]) :=
          (H.compGen_assoc _ _ _ _ _).symm
      _ = H.compGen
            (G.toReflGraph.d ≫ H.compGen α.app β.app (by rw [α.app_c, β.app_d]))
            h.toReflGraphHom.φ₁ _ := by
          simp only [InternalGroupoidCat.comp_compGen]

/-- Left whiskering of an internal natural transformation. -/
def whiskerLeft {E G H : InternalGroupoidCat A} (u : InternalGroupoidCat.Hom E G)
    {f g : InternalGroupoidCat.Hom G H} (α : InternalNatTrans f g) :
    InternalNatTrans (u.comp f) (u.comp g) where
  app := u.toReflGraphHom.φ₀ ≫ α.app
  app_d := by rw [Category.assoc, α.app_d]; rfl
  app_c := by rw [Category.assoc, α.app_c]; rfl
  naturality := by
    have hc : E.toReflGraph.c ≫ u.toReflGraphHom.φ₀ ≫ α.app =
        u.toReflGraphHom.φ₁ ≫ G.toReflGraph.c ≫ α.app := by
      rw [← Category.assoc, ← u.toReflGraphHom.comm_c, Category.assoc]
    have hd : E.toReflGraph.d ≫ u.toReflGraphHom.φ₀ ≫ α.app =
        u.toReflGraphHom.φ₁ ≫ G.toReflGraph.d ≫ α.app := by
      rw [← Category.assoc, ← u.toReflGraphHom.comm_d, Category.assoc]
    have hnat := congrArg (u.toReflGraphHom.φ₁ ≫ ·) α.naturality
    rw [H.comp_compGen, H.comp_compGen] at hnat
    change H.compGen (u.toReflGraphHom.φ₁ ≫ f.toReflGraphHom.φ₁) _ _ =
      H.compGen _ (u.toReflGraphHom.φ₁ ≫ g.toReflGraphHom.φ₁) _
    simpa only [hc, hd] using hnat

/-- Right whiskering of an internal natural transformation. -/
def whiskerRight {G H K : InternalGroupoidCat A} {f g : InternalGroupoidCat.Hom G H}
    (α : InternalNatTrans f g) (v : InternalGroupoidCat.Hom H K) :
    InternalNatTrans (f.comp v) (g.comp v) where
  app := α.app ≫ v.toReflGraphHom.φ₁
  app_d := by rw [Category.assoc, v.toReflGraphHom.comm_d, α.app_d_assoc]; rfl
  app_c := by rw [Category.assoc, v.toReflGraphHom.comm_c, α.app_c_assoc]; rfl
  naturality := by
    have hnat := congrArg (· ≫ v.toReflGraphHom.φ₁) α.naturality
    rw [v.map_compGen, v.map_compGen] at hnat
    change K.compGen (f.toReflGraphHom.φ₁ ≫ v.toReflGraphHom.φ₁) _ _ =
      K.compGen _ (g.toReflGraphHom.φ₁ ≫ v.toReflGraphHom.φ₁) _
    simpa only [Category.assoc] using hnat

@[simp]
lemma whiskerLeft_app {E G H : InternalGroupoidCat A} (u : InternalGroupoidCat.Hom E G)
    {f g : InternalGroupoidCat.Hom G H} (α : InternalNatTrans f g) :
    (whiskerLeft u α).app = u.toReflGraphHom.φ₀ ≫ α.app := rfl

@[simp]
lemma whiskerRight_app {G H K : InternalGroupoidCat A} {f g : InternalGroupoidCat.Hom G H}
    (α : InternalNatTrans f g) (v : InternalGroupoidCat.Hom H K) :
    (whiskerRight α v).app = α.app ≫ v.toReflGraphHom.φ₁ := rfl

/-- Hom-category structure on internal functors `G ⟶ H` with internal natural transformations as
morphisms. -/
noncomputable instance instCategoryHom (G H : InternalGroupoidCat A) :
    Category.{v} (InternalGroupoidCat.Hom G H) where
  Hom f g := InternalNatTrans f g
  id f := vId f
  comp α β := vComp α β
  id_comp {f g} α := by
    apply ext
    change H.compGen (f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e) α.app _ = α.app
    have h : f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e =
        α.app ≫ H.toReflGraph.d ≫ H.toReflGraph.e := by rw [α.app_d_assoc]
    simp only [h, H.id_compGen]
  comp_id {f g} α := by
    apply ext
    change H.compGen α.app (g.toReflGraphHom.φ₀ ≫ H.toReflGraph.e) _ = α.app
    have h : g.toReflGraphHom.φ₀ ≫ H.toReflGraph.e =
        α.app ≫ H.toReflGraph.c ≫ H.toReflGraph.e := by rw [α.app_c_assoc]
    simp only [h, H.compGen_id]
  assoc α β γ := by
    apply ext
    exact H.compGen_assoc α.app β.app γ.app _ _

@[simp]
lemma id_app {G H : InternalGroupoidCat A} (f : InternalGroupoidCat.Hom G H) :
    (𝟙 f : f ⟶ f).app = f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e := rfl

@[simp]
lemma comp_app {G H : InternalGroupoidCat A} {f g h : InternalGroupoidCat.Hom G H}
    (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).app = H.compGen α.app β.app (by rw [α.app_c, β.app_d]) := rfl

@[simp]
lemma eqToHom_app {G H : InternalGroupoidCat A} {f g : InternalGroupoidCat.Hom G H} (e : f = g) :
    (eqToHom e).app = f.toReflGraphHom.φ₀ ≫ H.toReflGraph.e := by
  subst e; rfl

lemma eqToHom_comp_app {G H : InternalGroupoidCat A} {f f' g : InternalGroupoidCat.Hom G H}
    (e : f = f') (α : f' ⟶ g) :
    (eqToHom e ≫ α).app = α.app := by
  subst e
  exact congrArg InternalNatTrans.app (Category.id_comp α)

lemma comp_eqToHom_app {G H : InternalGroupoidCat A} {f g g' : InternalGroupoidCat.Hom G H}
    (α : f ⟶ g) (e : g = g') :
    (α ≫ eqToHom e).app = α.app := by
  subst e
  exact congrArg InternalNatTrans.app (Category.comp_id α)

end InternalNatTrans

namespace InternalGroupoidCat

variable {A : Type u} [Category.{v} A] [HasPullbacks A]

lemma hom_id_comp {G H : InternalGroupoidCat A} (f : Hom G H) :
    (Hom.id G).comp f = f := hom_ext (Category.id_comp f.toReflGraphHom)

lemma hom_comp_id {G H : InternalGroupoidCat A} (f : Hom G H) :
    f.comp (Hom.id H) = f := hom_ext (Category.comp_id f.toReflGraphHom)

lemma hom_assoc {E G H K : InternalGroupoidCat A} (f : Hom E G) (g : Hom G H)
    (h : Hom H K) : (f.comp g).comp h = f.comp (g.comp h) :=
  hom_ext (Category.assoc f.toReflGraphHom g.toReflGraphHom h.toReflGraphHom)

lemma whiskerLeft_eqToHom {E G H : InternalGroupoidCat A} (u : Hom E G)
    {f g : Hom G H} (e : f = g) :
    InternalNatTrans.whiskerLeft u (eqToHom e) = eqToHom (congrArg u.comp e) := by
  subst e
  exact InternalNatTrans.ext (Category.assoc _ _ _).symm

lemma whiskerRight_eqToHom {E G H : InternalGroupoidCat A} {f g : Hom E G}
    (e : f = g) (v : Hom G H) :
    InternalNatTrans.whiskerRight (eqToHom e) v = eqToHom (congrArg (·.comp v) e) := by
  subst e
  apply InternalNatTrans.ext
  change (f.toReflGraphHom.φ₀ ≫ _) ≫ v.toReflGraphHom.φ₁ = _
  rw [Category.assoc, v.toReflGraphHom.comm_e, ← Category.assoc]
  rfl

/-- Strict 2-category (`Bicategory`) structure on `InternalGroupoidCat A`. -/
noncomputable instance instBicategory : Bicategory.{v, v} (InternalGroupoidCat A) where
  Hom G H := Hom G H
  id G := Hom.id G
  comp f g := f.comp g
  homCategory G H := InternalNatTrans.instCategoryHom G H
  whiskerLeft {_ _ _} u {_ _} α := InternalNatTrans.whiskerLeft u α
  whiskerRight {_ _ _ _ _} α v := InternalNatTrans.whiskerRight α v
  associator f g h := eqToIso (hom_assoc f g h)
  leftUnitor f := eqToIso (hom_id_comp f)
  rightUnitor f := eqToIso (hom_comp_id f)
  whiskerLeft_id := by
    intro _ _ _ u f
    apply InternalNatTrans.ext
    simp [Hom.comp, Category.assoc]
  whiskerLeft_comp := by
    intro _ _ _ u _ _ _ α β
    apply InternalNatTrans.ext
    exact InternalGroupoidCat.comp_compGen _ _ _ _ _
  id_whiskerLeft := by
    intro _ _ _ _ α
    apply InternalNatTrans.ext
    dsimp only [eqToIso]
    rw [InternalNatTrans.eqToHom_comp_app, InternalNatTrans.comp_eqToHom_app]
    exact Category.id_comp α.app
  comp_whiskerLeft := by
    intro _ _ _ _ f g _ _ α
    apply InternalNatTrans.ext
    dsimp only [eqToIso]
    rw [InternalNatTrans.eqToHom_comp_app, InternalNatTrans.comp_eqToHom_app]
    exact Category.assoc _ _ _
  id_whiskerRight := by
    intro _ _ _ f v
    apply InternalNatTrans.ext
    change (f.toReflGraphHom.φ₀ ≫ _) ≫ v.toReflGraphHom.φ₁ = (f.toReflGraphHom.φ₀ ≫ _) ≫ _
    rw [Category.assoc, v.toReflGraphHom.comm_e, Category.assoc]
  comp_whiskerRight := by
    intro _ _ _ _ _ _ α β v
    apply InternalNatTrans.ext
    exact v.map_compGen α.app β.app _
  whiskerRight_id := by
    intro _ _ _ _ α
    apply InternalNatTrans.ext
    dsimp only [eqToIso]
    rw [InternalNatTrans.eqToHom_comp_app, InternalNatTrans.comp_eqToHom_app]
    exact Category.comp_id α.app
  whiskerRight_comp := by
    intro _ _ _ _ _ _ α g h
    apply InternalNatTrans.ext
    dsimp only [eqToIso]
    rw [InternalNatTrans.eqToHom_comp_app, InternalNatTrans.comp_eqToHom_app]
    exact (Category.assoc _ _ _).symm
  whisker_assoc := by
    intro _ _ _ _ f _ _ α h
    apply InternalNatTrans.ext
    dsimp only [eqToIso]
    rw [InternalNatTrans.eqToHom_comp_app, InternalNatTrans.comp_eqToHom_app]
    exact Category.assoc _ _ _
  whisker_exchange {G H K f g h i} η θ := by
    apply InternalNatTrans.ext
    have h1 : f.toReflGraphHom.φ₀ ≫ θ.app = η.app ≫ H.toReflGraph.d ≫ θ.app := by
      rw [← Category.assoc, η.app_d]
    have h2 : g.toReflGraphHom.φ₀ ≫ θ.app = η.app ≫ H.toReflGraph.c ≫ θ.app := by
      rw [← Category.assoc, η.app_c]
    have hnat := congrArg (η.app ≫ ·) θ.naturality.symm
    rw [K.comp_compGen, K.comp_compGen] at hnat
    simpa only [InternalNatTrans.comp_app, InternalNatTrans.whiskerLeft_app,
      InternalNatTrans.whiskerRight_app, h1, h2, Category.assoc] using hnat
  pentagon := by
    intro _ _ _ _ _ f g h i
    dsimp only [eqToIso]
    rw [whiskerRight_eqToHom, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle := by
    intro _ _ _ f g
    dsimp only [eqToIso]
    rw [whiskerLeft_eqToHom, whiskerRight_eqToHom, eqToHom_trans]

/-- `InternalGroupoidCat A` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrictBicategory : Bicategory.Strict (InternalGroupoidCat A) where
  id_comp f := hom_id_comp f
  comp_id f := hom_comp_id f
  assoc f g h := hom_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Underlying 1-category of `InternalGroupoidCat A` (compatible with its `Bicategory` structure).
-/
noncomputable instance instCategory : Category.{v} (InternalGroupoidCat A) :=
  StrictBicategory.category (InternalGroupoidCat A)

@[simp]
lemma id_toReflGraphHom (G : InternalGroupoidCat A) :
    (𝟙 G : G ⟶ G).toReflGraphHom = 𝟙 G.toReflGraph := rfl

@[simp]
lemma comp_toReflGraphHom {E G H : InternalGroupoidCat A} (f : E ⟶ G) (g : G ⟶ H) :
    (f ≫ g).toReflGraphHom = f.toReflGraphHom ≫ g.toReflGraphHom := rfl

end InternalGroupoidCat

/-- Forgetful functor `InternalGroupoidCat A ⥤ InternalReflGraph A`. -/
def internalGroupoidForget (A : Type u) [Category.{v} A] [HasPullbacks A] :
    InternalGroupoidCat A ⥤ InternalReflGraph A where
  obj G := G.toReflGraph
  map f := f.toReflGraphHom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma internalGroupoidForget_obj {A : Type u} [Category.{v} A] [HasPullbacks A]
    (G : InternalGroupoidCat A) :
    (internalGroupoidForget A).obj G = G.toReflGraph := rfl

@[simp]
lemma internalGroupoidForget_map {A : Type u} [Category.{v} A] [HasPullbacks A]
    {G H : InternalGroupoidCat A} (f : G ⟶ H) :
    (internalGroupoidForget A).map f = f.toReflGraphHom := rfl

section PreadditiveIso

variable (A : Type u) [Category.{v} A] [Preadditive A] [HasPullbacks A]

/-- In a preadditive category with pullbacks, every internal reflexive graph canonically carries
an internal groupoid structure via `reflGraphComp` and `reflGraphInv`. -/
noncomputable def reflGraphToInternalGroupoid :
    InternalReflGraph A ⥤ InternalGroupoidCat A where
  obj G :=
    { toReflGraph := G
      comp := reflGraphComp G
      inv := reflGraphInv G
      comp_d := reflGraphComp_d G
      comp_c := reflGraphComp_c G
      inv_d := reflGraphInv_d G
      inv_c := reflGraphInv_c G
      unitLeft_comp := unitLeft_comp_reflGraphComp G
      unitRight_comp := unitRight_comp_reflGraphComp G
      assoc_comp := assoc_reflGraphComp G
      inv_comp_left := inv_comp_reflGraphComp_left G
      inv_comp_right := inv_comp_reflGraphComp_right G }
  map f :=
    { toReflGraphHom := f
      map_comp := map_reflGraphComp f }
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma reflGraphToInternalGroupoid_obj_toReflGraph (G : InternalReflGraph A) :
    ((reflGraphToInternalGroupoid A).obj G).toReflGraph = G := rfl

@[simp]
lemma reflGraphToInternalGroupoid_obj_comp (G : InternalReflGraph A) :
    ((reflGraphToInternalGroupoid A).obj G).comp = reflGraphComp G := rfl

@[simp]
lemma reflGraphToInternalGroupoid_obj_inv (G : InternalReflGraph A) :
    ((reflGraphToInternalGroupoid A).obj G).inv = reflGraphInv G := rfl

@[simp]
lemma reflGraphToInternalGroupoid_map_toReflGraphHom {G H : InternalReflGraph A} (f : G ⟶ H) :
    ((reflGraphToInternalGroupoid A).map f).toReflGraphHom = f := rfl

private lemma internalGroupoid_eq_of_toReflGraph_eq {G H : InternalGroupoidCat A}
    (h : G.toReflGraph = H.toReflGraph) : G = H := by
  have hGcomp : G.comp = reflGraphComp G.toReflGraph :=
    reflGraphComp_unique G.toReflGraph G.comp G.unitLeft_comp G.unitRight_comp
  have hHcomp : H.comp = reflGraphComp H.toReflGraph :=
    reflGraphComp_unique H.toReflGraph H.comp H.unitLeft_comp H.unitRight_comp
  have hGinv : G.inv = reflGraphInv G.toReflGraph :=
    reflGraphInv_unique G.toReflGraph G.comp G.inv G.unitLeft_comp G.unitRight_comp
      G.inv_d G.inv_comp_right
  have hHinv : H.inv = reflGraphInv H.toReflGraph :=
    reflGraphInv_unique H.toReflGraph H.comp H.inv H.unitLeft_comp H.unitRight_comp
      H.inv_d H.inv_comp_right
  cases G; cases H; dsimp at h hGcomp hHcomp hGinv hHinv; subst h
  exact InternalGroupoidCat.ext rfl (heq_of_eq (hGcomp.trans hHcomp.symm))
    (heq_of_eq (hGinv.trans hHinv.symm))

/-- Strict left-inverse identity `internalGroupoidForget A ⋙ reflGraphToInternalGroupoid A = 𝟭`.
-/
theorem internalGroupoidForget_comp_reflGraphToInternalGroupoid :
    internalGroupoidForget A ⋙ reflGraphToInternalGroupoid A = 𝟭 (InternalGroupoidCat A) := by
  refine CategoryTheory.Functor.ext
    (fun G ↦ internalGroupoid_eq_of_toReflGraph_eq A rfl)
    (fun G H f ↦ ?_)
  apply InternalGroupoidCat.hom_ext
  have heq : ∀ {X Y : InternalGroupoidCat A} (e : X = Y),
      (eqToHom e).toReflGraphHom = eqToHom (congrArg InternalGroupoidCat.toReflGraph e) := by
    intro X Y e; subst e; rfl
  simp only [Functor.comp_map, Functor.id_map, InternalGroupoidCat.comp_toReflGraphHom]
  rw [heq, heq]
  exact ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (eqToHom_refl G.toReflGraph _).symm)).trans
    (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (eqToHom_refl H.toReflGraph _).symm)))

/-- Strict right-inverse identity `reflGraphToInternalGroupoid A ⋙ internalGroupoidForget A = 𝟭`.
-/
theorem reflGraphToInternalGroupoid_comp_internalGroupoidForget :
    reflGraphToInternalGroupoid A ⋙ internalGroupoidForget A = 𝟭 (InternalReflGraph A) := rfl

/-- The forgetful functor `InternalGroupoidCat A ⥤ InternalReflGraph A` is bijective on objects. -/
theorem internalGroupoidForget_obj_bijective :
    Function.Bijective (internalGroupoidForget A).obj := by
  refine ⟨fun G H h ↦ internalGroupoid_eq_of_toReflGraph_eq A h,
    fun G ↦ ⟨(reflGraphToInternalGroupoid A).obj G, rfl⟩⟩

/-- The forgetful functor `InternalGroupoidCat A ⥤ InternalReflGraph A` is bijective on
morphisms. -/
theorem internalGroupoidForget_map_bijective (G H : InternalGroupoidCat A) :
    Function.Bijective (@CategoryTheory.Functor.map _ _ _ _ (internalGroupoidForget A) G H) := by
  refine ⟨fun _ _ h ↦ InternalGroupoidCat.hom_ext h, fun f ↦ ?_⟩
  have hG : G.comp = reflGraphComp G.toReflGraph :=
    reflGraphComp_unique G.toReflGraph G.comp G.unitLeft_comp G.unitRight_comp
  have hH : H.comp = reflGraphComp H.toReflGraph :=
    reflGraphComp_unique H.toReflGraph H.comp H.unitLeft_comp H.unitRight_comp
  exact ⟨⟨f, by rw [hG, hH]; exact map_reflGraphComp f⟩, rfl⟩

/-- Category equivalence `InternalGroupoidCat A ≌ InternalReflGraph A` induced by the strict
isomorphism of categories `Grpd(A) ≅ RG(A)`. -/
noncomputable def internalGroupoidEquivReflGraph :
    InternalGroupoidCat A ≌ InternalReflGraph A where
  functor := internalGroupoidForget A
  inverse := reflGraphToInternalGroupoid A
  unitIso := eqToIso (internalGroupoidForget_comp_reflGraphToInternalGroupoid A).symm
  counitIso := Iso.refl _
  functor_unitIso_comp G := by
    have happ : ∀ {F₁ F₂ : InternalGroupoidCat A ⥤ InternalGroupoidCat A} (e : F₁ = F₂)
        (X : InternalGroupoidCat A),
        (internalGroupoidForget A).map ((eqToIso e).hom.app X) =
          eqToHom (congrArg (fun F ↦ (internalGroupoidForget A).obj (F.obj X)) e) := by
      intro F₁ F₂ e X; subst e; rfl
    rw [happ]
    exact (Category.comp_id _).trans (eqToHom_refl G.toReflGraph _)

end PreadditiveIso

end InternalGroupoidCategory

end Papers.arxiv_2310_00279
