module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Categories with dependent
   arrows", arXiv:2303.14754 (v1), https://arxiv.org/abs/2303.14754. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2303_14754/README.md.
-/

public import Papers.arxiv_2303_14754.DepSigma
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Examples and Witnesses of `(dep, Σ)`-Categories

Formalization of the Section 5 examples and concrete witnesses of Iosif Petrakis, "Categories with
dependent arrows" (`arXiv:2303.14754v1`): trivial `(dep, Σ)`-categories,
canonical `(dep, Σ)`- and `(fam, Σ)`-category structures on `Type u` and `Topology.BishopSet.{u}`
(`\label{ex: ssets}` and Section 5 prose), constant-family `(dep, Σ)`-categories on categories with
binary products, comparison of the canonical second projection on constant
families, and non-degenerate witnesses on `BishopSetFamily.boolFin2`,
`FamSigmaCategory.commRing ℤ`, and global-element fiber lifting.

## Main declarations

- `Papers.arxiv_2303_14754.DepSigmaCategory.trivial`: trivial `(dep, Σ)`-category structure on
  any `FamCategory`.
- `Papers.arxiv_2303_14754.DepSigmaCategory.types`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.types_isPullback`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.types`: canonical `(dep, Σ)`- and `(fam, Σ)`-category
  structures on `Type u`.
- `Papers.arxiv_2303_14754.BishopSetFamily.sigma`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.bishSet_isPullback`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.bishSet`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.bishSet`: Bishop Sigma-sets and canonical `(dep, Σ)`-
  and `(fam, Σ)`-category structures on `Topology.BishopSet.{u}`.
- `Papers.arxiv_2303_14754.DepSigmaCategory.const`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.constCanonicalPr₂_snd`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.constCanonicalPr₂_eq`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.constDependentObjEquiv_symm_pr₂Canonical`:
  constant-family `(dep, Σ)`-category structure and identification of `pr₂Canonical` with
  `Limits.prod.lift (𝟙 (Limits.prod a b)) Limits.prod.snd` and `(DepSigmaCategory.const C).pr₂`.
- `Papers.arxiv_2303_14754.witness_bishSet_boolFin2_pr₂`,
  `Papers.arxiv_2303_14754.witness_commRing_int_depSigma`,
  `Papers.arxiv_2303_14754.witness_commRing_int_pr₂`,
  `Papers.arxiv_2303_14754.witness_globalElement_fiberLift_types`: non-degenerate witness
  theorems proved under standard Lean axioms.

## Source correspondence

- `\label{ex: exdstrivial}` (`arXiv:2303.14754v1`, Section 5):
  `Papers.arxiv_2303_14754.DepSigmaCategory.trivial`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.trivial_toFamSigmaCategory`.
- `\label{ex: ssets}` (`arXiv:2303.14754v1`, Section 3) and Section 5 prose remark (`Type(U)` and
  `BishSet`): `Papers.arxiv_2303_14754.DepSigmaCategory.types_isPullback`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.types`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.types`,
  `Papers.arxiv_2303_14754.BishopSetFamily.sigma`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.bishSet_isPullback`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.bishSet`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.bishSet`,
  `Papers.arxiv_2303_14754.witness_bishSet_boolFin2_pr₂`.
- `\label{ex: exds2}` (`arXiv:2303.14754v1`, Section 5):
  `Papers.arxiv_2303_14754.DepSigmaCategory.const`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.const_toDepCategory`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.const_toFamSigmaCategory`.
- `\label{thm: typeisdsi}` (`arXiv:2303.14754v1`, Section 5):
  `Papers.arxiv_2303_14754.witness_commRing_int_depSigma`,
  `Papers.arxiv_2303_14754.witness_commRing_int_pr₂`.
- `\label{ex: expr22}` (`arXiv:2303.14754v1`, Section 5):
  `Papers.arxiv_2303_14754.DepSigmaCategory.constCanonicalPr₂_snd`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.constCanonicalPr₂_eq`,
  `Papers.arxiv_2303_14754.DepSigmaCategory.constDependentObjEquiv_symm_pr₂Canonical`.
- `(\ref{eq: prelement})` and `\label{prp: elsigma}` (`arXiv:2303.14754v1`, Section 5):
  `Papers.arxiv_2303_14754.witness_globalElement_fiberLift_types`.

## Formalization Notes

None in the declarations of this module. (In `\label{ex: exds2}`, the minor typographic slip
writing `pr₂^{a, b ∘ f}` for `pr₂^{c, b ∘ f}` is handled cleanly.)
-/

public section

namespace Papers.arxiv_2303_14754

open CategoryTheory PaperLib PaperLib.Topology
open scoped Papers.arxiv_2303_14754

universe w v u

/-! ### 1. Trivial and Type-Theoretic `(dep, Σ)`-Categories -/

namespace DepSigmaCategory

section TypeExamples

/-- Trivial `(dep, Σ)`-category structure on any `FamCategory`, combining `DepCategory.trivial F`
and `FamSigmaCategory.trivial F` with `pr₂ _ _ := PUnit.unit`. -/
@[expose, simps toDepCategory sigmaObj pr₁ sigmaMap pr₂]
def trivial {C : Type u} [Category.{v} C] (F : FamCategory.{w} C) :
    DepSigmaCategory.{w, 0} C where
  toDepCategory := DepCategory.trivial F
  sigmaObj a _ := a
  pr₁ a _ := 𝟙 a
  sigmaMap _ f := f
  isPullback _ f := IsPullback.id_vert f
  sigmaMap_id _ := by simp
  sigmaMap_comp _ _ _ := by simp
  pr₂ _ _ := PUnit.unit
  pr₂_comp _ _ := HEq.rfl

/-- Underlying `(fam, Σ)`-structure of `DepSigmaCategory.trivial F`. -/
@[simp]
lemma trivial_toFamSigmaCategory {C : Type u} [Category.{v} C] (F : FamCategory.{w} C) :
    (trivial F).toFamSigmaCategory = FamSigmaCategory.trivial F :=
  rfl

/-- Pullback square for reindexing a type family `l : I → Type u` along `f : J ⟶ I` in
`Type u`. -/
lemma types_isPullback {I J : Type u} (l : I → Type u) (f : J ⟶ I) :
    IsPullback (TypeCat.ofHom fun p : Σ j, l (f j) ↦ ⟨f p.1, p.2⟩)
      (TypeCat.ofHom (Sigma.fst : (Σ j, l (f j)) → J))
      (TypeCat.ofHom (Sigma.fst : (Σ i, l i) → I)) f := by
  rw [Limits.Types.isPullback_iff]
  refine ⟨rfl, fun x y ⟨h₁, h₂⟩ ↦ ?_, fun x j hj ↦ ?_⟩
  · cases x
    cases y
    dsimp at h₁ h₂
    subst h₂
    cases h₁
    rfl
  · refine ⟨⟨j, hj ▸ x.2⟩, ?_, rfl⟩
    cases x
    dsimp at hj
    subst hj
    rfl

/-- Canonical `(dep, Σ)`-category structure on `Type u`, extending `DepCategory.types.{u, u}` with
dependent sum `Σ i : I, l i` and second projection `fun p ↦ p.2`. -/
@[expose, simps sigmaObj pr₁ sigmaMap pr₂]
def types : DepSigmaCategory.{u + 1, u} (Type u) where
  fHom I := I → Type u
  comp l f := l ∘ f
  dHom l := ∀ i, l i
  dApp x f := fun j ↦ x (f j)
  dApp_id _ := HEq.rfl
  dApp_comp _ _ _ := HEq.rfl
  sigmaObj I l := Σ i : I, l i
  pr₁ _ _ := TypeCat.ofHom Sigma.fst
  sigmaMap l f := TypeCat.ofHom fun p ↦ ⟨f p.1, p.2⟩
  isPullback l f := types_isPullback l f
  sigmaMap_id _ := by rw [eqToHom_refl]; rfl
  sigmaMap_comp _ _ _ := by rw [eqToHom_refl]; rfl
  pr₂ _ _ := fun p ↦ p.2
  pr₂_comp _ _ := HEq.rfl

/-- Underlying `DepCategory` structure of `DepSigmaCategory.types`. -/
@[simp]
lemma types_toDepCategory : (types.{u}).toDepCategory = DepCategory.types.{u, u} :=
  rfl

end TypeExamples

end DepSigmaCategory

/-- Canonical `(fam, Σ)`-category structure on `Type u`: the Sigma-type `Σ i : I, l i` with first
projection `Sigma.fst`. -/
abbrev FamSigmaCategory.types : FamSigmaCategory.{u + 1} (Type u) :=
  DepSigmaCategory.types.toFamSigmaCategory

/-! ### 2. Bishop Sigma-Sets and `(dep, Σ)`-Category Structure on `BishopSet` -/

namespace BishopSetFamily

/-- The Sigma Bishop set `∑_{i ∈ I} λ_0(i)` associated to a family of Bishop sets
`l : BishopSetFamily.{u, u} I`. -/
@[expose]
def sigma {I : BishopSet.{u}} (l : BishopSetFamily.{u, u} I) : BishopSet.{u} where
  carrier := Σ i : I, l.fiber i
  setoid :=
    { r := fun p q ↦ ∃ h : p.1 ≈ q.1, l.transport h p.2 ≈ q.2
      iseqv :=
        ⟨fun p ↦ ⟨Setoid.refl p.1, l.transport_refl _ p.2⟩,
         fun ⟨h, hxy⟩ ↦ ⟨Setoid.symm h,
           Setoid.trans (l.transport_map_rel (Setoid.symm h) (Setoid.symm hxy))
             (l.transport_symm h (Setoid.symm h) _)⟩,
         fun ⟨h₁, hxy⟩ ⟨h₂, hyz⟩ ↦ ⟨Setoid.trans h₁ h₂,
           Setoid.trans (Setoid.symm (l.transport_trans h₁ h₂ (Setoid.trans h₁ h₂) _))
             (Setoid.trans (l.transport_map_rel h₂ hxy) hyz)⟩⟩ }

/-- Underlying carrier of `l.sigma`. -/
@[simp]
lemma sigma_carrier {I : BishopSet.{u}} (l : BishopSetFamily.{u, u} I) :
    (l.sigma).carrier = Σ i : I, l.fiber i :=
  rfl

/-- Setoid equivalence on `l.sigma`. -/
@[simp]
lemma sigma_rel {I : BishopSet.{u}} (l : BishopSetFamily.{u, u} I) (p q : l.sigma) :
    p ≈ q ↔ ∃ h : p.1 ≈ q.1, l.transport h p.2 ≈ q.2 :=
  Iff.rfl

end BishopSetFamily

namespace DepSigmaCategory

section BishopSetExamples

private lemma bishSet_transport_cast {I : BishopSet.{u}} (l : BishopSetFamily.{u, u} I)
    {i₁ i₂ j₁ j₂ : I} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (h : i₁ ≈ j₁) (h' : i₂ ≈ j₂) {v₁ : l.fiber i₁} {v₂ : l.fiber j₁}
    (hv : l.transport h v₁ ≈ v₂) :
    l.transport h' (cast (congrArg (fun i ↦ (l.fiber i).carrier) hi) v₁) ≈
      cast (congrArg (fun i ↦ (l.fiber i).carrier) hj) v₂ := by
  subst hi
  subst hj
  exact hv

private lemma bishSet_sigma_cast {I : BishopSet.{u}} (l : BishopSetFamily.{u, u} I)
    {i₂ : I} (x : Σ i : I, l.fiber i) (hx : x.1 = i₂) :
    (⟨i₂, cast (congrArg (fun i ↦ (l.fiber i).carrier) hx) x.2⟩ : Σ i, l.fiber i) = x := by
  cases x
  dsimp at hx
  subst hx
  rfl

private lemma bishSet_sigma_uniq {I J : BishopSet.{u}} (l : BishopSetFamily.{u, u} I) (f : J ⟶ I)
    (a : Σ j : J, l.fiber (f.toFun j)) (b : Σ i : I, l.fiber i) (j : J)
    (hsnd : a.1 = j) (hfst : (⟨f.toFun a.1, a.2⟩ : Σ i, l.fiber i) = b) (hc : b.1 = f.toFun j) :
    a = ⟨j, cast (congrArg (fun i ↦ (l.fiber i).carrier) hc) b.2⟩ := by
  cases a
  cases b
  dsimp at hsnd hfst hc
  subst hsnd
  cases hfst
  rfl

/-- Pullback square for reindexing a Bishop-set family `l : BishopSetFamily.{u, u} I` along
`f : J ⟶ I` in `Topology.BishopSet.{u}`. -/
lemma bishSet_isPullback {I J : BishopSet.{u}} (l : BishopSetFamily.{u, u} I) (f : J ⟶ I) :
    IsPullback
      (⟨fun p ↦ ⟨f.toFun p.1, p.2⟩, fun {_ _} ⟨h, hxy⟩ ↦ ⟨f.map_rel h, hxy⟩⟩ :
        BishopFun (FamCategory.bishSet.comp l f).sigma l.sigma)
      (⟨Sigma.fst, fun {_ _} ⟨h, _⟩ ↦ h⟩ :
        BishopFun (FamCategory.bishSet.comp l f).sigma J)
      (⟨Sigma.fst, fun {_ _} ⟨h, _⟩ ↦ h⟩ : BishopFun l.sigma I) f := by
  refine ⟨⟨rfl⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ ⟨fun x ↦ ⟨s.snd.toFun x, cast (congrArg (fun i ↦ (l.fiber i).carrier)
        (congr_fun (congrArg BishopFun.toFun s.condition) x)) (s.fst.toFun x).2⟩,
      fun {x y} hxy ↦ ?_⟩)
    ?_ ?_ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := s.fst.map_rel hxy
    have hcx := congr_fun (congrArg BishopFun.toFun s.condition) x
    have hcy := congr_fun (congrArg BishopFun.toFun s.condition) y
    exact ⟨s.snd.map_rel hxy,
      bishSet_transport_cast l hcx hcy h₁ (f.map_rel (s.snd.map_rel hxy)) h₂⟩
  · intro s
    apply BishopFun.ext
    intro x
    exact bishSet_sigma_cast l (s.fst.toFun x) (congr_fun (congrArg BishopFun.toFun s.condition) x)
  · intro s
    rfl
  · intro s m hm₁ hm₂
    apply BishopFun.ext
    intro x
    exact bishSet_sigma_uniq l f (m.toFun x) (s.fst.toFun x) (s.snd.toFun x)
      (congr_fun (congrArg BishopFun.toFun hm₂) x)
      (congr_fun (congrArg BishopFun.toFun hm₁) x)
      (congr_fun (congrArg BishopFun.toFun s.condition) x)

/-- Canonical `(dep, Σ)`-category structure on `Topology.BishopSet.{u}`, extending
`DepCategory.bishSet.{u, u}` with Bishop Sigma-sets `BishopSetFamily.sigma l` and canonical second
projections. -/
@[expose, simps sigmaObj pr₁ sigmaMap pr₂]
def bishSet : DepSigmaCategory.{u + 1, u} BishopSet.{u} where
  fHom I := BishopSetFamily.{u, u} I
  comp := FamCategory.bishSet.comp
  dHom {I} l :=
    { x : ∀ i : I, l.fiber i // ∀ {i j : I} (h : i ≈ j), l.transport h (x i) ≈ x j }
  dApp x f := ⟨fun j ↦ x.1 (f.toFun j), fun h ↦ x.2 (f.map_rel h)⟩
  dApp_id _ := HEq.rfl
  dApp_comp _ _ _ := HEq.rfl
  sigmaObj _ l := l.sigma
  pr₁ _ _ := ⟨Sigma.fst, fun {_ _} ⟨h, _⟩ ↦ h⟩
  sigmaMap l f := ⟨fun p ↦ ⟨f.toFun p.1, p.2⟩, fun {_ _} ⟨h, hxy⟩ ↦ ⟨f.map_rel h, hxy⟩⟩
  isPullback l f := bishSet_isPullback l f
  sigmaMap_id _ := rfl
  sigmaMap_comp _ _ _ := rfl
  pr₂ _ _ := ⟨fun p ↦ p.2, fun {_ _} hpq ↦ hpq.choose_spec⟩
  pr₂_comp _ _ := HEq.rfl

/-- Underlying `DepCategory` structure of `DepSigmaCategory.bishSet`. -/
@[simp]
lemma bishSet_toDepCategory : (bishSet.{u}).toDepCategory = DepCategory.bishSet.{u, u} :=
  rfl

end BishopSetExamples

end DepSigmaCategory

/-- Canonical `(fam, Σ)`-category structure on `Topology.BishopSet.{u}`: the Bishop Sigma-set
`l.sigma` with first projection `Sigma.fst`. -/
abbrev FamSigmaCategory.bishSet : FamSigmaCategory.{u + 1} BishopSet.{u} :=
  DepSigmaCategory.bishSet.toFamSigmaCategory

/-! ### 3. Constant-Family `(dep, Σ)`-Categories and Canonical Second Projection -/

namespace DepSigmaCategory

section ConstExamples

/-- Constant-family `(dep, Σ)`-category structure on any category `C` with binary products,
combining `DepCategory.const C` and `FamSigmaCategory.const C` with `pr₂ _ _ := Limits.prod.snd`. -/
@[expose, simps sigmaObj pr₁ sigmaMap pr₂]
noncomputable def const (C : Type u) [Category.{v} C] [Limits.HasBinaryProducts C] :
    DepSigmaCategory.{u, v} C where
  fHom _ := C
  comp b _ := b
  dHom {a} b := (a ⟶ b)
  dApp f g := g ≫ f
  dApp_id f := heq_of_eq (Category.id_comp f)
  dApp_comp f g h := heq_of_eq (Category.assoc h g f)
  sigmaObj a b := Limits.prod a b
  pr₁ _ _ := Limits.prod.fst
  sigmaMap b f := Limits.prod.map f (𝟙 b)
  isPullback b f := (IsPullback.of_prod_fst_with_id f b).flip
  sigmaMap_id _ := by simp
  sigmaMap_comp _ _ _ := by simp
  pr₂ _ _ := Limits.prod.snd
  pr₂_comp _ _ := heq_of_eq (by simp)

/-- Underlying `DepCategory` structure of `DepSigmaCategory.const C`. -/
@[simp]
lemma const_toDepCategory (C : Type u) [Category.{v} C] [Limits.HasBinaryProducts C] :
    (const C).toDepCategory = DepCategory.const C :=
  rfl

/-- Underlying `(fam, Σ)`-structure of `DepSigmaCategory.const C`. -/
@[simp]
lemma const_toFamSigmaCategory (C : Type u) [Category.{v} C] [Limits.HasBinaryProducts C] :
    (const C).toFamSigmaCategory = FamSigmaCategory.const C :=
  rfl

variable {C : Type u} [Category.{v} C] [Limits.HasBinaryProducts C]

/-- Second projection of `pr₂Canonical` on `FamSigmaCategory.const C` equals `Limits.prod.snd`,
matching `(DepSigmaCategory.const C).pr₂ a b`. -/
@[simp]
lemma constCanonicalPr₂_snd (a b : C) :
    ((FamSigmaCategory.const C).pr₂Canonical a b).hom ≫ Limits.prod.snd = Limits.prod.snd := by
  let ψ : Limits.prod a b ⟶ Limits.prod (Limits.prod a b) b :=
    ((FamSigmaCategory.const C).pr₂Canonical a b).hom
  have hsig : ψ ≫ Limits.prod.map Limits.prod.fst (𝟙 b) = 𝟙 (Limits.prod a b) :=
    (FamSigmaCategory.const C).pr₂Canonical_comp_sigmaMap a b
  have hsnd := congrArg (· ≫ Limits.prod.snd) hsig
  simp only [Category.assoc, Limits.prod.map_snd, Category.comp_id, Category.id_comp] at hsnd
  exact hsnd

/-- Product-lift characterization of `pr₂Canonical` on `FamSigmaCategory.const C`:
`pr₂'^{a, b} = ⟨1_{a × b}, pr_b⟩`. -/
lemma constCanonicalPr₂_eq (a b : C) :
    ((FamSigmaCategory.const C).pr₂Canonical a b).hom =
      Limits.prod.lift (𝟙 (Limits.prod a b)) Limits.prod.snd := by
  let ψ : Limits.prod a b ⟶ Limits.prod (Limits.prod a b) b :=
    ((FamSigmaCategory.const C).pr₂Canonical a b).hom
  change ψ = Limits.prod.lift (𝟙 (Limits.prod a b)) Limits.prod.snd
  apply Limits.prod.hom_ext
  · rw [Limits.prod.lift_fst]
    exact ((FamSigmaCategory.const C).pr₂Canonical a b).comp_pr₁
  · rw [Limits.prod.lift_snd]
    exact constCanonicalPr₂_snd a b

/-- Under `DepCategory.constDependentObjEquiv`, `(FamSigmaCategory.const C).pr₂Canonical a b`
identifies with `(DepSigmaCategory.const C).pr₂ a b`. -/
lemma constDependentObjEquiv_symm_pr₂Canonical (a b : C) :
    (DepCategory.constDependentObjEquiv (Limits.prod a b) b).symm
        ((FamSigmaCategory.const C).pr₂Canonical a b) =
      ((DepSigmaCategory.const C).pr₂ a b : Limits.prod a b ⟶ b) := by
  have h :
      (DepCategory.constDependentObjEquiv (Limits.prod a b) b).symm
          ((FamSigmaCategory.const C).pr₂Canonical a b) =
        ((FamSigmaCategory.const C).pr₂Canonical a b).hom ≫ Limits.prod.snd :=
    DepCategory.constDependentObjEquiv_symm_apply (a := Limits.prod a b) (b := b) _
  rw [h, constCanonicalPr₂_snd, const_pr₂]

end ConstExamples

end DepSigmaCategory

/-! ### 4. Concrete Non-Degenerate Witness Theorems -/

/-- Non-degenerate witness: in `DepSigmaCategory.bishSet.{0}`, the second-projection dependent
arrow `pr₂` over the non-discrete type-changing family `BishopSetFamily.boolFin2` evaluates to
`false` on `⟨false, false⟩` and `(1 : Fin 2)` on `⟨true, (1 : Fin 2)⟩`. -/
theorem witness_bishSet_boolFin2_pr₂ :
    ∃ Φ : DepSigmaCategory.bishSet.{0}.dHom
      (DepSigmaCategory.bishSet.{0}.comp BishopSetFamily.boolFin2
        (DepSigmaCategory.bishSet.{0}.pr₁ (indiscreteBishopSet Bool) BishopSetFamily.boolFin2)),
      Φ.1 ⟨false, false⟩ = false ∧ Φ.1 ⟨true, (1 : Fin 2)⟩ = (1 : Fin 2) :=
  ⟨DepSigmaCategory.bishSet.{0}.pr₂ (indiscreteBishopSet Bool) BishopSetFamily.boolFin2, rfl, rfl⟩

/-- Non-degenerate witness: `SingleObj (Multiplicative ℤ)` carries the canonical
`(dep, Σ)`-category structure `(FamSigmaCategory.commRing ℤ).toDepSigmaCategory` and has no
terminal object. -/
theorem witness_commRing_int_depSigma :
    Nonempty (DepSigmaCategory.{0, 0} (SingleObj (Multiplicative ℤ))) ∧
      IsEmpty (Limits.HasTerminal (SingleObj (Multiplicative ℤ))) :=
  ⟨⟨(FamSigmaCategory.commRing ℤ).toDepSigmaCategory⟩,
    not_hasTerminal_singleObj_multiplicative_int⟩

/-- Non-degenerate witness: for every `(a, b) : ℤ × ℤ`, the canonical second projection `pr₂` in
`(FamSigmaCategory.commRing ℤ).toDepSigmaCategory` at `(a, b)` has underlying morphism
`Multiplicative.ofAdd (-((a * b + a) * (a * b + b)))`. -/
theorem witness_commRing_int_pr₂ (a b : ℤ) :
    ((FamSigmaCategory.commRing ℤ).toDepSigmaCategory.pr₂
        (SingleObj.star (Multiplicative ℤ)) (a, b)).hom =
      Multiplicative.ofAdd (-((a * b + a) * (a * b + b))) := by
  have hcomp := (FamSigmaCategory.commRing ℤ).pr₂Canonical_comp_pr₁
    (SingleObj.star (Multiplicative ℤ)) (a, b)
  change Multiplicative.ofAdd
      ((a * b + a) * (a * b + b) +
        Multiplicative.toAdd ((FamSigmaCategory.commRing ℤ).pr₂Canonical
          (SingleObj.star (Multiplicative ℤ)) (a, b)).hom) =
    Multiplicative.ofAdd (0 : ℤ) at hcomp
  have hadd : (a * b + a) * (a * b + b) +
      Multiplicative.toAdd ((FamSigmaCategory.commRing ℤ).pr₂Canonical
        (SingleObj.star (Multiplicative ℤ)) (a, b)).hom = 0 :=
    Multiplicative.ofAdd.injective hcomp
  exact Multiplicative.toAdd.injective (eq_neg_of_add_eq_zero_right hadd)

/-- Non-degenerate witness of `pr₂_comp_globalElement` (`(\ref{eq: prelement})`) and every
conjunct of `\label{prp: elsigma}` (`(\ref{eq: pr0})`–`(\ref{eq: pr4})`) in
`DepSigmaCategory.types.{0}` over the non-constant family `Bool.rec ℕ (Fin 2)` on `Bool`,
comparing distinct global elements `⟨true, 0⟩ ≠ ⟨true, 1⟩` sharing base projection `true`. -/
theorem witness_globalElement_fiberLift_types :
    let DS := DepSigmaCategory.types.{0}
    let l : DS.fHom Bool := fun b ↦ Bool.rec ℕ (Fin 2) b
    let z : PUnit.{1} ⟶ DS.sigmaObj Bool l := TypeCat.ofHom fun _ ↦ ⟨true, (0 : Fin 2)⟩
    let w : PUnit.{1} ⟶ DS.sigmaObj Bool l := TypeCat.ofHom fun _ ↦ ⟨true, (1 : Fin 2)⟩
    let hT : Limits.IsTerminal PUnit.{1} :=
      Limits.IsTerminal.ofUniqueHom (fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit) fun _ _ ↦ rfl
    (z ≫ DS.pr₁ Bool l = w ≫ DS.pr₁ Bool l) ∧
      z ≠ w ∧
      (DS.fiberLift hT l z ≫ hT.from (DS.sigmaObj PUnit.{1} (DS.comp l (z ≫ DS.pr₁ Bool l))) =
        𝟙 PUnit.{1}) ∧
      (DS.fiberLift hT l z ≫ DS.sigmaMap l (z ≫ DS.pr₁ Bool l) = z) ∧
      (DS.dApp (DS.pr₂ Bool l) z ≍
        DS.dApp (DS.pr₂ PUnit.{1} (DS.comp l (z ≫ DS.pr₁ Bool l))) (DS.fiberLift hT l z)) ∧
      (DS.dApp (DS.pr₂ Bool l) (DS.sigmaMap l (z ≫ DS.pr₁ Bool l)) ≍
        DS.pr₂ PUnit.{1} (DS.comp l (z ≫ DS.pr₁ Bool l))) ∧
      (z ≫ DS.pr₁ Bool l = z ≫ DS.pr₁ Bool l ∧
        DS.fiberLift hT l z = DS.fiberLift hT l z ≫ DS.transportArrow hT l rfl) ∧
      (¬ ∃ h : z ≫ DS.pr₁ Bool l = w ≫ DS.pr₁ Bool l,
        DS.fiberLift hT l w = DS.fiberLift hT l z ≫ DS.transportArrow hT l h) ∧
      (DS.dApp (DS.pr₂ Bool l) z ≍ DS.dApp (DS.pr₂ Bool l) z) := by
  let DS := DepSigmaCategory.types.{0}
  let l : DS.fHom Bool := fun b ↦ Bool.rec ℕ (Fin 2) b
  let z : PUnit.{1} ⟶ DS.sigmaObj Bool l := TypeCat.ofHom fun _ ↦ ⟨true, (0 : Fin 2)⟩
  let w : PUnit.{1} ⟶ DS.sigmaObj Bool l := TypeCat.ofHom fun _ ↦ ⟨true, (1 : Fin 2)⟩
  let hT : Limits.IsTerminal PUnit.{1} :=
    Limits.IsTerminal.ofUniqueHom (fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit) fun _ _ ↦ rfl
  have hne : z ≠ w := by
    intro h
    have hv := congrArg (fun f : PUnit.{1} ⟶ Σ b : Bool, Bool.rec ℕ (Fin 2) b ↦ f PUnit.unit) h
    cases hv
  refine ⟨rfl, hne,
    DS.fiberLift_comp_terminal_from hT l z,
    DS.fiberLift_comp_sigmaMap hT l z,
    DS.dApp_pr₂_eq_dApp_pr₂_fiberLift hT l z,
    DS.pr₂_comp_globalElement hT l (z ≫ DS.pr₁ Bool l),
    ⟨rfl, ((DS.globalElement_eq_iff_transportArrow hT l z z).mp rfl).choose_spec⟩,
    fun h ↦ hne ((DS.globalElement_eq_iff_transportArrow hT l z w).mpr h),
    DS.dApp_pr₂_congr l rfl⟩

end Papers.arxiv_2303_14754
