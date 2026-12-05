module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Baike She, Matthew Hale, Evan
   Patterson, Matthew Klawonn, James Fairbanks, "Modeling Model Predictive Control: A Category
   Theoretic Framework for Multistage Control Problems", arXiv:2305.03820,
   https://arxiv.org/abs/2305.03820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2305_03820.ConvCategory

/-!
# Parameterized Convex Bifunctions and Control-Sequence Encoding

This module formalizes the parameterized category $\mathrm{Para}(\mathbf{Conv})$ of parameterized
convex bifunctions from Section 4.3 of Hanks et al. (`arXiv:2305.03820v1`), together with parallel
morphism combination in $\mathrm{Para}(\mathbf{Conv})$ for multi-stage coupling constraints and the
linear equivalence identifying finite-horizon control trajectories
$u : \mathrm{Fin}\,N \to \mathbb{R}^m$ with iterated parameter spaces `Para.iterParam`.

Because `ConvObj` is a strict symmetric monoidal category, `CategoryTheory.Para ConvObj`
automatically carries a category structure via `CategoryTheory.Para.instCategoryPara` in which
state spaces $X = \mathbb{R}^n$ compose sequentially by inf-multiplication while control-input
spaces $U_1, U_2$ accumulate independently via direct sum $U_2 \oplus U_1$. All results in this
module are proved under standard Lean axioms.

## Main declarations

- `ParaConv`, `paraConvObj`, `paraConvHom`: the category $\mathrm{Para}(\mathbf{Conv})$ of
  parameterized convex bifunctions and its object and morphism constructors.
- `paraConv_id_param`, `paraConv_id_apply`, `paraConv_comp_param`, `paraConv_comp_apply`,
  `paraConv_lift_param`, `paraConv_lift_apply`: explicit parameter formulas and pointwise
  inf-multiplication evaluations for identities, sequential composition, and lifted unparameterized
  convex bifunctions.
- `paraInterchangeHom`, `paraTensorObj`, `paraTensorHom`, `paraTensorHom_apply`: parallel
  composition of parameterized convex bifunctions swapping intermediate parameter and domain blocks
  via the symmetry braiding of $\mathbf{Conv}$.
- `paraWhiskerRightHom`, `paraWhiskerRightHom_apply`, `paraWhiskerRightHom_eq_paraTensorHom_lift`:
  right-whiskered parallel combination with an unparameterized bifunction $F : X_2 \nrightarrow Y_2$
  preserving the parameter object `f.param` strictly without an extra $\mathbb{R}^0$ factor.
- `iterParamEquiv`, `iterParamEquiv_zero_apply`, `iterParamEquiv_succ_apply`,
  `iterParamEquiv_succ_snoc`, `iterParamEquiv_symm_zero`, `iterParamEquiv_symm_succ`: linear
  equivalence $(\mathrm{Fin}\,N \to \mathbb{R}^m) \simeq_{\mathbb{R}}
  (\mathrm{Para.iterParam}\,\mathbb{R}^m\,N)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.03820v1`,
`\label{sec:ConvCat}` and `\label{sec:MPCinConv}`):

- `\label{def:para}` (`main.tex:942-967`): `ParaConv`, `paraConvObj`, `paraConvHom`,
  `paraConv_id_param`, `paraConv_id_apply`, `paraConv_comp_param`, `paraConv_comp_apply`,
  `paraConv_lift_param`, `paraConv_lift_apply`.
- Parallel composition in $\mathrm{Para}(\mathbf{Conv})$ (`main.tex:106-107`, `139-141`,
  `1096-1100`): `paraInterchangeHom`, `paraTensorObj`, `paraTensorHom`, `paraTensorHom_apply`,
  `paraWhiskerRightHom`, `paraWhiskerRightHom_apply`, `paraWhiskerRightHom_eq_paraTensorHom_lift`.
- Iterated parameter space of $N$-fold composition (`main.tex:1011-1031`): `iterParamEquiv`,
  `iterParamEquiv_zero_apply`, `iterParamEquiv_succ_apply`, `iterParamEquiv_succ_snoc`,
  `iterParamEquiv_symm_zero`, `iterParamEquiv_symm_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03820

open CategoryTheory MonoidalCategory Optimization

/-! ### Private coordinate and precomposition helpers -/

private lemma iInf_upperAdd_id_left {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (a₀ : α) (φ : α → EReal) :
    (⨅ a : α, EReal.upperAdd (ConvexBifunction.id α (a₀, a)) (φ a)) = φ a₀ := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ a₀).trans ?_
    rw [ConvexBifunction.id_apply_self, EReal.zero_upperAdd]
  · refine le_iInf fun a ↦ ?_
    by_cases ha : a₀ = a
    · subst ha
      rw [ConvexBifunction.id_apply_self, EReal.zero_upperAdd]
    · rw [ConvexBifunction.id_apply_of_ne ha, EReal.top_upperAdd]
      exact le_top

private lemma ofLinear_castEquiv_comp_apply {X Y Z : ConvObj} (h : X = Y)
    (G : Y ⟶ Z) (x : X.space) (z : Z.space) :
    (eqToHom h ≫ G) (x, z) =
      G (euclideanCastEquiv (congrArg ConvObj.dim h) x, z) := by
  rw [conv_eqToHom_eq_ofLinear, conv_comp_def, ConvexBifunction.comp_ofLinear_equiv]
  exact ConvexBifunction.congr_apply
    (euclideanCastEquiv (congrArg ConvObj.dim h)).symm (LinearEquiv.refl ℝ Z.space) G x z

private lemma associator_hom_comp_apply {A B C Z : ConvObj}
    (G : A ⊗ (B ⊗ C) ⟶ Z) (a : A.space) (b : B.space) (c : C.space) (z : Z.space) :
    ((α_ A B C).hom ≫ G)
      (euclideanDirectSumEquiv (A ⊗ B).dim C.dim
        (euclideanDirectSumEquiv A.dim B.dim (a, b), c), z) =
      G (euclideanDirectSumEquiv A.dim (B ⊗ C).dim
        (a, euclideanDirectSumEquiv B.dim C.dim (b, c)), z) := by
  rw [IsStrictMonoidal.associator_hom_eq, ofLinear_castEquiv_comp_apply]
  refine congrArg (fun u ↦ G (u, z)) ?_
  ext k
  obtain ⟨i | jk, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left]
    have hcast : Fin.cast (Nat.add_assoc A.dim B.dim C.dim).symm (Fin.castAdd (B.dim + C.dim) i) =
        Fin.castAdd C.dim (Fin.castAdd B.dim i) := by ext; rfl
    simp [hcast]
  · rw [finSumFinEquiv_apply_right]
    obtain ⟨j | l, rfl⟩ := finSumFinEquiv.surjective jk
    · rw [finSumFinEquiv_apply_left]
      have hcast : Fin.cast (Nat.add_assoc A.dim B.dim C.dim).symm
          (Fin.natAdd A.dim (Fin.castAdd C.dim j)) =
          Fin.castAdd C.dim (Fin.natAdd A.dim j) := by ext; rfl
      simp [hcast]
    · rw [finSumFinEquiv_apply_right]
      have hcast : Fin.cast (Nat.add_assoc A.dim B.dim C.dim).symm
          (Fin.natAdd A.dim (Fin.natAdd B.dim l)) =
          Fin.natAdd (A.dim + B.dim) l := by
        ext; exact (Nat.add_assoc A.dim B.dim l).symm
      simp [hcast]

private lemma associator_inv_comp_apply {A B C Z : ConvObj}
    (G : (A ⊗ B) ⊗ C ⟶ Z) (a : A.space) (b : B.space) (c : C.space) (z : Z.space) :
    ((α_ A B C).inv ≫ G)
      (euclideanDirectSumEquiv A.dim (B ⊗ C).dim
        (a, euclideanDirectSumEquiv B.dim C.dim (b, c)), z) =
      G (euclideanDirectSumEquiv (A ⊗ B).dim C.dim
        (euclideanDirectSumEquiv A.dim B.dim (a, b), c), z) := by
  have heq : G (euclideanDirectSumEquiv (A ⊗ B).dim C.dim
      (euclideanDirectSumEquiv A.dim B.dim (a, b), c), z) =
      ((α_ A B C).hom ≫ (α_ A B C).inv ≫ G)
        (euclideanDirectSumEquiv (A ⊗ B).dim C.dim
          (euclideanDirectSumEquiv A.dim B.dim (a, b), c), z) := by
    rw [Iso.hom_inv_id_assoc]
  rw [heq, associator_hom_comp_apply]

private lemma leftUnitor_hom_comp_apply {X Z : ConvObj}
    (G : X ⟶ Z) (u₀ : EuclideanSpace ℝ (Fin 0)) (x : X.space) (z : Z.space) :
    ((λ_ X).hom ≫ G) (euclideanDirectSumEquiv 0 X.dim (u₀, x), z) = G (x, z) := by
  rw [IsStrictMonoidal.leftUnitor_hom_eq, ofLinear_castEquiv_comp_apply]
  refine congrArg (fun u ↦ G (u, z)) ?_
  ext k
  have hcast : Fin.cast (Nat.zero_add X.dim).symm k = Fin.natAdd 0 k := by
    ext; exact (Nat.zero_add k.val).symm
  rw [euclideanCastEquiv_apply_ofLp, hcast, euclideanDirectSumEquiv_apply_natAdd]

private lemma whiskerLeft_comp_apply {W X Y Z : ConvObj}
    (f : X ⟶ Y) (G : W ⊗ Y ⟶ Z) (w : W.space) (x : X.space) (z : Z.space) :
    ((W ◁ f) ≫ G) (euclideanDirectSumEquiv W.dim X.dim (w, x), z) =
      ⨅ y : Y.space,
        EReal.upperAdd (f (x, y)) (G (euclideanDirectSumEquiv W.dim Y.dim (w, y), z)) := by
  rw [conv_comp_apply,
    ← (euclideanDirectSumEquiv W.dim Y.dim).toEquiv.iInf_comp
      (g := fun p ↦ EReal.upperAdd ((W ◁ f) (euclideanDirectSumEquiv W.dim X.dim (w, x), p))
        (G (p, z))),
    iInf_prod]
  simp only [LinearEquiv.coe_toEquiv]
  have hswap :
      (⨅ (w' : W.space) (y : Y.space),
        EReal.upperAdd ((W ◁ f) (euclideanDirectSumEquiv W.dim X.dim (w, x),
          euclideanDirectSumEquiv W.dim Y.dim (w', y)))
          (G (euclideanDirectSumEquiv W.dim Y.dim (w', y), z))) =
      ⨅ (y : Y.space) (w' : W.space),
        EReal.upperAdd (ConvexBifunction.id W.space (w, w'))
          (EReal.upperAdd (f (x, y))
            (G (euclideanDirectSumEquiv W.dim Y.dim (w', y), z))) := by
    rw [iInf_comm]
    refine iInf_congr fun y ↦ iInf_congr fun w' ↦ ?_
    rw [conv_whiskerLeft_def, convDirectSum_apply, conv_id_apply, EReal.upperAdd_assoc]
  rw [hswap]
  exact iInf_congr fun y ↦ iInf_upperAdd_id_left w _

private lemma whiskerRight_comp_apply {X Y B Z : ConvObj}
    (f : X ⟶ Y) (G : Y ⊗ B ⟶ Z) (x : X.space) (b : B.space) (z : Z.space) :
    ((f ▷ B) ≫ G) (euclideanDirectSumEquiv X.dim B.dim (x, b), z) =
      ⨅ y : Y.space,
        EReal.upperAdd (f (x, y)) (G (euclideanDirectSumEquiv Y.dim B.dim (y, b), z)) := by
  rw [conv_comp_apply,
    ← (euclideanDirectSumEquiv Y.dim B.dim).toEquiv.iInf_comp
      (g := fun p ↦ EReal.upperAdd ((f ▷ B) (euclideanDirectSumEquiv X.dim B.dim (x, b), p))
        (G (p, z))),
    iInf_prod]
  simp only [LinearEquiv.coe_toEquiv]
  refine iInf_congr fun y ↦ ?_
  have hinner :
      (⨅ b' : B.space,
        EReal.upperAdd ((f ▷ B) (euclideanDirectSumEquiv X.dim B.dim (x, b),
          euclideanDirectSumEquiv Y.dim B.dim (y, b')))
          (G (euclideanDirectSumEquiv Y.dim B.dim (y, b'), z))) =
      ⨅ b' : B.space,
        EReal.upperAdd (ConvexBifunction.id B.space (b, b'))
          (EReal.upperAdd (f (x, y))
            (G (euclideanDirectSumEquiv Y.dim B.dim (y, b'), z))) := by
    refine iInf_congr fun b' ↦ ?_
    rw [conv_whiskerRight_def, convDirectSum_apply, conv_id_apply, EReal.upperAdd_left_comm,
      ← EReal.upperAdd_assoc, EReal.upperAdd_comm (f (x, y)), EReal.upperAdd_assoc]
  rw [hinner, iInf_upperAdd_id_left]

private lemma euclideanDirectSumEquiv_zero_right (m : ℕ)
    (p : EuclideanSpace ℝ (Fin m)) (u₀ : EuclideanSpace ℝ (Fin 0)) :
    euclideanDirectSumEquiv m 0 (p, u₀) = p := by
  ext i
  have hi : i = Fin.castAdd 0 i := rfl
  conv_lhs => rw [hi]
  exact euclideanDirectSumEquiv_apply_castAdd m 0 p u₀ i

/-! ### The category `Para(Conv)` of parameterized convex bifunctions -/

/-- The category `Para(Conv)` of parameterized convex bifunctions over finite-dimensional Euclidean
spaces, obtained by applying `CategoryTheory.Para` to the strict monoidal category `ConvObj`. -/
abbrev ParaConv : Type :=
  CategoryTheory.Para ConvObj

/-- Construct the object of `ParaConv` representing the Euclidean state space `ℝ^n`. -/
@[expose] def paraConvObj (n : ℕ) : ParaConv :=
  Para.of ⟨n⟩

/-- Definitional unfolding of `paraConvObj`. -/
theorem paraConvObj_def (n : ℕ) : paraConvObj n = Para.of ⟨n⟩ :=
  rfl

/-- Underlying `ConvObj` of `paraConvObj n`. -/
@[simp]
theorem paraConvObj_as (n : ℕ) : (paraConvObj n).as = ⟨n⟩ :=
  rfl

/-- Construct a parameterized convex bifunction `X ⟶ Y` in `ParaConv` with parameter object
`U : ConvObj` and underlying convex bifunction `F : (U ⊗ X.as) ⟶ Y.as`. -/
@[expose] noncomputable def paraConvHom {X Y : ParaConv}
    (U : ConvObj) (F : (U ⊗ X.as) ⟶ Y.as) : X ⟶ Y :=
  Para.Hom.mk' U F

/-- Definitional unfolding of `paraConvHom`. -/
theorem paraConvHom_def {X Y : ParaConv} (U : ConvObj) (F : (U ⊗ X.as) ⟶ Y.as) :
    paraConvHom U F = Para.Hom.mk' U F :=
  rfl

/-- Parameter object of `paraConvHom U F`. -/
@[simp]
theorem paraConvHom_param {X Y : ParaConv} (U : ConvObj) (F : (U ⊗ X.as) ⟶ Y.as) :
    (paraConvHom U F).param = U :=
  rfl

/-- Underlying `ConvObj` morphism of `paraConvHom U F`. -/
@[simp]
theorem paraConvHom_hom {X Y : ParaConv} (U : ConvObj) (F : (U ⊗ X.as) ⟶ Y.as) :
    (paraConvHom U F).hom = F :=
  rfl

/-- The identity morphism `𝟙 X` in `ParaConv` has trivial parameter space `ℝ^0` (`⟨0⟩`). -/
theorem paraConv_id_param (X : ParaConv) : (𝟙 X : X ⟶ X).param = ⟨0⟩ :=
  rfl

/-- Pointwise evaluation of the identity morphism `𝟙 X` in `ParaConv`: at parameter `u₀ ∈ ℝ^0` and
states `(x, x')`, it equals `ConvexBifunction.id X.as.space (x, x')`. -/
theorem paraConv_id_apply (X : ParaConv) (u₀ : EuclideanSpace ℝ (Fin 0))
    (x x' : X.as.space) :
    (𝟙 X : X ⟶ X).hom (euclideanDirectSumEquiv 0 X.as.dim (u₀, x), x') =
      ConvexBifunction.id X.as.space (x, x') := by
  rw [Para.id_hom, ← Category.comp_id (λ_ X.as).hom, leftUnitor_hom_comp_apply, conv_id_apply]

/-- Sequential composition `f ≫ g` in `ParaConv` combines parameter spaces as
`g.param ⊗ f.param`. -/
theorem paraConv_comp_param {X Y Z : ParaConv} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).param = g.param ⊗ f.param :=
  rfl

/-- Pointwise inf-multiplication formula for sequential composition `f ≫ g` in `ParaConv`: at
concatenated parameters `(u₂, u₁)` and boundary states `(x, z)`, it minimizes
`f(u₁, x, y) + g(u₂, y, z)` over intermediate states `y ∈ Y`. -/
theorem paraConv_comp_apply {X Y Z : ParaConv} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u₂ : g.param.space) (u₁ : f.param.space) (x : X.as.space) (z : Z.as.space) :
    (f ≫ g).hom
      (euclideanDirectSumEquiv (g.param ⊗ f.param).dim X.as.dim
        (euclideanDirectSumEquiv g.param.dim f.param.dim (u₂, u₁), x), z) =
      ⨅ y : Y.as.space,
        EReal.upperAdd
          (f.hom (euclideanDirectSumEquiv f.param.dim X.as.dim (u₁, x), y))
          (g.hom (euclideanDirectSumEquiv g.param.dim Y.as.dim (u₂, y), z)) := by
  rw [Para.comp_hom, associator_hom_comp_apply, whiskerLeft_comp_apply]

/-- Lifting an unparameterized convex bifunction `F : X ⟶ Y` via `Para.lift ConvObj` gives trivial
parameter space `ℝ^0` (`⟨0⟩`). -/
theorem paraConv_lift_param {X Y : ConvObj} (F : X ⟶ Y) :
    ((Para.lift ConvObj).map F).param = ⟨0⟩ :=
  rfl

/-- Pointwise evaluation of `Para.lift ConvObj` on a morphism `F : X ⟶ Y` in `ConvObj`: at
trivial parameter `u₀ ∈ ℝ^0` and `(x, y)`, it recovers `F (x, y)`. -/
theorem paraConv_lift_apply {X Y : ConvObj} (F : X ⟶ Y)
    (u₀ : EuclideanSpace ℝ (Fin 0)) (x : X.space) (y : Y.space) :
    ((Para.lift ConvObj).map F).hom (euclideanDirectSumEquiv 0 X.dim (u₀, x), y) = F (x, y) := by
  change ((λ_ X).hom ≫ F) (euclideanDirectSumEquiv 0 X.dim (u₀, x), y) = F (x, y)
  exact leftUnitor_hom_comp_apply F u₀ x y

/-! ### Parallel composition in `Para(Conv)` -/

/-- Parallel object product `X₁ ⊕ X₂` in `ParaConv`, wrapping `X₁.as ⊗ X₂.as` in `ConvObj`. -/
@[expose] noncomputable def paraTensorObj (X₁ X₂ : ParaConv) : ParaConv :=
  Para.of (X₁.as ⊗ X₂.as)

/-- Definitional unfolding of `paraTensorObj`. -/
theorem paraTensorObj_def (X₁ X₂ : ParaConv) :
    paraTensorObj X₁ X₂ = Para.of (X₁.as ⊗ X₂.as) :=
  rfl

/-- Underlying `ConvObj` of `paraTensorObj X₁ X₂`. -/
@[simp]
theorem paraTensorObj_as (X₁ X₂ : ParaConv) :
    (paraTensorObj X₁ X₂).as = X₁.as ⊗ X₂.as :=
  rfl

/-- Middle-four interchange morphism `(P ⊗ Q) ⊗ (A ⊗ B) ⟶ (P ⊗ A) ⊗ (Q ⊗ B)` in `ConvObj`
swapping the inner parameter block `Q` and state block `A` via `(β_ Q A).hom`. -/
noncomputable def paraInterchangeHom (P Q A B : ConvObj) :
    (P ⊗ Q) ⊗ (A ⊗ B) ⟶ (P ⊗ A) ⊗ (Q ⊗ B) :=
  (α_ P Q (A ⊗ B)).hom ≫
    (P ◁ ((α_ Q A B).inv ≫ ((β_ Q A).hom ▷ B) ≫ (α_ A Q B).hom)) ≫
    (α_ P A (Q ⊗ B)).inv

/-- Definitional unfolding of `paraInterchangeHom`. -/
theorem paraInterchangeHom_def (P Q A B : ConvObj) :
    paraInterchangeHom P Q A B =
      (α_ P Q (A ⊗ B)).hom ≫
        (P ◁ ((α_ Q A B).inv ≫ ((β_ Q A).hom ▷ B) ≫ (α_ A Q B).hom)) ≫
        (α_ P A (Q ⊗ B)).inv := by
  rfl

private lemma paraInterchangeHom_comp_apply {P Q A B Z : ConvObj}
    (H : (P ⊗ A) ⊗ (Q ⊗ B) ⟶ Z)
    (p : P.space) (q : Q.space) (a : A.space) (b : B.space) (z : Z.space) :
    (paraInterchangeHom P Q A B ≫ H)
      (euclideanDirectSumEquiv (P ⊗ Q).dim (A ⊗ B).dim
        (euclideanDirectSumEquiv P.dim Q.dim (p, q),
          euclideanDirectSumEquiv A.dim B.dim (a, b)), z) =
      H (euclideanDirectSumEquiv (P ⊗ A).dim (Q ⊗ B).dim
        (euclideanDirectSumEquiv P.dim A.dim (p, a),
          euclideanDirectSumEquiv Q.dim B.dim (q, b)), z) := by
  rw [paraInterchangeHom_def, Category.assoc, Category.assoc, associator_hom_comp_apply,
    whiskerLeft_comp_apply]
  have hm : ∀ r : (A ⊗ (Q ⊗ B)).space,
      ((α_ Q A B).inv ≫ ((β_ Q A).hom ▷ B) ≫ (α_ A Q B).hom)
        (euclideanDirectSumEquiv Q.dim (A ⊗ B).dim
          (q, euclideanDirectSumEquiv A.dim B.dim (a, b)), r) =
        ConvexBifunction.id (A ⊗ (Q ⊗ B)).space
          (euclideanDirectSumEquiv A.dim (Q ⊗ B).dim
            (a, euclideanDirectSumEquiv Q.dim B.dim (q, b)), r) := by
    intro r
    rw [← Category.comp_id ((α_ Q A B).inv ≫ ((β_ Q A).hom ▷ B) ≫ (α_ A Q B).hom),
      Category.assoc, Category.assoc, associator_inv_comp_apply, whiskerRight_comp_apply]
    have hβ : ∀ qa : (A ⊗ Q).space,
        (β_ Q A).hom (euclideanDirectSumEquiv Q.dim A.dim (q, a), qa) =
          ConvexBifunction.id (A ⊗ Q).space
            (euclideanDirectSumEquiv A.dim Q.dim (a, q), qa) := by
      intro qa
      rw [← Category.comp_id (β_ Q A).hom, conv_braiding_hom_comp_apply, conv_id_apply]
    simp_rw [hβ]
    rw [iInf_upperAdd_id_left, associator_hom_comp_apply, conv_id_apply]
  simp_rw [hm]
  rw [iInf_upperAdd_id_left, associator_inv_comp_apply]

/-- Parallel combination `f ⊕ g` of parameterized morphisms `f : X₁ ⟶ Y₁` and `g : X₂ ⟶ Y₂` in
`ParaConv`, with combined parameter `f.param ⊗ g.param` and underlying morphism routing `(p, q)`
and `(x₁, x₂)` into `f.hom ⊗ₘ g.hom` via `paraInterchangeHom`. -/
@[expose] noncomputable def paraTensorHom {X₁ Y₁ X₂ Y₂ : ParaConv}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    paraTensorObj X₁ X₂ ⟶ paraTensorObj Y₁ Y₂ :=
  Para.Hom.mk' (f.param ⊗ g.param)
    (paraInterchangeHom f.param g.param X₁.as X₂.as ≫ (f.hom ⊗ₘ g.hom))

/-- Definitional unfolding of `paraTensorHom`. -/
theorem paraTensorHom_def {X₁ Y₁ X₂ Y₂ : ParaConv} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    paraTensorHom f g =
      Para.Hom.mk' (f.param ⊗ g.param)
        (paraInterchangeHom f.param g.param X₁.as X₂.as ≫ (f.hom ⊗ₘ g.hom)) :=
  rfl

/-- Parameter object of `paraTensorHom f g`. -/
@[simp]
theorem paraTensorHom_param {X₁ Y₁ X₂ Y₂ : ParaConv} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (paraTensorHom f g).param = f.param ⊗ g.param :=
  rfl

/-- Underlying `ConvObj` morphism of `paraTensorHom f g`. -/
theorem paraTensorHom_hom {X₁ Y₁ X₂ Y₂ : ParaConv} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (paraTensorHom f g).hom =
      paraInterchangeHom f.param g.param X₁.as X₂.as ≫ (f.hom ⊗ₘ g.hom) :=
  rfl

/-- Pointwise separability formula for `paraTensorHom f g`: at combined parameters `(p, q)`, input
states `(x₁, x₂)`, and output states `(y₁, y₂)`, it evaluates to the upper sum
`f(p, x₁, y₁) + g(q, x₂, y₂)`. -/
theorem paraTensorHom_apply {X₁ Y₁ X₂ Y₂ : ParaConv} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : f.param.space) (q : g.param.space)
    (x₁ : X₁.as.space) (x₂ : X₂.as.space)
    (y₁ : Y₁.as.space) (y₂ : Y₂.as.space) :
    (paraTensorHom f g).hom
      (euclideanDirectSumEquiv (f.param.dim + g.param.dim) (X₁.as.dim + X₂.as.dim)
        (euclideanDirectSumEquiv f.param.dim g.param.dim (p, q),
          euclideanDirectSumEquiv X₁.as.dim X₂.as.dim (x₁, x₂)),
        euclideanDirectSumEquiv Y₁.as.dim Y₂.as.dim (y₁, y₂)) =
      EReal.upperAdd
        (f.hom (euclideanDirectSumEquiv f.param.dim X₁.as.dim (p, x₁), y₁))
        (g.hom (euclideanDirectSumEquiv g.param.dim X₂.as.dim (q, x₂), y₂)) :=
  (paraInterchangeHom_comp_apply (f.hom ⊗ₘ g.hom) p q x₁ x₂
    (euclideanDirectSumEquiv Y₁.as.dim Y₂.as.dim (y₁, y₂))).trans
    (convDirectSum_apply f.hom g.hom
      (euclideanDirectSumEquiv f.param.dim X₁.as.dim (p, x₁))
      (euclideanDirectSumEquiv g.param.dim X₂.as.dim (q, x₂)) y₁ y₂)

/-- Right-whiskered parallel combination of a parameterized morphism `f : X₁ ⟶ Y₁` in `ParaConv`
with an unparameterized bifunction `F : X₂ ⟶ Y₂` in `ConvObj`, preserving parameter object
`f.param` directly without introducing a redundant `ℝ^0` factor. -/
@[expose] noncomputable def paraWhiskerRightHom {X₁ Y₁ : ParaConv} {X₂ Y₂ : ConvObj}
    (f : X₁ ⟶ Y₁) (F : X₂ ⟶ Y₂) :
    paraTensorObj X₁ (Para.of X₂) ⟶ paraTensorObj Y₁ (Para.of Y₂) :=
  Para.Hom.mk' f.param ((α_ f.param X₁.as X₂).inv ≫ (f.hom ⊗ₘ F))

/-- Definitional unfolding of `paraWhiskerRightHom`. -/
theorem paraWhiskerRightHom_def {X₁ Y₁ : ParaConv} {X₂ Y₂ : ConvObj}
    (f : X₁ ⟶ Y₁) (F : X₂ ⟶ Y₂) :
    paraWhiskerRightHom f F =
      Para.Hom.mk' f.param ((α_ f.param X₁.as X₂).inv ≫ (f.hom ⊗ₘ F)) :=
  rfl

/-- Parameter object of `paraWhiskerRightHom f F` is `f.param`. -/
@[simp]
theorem paraWhiskerRightHom_param {X₁ Y₁ : ParaConv} {X₂ Y₂ : ConvObj}
    (f : X₁ ⟶ Y₁) (F : X₂ ⟶ Y₂) :
    (paraWhiskerRightHom f F).param = f.param :=
  rfl

/-- Underlying `ConvObj` morphism of `paraWhiskerRightHom f F`. -/
theorem paraWhiskerRightHom_hom {X₁ Y₁ : ParaConv} {X₂ Y₂ : ConvObj}
    (f : X₁ ⟶ Y₁) (F : X₂ ⟶ Y₂) :
    (paraWhiskerRightHom f F).hom = (α_ f.param X₁.as X₂).inv ≫ (f.hom ⊗ₘ F) :=
  rfl

/-- Pointwise evaluation of `paraWhiskerRightHom f F`: at parameter `p ∈ f.param`, input states
`(x₁, x₂)`, and output states `(y₁, y₂)`, it evaluates to `f(p, x₁, y₁) + F(x₂, y₂)`. -/
theorem paraWhiskerRightHom_apply {X₁ Y₁ : ParaConv} {X₂ Y₂ : ConvObj}
    (f : X₁ ⟶ Y₁) (F : X₂ ⟶ Y₂)
    (p : f.param.space) (x₁ : X₁.as.space) (x₂ : X₂.space)
    (y₁ : Y₁.as.space) (y₂ : Y₂.space) :
    (paraWhiskerRightHom f F).hom
      (euclideanDirectSumEquiv f.param.dim (X₁.as.dim + X₂.dim)
        (p, euclideanDirectSumEquiv X₁.as.dim X₂.dim (x₁, x₂)),
        euclideanDirectSumEquiv Y₁.as.dim Y₂.dim (y₁, y₂)) =
      EReal.upperAdd
        (f.hom (euclideanDirectSumEquiv f.param.dim X₁.as.dim (p, x₁), y₁))
        (F (x₂, y₂)) :=
  (associator_inv_comp_apply (f.hom ⊗ₘ F) p x₁ x₂
    (euclideanDirectSumEquiv Y₁.as.dim Y₂.dim (y₁, y₂))).trans
    (convDirectSum_apply f.hom F
      (euclideanDirectSumEquiv f.param.dim X₁.as.dim (p, x₁)) x₂ y₁ y₂)

/-- Because `f.param ⊗ ⟨0⟩ = f.param` holds definitionally in `ConvObj`, `paraWhiskerRightHom f F`
equals `paraTensorHom f ((Para.lift ConvObj).map F)`. -/
theorem paraWhiskerRightHom_eq_paraTensorHom_lift {X₁ Y₁ : ParaConv} {X₂ Y₂ : ConvObj}
    (f : X₁ ⟶ Y₁) (F : X₂ ⟶ Y₂) :
    paraWhiskerRightHom f F = paraTensorHom f ((Para.lift ConvObj).map F) := by
  refine Para.Hom.ext_of_eqToHom rfl ?_
  ext ⟨w, z⟩
  obtain ⟨⟨p, x₁₂⟩, rfl⟩ :=
    (euclideanDirectSumEquiv f.param.dim (X₁.as ⊗ X₂).dim).surjective w
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (euclideanDirectSumEquiv X₁.as.dim X₂.dim).surjective x₁₂
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (euclideanDirectSumEquiv Y₁.as.dim Y₂.dim).surjective z
  have hL : (paraWhiskerRightHom f F).hom
      (euclideanDirectSumEquiv f.param.dim (X₁.as ⊗ X₂).dim
        (p, euclideanDirectSumEquiv X₁.as.dim X₂.dim (x₁, x₂)),
        euclideanDirectSumEquiv Y₁.as.dim Y₂.dim (y₁, y₂)) =
      EReal.upperAdd
        (f.hom (euclideanDirectSumEquiv f.param.dim X₁.as.dim (p, x₁), y₁))
        (F (x₂, y₂)) :=
    paraWhiskerRightHom_apply f F p x₁ x₂ y₁ y₂
  have hR : (paraTensorHom f ((Para.lift ConvObj).map F)).hom
      (euclideanDirectSumEquiv f.param.dim (X₁.as ⊗ X₂).dim
        (p, euclideanDirectSumEquiv X₁.as.dim X₂.dim (x₁, x₂)),
        euclideanDirectSumEquiv Y₁.as.dim Y₂.dim (y₁, y₂)) =
      EReal.upperAdd
        (f.hom (euclideanDirectSumEquiv f.param.dim X₁.as.dim (p, x₁), y₁))
        (F (x₂, y₂)) := by
    have hp : p = euclideanDirectSumEquiv f.param.dim 0 (p, 0) :=
      (euclideanDirectSumEquiv_zero_right f.param.dim p 0).symm
    refine (congrArg (fun v ↦ (paraTensorHom f ((Para.lift ConvObj).map F)).hom
      (euclideanDirectSumEquiv f.param.dim (X₁.as ⊗ X₂).dim
        (v, euclideanDirectSumEquiv X₁.as.dim X₂.dim (x₁, x₂)),
        euclideanDirectSumEquiv Y₁.as.dim Y₂.dim (y₁, y₂))) hp).trans ?_
    exact (paraTensorHom_apply f ((Para.lift ConvObj).map F) p 0 x₁ x₂ y₁ y₂).trans
      (congrArg (EReal.upperAdd _) (paraConv_lift_apply F 0 x₂ y₂))
  have hid : (eqToHom (rfl : f.param ⊗ (paraTensorObj X₁ (Para.of X₂)).as =
      f.param ⊗ (paraTensorObj X₁ (Para.of X₂)).as) ≫
      (paraTensorHom f ((Para.lift ConvObj).map F)).hom) =
      (paraTensorHom f ((Para.lift ConvObj).map F)).hom := by
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  exact hL.trans (hR.symm.trans (DFunLike.congr_fun hid.symm _))

/-! ### Control-sequence encoding for iterated parameter spaces (`Para.iterParam`) -/

/-- Base-case linear equivalence `(Fin 0 → ℝ^m) ≃ₗ[ℝ] (𝟙_ ConvObj).space` sending the empty
control tuple to `0 ∈ ℝ^0`. -/
noncomputable def iterParamZeroEquiv (m : ℕ) :
    (Fin 0 → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] (𝟙_ ConvObj).space where
  toFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  invFun _ := 0
  left_inv u := by ext i; exact Fin.elim0 i
  right_inv v := (euclideanSpace_fin_zero_eq_zero v).symm

/-- `iterParamZeroEquiv m` maps any `u : Fin 0 → ℝ^m` to `0`. -/
@[simp]
theorem iterParamZeroEquiv_apply (m : ℕ) (u : Fin 0 → EuclideanSpace ℝ (Fin m)) :
    iterParamZeroEquiv m u = 0 := by
  rfl

/-- `(iterParamZeroEquiv m).symm` maps any `v ∈ ℝ^0` to `0`. -/
@[simp]
theorem iterParamZeroEquiv_symm_apply (m : ℕ) (v : (𝟙_ ConvObj).space) :
    (iterParamZeroEquiv m).symm v = 0 := by
  rfl

/-- Inductive-step linear equivalence `(Fin (k + 1) → ℝ^m) ≃ₗ[ℝ] (⟨m⟩ ⊗ P).space` splitting a
horizon-`(k + 1)` control sequence into `u (Fin.last k)` and `e (Fin.init u)`. -/
noncomputable def iterParamSuccEquiv (m : ℕ) {k : ℕ} {P : ConvObj}
    (e : (Fin k → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] P.space) :
    (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] (ConvObj.mk m ⊗ P).space where
  toFun u := euclideanDirectSumEquiv m P.dim (u (Fin.last k), e (Fin.init u))
  map_add' u v := by
    have hinit : Fin.init (u + v) = Fin.init u + Fin.init v := rfl
    rw [hinit, map_add]
    exact (euclideanDirectSumEquiv m P.dim).map_add
      (u (Fin.last k), e (Fin.init u)) (v (Fin.last k), e (Fin.init v))
  map_smul' c u := by
    have hinit : Fin.init (c • u) = c • Fin.init u := rfl
    rw [hinit, map_smul]
    exact (euclideanDirectSumEquiv m P.dim).map_smul c (u (Fin.last k), e (Fin.init u))
  invFun w :=
    let s := (euclideanDirectSumEquiv m P.dim).symm w
    Fin.snoc (e.symm s.2) s.1
  left_inv u := by
    simp [Fin.snoc_init_self]
  right_inv w := by
    obtain ⟨⟨u_last, p_prev⟩, rfl⟩ := (euclideanDirectSumEquiv m P.dim).surjective w
    simp [Fin.init_snoc, Fin.snoc_last]

/-- Pointwise evaluation of `iterParamSuccEquiv m e` on `u : Fin (k + 1) → ℝ^m`. -/
@[simp]
theorem iterParamSuccEquiv_apply (m : ℕ) {k : ℕ} {P : ConvObj}
    (e : (Fin k → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] P.space)
    (u : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) :
    iterParamSuccEquiv m e u =
      euclideanDirectSumEquiv m P.dim (u (Fin.last k), e (Fin.init u)) := by
  rfl

/-- Inverse evaluation of `iterParamSuccEquiv m e` on a direct-sum pair `(u_last, p_prev)`. -/
@[simp]
theorem iterParamSuccEquiv_symm_apply (m : ℕ) {k : ℕ} {P : ConvObj}
    (e : (Fin k → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] P.space)
    (u_last : EuclideanSpace ℝ (Fin m)) (p_prev : P.space) :
    (iterParamSuccEquiv m e).symm (euclideanDirectSumEquiv m P.dim (u_last, p_prev)) =
      Fin.snoc (e.symm p_prev) u_last := by
  apply (iterParamSuccEquiv m e).injective
  rw [LinearEquiv.apply_symm_apply, iterParamSuccEquiv_apply, Fin.snoc_last, Fin.init_snoc,
    LinearEquiv.apply_symm_apply]

/-- Linear equivalence `(Fin N → ℝ^m) ≃ₗ[ℝ] (Para.iterParam ⟨m⟩ N).space` encoding a finite-horizon
control sequence `(u_0, …, u_{N-1})` into the left-associated iterated parameter space
`U ⊗ (U ⊗ ⋯ ⊗ ℝ^0)` in reverse chronological block order `(u_{N-1}, (…, (u_0, 0)))` matching
`End.of f ^ N` in `ParaConv`. -/
noncomputable def iterParamEquiv (m : ℕ) :
    (N : ℕ) → (Fin N → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] (Para.iterParam (ConvObj.mk m) N).space
  | 0 => iterParamZeroEquiv m
  | k + 1 => iterParamSuccEquiv m (iterParamEquiv m k)

/-- Unapplied base case `iterParamEquiv m 0 = iterParamZeroEquiv m`. -/
theorem iterParamEquiv_zero (m : ℕ) :
    iterParamEquiv m 0 = iterParamZeroEquiv m := by
  rfl

/-- Unapplied step case `iterParamEquiv m (k + 1) = iterParamSuccEquiv m (iterParamEquiv m k)`. -/
theorem iterParamEquiv_succ (m k : ℕ) :
    iterParamEquiv m (k + 1) = iterParamSuccEquiv m (iterParamEquiv m k) := by
  rfl

/-- At horizon `N = 0`, `iterParamEquiv m 0` maps the empty control sequence to `0 ∈ ℝ^0`. -/
theorem iterParamEquiv_zero_apply (m : ℕ) (u : Fin 0 → EuclideanSpace ℝ (Fin m)) :
    iterParamEquiv m 0 u = 0 := by
  rfl

/-- At horizon `N = k + 1`, `iterParamEquiv m (k + 1)` places `u (Fin.last k)` in the leading
`ℝ^m` block and recursively encodes `Fin.init u` in the remaining block. -/
theorem iterParamEquiv_succ_apply (m k : ℕ) (u : Fin (k + 1) → EuclideanSpace ℝ (Fin m)) :
    iterParamEquiv m (k + 1) u =
      euclideanDirectSumEquiv m (Para.iterParam (ConvObj.mk m) k).dim
        (u (Fin.last k), iterParamEquiv m k (Fin.init u)) := by
  rfl

/-- Encoding `Fin.snoc u u_last` via `iterParamEquiv m (k + 1)` pairs `u_last` with
`iterParamEquiv m k u`. -/
theorem iterParamEquiv_succ_snoc (m k : ℕ)
    (u : Fin k → EuclideanSpace ℝ (Fin m)) (u_last : EuclideanSpace ℝ (Fin m)) :
    iterParamEquiv m (k + 1) (Fin.snoc u u_last) =
      euclideanDirectSumEquiv m (Para.iterParam (ConvObj.mk m) k).dim
        (u_last, iterParamEquiv m k u) :=
  (iterParamSuccEquiv_apply m (iterParamEquiv m k) (Fin.snoc u u_last)).trans
    (by simp [Fin.snoc_last, Fin.init_snoc])

/-- Inverse of `iterParamEquiv m 0` maps any vector in `ℝ^0` to the empty control tuple `0`. -/
theorem iterParamEquiv_symm_zero (m : ℕ) (v : (Para.iterParam (ConvObj.mk m) 0).space) :
    (iterParamEquiv m 0).symm v = 0 := by
  rfl

/-- Inverse of `iterParamEquiv m (k + 1)` on a direct-sum block `(u_last, p_prev)` appends `u_last`
to `(iterParamEquiv m k).symm p_prev` via `Fin.snoc`. -/
theorem iterParamEquiv_symm_succ (m k : ℕ)
    (u_last : EuclideanSpace ℝ (Fin m)) (p_prev : (Para.iterParam (ConvObj.mk m) k).space) :
    (iterParamEquiv m (k + 1)).symm
      (euclideanDirectSumEquiv m (Para.iterParam (ConvObj.mk m) k).dim (u_last, p_prev)) =
      Fin.snoc ((iterParamEquiv m k).symm p_prev) u_last :=
  iterParamSuccEquiv_symm_apply m (iterParamEquiv m k) u_last p_prev

end Papers.arxiv_2305_03820
