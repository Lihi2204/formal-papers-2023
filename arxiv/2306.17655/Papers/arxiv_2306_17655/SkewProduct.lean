module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Skew-Product Dynamical Systems

Formalization of Section 2 ("Skew-product dynamical systems") of Néstor Jara,
*Groupoid morphisms as an algebraic structure for nonautonomous dynamics* (`arXiv:2306.17655`,
`main.tex`, lines 139–281).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
- **Evaluation and partial evaluation maps**: `evalProd`, `evalGroup`, `evalSpace`,
  `partialEvalGroup`, `partialEvalSpace`, `evalProd_eq_evalGroup_partialEvalSpace`,
  `evalProd_eq_evalSpace_partialEvalGroup`,
  `evalGroup_partialEvalSpace_eq_evalSpace_partialEvalGroup`, `hullGroupSlice`, `hullSpaceSlice`.
- **Admissible hulls**: `IsAdmissibleHull`, `isAdmissibleHull_def`, `isAdmissibleHull_iff`,
  `isAdmissibleHull_iff_partialEvalGroup`, `isAdmissibleHull_iff_hullGroupSlice`,
  `IsAdmissibleHull.homeomorphAt`, `IsAdmissibleHull.homeomorphAt_toContinuousMap`,
  `IsAdmissibleHull.homeomorphAt_apply`, `IsAdmissibleHull.homeomorphAt_unique`,
  `IsAdmissibleHull.apply_one`.
- **Right translation action, saturation, and skew-flow**: `rightTranslateAction`,
  `rightTranslateMulAction`, `continuous_rightTranslateAction`,
  `continuousSMul_rightTranslateMulAction`, `rightTranslateSaturation`,
  `rightTranslateAction_mem_rightTranslateSaturation`, `rightTranslateSaturationAction`,
  `rightTranslateSaturationMulAction`, `continuous_rightTranslateSaturationAction`, `tildeTheta`,
  `skewFlow`, `tildePi`, `continuous_tildeTheta`, `continuous_skewFlow`, `continuous_tildePi`.
- **Skew-product dynamical systems**: `IsSkewProduct`, `isSkewProduct_def`, `isSkewProduct_iff`,
  `IsSkewProduct.toMulAction`, `IsSkewProduct.continuousSMul`, `tildeTheta_eq_tildePi`,
  `IsSkewProduct.homeomorphAt_mul`, `IsTransitiveSkewProduct`, `isTransitiveSkewProduct_def`,
  `isTransitiveSkewProduct_iff`.
- **Autonomous actions and nonautonomous difference equations**: `actionContinuousMap`,
  `isAdmissibleHull_singleton_actionContinuousMap`, `isSkewProduct_singleton_actionContinuousMap`,
  `isTransitiveSkewProduct_singleton_actionContinuousMap`, `diffEqHomeo`, `diffEqHomeo_add_nat`,
  `diffEqHomeo_sub_nat`, `diffEqSol`, `diffEqSol_self`, `diffEqSol_succ`, `diffEqSol_unique`,
  `diffEqSol_trans`, `diffEqMap`, `diffEqHull`, `diffEqShift`, `isAdmissibleHull_diffEqHull`,
  `isSkewProduct_diffEqHull_of_continuous_symm`, `isSkewProduct_diffEqHull`,
  `isSkewProduct_diffEqHull_of_compact_t2`, `isTransitiveSkewProduct_diffEqHull`, and the
  nonautonomous shear witness `shearCLE`, `shearHomeomorph`, `shearFamily`,
  `isSkewProduct_shearFamily`, `diffEqMap_shearFamily_injective`.

## Source correspondence

Corresponds to Section 2 (`lines 139–281`) of `main.tex`:
- Evaluation maps, partial evaluation maps, factorization identities, and slices (`lines 144–158`):
  `evalProd`, `evalGroup`, `evalSpace`, `partialEvalGroup`, `partialEvalSpace`,
  `evalProd_eq_evalGroup_partialEvalSpace`, `evalProd_eq_evalSpace_partialEvalGroup`,
  `hullGroupSlice`, `hullSpaceSlice`.
- Admissible hulls (`Definition 2.1`, `lines 183–190`): `IsAdmissibleHull`,
  `IsAdmissibleHull.homeomorphAt`, `IsAdmissibleHull.apply_one`.
- Right translation action $\Theta$, saturation $\widetilde{Y}_X$, $\widetilde{\Theta}$, skew-flow
  $\pi$, and $\widetilde{\pi}$ (`lines 193–217`, , ):
  `rightTranslateAction`, `rightTranslateMulAction`, `rightTranslateSaturation`, `tildeTheta`,
  `skewFlow`, `tildePi`.
- Skew-product dynamical system (`Definition 2.2`, , `lines 219–226`):
  `IsSkewProduct`, `tildeTheta_eq_tildePi`, `IsTransitiveSkewProduct`.
- Autonomous dynamical systems as singleton skew-products (`Remark 2.3`, `lines 228–230`):
  `actionContinuousMap`, `isSkewProduct_singleton_actionContinuousMap`.
- Nonautonomous difference equations (`Example 2.4`, , `lines 234–277`):
  `diffEqSol`, `diffEqSol_trans`, `diffEqHull`, `diffEqShift`, `isSkewProduct_diffEqHull`,
  `shearFamily`, `isSkewProduct_shearFamily`.

## Formalization Notes

None (minor typographical notations on lines 148, 243, and 247 are adjusted silently in the
formal statements; continuity of `diffEqShift` uses Arens's coincidence theorem on `X ≃ₜ X`).
-/

@[expose] public section

namespace Papers.arxiv_2306_17655

open Set Topology

/-! ### 1. Evaluation and partial evaluation maps -/

section EvaluationMaps

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- Joint evaluation map `C(G × X, X) × G × X → X` sending `(ψ, g, x)` to `ψ (g, x)`. -/
def evalProd [LocallyCompactPair (G × X) X] : C(C(G × X, X) × G × X, X) where
  toFun p := p.1 p.2
  continuous_toFun := continuous_eval
/-- Definitional unfolding of `evalProd`. -/
theorem evalProd_def [LocallyCompactPair (G × X) X] :
    (evalProd (X := X) (G := G) : C(G × X, X) × G × X → X) = fun p ↦ p.1 p.2 := rfl
/-- Evaluating `evalProd` at `(ψ, g, x)` returns `ψ (g, x)`. -/
@[simp, grind =] theorem evalProd_apply [LocallyCompactPair (G × X) X]
    (ψ : C(G × X, X)) (g : G) (x : X) : evalProd (ψ, g, x) = ψ (g, x) := rfl

/-- Evaluation map `C(G, X) × G → X` sending `(φ, g)` to `φ g`. -/
def evalGroup [LocallyCompactPair G X] : C(C(G, X) × G, X) where
  toFun p := p.1 p.2
  continuous_toFun := continuous_eval
/-- Definitional unfolding of `evalGroup`. -/
theorem evalGroup_def [LocallyCompactPair G X] :
    (evalGroup (X := X) (G := G) : C(G, X) × G → X) = fun p ↦ p.1 p.2 := rfl
/-- Evaluating `evalGroup` at `(φ, g)` returns `φ g`. -/
@[simp, grind =] theorem evalGroup_apply [LocallyCompactPair G X] (φ : C(G, X)) (g : G) :
    evalGroup (φ, g) = φ g := rfl

/-- Evaluation map `C(X, X) × X → X` sending `(φ, x)` to `φ x`. -/
def evalSpace [LocallyCompactPair X X] : C(C(X, X) × X, X) where
  toFun p := p.1 p.2
  continuous_toFun := continuous_eval
/-- Definitional unfolding of `evalSpace`. -/
theorem evalSpace_def [LocallyCompactPair X X] :
    (evalSpace (X := X) : C(X, X) × X → X) = fun p ↦ p.1 p.2 := rfl
/-- Evaluating `evalSpace` at `(φ, x)` returns `φ x`. -/
@[simp, grind =] theorem evalSpace_apply [LocallyCompactPair X X] (φ : C(X, X)) (x : X) :
    evalSpace (φ, x) = φ x := rfl

/-- Partial evaluation map `C(G × X, X) × G → C(X, X)` sending `(ψ, g)` to `x ↦ ψ (g, x)`. -/
def partialEvalGroup [LocallyCompactPair (G × X) X] : C(C(G × X, X) × G, C(X, X)) where
  toFun p := p.1.curry p.2
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : (C(G × X, X) × G) × X ↦ q.1.1 (q.1.2, q.2)
    exact continuous_fst.fst.eval (continuous_fst.snd.prodMk continuous_snd)
/-- Definitional unfolding of `partialEvalGroup`. -/
theorem partialEvalGroup_def [LocallyCompactPair (G × X) X] :
    (partialEvalGroup (X := X) (G := G) : C(G × X, X) × G → C(X, X)) =
      fun p ↦ p.1.curry p.2 := rfl
/-- Evaluating `partialEvalGroup` at `(ψ, g)` gives `ψ.curry g`. -/
@[simp, grind =] theorem partialEvalGroup_apply [LocallyCompactPair (G × X) X]
    (ψ : C(G × X, X)) (g : G) : partialEvalGroup (ψ, g) = ψ.curry g := rfl

/-- Partial evaluation map `C(G × X, X) × X → C(G, X)` sending `(ψ, x)` to `g ↦ ψ (g, x)`. -/
def partialEvalSpace [LocallyCompactPair (G × X) X] : C(C(G × X, X) × X, C(G, X)) where
  toFun p := (p.1.comp ContinuousMap.prodSwap).curry p.2
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : (C(G × X, X) × X) × G ↦ q.1.1 (q.2, q.1.2)
    exact continuous_fst.fst.eval (continuous_snd.prodMk continuous_fst.snd)
/-- Definitional unfolding of `partialEvalSpace`. -/
theorem partialEvalSpace_def [LocallyCompactPair (G × X) X] :
    (partialEvalSpace (X := X) (G := G) : C(G × X, X) × X → C(G, X)) =
      fun p ↦ (p.1.comp ContinuousMap.prodSwap).curry p.2 := rfl
/-- Evaluating `partialEvalSpace` at `(ψ, x)` gives
`(ψ.comp ContinuousMap.prodSwap).curry x`. -/
@[simp, grind =] theorem partialEvalSpace_apply [LocallyCompactPair (G × X) X]
    (ψ : C(G × X, X)) (x : X) :
    partialEvalSpace (ψ, x) = (ψ.comp ContinuousMap.prodSwap).curry x := rfl

/-- Evaluation factorization through the group-variable partial evaluation. -/
theorem evalProd_eq_evalGroup_partialEvalSpace
    [LocallyCompactPair (G × X) X] [LocallyCompactPair G X]
    (ψ : C(G × X, X)) (g : G) (x : X) :
    evalProd (ψ, g, x) = evalGroup (partialEvalSpace (ψ, x), g) := by simp
/-- Evaluation factorization through the space-variable partial evaluation. -/
theorem evalProd_eq_evalSpace_partialEvalGroup
    [LocallyCompactPair (G × X) X] [LocallyCompactPair X X]
    (ψ : C(G × X, X)) (g : G) (x : X) :
    evalProd (ψ, g, x) = evalSpace (partialEvalGroup (ψ, g), x) := by simp
/-- Compatibility of the two partial evaluation factorizations. -/
theorem evalGroup_partialEvalSpace_eq_evalSpace_partialEvalGroup
    [LocallyCompactPair (G × X) X] [LocallyCompactPair G X] [LocallyCompactPair X X]
    (ψ : C(G × X, X)) (g : G) (x : X) :
    evalGroup (partialEvalSpace (ψ, x), g) = evalSpace (partialEvalGroup (ψ, g), x) := by simp

/-- Group-slice image `Y_G ⊆ C(X, X)` of `Y ⊆ C(G × X, X)`. -/
def hullGroupSlice (Y : Set C(G × X, X)) : Set C(X, X) :=
  {φ : C(X, X) | ∃ ψ ∈ Y, ∃ g : G, ψ.curry g = φ}
/-- Definitional unfolding of `hullGroupSlice`. -/
theorem hullGroupSlice_def (Y : Set C(G × X, X)) :
    hullGroupSlice Y = {φ : C(X, X) | ∃ ψ ∈ Y, ∃ g : G, ψ.curry g = φ} := rfl
/-- Membership characterization for `hullGroupSlice`. -/
@[simp, grind =] theorem mem_hullGroupSlice_iff (Y : Set C(G × X, X)) (φ : C(X, X)) :
    φ ∈ hullGroupSlice Y ↔ ∃ ψ ∈ Y, ∃ g : G, ψ.curry g = φ := Iff.rfl
/-- Characterization of `hullGroupSlice` via `partialEvalGroup`. -/
theorem hullGroupSlice_eq_image [LocallyCompactPair (G × X) X] (Y : Set C(G × X, X)) :
    hullGroupSlice Y = partialEvalGroup '' (Y ×ˢ univ) := by
  ext φ; simp [hullGroupSlice_def, Prod.exists]

/-- Space-slice image `Y_X ⊆ C(G, X)` of `Y ⊆ C(G × X, X)`. -/
def hullSpaceSlice (Y : Set C(G × X, X)) : Set C(G, X) :=
  {φ : C(G, X) | ∃ ψ ∈ Y, ∃ x : X, (ψ.comp ContinuousMap.prodSwap).curry x = φ}
/-- Definitional unfolding of `hullSpaceSlice`. -/
theorem hullSpaceSlice_def (Y : Set C(G × X, X)) :
    hullSpaceSlice Y =
      {φ : C(G, X) | ∃ ψ ∈ Y, ∃ x : X, (ψ.comp ContinuousMap.prodSwap).curry x = φ} := rfl
/-- Membership characterization for `hullSpaceSlice`. -/
@[simp, grind =] theorem mem_hullSpaceSlice_iff (Y : Set C(G × X, X)) (φ : C(G, X)) :
    φ ∈ hullSpaceSlice Y ↔ ∃ ψ ∈ Y, ∃ x : X, (ψ.comp ContinuousMap.prodSwap).curry x = φ :=
  Iff.rfl
/-- Characterization of `hullSpaceSlice` via `partialEvalSpace`. -/
theorem hullSpaceSlice_eq_image [LocallyCompactPair (G × X) X] (Y : Set C(G × X, X)) :
    hullSpaceSlice Y = partialEvalSpace '' (Y ×ˢ univ) := by
  ext φ; simp [hullSpaceSlice_def, Prod.exists]

end EvaluationMaps

/-! ### 2. Admissible hulls -/

section AdmissibleHull

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]

/-- A collection `Y ⊆ C(G × X, X)` is an *admissible hull* if every `g`-slice `x ↦ ψ (g, x)`
for `ψ ∈ Y` arises from a self-homeomorphism of `X`, and every `ψ ∈ Y` fixes `X` at `1 : G`. -/
def IsAdmissibleHull (Y : Set C(G × X, X)) : Prop :=
  (∀ ψ ∈ Y, ∀ g : G, ∃ h : X ≃ₜ X, h.toContinuousMap = ψ.curry g) ∧
    (∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x)
/-- Definitional characterization of `IsAdmissibleHull`. -/
theorem isAdmissibleHull_def (Y : Set C(G × X, X)) :
    IsAdmissibleHull Y ↔
      (∀ ψ ∈ Y, ∀ g : G, ∃ h : X ≃ₜ X, h.toContinuousMap = ψ.curry g) ∧
        (∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x) := Iff.rfl
/-- Characterization of `IsAdmissibleHull`. -/
@[simp, grind =] theorem isAdmissibleHull_iff (Y : Set C(G × X, X)) :
    IsAdmissibleHull Y ↔
      (∀ ψ ∈ Y, ∀ g : G, ∃ h : X ≃ₜ X, h.toContinuousMap = ψ.curry g) ∧
        (∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x) := Iff.rfl
/-- Equivalence between `IsAdmissibleHull` and the condition formulated with
`partialEvalGroup` when `(G × X, X)` is a locally compact pair. -/
theorem isAdmissibleHull_iff_partialEvalGroup [LocallyCompactPair (G × X) X]
    (Y : Set C(G × X, X)) :
    IsAdmissibleHull Y ↔
      (∀ ψ ∈ Y, ∀ g : G, ∃ h : X ≃ₜ X, h.toContinuousMap = partialEvalGroup (ψ, g)) ∧
        (∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x) := by simp
/-- Equivalence between `IsAdmissibleHull` and the group-slice condition. -/
theorem isAdmissibleHull_iff_hullGroupSlice (Y : Set C(G × X, X)) :
    IsAdmissibleHull Y ↔
      (∀ φ ∈ hullGroupSlice Y, ∃ h : X ≃ₜ X, h.toContinuousMap = φ) ∧
        (∀ ψ ∈ Y, ∀ x : X, ψ (1, x) = x) := by
  simp only [isAdmissibleHull_iff, mem_hullGroupSlice_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun φ ⟨ψ, hψ, g, hφ⟩ ↦ hφ ▸ h1 ψ hψ g, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun ψ hψ g ↦ h1 _ ⟨ψ, hψ, g, rfl⟩, h2⟩⟩

/-- The unique self-homeomorphism `X ≃ₜ X` realizing `x ↦ ψ (g, x)` in an admissible hull. -/
noncomputable def IsAdmissibleHull.homeomorphAt {Y : Set C(G × X, X)} (hY : IsAdmissibleHull Y)
    {ψ : C(G × X, X)} (hψ : ψ ∈ Y) (g : G) : X ≃ₜ X :=
  Classical.choose (hY.1 ψ hψ g)
/-- The underlying continuous map of `IsAdmissibleHull.homeomorphAt` equals `ψ.curry g`. -/
theorem IsAdmissibleHull.homeomorphAt_toContinuousMap {Y : Set C(G × X, X)}
    (hY : IsAdmissibleHull Y) {ψ : C(G × X, X)} (hψ : ψ ∈ Y) (g : G) :
    (hY.homeomorphAt hψ g).toContinuousMap = ψ.curry g :=
  Classical.choose_spec (hY.1 ψ hψ g)
/-- Evaluating `IsAdmissibleHull.homeomorphAt` at `x` yields `ψ (g, x)`. -/
@[simp] theorem IsAdmissibleHull.homeomorphAt_apply {Y : Set C(G × X, X)}
    (hY : IsAdmissibleHull Y) {ψ : C(G × X, X)} (hψ : ψ ∈ Y) (g : G) (x : X) :
    hY.homeomorphAt hψ g x = ψ (g, x) := by
  have hcm := congrArg (fun f : C(X, X) ↦ f x) (hY.homeomorphAt_toContinuousMap hψ g)
  simpa [Homeomorph.toContinuousMap_apply] using hcm
/-- Uniqueness of the self-homeomorphism realizing `ψ.curry g`. -/
theorem IsAdmissibleHull.homeomorphAt_unique {Y : Set C(G × X, X)} (hY : IsAdmissibleHull Y)
    {ψ : C(G × X, X)} (hψ : ψ ∈ Y) (g : G) {h : X ≃ₜ X} (hh : h.toContinuousMap = ψ.curry g) :
    h = hY.homeomorphAt hψ g :=
  Homeomorph.toContinuousMap_injective (hh.trans (hY.homeomorphAt_toContinuousMap hψ g).symm)
/-- Identity condition `ψ (1, x) = x` for elements of an admissible hull. -/
theorem IsAdmissibleHull.apply_one {Y : Set C(G × X, X)} (hY : IsAdmissibleHull Y)
    {ψ : C(G × X, X)} (hψ : ψ ∈ Y) (x : X) : ψ (1, x) = x :=
  hY.2 ψ hψ x
/-- At `1 : G`, `IsAdmissibleHull.homeomorphAt` is `Homeomorph.refl X`. -/
@[simp] theorem IsAdmissibleHull.homeomorphAt_one {Y : Set C(G × X, X)} (hY : IsAdmissibleHull Y)
    {ψ : C(G × X, X)} (hψ : ψ ∈ Y) : hY.homeomorphAt hψ 1 = Homeomorph.refl X := by
  ext x; simp [hY.apply_one hψ x]

end AdmissibleHull

/-! ### 3. Right translation action, saturation, and skew-flow -/

section RightTranslation

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- Right-translation lift `Θ : G × C(G, X) → C(G, X)` sending `(h, φ)` to `g ↦ φ (g * h)`. -/
def rightTranslateAction (p : G × C(G, X)) : C(G, X) :=
  p.2.comp ⟨fun g ↦ g * p.1, continuous_id.mul continuous_const⟩
/-- Definitional unfolding of `rightTranslateAction`. -/
theorem rightTranslateAction_def (p : G × C(G, X)) :
    rightTranslateAction p =
      p.2.comp ⟨fun g ↦ g * p.1, continuous_id.mul continuous_const⟩ := rfl
/-- Evaluating `rightTranslateAction (h, φ)` at `g` gives `φ (g * h)`. -/
@[simp, grind =] theorem rightTranslateAction_apply (h : G) (φ : C(G, X)) (g : G) :
    rightTranslateAction (h, φ) g = φ (g * h) := rfl
/-- Acting by `1 : G` via `rightTranslateAction` is the identity on `C(G, X)`. -/
@[simp] theorem rightTranslateAction_one (φ : C(G, X)) : rightTranslateAction (1, φ) = φ := by
  ext g; simp
/-- Left-action associativity for `rightTranslateAction`. -/
theorem rightTranslateAction_mul (h₁ h₂ : G) (φ : C(G, X)) :
    rightTranslateAction (h₁ * h₂, φ) =
      rightTranslateAction (h₁, rightTranslateAction (h₂, φ)) := by
  ext g; simp [mul_assoc]
/-- The left `MulAction` of `G` on `C(G, X)` induced by right translation on the domain. -/
@[instance_reducible] def rightTranslateMulAction : MulAction G C(G, X) where
  smul h φ := rightTranslateAction (h, φ)
  one_smul := rightTranslateAction_one
  mul_smul := rightTranslateAction_mul
/-- Joint continuity of `rightTranslateAction : G × C(G, X) → C(G, X)` when `G` is
locally compact. -/
theorem continuous_rightTranslateAction [LocallyCompactSpace G] :
    Continuous (rightTranslateAction (X := X) (G := G)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (G × C(G, X)) × G ↦ q.1.2 (q.2 * q.1.1)
  exact continuous_fst.snd.eval (continuous_snd.mul continuous_fst.fst)
/-- Continuity of `rightTranslateMulAction` when `G` is locally compact. -/
theorem continuousSMul_rightTranslateMulAction [LocallyCompactSpace G] :
    @ContinuousSMul G C(G, X) (rightTranslateMulAction (X := X) (G := G)).toSMul _ _ :=
  let _ := rightTranslateMulAction (X := X) (G := G)
  ⟨continuous_rightTranslateAction⟩

/-- The saturation `Y_X~ := Θ(G × Y_X) ⊆ C(G, X)` of `hullSpaceSlice Y`. -/
def rightTranslateSaturation (Y : Set C(G × X, X)) : Set C(G, X) :=
  rightTranslateAction '' (univ ×ˢ hullSpaceSlice Y)
/-- Definitional unfolding of `rightTranslateSaturation`. -/
theorem rightTranslateSaturation_def (Y : Set C(G × X, X)) :
    rightTranslateSaturation Y = rightTranslateAction '' (univ ×ˢ hullSpaceSlice Y) := rfl
/-- Membership characterization for `rightTranslateSaturation`. -/
@[simp, grind =] theorem mem_rightTranslateSaturation_iff (Y : Set C(G × X, X)) (φ : C(G, X)) :
    φ ∈ rightTranslateSaturation Y ↔
      ∃ h : G, ∃ φ₀ ∈ hullSpaceSlice Y, rightTranslateAction (h, φ₀) = φ := by
  simp [rightTranslateSaturation_def, Prod.exists]
/-- The space-slice `hullSpaceSlice Y` is contained in its right-translation saturation. -/
theorem hullSpaceSlice_subset_rightTranslateSaturation (Y : Set C(G × X, X)) :
    hullSpaceSlice Y ⊆ rightTranslateSaturation Y :=
  fun φ hφ ↦ ⟨(1, φ), ⟨trivial, hφ⟩, rightTranslateAction_one φ⟩
/-- Invariance of `rightTranslateSaturation Y` under `rightTranslateAction`. -/
theorem rightTranslateAction_mem_rightTranslateSaturation {Y : Set C(G × X, X)} {h : G}
    {φ : C(G, X)} (hφ : φ ∈ rightTranslateSaturation Y) :
    rightTranslateAction (h, φ) ∈ rightTranslateSaturation Y := by
  rcases (mem_rightTranslateSaturation_iff Y φ).mp hφ with ⟨h₀, φ₀, hφ₀, rfl⟩
  exact (mem_rightTranslateSaturation_iff Y _).mpr
    ⟨h * h₀, φ₀, hφ₀, rightTranslateAction_mul h h₀ φ₀⟩
/-- For each `h : G`, right translation maps `rightTranslateSaturation Y` into itself. -/
theorem mapsTo_rightTranslateAction_rightTranslateSaturation (Y : Set C(G × X, X)) (h : G) :
    MapsTo (fun φ ↦ rightTranslateAction (h, φ))
      (rightTranslateSaturation Y) (rightTranslateSaturation Y) :=
  fun _ hφ ↦ rightTranslateAction_mem_rightTranslateSaturation hφ
/-- The right-translation saturation equals its own image under `G`. -/
theorem image_rightTranslateAction_rightTranslateSaturation (Y : Set C(G × X, X)) :
    rightTranslateAction '' (univ ×ˢ rightTranslateSaturation Y) =
      rightTranslateSaturation Y := by
  ext φ
  refine ⟨?_, fun hφ ↦ ⟨(1, φ), ⟨trivial, hφ⟩, rightTranslateAction_one φ⟩⟩
  rintro ⟨⟨h, ψ⟩, ⟨_, hψ⟩, rfl⟩
  exact rightTranslateAction_mem_rightTranslateSaturation hψ

/-- Restricted right-translation action on `rightTranslateSaturation Y`. -/
def rightTranslateSaturationAction (Y : Set C(G × X, X)) (h : G)
    (φ : rightTranslateSaturation Y) : rightTranslateSaturation Y :=
  ⟨rightTranslateAction (h, φ.1), rightTranslateAction_mem_rightTranslateSaturation φ.2⟩
/-- Left `MulAction` of `G` on `rightTranslateSaturation Y`. -/
@[instance_reducible] def rightTranslateSaturationMulAction (Y : Set C(G × X, X)) :
    MulAction G (rightTranslateSaturation Y) where
  smul := rightTranslateSaturationAction Y
  one_smul φ := Subtype.ext (rightTranslateAction_one φ.1)
  mul_smul h₁ h₂ φ := Subtype.ext (rightTranslateAction_mul h₁ h₂ φ.1)
/-- Continuity of `rightTranslateSaturationAction Y` when `G` is locally compact. -/
theorem continuous_rightTranslateSaturationAction [LocallyCompactSpace G]
    (Y : Set C(G × X, X)) :
    Continuous (Function.uncurry (rightTranslateSaturationAction Y)) :=
  Continuous.subtype_mk
    (continuous_rightTranslateAction.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _

end RightTranslation

section SkewFlowAndComparison

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]

/-- The lifted evaluation map `Θ~ : X × Y × G × G → X` sending `(x, ψ, g, h)` to
`ψ (g * h, x)`. -/
def tildeTheta [Mul G] (Y : Set C(G × X, X)) (p : X × Y × G × G) : X :=
  p.2.1.1 (p.2.2.1 * p.2.2.2, p.1)
/-- Definitional unfolding of `tildeTheta`. -/
theorem tildeTheta_def [Mul G] (Y : Set C(G × X, X)) (p : X × Y × G × G) :
    tildeTheta Y p = p.2.1.1 (p.2.2.1 * p.2.2.2, p.1) := rfl
/-- Evaluating `tildeTheta` at `(x, ψ, g, h)` gives `ψ.1 (g * h, x)`. -/
@[simp, grind =] theorem tildeTheta_apply [Mul G] (Y : Set C(G × X, X))
    (x : X) (ψ : Y) (g h : G) : tildeTheta Y (x, ψ, g, h) = ψ.1 (g * h, x) := rfl
/-- Expression of `tildeTheta` via `rightTranslateAction` and
`partialEvalSpace`. -/
theorem tildeTheta_eq_rightTranslateAction [Group G] [ContinuousMul G]
    [LocallyCompactPair (G × X) X] (Y : Set C(G × X, X)) (x : X) (ψ : Y) (g h : G) :
    tildeTheta Y (x, ψ, g, h) = rightTranslateAction (h, partialEvalSpace (ψ.1, x)) g := by
  simp
/-- Continuity of `tildeTheta` when `G` has continuous multiplication and
`(G × X, X)` is a locally compact pair. -/
theorem continuous_tildeTheta [Mul G] [ContinuousMul G] [LocallyCompactPair (G × X) X]
    (Y : Set C(G × X, X)) : Continuous (tildeTheta Y) :=
  (continuous_subtype_val.comp continuous_snd.fst).eval
    ((continuous_snd.snd.fst.mul continuous_snd.snd.snd).prodMk continuous_fst)

/-- The skew-flow `π : X × Y × G → X × Y` defined by `π (x, ψ, h) = (ψ (h, x), σ h ψ)`. -/
def skewFlow (Y : Set C(G × X, X)) (σ : G → Y → Y) (p : X × Y × G) : X × Y :=
  (p.2.1.1 (p.2.2, p.1), σ p.2.2 p.2.1)
/-- Definitional unfolding of `skewFlow`. -/
theorem skewFlow_def (Y : Set C(G × X, X)) (σ : G → Y → Y) (p : X × Y × G) :
    skewFlow Y σ p = (p.2.1.1 (p.2.2, p.1), σ p.2.2 p.2.1) := rfl
/-- Evaluating `skewFlow` at `(x, ψ, h)` gives `(ψ.1 (h, x), σ h ψ)`. -/
@[simp, grind =] theorem skewFlow_apply (Y : Set C(G × X, X)) (σ : G → Y → Y)
    (x : X) (ψ : Y) (h : G) : skewFlow Y σ (x, ψ, h) = (ψ.1 (h, x), σ h ψ) := rfl
/-- Formula expressing `skewFlow` in terms of `evalProd` and `σ`. -/
theorem skewFlow_eq_evalProd [LocallyCompactPair (G × X) X] (Y : Set C(G × X, X))
    (σ : G → Y → Y) (x : X) (ψ : Y) (h : G) :
    skewFlow Y σ (x, ψ, h) = (evalProd (ψ.1, h, x), σ h ψ) := by simp
/-- Continuity of `skewFlow` when `σ` is jointly continuous and `(G × X, X)` is a
locally compact pair. -/
theorem continuous_skewFlow [LocallyCompactPair (G × X) X] (Y : Set C(G × X, X))
    {σ : G → Y → Y} (hσ : Continuous (Function.uncurry σ)) : Continuous (skewFlow Y σ) :=
  ((continuous_subtype_val.comp continuous_snd.fst).eval
      (continuous_snd.snd.prodMk continuous_fst)).prodMk
    (hσ.comp (continuous_snd.snd.prodMk continuous_snd.fst))

/-- The iterated skew-flow evaluation map `π~ : X × Y × G × G → X` sending `(x, ψ, g, h)` to
`(σ h ψ).1 (g, ψ.1 (h, x))`. -/
def tildePi (Y : Set C(G × X, X)) (σ : G → Y → Y) (p : X × Y × G × G) : X :=
  (σ p.2.2.2 p.2.1).1 (p.2.2.1, p.2.1.1 (p.2.2.2, p.1))
/-- Definitional unfolding of `tildePi`. -/
theorem tildePi_def (Y : Set C(G × X, X)) (σ : G → Y → Y) (p : X × Y × G × G) :
    tildePi Y σ p = (σ p.2.2.2 p.2.1).1 (p.2.2.1, p.2.1.1 (p.2.2.2, p.1)) := rfl
/-- Evaluating `tildePi` at `(x, ψ, g, h)` gives `(σ h ψ).1 (g, ψ.1 (h, x))`. -/
@[simp, grind =] theorem tildePi_apply (Y : Set C(G × X, X)) (σ : G → Y → Y)
    (x : X) (ψ : Y) (g h : G) :
    tildePi Y σ (x, ψ, g, h) = (σ h ψ).1 (g, ψ.1 (h, x)) := rfl
/-- Expressing `tildePi` via `skewFlow`. -/
theorem tildePi_eq_skewFlow (Y : Set C(G × X, X)) (σ : G → Y → Y)
    (x : X) (ψ : Y) (g h : G) :
    tildePi Y σ (x, ψ, g, h) =
      (skewFlow Y σ (x, ψ, h)).2.1 (g, (skewFlow Y σ (x, ψ, h)).1) := rfl
/-- Continuity of `tildePi` when `σ` is jointly continuous and `(G × X, X)` is a
locally compact pair. -/
theorem continuous_tildePi [LocallyCompactPair (G × X) X] (Y : Set C(G × X, X))
    {σ : G → Y → Y} (hσ : Continuous (Function.uncurry σ)) : Continuous (tildePi Y σ) := by
  have h1 : Continuous fun p : X × Y × G × G ↦ (σ p.2.2.2 p.2.1).1 :=
    continuous_subtype_val.comp (hσ.comp (continuous_snd.snd.snd.prodMk continuous_snd.fst))
  have h2 : Continuous fun p : X × Y × G × G ↦ (p.2.2.1, p.2.1.1 (p.2.2.2, p.1)) :=
    continuous_snd.snd.fst.prodMk
      ((continuous_subtype_val.comp continuous_snd.fst).eval
        (continuous_snd.snd.snd.prodMk continuous_fst))
  exact h1.eval h2

end SkewFlowAndComparison

/-! ### 4. Skew-product dynamical systems -/

section SkewProduct

/-- A *skew-product dynamical system* `(X, G, Y, σ)` consists of an admissible hull
`Y ⊆ C(G × X, X)` and a continuous left group action `σ : G → Y → Y` satisfying the
cocycle compatibility `(σ h ψ).1 (g, ψ.1 (h, x)) = ψ.1 (g * h, x)`. -/
def IsSkewProduct (X G : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (Y : Set C(G × X, X)) (σ : G → Y → Y) : Prop :=
  IsAdmissibleHull Y ∧ (∀ ψ : Y, σ 1 ψ = ψ) ∧
    (∀ g h : G, ∀ ψ : Y, σ (g * h) ψ = σ g (σ h ψ)) ∧
    Continuous (Function.uncurry σ) ∧
    (∀ ψ : Y, ∀ g h : G, ∀ x : X, (σ h ψ).1 (g, ψ.1 (h, x)) = ψ.1 (g * h, x))
/-- Definitional characterization of `IsSkewProduct`. -/
theorem isSkewProduct_def (X G : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (Y : Set C(G × X, X)) (σ : G → Y → Y) :
    IsSkewProduct X G Y σ ↔ IsAdmissibleHull Y ∧ (∀ ψ : Y, σ 1 ψ = ψ) ∧
      (∀ g h : G, ∀ ψ : Y, σ (g * h) ψ = σ g (σ h ψ)) ∧
      Continuous (Function.uncurry σ) ∧
      (∀ ψ : Y, ∀ g h : G, ∀ x : X, (σ h ψ).1 (g, ψ.1 (h, x)) = ψ.1 (g * h, x)) := Iff.rfl
/-- Characterization of `IsSkewProduct`. -/
@[simp, grind =] theorem isSkewProduct_iff (X G : Type*) [TopologicalSpace X] [Group G]
    [TopologicalSpace G] (Y : Set C(G × X, X)) (σ : G → Y → Y) :
    IsSkewProduct X G Y σ ↔ IsAdmissibleHull Y ∧ (∀ ψ : Y, σ 1 ψ = ψ) ∧
      (∀ g h : G, ∀ ψ : Y, σ (g * h) ψ = σ g (σ h ψ)) ∧
      Continuous (Function.uncurry σ) ∧
      (∀ ψ : Y, ∀ g h : G, ∀ x : X, (σ h ψ).1 (g, ψ.1 (h, x)) = ψ.1 (g * h, x)) := Iff.rfl
/-- In a skew-product dynamical system, `tildeTheta` and `tildePi` coincide. -/
theorem tildeTheta_eq_tildePi {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    {Y : Set C(G × X, X)} {σ : G → Y → Y} (hsp : IsSkewProduct X G Y σ) :
    tildeTheta Y = tildePi Y σ := by
  funext ⟨x, ψ, g, h⟩; exact (hsp.2.2.2.2 ψ g h x).symm
/-- Cocycle composition of slice homeomorphisms in a skew-product dynamical system. -/
theorem IsSkewProduct.homeomorphAt_mul {X G : Type*} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] {Y : Set C(G × X, X)} {σ : G → Y → Y}
    (hsp : IsSkewProduct X G Y σ) (ψ : Y) (g h : G) :
    (hsp.1.homeomorphAt ψ.2 h).trans (hsp.1.homeomorphAt (σ h ψ).2 g) =
      hsp.1.homeomorphAt ψ.2 (g * h) := by
  ext x; simp [hsp.2.2.2.2 ψ g h x]
/-- The left `MulAction` of `G` on `Y` induced by a skew-product dynamical system. -/
@[instance_reducible] def IsSkewProduct.toMulAction {X G : Type*} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] {Y : Set C(G × X, X)} {σ : G → Y → Y}
    (hsp : IsSkewProduct X G Y σ) : MulAction G Y where
  smul := σ
  one_smul := hsp.2.1
  mul_smul := hsp.2.2.1
/-- Continuity of `IsSkewProduct.toMulAction`. -/
theorem IsSkewProduct.continuousSMul {X G : Type*} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] {Y : Set C(G × X, X)} {σ : G → Y → Y}
    (hsp : IsSkewProduct X G Y σ) :
    @ContinuousSMul G Y hsp.toMulAction.toSMul _ _ :=
  let _ := hsp.toMulAction
  ⟨hsp.2.2.2.1⟩

/-- A skew-product action `σ : G → Y → Y` is *transitive* if for any `ψ₁, ψ₂ ∈ Y` there exists
`g : G` with `σ g ψ₁ = ψ₂`. -/
def IsTransitiveSkewProduct {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (Y : Set C(G × X, X)) (σ : G → Y → Y) : Prop :=
  ∀ ψ₁ ψ₂ : Y, ∃ g : G, σ g ψ₁ = ψ₂
/-- Definitional characterization of `IsTransitiveSkewProduct`. -/
theorem isTransitiveSkewProduct_def {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (Y : Set C(G × X, X)) (σ : G → Y → Y) :
    IsTransitiveSkewProduct Y σ ↔ ∀ ψ₁ ψ₂ : Y, ∃ g : G, σ g ψ₁ = ψ₂ := Iff.rfl
/-- Characterization of `IsTransitiveSkewProduct`. -/
@[simp, grind =] theorem isTransitiveSkewProduct_iff {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] (Y : Set C(G × X, X)) (σ : G → Y → Y) :
    IsTransitiveSkewProduct Y σ ↔ ∀ ψ₁ ψ₂ : Y, ∃ g : G, σ g ψ₁ = ψ₂ := Iff.rfl

end SkewProduct

/-! ### 5. Autonomous actions and nonautonomous difference equations -/

section AutonomousSkewProduct

variable (G X : Type*) [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [MulAction G X] [ContinuousSMul G X]

/-- The bundled continuous map `G × X → X` determined by a continuous left action `G` on `X`. -/
def actionContinuousMap : C(G × X, X) where
  toFun p := p.1 • p.2
  continuous_toFun := continuous_smul

/-- Definitional unfolding of `actionContinuousMap`. -/
theorem actionContinuousMap_def :
    (actionContinuousMap G X : G × X → X) = fun p ↦ p.1 • p.2 := rfl

/-- Evaluating `actionContinuousMap G X` at `(g, x)` yields `g • x`. -/
@[simp, grind =] theorem actionContinuousMap_apply (g : G) (x : X) :
    actionContinuousMap G X (g, x) = g • x := rfl

/-- The singleton `{actionContinuousMap G X}` is an admissible hull. -/
theorem isAdmissibleHull_singleton_actionContinuousMap :
    IsAdmissibleHull ({actionContinuousMap G X} : Set C(G × X, X)) := by
  refine ⟨fun ψ hψ g ↦ ?_, fun ψ hψ x ↦ ?_⟩
  · rw [mem_singleton_iff.mp hψ]
    exact ⟨Homeomorph.smul g, ContinuousMap.ext fun x ↦ by simp⟩
  · rw [mem_singleton_iff.mp hψ]; simp

/-- A continuous left action of `G` on `X` yields a singleton skew-product dynamical system
with the trivial action on `{actionContinuousMap G X}`. -/
theorem isSkewProduct_singleton_actionContinuousMap :
    IsSkewProduct X G ({actionContinuousMap G X} : Set C(G × X, X)) (fun _ ψ ↦ ψ) := by
  refine ⟨isAdmissibleHull_singleton_actionContinuousMap G X, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    continuous_snd, fun ψ g h x ↦ ?_⟩
  rw [mem_singleton_iff.mp ψ.2]; simp [mul_smul]

/-- The singleton skew-product of a continuous action is transitive. -/
theorem isTransitiveSkewProduct_singleton_actionContinuousMap :
    IsTransitiveSkewProduct ({actionContinuousMap G X} : Set C(G × X, X)) (fun _ ψ ↦ ψ) :=
  fun ψ₁ ψ₂ ↦ ⟨1, Subtype.ext ((mem_singleton_iff.mp ψ₁.2).trans (mem_singleton_iff.mp ψ₂.2).symm)⟩

end AutonomousSkewProduct

section DifferenceEquation

section ForwardBackward

variable {X : Type*} [TopologicalSpace X]

/-- Forward `k`-step homeomorphism product `F (m + k - 1) ∘ ⋯ ∘ F m`. -/
def diffEqFwd (F : ℤ → (X ≃ₜ X)) (m : ℤ) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | k + 1 => (diffEqFwd F m k).trans (F (m + (k : ℤ)))

/-- Backward `k`-step homeomorphism product `F (m - k)⁻¹ ∘ ⋯ ∘ F (m - 1)⁻¹`. -/
def diffEqBwd (F : ℤ → (X ≃ₜ X)) (m : ℤ) : ℕ → (X ≃ₜ X)
  | 0 => Homeomorph.refl X
  | k + 1 => (diffEqBwd F m k).trans (F (m - (k : ℤ) - 1)).symm

/-- Bidirectional evolution homeomorphism `X ≃ₜ X` from time `0` to time `n : ℤ`. -/
def diffEqHomeo0 (F : ℤ → (X ≃ₜ X)) : ℤ → (X ≃ₜ X)
  | Int.ofNat k => diffEqFwd F 0 k
  | Int.negSucc k => diffEqBwd F 0 (k + 1)

private theorem diffEqHomeo0_succ (F : ℤ → (X ≃ₜ X)) (n : ℤ) :
    diffEqHomeo0 F (n + 1) = (diffEqHomeo0 F n).trans (F n) := by
  cases n with
  | ofNat k =>
    change diffEqFwd F 0 (k + 1) = (diffEqFwd F 0 k).trans (F (Int.ofNat k))
    simp [diffEqFwd]
  | negSucc k =>
    cases k with
    | zero =>
      change diffEqFwd F 0 0 = (diffEqBwd F 0 1).trans (F (-1))
      ext x; simp [diffEqFwd, diffEqBwd]
    | succ k =>
      have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      have hidx : (0 : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = Int.negSucc (k + 1) := by omega
      rw [hsucc]
      change diffEqBwd F 0 (k + 1) =
        (diffEqBwd F 0 (k + 2)).trans (F (Int.negSucc (k + 1)))
      nth_rw 2 [diffEqBwd]
      rw [hidx]
      ext x; simp

/-- The bidirectional solution homeomorphism `X ≃ₜ X` from time `m` to time `n` for the
difference equation `x (k + 1) = F k (x k)`. -/
def diffEqHomeo (F : ℤ → (X ≃ₜ X)) (n m : ℤ) : X ≃ₜ X :=
  (diffEqHomeo0 F m).symm.trans (diffEqHomeo0 F n)
/-- Definitional unfolding of `diffEqHomeo`. -/
theorem diffEqHomeo_def (F : ℤ → (X ≃ₜ X)) (n m : ℤ) :
    diffEqHomeo F n m = (diffEqHomeo0 F m).symm.trans (diffEqHomeo0 F n) := rfl
/-- At equal times, `diffEqHomeo F m m` is `Homeomorph.refl X`. -/
@[simp] theorem diffEqHomeo_self (F : ℤ → (X ≃ₜ X)) (m : ℤ) :
    diffEqHomeo F m m = Homeomorph.refl X := by ext x; simp [diffEqHomeo_def]
/-- One-step recurrence for `diffEqHomeo`. -/
theorem diffEqHomeo_succ (F : ℤ → (X ≃ₜ X)) (n m : ℤ) :
    diffEqHomeo F (n + 1) m = (diffEqHomeo F n m).trans (F n) := by
  ext x; simp [diffEqHomeo_def, diffEqHomeo0_succ]
/-- Two-parameter cocycle law for `diffEqHomeo`. -/
theorem diffEqHomeo_trans (F : ℤ → (X ≃ₜ X)) (n k m : ℤ) :
    (diffEqHomeo F k m).trans (diffEqHomeo F n k) = diffEqHomeo F n m := by
  ext x; simp [diffEqHomeo_def]
/-- The inverse of `diffEqHomeo F n m` is `diffEqHomeo F m n`. -/
@[simp] theorem diffEqHomeo_symm (F : ℤ → (X ≃ₜ X)) (n m : ℤ) :
    (diffEqHomeo F n m).symm = diffEqHomeo F m n := by ext x; simp [diffEqHomeo_def]
/-- Forward `k`-step evaluation `diffEqHomeo F (m + k) m` equals the finite product
`diffEqFwd F m k`. -/
theorem diffEqHomeo_add_nat (F : ℤ → (X ≃ₜ X)) (m : ℤ) (k : ℕ) :
    diffEqHomeo F (m + (k : ℤ)) m = diffEqFwd F m k := by
  induction k with
  | zero => simp [diffEqFwd]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, diffEqHomeo_succ, ih, diffEqFwd]
/-- Backward `k`-step evaluation `diffEqHomeo F (m - k) m` equals the finite product
`diffEqBwd F m k`. -/
theorem diffEqHomeo_sub_nat (F : ℤ → (X ≃ₜ X)) (m : ℤ) (k : ℕ) :
    diffEqHomeo F (m - (k : ℤ)) m = diffEqBwd F m k := by
  induction k with
  | zero => simp [diffEqBwd]
  | succ k ih =>
    have hstep := diffEqHomeo_succ F (m - ((k + 1 : ℕ) : ℤ)) m
    have hidx : m - ((k + 1 : ℕ) : ℤ) + 1 = m - (k : ℤ) := by omega
    rw [hidx, ih] at hstep
    ext x
    have hx := congrArg (fun h : X ≃ₜ X ↦ (F (m - (k : ℤ) - 1)).symm (h x)) hstep.symm
    simpa [diffEqBwd, sub_add_eq_sub_sub] using hx

/-- The unique bidirectional solution map `diffEqSol F n m ξ` of `x (k + 1) = F k (x k)` with
initial condition `x m = ξ`. -/
def diffEqSol (F : ℤ → (X ≃ₜ X)) (n m : ℤ) (ξ : X) : X := diffEqHomeo F n m ξ
/-- Definitional unfolding of `diffEqSol`. -/
theorem diffEqSol_def (F : ℤ → (X ≃ₜ X)) (n m : ℤ) (ξ : X) :
    diffEqSol F n m ξ = diffEqHomeo F n m ξ := rfl
/-- Initial condition `diffEqSol F m m ξ = ξ`. -/
@[simp] theorem diffEqSol_self (F : ℤ → (X ≃ₜ X)) (m : ℤ) (ξ : X) :
    diffEqSol F m m ξ = ξ := by simp [diffEqSol_def]
/-- Recurrence `diffEqSol F (n + 1) m ξ = F n (diffEqSol F n m ξ)` for all `n, m : ℤ`. -/
@[simp] theorem diffEqSol_succ (F : ℤ → (X ≃ₜ X)) (n m : ℤ) (ξ : X) :
    diffEqSol F (n + 1) m ξ = F n (diffEqSol F n m ξ) := by
  simp [diffEqSol_def, diffEqHomeo_succ]
/-- Cocycle / uniqueness transition identity for `diffEqSol`. -/
theorem diffEqSol_trans (F : ℤ → (X ≃ₜ X)) (n k m : ℤ) (ξ : X) :
    diffEqSol F n k (diffEqSol F k m ξ) = diffEqSol F n m ξ := by
  simp [diffEqSol_def, ← Homeomorph.trans_apply, diffEqHomeo_trans]
/-- Uniqueness of solutions to `y (n + 1) = F n (y n)` with `y m = ξ`. -/
theorem diffEqSol_unique (F : ℤ → (X ≃ₜ X)) (m : ℤ) (ξ : X) (y : ℤ → X)
    (hm : y m = ξ) (hstep : ∀ n : ℤ, y (n + 1) = F n (y n)) (n : ℤ) :
    y n = diffEqSol F n m ξ := by
  let z : ℤ → X := fun k ↦ (diffEqHomeo0 F k).symm (y k)
  have hz_step : ∀ k : ℤ, z (k + 1) = z k := fun k ↦ by
    simp [z, diffEqHomeo0_succ, hstep k]
  have hz_const : ∀ k : ℤ, z k = z 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ a ih => rw [hz_step, ih]
    | pred a ih =>
      have h := hz_step (-(a : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have hzm : z n = z m := (hz_const n).trans (hz_const m).symm
  have hres := congrArg (diffEqHomeo0 F n) hzm
  simpa [z, diffEqSol_def, diffEqHomeo_def, hm] using hres

/-- Continuous map `ψ_m : Multiplicative ℤ × X → X` defined by
`ψ_m (n, ξ) = diffEqSol F (n.toAdd + m) m ξ`. -/
def diffEqMap (F : ℤ → (X ≃ₜ X)) (m : ℤ) : C(Multiplicative ℤ × X, X) where
  toFun p := diffEqSol F (p.1.toAdd + m) m p.2
  continuous_toFun := by
    rw [continuous_prod_of_discrete_left]
    intro n
    exact (diffEqHomeo F (n.toAdd + m) m).continuous
/-- Definitional unfolding of `diffEqMap`. -/
theorem diffEqMap_def (F : ℤ → (X ≃ₜ X)) (m : ℤ) :
    (diffEqMap F m : Multiplicative ℤ × X → X) =
      fun p ↦ diffEqSol F (p.1.toAdd + m) m p.2 := rfl
/-- Evaluating `diffEqMap F m` at `(n, ξ)` gives `diffEqSol F (n.toAdd + m) m ξ`. -/
@[simp, grind =] theorem diffEqMap_apply (F : ℤ → (X ≃ₜ X)) (m : ℤ)
    (n : Multiplicative ℤ) (ξ : X) :
    diffEqMap F m (n, ξ) = diffEqSol F (n.toAdd + m) m ξ := rfl

/-- The hull `Y = {ψ_m | m ∈ ℤ} ⊆ C(Multiplicative ℤ × X, X)` associated with `F`. -/
def diffEqHull (F : ℤ → (X ≃ₜ X)) : Set C(Multiplicative ℤ × X, X) := range (diffEqMap F)
/-- Definitional unfolding of `diffEqHull`. -/
theorem diffEqHull_def (F : ℤ → (X ≃ₜ X)) : diffEqHull F = range (diffEqMap F) := rfl

/-- Membership characterization for `diffEqHull`. -/
@[simp, grind =] theorem mem_diffEqHull_iff (F : ℤ → (X ≃ₜ X))
    (ψ : C(Multiplicative ℤ × X, X)) :
    ψ ∈ diffEqHull F ↔ ∃ m : ℤ, diffEqMap F m = ψ := Iff.rfl

/-- Every `diffEqMap F m` lies in `diffEqHull F`. -/
theorem mem_diffEqHull (F : ℤ → (X ≃ₜ X)) (m : ℤ) : diffEqMap F m ∈ diffEqHull F := ⟨m, rfl⟩

/-- `diffEqHull F` is an admissible hull. -/
theorem isAdmissibleHull_diffEqHull (F : ℤ → (X ≃ₜ X)) :
    IsAdmissibleHull (diffEqHull F) := by
  refine ⟨?_, ?_⟩
  · rintro ψ ⟨m, rfl⟩ n
    exact ⟨diffEqHomeo F (n.toAdd + m) m, ContinuousMap.ext fun ξ ↦ by simp [diffEqSol_def]⟩
  · rintro ψ ⟨m, rfl⟩ ξ; simp

/-- Translation invariance of equality among maps `diffEqMap F m`. -/
theorem diffEqMap_add_eq_of_eq {F : ℤ → (X ≃ₜ X)} {m₁ m₂ : ℤ}
    (h : diffEqMap F m₁ = diffEqMap F m₂) (n : ℤ) :
    diffEqMap F (n + m₁) = diffEqMap F (n + m₂) := by
  ext ⟨q, η⟩
  let ξ : X := diffEqSol F m₁ (n + m₁) η
  have h1 : diffEqSol F (n + m₁) m₁ ξ = η := by simp [ξ, diffEqSol_trans]
  have h2 : diffEqSol F (n + m₂) m₂ ξ = η := by
    have hq := congrArg (fun φ : C(Multiplicative ℤ × X, X) ↦ φ (Multiplicative.ofAdd n, ξ)) h
    simpa [diffEqMap_apply] using hq.symm.trans h1
  have h3 := congrArg (fun φ : C(Multiplicative ℤ × X, X) ↦
    φ (Multiplicative.ofAdd (q.toAdd + n), ξ)) h
  simp only [diffEqMap_apply, toAdd_ofAdd] at h3
  have hL : diffEqSol F (q.toAdd + (n + m₁)) (n + m₁) η =
      diffEqSol F (q.toAdd + n + m₁) m₁ ξ := by
    rw [← add_assoc, ← diffEqSol_trans (F := F) (q.toAdd + n + m₁) (n + m₁) m₁ ξ, h1]
  have hR : diffEqSol F (q.toAdd + (n + m₂)) (n + m₂) η =
      diffEqSol F (q.toAdd + n + m₂) m₂ ξ := by
    rw [← add_assoc, ← diffEqSol_trans (F := F) (q.toAdd + n + m₂) (n + m₂) m₂ ξ, h2]
  simpa [diffEqMap_apply] using hL.trans (h3.trans hR.symm)

/-- Left translation action `σ : Multiplicative ℤ → diffEqHull F → diffEqHull F` on
temporal initial conditions, sending `(n, ψ_m)` to `ψ_{n + m}`. -/
noncomputable def diffEqShift (F : ℤ → (X ≃ₜ X)) (n : Multiplicative ℤ)
    (ψ : diffEqHull F) : diffEqHull F :=
  ⟨diffEqMap F (n.toAdd + Classical.choose ψ.2), mem_diffEqHull F _⟩

/-- Evaluating `diffEqShift F n` on `diffEqMap F m` yields `diffEqMap F (n.toAdd + m)`. -/
@[simp] theorem diffEqShift_apply_diffEqMap (F : ℤ → (X ≃ₜ X)) (n : Multiplicative ℤ)
    (m : ℤ) :
    diffEqShift F n ⟨diffEqMap F m, mem_diffEqHull F m⟩ =
      ⟨diffEqMap F (n.toAdd + m), mem_diffEqHull F (n.toAdd + m)⟩ := by
  ext1
  exact diffEqMap_add_eq_of_eq (Classical.choose_spec (mem_diffEqHull F m)) n.toAdd

/-- The action `diffEqShift F` is transitive on `diffEqHull F`. -/
theorem isTransitiveSkewProduct_diffEqHull (F : ℤ → (X ≃ₜ X)) :
    IsTransitiveSkewProduct (diffEqHull F) (diffEqShift F) := by
  rintro ⟨_, ⟨m₁, rfl⟩⟩ ⟨_, ⟨m₂, rfl⟩⟩
  exact ⟨Multiplicative.ofAdd (m₂ - m₁), by simp⟩

private theorem isSkewProduct_diffEqHull_aux (F : ℤ → (X ≃ₜ X))
    (hcont : Continuous (Function.uncurry (diffEqShift F))) :
    IsSkewProduct X (Multiplicative ℤ) (diffEqHull F) (diffEqShift F) := by
  refine ⟨isAdmissibleHull_diffEqHull F, ?_, ?_, hcont, ?_⟩
  · rintro ⟨_, ⟨m, rfl⟩⟩; simp
  · intro g h ⟨_, ⟨m, rfl⟩⟩; simp [add_assoc]
  · rintro ⟨_, ⟨m, rfl⟩⟩ g h x; simp [add_assoc, diffEqSol_trans]

/-- Continuity of `diffEqShift F n` in the compact-open topology whenever `(X, X)` is
a locally compact pair and homeomorphism inversion is continuous in the forward compact-open
topology. -/
theorem continuous_diffEqShift_of_continuous_symm [LocallyCompactPair X X]
    (hsymm : Continuous[Homeomorph.forwardCompactOpen, Homeomorph.forwardCompactOpen]
      (Homeomorph.symm : (X ≃ₜ X) → (X ≃ₜ X)))
    (F : ℤ → (X ≃ₜ X)) (n : Multiplicative ℤ) :
    Continuous (diffEqShift F n) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun ψ : diffEqHull F ↦ (diffEqShift F n ψ).1)
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  let K₁ : Set (Multiplicative ℤ) := Prod.fst '' K
  have hK₁_fin : K₁.Finite := (hK.image continuous_fst).finite_of_discrete
  let Kp : Multiplicative ℤ → Set X := fun p ↦ Prod.snd '' (K ∩ (Prod.fst ⁻¹' {p}))
  have hKp_comp : ∀ p : Multiplicative ℤ, IsCompact (Kp p) := fun p ↦
    (hK.inter_right ((isClosed_discrete {p}).preimage continuous_fst)).image continuous_snd
  have heq : {ψ : diffEqHull F | MapsTo (⇑(diffEqShift F n ψ).1) K U} =
      ⋂ p ∈ K₁, {ψ : diffEqHull F |
        MapsTo (⇑((diffEqShift F n ψ).1.curry p)) (Kp p) U} := by
    ext ψ
    simp only [mem_ofPred_eq, mem_iInter, MapsTo, Kp, mem_image, mem_inter_iff, mem_preimage,
      mem_singleton_iff, K₁, ContinuousMap.curry_apply]
    constructor
    · rintro h p - x ⟨q, ⟨hqK, rfl⟩, rfl⟩
      exact h hqK
    · rintro h ⟨p, x⟩ hpx
      exact h p ⟨(p, x), hpx, rfl⟩ ⟨(p, x), ⟨hpx, rfl⟩, rfl⟩
  rw [heq]
  refine hK₁_fin.isOpen_biInter fun p _ ↦ ?_
  have hslice_cont : ∀ k : Multiplicative ℤ,
      Continuous (fun ψ : diffEqHull F ↦ ψ.1.curry k) := fun k ↦
    (ContinuousMap.continuous_precomp
      (ContinuousMap.prodMk (ContinuousMap.const X k) (ContinuousMap.id X))).comp
      continuous_subtype_val
  let hfn : diffEqHull F → (X ≃ₜ X) :=
    fun ψ ↦ (isAdmissibleHull_diffEqHull F).homeomorphAt ψ.2 n
  have hhfn_cont : Continuous[_, Homeomorph.forwardCompactOpen] hfn := by
    let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
    rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
    have hfun : Homeomorph.toContinuousMap ∘ hfn = fun ψ : diffEqHull F ↦ ψ.1.curry n := by
      funext ψ; exact (isAdmissibleHull_diffEqHull F).homeomorphAt_toContinuousMap ψ.2 n
    rw [hfun]
    exact hslice_cont n
  have hinv_cont : Continuous (fun ψ : diffEqHull F ↦ (hfn ψ).symm.toContinuousMap) := by
    let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
    exact Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous.comp
      (hsymm.comp hhfn_cont)
  have hcomp_cont : Continuous (fun ψ : diffEqHull F ↦
      (ψ.1.curry (p * n)).comp (hfn ψ).symm.toContinuousMap) :=
    (hslice_cont (p * n)).compCM hinv_cont
  have hcurry_eq : (fun ψ : diffEqHull F ↦ (diffEqShift F n ψ).1.curry p) =
      fun ψ : diffEqHull F ↦ (ψ.1.curry (p * n)).comp (hfn ψ).symm.toContinuousMap := by
    funext ⟨_, ⟨m, rfl⟩⟩
    ext x
    simp only [diffEqShift_apply_diffEqMap, ContinuousMap.curry_apply, diffEqMap_apply,
      ContinuousMap.comp_apply, Homeomorph.toContinuousMap_apply, toAdd_mul]
    have hcancel : hfn ⟨diffEqMap F m, mem_diffEqHull F m⟩
        ((hfn ⟨diffEqMap F m, mem_diffEqHull F m⟩).symm x) = x :=
      (hfn ⟨diffEqMap F m, mem_diffEqHull F m⟩).apply_symm_apply x
    have hinv_sol : diffEqSol F (n.toAdd + m) m
        ((hfn ⟨diffEqMap F m, mem_diffEqHull F m⟩).symm x) = x := by
      rw [← diffEqMap_apply F m n,
        ← (isAdmissibleHull_diffEqHull F).homeomorphAt_apply (mem_diffEqHull F m) n]
      exact hcancel
    rw [← add_assoc, ← diffEqSol_trans (F := F) (p.toAdd + n.toAdd + m) (n.toAdd + m) m,
      hinv_sol]
  have hpre : {ψ : diffEqHull F | MapsTo (⇑((diffEqShift F n ψ).1.curry p)) (Kp p) U} =
      (fun ψ : diffEqHull F ↦ (diffEqShift F n ψ).1.curry p) ⁻¹'
        {f : C(X, X) | MapsTo f (Kp p) U} := rfl
  rw [hpre, hcurry_eq]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo (hKp_comp p) hU).preimage hcomp_cont

/-- When `(X, X)` is a locally compact pair and homeomorphism inversion is continuous in
`Homeomorph.forwardCompactOpen`, `(X, Multiplicative ℤ, diffEqHull F, diffEqShift F)` is a
skew-product dynamical system for every `F : ℤ → (X ≃ₜ X)`. -/
theorem isSkewProduct_diffEqHull_of_continuous_symm [LocallyCompactPair X X]
    (hsymm : Continuous[Homeomorph.forwardCompactOpen, Homeomorph.forwardCompactOpen]
      (Homeomorph.symm : (X ≃ₜ X) → (X ≃ₜ X)))
    (F : ℤ → (X ≃ₜ X)) :
    IsSkewProduct X (Multiplicative ℤ) (diffEqHull F) (diffEqShift F) :=
  isSkewProduct_diffEqHull_aux F <|
    continuous_prod_of_discrete_left.mpr (continuous_diffEqShift_of_continuous_symm hsymm F)

/-- For every locally compact, locally connected, regular space `X` (for instance `ℝ^d`) and
every `F : ℤ → (X ≃ₜ X)`, `(X, Multiplicative ℤ, diffEqHull F, diffEqShift F)` is a
skew-product dynamical system. -/
theorem isSkewProduct_diffEqHull [LocallyCompactSpace X] [LocallyConnectedSpace X]
    [RegularSpace X] (F : ℤ → (X ≃ₜ X)) :
    IsSkewProduct X (Multiplicative ℤ) (diffEqHull F) (diffEqShift F) :=
  isSkewProduct_diffEqHull_of_continuous_symm
    Homeomorph.continuous_symm_forwardCompactOpen_of_locallyConnected F

/-- For every compact Hausdorff space `X` and every `F : ℤ → (X ≃ₜ X)`,
`(X, Multiplicative ℤ, diffEqHull F, diffEqShift F)` is a skew-product dynamical system. -/
theorem isSkewProduct_diffEqHull_of_compact_t2 [CompactSpace X] [T2Space X]
    (F : ℤ → (X ≃ₜ X)) :
    IsSkewProduct X (Multiplicative ℤ) (diffEqHull F) (diffEqShift F) :=
  isSkewProduct_diffEqHull_of_continuous_symm
    Homeomorph.continuous_symm_forwardCompactOpen_of_compact_t2 F

end ForwardBackward

section EuclideanWitness

/-- Planar shear continuous linear equivalence `(x₀, x₁) ↦ (x₀ + a * x₁, x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearCLE (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + a * x 1 else x 1)
  invFun x := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 - a * x 1 else x 1)
  map_add' x y := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' r x := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj 0).continuous.add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    · exact (EuclideanSpace.proj 1).continuous
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj 0).continuous.sub
        (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    · exact (EuclideanSpace.proj 1).continuous

/-- Evaluating `shearCLE a` on `x` at coordinate `i : Fin 2`. -/
@[simp] theorem shearCLE_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearCLE a x i = if i = 0 then x 0 + a * x 1 else x 1 := rfl

/-- Planar shear homeomorphism `(x₀, x₁) ↦ (x₀ + a * x₁, x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearHomeomorph (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (shearCLE a).toHomeomorph

/-- Evaluating `shearHomeomorph a` on `x` at coordinate `i : Fin 2`. -/
@[simp] theorem shearHomeomorph_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearHomeomorph a x i = if i = 0 then x 0 + a * x 1 else x 1 := rfl

/-- Nonautonomous family of planar shear homeomorphisms `n ↦ shearHomeomorph (n : ℝ)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearFamily :
    ℤ → (EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  fun n ↦ shearHomeomorph (n : ℝ)

/-- Every `shearFamily n` for `n ≠ 0` is distinct from `Homeomorph.refl _`. -/
theorem shearFamily_ne_refl {n : ℤ} (hn : n ≠ 0) :
    shearFamily n ≠ Homeomorph.refl (EuclideanSpace ℝ (Fin 2)) := by
  intro heq
  have h0 := congrArg (fun h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) ↦
    h (EuclideanSpace.single 1 (1 : ℝ)) 0) heq
  change shearHomeomorph (n : ℝ) (EuclideanSpace.single 1 (1 : ℝ)) 0 =
    EuclideanSpace.single 1 (1 : ℝ) 0 at h0
  suffices (n : ℝ) = 0 by exact hn (by exact_mod_cast this)
  simpa [EuclideanSpace.single] using h0

/-- The indexing map `m ↦ diffEqMap shearFamily m` is injective, so `diffEqHull shearFamily`
is non-autonomous and infinite. -/
theorem diffEqMap_shearFamily_injective : Function.Injective (diffEqMap shearFamily) := by
  intro m₁ m₂ hm
  have h1 := congrArg (fun φ : C(Multiplicative ℤ × EuclideanSpace ℝ (Fin 2),
      EuclideanSpace ℝ (Fin 2)) ↦
    φ (Multiplicative.ofAdd 1, EuclideanSpace.single 1 (1 : ℝ)) 0) hm
  simp only [diffEqMap_apply, toAdd_ofAdd] at h1
  rw [add_comm 1 m₁, diffEqSol_succ, diffEqSol_self,
    add_comm 1 m₂, diffEqSol_succ, diffEqSol_self] at h1
  change shearHomeomorph (m₁ : ℝ) (EuclideanSpace.single 1 (1 : ℝ)) 0 =
    shearHomeomorph (m₂ : ℝ) (EuclideanSpace.single 1 (1 : ℝ)) 0 at h1
  suffices (m₁ : ℝ) = (m₂ : ℝ) by exact_mod_cast this
  simpa [EuclideanSpace.single] using h1

/-- `diffEqHull shearFamily` is not a subsingleton. -/
theorem not_subsingleton_diffEqHull_shearFamily :
    ¬ Subsingleton (diffEqHull shearFamily) := by
  intro hsub
  have h01 := hsub.allEq ⟨diffEqMap shearFamily 0, mem_diffEqHull _ 0⟩
    ⟨diffEqMap shearFamily 1, mem_diffEqHull _ 1⟩
  have heq : (0 : ℤ) = 1 := diffEqMap_shearFamily_injective (congrArg Subtype.val h01)
  omega

/-- The planar shear nonautonomous difference equation induces a genuine skew-product dynamical
system on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSkewProduct_shearFamily :
    IsSkewProduct (EuclideanSpace ℝ (Fin 2)) (Multiplicative ℤ)
      (diffEqHull shearFamily) (diffEqShift shearFamily) :=
  isSkewProduct_diffEqHull shearFamily

/-- The planar shear skew-product dynamical system is transitive. -/
theorem isTransitiveSkewProduct_shearFamily :
    IsTransitiveSkewProduct (diffEqHull shearFamily) (diffEqShift shearFamily) :=
  isTransitiveSkewProduct_diffEqHull shearFamily

end EuclideanWitness

end DifferenceEquation

end Papers.arxiv_2306_17655
