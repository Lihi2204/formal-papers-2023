module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.AdditiveZ2Norms
public import Papers.arxiv_2305_03163.IsoscelesFreePolish

import Mathlib.Tactic.FinCases

/-!
# Linearity of Extension Operators and a Non-Monotone Isosceles-Free Space

Formalization of Proposition `\ref{thm:linear_maps}` and Example `\ref{ex:nonmonotone}` from
Section 4 of Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous
isosceles-free spaces* (`arXiv:2305.03163`, `main.tex`,
lines 941–969) in Lean under standard Lean axioms.

## Main declarations

- `IsometryEmbedding.extensionLinearIsometry`,
  `IsometryEmbedding.extensionLinearIsometry_apply`, `isometryEmbeddingOfAutMap`,
  `isometryEmbeddingOfAutMap_spec`, `exists_extensionLinearIsometry_of_map_zero`,
  `IsometryEmbedding.toAffineIsometry`, `IsometryEmbedding.toAffineIsometry_apply`:
  linearity of extension operators and affine-isometric embeddings between homogeneous
  isosceles-free spaces (Proposition `\ref{thm:linear_maps}`).
- `nonMonotoneWeight`, `nonMonotoneNorm`, `nonMonotoneNorm_apply`, `NonMonotoneSpace`,
  `NonMonotoneSpace.equivFinset`, `NonMonotoneSpace.isIsoscelesFree`,
  `NonMonotoneSpace.isUltrahomogeneous`, `not_isMonotoneZ2Normable_nonMonotoneSpace`: the
  eight-point homogeneous isosceles-free space that is not monotone $\mathbb{Z}_2$-normable
  (Example `\ref{ex:nonmonotone}`).

## Source correspondence

- `\label{thm:linear_maps}` (`main.tex` lines 942–959):
  `IsometryEmbedding.extensionLinearIsometry`, `exists_extensionLinearIsometry_of_map_zero`,
  `IsometryEmbedding.toAffineIsometry`.
- `\label{ex:nonmonotone}` (`main.tex` lines 961–969): `nonMonotoneWeight`, `nonMonotoneNorm`,
  `NonMonotoneSpace`, `NonMonotoneSpace.isIsoscelesFree`, `NonMonotoneSpace.isUltrahomogeneous`,
  `not_isMonotoneZ2Normable_nonMonotoneSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Linear and affine maps between homogeneous isosceles-free spaces -/

section LinearMaps

private lemma booleanAut_toIsometryEquiv_zero {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) :
    let _ := hX.autNormedAddCommGroup; let _ := hX.normedAddTorsor
    (0 : BooleanAut X).toIsometryEquiv = 1 := by
  let _ := hX.autNormedAddCommGroup; let _ := hX.normedAddTorsor
  exact IsometryEquiv.ext fun x ↦ by rw [← hX.vadd_eq, zero_vadd, IsometryEquiv.coe_one, id_eq]

private lemma booleanAut_toIsometryEquiv_add {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) (f g : BooleanAut X) :
    let _ := hX.autNormedAddCommGroup; let _ := hX.normedAddTorsor
    (f + g).toIsometryEquiv = f.toIsometryEquiv * g.toIsometryEquiv := by
  let _ := hX.autNormedAddCommGroup; let _ := hX.normedAddTorsor
  exact IsometryEquiv.ext fun x ↦ by
    rw [← hX.vadd_eq, add_vadd, hX.vadd_eq, hX.vadd_eq, IsometryEquiv.mul_apply]

/-- For nonempty $1$-homogeneous isosceles-free spaces `X` and `Y`, the extension operator along
`e : IsometryEmbedding X Y` induces a `ZMod 2`-linear isometric embedding
`BooleanAut X →ₗᵢ[ZMod 2] BooleanAut Y`. -/
noncomputable def IsometryEmbedding.extensionLinearIsometry {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) :
    let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
    let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
    let _ := hX.autNormedAddCommGroup; let _ := hX.autModule
    let _ := hY.autNormedAddCommGroup; let _ := hY.autModule
    BooleanAut X →ₗᵢ[ZMod 2] BooleanAut Y :=
  let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
  let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
  let _ := hX.autNormedAddCommGroup; let _ := hX.autModule; let _ := hX.normedAddTorsor
  let _ := hY.autNormedAddCommGroup; let _ := hY.autModule; let _ := hY.normedAddTorsor
  { toFun := fun f ↦ ⟨e.extensionOp hY1 f.toIsometryEquiv⟩
    map_add' := fun f g ↦ BooleanAut.ext <| by
      rw [booleanAut_toIsometryEquiv_add hX f g, booleanAut_toIsometryEquiv_add hY, map_mul]
    map_smul' := fun c f ↦ BooleanAut.ext <| by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp only [zero_smul, RingHom.id_apply]
        rw [booleanAut_toIsometryEquiv_zero hX, booleanAut_toIsometryEquiv_zero hY, map_one]
      · simp
    norm_map' := fun f ↦ by
      obtain ⟨a⟩ := ‹Nonempty X›
      rw [BooleanAut.norm_eq_ofComm hY.isHomogeneousOfDegree_one
          (fun u v ↦ hY.isBooleanGroup.mul_comm u v) _ (e a),
        BooleanAut.norm_eq_ofComm hX.isHomogeneousOfDegree_one
          (fun u v ↦ hX.isBooleanGroup.mul_comm u v) f a]
      change dist (e a) (e.extensionOp hY1 f.toIsometryEquiv (e a)) = dist a (f.toIsometryEquiv a)
      rw [e.extensionOp_apply hY1 f.toIsometryEquiv a, e.dist_eq] }

/-- Evaluation formula for `IsometryEmbedding.extensionLinearIsometry`. -/
theorem IsometryEmbedding.extensionLinearIsometry_apply {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) (f : BooleanAut X) :
    let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
    let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
    let _ := hX.autNormedAddCommGroup; let _ := hX.autModule
    let _ := hY.autNormedAddCommGroup; let _ := hY.autModule
    e.extensionLinearIsometry hX1 hY1 f = ⟨e.extensionOp hY1 f.toIsometryEquiv⟩ := by
  dsimp only; rfl

/-- Explicit embedding `E_b ∘ f ∘ E_a⁻¹ : X → Y` associated to an isometric embedding
`f : BooleanAut X → BooleanAut Y`. -/
noncomputable def isometryEmbeddingOfAutMap {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1) (a : X) (b : Y)
    (f : let _ := (IsIsoscelesFree.isBooleanMetricSpace hX1).autNormedAddCommGroup
      let _ := (IsIsoscelesFree.isBooleanMetricSpace hY1).autNormedAddCommGroup
      IsometryEmbedding (BooleanAut X) (BooleanAut Y)) : IsometryEmbedding X Y :=
  let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
  let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
  let _ := hX.autNormedAddCommGroup; let _ := hY.autNormedAddCommGroup
  let Ea := BooleanAut.evalIsometryEquiv hX.isHomogeneousOfDegree_one
    (fun u v ↦ hX.isBooleanGroup.mul_comm u v) a
  let Eb := BooleanAut.evalIsometryEquiv hY.isHomogeneousOfDegree_one
    (fun u v ↦ hY.isBooleanGroup.mul_comm u v) b
  (toIsometryEmbedding Eb).comp (f.comp (toIsometryEmbedding Ea.symm))

/-- If `f : BooleanAut X → BooleanAut Y` is an isometric embedding mapping `0` to `0`, then `f`
equals the extension operator induced by `isometryEmbeddingOfAutMap`. -/
theorem isometryEmbeddingOfAutMap_spec {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1) (a : X) (b : Y)
    (f : let _ := (IsIsoscelesFree.isBooleanMetricSpace hX1).autNormedAddCommGroup
      let _ := (IsIsoscelesFree.isBooleanMetricSpace hY1).autNormedAddCommGroup
      IsometryEmbedding (BooleanAut X) (BooleanAut Y))
    (hf0 : let _ := (IsIsoscelesFree.isBooleanMetricSpace hX1).autNormedAddCommGroup
      let _ := (IsIsoscelesFree.isBooleanMetricSpace hY1).autNormedAddCommGroup; f 0 = 0) :
    let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
    let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
    let _ := hX.autNormedAddCommGroup; let _ := hX.autModule
    let _ := hY.autNormedAddCommGroup; let _ := hY.autModule
    ⇑f = ⇑((isometryEmbeddingOfAutMap hX1 hY1 a b f).extensionLinearIsometry hX1 hY1) := by
  let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
  let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
  let _ := hX.autNormedAddCommGroup; let _ := hX.autModule; let _ := hX.normedAddTorsor
  let _ := hY.autNormedAddCommGroup; let _ := hY.autModule; let _ := hY.normedAddTorsor
  let Ea := BooleanAut.evalIsometryEquiv hX.isHomogeneousOfDegree_one
    (fun u v ↦ hX.isBooleanGroup.mul_comm u v) a
  let Eb := BooleanAut.evalIsometryEquiv hY.isHomogeneousOfDegree_one
    (fun u v ↦ hY.isBooleanGroup.mul_comm u v) b
  let e := isometryEmbeddingOfAutMap hX1 hY1 a b f
  have hEa0 : Ea 0 = a := by
    rw [BooleanAut.evalIsometryEquiv_apply, evalMap_apply, booleanAut_toIsometryEquiv_zero hX]; rfl
  have hEb0 : Eb 0 = b := by
    rw [BooleanAut.evalIsometryEquiv_apply, evalMap_apply, booleanAut_toIsometryEquiv_zero hY]; rfl
  have hea : e a = b := by
    change Eb (f (Ea.symm a)) = b; rw [← hEa0, Ea.symm_apply_apply, hf0, hEb0]
  refine funext fun g ↦ BooleanAut.ext (IsIsoscelesFree.injective_evalMap b ?_)
  have hspec := e.extensionOp_apply hY1 g.toIsometryEquiv a; rw [hea] at hspec
  rw [evalMap_apply, evalMap_apply, e.extensionLinearIsometry_apply hX1 hY1 g, hspec]
  change Eb (f g) = Eb (f (Ea.symm (Ea g))); rw [Ea.symm_apply_apply]

/-- Every isometric embedding `BooleanAut X → BooleanAut Y` sending `0` to `0` arises as an
extension operator of an isometric embedding `X → Y` (and is therefore `ZMod 2`-linear). -/
theorem exists_extensionLinearIsometry_of_map_zero {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1)
    (f : let _ := (IsIsoscelesFree.isBooleanMetricSpace hX1).autNormedAddCommGroup
      let _ := (IsIsoscelesFree.isBooleanMetricSpace hY1).autNormedAddCommGroup
      IsometryEmbedding (BooleanAut X) (BooleanAut Y))
    (hf0 : let _ := (IsIsoscelesFree.isBooleanMetricSpace hX1).autNormedAddCommGroup
      let _ := (IsIsoscelesFree.isBooleanMetricSpace hY1).autNormedAddCommGroup; f 0 = 0) :
    let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
    let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
    let _ := hX.autNormedAddCommGroup; let _ := hX.autModule
    let _ := hY.autNormedAddCommGroup; let _ := hY.autModule
    ∃ e : IsometryEmbedding X Y, ⇑f = ⇑(e.extensionLinearIsometry hX1 hY1) := by
  obtain ⟨a⟩ := ‹Nonempty X›; obtain ⟨b⟩ := ‹Nonempty Y›
  exact ⟨isometryEmbeddingOfAutMap hX1 hY1 a b f, isometryEmbeddingOfAutMap_spec hX1 hY1 a b f hf0⟩

/-- Every isometric embedding `e : IsometryEmbedding X Y` between nonempty $1$-homogeneous
isosceles-free spaces induces a `ZMod 2`-affine isometry `X →ᵃⁱ[ZMod 2] Y` over
`zmodTwoNormedField`. -/
noncomputable def IsometryEmbedding.toAffineIsometry {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) :
    let _ := zmodTwoNormedField
    let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
    let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
    let _ := hX.autNormedAddCommGroup; let _ := hX.autNormedSpace; let _ := hX.normedAddTorsor
    let _ := hY.autNormedAddCommGroup; let _ := hY.autNormedSpace; let _ := hY.normedAddTorsor
    X →ᵃⁱ[ZMod 2] Y :=
  let _ := zmodTwoNormedField
  let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
  let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
  let _ := hX.autNormedAddCommGroup; let _ := hX.autNormedSpace; let _ := hX.normedAddTorsor
  let _ := hY.autNormedAddCommGroup; let _ := hY.autNormedSpace; let _ := hY.normedAddTorsor
  let L := e.extensionLinearIsometry hX1 hY1
  { toFun := e, linear := L.toLinearMap
    map_vadd' := fun p v ↦ by
      rw [hX.vadd_eq, LinearIsometry.coe_toLinearMap,
        IsometryEmbedding.extensionLinearIsometry_apply, hY.vadd_eq,
        e.extensionOp_apply hY1 v.toIsometryEquiv p]
    norm_map := L.norm_map }

/-- Pointwise evaluation formula for `IsometryEmbedding.toAffineIsometry`. -/
theorem IsometryEmbedding.toAffineIsometry_apply {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [IsIsoscelesFree X] [IsIsoscelesFree Y]
    (hX1 : IsHomogeneousOfDegree X 1) (hY1 : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) (x : X) :
    let _ := zmodTwoNormedField
    let hX := IsIsoscelesFree.isBooleanMetricSpace hX1
    let hY := IsIsoscelesFree.isBooleanMetricSpace hY1
    let _ := hX.autNormedAddCommGroup; let _ := hX.autNormedSpace; let _ := hX.normedAddTorsor
    let _ := hY.autNormedAddCommGroup; let _ := hY.autNormedSpace; let _ := hY.normedAddTorsor
    e.toAffineIsometry hX1 hY1 x = e x := by dsimp only; rfl

private lemma isometryEquiv_zero_preserving_additive {I₁ I₂ : Type*}
    {n₁ : AddGroupNorm (FinsetVec I₁)} {n₂ : AddGroupNorm (FinsetVec I₂)}
    [IsIsoscelesFree (Z2NormedSpace I₁ n₁)] [IsIsoscelesFree (Z2NormedSpace I₂ n₂)]
    (e : Z2NormedSpace I₁ n₁ ≃ᵢ Z2NormedSpace I₂ n₂) (he0 : e 0 = 0)
    (x y : Z2NormedSpace I₁ n₁) : e (x + y) = e x + e y := by
  have h1 := Z2NormedSpace.isHomogeneousOfDegree_one n₁
  have h2 := Z2NormedSpace.isHomogeneousOfDegree_one n₂
  let hX := IsIsoscelesFree.isBooleanMetricSpace h1
  let hY := IsIsoscelesFree.isBooleanMetricSpace h2
  let _ := zmodTwoNormedField
  let _ := hX.autNormedAddCommGroup; let _ := hX.autNormedSpace; let _ := hX.normedAddTorsor
  let _ := hY.autNormedAddCommGroup; let _ := hY.autNormedSpace; let _ := hY.normedAddTorsor
  let tx : Z2NormedSpace I₁ n₁ ≃ᵢ Z2NormedSpace I₁ n₁ := ⟨Equiv.addLeft x, Isometry.of_dist_eq
    fun a b ↦ by change ‖x + a - (x + b)‖ = ‖a - b‖; rw [add_sub_add_left_eq_sub]⟩
  let ty : Z2NormedSpace I₂ n₂ ≃ᵢ Z2NormedSpace I₂ n₂ := ⟨Equiv.addLeft (e x), Isometry.of_dist_eq
    fun a b ↦ by change ‖e x + a - (e x + b)‖ = ‖a - b‖; rw [add_sub_add_left_eq_sub]⟩
  let A := (toIsometryEmbedding e).toAffineIsometry h1 h2
  have hvadd : A ((⟨tx⟩ : BooleanAut (Z2NormedSpace I₁ n₁)) +ᵥ y) =
      ((toIsometryEmbedding e).extensionLinearIsometry h1 h2 ⟨tx⟩) +ᵥ A y := A.map_vadd y ⟨tx⟩
  have hext_eq : (toIsometryEmbedding e).extensionOp h2 tx = ty := by
    apply IsometryEquiv.ext; refine congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
      ((toIsometryEmbedding e).extensionOp h2 tx).isometry ty.isometry
      (x := (0 : Z2NormedSpace I₂ n₂)) ?_)
    have hex := (toIsometryEmbedding e).extensionOp_apply h2 tx 0
    simp only [coe_toIsometryEmbedding] at hex
    nth_rw 1 [← he0]; rw [hex]; change e (x + 0) = e x + 0; rw [add_zero, add_zero]
  calc e (x + y) = A ((⟨tx⟩ : BooleanAut (Z2NormedSpace I₁ n₁)) +ᵥ y) := by
          rw [IsometryEmbedding.toAffineIsometry_apply, hX.vadd_eq]; rfl
    _ = ((toIsometryEmbedding e).extensionLinearIsometry h1 h2 ⟨tx⟩) +ᵥ A y := hvadd
    _ = e x + e y := by
          rw [IsometryEmbedding.extensionLinearIsometry_apply,
            IsometryEmbedding.toAffineIsometry_apply, hY.vadd_eq, hext_eq]; rfl

end LinearMaps

/-! ### Example: A non-monotone homogeneous isosceles-free space -/

section NonMonotone

/-- Underlying integer weight table on `Finset (Fin 3)` for `nonMonotoneNorm`. -/
def nonMonotoneWeight (s : Finset (Fin 3)) : ℕ :=
  if (0 : Fin 3) ∈ s then if (1 : Fin 3) ∈ s then (if (2 : Fin 3) ∈ s then 13 else 14)
    else (if (2 : Fin 3) ∈ s then 16 else 10)
  else if (1 : Fin 3) ∈ s then (if (2 : Fin 3) ∈ s then 15 else 11)
    else (if (2 : Fin 3) ∈ s then 12 else 0)

private lemma nonMonotoneWeight_injective : Function.Injective nonMonotoneWeight := by
  intro s t hst; dsimp only [nonMonotoneWeight] at hst
  by_cases hs0 : (0 : Fin 3) ∈ s <;> by_cases hs1 : (1 : Fin 3) ∈ s <;>
    by_cases hs2 : (2 : Fin 3) ∈ s <;> by_cases ht0 : (0 : Fin 3) ∈ t <;>
    by_cases ht1 : (1 : Fin 3) ∈ t <;> by_cases ht2 : (2 : Fin 3) ∈ t <;>
    simp only [hs0, hs1, hs2, ht0, ht1, ht2, ↓reduceIte] at hst
  all_goals first
    | omega
    | exact Finset.ext fun i ↦ by fin_cases i <;> simp [hs0, hs1, hs2, ht0, ht1, ht2]

private lemma nonMonotoneWeight_eq_zero_iff (s : Finset (Fin 3)) :
    nonMonotoneWeight s = 0 ↔ s = ∅ :=
  ⟨fun h ↦ nonMonotoneWeight_injective (by simpa [nonMonotoneWeight] using h),
    fun h ↦ by subst h; simp [nonMonotoneWeight]⟩

private lemma nonMonotoneWeight_bounds {s : Finset (Fin 3)} (hs : s ≠ ∅) :
    10 ≤ nonMonotoneWeight s ∧ nonMonotoneWeight s ≤ 16 := by
  have hne : nonMonotoneWeight s ≠ 0 := mt (nonMonotoneWeight_eq_zero_iff s).mp hs
  dsimp only [nonMonotoneWeight] at hne ⊢
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp only [h0, h1, h2, ↓reduceIte] at hne ⊢ <;> omega

/-- The injective non-monotone norm on `FinsetVec (Fin 3)` taking values `{10, 11, 12}` on
singletons, `{14, 15, 16}` on pairs, and `13` on `Finset.univ`. -/
noncomputable def nonMonotoneNorm : AddGroupNorm (FinsetVec (Fin 3)) :=
  Z2NormedSpace.mkNorm (fun s ↦ (nonMonotoneWeight s : ℝ)) (by simp [nonMonotoneWeight])
    (fun s hs ↦ by exact (nonMonotoneWeight_eq_zero_iff s).mp (Nat.cast_eq_zero.mp hs))
    (fun s t ↦ by
      by_cases hs : s = ∅
      · subst hs; rw [← Finset.bot_eq_empty, bot_symmDiff]; simp [nonMonotoneWeight]
      · by_cases ht : t = ∅
        · subst ht; rw [← Finset.bot_eq_empty, symmDiff_bot]; simp [nonMonotoneWeight]
        · by_cases hst : symmDiff s t = ∅
          · rw [hst, (nonMonotoneWeight_eq_zero_iff _).mpr rfl, Nat.cast_zero]; positivity
          · have h1 := (nonMonotoneWeight_bounds hs).1; have h2 := (nonMonotoneWeight_bounds ht).1
            have h3 := (nonMonotoneWeight_bounds hst).2
            exact_mod_cast (by omega : nonMonotoneWeight (symmDiff s t) ≤
              nonMonotoneWeight s + nonMonotoneWeight t))

@[simp, grind =] theorem nonMonotoneNorm_apply (u : FinsetVec (Fin 3)) :
    nonMonotoneNorm u = (nonMonotoneWeight u.supp : ℝ) := rfl

/-- The eight-point homogeneous isosceles-free space that is not monotone $\mathbb{Z}_2$-normable.
-/
abbrev NonMonotoneSpace : Type := Z2NormedSpace (Fin 3) nonMonotoneNorm

/-- Canonical equivalence between `NonMonotoneSpace` and `Finset (Fin 3)`. -/
def NonMonotoneSpace.equivFinset : NonMonotoneSpace ≃ Finset (Fin 3) :=
  ⟨fun u ↦ u.toFinsetVec.supp, fun s ↦ ⟨⟨s⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance on `NonMonotoneSpace`. -/
instance : Fintype NonMonotoneSpace :=
  Fintype.ofEquiv (Finset (Fin 3)) NonMonotoneSpace.equivFinset.symm

private lemma nonMonotoneNorm_injective : Function.Injective nonMonotoneNorm := fun _ _ huv ↦ by
  rw [nonMonotoneNorm_apply, nonMonotoneNorm_apply] at huv
  exact FinsetVec.ext (nonMonotoneWeight_injective (Nat.cast_injective huv))

/-- `NonMonotoneSpace` is isosceles-free. -/
instance NonMonotoneSpace.isIsoscelesFree : IsIsoscelesFree NonMonotoneSpace :=
  Z2NormedSpace.isIsoscelesFree_of_injective nonMonotoneNorm_injective

/-- `NonMonotoneSpace` is ultrahomogeneous. -/
theorem NonMonotoneSpace.isUltrahomogeneous : IsUltrahomogeneous NonMonotoneSpace :=
  Z2NormedSpace.isUltrahomogeneous_of_injective nonMonotoneNorm_injective

private lemma nonMonotone_weight_le_12_eq {x : NonMonotoneSpace} (hx : x ≠ 0)
    (hle : nonMonotoneWeight x.toFinsetVec.supp ≤ 12) :
    x = ⟨⟨{0}⟩⟩ ∨ x = ⟨⟨{1}⟩⟩ ∨ x = ⟨⟨{2}⟩⟩ := by
  have hb := (nonMonotoneWeight_bounds fun h0 ↦ hx (Z2NormedSpace.ext (FinsetVec.ext h0))).1
  rcases (by omega : nonMonotoneWeight x.toFinsetVec.supp = 10 ∨
      nonMonotoneWeight x.toFinsetVec.supp = 11 ∨
      nonMonotoneWeight x.toFinsetVec.supp = 12) with h | h | h <;>
    [left; (right; left); (right; right)] <;>
    exact Z2NormedSpace.ext (FinsetVec.ext
      (nonMonotoneWeight_injective (by simpa [nonMonotoneWeight] using h)))

private lemma sum_three_of_mem_three {α : Type*} [AddCommMonoid α] {a b c x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    x + y + z = a + b + c := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | ac_rfl

/-- `NonMonotoneSpace` is not monotone $\mathbb{Z}_2$-normable. -/
theorem not_isMonotoneZ2Normable_nonMonotoneSpace :
    ¬ IsMonotoneZ2Normable NonMonotoneSpace := by
  rw [isMonotoneZ2Normable_def]; rintro ⟨I, n, hmono, ⟨e⟩⟩
  let _ := Classical.decEq I
  have hY_iso : IsIsoscelesFree (Z2NormedSpace I n) := (isIsoscelesFree_congr e).mp inferInstance
  let trans0 : Z2NormedSpace I n ≃ᵢ Z2NormedSpace I n := ⟨Equiv.addRight (-e 0),
    Isometry.of_dist_eq fun a b ↦ by
      change ‖a + -e 0 - (b + -e 0)‖ = ‖a - b‖; rw [add_sub_add_right_eq_sub]⟩
  let e₀ : NonMonotoneSpace ≃ᵢ Z2NormedSpace I n := e.trans trans0
  have he₀0 : e₀ 0 = 0 := by simp [e₀, trans0]
  have he₀_add : ∀ x y : NonMonotoneSpace, e₀ (x + y) = e₀ x + e₀ y :=
    isometryEquiv_zero_preserving_additive e₀ he₀0
  have he₀_norm : ∀ x : NonMonotoneSpace, ‖e₀ x‖ = ‖x‖ := fun x ↦ by
    rw [← dist_zero_right, ← dist_zero_right, ← he₀0, e₀.dist_eq]
  let sing : I → NonMonotoneSpace := fun i ↦ e₀.symm ⟨⟨{i}⟩⟩
  have hsing_inj : Function.Injective sing := fun i j hij ↦ by
    have h := congrArg (fun x ↦ (e₀ x).toFinsetVec.supp) hij
    simp only [sing, e₀.apply_symm_apply] at h; exact Finset.singleton_injective h
  have hI_fin : Finite I := Finite.of_injective sing hsing_inj
  let _ : Fintype I := Fintype.ofFinite I
  let equivFinset : Z2NormedSpace I n ≃ Finset I :=
    ⟨fun u ↦ u.toFinsetVec.supp, fun s ↦ ⟨⟨s⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype (Z2NormedSpace I n) := Fintype.ofEquiv (Finset I) equivFinset.symm
  have hcard_pow : 2 ^ Fintype.card I = 2 ^ 3 := by
    rw [← Fintype.card_finset, ← Fintype.card_congr equivFinset, ← Fintype.card_congr e₀.toEquiv,
      Fintype.card_congr NonMonotoneSpace.equivFinset, Fintype.card_finset, Fintype.card_fin]
  let enumI : Fin 3 ≃ I :=
    (Fintype.equivFinOfCardEq (Nat.pow_right_injective (by omega) hcard_pow)).symm
  let u : Fin 3 → NonMonotoneSpace := fun k ↦ sing (enumI k)
  let sumU : Finset (Fin 3) → NonMonotoneSpace := fun S ↦ ∑ k ∈ S, u k
  have hsumU_e₀ : ∀ S : Finset (Fin 3), e₀ (sumU S) = ⟨⟨S.image enumI⟩⟩ := by
    intro S; induction S using Finset.induction with
    | empty => simp [sumU, he₀0]; rfl
    | @insert a S ha ih =>
      rw [show sumU (insert a S) = u a + sumU S from Finset.sum_insert ha, he₀_add, ih]
      apply Z2NormedSpace.ext; apply FinsetVec.ext
      rw [show e₀ (u a) = ⟨⟨{enumI a}⟩⟩ from e₀.apply_symm_apply _]
      change symmDiff ({enumI a} : Finset I) (S.image enumI) = (insert a S).image enumI
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert]
      exact ⟨by rintro (⟨rfl, _⟩ | ⟨⟨b, hb, rfl⟩, _⟩) <;>
          [exact ⟨a, Or.inl rfl, rfl⟩; exact ⟨b, Or.inr hb, rfl⟩],
        by rintro ⟨b, rfl | hb, rfl⟩ <;>
          [exact Or.inl ⟨rfl, by simpa [enumI.injective.eq_iff] using ha⟩;
           exact Or.inr ⟨⟨b, hb, rfl⟩, fun heq ↦ ha (enumI.injective heq ▸ hb)⟩]⟩
  let w : NonMonotoneSpace → ℕ := fun x ↦ nonMonotoneWeight x.toFinsetVec.supp
  have hw_inj : Function.Injective w := fun _ _ h ↦
    Z2NormedSpace.ext (FinsetVec.ext (nonMonotoneWeight_injective h))
  have hsumU_inj : Function.Injective sumU := fun S T h ↦ by
    have hsupp := congrArg (fun x ↦ (e₀ x).toFinsetVec.supp) h
    rw [hsumU_e₀, hsumU_e₀] at hsupp
    ext i; have := congrArg (enumI i ∈ ·) hsupp; simpa [enumI.injective.eq_iff] using this
  have hw_lt : ∀ {S T : Finset (Fin 3)}, S ⊂ T → w (sumU S) < w (sumU T) := fun {S T} hST ↦ by
    have hle : ‖sumU S‖ ≤ ‖sumU T‖ := by
      rw [← he₀_norm (sumU S), ← he₀_norm (sumU T), Z2NormedSpace.norm_eq, Z2NormedSpace.norm_eq]
      exact hmono _ _ (by rw [hsumU_e₀, hsumU_e₀]; exact Finset.image_subset_image hST.1)
    have hlt' : ‖sumU S‖ < ‖sumU T‖ := lt_of_le_of_ne hle fun h ↦ hST.2 <| (hsumU_inj
      (isIsoscelesFree_iff_injective_norm.mp NonMonotoneSpace.isIsoscelesFree h)) ▸ le_rfl
    rw [Z2NormedSpace.norm_eq, Z2NormedSpace.norm_eq, nonMonotoneNorm_apply,
      nonMonotoneNorm_apply] at hlt'
    exact_mod_cast hlt'
  have hsumU_nz : ∀ {S : Finset (Fin 3)}, S.Nonempty → sumU S ≠ 0 := fun {S} ⟨a, ha⟩ h0 ↦ by
    have hsupp := congrArg (fun x ↦ (e₀ x).toFinsetVec.supp) h0; rw [hsumU_e₀, he₀0] at hsupp
    exact Finset.notMem_empty _ (hsupp ▸ Finset.mem_image_of_mem _ ha :
      enumI a ∈ (0 : Z2NormedSpace I n).toFinsetVec.supp)
  have hwb : ∀ {S : Finset (Fin 3)}, S.Nonempty → 10 ≤ w (sumU S) ∧ w (sumU S) ≤ 16 :=
    fun hS ↦ nonMonotoneWeight_bounds fun h0 ↦ hsumU_nz hS (Z2NormedSpace.ext (FinsetVec.ext h0))
  let P : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}}
  have hcard_le : (P.image (fun S ↦ w (sumU S))).card ≤
      (Finset.Ico 10 (w (sumU Finset.univ))).card :=
    Finset.card_le_card fun m hm ↦ by
      obtain ⟨S, hSP, rfl⟩ := Finset.mem_image.mp hm
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hSP
      rcases hSP with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Finset.mem_Ico.mpr ⟨(hwb (by decide)).1, hw_lt (by decide)⟩
  rw [Finset.card_image_of_injective P (fun _ _ h ↦ hsumU_inj (hw_inj h)),
    show P.card = 6 by decide, Nat.card_Ico] at hcard_le
  have hbuniv := hwb (by decide : (Finset.univ : Finset (Fin 3)).Nonempty)
  have hsumU_univ : sumU Finset.univ = ⟨⟨{0, 2}⟩⟩ := hw_inj <| by
    rw [show w (sumU Finset.univ) = 16 by omega]; simp [w, nonMonotoneWeight]
  have hk_le12 : ∀ k : Fin 3, w (sumU {k}) ≤ 12 := fun k ↦ by
    have hk_le13 : w (sumU {k}) ≤ 13 := by
      have hss : ∃ S T : Finset (Fin 3), S ≠ T ∧ {k} ⊂ S ∧ {k} ⊂ T ∧ S ⊂ Finset.univ ∧
          T ⊂ Finset.univ := by
        fin_cases k
        · exact ⟨{0, 1}, {0, 2}, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨{0, 1}, {1, 2}, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨{0, 2}, {1, 2}, by decide, by decide, by decide, by decide, by decide⟩
      obtain ⟨S, T, hST, hkS, hkT, hSu, hTu⟩ := hss
      have hne_ST : w (sumU S) ≠ w (sumU T) := fun h ↦ hST (hsumU_inj (hw_inj h))
      have h1 := hw_lt hkS; have h2 := hw_lt hkT; have h3 := hw_lt hSu; have h4 := hw_lt hTu
      have h5 := (hwb (Finset.singleton_nonempty k)).1
      rcases lt_or_gt_of_ne hne_ST with hlt | hlt <;> omega
    by_contra hk12
    have hsk_univ : sumU {k} = ⟨⟨Finset.univ⟩⟩ := hw_inj <| by
      rw [show w (sumU {k}) = 13 by omega]; simp [w, nonMonotoneWeight]
    let C : Finset (Fin 3) := Finset.univ \ {k}
    have hC_eq : sumU C = ⟨⟨{1}⟩⟩ := by
      have hsplit : sumU Finset.univ = sumU {k} + sumU C := by
        change ∑ i ∈ Finset.univ, u i = ∑ i ∈ {k}, u i + ∑ i ∈ C, u i
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          show {k} ∪ C = Finset.univ from by ext i; simp [C]]
      have h2k : sumU {k} + sumU {k} = 0 := by
        rw [← one_smul (ZMod 2) (sumU {k}), ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide,
          zero_smul]
      rw [← show sumU Finset.univ + sumU {k} = sumU C from by
        rw [hsplit, add_comm (sumU {k}) (sumU C), add_assoc, h2k, add_zero], hsumU_univ, hsk_univ]
      apply Z2NormedSpace.ext; apply FinsetVec.ext
      change (({ supp := {0, 2} } : FinsetVec (Fin 3)) + { supp := Finset.univ }).supp = {1}
      rw [FinsetVec.supp_add]; ext i; fin_cases i <;> decide
    have hwC : w (sumU C) = 11 := by rw [hC_eq]; simp [w, nonMonotoneWeight]
    have hne : ∃ a b : Fin 3, a ≠ b ∧ {a} ⊂ C ∧ {b} ⊂ C := by
      fin_cases k
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨a, b, hab, haC, hbC⟩ := hne
    have := hw_lt haC; have := hw_lt hbC
    have := hwb (Finset.singleton_nonempty a); have := hwb (Finset.singleton_nonempty b)
    have hne_ab : w (sumU {a}) ≠ w (sumU {b}) := fun h ↦
      hab (Finset.singleton_injective (hsumU_inj (hw_inj h)))
    rcases lt_or_gt_of_ne hne_ab with hlt | hlt <;> omega
  have hw_13 : w (sumU Finset.univ) = 13 := by
    have hsum_single : sumU {0} + sumU {1} + sumU {2} =
        (⟨⟨{0}⟩⟩ : NonMonotoneSpace) + ⟨⟨{1}⟩⟩ + ⟨⟨{2}⟩⟩ :=
      sum_three_of_mem_three (fun h ↦ (by decide : ({0} : Finset (Fin 3)) ≠ {1}) (hsumU_inj h))
        (fun h ↦ (by decide : ({0} : Finset (Fin 3)) ≠ {2}) (hsumU_inj h))
        (fun h ↦ (by decide : ({1} : Finset (Fin 3)) ≠ {2}) (hsumU_inj h))
        (nonMonotone_weight_le_12_eq (hsumU_nz (Finset.singleton_nonempty 0)) (hk_le12 0))
        (nonMonotone_weight_le_12_eq (hsumU_nz (Finset.singleton_nonempty 1)) (hk_le12 1))
        (nonMonotone_weight_le_12_eq (hsumU_nz (Finset.singleton_nonempty 2)) (hk_le12 2))
    have hsum_eq : sumU Finset.univ = sumU {0} + sumU {1} + sumU {2} := by
      rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide]
      simp only [sumU, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
        Finset.sum_singleton, add_assoc]
    have h_univ : (⟨⟨{0}⟩⟩ : NonMonotoneSpace) + ⟨⟨{1}⟩⟩ + ⟨⟨{2}⟩⟩ = ⟨⟨Finset.univ⟩⟩ := by
      apply Z2NormedSpace.ext; apply FinsetVec.ext
      change ((({ supp := {0} } : FinsetVec (Fin 3)) + { supp := {1} }) +
        { supp := {2} }).supp = Finset.univ
      rw [FinsetVec.supp_add, FinsetVec.supp_add]; ext i; fin_cases i <;> decide
    rw [hsum_eq, hsum_single, h_univ]; simp [w, nonMonotoneWeight]
  omega

end NonMonotone

end Papers.arxiv_2305_03163
