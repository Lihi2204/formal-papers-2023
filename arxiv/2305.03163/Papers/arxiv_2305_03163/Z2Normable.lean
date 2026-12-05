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

public import Papers.arxiv_2305_03163.BooleanMetric

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# $\mathbb{Z}_2$-Normable Metric Spaces and $2^{(I)}$ Representations

This module formalizes the second part of Section 4 of Christian Bargetz, Adam Bartoš, Wiesław
Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 796–860) in Lean under standard Lean axioms.

## Main declarations

- `FinsetVec`, `FinsetVec.supp_zero`, `FinsetVec.neg_eq_self`, `FinsetVec.supp_neg`,
  `FinsetVec.add_self`, `FinsetVec.sub_eq_add`, `FinsetVec.mem_supp_add`, `FinsetVec.supp_add`,
  `FinsetVec.finsuppLinearEquiv`: $2^{(I)}$ as a $\mathbb{Z}_2$-linear space of finite subsets
  under symmetric difference.
- `Z2NormedSpace`, `Z2NormedSpace.norm_eq`, `Z2NormedSpace.dist_eq`, `Z2NormedSpace.mkNorm`,
  `Z2NormedSpace.mkNorm_apply`: normed $\mathbb{Z}_2$-linear spaces `(2^{(I)}, n)`.
- `IsZ2Normable`, `isZ2Normable_def`, `isZ2Normable_iff_exists_normedAddCommGroup`,
  `isZ2Normable_congr`, `IsZ2Normable.nonempty`, `IsZ2Normable.isHomogeneousOfDegree_one`,
  `IsBooleanMetricSpace.isZ2Normable`, `IsBooleanMetricSpace.isUniquelyHomogeneousOfDegree_one`,
  `isBooleanMetricSpace_iff_isZ2Normable_and_isUniquelyHomogeneousOfDegree_one`,
  `homogeneous_isoscelesFree_iff_isBooleanMetricSpace_and_isHomogeneousOfDegree_two`,
  `exists_discrete_two_pow_ultrahomogeneous_isZ2Normable_not_unique`: $\mathbb{Z}_2$-normable
  spaces and the equivalences of Observation `\ref{thm:properties}`.

## Source correspondence

- `2^{(I)}` and `ZMod 2`-normability (`main.tex` lines 796–804): `FinsetVec`,
  `FinsetVec.finsuppLinearEquiv`, `Z2NormedSpace`, `Z2NormedSpace.mkNorm`, `IsZ2Normable`,
  `isZ2Normable_iff_exists_normedAddCommGroup`, `IsZ2Normable.isHomogeneousOfDegree_one`.
- `\label{thm:properties}` (`main.tex` lines 806–860):
  `isBooleanMetricSpace_iff_isZ2Normable_and_isUniquelyHomogeneousOfDegree_one`,
  `homogeneous_isoscelesFree_iff_isBooleanMetricSpace_and_isHomogeneousOfDegree_two`,
  `exists_discrete_two_pow_ultrahomogeneous_isZ2Normable_not_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

universe u v

/-! ### Finite subset spaces $2^{(I)}$ and $\mathbb{Z}_2$-normable spaces -/

/-- The Boolean group / $\mathbb{Z}_2$-vector space $2^{(I)}$ of finite subsets of $I$ under
symmetric difference. -/
@[ext]
structure FinsetVec (I : Type*) where
  /-- Underlying finite subset of $I$. -/
  supp : Finset I

section FinsetVecSection

open scoped symmDiff

/-- Symmetric difference endows `FinsetVec I` with a Boolean `AddCommGroup` structure. -/
noncomputable instance (I : Type*) : AddCommGroup (FinsetVec I) where
  add u v := let _ := Classical.decEq I; ⟨symmDiff u.supp v.supp⟩
  add_assoc u v w := FinsetVec.ext <| by
    let _ := Classical.decEq I; exact symmDiff_assoc u.supp v.supp w.supp
  zero := ⟨∅⟩
  zero_add u := FinsetVec.ext <| by
    let _ := Classical.decEq I; exact bot_symmDiff u.supp
  add_zero u := FinsetVec.ext <| by
    let _ := Classical.decEq I; exact symmDiff_bot u.supp
  nsmul := @nsmulRec (FinsetVec I) ⟨⟨∅⟩⟩
    ⟨fun u v ↦ let _ := Classical.decEq I; ⟨symmDiff u.supp v.supp⟩⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg u := u
  sub u v := let _ := Classical.decEq I; ⟨symmDiff u.supp v.supp⟩
  sub_eq_add_neg _ _ := rfl
  zsmul := @zsmulRec (FinsetVec I) ⟨⟨∅⟩⟩
    ⟨fun u v ↦ let _ := Classical.decEq I; ⟨symmDiff u.supp v.supp⟩⟩ ⟨id⟩
    (@nsmulRec (FinsetVec I) ⟨⟨∅⟩⟩
      ⟨fun u v ↦ let _ := Classical.decEq I; ⟨symmDiff u.supp v.supp⟩⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel u := FinsetVec.ext <| by
    let _ := Classical.decEq I; exact symmDiff_self u.supp
  add_comm u v := FinsetVec.ext <| by
    let _ := Classical.decEq I; exact symmDiff_comm u.supp v.supp

@[simp, grind =]
theorem FinsetVec.supp_zero (I : Type*) : (0 : FinsetVec I).supp = ∅ := rfl

@[simp, grind =]
theorem FinsetVec.neg_eq_self {I : Type*} (u : FinsetVec I) : -u = u := rfl

@[simp, grind =]
theorem FinsetVec.supp_neg {I : Type*} (u : FinsetVec I) : (-u).supp = u.supp := rfl

@[simp, grind =]
theorem FinsetVec.add_self {I : Type*} (u : FinsetVec I) : u + u = 0 := by
  simpa only [FinsetVec.neg_eq_self] using neg_add_cancel u

@[simp, grind =]
theorem FinsetVec.sub_eq_add {I : Type*} (u v : FinsetVec I) : u - v = u + v := rfl

/-- Membership characterization for addition in `FinsetVec I`. -/
theorem FinsetVec.mem_supp_add {I : Type*} {u v : FinsetVec I} {i : I} :
    i ∈ (u + v).supp ↔ (i ∈ u.supp ∧ i ∉ v.supp) ∨ (i ∈ v.supp ∧ i ∉ u.supp) := by
  let _ := Classical.decEq I
  change i ∈ symmDiff u.supp v.supp ↔ _
  exact Finset.mem_symmDiff

@[simp, grind =]
theorem FinsetVec.supp_add {I : Type*} [DecidableEq I] (u v : FinsetVec I) :
    (u + v).supp = symmDiff u.supp v.supp := by
  ext i
  rw [FinsetVec.mem_supp_add, Finset.mem_symmDiff]

/-- Canonical `ZMod 2`-vector space structure on `FinsetVec I`. -/
noncomputable instance (I : Type*) : Module (ZMod 2) (FinsetVec I) :=
  AddCommGroup.zmodModule (n := 2) fun u ↦ by rw [two_nsmul, FinsetVec.add_self]

/-- Canonical `ZMod 2`-linear equivalence `(I →₀ ZMod 2) ≃ₗ[ZMod 2] FinsetVec I` identifying a
finitely supported `ZMod 2`-valued function with its support. -/
noncomputable def FinsetVec.finsuppLinearEquiv (I : Type*) :
    (I →₀ ZMod 2) ≃ₗ[ZMod 2] FinsetVec I where
  toFun f := ⟨f.support⟩
  invFun u := by
    classical
    exact Finsupp.onFinset u.supp (fun i ↦ if i ∈ u.supp then 1 else 0) fun i hi ↦ by
      by_contra h
      simp [h] at hi
  left_inv f := by
    ext i
    classical
    simp only [Finsupp.onFinset_apply, Finsupp.mem_support_iff]
    rcases zmod2_eq_zero_or_one (f i) with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv u := FinsetVec.ext <| by
    ext i
    classical
    simp [Finsupp.mem_support_iff]
  map_add' f g := FinsetVec.ext <| by
    ext i
    rw [FinsetVec.mem_supp_add]
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
    rcases zmod2_eq_zero_or_one (f i) with hf | hf <;>
      rcases zmod2_eq_zero_or_one (g i) with hg | hg <;>
      simp [hf, hg, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  map_smul' c f := FinsetVec.ext <| by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [RingHom.id_apply, zero_smul, Finsupp.support_zero]
      rfl
    · simp

@[simp, grind =]
theorem FinsetVec.supp_finsuppLinearEquiv {I : Type*} (f : I →₀ ZMod 2) :
    (FinsetVec.finsuppLinearEquiv I f).supp = f.support := rfl

@[simp, grind =]
theorem FinsetVec.finsuppLinearEquiv_symm_apply {I : Type*} (u : FinsetVec I) (i : I) :
    (FinsetVec.finsuppLinearEquiv I).symm u i =
      let _ := Classical.propDecidable (i ∈ u.supp)
      if i ∈ u.supp then 1 else 0 := by
  dsimp only [FinsetVec.finsuppLinearEquiv, LinearEquiv.coe_symm_mk]
  rw [Finsupp.onFinset_apply]
  split_ifs <;> simp_all

end FinsetVecSection

/-- The normed $\mathbb{Z}_2$-linear space `(2^{(I)}, n)` attached to an `AddGroupNorm` on
`FinsetVec I`. -/
@[ext]
structure Z2NormedSpace (I : Type*) (n : AddGroupNorm (FinsetVec I)) where
  /-- Underlying element of `FinsetVec I`. -/
  toFinsetVec : FinsetVec I

section Z2NormedSpaceSection

open scoped symmDiff

/-- Additive commutative group structure on `Z2NormedSpace I n`. -/
noncomputable instance (I : Type*) (n : AddGroupNorm (FinsetVec I)) :
    AddCommGroup (Z2NormedSpace I n) :=
  (Equiv.mk Z2NormedSpace.toFinsetVec Z2NormedSpace.mk
    (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- Normed additive commutative group structure on `Z2NormedSpace I n`. -/
noncomputable instance (I : Type*) (n : AddGroupNorm (FinsetVec I)) :
    NormedAddCommGroup (Z2NormedSpace I n) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ n u.toFinsetVec
      map_zero' := n.map_zero'
      add_le' := fun _ _ ↦ n.add_le' _ _
      neg' := fun u ↦ congrArg n (FinsetVec.neg_eq_self u.toFinsetVec)
      eq_zero_of_map_eq_zero' := fun _ hu ↦
        Z2NormedSpace.ext (n.eq_zero_of_map_eq_zero' _ hu) }

/-- `ZMod 2`-vector space structure on `Z2NormedSpace I n`. -/
noncomputable instance (I : Type*) (n : AddGroupNorm (FinsetVec I)) :
    Module (ZMod 2) (Z2NormedSpace I n) :=
  AddCommGroup.zmodModule (n := 2) fun u ↦ Z2NormedSpace.ext <| by
    rw [two_nsmul]
    exact FinsetVec.add_self u.toFinsetVec

@[simp, grind =]
theorem Z2NormedSpace.norm_eq {I : Type*} {n : AddGroupNorm (FinsetVec I)}
    (u : Z2NormedSpace I n) : ‖u‖ = n u.toFinsetVec := rfl

@[simp, grind =]
theorem Z2NormedSpace.dist_eq {I : Type*} {n : AddGroupNorm (FinsetVec I)}
    (u v : Z2NormedSpace I n) : dist u v = n (u.toFinsetVec + v.toFinsetVec) := by
  rw [dist_eq_norm, Z2NormedSpace.norm_eq]
  change n (u.toFinsetVec - v.toFinsetVec) = n (u.toFinsetVec + v.toFinsetVec)
  rw [FinsetVec.sub_eq_add]

/-- Constructs an `AddGroupNorm (FinsetVec I)` from a function `n : Finset I → ℝ` vanishing only
at `∅` and satisfying `n (symmDiff s t) ≤ n s + n t`. -/
noncomputable def Z2NormedSpace.mkNorm {I : Type*} [DecidableEq I] (n : Finset I → ℝ)
    (hzero : n ∅ = 0) (heq : ∀ s, n s = 0 → s = ∅)
    (htri : ∀ s t, n (symmDiff s t) ≤ n s + n t) : AddGroupNorm (FinsetVec I) where
  toFun u := n u.supp
  map_zero' := hzero
  add_le' u v := by simpa only [FinsetVec.supp_add] using htri u.supp v.supp
  neg' _ := rfl
  eq_zero_of_map_eq_zero' _ hu := FinsetVec.ext (heq _ hu)

@[simp, grind =]
theorem Z2NormedSpace.mkNorm_apply {I : Type*} [DecidableEq I] (n : Finset I → ℝ)
    (hzero : n ∅ = 0) (heq : ∀ s, n s = 0 → s = ∅)
    (htri : ∀ s t, n (symmDiff s t) ≤ n s + n t) (u : FinsetVec I) :
    Z2NormedSpace.mkNorm n hzero heq htri u = n u.supp := rfl

end Z2NormedSpaceSection

/-- A metric space $X$ is $\mathbb{Z}_2$-normable if it is isometric to `Z2NormedSpace I n`
for some index type $I$ and `AddGroupNorm` $n$ on `FinsetVec I`. -/
def IsZ2Normable (X : Type u) [MetricSpace X] : Prop :=
  ∃ (I : Type u) (n : AddGroupNorm (FinsetVec I)), Nonempty (X ≃ᵢ Z2NormedSpace I n)

/-- Definitional characterization of `IsZ2Normable`. -/
theorem isZ2Normable_def (X : Type u) [MetricSpace X] :
    IsZ2Normable X ↔
      ∃ (I : Type u) (n : AddGroupNorm (FinsetVec I)), Nonempty (X ≃ᵢ Z2NormedSpace I n) :=
  Iff.rfl

private lemma isometryEquivZ2NormedSpaceOfNormed {V : Type u}
    [NormedAddCommGroup V] [Module (ZMod 2) V] :
    ∃ (I : Type u) (n : AddGroupNorm (FinsetVec I)), Nonempty (V ≃ᵢ Z2NormedSpace I n) := by
  let b := Module.Basis.ofVectorSpace (ZMod 2) V
  let I : Type u := ↥(Module.Basis.ofVectorSpaceIndex (ZMod 2) V)
  let φ : V ≃ₗ[ZMod 2] FinsetVec I := b.repr.trans (FinsetVec.finsuppLinearEquiv I)
  let n : AddGroupNorm (FinsetVec I) :=
    { toFun := fun u ↦ ‖φ.symm u‖
      map_zero' := by simp
      add_le' := fun u v ↦ by simpa only [map_add] using norm_add_le (φ.symm u) (φ.symm v)
      neg' := fun u ↦ by simpa only [map_neg] using norm_neg (φ.symm u)
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        rw [norm_eq_zero] at hu
        simpa using congrArg φ hu }
  refine ⟨I, n, ⟨⟨⟨fun v ↦ ⟨φ v⟩, fun u ↦ φ.symm u.toFinsetVec,
    fun v ↦ by simp, fun u ↦ Z2NormedSpace.ext (by simp)⟩, Isometry.of_dist_eq fun v₁ v₂ ↦ ?_⟩⟩⟩
  change n (φ v₁ + φ v₂) = dist v₁ v₂
  change ‖φ.symm (φ v₁ + φ v₂)‖ = dist v₁ v₂
  have hv₂ : -v₂ = v₂ := (eq_neg_of_add_eq_zero_left (zmod2_add_self v₂)).symm
  rw [map_add, φ.symm_apply_apply, φ.symm_apply_apply, dist_eq_norm, sub_eq_add_neg, hv₂]

/-- A metric space $X$ is $\mathbb{Z}_2$-normable iff it is isometric to some normed
$\mathbb{Z}_2$-linear space. -/
theorem isZ2Normable_iff_exists_normedAddCommGroup (X : Type u) [MetricSpace X] :
    IsZ2Normable X ↔
      ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : Module (ZMod 2) V), Nonempty (X ≃ᵢ V) := by
  constructor
  · rintro ⟨I, n, ⟨e⟩⟩
    exact ⟨Z2NormedSpace I n, inferInstance, inferInstance, ⟨e⟩⟩
  · rintro ⟨V, _, _, ⟨e⟩⟩
    obtain ⟨I, n, ⟨eV⟩⟩ := isometryEquivZ2NormedSpaceOfNormed (V := V)
    exact ⟨I, n, ⟨e.trans eV⟩⟩

private lemma isZ2Normable_of_isometryEquiv {A : Type u} {B : Type v} [MetricSpace A]
    [MetricSpace B] (eAB : A ≃ᵢ B) (hB : IsZ2Normable B) : IsZ2Normable A := by
  rw [isZ2Normable_iff_exists_normedAddCommGroup] at hB ⊢
  obtain ⟨V, _, _, ⟨eBV⟩⟩ := hB
  let φ : A ≃ V := eAB.toEquiv.trans eBV.toEquiv
  let gA : AddCommGroup A := φ.addCommGroup
  let _ : AddCommGroup A := gA
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule (n := 2) fun a ↦ by
    rw [two_nsmul]
    change φ.symm (φ a + φ a) = φ.symm 0
    rw [zmod2_add_self (φ a)]
  let m : NormedAddCommGroup A :=
    { gA, ‹MetricSpace A› with
      norm := fun a ↦ ‖φ a‖
      dist_eq := fun x y ↦ by
        rw [← (eAB.trans eBV).dist_eq x y, dist_eq_norm_neg_add]
        have h1 : (eAB.trans eBV) x = φ x := rfl
        have h2 : (eAB.trans eBV) y = φ y := rfl
        rw [h1, h2]
        change ‖-φ x + φ y‖ = ‖φ (φ.symm (φ (φ.symm (-φ x)) + φ y))‖
        simp }
  exact ⟨A, m, inferInstance, ⟨⟨Equiv.refl A, Isometry.of_dist_eq fun _ _ ↦ rfl⟩⟩⟩

/-- Isometric equivalence preserves $\mathbb{Z}_2$-normability. -/
theorem isZ2Normable_congr {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) : IsZ2Normable X ↔ IsZ2Normable Y :=
  ⟨fun hX ↦ isZ2Normable_of_isometryEquiv e.symm hX, fun hY ↦ isZ2Normable_of_isometryEquiv e hY⟩

/-- Every $\mathbb{Z}_2$-normable metric space is nonempty. -/
theorem IsZ2Normable.nonempty {X : Type u} [MetricSpace X] (hX : IsZ2Normable X) : Nonempty X := by
  obtain ⟨I, n, ⟨e⟩⟩ := hX
  exact ⟨e.symm 0⟩

/-- Every $\mathbb{Z}_2$-normable metric space is $1$-homogeneous (witnessed by translations). -/
theorem IsZ2Normable.isHomogeneousOfDegree_one {X : Type u} [MetricSpace X] (hX : IsZ2Normable X) :
    IsHomogeneousOfDegree X 1 := by
  obtain ⟨I, n, ⟨e⟩⟩ := hX
  rw [isHomogeneousOfDegree_congr e, isHomogeneousOfDegree_one_iff]
  intro u v
  exact ⟨translationIsometryEquiv (v - u), by simp⟩

/-- Every Boolean metric space is $\mathbb{Z}_2$-normable. -/
theorem IsBooleanMetricSpace.isZ2Normable {X : Type u} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) : IsZ2Normable X := by
  rw [isZ2Normable_iff_exists_normedAddCommGroup]
  obtain ⟨a⟩ := hX.nonempty
  let _ := hX.autNormedAddCommGroup
  let _ := hX.autModule
  exact ⟨BooleanAut X, inferInstance, inferInstance,
    ⟨(BooleanAut.evalIsometryEquiv hX.isHomogeneousOfDegree_one
      (fun f g ↦ hX.isBooleanGroup.mul_comm f g) a).symm⟩⟩

/-- Every Boolean metric space is uniquely $1$-homogeneous. -/
theorem IsBooleanMetricSpace.isUniquelyHomogeneousOfDegree_one {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) : IsUniquelyHomogeneousOfDegree X 1 :=
  isUniquelyHomogeneousOfDegree_one_of_comm hX.isHomogeneousOfDegree_one
    (fun f g ↦ hX.isBooleanGroup.mul_comm f g)

/-- A metric space is Boolean iff it is $\mathbb{Z}_2$-normable and uniquely $1$-homogeneous. -/
theorem isBooleanMetricSpace_iff_isZ2Normable_and_isUniquelyHomogeneousOfDegree_one
    (X : Type u) [MetricSpace X] :
    IsBooleanMetricSpace X ↔ IsZ2Normable X ∧ IsUniquelyHomogeneousOfDegree X 1 := by
  refine ⟨fun hX ↦ ⟨hX.isZ2Normable, hX.isUniquelyHomogeneousOfDegree_one⟩, fun ⟨hzn, hu1⟩ ↦ ?_⟩
  rw [isZ2Normable_iff_exists_normedAddCommGroup] at hzn
  obtain ⟨V, _, _, ⟨e⟩⟩ := hzn
  rw [isBooleanMetricSpace_congr e]
  have hu1V : IsUniquelyHomogeneousOfDegree V 1 := (isUniquelyHomogeneousOfDegree_congr e).mp hu1
  refine ⟨⟨0⟩, ?_, ?_⟩
  · rw [isHomogeneousOfDegree_one_iff]
    intro u v
    exact ⟨translationIsometryEquiv (v - u), by simp⟩
  · intro F
    let T : V ≃ᵢ V := translationIsometryEquiv (F 0)
    obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu1V 0 (F 0)
    have hFT : F = T := (huniq F rfl).trans (huniq T (by simp [T])).symm
    rw [hFT]
    refine IsometryEquiv.ext fun v ↦ ?_
    rw [IsometryEquiv.mul_apply, IsometryEquiv.coe_one, id_eq]
    change v + F 0 + F 0 = v
    rw [add_assoc, zmod2_add_self (F 0), add_zero]

/-- A nonempty metric space is $1$-homogeneous and isosceles-free iff it is Boolean and
$2$-homogeneous. -/
theorem homogeneous_isoscelesFree_iff_isBooleanMetricSpace_and_isHomogeneousOfDegree_two
    (X : Type*) [MetricSpace X] [Nonempty X] :
    (IsHomogeneousOfDegree X 1 ∧ IsIsoscelesFree X) ↔
      IsBooleanMetricSpace X ∧ IsHomogeneousOfDegree X 2 := by
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨IsIsoscelesFree.isBooleanMetricSpace h1,
      (IsIsoscelesFree.isUltrahomogeneous h1).isHomogeneousOfDegree 2⟩
  · rintro ⟨hB, h2⟩
    have hu2 : IsUniquelyHomogeneousOfDegree X 2 :=
      (isUniquelyHomogeneousOfDegree_iff (by omega : 0 < 2)).mpr
        ⟨h2, hB.isUniquelyHomogeneousOfDegree_one⟩
    exact isUniquelyHomogeneousOfDegree_two_iff_isoscelesFree.mp hu2

/-- For $n \ge 2$, `Fin n → ZMod 2` equipped with the discrete metric has size $2^n$ and is
ultrahomogeneous and $\mathbb{Z}_2$-normable, yet not uniquely $1$-homogeneous. -/
theorem exists_discrete_two_pow_ultrahomogeneous_isZ2Normable_not_unique {n : ℕ} (hn : 2 ≤ n) :
    ∃ (X : Type) (m : NormedAddCommGroup X) (_ : Fintype X),
      Fintype.card X = 2 ^ n ∧
      @IsUltrahomogeneous X m.toMetricSpace.toPseudoMetricSpace ∧
      @IsZ2Normable X m.toMetricSpace ∧
      ¬ @IsUniquelyHomogeneousOfDegree X m.toMetricSpace.toPseudoMetricSpace 1 := by
  let m : NormedAddCommGroup (Fin n → ZMod 2) :=
    (discreteAddGroupNorm (Fin n → ZMod 2)).toNormedAddCommGroup
  let _ := m
  refine ⟨Fin n → ZMod 2, m, inferInstance, ?_, ?_, ?_, ?_⟩
  · simp [ZMod.card]
  · rw [isUltrahomogeneous_def]
    intro k _ A B f _ _
    classical
    let fSub : { x : Fin n → ZMod 2 | x ∈ A } ≃ { x : Fin n → ZMod 2 | x ∈ B } := f.toEquiv
    exact ⟨discreteIsometryEquiv fSub.extendSubtype,
      fun a ↦ Equiv.extendSubtype_apply_of_mem fSub a.1 a.2⟩
  · rw [isZ2Normable_iff_exists_normedAddCommGroup]
    exact ⟨Fin n → ZMod 2, m, inferInstance, ⟨IsometryEquiv.refl _⟩⟩
  · rw [isUniquelyHomogeneousOfDegree_one_iff]
    intro huniq
    let e₀ : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    let e₁ : Fin n → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
    have h0e0 : (0 : Fin n → ZMod 2) ≠ e₀ := fun h ↦ by
      simpa [e₀] using congrFun h ⟨0, by omega⟩
    have h0e1 : (0 : Fin n → ZMod 2) ≠ e₁ := fun h ↦ by
      simpa [e₁] using congrFun h ⟨1, by omega⟩
    have he01 : e₀ ≠ e₁ := fun h ↦ by
      have h0 := congrFun h ⟨0, by omega⟩; simp [e₀, e₁, Fin.ext_iff] at h0
    let sw := discreteIsometryEquiv (Equiv.swap e₀ e₁)
    obtain ⟨_, _, hu⟩ := huniq 0 0
    have hsw : sw = IsometryEquiv.refl _ :=
      (hu sw ((discreteIsometryEquiv_apply (Equiv.swap e₀ e₁) 0).trans
        (Equiv.swap_apply_of_ne_of_ne h0e0 h0e1))).trans
        (hu (IsometryEquiv.refl _) rfl).symm
    have hcon := DFunLike.congr_fun hsw e₀
    change discreteIsometryEquiv (Equiv.swap e₀ e₁) e₀ = e₀ at hcon
    rw [discreteIsometryEquiv_apply, Equiv.swap_apply_left] at hcon
    exact he01 hcon.symm

end Papers.arxiv_2305_03163
