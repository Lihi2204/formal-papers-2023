module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Bilal Moustaid, Mohamed Laghdir,
   Issam Dali, Ahmed Rikouane, "Sequential Henig proper optimality conditions for multiobjective
   fractional programming problems via sequential proper subdifferential calculus",
   arXiv:2302.10297, https://arxiv.org/abs/2302.10297. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Cone Orders, Extended Vector Spaces, and Henig Subdifferential Scalarization

Foundational cone-order, extended-codomain (`WithTop Z`), Henig proper efficiency, and Henig
subdifferential scalarization results from Section 2 of Moustaid, Laghdir, Dali, and Rikouane
(`arXiv:2302.10297v1`).

## Main declarations

* Cones and orders on a real topological vector space `Z`: `IsPointedCone`, `IsNontrivialCone`,
  `dualCone`, `strictDualCone`, `coneLe`, `coneStrictLt`.
* Extended codomain `WithTop Z`: `extConeSmul`, `extConeLe`, `extConeStrictLt`, `vecDom`,
  `vecEpigraph`, `IsVecProper`, `IsConeEpiClosed`, `vecScalarize`, `IsStrictStarConeLsc`,
  `IsConeConvex`, `IsConeMonotone`, `vecComp`, `vecIndicator`, `isConeConvex_vecComp`,
  `vecScalarize_vecIndicator`, `isConeConvex_vecIndicator`.
* Henig efficiency and subdifferential (`\label{der}`): `IsHenigProperlyEfficient`,
  `henigEfficientSet`, `henigSubdifferential`,
  `mem_henigEfficientSet_univ_iff_zero_mem_henigSubdifferential`,
  `isHenigProperlyEfficient_iff_zero_mem_henigSubdifferential_add_vecIndicator`.
* Scalarization (`\label{scalarization}`): `henigSubdifferential_eq_biUnion_strictDualCone`.

## Source correspondence

Read against `Sequential_Henig_proper_optimality_conditions__1_.tex`
(`arXiv:2302.10297v1`):
* Section 2 preliminaries (lines 149–183): cone orders, `WithTop Z` operations, and composition
  convexity (`isConeConvex_vecComp`).
* Definition 1 (`\label{der}`, lines 187–198) and vector indicator (lines 211–222):
  `IsHenigProperlyEfficient`, `henigEfficientSet`, `henigSubdifferential`, and optimality bridges.
* Theorem 4 (`\label{scalarization}`, lines 255–258):
  `henigSubdifferential_eq_biUnion_strictDualCone`.
-/

namespace Papers.arxiv_2302_10297

open Set Topology Filter

public section

universe u v w

/-! ### Cones and cone-induced orders -/

section ConeOrders

variable {Z : Type w} [AddCommGroup Z] [Module ℝ Z]

/-- A pointed cone `K : PointedCone ℝ Z` is *pointed* (salient) if `K ∩ (-K) = {0}`. -/
def IsPointedCone (K : PointedCone ℝ Z) : Prop :=
  ∀ z ∈ K, -z ∈ K → z = 0

/-- Characterization of `IsPointedCone`. -/
@[simp]
theorem isPointedCone_iff (K : PointedCone ℝ Z) :
    IsPointedCone K ↔ ∀ z ∈ K, -z ∈ K → z = 0 := by
  unfold IsPointedCone; exact Iff.rfl

/-- A pointed cone `K : PointedCone ℝ Z` is *nontrivial* if it contains a nonzero element. -/
def IsNontrivialCone (K : PointedCone ℝ Z) : Prop :=
  ∃ z ∈ K, z ≠ 0

/-- Characterization of `IsNontrivialCone`. -/
@[simp]
theorem isNontrivialCone_iff (K : PointedCone ℝ Z) :
    IsNontrivialCone K ↔ ∃ z ∈ K, z ≠ 0 := by
  unfold IsNontrivialCone; exact Iff.rfl

/-- The weak cone order `z₁ ≤_K z₂` defined by `z₂ - z₁ ∈ K`. -/
def coneLe (K : PointedCone ℝ Z) (z₁ z₂ : Z) : Prop :=
  z₂ - z₁ ∈ K

/-- Characterization of `coneLe`. -/
@[simp]
theorem coneLe_iff (K : PointedCone ℝ Z) (z₁ z₂ : Z) :
    coneLe K z₁ z₂ ↔ z₂ - z₁ ∈ K := by
  unfold coneLe; exact Iff.rfl

/-- The strict cone order `z₁ ⪇_K z₂` defined by `z₂ - z₁ ∈ K \ {0}`. -/
def coneStrictLt (K : PointedCone ℝ Z) (z₁ z₂ : Z) : Prop :=
  z₂ - z₁ ∈ K ∧ z₂ - z₁ ≠ 0

/-- Characterization of `coneStrictLt`. -/
@[simp]
theorem coneStrictLt_iff (K : PointedCone ℝ Z) (z₁ z₂ : Z) :
    coneStrictLt K z₁ z₂ ↔ z₂ - z₁ ∈ K ∧ z₂ - z₁ ≠ 0 := by
  unfold coneStrictLt; exact Iff.rfl

/-- Reflexivity of `coneLe K`. -/
theorem coneLe_refl (K : PointedCone ℝ Z) (z : Z) : coneLe K z z := by simp

/-- Transitivity of `coneLe K`. -/
theorem coneLe_trans {K : PointedCone ℝ Z} {z₁ z₂ z₃ : Z}
    (h₁₂ : coneLe K z₁ z₂) (h₂₃ : coneLe K z₂ z₃) : coneLe K z₁ z₃ := by
  rw [coneLe_iff] at h₁₂ h₂₃ ⊢
  have hsum : z₃ - z₁ = (z₂ - z₁) + (z₃ - z₂) := by abel
  rw [hsum]
  exact K.add_mem h₁₂ h₂₃

/-- Antisymmetry of `coneLe K` when `K` is pointed. -/
theorem coneLe_antisymm {K : PointedCone ℝ Z} (hK : IsPointedCone K) {z₁ z₂ : Z}
    (h₁₂ : coneLe K z₁ z₂) (h₂₁ : coneLe K z₂ z₁) : z₁ = z₂ := by
  rw [coneLe_iff] at h₁₂ h₂₁
  have hneg : -(z₂ - z₁) ∈ K := by simpa [neg_sub] using h₂₁
  exact (sub_eq_zero.mp (hK (z₂ - z₁) h₁₂ hneg)).symm

/-- Additivity of `coneLe K`. -/
theorem coneLe_add {K : PointedCone ℝ Z} {z₁ z₂ w₁ w₂ : Z}
    (hz : coneLe K z₁ z₂) (hw : coneLe K w₁ w₂) : coneLe K (z₁ + w₁) (z₂ + w₂) := by
  rw [coneLe_iff] at hz hw ⊢
  have hsum : z₂ + w₂ - (z₁ + w₁) = (z₂ - z₁) + (w₂ - w₁) := by abel
  rw [hsum]
  exact K.add_mem hz hw

/-- Nonnegative scalar compatibility of `coneLe K`. -/
theorem coneLe_smul {K : PointedCone ℝ Z} {c : ℝ} (hc : 0 ≤ c) {z₁ z₂ : Z}
    (hz : coneLe K z₁ z₂) : coneLe K (c • z₁) (c • z₂) := by
  rw [coneLe_iff] at hz ⊢
  rw [← smul_sub]
  exact K.smul_mem hc hz

/-- Equivalence between `coneStrictLt K z₁ z₂` and `coneLe K z₁ z₂ ∧ z₁ ≠ z₂`. -/
theorem coneStrictLt_iff_coneLe_and_ne (K : PointedCone ℝ Z) (z₁ z₂ : Z) :
    coneStrictLt K z₁ z₂ ↔ coneLe K z₁ z₂ ∧ z₁ ≠ z₂ := by
  simp [sub_eq_zero, ne_comm]

/-- A strict cone inequality implies the weak cone inequality. -/
theorem coneLe_of_coneStrictLt {K : PointedCone ℝ Z} {z₁ z₂ : Z}
    (h : coneStrictLt K z₁ z₂) : coneLe K z₁ z₂ :=
  h.1

/-- Irreflexivity of `coneStrictLt K`. -/
theorem coneStrictLt_irrefl (K : PointedCone ℝ Z) (z : Z) : ¬ coneStrictLt K z z := by simp

end ConeOrders

section DualCones

variable {Z : Type w} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

/-- The dual (polar) cone `K* = {z* ∈ Z* : ∀ z ∈ K, 0 ≤ z* z}`. -/
def dualCone (K : PointedCone ℝ Z) : Set (StrongDual ℝ Z) :=
  {zStar | ∀ z ∈ K, 0 ≤ zStar z}

/-- Unfolding lemma for `dualCone`. -/
theorem dualCone_def (K : PointedCone ℝ Z) :
    dualCone K = {zStar | ∀ z ∈ K, 0 ≤ zStar z} := by
  unfold dualCone; rfl

/-- Membership characterization for `dualCone`. -/
@[simp]
theorem mem_dualCone_iff {K : PointedCone ℝ Z} {zStar : StrongDual ℝ Z} :
    zStar ∈ dualCone K ↔ ∀ z ∈ K, 0 ≤ zStar z := by
  unfold dualCone; exact Iff.rfl

/-- The strict dual cone `(K*)° = {z* ∈ Z* : ∀ z ∈ K, z ≠ 0 → 0 < z* z}`. -/
def strictDualCone (K : PointedCone ℝ Z) : Set (StrongDual ℝ Z) :=
  {zStar | ∀ z ∈ K, z ≠ 0 → 0 < zStar z}

/-- Unfolding lemma for `strictDualCone`. -/
theorem strictDualCone_def (K : PointedCone ℝ Z) :
    strictDualCone K = {zStar | ∀ z ∈ K, z ≠ 0 → 0 < zStar z} := by
  unfold strictDualCone; rfl

/-- Membership characterization for `strictDualCone`. -/
@[simp]
theorem mem_strictDualCone_iff {K : PointedCone ℝ Z} {zStar : StrongDual ℝ Z} :
    zStar ∈ strictDualCone K ↔ ∀ z ∈ K, z ≠ 0 → 0 < zStar z := by
  unfold strictDualCone; exact Iff.rfl

/-- Every functional in `strictDualCone K` belongs to `dualCone K`. -/
theorem strictDualCone_subset_dualCone (K : PointedCone ℝ Z) :
    strictDualCone K ⊆ dualCone K := by
  intro zStar hzStar z hz
  by_cases hz0 : z = 0
  · subst hz0; simp
  · exact le_of_lt (hzStar z hz hz0)

end DualCones

/-! ### Extended vector space `WithTop Z` and cone convexity -/

section ExtendedPure

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The effective domain `dom f = {x ∈ X : f x ≠ ⊤}` of `f : X → WithTop Z`. -/
def vecDom (f : X → WithTop Z) : Set X :=
  {x | f x ≠ ⊤}

/-- Unfolding lemma for `vecDom`. -/
theorem vecDom_def (f : X → WithTop Z) : vecDom f = {x | f x ≠ ⊤} := by
  unfold vecDom; rfl

/-- Membership characterization for `vecDom`. -/
@[simp]
theorem mem_vecDom_iff {f : X → WithTop Z} {x : X} : x ∈ vecDom f ↔ f x ≠ ⊤ := by
  unfold vecDom; exact Iff.rfl

/-- Properness of `f : X → WithTop Z`: `dom f ≠ ∅`. -/
def IsVecProper (f : X → WithTop Z) : Prop :=
  (vecDom f).Nonempty

/-- Characterization of `IsVecProper`. -/
@[simp]
theorem isVecProper_iff (f : X → WithTop Z) : IsVecProper f ↔ (vecDom f).Nonempty := by
  unfold IsVecProper; exact Iff.rfl

/-- Composition `g ∘ h : X → WithTop Z` sending `x ∉ dom h` to `⊤`. -/
def vecComp (g : Y → WithTop Z) (h : X → WithTop Y) (x : X) : WithTop Z :=
  match h x with
  | ⊤ => ⊤
  | (y : Y) => g y

/-- Evaluation of `vecComp g h` when `h x = (y : WithTop Y)`. -/
@[simp]
theorem vecComp_apply_coe (g : Y → WithTop Z) (h : X → WithTop Y) {x : X} {y : Y}
    (hx : h x = (y : WithTop Y)) : vecComp g h x = g y := by
  unfold vecComp; simp [hx]

/-- Evaluation of `vecComp g h` when `h x = ⊤`. -/
@[simp]
theorem vecComp_apply_top (g : Y → WithTop Z) (h : X → WithTop Y) {x : X}
    (hx : h x = ⊤) : vecComp g h x = ⊤ := by
  unfold vecComp; simp [hx]

/-- The vector indicator mapping `δ^v_C : X → WithTop Z` (`0` on `C` and `⊤` outside `C`). -/
noncomputable def vecIndicator [Zero Z] (C : Set X) (x : X) : WithTop Z := by
  classical exact if x ∈ C then (0 : Z) else ⊤

/-- Unfolding lemma for `vecIndicator`. -/
theorem vecIndicator_def [Zero Z] (C : Set X) (x : X) :
    vecIndicator C x = @ite (WithTop Z) (x ∈ C) (Classical.propDecidable _) (0 : Z) ⊤ := by
  unfold vecIndicator; rfl

/-- Evaluation of `vecIndicator C` on `x ∈ C`. -/
@[simp]
theorem vecIndicator_of_mem [Zero Z] {C : Set X} {x : X} (hx : x ∈ C) :
    (vecIndicator C x : WithTop Z) = (0 : Z) := by
  rw [vecIndicator_def]; exact ite_eq_left hx

/-- Evaluation of `vecIndicator C` on `x ∉ C`. -/
@[simp]
theorem vecIndicator_of_notMem [Zero Z] {C : Set X} {x : X} (hx : x ∉ C) :
    (vecIndicator C x : WithTop Z) = ⊤ := by
  rw [vecIndicator_def]; exact ite_eq_right hx

end ExtendedPure

section ExtendedAlgebraic

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [AddCommGroup Z] [Module ℝ Z]

/-- Scalar multiplication on `WithTop Z` extending `c • w` by `extConeSmul c ⊤ = ⊤`
(so `0 • (+∞_Z) = +∞_Z`, matching paper line 161). -/
def extConeSmul (c : ℝ) (z : WithTop Z) : WithTop Z :=
  match z with
  | ⊤ => ⊤
  | (w : Z) => ((c • w : Z) : WithTop Z)

/-- `extConeSmul c ⊤ = ⊤`. -/
@[simp]
theorem extConeSmul_top (c : ℝ) : extConeSmul c (⊤ : WithTop Z) = ⊤ := by
  unfold extConeSmul; rfl

/-- `extConeSmul c (w : WithTop Z) = ((c • w : Z) : WithTop Z)`. -/
@[simp]
theorem extConeSmul_coe (c : ℝ) (w : Z) :
    extConeSmul c (w : WithTop Z) = ((c • w : Z) : WithTop Z) := by
  unfold extConeSmul; rfl

/-- Scalar multiplication by `1` on `WithTop Z` is the identity. -/
@[simp]
theorem extConeSmul_one (z : WithTop Z) : extConeSmul 1 z = z := by
  cases z <;> simp

/-- Distributivity of `extConeSmul` over addition on `WithTop Z`. -/
theorem extConeSmul_add (c : ℝ) (z₁ z₂ : WithTop Z) :
    extConeSmul c (z₁ + z₂) = extConeSmul c z₁ + extConeSmul c z₂ := by
  cases z₁ <;> cases z₂ <;> simp [← WithTop.coe_add, smul_add]

/-- The weak cone order on `WithTop Z`, with `⊤` as top element. -/
def extConeLe (K : PointedCone ℝ Z) (z₁ z₂ : WithTop Z) : Prop :=
  z₂ = ⊤ ∨ ∃ w₁ w₂ : Z, z₁ = (w₁ : WithTop Z) ∧ z₂ = (w₂ : WithTop Z) ∧ coneLe K w₁ w₂

/-- Unfolding lemma for `extConeLe`. -/
theorem extConeLe_def (K : PointedCone ℝ Z) (z₁ z₂ : WithTop Z) :
    extConeLe K z₁ z₂ ↔
      z₂ = ⊤ ∨ ∃ w₁ w₂ : Z, z₁ = (w₁ : WithTop Z) ∧ z₂ = (w₂ : WithTop Z) ∧ coneLe K w₁ w₂ := by
  unfold extConeLe; exact Iff.rfl

/-- Every element of `WithTop Z` is `extConeLe K`-below `⊤`. -/
@[simp]
theorem extConeLe_top (K : PointedCone ℝ Z) (z : WithTop Z) : extConeLe K z ⊤ := by
  unfold extConeLe; exact Or.inl rfl

/-- Only `⊤` lies `extConeLe K`-above `⊤`. -/
@[simp]
theorem top_extConeLe_iff (K : PointedCone ℝ Z) (z : WithTop Z) :
    extConeLe K ⊤ z ↔ z = ⊤ := by
  unfold extConeLe; cases z <;> simp

/-- On finite elements of `WithTop Z`, `extConeLe K` coincides with `coneLe K`. -/
@[simp]
theorem coe_extConeLe_coe_iff (K : PointedCone ℝ Z) (w₁ w₂ : Z) :
    extConeLe K (w₁ : WithTop Z) (w₂ : WithTop Z) ↔ coneLe K w₁ w₂ := by
  unfold extConeLe; simp

/-- Reflexivity of `extConeLe K`. -/
@[simp]
theorem extConeLe_refl (K : PointedCone ℝ Z) (z : WithTop Z) : extConeLe K z z := by
  cases z <;> simp

/-- Transitivity of `extConeLe K`. -/
theorem extConeLe_trans {K : PointedCone ℝ Z} {z₁ z₂ z₃ : WithTop Z}
    (h₁₂ : extConeLe K z₁ z₂) (h₂₃ : extConeLe K z₂ z₃) : extConeLe K z₁ z₃ := by
  cases z₃ with
  | top => exact extConeLe_top K z₁
  | coe w₃ =>
    cases z₂ with
    | top => simp at h₂₃
    | coe w₂ =>
      cases z₁ with
      | top => simp at h₁₂
      | coe w₁ =>
        rw [coe_extConeLe_coe_iff] at h₁₂ h₂₃ ⊢
        exact coneLe_trans h₁₂ h₂₃

/-- Additivity of `extConeLe K` on `WithTop Z`. -/
theorem extConeLe_add {K : PointedCone ℝ Z} {z₁ z₂ w₁ w₂ : WithTop Z}
    (hz : extConeLe K z₁ z₂) (hw : extConeLe K w₁ w₂) :
    extConeLe K (z₁ + w₁) (z₂ + w₂) := by
  cases z₂ with
  | top => simp
  | coe a₂ =>
    cases w₂ with
    | top => simp
    | coe b₂ =>
      cases z₁ with
      | top => simp at hz
      | coe a₁ =>
        cases w₁ with
        | top => simp at hw
        | coe b₁ =>
          rw [coe_extConeLe_coe_iff] at hz hw
          simpa [← WithTop.coe_add] using coneLe_add hz hw

/-- Nonnegative scalar compatibility of `extConeLe K` on `WithTop Z`. -/
theorem extConeLe_extConeSmul {K : PointedCone ℝ Z} {c : ℝ} (hc : 0 ≤ c)
    {z₁ z₂ : WithTop Z} (hz : extConeLe K z₁ z₂) :
    extConeLe K (extConeSmul c z₁) (extConeSmul c z₂) := by
  cases z₂ with
  | top => simp
  | coe w₂ =>
    cases z₁ with
    | top => simp at hz
    | coe w₁ =>
      rw [coe_extConeLe_coe_iff] at hz
      simpa using coneLe_smul hc hz

/-- The strict cone order on `WithTop Z`. -/
def extConeStrictLt (K : PointedCone ℝ Z) (z₁ z₂ : WithTop Z) : Prop :=
  ∃ w₁ : Z, z₁ = (w₁ : WithTop Z) ∧
    (z₂ = ⊤ ∨ ∃ w₂ : Z, z₂ = (w₂ : WithTop Z) ∧ coneStrictLt K w₁ w₂)

/-- `⊤` is never `extConeStrictLt K`-below any element. -/
@[simp]
theorem not_top_extConeStrictLt (K : PointedCone ℝ Z) (z : WithTop Z) :
    ¬ extConeStrictLt K ⊤ z := by
  unfold extConeStrictLt; rintro ⟨w₁, h, _⟩; cases h

/-- Every finite element is `extConeStrictLt K`-below `⊤`. -/
@[simp]
theorem coe_extConeStrictLt_top (K : PointedCone ℝ Z) (w : Z) :
    extConeStrictLt K (w : WithTop Z) ⊤ := by
  unfold extConeStrictLt; exact ⟨w, rfl, Or.inl rfl⟩

/-- On finite elements of `WithTop Z`, `extConeStrictLt K` coincides with `coneStrictLt K`. -/
@[simp]
theorem coe_extConeStrictLt_coe_iff (K : PointedCone ℝ Z) (w₁ w₂ : Z) :
    extConeStrictLt K (w₁ : WithTop Z) (w₂ : WithTop Z) ↔ coneStrictLt K w₁ w₂ := by
  unfold extConeStrictLt; simp

/-- The `K`-epigraph `epi f = {(x, z) ∈ X × Z : f x ≤_K z}` of `f : X → WithTop Z`. -/
def vecEpigraph (K : PointedCone ℝ Z) (f : X → WithTop Z) : Set (X × Z) :=
  {p | ∃ y : Z, f p.1 = (y : WithTop Z) ∧ coneLe K y p.2}

/-- Membership characterization for `vecEpigraph`. -/
@[simp]
theorem mem_vecEpigraph_iff {K : PointedCone ℝ Z} {f : X → WithTop Z} {p : X × Z} :
    p ∈ vecEpigraph K f ↔ ∃ y : Z, f p.1 = (y : WithTop Z) ∧ coneLe K y p.2 := by
  unfold vecEpigraph; exact Iff.rfl

/-- `K`-epi-closedness of `f : X → WithTop Z`: `vecEpigraph K f` is closed in `X × Z`. -/
def IsConeEpiClosed [TopologicalSpace X] [TopologicalSpace Z]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) : Prop :=
  IsClosed (vecEpigraph K f)

/-- Characterization of `IsConeEpiClosed`. -/
@[simp]
theorem isConeEpiClosed_iff [TopologicalSpace X] [TopologicalSpace Z]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) :
    IsConeEpiClosed K f ↔ IsClosed (vecEpigraph K f) := by
  unfold IsConeEpiClosed; exact Iff.rfl

/-- Scalarization `z* ∘ f : X → EReal` sending `x ∉ dom f` to `⊤`. -/
noncomputable def vecScalarize [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f : X → WithTop Z) (x : X) : EReal :=
  match f x with
  | ⊤ => ⊤
  | (y : Z) => (zStar y : EReal)

/-- Evaluation of `vecScalarize` at a finite value `f x = (y : WithTop Z)`. -/
@[simp]
theorem vecScalarize_apply_coe [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f : X → WithTop Z) {x : X} {y : Z} (h : f x = (y : WithTop Z)) :
    vecScalarize zStar f x = (zStar y : EReal) := by
  unfold vecScalarize; simp [h]

/-- Evaluation of `vecScalarize` at `f x = ⊤`. -/
@[simp]
theorem vecScalarize_apply_top [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f : X → WithTop Z) {x : X} (h : f x = ⊤) :
    vecScalarize zStar f x = ⊤ := by
  unfold vecScalarize; simp [h]

/-- `vecScalarize zStar f` never takes the value `⊥`. -/
@[simp]
theorem vecScalarize_ne_bot [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f : X → WithTop Z) (x : X) :
    vecScalarize zStar f x ≠ ⊥ := by
  unfold vecScalarize; cases f x <;> simp

/-- `vecScalarize zStar f x = ⊤` if and only if `f x = ⊤`. -/
@[simp]
theorem vecScalarize_eq_top_iff [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (f : X → WithTop Z) (x : X) :
    vecScalarize zStar f x = ⊤ ↔ f x = ⊤ := by
  unfold vecScalarize; cases f x <;> simp

/-- Strict star `K`-lower semicontinuity of `f : X → WithTop Z`: `vecScalarize zStar f` is
lower semicontinuous for every `zStar ∈ strictDualCone K`. -/
def IsStrictStarConeLsc [TopologicalSpace X] [TopologicalSpace Z]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) : Prop :=
  ∀ zStar ∈ strictDualCone K, LowerSemicontinuous (vecScalarize zStar f)

/-- Characterization of `IsStrictStarConeLsc`. -/
@[simp]
theorem isStrictStarConeLsc_iff [TopologicalSpace X] [TopologicalSpace Z]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) :
    IsStrictStarConeLsc K f ↔
      ∀ zStar ∈ strictDualCone K, LowerSemicontinuous (vecScalarize zStar f) := by
  unfold IsStrictStarConeLsc; exact Iff.rfl

/-- `K`-convexity of `f : X → WithTop Z`. -/
def IsConeConvex [AddCommGroup X] [Module ℝ X]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    extConeLe K (f (a • x₁ + b • x₂)) (extConeSmul a (f x₁) + extConeSmul b (f x₂))

/-- Characterization of `IsConeConvex`. -/
@[simp]
theorem isConeConvex_iff [AddCommGroup X] [Module ℝ X]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) :
    IsConeConvex K f ↔
      ∀ ⦃x₁ x₂ : X⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        extConeLe K (f (a • x₁ + b • x₂)) (extConeSmul a (f x₁) + extConeSmul b (f x₂)) := by
  unfold IsConeConvex; exact Iff.rfl

/-- `(KY, KZ)`-monotonicity (nondecreasingness) of `g : Y → WithTop Z`. -/
def IsConeMonotone [AddCommGroup Y] [Module ℝ Y]
    (KY : PointedCone ℝ Y) (KZ : PointedCone ℝ Z) (g : Y → WithTop Z) : Prop :=
  ∀ ⦃y₁ y₂ : Y⦄, coneLe KY y₁ y₂ → extConeLe KZ (g y₁) (g y₂)

/-- Characterization of `IsConeMonotone`. -/
@[simp]
theorem isConeMonotone_iff [AddCommGroup Y] [Module ℝ Y]
    (KY : PointedCone ℝ Y) (KZ : PointedCone ℝ Z) (g : Y → WithTop Z) :
    IsConeMonotone KY KZ g ↔ ∀ ⦃y₁ y₂ : Y⦄, coneLe KY y₁ y₂ → extConeLe KZ (g y₁) (g y₂) := by
  unfold IsConeMonotone; exact Iff.rfl

/-- Composition of a `KZ`-convex, `(KY, KZ)`-nondecreasing mapping `g` with a `KY`-convex
mapping `h` is `KZ`-convex (paper line 182). -/
theorem isConeConvex_vecComp [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {KY : PointedCone ℝ Y} {KZ : PointedCone ℝ Z}
    {g : Y → WithTop Z} {h : X → WithTop Y}
    (hg : IsConeConvex KZ g) (hg_mono : IsConeMonotone KY KZ g) (hh : IsConeConvex KY h) :
    IsConeConvex KZ (vecComp g h) := by
  intro x₁ x₂ a b ha hb hab
  cases hx₁ : h x₁ with
  | top => simp [hx₁]
  | coe y₁ =>
    cases hx₂ : h x₂ with
    | top => simp [hx₂]
    | coe y₂ =>
      have hhcomb := hh (x₁ := x₁) (x₂ := x₂) ha hb hab
      rw [hx₁, hx₂, extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add] at hhcomb
      cases hy : h (a • x₁ + b • x₂) with
      | top => simp [hy] at hhcomb
      | coe y =>
        rw [hy, coe_extConeLe_coe_iff] at hhcomb
        rw [vecComp_apply_coe g h hy, vecComp_apply_coe g h hx₁, vecComp_apply_coe g h hx₂]
        exact extConeLe_trans (hg_mono hhcomb) (hg (x₁ := y₁) (x₂ := y₂) ha hb hab)

/-- Scalarization of the vector indicator equals `TauCeti.erealIndicator`. -/
theorem vecScalarize_vecIndicator [TopologicalSpace Z]
    (zStar : StrongDual ℝ Z) (C : Set X) :
    vecScalarize zStar (vecIndicator C : X → WithTop Z) = TauCeti.erealIndicator C := by
  funext x
  classical
  by_cases hx : x ∈ C <;> simp [hx]

/-- The vector indicator of a convex set is `K`-convex. -/
theorem isConeConvex_vecIndicator [AddCommGroup X] [Module ℝ X]
    (K : PointedCone ℝ Z) {C : Set X} (hC : Convex ℝ C) :
    IsConeConvex K (vecIndicator C : X → WithTop Z) := by
  intro x₁ x₂ a b ha hb hab
  classical
  by_cases hx₁ : x₁ ∈ C
  · by_cases hx₂ : x₂ ∈ C
    · have hcomb : a • x₁ + b • x₂ ∈ C := hC hx₁ hx₂ ha hb hab
      simp only [hx₁, hx₂, hcomb, vecIndicator_of_mem]
      change extConeLe K ((0 : Z) : WithTop Z)
        (extConeSmul a ((0 : Z) : WithTop Z) + extConeSmul b ((0 : Z) : WithTop Z))
      rw [extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add, coe_extConeLe_coe_iff]
      simp
    · simp [hx₂]
  · simp [hx₁]

end ExtendedAlgebraic

/-! ### Henig proper efficiency and Henig proper subdifferential (Definition 1) -/

section HenigEfficiency

variable {X : Type u} {Z : Type w}
variable [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

/-- Definition 1 (`\label{der}`, lines 187–190): `xBar ∈ C` is a *Henig properly efficient
solution* of `min_{x ∈ C} f(x)` if there exists a proper pointed cone `KHat ≠ Set.univ` with
`K \ {0} ⊆ interior KHat` such that no `x ∈ C` satisfies `f x ⪇_{KHat} f xBar`. -/
def IsHenigProperlyEfficient (K : PointedCone ℝ Z) (f : X → WithTop Z)
    (C : Set X) (xBar : X) : Prop :=
  xBar ∈ C ∧ ∃ KHat : PointedCone ℝ Z,
    (KHat : Set Z) ≠ Set.univ ∧
    (∀ z ∈ K, z ≠ 0 → z ∈ interior (KHat : Set Z)) ∧
    ∀ x ∈ C, ¬ extConeStrictLt KHat (f x) (f xBar)

/-- Characterization of `IsHenigProperlyEfficient`. -/
@[simp]
theorem isHenigProperlyEfficient_iff (K : PointedCone ℝ Z) (f : X → WithTop Z)
    (C : Set X) (xBar : X) :
    IsHenigProperlyEfficient K f C xBar ↔
      xBar ∈ C ∧ ∃ KHat : PointedCone ℝ Z,
        (KHat : Set Z) ≠ Set.univ ∧
        (∀ z ∈ K, z ≠ 0 → z ∈ interior (KHat : Set Z)) ∧
        ∀ x ∈ C, ¬ extConeStrictLt KHat (f x) (f xBar) := by
  unfold IsHenigProperlyEfficient; exact Iff.rfl

/-- The set `E^p(f, C)` of Henig properly efficient solutions of `min_{x ∈ C} f(x)`. -/
def henigEfficientSet (K : PointedCone ℝ Z) (f : X → WithTop Z) (C : Set X) : Set X :=
  {xBar | IsHenigProperlyEfficient K f C xBar}

/-- Membership characterization for `henigEfficientSet`. -/
@[simp]
theorem mem_henigEfficientSet_iff {K : PointedCone ℝ Z} {f : X → WithTop Z}
    {C : Set X} {xBar : X} :
    xBar ∈ henigEfficientSet K f C ↔ IsHenigProperlyEfficient K f C xBar := by
  unfold henigEfficientSet; exact Iff.rfl

/-- The Henig proper subdifferential `∂^p f(xBar)` (lines 191–195): continuous linear
operators `A : X →L[ℝ] Z` for which there exists a cone `KHat ≠ Set.univ` with
`K \ {0} ⊆ interior KHat` such that no `x ∈ dom f` satisfies
`f x - f xBar ⪇_{KHat} A (x - xBar)`. -/
def henigSubdifferential [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (K : PointedCone ℝ Z) (f : X → WithTop Z) (xBar : X) :
    Set (X →L[ℝ] Z) :=
  {A | xBar ∈ vecDom f ∧ ∃ KHat : PointedCone ℝ Z,
    (KHat : Set Z) ≠ Set.univ ∧
    (∀ z ∈ K, z ≠ 0 → z ∈ interior (KHat : Set Z)) ∧
    ∀ x ∈ vecDom f, ∀ y fxBar : Z,
      f x = (y : WithTop Z) → f xBar = (fxBar : WithTop Z) →
        ¬ coneStrictLt KHat (y - fxBar) (A (x - xBar))}

/-- Membership characterization for `henigSubdifferential`. -/
@[simp]
theorem mem_henigSubdifferential_iff [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {K : PointedCone ℝ Z} {f : X → WithTop Z} {xBar : X} {A : X →L[ℝ] Z} :
    A ∈ henigSubdifferential K f xBar ↔
      xBar ∈ vecDom f ∧ ∃ KHat : PointedCone ℝ Z,
        (KHat : Set Z) ≠ Set.univ ∧
        (∀ z ∈ K, z ≠ 0 → z ∈ interior (KHat : Set Z)) ∧
        ∀ x ∈ vecDom f, ∀ y fxBar : Z,
          f x = (y : WithTop Z) → f xBar = (fxBar : WithTop Z) →
            ¬ coneStrictLt KHat (y - fxBar) (A (x - xBar)) := by
  unfold henigSubdifferential; exact Iff.rfl

/-- Unconstrained Henig efficiency characterization (paper lines 196–198):
for `xBar ∈ vecDom f`, `xBar ∈ E^p(f, X)` iff `0 ∈ ∂^p f(xBar)`. -/
theorem mem_henigEfficientSet_univ_iff_zero_mem_henigSubdifferential
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {K : PointedCone ℝ Z} {f : X → WithTop Z} {xBar : X} (hxBar : xBar ∈ vecDom f) :
    xBar ∈ henigEfficientSet K f Set.univ ↔ (0 : X →L[ℝ] Z) ∈ henigSubdifferential K f xBar := by
  obtain ⟨fxBar, hfxBar⟩ := WithTop.ne_top_iff_exists.mp hxBar
  replace hfxBar := hfxBar.symm
  simp only [mem_henigEfficientSet_iff, isHenigProperlyEfficient_iff, mem_univ, true_and,
    mem_henigSubdifferential_iff, hxBar, zero_apply, coneStrictLt_iff, zero_sub, neg_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨KHat, hUniv, hInt, hMin⟩
    refine ⟨KHat, hUniv, hInt, fun x _ y fxBar' hxy hfxBar' hlt ↦ ?_⟩
    rw [hfxBar] at hfxBar'
    cases hfxBar'
    exact hMin x trivial (by simp [extConeStrictLt, hxy, hfxBar, hlt])
  · rintro ⟨KHat, hUniv, hInt, hSub⟩
    refine ⟨KHat, hUniv, hInt, fun x _ hlt ↦ ?_⟩
    obtain ⟨y, hxy, htop | ⟨fxBar', hcoe, hcone⟩⟩ := hlt
    · rw [hfxBar] at htop; cases htop
    · rw [hfxBar] at hcoe; cases hcoe
      exact hSub x (by simp [hxy]) y fxBar hxy hfxBar hcone

/-- Constrained Henig efficiency characterization via the vector indicator:
for `xBar ∈ C ∩ vecDom f`, `xBar` is Henig properly efficient for `f` on `C` iff
`0 ∈ ∂^p (f + δ^v_C)(xBar)`. -/
theorem isHenigProperlyEfficient_iff_zero_mem_henigSubdifferential_add_vecIndicator
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {K : PointedCone ℝ Z} {f : X → WithTop Z} {C : Set X} {xBar : X}
    (hxBar : xBar ∈ C ∩ vecDom f) :
    IsHenigProperlyEfficient K f C xBar ↔
      (0 : X →L[ℝ] Z) ∈ henigSubdifferential K (fun x ↦ f x + vecIndicator C x) xBar := by
  obtain ⟨hxBarC, hxBarDom⟩ := hxBar
  obtain ⟨fxBar, hfxBar⟩ := WithTop.ne_top_iff_exists.mp hxBarDom
  replace hfxBar := hfxBar.symm
  have hgBar : (fun x ↦ f x + vecIndicator C x) xBar = (fxBar : WithTop Z) := by
    simp [hxBarC, hfxBar]
  have hgDom : xBar ∈ vecDom (fun x ↦ f x + vecIndicator C x) := by
    simp [hgBar]
  have hgBar0 : f xBar + vecIndicator C xBar = (fxBar : WithTop Z) := hgBar
  simp only [isHenigProperlyEfficient_iff, hxBarC, true_and, mem_henigSubdifferential_iff,
    hgDom, zero_apply, coneStrictLt_iff, zero_sub, neg_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨KHat, hUniv, hInt, hMin⟩
    refine ⟨KHat, hUniv, hInt, fun x _ y fxBar' hxy hgBar' hlt ↦ ?_⟩
    rw [hgBar0] at hgBar'
    cases hgBar'
    by_cases hxC : x ∈ C
    · have hfx : f x = (y : WithTop Z) := by simpa [hxC] using hxy
      exact hMin x hxC (by simp [extConeStrictLt, hfx, hfxBar, hlt])
    · simp [hxC] at hxy
  · rintro ⟨KHat, hUniv, hInt, hSub⟩
    refine ⟨KHat, hUniv, hInt, fun x hxC hlt ↦ ?_⟩
    obtain ⟨y, hxy, htop | ⟨fxBar', hcoe, hcone⟩⟩ := hlt
    · rw [hfxBar] at htop; cases htop
    · rw [hfxBar] at hcoe; cases hcoe
      have hgy : (fun z ↦ f z + vecIndicator C z) x = (y : WithTop Z) := by
        simp [hxC, hxy]
      exact hSub x (by simp [hgy]) y fxBar hgy hgBar hcone

end HenigEfficiency

/-! ### Scalarization of the Henig proper subdifferential (Theorem 4) -/

section Scalarization

variable {Z : Type w} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

private lemma zero_notMem_interior_of_ne_univ [ContinuousSMul ℝ Z]
    {KHat : PointedCone ℝ Z} (hUniv : (KHat : Set Z) ≠ Set.univ) :
    (0 : Z) ∉ interior (KHat : Set Z) := by
  intro h0
  apply hUniv
  ext z
  simp only [SetLike.mem_coe, mem_univ, iff_true]
  have hcont : Continuous (fun t : ℝ ↦ t • z) := continuous_id.smul continuous_const
  have htend : Tendsto (fun t : ℝ ↦ t • z) (𝓝 (0 : ℝ)) (𝓝 (0 : Z)) := by
    simpa using hcont.tendsto (0 : ℝ)
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • z ∈ interior (KHat : Set Z) :=
    htend (isOpen_interior.mem_nhds h0)
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hhalf : (δ / 2) • z ∈ interior (KHat : Set Z) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
    exact half_lt_self hδpos
  have hcone : (δ / 2) • z ∈ KHat := interior_subset hhalf
  have hinv : 0 ≤ (δ / 2)⁻¹ := inv_nonneg.mpr (le_of_lt (half_pos hδpos))
  have hmul := KHat.smul_mem hinv hcone
  rwa [smul_smul, inv_mul_cancel₀ (half_pos hδpos).ne', one_smul] at hmul

private def openHalfSpaceCone (zStar : StrongDual ℝ Z) : PointedCone ℝ Z where
  carrier := {z : Z | z = 0 ∨ 0 < zStar z}
  zero_mem' := Or.inl rfl
  add_mem' {z₁ z₂} hz₁ hz₂ := by
    rcases hz₁ with rfl | h₁
    · simpa using hz₂
    · rcases hz₂ with rfl | h₂
      · simpa using Or.inr h₁
      · exact Or.inr (by simpa using add_pos h₁ h₂)
  smul_mem' c z hz := by
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · left
      have hcval : (c : ℝ) = 0 := hc0.symm
      change (c : ℝ) • z = 0
      rw [hcval, zero_smul]
    · rcases hz with rfl | hpos
      · exact Or.inl (smul_zero _)
      · right
        change 0 < zStar ((c : ℝ) • z)
        rw [map_smul, smul_eq_mul]
        exact mul_pos hcpos hpos

private lemma openHalfSpaceCone_ne_univ {K : PointedCone ℝ Z} (hK : IsNontrivialCone K)
    {zStar : StrongDual ℝ Z} (hzStar : zStar ∈ strictDualCone K) :
    (openHalfSpaceCone zStar : Set Z) ≠ Set.univ := by
  obtain ⟨z₀, hz₀K, hz₀ne⟩ := hK
  have hpos : 0 < zStar z₀ := hzStar z₀ hz₀K hz₀ne
  intro huniv
  have hneg : -z₀ ∈ (openHalfSpaceCone zStar : Set Z) := by
    rw [huniv]
    exact mem_univ _
  rcases hneg with h0 | hgt
  · exact hz₀ne (neg_eq_zero.mp h0)
  · simp at hgt
    linarith

private lemma subset_interior_openHalfSpaceCone {K : PointedCone ℝ Z}
    {zStar : StrongDual ℝ Z} (hzStar : zStar ∈ strictDualCone K) :
    ∀ z ∈ K, z ≠ 0 → z ∈ interior (openHalfSpaceCone zStar : Set Z) := by
  intro z hzK hzne
  have hopen : IsOpen {w : Z | 0 < zStar w} := isOpen_Ioi.preimage zStar.continuous
  have hsub : {w : Z | 0 < zStar w} ⊆ (openHalfSpaceCone zStar : Set Z) :=
    fun _ hw ↦ Or.inr hw
  exact interior_maximal hsub hopen (hzStar z hzK hzne)

private lemma convex_sublevelOffset {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (K : PointedCone ℝ Z) {f : X → WithTop Z}
    (hf : IsConeConvex K f) (A : X →L[ℝ] Z) (xBar : X) (fxBar : Z) :
    Convex ℝ {z : Z | ∃ (x : X) (y : Z),
      f x = (y : WithTop Z) ∧ coneLe K z (A (x - xBar) - (y - fxBar))} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases hz₁ with ⟨x₁, y₁, hfx₁, hle₁⟩
  rcases hz₂ with ⟨x₂, y₂, hfx₂, hle₂⟩
  have hcomb := hf (x₁ := x₁) (x₂ := x₂) ha hb hab
  rw [hfx₁, hfx₂, extConeSmul_coe, extConeSmul_coe, ← WithTop.coe_add] at hcomb
  cases hy : f (a • x₁ + b • x₂) with
  | top => simp [hy] at hcomb
  | coe y =>
    rw [hy, coe_extConeLe_coe_iff, coneLe_iff] at hcomb
    rw [coneLe_iff] at hle₁ hle₂
    refine ⟨a • x₁ + b • x₂, y, hy, ?_⟩
    rw [coneLe_iff]
    have hlin : (a • x₁ + b • x₂) - xBar = a • (x₁ - xBar) + b • (x₂ - xBar) := by
      calc (a • x₁ + b • x₂) - xBar
          = (a • x₁ + b • x₂) - (a + b) • xBar := by rw [hab, one_smul]
        _ = a • (x₁ - xBar) + b • (x₂ - xBar) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hident :
        (A ((a • x₁ + b • x₂) - xBar) - (y - fxBar)) - (a • z₁ + b • z₂) =
          a • ((A (x₁ - xBar) - (y₁ - fxBar)) - z₁) +
            b • ((A (x₂ - xBar) - (y₂ - fxBar)) - z₂) +
            ((a • y₁ + b • y₂) - y) := by
      simp only [hlin, map_add, map_sub, map_smul, smul_sub]
      have hfx : fxBar = a • fxBar + b • fxBar := by rw [← add_smul, hab, one_smul]
      nth_rw 1 [hfx]
      abel
    rw [hident]
    exact K.add_mem (K.add_mem (K.smul_mem ha hle₁) (K.smul_mem hb hle₂)) hcomb

/-- Theorem 4 (`\label{scalarization}`, lines 255–258): for a nontrivial cone `K`, a `K`-convex
mapping `f : X → WithTop Z`, and `xBar ∈ vecDom f`, the Henig proper subdifferential equals
the union over `zStar ∈ strictDualCone K` of operators `A` whose scalarization `zStar ∘ A`
belongs to the convex subdifferential `∂(zStar ∘ f)(xBar)`. -/
theorem henigSubdifferential_eq_biUnion_strictDualCone {X : Type u}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z]
    {K : PointedCone ℝ Z} (hK : IsNontrivialCone K)
    {f : X → WithTop Z} (hf : IsConeConvex K f) {xBar : X} (hxBar : xBar ∈ vecDom f) :
    henigSubdifferential K f xBar =
      ⋃ zStar ∈ strictDualCone K,
        {A : X →L[ℝ] Z |
          zStar.comp A ∈
            TauCeti.subdifferential (topDualPairing ℝ X).flip (vecScalarize zStar f) xBar} := by
  obtain ⟨fxBar, hfxBar⟩ := WithTop.ne_top_iff_exists.mp hxBar
  replace hfxBar := hfxBar.symm
  ext A
  simp only [mem_henigSubdifferential_iff, hxBar, true_and, mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨KHat, hUniv, hInt, hNoLt⟩
    have h0_notMem : (0 : Z) ∉ interior (KHat : Set Z) :=
      zero_notMem_interior_of_ne_univ hUniv
    let S : Set Z := interior (KHat : Set Z)
    let T : Set Z := {z : Z | ∃ (x : X) (y : Z),
      f x = (y : WithTop Z) ∧ coneLe K z (A (x - xBar) - (y - fxBar))}
    have hS_conv : Convex ℝ S := KHat.convex.interior
    have hS_open : IsOpen S := isOpen_interior
    have hT_conv : Convex ℝ T := convex_sublevelOffset K hf A xBar fxBar
    have hpos_scale : ∀ (r : ℝ) (v : Z), 0 < r → v ∈ S → r • v ∈ S := by
      intro r v hr hv
      have hropen : IsOpen ((fun w : Z ↦ r • w) '' S) :=
        (Homeomorph.smulOfNeZero r hr.ne').isOpenMap S hS_open
      have hrsub : (fun w : Z ↦ r • w) '' S ⊆ (KHat : Set Z) := by
        rintro _ ⟨w, hw, rfl⟩
        exact KHat.smul_mem hr.le (interior_subset hw)
      exact interior_maximal hrsub hropen ⟨v, hv, rfl⟩
    have hDisj : Disjoint S T := by
      rw [Set.disjoint_left]
      intro z hzS hzT
      rcases hzT with ⟨x, y, hxy, hle⟩
      rw [coneLe_iff] at hle
      set w := (A (x - xBar) - (y - fxBar)) - z
      have hdecomp : A (x - xBar) - (y - fxBar) = z + w := by simp [w]
      have hmemKHat : A (x - xBar) - (y - fxBar) ∈ KHat := by
        rw [hdecomp]
        by_cases hw0 : w = 0
        · rw [hw0, add_zero]
          exact interior_subset hzS
        · exact KHat.add_mem (interior_subset hzS) (interior_subset (hInt w hle hw0))
      have hne0 : A (x - xBar) - (y - fxBar) ≠ 0 := by
        rw [hdecomp]
        by_cases hw0 : w = 0
        · rw [hw0, add_zero]
          rintro rfl
          exact h0_notMem hzS
        · have hwS : w ∈ S := hInt w hle hw0
          have hmid : (2 : ℝ)⁻¹ • z + (2 : ℝ)⁻¹ • w ∈ S :=
            hS_conv hzS hwS (by norm_num) (by norm_num) (by norm_num)
          have hzwS : z + w ∈ S := by
            have hscaled := hpos_scale (2 : ℝ) ((2 : ℝ)⁻¹ • z + (2 : ℝ)⁻¹ • w) (by norm_num) hmid
            rwa [smul_add, smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero] at hscaled
          rintro hzero
          rw [hzero] at hzwS
          exact h0_notMem hzwS
      exact hNoLt x (by simp [hxy]) y fxBar hxy hfxBar ⟨hmemKHat, hne0⟩
    obtain ⟨zStar, u, hlt_u, hge_u⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hDisj
    have h0T : (0 : Z) ∈ T := ⟨xBar, fxBar, hfxBar, by simp⟩
    have hu_le : u ≤ 0 := by simpa using hge_u 0 h0T
    obtain ⟨z₀, hz₀K, hz₀ne⟩ := hK
    have hz₀S : z₀ ∈ S := hInt z₀ hz₀K hz₀ne
    have hu_ge : 0 ≤ u := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hz0_val : zStar z₀ = 0
      · have h1 := hlt_u z₀ hz₀S
        rw [hz0_val] at h1
        linarith
      · have h1 := hlt_u z₀ hz₀S
        have hz0_neg : zStar z₀ < 0 := lt_of_lt_of_le h1 hu_le
        let r : ℝ := ε / (-zStar z₀)
        have hr : 0 < r := div_pos hε (neg_pos.mpr hz0_neg)
        have h2 := hlt_u (r • z₀) (hpos_scale r z₀ hr hz₀S)
        rw [map_smul, smul_eq_mul] at h2
        have hcalc : r * zStar z₀ = -ε := by
          dsimp [r]
          field_simp [hz0_neg.ne]
        linarith
    have hu_eq : u = 0 := le_antisymm hu_le hu_ge
    let wStar : StrongDual ℝ Z := -zStar
    refine ⟨wStar, ?_, ?_⟩
    · intro z hzK hzne
      have h1 := hlt_u z (hInt z hzK hzne)
      rw [hu_eq] at h1
      simp only [wStar, neg_apply, neg_pos]
      exact h1
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨by simp, by simpa using hxBar, fun x ↦ ?_⟩
      cases hx : f x with
      | top => simp [hx]
      | coe y =>
        have hbT : A (x - xBar) - (y - fxBar) ∈ T := ⟨x, y, hx, by simp⟩
        have hbge : 0 ≤ zStar (A (x - xBar) - (y - fxBar)) := by
          rw [← hu_eq]
          exact hge_u _ hbT
        rw [vecScalarize_apply_coe wStar f hfxBar, vecScalarize_apply_coe wStar f hx,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        simp only [LinearMap.flip_apply, topDualPairing_apply, ContinuousLinearMap.comp_apply]
          at hbge ⊢
        simp only [wStar, neg_apply, map_sub] at hbge ⊢
        linarith
  · rintro ⟨zStar, hzStar, hsub⟩
    refine ⟨openHalfSpaceCone zStar, openHalfSpaceCone_ne_univ hK hzStar,
      subset_interior_openHalfSpaceCone hzStar, ?_⟩
    intro x _ y fxBar' hxy hfxBar' hlt
    rw [hfxBar] at hfxBar'
    cases hfxBar'
    rcases hlt with ⟨hmem, hne⟩
    have hpos : 0 < zStar (A (x - xBar) - (y - fxBar)) := by
      rcases hmem with h0 | hgt
      · exact False.elim (hne h0)
      · exact hgt
    have hineq := TauCeti.add_le_of_mem_subdifferential (B := (topDualPairing ℝ X).flip) hsub x
    rw [vecScalarize_apply_coe zStar f hfxBar, vecScalarize_apply_coe zStar f hxy,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    simp only [LinearMap.flip_apply, topDualPairing_apply, ContinuousLinearMap.comp_apply]
      at hineq hpos
    simp only [map_sub] at hineq hpos
    linarith

end Scalarization

end

end Papers.arxiv_2302_10297
