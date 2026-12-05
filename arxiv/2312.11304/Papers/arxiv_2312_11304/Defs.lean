module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Chihara, "Proximal algorithm and
   calibrated cycles", arXiv:2312.11304, https://arxiv.org/abs/2312.11304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CurrentDuality
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Currents, Cycles, Cone Structures, and Calibrations

Foundational definitions and basic structural properties for §§2.2–2.3 of Ryohei Chihara,
*Proximal algorithm and calibrated cycles* (`arXiv:2312.11304v1`, `main.tex:91–159`) under
standard Lean axioms:

1. **Currents and cycles (§2.2, `main.tex:93–113`)**: `CurrentSpace`, `StrongCurrentSpace`,
   `currentEvalCLM`, `currentOfHodgeL2` (`H ↪ B`), `currentOfHodgeL2_injective`,
   `denseRange_currentOfHodgeL2`, `IsCycle`, `isClosed_isCycle`, `IsL2Cycle`, and
   `isCycle_currentOfHodgeL2_toH_iff`.
2. **Compact convex cones, cone structures, and calibrations (§2.3, `main.tex:123–151`)**:
   `IsCompactConvexCone`, `eq_zero_of_isCompactConvexCone_map_eq_zero`,
   `salient_of_isCompactConvexCone`, `ConeStructure`, `ConeStructure.isClosed_fiber`, and
   `Calibration`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

/-! ### Section 1: Currents, `L²` Currents, Weak-* Density, and Cycles -/

section CurrentsAndCycles

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]

/-- The Banach dual space `B = C⁰(M, ⋀^k T*M)*` equipped with the weak-* topology. -/
abbrev CurrentSpace (k : ℕ) := WeakDual ℝ (ContinuousForm I M k)

/-- The strong norm-dual Banach space `C⁰(M, ⋀^k T*M)*`. -/
abbrev StrongCurrentSpace (k : ℕ) := StrongDual ℝ (ContinuousForm I M k)

end CurrentsAndCycles

section CurrentEval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M] {k : ℕ}

/-- Continuous evaluation functional `T ↦ T ρ` on `CurrentSpace I M k`. -/
def currentEvalCLM (ρ : ContinuousForm I M k) : CurrentSpace I M k →L[ℝ] ℝ where
  toFun T := T ρ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.eval_continuous ρ

@[simp]
theorem currentEvalCLM_apply (ρ : ContinuousForm I M k) (T : CurrentSpace I M k) :
    currentEvalCLM ρ T = T ρ := by
  rw [currentEvalCLM]; rfl

end CurrentEval

section Cycles

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M] {k : ℕ}

/-- A current `T : CurrentSpace I M k` is a *cycle* (`∂T = 0`) if it vanishes on all exact
smooth `k`-forms `dγ`. -/
def IsCycle (T : CurrentSpace I M k) : Prop :=
  ∀ (r : ℕ) (hr : r + 1 = k) (γ : TauCeti.SmoothForm I M ℝ r),
    T (ContinuousForm.ofSmoothForm
      (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr
        (TauCeti.mextDerivₗ I r γ))) = 0

/-- Definitional unfolding of `IsCycle`. -/
theorem isCycle_def (T : CurrentSpace I M k) :
    IsCycle T ↔
      ∀ (r : ℕ) (hr : r + 1 = k) (γ : TauCeti.SmoothForm I M ℝ r),
        T (ContinuousForm.ofSmoothForm
          (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr
            (TauCeti.mextDerivₗ I r γ))) = 0 :=
  Iff.rfl

/-- Characterization of `IsCycle` via vanishing on all exact smooth `k`-forms. -/
theorem isCycle_iff (T : CurrentSpace I M k) :
    IsCycle T ↔
      ∀ (r : ℕ) (hr : r + 1 = k) (γ : TauCeti.SmoothForm I M ℝ r),
        T (ContinuousForm.ofSmoothForm
          (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr
            (TauCeti.mextDerivₗ I r γ))) = 0 :=
  Iff.rfl

@[simp]
theorem isCycle_zero : IsCycle (0 : CurrentSpace I M k) := fun _ _ _ ↦ rfl

/-- Sum of two cycles is a cycle. -/
theorem isCycle_add {T₁ T₂ : CurrentSpace I M k} (h₁ : IsCycle T₁) (h₂ : IsCycle T₂) :
    IsCycle (T₁ + T₂) := fun r hr γ ↦ by
  change T₁ _ + T₂ _ = 0
  rw [h₁ r hr γ, h₂ r hr γ, add_zero]

/-- Scalar multiple of a cycle is a cycle. -/
theorem isCycle_smul (c : ℝ) {T : CurrentSpace I M k} (hT : IsCycle T) :
    IsCycle (c • T) := fun r hr γ ↦ by
  change c * T _ = 0
  rw [hT r hr γ, mul_zero]

/-- The set of cycles in `CurrentSpace I M k` is weak-* closed. -/
theorem isClosed_isCycle : IsClosed {T : CurrentSpace I M k | IsCycle T} := by
  have heq : {T : CurrentSpace I M k | IsCycle T} =
      ⋂ (r : ℕ) (hr : r + 1 = k) (γ : TauCeti.SmoothForm I M ℝ r),
        {T : CurrentSpace I M k |
          T (ContinuousForm.ofSmoothForm
            (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr
              (TauCeti.mextDerivₗ I r γ))) = 0} := by
    ext T; simp [IsCycle]
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_iInter fun hr ↦ isClosed_iInter fun γ ↦
    isClosed_singleton.preimage (WeakDual.eval_continuous _)

end Cycles

section CurrentEmbeddings

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ}

/-- Canonical continuous linear embedding `TauCeti.HodgeL2 o hlk →L[ℝ] CurrentSpace I M k`
sending an `L²` form `w` to `T_w(ρ) = ∫_M ρ ∧ w`. -/
def currentOfHodgeL2 [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    TauCeti.HodgeL2 o hlk →L[ℝ] CurrentSpace I M k :=
  hodgeL2ToWeakDual o hkl hlk

/-- Definitional identity `currentOfHodgeL2 o hkl hlk = hodgeL2ToWeakDual o hkl hlk`. -/
theorem currentOfHodgeL2_def [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    currentOfHodgeL2 o hkl hlk = hodgeL2ToWeakDual o hkl hlk := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [currentOfHodgeL2]

@[simp]
theorem currentOfHodgeL2_apply [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hlk) (ρ : ContinuousForm I M k) :
    currentOfHodgeL2 o hkl hlk w ρ = continuousFormHodgePairing o hkl hlk ρ w := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact hodgeL2ToWeakDual_apply o hkl hlk w ρ

/-- Underlying strong-dual functional of `currentOfHodgeL2 o hkl hlk w`. -/
theorem toStrongDual_currentOfHodgeL2 [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (w : TauCeti.HodgeL2 o hlk) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
     WeakDual.toStrongDual (currentOfHodgeL2 o hkl hlk w)) =
      hodgeL2ToStrongDual o hkl hlk w := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact toStrongDual_hodgeL2ToWeakDual o hkl hlk w

/-- `currentOfHodgeL2` embeds `TauCeti.HodgeL2 o hlk` injectively into `CurrentSpace I M k`. -/
theorem currentOfHodgeL2_injective [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    Function.Injective (currentOfHodgeL2 o hkl hlk) :=
  hodgeL2ToWeakDual_injective o hkl hlk

/-- Weak-* density of `L²` currents in `CurrentSpace I M k`. -/
theorem denseRange_currentOfHodgeL2 [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    DenseRange (currentOfHodgeL2 o hkl hlk) :=
  denseRange_hodgeL2ToWeakDual o hkl hlk

/-- A current `T` is an *$L^2$ cycle* if `IsCycle T` and `T = currentOfHodgeL2 o hkl hlk w` for
some `w : TauCeti.HodgeL2 o hlk`. -/
def IsL2Cycle [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (T :
      let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
      CurrentSpace I M k) : Prop :=
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  IsCycle T ∧ ∃ w : TauCeti.HodgeL2 o hlk, T = currentOfHodgeL2 o hkl hlk w

/-- Definitional unfolding of `IsL2Cycle`. -/
theorem isL2Cycle_def [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (T :
      let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
      CurrentSpace I M k) :
    IsL2Cycle o hkl hlk T ↔
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
       IsCycle T) ∧
      ∃ w : TauCeti.HodgeL2 o hlk, T = currentOfHodgeL2 o hkl hlk w :=
  Iff.rfl

/-- For a smooth `l`-form `α`, `currentOfHodgeL2 o hkl hlk (TauCeti.toH o hlk α)` is a cycle if
and only if `dα = 0`. -/
theorem isCycle_currentOfHodgeL2_toH_iff [BoundarylessManifold I M] [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (α : TauCeti.SmoothForm I M ℝ l) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
     IsCycle (currentOfHodgeL2 o hkl hlk (TauCeti.toH o hlk α))) ↔
      TauCeti.mextDerivₗ I l α = 0 := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  cases k with
  | zero =>
    obtain rfl : l = m := by omega
    exact ⟨fun _ ↦ mextDerivₗ_top_eq_zero o α, fun _ r hr ↦ by omega⟩
  | succ r₀ =>
    have hiff := forall_mextDeriv_pairing_eq_zero_iff o hkl hlk α
    have hcast (γ : TauCeti.SmoothForm I M ℝ r₀) :
        ContinuousForm.ofSmoothForm
            (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) rfl
              (TauCeti.mextDerivₗ I r₀ γ)) =
          ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r₀ γ) := by
      ext x v
      rw [ContinuousForm.ofSmoothForm_apply, ContinuousForm.ofSmoothForm_apply,
        TauCeti.SmoothForm.cast_apply]
      rfl
    constructor
    · intro hcyc
      refine hiff.mp fun γ ↦ ?_
      have h := hcyc r₀ rfl γ
      rwa [hcast γ, currentOfHodgeL2_apply] at h
    · intro hd r hr γ
      obtain rfl : r = r₀ := by omega
      rw [hcast γ, currentOfHodgeL2_apply]
      exact hiff.mpr hd γ

end CurrentEmbeddings

/-! ### Section 2: Compact Convex Cones, Cone Structures, and Calibrations -/

section ConeDefinitions

/-- A convex cone `L ⊂ V` in a topological vector space is a *compact convex cone* if there is a
continuous linear functional `φ : V →L[ℝ] ℝ` strictly positive on `L \ {0}` whose unit slice
`{v | φ v = 1} ∩ L` is compact. -/
def IsCompactConvexCone {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (L : ConvexCone ℝ V) : Prop :=
  ∃ φ : V →L[ℝ] ℝ, (∀ v ∈ L, v ≠ 0 → 0 < φ v) ∧ IsCompact ({v : V | φ v = 1} ∩ (L : Set V))

/-- Definitional unfolding of `IsCompactConvexCone`. -/
theorem isCompactConvexCone_def {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (L : ConvexCone ℝ V) :
    IsCompactConvexCone L ↔
      ∃ φ : V →L[ℝ] ℝ,
        (∀ v ∈ L, v ≠ 0 → 0 < φ v) ∧ IsCompact ({v : V | φ v = 1} ∩ (L : Set V)) :=
  Iff.rfl

/-- Any element `v ∈ L` vanishing under a strictly positive functional is `0`. -/
theorem eq_zero_of_isCompactConvexCone_map_eq_zero {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℝ V] {L : ConvexCone ℝ V} {φ : V →L[ℝ] ℝ}
    (hφ : ∀ v ∈ L, v ≠ 0 → 0 < φ v) {v : V} (hv : v ∈ L) (hv0 : φ v = 0) : v = 0 := by
  by_contra hne
  exact (hφ v hv hne).ne' hv0

/-- Every compact convex cone is salient (`v ∈ L ∧ v ≠ 0 → -v ∉ L`). -/
theorem salient_of_isCompactConvexCone {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] {L : ConvexCone ℝ V} (hL : IsCompactConvexCone L) : L.Salient := by
  rcases hL with ⟨φ, hφ_pos, -⟩
  intro v hv hne hneg
  have h1 : 0 < φ v := hφ_pos v hv hne
  have h2 : 0 < φ (-v) := hφ_pos (-v) hneg (neg_ne_zero.mpr hne)
  rw [map_neg] at h2
  linarith

/-- A *cone structure* on `M` of degree `l` assigns a compact convex pointed cone `fiber x` in
each alternating cotangent fiber `⋀^l T*_x M`, closed as a subset of the total space and having
compact support. -/
structure ConeStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (l : ℕ) where
  /-- Fiberwise pointed cone at each point `x : M`. -/
  fiber : (x : M) → PointedCone ℝ (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ)
  /-- Closedness of the cone subbundle inside the total space of `⋀^l T*M`. -/
  isClosed_totalSpace : IsClosed
    {p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) | p.2 ∈ fiber p.1}
  /-- Compactness of the support `closure {x | fiber x ≠ ⊥}`. -/
  isCompact_support : IsCompact (closure {x : M | fiber x ≠ ⊥})
  /-- Each fiber cone is a compact convex cone. -/
  isCompactConvexCone_fiber : ∀ x : M,
    IsCompactConvexCone (fiber x : ConvexCone ℝ (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))

/-- Each fiber `(Λ.fiber x : Set _)` of a cone structure is closed. -/
theorem ConeStructure.isClosed_fiber {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {l : ℕ} (Λ : ConeStructure I M l) (x : M) :
    IsClosed (Λ.fiber x : Set (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ)) :=
  Λ.isClosed_totalSpace.preimage
    (FiberBundle.continuous_totalSpaceMk (F := E [⋀^Fin l]→L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y [⋀^Fin l]→L[ℝ] ℝ) x)

/-- A smooth *calibration* of degree `k` on a Riemannian manifold `M` is a closed smooth `k`-form
`φ` satisfying pointwise comass bound `‖φ(x)‖* ≤ 1`. -/
structure Calibration {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (k : ℕ) where
  /-- Underlying smooth differential `k`-form. -/
  toSmoothForm : TauCeti.SmoothForm I M ℝ k
  /-- Pointwise comass (operator) norm bound `‖φ(x)‖ ≤ 1`. -/
  opNorm_le_one : ∀ x : M,
    ‖((ContinuousForm.ofSmoothForm toSmoothForm : ContinuousForm I M k) x :
      TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)‖ ≤ 1
  /-- Closedness `dφ = 0`. -/
  closed : TauCeti.mextDerivₗ I k toSmoothForm = 0

end ConeDefinitions

end Papers.arxiv_2312_11304

end
