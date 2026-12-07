module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, Abdeslam
   Touri, "Continuous generalized atomic subspaces for operators in Hilbert spaces",
   arXiv:2306.03108, https://arxiv.org/abs/2306.03108v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import PaperLib.Analysis.ContinuousFrame.Operators

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Operator Preliminaries, Closed Subspace Images, and Weighted Projections

This module formalizes the operator-theoretic preliminaries from Section 1 of Mohamed Rossafi,
Fakhr-dine Nhari, and Abdeslam Touri, *"Continuous generalized atomic subspaces for operators in
Hilbert spaces"* (`arXiv:2306.03108v2`) under standard Lean axioms, together with closed-subspace
image measurability under invertible operators and weighted subspace projection families.

## Main declarations

- Douglas's endomorphism equivalence (`Papers.arxiv_2306_03108`):
  `douglas_endomorphism_tfae`, `range_le_iff_exists_pos_comp_adjoint_le`,
  `range_le_iff_exists_eq_comp`, `exists_pos_comp_adjoint_le_iff_exists_eq_comp`.
- Loewner partial order on self-adjoint operators (`Papers.arxiv_2306_03108`):
  `SelfAdjointOp`, `selfAdjoint_le_iff_re_inner`, `SelfAdjointOp.le_iff_re_inner`,
  `selfAdjoint_le_iff_inner_complex`, `SelfAdjointOp.le_iff_inner_complex`.
- Closed subspace images, Găvruța's projection identity, and measurability
  (`Papers.arxiv_2306_03108`):
  `closureMapClosedSubmodule`, `starProjection_comp_adjoint_eq_comp_closureMap`,
  `starProjection_comp_adjoint_comp_closureMap_of_isUnit`,
  `starProjection_closureMap_comp_of_adjoint_comp_self_eq_id`,
  `starProjection_closureMap_comp_of_mem_unitary`,
  `toSubmodule_closureMapClosedSubmodule_of_isUnit`,
  `aestronglyMeasurable_starProjection_closureMap_of_isUnit`.
- Weighted subspace projection families and bridges (`Papers.arxiv_2306_03108`):
  `restrictSubspaceOp`, `weightedProjFamily`, `extendSubspaceOp`,
  `weightedProjFamily_closureMap_comp_adjoint`.

## Source correspondence

From `RMOH.tex` (Section 1, lines 152–182):

- Theorem 1 (lines 155–162): `douglas_endomorphism_tfae`,
  `range_le_iff_exists_pos_comp_adjoint_le`, `range_le_iff_exists_eq_comp`,
  `exists_pos_comp_adjoint_le_iff_exists_eq_comp`.
- Theorem 2 (lines 163–168): `SelfAdjointOp`, `selfAdjoint_le_iff_re_inner`,
  `SelfAdjointOp.le_iff_re_inner`, `selfAdjoint_le_iff_inner_complex`,
  `SelfAdjointOp.le_iff_inner_complex`.
- Theorem 3 (lines 169–175): `closureMapClosedSubmodule`,
  `starProjection_comp_adjoint_eq_comp_closureMap`,
  `starProjection_closureMap_comp_of_adjoint_comp_self_eq_id`,
  `starProjection_closureMap_comp_of_mem_unitary`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2306_03108

/-! ### Section 1A: Douglas's endomorphism equivalence -/

section DouglasPreliminaries

variable {𝕜 U : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- **Douglas's Endomorphism Equivalence**: for bounded linear operators `L T : U →L[𝕜] U` on a
Hilbert space `U`, range inclusion, Loewner majorization, and right factorization are equivalent. -/
theorem douglas_endomorphism_tfae (L T : U →L[𝕜] U) :
    [LinearMap.range (L : U →ₗ[𝕜] U) ≤ LinearMap.range (T : U →ₗ[𝕜] U),
      ∃ l > (0 : ℝ), L ∘L L.adjoint ≤ ((l ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint),
      ∃ S : U →L[𝕜] U, L = T ∘L S].TFAE := by
  have hd := ContinuousLinearMap.douglas_range_tfae L T
  have h41 : (∃ c : ℝ, 0 ≤ c ∧ L ∘L L.adjoint ≤ ((c ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint)) ↔
      LinearMap.range (L : U →ₗ[𝕜] U) ≤ LinearMap.range (T : U →ₗ[𝕜] U) := hd.out 4 1
  tfae_have 1 ↔ 3 := (hd.out 1 5).trans (exists_congr fun _ ↦ eq_comm)
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨c, _, hc⟩ := (hd.out 1 2).mp h
    let l : ℝ := max c 1
    have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    have hnorm : ∀ z : U, ‖L.adjoint z‖ ≤ l * ‖T.adjoint z‖ := fun z ↦
      (hc z).trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (norm_nonneg _))
    exact ⟨l, hl, ((ContinuousLinearMap.douglas_range_le_tfae L T hl.le).out 1 2).mp hnorm⟩
  tfae_have 2 → 1 := fun ⟨l, hl, hle⟩ ↦ h41.mp ⟨l, hl.le, hle⟩
  tfae_finish

/-- Range inclusion `LinearMap.range L ≤ LinearMap.range T` holds iff
`L ∘L L.adjoint ≤ ((l ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint)` for some `l > 0`. -/
theorem range_le_iff_exists_pos_comp_adjoint_le (L T : U →L[𝕜] U) :
    LinearMap.range (L : U →ₗ[𝕜] U) ≤ LinearMap.range (T : U →ₗ[𝕜] U) ↔
      ∃ l > (0 : ℝ), L ∘L L.adjoint ≤ ((l ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint) :=
  (douglas_endomorphism_tfae L T).out 1 2

/-- Range inclusion `LinearMap.range L ≤ LinearMap.range T` holds iff `L = T ∘L S` for some `S`. -/
theorem range_le_iff_exists_eq_comp (L T : U →L[𝕜] U) :
    LinearMap.range (L : U →ₗ[𝕜] U) ≤ LinearMap.range (T : U →ₗ[𝕜] U) ↔
      ∃ S : U →L[𝕜] U, L = T ∘L S := (douglas_endomorphism_tfae L T).out 1 3

/-- Loewner majorization `L ∘L L.adjoint ≤ ((l ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint)` (`l > 0`) holds
iff `L = T ∘L S` for some bounded operator `S : U →L[𝕜] U`. -/
theorem exists_pos_comp_adjoint_le_iff_exists_eq_comp (L T : U →L[𝕜] U) :
    (∃ l > (0 : ℝ), L ∘L L.adjoint ≤ ((l ^ 2 : ℝ) : 𝕜) • (T ∘L T.adjoint)) ↔
      ∃ S : U →L[𝕜] U, L = T ∘L S := (douglas_endomorphism_tfae L T).out 2 3

end DouglasPreliminaries

/-! ### Section 1B: Self-adjoint operators and the Loewner partial order -/

section SelfAdjointOrder

/-- The subtype of self-adjoint bounded linear operators on a Hilbert space `U` over `𝕜`, equipped
with the Loewner partial order inherited from `U →L[𝕜] U`. -/
abbrev SelfAdjointOp (𝕜 U : Type*) [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
    [CompleteSpace U] := {T : U →L[𝕜] U // IsSelfAdjoint T}

section RCLike

variable {𝕜 U : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- For self-adjoint operators `T, S : U →L[𝕜] U`, `T ≤ S` is equivalent to
`∀ f : U, RCLike.re ⟪T f, f⟫_𝕜 ≤ RCLike.re ⟪S f, f⟫_𝕜`. -/
theorem selfAdjoint_le_iff_re_inner {T S : U →L[𝕜] U} (hT : IsSelfAdjoint T)
    (hS : IsSelfAdjoint S) : T ≤ S ↔ ∀ f : U, RCLike.re ⟪T f, f⟫_𝕜 ≤ RCLike.re ⟪S f, f⟫_𝕜 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', and_iff_right (hS.sub hT)]
  refine forall_congr' fun f ↦ ?_
  change 0 ≤ RCLike.re ⟪(S - T) f, f⟫_𝕜 ↔ _
  rw [sub_apply, inner_sub_left, map_sub, sub_nonneg]

/-- Bundled real quadratic-form characterization of `T ≤ S` on `SelfAdjointOp 𝕜 U`. -/
theorem SelfAdjointOp.le_iff_re_inner (T S : SelfAdjointOp 𝕜 U) :
    T ≤ S ↔ ∀ f : U, RCLike.re ⟪(T : U →L[𝕜] U) f, f⟫_𝕜 ≤ RCLike.re ⟪(S : U →L[𝕜] U) f, f⟫_𝕜 :=
  selfAdjoint_le_iff_re_inner T.2 S.2

end RCLike

section Complex

open scoped ComplexOrder

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

private lemma im_inner_self_eq_zero_of_isSelfAdjoint {T : U →L[ℂ] U} (hT : IsSelfAdjoint T)
    (f : U) : (⟪T f, f⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by rw [inner_conj_symm, ← T.adjoint_inner_left, hT.adjoint_eq]

/-- Over `ℂ` (with `ComplexOrder`), for self-adjoint operators `T, S : U →L[ℂ] U`, `T ≤ S` holds
iff `⟪T f, f⟫_ℂ ≤ ⟪S f, f⟫_ℂ` for every `f : U`. -/
theorem selfAdjoint_le_iff_inner_complex {T S : U →L[ℂ] U} (hT : IsSelfAdjoint T)
    (hS : IsSelfAdjoint S) : T ≤ S ↔ ∀ f : U, ⟪T f, f⟫_ℂ ≤ ⟪S f, f⟫_ℂ := by
  rw [selfAdjoint_le_iff_re_inner hT hS]
  refine forall_congr' fun f ↦ ?_
  rw [Complex.le_def, im_inner_self_eq_zero_of_isSelfAdjoint hT f,
    im_inner_self_eq_zero_of_isSelfAdjoint hS f, and_iff_left rfl]; rfl

/-- Bundled complex quadratic-form characterization of `T ≤ S` on `SelfAdjointOp ℂ U`. -/
theorem SelfAdjointOp.le_iff_inner_complex (T S : SelfAdjointOp ℂ U) :
    T ≤ S ↔ ∀ f : U, ⟪(T : U →L[ℂ] U) f, f⟫_ℂ ≤ ⟪(S : U →L[ℂ] U) f, f⟫_ℂ :=
  selfAdjoint_le_iff_inner_complex T.2 S.2

end Complex

end SelfAdjointOrder

/-! ### Section 1C: Closed subspace images, Găvruța's projection identity, and measurability -/

section ClosedSubspaceImage

variable {𝕜 U : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]

/-- The closed subspace `closure (T '' V)` obtained as the topological closure of the image of a
closed subspace `V : ClosedSubmodule 𝕜 U` under `T : U →L[𝕜] U`. -/
def closureMapClosedSubmodule (T : U →L[𝕜] U) (V : ClosedSubmodule 𝕜 U) : ClosedSubmodule 𝕜 U where
  toSubmodule := ((V : Submodule 𝕜 U).map (T : U →ₗ[𝕜] U)).topologicalClosure
  isClosed' := Submodule.isClosed_topologicalClosure _

theorem closureMapClosedSubmodule_def (T : U →L[𝕜] U) (V : ClosedSubmodule 𝕜 U) :
    closureMapClosedSubmodule T V =
      ⟨((V : Submodule 𝕜 U).map (T : U →ₗ[𝕜] U)).topologicalClosure,
        Submodule.isClosed_topologicalClosure _⟩ := by
  rfl

@[simp, grind =]
theorem toSubmodule_closureMapClosedSubmodule (T : U →L[𝕜] U) (V : ClosedSubmodule 𝕜 U) :
    (closureMapClosedSubmodule T V : Submodule 𝕜 U) =
      ((V : Submodule 𝕜 U).map (T : U →ₗ[𝕜] U)).topologicalClosure := by
  rfl

@[simp, grind =]
theorem mem_closureMapClosedSubmodule_iff {T : U →L[𝕜] U} {V : ClosedSubmodule 𝕜 U} {x : U} :
    x ∈ closureMapClosedSubmodule T V ↔
      x ∈ ((V : Submodule 𝕜 U).map (T : U →ₗ[𝕜] U)).topologicalClosure := Iff.rfl

/-- Every image vector `T x` with `x ∈ V` belongs to `closureMapClosedSubmodule T V`. -/
theorem map_mem_closureMapClosedSubmodule {T : U →L[𝕜] U} {V : ClosedSubmodule 𝕜 U} {x : U}
    (hx : x ∈ V) : T x ∈ closureMapClosedSubmodule T V := subset_closure ⟨x, hx, rfl⟩

/-- When `T : U →L[𝕜] U` is a unit (`IsUnit T`), `(V : Submodule 𝕜 U).map T` is already closed,
so `closureMapClosedSubmodule T V` equals `(V : Submodule 𝕜 U).map (T : U →ₗ[𝕜] U)`. -/
theorem toSubmodule_closureMapClosedSubmodule_of_isUnit {T : U →L[𝕜] U} (hT : IsUnit T)
    (V : ClosedSubmodule 𝕜 U) :
    (closureMapClosedSubmodule T V : Submodule 𝕜 U) = (V : Submodule 𝕜 U).map (T : U →ₗ[𝕜] U) := by
  obtain ⟨u, rfl⟩ := hT
  let Tinv : U →L[𝕜] U := ↑u⁻¹
  have hmap : (V : Submodule 𝕜 U).map ((u : U →L[𝕜] U) : U →ₗ[𝕜] U) =
      (V : Submodule 𝕜 U).comap (Tinv : U →ₗ[𝕜] U) := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_comap, coe_coe]
    refine ⟨?_, fun hy ↦ ⟨Tinv y, hy, DFunLike.congr_fun u.val_inv y⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (DFunLike.congr_fun u.inv_val x).symm ▸ hx
  have hclosed : IsClosed (((V : Submodule 𝕜 U).map ((u : U →L[𝕜] U) : U →ₗ[𝕜] U)) : Set U) :=
    hmap ▸ V.isClosed.preimage Tinv.continuous
  exact hclosed.submodule_topologicalClosure_eq

private lemma aestronglyMeasurable_clm_simpleFunc {Θ Z : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {A : Θ → U →L[𝕜] Z}
    (hA : ∀ g : U, AEStronglyMeasurable (fun w ↦ A w g) μ) (φ : SimpleFunc Θ U) :
    AEStronglyMeasurable (fun w ↦ A w (φ w)) μ := by
  induction φ using SimpleFunc.induction with
  | @const c s hs =>
    have heq :
        (fun w ↦ A w (SimpleFunc.piecewise s hs (SimpleFunc.const Θ c) (SimpleFunc.const Θ 0) w)) =
        s.indicator (fun w ↦ A w c) := by ext w; by_cases hw : w ∈ s <;> simp [hw]
    rw [heq]; exact (hA c).indicator hs
  | @add φ₁ φ₂ _ h₁ h₂ =>
    have heq : (fun w ↦ A w ((φ₁ + φ₂ : SimpleFunc Θ U) w)) = fun w ↦ A w (φ₁ w) + A w (φ₂ w) := by
      ext w; simp only [FunLike.coe_add, Pi.add_apply, map_add]
    rw [heq]; exact AEStronglyMeasurable.add h₁ h₂

private lemma aestronglyMeasurable_clm_apply {Θ Z : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {A : Θ → U →L[𝕜] Z}
    (hA : ∀ g : U, AEStronglyMeasurable (fun w ↦ A w g) μ) {ψ : Θ → U}
    (hψ : AEStronglyMeasurable ψ μ) : AEStronglyMeasurable (fun w ↦ A w (ψ w)) μ :=
  (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ aestronglyMeasurable_clm_simpleFunc hA (hψ.stronglyMeasurable_mk.approx n))
    (Eventually.of_forall fun w ↦
      ((A w).continuous.tendsto (hψ.mk ψ w)).comp
        (hψ.stronglyMeasurable_mk.tendsto_approx w))).congr
    (hψ.ae_eq_mk.symm.mono fun w hw ↦ congrArg (A w) hw)

section Complete

variable [CompleteSpace U]

/-- **Găvruța's Orthogonal-Projection Identity**: for every closed subspace `V` of `U` and every
bounded operator `T : U →L[𝕜] U`, `π_V ∘ T^* = π_V ∘ T^* ∘ π_{closure(T V)}`. -/
theorem starProjection_comp_adjoint_eq_comp_closureMap (T : U →L[𝕜] U)
    (V : ClosedSubmodule 𝕜 U) :
    (V : Submodule 𝕜 U).starProjection ∘L T.adjoint =
      (V : Submodule 𝕜 U).starProjection ∘L T.adjoint ∘L
        (closureMapClosedSubmodule T V : Submodule 𝕜 U).starProjection := by
  ext u
  rw [comp_apply, comp_apply, comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro v hv; rw [T.adjoint_inner_right]
  exact (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal u) (T v) (map_mem_closureMapClosedSubmodule hv)

/-- Right-absorption form `π_V ∘ T^* ∘ π_{closure(T V)} = π_V ∘ T^*`. -/
theorem starProjection_comp_adjoint_comp_closureMap_of_isUnit (T : U →L[𝕜] U)
    (V : ClosedSubmodule 𝕜 U) :
    (V : Submodule 𝕜 U).starProjection ∘L T.adjoint ∘L
        (closureMapClosedSubmodule T V : Submodule 𝕜 U).starProjection =
      (V : Submodule 𝕜 U).starProjection ∘L T.adjoint :=
  (starProjection_comp_adjoint_eq_comp_closureMap T V).symm

theorem starProjection_apply_adjoint_starProjection_closureMap (T : U →L[𝕜] U)
    (V : ClosedSubmodule 𝕜 U) (u : U) :
    (V : Submodule 𝕜 U).starProjection
        (T.adjoint ((closureMapClosedSubmodule T V : Submodule 𝕜 U).starProjection u)) =
      (V : Submodule 𝕜 U).starProjection (T.adjoint u) :=
  DFunLike.congr_fun (starProjection_comp_adjoint_comp_closureMap_of_isUnit T V) u

/-- **Isometric Projection Intertwining**: if `T.adjoint ∘L T = id`, then
`π_{closure(T V)} ∘ T = T ∘ π_V`. -/
theorem starProjection_closureMap_comp_of_adjoint_comp_self_eq_id {T : U →L[𝕜] U}
    (hT : T.adjoint ∘L T = .id 𝕜 U) (V : ClosedSubmodule 𝕜 U) :
    (closureMapClosedSubmodule T V : Submodule 𝕜 U).starProjection ∘L T =
      T ∘L (V : Submodule 𝕜 U).starProjection := by
  ext u; rw [comp_apply, comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (map_mem_closureMapClosedSubmodule (Submodule.starProjection_apply_mem _ u)) fun w hw ↦ ?_
  refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hw
  rintro _ ⟨v, hv, rfl⟩
  change ⟪T u - T ((V : Submodule 𝕜 U).starProjection u), T v⟫_𝕜 = 0
  rw [← map_sub, ← T.adjoint_inner_right, ← comp_apply, hT, id_apply]
  exact Submodule.starProjection_inner_eq_zero u v hv

/-- **Unitary Projection Intertwining**: if `T ∈ unitary (U →L[𝕜] U)`, then
`π_{closure(T V)} ∘ T = T ∘ π_V`. -/
theorem starProjection_closureMap_comp_of_mem_unitary {T : U →L[𝕜] U}
    (hT : T ∈ unitary (U →L[𝕜] U)) (V : ClosedSubmodule 𝕜 U) :
    (closureMapClosedSubmodule T V : Submodule 𝕜 U).starProjection ∘L T =
      T ∘L (V : Submodule 𝕜 U).starProjection := by
  refine starProjection_closureMap_comp_of_adjoint_comp_self_eq_id ?_ V
  simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.one_def] using (Unitary.mem_iff.mp hT).1

section MeasurabilityUnderUnits

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

private lemma opNorm_le_of_isSelfAdjoint_of_re_inner_bounds {S : U →L[𝕜] U}
    (hS : IsSelfAdjoint S) {c : ℝ} (hc : 0 ≤ c) (hlo : ∀ x : U, 0 ≤ RCLike.re ⟪S x, x⟫_𝕜)
    (hhi : ∀ x : U, RCLike.re ⟪S x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2) : ‖S‖ ≤ c := by
  rw [S.norm_eq_iSup_rayleighQuotient hS.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx, hc]
  · have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_of_nonneg (hlo x), abs_of_pos hxpos, div_le_iff₀ hxpos]
    exact hhi x

private lemma closureMap_starProjection_eq_formula {T : U →L[𝕜] U} (hT : IsUnit T)
    (V : ClosedSubmodule 𝕜 U) {M : ℝ} (hM : 0 < M)
    (hB_lt : ‖(1 : U →L[𝕜] U) - ((M⁻¹ : ℝ) : 𝕜) •
      ((V : Submodule 𝕜 U).starProjection ∘L T.adjoint ∘L T ∘L
        (V : Submodule 𝕜 U).starProjection +
        (.id 𝕜 U - (V : Submodule 𝕜 U).starProjection))‖ < 1) :
    let P : U →L[𝕜] U := (V : Submodule 𝕜 U).starProjection
    let Q : U →L[𝕜] U := P ∘L T.adjoint ∘L T ∘L P + (.id 𝕜 U - P)
    let B : U →L[𝕜] U := 1 - ((M⁻¹ : ℝ) : 𝕜) • Q
    let Qinv : U →L[𝕜] U := ((M⁻¹ : ℝ) : 𝕜) • Ring.inverse (1 - B)
    (closureMapClosedSubmodule T V : Submodule 𝕜 U).starProjection =
      T ∘L P ∘L Qinv ∘L P ∘L T.adjoint := by
  intro P Q B Qinv
  have hPP : P * P = P := (V : Submodule 𝕜 U).isIdempotentElem_starProjection
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_starProjection (V : Submodule 𝕜 U)
  have hQ_sa : Q.adjoint = Q := by
    rw [← star_eq_adjoint]
    change star (P * star T * T * P + (1 - P)) = P * star T * T * P + (1 - P)
    simp only [star_add, star_sub, star_one, star_mul, star_star, hP_sa.star_eq, mul_assoc]
  have hQP : Q * P = P * T.adjoint * T * P := by
    change (P * T.adjoint * T * P + (1 - P)) * P = P * T.adjoint * T * P
    rw [add_mul, sub_mul, one_mul]; simp only [mul_assoc]; rw [hPP, sub_self, add_zero]
  have h1B_eq : (1 : U →L[𝕜] U) - B = ((M⁻¹ : ℝ) : 𝕜) • Q :=
    sub_sub_self 1 (((M⁻¹ : ℝ) : 𝕜) • Q)
  have hu1B : IsUnit ((1 : U →L[𝕜] U) - B) := isUnit_one_sub_of_norm_lt_one hB_lt
  have hM_ne : (M : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hM.ne'
  have hMinv : ((M⁻¹ : ℝ) : 𝕜) = (M : 𝕜)⁻¹ := RCLike.ofReal_inv M
  have hQ_eq : Q = (M : 𝕜) • ((1 : U →L[𝕜] U) - B) := by
    rw [h1B_eq, hMinv, smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
  have hQinv_mul_Q : Qinv * Q = 1 := by
    rw [hQ_eq]; simp only [Qinv, hMinv, smul_mul_smul_comm, inv_mul_cancel₀ hM_ne, one_smul,
      Ring.inverse_mul_cancel _ hu1B]
  have hQ_mul_Qinv : Q * Qinv = 1 := by
    rw [hQ_eq]; simp only [Qinv, hMinv, smul_mul_smul_comm, mul_inv_cancel₀ hM_ne, one_smul,
      Ring.mul_inverse_cancel _ hu1B]
  have hQinv_sa : Qinv.adjoint = Qinv := by
    have hadj : Qinv.adjoint * Q = 1 := by
      simpa only [ContinuousLinearMap.mul_def, adjoint_comp, hQ_sa, adjoint_one] using
        congrArg adjoint hQ_mul_Qinv
    calc Qinv.adjoint = Qinv.adjoint * (Q * Qinv) := by rw [hQ_mul_Qinv, mul_one]
      _ = (Qinv.adjoint * Q) * Qinv := (mul_assoc _ _ _).symm
      _ = Qinv := by rw [hadj, one_mul]
  let R : U →L[𝕜] U := T ∘L P ∘L Qinv ∘L P ∘L T.adjoint
  have hR_mul : R = T * P * Qinv * P * T.adjoint := by
    simp only [R, ContinuousLinearMap.mul_def, comp_assoc]
  have hR_idem : IsIdempotentElem R := by
    change R * R = R; rw [hR_mul]
    calc (T * P * Qinv * P * T.adjoint) * (T * P * Qinv * P * T.adjoint)
        = T * P * Qinv * (P * T.adjoint * T * P) * Qinv * P * T.adjoint := by simp only [mul_assoc]
      _ = T * P * (Qinv * Q) * P * Qinv * P * T.adjoint := by rw [← hQP]; simp only [mul_assoc]
      _ = T * (P * P) * Qinv * P * T.adjoint := by rw [hQinv_mul_Q, mul_one]; simp only [mul_assoc]
      _ = T * P * Qinv * P * T.adjoint := by rw [hPP]
  have hR_sa : IsSelfAdjoint R := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hR_mul]
    simp only [ContinuousLinearMap.mul_def, adjoint_comp, adjoint_adjoint, hP_sa.adjoint_eq,
      hQinv_sa, comp_assoc]
  have hR_range : LinearMap.range (R : U →ₗ[𝕜] U) =
      (closureMapClosedSubmodule T V : Submodule 𝕜 U) := by
    rw [toSubmodule_closureMapClosedSubmodule_of_isUnit hT V]
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, coe_coe,
      ClosedSubmodule.mem_toSubmodule_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨P (Qinv (P (T.adjoint x))),
      Submodule.starProjection_apply_mem _ _, rfl⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩; refine ⟨T v, ?_⟩
    have hPv : P v = v := Submodule.starProjection_eq_self_iff.mpr hv
    have hstep : (T * P * Qinv * P * T.adjoint) (T (P v)) = T (P v) := by
      change ((T * P * Qinv * (P * T.adjoint * T * P)) v) = T (P v)
      rw [← hQP, ← mul_assoc (T * P * Qinv) Q P, mul_assoc (T * P) Qinv Q, hQinv_mul_Q,
        mul_one, mul_assoc T P P, hPP]; rfl
    rw [← hR_mul] at hstep; rwa [hPv] at hstep
  obtain ⟨_, hR_eq⟩ :=
    isStarProjection_iff_eq_starProjection_range.mp (⟨hR_idem, hR_sa⟩ : IsStarProjection R)
  refine Eq.trans ?_ hR_eq.symm; congr!; exact hR_range.symm

/-- **Measurability Preservation under Invertible Operators**: if `F : Θ → ClosedSubmodule 𝕜 U`
has `μ`-a.e. strongly measurable orthogonal projections `w ↦ π_{F(w)} g` for all `g : U` and
`T : U →L[𝕜] U` is invertible (`IsUnit T`), then `w ↦ π_{closure(T(F(w)))} f` is `μ`-a.e. strongly
measurable for all `f : U`. -/
theorem aestronglyMeasurable_starProjection_closureMap_of_isUnit
    {F : Θ → ClosedSubmodule 𝕜 U} {T : U →L[𝕜] U} (hT : IsUnit T)
    (hF : ∀ g : U, AEStronglyMeasurable (fun w ↦ (F w : Submodule 𝕜 U).starProjection g) μ) :
    ∀ f : U, AEStronglyMeasurable
      (fun w ↦ (closureMapClosedSubmodule T (F w) : Submodule 𝕜 U).starProjection f) μ := by
  by_cases hU : Nontrivial U
  · obtain ⟨u, rfl⟩ := hT
    let T0 : U →L[𝕜] U := u
    let Tinv : U →L[𝕜] U := ↑u⁻¹
    have hTinv_pos : 0 < ‖Tinv‖ := by
      obtain ⟨x, hx⟩ := exists_ne (0 : U)
      have hx1 : ‖x‖ ≤ ‖Tinv‖ * ‖T0 x‖ := by
        have hcomp : Tinv (T0 x) = x := DFunLike.congr_fun u.inv_val x
        simpa only [hcomp] using Tinv.le_opNorm (T0 x)
      by_contra! hle
      rw [le_antisymm hle (norm_nonneg _), zero_mul] at hx1
      exact hx (norm_le_zero_iff.mp hx1)
    let m : ℝ := min ((‖Tinv‖⁻¹) ^ 2) 1
    let M : ℝ := max (‖T0‖ ^ 2) 1
    have hm_pos : 0 < m := lt_min (sq_pos_of_pos (inv_pos.mpr hTinv_pos)) zero_lt_one
    have hm_le_one : m ≤ 1 := min_le_right _ _
    have hM_ge_one : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
    let P : Θ → U →L[𝕜] U := fun w ↦ (F w : Submodule 𝕜 U).starProjection
    let Q : Θ → U →L[𝕜] U := fun w ↦ P w ∘L T0.adjoint ∘L T0 ∘L P w + (.id 𝕜 U - P w)
    let B : Θ → U →L[𝕜] U := fun w ↦ 1 - ((M⁻¹ : ℝ) : 𝕜) • Q w
    let Qinv : Θ → U →L[𝕜] U := fun w ↦ ((M⁻¹ : ℝ) : 𝕜) • Ring.inverse (1 - B w)
    have hQ_re (w : Θ) (x : U) :
        RCLike.re ⟪Q w x, x⟫_𝕜 = ‖T0 (P w x)‖ ^ 2 + ‖(.id 𝕜 U - P w) x‖ ^ 2 := by
      have hP_sa : (P w).adjoint = P w :=
        (isSelfAdjoint_starProjection (F w : Submodule 𝕜 U)).adjoint_eq
      have h1 : ⟪(P w ∘L T0.adjoint ∘L T0 ∘L P w) x, x⟫_𝕜 = ⟪T0 (P w x), T0 (P w x)⟫_𝕜 :=
        (((P w).adjoint_inner_right _ x).symm.trans
          (by rw [hP_sa]; exact T0.adjoint_inner_left (P w x) (T0 (P w x))))
      have horth : .id 𝕜 U - P w = (F w : Submodule 𝕜 U)ᗮ.starProjection :=
        (Submodule.starProjection_orthogonal (F w : Submodule 𝕜 U)).symm
      have h2 : RCLike.re ⟪(.id 𝕜 U - P w) x, x⟫_𝕜 = ‖(.id 𝕜 U - P w) x‖ ^ 2 := by
        rw [horth, Submodule.re_inner_starProjection_eq_normSq]; rfl
      calc RCLike.re ⟪Q w x, x⟫_𝕜
          = RCLike.re ⟪(P w ∘L T0.adjoint ∘L T0 ∘L P w) x, x⟫_𝕜 +
              RCLike.re ⟪(.id 𝕜 U - P w) x, x⟫_𝕜 := by
                simp only [Q, add_apply, inner_add_left, map_add]
        _ = ‖T0 (P w x)‖ ^ 2 + ‖(.id 𝕜 U - P w) x‖ ^ 2 := by rw [h1, inner_self_eq_norm_sq, h2]
    have hpyth (w : Θ) (x : U) : ‖x‖ ^ 2 = ‖P w x‖ ^ 2 + ‖(.id 𝕜 U - P w) x‖ ^ 2 := by
      have horth : (.id 𝕜 U - P w) x = (F w : Submodule 𝕜 U)ᗮ.starProjection x := by
        rw [Submodule.starProjection_orthogonal]
      rw [horth]; exact Submodule.norm_sq_eq_add_norm_sq_starProjection x (F w : Submodule 𝕜 U)
    have hQ_bounds (w : Θ) (x : U) :
        m * ‖x‖ ^ 2 ≤ RCLike.re ⟪Q w x, x⟫_𝕜 ∧ RCLike.re ⟪Q w x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2 := by
      rw [hQ_re w x, hpyth w x]
      refine ⟨?_, ?_⟩
      · have hlow_y : ‖Tinv‖⁻¹ * ‖P w x‖ ≤ ‖T0 (P w x)‖ := by
          rw [inv_mul_le_iff₀ hTinv_pos]
          have hcomp : Tinv (T0 (P w x)) = P w x := DFunLike.congr_fun u.inv_val (P w x)
          simpa only [hcomp] using Tinv.le_opNorm (T0 (P w x))
        have hlow_sq : m * ‖P w x‖ ^ 2 ≤ ‖T0 (P w x)‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
            ((mul_pow _ _ 2).symm.le.trans (pow_le_pow_left₀ (by positivity) hlow_y 2))
        have hlow_orth : m * ‖(.id 𝕜 U - P w) x‖ ^ 2 ≤ ‖(.id 𝕜 U - P w) x‖ ^ 2 := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hm_le_one (sq_nonneg ‖(.id 𝕜 U - P w) x‖)
        linarith
      · have hhi_sq : ‖T0 (P w x)‖ ^ 2 ≤ M * ‖P w x‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (T0.le_opNorm (P w x)) 2).trans
            ((mul_pow _ _ 2).le.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        have hhi_orth : ‖(.id 𝕜 U - P w) x‖ ^ 2 ≤ M * ‖(.id 𝕜 U - P w) x‖ ^ 2 := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hM_ge_one (sq_nonneg ‖(.id 𝕜 U - P w) x‖)
        linarith
    have hB_lt (w : Θ) : ‖B w‖ < 1 := by
      have hP_sa : IsSelfAdjoint (P w) := isSelfAdjoint_starProjection (F w : Submodule 𝕜 U)
      have hQ_sa : IsSelfAdjoint (Q w) := by
        rw [IsSelfAdjoint]
        change star (P w * star T0 * T0 * P w + (1 - P w)) =
          P w * star T0 * T0 * P w + (1 - P w)
        simp only [star_add, star_sub, star_one, star_mul, star_star, hP_sa.star_eq, mul_assoc]
      have hB_sa : IsSelfAdjoint (B w) := by
        rw [IsSelfAdjoint]
        simp only [B, star_sub, star_one, star_smul, hQ_sa.star_eq, RCLike.star_def,
          RCLike.conj_ofReal]
      have hre_B (x : U) : RCLike.re ⟪B w x, x⟫_𝕜 = ‖x‖ ^ 2 - M⁻¹ * RCLike.re ⟪Q w x, x⟫_𝕜 := by
        simp only [B, ContinuousLinearMap.one_def, sub_apply, id_apply, smul_apply,
          inner_sub_left, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
          inner_self_eq_norm_sq, map_sub]
      have h1mM : 0 ≤ 1 - m / M :=
        sub_nonneg.mpr ((div_le_one hM_pos).mpr (hm_le_one.trans hM_ge_one))
      have hle : ‖B w‖ ≤ 1 - m / M :=
        opNorm_le_of_isSelfAdjoint_of_re_inner_bounds hB_sa h1mM
          (fun x ↦ by
            rw [hre_B x, sub_nonneg]
            exact (inv_mul_le_iff₀ hM_pos).mpr (hQ_bounds w x).2)
          (fun x ↦ by
            rw [hre_B x, sub_mul, one_mul, div_eq_inv_mul, mul_assoc]
            linarith [mul_le_mul_of_nonneg_left (hQ_bounds w x).1 (inv_nonneg.mpr hM_pos.le)])
      exact hle.trans_lt (sub_lt_self 1 (div_pos hm_pos hM_pos))
    have hB_meas (g : U) : AEStronglyMeasurable (fun w ↦ B w g) μ :=
      aestronglyMeasurable_const.sub
        (((aestronglyMeasurable_clm_apply hF
            ((T0.adjoint ∘L T0).continuous.comp_aestronglyMeasurable (hF g))).add
          (aestronglyMeasurable_const.sub (hF g))).const_smul ((M⁻¹ : ℝ) : 𝕜))
    have hBpow_meas (k : ℕ) : ∀ g : U, AEStronglyMeasurable (fun w ↦ (B w ^ k) g) μ := by
      induction k with
      | zero => exact fun _ ↦ aestronglyMeasurable_const
      | succ k ih =>
        intro g
        have heq : (fun w ↦ (B w ^ (k + 1)) g) = fun w ↦ B w ((B w ^ k) g) := by
          ext w; rw [pow_succ']; rfl
        rw [heq]; exact aestronglyMeasurable_clm_apply hB_meas (ih g)
    have hQinv_meas (g : U) : AEStronglyMeasurable (fun w ↦ Qinv w g) μ :=
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hBpow_meas k g)
        (Eventually.of_forall fun w ↦
          ((ContinuousLinearMap.apply 𝕜 U g).hasSum
            (hasSum_geom_series_inverse (B w) (hB_lt w))).tendsto_sum_nat)).const_smul
        ((M⁻¹ : ℝ) : 𝕜)
    intro f
    have hform :
        (fun w ↦
          (closureMapClosedSubmodule (u : U →L[𝕜] U) (F w) : Submodule 𝕜 U).starProjection f) =
          fun w ↦ T0 (P w (Qinv w (P w (T0.adjoint f)))) :=
      funext fun w ↦
        DFunLike.congr_fun (closureMap_starProjection_eq_formula u.isUnit (F w) hM_pos (hB_lt w)) f
    rw [hform]
    exact T0.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_clm_apply hF
        (aestronglyMeasurable_clm_apply hQinv_meas (hF (T0.adjoint f))))
  · rw [not_nontrivial_iff_subsingleton] at hU
    intro f
    have heq : (fun w ↦ (closureMapClosedSubmodule T (F w) : Submodule 𝕜 U).starProjection f) =
        fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ 0
    rw [heq]; exact aestronglyMeasurable_const

end MeasurabilityUnderUnits

end Complete

end ClosedSubspaceImage

/-! ### Section 1D: Weighted projection families and subspace bridges -/

section WeightedProjAndBridges

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)] [∀ w, InnerProductSpace 𝕜 (U_w w)]

/-- Restriction of an ambient operator family `χ : ∀ w, U →L[𝕜] U_w w` to `↥(F w)`. -/
def restrictSubspaceOp (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (w : Θ) : ↥(F w) →L[𝕜] U_w w :=
  (χ w) ∘L (F w : Submodule 𝕜 U).subtypeL

theorem restrictSubspaceOp_def (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (w : Θ) : restrictSubspaceOp F χ w = (χ w) ∘L (F w : Submodule 𝕜 U).subtypeL := by
  rfl

@[simp, grind =]
theorem restrictSubspaceOp_apply (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (w : Θ) (x : ↥(F w)) : restrictSubspaceOp F χ w x = χ w (x : U) := by
  rfl

section CompleteU

variable [CompleteSpace U]

/-- The **weighted subspace-projection operator family**
`w ↦ (v w : 𝕜) • (χ w ∘L π_{F(w)}) : U →L[𝕜] U_w w`. -/
@[expose] noncomputable def weightedProjFamily (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (w : Θ) : U →L[𝕜] U_w w :=
  (v w : 𝕜) • ((χ w) ∘L (F w : Submodule 𝕜 U).starProjection)

theorem weightedProjFamily_def (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (w : Θ) :
    weightedProjFamily F χ v w = (v w : 𝕜) • ((χ w) ∘L (F w : Submodule 𝕜 U).starProjection) := by
  rfl

@[simp, grind =]
theorem weightedProjFamily_apply (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (w : Θ) (f : U) :
    weightedProjFamily F χ v w f = (v w : 𝕜) • χ w ((F w : Submodule 𝕜 U).starProjection f) := by
  rfl

/-- Squared norm identity for `weightedProjFamily`. -/
theorem norm_weightedProjFamily_apply_sq (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (w : Θ) (f : U) :
    ‖weightedProjFamily F χ v w f‖ ^ 2 =
      (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 := by
  rw [weightedProjFamily_apply, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- Fiberwise Hilbert adjoint of `weightedProjFamily`. -/
theorem adjoint_weightedProjFamily [∀ w, CompleteSpace (U_w w)] (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (w : Θ) :
    (weightedProjFamily F χ v w).adjoint =
      (v w : 𝕜) • ((F w : Submodule 𝕜 U).starProjection ∘L (χ w).adjoint) := by
  rw [weightedProjFamily_def, map_smulₛₗ adjoint, RCLike.conj_ofReal, adjoint_comp,
    (isSelfAdjoint_starProjection (F w : Submodule 𝕜 U)).adjoint_eq]

@[simp, grind =]
theorem adjoint_weightedProjFamily_apply [∀ w, CompleteSpace (U_w w)]
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (w : Θ) (y : U_w w) :
    (weightedProjFamily F χ v w).adjoint y =
      (v w : 𝕜) • (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint y) := by
  rw [adjoint_weightedProjFamily, smul_apply, comp_apply]

/-- Extension of `χ₀ : ∀ w, ↥(F w) →L[𝕜] U_w w` to `U` via `orthogonalProjectionOnto`. -/
noncomputable def extendSubspaceOp (F : Θ → ClosedSubmodule 𝕜 U)
    (χ₀ : ∀ w : Θ, ↥(F w) →L[𝕜] U_w w) (w : Θ) : U →L[𝕜] U_w w :=
  (χ₀ w) ∘L (F w : Submodule 𝕜 U).orthogonalProjectionOnto

theorem extendSubspaceOp_def (F : Θ → ClosedSubmodule 𝕜 U) (χ₀ : ∀ w : Θ, ↥(F w) →L[𝕜] U_w w)
    (w : Θ) :
    extendSubspaceOp F χ₀ w = (χ₀ w) ∘L (F w : Submodule 𝕜 U).orthogonalProjectionOnto := by
  rfl

@[simp, grind =]
theorem extendSubspaceOp_apply (F : Θ → ClosedSubmodule 𝕜 U) (χ₀ : ∀ w : Θ, ↥(F w) →L[𝕜] U_w w)
    (w : Θ) (f : U) :
    extendSubspaceOp F χ₀ w f = χ₀ w ((F w : Submodule 𝕜 U).orthogonalProjectionOnto f) := by
  rfl

@[simp]
theorem restrictSubspaceOp_extendSubspaceOp (F : Θ → ClosedSubmodule 𝕜 U)
    (χ₀ : ∀ w : Θ, ↥(F w) →L[𝕜] U_w w) :
    restrictSubspaceOp F (extendSubspaceOp F χ₀) = χ₀ := by
  ext w x; rw [restrictSubspaceOp_apply, extendSubspaceOp_apply]
  congr 1; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

@[simp]
theorem extendSubspaceOp_comp_starProjection (F : Θ → ClosedSubmodule 𝕜 U)
    (χ₀ : ∀ w : Θ, ↥(F w) →L[𝕜] U_w w) (w : Θ) :
    (extendSubspaceOp F χ₀ w) ∘L (F w : Submodule 𝕜 U).starProjection =
      extendSubspaceOp F χ₀ w := by
  ext f; rw [comp_apply, extendSubspaceOp_apply, extendSubspaceOp_apply]
  congr 1; ext
  simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)

@[simp]
theorem weightedProjFamily_extendSubspaceOp (F : Θ → ClosedSubmodule 𝕜 U)
    (χ₀ : ∀ w : Θ, ↥(F w) →L[𝕜] U_w w) (v : Θ → ℝ) :
    weightedProjFamily F (extendSubspaceOp F χ₀) v =
      fun w ↦ (v w : 𝕜) • extendSubspaceOp F χ₀ w := by
  ext w f; simp only [weightedProjFamily_def, extendSubspaceOp_comp_starProjection]

/-- Pushing `F` forward along `T` and replacing `χ w` by `χ w ∘L π_{F(w)} ∘L T.adjoint` precomposes
`weightedProjFamily F χ v` with `T.adjoint`. -/
theorem weightedProjFamily_closureMap_comp_adjoint (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (T : U →L[𝕜] U) :
    weightedProjFamily (fun w ↦ closureMapClosedSubmodule T (F w))
        (fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L T.adjoint) v =
      fun w ↦ (weightedProjFamily F χ v w) ∘L T.adjoint := by
  ext w f
  simp only [weightedProjFamily_apply, comp_apply,
    starProjection_apply_adjoint_starProjection_closureMap]

end CompleteU

end WeightedProjAndBridges

end Papers.arxiv_2306_03108
