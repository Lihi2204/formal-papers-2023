module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, Thomas Ransford,
   "Asymptotically equicontinuous sequences of operators and a Banach-Steinhaus type theorem",
   arXiv:2302.06722, https://arxiv.org/abs/2302.06722v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2302_06722.AsymptoticEquicontinuity

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Norm and Weak Banach–Steinhaus Theorems on Dense Subsets

Formalization of Theorem 1.1 (, `main.tex:75–83, 91–92`), Corollary 1.3
(, `main.tex:109–131`), and the weak-$*$ equicontinuous dense-convergence remark
(`main.tex:155–158`) from Section 1 of Mashreghi and Ransford (`arXiv:2302.06722`).

## Main declarations

* `tendsto_iff_tendsto_dense_and_bddAbove_norm`,
  `tendsto_iff_tendsto_dense_and_bddAbove_norm_one_based`
* `dense_span_of_dense_weakSpace`, `bddAbove_norm_of_forall_tendsto_weakSpace`,
  `tendsto_weakSpace_iff_tendsto_dense_and_bddAbove_norm`,
  `tendsto_weakSpace_iff_tendsto_dense_and_bddAbove_norm_one_based`
* `tendsto_weakDual_of_dense_of_isEquicontinuousAtZero`,
  `tendsto_weakDual_of_dense_of_equicontinuous`
* `witness_normAndWeakBanachSteinhaus`
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2302_06722

/-! ### 1. Norm Banach–Steinhaus dense-convergence theorem -/

section NormBanachSteinhaus

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Norm Banach–Steinhaus dense-convergence theorem**: for continuous linear maps
`T : ℕ → X →L[𝕜] Y` and `g : X →L[𝕜] Y` from a Banach space `X` into a normed space `Y` and a
dense subset `D ⊆ X`, `T n x → g x` for all `x ∈ X` if and only if `T n x → g x` for all `x ∈ D`
and `sup_n ‖T n‖ < ∞`. -/
theorem tendsto_iff_tendsto_dense_and_bddAbove_norm
    {D : Set X} (hD : Dense D) (T : ℕ → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun n ↦ T n x) atTop (𝓝 (g x))) ∧
        BddAbove (Set.range fun n ↦ ‖T n‖) := by
  rw [tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq hD T g,
    isAsymptoticallyEquicontinuousSeq_iff_bddAbove_norm]

/-- Variant of the norm Banach–Steinhaus dense-convergence theorem indexed explicitly over
`n ≥ 1`. -/
theorem tendsto_iff_tendsto_dense_and_bddAbove_norm_one_based
    {D : Set X} (hD : Dense D) (T : ℕ → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ T n.1 x) atTop (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ T n.1 x) atTop (𝓝 (g x))) ∧
        BddAbove (Set.range fun n ↦ ‖T n‖) := by
  rw [tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuousSeq_one_based hD T g,
    isAsymptoticallyEquicontinuousSeq_iff_bddAbove_norm]

end NormBanachSteinhaus

/-! ### 2. Weak-topology dense-convergence corollary -/

section WeakHelpers

variable {𝕜 X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If `D ⊆ X` is weakly dense (i.e., `toWeakSpace 𝕜 X '' D` is dense in `WeakSpace 𝕜 X`), then
its `𝕜`-linear span `Submodule.span 𝕜 D` is norm-dense in `X`. -/
theorem dense_span_of_dense_weakSpace {D : Set X} (hD : Dense (toWeakSpace 𝕜 X '' D)) :
    Dense (Submodule.span 𝕜 D : Set X) := by
  have hsub_weak : closure (toWeakSpace 𝕜 X '' D) ⊆
      closure (toWeakSpace 𝕜 X '' (Submodule.span 𝕜 D : Set X)) :=
    closure_mono (Set.image_mono (Submodule.subset_span (R := 𝕜) (s := D)))
  rw [hD.closure_eq, Set.univ_subset_iff] at hsub_weak
  let _ : Module ℝ X := RestrictScalars.module ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hclos := ((Submodule.span 𝕜 D).restrictScalars ℝ).convex.toWeakSpace_closure (𝕜 := 𝕜)
  rw [Submodule.coe_restrictScalars, hsub_weak] at hclos
  rw [dense_iff_closure_eq]; ext x
  simp only [Set.mem_univ, iff_true]
  have hx : toWeakSpace 𝕜 X x ∈ (Set.univ : Set (WeakSpace 𝕜 X)) := Set.mem_univ _
  rw [← hclos] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  exact (toWeakSpace 𝕜 X).injective hyx ▸ hy

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Pointwise weak convergence of a sequence of continuous linear maps `T : ℕ → X →L[𝕜] Y` on a
Banach domain `X` implies uniform norm boundedness `sup_n ‖T n‖ < ∞`. -/
theorem bddAbove_norm_of_forall_tendsto_weakSpace [CompleteSpace X]
    {T : ℕ → X →L[𝕜] Y} {g : X →L[𝕜] Y}
    (h : ∀ x : X, Tendsto (fun n ↦ toWeakSpace 𝕜 Y (T n x)) atTop (𝓝 (toWeakSpace 𝕜 Y (g x)))) :
    BddAbove (Set.range fun n ↦ ‖T n‖) := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) fun x ↦ by
    obtain ⟨R, hR⟩ := ((h x).isBounded_range_of_toWeakSpace).subset_closedBall 0
    refine ⟨max R 0, fun n ↦ ?_⟩
    have hmem : T n x ∈ Metric.closedBall (0 : Y) R := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

end WeakHelpers

section WeakBanachSteinhaus

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Weak Banach–Steinhaus dense-convergence corollary**: for continuous linear maps
`T : ℕ → X →L[𝕜] Y` and `g : X →L[𝕜] Y` from a Banach space `X` into a normed space `Y` and a
weakly dense subset `D ⊆ X`, `T n x → g x` weakly for all `x ∈ X` if and only if `T n x → g x`
weakly for all `x ∈ D` and `sup_n ‖T n‖ < ∞`. -/
theorem tendsto_weakSpace_iff_tendsto_dense_and_bddAbove_norm
    {D : Set X} (hD : Dense (toWeakSpace 𝕜 X '' D)) (T : ℕ → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun n ↦ toWeakSpace 𝕜 Y (T n x)) atTop (𝓝 (toWeakSpace 𝕜 Y (g x)))) ↔
      (∀ x ∈ D, Tendsto (fun n ↦ toWeakSpace 𝕜 Y (T n x)) atTop (𝓝 (toWeakSpace 𝕜 Y (g x)))) ∧
        BddAbove (Set.range fun n ↦ ‖T n‖) := by
  constructor
  · intro h
    exact ⟨fun x _ ↦ h x, bddAbove_norm_of_forall_tendsto_weakSpace h⟩
  · rintro ⟨hD_conv, ⟨C, hC⟩⟩ x
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    let convSub : Submodule 𝕜 X :=
      { carrier := { z : X | Tendsto (fun n ↦ φ (T n z)) atTop (𝓝 (φ (g z))) }
        add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
          simpa only [Set.mem_ofPred_eq, map_add] using hz₁.add hz₂
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, map_zero, tendsto_const_nhds]
        smul_mem' := fun c {z} hz ↦ by
          simpa only [Set.mem_ofPred_eq, map_smul] using hz.const_smul c }
    have hD_sub : D ⊆ (convSub : Set X) := by
      intro z hz
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hD_conv z hz)) φ
    have hspan_sub : (Submodule.span 𝕜 D : Set X) ⊆ (convSub : Set X) :=
      Submodule.span_le.mpr hD_sub
    have hspan_dense : Dense (Submodule.span 𝕜 D : Set X) :=
      dense_span_of_dense_weakSpace hD
    have hbdd_φ : BddAbove (Set.range fun n ↦ ‖φ.comp (T n)‖) := by
      refine ⟨‖φ‖ * max C 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hTn : ‖T n‖ ≤ max C 0 := (hC ⟨n, rfl⟩).trans (le_max_left C 0)
      exact (ContinuousLinearMap.opNorm_comp_le φ (T n)).trans
        (mul_le_mul_of_nonneg_left hTn (norm_nonneg φ))
    have hnorm := (tendsto_iff_tendsto_dense_and_bddAbove_norm hspan_dense
      (fun n ↦ φ.comp (T n)) (φ.comp g)).mpr ⟨fun z hz ↦ hspan_sub hz, hbdd_φ⟩
    simpa only [ContinuousLinearMap.comp_apply] using hnorm x

private lemma tendsto_one_based_iff {α : Type*} [TopologicalSpace α] (f : ℕ → α) (a : α) :
    Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ f n.1) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 a) := by
  rw [tendsto_nhds, tendsto_nhds]
  refine ⟨fun h U hU ha ↦ ?_, fun h U hU ha ↦ ?_⟩
  · obtain ⟨⟨N, hN1⟩, hN⟩ := eventually_atTop.mp (h U hU ha)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN ⟨n, hN1.trans hn⟩ hn⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h U hU ha)
    exact eventually_atTop.mpr ⟨⟨max N 1, le_max_right N 1⟩,
      fun n hn ↦ hN n.1 ((le_max_left N 1).trans hn)⟩

/-- Variant of the weak Banach–Steinhaus dense-convergence corollary indexed explicitly over
`n ≥ 1`. -/
theorem tendsto_weakSpace_iff_tendsto_dense_and_bddAbove_norm_one_based
    {D : Set X} (hD : Dense (toWeakSpace 𝕜 X '' D)) (T : ℕ → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x : X, Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ toWeakSpace 𝕜 Y (T n.1 x))
        atTop (𝓝 (toWeakSpace 𝕜 Y (g x)))) ↔
      (∀ x ∈ D, Tendsto (fun n : {n : ℕ // 1 ≤ n} ↦ toWeakSpace 𝕜 Y (T n.1 x))
          atTop (𝓝 (toWeakSpace 𝕜 Y (g x)))) ∧
        BddAbove (Set.range fun n ↦ ‖T n‖) := by
  have h1 (x : X) := tendsto_one_based_iff (fun n ↦ toWeakSpace 𝕜 Y (T n x)) (toWeakSpace 𝕜 Y (g x))
  simp only [h1]; exact tendsto_weakSpace_iff_tendsto_dense_and_bddAbove_norm hD T g

end WeakBanachSteinhaus

/-! ### 3. Weak-* equicontinuous dense convergence -/

section WeakStarEquicontinuous

variable {𝕜 E F : Type*} [CommRing 𝕜]
  [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Weak-$*$ equicontinuity at zero together with pointwise weak-$*$ convergence on a weak-$*$
dense subset `D ⊆ WeakDual 𝕜 E` implies pointwise weak-$*$ convergence everywhere. -/
theorem tendsto_weakDual_of_dense_of_isEquicontinuousAtZero
    {D : Set (WeakDual 𝕜 E)} (hD : Dense D)
    {T : ℕ → WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 F} {g : WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 F}
    (heq : LocallyConvex.IsEquicontinuousAtZero (fun n φ ↦ T n φ))
    (hconv : ∀ φ ∈ D, Tendsto (fun n ↦ T n φ) atTop (𝓝 (g φ))) :
    ∀ φ, Tendsto (fun n ↦ T n φ) atTop (𝓝 (g φ)) :=
  (LocallyConvex.tendsto_weakDual_iff_dense_and_isAsymptoticallyEquicontinuous hD T g).mpr
    ⟨hconv, heq.isAsymptoticallyEquicontinuous atTop⟩

/-- Weak-$*$ equicontinuity (with respect to the canonical additive uniformity on `WeakDual 𝕜 F`)
together with pointwise weak-$*$ convergence on a weak-$*$ dense subset `D ⊆ WeakDual 𝕜 E` implies
pointwise weak-$*$ convergence everywhere. -/
theorem tendsto_weakDual_of_dense_of_equicontinuous
    {D : Set (WeakDual 𝕜 E)} (hD : Dense D)
    {T : ℕ → WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 F} {g : WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 F}
    (heq : @Equicontinuous ℕ (WeakDual 𝕜 E) (WeakDual 𝕜 F) _
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 F))
      (fun n (φ : WeakDual 𝕜 E) ↦ T n φ))
    (hconv : ∀ φ ∈ D, Tendsto (fun n ↦ T n φ) atTop (𝓝 (g φ))) :
    ∀ φ, Tendsto (fun n ↦ T n φ) atTop (𝓝 (g φ)) := by
  let _ : UniformSpace (WeakDual 𝕜 F) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 F)
  have _ : IsUniformAddGroup (WeakDual 𝕜 F) := isUniformAddGroup_of_addCommGroup
  exact tendsto_weakDual_of_dense_of_isEquicontinuousAtZero hD
    ((LocallyConvex.isEquicontinuousAtZero_iff_equicontinuous
      (fun n ↦ (T n).toAddMonoidHom)).mpr heq) hconv

end WeakStarEquicontinuous

/-! ### 4. Joint non-degenerate witness -/

section Witnesses

/-- Unconditional non-degenerate joint witness verifying Theorem 1.1, Corollary 1.3, and
`tendsto_weakDual_of_dense_of_isEquicontinuousAtZero` on `ℝ` and `WeakDual ℝ ℝ`. -/
theorem witness_normAndWeakBanachSteinhaus :
    ∃ (D : Set ℝ) (T : ℕ → ℝ →L[ℝ] ℝ)
      (D_star : Set (WeakDual ℝ ℝ)) (S : ℕ → WeakDual ℝ ℝ →L[ℝ] WeakDual ℝ ℝ),
      Dense D ∧ D ≠ Set.univ ∧ T 0 ≠ T 1 ∧
        ((∀ x ∈ D, Tendsto (fun n ↦ T n x) atTop (𝓝 0)) ∧ BddAbove (Set.range fun n ↦ ‖T n‖)) ∧
        (∀ x : ℝ, Tendsto (fun n ↦ T n x) atTop (𝓝 0)) ∧ Dense (toWeakSpace ℝ ℝ '' D) ∧
        (∀ x : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (T n x)) atTop (𝓝 (toWeakSpace ℝ ℝ 0))) ∧
        Dense D_star ∧ D_star ≠ Set.univ ∧ S 0 ≠ S 1 ∧
        LocallyConvex.IsEquicontinuousAtZero (fun n φ ↦ S n φ) ∧
        (∀ φ ∈ D_star, Tendsto (fun n ↦ S n φ) atTop (𝓝 0)) ∧
        (∀ φ : WeakDual ℝ ℝ, Tendsto (fun n ↦ S n φ) atTop (𝓝 0)) := by
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let c : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let T : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ c n • ContinuousLinearMap.id ℝ ℝ
  let e : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  let D_star : Set (WeakDual ℝ ℝ) := Set.range fun q : ℚ ↦ (q : ℝ) • e
  let S : ℕ → WeakDual ℝ ℝ →L[ℝ] WeakDual ℝ ℝ :=
    fun n ↦ c n • ContinuousLinearMap.id ℝ (WeakDual ℝ ℝ)
  have hc_le (n : ℕ) : ‖c n‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have h0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : Dense D := Rat.denseRange_cast
  have hD_ne : D ≠ Set.univ := fun h ↦
    irrational_sqrt_two ((Set.ext_iff.mp h (Real.sqrt 2)).mpr (Set.mem_univ _))
  have hT_ne : T 0 ≠ T 1 := fun h ↦ by
    have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h; norm_num [T, c] at h1
  have hT_D : ∀ x ∈ D, Tendsto (fun n ↦ T n x) atTop (𝓝 0) := fun x _ ↦ by
    simpa only [T, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      zero_mul] using h0.mul_const x
  have hT_bdd : BddAbove (Set.range fun n ↦ ‖T n‖) := ⟨1, by
    rintro _ ⟨n, rfl⟩; simpa only [T, norm_smul, ContinuousLinearMap.norm_id,
      mul_one] using hc_le n⟩
  have hD_weak : Dense (toWeakSpace ℝ ℝ '' D) := by
    have hdr : DenseRange ((toWeakSpace ℝ ℝ) ∘ ((↑) : ℚ → ℝ)) :=
      (toWeakSpace ℝ ℝ).surjective.denseRange.comp Rat.denseRange_cast
        (toWeakSpaceCLM ℝ ℝ).continuous
    simpa only [DenseRange, Set.range_comp, D] using hdr
  have hD_star : Dense D_star := by
    have hsurj : Function.Surjective (fun r : ℝ ↦ r • e) := fun φ ↦
      ⟨φ 1, DFunLike.ext _ _ fun x ↦ by
        have hx : φ x = φ (x • (1 : ℝ)) := by simp
        rw [hx, map_smul, smul_eq_mul, mul_comm]; rfl⟩
    exact hsurj.denseRange.comp Rat.denseRange_cast (continuous_id.smul continuous_const)
  have hD_star_ne : D_star ≠ Set.univ := fun h ↦ by
    obtain ⟨q, hq⟩ := (Set.ext_iff.mp h (Real.sqrt 2 • e)).mpr (Set.mem_univ _)
    have h1 : (q : ℝ) = Real.sqrt 2 := by
      have h0 := congrArg (fun ψ : WeakDual ℝ ℝ ↦ ψ 1) hq
      change (q : ℝ) * (1 : ℝ) = Real.sqrt 2 * (1 : ℝ) at h0
      simpa only [mul_one] using h0
    exact irrational_sqrt_two ⟨q, h1⟩
  have hS_ne : S 0 ≠ S 1 := fun h ↦ by
    have h1 := congrArg (fun f : WeakDual ℝ ℝ →L[ℝ] WeakDual ℝ ℝ ↦ f e 1) h
    change c 0 * (1 : ℝ) = c 1 * (1 : ℝ) at h1
    norm_num [c] at h1
  have hS_eq : LocallyConvex.IsEquicontinuousAtZero (fun n φ ↦ S n φ) := by
    rw [LocallyConvex.isEquicontinuousAtZero_def]; intro V hV
    obtain ⟨U, ⟨hU0, hUbal⟩, hUV⟩ := (nhds_basis_balanced ℝ (WeakDual ℝ ℝ)).mem_iff.mp hV
    exact ⟨U, hU0, fun φ hφ n ↦ hUV (hUbal.smul_mem (hc_le n) hφ)⟩
  have hS_D : ∀ φ ∈ D_star, Tendsto (fun n ↦ S n φ) atTop (𝓝 0) := fun φ _ ↦ by
    simpa only [S, smul_apply, ContinuousLinearMap.id_apply, zero_smul] using h0.smul_const φ
  exact ⟨D, T, D_star, S, hD, hD_ne, hT_ne, ⟨hT_D, hT_bdd⟩,
    (tendsto_iff_tendsto_dense_and_bddAbove_norm hD T 0).mpr ⟨hT_D, hT_bdd⟩, hD_weak,
    (tendsto_weakSpace_iff_tendsto_dense_and_bddAbove_norm hD_weak T 0).mpr
      ⟨fun x hx ↦ (toWeakSpaceCLM ℝ ℝ).continuous.continuousAt.tendsto.comp (hT_D x hx), hT_bdd⟩,
    hD_star, hD_star_ne, hS_ne, hS_eq, hS_D,
    tendsto_weakDual_of_dense_of_isEquicontinuousAtZero (g := 0) hD_star hS_eq hS_D⟩

end Witnesses

end Papers.arxiv_2302_06722
