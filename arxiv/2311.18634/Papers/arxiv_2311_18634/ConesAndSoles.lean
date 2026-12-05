module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Aubrun, Jing Bai, "Maximal
   exponent of the Lorentz cones", arXiv:2311.18634, https://arxiv.org/abs/2311.18634, DOI:
   https://doi.org/10.5802/crmath.649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18634.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Optimization.Conic.ProperCone
import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Proper Cones, Duality, Krein–Rutman, Soles, and Lorentz Cones

This module formalizes Section 1 of Aubrun and Bai, *Maximal exponent of the Lorentz cones*
(`arXiv:2311.18634`), using standard Lean axioms:

## Main declarations

* `IsProperCone.toIsSolidCone`, `mem_interior_iff_forall_dualCone_pos`,
  `mem_interior_dualCone_iff_forall_cone_pos`, and `IsProperCone.dualCone_isProperCone`:
  solidity, dual cone properness, and dual interior characterizations for proper cones.
* `isConePositive_adjoint_iff`, `isStrictlyConePositive_adjoint_iff`,
  `isConePrimitive_adjoint_iff`, `maximalExponent_dualCone`, and
  `exists_dual_eigenvector_of_isConePrimitive`: adjoint invariances and the finite-dimensional
  Krein–Rutman dual eigenvector corollary.
* `prop_sup_over_soles` and `exists_conePrimitive_of_sole`: characterization of `γ(C)` as the
  supremum of `γ_aff(K)` over soles `K` of `C`.
* `isProperCone_lorentzCone`, `lorentzCone_selfDual`, `lorentzCone_sole_affineEquiv_unitBall`,
  `maximalExponent_lorentzCone_succ_eq_affine`, and `maximalExponent_lorentzCone_one`:
  self-duality of `lorentzCone n` and continuous affine equivalence of every sole of
  `lorentzCone (n + 1)` with `unitBall n` via Lorentz boosts.

## Source correspondence

* Section 1 (`section:background`, `main.tex:129-186`): Proposition 1 (`prop:sup-over-soles`,
  `eq:sup-over-soles`, `main.tex:167-171`) and affine equivalence of soles of `L_{n+1}` with `B_n`
  (`main.tex:180`).

## Formalization Notes

* None.
-/

namespace Papers.arxiv_2311_18634

public section

noncomputable section

private lemma mem_interior_iff_of_homeomorph {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {s : Set α} {t : Set β} (hst : ∀ x, h x ∈ t ↔ x ∈ s)
    (x : α) : x ∈ interior s ↔ h x ∈ interior t := by
  have himg : h '' s = t := by
    ext y
    exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ (hst a).mpr ha,
      fun hy ↦ ⟨h.symm y, (hst _).mp (by simpa using hy), h.apply_symm_apply y⟩⟩
  rw [← himg, ← h.image_interior]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ h.injective hax ▸ ha⟩

private abbrev Euc (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

private def toEuclidean (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] Euc V :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

private def precompEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : StrongDual ℝ (Euc V) ≃L[ℝ] StrongDual ℝ V where
  toFun g := g.comp (toEuclidean V).toContinuousLinearMap
  invFun f := f.comp (toEuclidean V).symm.toContinuousLinearMap
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  left_inv g := by ext y; simp
  right_inv f := by ext x; simp
  continuous_toFun :=
    (ContinuousLinearMap.precomp ℝ (toEuclidean V).toContinuousLinearMap).continuous
  continuous_invFun :=
    (ContinuousLinearMap.precomp ℝ (toEuclidean V).symm.toContinuousLinearMap).continuous

private def euclideanToDual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Euc V ≃L[ℝ] StrongDual ℝ V :=
  (InnerProductSpace.toDual ℝ (Euc V)).toContinuousLinearEquiv.trans (precompEquiv V)

private lemma euclideanToDual_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (y : Euc V) (x : V) :
    euclideanToDual V y x = inner ℝ y (toEuclidean V x) := by
  change (InnerProductSpace.toDual ℝ (Euc V) y) (toEuclidean V x) = inner ℝ y (toEuclidean V x)
  exact InnerProductSpace.toDual_apply_apply

/-! ### Proper cones, duality, and interior characterization -/

section ProperConeDuality

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma isProperConvexCone_of_isProperCone {C : Set V} (hC : IsProperCone C) :
    IsProperConvexCone C := by
  rw [isProperConvexCone_iff]
  exact ⟨hC.isClosed, hC.convex, hC.zero_mem, fun c hc x hx ↦ hC.smul_mem hx hc,
    fun x hx hnx ↦ hC.salient hx hnx⟩

private lemma isTotalCone_of_isProperCone {C : Set V} (hC : IsProperCone C) :
    IsTotalCone C := by
  rw [isTotalCone_iff]
  refine ⟨isProperConvexCone_of_isProperCone hC, ?_⟩
  have huniv : {z : V | ∃ x ∈ C, ∃ y ∈ C, z = x - y} = Set.univ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hC.generating v
  rw [huniv]; exact dense_univ

variable [FiniteDimensional ℝ V]

private def toProperCone {C : Set V} (hC : IsProperCone C) : ProperCone ℝ (Euc V) where
  carrier := (toEuclidean V).symm ⁻¹' C
  add_mem' hx hy := by
    change (toEuclidean V).symm (_ + _) ∈ C; rw [map_add]; exact hC.add_mem hx hy
  smul_mem' c _ hx := by
    change (toEuclidean V).symm ((c : ℝ) • _) ∈ C; rw [map_smul]; exact hC.smul_mem hx c.2
  zero_mem' := by change (toEuclidean V).symm 0 ∈ C; rw [map_zero]; exact hC.zero_mem
  isClosed' := hC.isClosed.preimage (toEuclidean V).symm.continuous

private lemma toEuclidean_mem_toProperCone_iff {C : Set V} (hC : IsProperCone C) {x : V} :
    toEuclidean V x ∈ (toProperCone hC : Set (Euc V)) ↔ x ∈ C := by
  change (toEuclidean V).symm (toEuclidean V x) ∈ C ↔ x ∈ C
  rw [ContinuousLinearEquiv.symm_apply_apply]

private lemma toProperCone_isSalient {C : Set V} (hC : IsProperCone C) :
    (toProperCone hC).IsSalient := by
  rw [ProperCone.isSalient_iff]
  intro z hz hnz
  exact (toEuclidean V).symm.injective (by simpa using hC.salient hz (by rw [← map_neg]; exact hnz))

private lemma euclideanToDual_mem_dualCone_iff {C : Set V} (hC : IsProperCone C) {y : Euc V} :
    euclideanToDual V y ∈ dualCone C ↔
      y ∈ ProperCone.innerDual (toProperCone hC : Set (Euc V)) := by
  rw [mem_dualCone_iff, ProperCone.mem_innerDual]
  refine ⟨fun hy z hz ↦ ?_, fun hy x hx ↦ ?_⟩
  · have h := hy ((toEuclidean V).symm z) hz
    rwa [euclideanToDual_apply, ContinuousLinearEquiv.apply_symm_apply, real_inner_comm] at h
  · rw [euclideanToDual_apply, real_inner_comm]
    exact hy ((toEuclidean_mem_toProperCone_iff hC).mpr hx)

private lemma innerDual_toProperCone_isSalient {C : Set V} (hC : IsProperCone C) :
    (ProperCone.innerDual (toProperCone hC : Set (Euc V))).IsSalient := by
  rw [ProperCone.isSalient_iff]
  intro y hy hny
  have hdc := (isTotalCone_of_isProperCone hC).isProperConvexCone_dualCone
  rw [isProperConvexCone_iff] at hdc
  have hf := (euclideanToDual_mem_dualCone_iff hC).mpr hy
  have hnf : -euclideanToDual V y ∈ dualCone C := by
    rw [← map_neg]; exact (euclideanToDual_mem_dualCone_iff hC).mpr hny
  exact (euclideanToDual V).injective (by simpa using hdc.2.2.2.2 _ hf hnf)

/-- Every proper cone in a finite-dimensional real normed space has nonempty interior and is
therefore a solid cone. -/
theorem IsProperCone.toIsSolidCone {C : Set V} (hC : IsProperCone C) : IsSolidCone C := by
  rw [isSolidCone_iff]
  refine ⟨isProperConvexCone_of_isProperCone hC, ?_⟩
  have hsolid : (toProperCone hC).IsSolid :=
    ProperCone.isSalient_innerDual_iff_isSolid.mp (innerDual_toProperCone_isSalient hC)
  obtain ⟨z, hz⟩ := hsolid.interior_nonempty
  refine ⟨(toEuclidean V).symm z, ?_⟩
  exact (mem_interior_iff_of_homeomorph (toEuclidean V).toHomeomorph
    (fun x ↦ toEuclidean_mem_toProperCone_iff hC (x := x)) ((toEuclidean V).symm z)).mpr
    (by simpa using hz)

/-- Interior characterization of a proper cone via its dual cone:
`x ∈ int(C)` if and only if `f x > 0` for every nonzero `f ∈ C*`. -/
theorem mem_interior_iff_forall_dualCone_pos {C : Set V} (hC : IsProperCone C) {x : V} :
    x ∈ interior C ↔ ∀ f ∈ dualCone C, f ≠ 0 → 0 < f x := by
  have hint := mem_interior_iff_of_homeomorph (toEuclidean V).toHomeomorph
    (fun w ↦ toEuclidean_mem_toProperCone_iff hC (x := w)) x
  rw [hint, ProperCone.mem_interior_iff_forall_innerDual_pos]
  refine ⟨fun h f hf hf0 ↦ ?_, fun h y hy hy0 ↦ ?_⟩
  · set y := (euclideanToDual V).symm f
    have hy : y ∈ ProperCone.innerDual (toProperCone hC : Set (Euc V)) :=
      (euclideanToDual_mem_dualCone_iff hC).mp (by simpa [y] using hf)
    have hy0 : y ≠ 0 := fun h0 ↦ hf0 (by
      have h1 : euclideanToDual V y = f := ContinuousLinearEquiv.apply_symm_apply _ _
      rw [← h1, h0, map_zero])
    rw [show f x = inner ℝ (toEuclidean V x) y by
      rw [real_inner_comm, ← euclideanToDual_apply, ContinuousLinearEquiv.apply_symm_apply]]
    exact h y hy hy0
  · have hf := (euclideanToDual_mem_dualCone_iff hC).mpr hy
    have hf0 : euclideanToDual V y ≠ 0 := fun h0 ↦
      hy0 ((euclideanToDual V).injective (by simpa using h0))
    simpa [euclideanToDual_apply, real_inner_comm] using h (euclideanToDual V y) hf hf0

/-- Interior characterization of the dual cone:
`f ∈ int(C*)` if and only if `f x > 0` for every nonzero `x ∈ C`. -/
theorem mem_interior_dualCone_iff_forall_cone_pos {C : Set V} (hC : IsProperCone C)
    {f : StrongDual ℝ V} :
    f ∈ interior (dualCone C) ↔ ∀ x ∈ C, x ≠ 0 → 0 < f x := by
  let K : ProperCone ℝ (Euc V) := toProperCone hC
  let KD : ProperCone ℝ (Euc V) := ProperCone.innerDual (K : Set (Euc V))
  set y := (euclideanToDual V).symm f
  have hint : y ∈ interior (KD : Set (Euc V)) ↔ f ∈ interior (dualCone C) := by
    have h := mem_interior_iff_of_homeomorph (euclideanToDual V).toHomeomorph
      (s := (KD : Set (Euc V))) (t := dualCone C)
      (fun z ↦ by rw [SetLike.mem_coe]; exact euclideanToDual_mem_dualCone_iff hC (y := z)) y
    simpa [y, KD, K] using h
  rw [← hint, ProperCone.mem_interior_iff_forall_innerDual_pos,
    show ProperCone.innerDual (KD : Set (Euc V)) = K from ProperCone.innerDual_innerDual K]
  refine ⟨fun h x hx hx0 ↦ ?_, fun h z hz hz0 ↦ ?_⟩
  · have hz : toEuclidean V x ∈ K := (toEuclidean_mem_toProperCone_iff hC).mpr hx
    have hz0 : toEuclidean V x ≠ 0 := fun h0 ↦ hx0 ((toEuclidean V).injective (by simpa using h0))
    rw [show f x = inner ℝ y (toEuclidean V x) by
      rw [← euclideanToDual_apply, ContinuousLinearEquiv.apply_symm_apply]]
    exact h (toEuclidean V x) hz hz0
  · set x := (toEuclidean V).symm z
    have hx0 : x ≠ 0 := fun h0 ↦ hz0 ((toEuclidean V).symm.injective (by simpa [x] using h0))
    have hfx : f x = inner ℝ y z := by
      have h1 : euclideanToDual V y = f := ContinuousLinearEquiv.apply_symm_apply _ _
      rw [← h1, euclideanToDual_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [← hfx]; exact h x hz hx0

/-- The dual cone of a proper cone in a finite-dimensional real normed space is proper. -/
theorem IsProperCone.dualCone_isProperCone {C : Set V} (hC : IsProperCone C) :
    IsProperCone (dualCone C) := by
  let K : ProperCone ℝ (Euc V) := toProperCone hC
  have hdc := (isTotalCone_of_isProperCone hC).isProperConvexCone_dualCone
  rw [isProperConvexCone_iff] at hdc
  have hsolid : (ProperCone.innerDual (K : Set (Euc V))).IsSolid :=
    ProperCone.isSolid_innerDual_iff_isSalient.mpr (toProperCone_isSalient hC)
  rw [isProperCone_def]
  refine ⟨isClosed_dualCone C, zero_mem_dualCone C,
    fun _ hf _ hg ↦ add_mem_dualCone hf hg, fun _ hf _ ht ↦ smul_mem_dualCone ht hf,
    fun f hf hnf ↦ hdc.2.2.2.2 f hf hnf, fun g ↦ ?_⟩
  obtain ⟨u, hu, w, hw, hsub⟩ := hsolid.exists_mem_interior_sub_mem ((euclideanToDual V).symm g)
  refine ⟨euclideanToDual V u, (euclideanToDual_mem_dualCone_iff hC).mpr (interior_subset hu),
    euclideanToDual V w, (euclideanToDual_mem_dualCone_iff hC).mpr hw, ?_⟩
  rw [← map_sub, ← hsub, ContinuousLinearEquiv.apply_symm_apply]

private lemma precomp_pow_apply (Ψ : V →ₗ[ℝ] V) (k : ℕ) (f : StrongDual ℝ V) (x : V) :
    (((ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap ^ k) f) x =
      f ((Ψ ^ k) x) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact ih (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap f) x

/-- `Ψ*` is `C*`-positive if and only if `Ψ` is `C`-positive. -/
theorem isConePositive_adjoint_iff {C : Set V} (hC : IsProperCone C) (Ψ : V →ₗ[ℝ] V) :
    IsConePositive (dualCone C)
        (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap ↔
      IsConePositive C Ψ := by
  simp only [isConePositive_iff]
  refine ⟨fun h x hx ↦ ?_, fun h f hf ↦ ?_⟩
  · by_contra hnx
    obtain ⟨f, hf, hneg⟩ := (isProperConvexCone_of_isProperCone hC).exists_dualCone_apply_neg hnx
    exact not_lt_of_ge ((mem_dualCone_iff.mp (h f hf)) x hx) hneg
  · rw [mem_dualCone_iff] at hf ⊢; exact fun x hx ↦ hf (Ψ x) (h x hx)

/-- `Ψ*` is strictly `C*`-positive if and only if `Ψ` is strictly `C`-positive. -/
theorem isStrictlyConePositive_adjoint_iff {C : Set V} (hC : IsProperCone C) (Ψ : V →ₗ[ℝ] V) :
    IsStrictlyConePositive (dualCone C)
        (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap ↔
      IsStrictlyConePositive C Ψ := by
  simp only [isStrictlyConePositive_iff, mem_interior_dualCone_iff_forall_cone_pos hC,
    mem_interior_iff_forall_dualCone_pos hC]
  exact ⟨fun h x hx hx0 f hf hf0 ↦ h f hf hf0 x hx hx0,
    fun h f hf hf0 x hx hx0 ↦ h x hx hx0 f hf hf0⟩

private lemma isStrictlyConePositive_adjoint_pow_iff {C : Set V} (hC : IsProperCone C)
    (Ψ : V →ₗ[ℝ] V) (k : ℕ) :
    IsStrictlyConePositive (dualCone C)
        ((ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap ^ k) ↔
      IsStrictlyConePositive C (Ψ ^ k) := by
  have heq :
      (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap ^ k =
        (ContinuousLinearMap.precomp ℝ
          (LinearMap.toContinuousLinearMap (Ψ ^ k : V →ₗ[ℝ] V)) :
            StrongDual ℝ V →L[ℝ] StrongDual ℝ V).toLinearMap := by
    apply LinearMap.ext; intro f; apply ContinuousLinearMap.ext; intro x
    exact precomp_pow_apply Ψ k f x
  rw [heq]; exact isStrictlyConePositive_adjoint_iff hC (Ψ ^ k)

/-- `Ψ*` is `C*`-primitive if and only if `Ψ` is `C`-primitive. -/
theorem isConePrimitive_adjoint_iff {C : Set V} (hC : IsProperCone C) (Ψ : V →ₗ[ℝ] V) :
    IsConePrimitive (dualCone C)
        (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap ↔
      IsConePrimitive C Ψ := by
  simp only [isConePrimitive_iff, isConePositive_adjoint_iff hC,
    isStrictlyConePositive_adjoint_pow_iff hC]

private lemma primitivityIndex_adjoint {C : Set V} (hC : IsProperCone C) (Ψ : V →ₗ[ℝ] V) :
    primitivityIndex (dualCone C)
        (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap =
      primitivityIndex C Ψ := by
  simp only [primitivityIndex_def, isStrictlyConePositive_adjoint_pow_iff hC]

private lemma exists_precomp_eq (Φ : StrongDual ℝ V →ₗ[ℝ] StrongDual ℝ V) :
    ∃ Ψ : V →ₗ[ℝ] V,
      (ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap).toLinearMap = Φ := by
  let A := ((euclideanToDual V).symm.toLinearMap.comp Φ).comp (euclideanToDual V).toLinearMap
  let B := LinearMap.adjoint A
  let Ψ := ((toEuclidean V).symm.toLinearMap.comp B).comp (toEuclidean V).toLinearMap
  refine ⟨Ψ, ?_⟩
  apply LinearMap.ext; intro f; apply ContinuousLinearMap.ext; intro x
  set y := (euclideanToDual V).symm f
  have hf : f = euclideanToDual V y := (ContinuousLinearEquiv.apply_symm_apply _ _).symm
  rw [hf]
  change euclideanToDual V y (Ψ x) = Φ (euclideanToDual V y) x
  rw [euclideanToDual_apply, show toEuclidean V (Ψ x) = B (toEuclidean V x) by simp [Ψ],
    LinearMap.adjoint_inner_right, ← euclideanToDual_apply]
  simp [A]

/-- A proper cone and its dual cone have the same maximal exponent: `γ(C*) = γ(C)`. -/
theorem maximalExponent_dualCone {C : Set V} (hC : IsProperCone C) :
    maximalExponent (dualCone C) = maximalExponent C := by
  apply le_antisymm
  · rw [maximalExponent_le_iff]; intro Φ hΦ
    obtain ⟨Ψ, rfl⟩ := exists_precomp_eq Φ
    rw [primitivityIndex_adjoint hC]
    exact le_maximalExponent ((isConePrimitive_adjoint_iff hC Ψ).mp hΦ)
  · rw [maximalExponent_le_iff]; intro Ψ hΨ
    rw [← primitivityIndex_adjoint hC Ψ]
    exact le_maximalExponent ((isConePrimitive_adjoint_iff hC Ψ).mpr hΨ)

end ProperConeDuality

/-! ### Krein–Rutman corollary for `C`-primitive maps -/

section KreinRutmanCorollary

/-- Finite-dimensional Krein–Rutman corollary: every `C`-primitive linear map `Ψ` on a nontrivial
finite-dimensional real normed space admits a dual eigenvector `f ∈ int(C*)` for a positive
eigenvalue `r > 0`. -/
theorem exists_dual_eigenvector_of_isConePrimitive
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {C : Set V} (hC : IsProperCone C) {Ψ : V →ₗ[ℝ] V} (hΨ : IsConePrimitive C Ψ) :
    ∃ r : ℝ, 0 < r ∧ ∃ f ∈ interior (dualCone C),
      ContinuousLinearMap.precomp ℝ Ψ.toContinuousLinearMap f = r • f := by
  rw [isConePrimitive_iff] at hΨ
  obtain ⟨hpos_lin, k, hk_pos, hk_sp⟩ := hΨ
  rw [isConePositive_iff] at hpos_lin; rw [isStrictlyConePositive_iff] at hk_sp
  let T : V →L[ℝ] V := Ψ.toContinuousLinearMap
  have hT_compact : IsCompactOperator T := by
    simpa [Function.comp_def] using (isCompactOperator_id (E := V)).comp_clm T
  have hpow : ∀ m : ℕ, ∀ x : V, (T ^ m) x = (Ψ ^ m) x := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  have hsp_Tk : IsStronglyPositiveOp C (T ^ k) := by
    rw [isStronglyPositiveOp_iff]; intro x hx hx0; rw [hpow k x]; exact hk_sp x hx hx0
  have hrk : 0 < gelfandRadius (T ^ k) :=
    ContinuousLinearMap.gelfandRadius_pos_of_isStronglyPositiveOp hC.toIsSolidCone hsp_Tk
  have hr : 0 < gelfandRadius T := by
    rw [gelfandRadius_pow T k] at hrk
    by_contra hle; push Not at hle
    rw [le_antisymm hle (gelfandRadius_nonneg T), zero_pow (Nat.ne_of_gt hk_pos)] at hrk
    exact lt_irrefl 0 hrk
  obtain ⟨f, hf_dual, hf_ne, hf_eig⟩ :=
    ContinuousLinearMap.exists_mem_dualCone_eigenvector_gelfandRadius
      hC.toIsSolidCone.isTotalCone hT_compact (fun x hx ↦ hpos_lin x hx) hr
  have hf_pow : ∀ m : ℕ, ∀ x : V, f ((Ψ ^ m) x) = gelfandRadius T ^ m * f x := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [pow_succ', mul_apply_eq_comp]
      have h1 : f (Ψ ((Ψ ^ m) x)) = gelfandRadius T * f ((Ψ ^ m) x) := by
        simpa [T, smul_eq_mul] using ContinuousLinearMap.ext_iff.mp hf_eig ((Ψ ^ m) x)
      rw [h1, ih x, pow_succ']; ring
  have hf_int : f ∈ interior (dualCone C) := by
    rw [mem_interior_dualCone_iff_forall_cone_pos hC]
    intro x hx hx0
    have hpos_fk := dualCone_apply_pos_of_mem_interior (hk_sp x hx hx0) hf_dual hf_ne
    rw [hf_pow k x] at hpos_fk
    exact pos_of_mul_pos_right hpos_fk (pow_nonneg (le_of_lt hr) k)
  exact ⟨gelfandRadius T, hr, f, hf_int, hf_eig⟩

end KreinRutmanCorollary

/-! ### Congruence lemmas and Proposition 1 (supremum over soles) -/

section CongruenceAndSoles

/-- Linear congruence preserves the maximal exponent of a cone. -/
theorem maximalExponent_congr
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {C₁ : Set V₁} {C₂ : Set V₂} (e : V₁ ≃L[ℝ] V₂) (he : e '' C₁ = C₂) :
    maximalExponent C₁ = maximalExponent C₂ := by
  have hmem : ∀ x, e x ∈ C₂ ↔ x ∈ C₁ := fun x ↦ by
    rw [← he]; exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmem_int : ∀ x, e x ∈ interior C₂ ↔ x ∈ interior C₁ := fun x ↦
    (mem_interior_iff_of_homeomorph e.toHomeomorph hmem x).symm
  let conj : (V₁ →ₗ[ℝ] V₁) → (V₂ →ₗ[ℝ] V₂) :=
    fun Ψ ↦ (e.toLinearMap.comp Ψ).comp e.symm.toLinearMap
  have hconj_pow : ∀ (Ψ : V₁ →ₗ[ℝ] V₁) (k : ℕ) (x : V₁),
      (conj Ψ ^ k) (e x) = e ((Ψ ^ k) x) := by
    intro Ψ k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; simp [conj]
  have hpos_iff : ∀ Ψ, IsConePositive C₂ (conj Ψ) ↔ IsConePositive C₁ Ψ := by
    intro Ψ; simp only [isConePositive_iff]
    refine ⟨fun h x hx ↦ by simpa [conj, hmem] using h (e x) ((hmem x).mpr hx), fun h y hy ↦ ?_⟩
    set x := e.symm y
    have hx : x ∈ C₁ := (hmem x).mp (by simpa [x] using hy)
    rw [show conj Ψ y = e (Ψ x) by simp [conj, x], hmem]; exact h x hx
  have hsp_iff : ∀ (Ψ) (k : ℕ),
      IsStrictlyConePositive C₂ (conj Ψ ^ k) ↔ IsStrictlyConePositive C₁ (Ψ ^ k) := by
    intro Ψ k; simp only [isStrictlyConePositive_iff]
    refine ⟨fun h x hx hx0 ↦ ?_, fun h y hy hy0 ↦ ?_⟩
    · have h1 := h (e x) ((hmem x).mpr hx) (fun h0 ↦ hx0 (e.injective (by simpa using h0)))
      rwa [hconj_pow Ψ k x, hmem_int] at h1
    · set x := e.symm y
      have hx : x ∈ C₁ := (hmem x).mp (by simpa [x] using hy)
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by
        rw [← e.apply_symm_apply y]; change e x = 0; rw [h0, map_zero])
      rw [show (conj Ψ ^ k) y = e ((Ψ ^ k) x) by simpa [x] using hconj_pow Ψ k x, hmem_int]
      exact h x hx hx0
  have hprim_iff : ∀ Ψ, IsConePrimitive C₂ (conj Ψ) ↔ IsConePrimitive C₁ Ψ := fun Ψ ↦ by
    simp only [isConePrimitive_iff, hpos_iff, hsp_iff]
  have hidx : ∀ Ψ, primitivityIndex C₂ (conj Ψ) = primitivityIndex C₁ Ψ := fun Ψ ↦ by
    simp only [primitivityIndex_def, hsp_iff]
  apply le_antisymm
  · rw [maximalExponent_le_iff]; intro Ψ hΨ
    rw [← hidx Ψ]; exact le_maximalExponent ((hprim_iff Ψ).mpr hΨ)
  · rw [maximalExponent_le_iff]; intro Φ hΦ
    let Ψ : V₁ →ₗ[ℝ] V₁ := (e.symm.toLinearMap.comp Φ).comp e.toLinearMap
    have hconjΨ : conj Ψ = Φ := by ext y; simp [conj, Ψ]
    rw [← hconjΨ] at hΦ ⊢; rw [hidx Ψ]; exact le_maximalExponent ((hprim_iff Ψ).mp hΦ)

private lemma affineCongr_pos_sp
    {W₁ V₁ W₂ V₂ : Type*} [TopologicalSpace W₁] [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ W₁]
    [TopologicalSpace W₂] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ W₂]
    {K₁ : Set W₁} {K₂ : Set W₂} (e : W₁ ≃ᵃ[ℝ] W₂)
    (he_cont : Continuous e) (hes_cont : Continuous e.symm)
    (he : e '' K₁ = K₂) (Φ : W₁ →ᵃ[ℝ] W₁) :
    let Ψ := e.toAffineMap.comp (Φ.comp e.symm.toAffineMap)
    (IsAffinePositive K₂ Ψ ↔ IsAffinePositive K₁ Φ) ∧
      ∀ k : ℕ, IsStrictlyAffinePositive K₂ (affineIterate Ψ k) ↔
        IsStrictlyAffinePositive K₁ (affineIterate Φ k) := by
  intro Ψ
  let h : W₁ ≃ₜ W₂ :=
    { toEquiv := e.toEquiv, continuous_toFun := he_cont, continuous_invFun := hes_cont }
  have hmem : ∀ x, e x ∈ K₂ ↔ x ∈ K₁ := fun x ↦ by
    rw [← he]; exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmem_int : ∀ x, e x ∈ interior K₂ ↔ x ∈ interior K₁ := fun x ↦
    (mem_interior_iff_of_homeomorph h hmem x).symm
  have hiter : ∀ (k : ℕ) (x : W₁), affineIterate Ψ k (e x) = e (affineIterate Φ k x) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      simp only [affineIterate_succ, AffineMap.comp_apply, ih, Ψ,
        AffineEquiv.coe_toAffineMap, AffineEquiv.symm_apply_apply]
  refine ⟨?_, fun k ↦ ?_⟩
  · simp only [isAffinePositive_iff]
    refine ⟨fun h2 x hx ↦ by simpa [Ψ, hmem] using h2 (e x) ((hmem x).mpr hx), fun h1 y hy ↦ ?_⟩
    set x := e.symm y
    rw [show Ψ y = e (Φ x) by simp [Ψ, x], hmem]
    exact h1 x ((hmem x).mp (by simpa [x] using hy))
  · simp only [isStrictlyAffinePositive_iff]
    refine ⟨fun h2 x hx ↦ ?_, fun h1 y hy ↦ ?_⟩
    · have := h2 (e x) ((hmem x).mpr hx); rwa [hiter k x, hmem_int] at this
    · set x := e.symm y
      rw [show affineIterate Ψ k y = e (affineIterate Φ k x) by simpa [x] using hiter k x,
        hmem_int]
      exact h1 x ((hmem x).mp (by simpa [x] using hy))

/-- Continuous affine congruence preserves `K`-primitivity. -/
theorem isAffinePrimitive_congr_iff
    {W₁ V₁ W₂ V₂ : Type*} [TopologicalSpace W₁] [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ W₁]
    [TopologicalSpace W₂] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ W₂]
    {K₁ : Set W₁} {K₂ : Set W₂} (e : W₁ ≃ᵃ[ℝ] W₂)
    (he_cont : Continuous e) (hes_cont : Continuous e.symm)
    (he : e '' K₁ = K₂) (Φ : W₁ →ᵃ[ℝ] W₁) :
    IsAffinePrimitive K₂ (e.toAffineMap.comp (Φ.comp e.symm.toAffineMap)) ↔
      IsAffinePrimitive K₁ Φ := by
  obtain ⟨hpos, hsp⟩ := affineCongr_pos_sp e he_cont hes_cont he Φ
  simp only [isAffinePrimitive_iff, hpos, hsp]

/-- Continuous affine congruence preserves the affine primitivity index. -/
theorem affinePrimitivityIndex_congr
    {W₁ V₁ W₂ V₂ : Type*} [TopologicalSpace W₁] [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ W₁]
    [TopologicalSpace W₂] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ W₂]
    {K₁ : Set W₁} {K₂ : Set W₂} (e : W₁ ≃ᵃ[ℝ] W₂)
    (he_cont : Continuous e) (hes_cont : Continuous e.symm)
    (he : e '' K₁ = K₂) (Φ : W₁ →ᵃ[ℝ] W₁) :
    affinePrimitivityIndex K₂ (e.toAffineMap.comp (Φ.comp e.symm.toAffineMap)) =
      affinePrimitivityIndex K₁ Φ := by
  obtain ⟨_, hsp⟩ := affineCongr_pos_sp e he_cont hes_cont he Φ
  simp only [affinePrimitivityIndex_def, hsp]

/-- Continuous affine congruence preserves the affine maximal exponent. -/
theorem affineMaximalExponent_congr
    {W₁ V₁ W₂ V₂ : Type*} [TopologicalSpace W₁] [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ W₁]
    [TopologicalSpace W₂] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ W₂]
    {K₁ : Set W₁} {K₂ : Set W₂} (e : W₁ ≃ᵃ[ℝ] W₂)
    (he_cont : Continuous e) (hes_cont : Continuous e.symm)
    (he : e '' K₁ = K₂) :
    affineMaximalExponent K₁ = affineMaximalExponent K₂ := by
  apply le_antisymm
  · rw [affineMaximalExponent_le_iff]; intro Φ hΦ
    rw [← affinePrimitivityIndex_congr e he_cont hes_cont he Φ]
    exact le_affineMaximalExponent ((isAffinePrimitive_congr_iff e he_cont hes_cont he Φ).mpr hΦ)
  · rw [affineMaximalExponent_le_iff]; intro Ψ hΨ
    let Φ := e.symm.toAffineMap.comp (Ψ.comp e.toAffineMap)
    have hconj : e.toAffineMap.comp (Φ.comp e.symm.toAffineMap) = Ψ := by ext y; simp [Φ]
    rw [← hconj] at hΨ ⊢
    rw [affinePrimitivityIndex_congr e he_cont hes_cont he Φ]
    exact le_affineMaximalExponent ((isAffinePrimitive_congr_iff e he_cont hes_cont he Φ).mp hΨ)

private lemma mem_direction_soleHyperplane_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : StrongDual ℝ V} {α : ℝ}
    (hne : Nonempty (soleHyperplane f α)) {v : V} :
    v ∈ (soleHyperplane f α).direction ↔ f v = 0 := by
  obtain ⟨x₀⟩ := hne
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ x₀.property, vadd_eq_add,
    mem_soleHyperplane_iff, map_add, mem_soleHyperplane_iff.mp x₀.property]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section SoleCorrespondence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

private lemma nonempty_soleHyperplane {C : Set V} (hC : IsProperCone C)
    {f : StrongDual ℝ V} (hf : f ∈ interior (dualCone C)) (α : ℝ) :
    Nonempty (soleHyperplane f α) := by
  obtain ⟨u, hu⟩ := hC.toIsSolidCone.nonempty_interior
  have hu0 : u ≠ 0 := fun h0 ↦
    (isProperConvexCone_of_isProperCone hC).zero_notMem_interior (h0 ▸ hu)
  have hfu := (mem_interior_dualCone_iff_forall_cone_pos hC).mp hf u (interior_subset hu) hu0
  refine ⟨⟨(α / f u) • u, ?_⟩⟩
  rw [mem_soleHyperplane_iff, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hfu)]

omit [FiniteDimensional ℝ V] [Nontrivial V] in
private lemma mem_interior_sole_iff {C : Set V} (hC : IsProperCone C)
    {f : StrongDual ℝ V} {α : ℝ} (hα : 0 < α) (w : soleHyperplane f α) :
    w ∈ interior {x : soleHyperplane f α | (x : V) ∈ C} ↔ (w : V) ∈ interior C := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [mem_interior] at hw
    obtain ⟨U₀, hU₀_sub, hU₀_open, hwU₀⟩ := hw
    rw [isOpen_induced_iff] at hU₀_open
    obtain ⟨U, hU_open, hU_eq⟩ := hU₀_open
    have hwU : (w : V) ∈ U := by
      have : w ∈ ((↑) : soleHyperplane f α → V) ⁻¹' U := hU_eq.symm ▸ hwU₀
      exact this
    let O : Set V := {y : V | 0 < f y ∧ (α / f y) • y ∈ U}
    have hO_open : IsOpen O := by
      have h1 : IsOpen {y : V | 0 < f y} := isOpen_lt continuous_const f.continuous
      exact ((continuousOn_const.div f.continuous.continuousOn fun _ hy ↦ ne_of_gt hy).smul
        continuousOn_id).isOpen_inter_preimage h1 hU_open
    have hwO : (w : V) ∈ O :=
      ⟨by rw [mem_soleHyperplane_iff.mp w.property]; exact hα,
        by rw [mem_soleHyperplane_iff.mp w.property, div_self (ne_of_gt hα), one_smul]; exact hwU⟩
    have hOC : O ⊆ C := by
      intro y ⟨hfy, hyU⟩
      let z : soleHyperplane f α :=
        ⟨(α / f y) • y, by
          rw [mem_soleHyperplane_iff, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hfy)]⟩
      have hzC : (z : V) ∈ C := hU₀_sub (hU_eq ▸ hyU)
      have hmul : f y / α * (α / f y) = 1 := by field_simp [ne_of_gt hα, ne_of_gt hfy]
      rw [show y = (f y / α) • (z : V) by
        change y = (f y / α) • ((α / f y) • y); rw [smul_smul, hmul, one_smul]]
      exact hC.smul_mem hzC (le_of_lt (div_pos hfy hα))
    exact mem_interior.mpr ⟨O, hOC, hO_open, hwO⟩
  · refine mem_interior.mpr ⟨((↑) : soleHyperplane f α → V) ⁻¹' interior C, ?_,
      isOpen_interior.preimage continuous_subtype_val, hw⟩
    intro x hx
    exact interior_subset (s := C) hx

omit [Nontrivial V] in
private lemma sole_correspondence {C : Set V} (hC : IsProperCone C)
    {f : StrongDual ℝ V} (hf : f ∈ interior (dualCone C)) {α : ℝ} (hα : 0 < α)
    [Nonempty (soleHyperplane f α)]
    {Ψ : V →ₗ[ℝ] V} (Φ : soleHyperplane f α →ᵃ[ℝ] soleHyperplane f α)
    (hagree : ∀ w : soleHyperplane f α, Ψ (w : V) = (Φ w : V)) :
    (IsConePositive C Ψ ↔ IsAffinePositive {x : soleHyperplane f α | (x : V) ∈ C} Φ) ∧
    (∀ k : ℕ, IsStrictlyConePositive C (Ψ ^ k) ↔
      IsStrictlyAffinePositive {x : soleHyperplane f α | (x : V) ∈ C} (affineIterate Φ k)) ∧
    (IsConePrimitive C Ψ ↔ IsAffinePrimitive {x : soleHyperplane f α | (x : V) ∈ C} Φ) ∧
    (primitivityIndex C Ψ = affinePrimitivityIndex {x : soleHyperplane f α | (x : V) ∈ C} Φ) := by
  have hagree_pow : ∀ (k : ℕ) (w : soleHyperplane f α),
      (Ψ ^ k) (w : V) = (affineIterate Φ k w : V) := by
    intro k; induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, ih, affineIterate_succ, AffineMap.comp_apply, hagree]
  have hpos : IsConePositive C Ψ ↔ IsAffinePositive {x : soleHyperplane f α | (x : V) ∈ C} Φ := by
    simp only [isConePositive_iff, isAffinePositive_iff]
    refine ⟨fun h w hw ↦ by change (Φ w : V) ∈ C; rw [← hagree w]; exact h (w : V) hw,
      fun h x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]; exact hC.zero_mem
    · have hfx := (mem_interior_dualCone_iff_forall_cone_pos hC).mp hf x hx hx0
      let w : soleHyperplane f α :=
        ⟨(α / f x) • x, by
          rw [mem_soleHyperplane_iff, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hfx)]⟩
      have hΦw : (Φ w : V) ∈ C := h w (hC.smul_mem hx (le_of_lt (div_pos hα hfx)))
      have hmul : f x / α * (α / f x) = 1 := by field_simp [ne_of_gt hα, ne_of_gt hfx]
      rw [show Ψ x = (f x / α) • (Φ w : V) by
        rw [← hagree w]; change Ψ x = (f x / α) • Ψ ((α / f x) • x)
        rw [map_smul, smul_smul, hmul, one_smul]]
      exact hC.smul_mem hΦw (le_of_lt (div_pos hfx hα))
  have hsp : ∀ k : ℕ, IsStrictlyConePositive C (Ψ ^ k) ↔
      IsStrictlyAffinePositive {x : soleHyperplane f α | (x : V) ∈ C} (affineIterate Φ k) := by
    intro k; simp only [isStrictlyConePositive_iff, isStrictlyAffinePositive_iff]
    refine ⟨fun h w hw ↦ ?_, fun h x hx hx0 ↦ ?_⟩
    · have hw0 : (w : V) ≠ 0 := fun h0 ↦ by
        have hfw := mem_soleHyperplane_iff.mp w.property; rw [h0, map_zero] at hfw; linarith
      rw [mem_interior_sole_iff hC hα, ← hagree_pow k w]; exact h (w : V) hw hw0
    · have hfx := (mem_interior_dualCone_iff_forall_cone_pos hC).mp hf x hx hx0
      let w : soleHyperplane f α :=
        ⟨(α / f x) • x, by
          rw [mem_soleHyperplane_iff, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hfx)]⟩
      have hΦw_int : (affineIterate Φ k w : V) ∈ interior C :=
        (mem_interior_sole_iff hC hα _).mp (h w (hC.smul_mem hx (le_of_lt (div_pos hα hfx))))
      have hmul : f x / α * (α / f x) = 1 := by field_simp [ne_of_gt hα, ne_of_gt hfx]
      rw [show (Ψ ^ k) x = (f x / α) • (affineIterate Φ k w : V) by
        rw [← hagree_pow k w]; change (Ψ ^ k) x = (f x / α) • (Ψ ^ k) ((α / f x) • x)
        rw [map_smul, smul_smul, hmul, one_smul]]
      exact hC.toIsSolidCone.smul_mem_interior (div_pos hfx hα) hΦw_int
  exact ⟨hpos, hsp, by simp only [isConePrimitive_iff, isAffinePrimitive_iff, hpos, hsp],
    by simp only [primitivityIndex_def, affinePrimitivityIndex_def, hsp]⟩

/-- Given a sole `(W, K)` of a proper cone `C` and a `K`-primitive affine map `Φ : W →ᵃ[ℝ] W`,
its unique linear extension `Ψ : V →ₗ[ℝ] V` is `C`-primitive with the same primitivity index. -/
theorem exists_conePrimitive_of_sole {C : Set V} (hC : IsProperCone C)
    {W : AffineSubspace ℝ V} [Nonempty W] {K : Set W} (hsole : IsSole C W K)
    {Φ : W →ᵃ[ℝ] W} (hΦ : IsAffinePrimitive K Φ) :
    ∃ Ψ : V →ₗ[ℝ] V, IsConePrimitive C Ψ ∧ primitivityIndex C Ψ = affinePrimitivityIndex K Φ := by
  rw [isSole_def] at hsole
  obtain ⟨f, hf, α, hα, rfl, rfl⟩ := hsole
  have hne : Nonempty (soleHyperplane f α) := nonempty_soleHyperplane hC hf α
  let x₀ : soleHyperplane f α := Classical.choice hne
  have hdir : ∀ v : V, v - (f v / α) • (x₀ : V) ∈ (soleHyperplane f α).direction := fun v ↦ by
    rw [mem_direction_soleHyperplane_iff hne, map_sub, map_smul, smul_eq_mul,
      mem_soleHyperplane_iff.mp x₀.property, div_mul_cancel₀ _ (ne_of_gt hα), sub_self]
  let proj : V →ₗ[ℝ] (soleHyperplane f α).direction :=
    { toFun := fun v ↦ ⟨v - (f v / α) • (x₀ : V), hdir v⟩
      map_add' := fun u v ↦ by ext; simp only [Submodule.coe_add, map_add, add_div, add_smul]; abel
      map_smul' := fun c v ↦ by
        ext; simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul, smul_eq_mul,
          mul_div_assoc, smul_sub, smul_smul] }
  let Ψ : V →ₗ[ℝ] V :=
    { toFun := fun v ↦ (f v / α) • (Φ x₀ : V) + (Φ.linear (proj v) : V)
      map_add' := fun u v ↦ by simp only [map_add, add_div, add_smul, Submodule.coe_add]; abel
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_div_assoc,
          Submodule.coe_smul_of_tower, smul_add, smul_smul] }
  have hagree : ∀ w : soleHyperplane f α, Ψ (w : V) = (Φ w : V) := fun w ↦ by
    have hfw : f (w : V) = α := mem_soleHyperplane_iff.mp w.property
    have hproj : proj (w : V) = w -ᵥ x₀ := by
      ext; change (w : V) - (f (w : V) / α) • (x₀ : V) = (w : V) - (x₀ : V)
      rw [hfw, div_self (ne_of_gt hα), one_smul]
    change (f (w : V) / α) • (Φ x₀ : V) + (Φ.linear (proj (w : V)) : V) = (Φ w : V)
    rw [hfw, div_self (ne_of_gt hα), one_smul, hproj]
    have hval := congrArg Subtype.val (show (Φ.linear (w -ᵥ x₀)) +ᵥ Φ x₀ = Φ w by
      rw [← AffineMap.map_vadd, vsub_vadd])
    change (Φ.linear (w -ᵥ x₀) : V) + (Φ x₀ : V) = (Φ w : V) at hval
    rw [add_comm]; exact hval
  obtain ⟨_, _, hprim, hidx⟩ := sole_correspondence hC hf hα Φ hagree
  exact ⟨Ψ, hprim.mpr hΦ, hidx⟩

/-- The maximal exponent of a proper cone in a nontrivial finite-dimensional real normed space
equals the supremum of the affine maximal exponents of its soles. -/
theorem prop_sup_over_soles {C : Set V} (hC : IsProperCone C) :
    maximalExponent C =
      ⨆ (W : AffineSubspace ℝ V) (_ : Nonempty W) (K : Set W) (_ : IsSole C W K),
        affineMaximalExponent K := by
  apply le_antisymm
  · rw [maximalExponent_le_iff]; intro Ψ hΨ
    obtain ⟨r, hr, f, hf, hf_eig⟩ := exists_dual_eigenvector_of_isConePrimitive hC hΨ
    let Ψ₁ : V →ₗ[ℝ] V := r⁻¹ • Ψ
    have hΨ₁_pow : ∀ k : ℕ, Ψ₁ ^ k = (r⁻¹) ^ k • (Ψ ^ k) := by
      intro k; induction k with
      | zero => simp [Ψ₁]
      | succ k ih =>
        rw [pow_succ', pow_succ', ih, pow_succ']; ext x; simp [Ψ₁, smul_smul, mul_comm]
    have hpos_iff : IsConePositive C Ψ₁ ↔ IsConePositive C Ψ := by
      simp only [isConePositive_iff]
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ hC.smul_mem (h x hx) (le_of_lt (inv_pos.mpr hr))⟩
      rw [show Ψ x = r • Ψ₁ x by simp [Ψ₁, smul_smul, mul_inv_cancel₀ (ne_of_gt hr)]]
      exact hC.smul_mem (h x hx) (le_of_lt hr)
    have hsp_iff : ∀ k : ℕ,
        IsStrictlyConePositive C (Ψ₁ ^ k) ↔ IsStrictlyConePositive C (Ψ ^ k) := by
      intro k; simp only [isStrictlyConePositive_iff]
      refine ⟨fun h x hx hx0 ↦ ?_, fun h x hx hx0 ↦ ?_⟩
      · have h1 := h x hx hx0; rw [hΨ₁_pow k, LinearMap.smul_apply] at h1
        rw [show (Ψ ^ k) x = r ^ k • ((r⁻¹) ^ k • (Ψ ^ k) x) by
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hr), one_pow, one_smul]]
        exact hC.toIsSolidCone.smul_mem_interior (pow_pos hr k) h1
      · rw [hΨ₁_pow k, LinearMap.smul_apply]
        exact hC.toIsSolidCone.smul_mem_interior (pow_pos (inv_pos.mpr hr) k) (h x hx hx0)
    have hΨ₁_prim : IsConePrimitive C Ψ₁ := by
      rw [isConePrimitive_iff] at hΨ ⊢; rw [hpos_iff]
      obtain ⟨h1, k, hk, hsp⟩ := hΨ; exact ⟨h1, k, hk, (hsp_iff k).mpr hsp⟩
    have hidx_eq : primitivityIndex C Ψ₁ = primitivityIndex C Ψ := by
      simp only [primitivityIndex_def, hsp_iff]
    have hf_inv : ∀ x : V, f (Ψ₁ x) = f x := fun x ↦ by
      have h2 : f (Ψ x) = r * f x := by
        simpa [smul_eq_mul] using ContinuousLinearMap.ext_iff.mp hf_eig x
      simp only [Ψ₁, LinearMap.smul_apply, map_smul, smul_eq_mul, h2]; field_simp [ne_of_gt hr]
    let W := soleHyperplane f 1
    have hneW : Nonempty W := nonempty_soleHyperplane hC hf 1
    let K : Set W := {x : W | (x : V) ∈ C}
    have hsole : IsSole C W K := by rw [isSole_def]; exact ⟨f, hf, 1, one_pos, rfl, rfl⟩
    let Φlin : W.direction →ₗ[ℝ] W.direction :=
      { toFun := fun v ↦ ⟨Ψ₁ (v : V), by
          rw [mem_direction_soleHyperplane_iff hneW, hf_inv]
          exact (mem_direction_soleHyperplane_iff hneW).mp v.property⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    let Φ : W →ᵃ[ℝ] W :=
      { toFun := fun w ↦ ⟨Ψ₁ (w : V), by
          rw [mem_soleHyperplane_iff, hf_inv]; exact mem_soleHyperplane_iff.mp w.property⟩
        linear := Φlin
        map_vadd' := fun w v ↦ by
          ext; change Ψ₁ ((v : V) + (w : V)) = Ψ₁ (v : V) + Ψ₁ (w : V); exact map_add Ψ₁ _ _ }
    obtain ⟨_, _, hprim_iff, hidx_sole⟩ := sole_correspondence hC hf one_pos Φ (fun _ ↦ rfl)
    calc
      (primitivityIndex C Ψ : ℕ∞) = (primitivityIndex C Ψ₁ : ℕ∞) := by rw [hidx_eq]
      _ = (affinePrimitivityIndex K Φ : ℕ∞) := by rw [hidx_sole]
      _ ≤ affineMaximalExponent K := le_affineMaximalExponent (hprim_iff.mp hΨ₁_prim)
      _ ≤ ⨆ (W : AffineSubspace ℝ V) (_ : Nonempty W) (K : Set W) (_ : IsSole C W K),
            affineMaximalExponent K :=
        le_iSup_of_le W (le_iSup_of_le hneW (le_iSup_of_le K (le_iSup_of_le hsole le_rfl)))
  · refine iSup_le fun W ↦ iSup_le fun _ ↦ iSup_le fun K ↦ iSup_le fun hsole ↦ ?_
    rw [affineMaximalExponent_le_iff]; intro Φ hΦ
    obtain ⟨Ψ, hΨ, hidx⟩ := exists_conePrimitive_of_sole hC hsole hΦ
    rw [← hidx]; exact le_maximalExponent hΨ

end SoleCorrespondence

end CongruenceAndSoles

/-! ### Lorentz cone properties and affine isomorphism of its soles with `unitBall n` -/

section LorentzConeSection

private def lorentzEquivSecondOrder (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (x (Fin.last m), WithLp.toLp 2 (fun i : Fin m ↦ x i.castSucc))
      invFun := fun z ↦ WithLp.toLp 2 (Fin.lastCases z.fst (fun i : Fin m ↦ z.snd i))
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; apply Prod.ext <;> rfl
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; apply Prod.ext <;> rfl
      left_inv := fun x ↦ by ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      right_inv := fun z ↦ by
        apply WithLp.ofLp_injective 2; refine Prod.ext (by simp) ?_; ext j; simp }
  norm_map' := fun x ↦ by
    dsimp only
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    exact add_comm _ _

private lemma lorentzEquivSecondOrder_norm_snd {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖(lorentzEquivSecondOrder m x).snd‖ = √(∑ i : Fin m, (x i.castSucc) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [lorentzEquivSecondOrder, Real.norm_eq_abs, sq_abs]

private lemma lorentzEquivSecondOrder_mem_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    lorentzEquivSecondOrder m x ∈
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ↔
      x ∈ lorentzCone (m + 1) := by
  rw [SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff, mem_lorentzCone_succ_iff,
    lorentzEquivSecondOrder_norm_snd]
  rfl

/-- For `1 ≤ n`, the `n`-dimensional Lorentz cone is a proper cone. -/
theorem isProperCone_lorentzCone {n : ℕ} (hn : 1 ≤ n) : IsProperCone (lorentzCone n) := by
  cases n with
  | zero => omega
  | succ m =>
    let e := lorentzEquivSecondOrder m
    let S := ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m))
    have hmem : ∀ x, e x ∈ S ↔ x ∈ lorentzCone (m + 1) := fun _ ↦ lorentzEquivSecondOrder_mem_iff
    have hpre : lorentzCone (m + 1) = e ⁻¹' (S : Set _) := by ext x; exact (hmem x).symm
    have hreg := ProperCone.isRegular_secondOrderCone (E := EuclideanSpace ℝ (Fin m))
    rw [isProperCone_def]
    refine ⟨hpre ▸ S.isClosed.preimage e.continuous,
      (hmem 0).mp (by rw [map_zero]; exact S.zero_mem),
      fun x hx y hy ↦ (hmem _).mp (by
        rw [map_add]; exact S.add_mem ((hmem x).mpr hx) ((hmem y).mpr hy)),
      fun x hx t ht ↦ (hmem _).mp (by
        rw [map_smul]; exact S.smul_mem' ⟨t, ht⟩ ((hmem x).mpr hx)),
      fun x hx hnx ↦ e.injective (by
        have h1 := hreg.isSalient ((hmem x).mpr hx) (by rw [← map_neg]; exact (hmem (-x)).mpr hnx)
        simpa using h1),
      fun v ↦ ?_⟩
    obtain ⟨u, hu, w, hw, hsub⟩ := hreg.isSolid.exists_mem_interior_sub_mem (e v)
    refine ⟨e.symm u,
      (hmem _).mp (by rw [LinearIsometryEquiv.apply_symm_apply]; exact interior_subset hu),
      e.symm w, (hmem _).mp (by rw [LinearIsometryEquiv.apply_symm_apply]; exact hw),
      by rw [← map_sub, ← hsub, LinearIsometryEquiv.symm_apply_apply]⟩

/-- Interior characterization of the `(m + 1)`-dimensional Lorentz cone. -/
theorem mem_interior_lorentzCone_succ_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ interior (lorentzCone (m + 1)) ↔
      √(∑ i : Fin m, (x i.castSucc) ^ 2) < x (Fin.last m) := by
  have hint := mem_interior_iff_of_homeomorph (lorentzEquivSecondOrder m).toHomeomorph
    (fun w ↦ lorentzEquivSecondOrder_mem_iff (x := w)) x
  rw [hint]
  change lorentzEquivSecondOrder m x ∈
    interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin m)) : Set _) ↔ _
  rw [ProperCone.mem_interior_secondOrderCone_iff, lorentzEquivSecondOrder_norm_snd]
  rfl

/-- Interior characterization of the 1-dimensional Lorentz cone. -/
theorem mem_interior_lorentzCone_one_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ interior (lorentzCone 1) ↔ 0 < x 0 := by
  rw [mem_interior_lorentzCone_succ_iff (m := 0) (x := x)]; simp

/-- Self-duality of the Lorentz cone under the standard Euclidean inner product. -/
theorem lorentzCone_selfDual {n : ℕ} (hn : 1 ≤ n)
    {f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))} :
    f ∈ dualCone (lorentzCone n) ↔
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f ∈ lorentzCone n := by
  cases n with
  | zero => omega
  | succ m =>
    let e := lorentzEquivSecondOrder m
    set u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm f
    have hinner : ∀ x, f x = inner ℝ (e u) (e x) := fun x ↦ by
      rw [LinearIsometryEquiv.inner_map_map]
      have hf : f = InnerProductSpace.toDual ℝ _ u :=
        (LinearIsometryEquiv.apply_symm_apply _ _).symm
      rw [hf]; rfl
    rw [mem_dualCone_iff, ← lorentzEquivSecondOrder_mem_iff, SetLike.mem_coe,
      ← ProperCone.innerDual_secondOrderCone (E := EuclideanSpace ℝ (Fin m)),
      ProperCone.mem_innerDual]
    refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
    · have hz' : e.symm z ∈ lorentzCone (m + 1) := by
        rw [← lorentzEquivSecondOrder_mem_iff, LinearIsometryEquiv.apply_symm_apply]; exact hz
      have h1 := h (e.symm z) hz'
      rwa [hinner, LinearIsometryEquiv.apply_symm_apply, real_inner_comm] at h1
    · rw [hinner, real_inner_comm]; exact h (lorentzEquivSecondOrder_mem_iff.mpr hx)

/-- Interior self-duality of the Lorentz cone under the standard Euclidean inner product. -/
theorem mem_interior_dualCone_lorentzCone_iff {n : ℕ} (hn : 1 ≤ n)
    {f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))} :
    f ∈ interior (dualCone (lorentzCone n)) ↔
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f ∈ interior (lorentzCone n) :=
  mem_interior_iff_of_homeomorph
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toHomeomorph
    (fun g ↦ (lorentzCone_selfDual hn (f := g)).symm) f

private def lorentzBoostMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E) :=
  let γ : ℝ := (√(1 - ‖v‖ ^ 2))⁻¹
  let c : ℝ := γ ^ 2 / (γ + 1)
  { toFun := fun z ↦
      WithLp.toLp 2 (γ * (z.fst + inner ℝ v z.snd),
        z.snd + (γ * z.fst + c * inner ℝ v z.snd) • v)
    map_add' := fun z₁ z₂ ↦ by
      apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
      · change γ * ((z₁.fst + z₂.fst) + inner ℝ v (z₁.snd + z₂.snd)) =
          γ * (z₁.fst + inner ℝ v z₁.snd) + γ * (z₂.fst + inner ℝ v z₂.snd)
        rw [inner_add_right]; ring
      · change (z₁.snd + z₂.snd) + (γ * (z₁.fst + z₂.fst) + c * inner ℝ v (z₁.snd + z₂.snd)) • v =
          (z₁.snd + (γ * z₁.fst + c * inner ℝ v z₁.snd) • v) +
            (z₂.snd + (γ * z₂.fst + c * inner ℝ v z₂.snd) • v)
        rw [inner_add_right]; module
    map_smul' := fun r z ↦ by
      apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
      · change γ * (r * z.fst + inner ℝ v (r • z.snd)) = r * (γ * (z.fst + inner ℝ v z.snd))
        rw [inner_smul_right]; ring
      · change r • z.snd + (γ * (r * z.fst) + c * inner ℝ v (r • z.snd)) • v =
          r • (z.snd + (γ * z.fst + c * inner ℝ v z.snd) • v)
        rw [inner_smul_right]; module }

private lemma lorentzBoost_identities {E : Type*} [NormedAddCommGroup E]
    {v : E} (hv : ‖v‖ < 1) :
    let γ : ℝ := (√(1 - ‖v‖ ^ 2))⁻¹
    let c : ℝ := γ ^ 2 / (γ + 1)
    0 < γ ∧ γ ^ 2 * ‖v‖ ^ 2 = γ ^ 2 - 1 ∧ c * ‖v‖ ^ 2 = γ - 1 ∧ c * (γ + 1) = γ ^ 2 := by
  intro γ c
  have h1m : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hs : 0 < √(1 - ‖v‖ ^ 2) := Real.sqrt_pos.mpr h1m
  have hs2 : (√(1 - ‖v‖ ^ 2)) ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (le_of_lt h1m)
  have hγ : 0 < γ := inv_pos.mpr hs
  have hγ1 : 0 < γ + 1 := by linarith
  have hγv : γ ^ 2 * ‖v‖ ^ 2 = γ ^ 2 - 1 := by
    have h1 : γ ^ 2 * (√(1 - ‖v‖ ^ 2)) ^ 2 = 1 := by
      rw [show γ ^ 2 * (√(1 - ‖v‖ ^ 2)) ^ 2 = (γ * √(1 - ‖v‖ ^ 2)) ^ 2 by ring,
        inv_mul_cancel₀ (ne_of_gt hs), one_pow]
    rw [hs2] at h1; linarith
  have hcv : c * ‖v‖ ^ 2 = γ - 1 := by
    rw [show c * ‖v‖ ^ 2 = (γ ^ 2 * ‖v‖ ^ 2) / (γ + 1) by ring, hγv]
    field_simp [ne_of_gt hγ1]; ring
  exact ⟨hγ, hγv, hcv, div_mul_cancel₀ _ (ne_of_gt hγ1)⟩

private lemma lorentzBoost_comp_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ < 1) (z : WithLp 2 (ℝ × E)) :
    lorentzBoostMap (-v) (lorentzBoostMap v z) = z := by
  obtain ⟨_, hγv, hcv, hc1⟩ := lorentzBoost_identities hv
  set γ : ℝ := (√(1 - ‖v‖ ^ 2))⁻¹; set c : ℝ := γ ^ 2 / (γ + 1)
  set t := z.fst; set y := z.snd; set p := inner ℝ v y
  have hinner_y' : inner ℝ v (y + (γ * t + c * p) • v) = γ * p + γ * t * ‖v‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; linear_combination p * hcv
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
  · dsimp only [lorentzBoostMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [norm_neg, inner_neg_left]
    change γ * (γ * (t + p) + -inner ℝ v (y + (γ * t + c * p) • v)) = t
    rw [hinner_y']; linear_combination -t * hγv
  · dsimp only [lorentzBoostMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [norm_neg, inner_neg_left]
    change (y + (γ * t + c * p) • v) +
        (γ * (γ * (t + p)) + c * -inner ℝ v (y + (γ * t + c * p) • v)) • (-v) = y
    rw [hinner_y', smul_neg, ← sub_eq_add_neg, add_sub_assoc, ← sub_smul]
    have hcoeff : (γ * t + c * p) - (γ * (γ * (t + p)) + c * -(γ * p + γ * t * ‖v‖ ^ 2)) = 0 := by
      linear_combination (γ * t) * hcv + p * hc1
    rw [hcoeff, zero_smul, add_zero]

private lemma lorentzBoost_quad_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ < 1) (z : WithLp 2 (ℝ × E)) :
    (lorentzBoostMap v z).fst ^ 2 - ‖(lorentzBoostMap v z).snd‖ ^ 2 =
      z.fst ^ 2 - ‖z.snd‖ ^ 2 := by
  obtain ⟨_, hγv, hcv, hc1⟩ := lorentzBoost_identities hv
  set γ : ℝ := (√(1 - ‖v‖ ^ 2))⁻¹; set c : ℝ := γ ^ 2 / (γ + 1)
  set t := z.fst; set y := z.snd; set p := inner ℝ v y; set r := γ * t + c * p
  have hnorm_y' : ‖y + r • v‖ ^ 2 = ‖y‖ ^ 2 + 2 * r * p + r ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm v y]
    dsimp [p]; ring
  change (γ * (t + p)) ^ 2 - ‖y + r • v‖ ^ 2 = t ^ 2 - ‖y‖ ^ 2
  rw [hnorm_y']
  have hstep : r ^ 2 * ‖v‖ ^ 2 + 2 * r * p = (γ * (t + p)) ^ 2 - t ^ 2 := by
    dsimp [r]; linear_combination t ^ 2 * hγv + (2 * γ * t * p + c * p ^ 2) * hcv + p ^ 2 * hc1
  linarith

private lemma lorentzBoost_mem_secondOrderCone_of_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ < 1) {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ ProperCone.secondOrderCone E) :
    lorentzBoostMap v z ∈ ProperCone.secondOrderCone E := by
  rw [ProperCone.mem_secondOrderCone_iff] at hz ⊢
  obtain ⟨hγ, _, _, _⟩ := lorentzBoost_identities hv
  have hfst : 0 ≤ (lorentzBoostMap v z).fst := by
    change 0 ≤ (√(1 - ‖v‖ ^ 2))⁻¹ * (z.fst + inner ℝ v z.snd)
    have hinner_ge : -(‖v‖ * ‖z.snd‖) ≤ inner ℝ v z.snd :=
      (abs_le.mp (abs_real_inner_le_norm v z.snd)).1
    exact mul_nonneg (le_of_lt hγ) (by nlinarith [norm_nonneg v, norm_nonneg z.snd])
  have hq := lorentzBoost_quad_eq hv z
  nlinarith [norm_nonneg z.snd, norm_nonneg (lorentzBoostMap v z).snd]

private def lorentzBoostEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ < 1) : WithLp 2 (ℝ × E) ≃ₗ[ℝ] WithLp 2 (ℝ × E) :=
  LinearEquiv.ofLinearMap (lorentzBoostMap v) (lorentzBoostMap (-v))
    (by
      apply LinearMap.ext; intro z
      have h := lorentzBoost_comp_neg (by rwa [norm_neg] : ‖-v‖ < 1) z
      rwa [neg_neg] at h)
    (by apply LinearMap.ext; intro z; exact lorentzBoost_comp_neg hv z)

/-- Every sole `(W, K)` of the `(n + 1)`-dimensional Lorentz cone is continuously affinely
isomorphic to the `n`-dimensional Euclidean unit ball `unitBall n`. -/
theorem lorentzCone_sole_affineEquiv_unitBall {n : ℕ}
    {W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))} [Nonempty W] {K : Set W}
    (hsole : IsSole (lorentzCone (n + 1)) W K) :
    ∃ e : W ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      Continuous e ∧ Continuous e.symm ∧ e '' K = unitBall n := by
  rw [isSole_def] at hsole
  obtain ⟨f, hf, α, hα, rfl, rfl⟩ := hsole
  let E := EuclideanSpace ℝ (Fin n)
  let e₀ := lorentzEquivSecondOrder n
  let u₀ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm f
  have hu₀_int : u₀ ∈ interior (lorentzCone (n + 1)) :=
    (mem_interior_dualCone_lorentzCone_iff (Nat.succ_pos n)).mp hf
  let u := e₀ u₀
  have hu_int : ‖u.snd‖ < u.fst := by
    rw [lorentzEquivSecondOrder_norm_snd]; exact mem_interior_lorentzCone_succ_iff.mp hu₀_int
  set a := u.fst; set w := u.snd
  have ha : 0 < a := lt_of_le_of_lt (norm_nonneg w) hu_int
  let v : E := a⁻¹ • w
  have hv : ‖v‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_lt_iff₀ ha, mul_one]
    exact hu_int
  obtain ⟨hγ, _, _, _⟩ := lorentzBoost_identities hv
  set γ : ℝ := (√(1 - ‖v‖ ^ 2))⁻¹
  let T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] WithLp 2 (ℝ × E) :=
    e₀.toLinearEquiv.trans (lorentzBoostEquiv hv)
  have hT_cone : ∀ x, T x ∈ ProperCone.secondOrderCone E ↔ x ∈ lorentzCone (n + 1) := by
    intro x; rw [← lorentzEquivSecondOrder_mem_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ lorentzBoost_mem_secondOrderCone_of_mem hv h⟩
    have h1 := lorentzBoost_mem_secondOrderCone_of_mem (by rwa [norm_neg] : ‖-v‖ < 1) h
    rwa [show lorentzBoostMap (-v) (T x) = e₀ x from lorentzBoost_comp_neg hv (e₀ x)] at h1
  have hT_fst : ∀ x, (T x).fst = (γ / a) * f x := fun x ↦ by
    have hfx : f x = inner ℝ u (e₀ x) := by
      rw [LinearIsometryEquiv.inner_map_map]
      have hf' : f = InnerProductSpace.toDual ℝ _ u₀ :=
        (LinearIsometryEquiv.apply_symm_apply _ _).symm
      rw [hf']; rfl
    have hinner : inner ℝ u (e₀ x) = a * (e₀ x).fst + inner ℝ w (e₀ x).snd := by
      rw [WithLp.prod_inner_apply]; simp [a, w, mul_comm]
    rw [hfx, hinner]
    change γ * ((e₀ x).fst + inner ℝ (a⁻¹ • w) (e₀ x).snd) =
      (γ / a) * (a * (e₀ x).fst + inner ℝ w (e₀ x).snd)
    rw [inner_smul_left, RCLike.conj_to_real]; field_simp [ne_of_gt ha]
  set c₀ : ℝ := (γ / a) * α
  have hc₀ : 0 < c₀ := mul_pos (div_pos hγ ha) hα
  have hT_hyp : ∀ x, x ∈ soleHyperplane f α ↔ (T x).fst = c₀ := fun x ↦ by
    rw [mem_soleHyperplane_iff, hT_fst x]
    exact ⟨fun hx ↦ by rw [hx], fun hx ↦ mul_left_cancel₀ (ne_of_gt (div_pos hγ ha)) hx⟩
  have hne : Nonempty (soleHyperplane f α) :=
    nonempty_soleHyperplane (isProperCone_lorentzCone (Nat.succ_pos n)) hf α
  have hT_dir : ∀ d : (soleHyperplane f α).direction, (T (d : _)).fst = 0 := fun d ↦ by
    rw [hT_fst, (mem_direction_soleHyperplane_iff hne).mp d.property, mul_zero]
  let sndLin : WithLp 2 (ℝ × E) →ₗ[ℝ] E :=
    { toFun := fun z ↦ z.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let linEquiv : (soleHyperplane f α).direction ≃ₗ[ℝ] E :=
    { toFun := fun d ↦ c₀⁻¹ • sndLin (T (d : _))
      invFun := fun y ↦
        ⟨T.symm (WithLp.toLp 2 (0, c₀ • y)), by
          rw [mem_direction_soleHyperplane_iff hne]
          have h1 := hT_fst (T.symm (WithLp.toLp 2 (0, c₀ • y)))
          rw [LinearEquiv.apply_symm_apply] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt (div_pos hγ ha))⟩
      map_add' := fun d₁ d₂ ↦ by
        rw [Submodule.coe_add, map_add, map_add, smul_add]
      map_smul' := fun r d ↦ by
        rw [Submodule.coe_smul_of_tower, map_smul, map_smul, RingHom.id_apply, smul_comm]
      left_inv := fun d ↦ by
        apply Subtype.ext; apply T.injective; rw [LinearEquiv.apply_symm_apply]
        apply WithLp.ofLp_injective 2; refine Prod.ext (hT_dir d).symm ?_
        change c₀ • (c₀⁻¹ • (T (d : _)).snd) = (T (d : _)).snd
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc₀), one_smul]
      right_inv := fun y ↦ by
        change c₀⁻¹ • (T (T.symm (WithLp.toLp 2 (0, c₀ • y)))).snd = y
        rw [LinearEquiv.apply_symm_apply]; change c₀⁻¹ • (c₀ • y) = y
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc₀), one_smul] }
  let e : soleHyperplane f α ≃ᵃ[ℝ] E :=
    { toFun := fun x ↦ c₀⁻¹ • sndLin (T (x : _))
      invFun := fun y ↦ ⟨T.symm (WithLp.toLp 2 (c₀, c₀ • y)), by
        rw [hT_hyp, LinearEquiv.apply_symm_apply]; rfl⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply T.injective; rw [LinearEquiv.apply_symm_apply]
        apply WithLp.ofLp_injective 2; refine Prod.ext ((hT_hyp (x : _)).mp x.property).symm ?_
        change c₀ • (c₀⁻¹ • (T (x : _)).snd) = (T (x : _)).snd
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc₀), one_smul]
      right_inv := fun y ↦ by
        change c₀⁻¹ • (T (T.symm (WithLp.toLp 2 (c₀, c₀ • y)))).snd = y
        rw [LinearEquiv.apply_symm_apply]; change c₀⁻¹ • (c₀ • y) = y
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc₀), one_smul]
      linear := linEquiv
      map_vadd' := fun x d ↦ by
        change c₀⁻¹ • sndLin (T ((d : _) + (x : _))) =
          c₀⁻¹ • sndLin (T (d : _)) + c₀⁻¹ • sndLin (T (x : _))
        rw [map_add, map_add, smul_add] }
  have he_cont : Continuous e :=
    continuous_const.smul ((sndLin.comp T.toLinearMap).continuous_of_finiteDimensional.comp
      continuous_subtype_val)
  let liftLin : E →ₗ[ℝ] WithLp 2 (ℝ × E) :=
    { toFun := fun y ↦ WithLp.toLp 2 (0, c₀ • y)
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; exact Prod.ext (by simp) (smul_add _ _ _)
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; exact Prod.ext (by simp) (smul_comm _ _ _) }
  have hes_cont : Continuous e.symm := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun y : E ↦ T.symm (WithLp.toLp 2 (c₀, c₀ • y))) =
        fun y ↦ T.symm (WithLp.toLp 2 (c₀, (0 : E))) + T.symm (liftLin y) := by
      funext y
      rw [← map_add]; congr 1
      apply WithLp.ofLp_injective 2; exact Prod.ext (by simp [liftLin]) (by simp [liftLin])
    rw [hfun]
    exact continuous_const.add (T.symm.toLinearMap.comp liftLin).continuous_of_finiteDimensional
  have himg : e '' {x : soleHyperplane f α |
      (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ lorentzCone (n + 1)} = unitBall n := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_unitBall_iff]
      have hxC : T (x : _) ∈ ProperCone.secondOrderCone E := (hT_cone _).mpr hx
      rw [ProperCone.mem_secondOrderCone_iff, (hT_hyp (x : _)).mp x.property] at hxC
      change ‖c₀⁻¹ • (T (x : _)).snd‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc₀, inv_mul_le_iff₀ hc₀, mul_one]
      exact hxC
    · rw [mem_unitBall_iff] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change (e.symm y : EuclideanSpace ℝ (Fin (n + 1))) ∈ lorentzCone (n + 1); rw [← hT_cone]
      change T (T.symm (WithLp.toLp 2 (c₀, c₀ • y))) ∈ ProperCone.secondOrderCone E
      rw [LinearEquiv.apply_symm_apply, ProperCone.mem_secondOrderCone_iff]
      change ‖c₀ • y‖ ≤ c₀; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc₀]; nlinarith
  exact ⟨e, he_cont, hes_cont, himg⟩

private lemma exists_sole_lorentzCone_succ (n : ℕ) :
    ∃ (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (_ : Nonempty W) (K : Set W),
      IsSole (lorentzCone (n + 1)) W K := by
  let u : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.lastCases (1 : ℝ) (fun _ : Fin n ↦ (0 : ℝ)))
  have hu_int : u ∈ interior (lorentzCone (n + 1)) := by
    rw [mem_interior_lorentzCone_succ_iff]; simp [u]
  let f : StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) u
  have hf : f ∈ interior (dualCone (lorentzCone (n + 1))) := by
    rw [mem_interior_dualCone_lorentzCone_iff (Nat.succ_pos n)]; simpa [f] using hu_int
  have hne := nonempty_soleHyperplane (isProperCone_lorentzCone (Nat.succ_pos n)) hf 1
  exact ⟨soleHyperplane f 1, hne,
    {x : soleHyperplane f 1 | (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ lorentzCone (n + 1)},
    by rw [isSole_def]; exact ⟨f, hf, 1, one_pos, rfl, rfl⟩⟩

/-- Reduction of the maximal exponent of `lorentzCone (n + 1)` to the affine maximal exponent
of the Euclidean unit ball `unitBall n`. -/
theorem maximalExponent_lorentzCone_succ_eq_affine (n : ℕ) :
    maximalExponent (lorentzCone (n + 1)) = affineMaximalExponent (unitBall n) := by
  rw [prop_sup_over_soles (isProperCone_lorentzCone (Nat.succ_pos n))]
  apply le_antisymm
  · refine iSup_le fun W ↦ iSup_le fun _ ↦ iSup_le fun K ↦ iSup_le fun hsole ↦ ?_
    obtain ⟨e, he_cont, hes_cont, himg⟩ := lorentzCone_sole_affineEquiv_unitBall hsole
    rw [affineMaximalExponent_congr e he_cont hes_cont himg]
  · obtain ⟨W, hneW, K, hsole⟩ := exists_sole_lorentzCone_succ n
    obtain ⟨e, he_cont, hes_cont, himg⟩ := lorentzCone_sole_affineEquiv_unitBall hsole
    rw [← affineMaximalExponent_congr e he_cont hes_cont himg]
    exact le_iSup_of_le W (le_iSup_of_le hneW (le_iSup_of_le K (le_iSup_of_le hsole le_rfl)))

/-- Transfer a `unitBall n`-primitive affine map with affine primitivity index `k` to a
`lorentzCone (n + 1)`-primitive linear map with the same primitivity index `k`. -/
theorem exists_lorentzCone_primitive_of_unitBall {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΦ : IsAffinePrimitive (unitBall n) Φ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      IsConePrimitive (lorentzCone (n + 1)) Ψ ∧
        primitivityIndex (lorentzCone (n + 1)) Ψ = affinePrimitivityIndex (unitBall n) Φ := by
  obtain ⟨W, _, K, hsole⟩ := exists_sole_lorentzCone_succ n
  obtain ⟨e, he_cont, hes_cont, himg⟩ := lorentzCone_sole_affineEquiv_unitBall hsole
  let ΦW : W →ᵃ[ℝ] W := e.symm.toAffineMap.comp (Φ.comp e.toAffineMap)
  have hconj : e.toAffineMap.comp (ΦW.comp e.symm.toAffineMap) = Φ := by ext y; simp [ΦW]
  have hΦW : IsAffinePrimitive K ΦW := by
    rw [← isAffinePrimitive_congr_iff e he_cont hes_cont himg ΦW, hconj]; exact hΦ
  have hidxW : affinePrimitivityIndex K ΦW = affinePrimitivityIndex (unitBall n) Φ := by
    rw [← affinePrimitivityIndex_congr e he_cont hes_cont himg ΦW, hconj]
  obtain ⟨Ψ, hΨ, hidx⟩ :=
    exists_conePrimitive_of_sole (isProperCone_lorentzCone (Nat.succ_pos n)) hsole hΦW
  exact ⟨Ψ, hΨ, hidx.trans hidxW⟩

/-- Every `lorentzCone 1`-primitive map has primitivity index `1`. -/
theorem primitivityIndex_lorentzCone_one_eq_one
    {Ψ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hΨ : IsConePrimitive (lorentzCone 1) Ψ) :
    primitivityIndex (lorentzCone 1) Ψ = 1 := by
  rw [primitivityIndex_eq_iff hΨ one_pos]
  rw [isConePrimitive_iff] at hΨ
  obtain ⟨hpos, k, hk_pos, hk_sp⟩ := hΨ
  rw [isConePositive_iff] at hpos; rw [isStrictlyConePositive_iff] at hk_sp
  refine ⟨?_, fun j hj hlt ↦ by omega⟩
  rw [pow_one, isStrictlyConePositive_iff]
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₀_mem : e₀ ∈ lorentzCone 1 := by rw [mem_lorentzCone_one_iff]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [e₀] at this
  have hscale : ∀ x : EuclideanSpace ℝ (Fin 1), x = x 0 • e₀ := fun x ↦ by
    ext i; rw [Fin.eq_zero i]; simp [e₀]
  have hΨ_apply : ∀ x : EuclideanSpace ℝ (Fin 1), (Ψ x) 0 = (Ψ e₀) 0 * x 0 := fun x ↦ by
    have h1 : Ψ x = x 0 • Ψ e₀ := by conv_lhs => rw [hscale x]; rw [map_smul]
    rw [h1]; change x 0 * (Ψ e₀) 0 = _; exact mul_comm _ _
  have hΨ_pow_apply : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)),
      ((Ψ ^ m) x) 0 = ((Ψ e₀) 0) ^ m * x 0 := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [pow_succ', mul_apply_eq_comp, hΨ_apply, ih, pow_succ']; ring
  have hk_int := hk_sp e₀ he₀_mem he₀_ne
  rw [mem_interior_lorentzCone_one_iff, hΨ_pow_apply k e₀] at hk_int
  have hc_nonneg : 0 ≤ (Ψ e₀) 0 := mem_lorentzCone_one_iff.mp (hpos e₀ he₀_mem)
  have hc_pos : 0 < (Ψ e₀) 0 := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle hc_nonneg, zero_pow (Nat.ne_of_gt hk_pos), zero_mul] at hk_int
    exact lt_irrefl 0 hk_int
  intro x hx hx0
  rw [mem_interior_lorentzCone_one_iff, hΨ_apply x]
  have hx_pos : 0 < x 0 := by
    by_contra hle; push Not at hle
    exact hx0 (by rw [hscale x, le_antisymm hle (mem_lorentzCone_one_iff.mp hx), zero_smul])
  exact mul_pos hc_pos hx_pos

/-- The identity map is `lorentzCone 1`-primitive with primitivity index `1`. -/
theorem isConePrimitive_id_lorentzCone_one :
    IsConePrimitive (lorentzCone 1) (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) := by
  rw [isConePrimitive_iff]
  refine ⟨by rw [isConePositive_iff]; exact fun _ hx ↦ hx, 1, one_pos, ?_⟩
  rw [pow_one, isStrictlyConePositive_iff]
  intro x hx hx0
  rw [LinearMap.id_apply, mem_interior_lorentzCone_one_iff]
  by_contra hle; push Not at hle
  have h0 : x 0 = 0 := le_antisymm hle (mem_lorentzCone_one_iff.mp hx)
  exact hx0 (by ext i; rw [Fin.eq_zero i, h0]; rfl)

/-- The maximal exponent of the 1-dimensional Lorentz cone is `1`. -/
theorem maximalExponent_lorentzCone_one : maximalExponent (lorentzCone 1) = 1 := by
  apply le_antisymm
  · rw [maximalExponent_le_iff]; intro Ψ hΨ
    rw [primitivityIndex_lorentzCone_one_eq_one hΨ]; exact le_rfl
  · have hid := isConePrimitive_id_lorentzCone_one
    have hle := le_maximalExponent hid
    rwa [primitivityIndex_lorentzCone_one_eq_one hid, Nat.cast_one] at hle

end LorentzConeSection

end

end

end Papers.arxiv_2311_18634
