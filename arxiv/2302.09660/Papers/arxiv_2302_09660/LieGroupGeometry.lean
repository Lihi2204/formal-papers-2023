module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2302_09660.GeneralTheory
public import TauCeti.Algebra.Lie.InvariantForm.Positive
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.InvariantVectorField.Distribution
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.TwoForm.Basic

/-!
# Manifold and Lie-Group Theory of Left-Invariant $k$-Symplectic Structures

This module formalizes the smooth-manifold and Lie-group foundations of Ait Brik and Boucetta
(`arXiv:2302.09660v1`):

1. **Smooth $k$-symplectic manifolds** (`KSymplecticManifoldStructure`): a family of `k` closed
   smooth differential 2-forms `ω_α` with trivial joint kernel together with a smooth involutive
   rank-`n k` tangent distribution `E` on a manifold of dimension `n (k + 1)` on which every `ω_α`
   vanishes.
2. **Left-invariant $k$-symplectic structures on smooth Lie groups**
   (`LeftInvariantKSymplecticStructure`) and the equivalence (`leftInvariantKSymplecticEquiv`,
   `leftInvariantKSymplecticEquivDerivation`) with algebraic `KSymplecticStructure`s on the Lie
   algebra `GroupLieAlgebra I G` (and `LeftInvariantDerivation I G`).
3. **Non-existence of left-invariant $k$-symplectic structures on compact semisimple Lie groups**
   (`killingForm_self_neg_of_compact_isSemisimple`,
   `isEmpty_leftInvariantKSymplecticStructure_of_compact_isSemisimple`).

## Source correspondence

* Section 2 definition of $k$-symplectic manifolds (`main.tex:292-298`), left-invariant
  $k$-symplectic structures on Lie groups, and Lie-algebraic reduction (`main.tex:300-309`).
* Lie-group statement of Corollary 2.2 (`main.tex:462-464`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open Bundle Function LieAlgebra Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

/-! ### Smooth $k$-symplectic manifolds and left-invariant structures on Lie groups -/

section ManifoldAndLieGroup

/-- A $k$-symplectic structure on a smooth manifold `M` modelled on a finite-dimensional real space
`E` of dimension `n * (k + 1)` (`0 < k`, `0 < n`) consists of `k` closed smooth 2-forms with
trivial joint kernel and an involutive smooth distribution of rank `n * k` isotropic for each
2-form. -/
structure KSymplecticManifoldStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (k : ℕ) where
  /-- Positive integer multiplicity `n` with `dim E = n * (k + 1)` and `rank dist = n * k`. -/
  rankFactor : ℕ
  /-- Positivity of `k`. -/
  hk : 0 < k
  /-- Positivity of `rankFactor`. -/
  hrankFactor : 0 < rankFactor
  /-- Dimension formula `dim E = n * (k + 1)`. -/
  finrank_eq : Module.finrank ℝ E = rankFactor * (k + 1)
  /-- Family `(ω₁, …, ωₖ)` of smooth differential 2-forms on `M`. -/
  forms : Fin k → TauCeti.SmoothTwoForm I M
  /-- Each `ω_α` is closed (`dω_α = 0`). -/
  isClosed : ∀ α, (forms α).IsClosed
  /-- Pointwise vanishing of the joint kernel `⋂_α ker (ω_α)_x = ⊥`. -/
  iInf_ker_eq_bot : ∀ x : M,
    (⨅ α, LinearMap.ker (TauCeti.SmoothForm.bilinFormAt (forms α) x)) = ⊥
  /-- Characteristic tangent distribution `dist` of rank `n * k`. -/
  dist : ∀ x : M, Submodule ℝ (TangentSpace I x)
  /-- Smoothness and rank `n * k` of `dist`. -/
  isContMDiffDist : TauCeti.IsContMDiffDistribution I ∞ (rankFactor * k) dist
  /-- Frobenius involutivity of `dist`. -/
  isInvolutive : TauCeti.IsInvolutiveDistribution I dist
  /-- Pointwise isotropy `(ω_α)_x(u, v) = 0` for `u, v ∈ dist x`. -/
  isotropic : ∀ (α : Fin k) (x : M) {u v : TangentSpace I x},
    u ∈ dist x → v ∈ dist x → TauCeti.SmoothBundleForm.eval₂ (forms α) x u v = 0

/-- A left-invariant $k$-symplectic structure on a smooth Lie group `G` is a smooth
`KSymplecticManifoldStructure` whose 2-forms and distribution are invariant under left
translations `L_g = (g * ·)`. -/
@[ext]
structure LeftInvariantKSymplecticStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (k : ℕ) extends KSymplecticManifoldStructure I G k where
  /-- Left-translation invariance `L_g^* ω_α = ω_α` for every `g : G`. -/
  forms_leftInvariant : ∀ (α : Fin k) (g : G),
    TauCeti.SmoothForm.mpullback (g * ·) contMDiff_mul_left (forms α) = forms α
  /-- Left-translation invariance `(dL_g)_x (dist x) = dist (g * x)` for all `g, x : G`. -/
  dist_leftInvariant : ∀ g x : G,
    (dist x).map (mfderiv I I (g * ·) x : TangentSpace I x →L[ℝ] TangentSpace I (g * x)).toLinearMap
      = dist (g * x)

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private def bilinFormToCLM (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap.comp θ)

@[simp]
private lemma bilinFormToCLM_apply (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E) :
    bilinFormToCLM θ u v = θ u v := (rfl)

/-- Left-invariant smooth 2-form on a smooth Lie group `G` extending an alternating bilinear form
`θ` on `GroupLieAlgebra I G`. -/
def leftInvariantSmoothTwoForm (θ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hAlt : θ.IsAlt) : TauCeti.SmoothTwoForm I G := by
  have _ : IsManifold I 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let θ_E : E →L[ℝ] E →L[ℝ] ℝ := bilinFormToCLM (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  let θ_clm : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ := θ_E
  let A_E : E [⋀^Fin 2]→L[ℝ] ℝ :=
    (2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ θ_E
  let A : TangentSpace I (1 : G) [⋀^Fin 2]→L[ℝ] ℝ := A_E
  let φ : TauCeti.RoughForm I G ℝ 2 :=
    fun g ↦ A.compContinuousLinearMap (mfderiv I I (g⁻¹ * ·) g)
  let β : ∀ g : G, TangentSpace I g →L[ℝ] TangentSpace I g →L[ℝ] ℝ :=
    TauCeti.leftInvariantBilinearForm θ_clm
  have hβ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun g ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun g : G ↦ TangentSpace I g →L[ℝ] TangentSpace I g →L[ℝ] ℝ) g (β g)) :=
    TauCeti.contMDiff_leftInvariantBilinearForm (I := I) (G := G)
      (m := ∞) (n := ∞) (by simp) θ_clm
  have hφ_smooth : TauCeti.IsSmoothForm I ∞ φ := by
    rw [TauCeti.isSmoothForm_def]
    intro x₀
    refine TauCeti.contMDiffAt_continuousAlternatingMap_bundle_of_bilinear (hβ_smooth x₀)
      fun x v ↦ ?_
    let u₀ : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x (v 0)
    let u₁ : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x (v 1)
    have hskew : θ u₁ u₀ = -θ u₀ u₁ := by
      have h := hAlt (u₀ + u₁)
      simp only [map_add, LinearMap.add_apply, hAlt _, zero_add, add_zero] at h
      linarith
    have hv_eq : (fun i : Fin 2 ↦ (mfderiv I I (x⁻¹ * ·) x (v i) : E)) = ![(u₀ : E), (u₁ : E)] := by
      funext i; fin_cases i <;> rfl
    change A_E (fun i ↦ mfderiv I I (x⁻¹ * ·) x (v i)) =
      TauCeti.leftInvariantBilinearForm θ_clm x (v 0) (v 1)
    rw [hv_eq]
    change ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ θ_E)
      ![(u₀ : E), (u₁ : E)] = TauCeti.leftInvariantBilinearForm θ_clm x (v 0) (v 1)
    rw [ContinuousAlternatingMap.smul_apply,
      TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
      TauCeti.leftInvariantBilinearForm_apply]
    change (2⁻¹ : ℝ) * (θ u₀ u₁ - θ u₁ u₀) = θ u₀ u₁
    rw [hskew]
    ring
  exact ⟨φ, hφ_smooth.mem_smoothBundleForms⟩

@[simp]
lemma leftInvariantSmoothTwoForm_apply (θ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hAlt : θ.IsAlt) (g : G) (v w : TangentSpace I g) :
    (leftInvariantSmoothTwoForm θ hAlt).1 g ![v, w] =
      θ (mfderiv I I (g⁻¹ * ·) g v) (mfderiv I I (g⁻¹ * ·) g w) := by
  let θ_E : E →L[ℝ] E →L[ℝ] ℝ := bilinFormToCLM (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  let u₀ : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g v
  let u₁ : GroupLieAlgebra I G := mfderiv I I (g⁻¹ * ·) g w
  let u₀E : E := u₀
  let u₁E : E := u₁
  have hv_eq : (fun i : Fin 2 ↦ (mfderiv I I (g⁻¹ * ·) g (![v, w] i) : E)) = ![u₀E, u₁E] := by
    funext i; fin_cases i <;> simp [u₀E, u₁E, u₀, u₁]
  change ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ θ_E)
    (fun i ↦ mfderiv I I (g⁻¹ * ·) g (![v, w] i)) = θ u₀ u₁
  rw [hv_eq, ContinuousAlternatingMap.smul_apply,
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]
  change (2⁻¹ : ℝ) * (θ u₀ u₁ - θ u₁ u₀) = θ u₀ u₁
  have hskew : θ u₁ u₀ = -θ u₀ u₁ := by
    have h := hAlt (u₀ + u₁)
    simp only [map_add, LinearMap.add_apply, hAlt _, zero_add, add_zero] at h
    linarith
  rw [hskew]
  ring

open TauCeti.SmoothBundleForm (eval₂_apply) in
lemma leftInvariantSmoothTwoForm_eval₂ (θ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hAlt : θ.IsAlt) (g : G) (v w : TangentSpace I g) :
    TauCeti.SmoothBundleForm.eval₂ (leftInvariantSmoothTwoForm θ hAlt) g v w =
      θ (mfderiv I I (g⁻¹ * ·) g v) (mfderiv I I (g⁻¹ * ·) g w) := by
  rw [eval₂_apply]
  exact leftInvariantSmoothTwoForm_apply θ hAlt g v w

open TauCeti.SmoothForm (bilinFormAt_apply) in
@[simp]
lemma bilinFormAt_one_leftInvariantSmoothTwoForm (θ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hAlt : θ.IsAlt) :
    TauCeti.SmoothForm.bilinFormAt (leftInvariantSmoothTwoForm θ hAlt) (1 : G) = θ := by
  ext u v
  rw [bilinFormAt_apply, leftInvariantSmoothTwoForm_eval₂,
    show ((1 : G)⁻¹ * ·) = id by funext x; simp, mfderiv_id]
  rfl

lemma mpullback_mul_left_leftInvariantSmoothTwoForm
    (θ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hAlt : θ.IsAlt) (g : G) :
    TauCeti.SmoothForm.mpullback (g * ·) contMDiff_mul_left (leftInvariantSmoothTwoForm θ hAlt) =
      leftInvariantSmoothTwoForm θ hAlt := by
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.SmoothForm.mpullback_apply]
  have htuple : (fun i ↦ mfderiv I I (g * ·) x (![v 0, v 1] i)) =
      ![mfderiv I I (g * ·) x (v 0), mfderiv I I (g * ·) x (v 1)] := by
    funext i; fin_cases i <;> simp
  rw [htuple, leftInvariantSmoothTwoForm_apply, leftInvariantSmoothTwoForm_apply]
  have hcomp : ∀ w : TangentSpace I x,
      mfderiv I I ((g * x)⁻¹ * ·) (g * x) (mfderiv I I (g * ·) x w) =
        mfderiv I I (x⁻¹ * ·) x w := by
    intro w
    have hd1 : MDifferentiableAt I I ((g * x)⁻¹ * ·) (g * x) :=
      (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt I I (g * ·) x :=
      (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
    have hd := mfderiv_comp x hd1 hd2
    have hfun : (((g * x)⁻¹ * ·) ∘ (g * ·)) = (x⁻¹ * ·) := by
      funext y; simp [Function.comp_apply, mul_assoc]
    rw [hfun] at hd
    exact (DFunLike.congr_fun hd w).symm
  rw [hcomp (v 0), hcomp (v 1)]

lemma isClosed_leftInvariantSmoothTwoForm (θ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hθ : IsLieTwoCocycle θ) :
    (leftInvariantSmoothTwoForm θ hθ.isAlt).IsClosed := by
  have _ : IsManifold I 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro x
  ext w
  change TauCeti.mextDeriv (leftInvariantSmoothTwoForm θ hθ.isAlt).1 x w = 0
  let u : Fin 3 → GroupLieAlgebra I G := fun i ↦ mfderiv I I (x⁻¹ * ·) x (w i)
  let U : Fin 3 → Π y : G, TangentSpace I y := fun i ↦ mulInvariantVectorField (u i)
  have hw_eq : w = ![U 0 x, U 1 x, U 2 x] := by
    funext i
    fin_cases i <;> exact (TauCeti.mulInvariantVectorField_mfderiv_inv_mul (w _)).symm
  rw [hw_eq]
  have hconst : ∀ a b : GroupLieAlgebra I G,
      (fun y : G ↦ (leftInvariantSmoothTwoForm θ hθ.isAlt).1 y
        ![mulInvariantVectorField a y, mulInvariantVectorField b y]) = fun _ ↦ θ a b := by
    intro a b
    funext y
    rw [leftInvariantSmoothTwoForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  have hd := TauCeti.SmoothForm.mextDeriv_apply_two (φ := leftInvariantSmoothTwoForm θ hθ.isAlt)
    (x := x) (U := U 0) (V := U 1) (W := U 2)
    (mdifferentiableAt_mulInvariantVectorField (u 0))
    (mdifferentiableAt_mulInvariantVectorField (u 1))
    (mdifferentiableAt_mulInvariantVectorField (u 2))
  rw [hd]
  dsimp only [U]
  rw [hconst, hconst, hconst]
  simp only [mvfderiv_const, zero_apply, sub_zero, add_zero,
    zero_sub, ← mulInvariantVector_mlieBracket, ← GroupLieAlgebra.bracket_def,
    leftInvariantSmoothTwoForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  have hcyc := hθ.cyclic (u 0) (u 1) (u 2)
  have hwu : θ ⁅u 0, u 2⁆ (u 1) = -θ ⁅u 2, u 0⁆ (u 1) := by
    rw [← lie_skew (u 0) (u 2), map_neg, LinearMap.neg_apply]
  rw [hwu]
  linear_combination -hcyc

private lemma leftInvariant_dist_eq {k : ℕ} (S : LeftInvariantKSymplecticStructure I G k) :
    S.dist = TauCeti.mulInvariantDistribution (S.dist (1 : G)) := by
  funext g
  have h1 := S.dist_leftInvariant g (1 : G)
  have h2 := TauCeti.map_mfderiv_mul_left_mulInvariantDistribution (S := S.dist (1 : G)) g (1 : G)
  rw [TauCeti.mulInvariantDistribution_one] at h2
  have hcomb : S.dist (g * 1) = TauCeti.mulInvariantDistribution (S.dist (1 : G)) (g * 1) :=
    h1.symm.trans h2
  rwa [mul_one] at hcomb

private lemma leftInvariant_form_apply_mulInvariantVectorField {k : ℕ}
    (S : LeftInvariantKSymplecticStructure I G k) (α : Fin k)
    (a b : GroupLieAlgebra I G) (y : G) :
    (S.forms α).1 y ![mulInvariantVectorField a y, mulInvariantVectorField b y] =
      TauCeti.SmoothForm.bilinFormAt (S.forms α) (1 : G) a b := by
  have _ : IsManifold I 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hpull := S.forms_leftInvariant α y⁻¹
  have heval := congrArg (fun φ : TauCeti.SmoothTwoForm I G ↦
    φ.1 y ![mulInvariantVectorField a y, mulInvariantVectorField b y]) hpull
  rw [TauCeti.SmoothForm.mpullback_apply] at heval
  have htuple : (fun i ↦ mfderiv I I (y⁻¹ * ·) y
      (![mulInvariantVectorField a y, mulInvariantVectorField b y] i)) =
      ![mulInvariantVectorField a (y⁻¹ * y), mulInvariantVectorField b (y⁻¹ * y)] := by
    funext i
    fin_cases i <;> exact mfderiv_mul_left_mulInvariantVectorField y⁻¹ y _
  rw [htuple] at heval
  have h1 : (fun z : G ↦ (S.forms α).1 z
      ![mulInvariantVectorField a z, mulInvariantVectorField b z]) (y⁻¹ * y) =
      (S.forms α).1 y ![mulInvariantVectorField a y, mulInvariantVectorField b y] := heval
  rw [inv_mul_cancel] at h1
  dsimp only at h1
  rw [mulInvariantVectorField_one, mulInvariantVectorField_one] at h1
  rw [← h1, TauCeti.SmoothForm.bilinFormAt_apply, TauCeti.SmoothBundleForm.eval₂_apply]

/-- Extract an algebraic `KSymplecticStructure` on `GroupLieAlgebra I G` from a
`LeftInvariantKSymplecticStructure` on `G` by evaluating at the identity `1 : G`. -/
def LeftInvariantKSymplecticStructure.toLieAlgebra {k : ℕ}
    (S : LeftInvariantKSymplecticStructure I G k) :
    KSymplecticStructure k (GroupLieAlgebra I G) := by
  have _ : IsManifold I 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hdist_eq := leftInvariant_dist_eq S
  have hlie_mem : ∀ {u v : GroupLieAlgebra I G}, u ∈ S.dist (1 : G) → v ∈ S.dist (1 : G) →
      ⁅u, v⁆ ∈ S.dist (1 : G) := by
    intro u v hu hv
    have hinv : TauCeti.IsInvolutiveDistribution I
        (TauCeti.mulInvariantDistribution (S.dist (1 : G))) := hdist_eq ▸ S.isInvolutive
    exact TauCeti.lie_mem_of_isInvolutiveDistribution_mulInvariantDistribution hinv hu hv
  let hSubalg : LieSubalgebra ℝ (GroupLieAlgebra I G) :=
    { S.dist (1 : G) with
      lie_mem' := hlie_mem }
  refine
    { rankFactor := S.rankFactor
      hk := S.hk
      hrankFactor := S.hrankFactor
      finiteDimensional := (inferInstance : FiniteDimensional ℝ E)
      finrank_eq := S.finrank_eq
      subalg := hSubalg
      finrank_subalg := S.isContMDiffDist.finrank_eq (1 : G)
      forms := fun α ↦ TauCeti.SmoothForm.bilinFormAt (S.forms α) (1 : G)
      isCocycle := fun α ↦
        { isAlt := TauCeti.SmoothForm.isAlt_bilinFormAt (S.forms α) (1 : G)
          cocycle_cyclic := LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ by
            have hcl : TauCeti.mextDeriv (S.forms α).1 (1 : G) ![u, v, w] = 0 := by
              have h0 := (TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp
                (S.isClosed α) (1 : G)
              rw [h0]
              rfl
            have h1 : ![u, v, w] = ![mulInvariantVectorField u (1 : G),
                mulInvariantVectorField v (1 : G), mulInvariantVectorField w (1 : G)] := by
              simp [mulInvariantVectorField_one]
            rw [h1] at hcl
            have hd := TauCeti.SmoothForm.mextDeriv_apply_two (φ := S.forms α) (x := (1 : G))
              (U := mulInvariantVectorField u) (V := mulInvariantVectorField v)
              (W := mulInvariantVectorField w)
              (mdifferentiableAt_mulInvariantVectorField u)
              (mdifferentiableAt_mulInvariantVectorField v)
              (mdifferentiableAt_mulInvariantVectorField w)
            rw [hd] at hcl
            simp only [leftInvariant_form_apply_mulInvariantVectorField S α, mvfderiv_const,
              zero_apply, sub_zero, add_zero, zero_sub,
              ← GroupLieAlgebra.bracket_def, mulInvariantVectorField_one] at hcl
            have hval : ∀ p q : GroupLieAlgebra I G,
                (S.forms α).1 (1 : G) ![p, q] =
                  TauCeti.SmoothForm.bilinFormAt (S.forms α) (1 : G) p q := fun p q ↦ by
              rw [TauCeti.SmoothForm.bilinFormAt_apply, TauCeti.SmoothBundleForm.eval₂_apply]
            rw [hval, hval, hval] at hcl
            have hwu : TauCeti.SmoothForm.bilinFormAt (S.forms α) (1 : G) ⁅u, w⁆ v =
                -TauCeti.SmoothForm.bilinFormAt (S.forms α) (1 : G) ⁅w, u⁆ v := by
              rw [← lie_skew u w, map_neg, LinearMap.neg_apply]
            rw [hwu] at hcl
            linear_combination -hcl }
      iInf_ker_eq_bot := S.iInf_ker_eq_bot (1 : G)
      isotropic := fun α {u v} hu hv ↦ by
        rw [TauCeti.SmoothForm.bilinFormAt_apply]
        exact S.isotropic α (1 : G) hu hv }

/-- Extend an algebraic `KSymplecticStructure` on `GroupLieAlgebra I G` to a smooth
`LeftInvariantKSymplecticStructure` on `G`. -/
def LeftInvariantKSymplecticStructure.ofLieAlgebra {k : ℕ}
    (S : KSymplecticStructure k (GroupLieAlgebra I G)) :
    LeftInvariantKSymplecticStructure I G k := by
  have _ : IsManifold I 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : FiniteDimensional ℝ S.subalg.toSubmodule := by
    let _ := S.finiteDimensional
    infer_instance
  refine
    { rankFactor := S.rankFactor
      hk := S.hk
      hrankFactor := S.hrankFactor
      finrank_eq := S.finrank_eq
      forms := fun α ↦ leftInvariantSmoothTwoForm (S.forms α) (S.isCocycle α).isAlt
      isClosed := fun α ↦ isClosed_leftInvariantSmoothTwoForm (S.forms α) (S.isCocycle α)
      iInf_ker_eq_bot := fun x ↦ by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_iInf] at hv
        let u : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x v
        have hv1 : u ∈ ⨅ α, LinearMap.ker (S.forms α) := by
          rw [Submodule.mem_iInf]
          intro α
          rw [LinearMap.mem_ker]
          ext w
          have h := LinearMap.congr_fun (LinearMap.mem_ker.mp (hv α)) (mulInvariantVectorField w x)
          rw [TauCeti.SmoothForm.bilinFormAt_apply, leftInvariantSmoothTwoForm_eval₂,
            TauCeti.mfderiv_inv_mul_mulInvariantVectorField] at h
          exact h
        rw [S.iInf_ker_eq_bot, Submodule.mem_bot] at hv1
        exact TauCeti.mfderiv_inv_mul_injective x (hv1.trans (map_zero _).symm)
      dist := TauCeti.mulInvariantDistribution S.subalg.toSubmodule
      isContMDiffDist := by
        have h := TauCeti.isContMDiffDistribution_mulInvariantDistribution
          (I := I) (G := G) (S := S.subalg.toSubmodule) (m := ∞) (n := ∞) (by simp)
        rwa [show Module.finrank ℝ S.subalg.toSubmodule = S.rankFactor * k from S.finrank_subalg]
          at h
      isInvolutive := TauCeti.isInvolutiveDistribution_mulInvariantDistribution
        fun v hv w hw ↦ S.subalg.lie_mem hv hw
      isotropic := fun α x {u v} hu hv ↦ by
        rw [leftInvariantSmoothTwoForm_eval₂]
        exact S.isotropic α (TauCeti.mem_mulInvariantDistribution_iff.mp hu)
          (TauCeti.mem_mulInvariantDistribution_iff.mp hv)
      forms_leftInvariant := fun α g ↦
        mpullback_mul_left_leftInvariantSmoothTwoForm (S.forms α) (S.isCocycle α).isAlt g
      dist_leftInvariant := fun g x ↦
        TauCeti.map_mfderiv_mul_left_mulInvariantDistribution g x }

/-- Bijective correspondence between left-invariant $k$-symplectic structures on a smooth Lie group
`G` and algebraic $k$-symplectic structures on its Lie algebra `GroupLieAlgebra I G`. -/
def leftInvariantKSymplecticEquiv (k : ℕ) :
    LeftInvariantKSymplecticStructure I G k ≃ KSymplecticStructure k (GroupLieAlgebra I G) where
  toFun := LeftInvariantKSymplecticStructure.toLieAlgebra
  invFun := LeftInvariantKSymplecticStructure.ofLieAlgebra
  left_inv S := by
    have _ : IsManifold I 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hdist := (leftInvariant_dist_eq S).symm
    have hforms : (fun α ↦ leftInvariantSmoothTwoForm
        (TauCeti.SmoothForm.bilinFormAt (S.forms α) (1 : G))
        (TauCeti.SmoothForm.isAlt_bilinFormAt (S.forms α) (1 : G))) = S.forms := by
      funext α
      apply Subtype.ext
      funext x
      ext w
      let u₀ : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x (w 0)
      let u₁ : GroupLieAlgebra I G := mfderiv I I (x⁻¹ * ·) x (w 1)
      have hw : w = ![mulInvariantVectorField u₀ x, mulInvariantVectorField u₁ x] := by
        funext i
        fin_cases i <;> exact (TauCeti.mulInvariantVectorField_mfderiv_inv_mul (w _)).symm
      rw [hw, leftInvariantSmoothTwoForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
        TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
        leftInvariant_form_apply_mulInvariantVectorField S α u₀ u₁ x]
    rcases S with ⟨⟨rf, hk, hrf, hdim, forms, hcl, hker, dist, hcdist, hinv, hiso⟩, hfl, hdl⟩
    dsimp only [LeftInvariantKSymplecticStructure.ofLieAlgebra,
      LeftInvariantKSymplecticStructure.toLieAlgebra] at hdist hforms ⊢
    congr 1
    congr 1
  right_inv S := by
    refine KSymplecticStructure.ext rfl ?_ ?_
    · ext u
      change u ∈ TauCeti.mulInvariantDistribution S.subalg.toSubmodule (1 : G) ↔ u ∈ S.subalg
      rw [TauCeti.mulInvariantDistribution_one]
      rfl
    · funext α
      exact bilinFormAt_one_leftInvariantSmoothTwoForm (S.forms α) (S.isCocycle α).isAlt

/-- Bijective correspondence between left-invariant $k$-symplectic structures on a smooth Lie group
`G` and algebraic $k$-symplectic structures on `LeftInvariantDerivation I G`. -/
def leftInvariantKSymplecticEquivDerivation (k : ℕ) :
    LeftInvariantKSymplecticStructure I G k ≃
      KSymplecticStructure k (LeftInvariantDerivation I G) := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  refine (leftInvariantKSymplecticEquiv (I := I) (G := G) k).trans
    { toFun S := S.map e.symm
      invFun S := S.map e
      left_inv S := KSymplecticStructure.ext (by simp) (by ext x; simp)
        (by funext i; ext u v; simp)
      right_inv S := KSymplecticStructure.ext (by simp) (by ext x; simp)
        (by funext i; ext u v; simp) }

end ManifoldAndLieGroup

/-! ### Compact semisimple Lie groups admit no left-invariant $k$-symplectic structures -/

section CompactSemisimple

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- On any compact Hausdorff smooth real Lie group whose Lie algebra `LeftInvariantDerivation I G`
is semisimple, the Killing form is strictly negative on every nonzero vector. -/
theorem killingForm_self_neg_of_compact_isSemisimple
    [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)]
    {X : LeftInvariantDerivation I G} (hX : X ≠ 0) :
    killingForm ℝ (LeftInvariantDerivation I G) X X < 0 := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hsymm, hpos, hAd⟩ := TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hinv : B.lieInvariant (LeftInvariantDerivation I G) :=
    TauCeti.Lie.lieInvariant_of_isInvariantForm hAd
  have hpos' : B.toQuadraticMap.PosDef := by
    intro Y hY
    simpa using hpos Y hY
  have hnot_center : X ∉ LieAlgebra.center ℝ (LeftInvariantDerivation I G) := by
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot]
    exact hX
  exact LinearMap.BilinForm.killingForm_self_neg_of_posDef_of_notMem_center
    B hsymm hpos' hinv X hnot_center

/-- A compact semisimple smooth real Lie group admits no left-invariant $k$-symplectic structure
for any `k`. -/
theorem isEmpty_leftInvariantKSymplecticStructure_of_compact_isSemisimple
    [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)] (k : ℕ) :
    IsEmpty (LeftInvariantKSymplecticStructure I G k) := by
  refine ⟨fun S ↦ ?_⟩
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let S' := leftInvariantKSymplecticEquivDerivation (I := I) (G := G) k S
  have hdeg := S'.subalg_degenerate_killingForm_of_isSemisimple
  obtain ⟨X, hX_mem, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdeg
  have hXX : killingForm ℝ (LeftInvariantDerivation I G) X X = 0 :=
    ((killingForm ℝ (LeftInvariantDerivation I G)).mem_orthogonal_iff.mp hX_mem.2) X hX_mem.1
  have hneg := killingForm_self_neg_of_compact_isSemisimple I G hX_ne
  exact hneg.ne hXX

end CompactSemisimple

end Papers.arxiv_2302_09660

end
