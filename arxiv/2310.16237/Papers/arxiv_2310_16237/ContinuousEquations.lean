module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TangentialCalculus.Divergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Continuous Rotating Thermal Shallow Water Equations and Surface Calculus Identities

This module formalizes the ambient curl, curved-surface curl and divergence identities, Leibniz
differentiation under surface integration, and the continuous vector-invariant rotating thermal
shallow water (TRSW) equations and diagnostics from `arXiv:2310.16237v3` on closed oriented `C²`
surfaces `Ω ⊆ ℝ³` (`[TangentialCalculus.IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_16237.ambientCurl`,
  `Papers.arxiv_2310_16237.vecSurfaceDiv_cross_normal_eq_dot_ambientCurl`,
  `Papers.arxiv_2310_16237.integral_vecSurfaceDiv_eq_zero_of_tangential`,
  `Papers.arxiv_2310_16237.integral_dot_ambientCurl_eq_zero`,
  `Papers.arxiv_2310_16237.hasDerivAt_surfaceIntegral`: ambient curl, curved-surface curl
  identity, closed-surface tangential divergence and Stokes curl theorems, and Leibniz rule.
* `Papers.arxiv_2310_16237.massFlux`, `Papers.arxiv_2310_16237.buoyancyFlux`,
  `Papers.arxiv_2310_16237.absVorticity`, `Papers.arxiv_2310_16237.potential`,
  `Papers.arxiv_2310_16237.rawPotential`, `Papers.arxiv_2310_16237.elementalEnergy`,
  `Papers.arxiv_2310_16237.elementalEntropy`, `Papers.arxiv_2310_16237.totalMass`,
  `Papers.arxiv_2310_16237.totalMassWeightedBuoyancy`,
  `Papers.arxiv_2310_16237.totalVorticity`, `Papers.arxiv_2310_16237.totalEnergy`,
  `Papers.arxiv_2310_16237.totalEntropy`.
* `Papers.arxiv_2310_16237.IsContinuousTRSWSolution`,
  `Papers.arxiv_2310_16237.tangential_preserved_of_momentum`,
  `Papers.arxiv_2310_16237.momentum_reduces_to_rsw_of_const_buoyancy`.

## Source correspondence

* Section 2.1 (Eqs. (1)–(4)): continuous vector-invariant TRSW equations, diagnostic fluxes,
  vorticity, potential, elemental/global invariants, tangentiality preservation, and reduction to
  standard rotating shallow water (RSW) equations when buoyancy is constant. Note on Eq. (4): the
  displayed potential writes `G = (1/2) u · u + (1/2) g h b` with an extraneous factor of `g`,
  whereas `b = g ρ / ρ̄` already absorbs `g` and all subsequent derivations use
  `G = (1/2) u · u + (1/2) h b`; both `potential` and `rawPotential` are defined here (see
  `README.md`, `## Formalization Notes`).
-/

public section

open Function Matrix MeasureTheory Measure Set TangentialCalculus WithLp
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2310_16237

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Ambient Curl, Curved-Surface Curl Identity, Closed-Surface Theorems, and Leibniz Rule -/

/-- Ambient Fréchet curl `∇ × v` of a vector field `v : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `x`. -/
@[expose] def ambientCurl (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ambientJacobian v x 2 1 - ambientJacobian v x 1 2,
    ambientJacobian v x 0 2 - ambientJacobian v x 2 0,
    ambientJacobian v x 1 0 - ambientJacobian v x 0 1]

/-- Definitional expansion of `ambientCurl` in terms of `ambientJacobian` entries. -/
theorem ambientCurl_def (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientCurl v x = ![ambientJacobian v x 2 1 - ambientJacobian v x 1 2,
      ambientJacobian v x 0 2 - ambientJacobian v x 2 0,
      ambientJacobian v x 1 0 - ambientJacobian v x 0 1]  := by rfl

/-- First coordinate of `ambientCurl`. -/
@[simp, grind =] theorem ambientCurl_apply_zero (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientCurl v x 0 = ambientJacobian v x 2 1 - ambientJacobian v x 1 2  := by rfl

/-- Second coordinate of `ambientCurl`. -/
@[simp, grind =] theorem ambientCurl_apply_one (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientCurl v x 1 = ambientJacobian v x 0 2 - ambientJacobian v x 2 0  := by rfl

/-- Third coordinate of `ambientCurl`. -/
@[simp, grind =] theorem ambientCurl_apply_two (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientCurl v x 2 = ambientJacobian v x 1 0 - ambientJacobian v x 0 1  := by rfl

/-- The ambient curl of a constant vector field vanishes. -/
@[simp] theorem ambientCurl_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ambientCurl (fun _ ↦ c) x = 0 := by
  ext i; fin_cases i
  · change ambientCurl (fun _ ↦ c) x 0 = 0; simp
  · change ambientCurl (fun _ ↦ c) x 1 = 0; simp
  · change ambientCurl (fun _ ↦ c) x 2 = 0; simp

/-- Linearity of `ambientCurl` under vector addition at a point of differentiability. -/
theorem ambientCurl_add {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientCurl (fun y ↦ u y + v y) x = ambientCurl u x + ambientCurl v x := by
  ext i; fin_cases i
  · change ambientCurl (fun y ↦ u y + v y) x 0 = ambientCurl u x 0 + ambientCurl v x 0
    simp only [ambientCurl_apply_zero, ambientJacobian_add hu hv, Matrix.add_apply]; ring
  · change ambientCurl (fun y ↦ u y + v y) x 1 = ambientCurl u x 1 + ambientCurl v x 1
    simp only [ambientCurl_apply_one, ambientJacobian_add hu hv, Matrix.add_apply]; ring
  · change ambientCurl (fun y ↦ u y + v y) x 2 = ambientCurl u x 2 + ambientCurl v x 2
    simp only [ambientCurl_apply_two, ambientJacobian_add hu hv, Matrix.add_apply]; ring

/-- Linearity of `ambientCurl` under vector subtraction at a point of differentiability. -/
theorem ambientCurl_sub {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientCurl (fun y ↦ u y - v y) x = ambientCurl u x - ambientCurl v x := by
  ext i; fin_cases i
  · change ambientCurl (fun y ↦ u y - v y) x 0 = ambientCurl u x 0 - ambientCurl v x 0
    simp only [ambientCurl_apply_zero, ambientJacobian_sub hu hv, Matrix.sub_apply]; ring
  · change ambientCurl (fun y ↦ u y - v y) x 1 = ambientCurl u x 1 - ambientCurl v x 1
    simp only [ambientCurl_apply_one, ambientJacobian_sub hu hv, Matrix.sub_apply]; ring
  · change ambientCurl (fun y ↦ u y - v y) x 2 = ambientCurl u x 2 - ambientCurl v x 2
    simp only [ambientCurl_apply_two, ambientJacobian_sub hu hv, Matrix.sub_apply]; ring

/-- Constant scalar multiplication rule for `ambientCurl`. -/
theorem ambientCurl_smul (c : ℝ) {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hv : DifferentiableAt ℝ v x) :
    ambientCurl (fun y ↦ c • v y) x = c • ambientCurl v x := by
  ext i; fin_cases i
  · change ambientCurl (fun y ↦ c • v y) x 0 = c * ambientCurl v x 0
    simp only [ambientCurl_apply_zero, ambientJacobian_smul c hv, Matrix.smul_apply, smul_eq_mul]
    ring
  · change ambientCurl (fun y ↦ c • v y) x 1 = c * ambientCurl v x 1
    simp only [ambientCurl_apply_one, ambientJacobian_smul c hv, Matrix.smul_apply, smul_eq_mul]
    ring
  · change ambientCurl (fun y ↦ c • v y) x 2 = c * ambientCurl v x 2
    simp only [ambientCurl_apply_two, ambientJacobian_smul c hv, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Product rule for the ambient curl: `∇ × (φ • v) = ∇φ × v + φ • (∇ × v)`. -/
theorem ambientCurl_scalar_mul {φ : (Fin 3 → ℝ) → ℝ} {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    ambientCurl (fun y ↦ φ y • v y) x =
      crossProduct (ambientGrad φ x) (v x) + φ x • ambientCurl v x := by
  ext i; fin_cases i
  · change ambientCurl (fun y ↦ φ y • v y) x 0 =
        crossProduct (ambientGrad φ x) (v x) 0 + φ x * ambientCurl v x 0
    simp only [ambientCurl_apply_zero, ambientJacobian_scalar_mul hφ hv, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, cross_apply, Matrix.cons_val_zero, smul_eq_mul]
    ring
  · change ambientCurl (fun y ↦ φ y • v y) x 1 =
        crossProduct (ambientGrad φ x) (v x) 1 + φ x * ambientCurl v x 1
    simp only [ambientCurl_apply_one, ambientJacobian_scalar_mul hφ hv, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, cross_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul]; ring
  · change ambientCurl (fun y ↦ φ y • v y) x 2 =
        crossProduct (ambientGrad φ x) (v x) 2 + φ x * ambientCurl v x 2
    simp only [ambientCurl_apply_two, ambientJacobian_scalar_mul hφ hv, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, cross_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]; ring

/-- The ambient curl of the ambient gradient of a `C²` scalar field vanishes (`∇ × ∇φ = 0`). -/
theorem ambientCurl_ambientGrad_eq_zero {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : ambientCurl (ambientGrad φ) x = 0 := by
  have hsymm := transpose_ambientHessian hφ
  have h01 : ambientJacobian (ambientGrad φ) x 1 0 = ambientJacobian (ambientGrad φ) x 0 1 := by
    simpa [ambientHessian_def, Matrix.transpose_apply] using congrFun (congrFun hsymm 0) 1
  have h02 : ambientJacobian (ambientGrad φ) x 2 0 = ambientJacobian (ambientGrad φ) x 0 2 := by
    simpa [ambientHessian_def, Matrix.transpose_apply] using congrFun (congrFun hsymm 0) 2
  have h12 : ambientJacobian (ambientGrad φ) x 2 1 = ambientJacobian (ambientGrad φ) x 1 2 := by
    simpa [ambientHessian_def, Matrix.transpose_apply] using congrFun (congrFun hsymm 1) 2
  ext i; fin_cases i
  · change ambientCurl (ambientGrad φ) x 0 = 0; rw [ambientCurl_apply_zero, h12, sub_self]
  · change ambientCurl (ambientGrad φ) x 1 = 0; rw [ambientCurl_apply_one, h02, sub_self]
  · change ambientCurl (ambientGrad φ) x 2 = 0; rw [ambientCurl_apply_two, h01, sub_self]

private lemma continuousOn_sum_fin3 {X M : Type*}
    [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {g : Fin 3 → X → M} {U : Set X} (hg : ∀ i : Fin 3, ContinuousOn (g i) U) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, g i x) U := by
  simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma continuousOn_vecSurfaceDiv {Ω U : Set (Fin 3 → ℝ)}
    {kField q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hk : ContinuousOn kField Ω) (hq : ContDiffOn ℝ 1 q U) :
    ContinuousOn (fun x ↦ vecSurfaceDiv (kField x) q x) Ω := by
  have hJ := (continuousOn_ambientJacobian_of_contDiffOn hU hq).mono hΩU
  have hfn : (fun x ↦ vecSurfaceDiv (kField x) q x) = fun x ↦ ∑ i : Fin 3, ∑ k : Fin 3,
      ambientJacobian q x i k * ((1 : Matrix (Fin 3) (Fin 3) ℝ) k i - kField x k * kField x i) :=
    funext fun x ↦ by
      simp [vecSurfaceDiv_def, dirVecSurfaceGrad_def, Matrix.trace, Matrix.mul_apply]
  rw [hfn]; refine continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun k ↦ ?_
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i k)
  exact (L.continuous.comp_continuousOn hJ).mul
    (continuousOn_const.sub ((continuousOn_pi.mp hk k).mul (continuousOn_pi.mp hk i)))

private lemma continuousOn_ambientCurl_of_contDiffOn {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (ambientCurl v) U := by
  have hJ := continuousOn_ambientJacobian_of_contDiffOn hU hv
  have hentry : ∀ i j : Fin 3, ContinuousOn (fun x ↦ ambientJacobian v x i j) U := fun i j ↦ by
    let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)
    exact L.continuous.comp_continuousOn hJ
  rw [continuousOn_pi]; intro i; fin_cases i
  · exact (hentry 2 1).sub (hentry 1 2)
  · exact (hentry 0 2).sub (hentry 2 0)
  · exact (hentry 1 0).sub (hentry 0 1)

private lemma differentiableAt_crossProduct {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ crossProduct (u y) (v y)) x := by
  rw [differentiableAt_pi]; intro i
  have hui := differentiableAt_pi.mp hu; have hvi := differentiableAt_pi.mp hv
  fin_cases i <;> simp only [cross_apply] <;>
    exact ((hui _).fun_mul (hvi _)).fun_sub ((hui _).fun_mul (hvi _))

/-- **Pointwise curved-surface curl identity**: for differentiable `v` and `kField` at `x` with
symmetric Weingarten map `(weingartenMap kField x)ᵀ = weingartenMap kField x`, the surface
divergence of `v × kField` equals `kField x ⬝ᵥ ambientCurl v x`. -/
theorem vecSurfaceDiv_cross_normal_eq_dot_ambientCurl
    {v kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hv : DifferentiableAt ℝ v x) (hk : DifferentiableAt ℝ kField x)
    (hsymm : (weingartenMap kField x)ᵀ = weingartenMap kField x) :
    vecSurfaceDiv (kField x) (fun y ↦ crossProduct (v y) (kField y)) x =
      dotProduct (kField x) (ambientCurl v x) := by
  have hvi := differentiableAt_pi.mp hv; have hki := differentiableAt_pi.mp hk
  have h01 : weingartenMap kField x 1 0 = weingartenMap kField x 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 0) 1
  have h02 : weingartenMap kField x 2 0 = weingartenMap kField x 0 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 0) 2
  have h12 : weingartenMap kField x 2 1 = weingartenMap kField x 1 2 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm 1) 2
  have hW : ∀ i j : Fin 3,
      scalarTangentialGrad (kField x) (fun y ↦ kField y i) x j = weingartenMap kField x i j :=
    fun i j ↦ (dirVecSurfaceGrad_apply (kField x) kField x i j).symm
  have hV : ∀ i j : Fin 3,
      scalarTangentialGrad (kField x) (fun y ↦ v y i) x j =
        ambientJacobian v x i j -
          (ambientJacobian v x i 0 * kField x 0 + ambientJacobian v x i 1 * kField x 1 +
            ambientJacobian v x i 2 * kField x 2) * kField x j := fun i j ↦ by
    rw [scalarTangentialGrad_def, tangentProj_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
      ambientGrad_apply, ambientJacobian_apply]; ring
  rw [vecSurfaceDiv_eq_sum_scalarTangentialGrad, Fin.sum_univ_three]
  have hc0 : (fun y ↦ crossProduct (v y) (kField y) 0) =
      fun y ↦ v y 1 * kField y 2 - v y 2 * kField y 1 := funext fun _ ↦ rfl
  have hc1 : (fun y ↦ crossProduct (v y) (kField y) 1) =
      fun y ↦ v y 2 * kField y 0 - v y 0 * kField y 2 := funext fun _ ↦ rfl
  have hc2 : (fun y ↦ crossProduct (v y) (kField y) 2) =
      fun y ↦ v y 0 * kField y 1 - v y 1 * kField y 0 := funext fun _ ↦ rfl
  rw [hc0, hc1, hc2,
    scalarTangentialGrad_sub (kField x) ((hvi 1).fun_mul (hki 2)) ((hvi 2).fun_mul (hki 1)),
    scalarTangentialGrad_sub (kField x) ((hvi 2).fun_mul (hki 0)) ((hvi 0).fun_mul (hki 2)),
    scalarTangentialGrad_sub (kField x) ((hvi 0).fun_mul (hki 1)) ((hvi 1).fun_mul (hki 0)),
    scalarTangentialGrad_mul (kField x) (hvi 1) (hki 2),
    scalarTangentialGrad_mul (kField x) (hvi 2) (hki 1),
    scalarTangentialGrad_mul (kField x) (hvi 2) (hki 0),
    scalarTangentialGrad_mul (kField x) (hvi 0) (hki 2),
    scalarTangentialGrad_mul (kField x) (hvi 0) (hki 1),
    scalarTangentialGrad_mul (kField x) (hvi 1) (hki 0)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hW, hV,
    h01, h02, h12, dotProduct, Fin.sum_univ_three,
    ambientCurl_apply_zero, ambientCurl_apply_one, ambientCurl_apply_two]; ring

/-- **Closed-surface tangential divergence theorem**: on a compact oriented `C²` surface `Ω`
without boundary (`dΓ = ∅`), `∫_Ω vecSurfaceDiv (kField x) q x dΩ = 0` for every `C¹` tangential
vector field `q`. -/
theorem integral_vecSurfaceDiv_eq_zero_of_tangential
    {Ω : Set (Fin 3 → ℝ)} {kField q : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hq : ContDiffOn ℝ 1 q U) (htan : ∀ x ∈ Ω, dotProduct (q x) (kField x) = 0) :
    ∫ x in Ω, vecSurfaceDiv (kField x) q x ∂euclideanSurfaceMeasure = 0 := by
  have hcurv_zero : ∀ x ∈ Ω, meanCurvature kField x * dotProduct (q x) (kField x) = 0 :=
    fun x hx ↦ by rw [htan x hx, mul_zero]
  have hint_curv := (integrableOn_zero (s := Ω) (μ := euclideanSurfaceMeasure)).congr_fun
    (fun x hx ↦ (hcurv_zero x hx).symm) hS.measurableSet_surface
  rw [surfaceDivTheorem_vec (nBdry := fun _ ↦ 0) (hq.continuousOn.mono hΩU)
      (fun x hx ↦ (hq.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt one_ne_zero)
      (hS.integrableOn_surface_of_continuousOn
        (continuousOn_vecSurfaceDiv hU hΩU hS.continuousOn_nField hq))
      hint_curv integrableOn_empty,
    setIntegral_eq_zero_of_forall_eq_zero hcurv_zero, setIntegral_empty, add_zero]

/-- **Closed-surface Stokes curl theorem**: on a compact oriented `C²` surface `Ω` without boundary
(`dΓ = ∅`), `∫_Ω kField x ⬝ᵥ ambientCurl u x dΩ = 0` for every `C¹` ambient vector field `u`. -/
theorem integral_dot_ambientCurl_eq_zero
    {Ω : Set (Fin 3 → ℝ)} {kField u : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hΩU : Ω ⊆ U) (hu : ContDiffOn ℝ 1 u U) :
    ∫ x in Ω, dotProduct (kField x) (ambientCurl u x) ∂euclideanSurfaceMeasure = 0 := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  let toLp2 : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ofLp3 : ℝ³ →L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ crossProduct (u y) (kField y)
  let S_open : A.ι → Set ℝ³ := fun i ↦ A.chart i '' openParamBox (A.lower i) (A.upper i)
  let S_closed : A.ι → Set ℝ³ := fun i ↦ A.chart i '' closedParamBox (A.lower i) (A.upper i)
  have hS_ae : ∀ i, S_open i =ᵐ[μHE[2]] S_closed i := fun i ↦
    image_openParamBox_ae_eq_closedParamBox (A.isOpen_openDom i) (A.closedBox_subset i)
      ((A.contDiffOn_chart i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) (A.lower_le_upper i)
  have hS_open_meas : ∀ i, MeasurableSet (S_open i) := fun i ↦ by
    have hcont : ContinuousOn (A.chart i) (openParamBox (A.lower i) (A.upper i)) :=
      ((A.contDiffOn_chart i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn.mono
        ((openParamBox_subset_closedParamBox _ _).trans (A.closedBox_subset i))
    have hemb := hcont.measurableEmbedding (measurableSet_openParamBox _ _) (A.injOn_openBox i)
    have himg : (openParamBox (A.lower i) (A.upper i)).domRestrict (A.chart i) '' univ =
        S_open i := by ext y; simp [S_open]
    rw [← himg]; exact hemb.measurableSet_image.mpr MeasurableSet.univ
  have hpre_Ω : (WithLp.ofLp ⁻¹' Ω : Set ℝ³) = ⋃ i : A.ι, S_closed i := by
    have h1 := congrArg (fun E : Set (Fin 3 → ℝ) ↦ (WithLp.ofLp ⁻¹' E : Set ℝ³)) A.cover_surface
    rw [h1, preimage_iUnion]
    exact iUnion_congr fun _ ↦ preimage_image_eq _ (WithLp.ofLp_injective 2)
  have hunion_ae : (⋃ i : A.ι, S_open i : Set ℝ³) =ᵐ[μHE[2]] (WithLp.ofLp ⁻¹' Ω : Set ℝ³) := by
    rw [hpre_Ω]; exact Filter.EventuallyEqSet.countable_iUnion fun i ↦ hS_ae i
  have hint_curl : IntegrableOn (fun x ↦ dotProduct (kField x) (ambientCurl u x)) Ω
      euclideanSurfaceMeasure := hS.integrableOn_surface_of_continuousOn <|
    continuousOn_sum_fin3 fun k ↦ (continuousOn_pi.mp hS.continuousOn_nField k).mul
      (continuousOn_pi.mp ((continuousOn_ambientCurl_of_contDiffOn hU hu).mono hΩU) k)
  have hq_cont_Ω : ContinuousOn q Ω := by
    have hu_c := hu.continuousOn.mono hΩU; have hk_c := hS.continuousOn_nField
    rw [continuousOn_pi]; intro k; fin_cases k <;> simp only [q, cross_apply] <;>
      exact ((continuousOn_pi.mp hu_c _).mul (continuousOn_pi.mp hk_c _)).sub
        ((continuousOn_pi.mp hu_c _).mul (continuousOn_pi.mp hk_c _))
  have hsub_Ω : ∀ i : A.ι, WithLp.ofLp '' S_closed i ⊆ Ω := fun i x hx ↦
    (Set.ext_iff.mp A.cover_surface x).mpr (mem_iUnion.mpr ⟨i, hx⟩)
  have hpt_open : ∀ (i : A.ι), ∀ y ∈ S_open i,
      vecSurfaceDiv (kField y.ofLp) q y.ofLp = dotProduct (kField y.ofLp) (ambientCurl u y.ofLp) :=
    fun i y ⟨ξ, hξ, hy_eq⟩ ↦ by
    subst hy_eq
    have hξ_cl := openParamBox_subset_closedParamBox (A.lower i) (A.upper i) hξ
    have hx_Ω : (A.chart i ξ).ofLp ∈ Ω := hsub_Ω i ⟨_, ⟨ξ, hξ_cl, rfl⟩, rfl⟩
    have hu_diff := (hu.contDiffAt (hU.mem_nhds (hΩU hx_Ω))).differentiableAt one_ne_zero
    have hk_diff := A.differentiableAt_nField i ξ hξ
    let φ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (A.chart i (toLp2 r)).ofLp
    let V : Set (Fin 2 → ℝ) := toLp2 ⁻¹' A.openDom i
    have hV_open : IsOpen V := (A.isOpen_openDom i).preimage toLp2.continuous
    have hξ_V : ξ.ofLp ∈ V := by
      change toLp 2 ξ.ofLp ∈ A.openDom i; simpa using A.closedBox_subset i hξ_cl
    have hφ_at : ContDiffAt ℝ 2 φ ξ.ofLp :=
      (ofLp3.contDiff.comp_contDiffOn
        ((A.contDiffOn_chart i).comp toLp2.contDiff.contDiffOn Subset.rfl)).contDiffAt
        (hV_open.mem_nhds hξ_V)
    have hcross_eq : ∀ s ∈ V,
        crossProduct (fun k ↦ paramJacobian φ s k 0) (fun k ↦ paramJacobian φ s k 1) =
          (ParametricSurface.normalCross (A.chart i) (toLp 2 s)).ofLp := fun s hs ↦ by
      have hd_s := (((A.contDiffOn_chart i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        ((A.isOpen_openDom i).mem_nhds hs)).differentiableAt one_ne_zero
      have hcol : ∀ α : Fin 2, (fun k ↦ paramJacobian φ s k α) =
          (ParametricSurface.paramTangent (A.chart i) (toLp 2 s) α).ofLp :=
        fun α ↦ funext fun k ↦ paramJacobian_comp_toLp_ofLp hd_s k α
      rw [hcol 0, hcol 1]; rfl
    have hcross_ne : crossProduct (fun k ↦ paramJacobian φ ξ.ofLp k 0)
        (fun k ↦ paramJacobian φ ξ.ofLp k 1) ≠ 0 := by
      rw [hcross_eq ξ.ofLp hξ_V]; intro h0
      apply A.normalCross_ne_zero i ξ (A.closedBox_subset i hξ_cl)
      ext k; simpa using congrFun h0 k
    have hφ_ξ : φ ξ.ofLp = (A.chart i ξ).ofLp := by simp [φ, toLp2]
    have hn_loc : (fun s ↦ kField (φ s)) =ᶠ[𝓝 ξ.ofLp]
        fun s ↦ explicitUnitNormal (paramJacobian φ s) := by
      filter_upwards [hV_open.mem_nhds hξ_V] with s hs
      change kField (A.chart i (toLp 2 s)).ofLp = explicitUnitNormal (paramJacobian φ s)
      rw [A.nField_eq_unitNormal i (toLp 2 s) hs, explicitUnitNormal_def, hcross_eq s hs]
      have hnorm : Real.sqrt (dotProduct
          (ParametricSurface.normalCross (A.chart i) (toLp 2 s)).ofLp
          (ParametricSurface.normalCross (A.chart i) (toLp 2 s)).ofLp) =
          ‖ParametricSurface.normalCross (A.chart i) (toLp 2 s)‖ := by
        rw [EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, Fin.sum_univ_three, sq]
      rw [hnorm]; rfl
    have hsymm : (weingartenMap kField (A.chart i ξ).ofLp)ᵀ =
        weingartenMap kField (A.chart i ξ).ofLp := by
      simpa [hφ_ξ] using transpose_weingartenMap_of_parametrized hφ_at hcross_ne
        (hφ_ξ.symm ▸ hk_diff) hn_loc
    exact vecSurfaceDiv_cross_normal_eq_dot_ambientCurl hu_diff hk_diff hsymm
  let sideFlux : A.ι × Fin 4 → ℝ := fun p ↦
    ∫ t in Ioo (boxSideLower (A.lower p.1) p.2) (boxSideUpper (A.upper p.1) p.2),
      dotProduct (q (A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)).ofLp)
        (boxSideConormal (A.chart p.1) p.2 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)) *
      ‖deriv (fun τ ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 τ)) t‖
  have hpatch : ∀ i : A.ι,
      (∫ y in S_closed i, dotProduct (kField y.ofLp) (ambientCurl u y.ofLp) ∂(μHE[2] : Measure ℝ³))
        = ∑ s : Fin 4, sideFlux (i, s) := fun i ↦ by
    have hint_curl_cl : IntegrableOn
        (fun y : ℝ³ ↦ dotProduct (kField y.ofLp) (ambientCurl u y.ofLp)) (S_closed i) μHE[2] :=
      (integrableOn_euclideanSurfaceMeasure_iff.mp hint_curl).mono_set
        (by rw [hpre_Ω]; exact subset_iUnion S_closed i)
    have hint_div_cl := ((hint_curl_cl.congr_set_ae (hS_ae i)).congr_fun
      (fun y hy ↦ (hpt_open i y hy).symm) (hS_open_meas i)).congr_set_ae (hS_ae i).symm
    have hcurv_zero : ∀ y : ℝ³,
        meanCurvature kField y.ofLp * dotProduct (q y.ofLp) (kField y.ofLp) = 0 := fun y ↦ by
      have h0 : dotProduct (q y.ofLp) (kField y.ofLp) = 0 := by
        rw [dotProduct_comm]; exact dot_cross_self (u y.ofLp) (kField y.ofLp)
      rw [h0, mul_zero]
    have hS_cl_meas := ((isCompact_closedParamBox _ _).image_of_continuousOn
      (((A.contDiffOn_chart i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn.mono
        (A.closedBox_subset i))).isClosed.measurableSet
    have hp := patch_div_integral_eq_curv_add_side_integrals (A.lower_le_upper i)
      (A.isOpen_openDom i) (A.closedBox_subset i) (A.contDiffOn_chart i)
      (A.normalCross_ne_zero i) (A.injOn_openBox i) (A.differentiableAt_nField i)
      (A.nField_eq_unitNormal i) (hq_cont_Ω.mono (hsub_Ω i))
      (fun ξ hξ ↦ differentiableAt_crossProduct
        ((hu.contDiffAt (hU.mem_nhds (hΩU (hsub_Ω i
          ⟨_, ⟨ξ, openParamBox_subset_closedParamBox _ _ hξ, rfl⟩, rfl⟩)))).differentiableAt
          one_ne_zero) (A.differentiableAt_nField i ξ hξ))
      hint_div_cl ((integrableOn_zero (s := S_closed i) (μ := μHE[2])).congr_fun
        (fun y _ ↦ (hcurv_zero y).symm) hS_cl_meas)
    have hlhs_eq : (∫ y in S_closed i,
        dotProduct (kField y.ofLp) (ambientCurl u y.ofLp) ∂(μHE[2] : Measure ℝ³)) =
        ∫ y in S_closed i, vecSurfaceDiv (kField y.ofLp) q y.ofLp ∂(μHE[2] : Measure ℝ³) := by
      rw [← setIntegral_congr_set (hS_ae i), ← setIntegral_congr_set (hS_ae i)]
      exact setIntegral_congr_fun (hS_open_meas i) fun y hy ↦ (hpt_open i y hy).symm
    rw [hlhs_eq, hp, setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ hcurv_zero y, zero_add]
  have hno_bdry : ∀ p : A.ι × Fin 4, A.isBdry p = false := fun p ↦ by
    cases hb : A.isBdry p; · rfl
    exfalso
    have hlt : boxSideLower (A.lower p.1) p.2 < boxSideUpper (A.upper p.1) p.2 := by
      rcases p with ⟨i, s⟩; fin_cases s <;> simp [A.lower_lt_upper i]
    let mid := (boxSideLower (A.lower p.1) p.2 + boxSideUpper (A.upper p.1) p.2) / 2
    exact A.bdry_subset (mem_iUnion₂.mpr
      ⟨p, hb, _, ⟨mid, ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩, rfl⟩, rfl⟩)
  have hsum_surf : (∫ x in Ω, dotProduct (kField x) (ambientCurl u x) ∂euclideanSurfaceMeasure) =
      ∑ i : A.ι, ∫ y in S_closed i,
        dotProduct (kField y.ofLp) (ambientCurl u y.ofLp) ∂(μHE[2] : Measure ℝ³) := by
    have hcurl_open := (integrableOn_euclideanSurfaceMeasure_iff.mp hint_curl).congr_set_ae
      hunion_ae
    rw [setIntegral_euclideanSurfaceMeasure, ← setIntegral_congr_set hunion_ae,
      show (⋃ i : A.ι, S_open i) = ⋃ i ∈ (Finset.univ : Finset A.ι), S_open i by simp,
      integral_biUnion_finset Finset.univ (fun i _ ↦ hS_open_meas i)
        (fun i _ j _ hij ↦ A.pairwise_disjoint_openImage hij)
        (fun i _ ↦ hcurl_open.mono_set (subset_iUnion S_open i))]
    exact Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_set (hS_ae i)
  have hseam_zero : ∑ p : A.ι × Fin 4, sideFlux p = 0 := by
    have hinv_sum : ∑ p : A.ι × Fin 4, sideFlux p = ∑ p : A.ι × Fin 4, sideFlux (A.seamInv p) :=
      Finset.sum_nbij' A.seamInv A.seamInv (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ A.seamInv_involutive p (hno_bdry p))
        (fun p _ ↦ A.seamInv_involutive p (hno_bdry p))
        (fun p _ ↦ by rw [A.seamInv_involutive p (hno_bdry p)])
    have hneg_each : ∀ p : A.ι × Fin 4, sideFlux (A.seamInv p) = -sideFlux p := fun p ↦ by
      have hp := hno_bdry p; dsimp only [sideFlux]
      rw [A.seam_lower_eq p hp, A.seam_upper_eq p hp, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1 : dotProduct
          (q (A.chart (A.seamInv p).1 (boxSideParam (A.lower (A.seamInv p).1)
            (A.upper (A.seamInv p).1) (A.seamInv p).2 t)).ofLp)
          (‖deriv (fun τ ↦ A.chart (A.seamInv p).1 (boxSideParam (A.lower (A.seamInv p).1)
              (A.upper (A.seamInv p).1) (A.seamInv p).2 τ)) t‖ •
            boxSideConormal (A.chart (A.seamInv p).1) (A.seamInv p).2
              (boxSideParam (A.lower (A.seamInv p).1) (A.upper (A.seamInv p).1)
                (A.seamInv p).2 t)) =
        -(dotProduct (q (A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t)).ofLp)
          (‖deriv (fun τ ↦ A.chart p.1 (boxSideParam (A.lower p.1) (A.upper p.1) p.2 τ)) t‖ •
            boxSideConormal (A.chart p.1) p.2
              (boxSideParam (A.lower p.1) (A.upper p.1) p.2 t))) := by
        rw [A.seam_point_eq p hp t ht, A.seam_conormal_cancel p hp t ht, dotProduct_neg]
      simp only [dotProduct_smul, smul_eq_mul] at h1; linarith
    have h2 : ∑ p : A.ι × Fin 4, sideFlux (A.seamInv p) = -(∑ p : A.ι × Fin 4, sideFlux p) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ hneg_each p
    linarith
  rw [hsum_surf]; simp_rw [hpatch]; rw [← Fintype.sum_prod_type', hseam_zero]

/-- **Leibniz differentiation under `euclideanSurfaceMeasure` on compact `Ω`**. -/
theorem hasDerivAt_surfaceIntegral
    {Ω : Set (Fin 3 → ℝ)} {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]
    {Φ : ℝ → (Fin 3 → ℝ) → ℝ} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t₀ : ℝ}
    (hV : IsOpen V) (ht₀ : t₀ ∈ V) (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (V ×ˢ U)) :
    HasDerivAt (fun t ↦ ∫ x in Ω, Φ t x ∂euclideanSurfaceMeasure)
      (∫ x in Ω, deriv (fun t ↦ Φ t x) t₀ ∂euclideanSurfaceMeasure) t₀ := by
  have hfin : IsFiniteMeasure (euclideanSurfaceMeasure.restrict Ω) :=
    hS.isFiniteMeasure_restrict_surface
  obtain ⟨ε, hε, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds ht₀)
  let K_t : Set ℝ := Metric.closedBall t₀ ε
  have hVU_open : IsOpen (V ×ˢ U) := hV.prod hU
  let Φ_t : ℝ → (Fin 3 → ℝ) → ℝ := fun t x ↦ fderiv ℝ (Function.uncurry Φ) (t, x) (1, 0)
  have hΦ_t_cont_VU : ContinuousOn (Function.uncurry Φ_t) (V ×ˢ U) :=
    (hΦ.continuousOn_fderiv_of_isOpen hVU_open le_rfl).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ ε).prod hS.isCompact_surface
    |>.exists_bound_of_continuousOn (hΦ_t_cont_VU.mono (Set.prod_mono hball_sub hΩU)))
  have hpt_deriv : ∀ t ∈ V, ∀ x ∈ Ω, HasDerivAt (fun s ↦ Φ s x) (Φ_t t x) t := fun t ht x hx ↦ by
    have hdiff := (hΦ.contDiffAt (hVU_open.mem_nhds (Set.mk_mem_prod ht (hΩU hx)))).differentiableAt
      one_ne_zero
    have hin : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Fin 3 → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hin
  have hΦ_cont_slice : ∀ t ∈ V, ContinuousOn (Φ t) Ω := fun t ht ↦
    hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      Set.mk_mem_prod ht (hΩU hx)
  have hΦ_t0_cont : ContinuousOn (Φ_t t₀) Ω :=
    hΦ_t_cont_VU.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦
      Set.mk_mem_prod ht₀ (hΩU hx)
  have hmeas_ev : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (Φ t) (euclideanSurfaceMeasure.restrict Ω) := by
    filter_upwards [hV.mem_nhds ht₀] with t ht
    exact (hS.integrableOn_surface_of_continuousOn (hΦ_cont_slice t ht)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(euclideanSurfaceMeasure.restrict Ω), ∀ t ∈ K_t, ‖Φ_t t x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS.measurableSet_surface] with x hx t ht
    exact hC (t, x) (Set.mk_mem_prod ht hx)
  have hdiff_ae : ∀ᵐ x ∂(euclideanSurfaceMeasure.restrict Ω),
      ∀ t ∈ K_t, HasDerivAt (fun s ↦ Φ s x) (Φ_t t x) t := by
    filter_upwards [ae_restrict_mem hS.measurableSet_surface] with x hx t ht
    exact hpt_deriv t (hball_sub ht) x hx
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t₀ hε) hmeas_ev
    (hS.integrableOn_surface_of_continuousOn (hΦ_cont_slice t₀ ht₀))
    (hS.integrableOn_surface_of_continuousOn hΦ_t0_cont).aestronglyMeasurable
    hbound (integrable_const C) hdiff_ae).2
  rwa [setIntegral_congr_fun hS.measurableSet_surface fun x hx ↦
    ((hpt_deriv t₀ ht₀ x hx).deriv).symm] at hmain

/-! ### 2. Continuous TRSW Diagnostic Quantities, Equations, and Structural Reductions -/

section DiagnosticsAndSolution

variable (Ω : Set (Fin 3 → ℝ)) (kField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
  (f : ℝ → (Fin 3 → ℝ) → ℝ) (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h b : ℝ → (Fin 3 → ℝ) → ℝ)

/-- Mass flux `F = h • u`. -/
@[expose] def massFlux (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := h t x • u t x

/-- Definitional unfolding of `massFlux`. -/
theorem massFlux_def (t : ℝ) (x : Fin 3 → ℝ) : massFlux u h t x = h t x • u t x  := by rfl

/-- Coordinate evaluation of `massFlux`. -/
@[simp, grind =] theorem massFlux_apply (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    massFlux u h t x i = h t x * u t x i  := by rfl

/-- Mass-weighted buoyancy flux `B = (h * b) • u`. -/
@[expose] def buoyancyFlux (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := (h t x * b t x) • u t x

/-- Definitional unfolding of `buoyancyFlux`. -/
theorem buoyancyFlux_def (t : ℝ) (x : Fin 3 → ℝ) :
    buoyancyFlux u h b t x = (h t x * b t x) • u t x  := by rfl

/-- Coordinate evaluation of `buoyancyFlux`. -/
@[simp, grind =] theorem buoyancyFlux_apply (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    buoyancyFlux u h b t x i = (h t x * b t x) * u t x i  := by rfl

/-- Factorization `B = b • F` relating `buoyancyFlux` to `massFlux`. -/
theorem buoyancyFlux_eq_smul_massFlux (t : ℝ) (x : Fin 3 → ℝ) :
    buoyancyFlux u h b t x = b t x • massFlux u h t x := by
  ext i; simp [buoyancyFlux_apply, massFlux_apply]; ring

/-- Absolute vorticity `ω = k · (∇ × u) + f`. -/
@[expose] def absVorticity (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (kField x) (ambientCurl (u t) x) + f t x

/-- Definitional unfolding of `absVorticity`. -/
theorem absVorticity_def (t : ℝ) (x : Fin 3 → ℝ) :
    absVorticity kField f u t x = dotProduct (kField x) (ambientCurl (u t) x) + f t x  := by rfl

/-- TRSW potential `G = (1/2) (u · u) + (1/2) (h * b)`. -/
@[expose] def potential (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (u t x) (u t x) + (1 / 2 : ℝ) * (h t x * b t x)

/-- Definitional unfolding of `potential`. -/
theorem potential_def (t : ℝ) (x : Fin 3 → ℝ) :
    potential u h b t x =
      (1 / 2 : ℝ) * dotProduct (u t x) (u t x) + (1 / 2 : ℝ) * (h t x * b t x)  := by rfl

/-- Uncorrected displayed potential `G_raw = (1/2) (u · u) + (1/2) g (h * b)` retaining `g`. -/
@[expose] def rawPotential (g : ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (u t x) (u t x) + (1 / 2 : ℝ) * g * (h t x * b t x)

/-- Definitional unfolding of `rawPotential`. -/
theorem rawPotential_def (g : ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    rawPotential u h b g t x =
      (1 / 2 : ℝ) * dotProduct (u t x) (u t x) + (1 / 2 : ℝ) * g * (h t x * b t x)  := by rfl

/-- Specialization of `rawPotential` at `g = 1` recovers `potential`. -/
@[simp] theorem rawPotential_one (t : ℝ) (x : Fin 3 → ℝ) :
    rawPotential u h b 1 t x = potential u h b t x := by simp [rawPotential_def, potential_def]

/-- Elemental energy density `e = (1/2) h (u · u) + (1/2) h (h * b)`. -/
@[expose] def elementalEnergy (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * h t x * dotProduct (u t x) (u t x) + (1 / 2 : ℝ) * h t x * (h t x * b t x)

/-- Definitional unfolding of `elementalEnergy`. -/
theorem elementalEnergy_def (t : ℝ) (x : Fin 3 → ℝ) :
    elementalEnergy u h b t x =
      (1 / 2 : ℝ) * h t x * dotProduct (u t x) (u t x) + (1 / 2 : ℝ) * h t x * (h t x * b t x) := by
  rfl

/-- Elemental buoyancy-variance entropy density `ζ = (1/2) (h * b)² / h`. -/
@[expose] def elementalEntropy (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (h t x * b t x) ^ 2 / h t x

/-- Definitional unfolding of `elementalEntropy`. -/
theorem elementalEntropy_def (t : ℝ) (x : Fin 3 → ℝ) :
    elementalEntropy h b t x = (1 / 2 : ℝ) * (h t x * b t x) ^ 2 / h t x  := by rfl

/-- Total fluid mass `M(t) = ∫_Ω h(t, x) dΩ`. -/
@[expose] def totalMass (t : ℝ) : ℝ := ∫ x in Ω, h t x ∂euclideanSurfaceMeasure

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def (t : ℝ) : totalMass Ω h t = ∫ x in Ω, h t x ∂euclideanSurfaceMeasure  := by
  rfl

/-- Total mass-weighted buoyancy `S(t) = ∫_Ω h(t, x) b(t, x) dΩ`. -/
@[expose] def totalMassWeightedBuoyancy (t : ℝ) : ℝ :=
  ∫ x in Ω, (h t x * b t x) ∂euclideanSurfaceMeasure

/-- Definitional unfolding of `totalMassWeightedBuoyancy`. -/
theorem totalMassWeightedBuoyancy_def (t : ℝ) :
    totalMassWeightedBuoyancy Ω h b t = ∫ x in Ω, (h t x * b t x) ∂euclideanSurfaceMeasure  := by
  rfl

/-- Total absolute vorticity `W(t) = ∫_Ω ω(t, x) dΩ`. -/
@[expose] def totalVorticity (t : ℝ) : ℝ :=
  ∫ x in Ω, absVorticity kField f u t x ∂euclideanSurfaceMeasure

/-- Definitional unfolding of `totalVorticity`. -/
theorem totalVorticity_def (t : ℝ) :
    totalVorticity Ω kField f u t =
      ∫ x in Ω, absVorticity kField f u t x ∂euclideanSurfaceMeasure  := by rfl

/-- Total mechanical and thermal energy `E(t) = ∫_Ω e(t, x) dΩ`. -/
@[expose] def totalEnergy (t : ℝ) : ℝ :=
  ∫ x in Ω, elementalEnergy u h b t x ∂euclideanSurfaceMeasure

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def (t : ℝ) :
    totalEnergy Ω u h b t = ∫ x in Ω, elementalEnergy u h b t x ∂euclideanSurfaceMeasure  := by rfl

/-- Total buoyancy-variance entropy `Z(t) = ∫_Ω ζ(t, x) dΩ`. -/
@[expose] def totalEntropy (t : ℝ) : ℝ :=
  ∫ x in Ω, elementalEntropy h b t x ∂euclideanSurfaceMeasure

/-- Definitional unfolding of `totalEntropy`. -/
theorem totalEntropy_def (t : ℝ) :
    totalEntropy Ω h b t = ∫ x in Ω, elementalEntropy h b t x ∂euclideanSurfaceMeasure  := by rfl

/-- Classical `C¹` solution predicate for the continuous vector-invariant rotating thermal shallow
water (TRSW) system on `Ω ⊆ ℝ³` over `t ≥ 0`. -/
@[expose] def IsContinuousTRSWSolution : Prop :=
  ∃ V : Set ℝ, ∃ U : Set (Fin 3 → ℝ),
    IsOpen V ∧ Set.Ici (0 : ℝ) ⊆ V ∧ IsOpen U ∧ Ω ⊆ U ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U) ∧
    ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U) ∧
    ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U) ∧
    ContinuousOn (Function.uncurry f) (V ×ˢ Ω) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, 0 < h t x) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
        scalarTangentialGrad (kField x) (potential u h b t) x +
        ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad (kField x) (h t) x = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
      deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
      deriv (fun s ↦ h s x * b s x) t + vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x = 0)

/-- Definitional equivalence characterizing `IsContinuousTRSWSolution`. -/
theorem isContinuousTRSWSolution_def :
    IsContinuousTRSWSolution Ω kField f u h b ↔
      ∃ V : Set ℝ, ∃ U : Set (Fin 3 → ℝ),
        IsOpen V ∧ Set.Ici (0 : ℝ) ⊆ V ∧ IsOpen U ∧ Ω ⊆ U ∧
        ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U) ∧
        ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U) ∧
        ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U) ∧
        ContinuousOn (Function.uncurry f) (V ×ˢ Ω) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, 0 < h t x) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
          deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
            scalarTangentialGrad (kField x) (potential u h b t) x +
            ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad (kField x) (h t) x = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
          deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
          deriv (fun s ↦ h s x * b s x) t +
            vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x = 0)  := by rfl

end DiagnosticsAndSolution

/-- When `h t x ≠ 0`, `elementalEntropy h b t x = (1/2) * h t x * (b t x)²`. -/
theorem elementalEntropy_eq_half_mul_sq {h b : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hh : h t x ≠ 0) : elementalEntropy h b t x = (1 / 2 : ℝ) * h t x * b t x ^ 2 := by
  rw [elementalEntropy_def]; field_simp [hh]

section SolutionProjections

variable {Ω : Set (Fin 3 → ℝ)} {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
  {f : ℝ → (Fin 3 → ℝ) → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {h b : ℝ → (Fin 3 → ℝ) → ℝ}

/-- Fluid depth `h t x` is strictly positive on `Ω` for any continuous TRSW solution. -/
theorem IsContinuousTRSWSolution.depth_pos (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ} (hx : x ∈ Ω) : 0 < h t x :=
  let ⟨_, _, _, _, _, _, _, _, _, _, hh_pos, _, _, _, _⟩ := hsol; hh_pos t ht x hx

/-- Fluid velocity `u t x` is tangent to `Ω` (`u t x ⬝ᵥ kField x = 0`) for all `t ≥ 0`. -/
theorem IsContinuousTRSWSolution.velocity_tangential
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ}
    (hx : x ∈ Ω) : dotProduct (u t x) (kField x) = 0 :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, htan, _, _, _⟩ := hsol; htan t ht x hx

/-- Pointwise vector-invariant momentum equation for a continuous TRSW solution on `Ω`. -/
theorem IsContinuousTRSWSolution.momentum_eq (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ} (hx : x ∈ Ω) :
    deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
      scalarTangentialGrad (kField x) (potential u h b t) x +
      ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad (kField x) (h t) x = 0 :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmom, _, _⟩ := hsol; hmom t ht x hx

/-- Pointwise mass continuity equation for a continuous TRSW solution on `Ω`. -/
theorem IsContinuousTRSWSolution.mass_eq (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ} (hx : x ∈ Ω) :
    deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0 :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmass, _⟩ := hsol; hmass t ht x hx

/-- Pointwise mass-weighted buoyancy equation for a continuous TRSW solution on `Ω`. -/
theorem IsContinuousTRSWSolution.buoyancy_eq (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ} (hx : x ∈ Ω) :
    deriv (fun s ↦ h s x * b s x) t + vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x = 0 :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hbuoy⟩ := hsol; hbuoy t ht x hx

end SolutionProjections

private lemma hasDerivAt_dotProduct_const_right {w : ℝ → (Fin 3 → ℝ)} {c : Fin 3 → ℝ} {t : ℝ}
    (hw : DifferentiableAt ℝ w t) :
    HasDerivAt (fun s ↦ dotProduct (w s) c) (dotProduct (deriv w t) c) t := by
  have hwi : ∀ i : Fin 3, HasDerivAt (fun s ↦ w s i) (deriv w t i) t := fun i ↦ by
    let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
    exact p.hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt
  have hfn : (fun s ↦ dotProduct (w s) c) =
      fun s ↦ w s 0 * c 0 + w s 1 * c 1 + w s 2 * c 2 :=
    funext fun s ↦ by simp [dotProduct, Fin.sum_univ_three]
  rw [hfn]
  have hd : HasDerivAt (fun s ↦ w s 0 * c 0 + w s 1 * c 1 + w s 2 * c 2) _ t :=
    (((hwi 0).mul_const (c 0)).add ((hwi 1).mul_const (c 1))).add ((hwi 2).mul_const (c 2))
  convert hd using 1; simp [dotProduct, Fin.sum_univ_three]

/-- **Tangentiality invariance under the TRSW momentum equation**: an initially tangential velocity
`u 0 x ⬝ᵥ kField x = 0` satisfies `deriv (fun s ↦ u s x ⬝ᵥ kField x) t = 0` and remains tangential
for all `t ∈ [0, T]`. -/
theorem tangential_preserved_of_momentum
    {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {f : ℝ → (Fin 3 → ℝ) → ℝ}
    {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {h b : ℝ → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {T : ℝ}
    (hn : IsUnitNormal (kField x))
    (hu_diff : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ (fun τ ↦ u τ x) s)
    (hmom : ∀ s ∈ Icc 0 T,
      deriv (fun τ ↦ u τ x) s + absVorticity kField f u s x • crossProduct (kField x) (u s x) +
        scalarTangentialGrad (kField x) (potential u h b s) x +
        ((1 / 2 : ℝ) * b s x) • scalarTangentialGrad (kField x) (h s) x = 0)
    (hu0 : dotProduct (u 0 x) (kField x) = 0) :
    (∀ t ∈ Icc 0 T, deriv (fun s ↦ dotProduct (u s x) (kField x)) t = 0) ∧
      ∀ t ∈ Icc 0 T, dotProduct (u t x) (kField x) = 0 := by
  have hderiv0 : ∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ dotProduct (u τ x) (kField x)) 0 s :=
    fun s hs ↦ by
    have hd := hasDerivAt_dotProduct_const_right (c := kField x) (hu_diff s hs)
    have hdot := congrArg (fun v ↦ dotProduct v (kField x)) (hmom s hs)
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at hdot
    have hc : dotProduct (crossProduct (kField x) (u s x)) (kField x) = 0 := by
      rw [dotProduct_comm]; exact dot_self_cross (kField x) (u s x)
    have hg1 : dotProduct (scalarTangentialGrad (kField x) (potential u h b s) x) (kField x) = 0 :=
      by rw [dotProduct_comm]; exact isTangentialVec_scalarTangentialGrad hn _ x
    have hg2 : dotProduct (scalarTangentialGrad (kField x) (h s) x) (kField x) = 0 := by
      rw [dotProduct_comm]; exact isTangentialVec_scalarTangentialGrad hn _ x
    rw [hc, hg1, hg2, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hdot
    rwa [hdot] at hd
  refine ⟨fun t ht ↦ (hderiv0 t ht).deriv, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hu0
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun τ ↦ dotProduct (u τ x) (kField x)) ht_pos
      (fun s hs ↦ (hderiv0 s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv0 s ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hderiv0 c ⟨hc.1.le, hc.2.le.trans ht.2⟩).deriv, hu0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne'

/-- **RSW reduction under constant buoyancy `b = g`**: the thermal pressure gradient reduces to
`∇_Ω ((1/2) (u · u) + g h)` and the mass-weighted buoyancy equation is `g` times the mass equation.
-/
theorem momentum_reduces_to_rsw_of_const_buoyancy
    {k : Fin 3 → ℝ} {g : ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {h b : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ} (hb : ∀ s y, b s y = g)
    (hu_x : DifferentiableAt ℝ (u t) x) (hh_x : DifferentiableAt ℝ (h t) x)
    (hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t) :
    scalarTangentialGrad k (potential u h b t) x +
        ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad k (h t) x =
      scalarTangentialGrad k (fun y ↦ (1 / 2 : ℝ) * dotProduct (u t y) (u t y) + g * h t y) x ∧
    deriv (fun s ↦ h s x * b s x) t + vecSurfaceDiv k (buoyancyFlux u h b t) x =
      g * (deriv (fun s ↦ h s x) t + vecSurfaceDiv k (massFlux u h t) x) := by
  have hui := differentiableAt_pi.mp hu_x
  have hu_sq : DifferentiableAt ℝ (fun y ↦ dotProduct (u t y) (u t y)) x := by
    have hfn : (fun y ↦ dotProduct (u t y) (u t y)) =
        fun y ↦ u t y 0 * u t y 0 + u t y 1 * u t y 1 + u t y 2 * u t y 2 :=
      funext fun y ↦ by simp [dotProduct, Fin.sum_univ_three]
    rw [hfn]; exact (((hui 0).fun_mul (hui 0)).fun_add ((hui 1).fun_mul (hui 1))).fun_add
      ((hui 2).fun_mul (hui 2))
  refine ⟨?_, ?_⟩
  · have hpot : potential u h b t =
        fun y ↦ (1 / 2 : ℝ) * dotProduct (u t y) (u t y) + ((1 / 2 : ℝ) * g) * h t y := by
      funext y; simp only [potential_def, hb t y]; ring
    rw [hpot, hb t x, scalarTangentialGrad_add k (hu_sq.const_mul _) (hh_x.const_mul _),
      scalarTangentialGrad_add k (hu_sq.const_mul _) (hh_x.const_mul _),
      scalarTangentialGrad_smul k ((1 / 2 : ℝ) * g) hh_x, scalarTangentialGrad_smul k g hh_x]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hb_t : (fun s ↦ h s x * b s x) = fun s ↦ g * h s x := funext fun s ↦ by
      rw [hb s x, mul_comm]
    have hB : buoyancyFlux u h b t = fun y ↦ g • massFlux u h t y := funext fun y ↦ by
      rw [buoyancyFlux_eq_smul_massFlux, hb t y]
    have hF_diff : DifferentiableAt ℝ (massFlux u h t) x := hh_x.fun_smul hu_x
    rw [hb_t, deriv_const_mul g hh_t, hB, vecSurfaceDiv_smul k g (v := massFlux u h t) hF_diff,
      mul_add]

end Papers.arxiv_2310_16237
