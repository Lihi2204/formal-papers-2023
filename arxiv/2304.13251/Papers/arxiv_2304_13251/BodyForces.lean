module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13251.Defs
public import Papers.arxiv_2304_13251.StrainEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Trace Principle with Conservative Body Forces

Formalization of Section 5.1.4 (`\ref{homob}`) and Appendix B/C (`\label{bf}`, `\ref{tildTb}`,
`\ref{sivab}`, `\ref{traceComp2b}`, `\ref{thatb}`) of `arXiv:2304.13251v1` (*Solution of planar
elastic stress problems using stress basis functions*, Tiwari & Chatterjee):

1. **Augmented body-force trace functional**: `tildeBodyForceTraceEnergy`
   (`\tilde{\mathcal{T}}_b`, Eq. `\ref{tildTb}`) and its first variations in `\sigma` and `\mu`.
2. **Euler–Lagrange equation and harmonicity**: `eulerLagrange_tildeBodyForceTraceEnergy`
   (Eq. `\ref{sivab}`), `tensorDiv_add_eq_zero_of_stationary_multiplier`, elimination of `\mu` via
   `laplacian_planarTrace_sub_potential_eq_zero` (Eq. `\ref{traceComp2b}`), and full plane-strain
   Saint-Venant compatibility `saintVenantCompatibility_planeStrain_bodyForce`.
3. **Boundary-corrected orthogonality and trace principle**:
   `bodyForce_trace_pairing_eq_boundary`, `bodyForce_trace_pairing_eq_sum_boundary`,
   `traceEnergy_eq_frobenius_norm_sq_of_airyPotential`,
   `bodyForceTracePrinciple_of_gradient_eq_zero`, and
   `bodyForceTracePrinciple_of_piecewise_const_gradient`.
4. **Reduced Galerkin formulation (`\ref{homob}`, `\ref{thatb}`)**: `reducedBodyForceTraceEnergy`,
   normal equations `bodyForce_galerkin_normal_eq`, and global optimality
   `reducedBodyForceTraceEnergy_min_iff`.

## Main declarations

- `Papers.arxiv_2304_13251.tildeBodyForceTraceEnergy`
- `Papers.arxiv_2304_13251.hasDerivAt_tildeBodyForceTraceEnergy`
- `Papers.arxiv_2304_13251.eulerLagrange_tildeBodyForceTraceEnergy`
- `Papers.arxiv_2304_13251.laplacian_planarTrace_sub_potential_eq_zero`
- `Papers.arxiv_2304_13251.saintVenantCompatibility_planeStrain_bodyForce`
- `Papers.arxiv_2304_13251.bodyForce_trace_pairing_eq_boundary`
- `Papers.arxiv_2304_13251.bodyForce_trace_pairing_eq_sum_boundary`
- `Papers.arxiv_2304_13251.traceEnergy_eq_frobenius_norm_sq_of_airyPotential`
- `Papers.arxiv_2304_13251.bodyForceTracePrinciple_of_gradient_eq_zero`
- `Papers.arxiv_2304_13251.bodyForceTracePrinciple_of_piecewise_const_gradient`
- `Papers.arxiv_2304_13251.reducedBodyForceTraceEnergy`
- `Papers.arxiv_2304_13251.bodyForce_galerkin_normal_eq`
- `Papers.arxiv_2304_13251.reducedBodyForceTraceEnergy_min_iff`

## Source correspondence

- `ManuscriptArXiv.tex:799-823` (Example 4, Eq. `\ref{homob}`)
- `ManuscriptArXiv.tex:1310-1383` (Appendix B `\label{bf}`, `\ref{L2eb}`, `\ref{tildTb}`,
  `\ref{sivab}`, `\ref{traceComp2b}`, `\ref{thatb}`)

## Formalization Notes

- `ManuscriptArXiv.tex:1355` claims the multiply-connected body-force trace principle holds
  whenever `\int_{\Gamma_r} \tau \, ds = 0` on each hole boundary `\Gamma_r`. The exact
  Gauss–Green boundary identity (`bodyForce_trace_pairing_eq_sum_boundary`) shows the pairing
  contains `\int_{\Gamma_r} (\tau - V n)\,ds`, so the exact sufficient condition is
  `\int_{\Gamma_r} (\tau - V n)\,ds = 0` on each component `\Gamma_r` where `\nabla\psi` is
  constant.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Matrix MeasureTheory Set TauCeti.PDE
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Augmented Body-Force Trace Functional and First Variations -/

section AugmentedBodyForce

/-- Augmented planar trace functional with conservative body-force potential `V` and Lagrange
multiplier `μ` (`ManuscriptArXiv.tex:1324`, Eq. `\ref{tildTb}`). -/
def tildeBodyForceTraceEnergy (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in Ω, ((planarTrace (σ x) - V x / (1 - ν)) ^ 2 - ⟪μ x, tensorDiv σ x + b x⟫_ℝ)

/-- Definitional unfolding of `tildeBodyForceTraceEnergy`. -/
theorem tildeBodyForceTraceEnergy_def (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    tildeBodyForceTraceEnergy ν V b Ω σ μ =
      ∫ x in Ω, ((planarTrace (σ x) - V x / (1 - ν)) ^ 2 - ⟪μ x, tensorDiv σ x + b x⟫_ℝ) := by rfl

private lemma continuousOn_planarTrace
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hσ : ContinuousOn σ W) :
    ContinuousOn (fun x ↦ planarTrace (σ x)) W := by
  have hdiag : ∀ i : Fin 2, ContinuousOn (fun x ↦ σ x i i) W := fun i ↦
    ((continuous_apply i).comp (continuous_apply i) :
      Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i i)).comp_continuousOn hσ
  exact ((hdiag 0).add (hdiag 1)).congr fun x _ ↦ by simp [planarTrace_apply]

private lemma integrableOn_of_cont {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f W) : IntegrableOn f Ω :=
  (hf.mono hΩW).integrableOn_compact hΩ.isCompact

private lemma tensorDiv_add_smul_eq_2
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hσ : IsRegularStressOn σ W)
    (hη : IsRegularStressOn η W) (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    tensorDiv (fun y ↦ σ y + t • η y) x = tensorDiv σ x + t • tensorDiv η x := by
  ext i; simp only [tensorDiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd1 := hσ.differentiableAt_entry hW hx i j
  have hd2 := hη.differentiableAt_entry hW hx i j
  have hfn : (fun y ↦ (σ y + t • η y) i j) = fun y ↦ σ y i j + t * η y i j := rfl
  have hmul : (fun y ↦ t * η y i j) = fun y ↦ t • η y i j := rfl
  rw [hfn, fderiv_fun_add hd1 (hd2.const_mul t), hmul, fderiv_fun_const_smul hd2,
    add_apply, smul_apply, smul_eq_mul]

/-- First variation of `tildeBodyForceTraceEnergy` with respect to the stress field `σ` along
`η` at `t = 0` (`ManuscriptArXiv.tex:1335`). -/
theorem hasDerivAt_tildeBodyForceTraceEnergy (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContinuousOn V W) (hb : ContinuousOn b W)
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (hμ : ContDiffOn ℝ 1 μ W) :
    HasDerivAt
      (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω (fun x ↦ σ x + t • η x) μ)
      (∫ x in Ω,
        (2 * (planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x) -
          ⟪μ x, tensorDiv η x⟫_ℝ)) 0 := by
  have htrσ := continuousOn_planarTrace hσ.continuousOn
  have htrη := continuousOn_planarTrace hη.continuousOn
  have hVw := hV.div_const (1 - ν)
  have hc0 := integrableOn_of_cont hΩ hΩW (((htrσ.sub hVw).pow 2).sub
    (hμ.continuousOn.inner ((hσ.continuousOn_tensorDiv hW).add hb)))
  have hc1 := integrableOn_of_cont hΩ hΩW
    ((((continuousOn_const (c := (2 : ℝ))).mul (htrσ.sub hVw)).mul htrη).sub
      (hμ.continuousOn.inner (hη.continuousOn_tensorDiv hW)))
  have hc2 := integrableOn_of_cont hΩ hΩW (htrη.pow 2)
  let c0 := ∫ x in Ω, ((planarTrace (σ x) - V x / (1 - ν)) ^ 2 - ⟪μ x, tensorDiv σ x + b x⟫_ℝ)
  let c1 := ∫ x in Ω,
    (2 * (planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x) - ⟪μ x, tensorDiv η x⟫_ℝ)
  let c2 := ∫ x in Ω, planarTrace (η x) ^ 2
  have hpoly : (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω (fun x ↦ σ x + t • η x) μ) =
      fun t : ℝ ↦ c0 + t * c1 + t ^ 2 * c2 := by
    funext t
    have hcongr :
        (∫ x in Ω, ((planarTrace (σ x + t • η x) - V x / (1 - ν)) ^ 2 -
            ⟪μ x, tensorDiv (fun y ↦ σ y + t • η y) x + b x⟫_ℝ)) =
          ∫ x in Ω, (((planarTrace (σ x) - V x / (1 - ν)) ^ 2 - ⟪μ x, tensorDiv σ x + b x⟫_ℝ) +
            t * (2 * (planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x) -
              ⟪μ x, tensorDiv η x⟫_ℝ) + t ^ 2 * planarTrace (η x) ^ 2) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
        rw [planarTrace_add, planarTrace_smul, tensorDiv_add_smul_eq_2 hW hσ hη t (hΩW hx),
          add_right_comm, inner_add_right, real_inner_smul_right]; ring
    rw [tildeBodyForceTraceEnergy_def, hcongr, integral_add]
    · rw [integral_add, integral_const_mul t, integral_const_mul (t ^ 2)]
      · exact hc0
      · exact hc1.const_mul t
    · exact hc0.add (hc1.const_mul t)
    · exact hc2.const_mul (t ^ 2)
  rw [hpoly]
  have hd := ((hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).mul_const c1)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)
  rwa [show 0 + 1 * c1 + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * c2 = c1 by norm_num] at hd

/-- Boundary-eliminated symmetric-gradient first variation of `tildeBodyForceTraceEnergy` when
`η` is traction-free on `frontier Ω`. -/
theorem hasDerivAt_tildeBodyForceTraceEnergy_of_traction_free (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContinuousOn V W) (hb : ContinuousOn b W)
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) (hμ : ContDiffOn ℝ 1 μ W)
    (hηf : ∀ x ∈ frontier Ω, stressTraction η Ω x = 0) :
    HasDerivAt
      (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω (fun x ↦ σ x + t • η x) μ)
      (∫ x in Ω,
        ⟪(2 * (planarTrace (σ x) - V x / (1 - ν))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ) 0 := by
  have hbase := hasDerivAt_tildeBodyForceTraceEnergy ν hΩ hW hΩW hV hb hσ hη hμ
  have hibp := gaussGreen_tensor_displacement (by norm_num) hΩ hW hΩW hη hμ
  have hbdry0 : ∫ x, ⟪μ x, stressTraction η Ω x⟫_ℝ ∂surfaceMeasure Ω = 0 := by
    rw [← hΩ.surfaceMeasure_interior]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [hΩ.frontier_interior] at hx; simp [hηf x hx]
  rw [hbdry0] at hibp
  have hi1 := integrableOn_of_cont hΩ hΩW
    (((continuousOn_const (c := (2 : ℝ))).mul ((continuousOn_planarTrace hσ.continuousOn).sub
      (hV.div_const (1 - ν)))).mul (continuousOn_planarTrace hη.continuousOn))
  have hi2 := integrableOn_of_cont hΩ hΩW (hμ.continuousOn.inner (hη.continuousOn_tensorDiv hW))
  have hi3 := integrableOn_of_cont hΩ hΩW
    ((continuousOn_infinitesimalStrain_deformationMatrix hW hμ).inner hη.continuousOn)
  have heq_neg : -(∫ x in Ω, ⟪μ x, tensorDiv η x⟫_ℝ) =
      ∫ x in Ω, ⟪Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ := by
    have h1 : (∫ x in Ω, ⟪μ x, tensorDiv η x⟫_ℝ) = ∫ x in Ω, ⟪tensorDiv η x, μ x⟫_ℝ :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ real_inner_comm _ _
    have h2 : (∫ x in Ω, ⟪η x, Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)⟫_ℝ) =
        ∫ x in Ω, ⟪Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ real_inner_comm _ _
    linarith [hibp, h1, h2]
  have hval :
      (∫ x in Ω, (2 * (planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x) -
          ⟪μ x, tensorDiv η x⟫_ℝ)) =
        ∫ x in Ω,
          ⟪(2 * (planarTrace (σ x) - V x / (1 - ν))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ := by
    rw [integral_sub]
    · rw [sub_eq_add_neg, heq_neg]
      trans (∫ x in Ω, (2 * (planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x) +
        ⟪Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x), η x⟫_ℝ))
      · exact (integral_add hi1 hi3).symm
      · refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ ?_
        rw [inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real,
          frobenius_inner_one_left, ← planarTrace_def]
    · exact hi1
    · exact hi2
  rwa [hval] at hbase

/-- First variation of `tildeBodyForceTraceEnergy` with respect to the multiplier `μ` along `q`
at `t = 0`. -/
theorem hasDerivAt_tildeBodyForceTraceEnergy_multiplier (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContinuousOn V W) (hb : ContinuousOn b W)
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W) (hq : ContinuousOn q W) :
    HasDerivAt
      (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω σ (fun x ↦ μ x + t • q x))
      (-(∫ x in Ω, ⟪q x, tensorDiv σ x + b x⟫_ℝ)) 0 := by
  have hc0 := integrableOn_of_cont hΩ hΩW
    ((((continuousOn_planarTrace hσ.continuousOn).sub (hV.div_const (1 - ν))).pow 2).sub
      (hμ.continuousOn.inner ((hσ.continuousOn_tensorDiv hW).add hb)))
  have hc1 := integrableOn_of_cont hΩ hΩW (hq.inner ((hσ.continuousOn_tensorDiv hW).add hb))
  let c0 := ∫ x in Ω, ((planarTrace (σ x) - V x / (1 - ν)) ^ 2 - ⟪μ x, tensorDiv σ x + b x⟫_ℝ)
  let c1 := -(∫ x in Ω, ⟪q x, tensorDiv σ x + b x⟫_ℝ)
  have hlin : (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω σ (fun x ↦ μ x + t • q x)) =
      fun t : ℝ ↦ c0 + t * c1 := by
    funext t
    have hcongr :
        (∫ x in Ω, ((planarTrace (σ x) - V x / (1 - ν)) ^ 2 -
            ⟪μ x + t • q x, tensorDiv σ x + b x⟫_ℝ)) =
          ∫ x in Ω, (((planarTrace (σ x) - V x / (1 - ν)) ^ 2 - ⟪μ x, tensorDiv σ x + b x⟫_ℝ) +
            (-t) * ⟪q x, tensorDiv σ x + b x⟫_ℝ) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ by
        rw [inner_add_left, real_inner_smul_left]; ring
    rw [tildeBodyForceTraceEnergy_def, hcongr, integral_add, integral_const_mul (-t)]
    · simp only [c0, c1]; ring
    · exact hc0
    · exact hc1.const_mul (-t)
  rw [hlin]
  have hd := (hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).mul_const c1)
  rwa [show 0 + 1 * c1 = c1 by ring] at hd

end AugmentedBodyForce

/-! ### 2. Euler–Lagrange Equation, Harmonicity, and Plane-Strain Compatibility -/

section BodyForceEulerLagrange

private lemma gradient_apply_eq_fderiv_2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma contDiffOn_gradient_2 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hψ : ContDiffOn ℝ 2 ψ W) :
    ContDiffOn ℝ 1 (gradient ψ) W := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ ψ) W := (hψ.fderivWithin hW.uniqueDiffOn
    (by norm_num)).congr fun x hx ↦ (fderivWithin_of_isOpen hW hx).symm
  have hpi : ContDiffOn ℝ 1 (fun x (i : Fin 2) ↦ gradient ψ x i) W :=
    contDiffOn_pi.mpr fun i ↦ by
      rw [show (fun x ↦ gradient ψ x i) = fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ))
        from funext fun x ↦ gradient_apply_eq_fderiv_2 ψ x i]
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn hfd
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn hpi

private lemma differentiableAt_partial1 {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (v : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) x :=
  ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffAt x
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))).differentiableAt
    one_ne_zero

private lemma partial2_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hfg : f =ᶠ[𝓝 x] g) (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have hfd : (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g y v := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy; rw [hy.fderiv_eq]
  rw [hfd.fderiv_eq]

private lemma partial2_comm {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v :=
  TauCeti.fderiv_fderiv_apply_comm (hf.contDiffAt (hU.mem_nhds hx))
    (minSmoothness_of_isRCLikeNormedField (𝕜 := ℝ) (n := 2)).le v w

private lemma deformationMatrix_apply_eq {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hμ : DifferentiableAt ℝ μ x) (i j : Fin 2) :
    Matrix.deformationMatrix μ x i j =
      fderiv ℝ (fun z ↦ μ z i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have h1 := congrArg (fun v ↦ v i)
    (Matrix.deformationMatrix_mulVec μ x (EuclideanSpace.single j (1 : ℝ)))
  have h2 : ((Matrix.deformationMatrix μ x).toEuclideanLin
      (EuclideanSpace.single j (1 : ℝ))) i = Matrix.deformationMatrix μ x i j := by
    change ((Matrix.deformationMatrix μ x).mulVec (EuclideanSpace.single j (1 : ℝ))) i = _
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp x hμ.hasFDerivAt
  have hfn : (fun z ↦ μ z i) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) ∘ μ := rfl
  rw [h2] at h1; rw [h1, hfn, hproj.fderiv, ContinuousLinearMap.comp_apply]; rfl

private lemma partial2_const_mul {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f U) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ c * f z) y v) x w =
      c * fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ c * f z) y v) =ᶠ[𝓝 x] fun y ↦ c * fderiv ℝ f y v := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hdy := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    rw [(hdy.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]
  rw [hev.fderiv_eq, ((differentiableAt_partial1 hU hf hx v).hasFDerivAt.const_mul c).fderiv,
    smul_apply, smul_eq_mul]

private lemma partial2_linear_sub {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (a b : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a * f z - b * g z) y v) x w =
      a * fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w - b * fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ a * f z - b * g z) y v) =ᶠ[𝓝 x]
      fun y ↦ a * fderiv ℝ f y v - b * fderiv ℝ g y v := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hfy := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    have hgy := (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    rw [fderiv_fun_sub (hfy.const_mul a) (hgy.const_mul b), (hfy.hasFDerivAt.const_mul a).fderiv,
      (hgy.hasFDerivAt.const_mul b).fderiv]; simp [smul_eq_mul]
  rw [hev.fderiv_eq, fderiv_fun_sub ((differentiableAt_partial1 hU hf hx v).const_mul a)
      ((differentiableAt_partial1 hU hg hx v).const_mul b),
    ((differentiableAt_partial1 hU hf hx v).hasFDerivAt.const_mul a).fderiv,
    ((differentiableAt_partial1 hU hg hx v).hasFDerivAt.const_mul b).fderiv]
  simp [smul_eq_mul]

private lemma laplacian_apply_fin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfd,
    Fin.sum_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]

/-- **Euler–Lagrange Equation for `tildeBodyForceTraceEnergy`** (`ManuscriptArXiv.tex:1338`, Eq.
`\ref{sivab}`): if `(σ, μ)` is stationary with respect to smooth symmetric stress perturbations
compactly supported in `interior Ω`, then
`(\bar{\sigma} - V/(1-\nu)) \mathbf{I} = -(1/2) \nabla_s \mu` pointwise on `Ω`. -/
theorem eulerLagrange_tildeBodyForceTraceEnergy (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContinuousOn V W) (hb : ContinuousOn b W)
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      IsRegularStressOn η W → HasCompactSupport η → tsupport η ⊆ interior Ω →
      HasDerivAt
        (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω (fun x ↦ σ x + t • η x) μ) 0 0) :
    ∀ x ∈ Ω,
      (planarTrace (σ x) - V x / (1 - ν)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x) := by
  let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    (2 * (planarTrace (σ x) - V x / (1 - ν))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)
  have hA_symm : ∀ x ∈ interior Ω, (A x).IsSymm := fun x _ ↦
    (Matrix.isSymm_one.smul _).add (Matrix.isSymm_infinitesimalStrain _)
  have hA_cont : ContinuousOn A Ω :=
    ((((continuousOn_const.mul ((continuousOn_planarTrace hσ.continuousOn).sub
      (hV.div_const (1 - ν)))).smul continuousOn_const).add
      (continuousOn_infinitesimalStrain_deformationMatrix hW hμ)).mono hΩW)
  have hzero : ∀ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ x, (η x).IsSymm) → (∀ i j, ContDiff ℝ ∞ (fun x ↦ η x i j)) →
      HasCompactSupport η → tsupport η ⊆ interior Ω → ∫ x in Ω, ⟪A x, η x⟫_ℝ = 0 := by
    intro η hηs hηcd hηcs hηsub
    have hη_reg : IsRegularStressOn η W := isRegularStressOn_iff.mpr
      ⟨fun x _ ↦ hηs x, fun i j ↦ ((hηcd i j).of_le (by simp)).contDiffOn⟩
    have hηf : ∀ x ∈ frontier Ω, stressTraction η Ω x = 0 := fun x hx ↦ by
      have hx_not_int : x ∉ interior Ω := by rw [hΩ.frontier_eq_diff] at hx; exact hx.2
      simp [stressTraction_def, image_eq_zero_of_notMem_tsupport fun h ↦ hx_not_int (hηsub h)]
    exact (hasDerivAt_tildeBodyForceTraceEnergy_of_traction_free ν hΩ hW hΩW hV hb hσ hη_reg
      hμ hηf).unique (hstat η hη_reg hηcs hηsub)
  have hA0 := eq_zero_of_isCompactSmoothDomain_symm_integral_eq_zero_on_closure
    hΩ hA_symm hA_cont hzero
  intro x hx
  have heq : (2 : ℝ) • ((planarTrace (σ x) - V x / (1 - ν)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      -(Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)) := by
    rw [smul_smul]; exact eq_neg_of_add_eq_zero_left (hA0 x hx)
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ((1 / 2 : ℝ) • M) i j) heq
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢; linarith

/-- Stationarity of `tildeBodyForceTraceEnergy` with respect to compactly supported multiplier
perturbations implies `\mathrm{div}\,\sigma + b = 0` pointwise on `Ω`
(`ManuscriptArXiv.tex:1349`). -/
theorem tensorDiv_add_eq_zero_of_stationary_multiplier (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContinuousOn V W) (hb : ContinuousOn b W)
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hσ : IsRegularStressOn σ W) (hμ : ContDiffOn ℝ 1 μ W)
    (hstat : ∀ q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ interior Ω →
      HasDerivAt
        (fun t : ℝ ↦ tildeBodyForceTraceEnergy ν V b Ω σ (fun x ↦ μ x + t • q x)) 0 0) :
    ∀ x ∈ Ω, tensorDiv σ x + b x = 0 := by
  refine eq_zero_of_isCompactSmoothDomain_vec_integral_eq_zero hΩ
    (((hσ.continuousOn_tensorDiv hW).add hb).mono hΩW) fun q hqcd hqcs hqsub ↦ ?_
  have hd1 := hasDerivAt_tildeBodyForceTraceEnergy_multiplier ν hΩ hW hΩW hV hb hσ hμ
    hqcd.continuous.continuousOn
  linarith [hd1.unique (hstat q hqcd hqcs hqsub)]

/-- **Harmonicity / Elimination of `μ`** (`ManuscriptArXiv.tex:1343`, Eq. `\ref{traceComp2b}`):
if `(\bar{\sigma} - V/(1-\nu)) \mathbf{I} = -(1/2) \nabla_s \mu` on an open set `U` where
`\bar{\sigma} - V/(1-\nu)` is `C²` and `\mu` is `C³`, then `\Delta(\bar{\sigma} - V/(1-\nu)) = 0`
on `U`. -/
theorem laplacian_planarTrace_sub_potential_eq_zero {ν : ℝ}
    {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hφ_cd : ContDiffOn ℝ 2 (fun x ↦ planarTrace (σ x) - V x / (1 - ν)) U)
    (hμ_cd : ContDiffOn ℝ 3 μ U)
    (hEL : ∀ x ∈ U,
      (planarTrace (σ x) - V x / (1 - ν)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (-1 / 2 : ℝ) • Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)) :
    ∀ x ∈ U, Laplacian.laplacian (fun y ↦ planarTrace (σ y) - V y / (1 - ν)) x = 0 := by
  intro x hx
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ planarTrace (σ y) - V y / (1 - ν)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hg_cd : ∀ k : Fin 2, ContDiffOn ℝ 3 (fun y ↦ μ y k) U := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).contDiff.comp_contDiffOn hμ_cd
  have hEL_entries : ∀ y ∈ U,
      φ y = (-1 / 2 : ℝ) * fderiv ℝ (fun z ↦ μ z 0) y e₀ ∧
      φ y = (-1 / 2 : ℝ) * fderiv ℝ (fun z ↦ μ z 1) y e₁ ∧
      fderiv ℝ (fun z ↦ μ z 0) y e₁ = -(fderiv ℝ (fun z ↦ μ z 1) y e₀) := fun y hy ↦ by
    have hμd := (hμ_cd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hEL y hy)
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hEL y hy)
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hEL y hy)
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.infinitesimalStrain_apply,
      deformationMatrix_apply_eq hμd] at h00 h11 h01
    norm_num at h00 h11 h01; exact ⟨by linarith, by linarith, by linarith⟩
  have hg₀_cd2 : ContDiffOn ℝ 2 (fun y ↦ μ y 0) U := (hg_cd 0).of_le (by norm_num)
  have hg₁_cd2 : ContDiffOn ℝ 2 (fun y ↦ μ y 1) U := (hg_cd 1).of_le (by norm_num)
  have hg₁_fd : ContDiffOn ℝ 2 (fderiv ℝ (fun z ↦ μ z 1)) U :=
    ((hg_cd 1).fderivWithin hU.uniqueDiffOn (by norm_num)).congr fun y hy ↦
      (fderivWithin_of_isOpen hU hy).symm
  have hh_cd : ContDiffOn ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ μ z 1) y e₀) U :=
    (ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp_contDiffOn hg₁_fd
  have hsub_cd : ContDiffOn ℝ 2 (fun y ↦ fderiv ℝ (fun z ↦ μ z 1) y e₁) U :=
    (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hg₁_fd
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ φ y e₀) x e₀ = (-1 / 2 : ℝ) *
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ μ w 1) z e₁) y e₀) x e₀ :=
    (partial2_congr_nhds (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦
      (hEL_entries y hy).2.1) e₀ e₀).trans (partial2_const_mul hU hsub_cd (-1 / 2) hx e₀ e₀)
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ φ y e₁) x e₁ = (1 / 2 : ℝ) *
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ μ w 1) z e₁) y e₀) x e₀ := by
    have hφ_ev : φ =ᶠ[𝓝 x] fun y ↦ (-1 / 2 : ℝ) * fderiv ℝ (fun z ↦ μ z 0) y e₀ :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ (hEL_entries y hy).1
    have hderiv_ev : (fun y ↦ fderiv ℝ φ y e₁) =ᶠ[𝓝 x]
        fun y ↦ (1 / 2 : ℝ) * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ μ w 1) z e₀) y e₀ := by
      filter_upwards [hU.mem_nhds hx, hφ_ev.eventuallyEq_nhds] with y hy hφy
      have hskew : (fun z ↦ fderiv ℝ (fun w ↦ μ w 0) z e₁) =ᶠ[𝓝 y]
          fun z ↦ -(fderiv ℝ (fun w ↦ μ w 1) z e₀) :=
        Filter.Eventually.mono (hU.mem_nhds hy) fun z hz ↦ (hEL_entries z hz).2.2
      rw [hφy.fderiv_eq,
        ((differentiableAt_partial1 hU hg₀_cd2 hy e₀).hasFDerivAt.const_mul (-1 / 2)).fderiv,
        smul_apply, smul_eq_mul, partial2_comm hU hg₀_cd2 hy e₀ e₁,
        hskew.fderiv_eq, fderiv_fun_neg, neg_apply]; ring
    have hh_ev : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ μ w 1) z e₀) y e₁) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ μ w 1) z e₁) y e₀ :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ partial2_comm hU hg₁_cd2 hy e₀ e₁
    rw [hderiv_ev.fderiv_eq,
      ((differentiableAt_partial1 hU hh_cd hx e₀).hasFDerivAt.const_mul (1 / 2)).fderiv,
      smul_apply, smul_eq_mul, partial2_comm hU hh_cd hx e₀ e₁, hh_ev.fderiv_eq]
  change Laplacian.laplacian φ x = 0
  rw [laplacian_apply_fin2 (hφ_cd.contDiffAt (hU.mem_nhds hx)), h1, h2]; ring

/-- Body-force harmonicity equation (`ManuscriptArXiv.tex:1343`, Eq. `\ref{traceComp2b}`):
`\Delta \bar{\sigma}(x) + \mathrm{div}\,b(x)/(1 - \nu) = 0` when `b = -\nabla V` on an open
set `U`. -/
theorem laplacian_planarTrace_add_divVec_eq_zero {ν : ℝ} (_hν : ν ≠ 1)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hσ_cd : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ σ y i j) U) (hV_cd : ContDiffOn ℝ 2 V U)
    (hb : ∀ y ∈ U, b y = -gradient V y)
    (hlap : ∀ x ∈ U, Laplacian.laplacian (fun y ↦ planarTrace (σ y) - V y / (1 - ν)) x = 0) :
    ∀ x ∈ U, Laplacian.laplacian (fun y ↦ planarTrace (σ y)) x + divVec b x / (1 - ν) = 0 := by
  intro x hx
  have htr_at : ContDiffAt ℝ 2 (fun y ↦ planarTrace (σ y)) x := by
    rw [show (fun y ↦ planarTrace (σ y)) = fun y ↦ σ y 0 0 + σ y 1 1 from
      funext fun y ↦ planarTrace_apply (σ y)]
    exact ((hσ_cd 0 0).contDiffAt (hU.mem_nhds hx)).add ((hσ_cd 1 1).contDiffAt (hU.mem_nhds hx))
  have hV_at : ContDiffAt ℝ 2 V x := hV_cd.contDiffAt (hU.mem_nhds hx)
  have hsub : Laplacian.laplacian (fun y ↦ planarTrace (σ y) - V y / (1 - ν)) x =
      Laplacian.laplacian (fun y ↦ planarTrace (σ y)) x -
        (1 / (1 - ν)) * Laplacian.laplacian V x := by
    have h2 : (fun y ↦ V y / (1 - ν)) = (1 / (1 - ν) : ℝ) • V :=
      funext fun y ↦ by simp [smul_eq_mul]; ring
    rw [show (fun y ↦ planarTrace (σ y) - V y / (1 - ν)) =
        (fun y ↦ planarTrace (σ y)) - fun y ↦ V y / (1 - ν) from rfl,
      htr_at.laplacian_sub (hV_at.div_const (1 - ν)), h2,
      InnerProductSpace.laplacian_smul _ hV_at, smul_eq_mul]
  have hdiv_b : divVec b x = -(Laplacian.laplacian V x) := by
    have hev : b =ᶠ[𝓝 x] -gradient V :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ hb y hy
    have hg_diff : DifferentiableAt ℝ (gradient V) x :=
      ((contDiffOn_gradient_2 hU hV_cd).differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hx)
    have hneg : ∀ i : Fin 2, fderiv ℝ (fun y ↦ b y i) x = -fderiv ℝ (fun y ↦ gradient V y i) x :=
      fun i ↦ by
        have hbi : (fun y ↦ b y i) =ᶠ[𝓝 x] fun y ↦ -(gradient V y i) :=
          hev.mono fun y hy ↦ by simp [hy]
        rw [hbi.fderiv_eq]; exact fderiv_fun_neg
    rw [divVec_eq_sum_single (hg_diff.neg.congr_of_eventuallyEq hev),
      Finset.sum_congr rfl fun i _ ↦ by rw [hneg i, neg_apply], Finset.sum_neg_distrib,
      ← divVec_eq_sum_single hg_diff, divVec_gradient_eq_laplacian hV_at]
  have hx0 := hlap x hx; rw [hsub] at hx0; rw [hdiv_b]
  rw [show Laplacian.laplacian (fun y ↦ planarTrace (σ y)) x + -(Laplacian.laplacian V x) /
      (1 - ν) = Laplacian.laplacian (fun y ↦ planarTrace (σ y)) x -
        (1 / (1 - ν)) * Laplacian.laplacian V x by ring, hx0]

/-- **Plane-Strain Saint-Venant Compatibility with Conservative Body Forces**: if `σ` is symmetric
and `C²` on an open set `U`, `V` is `C²` on `U`, `\mathrm{div}\,\sigma - \nabla V = 0` on `U`,
and `\Delta(\bar{\sigma} - V/(1-\nu)) = 0` at `x ∈ U`, then `C⁻¹ \sigma` satisfies all 16
Saint-Venant compatibility equations at `x`. -/
theorem saintVenantCompatibility_planeStrain_bodyForce {Y ν : ℝ} (hY : Y ≠ 0) (hν : ν ≠ 1)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hσ_cd : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ σ y i j) U) (hV_cd : ContDiffOn ℝ 2 V U)
    (hequil : ∀ y ∈ U, tensorDiv σ y - gradient V y = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (hlap : Laplacian.laplacian (fun y ↦ planarTrace (σ y) - V y / (1 - ν)) x = 0) :
    let e : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ applyMatrix (planeStrainCompliance Y ν) (σ y)
    let e'' : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun a b c d ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ e z a b) y (EuclideanSpace.single c (1 : ℝ))) x
        (EuclideanSpace.single d (1 : ℝ))
    ∀ i j k l : Fin 2, saintVenantCompatibility e'' i j k l = 0 := by
  intro e e''
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hσ00 := hσ_cd 0 0; have hσ11 := hσ_cd 1 1; have hσ01 := hσ_cd 0 1
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  have hlap_exp :
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₀) x e₀ +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₁) x e₁) +
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₀) x e₀ +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₁) x e₁) -
      (1 / (1 - ν)) *
        (fderiv ℝ (fun y ↦ fderiv ℝ V y e₀) x e₀ + fderiv ℝ (fun y ↦ fderiv ℝ V y e₁) x e₁) =
        0 := by
    have hs_cd := (contDiffOn_const (c := (1 : ℝ)).mul hσ00).sub
      (contDiffOn_const (c := (-1 : ℝ)).mul hσ11)
    have hf := (contDiffOn_const (c := (1 : ℝ)).mul hs_cd).sub
      (contDiffOn_const (c := 1 / (1 - ν)).mul hV_cd)
    rw [show (fun y ↦ planarTrace (σ y) - V y / (1 - ν)) =
        fun y ↦ 1 * (1 * σ y 0 0 - (-1 : ℝ) * σ y 1 1) - (1 / (1 - ν)) * V y from
        funext fun y ↦ by rw [planarTrace_apply]; ring,
      laplacian_apply_fin2 (hf.contDiffAt (hU.mem_nhds hx)),
      partial2_linear_sub hU hs_cd hV_cd 1 (1 / (1 - ν)) hx e₀ e₀,
      partial2_linear_sub hU hs_cd hV_cd 1 (1 / (1 - ν)) hx e₁ e₁,
      partial2_linear_sub hU hσ00 hσ11 1 (-1) hx e₀ e₀,
      partial2_linear_sub hU hσ00 hσ11 1 (-1) hx e₁ e₁] at hlap
    linarith
  have heq_sum :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₀) x e₀ +
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₁) x e₁ +
      2 * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 1) y e₀) x e₁ =
      fderiv ℝ (fun y ↦ fderiv ℝ V y e₀) x e₀ + fderiv ℝ (fun y ↦ fderiv ℝ V y e₁) x e₁ := by
    have heq0 : (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₀ +
        fderiv ℝ (fun z ↦ σ z 0 1) y e₁) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ V y e₀ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hequil y hy)
      simp only [PiLp.sub_apply, PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two,
        gradient_apply_eq_fderiv_2] at h0
      exact sub_eq_zero.mp h0
    have heq1 : (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 1) y e₀ +
        fderiv ℝ (fun z ↦ σ z 1 1) y e₁) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ V y e₁ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hequil y hy)
      have hsym : (fun z ↦ σ z 1 0) =ᶠ[𝓝 y] fun z ↦ σ z 0 1 :=
        Filter.Eventually.mono (hU.mem_nhds hy) fun z hz ↦ (hσ_symm z hz).apply 0 1
      simp only [PiLp.sub_apply, PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two,
        gradient_apply_eq_fderiv_2] at h1
      rw [hsym.fderiv_eq] at h1; exact sub_eq_zero.mp h1
    have hV0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L e₀) heq0.fderiv_eq
    have hV1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L e₁) heq1.fderiv_eq
    rw [fderiv_fun_add (differentiableAt_partial1 hU hσ00 hx e₀)
      (differentiableAt_partial1 hU hσ01 hx e₁), add_apply] at hV0
    rw [fderiv_fun_add (differentiableAt_partial1 hU hσ01 hx e₀)
      (differentiableAt_partial1 hU hσ11 hx e₁), add_apply] at hV1
    linarith [hV0, hV1, partial2_comm hU hσ01 hx e₁ e₀]
  have hcomp_eq :
      (1 - ν) * (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₁) x e₁ +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₀) x e₀) -
        ν * (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₀) x e₀ +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₁) x e₁) -
        2 * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 1) y e₀) x e₁ = 0 := by
    have hmul := congrArg (fun t ↦ (1 - ν) * t) hlap_exp; rw [mul_zero] at hmul
    have hsimp : (1 - ν) * ((1 / (1 - ν)) * (fderiv ℝ (fun y ↦ fderiv ℝ V y e₀) x e₀ +
        fderiv ℝ (fun y ↦ fderiv ℝ V y e₁) x e₁)) =
        fderiv ℝ (fun y ↦ fderiv ℝ V y e₀) x e₀ + fderiv ℝ (fun y ↦ fderiv ℝ V y e₁) x e₁ := by
      field_simp [h1ν]
    linarith [hmul, hsimp, heq_sum]
  have he_cd : ∀ a b, ContDiffOn ℝ 2 (fun y ↦ e y a b) U := fun a b ↦
    ((contDiffOn_const (c := (1 + ν) / Y)).mul ((hσ_cd a b).sub
      (((contDiffOn_const (c := ν)).mul (hσ00.add hσ11)).mul
        (contDiffOn_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) a b))))).congr fun y hy ↦ by
      simp only [e, applyMatrix_planeStrainCompliance Y ν (hσ_symm y hy), Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, planarTrace_apply]
  have he00 : e'' 0 0 1 1 =
      ((1 - ν ^ 2) / Y) * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₁) x e₁ -
        (ν * (1 + ν) / Y) * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₁) x e₁ :=
    (partial2_congr_nhds (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ by
      have h00 := (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).1
      change e y 0 0 = _ at h00; rw [h00]; ring) e₁ e₁).trans
      (partial2_linear_sub hU hσ00 hσ11 _ _ hx e₁ e₁)
  have he11 : e'' 1 1 0 0 =
      ((1 - ν ^ 2) / Y) * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 1 1) y e₀) x e₀ -
        (ν * (1 + ν) / Y) * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 0) y e₀) x e₀ :=
    (partial2_congr_nhds (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ by
      have h11 := (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).2.1
      change e y 1 1 = _ at h11; rw [h11]; ring) e₀ e₀).trans
      (partial2_linear_sub hU hσ11 hσ00 _ _ hx e₀ e₀)
  have he01 : e'' 0 1 0 1 =
      ((1 + ν) / Y) * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z 0 1) y e₀) x e₁ :=
    (partial2_congr_nhds (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦
      (applyMatrix_planeStrainCompliance_apply Y ν (hσ_symm y hy)).2.2) e₀ e₁).trans
      (partial2_const_mul hU hσ01 _ hx e₀ e₁)
  have he0011 : saintVenantCompatibility e'' 0 0 1 1 = 0 := by
    rw [saintVenantCompatibility_def, he00, he11, he01]
    have hmul := congrArg (fun t ↦ ((1 + ν) / Y) * t) hcomp_eq
    rw [mul_zero] at hmul; rw [← hmul]; field_simp [hY]; ring
  have he_sym_mat : ∀ a b c d : Fin 2, e'' a b c d = e'' b a c d := fun a b c d ↦
    partial2_congr_nhds (Filter.Eventually.mono (hU.mem_nhds hx) fun y _ ↦ (applyMatrix_isSymm
      (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).1 (σ y)).apply b a) _ _
  have he_sym_der : ∀ a b c d : Fin 2, e'' a b c d = e'' a b d c := fun a b c d ↦
    partial2_comm hU (he_cd a b) hx (EuclideanSpace.single c 1) (EuclideanSpace.single d 1)
  rw [saintVenantCompatibility_def] at he0011
  have fin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by omega
  intro i j k l
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    rcases fin2 k with rfl | rfl <;> rcases fin2 l with rfl | rfl <;>
    simp only [saintVenantCompatibility_def] <;>
    linarith [he0011, he_sym_mat 1 0 0 0, he_sym_mat 1 0 0 1, he_sym_mat 1 0 1 0,
      he_sym_mat 1 0 1 1, he_sym_der 0 0 1 0, he_sym_der 0 1 1 0, he_sym_der 1 0 1 0,
      he_sym_der 1 1 1 0]

end BodyForceEulerLagrange

/-! ### 3. Boundary-Corrected Orthogonality and Body-Force Planar Trace Principle -/

section BodyForceTracePrinciple

private lemma contDiffOn_toEuclideanLin_gradient_2
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) (hσ : IsRegularStressOn σ W) (hψ : ContDiffOn ℝ 2 ψ W) :
    ContDiffOn ℝ 1 (fun y ↦ (σ y).toEuclideanLin (gradient ψ y)) W := by
  have hσ' := (isRegularStressOn_iff.mp hσ).2; have hgrad := contDiffOn_gradient_2 hW hψ
  have hpi : ContDiffOn ℝ 1 (fun y (i : Fin 2) ↦ ((σ y).toEuclideanLin (gradient ψ y)) i) W :=
    contDiffOn_pi.mpr fun i ↦ by
      rw [show (fun y ↦ ((σ y).toEuclideanLin (gradient ψ y)) i) =
          fun y ↦ ∑ j : Fin 2, σ y i j * gradient ψ y j from funext fun y ↦ by
        change ((σ y).mulVec (WithLp.ofLp (gradient ψ y))) i = _
        simp [Matrix.mulVec, dotProduct]]
      exact ContDiffOn.sum fun j _ ↦
        (hσ' i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hgrad)
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn hpi

private lemma continuousOn_stressTraction_2
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W)
    (hσ : IsRegularStressOn σ W) : ContinuousOn (stressTraction σ Ω) (frontier Ω) := by
  have hfr := hΩ.frontier_subset.trans hΩW; have hσc := (isRegularStressOn_iff.mp hσ).2
  have hn := hΩ.continuousOn_boundaryOutwardUnitNormal (by norm_num)
  have hpi : ContinuousOn (fun x (i : Fin 2) ↦ stressTraction σ Ω x i) (frontier Ω) :=
    continuousOn_pi.mpr fun i ↦ by
      rw [show (fun x ↦ stressTraction σ Ω x i) = fun x ↦
          σ x i 0 * boundaryOutwardUnitNormal Ω x 0 +
            σ x i 1 * boundaryOutwardUnitNormal Ω x 1 from
        funext fun x ↦ by simp only [stressTraction_apply, Fin.sum_univ_two]]
      exact (((hσc i 0).continuousOn.mono hfr).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp_continuousOn hn)).add
        (((hσc i 1).continuousOn.mono hfr).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp_continuousOn hn))
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous
    |>.comp_continuousOn hpi

private lemma continuousOn_divVec_of_contDiffOn
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W) :
    ContinuousOn (divVec F) W := by
  have hfd : ContinuousOn (fderiv ℝ F) W := (hF.continuousOn_fderivWithin hW.uniqueDiffOn
    (by simp)).congr fun x hx ↦ (fderivWithin_of_isOpen hW hx).symm
  have hc : ∀ i : Fin 2, ContinuousOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single i 1) i) W :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hfd)
  have hproj : ∀ (i : Fin 2) {x}, x ∈ W → fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) =
      (fderiv ℝ F x (EuclideanSpace.single i 1)) i := fun i x hx ↦ congrArg (fun L ↦
    L (EuclideanSpace.single i 1)) ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
      i).hasFDerivAt.comp _
      ((hF.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)).hasFDerivAt).fderiv
  exact ((hc 0).add (hc 1)).congr fun x hx ↦ by
    rw [divVec_eq_sum_single ((hF.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)),
      Fin.sum_univ_two, hproj 0 hx, hproj 1 hx]; rfl

private lemma integrable_surfaceMeasure_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsCompactSmoothDomain Ω)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContinuousOn f (frontier Ω)) :
    Integrable f (surfaceMeasure Ω) := by
  have hres : (surfaceMeasure Ω).restrict (frontier Ω) = surfaceMeasure Ω :=
    Measure.restrict_eq_self_of_ae_mem (ae_surfaceMeasure_frontier Ω)
  have hfin : surfaceMeasure Ω (frontier Ω) ≠ ⊤ := ((measure_mono (Set.subset_univ _)).trans_lt
    (hΩ.surfaceMeasure_interior ▸ surfaceMeasure_lt_top (by norm_num)
      hΩ.isSmoothBoundedDomain_interior)).ne
  obtain ⟨C, hC⟩ := ((hΩ.isCompact.of_isClosed_subset isClosed_frontier
    hΩ.frontier_subset).image_of_continuousOn hf.norm).bddAbove
  have hint := Measure.integrableOn_of_bounded hfin
    (by rw [← hres]; exact hf.aestronglyMeasurable isClosed_frontier.measurableSet)
    ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr
      (ae_of_all _ fun x hx ↦ hC ⟨x, hx, rfl⟩))
  rwa [IntegrableOn, hres] at hint

private lemma divVec_toEuclideanLin_gradient_eq
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsOpen W) (hσ : IsRegularStressOn σ W) (hη_symm : ∀ y ∈ W, (η y).IsSymm)
    (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ y ∈ W,
      η y 0 0 = fderiv ℝ (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single 1 1)) y
        (EuclideanSpace.single 1 1) ∧
      η y 1 1 = fderiv ℝ (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single 0 1)) y
        (EuclideanSpace.single 0 1) ∧
      η y 0 1 = -fderiv ℝ (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single 1 1)) y
        (EuclideanSpace.single 0 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    divVec (fun y ↦ (σ y).toEuclideanLin (gradient ψ y)) x =
      ⟪tensorDiv σ x, gradient ψ x⟫_ℝ + planarTrace (σ x) * planarTrace (η x) - ⟪σ x, η x⟫_ℝ := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (σ y).toEuclideanLin (gradient ψ y)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hF_diff := ((contDiffOn_toEuclideanLin_gradient_2 hW hσ hψ).differentiableOn
    (by simp)).differentiableAt (hW.mem_nhds hx)
  have d_σ := fun a b ↦ hσ.differentiableAt_entry hW hx a b
  have d_g0 := differentiableAt_partial1 hW hψ hx e₀
  have d_g1 := differentiableAt_partial1 hW hψ hx e₁
  have hF_comp : ∀ i : Fin 2, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ σ y i 0) x (EuclideanSpace.single i 1) * fderiv ℝ ψ x e₀ +
        σ x i 0 * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e₀) x (EuclideanSpace.single i 1) +
      (fderiv ℝ (fun y ↦ σ y i 1) x (EuclideanSpace.single i 1) * fderiv ℝ ψ x e₁ +
        σ x i 1 * fderiv ℝ (fun y ↦ fderiv ℝ ψ y e₁) x (EuclideanSpace.single i 1)) := fun i ↦ by
    have heq : (fun y ↦ F y i) =
        fun y ↦ σ y i 0 * fderiv ℝ ψ y e₀ + σ y i 1 * fderiv ℝ ψ y e₁ := by
      ext y; change ((σ y).mulVec (WithLp.ofLp (gradient ψ y))) i = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gradient_apply_eq_fderiv_2]; rfl
    have hm0 : DifferentiableAt ℝ (fun y ↦ σ y i 0 * fderiv ℝ ψ y e₀) x := (d_σ i 0).mul d_g0
    have hm1 : DifferentiableAt ℝ (fun y ↦ σ y i 1 * fderiv ℝ ψ y e₁) x := (d_σ i 1).mul d_g1
    rw [heq, fderiv_fun_add hm0 hm1, fderiv_fun_mul (d_σ i 0) d_g0,
      fderiv_fun_mul (d_σ i 1) d_g1]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hσs := (isRegularStressOn_iff.mp hσ).1
  have h10_ev : (fun y ↦ σ y 1 0) =ᶠ[𝓝 x] fun y ↦ σ y 0 1 :=
    Filter.Eventually.mono (hW.mem_nhds hx) fun y hy ↦ (hσs y hy).apply 0 1
  have hcomm := partial2_comm hW hψ hx e₁ e₀
  rcases hη_airy x hx with ⟨hη00, hη11, hη01⟩
  change divVec F x = _
  rw [divVec_eq_sum_single hF_diff, Fin.sum_univ_two, hF_comp 0, hF_comp 1, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
    tensorDiv_apply, tensorDiv_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    gradient_apply_eq_fderiv_2, gradient_apply_eq_fderiv_2, planarTrace_apply, planarTrace_apply,
    frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L e₀) h10_ev.fderiv_eq,
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L e₁) h10_ev.fderiv_eq,
    (hσs x hx).apply 0 1, (hη_symm x hx).apply 0 1, hη00, hη11, hη01, hcomm]
  ring

private lemma divVec_smul_gradient_eq {V ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hV : ContDiffOn ℝ 1 V W) (hψ : ContDiffOn ℝ 2 ψ W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) :
    divVec (fun y ↦ V y • gradient ψ y) x =
      ⟪gradient V x, gradient ψ x⟫_ℝ +
        V x * (fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
            (EuclideanSpace.single 1 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
            (EuclideanSpace.single 0 1)) := by
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ V y • gradient ψ y
  have hH_diff : DifferentiableAt ℝ H x :=
    ((hV.smul (contDiffOn_gradient_2 hW hψ)).differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds hx)
  have dV := (hV.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
  have hH_comp : ∀ i : Fin 2, fderiv ℝ (fun y ↦ H y i) x (EuclideanSpace.single i 1) =
      fderiv ℝ V x (EuclideanSpace.single i 1) * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
        V x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := fun i ↦ by
    have heq : (fun y ↦ H y i) = fun y ↦ V y * fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
      ext y; simp only [H, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv_2]
    rw [heq, fderiv_fun_mul dV (differentiableAt_partial1 hW hψ hx _)]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  change divVec H x = _
  rw [divVec_eq_sum_single hH_diff, Fin.sum_univ_two, hH_comp 0, hH_comp 1, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
    gradient_apply_eq_fderiv_2, gradient_apply_eq_fderiv_2,
    gradient_apply_eq_fderiv_2, gradient_apply_eq_fderiv_2]
  ring

/-- **Body-Force Trace Pairing Boundary Identity**: for a compatible equilibrium stress
`σ_star ∈ \mathcal{Q}_b` with conservative body force `b = -∇V` and any residual stress
`η ∈ \mathcal{Q}_R` generated by a `C²` Airy potential `ψ`,
`∫_Ω (\bar{\sigma}^* - V/(1-\nu)) \bar{\eta} \, dA = (1/(1-\nu)) ∫_{∂Ω} ⟨∇ψ, τ - V n⟩ \, dσ`. -/
theorem bodyForce_trace_pairing_eq_boundary {Y ν : ℝ}
    (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0) (hν : ν ≠ 1)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {b τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContDiffOn ℝ 1 V W) (hb : ∀ x ∈ Ω, b x = -gradient V x)
    {σ_star η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsBodyForceStress σ_star Ω W b τ)
    (hcompat : IsCompatibleStrain
      (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ_star x)) W)
    (hη : IsResidualStress η Ω W)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ W,
      η x 0 0 = fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) ∧
      η x 1 1 = fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) ∧
      η x 0 1 = -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 0 1)) :
    ∫ x in Ω, (planarTrace (σ_star x) - V x / (1 - ν)) * planarTrace (η x) =
      (1 / (1 - ν)) *
        ∫ x, ⟪gradient ψ x, τ x - V x • boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
  rcases isBodyForceStress_iff.mp hσ_star with ⟨hσ_t, hσ_d⟩
  rcases isTractionAdmissible_iff.mp hσ_t with ⟨hσ_r, hσ_f⟩
  rcases isResidualStress_iff.mp hη with ⟨hη_r, _, _⟩
  have hη_symm := (isRegularStressOn_iff.mp hη_r).1
  have hσ_symm := (isRegularStressOn_iff.mp hσ_r).1
  have hi_inn := integrableOn_of_cont hΩ hΩW (hσ_r.continuousOn.inner hη_r.continuousOn)
  have hi_tr := integrableOn_of_cont hΩ hΩW
    ((continuousOn_planarTrace hσ_r.continuousOn).mul
      (continuousOn_planarTrace hη_r.continuousOn))
  have hcomp0 := complianceBilin_eq_zero_of_isCompatibleStrain (by norm_num) hΩ hW hΩW hcompat hη
  have hinner_eq :
      ∫ x in Ω, ⟪σ_star x, η x⟫_ℝ = ν * ∫ x in Ω, planarTrace (σ_star x) * planarTrace (η x) := by
    have hcongr : (∫ x in Ω, ⟪applyMatrix (planeStrainCompliance Y ν) (σ_star x), η x⟫_ℝ) =
        ∫ x in Ω, ((1 + ν) / Y) * (⟪σ_star x, η x⟫_ℝ -
          ν * (planarTrace (σ_star x) * planarTrace (η x))) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
        rw [applyMatrix_planeStrainCompliance Y ν (hσ_symm x (hΩW hx)), frobenius_inner_smul_left,
          RCLike.conj_to_real, inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real,
          frobenius_inner_one_left, ← planarTrace_def]; ring
    rw [complianceBilin_def, hcongr, integral_const_mul] at hcomp0
    rw [integral_sub] at hcomp0
    · rw [integral_const_mul] at hcomp0
      linarith [(mul_eq_zero.mp hcomp0).resolve_left (div_ne_zero h1 hY)]
    · exact hi_inn
    · exact hi_tr.const_mul ν
  have hF1_cd := contDiffOn_toEuclideanLin_gradient_2 hW hσ_r hψ
  have hF2_cd : ContDiffOn ℝ 1 (fun y ↦ V y • gradient ψ y) W :=
    hV.smul (contDiffOn_gradient_2 hW hψ)
  have hgg1 := gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ hW hΩW hF1_cd
  have hgg2 := gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ hW hΩW hF2_cd
  have hfr := hΩ.frontier_subset.trans hΩW
  have hgrad_fr := (contDiffOn_gradient_2 hW hψ).continuousOn.mono hfr
  have hi_b1 : Integrable (fun x ↦ ⟪(σ_star x).toEuclideanLin (gradient ψ x),
      boundaryOutwardUnitNormal Ω x⟫_ℝ) (surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuousOn hΩ
      (hgrad_fr.inner (continuousOn_stressTraction_2 hΩ hΩW hσ_r))).congr
      ((ae_surfaceMeasure_frontier Ω).mono fun x hx ↦ by
        dsimp only; rw [inner_toEuclideanLin_comm (hσ_symm x (hfr hx)), stressTraction_def])
  have hi_b2 : Integrable (fun x ↦ ⟪V x • gradient ψ x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure Ω) := integrable_surfaceMeasure_of_continuousOn hΩ
    (((hV.continuousOn.mono hfr).smul hgrad_fr).inner
      (hΩ.continuousOn_boundaryOutwardUnitNormal (by norm_num)))
  have hbdry_sub :
      (∫ x, ⟪(σ_star x).toEuclideanLin (gradient ψ x), boundaryOutwardUnitNormal Ω x⟫_ℝ
          ∂surfaceMeasure Ω) -
        (∫ x, ⟪V x • gradient ψ x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) =
        ∫ x, ⟪gradient ψ x, τ x - V x • boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
    rw [← integral_sub hi_b1 hi_b2]; refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [inner_toEuclideanLin_comm (hσ_symm x (hfr hx)), ← stressTraction_def, hσ_f x hx,
      real_inner_smul_left, ← real_inner_smul_right, inner_sub_right]
  have hi_Vtr := integrableOn_of_cont hΩ hΩW
    (hV.continuousOn.mul (continuousOn_planarTrace hη_r.continuousOn))
  have h1ν : 1 - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  have hdom_sub :
      (∫ x in Ω, divVec (fun y ↦ (σ_star y).toEuclideanLin (gradient ψ y)) x) -
        (∫ x in Ω, divVec (fun y ↦ V y • gradient ψ y) x) =
        (1 - ν) * ∫ x in Ω, (planarTrace (σ_star x) - V x / (1 - ν)) * planarTrace (η x) := by
    have hi_d1 := integrableOn_of_cont hΩ hΩW (continuousOn_divVec_of_contDiffOn hW hF1_cd)
    have hi_d2 := integrableOn_of_cont hΩ hΩW (continuousOn_divVec_of_contDiffOn hW hF2_cd)
    have hdiff_eq : (∫ x in Ω, (divVec (fun y ↦ (σ_star y).toEuclideanLin (gradient ψ y)) x -
        divVec (fun y ↦ V y • gradient ψ y) x)) = ∫ x in Ω,
        ((planarTrace (σ_star x) * planarTrace (η x) - ⟪σ_star x, η x⟫_ℝ) -
          V x * planarTrace (η x)) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
        rw [divVec_toEuclideanLin_gradient_eq hW hσ_r hη_symm hψ hη_airy (hΩW hx),
          divVec_smul_gradient_eq hW hV hψ (hΩW hx)]
        rcases hη_airy x (hΩW hx) with ⟨h00, h11, _⟩
        have hgradV : tensorDiv σ_star x = gradient V x := by
          have h0 := hσ_d x hx; rw [hb x hx] at h0; exact sub_eq_zero.mp h0
        rw [hgradV, planarTrace_apply (η x), h00, h11]; ring
    have hcon_rhs : (∫ x in Ω, (planarTrace (σ_star x) - V x / (1 - ν)) * planarTrace (η x)) =
        ∫ x in Ω, (planarTrace (σ_star x) * planarTrace (η x) -
          (1 / (1 - ν)) * (V x * planarTrace (η x))) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ by field_simp [h1ν]
    rw [(integral_sub hi_d1 hi_d2).symm, hdiff_eq, integral_sub]
    · rw [integral_sub]
      · rw [hinner_eq, hcon_rhs, integral_sub, integral_const_mul]
        · field_simp [h1ν]
        · exact hi_tr
        · exact hi_Vtr.const_mul (1 / (1 - ν))
      · exact hi_tr
      · exact hi_inn
    · exact hi_tr.sub hi_inn
    · exact hi_Vtr
  have hmain : (1 - ν) * ∫ x in Ω, (planarTrace (σ_star x) - V x / (1 - ν)) * planarTrace (η x) =
      ∫ x, ⟪gradient ψ x, τ x - V x • boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := by
    linarith [hgg1, hgg2, hbdry_sub, hdom_sub]
  have hdiv := congrArg (fun t ↦ (1 / (1 - ν)) * t) hmain
  rwa [← mul_assoc, one_div_mul_cancel h1ν, one_mul] at hdiv

/-- **Componentwise Boundary Decomposition**: when `frontier Ω` is covered by measurable pairwise
disjoint components `Γ r` on which `∇ψ` takes constant vector values `c r`, the body-force trace
pairing factors into `∑ r, ⟪c r, ∫_{Γ r} (τ - V n) dσ⟫`. -/
theorem bodyForce_trace_pairing_eq_sum_boundary {Y ν : ℝ}
    (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0) (hν : ν ≠ 1)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {b τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContDiffOn ℝ 1 V W) (hb : ∀ x ∈ Ω, b x = -gradient V x)
    {σ_star η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsBodyForceStress σ_star Ω W b τ)
    (hcompat : IsCompatibleStrain
      (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ_star x)) W)
    (hη : IsResidualStress η Ω W)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ W,
      η x 0 0 = fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) ∧
      η x 1 1 = fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) ∧
      η x 0 1 = -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 0 1))
    {ι : Type*} [Fintype ι] (Γ : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hΓ_meas : ∀ r, MeasurableSet (Γ r)) (hΓ_disj : ∀ r s, r ≠ s → Disjoint (Γ r) (Γ s))
    (hΓ_cov : frontier Ω ⊆ ⋃ r, Γ r) (c : ι → EuclideanSpace ℝ (Fin 2))
    (hψ_const : ∀ r, ∀ x ∈ Γ r ∩ frontier Ω, gradient ψ x = c r) :
    ∫ x in Ω, (planarTrace (σ_star x) - V x / (1 - ν)) * planarTrace (η x) =
      (1 / (1 - ν)) *
        ∑ r : ι, ⟪c r, ∫ x in Γ r, (τ x - V x • boundaryOutwardUnitNormal Ω x)
          ∂surfaceMeasure Ω⟫_ℝ := by
  rw [bodyForce_trace_pairing_eq_boundary hY h1 hν hΩ hW hΩW hV hb hσ_star hcompat hη hψ hη_airy]
  congr 1
  rcases isBodyForceStress_iff.mp hσ_star with ⟨hσ_t, _⟩
  rcases isTractionAdmissible_iff.mp hσ_t with ⟨hσ_r, hσ_f⟩
  have hfr := hΩ.frontier_subset.trans hΩW
  have hg₀_cont : ContinuousOn
      (fun x ↦ stressTraction σ_star Ω x - V x • boundaryOutwardUnitNormal Ω x) (frontier Ω) :=
    (continuousOn_stressTraction_2 hΩ hΩW hσ_r).sub
      ((hV.continuousOn.mono hfr).smul (hΩ.continuousOn_boundaryOutwardUnitNormal (by norm_num)))
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ τ x - V x • boundaryOutwardUnitNormal Ω x
  have hg_ae : (fun x ↦ stressTraction σ_star Ω x - V x • boundaryOutwardUnitNormal Ω x)
      =ᵐ[surfaceMeasure Ω] g := by
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx; simp only [g, hσ_f x hx]
  have hg_int := (integrable_surfaceMeasure_of_continuousOn hΩ hg₀_cont).congr hg_ae
  have hpair_int : Integrable (fun x ↦ ⟪gradient ψ x, g x⟫_ℝ) (surfaceMeasure Ω) :=
    (integrable_surfaceMeasure_of_continuousOn hΩ
      (((contDiffOn_gradient_2 hW hψ).continuousOn.mono hfr).inner hg₀_cont)).congr
      (hg_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hres_cov : (surfaceMeasure Ω).restrict (⋃ r ∈ Finset.univ, Γ r) = surfaceMeasure Ω :=
    Measure.restrict_eq_self_of_ae_mem ((ae_surfaceMeasure_frontier Ω).mono fun x hx ↦ by
      simpa [Set.mem_iUnion] using hΓ_cov hx)
  rw [show (∫ x, ⟪gradient ψ x, g x⟫_ℝ ∂surfaceMeasure Ω) =
      ∑ r : ι, ∫ x in Γ r, ⟪gradient ψ x, g x⟫_ℝ ∂surfaceMeasure Ω from by
    conv_lhs => rw [← hres_cov]
    exact integral_biUnion_finset Finset.univ (fun r _ ↦ hΓ_meas r)
      (fun r _ s _ hrs ↦ hΓ_disj r s hrs) (fun _ _ ↦ hpair_int.integrableOn)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_congr_ae (by
    filter_upwards [ae_restrict_mem (hΓ_meas r),
      ae_restrict_of_ae (ae_surfaceMeasure_frontier Ω)] with x hxΓ hxfr
    rw [hψ_const r x ⟨hxΓ, hxfr⟩]), integral_inner hg_int.integrableOn (c r)]

/-- **Airy Residual Trace-Norm Identity**: for any regular residual stress `η ∈ \mathcal{Q}_R`
admitting a `C²` Airy stress potential `ψ` on `W`, `traceEnergy Ω η = ∫_Ω ‖η‖² dA`. -/
theorem traceEnergy_eq_frobenius_norm_sq_of_airyPotential
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    {η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hη : IsResidualStress η Ω W)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W)
    (hη_airy : ∀ x ∈ W,
      η x 0 0 = fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) ∧
      η x 1 1 = fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) ∧
      η x 0 1 = -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 0 1)) :
    traceEnergy Ω η = ∫ x in Ω, ‖η x‖ ^ 2 := by
  rcases isResidualStress_iff.mp hη with ⟨hη_r, hη_f, hη_d⟩
  have hη_symm := (isRegularStressOn_iff.mp hη_r).1
  have hgg := gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ hW hΩW
    (contDiffOn_toEuclideanLin_gradient_2 hW hη_r hψ)
  have hbdry0 : ∫ x, ⟪(η x).toEuclideanLin (gradient ψ x), boundaryOutwardUnitNormal Ω x⟫_ℝ
      ∂surfaceMeasure Ω = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    simp [inner_toEuclideanLin_comm (hη_symm x (hΩW (hΩ.frontier_subset hx))),
      ← stressTraction_def, hη_f x hx]
  have hdom : (∫ x in Ω, divVec (fun y ↦ (η y).toEuclideanLin (gradient ψ y)) x) =
      ∫ x in Ω, (planarTrace (η x) ^ 2 - ‖η x‖ ^ 2) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ by
      rw [divVec_toEuclideanLin_gradient_eq hW hη_r hη_symm hψ hη_airy (hΩW hx),
        hη_d x hx, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]; ring
  rw [hbdry0, hdom, integral_sub] at hgg
  · rw [← traceEnergy_def] at hgg; linarith
  · exact integrableOn_of_cont hΩ hΩW ((continuousOn_planarTrace hη_r.continuousOn).pow 2)
  · exact integrableOn_of_cont hΩ hΩW (hη_r.continuousOn.norm.pow 2)

/-- Quadratic expansion of `bodyForceTraceEnergy` for regular stress perturbations. -/
theorem bodyForceTraceEnergy_add (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W) (hV : ContinuousOn V W)
    {σ η : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ : IsRegularStressOn σ W) (hη : IsRegularStressOn η W) :
    bodyForceTraceEnergy ν V Ω (fun x ↦ σ x + η x) =
      bodyForceTraceEnergy ν V Ω σ +
        2 * (∫ x in Ω, (planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x)) +
        traceEnergy Ω η := by
  have htrσ := continuousOn_planarTrace hσ.continuousOn
  have htrη := continuousOn_planarTrace hη.continuousOn
  have hi1 := integrableOn_of_cont hΩ hΩW ((htrσ.sub (hV.div_const (1 - ν))).pow 2)
  have hi12 := integrableOn_of_cont hΩ hΩW
    ((continuousOn_const (c := (2 : ℝ))).mul ((htrσ.sub (hV.div_const (1 - ν))).mul htrη))
  have hi2 := integrableOn_of_cont hΩ hΩW (htrη.pow 2)
  have hcongr : (∫ x in Ω, (planarTrace (σ x + η x) - V x / (1 - ν)) ^ 2) =
      ∫ x in Ω, ((planarTrace (σ x) - V x / (1 - ν)) ^ 2 +
        2 * ((planarTrace (σ x) - V x / (1 - ν)) * planarTrace (η x)) +
        planarTrace (η x) ^ 2) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ by rw [planarTrace_add]; ring
  rw [bodyForceTraceEnergy_def, hcongr, integral_add]
  · rw [integral_add, integral_const_mul, bodyForceTraceEnergy_def, traceEnergy_def]
    · exact hi1
    · exact hi12
  · exact hi1.add hi12
  · exact hi2

/-- **Body-Force Trace Principle (Orthogonal Pairing Form)**: whenever `σ_star` and `σ` lie in
`\mathcal{Q}_b` and the trace pairing with `σ - σ_star` vanishes, `σ_star` achieves no larger
`bodyForceTraceEnergy` than `σ`. -/
theorem bodyForceTracePrinciple_of_pairing_zero {ν : ℝ}
    {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {b τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W) (hV : ContinuousOn V W)
    {σ_star σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsBodyForceStress σ_star Ω W b τ) (hσ : IsBodyForceStress σ Ω W b τ)
    (hpair :
      ∫ x in Ω, (planarTrace (σ_star x) - V x / (1 - ν)) * planarTrace (σ x - σ_star x) = 0) :
    bodyForceTraceEnergy ν V Ω σ_star ≤ bodyForceTraceEnergy ν V Ω σ := by
  have hexp := bodyForceTraceEnergy_add ν hΩ hΩW hV
    (isTractionAdmissible_iff.mp (isBodyForceStress_iff.mp hσ_star).1).1
    (isResidualStress_iff.mp (isResidualStress_sub_of_bodyForce hW hΩW hσ hσ_star)).1
  rw [show (fun x ↦ σ_star x + (σ x - σ_star x)) = σ from funext fun x ↦ add_sub_cancel _ _,
    hpair, mul_zero, add_zero] at hexp
  have hnn : 0 ≤ traceEnergy Ω (fun x ↦ σ x - σ_star x) :=
    traceEnergy_def Ω _ ▸ setIntegral_nonneg hΩ.isClosed.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

/-- **Simply-Connected Body-Force Trace Principle (`ManuscriptArXiv.tex:1353`)**: if
`σ_star ∈ \mathcal{Q}_b` has compatible plane-strain field `C⁻¹ σ_star` and `σ - σ_star` admits
a `C²` Airy potential `ψ` with `∇ψ = 0` on `frontier Ω`, then `σ_star` minimizes
`bodyForceTraceEnergy` at `σ`. -/
theorem bodyForceTracePrinciple_of_gradient_eq_zero {Y ν : ℝ}
    (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0) (hν : ν ≠ 1)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {b τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContDiffOn ℝ 1 V W) (hb : ∀ x ∈ Ω, b x = -gradient V x)
    {σ_star σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsBodyForceStress σ_star Ω W b τ)
    (hcompat : IsCompatibleStrain
      (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ_star x)) W)
    (hσ : IsBodyForceStress σ Ω W b τ)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W)
    (hψ_airy : ∀ x ∈ W,
      (σ x - σ_star x) 0 0 =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) ∧
      (σ x - σ_star x) 1 1 =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
          (EuclideanSpace.single 0 1) ∧
      (σ x - σ_star x) 0 1 =
        -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 0 1))
    (hψ_grad : ∀ x ∈ frontier Ω, gradient ψ x = 0) :
    bodyForceTraceEnergy ν V Ω σ_star ≤ bodyForceTraceEnergy ν V Ω σ := by
  have hbdry := bodyForce_trace_pairing_eq_boundary hY h1 hν hΩ hW hΩW hV hb hσ_star hcompat
    (isResidualStress_sub_of_bodyForce hW hΩW hσ hσ_star) hψ hψ_airy
  have hb0 :
      ∫ x, ⟪gradient ψ x, τ x - V x • boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx; simp [hψ_grad x hx]
  rw [hb0, mul_zero] at hbdry
  exact bodyForceTracePrinciple_of_pairing_zero hΩ hW hΩW hV.continuousOn hσ_star hσ hbdry

/-- **Multiply-Connected Body-Force Trace Principle (Corrected Condition)**: when `frontier Ω` is
covered by pairwise disjoint measurable components `Γ r` on which `∇ψ` equals constants `c r` and
the corrected net force `∫_{Γ r} (τ - V n) dσ = 0` vanishes on every component, `σ_star` minimizes
`bodyForceTraceEnergy` at `σ`. -/
theorem bodyForceTracePrinciple_of_piecewise_const_gradient {Y ν : ℝ}
    (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0) (hν : ν ≠ 1)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {b τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hW : IsOpen W) (hΩW : Ω ⊆ W)
    (hV : ContDiffOn ℝ 1 V W) (hb : ∀ x ∈ Ω, b x = -gradient V x)
    {σ_star σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσ_star : IsBodyForceStress σ_star Ω W b τ)
    (hcompat : IsCompatibleStrain
      (fun x ↦ applyMatrix (planeStrainCompliance Y ν) (σ_star x)) W)
    (hσ : IsBodyForceStress σ Ω W b τ)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ W)
    (hψ_airy : ∀ x ∈ W,
      (σ x - σ_star x) 0 0 =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) ∧
      (σ x - σ_star x) 1 1 =
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
          (EuclideanSpace.single 0 1) ∧
      (σ x - σ_star x) 0 1 =
        -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 0 1))
    {ι : Type*} [Finite ι] (Γ : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hΓ_meas : ∀ r, MeasurableSet (Γ r)) (hΓ_disj : ∀ r s, r ≠ s → Disjoint (Γ r) (Γ s))
    (hΓ_cov : frontier Ω ⊆ ⋃ r, Γ r) (c : ι → EuclideanSpace ℝ (Fin 2))
    (hψ_const : ∀ r, ∀ x ∈ Γ r ∩ frontier Ω, gradient ψ x = c r)
    (hnet : ∀ r, ∫ x in Γ r, (τ x - V x • boundaryOutwardUnitNormal Ω x) ∂surfaceMeasure Ω = 0) :
    bodyForceTraceEnergy ν V Ω σ_star ≤ bodyForceTraceEnergy ν V Ω σ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbdry := bodyForce_trace_pairing_eq_sum_boundary hY h1 hν hΩ hW hΩW hV hb hσ_star hcompat
    (isResidualStress_sub_of_bodyForce hW hΩW hσ hσ_star) hψ hψ_airy Γ hΓ_meas hΓ_disj hΓ_cov c
    hψ_const
  rw [Finset.sum_eq_zero (fun r _ ↦ by rw [hnet r, inner_zero_right]), mul_zero] at hbdry
  exact bodyForceTracePrinciple_of_pairing_zero hΩ hW hΩW hV.continuousOn hσ_star hσ hbdry

end BodyForceTracePrinciple

/-! ### 4. Reduced Galerkin Body-Force Trace Formulation (`homob`, `thatb`) -/

section ReducedBodyForceGalerkin

/-- Reduced Galerkin body-force trace functional `\hat{\mathcal{T}}_b(a₁, …, a_N)`
(`ManuscriptArXiv.tex:1373`, Eq. `\ref{thatb}`). -/
def reducedBodyForceTraceEnergy {N : ℕ} (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (a : Fin N → ℝ) : ℝ :=
  bodyForceTraceEnergy ν V Ω (fun x ↦ σ_p x + ∑ j : Fin N, a j • φ j x)

/-- Definitional unfolding of `reducedBodyForceTraceEnergy`. -/
theorem reducedBodyForceTraceEnergy_def {N : ℕ} (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin N → ℝ) :
    reducedBodyForceTraceEnergy ν V Ω σ_p φ a =
      bodyForceTraceEnergy ν V Ω (fun x ↦ σ_p x + ∑ j : Fin N, a j • φ j x) := by rfl

private lemma planarTrace_finset_sum {N : ℕ} (s : Finset (Fin N))
    (c : Fin N → ℝ) (M : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    planarTrace (∑ j ∈ s, c j • M j) = ∑ j ∈ s, c j * planarTrace (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, planarTrace_add, planarTrace_smul, ih, Finset.sum_insert ha]

private lemma continuousOn_finset_sum_fun {N : ℕ} (s : Finset (Fin N))
    {f : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ j ∈ s, ContinuousOn (f j) W) : ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum_fun {N : ℕ} (s : Finset (Fin N))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ j ∈ s, IntegrableOn (f j) Ω) : IntegrableOn (fun x ↦ ∑ j ∈ s, f j x) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_fun {N : ℕ} (s : Finset (Fin N))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ j ∈ s, IntegrableOn (f j) Ω) :
    ∫ x in Ω, (∑ j ∈ s, f j x) = ∑ j ∈ s, ∫ x in Ω, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma finset_sum_erase_split {N : ℕ} (i : Fin N) (a : Fin N → ℝ) (t : ℝ) (g : Fin N → ℝ) :
    (∑ j : Fin N, Function.update a i t j * g j) =
      (∑ j ∈ Finset.univ.erase i, a j * g j) + t * g i := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Function.update a i t j * g j)
    (Finset.mem_univ i), Function.update_self, add_comm]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Expanded integral formula for `reducedBodyForceTraceEnergy` (`ManuscriptArXiv.tex:1373`,
Eq. `\ref{thatb}`). -/
theorem reducedBodyForceTraceEnergy_eq {N : ℕ} (ν : ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin N → ℝ) :
    reducedBodyForceTraceEnergy ν V Ω σ_p φ a =
      ∫ x in Ω,
        (planarTrace (σ_p x) + ∑ j : Fin N, a j * planarTrace (φ j x) - V x / (1 - ν)) ^ 2 := by
  rw [reducedBodyForceTraceEnergy_def, bodyForceTraceEnergy_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [planarTrace_add, planarTrace_finset_sum]

/-- Partial derivative of `reducedBodyForceTraceEnergy` with respect to coordinate `a i`. -/
theorem hasDerivAt_reducedBodyForceTraceEnergy_update {N : ℕ} (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W) (hV : ContinuousOn V W)
    {σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσp : ContinuousOn σ_p W) (hφ : ∀ j : Fin N, ContinuousOn (φ j) W)
    (a : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ reducedBodyForceTraceEnergy ν V Ω σ_p φ (Function.update a i t))
      (2 * ∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, a j * planarTrace (φ j x) -
        V x / (1 - ν)) * planarTrace (φ i x)) (a i) := by
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    planarTrace (σ_p x) + (∑ j ∈ Finset.univ.erase i, a j * planarTrace (φ j x)) - V x / (1 - ν)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ planarTrace (φ i x)
  have htrφ := fun j ↦ continuousOn_planarTrace (hφ j)
  have hr_cont : ContinuousOn r W :=
    ((continuousOn_planarTrace hσp).add (continuousOn_finset_sum_fun (Finset.univ.erase i)
      fun j _ ↦ continuousOn_const.mul (htrφ j))).sub (hV.div_const (1 - ν))
  have hr2 := integrableOn_of_cont hΩ hΩW (hr_cont.pow 2)
  have hrg := integrableOn_of_cont hΩ hΩW
    ((continuousOn_const (c := (2 : ℝ))).mul (hr_cont.mul (htrφ i)))
  have hg2 := integrableOn_of_cont hΩ hΩW ((htrφ i).pow 2)
  let c0 := ∫ x in Ω, r x ^ 2; let c1 := ∫ x in Ω, 2 * (r x * g x); let c2 := ∫ x in Ω, g x ^ 2
  have hpoly : (fun t ↦ reducedBodyForceTraceEnergy ν V Ω σ_p φ (Function.update a i t)) =
      fun t ↦ c0 + t * c1 + t ^ 2 * c2 := by
    funext t
    have hcongr : (∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, Function.update a i t j *
          planarTrace (φ j x) - V x / (1 - ν)) ^ 2) =
        ∫ x in Ω, (r x ^ 2 + t * (2 * (r x * g x)) + t ^ 2 * g x ^ 2) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ by
        rw [finset_sum_erase_split i a t (fun j ↦ planarTrace (φ j _))]; dsimp only [r, g]; ring
    rw [reducedBodyForceTraceEnergy_eq, hcongr, integral_add]
    · rw [integral_add, integral_const_mul t, integral_const_mul (t ^ 2)]
      · exact hr2
      · exact hrg.const_mul t
    · exact hr2.add (hrg.const_mul t)
    · exact hg2.const_mul (t ^ 2)
  have hval : 0 + 1 * c1 + ((2 : ℕ) : ℝ) * (a i) ^ (2 - 1) * c2 =
      2 * ∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, a j * planarTrace (φ j x) -
        V x / (1 - ν)) * planarTrace (φ i x) := by
    have hcon : (∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, a j * planarTrace (φ j x) -
          V x / (1 - ν)) * planarTrace (φ i x)) = ∫ x in Ω, (r x * g x + a i * g x ^ 2) :=
      setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j * planarTrace (φ j _))
          (Finset.mem_univ i)]; dsimp only [r, g]; ring
    rw [hcon, integral_add, integral_const_mul]
    · dsimp only [c1, c2]; rw [integral_const_mul]; simp; ring
    · exact integrableOn_of_cont hΩ hΩW (hr_cont.mul (htrφ i))
    · exact hg2.const_mul (a i)
  rw [hpoly, ← hval]
  exact ((hasDerivAt_const (a i) c0).add ((hasDerivAt_id (a i)).mul_const c1)).add
    ((hasDerivAt_pow 2 (a i)).mul_const c2)

/-- **Body-Force Galerkin Normal Equations** (`ManuscriptArXiv.tex:821, 1377`, Eq. `\ref{homob}`):
for `L²(Ω)`-orthonormal planar trace basis functions `\bar{φ}_j`, stationarity of
`reducedBodyForceTraceEnergy` forces `a_i = -∫_Ω (\bar{\sigma}_p - V/(1-\nu)) \bar{φ}_i dA`. -/
theorem bodyForce_galerkin_normal_eq {N : ℕ} (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W) (hV : ContinuousOn V W)
    {σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσp : ContinuousOn σ_p W) (hφ : ∀ j : Fin N, ContinuousOn (φ j) W)
    (horth : ∀ i j : Fin N,
      ∫ x in Ω, planarTrace (φ i x) * planarTrace (φ j x) = if i = j then 1 else 0)
    (a : Fin N → ℝ)
    (hstat : ∀ i : Fin N,
      HasDerivAt
        (fun t : ℝ ↦ reducedBodyForceTraceEnergy ν V Ω σ_p φ (Function.update a i t)) 0 (a i)) :
    ∀ i : Fin N,
      a i = -(∫ x in Ω, (planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ i x)) := by
  intro i
  have h0 : ∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, a j * planarTrace (φ j x) -
        V x / (1 - ν)) * planarTrace (φ i x) = 0 := by
    linarith [(hasDerivAt_reducedBodyForceTraceEnergy_update ν hΩ hΩW hV hσp hφ a i).unique
      (hstat i)]
  have htrφ := fun j ↦ continuousOn_planarTrace (hφ j)
  have hi_p := integrableOn_of_cont hΩ hΩW
    (((continuousOn_planarTrace hσp).sub (hV.div_const (1 - ν))).mul (htrφ i))
  have hi_j : ∀ j : Fin N,
      IntegrableOn (fun x ↦ a j * (planarTrace (φ j x) * planarTrace (φ i x))) Ω := fun j ↦
    integrableOn_of_cont hΩ hΩW (continuousOn_const.mul ((htrφ j).mul (htrφ i)))
  have hcongr : (∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, a j * planarTrace (φ j x) -
        V x / (1 - ν)) * planarTrace (φ i x)) =
      ∫ x in Ω, ((planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ i x) +
        ∑ j : Fin N, a j * (planarTrace (φ j x) * planarTrace (φ i x))) :=
    setIntegral_congr_fun hΩ.isClosed.measurableSet fun _ _ ↦ by
      simp only [sub_mul, add_mul, Finset.sum_mul, mul_assoc]; ring
  rw [hcongr] at h0
  rw [integral_add, setIntegral_finset_sum_fun Finset.univ fun j _ ↦ hi_j j] at h0
  · have hsum_ai : (∑ j : Fin N, ∫ x in Ω, a j * (planarTrace (φ j x) * planarTrace (φ i x))) =
        a i := by rw [Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, horth j i]]; simp
    linarith [h0, hsum_ai]
  · exact hi_p
  · exact integrableOn_finset_sum_fun Finset.univ fun j _ ↦ hi_j j

/-- **Global Optimality Characterization for Reduced Galerkin Coefficients**
(`ManuscriptArXiv.tex:821, 1377`, Eq. `\ref{homob}`): under `L²(Ω)`-orthonormality of `\bar{φ}_j`,
`a` globally minimizes `reducedBodyForceTraceEnergy` iff
`a_i = -∫_Ω (\bar{\sigma}_p - V/(1-\nu)) \bar{φ}_i dA` for all `i`. -/
theorem reducedBodyForceTraceEnergy_min_iff {N : ℕ} (ν : ℝ)
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsCompactSmoothDomain Ω) (hΩW : Ω ⊆ W) (hV : ContinuousOn V W)
    {σ_p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hσp : ContinuousOn σ_p W) (hφ : ∀ j : Fin N, ContinuousOn (φ j) W)
    (horth : ∀ i j : Fin N,
      ∫ x in Ω, planarTrace (φ i x) * planarTrace (φ j x) = if i = j then 1 else 0)
    (a : Fin N → ℝ) :
    (∀ b : Fin N → ℝ,
        reducedBodyForceTraceEnergy ν V Ω σ_p φ a ≤
          reducedBodyForceTraceEnergy ν V Ω σ_p φ b) ↔
      ∀ i : Fin N,
        a i = -(∫ x in Ω, (planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ i x)) := by
  let c : Fin N → ℝ := fun i ↦
    ∫ x in Ω, (planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ i x)
  let a_star : Fin N → ℝ := fun i ↦ -(c i)
  have htrσ := continuousOn_planarTrace hσp; have htrφ := fun j ↦ continuousOn_planarTrace (hφ j)
  have hi_base := integrableOn_of_cont hΩ hΩW ((htrσ.sub (hV.div_const (1 - ν))).pow 2)
  have hexp : ∀ b : Fin N → ℝ,
      reducedBodyForceTraceEnergy ν V Ω σ_p φ b =
        (bodyForceTraceEnergy ν V Ω σ_p - ∑ i : Fin N, c i ^ 2) +
          ∑ i : Fin N, (b i - a_star i) ^ 2 := fun b ↦ by
    have hi_cross : ∀ j : Fin N, IntegrableOn (fun x ↦ (2 * b j) *
        ((planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ j x))) Ω := fun j ↦
      integrableOn_of_cont hΩ hΩW
        (continuousOn_const.mul ((htrσ.sub (hV.div_const (1 - ν))).mul (htrφ j)))
    have hi_pair : ∀ j k : Fin N, IntegrableOn (fun x ↦
        (b j * b k) * (planarTrace (φ j x) * planarTrace (φ k x))) Ω := fun j k ↦
      integrableOn_of_cont hΩ hΩW (continuousOn_const.mul ((htrφ j).mul (htrφ k)))
    have hcongr : (∫ x in Ω, (planarTrace (σ_p x) + ∑ j : Fin N, b j * planarTrace (φ j x) -
          V x / (1 - ν)) ^ 2) = ∫ x in Ω, ((planarTrace (σ_p x) - V x / (1 - ν)) ^ 2 +
          (∑ j : Fin N, (2 * b j) * ((planarTrace (σ_p x) - V x / (1 - ν)) *
            planarTrace (φ j x))) + ∑ j : Fin N, ∑ k : Fin N,
            (b j * b k) * (planarTrace (φ j x) * planarTrace (φ k x))) := by
      refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x _ ↦ ?_
      have hsq : (∑ j : Fin N, b j * planarTrace (φ j x)) ^ 2 = ∑ j : Fin N, ∑ k : Fin N,
          (b j * b k) * (planarTrace (φ j x) * planarTrace (φ k x)) := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hlin : 2 * (planarTrace (σ_p x) - V x / (1 - ν)) *
          (∑ j : Fin N, b j * planarTrace (φ j x)) = ∑ j : Fin N, (2 * b j) *
            ((planarTrace (σ_p x) - V x / (1 - ν)) * planarTrace (φ j x)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [show (planarTrace (σ_p x) + ∑ j : Fin N, b j * planarTrace (φ j x) -
            V x / (1 - ν)) ^ 2 = (planarTrace (σ_p x) - V x / (1 - ν)) ^ 2 +
          2 * (planarTrace (σ_p x) - V x / (1 - ν)) * (∑ j : Fin N, b j * planarTrace (φ j x)) +
          (∑ j : Fin N, b j * planarTrace (φ j x)) ^ 2 by ring, hsq, hlin]
    rw [reducedBodyForceTraceEnergy_eq, hcongr, integral_add]
    · rw [integral_add, setIntegral_finset_sum_fun Finset.univ fun j _ ↦ hi_cross j,
        setIntegral_finset_sum_fun Finset.univ fun j _ ↦
          integrableOn_finset_sum_fun Finset.univ fun k _ ↦ hi_pair j k]
      · have hcross_eq : (∑ j : Fin N, ∫ x in Ω, (2 * b j) * ((planarTrace (σ_p x) -
            V x / (1 - ν)) * planarTrace (φ j x))) = ∑ j : Fin N, 2 * b j * c j :=
          Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        have hquad_eq : (∑ j : Fin N, ∫ x in Ω, ∑ k : Fin N,
            (b j * b k) * (planarTrace (φ j x) * planarTrace (φ k x))) = ∑ j : Fin N, b j ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [setIntegral_finset_sum_fun Finset.univ fun k _ ↦ hi_pair j k,
              Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, horth j k]]; simp [sq]
        have hsq_sum : (∑ i : Fin N, (b i - a_star i) ^ 2) =
            (∑ i : Fin N, b i ^ 2) + (∑ i : Fin N, 2 * b i * c i) + ∑ i : Fin N, c i ^ 2 := by
          simp only [a_star, sub_neg_eq_add, add_sq, Finset.sum_add_distrib]
        rw [hcross_eq, hquad_eq, ← bodyForceTraceEnergy_def]; linarith
      · exact hi_base
      · exact integrableOn_finset_sum_fun Finset.univ fun j _ ↦ hi_cross j
    · exact hi_base.add (integrableOn_finset_sum_fun Finset.univ fun j _ ↦ hi_cross j)
    · exact integrableOn_finset_sum_fun Finset.univ fun j _ ↦
        integrableOn_finset_sum_fun Finset.univ fun k _ ↦ hi_pair j k
  refine ⟨fun hmin i ↦ ?_, fun ha b ↦ ?_⟩
  · have hle := hmin a_star
    rw [hexp a, hexp a_star, show ∑ j : Fin N, (a_star j - a_star j) ^ 2 = 0 by simp] at hle
    have hsum_eq : ∑ j : Fin N, (a j - a_star j) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp hsum_eq i (Finset.mem_univ i)))
  · rw [hexp a, hexp b, funext ha, show ∑ j : Fin N, (a_star j - a_star j) ^ 2 = 0 by simp]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (b j - a_star j)]

end ReducedBodyForceGalerkin

end Papers.arxiv_2304_13251
