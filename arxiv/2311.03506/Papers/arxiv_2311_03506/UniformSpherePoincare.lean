module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2311_03506.IsotropyAndSphere

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2311_03506.GammaBounds
import Papers.arxiv_2311_03506.SphericalCup
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Poincaré-Type Inequalities on the Uniform Sphere `S^{2n-1}`

This module formalizes the uniform spherical distribution application in Section 5 of Bobkov and
Volzone (`arXiv:2311.03506`):

* `sphereAmbientMeasure`, `isRotationallyInvariant_sphereAmbientMeasure`, and
  `sphereAmbientMeasure_secondCoord_sq`: the uniform probability measure `σ_{2n-1}` on
  `S^{2n-1} ⊂ ℝⁿ × ℝⁿ`, its rotational invariance under `U_t`, and orthogonal isotropy along the
  first coordinate;
* `sphereFirstMarginalDensity`, `sphereFirstMarginalMeasure`, and `sphereAmbientMeasure_map_fst`:
  explicit density `(Γ(n) / (π^{n/2} Γ(n/2))) (1 - ‖u‖²)^{n/2 - 1}` of the first marginal `π`
  of `σ_{2n-1}` on the open unit ball `‖u‖ < 1` (Eq. `\eqref{marginaldistrsphere}`);
* `poincare_uniformSphere` and `poincare_uniformSphere_lip_le`: Corollary 5.2
  (`\label{corpoincineqsphere}`, Eq. `\eqref{poincineqsphere}`) and the concentration bound
  `π² / (8n)` for `1`-Lipschitz functions (`main.tex` line 938).

## Main declarations

* `Papers.arxiv_2311_03506.sphereAmbientMeasure`
* `Papers.arxiv_2311_03506.sphereFirstMarginalDensity`
* `Papers.arxiv_2311_03506.sphereFirstMarginalMeasure`
* `Papers.arxiv_2311_03506.sphereAmbientMeasure_map_fst`
* `Papers.arxiv_2311_03506.poincare_uniformSphere`
* `Papers.arxiv_2311_03506.poincare_uniformSphere_lip_le`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`, Section 5):
  - Eq. `\eqref{isotropicfunctsphere}` (`sphereAmbientMeasure_secondCoord_sq`)
  - Eq. `\eqref{marginaldistrsphere}` (`sphereFirstMarginalDensity`,
    `sphereFirstMarginalMeasure`, `sphereAmbientMeasure_map_fst`)
  - Corollary `\ref{corpoincineqsphere}`, Eq. `\eqref{poincineqsphere}`
    (`poincare_uniformSphere`, `poincare_uniformSphere_lip_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-! ### Uniform distribution on `S^{2n-1}` and Corollary 5.2 (Section 5) -/

private def toWithLpHomeomorph (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₜ
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  let e := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  { toEquiv := e.symm.toEquiv
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap }

/-- The uniform probability measure `σ_{2n-1}` on the unit sphere
`S^{2n-1} = {(x, y) ∈ ℝⁿ × ℝⁿ : ‖x‖² + ‖y‖² = 1}`, embedded into `ℝⁿ × ℝⁿ`. -/
def sphereAmbientMeasure (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.uniformSphereMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))).map
    (fun θ : Metric.sphere
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 ↦
      WithLp.ofLp
        (θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))

instance instIsProbabilityMeasureSphereAmbientMeasure {n : ℕ} [NeZero n] :
    IsProbabilityMeasure (sphereAmbientMeasure n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single (0 : Fin n) 1, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp (0 : Fin n)) h
    simp at h0
  have : Nontrivial
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
    (WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).toEquiv.nontrivial
  have hmeas : Measurable
      (fun θ : Metric.sphere
          (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 ↦
        WithLp.ofLp
          (θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :=
    ((toWithLpHomeomorph n).symm.continuous.comp continuous_subtype_val).measurable
  refine ⟨?_⟩
  rw [sphereAmbientMeasure, Measure.map_apply hmeas MeasurableSet.univ]
  exact measure_univ

/-- `σ_{2n-1}` is rotationally invariant under `U_t` (`t ∈ ℝ`) on `ℝⁿ × ℝⁿ`. -/
theorem isRotationallyInvariant_sphereAmbientMeasure (n : ℕ) :
    IsRotationallyInvariant (sphereAmbientMeasure n) := by
  intro t
  have hmeas_emb : Measurable
      (fun θ : Metric.sphere
          (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 ↦
        WithLp.ofLp
          (θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :=
    ((toWithLpHomeomorph n).symm.continuous.comp continuous_subtype_val).measurable
  have hmeas_rot : Measurable (sphericalRotation n t) :=
    (linearEquivHomeomorph (sphericalRotation n t)).measurable
  let e := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  let fLie : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toLinearEquiv := e.trans ((sphericalRotation n t).trans e.symm)
      norm_map' := fun x ↦ by
        have hsq : ‖(e.trans ((sphericalRotation n t).trans e.symm)) x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          exact sphericalRotation_norm_sq n t (WithLp.ofLp x)
        nlinarith [norm_nonneg ((e.trans ((sphericalRotation n t).trans e.symm)) x),
          norm_nonneg x] }
  let S1 := Metric.sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1
  have hsub_meas : Measurable
      (Subtype.map (p := (· ∈ S1)) (q := (· ∈ S1)) fLie fun x hx ↦ by
        simpa [S1, mem_sphere_zero_iff_norm] using hx) :=
    (fLie.continuous.subtype_map _).measurable
  have hcomm :
      (sphericalRotation n t) ∘
        (fun θ : S1 ↦
          WithLp.ofLp
            (θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) =
      (fun θ : S1 ↦
        WithLp.ofLp
          (θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ∘
        (Subtype.map (p := (· ∈ S1)) (q := (· ∈ S1)) fLie fun x hx ↦ by
          simpa [S1, mem_sphere_zero_iff_norm] using hx) :=
    rfl
  rw [sphereAmbientMeasure, Measure.map_map hmeas_rot hmeas_emb, hcomm,
    ← Measure.map_map hmeas_emb hsub_meas, fLie.map_uniformSphereMeasure]

/-- Almost surely under `σ_{2n-1}`, `‖x‖² + ‖y‖² = 1`. -/
theorem sphereAmbientMeasure_ae_norm_sq (n : ℕ) :
    ∀ᵐ q ∂(sphereAmbientMeasure n), ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1 := by
  have hmeas_emb : Measurable
      (fun θ : Metric.sphere
          (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 ↦
        WithLp.ofLp
          (θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :=
    ((toWithLpHomeomorph n).symm.continuous.comp continuous_subtype_val).measurable
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1} :=
    measurableSet_eq_fun
      (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)).measurable measurable_const
  rw [sphereAmbientMeasure, ae_map_iff hmeas_emb.aemeasurable hset]
  refine Eventually.of_forall fun θ ↦ ?_
  have h1 : ‖(θ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 1 := by
    simp [mem_sphere_zero_iff_norm.mp θ.2]
  rw [WithLp.prod_norm_sq_eq_of_L2] at h1
  exact h1

/-- Orthogonal symmetry of `σ_{2n-1}` in the second coordinate: for any measurable vector field
`θ : ℝⁿ → ℝⁿ` with `‖θ(u)‖²` integrable,
`∬ ⟪θ(u), v⟫² dσ_{2n-1}(u, v) = (1 / n) ∬ ‖θ(u)‖² ‖v‖² dσ_{2n-1}(u, v)`. -/
theorem sphereAmbientMeasure_secondCoord_sq {n : ℕ} (hn : 0 < n)
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hθ_meas : Measurable θ)
    (hint : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖θ q.1‖ ^ 2) (sphereAmbientMeasure n)) :
    ∫ q, inner ℝ (θ q.1) q.2 ^ 2 ∂(sphereAmbientMeasure n) =
      (1 / (n : ℝ)) * ∫ q, ‖θ q.1‖ ^ 2 * ‖q.2‖ ^ 2 ∂(sphereAmbientMeasure n) := by
  have hmeas_emb : Measurable
      (fun ω : Metric.sphere
          (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1 ↦
        WithLp.ofLp
          (ω : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :=
    ((toWithLpHomeomorph n).symm.continuous.comp continuous_subtype_val).measurable
  have hinv_snd : ∀ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (sphereAmbientMeasure n).map (fun q ↦ (q.1, R q.2)) = sphereAmbientMeasure n := by
    intro R
    let RLie : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      { toLinearEquiv :=
          { toFun := fun w ↦ WithLp.toLp 2 ((WithLp.ofLp w).1, R (WithLp.ofLp w).2)
            map_add' := fun a b ↦ by dsimp; congr 1; ext <;> simp
            map_smul' := fun c a ↦ by dsimp; congr 1; ext <;> simp
            invFun := fun w ↦ WithLp.toLp 2 ((WithLp.ofLp w).1, R.symm (WithLp.ofLp w).2)
            left_inv := fun a ↦ by dsimp; congr 1; ext <;> simp
            right_inv := fun a ↦ by dsimp; congr 1; ext <;> simp }
        norm_map' := fun w ↦ by
          have hsq :
              ‖WithLp.toLp 2 ((WithLp.ofLp w).1, R (WithLp.ofLp w).2)‖ ^ 2 = ‖w‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
            simp
          change ‖WithLp.toLp 2 ((WithLp.ofLp w).1, R (WithLp.ofLp w).2)‖ = ‖w‖
          nlinarith [norm_nonneg (WithLp.toLp 2 ((WithLp.ofLp w).1, R (WithLp.ofLp w).2)),
            norm_nonneg w] }
    have hmeas_R : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (q.1, R q.2)) :=
      (continuous_fst.prodMk (R.continuous.comp continuous_snd)).measurable
    let S1 := Metric.sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1
    have hsub_meas : Measurable
        (Subtype.map (p := (· ∈ S1)) (q := (· ∈ S1)) RLie fun x hx ↦ by
          simpa [S1, mem_sphere_zero_iff_norm] using hx) :=
      (RLie.continuous.subtype_map _).measurable
    have hcomm :
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (q.1, R q.2)) ∘
          (fun ω : S1 ↦
            WithLp.ofLp
              (ω : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) =
        (fun ω : S1 ↦
          WithLp.ofLp
            (ω : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ∘
          (Subtype.map (p := (· ∈ S1)) (q := (· ∈ S1)) RLie fun x hx ↦ by
            simpa [S1, mem_sphere_zero_iff_norm] using hx) := by
      rfl
    rw [sphereAmbientMeasure, Measure.map_map hmeas_R hmeas_emb, hcomm,
      ← Measure.map_map hmeas_emb hsub_meas, RLie.map_uniformSphereMeasure]
  let signFlip : Fin n → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun i ↦
      { toLinearEquiv :=
          { toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ if j = i then -v.ofLp j else v.ofLp j)
            map_add' := fun a b ↦ by ext j; dsimp; split_ifs <;> simp [add_comm]
            map_smul' := fun c a ↦ by ext j; dsimp; split_ifs <;> simp
            invFun := fun v ↦ WithLp.toLp 2 (fun j ↦ if j = i then -v.ofLp j else v.ofLp j)
            left_inv := fun a ↦ by ext j; dsimp; split_ifs <;> simp
            right_inv := fun a ↦ by ext j; dsimp; split_ifs <;> simp }
        norm_map' := fun v ↦ by
          have hsq :
              ‖WithLp.toLp (p := 2) (fun j ↦ if j = i then -v.ofLp j else v.ofLp j)‖ ^ 2 =
                ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp
            split_ifs <;> simp [sq_abs]
          dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk]
          nlinarith [norm_nonneg (WithLp.toLp (p := 2)
            (fun j ↦ if j = i then -v.ofLp j else v.ofLp j)), norm_nonneg v] }
  let swapCoord : Fin n → Fin n →
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun i₀ i ↦
      { toLinearEquiv :=
          { toFun := fun v ↦ WithLp.toLp 2 (fun j ↦ v.ofLp (Equiv.swap i₀ i j))
            map_add' := fun a b ↦ by ext j; simp
            map_smul' := fun c a ↦ by ext j; simp
            invFun := fun v ↦ WithLp.toLp 2 (fun j ↦ v.ofLp (Equiv.swap i₀ i j))
            left_inv := fun a ↦ by ext j; simp
            right_inv := fun a ↦ by ext j; simp }
        norm_map' := fun v ↦ by
          have hsq :
              ‖WithLp.toLp (p := 2) (fun j ↦ v.ofLp (Equiv.swap i₀ i j))‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            exact Equiv.sum_comp (Equiv.swap i₀ i) (fun j ↦ ‖v.ofLp j‖ ^ 2)
          dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk]
          nlinarith [norm_nonneg (WithLp.toLp (p := 2) (fun j ↦ v.ofLp (Equiv.swap i₀ i j))),
            norm_nonneg v] }
  have hae_v_le : ∀ᵐ q ∂(sphereAmbientMeasure n), ‖q.2‖ ≤ 1 := by
    filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
    nlinarith [sq_nonneg ‖q.1‖, norm_nonneg q.2]
  have hint_coord_prod : ∀ i j : Fin n,
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j))
        (sphereAmbientMeasure n) := by
    intro i j
    have hmeas : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)) := by
      have hc : ∀ k : Fin n, Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k) :=
        fun k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k)).measurable
      exact (((hc i).comp (hθ_meas.comp measurable_fst)).mul
        ((hc i).comp measurable_snd)).mul
        (((hc j).comp (hθ_meas.comp measurable_fst)).mul ((hc j).comp measurable_snd))
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_v_le] with q hv
    have hci : |(θ q.1).ofLp i| ≤ ‖θ q.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ q.1) i
    have hcj : |(θ q.1).ofLp j| ≤ ‖θ q.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ q.1) j
    have hvi : |q.2.ofLp i| ≤ 1 :=
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q.2 i : |q.2.ofLp i| ≤ ‖q.2‖)).trans hv
    have hvj : |q.2.ofLp j| ≤ 1 :=
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q.2 j : |q.2.ofLp j| ≤ ‖q.2‖)).trans hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |(θ q.1).ofLp i| * |q.2.ofLp i| * (|(θ q.1).ofLp j| * |q.2.ofLp j|)
        ≤ (‖θ q.1‖ * 1) * (‖θ q.1‖ * 1) := by gcongr
      _ = ‖θ q.1‖ ^ 2 := by ring
  have hcross_zero : ∀ i j : Fin n, i ≠ j →
      ∫ q, ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)
        ∂(sphereAmbientMeasure n) = 0 := by
    intro i j hij
    have hmeas_R : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (q.1, signFlip i q.2)) :=
      (continuous_fst.prodMk ((signFlip i).continuous.comp continuous_snd)).measurable
    have hmap_eq :
        ∫ q, ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)
          ∂(sphereAmbientMeasure n) =
        ∫ q, ((θ q.1).ofLp i * (signFlip i q.2).ofLp i) *
          ((θ q.1).ofLp j * (signFlip i q.2).ofLp j) ∂(sphereAmbientMeasure n) := by
      have h1 :
          ∫ q, ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)
            ∂((sphereAmbientMeasure n).map (fun q ↦ (q.1, signFlip i q.2))) =
          ∫ q, ((θ q.1).ofLp i * (signFlip i q.2).ofLp i) *
            ((θ q.1).ofLp j * (signFlip i q.2).ofLp j) ∂(sphereAmbientMeasure n) := by
        refine integral_map hmeas_R.aemeasurable ?_
        rw [hinv_snd (signFlip i)]
        exact (hint_coord_prod i j).aestronglyMeasurable
      rwa [hinv_snd (signFlip i)] at h1
    have hneg_integrand :
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((θ q.1).ofLp i * (signFlip i q.2).ofLp i) *
            ((θ q.1).ofLp j * (signFlip i q.2).ofLp j)) =
        fun q ↦ -(((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)) := by
      ext q
      simp [signFlip, hij.symm]
    rw [hneg_integrand, integral_neg] at hmap_eq
    linarith
  let i₀ : Fin n := ⟨0, hn⟩
  have hdiag_eq : ∀ i : Fin n,
      ∫ q, ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp i * q.2.ofLp i)
        ∂(sphereAmbientMeasure n) =
      ∫ q, ((θ q.1).ofLp i) ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) := by
    intro i
    have hmeas_R : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (q.1, swapCoord i₀ i q.2)) :=
      (continuous_fst.prodMk ((swapCoord i₀ i).continuous.comp continuous_snd)).measurable
    have h1 :
        ∫ q, ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp i * q.2.ofLp i)
          ∂((sphereAmbientMeasure n).map (fun q ↦ (q.1, swapCoord i₀ i q.2))) =
        ∫ q, ((θ q.1).ofLp i * (swapCoord i₀ i q.2).ofLp i) *
          ((θ q.1).ofLp i * (swapCoord i₀ i q.2).ofLp i) ∂(sphereAmbientMeasure n) := by
      refine integral_map hmeas_R.aemeasurable ?_
      rw [hinv_snd (swapCoord i₀ i)]
      exact (hint_coord_prod i i).aestronglyMeasurable
    rw [hinv_snd (swapCoord i₀ i)] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp only [swapCoord, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Equiv.swap_apply_right]
    ring
  have hinner_expand : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      inner ℝ (θ q.1) q.2 ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j) := by
    intro q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_int_fn : ∀ {α : Type} (s : Finset α)
      (g : α → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ a ∈ s, Integrable (g a) (sphereAmbientMeasure n)) →
      Integrable (fun q ↦ ∑ a ∈ s, g a q) (sphereAmbientMeasure n) ∧
        ∫ q, ∑ a ∈ s, g a q ∂(sphereAmbientMeasure n) =
          ∑ a ∈ s, ∫ q, g a q ∂(sphereAmbientMeasure n) := by
    intro α s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hga := hg a (Finset.mem_insert_self a s)
      have hgs := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact hga.add hgs.1
      · simp_rw [Finset.sum_insert ha]
        rw [integral_add hga hgs.1, hgs.2]
  have hlhs_eq :
      ∫ q, inner ℝ (θ q.1) q.2 ^ 2 ∂(sphereAmbientMeasure n) =
        ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) := by
    simp_rw [hinner_expand]
    let g_ij : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i j q ↦ ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)
    have h_outer := (hsum_int_fn (α := Fin n) Finset.univ (fun i q ↦ ∑ j : Fin n, g_ij i j q)
      (fun i _ ↦ (hsum_int_fn (α := Fin n) Finset.univ (g_ij i)
        (fun j _ ↦ hint_coord_prod i j)).1)).2
    rw [h_outer]
    have hsum_single : ∀ i : Fin n,
        (∫ q, ∑ j : Fin n, ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)
          ∂(sphereAmbientMeasure n)) =
        ∫ q, ((θ q.1).ofLp i) ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) := by
      intro i
      have h_inner := (hsum_int_fn (α := Fin n) Finset.univ (g_ij i)
        (fun j _ ↦ hint_coord_prod i j)).2
      rw [h_inner,
        Finset.sum_eq_single i (fun j _ hji ↦ hcross_zero i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact hdiag_eq i
    have hint_diag : ∀ i : Fin n,
        Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ((θ q.1).ofLp i) ^ 2 * (q.2.ofLp i₀) ^ 2) (sphereAmbientMeasure n) := by
      intro i
      have h1 := hint_coord_prod i i
      have hmeas_R : Measurable
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            (q.1, swapCoord i₀ i q.2)) :=
        (continuous_fst.prodMk ((swapCoord i₀ i).continuous.comp continuous_snd)).measurable
      have h2 : Integrable
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ((θ q.1).ofLp i * (swapCoord i₀ i q.2).ofLp i) *
              ((θ q.1).ofLp i * (swapCoord i₀ i q.2).ofLp i))
          (sphereAmbientMeasure n) := by
        rw [← hinv_snd (swapCoord i₀ i)] at h1
        exact (integrable_map_measure h1.aestronglyMeasurable hmeas_R.aemeasurable).mp h1
      convert h2 using 2 with q
      simp only [swapCoord, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Equiv.swap_apply_right]
      ring
    dsimp only [g_ij]
    have hsum_eq :
        (∑ i : Fin n, ∫ q, ∑ j : Fin n,
            ((θ q.1).ofLp i * q.2.ofLp i) * ((θ q.1).ofLp j * q.2.ofLp j)
          ∂(sphereAmbientMeasure n)) =
          ∑ i : Fin n, ∫ q, ((θ q.1).ofLp i) ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) :=
      Finset.sum_congr rfl fun i _ ↦ hsum_single i
    rw [hsum_eq, ← (hsum_int_fn Finset.univ
      (fun i (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ((θ q.1).ofLp i) ^ 2 * (q.2.ofLp i₀) ^ 2)
      (fun i _ ↦ hint_diag i)).2]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hint_all_k : ∀ k : Fin n,
      Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2) (sphereAmbientMeasure n) := by
    intro k
    have hmeas : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2) :=
      ((hθ_meas.comp measurable_fst).norm.pow_const 2).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable.comp
          measurable_snd).pow_const 2)
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_v_le] with q hv
    have hvk : |q.2.ofLp k| ≤ 1 :=
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q.2 k : |q.2.ofLp k| ≤ ‖q.2‖)).trans hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hvk_sq : (q.2.ofLp k) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (q.2.ofLp k), abs_nonneg (q.2.ofLp k)]
    nlinarith [sq_nonneg (‖θ q.1‖)]
  have havg_i₀ : ∀ k : Fin n,
      ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) =
        ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2 ∂(sphereAmbientMeasure n) := by
    intro k
    have hmeas_R : Measurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (q.1, swapCoord i₀ k q.2)) :=
      (continuous_fst.prodMk ((swapCoord i₀ k).continuous.comp continuous_snd)).measurable
    calc ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n)
        = ∫ q, ‖θ q.1‖ ^ 2 * ((swapCoord i₀ k q.2).ofLp k) ^ 2 ∂(sphereAmbientMeasure n) := by
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          simp [swapCoord]
      _ = ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2
            ∂((sphereAmbientMeasure n).map (fun q ↦ (q.1, swapCoord i₀ k q.2))) :=
          (integral_map
            (φ := fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              (q.1, swapCoord i₀ k q.2))
            (f := fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2)
            hmeas_R.aemeasurable
            (by rw [hinv_snd (swapCoord i₀ k)]; exact (hint_all_k k).aestronglyMeasurable)).symm
      _ = ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2 ∂(sphereAmbientMeasure n) := by
          rw [hinv_snd (swapCoord i₀ k)]
  have hsum_v :
      (n : ℝ) * ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) =
        ∫ q, ‖θ q.1‖ ^ 2 * ‖q.2‖ ^ 2 ∂(sphereAmbientMeasure n) := by
    have h1 : (n : ℝ) * ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp i₀) ^ 2 ∂(sphereAmbientMeasure n) =
        ∑ k : Fin n, ∫ q, ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2 ∂(sphereAmbientMeasure n) := by
      simp_rw [← havg_i₀]
      simp [mul_comm]
    rw [h1, ← (hsum_int_fn Finset.univ
      (fun k (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ‖θ q.1‖ ^ 2 * (q.2.ofLp k) ^ 2)
      (fun k _ ↦ hint_all_k k)).2]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq q.2]
    simp [Real.norm_eq_abs, sq_abs]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hlhs_eq, ← hsum_v]
  field_simp [hn_ne]

/-- **Eq. `\eqref{marginaldistrsphere}`**: Density of the first marginal `π` of `σ_{2n-1}` on
`ℝⁿ`, supported on the open unit ball `‖u‖ < 1`:
`q(u) = (Γ(n) / (π^{n/2} Γ(n/2))) (1 - ‖u‖²)^{n/2 - 1}`. -/
def sphereFirstMarginalDensity (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖u‖ < 1 then
    (Real.Gamma (n : ℝ) / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
      (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1)
  else 0

private theorem measurable_sphereFirstMarginalDensity (n : ℕ) :
    Measurable (sphereFirstMarginalDensity n) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (measurable_const.mul ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const _))
    measurable_const

/-- **Eq. `\eqref{marginaldistrsphere}`**: The first marginal measure `π` of `σ_{2n-1}` on `ℝⁿ`. -/
def sphereFirstMarginalMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (sphereFirstMarginalDensity n u))

/-- **Eq. `\eqref{marginaldistrsphere}`**: For `n ≥ 1`, the first marginal `(σ_{2n-1}).map Prod.fst`
coincides with `sphereFirstMarginalMeasure n`. -/
theorem sphereAmbientMeasure_map_fst {n : ℕ} (hn : 1 ≤ n) :
    (sphereAmbientMeasure n).map Prod.fst = sphereFirstMarginalMeasure n := by
  ext s hs
  have hn_pos : 0 < n := hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let E := EuclideanSpace ℝ (Fin n)
  let W := WithLp 2 (E × E)
  have hdimE : Module.finrank ℝ E = n := by
    simp [E, finrank_euclideanSpace]
  have hdimW : Module.finrank ℝ W = 2 * n := by
    have heq := (WithLp.linearEquiv 2 ℝ (E × E)).finrank_eq
    have hprod : Module.finrank ℝ (E × E) = Module.finrank ℝ E + Module.finrank ℝ E :=
      Module.finrank_prod (R := ℝ) (M := E) (M' := E)
    rw [hprod, hdimE] at heq
    exact heq.trans (by ring)
  have : Nontrivial E := by rw [← Module.finrank_pos_iff (R := ℝ), hdimE]; exact hn_pos
  have : Nontrivial W := by rw [← Module.finrank_pos_iff (R := ℝ), hdimW]; omega
  let F : W → ℝ≥0∞ := fun w ↦
    if 0 < ‖w‖ ∧ ‖w‖ < 1 then s.indicator 1 (‖w‖⁻¹ • (WithLp.ofLp w).1) else 0
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {w : W | 0 < ‖w‖ ∧ ‖w‖ < 1} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hmap : Measurable (fun w : W ↦ ‖w‖⁻¹ • (WithLp.ofLp w).1) :=
      (measurable_norm.inv).smul
        (measurable_fst.comp (toWithLpHomeomorph n).symm.continuous.measurable)
    exact Measurable.ite hset ((measurable_one.indicator hs).comp hmap) measurable_const
  have hway1 : ∫⁻ w, F w ∂volume =
      ENNReal.ofReal (unitBallVolume (2 * n)) * ((sphereAmbientMeasure n).map Prod.fst s) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hF_meas, hdimW]
    have h_inner : ∀ r ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal (r ^ (2 * n - 1)) *
          ∫⁻ θ : Metric.sphere (0 : W) 1, F (r • (θ : W)) ∂(volume : Measure W).toSphere) =
        (if r < 1 then ENNReal.ofReal (r ^ (2 * n - 1)) *
          ∫⁻ θ : Metric.sphere (0 : W) 1, s.indicator 1 (WithLp.ofLp (θ : W)).1
            ∂(volume : Measure W).toSphere else 0) := by
      intro r (hr : 0 < r)
      have hnorm : ∀ θ : Metric.sphere (0 : W) 1, ‖r • (θ : W)‖ = r := by
        intro θ
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      split_ifs with hr1
      · congr 1
        refine lintegral_congr fun θ ↦ ?_
        simp only [F, hnorm θ, hr, hr1, and_self, ↓reduceIte]
        have hfst : (WithLp.ofLp (r • (θ : W))).1 = r • (WithLp.ofLp (θ : W)).1 := rfl
        rw [hfst, inv_smul_smul₀ hr.ne']
      · have hzero : (∫⁻ θ : Metric.sphere (0 : W) 1, F (r • (θ : W))
            ∂(volume : Measure W).toSphere) = 0 := by
          have hmeas_smul : Measurable (fun θ : Metric.sphere (0 : W) 1 ↦ r • (θ : W)) :=
            (measurable_const (a := r)).smul continuous_subtype_val.measurable
          refine (lintegral_eq_zero_iff' (hF_meas.comp hmeas_smul).aemeasurable).mpr
            (Eventually.of_forall fun θ ↦ ?_)
          have hcond : ¬ (0 < r ∧ r < 1) := fun h ↦ hr1 h.2
          simp only [Function.comp_apply, F, hnorm θ, hcond, ↓reduceIte, Pi.zero_apply]
        rw [hzero, mul_zero]
    have hswap1 :
        (∫⁻ θ : Metric.sphere (0 : W) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) * F (r • (θ : W)))
            ∂(volume : Measure W).toSphere) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (2 * n - 1)) *
            ∫⁻ θ : Metric.sphere (0 : W) 1, F (r • (θ : W)) ∂(volume : Measure W).toSphere := by
      have hmeas_pair : AEMeasurable
          (Function.uncurry fun (θ : Metric.sphere (0 : W) 1) (r : ℝ) ↦
            ENNReal.ofReal (r ^ (2 * n - 1)) * F (r • (θ : W)))
          ((volume : Measure W).toSphere.prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
        refine (((measurable_snd.pow_const _).ennreal_ofReal).mul
          (hF_meas.comp (measurable_snd.smul
            (continuous_subtype_val.measurable.comp measurable_fst)))).aemeasurable
      rw [lintegral_lintegral_swap hmeas_pair]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [lintegral_const_mul]
      exact hF_meas.comp ((measurable_const (a := r)).smul continuous_subtype_val.measurable)
    rw [hswap1, setLIntegral_congr_fun measurableSet_Ioi h_inner]
    have hsplit : {r : ℝ | r < 1} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by ext r; simp [and_comm]
    have h_ite : (∫⁻ r in Ioi (0 : ℝ),
        if r < 1 then ENNReal.ofReal (r ^ (2 * n - 1)) *
          ∫⁻ θ : Metric.sphere (0 : W) 1, s.indicator 1 (WithLp.ofLp (θ : W)).1
            ∂(volume : Measure W).toSphere else 0) =
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n - 1))) *
          ∫⁻ θ : Metric.sphere (0 : W) 1, s.indicator 1 (WithLp.ofLp (θ : W)).1
            ∂(volume : Measure W).toSphere := by
      have h1 : ∀ r : ℝ,
          (if r < 1 then ENNReal.ofReal (r ^ (2 * n - 1)) *
            ∫⁻ θ : Metric.sphere (0 : W) 1, s.indicator 1 (WithLp.ofLp (θ : W)).1
              ∂(volume : Measure W).toSphere else 0) =
          {r : ℝ | r < 1}.indicator
            (fun r ↦ ENNReal.ofReal (r ^ (2 * n - 1)) *
              ∫⁻ θ : Metric.sphere (0 : W) 1, s.indicator 1 (WithLp.ofLp (θ : W)).1
                ∂(volume : Measure W).toSphere) r := by
        intro r; simp [Set.indicator]
      simp_rw [h1]
      have hs1 : MeasurableSet {r : ℝ | r < 1} := measurableSet_Iio
      rw [lintegral_indicator hs1, Measure.restrict_restrict hs1, hsplit, lintegral_mul_const]
      exact (measurable_id.pow_const _).ennreal_ofReal
    rw [h_ite]
    have hr_int : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n - 1))) =
        ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
      have hint_ioo : IntegrableOn (fun r : ℝ ↦ r ^ (2 * n - 1)) (Ioo (0 : ℝ) 1) :=
        (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Ioo_subset_Ioc_self
      have hae_nn : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
          0 ≤ r ^ (2 * n - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r (hr : r ∈ Ioo 0 1)
        exact pow_nonneg hr.1.le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo hae_nn]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      have h2n : 2 * n - 1 + 1 = 2 * n := by omega
      rw [h2n, one_pow, zero_pow (by omega : 2 * n ≠ 0), sub_zero,
        Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      field_simp [hn_real.ne']
      ring
    have hmeas_ofLp : Measurable
        (fun θ : Metric.sphere (0 : W) 1 ↦ (WithLp.ofLp (θ : W))) :=
      ((toWithLpHomeomorph n).symm.continuous.comp continuous_subtype_val).measurable
    have hmeas_emb : Measurable
        (fun θ : Metric.sphere (0 : W) 1 ↦ (WithLp.ofLp (θ : W)).1) :=
      measurable_fst.comp hmeas_ofLp
    have hsphere_eq : (∫⁻ θ : Metric.sphere (0 : W) 1, s.indicator 1 (WithLp.ofLp (θ : W)).1
        ∂(volume : Measure W).toSphere) =
        ENNReal.ofReal ((2 * (n : ℝ)) * unitBallVolume (2 * n)) *
          ((sphereAmbientMeasure n).map Prod.fst s) := by
      have huniv_eq : (volume : Measure W).toSphere univ =
          ENNReal.ofReal ((2 * (n : ℝ)) * unitBallVolume (2 * n)) := by
        rw [TauCeti.toSphere_volume_apply_univ, hdimW]
        congr 1
        rw [unitBallVolume_of_pos (by omega : 1 ≤ 2 * n)]
        push_cast
        have hgam : Real.Gamma (2 * (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        field_simp [hn_real.ne', hgam]
      have hmap_fst : (sphereAmbientMeasure n).map Prod.fst s =
          (TauCeti.Probability.uniformSphereMeasure W)
            ((fun θ : Metric.sphere (0 : W) 1 ↦ (WithLp.ofLp (θ : W)).1) ⁻¹' s) := by
        change (Measure.map Prod.fst
          (Measure.map (fun θ : Metric.sphere (0 : W) 1 ↦ (WithLp.ofLp (θ : W)))
            (TauCeti.Probability.uniformSphereMeasure W))) s = _
        rw [Measure.map_map measurable_fst hmeas_ofLp]
        change (Measure.map (fun θ : Metric.sphere (0 : W) 1 ↦ (WithLp.ofLp (θ : W)).1)
          (TauCeti.Probability.uniformSphereMeasure W)) s = _
        exact Measure.map_apply hmeas_emb hs
      have hind_pre : ∀ θ : Metric.sphere (0 : W) 1,
          s.indicator (1 : E → ℝ≥0∞) (WithLp.ofLp (θ : W)).1 =
            ((fun θ : Metric.sphere (0 : W) 1 ↦ (WithLp.ofLp (θ : W)).1) ⁻¹' s).indicator
              (1 : Metric.sphere (0 : W) 1 → ℝ≥0∞) θ :=
        fun _ ↦ rfl
      simp_rw [hind_pre]
      rw [hmap_fst, TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
        huniv_eq, lintegral_indicator (hmeas_emb hs)]
      simp only [Pi.one_apply, setLIntegral_const, one_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (by positivity [unitBallVolume_pos (2 * n)])).ne'
        ENNReal.ofReal_ne_top, one_mul]
    rw [hr_int, hsphere_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp [hn_real.ne']
  have hway2 : ∫⁻ w, F w ∂volume =
      ENNReal.ofReal (unitBallVolume (2 * n)) * sphereFirstMarginalMeasure n s := by
    have hprod_eq : ∫⁻ w, F w ∂volume =
        ∫⁻ x : E, ∫⁻ y : E,
          (if 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1 then
            s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2))⁻¹ • x) else 0) ∂volume ∂volume := by
      have hemb_ofLp : MeasurableEmbedding (WithLp.ofLp : W → E × E) :=
        (toWithLpHomeomorph n).symm.measurableEmbedding
      have hvp : ∫⁻ w : W, F w ∂volume = ∫⁻ b : E × E, F (WithLp.toLp 2 b) ∂volume :=
        (WithLp.volume_preserving_ofLp (U := E) (V := E)).lintegral_comp_emb
          hemb_ofLp (fun p : E × E ↦ F (WithLp.toLp 2 p))
      rw [hvp, Measure.volume_eq_prod, lintegral_prod]
      · refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
        have hnorm : ‖WithLp.toLp 2 (x, y)‖ = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
          have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp (p := 2) (x, y))
          change ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 at hsq
          have hnn : 0 ≤ ‖WithLp.toLp 2 (x, y)‖ := norm_nonneg _
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2),
            Real.sqrt_nonneg (‖x‖ ^ 2 + ‖y‖ ^ 2)]
        have hpos_iff : 0 < ‖WithLp.toLp (p := 2) (x, y)‖ ∧
            ‖WithLp.toLp (p := 2) (x, y)‖ < 1 ↔
            0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1 := by
          rw [hnorm]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · by_contra! hle
              have : Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
              linarith
            · nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2),
                Real.sqrt_nonneg (‖x‖ ^ 2 + ‖y‖ ^ 2)]
          · rintro ⟨h1, h2⟩
            refine ⟨Real.sqrt_pos.mpr h1, ?_⟩
            rw [Real.sqrt_lt' zero_lt_one]
            linarith
        simp only [F, hpos_iff]
        simp only [hnorm]
      · exact (hF_meas.comp (toWithLpHomeomorph n).continuous.measurable).aemeasurable
    rw [hprod_eq]
    have hpolar_y : ∀ x : E,
        (∫⁻ y : E,
          (if 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1 then
            s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2))⁻¹ • x) else 0) ∂volume) =
        ENNReal.ofReal ((n : ℝ) * unitBallVolume n) *
          ∫⁻ ρ in Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)),
            ENNReal.ofReal (ρ ^ (n - 1)) *
              (if ‖x‖ < 1 then s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0) := by
      intro x
      let gy : E → ℝ≥0∞ := fun y ↦
        if 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1 then
          s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2))⁻¹ • x) else 0
      have hgy_meas : Measurable gy := by
        have hset : MeasurableSet {y : E | 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ ‖x‖ ^ 2 + ‖y‖ ^ 2 < 1} :=
          (measurableSet_lt measurable_const
              (measurable_const.add (measurable_norm.pow_const 2))).inter
            (measurableSet_lt (measurable_const.add (measurable_norm.pow_const 2)) measurable_const)
        have hmap : Measurable (fun y : E ↦ (Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2))⁻¹ • x) :=
          (((measurable_const.add (measurable_norm.pow_const 2)).sqrt).inv).smul measurable_const
        exact Measurable.ite hset ((measurable_one.indicator hs).comp hmap) measurable_const
      rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hgy_meas, hdimE]
      have hareaE := sphereArea_eq_toSphere_volume_real_univ hn
      have hunivE : (volume : Measure E).toSphere univ =
          ENNReal.ofReal ((n : ℝ) * unitBallVolume n) := by
        have hfin : (volume : Measure E).toSphere univ ≠ ⊤ := by
          rw [Measure.toSphere_apply_univ, hdimE]
          exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ball_lt_top).ne
        rw [← ENNReal.ofReal_toReal hfin]
        congr 1
        exact hareaE.symm
      have h_rad_const : ∀ θ : Metric.sphere (0 : E) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * gy (r • (θ : E))) =
          ∫⁻ ρ in Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)),
            ENNReal.ofReal (ρ ^ (n - 1)) *
              (if ‖x‖ < 1 then s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0) := by
        intro θ
        have h_inner_ρ : ∀ ρ ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (ρ ^ (n - 1)) * gy (ρ • (θ : E)) =
            (Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2))).indicator
              (fun ρ ↦ ENNReal.ofReal (ρ ^ (n - 1)) *
                (if ‖x‖ < 1 then
                  s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0)) ρ := by
          intro ρ (hρ : 0 < ρ)
          have hnorm_y : ‖ρ • (θ : E)‖ = ρ := by
            rw [norm_smul, Real.norm_of_nonneg hρ.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
          by_cases hρ_lt : ρ < Real.sqrt (1 - ‖x‖ ^ 2)
          · have hx1 : ‖x‖ < 1 := by
              have hsq_pos : 0 < 1 - ‖x‖ ^ 2 := by
                by_contra! hle
                have : Real.sqrt (1 - ‖x‖ ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hle
                linarith
              nlinarith [norm_nonneg x]
            have hcond : 0 < ‖x‖ ^ 2 + ρ ^ 2 ∧ ‖x‖ ^ 2 + ρ ^ 2 < 1 := by
              refine ⟨by positivity, ?_⟩
              have h1 : ρ ^ 2 < 1 - ‖x‖ ^ 2 := by
                have hlt := (Real.lt_sqrt hρ.le).mp hρ_lt
                linarith
              linarith
            have hmem : ρ ∈ Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)) := ⟨hρ, hρ_lt⟩
            rw [indicator_of_mem hmem]
            simp [gy, hnorm_y, hcond, hx1]
          · have hnot_mem : ρ ∉ Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)) := fun h ↦ hρ_lt h.2
            rw [indicator_of_notMem hnot_mem]
            have hcond_neg : ¬ (0 < ‖x‖ ^ 2 + ρ ^ 2 ∧ ‖x‖ ^ 2 + ρ ^ 2 < 1) := by
              rintro ⟨_, hlt⟩
              apply hρ_lt
              rw [Real.lt_sqrt hρ.le]
              linarith
            simp [gy, hnorm_y, hcond_neg]
        rw [setLIntegral_congr_fun measurableSet_Ioi h_inner_ρ,
          lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (fun ρ (hρ : ρ ∈ Ioo 0 _) ↦ hρ.1)]
      simp_rw [h_rad_const]
      rw [lintegral_const, hunivE, mul_comm]
    simp_rw [hpolar_y]
    rw [lintegral_const_mul _ (by
      have hmeas_int : Measurable
          (fun p : E × ℝ ↦
            ENNReal.ofReal (p.2 ^ (n - 1)) *
              (if ‖p.1‖ < 1 then s.indicator 1 ((Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2))⁻¹ • p.1)
                else 0)) := by
        refine ((measurable_snd.pow_const _).ennreal_ofReal).mul ?_
        refine Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst)
          measurable_const) ?_ measurable_const
        exact (measurable_one.indicator hs).comp
          (((((measurable_norm.comp measurable_fst).pow_const 2).add
            (measurable_snd.pow_const 2)).sqrt.inv).smul measurable_fst)
      have hset_sub : MeasurableSet
          {p : E × ℝ | 0 < p.2 ∧ p.2 < Real.sqrt (1 - ‖p.1‖ ^ 2)} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd
            ((measurable_const.sub ((measurable_norm.comp measurable_fst).pow_const 2)).sqrt))
      have h_eq : (fun x : E ↦
          ∫⁻ ρ in Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)),
            ENNReal.ofReal (ρ ^ (n - 1)) *
              (if ‖x‖ < 1 then s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0)) =
          fun x : E ↦ ∫⁻ ρ : ℝ,
            {p : E × ℝ | 0 < p.2 ∧ p.2 < Real.sqrt (1 - ‖p.1‖ ^ 2)}.indicator
              (fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ (n - 1)) *
                (if ‖p.1‖ < 1 then s.indicator 1 ((Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2))⁻¹ • p.1)
                  else 0)) (x, ρ) ∂volume := by
        ext x
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun ρ ↦ ?_
        by_cases hρ : ρ ∈ Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2))
        · have hmem : (x, ρ) ∈ {p : E × ℝ | 0 < p.2 ∧ p.2 < Real.sqrt (1 - ‖p.1‖ ^ 2)} := hρ
          simp [indicator_of_mem hρ, indicator_of_mem hmem]
        · have hnot : (x, ρ) ∉ {p : E × ℝ | 0 < p.2 ∧ p.2 < Real.sqrt (1 - ‖p.1‖ ^ 2)} := hρ
          simp [indicator_of_notMem hρ, indicator_of_notMem hnot]
      rw [h_eq]
      exact (hmeas_int.indicator hset_sub).lintegral_prod_right')]
    have hchange : (∫⁻ x : E, ∫⁻ ρ in Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)),
        ENNReal.ofReal (ρ ^ (n - 1)) *
          (if ‖x‖ < 1 then s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0)) =
        ENNReal.ofReal (1 / (2 * (n : ℝ))) *
          ∫⁻ u : E, s.indicator 1 u *
            ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0) := by
      have h_x_step : ∀ x : E, x ≠ 0 →
          (∫⁻ ρ in Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)),
            ENNReal.ofReal (ρ ^ (n - 1)) *
              (if ‖x‖ < 1 then s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0)) =
          ∫⁻ r in Ioo (0 : ℝ) 1,
            if ‖x‖ < r then
              ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                s.indicator 1 (r⁻¹ • x)
            else 0 := by
        intro x hx0
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        by_cases hx1 : ‖x‖ < 1
        · let φ : ℝ → ℝ := fun r ↦ Real.sqrt (r ^ 2 - ‖x‖ ^ 2)
          let φ' : ℝ → ℝ := fun r ↦ r / Real.sqrt (r ^ 2 - ‖x‖ ^ 2)
          have hφ_inj : InjOn φ (Ioo ‖x‖ 1) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 : 0 ≤ r₁ ^ 2 - ‖x‖ ^ 2 := by nlinarith [hr₁.1]
            have h2 : 0 ≤ r₂ ^ 2 - ‖x‖ ^ 2 := by nlinarith [hr₂.1]
            have hsq := congrArg (fun t ↦ t ^ 2) heq
            dsimp [φ] at hsq
            rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
            nlinarith [hr₁.1, hr₂.1]
          have hφ_deriv : ∀ r ∈ Ioo ‖x‖ 1, HasDerivWithinAt φ (φ' r) (Ioo ‖x‖ 1) r := by
            intro r hr
            have hpos : r ^ 2 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [hr.1]
            have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - ‖x‖ ^ 2) (2 * r) r := by
              simpa using (hasDerivAt_pow 2 r).sub_const (‖x‖ ^ 2)
            have hsqrt := (Real.hasDerivAt_sqrt hpos).comp r hd
            have hsimp : 1 / (2 * Real.sqrt (r ^ 2 - ‖x‖ ^ 2)) * (2 * r) = φ' r := by
              dsimp [φ']; field_simp
            rw [hsimp] at hsqrt
            exact hsqrt.hasDerivWithinAt
          have hφ_image : φ '' Ioo ‖x‖ 1 = Ioo 0 (Real.sqrt (1 - ‖x‖ ^ 2)) := by
            ext ρ
            simp only [mem_image, mem_Ioo, φ]
            constructor
            · rintro ⟨r, ⟨hrx, hr1⟩, rfl⟩
              refine ⟨Real.sqrt_pos.mpr (by nlinarith), ?_⟩
              exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
            · rintro ⟨hρ0, hρ1⟩
              refine ⟨Real.sqrt (‖x‖ ^ 2 + ρ ^ 2), ⟨?_, ?_⟩, ?_⟩
              · rw [Real.lt_sqrt (norm_nonneg x)]; nlinarith
              · rw [Real.sqrt_lt' zero_lt_one]
                have hlt := (Real.lt_sqrt hρ0.le).mp hρ1
                linarith
              · rw [Real.sq_sqrt (by positivity)]; simp [Real.sqrt_sq hρ0.le]
          rw [← hφ_image,
            lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj]
          have h_ite_r : (∫⁻ r in Ioo (0 : ℝ) 1,
              if ‖x‖ < r then
                ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                  s.indicator 1 (r⁻¹ • x)
              else 0) =
              ∫⁻ r in Ioo ‖x‖ 1,
                ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                  s.indicator 1 (r⁻¹ • x) := by
            have hsub : Ioi ‖x‖ ∩ Ioo (0 : ℝ) 1 = Ioo ‖x‖ 1 := by
              ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
              exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨hx_pos.trans h.1, h.2⟩⟩⟩
            have h1 : ∀ r : ℝ,
                (if ‖x‖ < r then
                  ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                    s.indicator 1 (r⁻¹ • x)
                else 0) =
                (Ioi ‖x‖).indicator
                  (fun r ↦ ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                    s.indicator 1 (r⁻¹ • x)) r := by
              intro r; simp [Set.indicator]
            simp_rw [h1]
            rw [lintegral_indicator measurableSet_Ioi,
              Measure.restrict_restrict measurableSet_Ioi, hsub]
          rw [h_ite_r]
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          have hr_pos : 0 < r := hx_pos.trans hr.1
          have hdiff_pos : 0 < r ^ 2 - ‖x‖ ^ 2 := by nlinarith [hr.1]
          have hφ_pos : 0 < φ r := Real.sqrt_pos.mpr hdiff_pos
          have hφ'_nonneg : 0 ≤ φ' r := div_nonneg hr_pos.le hφ_pos.le
          have hsq_eq : Real.sqrt (‖x‖ ^ 2 + (φ r) ^ 2) = r := by
            dsimp [φ]
            rw [Real.sq_sqrt hdiff_pos.le, add_sub_cancel, Real.sqrt_sq hr_pos.le]
          rw [abs_of_nonneg hφ'_nonneg, hsq_eq,
            ← mul_assoc, ← ENNReal.ofReal_mul hφ'_nonneg]
          simp only [hx1, ↓reduceIte]
          congr 2
          dsimp [φ, φ']
          rw [← rpow_natCast (Real.sqrt _), Real.sqrt_eq_rpow,
            ← rpow_mul hdiff_pos.le, div_eq_mul_inv, mul_assoc,
            ← rpow_neg hdiff_pos.le, ← rpow_add hdiff_pos]
          have hexp : -(1 / 2 : ℝ) + (1 / 2 : ℝ) * ↑(n - 1) = ((n : ℝ) - 2) / 2 := by
            have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub hn, Nat.cast_one]
            rw [hn1]; ring
          rw [hexp]
        · have hempty : Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)) = ∅ := by
            have hle : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
            rw [Real.sqrt_eq_zero_of_nonpos hle, Ioo_self]
          rw [hempty, setLIntegral_empty]
          symm
          refine setLIntegral_eq_zero measurableSet_Ioo fun r hr ↦ ?_
          have hnot : ¬ (‖x‖ < r) := by linarith [hr.2]
          simp [hnot]
      have hae_x : (∫⁻ x : E, ∫⁻ ρ in Ioo (0 : ℝ) (Real.sqrt (1 - ‖x‖ ^ 2)),
          ENNReal.ofReal (ρ ^ (n - 1)) *
            (if ‖x‖ < 1 then s.indicator 1 ((Real.sqrt (‖x‖ ^ 2 + ρ ^ 2))⁻¹ • x) else 0)) =
          ∫⁻ x : E, ∫⁻ r in Ioo (0 : ℝ) 1,
            if ‖x‖ < r then
              ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                s.indicator 1 (r⁻¹ • x)
            else 0 := by
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx0
        exact h_x_step x hx0
      have h_uncurry_aemeas : AEMeasurable
          (Function.uncurry fun (x : E) (r : ℝ) ↦
            if ‖x‖ < r then
              ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                s.indicator 1 (r⁻¹ • x)
            else 0)
          ((volume : Measure E).prod ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))) := by
        exact (Measurable.ite
          (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)
          (((measurable_snd.mul ((measurable_snd.pow_const 2 |>.sub
            ((measurable_norm.comp measurable_fst).pow_const 2)).pow_const _)).ennreal_ofReal).mul
            ((measurable_one.indicator hs).comp ((measurable_snd.inv).smul measurable_fst)))
          measurable_const).aemeasurable
      rw [hae_x, lintegral_lintegral_swap h_uncurry_aemeas]
      have h_r_step : ∀ r ∈ Ioo (0 : ℝ) 1,
          (∫⁻ x : E,
            if ‖x‖ < r then
              ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
                s.indicator 1 (r⁻¹ • x)
            else 0) =
          ENNReal.ofReal (r ^ (2 * n - 1)) *
            ∫⁻ u : E, s.indicator 1 u *
              ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0) := by
        intro r hr
        have hr_pos : 0 < r := hr.1
        let g_r : E → ℝ≥0∞ := fun x ↦
          if ‖x‖ < r then
            ENNReal.ofReal (r * (r ^ 2 - ‖x‖ ^ 2) ^ (((n : ℝ) - 2) / 2)) *
              s.indicator 1 (r⁻¹ • x)
          else 0
        have hg_r_meas : Measurable g_r := by
          refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_
            measurable_const
          exact ((measurable_const.mul ((measurable_const.sub
            (measurable_norm.pow_const 2)).pow_const _)).ennreal_ofReal).mul
            ((measurable_one.indicator hs).comp (measurable_const_smul r⁻¹))
        have hmap_smul : (volume : Measure E).map (fun u : E ↦ r • u) =
            ENNReal.ofReal ((r ^ n)⁻¹) • (volume : Measure E) := by
          rw [Measure.map_addHaar_smul volume hr_pos.ne', hdimE,
            abs_of_pos (inv_pos.mpr (pow_pos hr_pos n))]
        have hmeas_smul : Measurable (fun u : E ↦ r • u) :=
          measurable_const_smul r
        have h1 : ∫⁻ x : E, g_r x ∂((volume : Measure E).map (fun u : E ↦ r • u)) =
            ∫⁻ u : E, g_r (r • u) ∂volume :=
          lintegral_map hg_r_meas hmeas_smul
        rw [hmap_smul, lintegral_smul_measure] at h1
        have h2 : (∫⁻ u : E, g_r (r • u) ∂volume) =
            ENNReal.ofReal (r ^ (n - 1)) *
              ∫⁻ u : E, s.indicator 1 u *
                ENNReal.ofReal
                  (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0) := by
          have hpoint : ∀ u : E,
              g_r (r • u) =
                ENNReal.ofReal (r ^ (n - 1)) *
                  (s.indicator 1 u *
                    ENNReal.ofReal
                      (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0)) := by
            intro u
            have hnorm_ru : ‖r • u‖ = r * ‖u‖ := by
              rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
            have hlt_iff : ‖r • u‖ < r ↔ ‖u‖ < 1 := by
              rw [hnorm_ru]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
            by_cases hu : ‖u‖ < 1
            · have hru : ‖r • u‖ < r := hlt_iff.mpr hu
              have hru' : r * ‖u‖ < r := by rwa [← hnorm_ru]
              have h1u_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
              simp only [g_r, hnorm_ru, hru', hu, ↓reduceIte, inv_smul_smul₀ hr_pos.ne']
              rw [mul_comm (ENNReal.ofReal _), mul_left_comm,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have hdiff : r ^ 2 - (r * ‖u‖) ^ 2 = r ^ 2 * (1 - ‖u‖ ^ 2) := by ring
              rw [hdiff, mul_rpow (sq_nonneg r) h1u_pos.le,
                ← rpow_natCast r 2, ← rpow_mul hr_pos.le, ← rpow_natCast r (n - 1)]
              simp only [Nat.cast_ofNat]
              have hr_pow_add : r * r ^ ((2 : ℝ) * (((n : ℝ) - 2) / 2)) =
                  r ^ ((1 : ℝ) + (2 : ℝ) * (((n : ℝ) - 2) / 2)) := by
                rw [rpow_add hr_pos, rpow_one]
              rw [← mul_assoc, hr_pow_add]
              have hexp1 : (1 : ℝ) + (2 : ℝ) * (((n : ℝ) - 2) / 2) = ((n - 1 : ℕ) : ℝ) := by
                have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  rw [Nat.cast_sub hn, Nat.cast_one]
                rw [hn1]; ring
              have hexp2 : ((n : ℝ) - 2) / 2 = (n : ℝ) / 2 - 1 := by ring
              rw [hexp1, hexp2]
            · have hru : ¬ (‖r • u‖ < r) := mt hlt_iff.mp hu
              simp [g_r, hru, hu]
          simp_rw [hpoint]
          rw [lintegral_const_mul]
          refine (measurable_one.indicator hs).mul ?_
          exact (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
            ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const _)
            measurable_const).ennreal_ofReal
        have hrn_ne : ENNReal.ofReal (r ^ n) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (pow_pos hr_pos n)).ne'
        have h3 := congrArg (fun z ↦ ENNReal.ofReal (r ^ n) * z) h1
        rw [smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos (pow_pos hr_pos n),
          ENNReal.mul_inv_cancel hrn_ne ENNReal.ofReal_ne_top, one_mul,
          h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h3
        rw [h3]
        congr 2
        rw [← pow_add]
        congr 1
        omega
      have hmeas_r_pow : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * n - 1))) :=
        (measurable_id.pow_const (2 * n - 1)).ennreal_ofReal
      rw [setLIntegral_congr_fun measurableSet_Ioo h_r_step,
        lintegral_mul_const _ hmeas_r_pow]
      congr 1
      have hint_r_ioo : IntegrableOn (fun a : ℝ ↦ a ^ (2 * n - 1)) (Ioo (0 : ℝ) 1) :=
        (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Ioo_subset_Ioc_self
      have hae_r_nonneg : ∀ᵐ a ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
          0 ≤ a ^ (2 * n - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with a (ha : a ∈ Ioo 0 1)
        exact pow_nonneg ha.1.le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r_ioo hae_r_nonneg]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      have h2n : 2 * n - 1 + 1 = 2 * n := by omega
      rw [h2n, one_pow, zero_pow (by omega : 2 * n ≠ 0), sub_zero,
        Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      field_simp [hn_real.ne']
      ring
    rw [hchange, sphereFirstMarginalMeasure, withDensity_apply _ hs, ← lintegral_indicator hs]
    have hdens_eq :
        (∫⁻ u : E, s.indicator (fun a ↦ ENNReal.ofReal (sphereFirstMarginalDensity n a)) u) =
        ENNReal.ofReal (Real.Gamma (n : ℝ) /
          (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
          ∫⁻ u : E, s.indicator 1 u *
            ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0) := by
      have hmeas_u : Measurable (fun u : E ↦
          ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0)) :=
        (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const _)
          measurable_const).ennreal_ofReal
      let g_u : E → ℝ≥0∞ := fun u ↦ s.indicator 1 u *
        ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0)
      have hg_u : Measurable g_u := (measurable_one.indicator hs).mul hmeas_u
      rw [← lintegral_const_mul _ hg_u]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [g_u]
      by_cases hus : u ∈ s
      · simp only [indicator_of_mem hus, Pi.one_apply, one_mul, sphereFirstMarginalDensity]
        by_cases hu : ‖u‖ < 1
        · simp only [hu, ↓reduceIte]
          rw [ENNReal.ofReal_mul (by positivity)]
        · simp [hu]
      · simp [indicator_of_notMem hus]
    rw [hdens_eq]
    have hcoeff_eq :
        ENNReal.ofReal ((n : ℝ) * unitBallVolume n) * ENNReal.ofReal (1 / (2 * (n : ℝ))) =
        ENNReal.ofReal (unitBallVolume (2 * n)) *
          ENNReal.ofReal (Real.Gamma (n : ℝ) /
            (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) := by
      rw [← ENNReal.ofReal_mul (by positivity [unitBallVolume_pos n]),
        ← ENNReal.ofReal_mul (by positivity [unitBallVolume_pos (2 * n)])]
      congr 1
      rw [unitBallVolume_of_pos hn, unitBallVolume_of_pos (by omega : 1 ≤ 2 * n)]
      push_cast
      have h2n_div : (2 * (n : ℝ)) / 2 = (n : ℝ) := by ring
      have hpi_split : Real.pi ^ (n : ℝ) =
          Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_add hpi_pos]
        congr 1; ring
      rw [h2n_div, hpi_split]
      have hgamma_n : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_real).ne'
      have hgamma_half : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hpi_half : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hpi_pos _).ne'
      field_simp [hn_real.ne', hgamma_n, hgamma_half, hpi_half]
    calc ENNReal.ofReal ((n : ℝ) * unitBallVolume n) *
          (ENNReal.ofReal (1 / (2 * (n : ℝ))) *
            ∫⁻ u : E, s.indicator 1 u *
              ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0))
        = (ENNReal.ofReal ((n : ℝ) * unitBallVolume n) * ENNReal.ofReal (1 / (2 * (n : ℝ)))) *
            ∫⁻ u : E, s.indicator 1 u *
              ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0) := by
          ring
      _ = (ENNReal.ofReal (unitBallVolume (2 * n)) *
            ENNReal.ofReal (Real.Gamma (n : ℝ) /
              (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)))) *
            ∫⁻ u : E, s.indicator 1 u *
              ENNReal.ofReal (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0) := by
          rw [hcoeff_eq]
      _ = ENNReal.ofReal (unitBallVolume (2 * n)) *
            (ENNReal.ofReal (Real.Gamma (n : ℝ) /
              (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
              ∫⁻ u : E, s.indicator 1 u *
                ENNReal.ofReal
                  (if ‖u‖ < 1 then (1 - ‖u‖ ^ 2) ^ ((n : ℝ) / 2 - 1) else 0)) := by ring
  have hvol_ne_zero : ENNReal.ofReal (unitBallVolume (2 * n)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (unitBallVolume_pos (2 * n))).ne'
  have hcombined := hway1.symm.trans hway2
  exact (ENNReal.mul_right_inj hvol_ne_zero ENNReal.ofReal_ne_top).mp hcombined

/-- **Corollary 5.2 (`\label{corpoincineqsphere}`, Eq. `\eqref{poincineqsphere}`)**:
For any `n ≥ 1` and any `C¹` function `f : ℝⁿ → ℝ`,
`∫_{S^{2n-1}} |f(x) - f(y)|² dσ_{2n-1}(x, y) ≤`
`(π² / (4n)) ∫_{‖u‖ < 1} ‖∇f(u)‖² (1 - ‖u‖²) dπ(u)`. -/
theorem poincare_uniformSphere {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ q, |f q.1 - f q.2| ^ 2 ∂(sphereAmbientMeasure n) ≤
      (Real.pi ^ 2 / (4 * (n : ℝ))) *
        ∫ u, ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2) ∂(sphereFirstMarginalMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : 0 < n := hn
  have hfin_pi : IsFiniteMeasure (sphereFirstMarginalMeasure n) := by
    rw [← sphereAmbientMeasure_map_fst hn]
    infer_instance
  have hrot := pisier_rotationallyInvariant_sq_ineq
    (isRotationallyInvariant_sphereAmbientMeasure n) hf
  have hae_v : ∀ᵐ q ∂(sphereAmbientMeasure n), ‖q.2‖ ≤ 1 := by
    filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
    nlinarith [sq_nonneg ‖q.1‖, norm_nonneg q.2]
  have hcomp_f : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall _ _
  obtain ⟨Cg, hCg⟩ := hcomp_f.exists_bound_of_continuousOn
    (hf.gradient_right (m := 0) le_rfl).continuous.continuousOn
  have hae_u : ∀ᵐ q ∂(sphereAmbientMeasure n),
      q.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg ‖q.2‖, norm_nonneg q.1]
  have hint_grad : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f q.1‖ ^ 2) (sphereAmbientMeasure n) := by
    refine (integrable_const ((max Cg 0) ^ 2)).mono'
      (((hf.gradient_right (m := 0) le_rfl).continuous.comp continuous_fst).norm.pow 2
        |>.aestronglyMeasurable) ?_
    filter_upwards [hae_u] with q hu
    have h1 := hCg q.1 hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (gradient f q.1), le_max_left Cg 0, le_max_right Cg 0]
  have hint_rhs : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (gradient f q.1) q.2 ^ 2) (sphereAmbientMeasure n) := by
    refine hint_grad.mono'
      ((((hf.gradient_right (m := 0) le_rfl).continuous.comp continuous_fst).inner
        continuous_snd).pow 2 |>.aestronglyMeasurable) ?_
    filter_upwards [hae_v] with q hv
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm (gradient f q.1) q.2
    have hcs2 : inner ℝ (gradient f q.1) q.2 ^ 2 ≤ ‖gradient f q.1‖ ^ 2 * ‖q.2‖ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (inner ℝ (gradient f q.1) q.2), norm_nonneg (gradient f q.1),
        norm_nonneg q.2]
    have hv2 : ‖q.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2]
    nlinarith [sq_nonneg ‖gradient f q.1‖, hv2]
  have h1 := (hrot hint_rhs).2
  have hsymm_lhs :
      ∫ q, |f q.1 - f q.2| ^ 2 ∂(sphereAmbientMeasure n) =
        ∫ q, |f q.2 - f q.1| ^ 2 ∂(sphereAmbientMeasure n) := by
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [abs_sub_comm]
  rw [hsymm_lhs]
  refine h1.trans (le_of_eq ?_)
  rw [sphereAmbientMeasure_secondCoord_sq hn_pos
    (hf.gradient_right (m := 0) le_rfl).continuous.measurable hint_grad]
  have hsub_v :
      ∫ q, ‖gradient f q.1‖ ^ 2 * ‖q.2‖ ^ 2 ∂(sphereAmbientMeasure n) =
        ∫ q, ‖gradient f q.1‖ ^ 2 * (1 - ‖q.1‖ ^ 2) ∂(sphereAmbientMeasure n) := by
    refine integral_congr_ae ?_
    filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
    have hv : ‖q.2‖ ^ 2 = 1 - ‖q.1‖ ^ 2 := by linarith
    rw [hv]
  rw [hsub_v, ← sphereAmbientMeasure_map_fst hn]
  have hint_fst : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2)) ((sphereAmbientMeasure n).map Prod.fst) := by
    rw [sphereAmbientMeasure_map_fst hn]
    have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦
        ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2)) :=
      ((hf.gradient_right (m := 0) le_rfl).continuous.norm.pow 2).measurable.mul
        (measurable_const.sub (measurable_norm.pow_const 2))
    refine (integrable_const ((max Cg 0) ^ 2)).mono' hmeas.aestronglyMeasurable ?_
    rw [sphereFirstMarginalMeasure,
      ae_withDensity_iff (measurable_sphereFirstMarginalDensity n).ennreal_ofReal]
    filter_upwards with u hpos
    by_cases hu : ‖u‖ < 1
    · have h1 := hCg u (mem_closedBall_zero_iff.mpr hu.le)
      have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h1u)]
      nlinarith [norm_nonneg (gradient f u), le_max_left Cg 0, le_max_right Cg 0,
        sq_nonneg (‖u‖)]
    · exfalso
      simp [sphereFirstMarginalDensity, hu] at hpos
  have hmap_int := integral_map measurable_fst.aemeasurable hint_fst.aestronglyMeasurable
  rw [hmap_int]
  ring

/-- **Section 5 concentration bound**: If `‖∇f(u)‖ ≤ 1` on the unit ball `‖u‖ < 1`, then
`∫_{S^{2n-1}} |f(x) - f(y)|² dσ_{2n-1}(x, y) ≤ π² / (8n)` (`main.tex` line 938). -/
theorem poincare_uniformSphere_lip_le {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hlip : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ < 1 → ‖gradient f u‖ ≤ 1) :
    ∫ q, |f q.1 - f q.2| ^ 2 ∂(sphereAmbientMeasure n) ≤ Real.pi ^ 2 / (8 * (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfin_pi : IsFiniteMeasure (sphereFirstMarginalMeasure n) := by
    rw [← sphereAmbientMeasure_map_fst hn]
    infer_instance
  have h1 := poincare_uniformSphere hn hf
  refine h1.trans ?_
  have hmeas_g : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2)) :=
    ((hf.gradient_right (m := 0) le_rfl).continuous.norm.pow 2).measurable.mul
      (measurable_const.sub (measurable_norm.pow_const 2))
  have hmeas_w : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖u‖ ^ 2) :=
    measurable_const.sub (measurable_norm.pow_const 2)
  have hint_w : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖u‖ ^ 2)
      (sphereFirstMarginalMeasure n) := by
    refine (integrable_const (1 : ℝ)).mono' hmeas_w.aestronglyMeasurable ?_
    rw [sphereFirstMarginalMeasure,
      ae_withDensity_iff (measurable_sphereFirstMarginalDensity n).ennreal_ofReal]
    filter_upwards with u hpos
    by_cases hu : ‖u‖ < 1
    · have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      rw [Real.norm_eq_abs, abs_of_nonneg h1u]
      nlinarith [sq_nonneg (‖u‖)]
    · exfalso; simp [sphereFirstMarginalDensity, hu] at hpos
  have hint_g : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2)) (sphereFirstMarginalMeasure n) := by
    refine hint_w.mono' hmeas_g.aestronglyMeasurable ?_
    rw [sphereFirstMarginalMeasure,
      ae_withDensity_iff (measurable_sphereFirstMarginalDensity n).ennreal_ofReal]
    filter_upwards with u hpos
    by_cases hu : ‖u‖ < 1
    · have hg := hlip u hu
      have hg2 : ‖gradient f u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gradient f u)]
      have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h1u)]
      nlinarith [hg2, h1u]
    · exfalso; simp [sphereFirstMarginalDensity, hu] at hpos
  have hmono :
      ∫ u, ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2) ∂(sphereFirstMarginalMeasure n) ≤
        ∫ u, (1 - ‖u‖ ^ 2) ∂(sphereFirstMarginalMeasure n) := by
    refine integral_mono_ae hint_g hint_w ?_
    change ∀ᵐ u ∂(sphereFirstMarginalMeasure n),
      ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2) ≤ 1 - ‖u‖ ^ 2
    rw [sphereFirstMarginalMeasure,
      ae_withDensity_iff (measurable_sphereFirstMarginalDensity n).ennreal_ofReal]
    filter_upwards with u hpos
    by_cases hu : ‖u‖ < 1
    · have hg := hlip u hu
      have hg2 : ‖gradient f u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gradient f u)]
      have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      nlinarith [hg2, h1u]
    · exfalso; simp [sphereFirstMarginalDensity, hu] at hpos
  have heval_half :
      ∫ u, (1 - ‖u‖ ^ 2) ∂(sphereFirstMarginalMeasure n) = 1 / 2 := by
    have hint_w_map : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖u‖ ^ 2)
        ((sphereAmbientMeasure n).map Prod.fst) := by
      rwa [sphereAmbientMeasure_map_fst hn]
    rw [← sphereAmbientMeasure_map_fst hn,
      integral_map measurable_fst.aemeasurable hint_w_map.aestronglyMeasurable]
    have h1 : ∫ q, (1 - ‖q.1‖ ^ 2) ∂(sphereAmbientMeasure n) =
        ∫ q, ‖q.2‖ ^ 2 ∂(sphereAmbientMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
      linarith
    have h2 : ∫ q, (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ∂(sphereAmbientMeasure n) = 1 := by
      rw [integral_congr_ae (sphereAmbientMeasure_ae_norm_sq n), integral_const]
      simp
    have hrot : (sphereAmbientMeasure n).map (sphericalRotation n (Real.pi / 2)) =
        sphereAmbientMeasure n :=
      isRotationallyInvariant_iff.mp (isRotationallyInvariant_sphereAmbientMeasure n) (Real.pi / 2)
    have hint_q1 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖q.1‖ ^ 2) (sphereAmbientMeasure n) := by
      refine (integrable_const (1 : ℝ)).mono'
        ((continuous_norm.comp continuous_fst).pow 2).aestronglyMeasurable ?_
      filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ‖q.2‖]
    have hint_q2 : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖q.2‖ ^ 2) (sphereAmbientMeasure n) := by
      refine (integrable_const (1 : ℝ)).mono'
        ((continuous_norm.comp continuous_snd).pow 2).aestronglyMeasurable ?_
      filter_upwards [sphereAmbientMeasure_ae_norm_sq n] with q hq
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ‖q.1‖]
    have hmeas_rot : Measurable (sphericalRotation n (Real.pi / 2)) :=
      (linearEquivHomeomorph (sphericalRotation n (Real.pi / 2))).measurable
    have heq12 : ∫ q, ‖q.1‖ ^ 2 ∂(sphereAmbientMeasure n) =
        ∫ q, ‖q.2‖ ^ 2 ∂(sphereAmbientMeasure n) := by
      have hmap_int :
          ∫ q, ‖q.1‖ ^ 2 ∂((sphereAmbientMeasure n).map (sphericalRotation n (Real.pi / 2))) =
          ∫ q, ‖(sphericalRotation n (Real.pi / 2) q).1‖ ^ 2 ∂(sphereAmbientMeasure n) := by
        refine integral_map hmeas_rot.aemeasurable ?_
        rw [hrot]
        exact hint_q1.aestronglyMeasurable
      rw [hrot] at hmap_int
      rw [hmap_int]
      simp [sphericalRotation_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [integral_add hint_q1 hint_q2, heq12] at h2
    rw [h1]
    linarith
  calc (Real.pi ^ 2 / (4 * (n : ℝ))) *
        ∫ u, ‖gradient f u‖ ^ 2 * (1 - ‖u‖ ^ 2) ∂(sphereFirstMarginalMeasure n)
      ≤ (Real.pi ^ 2 / (4 * (n : ℝ))) * (1 / 2) := by
        gcongr
        exact hmono.trans_eq heval_half
    _ = Real.pi ^ 2 / (8 * (n : ℝ)) := by ring

end Papers.arxiv_2311_03506
