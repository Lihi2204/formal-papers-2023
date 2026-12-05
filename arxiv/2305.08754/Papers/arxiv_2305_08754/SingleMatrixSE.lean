module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2305_08754.AMPAlgorithm
public import Papers.arxiv_2305_08754.BilinearForms
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.GaussianControlled
public import Papers.arxiv_2305_08754.LindebergMomentBounds
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import Papers.arxiv_2305_08754.SubspaceConditioning
public import Papers.arxiv_2305_08754.TriangularArraySLLN

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Ensemble Taxonomy, Projected AMP Decompositions, and Single-Matrix Step 1 Universality

Formalization of three core components of Dang Qua Nguyen and Taejoon Kim, *"On the Stability of
Approximate Message Passing with Independent Measurement Ensembles"* (`arXiv:2305.08754v4`), proved
under standard Lean axioms: rotationally-invariant ensemble $\mathcal{R}$ and Figure 1 Venn
witnesses; Frobenius-projected AMP decompositions (`eq:2.1`, `eq:3.1`, `eq:4.1`) and distributional
transfer; and unconditional single-matrix Step 1 (`t = 0`) universality for $\mathbf{A} \in
\mathcal{I}$.
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure rademacherMeasure_eq rademacherMeasure_singleton
  rademacherMeasure_map_neg integral_rademacherMeasure integrable_rademacherMeasure
  integral_id_rademacherMeasure integral_sq_gaussianReal integral_withDensity_ofReal
  multivariateGaussian_one_eq_map_pi map_affine_multivariateGaussian
  map_add_smul_multivariateGaussian)
open scoped ENNReal Matrix NNReal Topology

public section

/-! ### Part A: Rotationally-Invariant Ensemble $\mathcal{R}$ and Figure 1 Venn Witnesses -/

/-- A random matrix `A` is orthogonally invariant ($\mathcal{R}$) if `U * A * V` has the same
distribution as `A` for all orthogonal `U` and `V`. -/
@[expose] def IsOrthogonallyInvariantMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (A : Ω → Matrix (Fin n) (Fin N) ℝ) : Prop :=
  ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ),
    IdentDistrib
      (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * A ω * (V : Matrix (Fin N) (Fin N) ℝ)) A P P

/-- Defining formula for `IsOrthogonallyInvariantMatrix`. -/
theorem isOrthogonallyInvariantMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (A : Ω → Matrix (Fin n) (Fin N) ℝ) :
    IsOrthogonallyInvariantMatrix P A =
      ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ),
        IdentDistrib
          (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * A ω * (V : Matrix (Fin N) (Fin N) ℝ))
          A P P := rfl

/-- Unfolding equivalence for `IsOrthogonallyInvariantMatrix`. -/
@[simp, grind =]
theorem isOrthogonallyInvariantMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {A : Ω → Matrix (Fin n) (Fin N) ℝ} :
    IsOrthogonallyInvariantMatrix P A ↔
      ∀ (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin N) ℝ),
        IdentDistrib
          (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * A ω * (V : Matrix (Fin N) (Fin N) ℝ))
          A P P := Iff.rfl

private theorem isOrthogonallyInvariantMatrix_gaussian_aux (n N : ℕ) :
    let P : Measure (Fin n × Fin N → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
    let A : (Fin n × Fin N → ℝ) → Matrix (Fin n) (Fin N) ℝ :=
      fun ω i j ↦ (Real.sqrt n)⁻¹ * ω (i, j)
    IsOrthogonallyInvariantMatrix P A := by
  intro P A U V
  let toEuc (B : Matrix (Fin n) (Fin N) ℝ) : EuclideanSpace ℝ (Fin n × Fin N) :=
    WithLp.toLp 2 (fun p : Fin n × Fin N ↦ B p.1 p.2)
  let fromEuc (x : EuclideanSpace ℝ (Fin n × Fin N)) : Matrix (Fin n) (Fin N) ℝ :=
    Matrix.of fun i j ↦ x (i, j)
  have hto_c : Continuous toEuc := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
  have hfr_c : Continuous fromEuc := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)
  have hA_c : Continuous A := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.mul (continuous_apply (i, j))
  let K : Matrix (Fin n × Fin N) (Fin n × Fin N) ℝ :=
    Matrix.of fun p q ↦ (U : Matrix _ _ ℝ) p.1 q.1 * (V : Matrix _ _ ℝ) q.2 p.2
  have hKKt : K * Kᵀ = 1 := by
    ext p r
    simp only [K, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hprod : (∑ q : Fin n × Fin N, ((U : Matrix _ _ ℝ) p.1 q.1 *
          (V : Matrix _ _ ℝ) q.2 p.2) * ((U : Matrix _ _ ℝ) r.1 q.1 *
          (V : Matrix _ _ ℝ) q.2 r.2)) =
        (∑ q₁ : Fin n, (U : Matrix _ _ ℝ) p.1 q₁ * (U : Matrix _ _ ℝ) r.1 q₁) *
          (∑ q₂ : Fin N, (V : Matrix _ _ ℝ) q₂ p.2 * (V : Matrix _ _ ℝ) q₂ r.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; congr 1; ext; ring
    have h1 : (∑ q₁ : Fin n, (U : Matrix _ _ ℝ) p.1 q₁ * (U : Matrix _ _ ℝ) r.1 q₁) =
        if p.1 = r.1 then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2) p.1) r.1
    have h2 : (∑ q₂ : Fin N, (V : Matrix _ _ ℝ) q₂ p.2 * (V : Matrix _ _ ℝ) q₂ r.2) =
        if p.2 = r.2 then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp V.2) p.2) r.2
    rw [hprod, h1, h2]
    by_cases hp1 : p.1 = r.1 <;> by_cases hp2 : p.2 = r.2 <;> simp [Prod.ext_iff, hp1, hp2]
  have hKmul (B : Matrix (Fin n) (Fin N) ℝ) :
      toEuc ((U : Matrix _ _ ℝ) * B * (V : Matrix _ _ ℝ)) = K.toEuclideanLin (toEuc B) := by
    ext p
    rw [show (K.toEuclideanLin (toEuc B)) p = K.mulVec (toEuc B).ofLp p by
      simp [Matrix.toEuclideanLin]]
    simp only [toEuc, Matrix.mulVec, dotProduct, K, Matrix.of_apply, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hμG : P.map (fun ω ↦ toEuc (A ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin N)) ((n : ℝ)⁻¹ • 1) := by
    have hsm : (fun ω ↦ toEuc (A ω)) = (fun z : EuclideanSpace ℝ (Fin n × Fin N) ↦
        (0 : EuclideanSpace ℝ (Fin n × Fin N)) + (Real.sqrt n)⁻¹ • z) ∘ (WithLp.toLp 2) := by
      ext ω p; simp [toEuc, A]
    have hstd : P.map (WithLp.toLp 2) = multivariateGaussian 0 1 := by
      simpa [P] using
        (multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin n × Fin N))).symm
    rw [hsm, ← Measure.map_map (by fun_prop) (by fun_prop), hstd,
      map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 (Real.sqrt n)⁻¹,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), smul_zero, add_zero]
  have hμUAV : P.map (fun ω ↦ toEuc ((U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ))) =
      P.map (fun ω ↦ toEuc (A ω)) := by
    have hcomp : (fun ω ↦ toEuc ((U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ))) =
        (fun x ↦ K.toEuclideanLin x + 0) ∘ (fun ω ↦ toEuc (A ω)) := by ext ω p; simp [hKmul]
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin N))
      (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ (n : ℝ)⁻¹)) K 0
    rw [map_zero, add_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hKKt] at haff
    have haff_m : Measurable (fun x : EuclideanSpace ℝ (Fin n × Fin N) ↦
        K.toEuclideanLin x + 0) :=
      ((LinearMap.continuous_of_finiteDimensional K.toEuclideanLin).add continuous_const).measurable
    have hm : Measurable (fun ω ↦ toEuc (A ω)) := hto_c.measurable.comp hA_c.measurable
    rw [hcomp, ← Measure.map_map haff_m hm, hμG]; exact haff
  have hUAV_c : Continuous (fun ω ↦ (U : Matrix (Fin n) (Fin n) ℝ) * A ω *
      (V : Matrix (Fin N) (Fin N) ℝ)) :=
    ((continuous_const (y := (U : Matrix (Fin n) (Fin n) ℝ))).matrix_mul hA_c).matrix_mul
      continuous_const
  have hlaw : P.map (fun ω ↦ (U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ)) = P.map A := by
    calc P.map (fromEuc ∘ fun ω ↦ toEuc ((U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ)))
        = (P.map (fun ω ↦ toEuc ((U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ)))).map fromEuc :=
          (Measure.map_map hfr_c.measurable (hto_c.measurable.comp hUAV_c.measurable)).symm
      _ = (P.map (fun ω ↦ toEuc (A ω))).map fromEuc := by rw [hμUAV]
      _ = P.map A := Measure.map_map hfr_c.measurable (hto_c.measurable.comp hA_c.measurable)
  exact ⟨hUAV_c.measurable.aemeasurable, hA_c.measurable.aemeasurable, hlaw⟩

/-- $\mathcal{I} \cap \mathcal{R}$ witness: scaled i.i.d. Gaussian ensemble (`1 ≤ n`, `0 < α`). -/
theorem isOrthogonallyInvariantMatrix_gaussian {n N : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    let P : Measure (Fin n × Fin N → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
    let A : (Fin n × Fin N → ℝ) → Matrix (Fin n) (Fin N) ℝ :=
      fun ω i j ↦ (Real.sqrt n)⁻¹ * ω (i, j)
    IsIndependentMeasurementMatrix P α (∫ x : ℝ, |x| ^ (2 + 2 * α) ∂gaussianReal 0 1) A ∧
      IsOrthogonallyInvariantMatrix P A :=
  ⟨isIndependentMeasurementMatrix_gaussian hn hα, isOrthogonallyInvariantMatrix_gaussian_aux n N⟩

private noncomputable def radRot45 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]

private lemma orthGroup_two_rot45 : radRot45 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  fin_cases i <;> fin_cases j <;> simp [radRot45, Matrix.mul_apply, hs2] <;> norm_num

/-- $\mathcal{I} \setminus \mathcal{R}$ witness: the `2 × 1` i.i.d. Rademacher ensemble. -/
theorem exists_independentMeasurement_not_orthogonallyInvariant_rademacher (α : ℝ) :
    ∃ (n N : ℕ) (P : Measure (Fin n × Fin N → ℝ))
      (A : (Fin n × Fin N → ℝ) → Matrix (Fin n) (Fin N) ℝ),
      IsProbabilityMeasure P ∧ 2 ≤ n ∧ 1 ≤ N ∧
        IsIndependentMeasurementMatrix P α 1 A ∧ ¬ IsOrthogonallyInvariantMatrix P A := by
  let P : Measure (Fin 2 × Fin 1 → ℝ) := Measure.pi (fun _ ↦ rademacherMeasure)
  let A : (Fin 2 × Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun ω i j ↦ (Real.sqrt 2)⁻¹ * ω (i, j)
  refine ⟨2, 1, P, A, inferInstance, le_rfl, le_rfl,
    isIndependentMeasurementMatrix_rademacher (n := 2) (N := 1) (by decide) α, fun hinv ↦ ?_⟩
  have hid := (isOrthogonallyInvariantMatrix_def P A ▸ hinv) ⟨radRot45, orthGroup_two_rot45⟩ 1
  have hA_c : Continuous A := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.mul (continuous_apply (i, j))
  have hT_c : Continuous (fun ω ↦ (radRot45 * A ω * (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp
      ((continuous_const.matrix_mul hA_c).matrix_mul continuous_const))
  have hmap_eq := (hid.comp (show Continuous (fun B : Matrix (Fin 2) (Fin 1) ℝ ↦ B 0 0) from
    (continuous_apply 0).comp (continuous_apply 0)).measurable).map_eq
  let ω₀ : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
  have hω₀_mem : (radRot45 * A ω₀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 0 := by
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]; simp [radRot45, A, ω₀]
  have hω₀_pos : P {ω₀} ≠ 0 := by
    rw [Measure.pi_singleton]; exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
      by_cases hp : p.1 = 0 <;> simp [ω₀, hp, rademacherMeasure_singleton]
  have hlhs_pos : 0 < (P.map (fun ω ↦ (radRot45 * A ω * (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0))
      {0} := by
    rw [Measure.map_apply hT_c.measurable (MeasurableSet.singleton 0)]
    exact (pos_iff_ne_zero.mpr hω₀_pos).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr hω₀_mem))
  have hA00_m : Measurable (fun ω : Fin 2 × Fin 1 → ℝ ↦ A ω 0 0) :=
    ((continuous_apply 0).comp ((continuous_apply 0).comp hA_c)).measurable
  have hrhs_zero : (P.map (fun ω ↦ A ω 0 0)) {0} = 0 := by
    have hpre : (fun ω : Fin 2 × Fin 1 → ℝ ↦ A ω 0 0) ⁻¹' {0} =
        (fun ω : Fin 2 × Fin 1 → ℝ ↦ ω (0, 0)) ⁻¹' {0} := by
      ext; simp [A, (Real.sqrt_pos.mpr two_pos).ne']
    rw [Measure.map_apply hA00_m (MeasurableSet.singleton 0), hpre,
      ← Measure.map_apply (measurable_pi_apply (0, 0)) (MeasurableSet.singleton 0),
      (measurePreserving_eval _ (0, 0)).map_eq, rademacherMeasure_singleton 0]
    simp
  change P.map (fun ω ↦ (radRot45 * A ω * (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0) =
    P.map (fun ω ↦ A ω 0 0) at hmap_eq
  rw [hmap_eq, hrhs_zero] at hlhs_pos; exact lt_irrefl 0 hlhs_pos

/-- $\mathcal{R} \setminus \mathcal{I}$ witness: a scale-randomized Gaussian `2 × 1` ensemble. -/
theorem exists_orthogonallyInvariant_not_independentMeasurement_mixed :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n N : ℕ) (A : Ω → Matrix (Fin n) (Fin N) ℝ),
      2 ≤ n ∧ 1 ≤ N ∧ IsOrthogonallyInvariantMatrix P A ∧
        ¬ ∃ α M, IsIndependentMeasurementMatrix P α M A := by
  let P_g : Measure (Fin 2 × Fin 1 → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
  let sf (r : ℝ) : ℝ := if r = 1 then Real.sqrt 2 else 0
  have hsf_m : Measurable sf := Measurable.ite (measurableSet_singleton 1) measurable_const
    measurable_const
  let P_s : Measure ℝ := rademacherMeasure.map sf
  have : IsProbabilityMeasure P_s := (Measure.isProbabilityMeasure_map_iff hsf_m.aemeasurable).mpr
    inferInstance
  let P : Measure ((Fin 2 × Fin 1 → ℝ) × ℝ) := P_g.prod P_s
  let G : (Fin 2 × Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
    fun g i j ↦ (Real.sqrt 2)⁻¹ * g (i, j)
  let A : (Fin 2 × Fin 1 → ℝ) × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun ω ↦ ω.2 • G ω.1
  have hG_c : Continuous G := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.mul (continuous_apply (i, j))
  have hA_c : Continuous A := continuous_snd.smul (hG_c.comp continuous_fst)
  refine ⟨(Fin 2 × Fin 1 → ℝ) × ℝ, inferInstance, P, inferInstance, 2, 1, A, le_rfl, le_rfl,
    fun U V ↦ ?_, ?_⟩
  · have hUVG : P_g.map (fun g ↦ (U : Matrix _ _ ℝ) * G g * (V : Matrix _ _ ℝ)) = P_g.map G :=
      ((isOrthogonallyInvariantMatrix_def P_g G ▸ isOrthogonallyInvariantMatrix_gaussian_aux 2 1)
        U V).map_eq
    let F : Matrix (Fin 2) (Fin 1) ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun p ↦ p.2 • p.1
    let T_UV (g : Fin 2 × Fin 1 → ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
      (U : Matrix _ _ ℝ) * G g * (V : Matrix _ _ ℝ)
    have hF_c : Continuous F := continuous_snd.smul continuous_fst
    have hT_m : Measurable T_UV :=
      ((continuous_const.matrix_mul hG_c).matrix_mul continuous_const).measurable
    have hUAV : (fun ω : (Fin 2 × Fin 1 → ℝ) × ℝ ↦
        (U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ)) = F ∘ Prod.map T_UV id := by
      ext ω i j; simp [A, F, T_UV, Matrix.smul_mul, Matrix.mul_smul]
    have hmap : P.map (fun ω ↦ (U : Matrix _ _ ℝ) * A ω * (V : Matrix _ _ ℝ)) = P.map A := by
      rw [hUAV, show A = F ∘ Prod.map G id from rfl, ← Measure.map_map hF_c.measurable
        (hT_m.prodMap measurable_id), ← Measure.map_map hF_c.measurable
        (hG_c.measurable.prodMap measurable_id), ← Measure.map_prod_map P_g P_s hT_m measurable_id,
        ← Measure.map_prod_map P_g P_s hG_c.measurable measurable_id, hUVG]
    exact ⟨(hUAV ▸ hF_c.measurable.comp (hT_m.prodMap measurable_id)).aemeasurable,
      hA_c.measurable.aemeasurable, hmap⟩
  · rintro ⟨α, M, hA⟩
    have hmul := (hA.2.1.indepFun
      (show ((0, 0) : Fin 2 × Fin 1) ≠ (1, 0) by decide)).measure_inter_preimage_eq_mul
      {0} {0} (MeasurableSet.singleton 0) (MeasurableSet.singleton 0)
    have hPs0 : P_s {0} = 1 / 2 := by
      dsimp only [P_s]
      rw [Measure.map_apply hsf_m (MeasurableSet.singleton 0), rademacherMeasure_eq, add_apply,
        smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def, Measure.dirac_apply' _
        (hsf_m (MeasurableSet.singleton 0)), Measure.dirac_apply' _
        (hsf_m (MeasurableSet.singleton 0)), Set.indicator_of_mem (by norm_num [sf] :
          (-1 : ℝ) ∈ sf ⁻¹' {0}), Set.indicator_of_notMem (by
          simp [sf, (Real.sqrt_pos.mpr two_pos).ne'] : (1 : ℝ) ∉ sf ⁻¹' {0})]
      norm_num
    have hE : P {ω : (Fin 2 × Fin 1 → ℝ) × ℝ | ω.2 = 0} = 1 / 2 := by
      rw [show {ω : (Fin 2 × Fin 1 → ℝ) × ℝ | ω.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) by ext; simp,
        Measure.prod_prod, measure_univ, one_mul, hPs0]
    have hG0 (i : Fin 2) : P_g {g | g (i, 0) = 0} = 0 := by
      have hmp := measurePreserving_eval (fun _ : Fin 2 × Fin 1 ↦ gaussianReal 0 1) (i, 0)
      rw [show {g : Fin 2 × Fin 1 → ℝ | g (i, 0) = 0} = (fun g ↦ g (i, 0)) ⁻¹' {0} from rfl,
        ← Measure.map_apply (measurable_pi_apply (i, 0)) (MeasurableSet.singleton 0), hmp.map_eq]
      have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton 0
    have hentry (i : Fin 2) : P {ω | A ω i 0 = 0} = 1 / 2 := by
      have hN₀ : P {ω : (Fin 2 × Fin 1 → ℝ) × ℝ | ω.1 (i, 0) = 0} = 0 := by
        rw [show {ω : (Fin 2 × Fin 1 → ℝ) × ℝ | ω.1 (i, 0) = 0} =
          {g | g (i, 0) = 0} ×ˢ Set.univ by ext; simp, Measure.prod_prod, hG0 i, zero_mul]
      refine le_antisymm ((measure_mono (t := {ω | ω.1 (i, 0) = 0} ∪ {ω | ω.2 = 0})
        fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans (by rw [hN₀, zero_add, hE])))
        (hE.symm.trans_le (measure_mono fun ω (hω : ω.2 = 0) ↦ by simp [A, hω]))
      rcases mul_eq_zero.mp (hω : ω.2 * ((Real.sqrt 2)⁻¹ * ω.1 (i, 0)) = 0) with h2 | h1
      · exact Or.inr h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left
          (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne'))
    have hinter : P ({ω | A ω 0 0 = 0} ∩ {ω | A ω 1 0 = 0}) = 1 / 2 := le_antisymm
      ((measure_mono Set.inter_subset_left).trans (hentry 0).le)
      (hE ▸ measure_mono fun ω (hω : ω.2 = 0) ↦ ⟨by simp [A, hω], by simp [A, hω]⟩)
    have hmul_real := congrArg ENNReal.toReal (by
      simpa [Set.preimage, hentry 0, hentry 1, hinter] using hmul)
    norm_num at hmul_real

/-! ### Part B: Frobenius-Projected AMP Decompositions -/

/-- Signal-domain Onsager residual coefficient vector on `M_{t+1}` (`eq:3.1`). -/
@[expose] noncomputable def onsagerVecB {n N t : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) : Fin (t + 1) → ℝ :=
  let M := ampMatM ρ A q₀ x₀ w f g (t + 1)
  let Q := ampMatQ ρ A q₀ x₀ w f g (t + 1)
  let β := projCoeffs Q (ampQ ρ A q₀ x₀ w f g (t + 1))
  let q_perp := projPerp Q (ampQ ρ A q₀ x₀ w f g (t + 1))
  let c_M : Fin (t + 1) → ℝ := fun s ↦
    if h : s.val < t then β ⟨s.val + 1, Nat.succ_lt_succ h⟩ * ampLambda ρ A q₀ x₀ w f g (s.val + 1)
    else -(ampLambda ρ A q₀ x₀ w f g (t + 1))
  ((N : ℝ) / (n : ℝ)) •
    ((gramMatrix M)⁻¹.mulVec (fun s ↦ vecInner (ampH ρ A q₀ x₀ w f g (s.val + 1)) q_perp)) + c_M

/-- Defining formula for `onsagerVecB`. -/
theorem onsagerVecB_def {n N t : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) :
    onsagerVecB (t := t) ρ A q₀ x₀ w f g =
      let M := ampMatM ρ A q₀ x₀ w f g (t + 1)
      let Q := ampMatQ ρ A q₀ x₀ w f g (t + 1)
      let β := projCoeffs Q (ampQ ρ A q₀ x₀ w f g (t + 1))
      let q_perp := projPerp Q (ampQ ρ A q₀ x₀ w f g (t + 1))
      let c_M : Fin (t + 1) → ℝ := fun s ↦
        if h : s.val < t then
          β ⟨s.val + 1, Nat.succ_lt_succ h⟩ * ampLambda ρ A q₀ x₀ w f g (s.val + 1)
        else -(ampLambda ρ A q₀ x₀ w f g (t + 1))
      ((N : ℝ) / (n : ℝ)) •
        ((gramMatrix M)⁻¹.mulVec (fun s ↦ vecInner (ampH ρ A q₀ x₀ w f g (s.val + 1)) q_perp)) +
          c_M := rfl

/-- Measurement-domain Onsager residual coefficient vector on `Q_{t+1}` (`eq:2.1`, `eq:4.1`). -/
@[expose] noncomputable def onsagerVecH {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ) : Fin (t + 1) → ℝ :=
  let M := ampMatM ρ A q₀ x₀ w f g t
  let Q := ampMatQ ρ A q₀ x₀ w f g (t + 1)
  let ζ := projCoeffs M (ampM ρ A q₀ x₀ w f g t)
  let m_perp := projPerp M (ampM ρ A q₀ x₀ w f g t)
  let c_Q : Fin (t + 1) → ℝ := fun r ↦
    if h : r.val < t then ζ ⟨r.val, h⟩ * ampXi ρ A q₀ x₀ w f g r.val
    else -(ampXi ρ A q₀ x₀ w f g t)
  ((n : ℝ) / (N : ℝ)) •
    ((gramMatrix Q)⁻¹.mulVec (fun r ↦ vecInner (ampB ρ A q₀ x₀ w f g r.val) m_perp)) + c_Q

/-- Defining formula for `onsagerVecH`. -/
theorem onsagerVecH_def {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ) :
    onsagerVecH ρ A q₀ x₀ w f g t =
      let M := ampMatM ρ A q₀ x₀ w f g t
      let Q := ampMatQ ρ A q₀ x₀ w f g (t + 1)
      let ζ := projCoeffs M (ampM ρ A q₀ x₀ w f g t)
      let m_perp := projPerp M (ampM ρ A q₀ x₀ w f g t)
      let c_Q : Fin (t + 1) → ℝ := fun r ↦
        if h : r.val < t then ζ ⟨r.val, h⟩ * ampXi ρ A q₀ x₀ w f g r.val
        else -(ampXi ρ A q₀ x₀ w f g t)
      ((n : ℝ) / (N : ℝ)) •
        ((gramMatrix Q)⁻¹.mulVec (fun r ↦ vecInner (ampB ρ A q₀ x₀ w f g r.val) m_perp)) +
          c_Q := rfl

private lemma transpose_ampMatM_mul_ampMatY_gen {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) (t₁ t₂ : ℕ) :
    (ampMatM ρ A q₀ x₀ w f g t₁)ᵀ * ampMatY ρ A q₀ x₀ w f g t₂ =
      (ampMatX ρ A q₀ x₀ w f g t₁)ᵀ * ampMatQ ρ A q₀ x₀ w f g t₂ := by
  rw [← mul_ampMatQ, ← transpose_mul_ampMatM, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private lemma transpose_mulVec_projPerp {m t : ℕ} {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) (u : Fin m → ℝ) : Hᵀ.mulVec (projPerp H u) = 0 := by
  rw [projPerp_def, projPar_eq_mulVec, projCoeffs_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, Matrix.one_mulVec, sub_self]

private lemma colProjPerp_mulVec_projPerp {m t : ℕ} {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) (u : Fin m → ℝ) :
    (colProjPerp H).mulVec (projPerp H u) = projPerp H u := by
  rw [colProjPerp_def, Matrix.sub_mulVec, Matrix.one_mulVec, colProj_def, ← Matrix.mulVec_mulVec,
    transpose_mulVec_projPerp hH u, Matrix.mulVec_zero, sub_zero]

private lemma gramMatrix_inv_eq_smul {m t : ℕ} (hm : 0 < m) {H : Matrix (Fin m) (Fin t) ℝ}
    (hH : IsUnit (Hᵀ * H).det) : (gramMatrix H)⁻¹ = (m : ℝ) • (Hᵀ * H)⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [gramMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul, Matrix.mul_nonsing_inv _ hH])

/-- Exact finite-dimensional Frobenius-projected AMP decomposition for Step 3a (`eq:3.1`). -/
theorem affineMatrixProj_mulVec_ampQ_succ {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ρ : ℝ) (A A_tilde : Matrix (Fin n) (Fin N) ℝ) (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ)
    (hM : IsUnit ((ampMatM ρ A q₀ x₀ w f g (t + 1))ᵀ * ampMatM ρ A q₀ x₀ w f g (t + 1)).det)
    (hQ : IsUnit ((ampMatQ ρ A q₀ x₀ w f g (t + 1))ᵀ * ampMatQ ρ A q₀ x₀ w f g (t + 1)).det) :
    let M := ampMatM ρ A q₀ x₀ w f g (t + 1)
    let Q := ampMatQ ρ A q₀ x₀ w f g (t + 1)
    let X := ampMatX ρ A q₀ x₀ w f g (t + 1)
    let Y := ampMatY ρ A q₀ x₀ w f g (t + 1)
    let β := projCoeffs Q (ampQ ρ A q₀ x₀ w f g (t + 1))
    let q_perp := projPerp Q (ampQ ρ A q₀ x₀ w f g (t + 1))
    let A_proj := affineMatrixProj M Q X Y A_tilde
    A_proj.mulVec (ampQ ρ A q₀ x₀ w f g (t + 1)) -
        ampLambda ρ A q₀ x₀ w f g (t + 1) • ampM ρ A q₀ x₀ w f g t =
      (∑ j : Fin (t + 1), β j • ampB ρ A q₀ x₀ w f g j.val) + A_tilde.mulVec q_perp -
        (colProj M).mulVec (A_tilde.mulVec q_perp) + M.mulVec (onsagerVecB ρ A q₀ x₀ w f g) := by
  intro M Q X Y β q_perp A_proj
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmem := affineMatrixProj_mem_affineConstraintSet hM hQ
    (transpose_ampMatM_mul_ampMatY ρ A q₀ x₀ w f g (t + 1)) A_tilde
  have hq_split : ampQ ρ A q₀ x₀ w f g (t + 1) = Q.mulVec β + q_perp := by
    rw [← projPar_eq_mulVec]; simp [q_perp, projPerp_def]
  have hpar : A_proj.mulVec (Q.mulVec β) = Y.mulVec β := by rw [Matrix.mulVec_mulVec, hmem.2]
  have hQ_perp : Qᵀ.mulVec q_perp = 0 := transpose_mulVec_projPerp hQ _
  have hX_perp : Xᵀ.mulVec q_perp =
      (N : ℝ) • fun s : Fin (t + 1) ↦ vecInner (ampH ρ A q₀ x₀ w f g (s.val + 1)) q_perp := by
    ext s
    have hQs : ∑ j : Fin N, ampQ ρ A q₀ x₀ w f g s.val j * q_perp j = 0 := by
      simpa [Q, Matrix.mulVec, dotProduct, ampMatQ_apply] using congr_fun hQ_perp s
    simp only [X, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ampMatX_apply, Pi.smul_apply,
      smul_eq_mul, vecInner_def, add_mul, Finset.sum_add_distrib]
    have hmul : ∑ j : Fin N, (ampXi ρ A q₀ x₀ w f g s.val * ampQ ρ A q₀ x₀ w f g s.val j) *
        q_perp j = 0 := by simp_rw [mul_assoc, ← Finset.mul_sum, hQs, mul_zero]
    rw [hmul, add_zero, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  have hA_perp : A_proj.mulVec q_perp = A_tilde.mulVec q_perp -
      (colProj M).mulVec (A_tilde.mulVec q_perp) + M.mulVec (((N : ℝ) / (n : ℝ)) •
        ((gramMatrix M)⁻¹.mulVec fun s ↦ vecInner (ampH ρ A q₀ x₀ w f g (s.val + 1)) q_perp)) := by
    have hq_inv_t : (Qᵀ * Q)⁻¹.mulVec (Qᵀ.mulVec q_perp) = 0 := by rw [hQ_perp, Matrix.mulVec_zero]
    simp only [A_proj, affineMatrixProj_def, affineMatrixOffset_def, Matrix.add_mulVec,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hq_inv_t, Matrix.mulVec_zero]
    rw [colProjPerp_mulVec_projPerp hQ _, colProjPerp_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      zero_add, sub_zero, hX_perp, Matrix.mulVec_smul, gramMatrix_inv_eq_smul hn hM,
      Matrix.smul_mulVec, smul_smul, div_mul_cancel₀ _ hn0]
  let c_M : Fin (t + 1) → ℝ := fun s ↦
    if h : s.val < t then β ⟨s.val + 1, Nat.succ_lt_succ h⟩ * ampLambda ρ A q₀ x₀ w f g (s.val + 1)
    else -(ampLambda ρ A q₀ x₀ w f g (t + 1))
  have hY_split : Y.mulVec β - ampLambda ρ A q₀ x₀ w f g (t + 1) • ampM ρ A q₀ x₀ w f g t =
      (∑ j : Fin (t + 1), β j • ampB ρ A q₀ x₀ w f g j.val) + M.mulVec c_M := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.mulVec, dotProduct]
    have hY_sum : (∑ j : Fin (t + 1), Y i j * β j) =
        (∑ j : Fin (t + 1), β j * ampB ρ A q₀ x₀ w f g j.val i) + ∑ s : Fin t,
          (β s.succ * ampLambda ρ A q₀ x₀ w f g (s.val + 1)) * ampM ρ A q₀ x₀ w f g s.val i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j : Fin (t + 1) ↦ β j * _)]
      simp only [Y, ampMatY_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_one_sub_one, add_mul, Finset.sum_add_distrib]
      rw [show (∑ x : Fin t, ampB ρ A q₀ x₀ w f g (x.val + 1) i * β x.succ) =
            ∑ x : Fin t, β x.succ * ampB ρ A q₀ x₀ w f g (x.val + 1) i from
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
        show (∑ x : Fin t, ampLambda ρ A q₀ x₀ w f g (x.val + 1) * ampM ρ A q₀ x₀ w f g x.val i *
            β x.succ) = ∑ s : Fin t, β s.succ * ampLambda ρ A q₀ x₀ w f g (s.val + 1) *
            ampM ρ A q₀ x₀ w f g s.val i from Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
    have hM_sum : (∑ s : Fin (t + 1), M i s * c_M s) = (∑ s : Fin t, (β s.succ *
          ampLambda ρ A q₀ x₀ w f g (s.val + 1)) * ampM ρ A q₀ x₀ w f g s.val i) -
        ampLambda ρ A q₀ x₀ w f g (t + 1) * ampM ρ A q₀ x₀ w f g t i := by
      rw [Fin.sum_univ_castSucc, show (∑ s : Fin t, M i s.castSucc * c_M s.castSucc) =
          ∑ s : Fin t, (β s.succ * ampLambda ρ A q₀ x₀ w f g (s.val + 1)) *
            ampM ρ A q₀ x₀ w f g s.val i from Finset.sum_congr rfl fun s _ ↦ by
        simp only [M, ampMatM_apply, Fin.val_castSucc, c_M, s.isLt, ↓reduceDIte]
        rw [show (⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ : Fin (t + 1)) = s.succ from rfl]; ring]
      simp only [M, ampMatM_apply, Fin.val_last, c_M, lt_self_iff_false, ↓reduceDIte]
      rw [sub_eq_add_neg]; ring
    rw [hY_sum, hM_sum]; ring
  calc A_proj.mulVec (ampQ ρ A q₀ x₀ w f g (t + 1)) -
        ampLambda ρ A q₀ x₀ w f g (t + 1) • ampM ρ A q₀ x₀ w f g t
      = (Y.mulVec β - ampLambda ρ A q₀ x₀ w f g (t + 1) • ampM ρ A q₀ x₀ w f g t) +
          A_proj.mulVec q_perp := by rw [hq_split, Matrix.mulVec_add, hpar]; abel
    _ = _ := by rw [hY_split, hA_perp, onsagerVecB_def, Matrix.mulVec_add]; abel

/-- Exact finite-dimensional Frobenius-projected AMP decomposition for Step 4a (`eq:4.1`). -/
theorem transpose_affineMatrixProj_mulVec_ampM {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ρ : ℝ) (A A_tilde : Matrix (Fin n) (Fin N) ℝ) (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ)
    (hM : IsUnit ((ampMatM ρ A q₀ x₀ w f g t)ᵀ * ampMatM ρ A q₀ x₀ w f g t).det)
    (hQ : IsUnit ((ampMatQ ρ A q₀ x₀ w f g (t + 1))ᵀ * ampMatQ ρ A q₀ x₀ w f g (t + 1)).det) :
    let M := ampMatM ρ A q₀ x₀ w f g t
    let Q := ampMatQ ρ A q₀ x₀ w f g (t + 1)
    let X := ampMatX ρ A q₀ x₀ w f g t
    let Y := ampMatY ρ A q₀ x₀ w f g (t + 1)
    let ζ := projCoeffs M (ampM ρ A q₀ x₀ w f g t)
    let m_perp := projPerp M (ampM ρ A q₀ x₀ w f g t)
    let A_proj := affineMatrixProj M Q X Y A_tilde
    A_projᵀ.mulVec (ampM ρ A q₀ x₀ w f g t) - ampXi ρ A q₀ x₀ w f g t • ampQ ρ A q₀ x₀ w f g t =
      (∑ j : Fin t, ζ j • ampH ρ A q₀ x₀ w f g (j.val + 1)) + A_tildeᵀ.mulVec m_perp -
        (colProj Q).mulVec (A_tildeᵀ.mulVec m_perp) + Q.mulVec (onsagerVecH ρ A q₀ x₀ w f g t) := by
  intro M Q X Y ζ m_perp A_proj
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmem := affineMatrixProj_mem_affineConstraintSet hM hQ
    (transpose_ampMatM_mul_ampMatY_gen ρ A q₀ x₀ w f g t (t + 1)) A_tilde
  have hm_split : ampM ρ A q₀ x₀ w f g t = M.mulVec ζ + m_perp := by
    rw [← projPar_eq_mulVec]; simp [m_perp, projPerp_def]
  have hpar : A_projᵀ.mulVec (M.mulVec ζ) = X.mulVec ζ := by rw [Matrix.mulVec_mulVec, hmem.1]
  have hM_perp : Mᵀ.mulVec m_perp = 0 := transpose_mulVec_projPerp hM _
  have hY_perp : Yᵀ.mulVec m_perp =
      (n : ℝ) • fun r : Fin (t + 1) ↦ vecInner (ampB ρ A q₀ x₀ w f g r.val) m_perp := by
    ext r; simp only [Y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ampMatY_apply,
      Pi.smul_apply, smul_eq_mul, vecInner_def]
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · simp [hr0, ← mul_assoc, mul_inv_cancel₀ hn0]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      have hMk : ∑ i : Fin n, ampM ρ A q₀ x₀ w f g k i * m_perp i = 0 := by
        simpa [M, Matrix.mulVec, dotProduct, ampMatM_apply] using congr_fun hM_perp ⟨k, by omega⟩
      simp only [hk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, add_mul,
        Finset.sum_add_distrib]
      have hmul : ∑ i : Fin n,
          ampLambda ρ A q₀ x₀ w f g (k + 1) * ampM ρ A q₀ x₀ w f g k i * m_perp i = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hMk, mul_zero]
      rw [hmul, add_zero, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hQinv_symm : ((Qᵀ * Q)⁻¹)ᵀ = (Qᵀ * Q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAt_perp : A_projᵀ.mulVec m_perp = A_tildeᵀ.mulVec m_perp -
      (colProj Q).mulVec (A_tildeᵀ.mulVec m_perp) + Q.mulVec (((n : ℝ) / (N : ℝ)) •
        ((gramMatrix Q)⁻¹.mulVec fun r ↦ vecInner (ampB ρ A q₀ x₀ w f g r.val) m_perp)) := by
    simp only [A_proj, affineMatrixProj_def, affineMatrixOffset_def, Matrix.transpose_add,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_colProjPerp, hQinv_symm, Matrix.add_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, hM_perp, Matrix.mulVec_zero]
    rw [colProjPerp_mulVec_projPerp hM _, colProjPerp_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_zero, add_zero, hY_perp, Matrix.mulVec_smul, gramMatrix_inv_eq_smul hN hQ,
      Matrix.smul_mulVec, smul_smul, div_mul_cancel₀ _ hN0]
  let c_Q : Fin (t + 1) → ℝ := fun r ↦
    if h : r.val < t then ζ ⟨r.val, h⟩ * ampXi ρ A q₀ x₀ w f g r.val else -(ampXi ρ A q₀ x₀ w f g t)
  have hX_split : X.mulVec ζ - ampXi ρ A q₀ x₀ w f g t • ampQ ρ A q₀ x₀ w f g t =
      (∑ j : Fin t, ζ j • ampH ρ A q₀ x₀ w f g (j.val + 1)) + Q.mulVec c_Q := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.mulVec, dotProduct]
    have hX_sum : (∑ j : Fin t, X i j * ζ j) =
        (∑ j : Fin t, ζ j * ampH ρ A q₀ x₀ w f g (j.val + 1) i) +
          ∑ j : Fin t, (ζ j * ampXi ρ A q₀ x₀ w f g j.val) * ampQ ρ A q₀ x₀ w f g j.val i := by
      simp only [X, ampMatX_apply, add_mul, Finset.sum_add_distrib]
      rw [show (∑ j : Fin t, ampH ρ A q₀ x₀ w f g (j.val + 1) i * ζ j) =
            ∑ j : Fin t, ζ j * ampH ρ A q₀ x₀ w f g (j.val + 1) i from
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
        show (∑ j : Fin t, ampXi ρ A q₀ x₀ w f g j.val * ampQ ρ A q₀ x₀ w f g j.val i * ζ j) =
            ∑ j : Fin t, ζ j * ampXi ρ A q₀ x₀ w f g j.val * ampQ ρ A q₀ x₀ w f g j.val i from
          Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hQ_sum : (∑ r : Fin (t + 1), Q i r * c_Q r) =
        (∑ j : Fin t, (ζ j * ampXi ρ A q₀ x₀ w f g j.val) * ampQ ρ A q₀ x₀ w f g j.val i) -
          ampXi ρ A q₀ x₀ w f g t * ampQ ρ A q₀ x₀ w f g t i := by
      rw [Fin.sum_univ_castSucc, show (∑ j : Fin t, Q i j.castSucc * c_Q j.castSucc) =
          ∑ j : Fin t, (ζ j * ampXi ρ A q₀ x₀ w f g j.val) * ampQ ρ A q₀ x₀ w f g j.val i from
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [Q, ampMatQ_apply, Fin.val_castSucc, c_Q, j.isLt, ↓reduceDIte]; ring]
      simp only [Q, ampMatQ_apply, Fin.val_last, c_Q, lt_self_iff_false, ↓reduceDIte]
      rw [sub_eq_add_neg]; ring
    rw [hX_sum, hQ_sum]; ring
  calc A_projᵀ.mulVec (ampM ρ A q₀ x₀ w f g t) - ampXi ρ A q₀ x₀ w f g t • ampQ ρ A q₀ x₀ w f g t
      = (X.mulVec ζ - ampXi ρ A q₀ x₀ w f g t • ampQ ρ A q₀ x₀ w f g t) +
          A_projᵀ.mulVec m_perp := by rw [hm_split, Matrix.mulVec_add, hpar]; abel
    _ = _ := by rw [hX_split, hAt_perp, onsagerVecH_def, Matrix.mulVec_add]; abel

/-- Invertibility of `Q₁ᵀ * Q₁` for `0 < N` is equivalent to `vecInner q₀ q₀ ≠ 0`. -/
theorem isUnit_ampMatQ_one_det_iff {n N : ℕ} (hN : 0 < N) (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) :
    IsUnit ((ampMatQ ρ A q₀ x₀ w f g 1)ᵀ * ampMatQ ρ A q₀ x₀ w f g 1).det ↔
      vecInner q₀ q₀ ≠ 0 := by
  have hgram : gramMatrix (ampMatQ ρ A q₀ x₀ w f g 1) =
      Matrix.of fun _ _ : Fin 1 ↦ vecInner q₀ q₀ := by
    ext r s; fin_cases r; fin_cases s; simp [gramMatrix_apply]
  rw [← isUnit_gramMatrix_det_iff hN (ampMatQ ρ A q₀ x₀ w f g 1), hgram, Matrix.det_fin_one,
    Matrix.of_apply, isUnit_iff_ne_zero]

/-- Explicit `t = 0` scalar formula for `onsagerVecH ρ A q₀ x₀ w f g 0 0`. -/
theorem onsagerVecH_zero_zero {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) :
    onsagerVecH ρ A q₀ x₀ w f g 0 0 =
      ((n : ℝ) / (N : ℝ)) * (vecInner (ampB ρ A q₀ x₀ w f g 0) (ampM ρ A q₀ x₀ w f g 0) /
        vecInner q₀ q₀) - ampXi ρ A q₀ x₀ w f g 0 := by
  rw [onsagerVecH_def]
  have hQ₁ : gramMatrix (ampMatQ ρ A q₀ x₀ w f g 1) =
      Matrix.of fun _ _ : Fin 1 ↦ vecInner q₀ q₀ := by
    ext r s; fin_cases r; fin_cases s; simp [gramMatrix_apply]
  have hinv : (gramMatrix (ampMatQ ρ A q₀ x₀ w f g 1))⁻¹ =
      Matrix.of fun _ _ : Fin 1 ↦ (vecInner q₀ q₀)⁻¹ := by
    rw [hQ₁, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
    ext r s; fin_cases r; fin_cases s; simp
  simp only [projPerp_zero_cols, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lt_self_iff_false,
    ↓reduceDIte, hinv, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_zero]
  rw [Fin.sum_univ_one, Fin.val_zero]; ring

/-- Exact finite-dimensional Step 2 (`t = 0`) Frobenius-projected decomposition (`eq:2.1`). -/
theorem transpose_affineMatrixProj_mulVec_ampM_zero {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (ρ : ℝ) (A A_tilde : Matrix (Fin n) (Fin N) ℝ) (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ)
    (f g : ℕ → ℝ → ℝ → ℝ)
    (hQ₁ : IsUnit ((ampMatQ ρ A q₀ x₀ w f g 1)ᵀ * ampMatQ ρ A q₀ x₀ w f g 1).det) :
    let Q₁ := ampMatQ ρ A q₀ x₀ w f g 1
    let M₀ := ampMatM ρ A q₀ x₀ w f g 0
    let X₀ := ampMatX ρ A q₀ x₀ w f g 0
    let Y₁ := ampMatY ρ A q₀ x₀ w f g 1
    let A_proj := affineMatrixProj M₀ Q₁ X₀ Y₁ A_tilde
    (A_projᵀ.mulVec (ampM ρ A q₀ x₀ w f g 0) - ampXi ρ A q₀ x₀ w f g 0 • q₀ =
        (colProjPerp Q₁).mulVec (A_tildeᵀ.mulVec (ampM ρ A q₀ x₀ w f g 0)) +
          onsagerVecH ρ A q₀ x₀ w f g 0 0 • q₀) ∧
      (A_projᵀ.mulVec (ampM ρ A q₀ x₀ w f g 0) - ampXi ρ A q₀ x₀ w f g 0 • q₀ =
        A_tildeᵀ.mulVec (ampM ρ A q₀ x₀ w f g 0) -
          (colProj Q₁).mulVec (A_tildeᵀ.mulVec (ampM ρ A q₀ x₀ w f g 0)) +
          onsagerVecH ρ A q₀ x₀ w f g 0 0 • q₀) := by
  have h4 := transpose_affineMatrixProj_mulVec_ampM hn hN ρ A A_tilde q₀ x₀ w f g 0 (by simp) hQ₁
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, ampQ_zero, projPerp_zero_cols] at h4
  rw [show (ampMatQ ρ A q₀ x₀ w f g 1).mulVec (onsagerVecH ρ A q₀ x₀ w f g 0) =
    onsagerVecH ρ A q₀ x₀ w f g 0 0 • q₀ from by ext i; simp [Matrix.mulVec, dotProduct, mul_comm]]
    at h4
  exact ⟨by rw [colProjPerp_def, Matrix.sub_mulVec, Matrix.one_mulVec]; exact h4, h4⟩

/-- Distributional transfer (`IdentDistrib`) for the Step 3a Frobenius-projected AMP iterate. -/
theorem identDistrib_affineMatrixProj_mulVec_ampQ_succ {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (ρ : ℝ) (A₀ : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ)
    (hM : IsUnit ((ampMatM ρ A₀ q₀ x₀ w f g (t + 1))ᵀ * ampMatM ρ A₀ q₀ x₀ w f g (t + 1)).det)
    (hQ : IsUnit ((ampMatQ ρ A₀ q₀ x₀ w f g (t + 1))ᵀ * ampMatQ ρ A₀ q₀ x₀ w f g (t + 1)).det)
    {A_rv : Ω₁ → Matrix (Fin n) (Fin N) ℝ} {A_tilde : Ω₂ → Matrix (Fin n) (Fin N) ℝ}
    (h : IdentDistrib A_rv A_tilde P₁ P₂) :
    let M := ampMatM ρ A₀ q₀ x₀ w f g (t + 1)
    let Q := ampMatQ ρ A₀ q₀ x₀ w f g (t + 1)
    let X := ampMatX ρ A₀ q₀ x₀ w f g (t + 1)
    let Y := ampMatY ρ A₀ q₀ x₀ w f g (t + 1)
    let β := projCoeffs Q (ampQ ρ A₀ q₀ x₀ w f g (t + 1))
    let q_perp := projPerp Q (ampQ ρ A₀ q₀ x₀ w f g (t + 1))
    IdentDistrib
      (fun ω ↦ (affineMatrixProj M Q X Y (A_rv ω)).mulVec (ampQ ρ A₀ q₀ x₀ w f g (t + 1)) -
        ampLambda ρ A₀ q₀ x₀ w f g (t + 1) • ampM ρ A₀ q₀ x₀ w f g t)
      (fun ω ↦ (∑ j : Fin (t + 1), β j • ampB ρ A₀ q₀ x₀ w f g j.val) +
        (A_tilde ω).mulVec q_perp - (colProj M).mulVec ((A_tilde ω).mulVec q_perp) +
        M.mulVec (onsagerVecB ρ A₀ q₀ x₀ w f g)) P₁ P₂ := by
  intro M Q X Y β q_perp
  have hcont : Continuous (fun B : Matrix (Fin n) (Fin N) ℝ ↦ B.mulVec (ampQ ρ A₀ q₀ x₀ w f g
      (t + 1)) - ampLambda ρ A₀ q₀ x₀ w f g (t + 1) • ampM ρ A₀ q₀ x₀ w f g t) :=
    (continuous_id.matrix_mulVec continuous_const).sub continuous_const
  have hid := (identDistrib_affineMatrixProj M Q X Y h).comp hcont.measurable
  refine hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd (Eventually.of_forall fun ω ↦ ?_))
  simpa [affineMatrixProj_def, M, Q, X, Y, β, q_perp] using
    affineMatrixProj_mulVec_ampQ_succ hn hN ρ A₀ (A_tilde ω) q₀ x₀ w f g t hM hQ

/-- Distributional transfer (`IdentDistrib`) for the Step 4a Frobenius-projected AMP iterate. -/
theorem identDistrib_transpose_affineMatrixProj_mulVec_ampM {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (ρ : ℝ) (A₀ : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) (t : ℕ)
    (hM : IsUnit ((ampMatM ρ A₀ q₀ x₀ w f g t)ᵀ * ampMatM ρ A₀ q₀ x₀ w f g t).det)
    (hQ : IsUnit ((ampMatQ ρ A₀ q₀ x₀ w f g (t + 1))ᵀ * ampMatQ ρ A₀ q₀ x₀ w f g (t + 1)).det)
    {A_rv : Ω₁ → Matrix (Fin n) (Fin N) ℝ} {A_tilde : Ω₂ → Matrix (Fin n) (Fin N) ℝ}
    (h : IdentDistrib A_rv A_tilde P₁ P₂) :
    let M := ampMatM ρ A₀ q₀ x₀ w f g t
    let Q := ampMatQ ρ A₀ q₀ x₀ w f g (t + 1)
    let X := ampMatX ρ A₀ q₀ x₀ w f g t
    let Y := ampMatY ρ A₀ q₀ x₀ w f g (t + 1)
    let ζ := projCoeffs M (ampM ρ A₀ q₀ x₀ w f g t)
    let m_perp := projPerp M (ampM ρ A₀ q₀ x₀ w f g t)
    IdentDistrib
      (fun ω ↦ (affineMatrixProj M Q X Y (A_rv ω))ᵀ.mulVec (ampM ρ A₀ q₀ x₀ w f g t) -
        ampXi ρ A₀ q₀ x₀ w f g t • ampQ ρ A₀ q₀ x₀ w f g t)
      (fun ω ↦ (∑ j : Fin t, ζ j • ampH ρ A₀ q₀ x₀ w f g (j.val + 1)) +
        (A_tilde ω)ᵀ.mulVec m_perp - (colProj Q).mulVec ((A_tilde ω)ᵀ.mulVec m_perp) +
        Q.mulVec (onsagerVecH ρ A₀ q₀ x₀ w f g t)) P₁ P₂ := by
  intro M Q X Y ζ m_perp
  have hcont : Continuous (fun B : Matrix (Fin n) (Fin N) ℝ ↦ Bᵀ.mulVec (ampM ρ A₀ q₀ x₀ w f g t) -
      ampXi ρ A₀ q₀ x₀ w f g t • ampQ ρ A₀ q₀ x₀ w f g t) :=
    ((continuous_id.matrix_transpose).matrix_mulVec continuous_const).sub continuous_const
  have hid := (identDistrib_affineMatrixProj M Q X Y h).comp hcont.measurable
  refine hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd (Eventually.of_forall fun ω ↦ ?_))
  simpa [affineMatrixProj_def, M, Q, X, Y, ζ, m_perp] using
    transpose_affineMatrixProj_mulVec_ampM hn hN ρ A₀ (A_tilde ω) q₀ x₀ w f g t hM hQ

/-! ### Part C: Unconditional Single-Matrix Step 1 (`t = 0`) Universality -/

/-- Step 1a: at `t = 0`, `projPerp` is trivial and `ampB ... 0 = A.mulVec (projPerp ...)`. -/
theorem ampB_zero_eq_projPerp {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) :
    projPerp (ampMatQ ρ A q₀ x₀ w f g 0) q₀ = q₀ ∧
      ampB ρ A q₀ x₀ w f g 0 = A.mulVec (projPerp (ampMatQ ρ A q₀ x₀ w f g 0) q₀) := by simp

/-- Step 1b: at `t = 0`, the `(2 + 2 * α)`-moment average of `projPerp` equals that of `q₀`. -/
theorem vecLpSum_projPerp_ampMatQ_zero {n N : ℕ} (ρ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (q₀ x₀ : Fin N → ℝ) (w : Fin n → ℝ) (f g : ℕ → ℝ → ℝ → ℝ) (α : ℝ) :
    (N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (projPerp (ampMatQ ρ A q₀ x₀ w f g 0) q₀) =
      (N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) q₀ := by simp

/-- Step 1c: a.s. convergence $\langle \mathbf{b}^0, \mathbf{b}^0 \rangle \to \sigma_0^2$. -/
theorem ae_tendsto_vecInner_ampB_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M σ₀ C_q c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ)) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (q₀ x₀ : (N : ℕ) → Fin (N_dim N) → ℝ) (w : (N : ℕ) → Fin (n N) → ℝ) (f g : ℕ → ℝ → ℝ → ℝ)
    (hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 (ρ * σ₀ ^ 2)))
    (hq_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ vecInner (ampB ρ (A N ω) (q₀ N) (x₀ N) (w N) f g 0)
        (ampB ρ (A N ω) (q₀ N) (x₀ N) (w N) f g 0))
      atTop (𝓝 (σ₀ ^ 2)) := by
  have hsq : (Real.sqrt ρ * σ₀) ^ 2 = ρ * σ₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ.le]
  have hdiv : (Real.sqrt ρ * σ₀) ^ 2 / ρ = σ₀ ^ 2 := by rw [hsq, mul_div_cancel_left₀ _ hρ.ne']
  have hres := ae_tendsto_vecInner_mulVec_self hρ hα hc₀ hn_lin hN_dim hratio A hA q₀
    (hsq.symm ▸ hq_sq) hq_lp
  rw [hdiv] at hres; simpa only [ampB_zero] using hres

/-- Step 1c: empirical law weak convergence of `ampB ... 0` to `gaussianReal 0 (σ₀ ^ 2)`. -/
theorem tendsto_probabilityMeasure_empiricalLaw_ampB_zero
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} (hn_pos : ∀ N, 0 < n N) {ρ α M σ₀ C_q : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N))
    (q₀ x₀ : (N : ℕ) → Fin (N_dim N) → ℝ) (w : (N : ℕ) → Fin (n N) → ℝ) (f g : ℕ → ℝ → ℝ → ℝ)
    (hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 (ρ * σ₀ ^ 2)))
    (hq_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) :
    have : ∀ N, IsProbabilityMeasure
        (empiricalLaw (P N) (fun ω ↦ ampB ρ (A N ω) (q₀ N) (x₀ N) (w N) f g 0)) := fun N ↦
      isProbabilityMeasure_empiricalLaw (hn_pos N) fun i ↦ by
        simp_rw [ampB_zero]
        exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          ((hA N).1 i j).aemeasurable.mul_const (q₀ N j)
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨empiricalLaw (P N) (fun ω ↦ ampB ρ (A N ω) (q₀ N) (x₀ N) (w N) f g 0),
        inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (Real.toNNReal (σ₀ ^ 2)), inferInstance⟩) := by
  have hsq : (Real.sqrt ρ * σ₀) ^ 2 = ρ * σ₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ.le]
  have hdiv : (Real.sqrt ρ * σ₀) ^ 2 / ρ = σ₀ ^ 2 := by rw [hsq, mul_div_cancel_left₀ _ hρ.ne']
  have hres := tendsto_probabilityMeasure_empiricalLaw_mulVec hn_pos hρ hα hN_dim hratio A hA q₀
    (hsq.symm ▸ hq_sq) hq_lp
  rw [hdiv] at hres; simpa only [ampB_zero] using hres

private lemma rpow_le_one_add_local {x p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    |x| ^ p ≤ 1 + |x| ^ q := by
  rcases le_or_gt |x| 1 with h | h
  · linarith [(Real.rpow_le_rpow (abs_nonneg _) h hp0).trans_eq (one_rpow _),
      Real.rpow_nonneg (abs_nonneg x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le h.le hpq]

private lemma iIndepFun_matrix_rows_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M : ℝ} {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) :
    iIndepFun (fun i : Fin n ↦ fun ω j ↦ A ω i j) P := by
  let ν : Fin n × Fin N → Measure ℝ := fun p ↦ P.map (fun ω ↦ A ω p.1 p.2)
  have hae (q : Fin n × Fin N) : AEMeasurable (fun ω ↦ A ω q.1 q.2) P := (hA.1 q.1 q.2).aemeasurable
  have : ∀ q, IsProbabilityMeasure (ν q) := fun q ↦ ⟨by rw [Measure.map_apply_of_aemeasurable
    (hae q) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin N ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin n) (Fin N))).symm.trans (MeasurableEquiv.piCurry fun _ _ ↦ ℝ)
  have hmpe : MeasurePreserving e (Measure.pi ν)
      (Measure.pi fun i : Fin n ↦ Measure.pi fun j : Fin N ↦ ν (i, j)) :=
    (TauCeti.measurePreserving_piCurry fun i j ↦ ν (i, j)).comp
      ((MeasureTheory.measurePreserving_piCongrLeft ν
        (Equiv.sigmaEquivProd (Fin n) (Fin N))).symm _)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ AEMeasurable.of_eval fun j ↦ hae (i, j)).mpr ?_
  rw [show (fun ω (i : Fin n) (j : Fin N) ↦ A ω i j) = e ∘ (fun ω q ↦ A ω q.1 q.2) from rfl,
    ← e.measurable.aemeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval hae),
    hA.2.1.map_fun_eq_pi_map hae, hmpe.map_eq]
  exact congrArg Measure.pi (funext fun i ↦ (hA.2.1.precomp (g := fun j ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.injEq i _ i _).mp h |>.2)).map_fun_eq_pi_map (fun j ↦ hae (i, j))
    |>.symm)

private lemma tendsto_atTop_of_div_local {n N_dim : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hN : Tendsto N_dim atTop atTop)
    (hrat : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ)) :
    Tendsto n atTop atTop := by
  rw [tendsto_atTop]; intro b; obtain ⟨M, hM⟩ := exists_nat_gt ((2 / ρ) * (b : ℝ))
  filter_upwards [(tendsto_order.mp hrat).1 (ρ / 2) (half_lt_self hρ),
    hN.eventually (eventually_ge_atTop (max M 1))] with N hratN hNN
  have h1 : (b : ℝ) < (ρ / 2) * (N_dim N : ℝ) := by
    have := mul_lt_mul_of_pos_left (hM.trans_le (Nat.cast_le.mpr ((le_max_left M 1).trans hNN)))
      (half_pos hρ)
    rwa [← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self hρ.ne', one_mul] at this
  exact Nat.cast_le.mp (h1.trans ((lt_div_iff₀ (Nat.cast_pos.mpr
    ((le_max_right M 1).trans hNN))).mp hratN)).le

private lemma mulVec_row_rpow_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M σ₀ C_q : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N)) (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 (ρ * σ₀ ^ 2)))
    (hq_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q) :
    let p_A : ℝ := 2 + 2 * α
    (∀ N (i : Fin (n N)), MemLp (fun ω ↦ ((A N ω).mulVec (q₀ N)) i) (ENNReal.ofReal p_A) P) ∧
    ∃ B_b : ℝ, 0 ≤ B_b ∧ ∀ᶠ N in atTop, ∀ i : Fin (n N),
      ∫ ω, |((A N ω).mulVec (q₀ N)) i| ^ p_A ∂P ≤ B_b := by
  intro p_A; have hp2 : 2 ≤ p_A := by dsimp [p_A]; linarith
  have hp0 : 0 < p_A := by linarith
  have hmem : ∀ N (i : Fin (n N)),
      MemLp (fun ω ↦ ((A N ω).mulVec (q₀ N)) i) (ENNReal.ofReal p_A) P := fun N i ↦ by
    rw [show (fun ω ↦ ((A N ω).mulVec (q₀ N)) i) = fun ω ↦ ∑ j : Fin (N_dim N),
        q₀ N j * A N ω i j by ext; simp [Matrix.mulVec, dotProduct, mul_comm]]
    refine memLp_finsetSum Finset.univ fun j _ ↦ ((integrable_norm_rpow_iff ((hA N).1 i j)
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_).const_mul _
    rw [ENNReal.toReal_ofReal hp0.le]; simpa [Real.norm_eq_abs] using ((hA N).2.2.2.2 i j).1
  refine ⟨hmem, ?_⟩
  let V N := (n N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (q₀ N j) ^ 2
  let L N := max M 0 * (n N : ℝ) ^ (-(1 + α)) * vecLpSum p_A (q₀ N)
  let K : ℝ := rosenthalMaxConst p_A
  have hK0 : 0 ≤ K := rosenthalMaxConst_nonneg hp2
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_of_div_local hρ hN_dim hratio
  have hV_lim : Tendsto V atTop (𝓝 (σ₀ ^ 2)) := by
    have h1 := (hratio.inv₀ hρ.ne').mul hq_sq; rw [inv_mul_cancel_left₀ hρ.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [hN_dim.eventually (eventually_ge_atTop 1)] with N hN1
    dsimp [V]; rw [vecSecondMoment_def]; field_simp [(Nat.cast_pos.mpr hN1).ne']
  have hL_lim : Tendsto L atTop (𝓝 0) := by
    let Ck := max M 0 * max C_q 0
    have hdom : Tendsto (fun N ↦ Ck * ((n N : ℝ) / (N_dim N : ℝ))⁻¹ * (n N : ℝ) ^ (-α))
        atTop (𝓝 0) := by
      simpa using ((hratio.inv₀ hρ.ne').const_mul Ck).mul (((tendsto_rpow_neg_atTop
        (zero_lt_one.trans hα)).comp tendsto_natCast_atTop_atTop).comp hn_top)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (le_max_right M 0)
      (by positivity)) (vecLpSum_nonneg _ _)) ?_ hdom
    filter_upwards [hq_lp, hn_top.eventually (eventually_ge_atTop 1),
      hN_dim.eventually (eventually_ge_atTop 1)] with N hqlp hn1 hN1
    have hnp : (0 : ℝ) < n N := Nat.cast_pos.mpr hn1
    have hNp : (0 : ℝ) < N_dim N := Nat.cast_pos.mpr hN1
    have hlp : vecLpSum p_A (q₀ N) ≤ max C_q 0 * (N_dim N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left (hqlp.trans (le_max_left C_q 0)) hNp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNp.ne', one_mul, mul_comm (N_dim N : ℝ)] at hm
    calc L N ≤ max M 0 * (n N : ℝ) ^ (-(1 + α)) * (max C_q 0 * (N_dim N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlp (mul_nonneg (le_max_right M 0) (by positivity))
      _ = Ck * ((n N : ℝ) / (N_dim N : ℝ))⁻¹ * (n N : ℝ) ^ (-α) := by
          dsimp [Ck]; rw [show (n N : ℝ) ^ (-(1 + α)) = (n N : ℝ)⁻¹ * (n N : ℝ) ^ (-α) by
            rw [← Real.rpow_neg_one (n N : ℝ), ← Real.rpow_add hnp]; congr 1; ring,
            inv_div, div_eq_mul_inv]; ring
  refine ⟨K * max ((σ₀ ^ 2 + 1) ^ (p_A / 2)) 1, mul_nonneg hK0 (le_max_of_le_right zero_le_one), ?_⟩
  filter_upwards [(tendsto_order.mp hV_lim).2 (σ₀ ^ 2 + 1) (by linarith),
    (tendsto_order.mp hL_lim).2 1 zero_lt_one] with N hVN hLN i
  let Xj : Fin (N_dim N) → Ω → ℝ := fun j ω ↦ q₀ N j * A N ω i j
  have hXind : iIndepFun Xj P := ((hA N).2.1.precomp (g := fun j ↦ (i, j))
    fun _ _ h ↦ (Prod.mk.injEq i _ i _).mp h |>.2).comp (fun j x ↦ q₀ N j * x) fun _ ↦ by fun_prop
  have hXmean (j) : ∫ ω, Xj j ω ∂P = 0 := by
    rw [show Xj j = fun ω ↦ q₀ N j * A N ω i j from rfl, integral_const_mul,
      (hA N).2.2.1 i j, mul_zero]
  have hXLp (j) : MemLp (Xj j) (ENNReal.ofReal p_A) P := by
    refine ((integrable_norm_rpow_iff ((hA N).1 i j) (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).mp ?_).const_mul _
    rw [ENNReal.toReal_ofReal hp0.le]; simpa [Real.norm_eq_abs] using ((hA N).2.2.2.2 i j).1
  have hV_eq : ∑ j : Fin (N_dim N), ∫ ω, (Xj j ω) ^ 2 ∂P = V N := by
    simp_rw [Xj, mul_pow, integral_const_mul, (hA N).2.2.2.1 i _, mul_comm _ (n N : ℝ)⁻¹,
      ← Finset.mul_sum]; rfl
  have hL_le : ∑ j : Fin (N_dim N), ∫ ω, |Xj j ω| ^ p_A ∂P ≤ L N := by
    refine (Finset.sum_le_sum fun j _ ↦ show ∫ ω, |Xj j ω| ^ p_A ∂P ≤
        max M 0 * (n N : ℝ) ^ (-(1 + α)) * |q₀ N j| ^ p_A by
      rw [show (fun ω ↦ |Xj j ω| ^ p_A) = fun ω ↦ |q₀ N j| ^ p_A * |A N ω i j| ^ p_A by
          ext; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)],
        integral_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (((hA N).2.2.2.2 i j).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))) (by positivity)).trans_eq ?_
    dsimp [L]; rw [← Finset.mul_sum, vecLpSum_def]
  have hros := integral_rpow_sum_rosenthal hp2 hXind hXmean hXLp
  have hsum (ω) : ∑ j : Fin (N_dim N), Xj j ω = ((A N ω).mulVec (q₀ N)) i := by
    simp [Xj, Matrix.mulVec, dotProduct, mul_comm]
  simp_rw [hsum] at hros; rw [hV_eq] at hros
  exact hros.trans (mul_le_mul_of_nonneg_left (max_le_max (Real.rpow_le_rpow
    (by dsimp [V]; positivity) hVN.le (by positivity)) (hL_le.trans hLN.le)) hK0)

private noncomputable def rowSup {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  ((Finset.univ.sup fun i ↦ Real.toNNReal (f i) : ℝ≥0) : ℝ)

private lemma rowSup_nonneg {m : ℕ} (f : Fin m → ℝ) : 0 ≤ rowSup f := NNReal.coe_nonneg _

private lemma le_rowSup {m : ℕ} {f : Fin m → ℝ} (i : Fin m) : f i ≤ rowSup f :=
  (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ Real.toNNReal (f j)) (Finset.mem_univ i)))

private lemma exists_le_rowSup {m : ℕ} {f : Fin m → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ε ≤ rowSup f) :
    ∃ i : Fin m, ε ≤ f i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rowSup] at h; linarith
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ Real.toNNReal (f i))
    have hpos : 0 < Real.toNNReal (f i) := by
      rw [← NNReal.coe_pos]; exact hε.trans_le (h.trans_eq (by simp [rowSup, hi]))
    exact ⟨i, h.trans_eq (by simp [rowSup, hi, Real.coe_toNNReal _ (Real.toNNReal_pos.mp hpos).le])⟩

private lemma abs_integral_sub_le_of_uc {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {g : Ω₀ → ℝ} {χ : ℝ × ℝ → ℝ} {f_star : ℝ → ℝ} {w₀ ε₀ : ℝ}
    (hg : AEStronglyMeasurable g μ) (hf_cont : Continuous f_star)
    (hg_int : Integrable (fun ω ↦ χ (g ω, w₀)) μ) (hf_int : Integrable (fun ω ↦ f_star (g ω)) μ)
    (hunif : ∀ b, |χ (b, w₀) - f_star b| ≤ ε₀) :
    |∫ ω, χ (g ω, w₀) ∂μ - ∫ x, f_star x ∂(μ.map g)| ≤ ε₀ := by
  rw [integral_map hg.aemeasurable hf_cont.aestronglyMeasurable, ← integral_sub hg_int hf_int]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hg_int.sub hf_int).abs
    (integrable_const ε₀) fun ω ↦ hunif (g ω)).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

private lemma tendsto_sup_abs_integral_cutoff_sub_gaussian
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} {ρ α M σ₀ C_q : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N)) (q₀ : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 (ρ * σ₀ ^ 2)))
    (hq_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q)
    (w : (N : ℕ) → Fin (n N) → ℝ) {χ : ℝ × ℝ → ℝ} (hχ_cont : Continuous χ)
    (hχ_supp : HasCompactSupport χ) :
    Tendsto (fun N ↦ rowSup fun i : Fin (n N) ↦
        |∫ ω, χ (((A N ω).mulVec (q₀ N)) i, w N i) ∂(P N) -
          ∫ z, χ (σ₀ * z, w N i) ∂gaussianReal 0 1|) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hχ_supp.isCompact.exists_bound_of_continuousOn
    (continuous_abs.comp continuous_snd).continuousOn
  let R : ℝ := max R₀ 0
  have hχ_van : ∀ p : ℝ × ℝ, R < |p.2| → χ p = 0 := fun p hp ↦ by
    by_contra hne
    have hbd := hR₀ p (subset_tsupport χ (Function.mem_support.mpr hne))
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs] at hbd
    exact (hbd.trans (le_max_left R₀ 0)).not_gt hp
  obtain ⟨C₀, hC₀⟩ := hχ_supp.isCompact.exists_bound_of_continuousOn hχ_cont.continuousOn
  let C_χ : ℝ := max C₀ 0
  have hχ_bd : ∀ p : ℝ × ℝ, |χ p| ≤ C_χ := fun p ↦ by
    by_cases hp : p ∈ tsupport χ
    · exact (hC₀ p hp).trans (le_max_left C₀ 0)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact le_max_right C₀ 0
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot; rcases hnot with ⟨ε, hε, hfr⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr
    fun N₀ ↦ let ⟨N, hN, hd⟩ := hfr N₀
    ⟨N, hN, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (rowSup_nonneg _)] at hd⟩)
  choose idx hidx using fun k ↦ exists_le_rowSup hε (hφ k)
  have hw_bd : ∀ k, w (φ k) (idx k) ∈ Set.Icc (-R) R := fun k ↦ by
    rw [Set.mem_Icc, ← abs_le]; by_contra hgt
    have h0 : ∀ b : ℝ, χ (b, w (φ k) (idx k)) = 0 := fun b ↦ hχ_van _ (lt_of_not_ge hgt)
    have h1 := hidx k; simp [h0] at h1; linarith
  obtain ⟨w_star, -, ψ, hψ_mono, hw_lim⟩ := isCompact_Icc.tendsto_subseq hw_bd
  let η : ℕ → ℕ := φ ∘ ψ; have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  let j : (k : ℕ) → Fin (n (η k)) := fun k ↦ idx (ψ k)
  have hsq : (Real.sqrt ρ * σ₀) ^ 2 = ρ * σ₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ.le]
  have hdiv : (Real.sqrt ρ * σ₀) ^ 2 / ρ = σ₀ ^ 2 := by rw [hsq, mul_div_cancel_left₀ _ hρ.ne']
  have hclt := tendsto_probabilityMeasure_mulVec_entry hρ hα (hN_dim.comp hη_mono.tendsto_atTop)
    (hratio.comp hη_mono.tendsto_atTop) (fun k ↦ A (η k)) (fun k ↦ hA (η k)) (fun k ↦ q₀ (η k))
    (hsq.symm ▸ hq_sq.comp hη_mono.tendsto_atTop) (hη_mono.tendsto_atTop.eventually hq_lp) j
  rw [hdiv] at hclt
  let f_star (b : ℝ) : ℝ := χ (b, w_star)
  have hf_cont : Continuous f_star := hχ_cont.comp (continuous_id.prodMk continuous_const)
  have hint_f := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hclt)
    (BoundedContinuousFunction.ofNormedAddCommGroup f_star hf_cont C_χ fun b ↦ hχ_bd (b, w_star))
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hχ_supp.uniformContinuous_of_continuous hχ_cont) (ε / 4) (by linarith)
  obtain ⟨k, hk_w, hk_c⟩ := ((Metric.tendsto_nhds.mp hw_lim δ hδ).and
    (Metric.tendsto_nhds.mp hint_f (ε / 4) (by linarith))).exists
  change dist (w (η k) (j k)) w_star < δ at hk_w
  simp only [ProbabilityMeasure.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    Real.dist_eq] at hk_c
  let Y : Ω (η k) → ℝ := fun ω ↦ ((A (η k) ω).mulVec (q₀ (η k))) (j k)
  have hY_ae : AEStronglyMeasurable Y (P (η k)) := Finset.aestronglyMeasurable_fun_sum Finset.univ
    fun m _ ↦ ((hA (η k)).1 (j k) m).mul_const (q₀ (η k) m)
  have hunif (b : ℝ) : |χ (b, w (η k) (j k)) - f_star b| ≤ ε / 4 :=
    (hδ_uc (by simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hk_w)).le
  have herr_P := abs_integral_sub_le_of_uc hY_ae hf_cont
    ((integrable_const C_χ).mono' ((hχ_cont.comp (continuous_id.prodMk
      continuous_const)).measurable.comp_aemeasurable hY_ae.aemeasurable).aestronglyMeasurable
      (.of_forall fun _ ↦ hχ_bd _))
    ((integrable_const C_χ).mono' (hf_cont.measurable.comp_aemeasurable
      hY_ae.aemeasurable).aestronglyMeasurable (.of_forall fun _ ↦ hχ_bd _)) hunif
  have herr_G : |∫ z, χ (σ₀ * z, w (η k) (j k)) ∂gaussianReal 0 1 -
      ∫ x, f_star x ∂gaussianReal 0 (Real.toNNReal (σ₀ ^ 2))| ≤ ε / 4 := by
    have hgm : Measure.map (fun x : ℝ ↦ σ₀ * x) (gaussianReal 0 1) =
        gaussianReal 0 (Real.toNNReal (σ₀ ^ 2)) :=
      (gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) σ₀).trans
        (congrArg₂ gaussianReal (mul_zero σ₀)
          (Subtype.ext (by simp [Real.coe_toNNReal _ (sq_nonneg σ₀)])))
    have hsm : Continuous (fun z : ℝ ↦ σ₀ * z) := by fun_prop
    simpa only [hgm] using
      abs_integral_sub_le_of_uc (μ := gaussianReal 0 1) hsm.aestronglyMeasurable hf_cont
      ((integrable_const C_χ).mono' (hχ_cont.comp (hsm.prodMk
        continuous_const)).aestronglyMeasurable (.of_forall fun _ ↦ hχ_bd _))
      ((integrable_const C_χ).mono' (hf_cont.comp hsm).aestronglyMeasurable
        (.of_forall fun _ ↦ hχ_bd _)) hunif
  have htri : |∫ ω, χ (Y ω, w (η k) (j k)) ∂(P (η k)) -
      ∫ z, χ (σ₀ * z, w (η k) (j k)) ∂gaussianReal 0 1| < ε := by
    linarith [abs_sub_le (∫ ω, χ (Y ω, w (η k) (j k)) ∂(P (η k)))
        (∫ x, f_star x ∂((P (η k)).map Y)) (∫ z, χ (σ₀ * z, w (η k) (j k)) ∂gaussianReal 0 1),
      abs_sub_le (∫ x, f_star x ∂((P (η k)).map Y))
        (∫ x, f_star x ∂gaussianReal 0 (Real.toNNReal (σ₀ ^ 2)))
        (∫ z, χ (σ₀ * z, w (η k) (j k)) ∂gaussianReal 0 1),
      abs_sub_comm (∫ z, χ (σ₀ * z, w (η k) (j k)) ∂gaussianReal 0 1)
        (∫ x, f_star x ∂gaussianReal 0 (Real.toNNReal (σ₀ ^ 2)))]
  exact htri.not_ge (hidx (ψ k))

private lemma rpow_three_poly_le {C p κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ b w, |φ b w| ≤ C * (1 + |b| ^ p + |w| ^ p)) (b w₀ : ℝ) :
    |φ b w₀| ^ (2 + κ) ≤
      C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ) * (1 + |b| ^ ((2 + κ) * p) + |w₀| ^ ((2 + κ) * p)) := by
  have h1 := (Real.rpow_le_rpow (abs_nonneg _) (hφ b w₀) (by linarith : 0 ≤ 2 + κ)).trans_eq
    (Real.mul_rpow hC (by positivity))
  let v : Fin 3 → ℝ := ![1, |b| ^ p, |w₀| ^ p]
  have hv_sum : ∑ k : Fin 3, v k = 1 + |b| ^ p + |w₀| ^ p := by
    simp [v, Fin.sum_univ_three, add_assoc]
  have hv_lp : vecLpSum (2 + κ) v = 1 + |b| ^ ((2 + κ) * p) + |w₀| ^ ((2 + κ) * p) := by
    rw [vecLpSum_def, Fin.sum_univ_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_one, one_rpow,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), ← Real.rpow_mul (abs_nonneg _),
      mul_comm p (2 + κ), add_assoc]
  have h3 := rpow_abs_sum_le_card_rpow_mul_vecLpSum (by linarith : 1 ≤ 2 + κ) v
  rw [hv_sum, abs_of_nonneg (by positivity), hv_lp, show (2 + κ - 1) = 1 + κ by ring] at h3
  simp only [Nat.cast_ofNat] at h3
  exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))

private noncomputable def cutoffHat (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

private lemma poly_cutoff_tail_le {C p p_A q R δ₀ : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hR1 : 1 ≤ R)
    (hδ₀ : 0 < δ₀) (hpδ_pA : p + δ₀ ≤ p_A) (hpδ_q : p + δ₀ ≤ q) {φ : ℝ → ℝ → ℝ}
    (hφ_poly : ∀ b w, |φ b w| ≤ C * (1 + |b| ^ p + |w| ^ p)) (b w₀ : ℝ) :
    |φ b w₀ - φ b w₀ * cutoffHat R b * cutoffHat R w₀| ≤
      3 * C * R ^ (-δ₀) * (2 + |b| ^ p_A + |w₀| ^ q) := by
  by_cases hbw : |b| ≤ R ∧ |w₀| ≤ R
  · have h1 : cutoffHat R b = 1 := by
      dsimp [cutoffHat]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have h2 : cutoffHat R w₀ = 1 := by
      dsimp [cutoffHat]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [h1, h2, mul_one, mul_one, sub_self, abs_zero]; positivity
  · have hgt : R < max |b| |w₀| := by
      rw [not_and_or, not_le, not_le] at hbw
      exact hbw.elim (lt_max_of_lt_left ·) (lt_max_of_lt_right ·)
    have h0M : 0 < max |b| |w₀| := zero_lt_one.trans_le (hR1.trans hgt.le)
    have h01 (x : ℝ) : cutoffHat R x ∈ Set.Icc 0 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hprod_nn : 0 ≤ 1 - cutoffHat R b * cutoffHat R w₀ := sub_nonneg.mpr
      ((mul_le_mul (h01 b).2 (h01 w₀).2 (h01 w₀).1 zero_le_one).trans_eq (one_mul 1))
    have hprod_le : 1 - cutoffHat R b * cutoffHat R w₀ ≤ 1 :=
      sub_le_self _ (mul_nonneg (h01 b).1 (h01 w₀).1)
    have h1bw : 1 + |b| ^ p + |w₀| ^ p ≤ 3 * (max |b| |w₀|) ^ p := by
      have := Real.one_le_rpow (hR1.trans hgt.le) hp0.le
      have := Real.rpow_le_rpow (abs_nonneg b) (le_max_left |b| |w₀|) hp0.le
      have := Real.rpow_le_rpow (abs_nonneg w₀) (le_max_right |b| |w₀|) hp0.le; linarith
    have hmul1 : (max |b| |w₀|) ^ p ≤ R ^ (-δ₀) * (max |b| |w₀|) ^ (p + δ₀) := calc
      (max |b| |w₀|) ^ p = R ^ (-δ₀) * (R ^ δ₀ * (max |b| |w₀|) ^ p) := by
          rw [← mul_assoc, ← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ R ^ (-δ₀) * ((max |b| |w₀|) ^ δ₀ * (max |b| |w₀|) ^ p) := by gcongr
      _ = R ^ (-δ₀) * (max |b| |w₀|) ^ (p + δ₀) := by rw [← Real.rpow_add h0M, add_comm δ₀ p]
    have hmax_add : (max |b| |w₀|) ^ (p + δ₀) ≤ 2 + |b| ^ p_A + |w₀| ^ q := by
      have hb1 := rpow_le_one_add_local (x := b) (by linarith) hpδ_pA
      have hw1 := rpow_le_one_add_local (x := w₀) (by linarith) hpδ_q
      rcases le_total |b| |w₀| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg b) p_A]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg w₀) q]
    have hRnn : 0 ≤ R ^ (-δ₀) := Real.rpow_nonneg (by linarith) _
    calc |φ b w₀ - φ b w₀ * cutoffHat R b * cutoffHat R w₀|
        = |φ b w₀| * (1 - cutoffHat R b * cutoffHat R w₀) := by
          rw [show φ b w₀ - φ b w₀ * cutoffHat R b * cutoffHat R w₀ =
            φ b w₀ * (1 - cutoffHat R b * cutoffHat R w₀) by ring, abs_mul, abs_of_nonneg hprod_nn]
      _ ≤ |φ b w₀| := (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)).trans_eq (mul_one _)
      _ ≤ C * (1 + |b| ^ p + |w₀| ^ p) := hφ_poly b w₀
      _ ≤ C * (3 * (max |b| |w₀|) ^ p) := mul_le_mul_of_nonneg_left h1bw hC
      _ ≤ C * (3 * (R ^ (-δ₀) * (max |b| |w₀|) ^ (p + δ₀))) := by gcongr
      _ ≤ C * (3 * (R ^ (-δ₀) * (2 + |b| ^ p_A + |w₀| ^ q))) := by gcongr
      _ = 3 * C * R ^ (-δ₀) * (2 + |b| ^ p_A + |w₀| ^ q) := by ring

private lemma abs_integral_cutoff_sub_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {g : Ω₀ → ℝ} {φ : ℝ → ℝ → ℝ} {χ : ℝ × ℝ → ℝ}
    {C p p_A q R δ₀ C_χ w₀ B₀ : ℝ} (hC : 0 ≤ C) (hp0 : 0 < p) (hR1 : 1 ≤ R) (hδ₀ : 0 < δ₀)
    (hpδ_pA : p + δ₀ ≤ p_A) (hpδ_q : p + δ₀ ≤ q)
    (hφ_poly : ∀ b w, |φ b w| ≤ C * (1 + |b| ^ p + |w| ^ p))
    (hχ_eq : χ = fun u : ℝ × ℝ ↦ φ u.1 u.2 * cutoffHat R u.1 * cutoffHat R u.2)
    (hχ_cont : Continuous χ) (hC_χ : ∀ u, |χ u| ≤ C_χ) (hg_m : AEStronglyMeasurable g μ)
    (hφ_i : Integrable (fun ω ↦ φ (g ω) w₀) μ) (hg_pA : Integrable (fun ω ↦ |g ω| ^ p_A) μ)
    (hB₀ : ∫ ω, |g ω| ^ p_A ∂μ ≤ B₀) :
    |∫ ω, φ (g ω) w₀ ∂μ - ∫ ω, χ (g ω, w₀) ∂μ| ≤ 3 * C * R ^ (-δ₀) * (2 + B₀ + |w₀| ^ q) := by
  have hχ_i : Integrable (fun ω ↦ χ (g ω, w₀)) μ := (integrable_const C_χ).mono'
    ((hχ_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp_aemeasurable
      hg_m.aemeasurable).aestronglyMeasurable (.of_forall fun _ ↦ hC_χ _)
  rw [← integral_sub hφ_i hχ_i]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hφ_i.sub hχ_i).abs
    (((integrable_const (2 + |w₀| ^ q)).add hg_pA).const_mul (3 * C * R ^ (-δ₀))) fun ω ↦ by
      rw [hχ_eq]
      exact (poly_cutoff_tail_le hC hp0 hR1 hδ₀ hpδ_pA hpδ_q hφ_poly (g ω) w₀).trans_eq
        (by dsimp; ring)).trans ?_)
  rw [integral_const_mul]
  dsimp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hg_pA, integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by linarith) _))

/-- Step 1d: a.s. empirical-average convergence at `t = 0` for any continuous polynomially
bounded test function `φ` (`|φ b w| ≤ C * (1 + |b|^p + |w|^p)` with `0 < p < 1 + α`). -/
theorem ae_tendsto_avg_continuous_poly_ampB_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M σ₀ C_q C_w c₀ C p q : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ)) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (q₀ x₀ : (N : ℕ) → Fin (N_dim N) → ℝ) (w : (N : ℕ) → Fin (n N) → ℝ) (f g : ℕ → ℝ → ℝ → ℝ)
    (hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 (ρ * σ₀ ^ 2)))
    (hq_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q)
    (hp0 : 0 < p) (hp_lt : p < 1 + α) (hq : 2 * p < q) (hC : 0 ≤ C)
    (hw_lp : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * vecLpSum q (w N) ≤ C_w)
    (φ : ℝ → ℝ → ℝ) (hφ_cont : Continuous (fun u : ℝ × ℝ ↦ φ u.1 u.2))
    (hφ_poly : ∀ b w, |φ b w| ≤ C * (1 + |b| ^ p + |w| ^ p))
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W]
    (hw_weak : ∀ ψ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N)) atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N), φ (ampB ρ (A N ω) (q₀ N) (x₀ N)
      (w N) f g 0 i) (w N i)) atTop
      (𝓝 (∫ u : ℝ × ℝ, φ (σ₀ * u.1) u.2 ∂((gaussianReal 0 1).prod μ_W))) := by
  let b : (N : ℕ) → Ω → Fin (n N) → ℝ := fun N ω ↦ (A N ω).mulVec (q₀ N)
  rcases mulVec_row_rpow_moment_bound hρ hα hN_dim hratio A hA q₀ hq_sq hq_lp with
    ⟨hb_mem, B_b, hB_b, hB_ev⟩
  let p_A : ℝ := 2 + 2 * α; have hpA0 : 0 < p_A := by dsimp [p_A]; linarith
  let κ : ℝ := min (1 / 2) (min ((1 + α - p) / (2 * p)) ((q - 2 * p) / (2 * p)))
  have hκ0 : 0 < κ := lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity))
    (div_pos (by linarith) (by positivity)))
  have hκ1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let r : ℝ := (2 + κ) * p
  have hr_le_pA : r ≤ p_A := by
    have h1 : κ ≤ (1 + α - p) / (2 * p) := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity)).mp h1; dsimp [r, p_A]; nlinarith
  have hr_le_q : r ≤ q := by
    have h2 : κ ≤ (q - 2 * p) / (2 * p) := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity)).mp h2; dsimp [r]; nlinarith
  have hb_int {s : ℝ} (hs0 : 0 < s) (hs : s ≤ p_A) (N : ℕ) (i : Fin (n N)) :
      Integrable (fun ω ↦ |b N ω i| ^ s) P := by
    simpa only [ENNReal.toReal_ofReal hs0.le, Real.norm_eq_abs] using
      ((hb_mem N i).mono_exponent (ENNReal.ofReal_le_ofReal hs)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top
  have hb_int_pA := hb_int hpA0 le_rfl
  have hφ_int_P : ∀ N (i : Fin (n N)), Integrable (fun ω ↦ φ (b N ω i) (w N i)) P := fun N i ↦
    (((integrable_const (1 + |w N i| ^ p)).add (hb_int hp0 (by linarith) N i)).const_mul C).mono'
      ((hφ_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp_aemeasurable
        (hb_mem N i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hφ_poly _ _).trans_eq (by dsimp; ring))
  have hφ_rpow_int : ∀ N (i : Fin (n N)),
      Integrable (fun ω ↦ |φ (b N ω i) (w N i)| ^ (2 + κ)) P := fun N i ↦
    (((integrable_const (1 + |w N i| ^ r)).add (hb_int (by dsimp [r]; positivity) hr_le_pA N
        i)).const_mul (C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ))).mono'
      ((((hφ_cont.comp (continuous_id.prodMk continuous_const)).norm).rpow_const fun _ ↦
        Or.inr (by linarith)).measurable.comp_aemeasurable
        (hb_mem N i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (rpow_three_poly_le hC hκ0.le hφ_poly _ _).trans_eq (by dsimp; ring))
  let X : ℕ → ℕ → Ω → ℝ := fun N m ω ↦
    if h : m < n N then φ (b N ω ⟨m, h⟩) (w N ⟨m, h⟩) - ∫ ω', φ (b N ω' ⟨m, h⟩) (w N ⟨m, h⟩) ∂P
    else 0
  have hX_ind : ∀ N, iIndepFun ((Finset.range (n N)).restrict (X N)) P := fun N ↦ by
    let ψ (i : Fin (n N)) (row : Fin (N_dim N) → ℝ) : ℝ :=
      φ (∑ j, row j * q₀ N j) (w N i) - ∫ ω', φ (b N ω' i) (w N i) ∂P
    have hψ_m (i) : Measurable (ψ i) := (hφ_cont.measurable.comp ((Finset.measurable_fun_sum
      Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const).prodMk
      measurable_const)).sub measurable_const
    refine (((iIndepFun_matrix_rows_local (hA N)).comp ψ hψ_m).precomp
      (g := fun m : Finset.range (n N) ↦ (⟨m.1, Finset.mem_range.mp m.2⟩ : Fin (n N)))
      fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)).congr fun m ↦ .of_forall fun ω ↦ by
        simp [X, ψ, b, Finset.mem_range.mp m.2, Matrix.mulVec, dotProduct]
  have hX_meas (N m) (hm : m < n N) : AEStronglyMeasurable (X N m) P := by
    simp only [X, hm, ↓reduceDIte]
    exact ((hφ_cont.comp (continuous_id.prodMk continuous_const)).measurable.comp_aemeasurable
      (hb_mem N ⟨m, hm⟩).aestronglyMeasurable.aemeasurable).sub_const _ |>.aestronglyMeasurable
  have hX_mean (N m) (hm : m < n N) : ∫ ω, X N m ω ∂P = 0 := by
    simp only [X, hm, ↓reduceDIte]
    rw [integral_sub (hφ_int_P N ⟨m, hm⟩) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hX_int (N m) (hm : m < n N) : Integrable (fun ω ↦ |X N m ω| ^ (2 + κ)) P := by
    have hme : AEStronglyMeasurable (fun ω ↦ |X N m ω| ^ (2 + κ)) P :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        (hX_meas N m hm)
    simp only [X, hm, ↓reduceDIte] at hme ⊢
    refine (((hφ_rpow_int N ⟨m, hm⟩).add (integrable_const (|∫ ω', φ (b N ω' ⟨m, hm⟩)
      (w N ⟨m, hm⟩) ∂P| ^ (2 + κ)))).const_mul ((2 : ℝ) ^ (2 + κ - 1))).mono' hme
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [sub_eq_add_neg, abs_neg, Pi.add_apply] using rpow_abs_add_le_mul_add_rpow_abs
      (by linarith : 1 ≤ 2 + κ) (φ (b N ω ⟨m, hm⟩) (w N ⟨m, hm⟩))
      (-(∫ ω', φ (b N ω' ⟨m, hm⟩) (w N ⟨m, hm⟩) ∂P))
  have hX_mom : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * ∑ m ∈ Finset.range (n N), ∫ ω, |X N m ω| ^ (2 + κ) ∂P
      ≤ (2 : ℝ) ^ (2 + κ) * (C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ) * (3 + B_b + max C_w 0)) := by
    filter_upwards [hB_ev, hw_lp, (tendsto_atTop_of_div_local hρ hN_dim hratio).eventually
      (eventually_ge_atTop 1)] with N hBN hwN hn1
    have hn_pos : (0 : ℝ) < n N := Nat.cast_pos.mpr hn1
    have hterm (m) (hm : m ∈ Finset.range (n N)) : ∫ ω, |X N m ω| ^ (2 + κ) ∂P ≤
        (2 : ℝ) ^ (2 + κ) * (C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ) *
          (3 + B_b + if h : m < n N then |w N ⟨m, h⟩| ^ q else 0)) := by
      have hm_lt : m < n N := Finset.mem_range.mp hm; let i : Fin (n N) := ⟨m, hm_lt⟩
      simp only [hm_lt, ↓reduceDIte]
      have hX_rew : (fun ω ↦ |X N m ω| ^ (2 + κ)) = fun ω ↦
          |φ (b N ω i) (w N i) - ∫ ω', φ (b N ω' i) (w N i) ∂P| ^ (2 + κ) := by
        ext; simp [X, hm_lt, i]
      have hly := rpow_abs_integral_le_integral_rpow_abs (by linarith : 1 ≤ 2 + κ)
        (hφ_int_P N i) (hφ_rpow_int N i)
      have hsub := integral_rpow_abs_sub_le (by linarith : 1 ≤ 2 + κ) (hX_rew ▸ hX_int N m hm_lt)
        (hφ_rpow_int N i) (integrable_const _)
      simp only [integral_const, probReal_univ, one_smul] at hsub
      have hdom : Integrable (fun ω ↦ C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ) *
          (3 + |w N i| ^ q + |b N ω i| ^ p_A)) P :=
        ((integrable_const (3 + |w N i| ^ q)).add (hb_int_pA N i)).const_mul _
      have hφ_bd : ∫ ω, |φ (b N ω i) (w N i)| ^ (2 + κ) ∂P ≤
          C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ) * (3 + B_b + |w N i| ^ q) := by
        refine (integral_mono (hφ_rpow_int N i) hdom fun ω ↦ ?_).trans ?_
        · have hb1 := rpow_le_one_add_local (x := b N ω i) (by dsimp [r]; positivity) hr_le_pA
          have hw1 := rpow_le_one_add_local (x := w N i) (by dsimp [r]; positivity) hr_le_q
          exact (rpow_three_poly_le hC hκ0.le hφ_poly _ _).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        · rw [integral_const_mul, integral_add (integrable_const _) (hb_int_pA N i),
            integral_const, probReal_univ, one_smul]
          exact mul_le_mul_of_nonneg_left (by linarith [hBN i]) (by positivity)
      rw [hX_rew]
      calc ∫ ω, |φ (b N ω i) (w N i) - ∫ ω', φ (b N ω' i) (w N i) ∂P| ^ (2 + κ) ∂P
          ≤ (2 : ℝ) ^ (2 + κ - 1) * (2 * ∫ ω, |φ (b N ω i) (w N i)| ^ (2 + κ) ∂P) :=
            hsub.trans (by gcongr; linarith)
        _ = (2 : ℝ) ^ (2 + κ) * ∫ ω, |φ (b N ω i) (w N i)| ^ (2 + κ) ∂P := by
            rw [← mul_assoc, ← Real.rpow_add_one two_pos.ne', sub_add_cancel]
        _ ≤ _ := by gcongr
    calc (n N : ℝ)⁻¹ * ∑ m ∈ Finset.range (n N), ∫ ω, |X N m ω| ^ (2 + κ) ∂P
        ≤ (n N : ℝ)⁻¹ * ∑ m ∈ Finset.range (n N), (2 : ℝ) ^ (2 + κ) * (C ^ (2 + κ) *
            (3 : ℝ) ^ (1 + κ) * (3 + B_b + if h : m < n N then |w N ⟨m, h⟩| ^ q else 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hn_pos.le)
      _ = (2 : ℝ) ^ (2 + κ) * (C ^ (2 + κ) * (3 : ℝ) ^ (1 + κ) *
            ((3 + B_b) + (n N : ℝ)⁻¹ * vecLpSum q (w N))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, show (∑ m ∈ Finset.range (n N),
              if h : m < n N then |w N ⟨m, h⟩| ^ q else 0) = vecLpSum q (w N) by
              rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if h : m < n N then |w N ⟨m, h⟩| ^ q
                else 0), vecLpSum_def]
              exact Finset.sum_congr rfl fun i _ ↦ by
                split_ifs with h
                · rfl
                · exact absurd i.isLt h]
          field_simp [hn_pos.ne']
      _ ≤ _ := by gcongr; exact hwN.trans (le_max_left _ _)
  have hslln := ae_tendsto_row_avg_zero_of_avg_moment_le_const hc₀ hκ0 hκ1 hn_lin hX_ind hX_meas
    hX_mean hX_int hX_mom
  have hmean_diff : Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
      (∫ ω, φ (b N ω i) (w N i) ∂P - ∫ z : ℝ, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1))
      atTop (𝓝 0) := by
    let δ₀ : ℝ := min p_A q - p
    have hδ₀ : 0 < δ₀ := sub_pos.mpr (lt_min (by dsimp [p_A]; linarith) (by linarith))
    have hpδ_pA : p + δ₀ ≤ p_A := by dsimp [δ₀]; linarith [min_le_left p_A q]
    have hpδ_q : p + δ₀ ≤ q := by dsimp [δ₀]; linarith [min_le_right p_A q]
    have hg_mem : MemLp (fun z : ℝ ↦ σ₀ * z) (ENNReal.ofReal p_A) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) _ ENNReal.ofReal_ne_top).const_mul σ₀
    have hg_int_pA : Integrable (fun z : ℝ ↦ |σ₀ * z| ^ p_A) (gaussianReal 0 1) := by
      simpa only [ENNReal.toReal_ofReal hpA0.le, Real.norm_eq_abs] using
        hg_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpA0).ne' ENNReal.ofReal_ne_top
    have hg_int_p : Integrable (fun z : ℝ ↦ |σ₀ * z| ^ p) (gaussianReal 0 1) := by
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        (hg_mem.mono_exponent (ENNReal.ofReal_le_ofReal (by
          dsimp [p_A]; linarith))).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top
    let B_g : ℝ := ∫ z : ℝ, |σ₀ * z| ^ p_A ∂gaussianReal 0 1
    have hB_g : 0 ≤ B_g := integral_nonneg fun _ ↦ by positivity
    let K_err : ℝ := 3 * C * (4 + B_b + B_g + 2 * max C_w 0) + 1
    have hK_err : 0 < K_err := by positivity
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_rpow_neg_atTop hδ₀)).2 (ε / (2 * K_err)) (by positivity))
    let R := max R₀ 1; have hR1 : 1 ≤ R := le_max_right _ _
    have hR_err : R ^ (-δ₀) < ε / (2 * K_err) := hR₀ _ (le_max_left _ _)
    let χ : ℝ × ℝ → ℝ := fun u ↦ φ u.1 u.2 * cutoffHat R u.1 * cutoffHat R u.2
    have hc_hat : Continuous (cutoffHat R) :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
    have hχ_cont : Continuous χ := (hφ_cont.mul (hc_hat.comp continuous_fst)).mul
      (hc_hat.comp continuous_snd)
    have hχ_supp : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
        (isCompact_Icc (a := -(R + 1)) (b := R + 1))) fun u hu ↦ by
      have hcz {x : ℝ} (hx : R + 1 ≤ |x|) : cutoffHat R x = 0 := by
        dsimp [cutoffHat]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have h1 : |u.1| < R + 1 := by by_contra h; exact hu (by simp [χ, hcz (le_of_not_gt h)])
      have h2 : |u.2| < R + 1 := by by_contra h; exact hu (by simp [χ, hcz (le_of_not_gt h)])
      exact ⟨abs_le.mp h1.le, abs_le.mp h2.le⟩
    obtain ⟨C₀, hC₀⟩ := hχ_supp.isCompact.exists_bound_of_continuousOn hχ_cont.continuousOn
    let C_χ : ℝ := max C₀ 0
    have hC_χ : ∀ u : ℝ × ℝ, |χ u| ≤ C_χ := fun u ↦ by
      by_cases hu : u ∈ tsupport χ
      · exact (hC₀ u hu).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hu, abs_zero]; exact le_max_right _ _
    have hsup := tendsto_sup_abs_integral_cutoff_sub_gaussian hρ hα hN_dim hratio A hA q₀ hq_sq
      hq_lp w hχ_cont hχ_supp
    refine eventually_atTop.mp ?_
    filter_upwards [hB_ev, hw_lp, (tendsto_order.mp hsup).2 (ε / 2) (by linarith),
      (tendsto_atTop_of_div_local hρ hN_dim hratio).eventually (eventually_ge_atTop 1)] with
      N hBN hwN hsupN hn1
    have hn_pos : (0 : ℝ) < n N := Nat.cast_pos.mpr hn1; rw [Real.dist_eq, sub_zero]
    have hterm_le (i : Fin (n N)) :
        |∫ ω, φ (b N ω i) (w N i) ∂P - ∫ z, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1| ≤
          3 * C * R ^ (-δ₀) * (4 + B_b + B_g + 2 * |w N i| ^ q) + rowSup (fun i' : Fin (n N) ↦
            |∫ ω, χ (b N ω i', w N i') ∂P - ∫ z, χ (σ₀ * z, w N i') ∂gaussianReal 0 1|) := by
      have heP := abs_integral_cutoff_sub_le hC hp0 hR1 hδ₀ hpδ_pA hpδ_q hφ_poly rfl hχ_cont
        hC_χ (hb_mem N i).aestronglyMeasurable (hφ_int_P N i) (hb_int_pA N i) (hBN i)
      have hsm : Continuous (fun z : ℝ ↦ σ₀ * z) := by fun_prop
      have hφG : Integrable (fun z : ℝ ↦ φ (σ₀ * z) (w N i)) (gaussianReal 0 1) :=
        (((integrable_const (1 + |w N i| ^ p)).add hg_int_p).const_mul C).mono'
          (hφ_cont.comp (hsm.prodMk continuous_const)).aestronglyMeasurable
          (.of_forall fun z ↦ by dsimp; exact (hφ_poly _ _).trans_eq (by ring))
      have heG := abs_integral_cutoff_sub_le hC hp0 hR1 hδ₀ hpδ_pA hpδ_q hφ_poly rfl hχ_cont
        hC_χ hsm.aestronglyMeasurable hφG hg_int_pA (le_refl B_g)
      have hmid := le_rowSup (f := fun i' : Fin (n N) ↦
        |∫ ω, χ (b N ω i', w N i') ∂P - ∫ z, χ (σ₀ * z, w N i') ∂gaussianReal 0 1|) i
      linarith [abs_sub_le (∫ ω, φ (b N ω i) (w N i) ∂P) (∫ ω, χ (b N ω i, w N i) ∂P)
          (∫ z, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1),
        abs_sub_le (∫ ω, χ (b N ω i, w N i) ∂P) (∫ z, χ (σ₀ * z, w N i) ∂gaussianReal 0 1)
          (∫ z, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1),
        abs_sub_comm (∫ z, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1)
          (∫ z, χ (σ₀ * z, w N i) ∂gaussianReal 0 1)]
    have havg_le : |(n N : ℝ)⁻¹ * ∑ i : Fin (n N),
          (∫ ω, φ (b N ω i) (w N i) ∂P - ∫ z, φ (σ₀ * z) (w N i) ∂gaussianReal 0 1)| ≤
        3 * C * R ^ (-δ₀) * (4 + B_b + B_g + 2 * max C_w 0) + rowSup (fun i' : Fin (n N) ↦
          |∫ ω, χ (b N ω i', w N i') ∂P - ∫ z, χ (σ₀ * z, w N i') ∂gaussianReal 0 1|) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hterm_le i)) (inv_nonneg.mpr hn_pos.le)).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc ((n N : ℝ)⁻¹), inv_mul_cancel₀ hn_pos.ne', one_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, show (n N : ℝ)⁻¹ * (3 * C * R ^ (-δ₀) *
          ((n N : ℝ) * (4 + B_b + B_g) + 2 * ∑ i : Fin (n N), |w N i| ^ q)) =
          3 * C * R ^ (-δ₀) * (4 + B_b + B_g + 2 * ((n N : ℝ)⁻¹ * vecLpSum q (w N))) by
          rw [vecLpSum_def]; field_simp [hn_pos.ne']]
      have hRnn : 0 ≤ 3 * C * R ^ (-δ₀) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
      gcongr; exact hwN.trans (le_max_left _ _)
    have h1 : 3 * C * R ^ (-δ₀) * (4 + B_b + B_g + 2 * max C_w 0) < ε / 2 := by
      have hlt := mul_lt_mul_of_pos_left hR_err hK_err
      rw [show K_err * (ε / (2 * K_err)) = ε / 2 by field_simp [hK_err.ne']] at hlt
      have hle : 3 * C * (4 + B_b + B_g + 2 * max C_w 0) ≤ K_err := by dsimp [K_err]; linarith
      calc 3 * C * R ^ (-δ₀) * (4 + B_b + B_g + 2 * max C_w 0)
          = 3 * C * (4 + B_b + B_g + 2 * max C_w 0) * R ^ (-δ₀) := by ring
        _ ≤ K_err * R ^ (-δ₀) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by linarith) _)
        _ < ε / 2 := hlt
    linarith
  have hn_pos_ev : ∀ᶠ N in atTop, 0 < n N :=
    ((tendsto_atTop_of_div_local hρ hN_dim hratio).eventually (eventually_ge_atTop 1)).mono
      fun _ h ↦ h
  have hw_avg := tendsto_avg_gaussianReal_of_tendsto_empiricalDist_lp (σ₀ := σ₀) hn_pos_ev
    hp0 (by linarith) hC hw_lp φ hφ_cont hφ_poly hw_weak
  have hdet := hmean_diff.add hw_avg; rw [zero_add] at hdet
  filter_upwards [hslln] with ω hω
  have hsum := hω.add hdet; rw [zero_add] at hsum; refine hsum.congr' ?_
  filter_upwards [(tendsto_atTop_of_div_local hρ hN_dim hratio).eventually
    (eventually_ge_atTop 1)] with N hn1
  have hsum_X : (n N : ℝ)⁻¹ * ∑ m ∈ Finset.range (n N), X N m ω =
      (n N : ℝ)⁻¹ * ∑ i : Fin (n N), φ (b N ω i) (w N i) -
        (n N : ℝ)⁻¹ * ∑ i : Fin (n N), ∫ ω', φ (b N ω' i) (w N i) ∂P := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ X N m ω),
      show (∑ i : Fin (n N), X N i.val ω) = ∑ i : Fin (n N), (φ (b N ω i) (w N i) -
        ∫ ω', φ (b N ω' i) (w N i) ∂P) from
      Finset.sum_congr rfl fun i _ ↦ by simp [X, i.isLt], Finset.sum_sub_distrib, mul_sub]
  rw [hsum_X, Finset.sum_sub_distrib, mul_sub, ampB_zero]; ring

/-- Every pseudo-Lipschitz function of order `k > 1` is continuous. -/
theorem IsPseudoLipschitz.continuous {t : ℕ} {k : ℝ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsPseudoLipschitz k φ) : Continuous φ := by
  rcases hφ with ⟨hk, L, hL, hlip⟩
  rw [Metric.continuous_iff]; intro x ε hε
  let rt : ℝ := Real.sqrt t; have hrt : 0 ≤ rt := Real.sqrt_nonneg t
  have hx_nn : 0 ≤ vecL2Norm x := vecL2Norm_nonneg x
  have hdiff (y : Fin t → ℝ) : vecL2Norm (y - x) ≤ rt * dist y x := by
    rw [vecL2Norm_def, show rt * dist y x = Real.sqrt ((t : ℝ) * (dist y x) ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_sq dist_nonneg]]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have hle : |y i - x i| ≤ dist y x := by simpa [Real.dist_eq] using dist_le_pi_dist y x i
    rw [show (y - x) i = y i - x i from rfl]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg dist_nonneg])
  let K : ℝ := L * (1 + (vecL2Norm x) ^ (k - 1) + (vecL2Norm x + rt) ^ (k - 1))
  have hK_nn : 0 ≤ K := mul_nonneg hL.le (add_nonneg (add_nonneg zero_le_one
    (Real.rpow_nonneg hx_nn _)) (Real.rpow_nonneg (add_nonneg hx_nn hrt) _))
  let B : ℝ := K * (rt + 1) + 1
  have hB : 0 < B := by linarith [mul_nonneg hK_nn (add_nonneg hrt zero_le_one)]
  refine ⟨min 1 (ε / (2 * B)), lt_min zero_lt_one (by positivity), fun y hy ↦ ?_⟩
  have hny : vecL2Norm y ≤ vecL2Norm x + rt := by
    have htr := vecL2Norm_add_le (y - x) x; rw [sub_add_cancel] at htr
    linarith [(hdiff y).trans (mul_le_of_le_one_right hrt (hy.trans_le (min_le_left _ _)).le)]
  have hmono : (vecL2Norm y) ^ (k - 1) ≤ (vecL2Norm x + rt) ^ (k - 1) :=
    Real.rpow_le_rpow (vecL2Norm_nonneg y) hny (sub_pos.mpr hk).le
  have hKB : K * rt ≤ B := by
    dsimp [B]; linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := rt) zero_le_one)
      hK_nn]
  rw [Real.dist_eq]
  calc |φ y - φ x|
      ≤ L * (1 + (vecL2Norm y) ^ (k - 1) + (vecL2Norm x) ^ (k - 1)) * vecL2Norm (y - x) := hlip y x
    _ ≤ K * (rt * dist y x) := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL.le)
        (hdiff y) (vecL2Norm_nonneg _) hK_nn
    _ ≤ B * dist y x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKB dist_nonneg
    _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hB
    _ = ε / 2 := by field_simp [hB.ne']
    _ < ε := half_lt_self hε

/-- Step 1d corollary for pseudo-Lipschitz test functions of order `1 < k ≤ 2` (`1 < α`). -/
theorem ae_tendsto_avg_pseudoLipschitz_ampB_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M σ₀ C_q C_w c₀ k : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ)) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (q₀ x₀ : (N : ℕ) → Fin (N_dim N) → ℝ) (w : (N : ℕ) → Fin (n N) → ℝ) (f g : ℕ → ℝ → ℝ → ℝ)
    (hq_sq : Tendsto (fun N ↦ vecSecondMoment (q₀ N)) atTop (𝓝 (ρ * σ₀ ^ 2)))
    (hq_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (q₀ N) ≤ C_q)
    (hk1 : 1 < k) (hk2 : k ≤ 2)
    (hw_lp : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (w N) ≤ C_w)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : IsPseudoLipschitz k φ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W]
    (hw_weak : ∀ ψ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N ↦ ∫ x : ℝ, ψ x ∂empiricalDist (w N)) atTop (𝓝 (∫ x : ℝ, ψ x ∂μ_W))) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (n N : ℝ)⁻¹ * ∑ i : Fin (n N),
        φ ![ampB ρ (A N ω) (q₀ N) (x₀ N) (w N) f g 0 i, w N i]) atTop
      (𝓝 (∫ u : ℝ × ℝ, φ ![σ₀ * u.1, u.2] ∂((gaussianReal 0 1).prod μ_W))) := by
  obtain ⟨C, hC, hbd⟩ := hφ.exists_abs_le
  have hcont : Continuous (fun u : ℝ × ℝ ↦ φ ![u.1, u.2]) := hφ.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hpoly (b w₀ : ℝ) : |φ ![b, w₀]| ≤ C * (1 + |b| ^ k + |w₀| ^ k) := by
    have h2 : (vecL2Norm ![b, w₀]) ^ k ≤ |b| ^ k + |w₀| ^ k := by
      simpa [vecLpSum_def, Fin.sum_univ_two] using vecL2Norm_rpow_le_vecLpSum hk1.le hk2 ![b, w₀]
    exact (hbd ![b, w₀]).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  exact ae_tendsto_avg_continuous_poly_ampB_zero hρ hα hc₀ hn_lin hN_dim hratio A hA q₀ x₀ w f g
    hq_sq hq_lp (zero_lt_one.trans hk1) (by linarith) (by linarith) hC.le hw_lp
    (fun b w₀ ↦ φ ![b, w₀]) hcont hpoly μ_W hw_weak

end

end Papers.arxiv_2305_08754
