module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin
public import Papers.arxiv_2311_04686.CounterexampleTheo1Setup
public import Papers.arxiv_2311_04686.Defs

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04686.CounterexampleHelpers
import Papers.arxiv_2311_04686.LinearAlgebra
import Papers.arxiv_2311_04686.PerformanceGuarantee
import Papers.arxiv_2311_04686.RtcaOptimality
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Almost-Sure Simplicity and Measurable RF-TCA Solver (`arXiv:2311.04686`)

This module proves:
1. `rff_limit_nonzero_ae`: the limit denominator `limitDenom ω` and spectral-gap numerator
   `limitGapPoly ω` are simultaneously nonzero almost surely under the i.i.d. Gaussian RFF measure;
2. `exists_measurable_rfTca_solver`: for `N ≥ 1`, `D ∈ ℝ`, and `0 < γ ≤ 1/100`, there exists an
   `AEStronglyMeasurable` RF-TCA top-eigenvector solver `WRF` satisfying both `IsRfTcaFeasible`
   and the top-eigenspace condition `∀ᵐ Ω ∂(rffMeasure N 2 1)`, constructed explicitly via the
   Lagrange eigenprojection `Q₀(A) = (A - λ₁ I)(A - λ₂ I)(A - λ₃ I)` and Sherman–Morrison.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2311_04686

section MeasurableSolverAndNullSets

/-- Cubic discriminant polynomial `Δ₃(M) = 18 c₂ c₁ c₀ - 4 c₂³ c₀ + c₂² c₁² - 4 c₁³ - 27 c₀²`
of a `3 × 3` matrix `M`, where `c₂ = tr(M)`, `c₁ = sum of 2×2 principal minors`, `c₀ = det(M)`. -/
private def cubicDisc3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let c2 := M 0 0 + M 1 1 + M 2 2
  let c1 := (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  let c0 := M.det
  18 * c2 * c1 * c0 - 4 * c2 ^ 3 * c0 + c2 ^ 2 * c1 ^ 2 - 4 * c1 ^ 3 - 27 * c0 ^ 2

private lemma cubicDisc3_diag (r0 r1 r2 : ℝ) :
    cubicDisc3 (Matrix.diagonal ![r0, r1, r2]) =
      (r0 - r1) ^ 2 * (r0 - r2) ^ 2 * (r1 - r2) ^ 2 := by
  unfold cubicDisc3
  simp only [Matrix.det_diagonal, Fin.prod_univ_three, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
    Fin.reduceEq]
  ring

private lemma analyticOnNhd_cubicDisc3 {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun t ↦ f t i j) Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ cubicDisc3 (f t)) Set.univ := by
  have hc2 : AnalyticOnNhd ℝ (fun t ↦ f t 0 0 + f t 1 1 + f t 2 2) Set.univ :=
    ((hf 0 0).add (hf 1 1)).add (hf 2 2)
  have hc1 : AnalyticOnNhd ℝ (fun t ↦
      (f t 0 0 * f t 1 1 - f t 0 1 * f t 1 0) +
      (f t 0 0 * f t 2 2 - f t 0 2 * f t 2 0) +
      (f t 1 1 * f t 2 2 - f t 1 2 * f t 2 1)) Set.univ :=
    ((((hf 0 0).mul (hf 1 1)).sub ((hf 0 1).mul (hf 1 0))).add
      (((hf 0 0).mul (hf 2 2)).sub ((hf 0 2).mul (hf 2 0)))).add
      (((hf 1 1).mul (hf 2 2)).sub ((hf 1 2).mul (hf 2 1)))
  have hc0 : AnalyticOnNhd ℝ (fun t ↦ (f t).det) Set.univ := by
    have hdet : (fun t ↦ (f t).det) = fun t ↦
        f t 0 0 * f t 1 1 * f t 2 2 + f t 0 1 * f t 1 2 * f t 2 0 + f t 0 2 * f t 1 0 * f t 2 1 -
        f t 0 2 * f t 1 1 * f t 2 0 - f t 0 1 * f t 1 0 * f t 2 2 -
        f t 0 0 * f t 1 2 * f t 2 1 := by
      ext t; rw [Matrix.det_fin_three]; ring
    rw [hdet]
    exact (((((((hf 0 0).mul (hf 1 1)).mul (hf 2 2)).add
      (((hf 0 1).mul (hf 1 2)).mul (hf 2 0))).add
      (((hf 0 2).mul (hf 1 0)).mul (hf 2 1))).sub
      (((hf 0 2).mul (hf 1 1)).mul (hf 2 0))).sub
      (((hf 0 1).mul (hf 1 0)).mul (hf 2 2))).sub
      (((hf 0 0).mul (hf 1 2)).mul (hf 2 1))
  change AnalyticOnNhd ℝ (fun t ↦
      18 * (f t 0 0 + f t 1 1 + f t 2 2) *
        ((f t 0 0 * f t 1 1 - f t 0 1 * f t 1 0) + (f t 0 0 * f t 2 2 - f t 0 2 * f t 2 0) +
          (f t 1 1 * f t 2 2 - f t 1 2 * f t 2 1)) * (f t).det -
      4 * (f t 0 0 + f t 1 1 + f t 2 2) ^ 3 * (f t).det +
      (f t 0 0 + f t 1 1 + f t 2 2) ^ 2 *
        ((f t 0 0 * f t 1 1 - f t 0 1 * f t 1 0) + (f t 0 0 * f t 2 2 - f t 0 2 * f t 2 0) +
          (f t 1 1 * f t 2 2 - f t 1 2 * f t 2 1)) ^ 2 -
      4 * ((f t 0 0 * f t 1 1 - f t 0 1 * f t 1 0) + (f t 0 0 * f t 2 2 - f t 0 2 * f t 2 0) +
          (f t 1 1 * f t 2 2 - f t 1 2 * f t 2 1)) ^ 3 -
      27 * (f t).det ^ 2) Set.univ
  exact (((((analyticOnNhd_const.mul hc2).mul hc1).mul hc0).sub
    ((analyticOnNhd_const.mul (hc2.pow 3)).mul hc0)).add
    ((hc2.pow 2).mul (hc1.pow 2))).sub (analyticOnNhd_const.mul (hc1.pow 3))
    |>.sub (analyticOnNhd_const.mul (hc0.pow 2))

private lemma continuous_matrix_entry_l2 {n : ℕ} (i j : Fin n) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) := by
  refine Metric.continuous_iff.mpr fun M ε hε ↦ ⟨ε, hε, fun M' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |M' i j - M i j| ≤ ‖M' - M‖ := by
    have hbilin : |Pi.single i (1 : ℝ) ⬝ᵥ ((M' - M) *ᵥ Pi.single j (1 : ℝ))| ≤ ‖M' - M‖ := by
      have hlin := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin (M' - M)).toContinuousLinearMap
        (WithLp.toLp 2 (Pi.single j (1 : ℝ)))
      have hcs := abs_real_inner_le_norm
        (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
        (Matrix.toEuclideanLin (M' - M) (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
      have hni : ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [Pi.single_apply]
      have hnj : ‖(WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [Pi.single_apply]
      have hinn : ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)),
          Matrix.toEuclideanLin (M' - M) (WithLp.toLp 2 (Pi.single j (1 : ℝ)))⟫_ℝ =
          Pi.single i (1 : ℝ) ⬝ᵥ ((M' - M) *ᵥ Pi.single j (1 : ℝ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
      have hnorm_eq : ‖(Matrix.toEuclideanLin (M' - M)).toContinuousLinearMap‖ = ‖M' - M‖ := rfl
      rw [hinn, hni, one_mul] at hcs
      rw [hnorm_eq, hnj, mul_one] at hlin
      exact le_trans hcs hlin
    have hent : Pi.single i (1 : ℝ) ⬝ᵥ ((M' - M) *ᵥ Pi.single j (1 : ℝ)) = M' i j - M i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hent] at hbilin
  have hsub : ‖M' - M‖ < ε := by simpa [dist_eq_norm] using hdist
  exact lt_of_le_of_lt h1 hsub

private lemma rfTcaOperator_eq_smul_aux {N n : ℕ} (Φ : Matrix (Fin N ⊕ Fin N) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) (γ : ℝ) :
    rfTcaOperator Φ ℓ γ =
      γ⁻¹ • (centeringMatrix n * schurTcaKernel (Φᵀ * Φ) ℓ γ * centeringMatrix n) := by
  rw [rfTcaOperator_eq_rTcaOperator, rTcaOperator_eq_smul]

/-- Separately real-analytic zero-set nullity lifted to `Fin N → Fin 2 → ℝ` under `μN`. -/
private lemma rff_pi_zero_set_eq_zero {N : ℕ} {f : (Fin N → Fin 2 → ℝ) → ℝ}
    (hf_cont : Continuous f)
    (hf_ana : ∀ (r : Fin N) (d : Fin 2) (ω : Fin N → Fin 2 → ℝ),
      AnalyticOnNhd ℝ (fun t : ℝ ↦
        f (Function.update ω r (Function.update (ω r) d t))) Set.univ)
    (hwitness : ∃ ω₀, f ω₀ ≠ 0) :
    (Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1) {ω | f ω = 0} = 0 := by
  let μN := Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1
  have hrow_eq : rffRowMeasure 2 1 = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    rw [rffRowMeasure_eq_pi]; simp
  let e1 : (Fin N × Fin 2 → ℝ) ≃ᵐ (Fin N → Fin 2 → ℝ) :=
    MeasurableEquiv.curry (Fin N) (Fin 2) ℝ
  let e2 : Fin (N * 2) ≃ Fin N × Fin 2 := finProdFinEquiv.symm
  let e3 : (Fin (N * 2) → ℝ) ≃ᵐ (Fin N × Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin 2 ↦ ℝ) e2
  let e : (Fin (N * 2) → ℝ) ≃ᵐ (Fin N → Fin 2 → ℝ) := e3.trans e1
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1) μN := by
    dsimp only [μN]
    simp_rw [hrow_eq]
    exact TauCeti.measurePreserving_curry (fun (_ : Fin N) (_ : Fin 2) ↦ gaussianReal 0 1)
  have hmp3 : MeasurePreserving e3
      (Measure.pi fun _ : Fin (N * 2) ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N × Fin 2 ↦ gaussianReal 0 1) e2
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (N * 2) ↦ gaussianReal 0 1) μN :=
    hmp1.comp hmp3
  have hmeasZ : MeasurableSet {ω : Fin N → Fin 2 → ℝ | f ω = 0} :=
    (isClosed_eq hf_cont continuous_const).measurableSet
  rw [← hmp.measure_preimage hmeasZ.nullMeasurableSet]
  have he_apply : ∀ (x : Fin (N * 2) → ℝ) (r : Fin N) (d : Fin 2),
      e x r d = x (finProdFinEquiv (r, d)) := fun x r d ↦ by
    have h : e3 x (e2 (finProdFinEquiv (r, d))) = x (finProdFinEquiv (r, d)) :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e2 x (finProdFinEquiv (r, d))
    simpa [e, e1, e2, e3, MeasurableEquiv.coe_curry] using h
  have he_cont : Continuous e := by
    rw [continuous_pi_iff]; intro r
    rw [continuous_pi_iff]; intro d
    simp_rw [he_apply]
    exact continuous_apply (finProdFinEquiv (r, d))
  refine pi_gaussianReal_zero_set_eq_zero_of_separately_analytic (hf_cont.comp he_cont)
    (fun idx x ↦ ?_) ?_
  · let r := (e2 idx).1
    let d := (e2 idx).2
    have hupd : (fun t : ℝ ↦ f (e (Function.update x idx t))) =
        fun t : ℝ ↦ f (Function.update (e x) r (Function.update (e x r) d t)) := by
      ext t; congr 1
      ext r' d'
      rw [he_apply]
      by_cases hr : r' = r
      · subst hr
        by_cases hd : d' = d
        · subst hd
          have hidx : finProdFinEquiv (r, d) = idx := finProdFinEquiv.apply_symm_apply idx
          simp [hidx]
        · have hne : finProdFinEquiv (r, d') ≠ idx := by
            intro h; apply hd
            have := congrArg (fun p ↦ p.2) (finProdFinEquiv.symm_apply_eq.mpr h.symm)
            simpa [d, e2] using this.symm
          simp [hd, hne, he_apply]
      · have hne : finProdFinEquiv (r', d') ≠ idx := by
          intro h; apply hr
          have := congrArg (fun p ↦ p.1) (finProdFinEquiv.symm_apply_eq.mpr h.symm)
          simpa [r, e2] using this.symm
        simp [hr, hne, he_apply]
    rw [hupd]
    exact hf_ana r d (e x)
  · obtain ⟨ω₀, hω₀⟩ := hwitness
    exact ⟨e.symm ω₀, by simpa using hω₀⟩

private lemma rffAtomMatrix_entry_analyticOnNhd {N : ℕ} (D : ℝ) (r : Fin N) (d : Fin 2)
    (ω : Fin N → Fin 2 → ℝ) (i j : Fin 4) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦
      rffGramMatrix (Matrix.of (Function.update ω r (Function.update (ω r) d t))) (theo1X D) i j)
      Set.univ := by
  have heq : (fun t : ℝ ↦
      rffGramMatrix (Matrix.of (Function.update ω r (Function.update (ω r) d t))) (theo1X D) i j) =
      fun t : ℝ ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
        Real.cos (∑ a : Fin 2,
          (Function.update ω r (Function.update (ω r) d t) k a) *
            (theo1X D a i - theo1X D a j)) := by
    ext t
    rw [rffGramMatrix_eq_avg_atoms]
    simp [Matrix.smul_apply, Matrix.sum_apply, rffAtomMatrix_apply]
  rw [heq]
  refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum Finset.univ fun k _ ↦ ?_)
  refine Real.analyticOnNhd_cos.comp (Finset.analyticOnNhd_fun_sum Finset.univ fun a _ ↦ ?_)
    (fun _ _ ↦ Set.mem_univ _)
  by_cases hk : k = r
  · subst hk
    by_cases ha : a = d
    · subst ha
      simp only [Function.update_self]
      exact analyticOnNhd_id.mul analyticOnNhd_const
    · simp only [Function.update_self, Function.update_of_ne ha]
      exact analyticOnNhd_const
  · simp only [Function.update_of_ne hk]
    exact analyticOnNhd_const

/-- Almost surely under `Measure.pi (fun _ : Fin N ↦ rffRowMeasure 2 1)`, both `limitDenom ω`
and `limitGapPoly ω` are nonzero. -/
theorem rff_limit_nonzero_ae {N : ℕ} (hN : 1 ≤ N) :
    (Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1)
      {ω | limitDenom ω * limitGapPoly ω = 0} = 0 := by
  have hana_q : ∀ (r : Fin N) (d : Fin 2) (ω : Fin N → Fin 2 → ℝ) (x y : Fin 4 → ℝ),
      AnalyticOnNhd ℝ (fun t : ℝ ↦
        x ⬝ᵥ (rffGramMatrix (Matrix.of (Function.update ω r (Function.update (ω r) d t)))
          (theo1X 1) *ᵥ y)) Set.univ := fun r d ω x y ↦ by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.analyticOnNhd_fun_sum _ fun i _ ↦ analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_sum _ fun j _ ↦
        (rffAtomMatrix_entry_analyticOnNhd 1 r d ω i j).mul analyticOnNhd_const)
  refine rff_pi_zero_set_eq_zero ?_ ?_ ?_
  · exact (continuous_limitDenom N).mul (continuous_limitGapPoly N)
  · intro r d ω
    simp_rw [limitDenom_mul_limitGapPoly_eq]
    exact (hana_q r d ω eL eL).mul
      (((hana_q r d ω eL eL).mul ((hana_q r d ω eA eA).sub (hana_q r d ω eB eB))).sub
        (((hana_q r d ω eA eL).pow 2).sub ((hana_q r d ω eB eL).pow 2)))
  · let ωstar : Fin N → Fin 2 → ℝ := fun _ d ↦ if d = 0 then 1 else 0
    refine ⟨ωstar, ?_⟩
    obtain ⟨hd_val, hP_val⟩ := limitDenom_and_gapPoly_const_e0 hN
    rw [hd_val, hP_val]
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hcos_lt : Real.cos 1 < 1 := by
      have h1 : Real.sin 1 ^ 2 + Real.cos 1 ^ 2 = 1 := Real.sin_sq_add_cos_sq 1
      have hsq : Real.cos 1 ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsin_pos]
      nlinarith
    have h1 : (Real.cos 1 - 1) ^ 2 ≠ 0 := (sq_pos_of_ne_zero (by linarith)).ne'
    have h2 : 2 * Real.sin 1 ^ 2 ≠ 0 := by positivity
    exact mul_ne_zero h1 (mul_ne_zero h1 h2)

/-- Orthonormal `3 × 4` projection onto `span{eB, eA, eL} = e0⊥`. -/
private def theo1POrth : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of ![eB, eA, eL]

/-- Polynomial `3 × 3` compression of `(γ + eLᵀ K eL) · H K̃ H` onto `e0⊥`. -/
private def theo1M3 {N : ℕ} (D γ : ℝ) (ω : Fin N → Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let K := rffGramMatrix (Matrix.of ω) (theo1X D)
  let den := γ + eL ⬝ᵥ (K *ᵥ eL)
  theo1POrth * (den • K - Matrix.vecMulVec (K *ᵥ eL) (K *ᵥ eL)) * theo1POrthᵀ

/-- Almost surely under the product RFF measure, `cubicDisc3 (theo1M3 D γ ω) ≠ 0`. -/
private lemma theo1M3_disc_nonzero_ae {N : ℕ} (hN : 1 ≤ N) {D γ : ℝ}
    (hγ0 : 0 < γ) (hγ_le : γ ≤ 1 / 100) :
    (Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1)
      {ω | cubicDisc3 (theo1M3 D γ ω) = 0} = 0 := by
  have hM3_cont : ∀ i j : Fin 3, Continuous (fun ω : Fin N → Fin 2 → ℝ ↦ theo1M3 D γ ω i j) :=
    fun i j ↦ by
      have hK_c : ∀ a b : Fin 4,
          Continuous (fun ω : Fin N → Fin 2 → ℝ ↦ rffGramMatrix (Matrix.of ω) (theo1X D) a b) :=
        fun a b ↦ by
          have heq : (fun ω : Fin N → Fin 2 → ℝ ↦ rffGramMatrix (Matrix.of ω) (theo1X D) a b) =
              fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
                Real.cos (∑ c : Fin 2, ω k c * (theo1X D c a - theo1X D c b)) := by
            ext ω; rw [rffGramMatrix_eq_avg_atoms]
            simp [Matrix.smul_apply, Matrix.sum_apply, rffAtomMatrix_apply]
          rw [heq]; fun_prop
      simp only [theo1M3, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
      fun_prop
  have hM3_ana : ∀ (r : Fin N) (d : Fin 2) (ω : Fin N → Fin 2 → ℝ) (i j : Fin 3),
      AnalyticOnNhd ℝ (fun t : ℝ ↦
        theo1M3 D γ (Function.update ω r (Function.update (ω r) d t)) i j) Set.univ :=
    fun r d ω i j ↦ by
      have hKe := rffAtomMatrix_entry_analyticOnNhd D r d ω
      simp only [theo1M3, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
      refine Finset.analyticOnNhd_fun_sum _ fun a _ ↦
        (Finset.analyticOnNhd_fun_sum _ fun b _ ↦ analyticOnNhd_const.mul
          (((analyticOnNhd_const.add (Finset.analyticOnNhd_fun_sum _ fun u _ ↦
              analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun v _ ↦
                (hKe u v).mul analyticOnNhd_const))).mul (hKe b a)).sub
            ((Finset.analyticOnNhd_fun_sum _ fun u _ ↦
              (hKe b u).mul analyticOnNhd_const).mul
            (Finset.analyticOnNhd_fun_sum _ fun u _ ↦
              (hKe a u).mul analyticOnNhd_const)))).mul analyticOnNhd_const
  refine rff_pi_zero_set_eq_zero ?_ ?_ ?_
  · unfold cubicDisc3; dsimp only; simp only [Matrix.det_fin_three]
    have h00 := hM3_cont 0 0; have h01 := hM3_cont 0 1; have h02 := hM3_cont 0 2
    have h10 := hM3_cont 1 0; have h11 := hM3_cont 1 1; have h12 := hM3_cont 1 2
    have h20 := hM3_cont 2 0; have h21 := hM3_cont 2 1; have h22 := hM3_cont 2 2
    fun_prop
  · intro r d ω
    exact analyticOnNhd_cubicDisc3 (hM3_ana r d ω)
  · let ωstar : Fin N → Fin 2 → ℝ := fun _ d ↦ if d = 0 then 1 else 0
    refine ⟨ωstar, ?_⟩
    have hK_star : rffGramMatrix (Matrix.of ωstar) (theo1X D) =
        rffAtomMatrix (fun d ↦ if d = 0 then (1 : ℝ) else 0) (theo1X D) := by
      rw [rffGramMatrix_eq_avg_atoms]
      have hrow : ∀ r : Fin N, Matrix.of ωstar r = fun d ↦ if d = 0 then (1 : ℝ) else 0 :=
        fun _ ↦ rfl
      simp_rw [hrow]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hN0, one_smul]
    have hq_atom : ∀ x y : Fin 4 → ℝ,
        x ⬝ᵥ (rffAtomMatrix (fun d ↦ if d = 0 then (1 : ℝ) else 0) (theo1X D) *ᵥ y) =
          ((fun i ↦ Real.cos (theo1X D 0 i)) ⬝ᵥ x) *
            ((fun i ↦ Real.cos (theo1X D 0 i)) ⬝ᵥ y) +
          ((fun i ↦ Real.sin (theo1X D 0 i)) ⬝ᵥ x) *
            ((fun i ↦ Real.sin (theo1X D 0 i)) ⬝ᵥ y) := fun x y ↦ by
      rw [rffAtomMatrix_eq_vecMulVec_add, Matrix.add_mulVec, dotProduct_add,
        Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
        op_smul_eq_mul, op_smul_eq_mul]
      have hc : (fun i : Fin 4 ↦ Real.cos (∑ d : Fin 2, (if d = 0 then (1 : ℝ) else 0) *
          theo1X D d i)) = fun i ↦ Real.cos (theo1X D 0 i) := by ext i; simp
      have hs : (fun i : Fin 4 ↦ Real.sin (∑ d : Fin 2, (if d = 0 then (1 : ℝ) else 0) *
          theo1X D d i)) = fun i ↦ Real.sin (theo1X D 0 i) := by ext i; simp
      rw [hc, hs, dotProduct_comm x, dotProduct_comm x]
    obtain ⟨hcL, hsL, hcA, hsA, hcB, hsB⟩ := trig_theo1X_row0_dots D
    set d0 := (Real.cos 1 - 1) ^ 2
    have hM3_diag : theo1M3 D γ ωstar =
        Matrix.diagonal ![0, (γ + d0) * (2 * Real.sin 1 ^ 2), γ * d0] := by
      have hop_smul : ∀ (c : ℝ) (v : Fin 4 → ℝ), MulOpposite.op c • v = c • v := fun c v ↦ by
        ext i; simp [mul_comm]
      ext i j
      have hent : theo1M3 D γ ωstar i j =
          (γ + eL ⬝ᵥ (rffGramMatrix (Matrix.of ωstar) (theo1X D) *ᵥ eL)) *
            (theo1POrth i ⬝ᵥ (rffGramMatrix (Matrix.of ωstar) (theo1X D) *ᵥ theo1POrth j)) -
          (theo1POrth i ⬝ᵥ (rffGramMatrix (Matrix.of ωstar) (theo1X D) *ᵥ eL)) *
            (theo1POrth j ⬝ᵥ (rffGramMatrix (Matrix.of ωstar) (theo1X D) *ᵥ eL)) := by
        set K0 := rffGramMatrix (Matrix.of ωstar) (theo1X D)
        set den0 := γ + eL ⬝ᵥ (K0 *ᵥ eL)
        have hstep : theo1M3 D γ ωstar i j =
            theo1POrth i ⬝ᵥ ((den0 • K0 - Matrix.vecMulVec (K0 *ᵥ eL) (K0 *ᵥ eL)) *ᵥ
              theo1POrth j) := by
          dsimp only [theo1M3, K0, den0]
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        rw [hstep, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hop_smul,
          dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (K0 *ᵥ eL) (theo1POrth j)]
        ring
      rw [hent, hK_star]
      have hnormA : (-Real.sqrt 2 * Real.sin 1) * (-Real.sqrt 2 * Real.sin 1) =
          2 * Real.sin 1 ^ 2 := by
        calc
          (-Real.sqrt 2 * Real.sin 1) * (-Real.sqrt 2 * Real.sin 1)
              = (Real.sqrt 2 * Real.sqrt 2) * Real.sin 1 ^ 2 := by ring
          _ = 2 * Real.sin 1 ^ 2 := by rw [Real.mul_self_sqrt (by norm_num)]
      have heval : ∀ a : Fin 3,
          theo1POrth a = if a.1 = 0 then eB else if a.1 = 1 then eA else eL := fun a ↦ by
        fin_cases a <;> rfl
      have hdiag : ∀ a : Fin 3,
          ![0, (γ + d0) * (2 * Real.sin 1 ^ 2), γ * d0] a =
            if a.1 = 0 then 0 else if a.1 = 1 then (γ + d0) * (2 * Real.sin 1 ^ 2) else γ * d0 :=
        fun a ↦ by fin_cases a <;> rfl
      fin_cases i <;> fin_cases j <;>
        simp only [heval, hdiag, ↓reduceIte, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
          OfNat.one_ne_ofNat, Matrix.diagonal_apply, Fin.mk.injEq, hq_atom, hcA, hsA, hcB, hsB,
          hcL, hsL, d0, hnormA] <;> ring
    rw [hM3_diag, cubicDisc3_diag]
    have hsin_gt : (1 / 2 : ℝ) < Real.sin 1 := by
      have h1 := Real.mul_le_sin (x := (1 : ℝ)) (by norm_num) (by linarith [Real.pi_gt_three])
      have h2 : (1 / 2 : ℝ) < 2 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      linarith
    have hd0_pos : 0 < d0 := by
      dsimp only [d0]
      have h1 : Real.sin 1 ^ 2 + Real.cos 1 ^ 2 = 1 := Real.sin_sq_add_cos_sq 1
      have hcos_lt : Real.cos 1 < 1 := by nlinarith
      exact sq_pos_of_ne_zero (by linarith)
    have hd0_le : d0 ≤ 4 := by
      dsimp only [d0]
      have h1 : |Real.cos 1 - 1| ≤ 2 := by
        linarith [abs_sub (Real.cos 1) 1, Real.abs_cos_le_one 1, abs_one (α := ℝ)]
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos 1 - 1)]
    have hr1_gt : γ * d0 < (γ + d0) * (2 * Real.sin 1 ^ 2) := by
      have h2s : (1 / 2 : ℝ) < 2 * Real.sin 1 ^ 2 := by nlinarith
      nlinarith
    have hne01 : (0 : ℝ) - (γ + d0) * (2 * Real.sin 1 ^ 2) ≠ 0 := by nlinarith
    have hne02 : (0 : ℝ) - γ * d0 ≠ 0 := by nlinarith
    have hne12 : (γ + d0) * (2 * Real.sin 1 ^ 2) - γ * d0 ≠ 0 := by linarith
    positivity

/-- Deterministic spectral simplicity: if `cubicDisc3 (theo1M3 D γ Ω) ≠ 0`, then the RF-TCA
operator for `theo1X D` has a strictly positive, strictly simple top eigenvalue. -/
private lemma rfTca_topEig_simple_of_disc_ne_zero {N : ℕ} {D γ : ℝ} (hγ0 : 0 < γ)
    (Ω : Matrix (Fin N) (Fin 2) ℝ) (hdisc_ne : cubicDisc3 (theo1M3 D γ fun r d ↦ Ω r d) ≠ 0) :
    let hA := rfTcaOperator_isHermitian (rffMatrix Ω (theo1X D)) theo1ℓ γ
    0 < Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ ∧
    Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ <
      Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ := by
  dsimp only
  set A := rfTcaOperator (rffMatrix Ω (theo1X D)) theo1ℓ γ
  have hA : A.IsHermitian := rfTcaOperator_isHermitian (rffMatrix Ω (theo1X D)) theo1ℓ γ
  have hop_smul : ∀ (c : ℝ) (v : Fin 4 → ℝ), MulOpposite.op c • v = c • v := fun c v ↦ by
    ext i; simp [mul_comm]
  have hA_eq_rTca : A = rTcaOperator (rffGramMatrix Ω (theo1X D)) theo1ℓ γ := by
    dsimp only [A]; rw [rfTcaOperator_eq_rTcaOperator, rffGramMatrix_eq_mul]
  have hA_psd : A.PosSemidef := by
    rw [hA_eq_rTca]
    exact rTcaOperator_posSemidef (rffGramMatrix_posSemidef Ω (theo1X D)) theo1ℓ hγ0
  have hlam_nn : ∀ i : Fin 4, 0 ≤ Matrix.OrderedSVD.hermitianEigVal hA i := fun i ↦ by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    have hdot1 : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
      have h := EuclideanSpace.norm_sq_eq (b i)
      rw [b.norm_eq_one i, one_pow] at h
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
    have heig : A *ᵥ (b i).ofLp = Matrix.OrderedSVD.hermitianEigVal hA i • (b i).ofLp := by
      have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) i
      rw [Matrix.OrderedSVD.hermitianEigVal_def]; exact congrArg WithLp.ofLp h
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 (b i).ofLp
    rw [heig, dotProduct_smul, star_trivial, hdot1, smul_eq_mul, mul_one] at hq
    exact hq
  have hlam0_gt1 : Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ <
      Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ := by
    by_contra hnot
    have hge := Matrix.OrderedSVD.hermitianEigVal_antitone hA
      (show (⟨0, by omega⟩ : Fin 4) ≤ ⟨1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    have heq01 : Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ =
        Matrix.OrderedSVD.hermitianEigVal hA ⟨1, by omega⟩ :=
      le_antisymm (not_lt.mp hnot) hge
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    let K := rffGramMatrix Ω (theo1X D)
    let den := γ + eL ⬝ᵥ (K *ᵥ eL)
    have hden_pos : 0 < den := by
      have hnn : 0 ≤ eL ⬝ᵥ (K *ᵥ eL) := by
        simpa [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp
            (rffGramMatrix_posSemidef Ω (theo1X D))).2 eL
      linarith
    have hM3_rel : theo1M3 D γ (fun r d ↦ Ω r d) = (γ * den) • (theo1POrth * A * theo1POrthᵀ) := by
      have hP_H : theo1POrth * centeringMatrix 4 = theo1POrth := by
        ext i j
        have hrow : centeringMatrix 4 *ᵥ theo1POrth i = theo1POrth i := by
          fin_cases i
          · exact centeringMatrix_mulVec_basis.2.2.1
          · exact centeringMatrix_mulVec_basis.2.1
          · exact centeringMatrix_mulVec_basis.2.2.2
        have h1 := congrFun hrow j
        have hsymH : ∀ a b : Fin 4, centeringMatrix 4 a b = centeringMatrix 4 b a := fun a b ↦
          congrFun (congrFun (centeringMatrix_isSymm 4) b) a
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hsymH, mul_comm] using h1
      have hH_Pt : centeringMatrix 4 * theo1POrthᵀ = theo1POrthᵀ := by
        have := congrArg Matrix.transpose hP_H
        simpa [Matrix.transpose_mul, centeringMatrix_transpose] using this
      have hA_eq : A = γ⁻¹ • (centeringMatrix 4 * schurTcaKernel K theo1ℓ γ *
          centeringMatrix 4) := by rw [hA_eq_rTca, rTcaOperator_eq_smul]
      have hPH : theo1POrth * (centeringMatrix 4 * schurTcaKernel K theo1ℓ γ *
          centeringMatrix 4) * theo1POrthᵀ =
          theo1POrth * schurTcaKernel K theo1ℓ γ * theo1POrthᵀ := by
        calc
          theo1POrth * (centeringMatrix 4 * schurTcaKernel K theo1ℓ γ * centeringMatrix 4) *
              theo1POrthᵀ
              = (theo1POrth * centeringMatrix 4) * schurTcaKernel K theo1ℓ γ *
                  (centeringMatrix 4 * theo1POrthᵀ) := by simp only [Matrix.mul_assoc]
          _ = theo1POrth * schurTcaKernel K theo1ℓ γ * theo1POrthᵀ := by rw [hP_H, hH_Pt]
      rw [hA_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show γ * den * γ⁻¹ = den by field_simp [hγ0.ne'], hPH,
        schurTcaKernel_eq_sub, theo1_label_vals.2.2,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul]
      simp only [theo1M3, K, den, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    have hM3_herm : (theo1M3 D γ (fun r d ↦ Ω r d)).IsHermitian := by
      rw [hM3_rel]
      have h1 : (theo1POrth * A * theo1POrthᵀ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hA.isSymm.eq, Matrix.mul_assoc]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h1.eq]
    have hsym3 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM3_herm
    let b3 := hsym3.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    let r : Fin 3 → ℝ :=
      fun i ↦ hsym3.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) i
    have hU_orth : ∀ i j : Fin 3, (b3 i).ofLp ⬝ᵥ (b3 j).ofLp = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have h := EuclideanSpace.norm_sq_eq (b3 i)
        rw [b3.norm_eq_one i, one_pow] at h
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
      · simp only [hij, ↓reduceIte]
        have h : ⟪b3 i, b3 j⟫_ℝ = 0 := b3.orthonormal.2 hij
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct, mul_comm] using h
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (b3 j).ofLp i
    have hUtU : Uᵀ * U = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [Matrix.transpose_apply, U, dotProduct] using hU_orth i j
    have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
    have hM3_eq_U : theo1M3 D γ (fun r d ↦ Ω r d) = U * Matrix.diagonal r * Uᵀ := by
      have hMU : theo1M3 D γ (fun r d ↦ Ω r d) * U = U * Matrix.diagonal r := by
        ext i j
        have he := congrArg WithLp.ofLp (hsym3.apply_eigenvectorBasis
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) j)
        have h1 : (theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ (b3 j).ofLp) i = r j * (b3 j).ofLp i :=
          congrFun he i
        rw [Matrix.mul_apply, Matrix.mul_diagonal]
        simp only [U, Matrix.of_apply]
        rw [mul_comm, ← h1]
        rfl
      have := congrArg (· * Uᵀ) hMU
      simpa [Matrix.mul_assoc, hUUt] using this
    have hM3_disc : cubicDisc3 (theo1M3 D γ (fun r d ↦ Ω r d)) =
        (r 0 - r 1) ^ 2 * (r 0 - r 2) ^ 2 * (r 1 - r 2) ^ 2 := by
      let Dmat := Matrix.diagonal r
      have htr : (theo1M3 D γ (fun r d ↦ Ω r d)).trace = Dmat.trace := by
        rw [hM3_eq_U, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
      have hdet : (theo1M3 D γ (fun r d ↦ Ω r d)).det = Dmat.det := by
        rw [hM3_eq_U, Matrix.det_mul, Matrix.det_mul, mul_comm _ Dmat.det, mul_assoc,
          ← Matrix.det_mul, hUUt, Matrix.det_one, mul_one]
      have htr2 :
          (theo1M3 D γ (fun r d ↦ Ω r d) * theo1M3 D γ (fun r d ↦ Ω r d)).trace =
            (Dmat * Dmat).trace := by
        rw [hM3_eq_U]
        have hsq : U * Dmat * Uᵀ * (U * Dmat * Uᵀ) = U * (Dmat * Dmat) * Uᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
        rw [hsq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
      have hc1_rel : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsSymm →
          (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
            (M 1 1 * M 2 2 - M 1 2 * M 2 1) = (M.trace ^ 2 - (M * M).trace) / 2 := fun M hM ↦ by
        have h01 : M 1 0 = M 0 1 := congrFun (congrFun hM 0) 1
        have h02 : M 2 0 = M 0 2 := congrFun (congrFun hM 0) 2
        have h12 : M 2 1 = M 1 2 := congrFun (congrFun hM 1) 2
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, h01, h02, h12]
        ring
      have hD_sym : Dmat.IsSymm := Matrix.isSymm_diagonal r
      have hc2_eq : theo1M3 D γ (fun r d ↦ Ω r d) 0 0 + theo1M3 D γ (fun r d ↦ Ω r d) 1 1 +
          theo1M3 D γ (fun r d ↦ Ω r d) 2 2 = Dmat 0 0 + Dmat 1 1 + Dmat 2 2 := by
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
      have hc1_eq :
          (theo1M3 D γ (fun r d ↦ Ω r d) 0 0 * theo1M3 D γ (fun r d ↦ Ω r d) 1 1 -
            theo1M3 D γ (fun r d ↦ Ω r d) 0 1 * theo1M3 D γ (fun r d ↦ Ω r d) 1 0) +
          (theo1M3 D γ (fun r d ↦ Ω r d) 0 0 * theo1M3 D γ (fun r d ↦ Ω r d) 2 2 -
            theo1M3 D γ (fun r d ↦ Ω r d) 0 2 * theo1M3 D γ (fun r d ↦ Ω r d) 2 0) +
          (theo1M3 D γ (fun r d ↦ Ω r d) 1 1 * theo1M3 D γ (fun r d ↦ Ω r d) 2 2 -
            theo1M3 D γ (fun r d ↦ Ω r d) 1 2 * theo1M3 D γ (fun r d ↦ Ω r d) 2 1) =
          (Dmat 0 0 * Dmat 1 1 - Dmat 0 1 * Dmat 1 0) +
          (Dmat 0 0 * Dmat 2 2 - Dmat 0 2 * Dmat 2 0) +
          (Dmat 1 1 * Dmat 2 2 - Dmat 1 2 * Dmat 2 1) := by
        rw [hc1_rel _ hM3_herm.isSymm, hc1_rel _ hD_sym, htr, htr2]
      have hsame : cubicDisc3 (theo1M3 D γ (fun r d ↦ Ω r d)) = cubicDisc3 Dmat := by
        unfold cubicDisc3; dsimp only; rw [hc2_eq, hc1_eq, hdet]
      rw [hsame]
      have hD_vec : Dmat = Matrix.diagonal ![r 0, r 1, r 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Dmat]
      rw [hD_vec, cubicDisc3_diag]
    have hr_inj : ∀ i j : Fin 3, i ≠ j → r i ≠ r j := by
      rw [hM3_disc] at hdisc_ne
      intro i j hij heq
      have hne01 : r 0 - r 1 ≠ 0 := fun h ↦ hdisc_ne (by rw [h]; ring)
      have hne02 : r 0 - r 2 ≠ 0 := fun h ↦ hdisc_ne (by rw [h]; ring)
      have hne12 : r 1 - r 2 ≠ 0 := fun h ↦ hdisc_ne (by rw [h]; ring)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hne01 (sub_eq_zero.mpr heq)
      · exact hne02 (sub_eq_zero.mpr heq)
      · exact hne01 (sub_eq_zero.mpr heq.symm)
      · exact absurd rfl hij
      · exact hne12 (sub_eq_zero.mpr heq)
      · exact hne02 (sub_eq_zero.mpr heq.symm)
      · exact hne12 (sub_eq_zero.mpr heq.symm)
      · exact absurd rfl hij
    have hPt_P : theo1POrth * theo1POrthᵀ = 1 := by
      have hrow : ∀ i : Fin 3, theo1POrth i = ![eB, eA, eL, e0] ⟨i.1, by omega⟩ := fun i ↦ by
        fin_cases i <;> rfl
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hdot : ∑ k : Fin 4, theo1POrth i k * theo1POrthᵀ k j = theo1POrth i ⬝ᵥ theo1POrth j :=
        rfl
      rw [hdot, hrow i, hrow j, theo1_basis_orthonormal ⟨i.1, by omega⟩ ⟨j.1, by omega⟩]
      simp [Fin.ext_iff]
    have hI : theo1POrthᵀ * theo1POrth = 1 - Matrix.vecMulVec e0 e0 := by
      ext i j
      have h1 := congrFun (theo1_basis_expand (Pi.single j (1 : ℝ))) i
      have h2 : ∑ k : Fin 3, theo1POrth k i * theo1POrth k j =
          eB i * eB j + eA i * eA j + eL i * eL j := by
        simp [Fin.sum_univ_three, theo1POrth]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, h2, Matrix.sub_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_four,
        Pi.single_apply] at h1
      fin_cases j <;> simp at h1 ⊢ <;> linarith
    have hAe0 : A *ᵥ e0 = 0 := by
      rw [hA_eq_rTca, rTcaOperator_eq_smul, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, centeringMatrix_mulVec_basis.1,
        Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    have hProj : theo1POrthᵀ * theo1POrth * A = A := by
      rw [hI, Matrix.sub_mul, Matrix.one_mul]
      have hzero : Matrix.vecMulVec e0 e0 * A = 0 := by
        ext i j
        have hcol : e0 ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isSymm, hAe0, zero_dotProduct]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
        have hcol' : ∑ k : Fin 4, e0 k * A k j = 0 := by
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hcol
        rw [show ∑ k : Fin 4, e0 i * e0 k * A k j =
          e0 i * ∑ k : Fin 4, e0 k * A k j by rw [Finset.mul_sum]; congr 1; ext k; ring,
          hcol', mul_zero]
      rw [hzero, sub_zero]
    have hscale : ∀ k : Fin 3, A *ᵥ (theo1POrthᵀ *ᵥ (b3 k).ofLp) =
        (r k / (γ * den)) • (theo1POrthᵀ *ᵥ (b3 k).ofLp) := fun k ↦ by
      have hM3_eig : theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ (b3 k).ofLp = r k • (b3 k).ofLp :=
        congrArg WithLp.ofLp (hsym3.apply_eigenvectorBasis
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) k)
      have h1 := congrArg (theo1POrthᵀ *ᵥ ·) hM3_eig
      rw [hM3_rel, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc theo1POrthᵀ,
        ← Matrix.mul_assoc theo1POrthᵀ theo1POrth, hProj, ← Matrix.mulVec_mulVec] at h1
      have h2 := congrArg ((γ * den)⁻¹ • ·) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_pos hγ0 hden_pos).ne', one_smul] at h2
      rw [div_eq_inv_mul]
      exact h2
    let w0 := bas ⟨0, by omega⟩
    let w1 := bas ⟨1, by omega⟩
    have hw0_eig : A *ᵥ w0.ofLp = Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ • w0.ofLp := by
      have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
        ⟨0, by omega⟩
      rw [Matrix.OrderedSVD.hermitianEigVal_def]; exact congrArg WithLp.ofLp h
    have hw1_eig : A *ᵥ w1.ofLp = Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ • w1.ofLp := by
      have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
        ⟨1, by omega⟩
      rw [heq01, Matrix.OrderedSVD.hermitianEigVal_def]; exact congrArg WithLp.ofLp h
    have hlam0_pos : 0 < Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ := by
      by_contra hle0
      have h0 : Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ = 0 :=
        le_antisymm (not_lt.mp hle0) (hlam_nn ⟨0, by omega⟩)
      have hall0 : ∀ k : Fin 3, r k = 0 := fun k ↦ by
        have hnn : 0 ≤ r k / (γ * den) := by
          have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2
            (theo1POrthᵀ *ᵥ (b3 k).ofLp)
          rw [hscale k, dotProduct_smul, smul_eq_mul, star_trivial] at hq
          have h1 : (theo1POrthᵀ *ᵥ (b3 k).ofLp) ⬝ᵥ (theo1POrthᵀ *ᵥ (b3 k).ofLp) = 1 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, hPt_P, Matrix.one_mulVec, dotProduct_comm]
            simpa using hU_orth k k
          rw [h1, mul_one] at hq; exact hq
        have hle : r k / (γ * den) ≤ 0 := by
          let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (theo1POrthᵀ *ᵥ (b3 k).ofLp)
          have hA_zero : A *ᵥ x.ofLp = 0 := by
            have hsum := (bas.sum_repr x).symm
            have hlin : Matrix.toEuclideanLin A x = 0 := by
              rw [hsum, map_sum]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [map_smul]
              have hi0 : Matrix.OrderedSVD.hermitianEigVal hA i = 0 :=
                le_antisymm
                  ((Matrix.OrderedSVD.hermitianEigVal_antitone hA (Fin.zero_le i)).trans h0.le)
                  (hlam_nn i)
              have heig_i := hsym.apply_eigenvectorBasis
                (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) i
              rw [← Matrix.OrderedSVD.hermitianEigVal_def hA, hi0, RCLike.ofReal_real_eq_id, id_eq,
                zero_smul] at heig_i
              change (bas.repr x i) • (Matrix.toEuclideanLin A (bas i)) = 0
              rw [heig_i, smul_zero]
            simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hlin
          have h1 : (theo1POrthᵀ *ᵥ (b3 k).ofLp) ⬝ᵥ (A *ᵥ (theo1POrthᵀ *ᵥ (b3 k).ofLp)) = 0 := by
            change x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = 0
            rw [hA_zero, dotProduct_zero]
          have h1' : (theo1POrthᵀ *ᵥ (b3 k).ofLp) ⬝ᵥ (theo1POrthᵀ *ᵥ (b3 k).ofLp) = 1 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, hPt_P, Matrix.one_mulVec, dotProduct_comm]
            simpa using hU_orth k k
          rw [hscale k, dotProduct_smul, h1', smul_eq_mul, mul_one] at h1
          exact h1.le
        have hdiv0 : r k / (γ * den) = 0 := le_antisymm hle hnn
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (mul_pos hγ0 hden_pos).ne'
      exact hr_inj 0 1 (by decide) (by rw [hall0 0, hall0 1])
    have horth_e0 : ∀ w : Fin 4 → ℝ,
        A *ᵥ w = Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ • w →
        e0 ⬝ᵥ w = 0 := fun w hw ↦ by
      have h1 : Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ * (e0 ⬝ᵥ w) = 0 := by
        calc
          Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ * (e0 ⬝ᵥ w)
              = e0 ⬝ᵥ (A *ᵥ w) := by rw [hw, dotProduct_smul, smul_eq_mul]
          _ = (A *ᵥ e0) ⬝ᵥ w := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isSymm]
          _ = 0 := by rw [hAe0, zero_dotProduct]
      exact (mul_eq_zero.mp h1).resolve_left hlam0_pos.ne'
    have hPw : ∀ w : Fin 4 → ℝ,
        A *ᵥ w = Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩ • w →
        theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ (theo1POrth *ᵥ w) =
          (γ * den * Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩) •
            (theo1POrth *ᵥ w) := fun w hw ↦ by
      have hPw_rec : theo1POrthᵀ *ᵥ (theo1POrth *ᵥ w) = w := by
        have h0 := horth_e0 w hw
        rw [Matrix.mulVec_mulVec, hI, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.vecMulVec_mulVec, h0, hop_smul, zero_smul, sub_zero]
      rw [hM3_rel, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hPw_rec, hw, Matrix.mulVec_smul, smul_smul]
    let μ0 := γ * den * Matrix.OrderedSVD.hermitianEigVal hA ⟨0, by omega⟩
    have hproj_b3 : ∀ w : Fin 3 → ℝ,
        theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ w = μ0 • w →
        ∀ k : Fin 3, r k ≠ μ0 → (b3 k).ofLp ⬝ᵥ w = 0 := fun w hw k hne ↦ by
      have h1 : (μ0 - r k) * ((b3 k).ofLp ⬝ᵥ w) = 0 := by
        have ha : μ0 * ((b3 k).ofLp ⬝ᵥ w) =
            (b3 k).ofLp ⬝ᵥ (theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ w) := by
          rw [hw, dotProduct_smul, smul_eq_mul]
        have hb : r k * ((b3 k).ofLp ⬝ᵥ w) =
            (b3 k).ofLp ⬝ᵥ (theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ w) := by
          have he : theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ (b3 k).ofLp = r k • (b3 k).ofLp :=
            congrArg WithLp.ofLp (hsym3.apply_eigenvectorBasis
              (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) k)
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM3_herm.isSymm, he,
            smul_dotProduct, smul_eq_mul]
        linarith
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne.symm)
    have hPw0_orth : (theo1POrth *ᵥ w0.ofLp) ⬝ᵥ (theo1POrth *ᵥ w1.ofLp) = 0 ∧
        (theo1POrth *ᵥ w0.ofLp) ⬝ᵥ (theo1POrth *ᵥ w0.ofLp) = 1 ∧
        (theo1POrth *ᵥ w1.ofLp) ⬝ᵥ (theo1POrth *ᵥ w1.ofLp) = 1 := by
      have hpair : ∀ x y : Fin 4 → ℝ, e0 ⬝ᵥ x = 0 → e0 ⬝ᵥ y = 0 →
          (theo1POrth *ᵥ x) ⬝ᵥ (theo1POrth *ᵥ y) = x ⬝ᵥ y := fun x y hx _ ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hI, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hx, hop_smul,
          zero_smul, sub_zero, dotProduct_comm]
      have h01 : w0.ofLp ⬝ᵥ w1.ofLp = 0 := by
        have h : ⟪w0, w1⟫_ℝ = 0 := bas.orthonormal.2 (fun h ↦ by
          have := congrArg Fin.val h; simp at this)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct, mul_comm] using h
      have h00 : w0.ofLp ⬝ᵥ w0.ofLp = 1 := by
        have h := EuclideanSpace.norm_sq_eq w0
        rw [bas.norm_eq_one _, one_pow] at h
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
      have h11 : w1.ofLp ⬝ᵥ w1.ofLp = 1 := by
        have h := EuclideanSpace.norm_sq_eq w1
        rw [bas.norm_eq_one _, one_pow] at h
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
      exact ⟨by rw [hpair _ _ (horth_e0 _ hw0_eig) (horth_e0 _ hw1_eig), h01],
        by rw [hpair _ _ (horth_e0 _ hw0_eig) (horth_e0 _ hw0_eig), h00],
        by rw [hpair _ _ (horth_e0 _ hw1_eig) (horth_e0 _ hw1_eig), h11]⟩
    have hparseval3 : ∀ x y : Fin 3 → ℝ,
        x ⬝ᵥ y = ∑ k : Fin 3, ((b3 k).ofLp ⬝ᵥ x) * ((b3 k).ofLp ⬝ᵥ y) := fun x y ↦ by
      have h1 : x = U *ᵥ (Uᵀ *ᵥ x) := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      conv_lhs => rw [h1]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec, U, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hex_k : ∃ k : Fin 3, r k = μ0 := by
      by_contra hnone
      push Not at hnone
      have h0 := hparseval3 (theo1POrth *ᵥ w0.ofLp) (theo1POrth *ᵥ w0.ofLp)
      have hzero : ∑ k : Fin 3, ((b3 k).ofLp ⬝ᵥ (theo1POrth *ᵥ w0.ofLp)) *
          ((b3 k).ofLp ⬝ᵥ (theo1POrth *ᵥ w0.ofLp)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hproj_b3 _ (hPw _ hw0_eig) k (hnone k), zero_mul]
      linarith [hPw0_orth.2.1]
    obtain ⟨k0, hk0⟩ := hex_k
    have hdot_k0 : ∀ x y : Fin 3 → ℝ,
        theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ x = μ0 • x →
        theo1M3 D γ (fun r d ↦ Ω r d) *ᵥ y = μ0 • y →
        x ⬝ᵥ y = ((b3 k0).ofLp ⬝ᵥ x) * ((b3 k0).ofLp ⬝ᵥ y) := fun x y hx hy ↦ by
      rw [hparseval3 x y, Finset.sum_eq_single k0]
      · intro k _ hk_ne
        have hr_ne : r k ≠ μ0 := fun h ↦ hr_inj k k0 hk_ne (h.trans hk0.symm)
        rw [hproj_b3 x hx k hr_ne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k0) h
    have h00 := hdot_k0 _ _ (hPw _ hw0_eig) (hPw _ hw0_eig)
    have h11 := hdot_k0 _ _ (hPw _ hw1_eig) (hPw _ hw1_eig)
    have h01 := hdot_k0 _ _ (hPw _ hw0_eig) (hPw _ hw1_eig)
    rw [hPw0_orth.2.1] at h00
    rw [hPw0_orth.2.2] at h11
    rw [hPw0_orth.1] at h01
    nlinarith
  exact ⟨lt_of_le_of_lt (hlam_nn ⟨1, by omega⟩) hlam0_gt1, hlam0_gt1⟩

/-- Existence of a genuine `AEStronglyMeasurable` RF-TCA top-eigenvector solver `WRF` for
`X = theo1X D` (`0 < γ ≤ 1 / 100`, `N ≥ 1`), constructed explicitly via the Lagrange top
eigenprojection `Q_0(A) = (A - λ_1 I)(A - λ_2 I)(A - λ_3 I)` and Sherman–Morrison. -/
theorem exists_measurable_rfTca_solver {N : ℕ} (hN : 1 ≤ N) {D γ : ℝ}
    (hγ0 : 0 < γ) (hγ_le : γ ≤ 1 / 100) :
    ∃ WRF : Matrix (Fin N) (Fin 2) ℝ → Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ,
      AEStronglyMeasurable WRF (rffMeasure N 2 1) ∧
      (∀ᵐ Ω ∂(rffMeasure N 2 1), IsRfTcaFeasible (rffMatrix Ω (theo1X D)) (WRF Ω)) ∧
      (∀ᵐ Ω ∂(rffMeasure N 2 1),
        WithLp.toLp 2 (fun i : Fin 4 ↦
            (centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω) i 0) ∈
          Matrix.OrderedSVD.hermitianEigenSpan
            (rfTcaOperator_isHermitian (rffMatrix Ω (theo1X D)) theo1ℓ γ) {⟨0, by omega⟩}) := by
  let A_of : Matrix (Fin N) (Fin 2) ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun Ω ↦ rfTcaOperator (rffMatrix Ω (theo1X D)) theo1ℓ γ
  have hA_herm : ∀ Ω, (A_of Ω).IsHermitian := fun Ω ↦
    rfTcaOperator_isHermitian (rffMatrix Ω (theo1X D)) theo1ℓ γ
  have hA_cont : Continuous A_of := by
    have heq : A_of = fun Ω ↦
        γ⁻¹ • (centeringMatrix 4 * schurTcaKernel (rffGramMatrix Ω (theo1X D)) theo1ℓ γ *
          centeringMatrix 4) := by
      ext Ω
      dsimp only [A_of]
      rw [rfTcaOperator_eq_smul_aux, rffGramMatrix_eq_mul]
    rw [heq]
    have hS_cont : Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
        schurTcaKernel (rffGramMatrix Ω (theo1X D)) theo1ℓ γ) :=
      continuous_schurTcaKernel_rffGram (theo1X D) theo1ℓ hγ0
    have hH : Continuous (fun _ : Matrix (Fin N) (Fin 2) ℝ ↦ centeringMatrix 4) := continuous_const
    have hγc : Continuous (fun _ : Matrix (Fin N) (Fin 2) ℝ ↦ γ⁻¹) := continuous_const
    exact hγc.smul ((hH.mul hS_cont).mul hH)
  have heig_cont : ∀ idx : Fin 4,
      Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
        Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) idx) := fun idx ↦ by
    refine Metric.continuous_iff.mpr fun Ω ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hA_cont Ω ε hε
    refine ⟨δ, hδ, fun Ω' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have hweyl : |Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω') idx -
        Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) idx| ≤ ‖A_of Ω' - A_of Ω‖ := by
      rw [Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀,
        Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀]
      exact Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm (hA_herm Ω') (hA_herm Ω) _
    have hsub : ‖A_of Ω' - A_of Ω‖ < ε := by
      simpa [dist_eq_norm] using hball Ω' hdist
    exact lt_of_le_of_lt hweyl hsub
  let Q0 : Matrix (Fin N) (Fin 2) ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun Ω ↦
    (A_of Ω - Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨1, by omega⟩ • 1) *
    (A_of Ω - Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨2, by omega⟩ • 1) *
    (A_of Ω - Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨3, by omega⟩ • 1)
  have hQ0_cont : Continuous Q0 := by
    have hfac : ∀ idx : Fin 4, Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
        A_of Ω - Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) idx •
          (1 : Matrix (Fin 4) (Fin 4) ℝ)) := fun idx ↦
      hA_cont.sub ((heig_cont idx).smul continuous_const)
    exact ((hfac ⟨1, by omega⟩).mul (hfac ⟨2, by omega⟩)).mul (hfac ⟨3, by omega⟩)
  let colVec : Matrix (Fin N) (Fin 2) ℝ → Fin 4 → Fin 4 → ℝ := fun Ω j i ↦ Q0 Ω i j
  let pickVec : Matrix (Fin N) (Fin 2) ℝ → Fin 4 → ℝ := fun Ω ↦
    if 0 < colVec Ω 0 ⬝ᵥ colVec Ω 0 then colVec Ω 0
    else if 0 < colVec Ω 1 ⬝ᵥ colVec Ω 1 then colVec Ω 1
    else if 0 < colVec Ω 2 ⬝ᵥ colVec Ω 2 then colVec Ω 2
    else colVec Ω 3
  let uTop : Matrix (Fin N) (Fin 2) ℝ → Fin 4 → ℝ := fun Ω ↦
    (Real.sqrt (pickVec Ω ⬝ᵥ pickVec Ω))⁻¹ • pickVec Ω
  let WRF : Matrix (Fin N) (Fin 2) ℝ → Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ := fun Ω ↦
    let Φ := rffMatrix Ω (theo1X D)
    let K := rffGramMatrix Ω (theo1X D)
    let lam0 := Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨0, by omega⟩
    let v0 := Φ *ᵥ (centeringMatrix 4 *ᵥ uTop Ω)
    let sL := Φ *ᵥ theo1ℓ
    let w := (γ * lam0)⁻¹ • (v0 - ((γ + theo1ℓ ⬝ᵥ (K *ᵥ theo1ℓ))⁻¹ * (sL ⬝ᵥ v0)) • sL)
    Matrix.of fun r _ ↦ w r
  have hWRF_meas : AEStronglyMeasurable WRF (rffMeasure N 2 1) := by
    have hcol_cont : ∀ j : Fin 4, Continuous (fun Ω ↦ colVec Ω j) := fun j ↦ by
      rw [continuous_pi_iff]; intro i
      exact (continuous_matrix_entry_l2 i j).comp hQ0_cont
    have hdot_meas : ∀ j : Fin 4, Measurable (fun Ω ↦ colVec Ω j ⬝ᵥ colVec Ω j) := fun j ↦ by
      simp only [dotProduct]
      have hc : Continuous (fun Ω ↦ ∑ i : Fin 4, colVec Ω j i * colVec Ω j i) := by
        have hcomp : ∀ i : Fin 4, Continuous (fun Ω ↦ colVec Ω j i) := fun i ↦
          (continuous_apply i).comp (hcol_cont j)
        fun_prop
      exact hc.measurable
    have hpick_meas : Measurable pickVec := by
      dsimp only [pickVec]
      refine Measurable.ite (measurableSet_lt measurable_const (hdot_meas 0))
        (hcol_cont 0).measurable ?_
      refine Measurable.ite (measurableSet_lt measurable_const (hdot_meas 1))
        (hcol_cont 1).measurable ?_
      refine Measurable.ite (measurableSet_lt measurable_const (hdot_meas 2))
        (hcol_cont 2).measurable (hcol_cont 3).measurable
    have hu_meas : Measurable uTop := by
      have hnorm : Measurable (fun Ω ↦ (Real.sqrt (pickVec Ω ⬝ᵥ pickVec Ω))⁻¹) := by
        have hdot : Measurable (fun Ω ↦ pickVec Ω ⬝ᵥ pickVec Ω) := by
          simp only [dotProduct]
          exact Finset.measurable_sum _ fun i _ ↦
            ((measurable_pi_apply i).comp hpick_meas).mul ((measurable_pi_apply i).comp hpick_meas)
        exact (Real.continuous_sqrt.measurable.comp hdot).inv
      exact hnorm.smul hpick_meas
    have hΦ_ent : ∀ (r : Fin N ⊕ Fin N) (j : Fin 4),
        Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦ rffMatrix Ω (theo1X D) r j) := fun r j ↦ by
      have hΩ : ∀ (k : Fin N) (a : Fin 2),
          Continuous fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦ Ω k a := fun k a ↦
        (continuous_apply a).comp (continuous_apply k)
      cases r with
      | inl k => simp_rw [rffMatrix_inl_apply, Matrix.mul_apply]; fun_prop
      | inr k => simp_rw [rffMatrix_inr_apply, Matrix.mul_apply]; fun_prop
    have hWRF_ent : ∀ (r : Fin N ⊕ Fin N) (j : Fin 1), Measurable (fun Ω ↦ WRF Ω r j) :=
      fun r _ ↦ by
        simp only [WRF, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hlam_m : Measurable (fun Ω ↦
            (γ * Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨0, by omega⟩)⁻¹) :=
          (measurable_const.mul (heig_cont ⟨0, by omega⟩).measurable).inv
        have hv0_m : ∀ q : Fin N ⊕ Fin N,
            Measurable (fun Ω ↦ (rffMatrix Ω (theo1X D) *ᵥ (centeringMatrix 4 *ᵥ uTop Ω)) q) :=
          fun q ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum _ fun i _ ↦ (hΦ_ent q i).measurable.mul
              (Finset.measurable_sum _ fun a _ ↦ measurable_const.mul
                ((measurable_pi_apply a).comp hu_meas))
        have hsL_m : ∀ q : Fin N ⊕ Fin N,
            Measurable (fun Ω ↦ (rffMatrix Ω (theo1X D) *ᵥ theo1ℓ) q) := fun q ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum _ fun i _ ↦ (hΦ_ent q i).measurable.mul measurable_const
        have hK_m : Measurable (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
            (γ + theo1ℓ ⬝ᵥ (rffGramMatrix Ω (theo1X D) *ᵥ theo1ℓ))⁻¹) := by
          have hc := continuous_rffGramMatrix (N := N) (theo1X D)
          have hKe : ∀ i j : Fin 4, Continuous fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
              rffGramMatrix Ω (theo1X D) i j := fun i j ↦
            (continuous_matrix_entry_l2 i j).comp hc
          have hq : Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
              theo1ℓ ⬝ᵥ (rffGramMatrix Ω (theo1X D) *ᵥ theo1ℓ)) := by
            simp only [dotProduct, Matrix.mulVec]; fun_prop
          exact (measurable_const.add hq.measurable).inv
        have hdot_m : Measurable (fun Ω ↦
            (rffMatrix Ω (theo1X D) *ᵥ theo1ℓ) ⬝ᵥ
              (rffMatrix Ω (theo1X D) *ᵥ (centeringMatrix 4 *ᵥ uTop Ω))) := by
          simp only [dotProduct]
          exact Finset.measurable_sum _ fun q _ ↦ (hsL_m q).mul (hv0_m q)
        exact hlam_m.mul ((hv0_m r).sub ((hK_m.mul hdot_m).mul (hsL_m r)))
    exact (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun j ↦
      hWRF_ent r j).aestronglyMeasurable
  have hsimple_ae : ∀ᵐ Ω ∂(rffMeasure N 2 1),
      0 < Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨0, by omega⟩ ∧
      Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨1, by omega⟩ <
        Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨0, by omega⟩ := by
    have hmp := measurePreserving_of_rffMeasure N 2 1
    have hnull_Ω : rffMeasure N 2 1 {Ω | cubicDisc3 (theo1M3 D γ fun r d ↦ Ω r d) = 0} = 0 := by
      have hmeas_c : MeasurableSet {Ω : Matrix (Fin N) (Fin 2) ℝ |
          cubicDisc3 (theo1M3 D γ fun r d ↦ Ω r d) = 0} := by
        have hc : Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
            cubicDisc3 (theo1M3 D γ fun r d ↦ Ω r d)) := by
          have hK_c := continuous_rffGramMatrix (N := N) (theo1X D)
          have hK_e : ∀ a b : Fin 4, Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
              rffGramMatrix Ω (theo1X D) a b) := fun a b ↦
            (continuous_matrix_entry_l2 a b).comp hK_c
          have hM3_c : ∀ i j : Fin 3, Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
              theo1M3 D γ (fun r d ↦ Ω r d) i j) := fun i j ↦ by
            simp only [theo1M3, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
              smul_eq_mul]
            change Continuous fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
              ∑ x : Fin 4, (∑ x_1 : Fin 4, theo1POrth i x_1 *
                ((γ + ∑ x_2 : Fin 4, eL x_2 *
                    ∑ x_3 : Fin 4, rffGramMatrix Ω (theo1X D) x_2 x_3 * eL x_3) *
                    rffGramMatrix Ω (theo1X D) x_1 x -
                  (∑ x_2 : Fin 4, rffGramMatrix Ω (theo1X D) x_1 x_2 * eL x_2) *
                    (∑ x_2 : Fin 4, rffGramMatrix Ω (theo1X D) x x_2 * eL x_2))) *
                theo1POrth j x
            fun_prop
          unfold cubicDisc3; dsimp only; simp only [Matrix.det_fin_three]
          have h00 := hM3_c 0 0; have h01 := hM3_c 0 1; have h02 := hM3_c 0 2
          have h10 := hM3_c 1 0; have h11 := hM3_c 1 1; have h12 := hM3_c 1 2
          have h20 := hM3_c 2 0; have h21 := hM3_c 2 1; have h22 := hM3_c 2 2
          fun_prop
        exact (isClosed_eq hc continuous_const).measurableSet
      rw [← hmp.measure_preimage hmeas_c.nullMeasurableSet]
      exact theo1M3_disc_nonzero_ae hN hγ0 hγ_le
    have hae_ne : ∀ᵐ Ω ∂(rffMeasure N 2 1), cubicDisc3 (theo1M3 D γ fun r d ↦ Ω r d) ≠ 0 := by
      rw [ae_iff]; simpa using hnull_Ω
    filter_upwards [hae_ne] with Ω hdisc_ne
    exact rfTca_topEig_simple_of_disc_ne_zero hγ0 Ω hdisc_ne
  have hop_smul : ∀ (c : ℝ) (v : Fin 4 → ℝ), MulOpposite.op c • v = c • v := fun c v ↦ by
    ext i; simp [mul_comm]
  have hQ0_action : ∀ Ω,
      Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨1, by omega⟩ <
        Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨0, by omega⟩ →
      0 < Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) ⟨0, by omega⟩ →
      IsRfTcaFeasible (rffMatrix Ω (theo1X D)) (WRF Ω) ∧
      WithLp.toLp 2 (fun i : Fin 4 ↦
          (centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω) i 0) ∈
        Matrix.OrderedSVD.hermitianEigenSpan (hA_herm Ω) {⟨0, by omega⟩} := by
    intro Ω hgap01 hlam0_pos
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA_herm Ω)
    let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    let lam : Fin 4 → ℝ := fun i ↦ Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) i
    let c0 : ℝ := (lam 0 - lam 1) * (lam 0 - lam 2) * (lam 0 - lam 3)
    have hc0_pos : 0 < c0 := by
      have h12 := Matrix.OrderedSVD.hermitianEigVal_antitone (hA_herm Ω)
        (show (1 : Fin 4) ≤ 2 by decide)
      have h23 := Matrix.OrderedSVD.hermitianEigVal_antitone (hA_herm Ω)
        (show (2 : Fin 4) ≤ 3 by decide)
      have h01' : Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) 1 <
          Matrix.OrderedSVD.hermitianEigVal (hA_herm Ω) 0 := hgap01
      have h01 : 0 < lam 0 - lam 1 := by dsimp only [lam]; linarith
      have h02 : 0 < lam 0 - lam 2 := by dsimp only [lam]; linarith
      have h03 : 0 < lam 0 - lam 3 := by dsimp only [lam]; linarith
      dsimp only [c0]; positivity
    have hbas_eig : ∀ i : Fin 4, A_of Ω *ᵥ (bas i).ofLp = lam i • (bas i).ofLp := fun i ↦ by
      have h := hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) i
      dsimp only [lam]; rw [Matrix.OrderedSVD.hermitianEigVal_def]
      exact congrArg WithLp.ofLp h
    have hQ0_bas : ∀ i : Fin 4,
        Q0 Ω *ᵥ (bas i).ofLp = (if i = 0 then c0 else 0) • (bas i).ofLp := fun i ↦ by
      have hshift : ∀ (c : ℝ),
          (A_of Ω - c • 1) *ᵥ (bas i).ofLp = (lam i - c) • (bas i).ofLp := fun c ↦ by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hbas_eig i, sub_smul]
      dsimp only [Q0]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hshift, Matrix.mulVec_smul, hshift, smul_smul, Matrix.mulVec_smul, hshift, smul_smul]
      fin_cases i
      · simp [c0, lam]; ring_nf
      · simp [lam]
      · simp [lam]
      · simp [lam]
    have hQ0_any : ∀ x : Fin 4 → ℝ,
        Q0 Ω *ᵥ x = (c0 * ((bas 0).ofLp ⬝ᵥ x)) • (bas 0).ofLp := fun x ↦ by
      let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 x
      have hy : x = ∑ i : Fin 4, ((bas i).ofLp ⬝ᵥ x) • (bas i).ofLp := by
        have h := congrArg WithLp.ofLp (bas.sum_repr y).symm
        simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, OrthonormalBasis.repr_apply_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, y] using h
      conv_lhs => rw [hy]
      rw [Matrix.mulVec_sum, Finset.sum_eq_single (0 : Fin 4)]
      · rw [Matrix.mulVec_smul, hQ0_bas 0]
        simp only [↓reduceIte, smul_smul, mul_comm]
      · intro i _ hi
        simp only [Matrix.mulVec_smul, hQ0_bas i, hi, ↓reduceIte, zero_smul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcol_eq : ∀ j : Fin 4, colVec Ω j = (c0 * (bas 0).ofLp j) • (bas 0).ofLp := fun j ↦ by
      have h1 : colVec Ω j = Q0 Ω *ᵥ Pi.single j (1 : ℝ) := by
        ext i; simp [colVec, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, hQ0_any]
      have hdot : (bas 0).ofLp ⬝ᵥ Pi.single j (1 : ℝ) = (bas 0).ofLp j := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot]
    have hbas0_norm : (bas 0).ofLp ⬝ᵥ (bas 0).ofLp = 1 := by
      have h := EuclideanSpace.norm_sq_eq (bas 0)
      rw [bas.norm_eq_one 0, one_pow] at h
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
    have hcol_dot : ∀ j : Fin 4,
        colVec Ω j ⬝ᵥ colVec Ω j = (c0 * (bas 0).ofLp j) ^ 2 := fun j ↦ by
      rw [hcol_eq j, smul_dotProduct, dotProduct_smul, hbas0_norm, smul_eq_mul, smul_eq_mul]
      ring
    have hex_nz : ∃ j : Fin 4, 0 < colVec Ω j ⬝ᵥ colVec Ω j := by
      by_contra hnone
      push Not at hnone
      have hsum : ∑ j : Fin 4, ((bas 0).ofLp j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h1 := hnone j
        rw [hcol_dot j] at h1
        have h2 : c0 * (bas 0).ofLp j = 0 := by nlinarith [sq_nonneg (c0 * (bas 0).ofLp j)]
        have h3 : (bas 0).ofLp j = 0 := (mul_eq_zero.mp h2).resolve_left hc0_pos.ne'
        simp [h3]
      have hsum1 : ∑ j : Fin 4, ((bas 0).ofLp j) ^ 2 = 1 := by
        simpa [dotProduct, sq] using hbas0_norm
      linarith
    have hpick_col : ∃ j : Fin 4, pickVec Ω = colVec Ω j ∧ 0 < colVec Ω j ⬝ᵥ colVec Ω j := by
      dsimp only [pickVec]
      by_cases h0 : 0 < colVec Ω 0 ⬝ᵥ colVec Ω 0
      · exact ⟨0, by simp [h0], h0⟩
      · by_cases h1 : 0 < colVec Ω 1 ⬝ᵥ colVec Ω 1
        · exact ⟨1, by simp [h0, h1], h1⟩
        · by_cases h2 : 0 < colVec Ω 2 ⬝ᵥ colVec Ω 2
          · exact ⟨2, by simp [h0, h1, h2], h2⟩
          · obtain ⟨j, hj⟩ := hex_nz
            have hj3 : j = 3 := by
              fin_cases j
              · exact absurd hj h0
              · exact absurd hj h1
              · exact absurd hj h2
              · rfl
            subst hj3
            exact ⟨3, by simp [h0, h1, h2], hj⟩
    obtain ⟨j0, hpick_eq, hpick_pos⟩ := hpick_col
    have hu_span : ∃ s : ℝ, |s| = 1 ∧ uTop Ω = s • (bas 0).ofLp := by
      dsimp only [uTop]
      rw [hpick_eq, hcol_dot j0, hcol_eq j0, smul_smul, Real.sqrt_sq_eq_abs]
      have hne : c0 * (bas 0).ofLp j0 ≠ 0 := by
        intro h; rw [hcol_dot j0, h, zero_pow (by norm_num)] at hpick_pos; linarith
      refine ⟨|c0 * (bas 0).ofLp j0|⁻¹ * (c0 * (bas 0).ofLp j0), ?_, rfl⟩
      rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hne)]
    obtain ⟨s, hs_abs, hu_eq⟩ := hu_span
    have hu_norm : uTop Ω ⬝ᵥ uTop Ω = 1 := by
      rw [hu_eq, smul_dotProduct, dotProduct_smul, hbas0_norm, smul_eq_mul, smul_eq_mul]
      have : s ^ 2 = 1 := by rw [← sq_abs, hs_abs]; norm_num
      linarith
    have hAu : A_of Ω *ᵥ uTop Ω = lam 0 • uTop Ω := by
      rw [hu_eq, Matrix.mulVec_smul, hbas_eig 0, smul_comm]
    have hHΦW : ∀ i : Fin 4,
        (centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω) i 0 = uTop Ω i := by
      let Φ := rffMatrix Ω (theo1X D)
      let K := rffGramMatrix Ω (theo1X D)
      let v0 := Φ *ᵥ (centeringMatrix 4 *ᵥ uTop Ω)
      let sL := Φ *ᵥ theo1ℓ
      let w : Fin N ⊕ Fin N → ℝ :=
        (γ * lam 0)⁻¹ • (v0 - ((γ + theo1ℓ ⬝ᵥ (K *ᵥ theo1ℓ))⁻¹ * (sL ⬝ᵥ v0)) • sL)
      have hcolW : (centeringMatrix 4 * Φᵀ * WRF Ω) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) =
          centeringMatrix 4 *ᵥ (Φᵀ *ᵥ w) := by
        have hwcol : WRF Ω *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = w := by
          ext r; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one]; rfl
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hwcol]
      have hΦw : centeringMatrix 4 *ᵥ (Φᵀ *ᵥ w) = uTop Ω := by
        have hΦv0 : Φᵀ *ᵥ v0 = K *ᵥ (centeringMatrix 4 *ᵥ uTop Ω) := by
          dsimp only [v0, K]; rw [Matrix.mulVec_mulVec, ← rffGramMatrix_eq_mul]
        have hΦsL : Φᵀ *ᵥ sL = K *ᵥ theo1ℓ := by
          dsimp only [sL, K]; rw [Matrix.mulVec_mulVec, ← rffGramMatrix_eq_mul]
        have hsLv0 : sL ⬝ᵥ v0 = (K *ᵥ theo1ℓ) ⬝ᵥ (centeringMatrix 4 *ᵥ uTop Ω) := by
          dsimp only [sL, v0]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΦsL]
        have hSchur : Φᵀ *ᵥ (v0 - ((γ + theo1ℓ ⬝ᵥ (K *ᵥ theo1ℓ))⁻¹ * (sL ⬝ᵥ v0)) • sL) =
            schurTcaKernel K theo1ℓ γ *ᵥ (centeringMatrix 4 *ᵥ uTop Ω) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hΦv0, hΦsL, hsLv0, schurTcaKernel_eq_sub,
            Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hop_smul, smul_smul]
        dsimp only [w]
        rw [Matrix.mulVec_smul, hSchur, Matrix.mulVec_smul]
        have hA_act : A_of Ω *ᵥ uTop Ω =
            γ⁻¹ • (centeringMatrix 4 *ᵥ
              (schurTcaKernel K theo1ℓ γ *ᵥ (centeringMatrix 4 *ᵥ uTop Ω))) := by
          dsimp only [A_of, Φ, K]
          rw [rfTcaOperator_eq_smul_aux, ← rffGramMatrix_eq_mul, Matrix.smul_mulVec,
            Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hγA : centeringMatrix 4 *ᵥ
            (schurTcaKernel K theo1ℓ γ *ᵥ (centeringMatrix 4 *ᵥ uTop Ω)) =
            (γ * lam 0) • uTop Ω := by
          have h1 := congrArg (γ • ·) hA_act
          rw [hAu] at h1
          conv at h1 => lhs; rw [smul_smul]
          conv at h1 => rhs; rw [smul_smul, mul_inv_cancel₀ hγ0.ne', one_smul]
          exact h1.symm
        rw [hγA, smul_smul]
        have hcancel : (γ * lam 0)⁻¹ * (γ * lam 0) = 1 :=
          inv_mul_cancel₀ (mul_pos hγ0 hlam0_pos).ne'
        rw [hcancel, one_smul]
      intro i
      have h0 := congrFun (hcolW.trans hΦw) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h0
    refine ⟨?_, ?_⟩
    · rw [isRfTcaFeasible_iff_orthonormalCols]
      ext a b
      fin_cases a; fin_cases b
      let M := centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω
      change (Mᵀ * M) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.one_apply_eq]
      simp_rw [M, hHΦW]
      simpa [dotProduct] using hu_norm
    · have hfun : WithLp.toLp 2 (fun i : Fin 4 ↦
          (centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω) i 0) = s • bas 0 := by
        apply WithLp.ofLp_injective 2
        ext i; simp [hHΦW i, hu_eq]
      rw [hfun, ← hermitianEigenSpan_singleton]
      exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨WRF, hWRF_meas, ?_, ?_⟩
  · filter_upwards [hsimple_ae] with Ω ⟨h0, h1⟩
    exact (hQ0_action Ω h1 h0).1
  · filter_upwards [hsimple_ae] with Ω ⟨h0, h1⟩
    exact (hQ0_action Ω h1 h0).2

end MeasurableSolverAndNullSets

end Papers.arxiv_2311_04686
