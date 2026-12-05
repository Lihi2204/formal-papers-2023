module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, "A Principle for Global
   Optimization with Gradients", arXiv:2308.09556 (v1), https://arxiv.org/abs/2308.09556.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09556.ConsistencyAndRastrigin
public import Papers.arxiv_2308_09556.Defs
public import Papers.arxiv_2308_09556.LyapunovConditions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance

/-!
# Benchmark Optima, Concrete Instances, and Formalization-Note Counterexamples

Verification of Section 3 benchmark global minima (`main.tex:483, 560, 571-604, 659`), concrete
non-degenerate instances in dimension `n = 2` for Theorem 2.1, Corollary 2.1, Assumption 2.1,
Theorem 2.2, and Theorem 2.3, and counterexamples illustrating the three formalization notes for
`arXiv:2308.09556v1`.

## Main declarations

* `Papers.arxiv_2308_09556.levyFun_nonneg`, `Papers.arxiv_2308_09556.levyFun_one`,
  `Papers.arxiv_2308_09556.salomonFun_nonneg`, `Papers.arxiv_2308_09556.salomonFun_zero`,
  `Papers.arxiv_2308_09556.rcigarFunWith_nonneg`,
  `Papers.arxiv_2308_09556.rcigarFunWith_zero`, `Papers.arxiv_2308_09556.rcigarFun_nonneg`,
  `Papers.arxiv_2308_09556.rcigarFun_zero`,
  `Papers.arxiv_2308_09556.isMinOn_exp1Objective_zero`: global minimum proofs (`0` for
  Levy, Salomon, Rastrigin-cigar; at `0` for `exp1Objective`).
* `Papers.arxiv_2308_09556.abs_inner_div_norm_le_one`,
  `Papers.arxiv_2308_09556.cos_vecAngle`,
  `Papers.arxiv_2308_09556.exp2Linesearch_isMinOn`,
  `Papers.arxiv_2308_09556.exp2Scaling_pos`,
  `Papers.arxiv_2308_09556.exp3Scaling_pos`: Section 3 operator properties.
* `Papers.arxiv_2308_09556.thm_nsc_cor_nsc_witness_fin2`,
  `Papers.arxiv_2308_09556.glivenkoCantelliAssump_witness`,
  `Papers.arxiv_2308_09556.thm_lanc_witness_fin2`,
  `Papers.arxiv_2308_09556.thm_resb_witness_fin2`: non-degenerate `n = 2` concrete instances.
* `Papers.arxiv_2308_09556.erratum_alg_nlqn_unscaled_mismatch`,
  `Papers.arxiv_2308_09556.erratum_remark_ii_counterexample`,
  `Papers.arxiv_2308_09556.erratum_resb_factor_half_discrepancy`: counterexamples illustrating
  the three formalization notes under the stated hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2308.09556v1`):
  * Sections 3.1–3.3 (`main.tex:478-727`): Section 3 benchmark bounds
    and operator properties (`BenchmarkProperties`).
  * Theorem 2.1, Corollary 2.1, Remark 1, Assumption 2.1, Theorem 2.2, Theorem 2.3:
    concrete instances (`NonVacuityWitnesses`).

## Formalization notes

Illustrates three adjustments documented in `README.md#formalization-notes` for
`arXiv:2308.09556v1`: (1) the missing scaling factor $\sigma_t$ in Algorithm 1 line 3
(`main.tex:96`) relative to Theorem 2.1 (`main.tex:132-154`); (2) the unscaled measure $\Pr$ vs.
$\Pr_\sigma$ in Remark (ii) to Theorem 2.2 (`main.tex:299`); and (3) the omitted factor $1/2$ at
`main.tex:436-441` in the proof of Theorem 2.3.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2308_09556

/-! ### 1. Section 3 Benchmark Optima and Experimental Operators -/

section BenchmarkProperties

/-- Global lower bound `0 ≤ levyFun x` (Figure 2, `main.tex:659`). -/
theorem levyFun_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ levyFun x := by
  rw [levyFun_def]
  split_ifs with hn
  · dsimp only
    have h1 : 0 ≤ Real.sin (Real.pi * (1 + (x ⟨0, hn⟩ - 1) / 4)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 + (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - 1) / 4 - 1) ^ 2 *
        (1 + Real.sin (2 * Real.pi *
          (1 + (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - 1) / 4)) ^ 2) := by
      positivity
    have h3 : 0 ≤ ∑ i : Fin (n - 1),
        (1 + (x ⟨i.1, by omega⟩ - 1) / 4 - 1) ^ 2 *
          (1 + 10 * Real.sin (Real.pi * (1 + (x ⟨i.1, by omega⟩ - 1) / 4) + 1) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  · exact le_rfl

/-- `levyFun` attains `0` at `(1, ..., 1)` (Figure 2, `main.tex:659`). -/
theorem levyFun_one {n : ℕ} :
    levyFun (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) = 0 := by
  rw [levyFun_def]
  split_ifs with hn
  · simp [Real.sin_pi]
  · rfl

/-- Global lower bound `0 ≤ salomonFun x` (Figure 2, `main.tex:659`). -/
theorem salomonFun_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ salomonFun x := by
  rw [salomonFun_def]
  have hcos : Real.cos (12 * Real.pi * ‖x‖) ≤ 1 := Real.cos_le_one _
  have hnorm : 0 ≤ ‖x‖ := norm_nonneg x
  linarith

/-- `salomonFun` attains `0` at `0` (Figure 2, `main.tex:659`). -/
theorem salomonFun_zero {n : ℕ} : salomonFun (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [salomonFun_def]
  simp

/-- Global lower bound `0 ≤ rcigarFunWith d x` whenever `∀ i, 0 ≤ d i`. -/
theorem rcigarFunWith_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rcigarFunWith d x := by
  rw [rcigarFunWith_def]
  have hquad : 0 ≤ ∑ i : Fin n, d i * (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)
  have hcos : ∑ i : Fin n, 10 * Real.cos (20 * Real.pi * x i) ≤ (10 : ℝ) * n := by
    calc
      ∑ i : Fin n, 10 * Real.cos (20 * Real.pi * x i)
          ≤ ∑ _i : Fin n, (10 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [Real.cos_le_one (20 * Real.pi * x i)]
      _ = (10 : ℝ) * n := by simp [mul_comm]
  linarith

/-- `rcigarFunWith d` attains `0` at `0`. -/
theorem rcigarFunWith_zero {n : ℕ} (d : Fin n → ℝ) :
    rcigarFunWith d (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [rcigarFunWith_def]
  simp [mul_comm]

/-- Global lower bound `0 ≤ rcigarFun x` (Figure 2, `main.tex:659`). -/
theorem rcigarFun_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rcigarFun x := by
  rw [rcigarFun_def]
  exact rcigarFunWith_nonneg (fun i ↦ by positivity) x

/-- `rcigarFun` attains `0` at `0` (Figure 2, `main.tex:659`). -/
theorem rcigarFun_zero {n : ℕ} : rcigarFun (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [rcigarFun_def]
  exact rcigarFunWith_zero _

/-- The origin `0` is a global minimizer of `exp1Objective`
(Figure 1, `main.tex:560`). -/
theorem isMinOn_exp1Objective_zero : IsMinOn exp1Objective Set.univ 0 := by
  intro x _
  change exp1Objective 0 ≤ exp1Objective x
  rw [exp1Objective_def, exp1Objective_def]
  have h0 :
      (∑ i : Fin 20, (1 + (i : ℝ) * (100 / 19)) * ((0 : EuclideanSpace ℝ (Fin 20)) i) ^ 2) -
        ∑ i : Fin 20, 10 * Real.cos (20 * Real.pi * (0 : EuclideanSpace ℝ (Fin 20)) i) =
      -200 := by
    simp
    norm_num
  have hquad : 0 ≤ ∑ i : Fin 20, (1 + (i : ℝ) * (100 / 19)) * (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hcos : ∑ i : Fin 20, 10 * Real.cos (20 * Real.pi * x i) ≤ 200 := by
    calc
      ∑ i : Fin 20, 10 * Real.cos (20 * Real.pi * x i)
          ≤ ∑ _i : Fin 20, (10 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [Real.cos_le_one (20 * Real.pi * x i)]
      _ = 200 := by simp; norm_num
  linarith

/-- Well-definedness of the argument of `Real.arccos` in `vecAngle`, including at zero vectors. -/
theorem abs_inner_div_norm_le_one {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    |⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)| ≤ 1 := by
  by_cases huv : ‖u‖ * ‖v‖ = 0
  · simp [huv]
  · have hpos : 0 < ‖u‖ * ‖v‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm huv)
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).mpr (abs_real_inner_le_norm u v)

/-- Cosine recovery identity `cos (vecAngle u v) = ⟪u, v⟫ / (‖u‖ * ‖v‖)`. -/
theorem cos_vecAngle {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    Real.cos (vecAngle u v) = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
  rw [vecAngle_def]
  have h := abs_le.mp (abs_inner_div_norm_le_one u v)
  exact Real.cos_arccos h.1 h.2

/-- Optimality of `exp2Linesearch` on the finite candidate set `exp2LineSearchCandidates`. -/
theorem exp2Linesearch_isMinOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx negB x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn f (exp2LineSearchCandidates Δx negB x : Set (EuclideanSpace ℝ (Fin n)))
      (exp2Linesearch f Δx negB x) :=
  fun y hy ↦ exp2Linesearch_le f Δx negB x y hy

/-- Positivity preservation of the Experiment 2 step-size adaptation rule. -/
theorem exp2Scaling_pos {n : ℕ} {σ₀ σₜ : ℝ} (h₀ : 0 < σ₀) (hₜ : 0 < σₜ)
    (dx : EuclideanSpace ℝ (Fin n)) : 0 < exp2Scaling σ₀ σₜ dx := by
  rw [exp2Scaling_def]
  dsimp only
  split_ifs <;> linarith

/-- Positivity preservation of the Experiment 3 step-size adaptation rule. -/
theorem exp3Scaling_pos {n : ℕ} {σ₀ σₜ : ℝ} (h₀ : 0 < σ₀) (hₜ : 0 < σₜ)
    (dx : EuclideanSpace ℝ (Fin n)) : 0 < exp3Scaling σ₀ σₜ dx := by
  rw [exp3Scaling_def]
  dsimp only
  split_ifs <;> linarith

end BenchmarkProperties

/-! ### 2. Concrete Non-Degenerate Instances (`n = 2`) -/

section NonVacuityWitnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete instance in dimension `n = 2`, sample count `k = 3`, and scale `σ = 1 / 2`
for Theorem 2.1, Corollary 2.1, and Remark 1 on a coupled
non-diagonal quadratic objective `f = quadApprox A₀ b₀`. -/
theorem thm_nsc_cor_nsc_witness_fin2 :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
    let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), -1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadApprox A₀ b₀
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let σ : ℝ := 1 / 2
    let z : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let Atilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 2]]
    let Δx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-9 / 7 : ℝ), 4 / 7]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (Atilde + Atildeᵀ)
    let b : EuclideanSpace ℝ (Fin 2) := colMean (sampleGradMatrix f x σ z) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A + Aᵀ) (colMean (samplePointMatrix σ z))
    IsPosQuadratic Atilde ∧
      IsLyapunovStepSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) Atilde Δx ∧
      IsBestQuadApprox f x σ z A b ∧
      IsMinOn (quadApprox A b) Set.univ Δx ∧
      (∀ x', IsMinOn (quadApprox A b) Set.univ x' → x' = Δx) ∧
      ∃ ΔxTR ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        IsMinOn (quadApprox A b) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ΔxTR := by
  intro A₀ b₀ f x σ z Atilde Δx A b
  have hAtilde_pos : IsPosQuadratic Atilde := by
    rw [isPosQuadratic_iff]
    intro v hv
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hquad : v ⬝ᵥ (Atilde *ᵥ v) = (v 0 + v 1 / 2) ^ 2 + (7 / 4 : ℝ) * (v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Atilde, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    rcases hv_ne with hv0 | hv1
    · by_cases h1 : v 1 = 0
      · have hv0_sq : 0 < (v 0 + v 1 / 2) ^ 2 := by
          rw [h1, zero_div, add_zero]
          exact sq_pos_of_ne_zero hv0
        have h1_sq : 0 ≤ (7 / 4 : ℝ) * (v 1) ^ 2 := by positivity
        linarith
      · positivity
    · positivity
  have hAtilde_symm : Atildeᵀ = Atilde := by
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Atilde]
  have hAAtide : A + Aᵀ = Atilde := by
    have hA : A = (1 / 2 : ℝ) • Atilde := by
      dsimp only [A]
      rw [hAtilde_symm, ← two_smul ℝ Atilde, smul_smul,
        show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    rw [hA, Matrix.transpose_smul, hAtilde_symm, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hAA₀ : A + Aᵀ = A₀ + A₀ᵀ := by
    rw [hAAtide]
    ext i j
    rw [Matrix.add_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Atilde, A₀] <;> norm_num
  have hgrad_match : ∀ j : Fin 3,
      gradient (quadApprox A b₀) (σ • z j) = gradient f (x + σ • z j) := by
    intro j
    have hq_eq : quadApprox A b₀ = f := by
      ext u
      change quadApprox A b₀ u = quadApprox A₀ b₀ u
      rw [quadApprox_def, quadApprox_def, hAA₀]
    rw [hq_eq, show x + σ • z j = σ • z j from zero_add _]
  have hbest₀ : IsBestQuadApprox f x σ z A b₀ := by
    rw [isBestQuadApprox_iff]
    intro A' b'
    have hzero : approxLeastSquaresObj f x σ z A b₀ = 0 := by
      rw [approxLeastSquaresObj_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hgrad_match j, sub_self, norm_zero, sq, mul_zero]
    rw [hzero, approxLeastSquaresObj_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNsc₀ : IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A b₀ :=
    (isBestQuadApprox_iff_isNscSystem (by omega : 0 < 3) f x σ z A b₀).mp hbest₀
  rw [isNscSystem_def] at hNsc₀
  have hb_eq : b = b₀ := hNsc₀.2.symm
  have hlyapEq :
      Atilde * ((samplePointMatrix σ z -
          replicateColMat 3 (colMean (samplePointMatrix σ z))) * (samplePointMatrix σ z)ᵀ) +
        (samplePointMatrix σ z * (samplePointMatrix σ z -
          replicateColMat 3 (colMean (samplePointMatrix σ z)))ᵀ) * Atilde =
        (sampleGradMatrix f x σ z -
            replicateColMat 3 (colMean (sampleGradMatrix f x σ z))) * (samplePointMatrix σ z)ᵀ +
          samplePointMatrix σ z *
            (sampleGradMatrix f x σ z -
              replicateColMat 3 (colMean (sampleGradMatrix f x σ z)))ᵀ := by
    have h1 := hNsc₀.1
    rw [hAAtide] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hstat : Matrix.toEuclideanCLM (𝕜 := ℝ) (Atilde + Atildeᵀ) Δx = -b := by
    rw [hb_eq, hAtilde_symm]
    apply WithLp.ofLp_injective
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_neg]
    fin_cases i <;>
      simp [Atilde, Δx, b₀, Matrix.add_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hsys : IsLyapunovStepSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) Atilde Δx :=
    (isLyapunovStepSystem_def _ _ Atilde Δx).mpr ⟨hstat, hlyapEq⟩
  obtain ⟨hbest, hmin, huniq⟩ :=
    cor_nsc_unique_step (by omega : 0 < 3) f x σ z Atilde Δx hAtilde_pos hsys
  obtain ⟨_, htr⟩ :=
    exists_trustRegion_bestQuadApprox_of_lyapunov (by omega : 0 < 3) f x σ z Atilde hlyapEq
  exact ⟨hAtilde_pos, hsys, hbest, hmin, huniq, htr⟩

/-- Concrete instance for Assumption 2.1 (`GlivenkoCantelliAssump`). -/
theorem glivenkoCantelliAssump_witness :
    GlivenkoCantelliAssump
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
      (Measure.dirac (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))))
      (fun _ ↦ 0) := by
  rw [glivenkoCantelliAssump_iff]
  intro σ _ A b
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0 = 0 :=
    (hasGradientAt_const (0 : EuclideanSpace ℝ (Fin 2)) (0 : ℝ)).gradient
  have hres_eq :
      quadGradResidual (scaledMeasure σ (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ 0) (quadApprox A b) = ‖b‖ ^ 2 := by
    rw [quadGradResidual_scaledMeasure, integral_dirac]
    simp only [smul_zero, gradient_quadApprox, map_zero, zero_add, hgrad0, sub_zero]
  have hmeas_zero : ∀ k : ℕ,
      Measure.dirac (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        {ω | ε ≤ ‖(1 / ((k + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (k + 1),
            ‖gradient (quadApprox A b) (σ • ω j) -
              gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (σ • ω j)‖ ^ 2 -
          quadGradResidual (scaledMeasure σ (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))))
            (fun _ ↦ 0) (quadApprox A b)‖} = 0 := by
    intro k
    rw [hres_eq]
    have hnotmem : (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∉
        {ω : ℕ → EuclideanSpace ℝ (Fin 2) |
          ε ≤ ‖(1 / ((k + 1 : ℕ) : ℝ)) *
            ∑ j : Fin (k + 1),
              ‖gradient (quadApprox A b) (σ • ω j) -
                gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (σ • ω j)‖ ^ 2 -
            ‖b‖ ^ 2‖} := by
      simp only [Set.mem_ofPred_eq, smul_zero, gradient_quadApprox, map_zero, zero_add, hgrad0,
        sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * ‖b‖ ^ 2) - ‖b‖ ^ 2 = 0 by
        field_simp [hk]; ring, norm_zero]
      linarith
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnotmem]
  exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ (hmeas_zero k).symm)

private lemma hasGradientAt_coord_sin {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin (y i))
      (Real.cos (x i) • EuclideanSpace.basisFun (Fin n) ℝ i) x := by
  have hproj : ∀ y : EuclideanSpace ℝ (Fin n),
      y i = ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫_ℝ := fun y ↦ by
    simp [PiLp.inner_apply]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin (y i)) =
      fun y ↦ Real.sin ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫_ℝ :=
    funext fun y ↦ by rw [hproj y]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun y ↦ ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.basisFun (Fin n) ℝ i)) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.basisFun (Fin n) ℝ i)).hasFDerivAt
  have hcomp := (Real.hasDerivAt_sin ⟪EuclideanSpace.basisFun (Fin n) ℝ i, x⟫_ℝ).comp_hasFDerivAt
    x hlin
  have hdual : Real.cos (x i) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (Real.cos (x i) • EuclideanSpace.basisFun (Fin n) ℝ i) := by
    ext v
    simp
  rw [← hproj x] at hcomp
  change HasFDerivAt (fun y ↦ Real.sin ⟪EuclideanSpace.basisFun (Fin n) ℝ i, y⟫_ℝ) _ x at hcomp
  rwa [hdual] at hcomp

/-- Concrete instance in dimension `n = 2` under `stdGaussian` for Theorem 2.2
(`consistency_of_con`): every hypothesis (`Integrable (‖z‖^2)`, `Differentiable`, `IsQuadraticFun`,
bounded disturbance gradient `‖∇g‖ ≤ 2`, and `(CON) > 0`) holds simultaneously. -/
theorem thm_lanc_witness_fin2 :
    let Pr : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    let r : EuclideanSpace ℝ (Fin 2) → ℝ :=
      quadApprox ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sin (x 0) + Real.sin (x 1)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := r + g
    let qStar : EuclideanSpace ℝ (Fin 2) → ℝ :=
      quadApprox (Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]]) 0
    let M : ℝ := 2
    Integrable (fun z ↦ ‖z‖ ^ 2) Pr ∧
      Differentiable ℝ f ∧
      IsQuadraticFun r ∧
      (∀ z, ‖gradient g z‖ ≤ M) ∧
      IsQuadraticFun qStar ∧
      0 < ∫ z, ‖gradient (qStar - r) z - gradient (qStar - r) 0‖ ^ 2 ∂Pr ∧
      ∃ σStar : ℝ, 0 < σStar ∧ ∀ σ : ℝ, σStar ≤ σ →
        qStar ∉ argminSet (quadGradResidual (scaledMeasure σ Pr) f) {q | IsQuadraticFun q} := by
  intro Pr r g f qStar M
  have hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp IsGaussian.memLp_two_id
  have hr : IsQuadraticFun r := quadApprox_isQuadraticFun _ _
  have hqStar : IsQuadraticFun qStar := quadApprox_isQuadraticFun _ _
  have hg_grad : ∀ z, HasGradientAt g
      (Real.cos (z 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.cos (z 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_coord_sin (0 : Fin 2) z).hasFDerivAt.add
      (hasGradientAt_coord_sin (1 : Fin 2) z).hasFDerivAt
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_grad z).differentiableAt
  have hf_diff : Differentiable ℝ f := (differentiable_of_isQuadraticFun hr).add hg_diff
  have hM : ∀ z, ‖gradient g z‖ ≤ M := by
    intro z
    rw [(hg_grad z).gradient]
    have h1 : ‖Real.cos (z 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
      exact Real.abs_cos_le_one _
    have h2 : ‖Real.cos (z 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
      exact Real.abs_cos_le_one _
    exact (norm_add_le _ _).trans (by dsimp only [M]; linarith)
  have hgrad_diff : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradient (qStar - r) z - gradient (qStar - r) 0 =
        (2 * z 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    intro z
    have hq_diff : Differentiable ℝ qStar := differentiable_of_isQuadraticFun hqStar
    have hr_diff : Differentiable ℝ r := differentiable_of_isQuadraticFun hr
    have hsub : ∀ u, gradient (qStar - r) u =
        (2 * u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      intro u
      have hfd : gradient (qStar - r) u = gradient qStar u - gradient r u := by
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
        simp only [toDual_gradient, map_sub]
        exact fderiv_sub (hq_diff u) (hr_diff u)
      rw [hfd]
      dsimp only [qStar, r]
      have hAq_symm : (Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]])ᵀ =
          Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]] := by
        ext i j
        rw [Matrix.transpose_apply]
        fin_cases i <;> fin_cases j <;> simp
      have hAr_symm : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Matrix.transpose_smul, Matrix.transpose_one]
      rw [gradient_quadApprox, gradient_quadApprox, hAq_symm, hAr_symm]
      apply WithLp.ofLp_injective
      ext i
      rw [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_smul,
        WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.ofLp_toEuclideanCLM,
        Matrix.ofLp_toEuclideanCLM]
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply]
    rw [hsub z, hsub 0]
    simp
  have hnorm_diff : ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖gradient (qStar - r) z - gradient (qStar - r) 0‖ ^ 2 = 4 * (z 0) ^ 2 := by
    intro z
    rw [hgrad_diff z, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one, sq_abs]
    ring
  have hvar : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; Pr] = 1 := by
    have hPr_eq : Pr = ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      multivariateGaussian_zero_one.symm
    rw [hPr_eq]
    simpa using variance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) (Matrix.PosSemidef.one (n := Fin 2)) 0
  have hint_z0 : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 ∂Pr = 0 := by
    have hid := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := Pr))
    simpa [Pr, integral_id_stdGaussian] using hid
  have hint_sq : ∫ z : EuclideanSpace ℝ (Fin 2), (z 0) ^ 2 ∂Pr = 1 := by
    rw [← variance_of_integral_eq_zero (by fun_prop) hint_z0]
    exact hvar
  have hCON : 0 < ∫ z, ‖gradient (qStar - r) z - gradient (qStar - r) 0‖ ^ 2 ∂Pr := by
    simp_rw [hnorm_diff]
    rw [integral_const_mul, hint_sq]
    norm_num
  have hcons := consistency_of_con hPr2 hf_diff hr rfl hM hqStar hCON
  exact ⟨hPr2, hf_diff, hr, hM, hqStar, hCON, hcons⟩

/-- Concrete instance in dimension `n = 2` with `m = 2` cosine modes and non-diagonal
positive definite covariance matrix for Theorem 2.3 (`rastrigin_residual_bound`
and `rastrigin_residual_bound_sharp`). -/
theorem thm_resb_witness_fin2 :
    let covMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let s : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let ψ : Fin 2 → ℝ := ![0, Real.pi / 4]
    let r : EuclideanSpace ℝ (Fin 2) → ℝ :=
      quadApprox ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := r + rastriginDisturbance a s ψ
    let σ : ℝ := 1
    let ε := rastriginMinSep (by omega : 2 ≤ 2) covMat s
    covMat.PosDef ∧
      0 < ε ∧
      IsQuadraticFun r ∧
      quadGradResidual (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)) f r ≤
        ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 *
          (1 + ((2 : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2)) ∧
      quadGradResidual (ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)) f r ≤
        2 * ‖a‖ ^ 2 * ‖colsToMatrix s‖ ^ 2 *
          (1 + ((2 : ℝ) - 1) * Real.exp (-σ ^ 2 * ε ^ 2 / 2)) := by
  intro covMat s a ψ r f σ ε
  have hC : covMat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [covMat]
    · have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      have hquad : x ⬝ᵥ (covMat *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, covMat, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      simp only [star_trivial] at hquad ⊢
      rw [hquad]
      rcases hx_ne with hx0 | hx1 <;> positivity
  have hsep : 0 < ε := by
    change 0 < rastriginMinSep (by omega : 2 ≤ 2) covMat s
    rw [lt_rastriginMinSep_iff]
    intro j ℓ hjl
    have hnorm_pos : ∀ v : EuclideanSpace ℝ (Fin 2),
        0 < v.ofLp ⬝ᵥ (covMat *ᵥ v.ofLp) → 0 < sigmaNorm covMat v := by
      intro v hv
      rw [sigmaNorm_def]
      exact Real.sqrt_pos.mpr hv
    fin_cases j <;> fin_cases ℓ
    · exact absurd rfl hjl
    · refine ⟨hnorm_pos _ ?_, hnorm_pos _ ?_⟩
      · simp [s, covMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
      · simp [s, covMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · refine ⟨hnorm_pos _ ?_, hnorm_pos _ ?_⟩
      · simp [s, covMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
      · simp [s, covMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · exact absurd rfl hjl
  have hr : IsQuadraticFun r := quadApprox_isQuadraticFun _ _
  have hsharp := rastrigin_residual_bound_sharp hC.posSemidef (f := f) (a := a) (ψ := ψ)
    (rastriginMinSep_nonneg (by omega : 2 ≤ 2) covMat s)
    (fun _ _ hjl ↦ rastriginMinSep_le (by omega : 2 ≤ 2) covMat s hjl) σ hr rfl
  have hpaper := rastrigin_residual_bound (by omega : 2 ≤ 2) hC (f := f) (a := a) (ψ := ψ)
    σ hr rfl
  exact ⟨hC, hsep, hr, hsharp, hpaper⟩

end NonVacuityWitnesses

/-! ### 3. Counterexamples for Formalization Notes (`arXiv:2308.09556v1`) -/

section ErrataCounterexamples

/-- **Note 1** (Algorithm 1 line 3 at `main.tex:96` vs Theorem 2.1 at `main.tex:132-154`,
`arXiv:2308.09556v1`): Algorithm 1 line 3 evaluates `∇q_{A,b}(z_j)` without the scaling factor
`σₜ`, whereas Theorem 2.1 sets `Z_{·,j} = 2 σₜ z_j` and matches `∇q_{A,b}(σₜ z_j)`. On `(n = 1,
k = 2, σ = 2, x = 0, z = [0, 1], f(t) = t^2)` (where `f` is smooth), the solution `(A, b) =
(1/2, 0)` of `IsNscSystem` fails `IsUnscaledBestQuadApprox`, and conversely the unscaled minimizer
`(1, 0)` fails `IsNscSystem`. -/
theorem erratum_alg_nlqn_unscaled_mismatch :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := quadApprox (Matrix.of ![![(1 / 2 : ℝ)]]) 0
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let σ : ℝ := 2
    let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![(1 : ℝ)]]
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    let A' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let b : EuclideanSpace ℝ (Fin 1) := 0
    (0 : ℕ) < 2 ∧ (0 : ℝ) < σ ∧ ContDiff ℝ 1 f ∧
      IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A b ∧
      IsBestQuadApprox f x σ z A b ∧
      ¬ IsUnscaledBestQuadApprox f x σ z A b ∧
      IsUnscaledBestQuadApprox f x σ z A' b ∧
      ¬ IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A' b := by
  intro f x σ z A A' b
  have hAA : A + Aᵀ = Matrix.of ![![(1 : ℝ)]] := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.add_apply, Matrix.transpose_apply]
    simp only [A, Matrix.of_apply]
    norm_num
  have hAA' : A' + A'ᵀ = Matrix.of ![![(2 : ℝ)]] := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.add_apply, Matrix.transpose_apply]
    simp only [A', Matrix.of_apply]
    norm_num
  have hf_smooth : ContDiff ℝ 1 f := by
    have hf_eq : f = fun u : EuclideanSpace ℝ (Fin 1) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) u) ^ 2 := by
      ext u
      simp only [f, quadApprox_def, Matrix.inner_toEuclideanCLM, inner_zero_left, add_zero]
      simp [dotProduct, Matrix.mulVec]
      ring
    rw [hf_eq]
    fun_prop
  have hgrad_f : ∀ u : EuclideanSpace ℝ (Fin 1),
      gradient f u = (2 * u 0) • WithLp.toLp 2 ![1] := by
    intro u
    change gradient (quadApprox A 0) u = (2 * u 0) • WithLp.toLp 2 ![1]
    rw [gradient_quadApprox, hAA]
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hbest : IsBestQuadApprox f x σ z A b := by
    rw [isBestQuadApprox_iff]
    intro M v
    have hzero : approxLeastSquaresObj f x σ z A b = 0 := by
      rw [approxLeastSquaresObj_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change ‖gradient f (σ • z j) - gradient f (x + σ • z j)‖ ^ 2 = 0
      rw [show x + σ • z j = σ • z j from zero_add _, sub_self, norm_zero, sq, mul_zero]
    rw [hzero, approxLeastSquaresObj_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNsc : IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A b :=
    (isBestQuadApprox_iff_isNscSystem (by omega : 0 < 2) f x σ z A b).mp hbest
  have hunscaled_A : unscaledApproxLeastSquaresObj f x σ z A b = 4 := by
    rw [unscaledApproxLeastSquaresObj_def, Fin.sum_univ_two]
    have h0 : ‖gradient (quadApprox A b) (z 0) - gradient f (x + σ • z 0)‖ ^ 2 = 0 := by
      rw [gradient_quadApprox, hgrad_f]
      simp [z, x, b]
    have h1 : ‖gradient (quadApprox A b) (z 1) - gradient f (x + σ • z 1)‖ ^ 2 = 4 := by
      rw [gradient_quadApprox, hAA, hgrad_f]
      have hvec : (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![(1 : ℝ)]]) (z 1) + b -
          (2 * (x + σ • z 1) 0) • WithLp.toLp 2 ![1] =
          WithLp.toLp 2 ![(-2 : ℝ)] := by
        apply WithLp.ofLp_injective
        ext i
        fin_cases i
        simp [b, x, σ, z]
        norm_num
      rw [hvec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      norm_num
    rw [h0, h1]
    norm_num
  have hzero_unscaled_A' : unscaledApproxLeastSquaresObj f x σ z A' b = 0 := by
    rw [unscaledApproxLeastSquaresObj_def, Fin.sum_univ_two]
    have h0 : ‖gradient (quadApprox A' b) (z 0) - gradient f (x + σ • z 0)‖ ^ 2 = 0 := by
      rw [gradient_quadApprox, hgrad_f]
      simp [z, x, b]
    have h1 : ‖gradient (quadApprox A' b) (z 1) - gradient f (x + σ • z 1)‖ ^ 2 = 0 := by
      rw [gradient_quadApprox, hAA', hgrad_f]
      have hvec : (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![(2 : ℝ)]]) (z 1) + b -
          (2 * (x + σ • z 1) 0) • WithLp.toLp 2 ![1] = 0 := by
        apply WithLp.ofLp_injective
        ext i
        fin_cases i
        simp [b, x, σ, z]
      rw [hvec, norm_zero, sq, mul_zero]
    rw [h0, h1, add_zero]
  have hbest_unscaled : IsUnscaledBestQuadApprox f x σ z A' b := by
    rw [isUnscaledBestQuadApprox_iff]
    intro M v
    rw [hzero_unscaled_A', unscaledApproxLeastSquaresObj_def]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnot_unscaled : ¬ IsUnscaledBestQuadApprox f x σ z A b := by
    intro h
    have hle := h A' b
    linarith
  have hnot_nsc : ¬ IsNscSystem (samplePointMatrix σ z) (sampleGradMatrix f x σ z) A' b := by
    intro h
    have hbest' : IsBestQuadApprox f x σ z A' b :=
      (isBestQuadApprox_iff_isNscSystem (by omega : 0 < 2) f x σ z A' b).mpr h
    have hle := hbest' A b
    have hzero_A : approxLeastSquaresObj f x σ z A b = 0 := by
      rw [approxLeastSquaresObj_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change ‖gradient f (σ • z j) - gradient f (x + σ • z j)‖ ^ 2 = 0
      rw [show x + σ • z j = σ • z j from zero_add _, sub_self, norm_zero, sq, mul_zero]
    have hpos_A' : approxLeastSquaresObj f x σ z A' b = 16 := by
      rw [approxLeastSquaresObj_def, Fin.sum_univ_two]
      have h0 : ‖gradient (quadApprox A' b) (σ • z 0) - gradient f (x + σ • z 0)‖ ^ 2 = 0 := by
        rw [gradient_quadApprox, hgrad_f]
        simp [z, x, b]
      have h1 : ‖gradient (quadApprox A' b) (σ • z 1) - gradient f (x + σ • z 1)‖ ^ 2 = 16 := by
        rw [gradient_quadApprox, hAA', hgrad_f]
        have hvec : (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![(2 : ℝ)]]) (σ • z 1) +
            b - (2 * (x + σ • z 1) 0) • WithLp.toLp 2 ![1] =
            WithLp.toLp 2 ![(4 : ℝ)] := by
          apply WithLp.ofLp_injective
          ext i
          fin_cases i
          simp [b, x, σ, z]
          norm_num
        rw [hvec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        norm_num
      rw [h0, h1, zero_add]
    linarith
  exact ⟨by omega, by norm_num, hf_smooth, hNsc, hbest, hnot_unscaled, hbest_unscaled, hnot_nsc⟩

/-- **Note 2** (Remark (ii) to Theorem 2.2, `main.tex:299`, `arXiv:2308.09556v1`):
Remark (ii) states the first-derivative characterization under `∫ ∇g dPr = 0` rather than
`∫ ∇g dPr_σ = 0`. On `n = 1` with `Pr = (1/2) δ_{-1} + (1/2) δ_1`, `r = 0`,
`g(u) = (2/π) sin(π u / 2)`, `M = 1`, and `σ = 2`, every standing hypothesis of
Theorem 2.2 and `∫ ∇g dPr = 0` holds, yet `qOpt(u) = -u` minimizes the `Pr_σ`-residual
among same-second-derivative quadratics with `∇qOpt(0) ≠ ∇r(0)` while `r` is not optimal. -/
theorem erratum_remark_ii_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let Pr : Measure (EuclideanSpace ℝ (Fin 1)) :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-e₀) +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac e₀
    let r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u ↦ (2 / Real.pi) * Real.sin (Real.pi * u 0 / 2)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := r + g
    let qOpt : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ -u 0
    let σ : ℝ := 2
    let M : ℝ := 1
    IsProbabilityMeasure Pr ∧
      Integrable (fun z ↦ ‖z‖ ^ 2) Pr ∧
      ContDiff ℝ 1 f ∧
      IsQuadraticFun r ∧
      (0 < M ∧ ∀ z, ‖gradient g z‖ ≤ M) ∧
      Integrable (fun z ↦ ‖gradient f z‖ ^ 2) Pr ∧
      (∫ z, gradient g z ∂Pr = 0) ∧
      (0 : ℝ) < σ ∧
      IsQuadraticFun qOpt ∧
      (∀ z, gradient qOpt z - gradient qOpt 0 = gradient r z - gradient r 0) ∧
      qOpt ∈ argminSet (quadGradResidual (scaledMeasure σ Pr) f)
        {q' | IsQuadraticFun q' ∧
          ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0} ∧
      gradient qOpt 0 ≠ gradient r 0 ∧
      r ∉ argminSet (quadGradResidual (scaledMeasure σ Pr) f)
        {q' | IsQuadraticFun q' ∧
          ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0} := by
  intro e₀ Pr r g f qOpt σ M
  have hprob : IsProbabilityMeasure Pr := by
    refine ⟨?_⟩
    simp only [Pr, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hPr2 : Integrable (fun z ↦ ‖z‖ ^ 2) Pr :=
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hf_eq_g : f = g := funext fun u ↦ zero_add (g u)
  have hf_smooth : ContDiff ℝ 1 f := by
    rw [hf_eq_g]
    have hg_eq : g = fun u : EuclideanSpace ℝ (Fin 1) ↦
        (2 / Real.pi) * Real.sin (Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) u / 2) :=
      rfl
    rw [hg_eq]
    fun_prop
  have hr : IsQuadraticFun r := ⟨0, 0, 0, fun _ ↦ by simp [r]⟩
  have hqOpt : IsQuadraticFun qOpt := ⟨0, -e₀, 0, fun u ↦ by
    simp only [qOpt, map_zero, add_zero, inner_neg_left,
      PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    simp [e₀]⟩
  have hg_grad : ∀ u : EuclideanSpace ℝ (Fin 1),
      HasGradientAt g (Real.cos (Real.pi * u 0 / 2) • e₀) u := by
    intro u
    have hproj : ∀ y : EuclideanSpace ℝ (Fin 1), y 0 = ⟪e₀, y⟫_ℝ := fun y ↦ by
      simp [e₀, PiLp.inner_apply]
    have hfun : g = fun y ↦ (2 / Real.pi) * Real.sin (Real.pi * ⟪e₀, y⟫_ℝ / 2) :=
      funext fun y ↦ by simp only [g, hproj y]
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun y ↦ Real.pi * ⟪e₀, y⟫_ℝ / 2)
        ((Real.pi / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) u := by
      have heq : (fun y ↦ Real.pi * ⟪e₀, y⟫_ℝ / 2) =
          ⇑((Real.pi / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀) := by
        ext y
        simp only [FunLike.coe_smul, Pi.smul_apply,
          InnerProductSpace.toDual_apply_apply, smul_eq_mul]
        ring
      rw [heq]
      exact ContinuousLinearMap.hasFDerivAt _
    have hcomp := (Real.hasDerivAt_sin (Real.pi * ⟪e₀, u⟫_ℝ / 2)).comp_hasFDerivAt u hlin
    have hmul := hcomp.const_mul (2 / Real.pi)
    rw [← hproj u] at hmul
    have hdual : (2 / Real.pi) • (Real.cos (Real.pi * u 0 / 2) •
        ((Real.pi / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (Real.cos (Real.pi * u 0 / 2) • e₀) := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rwa [hdual] at hmul
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hM : ∀ z, ‖gradient g z‖ ≤ M := by
    intro z
    rw [(hg_grad z).gradient, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact Real.abs_cos_le_one _
  have hgrad_f_int : Integrable (fun z ↦ ‖gradient f z‖ ^ 2) Pr :=
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hmean : ∫ z, gradient g z ∂Pr = 0 := by
    dsimp only [Pr]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    rw [(hg_grad (-e₀)).gradient, (hg_grad e₀).gradient]
    have hneg : Real.cos (Real.pi * (-e₀) 0 / 2) = 0 := by
      rw [show Real.pi * (-e₀) 0 / 2 = -(Real.pi / 2) by simp [e₀]; ring,
        Real.cos_neg, Real.cos_pi_div_two]
    have hpos : Real.cos (Real.pi * e₀ 0 / 2) = 0 := by
      simp [e₀]
    rw [hneg, hpos]
    simp
  have hr_grad : ∀ u, gradient r u = 0 := fun u ↦
    (hasGradientAt_const u (0 : ℝ)).gradient
  have hqOpt_grad : ∀ u, gradient qOpt u = -e₀ := fun u ↦ by
    have hproj : ∀ y : EuclideanSpace ℝ (Fin 1), -y 0 = ⟪-e₀, y⟫_ℝ := fun y ↦ by
      simp [e₀, PiLp.inner_apply]
    have hfun : qOpt = fun y ↦ ⟪-e₀, y⟫_ℝ := funext hproj
    have hg : HasGradientAt qOpt (-e₀) u := by
      rw [hfun, hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (-e₀)).hasFDerivAt
    exact hg.gradient
  have hsame : ∀ z, gradient qOpt z - gradient qOpt 0 = gradient r z - gradient r 0 := fun z ↦ by
    rw [hqOpt_grad z, hqOpt_grad 0, hr_grad z, hr_grad 0, sub_self, sub_self]
  have hgrad_f_at : ∀ z, z = -e₀ ∨ z = e₀ → gradient f (σ • z) = -e₀ := by
    intro z hz
    rw [hf_eq_g, (hg_grad (σ • z)).gradient]
    rcases hz with rfl | rfl
    · have hcos : Real.cos (Real.pi * (σ • (-e₀)) 0 / 2) = -1 := by
        rw [show Real.pi * (σ • (-e₀)) 0 / 2 = -Real.pi by simp [σ, e₀]; ring,
          Real.cos_neg, Real.cos_pi]
      rw [hcos, neg_one_smul]
    · have hcos : Real.cos (Real.pi * (σ • e₀) 0 / 2) = -1 := by
        simp [σ, e₀, Real.cos_pi]
      rw [hcos, neg_one_smul]
  have hres_qOpt : quadGradResidual (scaledMeasure σ Pr) f qOpt = 0 := by
    rw [quadGradResidual_scaledMeasure]
    dsimp only [Pr]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      hqOpt_grad, hqOpt_grad, hgrad_f_at (-e₀) (Or.inl rfl), hgrad_f_at e₀ (Or.inr rfl)]
    simp
  have hqOpt_min : qOpt ∈ argminSet (quadGradResidual (scaledMeasure σ Pr) f)
      {q' | IsQuadraticFun q' ∧
        ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0} := by
    refine ⟨⟨hqOpt, hsame⟩, fun q' _ ↦ ?_⟩
    change quadGradResidual (scaledMeasure σ Pr) f qOpt ≤
      quadGradResidual (scaledMeasure σ Pr) f q'
    rw [hres_qOpt, quadGradResidual_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hres_r : quadGradResidual (scaledMeasure σ Pr) f r = 1 := by
    rw [quadGradResidual_scaledMeasure]
    dsimp only [Pr]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      hr_grad, hr_grad, hgrad_f_at (-e₀) (Or.inl rfl), hgrad_f_at e₀ (Or.inr rfl)]
    simp [he₀_norm]
    norm_num
  have hgrad_ne : gradient qOpt 0 ≠ gradient r 0 := by
    rw [hqOpt_grad 0, hr_grad 0, neg_ne_zero]
    intro h
    have hnorm : ‖e₀‖ = 0 := by rw [h, norm_zero]
    linarith [he₀_norm]
  have hr_not_min : r ∉ argminSet (quadGradResidual (scaledMeasure σ Pr) f)
      {q' | IsQuadraticFun q' ∧
        ∀ z, gradient q' z - gradient q' 0 = gradient r z - gradient r 0} := by
    intro hr_mem
    have hle : quadGradResidual (scaledMeasure σ Pr) f r ≤
        quadGradResidual (scaledMeasure σ Pr) f qOpt := hr_mem.2 ⟨hqOpt, hsame⟩
    linarith
  exact ⟨hprob, hPr2, hf_smooth, hr, ⟨by norm_num, hM⟩, hgrad_f_int, hmean, by norm_num,
    hqOpt, hsame, hqOpt_min, hgrad_ne, hr_not_min⟩

/-- **Note 3** (intermediate identity in Theorem 2.3 proof at `main.tex:436`,
`arXiv:2308.09556v1`): evaluating the characteristic-function sum at `main.tex:424-432` leaves an
overall factor of `1 / 2` that was dropped at `main.tex:436-441`. On `(n = 1, m = 2, covMat = 1,
σ = 1, a = [1, 0], s = [1, 2], ψ = [π/2, 0], r = 0)` satisfying Theorem 2.3 hypotheses,
the true residual is `(1 / 2) * (1 + exp (-2))` whereas the `main.tex:436` expression equals
`1 + exp (-2)`. -/
theorem erratum_resb_factor_half_discrepancy :
    let covMat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let s : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![(1 : ℝ)], WithLp.toLp 2 ![(2 : ℝ)]]
    let ψ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let σ : ℝ := 1
    let r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := r + rastriginDisturbance a s ψ
    let μ := ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • covMat)
    let paperStep : ℝ :=
      ∑ j : Fin 2, ∑ ℓ : Fin 2, (a j * a ℓ * ⟪s j, s ℓ⟫_ℝ) *
        (Real.cos (ψ j - ψ ℓ) *
            Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ((s j - s ℓ).ofLp ⬝ᵥ (covMat *ᵥ (s j - s ℓ).ofLp))) -
          Real.cos (ψ j + ψ ℓ) *
            Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ((s j + s ℓ).ofLp ⬝ᵥ (covMat *ᵥ (s j + s ℓ).ofLp))))
    covMat.PosDef ∧
      0 < rastriginMinSep (by omega : 2 ≤ 2) covMat s ∧
      ConvexOn ℝ Set.univ r ∧
      IsQuadraticFun r ∧
      (0 : ℝ) < σ ∧
      quadGradResidual μ f r = (1 / 2 : ℝ) * (1 + Real.exp (-2)) ∧
      paperStep = 1 + Real.exp (-2) ∧
      quadGradResidual μ f r ≠ paperStep := by
  intro covMat a s ψ σ r f μ paperStep
  have hC : covMat.PosDef := Matrix.PosDef.one
  have hsep : 0 < rastriginMinSep (by omega : 2 ≤ 2) covMat s := by
    rw [lt_rastriginMinSep_iff]
    intro j ℓ hjl
    have hnorm_pos : ∀ v : EuclideanSpace ℝ (Fin 1),
        0 < v.ofLp ⬝ᵥ (covMat *ᵥ v.ofLp) → 0 < sigmaNorm covMat v := by
      intro v hv
      rw [sigmaNorm_def]
      exact Real.sqrt_pos.mpr hv
    fin_cases j <;> fin_cases ℓ
    · exact absurd rfl hjl
    · refine ⟨hnorm_pos _ ?_, hnorm_pos _ ?_⟩
      · simp [s, covMat, dotProduct, Matrix.mulVec]; norm_num
      · simp [s, covMat, dotProduct, Matrix.mulVec]; norm_num
    · refine ⟨hnorm_pos _ ?_, hnorm_pos _ ?_⟩
      · simp [s, covMat, dotProduct, Matrix.mulVec]; norm_num
      · simp [s, covMat, dotProduct, Matrix.mulVec]
    · exact absurd rfl hjl
  have hconv : ConvexOn ℝ Set.univ r := convexOn_const 0 convex_univ
  have hr : IsQuadraticFun r := ⟨0, 0, 0, fun _ ↦ by simp [r]⟩
  have hs0_norm : ‖s 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [s]
  have hs0 : ⟪s 0, s 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hs0_norm, one_pow]
  have hsub : (s 0 - s 0).ofLp ⬝ᵥ (covMat *ᵥ (s 0 - s 0).ofLp) = 0 := by simp
  have hadd : (s 0 + s 0).ofLp ⬝ᵥ (covMat *ᵥ (s 0 + s 0).ofLp) = 4 := by
    simp [s, covMat, dotProduct, Matrix.mulVec]
    norm_num
  have hcos0 : Real.cos (ψ 0 - ψ 0) = 1 := by simp
  have hcosPi : Real.cos (ψ 0 + ψ 0) = -1 := by
    rw [show ψ 0 + ψ 0 = Real.pi by simp [ψ], Real.cos_pi]
  have hres_eq : quadGradResidual μ f r = (1 / 2 : ℝ) * (1 + Real.exp (-2)) := by
    have hf_eq : f = rastriginDisturbance a s ψ := funext fun u ↦ zero_add _
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖gradient r x - gradient f x‖ ^ 2 =
          Real.sin (⟪s 0, x⟫_ℝ + ψ 0) * Real.sin (⟪s 0, x⟫_ℝ + ψ 0) := by
      intro x
      have hr0 : gradient r x = 0 := (hasGradientAt_const x (0 : ℝ)).gradient
      rw [hr0, zero_sub, norm_neg, hf_eq, gradient_rastriginDisturbance, norm_neg,
        Fin.sum_univ_two]
      have ha0 : a 0 = 1 := rfl
      have ha1 : a 1 = 0 := rfl
      rw [ha0, ha1, one_mul, zero_mul, zero_smul, add_zero, ← real_inner_self_eq_norm_sq,
        real_inner_smul_left, real_inner_smul_right, hs0]
      ring
    rw [quadGradResidual_def]
    simp_rw [hpt]
    have hid := integral_sin_mul_sin_multivariateGaussian hC.posSemidef σ (s 0) (s 0) (ψ 0) (ψ 0)
    change ∫ x, Real.sin (⟪s 0, x⟫_ℝ + ψ 0) * Real.sin (⟪s 0, x⟫_ℝ + ψ 0) ∂μ = _
    rw [hid, hsub, hadd, hcos0, hcosPi]
    norm_num
  have hpaper_eq : paperStep = 1 + Real.exp (-2) := by
    dsimp only [paperStep]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have ha0 : a 0 = 1 := rfl
    have ha1 : a 1 = 0 := rfl
    simp only [ha0, ha1, one_mul, zero_mul, mul_zero]
    rw [hs0, hsub, hadd, hcos0, hcosPi]
    norm_num
  have hne : quadGradResidual μ f r ≠ paperStep := by
    rw [hres_eq, hpaper_eq]
    have hexp : 0 < Real.exp (-2) := Real.exp_pos _
    linarith
  exact ⟨hC, hsep, hconv, hr, by norm_num, hres_eq, hpaper_eq, hne⟩

end ErrataCounterexamples

end Papers.arxiv_2308_09556
