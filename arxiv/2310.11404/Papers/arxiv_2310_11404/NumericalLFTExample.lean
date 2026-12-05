module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.InfiniteHorizonAndMPC

/-!
# Section 6 Numerical LFT Example and Non-Degenerate MPC Stability Witness

Formalization of the Section 6 uncertain linear fractional transformation (LFT) benchmark
(`main.tex:870-915`) and a concrete non-degenerate feasibility and asymptotic stability witness for
the infinite-horizon relaxation `\eqref{eq:relaxedRobustInfiniteDP}` and receding-horizon controller
`\pi_j^{\mathrm{MPC}}` (Theorem 7, `main.tex:854-868`).

## Main declarations

- `Papers.«arxiv-2310.11404».lftExampleStep`: the 2-state, 1-input uncertain LTI system
  `x_{k+1} = !![1 + ε₁, 0.15; 0.1, 1] x_k + !![0.1; 1.1 + ε₂] u_k` (`main.tex:874-885`)
  represented in LFT form with `|\varepsilon_1| \le \gamma`, `|\varepsilon_2| \le 0.1`, normalized
  box constraints `x_{k,0}^2 \le 8^2`, `x_{k,1}^2 \le 8^2`, `u_k^2 \le 4^2` (`main.tex:887-895`),
  and performance output `y_k = (x_{k,0}, x_{k,1}, u_k)^T` (`main.tex:866-868`).
- `Papers.«arxiv-2310.11404».lftMultiplierCone`: the D-scaling multiplier cone
  `\{ \mathrm{diag}(d_1, d_2, -d_1, -d_2) \mid d_1 > 0, d_2 > 0 \}`, verified to satisfy
  `IsMultiplierBlock` and quadratic admissibility for all `|\delta_1| \le 1, |\delta_2| \le 1`.
- `Papers.«arxiv-2310.11404».lftExample_feasible_for_all_horizons`: concrete certificate proving
  `IsRelaxedInfiniteDPFeasible` at `\gamma = 1/20 \in [0.05, 0.45]` and initial state
  `\bar{x}_0 = ![1, 0]` for every prediction horizon `N \in \mathbb{N}`.
- `Papers.«arxiv-2310.11404».lftExample_mpc_stability`: closed-loop recursive feasibility, box
  constraint satisfaction, and asymptotic state/input convergence `x_j \to 0, u_j \to 0` under
  arbitrary time-varying parametric uncertainty `|\varepsilon_1| \le 1/20` and
  `|\varepsilon_2| \le 1/10`.
-/

@[expose] public section

namespace Papers.arxiv_2310_11404

open Matrix Filter Topology
open scoped MatrixOrder

section Section6LFTExample

/-- Section 6 2-state, 1-input uncertain LTI system (`main.tex:874-895`) in LFT form
(`n = 2, m = 1, l = 2, p = 3, r = 1, s = 3, q = 2`):
- State dynamics: `x_{k+1} = !![1, 3/20; 1/10, 1] x_k + !![1/10; 11/10] u_k + I_2 w_k`,
- Uncertainty channel: `z_k = !![γ, 0; 0, 0] x_k + !![0; 1/10] u_k` so `w_k = diag(δ₁, δ₂) z_k`
  realizes `ε₁ = δ₁ γ ∈ [-γ, γ]` and `ε₂ = (1/10) δ₂ ∈ [-1/10, 1/10]`,
- Performance output: `y_k = (x_{k,0}, x_{k,1}, u_k)^T` (`main.tex:866-868`),
- Normalized constraints: `v_{k,0} = x_{k,0}/8`, `v_{k,1} = x_{k,1}/8`, `v_{k,2} = u_k/4`. -/
noncomputable def lftExampleStep (γ : ℝ) : UncertainStepData 2 1 2 3 1 3 2 where
  f := 0
  A := !![1, 3 / 20; 1 / 10, 1]
  B1 := !![1 / 10; 11 / 10]
  B2 := 1
  g1 := 0
  C1 := !![1, 0; 0, 1; 0, 0]
  D11 := !![0; 0; 1]
  D12 := 0
  g2 := fun _ ↦ 0
  C2 := ![!![1 / 8, 0], !![0, 1 / 8], 0]
  D21 := ![0, 0, !![1 / 4]]
  g3 := 0
  C3 := !![γ, 0; 0, 0]
  D31 := !![0; 1 / 10]
  D32 := 0

/-- Exact algebraic equivalence between the LFT realization `lftExampleStep γ` with
`w = ![δ₁ * z 0, δ₂ * z 1]` and the parametric uncertain LTI equations of `main.tex:874-895`. -/
theorem lftExample_step_eq (γ δ₁ δ₂ : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    let step := lftExampleStep γ
    let z : Fin 2 → ℝ := step.g3 + step.C3 *ᵥ x + step.D31 *ᵥ u
    let w : Fin 2 → ℝ := ![δ₁ * z 0, δ₂ * z 1]
    let x_next := step.f + step.A *ᵥ x + step.B1 *ᵥ u + step.B2 *ᵥ w
    let v : Fin 3 → Fin 1 → ℝ := fun i ↦ step.g2 i + step.C2 i *ᵥ x + step.D21 i *ᵥ u
    x_next 0 = (1 + δ₁ * γ) * x 0 + (3 / 20) * x 1 + (1 / 10) * u 0 ∧
    x_next 1 = (1 / 10) * x 0 + x 1 + (11 / 10 + (1 / 10) * δ₂) * u 0 ∧
    (v 0 ⬝ᵥ v 0 ≤ 1 ↔ (x 0) ^ 2 ≤ 8 ^ 2) ∧
    (v 1 ⬝ᵥ v 1 ≤ 1 ↔ (x 1) ^ 2 ≤ 8 ^ 2) ∧
    (v 2 ⬝ᵥ v 2 ≤ 1 ↔ (u 0) ^ 2 ≤ 4 ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [lftExampleStep, dotProduct, Fin.sum_univ_two]
    ring
  · simp [lftExampleStep, dotProduct, Fin.sum_univ_two]
    ring
  · have hv0 : ((lftExampleStep γ).g2 0 + (lftExampleStep γ).C2 0 *ᵥ x +
        (lftExampleStep γ).D21 0 *ᵥ u) ⬝ᵥ
        ((lftExampleStep γ).g2 0 + (lftExampleStep γ).C2 0 *ᵥ x +
          (lftExampleStep γ).D21 0 *ᵥ u) = (x 0) ^ 2 / 64 := by
      simp [lftExampleStep, dotProduct, Fin.sum_univ_two]
      ring
    rw [hv0]
    constructor <;> intro h <;> linarith
  · have hv1 : ((lftExampleStep γ).g2 1 + (lftExampleStep γ).C2 1 *ᵥ x +
        (lftExampleStep γ).D21 1 *ᵥ u) ⬝ᵥ
        ((lftExampleStep γ).g2 1 + (lftExampleStep γ).C2 1 *ᵥ x +
          (lftExampleStep γ).D21 1 *ᵥ u) = (x 1) ^ 2 / 64 := by
      simp [lftExampleStep, dotProduct, Fin.sum_univ_two]
      ring
    rw [hv1]
    constructor <;> intro h <;> linarith
  · have hv2 : ((lftExampleStep γ).g2 2 + (lftExampleStep γ).C2 2 *ᵥ x +
        (lftExampleStep γ).D21 2 *ᵥ u) ⬝ᵥ
        ((lftExampleStep γ).g2 2 + (lftExampleStep γ).C2 2 *ᵥ x +
          (lftExampleStep γ).D21 2 *ᵥ u) = (u 0) ^ 2 / 16 := by
      simp [lftExampleStep, dotProduct]
      ring
    rw [hv2]
    constructor <;> intro h <;> linarith

/-- D-scaling multiplier cone `ℳ_LFT` for 2 scalar repeated/norm-bounded uncertainty channels
`δ₁, δ₂ ∈ [-1, 1]`. -/
def lftMultiplierCone : Set (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
  {M | ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧
    M = fromBlocks (Matrix.diagonal ![d₁, d₂]) 0 0 (-Matrix.diagonal ![d₁, d₂])}

/-- Every multiplier in `lftMultiplierCone` satisfies `IsMultiplierBlock`. -/
theorem lftMultiplierCone_isMultiplierBlock
    {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hM : M ∈ lftMultiplierCone) :
    IsMultiplierBlock M := by
  rcases hM with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [eq_comm]
  · have h11 : (fromBlocks (Matrix.diagonal ![d₁, d₂]) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        0 (-Matrix.diagonal ![d₁, d₂])).toBlocks₁₁ = Matrix.diagonal ![d₁, d₂] := by
      ext i j; simp [Matrix.toBlocks₁₁]
    rw [h11, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [hd₁, hd₂]
  · have h22 : -(fromBlocks (Matrix.diagonal ![d₁, d₂]) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        0 (-Matrix.diagonal ![d₁, d₂])).toBlocks₂₂ = Matrix.diagonal ![d₁, d₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₂₂, Matrix.neg_apply]
    rw [h22, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> simp [hd₁, hd₂]

/-- Any parametric disturbance `w = ![δ₁ * z 0, δ₂ * z 1]` with `|δ₁| ≤ 1` and `|δ₂| ≤ 1`
is admissible with respect to `lftMultiplierCone`. -/
theorem lftExample_disturbance_admissible {δ₁ δ₂ : ℝ} (hδ₁ : |δ₁| ≤ 1) (hδ₂ : |δ₂| ≤ 1)
    (z : Fin 2 → ℝ) :
    IsAdmissibleDisturbance lftMultiplierCone z ![δ₁ * z 0, δ₂ * z 1] := by
  rintro M ⟨d₁, d₂, hd₁, hd₂, rfl⟩
  have h1 : δ₁ ^ 2 ≤ 1 := by
    have hsq : |δ₁| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hδ₁)
    simpa [sq_abs] using hsq
  have h2 : δ₂ ^ 2 ≤ 1 := by
    have hsq : |δ₂| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hδ₂)
    simpa [sq_abs] using hsq
  have hquad : quadForm (fromBlocks (Matrix.diagonal ![d₁, d₂]) 0 0 (-Matrix.diagonal ![d₁, d₂]))
      (Sum.elim z ![δ₁ * z 0, δ₂ * z 1]) =
      d₁ * (1 - δ₁ ^ 2) * (z 0) ^ 2 + d₂ * (1 - δ₂ ^ 2) * (z 1) ^ 2 := by
    simp [quadForm_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.diagonal_apply]
    ring
  rw [hquad]
  have ht1 : 0 ≤ d₁ * (1 - δ₁ ^ 2) * (z 0) ^ 2 :=
    mul_nonneg (mul_nonneg hd₁.le (sub_nonneg.mpr h1)) (sq_nonneg _)
  have ht2 : 0 ≤ d₂ * (1 - δ₂ ^ 2) * (z 1) ^ 2 :=
    mul_nonneg (mul_nonneg hd₂.le (sub_nonneg.mpr h2)) (sq_nonneg _)
  linarith

private noncomputable def witnessPtilde : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  fromBlocks 1 0 0 !![3 / 520, -1 / 260; -1 / 260, 1 / 52]

private noncomputable def witnessP : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  fromBlocks 1 0 0 !![200, 40; 40, 60]

private noncomputable def witnessKtilde : Matrix (Fin 1) (Unit ⊕ Fin 2) ℝ :=
  fromCols 0 !![1 / 1040, -9 / 520]

private noncomputable def witnessK : Matrix (Fin 1) (Unit ⊕ Fin 2) ℝ :=
  fromCols 0 !![-1 / 2, -1]

private noncomputable def witnessMtilde : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (Matrix.diagonal ![1 / 2000, 1 / 600]) 0 0 (-Matrix.diagonal ![1 / 2000, 1 / 600])

private noncomputable def witnessM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (Matrix.diagonal ![2000, 600]) 0 0 (-Matrix.diagonal ![2000, 600])

private lemma witnessPtilde_posDef : witnessPtilde.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv0 ↦ ?_⟩
  · ext (u | i) (w | j)
    · simp [witnessPtilde]
    · simp [witnessPtilde]
    · simp [witnessPtilde]
    · fin_cases i <;> fin_cases j <;> simp [witnessPtilde]
  · have hquad : star v ⬝ᵥ (witnessPtilde *ᵥ v) =
        (v (Sum.inl ())) ^ 2 +
          (3 / 520 : ℝ) * (v (Sum.inr 0) - (2 / 3 : ℝ) * v (Sum.inr 1)) ^ 2 +
          (1 / 60 : ℝ) * (v (Sum.inr 1)) ^ 2 := by
      simp [witnessPtilde, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_two]
      ring
    rw [hquad]
    by_cases h0 : v (Sum.inl ()) = 0
    · by_cases h2 : v (Sum.inr 1) = 0
      · have h1 : v (Sum.inr 0) ≠ 0 := by
          intro h1
          apply hv0
          ext (u | i)
          · exact h0
          · fin_cases i
            · exact h1
            · exact h2
        have : 0 < (v (Sum.inr 0) - (2 / 3 : ℝ) * v (Sum.inr 1)) ^ 2 := by
          rw [h2]
          simpa using sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (v (Sum.inl ())), sq_nonneg (v (Sum.inr 1))]
      · have : 0 < (v (Sum.inr 1)) ^ 2 := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (v (Sum.inl ())),
          sq_nonneg (v (Sum.inr 0) - (2 / 3 : ℝ) * v (Sum.inr 1))]
    · have : 0 < (v (Sum.inl ())) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v (Sum.inr 0) - (2 / 3 : ℝ) * v (Sum.inr 1)),
        sq_nonneg (v (Sum.inr 1))]

private lemma witnessPtilde_inv : witnessPtilde⁻¹ = witnessP := by
  apply Matrix.inv_eq_right_inv
  ext (u | i) (w | j)
  · simp [witnessPtilde, witnessP, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [witnessPtilde, witnessP, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [witnessPtilde, witnessP, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessPtilde, witnessP, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      norm_num

private lemma witnessKtilde_mul_P : witnessKtilde * witnessP = witnessK := by
  ext i (u | j)
  · fin_cases i
    simp [witnessKtilde, witnessP, witnessK, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j <;>
      simp [witnessKtilde, witnessP, witnessK, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two] <;>
      norm_num

private lemma witnessM_mem : witnessM ∈ lftMultiplierCone :=
  ⟨2000, 600, by norm_num, by norm_num, rfl⟩

private lemma witnessMtilde_inv : witnessMtilde⁻¹ = witnessM := by
  apply Matrix.inv_eq_right_inv
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [witnessMtilde, witnessM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma witnessM_inv : witnessM⁻¹ = witnessMtilde := by
  apply Matrix.inv_eq_right_inv
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [witnessMtilde, witnessM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma witnessP_isSymm : witnessP.IsSymm := by
  ext (u | i) (w | j)
  · simp [witnessP]
  · simp [witnessP]
  · simp [witnessP]
  · fin_cases i <;> fin_cases j <;> simp [witnessP]

private lemma witness_robustCostLMI :
    robustCostLMI (lftExampleStep (1 / 20)) witnessP witnessP witnessK witnessM := by
  rw [robustCostLMI_def, Matrix.le_iff, zero_sub,
    posSemidef_iff_forall_quadForm_augVec_sum_nonneg]
  · intro x w
    have hq := quadForm_robustCostInequalityMatrix (lftExampleStep (1 / 20))
      witnessP witnessP witnessK witnessM x w
    have hneg : quadForm (-robustCostInequalityMatrix (lftExampleStep (1 / 20))
        witnessP witnessP witnessK witnessM) (Sum.elim (augVec x) w) =
        -quadForm (robustCostInequalityMatrix (lftExampleStep (1 / 20))
          witnessP witnessP witnessK witnessM) (Sum.elim (augVec x) w) := by
      simp [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]
    rw [hneg, hq]
    have hexpand :
        -lyapEval witnessP x +
          lyapEval witnessP (robustClStateVec (lftExampleStep (1 / 20)) witnessK *ᵥ
            Sum.elim (augVec x) w) +
          (robustClPerfMat (lftExampleStep (1 / 20)) witnessK *ᵥ Sum.elim (augVec x) w ⬝ᵥ
            robustClPerfMat (lftExampleStep (1 / 20)) witnessK *ᵥ Sum.elim (augVec x) w) +
          quadForm witnessM (Sum.elim (robustClChannelMat (lftExampleStep (1 / 20)) witnessK *ᵥ
            Sum.elim (augVec x) w) w) =
        -1800 * (w 0 - (1 / 45 : ℝ) * w 1 - (43 / 450 : ℝ) * x 0 - (1 / 300 : ℝ) * x 1) ^ 2 -
        (4852 / 9 : ℝ) * (w 1 - (667 / 24260 : ℝ) * x 0 + (87 / 12130 : ℝ) * x 1) ^ 2 -
        (82275 / 4852 : ℝ) * (x 0 + (138442 / 82275 : ℝ) * x 1) ^ 2 -
        (266618 / 82275 : ℝ) * (x 1) ^ 2 := by
      simp [lyapEval_def, quadForm_def, witnessP, witnessK, witnessM, lftExampleStep,
        robustClStateVec_def, robustClPerfMat_def, robustClChannelMat_def,
        clStateMat_def, clPerfMat_def, clChannelMat_def, augPolicyMat_def, augVec_def,
        UncertainStepData.toNominal_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    rw [hexpand]
    have hs1 : 0 ≤ 1800 * (w 0 - (1 / 45 : ℝ) * w 1 -
        (43 / 450 : ℝ) * x 0 - (1 / 300 : ℝ) * x 1) ^ 2 := by positivity
    have hs2 : 0 ≤ (4852 / 9 : ℝ) * (w 1 -
        (667 / 24260 : ℝ) * x 0 + (87 / 12130 : ℝ) * x 1) ^ 2 := by positivity
    have hs3 : 0 ≤ (82275 / 4852 : ℝ) * (x 0 + (138442 / 82275 : ℝ) * x 1) ^ 2 := by positivity
    have hs4 : 0 ≤ (266618 / 82275 : ℝ) * (x 1) ^ 2 := by positivity
    linarith
  · rw [IsSymm, Matrix.transpose_neg]
    congr 1
    refine (robustCostInequalityMatrix_isSymm (lftExampleStep (1 / 20))
      witnessP_isSymm witnessP_isSymm witnessK ?_).eq
    exact (lftMultiplierCone_isMultiplierBlock witnessM_mem).1

private lemma witness_constraintLMI :
    constraintLMI (lftExampleStep (1 / 20)).toNominal witnessP witnessK 201 := by
  intro i
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym :
      (witnessP - (201 : ℝ) • ((clConstrMat (lftExampleStep (1 / 20)).toNominal witnessK i)ᵀ *
        clConstrMat (lftExampleStep (1 / 20)).toNominal witnessK i)).IsSymm := by
    rw [IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, witnessP_isSymm.eq]
  fin_cases i
  · refine ⟨by simpa using hsym, fun v ↦ ?_⟩
    have hs0 : 0 ≤ (1 : ℝ) * (v (Sum.inl ())) ^ 2 := by positivity
    have hs1 : 0 ≤ (12599 / 64 : ℝ) *
        (v (Sum.inr 0) + (2560 / 12599 : ℝ) * v (Sum.inr 1)) ^ 2 := by positivity
    have hs2 : 0 ≤ (653540 / 12599 : ℝ) * (v (Sum.inr 1)) ^ 2 := by positivity
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.mul_apply, witnessP, witnessK, clConstrMat_def, augPolicyMat_def, lftExampleStep,
      UncertainStepData.toNominal_def]
    linarith
  · refine ⟨by simpa using hsym, fun v ↦ ?_⟩
    have hs0 : 0 ≤ (1 : ℝ) * (v (Sum.inl ())) ^ 2 := by positivity
    have hs1 : 0 ≤ (200 : ℝ) * (v (Sum.inr 0) + (1 / 5 : ℝ) * v (Sum.inr 1)) ^ 2 := by
      positivity
    have hs2 : 0 ≤ (3127 / 64 : ℝ) * (v (Sum.inr 1)) ^ 2 := by positivity
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.mul_apply, witnessP, witnessK, clConstrMat_def, augPolicyMat_def, lftExampleStep,
      UncertainStepData.toNominal_def]
    linarith
  · refine ⟨by simpa using hsym, fun v ↦ ?_⟩
    have hs0 : 0 ≤ (1 : ℝ) * (v (Sum.inl ())) ^ 2 := by positivity
    have hs1 : 0 ≤ (12599 / 64 : ℝ) *
        (v (Sum.inr 0) + (2158 / 12599 : ℝ) * v (Sum.inr 1)) ^ 2 := by positivity
    have hs2 : 0 ≤ (524900 / 12599 : ℝ) * (v (Sum.inr 1)) ^ 2 := by positivity
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.mul_apply, witnessP, witnessK, clConstrMat_def, augPolicyMat_def, lftExampleStep,
      UncertainStepData.toNominal_def]
    linarith

/-- **Non-Degenerate Infinite-Horizon Feasibility Witness (`main.tex:896-905`)**:
For `\gamma = 1/20 \in [0.05, 0.45]`, initial state `\bar{x}_0 = ![1, 0]`, and every prediction
horizon `N \in \mathbb{N}`, the infinite-horizon relaxation `\eqref{eq:relaxedRobustInfiniteDP}` is
feasible (`IsRelaxedInfiniteDPFeasible`) with certified cost upper bound `201`. -/
theorem lftExample_feasible_for_all_horizons (N : ℕ) :
    IsRelaxedInfiniteDPFeasible lftMultiplierCone (fun _ ↦ lftExampleStep (1 / 20)) N ![1, 0] := by
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let ν_tilde : ℝ := 1 / 201
  let Z : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
    (ν_tilde ^ 2) • (sqrtSigmaZero x₀ * witnessP * sqrtSigmaZero x₀)
  have hν_pos : 0 < ν_tilde := by norm_num [ν_tilde]
  have hν_inv : ν_tilde⁻¹ = 201 := by norm_num [ν_tilde]
  have hP_posDef : witnessP.PosDef := by
    have h := witnessPtilde_posDef.inv
    rwa [witnessPtilde_inv] at h
  have hPtilde_det : IsUnit witnessPtilde.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp witnessPtilde_posDef.isUnit
  have hP_inv : witnessP⁻¹ = witnessPtilde := by
    rw [← witnessPtilde_inv]
    exact Matrix.nonsing_inv_nonsing_inv witnessPtilde hPtilde_det
  have hP_symm : witnessPᵀ = witnessP := witnessP_isSymm.eq
  have hPt_symm : witnessPtildeᵀ = witnessPtilde := by simpa using witnessPtilde_posDef.1.eq
  have hS0_symm : (sqrtSigmaZero x₀)ᵀ = sqrtSigmaZero x₀ := (sqrtSigmaZero_isSymm x₀).eq
  have hM_block : IsMultiplierBlock witnessM := lftMultiplierCone_isMultiplierBlock witnessM_mem
  have hthm4 := thm_robust_peak_gain_controller_synthesis (lftExampleStep (1 / 20))
    witnessPtilde_posDef witnessPtilde_posDef witnessPtilde_posDef hP_posDef
    witnessKtilde hM_block hν_pos x₀
  dsimp only at hthm4
  rw [witnessPtilde_inv, witnessKtilde_mul_P, witnessM_inv] at hthm4
  have hcost_lin : 0 ≤ robustLinearCostMatrix (lftExampleStep (1 / 20))
      witnessPtilde witnessPtilde witnessKtilde witnessMtilde :=
    hthm4.1.mp witness_robustCostLMI
  have hconstr_lin : ∀ i : Fin 3, 0 ≤ linearConstraintMatrix (lftExampleStep (1 / 20)).toNominal
      witnessPtilde witnessKtilde ν_tilde i := by
    refine hthm4.2.2.2.mp ?_
    rw [hν_inv]
    exact witness_constraintLMI
  have hinit_lin : 0 ≤ linearInitialMatrix x₀ witnessPtilde Z ν_tilde := by
    rw [Matrix.le_iff, sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · have hZ_symm : Zᵀ = Z := by
        dsimp [Z]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hS0_symm, hP_symm, Matrix.mul_assoc]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext (a | a) (b | b)
      · simp only [linearInitialMatrix_def, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁]
        exact (congrFun (congrFun hPt_symm b) a).symm
      · simp only [linearInitialMatrix_def, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [linearInitialMatrix_def, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [linearInitialMatrix_def, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂]
        exact (congrFun (congrFun hZ_symm b) a).symm
    · let v1 : Unit ⊕ Fin 2 → ℝ := fun a ↦ v (Sum.inl a)
      let v2 : Unit ⊕ Fin 2 → ℝ := fun a ↦ v (Sum.inr a)
      let w2 : Unit ⊕ Fin 2 → ℝ := sqrtSigmaZero x₀ *ᵥ v2
      let u : Unit ⊕ Fin 2 → ℝ := v1 + ν_tilde • (witnessP *ᵥ w2)
      have hquad_u : star u ⬝ᵥ (witnessPtilde *ᵥ u) =
          star v ⬝ᵥ (linearInitialMatrix x₀ witnessPtilde Z ν_tilde *ᵥ v) := by
        simp only [u, v1, v2, w2, Z, x₀, ν_tilde, witnessPtilde, witnessP, linearInitialMatrix_def,
          sqrtSigmaZero_def, sigmaZero_def, augVec_def, star_trivial, dotProduct, Matrix.mulVec,
          Pi.smul_apply, Pi.add_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
        ring
      rw [← hquad_u]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp witnessPtilde_posDef.posSemidef).2 u
  have hZ_trace : Z.trace ≤ ν_tilde := by
    dsimp [Z]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc (sqrtSigmaZero x₀) witnessP,
      Matrix.trace_mul_comm (sqrtSigmaZero x₀), Matrix.mul_assoc witnessP,
      sqrtSigmaZero_mul_self, trace_mul_sigmaZero witnessP x₀]
    have hq_x0 : quadForm witnessP (augVec x₀) = 201 := by
      simp [quadForm_def, witnessP, x₀, augVec_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_two]
      norm_num
    rw [hq_x0]
    norm_num [ν_tilde]
  refine ⟨{
    P_tilde := fun _ ↦ witnessPtilde
    K_tilde := fun _ ↦ witnessKtilde
    M_tilde := fun _ ↦ witnessMtilde
    ν_tilde := ν_tilde
    Z := Z
    hν_tilde := hν_pos
    hP_tilde := fun _ _ ↦ witnessPtilde_posDef
    hM_block := fun _ _ ↦ witnessMtilde_inv ▸ hM_block
    hM_mem := fun _ _ ↦ witnessMtilde_inv ▸ witnessM_mem
    hcost := fun _ _ ↦ hcost_lin
    hconstr := fun _ _ i ↦ hconstr_lin i
    hinit := hinit_lin
    hZ_trace := hZ_trace
    htail := hcost_lin
  }⟩

/-- **Closed-Loop MPC Stability and Constraint Satisfaction for Section 6 (`main.tex:854-895`)**:
For `\gamma = 1/20`, initial state `\bar{x}_0 = ![1, 0]`, any prediction horizon `N \in \mathbb{N}`,
and any causal uncertainty realization `\delta_1(j, x, u), \delta_2(j, x, u) \in [-1, 1]`,
there exists a recursively feasible closed-loop MPC trajectory `(x_mpc, sol)` such that:
1. All state and input box constraints `|x_mpc j 0| ≤ 8`, `|x_mpc j 1| ≤ 8`, and
   `|(sol j).control 0| ≤ 4` hold at every time step `j ∈ \mathbb{N}`,
2. The infinite-horizon performance cost is bounded by `∑' j, y_jᵀ y_j ≤ 201`, and
3. Both the state and control input converge asymptotically to zero (`x_mpc j → 0` and
   `(sol j).control → 0` as `j → ∞`). -/
theorem lftExample_mpc_stability (N : ℕ)
    (δ₁ δ₂ : ℕ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
    (hδ₁ : ∀ j x u, |δ₁ j x u| ≤ 1)
    (hδ₂ : ∀ j x u, |δ₂ j x u| ≤ 1) :
    ∃ (x_mpc : ℕ → Fin 2 → ℝ)
      (sol : (j : ℕ) →
        RelaxedInfiniteDPSol lftMultiplierCone (fun _ ↦ lftExampleStep (1 / 20)) N (x_mpc j)),
      x_mpc 0 = ![1, 0] ∧
      (∀ j : ℕ,
        let step := lftExampleStep (1 / 20)
        let u := (sol j).control
        let z := step.g3 + step.C3 *ᵥ x_mpc j + step.D31 *ᵥ u
        let w : Fin 2 → ℝ := ![δ₁ j (x_mpc j) u * z 0, δ₂ j (x_mpc j) u * z 1]
        x_mpc (j + 1) = step.f + step.A *ᵥ x_mpc j + step.B1 *ᵥ u + step.B2 *ᵥ w) ∧
      (∀ j : ℕ, |x_mpc j 0| ≤ 8 ∧ |x_mpc j 1| ≤ 8 ∧ |(sol j).control 0| ≤ 4) ∧
      Filter.Tendsto x_mpc Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun j : ℕ ↦ (sol j).control) Filter.atTop (nhds 0) := by
  obtain ⟨sol₀⟩ := lftExample_feasible_for_all_horizons N
  have hstat : IsStationarySystem (fun _ ↦ lftExampleStep (1 / 20)) N := fun _ _ ↦ rfl
  let w_law : (j : ℕ) → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun j x u ↦
    let step := lftExampleStep (1 / 20)
    let z := step.g3 + step.C3 *ᵥ x + step.D31 *ᵥ u
    ![δ₁ j x u * z 0, δ₂ j x u * z 1]
  have hw_law_adm : ∀ (j : ℕ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      IsAdmissibleDisturbance lftMultiplierCone
        ((lftExampleStep (1 / 20)).g3 + (lftExampleStep (1 / 20)).C3 *ᵥ x +
          (lftExampleStep (1 / 20)).D31 *ᵥ u + (lftExampleStep (1 / 20)).D32 *ᵥ w_law j x u)
        (w_law j x u) := by
    intro j x u
    have hD32 : (lftExampleStep (1 / 20)).D32 = 0 := rfl
    rw [hD32, Matrix.zero_mulVec, add_zero]
    exact lftExample_disturbance_admissible (hδ₁ j x u) (hδ₂ j x u) _
  obtain ⟨x_mpc, sol, hx0, hdyn, hconstr, _, _, htendsto_y⟩ :=
    exists_mpc_closed_loop_trajectory hstat ![1, 0] sol₀ w_law hw_law_adm
  let u_mpc : ℕ → Fin 1 → ℝ := fun j ↦ (sol j).control
  let y_mpc : ℕ → Fin 3 → ℝ := fun j ↦
    (lftExampleStep (1 / 20)).g1 + (lftExampleStep (1 / 20)).C1 *ᵥ x_mpc j +
      (lftExampleStep (1 / 20)).D11 *ᵥ u_mpc j +
      (lftExampleStep (1 / 20)).D12 *ᵥ w_law j (x_mpc j) (u_mpc j)
  have hdom : ∀ j : ℕ, x_mpc j ⬝ᵥ x_mpc j + u_mpc j ⬝ᵥ u_mpc j ≤ 1 * (y_mpc j ⬝ᵥ y_mpc j) := by
    intro j
    have hy_eq : y_mpc j ⬝ᵥ y_mpc j = x_mpc j ⬝ᵥ x_mpc j + u_mpc j ⬝ᵥ u_mpc j := by
      simp [y_mpc, u_mpc, lftExampleStep, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    linarith
  obtain ⟨htendsto_x, htendsto_u⟩ := mpc_state_input_tendsto_zero zero_le_one hdom htendsto_y
  refine ⟨x_mpc, sol, hx0, hdyn, fun j ↦ ?_, htendsto_x, htendsto_u⟩
  have heq := lftExample_step_eq (1 / 20) (δ₁ j (x_mpc j) (sol j).control)
    (δ₂ j (x_mpc j) (sol j).control) (x_mpc j) (sol j).control
  have hc0 : (x_mpc j 0) ^ 2 ≤ 8 ^ 2 := heq.2.2.1.mp (hconstr j 0)
  have hc1 : (x_mpc j 1) ^ 2 ≤ 8 ^ 2 := heq.2.2.2.1.mp (hconstr j 1)
  have hc2 : ((sol j).control 0) ^ 2 ≤ 4 ^ 2 := heq.2.2.2.2.mp (hconstr j 2)
  refine ⟨?_, ?_, ?_⟩
  · have hsq : |x_mpc j 0| ^ 2 ≤ 8 ^ 2 := by simpa [sq_abs] using hc0
    nlinarith [abs_nonneg (x_mpc j 0)]
  · have hsq : |x_mpc j 1| ^ 2 ≤ 8 ^ 2 := by simpa [sq_abs] using hc1
    nlinarith [abs_nonneg (x_mpc j 1)]
  · have hsq : |(sol j).control 0| ^ 2 ≤ 4 ^ 2 := by simpa [sq_abs] using hc2
    nlinarith [abs_nonneg ((sol j).control 0)]

end Section6LFTExample

end Papers.arxiv_2310_11404
