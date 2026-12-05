module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.FeasibleIR

/-!
# Shifted Standard Form `(\hat{P})`–`(\hat{D})`, Initial Choices, and Witnesses

Formalizes Section 4 (`\label{sec: convergence}`,
lines 694–745) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`),
*Quantum Computing Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean
axioms.

## Main declarations

- **Shifted standard-form reformulation**: `shiftedRefining_primalObj_eq`,
  `shiftedRefining_dualObj_eq`, `shiftedRefining_isSdpPrimalFeasible_iff`,
  `shiftedRefining_isSdoPrimalInterior_iff`, `shiftedRefining_isSdoDualFeasible_iff`,
  `shiftedRefining_isSdoDualInterior_iff`, `shiftedRefining_duality_gap_eq`.
- **Initial interior starting points**: `shiftedRefining_choice1_interior`,
  `exists_literal_choice1_not_dualFeasible_fin_two`, `shiftedRefining_choice2_interior`,
  `shiftedRefining_choice2_gap_lt`.
- **Concrete `Fin 2` active trajectory and separation witnesses**:
  `exists_feasibleIrRun_pos_neg_fin_two`.

## Source correspondence

`sn-article.tex`, Section 4:
- Lines 694–707: `shiftedRefining_primalObj_eq`,
  `shiftedRefining_dualObj_eq`, `shiftedRefining_isSdpPrimalFeasible_iff`,
  `shiftedRefining_isSdoPrimalInterior_iff`, `shiftedRefining_isSdoDualFeasible_iff`,
  `shiftedRefining_isSdoDualInterior_iff`, `shiftedRefining_duality_gap_eq`.
- Lines 708–723 (initial interior Choices 1 and 2, growth of $\mathring{\mu}^{(k)}$):
  `shiftedRefining_choice1_interior`, `exists_literal_choice1_not_dualFeasible_fin_two`,
  `shiftedRefining_choice2_interior`, `shiftedRefining_choice2_gap_lt`, and
  `exists_feasibleIrRun_pos_neg_fin_two`.

## Formalization Notes

1. **Section 4 initial interior Choice 1 (`sn-article.tex`, line 712)**: writes the dual multiplier
   of the first initial interior point for `(\hat{P})`–`(\hat{D})` as
   $\eta^{(k)}(y^{(k)} - \mathring{y})$. Because $S^{(k)} = C - \sum_i y_i^{(k)} A_i$ and
   $\mathring{S} = C - \sum_i \mathring{y}_i A_i$, the dual constraint
   $\sum_i \hat{y}_i A_i + \eta^{(k)} \mathring{S} = \eta^{(k)} S^{(k)}$ requires the opposite
   sign $\hat{y} = \eta^{(k)}(\mathring{y} - y^{(k)})$ (`shiftedRefining_choice1_interior`); the
   literal sign violates dual feasibility (`exists_literal_choice1_not_dualFeasible_fin_two`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 4. Shifted Standard Form `(\hat{P})`–`(\hat{D})`, Initial Choices, and Witnesses -/

section ShiftedStandardForm

section ReformulationAndChoices
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Primal objective shift identity** between the shifted standard-form problem `(\hat{P})` and
the feasible refining problem `(\bar{P})` under $\hat{X} = \bar{X} + \eta X$:
$\mathrm{tr}((\eta S) \hat{X}) - \eta^2 \mathrm{tr}(S X) = \eta \mathrm{tr}(S \bar{X})$. -/
theorem shiftedRefining_primalObj_eq (S X XBar : Matrix n n ℝ) (η : ℝ) :
    sdpPrimalObj (η • S) (XBar + η • X) - η ^ 2 * (S * X).trace =
      feasibleRefiningPrimalObj S η XBar := by
  rw [sdpPrimalObj_def, feasibleRefiningPrimalObj_def, Matrix.mul_add, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_add, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Dual objective shift identity** between the shifted standard-form dual `(\hat{D})` and the
feasible refining dual `(\bar{D})` when $X$ is primal feasible for `(A, b)` and
$\bar{S} = \eta S - \sum_{i \in m} \bar{y}_i A_i$:
$(\eta b)^\top \bar{y} - \eta^2 \mathrm{tr}(S X) = -\eta \mathrm{tr}(X \bar{S})$. -/
theorem shiftedRefining_dualObj_eq {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X S SBar : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hSBar : SBar = sdoDualSlack A (η • S) yBar) :
    sdpDualObj (η • b) yBar - η ^ 2 * (S * X).trace = feasibleRefiningDualObj X η SBar := by
  have hAX := (isSdpPrimalFeasible_iff.mp hX).2
  have htr_sum : ((∑ i : m, yBar i • A i) * X).trace = ∑ i : m, b i * yBar i := by
    rw [Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, hAX i, smul_eq_mul, mul_comm]
  rw [sdpDualObj_def, feasibleRefiningDualObj_def, trace_mul_comm X SBar, hSBar,
    sdoDualSlack_def, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, htr_sum,
    smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

omit [Fintype m] in
/-- **Primal feasibility equivalence** for $\hat{X} = \bar{X} + \eta X$ when $X$ is primal
feasible for `(A, b)`: $\hat{X}$ is standard-form primal feasible for `(A, η • b)` if and only if
$\bar{X}$ is refining primal feasible. -/
theorem shiftedRefining_isSdpPrimalFeasible_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X XBar : Matrix n n ℝ} {η : ℝ} (hX : IsSdpPrimalFeasible A b X) :
    IsSdpPrimalFeasible A (η • b) (XBar + η • X) ↔
      IsFeasibleRefiningPrimalFeasible A X η XBar := by
  have hAX := (isSdpPrimalFeasible_iff.mp hX).2
  rw [isSdpPrimalFeasible_iff, isFeasibleRefiningPrimalFeasible_iff, and_comm]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, hAX i, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

omit [Fintype m] in
/-- **Strict primal interior equivalence** for $\hat{X} = \bar{X} + \eta X$ when $X$ is primal
feasible for `(A, b)`. -/
theorem shiftedRefining_isSdoPrimalInterior_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X XBar : Matrix n n ℝ} {η : ℝ} (hX : IsSdpPrimalFeasible A b X) :
    IsSdoPrimalInterior A (η • b) (XBar + η • X) ↔
      IsFeasibleRefiningPrimalInterior A X η XBar := by
  have hAX := (isSdpPrimalFeasible_iff.mp hX).2
  rw [isSdoPrimalInterior_iff, isFeasibleRefiningPrimalInterior_iff, and_comm]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, hAX i, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

omit [Fintype n] in
/-- **Dual feasibility equivalence** between the shifted standard-form dual `(A, η • S)` and
`IsFeasibleRefiningDualFeasible`. -/
theorem shiftedRefining_isSdoDualFeasible_iff {A : m → Matrix n n ℝ} {S SBar : Matrix n n ℝ}
    {η : ℝ} {yBar : m → ℝ} :
    IsSdoDualFeasible A (η • S) yBar SBar ↔ IsFeasibleRefiningDualFeasible A S η yBar SBar := by
  rw [isSdoDualFeasible_iff, isFeasibleRefiningDualFeasible_iff]

omit [Fintype n] in
/-- **Strict dual interior equivalence** between the shifted standard-form dual `(A, η • S)` and
`IsFeasibleRefiningDualInterior`. -/
theorem shiftedRefining_isSdoDualInterior_iff {A : m → Matrix n n ℝ} {S SBar : Matrix n n ℝ}
    {η : ℝ} {yBar : m → ℝ} :
    IsSdoDualInterior A (η • S) yBar SBar ↔ IsFeasibleRefiningDualInterior A S η yBar SBar := by
  rw [isSdoDualInterior_iff, isFeasibleRefiningDualInterior_iff]

/-- **Complementarity and duality gap equivalence** between the shifted standard-form SDO
`(\hat{P})`–`(\hat{D})` at $(\hat{X}, \hat{y}, \hat{S}) = (\bar{X} + \eta X, \bar{y}, \bar{S})$
and the refining SDO `(\bar{P})`–`(\bar{D})`. -/
theorem shiftedRefining_duality_gap_eq {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X S XBar SBar : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hAXBar : ∀ i : m, (A i * XBar).trace = 0)
    (hSBar : SBar = sdoDualSlack A (η • S) yBar) :
    ((XBar + η • X) * SBar).trace = ((η • X + XBar) * SBar).trace ∧
      sdpPrimalObj (η • S) (XBar + η • X) - sdpDualObj (η • b) yBar =
        ((XBar + η • X) * SBar).trace ∧
      sdpPrimalObj (η • S) (XBar + η • X) - sdpDualObj (η • b) yBar =
        feasibleRefiningPrimalObj S η XBar - feasibleRefiningDualObj X η SBar := by
  have hcomm : ((XBar + η • X) * SBar).trace = ((η • X + XBar) * SBar).trace := by
    rw [add_comm XBar (η • X)]
  have hp := shiftedRefining_primalObj_eq S X XBar η
  have hd := shiftedRefining_dualObj_eq hX hSBar
  have hgap := feasibleRefining_duality_gap_eq (X := X) hAXBar hSBar
  exact ⟨hcomm, by linarith, by linarith⟩

/-- **Repaired initial interior Choice 1** for the shifted standard-form refining SDO
`(A, η • b, η • Sk)`: given an initial interior solution `(X₀, y₀, S₀)` of `(A, b, C)`, dual
slack $S_k = C - \sum_{i \in m} (y_k)_i A_i$, and $\eta > 0$, the triple
$(\eta X_0, \eta (y_0 - y_k), \eta S_0)$ is strictly primal and dual feasible with
$\mathrm{tr}((\eta X_0)(\eta S_0)) = \eta^2 \mathrm{tr}(X_0 S_0)$. -/
theorem shiftedRefining_choice1_interior {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X₀ S₀ Sk : Matrix n n ℝ} {y₀ yk : m → ℝ} {η : ℝ}
    (hX₀ : IsSdoPrimalInterior A b X₀) (hyS₀ : IsSdoDualInterior A C y₀ S₀)
    (hSk : Sk = sdoDualSlack A C yk) (hη : 0 < η) :
    IsSdoPrimalInterior A (η • b) (η • X₀) ∧
      IsSdoDualInterior A (η • Sk) (η • (y₀ - yk)) (η • S₀) ∧
      ((η • X₀) * (η • S₀)).trace = η ^ 2 * (X₀ * S₀).trace := by
  rcases isSdoPrimalInterior_iff.mp hX₀ with ⟨hX₀_pd, hAX₀⟩
  rcases isSdoDualInterior_iff.mp hyS₀ with ⟨hS₀_eq, hS₀_pd⟩
  refine ⟨isSdoPrimalInterior_iff.mpr ⟨hX₀_pd.smul hη, fun i ↦ ?_⟩,
    isSdoDualInterior_iff.mpr ⟨?_, hS₀_pd.smul hη⟩, ?_⟩
  · rw [Matrix.mul_smul, trace_smul, hAX₀ i, Pi.smul_apply]
  · ext j l
    simp only [hS₀_eq, hSk, sdoDualSlack_apply, Matrix.smul_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, mul_sub, Finset.mul_sum]
    have hsum : (∑ x : m, (η * y₀ x - η * yk x) * A x j l) =
        (∑ i : m, η * (y₀ i * A i j l)) - ∑ i : m, η * (yk i * A i j l) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]

/-- **Initial interior Choice 2** for the shifted standard-form refining SDO
`(A, η • b, η • Sk)`: given a strictly feasible iterate `(Xk, yk, Sk)` of `(A, b, C)` and
$\eta > 0$, the triple $(\eta X_k, 0, \eta S_k)$ is strictly primal and dual feasible with
$\mathrm{tr}((\eta X_k)(\eta S_k)) = \eta^2 \mathrm{tr}(X_k S_k)$. -/
theorem shiftedRefining_choice2_interior {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C Xk Sk : Matrix n n ℝ} {yk : m → ℝ} {η : ℝ}
    (hXk : IsSdoPrimalInterior A b Xk) (hySk : IsSdoDualInterior A C yk Sk) (hη : 0 < η) :
    IsSdoPrimalInterior A (η • b) (η • Xk) ∧
      IsSdoDualInterior A (η • Sk) 0 (η • Sk) ∧
      ((η • Xk) * (η • Sk)).trace = η ^ 2 * (Xk * Sk).trace := by
  rcases isSdoPrimalInterior_iff.mp hXk with ⟨hXk_pd, hAXk⟩
  rcases isSdoDualInterior_iff.mp hySk with ⟨-, hSk_pd⟩
  refine ⟨isSdoPrimalInterior_iff.mpr ⟨hXk_pd.smul hη, fun i ↦ ?_⟩,
    isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero A (η • Sk)).symm, hSk_pd.smul hη⟩, ?_⟩
  · rw [Matrix.mul_smul, trace_smul, hAXk i, Pi.smul_apply]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]

/-- **Worst-case $\mathcal{O}(1 / \tilde{\epsilon})$ complementarity bound for Choice 2**: when
$\eta = 1 / \mathrm{tr}(X_k S_k)$ at an active iterate
$\mathrm{tr}(X_k S_k) > \tilde{\epsilon} > 0$, Choice 2 satisfies
$\mathrm{tr}((\eta X_k)(\eta S_k)) = 1 / \mathrm{tr}(X_k S_k) < 1 / \tilde{\epsilon}$. -/
theorem shiftedRefining_choice2_gap_lt {Xk Sk : Matrix n n ℝ} {η εTilde : ℝ}
    (hεTilde : 0 < εTilde) (hgt : εTilde < (Xk * Sk).trace) (hη : η = 1 / (Xk * Sk).trace) :
    ((η • Xk) * (η • Sk)).trace = 1 / (Xk * Sk).trace ∧
      ((η • Xk) * (η • Sk)).trace < 1 / εTilde := by
  have htr_pos : 0 < (Xk * Sk).trace := hεTilde.trans hgt
  have heq : ((η • Xk) * (η • Sk)).trace = 1 / (Xk * Sk).trace := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, hη]
    field_simp [htr_pos.ne']
  exact ⟨heq, heq.trans_lt (one_div_lt_one_div_of_lt hεTilde hgt)⟩

end ReformulationAndChoices

section Choice1ErratumAndTrajectoryWitnesses

private def fin2TracelessIrA : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ diagonal fun i ↦ if i = 0 then 1 else -1

private lemma posDef_smul_one_ir_fin2 {μ : ℝ} (hμ : 0 < μ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have heq : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal fun _ ↦ μ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, posDef_diagonal_iff]; exact fun _ ↦ hμ

/-- **Counterexample to the literal Choice 1 sign $\eta (y_k - y_0)$**: on `Fin 2`, there exist a
symmetric SDO instance `(A, b, C)` with `LinearIndependent ℝ A` and `HasSdoIPC A b C`, strictly
feasible triples `(X₀, y₀, S₀)` and `(Xk, yk, Sk)`, and scaling $\eta = 1 / \mathrm{tr}(X_k S_k)
> 1$ such that $(\eta (y_k - y_0), \eta S_0)$ is **not** dual feasible for `(A, η • Sk)` (and its
induced dual slack $sdoDualSlack A (\eta S_k) (\eta (y_k - y_0))$ is not even positive
semidefinite). -/
theorem exists_literal_choice1_not_dualFeasible_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (C X₀ S₀ Xk Sk : Matrix (Fin 2) (Fin 2) ℝ) (y₀ yk : Fin 1 → ℝ) (η : ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧
      0 < η ∧ 1 < η ∧ η = 1 / (Xk * Sk).trace ∧
      IsSdoPrimalInterior A b X₀ ∧ IsSdoDualInterior A C y₀ S₀ ∧
      IsSdoPrimalInterior A b Xk ∧ IsSdoDualInterior A C yk Sk ∧
      ¬ IsSdoDualFeasible A (η • Sk) (η • (yk - y₀)) (η • S₀) ∧
      ¬ (sdoDualSlack A (η • Sk) (η • (yk - y₀))).PosSemidef := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 2
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y₀ : Fin 1 → ℝ := 0
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Xk : Matrix (Fin 2) (Fin 2) ℝ := 1
  let yk : Fin 1 → ℝ := fun _ ↦ 3 / 4
  let Sk : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let η : ℝ := 2
  have h1_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    simpa using posDef_smul_one_ir_fin2 zero_lt_one
  have hX₀_int : IsSdoPrimalInterior A b X₀ :=
    isSdoPrimalInterior_iff.mpr ⟨h1_pd, fun i ↦ by fin_cases i; simp [A, X₀, b, trace_one]⟩
  have hyS₀_int : IsSdoDualInterior A C y₀ S₀ :=
    isSdoDualInterior_iff.mpr ⟨by simp [S₀, C, y₀], h1_pd⟩
  have hSk_eq : Sk = sdoDualSlack A C yk := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sk, C, A, yk, sdoDualSlack_apply] <;> norm_num
  have hySk_int : IsSdoDualInterior A C yk Sk :=
    isSdoDualInterior_iff.mpr ⟨hSk_eq, posDef_smul_one_ir_fin2 (by norm_num)⟩
  have htr_k : (Xk * Sk).trace = 1 / 2 := by
    simp [Xk, Sk, trace_smul, trace_one]; norm_num
  have hslack_lit : sdoDualSlack A (η • Sk) (η • (yk - y₀)) = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Sk, yk, y₀, η, sdoDualSlack_apply] <;> norm_num
  refine ⟨A, b, C, X₀, S₀, Xk, Sk, y₀, yk, η,
    fun _ ↦ isSymm_one, isSymm_one, ?_,
    hasSdoIPC_iff.mpr ⟨⟨X₀, hX₀_int⟩, ⟨y₀, S₀, hyS₀_int⟩⟩,
    by norm_num, by norm_num, by rw [htr_k]; norm_num,
    hX₀_int, hyS₀_int, hX₀_int, hySk_int, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [A] using congrFun (congrFun hg 0) 0
  · rw [isSdoDualFeasible_iff, hslack_lit]; intro ⟨heq, _⟩
    have h00 := congrFun (congrFun heq 0) 0
    simp [S₀, η] at h00; norm_num at h00
  · rw [hslack_lit]; intro hpsd
    have hneg_diag : -(1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal fun _ ↦ (-1 : ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hneg_diag, posSemidef_diagonal_iff] at hpsd
    linarith [hpsd 0]

private noncomputable def witnessFeasibleIrScale : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => if 2 * witnessFeasibleIrScale k ≤ 1 / 16 then witnessFeasibleIrScale k
      else witnessFeasibleIrScale k ^ 2

private lemma witnessFeasibleIrScale_pos (k : ℕ) : 0 < witnessFeasibleIrScale k := by
  induction k with
  | zero => norm_num [witnessFeasibleIrScale]
  | succ k ih =>
    simp only [witnessFeasibleIrScale]; split_ifs
    · exact ih
    · exact pow_pos ih 2

/-- Concrete `Fin 2` positive and negative witnesses for `IsFeasibleIrRun`: an active multi-step
quadratically converging trajectory starting at $\mathrm{tr}(X_0 S_0) = 1 / 2 > 1 / 16$ and
halting below $1 / 16$, contrasted with a stationary strictly feasible trajectory refuting
`IsFeasibleIrRun`. -/
theorem exists_feasibleIrRun_pos_neg_fin_two :
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ),
      LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧ (X 0 * S 0).trace > 1 / 16 ∧
      IsFeasibleIrRun A b C (1 / 2) (1 / 16) X y S) ∧
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ),
      IsSdoPrimalInterior A b (X 0) ∧ IsSdoDualInterior A C (y 0) (S 0) ∧
      (X 0 * S 0).trace ≤ 1 / 2 ∧ ¬ IsFeasibleIrRun A b C (1 / 2) (1 / 16) X y S) := by
  let Xpos : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ witnessFeasibleIrScale k • 1
  let Xneg : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 / 4 : ℝ) • 1
  let Sconst : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let yconst : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have h1_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    simpa using posDef_smul_one_ir_fin2 zero_lt_one
  have hA_li : LinearIndependent ℝ fin2TracelessIrA := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [fin2TracelessIrA] using congrFun (congrFun hg 0) 0
  have hA_tr : ∀ c : ℝ, ∀ i : Fin 1,
      (fin2TracelessIrA i * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 0 := by
    intro c i; fin_cases i
    simp [fin2TracelessIrA, trace_smul, trace_diagonal, Fin.sum_univ_two]
  have hD_int : IsSdoDualInterior fin2TracelessIrA 1 0 1 :=
    isSdoDualInterior_iff.mpr ⟨by simp, h1_pd⟩
  have hP_int : ∀ c : ℝ, 0 < c → IsSdoPrimalInterior fin2TracelessIrA 0 (c • 1) :=
    fun c hc ↦ isSdoPrimalInterior_iff.mpr ⟨posDef_smul_one_ir_fin2 hc, fun i ↦ by
      simpa using hA_tr c i⟩
  have htr_c : ∀ c : ℝ, ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1).trace = 2 * c :=
    fun c ↦ by simp [trace_smul, trace_one, mul_comm]
  refine ⟨⟨fin2TracelessIrA, 0, 1, Xpos, Sconst, yconst, hA_li,
      hasSdoIPC_iff.mpr ⟨⟨1 • 1, hP_int 1 zero_lt_one⟩, ⟨0, 1, hD_int⟩⟩, ?_, ?_⟩,
    ⟨fin2TracelessIrA, 0, 1, Xneg, Sconst, yconst, hP_int (1 / 4) (by norm_num), hD_int,
      by dsimp [Xneg, Sconst]; rw [htr_c]; norm_num, ?_⟩⟩
  · dsimp [Xpos, Sconst, witnessFeasibleIrScale]; rw [htr_c]; norm_num
  · refine isFeasibleIrRun_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      hP_int _ (witnessFeasibleIrScale_pos 0), hD_int,
      by dsimp [Xpos, Sconst, witnessFeasibleIrScale]; rw [htr_c]; norm_num,
      fun k ↦ isFeasibleIrStep_iff.mpr ⟨?_, ?_⟩⟩
    · intro hle
      have hle' : 2 * witnessFeasibleIrScale k ≤ 1 / 16 := by
        dsimp [Xpos, Sconst] at hle; rwa [htr_c] at hle
      have hsc : witnessFeasibleIrScale (k + 1) = witnessFeasibleIrScale k := by
        simp only [witnessFeasibleIrScale]; split_ifs with hc
        · rfl
        · exact absurd hle' hc
      exact ⟨by dsimp [Xpos]; rw [hsc], rfl, rfl⟩
    · intro hgt
      have hgt' : ¬ (2 * witnessFeasibleIrScale k ≤ 1 / 16) := by
        dsimp [Xpos, Sconst] at hgt; rw [htr_c] at hgt; linarith
      set ck := witnessFeasibleIrScale k
      have hck_pos : 0 < ck := witnessFeasibleIrScale_pos k
      have htr_eq : (Xpos k * Sconst k).trace = 2 * ck := htr_c ck
      set η : ℝ := 1 / (2 * ck)
      have hη_pos : 0 < η := one_div_pos.mpr (by linarith)
      have hsc : witnessFeasibleIrScale (k + 1) = ck ^ 2 := by
        simp only [witnessFeasibleIrScale]; split_ifs with hc
        · exact absurd hc hgt'
        · rfl
      refine ⟨(η * (ck ^ 2 - ck)) • 1, 0, η • 1, ?_, ?_, by simp [yconst],
        by simp [Sconst, yconst]⟩
      · rw [htr_eq]
        have hsum1 : (η * (ck ^ 2 - ck)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + η • Xpos k =
            (η * ck ^ 2) • 1 := by
          dsimp [Xpos]; rw [smul_smul, ← add_smul]; congr 1; ring
        have hsum2 : η • Xpos k + (η * (ck ^ 2 - ck)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (η * ck ^ 2) • 1 := by
          rw [add_comm, hsum1]
        refine isFeasibleRefiningInteriorEpsOptimal_iff.mpr
          ⟨isFeasibleRefiningPrimalInterior_iff.mpr ⟨hA_tr _, ?_⟩,
            isFeasibleRefiningDualInterior_iff.mpr ⟨by simp [Sconst, η],
              posDef_smul_one_ir_fin2 hη_pos⟩, ?_⟩
        · rw [hsum1]; exact posDef_smul_one_ir_fin2 (by positivity)
        · rw [hsum2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, trace_smul,
            trace_one]
          simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, η]
          have hck_ne : ck ≠ 0 := hck_pos.ne'
          field_simp [hck_ne]
          norm_num [η]
      · rw [htr_eq]; dsimp [Xpos]; rw [hsc, smul_smul, ← add_smul]
        congr 1
        have hη_ne : η ≠ 0 := hη_pos.ne'
        have heq_alg : witnessFeasibleIrScale k + (1 / (2 * ck))⁻¹ * (η * (ck ^ 2 - ck)) =
            ck ^ 2 := by
          change ck + η⁻¹ * (η * (ck ^ 2 - ck)) = ck ^ 2
          rw [← mul_assoc, inv_mul_cancel₀ hη_ne, one_mul]; ring
        exact heq_alg.symm
  · intro hbad
    have hconv := feasibleIrRun_converges hbad
      (le_refl (feasibleIrIterBound (1 / 2) (1 / 16)))
    dsimp [Xneg, Sconst] at hconv
    rw [htr_c] at hconv; norm_num at hconv

end Choice1ErratumAndTrajectoryWitnesses

end ShiftedStandardForm

end Papers.arxiv_2312_11253
