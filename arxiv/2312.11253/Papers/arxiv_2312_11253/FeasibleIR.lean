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

public import Papers.arxiv_2312_11253.ClassicalIPM

/-!
# Feasible Iterative Refinement and Quadratic Convergence for SDO

Formalizes Section 3 and Theorems 1–2 / Corollary 1 (`\label{sec: IR}`, lines 524–657) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum
Computing Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean
axioms.

## Main declarations

- **Feasible SDO refining primal/dual pair**: `feasibleRefiningPrimalObj`,
  `IsFeasibleRefiningPrimalFeasible`, `IsFeasibleRefiningPrimalInterior`,
  `feasibleRefiningDualObj`, `IsFeasibleRefiningDualFeasible`,
  `isFeasibleRefiningDualFeasible_iff_sum_add`, `IsFeasibleRefiningDualInterior`,
  `feasibleRefining_duality_gap_eq`, `feasibleRefining_weak_duality`,
  `IsFeasibleRefiningEpsOptimal`, `IsFeasibleRefiningInteriorEpsOptimal`,
  `nonneg_of_isFeasibleRefiningEpsOptimal`.
- **Feasible IR update and boundary counterexample**: `sdoDualSlack_ir_update`,
  `feasibleIr_update_isFeasible`, `feasibleIr_update_isInterior`,
  `exists_feasibleIr_update_not_interior_fin_two`.
- **Quadratic convergence and $\mathcal{O}(\log\log(1/\tilde{\epsilon}))$ iteration complexity**:
  `feasibleIr_update_gap_eq`, `feasibleIr_quadratic_step`, `IsFeasibleIrStep`, `IsFeasibleIrRun`,
  `feasibleIrRun_interior_and_gap_le`, `feasibleIrIterBound`, `feasibleIrRun_converges`,
  `isBigOCost_feasibleIrIterBound`.

## Source correspondence

`sn-article.tex`, Sections 3–4:
- Algorithm 2 (`\label{alg:IR-SDO}`, lines 532–556): `IsFeasibleIrStep`, `IsFeasibleIrRun`.
- Definition 3 (`\label{theorem:iterative refinement idea F}`, lines 559–578):
  `feasibleRefiningPrimalObj`,
  `IsFeasibleRefiningPrimalFeasible`, `IsFeasibleRefiningPrimalInterior`,
  `feasibleRefiningDualObj`, `IsFeasibleRefiningDualFeasible`, `IsFeasibleRefiningDualInterior`,
  `feasibleRefining_duality_gap_eq`, `feasibleRefining_weak_duality`.
- Theorem 1 (`\label{t:IR_SDO}`, lines 581–608): `feasibleIr_update_isFeasible`,
  `feasibleIr_update_isInterior`, and `exists_feasibleIr_update_not_interior_fin_two`.
- Theorem 2 (`\label{theo: Quadcon}`, lines 633–645) and Corollary 1 (`\label{corr:irSDO}`,
  lines 646–657): `feasibleIr_quadratic_step`, `feasibleIrRun_interior_and_gap_le`,
  `feasibleIrIterBound`, `feasibleIrRun_converges`, `isBigOCost_feasibleIrIterBound`.

## Formalization Notes

1. **Theorem 1 (`sn-article.tex`, lines 581–608)**: asserts that for any $\epsilon$-optimal
   solution $(\bar{X}, \bar{y}, \bar{S})$ of the refining problem `(\bar{P})`–`(\bar{D})` (which
   imposes non-strict conic inequalities $\bar{X} + \eta X \succeq 0$ and $\bar{S} \succeq 0$),
   the updated point $(X^{(k+1)}, y^{(k+1)}, S^{(k+1)})$ is **strictly feasible** ($X^{(k+1)}
   \succ 0$, $S^{(k+1)} \succ 0$), whereas its proof establishes non-strict feasibility
   (`feasibleIr_update_isFeasible`). Non-strict $\epsilon$-optimal refining solutions can place
   both $X^{(k+1)}$ and $S^{(k+1)}$ on the boundary of $\mathcal{S}^n_+$
   (`exists_feasibleIr_update_not_interior_fin_two`); strict feasibility holds when the oracle
   outputs an interior $\epsilon$-optimal refining solution (`feasibleIr_update_isInterior`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Feasible SDO Refining Problem `(\bar{P})`–`(\bar{D})` -/

section RefiningProblem

section PrimalRefining
variable {n m : Type*} [Fintype n]

/-- Primal objective $\eta \mathrm{tr}(S \bar{X})$ of the feasible SDO refining problem
`(\bar{P})`. -/
def feasibleRefiningPrimalObj (S : Matrix n n ℝ) (η : ℝ) (XBar : Matrix n n ℝ) : ℝ :=
  η * (S * XBar).trace

lemma feasibleRefiningPrimalObj_def (S : Matrix n n ℝ) (η : ℝ) (XBar : Matrix n n ℝ) :
    feasibleRefiningPrimalObj S η XBar = η * (S * XBar).trace := by rfl

@[simp] lemma feasibleRefiningPrimalObj_zero_right (S : Matrix n n ℝ) (η : ℝ) :
    feasibleRefiningPrimalObj S η 0 = 0 := by
  simp [feasibleRefiningPrimalObj_def]

/-- Additivity of `feasibleRefiningPrimalObj` in `XBar`. -/
theorem feasibleRefiningPrimalObj_add_right (S : Matrix n n ℝ) (η : ℝ)
    (XBar₁ XBar₂ : Matrix n n ℝ) :
    feasibleRefiningPrimalObj S η (XBar₁ + XBar₂) =
      feasibleRefiningPrimalObj S η XBar₁ + feasibleRefiningPrimalObj S η XBar₂ := by
  rw [feasibleRefiningPrimalObj_def, feasibleRefiningPrimalObj_def,
    feasibleRefiningPrimalObj_def, Matrix.mul_add, trace_add, mul_add]

/-- Scalar homogeneity of `feasibleRefiningPrimalObj` in `XBar`. -/
theorem feasibleRefiningPrimalObj_smul_right (S : Matrix n n ℝ) (η r : ℝ)
    (XBar : Matrix n n ℝ) :
    feasibleRefiningPrimalObj S η (r • XBar) = r * feasibleRefiningPrimalObj S η XBar := by
  rw [feasibleRefiningPrimalObj_def, feasibleRefiningPrimalObj_def, Matrix.mul_smul, trace_smul,
    smul_eq_mul]
  ring

/-- Primal feasibility for the feasible SDO refining problem `(\bar{P})`:
$\mathrm{tr}(A_i \bar{X}) = 0$ for all $i \in m$ and $\bar{X} + \eta X \succeq 0$. -/
def IsFeasibleRefiningPrimalFeasible (A : m → Matrix n n ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (XBar : Matrix n n ℝ) : Prop :=
  (∀ i : m, (A i * XBar).trace = 0) ∧ (XBar + η • X).PosSemidef

lemma isFeasibleRefiningPrimalFeasible_def (A : m → Matrix n n ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (XBar : Matrix n n ℝ) :
    IsFeasibleRefiningPrimalFeasible A X η XBar =
      ((∀ i : m, (A i * XBar).trace = 0) ∧ (XBar + η • X).PosSemidef) := by rfl

@[simp, grind =] lemma isFeasibleRefiningPrimalFeasible_iff {A : m → Matrix n n ℝ}
    {X : Matrix n n ℝ} {η : ℝ} {XBar : Matrix n n ℝ} :
    IsFeasibleRefiningPrimalFeasible A X η XBar ↔
      (∀ i : m, (A i * XBar).trace = 0) ∧ (XBar + η • X).PosSemidef := by rfl

/-- Strict primal interior feasibility for the feasible SDO refining problem `(\bar{P})`:
$\mathrm{tr}(A_i \bar{X}) = 0$ for all $i \in m$ and $\bar{X} + \eta X \succ 0$. -/
def IsFeasibleRefiningPrimalInterior (A : m → Matrix n n ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (XBar : Matrix n n ℝ) : Prop :=
  (∀ i : m, (A i * XBar).trace = 0) ∧ (XBar + η • X).PosDef

lemma isFeasibleRefiningPrimalInterior_def (A : m → Matrix n n ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (XBar : Matrix n n ℝ) :
    IsFeasibleRefiningPrimalInterior A X η XBar =
      ((∀ i : m, (A i * XBar).trace = 0) ∧ (XBar + η • X).PosDef) := by rfl

@[simp, grind =] lemma isFeasibleRefiningPrimalInterior_iff {A : m → Matrix n n ℝ}
    {X : Matrix n n ℝ} {η : ℝ} {XBar : Matrix n n ℝ} :
    IsFeasibleRefiningPrimalInterior A X η XBar ↔
      (∀ i : m, (A i * XBar).trace = 0) ∧ (XBar + η • X).PosDef := by rfl

/-- Every strictly feasible refining primal matrix is refining primal feasible. -/
theorem IsFeasibleRefiningPrimalInterior.isFeasibleRefiningPrimalFeasible
    {A : m → Matrix n n ℝ} {X : Matrix n n ℝ} {η : ℝ} {XBar : Matrix n n ℝ}
    (h : IsFeasibleRefiningPrimalInterior A X η XBar) :
    IsFeasibleRefiningPrimalFeasible A X η XBar := by
  rw [isFeasibleRefiningPrimalInterior_iff] at h
  exact isFeasibleRefiningPrimalFeasible_iff.mpr ⟨h.1, h.2.posSemidef⟩

/-- Dual objective $-\eta \mathrm{tr}(X \bar{S})$ of the feasible SDO refining dual `(\bar{D})`. -/
def feasibleRefiningDualObj (X : Matrix n n ℝ) (η : ℝ) (SBar : Matrix n n ℝ) : ℝ :=
  -η * (X * SBar).trace

lemma feasibleRefiningDualObj_def (X : Matrix n n ℝ) (η : ℝ) (SBar : Matrix n n ℝ) :
    feasibleRefiningDualObj X η SBar = -η * (X * SBar).trace := by rfl

@[simp] lemma feasibleRefiningDualObj_zero_right (X : Matrix n n ℝ) (η : ℝ) :
    feasibleRefiningDualObj X η 0 = 0 := by
  simp [feasibleRefiningDualObj_def]

/-- Additivity of `feasibleRefiningDualObj` in `SBar`. -/
theorem feasibleRefiningDualObj_add_right (X : Matrix n n ℝ) (η : ℝ)
    (SBar₁ SBar₂ : Matrix n n ℝ) :
    feasibleRefiningDualObj X η (SBar₁ + SBar₂) =
      feasibleRefiningDualObj X η SBar₁ + feasibleRefiningDualObj X η SBar₂ := by
  rw [feasibleRefiningDualObj_def, feasibleRefiningDualObj_def, feasibleRefiningDualObj_def,
    Matrix.mul_add, trace_add, mul_add]

/-- Scalar homogeneity of `feasibleRefiningDualObj` in `SBar`. -/
theorem feasibleRefiningDualObj_smul_right (X : Matrix n n ℝ) (η r : ℝ)
    (SBar : Matrix n n ℝ) :
    feasibleRefiningDualObj X η (r • SBar) = r * feasibleRefiningDualObj X η SBar := by
  rw [feasibleRefiningDualObj_def, feasibleRefiningDualObj_def, Matrix.mul_smul, trace_smul,
    smul_eq_mul]
  ring

end PrimalRefining

section DualRefining
variable {n m : Type*} [Fintype m]

/-- Dual feasibility for the feasible SDO refining problem `(\bar{D})`:
$\bar{S} = \eta S - \sum_{i \in m} \bar{y}_i A_i$ and $\bar{S} \succeq 0$. -/
def IsFeasibleRefiningDualFeasible (A : m → Matrix n n ℝ) (S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  SBar = sdoDualSlack A (η • S) yBar ∧ SBar.PosSemidef

lemma isFeasibleRefiningDualFeasible_def (A : m → Matrix n n ℝ) (S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsFeasibleRefiningDualFeasible A S η yBar SBar =
      (SBar = sdoDualSlack A (η • S) yBar ∧ SBar.PosSemidef) := by rfl

@[simp, grind =] lemma isFeasibleRefiningDualFeasible_iff {A : m → Matrix n n ℝ}
    {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsFeasibleRefiningDualFeasible A S η yBar SBar ↔
      SBar = sdoDualSlack A (η • S) yBar ∧ SBar.PosSemidef := by rfl

/-- Equivalence of `IsFeasibleRefiningDualFeasible` with the additive slack constraint
$\sum_{i \in m} \bar{y}_i A_i + \bar{S} = \eta S$ and $\bar{S} \succeq 0$. -/
theorem isFeasibleRefiningDualFeasible_iff_sum_add {A : m → Matrix n n ℝ}
    {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsFeasibleRefiningDualFeasible A S η yBar SBar ↔
      (∑ i : m, yBar i • A i) + SBar = η • S ∧ SBar.PosSemidef := by
  rw [isFeasibleRefiningDualFeasible_iff, sdoDualSlack_def]
  exact and_congr ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩ Iff.rfl

/-- Strict dual interior feasibility for the feasible SDO refining problem `(\bar{D})`:
$\bar{S} = \eta S - \sum_{i \in m} \bar{y}_i A_i$ and $\bar{S} \succ 0$. -/
def IsFeasibleRefiningDualInterior (A : m → Matrix n n ℝ) (S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  SBar = sdoDualSlack A (η • S) yBar ∧ SBar.PosDef

lemma isFeasibleRefiningDualInterior_def (A : m → Matrix n n ℝ) (S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsFeasibleRefiningDualInterior A S η yBar SBar =
      (SBar = sdoDualSlack A (η • S) yBar ∧ SBar.PosDef) := by rfl

@[simp, grind =] lemma isFeasibleRefiningDualInterior_iff {A : m → Matrix n n ℝ}
    {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsFeasibleRefiningDualInterior A S η yBar SBar ↔
      SBar = sdoDualSlack A (η • S) yBar ∧ SBar.PosDef := by rfl

/-- Every strictly feasible refining dual pair is refining dual feasible. -/
theorem IsFeasibleRefiningDualInterior.isFeasibleRefiningDualFeasible
    {A : m → Matrix n n ℝ} {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ}
    (h : IsFeasibleRefiningDualInterior A S η yBar SBar) :
    IsFeasibleRefiningDualFeasible A S η yBar SBar := by
  rw [isFeasibleRefiningDualInterior_iff] at h
  exact isFeasibleRefiningDualFeasible_iff.mpr ⟨h.1, h.2.posSemidef⟩

end DualRefining

section RefiningDualityAndEpsOptimality
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Refining duality gap identity**: whenever $\mathrm{tr}(A_i \bar{X}) = 0$ for all $i \in m$
and $\bar{S} = \eta S - \sum_{i \in m} \bar{y}_i A_i$,
$\eta \mathrm{tr}(S \bar{X}) - (-\eta \mathrm{tr}(X \bar{S})) =
\mathrm{tr}((\eta X + \bar{X}) \bar{S})$. -/
theorem feasibleRefining_duality_gap_eq {A : m → Matrix n n ℝ} {X S XBar SBar : Matrix n n ℝ}
    {η : ℝ} {yBar : m → ℝ} (hAX : ∀ i : m, (A i * XBar).trace = 0)
    (hSBar : SBar = sdoDualSlack A (η • S) yBar) :
    feasibleRefiningPrimalObj S η XBar - feasibleRefiningDualObj X η SBar =
      ((η • X + XBar) * SBar).trace := by
  have htr_sum : ((∑ i : m, yBar i • A i) * XBar).trace = 0 := by
    rw [Matrix.sum_mul, trace_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.smul_mul, trace_smul, hAX i, smul_zero]
  have htr_bar : (XBar * SBar).trace = η * (S * XBar).trace := by
    rw [trace_mul_comm XBar SBar, hSBar, sdoDualSlack_def, Matrix.sub_mul, Matrix.smul_mul,
      trace_sub, trace_smul, htr_sum, sub_zero, smul_eq_mul]
  rw [feasibleRefiningPrimalObj_def, feasibleRefiningDualObj_def, Matrix.add_mul,
    Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, htr_bar]
  ring

/-- **Weak duality for the feasible SDO refining problem**: for any refining primal-feasible
$\bar{X}$ and refining dual-feasible $(\bar{y}, \bar{S})$,
$-\eta \mathrm{tr}(X \bar{S}) \le \eta \mathrm{tr}(S \bar{X})$. -/
theorem feasibleRefining_weak_duality {A : m → Matrix n n ℝ} {X S XBar SBar : Matrix n n ℝ}
    {η : ℝ} {yBar : m → ℝ} (hXBar : IsFeasibleRefiningPrimalFeasible A X η XBar)
    (hySBar : IsFeasibleRefiningDualFeasible A S η yBar SBar) :
    feasibleRefiningDualObj X η SBar ≤ feasibleRefiningPrimalObj S η XBar := by
  rcases isFeasibleRefiningPrimalFeasible_iff.mp hXBar with ⟨hAX, hXpsd⟩
  rcases isFeasibleRefiningDualFeasible_iff.mp hySBar with ⟨hSBar, hSpsd⟩
  have hpsd_sum : (η • X + XBar).PosSemidef := by rwa [add_comm]
  have hnn : 0 ≤ ((η • X + XBar) * SBar).trace := hpsd_sum.trace_mul_nonneg hSpsd
  linarith [feasibleRefining_duality_gap_eq (X := X) hAX hSBar]

/-- Non-strict $\epsilon$-optimal solution $(\bar{X}, \bar{y}, \bar{S})$ to the refining SDO pair
`(\bar{P})`–`(\bar{D})`: primal and dual refining feasible with complementarity gap
$\mathrm{tr}((\eta X + \bar{X}) \bar{S}) \le \epsilon$. -/
def IsFeasibleRefiningEpsOptimal (A : m → Matrix n n ℝ) (X S : Matrix n n ℝ) (η ε : ℝ)
    (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  IsFeasibleRefiningPrimalFeasible A X η XBar ∧
    IsFeasibleRefiningDualFeasible A S η yBar SBar ∧
    ((η • X + XBar) * SBar).trace ≤ ε

lemma isFeasibleRefiningEpsOptimal_def (A : m → Matrix n n ℝ) (X S : Matrix n n ℝ) (η ε : ℝ)
    (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar =
      (IsFeasibleRefiningPrimalFeasible A X η XBar ∧
        IsFeasibleRefiningDualFeasible A S η yBar SBar ∧
        ((η • X + XBar) * SBar).trace ≤ ε) := by rfl

@[simp, grind =] lemma isFeasibleRefiningEpsOptimal_iff {A : m → Matrix n n ℝ}
    {X S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ}
    {SBar : Matrix n n ℝ} :
    IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar ↔
      IsFeasibleRefiningPrimalFeasible A X η XBar ∧
        IsFeasibleRefiningDualFeasible A S η yBar SBar ∧
        ((η • X + XBar) * SBar).trace ≤ ε := by rfl

/-- Interior $\epsilon$-optimal solution $(\bar{X}, \bar{y}, \bar{S})$ to the refining SDO pair
`(\bar{P})`–`(\bar{D})`: strictly feasible ($\bar{X} + \eta X \succ 0$ and $\bar{S} \succ 0$) with
$\mathrm{tr}((\eta X + \bar{X}) \bar{S}) \le \epsilon$. -/
def IsFeasibleRefiningInteriorEpsOptimal (A : m → Matrix n n ℝ) (X S : Matrix n n ℝ) (η ε : ℝ)
    (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  IsFeasibleRefiningPrimalInterior A X η XBar ∧
    IsFeasibleRefiningDualInterior A S η yBar SBar ∧
    ((η • X + XBar) * SBar).trace ≤ ε

lemma isFeasibleRefiningInteriorEpsOptimal_def (A : m → Matrix n n ℝ) (X S : Matrix n n ℝ)
    (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsFeasibleRefiningInteriorEpsOptimal A X S η ε XBar yBar SBar =
      (IsFeasibleRefiningPrimalInterior A X η XBar ∧
        IsFeasibleRefiningDualInterior A S η yBar SBar ∧
        ((η • X + XBar) * SBar).trace ≤ ε) := by rfl

@[simp, grind =] lemma isFeasibleRefiningInteriorEpsOptimal_iff {A : m → Matrix n n ℝ}
    {X S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ}
    {SBar : Matrix n n ℝ} :
    IsFeasibleRefiningInteriorEpsOptimal A X S η ε XBar yBar SBar ↔
      IsFeasibleRefiningPrimalInterior A X η XBar ∧
        IsFeasibleRefiningDualInterior A S η yBar SBar ∧
        ((η • X + XBar) * SBar).trace ≤ ε := by rfl

/-- Every interior $\epsilon$-optimal refining solution is a non-strict $\epsilon$-optimal
refining solution. -/
theorem IsFeasibleRefiningInteriorEpsOptimal.isFeasibleRefiningEpsOptimal
    {A : m → Matrix n n ℝ} {X S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ}
    {yBar : m → ℝ} {SBar : Matrix n n ℝ}
    (h : IsFeasibleRefiningInteriorEpsOptimal A X S η ε XBar yBar SBar) :
    IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar := by
  rcases isFeasibleRefiningInteriorEpsOptimal_iff.mp h with ⟨hp, hd, hgap⟩
  exact isFeasibleRefiningEpsOptimal_iff.mpr
    ⟨hp.isFeasibleRefiningPrimalFeasible, hd.isFeasibleRefiningDualFeasible, hgap⟩

/-- Any $\epsilon$-optimal refining solution forces $0 \le \epsilon$. -/
theorem nonneg_of_isFeasibleRefiningEpsOptimal {A : m → Matrix n n ℝ} {X S : Matrix n n ℝ}
    {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ}
    (h : IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar) : 0 ≤ ε := by
  rcases isFeasibleRefiningEpsOptimal_iff.mp h with ⟨hp, hd, hgap⟩
  have hpsd : (η • X + XBar).PosSemidef := by
    rw [add_comm]; exact (isFeasibleRefiningPrimalFeasible_iff.mp hp).2
  exact (hpsd.trace_mul_nonneg (isFeasibleRefiningDualFeasible_iff.mp hd).2).trans hgap

end RefiningDualityAndEpsOptimality

end RefiningProblem

/-! ### 2. Feasible IR Update, Interior Preservation, and Boundary Counterexample -/

section FeasibleIRUpdate

section UpdateTheorems
variable {n m : Type*} [Fintype n] [Fintype m]

omit [Fintype n] in
/-- **Dual slack scaling under the feasible IR update**: when $S = C - \sum_{i \in m} y_i A_i$ and
$\eta \ne 0$, updating $y' = y + \eta^{-1} \bar{y}$ scales the refining slack by $\eta^{-1}$:
$C - \sum_{i \in m} y'_i A_i = \eta^{-1} (\eta S - \sum_{i \in m} \bar{y}_i A_i)$. -/
theorem sdoDualSlack_ir_update {A : m → Matrix n n ℝ} {C S : Matrix n n ℝ} {y yBar : m → ℝ}
    {η : ℝ} (hS : S = sdoDualSlack A C y) (hη : η ≠ 0) :
    sdoDualSlack A C (y + η⁻¹ • yBar) = η⁻¹ • sdoDualSlack A (η • S) yBar := by
  ext j k
  simp only [sdoDualSlack_apply, Pi.add_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have hSjk : S j k = C j k - ∑ i : m, y i * A i j k := by
    rw [hS, sdoDualSlack_apply]
  have hsum : (∑ i : m, η⁻¹ * yBar i * A i j k) = η⁻¹ * ∑ i : m, yBar i * A i j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hSjk, hsum]
  field_simp [hη]
  ring

omit [Fintype n] [Fintype m] in
private lemma primal_update_eq_inv_smul {X XBar : Matrix n n ℝ} {η : ℝ} (hη : η ≠ 0) :
    X + η⁻¹ • XBar = η⁻¹ • (XBar + η • X) := by
  rw [smul_add, smul_smul, inv_mul_cancel₀ hη, one_smul, add_comm]

/-- **Feasible IR update feasibility**: given a primal-feasible $X$, dual slack
$S = C - \sum_{i \in m} y_i A_i$, scaling $\eta > 0$, and non-strict $\epsilon$-optimal refining
solution $(\bar{X}, \bar{y}, \bar{S})$, the updated triple
$(X + \eta^{-1} \bar{X}, y + \eta^{-1} \bar{y}, C - \sum_{i \in m} (y + \eta^{-1} \bar{y})_i A_i)$
is primal and dual feasible with updated dual slack $\eta^{-1} \bar{S}$. -/
theorem feasibleIr_update_isFeasible {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hS : S = sdoDualSlack A C y) (hη : 0 < η)
    (href : IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar) :
    sdoDualSlack A C (y + η⁻¹ • yBar) = η⁻¹ • SBar ∧
      IsSdpPrimalFeasible A b (X + η⁻¹ • XBar) ∧
      IsSdoDualFeasible A C (y + η⁻¹ • yBar) (sdoDualSlack A C (y + η⁻¹ • yBar)) := by
  rcases isFeasibleRefiningEpsOptimal_iff.mp href with ⟨hp, hd, -⟩
  rcases isFeasibleRefiningPrimalFeasible_iff.mp hp with ⟨hAXBar, hXpsd⟩
  rcases isFeasibleRefiningDualFeasible_iff.mp hd with ⟨hSBar, hSpsd⟩
  rcases isSdpPrimalFeasible_iff.mp hX with ⟨-, hAX⟩
  have hS'_eq : sdoDualSlack A C (y + η⁻¹ • yBar) = η⁻¹ • SBar := by
    rw [sdoDualSlack_ir_update hS hη.ne', ← hSBar]
  have hinv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  refine ⟨hS'_eq, isSdpPrimalFeasible_iff.mpr ⟨?_, fun i ↦ ?_⟩,
    isSdoDualFeasible_iff.mpr ⟨rfl, hS'_eq ▸ hSpsd.smul hinv_nn⟩⟩
  · rw [primal_update_eq_inv_smul hη.ne']
    exact hXpsd.smul hinv_nn
  · rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, hAX i, hAXBar i, smul_zero,
      add_zero]

/-- **Strict interior preservation under interior refining solutions**: when the refining solver
returns an interior $\epsilon$-optimal solution ($\bar{X} + \eta X \succ 0$ and
$\bar{S} \succ 0$), the updated iterate is strictly primal and dual feasible
($X' \in \mathcal{P}^\circ$ and $(y', S') \in \mathcal{D}^\circ$). -/
theorem feasibleIr_update_isInterior {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hX : IsSdpPrimalFeasible A b X) (hS : S = sdoDualSlack A C y) (hη : 0 < η)
    (href : IsFeasibleRefiningInteriorEpsOptimal A X S η ε XBar yBar SBar) :
    sdoDualSlack A C (y + η⁻¹ • yBar) = η⁻¹ • SBar ∧
      IsSdoPrimalInterior A b (X + η⁻¹ • XBar) ∧
      IsSdoDualInterior A C (y + η⁻¹ • yBar) (sdoDualSlack A C (y + η⁻¹ • yBar)) := by
  obtain ⟨hS'_eq, hX'_feas, -⟩ :=
    feasibleIr_update_isFeasible hX hS hη href.isFeasibleRefiningEpsOptimal
  rcases isFeasibleRefiningInteriorEpsOptimal_iff.mp href with ⟨hp, hd, -⟩
  have hinv_pos : 0 < η⁻¹ := inv_pos.mpr hη
  refine ⟨hS'_eq, isSdoPrimalInterior_iff.mpr ⟨?_, (isSdpPrimalFeasible_iff.mp hX'_feas).2⟩,
    isSdoDualInterior_iff.mpr ⟨rfl, hS'_eq ▸ (isFeasibleRefiningDualInterior_iff.mp hd).2.smul
      hinv_pos⟩⟩
  rw [primal_update_eq_inv_smul hη.ne']
  exact (isFeasibleRefiningPrimalInterior_iff.mp hp).2.smul hinv_pos

end UpdateTheorems

section BoundaryCounterexample

/-- **Counterexample to strict feasibility from non-strict refining solutions**: for every
$0 < \epsilon < 1$, there exists a symmetric `Fin 2` SDO instance `(A, b, C)` satisfying
`LinearIndependent ℝ A` and `HasSdoIPC A b C`, a strictly feasible pair `(X, y, S)` with
$\mathrm{tr}(X S) = \epsilon$ and $\eta = 1 / \mathrm{tr}(X S) > 1$, and a non-strict
$\epsilon$-optimal refining solution $(\bar{X}, \bar{y}, \bar{S})$ such that neither updated
matrix $X + \eta^{-1} \bar{X}$ nor $S' = C - \sum_i (y + \eta^{-1} \bar{y})_i A_i$ is positive
definite. -/
theorem exists_feasibleIr_update_not_interior_fin_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (C X S XBar SBar : Matrix (Fin 2) (Fin 2) ℝ) (y yBar : Fin 1 → ℝ) (η : ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧
      IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
      (X * S).trace = ε ∧ η = 1 / (X * S).trace ∧ 1 < η ∧
      IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar ∧
      ¬ (X + η⁻¹ • XBar).PosDef ∧
      ¬ (sdoDualSlack A C (y + η⁻¹ • yBar)).PosDef := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 2
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, ε / 2]
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : Fin 1 → ℝ := fun _ ↦ -ε / 4
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![ε / 4, 3 * ε / 4]
  let η : ℝ := 1 / ε
  let XBar : Matrix (Fin 2) (Fin 2) ℝ := η • diagonal ![1, -1]
  let yBar : Fin 1 → ℝ := fun _ ↦ η * (ε / 4)
  let SBar : Matrix (Fin 2) (Fin 2) ℝ := η • diagonal ![0, ε / 2]
  have hη_pos : 0 < η := one_div_pos.mpr hε0
  have hη_gt1 : 1 < η := one_lt_one_div hε0 hε1
  have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX_int : IsSdoPrimalInterior A b X := by
    refine isSdoPrimalInterior_iff.mpr ⟨?_, fun i ↦ by fin_cases i; simp [A, X, b, trace_one]⟩
    rw [show X = diagonal ![1, 1] from h1_diag, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hS_eq : S = sdoDualSlack A C y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, C, A, y, sdoDualSlack_apply] <;> ring
  have hyS_int : IsSdoDualInterior A C y S := by
    refine isSdoDualInterior_iff.mpr ⟨hS_eq, ?_⟩
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> simp <;> linarith
  have htr_XS : (X * S).trace = ε := by
    simp only [X, S, Matrix.one_mul, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hXsum_eq : XBar + η • X = diagonal ![2 * η, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [XBar, X]; ring
  have hSBar_diag : SBar = diagonal ![0, η * (ε / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SBar]
  have hSBar_eq : SBar = sdoDualSlack A (η • S) yBar := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SBar, S, A, yBar, sdoDualSlack_apply]; ring
  have href : IsFeasibleRefiningEpsOptimal A X S η ε XBar yBar SBar := by
    refine isFeasibleRefiningEpsOptimal_iff.mpr
      ⟨isFeasibleRefiningPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, ?_⟩,
        isFeasibleRefiningDualFeasible_iff.mpr ⟨hSBar_eq, ?_⟩, ?_⟩
    · fin_cases i
      simp [A, XBar, trace_smul, trace_diagonal, Fin.sum_univ_two]
    · rw [hXsum_eq, posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp; linarith
    · rw [hSBar_diag, posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp [mul_nonneg hη_pos.le (by linarith : 0 ≤ ε / 2)]
    · rw [add_comm (η • X) XBar, hXsum_eq, hSBar_diag, diagonal_mul_diagonal, trace_diagonal]
      simp [Fin.sum_univ_two, hε0.le]
  refine ⟨A, b, C, X, S, XBar, SBar, y, yBar, η,
    fun _ ↦ isSymm_one, isSymm_diagonal _, ?_, hasSdoIPC_iff.mpr ⟨⟨X, hX_int⟩, ⟨y, S, hyS_int⟩⟩,
    hX_int, hyS_int, htr_XS, by rw [htr_XS], hη_gt1, href, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [A] using congrFun (congrFun hg 0) 0
  · have hX'_eq : X + η⁻¹ • XBar = diagonal ![2, 0] := by
      rw [primal_update_eq_inv_smul hη_pos.ne', hXsum_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
      field_simp [hη_pos.ne']
    rw [hX'_eq, posDef_diagonal_iff]; push Not; exact ⟨1, by simp⟩
  · obtain ⟨hS'_eq, -, -⟩ :=
      feasibleIr_update_isFeasible hX_int.isSdpPrimalFeasible hS_eq hη_pos href
    have hS'_diag : η⁻¹ • SBar = diagonal ![0, ε / 2] := by
      rw [hSBar_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      field_simp [hη_pos.ne']
    rw [hS'_eq, hS'_diag, posDef_diagonal_iff]; push Not; exact ⟨0, by simp⟩

end BoundaryCounterexample

end FeasibleIRUpdate

/-! ### 3. Algorithm 2, Quadratic Convergence, and $\mathcal{O}(\log\log(1/\tilde{\epsilon}))$ -/

section QuadraticConvergence

section TrajectoryAndBound
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Exact duality-gap scaling identity**: for any $S = C - \sum_{i \in m} y_i A_i$ and
$\eta \ne 0$, updating $X' = X + \eta^{-1} \bar{X}$ and $y' = y + \eta^{-1} \bar{y}$ satisfies
$\mathrm{tr}(X' S') = \eta^{-2} \mathrm{tr}((\eta X + \bar{X}) \bar{S})$. -/
theorem feasibleIr_update_gap_eq {A : m → Matrix n n ℝ} {C X S XBar : Matrix n n ℝ}
    {y yBar : m → ℝ} {η : ℝ} (hS : S = sdoDualSlack A C y) (hη : η ≠ 0) :
    ((X + η⁻¹ • XBar) * sdoDualSlack A C (y + η⁻¹ • yBar)).trace =
      (η⁻¹ ^ 2) * ((η • X + XBar) * sdoDualSlack A (η • S) yBar).trace := by
  rw [primal_update_eq_inv_smul hη, sdoDualSlack_ir_update hS hη, add_comm XBar (η • X),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]

/-- **Single-step quadratic gap contraction**: when $S = C - \sum_{i \in m} y_i A_i$,
$\mathrm{tr}(X S) > 0$, $\eta = 1 / \mathrm{tr}(X S)$, and the refining complementarity gap
satisfies $\mathrm{tr}((\eta X + \bar{X}) \bar{S}) \le \epsilon$, the updated complementarity gap
satisfies $\mathrm{tr}(X' S') \le \epsilon (\mathrm{tr}(X S))^2$. -/
theorem feasibleIr_quadratic_step {A : m → Matrix n n ℝ} {C X S XBar : Matrix n n ℝ}
    {y yBar : m → ℝ} {η ε : ℝ} (hS : S = sdoDualSlack A C y) (htr : 0 < (X * S).trace)
    (hη : η = 1 / (X * S).trace)
    (hgap : ((η • X + XBar) * sdoDualSlack A (η • S) yBar).trace ≤ ε) :
    ((X + η⁻¹ • XBar) * sdoDualSlack A C (y + η⁻¹ • yBar)).trace ≤ ε * (X * S).trace ^ 2 := by
  have hη_ne : η ≠ 0 := by rw [hη]; exact one_div_ne_zero htr.ne'
  have hη_inv : η⁻¹ = (X * S).trace := by rw [hη, one_div, inv_inv]
  rw [feasibleIr_update_gap_eq hS hη_ne, hη_inv, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hgap (sq_nonneg _)

/-- Single-iteration transition predicate for feasible SDO iterative refinement: stationary once
$\mathrm{tr}(X_k S_k) \le \tilde{\epsilon}$, and otherwise updating via an interior
$\epsilon$-optimal refining solution at scaling $\eta_k = 1 / \mathrm{tr}(X_k S_k)$. -/
def IsFeasibleIrStep (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (ε εTilde : ℝ)
    (Xk Xk1 : Matrix n n ℝ) (yk yk1 : m → ℝ) (Sk Sk1 : Matrix n n ℝ) : Prop :=
  ((Xk * Sk).trace ≤ εTilde → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk) ∧
  ((Xk * Sk).trace > εTilde →
    ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
      IsFeasibleRefiningInteriorEpsOptimal A Xk Sk (1 / (Xk * Sk).trace) ε XBar yBar SBar ∧
      Xk1 = Xk + (1 / (Xk * Sk).trace)⁻¹ • XBar ∧
      yk1 = yk + (1 / (Xk * Sk).trace)⁻¹ • yBar ∧
      Sk1 = sdoDualSlack A C yk1)

lemma isFeasibleIrStep_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (ε εTilde : ℝ)
    (Xk Xk1 : Matrix n n ℝ) (yk yk1 : m → ℝ) (Sk Sk1 : Matrix n n ℝ) :
    IsFeasibleIrStep A C ε εTilde Xk Xk1 yk yk1 Sk Sk1 =
      (((Xk * Sk).trace ≤ εTilde → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk) ∧
      ((Xk * Sk).trace > εTilde →
        ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          IsFeasibleRefiningInteriorEpsOptimal A Xk Sk (1 / (Xk * Sk).trace) ε XBar yBar SBar ∧
          Xk1 = Xk + (1 / (Xk * Sk).trace)⁻¹ • XBar ∧
          yk1 = yk + (1 / (Xk * Sk).trace)⁻¹ • yBar ∧
          Sk1 = sdoDualSlack A C yk1)) := by rfl

@[simp, grind =] lemma isFeasibleIrStep_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {ε εTilde : ℝ} {Xk Xk1 : Matrix n n ℝ} {yk yk1 : m → ℝ} {Sk Sk1 : Matrix n n ℝ} :
    IsFeasibleIrStep A C ε εTilde Xk Xk1 yk yk1 Sk Sk1 ↔
      ((Xk * Sk).trace ≤ εTilde → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk) ∧
      ((Xk * Sk).trace > εTilde →
        ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          IsFeasibleRefiningInteriorEpsOptimal A Xk Sk (1 / (Xk * Sk).trace) ε XBar yBar SBar ∧
          Xk1 = Xk + (1 / (Xk * Sk).trace)⁻¹ • XBar ∧
          yk1 = yk + (1 / (Xk * Sk).trace)⁻¹ • yBar ∧
          Sk1 = sdoDualSlack A C yk1) := by rfl

/-- Trajectory predicate for feasible SDO iterative refinement with tolerances
$0 < \tilde{\epsilon} < \epsilon < 1$, initialized at a strictly feasible triple
$(X_0, y_0, S_0)$ with $\mathrm{tr}(X_0 S_0) \le \epsilon$ and evolving via `IsFeasibleIrStep`. -/
def IsFeasibleIrRun (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde : ℝ)
    (X : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (S : ℕ → Matrix n n ℝ) : Prop :=
  0 < εTilde ∧ εTilde < ε ∧ ε < 1 ∧
    IsSdoPrimalInterior A b (X 0) ∧
    IsSdoDualInterior A C (y 0) (S 0) ∧
    (X 0 * S 0).trace ≤ ε ∧
    ∀ k : ℕ, IsFeasibleIrStep A C ε εTilde (X k) (X (k + 1)) (y k) (y (k + 1))
      (S k) (S (k + 1))

lemma isFeasibleIrRun_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde : ℝ)
    (X : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (S : ℕ → Matrix n n ℝ) :
    IsFeasibleIrRun A b C ε εTilde X y S =
      (0 < εTilde ∧ εTilde < ε ∧ ε < 1 ∧
        IsSdoPrimalInterior A b (X 0) ∧
        IsSdoDualInterior A C (y 0) (S 0) ∧
        (X 0 * S 0).trace ≤ ε ∧
        ∀ k : ℕ, IsFeasibleIrStep A C ε εTilde (X k) (X (k + 1)) (y k) (y (k + 1))
          (S k) (S (k + 1))) := by rfl

@[simp, grind =] lemma isFeasibleIrRun_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε εTilde : ℝ} {X : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ}
    {S : ℕ → Matrix n n ℝ} :
    IsFeasibleIrRun A b C ε εTilde X y S ↔
      0 < εTilde ∧ εTilde < ε ∧ ε < 1 ∧
        IsSdoPrimalInterior A b (X 0) ∧
        IsSdoDualInterior A C (y 0) (S 0) ∧
        (X 0 * S 0).trace ≤ ε ∧
        ∀ k : ℕ, IsFeasibleIrStep A C ε εTilde (X k) (X (k + 1)) (y k) (y (k + 1))
          (S k) (S (k + 1)) := by rfl

/-- **Interior invariance and doubly-exponential gap bound**: along every `IsFeasibleIrRun`,
$(X_k, y_k, S_k)$ remains strictly primal and dual feasible with
$\mathrm{tr}(X_k S_k) \le \max(\tilde{\epsilon}, \epsilon^{2^{k+1}-1})$, and whenever iterate $k$
is still active ($\mathrm{tr}(X_k S_k) > \tilde{\epsilon}$),
$\mathrm{tr}(X_k S_k) \le \epsilon^{2^{k+1}-1}$. -/
theorem feasibleIrRun_interior_and_gap_le {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε εTilde : ℝ} {X : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ}
    {S : ℕ → Matrix n n ℝ} (hrun : IsFeasibleIrRun A b C ε εTilde X y S) (k : ℕ) :
    IsSdoPrimalInterior A b (X k) ∧
      IsSdoDualInterior A C (y k) (S k) ∧
      (X k * S k).trace ≤ max εTilde (ε ^ (2 ^ (k + 1) - 1)) ∧
      ((X k * S k).trace > εTilde → (X k * S k).trace ≤ ε ^ (2 ^ (k + 1) - 1)) := by
  rcases isFeasibleIrRun_iff.mp hrun with ⟨hεT0, hεTε, -, hX0, hyS0, hgap0, hstep⟩
  have hε0 : 0 < ε := hεT0.trans hεTε
  have hmain : ∀ j : ℕ, IsSdoPrimalInterior A b (X j) ∧ IsSdoDualInterior A C (y j) (S j) ∧
      (X j * S j).trace ≤ max εTilde (ε ^ (2 ^ (j + 1) - 1)) := by
    intro j
    induction j with
    | zero =>
      exact ⟨hX0, hyS0, hgap0.trans (by simp)⟩
    | succ j ih =>
      rcases ih with ⟨hXj, hySj, hbj⟩
      rcases isFeasibleIrStep_iff.mp (hstep j) with ⟨hstop, hact⟩
      by_cases hle : (X j * S j).trace ≤ εTilde
      · obtain ⟨hXeq, hyeq, hSeq⟩ := hstop hle
        rw [hXeq, hyeq, hSeq]
        exact ⟨hXj, hySj, hle.trans (le_max_left _ _)⟩
      · have hgt : (X j * S j).trace > εTilde := lt_of_not_ge hle
        have htr_pos : 0 < (X j * S j).trace := hεT0.trans hgt
        have hpow_j : (X j * S j).trace ≤ ε ^ (2 ^ (j + 1) - 1) := by
          rcases le_max_iff.mp hbj with h1 | h2
          · exact absurd h1 hle
          · exact h2
        obtain ⟨XBar, yBar, SBar, href, hXeq, hyeq, hSeq⟩ := hact hgt
        have hη_pos : 0 < 1 / (X j * S j).trace := one_div_pos.mpr htr_pos
        obtain ⟨-, hX1_int, hyS1_int⟩ := feasibleIr_update_isInterior
          hXj.isSdpPrimalFeasible (isSdoDualInterior_iff.mp hySj).1 hη_pos href
        rw [← hXeq] at hX1_int
        rw [← hyeq, ← hSeq] at hyS1_int
        rcases isFeasibleRefiningInteriorEpsOptimal_iff.mp href with ⟨-, hd, hrgap⟩
        rw [(isFeasibleRefiningDualInterior_iff.mp hd).1] at hrgap
        have hq := feasibleIr_quadratic_step (isSdoDualInterior_iff.mp hySj).1 htr_pos rfl hrgap
        rw [← hXeq, ← hyeq, ← hSeq] at hq
        have hsq : (X j * S j).trace ^ 2 ≤ (ε ^ (2 ^ (j + 1) - 1)) ^ 2 :=
          pow_le_pow_left₀ htr_pos.le hpow_j 2
        have hexp_eq : 1 + (2 ^ (j + 1) - 1) * 2 = 2 ^ (j + 1 + 1) - 1 := by
          have hp : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
          have hp2 : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := by rw [pow_succ]
          omega
        have hnext : (X (j + 1) * S (j + 1)).trace ≤ ε ^ (2 ^ (j + 1 + 1) - 1) := by
          calc (X (j + 1) * S (j + 1)).trace
            _ ≤ ε * (X j * S j).trace ^ 2 := hq
            _ ≤ ε * (ε ^ (2 ^ (j + 1) - 1)) ^ 2 := mul_le_mul_of_nonneg_left hsq hε0.le
            _ = ε ^ (1 + (2 ^ (j + 1) - 1) * 2) := by
                rw [← pow_mul, mul_comm ε, ← pow_succ, add_comm _ 1]
            _ = ε ^ (2 ^ (j + 1 + 1) - 1) := by rw [hexp_eq]
        exact ⟨hX1_int, hyS1_int, hnext.trans (le_max_right _ _)⟩
  obtain ⟨hXk, hySk, hbk⟩ := hmain k
  refine ⟨hXk, hySk, hbk, fun hgt ↦ ?_⟩
  rcases le_max_iff.mp hbk with h1 | h2
  · linarith
  · exact h2

/-- Explicit doubly-logarithmic iteration bound
$\lceil \log_2(1 + \frac{\ln(1 / \tilde{\epsilon})}{\ln(1 / \epsilon)}) \rceil$ for feasible SDO
iterative refinement. -/
noncomputable def feasibleIrIterBound (ε εTilde : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 + Real.log (1 / εTilde) / Real.log (1 / ε)) / Real.log 2)

lemma feasibleIrIterBound_def (ε εTilde : ℝ) :
    feasibleIrIterBound ε εTilde =
      Nat.ceil (Real.log (1 + Real.log (1 / εTilde) / Real.log (1 / ε)) / Real.log 2) := by rfl

/-- **Doubly-logarithmic convergence of feasible SDO iterative refinement**: along any
`IsFeasibleIrRun`, for every $K \ge \mathrm{feasibleIrIterBound}(\epsilon, \tilde{\epsilon})$,
$\mathrm{tr}(X_K S_K) \le \tilde{\epsilon}$. -/
theorem feasibleIrRun_converges {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ}
    {ε εTilde : ℝ} {X : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {S : ℕ → Matrix n n ℝ}
    (hrun : IsFeasibleIrRun A b C ε εTilde X y S) {K : ℕ}
    (hK : feasibleIrIterBound ε εTilde ≤ K) :
    (X K * S K).trace ≤ εTilde := by
  rcases isFeasibleIrRun_iff.mp hrun with ⟨hεT0, hεTε, hε1, -⟩
  have hε0 : 0 < ε := hεT0.trans hεTε
  obtain ⟨-, -, hbK, -⟩ := feasibleIrRun_interior_and_gap_le hrun K
  suffices hpow_le : ε ^ (2 ^ (K + 1) - 1) ≤ εTilde by
    exact hbK.trans (max_le le_rfl hpow_le)
  have hlogε_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  have hlogεT_pos : 0 < Real.log (1 / εTilde) :=
    Real.log_pos (one_lt_one_div hεT0 (hεTε.trans hε1))
  set R : ℝ := 1 + Real.log (1 / εTilde) / Real.log (1 / ε)
  have hR_pos : 0 < R := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [feasibleIrIterBound_def] at hK
  have hceil : Real.log R / Real.log 2 ≤ (K : ℝ) := Nat.ceil_le.mp hK
  have hlog_R : Real.log R ≤ Real.log ((2 : ℝ) ^ K) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2_pos).mp hceil
  have hR_le_pow : R ≤ (2 : ℝ) ^ K :=
    (Real.log_le_log_iff hR_pos (by positivity)).mp hlog_R
  set N : ℕ := 2 ^ (K + 1) - 1
  have h1_le_pow : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ (K + 1) - 1 := by
    dsimp [N]; rw [Nat.cast_sub h1_le_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpowK_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) :=
    pow_le_pow_right₀ one_le_two (Nat.le_succ K)
  have hratio_le_N : Real.log (1 / εTilde) / Real.log (1 / ε) ≤ (N : ℝ) := by
    rw [hN_cast]; dsimp [R] at hR_le_pow; linarith
  have hlog_inv : Real.log (1 / εTilde) ≤ Real.log ((1 / ε) ^ N) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlogε_pos).mp hratio_le_N
  have hinv_le : 1 / εTilde ≤ 1 / (ε ^ N) := by
    have hp := (Real.log_le_log_iff (one_div_pos.mpr hεT0) (by positivity)).mp hlog_inv
    rwa [_root_.one_div_pow] at hp
  have hεN_pos : 0 < ε ^ N := pow_pos hε0 N
  exact (one_div_le_one_div hεT0 hεN_pos).mp hinv_le

/-- **Asymptotic $\mathcal{O}(\log\log(1 / \tilde{\epsilon}))$ iteration bound**: for every fixed
oracle precision $0 < \epsilon < 1$, `feasibleIrIterBound ε` is
$\mathcal{O}(\ln \ln (1 / \tilde{\epsilon}))$ uniformly on
$(0, \min(\epsilon^2, 1 / \exp(\exp 1))]$. -/
theorem isBigOCost_feasibleIrIterBound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsBigOCost (Set.Ioc 0 (min (ε ^ 2) (1 / Real.exp (Real.exp 1))))
      (fun εTilde ↦ (feasibleIrIterBound ε εTilde : ℝ))
      (fun εTilde ↦ Real.log (Real.log (1 / εTilde))) := by
  have hL₀_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max 0 (Real.log (2 / Real.log (1 / ε)))
  have hM_nn : 0 ≤ M := le_max_left _ _
  let c : ℝ := (M + 1) / Real.log 2 + 1
  have hc_pos : 0 < c := by positivity
  refine isBigOCost_iff.mpr ⟨c, hc_pos, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0, hx_le⟩
  have hx_le_sq : x ≤ ε ^ 2 := hx_le.trans (min_le_left _ _)
  have hx_le_ee : x ≤ 1 / Real.exp (Real.exp 1) := hx_le.trans (min_le_right _ _)
  have hx_le_ε : x ≤ ε := hx_le_sq.trans (by nlinarith)
  set u : ℝ := Real.log (1 / x)
  have hexp_le_inv : Real.exp (Real.exp 1) ≤ 1 / x := by
    rw [le_div_iff₀ hx0]
    have hmul := mul_le_mul_of_nonneg_left hx_le_ee (Real.exp_pos (Real.exp 1)).le
    rwa [mul_one_div_cancel (Real.exp_pos (Real.exp 1)).ne'] at hmul
  have he1_le_u : Real.exp 1 ≤ u := by
    have hl := Real.log_le_log (Real.exp_pos _) hexp_le_inv
    rwa [Real.log_exp] at hl
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le he1_le_u
  set g : ℝ := Real.log u
  have h1_le_g : 1 ≤ g := by
    have hl := Real.log_le_log (Real.exp_pos 1) he1_le_u
    rwa [Real.log_exp] at hl
  have hL₀_le_u : Real.log (1 / ε) ≤ u :=
    Real.log_le_log (one_div_pos.mpr hε0) (one_div_le_one_div_of_le hx0 hx_le_ε)
  have h1_le_div : 1 ≤ u / Real.log (1 / ε) := (one_le_div hL₀_pos).mpr hL₀_le_u
  have harg_pos : 0 < 1 + u / Real.log (1 / ε) := by positivity
  have harg_le : 1 + u / Real.log (1 / ε) ≤ (2 / Real.log (1 / ε)) * u := by
    have h2 : u / Real.log (1 / ε) + u / Real.log (1 / ε) = (2 / Real.log (1 / ε)) * u := by ring
    linarith
  have hlog_arg_le : Real.log (1 + u / Real.log (1 / ε)) ≤ (M + 1) * g := by
    have hmul_pos : 0 < 2 / Real.log (1 / ε) := div_pos zero_lt_two hL₀_pos
    have hl := Real.log_le_log harg_pos harg_le
    rw [Real.log_mul hmul_pos.ne' hu_pos.ne'] at hl
    have hM_le : Real.log (2 / Real.log (1 / ε)) ≤ M := le_max_right _ _
    nlinarith
  set q : ℝ := Real.log (1 + u / Real.log (1 / ε)) / Real.log 2
  have hq_nn : 0 ≤ q := div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have hceil_le : (Nat.ceil q : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one hq_nn).le
  have hq_le : q ≤ ((M + 1) / Real.log 2) * g := by
    dsimp [q]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlog_arg_le hlog2_pos.le
  rw [feasibleIrIterBound_def, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (zero_le_one.trans h1_le_g)]
  change (Nat.ceil q : ℝ) ≤ c * g
  dsimp [c]
  nlinarith

end TrajectoryAndBound

end QuadraticConvergence

end Papers.arxiv_2312_11253
