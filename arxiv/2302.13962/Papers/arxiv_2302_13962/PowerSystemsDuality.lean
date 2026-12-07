module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v2, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.PowerSystemsModel

/-!
# Power Systems Third-Level Duality, Lemma 1, and Single-Level Formulations (Section 3)

This module formalizes the Section 3 (`powersystems_theory.tex`) third-level primal LP (16) and dual
LP (17), complementary slackness, Lemma 1 (`Lemma: betabounds_powerflow`) dual multiplier bounds
and penalized LP duality (18)–(20), Remark 1, and the McCormick-relaxed second-level LP (23) and
single-level LP (21) / MIP (24) predicates.

## Main declarations

- `Papers.arxiv_2302_13962.IsPowerThirdLevelPrimalFeasible`,
  `Papers.arxiv_2302_13962.IsPowerThirdLevelDualFeasible`,
  `Papers.arxiv_2302_13962.powerThirdLevelDualObj`,
  `Papers.arxiv_2302_13962.IsPowerThirdLevelDualOptimal`,
  `Papers.arxiv_2302_13962.powerThirdLevel_weak_duality`,
  `Papers.arxiv_2302_13962.powerThirdLevel_complementary_slackness`,
  `Papers.arxiv_2302_13962.isPowerThirdLevelPrimalFeasible_iff_general`: third-level primal LP
  (16) and dual LP (17) (`powersystems_theory.tex:114-129`), weak duality, zero-gap complementary
  slackness, and equivalence with Section 2 general third-level LPs.
- `Papers.arxiv_2302_13962.powerBetaLowerBound`, `Papers.arxiv_2302_13962.powerBetaUpperBound`,
  `Papers.arxiv_2302_13962.psl_sub_min_le_powerBetaUpperBound`,
  `Papers.arxiv_2302_13962.powerBetaUpperBound_eq_of_le`,
  `Papers.arxiv_2302_13962.powerBetaLowerBound_le_powerBetaUpperBound`,
  `Papers.arxiv_2302_13962.remark_powerBetaBounds_eq`,
  `Papers.arxiv_2302_13962.IsPenalizedPowerPrimalFeasible`,
  `Papers.arxiv_2302_13962.penalizedPowerPrimalObj`,
  `Papers.arxiv_2302_13962.IsPenalizedPowerDualFeasible`,
  `Papers.arxiv_2302_13962.IsTwoSidedBoundedPowerDualFeasible`,
  `Papers.arxiv_2302_13962.penalizedPowerPrimal_weak_duality`,
  `Papers.arxiv_2302_13962.isPenalizedPowerDualFeasible_empty_of_ray`,
  `Papers.arxiv_2302_13962.penalizedPowerPrimalObj_ray_shift`,
  `Papers.arxiv_2302_13962.rootBus_ray_shift_preserves_feasibility`,
  `Papers.arxiv_2302_13962.lemma_betabounds_powerflow`: Lemma 1 (`Lemma: betabounds_powerflow`),
  penalized LP (18)–(20) duality and ray infeasibility, Remark 1, and root-bus recession-ray
  preservation (`powersystems_theory.tex:135-188`).
- `Papers.arxiv_2302_13962.IsPowerSecondLevelMcCormickPrimalFeasible`,
  `Papers.arxiv_2302_13962.powerSecondLevelMcCormickPrimalObj`,
  `Papers.arxiv_2302_13962.exists_isPowerSecondLevelMcCormickPrimalFeasible`,
  `Papers.arxiv_2302_13962.IsPowerSingleLevelLPFeasible`,
  `Papers.arxiv_2302_13962.powerSingleLevelObj`,
  `Papers.arxiv_2302_13962.IsPowerSingleLevelMIPFeasible`: Section 3 McCormick-relaxed
  second-level LP (23) and single-level LP (21) / MIP (24) predicates
  (`powersystems_theory.tex:191-275`).
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

/-! ### 1. Third-Level Primal LP (16), Dual LP (17), Lemma 1, and Remark 1 -/

section PowerThirdLevelDuality

variable {B L N_G N_DG N_S T m Y' : Type*}

/-- Primal feasibility for the power-system third-level LP (`Prob: third_level_primal`, Eq. (16),
`powersystems_theory.tex:114-120`) with block matrix $A = \begin{bmatrix} A' & a_{DG} \end{bmatrix}$
and upper bound $-P_{DG_i}^t \geq -P_{DG_i, \max}^t$. -/
def IsPowerThirdLevelPrimalFeasible [Fintype Y'] [Fintype N_DG] [Fintype T]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (b : m → ℝ)
    (PdgMax : N_DG × T → ℝ) (y' : Y' → ℝ) (Pdg : N_DG × T → ℝ) : Prop :=
  (∀ r : m, b r ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) r) ∧ ∀ it : N_DG × T, -PdgMax it ≤ -Pdg it

lemma isPowerThirdLevelPrimalFeasible_iff [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ}
    {PdgMax : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ} :
    IsPowerThirdLevelPrimalFeasible A' aDG b PdgMax y' Pdg ↔
      (∀ r : m, b r ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) r) ∧
        ∀ it : N_DG × T, -PdgMax it ≤ -Pdg it := by rfl

/-- Dual feasibility for the power-system third-level LP (`Prob: third_level_dual`, Eq. (17),
`powersystems_theory.tex:122-129`): $(A')^\top \alpha = c$,
$a_{DG_{i, t}}^\top \alpha - \beta_{DG_{i, t}} = 0$, and $\alpha, \beta_{DG} \geq 0$. -/
def IsPowerThirdLevelDualFeasible [Fintype m]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (c : Y' → ℝ)
    (α : m → ℝ) (βDG : N_DG × T → ℝ) : Prop :=
  (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
    (∀ r : m, 0 ≤ α r) ∧ ∀ it : N_DG × T, 0 ≤ βDG it

lemma isPowerThirdLevelDualFeasible_iff [Fintype m]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {c : Y' → ℝ}
    {α : m → ℝ} {βDG : N_DG × T → ℝ} :
    IsPowerThirdLevelDualFeasible A' aDG c α βDG ↔
      (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
        (∀ r : m, 0 ≤ α r) ∧ ∀ it : N_DG × T, 0 ≤ βDG it := by rfl

/-- Objective function $b^\top \alpha - \sum_{i \in \mathcal{N}_{DG}, t \in T}
P_{DG_i, \max}^t \beta_{DG_i, t}$ of the power-system third-level dual LP (17)
(`powersystems_theory.tex:124`). -/
def powerThirdLevelDualObj [Fintype m] [Fintype N_DG] [Fintype T]
    (b : m → ℝ) (PdgMax : N_DG × T → ℝ) (α : m → ℝ) (βDG : N_DG × T → ℝ) : ℝ :=
  b ⬝ᵥ α - ∑ it : N_DG × T, PdgMax it * βDG it

lemma powerThirdLevelDualObj_apply [Fintype m] [Fintype N_DG] [Fintype T]
    (b : m → ℝ) (PdgMax : N_DG × T → ℝ) (α : m → ℝ) (βDG : N_DG × T → ℝ) :
    powerThirdLevelDualObj b PdgMax α βDG =
      b ⬝ᵥ α - ∑ it : N_DG × T, PdgMax it * βDG it := by rfl

/-- Dual optimality for the power-system third-level dual LP (17)
(`Prob: third_level_dual`, `powersystems_theory.tex:122-129,135`). -/
def IsPowerThirdLevelDualOptimal [Fintype m] [Fintype N_DG] [Fintype T]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (b : m → ℝ) (c : Y' → ℝ)
    (PdgMax : N_DG × T → ℝ) (α : m → ℝ) (βDG : N_DG × T → ℝ) : Prop :=
  IsPowerThirdLevelDualFeasible A' aDG c α βDG ∧
    ∀ (α' : m → ℝ) (βDG' : N_DG × T → ℝ),
      IsPowerThirdLevelDualFeasible A' aDG c α' βDG' →
        powerThirdLevelDualObj b PdgMax α' βDG' ≤ powerThirdLevelDualObj b PdgMax α βDG

/-- Weak duality between the power-system third-level primal LP (16) and third-level dual LP (17)
(`powersystems_theory.tex:114-129`). -/
theorem powerThirdLevel_weak_duality [Fintype m] [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {PdgMax : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ}
    {α : m → ℝ} {βDG : N_DG × T → ℝ}
    (hy : IsPowerThirdLevelPrimalFeasible A' aDG b PdgMax y' Pdg)
    (hαβ : IsPowerThirdLevelDualFeasible A' aDG c α βDG) :
    powerThirdLevelDualObj b PdgMax α βDG ≤ c ⬝ᵥ y' := by
  rcases hy with ⟨hAy, hPdg⟩
  rcases hαβ with ⟨hc, haDG, hα, hβ⟩
  have h1 : b ⬝ᵥ α ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α :=
     Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hAy r) (hα r)
  have h2 : (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α = c ⬝ᵥ y' + Pdg ⬝ᵥ βDG := by
    have hβeq : aDGᵀ *ᵥ α = βDG := funext fun it ↦ sub_eq_zero.mp (haDG it)
    calc
      (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α = (A' *ᵥ y') ⬝ᵥ α + (aDG *ᵥ Pdg) ⬝ᵥ α := add_dotProduct _ _ _
      _ = y' ⬝ᵥ ((A')ᵀ *ᵥ α) + Pdg ⬝ᵥ (aDGᵀ *ᵥ α) := by
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
      _ = c ⬝ᵥ y' + Pdg ⬝ᵥ βDG := by rw [hc, hβeq, dotProduct_comm y' c]
  have h3 : Pdg ⬝ᵥ βDG ≤ ∑ it : N_DG × T, PdgMax it * βDG it :=
    Finset.sum_le_sum fun it _ ↦ mul_le_mul_of_nonneg_right (by linarith [hPdg it]) (hβ it)
  rw [powerThirdLevelDualObj_apply]
  linarith

/-- Zero-gap complementary slackness for the power-system third-level primal LP (16) and dual LP
(17): whenever `(y', Pdg)` is primal feasible in (16), `(α, βDG)` is dual feasible in (17), and
`c ⬝ᵥ y' ≤ powerThirdLevelDualObj b PdgMax α βDG` (so equality holds by weak duality), every row
`r : m` satisfies $\alpha_r ((A' y' + a_{DG} P_{DG})_r - b_r) = 0$ and every
$it \in \mathcal{N}_{DG} \times T$ satisfies $\beta_{DG, it} (P_{DG, \max, it} - P_{DG, it}) = 0$.
-/
theorem powerThirdLevel_complementary_slackness
    [Fintype m] [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {PdgMax : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ}
    {α : m → ℝ} {βDG : N_DG × T → ℝ}
    (hy : IsPowerThirdLevelPrimalFeasible A' aDG b PdgMax y' Pdg)
    (hαβ : IsPowerThirdLevelDualFeasible A' aDG c α βDG)
    (hGap : c ⬝ᵥ y' ≤ powerThirdLevelDualObj b PdgMax α βDG) :
    (∀ r : m, α r * ((A' *ᵥ y' + aDG *ᵥ Pdg) r - b r) = 0) ∧
      ∀ it : N_DG × T, βDG it * (PdgMax it - Pdg it) = 0 := by
  rcases hy with ⟨hAy, hPdg⟩
  rcases hαβ with ⟨hc, haDG, hα, hβ⟩
  have hβeq : aDGᵀ *ᵥ α = βDG := funext fun it ↦ sub_eq_zero.mp (haDG it)
  have hAdj : (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α = c ⬝ᵥ y' + Pdg ⬝ᵥ βDG := by
    calc
      (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α = (A' *ᵥ y') ⬝ᵥ α + (aDG *ᵥ Pdg) ⬝ᵥ α := add_dotProduct _ _ _
      _ = y' ⬝ᵥ ((A')ᵀ *ᵥ α) + Pdg ⬝ᵥ (aDGᵀ *ᵥ α) := by
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
      _ = c ⬝ᵥ y' + Pdg ⬝ᵥ βDG := by rw [hc, hβeq, dotProduct_comm y' c]
  have hRowSum : (∑ r : m, α r * ((A' *ᵥ y' + aDG *ᵥ Pdg) r - b r)) =
      (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α - b ⬝ᵥ α := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hColSum : (∑ it : N_DG × T, βDG it * (PdgMax it - Pdg it)) =
      (∑ it : N_DG × T, PdgMax it * βDG it) - Pdg ⬝ᵥ βDG := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun it _ ↦ by ring
  have hSumNonneg₁ : ∀ r ∈ (Finset.univ : Finset m),
      0 ≤ α r * ((A' *ᵥ y' + aDG *ᵥ Pdg) r - b r) :=
    fun r _ ↦ mul_nonneg (hα r) (sub_nonneg.mpr (hAy r))
  have hSumNonneg₂ : ∀ it ∈ (Finset.univ : Finset (N_DG × T)),
      0 ≤ βDG it * (PdgMax it - Pdg it) :=
    fun it _ ↦ mul_nonneg (hβ it) (by linarith [hPdg it])
  have hNonneg₁ : 0 ≤ ∑ r : m, α r * ((A' *ᵥ y' + aDG *ᵥ Pdg) r - b r) :=
    Finset.sum_nonneg hSumNonneg₁
  have hNonneg₂ : 0 ≤ ∑ it : N_DG × T, βDG it * (PdgMax it - Pdg it) :=
    Finset.sum_nonneg hSumNonneg₂
  have hZero₁ : (∑ r : m, α r * ((A' *ᵥ y' + aDG *ᵥ Pdg) r - b r)) = 0 := by
    rw [powerThirdLevelDualObj_apply] at hGap
    linarith [hAdj, hRowSum, hColSum, hGap, hNonneg₁, hNonneg₂]
  have hZero₂ : (∑ it : N_DG × T, βDG it * (PdgMax it - Pdg it)) = 0 := by
    rw [powerThirdLevelDualObj_apply] at hGap
    linarith [hAdj, hRowSum, hColSum, hGap, hNonneg₁, hNonneg₂]
  exact ⟨fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg hSumNonneg₁).mp hZero₁ r (Finset.mem_univ r),
    fun it ↦ (Finset.sum_eq_zero_iff_of_nonneg hSumNonneg₂).mp hZero₂ it (Finset.mem_univ it)⟩

/-- Lower bound $\beta_{i, t}^- \coloneqq p_{sl}^t - f_i^+$ on the third-level dual multiplier
$\beta_{DG_i, t}$ from Lemma 1 (`Lemma: betabounds_powerflow`, `powersystems_theory.tex:136`). -/
def powerBetaLowerBound (psl : T → ℝ) (fPlus : N_DG → ℝ) (i : N_DG) (t : T) : ℝ :=
  psl t - fPlus i

lemma powerBetaLowerBound_apply (psl : T → ℝ) (fPlus : N_DG → ℝ) (i : N_DG) (t : T) :
    powerBetaLowerBound psl fPlus i t = psl t - fPlus i := by rfl

/-- Upper bound $\beta_{i, t}^+ \coloneqq \max(\{p_{sl}^t\} \cup \{r_g^{+, t}, r_g^{-, t} :
g \in \mathcal{N}_G\}) - \min\{f_i^+, f_i^-\}$ on the third-level dual multiplier $\beta_{DG_i, t}$
from Lemma 1 (`Lemma: betabounds_powerflow`, `powersystems_theory.tex:136,149`). Indexing
$r^+, r^-$ over $\mathcal{N}_G$ via `Option N_G` supports arbitrary generator sets including
$\mathcal{N}_G = \emptyset$ and $\mathcal{N}_G \neq \mathcal{N}_{DG}$. -/
def powerBetaUpperBound [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (i : N_DG) (t : T) : ℝ :=
  (Finset.univ : Finset (Option N_G)).sup' Finset.univ_nonempty
    (fun o ↦ match o with | none => psl t | some g => max (rPlus g t) (rMinus g t)) -
    min (fPlus i) (fMinus i)

lemma powerBetaUpperBound_apply [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (i : N_DG) (t : T) :
    powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t =
      (Finset.univ : Finset (Option N_G)).sup' Finset.univ_nonempty
        (fun o ↦ match o with | none => psl t | some g => max (rPlus g t) (rMinus g t)) -
        min (fPlus i) (fMinus i) := by rfl

/-- The intra-day market component $p_{sl}^t - \min\{f_i^+, f_i^-\}$ never exceeds
`powerBetaUpperBound`. -/
theorem psl_sub_min_le_powerBetaUpperBound [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (i : N_DG) (t : T) :
    psl t - min (fPlus i) (fMinus i) ≤
      powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t := by
  rw [powerBetaUpperBound_apply]
  refine sub_le_sub_right ?_ _
  exact Finset.le_sup' (fun o : Option N_G ↦
    match o with | none => psl t | some g => max (rPlus g t) (rMinus g t)) (Finset.mem_univ none)

/-- Each conventional upward-regulation component $r_g^{+, t} - \min\{f_i^+, f_i^-\}$ never
exceeds `powerBetaUpperBound`. -/
theorem rPlus_sub_min_le_powerBetaUpperBound [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (g : N_G) (i : N_DG) (t : T) :
    rPlus g t - min (fPlus i) (fMinus i) ≤
      powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t := by
  rw [powerBetaUpperBound_apply]
  refine sub_le_sub_right ?_ _
  exact le_trans (le_max_left _ _) (Finset.le_sup' (fun o : Option N_G ↦
    match o with | none => psl t | some g' => max (rPlus g' t) (rMinus g' t))
    (Finset.mem_univ (some g)))

/-- Each conventional downward-regulation component $r_g^{-, t} - \min\{f_i^+, f_i^-\}$ never
exceeds `powerBetaUpperBound`. -/
theorem rMinus_sub_min_le_powerBetaUpperBound [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (g : N_G) (i : N_DG) (t : T) :
    rMinus g t - min (fPlus i) (fMinus i) ≤
      powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t := by
  rw [powerBetaUpperBound_apply]
  refine sub_le_sub_right ?_ _
  exact le_trans (le_max_right _ _) (Finset.le_sup' (fun o : Option N_G ↦
    match o with | none => psl t | some g' => max (rPlus g' t) (rMinus g' t))
    (Finset.mem_univ (some g)))

/-- When every conventional generator satisfies $r_g^{+, t} \leq p_{sl}^t$ and
$r_g^{-, t} \leq p_{sl}^t$, `powerBetaUpperBound` collapses to
$p_{sl}^t - \min\{f_i^+, f_i^-\}$. -/
theorem powerBetaUpperBound_eq_of_le [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (i : N_DG) (t : T) (hrPlus : ∀ g : N_G, rPlus g t ≤ psl t)
    (hrMinus : ∀ g : N_G, rMinus g t ≤ psl t) :
    powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t =
      psl t - min (fPlus i) (fMinus i) := by
  rw [powerBetaUpperBound_apply]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun o _ ↦ ?_
    cases o with
    | none => exact le_rfl
    | some g => exact max_le (hrPlus g) (hrMinus g)
  · exact Finset.le_sup' (fun o : Option N_G ↦
      match o with | none => psl t | some g => max (rPlus g t) (rMinus g t)) (Finset.mem_univ none)

/-- The lower bound $p_{sl}^t - f_i^+$ in Lemma 1 never exceeds the upper bound
$\beta_{i, t}^+$ (`powersystems_theory.tex:136`). -/
theorem powerBetaLowerBound_le_powerBetaUpperBound [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ) (i : N_DG) (t : T) :
    powerBetaLowerBound psl fPlus i t ≤
      powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t := by
  rw [powerBetaLowerBound_apply]
  exact le_trans (sub_le_sub_left (min_le_left _ _) _)
    (psl_sub_min_le_powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t)

/-- **Remark 1** (`powersystems_theory.tex:185-188`): when $r_g^{+, t} \leq p_{sl}^t$ and
$r_g^{-, t} \leq p_{sl}^t$ for all $g \in \mathcal{N}_G$, and $f_i^+ \leq f_i^-$, the lower and
upper bounds in Lemma 1 coincide and equal $p_{sl}^t - f_i^+$, forcing any $\beta_{DG_i, t}^*$
between them to satisfy $\beta_{DG_i, t}^* = p_{sl}^t - f_i^+$. -/
theorem remark_powerBetaBounds_eq [Fintype N_G]
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ) (i : N_DG) (t : T)
    (hrPlus : ∀ g : N_G, rPlus g t ≤ psl t) (hrMinus : ∀ g : N_G, rMinus g t ≤ psl t)
    (hf : fPlus i ≤ fMinus i) :
    powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t =
      powerBetaLowerBound psl fPlus i t ∧
    ∀ βStar : ℝ,
      powerBetaLowerBound psl fPlus i t ≤ βStar →
      βStar ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t →
      βStar = psl t - fPlus i := by
  have hEq : powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t =
      powerBetaLowerBound psl fPlus i t := by
    rw [powerBetaUpperBound_eq_of_le rPlus rMinus psl fPlus fMinus i t hrPlus hrMinus,
      powerBetaLowerBound_apply, min_eq_left hf]
  refine ⟨hEq, fun βStar hlo hhi ↦ ?_⟩
  rw [hEq, powerBetaLowerBound_apply] at hhi
  rw [powerBetaLowerBound_apply] at hlo
  linarith

/-- Feasibility predicate for the penalized third-level primal LP (18)
(`Prob: penalized_third_level_primal`, `powersystems_theory.tex:141-148`). -/
def IsPenalizedPowerPrimalFeasible [Fintype Y'] [Fintype N_DG] [Fintype T]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (b : m → ℝ)
    (PdgMax : N_DG × T → ℝ) (y' : Y' → ℝ) (Pdg lamPen : N_DG × T → ℝ) : Prop :=
  (∀ r : m, b r ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) r) ∧
    (∀ it : N_DG × T, -PdgMax it ≤ -Pdg it + lamPen it) ∧
    ∀ it : N_DG × T, 0 ≤ lamPen it

lemma isPenalizedPowerPrimalFeasible_iff [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ}
    {PdgMax : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg lamPen : N_DG × T → ℝ} :
    IsPenalizedPowerPrimalFeasible A' aDG b PdgMax y' Pdg lamPen ↔
      (∀ r : m, b r ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) r) ∧
        (∀ it : N_DG × T, -PdgMax it ≤ -Pdg it + lamPen it) ∧
        ∀ it : N_DG × T, 0 ≤ lamPen it := by rfl

/-- Objective function $c^\top y + \sum_{i, t} \beta_{i, t}^+ \lambda_{i, t}$ of the penalized
third-level primal LP (18) (`powersystems_theory.tex:143`). -/
def penalizedPowerPrimalObj [Fintype Y'] [Fintype N_DG] [Fintype T]
    (c : Y' → ℝ) (βPlus : N_DG × T → ℝ) (y' : Y' → ℝ) (lamPen : N_DG × T → ℝ) : ℝ :=
  c ⬝ᵥ y' + ∑ it : N_DG × T, βPlus it * lamPen it

lemma penalizedPowerPrimalObj_apply [Fintype Y'] [Fintype N_DG] [Fintype T]
    (c : Y' → ℝ) (βPlus : N_DG × T → ℝ) (y' : Y' → ℝ) (lamPen : N_DG × T → ℝ) :
    penalizedPowerPrimalObj c βPlus y' lamPen =
      c ⬝ᵥ y' + ∑ it : N_DG × T, βPlus it * lamPen it := by rfl

/-- Feasibility predicate for the penalized third-level dual LP (19)
(`Prob: penalized_third_level_problem_dual`, `powersystems_theory.tex:152-160`). -/
def IsPenalizedPowerDualFeasible [Fintype m]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (c : Y' → ℝ)
    (βPlus : N_DG × T → ℝ) (α : m → ℝ) (βDG γ : N_DG × T → ℝ) : Prop :=
  (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
    (∀ it : N_DG × T, βDG it + γ it = βPlus it) ∧ (∀ r : m, 0 ≤ α r) ∧
    (∀ it : N_DG × T, 0 ≤ βDG it) ∧ ∀ it : N_DG × T, 0 ≤ γ it

lemma isPenalizedPowerDualFeasible_iff [Fintype m]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {c : Y' → ℝ}
    {βPlus : N_DG × T → ℝ} {α : m → ℝ} {βDG γ : N_DG × T → ℝ} :
    IsPenalizedPowerDualFeasible A' aDG c βPlus α βDG γ ↔
      (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
        (∀ it : N_DG × T, βDG it + γ it = βPlus it) ∧ (∀ r : m, 0 ≤ α r) ∧
        (∀ it : N_DG × T, 0 ≤ βDG it) ∧ ∀ it : N_DG × T, 0 ≤ γ it := by rfl

/-- Feasibility predicate for the two-sided bounded third-level dual LP (20)
(`powersystems_theory.tex:172-181`). -/
def IsTwoSidedBoundedPowerDualFeasible [Fintype m]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (c : Y' → ℝ)
    (βMinus βPlus : N_DG × T → ℝ) (α : m → ℝ) (βDG γ δ : N_DG × T → ℝ) : Prop :=
  (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
    (∀ it : N_DG × T, βDG it + γ it = βPlus it) ∧
    (∀ it : N_DG × T, βDG it - δ it = βMinus it) ∧ (∀ r : m, 0 ≤ α r) ∧
    (∀ it : N_DG × T, 0 ≤ βDG it) ∧ (∀ it : N_DG × T, 0 ≤ γ it) ∧ ∀ it : N_DG × T, 0 ≤ δ it

lemma isTwoSidedBoundedPowerDualFeasible_iff [Fintype m]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {c : Y' → ℝ}
    {βMinus βPlus : N_DG × T → ℝ} {α : m → ℝ} {βDG γ δ : N_DG × T → ℝ} :
    IsTwoSidedBoundedPowerDualFeasible A' aDG c βMinus βPlus α βDG γ δ ↔
      (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
        (∀ it : N_DG × T, βDG it + γ it = βPlus it) ∧
        (∀ it : N_DG × T, βDG it - δ it = βMinus it) ∧ (∀ r : m, 0 ≤ α r) ∧
        (∀ it : N_DG × T, 0 ≤ βDG it) ∧ (∀ it : N_DG × T, 0 ≤ γ it) ∧
        ∀ it : N_DG × T, 0 ≤ δ it := by rfl

/-- Any feasible solution `(y', Pdg)` of the third-level primal LP (16) lifts with zero penalty
$\lambda = 0$ to a feasible solution of the penalized third-level primal LP (18). -/
theorem IsPowerThirdLevelPrimalFeasible.to_penalized [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ}
    {PdgMax : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ}
    (h : IsPowerThirdLevelPrimalFeasible A' aDG b PdgMax y' Pdg) :
    IsPenalizedPowerPrimalFeasible A' aDG b PdgMax y' Pdg 0 :=
  ⟨h.1, fun it ↦ by simpa only [Pi.zero_apply, add_zero] using h.2 it, fun _ ↦ le_rfl⟩

/-- Weak duality between the penalized third-level primal LP (18)
(`Prob: penalized_third_level_primal`, `powersystems_theory.tex:141-148`) and the penalized
third-level dual LP (19) (`Prob: penalized_third_level_problem_dual`,
`powersystems_theory.tex:152-160`). -/
theorem penalizedPowerPrimal_weak_duality [Fintype m] [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {PdgMax βPlus : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg lamPen : N_DG × T → ℝ}
    {α : m → ℝ} {βDG γ : N_DG × T → ℝ}
    (hy : IsPenalizedPowerPrimalFeasible A' aDG b PdgMax y' Pdg lamPen)
    (hαβ : IsPenalizedPowerDualFeasible A' aDG c βPlus α βDG γ) :
    powerThirdLevelDualObj b PdgMax α βDG ≤ penalizedPowerPrimalObj c βPlus y' lamPen := by
  rcases hy with ⟨hAy, hPdg, hLam⟩
  rcases hαβ with ⟨hc, haDG, hγeq, hα, hβ, hγ⟩
  have h1 : b ⬝ᵥ α ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hAy r) (hα r)
  have h2 : (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α = c ⬝ᵥ y' + Pdg ⬝ᵥ βDG := by
    have hβeq : aDGᵀ *ᵥ α = βDG := funext fun it ↦ sub_eq_zero.mp (haDG it)
    calc
      (A' *ᵥ y' + aDG *ᵥ Pdg) ⬝ᵥ α = (A' *ᵥ y') ⬝ᵥ α + (aDG *ᵥ Pdg) ⬝ᵥ α := add_dotProduct _ _ _
      _ = y' ⬝ᵥ ((A')ᵀ *ᵥ α) + Pdg ⬝ᵥ (aDGᵀ *ᵥ α) := by
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
      _ = c ⬝ᵥ y' + Pdg ⬝ᵥ βDG := by rw [hc, hβeq, dotProduct_comm y' c]
  have h3 : Pdg ⬝ᵥ βDG ≤ ∑ it : N_DG × T, PdgMax it * βDG it +
      ∑ it : N_DG × T, βPlus it * lamPen it := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun it _ ↦ ?_
    have hPdgLe : Pdg it ≤ PdgMax it + lamPen it := by linarith [hPdg it]
    have hBetaLe : βDG it ≤ βPlus it := by linarith [hγeq it, hγ it]
    calc
      Pdg it * βDG it ≤ (PdgMax it + lamPen it) * βDG it :=
        mul_le_mul_of_nonneg_right hPdgLe (hβ it)
      _ = PdgMax it * βDG it + βDG it * lamPen it := by ring
      _ ≤ PdgMax it * βDG it + βPlus it * lamPen it :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hBetaLe (hLam it))
  rw [powerThirdLevelDualObj_apply, penalizedPowerPrimalObj_apply]
  linarith

/-- Scaling a nonnegative recession ray $(d', d_{DG})$ by $\mu \geq 0$ from any penalized primal
feasible point $(y', P_{DG}, \lambda)$ preserves `IsPenalizedPowerPrimalFeasible` (18) and shifts
`penalizedPowerPrimalObj` by $\mu (c^\top d' + \sum_{i, t} \beta_{i, t}^+ d_{DG, i, t})$
(`powersystems_theory.tex:166-170`). -/
theorem isPenalizedPowerPrimalFeasible_ray_shift
    [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {PdgMax βPlus : N_DG × T → ℝ} {y' d' : Y' → ℝ} {Pdg lamPen dPdg : N_DG × T → ℝ} {μ : ℝ}
    (hFeas : IsPenalizedPowerPrimalFeasible A' aDG b PdgMax y' Pdg lamPen)
    (hRay : ∀ r : m, 0 ≤ (A' *ᵥ d' + aDG *ᵥ dPdg) r)
    (hdPdg : ∀ it : N_DG × T, 0 ≤ dPdg it) (hμ : 0 ≤ μ) :
    IsPenalizedPowerPrimalFeasible A' aDG b PdgMax (y' + μ • d') (Pdg + μ • dPdg)
        (lamPen + μ • dPdg) ∧
      penalizedPowerPrimalObj c βPlus (y' + μ • d') (lamPen + μ • dPdg) =
        penalizedPowerPrimalObj c βPlus y' lamPen +
          μ * (c ⬝ᵥ d' + ∑ it : N_DG × T, βPlus it * dPdg it) := by
  rcases hFeas with ⟨hAy, hPdg, hLam⟩
  refine ⟨⟨fun r ↦ ?_, fun it ↦ ?_, fun it ↦ ?_⟩, ?_⟩
  · have hAdd : (A' *ᵥ (y' + μ • d') + aDG *ᵥ (Pdg + μ • dPdg)) r =
        (A' *ᵥ y' + aDG *ᵥ Pdg) r + μ * (A' *ᵥ d' + aDG *ᵥ dPdg) r := by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hAdd]
    linarith [hAy r, mul_nonneg hμ (hRay r)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hPdg it]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (hLam it) (mul_nonneg hμ (hdPdg it))
  · simp only [penalizedPowerPrimalObj_apply, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, mul_add, Finset.sum_add_distrib]
    have hMul : (∑ it : N_DG × T, βPlus it * (μ * dPdg it)) =
        μ * ∑ it : N_DG × T, βPlus it * dPdg it := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hMul]
    ring

/-- If a nonnegative recession ray $(d', d_{DG})$ satisfies $A' d' + a_{DG} d_{DG} \geq 0$,
$d_{DG} \geq 0$, and $c^\top d' + \sum_{i, t} \beta_{i, t}^+ d_{DG, i, t} < 0$, then Eq. (19)
(`IsPenalizedPowerDualFeasible`) has no feasible solution, proved via
`IsPenalizedPowerPrimalFeasible`, `penalizedPowerPrimalObj`, and
`penalizedPowerPrimal_weak_duality` (`powersystems_theory.tex:165-171`). -/
theorem isPenalizedPowerDualFeasible_empty_of_nonneg_ray
    [Fintype m] [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {c : Y' → ℝ}
    {βPlus : N_DG × T → ℝ} {d' : Y' → ℝ} {dPdg : N_DG × T → ℝ}
    (hRay : ∀ r : m, 0 ≤ (A' *ᵥ d' + aDG *ᵥ dPdg) r)
    (hdPdg : ∀ it : N_DG × T, 0 ≤ dPdg it)
    (hcRay : c ⬝ᵥ d' + ∑ it : N_DG × T, βPlus it * dPdg it < 0)
    {α : m → ℝ} {βDG γ : N_DG × T → ℝ} :
    ¬ IsPenalizedPowerDualFeasible A' aDG c βPlus α βDG γ := by
  intro hDual
  have hPrimal : IsPenalizedPowerPrimalFeasible A' aDG (0 : m → ℝ) (0 : N_DG × T → ℝ)
      d' dPdg dPdg :=
    ⟨hRay, fun _ ↦ by simp only [Pi.zero_apply, neg_zero, neg_add_cancel, le_refl], hdPdg⟩
  have hWeak := penalizedPowerPrimal_weak_duality hPrimal hDual
  have hDualZero : powerThirdLevelDualObj (0 : m → ℝ) (0 : N_DG × T → ℝ) α βDG = 0 := by
    rw [powerThirdLevelDualObj_apply]
    simp only [zero_dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [hDualZero, penalizedPowerPrimalObj_apply] at hWeak
  linarith

/-- Single-coordinate ray infeasibility matching `powersystems_theory.tex:165-171`: if a
recession ray $(d', d_{DG})$ supported at $it_0 = (k, t')$ satisfies
$A' d' + a_{DG} d_{DG} \geq 0$, $0 \leq d_{DG}(it_0)$, and
$c^\top d' + \beta_{it_0}^+ d_{DG}(it_0) < 0$, then Eq. (19) (`IsPenalizedPowerDualFeasible`) has no
feasible solution, proved via `IsPenalizedPowerPrimalFeasible` and `penalizedPowerPrimalObj`. -/
theorem isPenalizedPowerDualFeasible_empty_of_ray
    [Fintype m] [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {c : Y' → ℝ}
    {βPlus : N_DG × T → ℝ} {d' : Y' → ℝ} {dPdg : N_DG × T → ℝ} {it0 : N_DG × T}
    (hRay : ∀ r : m, 0 ≤ (A' *ᵥ d' + aDG *ᵥ dPdg) r)
    (hdPdg0 : 0 ≤ dPdg it0)
    (hSupp : ∀ it : N_DG × T, it ≠ it0 → dPdg it = 0)
    (hcRay : c ⬝ᵥ d' + βPlus it0 * dPdg it0 < 0)
    {α : m → ℝ} {βDG γ : N_DG × T → ℝ} :
    ¬ IsPenalizedPowerDualFeasible A' aDG c βPlus α βDG γ := by
  have hdPdg : ∀ it : N_DG × T, 0 ≤ dPdg it := fun it ↦ by
    by_cases hit : it = it0
    · subst hit; exact hdPdg0
    · rw [hSupp it hit]
  have hSum : (∑ it : N_DG × T, βPlus it * dPdg it) = βPlus it0 * dPdg it0 := by
    rw [Finset.sum_eq_single it0]
    · intro it _ hne
      rw [hSupp it hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ it0) hmem
  exact isPenalizedPowerDualFeasible_empty_of_nonneg_ray hRay hdPdg (by rwa [hSum])

/-- Exact ray-perturbation formula from the proof of Lemma 1 (`powersystems_theory.tex:166-170`):
shifting $P_{DG_k}^{+, t'} \mapsto P_{DG_k}^{+, t'} + \mu$,
$\lambda_{k, t'} \mapsto \lambda_{k, t'} + \mu$, and
$P_{sl}^{t'} \mapsto P_{sl}^{t'} - \mu$ changes the penalized intra-day objective by
$(\beta_{k, t'}^+ - (p_{sl}^{t'} - f_k^+)) \mu$. -/
theorem penalizedPowerPrimalObj_ray_shift
    [Fintype N_G] [Fintype N_DG] [Fintype T] [DecidableEq N_DG] [DecidableEq T]
    (rPlus rMinus : N_G → T → ℝ) (psl Pfl : T → ℝ) (fPlus fMinus : N_DG → ℝ)
    (βPlus : N_DG → T → ℝ) (PGplus PGminus : N_G → T → ℝ) (Psl : T → ℝ)
    (PdgPlus PdgMinus lamPen : N_DG → T → ℝ) (k : N_DG) (t' : T) (μ : ℝ) :
    intraDayObj rPlus rMinus psl Pfl fPlus fMinus PGplus PGminus
        (fun t ↦ Psl t - if t = t' then μ else 0)
        (fun i t ↦ PdgPlus i t + if i = k ∧ t = t' then μ else 0) PdgMinus +
      (∑ i : N_DG, ∑ t : T, βPlus i t * (lamPen i t + if i = k ∧ t = t' then μ else 0)) =
      (intraDayObj rPlus rMinus psl Pfl fPlus fMinus PGplus PGminus Psl PdgPlus PdgMinus +
        ∑ i : N_DG, ∑ t : T, βPlus i t * lamPen i t) +
      (βPlus k t' - (psl t' - fPlus k)) * μ := by
  have hPsl : (∑ t : T, psl t * ((Psl t - if t = t' then μ else 0) - Pfl t)) =
      (∑ t : T, psl t * (Psl t - Pfl t)) - psl t' * μ := by
    have hsplit : ∀ t : T, psl t * ((Psl t - if t = t' then μ else 0) - Pfl t) =
        psl t * (Psl t - Pfl t) - if t = t' then psl t * μ else 0 := by
      intro t; split_ifs <;> ring
    simp [hsplit, Finset.sum_sub_distrib]
  have hPdgPlus :
      (∑ t : T, ∑ i : N_DG, fPlus i * (PdgPlus i t + if i = k ∧ t = t' then μ else 0)) =
        (∑ t : T, ∑ i : N_DG, fPlus i * PdgPlus i t) + fPlus k * μ := by
    have hsplit : ∀ (t : T) (i : N_DG),
        fPlus i * (PdgPlus i t + if i = k ∧ t = t' then μ else 0) =
          fPlus i * PdgPlus i t +
            if t = t' then (if i = k then fPlus i * μ else 0) else 0 := by
      intro t i; (by_cases ht : t = t' <;> by_cases hi : i = k <;> simp [ht, hi]); ring
    simp [hsplit, Finset.sum_add_distrib]
  have hLam :
      (∑ i : N_DG, ∑ t : T, βPlus i t * (lamPen i t + if i = k ∧ t = t' then μ else 0)) =
        (∑ i : N_DG, ∑ t : T, βPlus i t * lamPen i t) + βPlus k t' * μ := by
    have hsplit : ∀ (i : N_DG) (t : T),
        βPlus i t * (lamPen i t + if i = k ∧ t = t' then μ else 0) =
          βPlus i t * lamPen i t +
            if i = k then (if t = t' then βPlus i t * μ else 0) else 0 := by
      intro i t; (by_cases hi : i = k <;> by_cases ht : t = t' <;> simp [hi, ht]); ring
    simp [hsplit, Finset.sum_add_distrib]
  simp only [intraDayObj_apply, Finset.sum_add_distrib]
  rw [hPsl, hPdgPlus, hLam]
  ring

/-- When distributed generator $k \in \mathcal{N}_{DG}$ is connected to the root bus
($\text{dgBus } k = \text{rootBus}$), the recession ray shift from the proof of Lemma 1
($P_{DG_k}^{t'} \mapsto P_{DG_k}^{t'} + \mu$, $P_{DG_k}^{+, t'} \mapsto P_{DG_k}^{+, t'} + \mu$,
$\lambda_{k, t'} \mapsto \lambda_{k, t'} + \mu$, $P_{sl}^{t'} \mapsto P_{sl}^{t'} - \mu$ with
$\mu \geq 0$) preserves all operation, market-clearing, DC power flow, thermal, storage, and
penalized capacity constraints (`powersystems_theory.tex:167`). -/
theorem rootBus_ray_shift_preserves_feasibility {nT : ℕ}
    [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B] [DecidableEq N_DG]
    {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
    {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
    {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
    {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
    {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
    {PGreg PGplus PGminus : N_G → Fin nT → ℝ}
    {Pdg PdgPlus PdgMinus lamPen : N_DG → Fin nT → ℝ}
    {Psl : Fin nT → ℝ} {Pch Pdch soc μch μdch : N_S → Fin nT → ℝ}
    {pBranch : L → Fin nT → ℝ} {θ : B → Fin nT → ℝ} {k : N_DG} {t' : Fin nT} {μ : ℝ}
    (hkRoot : dgBus k = rootBus) (hμ : 0 ≤ μ)
    (hGenEq : ∀ g t, PGreg g t = PG g t + PGplus g t + PGminus g t)
    (hGenBnd : ∀ g t, PGmin g t ≤ PGreg g t ∧ PGreg g t ≤ PGmax g t)
    (hDgEq : ∀ i t, Pdg i t = Pforecast i t + PdgPlus i t + PdgMinus i t)
    (hDgMin : ∀ i t, PdgMin i t ≤ Pdg i t)
    (hPenUb : ∀ i t, -PdgMax i t ≤ -Pdg i t + lamPen i t)
    (hLamNonneg : ∀ i t, 0 ≤ lamPen i t)
    (hMkt : ∀ t, Psl t - Pfl t = -(∑ g : N_G, (PGplus g t + PGminus g t)) -
      (∑ i : N_DG, (PdgPlus i t + PdgMinus i t)) - ∑ s : N_S, (Pdch s t - Pch s t))
    (hOp : SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus PdgMinus)
    (hFlow : SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
      PGreg Pdg Pch Pdch Psl pBranch θ)
    (hTherm : SatisfiesBranchThermalConstraints sMax pBranch)
    (hStor : SatisfiesStorageConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
      soc Pch Pdch μch μdch) :
    let Pdg' := fun i t ↦ Pdg i t + if i = k ∧ t = t' then μ else 0
    let PdgPlus' := fun i t ↦ PdgPlus i t + if i = k ∧ t = t' then μ else 0
    let lamPen' := fun i t ↦ lamPen i t + if i = k ∧ t = t' then μ else 0
    let Psl' := fun t ↦ Psl t - if t = t' then μ else 0
    (∀ g t, PGreg g t = PG g t + PGplus g t + PGminus g t) ∧
      (∀ g t, PGmin g t ≤ PGreg g t ∧ PGreg g t ≤ PGmax g t) ∧
      (∀ i t, Pdg' i t = Pforecast i t + PdgPlus' i t + PdgMinus i t) ∧
      (∀ i t, PdgMin i t ≤ Pdg' i t) ∧
      (∀ i t, -PdgMax i t ≤ -Pdg' i t + lamPen' i t) ∧
      (∀ i t, 0 ≤ lamPen' i t) ∧
      (∀ t, Psl' t - Pfl t = -(∑ g : N_G, (PGplus g t + PGminus g t)) -
        (∑ i : N_DG, (PdgPlus' i t + PdgMinus i t)) - ∑ s : N_S, (Pdch s t - Pch s t)) ∧
      SatisfiesOperationConstraints PGplusMax PGminusMin PGplus PGminus PdgPlus' PdgMinus ∧
      SatisfiesDCPowerFlowConstraints rootBus genBus dgBus storageBus src dst reactance Pd
        PGreg Pdg' Pch Pdch Psl' pBranch θ ∧
      SatisfiesBranchThermalConstraints sMax pBranch ∧
      SatisfiesStorageConstraints socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
        soc Pch Pdch μch μdch := by
  dsimp only
  refine ⟨hGenEq, hGenBnd,
    fun i t ↦ by have h := hDgEq i t; split_ifs <;> linarith,
    fun i t ↦ by have h := hDgMin i t; split_ifs <;> linarith,
    fun i t ↦ by have h := hPenUb i t; split_ifs <;> linarith,
    fun i t ↦ by have h := hLamNonneg i t; split_ifs <;> linarith,
    fun t ↦ ?_, ?_, ?_, hTherm, hStor⟩
  · have hSum : (∑ i : N_DG, ((PdgPlus i t + if i = k ∧ t = t' then μ else 0) + PdgMinus i t)) =
        (∑ i : N_DG, (PdgPlus i t + PdgMinus i t)) + if t = t' then μ else 0 := by
      have hsplit : ∀ i : N_DG,
          (PdgPlus i t + if i = k ∧ t = t' then μ else 0) + PdgMinus i t =
            (PdgPlus i t + PdgMinus i t) + if i = k then (if t = t' then μ else 0) else 0 := by
        intro i; (by_cases hi : i = k <;> by_cases ht : t = t' <;> simp [hi, ht]); ring
      simp [hsplit, Finset.sum_add_distrib]
    rw [hSum]; linarith [hMkt t]
  · rw [satisfiesOperationConstraints_iff] at hOp ⊢
    rcases hOp with ⟨hOp1, hOp2, hOp3, hOp4⟩
    refine ⟨hOp1, hOp2, fun i t ↦ ?_, hOp4⟩
    have h := hOp3 i t; split_ifs <;> linarith
  · rw [satisfiesDCPowerFlowConstraints_iff] at hFlow ⊢
    rcases hFlow with ⟨hNonRoot, hRoot, hBranch⟩
    refine ⟨fun b hb t ↦ ?_, fun t ↦ ?_, hBranch⟩
    · have hSame :
          (∑ i : N_DG, if dgBus i = b then Pdg i t + (if i = k ∧ t = t' then μ else 0) else 0) =
            ∑ i : N_DG, if dgBus i = b then Pdg i t else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp [hkRoot, Ne.symm hb]
        · simp [hik]
      rw [hSame]; exact hNonRoot b hb t
    · have hRootSum :
          (∑ i : N_DG,
            if dgBus i = rootBus then Pdg i t + (if i = k ∧ t = t' then μ else 0) else 0) =
            (∑ i : N_DG, if dgBus i = rootBus then Pdg i t else 0) +
              if t = t' then μ else 0 := by
        have hsplit : ∀ i : N_DG,
            (if dgBus i = rootBus then Pdg i t + (if i = k ∧ t = t' then μ else 0) else 0) =
              (if dgBus i = rootBus then Pdg i t else 0) +
                if i = k then (if t = t' then μ else 0) else 0 := by
          intro i; by_cases hik : i = k
          · subst hik; simp [hkRoot]
          · simp [hik]
        simp [hsplit, Finset.sum_add_distrib]
      rw [hRootSum]; linarith [hRoot t]

/-- **Lemma 1** (`Lemma: betabounds_powerflow`, `powersystems_theory.tex:135-182`):
1. **Part 1 (two-sided bounded dual (20))**: every feasible solution
   $(\alpha, \beta_{DG}, \gamma, \delta)$ of (20) (`IsTwoSidedBoundedPowerDualFeasible`) with
   $\beta_{i, t}^- = p_{sl}^t - f_i^+$ and
   $\beta_{i, t}^+ = \max(\{p_{sl}^t\} \cup \{r_g^{+, t}, r_g^{-, t} : g \in \mathcal{N}_G\}) -
   \min\{f_i^+, f_i^-\}$ (`powerBetaUpperBound`) satisfies
   $\beta_{i, t}^- \leq \beta_{DG_i, t} \leq \beta_{i, t}^+$.
2. **Part 2a (third-level dual (17) lower bound)** and **Part 2b (penalized dual (19))**: whenever
   a root-bus / uncapacitated recession ray $d' \in \mathbb{R}^{Y'}$ for $(i, t)$ satisfies
   $A' d' + a_{DG}(\cdot, (i, t)) \geq 0$ and $c^\top d' = f_i^+ - p_{sl}^t$, every dual-feasible
   solution $(\alpha, \beta_{DG})$ of (17) satisfies $p_{sl}^t - f_i^+ \leq \beta_{DG_i, t}$, and
   every feasible solution $(\alpha, \beta_{DG}, \gamma)$ of the penalized dual (19) satisfies both
   bounds $p_{sl}^t - f_i^+ \leq \beta_{DG_i, t} \leq \beta_{i, t}^+$ (and by
   `isPenalizedPowerDualFeasible_empty_of_ray`, any upper bound strictly below $\beta_{i, t}^-$
   makes (19) infeasible).

See `PowerSystemsEquiv` for the concrete third-level dual (17) upper bound via zero-gap
complementary slackness (`powerThirdLevel_complementary_slackness`), and `PowerSystemsWitnesses`
for concrete counterexamples showing necessity of the root-bus / uncapacitated and
complementary-slackness hypotheses. -/
theorem lemma_betabounds_powerflow [Fintype m] [Fintype Y'] [Fintype N_G]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (c : Y' → ℝ)
    (rPlus rMinus : N_G → T → ℝ) (psl : T → ℝ) (fPlus fMinus : N_DG → ℝ) (i : N_DG) (t : T) :
    (∀ (α : m → ℝ) (βDG γ δ : N_DG × T → ℝ),
      IsTwoSidedBoundedPowerDualFeasible A' aDG c
        (fun it ↦ powerBetaLowerBound psl fPlus it.1 it.2)
        (fun it ↦ powerBetaUpperBound rPlus rMinus psl fPlus fMinus it.1 it.2) α βDG γ δ →
      powerBetaLowerBound psl fPlus i t ≤ βDG (i, t) ∧
        βDG (i, t) ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t) ∧
    (∀ d' : Y' → ℝ,
      (∀ r : m, 0 ≤ (A' *ᵥ d') r + aDG r (i, t)) →
      c ⬝ᵥ d' = fPlus i - psl t →
      (∀ (α : m → ℝ) (βDG : N_DG × T → ℝ),
        IsPowerThirdLevelDualFeasible A' aDG c α βDG →
        powerBetaLowerBound psl fPlus i t ≤ βDG (i, t)) ∧
      (∀ (α : m → ℝ) (βDG γ : N_DG × T → ℝ),
        IsPenalizedPowerDualFeasible A' aDG c
          (fun it ↦ powerBetaUpperBound rPlus rMinus psl fPlus fMinus it.1 it.2) α βDG γ →
        powerBetaLowerBound psl fPlus i t ≤ βDG (i, t) ∧
          βDG (i, t) ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t)) := by
  constructor
  · intro α βDG γ δ hFeas
    rcases hFeas with ⟨_, _, hγeq, hδeq, _, _, hγ, hδ⟩
    exact ⟨by linarith [hδeq (i, t), hδ (i, t)], by linarith [hγeq (i, t), hγ (i, t)]⟩
  · intro d' hRay hcRay
    have hLower : ∀ (α : m → ℝ) (βDG : N_DG × T → ℝ),
        IsPowerThirdLevelDualFeasible A' aDG c α βDG →
        powerBetaLowerBound psl fPlus i t ≤ βDG (i, t) := by
      rintro α βDG ⟨hc, haDG, hα, _⟩
      have hNonneg : 0 ≤ ∑ r : m, α r * ((A' *ᵥ d') r + aDG r (i, t)) :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (hα r) (hRay r)
      have hEval : (∑ r : m, α r * ((A' *ᵥ d') r + aDG r (i, t))) = c ⬝ᵥ d' + βDG (i, t) := by
        have h1 : (∑ r : m, α r * (A' *ᵥ d') r) = ((A')ᵀ *ᵥ α) ⬝ᵥ d' := by
          change α ⬝ᵥ (A' *ᵥ d') = ((A')ᵀ *ᵥ α) ⬝ᵥ d'
          rw [dotProduct_comm α, dotProduct_comm ((A')ᵀ *ᵥ α), dotProduct_mulVec, vecMul_transpose]
        have h2 : (∑ r : m, α r * aDG r (i, t)) = (aDGᵀ *ᵥ α) (i, t) := by
          simp [mulVec, dotProduct, mul_comm]
        have hsplit : (∑ r : m, α r * ((A' *ᵥ d') r + aDG r (i, t))) =
            (∑ r : m, α r * (A' *ᵥ d') r) + ∑ r : m, α r * aDG r (i, t) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsplit, h1, h2, hc, sub_eq_zero.mp (haDG (i, t))]
      rw [hEval, hcRay] at hNonneg
      rw [powerBetaLowerBound_apply]
      linarith
    refine ⟨hLower, fun α βDG γ hPen ↦ ?_⟩
    rcases hPen with ⟨hc, haDG, hγeq, hα, hβ, hγ⟩
    exact ⟨hLower α βDG ⟨hc, haDG, hα, hβ⟩, by linarith [hγeq (i, t), hγ (i, t)]⟩

end PowerThirdLevelDuality

/-! ### 2. McCormick-Relaxed Second-Level and Single-Level LP/MIP Formulations -/

section SingleLevelPowerFormulations

variable {B L N_G N_DG N_S T m Y' kΩ : Type*}

/-- Exact equivalence between `IsPowerThirdLevelPrimalFeasible` (Eq. (16)) and Section 2's
`IsThirdLevelPrimalFeasible` (Eq. (3)) under the block-column split
$A = \begin{bmatrix} A' & a_{DG} \end{bmatrix}$ and $B = \begin{bmatrix} 0 & -I \end{bmatrix},
B_x = 0, B_h = -I, b_0 = 0$ (`powersystems_theory.tex:111-120`). -/
theorem isPowerThirdLevelPrimalFeasible_iff_general
    [Fintype Y'] [Fintype N_DG] [Fintype T] [DecidableEq N_DG] [DecidableEq T]
    {ιX : Type*} [Fintype ιX]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (b : m → ℝ)
    (x : ιX → ℝ) (PdgMax : N_DG × T → ℝ) (y' : Y' → ℝ) (Pdg : N_DG × T → ℝ) :
    IsPowerThirdLevelPrimalFeasible A' aDG b PdgMax y' Pdg ↔
      IsThirdLevelPrimalFeasible (Matrix.fromCols A' aDG) b
        (Matrix.fromCols (0 : Matrix (N_DG × T) Y' ℝ) (-(1 : Matrix (N_DG × T) (N_DG × T) ℝ)))
        0 (-(1 : Matrix (N_DG × T) (N_DG × T) ℝ)) 0 x PdgMax (Sum.elim y' Pdg) := by
  rw [isPowerThirdLevelPrimalFeasible_iff, isThirdLevelPrimalFeasible_iff]
  have h1 : ∀ r : m,
      ((Matrix.fromCols A' aDG) *ᵥ Sum.elim y' Pdg) r = (A' *ᵥ y' + aDG *ᵥ Pdg) r := by
    intro r
    simp [Matrix.fromCols_mulVec, Pi.add_apply]
  have h2 : ∀ it : N_DG × T,
      thirdLevelRhs (0 : Matrix (N_DG × T) ιX ℝ)
        (-(1 : Matrix (N_DG × T) (N_DG × T) ℝ)) 0 x PdgMax it = -PdgMax it := by
    intro it
    rw [thirdLevelRhs_apply]
    simp [neg_mulVec]
  have h3 : ∀ it : N_DG × T,
      ((Matrix.fromCols (0 : Matrix (N_DG × T) Y' ℝ)
        (-(1 : Matrix (N_DG × T) (N_DG × T) ℝ))) *ᵥ Sum.elim y' Pdg) it = -Pdg it := by
    intro it
    simp [Matrix.fromCols_mulVec, neg_mulVec]
  simp only [h1, h2, h3]

/-- Feasibility predicate for the diagonal-coupling McCormick-relaxed second-level primal LP (23)
(`Prob: second_level_primal_relaxed`, `powersystems_theory.tex:231-245`). -/
def IsPowerSecondLevelMcCormickPrimalFeasible [Fintype m] [Fintype N_DG] [Fintype T]
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (c : Y' → ℝ)
    (AΩ : Matrix (N_DG × T) kΩ ℝ) (bΩ : kΩ → ℝ)
    (PdgMin Pplus βMinus βPlus : N_DG × T → ℝ)
    (α : m → ℝ) (βDG γ δ PdgMax : N_DG × T → ℝ) (η : kΩ → ℝ)
    (κ η1 η2 η3 η4 : N_DG × T → ℝ) : Prop :=
  (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
    (∀ it : N_DG × T, βDG it + γ it = βPlus it) ∧
    (∀ it : N_DG × T, βDG it - δ it = βMinus it) ∧
    AΩᵀ *ᵥ PdgMax + η = bΩ ∧
    (∀ it : N_DG × T, IsMcCormickSlackWitness (PdgMin it) (Pplus it) (βMinus it) (βPlus it)
      (PdgMax it) (βDG it) (κ it) (η1 it) (η2 it) (η3 it) (η4 it)) ∧
    (∀ r : m, 0 ≤ α r) ∧ (∀ it : N_DG × T, 0 ≤ βDG it) ∧ (∀ it : N_DG × T, 0 ≤ γ it) ∧
    (∀ it : N_DG × T, 0 ≤ δ it) ∧ (∀ it : N_DG × T, 0 ≤ PdgMax it) ∧
    (∀ r : kΩ, 0 ≤ η r) ∧ ∀ it : N_DG × T, 0 ≤ κ it

/-- Objective function $b^\top \alpha - \sum_{i \in \mathcal{N}_{DG}, t \in T} \kappa_{i, t}$ of
the McCormick-relaxed second-level primal LP (23) (`powersystems_theory.tex:233`). -/
def powerSecondLevelMcCormickPrimalObj [Fintype m] [Fintype N_DG] [Fintype T]
    (b : m → ℝ) (α : m → ℝ) (κ : N_DG × T → ℝ) : ℝ :=
  b ⬝ᵥ α - ∑ it : N_DG × T, κ it

lemma powerSecondLevelMcCormickPrimalObj_apply [Fintype m] [Fintype N_DG] [Fintype T]
    (b : m → ℝ) (α : m → ℝ) (κ : N_DG × T → ℝ) :
    powerSecondLevelMcCormickPrimalObj b α κ = b ⬝ᵥ α - ∑ it : N_DG × T, κ it := by rfl

/-- Any feasible solution of the bounded second-level power problem (22)
(`Prob: second_level_primal`, `powersystems_theory.tex:219-229`) lifts via
$\kappa_{i, t} = P_{DG_i, \max}^t \beta_{DG_i, t}$ to a feasible solution of the McCormick-relaxed
second-level LP (23) with identical objective value. -/
theorem exists_isPowerSecondLevelMcCormickPrimalFeasible
    [Fintype m] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {AΩ : Matrix (N_DG × T) kΩ ℝ} {bΩ : kΩ → ℝ}
    {PdgMin Pplus βMinus βPlus : N_DG × T → ℝ}
    {α : m → ℝ} {βDG γ δ PdgMax : N_DG × T → ℝ} {η : kΩ → ℝ}
    (hDual : IsTwoSidedBoundedPowerDualFeasible A' aDG c βMinus βPlus α βDG γ δ)
    (hΩ : AΩᵀ *ᵥ PdgMax + η = bΩ)
    (hPBox : IsBoxBounded PdgMin Pplus PdgMax)
    (hPNonneg : ∀ it : N_DG × T, 0 ≤ PdgMax it)
    (hηNonneg : ∀ r : kΩ, 0 ≤ η r) :
    ∃ κ η1 η2 η3 η4 : N_DG × T → ℝ,
      IsPowerSecondLevelMcCormickPrimalFeasible A' aDG c AΩ bΩ PdgMin Pplus βMinus βPlus
        α βDG γ δ PdgMax η κ η1 η2 η3 η4 ∧
      powerSecondLevelMcCormickPrimalObj b α κ = powerThirdLevelDualObj b PdgMax α βDG := by
  rw [isBoxBounded_iff] at hPBox
  rcases hDual with ⟨hc, haDG, hγeq, hδeq, hα, hβ, hγ, hδ⟩
  refine ⟨fun it ↦ PdgMax it * βDG it,
    fun it ↦ (PdgMax it - PdgMin it) * (βDG it - βMinus it),
    fun it ↦ (Pplus it - PdgMax it) * (βPlus it - βDG it),
    fun it ↦ (Pplus it - PdgMax it) * (βDG it - βMinus it),
    fun it ↦ (PdgMax it - PdgMin it) * (βPlus it - βDG it), ?_, rfl⟩
  refine ⟨hc, haDG, hγeq, hδeq, hΩ, fun it ↦ ?_, hα, hβ, hγ, hδ, hPNonneg, hηNonneg,
    fun it ↦ mul_nonneg (hPNonneg it) (hβ it)⟩
  exact isMcCormickSlackWitness_mul (hPBox it).1 (hPBox it).2
    (by linarith [hδeq it, hδ it]) (by linarith [hγeq it, hγ it])

/-- Feasibility predicate for the single-level power-system LP (21)
(`Cor: linear_single_level_approximation`, `powersystems_theory.tex:193-212`). -/
def IsPowerSingleLevelLPFeasible
    [Fintype B] [Fintype N_G] [Fintype N_DG] [Fintype T] [Fintype Y'] [Fintype kΩ]
    (Pd : B → T → ℝ) (Pforecast : N_DG → T → ℝ) (PGmin PGmax : N_G → T → ℝ)
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (b : m → ℝ)
    (AΩ : Matrix (N_DG × T) kΩ ℝ) (PdgMin Pplus βMinus βPlus : N_DG × T → ℝ)
    (PG : N_G → T → ℝ) (Pfl : T → ℝ) (y' : Y' → ℝ) (Pdg : N_DG × T → ℝ)
    (uBetaPlus uBetaMinus : N_DG × T → ℝ) (uΩ : kΩ → ℝ)
    (env1 env2 env3 env4 : N_DG × T → ℝ) : Prop :=
  (∀ r : m, b r ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) r) ∧
    (∀ it : N_DG × T, 0 ≤ -Pdg it + uBetaPlus it + uBetaMinus it -
      PdgMin it * env1 it - Pplus it * env2 it - Pplus it * env3 it - PdgMin it * env4 it) ∧
    (∀ it : N_DG × T, 0 ≤ uBetaPlus it ∧ 0 ≤ -uBetaMinus it) ∧
    (∀ it : N_DG × T, 0 ≤ (AΩ *ᵥ uΩ) it - βMinus it * (env1 it + env3 it) -
      βPlus it * (env2 it + env4 it)) ∧
    (∀ r : kΩ, 0 ≤ uΩ r) ∧ (∀ it : N_DG × T, -1 ≤ env1 it + env2 it + env3 it + env4 it) ∧
    (∀ it : N_DG × T, 0 ≤ -env1 it ∧ 0 ≤ -env2 it) ∧
    (∀ it : N_DG × T, 0 ≤ env3 it ∧ 0 ≤ env4 it) ∧
    IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl

/-- Objective function of the single-level power-system LP (21) and MIP (24)
(`powersystems_theory.tex:195-200,255-260`). -/
def powerSingleLevelObj
    [Fintype N_G] [Fintype N_DG] [Fintype T] [Fintype Y'] [Fintype kΩ]
    (cG2 cG1 cG0 : N_G → T → ℝ) (pfl : T → ℝ) (c : Y' → ℝ) (bΩ : kΩ → ℝ)
    (PdgMin Pplus βMinus βPlus : N_DG × T → ℝ)
    (PG : N_G → T → ℝ) (Pfl : T → ℝ) (y' : Y' → ℝ)
    (uBetaPlus uBetaMinus : N_DG × T → ℝ) (uΩ : kΩ → ℝ)
    (env1 env2 env3 env4 : N_DG × T → ℝ) : ℝ :=
  dayAheadObj cG2 cG1 cG0 pfl PG Pfl + c ⬝ᵥ y' +
    (∑ it : N_DG × T, βPlus it * uBetaPlus it) + (∑ it : N_DG × T, βMinus it * uBetaMinus it) +
    bΩ ⬝ᵥ uΩ - (∑ it : N_DG × T, PdgMin it * βMinus it * env1 it) -
    (∑ it : N_DG × T, Pplus it * βPlus it * env2 it) -
    (∑ it : N_DG × T, Pplus it * βMinus it * env3 it) -
    ∑ it : N_DG × T, PdgMin it * βPlus it * env4 it

/-- Feasibility predicate for the single-level power-system MIP (24)
(`Prob: single_level_MIP`, `Cor: single_level_MIP`, `powersystems_theory.tex:253-274`), combining
(21b)–(21j) with binary integrality $\mu_{ch}, \mu_{dch} \in \{0, 1\}^{\mathcal{N}_S \times T}$. -/
def IsPowerSingleLevelMIPFeasible
    [Fintype B] [Fintype N_G] [Fintype N_DG] [Fintype T] [Fintype Y'] [Fintype kΩ]
    (Pd : B → T → ℝ) (Pforecast : N_DG → T → ℝ) (PGmin PGmax : N_G → T → ℝ)
    (A' : Matrix m Y' ℝ) (aDG : Matrix m (N_DG × T) ℝ) (b : m → ℝ)
    (AΩ : Matrix (N_DG × T) kΩ ℝ) (PdgMin Pplus βMinus βPlus : N_DG × T → ℝ)
    (projμch projμdch : N_S × T → Y')
    (PG : N_G → T → ℝ) (Pfl : T → ℝ) (y' : Y' → ℝ) (Pdg : N_DG × T → ℝ)
    (uBetaPlus uBetaMinus : N_DG × T → ℝ) (uΩ : kΩ → ℝ)
    (env1 env2 env3 env4 : N_DG × T → ℝ) : Prop :=
  IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ PdgMin Pplus βMinus βPlus
      PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 ∧
    ∀ st : N_S × T, IsBinary (y' (projμch st)) ∧ IsBinary (y' (projμdch st))

lemma isPowerSingleLevelMIPFeasible_iff
    [Fintype B] [Fintype N_G] [Fintype N_DG] [Fintype T] [Fintype Y'] [Fintype kΩ]
    {Pd : B → T → ℝ} {Pforecast : N_DG → T → ℝ} {PGmin PGmax : N_G → T → ℝ}
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ}
    {AΩ : Matrix (N_DG × T) kΩ ℝ} {PdgMin Pplus βMinus βPlus : N_DG × T → ℝ}
    {projμch projμdch : N_S × T → Y'}
    {PG : N_G → T → ℝ} {Pfl : T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ}
    {uBetaPlus uBetaMinus : N_DG × T → ℝ} {uΩ : kΩ → ℝ}
    {env1 env2 env3 env4 : N_DG × T → ℝ} :
    IsPowerSingleLevelMIPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ PdgMin Pplus βMinus βPlus
        projμch projμdch PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 ↔
      IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ PdgMin Pplus βMinus βPlus
          PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 ∧
        ∀ st : N_S × T, IsBinary (y' (projμch st)) ∧ IsBinary (y' (projμdch st)) := by rfl

lemma isPowerSingleLevelLPFeasible_iff
    [Fintype B] [Fintype N_G] [Fintype N_DG] [Fintype T] [Fintype Y'] [Fintype kΩ]
    {Pd : B → T → ℝ} {Pforecast : N_DG → T → ℝ} {PGmin PGmax : N_G → T → ℝ}
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ}
    {AΩ : Matrix (N_DG × T) kΩ ℝ} {PdgMin Pplus βMinus βPlus : N_DG × T → ℝ}
    {PG : N_G → T → ℝ} {Pfl : T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ}
    {uBetaPlus uBetaMinus : N_DG × T → ℝ} {uΩ : kΩ → ℝ}
    {env1 env2 env3 env4 : N_DG × T → ℝ} :
    IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ PdgMin Pplus βMinus βPlus
        PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 ↔
      (∀ r : m, b r ≤ (A' *ᵥ y' + aDG *ᵥ Pdg) r) ∧
        (∀ it : N_DG × T, 0 ≤ -Pdg it + uBetaPlus it + uBetaMinus it -
          PdgMin it * env1 it - Pplus it * env2 it - Pplus it * env3 it - PdgMin it * env4 it) ∧
        (∀ it : N_DG × T, 0 ≤ uBetaPlus it ∧ 0 ≤ -uBetaMinus it) ∧
        (∀ it : N_DG × T, 0 ≤ (AΩ *ᵥ uΩ) it - βMinus it * (env1 it + env3 it) -
          βPlus it * (env2 it + env4 it)) ∧
        (∀ r : kΩ, 0 ≤ uΩ r) ∧ (∀ it : N_DG × T, -1 ≤ env1 it + env2 it + env3 it + env4 it) ∧
        (∀ it : N_DG × T, 0 ≤ -env1 it ∧ 0 ≤ -env2 it) ∧
        (∀ it : N_DG × T, 0 ≤ env3 it ∧ 0 ≤ env4 it) ∧
        IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl := by rfl

lemma powerSingleLevelObj_apply
    [Fintype N_G] [Fintype N_DG] [Fintype T] [Fintype Y'] [Fintype kΩ]
    (cG2 cG1 cG0 : N_G → T → ℝ) (pfl : T → ℝ) (c : Y' → ℝ) (bΩ : kΩ → ℝ)
    (PdgMin Pplus βMinus βPlus : N_DG × T → ℝ)
    (PG : N_G → T → ℝ) (Pfl : T → ℝ) (y' : Y' → ℝ)
    (uBetaPlus uBetaMinus : N_DG × T → ℝ) (uΩ : kΩ → ℝ)
    (env1 env2 env3 env4 : N_DG × T → ℝ) :
    powerSingleLevelObj cG2 cG1 cG0 pfl c bΩ PdgMin Pplus βMinus βPlus
        PG Pfl y' uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 =
      dayAheadObj cG2 cG1 cG0 pfl PG Pfl + c ⬝ᵥ y' +
        (∑ it : N_DG × T, βPlus it * uBetaPlus it) +
        (∑ it : N_DG × T, βMinus it * uBetaMinus it) +
        bΩ ⬝ᵥ uΩ - (∑ it : N_DG × T, PdgMin it * βMinus it * env1 it) -
        (∑ it : N_DG × T, Pplus it * βPlus it * env2 it) -
        (∑ it : N_DG × T, Pplus it * βMinus it * env3 it) -
        ∑ it : N_DG × T, PdgMin it * βPlus it * env4 it := by rfl

lemma isPowerSecondLevelMcCormickPrimalFeasible_iff
    [Fintype m] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {c : Y' → ℝ}
    {AΩ : Matrix (N_DG × T) kΩ ℝ} {bΩ : kΩ → ℝ}
    {PdgMin Pplus βMinus βPlus : N_DG × T → ℝ}
    {α : m → ℝ} {βDG γ δ PdgMax : N_DG × T → ℝ} {η : kΩ → ℝ}
    {κ η1 η2 η3 η4 : N_DG × T → ℝ} :
    IsPowerSecondLevelMcCormickPrimalFeasible A' aDG c AΩ bΩ PdgMin Pplus βMinus βPlus
        α βDG γ δ PdgMax η κ η1 η2 η3 η4 ↔
      (A')ᵀ *ᵥ α = c ∧ (∀ it : N_DG × T, (aDGᵀ *ᵥ α) it - βDG it = 0) ∧
        (∀ it : N_DG × T, βDG it + γ it = βPlus it) ∧
        (∀ it : N_DG × T, βDG it - δ it = βMinus it) ∧
        AΩᵀ *ᵥ PdgMax + η = bΩ ∧
        (∀ it : N_DG × T, IsMcCormickSlackWitness (PdgMin it) (Pplus it) (βMinus it) (βPlus it)
          (PdgMax it) (βDG it) (κ it) (η1 it) (η2 it) (η3 it) (η4 it)) ∧
        (∀ r : m, 0 ≤ α r) ∧ (∀ it : N_DG × T, 0 ≤ βDG it) ∧ (∀ it : N_DG × T, 0 ≤ γ it) ∧
        (∀ it : N_DG × T, 0 ≤ δ it) ∧ (∀ it : N_DG × T, 0 ≤ PdgMax it) ∧
        (∀ r : kΩ, 0 ≤ η r) ∧ ∀ it : N_DG × T, 0 ≤ κ it := by rfl

lemma isPowerThirdLevelDualOptimal_iff [Fintype m] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {PdgMax : N_DG × T → ℝ} {α : m → ℝ} {βDG : N_DG × T → ℝ} :
    IsPowerThirdLevelDualOptimal A' aDG b c PdgMax α βDG ↔
      IsPowerThirdLevelDualFeasible A' aDG c α βDG ∧
        ∀ (α' : m → ℝ) (βDG' : N_DG × T → ℝ),
          IsPowerThirdLevelDualFeasible A' aDG c α' βDG' →
            powerThirdLevelDualObj b PdgMax α' βDG' ≤
              powerThirdLevelDualObj b PdgMax α βDG := by rfl

end SingleLevelPowerFormulations

end Papers.arxiv_2302_13962
