module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Counter-example Setup, Bad-Coordinate Concentration, and GD Dynamics

Formalization of Appendix A.1 (`\label{sec:limitations_setup}`, `\label{eq:badCnumbers}`, and
`\label{lem:GDdynamics}`) of *Data-dependent Generalization Bounds via Variable-Size
Compressibility* (`main.tex`), covering the stochastic convex
optimization (SCO) counter-example of Haghifam et al. (2023).

## Main declarations

* `Papers.«arxiv-2303.05369».scoT`, `scoT_def`, `scoT_pos`, `two_le_scoT`,
  `scoEta`, `scoEta_def`, `scoEta_pos`, `scoEta_sq`, `two_mul_scoEta_lt_one`,
  `scoDim`, `scoDim_def`, `scoDim_pos`, `three_le_scoDim`, `scoDim_mul_inv_pow_eq`,
  `scoLambda`, `scoLambda_def`, `scoLambda_pos`, `scoLambda_sq_mul_scoDim`: exact SCO parameters
  $T_n = 2 n^2$, $\eta_n = (n \sqrt{5n})^{-1}$, $d_n = 3 n^2 2^{n-1} = \frac{3}{4} T_n 2^n$, and
  $\lambda_n = (n \sqrt{d_n})^{-1}$ for $1 \le n$.
* `Papers.«arxiv-2303.05369».scoHypothesisBall`, `scoHypothesisBall_def`,
  `mem_scoHypothesisBall_iff`, `scoDataMeasure`, `scoDataMeasure_def`,
  `instIsProbabilityMeasureScoDataMeasure`, `scoTrainMeasure`, `scoTrainMeasure_def`,
  `instIsProbabilityMeasureScoTrainMeasure`, `boolToZeroOne`, `boolToZeroOne_def`,
  `boolToZeroOne_true`, `boolToZeroOne_false`, `boolToZeroOne_mem_Icc`: canonical parameter ball
  in `EuclideanSpace ℝ (Fin (scoDim n))`, Bernoulli$(1/2)^{\otimes d_n}$ data law, and $n$-fold
  training product law.
* `Papers.«arxiv-2303.05369».scoLoss`, `scoLoss_def`, `scoLoss_eq_of_pos`,
  `scoLoss_zero`, `measurable_scoLoss`, `scoLoss_mem_Icc`, `popRisk_scoLoss_mem_Icc`,
  `empRisk_scoLoss_mem_Icc`, `abs_genError_scoLoss_le`, `abs_genError_scoLoss_le_four_add`:
  SCO loss function, measurability, exact signed range $[-1/n, 2 + 1/n]$ on the unit ball,
  vanishing at the origin, and uniform generalization error bounds.
* `Papers.«arxiv-2303.05369».scoProj`, `scoProj_def`, `scoProj_mem_ball`,
  `scoProj_eq_self_of_norm_le_one`: Euclidean projection onto the closed unit ball.
* `Papers.«arxiv-2303.05369».scoBadCoord`, `scoBadCoord_def`, `scoBadCoord_eq_true_iff`,
  `scoBadCoord_eq_false_iff`, `scoBadCount`, `scoBadCount_def`, `scoBadCount_le_dim`,
  `measurable_scoBadCount`, `empCoordMean`, `empCoordMean_def`, `empCoordMean_nonneg`,
  `empCoordMean_le_one`, `empCoordMean_eq_zero_of_badCoord_true`,
  `inv_le_empCoordMean_of_badCoord_false`, `empCoordMean_pos_of_badCoord_false`,
  `empCoordMean_eq_zero_iff`, `empRisk_scoLoss_eq`, `scoBadCount_prob_mem_Icc_ge`: bad-coordinate
  indicator/count, empirical coordinate means, and the multiplicative Chernoff high-probability
  concentration bound $\mathbb{P}(T_n / 2 \le \|\mathbf{B}\|_0 \le T_n) \ge 1 - 2 e^{-T_n / 36}$.
* `Papers.«arxiv-2303.05369».scoActiveMaxIndex`, `scoActiveMaxIndex_def`,
  `le_scoActiveMaxIndex`, `scoActiveMaxIndex_lex_min`, `scoActiveMaxIndex_eq_of_lex_min`,
  `scoEmpSubgrad`, `scoEmpSubgrad_def`, `scoEmpSubgrad_apply_of_forall_neg`,
  `scoEmpSubgrad_apply_of_exists_nonneg`, `scoEmpSubgrad_mem_subdiff`,
  `scoGDIterate`, `scoGDIterate_zero`, `scoGDIterate_succ`, `scoGDIterate_mem_ball`,
  `scoGDAlg`, `scoGDAlg_def`, `scoGDAlg_mem_ball`, `scoGDIterate_norm_sq_le`,
  `scoGDIterate_norm_lt_one`, `scoGDAlg_apply_of_badCount_mem_Icc`: deterministic convex
  subgradient oracle for the nonsmooth empirical risk, projected GD iterates staying strictly
  inside the unit ball ($\|\mathbf{w}^{\{t\}}\|^2 \le 13 / 20 < 1$), and exact closed-form
  coordinate formula at step $T_n$.
* `Papers.«arxiv-2303.05369».exists_nontrivial_limitationsDynamics_witness`:
  domain-authentic witness at $n = 1$ (and positive Chernoff bound at $n = 5$) exercising strict
  negative loss, loss above $2$, nontrivial projection, subgradient certification, GD dynamics, and
  bad-coordinate probability.

## Source correspondence

* `\label{sec:limitations_setup}` (`main.tex`, ll. 522–549) &
  `\label{choice-loss-function-counter-example}` (eq. `(35)`, l. 536): `scoT`, `scoEta`, `scoDim`,
  `scoLambda`, `scoHypothesisBall`, `scoDataMeasure`, `scoTrainMeasure`, `scoLoss`, `scoProj`,
  `scoEmpSubgrad`, `scoGDIterate`, `scoGDAlg`.
* `\label{eq:badCnumbers}` (`main.tex`, l. 1116): `scoBadCoord`, `scoBadCount`,
  `scoBadCount_prob_mem_Icc_ge`.
* `\label{lem:GDdynamics}` (`main.tex`, ll. 1127–1132): `empCoordMean`, `scoEmpSubgrad_mem_subdiff`,
  `scoGDIterate_norm_sq_le`, `scoGDAlg_apply_of_badCount_mem_Icc`.

## Formalization notes

* `main.tex` ll. 533, 1151, and 1201 write $\ell(\mathbf{z}, \mathbf{w}) \ge 0$ (and
  $\ell(\mathbf{z}, \mathbf{w}) \in [0, 2 + 1/n]$), whereas the linear term
  $\lambda \langle \mathbf{w}, \mathbf{z} \rangle$ in `\eqref{choice-loss-function-counter-example}`
  takes negative values down to $-1/(4 n^2) \ge -1/n$ on the unit ball (and even at the GD output
  $\mathbf{w}^{\{T\}}$ for $n = 1$). `scoLoss_mem_Icc` proves the exact range
  $[-1/n, 2 + 1/n]$, yielding $|\mathrm{gen}(s, w)| \le 2 + 2/n \le 4 + 2/n$.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal InnerProductSpace

section ConstantsAndSpaces

/-- Number of gradient descent iterations $T_n = 2 n^2$. -/
def scoT (n : ℕ) : ℕ := 2 * n ^ 2

/-- Definitional unfolding of `scoT`. -/
theorem scoT_def (n : ℕ) : scoT n = 2 * n ^ 2 := (rfl)

/-- For `1 ≤ n`, `0 < scoT n`. -/
theorem scoT_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scoT n := by rw [scoT_def]; positivity

/-- For `1 ≤ n`, `2 ≤ scoT n`. -/
theorem two_le_scoT {n : ℕ} (hn : 1 ≤ n) : 2 ≤ scoT n := by
  rw [scoT_def]; have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn; omega

/-- Gradient descent step size $\eta_n = \frac{1}{n \sqrt{5n}}$. -/
noncomputable def scoEta (n : ℕ) : ℝ := (n * Real.sqrt (5 * n))⁻¹

/-- Definitional unfolding of `scoEta`. -/
theorem scoEta_def (n : ℕ) : scoEta n = (n * Real.sqrt (5 * n))⁻¹ := (rfl)

/-- For `1 ≤ n`, `0 < scoEta n`. -/
theorem scoEta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scoEta n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [scoEta_def]; positivity

/-- For `1 ≤ n`, `scoEta n ^ 2 = (5 * (n : ℝ) ^ 3)⁻¹`. -/
theorem scoEta_sq {n : ℕ} (hn : 1 ≤ n) : scoEta n ^ 2 = (5 * (n : ℝ) ^ 3)⁻¹ := by
  have hn_nn : (0 : ℝ) ≤ 5 * n := by positivity
  rw [scoEta_def, inv_pow, mul_pow, Real.sq_sqrt hn_nn]; ring

/-- For `1 ≤ n`, `2 * scoEta n < 1`. -/
theorem two_mul_scoEta_lt_one {n : ℕ} (hn : 1 ≤ n) : 2 * scoEta n < 1 := by
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsq : (2 : ℝ) ^ 2 < (n * Real.sqrt (5 * n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hnn : 0 ≤ (n : ℝ) * Real.sqrt (5 * n) := by positivity
  rw [scoEta_def, ← div_eq_mul_inv, div_lt_one (by positivity)]
  nlinarith

/-- Ambient Euclidean dimension $d_n = 3 n^2 2^{n - 1} = \frac{3}{4} T_n 2^n$ (for `1 ≤ n`). -/
def scoDim (n : ℕ) : ℕ := 3 * n ^ 2 * 2 ^ (n - 1)

/-- Definitional unfolding of `scoDim`. -/
theorem scoDim_def (n : ℕ) : scoDim n = 3 * n ^ 2 * 2 ^ (n - 1) := (rfl)

/-- For `1 ≤ n`, `3 ≤ scoDim n`. -/
theorem three_le_scoDim {n : ℕ} (hn : 1 ≤ n) : 3 ≤ scoDim n := by
  rw [scoDim_def]
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have h2 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  nlinarith

/-- For `1 ≤ n`, `0 < scoDim n`. -/
theorem scoDim_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scoDim n :=
  lt_of_lt_of_le (by decide) (three_le_scoDim hn)

/-- For `1 ≤ n`, `(scoDim n : ℝ) * (2 : ℝ)⁻¹ ^ n = 3 / 4 * (scoT n : ℝ)`. -/
theorem scoDim_mul_inv_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    (scoDim n : ℝ) * (2 : ℝ)⁻¹ ^ n = 3 / 4 * (scoT n : ℝ) := by
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [scoDim_def, scoT_def]; push_cast; rw [inv_pow, hpow]; field_simp [h2ne]; ring

/-- Linear loss coefficient $\lambda_n = \frac{1}{n \sqrt{d_n}}$. -/
noncomputable def scoLambda (n : ℕ) : ℝ := (n * Real.sqrt (scoDim n))⁻¹

/-- Definitional unfolding of `scoLambda`. -/
theorem scoLambda_def (n : ℕ) : scoLambda n = (n * Real.sqrt (scoDim n))⁻¹ := (rfl)

/-- For `1 ≤ n`, `0 < scoLambda n`. -/
theorem scoLambda_pos {n : ℕ} (hn : 1 ≤ n) : 0 < scoLambda n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < scoDim n := Nat.cast_pos.mpr (scoDim_pos hn)
  rw [scoLambda_def]; positivity

/-- For `1 ≤ n`, `scoLambda n ^ 2 * (scoDim n : ℝ) = ((n : ℝ) ^ 2)⁻¹`. -/
theorem scoLambda_sq_mul_scoDim {n : ℕ} (hn : 1 ≤ n) :
    scoLambda n ^ 2 * (scoDim n : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
  have hd_pos : (0 : ℝ) < scoDim n := Nat.cast_pos.mpr (scoDim_pos hn)
  rw [scoLambda_def, inv_pow, mul_pow, Real.sq_sqrt hd_pos.le]
  field_simp [hd_pos.ne']

/-- Hypothesis space $\mathcal{W}_n = \overline{B}(0, 1) \subseteq \mathbb{R}^{d_n}$. -/
noncomputable def scoHypothesisBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin (scoDim n))) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (scoDim n))) 1

/-- Definitional unfolding of `scoHypothesisBall`. -/
theorem scoHypothesisBall_def (n : ℕ) :
    scoHypothesisBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin (scoDim n))) 1 := (rfl)

@[simp, grind =]
theorem mem_scoHypothesisBall_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin (scoDim n))} :
    w ∈ scoHypothesisBall n ↔ ‖w‖ ≤ 1 := by
  rw [scoHypothesisBall_def, mem_closedBall_zero_iff]

/-- Data distribution $\mu_n = \mathrm{Bern}(1/2)^{\otimes d_n}$ on `Fin (scoDim n) → Bool`. -/
noncomputable def scoDataMeasure (n : ℕ) : Measure (Fin (scoDim n) → Bool) :=
  Measure.pi fun _ : Fin (scoDim n) ↦ uniformBoolMeasure

/-- Definitional unfolding of `scoDataMeasure`. -/
theorem scoDataMeasure_def (n : ℕ) :
    scoDataMeasure n = Measure.pi fun _ : Fin (scoDim n) ↦ uniformBoolMeasure := (rfl)

/-- `scoDataMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureScoDataMeasure (n : ℕ) :
    IsProbabilityMeasure (scoDataMeasure n) := by
  rw [scoDataMeasure_def]; infer_instance

/-- Training-set product distribution $\mu_n^{\otimes n}$ on `Fin n → Fin (scoDim n) → Bool`. -/
noncomputable def scoTrainMeasure (n : ℕ) : Measure (Fin n → Fin (scoDim n) → Bool) :=
  Measure.pi fun _ : Fin n ↦ scoDataMeasure n

/-- Definitional unfolding of `scoTrainMeasure`. -/
theorem scoTrainMeasure_def (n : ℕ) :
    scoTrainMeasure n = Measure.pi fun _ : Fin n ↦ scoDataMeasure n := (rfl)

/-- `scoTrainMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureScoTrainMeasure (n : ℕ) :
    IsProbabilityMeasure (scoTrainMeasure n) := by
  rw [scoTrainMeasure_def]; infer_instance

/-- Embedding of `Bool` into `ℝ` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolToZeroOne : Bool → ℝ := fun b ↦ if b then 1 else 0

/-- Definitional unfolding of `boolToZeroOne`. -/
theorem boolToZeroOne_def : boolToZeroOne = fun b : Bool ↦ if b then (1 : ℝ) else 0 := (rfl)

@[simp, grind =] theorem boolToZeroOne_true : boolToZeroOne true = 1 := by
  rw [boolToZeroOne_def]; rfl

@[simp, grind =] theorem boolToZeroOne_false : boolToZeroOne false = 0 := by
  rw [boolToZeroOne_def]; rfl

/-- `boolToZeroOne b` lies in `[0, 1]` for every `b : Bool`. -/
theorem boolToZeroOne_mem_Icc (b : Bool) : boolToZeroOne b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp

end ConstantsAndSpaces

section LossAndProjection

private noncomputable def scoMaxTerm (n : ℕ) (w : EuclideanSpace ℝ (Fin (scoDim n))) : ℝ :=
  if h : 0 < scoDim n then
    max (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0
  else 0

private lemma scoMaxTerm_zero (n : ℕ) : scoMaxTerm n 0 = 0 := by
  rw [scoMaxTerm]; split_ifs with h
  · have hsup : Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun _ : Fin (scoDim n) ↦ (0 : ℝ)) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin (scoDim n) ↦ (0 : ℝ)) (Finset.mem_univ ⟨0, h⟩))
    simp [hsup]
  · rfl

private lemma scoMaxTerm_nonneg (n : ℕ) (w : EuclideanSpace ℝ (Fin (scoDim n))) :
    0 ≤ scoMaxTerm n w := by
  rw [scoMaxTerm]; split_ifs <;> simp

private lemma scoMaxTerm_le_one {n : ℕ} {w : EuclideanSpace ℝ (Fin (scoDim n))}
    (hw : w ∈ scoHypothesisBall n) : scoMaxTerm n w ≤ 1 := by
  rw [mem_scoHypothesisBall_iff] at hw; rw [scoMaxTerm]; split_ifs with h
  · refine max_le (Finset.sup'_le _ _ fun j _ ↦ ?_) zero_le_one
    have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (w k)) (Finset.mem_univ j)
    rw [← EuclideanSpace.real_norm_sq_eq] at hle
    nlinarith [norm_nonneg w]
  · exact zero_le_one

/-- Counter-example SCO loss function
$\ell(\mathbf{z}, \mathbf{w}) = \sum_j z_j w_j^2 + \lambda_n \langle \mathbf{w}, \mathbf{z} \rangle
+ \max\{\max_j w_j, 0\}$. -/
noncomputable def scoLoss (n : ℕ) (z : Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) : ℝ :=
  (∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2) +
    scoLambda n * (∑ j : Fin (scoDim n), w j * boolToZeroOne (z j)) +
    if h : 0 < scoDim n then
      max (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0
    else 0

/-- Definitional unfolding of `scoLoss`. -/
theorem scoLoss_def (n : ℕ) (z : Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) :
    scoLoss n z w =
      (∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2) +
        scoLambda n * (∑ j : Fin (scoDim n), w j * boolToZeroOne (z j)) +
        if h : 0 < scoDim n then
          max (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0
        else 0 := (rfl)

/-- Unfolded form of `scoLoss` when `1 ≤ n`. -/
theorem scoLoss_eq_of_pos {n : ℕ} (hn : 1 ≤ n) (z : Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) :
    scoLoss n z w =
      (∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2) +
        scoLambda n * (∑ j : Fin (scoDim n), w j * boolToZeroOne (z j)) +
        max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 := by
  rw [scoLoss_def]; simp only [scoDim_pos hn, ↓reduceDIte]

@[simp, grind =]
theorem scoLoss_zero (n : ℕ) (z : Fin (scoDim n) → Bool) : scoLoss n z 0 = 0 := by
  rw [scoLoss_def]
  change (∑ j : Fin (scoDim n), boolToZeroOne (z j) * ((0 : ℝ) ^ 2)) +
      scoLambda n * (∑ j : Fin (scoDim n), (0 : ℝ) * boolToZeroOne (z j)) + scoMaxTerm n 0 = 0
  simp [scoMaxTerm_zero]

/-- For fixed `w`, `z ↦ scoLoss n z w` is measurable. -/
theorem measurable_scoLoss (n : ℕ) (w : EuclideanSpace ℝ (Fin (scoDim n))) :
    Measurable fun z : Fin (scoDim n) → Bool ↦ scoLoss n z w := by
  simp_rw [scoLoss_def]
  have hbool : ∀ j : Fin (scoDim n), Measurable fun z : Fin (scoDim n) → Bool ↦
      boolToZeroOne (z j) := fun j ↦
    (Measurable.of_discrete (f := boolToZeroOne)).comp (measurable_pi_apply j)
  refine ((Finset.measurable_sum _ fun j _ ↦ (hbool j).mul_const _).add ?_).add
    measurable_const
  exact (Finset.measurable_sum _ fun j _ ↦ (hbool j).const_mul _).const_mul _

/-- For `1 ≤ n` and `w ∈ scoHypothesisBall n`, `scoLoss n z w ∈ [-1 / n, 2 + 1 / n]`. -/
theorem scoLoss_mem_Icc {n : ℕ} (hn : 1 ≤ n) (z : Fin (scoDim n) → Bool)
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (hw : w ∈ scoHypothesisBall n) :
    scoLoss n z w ∈ Set.Icc (-1 / (n : ℝ)) (2 + 1 / (n : ℝ)) := by
  have hw_norm : ‖w‖ ≤ 1 := mem_scoHypothesisBall_iff.mp hw
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < scoDim n := Nat.cast_pos.mpr (scoDim_pos hn)
  have hquad_lo : 0 ≤ ∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (boolToZeroOne_mem_Icc (z j)).1 (sq_nonneg _)
  have hquad_hi : ∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2 ≤ 1 := by
    calc ∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2
        ≤ ∑ j : Fin (scoDim n), 1 * (w j) ^ 2 := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (boolToZeroOne_mem_Icc (z j)).2 (sq_nonneg _)
      _ = ‖w‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
      _ ≤ 1 := by nlinarith [norm_nonneg w]
  have hlin_abs : |scoLambda n * (∑ j : Fin (scoDim n), w j * boolToZeroOne (z j))| ≤
      1 / (n : ℝ) := by
    let zVec : EuclideanSpace ℝ (Fin (scoDim n)) := WithLp.toLp 2 fun j ↦ boolToZeroOne (z j)
    have hinner : ∑ j : Fin (scoDim n), w j * boolToZeroOne (z j) = ⟪w, zVec⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, zVec, mul_comm]
    have hz_sq : ‖zVec‖ ^ 2 ≤ (scoDim n : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin (scoDim n), (zVec j) ^ 2
          ≤ ∑ _j : Fin (scoDim n), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hmem := boolToZeroOne_mem_Icc (z j)
            change (boolToZeroOne (z j)) ^ 2 ≤ 1; nlinarith [hmem.1, hmem.2]
        _ = (scoDim n : ℝ) := by simp
    have hz_norm : ‖zVec‖ ≤ Real.sqrt (scoDim n) := by
      nlinarith [Real.sqrt_nonneg (scoDim n), Real.mul_self_sqrt hd_pos.le, norm_nonneg zVec]
    have hcs : |⟪w, zVec⟫_ℝ| ≤ Real.sqrt (scoDim n) :=
      (abs_real_inner_le_norm w zVec).trans (by nlinarith [norm_nonneg zVec])
    rw [abs_mul, abs_of_pos (scoLambda_pos hn), hinner]
    refine (mul_le_mul_of_nonneg_left hcs (scoLambda_pos hn).le).trans_eq ?_
    rw [scoLambda_def]
    have hsqrt_ne : Real.sqrt (scoDim n) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hn_pos.ne', hsqrt_ne]
  have hlin_mem := abs_le.mp hlin_abs
  have hneg : -(1 / (n : ℝ)) = -1 / (n : ℝ) := by ring
  have hmax_lo : 0 ≤ scoMaxTerm n w := scoMaxTerm_nonneg n w
  have hmax_hi : scoMaxTerm n w ≤ 1 := scoMaxTerm_le_one hw
  rw [scoLoss_def]
  change (∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2) +
      scoLambda n * (∑ j : Fin (scoDim n), w j * boolToZeroOne (z j)) + scoMaxTerm n w ∈
    Set.Icc (-1 / (n : ℝ)) (2 + 1 / (n : ℝ))
  exact ⟨by linarith [hlin_mem.1, hneg], by linarith [hlin_mem.2]⟩

/-- For `1 ≤ n` and `w ∈ scoHypothesisBall n`, `popRisk` lies in `[-1 / n, 2 + 1 / n]`. -/
theorem popRisk_scoLoss_mem_Icc {n : ℕ} (hn : 1 ≤ n) {w : EuclideanSpace ℝ (Fin (scoDim n))}
    (hw : w ∈ scoHypothesisBall n) :
    popRisk (scoDataMeasure n) (scoLoss n) w ∈ Set.Icc (-1 / (n : ℝ)) (2 + 1 / (n : ℝ)) :=
  popRisk_mem_Icc (measurable_scoLoss n w).aemeasurable
    (ae_of_all _ fun z ↦ scoLoss_mem_Icc hn z hw)

/-- For `1 ≤ n` and `w ∈ scoHypothesisBall n`, `empRisk` lies in `[-1 / n, 2 + 1 / n]`. -/
theorem empRisk_scoLoss_mem_Icc {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Fin (scoDim n) → Bool)
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (hw : w ∈ scoHypothesisBall n) :
    empRisk (scoLoss n) s w ∈ Set.Icc (-1 / (n : ℝ)) (2 + 1 / (n : ℝ)) :=
  empRisk_mem_Icc hn fun i ↦ scoLoss_mem_Icc hn (s i) hw

/-- For `1 ≤ n` and `w ∈ scoHypothesisBall n`, `|genError (scoDataMeasure n) (scoLoss n) s w| ≤
2 + 2 / n`. -/
theorem abs_genError_scoLoss_le {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Fin (scoDim n) → Bool)
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (hw : w ∈ scoHypothesisBall n) :
    |genError (scoDataMeasure n) (scoLoss n) s w| ≤ 2 + 2 / (n : ℝ) := by
  have h := abs_genError_le_of_mem_Icc (μ := scoDataMeasure n) hn (s := s)
    (measurable_scoLoss n w).aemeasurable
    (ae_of_all _ fun z ↦ scoLoss_mem_Icc hn z hw) (fun i ↦ scoLoss_mem_Icc hn (s i) hw)
  have halg : (2 + 1 / (n : ℝ)) - (-1 / (n : ℝ)) = 2 + 2 / (n : ℝ) := by ring
  rwa [halg] at h

/-- Coarse generalization bound `|genError (scoDataMeasure n) (scoLoss n) s w| ≤ 4 + 2 / n` for
`1 ≤ n` and `w ∈ scoHypothesisBall n`. -/
theorem abs_genError_scoLoss_le_four_add {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n → Fin (scoDim n) → Bool) {w : EuclideanSpace ℝ (Fin (scoDim n))}
    (hw : w ∈ scoHypothesisBall n) :
    |genError (scoDataMeasure n) (scoLoss n) s w| ≤ 4 + 2 / (n : ℝ) :=
  (abs_genError_scoLoss_le hn s hw).trans (by linarith)

/-- Euclidean projection onto the closed unit ball `scoHypothesisBall n`. -/
noncomputable def scoProj (n : ℕ) (x : EuclideanSpace ℝ (Fin (scoDim n))) :
    EuclideanSpace ℝ (Fin (scoDim n)) :=
  if ‖x‖ ≤ 1 then x else (‖x‖)⁻¹ • x

/-- Definitional unfolding of `scoProj`. -/
theorem scoProj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (scoDim n))) :
    scoProj n x = if ‖x‖ ≤ 1 then x else (‖x‖)⁻¹ • x := (rfl)

/-- `scoProj n x` always lies in `scoHypothesisBall n`. -/
theorem scoProj_mem_ball (n : ℕ) (x : EuclideanSpace ℝ (Fin (scoDim n))) :
    scoProj n x ∈ scoHypothesisBall n := by
  rw [scoProj_def, mem_scoHypothesisBall_iff]; split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (not_le.mp h).le
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- `scoProj n x = x` whenever `‖x‖ ≤ 1`. -/
theorem scoProj_eq_self_of_norm_le_one {n : ℕ} {x : EuclideanSpace ℝ (Fin (scoDim n))}
    (hx : ‖x‖ ≤ 1) : scoProj n x = x := by
  rw [scoProj_def]; simp only [hx, ↓reduceIte]

end LossAndProjection

section BadCoordinatesAndChernoff

/-- Indicator of a bad coordinate $j \in [d_n]$: `true` iff `s i j = false` for all `i : Fin n`. -/
def scoBadCoord (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) (j : Fin (scoDim n)) : Bool :=
  decide (∀ i : Fin n, s i j = false)

/-- Definitional unfolding of `scoBadCoord`. -/
theorem scoBadCoord_def (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) (j : Fin (scoDim n)) :
    scoBadCoord n s j = decide (∀ i : Fin n, s i j = false) := (rfl)

@[simp, grind =]
theorem scoBadCoord_eq_true_iff {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {j : Fin (scoDim n)} : scoBadCoord n s j = true ↔ ∀ i : Fin n, s i j = false := by
  rw [scoBadCoord_def, decide_eq_true_iff]

@[simp, grind =]
theorem scoBadCoord_eq_false_iff {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {j : Fin (scoDim n)} : scoBadCoord n s j = false ↔ ∃ i : Fin n, s i j = true := by
  rw [scoBadCoord_def, decide_eq_false_iff_not]; push Not; simp [Bool.not_eq_false]

/-- Number of bad coordinates $\|\mathbf{B}\|_0 = \sum_{j \in [d_n]} B_j$. -/
def scoBadCount (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ scoBadCoord n s j = true).card

/-- Definitional unfolding of `scoBadCount`. -/
theorem scoBadCount_def (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoBadCount n s = (Finset.univ.filter fun j ↦ scoBadCoord n s j = true).card := (rfl)

/-- `scoBadCount n s ≤ scoDim n`. -/
theorem scoBadCount_le_dim (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoBadCount n s ≤ scoDim n := by
  rw [scoBadCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- `scoBadCount n` is measurable on `Fin n → Fin (scoDim n) → Bool`. -/
theorem measurable_scoBadCount (n : ℕ) : Measurable (scoBadCount n) := Measurable.of_discrete

/-- Empirical mean $\hat{\mu}_j = \frac{1}{n} \sum_{i=1}^n Z_{i, j}$ of coordinate `j`. -/
noncomputable def empCoordMean (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (j : Fin (scoDim n)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, boolToZeroOne (s i j)

/-- Definitional unfolding of `empCoordMean`. -/
theorem empCoordMean_def (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) (j : Fin (scoDim n)) :
    empCoordMean n s j = (n : ℝ)⁻¹ * ∑ i : Fin n, boolToZeroOne (s i j) := (rfl)

/-- `0 ≤ empCoordMean n s j`. -/
theorem empCoordMean_nonneg (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (j : Fin (scoDim n)) : 0 ≤ empCoordMean n s j := by
  rw [empCoordMean_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ (boolToZeroOne_mem_Icc (s i j)).1)

/-- `empCoordMean n s j ≤ 1`. -/
theorem empCoordMean_le_one (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (j : Fin (scoDim n)) : empCoordMean n s j ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empCoordMean_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [empCoordMean_def]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, boolToZeroOne (s i j)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ (boolToZeroOne_mem_Icc (s i j)).2)
          (inv_nonneg.mpr hn_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hn_pos.ne']

/-- On a bad coordinate (`scoBadCoord n s j = true`), `empCoordMean n s j = 0`. -/
theorem empCoordMean_eq_zero_of_badCoord_true {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {j : Fin (scoDim n)} (hj : scoBadCoord n s j = true) : empCoordMean n s j = 0 := by
  rw [empCoordMean_def]
  have hsum : ∑ i : Fin n, boolToZeroOne (s i j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [scoBadCoord_eq_true_iff.mp hj i, boolToZeroOne_false]
  rw [hsum, mul_zero]

/-- On a good coordinate (`scoBadCoord n s j = false`) with `1 ≤ n`, `(n : ℝ)⁻¹ ≤ empCoordMean`. -/
theorem inv_le_empCoordMean_of_badCoord_false {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} {j : Fin (scoDim n)}
    (hj : scoBadCoord n s j = false) : (n : ℝ)⁻¹ ≤ empCoordMean n s j := by
  obtain ⟨i0, hi0⟩ := scoBadCoord_eq_false_iff.mp hj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsingle : (1 : ℝ) ≤ ∑ i : Fin n, boolToZeroOne (s i j) := by
    calc (1 : ℝ) = boolToZeroOne (s i0 j) := by rw [hi0, boolToZeroOne_true]
      _ ≤ ∑ i : Fin n, boolToZeroOne (s i j) :=
        Finset.single_le_sum (fun i _ ↦ (boolToZeroOne_mem_Icc (s i j)).1) (Finset.mem_univ i0)
  rw [empCoordMean_def]
  simpa using mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hn_pos.le)

/-- On a good coordinate (`scoBadCoord n s j = false`) with `1 ≤ n`, `0 < empCoordMean n s j`. -/
theorem empCoordMean_pos_of_badCoord_false {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} {j : Fin (scoDim n)}
    (hj : scoBadCoord n s j = false) : 0 < empCoordMean n s j :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hn)) (inv_le_empCoordMean_of_badCoord_false hn hj)

/-- For `1 ≤ n`, `empCoordMean n s j = 0 ↔ scoBadCoord n s j = true`. -/
theorem empCoordMean_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin (scoDim n) → Bool}
    {j : Fin (scoDim n)} : empCoordMean n s j = 0 ↔ scoBadCoord n s j = true := by
  refine ⟨fun hz ↦ ?_, empCoordMean_eq_zero_of_badCoord_true⟩
  by_contra hne
  exact (empCoordMean_pos_of_badCoord_false hn (Bool.eq_false_iff.mpr hne)).ne' hz

/-- Exact coordinate decomposition of `empRisk (scoLoss n) s w` for `1 ≤ n`. -/
theorem empRisk_scoLoss_eq {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) :
    empRisk (scoLoss n) s w =
      (∑ j : Fin (scoDim n), empCoordMean n s j * (w j) ^ 2) +
        scoLambda n * (∑ j : Fin (scoDim n), empCoordMean n s j * w j) +
        max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empRisk_def]; simp_rw [scoLoss_eq_of_pos hn, Finset.sum_add_distrib, mul_add]
  have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin (scoDim n), boolToZeroOne (s i j) * (w j) ^ 2 =
      ∑ j : Fin (scoDim n), empCoordMean n s j * (w j) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, empCoordMean_def]
  have h2 : (n : ℝ)⁻¹ *
        (∑ i : Fin n, scoLambda n * ∑ j : Fin (scoDim n), w j * boolToZeroOne (s i j)) =
      scoLambda n * ∑ j : Fin (scoDim n), empCoordMean n s j * w j := by
    calc (n : ℝ)⁻¹ * (∑ i : Fin n, scoLambda n * ∑ j : Fin (scoDim n), w j * boolToZeroOne (s i j))
        = scoLambda n * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin (scoDim n),
            boolToZeroOne (s i j) * w j) := by
          simp_rw [← Finset.mul_sum, mul_comm (w _) (boolToZeroOne _)]; ring
      _ = scoLambda n * ∑ j : Fin (scoDim n), empCoordMean n s j * w j := by
          rw [Finset.sum_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, ← mul_assoc, empCoordMean_def]
  have h3 : (n : ℝ)⁻¹ * ∑ _i : Fin n,
        max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 =
      max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 := by
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne']
  rw [h1, h2, h3]

private noncomputable def scoColMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ uniformBoolMeasure

private noncomputable def scoColProdMeasure (n : ℕ) :
    Measure (Fin (scoDim n) → Fin n → Bool) :=
  Measure.pi fun _ : Fin (scoDim n) ↦ scoColMeasure n

private instance instIsProbabilityMeasureScoColMeasure (n : ℕ) :
    IsProbabilityMeasure (scoColMeasure n) := by rw [scoColMeasure]; infer_instance

private instance instIsProbabilityMeasureScoColProdMeasure (n : ℕ) :
    IsProbabilityMeasure (scoColProdMeasure n) := by rw [scoColProdMeasure]; infer_instance

private def scoFlipEquiv (n : ℕ) :
    (Fin n → Fin (scoDim n) → Bool) ≃ᵐ (Fin (scoDim n) → Fin n → Bool) where
  toFun s j i := s i j
  invFun t i j := t j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private lemma measurePreserving_scoFlipEquiv (n : ℕ) :
    MeasurePreserving (scoFlipEquiv n) (scoTrainMeasure n) (scoColProdMeasure n) where
  measurable := (scoFlipEquiv n).measurable
  map_eq := by
    refine Measure.ext_of_singleton fun t ↦ ?_
    rw [(scoFlipEquiv n).map_apply]
    have hpre : scoFlipEquiv n ⁻¹' {t} = Set.univ.pi fun i : Fin n ↦ {fun j ↦ t j i} := by
      ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
      exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩
    have hsing_t : ({t} : Set (Fin (scoDim n) → Fin n → Bool)) =
        Set.univ.pi fun j : Fin (scoDim n) ↦ {t j} := by
      ext u; simp [Set.mem_pi, funext_iff]
    rw [hpre, scoTrainMeasure_def, Measure.pi_pi, hsing_t, scoColProdMeasure, Measure.pi_pi]
    have hrow : ∀ i : Fin n, scoDataMeasure n {fun j ↦ t j i} =
        ∏ j : Fin (scoDim n), uniformBoolMeasure {t j i} := fun i ↦ by
      have hs : ({fun j ↦ t j i} : Set (Fin (scoDim n) → Bool)) =
          Set.univ.pi fun j ↦ {t j i} := by ext z; simp [Set.mem_pi, funext_iff]
      rw [hs, scoDataMeasure_def, Measure.pi_pi]
    have hcol : ∀ j : Fin (scoDim n), scoColMeasure n {t j} =
        ∏ i : Fin n, uniformBoolMeasure {t j i} := fun j ↦ by
      have hs : ({t j} : Set (Fin n → Bool)) = Set.univ.pi fun i ↦ {t j i} := by
        ext z; simp [Set.mem_pi, funext_iff]
      rw [hs, scoColMeasure, Measure.pi_pi]
    simp_rw [hrow, hcol]; exact Finset.prod_comm

private def colBadInd (n : ℕ) (col : Fin n → Bool) : ℝ :=
  if ∀ i : Fin n, col i = false then 1 else 0

private lemma integral_colBadInd (n : ℕ) :
    ∫ col, colBadInd n col ∂(scoColMeasure n) = (2 : ℝ)⁻¹ ^ n := by
  have hind : colBadInd n = Set.indicator {fun _ : Fin n ↦ false} 1 := by
    ext col; simp [colBadInd, Set.indicator_apply, funext_iff]
  rw [hind, integral_indicator_one (measurableSet_singleton _)]
  have hsing : ({fun _ : Fin n ↦ false} : Set (Fin n → Bool)) = Set.univ.pi fun _ ↦ {false} := by
    ext col; simp [Set.mem_pi, funext_iff]
  rw [Measure.real, hsing, scoColMeasure, Measure.pi_pi]
  simp [uniformBoolMeasure_singleton]

/-- High-probability multiplicative Chernoff concentration bound (`\eqref{eq:badCnumbers}`) for
the number of bad coordinates: for `1 ≤ n`,
$\mathbb{P}(T_n / 2 \le \|\mathbf{B}\|_0 \le T_n) \ge 1 - 2 \exp(-T_n / 36)$. -/
theorem scoBadCount_prob_mem_Icc_ge {n : ℕ} (hn : 1 ≤ n) :
    1 - 2 * Real.exp (-(scoT n : ℝ) / 36) ≤
      (scoTrainMeasure n).real
        {s | (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ) ∧ (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)} := by
  let μcol := scoColProdMeasure n
  let X : Fin (scoDim n) → (Fin (scoDim n) → Fin n → Bool) → ℝ := fun j t ↦ colBadInd n (t j)
  have hindep : iIndepFun X μcol :=
    iIndepFun_pi (μ := fun _ ↦ scoColMeasure n) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hXmeas : ∀ j ∈ (Finset.univ : Finset (Fin (scoDim n))), AEMeasurable (X j) μcol :=
    fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hX01 : ∀ j ∈ (Finset.univ : Finset (Fin (scoDim n))),
      ∀ᵐ t ∂μcol, X j t ∈ Set.Icc (0 : ℝ) 1 := fun j _ ↦ ae_of_all _ fun t ↦ by
    dsimp only [X, colBadInd]; split_ifs <;> simp
  have hmean : ∑ j : Fin (scoDim n), μcol[X j] = 3 / 4 * (scoT n : ℝ) := by
    have hcoord : ∀ j : Fin (scoDim n), μcol[X j] = (2 : ℝ)⁻¹ ^ n := fun j ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (scoDim n) ↦ scoColMeasure n) j
      have hmap : ∫ y, colBadInd n y ∂((Measure.pi fun _ : Fin (scoDim n) ↦
          scoColMeasure n).map (Function.eval j)) =
          ∫ t, colBadInd n (t j) ∂(Measure.pi fun _ ↦ scoColMeasure n) :=
        integral_map (measurable_pi_apply j).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable
      change ∫ t, colBadInd n (t j) ∂(scoColProdMeasure n) = (2 : ℝ)⁻¹ ^ n
      rw [scoColProdMeasure, ← hmap, hmp.map_eq]
      exact integral_colBadInd n
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact scoDim_mul_inv_pow_eq hn
  have hupper := hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three (δ := (1 : ℝ) / 3)
    hXmeas hX01 (by norm_num) (by norm_num)
  have hlower := hindep.measureReal_sum_le_one_sub_mul_le_exp (δ := (1 : ℝ) / 3)
    hXmeas hX01 (by norm_num)
  rw [hmean] at hupper hlower
  have hup_eq : (1 + (1 : ℝ) / 3) * (3 / 4 * (scoT n : ℝ)) = (scoT n : ℝ) := by ring
  have hlo_eq : (1 - (1 : ℝ) / 3) * (3 / 4 * (scoT n : ℝ)) = (scoT n : ℝ) / 2 := by ring
  have hexp_up : -(3 / 4 * (scoT n : ℝ)) * ((1 : ℝ) / 3) ^ 2 / 3 = -(scoT n : ℝ) / 36 := by ring
  have hexp_lo : -(3 / 4 * (scoT n : ℝ)) * ((1 : ℝ) / 3) ^ 2 / 2 = -(scoT n : ℝ) / 24 := by ring
  rw [hup_eq, hexp_up] at hupper
  rw [hlo_eq, hexp_lo] at hlower
  have hlower' : μcol.real {t | ∑ j : Fin (scoDim n), X j t ≤ (scoT n : ℝ) / 2} ≤
      Real.exp (-(scoT n : ℝ) / 36) :=
    hlower.trans (Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ scoT n from Nat.cast_nonneg _]))
  let A_t : Set (Fin (scoDim n) → Fin n → Bool) :=
    {t | (scoT n : ℝ) / 2 ≤ ∑ j : Fin (scoDim n), X j t ∧
      ∑ j : Fin (scoDim n), X j t ≤ (scoT n : ℝ)}
  have hcompl_sub : A_tᶜ ⊆ {t | ∑ j : Fin (scoDim n), X j t ≤ (scoT n : ℝ) / 2} ∪
      {t | (scoT n : ℝ) ≤ ∑ j : Fin (scoDim n), X j t} := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, A_t] at ht
    by_cases h1 : ∑ j : Fin (scoDim n), X j t < (scoT n : ℝ) / 2
    · exact Or.inl h1.le
    · exact Or.inr (ht (not_lt.mp h1)).le
  have hcompl_le : μcol.real A_tᶜ ≤ 2 * Real.exp (-(scoT n : ℝ) / 36) := by
    calc μcol.real A_tᶜ
        ≤ μcol.real ({t | ∑ j : Fin (scoDim n), X j t ≤ (scoT n : ℝ) / 2} ∪
            {t | (scoT n : ℝ) ≤ ∑ j : Fin (scoDim n), X j t}) := measureReal_mono hcompl_sub
      _ ≤ μcol.real {t | ∑ j : Fin (scoDim n), X j t ≤ (scoT n : ℝ) / 2} +
            μcol.real {t | (scoT n : ℝ) ≤ ∑ j : Fin (scoDim n), X j t} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(scoT n : ℝ) / 36) := by linarith
  have hAt_ge : 1 - 2 * Real.exp (-(scoT n : ℝ) / 36) ≤ μcol.real A_t := by
    have hsum1 :=
      measureReal_add_measureReal_compl (μ := μcol) (MeasurableSet.of_discrete (s := A_t))
    have huniv1 : μcol.real Set.univ = 1 := by simp [Measure.real]
    linarith
  have hsum_bad : ∀ s : Fin n → Fin (scoDim n) → Bool,
      ∑ j : Fin (scoDim n), X j (scoFlipEquiv n s) = (scoBadCount n s : ℝ) := fun s ↦ by
    rw [scoBadCount_def, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [X, colBadInd, scoFlipEquiv, scoBadCoord_eq_true_iff]
  have hpre_eq : scoFlipEquiv n ⁻¹' A_t =
      {s | (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ) ∧ (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)} := by
    ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_t, hsum_bad s]
  have hmeas_eq : μcol.real A_t = (scoTrainMeasure n).real
      {s | (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ) ∧ (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)} := by
    rw [← hpre_eq]
    exact ((measurePreserving_scoFlipEquiv n).measureReal_preimage
      (MeasurableSet.of_discrete (s := A_t)).nullMeasurableSet).symm
  rwa [hmeas_eq] at hAt_ge

end BadCoordinatesAndChernoff

section SubgradientAndGDDynamics

/-- Unique active coordinate $j^* \in \mathrm{Fin}(d_n)$ achieving $\max_k w_k$ and minimizing
`(empCoordMean n s j*, j*)` lexicographically, whenever `∃ j, 0 ≤ w j`. -/
noncomputable def scoActiveMaxIndex (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) (h : ∃ j : Fin (scoDim n), 0 ≤ w j) :
    Fin (scoDim n) := by
  classical
  have hne : (Finset.univ : Finset (Fin (scoDim n))).Nonempty := ⟨h.choose, Finset.mem_univ _⟩
  let Smax : Finset (Fin (scoDim n)) :=
    Finset.univ.filter fun j ↦ w j = Finset.univ.sup' hne fun k ↦ w k
  have hSmax : Smax.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne fun k ↦ w k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  let Smin : Finset (Fin (scoDim n)) :=
    Smax.filter fun j ↦ empCoordMean n s j = Smax.inf' hSmax fun k ↦ empCoordMean n s k
  have hSmin : Smin.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hSmax fun k ↦ empCoordMean n s k
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  exact Smin.min' hSmin

/-- Definitional unfolding of `scoActiveMaxIndex`. -/
theorem scoActiveMaxIndex_def (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) (h : ∃ j : Fin (scoDim n), 0 ≤ w j) :
    scoActiveMaxIndex n s w h = by
      classical
      have hne : (Finset.univ : Finset (Fin (scoDim n))).Nonempty :=
        ⟨h.choose, Finset.mem_univ _⟩
      let Smax : Finset (Fin (scoDim n)) :=
        Finset.univ.filter fun j ↦ w j = Finset.univ.sup' hne fun k ↦ w k
      have hSmax : Smax.Nonempty := by
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne fun k ↦ w k
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
      let Smin : Finset (Fin (scoDim n)) :=
        Smax.filter fun j ↦ empCoordMean n s j = Smax.inf' hSmax fun k ↦ empCoordMean n s k
      have hSmin : Smin.Nonempty := by
        obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hSmax fun k ↦ empCoordMean n s k
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
      exact Smin.min' hSmin := (rfl)

private lemma scoActiveMaxIndex_spec {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (h : ∃ j : Fin (scoDim n), 0 ≤ w j) :
    (∀ k : Fin (scoDim n), w k ≤ w (scoActiveMaxIndex n s w h)) ∧
      (∀ k : Fin (scoDim n), w k = w (scoActiveMaxIndex n s w h) →
        empCoordMean n s (scoActiveMaxIndex n s w h) < empCoordMean n s k ∨
          (empCoordMean n s (scoActiveMaxIndex n s w h) = empCoordMean n s k ∧
            scoActiveMaxIndex n s w h ≤ k)) := by
  classical
  have hne : (Finset.univ : Finset (Fin (scoDim n))).Nonempty := ⟨h.choose, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne fun k ↦ w k
  let Smax : Finset (Fin (scoDim n)) := Finset.univ.filter fun j ↦ w j = M
  have hSmax : Smax.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne fun k ↦ w k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  let m0 : ℝ := Smax.inf' hSmax fun k ↦ empCoordMean n s k
  let Smin : Finset (Fin (scoDim n)) := Smax.filter fun j ↦ empCoordMean n s j = m0
  have hSmin : Smin.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hSmax fun k ↦ empCoordMean n s k
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  have hmem : scoActiveMaxIndex n s w h ∈ Smin := by
    rw [scoActiveMaxIndex_def]; exact Finset.min'_mem Smin hSmin
  simp only [Smin, Smax, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  refine ⟨fun k ↦ hmem.1.symm ▸ Finset.le_sup' (fun j ↦ w j) (Finset.mem_univ k), fun k hk ↦ ?_⟩
  have hkSmax : k ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans hmem.1⟩
  have hm0_le : m0 ≤ empCoordMean n s k := Finset.inf'_le (fun j ↦ empCoordMean n s j) hkSmax
  rw [hmem.2]
  rcases lt_or_eq_of_le hm0_le with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.min'_le Smin k (Finset.mem_filter.mpr ⟨hkSmax, heq.symm⟩)⟩

/-- Every coordinate `w k` is bounded above by `w (scoActiveMaxIndex n s w h)`. -/
theorem le_scoActiveMaxIndex {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (h : ∃ j : Fin (scoDim n), 0 ≤ w j)
    (k : Fin (scoDim n)) : w k ≤ w (scoActiveMaxIndex n s w h) :=
  (scoActiveMaxIndex_spec h).1 k

/-- Among coordinates achieving the maximum value of `w`, `scoActiveMaxIndex n s w h` minimizes
`(empCoordMean n s j, j)` lexicographically. -/
theorem scoActiveMaxIndex_lex_min {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (h : ∃ j : Fin (scoDim n), 0 ≤ w j)
    {k : Fin (scoDim n)} (hk : w k = w (scoActiveMaxIndex n s w h)) :
    empCoordMean n s (scoActiveMaxIndex n s w h) < empCoordMean n s k ∨
      (empCoordMean n s (scoActiveMaxIndex n s w h) = empCoordMean n s k ∧
        scoActiveMaxIndex n s w h ≤ k) :=
  (scoActiveMaxIndex_spec h).2 k hk

/-- Uniqueness of the lexicographic minimizer `scoActiveMaxIndex n s w h`. -/
theorem scoActiveMaxIndex_eq_of_lex_min {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (h : ∃ j : Fin (scoDim n), 0 ≤ w j)
    {jStar : Fin (scoDim n)} (hmax : ∀ k : Fin (scoDim n), w k ≤ w jStar)
    (hlex : ∀ k : Fin (scoDim n), w k = w jStar →
      empCoordMean n s jStar < empCoordMean n s k ∨
        (empCoordMean n s jStar = empCoordMean n s k ∧ jStar ≤ k)) :
    jStar = scoActiveMaxIndex n s w h := by
  let j0 := scoActiveMaxIndex n s w h
  have hw_eq : w jStar = w j0 := le_antisymm (le_scoActiveMaxIndex h jStar) (hmax j0)
  rcases scoActiveMaxIndex_lex_min h hw_eq with hlt1 | ⟨heq1, hle1⟩
  · rcases hlex j0 hw_eq.symm with hlt2 | ⟨heq2, _⟩
    · exact absurd (hlt1.trans hlt2) (lt_irrefl _)
    · linarith
  · rcases hlex j0 hw_eq.symm with hlt2 | ⟨_, hle2⟩
    · linarith
    · exact le_antisymm hle2 hle1

/-- Deterministic convex subgradient oracle for `empRisk (scoLoss n) s`: adds the smooth
coordinate gradient `(2 * w j + scoLambda n) * empCoordMean n s j` to `0` when `∀ j, w j < 0`,
and otherwise to `EuclideanSpace.single (scoActiveMaxIndex n s w _) 1`. -/
noncomputable def scoEmpSubgrad (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) : EuclideanSpace ℝ (Fin (scoDim n)) :=
  (WithLp.toLp 2 fun j ↦ (2 * w j + scoLambda n) * empCoordMean n s j) +
    if h : ∀ j : Fin (scoDim n), w j < 0 then 0
    else EuclideanSpace.single (scoActiveMaxIndex n s w (by push Not at h; exact h)) (1 : ℝ)

/-- Definitional unfolding of `scoEmpSubgrad`. -/
theorem scoEmpSubgrad_def (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (w : EuclideanSpace ℝ (Fin (scoDim n))) :
    scoEmpSubgrad n s w =
      (WithLp.toLp 2 fun j ↦ (2 * w j + scoLambda n) * empCoordMean n s j) +
        if h : ∀ j : Fin (scoDim n), w j < 0 then 0
        else EuclideanSpace.single
          (scoActiveMaxIndex n s w (by push Not at h; exact h)) (1 : ℝ) := (rfl)

/-- Coordinate formula for `scoEmpSubgrad` when every coordinate of `w` is strictly negative. -/
theorem scoEmpSubgrad_apply_of_forall_neg {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (h : ∀ j : Fin (scoDim n), w j < 0)
    (j : Fin (scoDim n)) :
    (scoEmpSubgrad n s w) j = (2 * w j + scoLambda n) * empCoordMean n s j := by
  rw [scoEmpSubgrad_def, dite_eq_left_of_eq_true (eq_true h), add_zero]

/-- Coordinate formula for `scoEmpSubgrad` when some coordinate of `w` is nonnegative. -/
theorem scoEmpSubgrad_apply_of_exists_nonneg {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (h : ∃ j : Fin (scoDim n), 0 ≤ w j)
    (j : Fin (scoDim n)) :
    (scoEmpSubgrad n s w) j =
      (2 * w j + scoLambda n) * empCoordMean n s j +
        if j = scoActiveMaxIndex n s w h then 1 else 0 := by
  have hnot : ¬ ∀ k : Fin (scoDim n), w k < 0 := fun hall ↦ let ⟨k, hk⟩ := h; (hall k).not_ge hk
  rw [scoEmpSubgrad_def, dite_eq_right_of_eq_false (eq_false hnot)]
  change (2 * w j + scoLambda n) * empCoordMean n s j +
      (EuclideanSpace.single (scoActiveMaxIndex n s w _) (1 : ℝ)) j = _
  rw [PiLp.single_apply]

/-- Subgradient certificate for `scoEmpSubgrad`: for all `n`, `s`, `w`, `v`,
`empRisk (scoLoss n) s w + ⟪scoEmpSubgrad n s w, v - w⟫_ℝ ≤ empRisk (scoLoss n) s v`. -/
theorem scoEmpSubgrad_mem_subdiff (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool)
    (w v : EuclideanSpace ℝ (Fin (scoDim n))) :
    empRisk (scoLoss n) s w + ⟪scoEmpSubgrad n s w, v - w⟫_ℝ ≤ empRisk (scoLoss n) s v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp0 : ∀ x, empRisk (scoLoss 0) s x = 0 := fun x ↦ by simp [empRisk_def]
    have hneg0 : ∀ j : Fin (scoDim 0), w j < 0 := fun j ↦
      Fin.elim0 ((by simp [scoDim_def] : scoDim 0 = 0) ▸ j)
    have hgrad0 : scoEmpSubgrad 0 s w = 0 := by
      ext j; rw [scoEmpSubgrad_apply_of_forall_neg hneg0 j]; simp [empCoordMean_def]
    rw [hemp0 w, hemp0 v, hgrad0, inner_zero_left, add_zero]
  · rw [empRisk_scoLoss_eq hn s w, empRisk_scoLoss_eq hn s v]
    let gSmooth : EuclideanSpace ℝ (Fin (scoDim n)) :=
      WithLp.toLp 2 fun j ↦ (2 * w j + scoLambda n) * empCoordMean n s j
    have hsmooth :
        ((∑ j : Fin (scoDim n), empCoordMean n s j * (w j) ^ 2) +
            scoLambda n * (∑ j : Fin (scoDim n), empCoordMean n s j * w j)) +
          ⟪gSmooth, v - w⟫_ℝ ≤
        (∑ j : Fin (scoDim n), empCoordMean n s j * (v j) ^ 2) +
          scoLambda n * (∑ j : Fin (scoDim n), empCoordMean n s j * v j) := by
      have hinner : ⟪gSmooth, v - w⟫_ℝ =
          ∑ j : Fin (scoDim n), empCoordMean n s j * (2 * w j + scoLambda n) * (v j - w j) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gSmooth, PiLp.sub_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      linarith [mul_nonneg (empCoordMean_nonneg n s j) (sq_nonneg (v j - w j))]
    have hmax :
        max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 +
          ⟪if h : ∀ j : Fin (scoDim n), w j < 0 then (0 : EuclideanSpace ℝ (Fin (scoDim n)))
            else EuclideanSpace.single (scoActiveMaxIndex n s w (by push Not at h; exact h)) 1,
            v - w⟫_ℝ ≤
        max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ v j) 0 := by
      by_cases hneg : ∀ j : Fin (scoDim n), w j < 0
      · rw [dite_eq_left_of_eq_true (eq_true hneg), inner_zero_left, add_zero]
        obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup'
          ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ (fun j ↦ w j)
        rw [max_eq_right (hj0 ▸ (hneg j0).le)]; exact le_max_right _ _
      · rw [dite_eq_right_of_eq_false (eq_false hneg)]
        have hex : ∃ j : Fin (scoDim n), 0 ≤ w j := by push Not at hneg; exact hneg
        let jStar := scoActiveMaxIndex n s w hex
        have hjStar_nonneg : 0 ≤ w jStar := hex.choose_spec.trans (le_scoActiveMaxIndex hex _)
        have hsup_eq : Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩
            (fun j ↦ w j) = w jStar :=
          le_antisymm (Finset.sup'_le _ _ fun j _ ↦ le_scoActiveMaxIndex hex j)
            (Finset.le_sup' (fun j ↦ w j) (Finset.mem_univ jStar))
        rw [hsup_eq, max_eq_left hjStar_nonneg, EuclideanSpace.inner_single_left,
          map_one, one_mul, PiLp.sub_apply]
        have hvw : w jStar + (v jStar - w jStar) = v jStar := by ring
        rw [hvw]
        exact (Finset.le_sup' (fun j ↦ v j) (Finset.mem_univ jStar)).trans (le_max_left _ _)
    have hsub : scoEmpSubgrad n s w = gSmooth +
        if h : ∀ j : Fin (scoDim n), w j < 0 then 0
        else EuclideanSpace.single (scoActiveMaxIndex n s w (by push Not at h; exact h)) 1 := rfl
    rw [hsub, inner_add_left]
    linarith

/-- Projected subgradient descent iterate at step `t`, initialized at `0`. -/
noncomputable def scoGDIterate (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    ℕ → EuclideanSpace ℝ (Fin (scoDim n))
  | 0 => 0
  | t + 1 => scoProj n (scoGDIterate n s t - scoEta n • scoEmpSubgrad n s (scoGDIterate n s t))

@[simp, grind =]
theorem scoGDIterate_zero (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoGDIterate n s 0 = 0 := (rfl)

@[simp, grind =]
theorem scoGDIterate_succ (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) (t : ℕ) :
    scoGDIterate n s (t + 1) =
      scoProj n (scoGDIterate n s t - scoEta n • scoEmpSubgrad n s (scoGDIterate n s t)) := (rfl)

/-- Every GD iterate belongs to `scoHypothesisBall n`. -/
theorem scoGDIterate_mem_ball (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) (t : ℕ) :
    scoGDIterate n s t ∈ scoHypothesisBall n := by
  cases t with | zero => simp | succ t => exact scoProj_mem_ball n _

/-- Projected GD algorithm output $\mathcal{A}(S) = \mathbf{W}^{\{T_n\}}$. -/
noncomputable def scoGDAlg (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    EuclideanSpace ℝ (Fin (scoDim n)) :=
  scoGDIterate n s (scoT n)

/-- Definitional unfolding of `scoGDAlg`. -/
theorem scoGDAlg_def (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoGDAlg n s = scoGDIterate n s (scoT n) := (rfl)

/-- `scoGDAlg n s` belongs to `scoHypothesisBall n`. -/
theorem scoGDAlg_mem_ball (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoGDAlg n s ∈ scoHypothesisBall n := scoGDIterate_mem_ball n s (scoT n)

private lemma good_coord_step_alg (a b r : ℝ) (t : ℕ) :
    b / 2 * (-1 + (1 - 2 * a * r) ^ t) -
        a * ((2 * (b / 2 * (-1 + (1 - 2 * a * r) ^ t)) + b) * r) =
      b / 2 * (-1 + (1 - 2 * a * r) ^ (t + 1)) := by
  rw [pow_succ]; ring

private lemma good_coord_bounds {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin (scoDim n) → Bool}
    {j : Fin (scoDim n)} (hj : scoBadCoord n s j = false) (t : ℕ) :
    let val := scoLambda n / 2 * (-1 + (1 - 2 * scoEta n * empCoordMean n s j) ^ t);
    -(scoLambda n / 2) < val ∧ val ≤ 0 ∧ (1 ≤ t → val < 0) := by
  have hη_pos : 0 < scoEta n := scoEta_pos hn
  have hη_lt : 2 * scoEta n < 1 := two_mul_scoEta_lt_one hn
  have hμ_pos : 0 < empCoordMean n s j := empCoordMean_pos_of_badCoord_false hn hj
  have hμ_le : empCoordMean n s j ≤ 1 := empCoordMean_le_one n s j
  have hlam_pos : 0 < scoLambda n := scoLambda_pos hn
  have hr_pos : 0 < 1 - 2 * scoEta n * empCoordMean n s j := by nlinarith
  have hr_lt : 1 - 2 * scoEta n * empCoordMean n s j < 1 := by nlinarith
  have hpow_pos : 0 < (1 - 2 * scoEta n * empCoordMean n s j) ^ t := pow_pos hr_pos t
  have hpow_le : (1 - 2 * scoEta n * empCoordMean n s j) ^ t ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
  refine ⟨by nlinarith, by nlinarith, fun ht ↦ ?_⟩
  have hpow_lt : (1 - 2 * scoEta n * empCoordMean n s j) ^ t < 1 :=
    pow_lt_one₀ hr_pos.le hr_lt (Nat.ne_of_gt ht)
  nlinarith

private lemma bad_neg_filter_eq {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool}
    {w : EuclideanSpace ℝ (Fin (scoDim n))}
    (hcard : (Finset.univ.filter fun j : Fin (scoDim n) ↦
      scoBadCoord n s j = true ∧ w j = -scoEta n).card = scoBadCount n s) :
    ∀ j : Fin (scoDim n), scoBadCoord n s j = true → w j = -scoEta n := by
  let Bset := Finset.univ.filter fun j : Fin (scoDim n) ↦ scoBadCoord n s j = true
  let Bneg := Finset.univ.filter fun j : Fin (scoDim n) ↦
    scoBadCoord n s j = true ∧ w j = -scoEta n
  have hsub : Bneg ⊆ Bset := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hcard_eq : Bset.card ≤ Bneg.card := (hcard.trans (scoBadCount_def n s).symm).ge
  have hset_eq : Bneg = Bset := Finset.eq_of_subset_of_card_le hsub hcard_eq
  intro j hj
  have hjB : j ∈ Bneg := hset_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  exact (Finset.mem_filter.mp hjB).2.2

private lemma norm_sq_le_of_coord_invariant {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} (hhi : (scoBadCount n s : ℝ) ≤ (scoT n : ℝ))
    {w : EuclideanSpace ℝ (Fin (scoDim n))}
    (hgood : ∀ j, scoBadCoord n s j = false → -(scoLambda n / 2) ≤ w j ∧ w j ≤ 0)
    (hbad : ∀ j, scoBadCoord n s j = true → w j = 0 ∨ w j = -scoEta n) :
    ‖w‖ ^ 2 ≤ 13 / 20 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin (scoDim n), (w j) ^ 2 ≤
      if scoBadCoord n s j = true then scoEta n ^ 2 else scoLambda n ^ 2 / 4 := fun j ↦ by
    split_ifs with hbadj
    · rcases hbad j hbadj with h0 | hneg
      · rw [h0, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [hneg, neg_sq]
    · obtain ⟨hlo, hhi_w⟩ := hgood j (Bool.eq_false_iff.mpr hbadj); nlinarith
  have hsum_le : ∑ j : Fin (scoDim n), (w j) ^ 2 ≤
      ∑ j : Fin (scoDim n),
        (if scoBadCoord n s j = true then scoEta n ^ 2 else scoLambda n ^ 2 / 4) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  have hsplit : ∑ j : Fin (scoDim n),
        (if scoBadCoord n s j = true then scoEta n ^ 2 else scoLambda n ^ 2 / 4) ≤
      (scoBadCount n s : ℝ) * scoEta n ^ 2 + (scoDim n : ℝ) * (scoLambda n ^ 2 / 4) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← scoBadCount_def]
    have hcard_le : ((Finset.univ.filter fun j : Fin (scoDim n) ↦
        ¬scoBadCoord n s j = true).card : ℝ) ≤ (scoDim n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    gcongr
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hbad_bound : (scoBadCount n s : ℝ) * scoEta n ^ 2 ≤ 2 / 5 := by
    calc (scoBadCount n s : ℝ) * scoEta n ^ 2 ≤ (scoT n : ℝ) * scoEta n ^ 2 :=
          mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      _ = 2 / (5 * (n : ℝ)) := by
        rw [scoT_def, scoEta_sq hn]; push_cast; field_simp [hn_pos.ne']
      _ ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hgood_bound : (scoDim n : ℝ) * (scoLambda n ^ 2 / 4) ≤ 1 / 4 := by
    have heq : (scoDim n : ℝ) * (scoLambda n ^ 2 / 4) = (4 * (n : ℝ) ^ 2)⁻¹ := by
      calc (scoDim n : ℝ) * (scoLambda n ^ 2 / 4)
          = (scoLambda n ^ 2 * (scoDim n : ℝ)) / 4 := by ring
        _ = ((n : ℝ) ^ 2)⁻¹ / 4 := by rw [scoLambda_sq_mul_scoDim hn]
        _ = (4 * (n : ℝ) ^ 2)⁻¹ := by ring
    rw [heq, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private lemma gd_invariant {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin (scoDim n) → Bool}
    (hlo : (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ))
    (hhi : (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)) :
    ∀ t : ℕ,
      (∀ j : Fin (scoDim n), scoBadCoord n s j = false →
        (scoGDIterate n s t) j =
          scoLambda n / 2 * (-1 + (1 - 2 * scoEta n * empCoordMean n s j) ^ t)) ∧
      (∀ j : Fin (scoDim n), scoBadCoord n s j = true →
        (scoGDIterate n s t) j = 0 ∨ (scoGDIterate n s t) j = -scoEta n) ∧
      (Finset.univ.filter fun j : Fin (scoDim n) ↦
        scoBadCoord n s j = true ∧ (scoGDIterate n s t) j = -scoEta n).card =
        min t (scoBadCount n s) := by
  classical
  have hbad_pos : 1 ≤ scoBadCount n s := by
    have hT2 : (2 : ℝ) ≤ (scoT n : ℝ) := by exact_mod_cast two_le_scoT hn
    exact_mod_cast (by linarith : (1 : ℝ) ≤ scoBadCount n s)
  intro t
  induction t with
  | zero =>
    refine ⟨fun j _ ↦ by simp, fun j _ ↦ Or.inl (by simp), ?_⟩
    simp only [Nat.zero_min, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, not_and]
    intro j _; simp [(scoEta_pos hn).ne']
  | succ t ih =>
    obtain ⟨ih_good, ih_bad, ih_card⟩ := ih
    let w := scoGDIterate n s t
    let w' := w - scoEta n • scoEmpSubgrad n s w
    have hgood_prev : ∀ j, scoBadCoord n s j = false → -(scoLambda n / 2) ≤ w j ∧ w j ≤ 0 :=
      fun j hj ↦ by
        rw [ih_good j hj]; have hb := good_coord_bounds hn hj t; exact ⟨hb.1.le, hb.2.1⟩
    by_cases ht_lt : t < scoBadCount n s
    · have hmin_eq : min t (scoBadCount n s) = t := Nat.min_eq_left ht_lt.le
      have hex_zero : ∃ j : Fin (scoDim n), scoBadCoord n s j = true ∧ w j = 0 := by
        let Bset := Finset.univ.filter fun j : Fin (scoDim n) ↦ scoBadCoord n s j = true
        let Bneg := Finset.univ.filter fun j : Fin (scoDim n) ↦
          scoBadCoord n s j = true ∧ w j = -scoEta n
        have hsub : Bneg ⊆ Bset := fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
        have hcard_lt : Bneg.card < Bset.card := by
          change (Finset.univ.filter fun j ↦
            scoBadCoord n s j = true ∧ w j = -scoEta n).card < scoBadCount n s
          rw [ih_card, hmin_eq]; exact ht_lt
        obtain ⟨j0, hj0_mem, hj0_nmem⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hcard_lt.ne (congrArg Finset.card heq)⟩)
        have hbad0 : scoBadCoord n s j0 = true := (Finset.mem_filter.mp hj0_mem).2
        rcases ih_bad j0 hbad0 with h0 | hneg
        · exact ⟨j0, hbad0, h0⟩
        · exact False.elim (hj0_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hbad0, hneg⟩))
      obtain ⟨j0, hj0_bad, hj0_zero⟩ := hex_zero
      have hex_nonneg : ∃ j : Fin (scoDim n), 0 ≤ w j := ⟨j0, hj0_zero.ge⟩
      let jStar := scoActiveMaxIndex n s w hex_nonneg
      have hjStar_val : w jStar = 0 := by
        refine le_antisymm ?_ (hj0_zero ▸ le_scoActiveMaxIndex hex_nonneg j0)
        by_cases hbad_star : scoBadCoord n s jStar = true
        · rcases ih_bad jStar hbad_star with h0 | hneg
          · exact h0.le
          · linarith [scoEta_pos hn]
        · exact (hgood_prev jStar (Bool.eq_false_iff.mpr hbad_star)).2
      have hjStar_bad : scoBadCoord n s jStar = true := by
        by_contra hne
        have hfalse := Bool.eq_false_iff.mpr hne
        rcases scoActiveMaxIndex_lex_min hex_nonneg (hj0_zero.trans hjStar_val.symm) with
            hlt | ⟨heq, _⟩ <;>
          linarith [empCoordMean_eq_zero_of_badCoord_true hj0_bad,
            empCoordMean_pos_of_badCoord_false hn hfalse]
      have hw'_good : ∀ j : Fin (scoDim n), scoBadCoord n s j = false →
          w' j = scoLambda n / 2 * (-1 + (1 - 2 * scoEta n * empCoordMean n s j) ^ (t + 1)) := by
        intro j hj
        have hj_ne : j ≠ jStar := fun h ↦ by rw [h, hjStar_bad] at hj; cases hj
        change w j - scoEta n * (scoEmpSubgrad n s w) j = _
        rw [scoEmpSubgrad_apply_of_exists_nonneg hex_nonneg j]
        dsimp only [jStar] at hj_ne
        simp only [hj_ne, ↓reduceIte, add_zero]
        rw [ih_good j hj]
        exact good_coord_step_alg (scoEta n) (scoLambda n) (empCoordMean n s j) t
      have hjStar_eq : scoActiveMaxIndex n s w hex_nonneg = jStar := rfl
      have hw'_bad : ∀ j : Fin (scoDim n), scoBadCoord n s j = true →
          w' j = 0 ∨ w' j = -scoEta n := fun j hj ↦ by
        change w j - scoEta n * (scoEmpSubgrad n s w) j = 0 ∨
          w j - scoEta n * (scoEmpSubgrad n s w) j = -scoEta n
        rw [scoEmpSubgrad_apply_of_exists_nonneg hex_nonneg j,
          empCoordMean_eq_zero_of_badCoord_true hj, mul_zero, zero_add]
        by_cases heq : j = jStar
        · rw [heq, hjStar_eq]; simp [hjStar_val]
        · have heq' : j ≠ scoActiveMaxIndex n s w hex_nonneg := heq
          simp only [heq', ↓reduceIte, mul_zero, sub_zero]
          exact ih_bad j hj
      have hnorm : ‖w'‖ ^ 2 ≤ 13 / 20 := norm_sq_le_of_coord_invariant hn hhi
        (fun j hj ↦ by
          rw [hw'_good j hj]; have hb := good_coord_bounds hn hj (t + 1); exact ⟨hb.1.le, hb.2.1⟩)
        hw'_bad
      have hstep : scoGDIterate n s (t + 1) = w' := by
        rw [scoGDIterate_succ]; exact scoProj_eq_self_of_norm_le_one (by nlinarith [norm_nonneg w'])
      refine ⟨fun j hj ↦ hstep ▸ hw'_good j hj, fun j hj ↦ hstep ▸ hw'_bad j hj, ?_⟩
      have hfilt_eq :
          (Finset.univ.filter fun j : Fin (scoDim n) ↦
            scoBadCoord n s j = true ∧ (scoGDIterate n s (t + 1)) j = -scoEta n) =
          insert jStar (Finset.univ.filter fun j : Fin (scoDim n) ↦
            scoBadCoord n s j = true ∧ w j = -scoEta n) := by
        ext j; rw [hstep]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        change (scoBadCoord n s j = true ∧ w j - scoEta n * (scoEmpSubgrad n s w) j = -scoEta n) ↔
          j = jStar ∨ (scoBadCoord n s j = true ∧ w j = -scoEta n)
        by_cases hbadj : scoBadCoord n s j = true
        · rw [scoEmpSubgrad_apply_of_exists_nonneg hex_nonneg j,
            empCoordMean_eq_zero_of_badCoord_true hbadj, mul_zero, zero_add]
          by_cases heq : j = jStar
          · rw [heq, hjStar_eq]; simp [hjStar_val, hjStar_bad]
          · have heq' : j ≠ scoActiveMaxIndex n s w hex_nonneg := heq
            simp [heq, heq', hbadj]
        · simp [hbadj, show j ≠ jStar from fun h ↦ hbadj (h ▸ hjStar_bad)]
      have hjStar_nmem : jStar ∉ Finset.univ.filter (fun j : Fin (scoDim n) ↦
          scoBadCoord n s j = true ∧ w j = -scoEta n) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _; rw [hjStar_val]; exact (neg_lt_zero.mpr (scoEta_pos hn)).ne'
      rw [hfilt_eq, Finset.card_insert_of_notMem hjStar_nmem, ih_card, hmin_eq,
        Nat.min_eq_left ht_lt]
    · have ht_ge : scoBadCount n s ≤ t := not_lt.mp ht_lt
      have ht_pos : 1 ≤ t := hbad_pos.trans ht_ge
      have hmin_eq : min t (scoBadCount n s) = scoBadCount n s := Nat.min_eq_right ht_ge
      have hall_bad_neg := bad_neg_filter_eq (hmin_eq ▸ ih_card)
      have hall_neg : ∀ j : Fin (scoDim n), w j < 0 := fun j ↦ by
        by_cases hbadj : scoBadCoord n s j = true
        · rw [hall_bad_neg j hbadj]; exact neg_lt_zero.mpr (scoEta_pos hn)
        · have hfalsej := Bool.eq_false_iff.mpr hbadj
          rw [ih_good j hfalsej]; exact (good_coord_bounds hn hfalsej t).2.2 ht_pos
      have hw'_good : ∀ j : Fin (scoDim n), scoBadCoord n s j = false →
          w' j = scoLambda n / 2 * (-1 + (1 - 2 * scoEta n * empCoordMean n s j) ^ (t + 1)) := by
        intro j hj
        change w j - scoEta n * (scoEmpSubgrad n s w) j = _
        rw [scoEmpSubgrad_apply_of_forall_neg hall_neg j, ih_good j hj]
        exact good_coord_step_alg (scoEta n) (scoLambda n) (empCoordMean n s j) t
      have hw'_bad : ∀ j : Fin (scoDim n), scoBadCoord n s j = true →
          w' j = -scoEta n := fun j hj ↦ by
        change w j - scoEta n * (scoEmpSubgrad n s w) j = -scoEta n
        rw [scoEmpSubgrad_apply_of_forall_neg hall_neg j,
          empCoordMean_eq_zero_of_badCoord_true hj, mul_zero, mul_zero, sub_zero]
        exact hall_bad_neg j hj
      have hnorm : ‖w'‖ ^ 2 ≤ 13 / 20 := norm_sq_le_of_coord_invariant hn hhi
        (fun j hj ↦ by
          rw [hw'_good j hj]; have hb := good_coord_bounds hn hj (t + 1); exact ⟨hb.1.le, hb.2.1⟩)
        (fun j hj ↦ Or.inr (hw'_bad j hj))
      have hstep : scoGDIterate n s (t + 1) = w' := by
        rw [scoGDIterate_succ]; exact scoProj_eq_self_of_norm_le_one (by nlinarith [norm_nonneg w'])
      refine ⟨fun j hj ↦ hstep ▸ hw'_good j hj, fun j hj ↦ hstep ▸ Or.inr (hw'_bad j hj), ?_⟩
      have hfilt_eq :
          (Finset.univ.filter fun j : Fin (scoDim n) ↦
            scoBadCoord n s j = true ∧ (scoGDIterate n s (t + 1)) j = -scoEta n) =
          Finset.univ.filter fun j : Fin (scoDim n) ↦ scoBadCoord n s j = true := by
        ext j; rw [hstep]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact hw'_bad j
      rw [hfilt_eq, ← scoBadCount_def, Nat.min_eq_right (ht_ge.trans (Nat.le_succ t))]

/-- Uniform squared-norm bound along the entire GD trajectory on `{T_n / 2 ≤ ‖B‖₀ ≤ T_n}`:
`‖scoGDIterate n s t‖ ^ 2 ≤ 13 / 20`. -/
theorem scoGDIterate_norm_sq_le {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin (scoDim n) → Bool}
    (hlo : (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ))
    (hhi : (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)) (t : ℕ) :
    ‖scoGDIterate n s t‖ ^ 2 ≤ 13 / 20 := by
  obtain ⟨hgood, hbad, _⟩ := gd_invariant hn hlo hhi t
  refine norm_sq_le_of_coord_invariant hn hhi (fun j hj ↦ ?_) hbad
  rw [hgood j hj]; have hb := good_coord_bounds hn hj t; exact ⟨hb.1.le, hb.2.1⟩

/-- Every GD iterate on `{T_n / 2 ≤ ‖B‖₀ ≤ T_n}` lies strictly inside the open unit ball:
`‖scoGDIterate n s t‖ < 1`. -/
theorem scoGDIterate_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Fin (scoDim n) → Bool}
    (hlo : (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ))
    (hhi : (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)) (t : ℕ) :
    ‖scoGDIterate n s t‖ < 1 := by
  have hsq := scoGDIterate_norm_sq_le hn hlo hhi t
  nlinarith [norm_nonneg (scoGDIterate n s t)]

/-- Exact closed-form coordinate formula for GD after `T_n` iterations (`\label{lem:GDdynamics}`)
on `{T_n / 2 ≤ ‖B‖₀ ≤ T_n}`. -/
theorem scoGDAlg_apply_of_badCount_mem_Icc {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool}
    (hlo : (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ))
    (hhi : (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)) (j : Fin (scoDim n)) :
    (scoGDAlg n s) j =
      if scoBadCoord n s j then -scoEta n
      else scoLambda n / 2 * (-1 + (1 - 2 * scoEta n * empCoordMean n s j) ^ scoT n) := by
  rw [scoGDAlg_def]
  obtain ⟨hgood, _, hcard⟩ := gd_invariant hn hlo hhi (scoT n)
  split_ifs with hbadj
  · exact bad_neg_filter_eq (Nat.min_eq_right (by exact_mod_cast hhi : scoBadCount n s ≤ scoT n) ▸
      hcard) j hbadj
  · exact hgood j (Bool.eq_false_iff.mpr hbadj)

end SubgradientAndGDDynamics

section Witness

/-- Domain-authentic non-vacuity witness at `n = 1` (plus strictly positive Chernoff bound at
`n = 5`) exercising all definitions and theorems in `LimitationsDynamics`. -/
theorem exists_nontrivial_limitationsDynamics_witness :
    Nontrivial (Fin (scoDim 1)) ∧
      Nontrivial (EuclideanSpace ℝ (Fin (scoDim 1))) ∧
      scoT 1 = 2 ∧ scoDim 1 = 3 ∧
      (∃ x : EuclideanSpace ℝ (Fin (scoDim 1)),
        1 < ‖x‖ ∧ scoProj 1 x ∈ scoHypothesisBall 1 ∧ ‖scoProj 1 x‖ = 1) ∧
      (∃ s₀ : Fin 1 → Fin (scoDim 1) → Bool,
        (scoT 1 : ℝ) / 2 ≤ (scoBadCount 1 s₀ : ℝ) ∧ (scoBadCount 1 s₀ : ℝ) ≤ (scoT 1 : ℝ) ∧
        (∀ v : EuclideanSpace ℝ (Fin (scoDim 1)),
          empRisk (scoLoss 1) s₀ 0 + ⟪scoEmpSubgrad 1 s₀ 0, v - 0⟫_ℝ ≤
            empRisk (scoLoss 1) s₀ v) ∧
        scoEmpSubgrad 1 s₀ 0 ≠ 0 ∧
        ‖scoGDAlg 1 s₀‖ ^ 2 ≤ 13 / 20 ∧ ‖scoGDAlg 1 s₀‖ < 1 ∧
        scoProj 1 (scoGDAlg 1 s₀) = scoGDAlg 1 s₀ ∧
        (scoGDAlg 1 s₀) ⟨0, by decide⟩ = -scoEta 1 ∧
        (scoGDAlg 1 s₀) ⟨1, by decide⟩ = scoLambda 1 / 2 * (-1 + (1 - 2 * scoEta 1) ^ 2) ∧
        (scoGDAlg 1 s₀) ⟨2, by decide⟩ = -scoEta 1 ∧
        (∃ z₁ : Fin (scoDim 1) → Bool,
          scoLoss 1 z₁ 0 = 0 ∧
          scoLoss 1 z₁ (scoGDAlg 1 s₀) < 0 ∧
          scoLoss 1 z₁ (scoGDAlg 1 s₀) ∈ Set.Icc (-1 / (1 : ℝ)) (2 + 1 / (1 : ℝ))) ∧
        (∃ z₂ : Fin (scoDim 1) → Bool, ∃ w₂ : EuclideanSpace ℝ (Fin (scoDim 1)),
          w₂ ∈ scoHypothesisBall 1 ∧ 2 < scoLoss 1 z₂ w₂ ∧
          scoLoss 1 z₂ w₂ ∈ Set.Icc (-1 / (1 : ℝ)) (2 + 1 / (1 : ℝ))) ∧
        |genError (scoDataMeasure 1) (scoLoss 1) s₀ (scoGDAlg 1 s₀)| ≤ 2 + 2 / (1 : ℝ)) ∧
      (1 - 2 * Real.exp (-(scoT 1 : ℝ) / 36) ≤
        (scoTrainMeasure 1).real
          {s | (scoT 1 : ℝ) / 2 ≤ (scoBadCount 1 s : ℝ) ∧
            (scoBadCount 1 s : ℝ) ≤ (scoT 1 : ℝ)} ∧
        0 < (scoTrainMeasure 1).real
          {s | (scoT 1 : ℝ) / 2 ≤ (scoBadCount 1 s : ℝ) ∧
            (scoBadCount 1 s : ℝ) ≤ (scoT 1 : ℝ)}) ∧
      (0 < 1 - 2 * Real.exp (-(scoT 5 : ℝ) / 36) ∧
        1 - 2 * Real.exp (-(scoT 5 : ℝ) / 36) ≤
          (scoTrainMeasure 5).real
            {s | (scoT 5 : ℝ) / 2 ≤ (scoBadCount 5 s : ℝ) ∧
              (scoBadCount 5 s : ℝ) ≤ (scoT 5 : ℝ)}) := by
  have hT1 : scoT 1 = 2 := by decide
  have hd1 : scoDim 1 = 3 := by decide
  have hntFin : Nontrivial (Fin (scoDim 1)) := ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  have hntE : Nontrivial (EuclideanSpace ℝ (Fin (scoDim 1))) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, by decide⟩ 1, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (scoDim 1)) ↦ x ⟨0, by decide⟩) h
      simp at h0⟩⟩
  let xOut : EuclideanSpace ℝ (Fin (scoDim 1)) := EuclideanSpace.single ⟨0, by decide⟩ 2
  have hxOut_norm : ‖xOut‖ = 2 := by
    have hsq : ‖xOut‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [xOut, PiLp.single_apply]
    nlinarith [norm_nonneg xOut]
  have hproj_norm : ‖scoProj 1 xOut‖ = 1 := by
    have hnot : ¬ ‖xOut‖ ≤ 1 := by linarith
    rw [scoProj_def]; split_ifs
    rw [norm_smul, hxOut_norm]; norm_num
  let j0 : Fin (scoDim 1) := ⟨0, by decide⟩
  let j1 : Fin (scoDim 1) := ⟨1, by decide⟩
  let j2 : Fin (scoDim 1) := ⟨2, by decide⟩
  have huniv1 : (Finset.univ : Finset (Fin (scoDim 1))) = {j0, j1, j2} := by
    ext j; fin_cases j <;> simp [j0, j1, j2]
  let s₀ : Fin 1 → Fin (scoDim 1) → Bool := fun _ j ↦ decide (j.1 = 1)
  have hbad0 : scoBadCoord 1 s₀ j0 = true := by rw [scoBadCoord_eq_true_iff]; intro _; simp [s₀, j0]
  have hbad1 : scoBadCoord 1 s₀ j1 = false := by
    rw [scoBadCoord_eq_false_iff]; exact ⟨0, by simp [s₀, j1]⟩
  have hbad2 : scoBadCoord 1 s₀ j2 = true := by rw [scoBadCoord_eq_true_iff]; intro _; simp [s₀, j2]
  have hcnt : scoBadCount 1 s₀ = 2 := by
    have hfilt : (Finset.univ.filter fun j : Fin (scoDim 1) ↦ scoBadCoord 1 s₀ j = true) =
        {j0, j2} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> simp [j0, j2, hbad0, hbad2]
    rw [scoBadCount_def, hfilt, Finset.card_pair (by decide)]
  have hlo : (scoT 1 : ℝ) / 2 ≤ (scoBadCount 1 s₀ : ℝ) := by rw [hT1, hcnt]; norm_num
  have hhi : (scoBadCount 1 s₀ : ℝ) ≤ (scoT 1 : ℝ) := by rw [hT1, hcnt]
  have hmean1 : empCoordMean 1 s₀ j1 = 1 := by simp [empCoordMean_def, s₀, j1]
  have hgd_j0 : (scoGDAlg 1 s₀) j0 = -scoEta 1 := by
    rw [scoGDAlg_apply_of_badCount_mem_Icc (by decide) hlo hhi j0]; simp [hbad0]
  have hgd_j1 : (scoGDAlg 1 s₀) j1 = scoLambda 1 / 2 * (-1 + (1 - 2 * scoEta 1) ^ 2) := by
    rw [scoGDAlg_apply_of_badCount_mem_Icc (by decide) hlo hhi j1]; simp [hbad1, hmean1, hT1]
  have hgd_j2 : (scoGDAlg 1 s₀) j2 = -scoEta 1 := by
    rw [scoGDAlg_apply_of_badCount_mem_Icc (by decide) hlo hhi j2]; simp [hbad2]
  have hsubg_ne : scoEmpSubgrad 1 s₀ 0 ≠ 0 := by
    intro h0
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin (scoDim 1)) ↦ v j1) h0
    rw [scoEmpSubgrad_apply_of_exists_nonneg ⟨j0, le_rfl⟩ j1] at hcomp
    have hlam : 0 < scoLambda 1 := scoLambda_pos (by decide)
    have hsplit : (if j1 = scoActiveMaxIndex 1 s₀ 0 ⟨j0, le_rfl⟩ then (1 : ℝ) else 0) ≥ 0 := by
      split_ifs <;> norm_num
    change (2 * (0 : ℝ) + scoLambda 1) * empCoordMean 1 s₀ j1 + _ = (0 : ℝ) at hcomp
    rw [hmean1] at hcomp; linarith
  let z₁ : Fin (scoDim 1) → Bool := fun j ↦ decide (j.1 = 1)
  have hz1_loss : scoLoss 1 z₁ (scoGDAlg 1 s₀) < 0 := by
    rw [scoLoss_eq_of_pos (by decide)]
    have hsum1 : ∑ j : Fin (scoDim 1), boolToZeroOne (z₁ j) * ((scoGDAlg 1 s₀) j) ^ 2 =
        ((scoGDAlg 1 s₀) j1) ^ 2 := by
      simp [huniv1, z₁, j0, j1, j2]
    have hsum2 : ∑ j : Fin (scoDim 1), (scoGDAlg 1 s₀) j * boolToZeroOne (z₁ j) =
        (scoGDAlg 1 s₀) j1 := by
      simp [huniv1, z₁, j0, j1, j2]
    have hgd_j1_bounds : -(scoLambda 1 / 2) < (scoGDAlg 1 s₀) j1 ∧ (scoGDAlg 1 s₀) j1 < 0 := by
      rw [hgd_j1]
      have hb := good_coord_bounds (n := 1) (by decide) hbad1 2
      rw [hmean1, mul_one] at hb; exact ⟨hb.1, hb.2.2 (by decide)⟩
    have hmax0 : max (Finset.univ.sup' ⟨⟨0, scoDim_pos (by decide)⟩, Finset.mem_univ _⟩
        fun j ↦ (scoGDAlg 1 s₀) j) 0 = 0 := by
      refine max_eq_right (Finset.sup'_le _ _ fun j _ ↦ ?_)
      have hη_pos : 0 < scoEta 1 := scoEta_pos (by decide)
      fin_cases j
      · exact hgd_j0 ▸ (neg_lt_zero.mpr hη_pos).le
      · exact hgd_j1_bounds.2.le
      · exact hgd_j2 ▸ (neg_lt_zero.mpr hη_pos).le
    rw [hsum1, hsum2, hmax0, add_zero]
    nlinarith [scoLambda_pos (n := 1) (by decide)]
  let z₂ : Fin (scoDim 1) → Bool := fun _ ↦ true
  let w₂ : EuclideanSpace ℝ (Fin (scoDim 1)) := EuclideanSpace.single j0 1
  have hw2_mem : w₂ ∈ scoHypothesisBall 1 := by
    rw [mem_scoHypothesisBall_iff]
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [w₂, PiLp.single_apply]
    nlinarith [norm_nonneg w₂]
  have hz2_loss : 2 < scoLoss 1 z₂ w₂ := by
    rw [scoLoss_eq_of_pos (by decide)]
    have hsum1 : ∑ j : Fin (scoDim 1), boolToZeroOne (z₂ j) * (w₂ j) ^ 2 = 1 := by
      simp [huniv1, z₂, w₂, j0, j1, j2, PiLp.single_apply]
    have hsum2 : ∑ j : Fin (scoDim 1), w₂ j * boolToZeroOne (z₂ j) = 1 := by
      simp [huniv1, z₂, w₂, j0, j1, j2, PiLp.single_apply]
    have hsup1 : 1 ≤ Finset.univ.sup' ⟨⟨0, scoDim_pos (by decide)⟩, Finset.mem_univ _⟩
        fun j ↦ w₂ j := by
      have hj0_val : w₂ j0 = 1 := by simp [w₂]
      exact hj0_val ▸ Finset.le_sup' (fun j ↦ w₂ j) (Finset.mem_univ j0)
    have hlam : 0 < scoLambda 1 := scoLambda_pos (by decide)
    rw [hsum1, hsum2]
    refine lt_of_lt_of_le (by linarith : (2 : ℝ) < 1 + scoLambda 1 * 1 + 1) ?_
    gcongr
    exact le_max_of_le_left (by simpa using hsup1)
  have hprob1_pos : 0 < (scoTrainMeasure 1).real
      {s | (scoT 1 : ℝ) / 2 ≤ (scoBadCount 1 s : ℝ) ∧
        (scoBadCount 1 s : ℝ) ≤ (scoT 1 : ℝ)} := by
    have hsing_pos : 0 < (scoTrainMeasure 1).real {s₀} := by
      have hsing_s₀ : ({s₀} : Set (Fin 1 → Fin (scoDim 1) → Bool)) =
          Set.univ.pi fun _ ↦ {s₀ 0} := by ext s; simp [Set.mem_pi, funext_iff]
      have hsing_row : ({s₀ 0} : Set (Fin (scoDim 1) → Bool)) =
          Set.univ.pi fun j ↦ {s₀ 0 j} := by ext z; simp [Set.mem_pi, funext_iff]
      rw [Measure.real, hsing_s₀, scoTrainMeasure_def, Measure.pi_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, pow_one, hsing_row, scoDataMeasure_def, Measure.pi_pi]
      simp_rw [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num [hd1]
    exact lt_of_lt_of_le hsing_pos (measureReal_mono fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]; exact ⟨hlo, hhi⟩)
  have h5_pos : 0 < 1 - 2 * Real.exp (-(scoT 5 : ℝ) / 36) := by
    have hT5 : (scoT 5 : ℝ) = 50 := by rw [scoT_def]; norm_num
    have hexp : 2 < Real.exp ((50 : ℝ) / 36) :=
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1).trans
        (Real.exp_lt_exp.mpr (by norm_num))
    rw [hT5, show -(50 : ℝ) / 36 = -((50 : ℝ) / 36) by ring, Real.exp_neg, sub_pos,
      mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨hntFin, hntE, hT1, hd1,
    ⟨xOut, by linarith, scoProj_mem_ball 1 xOut, hproj_norm⟩,
    ⟨s₀, hlo, hhi, scoEmpSubgrad_mem_subdiff 1 s₀ 0, hsubg_ne,
      scoGDIterate_norm_sq_le (by decide) hlo hhi (scoT 1),
      scoGDIterate_norm_lt_one (by decide) hlo hhi (scoT 1),
      scoProj_eq_self_of_norm_le_one
        (scoGDIterate_norm_lt_one (by decide) hlo hhi (scoT 1)).le,
      hgd_j0, hgd_j1, hgd_j2,
      ⟨z₁, scoLoss_zero 1 z₁, hz1_loss,
        by simpa using scoLoss_mem_Icc (n := 1) (by decide) z₁ (scoGDAlg_mem_ball 1 s₀)⟩,
      ⟨z₂, w₂, hw2_mem, hz2_loss,
        by simpa using scoLoss_mem_Icc (n := 1) (by decide) z₂ hw2_mem⟩,
      by simpa using abs_genError_scoLoss_le (n := 1) (by decide) s₀ (scoGDAlg_mem_ball 1 s₀)⟩,
    ⟨scoBadCount_prob_mem_Icc_ge (by decide), hprob1_pos⟩,
    ⟨h5_pos, scoBadCount_prob_mem_Icc_ge (by decide)⟩⟩

end Witness

end Papers.arxiv_2303_05369
