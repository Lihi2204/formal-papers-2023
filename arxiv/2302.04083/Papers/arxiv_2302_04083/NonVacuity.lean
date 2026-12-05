module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v1), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_04083.Corollaries
public import Papers.arxiv_2302_04083.GossipMixing
public import Papers.arxiv_2302_04083.SampleMoments

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Intended-Domain Non-Vacuity Witness for Multi-Client Stochastic DFedSAM-MGS

Constructs a concrete, genuinely non-degenerate Decentralized Federated Learning instance
(`m = 4` sparse cycle network, `d = 2` non-convex heterogeneous smooth objective, and
`Bool`-valued Bernoulli(1/2) mini-batch sampling on an infinite product probability space) and
verifies that all standing and local convergence hypotheses of `arXiv:2302.04083v1` (*Improving
the Model Consistency of Decentralized Federated Learning*) hold simultaneously.

## Main declarations

* `Papers.arxiv_2302_04083.cycle4Graph`, `Papers.arxiv_2302_04083.cycle4Matrix`,
  `Papers.arxiv_2302_04083.isGossipMatrix_cycle4`,
  `Papers.arxiv_2302_04083.spectralParam_cycle4_pos`,
  `Papers.arxiv_2302_04083.spectralParam_cycle4_lt_one`: sparse 4-client cycle topology,
  symmetric gossip matrix, and strictly interior spectral parameter `spectralParam ∈ (0, 1)`.
* `Papers.arxiv_2302_04083.nonVacuityDist`, `Papers.arxiv_2302_04083.nonVacuityMu`,
  `Papers.arxiv_2302_04083.nonVacuitySample`,
  `Papers.arxiv_2302_04083.isIIDSampleSchedule_nonVacuity`: Bernoulli(1/2) client sample laws
  and infinite-product IID sampling schedule.
* `Papers.arxiv_2302_04083.nonVacuityShift`, `Papers.arxiv_2302_04083.nonVacuityObj`,
  `Papers.arxiv_2302_04083.localObj_nonVacuityObj`,
  `Papers.arxiv_2302_04083.globalObj_nonVacuityObj`,
  `Papers.arxiv_2302_04083.isSampleLipschitzSmooth_nonVacuityObj`,
  `Papers.arxiv_2302_04083.hasBoundedVariance_nonVacuityObj`,
  `Papers.arxiv_2302_04083.nonVacuityObj_noise_eq_one`,
  `Papers.arxiv_2302_04083.homogeneityParam_nonVacuityObj`,
  `Papers.arxiv_2302_04083.isLowerBoundedBy_nonVacuityObj`,
  `Papers.arxiv_2302_04083.not_convexOn_nonVacuityObj`: 2D non-convex heterogeneous smooth
  stochastic loss with positive stochastic variance `1` and positive heterogeneity `1`.
* `Papers.arxiv_2302_04083.intended_domain_assumptions_joint`,
  `Papers.arxiv_2302_04083.intended_domain_convergence_joint`: joint verification of all
  assumptions, step-size compatibility conditions, finite-horizon convergence bound, and
  asymptotic `O(1 / √(K T) + 1 / T)` rate on this non-degenerate instance.

## Source correspondence

Instantiates the problem setting and assumptions in `main.tex`
(`arXiv:2302.04083v1`), Sections 3–4 (gossip-matrix specification at `main.tex:341-348`,
Definition `\label{noniid_para}` at `main.tex:350-356`, Assumption `\label{Lipschitzian_gradient}`
at `main.tex:358-363`, Assumption `\label{Bounded_variance}` at `main.tex:366-373`, and
Theorem `\label{th:conve_DFedSAM}` / Corollary `\label{co:mgs}` at `main.tex:382-488`).

## Formalization notes

None in this module; see `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`) for
statement discrepancies in the convergence bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal

/-! ### 1. Sparse 4-client cycle graph and symmetric gossip matrix -/

section Cycle4Gossip

/-- Sparse 4-client cycle graph `0 - 1 - 2 - 3 - 0` on `Fin 4`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem cycle4Graph_adj (i j : Fin 4) :
    cycle4Graph.Adj i j ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := by rfl

/-- The 4-client cycle graph is non-complete: `0` and `2` are distinct and non-adjacent. -/
theorem cycle4Graph_not_complete : (0 : Fin 4) ≠ 2 ∧ ¬ cycle4Graph.Adj 0 2 :=
  ⟨by decide, by rw [cycle4Graph_adj]; decide⟩

/-- Lazy symmetric random-walk gossip matrix on `cycle4Graph` (`1 / 2` on the diagonal, `1 / 4`
on cycle edges, and `0` on non-adjacent off-diagonal pairs). -/
def cycle4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 / 2 else if j = i + 1 ∨ i = j + 1 then 1 / 4 else 0

/-- Defining equation for `cycle4Matrix`. -/
theorem cycle4Matrix_def (i j : Fin 4) :
    cycle4Matrix i j =
      if i = j then 1 / 2 else if j = i + 1 ∨ i = j + 1 then 1 / 4 else 0 := by rfl

private theorem cycle4Matrix_mulVec (v : Fin 4 → ℝ) :
    (cycle4Matrix *ᵥ v) 0 = (1 / 2) * v 0 + (1 / 4) * v 1 + (1 / 4) * v 3 ∧
    (cycle4Matrix *ᵥ v) 1 = (1 / 4) * v 0 + (1 / 2) * v 1 + (1 / 4) * v 2 ∧
    (cycle4Matrix *ᵥ v) 2 = (1 / 4) * v 1 + (1 / 2) * v 2 + (1 / 4) * v 3 ∧
    (cycle4Matrix *ᵥ v) 3 = (1 / 4) * v 0 + (1 / 4) * v 2 + (1 / 2) * v 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cycle4Matrix_def, Fin.ext_iff]
  norm_num

private theorem cycle4Matrix_isSymm : cycle4Matrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycle4Matrix_def, Fin.ext_iff]

/-- `cycle4Matrix` satisfies all gossip-matrix conditions on the sparse graph `cycle4Graph`. -/
theorem isGossipMatrix_cycle4 : IsGossipMatrix cycle4Graph cycle4Matrix := by
  rw [isGossipMatrix_iff]
  refine ⟨?_, ?_, cycle4Matrix_isSymm, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [cycle4Matrix_def, Fin.ext_iff] <;> norm_num
  · intro i j
    refine ⟨fun ⟨hne, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hnot : ¬ (j = i + 1 ∨ i = j + 1) :=
        fun hor ↦ hadj ((cycle4Graph_adj i j).mpr ⟨hne, hor⟩)
      simp [cycle4Matrix_def, hne, hnot]
    · fin_cases i <;> fin_cases j <;> simp [cycle4Matrix_def, Fin.ext_iff] at h ⊢
  · intro v
    obtain ⟨h0, h1, h2, h3⟩ := cycle4Matrix_mulVec v
    constructor
    · intro hv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      have e0 := (congr_fun hv 0).trans h0
      have e1 := (congr_fun hv 1).trans h1
      have e2 := (congr_fun hv 2).trans h2
      have e3 := (congr_fun hv 3).trans h3
      exact ⟨v 0, funext fun i ↦ by fin_cases i <;> simp <;> linarith⟩
    · rintro ⟨c, rfl⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      ext i; fin_cases i <;> simp [h0, h1, h2, h3] <;> ring
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm,
        cycle4Matrix_isSymm.apply], fun x ↦ ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := cycle4Matrix_mulVec x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Pi.sub_apply, h0, h1, h2, h3]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2),
      sq_nonneg (x 2 - x 3), sq_nonneg (x 3 - x 0)]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm,
        cycle4Matrix_isSymm.apply], fun x hx ↦ ?_⟩
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      by_contra hle
      apply hx; ext i
      fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    obtain ⟨h0, h1, h2, h3⟩ := cycle4Matrix_mulVec x
    rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Pi.add_apply, h0, h1, h2, h3]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
      sq_nonneg (x 2 + x 3), sq_nonneg (x 3 + x 0)]

/-- The spectral parameter of `cycle4Matrix` is strictly positive (`cycle4Matrix` is not complete
consensus). -/
theorem spectralParam_cycle4_pos : 0 < spectralParam isGossipMatrix_cycle4 := by
  have hle : ‖cycle4Matrix - Matrix.completeConsensus (Fin 4)‖ ≤
      spectralParam isGossipMatrix_cycle4 := by
    simpa using
      norm_gossipMatrix_pow_sub_completeConsensus_le isGossipMatrix_cycle4 (t := 1) le_rfl
  have hne : cycle4Matrix - Matrix.completeConsensus (Fin 4) ≠ 0 := fun h0 ↦ by
    have h02 := congr_fun (congr_fun h0 0) 2
    simp [cycle4Matrix_def, Matrix.completeConsensus_apply, Fin.ext_iff] at h02
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne) hle

/-- The spectral parameter of `cycle4Matrix` is strictly less than `1`. -/
theorem spectralParam_cycle4_lt_one : spectralParam isGossipMatrix_cycle4 < 1 :=
  spectralParam_lt_one isGossipMatrix_cycle4

end Cycle4Gossip

/-! ### 2. Bernoulli(1/2) client laws and infinite-product IID sampling schedule -/

section SampleSpace

/-- Fair Bernoulli(1/2) sample distribution on `Bool` shared across the `4` clients. -/
def nonVacuityDist (_ : Fin 4) : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Defining equation for `nonVacuityDist`. -/
theorem nonVacuityDist_def (i : Fin 4) :
    nonVacuityDist i =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- Each client sample distribution `nonVacuityDist i` is a probability measure. -/
instance instIsProbabilityMeasureNonVacuityDist (i : Fin 4) :
    IsProbabilityMeasure (nonVacuityDist i) := by
  refine ⟨?_⟩
  rw [nonVacuityDist_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Infinite product sample space `(ℕ × ℕ × Fin 4) → Bool` for all rounds, inner steps, and
clients. -/
abbrev nonVacuityOmega : Type := (ℕ × ℕ × Fin 4) → Bool

/-- Product probability measure on `nonVacuityOmega` with fair Bernoulli(1/2) marginals. -/
def nonVacuityMu : Measure nonVacuityOmega :=
  Measure.infinitePi (fun _ : ℕ × ℕ × Fin 4 ↦ nonVacuityDist 0)

/-- Defining equation for `nonVacuityMu`. -/
theorem nonVacuityMu_def :
    nonVacuityMu = Measure.infinitePi (fun _ : ℕ × ℕ × Fin 4 ↦ nonVacuityDist 0) := by rfl

/-- The product measure `nonVacuityMu` is a probability measure. -/
instance instIsProbabilityMeasureNonVacuityMu : IsProbabilityMeasure nonVacuityMu := by
  rw [nonVacuityMu_def]; infer_instance

/-- Coordinate projection random variable `ξ(t, k, i)(ω) = ω (t, k, i)` on `nonVacuityOmega`. -/
def nonVacuitySample (t k : ℕ) (i : Fin 4) (ω : nonVacuityOmega) : Bool := ω (t, k, i)

/-- Defining equation for `nonVacuitySample`. -/
theorem nonVacuitySample_def (t k : ℕ) (i : Fin 4) (ω : nonVacuityOmega) :
    nonVacuitySample t k i ω = ω (t, k, i) := by rfl

/-- The coordinate projections `nonVacuitySample` form an IID sample schedule under
`nonVacuityMu` with client marginals `nonVacuityDist`. -/
theorem isIIDSampleSchedule_nonVacuity :
    IsIIDSampleSchedule nonVacuityMu nonVacuityDist nonVacuitySample := by
  rw [isIIDSampleSchedule_iff]
  refine ⟨fun t k i ↦ measurable_pi_apply (t, k, i), fun t k i ↦ ?_, ?_⟩
  · have heq : nonVacuitySample t k i = fun ω : nonVacuityOmega ↦ ω (t, k, i) := rfl
    rw [heq, nonVacuityMu_def, Measure.infinitePi_map_eval, nonVacuityDist_def 0,
      nonVacuityDist_def i]
  · have heq :
        (fun (p : ℕ × ℕ × Fin 4) (ω : nonVacuityOmega) ↦ nonVacuitySample p.1 p.2.1 p.2.2 ω) =
        fun (p : ℕ × ℕ × Fin 4) (ω : nonVacuityOmega) ↦ id (ω p) := rfl
    rw [heq, nonVacuityMu_def]
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ × ℕ × Fin 4 ↦ nonVacuityDist 0) (X := fun _ (b : Bool) ↦ b)
      (fun _ ↦ measurable_id)

end SampleSpace

/-! ### 3. Two-dimensional heterogeneous non-convex smooth stochastic objectives -/

section ObjectiveAndProperties

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def e0 : E2 := EuclideanSpace.single 0 1
private def e1 : E2 := EuclideanSpace.single 1 1

@[simp] private theorem e0_ofLp_0 : e0.ofLp 0 = 1 := by simp [e0]
@[simp] private theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]
@[simp] private theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

/-- Client gradient-shift vectors `±e₀, ±e₁ ∈ ℝ²` with zero mean and unit Euclidean norm. -/
def nonVacuityShift (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then EuclideanSpace.single 0 (1 : ℝ)
  else if i = 1 then -EuclideanSpace.single 0 (1 : ℝ)
  else if i = 2 then EuclideanSpace.single 1 (1 : ℝ)
  else -EuclideanSpace.single 1 (1 : ℝ)

/-- Defining equation for `nonVacuityShift`. -/
theorem nonVacuityShift_def (i : Fin 4) :
    nonVacuityShift i =
      if i = 0 then EuclideanSpace.single 0 (1 : ℝ)
      else if i = 1 then -EuclideanSpace.single 0 (1 : ℝ)
      else if i = 2 then EuclideanSpace.single 1 (1 : ℝ)
      else -EuclideanSpace.single 1 (1 : ℝ) := by rfl

private theorem nonVacuityShift_eq (i : Fin 4) :
    nonVacuityShift i = if i = 0 then e0 else if i = 1 then -e0 else if i = 2 then e1 else -e1 :=
  nonVacuityShift_def i

private theorem norm_nonVacuityShift (i : Fin 4) : ‖nonVacuityShift i‖ = 1 := by
  fin_cases i <;> simp [nonVacuityShift_eq]

private theorem sum_nonVacuityShift : ∑ i : Fin 4, nonVacuityShift i = 0 := by
  rw [Fin.sum_univ_four]; simp [nonVacuityShift_eq]

/-- Two-dimensional stochastic client loss
`F_i(x; b) = (1 / 2) ‖x - c_i‖^2 + 2 sin(x₀) + (±1) sin(x₁)`. -/
def nonVacuityObj (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ‖x - nonVacuityShift i‖ ^ 2 + 2 * Real.sin (x.ofLp 0) +
    (if b then (1 : ℝ) else -1) * Real.sin (x.ofLp 1)

/-- Defining equation for `nonVacuityObj`. -/
theorem nonVacuityObj_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    nonVacuityObj i x b =
      (1 / 2 : ℝ) * ‖x - nonVacuityShift i‖ ^ 2 + 2 * Real.sin (x.ofLp 0) +
        (if b then (1 : ℝ) else -1) * Real.sin (x.ofLp 1) := by rfl

private theorem integrable_smul_dirac {E : Type*} [NormedAddCommGroup E]
    (b : Bool) (g : Bool → E) : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  (integrable_dirac (f := g) (a := b) eNorm_lt_top).smul_measure (by norm_num)

private theorem integral_nonVacuityDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂(nonVacuityDist 0) = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  rw [nonVacuityDist_def 0,
    integral_add_measure (integrable_smul_dirac true g) (integrable_smul_dirac false g),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring]

private theorem integrable_nonVacuityDist {E : Type*} [NormedAddCommGroup E]
    (i : Fin 4) (g : Bool → E) : Integrable g (nonVacuityDist i) := by
  rw [nonVacuityDist_def i]
  exact (integrable_smul_dirac true g).add_measure (integrable_smul_dirac false g)

/-- Closed-form expression for the expected local objective of `nonVacuityObj`. -/
theorem localObj_nonVacuityObj (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    localObj nonVacuityDist nonVacuityObj i x =
      (1 / 2 : ℝ) * ‖x - nonVacuityShift i‖ ^ 2 + 2 * Real.sin (x.ofLp 0) := by
  rw [localObj_apply, show nonVacuityDist i = nonVacuityDist 0 from by
    rw [nonVacuityDist_def i, nonVacuityDist_def 0], integral_nonVacuityDist]
  simp only [nonVacuityObj_def, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; ring

/-- Closed-form expression for the global objective `globalObj nonVacuityDist nonVacuityObj`. -/
theorem globalObj_nonVacuityObj (x : EuclideanSpace ℝ (Fin 2)) :
    globalObj nonVacuityDist nonVacuityObj x =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1 / 2 + 2 * Real.sin (x.ofLp 0) := by
  rw [globalObj_apply]
  simp_rw [localObj_nonVacuityObj]
  have hsum_shift : ∑ i : Fin 4, ‖x - nonVacuityShift i‖ ^ 2 = 4 * ‖x‖ ^ 2 + 4 := by
    have hsq : ∀ i : Fin 4,
        ‖x - nonVacuityShift i‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, nonVacuityShift i⟫ + 1 := fun i ↦ by
      rw [norm_sub_sq_real, norm_nonVacuityShift i, one_pow]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum,
      sum_nonVacuityShift, inner_zero_right, mul_zero, sub_zero]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_shift, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

private theorem hasGradientAt_add_e2 {f g : E2 → ℝ} {f' g' x : E2}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private theorem hasGradientAt_half_norm_sq_sub (c x : E2) :
    HasGradientAt (fun y : E2 ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) (x - c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun y : E2 ↦ ‖y - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
    simpa [ContinuousLinearMap.comp_id] using HasFDerivAt.norm_sq ((hasFDerivAt_id x).sub_const c)
  refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]; ring

private theorem hasGradientAt_sin_coord (a : ℝ) (r : Fin 2) (x : E2) :
    HasGradientAt (fun y : E2 ↦ a * Real.sin (y.ofLp r))
      ((a * Real.cos (x.ofLp r)) • EuclideanSpace.single r (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Lr : E2 →L[ℝ] ℝ := EuclideanSpace.proj r
  have hproj : HasFDerivAt (fun y : E2 ↦ y.ofLp r) Lr x :=
    (Lr.hasFDerivAt (x := x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine (((Real.hasDerivAt_sin (x.ofLp r)).const_mul a).comp_hasFDerivAt x hproj).congr_fderiv ?_
  ext v; simp [Lr, EuclideanSpace.inner_single_left]

private theorem hasGradientAt_nonVacuityObj (i : Fin 4) (b : Bool) (x : E2) :
    HasGradientAt (fun y : E2 ↦ nonVacuityObj i y b)
      ((x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0 +
        ((if b then (1 : ℝ) else -1) * Real.cos (x.ofLp 1)) • e1) x := by
  have heq : (fun y : E2 ↦ nonVacuityObj i y b) =
      fun y ↦ ((1 / 2 : ℝ) * ‖y - nonVacuityShift i‖ ^ 2 + 2 * Real.sin (y.ofLp 0)) +
        (if b then (1 : ℝ) else -1) * Real.sin (y.ofLp 1) :=
    funext fun y ↦ nonVacuityObj_def i y b
  rw [heq]
  exact hasGradientAt_add_e2
    (hasGradientAt_add_e2 (hasGradientAt_half_norm_sq_sub (nonVacuityShift i) x)
      (hasGradientAt_sin_coord 2 0 x))
    (hasGradientAt_sin_coord (if b then (1 : ℝ) else -1) 1 x)

private theorem sampleGrad_nonVacuityObj (i : Fin 4) (x : E2) (b : Bool) :
    sampleGrad nonVacuityObj i x b =
      (x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0 +
        ((if b then (1 : ℝ) else -1) * Real.cos (x.ofLp 1)) • e1 := by
  rw [sampleGrad_def]; exact (hasGradientAt_nonVacuityObj i b x).gradient

private theorem hasGradientAt_localObj_nonVacuityObj (i : Fin 4) (x : E2) :
    HasGradientAt (localObj nonVacuityDist nonVacuityObj i)
      ((x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0) x := by
  rw [show localObj nonVacuityDist nonVacuityObj i =
      fun y ↦ (1 / 2 : ℝ) * ‖y - nonVacuityShift i‖ ^ 2 + 2 * Real.sin (y.ofLp 0) from
    funext (localObj_nonVacuityObj i)]
  exact hasGradientAt_add_e2 (hasGradientAt_half_norm_sq_sub (nonVacuityShift i) x)
    (hasGradientAt_sin_coord 2 0 x)

private theorem gradient_localObj_nonVacuityObj (i : Fin 4) (x : E2) :
    gradient (localObj nonVacuityDist nonVacuityObj i) x =
      (x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0 :=
  (hasGradientAt_localObj_nonVacuityObj i x).gradient

private theorem hasGradientAt_globalObj_nonVacuityObj (x : E2) :
    HasGradientAt (globalObj nonVacuityDist nonVacuityObj)
      (x + (2 * Real.cos (x.ofLp 0)) • e0) x := by
  have heq : globalObj nonVacuityDist nonVacuityObj =
      fun y ↦ ((1 / 2 : ℝ) * ‖y - 0‖ ^ 2 + 2 * Real.sin (y.ofLp 0)) + 1 / 2 := by
    funext y; rw [globalObj_nonVacuityObj, sub_zero]; ring
  rw [heq, ← add_zero (x + (2 * Real.cos (x.ofLp 0)) • e0)]
  have h0 : HasGradientAt (fun y : E2 ↦ (1 / 2 : ℝ) * ‖y - 0‖ ^ 2) x x := by
    simpa [sub_zero] using hasGradientAt_half_norm_sq_sub 0 x
  exact hasGradientAt_add_e2 (hasGradientAt_add_e2 h0 (hasGradientAt_sin_coord 2 0 x))
    (hasGradientAt_const x (1 / 2 : ℝ))

private theorem gradient_globalObj_nonVacuityObj (x : E2) :
    gradient (globalObj nonVacuityDist nonVacuityObj) x =
      x + (2 * Real.cos (x.ofLp 0)) • e0 :=
  (hasGradientAt_globalObj_nonVacuityObj x).gradient

/-- The stochastic loss `nonVacuityObj` is samplewise `4`-Lipschitz gradient smooth. -/
theorem isSampleLipschitzSmooth_nonVacuityObj : IsSampleLipschitzSmooth nonVacuityObj 4 := by
  rw [isSampleLipschitzSmooth_iff]
  refine ⟨by norm_num, fun i b x ↦ (hasGradientAt_nonVacuityObj i b x).differentiableAt,
    fun i b x y ↦ ?_⟩
  rw [sampleGrad_nonVacuityObj, sampleGrad_nonVacuityObj, show
      ((x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0 +
          ((if b then (1 : ℝ) else -1) * Real.cos (x.ofLp 1)) • e1) -
        ((y - nonVacuityShift i) + (2 * Real.cos (y.ofLp 0)) • e0 +
          ((if b then (1 : ℝ) else -1) * Real.cos (y.ofLp 1)) • e1) =
      (x - y) + (2 * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))) • e0 +
        ((if b then (1 : ℝ) else -1) * (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1))) • e1 by
    simp only [sub_smul, mul_sub]; abel]
  have hcoord : ∀ r : Fin 2, |x.ofLp r - y.ofLp r| ≤ ‖x - y‖ := fun r ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) r
  have hcos0 := (Real.abs_cos_sub_cos_le (x.ofLp 0) (y.ofLp 0)).trans (hcoord 0)
  have hcos1 := (Real.abs_cos_sub_cos_le (x.ofLp 1) (y.ofLp 1)).trans (hcoord 1)
  have hsgn : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
  have htri1 := norm_add_le ((x - y) + (2 * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))) • e0)
    (((if b then (1 : ℝ) else -1) * (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1))) • e1)
  have htri2 := norm_add_le (x - y) ((2 * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))) • e0)
  have hn0 : ‖(2 * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0))) • e0‖ =
      2 * |Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)| := by
    simp only [norm_smul, Real.norm_eq_abs, norm_e0, mul_one, abs_mul]
    norm_num
  have hn1 : ‖((if b then (1 : ℝ) else -1) * (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1))) • e1‖ =
      |Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)| := by
    simp only [norm_smul, Real.norm_eq_abs, norm_e1, mul_one, abs_mul, hsgn, one_mul]
  linarith

/-- `nonVacuityObj` satisfies single-point bounded local and global variance with
`σ_l = 1` and `σ_g = 1`. -/
theorem hasBoundedVariance_nonVacuityObj :
    HasBoundedVariance nonVacuityDist nonVacuityObj 1 1 := by
  rw [hasBoundedVariance_iff]
  refine ⟨zero_le_one, zero_le_one, fun _ _ ↦ Measurable.of_discrete,
    fun i _ ↦ integrable_nonVacuityDist i _,
    fun i x ↦ (hasGradientAt_localObj_nonVacuityObj i x).differentiableAt,
    fun i x ↦ ⟨integrable_nonVacuityDist i _, ?_⟩,
    fun i x ↦ ⟨integrable_nonVacuityDist i _, ?_⟩, ?_⟩
  · rw [show nonVacuityDist i = nonVacuityDist 0 from rfl, integral_nonVacuityDist]
    simp only [sampleGrad_nonVacuityObj, gradient_localObj_nonVacuityObj, ↓reduceIte,
      Bool.false_eq_true]
    ext r; fin_cases r <;> simp <;> ring
  · rw [show nonVacuityDist i = nonVacuityDist 0 from rfl, integral_nonVacuityDist]
    have hdiff : ∀ b : Bool,
        ‖sampleGrad nonVacuityObj i x b -
            gradient (localObj nonVacuityDist nonVacuityObj i) x‖ ^ 2 =
          Real.cos (x.ofLp 1) ^ 2 := fun b ↦ by
      rw [sampleGrad_nonVacuityObj, gradient_localObj_nonVacuityObj, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, norm_e1, mul_one, sq_abs, mul_pow]
      cases b <;> norm_num
    rw [hdiff true, hdiff false, smul_eq_mul]
    linarith [Real.cos_sq_le_one (x.ofLp 1)]
  · rw [hasBoundedGlobalVariance_iff]
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    have hdiff : ∀ i : Fin 4,
        ‖gradient (localObj nonVacuityDist nonVacuityObj i) x -
            gradient (avgFun (localObj nonVacuityDist nonVacuityObj)) x‖ ^ 2 = 1 := fun i ↦ by
      rw [← globalObj_def, gradient_localObj_nonVacuityObj, gradient_globalObj_nonVacuityObj,
        show ((x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0) -
          (x + (2 * Real.cos (x.ofLp 0)) • e0) = -nonVacuityShift i by abel,
        norm_neg, norm_nonVacuityShift i, one_pow]
    simp_rw [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- At `x = 0`, the stochastic gradient variance at client `0` equals `1 > 0`, confirming genuine
stochastic gradient noise. -/
theorem nonVacuityObj_noise_eq_one :
    ∫ z, ‖sampleGrad nonVacuityObj 0 0 z -
      gradient (localObj nonVacuityDist nonVacuityObj 0) 0‖ ^ 2 ∂(nonVacuityDist 0) = 1 := by
  rw [integral_nonVacuityDist]
  have hdiff : ∀ b : Bool,
      ‖sampleGrad nonVacuityObj 0 0 b -
          gradient (localObj nonVacuityDist nonVacuityObj 0) 0‖ ^ 2 = 1 := fun b ↦ by
    rw [sampleGrad_nonVacuityObj, gradient_localObj_nonVacuityObj, add_sub_cancel_left]
    simp only [PiLp.zero_apply, Real.cos_zero, mul_one, norm_smul, Real.norm_eq_abs, norm_e1]
    cases b <;> norm_num
  rw [hdiff true, hdiff false]; norm_num

/-- Expected local objectives of `nonVacuityObj` are `4`-Lipschitz gradient smooth. -/
theorem isLipschitzSmooth_localObj_nonVacuityObj :
    IsLipschitzSmooth (localObj nonVacuityDist nonVacuityObj) 4 :=
  isLipschitzSmooth_localObj_of_sample isSampleLipschitzSmooth_nonVacuityObj
    hasBoundedVariance_nonVacuityObj

private theorem clientHomogeneity_range_eq_singleton (i : Fin 4) :
    (range fun x ↦ ‖gradient (localObj nonVacuityDist nonVacuityObj i) x -
      gradient (avgFun (localObj nonVacuityDist nonVacuityObj)) x‖) = {1} := by
  ext r; simp only [mem_range, mem_singleton_iff]
  have hval : ∀ x : E2, ‖gradient (localObj nonVacuityDist nonVacuityObj i) x -
      gradient (avgFun (localObj nonVacuityDist nonVacuityObj)) x‖ = 1 := fun x ↦ by
    rw [← globalObj_def, gradient_localObj_nonVacuityObj, gradient_globalObj_nonVacuityObj,
      show ((x - nonVacuityShift i) + (2 * Real.cos (x.ofLp 0)) • e0) -
        (x + (2 * Real.cos (x.ofLp 0)) • e0) = -nonVacuityShift i by abel,
      norm_neg, norm_nonVacuityShift i]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hval x, fun hr ↦ ⟨0, hr ▸ hval 0⟩⟩

/-- Expected local objectives of `nonVacuityObj` have bounded gradient homogeneity. -/
theorem hasBoundedHomogeneity_nonVacuityObj :
    HasBoundedHomogeneity (localObj nonVacuityDist nonVacuityObj) := by
  rw [hasBoundedHomogeneity_iff]
  intro i; rw [clientHomogeneity_range_eq_singleton i]; exact bddAbove_singleton

/-- The exact gradient homogeneity parameter of `localObj nonVacuityDist nonVacuityObj` is `1`. -/
theorem homogeneityParam_nonVacuityObj :
    homogeneityParam (localObj nonVacuityDist nonVacuityObj) = 1 := by
  rw [homogeneityParam_def]
  have hclient : ∀ i : Fin 4,
      clientHomogeneity (localObj nonVacuityDist nonVacuityObj) i = 1 := fun i ↦ by
    rw [clientHomogeneity_def, clientHomogeneity_range_eq_singleton i, csSup_singleton]
  simp_rw [hclient]; exact ciSup_const

/-- The global objective `globalObj nonVacuityDist nonVacuityObj` is bounded below by `-3 / 2`. -/
theorem isLowerBoundedBy_nonVacuityObj :
    IsLowerBoundedBy (globalObj nonVacuityDist nonVacuityObj) (-3 / 2) := by
  rw [isLowerBoundedBy_iff]
  intro x; rw [globalObj_nonVacuityObj]
  linarith [Real.neg_one_le_sin (x.ofLp 0), sq_nonneg ‖x‖]

/-- The global objective `globalObj nonVacuityDist nonVacuityObj` is genuinely non-convex on
`Set.univ`. -/
theorem not_convexOn_nonVacuityObj :
    ¬ ConvexOn ℝ Set.univ (globalObj nonVacuityDist nonVacuityObj) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : E2)) (mem_univ (Real.pi • e0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • (0 : E2) + (1 / 2 : ℝ) • (Real.pi • e0) = (Real.pi / 2) • e0 := by
    rw [smul_zero, zero_add, smul_smul]; congr 1; ring
  rw [hpt, globalObj_nonVacuityObj, globalObj_nonVacuityObj, globalObj_nonVacuityObj] at hmid
  simp only [PiLp.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, Real.sin_zero, PiLp.smul_apply, e0_ofLp_0, smul_eq_mul, mul_one,
    norm_smul, Real.norm_eq_abs, norm_e0, Real.sin_pi, Real.sin_pi_div_two] at hmid
  rw [abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)] at hmid
  have hpi_lt : Real.pi < 4 := by
    have hne : Real.pi / 2 ≠ 2 := fun h ↦ by
      have h0 := Real.cos_pi_div_two; rw [h] at h0; linarith [Real.cos_two_neg]
    linarith [lt_of_le_of_ne Real.pi_div_two_le_two hne]
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, hpi_lt]
  linarith

end ObjectiveAndProperties

/-! ### 4. Joint non-vacuity and step-size compatibility -/

section JointNonVacuity

private theorem exists_compatible_stepSize {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    let K : ℕ := 2
    let Q : ℕ := 2
    let L : ℝ := 4
    let η : ℝ := min (1 / 500) ((1 - lam ^ Q) / 256)
    0 < η ∧
    η * (K : ℝ) * L ≤ 1 / 10 ∧
    1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2) ≤ 1 ∧
    0 < paperDenom K L η := by
  intro K Q L η
  have hq0 : 0 ≤ lam ^ Q := pow_nonneg h0 Q
  have hq1 : lam ^ Q < 1 := pow_lt_one₀ h0 h1 (by decide)
  have h1q : 0 < 1 - lam ^ Q := sub_pos.mpr hq1
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos h1q (by norm_num))
  have hη_le1 : η ≤ 1 / 500 := min_le_left _ _
  have hη_le2 : η ≤ (1 - lam ^ Q) / 256 := min_le_right _ _
  refine ⟨hη_pos, by dsimp [K, L]; linarith, ?_, ?_⟩
  · have hpow_le : lam ^ (2 * Q) ≤ 1 := pow_le_one₀ h0 h1.le
    have hsq : η ^ 2 ≤ ((1 - lam ^ Q) / 256) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le2 2
    have hden_pos : 0 < (1 - lam ^ Q) ^ 2 := sq_pos_of_pos h1q
    calc 1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2)
        ≤ 1024 * ((1 - lam ^ Q) / 256) ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
            (1 / (1 - lam ^ Q) ^ 2) := by
          have h1a : η ^ 2 * (lam ^ (2 * Q) / (1 - lam ^ Q) ^ 2) ≤
              ((1 - lam ^ Q) / 256) ^ 2 * (1 / (1 - lam ^ Q) ^ 2) :=
            mul_le_mul hsq (div_le_div_of_nonneg_right hpow_le hden_pos.le)
              (by positivity) (by positivity)
          dsimp [K, L]; nlinarith
      _ = 1 := by
          dsimp [K, L]; field_simp [hden_pos.ne']; norm_num
  · rw [paperDenom_def]
    dsimp [K, L]
    have h3 : η ^ 3 ≤ (1 / 500) ^ 2 * η := by
      have hsq : η ^ 2 ≤ (1 / 500) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le1 2
      nlinarith
    have h2 : η ^ 2 ≤ (1 / 500) * η := by nlinarith
    linarith

/-- All standing and local convergence assumptions—including sparse non-complete cycle topology,
strictly interior spectral parameter `0 < λ < 1`, IID sampling, samplewise `4`-smoothness,
single-point bounded variance with strictly positive noise `1`, positive heterogeneity `1`,
lower boundedness, genuine non-convexity, and consensus initialization—hold jointly with an
explicit positive step size `η > 0` on one intended-domain Decentralized Federated Learning
instance. -/
theorem intended_domain_assumptions_joint :
    let K : ℕ := 2
    let Q : ℕ := 2
    let ρ : ℝ := 1 / 10
    let L : ℝ := 4
    let σ_l : ℝ := 1
    let σ_g : ℝ := 1
    let fStar : ℝ := -3 / 2
    let x₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := 0
    ∃ η : ℝ,
      (0 : Fin 4) ≠ 2 ∧ ¬ cycle4Graph.Adj 0 2 ∧
      0 < spectralParam isGossipMatrix_cycle4 ∧
      spectralParam isGossipMatrix_cycle4 < 1 ∧
      (∀ i : Fin 4, IsProbabilityMeasure (nonVacuityDist i)) ∧
      IsProbabilityMeasure nonVacuityMu ∧
      IsIIDSampleSchedule nonVacuityMu nonVacuityDist nonVacuitySample ∧
      IsSampleLipschitzSmooth nonVacuityObj L ∧
      IsLipschitzSmooth (localObj nonVacuityDist nonVacuityObj) L ∧
      HasBoundedVariance nonVacuityDist nonVacuityObj σ_l σ_g ∧
      0 < ∫ z, ‖sampleGrad nonVacuityObj 0 0 z -
        gradient (localObj nonVacuityDist nonVacuityObj 0) 0‖ ^ 2 ∂(nonVacuityDist 0) ∧
      HasBoundedHomogeneity (localObj nonVacuityDist nonVacuityObj) ∧
      0 < homogeneityParam (localObj nonVacuityDist nonVacuityObj) ∧
      HasHomogeneityBound (localObj nonVacuityDist nonVacuityObj)
        (homogeneityParam (localObj nonVacuityDist nonVacuityObj)) ∧
      IsLowerBoundedBy (globalObj nonVacuityDist nonVacuityObj) fStar ∧
      ¬ ConvexOn ℝ Set.univ (globalObj nonVacuityDist nonVacuityObj) ∧
      0 < η ∧
      0 < ρ ∧
      η * (K : ℝ) * L ≤ 1 / 10 ∧
      1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
        (spectralParam isGossipMatrix_cycle4 ^ (2 * Q) /
          (1 - spectralParam isGossipMatrix_cycle4 ^ Q) ^ 2) ≤ 1 ∧
      0 < paperDenom K L η ∧
      IsConsensusInit x₀ := by
  obtain ⟨hη0, hη1, hη2, hden⟩ := exists_compatible_stepSize
    (spectralParam_nonneg isGossipMatrix_cycle4) spectralParam_cycle4_lt_one
  refine ⟨min (1 / 500) ((1 - spectralParam isGossipMatrix_cycle4 ^ 2) / 256),
    cycle4Graph_not_complete.1, cycle4Graph_not_complete.2,
    spectralParam_cycle4_pos, spectralParam_cycle4_lt_one,
    instIsProbabilityMeasureNonVacuityDist, instIsProbabilityMeasureNonVacuityMu,
    isIIDSampleSchedule_nonVacuity, isSampleLipschitzSmooth_nonVacuityObj,
    isLipschitzSmooth_localObj_nonVacuityObj, hasBoundedVariance_nonVacuityObj, ?_,
    hasBoundedHomogeneity_nonVacuityObj, ?_,
    hasHomogeneityBound_homogeneityParam hasBoundedHomogeneity_nonVacuityObj,
    isLowerBoundedBy_nonVacuityObj, not_convexOn_nonVacuityObj,
    hη0, by norm_num, hη1, hη2, hden, isConsensusInit_zero⟩
  · rw [nonVacuityObj_noise_eq_one]; norm_num
  · rw [homogeneityParam_nonVacuityObj]; norm_num

/-- Instantiates both the finite-horizon convergence bound and the asymptotic
`O(1 / √(K T) + 1 / T)` rate corollary directly on the non-degenerate 4-client cycle,
`2`-dimensional non-convex stochastic instance, establishing joint satisfiability of the full
convergence conclusion. -/
theorem intended_domain_convergence_joint {T : ℕ} (hT : 1 ≤ T) :
    let K : ℕ := 2
    let Q : ℕ := 2
    let ρ : ℝ := 1 / 10
    let L : ℝ := 4
    let σ_l : ℝ := 1
    let σ_g : ℝ := 1
    let fStar : ℝ := -3 / 2
    let x₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := 0
    let η : ℝ := min (1 / 500) ((1 - spectralParam isGossipMatrix_cycle4 ^ Q) / 256)
    (Finset.range T).inf' ⟨0, Finset.mem_range.mpr hT⟩
        (expectedGradNormSq nonVacuityMu nonVacuityDist cycle4Matrix nonVacuityObj η ρ K Q
          nonVacuitySample x₀) ≤
      16 * (globalObj nonVacuityDist nonVacuityObj (avgModel x₀) - fStar) /
          (η * (K : ℝ) * (T : ℝ)) +
        36 * L ^ 2 * ρ ^ 2 + 32 * η * L * σ_l ^ 2 +
        144 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
        384 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2 +
        (spectralParam isGossipMatrix_cycle4 ^ (2 * Q) /
            (1 - spectralParam isGossipMatrix_cycle4 ^ Q) ^ 2) *
          (1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 4 * ρ ^ 2 +
           384 * η ^ 2 * (K : ℝ) * L ^ 2 * σ_l ^ 2 +
           1024 * η ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * σ_g ^ 2) ∧
    (fun S : ℕ ↦ if hS : 1 ≤ S then
        (Finset.Icc 1 S).inf' (Finset.nonempty_Icc.mpr hS)
          (expectedGradNormSq nonVacuityMu nonVacuityDist cycle4Matrix nonVacuityObj
            (1 / (L * Real.sqrt ((K : ℝ) * (S : ℝ))))
            (1 / Real.sqrt (S : ℝ)) K Q nonVacuitySample x₀)
      else 0) =O[Filter.atTop]
      fun S : ℕ ↦
        ((globalObj nonVacuityDist nonVacuityObj (avgModel x₀) - fStar) * L + σ_l ^ 2) /
          Real.sqrt ((K : ℝ) * (S : ℝ)) +
        ((K : ℝ) * (homogeneityParam (localObj nonVacuityDist nonVacuityObj) ^ 2 + σ_l ^ 2) +
          L ^ 2) / (S : ℝ) +
        phiMetric (spectralParam isGossipMatrix_cycle4) 4 Q *
          ((K : ℝ) * homogeneityParam (localObj nonVacuityDist nonVacuityObj) ^ 2 +
            σ_l ^ 2) / (S : ℝ) := by
  intro K Q ρ L σ_l σ_g fStar x₀ η
  obtain ⟨hη0, hη1, hη2, _⟩ := exists_compatible_stepSize
    (spectralParam_nonneg isGossipMatrix_cycle4) spectralParam_cycle4_lt_one
  refine ⟨?_, ?_⟩
  · exact dfedSAMMGS_convergence (by decide) (by decide) (by decide) hT isGossipMatrix_cycle4
      isConsensusInit_zero isSampleLipschitzSmooth_nonVacuityObj hasBoundedVariance_nonVacuityObj
      isLowerBoundedBy_nonVacuityObj isIIDSampleSchedule_nonVacuity (by norm_num [ρ]) hη0 hη1 hη2
  · exact dfedSAMMGS_rate_sqrt_inv (by decide) (by decide) (by decide) (by norm_num [L])
      one_pos isGossipMatrix_cycle4 isConsensusInit_zero isSampleLipschitzSmooth_nonVacuityObj
      hasBoundedVariance_nonVacuityObj hasBoundedHomogeneity_nonVacuityObj
      isLowerBoundedBy_nonVacuityObj isIIDSampleSchedule_nonVacuity
      (fun _ ↦ rfl) (fun _ ↦ by positivity)
      (Asymptotics.isBigO_refl (fun S : ℕ ↦ 1 / Real.sqrt (S : ℝ)) Filter.atTop)

end JointNonVacuity

end Papers.arxiv_2302_04083
