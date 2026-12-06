module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2306_07614.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sparse Signal Recovery via $L_{1/2}$ Regularization

Formalizes Section 4.2 (`\subsection{Signal recovery}`, lines 884–950) of Chenzheng Guo and Jing
Zhao, *"Two-step inertial Bregman proximal alternating linearized minimization algorithm for
nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`, under standard Lean axioms: $L_0$ and
$L_{1/2}$ regularizers, semialgebraic KL regularity, split models `(4.2)`–`(4.3)` and coercivity,
anisotropic quadratic Bregman `x`-subproblem, and exact half-shrinkage `y`-subproblem.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_07614
open Filter Matrix MvPolynomial Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal
/-! ### Part 1: $L_0$ recovery problem, $L_{1/2}$ penalty, and quasi-norm (lines 886–893) -/
/-- Linear measurement constraint set `{x ∈ ℝ^m | A x = b}` of noiseless sparse recovery. -/
@[nolint defsWithUnderscore]
def lZeroConstraintSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) := {x | WithLp.toLp 2 (A *ᵥ x.ofLp) = b}
theorem lZeroConstraintSet_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : lZeroConstraintSet A b =
      {x | WithLp.toLp 2 (A *ᵥ x.ofLp) = b} := by rfl
@[simp, grind =] theorem mem_lZeroConstraintSet_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ lZeroConstraintSet A b ↔ WithLp.toLp 2 (A *ᵥ x.ofLp) = b := by rfl
/-- The linear constraint set `{x ∈ ℝ^m | A x = b}` is closed. -/
theorem isClosed_lZeroConstraintSet {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : IsClosed (lZeroConstraintSet A b) := by
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }
  exact isClosed_singleton.preimage (LinearMap.toContinuousLinearMap T).continuous
/-- Extended-real objective `‖x‖₀ + ι_{Ax = b}(x)` of the `L₀` signal-recovery problem. -/
@[nolint defsWithUnderscore]
def l0RecoveryObj {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((EuclideanSpace.l0Norm x : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (lZeroConstraintSet A b) x
theorem l0RecoveryObj_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) :
    l0RecoveryObj A b x = ((EuclideanSpace.l0Norm x : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (lZeroConstraintSet A b) x := by rfl
@[simp, grind =] theorem l0RecoveryObj_of_mem {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ lZeroConstraintSet A b) :
    l0RecoveryObj A b x = ((EuclideanSpace.l0Norm x : ℝ) : EReal) := by
  rw [l0RecoveryObj_def, VariationalAnalysis.charIndicator_of_mem hx, add_zero]
theorem l0RecoveryObj_of_notMem {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∉ lZeroConstraintSet A b) : l0RecoveryObj A b x = ⊤ := by
  rw [l0RecoveryObj_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]
/-- Equivalence between minimizing `EuclideanSpace.l0Norm` over `{x | A x = b}` and minimizing
`l0RecoveryObj A b` on `ℝ^m`. -/
theorem isMinOn_l0RecoveryObj_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ lZeroConstraintSet A b) :
    IsMinOn (l0RecoveryObj A b) Set.univ x ↔
      IsMinOn (fun z ↦ (EuclideanSpace.l0Norm z : ℝ)) (lZeroConstraintSet A b) x := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z _ ↦ ?_⟩
  · simpa only [l0RecoveryObj_of_mem hx, l0RecoveryObj_of_mem hz, EReal.coe_le_coe_iff] using
      h z (mem_univ z)
  · by_cases hz : z ∈ lZeroConstraintSet A b
    · simpa only [l0RecoveryObj_of_mem hx, l0RecoveryObj_of_mem hz, EReal.coe_le_coe_iff] using
        h z hz
    · rw [l0RecoveryObj_of_notMem hz]; exact le_top
/-- Whenever `{x | A x = b}` is nonempty, the `L₀` signal-recovery problem admits a minimizer. -/
theorem exists_isMinOn_l0Norm_of_nonempty {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} (hne : (lZeroConstraintSet A b).Nonempty) :
    ∃ xStar ∈ lZeroConstraintSet A b,
      IsMinOn (fun z ↦ (EuclideanSpace.l0Norm z : ℝ)) (lZeroConstraintSet A b) xStar := by
  classical
  have hne_nat : ∃ k : ℕ, ∃ x ∈ lZeroConstraintSet A b, EuclideanSpace.l0Norm x = k := by
    obtain ⟨x₀, hx₀⟩ := hne; exact ⟨EuclideanSpace.l0Norm x₀, x₀, hx₀, rfl⟩
  let kMin := Nat.find hne_nat
  obtain ⟨xStar, hxStar, hk⟩ := Nat.find_spec hne_nat
  refine ⟨xStar, hxStar, fun z hz ↦ Nat.cast_le.2 ?_⟩
  rw [hk]; exact Nat.find_min' hne_nat ⟨z, hz, rfl⟩
/-- The $L_{1/2}$ regularizer `‖y‖_{1/2}^{1/2} := ∑ᵢ |yᵢ|^{1/2}` on `EuclideanSpace ℝ (Fin m)`. -/
@[nolint defsWithUnderscore]
def lHalfPenalty {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ i : Fin m, |y i| ^ (1 / 2 : ℝ)
theorem lHalfPenalty_def {m : ℕ} : lHalfPenalty (m := m) = fun y ↦ ∑ i, |y i| ^ (1 / 2 : ℝ) := by
  rfl
@[simp, grind =] theorem lHalfPenalty_zero {m : ℕ} :
    lHalfPenalty (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [lHalfPenalty_def]
@[simp, grind =] theorem lHalfPenalty_neg {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    lHalfPenalty (-y) = lHalfPenalty y := by simp [lHalfPenalty_def]
theorem lHalfPenalty_smul {m : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lHalfPenalty (c • y) = |c| ^ (1 / 2 : ℝ) * lHalfPenalty y := by
  simp only [lHalfPenalty_def, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow (abs_nonneg c) (abs_nonneg (y i))
theorem lHalfPenalty_nonneg {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : 0 ≤ lHalfPenalty y :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (y i)) _
theorem lHalfPenalty_eq_zero_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    lHalfPenalty y = 0 ↔ y = 0 := by
  simp only [lHalfPenalty_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (y i)) _)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩; ext i; have hi := h i (Finset.mem_univ i)
  rwa [Real.rpow_eq_zero (abs_nonneg (y i)) (by norm_num), abs_eq_zero] at hi
theorem continuous_lHalfPenalty {m : ℕ} : Continuous (lHalfPenalty (m := m)) := by
  classical
  suffices ∀ s : Finset (Fin m),
      Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ i ∈ s, |y i| ^ (1 / 2 : ℝ)) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact Continuous.add
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) a).abs).rpow_const
        fun _ ↦ Or.inr (by positivity)) ih
theorem lHalfPenalty_add_le {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    lHalfPenalty (x + y) ≤ lHalfPenalty x + lHalfPenalty y := by
  simp only [lHalfPenalty_def, ← Finset.sum_add_distrib, PiLp.add_apply, ← Real.sqrt_eq_rpow]
  refine Finset.sum_le_sum fun i _ ↦ (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  nlinarith [Real.sq_sqrt (abs_nonneg (x i)), Real.sq_sqrt (abs_nonneg (y i)),
    abs_add_le (x i) (y i), Real.sqrt_nonneg |x i|, Real.sqrt_nonneg |y i|]
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mul_sum, sq]
  exact Finset.single_le_sum (fun j hj ↦ mul_nonneg (hf i hi) (hf j hj)) hi
/-- Euclidean norm lower bound `‖y‖ ^ (1 / 2) ≤ lHalfPenalty y`. -/
theorem rpow_half_norm_le_lHalfPenalty {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ (1 / 2 : ℝ) ≤ lHalfPenalty y := by
  have hl1 : ‖y‖ ≤ ∑ i : Fin m, |y i| := by
    nlinarith [norm_nonneg y, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (y i),
      show ‖y‖ ^ 2 ≤ (∑ i : Fin m, |y i|) ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]
        simpa only [Real.norm_eq_abs] using sum_sq_le_sq_sum Finset.univ fun i _ ↦ abs_nonneg (y i)]
  have hlhalf : ∑ i : Fin m, |y i| ≤ lHalfPenalty y ^ 2 := by
    rw [show (∑ i : Fin m, |y i|) = ∑ i : Fin m, (|y i| ^ (1 / 2 : ℝ)) ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg (y i))]]
    exact sum_sq_le_sq_sum Finset.univ fun i _ ↦ Real.rpow_nonneg (abs_nonneg (y i)) _
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt (hl1.trans hlhalf)).trans_eq (Real.sqrt_sq (lHalfPenalty_nonneg y))
/-- The $L_{1/2}$ quasi-norm `‖y‖_{1/2} := (∑ᵢ |yᵢ|^{1/2})^2` on `EuclideanSpace ℝ (Fin m)`. -/
@[nolint defsWithUnderscore]
def lHalfQuasiNorm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ℝ := lHalfPenalty y ^ 2
theorem lHalfQuasiNorm_def {m : ℕ} : lHalfQuasiNorm (m := m) = fun y ↦ lHalfPenalty y ^ 2 := by rfl
@[simp, grind =] theorem lHalfQuasiNorm_zero {m : ℕ} :
    lHalfQuasiNorm (0 : EuclideanSpace ℝ (Fin m)) = 0 := by simp [lHalfQuasiNorm_def]
theorem lHalfQuasiNorm_nonneg {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : 0 ≤ lHalfQuasiNorm y :=
  sq_nonneg _
theorem lHalfQuasiNorm_eq_zero_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} :
    lHalfQuasiNorm y = 0 ↔ y = 0 := by simp [lHalfQuasiNorm_def, lHalfPenalty_eq_zero_iff]
theorem lHalfQuasiNorm_smul {m : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    lHalfQuasiNorm (c • y) = |c| * lHalfQuasiNorm y := by
  simp only [lHalfQuasiNorm_def, lHalfPenalty_smul, mul_pow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (abs_nonneg c)]
theorem lHalfQuasiNorm_add_le {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    lHalfQuasiNorm (x + y) ≤ 2 * (lHalfQuasiNorm x + lHalfQuasiNorm y) := by
  simp only [lHalfQuasiNorm_def]; nlinarith [lHalfPenalty_add_le x y,
    lHalfPenalty_nonneg (x + y), sq_nonneg (lHalfPenalty x - lHalfPenalty y)]
theorem norm_le_lHalfQuasiNorm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ≤ lHalfQuasiNorm y := by
  have h := rpow_half_norm_le_lHalfPenalty y; rw [← Real.sqrt_eq_rpow] at h
  simpa [Real.sq_sqrt (norm_nonneg y), lHalfQuasiNorm_def] using
    pow_le_pow_left₀ (Real.sqrt_nonneg ‖y‖) h 2
private lemma lHalfPenalty_single {m : ℕ} (i₀ : Fin m) (t : ℝ) :
    lHalfPenalty (EuclideanSpace.single i₀ t) = |t| ^ (1 / 2 : ℝ) := by
  classical
  simp only [lHalfPenalty_def]; rw [Finset.sum_eq_single i₀]
  · simp [EuclideanSpace.single]
  · intro j _ hj; simp [EuclideanSpace.single, hj]
  · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀
/-- Nonconvexity of `lHalfPenalty` in positive ambient dimension `1 ≤ m`. -/
theorem not_convexOn_lHalfPenalty {m : ℕ} (hm : 1 ≤ m) :
    ¬ ConvexOn ℝ Set.univ (lHalfPenalty (m := m)) := by
  intro hconv; let i₀ : Fin m := ⟨0, hm⟩; let x := EuclideanSpace.single i₀ (4 : ℝ)
  have hmid := hconv.2 (mem_univ 0) (mem_univ x) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin m)) + (1 / 2 : ℝ) • x =
      EuclideanSpace.single i₀ 2 by
    ext j; by_cases hj : j = i₀ <;> simp [x, EuclideanSpace.single, hj]; norm_num,
    lHalfPenalty_zero, lHalfPenalty_single, lHalfPenalty_single] at hmid
  simp only [smul_eq_mul, mul_zero, zero_add, ← Real.sqrt_eq_rpow] at hmid
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at hmid; norm_num at hmid
/-- Nondifferentiability of `lHalfPenalty` at the origin in positive ambient dimension `1 ≤ m`. -/
theorem not_differentiableAt_lHalfPenalty_zero {m : ℕ} (hm : 1 ≤ m) :
    ¬ DifferentiableAt ℝ (lHalfPenalty (m := m)) 0 := by
  intro hdiff; let i₀ : Fin m := ⟨0, hm⟩; let e := EuclideanSpace.single i₀ (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hf0 : HasFDerivAt lHalfPenalty (fderiv ℝ lHalfPenalty 0) ((0 : ℝ) • e) := by
    simpa [zero_smul] using hdiff.hasFDerivAt
  have hlim := Metric.tendsto_nhds.1 (hf0.comp_hasDerivAt 0 hline).tendsto_slope_zero 1 one_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
  rcases hlim with ⟨δ, _, hball⟩
  let t : ℝ := min (δ / 2) (1 / 4); have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hte : ∀ s : ℝ, lHalfPenalty (s • e) = Real.sqrt |s| := fun s ↦ by
    rw [show s • e = EuclideanSpace.single i₀ s by
      ext j; by_cases hj : j = i₀ <;> simp [e, EuclideanSpace.single, hj],
      lHalfPenalty_single, ← Real.sqrt_eq_rpow]
  have hp := hball
    (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith [min_le_left (δ / 2) (1 / 4)])
    (mem_compl_singleton_iff.2 ht.ne')
  have hn := hball
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]; linarith [min_le_left (δ / 2) (1 / 4)])
    (mem_compl_singleton_iff.2 (neg_ne_zero.2 ht.ne'))
  simp only [Function.comp_apply, zero_add, zero_smul, lHalfPenalty_zero, sub_zero, smul_eq_mul,
    hte, abs_neg, abs_of_pos ht, Real.dist_eq, inv_neg, neg_mul] at hp hn
  have hrt_lt : Real.sqrt t < t := by
    simpa [inv_mul_lt_iff₀ ht] using (by linarith [(abs_lt.1 hp).2, (abs_lt.1 hn).1] :
      t⁻¹ * Real.sqrt t < 1)
  nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t, min_le_right (δ / 2) (1 / 4)]
/-! ### Part 2: Semialgebraicity and Kurdyka–Łojasiewicz regularity -/
/-- Each scaled $L_{1/2}$ coordinate map `z ↦ c * |zᵢ|^{1/2}` is semialgebraic in `EReal`. -/
theorem isSemialgebraicEReal_const_mul_coord_lHalf {k : ℕ} (c : ℝ) (i : Fin k) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin k → ℝ ↦ ((c * |z i| ^ (1 / 2 : ℝ) : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isSemialgebraicEReal_iff]; refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  have hgraph : {w : Fin (k + 1) → ℝ |
      ((c * |Fin.init w i| ^ (1 / 2 : ℝ) : ℝ) : EReal) = (w (Fin.last k) : EReal)} =
      {w : Fin (k + 1) → ℝ | 0 ≤ MvPolynomial.eval w (C c * X (Fin.last k))} ∩
        {w : Fin (k + 1) → ℝ | MvPolynomial.eval w
          (X (Fin.last k) ^ 4 - C (c ^ 4) * X (Fin.castSucc i) ^ 2) = 0} := by
    ext w; simp only [mem_inter_iff]
    change ((c * |Fin.init w i| ^ (1 / 2 : ℝ) : ℝ) : EReal) = (w (Fin.last k) : EReal) ↔
      0 ≤ MvPolynomial.eval w (C c * X (Fin.last k)) ∧
        MvPolynomial.eval w (X (Fin.last k) ^ 4 - C (c ^ 4) * X (Fin.castSucc i) ^ 2) = 0
    simp only [EReal.coe_eq_coe_iff, Fin.init_def, ← Real.sqrt_eq_rpow, map_sub, map_pow,
      map_mul, eval_X, eval_C]
    set x := w (Fin.castSucc i); set t := w (Fin.last k)
    refine ⟨fun ht ↦ ?_, fun ⟨hct, hpoly⟩ ↦ ?_⟩
    · rw [← ht]; refine ⟨by nlinarith [sq_nonneg c, Real.sqrt_nonneg |x|], ?_⟩
      rw [show (c * Real.sqrt |x|) ^ 4 - c ^ 4 * x ^ 2 =
          ((c * Real.sqrt |x|) ^ 2) ^ 2 - c ^ 4 * |x| ^ 2 by rw [sq_abs]; ring,
        mul_pow, Real.sq_sqrt (abs_nonneg x)]; ring
    · have ht2 : t ^ 2 = (c * Real.sqrt |x|) ^ 2 := by
        rw [show t ^ 2 = c ^ 2 * |x| by
          rcases mul_eq_zero.1 (show (t ^ 2 - c ^ 2 * |x|) * (t ^ 2 + c ^ 2 * |x|) = 0 by
            linear_combination hpoly + c ^ 4 * (sq_abs x).symm) with h | h
          · linarith
          · nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg c) (abs_nonneg x)],
          mul_pow, Real.sq_sqrt (abs_nonneg x)]
      rcases mul_eq_zero.1 (show (t - c * Real.sqrt |x|) * (t + c * Real.sqrt |x|) = 0 by
          linear_combination ht2) with hminus | hplus
      · linarith
      · have heq : t = -(c * Real.sqrt |x|) := by linarith
        rw [heq] at hct; rcases mul_eq_zero.1 (show c ^ 2 * Real.sqrt |x| = 0 by
            nlinarith [mul_nonneg (sq_nonneg c) (Real.sqrt_nonneg |x|)]) with hc0 | hr0
        · simp [sq_eq_zero_iff.1 hc0, heq]
        · simp [hr0, heq]
  rw [hgraph]; exact (TauCeti.isSemialgebraic_eval_nonneg _).inter
    (TauCeti.isSemialgebraic_eval_eq_zero _)
theorem isSemialgebraicEReal_const_mul_sum_lHalf {k : ℕ} (c : ℝ) (s : Finset (Fin k)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin k → ℝ ↦ ((c * ∑ i ∈ s, |z i| ^ (1 / 2 : ℝ) : ℝ) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Finset.sum_empty] using VariationalAnalysis.isSemialgebraicEReal_const (n := k) 0
  | insert a s ha ih =>
    rw [show (fun z : Fin k → ℝ ↦ ((c * ∑ i ∈ insert a s, |z i| ^ (1 / 2 : ℝ) : ℝ) : EReal)) =
        fun z ↦ ((c * |z a| ^ (1 / 2 : ℝ) : ℝ) : EReal) +
          ((c * ∑ i ∈ s, |z i| ^ (1 / 2 : ℝ) : ℝ) : EReal) by
      ext z; rw [Finset.sum_insert ha, mul_add, EReal.coe_add]]
    exact VariationalAnalysis.isSemialgebraicEReal_add
      (isSemialgebraicEReal_const_mul_coord_lHalf c a) ih
theorem isSemialgebraicEReal_const_mul_lHalfPenalty_comp_linearMap {k m : ℕ} (c : ℝ)
    (L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin k → ℝ ↦ ((c * lHalfPenalty (L z) : ℝ) : EReal)) :=
  VariationalAnalysis.isSemialgebraicEReal_comp_linearMap
    (isSemialgebraicEReal_const_mul_sum_lHalf c Finset.univ)
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap.comp L)
theorem isSubdiffKLFun_const_mul_lHalfPenalty {m : ℕ} (c : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun
      (fun y : EuclideanSpace ℝ (Fin m) ↦ ((c * lHalfPenalty y : ℝ) : EReal)) := by
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  exact VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e
    (isSemialgebraicEReal_const_mul_lHalfPenalty_comp_linearMap c e.toLinearMap)
/-- Full Kurdyka–Łojasiewicz regularity `IsKLFunction` of `y ↦ c * lHalfPenalty y`. -/
theorem isKLFunction_const_mul_lHalfPenalty {m : ℕ} (c : ℝ) :
    IsKLFunction (fun y : EuclideanSpace ℝ (Fin m) ↦ ((c * lHalfPenalty y : ℝ) : EReal)) :=
  (isKLFunction_iff_isSubdiffKLFun ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
    (EReal.continuous_coe_iff.2 (continuous_const.mul continuous_lHalfPenalty)).lowerSemicontinuous
  ).2 (isSubdiffKLFun_const_mul_lHalfPenalty c)
/-! ### Part 3: Models `(4.2)`–`(4.3)`, splitting equivalence, and coercivity (lines 891–900) -/
/-- Least-squares data-fidelity functional `(1 / 2) * ‖A x - b‖₂^2`. -/
@[nolint defsWithUnderscore]
def signalDataFit {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2
theorem signalDataFit_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    signalDataFit A b = fun x ↦ (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 := by rfl
@[simp, grind =] theorem signalDataFit_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    signalDataFit A b x = (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 := by rfl
theorem signalDataFit_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ signalDataFit A b x := by rw [signalDataFit_apply]; positivity
private lemma inner_mulVec_eq_transpose_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin m)) :
    ⟪r, WithLp.toLp 2 (A *ᵥ h.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ r.ofLp), h⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ i : Fin n, (∑ j : Fin m, A i j * h.ofLp j) * r.ofLp i
      = ∑ i : Fin n, ∑ j : Fin m, h.ofLp j * (A i j * r.ofLp i) := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin m, h.ofLp j * ∑ i : Fin n, A i j * r.ofLp i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
/-- Exact Hilbert gradient `Aᵀ (A x - b)` of `signalDataFit A b` at `x`. -/
theorem hasGradientAt_signalDataFit {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (signalDataFit A b) (WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp))) x := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 (A *ᵥ z.ofLp)
        map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_half_norm_sq (L x - b)).comp x (L.hasFDerivAt.sub_const b)).congr_fderiv ?_
  ext h; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]; exact inner_mulVec_eq_transpose_mulVec A (L x - b) h
@[simp] theorem gradient_signalDataFit {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    gradient (signalDataFit A b) x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp)) :=
  (hasGradientAt_signalDataFit A b x).gradient
private lemma contDiff_coord_eucl {m : ℕ} (j : Fin m) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) :=
  ((ContinuousLinearMap.proj (R := ℝ) j).comp
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap).contDiff
theorem contDiff_signalDataFit {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞ (signalDataFit A b) := by
  rw [show signalDataFit A b = fun x : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, (∑ j : Fin m, A i j * x j - b i) ^ 2 by
    ext x; rw [signalDataFit_apply, EuclideanSpace.norm_sq_eq]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]]
  exact ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ContDiff.pow (ContDiff.sub
    (ContDiff.sum fun j _ ↦ ContDiff.mul contDiff_const (contDiff_coord_eucl j))
    contDiff_const) 2)
/-- Unsplit $L_{1/2}$-regularized objective `(1 / 2) ‖A x - b‖₂^2 + η ‖x‖_{1/2}^{1/2}`. -/
@[nolint defsWithUnderscore]
def signalRecoveryObj42 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := signalDataFit A b x + η * lHalfPenalty x
theorem signalRecoveryObj42_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    signalRecoveryObj42 A b η = fun x ↦ signalDataFit A b x + η * lHalfPenalty x := by rfl
@[simp, grind =] theorem signalRecoveryObj42_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    signalRecoveryObj42 A b η x = signalDataFit A b x + η * lHalfPenalty x := by rfl
/-- Real-valued quadratic-penalty split signal-recovery objective. -/
@[nolint defsWithUnderscore]
def signalRecoverySplitReal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  signalDataFit A b x + (γ / 2) * ‖x - y‖ ^ 2 + η * lHalfPenalty y
theorem signalRecoverySplitReal_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) : signalRecoverySplitReal A b η γ =
      fun x y ↦ signalDataFit A b x + (γ / 2) * ‖x - y‖ ^ 2 + η * lHalfPenalty y := by rfl
@[simp, grind =] theorem signalRecoverySplitReal_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    signalRecoverySplitReal A b η γ x y =
      signalDataFit A b x + (γ / 2) * ‖x - y‖ ^ 2 + η * lHalfPenalty y := by rfl
/-- Extended-real joint split signal-recovery objective on the `ℓ₂` product space. -/
@[nolint defsWithUnderscore]
def signalRecoverySplitObj43 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) : EReal :=
  (signalRecoverySplitReal A b η γ z.ofLp.1 z.ofLp.2 : EReal)
theorem signalRecoverySplitObj43_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) : signalRecoverySplitObj43 A b η γ =
      fun z ↦ (signalRecoverySplitReal A b η γ z.ofLp.1 z.ofLp.2 : EReal) := by rfl
@[simp, grind =] theorem signalRecoverySplitObj43_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :
    signalRecoverySplitObj43 A b η γ z =
      (signalRecoverySplitReal A b η γ z.ofLp.1 z.ofLp.2 : EReal) := by rfl
theorem signalRecoverySplitObj43_eq_add {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :
    signalRecoverySplitObj43 A b η γ z = (signalDataFit A b z.ofLp.1 : EReal) +
      (((γ / 2) * ‖z.ofLp.1 - z.ofLp.2‖ ^ 2 : ℝ) : EReal) +
      ((η * lHalfPenalty z.ofLp.2 : ℝ) : EReal) := by
  rw [signalRecoverySplitObj43_apply, signalRecoverySplitReal_apply, EReal.coe_add, EReal.coe_add]
theorem signalRecoverySplitReal_diag {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    signalRecoverySplitReal A b η γ x x = signalRecoveryObj42 A b η x := by simp
theorem iInf_signalRecoverySplitReal_diag {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) :
    (⨅ x, signalRecoverySplitReal A b η γ x x) = ⨅ x, signalRecoveryObj42 A b η x := by
  simp_rw [signalRecoverySplitReal_diag]
/-- Joint coercivity of `signalRecoverySplitObj43 A b η γ` for all `A`, `b`, `0 < η`, `0 < γ`. -/
theorem isCoercive_signalRecoverySplitObj43 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) :
    VariationalAnalysis.IsCoercive (signalRecoverySplitObj43 A b η γ) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
  let M₀ : ℝ := max M 0; have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let Ry : ℝ := (M₀ / η) ^ 2; let Rx : ℝ := Ry + Real.sqrt (2 * M₀ / γ)
  refine ⟨Real.sqrt (Rx ^ 2 + Ry ^ 2), fun z hz ↦ ?_⟩
  set x : EuclideanSpace ℝ (Fin m) := z.ofLp.1; set y : EuclideanSpace ℝ (Fin m) := z.ofLp.2
  have hnorm_z : Rx ^ 2 + Ry ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have hz2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
    rwa [Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2] at hz2
  rw [signalRecoverySplitObj43_apply, EReal.coe_le_coe_iff, signalRecoverySplitReal_apply]
  have hdf := signalDataFit_nonneg A b x; by_cases hy : Ry ≤ ‖y‖
  · have h1 := ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hy)).trans
      (by simpa [Real.sqrt_eq_rpow] using rpow_half_norm_le_lHalfPenalty y)
    rw [div_le_iff₀ hη, mul_comm] at h1
    linarith [le_max_left M 0, show 0 ≤ (γ / 2) * ‖x - y‖ ^ 2 by positivity]
  · push Not at hy; have hRx : 0 ≤ Rx := by positivity
    have hx : Rx ≤ ‖x‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
    have hdiff : Real.sqrt (2 * M₀ / γ) ≤ ‖x - y‖ := by
      linarith [norm_sub_norm_le x y, show Rx = Ry + Real.sqrt (2 * M₀ / γ) from rfl]
    have hdiff_sq : 2 * M₀ / γ ≤ ‖x - y‖ ^ 2 := by
      simpa [Real.sq_sqrt (by positivity : 0 ≤ 2 * M₀ / γ)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    rw [div_le_iff₀ hγ] at hdiff_sq
    linarith [le_max_left M 0, mul_nonneg hη.le (lHalfPenalty_nonneg y)]
theorem isProperPotential_and_lowerSemicontinuous_signalRecoverySplitObj43 {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) :
    VariationalAnalysis.IsProperPotential (signalRecoverySplitObj43 A b η γ) ∧
      LowerSemicontinuous (signalRecoverySplitObj43 A b η γ) := by
  let clm := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (EReal.continuous_coe_iff.2 ?_).lowerSemicontinuous⟩
  exact (((contDiff_signalDataFit A b).continuous.comp clm.continuous.fst).add
    (continuous_const.mul (((clm.continuous.fst.sub clm.continuous.snd).norm).pow 2))).add
    (continuous_const.mul (continuous_lHalfPenalty.comp clm.continuous.snd))
/-- Full Kurdyka–Łojasiewicz regularity `IsKLFunction` of `signalRecoverySplitObj43 A b η γ`. -/
theorem isKLFunction_signalRecoverySplitObj43 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (η γ : ℝ) :
    IsKLFunction (signalRecoverySplitObj43 A b η γ) := by
  rcases isProperPotential_and_lowerSemicontinuous_signalRecoverySplitObj43 A b η γ with ⟨hp, hlsc⟩
  rw [isKLFunction_iff_isSubdiffKLFun hp hlsc]
  let e : (Fin (m + m) → ℝ) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w ↦ WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ w (Fin.castAdd m j),
          WithLp.toLp 2 fun j ↦ w (Fin.natAdd m j))
        invFun := fun z ↦ Fin.addCases z.ofLp.1.ofLp z.ofLp.2.ofLp
        left_inv := fun w ↦ funext (Fin.addCases Fin.addCases_left Fin.addCases_right)
        right_inv := fun _ ↦ by
          apply WithLp.ofLp_injective 2; ext j <;> dsimp only
          · exact Fin.addCases_left j
          · exact Fin.addCases_right j
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext j <;> rfl
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext j <;> rfl }
  let P : MvPolynomial (Fin (m + m)) ℝ :=
    C (1 / 2 : ℝ) * (∑ i : Fin n, (∑ j : Fin m, C (A i j) * X (Fin.castAdd m j) - C (b i)) ^ 2) +
      C (γ / 2) * ∑ j : Fin m, (X (Fin.castAdd m j) - X (Fin.natAdd m j)) ^ 2
  let projY : (Fin (m + m) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ w (Fin.natAdd m j),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
  have hcomp : signalRecoverySplitObj43 A b η γ ∘ e = fun w : Fin (m + m) → ℝ ↦
      (MvPolynomial.eval w P : EReal) + ((η * lHalfPenalty (projY w) : ℝ) : EReal) := by
    ext w; simp only [Function.comp_apply, signalRecoverySplitObj43_apply,
      signalRecoverySplitReal_apply, ← EReal.coe_add]; congr 1
    have hfit : signalDataFit A b (e w).ofLp.1 =
        (1 / 2) * ∑ i : Fin n, (∑ j : Fin m, A i j * w (Fin.castAdd m j) - b i) ^ 2 := by
      rw [signalDataFit_apply, EuclideanSpace.norm_sq_eq]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [e, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hdiff : ‖(e w).ofLp.1 - (e w).ofLp.2‖ ^ 2 =
        ∑ j : Fin m, (w (Fin.castAdd m j) - w (Fin.natAdd m j)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
    rw [hfit, hdiff, show (e w).ofLp.2 = projY w from rfl]
    simp [P, map_add, map_mul, map_sub, map_pow]
  rw [hcomp]; exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P)
    (isSemialgebraicEReal_const_mul_lHalfPenalty_comp_linearMap η projY)
/-! ### Part 4: Anisotropic quadratic Bregman generator and `x`-subproblem (lines 900–925) -/
/-- Anisotropic quadratic Bregman generator `(1 / 2) * (μ * ‖x‖₂^2 - ‖A x‖₂^2)`. -/
@[nolint defsWithUnderscore]
def anisotropicQuadGen {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * (μ * ‖x‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)
theorem anisotropicQuadGen_def {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    anisotropicQuadGen μ A =
      fun x ↦ (1 / 2) * (μ * ‖x‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) := by rfl
@[simp, grind =] theorem anisotropicQuadGen_apply {n m : ℕ} (μ : ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    anisotropicQuadGen μ A x =
      (1 / 2) * (μ * ‖x‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) := by rfl
/-- Unhalved quadratic form `⟪x, (μ I - Aᵀ A) x⟫ = μ ‖x‖₂^2 - ‖A x‖₂^2`. -/
@[nolint defsWithUnderscore]
def unhalvedAnisotropicQuadGen {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := 2 * anisotropicQuadGen μ A x
theorem unhalvedAnisotropicQuadGen_def {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    unhalvedAnisotropicQuadGen μ A = fun x ↦ 2 * anisotropicQuadGen μ A x := by rfl
@[simp, grind =] theorem unhalvedAnisotropicQuadGen_apply {n m : ℕ} (μ : ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    unhalvedAnisotropicQuadGen μ A x = 2 * anisotropicQuadGen μ A x := by rfl
/-- Exact Hilbert gradient `(μ I - Aᵀ A) x` of `anisotropicQuadGen μ A` at `x`. -/
theorem hasGradientAt_anisotropicQuadGen {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (anisotropicQuadGen μ A) (μ • x - WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)) x := by
  have hnorm : HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (1 / 2) * μ * ‖z‖ ^ 2)
      (μ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert (hasFDerivAt_half_norm_sq x).const_mul μ using 1
    · ext z; ring
    · ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hA : HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ^ 2) (WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)) x := by
    convert hasGradientAt_signalDataFit A 0 x using 1 <;> [ext z; skip] <;>
      simp [Matrix.mulVec_mulVec]
  rw [show anisotropicQuadGen μ A = fun z : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2) * μ * ‖z‖ ^ 2 - (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ^ 2 by ext z; simp; ring,
    hasGradientAt_iff_hasFDerivAt, map_sub]; exact hnorm.hasFDerivAt.sub hA.hasFDerivAt
@[simp] theorem gradient_anisotropicQuadGen {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    gradient (anisotropicQuadGen μ A) x = μ • x - WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp) :=
  (hasGradientAt_anisotropicQuadGen μ A x).gradient
theorem contDiff_anisotropicQuadGen {n m : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ContDiff ℝ ∞ (anisotropicQuadGen μ A) := by
  rw [show anisotropicQuadGen μ A = fun x : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2) * μ * (∑ j : Fin m, x j ^ 2) - signalDataFit A 0 x by
    ext x; rw [anisotropicQuadGen_apply, signalDataFit_apply, sub_zero, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]; ring]
  exact ContDiff.sub
    (ContDiff.mul contDiff_const (ContDiff.sum fun j _ ↦ ContDiff.pow (contDiff_coord_eucl j) 2))
    (contDiff_signalDataFit A 0)
theorem lipschitzWith_gradient_anisotropicQuadGen {n m : ℕ} (μ : ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (gradient (anisotropicQuadGen μ A)) := by
  let Mclm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ μ • x - WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)
        map_add' := fun x y ↦ by ext j; simp [Matrix.mulVec_add]; ring
        map_smul' := fun c x ↦ by ext j; simp [Matrix.mulVec_smul]; ring }
  refine ⟨‖Mclm‖₊, ?_⟩; rw [show gradient (anisotropicQuadGen μ A) = Mclm by ext x j; simp [Mclm]]
  exact Mclm.lipschitzWith
@[simp] theorem bregmanDivergence_anisotropicQuadGen {n m : ℕ} (μ : ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    bregmanDivergence (anisotropicQuadGen μ A) x y = anisotropicQuadGen μ A (x - y) := by
  rw [bregmanDivergence_eq_sub_inner_gradient
    (hasGradientAt_anisotropicQuadGen μ A y).differentiableAt, gradient_anisotropicQuadGen]
  have hinner : ⟪WithLp.toLp 2 ((Aᵀ * A) *ᵥ y.ofLp), x - y⟫_ℝ =
      ⟪WithLp.toLp 2 (A *ᵥ y.ofLp), WithLp.toLp 2 (A *ᵥ (x - y).ofLp)⟫_ℝ := by
    rw [← Matrix.mulVec_mulVec]
    exact (inner_mulVec_eq_transpose_mulVec A (WithLp.toLp 2 (A *ᵥ y.ofLp)) (x - y)).symm
  rw [inner_sub_left, inner_smul_left, hinner, anisotropicQuadGen_apply, anisotropicQuadGen_apply,
    anisotropicQuadGen_apply, show WithLp.toLp 2 (A *ᵥ (x - y).ofLp) =
      WithLp.toLp 2 (A *ᵥ x.ofLp) - WithLp.toLp 2 (A *ᵥ y.ofLp) by ext i; simp [Matrix.mulVec_sub],
    norm_sub_sq_real x y,
    norm_sub_sq_real (WithLp.toLp 2 (A *ᵥ x.ofLp)) (WithLp.toLp 2 (A *ᵥ y.ofLp)),
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm y x,
    real_inner_comm (WithLp.toLp 2 (A *ᵥ y.ofLp)) (WithLp.toLp 2 (A *ᵥ x.ofLp))]
  simp only [conj_trivial]; ring
/-- Strong convexity of `anisotropicQuadGen μ A` with modulus `μ - s`. -/
theorem strongConvexOn_anisotropicQuadGen {n m : ℕ} (μ s : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ x : EuclideanSpace ℝ (Fin m), ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ s * ‖x‖ ^ 2) :
    StrongConvexOn Set.univ (μ - s) (anisotropicQuadGen μ A) := by
  rw [strongConvexOn_iff_gradient_tangent_le convex_univ
    (fun z _ ↦ (hasGradientAt_anisotropicQuadGen μ A z).differentiableAt)]; intro x _ y _
  have hbreg := bregmanDivergence_eq_sub_inner_gradient
    (hasGradientAt_anisotropicQuadGen μ A y).differentiableAt x
  rw [bregmanDivergence_anisotropicQuadGen, anisotropicQuadGen_apply] at hbreg
  linarith [hA (x - y)]
/-- Objective of the two-step inertial Bregman `x`-subproblem for sparse signal recovery. -/
@[nolint defsWithUnderscore]
def signalXSubproblemObj {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (μ γ α₁k α₂k : ℝ) (xk xPrev xPrev2 yk x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  signalDataFit A b x + ⟪x, γ • (xk - yk)⟫_ℝ + bregmanDivergence (anisotropicQuadGen μ A) x xk +
    α₁k * ⟪x, xPrev - xk⟫_ℝ + α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ
theorem signalXSubproblemObj_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (μ γ α₁k α₂k : ℝ)
    (xk xPrev xPrev2 yk x : EuclideanSpace ℝ (Fin m)) :
    signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk x =
      signalDataFit A b x + ⟪x, γ • (xk - yk)⟫_ℝ + bregmanDivergence (anisotropicQuadGen μ A) x xk +
        α₁k * ⟪x, xPrev - xk⟫_ℝ + α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ := by rfl
/-- Explicit closed-form `x`-update for sparse signal recovery. -/
@[nolint defsWithUnderscore]
def signalXUpdate {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (μ γ α₁k α₂k : ℝ) (xk xPrev xPrev2 yk : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (1 / μ) • (μ • xk - WithLp.toLp 2 ((Aᵀ * A) *ᵥ xk.ofLp) + WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp) -
    γ • (xk - yk) + α₁k • (xk - xPrev) + α₂k • (xPrev - xPrev2))
theorem signalXUpdate_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (μ γ α₁k α₂k : ℝ) (xk xPrev xPrev2 yk : EuclideanSpace ℝ (Fin m)) :
    signalXUpdate A b μ γ α₁k α₂k xk xPrev xPrev2 yk =
      (1 / μ) • (μ • xk - WithLp.toLp 2 ((Aᵀ * A) *ᵥ xk.ofLp) + WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp) -
        γ • (xk - yk) + α₁k • (xk - xPrev) + α₂k • (xPrev - xPrev2)) := by rfl
private lemma signalXSubproblemObj_sub_eq_norm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : μ ≠ 0) (γ α₁k α₂k : ℝ)
    (xk xPrev xPrev2 yk x : EuclideanSpace ℝ (Fin m)) :
    signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk x -
      signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk
        (signalXUpdate A b μ γ α₁k α₂k xk xPrev xPrev2 yk) =
      (μ / 2) * ‖x - signalXUpdate A b μ γ α₁k α₂k xk xPrev xPrev2 yk‖ ^ 2 := by
  set u := signalXUpdate A b μ γ α₁k α₂k xk xPrev xPrev2 yk
  let rhs := μ • xk - WithLp.toLp 2 ((Aᵀ * A) *ᵥ xk.ofLp) +
    WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp) - γ • (xk - yk) + α₁k • (xk - xPrev) + α₂k • (xPrev - xPrev2)
  have hμu : μ • u = rhs := by
    change μ • ((1 / μ) • rhs) = rhs; rw [smul_smul, mul_one_div_cancel hμ, one_smul]
  have hexp : ∀ z : EuclideanSpace ℝ (Fin m),
      signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk z = (μ / 2) * ‖z‖ ^ 2 - ⟪z, rhs⟫_ℝ +
        ((1 / 2) * ‖b‖ ^ 2 + (μ / 2) * ‖xk‖ ^ 2 - (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ xk.ofLp)‖ ^ 2) :=
    fun z ↦ by
      rw [signalXSubproblemObj_def, bregmanDivergence_anisotropicQuadGen, signalDataFit_apply,
        anisotropicQuadGen_apply, show WithLp.toLp 2 (A *ᵥ (z - xk).ofLp) =
          WithLp.toLp 2 (A *ᵥ z.ofLp) - WithLp.toLp 2 (A *ᵥ xk.ofLp) by
            ext i; simp [Matrix.mulVec_sub],
        norm_sub_sq_real (WithLp.toLp 2 (A *ᵥ z.ofLp)) b, norm_sub_sq_real z xk,
        norm_sub_sq_real (WithLp.toLp 2 (A *ᵥ z.ofLp)) (WithLp.toLp 2 (A *ᵥ xk.ofLp)),
        show ⟪WithLp.toLp 2 (A *ᵥ z.ofLp), b⟫_ℝ = ⟪z, WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp)⟫_ℝ by
          rw [real_inner_comm, inner_mulVec_eq_transpose_mulVec A b z, real_inner_comm],
        show ⟪WithLp.toLp 2 (A *ᵥ z.ofLp), WithLp.toLp 2 (A *ᵥ xk.ofLp)⟫_ℝ =
            ⟪z, WithLp.toLp 2 ((Aᵀ * A) *ᵥ xk.ofLp)⟫_ℝ by
          rw [real_inner_comm, inner_mulVec_eq_transpose_mulVec A (WithLp.toLp 2 (A *ᵥ xk.ofLp)) z,
            Matrix.mulVec_mulVec, real_inner_comm],
        ← neg_sub xk xPrev, ← neg_sub xPrev xPrev2, inner_neg_right, inner_neg_right]
      simp only [rhs, inner_add_right, inner_sub_right, inner_smul_right]; ring
  rw [hexp x, hexp u, ← hμu, norm_sub_sq_real, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq]; ring
/-- For `0 < μ`, `signalXUpdate` is the unique global minimizer of `signalXSubproblemObj`. -/
theorem isMinOn_signalXSubproblemObj_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ) (γ α₁k α₂k : ℝ)
    (xk xPrev xPrev2 yk xNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk) Set.univ xNext ↔
      xNext = signalXUpdate A b μ γ α₁k α₂k xk xPrev xPrev2 yk := by
  set u := signalXUpdate A b μ γ α₁k α₂k xk xPrev xPrev2 yk
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun h x ↦ ?_⟩
  · have hle := hmin u
    have hsq := signalXSubproblemObj_sub_eq_norm_sq A b hμ.ne' γ α₁k α₂k xk xPrev xPrev2 yk xNext
    change signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk xNext -
      signalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk u = (μ / 2) * ‖xNext - u‖ ^ 2 at hsq
    exact sub_eq_zero.1
      (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))))
  · subst h
    linarith [signalXSubproblemObj_sub_eq_norm_sq A b hμ.ne' γ α₁k α₂k xk xPrev xPrev2 yk x,
      show 0 ≤ (μ / 2) * ‖x - u‖ ^ 2 by positivity]
/-- Objective of the `x`-subproblem with `unhalvedAnisotropicQuadGen` as Bregman generator. -/
@[nolint defsWithUnderscore]
def unhalvedSignalXSubproblemObj {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (μ γ α₁k α₂k : ℝ)
    (xk xPrev xPrev2 yk x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  signalDataFit A b x + ⟪x, γ • (xk - yk)⟫_ℝ +
    bregmanDivergence (unhalvedAnisotropicQuadGen μ A) x xk +
    α₁k * ⟪x, xPrev - xk⟫_ℝ + α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ
theorem unhalvedSignalXSubproblemObj_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (μ γ α₁k α₂k : ℝ)
    (xk xPrev xPrev2 yk x : EuclideanSpace ℝ (Fin m)) :
    unhalvedSignalXSubproblemObj A b μ γ α₁k α₂k xk xPrev xPrev2 yk x =
      signalDataFit A b x + ⟪x, γ • (xk - yk)⟫_ℝ +
        bregmanDivergence (unhalvedAnisotropicQuadGen μ A) x xk +
        α₁k * ⟪x, xPrev - xk⟫_ℝ + α₂k * ⟪x, xPrev2 - xPrev⟫_ℝ := by rfl
/-- Counterexample showing `signalXUpdate` fails for `unhalvedSignalXSubproblemObj`. -/
theorem not_isMinOn_unhalved_signalXSubproblem_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    (∀ x : EuclideanSpace ℝ (Fin 1), ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ 1 * ‖x‖ ^ 2) ∧
      ¬ IsMinOn (unhalvedSignalXSubproblemObj A b 2 (1 / 2) 0 0 x0 x0 x0 x0) Set.univ
          (signalXUpdate A b 2 (1 / 2) 0 0 x0 x0 x0 x0) := by
  dsimp only; refine ⟨fun x ↦ by simp [Matrix.one_mulVec], fun hmin ↦ ?_⟩
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hle := hmin (mem_univ (EuclideanSpace.single 0 (1 / 3)))
  have hbreg : ∀ z : EuclideanSpace ℝ (Fin 1),
      bregmanDivergence (unhalvedAnisotropicQuadGen 2 (1 : Matrix (Fin 1) (Fin 1) ℝ)) z 0 =
        ‖z‖ ^ 2 := fun z ↦ by
    rw [unhalvedAnisotropicQuadGen_def, bregmanDivergence_const_mul,
      bregmanDivergence_anisotropicQuadGen]; simp [Matrix.one_mulVec]; ring
  have hu : signalXUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) b 2 (1 / 2) 0 0 0 0 0 0 =
      EuclideanSpace.single 0 (1 / 2) := by
    ext i; fin_cases i; simp [signalXUpdate_def, b, Matrix.transpose_one, EuclideanSpace.single]
  have hval : ∀ c : ℝ, unhalvedSignalXSubproblemObj (1 : Matrix (Fin 1) (Fin 1) ℝ) b 2 (1 / 2)
      0 0 0 0 0 0 (EuclideanSpace.single 0 c) = (1 / 2) * (c - 1) ^ 2 + c ^ 2 := fun c ↦ by
    simp only [unhalvedSignalXSubproblemObj_def, hbreg, sub_zero, smul_zero, inner_zero_right,
      mul_zero, add_zero, signalDataFit_apply, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, b, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]; simp
  change unhalvedSignalXSubproblemObj 1 b 2 (1 / 2) 0 0 0 0 0 0
    (signalXUpdate 1 b 2 (1 / 2) 0 0 0 0 0 0) ≤
    unhalvedSignalXSubproblemObj 1 b 2 (1 / 2) 0 0 0 0 0 0 (EuclideanSpace.single 0 (1 / 3)) at hle
  rw [hu, hval (1 / 2), hval (1 / 3)] at hle; norm_num at hle
/-! ### Part 5: Half-shrinkage operator and closed-form `y`-subproblem (lines 926–945) -/
/-- Phase angle `arccos ((κ / 8) * (|a| / 3)^{-3/2})` of the $L_{1/2}$ half-shrinkage operator. -/
@[nolint defsWithUnderscore]
def halfShrinkageAngle (κ a : ℝ) : ℝ := Real.arccos ((κ / 8) * (|a| / 3) ^ (-(3 / 2 : ℝ)))
theorem halfShrinkageAngle_def (κ a : ℝ) :
    halfShrinkageAngle κ a = Real.arccos ((κ / 8) * (|a| / 3) ^ (-(3 / 2 : ℝ))) := by rfl
/-- Scalar half-shrinkage formula written with the threshold `(3 / 4) * κ^{2/3}`. -/
@[nolint defsWithUnderscore]
def paperHalfShrinkageScalar (κ a : ℝ) : ℝ := if (3 / 4) * κ ^ (2 / 3 : ℝ) < |a| then
    (2 * a / 3) * (1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * halfShrinkageAngle κ a)) else 0
theorem paperHalfShrinkageScalar_def (κ a : ℝ) : paperHalfShrinkageScalar κ a =
    if (3 / 4) * κ ^ (2 / 3 : ℝ) < |a| then
      (2 * a / 3) * (1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * halfShrinkageAngle κ a)) else 0 := by
  rfl
/-- Coordinatewise vector half-shrinkage operator with threshold `(3 / 4) * κ^{2/3}`. -/
@[nolint defsWithUnderscore]
def paperHalfShrinkage {m : ℕ} (κ : ℝ) (a : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ paperHalfShrinkageScalar κ (a i)
theorem paperHalfShrinkage_def {m : ℕ} (κ : ℝ) : paperHalfShrinkage (m := m) κ =
    fun a ↦ WithLp.toLp 2 fun i ↦ paperHalfShrinkageScalar κ (a i) := by rfl
@[simp, grind =] theorem paperHalfShrinkage_apply {m : ℕ} (κ : ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    paperHalfShrinkage κ a i = paperHalfShrinkageScalar κ (a i) := by rfl
/-- Exact jump threshold `(3 / 2^{5/3}) * κ^{2/3}` of the $L_{1/2}$ proximal operator. -/
@[nolint defsWithUnderscore]
def exactHalfShrinkageThreshold (κ : ℝ) : ℝ := (3 / (2 : ℝ) ^ (5 / 3 : ℝ)) * κ ^ (2 / 3 : ℝ)
theorem exactHalfShrinkageThreshold_def (κ : ℝ) :
    exactHalfShrinkageThreshold κ = (3 / (2 : ℝ) ^ (5 / 3 : ℝ)) * κ ^ (2 / 3 : ℝ) := by rfl
/-- Exact scalar $L_{1/2}$ half-shrinkage operator at `exactHalfShrinkageThreshold κ`. -/
@[nolint defsWithUnderscore]
def exactHalfShrinkageScalar (κ a : ℝ) : ℝ := if exactHalfShrinkageThreshold κ < |a| then
    (2 * a / 3) * (1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * halfShrinkageAngle κ a)) else 0
theorem exactHalfShrinkageScalar_def (κ a : ℝ) : exactHalfShrinkageScalar κ a =
    if exactHalfShrinkageThreshold κ < |a| then
      (2 * a / 3) * (1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * halfShrinkageAngle κ a)) else 0 := by
  rfl
@[simp, grind =] theorem exactHalfShrinkageScalar_zero_right {κ : ℝ} (hκ : 0 < κ) :
    exactHalfShrinkageScalar κ 0 = 0 := by
  rw [exactHalfShrinkageScalar_def, abs_zero, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_lt.2 (by rw [exactHalfShrinkageThreshold_def]; positivity))
/-- Exact coordinatewise vector $L_{1/2}$ half-shrinkage operator. -/
@[nolint defsWithUnderscore]
def exactHalfShrinkage {m : ℕ} (κ : ℝ) (a : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ exactHalfShrinkageScalar κ (a i)
theorem exactHalfShrinkage_def {m : ℕ} (κ : ℝ) : exactHalfShrinkage (m := m) κ =
    fun a ↦ WithLp.toLp 2 fun i ↦ exactHalfShrinkageScalar κ (a i) := by rfl
@[simp, grind =] theorem exactHalfShrinkage_apply {m : ℕ} (κ : ℝ)
    (a : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    exactHalfShrinkage κ a i = exactHalfShrinkageScalar κ (a i) := by rfl
/-- Scalar $L_{1/2}$ proximal objective `(1 / 2) * (t - a)^2 + (κ / 2) * |t|^{1/2}`. -/
@[nolint defsWithUnderscore]
def scalarHalfObj (κ a t : ℝ) : ℝ := (1 / 2) * (t - a) ^ 2 + (κ / 2) * |t| ^ (1 / 2 : ℝ)
theorem scalarHalfObj_def (κ a : ℝ) :
    scalarHalfObj κ a = fun t ↦ (1 / 2) * (t - a) ^ 2 + (κ / 2) * |t| ^ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem scalarHalfObj_apply (κ a t : ℝ) :
    scalarHalfObj κ a t = (1 / 2) * (t - a) ^ 2 + (κ / 2) * |t| ^ (1 / 2 : ℝ) := by rfl
theorem scalarHalfObj_zero (κ a : ℝ) : scalarHalfObj κ a 0 = (1 / 2) * a ^ 2 := by simp
private lemma rpow_neg_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(3 / 2 : ℝ))) ^ 2 = (x ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast (x ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hx,
    show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num, Real.rpow_neg hx,
    show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
private lemma le_one_of_sq_lt_one {z : ℝ} (h : z ^ 2 < 1) : z ≤ 1 := by nlinarith
private lemma cos_three_mul_sq_bounds {c z : ℝ} (hc : 1 / 2 ≤ c) (hz : 0 < z)
    (h3 : 4 * c ^ 3 - 3 * c = -z) :
    (z ^ 2 < 1 / 2 → 1 / 2 < c ^ 2) ∧ (1 / 2 < z ^ 2 → c ^ 2 < 1 / 2) := by
  have hc_pos : 0 < c := by linarith
  have hs_lt : c ^ 2 < 3 / 4 := by
    nlinarith [show c * (4 * c ^ 2 - 3) < 0 by
      linarith [hz, show c * (4 * c ^ 2 - 3) = -z by linear_combination h3]]
  have hq : 16 * (c ^ 2 - 1 / 4) * (c ^ 2 - 3 / 4) - 2 < 0 := by nlinarith
  have hf : z ^ 2 - 1 / 2 = (c ^ 2 - 1 / 2) * (16 * (c ^ 2 - 1 / 4) * (c ^ 2 - 3 / 4) - 2) := by
    linear_combination -(congrArg (· ^ 2) h3)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
private lemma activeBranch_properties {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < |a|)
    (hz1 : (κ / 8) * (|a| / 3) ^ (-(3 / 2 : ℝ)) ≤ 1) :
    let r : ℝ := Real.sqrt (|a| / 3); let φ : ℝ := halfShrinkageAngle κ a
    let α : ℝ := Real.pi / 3 - φ / 3; let u : ℝ := 2 * r * Real.cos α
    let tStar : ℝ := (2 * a / 3) * (1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * φ))
    let z : ℝ := (κ / 8) * (|a| / 3) ^ (-(3 / 2 : ℝ))
    0 < u ∧ |tStar| = u ^ 2 ∧
      scalarHalfObj κ a tStar = (1 / 2) * (u ^ 2 - |a|) ^ 2 + (κ / 2) * u ∧
      2 * u ^ 3 - 2 * |a| * u + κ / 2 = 0 ∧
      3 * u ^ 2 - 2 * |a| = 2 * |a| * (2 * Real.cos α ^ 2 - 1) ∧
      (z ^ 2 < 1 / 2 → 1 / 2 < Real.cos α ^ 2) ∧ (1 / 2 < z ^ 2 → Real.cos α ^ 2 < 1 / 2) := by
  dsimp only; set z := (κ / 8) * (|a| / 3) ^ (-(3 / 2 : ℝ)); set r := Real.sqrt (|a| / 3)
  set φ := halfShrinkageAngle κ a; set α := Real.pi / 3 - φ / 3; set u := 2 * r * Real.cos α
  set tStar := (2 * a / 3) * (1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * φ))
  have hφ_eq : φ = Real.arccos z := rfl; have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = |a| / 3 := Real.sq_sqrt (by positivity)
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hz_eq : z = (κ / 8) / r ^ 3 := by
    dsimp only [z]; rw [show |a| / 3 = r ^ (2 : ℝ) by rw [Real.rpow_two, hr_sq],
      ← Real.rpow_mul hr_pos.le, show (2 : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num,
      Real.rpow_neg hr_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hcos_φ : Real.cos φ = z := hφ_eq ▸ Real.cos_arccos (by linarith) hz1
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith [hφ_eq ▸ Real.arccos_le_pi z]
  have hα_pi3 : α ≤ Real.pi / 3 := by dsimp only [α]; linarith [hφ_eq ▸ Real.arccos_nonneg z]
  have hcos_ge : 1 / 2 ≤ Real.cos α := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn
      ⟨hα0, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_pi3
  have hu_pos : 0 < u := mul_pos (mul_pos (by norm_num) hr_pos) (by linarith)
  have h1cos : 1 + Real.cos (2 * Real.pi / 3 - (2 / 3) * φ) = 2 * Real.cos α ^ 2 := by
    rw [show 2 * Real.pi / 3 - (2 / 3) * φ = 2 * α by dsimp only [α]; ring, Real.cos_two_mul]; ring
  have hcos3α : 4 * Real.cos α ^ 3 - 3 * Real.cos α = -z := by
    rw [← Real.cos_three_mul, show 3 * α = Real.pi - φ by dsimp only [α]; ring,
      Real.cos_pi_sub, hcos_φ]
  have hu_sq : u ^ 2 = (4 * |a| / 3) * Real.cos α ^ 2 := by
    rw [show u ^ 2 = 4 * r ^ 2 * Real.cos α ^ 2 by dsimp only [u]; ring, hr_sq]; ring
  have hfactor : tStar = a * ((4 / 3) * Real.cos α ^ 2) := by dsimp only [tStar]; rw [h1cos]; ring
  have htStar_abs : |tStar| = u ^ 2 := by
    rw [hfactor, abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (sq_nonneg _)), hu_sq]; ring
  have hobj : scalarHalfObj κ a tStar = (1 / 2) * (u ^ 2 - |a|) ^ 2 + (κ / 2) * u := by
    rw [scalarHalfObj_apply, htStar_abs, ← Real.sqrt_eq_rpow, Real.sqrt_sq hu_pos.le]; congr 1
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · rw [hfactor, hu_sq, abs_of_neg ha_neg]; ring
    · exact absurd (by simp : |(0 : ℝ)| = 0) ha.ne'
    · rw [hfactor, hu_sq, abs_of_pos ha_pos]; ring
  have hcubic : 2 * u ^ 3 - 2 * |a| * u + κ / 2 = 0 := by
    rw [show 2 * u ^ 3 - 2 * |a| * u = 4 * r ^ 3 * (4 * Real.cos α ^ 3 - 3 * Real.cos α) by
      dsimp only [u]; rw [show |a| = 3 * r ^ 2 by linarith [hr_sq]]; ring,
      hcos3α, hz_eq]; field_simp [pow_ne_zero 3 hr_pos.ne']; ring
  rcases cos_three_mul_sq_bounds hcos_ge hz_pos hcos3α with ⟨hgt, hlt⟩
  exact ⟨hu_pos, htStar_abs, hobj, hcubic, by rw [hu_sq]; ring, hgt, hlt⟩
private lemma sq_sub_abs_le_sq_sub (t a : ℝ) : ((Real.sqrt |t|) ^ 2 - |a|) ^ 2 ≤ (t - a) ^ 2 := by
  rw [Real.sq_sqrt (abs_nonneg t)]
  nlinarith [sq_abs t, sq_abs a, abs_mul t a ▸ le_abs_self (t * a)]
/-- Global optimality of `exactHalfShrinkageScalar κ a` for `scalarHalfObj κ a` when `0 < κ`. -/
theorem isMinOn_scalarHalfObj_exactHalfShrinkageScalar {κ : ℝ} (hκ : 0 < κ) (a : ℝ) :
    IsMinOn (scalarHalfObj κ a) Set.univ (exactHalfShrinkageScalar κ a) := by
  rw [isMinOn_univ_iff, exactHalfShrinkageScalar_def]; split_ifs with hthresh
  · have hthresh_pos : 0 < exactHalfShrinkageThreshold κ := by
      rw [exactHalfShrinkageThreshold_def]; positivity
    have ha_pos : 0 < |a| := hthresh_pos.trans hthresh
    have hz2 : ((κ / 8) * (|a| / 3) ^ (-(3 / 2 : ℝ))) ^ 2 < 1 / 2 := by
      have hcube : (exactHalfShrinkageThreshold κ / 3) ^ 3 = κ ^ 2 / 32 := by
        rw [exactHalfShrinkageThreshold_def, show ((3 / (2 : ℝ) ^ (5 / 3 : ℝ)) *
            κ ^ (2 / 3 : ℝ) / 3) ^ 3 =
            (κ ^ (2 / 3 : ℝ)) ^ 3 / ((2 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 by ring,
          ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hκ.le,
          ← Real.rpow_mul (by norm_num), show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num,
          show (5 / 3 : ℝ) * (3 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        norm_num
      have hlt3 : κ ^ 2 / 32 < (|a| / 3) ^ 3 :=
        hcube ▸ pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      rw [mul_pow, rpow_neg_three_halves_sq (by positivity), ← div_eq_mul_inv,
        div_lt_iff₀ (by positivity)]; linarith
    rcases activeBranch_properties hκ ha_pos (le_one_of_sq_lt_one (by linarith)) with
      ⟨hu_pos, _, hobj_star, hcubic, hquad_id, hcos_gt, _⟩
    set uStar := 2 * Real.sqrt (|a| / 3) * Real.cos (Real.pi / 3 - halfShrinkageAngle κ a / 3)
    have h3u_pos : 0 < 3 * uStar ^ 2 - 2 * |a| := by
      rw [hquad_id]; exact mul_pos (by positivity) (by linarith [hcos_gt hz2])
    intro t; rw [hobj_star, scalarHalfObj_apply, ← Real.sqrt_eq_rpow]
    set u := Real.sqrt |t|; have hu_t_nn : 0 ≤ u := Real.sqrt_nonneg |t|
    linarith [sq_sub_abs_le_sq_sub t a, show ((1 / 2) * (u ^ 2 - |a|) ^ 2 + (κ / 2) * u) -
        ((1 / 2) * (uStar ^ 2 - |a|) ^ 2 + (κ / 2) * uStar) =
        (1 / 2) * (u - uStar) ^ 2 * (u ^ 2 + 2 * uStar * u + (3 * uStar ^ 2 - 2 * |a|)) by
      linear_combination (u - uStar) * hcubic, show 0 ≤ (1 / 2) * (u - uStar) ^ 2 *
        (u ^ 2 + 2 * uStar * u + (3 * uStar ^ 2 - 2 * |a|)) by positivity]
  · push Not at hthresh; intro t; rw [scalarHalfObj_zero, scalarHalfObj_apply, ← Real.sqrt_eq_rpow]
    set u := Real.sqrt |t|; have hu_nn : 0 ≤ u := Real.sqrt_nonneg |t|
    let c : ℝ := (κ / 2) ^ (1 / 3 : ℝ); have hc_pos : 0 < c := by positivity
    have hc3 : 2 * c ^ 3 = κ := by
      dsimp only [c]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]; ring
    have hc2 : 3 * c ^ 2 = 2 * exactHalfShrinkageThreshold κ := by
      dsimp only [c]; rw [exactHalfShrinkageThreshold_def, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
        Real.div_rpow hκ.le (by norm_num), show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hpoly : 0 ≤ (1 / 2) * u ^ 4 - |a| * u ^ 2 + (κ / 2) * u := by
      linarith [show (1 / 2) * u ^ 4 - (3 / 2) * c ^ 2 * u ^ 2 + c ^ 3 * u =
          (u / 2) * ((u - c) ^ 2 * (u + 2 * c)) by ring,
        show c ^ 3 * u = (κ / 2) * u by linear_combination (u / 2) * hc3,
        show 0 ≤ (u / 2) * ((u - c) ^ 2 * (u + 2 * c)) by positivity,
        mul_nonneg (show 0 ≤ 3 / 2 * c ^ 2 - |a| by linarith) (sq_nonneg u)]
    nlinarith [sq_abs a, sq_sub_abs_le_sq_sub t a]
/-- Proximal center of the two-step inertial `y`-subproblem for sparse signal recovery. -/
@[nolint defsWithUnderscore]
def signalYCenter {m : ℕ} (γ lam β₁k β₂k : ℝ)
    (xNext yk yPrev yPrev2 : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  yk + (1 / lam) • (γ • (xNext - yk) + β₁k • (yk - yPrev) + β₂k • (yPrev - yPrev2))
theorem signalYCenter_def {m : ℕ} (γ lam β₁k β₂k : ℝ)
    (xNext yk yPrev yPrev2 : EuclideanSpace ℝ (Fin m)) :
    signalYCenter γ lam β₁k β₂k xNext yk yPrev yPrev2 =
      yk + (1 / lam) • (γ • (xNext - yk) + β₁k • (yk - yPrev) + β₂k • (yPrev - yPrev2)) := by rfl
/-- Objective of the two-step inertial `y`-subproblem for sparse signal recovery. -/
@[nolint defsWithUnderscore]
def signalYSubproblemObj {m : ℕ} (η γ lam β₁k β₂k : ℝ)
    (xNext yk yPrev yPrev2 y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  η * lHalfPenalty y + ⟪y, γ • (yk - xNext)⟫_ℝ + (lam / 2) * ‖y - yk‖ ^ 2 +
    β₁k * ⟪y, yPrev - yk⟫_ℝ + β₂k * ⟪y, yPrev2 - yPrev⟫_ℝ
theorem signalYSubproblemObj_def {m : ℕ} (η γ lam β₁k β₂k : ℝ)
    (xNext yk yPrev yPrev2 y : EuclideanSpace ℝ (Fin m)) :
    signalYSubproblemObj η γ lam β₁k β₂k xNext yk yPrev yPrev2 y =
      η * lHalfPenalty y + ⟪y, γ • (yk - xNext)⟫_ℝ + (lam / 2) * ‖y - yk‖ ^ 2 +
        β₁k * ⟪y, yPrev - yk⟫_ℝ + β₂k * ⟪y, yPrev2 - yPrev⟫_ℝ := by rfl
theorem signalYSubproblemObj_eq_sum_scalarHalfObj {m : ℕ} (η γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (β₁k β₂k : ℝ) (xNext yk yPrev yPrev2 y : EuclideanSpace ℝ (Fin m)) :
    signalYSubproblemObj η γ lam β₁k β₂k xNext yk yPrev yPrev2 y = lam * (∑ i : Fin m,
        scalarHalfObj (2 * η / lam) (signalYCenter γ lam β₁k β₂k xNext yk yPrev yPrev2 i) (y i)) +
      (lam / 2) * (‖yk‖ ^ 2 - ‖signalYCenter γ lam β₁k β₂k xNext yk yPrev yPrev2‖ ^ 2) := by
  set c := signalYCenter γ lam β₁k β₂k xNext yk yPrev yPrev2
  have hlam_c : lam • c =
      lam • yk + γ • (xNext - yk) + β₁k • (yk - yPrev) + β₂k • (yPrev - yPrev2) := by
    ext i; simp only [c, signalYCenter_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; field_simp [hlam]; ring
  have hsum : lam * (∑ i : Fin m, scalarHalfObj (2 * η / lam) (c i) (y i)) =
      η * lHalfPenalty y + (lam / 2) * ‖y - c‖ ^ 2 := by
    rw [Finset.mul_sum, lHalfPenalty, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [scalarHalfObj_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; field_simp [hlam]
    ring
  rw [hsum, signalYSubproblemObj_def, norm_sub_sq_real y yk, norm_sub_sq_real y c,
    show (lam / 2) * (‖y‖ ^ 2 - 2 * ⟪y, c⟫_ℝ + ‖c‖ ^ 2) =
      (lam / 2) * ‖y‖ ^ 2 - ⟪y, lam • c⟫_ℝ + (lam / 2) * ‖c‖ ^ 2 by rw [inner_smul_right]; ring,
    hlam_c, ← neg_sub xNext yk, smul_neg, inner_neg_right, ← neg_sub yk yPrev, inner_neg_right,
    ← neg_sub yPrev yPrev2, inner_neg_right]
  simp only [inner_add_right, inner_smul_right]; ring
/-- Global optimality of `exactHalfShrinkage (2 * η / lam)` for `signalYSubproblemObj`. -/
theorem isMinOn_signalYSubproblemObj_exact {m : ℕ} {η : ℝ} (hη : 0 < η) (γ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (β₁k β₂k : ℝ) (xNext yk yPrev yPrev2 : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (signalYSubproblemObj η γ lam β₁k β₂k xNext yk yPrev yPrev2) Set.univ
      (exactHalfShrinkage (2 * η / lam) (signalYCenter γ lam β₁k β₂k xNext yk yPrev yPrev2)) := by
  rw [isMinOn_univ_iff]; intro y
  rw [signalYSubproblemObj_eq_sum_scalarHalfObj η γ hlam.ne' β₁k β₂k xNext yk yPrev yPrev2,
    signalYSubproblemObj_eq_sum_scalarHalfObj η γ hlam.ne' β₁k β₂k xNext yk yPrev yPrev2]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hlam.le) _
  rw [exactHalfShrinkage_apply]
  exact isMinOn_scalarHalfObj_exactHalfShrinkageScalar (div_pos (by positivity) hlam) _
    (mem_univ (y i))
/-- Counterexample showing unscaled parameter `η / lam` fails to minimize the `y`-subproblem. -/
theorem not_isMinOn_scalarHalfObj_unscaled_counterexample :
    ¬ IsMinOn (fun t : ℝ ↦ (1 / 2) * (t - 2) ^ 2 + |t| ^ (1 / 2 : ℝ)) Set.univ
        (paperHalfShrinkageScalar 1 2) ∧
      ¬ IsMinOn (fun t : ℝ ↦ (1 / 2) * (t - 2) ^ 2 + |t| ^ (1 / 2 : ℝ)) Set.univ
        (exactHalfShrinkageScalar 1 2) := by
  have hz_sq : ((1 / 8 : ℝ) * (|(2 : ℝ)| / 3) ^ (-(3 / 2 : ℝ))) ^ 2 = 27 / 512 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow,
      rpow_neg_three_halves_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
  have hthresh_ex : exactHalfShrinkageThreshold 1 < |(2 : ℝ)| := by
    rw [exactHalfShrinkageThreshold_def, Real.one_rpow, mul_one, abs_of_pos (by norm_num)]
    have hlt3 : (3 / 2 : ℝ) ^ (3 : ℝ) < ((2 : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), show (5 / 3 : ℝ) * 3 = (5 : ℕ) by norm_num,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (3 / 2 : ℝ) < (2 : ℝ) ^ (5 / 3 : ℝ) by
      by_contra hge
      linarith [Real.rpow_le_rpow (by positivity) (le_of_not_gt hge) (by norm_num : (0 : ℝ) ≤ 3)]]
  have hthresh_p : (3 / 4 : ℝ) * (1 : ℝ) ^ (2 / 3 : ℝ) < |(2 : ℝ)| := by
    rw [Real.one_rpow, abs_of_pos (by norm_num)]; norm_num
  have hp_eq : paperHalfShrinkageScalar 1 2 = exactHalfShrinkageScalar 1 2 := by
    rw [paperHalfShrinkageScalar_def, exactHalfShrinkageScalar_def,
      ite_eq_left_iff.2 fun h ↦ absurd hthresh_p h, ite_eq_left_iff.2 fun h ↦ absurd hthresh_ex h]
  suffices hnot : ¬ IsMinOn (fun t : ℝ ↦ (1 / 2) * (t - 2) ^ 2 + |t| ^ (1 / 2 : ℝ)) Set.univ
      (exactHalfShrinkageScalar 1 2) from ⟨hp_eq.symm ▸ hnot, hnot⟩
  intro hmin
  rcases activeBranch_properties (κ := 1) (a := 2) one_pos (by norm_num)
      (le_one_of_sq_lt_one (by linarith)) with ⟨hu_pos, ht_abs, _, hcubic, _, hcos_gt, _⟩
  set α := Real.pi / 3 - halfShrinkageAngle 1 2 / 3
  set u := 2 * Real.sqrt (|(2 : ℝ)| / 3) * Real.cos α
  have hex_val : exactHalfShrinkageScalar 1 2 = u ^ 2 := by
    rw [exactHalfShrinkageScalar_def, ite_eq_left_iff.2 fun h ↦ absurd hthresh_ex h]
    have hcos_ge := Real.neg_one_le_cos (2 * Real.pi / 3 - (2 / 3) * halfShrinkageAngle 1 2)
    rwa [abs_of_nonneg (mul_nonneg (by norm_num) (by linarith))] at ht_abs
  have hexp : u ^ 2 = (8 / 3) * Real.cos α ^ 2 := by
    calc u ^ 2 = 4 * Real.sqrt (|(2 : ℝ)| / 3) ^ 2 * Real.cos α ^ 2 := by dsimp only [u]; ring
      _ = (8 / 3) * Real.cos α ^ 2 := by
        rw [abs_of_pos (by norm_num), Real.sq_sqrt (by norm_num)]; ring
  have hu_sq_lt : u ^ 2 < 3 := by linarith [hexp, Real.cos_sq_le_one α]
  have hu_sq_gt : 4 / 3 < u ^ 2 := by linarith [hexp, hcos_gt (by linarith)]
  have hu_gt_one : 1 < u := by
    by_contra hle; linarith [pow_le_pow_left₀ hu_pos.le (le_of_not_gt hle) 2]
  have hu_lt_two : u < 2 := by
    by_contra hge; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (le_of_not_gt hge) 2]
  have hle := hmin (mem_univ ((u - 1 / 20) ^ 2))
  change (1 / 2) * (exactHalfShrinkageScalar 1 2 - 2) ^ 2 +
      |exactHalfShrinkageScalar 1 2| ^ (1 / 2 : ℝ) ≤
    (1 / 2) * ((u - 1 / 20) ^ 2 - 2) ^ 2 + |(u - 1 / 20) ^ 2| ^ (1 / 2 : ℝ) at hle
  rw [hex_val, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, abs_of_nonneg (sq_nonneg u),
    Real.sqrt_sq hu_pos.le, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)] at hle
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcubic
  linarith [show ((1 / 2) * ((u - 1 / 20) ^ 2 - 2) ^ 2 + (u - 1 / 20)) -
      ((1 / 2) * (u ^ 2 - 2) ^ 2 + u) =
      -(1 / 40) + (1 / 400) * (3 * u ^ 2 - 2 - u / 10 + 1 / 800) by
    linear_combination -(1 / 20) * hcubic]
/-- Counterexample showing threshold `(3 / 4) * κ^{2/3}` fails at `κ = 1` and `a = 7 / 8`. -/
theorem not_isMinOn_scalarHalfObj_paperThreshold_counterexample :
    ¬ IsMinOn (scalarHalfObj 1 (7 / 8)) Set.univ (paperHalfShrinkageScalar 1 (7 / 8)) := by
  intro hmin
  have hz_sq : ((1 / 8 : ℝ) * (|(7 / 8 : ℝ)| / 3) ^ (-(3 / 2 : ℝ))) ^ 2 = 216 / 343 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8), mul_pow,
      rpow_neg_three_halves_sq (by norm_num : (0 : ℝ) ≤ (7 / 8) / 3)]; norm_num
  rcases activeBranch_properties (κ := 1) (a := 7 / 8) one_pos (by norm_num)
      (le_one_of_sq_lt_one (by linarith)) with ⟨hu_pos, _, hobj_star, hcubic, hquad_id, _, hcos_lt⟩
  set α := Real.pi / 3 - halfShrinkageAngle 1 (7 / 8) / 3
  set u := 2 * Real.sqrt (|(7 / 8 : ℝ)| / 3) * Real.cos α
  have hthresh_p : (3 / 4 : ℝ) * (1 : ℝ) ^ (2 / 3 : ℝ) < |(7 / 8 : ℝ)| := by
    rw [Real.one_rpow, abs_of_pos (by norm_num)]; norm_num
  have hle0 := hmin (mem_univ (0 : ℝ))
  change scalarHalfObj 1 (7 / 8) (paperHalfShrinkageScalar 1 (7 / 8)) ≤
    scalarHalfObj 1 (7 / 8) 0 at hle0
  rw [paperHalfShrinkageScalar_def, ite_eq_left_iff.2 fun h ↦ absurd hthresh_p h,
    hobj_star, scalarHalfObj_zero] at hle0
  have hpos_gap : 0 < 2 * |(7 / 8 : ℝ)| - 3 * u ^ 2 := by
    rw [show 2 * |(7 / 8 : ℝ)| - 3 * u ^ 2 = 2 * |(7 / 8 : ℝ)| * (1 - 2 * Real.cos α ^ 2) by
      linarith [hquad_id]]; exact mul_pos (by norm_num) (by linarith [hcos_lt (by linarith)])
  linarith [sq_abs (7 / 8 : ℝ), show ((1 / 2) * (u ^ 2 - |(7 / 8 : ℝ)|) ^ 2 + (1 / 2) * u) -
      (1 / 2) * |(7 / 8 : ℝ)| ^ 2 = (1 / 2) * u ^ 2 * (2 * |(7 / 8 : ℝ)| - 3 * u ^ 2) by
    linear_combination u * hcubic,
    show 0 < (1 / 2) * u ^ 2 * (2 * |(7 / 8 : ℝ)| - 3 * u ^ 2) by positivity]
end Papers.arxiv_2306_07614
end
