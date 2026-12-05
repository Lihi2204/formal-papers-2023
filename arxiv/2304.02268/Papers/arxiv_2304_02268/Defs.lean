module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Götze, Andrei Yu. Zaitsev,
   "Improved applications of Arak's inequalities to the Littlewood-Offord problem",
   arXiv:2304.02268, https://arxiv.org/abs/2304.02268. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ArakInequality.Concentration
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Core Definitions for Götze–Zaitsev (2023)

Paper-specific definitions and quadratic-form / least-common-denominator primitives for
F. Götze and A. Yu. Zaitsev, *Improved applications of Arak's inequalities to the
Littlewood–Offord problem* (`arXiv:2304.02268`).

## Main declarations

* `Papers.arxiv_2304_02268.tDotA`: inner-product vector $t \cdot a = (\langle t, a_1 \rangle,
  \dots, \langle t, a_n \rangle) \in \mathbb{R}^n$.
* `Papers.arxiv_2304_02268.rankOneMatrix` and `Papers.arxiv_2304_02268.weightGramMatrix`:
  rank-one outer-product matrices $\mathbb{A}_k = a_k a_k^T$ and Gram matrix
  $\mathbb{A} = \sum_{k=1}^n \mathbb{A}_k$.
* `Papers.arxiv_2304_02268.distToIntLattice`: Euclidean distance $\mathrm{dist}(y, \mathbb{Z}^n)$
  to the integer lattice.
* `Papers.arxiv_2304_02268.lcdCondition` and `Papers.arxiv_2304_02268.essentialLCD`:
  Diophantine non-concentration condition and Rudelson–Vershynin essential least common
  denominator $D_{\gamma, \alpha}(a)$.
* `Papers.arxiv_2304_02268.diracSpectralMeasure`: non-symmetrized empirical measure
  $M = \frac{1}{2n}\sum_{k=1}^n \delta_{a_k}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.02268`):
* Section 1 (`main.tex:599`): `diracSpectralMeasure`.
* Section 3 (`main.tex:1123-1175`, labels `1155u`, `667`, `667oo`, `4bbn`, `4bb`):
  `rankOneMatrix`, `weightGramMatrix`, `tDotA`, `distToIntLattice`, `lcdCondition`,
  `essentialLCD`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02268

/-- Euclidean space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Inner-Product Vector and Gram Matrix of Weights -/

/-- Rudelson–Vershynin inner-product vector
$t \cdot a = (\langle t, a_1 \rangle, \dots, \langle t, a_n \rangle) \in \mathbb{R}^n$. -/
def tDotA {d n : ℕ} (t : Euc d) (a : Fin n → Euc d) : Euc n :=
  WithLp.toLp 2 fun k : Fin n ↦ inner ℝ t (a k)

/-- Definitional unfolding of `tDotA`. -/
theorem tDotA_def {d n : ℕ} (t : Euc d) (a : Fin n → Euc d) :
    tDotA t a = WithLp.toLp 2 fun k : Fin n ↦ inner ℝ t (a k) := by
  unfold tDotA; rfl

/-- Coordinate evaluation of `tDotA`. -/
@[simp, grind =]
theorem tDotA_apply {d n : ℕ} (t : Euc d) (a : Fin n → Euc d) (k : Fin n) :
    tDotA t a k = inner ℝ t (a k) := by
  unfold tDotA; rfl

/-- Squared Euclidean norm of `tDotA t a`:
$\|t \cdot a\|^2 = \sum_{k=1}^n \langle t, a_k \rangle^2$. -/
theorem norm_sq_tDotA {d n : ℕ} (t : Euc d) (a : Fin n → Euc d) :
    ‖tDotA t a‖ ^ 2 = ∑ k : Fin n, (inner ℝ t (a k)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Rank-one symmetric matrix $\mathbb{A}_k = (a_{ki} a_{kj})_{1 \le i,j \le d}$. -/
def rankOneMatrix {d : ℕ} (v : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦ v i * v j

/-- Definitional unfolding of `rankOneMatrix`. -/
theorem rankOneMatrix_def {d : ℕ} (v : Euc d) :
    rankOneMatrix v = Matrix.of fun i j : Fin d ↦ v i * v j := by
  unfold rankOneMatrix; rfl

/-- Entry evaluation of `rankOneMatrix`. -/
@[simp, grind =]
theorem rankOneMatrix_apply {d : ℕ} (v : Euc d) (i j : Fin d) :
    rankOneMatrix v i j = v i * v j := by
  unfold rankOneMatrix; rfl

/-- Weight Gram matrix $\mathbb{A} = \sum_{k=1}^n \mathbb{A}_k$. -/
def weightGramMatrix {d n : ℕ} (a : Fin n → Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin n, rankOneMatrix (a k)

/-- Definitional unfolding of `weightGramMatrix`. -/
theorem weightGramMatrix_def {d n : ℕ} (a : Fin n → Euc d) :
    weightGramMatrix a = ∑ k : Fin n, rankOneMatrix (a k) := by
  unfold weightGramMatrix; rfl

/-- Entry evaluation of `weightGramMatrix`. -/
@[simp, grind =]
theorem weightGramMatrix_apply {d n : ℕ} (a : Fin n → Euc d) (i j : Fin d) :
    weightGramMatrix a i j = ∑ k : Fin n, a k i * a k j := by
  simp [weightGramMatrix_def, Matrix.sum_apply]

/-- Quadratic form of `rankOneMatrix v` on `t : Euc d` equals $\langle t, v \rangle^2$. -/
theorem dotProduct_rankOneMatrix_mulVec {d : ℕ} (v t : Euc d) :
    t.ofLp ⬝ᵥ (rankOneMatrix v *ᵥ t.ofLp) = (inner ℝ t v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rankOneMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin d, t i * ∑ j : Fin d, v i * v j * t j
      = ∑ i : Fin d, ∑ j : Fin d, (t i * v i) * (t j * v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin d, t i * v i) * (∑ j : Fin d, t j * v j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    _ = (∑ i : Fin d, v i * t i) ^ 2 := by
          rw [sq]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Quadratic form identity $\langle \mathbb{A} t, t \rangle = \|t \cdot a\|^2$. -/
theorem dotProduct_weightGramMatrix_mulVec {d n : ℕ} (a : Fin n → Euc d) (t : Euc d) :
    t.ofLp ⬝ᵥ (weightGramMatrix a *ᵥ t.ofLp) = ‖tDotA t a‖ ^ 2 := by
  rw [weightGramMatrix_def, Matrix.sum_mulVec, dotProduct_sum, norm_sq_tDotA]
  refine Finset.sum_congr rfl fun k _ ↦ dotProduct_rankOneMatrix_mulVec (a k) t

/-- `weightGramMatrix a` is symmetric (`IsSymm`). -/
theorem isSymm_weightGramMatrix {d n : ℕ} (a : Fin n → Euc d) :
    (weightGramMatrix a).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm]

/-- `weightGramMatrix a` is positive semidefinite (`PosSemidef`). -/
theorem posSemidef_weightGramMatrix {d n : ℕ} (a : Fin n → Euc d) :
    (weightGramMatrix a).PosSemidef := by
  refine ⟨by simpa [Matrix.IsHermitian] using (isSymm_weightGramMatrix a).eq, fun x ↦ ?_⟩
  have hq := dotProduct_weightGramMatrix_mulVec a (WithLp.toLp 2 ⇑x)
  have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * weightGramMatrix a i j * xj) =
      (⇑x) ⬝ᵥ (weightGramMatrix a *ᵥ (⇑x)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, Finsupp.sum_fintype, mul_zero, implies_true,
      dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [heq, hq]
  exact sq_nonneg _

/-! ### 2. Distance to the Integer Lattice and Essential Least Common Denominator -/

/-- Squared distance from a real scalar `x` to `ℤ`: $\inf_{m \in \mathbb{Z}} (x - m)^2$. -/
def sqDistInt (x : ℝ) : ℝ :=
  ⨅ m : ℤ, (x - (m : ℝ)) ^ 2

/-- Definitional unfolding of `sqDistInt`. -/
theorem sqDistInt_def (x : ℝ) : sqDistInt x = ⨅ m : ℤ, (x - (m : ℝ)) ^ 2 := by
  unfold sqDistInt; rfl

theorem sqDistInt_nonneg (x : ℝ) : 0 ≤ sqDistInt x := by
  rw [sqDistInt_def]; exact Real.iInf_nonneg fun _ ↦ sq_nonneg _

theorem sqDistInt_le (x : ℝ) (m : ℤ) : sqDistInt x ≤ (x - (m : ℝ)) ^ 2 := by
  rw [sqDistInt_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ m

/-- `sqDistInt x` is attained by the nearest integer `round x`. -/
theorem sqDistInt_eq_round (x : ℝ) : sqDistInt x = (x - (round x : ℝ)) ^ 2 := by
  refine le_antisymm (sqDistInt_le x (round x)) ?_
  rw [sqDistInt_def]
  refine le_ciInf fun m ↦ ?_
  have hr : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hm : |x - (round x : ℝ)| ≤ |x - (m : ℝ)| := by
    by_cases h : m = round x
    · subst h; exact le_rfl
    · have hdiff : (1 : ℝ) ≤ |(round x : ℝ) - (m : ℝ)| := by
        have hne : round x - m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        have h1 : (1 : ℤ) ≤ |round x - m| := Int.one_le_abs hne
        exact_mod_cast h1
      have htri : |(round x : ℝ) - (m : ℝ)| ≤ |x - (round x : ℝ)| + |x - (m : ℝ)| := by
        calc |(round x : ℝ) - (m : ℝ)|
            = |((x - (m : ℝ)) - (x - (round x : ℝ)))| := by ring_nf
          _ ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
          _ = |x - (round x : ℝ)| + |x - (m : ℝ)| := add_comm _ _
      linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hm 2
  simpa only [sq_abs] using hsq

/-- Euclidean distance from $y \in \mathbb{R}^n$ to the integer lattice $\mathbb{Z}^n$:
$\mathrm{dist}(y, \mathbb{Z}^n) = \bigl(\sum_{k=1}^n \inf_{m_k \in \mathbb{Z}}
(y_k - m_k)^2\bigr)^{1/2}$. -/
def distToIntLattice {n : ℕ} (y : Euc n) : ℝ :=
  Real.sqrt (∑ k : Fin n, sqDistInt (y k))

/-- Definitional unfolding of `distToIntLattice`. -/
theorem distToIntLattice_def {n : ℕ} (y : Euc n) :
    distToIntLattice y = Real.sqrt (∑ k : Fin n, sqDistInt (y k)) := by
  unfold distToIntLattice; rfl

theorem distToIntLattice_nonneg {n : ℕ} (y : Euc n) : 0 ≤ distToIntLattice y := by
  rw [distToIntLattice_def]; exact Real.sqrt_nonneg _

theorem sq_distToIntLattice {n : ℕ} (y : Euc n) :
    (distToIntLattice y) ^ 2 = ∑ k : Fin n, sqDistInt (y k) := by
  rw [distToIntLattice_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sqDistInt_nonneg (y k))

theorem distToIntLattice_le_norm_sub_int {n : ℕ} (y : Euc n) (m : Fin n → ℤ) :
    distToIntLattice y ≤ Real.sqrt (∑ k : Fin n, (y k - (m k : ℝ)) ^ 2) := by
  rw [distToIntLattice_def]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ sqDistInt_le (y k) (m k))

theorem distToIntLattice_eq_round {n : ℕ} (y : Euc n) :
    distToIntLattice y = Real.sqrt (∑ k : Fin n, (y k - (round (y k) : ℝ)) ^ 2) := by
  simp only [distToIntLattice_def, sqDistInt_eq_round]

/-- Diophantine non-concentration condition on $\|t\| \le D$:
$\bigl(\sum_{k=1}^n (\langle t, a_k \rangle - m_k)^2\bigr)^{1/2} \ge
\min\{\gamma \|t \cdot a\|, \alpha\}$ for all $m \in \mathbb{Z}^n$ and $\|t\| \le D$. -/
def lcdCondition {d n : ℕ} (a : Fin n → Euc d) (α γ D : ℝ) : Prop :=
  ∀ (m : Fin n → ℤ) (t : Euc d), ‖t‖ ≤ D →
    min (γ * ‖tDotA t a‖) α ≤ Real.sqrt (∑ k : Fin n, (inner ℝ t (a k) - (m k : ℝ)) ^ 2)

/-- Definitional unfolding of `lcdCondition`. -/
theorem lcdCondition_def {d n : ℕ} (a : Fin n → Euc d) (α γ D : ℝ) :
    lcdCondition a α γ D ↔
      ∀ (m : Fin n → ℤ) (t : Euc d), ‖t‖ ≤ D →
        min (γ * ‖tDotA t a‖) α ≤
          Real.sqrt (∑ k : Fin n, (inner ℝ t (a k) - (m k : ℝ)) ^ 2) := Iff.rfl

/-- Rudelson–Vershynin essential least common denominator $D_{\gamma, \alpha}(a)$:
$D_{\gamma, \alpha}(a) = \inf\{\theta > 0 : \exists t \in \mathbb{R}^d,\ \|t\| = \theta \wedge
\mathrm{dist}(t \cdot a, \mathbb{Z}^n) < \min\{\gamma \|t \cdot a\|, \alpha\}\}$. -/
def essentialLCD {d n : ℕ} (a : Fin n → Euc d) (γ α : ℝ) : ℝ :=
  sInf {θ : ℝ | 0 < θ ∧ ∃ t : Euc d, ‖t‖ = θ ∧
    distToIntLattice (tDotA t a) < min (γ * ‖tDotA t a‖) α}

/-- Definitional unfolding of `essentialLCD`. -/
theorem essentialLCD_def {d n : ℕ} (a : Fin n → Euc d) (γ α : ℝ) :
    essentialLCD a γ α =
      sInf {θ : ℝ | 0 < θ ∧ ∃ t : Euc d, ‖t‖ = θ ∧
        distToIntLattice (tDotA t a) < min (γ * ‖tDotA t a‖) α} := by
  unfold essentialLCD; rfl

/-! ### 3. Non-Symmetrized Empirical Spectral Measure -/

/-- Non-symmetrized empirical measure $M = \frac{1}{2n} \sum_{k=1}^n \delta_{a_k}$ on `E`
(used in Section 1 alongside $M^*$). -/
def diracSpectralMeasure {E : Type*} [MeasurableSpace E] {n : ℕ} (a : Fin n → E) : Measure E :=
  (((2 * n : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin n, Measure.dirac (a k)

/-- Definitional unfolding of `diracSpectralMeasure`. -/
theorem diracSpectralMeasure_def {E : Type*} [MeasurableSpace E] {n : ℕ} (a : Fin n → E) :
    diracSpectralMeasure a =
      (((2 * n : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin n, Measure.dirac (a k) := by
  unfold diracSpectralMeasure; rfl

end Papers.arxiv_2304_02268
