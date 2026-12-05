module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Split Covariance Intersection Fusion Model and Conservativeness

This module formalizes the mathematical setup, estimation model, and conservativeness theory
for linear fusion under split covariances (`arXiv:2307.14741`, Sections 1, 2, and 3.1).

## Main declarations

* `Papers.arxiv_2307_14741.ellipsoid`: covariance ellipsoid `{x | x ⬝ᵥ P⁻¹ *ᵥ x ≤ 1}`,
  with Loewner containment (`ellipsoid_subset_ellipsoid_iff`) and `posDef_inv_le_inv_iff`.
* `Papers.arxiv_2307_14741.IsUnbiasedGains`, `Papers.arxiv_2307_14741.fusedMSE`: unbiasedness
  `K_A + K_B = 1` and fused MSE matrix `C_F(K, C_AB)`, with positive semidefiniteness and strict
  positive definiteness (`posDef_fusedMSE_of_split`, `posDef_fusedMSE_of_posDef_block`).
* `Papers.arxiv_2307_14741.admissibleGeneral`, `Papers.arxiv_2307_14741.admissibleSplit`,
  `Papers.arxiv_2307_14741.admissibleBoundedCorr`: admissible cross-covariance sets.
* `Papers.arxiv_2307_14741.crossCovMatrix`, `Papers.arxiv_2307_14741.SplitEstimators`,
  `Papers.arxiv_2307_14741.exists_splitEstimators_of_admissibleSplit`: probabilistic split
  estimation model connecting random vectors on a probability space to `TauCeti.covMatrix`.
* `Papers.arxiv_2307_14741.IsConservativeFusion`, `Papers.arxiv_2307_14741.fusedVolume`:
  conservativeness and its geometric characterization `V(K) ⊆ E(B_F)`.
* `Papers.arxiv_2307_14741.ciPrecision`, `Papers.arxiv_2307_14741.ciBound`,
  `Papers.arxiv_2307_14741.ciGainA`, `Papers.arxiv_2307_14741.ciGainB`,
  `Papers.arxiv_2307_14741.sciA`, `Papers.arxiv_2307_14741.sciB`,
  `Papers.arxiv_2307_14741.sciPrecision`, `Papers.arxiv_2307_14741.sciBound`,
  `Papers.arxiv_2307_14741.sciGainA`, `Papers.arxiv_2307_14741.sciGainB`: CI and SCI fusion
  rules, unbiasedness of SCI gains, and SCI conservativeness (`isConservativeFusion_sci`).
* `Papers.arxiv_2307_14741.LoewnerIncreasing`, `Papers.arxiv_2307_14741.IsProblem1Solution`:
  Loewner-increasing cost functions (trace, determinant, log-determinant) and Problem 1.

## Source correspondence

* Section 1 (Notation): `ellipsoid`, `ellipsoid_subset_ellipsoid_iff`.
* Section 2 (Background: Optimal Linear Fusion), eqs. (1)–(9): `IsUnbiasedGains`, `fusedMSE`,
  `admissibleGeneral`, `admissibleBoundedCorr`, `admissibleSplit`, `ciPrecision`, `ciBound`,
  `sciPrecision`, `sciBound`.
* Section 3.1 (Optimal linear fusion with split covariances), eqs. (10)–(13) and Problem 1:
  `SplitEstimators`, `IsConservativeFusion`, `fusedVolume`, `fusedVolume_subset_ellipsoid_iff`,
  `sciA`, `sciB`, `sciGainA`, `sciGainB`, `isConservativeFusion_sci`, `LoewnerIncreasing`,
  `IsProblem1Solution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14741

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

noncomputable section

section MatrixLoewner

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

private lemma dotProduct_conj_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (Q : Matrix n n ℝ) (x : m → ℝ) :
    x ⬝ᵥ (A * Q * Aᵀ) *ᵥ x = (Aᵀ *ᵥ x) ⬝ᵥ Q *ᵥ (Aᵀ *ᵥ x) := by
  have hvec : x ᵥ* A = Aᵀ *ᵥ x := funext fun i => by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
    Matrix.mulVec_mulVec]

private theorem posSemidef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  let : Fintype m := Fintype.ofFinite m
  let : Fintype n := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext (i | i) (j | j)
    · simpa using hA.isHermitian.apply i j
    · simp
    · simp
    · simpa using hB.isHermitian.apply i j
  · rw [star_trivial]
    have hq : x ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ x =
        (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ B *ᵥ (x ∘ Sum.inr) := by
      rw [← Sum.elim_comp_inl_inr x, Matrix.fromBlocks_mulVec]; simp [Matrix.dotProduct_block]
    rw [hq]
    exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa using hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Loewner order equivalence for inverses of positive-definite real matrices. -/
theorem posDef_inv_le_inv_iff {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    Q⁻¹ ≤ P⁻¹ ↔ P ≤ Q := by
  refine ⟨fun h => ?_, hP.inv_le_inv⟩
  have h' := hQ.inv.inv_le_inv h
  let : Invertible P := hP.isUnit.invertible
  let : Invertible Q := hQ.isUnit.invertible
  rwa [Matrix.inv_inv_of_invertible P, Matrix.inv_inv_of_invertible Q] at h'

/-- Strict Loewner monotonicity of the determinant on positive-definite real matrices. -/
theorem posDef_det_lt_det {P Q : Matrix ι ι ℝ} (hP : P.PosDef)
    (hPQ : P ≤ Q) (hne : P ≠ Q) : P.det < Q.det := by
  let B : Matrix ι ι ℝ := Q - P
  have hB : B.PosSemidef := Matrix.le_iff.mp hPQ
  let S : Matrix ι ι ℝ := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSt : Sᵀ = S := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.isHermitian.eq]
  have hSne : S ≠ 0 := fun h => sub_ne_zero.mpr hne.symm
    (show B = 0 by rw [← CFC.sqrt_mul_sqrt_self B hB.nonneg, show CFC.sqrt B = S from rfl, h,
      Matrix.zero_mul])
  let N : Matrix ι ι ℝ := S * P⁻¹ * S
  have hN : N.PosSemidef := by
    simpa only [N, hS.isHermitian.eq] using hP.inv.posSemidef.mul_mul_conjTranspose_same S
  have hNne : N ≠ 0 := by
    intro hN0
    have hx0 : ∀ x : ι → ℝ, S *ᵥ x = 0 := fun x => by
      by_contra hx
      have hdot : x ⬝ᵥ N *ᵥ x = (S *ᵥ x) ⬝ᵥ P⁻¹ *ᵥ (S *ᵥ x) := by
        simpa [N, hSt] using dotProduct_conj_mulVec S P⁻¹ x
      have hq : (S *ᵥ x) ⬝ᵥ P⁻¹ *ᵥ (S *ᵥ x) = 0 := by
        rw [← hdot, hN0, Matrix.zero_mulVec, dotProduct_zero]
      exact (hP.inv.dotProduct_mulVec_pos hx).ne' (by simpa using hq)
    exact hSne (Matrix.ext fun i j => by
      simpa [Matrix.mulVec_single] using congrFun (hx0 (Pi.single j 1)) i)
  have hNtr : 0 < N.trace :=
    lt_of_le_of_ne hN.trace_nonneg (Ne.symm (mt hN.trace_eq_zero_iff.mp hNne))
  let μ : ι → ℝ := hN.isHermitian.eigenvalues
  have hμnonneg : ∀ i, 0 ≤ μ i := hN.eigenvalues_nonneg
  have hex : ∃ i, 0 < μ i := by
    by_contra hnone; push Not at hnone
    have hzero : N.trace = 0 := by
      rw [show N.trace = ∑ i, μ i by simpa using hN.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_eq_zero fun i _ => le_antisymm (hnone i) (hμnonneg i)
    exact hNtr.ne' hzero
  obtain ⟨i₀, hi₀⟩ := hex
  have hdet1N : 1 < (1 + N).det := by
    rw [show 1 + N = 1 - (-1 : ℝ) • N by simp, hN.isHermitian.det_one_sub_smul]
    change 1 < ∏ i : ι, (1 - (-1 : ℝ) * μ i)
    have heig : (∏ i : ι, (1 - (-1 : ℝ) * μ i)) = ∏ i : ι, (1 + μ i) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [heig, ← Finset.mul_prod_erase Finset.univ (fun i => 1 + μ i) (Finset.mem_univ i₀)]
    have htail : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + μ i) :=
      Finset.prod_induction _ (fun x => 1 ≤ x)
        (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun i _ => le_add_of_nonneg_right (hμnonneg i)
    nlinarith
  have hpencil : (1 + N).det = (1 + P⁻¹ * B).det := by
    simpa using hB.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul P⁻¹ (-1)
  have hfactor : Q = P * (1 + P⁻¹ * B) := by
    rw [← add_sub_cancel P Q, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), Matrix.one_mul]
  rw [hfactor, Matrix.det_mul, ← hpencil]
  exact lt_mul_of_one_lt_right hP.det_pos hdet1N

end MatrixLoewner

section Ellipsoid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance ellipsoid `E(P) = {x | xᵀ P⁻¹ x ≤ 1}` associated with a matrix `P`. -/
def ellipsoid (P : Matrix ι ι ℝ) : Set (ι → ℝ) := {x | x ⬝ᵥ P⁻¹ *ᵥ x ≤ 1}
theorem ellipsoid_def (P : Matrix ι ι ℝ) : ellipsoid P = {x | x ⬝ᵥ P⁻¹ *ᵥ x ≤ 1} := rfl

@[simp, grind =]
theorem mem_ellipsoid_iff (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ∈ ellipsoid P ↔ x ⬝ᵥ P⁻¹ *ᵥ x ≤ 1 := Iff.rfl

theorem zero_mem_ellipsoid (P : Matrix ι ι ℝ) : (0 : ι → ℝ) ∈ ellipsoid P := by simp [ellipsoid]

/-- Ellipsoid containment is equivalent to reverse Loewner order on precision matrices. -/
theorem ellipsoid_subset_ellipsoid_iff_inv_le {P Q : Matrix ι ι ℝ} (hP : P.PosDef)
    (hQ : Q.PosDef) : ellipsoid P ⊆ ellipsoid Q ↔ Q⁻¹ ≤ P⁻¹ := by
  constructor
  · intro hsub
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hP.inv.isHermitian.sub hQ.inv.isHermitian), fun x => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    by_cases hx : x = 0
    · subst hx; simp
    · have hpos : 0 < x ⬝ᵥ P⁻¹ *ᵥ x := hP.inv.dotProduct_mulVec_pos hx
      let t : ℝ := (Real.sqrt (x ⬝ᵥ P⁻¹ *ᵥ x))⁻¹
      have ht2 : t * t = (x ⬝ᵥ P⁻¹ *ᵥ x)⁻¹ := by
        simp only [t, ← mul_inv, Real.mul_self_sqrt hpos.le]
      have hmemP : t • x ∈ ellipsoid P := by
        rw [mem_ellipsoid_iff, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ht2, inv_mul_cancel₀ hpos.ne']
      have hmemQ := hsub hmemP
      rw [mem_ellipsoid_iff, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ht2] at hmemQ
      nlinarith [mul_inv_cancel₀ hpos.ne']
  · intro hle x hx
    have hdiff := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
    rw [mem_ellipsoid_iff] at hx ⊢; exact hdiff.trans hx

/-- Ellipsoid containment is equivalent to the Loewner order for positive-definite matrices. -/
theorem ellipsoid_subset_ellipsoid_iff {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ellipsoid P ⊆ ellipsoid Q ↔ P ≤ Q :=
  (ellipsoid_subset_ellipsoid_iff_inv_le hP hQ).trans (posDef_inv_le_inv_iff hP hQ)

end Ellipsoid

section FusionAndAdmissible

section BasicDefs

variable {ι : Type*} [DecidableEq ι]

/-- Unbiasedness condition `K_A + K_B = 1` for linear fusion gains. -/
def IsUnbiasedGains (K_A K_B : Matrix ι ι ℝ) : Prop := K_A + K_B = 1
theorem isUnbiasedGains_def (K_A K_B : Matrix ι ι ℝ) :
    IsUnbiasedGains K_A K_B ↔ K_A + K_B = 1 := Iff.rfl

@[simp, grind =]
theorem isUnbiasedGains_iff (K_A K_B : Matrix ι ι ℝ) :
    IsUnbiasedGains K_A K_B ↔ K_A + K_B = 1 := Iff.rfl

theorem IsUnbiasedGains.add_eq_one {K_A K_B : Matrix ι ι ℝ} (h : IsUnbiasedGains K_A K_B) :
    K_A + K_B = 1 := h

theorem IsUnbiasedGains.transpose_add_eq_one {K_A K_B : Matrix ι ι ℝ}
    (h : IsUnbiasedGains K_A K_B) : K_Aᵀ + K_Bᵀ = 1 := by
  rw [← Matrix.transpose_add, h.add_eq_one, Matrix.transpose_one]

end BasicDefs

section MSEAndAdmissible

variable {ι : Type*}

/-- Most general admissible set `Ā` of cross-covariances for total covariances `(C_A, C_B)`. -/
def admissibleGeneral (C_A C_B : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {C_AB | (Matrix.fromBlocks C_A C_AB C_ABᵀ C_B).PosSemidef}
theorem admissibleGeneral_def (C_A C_B : Matrix ι ι ℝ) :
    admissibleGeneral C_A C_B =
      {C_AB | (Matrix.fromBlocks C_A C_AB C_ABᵀ C_B).PosSemidef} := rfl

@[simp, grind =]
theorem mem_admissibleGeneral_iff (C_A C_B C_AB : Matrix ι ι ℝ) :
    C_AB ∈ admissibleGeneral C_A C_B ↔ (Matrix.fromBlocks C_A C_AB C_ABᵀ C_B).PosSemidef :=
  Iff.rfl

/-- Split admissible set `A_Split` of cross-covariances between correlated components
`(P_A, P_B)`. -/
def admissibleSplit (P_A P_B : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {P_AB | (Matrix.fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef}
theorem admissibleSplit_def (P_A P_B : Matrix ι ι ℝ) :
    admissibleSplit P_A P_B = {P_AB | (Matrix.fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef} := rfl

@[simp, grind =]
theorem mem_admissibleSplit_iff (P_A P_B P_AB : Matrix ι ι ℝ) :
    P_AB ∈ admissibleSplit P_A P_B ↔ (Matrix.fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef :=
  Iff.rfl

/-- Bounded-correlation admissible set `A_ρ` of cross-covariances. -/
def admissibleBoundedCorr (C_A C_B : Matrix ι ι ℝ) (ρ : ℝ) : Set (Matrix ι ι ℝ) :=
  admissibleSplit (ρ • C_A) (ρ • C_B)
theorem admissibleBoundedCorr_def (C_A C_B : Matrix ι ι ℝ) (ρ : ℝ) :
    admissibleBoundedCorr C_A C_B ρ = admissibleSplit (ρ • C_A) (ρ • C_B) := rfl

@[simp, grind =]
theorem mem_admissibleBoundedCorr_iff (C_A C_B C_AB : Matrix ι ι ℝ) (ρ : ℝ) :
    C_AB ∈ admissibleBoundedCorr C_A C_B ρ ↔
      (Matrix.fromBlocks (ρ • C_A) C_AB C_ABᵀ (ρ • C_B)).PosSemidef := Iff.rfl

end MSEAndAdmissible

section FusedMSE

variable {ι : Type*} [Fintype ι]

/-- Mean-squared-error (MSE) matrix of the linear fusion with gains `(K_A, K_B)`,
`C_F(K, C_AB) = K_A C_A K_Aᵀ + K_A C_AB K_Bᵀ + K_B C_ABᵀ K_Aᵀ + K_B C_B K_Bᵀ`. -/
def fusedMSE (C_A C_B C_AB K_A K_B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  K_A * C_A * K_Aᵀ + K_A * C_AB * K_Bᵀ + K_B * C_ABᵀ * K_Aᵀ + K_B * C_B * K_Bᵀ
theorem fusedMSE_def (C_A C_B C_AB K_A K_B : Matrix ι ι ℝ) :
    fusedMSE C_A C_B C_AB K_A K_B =
      K_A * C_A * K_Aᵀ + K_A * C_AB * K_Bᵀ + K_B * C_ABᵀ * K_Aᵀ + K_B * C_B * K_Bᵀ := rfl

/-- Block factorization `C_F(K, C_AB) = [K_A | K_B] * [C_A C_AB; C_ABᵀ C_B] * [K_A | K_B]ᵀ`. -/
theorem fusedMSE_eq_fromCols_mul (C_A C_B C_AB K_A K_B : Matrix ι ι ℝ) :
    fusedMSE C_A C_B C_AB K_A K_B =
      Matrix.fromCols K_A K_B * Matrix.fromBlocks C_A C_AB C_ABᵀ C_B *
        (Matrix.fromCols K_A K_B)ᵀ := by
  rw [fusedMSE_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.add_mul, Matrix.mul_assoc]; abel

/-- Split decomposition of the fused MSE matrix when `C_A = P_A + Q_A` and `C_B = P_B + Q_B`. -/
theorem fusedMSE_split_eq_add (P_A Q_A P_B Q_B P_AB K_A K_B : Matrix ι ι ℝ) :
    fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B =
      fusedMSE P_A P_B P_AB K_A K_B + (K_A * Q_A * K_Aᵀ + K_B * Q_B * K_Bᵀ) := by
  simp only [fusedMSE_def, Matrix.mul_add, Matrix.add_mul]; abel

/-- Symmetry of the fused MSE matrix whenever `C_A` and `C_B` are symmetric. -/
theorem fusedMSE_symm {C_A C_B C_AB K_A K_B : Matrix ι ι ℝ} (hA : C_A.IsSymm)
    (hB : C_B.IsSymm) : (fusedMSE C_A C_B C_AB K_A K_B).IsSymm := by
  rw [Matrix.IsSymm, fusedMSE_def]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hB.eq,
    Matrix.mul_assoc]; abel

/-- The fused MSE matrix is positive semidefinite whenever the joint covariance block is
positive semidefinite. -/
theorem posSemidef_fusedMSE {C_A C_B C_AB K_A K_B : Matrix ι ι ℝ}
    (hBlk : (Matrix.fromBlocks C_A C_AB C_ABᵀ C_B).PosSemidef) :
    (fusedMSE C_A C_B C_AB K_A K_B).PosSemidef := by
  rw [fusedMSE_eq_fromCols_mul]; exact posSemidef_mul_mul_transpose hBlk (Matrix.fromCols K_A K_B)

/-- Monotonicity of `fusedMSE` with respect to `C_A` and `C_B` in the Loewner order. -/
theorem fusedMSE_mono_left_right {C_A C_A' C_B C_B' C_AB K_A K_B : Matrix ι ι ℝ}
    (hA : C_A ≤ C_A') (hB : C_B ≤ C_B') :
    fusedMSE C_A C_B C_AB K_A K_B ≤ fusedMSE C_A' C_B' C_AB K_A K_B := by
  rw [Matrix.le_iff, show fusedMSE C_A' C_B' C_AB K_A K_B - fusedMSE C_A C_B C_AB K_A K_B =
      K_A * (C_A' - C_A) * K_Aᵀ + K_B * (C_B' - C_B) * K_Bᵀ by
    simp only [fusedMSE_def, Matrix.mul_sub, Matrix.sub_mul]; abel]
  exact (posSemidef_mul_mul_transpose (Matrix.le_iff.mp hA) K_A).add
    (posSemidef_mul_mul_transpose (Matrix.le_iff.mp hB) K_B)

end FusedMSE

section AdmissibleProps

variable {ι : Type*} [Finite ι]

theorem zero_mem_admissibleSplit {P_A P_B : Matrix ι ι ℝ} (hPA : P_A.PosSemidef)
    (hPB : P_B.PosSemidef) : (0 : Matrix ι ι ℝ) ∈ admissibleSplit P_A P_B := by
  rw [mem_admissibleSplit_iff, Matrix.transpose_zero]; exact posSemidef_fromBlocks_zero hPA hPB

theorem admissibleSplit_subset_admissibleGeneral {P_A C_A P_B C_B : Matrix ι ι ℝ}
    (hA : P_A ≤ C_A) (hB : P_B ≤ C_B) :
    admissibleSplit P_A P_B ⊆ admissibleGeneral C_A C_B := by
  intro P_AB hP
  rw [mem_admissibleSplit_iff] at hP
  rw [mem_admissibleGeneral_iff, show Matrix.fromBlocks C_A P_AB P_ABᵀ C_B =
      Matrix.fromBlocks P_A P_AB P_ABᵀ P_B + Matrix.fromBlocks (C_A - P_A) 0 0 (C_B - P_B) by
    rw [Matrix.fromBlocks_add]; simp]
  exact hP.add (posSemidef_fromBlocks_zero (Matrix.le_iff.mp hA) (Matrix.le_iff.mp hB))

theorem admissibleBoundedCorr_subset_admissibleGeneral {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosSemidef) (hCB : C_B.PosSemidef) {ρ : ℝ} (hρ : ρ ≤ 1) :
    admissibleBoundedCorr C_A C_B ρ ⊆ admissibleGeneral C_A C_B := by
  have h1 : ρ • C_A ≤ C_A := by
    rw [Matrix.le_iff, show C_A - ρ • C_A = (1 - ρ) • C_A by rw [sub_smul, one_smul]]
    exact hCA.smul (sub_nonneg.mpr hρ)
  have h2 : ρ • C_B ≤ C_B := by
    rw [Matrix.le_iff, show C_B - ρ • C_B = (1 - ρ) • C_B by rw [sub_smul, one_smul]]
    exact hCB.smul (sub_nonneg.mpr hρ)
  exact admissibleSplit_subset_admissibleGeneral h1 h2

theorem neg_mem_admissibleSplit_iff {P_A P_B P_AB : Matrix ι ι ℝ} :
    -P_AB ∈ admissibleSplit P_A P_B ↔ P_AB ∈ admissibleSplit P_A P_B := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hS : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hSstar : star S = S := by ext (i | i) (j | j) <;> simp [S, Matrix.one_apply, eq_comm]
  have hconj : star S * Matrix.fromBlocks P_A P_AB P_ABᵀ P_B * S =
      Matrix.fromBlocks P_A (-P_AB) (-P_AB)ᵀ P_B := by
    rw [hSstar]; simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.transpose_neg]
  rw [mem_admissibleSplit_iff, mem_admissibleSplit_iff, ← hconj]
  exact hS.posSemidef_star_left_conjugate_iff

end AdmissibleProps

section FusedMSEPosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For unbiased gains `K_A + K_B = 1` and positive-definite uncorrelated parts `Q_A, Q_B`, the
uncorrelated MSE contribution `K_A Q_A K_Aᵀ + K_B Q_B K_Bᵀ` is positive definite. -/
theorem posDef_unbiased_diag_sum {Q_A Q_B K_A K_B : Matrix ι ι ℝ} (hQA : Q_A.PosDef)
    (hQB : Q_B.PosDef) (hK : IsUnbiasedGains K_A K_B) :
    (K_A * Q_A * K_Aᵀ + K_B * Q_B * K_Bᵀ).PosDef := by
  have h1 := posSemidef_mul_mul_transpose hQA.posSemidef K_A
  have h2 := posSemidef_mul_mul_transpose hQB.posSemidef K_B
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (h1.isHermitian.add h2.isHermitian) fun x hx => ?_
  have hsum : K_Aᵀ *ᵥ x + K_Bᵀ *ᵥ x = x := by
    rw [← Matrix.add_mulVec, hK.transpose_add_eq_one, Matrix.one_mulVec]
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, dotProduct_conj_mulVec K_A Q_A x,
    dotProduct_conj_mulVec K_B Q_B x]
  have hnn1 : 0 ≤ (K_Aᵀ *ᵥ x) ⬝ᵥ Q_A *ᵥ (K_Aᵀ *ᵥ x) := by
    simpa using hQA.posSemidef.dotProduct_mulVec_nonneg (K_Aᵀ *ᵥ x)
  have hnn2 : 0 ≤ (K_Bᵀ *ᵥ x) ⬝ᵥ Q_B *ᵥ (K_Bᵀ *ᵥ x) := by
    simpa using hQB.posSemidef.dotProduct_mulVec_nonneg (K_Bᵀ *ᵥ x)
  by_cases hA0 : K_Aᵀ *ᵥ x = 0
  · have hBne : K_Bᵀ *ᵥ x ≠ 0 := fun hB0 => hx (by rw [← hsum, hA0, hB0, add_zero])
    exact add_pos_of_nonneg_of_pos hnn1 (by simpa using hQB.dotProduct_mulVec_pos hBne)
  · exact add_pos_of_pos_of_nonneg (by simpa using hQA.dotProduct_mulVec_pos hA0) hnn2

/-- For unbiased gains and positive-definite uncorrelated noise covariances `Q_A, Q_B`, the fused
MSE matrix is positive definite for every split-admissible cross-covariance. -/
theorem posDef_fusedMSE_of_split {P_A Q_A P_B Q_B P_AB K_A K_B : Matrix ι ι ℝ}
    (hBlk : (Matrix.fromBlocks P_A P_AB P_ABᵀ P_B).PosSemidef)
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hK : IsUnbiasedGains K_A K_B) :
    (fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B).PosDef := by
  rw [fusedMSE_split_eq_add]
  exact Matrix.PosDef.posSemidef_add (posSemidef_fusedMSE hBlk)
    (posDef_unbiased_diag_sum hQA hQB hK)

/-- If the full block covariance matrix is positive definite and the gains are unbiased, the
fused MSE matrix is positive definite. -/
theorem posDef_fusedMSE_of_posDef_block {C_A C_B C_AB K_A K_B : Matrix ι ι ℝ}
    (hBlk : (Matrix.fromBlocks C_A C_AB C_ABᵀ C_B).PosDef) (hK : IsUnbiasedGains K_A K_B) :
    (fusedMSE C_A C_B C_AB K_A K_B).PosDef := by
  rw [fusedMSE_eq_fromCols_mul]
  have hinj : Function.Injective (Matrix.fromCols K_A K_B).vecMul := fun x y hxy => by
    have hx1 : x ᵥ* K_A = y ᵥ* K_A := funext fun j => by
      simpa [Matrix.vecMul, Matrix.fromCols] using congrFun hxy (Sum.inl j)
    have hx2 : x ᵥ* K_B = y ᵥ* K_B := funext fun j => by
      simpa [Matrix.vecMul, Matrix.fromCols] using congrFun hxy (Sum.inr j)
    have hsum : x ᵥ* (K_A + K_B) = y ᵥ* (K_A + K_B) := by
      simpa only [Matrix.vecMul_add] using congrArg₂ (· + ·) hx1 hx2
    simpa [hK.add_eq_one] using hsum
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hBlk.mul_mul_conjTranspose_same (B := Matrix.fromCols K_A K_B) hinj

end FusedMSEPosDef

end FusionAndAdmissible

section ProbabilisticModel

section CrossCov

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Entrywise cross-covariance matrix `cov[Xᵢ, Yⱼ; μ]` of two Euclidean-valued random vectors. -/
def crossCovMatrix (μ : Measure Ω) (X Y : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  fun i j => cov[fun ω => X ω i, fun ω => Y ω j; μ]
theorem crossCovMatrix_def (μ : Measure Ω) (X Y : Ω → EuclideanSpace ℝ ι) :
    crossCovMatrix μ X Y = fun i j => cov[fun ω => X ω i, fun ω => Y ω j; μ] := rfl

@[simp, grind =]
theorem crossCovMatrix_apply (μ : Measure Ω) (X Y : Ω → EuclideanSpace ℝ ι) (i j : ι) :
    crossCovMatrix μ X Y i j = cov[fun ω => X ω i, fun ω => Y ω j; μ] := rfl

theorem crossCovMatrix_transpose (μ : Measure Ω) (X Y : Ω → EuclideanSpace ℝ ι) :
    (crossCovMatrix μ X Y)ᵀ = crossCovMatrix μ Y X := by ext i j; exact covariance_comm _ _

private lemma memLp_coord [Fintype ι] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (i : ι) :
    MemLp (fun ω => X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

theorem crossCovMatrix_self_eq_covMatrix_map [Fintype ι] {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) : crossCovMatrix μ X X = TauCeti.covMatrix (μ.map X) := by
  ext i j
  rw [crossCovMatrix_apply, TauCeti.covMatrix_apply]
  have hproj : ∀ k : ι, AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι => z k) (μ.map X) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
  exact (covariance_map_fun (hproj i) (hproj j) hX.aestronglyMeasurable.aemeasurable).symm

theorem crossCovMatrix_eq_integral_mul_of_integral_eq_zero [Fintype ι] [IsProbabilityMeasure μ]
    {X Y : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXm : ∫ ω, X ω ∂μ = 0) (hYm : ∫ ω, Y ω ∂μ = 0) (i j : ι) :
    crossCovMatrix μ X Y i j = ∫ ω, X ω i * Y ω j ∂μ := by
  have hXi0 : ∫ ω, X ω i ∂μ = 0 := by
    simpa [hXm] using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hX.integrable one_le_two)
  have hYj0 : ∫ ω, Y ω j ∂μ = 0 := by
    simpa [hYm] using (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (hY.integrable one_le_two)
  rw [crossCovMatrix_apply, covariance_eq_sub (memLp_coord hX i) (memLp_coord hY j), hXi0, hYj0]
  simp

theorem crossCovMatrix_add_left [Fintype ι] [IsFiniteMeasure μ]
    {X₁ X₂ Y : Ω → EuclideanSpace ℝ ι}
    (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ (X₁ + X₂) Y = crossCovMatrix μ X₁ Y + crossCovMatrix μ X₂ Y := by
  ext i j
  rw [Matrix.add_apply, crossCovMatrix_apply, crossCovMatrix_apply, crossCovMatrix_apply]
  change cov[(fun ω => X₁ ω i) + (fun ω => X₂ ω i), fun ω => Y ω j; μ] = _
  exact covariance_add_left (memLp_coord hX₁ i) (memLp_coord hX₂ i) (memLp_coord hY j)

theorem crossCovMatrix_add_right [Fintype ι] [IsFiniteMeasure μ]
    {X Y₁ Y₂ : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ) :
    crossCovMatrix μ X (Y₁ + Y₂) = crossCovMatrix μ X Y₁ + crossCovMatrix μ X Y₂ := by
  ext i j
  rw [Matrix.add_apply, crossCovMatrix_apply, crossCovMatrix_apply, crossCovMatrix_apply]
  change cov[fun ω => X ω i, (fun ω => Y₁ ω j) + (fun ω => Y₂ ω j); μ] = _
  exact covariance_add_right (memLp_coord hX i) (memLp_coord hY₁ j) (memLp_coord hY₂ j)

theorem crossCovMatrix_toEuclideanCLM_left [Fintype ι] [DecidableEq ι] [IsFiniteMeasure μ]
    (K : Matrix ι ι ℝ) {X Y : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K (X ω)) Y =
      K * crossCovMatrix μ X Y := by
  ext i j
  have hsum : (fun ω => (Matrix.toEuclideanCLM (𝕜 := ℝ) K (X ω)) i) =
      fun ω => ∑ k, K i k * X ω k :=
    funext fun ω => congrFun (Matrix.ofLp_toEuclideanCLM K (X ω)) i
  rw [crossCovMatrix_apply, hsum, covariance_fun_sum_left
    (fun k => (memLp_coord hX k).const_mul (K i k)) (memLp_coord hY j), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [covariance_const_mul_left, crossCovMatrix_apply]

theorem crossCovMatrix_toEuclideanCLM_right [Fintype ι] [DecidableEq ι] [IsFiniteMeasure μ]
    (L : Matrix ι ι ℝ) {X Y : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ X (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) L (Y ω)) =
      crossCovMatrix μ X Y * Lᵀ := by
  rw [← Matrix.transpose_transpose
      (crossCovMatrix μ X (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) L (Y ω))),
    crossCovMatrix_transpose, crossCovMatrix_toEuclideanCLM_left L hY hX, Matrix.transpose_mul,
    crossCovMatrix_transpose]

theorem fromBlocks_crossCovMatrix_posSemidef [Fintype ι] [IsFiniteMeasure μ]
    {X Y : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (Matrix.fromBlocks (crossCovMatrix μ X X) (crossCovMatrix μ X Y)
      (crossCovMatrix μ X Y)ᵀ (crossCovMatrix μ Y Y)).PosSemidef := by
  let Z : Ω → EuclideanSpace ℝ (ι ⊕ ι) := fun ω =>
    WithLp.toLp 2 (Sum.elim (fun i => X ω i) (fun j => Y ω j))
  have hZ : MemLp Z 2 μ := by
    refine MemLp.of_eval_piLp fun k => match k with
      | Sum.inl i => by simpa [Z] using memLp_coord hX i
      | Sum.inr j => by simpa [Z] using memLp_coord hY j
  have hpsd := TauCeti.posSemidef_covMatrix (μ.map Z)
    ((memLp_map_measure_iff aestronglyMeasurable_id hZ.aestronglyMeasurable.aemeasurable).2 hZ)
  have hcov : TauCeti.covMatrix (μ.map Z) =
      Matrix.fromBlocks (crossCovMatrix μ X X) (crossCovMatrix μ X Y)
        (crossCovMatrix μ X Y)ᵀ (crossCovMatrix μ Y Y) := by
    have hproj : ∀ k : ι ⊕ ι,
        AEStronglyMeasurable (fun z : EuclideanSpace ℝ (ι ⊕ ι) => z k) (μ.map Z) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
    ext (i | i) (j | j) <;>
      rw [TauCeti.covMatrix_apply, covariance_map_fun (hproj _) (hproj _)
        hZ.aestronglyMeasurable.aemeasurable]
    · simp [Z]
    · simp [Z]
    · simpa [Z] using covariance_comm (fun ω => Y ω i) (fun ω => X ω j)
    · simp [Z]
  rwa [← hcov]

end CrossCov

/-- Two unbiased estimators `estA = estA₁ + estA₂` and `estB = estB₁ + estB₂` of a random state
with zero-mean error components whose second components are uncorrelated with each other and with
the first components. -/
structure SplitEstimators (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (ι : Type*) [Fintype ι] where
  /-- True random state vector. -/
  state : Ω → EuclideanSpace ℝ ι
  /-- Correlated component of the first estimator. -/
  estA₁ : Ω → EuclideanSpace ℝ ι
  /-- Uncorrelated component of the first estimator. -/
  estA₂ : Ω → EuclideanSpace ℝ ι
  /-- Correlated component of the second estimator. -/
  estB₁ : Ω → EuclideanSpace ℝ ι
  /-- Uncorrelated component of the second estimator. -/
  estB₂ : Ω → EuclideanSpace ℝ ι
  /-- Estimation error of the correlated component of the first estimator. -/
  errA₁ : Ω → EuclideanSpace ℝ ι
  /-- Estimation error of the uncorrelated component of the first estimator. -/
  errA₂ : Ω → EuclideanSpace ℝ ι
  /-- Estimation error of the correlated component of the second estimator. -/
  errB₁ : Ω → EuclideanSpace ℝ ι
  /-- Estimation error of the uncorrelated component of the second estimator. -/
  errB₂ : Ω → EuclideanSpace ℝ ι
  memLp_state : MemLp state 2 μ
  memLp_errA₁ : MemLp errA₁ 2 μ
  memLp_errA₂ : MemLp errA₂ 2 μ
  memLp_errB₁ : MemLp errB₁ 2 μ
  memLp_errB₂ : MemLp errB₂ 2 μ
  integral_errA₁ : ∫ ω, errA₁ ω ∂μ = 0
  integral_errA₂ : ∫ ω, errA₂ ω ∂μ = 0
  integral_errB₁ : ∫ ω, errB₁ ω ∂μ = 0
  integral_errB₂ : ∫ ω, errB₂ ω ∂μ = 0
  errA_eq : ∀ ω, errA₁ ω + errA₂ ω = (estA₁ ω + estA₂ ω) - state ω
  errB_eq : ∀ ω, errB₁ ω + errB₂ ω = (estB₁ ω + estB₂ ω) - state ω
  uncorr_A₂_B₂ : crossCovMatrix μ errA₂ errB₂ = 0
  uncorr_A₂_A₁ : crossCovMatrix μ errA₂ errA₁ = 0
  uncorr_A₂_B₁ : crossCovMatrix μ errA₂ errB₁ = 0
  uncorr_B₂_A₁ : crossCovMatrix μ errB₂ errA₁ = 0
  uncorr_B₂_B₁ : crossCovMatrix μ errB₂ errB₁ = 0

namespace SplitEstimators

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Accessors

variable [Fintype ι]

/-- First estimator `xhat_A = xhat_{A,1} + xhat_{A,2}`. -/
def estA (s : SplitEstimators Ω μ ι) (ω : Ω) : EuclideanSpace ℝ ι := s.estA₁ ω + s.estA₂ ω
theorem estA_def (s : SplitEstimators Ω μ ι) (ω : Ω) : s.estA ω = s.estA₁ ω + s.estA₂ ω := rfl

/-- Second estimator `xhat_B = xhat_{B,1} + xhat_{B,2}`. -/
def estB (s : SplitEstimators Ω μ ι) (ω : Ω) : EuclideanSpace ℝ ι := s.estB₁ ω + s.estB₂ ω
theorem estB_def (s : SplitEstimators Ω μ ι) (ω : Ω) : s.estB ω = s.estB₁ ω + s.estB₂ ω := rfl

/-- Total estimation error of `estA`. -/
def errA (s : SplitEstimators Ω μ ι) (ω : Ω) : EuclideanSpace ℝ ι := s.estA ω - s.state ω
theorem errA_def (s : SplitEstimators Ω μ ι) (ω : Ω) : s.errA ω = s.estA ω - s.state ω := rfl

/-- Total estimation error of `estB`. -/
def errB (s : SplitEstimators Ω μ ι) (ω : Ω) : EuclideanSpace ℝ ι := s.estB ω - s.state ω
theorem errB_def (s : SplitEstimators Ω μ ι) (ω : Ω) : s.errB ω = s.estB ω - s.state ω := rfl

/-- Correlated component covariance `P_A` of `estA`. -/
def covA₁ (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := crossCovMatrix μ s.errA₁ s.errA₁
theorem covA₁_def (s : SplitEstimators Ω μ ι) : s.covA₁ = crossCovMatrix μ s.errA₁ s.errA₁ := rfl

/-- Uncorrelated component covariance `Q_A` of `estA`. -/
def covA₂ (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := crossCovMatrix μ s.errA₂ s.errA₂
theorem covA₂_def (s : SplitEstimators Ω μ ι) : s.covA₂ = crossCovMatrix μ s.errA₂ s.errA₂ := rfl

/-- Correlated component covariance `P_B` of `estB`. -/
def covB₁ (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := crossCovMatrix μ s.errB₁ s.errB₁
theorem covB₁_def (s : SplitEstimators Ω μ ι) : s.covB₁ = crossCovMatrix μ s.errB₁ s.errB₁ := rfl

/-- Uncorrelated component covariance `Q_B` of `estB`. -/
def covB₂ (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := crossCovMatrix μ s.errB₂ s.errB₂
theorem covB₂_def (s : SplitEstimators Ω μ ι) : s.covB₂ = crossCovMatrix μ s.errB₂ s.errB₂ := rfl

/-- Unknown cross-covariance `P_AB` between the correlated components. -/
def crossCov₁ (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := crossCovMatrix μ s.errA₁ s.errB₁
theorem crossCov₁_def (s : SplitEstimators Ω μ ι) :
    s.crossCov₁ = crossCovMatrix μ s.errA₁ s.errB₁ := rfl

/-- Total error covariance `C_A` of `estA`. -/
def covA (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := TauCeti.covMatrix (μ.map s.errA)
theorem covA_def (s : SplitEstimators Ω μ ι) : s.covA = TauCeti.covMatrix (μ.map s.errA) := rfl

/-- Total error covariance `C_B` of `estB`. -/
def covB (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := TauCeti.covMatrix (μ.map s.errB)
theorem covB_def (s : SplitEstimators Ω μ ι) : s.covB = TauCeti.covMatrix (μ.map s.errB) := rfl

/-- Total cross-covariance `C_AB` between `errA` and `errB`. -/
def crossCov (s : SplitEstimators Ω μ ι) : Matrix ι ι ℝ := crossCovMatrix μ s.errA s.errB
theorem crossCov_def (s : SplitEstimators Ω μ ι) :
    s.crossCov = crossCovMatrix μ s.errA s.errB := rfl

theorem memLp_errA (s : SplitEstimators Ω μ ι) : MemLp s.errA 2 μ := by
  rw [show s.errA = s.errA₁ + s.errA₂ from funext fun ω => (s.errA_eq ω).symm]
  exact s.memLp_errA₁.add s.memLp_errA₂

theorem memLp_errB (s : SplitEstimators Ω μ ι) : MemLp s.errB 2 μ := by
  rw [show s.errB = s.errB₁ + s.errB₂ from funext fun ω => (s.errB_eq ω).symm]
  exact s.memLp_errB₁.add s.memLp_errB₂

theorem memLp_estA (s : SplitEstimators Ω μ ι) : MemLp s.estA 2 μ := by
  rw [show s.estA = s.errA + s.state from funext fun ω => by simp [errA_def]]
  exact s.memLp_errA.add s.memLp_state

theorem memLp_estB (s : SplitEstimators Ω μ ι) : MemLp s.estB 2 μ := by
  rw [show s.estB = s.errB + s.state from funext fun ω => by simp [errB_def]]
  exact s.memLp_errB.add s.memLp_state

theorem integral_errA [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) : ∫ ω, s.errA ω ∂μ = 0 := by
  rw [show s.errA = fun ω => s.errA₁ ω + s.errA₂ ω from funext fun ω => (s.errA_eq ω).symm,
    integral_add (s.memLp_errA₁.integrable one_le_two) (s.memLp_errA₂.integrable one_le_two),
    s.integral_errA₁, s.integral_errA₂, add_zero]

theorem integral_errB [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) : ∫ ω, s.errB ω ∂μ = 0 := by
  rw [show s.errB = fun ω => s.errB₁ ω + s.errB₂ ω from funext fun ω => (s.errB_eq ω).symm,
    integral_add (s.memLp_errB₁.integrable one_le_two) (s.memLp_errB₂.integrable one_le_two),
    s.integral_errB₁, s.integral_errB₂, add_zero]

theorem unbiased_estA [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) :
    ∫ ω, s.estA ω ∂μ = ∫ ω, s.state ω ∂μ :=
  sub_eq_zero.mp ((integral_sub (s.memLp_estA.integrable one_le_two)
    (s.memLp_state.integrable one_le_two)).symm.trans s.integral_errA)

theorem unbiased_estB [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) :
    ∫ ω, s.estB ω ∂μ = ∫ ω, s.state ω ∂μ :=
  sub_eq_zero.mp ((integral_sub (s.memLp_estB.integrable one_le_two)
    (s.memLp_state.integrable one_le_two)).symm.trans s.integral_errB)

theorem covA_eq [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) :
    s.covA = s.covA₁ + s.covA₂ := by
  rw [covA_def, ← crossCovMatrix_self_eq_covMatrix_map s.memLp_errA,
    show s.errA = s.errA₁ + s.errA₂ from funext fun ω => (s.errA_eq ω).symm,
    crossCovMatrix_add_left s.memLp_errA₁ s.memLp_errA₂ (s.memLp_errA₁.add s.memLp_errA₂),
    crossCovMatrix_add_right s.memLp_errA₁ s.memLp_errA₁ s.memLp_errA₂,
    crossCovMatrix_add_right s.memLp_errA₂ s.memLp_errA₁ s.memLp_errA₂]
  have h12 : crossCovMatrix μ s.errA₁ s.errA₂ = 0 := by
    rw [← Matrix.transpose_transpose (crossCovMatrix μ s.errA₁ s.errA₂),
      crossCovMatrix_transpose, s.uncorr_A₂_A₁, Matrix.transpose_zero]
  rw [s.uncorr_A₂_A₁, h12, add_zero, zero_add]; rfl

theorem covB_eq [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) :
    s.covB = s.covB₁ + s.covB₂ := by
  rw [covB_def, ← crossCovMatrix_self_eq_covMatrix_map s.memLp_errB,
    show s.errB = s.errB₁ + s.errB₂ from funext fun ω => (s.errB_eq ω).symm,
    crossCovMatrix_add_left s.memLp_errB₁ s.memLp_errB₂ (s.memLp_errB₁.add s.memLp_errB₂),
    crossCovMatrix_add_right s.memLp_errB₁ s.memLp_errB₁ s.memLp_errB₂,
    crossCovMatrix_add_right s.memLp_errB₂ s.memLp_errB₁ s.memLp_errB₂]
  have h12 : crossCovMatrix μ s.errB₁ s.errB₂ = 0 := by
    rw [← Matrix.transpose_transpose (crossCovMatrix μ s.errB₁ s.errB₂),
      crossCovMatrix_transpose, s.uncorr_B₂_B₁, Matrix.transpose_zero]
  rw [s.uncorr_B₂_B₁, h12, add_zero, zero_add]; rfl

theorem crossCov_eq [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) :
    s.crossCov = s.crossCov₁ := by
  rw [crossCov_def, show s.errA = s.errA₁ + s.errA₂ from funext fun ω => (s.errA_eq ω).symm,
    show s.errB = s.errB₁ + s.errB₂ from funext fun ω => (s.errB_eq ω).symm,
    crossCovMatrix_add_left s.memLp_errA₁ s.memLp_errA₂ (s.memLp_errB₁.add s.memLp_errB₂),
    crossCovMatrix_add_right s.memLp_errA₁ s.memLp_errB₁ s.memLp_errB₂,
    crossCovMatrix_add_right s.memLp_errA₂ s.memLp_errB₁ s.memLp_errB₂]
  have hA1B2 : crossCovMatrix μ s.errA₁ s.errB₂ = 0 := by
    rw [← Matrix.transpose_transpose (crossCovMatrix μ s.errA₁ s.errB₂),
      crossCovMatrix_transpose, s.uncorr_B₂_A₁, Matrix.transpose_zero]
  rw [hA1B2, s.uncorr_A₂_B₁, s.uncorr_A₂_B₂, add_zero, add_zero, add_zero]; rfl

theorem crossCov₁_mem_admissibleSplit [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι) :
    s.crossCov₁ ∈ admissibleSplit s.covA₁ s.covB₁ :=
  fromBlocks_crossCovMatrix_posSemidef s.memLp_errA₁ s.memLp_errB₁

end Accessors

section FusedEstimators

variable [Fintype ι] [DecidableEq ι]

/-- Linearly fused estimator `K_A xhat_A + K_B xhat_B`. -/
def fusedEst (s : SplitEstimators Ω μ ι) (K_A K_B : Matrix ι ι ℝ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.estA ω) + Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.estB ω)

theorem fusedEst_def (s : SplitEstimators Ω μ ι) (K_A K_B : Matrix ι ι ℝ) (ω : Ω) :
    s.fusedEst K_A K_B ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.estA ω) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.estB ω) := rfl

/-- Estimation error of the linearly fused estimator. -/
def fusedErr (s : SplitEstimators Ω μ ι) (K_A K_B : Matrix ι ι ℝ) (ω : Ω) :
    EuclideanSpace ℝ ι := s.fusedEst K_A K_B ω - s.state ω

theorem fusedErr_def (s : SplitEstimators Ω μ ι) (K_A K_B : Matrix ι ι ℝ) (ω : Ω) :
    s.fusedErr K_A K_B ω = s.fusedEst K_A K_B ω - s.state ω := rfl

theorem fusedErr_eq_of_isUnbiasedGains (s : SplitEstimators Ω μ ι) {K_A K_B : Matrix ι ι ℝ}
    (hK : IsUnbiasedGains K_A K_B) (ω : Ω) :
    s.fusedErr K_A K_B ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.errA ω) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.errB ω) := by
  have hstate : Matrix.toEuclideanCLM (𝕜 := ℝ) (K_A + K_B) (s.state ω) = s.state ω := by
    rw [hK.add_eq_one, map_one]; rfl
  have hsplit : Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.state ω) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.state ω) = s.state ω := by
    simpa [map_add, add_apply] using hstate
  have hsub : Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.errA ω) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.errB ω) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.estA ω) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.estB ω)) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.state ω) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.state ω)) := by
    rw [errA_def, errB_def, map_sub, map_sub]; abel
  rw [fusedErr_def, fusedEst_def, hsub, hsplit]

theorem integral_fusedErr [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι)
    {K_A K_B : Matrix ι ι ℝ} (hK : IsUnbiasedGains K_A K_B) :
    ∫ ω, s.fusedErr K_A K_B ω ∂μ = 0 := by
  let fA : Ω → EuclideanSpace ℝ ι := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.errA ω)
  let fB : Ω → EuclideanSpace ℝ ι := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.errB ω)
  have hA : Integrable fA μ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) K_A).comp_memLp' s.memLp_errA).integrable one_le_two
  have hB : Integrable fB μ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) K_B).comp_memLp' s.memLp_errB).integrable one_le_two
  have heq : (fun ω => s.fusedErr K_A K_B ω) = fun ω => fA ω + fB ω :=
    funext fun ω => s.fusedErr_eq_of_isUnbiasedGains hK ω
  rw [heq, integral_add hA hB,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) K_A).integral_comp_comm (s.memLp_errA.integrable one_le_two),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) K_B).integral_comp_comm (s.memLp_errB.integrable one_le_two),
    s.integral_errA, s.integral_errB, map_zero, map_zero, add_zero]

theorem unbiased_fusedEst [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι)
    {K_A K_B : Matrix ι ι ℝ} (hK : IsUnbiasedGains K_A K_B) :
    ∫ ω, s.fusedEst K_A K_B ω ∂μ = ∫ ω, s.state ω ∂μ := by
  let fA : Ω → EuclideanSpace ℝ ι := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.estA ω)
  let fB : Ω → EuclideanSpace ℝ ι := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.estB ω)
  have hA : Integrable fA μ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) K_A).comp_memLp' s.memLp_estA).integrable one_le_two
  have hB : Integrable fB μ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) K_B).comp_memLp' s.memLp_estB).integrable one_le_two
  have hsum : Matrix.toEuclideanCLM (𝕜 := ℝ) (K_A + K_B) (∫ ω, s.state ω ∂μ) =
      ∫ ω, s.state ω ∂μ := by
    rw [hK.add_eq_one, map_one]; rfl
  change ∫ ω, fA ω + fB ω ∂μ = ∫ ω, s.state ω ∂μ
  rw [integral_add hA hB,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) K_A).integral_comp_comm (s.memLp_estA.integrable one_le_two),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) K_B).integral_comp_comm (s.memLp_estB.integrable one_le_two),
    s.unbiased_estA, s.unbiased_estB]
  simpa [map_add, add_apply] using hsum

theorem covMatrix_fusedErr_eq [IsFiniteMeasure μ] (s : SplitEstimators Ω μ ι)
    {K_A K_B : Matrix ι ι ℝ} (hK : IsUnbiasedGains K_A K_B) :
    TauCeti.covMatrix (μ.map (s.fusedErr K_A K_B)) =
      fusedMSE (s.covA₁ + s.covA₂) (s.covB₁ + s.covB₂) s.crossCov₁ K_A K_B := by
  let fA : Ω → EuclideanSpace ℝ ι := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K_A (s.errA ω)
  let fB : Ω → EuclideanSpace ℝ ι := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) K_B (s.errB ω)
  have hKA : MemLp fA 2 μ := (Matrix.toEuclideanCLM (𝕜 := ℝ) K_A).comp_memLp' s.memLp_errA
  have hKB : MemLp fB 2 μ := (Matrix.toEuclideanCLM (𝕜 := ℝ) K_B).comp_memLp' s.memLp_errB
  have hfun : s.fusedErr K_A K_B = fA + fB := funext fun ω => s.fusedErr_eq_of_isUnbiasedGains hK ω
  have hF : MemLp (s.fusedErr K_A K_B) 2 μ := by rw [hfun]; exact hKA.add hKB
  have hAA : crossCovMatrix μ s.errA s.errA = s.covA₁ + s.covA₂ := by
    rw [crossCovMatrix_self_eq_covMatrix_map s.memLp_errA, ← covA_def, s.covA_eq]
  have hBB : crossCovMatrix μ s.errB s.errB = s.covB₁ + s.covB₂ := by
    rw [crossCovMatrix_self_eq_covMatrix_map s.memLp_errB, ← covB_def, s.covB_eq]
  have hBA : crossCovMatrix μ s.errB s.errA = s.crossCov₁ᵀ := by
    rw [← crossCovMatrix_transpose, ← crossCov_def, s.crossCov_eq]
  rw [← crossCovMatrix_self_eq_covMatrix_map hF, hfun,
    crossCovMatrix_add_left hKA hKB (hKA.add hKB),
    crossCovMatrix_add_right hKA hKA hKB, crossCovMatrix_add_right hKB hKA hKB,
    crossCovMatrix_toEuclideanCLM_left K_A s.memLp_errA hKA,
    crossCovMatrix_toEuclideanCLM_left K_A s.memLp_errA hKB,
    crossCovMatrix_toEuclideanCLM_left K_B s.memLp_errB hKA,
    crossCovMatrix_toEuclideanCLM_left K_B s.memLp_errB hKB,
    crossCovMatrix_toEuclideanCLM_right K_A s.memLp_errA s.memLp_errA,
    crossCovMatrix_toEuclideanCLM_right K_B s.memLp_errA s.memLp_errB,
    crossCovMatrix_toEuclideanCLM_right K_A s.memLp_errB s.memLp_errA,
    crossCovMatrix_toEuclideanCLM_right K_B s.memLp_errB s.memLp_errB,
    hAA, hBB, ← crossCov_def, s.crossCov_eq, hBA, fusedMSE_def]
  simp only [Matrix.mul_assoc]; abel

end FusedEstimators

end SplitEstimators

private lemma memLp_euclid_of_top {α κ : Type*} [Finite α] [Fintype κ]
    [mα : MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (htop : mα = ⊤) (f : α → EuclideanSpace ℝ κ) : MemLp f 2 μ := by
  classical
  let : Fintype α := Fintype.ofFinite α
  subst htop
  exact (memLp_top_of_bound measurable_from_top.aestronglyMeasurable (∑ a : α, ‖f a‖)
    (ae_of_all _ fun a => Finset.single_le_sum (fun x _ => norm_nonneg (f x))
      (Finset.mem_univ a))).mono_exponent le_top

private lemma integral_eq_zero_of_flip {κ : Type*} [DecidableEq κ] [Fintype κ]
    {mΩ : MeasurableSpace (κ → Bool)} [MeasurableSingletonClass (κ → Bool)]
    (p : PMF (κ → Bool)) (hp : ∀ ω, (p ω).toReal = (Fintype.card (κ → Bool) : ℝ)⁻¹)
    (k : κ) (g : (κ → Bool) → ℝ)
    (hneg : ∀ ω, g (Function.update ω k (!ω k)) = -g ω) :
    ∫ ω, g ω ∂p.toMeasure = 0 := by
  rw [PMF.integral_eq_sum]
  simp_rw [hp, smul_eq_mul, ← Finset.mul_sum]
  let swap : (κ → Bool) ≃ (κ → Bool) :=
    { toFun := fun ω => Function.update ω k (!ω k)
      invFun := fun ω => Function.update ω k (!ω k)
      left_inv := fun ω => by ext j; by_cases hj : j = k <;> simp [Function.update, hj]
      right_inv := fun ω => by ext j; by_cases hj : j = k <;> simp [Function.update, hj] }
  have hsum : ∑ ω, g ω = ∑ ω, (-g ω) := by
    conv_lhs => rw [← Equiv.sum_comp swap]
    exact Finset.sum_congr rfl fun ω _ => hneg ω
  rw [Finset.sum_neg_distrib] at hsum
  have hzero : ∑ ω, g ω = 0 := by linarith
  rw [hzero, mul_zero]

/-- Every split-admissible cross-covariance `P_AB ∈ admissibleSplit P_A P_B` together with
positive-semidefinite independent covariances `Q_A, Q_B` is realized by an explicit
probability space and split random estimators. -/
theorem exists_splitEstimators_of_admissibleSplit.{u} {ι : Type u} [Fintype ι]
    {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ} (hQA : Q_A.PosSemidef) (hQB : Q_B.PosSemidef)
    (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s : SplitEstimators Ω μ ι),
      s.covA₁ = P_A ∧ s.covA₂ = Q_A ∧ s.covB₁ = P_B ∧ s.covB₂ = Q_B ∧
        s.crossCov₁ = P_AB := by
  classical
  let κ := (ι ⊕ ι) ⊕ (ι ⊕ ι)
  let Ω := κ → Bool
  let mΩ : MeasurableSpace Ω := ⊤
  have hsing : @MeasurableSingletonClass Ω mΩ := ⟨fun _ => trivial⟩
  have hcard_ne : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p : PMF Ω := PMF.ofFintype (fun _ : Ω => (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _)])
  let μ : Measure Ω := p.toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  have hp : ∀ ω : Ω, (p ω).toReal = (Fintype.card Ω : ℝ)⁻¹ := fun ω => by
    simp [p, PMF.ofFintype_apply]
  let rad : Bool → ℝ := fun b => if b then 1 else -1
  let Z : Ω → EuclideanSpace ℝ κ := fun ω => WithLp.toLp 2 (fun k => rad (ω k))
  have hint_rad : ∀ k : κ, ∫ ω : Ω, rad (ω k) ∂μ = 0 := fun k =>
    integral_eq_zero_of_flip p hp k (fun ω => rad (ω k)) fun ω => by
      rw [Function.update_self]; cases ω k <;> simp [rad]
  have hint_mul : ∀ k₁ k₂ : κ,
      ∫ ω : Ω, rad (ω k₁) * rad (ω k₂) ∂μ = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    by_cases hkk : k₁ = k₂
    · subst hkk; simp [show (fun ω : Ω => rad (ω k₁) * rad (ω k₁)) = fun _ => (1 : ℝ) from
        funext fun ω => by cases ω k₁ <;> simp [rad]]
    · simp only [hkk, ↓reduceIte]
      exact integral_eq_zero_of_flip p hp k₁ (fun ω => rad (ω k₁) * rad (ω k₂)) fun ω => by
        simp only [Function.update, Ne.symm hkk, ↓reduceDIte]
        cases ω k₁ <;> cases ω k₂ <;> simp [rad]
  have hZmem : MemLp Z 2 μ := memLp_euclid_of_top μ rfl Z
  have hZ0 : ∫ ω : Ω, Z ω ∂μ = 0 := by
    apply PiLp.ext; intro k
    simpa [Z, hint_rad k] using
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hZmem.integrable one_le_two)).symm
  have hZcov : crossCovMatrix μ Z Z = 1 := by
    ext k₁ k₂
    rw [crossCovMatrix_eq_integral_mul_of_integral_eq_zero hZmem hZmem hZ0 hZ0]
    simpa [Z, Matrix.one_apply] using hint_mul k₁ k₂
  let MP : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks P_A P_AB P_ABᵀ P_B
  let MQ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks Q_A 0 0 Q_B
  let M : Matrix κ κ ℝ := Matrix.fromBlocks MP 0 0 MQ
  have hM : M.PosSemidef := posSemidef_fromBlocks_zero
    ((mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB) (posSemidef_fromBlocks_zero hQA hQB)
  let W : Ω → EuclideanSpace ℝ κ := fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) (Z ω)
  have hWmem : MemLp W 2 μ := memLp_euclid_of_top μ rfl W
  have hW0 : ∫ ω : Ω, W ω ∂μ = 0 := by
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)).integral_comp_comm
      (hZmem.integrable one_le_two), hZ0, map_zero]
  have hWcov : crossCovMatrix μ W W = M := by
    have h1 : crossCovMatrix μ W W = CFC.sqrt M * crossCovMatrix μ Z W :=
      crossCovMatrix_toEuclideanCLM_left (CFC.sqrt M) hZmem hWmem
    have h2 : crossCovMatrix μ Z W = crossCovMatrix μ Z Z * (CFC.sqrt M)ᵀ :=
      crossCovMatrix_toEuclideanCLM_right (CFC.sqrt M) hZmem hZmem
    rw [h1, h2, hZcov, Matrix.one_mul, hM.sqrt_mul_transpose_sqrt]
  let proj (f : ι → κ) : Ω → EuclideanSpace ℝ ι := fun ω => WithLp.toLp 2 fun i => W ω (f i)
  have hint_proj (f : ι → κ) : ∫ ω : Ω, proj f ω ∂μ = 0 := by
    apply PiLp.ext; intro i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      ((memLp_euclid_of_top μ rfl (proj f)).integrable one_le_two)
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (f i)).integral_comp_comm
      (hWmem.integrable one_le_two)
    have h0 : ∫ ω : Ω, W ω (f i) ∂μ = 0 := by simpa [hW0] using h2
    simpa [proj] using h1.symm.trans h0
  have hcov_proj (f g : ι → κ) (i j : ι) :
      crossCovMatrix μ (proj f) (proj g) i j = M (f i) (g j) := by
    change cov[fun ω => W ω (f i), fun ω => W ω (g j); μ] = M (f i) (g j)
    rw [← crossCovMatrix_apply μ W W (f i) (g j), hWcov]
  let fA₁ : ι → κ := fun i => Sum.inl (Sum.inl i)
  let fB₁ : ι → κ := fun i => Sum.inl (Sum.inr i)
  let fA₂ : ι → κ := fun i => Sum.inr (Sum.inl i)
  let fB₂ : ι → κ := fun i => Sum.inr (Sum.inr i)
  let s : SplitEstimators Ω μ ι :=
    { state := 0, estA₁ := proj fA₁, estA₂ := proj fA₂, estB₁ := proj fB₁, estB₂ := proj fB₂,
      errA₁ := proj fA₁, errA₂ := proj fA₂, errB₁ := proj fB₁, errB₂ := proj fB₂,
      memLp_state := memLp_euclid_of_top μ rfl 0, memLp_errA₁ := memLp_euclid_of_top μ rfl _,
      memLp_errA₂ := memLp_euclid_of_top μ rfl _, memLp_errB₁ := memLp_euclid_of_top μ rfl _,
      memLp_errB₂ := memLp_euclid_of_top μ rfl _, integral_errA₁ := hint_proj _,
      integral_errA₂ := hint_proj _, integral_errB₁ := hint_proj _,
      integral_errB₂ := hint_proj _, errA_eq := fun _ => by simp, errB_eq := fun _ => by simp,
      uncorr_A₂_B₂ := by ext i j; rw [hcov_proj fA₂ fB₂ i j]; rfl
      uncorr_A₂_A₁ := by ext i j; rw [hcov_proj fA₂ fA₁ i j]; rfl
      uncorr_A₂_B₁ := by ext i j; rw [hcov_proj fA₂ fB₁ i j]; rfl
      uncorr_B₂_A₁ := by ext i j; rw [hcov_proj fB₂ fA₁ i j]; rfl
      uncorr_B₂_B₁ := by ext i j; rw [hcov_proj fB₂ fB₁ i j]; rfl }
  refine ⟨Ω, mΩ, μ, hprob, s, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [SplitEstimators.covA₁_def, hcov_proj fA₁ fA₁ i j]; rfl
  · ext i j; rw [SplitEstimators.covA₂_def, hcov_proj fA₂ fA₂ i j]; rfl
  · ext i j; rw [SplitEstimators.covB₁_def, hcov_proj fB₁ fB₁ i j]; rfl
  · ext i j; rw [SplitEstimators.covB₂_def, hcov_proj fB₂ fB₂ i j]; rfl
  · ext i j; rw [SplitEstimators.crossCov₁_def, hcov_proj fA₁ fB₁ i j]; rfl

end ProbabilisticModel

section Conservativeness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conservativeness of a linear fusion `(K_A, K_B, B_F)` for split covariances
`(P_A, Q_A, P_B, Q_B)`. -/
def IsConservativeFusion (P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ) : Prop :=
  IsUnbiasedGains K_A K_B ∧ B_F.PosDef ∧
    ∀ P_AB ∈ admissibleSplit P_A P_B,
      fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B ≤ B_F

theorem isConservativeFusion_def (P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ) :
    IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F ↔
      IsUnbiasedGains K_A K_B ∧ B_F.PosDef ∧
        ∀ P_AB ∈ admissibleSplit P_A P_B,
          fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B ≤ B_F := Iff.rfl

@[simp, grind =]
theorem isConservativeFusion_iff (P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ) :
    IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F ↔
      IsUnbiasedGains K_A K_B ∧ B_F.PosDef ∧
        ∀ P_AB ∈ admissibleSplit P_A P_B,
          fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B ≤ B_F := Iff.rfl

/-- Union set `V(K) = ⋃_{P_AB ∈ A_Split} E(C_F(K, P_AB))` of fused MSE ellipsoids. -/
def fusedVolume (P_A Q_A P_B Q_B K_A K_B : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  ⋃ P_AB ∈ admissibleSplit P_A P_B,
    ellipsoid (fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B)

theorem fusedVolume_def (P_A Q_A P_B Q_B K_A K_B : Matrix ι ι ℝ) :
    fusedVolume P_A Q_A P_B Q_B K_A K_B =
      ⋃ P_AB ∈ admissibleSplit P_A P_B,
        ellipsoid (fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B) := rfl

@[simp, grind =]
theorem mem_fusedVolume_iff (P_A Q_A P_B Q_B K_A K_B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ∈ fusedVolume P_A Q_A P_B Q_B K_A K_B ↔
      ∃ P_AB ∈ admissibleSplit P_A P_B,
        x ∈ ellipsoid (fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB K_A K_B) := by simp [fusedVolume]

/-- Geometric characterization of conservativeness: `V(K) ⊆ E(B_F)` iff `(K, B_F)` is a
conservative fusion. -/
theorem fusedVolume_subset_ellipsoid_iff {P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hK : IsUnbiasedGains K_A K_B) (hBF : B_F.PosDef) :
    fusedVolume P_A Q_A P_B Q_B K_A K_B ⊆ ellipsoid B_F ↔
      IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F := by
  rw [fusedVolume_def, Set.iUnion₂_subset_iff, isConservativeFusion_iff]
  refine ⟨fun h => ⟨hK, hBF, fun P_AB hP => ?_⟩, fun ⟨_, _, h⟩ P_AB hP => ?_⟩
  · exact (ellipsoid_subset_ellipsoid_iff (posDef_fusedMSE_of_split hP hQA hQB hK) hBF).mp
      (h P_AB hP)
  · exact (ellipsoid_subset_ellipsoid_iff (posDef_fusedMSE_of_split hP hQA hQB hK) hBF).mpr
      (h P_AB hP)

end Conservativeness

section CIAndSCI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Precision matrix `ω C_A⁻¹ + (1 - ω) C_B⁻¹` of Covariance Intersection (CI). -/
def ciPrecision (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ := ω • C_A⁻¹ + (1 - ω) • C_B⁻¹
theorem ciPrecision_def (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    ciPrecision C_A C_B ω = ω • C_A⁻¹ + (1 - ω) • C_B⁻¹ := rfl

/-- Covariance bound `B_CI(ω) = (ω C_A⁻¹ + (1 - ω) C_B⁻¹)⁻¹` of Covariance Intersection. -/
def ciBound (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ := (ciPrecision C_A C_B ω)⁻¹
theorem ciBound_def (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    ciBound C_A C_B ω = (ciPrecision C_A C_B ω)⁻¹ := rfl

/-- First CI gain `ω B_CI(ω) C_A⁻¹`. -/
def ciGainA (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ := ω • (ciBound C_A C_B ω * C_A⁻¹)
theorem ciGainA_def (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    ciGainA C_A C_B ω = ω • (ciBound C_A C_B ω * C_A⁻¹) := rfl

/-- Second CI gain `(1 - ω) B_CI(ω) C_B⁻¹`. -/
def ciGainB (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  (1 - ω) • (ciBound C_A C_B ω * C_B⁻¹)
theorem ciGainB_def (C_A C_B : Matrix ι ι ℝ) (ω : ℝ) :
    ciGainB C_A C_B ω = (1 - ω) • (ciBound C_A C_B ω * C_B⁻¹) := rfl

/-- Precision matrix `A(ω) = (P_A + ω Q_A)⁻¹` appearing in SCI. -/
def sciA (P_A Q_A : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ := (P_A + ω • Q_A)⁻¹
theorem sciA_def (P_A Q_A : Matrix ι ι ℝ) (ω : ℝ) : sciA P_A Q_A ω = (P_A + ω • Q_A)⁻¹ := rfl

/-- Precision matrix `B(ω) = (P_B + ω Q_B)⁻¹` appearing in SCI. -/
def sciB (P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ := (P_B + ω • Q_B)⁻¹
theorem sciB_def (P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : sciB P_B Q_B ω = (P_B + ω • Q_B)⁻¹ := rfl

/-- SCI precision matrix `H_SCI(ω) = ω A(ω) + (1 - ω) B(1 - ω)`. -/
def sciPrecision (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  ω • sciA P_A Q_A ω + (1 - ω) • sciB P_B Q_B (1 - ω)
theorem sciPrecision_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciPrecision P_A Q_A P_B Q_B ω =
      ω • sciA P_A Q_A ω + (1 - ω) • sciB P_B Q_B (1 - ω) := rfl

/-- SCI covariance bound `B_SCI(ω) = H_SCI(ω)⁻¹`. -/
def sciBound (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  (sciPrecision P_A Q_A P_B Q_B ω)⁻¹
theorem sciBound_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciBound P_A Q_A P_B Q_B ω = (sciPrecision P_A Q_A P_B Q_B ω)⁻¹ := rfl

/-- First SCI gain `K_A(ω) = ω B_SCI(ω) A(ω)`. -/
def sciGainA (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  ω • (sciBound P_A Q_A P_B Q_B ω * sciA P_A Q_A ω)
theorem sciGainA_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciGainA P_A Q_A P_B Q_B ω = ω • (sciBound P_A Q_A P_B Q_B ω * sciA P_A Q_A ω) := rfl

/-- Second SCI gain `K_B(ω) = (1 - ω) B_SCI(ω) B(1 - ω)`. -/
def sciGainB (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  (1 - ω) • (sciBound P_A Q_A P_B Q_B ω * sciB P_B Q_B (1 - ω))
theorem sciGainB_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (ω : ℝ) :
    sciGainB P_A Q_A P_B Q_B ω =
      (1 - ω) • (sciBound P_A Q_A P_B Q_B ω * sciB P_B Q_B (1 - ω)) := rfl

theorem sciA_zero (P_A Q_A : Matrix ι ι ℝ) : sciA P_A Q_A 0 = P_A⁻¹ := by simp [sciA]
theorem sciA_one (P_A Q_A : Matrix ι ι ℝ) : sciA P_A Q_A 1 = (P_A + Q_A)⁻¹ := by simp [sciA]
theorem sciB_zero (P_B Q_B : Matrix ι ι ℝ) : sciB P_B Q_B 0 = P_B⁻¹ := by simp [sciB]
theorem sciB_one (P_B Q_B : Matrix ι ι ℝ) : sciB P_B Q_B 1 = (P_B + Q_B)⁻¹ := by simp [sciB]

theorem sciA_isSymm {P_A Q_A : Matrix ι ι ℝ} (hPA : P_A.IsSymm) (hQA : Q_A.IsSymm) (ω : ℝ) :
    (sciA P_A Q_A ω).IsSymm := (hPA.add (hQA.smul ω)).inv

theorem sciB_isSymm {P_B Q_B : Matrix ι ι ℝ} (hPB : P_B.IsSymm) (hQB : Q_B.IsSymm) (ω : ℝ) :
    (sciB P_B Q_B ω).IsSymm := (hPB.add (hQB.smul ω)).inv

theorem sciA_posDef {P_A Q_A : Matrix ι ι ℝ} (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef)
    {ω : ℝ} (hω : 0 ≤ ω) : (sciA P_A Q_A ω).PosDef := (hPA.add_posSemidef (hQA.smul hω)).inv

theorem sciB_posDef {P_B Q_B : Matrix ι ι ℝ} (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    {ω : ℝ} (hω : 0 ≤ ω) : (sciB P_B Q_B ω).PosDef := (hPB.add_posSemidef (hQB.smul hω)).inv

theorem sciA_posDef_of_pos {P_A Q_A : Matrix ι ι ℝ} (hPA : P_A.PosSemidef) (hQA : Q_A.PosDef)
    {ω : ℝ} (hω : 0 < ω) : (sciA P_A Q_A ω).PosDef :=
  (Matrix.PosDef.posSemidef_add hPA (hQA.smul hω)).inv

theorem sciB_posDef_of_pos {P_B Q_B : Matrix ι ι ℝ} (hPB : P_B.PosSemidef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : 0 < ω) : (sciB P_B Q_B ω).PosDef :=
  (Matrix.PosDef.posSemidef_add hPB (hQB.smul hω)).inv

theorem sciPrecision_isSymm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.IsSymm) (hQA : Q_A.IsSymm) (hPB : P_B.IsSymm) (hQB : Q_B.IsSymm) (ω : ℝ) :
    (sciPrecision P_A Q_A P_B Q_B ω).IsSymm :=
  ((sciA_isSymm hPA hQA ω).smul ω).add ((sciB_isSymm hPB hQB (1 - ω)).smul (1 - ω))

theorem sciPrecision_posDef {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) : (sciPrecision P_A Q_A P_B Q_B ω).PosDef := by
  have hA := sciA_posDef hPA hQA hω.1
  have hB := sciB_posDef hPB hQB (sub_nonneg.mpr hω.2)
  rcases eq_or_lt_of_le hω.1 with rfl | hωpos
  · simpa [sciPrecision] using hB
  · exact (hA.smul hωpos).add_posSemidef (hB.posSemidef.smul (sub_nonneg.mpr hω.2))

theorem sciPrecision_posDef_of_posDef_add {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hQA : Q_A.PosDef) (hPB : P_B.PosSemidef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) : (sciPrecision P_A Q_A P_B Q_B ω).PosDef := by
  rcases eq_or_lt_of_le hω.1 with rfl | hωpos
  · simpa [sciPrecision] using sciB_posDef_of_pos hPB hQB zero_lt_one
  · rcases eq_or_lt_of_le hω.2 with rfl | hωlt
    · simpa [sciPrecision] using sciA_posDef_of_pos hPA hQA zero_lt_one
    · exact ((sciA_posDef_of_pos hPA hQA hωpos).smul hωpos).add
        ((sciB_posDef_of_pos hPB hQB (sub_pos.mpr hωlt)).smul (sub_pos.mpr hωlt))

theorem sciBound_posDef {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) : (sciBound P_A Q_A P_B Q_B ω).PosDef :=
  (sciPrecision_posDef hPA hQA hPB hQB hω).inv

theorem sciBound_zero {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef) : sciBound P_A Q_A P_B Q_B 0 = P_B + Q_B := by
  let : Invertible (P_B + Q_B) := (hPB.add_posSemidef hQB).isUnit.invertible
  simp [sciBound, sciPrecision, sciB_one, Matrix.inv_inv_of_invertible]

theorem sciBound_one {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) : sciBound P_A Q_A P_B Q_B 1 = P_A + Q_A := by
  let : Invertible (P_A + Q_A) := (hPA.add_posSemidef hQA).isUnit.invertible
  simp [sciBound, sciPrecision, sciA_one, Matrix.inv_inv_of_invertible]

theorem sciBound_mul_sciPrecision_of_isUnit {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hH : IsUnit (sciPrecision P_A Q_A P_B Q_B ω)) :
    sciBound P_A Q_A P_B Q_B ω * sciPrecision P_A Q_A P_B Q_B ω = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)

theorem sciPrecision_mul_sciBound_of_isUnit {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hH : IsUnit (sciPrecision P_A Q_A P_B Q_B ω)) :
    sciPrecision P_A Q_A P_B Q_B ω * sciBound P_A Q_A P_B Q_B ω = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)

theorem isUnbiasedGains_sciGains_of_isUnit {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {ω : ℝ}
    (hH : IsUnit (sciPrecision P_A Q_A P_B Q_B ω)) :
    IsUnbiasedGains (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω) := by
  rw [isUnbiasedGains_iff, sciGainA_def, sciGainB_def, ← Matrix.mul_smul, ← Matrix.mul_smul,
    ← Matrix.mul_add]
  exact sciBound_mul_sciPrecision_of_isUnit hH

theorem isUnbiasedGains_sciGains {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    IsUnbiasedGains (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω) :=
  isUnbiasedGains_sciGains_of_isUnit (sciPrecision_posDef hPA hQA hPB hQB hω).isUnit

private lemma posSemidef_of_conj_inv_self {H BF D : Matrix ι ι ℝ}
    (hBFs : BF.IsSymm) (hHB : H * BF = 1) (hBH : BF * H = 1)
    (hmid : (H * D * H).PosSemidef) : D.PosSemidef := by
  have hD : D = BF * (H * D * H) * BF := by
    calc D = (BF * H) * D * (H * BF) := by rw [hBH, hHB, Matrix.one_mul, Matrix.mul_one]
      _ = BF * (H * D * H) * BF := by simp only [Matrix.mul_assoc]
  rw [hD]
  nth_rewrite 2 [← hBFs.eq]
  exact posSemidef_mul_mul_transpose hmid BF

private lemma sci_cong_identity {P_A Q_A P_B Q_B P_AB A B H BF KA KB : Matrix ι ι ℝ} {ω : ℝ}
    (hAs : A.IsSymm) (hBs : B.IsSymm) (hHs : H.IsSymm) (hHB : H * BF = 1)
    (hHdef : H = ω • A + (1 - ω) • B) (hKA : KA = ω • (BF * A)) (hKB : KB = (1 - ω) • (BF * B))
    (hAeq : A * (P_A + ω • Q_A) * A = A) (hBeq : B * (P_B + (1 - ω) • Q_B) * B = B) :
    H * (BF - fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB KA KB) * H =
      (ω * (1 - ω)) • (Matrix.fromCols A (-B) * Matrix.fromBlocks P_A P_AB P_ABᵀ P_B *
        (Matrix.fromCols A (-B))ᵀ) := by
  have hHKA : H * KA = ω • A := by
    rw [hKA, Matrix.mul_smul, ← Matrix.mul_assoc, hHB, Matrix.one_mul]
  have hHKB : H * KB = (1 - ω) • B := by
    rw [hKB, Matrix.mul_smul, ← Matrix.mul_assoc, hHB, Matrix.one_mul]
  have hKAT_H : KAᵀ * H = ω • A := by
    rw [← Matrix.transpose_transpose (KAᵀ * H), Matrix.transpose_mul, Matrix.transpose_transpose,
      hHs.eq, hHKA, Matrix.transpose_smul, hAs.eq]
  have hKBT_H : KBᵀ * H = (1 - ω) • B := by
    rw [← Matrix.transpose_transpose (KBᵀ * H), Matrix.transpose_mul, Matrix.transpose_transpose,
      hHs.eq, hHKB, Matrix.transpose_smul, hBs.eq]
  have h1 : H * (KA * (P_A + Q_A) * KAᵀ) * H = ω ^ 2 • (A * (P_A + Q_A) * A) := by
    rw [show H * (KA * (P_A + Q_A) * KAᵀ) * H = (H * KA) * (P_A + Q_A) * (KAᵀ * H) by
      simp only [Matrix.mul_assoc], hHKA, hKAT_H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have h2 : H * (KA * P_AB * KBᵀ) * H = (ω * (1 - ω)) • (A * P_AB * B) := by
    rw [show H * (KA * P_AB * KBᵀ) * H = (H * KA) * P_AB * (KBᵀ * H) by
      simp only [Matrix.mul_assoc], hHKA, hKBT_H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (1 - ω) ω]
  have h3 : H * (KB * P_ABᵀ * KAᵀ) * H = (ω * (1 - ω)) • (B * P_ABᵀ * A) := by
    rw [show H * (KB * P_ABᵀ * KAᵀ) * H = (H * KB) * P_ABᵀ * (KAᵀ * H) by
      simp only [Matrix.mul_assoc], hHKB, hKAT_H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h4 : H * (KB * (P_B + Q_B) * KBᵀ) * H = (1 - ω) ^ 2 • (B * (P_B + Q_B) * B) := by
    rw [show H * (KB * (P_B + Q_B) * KBᵀ) * H = (H * KB) * (P_B + Q_B) * (KBᵀ * H) by
      simp only [Matrix.mul_assoc], hHKB, hKBT_H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have hLHS : H * (BF - fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB KA KB) * H =
      H - (ω ^ 2 • (A * (P_A + Q_A) * A) + (ω * (1 - ω)) • (A * P_AB * B) +
        (ω * (1 - ω)) • (B * P_ABᵀ * A) + (1 - ω) ^ 2 • (B * (P_B + Q_B) * B)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, show H * BF * H = H by rw [hHB, Matrix.one_mul],
      fusedMSE_def, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, h1, h2, h3, h4]
  have hRHS : Matrix.fromCols A (-B) * Matrix.fromBlocks P_A P_AB P_ABᵀ P_B *
      (Matrix.fromCols A (-B))ᵀ =
      A * P_A * A - A * P_AB * B - B * P_ABᵀ * A + B * P_B * B := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
      Matrix.transpose_neg, hAs.eq, hBs.eq]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]; abel
  have htermA : ω • A - ω ^ 2 • (A * (P_A + Q_A) * A) = (ω * (1 - ω)) • (A * P_A * A) := by
    have hA1 : ω • A = ω • (A * P_A * A + ω • (A * Q_A * A)) := by
      calc ω • A = ω • (A * (P_A + ω • Q_A) * A) := by rw [hAeq]
        _ = ω • (A * P_A * A + ω • (A * Q_A * A)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hA1, show A * (P_A + Q_A) * A = A * P_A * A + A * Q_A * A by
      simp only [Matrix.mul_add, Matrix.add_mul]]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htermB : (1 - ω) • B - (1 - ω) ^ 2 • (B * (P_B + Q_B) * B) =
      (ω * (1 - ω)) • (B * P_B * B) := by
    have hB1 : (1 - ω) • B = (1 - ω) • (B * P_B * B + (1 - ω) • (B * Q_B * B)) := by
      calc (1 - ω) • B = (1 - ω) • (B * (P_B + (1 - ω) • Q_B) * B) := by rw [hBeq]
        _ = (1 - ω) • (B * P_B * B + (1 - ω) • (B * Q_B * B)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hB1, show B * (P_B + Q_B) * B = B * P_B * B + B * Q_B * B by
      simp only [Matrix.mul_add, Matrix.add_mul]]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hLHS, hRHS, show H - (ω ^ 2 • (A * (P_A + Q_A) * A) +
      (ω * (1 - ω)) • (A * P_AB * B) + (ω * (1 - ω)) • (B * P_ABᵀ * A) +
      (1 - ω) ^ 2 • (B * (P_B + Q_B) * B)) = (ω • A - ω ^ 2 • (A * (P_A + Q_A) * A)) +
        ((1 - ω) • B - (1 - ω) ^ 2 • (B * (P_B + Q_B) * B)) -
        (ω * (1 - ω)) • (A * P_AB * B + B * P_ABᵀ * A) by
    rw [hHdef]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring,
    htermA, htermB]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem sci_fusedMSE_le_of_isUnit {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hPAs : P_A.IsSymm) (hQAs : Q_A.IsSymm) (hPBs : P_B.IsSymm) (hQBs : Q_B.IsSymm)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1)
    (hAunit : IsUnit (P_A + ω • Q_A)) (hBunit : IsUnit (P_B + (1 - ω) • Q_B))
    (hHunit : IsUnit (sciPrecision P_A Q_A P_B Q_B ω))
    (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB
      (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω) ≤
      sciBound P_A Q_A P_B Q_B ω := by
  have hHB := sciPrecision_mul_sciBound_of_isUnit hHunit
  have hBH := sciBound_mul_sciPrecision_of_isUnit hHunit
  have hAeq : sciA P_A Q_A ω * (P_A + ω • Q_A) * sciA P_A Q_A ω = sciA P_A Q_A ω := by
    rw [sciA_def, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAunit),
      Matrix.one_mul]
  have hBeq : sciB P_B Q_B (1 - ω) * (P_B + (1 - ω) • Q_B) * sciB P_B Q_B (1 - ω) =
      sciB P_B Q_B (1 - ω) := by
    rw [sciB_def, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hBunit),
      Matrix.one_mul]
  have hconj := sci_cong_identity (P_AB := P_AB) (sciA_isSymm hPAs hQAs ω)
    (sciB_isSymm hPBs hQBs (1 - ω)) (sciPrecision_isSymm hPAs hQAs hPBs hQBs ω)
    hHB rfl rfl rfl hAeq hBeq
  have hmid : (sciPrecision P_A Q_A P_B Q_B ω * (sciBound P_A Q_A P_B Q_B ω -
      fusedMSE (P_A + Q_A) (P_B + Q_B) P_AB
        (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω)) *
      sciPrecision P_A Q_A P_B Q_B ω).PosSemidef := by
    rw [sciGainA_def, sciGainB_def, hconj]
    exact (posSemidef_mul_mul_transpose ((mem_admissibleSplit_iff P_A P_B P_AB).mp hPAB)
      (Matrix.fromCols (sciA P_A Q_A ω) (-sciB P_B Q_B (1 - ω)))).smul
        (mul_nonneg hω.1 (sub_nonneg.mpr hω.2))
  rw [Matrix.le_iff]
  exact posSemidef_of_conj_inv_self (sciPrecision_isSymm hPAs hQAs hPBs hQBs ω).inv hHB hBH hmid

/-- SCI defines a conservative fusion for all `ω ∈ [0, 1]` whenever `P_A, P_B` are positive
definite and `Q_A, Q_B` are positive semidefinite (covering both general SCI and CI). -/
theorem isConservativeFusion_sci {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    IsConservativeFusion P_A Q_A P_B Q_B
      (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω)
      (sciBound P_A Q_A P_B Q_B ω) :=
  ⟨isUnbiasedGains_sciGains hPA hQA hPB hQB hω, sciBound_posDef hPA hQA hPB hQB hω,
    fun _ hPAB => sci_fusedMSE_le_of_isUnit hPA.isHermitian.isSymm hQA.isHermitian.isSymm
      hPB.isHermitian.isSymm hQB.isHermitian.isSymm hω
      (hPA.add_posSemidef (hQA.smul hω.1)).isUnit
      (hPB.add_posSemidef (hQB.smul (sub_nonneg.mpr hω.2))).isUnit
      (sciPrecision_posDef hPA hQA hPB hQB hω).isUnit hPAB⟩

/-- SCI also defines a conservative fusion when `P_A, P_B` are positive semidefinite and
`Q_A, Q_B` are positive definite (covering the Information Filter limit `P_A = P_B = 0`). -/
theorem isConservativeFusion_sci_of_posDef_add {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hQA : Q_A.PosDef) (hPB : P_B.PosSemidef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    IsConservativeFusion P_A Q_A P_B Q_B
      (sciGainA P_A Q_A P_B Q_B ω) (sciGainB P_A Q_A P_B Q_B ω)
      (sciBound P_A Q_A P_B Q_B ω) := by
  have hHpos := sciPrecision_posDef_of_posDef_add hPA hQA hPB hQB hω
  refine ⟨isUnbiasedGains_sciGains_of_isUnit hHpos.isUnit, hHpos.inv, fun P_AB hPAB => ?_⟩
  rcases eq_or_lt_of_le hω.1 with rfl | hωpos
  · have hunit := (Matrix.PosDef.posSemidef_add hPB hQB).isUnit
    let : Invertible (P_B + Q_B) := hunit.invertible
    have hKB : sciGainB P_A Q_A P_B Q_B 0 = 1 := by
      simp [sciGainB, sciBound, sciPrecision, sciB_one, Matrix.inv_inv_of_invertible,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
    have hKA : sciGainA P_A Q_A P_B Q_B 0 = 0 := by simp [sciGainA]
    have hBF : sciBound P_A Q_A P_B Q_B 0 = P_B + Q_B := by
      simp [sciBound, sciPrecision, sciB_one, Matrix.inv_inv_of_invertible]
    rw [hKA, hKB, hBF]; simp [fusedMSE]
  · rcases eq_or_lt_of_le hω.2 with rfl | hωlt
    · have hunit := (Matrix.PosDef.posSemidef_add hPA hQA).isUnit
      let : Invertible (P_A + Q_A) := hunit.invertible
      have hKA : sciGainA P_A Q_A P_B Q_B 1 = 1 := by
        simp [sciGainA, sciBound, sciPrecision, sciA_one, Matrix.inv_inv_of_invertible,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
      have hKB : sciGainB P_A Q_A P_B Q_B 1 = 0 := by simp [sciGainB]
      have hBF : sciBound P_A Q_A P_B Q_B 1 = P_A + Q_A := by
        simp [sciBound, sciPrecision, sciA_one, Matrix.inv_inv_of_invertible]
      rw [hKA, hKB, hBF]; simp [fusedMSE]
    · exact sci_fusedMSE_le_of_isUnit hPA.isHermitian.isSymm hQA.isHermitian.isSymm
        hPB.isHermitian.isSymm hQB.isHermitian.isSymm hω
        (Matrix.PosDef.posSemidef_add hPA (hQA.smul hωpos)).isUnit
        (Matrix.PosDef.posSemidef_add hPB (hQB.smul (sub_pos.mpr hωlt))).isUnit
        hHpos.isUnit hPAB

/-- Covariance Intersection (CI) as the `Q_A = Q_B = 0` specialization of SCI is conservative
over `admissibleGeneral C_A C_B`. -/
theorem isConservativeFusion_ci {C_A C_B : Matrix ι ι ℝ}
    (hCA : C_A.PosDef) (hCB : C_B.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    IsUnbiasedGains (ciGainA C_A C_B ω) (ciGainB C_A C_B ω) ∧
      (ciBound C_A C_B ω).PosDef ∧
      ∀ C_AB ∈ admissibleGeneral C_A C_B,
        fusedMSE C_A C_B C_AB (ciGainA C_A C_B ω) (ciGainB C_A C_B ω) ≤ ciBound C_A C_B ω := by
  have hsci := isConservativeFusion_sci hCA Matrix.PosSemidef.zero hCB Matrix.PosSemidef.zero hω
  have hprec : sciPrecision C_A 0 C_B 0 ω = ciPrecision C_A C_B ω := by
    simp [sciPrecision, sciA, sciB, ciPrecision]
  have hbound : sciBound C_A 0 C_B 0 ω = ciBound C_A C_B ω := by simp [sciBound, ciBound, hprec]
  have hKA : sciGainA C_A 0 C_B 0 ω = ciGainA C_A C_B ω := by simp [sciGainA, sciA, ciGainA, hbound]
  have hKB : sciGainB C_A 0 C_B 0 ω = ciGainB C_A C_B ω := by simp [sciGainB, sciB, ciGainB, hbound]
  rw [hbound, hKA, hKB] at hsci
  simpa [admissibleGeneral, admissibleSplit] using hsci

end CIAndSCI

section CostAndProblem1

/-- Monotonicity and strict monotonicity of a scalar cost function `J` with respect to the
Loewner order on positive-definite covariance matrices. -/
def LoewnerIncreasing {ι : Type*} (J : Matrix ι ι ℝ → ℝ) : Prop :=
  (∀ P Q, P.PosDef → Q.PosDef → P ≤ Q → J P ≤ J Q) ∧
    (∀ P Q, P.PosDef → Q.PosDef → P ≤ Q → P ≠ Q → J P < J Q)

theorem loewnerIncreasing_def {ι : Type*} (J : Matrix ι ι ℝ → ℝ) :
    LoewnerIncreasing J ↔
      (∀ P Q, P.PosDef → Q.PosDef → P ≤ Q → J P ≤ J Q) ∧
        (∀ P Q, P.PosDef → Q.PosDef → P ≤ Q → P ≠ Q → J P < J Q) := Iff.rfl

theorem LoewnerIncreasing.le_of_le {ι : Type*} {J : Matrix ι ι ℝ → ℝ}
    (hJ : LoewnerIncreasing J) {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hPQ : P ≤ Q) : J P ≤ J Q := hJ.1 P Q hP hQ hPQ

theorem LoewnerIncreasing.lt_of_le_of_ne {ι : Type*} {J : Matrix ι ι ℝ → ℝ}
    (hJ : LoewnerIncreasing J) {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hPQ : P ≤ Q) (hne : P ≠ Q) : J P < J Q := hJ.2 P Q hP hQ hPQ hne

variable {ι : Type*} [Fintype ι]

/-- The matrix trace is Loewner-increasing on positive-definite matrices. -/
theorem loewnerIncreasing_trace : LoewnerIncreasing (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
  refine ⟨fun P Q _ _ hPQ => ?_, fun P Q _ _ hPQ hne => ?_⟩
  · have htr : 0 ≤ (Q - P).trace := (Matrix.le_iff.mp hPQ).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg] at htr; exact htr
  · have hsub := Matrix.le_iff.mp hPQ
    have hpos := lt_of_le_of_ne hsub.trace_nonneg
      (Ne.symm (mt hsub.trace_eq_zero_iff.mp (sub_ne_zero.mpr hne.symm)))
    rw [Matrix.trace_sub, sub_pos] at hpos; exact hpos

variable [DecidableEq ι]

/-- The matrix determinant is Loewner-increasing on positive-definite matrices. -/
theorem loewnerIncreasing_det : LoewnerIncreasing (Matrix.det : Matrix ι ι ℝ → ℝ) :=
  ⟨fun _ _ hP _ hPQ => hP.posSemidef.det_le_det hPQ,
   fun _ _ hP _ hPQ hne => posDef_det_lt_det hP hPQ hne⟩

/-- The log-determinant is Loewner-increasing on positive-definite matrices. -/
theorem loewnerIncreasing_logDet :
    LoewnerIncreasing (fun P : Matrix ι ι ℝ => Real.log P.det) :=
  ⟨fun _ _ hP _ hPQ => Real.log_le_log hP.det_pos (hP.posSemidef.det_le_det hPQ),
   fun _ _ hP _ hPQ hne => Real.log_lt_log hP.det_pos (posDef_det_lt_det hP hPQ hne)⟩

/-- Optimality predicate for Problem 1: `(K_A, K_B, B_F)` is a conservative fusion minimizing
the cost `J(B_F)` among all conservative fusions. -/
def IsProblem1Solution (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (J : Matrix ι ι ℝ → ℝ)
    (K_A K_B B_F : Matrix ι ι ℝ) : Prop :=
  IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F ∧
    ∀ K_A' K_B' B_F', IsConservativeFusion P_A Q_A P_B Q_B K_A' K_B' B_F' → J B_F ≤ J B_F'

theorem isProblem1Solution_def (P_A Q_A P_B Q_B : Matrix ι ι ℝ) (J : Matrix ι ι ℝ → ℝ)
    (K_A K_B B_F : Matrix ι ι ℝ) :
    IsProblem1Solution P_A Q_A P_B Q_B J K_A K_B B_F ↔
      IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F ∧
        ∀ K_A' K_B' B_F', IsConservativeFusion P_A Q_A P_B Q_B K_A' K_B' B_F' →
          J B_F ≤ J B_F' := Iff.rfl

theorem IsProblem1Solution.isConservativeFusion {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    {J : Matrix ι ι ℝ → ℝ} {K_A K_B B_F : Matrix ι ι ℝ}
    (h : IsProblem1Solution P_A Q_A P_B Q_B J K_A K_B B_F) :
    IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F := h.1

theorem IsProblem1Solution.le_of_isConservativeFusion {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    {J : Matrix ι ι ℝ → ℝ} {K_A K_B B_F K_A' K_B' B_F' : Matrix ι ι ℝ}
    (h : IsProblem1Solution P_A Q_A P_B Q_B J K_A K_B B_F)
    (h' : IsConservativeFusion P_A Q_A P_B Q_B K_A' K_B' B_F') :
    J B_F ≤ J B_F' := h.2 K_A' K_B' B_F' h'

end CostAndProblem1

end

end Papers.arxiv_2307_14741
