module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DavisKahanExt
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.TransientGrowth.NormalPseudospectrum
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09667.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Stability of Interface Modes, Normal Matrix Pseudospectra, and Topological Origin

This module formalizes Section 6, Appendix A, and Appendix B of arXiv:2312.09667v1 under
standard Lean axioms:

- Section 6: perturbed defect dimer spacings `(6.1)`, reciprocal spacing
  errors `(6.2)`, adjacent perturbation norm `(6.3)`, Gershgorin operator-norm bound for
  symmetric tridiagonal matrices annihilating the all-ones vector, Proposition 6.1, uniform
  `(-η, η)` perturbation bounds and `O(η²)`
  asymptotics, Theorem 6.2 (`\label{thm:daviskahanthm}`, Davis–Kahan `sin Θ` theorem),
  Theorem 6.3, and a concrete `N = 5` witness.
- Appendix A: general vector-norm `ε`-pseudospectrum (Definition A.1),
  Euclidean `ℓ²` bridge, metric characterization of `σ(A) + Δ_ε`, and Theorem A.2.
- Appendix B: Zak phase `(B.1)`, unit-cell mirror operator and bulk
  topological index `(B.2)`–`(B.3)` for both Floquet–Bloch dimer bands, discrete cell-mirror
  operator, and discrete topological indicator `(B.4)`.
-/

public section

namespace Papers.arxiv_2312_09667

open Asymptotics Filter Matrix MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Pointwise

/-! ## Section 6: Stability Analysis of Perturbed Defect Dimer Chains -/

/-- Perturbed inter-resonator spacings of the defect dimer chain with `4m + 1` resonators. -/
def perturbedDefectSpacings (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (4 * m)) : ℝ :=
  defectDimerSpacings m s₁ s₂ i + εTilde i
theorem perturbedDefectSpacings_def (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ) :
    perturbedDefectSpacings m s₁ s₂ εTilde =
      fun i ↦ defectDimerSpacings m s₁ s₂ i + εTilde i := by rfl
@[simp] theorem perturbedDefectSpacings_apply (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (4 * m)) :
    perturbedDefectSpacings m s₁ s₂ εTilde i = defectDimerSpacings m s₁ s₂ i + εTilde i := by rfl

/-- Explicit four-branch odd/even representation of the perturbed defect dimer spacings. -/
theorem perturbedDefectSpacings_cases (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (4 * m)) :
    perturbedDefectSpacings m s₁ s₂ εTilde i =
      if i.1 < 2 * m then (if Even i.1 then s₁ + εTilde i else s₂ + εTilde i)
      else (if Even i.1 then s₂ + εTilde i else s₁ + εTilde i) := by
  rw [perturbedDefectSpacings_apply, defectDimerSpacings_apply]; split_ifs <;> rfl

/-- Entrywise reciprocal perturbation error associated with perturbed defect dimer spacings. -/
noncomputable def spacingReciprocalError (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (4 * m)) : ℝ :=
  -εTilde i / (defectDimerSpacings m s₁ s₂ i * (defectDimerSpacings m s₁ s₂ i + εTilde i))
theorem spacingReciprocalError_def (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ) :
    spacingReciprocalError m s₁ s₂ εTilde = fun i ↦ -εTilde i /
      (defectDimerSpacings m s₁ s₂ i * (defectDimerSpacings m s₁ s₂ i + εTilde i)) := by rfl
@[simp] theorem spacingReciprocalError_apply (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (4 * m)) :
    spacingReciprocalError m s₁ s₂ εTilde i = -εTilde i /
      (defectDimerSpacings m s₁ s₂ i * (defectDimerSpacings m s₁ s₂ i + εTilde i)) := by rfl

/-- Explicit four-branch odd/even representation of `spacingReciprocalError`. -/
theorem spacingReciprocalError_cases (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (4 * m)) :
    spacingReciprocalError m s₁ s₂ εTilde i =
      if i.1 < 2 * m then
        if Even i.1 then -εTilde i / (s₁ * (s₁ + εTilde i))
        else -εTilde i / (s₂ * (s₂ + εTilde i))
      else
        if Even i.1 then -εTilde i / (s₂ * (s₂ + εTilde i))
        else -εTilde i / (s₁ * (s₁ + εTilde i)) := by
  rw [spacingReciprocalError_apply, defectDimerSpacings_apply]; split_ifs <;> rfl

/-- Exact algebraic identity equating the difference of inverse spacings with
`spacingReciprocalError`. -/
theorem inv_perturbedDefectSpacings_sub_inv {m : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {εTilde : Fin (4 * m) → ℝ} {i : Fin (4 * m)}
    (hpos : 0 < perturbedDefectSpacings m s₁ s₂ εTilde i) :
    (perturbedDefectSpacings m s₁ s₂ εTilde i)⁻¹ - (defectDimerSpacings m s₁ s₂ i)⁻¹ =
      spacingReciprocalError m s₁ s₂ εTilde i := by
  have hs0 : defectDimerSpacings m s₁ s₂ i ≠ 0 := (defectDimerSpacings_pos hs₁ hs₂ i).ne'
  have hpos' : 0 < defectDimerSpacings m s₁ s₂ i + εTilde i := by
    rwa [perturbedDefectSpacings_apply] at hpos
  rw [perturbedDefectSpacings_apply, spacingReciprocalError_apply]
  field_simp [hs0, hpos'.ne']; ring

/-- Symmetry of the unperturbed defect capacitance matrix. -/
theorem isSymm_defectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ) :
    (defectCapacitanceMatrix m s₁ s₂).IsSymm := by
  rw [defectCapacitanceMatrix_def]; exact isSymm_capacitanceMatrix (N := 4 * m + 1) _

/-- Hermitianness of the unperturbed defect capacitance matrix. -/
theorem isHermitian_defectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ) :
    (defectCapacitanceMatrix m s₁ s₂).IsHermitian := by
  rw [defectCapacitanceMatrix_def]; exact isHermitian_capacitanceMatrix (N := 4 * m + 1) _

/-- Capacitance matrix `(4m + 1) × (4m + 1)` of the perturbed defect dimer chain. -/
noncomputable def perturbedDefectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ)
    (εTilde : Fin (4 * m) → ℝ) : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ :=
  capacitanceMatrix (perturbedDefectSpacings m s₁ s₂ εTilde)
theorem perturbedDefectCapacitanceMatrix_def (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ) :
    perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde =
      capacitanceMatrix (perturbedDefectSpacings m s₁ s₂ εTilde) := by rfl
theorem isSymm_perturbedDefectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ) :
    (perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).IsSymm :=
  isSymm_capacitanceMatrix (N := 4 * m + 1) _
theorem isHermitian_perturbedDefectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ)
    (εTilde : Fin (4 * m) → ℝ) :
    (perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).IsHermitian :=
  isHermitian_capacitanceMatrix (N := 4 * m + 1) _

/-- Maximum sum of adjacent absolute reciprocal spacing perturbations across the chain. -/
def adjacentPerturbationBound {m : ℕ} (hm : 1 ≤ m) (εVec : Fin (4 * m) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i : Fin (4 * m - 1) ↦ |εVec ⟨i.1, by omega⟩| + |εVec ⟨i.1 + 1, by omega⟩|)
theorem adjacentPerturbationBound_def {m : ℕ} (hm : 1 ≤ m) (εVec : Fin (4 * m) → ℝ) :
    adjacentPerturbationBound hm εVec = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin (4 * m - 1) ↦ |εVec ⟨i.1, by omega⟩| + |εVec ⟨i.1 + 1, by omega⟩|) := by rfl
theorem abs_add_abs_le_adjacentPerturbationBound {m : ℕ} (hm : 1 ≤ m) (εVec : Fin (4 * m) → ℝ)
    (i : Fin (4 * m - 1)) :
    |εVec ⟨i.1, by omega⟩| + |εVec ⟨i.1 + 1, by omega⟩| ≤ adjacentPerturbationBound hm εVec :=
  Finset.le_sup' (fun j : Fin (4 * m - 1) ↦ |εVec ⟨j.1, by omega⟩| + |εVec ⟨j.1 + 1, by omega⟩|)
    (Finset.mem_univ i)
theorem adjacentPerturbationBound_nonneg {m : ℕ} (hm : 1 ≤ m) (εVec : Fin (4 * m) → ℝ) :
    0 ≤ adjacentPerturbationBound hm εVec :=
  le_trans (by positivity) (abs_add_abs_le_adjacentPerturbationBound hm εVec ⟨0, by omega⟩)
private lemma rowOffDiagSum_tridiagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (htri : ∀ i j : Fin n, ¬ (i = j ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) → M i j = 0) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, ‖M i j‖) =
      (if h1 : 0 < i.1 then |M i ⟨i.1 - 1, by omega⟩| else 0) +
      (if h2 : i.1 + 1 < n then |M i ⟨i.1 + 1, h2⟩| else 0) := by
  have hterm : ∀ j ∈ Finset.univ.erase i, ‖M i j‖ =
      (if 0 < i.1 ∧ j.1 + 1 = i.1 then |M i j| else 0) +
      (if i.1 + 1 < n ∧ i.1 + 1 = j.1 then |M i j| else 0) := fun j hj ↦ by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Real.norm_eq_abs]; by_cases hleft : j.1 + 1 = i.1
    · have hp : 0 < i.1 := by omega
      have hnr : ¬ (i.1 + 1 = j.1) := by omega
      simp [hp, hleft, hnr]
    · by_cases hright : i.1 + 1 = j.1 <;> [simp [hleft, hright];
        simp [hleft, hright, htri i j (by tauto)]]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; congr 1
  · split_ifs with h1
    · let j₀ : Fin n := ⟨i.1 - 1, by omega⟩
      have hj₀ : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr
        ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega, Finset.mem_univ _⟩
      refine (Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_) (fun h ↦ (h hj₀).elim)).trans ?_
      · split_ifs with hc <;> [exact (hjne (Fin.ext (by dsimp [j₀]; omega))).elim; rfl]
      · split_ifs with hc <;> [rfl; exact (hc ⟨h1, by dsimp [j₀]; omega⟩).elim]
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs with hc <;> [exact (h1 hc.1).elim; rfl]
  · split_ifs with h2
    · let j₁ : Fin n := ⟨i.1 + 1, h2⟩
      have hj₁ : j₁ ∈ Finset.univ.erase i := Finset.mem_erase.mpr
        ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega, Finset.mem_univ _⟩
      refine (Finset.sum_eq_single j₁ (fun j _ hjne ↦ ?_) (fun h ↦ (h hj₁).elim)).trans ?_
      · split_ifs with hc <;> [exact (hjne (Fin.ext (by dsimp [j₁]; omega))).elim; rfl]
      · split_ifs with hc <;> [rfl; exact (hc ⟨h2, rfl⟩).elim]
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs with hc <;> [exact (h2 hc.1).elim; rfl]
private lemma abs_eigenvalue_le_two_mul_rowOffDiagSum_of_ker_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hker : M *ᵥ 1 = 0) (k : Fin n) :
    ∃ i : Fin n, |hM.eigenvalues k| ≤ 2 * ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
  have hdiag_le : ∀ i : Fin n, |M i i| ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := fun i ↦ by
    have hrow : ∑ j : Fin n, M i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hker i
    have hsplit : M i i + ∑ j ∈ Finset.univ.erase i, M i j = 0 := by
      rwa [Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ i)]
    rw [eq_neg_of_add_eq_zero_left hsplit, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ (Real.norm_eq_abs _).symm)
  have heig : Module.End.HasEigenvalue (Matrix.toLin' M) (hM.eigenvalues k) := by
    have hne : (hM.eigenvectorBasis k).ofLp ≠ 0 := fun h0 ↦ by
      have hn := hM.eigenvectorBasis.norm_eq_one k
      rw [show hM.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
      exact zero_ne_one hn
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨(hM.eigenvectorBasis k).ofLp,
      Module.End.mem_eigenspace_iff.mpr (hM.mulVec_eigenvectorBasis k), hne⟩
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  have htri : |hM.eigenvalues k| ≤ |hM.eigenvalues k - M i i| + |M i i| := by
    simpa using abs_add_le (hM.eigenvalues k - M i i) (M i i)
  exact ⟨i, by linarith [hdiag_le i]⟩

/-- Gershgorin operator-norm bound for real symmetric tridiagonal matrices annihilating the
all-ones vector: the Euclidean operator norm is at most twice the maximum sum of adjacent
off-diagonal magnitudes in a row. -/
theorem tridiagonal_ker_one_l2_opNorm_le {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian)
    (htri : ∀ i j : Fin n, ¬ (i = j ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) → M i j = 0)
    (hker : M *ᵥ 1 = 0) :
    ‖M‖ ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦
      (if h1 : 0 < i.1 then |M i ⟨i.1 - 1, by omega⟩| else 0) +
      (if h2 : i.1 + 1 < n then |M i ⟨i.1 + 1, h2⟩| else 0)) := by
  let f : Fin n → ℝ := fun i ↦
    (if h1 : 0 < i.1 then |M i ⟨i.1 - 1, by omega⟩| else 0) +
    (if h2 : i.1 + 1 < n then |M i ⟨i.1 + 1, h2⟩| else 0)
  have hS_nn : 0 ≤ 2 * Finset.univ.sup' Finset.univ_nonempty f := by
    have h0 : 0 ≤ f 0 := add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    linarith [h0.trans (Finset.le_sup' f (Finset.mem_univ (0 : Fin n)))]
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hM]
  refine (pi_norm_le_iff_of_nonneg hS_nn).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs]
  obtain ⟨i, hi⟩ := abs_eigenvalue_le_two_mul_rowOffDiagSum_of_ker_one hM hker k
  rw [rowOffDiagSum_tridiagonal htri i] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ i)) (by norm_num))

/-- Euclidean operator-norm bound `‖Ĉ - C‖ ≤ 2 ε` for the perturbed defect capacitance matrix. -/
theorem norm_perturbedDefectCapacitanceMatrix_sub_le {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {εTilde : Fin (4 * m) → ℝ}
    (hpos : ∀ i, 0 < perturbedDefectSpacings m s₁ s₂ εTilde i) :
    ‖perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde - defectCapacitanceMatrix m s₁ s₂‖ ≤
      2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) := by
  let M := perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde - defectCapacitanceMatrix m s₁ s₂
  have hM : M.IsHermitian := (isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).sub
    (isHermitian_defectCapacitanceMatrix m s₁ s₂)
  have htri : ∀ i j : Fin (4 * m + 1),
      ¬ (i = j ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) → M i j = 0 := by
    intro i j hij; push Not at hij
    change perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde i j -
      defectCapacitanceMatrix m s₁ s₂ i j = 0
    rw [perturbedDefectCapacitanceMatrix_def, defectCapacitanceMatrix_def,
      capacitanceMatrix_eq_zero_of_dist _ hij.1 hij.2.1 hij.2.2,
      capacitanceMatrix_eq_zero_of_dist _ hij.1 hij.2.1 hij.2.2, sub_zero]
  have hker : M *ᵥ 1 = 0 := by
    change (perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde -
      defectCapacitanceMatrix m s₁ s₂) *ᵥ 1 = 0
    rw [Matrix.sub_mulVec, perturbedDefectCapacitanceMatrix_def, defectCapacitanceMatrix_def,
      capacitanceMatrix_mulVec_one, capacitanceMatrix_mulVec_one, sub_self]
  refine (tridiagonal_ker_one_l2_opNorm_le hM htri hker).trans
    (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ ↦ ?_) (by norm_num))
  set εVec := spacingReciprocalError m s₁ s₂ εTilde
  have hL_eq : ∀ (h1 : 0 < i.1),
      |M i ⟨i.1 - 1, by omega⟩| = |εVec ⟨i.1 - 1, by omega⟩| := fun h1 ↦ by
    let e : Fin (4 * m) := ⟨i.1 - 1, by omega⟩
    have hne : i ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hnot : ¬ (i.1 + 1 = i.1 - 1) := by omega
    have hyes : i.1 - 1 + 1 = i.1 := by omega
    change |perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde i ⟨i.1 - 1, by omega⟩ -
      defectCapacitanceMatrix m s₁ s₂ i ⟨i.1 - 1, by omega⟩| = |εVec e|
    simp only [perturbedDefectCapacitanceMatrix_def, defectCapacitanceMatrix_def,
      capacitanceMatrix_apply, hne, hnot, hyes, ↓reduceIte, ↓reduceDIte]
    rw [neg_sub_neg, abs_sub_comm, inv_perturbedDefectSpacings_sub_inv hs₁ hs₂ (hpos e)]
  have hR_eq : ∀ (h2 : i.1 + 1 < 4 * m + 1),
      |M i ⟨i.1 + 1, h2⟩| = |εVec ⟨i.1, by omega⟩| := fun h2 ↦ by
    let e : Fin (4 * m) := ⟨i.1, by omega⟩
    have hne : i ≠ ⟨i.1 + 1, h2⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    change |perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde i ⟨i.1 + 1, h2⟩ -
      defectCapacitanceMatrix m s₁ s₂ i ⟨i.1 + 1, h2⟩| = |εVec e|
    simp only [perturbedDefectCapacitanceMatrix_def, defectCapacitanceMatrix_def,
      capacitanceMatrix_apply, hne, ↓reduceIte, ↓reduceDIte]
    rw [neg_sub_neg, abs_sub_comm, inv_perturbedDefectSpacings_sub_inv hs₁ hs₂ (hpos e)]
  by_cases h1 : 0 < i.1
  · by_cases h2 : i.1 + 1 < 4 * m + 1
    · simp only [h1, h2, ↓reduceDIte, hL_eq h1, hR_eq h2]
      let k : Fin (4 * m - 1) := ⟨i.1 - 1, by omega⟩
      have hb := abs_add_abs_le_adjacentPerturbationBound hm εVec k
      have hk1 : (⟨k.1, by dsimp [k]; omega⟩ : Fin (4 * m)) = ⟨i.1 - 1, by omega⟩ := rfl
      have hk2 : (⟨k.1 + 1, by dsimp [k]; omega⟩ : Fin (4 * m)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rwa [hk1, hk2] at hb
    · simp only [h1, h2, ↓reduceDIte, add_zero, hL_eq h1]
      let k : Fin (4 * m - 1) := ⟨4 * m - 2, by omega⟩
      have hb := abs_add_abs_le_adjacentPerturbationBound hm εVec k
      have hk2 : (⟨k.1 + 1, by dsimp [k]; omega⟩ : Fin (4 * m)) = ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by have := i.2; dsimp [k]; omega)
      rw [hk2] at hb; linarith [abs_nonneg (εVec ⟨k.1, by dsimp [k]; omega⟩)]
  · have h2 : i.1 + 1 < 4 * m + 1 := by omega
    simp only [h1, h2, ↓reduceDIte, zero_add, hR_eq h2]
    let k : Fin (4 * m - 1) := ⟨0, by omega⟩
    have hb := abs_add_abs_le_adjacentPerturbationBound hm εVec k
    have hk1 : (⟨k.1, by dsimp [k]; omega⟩ : Fin (4 * m)) = ⟨i.1, by omega⟩ :=
      Fin.ext (by dsimp [k]; omega)
    rw [hk1] at hb; linarith [abs_nonneg (εVec ⟨k.1 + 1, by dsimp [k]; omega⟩)]

/-- Eigenvalue stability for the perturbed defect capacitance matrix: every sorted eigenvalue
shifts by at most `2 ε`. -/
theorem eigenvalue_stability_perturbedDefectCapacitanceMatrix {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {εTilde : Fin (4 * m) → ℝ}
    (hpos : ∀ i, 0 < perturbedDefectSpacings m s₁ s₂ εTilde i)
    (k : Fin (Fintype.card (Fin (4 * m + 1)))) :
    |(isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).eigenvaluesInc k -
        (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc k| ≤
      2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) :=
  ((isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂
    εTilde).abs_eigenvaluesInc_sub_le_l2_opNorm
      (isHermitian_defectCapacitanceMatrix m s₁ s₂) k).trans
    (norm_perturbedDefectCapacitanceMatrix_sub_le hm hs₁ hs₂ hpos)
private lemma abs_spacingReciprocalError_le_of_le {m : ℕ} {s₁ s₂ η : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {εTilde : Fin (4 * m) → ℝ} (i : Fin (4 * m))
    (hη_lt : η < defectDimerSpacings m s₁ s₂ i) (hε : |εTilde i| ≤ η) :
    |spacingReciprocalError m s₁ s₂ εTilde i| ≤
      η / (defectDimerSpacings m s₁ s₂ i * (defectDimerSpacings m s₁ s₂ i - η)) := by
  set s₀ := defectDimerSpacings m s₁ s₂ i
  have hs₀ : 0 < s₀ := defectDimerSpacings_pos hs₁ hs₂ i
  have hsub_pos : 0 < s₀ - η := sub_pos.mpr hη_lt
  have hsum_ge : s₀ - η ≤ s₀ + εTilde i := by linarith [(abs_le.mp hε).1]
  have hsum_pos : 0 < s₀ + εTilde i := hsub_pos.trans_le hsum_ge
  rw [spacingReciprocalError_apply, abs_div, abs_neg, abs_mul, abs_of_pos hs₀,
    abs_of_pos hsum_pos]
  exact (div_le_div_of_nonneg_right hε (mul_pos hs₀ hsum_pos).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hε)
      (mul_pos hs₀ hsub_pos) (mul_le_mul_of_nonneg_left hsum_ge hs₀.le))

/-- Uniform perturbation bound when all spacing perturbations satisfy `|εTilde i| ≤ η` with
`0 < s₁ ≤ s₂` and `0 ≤ η < s₁`. -/
theorem two_mul_adjacentPerturbationBound_le_of_abs_le {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ η : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hη₀ : 0 ≤ η) (hη₁ : η < s₁)
    {εTilde : Fin (4 * m) → ℝ} (hε : ∀ i, |εTilde i| ≤ η) :
    2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) ≤
      2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η)) := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂; have hη₂ : η < s₂ := hη₁.trans_le hs₁₂
  have hdom : η / (s₂ * (s₂ - η)) ≤ η / (s₁ * (s₁ - η)) :=
    div_le_div_of_nonneg_left hη₀ (mul_pos hs₁ (sub_pos.mpr hη₁))
      (mul_le_mul hs₁₂ (sub_le_sub_right hs₁₂ η) (sub_pos.mpr hη₁).le hs₂.le)
  have hpair : adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) ≤
      η / (s₁ * (s₁ - η)) + η / (s₂ * (s₂ - η)) := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let j₀ : Fin (4 * m) := ⟨i.1, by omega⟩; let j₁ : Fin (4 * m) := ⟨i.1 + 1, by omega⟩
    have hb₀ := abs_spacingReciprocalError_le_of_le hs₁ hs₂ j₀
      (by rw [defectDimerSpacings_apply]; split_ifs <;> assumption) (hε j₀)
    have hb₁ := abs_spacingReciprocalError_le_of_le hs₁ hs₂ j₁
      (by rw [defectDimerSpacings_apply]; split_ifs <;> assumption) (hε j₁)
    refine (add_le_add hb₀ hb₁).trans ?_
    have hpar : Even j₁.1 ↔ ¬ Even j₀.1 := by
      dsimp [j₀, j₁]; rw [Nat.even_iff, Nat.even_iff]; omega
    by_cases hlt1 : j₁.1 < 2 * m
    · have hlt0 : j₀.1 < 2 * m := by dsimp [j₀, j₁] at hlt1 ⊢; omega
      by_cases he0 : Even j₀.1 <;>
        simp [defectDimerSpacings_apply, hlt0, hlt1, he0, hpar, add_comm]
    · by_cases hlt0 : j₀.1 < 2 * m
      · have heq : j₀.1 = 2 * m - 1 := by dsimp [j₀, j₁] at hlt0 hlt1 ⊢; omega
        have hne0 : ¬ Even j₀.1 := by rw [heq, Nat.even_iff]; omega
        have he1 : Even j₁.1 := hpar.mpr hne0
        simp only [defectDimerSpacings_apply, hlt0, hlt1, hne0, he1, ↓reduceIte]; linarith
      · by_cases he0 : Even j₀.1 <;>
          simp [defectDimerSpacings_apply, hlt0, hlt1, he0, hpar, add_comm]
  linarith [show 2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η)) =
    2 * (η / (s₁ * (s₁ - η)) + η / (s₂ * (s₂ - η))) by ring]

/-- Uniform eigenvalue perturbation corollary for perturbations bounded by `η`. -/
theorem eigenvalue_stability_uniform_perturbation {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ η : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hη₀ : 0 ≤ η) (hη₁ : η < s₁)
    {εTilde : Fin (4 * m) → ℝ} (hε : ∀ i, |εTilde i| ≤ η)
    (k : Fin (Fintype.card (Fin (4 * m + 1)))) :
    |(isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).eigenvaluesInc k -
        (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc k| ≤
      2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η)) := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂
  have hpos : ∀ i, 0 < perturbedDefectSpacings m s₁ s₂ εTilde i := fun i ↦ by
    have hs_ge : s₁ ≤ defectDimerSpacings m s₁ s₂ i := by
      rw [defectDimerSpacings_apply]; split_ifs <;> linarith
    rw [perturbedDefectSpacings_apply]; linarith [(abs_le.mp (hε i)).1]
  exact (eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos k).trans
    (two_mul_adjacentPerturbationBound_le_of_abs_le hm hs₁ hs₁₂ hη₀ hη₁ hε)

/-- First-order `O(η²)` asymptotic expansion of the uniform eigenvalue perturbation bound as
`η → 0`. -/
theorem uniform_perturbation_bound_sub_linear_isBigO_sq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) :
    (fun η : ℝ ↦ (2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η))) -
      2 * η * (1 / s₁ ^ 2 + 1 / s₂ ^ 2)) =O[nhds 0] (fun η : ℝ ↦ η ^ 2) := by
  let g : ℝ → ℝ := fun η ↦ 2 / (s₁ ^ 2 * (s₁ - η)) + 2 / (s₂ ^ 2 * (s₂ - η))
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]; have h1 : s₁ ^ 2 * (s₁ - 0) ≠ 0 := by positivity
    have h2 : s₂ ^ 2 * (s₂ - 0) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hfactor : (fun η : ℝ ↦ (2 * η / (s₁ * (s₁ - η)) + 2 * η / (s₂ * (s₂ - η))) -
      2 * η * (1 / s₁ ^ 2 + 1 / s₂ ^ 2)) =ᶠ[nhds 0] (fun η ↦ g η * η ^ 2) := by
    have hopen : IsOpen {η : ℝ | η < s₁ ∧ η < s₂} :=
      (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_id continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hs₁, hs₂⟩] with η ⟨hη₁, hη₂⟩
    have hne1 : s₁ ≠ 0 := hs₁.ne'; have hne2 : s₂ ≠ 0 := hs₂.ne'
    have hsub1 : s₁ - η ≠ 0 := (sub_pos.mpr hη₁).ne'
    have hsub2 : s₂ - η ≠ 0 := (sub_pos.mpr hη₂).ne'
    dsimp [g]; field_simp [hne1, hne2, hsub1, hsub2]; ring
  refine Asymptotics.IsBigO.congr' ?_ hfactor.symm EventuallyEq.rfl
  simpa only [one_mul] using hg_cont.isBigO.mul (Asymptotics.isBigO_refl (fun η : ℝ ↦ η ^ 2) _)

/-- The Davis–Kahan `sin Θ` theorem on `Fin d` symmetric matrices with interval spectral gap
`δ > 0`. -/
theorem davis_kahan_theorem {d : ℕ} {S Stilde : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hStilde : Stilde.IsHermitian)
    {r s : Fin (Fintype.card (Fin d))} (hrs : r ≤ s) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ lam ∈ Set.Icc (hS.eigenvalues₀ s) (hS.eigenvalues₀ r),
      ∀ j : Fin (Fintype.card (Fin d)), (j < r ∨ s < j) →
        δ ≤ |lam - hStilde.eigenvalues₀ j|) :
    ‖Matrix.sinCanonicalAngleDiag (hS.eigenvectorInterval r s)
        (hStilde.eigenvectorInterval r s)‖ ≤ ‖S - Stilde‖ / δ := by
  have hab : hS.eigenvalues₀ s ≤ hS.eigenvalues₀ r := hS.eigenvalues₀_antitone hrs
  refine Matrix.davisKahan_sinTheta_l2_opNorm_le hS hStilde hδ fun j hj ↦ ?_
  by_cases hlt : hStilde.eigenvalues₀ j < hS.eigenvalues₀ s
  · have hd := hsep (hS.eigenvalues₀ s) ⟨le_rfl, hab⟩ j hj
    rw [abs_of_pos (sub_pos.mpr hlt)] at hd; exact Or.inl (by linarith)
  · by_cases hgt : hS.eigenvalues₀ r < hStilde.eigenvalues₀ j
    · have hd := hsep (hS.eigenvalues₀ r) ⟨hab, le_rfl⟩ j hj
      rw [abs_of_neg (sub_neg.mpr hgt)] at hd; exact Or.inr (by linarith)
    · exfalso
      have hd := hsep (hStilde.eigenvalues₀ j) ⟨not_lt.mp hlt, not_lt.mp hgt⟩ j hj
      rw [sub_self, abs_zero] at hd; linarith

/-- Posterior spectral gap `δ = min(|λ_i - λ̂_{i+1}|, |λ_i - λ̂_{i-1}|)` around an interior
sorted index `i`. -/
noncomputable def perturbedEigenvalueGap (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (Fintype.card (Fin (4 * m + 1))))
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))) : ℝ :=
  let hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  let hChat := isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde
  min |hC.eigenvaluesInc i - hChat.eigenvaluesInc ⟨i.1 + 1, hi₁⟩|
    |hC.eigenvaluesInc i - hChat.eigenvaluesInc ⟨i.1 - 1, by omega⟩|
theorem perturbedEigenvalueGap_def (m : ℕ) (s₁ s₂ : ℝ) (εTilde : Fin (4 * m) → ℝ)
    (i : Fin (Fintype.card (Fin (4 * m + 1))))
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))) :
    perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁ =
      min |(isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i -
          (isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).eigenvaluesInc
            ⟨i.1 + 1, hi₁⟩|
        |(isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i -
          (isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).eigenvaluesInc
            ⟨i.1 - 1, by omega⟩| := by rfl

/-- Unperturbed (*a priori*) spectral gap `δ₀ = min(|λ_i - λ_{i+1}|, |λ_i - λ_{i-1}|)` around
an interior sorted index `i`. -/
noncomputable def unperturbedEigenvalueGap (m : ℕ) (s₁ s₂ : ℝ)
    (i : Fin (Fintype.card (Fin (4 * m + 1))))
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))) : ℝ :=
  let hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  min |hC.eigenvaluesInc i - hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩|
    |hC.eigenvaluesInc i - hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩|
theorem unperturbedEigenvalueGap_def (m : ℕ) (s₁ s₂ : ℝ)
    (i : Fin (Fintype.card (Fin (4 * m + 1))))
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))) :
    unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ =
      min |(isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i -
          (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc ⟨i.1 + 1, hi₁⟩|
        |(isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i -
          (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc
            ⟨i.1 - 1, by omega⟩| := by rfl

/-- Equivalence between the perturbation threshold `ε < (1 / 2) * (1 / s₁ - 1 / s₂)` and
non-emptiness of the `2 ε`-eroded spectral band gap `(2 / s₂ + 2 ε, 2 / s₁ - 2 ε)`. -/
theorem eroded_band_gap_nonempty_iff (s₁ s₂ ε : ℝ) :
    ε < (1 / 2) * (1 / s₁ - 1 / s₂) ↔ 2 / s₂ + 2 * ε < 2 / s₁ - 2 * ε := by
  have h1 : 2 / s₁ = 2 * (1 / s₁) := by ring
  have h2 : 2 / s₂ = 2 * (1 / s₂) := by ring
  constructor <;> intro h <;> linarith

/-- Lower bound `δ₀ - 2 ε ≤ δ` relating the unperturbed and perturbed spectral gaps via Weyl
stability. -/
theorem unperturbedEigenvalueGap_sub_le_perturbedEigenvalueGap {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {εTilde : Fin (4 * m) → ℝ}
    (hpos : ∀ j, 0 < perturbedDefectSpacings m s₁ s₂ εTilde j)
    (i : Fin (Fintype.card (Fin (4 * m + 1))))
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1))) :
    unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁ -
        2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) ≤
      perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁ := by
  rw [perturbedEigenvalueGap_def, unperturbedEigenvalueGap_def]
  set hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  set hChat := isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde
  have hw_hi := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos
    ⟨i.1 + 1, hi₁⟩
  have hw_lo := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos
    ⟨i.1 - 1, by omega⟩
  have htri_hi := abs_sub_le (hC.eigenvaluesInc i) (hChat.eigenvaluesInc ⟨i.1 + 1, hi₁⟩)
    (hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩)
  have htri_lo := abs_sub_le (hC.eigenvaluesInc i) (hChat.eigenvaluesInc ⟨i.1 - 1, by omega⟩)
    (hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩)
  refine le_min ?_ ?_
  · linarith [min_le_left |hC.eigenvaluesInc i - hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩|
      |hC.eigenvaluesInc i - hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩|]
  · linarith [min_le_right |hC.eigenvaluesInc i - hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩|
      |hC.eigenvaluesInc i - hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩|]
private lemma single_col_isOrthonormalCols {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (Matrix.of fun r (_ : Fin 1) ↦ v.ofLp r).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
  have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq] using h1
private lemma unit_eigenvector_outer_eq_basis_of_simple {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {r : Fin (Fintype.card (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (heig : S *ᵥ v.ofLp = hS.eigenvalues₀ r • v.ofLp)
    (hsimple : ∀ j : Fin (Fintype.card (Fin n)), j ≠ r → hS.eigenvalues₀ j ≠ hS.eigenvalues₀ r) :
    (Matrix.of fun a (_ : Fin 1) ↦ v.ofLp a) * (Matrix.of fun a (_ : Fin 1) ↦ v.ofLp a)ᵀ =
      hS.eigenvectorInterval r r * (hS.eigenvectorInterval r r)ᵀ := by
  let b := hS.eigenvectorBasis₀
  have horth : ∀ j : Fin (Fintype.card (Fin n)), j ≠ r → ⟪b j, v⟫_ℝ = 0 := fun j hj ↦ by
    have hbj : S.toEuclideanLin (b j) = hS.eigenvalues₀ j • b j :=
      WithLp.ofLp_injective 2 (hS.mulVec_eigenvectorBasis₀ j)
    have hv' : S.toEuclideanLin v = hS.eigenvalues₀ r • v := WithLp.ofLp_injective 2 heig
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS) (b j) v
    rw [hbj, hv', inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
    exact (mul_eq_zero.mp (show (hS.eigenvalues₀ j - hS.eigenvalues₀ r) * ⟪b j, v⟫_ℝ = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr (hsimple j hj))
  have hrepr : v = ⟪b r, v⟫_ℝ • b r := by
    conv_lhs => rw [← b.sum_repr v]
    refine (Finset.sum_eq_single r (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ r)).elim)).trans (by rw [b.repr_apply_apply])
    rw [b.repr_apply_apply, horth j hj, zero_smul]
  have hsq : ⟪b r, v⟫_ℝ ^ 2 = 1 := by
    have hn : ‖v‖ = |⟪b r, v⟫_ℝ| * ‖b r‖ := by
      conv_lhs => rw [hrepr]
      rw [norm_smul, Real.norm_eq_abs]
    rw [hv, b.orthonormal.1 r, mul_one] at hn; rw [← sq_abs, ← hn, one_pow]
  ext i₁ i₂
  let z0 : Fin (r.1 + 1 - r.1) := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin (r.1 + 1 - r.1))) = {z0} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have := k.2; dsimp [z0]; omega)
  have hr_idx : (⟨r.1 + z0.1, by omega⟩ : Fin (Fintype.card (Fin n))) = r :=
    Fin.ext (by simp [z0])
  rw [Matrix.mul_apply, Matrix.mul_apply, huniv, Finset.sum_singleton, Fin.sum_univ_one]
  simp only [Matrix.transpose_apply, Matrix.of_apply,
    Matrix.IsHermitian.eigenvectorInterval_apply, hr_idx]
  have hv_i₁ : v.ofLp i₁ = ⟪b r, v⟫_ℝ * (b r).ofLp i₁ := by
    simpa [WithLp.ofLp_smul, smul_eq_mul] using congrFun (congrArg WithLp.ofLp hrepr) i₁
  have hv_i₂ : v.ofLp i₂ = ⟪b r, v⟫_ℝ * (b r).ofLp i₂ := by
    simpa [WithLp.ofLp_smul, smul_eq_mul] using congrFun (congrArg WithLp.ofLp hrepr) i₂
  rw [hv_i₁, hv_i₂]; linear_combination ((b r).ofLp i₁ * (b r).ofLp i₂) * hsq

/-- Posterior interface-eigenvector stability: if `0 < δ`, any aligned unit eigenvectors `v` and
`vhat` associated with the `i`-th sorted eigenvalues of `C` and `Ĉ` satisfy
`‖v - vhat‖ ≤ 2 √2 ε / δ`. -/
theorem interface_mode_stability_posterior {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {εTilde : Fin (4 * m) → ℝ}
    (hpos : ∀ j, 0 < perturbedDefectSpacings m s₁ s₂ εTilde j)
    {i : Fin (Fintype.card (Fin (4 * m + 1)))}
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1)))
    {v vhat : EuclideanSpace ℝ (Fin (4 * m + 1))}
    (hv : ‖v‖ = 1) (hvhat : ‖vhat‖ = 1) (hinner : 0 ≤ ⟪v, vhat⟫_ℝ)
    (heig_v : defectCapacitanceMatrix m s₁ s₂ *ᵥ v.ofLp =
      (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i • v.ofLp)
    (heig_vhat : perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat.ofLp =
      (isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).eigenvaluesInc i • vhat.ofLp)
    (hδ : 0 < perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁) :
    ‖v - vhat‖ ≤ 2 * Real.sqrt 2 *
      adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) /
      perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁ := by
  set hC := isHermitian_defectCapacitanceMatrix m s₁ s₂
  set hChat := isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde
  set ε := adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde)
  set δ := perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁
  by_cases hlarge : δ ≤ 2 * ε
  · have hnorm_le : ‖v - vhat‖ ≤ Real.sqrt 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
      rw [norm_sub_sq_real, hv, hvhat, one_pow, Real.sq_sqrt (by norm_num)]; linarith
    calc ‖v - vhat‖ ≤ Real.sqrt 2 := hnorm_le
      _ = Real.sqrt 2 * δ / δ := (mul_div_cancel_right₀ _ hδ.ne').symm
      _ ≤ Real.sqrt 2 * (2 * ε) / δ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlarge (Real.sqrt_nonneg 2)) hδ.le
      _ = 2 * Real.sqrt 2 * ε / δ := by ring
  · push Not at hlarge
    have hδ_hi : δ ≤ |hC.eigenvaluesInc i - hChat.eigenvaluesInc ⟨i.1 + 1, hi₁⟩| :=
      min_le_left _ _
    have hδ_lo : δ ≤ |hC.eigenvaluesInc i - hChat.eigenvaluesInc ⟨i.1 - 1, by omega⟩| :=
      min_le_right _ _
    have hlt_lo : hChat.eigenvaluesInc ⟨i.1 - 1, by omega⟩ ≤ hC.eigenvaluesInc i - δ := by
      by_contra hnot; push Not at hnot
      have hw := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos
        ⟨i.1 - 1, by omega⟩
      have hmono : hC.eigenvaluesInc ⟨i.1 - 1, by omega⟩ ≤ hC.eigenvaluesInc i :=
        hC.eigenvaluesInc_mono (by rw [Fin.le_def]; dsimp; omega)
      by_cases hcmp : hChat.eigenvaluesInc ⟨i.1 - 1, by omega⟩ ≤ hC.eigenvaluesInc i
      · rw [abs_of_nonneg (sub_nonneg.mpr hcmp)] at hδ_lo; linarith
      · push Not at hcmp; rw [abs_of_neg (sub_neg.mpr hcmp)] at hδ_lo; linarith [(abs_le.mp hw).2]
    have hgt_hi : hC.eigenvaluesInc i + δ ≤ hChat.eigenvaluesInc ⟨i.1 + 1, hi₁⟩ := by
      by_contra hnot; push Not at hnot
      have hw := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos
        ⟨i.1 + 1, hi₁⟩
      have hmono : hC.eigenvaluesInc i ≤ hC.eigenvaluesInc ⟨i.1 + 1, hi₁⟩ :=
        hC.eigenvaluesInc_mono (by rw [Fin.le_def]; dsimp; omega)
      by_cases hcmp : hC.eigenvaluesInc i ≤ hChat.eigenvaluesInc ⟨i.1 + 1, hi₁⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hcmp)] at hδ_hi; linarith
      · push Not at hcmp; rw [abs_of_pos (sub_pos.mpr hcmp)] at hδ_hi; linarith [(abs_le.mp hw).1]
    let r : Fin (Fintype.card (Fin (4 * m + 1))) := i.rev
    have hr_C : hC.eigenvalues₀ r = hC.eigenvaluesInc i :=
      Matrix.IsHermitian.eigenvaluesInc_def _ _
    have hr_Chat : hChat.eigenvalues₀ r = hChat.eigenvaluesInc i :=
      Matrix.IsHermitian.eigenvaluesInc_def _ _
    have hsep₀ : ∀ j : Fin (Fintype.card (Fin (4 * m + 1))), j ≠ r →
        hChat.eigenvalues₀ j ≤ hC.eigenvalues₀ r - δ ∨
          hC.eigenvalues₀ r + δ ≤ hChat.eigenvalues₀ j := fun j hj ↦ by
      have hjrev : j.rev ≠ i := fun h ↦ hj (by dsimp [r]; rw [← h, Fin.rev_rev])
      rw [show hChat.eigenvalues₀ j = hChat.eigenvaluesInc j.rev by
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev], hr_C]
      rcases lt_or_gt_of_ne hjrev with hlt | hgt
      · exact Or.inl ((hChat.eigenvaluesInc_mono
          (by change (j.rev).1 ≤ i.1 - 1; have := Fin.lt_def.mp hlt; omega)).trans hlt_lo)
      · exact Or.inr (hgt_hi.trans (hChat.eigenvaluesInc_mono
          (by change i.1 + 1 ≤ (j.rev).1; have := Fin.lt_def.mp hgt; omega)))
    have hsimple_C : ∀ j : Fin (Fintype.card (Fin (4 * m + 1))), j ≠ r →
        hC.eigenvalues₀ j ≠ hC.eigenvalues₀ r := fun j hj ↦ by
      have hw_j := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos j.rev
      have hj_C : hC.eigenvalues₀ j = hC.eigenvaluesInc j.rev := by
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
      have hj_Chat : hChat.eigenvalues₀ j = hChat.eigenvaluesInc j.rev := by
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
      rw [hj_C]; rcases hsep₀ j hj with hL | hR
      · rw [hj_Chat] at hL; linarith [(abs_le.mp hw_j).1]
      · rw [hj_Chat] at hR; linarith [(abs_le.mp hw_j).2]
    have hsimple_Chat : ∀ j : Fin (Fintype.card (Fin (4 * m + 1))), j ≠ r →
        hChat.eigenvalues₀ j ≠ hChat.eigenvalues₀ r := fun j hj ↦ by
      have hw_mid := eigenvalue_stability_perturbedDefectCapacitanceMatrix hm hs₁ hs₂ hpos i
      rw [hr_Chat]; rcases hsep₀ j hj with hL | hR <;> rw [hr_C] at *
      · linarith [(abs_le.mp hw_mid).1]
      · linarith [(abs_le.mp hw_mid).2]
    let V : Matrix (Fin (4 * m + 1)) (Fin 1) ℝ := Matrix.of fun a _ ↦ v.ofLp a
    let Vhat : Matrix (Fin (4 * m + 1)) (Fin 1) ℝ := Matrix.of fun a _ ↦ vhat.ofLp a
    have hsin_eq : Matrix.spectralNorm (Matrix.sinCanonicalAngleDiag V Vhat) =
        Matrix.spectralNorm (Matrix.sinCanonicalAngleDiag
          (hC.eigenvectorInterval r r) (hChat.eigenvectorInterval r r)) := by
      rw [Matrix.spectralNorm_sinCanonicalAngleDiag_eq_proj_sub
          (single_col_isOrthonormalCols hv) (single_col_isOrthonormalCols hvhat),
        Matrix.spectralNorm_sinCanonicalAngleDiag_eq_proj_sub
          (hC.isOrthonormalCols_eigenvectorInterval r r)
          (hChat.isOrthonormalCols_eigenvectorInterval r r),
        unit_eigenvector_outer_eq_basis_of_simple hC hv (hr_C ▸ heig_v) hsimple_C,
        unit_eigenvector_outer_eq_basis_of_simple hChat hvhat (hr_Chat ▸ heig_vhat) hsimple_Chat]
    have hsin_le : Matrix.spectralNorm (Matrix.sinCanonicalAngleDiag V Vhat) ≤
        Matrix.spectralNorm (defectCapacitanceMatrix m s₁ s₂ -
          perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde) / δ := by
      rw [hsin_eq]; exact Matrix.davisKahan_sinTheta_le hC hChat hδ
        fun j hj ↦ hsep₀ j (ne_iff_lt_or_gt.mpr hj)
    have hnorm_diff : Matrix.spectralNorm (defectCapacitanceMatrix m s₁ s₂ -
        perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde) ≤ 2 * ε := by
      rw [Matrix.spectralNorm_eq_l2_opNorm, ← neg_sub, norm_neg]
      exact norm_perturbedDefectCapacitanceMatrix_sub_le hm hs₁ hs₂ hpos
    calc ‖v - vhat‖
        ≤ Real.sqrt 2 * Matrix.spectralNorm (Matrix.sinCanonicalAngleDiag V Vhat) :=
          Matrix.norm_sub_le_sqrt_two_mul_spectralNorm_sinCanonicalAngleDiag hv hvhat hinner
      _ ≤ Real.sqrt 2 * ((2 * ε) / δ) := mul_le_mul_of_nonneg_left
          (hsin_le.trans (div_le_div_of_nonneg_right hnorm_diff hδ.le)) (Real.sqrt_nonneg 2)
      _ = 2 * Real.sqrt 2 * ε / δ := by ring

/-- Complete posterior and *a priori* interface-eigenvector stability: when `2 ε < δ₀`, the
perturbed gap `δ` is strictly positive (`0 < δ₀ - 2 ε ≤ δ`) and aligned unit eigenvectors
`v, vhat` satisfy `‖v - vhat‖ ≤ 2 √2 ε / δ ≤ 2 √2 ε / (δ₀ - 2 ε)`. -/
theorem interface_mode_stability {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {εTilde : Fin (4 * m) → ℝ}
    (hpos : ∀ j, 0 < perturbedDefectSpacings m s₁ s₂ εTilde j)
    {i : Fin (Fintype.card (Fin (4 * m + 1)))}
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < Fintype.card (Fin (4 * m + 1)))
    {v vhat : EuclideanSpace ℝ (Fin (4 * m + 1))}
    (hv : ‖v‖ = 1) (hvhat : ‖vhat‖ = 1) (hinner : 0 ≤ ⟪v, vhat⟫_ℝ)
    (heig_v : defectCapacitanceMatrix m s₁ s₂ *ᵥ v.ofLp =
      (isHermitian_defectCapacitanceMatrix m s₁ s₂).eigenvaluesInc i • v.ofLp)
    (heig_vhat : perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde *ᵥ vhat.ofLp =
      (isHermitian_perturbedDefectCapacitanceMatrix m s₁ s₂ εTilde).eigenvaluesInc i • vhat.ofLp)
    (hδ₀ : 2 * adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde) <
      unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁) :
    let ε := adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde)
    let δ := perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁
    let δ₀ := unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁
    0 < δ ∧ ‖v - vhat‖ ≤ 2 * Real.sqrt 2 * ε / δ ∧
      2 * Real.sqrt 2 * ε / δ ≤ 2 * Real.sqrt 2 * ε / (δ₀ - 2 * ε) := by
  dsimp only
  set ε := adjacentPerturbationBound hm (spacingReciprocalError m s₁ s₂ εTilde)
  set δ := perturbedEigenvalueGap m s₁ s₂ εTilde i hi₀ hi₁
  set δ₀ := unperturbedEigenvalueGap m s₁ s₂ i hi₀ hi₁
  have hsub_pos : 0 < δ₀ - 2 * ε := sub_pos.mpr hδ₀
  have hle_gap : δ₀ - 2 * ε ≤ δ :=
    unperturbedEigenvalueGap_sub_le_perturbedEigenvalueGap hm hs₁ hs₂ hpos i hi₀ hi₁
  have hδ_pos : 0 < δ := hsub_pos.trans_le hle_gap
  have hε_nn : 0 ≤ 2 * Real.sqrt 2 * ε := by
    have := adjacentPerturbationBound_nonneg hm (spacingReciprocalError m s₁ s₂ εTilde)
    positivity
  exact ⟨hδ_pos, interface_mode_stability_posterior hm hs₁ hs₂ hpos hi₀ hi₁ hv hvhat hinner heig_v
    heig_vhat hδ_pos, div_le_div_of_nonneg_left hε_nn hsub_pos hle_gap⟩

/-! ## Appendix A: Pseudo-spectrum of a Normal Matrix -/

/-- General vector-norm `ε`-pseudospectrum `σ_ε(A)` of a matrix `A ∈ ℂ^{N × N}` with respect
to a normed space `E` linearly isomorphic to `ℂ^N` via `e`. -/
def normPseudospectrum {N : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (e : (Fin N → ℂ) ≃ₗ[ℂ] E) (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ v : E, ‖v‖ = 1 ∧ ‖e ((z • 1 - A) *ᵥ e.symm v)‖ < ε}
theorem normPseudospectrum_def {N : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (e : (Fin N → ℂ) ≃ₗ[ℂ] E) (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    normPseudospectrum e A ε =
      {z : ℂ | ∃ v : E, ‖v‖ = 1 ∧ ‖e ((z • 1 - A) *ᵥ e.symm v)‖ < ε} := by rfl
@[simp] theorem mem_normPseudospectrum_iff {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (e : (Fin N → ℂ) ≃ₗ[ℂ] E) (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) (z : ℂ) :
    z ∈ normPseudospectrum e A ε ↔
      ∃ v : E, ‖v‖ = 1 ∧ ‖e ((z • 1 - A) *ᵥ e.symm v)‖ < ε := by rfl

/-- When `E = EuclideanSpace ℂ (Fin N)` with the standard `ℓ²` identification,
`normPseudospectrum` coincides with `Matrix.pseudospectrum`. -/
theorem normPseudospectrum_euclidean_eq_pseudospectrum {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    normPseudospectrum (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm A ε = A.pseudospectrum ε := by
  ext z; rw [mem_normPseudospectrum_iff, Matrix.mem_pseudospectrum_iff_exists_norm_one]
  exact ⟨fun ⟨v, hv1, hlt⟩ ↦ ⟨(norm_nonneg _).trans_lt hlt, v, hv1, hlt⟩,
    fun ⟨_, v, hv1, hlt⟩ ↦ ⟨v, hv1, hlt⟩⟩

/-- Universal lower inclusion `σ(A) + Δ_ε ⊆ σ_ε(A)` for any complex matrix `A` and any vector
norm `E` on `ℂ^N`. -/
theorem spectrum_add_ball_subset_normPseudospectrum {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (e : (Fin N → ℂ) ≃ₗ[ℂ] E)
    (A : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    spectrum ℂ A + Metric.ball (0 : ℂ) ε ⊆ normPseudospectrum e A ε := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := Matrix.mem_spectrum_add_ball_iff.mp hz
  have hw_eig : Module.End.HasEigenvalue (Matrix.toLin' A) w := by
    rwa [Module.End.hasEigenvalue_iff_mem_spectrum, A.spectrum_toLin']
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hw_eig
  obtain ⟨u, hu_mem, hu_ne⟩ := hw_eig
  have hAu : A *ᵥ u = w • u := Module.End.mem_eigenspace_iff.mp hu_mem
  let x : E := e u
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦
    hu_ne (e.injective (hx0.trans e.map_zero.symm))
  let v : E := (‖x‖ : ℂ)⁻¹ • x
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      inv_mul_cancel₀ hx_pos.ne']
  have hact : e ((z • 1 - A) *ᵥ e.symm v) = (z - w) • v := by
    have hsymm : e.symm v = (‖x‖ : ℂ)⁻¹ • u := by simp [v, x, map_smul]
    have hmul : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ u = (z - w) • u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu, sub_smul]
    rw [hsymm, Matrix.mulVec_smul, hmul, map_smul, map_smul, smul_comm]
  exact ⟨v, hv1, by rw [hact, norm_smul, hv1, mul_one]; exact hzw⟩

/-- Characterization of the pseudospectrum of a normal matrix: metric distance description of
`σ(A) + Δ_ε`, universal lower inclusion in any norm, exact equality `σ_ε(A) = σ(A) + Δ_ε` for all
`ε > 0` in the `ℓ²` norm when `A` is normal, and converse normality from `σ_ε(A) = σ(A) + Δ_ε`
for all `ε > 0` in the `ℓ²` norm. -/
theorem pseudospectrum_of_normal_matrix.{u} {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (∀ [NeZero N] (ε : ℝ),
      spectrum ℂ A + Metric.ball (0 : ℂ) ε = {z : ℂ | Metric.infDist z (spectrum ℂ A) < ε}) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (e : (Fin N → ℂ) ≃ₗ[ℂ] E),
      ∀ ε > 0, spectrum ℂ A + Metric.ball (0 : ℂ) ε ⊆ normPseudospectrum e A ε) ∧
    (IsStarNormal A →
      ∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε) ∧
    ((∀ ε > 0, A.pseudospectrum ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε) → IsStarNormal A) :=
  ⟨Matrix.spectrum_add_ball_eq_infDist_lt A,
    fun _ _ _ e ε _ ↦ spectrum_add_ball_subset_normPseudospectrum e A ε,
    fun hA ε _ ↦ @Matrix.pseudospectrum_eq_spectrum_add_ball_of_isStarNormal _ _ _ A hA ε,
    Matrix.isStarNormal_of_forall_pseudospectrum_eq_spectrum_add_ball A⟩

/-! ## Appendix B: Topological Origin, Zak Phase, and Discrete Indicator -/

/-- Zak phase of a quasiperiodic Bloch mode family `u : ℝ → EuclideanSpace ℂ (Fin 2)` integrated
over the first Brillouin zone `[-π, π]`. -/
noncomputable def zakPhase (u : ℝ → EuclideanSpace ℂ (Fin 2)) : ℂ :=
  Complex.I * ∫ θ in (-Real.pi)..Real.pi, ⟪u θ, deriv u θ⟫_ℂ
theorem zakPhase_def (u : ℝ → EuclideanSpace ℂ (Fin 2)) :
    zakPhase u = Complex.I * ∫ θ in (-Real.pi)..Real.pi, ⟪u θ, deriv u θ⟫_ℂ := by rfl

/-- Two-site unit-cell mirror operator `P = Matrix.of ![![0, 1], ![1, 0]]` exchanging the two
resonators of a dimer unit cell. -/
def blochCellMirror : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
theorem blochCellMirror_def : blochCellMirror = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by rfl
@[simp] theorem blochCellMirror_mul_self : blochCellMirror * blochCellMirror = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blochCellMirror_def]
theorem isHermitian_blochCellMirror : blochCellMirror.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blochCellMirror_def]

/-- Conjugating `blochDimerMatrix s₁ s₂ θ` by `blochCellMirror` sends `θ` to `-θ`. -/
theorem blochCellMirror_conj_blochDimerMatrix (s₁ s₂ θ : ℝ) :
    blochCellMirror * blochDimerMatrix s₁ s₂ θ * blochCellMirror =
      blochDimerMatrix s₁ s₂ (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blochCellMirror_def, blochDimerMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Upper-right off-diagonal coupling `β₁ + β₂ e^{i θ}` of `blochDimerMatrix s₁ s₂ θ`. -/
noncomputable def blochOffDiag (s₁ s₂ θ : ℝ) : ℂ :=
  (beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem blochOffDiag_def (s₁ s₂ θ : ℝ) : blochOffDiag s₁ s₂ θ =
    (beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
theorem blochOffDiag_apply (s₁ s₂ θ : ℝ) : blochOffDiag s₁ s₂ θ =
    (beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- At the Brillouin-zone edge `θ = π`, `blochOffDiag s₁ s₂ π = -s₁⁻¹ + s₂⁻¹`. -/
theorem blochOffDiag_pi (s₁ s₂ : ℝ) :
    blochOffDiag s₁ s₂ Real.pi = -(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹ := by
  rw [blochOffDiag_apply, mul_comm Complex.I, Complex.exp_pi_mul_I]
  simp [beta1_apply, beta2_apply]

/-- At the Brillouin-zone center `θ = 0`, `blochOffDiag s₁ s₂ 0 = -(s₁⁻¹ + s₂⁻¹)`. -/
theorem blochOffDiag_zero (s₁ s₂ : ℝ) : blochOffDiag s₁ s₂ 0 = -(s₁ : ℂ)⁻¹ - (s₂ : ℂ)⁻¹ := by
  rw [blochOffDiag_apply]; simp [beta1_apply, beta2_apply]; ring

/-- Explicit `2 × 2` evaluation of `blochDimerMatrix s₁ s₂ π` at the Brillouin-zone edge. -/
theorem blochDimerMatrix_pi (s₁ s₂ : ℝ) :
    blochDimerMatrix s₁ s₂ Real.pi =
      Matrix.of ![![(alphaParam s₁ s₂ : ℂ), -(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹],
        ![-(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹, (alphaParam s₁ s₂ : ℂ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blochDimerMatrix_def, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      beta1_apply, beta2_apply]

/-- Lower Floquet–Bloch eigenvalue band function `ω₁^θ = α - |β₁ + β₂ e^{i θ}|`. -/
noncomputable def lowerBlochBand (s₁ s₂ θ : ℝ) : ℝ := alphaParam s₁ s₂ - ‖blochOffDiag s₁ s₂ θ‖
theorem lowerBlochBand_def (s₁ s₂ θ : ℝ) :
    lowerBlochBand s₁ s₂ θ = alphaParam s₁ s₂ - ‖blochOffDiag s₁ s₂ θ‖ := by rfl

/-- Upper Floquet–Bloch eigenvalue band function `ω₂^θ = α + |β₁ + β₂ e^{i θ}|`. -/
noncomputable def upperBlochBand (s₁ s₂ θ : ℝ) : ℝ := alphaParam s₁ s₂ + ‖blochOffDiag s₁ s₂ θ‖
theorem upperBlochBand_def (s₁ s₂ θ : ℝ) :
    upperBlochBand s₁ s₂ θ = alphaParam s₁ s₂ + ‖blochOffDiag s₁ s₂ θ‖ := by rfl
private lemma norm_sq_blochOffDiag (s₁ s₂ θ : ℝ) :
    ‖blochOffDiag s₁ s₂ θ‖ ^ 2 = s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2 + 2 * s₁⁻¹ * s₂⁻¹ * Real.cos θ := by
  have heq : blochOffDiag s₁ s₂ θ =
      ((-s₁⁻¹ - s₂⁻¹ * Real.cos θ : ℝ) : ℂ) + ((-s₂⁻¹ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [blochOffDiag_apply, mul_comm Complex.I, Complex.exp_mul_I]
    simp [beta1_apply, beta2_apply]; ring
  rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination s₂⁻¹ ^ 2 * Real.cos_sq_add_sin_sq θ
private lemma norm_blochOffDiag_pos_of_ne {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hne : s₁ ≠ s₂) (θ : ℝ) : 0 < ‖blochOffDiag s₁ s₂ θ‖ := by
  have hdiff : s₁⁻¹ - s₂⁻¹ ≠ 0 := sub_ne_zero.mpr fun hinv ↦ hne (inv_injective hinv)
  have hsq_pos : 0 < ‖blochOffDiag s₁ s₂ θ‖ ^ 2 := by
    rw [norm_sq_blochOffDiag]; nlinarith [Real.neg_one_le_cos θ,
      mul_pos (inv_pos.mpr hs₁) (inv_pos.mpr hs₂), sq_pos_of_ne_zero hdiff]
  exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hsq_pos; linarith

/-- The lower Floquet–Bloch band function `lowerBlochBand s₁ s₂` attains its maximum over the
Brillouin zone `[-π, π]` at `θ = π`, equal to `min (2 / s₁) (2 / s₂)`. -/
theorem lowerBlochBand_le_at_pi {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (θ : ℝ) :
    lowerBlochBand s₁ s₂ θ ≤ lowerBlochBand s₁ s₂ Real.pi ∧
      lowerBlochBand s₁ s₂ Real.pi = min (2 / s₁) (2 / s₂) := by
  have hnorm_pi : ‖blochOffDiag s₁ s₂ Real.pi‖ = |s₁⁻¹ - s₂⁻¹| := by
    rw [blochOffDiag_pi, show -(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹ = ((-(s₁⁻¹ - s₂⁻¹) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hge : ‖blochOffDiag s₁ s₂ Real.pi‖ ≤ ‖blochOffDiag s₁ s₂ θ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_blochOffDiag, norm_sq_blochOffDiag, Real.cos_pi]
    have hprod : 0 ≤ 2 * s₁⁻¹ * s₂⁻¹ := by positivity
    nlinarith [Real.neg_one_le_cos θ]
  refine ⟨by rw [lowerBlochBand_def, lowerBlochBand_def]; linarith, ?_⟩
  rw [lowerBlochBand_def, hnorm_pi, alphaParam_apply]
  rcases le_or_gt (s₁⁻¹ - s₂⁻¹) 0 with hle | hgt
  · rw [abs_of_nonpos hle, min_eq_left (by rw [div_eq_mul_inv, div_eq_mul_inv]; linarith)]; ring
  · rw [abs_of_pos hgt, min_eq_right (by rw [div_eq_mul_inv, div_eq_mul_inv]; linarith)]; ring

/-- The upper Floquet–Bloch band function `upperBlochBand s₁ s₂` attains its maximum over the
Brillouin zone `[-π, π]` at `θ = 0`, equal to `2 / s₁ + 2 / s₂`. -/
theorem upperBlochBand_le_at_zero {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (θ : ℝ) :
    upperBlochBand s₁ s₂ θ ≤ upperBlochBand s₁ s₂ 0 ∧
      upperBlochBand s₁ s₂ 0 = 2 / s₁ + 2 / s₂ := by
  have hnorm_zero : ‖blochOffDiag s₁ s₂ 0‖ = s₁⁻¹ + s₂⁻¹ := by
    rw [blochOffDiag_zero, show -(s₁ : ℂ)⁻¹ - (s₂ : ℂ)⁻¹ = ((-(s₁⁻¹ + s₂⁻¹) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hle : ‖blochOffDiag s₁ s₂ θ‖ ≤ ‖blochOffDiag s₁ s₂ 0‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_blochOffDiag, norm_sq_blochOffDiag, Real.cos_zero]
    have hprod : 0 ≤ 2 * s₁⁻¹ * s₂⁻¹ := by positivity
    nlinarith [Real.cos_le_one θ]
  refine ⟨by rw [upperBlochBand_def, upperBlochBand_def]; linarith, ?_⟩
  rw [upperBlochBand_def, hnorm_zero, alphaParam_apply]; ring

/-- Smooth `2π`-periodic normalized Bloch eigenmode of the lower band. -/
noncomputable def lowerBlochMode (s₁ s₂ θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -starRingEnd ℂ (blochOffDiag s₁ s₂ θ) /
    (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ θ‖ : ℂ))]
theorem lowerBlochMode_def (s₁ s₂ θ : ℝ) : lowerBlochMode s₁ s₂ θ =
    WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -starRingEnd ℂ (blochOffDiag s₁ s₂ θ) /
      (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ θ‖ : ℂ))] := by rfl

/-- Smooth `2π`-periodic normalized Bloch eigenmode of the upper band. -/
noncomputable def upperBlochMode (s₁ s₂ θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, starRingEnd ℂ (blochOffDiag s₁ s₂ θ) /
    (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ θ‖ : ℂ))]
theorem upperBlochMode_def (s₁ s₂ θ : ℝ) : upperBlochMode s₁ s₂ θ =
    WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, starRingEnd ℂ (blochOffDiag s₁ s₂ θ) /
      (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ θ‖ : ℂ))] := by rfl
private noncomputable def signedBlochMode (σ s₁ s₂ θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, (σ : ℂ) * starRingEnd ℂ (blochOffDiag s₁ s₂ θ) /
    (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ θ‖ : ℂ))]
private lemma signedBlochMode_eigenpair {σ s₁ s₂ : ℝ} (hσ : σ ^ 2 = 1) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂) (θ : ℝ) :
    ‖signedBlochMode σ s₁ s₂ θ‖ = 1 ∧
      blochDimerMatrix s₁ s₂ θ *ᵥ (signedBlochMode σ s₁ s₂ θ).ofLp =
        ((alphaParam s₁ s₂ + σ * ‖blochOffDiag s₁ s₂ θ‖ : ℝ) : ℂ) •
          (signedBlochMode σ s₁ s₂ θ).ofLp := by
  set w := blochOffDiag s₁ s₂ θ
  have hw_pos : 0 < ‖w‖ := norm_blochOffDiag_pos_of_ne hs₁ hs₂ hne θ
  have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt2_pos.ne'
  constructor
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [signedBlochMode, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_inv, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hrt2_pos.le, Real.norm_eq_abs, abs_norm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hσ_abs : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    have hw_ne_r : ‖blochOffDiag s₁ s₂ θ‖ ≠ 0 := hw_pos.ne'
    field_simp [hrt2_pos.ne', hw_ne_r]; nlinarith
  · have hconj_exp : (beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) =
        starRingEnd ℂ w := by simp [w, blochOffDiag_apply, ← Complex.exp_conj]
    have hmul_conj : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.conj_mul']
    have hσ_C : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    rw [funext_iff, Fin.forall_fin_two]; constructor
    · simp only [blochDimerMatrix_def, signedBlochMode, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      change (alphaParam s₁ s₂ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          w * ((σ : ℂ) * starRingEnd ℂ w / (((Real.sqrt 2 : ℝ) : ℂ) * (‖w‖ : ℂ))) =
        ((alphaParam s₁ s₂ : ℂ) + (σ : ℂ) * (‖w‖ : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      field_simp [hrt2_ne, hw_ne]; linear_combination (σ : ℂ) * hmul_conj
    · simp only [blochDimerMatrix_def, signedBlochMode, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
        hconj_exp]
      change starRingEnd ℂ w * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + (alphaParam s₁ s₂ : ℂ) *
          ((σ : ℂ) * starRingEnd ℂ w / (((Real.sqrt 2 : ℝ) : ℂ) * (‖w‖ : ℂ))) =
        ((alphaParam s₁ s₂ : ℂ) + (σ : ℂ) * (‖w‖ : ℂ)) *
          ((σ : ℂ) * starRingEnd ℂ w / (((Real.sqrt 2 : ℝ) : ℂ) * (‖w‖ : ℂ)))
      field_simp [hrt2_ne, hw_ne]; linear_combination -(starRingEnd ℂ w * (‖w‖ : ℂ)) * hσ_C

/-- Unit-norm eigenpair property of `lowerBlochMode s₁ s₂ θ` for `blochDimerMatrix s₁ s₂ θ`. -/
theorem lowerBlochMode_eigenpair {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂)
    (θ : ℝ) :
    ‖lowerBlochMode s₁ s₂ θ‖ = 1 ∧
      blochDimerMatrix s₁ s₂ θ *ᵥ (lowerBlochMode s₁ s₂ θ).ofLp =
        (lowerBlochBand s₁ s₂ θ : ℂ) • (lowerBlochMode s₁ s₂ θ).ofLp := by
  have heq : lowerBlochMode s₁ s₂ θ = signedBlochMode (-1) s₁ s₂ θ := by
    apply WithLp.ofLp_injective 2; rw [funext_iff, Fin.forall_fin_two]
    simp [lowerBlochMode, signedBlochMode]
  rw [heq, lowerBlochBand_def, show alphaParam s₁ s₂ - ‖blochOffDiag s₁ s₂ θ‖ =
    alphaParam s₁ s₂ + (-1) * ‖blochOffDiag s₁ s₂ θ‖ by ring]
  exact signedBlochMode_eigenpair (by norm_num) hs₁ hs₂ hne θ

/-- Unit-norm eigenpair property of `upperBlochMode s₁ s₂ θ` for `blochDimerMatrix s₁ s₂ θ`. -/
theorem upperBlochMode_eigenpair {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂)
    (θ : ℝ) :
    ‖upperBlochMode s₁ s₂ θ‖ = 1 ∧
      blochDimerMatrix s₁ s₂ θ *ᵥ (upperBlochMode s₁ s₂ θ).ofLp =
        (upperBlochBand s₁ s₂ θ : ℂ) • (upperBlochMode s₁ s₂ θ).ofLp := by
  have heq : upperBlochMode s₁ s₂ θ = signedBlochMode 1 s₁ s₂ θ := by
    apply WithLp.ofLp_injective 2; rw [funext_iff, Fin.forall_fin_two]
    simp [upperBlochMode, signedBlochMode]
  rw [heq, upperBlochBand_def, show alphaParam s₁ s₂ + ‖blochOffDiag s₁ s₂ θ‖ =
    alphaParam s₁ s₂ + 1 * ‖blochOffDiag s₁ s₂ θ‖ by ring]
  exact signedBlochMode_eigenpair (by norm_num) hs₁ hs₂ hne θ

/-- Bulk topological index associated with a unit-cell eigenmode `u ∈ ℂ²`: `+1` if `P u = u`,
`-1` if `P u = -u`, and `0` otherwise. -/
noncomputable def bulkTopologicalIndex (u : Fin 2 → ℂ) : ℤ :=
  @ite _ (blochCellMirror *ᵥ u = u) (Classical.propDecidable _) 1
    (@ite _ (blochCellMirror *ᵥ u = -u) (Classical.propDecidable _) (-1) 0)
theorem bulkTopologicalIndex_def (u : Fin 2 → ℂ) :
    bulkTopologicalIndex u = @ite _ (blochCellMirror *ᵥ u = u) (Classical.propDecidable _) 1
      (@ite _ (blochCellMirror *ᵥ u = -u) (Classical.propDecidable _) (-1) 0) := by rfl
private lemma mirror_index_of_eq {u : Fin 2 → ℂ} (h0 : u 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    (h1 : u 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) :
    blochCellMirror *ᵥ u = u ∧ bulkTopologicalIndex u = 1 := by
  have hsym : blochCellMirror *ᵥ u = u := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [blochCellMirror_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  refine ⟨hsym, ?_⟩; rw [bulkTopologicalIndex_def]; split_ifs; rfl
private lemma mirror_index_of_neg {u : Fin 2 → ℂ} (h0 : u 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
    (h1 : u 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹) :
    blochCellMirror *ᵥ u = -u ∧ bulkTopologicalIndex u = -1 := by
  have hanti : blochCellMirror *ᵥ u = -u := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [blochCellMirror_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnot : blochCellMirror *ᵥ u ≠ u := fun hsym ↦ by
    have heq0 := congrFun (hanti.symm.trans hsym) 0; rw [Pi.neg_apply, h0] at heq0
    exact inv_ne_zero hrt2 (CharZero.eq_neg_self_iff.mp heq0.symm)
  refine ⟨hanti, ?_⟩; rw [bulkTopologicalIndex_def]; split_ifs with hc
  · exact (hnot hc).elim
  · rfl

/-- Mirror symmetry and bulk topological index of the lower-band-maximizing Bloch eigenmode at
`θ = π`: `+1` when `0 < s₁ < s₂` (eigenvalue `2 / s₂`) and `-1` when `0 < s₂ < s₁` (eigenvalue
`2 / s₁`). -/
theorem blochCellMirror_lower_band_edge_symmetry :
    (∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ < s₂ →
      lowerBlochBand s₁ s₂ Real.pi = 2 / s₂ ∧
        blochCellMirror *ᵥ (lowerBlochMode s₁ s₂ Real.pi).ofLp =
          (lowerBlochMode s₁ s₂ Real.pi).ofLp ∧
        bulkTopologicalIndex (lowerBlochMode s₁ s₂ Real.pi).ofLp = 1 ∧
        ∀ u : Fin 2 → ℂ, blochDimerMatrix s₁ s₂ Real.pi *ᵥ u = ((2 / s₂ : ℝ) : ℂ) • u →
          blochCellMirror *ᵥ u = u) ∧
    (∀ {s₁ s₂ : ℝ}, 0 < s₂ → s₂ < s₁ →
      lowerBlochBand s₁ s₂ Real.pi = 2 / s₁ ∧
        blochCellMirror *ᵥ (lowerBlochMode s₁ s₂ Real.pi).ofLp =
          -(lowerBlochMode s₁ s₂ Real.pi).ofLp ∧
        bulkTopologicalIndex (lowerBlochMode s₁ s₂ Real.pi).ofLp = -1 ∧
        ∀ u : Fin 2 → ℂ, blochDimerMatrix s₁ s₂ Real.pi *ᵥ u = ((2 / s₁ : ℝ) : ℂ) • u →
          blochCellMirror *ᵥ u = -u) := by
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro s₁ s₂ hs₁ hs₁₂
    have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
    let d : ℝ := s₁⁻¹ - s₂⁻¹
    have hd : 0 < d := sub_pos.mpr (inv_strictAnti₀ hs₁ hs₁₂)
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have hband : lowerBlochBand s₁ s₂ Real.pi = 2 / s₂ := by
      rw [(lowerBlochBand_le_at_pi hs₁ hs₂ Real.pi).2]
      exact min_eq_right (by rw [div_eq_mul_inv, div_eq_mul_inv]; linarith)
    have hw : blochOffDiag s₁ s₂ Real.pi = ((-d : ℝ) : ℂ) := by
      dsimp [d]; rw [blochOffDiag_pi]; push_cast; ring
    have hnorm : ‖blochOffDiag s₁ s₂ Real.pi‖ = d := by
      rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
    have h1 : (lowerBlochMode s₁ s₂ Real.pi).ofLp 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      change -starRingEnd ℂ (blochOffDiag s₁ s₂ Real.pi) /
        (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ Real.pi‖ : ℂ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      rw [hnorm, hw, Complex.conj_ofReal, Complex.ofReal_neg, neg_neg,
        div_eq_iff (mul_ne_zero hrt2 hd_ne), inv_mul_eq_div]
      exact (mul_div_cancel_left₀ (d : ℂ) hrt2).symm
    obtain ⟨hsym, hind⟩ := mirror_index_of_eq rfl h1
    refine ⟨hband, hsym, hind, fun u hu ↦ ?_⟩
    have h0 := congrFun hu 0; rw [blochDimerMatrix_pi] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      alphaParam_apply] at h0
    have hdiff_ne : (-(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹) ≠ 0 := by
      rw [show -(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹ = ((-d : ℝ) : ℂ) by dsimp [d]; push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hd.ne')
    have hu01 : u 0 = u 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (show (-(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹) * (u 1 - u 0) = 0 by
        push_cast at h0 ⊢; linear_combination h0)).resolve_left hdiff_ne)).symm
    rw [funext_iff, Fin.forall_fin_two]
    simp [blochCellMirror_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu01]
  · intro s₁ s₂ hs₂ hs₂₁
    have hs₁ : 0 < s₁ := hs₂.trans hs₂₁
    let d : ℝ := s₂⁻¹ - s₁⁻¹
    have hd : 0 < d := sub_pos.mpr (inv_strictAnti₀ hs₂ hs₂₁)
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have hband : lowerBlochBand s₁ s₂ Real.pi = 2 / s₁ := by
      rw [(lowerBlochBand_le_at_pi hs₁ hs₂ Real.pi).2]
      exact min_eq_left (by rw [div_eq_mul_inv, div_eq_mul_inv]; linarith)
    have hw : blochOffDiag s₁ s₂ Real.pi = ((d : ℝ) : ℂ) := by
      dsimp [d]; rw [blochOffDiag_pi]; push_cast; ring
    have hnorm : ‖blochOffDiag s₁ s₂ Real.pi‖ = d := by
      rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    have h1 : (lowerBlochMode s₁ s₂ Real.pi).ofLp 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      change -starRingEnd ℂ (blochOffDiag s₁ s₂ Real.pi) /
        (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ Real.pi‖ : ℂ)) =
        -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      rw [hnorm, hw, Complex.conj_ofReal, div_eq_iff (mul_ne_zero hrt2 hd_ne), neg_mul,
        inv_mul_eq_div, mul_div_cancel_left₀ (d : ℂ) hrt2]
    obtain ⟨hanti, hind⟩ := mirror_index_of_neg rfl h1
    refine ⟨hband, hanti, hind, fun u hu ↦ ?_⟩
    have h0 := congrFun hu 0; rw [blochDimerMatrix_pi] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      alphaParam_apply] at h0
    have hdiff_ne : (-(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹) ≠ 0 := by
      rw [show -(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹ = ((d : ℝ) : ℂ) by dsimp [d]; push_cast; ring]
      exact hd_ne
    have hu01 : u 1 = -u 0 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (show (-(s₁ : ℂ)⁻¹ + (s₂ : ℂ)⁻¹) * (u 1 + u 0) = 0 by
        push_cast at h0 ⊢; linear_combination h0)).resolve_left hdiff_ne)
    rw [funext_iff, Fin.forall_fin_two]
    simp [blochCellMirror_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu01]

/-- At the upper-band maximum `θ = 0`, `upperBlochMode s₁ s₂ 0` is cell-mirror antisymmetric
(`bulkTopologicalIndex = -1`) for all `0 < s₁, 0 < s₂`. -/
theorem blochCellMirror_upper_band_edge_symmetry {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    blochCellMirror *ᵥ (upperBlochMode s₁ s₂ 0).ofLp = -(upperBlochMode s₁ s₂ 0).ofLp ∧
      bulkTopologicalIndex (upperBlochMode s₁ s₂ 0).ofLp = -1 := by
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  let d : ℝ := s₁⁻¹ + s₂⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hw : blochOffDiag s₁ s₂ 0 = ((-d : ℝ) : ℂ) := by
    dsimp [d]; rw [blochOffDiag_zero]; push_cast; ring
  have hnorm : ‖blochOffDiag s₁ s₂ 0‖ = d := by
    rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
  have h1 : (upperBlochMode s₁ s₂ 0).ofLp 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    change starRingEnd ℂ (blochOffDiag s₁ s₂ 0) /
      (((Real.sqrt 2 : ℝ) : ℂ) * (‖blochOffDiag s₁ s₂ 0‖ : ℂ)) = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    rw [hnorm, hw, Complex.conj_ofReal, Complex.ofReal_neg,
      div_eq_iff (mul_ne_zero hrt2 hd_ne), neg_mul, inv_mul_eq_div,
      mul_div_cancel_left₀ (d : ℂ) hrt2]
  exact mirror_index_of_neg rfl h1

private lemma complex_polar_integrand_algebra (σ x y dx dy c dc : ℝ)
    (hσ : σ ^ 2 = 1) (hc : c ≠ 0) :
    Complex.I * (starRingEnd ℂ ((σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * (c : ℂ)⁻¹) *
      ((σ : ℂ) * (((dx : ℂ) + (dy : ℂ) * Complex.I) * (c : ℂ)⁻¹ +
        ((x : ℂ) + (y : ℂ) * Complex.I) * (-(dc : ℂ) / (c : ℂ) ^ 2)))) =
      ((((-x * dy + y * dx) / c ^ 2 : ℝ) : ℂ) +
        ((((x * dx + y * dy) * c - (x ^ 2 + y ^ 2) * dc) / c ^ 3 : ℝ) : ℂ) * Complex.I) := by
  have hc_C : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hσ_C : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hrew : (starRingEnd ℂ ((σ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * (c : ℂ)⁻¹) *
      ((σ : ℂ) * (((dx : ℂ) + (dy : ℂ) * Complex.I) * (c : ℂ)⁻¹ +
        ((x : ℂ) + (y : ℂ) * Complex.I) * (-(dc : ℂ) / (c : ℂ) ^ 2)))) =
      (((x : ℂ) - (y : ℂ) * Complex.I) * (((dx : ℂ) + (dy : ℂ) * Complex.I) * (c : ℂ) -
        ((x : ℂ) + (y : ℂ) * Complex.I) * (dc : ℂ))) * ((c ^ 3 : ℝ) : ℂ)⁻¹ := by
    rw [map_mul, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_pow]
    field_simp [hc_C]
    linear_combination (((x : ℂ) - (y : ℂ) * Complex.I) *
      (((dx : ℂ) + (dy : ℂ) * Complex.I) * (c : ℂ) -
        ((x : ℂ) + (y : ℂ) * Complex.I) * (dc : ℂ))) * hσ_C
  have hpoly : Complex.I * (((x : ℂ) - (y : ℂ) * Complex.I) *
      (((dx : ℂ) + (dy : ℂ) * Complex.I) * (c : ℂ) -
        ((x : ℂ) + (y : ℂ) * Complex.I) * (dc : ℂ))) =
      ((((-x * dy + y * dx) * c : ℝ) : ℂ) +
        (((x * dx + y * dy) * c - (x ^ 2 + y ^ 2) * dc : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [sq] <;> ring
  have hre_div : ((-x * dy + y * dx) * c) * (c ^ 3)⁻¹ = (-x * dy + y * dx) / c ^ 2 := by
    field_simp [hc]
  have him_div : ((x * dx + y * dy) * c - (x ^ 2 + y ^ 2) * dc) * (c ^ 3)⁻¹ =
      ((x * dx + y * dy) * c - (x ^ 2 + y ^ 2) * dc) / c ^ 3 := by ring
  rw [hrew, ← mul_assoc, hpoly, add_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hre_div,
    mul_right_comm _ Complex.I, ← Complex.ofReal_mul, him_div]
private lemma zak_integrand_signed_eq {σ s₁ s₂ : ℝ} (hσ : σ ^ 2 = 1) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂) (θ : ℝ) :
    Complex.I * ⟪signedBlochMode σ s₁ s₂ θ, deriv (signedBlochMode σ s₁ s₂) θ⟫_ℂ =
      (((s₁⁻¹ * s₂⁻¹ * Real.cos θ + s₂⁻¹ ^ 2) /
          (2 * (s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2 + 2 * s₁⁻¹ * s₂⁻¹ * Real.cos θ)) : ℝ) : ℂ) := by
  set a := s₁⁻¹; set b := s₂⁻¹
  let Rsq : ℝ → ℝ := fun t ↦ a ^ 2 + b ^ 2 + 2 * a * b * Real.cos t
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (Rsq t)
  have hRsq_eq : ∀ t, ‖blochOffDiag s₁ s₂ t‖ ^ 2 = Rsq t := norm_sq_blochOffDiag s₁ s₂
  have hr_eq : ∀ t, ‖blochOffDiag s₁ s₂ t‖ = r t := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hRsq_eq]
  have hr_pos : 0 < r θ := hr_eq θ ▸ norm_blochOffDiag_pos_of_ne hs₁ hs₂ hne θ
  have hRsq_pos : 0 < Rsq θ := hRsq_eq θ ▸ sq_pos_of_pos (hr_eq θ ▸ hr_pos)
  let x : ℝ → ℝ := fun t ↦ -a - b * Real.cos t
  let y : ℝ → ℝ := fun t ↦ b * Real.sin t
  have hconj_eq : ∀ t, starRingEnd ℂ (blochOffDiag s₁ s₂ t) =
      ((x t : ℝ) : ℂ) + ((y t : ℝ) : ℂ) * Complex.I := fun t ↦ by
    have hw : blochOffDiag s₁ s₂ t = ((x t : ℝ) : ℂ) + ((-y t : ℝ) : ℂ) * Complex.I := by
      dsimp [x, y]; rw [blochOffDiag_apply, mul_comm Complex.I, Complex.exp_mul_I]
      simp [beta1_apply, beta2_apply, a, b]; ring
    rw [hw, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  let c : ℝ → ℝ := fun t ↦ Real.sqrt 2 * r t
  let g : ℝ → ℂ := fun t ↦ (σ : ℂ) * (((x t : ℝ) : ℂ) + ((y t : ℝ) : ℂ) * Complex.I) *
    ((c t : ℝ) : ℂ)⁻¹
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hmode_eq : signedBlochMode σ s₁ s₂ = fun t ↦ e₀ + g t • e₁ := by
    ext t i; fin_cases i
    · simp [signedBlochMode, e₀, e₁]
    · simp only [signedBlochMode, WithLp.ofLp_toLp, hconj_eq t, hr_eq t, g, c, e₀, e₁,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; push_cast; ring
  have hRsq_deriv : HasDerivAt Rsq (-2 * a * b * Real.sin θ) θ := by
    dsimp [Rsq]; convert (hasDerivAt_const θ (a ^ 2 + b ^ 2)).add
      ((Real.hasDerivAt_cos θ).const_mul (2 * a * b)) using 1; ring
  have hr_deriv : HasDerivAt r ((-a * b * Real.sin θ) / r θ) θ := by
    convert hRsq_deriv.sqrt hRsq_pos.ne' using 1; dsimp [r]; field_simp [hr_pos.ne']
  have hc_ne : c θ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr_pos).ne'
  set dc_r : ℝ := Real.sqrt 2 * ((-a * b * Real.sin θ) / r θ)
  have hc_deriv : HasDerivAt (fun t ↦ ((c t : ℝ) : ℂ)) (dc_r : ℂ) θ :=
    (hr_deriv.const_mul (Real.sqrt 2)).ofReal_comp
  set dx_r : ℝ := b * Real.sin θ; set dy_r : ℝ := b * Real.cos θ
  have hx_deriv : HasDerivAt x dx_r θ := by
    dsimp [x, dx_r]
    convert (hasDerivAt_const θ (-a)).sub ((Real.hasDerivAt_cos θ).const_mul b) using 1; ring
  have hy_deriv : HasDerivAt y dy_r θ := (Real.hasDerivAt_sin θ).const_mul b
  have hh_deriv : HasDerivAt (fun t ↦ ((x t : ℝ) : ℂ) + ((y t : ℝ) : ℂ) * Complex.I)
      ((dx_r : ℂ) + (dy_r : ℂ) * Complex.I) θ :=
    hx_deriv.ofReal_comp.add (hy_deriv.ofReal_comp.mul_const Complex.I)
  set dg := (σ : ℂ) * (((dx_r : ℂ) + (dy_r : ℂ) * Complex.I) * ((c θ : ℝ) : ℂ)⁻¹ +
    (((x θ : ℝ) : ℂ) + ((y θ : ℝ) : ℂ) * Complex.I) * (-(dc_r : ℂ) / ((c θ : ℝ) : ℂ) ^ 2))
  have hg_deriv : HasDerivAt g dg θ := by
    simpa [g, dg, mul_assoc] using
      (hh_deriv.mul (hc_deriv.inv (Complex.ofReal_ne_zero.mpr hc_ne))).const_mul (σ : ℂ)
  have hu_deriv : HasDerivAt (signedBlochMode σ s₁ s₂) (dg • e₁) θ := by
    rw [hmode_eq]; exact (hg_deriv.smul_const e₁).const_add e₀
  have hinner : ⟪signedBlochMode σ s₁ s₂ θ, dg • e₁⟫_ℂ = starRingEnd ℂ (g θ) * dg := by
    rw [congrFun hmode_eq θ]; simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hu_deriv.deriv, hinner]; dsimp only [g, dg]
  rw [complex_polar_integrand_algebra σ (x θ) (y θ) dx_r dy_r (c θ) dc_r hσ hc_ne]
  have hrsq : r θ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ := Real.sq_sqrt hRsq_pos.le
  have hc_sq : c θ ^ 2 = 2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ) := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt (by norm_num), hrsq]
  have hre : (-x θ * dy_r + y θ * dx_r) / c θ ^ 2 =
      (a * b * Real.cos θ + b ^ 2) / (2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ)) := by
    rw [hc_sq]; dsimp [x, y, dx_r, dy_r]; congr 1
    linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
  have him : ((x θ * dx_r + y θ * dy_r) * c θ - (x θ ^ 2 + y θ ^ 2) * dc_r) / c θ ^ 3 = 0 := by
    have hxy_sq : x θ ^ 2 + y θ ^ 2 = r θ ^ 2 := by
      rw [hrsq]; dsimp [x, y]; linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
    have hxyd : x θ * dx_r + y θ * dy_r = -a * b * Real.sin θ := by dsimp [x, y, dx_r, dy_r]; ring
    rw [hxy_sq, hxyd]; dsimp [c, dc_r]; field_simp [hr_pos.ne', hc_ne]; ring
  rw [hre, him]; simp
private lemma hasDerivAt_half_arctan_ratio {a b : ℝ} (hba : b < a) (hb : 0 < b) (θ : ℝ) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.arctan ((b * Real.sin t) / (a + b * Real.cos t)))
      ((a * b * Real.cos θ + b ^ 2) / (2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ))) θ := by
  have hden_pos : 0 < a + b * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
  have hnum : HasDerivAt (fun t ↦ b * Real.sin t) (b * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul b
  have hden : HasDerivAt (fun t ↦ a + b * Real.cos t) (-b * Real.sin θ) θ := by
    convert (hasDerivAt_const θ a).add ((Real.hasDerivAt_cos θ).const_mul b) using 1; ring
  have hfull : HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * Real.arctan ((b * Real.sin t) / (a + b * Real.cos t)))
      ((1 / 2 : ℝ) * (1 / (1 + ((b * Real.sin θ) / (a + b * Real.cos θ)) ^ 2) *
        ((b * Real.cos θ * (a + b * Real.cos θ) - b * Real.sin θ * (-b * Real.sin θ)) /
          (a + b * Real.cos θ) ^ 2))) θ :=
    ((Real.hasDerivAt_arctan _).comp θ (hnum.fun_div hden hden_pos.ne')).const_mul (1 / 2 : ℝ)
  have hR_pos : 0 < a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hba), Real.neg_one_le_cos θ, mul_pos (hb.trans hba) hb]
  have hnum_eq : b * Real.cos θ * (a + b * Real.cos θ) - b * Real.sin θ * (-b * Real.sin θ) =
      a * b * Real.cos θ + b ^ 2 := by linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
  have hden_eq : 1 + ((b * Real.sin θ) / (a + b * Real.cos θ)) ^ 2 =
      (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ) / (a + b * Real.cos θ) ^ 2 := by
    field_simp [hden_pos.ne']; linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
  refine hfull.congr_deriv ?_; rw [hnum_eq, hden_eq]; field_simp [hden_pos.ne', hR_pos.ne']

/-- When `0 < s₁, 0 < s₂, s₁ ≠ s₂`, the upper Floquet–Bloch band has the same Zak phase as the
lower band. -/
theorem zakPhase_upperBlochMode_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂) :
    zakPhase (upperBlochMode s₁ s₂) = zakPhase (lowerBlochMode s₁ s₂) := by
  have hlow : lowerBlochMode s₁ s₂ = signedBlochMode (-1) s₁ s₂ := by
    ext θ i; fin_cases i <;> simp [lowerBlochMode, signedBlochMode]
  have hupp : upperBlochMode s₁ s₂ = signedBlochMode 1 s₁ s₂ := by
    ext θ i; fin_cases i <;> simp [upperBlochMode, signedBlochMode]
  rw [hlow, hupp, zakPhase_def, zakPhase_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦
    (zak_integrand_signed_eq (by norm_num) hs₁ hs₂ hne θ).trans
      (zak_integrand_signed_eq (by norm_num) hs₁ hs₂ hne θ).symm
private lemma zakPhase_lowerBlochMode_eq_integral {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hne : s₁ ≠ s₂) :
    let f : ℝ → ℝ := fun θ ↦ (s₁⁻¹ * s₂⁻¹ * Real.cos θ + s₂⁻¹ ^ 2) /
      (2 * (s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2 + 2 * s₁⁻¹ * s₂⁻¹ * Real.cos θ))
    Continuous f ∧
      zakPhase (lowerBlochMode s₁ s₂) = ((∫ θ in (-Real.pi)..Real.pi, f θ : ℝ) : ℂ) := by
  dsimp only
  let f : ℝ → ℝ := fun θ ↦ (s₁⁻¹ * s₂⁻¹ * Real.cos θ + s₂⁻¹ ^ 2) /
    (2 * (s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2 + 2 * s₁⁻¹ * s₂⁻¹ * Real.cos θ))
  have hden : ∀ θ, 2 * (s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2 + 2 * s₁⁻¹ * s₂⁻¹ * Real.cos θ) ≠ 0 := fun θ ↦ by
    have hpos := sq_pos_of_pos (norm_blochOffDiag_pos_of_ne hs₁ hs₂ hne θ)
    rw [norm_sq_blochOffDiag] at hpos; linarith
  have hlow : lowerBlochMode s₁ s₂ = signedBlochMode (-1) s₁ s₂ := by
    ext θ i; fin_cases i <;> simp [lowerBlochMode, signedBlochMode]
  refine ⟨by fun_prop (disch := exact hden _), ?_⟩
  rw [zakPhase_def, hlow, ← intervalIntegral.integral_const_mul,
    show (fun θ ↦ Complex.I * ⟪signedBlochMode (-1) s₁ s₂ θ,
      deriv (signedBlochMode (-1) s₁ s₂) θ⟫_ℂ) = fun θ ↦ ((f θ : ℝ) : ℂ) from
      funext (zak_integrand_signed_eq (by norm_num) hs₁ hs₂ hne),
    intervalIntegral.integral_ofReal]

/-- Exact quantization of the Zak phases (`0` for `0 < s₁ < s₂`, `π` for `0 < s₂ < s₁`) and
bulk-boundary index formula `J_j = (-1)^{j - 1} ∏_{k = 1}^j exp(i φ_k^{zak})` for both dimer
bands `j = 1, 2`. -/
theorem zakPhase_lowerBlochMode_and_index :
    (∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ < s₂ →
      zakPhase (lowerBlochMode s₁ s₂) = 0 ∧ zakPhase (upperBlochMode s₁ s₂) = 0 ∧
        (bulkTopologicalIndex (lowerBlochMode s₁ s₂ Real.pi).ofLp : ℂ) =
          Complex.exp (Complex.I * zakPhase (lowerBlochMode s₁ s₂)) ∧
        (bulkTopologicalIndex (upperBlochMode s₁ s₂ 0).ofLp : ℂ) =
          -Complex.exp (Complex.I * zakPhase (lowerBlochMode s₁ s₂)) *
            Complex.exp (Complex.I * zakPhase (upperBlochMode s₁ s₂))) ∧
    (∀ {s₁ s₂ : ℝ}, 0 < s₂ → s₂ < s₁ →
      zakPhase (lowerBlochMode s₁ s₂) = (Real.pi : ℂ) ∧
        zakPhase (upperBlochMode s₁ s₂) = (Real.pi : ℂ) ∧
        (bulkTopologicalIndex (lowerBlochMode s₁ s₂ Real.pi).ofLp : ℂ) =
          Complex.exp (Complex.I * zakPhase (lowerBlochMode s₁ s₂)) ∧
        (bulkTopologicalIndex (upperBlochMode s₁ s₂ 0).ofLp : ℂ) =
          -Complex.exp (Complex.I * zakPhase (lowerBlochMode s₁ s₂)) *
            Complex.exp (Complex.I * zakPhase (upperBlochMode s₁ s₂))) := by
  constructor
  · intro s₁ s₂ hs₁ hs₁₂
    have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
    obtain ⟨hf_cont, hzak_eq⟩ := zakPhase_lowerBlochMode_eq_integral hs₁ hs₂ hs₁₂.ne
    have hint : ∫ θ in (-Real.pi)..Real.pi, (s₁⁻¹ * s₂⁻¹ * Real.cos θ + s₂⁻¹ ^ 2) /
        (2 * (s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2 + 2 * s₁⁻¹ * s₂⁻¹ * Real.cos θ)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ hasDerivAt_half_arctan_ratio (inv_strictAnti₀ hs₁ hs₁₂) (inv_pos.mpr hs₂) θ)
        (hf_cont.intervalIntegrable _ _)]; simp
    have hzak : zakPhase (lowerBlochMode s₁ s₂) = 0 := by rw [hzak_eq, hint, Complex.ofReal_zero]
    have hzak2 : zakPhase (upperBlochMode s₁ s₂) = 0 := by
      rw [zakPhase_upperBlochMode_eq hs₁ hs₂ hs₁₂.ne, hzak]
    refine ⟨hzak, hzak2, ?_, ?_⟩
    · rw [hzak, (blochCellMirror_lower_band_edge_symmetry.1 hs₁ hs₁₂).2.2.1]; simp
    · rw [hzak, hzak2, (blochCellMirror_upper_band_edge_symmetry hs₁ hs₂).2]; simp
  · intro s₁ s₂ hs₂ hs₂₁
    have hs₁ : 0 < s₁ := hs₂.trans hs₂₁
    obtain ⟨hf_cont, hzak_eq⟩ := zakPhase_lowerBlochMode_eq_integral hs₁ hs₂ hs₂₁.ne'
    set a := s₁⁻¹; set b := s₂⁻¹
    let G : ℝ → ℝ := fun θ ↦
      (1 / 2 : ℝ) * θ - (1 / 2 : ℝ) * Real.arctan ((a * Real.sin θ) / (b + a * Real.cos θ))
    have hG_deriv : ∀ θ, HasDerivAt G ((a * b * Real.cos θ + b ^ 2) /
        (2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ))) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
      have h2 := hasDerivAt_half_arctan_ratio (inv_strictAnti₀ hs₂ hs₂₁) (inv_pos.mpr hs₁) θ
      have hden : a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ ≠ 0 := by
        have hpos := sq_pos_of_pos (norm_blochOffDiag_pos_of_ne hs₁ hs₂ hs₂₁.ne' θ)
        rw [norm_sq_blochOffDiag] at hpos; exact hpos.ne'
      have hcomm : b ^ 2 + a ^ 2 + 2 * b * a * Real.cos θ =
          a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ := by ring
      have heq : (1 / 2 : ℝ) -
          (b * a * Real.cos θ + a ^ 2) / (2 * (b ^ 2 + a ^ 2 + 2 * b * a * Real.cos θ)) =
          (a * b * Real.cos θ + b ^ 2) / (2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ)) := by
        rw [hcomm, sub_eq_iff_eq_add, ← add_div, eq_div_iff (mul_ne_zero two_ne_zero hden)]; ring
      exact heq ▸ h1.sub h2
    have hint : ∫ θ in (-Real.pi)..Real.pi, (a * b * Real.cos θ + b ^ 2) /
        (2 * (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ)) = Real.pi := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG_deriv θ)
        (hf_cont.intervalIntegrable _ _)]; simp [G]; ring
    have hzak : zakPhase (lowerBlochMode s₁ s₂) = (Real.pi : ℂ) := by rw [hzak_eq, hint]
    have hzak2 : zakPhase (upperBlochMode s₁ s₂) = (Real.pi : ℂ) := by
      rw [zakPhase_upperBlochMode_eq hs₁ hs₂ hs₂₁.ne', hzak]
    refine ⟨hzak, hzak2, ?_, ?_⟩
    · rw [hzak, (blochCellMirror_lower_band_edge_symmetry.2 hs₂ hs₂₁).2.2.1,
        mul_comm Complex.I, Complex.exp_pi_mul_I]; norm_num
    · rw [hzak, hzak2, (blochCellMirror_upper_band_edge_symmetry hs₁ hs₂).2,
        mul_comm Complex.I, Complex.exp_pi_mul_I]; norm_num

/-- Discrete cell-mirror operator `P^d` on `ℝ^{2k}` exchanging adjacent intra-dimer coordinates
`(2r, 2r + 1)` in each of the `k` unit cells. -/
def discreteCellMirror (k : ℕ) (v : Fin (2 * k) → ℝ) (i : Fin (2 * k)) : ℝ :=
  if he : Even i.1 then v ⟨i.1 + 1, by rw [Nat.even_iff] at he; omega⟩ else v ⟨i.1 - 1, by omega⟩
theorem discreteCellMirror_def (k : ℕ) (v : Fin (2 * k) → ℝ) :
    discreteCellMirror k v = fun i ↦ if he : Even i.1 then
      v ⟨i.1 + 1, by rw [Nat.even_iff] at he; omega⟩ else v ⟨i.1 - 1, by omega⟩ := by rfl
@[simp] theorem discreteCellMirror_apply (k : ℕ) (v : Fin (2 * k) → ℝ) (i : Fin (2 * k)) :
    discreteCellMirror k v i = if he : Even i.1 then
      v ⟨i.1 + 1, by rw [Nat.even_iff] at he; omega⟩ else v ⟨i.1 - 1, by omega⟩ := by rfl
private def cellSwapFun (k : ℕ) (i : Fin (2 * k)) : Fin (2 * k) :=
  if he : Even i.1 then ⟨i.1 + 1, by rw [Nat.even_iff] at he; omega⟩ else ⟨i.1 - 1, by omega⟩
private lemma cellSwapFun_involutive (k : ℕ) : Function.Involutive (cellSwapFun k) := fun i ↦ by
  by_cases he : Even i.1
  · have hne : ¬ Even (i.1 + 1) := by rw [Nat.even_iff] at he ⊢; omega
    simp [cellSwapFun, he, hne]
  · have he' : Even (i.1 - 1) := by rw [Nat.even_iff] at he ⊢; omega
    have hpos : 0 < i.1 := by rw [Nat.even_iff] at he; omega
    ext; simp [cellSwapFun, he, he', Nat.sub_add_cancel hpos]
private def cellSwapPerm (k : ℕ) : Equiv.Perm (Fin (2 * k)) := (cellSwapFun_involutive k).toPerm _
private lemma discreteCellMirror_eq_comp_perm (k : ℕ) (v : Fin (2 * k) → ℝ) :
    discreteCellMirror k v = v ∘ cellSwapPerm k := by
  ext i; simp only [discreteCellMirror_apply, Function.comp_apply, cellSwapPerm,
    Function.Involutive.coe_toPerm, cellSwapFun]; split_ifs <;> rfl

/-- `discreteCellMirror k` is an involution (`P^d (P^d v) = v`). -/
@[simp] theorem discreteCellMirror_involutive (k : ℕ) (v : Fin (2 * k) → ℝ) :
    discreteCellMirror k (discreteCellMirror k v) = v := by
  ext i; rw [discreteCellMirror_eq_comp_perm, discreteCellMirror_eq_comp_perm]
  simp [cellSwapPerm, cellSwapFun_involutive k i]

/-- `discreteCellMirror k` preserves the Euclidean `ℓ²` norm (`‖P^d v‖₂ = ‖v‖₂`). -/
theorem norm_discreteCellMirror (k : ℕ) (v : EuclideanSpace ℝ (Fin (2 * k))) :
    ‖(WithLp.toLp 2 (discreteCellMirror k v.ofLp) : EuclideanSpace ℝ (Fin (2 * k)))‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [discreteCellMirror_eq_comp_perm, Function.comp_apply]
  exact Equiv.sum_comp (cellSwapPerm k) fun i ↦ ‖v.ofLp i‖ ^ 2

/-- `discreteCellMirror k` is self-adjoint with respect to the Euclidean inner product. -/
theorem inner_discreteCellMirror (k : ℕ) (u v : EuclideanSpace ℝ (Fin (2 * k))) :
    ⟪u, WithLp.toLp 2 (discreteCellMirror k v.ofLp)⟫_ℝ =
      ⟪WithLp.toLp 2 (discreteCellMirror k u.ofLp), v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    discreteCellMirror_eq_comp_perm, Function.comp_apply]
  rw [← Equiv.sum_comp (cellSwapPerm k)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [cellSwapPerm, cellSwapFun_involutive k i, mul_comm]

/-- Discrete topological symmetry indicator `J^d(v) = ⟪v, P^d v⟫ / ‖v‖₂²` for finite chains of
`k` dimers. -/
noncomputable def discreteTopologicalIndicator (k : ℕ) (v : EuclideanSpace ℝ (Fin (2 * k))) : ℝ :=
  ⟪v, WithLp.toLp 2 (discreteCellMirror k v.ofLp)⟫_ℝ / ‖v‖ ^ 2
theorem discreteTopologicalIndicator_def (k : ℕ) (v : EuclideanSpace ℝ (Fin (2 * k))) :
    discreteTopologicalIndicator k v =
      ⟪v, WithLp.toLp 2 (discreteCellMirror k v.ofLp)⟫_ℝ / ‖v‖ ^ 2 := by rfl

/-- The discrete topological indicator always takes values in `[-1, 1]`. -/
theorem abs_discreteTopologicalIndicator_le_one (k : ℕ) (v : EuclideanSpace ℝ (Fin (2 * k))) :
    |discreteTopologicalIndicator k v| ≤ 1 := by
  rw [discreteTopologicalIndicator_def]; by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [abs_div, abs_of_pos hv_pos]; refine (div_le_one hv_pos).mpr ?_
    calc |⟪v, WithLp.toLp 2 (discreteCellMirror k v.ofLp)⟫_ℝ|
        ≤ ‖v‖ * ‖(WithLp.toLp 2 (discreteCellMirror k v.ofLp) :
            EuclideanSpace ℝ (Fin (2 * k)))‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ ^ 2 := by rw [norm_discreteCellMirror, sq]

/-- For a non-zero vector `v`, `discreteTopologicalIndicator k v = 1` if and only if `v` is
cell-mirror symmetric (`P^d v = v`). -/
theorem discreteTopologicalIndicator_eq_one_iff {k : ℕ}
    {v : EuclideanSpace ℝ (Fin (2 * k))} (hv : v ≠ 0) :
    discreteTopologicalIndicator k v = 1 ↔ discreteCellMirror k v.ofLp = v.ofLp := by
  rw [discreteTopologicalIndicator_def]
  set pv : EuclideanSpace ℝ (Fin (2 * k)) := WithLp.toLp 2 (discreteCellMirror k v.ofLp)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hdiff_sq : ‖v - pv‖ ^ 2 = 2 * (‖v‖ ^ 2 - ⟪v, pv⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_discreteCellMirror k v]; ring
  rw [div_eq_one_iff_eq hv_sq_pos.ne']
  refine ⟨fun hinner ↦ ?_, fun hmir ↦ ?_⟩
  · have h0 : ‖v - pv‖ ^ 2 = 0 := by rw [hdiff_sq, hinner, sub_self, mul_zero]
    exact (congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))).symm
  · rw [show pv = v from WithLp.ofLp_injective 2 hmir, real_inner_self_eq_norm_sq]

/-- For a non-zero vector `v`, `discreteTopologicalIndicator k v = -1` if and only if `v` is
cell-mirror antisymmetric (`P^d v = -v`). -/
theorem discreteTopologicalIndicator_eq_neg_one_iff {k : ℕ}
    {v : EuclideanSpace ℝ (Fin (2 * k))} (hv : v ≠ 0) :
    discreteTopologicalIndicator k v = -1 ↔ discreteCellMirror k v.ofLp = -v.ofLp := by
  rw [discreteTopologicalIndicator_def]
  set pv : EuclideanSpace ℝ (Fin (2 * k)) := WithLp.toLp 2 (discreteCellMirror k v.ofLp)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hadd_sq : ‖v + pv‖ ^ 2 = 2 * (‖v‖ ^ 2 + ⟪v, pv⟫_ℝ) := by
    rw [norm_add_sq_real, norm_discreteCellMirror k v]; ring
  rw [div_eq_iff hv_sq_pos.ne', neg_one_mul]
  refine ⟨fun hinner ↦ ?_, fun hmir ↦ ?_⟩
  · have h0 : ‖v + pv‖ ^ 2 = 0 := by rw [hadd_sq, hinner, add_neg_cancel, mul_zero]
    exact congrArg WithLp.ofLp
      (eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
  · rw [show pv = -v from WithLp.ofLp_injective 2 hmir, inner_neg_right,
      real_inner_self_eq_norm_sq]

/-! ## Concrete Non-Vacuity Integration Witness (`m = 1`, `N = 5`, `s₁ = 1`, `s₂ = 2`) -/

/-- Concrete `N = 5` (`m = 1`, `s₁ = 1`, `s₂ = 2`) defect-chain stability witness: for the
non-trivial spacing perturbation `εTilde = ![1 / 20, -1 / 20, 1 / 20, -1 / 20]`, all positivity
and band-gap thresholds of Section 6 hold simultaneously, and `1` is an exact eigenvalue of
`defectCapacitanceMatrix 1 1 2` with explicit localized interface profile `![1, 0, -2, 0, 1]`. -/
theorem defect_chain_stability_m1_witness :
    let εTilde : Fin (4 * 1) → ℝ := ![1 / 20, -(1 / 20), 1 / 20, -(1 / 20)]
    let v₀ : Fin (4 * 1 + 1) → ℝ := ![1, 0, -2, 0, 1]
    (∀ j, 0 < perturbedDefectSpacings 1 1 2 εTilde j) ∧
      0 < adjacentPerturbationBound (le_refl 1) (spacingReciprocalError 1 1 2 εTilde) ∧
      adjacentPerturbationBound (le_refl 1) (spacingReciprocalError 1 1 2 εTilde) <
        (1 / 2) * (1 / (1 : ℝ) - 1 / (2 : ℝ)) ∧
      defectCapacitanceMatrix 1 1 2 *ᵥ v₀ = (1 : ℝ) • v₀ := by
  let εTilde : Fin (4 * 1) → ℝ := ![1 / 20, -(1 / 20), 1 / 20, -(1 / 20)]
  refine ⟨fun j ↦ by
      fin_cases j <;> simp [perturbedDefectSpacings_apply, defectDimerSpacings_apply,
        Nat.even_iff] <;> norm_num,
    lt_of_lt_of_le (by simp [spacingReciprocalError_apply, defectDimerSpacings_apply,
        Nat.even_iff, εTilde]; norm_num)
      (abs_add_abs_le_adjacentPerturbationBound (le_refl 1)
        (spacingReciprocalError 1 1 2 εTilde) ⟨0, by decide⟩), ?_, ?_⟩
  · have h2 := two_mul_adjacentPerturbationBound_le_of_abs_le (m := 1) (le_refl 1)
      (s₁ := 1) (s₂ := 2) (η := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (εTilde := εTilde) fun j ↦ by fin_cases j <;> simp [εTilde]
    linarith
  · rw [defectCapacitanceMatrix_def, funext_iff]; intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases i <;> simp [capacitanceMatrix_apply, defectDimerSpacings_apply, Nat.even_iff]
    norm_num

end Papers.arxiv_2312_09667
