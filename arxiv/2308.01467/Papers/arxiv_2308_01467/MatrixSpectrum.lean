module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar F. Bandtlow, Wolfram Just, Julia
   Slipantschuk, "EDMD for expanding circle maps and their complex perturbations",
   arXiv:2308.01467, https://arxiv.org/abs/2308.01467, DOI:
   https://doi.org/10.1016/j.acha.2024.101690. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusHardy.DualOperators
public import PaperLib.Analysis.Complex.AnnulusHardy.Functionals
public import PaperLib.Analysis.Spectral.CompactNormPerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# EDMD Matrix, Finite-Rank Operator, and Spectral Inclusion for Circle Collocation

This module formalizes the finite-dimensional extended dynamic mode decomposition (EDMD) matrices,
their collocation identification under equidistant unit-circle quadrature, the finite-rank
approximation operator $C_{\tau; m, n}$ on `Complex.AnnulusDualHardySpace r`, the canonical
Laurent-polynomial intertwiner $J_n$, the exact spectral correspondence with zero adjoined, and the
Hadamard determinant lower-eigenvalue bound for
O. F. Bandtlow, W. Just, and J. Slipantschuk, *EDMD for expanding circle maps and their complex
perturbations* (`arXiv:2308.01467`, `mistwon_final.tex`).

## Main declarations

- **Observables, nodes, quadrature means, and EDMD matrices**:
  - `edmdObservable`, `edmdNode`, `testFn`, `unitCircleMean`, `quadratureMean`.
  - `unitCircleMean_eq_unitCircleMeanCLM`, `quadratureMean_eq_quadratureFunctionalCLM`.
  - `edmdGramG`, `edmdGramH`, `edmdMatrix`, `collocationMatrix`.
  - `edmdGramG_eq_collocationMatrix`, `edmdGramH_eq_one`, `edmdMatrix_eq_collocationMatrix`.
- **Finite-rank operator $C_{\tau; m, n}$ and intertwining $J_n$**:
  - `edmdOpMatrix`, `edmdApproxOp`, `inner_onb_edmdApproxOp_onb`,
    `edmdOpMatrix_eq_conj_transpose`, `spectrum_edmdOpMatrix`.
  - `laurentLiftOp`, `norm_sq_laurentLiftOp`, `laurentLiftOp_injective`,
    `range_laurentLiftOp_eq_finiteModeSubmodule`, `laurentLiftOp_comp_transpose`,
    `laurentLiftOp_mem_iteratedKernel_iff`, `map_ker_pow_transpose_eq_iteratedKernel`.
- **Exact spectrum relation and Hadamard eigenvalue bound**:
  - `zero_mem_spectrum_matrixToDualHardyOp`, `spectrum_matrixToDualHardyOp_sdiff_zero`,
    `spectrum_edmdApproxOp_sdiff_zero`, `spectrum_edmdApproxOp_eq`.
  - `exists_mem_spectrum_matrix_norm_le_of_col_bounds`,
    `exists_mem_spectrum_collocationMatrix_norm_le`.

## Source correspondence

Corresponds to `mistwon_final.tex` (arXiv:2308.01467):
- Section 1 (`lines 183–198`, `\eqref{eq:M}`, and `lines 293–318`, `\label{thm:intro}`):
  `edmdObservable`, `edmdNode`, `edmdGramG`, `edmdGramH`, `edmdMatrix`.
- Section 2 (`lines 612–625`, `\eqref{eq:Mdef}`): `testFn`, `unitCircleMean`, `quadratureMean`,
  `collocationMatrix`.
- Section 2 (`lines 743–753`, `\eqref{eq:CsimM}`): `edmdOpMatrix`, `edmdApproxOp`,
  `inner_onb_edmdApproxOp_onb`, `edmdOpMatrix_eq_conj_transpose`, `spectrum_edmdOpMatrix`,
  `zero_mem_spectrum_matrixToDualHardyOp`, `spectrum_matrixToDualHardyOp_sdiff_zero`,
  `spectrum_edmdApproxOp_sdiff_zero`, `spectrum_edmdApproxOp_eq`.
- Section 2 (`lines 853–896`, `\label{thm:main2}` proof preamble): `edmdGramH_eq_one`,
  `edmdMatrix_eq_collocationMatrix`, `laurentLiftOp`, `norm_sq_laurentLiftOp`,
  `laurentLiftOp_injective`, `range_laurentLiftOp_eq_finiteModeSubmodule`,
  `laurentLiftOp_comp_transpose`, `laurentLiftOp_mem_iteratedKernel_iff`,
  `map_ker_pow_transpose_eq_iteratedKernel`.
- Quantitative spectral inclusion via Hadamard's determinant bound:
  `exists_mem_spectrum_matrix_norm_le_of_col_bounds`,
  `exists_mem_spectrum_collocationMatrix_norm_le`.
-/

@[expose] public section

noncomputable section

open Complex InnerProductSpace
open scoped BigOperators Matrix

namespace Papers.arxiv_2308_01467

/-! ### 1. Observables, Equidistant Nodes, Quadrature, and EDMD Matrices -/

section ObservablesAndMatrices

/-- The `k`-th Laurent monomial observable `z ↦ z ^ k` used in EDMD. -/
def edmdObservable (k : ℤ) (z : ℂ) : ℂ := z ^ k

/-- Definitional unfolding of `edmdObservable`. -/
theorem edmdObservable_def (k : ℤ) (z : ℂ) : edmdObservable k z = z ^ k := rfl

@[simp]
theorem edmdObservable_apply (k : ℤ) (z : ℂ) : edmdObservable k z = z ^ k := rfl

/-- The `j`-th equidistant quadrature node `exp ((2 * π * j / m + α) * I)` on the unit circle. -/
def edmdNode (m : ℕ) (α : ℝ) (j : ℕ) : ℂ := AnnulusHardySpace.quadNode m α j

/-- Definitional unfolding of `edmdNode`. -/
theorem edmdNode_def (m : ℕ) (α : ℝ) (j : ℕ) :
    edmdNode m α j = AnnulusHardySpace.quadNode m α j := rfl

private lemma edmdNode_eq_exp (m : ℕ) (α : ℝ) (j : ℕ) :
    edmdNode m α j =
      Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) + α : ℝ) : ℂ) * Complex.I) := rfl

private lemma norm_edmdNode (m : ℕ) (α : ℝ) (j : ℕ) : ‖edmdNode m α j‖ = 1 := by
  rw [edmdNode_eq_exp, Complex.norm_exp_ofReal_mul_I]

private lemma star_edmdNode_zpow (m : ℕ) (α : ℝ) (j : ℕ) (l : ℤ) :
    star (edmdNode m α j ^ l) = edmdNode m α j ^ (-l) := by
  have hmul : edmdNode m α j * star (edmdNode m α j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_edmdNode]
    norm_num
  have hstar : star (edmdNode m α j) = (edmdNode m α j)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [Complex.star_def, map_zpow₀, ← Complex.star_def, hstar, inv_zpow', zpow_neg]

/-- Collocation test function `f_{τ; k, l}(z) = τ(z) ^ k * z ^ (-l)`. -/
def testFn (τ : ℂ → ℂ) (k l : ℤ) (z : ℂ) : ℂ := τ z ^ k * z ^ (-l)

/-- Definitional unfolding of `testFn`. -/
theorem testFn_def (τ : ℂ → ℂ) (k l : ℤ) (z : ℂ) :
    testFn τ k l z = τ z ^ k * z ^ (-l) := rfl

@[simp]
theorem testFn_apply (τ : ℂ → ℂ) (k l : ℤ) (z : ℂ) :
    testFn τ k l z = τ z ^ k * z ^ (-l) := rfl

/-- Unit-circle integration functional `L(f) = (2 * π)⁻¹ * ∫ θ in 0..2π, f (exp (θ * I))`. -/
def unitCircleMean (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding of `unitCircleMean`. -/
theorem unitCircleMean_def (f : ℂ → ℂ) :
    unitCircleMean f =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp ((θ : ℂ) * Complex.I)) := rfl

/-- On `AnnulusHardySpace r` (`0 < r < 1`), `unitCircleMean f` agrees with
`AnnulusHardySpace.unitCircleMeanCLM hr0 hr1 f`. -/
theorem unitCircleMean_eq_unitCircleMeanCLM {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    unitCircleMean f = AnnulusHardySpace.unitCircleMeanCLM hr0 hr1 f := by
  rw [unitCircleMean_def, AnnulusHardySpace.unitCircleMeanCLM_apply]

/-- Discrete `m`-point trapezoidal quadrature mean `L_m(f)` at nodes `edmdNode m α j`. -/
def quadratureMean (m : ℕ) (α : ℝ) (f : ℂ → ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, f (edmdNode m α j)

/-- Definitional unfolding of `quadratureMean`. -/
theorem quadratureMean_def (m : ℕ) (α : ℝ) (f : ℂ → ℂ) :
    quadratureMean m α f = (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, f (edmdNode m α j) := rfl

/-- On `AnnulusHardySpace r` (`0 < r < 1`, `0 < m`), `quadratureMean m α f` agrees with
`AnnulusHardySpace.quadratureFunctionalCLM hr0 hr1 m hm α f`. -/
theorem quadratureMean_eq_quadratureFunctionalCLM {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (m : ℕ) (hm : 0 < m) (α : ℝ) (f : AnnulusHardySpace r) :
    quadratureMean m α f = AnnulusHardySpace.quadratureFunctionalCLM hr0 hr1 m hm α f := by
  rw [quadratureMean_def, AnnulusHardySpace.quadratureFunctionalCLM_apply]
  congr 1

private lemma edmdNode_zpow (m : ℕ) (α : ℝ) (j : ℕ) (k : ℤ) :
    edmdNode m α j ^ k =
      Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I) *
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) ^ j := by
  rw [edmdNode_eq_exp, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma quadratureMean_zpow {m : ℕ} (hm : 0 < m) (α : ℝ) (k : ℤ) :
    quadratureMean m α (fun z ↦ z ^ k) =
      if (m : ℤ) ∣ k then Complex.exp (((k : ℤ) : ℂ) * (α : ℂ) * Complex.I) else 0 := by
  rw [quadratureMean_def]
  simp_rw [edmdNode_zpow m α _ k, ← Finset.mul_sum]
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hw1 : w = 1 := by
      dsimp only [w]
      have harg : 2 * Real.pi * Complex.I * (((m : ℤ) * q : ℤ) : ℂ) / (m : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hw1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_left_comm, inv_mul_cancel₀ hmC, mul_one]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨q, hq⟩ := hw1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hq' : (k : ℂ) / (m : ℂ) = (q : ℂ) := mul_left_cancel₀ h2pi <| by
        calc
          (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (m : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hkq : (k : ℂ) = ((q * (m : ℤ) : ℤ) : ℂ) := by
        push_cast; exact (div_eq_iff hmC).mp hq'
      exact hdiv ⟨q, by rw [Int.cast_injective hkq, mul_comm]⟩
    have hwm : w ^ m = 1 := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := mul_geom_sum w m
    rw [hwm, sub_self] at hgeom
    simp [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)]

/-- Shifted EDMD Gram matrix `G_{k, l} = m⁻¹ ∑ j, ψ_k(τ(z^(j))) * star (ψ_l(z^(j)))` indexed by
`Finset.Ioo (-n) n`. -/
def edmdGramG (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ :=
  Matrix.of fun k l ↦
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
      edmdObservable k.1 (τ (edmdNode m α j)) * star (edmdObservable l.1 (edmdNode m α j))

/-- Definitional unfolding of `edmdGramG`. -/
theorem edmdGramG_def (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    edmdGramG τ m α n =
      Matrix.of fun k l ↦
        (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
          edmdObservable k.1 (τ (edmdNode m α j)) * star (edmdObservable l.1 (edmdNode m α j)) :=
  rfl

@[simp]
theorem edmdGramG_apply (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ)
    (k l : Finset.Ioo (-(n : ℤ)) (n : ℤ)) :
    edmdGramG τ m α n k l =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        edmdObservable k.1 (τ (edmdNode m α j)) * star (edmdObservable l.1 (edmdNode m α j)) :=
  rfl

/-- Observable EDMD Gram matrix `H_{k, l} = m⁻¹ ∑ j, ψ_k(z^(j)) * star (ψ_l(z^(j)))` indexed by
`Finset.Ioo (-n) n`. -/
def edmdGramH (m : ℕ) (α : ℝ) (n : ℕ) :
    Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ :=
  Matrix.of fun k l ↦
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
      edmdObservable k.1 (edmdNode m α j) * star (edmdObservable l.1 (edmdNode m α j))

/-- Definitional unfolding of `edmdGramH`. -/
theorem edmdGramH_def (m : ℕ) (α : ℝ) (n : ℕ) :
    edmdGramH m α n =
      Matrix.of fun k l ↦
        (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
          edmdObservable k.1 (edmdNode m α j) * star (edmdObservable l.1 (edmdNode m α j)) := rfl

@[simp]
theorem edmdGramH_apply (m : ℕ) (α : ℝ) (n : ℕ) (k l : Finset.Ioo (-(n : ℤ)) (n : ℤ)) :
    edmdGramH m α n k l =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        edmdObservable k.1 (edmdNode m α j) * star (edmdObservable l.1 (edmdNode m α j)) := rfl

/-- EDMD matrix `M = G * H⁻¹` on `Finset.Ioo (-n) n`. -/
def edmdMatrix (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ :=
  edmdGramG τ m α n * (edmdGramH m α n)⁻¹

/-- Definitional unfolding of `edmdMatrix`. -/
theorem edmdMatrix_def (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    edmdMatrix τ m α n = edmdGramG τ m α n * (edmdGramH m α n)⁻¹ := rfl

/-- Collocation matrix `M_{τ; m, n} = (L_m(f_{τ; k, l}))_{k, l}` indexed by
`Finset.Ioo (-n) n`. -/
def collocationMatrix (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ :=
  Matrix.of fun k l ↦ quadratureMean m α (testFn τ k.1 l.1)

/-- Definitional unfolding of `collocationMatrix`. -/
theorem collocationMatrix_def (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    collocationMatrix τ m α n = Matrix.of fun k l ↦ quadratureMean m α (testFn τ k.1 l.1) := rfl

@[simp]
theorem collocationMatrix_apply (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ)
    (k l : Finset.Ioo (-(n : ℤ)) (n : ℤ)) :
    collocationMatrix τ m α n k l = quadratureMean m α (testFn τ k.1 l.1) := rfl

/-- The shifted EDMD Gram matrix `edmdGramG τ m α n` coincides identically with
`collocationMatrix τ m α n`. -/
theorem edmdGramG_eq_collocationMatrix (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    edmdGramG τ m α n = collocationMatrix τ m α n := by
  ext k l
  rw [edmdGramG_apply, collocationMatrix_apply, quadratureMean_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edmdObservable_apply, edmdObservable_apply, testFn_apply, star_edmdNode_zpow]

/-- Whenever `0 < m`, `1 ≤ n`, and `2 * n - 1 ≤ m`, the observable Gram matrix `edmdGramH m α n`
equals the identity matrix `1`. -/
theorem edmdGramH_eq_one (m : ℕ) (α : ℝ) (n : ℕ) (hm : 0 < m) (hn : 1 ≤ n)
    (hmn : 2 * n - 1 ≤ m) :
    edmdGramH m α n = 1 := by
  have h2n_pos : 1 ≤ 2 * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n (by norm_num))
  have hmnZ : 2 * (n : ℤ) - 1 ≤ (m : ℤ) := by
    have hcast : ((2 * n - 1 : ℕ) : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hmn
    rwa [Nat.cast_sub h2n_pos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
  ext k l
  have hk := Finset.mem_Ioo.mp k.2
  have hl := Finset.mem_Ioo.mp l.2
  have hsum : edmdGramH m α n k l = quadratureMean m α (fun z ↦ z ^ (k.1 - l.1)) := by
    rw [edmdGramH_apply, quadratureMean_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [edmdObservable_apply, edmdObservable_apply, star_edmdNode_zpow]
    have hne : edmdNode m α j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_edmdNode]; exact one_ne_zero)
    rw [← zpow_add₀ hne, sub_eq_add_neg]
  rw [hsum, quadratureMean_zpow hm α (k.1 - l.1), Matrix.one_apply]
  have hdiff_lt : (k.1 - l.1).natAbs < m := by omega
  by_cases hkl : k = l
  · subst hkl; simp
  · have hk_ne : k.1 - l.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hkl (Subtype.ext h)
    have hndiv : ¬ (m : ℤ) ∣ (k.1 - l.1) := by
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun hq0 ↦ hk_ne (by rw [hq, hq0, mul_zero])
      have habs : m ≤ (k.1 - l.1).natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right m (Int.natAbs_pos.mpr hq0)
      omega
    simp [hkl, hndiv]

/-- Whenever `0 < m`, `1 ≤ n`, and `2 * n - 1 ≤ m`, the EDMD matrix `edmdMatrix τ m α n` equals
the collocation matrix `collocationMatrix τ m α n`. -/
theorem edmdMatrix_eq_collocationMatrix (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) (hm : 0 < m)
    (hn : 1 ≤ n) (hmn : 2 * n - 1 ≤ m) :
    edmdMatrix τ m α n = collocationMatrix τ m α n := by
  rw [edmdMatrix_def, edmdGramG_eq_collocationMatrix, edmdGramH_eq_one m α n hm hn hmn,
    inv_one, Matrix.mul_one]

end ObservablesAndMatrices

/-! ### 2. Finite-Rank Operator `C_{\tau; m, n}` and Intertwining `J_n` -/

section FiniteRankOperatorAndIntertwiner

/-- Matrix entries of the finite-rank EDMD approximation operator `C_{τ; m, n}` in the
orthonormal basis `onb hr0` on `Finset.Ioo (-n) n`. -/
def edmdOpMatrix (τ : ℂ → ℂ) (r : ℝ) (m : ℕ) (α : ℝ) (n : ℕ) :
    Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ :=
  Matrix.of fun l k ↦
    (r : ℂ) ^ (l.1.natAbs : ℤ) * (r : ℂ) ^ (-(k.1.natAbs : ℤ)) * collocationMatrix τ m α n k l

/-- Definitional unfolding of `edmdOpMatrix`. -/
theorem edmdOpMatrix_def (τ : ℂ → ℂ) (r : ℝ) (m : ℕ) (α : ℝ) (n : ℕ) :
    edmdOpMatrix τ r m α n =
      Matrix.of fun l k ↦
        (r : ℂ) ^ (l.1.natAbs : ℤ) * (r : ℂ) ^ (-(k.1.natAbs : ℤ)) *
          collocationMatrix τ m α n k l := rfl

@[simp]
theorem edmdOpMatrix_apply (τ : ℂ → ℂ) (r : ℝ) (m : ℕ) (α : ℝ) (n : ℕ)
    (l k : Finset.Ioo (-(n : ℤ)) (n : ℤ)) :
    edmdOpMatrix τ r m α n l k =
      (r : ℂ) ^ (l.1.natAbs : ℤ) * (r : ℂ) ^ (-(k.1.natAbs : ℤ)) *
        collocationMatrix τ m α n k l := rfl

/-- The finite-rank EDMD approximation operator `C_{τ; m, n}` on `AnnulusDualHardySpace r`
(`0 < r`), built from `edmdOpMatrix` via `matrixToDualHardyOp`. -/
def edmdApproxOp {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
  AnnulusDualHardySpace.matrixToDualHardyOp hr0 n (edmdOpMatrix τ r m α n)

/-- Definitional unfolding of `edmdApproxOp`. -/
theorem edmdApproxOp_def {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    edmdApproxOp hr0 τ m α n =
      AnnulusDualHardySpace.matrixToDualHardyOp hr0 n (edmdOpMatrix τ r m α n) := rfl

/-- Matrix-entry identity `⟪e_l^c, C_{τ; m, n} e_k^c⟫ = r^{|l| - |k|} L_m(f_{τ; k, l})` for
`|k|, |l| < n`, and `0` outside. -/
theorem inner_onb_edmdApproxOp_onb {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ)
    (l k : ℤ) :
    ⟪AnnulusDualHardySpace.onb hr0 l,
      edmdApproxOp hr0 τ m α n (AnnulusDualHardySpace.onb hr0 k)⟫_ℂ =
      if hl : l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) then
        if hk : k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) then
          (r : ℂ) ^ (l.natAbs : ℤ) * (r : ℂ) ^ (-(k.natAbs : ℤ)) *
            collocationMatrix τ m α n ⟨k, hk⟩ ⟨l, hl⟩
        else 0
      else 0 := by
  rw [edmdApproxOp_def, AnnulusDualHardySpace.inner_onb_matrixToDualHardyOp_onb]
  split_ifs with hl hk <;> simp

/-- Diagonal conjugation identity `edmdOpMatrix τ r m α n = D * Mᵀ * D⁻¹` for `0 < r`, where
`D = diagonal (k ↦ r ^ |k|)` and `M = collocationMatrix τ m α n`. -/
theorem edmdOpMatrix_eq_conj_transpose {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ)
    (n : ℕ) :
    edmdOpMatrix τ r m α n =
      (Matrix.diagonal fun k : Finset.Ioo (-(n : ℤ)) (n : ℤ) ↦ (r : ℂ) ^ k.1.natAbs) *
        (collocationMatrix τ m α n)ᵀ *
        (Matrix.diagonal fun k : Finset.Ioo (-(n : ℤ)) (n : ℤ) ↦ (r : ℂ) ^ k.1.natAbs)⁻¹ := by
  let d : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ := fun k ↦ (r : ℂ) ^ k.1.natAbs
  have hd_ne : ∀ k, d k ≠ 0 := fun k ↦ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun k ↦ (d k)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hd_ne]
  rw [hinv]
  ext l k
  rw [edmdOpMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    zpow_neg, zpow_natCast, zpow_natCast]
  dsimp only [d]
  ring

/-- For `0 < r`, `edmdOpMatrix τ r m α n` and `collocationMatrix τ m α n` have identical spectra.
-/
theorem spectrum_edmdOpMatrix {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    spectrum ℂ (edmdOpMatrix τ r m α n) = spectrum ℂ (collocationMatrix τ m α n) := by
  let d : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ := fun k ↦ (r : ℂ) ^ k.1.natAbs
  have hunit : IsUnit (Matrix.diagonal d) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun k ↦
      isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')))
  let u := hunit.unit
  have hconj : edmdOpMatrix τ r m α n =
      (u : Matrix _ _ ℂ) * (collocationMatrix τ m α n)ᵀ *
        ((u⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) := by
    rw [Matrix.coe_units_inv, hunit.unit_spec]
    exact edmdOpMatrix_eq_conj_transpose hr0 τ m α n
  rw [hconj, spectrum.units_conjugate, Matrix.spectrum_transpose]

/-- Canonical Laurent-polynomial lifting operator `J_n : ℂ^{Ioo (-n) n} → H^2(A_r^c)` sending
`ξ ↦ ∑ |k| < n, ξ_k z ^ k`. -/
def laurentLiftOp (r : ℝ) (n : ℕ) :
    (Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) →ₗ[ℂ] AnnulusDualHardySpace r where
  toFun ξ :=
    ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
      ξ k • AnnulusDualHardySpace.ofLaurentPolynomial r (LaurentPolynomial.T k.1)
  map_add' ξ η := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum]

/-- Definitional unfolding of `laurentLiftOp`. -/
theorem laurentLiftOp_def (r : ℝ) (n : ℕ) (ξ : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) :
    laurentLiftOp r n ξ =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
        ξ k • AnnulusDualHardySpace.ofLaurentPolynomial r (LaurentPolynomial.T k.1) := rfl

@[simp]
theorem laurentLiftOp_apply (r : ℝ) (n : ℕ) (ξ : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) :
    laurentLiftOp r n ξ =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
        ξ k • AnnulusDualHardySpace.ofLaurentPolynomial r (LaurentPolynomial.T k.1) := rfl

private lemma norm_sq_sum_smul_onb {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0 < r)
    (f : ι → ℤ) (hf : Function.Injective f) (c : ι → ℂ) :
    ‖∑ i : ι, c i • AnnulusDualHardySpace.onb hr0 (f i)‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    AnnulusDualHardySpace.inner_onb_onb]
  have hsum :
      (∑ i : ι, ∑ j : ι, (starRingEnd ℂ) (c i) * (c j * if f i = f j then 1 else 0)) =
        ∑ i : ι, (starRingEnd ℂ) (c i) * c i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : f i ≠ f j := fun h ↦ hji (hf h).symm
      simp [hne]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.conj_mul', RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Weighted Euclidean norm identity `‖J_n ξ‖ ^ 2 = ∑ |k| < n, |ξ_k| ^ 2 r^{2 |k|}` for
`0 < r`. -/
theorem norm_sq_laurentLiftOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (ξ : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) :
    ‖laurentLiftOp r n ξ‖ ^ 2 =
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖ξ k‖ ^ 2 * r ^ (2 * k.1.natAbs) := by
  rw [laurentLiftOp_apply]
  have hsum :
      (∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
          ξ k • AnnulusDualHardySpace.ofLaurentPolynomial r (LaurentPolynomial.T k.1)) =
        ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
          (ξ k * (r : ℂ) ^ k.1.natAbs) • AnnulusDualHardySpace.onb hr0 k.1 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [AnnulusDualHardySpace.ofLaurentPolynomial_T_eq_smul_onb hr0, smul_smul]
  rw [hsum, norm_sq_sum_smul_onb hr0 Subtype.val Subtype.coe_injective]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow, ← pow_mul,
    mul_comm k.1.natAbs 2]

/-- For `0 < r`, the lifting operator `laurentLiftOp r n` is injective. -/
theorem laurentLiftOp_injective {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    Function.Injective (laurentLiftOp r n) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hsq : ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖ξ k‖ ^ 2 * r ^ (2 * k.1.natAbs) = 0 := by
    rw [← norm_sq_laurentLiftOp hr0 n ξ, hξ, norm_zero, sq, mul_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)).mp hsq
  ext k
  have hk := mul_eq_zero.mp (hterm k (Finset.mem_univ k))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hk.resolve_right (pow_ne_zero _ hr0.ne')))

private lemma finiteModeSubmodule_eq_span (r : ℝ) (n : ℕ) :
    AnnulusDualHardySpace.finiteModeSubmodule r n =
      Submodule.span ℂ
        ((fun k : ℤ ↦ AnnulusDualHardySpace.ofLaurentPolynomial r (LaurentPolynomial.T k)) ''
          (Finset.Ioo (-(n : ℤ)) (n : ℤ) : Set ℤ)) := rfl

/-- The range of `laurentLiftOp r n` equals `AnnulusDualHardySpace.finiteModeSubmodule r n`. -/
theorem range_laurentLiftOp_eq_finiteModeSubmodule (r : ℝ) (n : ℕ) :
    LinearMap.range (laurentLiftOp r n) = AnnulusDualHardySpace.finiteModeSubmodule r n := by
  rw [finiteModeSubmodule_eq_span]
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    rw [laurentLiftOp_apply]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    classical
    refine ⟨fun j ↦ if j = ⟨k, hk⟩ then 1 else 0, ?_⟩
    rw [laurentLiftOp_apply, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk'; exact (hk' (Finset.mem_univ _)).elim

/-- Intertwining identity `J_n (M_{τ; m, n}ᵀ *ᵥ ξ) = C_{τ; m, n} (J_n ξ)` for `0 < r`. -/
theorem laurentLiftOp_comp_transpose {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ)
    (n : ℕ) (ξ : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) :
    laurentLiftOp r n ((collocationMatrix τ m α n)ᵀ *ᵥ ξ) =
      edmdApproxOp hr0 τ m α n (laurentLiftOp r n ξ) := by
  have hpow : ∀ k : ℤ, (r : ℂ) ^ k.natAbs * (r : ℂ) ^ (-(k.natAbs : ℤ)) = 1 := fun k ↦ by
    rw [zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne'))]
  calc
    laurentLiftOp r n ((collocationMatrix τ m α n)ᵀ *ᵥ ξ)
        = ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
            ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
              (collocationMatrix τ m α n k l * ξ k * (r : ℂ) ^ l.1.natAbs) •
                AnnulusDualHardySpace.onb hr0 l.1 := by
          rw [laurentLiftOp_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [AnnulusDualHardySpace.ofLaurentPolynomial_T_eq_smul_onb hr0, smul_smul,
            Matrix.mulVec, dotProduct]
          dsimp only [Matrix.transpose_apply]
          rw [Finset.sum_mul, Finset.sum_smul]
    _ = ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
          ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
            (ξ k * (r : ℂ) ^ k.1.natAbs * edmdOpMatrix τ r m α n l k) •
              AnnulusDualHardySpace.onb hr0 l.1 := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [edmdOpMatrix_apply, zpow_natCast]
          calc
            collocationMatrix τ m α n k l * ξ k * (r : ℂ) ^ l.1.natAbs
                = (ξ k * collocationMatrix τ m α n k l * (r : ℂ) ^ l.1.natAbs) *
                    ((r : ℂ) ^ k.1.natAbs * (r : ℂ) ^ (-(k.1.natAbs : ℤ))) := by
                  rw [hpow, mul_one]; ring
            _ = ξ k * (r : ℂ) ^ k.1.natAbs *
                  ((r : ℂ) ^ l.1.natAbs * (r : ℂ) ^ (-(k.1.natAbs : ℤ)) *
                    collocationMatrix τ m α n k l) := by ring
    _ = edmdApproxOp hr0 τ m α n (laurentLiftOp r n ξ) := by
          rw [laurentLiftOp_apply, map_sum, edmdApproxOp_def, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [AnnulusDualHardySpace.ofLaurentPolynomial_T_eq_smul_onb hr0, smul_smul,
            map_smul, AnnulusDualHardySpace.matrixToDualHardyOp_onb, dite_eq_left k.2,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]

private lemma laurentLiftOp_comp_shifted_pow {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ)
    (n : ℕ) (lam : ℂ) (ν : ℕ) (ξ : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) :
    laurentLiftOp r n (((Matrix.toLin' (lam • 1 - (collocationMatrix τ m α n)ᵀ)) ^ ν) ξ) =
      (ContinuousLinearMap.shiftedCLM (edmdApproxOp hr0 τ m α n) lam ^ ν)
        (laurentLiftOp r n ξ) := by
  have hstep : ∀ η : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ,
      laurentLiftOp r n (Matrix.toLin' (lam • 1 - (collocationMatrix τ m α n)ᵀ) η) =
        ContinuousLinearMap.shiftedCLM (edmdApproxOp hr0 τ m α n) lam (laurentLiftOp r n η) :=
    fun η ↦ by
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        map_sub, map_smul, laurentLiftOp_comp_transpose hr0,
        ContinuousLinearMap.shiftedCLM_apply]
  induction ν generalizing ξ with
  | zero => simp
  | succ ν ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hstep, ih]

/-- For every `lam : ℂ`, `ν : ℕ`, and `ξ`, `J_n ξ` belongs to the `ν`-th iterated kernel of
`C_{τ; m, n}` at `lam` if and only if `ξ` belongs to the kernel of
`(lam • 1 - M_{τ; m, n}ᵀ) ^ ν`. -/
theorem laurentLiftOp_mem_iteratedKernel_iff {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ)
    (n : ℕ) (lam : ℂ) (ν : ℕ) (ξ : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ) :
    laurentLiftOp r n ξ ∈
        ContinuousLinearMap.iteratedKernel (edmdApproxOp hr0 τ m α n) lam ν ↔
      ξ ∈ LinearMap.ker ((Matrix.toLin' (lam • 1 - (collocationMatrix τ m α n)ᵀ)) ^ ν) := by
  rw [ContinuousLinearMap.mem_iteratedKernel_iff, LinearMap.mem_ker,
    ← laurentLiftOp_comp_shifted_pow hr0 τ m α n lam ν ξ]
  exact ⟨fun h ↦ laurentLiftOp_injective hr0 n (h.trans (map_zero (laurentLiftOp r n)).symm),
    fun h ↦ by rw [h, map_zero]⟩

private lemma edmdApproxOp_mem_finiteModeSubmodule {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ)
    (α : ℝ) (n : ℕ) (f : AnnulusDualHardySpace r) :
    edmdApproxOp hr0 τ m α n f ∈ AnnulusDualHardySpace.finiteModeSubmodule r n := by
  rw [edmdApproxOp_def, AnnulusDualHardySpace.matrixToDualHardyOp_apply,
    AnnulusDualHardySpace.finiteModeSubmodule_eq_span_onb hr0]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l.1, l.2, rfl⟩)

private lemma mem_finiteModeSubmodule_of_mem_iteratedKernel {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ)
    (m : ℕ) (α : ℝ) (n : ℕ) {lam : ℂ} (hlam : lam ≠ 0) (ν : ℕ) {w : AnnulusDualHardySpace r}
    (hw : w ∈ ContinuousLinearMap.iteratedKernel (edmdApproxOp hr0 τ m α n) lam ν) :
    w ∈ AnnulusDualHardySpace.finiteModeSubmodule r n := by
  induction ν generalizing w with
  | zero =>
    rw [ContinuousLinearMap.iteratedKernel_zero, Submodule.mem_bot] at hw
    subst hw
    exact Submodule.zero_mem _
  | succ ν ih =>
    let C := edmdApproxOp hr0 τ m α n
    have hv_ker : ContinuousLinearMap.shiftedCLM C lam w ∈
        ContinuousLinearMap.iteratedKernel C lam ν := by
      rw [ContinuousLinearMap.mem_iteratedKernel_iff] at hw ⊢
      rwa [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hw
    have hv_mem := ih hv_ker
    have hCw_mem := edmdApproxOp_mem_finiteModeSubmodule hr0 τ m α n w
    have hlam_w : lam • w ∈ AnnulusDualHardySpace.finiteModeSubmodule r n := by
      have heq : lam • w = ContinuousLinearMap.shiftedCLM C lam w + C w := by
        rw [ContinuousLinearMap.shiftedCLM_apply]; abel
      rw [heq]
      exact Submodule.add_mem _ hv_mem hCw_mem
    have hw_eq : w = lam⁻¹ • (lam • w) := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ hlam_w

/-- For any nonzero `lam : ℂ` and `ν : ℕ`, `laurentLiftOp r n` maps the generalized eigenspace
`ker ((lam • 1 - M_{τ; m, n}ᵀ) ^ ν)` onto `iteratedKernel (edmdApproxOp hr0 τ m α n) lam ν`. -/
theorem map_ker_pow_transpose_eq_iteratedKernel {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ)
    (α : ℝ) (n : ℕ) {lam : ℂ} (hlam : lam ≠ 0) (ν : ℕ) :
    laurentLiftOp r n ''
        (LinearMap.ker ((Matrix.toLin' (lam • 1 - (collocationMatrix τ m α n)ᵀ)) ^ ν) :
          Set _) =
      (ContinuousLinearMap.iteratedKernel (edmdApproxOp hr0 τ m α n) lam ν : Set _) := by
  ext w
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact (laurentLiftOp_mem_iteratedKernel_iff hr0 τ m α n lam ν ξ).mpr hξ
  · intro hw
    have hw_sub : w ∈ AnnulusDualHardySpace.finiteModeSubmodule r n :=
      mem_finiteModeSubmodule_of_mem_iteratedKernel hr0 τ m α n hlam ν hw
    rw [← range_laurentLiftOp_eq_finiteModeSubmodule r n, LinearMap.mem_range] at hw_sub
    obtain ⟨ξ, rfl⟩ := hw_sub
    exact ⟨ξ, (laurentLiftOp_mem_iteratedKernel_iff hr0 τ m α n lam ν ξ).mp hw, rfl⟩

end FiniteRankOperatorAndIntertwiner

/-! ### 3. Exact Spectrum Relation and Hadamard Eigenvalue Bound -/

section SpectrumAndHadamard

/-- Zero belongs to `spectrum ℂ (matrixToDualHardyOp hr0 n A)` for every `r > 0`, `n : ℕ`, and
matrix `A`. -/
theorem zero_mem_spectrum_matrixToDualHardyOp {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    (0 : ℂ) ∈ spectrum ℂ (AnnulusDualHardySpace.matrixToDualHardyOp hr0 n A) := by
  rw [spectrum.mem_iff]
  intro hu
  set T := AnnulusDualHardySpace.matrixToDualHardyOp hr0 n A
  have hnot : (n : ℤ) ∉ Finset.Ioo (-(n : ℤ)) (n : ℤ) := by simp [Finset.mem_Ioo]
  have hTn : T (AnnulusDualHardySpace.onb hr0 (n : ℤ)) = 0 := by
    rw [AnnulusDualHardySpace.matrixToDualHardyOp_onb, dite_eq_right (fun h ↦ (hnot h).elim)]
  have honb_ne : AnnulusDualHardySpace.onb hr0 (n : ℤ) ≠ 0 :=
    (AnnulusDualHardySpace.onb hr0).orthonormal.ne_zero (n : ℤ)
  have hzero : ((algebraMap ℂ _ (0 : ℂ) - T) (AnnulusDualHardySpace.onb hr0 (n : ℤ))) = 0 := by
    simp [hTn]
  have hid := DFunLike.congr_fun hu.val_inv_mul (AnnulusDualHardySpace.onb hr0 (n : ℤ))
  change (↑(hu.unit⁻¹) : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
      ((algebraMap ℂ _ (0 : ℂ) - T) (AnnulusDualHardySpace.onb hr0 (n : ℤ))) =
    AnnulusDualHardySpace.onb hr0 (n : ℤ) at hid
  rw [hzero, map_zero] at hid
  exact honb_ne hid.symm

/-- Away from `0`, `matrixToDualHardyOp hr0 n A` and `A` have identical spectra. -/
theorem spectrum_matrixToDualHardyOp_sdiff_zero {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    spectrum ℂ (AnnulusDualHardySpace.matrixToDualHardyOp hr0 n A) \ {0} =
      spectrum ℂ A \ {0} := by
  let op : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ →
      AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
    AnnulusDualHardySpace.matrixToDualHardyOp hr0 n
  let P := AnnulusDualHardySpace.projFinite hr0 n
  let Q : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r := 1 - P
  have hP1 : P = op 1 := (AnnulusDualHardySpace.matrixToDualHardyOp_one hr0 n).symm
  have hPP : P * P = P := (AnnulusDualHardySpace.isIdempotentElem_projFinite hr0 n).eq
  have hQQ : Q * Q = Q := by
    dsimp only [Q]; rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hPop : ∀ X, P * op X = op X := fun X ↦ by
    rw [ContinuousLinearMap.mul_def, hP1,
      ← AnnulusDualHardySpace.matrixToDualHardyOp_mul, Matrix.one_mul]
  have hopP : ∀ X, op X * P = op X := fun X ↦ by
    rw [ContinuousLinearMap.mul_def, hP1,
      ← AnnulusDualHardySpace.matrixToDualHardyOp_mul, Matrix.mul_one]
  have hQop : ∀ X, Q * op X = 0 := fun X ↦ by dsimp only [Q]; rw [sub_mul, one_mul, hPop, sub_self]
  have hopQ : ∀ X, op X * Q = 0 := fun X ↦ by dsimp only [Q]; rw [mul_sub, mul_one, hopP, sub_self]
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_congr_left_iff]
  intro hμ
  constructor
  · intro hμT
    by_contra hμA
    obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hμA
    let B : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ :=
      (u⁻¹ : _)
    have hAB : (μ • (1 : Matrix _ _ ℂ) - A) * B = 1 := by
      rw [show μ • (1 : Matrix _ _ ℂ) - A = ↑u by
        simpa [Algebra.algebraMap_eq_smul_one] using hu.symm]
      exact u.mul_inv
    have hBA : B * (μ • (1 : Matrix _ _ ℂ) - A) = 1 := by
      rw [show μ • (1 : Matrix _ _ ℂ) - A = ↑u by
        simpa [Algebra.algebraMap_eq_smul_one] using hu.symm]
      exact u.inv_mul
    let M : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r := μ • (1 : _ →L[ℂ] _) - op A
    let R : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r := μ⁻¹ • Q + op B
    have hM_eq : M = μ • Q + op (μ • 1 - A) := by
      dsimp only [M, Q, op] at hP1 ⊢
      rw [AnnulusDualHardySpace.matrixToDualHardyOp_sub,
        AnnulusDualHardySpace.matrixToDualHardyOp_smul, ← hP1, smul_sub, sub_add_sub_cancel]
    have hMR : M * R = 1 := by
      rw [hM_eq]
      dsimp only [R]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hQQ,
        mul_inv_cancel₀ hμ, one_smul, smul_mul_assoc, hQop, smul_zero, add_zero, mul_smul_comm,
        hopQ, smul_zero, zero_add]
      dsimp only [op] at hP1 ⊢
      rw [ContinuousLinearMap.mul_def, ← AnnulusDualHardySpace.matrixToDualHardyOp_mul, hAB,
        ← hP1, sub_add_cancel]
    have hRM : R * M = 1 := by
      rw [hM_eq]
      dsimp only [R]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hQQ,
        inv_mul_cancel₀ hμ, one_smul, smul_mul_assoc, hQop, smul_zero, add_zero, mul_smul_comm,
        hopQ, smul_zero, zero_add]
      dsimp only [op] at hP1 ⊢
      rw [ContinuousLinearMap.mul_def, ← AnnulusDualHardySpace.matrixToDualHardyOp_mul, hBA,
        ← hP1, sub_add_cancel]
    have hu_op : IsUnit (algebraMap ℂ
        (AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) μ -
          AnnulusDualHardySpace.matrixToDualHardyOp hr0 n A) :=
      ⟨⟨M, R, hMR, hRM⟩, by rw [Algebra.algebraMap_eq_smul_one]⟩
    exact (spectrum.notMem_iff.mpr hu_op) hμT
  · intro hμA
    rw [spectrum.mem_iff] at hμA ⊢
    have hdet : (μ • (1 : Matrix _ _ ℂ) - A).det = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        not_ne_iff] at hμA
      exact hμA
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hAv : A *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_zero
      exact hv_zero.symm
    let f : AnnulusDualHardySpace r :=
      ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), v k • AnnulusDualHardySpace.onb hr0 k.1
    have hf_ne : f ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
      intro hf0
      have hin : ⟪AnnulusDualHardySpace.onb hr0 k₀.1, f⟫_ℂ = 0 := by rw [hf0, inner_zero_right]
      have hval : ⟪AnnulusDualHardySpace.onb hr0 k₀.1, f⟫_ℂ = v k₀ := by
        dsimp only [f]
        rw [inner_sum, Finset.sum_eq_single k₀]
        · simp [inner_smul_right, (AnnulusDualHardySpace.onb hr0).orthonormal.norm_eq_one k₀.1]
        · intro k _ hkk₀
          have hne : k₀.1 ≠ k.1 := fun h ↦ hkk₀ (Subtype.ext h.symm)
          simp [inner_smul_right, hne]
        · intro hk₀'; exact (hk₀' (Finset.mem_univ k₀)).elim
      exact hk₀ (hval.symm.trans hin)
    have hTf : op A f = μ • f := by
      dsimp only [f, op]
      rw [map_sum, Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, AnnulusDualHardySpace.matrixToDualHardyOp_onb, dite_eq_left k.2]]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      have hrow : (A *ᵥ v) l = μ * v l := by rw [hAv, Pi.smul_apply, smul_eq_mul]
      rw [← hrow, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm (v k) (A l k)
    intro hu
    have hzero : ((algebraMap ℂ _ μ - op A) f) = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, hTf]
    have hid := DFunLike.congr_fun hu.val_inv_mul f
    change (↑(hu.unit⁻¹) : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
        ((algebraMap ℂ _ μ - op A) f) = f at hid
    rw [hzero, map_zero] at hid
    exact hf_ne hid.symm

/-- Away from `0`, `edmdApproxOp hr0 τ m α n` and `collocationMatrix τ m α n` have the same
spectrum. -/
theorem spectrum_edmdApproxOp_sdiff_zero {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ)
    (n : ℕ) :
    spectrum ℂ (edmdApproxOp hr0 τ m α n) \ {0} =
      spectrum ℂ (collocationMatrix τ m α n) \ {0} := by
  rw [edmdApproxOp_def, spectrum_matrixToDualHardyOp_sdiff_zero, spectrum_edmdOpMatrix hr0]

/-- Exact spectral identity `σ(C_{τ; m, n}) = {0} ∪ σ(M_{τ; m, n})`. -/
theorem spectrum_edmdApproxOp_eq {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ) (m : ℕ) (α : ℝ) (n : ℕ) :
    spectrum ℂ (edmdApproxOp hr0 τ m α n) = insert 0 (spectrum ℂ (collocationMatrix τ m α n)) := by
  have h0 : (0 : ℂ) ∈ spectrum ℂ (edmdApproxOp hr0 τ m α n) := by
    rw [edmdApproxOp_def]
    exact zero_mem_spectrum_matrixToDualHardyOp hr0 n (edmdOpMatrix τ r m α n)
  have hsdiff := spectrum_edmdApproxOp_sdiff_zero hr0 τ m α n
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; simp [h0]
  · have := congrArg (fun S : Set ℂ ↦ μ ∈ S) hsdiff
    simpa [Set.mem_sdiff, Set.mem_singleton_iff, hμ] using this

private lemma pow_card_le_norm_prod {s : Multiset ℂ} {μ : ℂ} (hmin : ∀ ν ∈ s, ‖μ‖ ≤ ‖ν‖) :
    ‖μ‖ ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ', norm_mul]
    exact mul_le_mul (hmin x (Multiset.mem_cons_self x s))
      (ih fun ν hν ↦ hmin ν (Multiset.mem_cons_of_mem hν))
      (pow_nonneg (norm_nonneg μ) _) (norm_nonneg x)

/-- **Hadamard spectral bound for complex matrices:** if each column `j` of a nonempty square
complex matrix `A : Matrix ι ι ℂ` has Euclidean norm at most `c j`, then `A` has an eigenvalue
`μ ∈ spectrum ℂ A` satisfying `‖μ‖ ^ card ι ≤ ∏ j, c j`. -/
theorem exists_mem_spectrum_matrix_norm_le_of_col_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (A : Matrix ι ι ℂ) (c : ι → ℝ)
    (hc : ∀ j : ι, Real.sqrt (∑ i : ι, ‖A i j‖ ^ 2) ≤ c j) :
    ∃ μ ∈ spectrum ℂ A, ‖μ‖ ^ Fintype.card ι ≤ ∏ j : ι, c j := by
  let b := EuclideanSpace.basisFun ι ℂ
  let v : ι → EuclideanSpace ℂ ι := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  have hmat : b.toBasis.toMatrix v = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  have hdet_eq : b.toBasis.det v = A.det := by rw [Module.Basis.det_apply, hmat]
  have hhad := b.norm_det_le_prod_norm v
  rw [hdet_eq] at hhad
  have hcol : ∀ j : ι, ‖v j‖ ≤ c j := fun j ↦ by
    have hvj : ‖v j‖ = Real.sqrt (∑ i : ι, ‖A i j‖ ^ 2) := by rw [EuclideanSpace.norm_eq]
    rw [hvj]
    exact hc j
  have hdet_le : ‖A.det‖ ≤ ∏ j : ι, c j :=
    hhad.trans (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg (v j)) fun j _ ↦ hcol j)
  have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = Fintype.card ι := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  have hne : A.charpoly.roots.toFinset.Nonempty := by
    have hpos : 0 < A.charpoly.roots.card := hcard ▸ Fintype.card_pos
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨μ, hμ_fin, hμ_min⟩ := A.charpoly.roots.toFinset.exists_min_image norm hne
  have hμ_spec : μ ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hμ_fin))
  refine ⟨μ, hμ_spec, ?_⟩
  have hpow_le : ‖μ‖ ^ A.charpoly.roots.card ≤ ‖A.charpoly.roots.prod‖ :=
    pow_card_le_norm_prod fun ν hν ↦ hμ_min ν (Multiset.mem_toFinset.mpr hν)
  rw [hcard, ← Matrix.det_eq_prod_roots_charpoly A] at hpow_le
  exact hpow_le.trans hdet_le

private lemma card_filter_half_le_natAbs {n : ℕ} (hn : 1 ≤ n) :
    n ≤ ((Finset.Ioo (-(n : ℤ)) (n : ℤ)).filter fun k : ℤ ↦ n / 2 ≤ k.natAbs).card := by
  let U := (Finset.Ioo (-(n : ℤ)) (n : ℤ)).filter fun k : ℤ ↦ n / 2 ≤ k.natAbs
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · exact Finset.one_le_card.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by norm_num⟩⟩
  · let A₁ := (Finset.Ico (n / 2) n).image (fun j : ℕ ↦ (j : ℤ))
    let A₂ := (Finset.Ico (n / 2) n).image (fun j : ℕ ↦ -(j : ℤ))
    have hA₁_sub : A₁ ⊆ U := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_Ico.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by simpa using hj'.1⟩
    have hA₂_sub : A₂ ⊆ U := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_Ico.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by simpa using hj'.1⟩
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, hj₂, hEq⟩ := Finset.mem_image.mp hx₂
      have h1 := (Finset.mem_Ico.mp hj₁).1
      have h2 := (Finset.mem_Ico.mp hj₂).1
      omega
    have hc1 : A₁.card = n - n / 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Nat.card_Ico]
    have hc2 : A₂.card = n - n / 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Nat.card_Ico]
    have hle : A₁.card + A₂.card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hA₁_sub hA₂_sub)
    dsimp only [U] at hle
    omega

/-- **Hadamard lower-eigenvalue bound for `collocationMatrix`:** if `1 ≤ n`, every column
`‖C_{τ; m, n} e_k^c‖ ≤ B` (`1 ≤ B`), and high-frequency columns `n / 2 ≤ |k|` satisfy
`‖C_{τ; m, n} e_k^c‖ ≤ a` (`0 ≤ a`), then `collocationMatrix τ m α n` has an eigenvalue `μ` with
`‖μ‖ ^ (2 * n - 1) ≤ B ^ (2 * n - 1) * a ^ n`. -/
theorem exists_mem_spectrum_collocationMatrix_norm_le {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ)
    (m : ℕ) (α : ℝ) (n : ℕ) (hn : 1 ≤ n) {B a : ℝ}
    (hB : ∀ k : ℤ, ‖edmdApproxOp hr0 τ m α n (AnnulusDualHardySpace.onb hr0 k)‖ ≤ B)
    (hB1 : 1 ≤ B)
    (ha : ∀ k : ℤ, n / 2 ≤ k.natAbs →
      ‖edmdApproxOp hr0 τ m α n (AnnulusDualHardySpace.onb hr0 k)‖ ≤ a)
    (ha0 : 0 ≤ a) :
    ∃ μ ∈ spectrum ℂ (collocationMatrix τ m α n),
      ‖μ‖ ^ (2 * n - 1) ≤ B ^ (2 * n - 1) * a ^ n := by
  classical
  have hne : Nonempty (Finset.Ioo (-(n : ℤ)) (n : ℤ)) :=
    ⟨⟨0, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩⟩
  have hcard : Fintype.card (Finset.Ioo (-(n : ℤ)) (n : ℤ)) = 2 * n - 1 := by
    rw [Fintype.card_coe, Int.card_Ioo]; omega
  let c : Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℝ :=
    fun k ↦ if n / 2 ≤ k.1.natAbs then min B a else B
  have hc : ∀ k : Finset.Ioo (-(n : ℤ)) (n : ℤ),
      Real.sqrt (∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖edmdOpMatrix τ r m α n l k‖ ^ 2) ≤
        c k := fun k ↦ by
    have hnorm_sq :
        ‖edmdApproxOp hr0 τ m α n (AnnulusDualHardySpace.onb hr0 k.1)‖ ^ 2 =
          ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖edmdOpMatrix τ r m α n l k‖ ^ 2 := by
      rw [edmdApproxOp_def, AnnulusDualHardySpace.matrixToDualHardyOp_onb, dite_eq_left k.2,
        norm_sq_sum_smul_onb hr0 Subtype.val Subtype.coe_injective]
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [c]
    split_ifs with hk
    · exact le_min (hB k.1) (ha k.1 hk)
    · exact hB k.1
  obtain ⟨μ, hμ_spec, hμ_le⟩ :=
    exists_mem_spectrum_matrix_norm_le_of_col_bounds (edmdOpMatrix τ r m α n) c hc
  rw [spectrum_edmdOpMatrix hr0] at hμ_spec
  rw [hcard] at hμ_le
  refine ⟨μ, hμ_spec, hμ_le.trans ?_⟩
  let S : Finset (Finset.Ioo (-(n : ℤ)) (n : ℤ)) :=
    Finset.univ.filter fun k ↦ n / 2 ≤ k.1.natAbs
  have hS_le : S.card ≤ 2 * n - 1 := by simpa [hcard] using Finset.card_le_univ S
  have hn_le_S : n ≤ S.card := by
    refine (card_filter_half_le_natAbs hn).trans_eq ?_
    refine (Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)).symm
  have hcard_not :
      (Finset.univ.filter fun k : Finset.Ioo (-(n : ℤ)) (n : ℤ) ↦ ¬ n / 2 ≤ k.1.natAbs).card =
        2 * n - 1 - S.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Finset.Ioo (-(n : ℤ)) (n : ℤ) ↦ n / 2 ≤ k.1.natAbs)
    rw [Finset.card_univ, hcard] at hsum
    dsimp only [S] at hsum ⊢
    omega
  have hprod : (∏ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), c k) =
      (min B a) ^ S.card * B ^ (2 * n - 1 - S.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ n / 2 ≤ k.1.natAbs) c]
    have h1 : (∏ k ∈ S, c k) = (min B a) ^ S.card := by
      calc (∏ k ∈ S, c k)
          = ∏ _k ∈ S, min B a :=
              Finset.prod_congr rfl fun k hk ↦ by simp [c, (Finset.mem_filter.mp hk).2]
        _ = (min B a) ^ S.card := Finset.prod_const _
    have h2 : (∏ k ∈ Finset.univ.filter (fun k ↦ ¬ n / 2 ≤ k.1.natAbs), c k) =
        B ^ (2 * n - 1 - S.card) := by
      calc (∏ k ∈ Finset.univ.filter (fun k ↦ ¬ n / 2 ≤ k.1.natAbs), c k)
          = ∏ _k ∈ Finset.univ.filter (fun k ↦ ¬ n / 2 ≤ k.1.natAbs), B :=
              Finset.prod_congr rfl fun k hk ↦ by simp [c, (Finset.mem_filter.mp hk).2]
        _ = B ^ (2 * n - 1 - S.card) := by rw [Finset.prod_const, hcard_not]
    dsimp only [S] at h1 ⊢
    rw [h1, h2]
  rw [hprod]
  by_cases hab : a ≤ B
  · rw [min_eq_right hab]
    have h1 : a ^ S.card * B ^ (2 * n - 1 - S.card) =
        (a ^ (S.card - n) * B ^ (2 * n - 1 - S.card)) * a ^ n := by
      nth_rw 1 [← Nat.add_sub_of_le hn_le_S, pow_add]; ring
    have h2 : a ^ (S.card - n) * B ^ (2 * n - 1 - S.card) ≤
        B ^ (S.card - n) * B ^ (2 * n - 1 - S.card) := by gcongr
    have h3 : B ^ (S.card - n) * B ^ (2 * n - 1 - S.card) = B ^ (2 * n - 1 - n) := by
      rw [← pow_add]; congr 1; omega
    have h4 : B ^ (2 * n - 1 - n) ≤ B ^ (2 * n - 1) := pow_le_pow_right₀ hB1 (Nat.sub_le _ _)
    rw [h1]
    exact mul_le_mul_of_nonneg_right (h2.trans (h3.le.trans h4)) (pow_nonneg ha0 n)
  · push Not at hab
    rw [min_eq_left hab.le, ← pow_add, Nat.add_sub_of_le hS_le]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hB1) _)
      (one_le_pow₀ (hB1.trans hab.le))

end SpectrumAndHadamard

end Papers.arxiv_2308_01467
