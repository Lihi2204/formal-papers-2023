module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.AdmissibleMeshes
public import Papers.arxiv_2311_06511.DiscreteLeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Shifted-Scaled Monomial Bases and Thin-QR Matrix Infinity-Norm Lebesgue Formulas

This module formalizes the matrix $\infty$-norm `matrixInftyNorm`, linear independence and
spanning of the shifted-scaled barycentric monomial basis `meshShiftedScaledBasis`, thin-QR
polynomial orthonormalization `qrOrthonormalBasis`, and the exact matrix $\infty$-norm formula
for discrete mesh Lebesgue norms from
`main.tex` (`arXiv:2311.06511v1`, Section 2, `main.tex:327-334`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Matrix $\infty$-norm: `Papers.arxiv_2311_06511.matrixInftyNorm`, `matrixInftyNorm_le`,
  `exists_eq_matrixInftyNorm`, `matrixInftyNorm_le_of_nonempty`.
* Shifted-scaled monomial basis: `Papers.arxiv_2311_06511.meshRadius_pos_of_injective`,
  `norm_meshShiftedScaledBasis_eval_le_one`, `linearIndependent_shiftedScaledMonomial`,
  `span_shiftedScaledMonomial_eq_degreeLE`, `linearIndependent_and_span_meshShiftedScaledBasis`,
  `not_linearIndependent_meshShiftedScaledBasis_of_singleton`.
* Thin-QR orthonormal basis and matrix Lebesgue norm:
  `Papers.arxiv_2311_06511.qrOrthonormalBasis`, `vandermondeLike_qrOrthonormalBasis`,
  `vandermondeLike_qrOrthonormalBasis_eq_Q`, `span_qrOrthonormalBasis_eq_degreeLE`,
  `linearIndependent_qrOrthonormalBasis`, `discreteWeightedInner_qrOrthonormalBasis`,
  `exists_thin_qr_vandermondeLike`, `supNormOn_range_lebesgueFunction_qr_eq_matrixInftyNorm`,
  `supNormOn_finset_lebesgueFunction_qr_eq_matrixInftyNorm`,
  `supNormOn_range_lagrange_lebesgueFunction_qr_eq_matrixInftyNorm`,
  `weighted_qrOrthonormalBasis_and_matrixInftyNorm`, `mesh_lebesgue_eq_matrixInftyNorm_thin_qr`,
  `finset_lebesgue_eq_matrixInftyNorm_thin_qr`,
  `norm_nodalProjCLM_sandwich_matrixInftyNorm_thin_qr`.
* Witness: `Papers.arxiv_2311_06511.matrixInftyNorm_thin_qr_linear_four_point_mesh`.

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`), Section 2 (`\label{matrixleb}`,
`main.tex:327-334`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial Matrix ComplexOrder

/-! ### 1. Matrix Infinity Norm (`‖A‖_∞`) -/

section MatrixInftyNorm

/-- The matrix `∞`-norm (maximum absolute row sum) of `A : Matrix ι κ ℂ` (`0` if `IsEmpty ι`). -/
noncomputable def matrixInftyNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : ℝ :=
  ((Finset.univ : Finset ι).sup fun i ↦ ∑ j : κ, ‖A i j‖₊ : NNReal)

/-- Definitional formula for `matrixInftyNorm`. -/
theorem matrixInftyNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    matrixInftyNorm A =
      ((Finset.univ : Finset ι).sup fun i ↦ ∑ j : κ, ‖A i j‖₊ : NNReal) := by rfl

/-- `matrixInftyNorm` is always nonnegative. -/
theorem matrixInftyNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ matrixInftyNorm A := NNReal.coe_nonneg _

@[simp, grind =] theorem matrixInftyNorm_zero (ι κ : Type*) [Fintype ι] [Fintype κ] :
    matrixInftyNorm (0 : Matrix ι κ ℂ) = 0 := by simp [matrixInftyNorm_def]

@[simp, grind =] theorem matrixInftyNorm_of_isEmpty {ι κ : Type*} [Fintype ι] [Fintype κ]
    [IsEmpty ι] (A : Matrix ι κ ℂ) : matrixInftyNorm A = 0 := by simp [matrixInftyNorm_def]

@[simp, grind =] theorem matrixInftyNorm_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : matrixInftyNorm (-A) = matrixInftyNorm A := by simp [matrixInftyNorm_def]

/-- Every absolute row sum `∑ j, ‖A i j‖` is bounded above by `matrixInftyNorm A`. -/
theorem le_matrixInftyNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (i : ι) :
    ∑ j : κ, ‖A i j‖ ≤ matrixInftyNorm A := by
  have hle : ∑ j : κ, ‖A i j‖₊ ≤ (Finset.univ : Finset ι).sup fun k ↦ ∑ j : κ, ‖A k j‖₊ :=
    Finset.le_sup (f := fun k ↦ ∑ j : κ, ‖A k j‖₊) (Finset.mem_univ i)
  simpa [matrixInftyNorm_def, NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle

/-- Least-upper-bound inequality for `matrixInftyNorm`: if `0 ≤ M` bounds every absolute row sum
of `A`, then `matrixInftyNorm A ≤ M`. -/
theorem matrixInftyNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hrow : ∀ i : ι, ∑ j : κ, ‖A i j‖ ≤ M) : matrixInftyNorm A ≤ M := by
  lift M to NNReal using hM; rw [matrixInftyNorm_def, NNReal.coe_le_coe]
  exact Finset.sup_le fun i _ ↦ by rw [← NNReal.coe_le_coe, NNReal.coe_sum]; exact hrow i

/-- When `Nonempty ι`, `matrixInftyNorm A` is attained by some row `i : ι`. -/
theorem exists_eq_matrixInftyNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : Matrix ι κ ℂ) : ∃ i : ι, ∑ j : κ, ‖A i j‖ = matrixInftyNorm A := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : ι ↦ ∑ j : κ, ‖A k j‖₊)
  exact ⟨i, by rw [matrixInftyNorm_def, hi]; simp [NNReal.coe_sum]⟩

/-- For `Nonempty ι`, `matrixInftyNorm A ≤ M` without requiring `0 ≤ M` upfront. -/
theorem matrixInftyNorm_le_of_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {A : Matrix ι κ ℂ} {M : ℝ} (hrow : ∀ i : ι, ∑ j : κ, ‖A i j‖ ≤ M) :
    matrixInftyNorm A ≤ M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact matrixInftyNorm_le ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hrow i₀)) hrow

end MatrixInftyNorm

/-! ### 2. Shifted and Scaled Monomial Basis -/

section ShiftedScaledBasis

private lemma span_eq_degreeLE_of_linearIndependent {n : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p) (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    Submodule.span ℂ (Set.range p) = Polynomial.degreeLE ℂ n := by
  let V := Polynomial.degreeLE ℂ n; let pV : Fin (n + 1) → V := fun j ↦ ⟨p j, hdeg j⟩
  have hpV_li : LinearIndependent ℂ pV := LinearIndependent.of_comp V.subtype hli
  let bV : Module.Basis (Fin (n + 1)) ℂ V :=
    (Polynomial.degreeLT.basis ℂ (n + 1)).map
      (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)
  have : Module.Finite ℂ V := .of_basis bV
  have hspan_top : Submodule.span ℂ (Set.range pV) = ⊤ :=
    hpV_li.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis bV).symm
  rw [show p = V.subtype ∘ pV from rfl, Set.range_comp, ← Submodule.map_span, hspan_top,
    Submodule.map_top, Submodule.range_subtype]

/-- Any injective mesh enumeration `z : Fin M → ℂ` (`2 ≤ M`) has `0 < meshRadius z`. -/
theorem meshRadius_pos_of_injective {M : ℕ} (hM : 2 ≤ M) {z : Fin M → ℂ}
    (hz : Function.Injective z) : 0 < meshRadius z := by
  refine lt_of_le_of_ne (by rw [meshRadius_def]; exact NNReal.coe_nonneg _) fun h0 ↦ ?_
  have heq : ∀ i : Fin M, z i = meshBarycenter z := fun i ↦ by
    have hle : (‖meshBarycenter z - z i‖₊ : ℝ) ≤ meshRadius z :=
      meshRadius_def z ▸ NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun k ↦ ‖meshBarycenter z - z k‖₊) (Finset.mem_univ i))
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq h0.symm))).symm
  exact (Nat.zero_ne_one (congrArg Fin.val
    (hz ((heq ⟨0, by omega⟩).trans (heq ⟨1, by omega⟩).symm)))).elim

/-- For `2 ≤ M` and injective `z`, `‖(meshShiftedScaledBasis z j).eval (z i)‖ ≤ 1`. -/
theorem norm_meshShiftedScaledBasis_eval_le_one {M : ℕ} (hM : 2 ≤ M) {z : Fin M → ℂ}
    (hz : Function.Injective z) (i : Fin M) (j : ℕ) :
    ‖(meshShiftedScaledBasis z j).eval (z i)‖ ≤ 1 := by
  have hδ : 0 < meshRadius z := meshRadius_pos_of_injective hM hz
  rw [meshShiftedScaledBasis_eval, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hδ.le, norm_sub_rev]
  refine pow_le_one₀ (by positivity) ((div_le_one hδ).mpr ?_)
  rw [meshRadius_def, ← coe_nnNorm]; exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k ↦ ‖meshBarycenter z - z k‖₊) (Finset.mem_univ i))

/-- **Linear independence of shifted and scaled monomials**: for any center `z₀ : ℂ` and nonzero
radius `δ : ℝ` (`δ ≠ 0`), `fun j : Fin (n + 1) ↦ ((X - C z₀) * C (δ⁻¹)) ^ (j : ℕ)` is linearly
independent over `ℂ`. -/
theorem linearIndependent_shiftedScaledMonomial (z₀ : ℂ) {δ : ℝ} (hδ : δ ≠ 0) (n : ℕ) :
    LinearIndependent ℂ
      (fun j : Fin (n + 1) ↦
        ((Polynomial.X - Polynomial.C z₀) * Polynomial.C ((δ : ℂ)⁻¹)) ^ (j : ℕ)) := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  let φ : ℂ[X] →ₐ[ℂ] ℂ[X] :=
    Polynomial.aeval ((Polynomial.X - Polynomial.C z₀) * Polynomial.C ((δ : ℂ)⁻¹))
  let ψ : ℂ[X] →ₐ[ℂ] ℂ[X] :=
    Polynomial.aeval (Polynomial.C (δ : ℂ) * Polynomial.X + Polynomial.C z₀)
  have hψφ : ψ.comp φ = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, Polynomial.aeval_X, map_mul, map_sub,
      Polynomial.aeval_C]
    calc (Polynomial.C (δ : ℂ) * Polynomial.X + Polynomial.C z₀ - Polynomial.C z₀) *
            Polynomial.C (δ : ℂ)⁻¹
        = Polynomial.X * (Polynomial.C (δ : ℂ) * Polynomial.C (δ : ℂ)⁻¹) := by ring
      _ = Polynomial.X := by rw [← map_mul, mul_inv_cancel₀ hδC, map_one, mul_one]
  have hφ_inj : Function.Injective φ.toLinearMap := fun p q hpq ↦ by
    simpa using
      (AlgHom.congr_fun hψφ p).symm.trans ((congrArg ψ hpq).trans (AlgHom.congr_fun hψφ q))
  have hmon_li :
      LinearIndependent ℂ (fun j : Fin (n + 1) ↦ (Polynomial.X : ℂ[X]) ^ (j : ℕ)) := by
    convert (Polynomial.degreeLT.basis ℂ (n + 1)).linearIndependent.map'
      (Polynomial.degreeLT ℂ (n + 1)).subtype (Submodule.ker_subtype _) with j
    exact (Polynomial.degreeLT.basis_val j).symm
  convert hmon_li.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr hφ_inj) with j; simp [φ]

/-- **Spanning property of shifted and scaled monomials**: when `δ ≠ 0`,
`fun j : Fin (n + 1) ↦ ((X - C z₀) * C (δ⁻¹)) ^ (j : ℕ)` spans `Polynomial.degreeLE ℂ n`. -/
theorem span_shiftedScaledMonomial_eq_degreeLE (z₀ : ℂ) {δ : ℝ} (hδ : δ ≠ 0) (n : ℕ) :
    Submodule.span ℂ
        (Set.range fun j : Fin (n + 1) ↦
          ((Polynomial.X - Polynomial.C z₀) * Polynomial.C ((δ : ℂ)⁻¹)) ^ (j : ℕ)) =
      Polynomial.degreeLE ℂ n := by
  refine span_eq_degreeLE_of_linearIndependent
    (linearIndependent_shiftedScaledMonomial z₀ hδ n) fun j ↦ ?_
  rw [Polynomial.mem_degreeLE]
  have h1 : ((Polynomial.X - Polynomial.C z₀) * Polynomial.C ((δ : ℂ)⁻¹)).degree ≤ 1 := by
    refine (Polynomial.degree_mul_le _ _).trans ?_; rw [Polynomial.degree_X_sub_C]
    exact (add_le_add_right Polynomial.degree_C_le 1).trans_eq (add_zero 1)
  exact (Polynomial.degree_pow_le _ (j : ℕ)).trans ((nsmul_le_nsmul_right h1 (j : ℕ)).trans
    ((nsmul_one (j : ℕ)).trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ j.isLt))))

/-- For injective `z : Fin M → ℂ` (`2 ≤ M`), `meshShiftedScaledBasis z` forms a basis of
`Polynomial.degreeLE ℂ n`. -/
theorem linearIndependent_and_span_meshShiftedScaledBasis {M : ℕ} (hM : 2 ≤ M) {z : Fin M → ℂ}
    (hz : Function.Injective z) (n : ℕ) :
    (∀ j : Fin (n + 1), meshShiftedScaledBasis z j ∈ Polynomial.degreeLE ℂ n) ∧
    LinearIndependent ℂ (fun j : Fin (n + 1) ↦ meshShiftedScaledBasis z j) ∧
    Submodule.span ℂ (Set.range fun j : Fin (n + 1) ↦ meshShiftedScaledBasis z j) =
      Polynomial.degreeLE ℂ n := by
  have hδ : meshRadius z ≠ 0 := (meshRadius_pos_of_injective hM hz).ne'
  refine ⟨fun j ↦ meshShiftedScaledBasis_mem_degreeLE z (Nat.le_of_lt_succ j.isLt), ?_, ?_⟩
  · simp_rw [meshShiftedScaledBasis_def]
    exact linearIndependent_shiftedScaledMonomial (meshBarycenter z) hδ n
  · simp_rw [meshShiftedScaledBasis_def]
    exact span_shiftedScaledMonomial_eq_degreeLE (meshBarycenter z) hδ n

/-- Negative witness (`M = 1`, `meshRadius = 0`): for any singleton mesh `z : Fin 1 → ℂ`,
`meshRadius z = 0` and `meshShiftedScaledBasis z` fails both linear independence and spanning of
`Polynomial.degreeLE ℂ 1`. -/
theorem not_linearIndependent_meshShiftedScaledBasis_of_singleton (z : Fin 1 → ℂ) :
    meshRadius z = 0 ∧
      ¬ LinearIndependent ℂ (fun j : Fin 2 ↦ meshShiftedScaledBasis z j) ∧
      Submodule.span ℂ (Set.range (fun j : Fin 2 ↦ meshShiftedScaledBasis z j)) ≠
        Polynomial.degreeLE ℂ 1 := by
  have hbary : meshBarycenter z = z 0 := by rw [meshBarycenter_def, Fin.sum_univ_one]; simp
  have hradius : meshRadius z = 0 := by
    rw [meshRadius_def]; refine le_antisymm ?_ (NNReal.coe_nonneg _)
    rw [← NNReal.coe_zero, NNReal.coe_le_coe]
    exact Finset.sup_le fun i _ ↦ by rw [Fin.eq_zero i, hbary, sub_self, nnNorm_zero]
  have h1_zero : meshShiftedScaledBasis z 1 = 0 := by
    rw [meshShiftedScaledBasis_def, hradius]; simp
  refine ⟨hradius, fun hli ↦ hli.ne_zero (1 : Fin 2) h1_zero, fun hspan ↦ ?_⟩
  have hX_mem : (Polynomial.X : ℂ[X]) ∈ Polynomial.degreeLE ℂ 1 := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
  have hsub : Submodule.span ℂ (Set.range (fun j : Fin 2 ↦ meshShiftedScaledBasis z j)) ≤
      Submodule.span ℂ {(1 : ℂ[X])} := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [h1_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub (hspan ▸ hX_mem))
  have hdeg := congrArg Polynomial.degree hc
  rw [Polynomial.smul_eq_C_mul, mul_one, Polynomial.degree_X] at hdeg
  exact absurd (hdeg ▸ Polynomial.degree_C_le) (by decide)

end ShiftedScaledBasis

/-! ### 3. Thin-QR Orthonormal Basis and Matrix Infinity-Norm Lebesgue Formula -/

section ThinQRLebesgue

/-- The polynomial family `π_k(z) = ∑ j, C ((R⁻¹)_{j,k}) * p_j(z)` corresponding to the
row-vector product `[p_1(z), ..., p_{n+1}(z)] * R⁻¹` in a thin QR factorization of
`vandermondeLike`. -/
noncomputable def qrOrthonormalBasis {n : ℕ} (p : Fin (n + 1) → ℂ[X])
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) : ℂ[X] :=
  ∑ j : Fin (n + 1), Polynomial.C (R⁻¹ j k) * p j

/-- Definitional formula for `qrOrthonormalBasis`. -/
theorem qrOrthonormalBasis_def {n : ℕ} (p : Fin (n + 1) → ℂ[X])
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    qrOrthonormalBasis p R k = ∑ j : Fin (n + 1), Polynomial.C (R⁻¹ j k) * p j := by rfl

@[simp, grind =] theorem qrOrthonormalBasis_eval {n : ℕ} (p : Fin (n + 1) → ℂ[X])
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) (z : ℂ) :
    (qrOrthonormalBasis p R k).eval z = ∑ j : Fin (n + 1), R⁻¹ j k * (p j).eval z := by
  simp [qrOrthonormalBasis_def, Polynomial.eval_finsetSum]

@[simp, grind =] theorem qrOrthonormalBasis_one {n : ℕ} (p : Fin (n + 1) → ℂ[X])
    (k : Fin (n + 1)) : qrOrthonormalBasis p 1 k = p k := by
  simp [qrOrthonormalBasis_def, Matrix.one_apply]

/-- Every polynomial in `qrOrthonormalBasis p R` lies in `Polynomial.degreeLE ℂ n` whenever each
`p j` does. -/
theorem qrOrthonormalBasis_mem_degreeLE {n : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n)
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : Fin (n + 1)) :
    qrOrthonormalBasis p R k ∈ Polynomial.degreeLE ℂ n :=
  Submodule.sum_mem _ fun j _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hdeg j)

/-- Collocation matrix identity `[π_k(z_i)]_{i, k} = V_n(Z) * R⁻¹` on any index type `ι`. -/
theorem vandermondeLike_qrOrthonormalBasis {ι : Type*} {n : ℕ}
    (p : Fin (n + 1) → ℂ[X]) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Z : ι → ℂ) :
    vandermondeLike (qrOrthonormalBasis p R) Z = vandermondeLike p Z * R⁻¹ := by
  ext i k; simp [vandermondeLike_apply, Matrix.mul_apply, mul_comm]

/-- When `vandermondeLike p ξ = Q * R` with `IsUnit R.det`, evaluating `qrOrthonormalBasis p R` at
`ξ` recovers `Q`. -/
theorem vandermondeLike_qrOrthonormalBasis_eq_Q {ι : Type*} {n : ℕ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : ι → ℂ}
    {Q : Matrix ι (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hR : IsUnit R.det) (hQR : vandermondeLike p ξ = Q * R) :
    vandermondeLike (qrOrthonormalBasis p R) ξ = Q := by
  rw [vandermondeLike_qrOrthonormalBasis, hQR, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R hR, Matrix.mul_one]

/-- If `IsUnit R.det`, then `qrOrthonormalBasis p R` has the same linear span as `p`. -/
theorem span_qrOrthonormalBasis_eq_span {n : ℕ} (p : Fin (n + 1) → ℂ[X])
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hR : IsUnit R.det) :
    Submodule.span ℂ (Set.range (qrOrthonormalBasis p R)) = Submodule.span ℂ (Set.range p) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; rw [qrOrthonormalBasis_def]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have hp_rec : p j = ∑ k : Fin (n + 1), R k j • qrOrthonormalBasis p R k := by
      symm; simp only [qrOrthonormalBasis_def, Polynomial.smul_eq_C_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc (∑ m : Fin (n + 1), ∑ k : Fin (n + 1),
              Polynomial.C (R k j) * (Polynomial.C (R⁻¹ m k) * p m))
          = ∑ m : Fin (n + 1), Polynomial.C ((R⁻¹ * R) m j) * p m :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [← mul_assoc, ← map_mul, mul_comm (R k j)]
        _ = p j := by rw [Matrix.nonsing_inv_mul R hR]; simp [Matrix.one_apply]
    rw [hp_rec]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- If `p` spans `Polynomial.degreeLE ℂ n` and `IsUnit R.det`, then `qrOrthonormalBasis p R`
spans `Polynomial.degreeLE ℂ n`. -/
theorem span_qrOrthonormalBasis_eq_degreeLE {n : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hspan : Submodule.span ℂ (Set.range p) = Polynomial.degreeLE ℂ n)
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hR : IsUnit R.det) :
    Submodule.span ℂ (Set.range (qrOrthonormalBasis p R)) = Polynomial.degreeLE ℂ n := by
  rw [span_qrOrthonormalBasis_eq_span p hR, hspan]

/-- If `p` is linearly independent and `IsUnit R.det`, then `qrOrthonormalBasis p R` is linearly
independent. -/
theorem linearIndependent_qrOrthonormalBasis {n : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p)
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hR : IsUnit R.det) :
    LinearIndependent ℂ (qrOrthonormalBasis p R) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∑ j : Fin (n + 1), (R⁻¹ *ᵥ c) j • p j = 0 := by
    calc ∑ j : Fin (n + 1), (R⁻¹ *ᵥ c) j • p j
        = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (R⁻¹ j k * c k) • p j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mulVec, dotProduct, Finset.sum_smul]
      _ = ∑ k : Fin (n + 1), c k • qrOrthonormalBasis p R k := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [qrOrthonormalBasis_def, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← Polynomial.smul_eq_C_mul, smul_smul, mul_comm]
      _ = 0 := hc
  have hRc : R⁻¹ *ᵥ c = 0 := funext (Fintype.linearIndependent_iff.mp hli (R⁻¹ *ᵥ c) hsum)
  intro k; have hk : (R *ᵥ (R⁻¹ *ᵥ c)) k = 0 := by rw [hRc, Matrix.mulVec_zero, Pi.zero_apply]
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec] at hk

/-- **Unweighted discrete `ℓ²(Ξ)`-orthonormality via thin QR**: if `vandermondeLike p ξ = Q * R`
with `Q.IsUnitaryCols` and `IsUnit R.det`, then `qrOrthonormalBasis p R` is orthonormal with
respect to `discreteWeightedInner ξ (fun _ ↦ 1)`. -/
theorem discreteWeightedInner_qrOrthonormalBasis {n r : ℕ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : Fin r → ℂ}
    {Q : Matrix (Fin r) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det) (hQR : vandermondeLike p ξ = Q * R)
    (k l : Fin (n + 1)) :
    discreteWeightedInner ξ (fun _ ↦ 1)
      (qrOrthonormalBasis p R k).eval (qrOrthonormalBasis p R l).eval =
      if k = l then 1 else 0 := by
  have heval : ∀ (i : Fin r) (m : Fin (n + 1)),
      (qrOrthonormalBasis p R m).eval (ξ i) = Q i m := fun i m ↦ by
    simpa [vandermondeLike_apply] using
      congrFun (congrFun (vandermondeLike_qrOrthonormalBasis_eq_Q hR hQR) i) m
  have hlk := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hQ) l) k
  rw [discreteWeightedInner_def]
  calc ∑ i : Fin r, ((1 : ℝ) : ℂ) * (qrOrthonormalBasis p R k).eval (ξ i) *
          starRingEnd ℂ ((qrOrthonormalBasis p R l).eval (ξ i))
      = ∑ i : Fin r, star (Q i l) * Q i k := Finset.sum_congr rfl fun i _ ↦ by
        rw [heval i k, heval i l, Complex.ofReal_one, one_mul, starRingEnd_apply, mul_comm]
    _ = (Qᴴ * Q) l k := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) l k := hlk
    _ = if k = l then 1 else 0 := by
        rw [Matrix.one_apply]; by_cases h : k = l <;> simp [h, eq_comm]

/-- **Existence of thin QR factorization for Vandermonde-like matrices**: when `n + 1 ≤ r`,
`ξ : Fin r → ℂ` is injective, and `p : Fin (n + 1) → ℂ[X]` is linearly independent in
`Polynomial.degreeLE ℂ n`, `vandermondeLike p ξ` admits a thin QR factorization `Q * R` with
`Q.IsUnitaryCols`, `R.IsUpperTriangular`, `0 < R j j`, and `IsUnit R.det`. -/
theorem exists_thin_qr_vandermondeLike {n r : ℕ} (hnr : n + 1 ≤ r)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin r → ℂ} (hξ : Function.Injective ξ) :
    ∃ (Q : Matrix (Fin r) (Fin (n + 1)) ℂ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin (n + 1), 0 < R j j) ∧
      IsUnit R.det ∧ vandermondeLike p ξ = Q * R := by
  obtain ⟨Q, R, hQ, hR_tri, _, hQR, hR_pos_imp⟩ :=
    Matrix.exists_thin_qr_factorization hnr (vandermondeLike p ξ)
  have hpos : ∀ j : Fin (n + 1), 0 < R j j := hR_pos_imp (vandermondeLike_rank_eq hnr hli hdeg hξ)
  have hR_det : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'
  exact ⟨Q, R, hQ, hR_tri, hpos, hR_det, hQR⟩

/-- Entrywise identity `(V_n(Z) * R⁻¹ * Qᴴ)_{i, j} = K_n(Z_i, ξ_j)` for the reproducing kernel of
`qrOrthonormalBasis p R`. -/
theorem vandermondeLike_mul_inv_mul_conjTranspose_apply {ι : Type*} {n r : ℕ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : Fin r → ℂ}
    {Q : Matrix (Fin r) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hR : IsUnit R.det) (hQR : vandermondeLike p ξ = Q * R) (Z : ι → ℂ) (i : ι) (j : Fin r) :
    (vandermondeLike p Z * R⁻¹ * Qᴴ) i j =
      reproducingKernel (qrOrthonormalBasis p R) (Z i) (ξ j) := by
  rw [← vandermondeLike_qrOrthonormalBasis p R Z,
    ← vandermondeLike_qrOrthonormalBasis_eq_Q hR hQR, Matrix.mul_apply, reproducingKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [vandermondeLike_apply, Matrix.conjTranspose_apply]

private lemma supNormOn_range_eq_matrixInftyNorm_of_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Z : ι → ℂ) {g : ℂ → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (A : Matrix ι κ ℂ)
    (hrow : ∀ i : ι, g (Z i) = ∑ j : κ, ‖A i j‖) :
    Set.supNormOn (Set.range Z) g = matrixInftyNorm A := by
  by_cases hι : Nonempty ι
  · have hbdd : BddAbove ((fun z ↦ ‖g z‖) '' Set.range Z) := by
      refine ⟨matrixInftyNorm A, ?_⟩; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; dsimp only
      rw [Real.norm_of_nonneg (hg_nn (Z i)), hrow i]; exact le_matrixInftyNorm A i
    refine le_antisymm (Set.supNormOn_le (Set.range_nonempty Z) ?_) ?_
    · rintro _ ⟨i, rfl⟩; rw [Real.norm_of_nonneg (hg_nn (Z i)), hrow i]
      exact le_matrixInftyNorm A i
    · obtain ⟨i₀, hi₀⟩ := exists_eq_matrixInftyNorm A
      rw [← hi₀, ← hrow i₀, ← Real.norm_of_nonneg (hg_nn (Z i₀))]
      exact Set.le_supNormOn hbdd ⟨i₀, rfl⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [Set.range_eq_empty Z, Set.supNormOn_empty, matrixInftyNorm_of_isEmpty]

/-- **Exact thin-QR matrix formula for mesh Lebesgue norms**: for any
finite mesh `Z : Fin M → ℂ` and any thin QR factorization `vandermondeLike p ξ = Q * R` with
`IsUnit R.det`, `Set.supNormOn (Set.range Z) (lebesgueFunction ...) =
matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ)`. -/
theorem supNormOn_range_lebesgueFunction_qr_eq_matrixInftyNorm {M n r : ℕ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : Fin r → ℂ}
    {Q : Matrix (Fin r) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hR : IsUnit R.det) (hQR : vandermondeLike p ξ = Q * R) (Z : Fin M → ℂ) :
    Set.supNormOn (Set.range Z)
      (lebesgueFunction Finset.univ
        (fun j : Fin r ↦ reproducingKernelPoly (qrOrthonormalBasis p R) (ξ j))) =
      matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ) := by
  refine supNormOn_range_eq_matrixInftyNorm_of_entry Z
    (lebesgueFunction_nonneg Finset.univ _) (vandermondeLike p Z * R⁻¹ * Qᴴ) fun i ↦ ?_
  rw [lebesgueFunction_def]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [reproducingKernelPoly_eval, vandermondeLike_mul_inv_mul_conjTranspose_apply hR hQR Z i j]

/-- **`Finset` form of the thin-QR mesh Lebesgue norm formula**: for any `Z : Finset ℂ`,
`Set.supNormOn (Z : Set ℂ) (lebesgueFunction ...) =
matrixInftyNorm (vandermondeLike p (Subtype.val : Z → ℂ) * R⁻¹ * Qᴴ)`. -/
theorem supNormOn_finset_lebesgueFunction_qr_eq_matrixInftyNorm {n r : ℕ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : Fin r → ℂ}
    {Q : Matrix (Fin r) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hR : IsUnit R.det) (hQR : vandermondeLike p ξ = Q * R) (Z : Finset ℂ) :
    Set.supNormOn (Z : Set ℂ)
      (lebesgueFunction Finset.univ
        (fun j : Fin r ↦ reproducingKernelPoly (qrOrthonormalBasis p R) (ξ j))) =
      matrixInftyNorm (vandermondeLike p (Subtype.val : Z → ℂ) * R⁻¹ * Qᴴ) := by
  rw [← Subtype.range_coe (s := (Z : Set ℂ))]
  refine supNormOn_range_eq_matrixInftyNorm_of_entry (Subtype.val : Z → ℂ)
    (lebesgueFunction_nonneg Finset.univ _)
    (vandermondeLike p (Subtype.val : Z → ℂ) * R⁻¹ * Qᴴ) fun i ↦ ?_
  rw [lebesgueFunction_def]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [reproducingKernelPoly_eval,
      vandermondeLike_mul_inv_mul_conjTranspose_apply hR hQR (Subtype.val : Z → ℂ) i j]

/-- **Lagrange interpolation specialization (`r = n + 1`) of the thin-QR matrix formula**: when
`ξ : Fin (n + 1) → ℂ` is injective, `p` is linearly independent in `Polynomial.degreeLE ℂ n`, and
`vandermondeLike p ξ = Q * R` with `Q.IsUnitaryCols` and `IsUnit R.det`, the Lagrange Lebesgue
function on `Set.range Z` equals `matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ)`. -/
theorem supNormOn_range_lagrange_lebesgueFunction_qr_eq_matrixInftyNorm {M n : ℕ}
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin (n + 1) → ℂ} (hξ : Function.Injective ξ)
    {Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det)
    (hQR : vandermondeLike p ξ = Q * R) (Z : Fin M → ℂ) :
    Set.supNormOn (Set.range Z)
      (lebesgueFunction Finset.univ (fun j ↦ Lagrange.basis Finset.univ ξ j)) =
      matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ) := by
  have hcoinc :=
    (discreteLeastSquaresPoly_eq_lagrangeInterpolate_of_eq hξ (fun _ ↦ zero_lt_one)
      (fun k ↦ qrOrthonormalBasis_mem_degreeLE hdeg R k)
      (discreteWeightedInner_qrOrthonormalBasis hQ hR hQR)
      (span_qrOrthonormalBasis_eq_degreeLE (span_eq_degreeLE_of_linearIndependent hli hdeg) hR)
      (fun _ ↦ 0)).2
  have hgen_eq : (fun j : Fin (n + 1) ↦ Lagrange.basis Finset.univ ξ j) =
      (fun j : Fin (n + 1) ↦ reproducingKernelPoly (qrOrthonormalBasis p R) (ξ j)) :=
    funext fun j ↦ by simpa using (hcoinc j).symm
  rw [hgen_eq]; exact supNormOn_range_lebesgueFunction_qr_eq_matrixInftyNorm hR hQR Z

/-- **Weighted thin-QR orthonormalization (`D_W^{1/2} V_n(Ξ) = Q R`)**: for positive weights
`w : Fin r → ℝ` (`0 < w j`) with `D_W^{1/2} = Matrix.diagonal (fun j ↦ (Real.sqrt (w j) : ℂ))`,
if `D_W^{1/2} * vandermondeLike p ξ = Q * R` with `Q.IsUnitaryCols` and `IsUnit R.det`, then
`qrOrthonormalBasis p R` is `ℓ²_W(Ξ)`-orthonormal and the weighted least-squares Lebesgue norm on
`Set.range Z` equals `matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ * D_W^{1/2})`. -/
theorem weighted_qrOrthonormalBasis_and_matrixInftyNorm {M n r : ℕ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : Fin r → ℂ} {w : Fin r → ℝ} (hw : ∀ j, 0 < w j)
    {Q : Matrix (Fin r) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det)
    (hQR : Matrix.diagonal (fun j ↦ (Real.sqrt (w j) : ℂ)) * vandermondeLike p ξ = Q * R)
    (Z : Fin M → ℂ) :
    let π := qrOrthonormalBasis p R
    let Dsqrt : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun j ↦ (Real.sqrt (w j) : ℂ))
    (∀ k l, discreteWeightedInner ξ w (π k).eval (π l).eval = if k = l then 1 else 0) ∧
    Set.supNormOn (Set.range Z)
      (lebesgueFunction Finset.univ
        (fun j : Fin r ↦ Polynomial.C (w j : ℂ) * reproducingKernelPoly π (ξ j))) =
      matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ * Dsqrt) := by
  intro π Dsqrt
  have hD_π : Dsqrt * vandermondeLike π ξ = Q := by
    rw [vandermondeLike_qrOrthonormalBasis, ← Matrix.mul_assoc, hQR, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
  have hsqrt_eval : ∀ (i : Fin r) (m : Fin (n + 1)),
      (Real.sqrt (w i) : ℂ) * (π m).eval (ξ i) = Q i m := fun i m ↦ by
    simpa [Dsqrt, Matrix.diagonal_mul, vandermondeLike_apply] using congrFun (congrFun hD_π i) m
  have hw_sq : ∀ i : Fin r, (w i : ℂ) = (Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ) :=
    fun i ↦ by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i).le]
  refine ⟨fun k l ↦ ?_, ?_⟩
  · have hlk := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hQ) l) k
    rw [discreteWeightedInner_def]
    calc ∑ i : Fin r, (w i : ℂ) * (π k).eval (ξ i) * starRingEnd ℂ ((π l).eval (ξ i))
        = ∑ i : Fin r, star (Q i l) * Q i k := Finset.sum_congr rfl fun i _ ↦ by
          calc (w i : ℂ) * (π k).eval (ξ i) * starRingEnd ℂ ((π l).eval (ξ i))
              = ((Real.sqrt (w i) : ℂ) * (π k).eval (ξ i)) *
                  starRingEnd ℂ ((Real.sqrt (w i) : ℂ) * (π l).eval (ξ i)) := by
                rw [hw_sq i, map_mul, Complex.conj_ofReal]; ring
            _ = star (Q i l) * Q i k := by
              rw [hsqrt_eval i k, hsqrt_eval i l, starRingEnd_apply, mul_comm]
      _ = (Qᴴ * Q) l k := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) l k := hlk
      _ = if k = l then 1 else 0 := by
          rw [Matrix.one_apply]; by_cases h : k = l <;> simp [h, eq_comm]
  · refine supNormOn_range_eq_matrixInftyNorm_of_entry Z
      (lebesgueFunction_nonneg Finset.univ _)
      (vandermondeLike p Z * R⁻¹ * Qᴴ * Dsqrt) fun i ↦ ?_
    rw [lebesgueFunction_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : (vandermondeLike p Z * R⁻¹ * Qᴴ * Dsqrt) i j =
        (w j : ℂ) * reproducingKernel π (Z i) (ξ j) := by
      have hmul_diag : (vandermondeLike p Z * R⁻¹ * Qᴴ * Dsqrt) i j =
          (vandermondeLike p Z * R⁻¹ * Qᴴ) i j * (Real.sqrt (w j) : ℂ) := by
        simp [Dsqrt, Matrix.mul_diagonal]
      rw [hmul_diag, ← vandermondeLike_qrOrthonormalBasis p R Z, Matrix.mul_apply,
        reproducingKernel_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconj_Q : star (Q j k) =
          (Real.sqrt (w j) : ℂ) * starRingEnd ℂ ((π k).eval (ξ j)) := by
        have h := congrArg (starRingEnd ℂ) (hsqrt_eval j k)
        rwa [map_mul, Complex.conj_ofReal, eq_comm, starRingEnd_apply] at h
      rw [vandermondeLike_apply, Matrix.conjTranspose_apply, hconj_Q, hw_sq j]; ring
    rw [Polynomial.eval_mul, Polynomial.eval_C, reproducingKernelPoly_eval, hentry]

/-- Thin-QR matrix Lebesgue norm identity `supNormOn (range z) λ_n = ‖V_n(z) R⁻¹ Qᴴ‖_∞` for
unweighted discrete least squares (`n + 1 ≤ r`) and Lagrange
interpolation (`r = n + 1`). -/
theorem mesh_lebesgue_eq_matrixInftyNorm_thin_qr {M n r : ℕ} {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p) (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin r → ℂ}
    (hξ : Function.Injective ξ) {Q : Matrix (Fin r) (Fin (n + 1)) ℂ}
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det)
    (hQR : vandermondeLike p ξ = Q * R) (z : Fin M → ℂ) :
    let π := qrOrthonormalBasis p R
    let φ := leastSquaresGenerator ξ (fun _ ↦ 1) π
    let M_inf := matrixInftyNorm (vandermondeLike p z * R⁻¹ * Qᴴ)
    (∀ k l, discreteWeightedInner ξ (fun _ ↦ 1) (π k).eval (π l).eval =
      if k = l then 1 else 0) ∧
    Set.supNormOn (Set.range z) (lebesgueFunction Finset.univ φ) =
      ((Finset.univ : Finset (Fin M)).sup fun i ↦ ∑ j : Fin r,
        ‖∑ k : Fin (n + 1), (π k).eval (z i) * starRingEnd ℂ ((π k).eval (ξ j))‖₊ : NNReal) ∧
    Set.supNormOn (Set.range z) (lebesgueFunction Finset.univ φ) = M_inf ∧
    (r = n + 1 → Set.supNormOn (Set.range z)
      (lebesgueFunction Finset.univ (Lagrange.basis Finset.univ ξ)) = M_inf) := by
  intro π φ M_inf
  have hgen : φ = fun j : Fin r ↦ reproducingKernelPoly π (ξ j) :=
    funext fun j ↦ by simp [φ, leastSquaresGenerator_def]
  have hmat := hgen ▸ supNormOn_range_lebesgueFunction_qr_eq_matrixInftyNorm hR hQR z
  have hentry : ∀ (i : Fin M) (j : Fin r), (vandermondeLike p z * R⁻¹ * Qᴴ) i j =
      ∑ k : Fin (n + 1), (π k).eval (z i) * starRingEnd ℂ ((π k).eval (ξ j)) :=
    fun i j ↦ (vandermondeLike_mul_inv_mul_conjTranspose_apply hR hQR z i j).trans
      (reproducingKernel_def π (z i) (ξ j))
  refine ⟨discreteWeightedInner_qrOrthonormalBasis hQ hR hQR, ?_, hmat, fun hr ↦ ?_⟩
  · rw [hmat, matrixInftyNorm_def]; simp_rw [hentry]
  · subst hr
    exact supNormOn_range_lagrange_lebesgueFunction_qr_eq_matrixInftyNorm
      hli hdeg hξ hQ hR hQR z

/-- `Finset ℂ` version of the thin-QR matrix Lebesgue norm identity on any finite mesh `Z`. -/
theorem finset_lebesgue_eq_matrixInftyNorm_thin_qr {n r : ℕ} {p : Fin (n + 1) → ℂ[X]}
    {ξ : Fin r → ℂ} {Q : Matrix (Fin r) (Fin (n + 1)) ℂ}
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hR : IsUnit R.det)
    (hQR : vandermondeLike p ξ = Q * R) (Z : Finset ℂ) :
    Set.supNormOn (Z : Set ℂ) (lebesgueFunction Finset.univ
        (leastSquaresGenerator ξ (fun _ ↦ 1) (qrOrthonormalBasis p R))) =
      matrixInftyNorm (vandermondeLike p (Subtype.val : Z → ℂ) * R⁻¹ * Qᴴ) := by
  rw [show leastSquaresGenerator ξ (fun _ ↦ 1) (qrOrthonormalBasis p R) =
      fun j : Fin r ↦ reproducingKernelPoly (qrOrthonormalBasis p R) (ξ j) from
    funext fun j ↦ by simp [leastSquaresGenerator_def]]
  exact supNormOn_finset_lebesgueFunction_qr_eq_matrixInftyNorm hR hQR Z

private lemma norm_nodalProjCLM_sandwich_of_degreeLENorming {ι : Type*} {K : Set ℂ}
    [CompactSpace K] {n : ℕ} {s : Finset ι} {ξ : ι → K} {φ : ι → ℂ[X]}
    (hproj : IsNodalPolyProjection K n s ξ φ) {Z : Finset ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hZ : IsDegreeLENorming K n Z c) :
    Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤ ‖nodalProjCLM s ξ φ‖ ∧
    ‖nodalProjCLM s ξ φ‖ ≤ c * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
  rcases isDegreeLENorming_iff.mp hZ with ⟨hZ_sub, hZ_norm⟩
  refine ⟨norm_nodalProjCLM_eq_supNormOn s hproj.injOn φ ▸ Set.supNormOn_mono hZ_sub
    (Set.bddAbove_norm_image_of_isCompact (isCompact_iff_compactSpace.mpr ‹_›)
      (lebesgueFunction_continuous s φ).continuousOn), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (Set.supNormOn_nonneg _ _))
    fun f ↦ ?_
  rw [nodalProjCLM_def, norm_toContinuousMapOn_eq_supNormOn]
  refine (hZ_norm _ (hproj.nodalProjPoly_mem_degreeLE f)).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hc
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simp [Set.supNormOn_empty]
  · have hbdd := Set.bddAbove_norm_image_of_isCompact Z.finite_toSet.isCompact
      (lebesgueFunction_continuous s φ).continuousOn
    refine Set.supNormOn_le (Finset.coe_nonempty.mpr hZne) fun w hw ↦
      (norm_nodalProjPoly_eval_le s ξ φ f w).trans ?_
    rw [mul_comm, ← Real.norm_of_nonneg (lebesgueFunction_nonneg s φ w)]
    exact mul_le_mul_of_nonneg_right (Set.le_supNormOn hbdd hw) (norm_nonneg f)

/-- Computable thin-QR matrix sandwich
`‖V_n(Z_n^m) R⁻¹ Qᴴ‖_∞ ≤ ‖L_n‖ ≤ c_m ‖V_n(Z_n^m) R⁻¹ Qᴴ‖_∞` for unweighted discrete least
squares and Lagrange interpolation (`r = n + 1`). -/
theorem norm_nodalProjCLM_sandwich_matrixInftyNorm_thin_qr {ι : Type*} {K : Set ℂ}
    [CompactSpace K] {J : Finset ι} {arcs : ι → ParametricArc}
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) {n r : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    {p : Fin (n + 1) → ℂ[X]} (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n)
    {ξ : Fin r → K} (hξ : Function.Injective ξ) {Q : Matrix (Fin r) (Fin (n + 1)) ℂ}
    {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R.det)
    (hQR : vandermondeLike p (Subtype.val ∘ ξ) = Q * R) :
    let Z := piecewiseChebyshevMesh J arcs m n
    let φ := leastSquaresGenerator (Subtype.val ∘ ξ) (fun _ ↦ 1) (qrOrthonormalBasis p R)
    let L := nodalProjCLM Finset.univ ξ φ
    let M_inf := matrixInftyNorm (vandermondeLike p (Subtype.val : Z → ℂ) * R⁻¹ * Qᴴ)
    IsNodalPolyProjection K n Finset.univ ξ φ ∧ M_inf ≤ ‖L‖ ∧ ‖L‖ ≤ chebyshevMeshConst m * M_inf ∧
    (r = n + 1 →
      let L_lag :=
        nodalProjCLM Finset.univ ξ (Lagrange.basis Finset.univ (Subtype.val ∘ ξ))
      M_inf ≤ ‖L_lag‖ ∧ ‖L_lag‖ ≤ chebyshevMeshConst m * M_inf) := by
  intro Z φ L M_inf
  have hπ_deg : ∀ k, qrOrthonormalBasis p R k ∈ Polynomial.degreeLE ℂ n :=
    qrOrthonormalBasis_mem_degreeLE hdeg R
  have hπ_ortho := discreteWeightedInner_qrOrthonormalBasis hQ hR hQR
  have hproj := (isNodalPolyProjection_discreteLeastSquares hξ (fun _ ↦ 1) hπ_deg hπ_ortho).2.2
  have hsand := norm_nodalProjCLM_sandwich_of_degreeLENorming hproj (chebyshevMeshConst_pos hm).le
    (isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve
      (isCompact_iff_compactSpace.mpr ‹_›) harcs hout hsub hn hm)
  rw [finset_lebesgue_eq_matrixInftyNorm_thin_qr hR hQR Z] at hsand
  refine ⟨hproj, hsand.1, hsand.2, fun hr ↦ ?_⟩; subst hr
  simpa [L, φ, (discreteLeastSquares_eq_lagrange_of_card_eq
    hξ (fun _ ↦ 1) hπ_deg hπ_ortho).2] using hsand

end ThinQRLebesgue

/-! ### 4. Concrete Four-Point Thin-QR Matrix Witness -/

section Witnesses

private lemma lagrange_lebesgue_endpoints_eval :
    let ξ : Fin 2 → ℂ := ![(-1 : ℂ), 1]
    let φ : Fin 2 → ℂ[X] := fun j ↦ Lagrange.basis Finset.univ ξ j
    ∀ z : ℂ, lebesgueFunction Finset.univ φ z = (‖1 - z‖ + ‖1 + z‖) / 2 := by
  intro ξ φ z; have h01 : (0 : Fin 2) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hφ0 : φ 0 = Polynomial.C (-(2⁻¹ : ℂ)) * (Polynomial.X - 1) := by
    dsimp [φ]; rw [huniv, Lagrange.basis_pair_left h01, Lagrange.basisDivisor]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]; congr 1; congr 1; norm_num
  have hφ1 : φ 1 = Polynomial.C (2⁻¹ : ℂ) * (Polynomial.X + 1) := by
    dsimp [φ]; rw [huniv, Lagrange.basis_pair_right h01, Lagrange.basisDivisor]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, sub_neg_eq_add]
    congr 1; congr 1; norm_num
  rw [lebesgueFunction_def, Fin.sum_univ_two, hφ0, hφ1]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat]
  rw [norm_sub_rev z 1, add_comm z 1]; ring

/-- Positive witness for the thin-QR `matrixInftyNorm` formula: for linear interpolation (`n = 1`,
`r = 2`) at `ξ = ![-1, 1]` with `p = ![1, X]`, `Q = (1 / √2) • [[1, -1], [1, 1]]`, and
`R = √2 • 1`, evaluating on `Z = ![-1, 1, I, -I]` yields
`matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ) = Real.sqrt 2`. -/
theorem matrixInftyNorm_thin_qr_linear_four_point_mesh :
    let p : Fin 2 → ℂ[X] := ![1, Polynomial.X]
    let ξ : Fin 2 → ℂ := ![(-1 : ℂ), 1]
    let Z : Fin 4 → ℂ := ![(-1 : ℂ), 1, Complex.I, -Complex.I]
    let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then s else -s) else s
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun _ ↦ (Real.sqrt 2 : ℂ)
    Q.IsUnitaryCols ∧ IsUnit R.det ∧ vandermondeLike p ξ = Q * R ∧
    matrixInftyNorm (vandermondeLike p Z * R⁻¹ * Qᴴ) = Real.sqrt 2 := by
  intro p ξ Z s Q R
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrtC_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
  have hss : s * s = (2⁻¹ : ℂ) := by
    dsimp [s]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsR : s * (Real.sqrt 2 : ℂ) = 1 := by
    dsimp [s]; rw [← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt_ne, Complex.ofReal_one]
  have hQ_unit : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.conjTranspose_apply, Q,
        Matrix.of_apply, ↓reduceIte, RCLike.star_def, map_neg, s, Complex.conj_ofReal,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true]
    · change s * s + s * s = 1; linear_combination 2 * hss
    · ring
    · ring
    · change (-s) * (-s) + s * s = 1; linear_combination 2 * hss
  have hR_det : IsUnit R.det := by
    rw [isUnit_iff_ne_zero]; simp [R, Matrix.det_diagonal, hsqrtC_ne]
  have hQR : vandermondeLike p ξ = Q * R := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [vandermondeLike_apply, p, ξ, Q, R, hsR]
  have hp_li : LinearIndependent ℂ p := by
    convert linearIndependent_shiftedScaledMonomial 0 (one_ne_zero : (1 : ℝ) ≠ 0) 1 with j
    fin_cases j <;> simp [p]
  have hp_deg : ∀ j, p j ∈ Polynomial.degreeLE ℂ 1 := fun j ↦ by
    fin_cases j <;> simp [p, Polynomial.mem_degreeLE, Polynomial.degree_X]
  have hξ_inj : Function.Injective ξ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [ξ] at hij; norm_num at hij)
  refine ⟨hQ_unit, hR_det, hQR, ?_⟩
  rw [← supNormOn_range_lagrange_lebesgueFunction_qr_eq_matrixInftyNorm
    hp_li hp_deg hξ_inj hQ_unit hR_det hQR Z]
  have hnI1 : ‖1 - Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]; norm_num
  have hnI2 : ‖1 + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_add]; norm_num
  have hone_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hbdd : BddAbove ((fun z ↦
      ‖lebesgueFunction Finset.univ (fun j ↦ Lagrange.basis Finset.univ ξ j) z‖) ''
      Set.range Z) := Set.bddAbove_norm_image_of_isCompact (Set.finite_range Z).isCompact
    (lebesgueFunction_continuous _ _).continuousOn
  refine le_antisymm (Set.supNormOn_le (Set.range_nonempty Z) ?_) ?_
  · rintro _ ⟨i, rfl⟩
    rw [Real.norm_of_nonneg (lebesgueFunction_nonneg _ _ _), lagrange_lebesgue_endpoints_eval]
    fin_cases i
    · exact (by simp [Z]; norm_num : (‖1 - Z 0‖ + ‖1 + Z 0‖) / 2 = 1).trans_le hone_le_sqrt2
    · exact (by simp [Z]; norm_num : (‖1 - Z 1‖ + ‖1 + Z 1‖) / 2 = 1).trans_le hone_le_sqrt2
    · simp only [Fin.reduceFinMk, Z, Matrix.cons_val]; rw [hnI1, hnI2]; linarith
    · simp only [Fin.reduceFinMk, Z, Matrix.cons_val, sub_neg_eq_add]
      rw [hnI2, show ‖(1 : ℂ) + -Complex.I‖ = Real.sqrt 2 by
        simpa [sub_eq_add_neg] using hnI1]; linarith
  · have hle := Set.le_supNormOn hbdd (⟨2, rfl⟩ : Complex.I ∈ Set.range Z)
    rw [Real.norm_of_nonneg (lebesgueFunction_nonneg _ _ _),
      lagrange_lebesgue_endpoints_eval, hnI1, hnI2] at hle; linarith

end Witnesses

end Papers.arxiv_2311_06511
end
