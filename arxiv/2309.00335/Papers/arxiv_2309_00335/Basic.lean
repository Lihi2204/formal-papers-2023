module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hironobu Yoshida, "Uniqueness of steady
   states of Gorini-Kossakowski-Sudarshan-Lindblad equations: a simple proof", arXiv:2309.00335
   (v4), https://arxiv.org/abs/2309.00335v4, DOI: https://doi.org/10.1103/PhysRevA.109.022218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Gorini-Kossakowski-Sudarshan-Lindblad (GKSL) Equations and Steady States

This module defines density matrices, the Gorini-Kossakowski-Sudarshan-Lindblad (GKSL)
Lindbladian superoperator, and non-equilibrium steady states (NESSs) on finite-dimensional
matrix algebras, together with the fundamental trace, adjoint, completely-mixed-state, and
kernel identities used in the uniqueness proof.

## Main declarations

* `Papers.arxiv_2309_00335.IsDensityMatrix`: predicate characterizing density operators
  ($\rho \ge 0$ Hermitian and $\mathrm{Tr}\,\rho = 1$).
* `Papers.arxiv_2309_00335.lindbladian`: the GKSL generator
  $\hat{\mathcal{L}}(\rho) = -i[H, \rho] + \sum_m (L_m \rho L_m^\dagger -
  \frac{1}{2}\{L_m^\dagger L_m, \rho\})$.
* `Papers.arxiv_2309_00335.IsNESS`: predicate characterizing a non-equilibrium steady state
  ($\rho$ is a density matrix with $\hat{\mathcal{L}}(\rho) = 0$).
* `Papers.arxiv_2309_00335.trace_lindbladian`: $\mathrm{Tr}(\hat{\mathcal{L}}(\rho)) = 0$.
* `Papers.arxiv_2309_00335.conjTranspose_lindbladian`: Hermiticity-equivariance of
  $\hat{\mathcal{L}}$ when $H$ is Hermitian.
* `Papers.arxiv_2309_00335.isNESS_one_div_card_of_unitary_conj`: the completely mixed state
  $\mathbb{I}_d / d$ is a NESS whenever $L_m^\dagger = \sum_k u_{mk} L_k$ for a unitary matrix $u$.
* `Papers.arxiv_2309_00335.dotProduct_lindbladian_mulVec_of_mulVec_eq_zero` and
  `Papers.arxiv_2309_00335.lindbladian_mulVec_of_mulVec_eq_zero`: kernel action identities
  for a vector $\psi \in \ker \rho$.

## Source correspondence

* Section 1 (`eq:Lindblad_matrix`): density operators, GKSL equation, and NESS definition.
* Section 2 (`lem:main2`, Footnote 2, `cor:main3`): kernel identities for $\hat{\mathcal{L}}(\rho)$
  and invariance of the completely mixed state $\mathbb{I}_d/d$.
* Formalized from `arXiv:2309.00335v4` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2309_00335

section DensityMatrix

variable {n : Type*} [Fintype n]

/-- A matrix `ρ : Matrix n n ℂ` is a density operator if it is positive semidefinite (hence
Hermitian) and has unit trace. -/
def IsDensityMatrix (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

lemma isDensityMatrix_iff {ρ : Matrix n n ℂ} :
    IsDensityMatrix ρ ↔ ρ.PosSemidef ∧ ρ.trace = 1 :=
  Iff.rfl

lemma IsDensityMatrix.posSemidef {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.PosSemidef :=
  hρ.1

lemma IsDensityMatrix.isHermitian {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.IsHermitian :=
  hρ.1.isHermitian

@[simp]
lemma IsDensityMatrix.trace_eq_one {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.trace = 1 :=
  hρ.2

lemma IsDensityMatrix.ne_zero {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ρ ≠ 0 := by
  intro h0
  have htr := hρ.trace_eq_one
  rw [h0, Matrix.trace_zero] at htr
  exact zero_ne_one htr

/-- The completely mixed state `(Fintype.card n : ℂ)⁻¹ • 1` is a density matrix on any nonempty
finite index set `n`. -/
theorem isDensityMatrix_one_div_card [DecidableEq n] [Nonempty n] :
    IsDensityMatrix ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
  have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnonneg : (0 : ℂ) ≤ (Fintype.card n : ℂ)⁻¹ := by
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have hre : ((Fintype.card n : ℂ)⁻¹).re = (Fintype.card n : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre]
    positivity
  refine ⟨Matrix.PosSemidef.one.smul hnonneg, ?_⟩
  simp [Matrix.trace_smul, Matrix.trace_one, hcard]

end DensityMatrix

section Lindbladian

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- The Gorini-Kossakowski-Sudarshan-Lindblad (GKSL) superoperator associated with Hamiltonian `H`
and Lindblad operators `L : ι → Matrix n n ℂ`, defined by
$$\hat{\mathcal{L}}(\rho) = -i[H, \rho] + \sum_m \left(L_m \rho L_m^\dagger -
\frac{1}{2}\{L_m^\dagger L_m, \rho\}\right).$$ -/
noncomputable def lindbladian (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ :=
    (-Complex.I) • (H * ρ - ρ * H) +
      ∑ m : ι, (L m * ρ * (L m)ᴴ - ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m)))
  map_add' ρ₁ ρ₂ := by
    simp only [mul_add, add_mul, smul_add, sub_eq_add_neg, neg_add, Finset.sum_add_distrib]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      Finset.smul_sum]
    congr 1
    · rw [smul_comm c (-Complex.I) (H * ρ), smul_comm c (-Complex.I) (ρ * H)]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_comm c ((1 : ℂ) / 2), smul_comm c ((1 : ℂ) / 2)]

lemma lindbladian_apply (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    lindbladian H L ρ =
      (-Complex.I) • (H * ρ - ρ * H) +
        ∑ m : ι, (L m * ρ * (L m)ᴴ - ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m))) :=
  rfl

/-- A matrix `ρ : Matrix n n ℂ` is a non-equilibrium steady state (NESS) of `(H, L)` if it is a
density matrix satisfying `lindbladian H L ρ = 0`. -/
def IsNESS (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Prop :=
  IsDensityMatrix ρ ∧ lindbladian H L ρ = 0

lemma isNESS_iff {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {ρ : Matrix n n ℂ} :
    IsNESS H L ρ ↔ IsDensityMatrix ρ ∧ lindbladian H L ρ = 0 :=
  Iff.rfl

lemma IsNESS.isDensityMatrix {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {ρ : Matrix n n ℂ}
    (hρ : IsNESS H L ρ) : IsDensityMatrix ρ :=
  hρ.1

@[simp]
lemma IsNESS.lindbladian_eq_zero {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {ρ : Matrix n n ℂ}
    (hρ : IsNESS H L ρ) : lindbladian H L ρ = 0 :=
  hρ.2

/-- The GKSL generator is traceless: `Matrix.trace (lindbladian H L ρ) = 0` for all `ρ`. -/
@[simp]
theorem trace_lindbladian (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (lindbladian H L ρ).trace = 0 := by
  rw [lindbladian_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_comm (L m * ρ) (L m)ᴴ, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((L m)ᴴ * L m) ρ, ← two_smul ℂ, smul_smul]
  norm_num

/-- When `H` is Hermitian, the GKSL generator commutes with conjugate transposition:
`(lindbladian H L ρ)ᴴ = lindbladian H L ρᴴ`. -/
theorem conjTranspose_lindbladian {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (lindbladian H L ρ)ᴴ = lindbladian H L ρᴴ := by
  rw [lindbladian_apply, lindbladian_apply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hH.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    ← neg_sub, smul_neg, neg_smul, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, add_comm]

/-- If there exists a unitary matrix `u : Matrix ι ι ℂ` such that `(L m)ᴴ = ∑ k, u m k • L k`,
then `lindbladian H L 1 = 0`. -/
theorem lindbladian_one_eq_zero_of_unitary_conj [DecidableEq n] [DecidableEq ι]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ)
    {u : Matrix ι ι ℂ} (hu : u ∈ unitary (Matrix ι ι ℂ))
    (hL : ∀ m : ι, (L m)ᴴ = ∑ k : ι, u m k • L k) :
    lindbladian H L 1 = 0 := by
  rw [lindbladian_apply]
  simp only [Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero, zero_add]
  have hsum : ∑ m : ι, L m * (L m)ᴴ = ∑ k : ι, (L k)ᴴ * L k := by
    have h1 : ∀ m : ι, L m * (L m)ᴴ =
        ∑ j : ι, ∑ k : ι, (star (u m j) * u m k) • ((L j)ᴴ * L k) := by
      intro m
      have hLm : L m = ∑ j : ι, star (u m j) • (L j)ᴴ := by
        have := congr_arg Matrix.conjTranspose (hL m)
        simpa [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_conjTranspose] using this
      calc
        L m * (L m)ᴴ = (∑ j : ι, star (u m j) • (L j)ᴴ) * (∑ k : ι, u m k • L k) := by
          rw [← hLm, hL m]
        _ = ∑ j : ι, ∑ k : ι, (star (u m j) * u m k) • ((L j)ᴴ * L k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    have hunit : ∀ k : ι, ∑ m : ι, star (u m j) * u m k = (1 : Matrix ι ι ℂ) j k := by
      intro k
      have hmul := Unitary.coe_star_mul_self ⟨u, hu⟩
      have hentry := congr_fun (congr_fun hmul j) k
      simpa [Matrix.mul_apply, Matrix.star_apply] using hentry
    simp_rw [← Finset.sum_smul, hunit]
    simp [Matrix.one_apply]
  have h2 : ∑ m : ι, (L m * (L m)ᴴ - ((1 : ℂ) / 2) • ((L m)ᴴ * L m + (L m)ᴴ * L m)) =
      ∑ m : ι, L m * (L m)ᴴ - ∑ m : ι, (L m)ᴴ * L m := by
    rw [Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← two_smul ℂ, smul_smul]
    norm_num
  rw [h2, hsum, sub_self]

/-- When every Lindblad operator `L m` is Hermitian, `lindbladian H L 1 = 0`. -/
theorem lindbladian_one_eq_zero_of_isHermitian [DecidableEq n]
    (H : Matrix n n ℂ) {L : ι → Matrix n n ℂ}
    (hL : ∀ m : ι, (L m).IsHermitian) :
    lindbladian H L 1 = 0 := by
  classical
  refine lindbladian_one_eq_zero_of_unitary_conj H L (1 : unitary (Matrix ι ι ℂ)).2 fun m ↦ ?_
  rw [(hL m).eq]
  simp [Matrix.one_apply]

/-- Footnote 2: if there exists a unitary matrix `u : Matrix ι ι ℂ` with
`(L m)ᴴ = ∑ k, u m k • L k`, then `(Fintype.card n : ℂ)⁻¹ • 1` is a NESS on any nonempty `n`. -/
theorem isNESS_one_div_card_of_unitary_conj [DecidableEq n] [DecidableEq ι] [Nonempty n]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) {u : Matrix ι ι ℂ} (hu : u ∈ unitary (Matrix ι ι ℂ))
    (hL : ∀ m : ι, (L m)ᴴ = ∑ k : ι, u m k • L k) :
    IsNESS H L ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
  refine ⟨isDensityMatrix_one_div_card, ?_⟩
  rw [map_smul, lindbladian_one_eq_zero_of_unitary_conj H L hu hL, smul_zero]

/-- If every Lindblad operator is Hermitian, then `(Fintype.card n : ℂ)⁻¹ • 1` is a NESS on any
nonempty `n`. -/
theorem isNESS_one_div_card_of_isHermitian [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℂ) {L : ι → Matrix n n ℂ} (hL : ∀ m : ι, (L m).IsHermitian) :
    IsNESS H L ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
  refine ⟨isDensityMatrix_one_div_card, ?_⟩
  rw [map_smul, lindbladian_one_eq_zero_of_isHermitian H hL, smul_zero]

/-- First kernel identity (Equation 2 of `arXiv:2309.00335v4`): if `ρ` is Hermitian and
`ρ *ᵥ ψ = 0`, then
`star ψ ⬝ᵥ (lindbladian H L ρ *ᵥ ψ) = ∑ m, star (L mᴴ *ᵥ ψ) ⬝ᵥ (ρ *ᵥ (L mᴴ *ᵥ ψ))`. -/
theorem dotProduct_lindbladian_mulVec_of_mulVec_eq_zero
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    {ψ : n → ℂ} (hψ : ρ *ᵥ ψ = 0) :
    star ψ ⬝ᵥ (lindbladian H L ρ *ᵥ ψ) =
      ∑ m : ι, star ((L m)ᴴ *ᵥ ψ) ⬝ᵥ (ρ *ᵥ ((L m)ᴴ *ᵥ ψ)) := by
  have h1 : ∀ M : Matrix n n ℂ, star ψ ⬝ᵥ ((ρ * M) *ᵥ ψ) = 0 := by
    intro M
    have hstar : star ψ ᵥ* ρ = 0 := by
      have := congr_arg star hψ
      simpa [Matrix.star_mulVec, hρ.eq] using this
    rw [← Matrix.mulVec_mulVec ψ ρ M, Matrix.dotProduct_mulVec, hstar, zero_dotProduct]
  rw [lindbladian_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec ψ H ρ, hψ, Matrix.mulVec_zero, zero_sub, Matrix.sum_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_neg, h1 H, neg_zero, smul_zero,
    zero_add, dotProduct_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hstarL : star ψ ᵥ* L m = star ((L m)ᴴ *ᵥ ψ) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec ψ ((L m)ᴴ * L m) ρ, hψ,
    Matrix.mulVec_zero, zero_add, dotProduct_sub, dotProduct_smul, h1 ((L m)ᴴ * L m),
    smul_zero, sub_zero, ← Matrix.mulVec_mulVec ψ (L m * ρ) (L m)ᴴ,
    ← Matrix.mulVec_mulVec ((L m)ᴴ *ᵥ ψ) (L m) ρ, Matrix.dotProduct_mulVec, hstarL]

/-- Second kernel identity (Equation 3 of `arXiv:2309.00335v4`): if `ρ *ᵥ ψ = 0` and
`L mᴴ *ᵥ ψ = 0` for all `m`, then
`lindbladian H L ρ *ᵥ ψ = Complex.I • (ρ *ᵥ ((H + (Complex.I / 2) • ∑ m, L mᴴ * L m) *ᵥ ψ))`. -/
theorem lindbladian_mulVec_of_mulVec_eq_zero
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ} {ψ : n → ℂ}
    (hψ : ρ *ᵥ ψ = 0) (hLψ : ∀ m : ι, (L m)ᴴ *ᵥ ψ = 0) :
    lindbladian H L ρ *ᵥ ψ =
      Complex.I • (ρ *ᵥ ((H + (Complex.I / 2) • ∑ m : ι, (L m)ᴴ * L m) *ᵥ ψ)) := by
  rw [lindbladian_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec ψ H ρ, hψ, Matrix.mulVec_zero, zero_sub, smul_neg, neg_smul, neg_neg,
    Matrix.sum_mulVec]
  have hsum : ∑ m : ι, ((L m * ρ * (L m)ᴴ -
      ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m))) *ᵥ ψ) =
      -((1 : ℂ) / 2) • (ρ *ᵥ ((∑ m : ι, (L m)ᴴ * L m) *ᵥ ψ)) := by
    have hterm : ∀ m : ι,
        (L m * ρ * (L m)ᴴ - ((1 : ℂ) / 2) • ((L m)ᴴ * L m * ρ + ρ * ((L m)ᴴ * L m))) *ᵥ ψ =
          -((1 : ℂ) / 2) • (ρ *ᵥ (((L m)ᴴ * L m) *ᵥ ψ)) := by
      intro m
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec ψ (L m * ρ) (L m)ᴴ, hLψ m, Matrix.mulVec_zero, zero_sub,
        ← Matrix.mulVec_mulVec ψ ((L m)ᴴ * L m) ρ, hψ, Matrix.mulVec_zero, zero_add,
        ← Matrix.mulVec_mulVec ψ ρ ((L m)ᴴ * L m), neg_smul]
    simp_rw [hterm, ← Finset.smul_sum, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec]
  have hI : Complex.I * (Complex.I / 2) = -((1 : ℂ) / 2) := by
    calc
      Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -1 / 2 := by rw [Complex.I_mul_I]
      _ = -((1 : ℂ) / 2) := by ring
  rw [hsum, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_add, smul_smul, hI, ← Matrix.mulVec_mulVec ψ ρ H]

end Lindbladian

end Papers.arxiv_2309_00335
