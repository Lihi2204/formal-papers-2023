module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14807.ClassicalFisher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric Logarithmic Derivative and Quantum Fisher Spectral Decomposition

This module formalizes Section 3.2 of *The Geometry of Quantum Computing* (`arXiv:2312.14807v1`)
under standard Lean axioms:

1. **Symmetric logarithmic derivative (SLD)**: scalar reduction to the ordinary logarithmic
   derivative $\partial_\theta \rho / \rho = \partial_\theta(\log \rho)$, eigenbasis matrix-element
   relation $(\partial_\theta\rho)_{ij} = \frac{1}{2}(p_i + p_j) L_{ij}$ and explicit formula
   $L_{ij} = \frac{2(\partial_\theta\rho)_{ij}}{p_i + p_j}$ when $p_i + p_j \neq 0$, plus the
   self-adjoint operator `canonicalSLD`.
2. **Quantum Fisher information and spectral decomposition**: eigenbasis expansion of
   `quantumFisherScalar` and `quantumFisherReal` over the full basis and over any support subset
   of rank $s \le N$, full proof of the spectral decomposition separating eigenvalue and
   eigenvector variations, comparison of the eigenvalue term with `fisherMatrixParam` alongside
   non-negativity of the quantum eigenvector contribution, and the explicit joint non-vacuity
   witness `rotatingQubitEnsemble_quantumFisher_witness`.

## Main declarations

* `Papers.«arxiv-2312.14807».isSymmetricLogDeriv_scalar_mul`
* `Papers.«arxiv-2312.14807».sld_eigenbasis_matrix_entry`
* `Papers.«arxiv-2312.14807».canonicalSLD`
* `Papers.«arxiv-2312.14807».quantumFisherScalar_eq_sum_eigenbasis`
* `Papers.«arxiv-2312.14807».quantumFisherReal_spectral_decomp`
* `Papers.«arxiv-2312.14807».quantumFisherReal_spectral_decomp_rank`
* `Papers.«arxiv-2312.14807».quantumFisherReal_eigenvalue_term_eq_fisherMatrixParam`
* `Papers.«arxiv-2312.14807».rotatingQubitEnsemble_quantumFisher_witness`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §3.2 (`\label{qfisher-sec}`,
  ll. 783–955): Definition 3.4 (`\label{log-def}`), Observation 3.5 (`\label{log-der}`),
  Definition 3.6, Observation 3.7 (`\label{fq-exp}`), Proposition 3.8 (`\label{prop-qfisher}`),
  and Observation 3.9. See `README.md#formalization-notes` and
  `rotatingQubitEnsemble_quantumFisher_witness`.
-/

public section

namespace Papers.arxiv_2312_14807

open Filter Topology
open scoped BigOperators ComplexOrder

/-! ### Symmetric Logarithmic Derivative: Scalar Case and Eigenbasis Formula -/

/-- One-dimensional scalar reduction of `IsSymmetricLogDeriv`: for a differentiable positive real
function `r` at `θ`, left multiplication by $\mathrm{deriv}\,r\,\theta / r(\theta) =
\mathrm{deriv}(\log \circ r)\,\theta$ on `ℂ` is the symmetric logarithmic derivative of `r θ` with
derivative `deriv r θ`. -/
theorem isSymmetricLogDeriv_scalar_mul {r : ℝ → ℝ} {θ : ℝ} (hr : 0 < r θ)
    (hdiff : DifferentiableAt ℝ r θ) :
    deriv (fun t ↦ Real.log (r t)) θ = deriv r θ / r θ ∧
      IsSymmetricLogDeriv
        (LinearMap.mulLeft ℂ (r θ : ℂ))
        (LinearMap.mulLeft ℂ ((deriv r θ : ℝ) : ℂ))
        (LinearMap.mulLeft ℂ ((deriv r θ / r θ : ℝ) : ℂ)) := by
  have hlog : deriv (fun t ↦ Real.log (r t)) θ = deriv r θ / r θ :=
    (hdiff.hasDerivAt.log hr.ne').deriv
  refine ⟨hlog, ?_⟩
  rw [isSymmetricLogDeriv_iff]
  ext
  have hr_ne : (r θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Complex.ofReal_div, smul_eq_mul]
  field_simp [hr_ne]
  ring

private lemma inner_eigen_apply {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H} {p : ι → ℝ}
    (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k) (i : ι) (v : H) :
    inner ℂ (b i) (ρ v) = (p i : ℂ) * inner ℂ (b i) v := by
  classical
  conv_lhs => rw [← b.sum_repr' v]
  rw [map_sum, inner_sum]
  have hterm :
      ∀ k : ι,
        inner ℂ (b i) (ρ (inner ℂ (b k) v • b k)) =
          if i = k then (p i : ℂ) * inner ℂ (b i) v else 0 := by
    intro k
    rw [map_smul, heig k, smul_smul, inner_smul_right, b.inner_eq_ite]
    by_cases hik : i = k
    · subst hik; simp [mul_comm]
    · simp [hik]
  simp_rw [hterm]
  simp

/-- Eigenbasis matrix-element relation for any symmetric logarithmic derivative `L` of `ρ`:
$\langle b_i, d\rho(b_j)\rangle = \frac{p_i + p_j}{2}\langle b_i, L(b_j)\rangle$. -/
theorem sld_eigenbasis_entry_relation {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) {ρ dρ L : H →ₗ[ℂ] H} {p : ι → ℝ}
    (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k) (hsld : IsSymmetricLogDeriv ρ dρ L)
    (i j : ι) :
    inner ℂ (b i) (dρ (b j)) = (((p i + p j) / 2 : ℝ) : ℂ) * inner ℂ (b i) (L (b j)) := by
  rw [(isSymmetricLogDeriv_iff ρ dρ L).mp hsld]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, inner_smul_right,
    inner_add_right]
  rw [heig j, map_smul, inner_smul_right, inner_eigen_apply b heig i (L (b j))]
  push_cast
  ring

/-- Explicit eigenbasis formula $\langle b_i, L(b_j)\rangle =
\frac{2\langle b_i, d\rho(b_j)\rangle}{p_i + p_j}$ whenever $p_i + p_j \neq 0$, together with
vanishing of $\langle b_i, d\rho(b_j)\rangle$ whenever $p_i + p_j = 0$. -/
theorem sld_eigenbasis_matrix_entry {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) {ρ dρ L : H →ₗ[ℂ] H} {p : ι → ℝ}
    (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k) (hsld : IsSymmetricLogDeriv ρ dρ L)
    (i j : ι) :
    (p i + p j ≠ 0 →
      inner ℂ (b i) (L (b j)) =
        2 * inner ℂ (b i) (dρ (b j)) / ((p i + p j : ℝ) : ℂ)) ∧
    (p i + p j = 0 → inner ℂ (b i) (dρ (b j)) = 0) := by
  have hrel := sld_eigenbasis_entry_relation b heig hsld i j
  refine ⟨fun hne ↦ ?_, fun hzero ↦ ?_⟩
  · have hneC : (p i : ℂ) + (p j : ℂ) ≠ 0 := by exact_mod_cast hne
    have hneC' : (p j : ℂ) + (p i : ℂ) ≠ 0 := by rwa [add_comm]
    rw [hrel]
    push_cast
    field_simp [hneC, hneC']
  · rw [hrel, hzero]
    simp

/-- Canonical operator solution of the symmetric logarithmic derivative equation in an eigenbasis
`b` of `ρ`, with `(i, j)` matrix entry `0` when `p i + p j = 0` and
`2 * inner ℂ (b i) (dρ (b j)) / (p i + p j)` otherwise. -/
noncomputable def canonicalSLD {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) (p : ι → ℝ) (dρ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  have := Classical.propDecidable
  ∑ i : ι, ∑ j : ι,
    (if p i + p j = 0 then (0 : ℂ)
      else 2 * inner ℂ (b i) (dρ (b j)) / ((p i + p j : ℝ) : ℂ)) •
        (InnerProductSpace.rankOne ℂ (b i) (b j) : H →ₗ[ℂ] H)

lemma canonicalSLD_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) (p : ι → ℝ) (dρ : H →ₗ[ℂ] H) :
    canonicalSLD b p dρ =
      have := Classical.propDecidable
      ∑ i : ι, ∑ j : ι,
        (if p i + p j = 0 then (0 : ℂ)
          else 2 * inner ℂ (b i) (dρ (b j)) / ((p i + p j : ℝ) : ℂ)) •
            (InnerProductSpace.rankOne ℂ (b i) (b j) : H →ₗ[ℂ] H) := by
  rfl

/-- Matrix element of `canonicalSLD b p dρ` in the orthonormal basis `b`, equaling
`2 * inner ℂ (b i) (dρ (b j)) / (p i + p j)` when `p i + p j ≠ 0` and vanishing on the kernel
subspace where `p i + p j = 0`. -/
theorem inner_canonicalSLD_basis {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) (p : ι → ℝ) (dρ : H →ₗ[ℂ] H) (i j : ι) :
    (p i + p j ≠ 0 →
      inner ℂ (b i) (canonicalSLD b p dρ (b j)) =
        2 * inner ℂ (b i) (dρ (b j)) / ((p i + p j : ℝ) : ℂ)) ∧
    (p i + p j = 0 → inner ℂ (b i) (canonicalSLD b p dρ (b j)) = 0) := by
  classical
  let c : ι → ι → ℂ := fun k l ↦
    if p k + p l = 0 then (0 : ℂ)
      else 2 * inner ℂ (b k) (dρ (b l)) / ((p k + p l : ℝ) : ℂ)
  have hentry : inner ℂ (b i) (canonicalSLD b p dρ (b j)) = c i j := by
    change
      inner ℂ (b i)
        ((∑ k : ι, ∑ l : ι, c k l • (InnerProductSpace.rankOne ℂ (b k) (b l) : H →ₗ[ℂ] H))
          (b j)) = c i j
    rw [LinearMap.sum_apply, inner_sum]
    have houter :
        ∀ k : ι,
          inner ℂ (b i)
              ((∑ l : ι, c k l • (InnerProductSpace.rankOne ℂ (b k) (b l) : H →ₗ[ℂ] H))
                (b j)) =
            if i = k then c i j else 0 := by
      intro k
      rw [LinearMap.sum_apply, inner_sum]
      have hinner :
          ∀ l : ι,
            inner ℂ (b i)
                ((c k l • (InnerProductSpace.rankOne ℂ (b k) (b l) : H →ₗ[ℂ] H)) (b j)) =
              if l = j then (if i = k then c k l else 0) else 0 := by
        intro l
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply, smul_smul, inner_smul_right, b.inner_eq_ite]
        by_cases hlj : l = j <;> by_cases hik : i = k <;> simp [hlj, hik]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    simp_rw [houter]
    simp
  refine ⟨fun hne ↦ ?_, fun hzero ↦ ?_⟩
  · rw [hentry]
    simp [c, hne]
  · rw [hentry]
    simp [c, hzero]

private lemma linearMap_eq_of_inner_basis_eq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H) {A B : H →ₗ[ℂ] H}
    (h : ∀ i j : ι, inner ℂ (b i) (A (b j)) = inner ℂ (b i) (B (b j))) :
    A = B := by
  refine b.toBasis.ext fun j ↦ ?_
  apply ext_inner_left ℂ
  intro v
  rw [← b.sum_repr' v, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [inner_smul_left, b.coe_toBasis]
  rw [h i j]

private lemma adjoint_rankOne_linear' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (u v : H) :
    (InnerProductSpace.rankOne ℂ u v : H →ₗ[ℂ] H).adjoint =
      (InnerProductSpace.rankOne ℂ v u : H →ₗ[ℂ] H) := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro x y
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right, inner_conj_symm]
  ring

/-- Whenever `dρ` is self-adjoint and vanishes on pairs of basis vectors with `p i + p j = 0`,
`canonicalSLD b p dρ` is self-adjoint and satisfies `IsSymmetricLogDeriv ρ dρ`. -/
theorem isSymmetricLogDeriv_canonicalSLD {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {ρ dρ : H →ₗ[ℂ] H} {p : ι → ℝ}
    (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k) (hdρ : IsSelfAdjoint dρ)
    (hker : ∀ i j : ι, p i + p j = 0 → inner ℂ (b i) (dρ (b j)) = 0) :
    IsSelfAdjoint (canonicalSLD b p dρ) ∧
      IsSymmetricLogDeriv ρ dρ (canonicalSLD b p dρ) := by
  have hdρ_symm : dρ.IsSymmetric := LinearMap.isSymmetric_iff_isSelfAdjoint _ |>.mpr hdρ
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.isSymmetric_iff_isSelfAdjoint]
    intro x y
    rw [← b.sum_repr' x, ← b.sum_repr' y, map_sum, map_sum]
    simp only [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, inner_smul_left, inner_smul_right]
    have hconj :
        starRingEnd ℂ (inner ℂ (b i) (canonicalSLD b p dρ (b j))) =
          inner ℂ (b j) (canonicalSLD b p dρ (b i)) := by
      by_cases hsum : p i + p j = 0
      · have hsum' : p j + p i = 0 := by linarith
        rw [(inner_canonicalSLD_basis b p dρ i j).2 hsum,
          (inner_canonicalSLD_basis b p dρ j i).2 hsum', map_zero]
      · have hsum' : p j + p i ≠ 0 := fun h ↦ hsum (by linarith)
        rw [(inner_canonicalSLD_basis b p dρ i j).1 hsum,
          (inner_canonicalSLD_basis b p dρ j i).1 hsum', map_div₀, map_mul, map_ofNat,
          Complex.conj_ofReal, inner_conj_symm, hdρ_symm (b j) (b i), add_comm (p i) (p j)]
    rw [← inner_conj_symm (canonicalSLD b p dρ (b j)) (b i), hconj]
  · rw [isSymmetricLogDeriv_iff]
    refine linearMap_eq_of_inner_basis_eq b fun i j ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, inner_smul_right,
      inner_add_right]
    rw [heig j, map_smul, inner_smul_right, inner_eigen_apply b heig i]
    by_cases hsum : p i + p j = 0
    · rw [hker i j hsum, (inner_canonicalSLD_basis b p dρ i j).2 hsum]
      simp
    · rw [(inner_canonicalSLD_basis b p dρ i j).1 hsum]
      have hsumC : ((p i + p j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum
      rw [← add_mul, ← Complex.ofReal_add, add_comm (p j) (p i), mul_div_cancel₀ _ hsumC]
      ring

/-! ### Quantum Fisher Information: Eigenbasis Expansion and Spectral Decomposition -/

private lemma trace_eq_sum_orthonormalBasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H) (T : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H T = ∑ k : ι, inner ℂ (b k) (T (b k)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]

/-- Eigenbasis expansion of `quantumFisherScalar ρ L` over the full basis and over any support
subset `supp` containing all nonzero eigenvalues of `ρ`. -/
theorem quantumFisherScalar_eq_sum_eigenbasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (L : H →ₗ[ℂ] H) {p : ι → ℝ} (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k)
    (supp : Finset ι) (hsupp : ∀ k : ι, k ∉ supp → p k = 0) :
    quantumFisherScalar ρ L =
      ∑ k : ι, ∑ l : ι, (p k : ℂ) * inner ℂ (b k) (L (b l)) * inner ℂ (b l) (L (b k)) ∧
    quantumFisherScalar ρ L =
      ∑ k ∈ supp, ∑ l : ι, (p k : ℂ) * inner ℂ (b k) (L (b l)) * inner ℂ (b l) (L (b k)) := by
  have hfull :
      quantumFisherScalar ρ L =
        ∑ k : ι, ∑ l : ι, (p k : ℂ) * inner ℂ (b k) (L (b l)) * inner ℂ (b l) (L (b k)) := by
    rw [quantumFisherScalar_def, trace_eq_sum_orthonormalBasis b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [LinearMap.comp_apply]
    rw [inner_eigen_apply b heig k (L (L (b k)))]
    conv_lhs => rw [← b.sum_repr' (L (b k))]
    rw [map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, inner_smul_right]
    ring
  refine ⟨hfull, hfull.trans ?_⟩
  symm
  refine Finset.sum_subset (Finset.subset_univ supp) fun k _ hk ↦ ?_
  simp [hsupp k hk]

/-- Substitution of the SLD matrix elements into the eigenbasis expansion of `quantumFisherScalar`:
$F_Q = \sum_{i \in \mathrm{supp}} \sum_j 4 p_i
\frac{\langle b_i, d\rho(b_j)\rangle\langle b_j, d\rho(b_i)\rangle}{(p_i + p_j)^2}$. -/
theorem quantumFisherScalar_eq_sum_deriv_matrix_entry {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H) {ρ dρ L : H →ₗ[ℂ] H}
    {p : ι → ℝ} (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k) (hp₀ : ∀ k : ι, 0 ≤ p k)
    (hsld : IsSymmetricLogDeriv ρ dρ L) (supp : Finset ι)
    (hpos : ∀ i ∈ supp, 0 < p i) (hzero : ∀ i ∉ supp, p i = 0) :
    quantumFisherScalar ρ L =
      ∑ i ∈ supp, ∑ j : ι,
        4 * (p i : ℂ) * (inner ℂ (b i) (dρ (b j)) * inner ℂ (b j) (dρ (b i))) /
          ((p i + p j : ℝ) : ℂ) ^ 2 := by
  rw [(quantumFisherScalar_eq_sum_eigenbasis b L heig supp hzero).2]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpij : 0 < p i + p j := add_pos_of_pos_of_nonneg (hpos i hi) (hp₀ j)
  have hpji : 0 < p j + p i := by linarith
  rw [(sld_eigenbasis_matrix_entry b heig hsld i j).1 hpij.ne',
    (sld_eigenbasis_matrix_entry b heig hsld j i).1 hpji.ne', add_comm (p j) (p i)]
  have hneC : ((p i + p j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpij.ne'
  field_simp [hneC]
  ring

/-- When `L` is self-adjoint and `ρ` has non-negative eigenvalues `p`, `quantumFisherScalar ρ L` is
real and non-negative, with `quantumFisherReal ρ L = ∑ k ∈ supp, ∑ l, p k * ‖⟨b_k, L b_l⟩‖^2`. -/
theorem quantumFisherReal_eq_sum_eigenbasis_of_isSelfAdjoint {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) {ρ L : H →ₗ[ℂ] H} {p : ι → ℝ}
    (heig : ∀ k : ι, ρ (b k) = (p k : ℂ) • b k) (hp₀ : ∀ k : ι, 0 ≤ p k)
    (hL : IsSelfAdjoint L) (supp : Finset ι) (hsupp : ∀ k : ι, k ∉ supp → p k = 0) :
    (quantumFisherScalar ρ L).im = 0 ∧
      0 ≤ quantumFisherReal ρ L ∧
      quantumFisherReal ρ L =
        ∑ k ∈ supp, ∑ l : ι, p k * ‖inner ℂ (b k) (L (b l))‖ ^ 2 := by
  have hL_symm : L.IsSymmetric := (LinearMap.isSymmetric_iff_isSelfAdjoint L).mpr hL
  have hscalar := (quantumFisherScalar_eq_sum_eigenbasis b L heig supp hsupp).2
  have hterm :
      ∀ k l : ι,
        (p k : ℂ) * inner ℂ (b k) (L (b l)) * inner ℂ (b l) (L (b k)) =
          ((p k * ‖inner ℂ (b k) (L (b l))‖ ^ 2 : ℝ) : ℂ) := by
    intro k l
    have hlk : inner ℂ (b l) (L (b k)) = starRingEnd ℂ (inner ℂ (b k) (L (b l))) := by
      rw [← hL_symm (b l) (b k), inner_conj_symm]
    rw [hlk, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hcast :
      quantumFisherScalar ρ L =
        ((∑ k ∈ supp, ∑ l : ι, p k * ‖inner ℂ (b k) (L (b l))‖ ^ 2 : ℝ) : ℂ) := by
    rw [hscalar]
    simp_rw [hterm]
    push_cast
    rfl
  have hre :
      quantumFisherReal ρ L =
        ∑ k ∈ supp, ∑ l : ι, p k * ‖inner ℂ (b k) (L (b l))‖ ^ 2 := by
    rw [quantumFisherReal_def, hcast, Complex.ofReal_re]
  refine ⟨by rw [hcast, Complex.ofReal_im], ?_, hre⟩
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp₀ k) (sq_nonneg _)

/-- Differentiation of the orthonormality relation $\langle \psi_i(t), \psi_j(t)\rangle =
\delta_{ij}$ along a differentiable orthonormal frame family:
$\langle d\psi_i, b_j\rangle + \langle b_i, d\psi_j\rangle = 0$. -/
theorem inner_deriv_orthonormal_add_eq_zero {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {ψ : ℝ → ι → H} {dψ : ι → H} {θ : ℝ}
    (b : OrthonormalBasis ι ℂ H) (hb : ∀ i : ι, b i = ψ θ i)
    (hψ : ∀ i : ι, HasDerivAt (fun t ↦ ψ t i) (dψ i) θ)
    (horth : ∀ᶠ t in 𝓝 θ, Orthonormal ℂ (ψ t)) (i j : ι) :
    inner ℂ (dψ i) (b j) + inner ℂ (b i) (dψ j) = 0 := by
  classical
  have hd : HasDerivAt (fun t ↦ inner ℂ (ψ t i) (ψ t j))
      (inner ℂ (ψ θ i) (dψ j) + inner ℂ (dψ i) (ψ θ j)) θ :=
    HasDerivAt.inner ℂ (hψ i) (hψ j)
  have hev : (fun t ↦ inner ℂ (ψ t i) (ψ t j)) =ᶠ[𝓝 θ]
      fun _ ↦ (if i = j then (1 : ℂ) else 0) := by
    filter_upwards [horth] with t ht
    exact orthonormal_iff_ite.mp ht i j
  have hzero := hd.unique ((hasDerivAt_const θ _).congr_of_eventuallyEq hev)
  rw [hb i, hb j, add_comm]
  exact hzero

/-- Operator derivative of a differentiable spectral ensemble
$\rho(t) = \sum_k p_k(t) |\psi_k(t)\rangle\langle\psi_k(t)|$ at $t = \theta$. -/
noncomputable def spectralEnsembleDeriv {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (p₀ dp : ι → ℝ) (dψ : ι → H) : H →ₗ[ℂ] H :=
  ∑ k : ι, (dp k : ℂ) • (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) +
    ∑ k : ι, (p₀ k : ℂ) •
      ((InnerProductSpace.rankOne ℂ (dψ k) (b k) : H →ₗ[ℂ] H) +
        (InnerProductSpace.rankOne ℂ (b k) (dψ k) : H →ₗ[ℂ] H))

lemma spectralEnsembleDeriv_def {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (p₀ dp : ι → ℝ) (dψ : ι → H) :
    spectralEnsembleDeriv b p₀ dp dψ =
      ∑ k : ι, (dp k : ℂ) • (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) +
        ∑ k : ι, (p₀ k : ℂ) •
          ((InnerProductSpace.rankOne ℂ (dψ k) (b k) : H →ₗ[ℂ] H) +
            (InnerProductSpace.rankOne ℂ (b k) (dψ k) : H →ₗ[ℂ] H)) := by
  rfl

/-- Pointwise differentiation of `ensembleDensityOp (p t) (ψ t) v` at `t = θ`, confirming that
`spectralEnsembleDeriv` is the derivative of `t ↦ ensembleDensityOp (p t) (ψ t)`. -/
theorem hasDerivAt_ensembleDensityOp_apply {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {p : ℝ → ι → ℝ} {dp : ι → ℝ}
    {ψ : ℝ → ι → H} {dψ : ι → H} {θ : ℝ}
    (b : OrthonormalBasis ι ℂ H) (hb : ∀ i : ι, b i = ψ θ i)
    (hp : ∀ i : ι, HasDerivAt (fun t ↦ p t i) (dp i) θ)
    (hψ : ∀ i : ι, HasDerivAt (fun t ↦ ψ t i) (dψ i) θ) (v : H) :
    HasDerivAt (fun t ↦ ensembleDensityOp (p t) (ψ t) v)
      (spectralEnsembleDeriv b (p θ) dp dψ v) θ := by
  have hterm :
      ∀ k : ι,
        HasDerivAt (fun t ↦ ((p t k : ℂ) * inner ℂ (ψ t k) v) • ψ t k)
          ((dp k : ℂ) • (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) v +
            (p θ k : ℂ) •
              ((InnerProductSpace.rankOne ℂ (dψ k) (b k) : H →ₗ[ℂ] H) v +
                (InnerProductSpace.rankOne ℂ (b k) (dψ k) : H →ₗ[ℂ] H) v)) θ := by
    intro k
    have hpC : HasDerivAt (fun t ↦ (p t k : ℂ)) (dp k : ℂ) θ := by
      simpa using! (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hp k))
    have hinn : HasDerivAt (fun t ↦ inner ℂ (ψ t k) v) (inner ℂ (dψ k) v) θ := by
      simpa using HasDerivAt.inner ℂ (hψ k) (hasDerivAt_const θ v)
    have hsc := hpC.mul hinn
    have hsm := hsc.smul (hψ k)
    convert hsm using 1
    simp only [hb k, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      Pi.mul_apply, smul_add, smul_smul]
    module
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  convert hsum using 1
  · ext t
    simp [ensembleDensityOp_apply]
  · simp [spectralEnsembleDeriv_def, LinearMap.sum_apply, Finset.sum_add_distrib]

/-- Eigenbasis matrix element of `spectralEnsembleDeriv`:
$\langle b_i, d\rho(b_j)\rangle =
\delta_{ij}\,\mathrm{dp}_i + (p_j - p_i)\langle b_i, d\psi_j\rangle$
(stated without `DecidableEq` via diagonal and off-diagonal cases). -/
theorem inner_spectralEnsembleDeriv_basis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {ψ : ℝ → ι → H} {dψ : ι → H} {θ : ℝ}
    (b : OrthonormalBasis ι ℂ H) (hb : ∀ k : ι, b k = ψ θ k)
    (p₀ dp : ι → ℝ)
    (hψ : ∀ k : ι, HasDerivAt (fun t ↦ ψ t k) (dψ k) θ)
    (horth : ∀ᶠ t in 𝓝 θ, Orthonormal ℂ (ψ t)) (i j : ι) :
    (i = j → inner ℂ (b i) (spectralEnsembleDeriv b p₀ dp dψ (b j)) = (dp i : ℂ)) ∧
    (i ≠ j →
      inner ℂ (b i) (spectralEnsembleDeriv b p₀ dp dψ (b j)) =
        ((p₀ j - p₀ i : ℝ) : ℂ) * inner ℂ (b i) (dψ j)) := by
  classical
  have horth_deriv := inner_deriv_orthonormal_add_eq_zero b hb hψ horth i j
  have hdψ_swap : inner ℂ (dψ i) (b j) = -inner ℂ (b i) (dψ j) :=
    eq_neg_of_add_eq_zero_left horth_deriv
  have hexpand :
      inner ℂ (b i) (spectralEnsembleDeriv b p₀ dp dψ (b j)) =
        (if i = j then (dp i : ℂ) else 0) +
          ((p₀ j - p₀ i : ℝ) : ℂ) * inner ℂ (b i) (dψ j) := by
    rw [spectralEnsembleDeriv_def]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_add_right, inner_sum,
      inner_smul_right, b.inner_eq_ite]
    have h1 :
        (∑ k : ι, (dp k : ℂ) * ((if k = j then (1 : ℂ) else 0) *
          if i = k then 1 else 0)) = if i = j then (dp i : ℂ) else 0 := by
      have h1' :
          ∀ k : ι,
            (dp k : ℂ) * ((if k = j then (1 : ℂ) else 0) * if i = k then 1 else 0) =
              if k = i then (if i = j then (dp i : ℂ) else 0) else 0 := by
        intro k
        by_cases hki : k = i
        · rw [hki]; by_cases hij : i = j <;> simp [hij]
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]
      simp_rw [h1']
      simp
    have h2 :
        (∑ k : ι, (p₀ k : ℂ) * (inner ℂ (b i) (if k = j then (1 : ℂ) • dψ k else 0) +
            inner ℂ (dψ k) (b j) * if i = k then 1 else 0)) =
          ((p₀ j - p₀ i : ℝ) : ℂ) * inner ℂ (b i) (dψ j) := by
      simp only [one_smul, mul_add, Finset.sum_add_distrib]
      have h2a :
          (∑ k : ι, (p₀ k : ℂ) * inner ℂ (b i) (if k = j then dψ k else 0)) =
            (p₀ j : ℂ) * inner ℂ (b i) (dψ j) := by
        have ht :
            ∀ k : ι,
              (p₀ k : ℂ) * inner ℂ (b i) (if k = j then dψ k else 0) =
                if k = j then (p₀ j : ℂ) * inner ℂ (b i) (dψ j) else 0 := by
          intro k; by_cases hkj : k = j <;> simp [hkj]
        simp_rw [ht]; simp
      have h2b :
          (∑ k : ι, (p₀ k : ℂ) * (inner ℂ (dψ k) (b j) * if i = k then 1 else 0)) =
            (p₀ i : ℂ) * inner ℂ (dψ i) (b j) := by
        have ht :
            ∀ k : ι,
              (p₀ k : ℂ) * (inner ℂ (dψ k) (b j) * if i = k then 1 else 0) =
                if k = i then (p₀ i : ℂ) * inner ℂ (dψ i) (b j) else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp
          · simp [hki, Ne.symm hki]
        simp_rw [ht]; simp
      rw [h2a, h2b, hdψ_swap]
      push_cast
      ring
    rw [h1]
    convert congrArg ((if i = j then (dp i : ℂ) else 0) + ·) h2 using 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j <;> simp [hkj, mul_add]
  refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
  · subst hij; simp [hexpand]
  · simp [hexpand, hij]

/-- Spectral decomposition of the quantum Fisher information for a differentiable 1-parameter
ensemble $\rho(t) = \sum_i p_i(t) |\psi_i(t)\rangle\langle\psi_i(t)|$ of arbitrary rank:
`canonicalSLD` solves the SLD equation, and for any self-adjoint SLD `L`, `quantumFisherReal`
splits into the classical eigenvalue Fisher sum plus the non-negative quantum eigenvector term. -/
theorem quantumFisherReal_spectral_decomp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    {p : ℝ → ι → ℝ} {dp : ι → ℝ} {ψ : ℝ → ι → H} {dψ : ι → H} {θ : ℝ}
    (b : OrthonormalBasis ι ℂ H) (hb : ∀ i : ι, b i = ψ θ i)
    (hp : ∀ i : ι, HasDerivAt (fun t ↦ p t i) (dp i) θ)
    (hψ : ∀ i : ι, HasDerivAt (fun t ↦ ψ t i) (dψ i) θ)
    (hp_nonneg : ∀ᶠ t in 𝓝 θ, ∀ i : ι, 0 ≤ p t i)
    (horth : ∀ᶠ t in 𝓝 θ, Orthonormal ℂ (ψ t))
    (supp : Finset ι) (hpos : ∀ i ∈ supp, 0 < p θ i) (hzero : ∀ i ∉ supp, p θ i = 0) :
    let ρ₀ := ensembleDensityOp (p θ) (ψ θ)
    let dρ := spectralEnsembleDeriv b (p θ) dp dψ
    IsSelfAdjoint (canonicalSLD b (p θ) dρ) ∧
      IsSymmetricLogDeriv ρ₀ dρ (canonicalSLD b (p θ) dρ) ∧
      ∀ L : H →ₗ[ℂ] H, IsSelfAdjoint L → IsSymmetricLogDeriv ρ₀ dρ L →
        quantumFisherReal ρ₀ L =
          (∑ i ∈ supp, dp i ^ 2 / p θ i) +
            ∑ i ∈ supp, ∑ j : ι,
              (4 * p θ i * (p θ i - p θ j) ^ 2 / (p θ i + p θ j) ^ 2) *
                ‖inner ℂ (b i) (dψ j)‖ ^ 2 := by
  classical
  intro ρ₀ dρ
  have hpθ_nonneg : ∀ i : ι, 0 ≤ p θ i := hp_nonneg.self_of_nhds
  have hdp_zero : ∀ i : ι, p θ i = 0 → dp i = 0 := by
    intro i hi0
    have hmin : IsLocalMin (fun t ↦ p t i) θ := by
      filter_upwards [hp_nonneg] with t ht
      rw [hi0]
      exact ht i
    exact hmin.hasDerivAt_eq_zero (hp i)
  have heig : ∀ k : ι, ρ₀ (b k) = (p θ k : ℂ) • b k := by
    intro k
    simp only [ρ₀, ensembleDensityOp_apply, ← hb]
    have ht :
        ∀ s : ι, ((p θ s : ℂ) * inner ℂ (b s) (b k)) • b s =
          if s = k then (p θ k : ℂ) • b k else 0 := by
      intro s
      rw [b.inner_eq_ite]
      by_cases hsk : s = k
      · subst hsk; simp
      · simp [hsk]
    simp_rw [ht]; simp
  have hdρ_sa : IsSelfAdjoint dρ := by
    simp only [dρ, spectralEnsembleDeriv_def, IsSelfAdjoint, star_add, star_sum, star_smul,
      RCLike.star_def, Complex.conj_ofReal, LinearMap.star_eq_adjoint, adjoint_rankOne_linear',
      add_comm]
  have hdρ_ker : ∀ i j : ι, p θ i + p θ j = 0 → inner ℂ (b i) (dρ (b j)) = 0 := by
    intro i j hsum
    have hi0 : p θ i = 0 := by linarith [hpθ_nonneg i, hpθ_nonneg j]
    have hj0 : p θ j = 0 := by linarith [hpθ_nonneg i, hpθ_nonneg j]
    have hent := inner_spectralEnsembleDeriv_basis b hb (p θ) dp hψ horth i j
    by_cases hij : i = j
    · rw [hent.1 hij, hdp_zero i hi0, Complex.ofReal_zero]
    · rw [hent.2 hij, hi0, hj0]; simp
  have hcan := isSymmetricLogDeriv_canonicalSLD b heig hdρ_sa hdρ_ker
  refine ⟨hcan.1, hcan.2, fun L hL_sa hL_sld ↦ ?_⟩
  rw [(quantumFisherReal_eq_sum_eigenbasis_of_isSelfAdjoint b heig hpθ_nonneg hL_sa supp
    hzero).2.2]
  have hrow :
      ∀ i ∈ supp,
        (∑ j : ι, p θ i * ‖inner ℂ (b i) (L (b j))‖ ^ 2) =
          dp i ^ 2 / p θ i +
            ∑ j : ι,
              (4 * p θ i * (p θ i - p θ j) ^ 2 / (p θ i + p θ j) ^ 2) *
                ‖inner ℂ (b i) (dψ j)‖ ^ 2 := by
    intro i hi
    have hpi : 0 < p θ i := hpos i hi
    have hcell :
        ∀ j : ι,
          p θ i * ‖inner ℂ (b i) (L (b j))‖ ^ 2 =
            (if j = i then dp i ^ 2 / p θ i else 0) +
              (4 * p θ i * (p θ i - p θ j) ^ 2 / (p θ i + p θ j) ^ 2) *
                ‖inner ℂ (b i) (dψ j)‖ ^ 2 := by
      intro j
      have hpij_pos : 0 < p θ i + p θ j := add_pos_of_pos_of_nonneg hpi (hpθ_nonneg j)
      have hL_ij := (sld_eigenbasis_matrix_entry b heig hL_sld i j).1 hpij_pos.ne'
      have hdρ_ij := inner_spectralEnsembleDeriv_basis b hb (p θ) dp hψ horth i j
      rw [hL_ij]
      by_cases hji : j = i
      · subst hji
        simp only [dρ, ↓reduceIte, hdρ_ij.1 rfl, sub_self, sq (0 : ℝ), mul_zero, zero_div,
          zero_mul, add_zero, norm_div, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hpij_pos]
        rw [div_pow, mul_pow, sq_abs]
        field_simp [hpi.ne']
        ring
      · have hij : i ≠ j := Ne.symm hji
        simp only [dρ, hji, ↓reduceIte, zero_add, hdρ_ij.2 hij, norm_div, norm_mul,
          RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpij_pos]
        rw [div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [hpij_pos.ne']
        ring
    simp_rw [hcell, Finset.sum_add_distrib]
    simp
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]

/-- Rank-$s$ specialization on `Fin N` matching $\sum_{i=1}^s$ when the first $s \le N$ eigenvalues
are strictly positive and the remaining $N - s$ eigenvalues vanish. -/
theorem quantumFisherReal_spectral_decomp_rank {H : Type*} {N s : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {p : ℝ → Fin N → ℝ} {dp : Fin N → ℝ} {ψ : ℝ → Fin N → H} {dψ : Fin N → H} {θ : ℝ}
    (b : OrthonormalBasis (Fin N) ℂ H) (hb : ∀ i : Fin N, b i = ψ θ i)
    (hp : ∀ i : Fin N, HasDerivAt (fun t ↦ p t i) (dp i) θ)
    (hψ : ∀ i : Fin N, HasDerivAt (fun t ↦ ψ t i) (dψ i) θ)
    (hp_nonneg : ∀ᶠ t in 𝓝 θ, ∀ i : Fin N, 0 ≤ p t i)
    (horth : ∀ᶠ t in 𝓝 θ, Orthonormal ℂ (ψ t))
    (hpos : ∀ i : Fin N, i.val < s → 0 < p θ i)
    (hzero : ∀ i : Fin N, s ≤ i.val → p θ i = 0)
    {L : H →ₗ[ℂ] H} (hL_sa : IsSelfAdjoint L)
    (hL_sld : IsSymmetricLogDeriv (ensembleDensityOp (p θ) (ψ θ))
      (spectralEnsembleDeriv b (p θ) dp dψ) L) :
    quantumFisherReal (ensembleDensityOp (p θ) (ψ θ)) L =
      (∑ i : Fin N with i.val < s, dp i ^ 2 / p θ i) +
        ∑ i : Fin N with i.val < s, ∑ j : Fin N,
          (4 * p θ i * (p θ i - p θ j) ^ 2 / (p θ i + p θ j) ^ 2) *
            ‖inner ℂ (b i) (dψ j)‖ ^ 2 := by
  let supp : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val < s
  have hpos' : ∀ i ∈ supp, 0 < p θ i := fun i hi ↦ hpos i (Finset.mem_filter.mp hi).2
  have hzero' : ∀ i ∉ supp, p θ i = 0 := by
    intro i hi
    apply hzero i
    simpa [supp] using hi
  exact (quantumFisherReal_spectral_decomp b hb hp hψ hp_nonneg horth supp hpos' hzero').2.2
    L hL_sa hL_sld

/-- Identification of the eigenvalue term $\sum_i (\partial_\theta p_i)^2 / p_i$ with the
1-parameter classical Fisher information `fisherMatrixParam`, together with non-negativity of the
quantum eigenvector contribution and its vanishing when `dψ = 0`. -/
theorem quantumFisherReal_eigenvalue_term_eq_fisherMatrixParam {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    {p : ℝ → ι → ℝ} {dp : ι → ℝ} {θ : ℝ} (b : OrthonormalBasis ι ℂ H) (dψ : ι → H)
    (hp_pos : ∀ i : ι, 0 < p θ i)
    (hp : ∀ i : ι, HasDerivAt (fun t ↦ p t i) (dp i) θ) :
    (∑ i : ι, dp i ^ 2 / p θ i) =
      fisherMatrixParam (fun x : EuclideanSpace ℝ (Fin 1) ↦ p (x 0))
        (EuclideanSpace.single 0 θ) 0 0 ∧
    0 ≤ ∑ i : ι, ∑ j : ι,
      (4 * p θ i * (p θ i - p θ j) ^ 2 / (p θ i + p θ j) ^ 2) *
        ‖inner ℂ (b i) (dψ j)‖ ^ 2 ∧
    (dψ = 0 →
      (∑ i : ι, ∑ j : ι,
        (4 * p θ i * (p θ i - p θ j) ^ 2 / (p θ i + p θ j) ^ 2) *
          ‖inner ℂ (b i) (dψ j)‖ ^ 2) = 0) := by
  let θv : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 θ
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  refine ⟨?_, ?_, fun hdψ0 ↦ by simp [hdψ0]⟩
  · rw [fisherMatrixParam_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hθv0 : θv 0 = θ := by simp [θv]
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (p t i)) ((p θ i)⁻¹ * dp i) (θv 0) := by
      rw [hθv0]
      simpa [div_eq_inv_mul] using (hp i).log (hp_pos i).ne'
    have hcomp := (hlog1.comp_hasFDerivAt θv proj0.hasFDerivAt).fderiv
    change fderiv ℝ (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (p (θ' 0) i)) θv = _ at hcomp
    rw [hcomp, hθv0]
    simp only [smul_apply, proj0, EuclideanSpace.coe_proj, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul]
    have hne : p θ i ≠ 0 := (hp_pos i).ne'
    field_simp [hne]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      have hpi : 0 ≤ p θ i := (hp_pos i).le
      have hpj : 0 ≤ p θ j := (hp_pos j).le
      positivity

/-- Joint non-vacuity witness for `quantumFisherReal_spectral_decomp` and source-proof
counterexample on `QubitSpace`: the rotating mixed ensemble with eigenvalues
`p(t) = (3/4 + t/4, 1/4 - t/4)` and orthonormal frame
`ψ(t) = (cos t |0⟩ + sin t |1⟩, -sin t |0⟩ + cos t |1⟩)` at `t = 0` yields
`F_Q = 1/3 + 1 = 4/3`, while refuting $(\partial_\theta\rho)_{01} = -(\partial_\theta\rho)_{10}$
(here both equal `1/2`) and the missing $4p_i$ off-diagonal formula (which gives `5/6 ≠ 4/3`). -/
theorem rotatingQubitEnsemble_quantumFisher_witness :
    let b : OrthonormalBasis (Fin 2) ℂ QubitSpace := EuclideanSpace.basisFun (Fin 2) ℂ
    let p : ℝ → Fin 2 → ℝ :=
      fun t i ↦ if i = 0 then (3 / 4 : ℝ) + t / 4 else (1 / 4 : ℝ) - t / 4
    let dp : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)
    let ψ : ℝ → Fin 2 → QubitSpace := fun t i ↦
      if i = 0 then (Real.cos t : ℂ) • ket0 + (Real.sin t : ℂ) • ket1
      else (-(Real.sin t : ℂ)) • ket0 + (Real.cos t : ℂ) • ket1
    let dψ : Fin 2 → QubitSpace := fun i ↦ if i = 0 then ket1 else -ket0
    let ρ₀ := ensembleDensityOp (p 0) (ψ 0)
    let dρ := spectralEnsembleDeriv b (p 0) dp dψ
    let L := canonicalSLD b (p 0) dρ
    QuantumInformation.IsDensityOperator ρ₀ ∧
      IsSelfAdjoint L ∧
      IsSymmetricLogDeriv ρ₀ dρ L ∧
      quantumFisherReal ρ₀ L = 4 / 3 ∧
      inner ℂ (b 0) (dρ (b 1)) = (1 / 2 : ℂ) ∧
      inner ℂ (b 1) (dρ (b 0)) = (1 / 2 : ℂ) ∧
      inner ℂ (b 0) (dρ (b 1)) ≠ -inner ℂ (b 1) (dρ (b 0)) ∧
      ((∑ i : Fin 2, dp i ^ 2 / p 0 i) +
        ∑ i : Fin 2, ∑ j : Fin 2,
          if i ≠ j then ‖inner ℂ (b i) (dρ (b j))‖ ^ 2 / (p 0 i + p 0 j) ^ 2 else 0) ≠
        quantumFisherReal ρ₀ L := by
  classical
  intro b p dp ψ dψ ρ₀ dρ L
  have hb0 : b 0 = ket0 := by simp [b, ket0_def, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = ket1 := by simp [b, ket1_def, EuclideanSpace.basisFun_apply]
  have h00 : inner ℂ ket0 ket0 = (1 : ℂ) := by simp [ket0_def]
  have h11 : inner ℂ ket1 ket1 = (1 : ℂ) := by simp [ket1_def]
  have h01 : inner ℂ ket0 ket1 = (0 : ℂ) := by
    rw [ket0_def, EuclideanSpace.inner_single_left, ket1_apply_zero, map_one, one_mul]
  have h10 : inner ℂ ket1 ket0 = (0 : ℂ) := by
    rw [ket1_def, EuclideanSpace.inner_single_left, ket0_apply_one, map_one, one_mul]
  have hb : ∀ i : Fin 2, b i = ψ 0 i := by
    intro i; fin_cases i <;> simp [ψ, hb0, hb1]
  have hp : ∀ i : Fin 2, HasDerivAt (fun t ↦ p t i) (dp i) 0 := by
    intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hf0 : (fun t : ℝ ↦ p t 0) = fun t ↦ (3 / 4 : ℝ) + t / 4 := rfl
      rw [hf0]
      simpa [dp] using (hasDerivAt_id (0 : ℝ)).div_const 4 |>.const_add (3 / 4 : ℝ)
    · have hf1 : (fun t : ℝ ↦ p t 1) = fun t ↦ (1 / 4 : ℝ) - t / 4 := rfl
      rw [hf1]
      simpa [dp] using (hasDerivAt_id (0 : ℝ)).div_const 4 |>.const_sub (1 / 4 : ℝ)
  have hψ : ∀ i : Fin 2, HasDerivAt (fun t ↦ ψ t i) (dψ i) 0 := by
    have hcosC : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (0 : ℂ) 0 := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Real.sin_zero, Complex.ofReal_zero,
        neg_zero] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0)
    have hsinC : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (1 : ℂ) 0 := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Real.cos_zero,
        Complex.ofReal_one] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sin 0)
    intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have h := (hcosC.smul_const ket0).add (hsinC.smul_const ket1)
      have h1 : HasDerivAt (fun t ↦ ψ t 0) ((0 : ℂ) • ket0 + (1 : ℂ) • ket1) 0 := h
      simpa [dψ] using h1
    · have h := (hsinC.neg.smul_const ket0).add (hcosC.smul_const ket1)
      have h1 : HasDerivAt (fun t ↦ ψ t 1) ((-(1 : ℂ)) • ket0 + (0 : ℂ) • ket1) 0 := h
      simpa [dψ] using h1
  have hp_nonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 2, 0 ≤ p t i := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht i
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    dsimp only [p]
    split_ifs <;> linarith
  have horth_all : ∀ t : ℝ, Orthonormal ℂ (ψ t) := by
    intro t
    have hψ0 : ψ t 0 = (Real.cos t : ℂ) • ket0 + (Real.sin t : ℂ) • ket1 := rfl
    have hψ1 : ψ t 1 = (-(Real.sin t : ℂ)) • ket0 + (Real.cos t : ℂ) • ket1 := rfl
    rw [orthonormal_iff_ite]
    intro i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hψ0]
      simp only [↓reduceIte, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, h00, h11, h01, h10, mul_zero, mul_one, add_zero, zero_add]
      calc
        (Real.cos t : ℂ) * Real.cos t + (Real.sin t : ℂ) * Real.sin t =
            ((Real.cos t ^ 2 + Real.sin t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    · rw [hψ0, hψ1]
      simp only [zero_ne_one, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, h00, h11, h01, h10, mul_zero, mul_one,
        add_zero, zero_add]
      ring
    · rw [hψ0, hψ1]
      simp only [one_ne_zero, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, map_neg, Complex.conj_ofReal, h00, h11, h01, h10, mul_zero, mul_one,
        add_zero, zero_add]
      ring
    · rw [hψ1]
      simp only [↓reduceIte, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        map_neg, Complex.conj_ofReal, h00, h11, h01, h10, mul_zero, mul_one, add_zero, zero_add]
      calc
        (-(Real.sin t : ℂ)) * (-(Real.sin t : ℂ)) + (Real.cos t : ℂ) * Real.cos t =
            ((Real.cos t ^ 2 + Real.sin t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have horth : ∀ᶠ t in 𝓝 (0 : ℝ), Orthonormal ℂ (ψ t) := Filter.Eventually.of_forall horth_all
  have hp00 : p 0 0 = 3 / 4 := by norm_num [p]
  have hp01 : p 0 1 = 1 / 4 := by norm_num [p]
  have hdp0 : dp 0 = 1 / 4 := by norm_num [dp]
  have hdp1 : dp 1 = -(1 / 4) := by norm_num [dp]
  have hρ₀ : QuantumInformation.IsDensityOperator ρ₀ := by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [ρ₀]; rw [ensembleDensityOp_def]
      refine LinearMap.isPositive_sum Finset.univ fun s _ ↦ ?_
      refine ((QuantumInformation.isDensityOperator_rankOne
        ((horth_all 0).1 s)).isPositive).smul_of_nonneg ?_
      exact RCLike.ofReal_nonneg.mpr (hp_nonneg.self_of_nhds s)
    · dsimp only [ρ₀]; rw [ensembleDensityOp_def, map_sum]
      have hterm : ∀ s : Fin 2,
          LinearMap.trace ℂ QubitSpace ((p 0 s : ℂ) •
            (InnerProductSpace.rankOne ℂ (ψ 0 s) (ψ 0 s) : QubitSpace →ₗ[ℂ] QubitSpace)) =
            (p 0 s : ℂ) := fun s ↦ by
        rw [map_smul,
          (QuantumInformation.isDensityOperator_rankOne ((horth_all 0).1 s)).trace_eq_one,
          smul_eq_mul, mul_one]
      simp_rw [hterm, ← Complex.ofReal_sum, Fin.sum_univ_two, hp00, hp01]
      norm_num
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < p 0 i := by
    intro i _
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num [p]
  have hzero : ∀ i ∉ (Finset.univ : Finset (Fin 2)), p 0 i = 0 := fun i hi ↦
    False.elim (hi (Finset.mem_univ i))
  have hspec := quantumFisherReal_spectral_decomp b hb hp hψ hp_nonneg horth Finset.univ hpos hzero
  have hL_sa : IsSelfAdjoint L := hspec.1
  have hL_sld : IsSymmetricLogDeriv ρ₀ dρ L := hspec.2.1
  have hFQ_eq := hspec.2.2 L hL_sa hL_sld
  have h01_dρ : inner ℂ (b 0) (dρ (b 1)) = (1 / 2 : ℂ) := by
    rw [(inner_spectralEnsembleDeriv_basis b hb (p 0) dp hψ horth 0 1).2 (by decide), hp00, hp01]
    simp [hb0, dψ]
    norm_num
  have h10_dρ : inner ℂ (b 1) (dρ (b 0)) = (1 / 2 : ℂ) := by
    rw [(inner_spectralEnsembleDeriv_basis b hb (p 0) dp hψ horth 1 0).2 (by decide), hp00, hp01]
    simp [hb1, dψ]
    norm_num
  have h01_ne : inner ℂ (b 0) (dρ (b 1)) ≠ -inner ℂ (b 1) (dρ (b 0)) := by
    rw [h01_dρ, h10_dρ]
    norm_num
  have h0dψ : ‖inner ℂ (b 0) (dψ 0)‖ ^ 2 = 0 := by simp [hb0, dψ, h01]
  have h1dψ : ‖inner ℂ (b 0) (dψ 1)‖ ^ 2 = 1 := by simp [hb0, dψ]
  have h2dψ : ‖inner ℂ (b 1) (dψ 0)‖ ^ 2 = 1 := by simp [hb1, dψ]
  have h3dψ : ‖inner ℂ (b 1) (dψ 1)‖ ^ 2 = 0 := by simp [hb1, dψ, h10]
  have hFQ : quantumFisherReal ρ₀ L = 4 / 3 := by
    rw [hFQ_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, h0dψ, h1dψ, h2dψ, h3dψ, hp00, hp01, hdp0, hdp1]
    norm_num
  have hbad :
      ((∑ i : Fin 2, dp i ^ 2 / p 0 i) +
        ∑ i : Fin 2, ∑ j : Fin 2,
          if i ≠ j then ‖inner ℂ (b i) (dρ (b j))‖ ^ 2 / (p 0 i + p 0 j) ^ 2 else 0) ≠
        quantumFisherReal ρ₀ L := by
    rw [hFQ]
    simp only [Fin.sum_univ_two, Fin.isValue, ne_eq, ↓reduceIte, zero_ne_one, not_false_eq_true,
      one_ne_zero, h01_dρ, h10_dρ, hp00, hp01, hdp0, hdp1]
    norm_num
  exact ⟨hρ₀, hL_sa, hL_sld, hFQ, h01_dρ, h10_dρ, h01_ne, hbad⟩


end Papers.arxiv_2312_14807

end
