module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_11249.CyclicPower

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Spectra, Graph Laplacians, and Ranks on Powers of Cyclic Groups

Formalization of Section 4.2 (`\label{section.spectra_binomial_cayley_graphs_Zm^n}`: Theorem 4.5,
Remark 4.6, Remark 4.8, and Corollary 4.9) of Bernat Bassols-Cornudella and Francesco Viganò,
*Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib, `TauCeti`, and
`Papers.«arxiv-2305.11249».CyclicPower`.

## Main declarations

- `cyclicPowerBinomialEigenvalue`, `cayleyEigenvalue_zeroCoordWeight_binomial`,
  `hasEigenvalue_rightWalkMatrix_zeroCoordWeight`,
  `hasEigenvalue_realRightWalkMatrix_zeroCoordWeight`,
  `spectrum_rightWalkMatrix_zeroCoordWeight`, `spectrum_realRightWalkMatrix_zeroCoordWeight`,
  `finrank_eigenspace_rightWalkMatrix_zeroCoordWeight`,
  `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight`,
  `exists_int_eq_cayleyEigenvalue_zeroCoordWeight`, `cyclicPowerBinomialEigenvalue_bounds`:
  exact binomial Cayley eigenvalues, spectra, integrality, and spectral bounds (Theorem 4.5).
- `cyclicPowerBinomialEigenvalue_zero`, `cyclicPowerBinomialEigenvalue_self`,
  `cyclicPowerBinomialEigenvalue_one_eq_zero`, `exists_cyclicPowerBinomialEigenvalue_eq_zero_iff`:
  saturation of upper and lower spectral bounds (Remark 4.6).
- `weightedDegree_binomial_zeroCoordWeight`, `cyclicPowerBinomialLaplacian`,
  `posSemidef_cyclicPowerBinomialLaplacian`,
  `eigenvalue_le_weightedDegree_of_cyclicPowerBinomialLaplacian`: combinatorial graph Laplacian
  and positive-semidefiniteness upper bound (Remark 4.8).
- `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_zero`,
  `strictMonoOn_cyclicPowerBinomialEigenvalue_formula`,
  `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt`,
  `hasEigenvalue_realRightWalkMatrix_zeroCoordWeight_of_lt`,
  `spectrum_realRightWalkMatrix_zeroCoordWeight_of_lt`,
  `spectrum_rightWalkMatrix_zeroCoordWeight_of_lt`,
  `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_self`,
  `spectrum_realRightWalkMatrix_zeroCoordWeight_self`,
  `spectrum_rightWalkMatrix_zeroCoordWeight_self`, `cor_rank_Zm_n_kn_counterexample`,
  `finrank_ker_realRightWalkMatrix_zeroCoordWeight`, `rank_realRightWalkMatrix_zeroCoordWeight`:
  exhaustive spectra, exact eigenspace multiplicities, kernel dimensions, ranks, and `k = n`
  boundary analysis (Corollary 4.9).

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 4.2 Theorem 4.5 (`\label{theorem.eigenvalues_binomial_Cayley_graph_Zm^n}`,
    lines 638–678): `cyclicPowerBinomialEigenvalue`, `cayleyEigenvalue_zeroCoordWeight_binomial`,
    `hasEigenvalue_rightWalkMatrix_zeroCoordWeight`,
    `hasEigenvalue_realRightWalkMatrix_zeroCoordWeight`,
    `spectrum_rightWalkMatrix_zeroCoordWeight`, `spectrum_realRightWalkMatrix_zeroCoordWeight`,
    `finrank_eigenspace_rightWalkMatrix_zeroCoordWeight`,
    `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight`,
    `one_le_finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight`,
    `exists_int_eq_cayleyEigenvalue_zeroCoordWeight`, `cyclicPowerBinomialEigenvalue_bounds`.
  - Section 4.2 Remark 4.6 (`\label{remark.inequalities_saturated_Zm^n}`, lines 654–656):
    `cyclicPowerBinomialEigenvalue_zero`, `cyclicPowerBinomialEigenvalue_self`,
    `cyclicPowerBinomialEigenvalue_one_eq_zero`,
    `exists_cyclicPowerBinomialEigenvalue_eq_zero_iff`.
  - Section 4.2 Remark 4.8 (`\label{remark.laplacian_Zm^n}`, lines 684–700):
    `weightedDegree_binomial_zeroCoordWeight`, `cyclicPowerBinomialLaplacian`,
    `posSemidef_cyclicPowerBinomialLaplacian`,
    `eigenvalue_le_weightedDegree_of_cyclicPowerBinomialLaplacian`.
  - Section 4.2 Corollary 4.9 (`\label{corollary.rank_binomial_Cayley_graphs_Zm^n}`,
    lines 702–719): `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_zero`,
    `finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_zero`,
    `strictMonoOn_cyclicPowerBinomialEigenvalue_formula`,
    `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt`,
    `finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_of_lt`,
    `hasEigenvalue_realRightWalkMatrix_zeroCoordWeight_of_lt`,
    `spectrum_realRightWalkMatrix_zeroCoordWeight_of_lt`,
    `spectrum_rightWalkMatrix_zeroCoordWeight_of_lt`,
    `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_self`,
    `finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_self`,
    `spectrum_realRightWalkMatrix_zeroCoordWeight_self`,
    `spectrum_rightWalkMatrix_zeroCoordWeight_self`,
    `cor_rank_Zm_n_kn_counterexample`, `finrank_ker_realRightWalkMatrix_zeroCoordWeight`,
    `finrank_ker_rightWalkMatrix_zeroCoordWeight`, `rank_realRightWalkMatrix_zeroCoordWeight`,
    `rank_rightWalkMatrix_zeroCoordWeight`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2305_11249

open RepresentationTheory

/-! ### 4. Spectrum, Bounds, Saturation, and Graph Laplacian -/

section SpectrumAndLaplacian

/-- The closed-form eigenvalue $\lambda_{\mathbf{y}} = m^{n-k} \binom{\mathsf{Z}(\mathbf{y})}{n-k}$
of the `k`-th binomial Cayley graph on $(\mathbb{Z}_m)^n$. -/
def cyclicPowerBinomialEigenvalue (n m k : ℕ) (y : Fin n → ZMod m) : ℕ :=
  m ^ (n - k) * (zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - k)

theorem cyclicPowerBinomialEigenvalue_def (n m k : ℕ) (y : Fin n → ZMod m) :
    cyclicPowerBinomialEigenvalue n m k y =
      m ^ (n - k) * (zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - k) :=
  (rfl)

/-- For `[NeZero m]` and `k ≤ n`, the Cayley eigenvalue of
`binomialWeight (zeroCoordWeight n m) k` at `cyclicPowerRep n m y` equals
`cyclicPowerBinomialEigenvalue n m k y`. -/
theorem cayleyEigenvalue_zeroCoordWeight_binomial (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    (y : Fin n → ZMod m) :
    cayleyEigenvalue (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ))
        (cyclicPowerRep n m y) =
      (cyclicPowerBinomialEigenvalue n m k y : ℂ) := by
  rw [cayleyEigenvalue_def, cyclicPowerBinomialEigenvalue_def, Module.finrank_self, Nat.cast_one,
    div_one]
  have hfiber :
      ∑ x : Multiplicative (Fin n → ZMod m),
          ((binomialWeight (zeroCoordWeight n m) k x : ℕ) : ℂ) *
            (cyclicPowerRep n m y).character x =
        ∑ z ∈ Finset.Icc 0 n,
          ∑ x ∈ Finset.univ.filter
              (fun x : Multiplicative (Fin n → ZMod m) ↦ zeroCoordWeight n m x = z),
            (z.choose k : ℂ) * (cyclicPowerRep n m y).character x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := zeroCoordWeight n m) (t := Finset.Icc 0 n)
      (fun x _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, zeroCoordWeight_le n m x⟩)]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rw [binomialWeight_apply, (Finset.mem_filter.mp hx).2]
  have hsplit : Finset.Icc 0 n = Finset.Ico 0 k ∪ Finset.Icc k n := by
    ext z; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hlow :
      ∑ z ∈ Finset.Ico 0 k,
          ∑ x ∈ Finset.univ.filter
              (fun x : Multiplicative (Fin n → ZMod m) ↦ zeroCoordWeight n m x = z),
            (z.choose k : ℂ) * (cyclicPowerRep n m y).character x = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hz).2]
    simp
  rw [hfiber, hsplit, Finset.sum_union hdisj, hlow, zero_add]
  have hhigh :
      ∑ z ∈ Finset.Icc k n,
          ∑ x ∈ Finset.univ.filter
              (fun x : Multiplicative (Fin n → ZMod m) ↦ zeroCoordWeight n m x = z),
            (z.choose k : ℂ) * (cyclicPowerRep n m y).character x =
        ∑ z ∈ Finset.Icc k n, (z.choose k : ℂ) *
          ∑ l ∈ Finset.range (n - z + 1),
            (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
              ((zeroCoordWeight n m (Multiplicative.ofAdd y)).choose l : ℂ) *
              ((n - zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - z - l) : ℂ)) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← Finset.mul_sum,
      sum_character_cyclicPowerRep_zeroCoordWeight_eq n m y (Finset.mem_Icc.mp hz).2]
  rw [hhigh]
  exact sum_binomial_character_eval hk (zeroCoordWeight_le n m (Multiplicative.ofAdd y))

/-- Complex eigenvalue theorem: `cyclicPowerBinomialEigenvalue n m k y` is an eigenvalue of the
complex adjacency matrix `TauCeti.rightWalkMatrix`. -/
theorem hasEigenvalue_rightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    (y : Fin n → ZMod m) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ))))
      (cyclicPowerBinomialEigenvalue n m k y : ℂ) := by
  rw [← cayleyEigenvalue_zeroCoordWeight_binomial n m hk y]
  exact hasEigenvalue_rightWalkMatrix_of_isNormalWeight
    (binomialWeight (zeroCoordWeight n m) k) (cyclicPowerRep n m y)

/-- Real eigenvalue theorem: `cyclicPowerBinomialEigenvalue n m k y` is an eigenvalue of the real
adjacency matrix `realRightWalkMatrix`. -/
theorem hasEigenvalue_realRightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    (y : Fin n → ZMod m) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))))
      (cyclicPowerBinomialEigenvalue n m k y : ℝ) := by
  have hre : (cayleyEigenvalue (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ))
      (cyclicPowerRep n m y)).re = (cyclicPowerBinomialEigenvalue n m k y : ℝ) := by
    rw [cayleyEigenvalue_zeroCoordWeight_binomial n m hk y, Complex.natCast_re]
  rw [← hre]
  exact hasEigenvalue_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight (zeroCoordWeight n m) k) (cyclicPowerRep n m y)

/-- For `[NeZero m]` and `k ≤ n`, the complex spectrum of the `k`-th binomial Cayley adjacency
matrix on `Multiplicative (Fin n → ZMod m)` is the range of
`fun y : Fin n → ZMod m ↦ (cyclicPowerBinomialEigenvalue n m k y : ℂ)`. -/
theorem spectrum_rightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    spectrum ℂ (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ))) =
      Set.range (fun y : Fin n → ZMod m ↦ (cyclicPowerBinomialEigenvalue n m k y : ℂ)) := by
  let hN := IsNormalWeight.binomialWeight (instIsNormalWeightZeroCoordWeight n m) k
  have hconj : ∀ s t : Multiplicative (Fin n → ZMod m),
      (binomialWeight (zeroCoordWeight n m) k (t * s * t⁻¹) : ℂ) =
        (binomialWeight (zeroCoordWeight n m) k s : ℂ) :=
    fun s t ↦ congrArg Nat.cast (hN.conj_eq s t)
  rw [spectrum_rightWalkMatrix_of_isConjInvariant (cyclicPowerRep n m)
    (pairwise_isEmpty_equiv_cyclicPowerRep n m) (card_fin_zmod_eq_card_conjClasses n m) hconj]
  ext μ
  simp only [Set.mem_range, cayleyEigenvalue_zeroCoordWeight_binomial n m hk]

/-- For `[NeZero m]` and `k ≤ n`, the real spectrum of the `k`-th binomial Cayley adjacency
matrix on `Multiplicative (Fin n → ZMod m)` is the range of
`fun y : Fin n → ZMod m ↦ (cyclicPowerBinomialEigenvalue n m k y : ℝ)`. -/
theorem spectrum_realRightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    spectrum ℝ (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))) =
      Set.range (fun y : Fin n → ZMod m ↦ (cyclicPowerBinomialEigenvalue n m k y : ℝ)) := by
  let hN := IsNormalWeight.binomialWeight (instIsNormalWeightZeroCoordWeight n m) k
  have hinv : ∀ x : Multiplicative (Fin n → ZMod m),
      (binomialWeight (zeroCoordWeight n m) k x⁻¹ : ℝ) =
        (binomialWeight (zeroCoordWeight n m) k x : ℝ) :=
    fun x ↦ congrArg Nat.cast (hN.inv_eq x)
  have hconj : ∀ s t : Multiplicative (Fin n → ZMod m),
      (binomialWeight (zeroCoordWeight n m) k (t * s * t⁻¹) : ℝ) =
        (binomialWeight (zeroCoordWeight n m) k s : ℝ) :=
    fun s t ↦ congrArg Nat.cast (hN.conj_eq s t)
  rw [spectrum_realRightWalkMatrix (cyclicPowerRep n m)
    (pairwise_isEmpty_equiv_cyclicPowerRep n m) (card_fin_zmod_eq_card_conjClasses n m)
    hinv hconj]
  ext ν
  simp only [Set.mem_range, Complex.ofReal_natCast,
    cayleyEigenvalue_zeroCoordWeight_binomial n m hk, Complex.natCast_re]

/-- Exact complex eigenspace multiplicity formula: each `y : Fin n → ZMod m` contributes `1` to
the multiplicity of `cyclicPowerBinomialEigenvalue n m k y`. -/
theorem finrank_eigenspace_rightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (TauCeti.rightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℂ)))) μ) =
      (Finset.univ.filter (fun y : Fin n → ZMod m ↦
        (cyclicPowerBinomialEigenvalue n m k y : ℂ) = μ)).card := by
  classical
  rw [finrank_eigenspace_rightWalkMatrix_of_isNormalWeight (binomialWeight (zeroCoordWeight n m) k)
    (cyclicPowerRep n m) (pairwise_isEmpty_equiv_cyclicPowerRep n m)
    (card_fin_zmod_eq_card_conjClasses n m) μ]
  simp_rw [cayleyEigenvalue_zeroCoordWeight_binomial n m hk, Module.finrank_self, one_pow,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- Exact real eigenspace multiplicity formula: each `y : Fin n → ZMod m` contributes `1` to the
multiplicity of `cyclicPowerBinomialEigenvalue n m k y`. -/
theorem finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) (ν : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℝ)))) ν) =
      (Finset.univ.filter (fun y : Fin n → ZMod m ↦
        (cyclicPowerBinomialEigenvalue n m k y : ℝ) = ν)).card := by
  classical
  rw [finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight (zeroCoordWeight n m) k) (cyclicPowerRep n m)
    (pairwise_isEmpty_equiv_cyclicPowerRep n m) (card_fin_zmod_eq_card_conjClasses n m) ν]
  simp_rw [cayleyEigenvalue_zeroCoordWeight_binomial n m hk, Complex.natCast_re,
    Module.finrank_self, one_pow, Finset.sum_const, smul_eq_mul, mul_one]

/-- Each character `y : Fin n → ZMod m` contributes at least `1` to the multiplicity of its
real eigenvalue. -/
theorem one_le_finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) (y : Fin n → ZMod m) :
    1 ≤ Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))))
      (cyclicPowerBinomialEigenvalue n m k y : ℝ)) := by
  rw [finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight n m hk]
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩⟩

/-- Integrality: every Cayley eigenvalue of `binomialWeight (zeroCoordWeight n m) k` on
`cyclicPowerRep n m y` is an integer. -/
theorem exists_int_eq_cayleyEigenvalue_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n)
    (y : Fin n → ZMod m) :
    ∃ z : ℤ, (z : ℂ) = cayleyEigenvalue
      (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ)) (cyclicPowerRep n m y) := by
  refine ⟨(cyclicPowerBinomialEigenvalue n m k y : ℤ), ?_⟩
  rw [cayleyEigenvalue_zeroCoordWeight_binomial n m hk y, Int.cast_natCast]

/-- Spectral bounds: for `k ≤ n`,
$0 \le \lambda_{\mathbf{y}} \le m^{n-k} \binom{n}{k}$. -/
theorem cyclicPowerBinomialEigenvalue_bounds (n m : ℕ) {k : ℕ} (hk : k ≤ n) (y : Fin n → ZMod m) :
    0 ≤ (cyclicPowerBinomialEigenvalue n m k y : ℝ) ∧
      (cyclicPowerBinomialEigenvalue n m k y : ℝ) ≤ ((m ^ (n - k) * n.choose k : ℕ) : ℝ) := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  rw [cyclicPowerBinomialEigenvalue_def]
  have hch : (zeroCoordWeight n m (Multiplicative.ofAdd y)).choose (n - k) ≤ n.choose k := by
    rw [← Nat.choose_symm hk]
    exact Nat.choose_le_choose (n - k) (zeroCoordWeight_le n m _)
  exact_mod_cast Nat.mul_le_mul_left (m ^ (n - k)) hch

/-- Upper-bound saturation: `y = 0` always attains `m ^ (n - k) * n.choose k` for `k ≤ n`. -/
theorem cyclicPowerBinomialEigenvalue_zero (n m : ℕ) {k : ℕ} (hk : k ≤ n) :
    cyclicPowerBinomialEigenvalue n m k 0 = m ^ (n - k) * n.choose k := by
  rw [cyclicPowerBinomialEigenvalue_def, zeroCoordWeight_ofAdd_zero, Nat.choose_symm hk]

/-- When `k = n`, every character yields the eigenvalue `1`. -/
@[simp]
theorem cyclicPowerBinomialEigenvalue_self (n m : ℕ) (y : Fin n → ZMod m) :
    cyclicPowerBinomialEigenvalue n m n y = 1 := by
  simp [cyclicPowerBinomialEigenvalue_def]

/-- When `2 ≤ m` and `k < n`, the all-ones vector gives eigenvalue `0`. -/
theorem cyclicPowerBinomialEigenvalue_one_eq_zero {n m k : ℕ} (hm : 2 ≤ m) (hk : k < n) :
    cyclicPowerBinomialEigenvalue n m k (fun _ ↦ 1) = 0 := by
  rw [cyclicPowerBinomialEigenvalue_def, zeroCoordWeight_ofAdd_one hm,
    Nat.choose_eq_zero_of_lt (by omega), mul_zero]

/-- Lower-bound saturation: for `2 ≤ m` and `k ≤ n`, `0` occurs as an eigenvalue if and only if
`k < n`. -/
theorem exists_cyclicPowerBinomialEigenvalue_eq_zero_iff {n m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ n) :
    (∃ y : Fin n → ZMod m, cyclicPowerBinomialEigenvalue n m k y = 0) ↔ k < n := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hge
    have hkn : k = n := by omega
    subst hkn
    rw [cyclicPowerBinomialEigenvalue_self] at hy
    exact one_ne_zero hy
  · intro hlt
    exact ⟨fun _ ↦ 1, cyclicPowerBinomialEigenvalue_one_eq_zero hm hlt⟩

/-- The weighted degree of `binomialWeight (zeroCoordWeight n m) k` equals
`m ^ (n - k) * n.choose k` for `k ≤ n`. -/
theorem weightedDegree_binomial_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    weightedDegree (binomialWeight (zeroCoordWeight n m) k) = m ^ (n - k) * n.choose k := by
  rw [weightedDegree_def,
    ← Finset.sum_fiberwise_of_maps_to (g := zeroCoordWeight n m) (t := Finset.Icc 0 n)
      (fun x _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, zeroCoordWeight_le n m x⟩)]
  have hsplit : Finset.Icc 0 n = Finset.Ico 0 k ∪ Finset.Icc k n := by
    ext z; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hlow : ∑ z ∈ Finset.Ico 0 k,
      ∑ x ∈ Finset.univ.filter (fun x : Multiplicative (Fin n → ZMod m) ↦
          zeroCoordWeight n m x = z), binomialWeight (zeroCoordWeight n m) k x = 0 :=
    Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun x hx ↦ by
      rw [binomialWeight_apply, (Finset.mem_filter.mp hx).2,
        Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hz).2]
  rw [hsplit, Finset.sum_union hdisj, hlow, zero_add]
  have hhigh :
      ∑ z ∈ Finset.Icc k n,
          ∑ x ∈ Finset.univ.filter (fun x : Multiplicative (Fin n → ZMod m) ↦
              zeroCoordWeight n m x = z), binomialWeight (zeroCoordWeight n m) k x =
        ∑ r ∈ Finset.range (n - k + 1),
          n.choose k * ((m - 1) ^ r * 1 ^ (n - k - r) * (n - k).choose r) := by
    have hconst :
        ∑ z ∈ Finset.Icc k n,
            ∑ x ∈ Finset.univ.filter (fun x : Multiplicative (Fin n → ZMod m) ↦
                zeroCoordWeight n m x = z), binomialWeight (zeroCoordWeight n m) k x =
          ∑ z ∈ Finset.Icc k n, z.choose k * (n.choose z * (m - 1) ^ (n - z)) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Finset.sum_congr rfl fun x hx ↦ by
              rw [binomialWeight_apply, (Finset.mem_filter.mp hx).2],
          Finset.sum_const, smul_eq_mul, mul_comm, card_zeroCoordWeight_eq n m z]
    rw [hconst]
    refine Finset.sum_bij (fun z _ ↦ n - z) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
      (fun r hr ↦ ?_) (fun z hz ↦ ?_)
    · rw [Finset.mem_Icc] at hz; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hz₁ hz₂; omega
    · rw [Finset.mem_range] at hr
      exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hz
      have hcm := Nat.choose_mul (n := n) (k := n - k) (s := n - z) (by omega)
      rw [Nat.choose_symm hk, Nat.choose_symm hz.2, show n - (n - z) = z by omega,
        show n - k - (n - z) = z - k by omega, Nat.choose_symm hz.1] at hcm
      rw [one_pow, mul_one]
      calc z.choose k * (n.choose z * (m - 1) ^ (n - z))
          = (n.choose z * z.choose k) * (m - 1) ^ (n - z) := by ring
        _ = (n.choose k * (n - k).choose (n - z)) * (m - 1) ^ (n - z) := by rw [← hcm]
        _ = n.choose k * ((m - 1) ^ (n - z) * (n - k).choose (n - z)) := by ring
  have hpow : ∑ r ∈ Finset.range (n - k + 1),
      (m - 1) ^ r * 1 ^ (n - k - r) * (n - k).choose r = m ^ (n - k) := by
    have hp := (add_pow (m - 1) 1 (n - k)).symm
    rw [Nat.sub_add_cancel (NeZero.pos m)] at hp
    simpa only [Nat.cast_id] using hp
  rw [hhigh, ← Finset.mul_sum, hpow, mul_comm]

/-- The combinatorial Laplacian of the `k`-th binomial Cayley graph on
`Multiplicative (Fin n → ZMod m)`. -/
noncomputable def cyclicPowerBinomialLaplacian (n m k : ℕ) [NeZero m] :
    Matrix (Multiplicative (Fin n → ZMod m)) (Multiplicative (Fin n → ZMod m)) ℝ :=
  (weightedDegree (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℝ))) • 1 -
    realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ))

theorem cyclicPowerBinomialLaplacian_def (n m k : ℕ) [NeZero m] :
    cyclicPowerBinomialLaplacian n m k =
      (weightedDegree (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℝ))) • 1 -
        realRightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℝ)) := (rfl)

/-- Positive semidefiniteness of `cyclicPowerBinomialLaplacian n m k`. -/
theorem posSemidef_cyclicPowerBinomialLaplacian (n m k : ℕ) [NeZero m] :
    (cyclicPowerBinomialLaplacian n m k).PosSemidef := by
  classical
  let ω : Multiplicative (Fin n → ZMod m) → ℝ :=
    fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℝ)
  have hinv : ∀ x, ω x⁻¹ = ω x := fun x ↦
    congrArg Nat.cast (IsNormalWeight.binomialWeight (instIsNormalWeightZeroCoordWeight n m) k
      |>.inv_eq x)
  have hHermL : (cyclicPowerBinomialLaplacian n m k).IsHermitian := by
    rw [cyclicPowerBinomialLaplacian_def]
    exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (weightedDegree ω))).sub
      (isHermitian_realRightWalkMatrix hinv)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermL fun v ↦ ?_
  have hquad : star v ⬝ᵥ (cyclicPowerBinomialLaplacian n m k *ᵥ v) =
      (1 / 2 : ℝ) * ∑ g : Multiplicative (Fin n → ZMod m),
        ∑ r : Multiplicative (Fin n → ZMod m), ω r * (v g - v (r * g)) ^ 2 := by
    rw [cyclicPowerBinomialLaplacian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, star_trivial]
    have hdeg_sum : weightedDegree ω * (v ⬝ᵥ v) =
        ∑ g : Multiplicative (Fin n → ZMod m),
          ∑ r : Multiplicative (Fin n → ZMod m), ω r * (v g) ^ 2 := by
      rw [weightedDegree_def, dotProduct, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by rw [sq]
    have hshift :
        ∑ g : Multiplicative (Fin n → ZMod m),
            ∑ r : Multiplicative (Fin n → ZMod m), ω r * (v (r * g)) ^ 2 =
          ∑ g : Multiplicative (Fin n → ZMod m),
            ∑ r : Multiplicative (Fin n → ZMod m), ω r * (v g) ^ 2 := by
      calc ∑ g, ∑ r, ω r * (v (r * g)) ^ 2
          = ∑ r, ∑ g, ω r * (v (r * g)) ^ 2 := Finset.sum_comm
        _ = ∑ r, ∑ g, ω r * (v g) ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun _ ↦ rfl
        _ = ∑ g, ∑ r, ω r * (v g) ^ 2 := Finset.sum_comm
    have hwalk : v ⬝ᵥ (realRightWalkMatrix ω *ᵥ v) =
        ∑ g : Multiplicative (Fin n → ZMod m),
          ∑ r : Multiplicative (Fin n → ZMod m), ω r * v g * v (r * g) := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [realRightWalkMatrix_mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexpand :
        ∑ g : Multiplicative (Fin n → ZMod m),
            ∑ r : Multiplicative (Fin n → ZMod m), ω r * (v g - v (r * g)) ^ 2 =
          (∑ g, ∑ r, ω r * (v g) ^ 2) + (∑ g, ∑ r, ω r * (v (r * g)) ^ 2) -
            2 * ∑ g, ∑ r, ω r * v g * v (r * g) := by
      have hsub : ∀ g r : Multiplicative (Fin n → ZMod m),
          ω r * (v g - v (r * g)) ^ 2 =
            (ω r * (v g) ^ 2 + ω r * (v (r * g)) ^ 2) - 2 * (ω r * v g * v (r * g)) :=
        fun _ _ ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change weightedDegree ω • (v ⬝ᵥ v) - v ⬝ᵥ (realRightWalkMatrix ω *ᵥ v) = _
    rw [hexpand, hshift, ← hdeg_sum, ← hwalk, smul_eq_mul]
    ring
  rw [hquad]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Alternative upper bound from Laplacian positive semidefiniteness: every real eigenvalue of the
`k`-th binomial Cayley graph on `Multiplicative (Fin n → ZMod m)` is at most
`m ^ (n - k) * n.choose k`. -/
theorem eigenvalue_le_weightedDegree_of_cyclicPowerBinomialLaplacian (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) {ν : ℝ}
    (hν : Module.End.HasEigenvalue (Matrix.toLin' (realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ)))) ν) :
    ν ≤ ((m ^ (n - k) * n.choose k : ℕ) : ℝ) := by
  obtain ⟨v, hv_eig, hv0⟩ := hν.exists_hasEigenvector
  have hv_mul : realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ)) *ᵥ v = ν • v := by
    simpa [Matrix.toLin'_apply] using hv_eig
  have hpsd := (posSemidef_cyclicPowerBinomialLaplacian n m k).dotProduct_mulVec_nonneg v
  have hdegR : weightedDegree
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ)) =
      ((m ^ (n - k) * n.choose k : ℕ) : ℝ) := by
    rw [weightedDegree_def, ← Nat.cast_sum, ← weightedDegree_def,
      weightedDegree_binomial_zeroCoordWeight n m hk]
  rw [cyclicPowerBinomialLaplacian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hv_mul, dotProduct_sub, dotProduct_smul, dotProduct_smul, star_trivial, smul_eq_mul,
    smul_eq_mul, hdegR, sub_nonneg] at hpsd
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (fun h ↦ hv0 (dotProduct_self_eq_zero.mp h.symm))
  exact le_of_mul_le_mul_right hpsd hvv

end SpectrumAndLaplacian

/-! ### 5. Exact Eigenspace Multiplicities, Kernel, Rank, and the $k = n$ Counterexample -/

section MultiplicitiesKernelRank

private lemma cyclicPowerBinomialEigenvalue_eq_zero_iff (n m : ℕ) [NeZero m] {k : ℕ}
    (y : Fin n → ZMod m) :
    cyclicPowerBinomialEigenvalue n m k y = 0 ↔
      zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k := by
  rw [cyclicPowerBinomialEigenvalue_def, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (NeZero.ne m)), Nat.choose_eq_zero_iff]

/-- Exact real multiplicity of the eigenvalue `0` for `k ≤ n`: equals
$\sum_{t < n - k} \binom{n}{t} (m - 1)^{n - t}$. -/
theorem finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_zero (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℝ)))) 0) =
      ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) := by
  rw [finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight n m hk 0]
  have hfilt : Finset.univ.filter (fun y : Fin n → ZMod m ↦
        (cyclicPowerBinomialEigenvalue n m k y : ℝ) = 0) =
      Finset.univ.filter (fun y : Fin n → ZMod m ↦
        zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_eq_zero,
      cyclicPowerBinomialEigenvalue_eq_zero_iff]
  rw [hfilt, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun y : Fin n → ZMod m ↦ zeroCoordWeight n m (Multiplicative.ofAdd y))
      (t := Finset.range (n - k))
      (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hsub : (Finset.univ.filter (fun y : Fin n → ZMod m ↦
          zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k)).filter
        (fun y ↦ zeroCoordWeight n m (Multiplicative.ofAdd y) = t) =
      Finset.univ.filter (fun y : Fin n → ZMod m ↦
        zeroCoordWeight n m (Multiplicative.ofAdd y) = t) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ Finset.mem_range.mp ht, h⟩⟩
  rw [← Finset.card_eq_sum_ones, hsub, card_fin_zmod_zeroCoordWeight_eq n m t]

/-- Exact complex multiplicity of the eigenvalue `0` for `k ≤ n`. -/
theorem finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_zero (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) :
    Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (TauCeti.rightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℂ)))) 0) =
      ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) := by
  have hmap : (realRightWalkMatrix (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ))).map Complex.ofReal =
      TauCeti.rightWalkMatrix (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ)) := by simp
  rw [← hmap, ← Complex.ofReal_zero, finrank_eigenspace_realMatrix_map_ofReal]
  exact finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_zero n m hk

/-- When `k < n` and `[NeZero m]`, the eigenvalue formula $t \mapsto m^{n-k} \binom{t}{n-k}$ is
strictly increasing on $\{t \in \mathbb{N} \mid n - k \le t\}$. -/
theorem strictMonoOn_cyclicPowerBinomialEigenvalue_formula (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k < n) :
    StrictMonoOn (fun t : ℕ ↦ m ^ (n - k) * t.choose (n - k)) {t : ℕ | n - k ≤ t} := by
  intro a ha b _ hab
  refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (NeZero.pos m) _)
  have hstep : ∀ s : ℕ, n - k ≤ s → s.choose (n - k) < (s + 1).choose (n - k) := fun s hs ↦ by
    have hd : n - k = (n - k - 1) + 1 := by omega
    rw [hd, Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  have hmono : ∀ d : ℕ, a.choose (n - k) < (a + (d + 1)).choose (n - k) := fun d ↦ by
    induction d with
    | zero => exact hstep a ha
    | succ d ih =>
      rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega]
      exact ih.trans (hstep (a + (d + 1)) (by have : n - k ≤ a := ha; omega))
  rw [show b = a + ((b - a - 1) + 1) by omega]
  exact hmono (b - a - 1)

/-- For `k < n` and `n - k ≤ t`, the exact real eigenspace multiplicity of
`m ^ (n - k) * t.choose (n - k)` is `n.choose t * (m - 1) ^ (n - t)`. -/
theorem finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt (n m : ℕ) [NeZero m] {k t : ℕ}
    (hk : k < n) (ht1 : n - k ≤ t) :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℝ))))
        ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℝ)) =
      n.choose t * (m - 1) ^ (n - t) := by
  rw [finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight n m hk.le]
  have hfilt : Finset.univ.filter (fun y : Fin n → ZMod m ↦
        (cyclicPowerBinomialEigenvalue n m k y : ℝ) = ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℝ)) =
      Finset.univ.filter (fun y : Fin n → ZMod m ↦
        zeroCoordWeight n m (Multiplicative.ofAdd y) = t) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_inj]
    constructor
    · intro heq
      have hpos : 0 < m ^ (n - k) * t.choose (n - k) :=
        Nat.mul_pos (pow_pos (NeZero.pos m) _) (Nat.choose_pos ht1)
      have hge : n - k ≤ zeroCoordWeight n m (Multiplicative.ofAdd y) := by
        by_contra hlt
        have h0 := (cyclicPowerBinomialEigenvalue_eq_zero_iff n m y).mpr (not_le.mp hlt)
        omega
      exact (strictMonoOn_cyclicPowerBinomialEigenvalue_formula n m hk).injOn hge ht1 heq
    · intro hwt; rw [cyclicPowerBinomialEigenvalue_def, hwt]
  rw [hfilt, card_fin_zmod_zeroCoordWeight_eq n m t]

/-- Complex version of `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt`. -/
theorem finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_of_lt (n m : ℕ) [NeZero m] {k t : ℕ}
    (hk : k < n) (ht1 : n - k ≤ t) :
    Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (TauCeti.rightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) k x : ℂ))))
        ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℂ)) =
      n.choose t * (m - 1) ^ (n - t) := by
  have hmap : (realRightWalkMatrix (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℝ))).map Complex.ofReal =
      TauCeti.rightWalkMatrix (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ)) := by simp
  rw [← hmap, show ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℂ) =
      (((m ^ (n - k) * t.choose (n - k) : ℕ) : ℝ) : ℂ) by simp,
    finrank_eigenspace_realMatrix_map_ofReal]
  exact finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt n m hk ht1

/-- For `2 ≤ m`, `k < n`, and `t ∈ {n - k, …, n}`, the positive integer
`m ^ (n - k) * t.choose (n - k)` is a genuine eigenvalue of `realRightWalkMatrix` with positive
multiplicity `n.choose t * (m - 1) ^ (n - t)`. -/
theorem hasEigenvalue_realRightWalkMatrix_zeroCoordWeight_of_lt {n m k t : ℕ} [NeZero m]
    (hm : 2 ≤ m) (hk : k < n) (ht1 : n - k ≤ t) (ht2 : t ≤ n) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))))
      ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℝ) := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hzero : Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))))
      ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℝ)) = 0 := by
    rw [hbot, finrank_bot]
  rw [finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_of_lt n m hk ht1] at hzero
  have hpos : 0 < n.choose t * (m - 1) ^ (n - t) :=
    Nat.mul_pos (Nat.choose_pos ht2) (pow_pos (by omega) _)
  omega

private lemma exists_zeroCoordWeight_eq {n m t : ℕ} [NeZero m] (hm : 2 ≤ m) (ht : t ≤ n) :
    ∃ y : Fin n → ZMod m, zeroCoordWeight n m (Multiplicative.ofAdd y) = t := by
  have hpos : 0 < (Finset.univ.filter (fun y : Fin n → ZMod m ↦
      zeroCoordWeight n m (Multiplicative.ofAdd y) = t)).card := by
    rw [card_fin_zmod_zeroCoordWeight_eq n m t]
    exact Nat.mul_pos (Nat.choose_pos ht) (pow_pos (by omega) _)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

private lemma range_cyclicPowerBinomialEigenvalue_of_lt {n m k : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hk : k < n) :
    Set.range (cyclicPowerBinomialEigenvalue n m k) =
      insert 0 ((fun t : ℕ ↦ m ^ (n - k) * t.choose (n - k)) '' Set.Icc (n - k) n) := by
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hlt : zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k
    · exact Or.inl ((cyclicPowerBinomialEigenvalue_eq_zero_iff n m y).mpr hlt)
    · exact Or.inr ⟨zeroCoordWeight n m (Multiplicative.ofAdd y),
        ⟨not_lt.mp hlt, zeroCoordWeight_le n m _⟩, rfl⟩
  · rintro (rfl | ⟨t, ⟨_, ht2⟩, rfl⟩)
    · exact ⟨fun _ ↦ 1, cyclicPowerBinomialEigenvalue_one_eq_zero hm hk⟩
    · obtain ⟨y, hy⟩ := exists_zeroCoordWeight_eq hm ht2
      exact ⟨y, by rw [cyclicPowerBinomialEigenvalue_def, hy]⟩

/-- For `2 ≤ m` and `k < n`, the real spectrum of the `k`-th binomial Cayley adjacency matrix on
`Multiplicative (Fin n → ZMod m)` consists precisely of `0` together with
`m ^ (n - k) * t.choose (n - k)` for `t ∈ Set.Icc (n - k) n`. -/
theorem spectrum_realRightWalkMatrix_zeroCoordWeight_of_lt {n m k : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hk : k < n) :
    spectrum ℝ (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))) =
      insert 0 ((fun t : ℕ ↦ ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℝ)) ''
        Set.Icc (n - k) n) := by
  rw [spectrum_realRightWalkMatrix_zeroCoordWeight n m hk.le,
    show (fun y : Fin n → ZMod m ↦ (cyclicPowerBinomialEigenvalue n m k y : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ cyclicPowerBinomialEigenvalue n m k from rfl,
    Set.range_comp, range_cyclicPowerBinomialEigenvalue_of_lt hm hk,
    Set.image_insert_eq, Nat.cast_zero, Set.image_image]

/-- Complex version of `spectrum_realRightWalkMatrix_zeroCoordWeight_of_lt`. -/
theorem spectrum_rightWalkMatrix_zeroCoordWeight_of_lt {n m k : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hk : k < n) :
    spectrum ℂ (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ))) =
      insert 0 ((fun t : ℕ ↦ ((m ^ (n - k) * t.choose (n - k) : ℕ) : ℂ)) ''
        Set.Icc (n - k) n) := by
  rw [spectrum_rightWalkMatrix_zeroCoordWeight n m hk.le,
    show (fun y : Fin n → ZMod m ↦ (cyclicPowerBinomialEigenvalue n m k y : ℂ)) =
      (Nat.cast : ℕ → ℂ) ∘ cyclicPowerBinomialEigenvalue n m k from rfl,
    Set.range_comp, range_cyclicPowerBinomialEigenvalue_of_lt hm hk,
    Set.image_insert_eq, Nat.cast_zero, Set.image_image]

/-- When `k = n`, every character yields the single eigenvalue `1`, so its real eigenspace
multiplicity equals the full space dimension `m ^ n`. -/
theorem finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_self (n m : ℕ) [NeZero m] :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) n x : ℝ)))) 1) =
      m ^ n := by
  rw [finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight n m le_rfl 1]
  simp [ZMod.card]

/-- Complex version of `finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_self`. -/
theorem finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_self (n m : ℕ) [NeZero m] :
    Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (TauCeti.rightWalkMatrix
          (fun x : Multiplicative (Fin n → ZMod m) ↦
            (binomialWeight (zeroCoordWeight n m) n x : ℂ)))) 1) =
      m ^ n := by
  rw [finrank_eigenspace_rightWalkMatrix_zeroCoordWeight n m le_rfl 1]
  simp [ZMod.card]

/-- When `k = n` and `[NeZero m]`, the real spectrum of the `n`-th binomial Cayley adjacency matrix
on `Multiplicative (Fin n → ZMod m)` is `{1}`. -/
theorem spectrum_realRightWalkMatrix_zeroCoordWeight_self (n m : ℕ) [NeZero m] :
    spectrum ℝ (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) n x : ℝ))) = {1} := by
  rw [spectrum_realRightWalkMatrix_zeroCoordWeight n m le_rfl]
  ext ν
  simp only [Set.mem_range, cyclicPowerBinomialEigenvalue_self, Nat.cast_one,
    Set.mem_singleton_iff, exists_const]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Complex version of `spectrum_realRightWalkMatrix_zeroCoordWeight_self`. -/
theorem spectrum_rightWalkMatrix_zeroCoordWeight_self (n m : ℕ) [NeZero m] :
    spectrum ℂ (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) n x : ℂ))) = {1} := by
  rw [spectrum_rightWalkMatrix_zeroCoordWeight n m le_rfl]
  ext μ
  simp only [Set.mem_range, cyclicPowerBinomialEigenvalue_self, Nat.cast_one,
    Set.mem_singleton_iff, exists_const]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Concrete witness for the `k = n` boundary case on `(\mathbb{Z}_2)^2`: for `m = 2, n = 2,
k = 2, t = 0`, the eigenvalue `2^(2-2) * Nat.choose 0 (2-2) = 1` has eigenspace dimension `4`,
whereas `Nat.choose 2 0 * (2 - 1)^(2 - 0) = 1 ≠ 4`. -/
theorem cor_rank_Zm_n_kn_counterexample :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun x : Multiplicative (Fin 2 → ZMod 2) ↦
            (binomialWeight (zeroCoordWeight 2 2) 2 x : ℝ))))
        ((2 ^ (2 - 2) * Nat.choose 0 (2 - 2) : ℕ) : ℝ)) = 4 ∧
      Nat.choose 2 0 * (2 - 1) ^ (2 - 0) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun x : Multiplicative (Fin 2 → ZMod 2) ↦
            (binomialWeight (zeroCoordWeight 2 2) 2 x : ℝ))))
        ((2 ^ (2 - 2) * Nat.choose 0 (2 - 2) : ℕ) : ℝ)) ≠
        Nat.choose 2 0 * (2 - 1) ^ (2 - 0) := by
  have h1 : ((2 ^ (2 - 2) * Nat.choose 0 (2 - 2) : ℕ) : ℝ) = 1 := by norm_num
  have hdim :
      Module.finrank ℝ (Module.End.eigenspace
          (Matrix.toLin' (realRightWalkMatrix
            (fun x : Multiplicative (Fin 2 → ZMod 2) ↦
              (binomialWeight (zeroCoordWeight 2 2) 2 x : ℝ))))
          ((2 ^ (2 - 2) * Nat.choose 0 (2 - 2) : ℕ) : ℝ)) = 4 := by
    rw [h1]
    exact finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_self 2 2
  refine ⟨hdim, by decide, by rw [hdim]; decide⟩

/-- Real kernel dimension of the `k`-th binomial Cayley adjacency matrix on
`Multiplicative (Fin n → ZMod m)` for `k ≤ n`. -/
theorem finrank_ker_realRightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))))) =
      ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) := by
  rw [← Module.End.eigenspace_zero]
  exact finrank_eigenspace_realRightWalkMatrix_zeroCoordWeight_zero n m hk

/-- Complex kernel dimension of the `k`-th binomial Cayley adjacency matrix on
`Multiplicative (Fin n → ZMod m)` for `k ≤ n`. -/
theorem finrank_ker_rightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ))))) =
      ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) := by
  rw [← Module.End.eigenspace_zero]
  exact finrank_eigenspace_rightWalkMatrix_zeroCoordWeight_zero n m hk

private lemma sum_rank_add_sum_ker_eq_pow (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    (∑ s ∈ Finset.range (k + 1), n.choose s * (m - 1) ^ s) +
      (∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t)) = m ^ n := by
  have htail :
      ∑ t ∈ Finset.range (n - k), n.choose t * (m - 1) ^ (n - t) =
        ∑ s ∈ Finset.Ico (k + 1) (n + 1), n.choose s * (m - 1) ^ s := by
    refine Finset.sum_bij (fun t _ ↦ n - t) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
      (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_range] at ht₁ ht₂; omega
    · rw [Finset.mem_Ico] at hs; exact ⟨n - s, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at ht; rw [Nat.choose_symm (by omega)]
  rw [htail, Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ n + 1)]
  have hpow : m ^ n = ∑ s ∈ Finset.range (n + 1), (m - 1) ^ s * 1 ^ (n - s) * n.choose s := by
    have hp := add_pow (m - 1) 1 n
    rw [Nat.sub_add_cancel (NeZero.pos m)] at hp
    simpa only [Nat.cast_id] using hp
  rw [hpow]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [one_pow, mul_one, mul_comm]

/-- Real rank of the `k`-th binomial Cayley adjacency matrix on `Multiplicative (Fin n → ZMod m)`
for `k ≤ n`: equals $\sum_{s = 0}^k \binom{n}{s} (m - 1)^s$. -/
theorem rank_realRightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ))) =
      ∑ s ∈ Finset.range (k + 1), n.choose s * (m - 1) ^ s := by
  let A := realRightWalkMatrix (fun x : Multiplicative (Fin n → ZMod m) ↦
    (binomialWeight (zeroCoordWeight n m) k x : ℝ))
  have hrk : Matrix.rank A + Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) = m ^ n := by
    rw [Matrix.rank, ← Matrix.toLin'_apply',
      LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A), Module.finrank_pi,
      Fintype.card_of_bijective Multiplicative.toAdd.bijective, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hker := finrank_ker_realRightWalkMatrix_zeroCoordWeight n m hk
  have htot := sum_rank_add_sum_ker_eq_pow n m hk
  change Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) = _ at hker
  rw [hker] at hrk
  change Matrix.rank A = _
  omega

/-- Complex rank of the `k`-th binomial Cayley adjacency matrix on
`Multiplicative (Fin n → ZMod m)` for `k ≤ n`. -/
theorem rank_rightWalkMatrix_zeroCoordWeight (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    Matrix.rank (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ))) =
      ∑ s ∈ Finset.range (k + 1), n.choose s * (m - 1) ^ s := by
  let A := TauCeti.rightWalkMatrix (fun x : Multiplicative (Fin n → ZMod m) ↦
    (binomialWeight (zeroCoordWeight n m) k x : ℂ))
  have hrk : Matrix.rank A + Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = m ^ n := by
    rw [Matrix.rank, ← Matrix.toLin'_apply',
      LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A), Module.finrank_pi,
      Fintype.card_of_bijective Multiplicative.toAdd.bijective, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hker := finrank_ker_rightWalkMatrix_zeroCoordWeight n m hk
  have htot := sum_rank_add_sum_ker_eq_pow n m hk
  change Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = _ at hker
  rw [hker] at hrk
  change Matrix.rank A = _
  omega

end MultiplicitiesKernelRank

end Papers.arxiv_2305_11249
