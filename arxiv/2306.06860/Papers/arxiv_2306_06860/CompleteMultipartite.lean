module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.Defs
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SimpleGraph.Energetic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectra and Eigenvalue Indices of Complete Multipartite Graphs

Formalization of the complete multipartite spectral analysis from Section 2.1
(`paper-clean.tex:142-220`) of Pavlíková, Ševčovič, and Širáň (`arXiv:2306.06860`), stated on
canonical `SimpleGraph.completeMultipartiteGraphFin`, `completeBipartiteGraph`,
`SimpleGraph.cycleGraph`, and the spectral index definitions from
`Papers.arxiv_2306_06860.Defs`.

## Main declarations

- **Dispersion & quotient correspondence**: `multipartitePsi`, `multipartiteQuotientMatrix`,
  `charpoly_multipartiteQuotientMatrix`,
  `charpoly_adjMatrix_completeMultipartiteGraphFin_eq_X_pow_mul`,
  `eval_charpoly_multipartiteQuotientMatrix`,
  `isRoot_charpoly_multipartiteQuotientMatrix_iff_multipartitePsi_eq_one`,
  `isRoot_charpoly_completeMultipartiteGraphFin_iff_of_ne_zero`,
  `isRoot_charpoly_completeMultipartiteGraphFin_iff_of_not_mem`,
  `exists_adjEigenvalues_eq_iff_multipartitePsi_eq_one`,
  `exists_adjEigenvalues_eq_of_multipartitePsi_eq_one`, `adjMatrix_mulVec_dispersionVec`.
- **Bounds, strict-interval roots & multiplicities**: `multipartitePsi_le_div_add_div`,
  `adjEigenvalues_completeMultipartiteGraphFin_mem_Icc`,
  `existsUnique_adjEigenvalues_in_Ioo_of_lt`,
  `X_add_C_pow_sub_one_dvd_charpoly_multipartiteQuotientMatrix`,
  `rootMultiplicity_completeMultipartiteGraphFin_eq_card_filter_sub_one`,
  `le_rootMultiplicity_completeMultipartiteGraphFin`,
  `rootMultiplicity_completeMultipartiteGraphFin_eq`.
- **Median eigenvalues, index bounds & `K_m` attainment**:
  `lambdaPlus_completeMultipartiteGraphFin_eq`, `lambdaPlus_completeMultipartiteGraphFin_bounds`,
  `lambdaMinus_completeMultipartiteGraphFin_eq`,
  `lambdaMinus_completeMultipartiteGraphFin_bounds`,
  `spectralGap_completeMultipartiteGraphFin_le`, `spectralIndex_completeMultipartiteGraphFin_le`,
  `spectralPower_completeMultipartiteGraphFin_eq_two_mul_lambdaPlus`,
  `spectralPower_completeMultipartiteGraphFin_le`, `lambdaPlus_top`, `lambdaMinus_top`,
  `spectralGap_top`, `spectralIndex_top`, `spectralPower_top`.
- **Esser–Harary comparison, quotient eigenvectors & bipartite/tripartite cases**:
  `sub_div_le_sub_first`, `isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_mulVec`,
  `isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_transpose_mulVec`,
  `transpose_multipartiteQuotientMatrix_mulVec_blockSum`,
  `isRoot_charpoly_completeMultipartiteGraphFin_iff_exists_mulVec`,
  `isRoot_charpoly_completeMultipartiteGraphFin_iff_exists_transpose_mulVec`,
  `completeMultipartiteGraphFin_two_two_quotient_zero_counterexample`,
  `completeBipartiteIsoMultipartite`, `charpoly_adjMatrix_completeBipartiteGraph`,
  `roots_charpoly_adjMatrix_completeBipartiteGraph`, `adjEigenvalues_completeBipartiteGraph`,
  `lambdaPlus_completeBipartiteGraph`, `lambdaMinus_completeBipartiteGraph`,
  `spectralGap_completeBipartiteGraph`, `spectralPower_completeBipartiteGraph`,
  `spectralIndex_completeBipartiteGraph`, `spectralGap_completeBipartiteGraph_eq_top`,
  `roots_charpoly_top_fin_four`, `spectralGap_top_fin_four`,
  `cycleGraph_four_iso_completeBipartiteGraph_two_two`, `roots_charpoly_cycleGraph_four`,
  `spectralGap_completeBipartiteGraph_two_two`, `spectralGap_cycleGraph_four`,
  `charpoly_adjMatrix_completeMultipartiteGraphFin_three_cubic`,
  `tripartiteDiscriminant_pos_of_not_all_eq`.

## Source correspondence

- `paper-clean.tex:142-201`: dispersion equation,
  Cauchy–Schwarz bound, containment, strict-interval roots, equal-block multiplicities, median
  eigenvalue bounds, index upper bounds, and complete-graph attainment.
- `paper-clean.tex:204-208`: Esser–Harary comparison `m - m / k ≤ m - m_1`.
- `paper-clean.tex:210-220`: quotient eigenvector correspondence, complete
  bipartite spectrum and indices, even-order equality with `K_m`, `K_4`/`C_4` examples, and
  the complete tripartite depressed cubic and positive discriminant.

## Formalization Notes

- `paper-clean.tex:212` (`arXiv:2306.06860`, Remark `\label{Km1m2}`): the quotient eigenvector
  equivalence omits `λ ≠ 0`. For `k < ∑ i, p i` (e.g. `K_{2,2}`), `0` is an adjacency eigenvalue
  not shared by the `k × k` quotient matrix
  (`completeMultipartiteGraphFin_two_two_quotient_zero_counterexample`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2306_06860

/-! ### 1. Dispersion Function and Quotient Matrix Correspondence -/

section DispersionAndQuotient

/-- Dispersion rational function `\psi(\lambda) = \sum_i p_i / (\lambda + p_i)` for part sizes
`p : Fin k → ℕ`. -/
noncomputable def multipartitePsi {k : ℕ} (p : Fin k → ℕ) (lam : ℝ) : ℝ :=
  ∑ i : Fin k, (p i : ℝ) / (lam + (p i : ℝ))

/-- Definitional expansion of `multipartitePsi`. -/
theorem multipartitePsi_def {k : ℕ} (p : Fin k → ℕ) :
    multipartitePsi p = fun lam ↦ ∑ i : Fin k, (p i : ℝ) / (lam + (p i : ℝ)) := by rfl

@[simp]
theorem multipartitePsi_apply {k : ℕ} (p : Fin k → ℕ) (lam : ℝ) :
    multipartitePsi p lam = ∑ i : Fin k, (p i : ℝ) / (lam + (p i : ℝ)) := by rfl

/-- The `k × k` unweighted multipartite quotient matrix with `0` on the diagonal and `(p j : ℝ)`
off the diagonal. -/
def multipartiteQuotientMatrix {k : ℕ} (p : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (p j : ℝ)

/-- Definitional expansion of `multipartiteQuotientMatrix`. -/
theorem multipartiteQuotientMatrix_def {k : ℕ} (p : Fin k → ℕ) :
    multipartiteQuotientMatrix p = Matrix.of fun i j ↦ if i = j then 0 else (p j : ℝ) := by rfl

@[simp]
theorem multipartiteQuotientMatrix_apply {k : ℕ} (p : Fin k → ℕ) (i j : Fin k) :
    multipartiteQuotientMatrix p i j = if i = j then 0 else (p j : ℝ) := by rfl

private lemma multipartiteQuotientMatrix_eq_completeMultipartiteQuotientMatrix {k : ℕ}
    (p : Fin k → ℕ) :
    multipartiteQuotientMatrix p =
      SimpleGraph.completeMultipartiteQuotientMatrix p SimpleGraph.adjWeight := by
  ext i j
  rw [multipartiteQuotientMatrix_apply, SimpleGraph.completeMultipartiteQuotientMatrix_apply]
  split_ifs with hij
  · rfl
  · rw [SimpleGraph.adjWeight_def, mul_one]

/-- Exact characteristic polynomial of `multipartiteQuotientMatrix p`. -/
theorem charpoly_multipartiteQuotientMatrix {k : ℕ} (p : Fin k → ℕ) :
    (multipartiteQuotientMatrix p).charpoly =
      (∏ i : Fin k, (Polynomial.X + Polynomial.C (p i : ℝ))) -
        ∑ i : Fin k, Polynomial.C (p i : ℝ) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (p j : ℝ)) := by
  rw [multipartiteQuotientMatrix_eq_completeMultipartiteQuotientMatrix]
  exact SimpleGraph.charpoly_completeMultipartiteQuotientMatrix_adjWeight p

/-- Characteristic polynomial factorization of `completeMultipartiteGraphFin p` in terms of
`multipartiteQuotientMatrix p` whenever all parts are nonempty. -/
theorem charpoly_adjMatrix_completeMultipartiteGraphFin_eq_X_pow_mul {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((∑ i : Fin k, p i) - k) * (multipartiteQuotientMatrix p).charpoly := by
  rw [SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin hp,
    charpoly_multipartiteQuotientMatrix]

/-- Evaluation of `(multipartiteQuotientMatrix p).charpoly` away from `{-p i}` in terms of
`multipartitePsi`. -/
theorem eval_charpoly_multipartiteQuotientMatrix {k : ℕ} (p : Fin k → ℕ) {lam : ℝ}
    (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) :
    (multipartiteQuotientMatrix p).charpoly.eval lam =
      (∏ i : Fin k, (lam + (p i : ℝ))) * (1 - multipartitePsi p lam) := by
  have hne : ∀ i : Fin k, lam + (p i : ℝ) ≠ 0 := fun i hi ↦ hlam ⟨i, by linarith⟩
  let P : ℝ := ∏ i : Fin k, (lam + (p i : ℝ))
  have hterm : ∀ i : Fin k,
      (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (lam + (p j : ℝ)) =
        P * ((p i : ℝ) / (lam + (p i : ℝ))) := by
    intro i
    have hP : P = (lam + (p i : ℝ)) * ∏ j ∈ Finset.univ.erase i, (lam + (p j : ℝ)) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ lam + (p j : ℝ)) (Finset.mem_univ i)).symm
    rw [hP]; field_simp [hne i]
  rw [charpoly_multipartiteQuotientMatrix]
  simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, multipartitePsi_apply]
  change P - P * multipartitePsi p lam = P * (1 - multipartitePsi p lam)
  ring

/-- Away from `{-p i}`, `lam` is a root of `(multipartiteQuotientMatrix p).charpoly` if and only
if `multipartitePsi p lam = 1`. -/
theorem isRoot_charpoly_multipartiteQuotientMatrix_iff_multipartitePsi_eq_one {k : ℕ}
    (p : Fin k → ℕ) {lam : ℝ} (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) :
    (multipartiteQuotientMatrix p).charpoly.IsRoot lam ↔ multipartitePsi p lam = 1 := by
  have hne : ∀ i : Fin k, lam + (p i : ℝ) ≠ 0 := fun i hi ↦ hlam ⟨i, by linarith⟩
  have hprod_ne : (∏ i : Fin k, (lam + (p i : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  rw [Polynomial.IsRoot, eval_charpoly_multipartiteQuotientMatrix p hlam, mul_eq_zero,
    or_iff_right hprod_ne, sub_eq_zero, eq_comm]

/-- For nonzero `lam ∉ {-p i}`, `lam` is a root of the adjacency characteristic polynomial of
`completeMultipartiteGraphFin p` iff `multipartitePsi p lam = 1`. -/
theorem isRoot_charpoly_completeMultipartiteGraphFin_iff_of_ne_zero {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) {lam : ℝ} (hne : lam ≠ 0)
    (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.IsRoot lam ↔
      multipartitePsi p lam = 1 := by
  rw [Polynomial.IsRoot, charpoly_adjMatrix_completeMultipartiteGraphFin_eq_X_pow_mul hp,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hne)]
  exact isRoot_charpoly_multipartiteQuotientMatrix_iff_multipartitePsi_eq_one p hlam

/-- Characterization of roots of `((completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly`
outside `{-p i}`, including `0` when `k < ∑ i, p i`. -/
theorem isRoot_charpoly_completeMultipartiteGraphFin_iff_of_not_mem {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) {lam : ℝ}
    (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.IsRoot lam ↔
      (lam = 0 ∧ k < ∑ i : Fin k, p i) ∨ multipartitePsi p lam = 1 := by
  rw [Polynomial.IsRoot, charpoly_adjMatrix_completeMultipartiteGraphFin_eq_X_pow_mul hp,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, pow_eq_zero_iff']
  have hk_le : k ≤ ∑ i : Fin k, p i := by
    calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, p i := Finset.sum_le_sum fun i _ ↦ hp i
  rw [← isRoot_charpoly_multipartiteQuotientMatrix_iff_multipartitePsi_eq_one p hlam,
    Polynomial.IsRoot, Nat.sub_ne_zero_iff_lt]

private lemma isRoot_charpoly_adjMatrix_iff_exists_adjEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    (G.adjMatrix ℝ).charpoly.IsRoot lam ↔
      ∃ j : Fin (Fintype.card V), G.adjEigenvalues j = lam := by
  have hne : (G.adjMatrix ℝ).charpoly ≠ 0 := (G.adjMatrix ℝ).charpoly_monic.ne_zero
  rw [← Polynomial.mem_roots hne, G.roots_charpoly_adjMatrix_real, Multiset.mem_map]; simp

/-- Nonzero adjacency eigenvalues of `completeMultipartiteGraphFin p` outside `{-p i}` are
characterized by `multipartitePsi p lam = 1`. -/
theorem exists_adjEigenvalues_eq_iff_multipartitePsi_eq_one {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) {lam : ℝ} (hne : lam ≠ 0)
    (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) :
    (∃ j : Fin (Fintype.card (Σ i : Fin k, Fin (p i))),
        (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j = lam) ↔
      multipartitePsi p lam = 1 := by
  rw [← isRoot_charpoly_adjMatrix_iff_exists_adjEigenvalues]
  exact isRoot_charpoly_completeMultipartiteGraphFin_iff_of_ne_zero hp hne hlam

/-- Any real solution `lam ∉ {-p i}` of `multipartitePsi p lam = 1` is an adjacency eigenvalue of
`completeMultipartiteGraphFin p`. -/
theorem exists_adjEigenvalues_eq_of_multipartitePsi_eq_one {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) {lam : ℝ}
    (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) (hpsi : multipartitePsi p lam = 1) :
    ∃ j : Fin (Fintype.card (Σ i : Fin k, Fin (p i))),
      (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j = lam := by
  rw [← isRoot_charpoly_adjMatrix_iff_exists_adjEigenvalues]
  exact (isRoot_charpoly_completeMultipartiteGraphFin_iff_of_not_mem hp hlam).mpr (Or.inr hpsi)

/-- Explicit dispersion eigenvector `x ⟨i, _⟩ = 1 / (lam + p i)` for
`completeMultipartiteGraphFin p` when `multipartitePsi p lam = 1`. -/
theorem adjMatrix_mulVec_dispersionVec {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) {lam : ℝ}
    (hlam : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ))) (hpsi : multipartitePsi p lam = 1) :
    let x : (Σ i : Fin k, Fin (p i)) → ℝ := fun u ↦ 1 / (lam + (p u.1 : ℝ))
    x ≠ 0 ∧ (SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ *ᵥ x = lam • x := by
  intro x
  have hne : ∀ i : Fin k, lam + (p i : ℝ) ≠ 0 := fun i hi ↦ hlam ⟨i, by linarith⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq; simp [multipartitePsi_apply] at hpsi
  have hx_ne : x ≠ 0 := fun hx0 ↦ hne ⟨0, hk_pos⟩ <| by
    have h0 := congrFun hx0 ⟨⟨0, hk_pos⟩, ⟨0, hp ⟨0, hk_pos⟩⟩⟩
    simpa only [x, Pi.zero_apply, one_div, inv_eq_zero] using h0
  refine ⟨hx_ne, ?_⟩
  ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin k,
      ∑ b : Fin (p j),
          (SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ ⟨i, a⟩ ⟨j, b⟩ * x ⟨j, b⟩ =
        if j = i then 0 else (p j : ℝ) / (lam + (p j : ℝ)) := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp [SimpleGraph.adjMatrix_apply]
    · simp only [hij, ↓reduceIte]
      have hconst : ∀ b : Fin (p j),
          (SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ ⟨i, a⟩ ⟨j, b⟩ * x ⟨j, b⟩ =
            1 / (lam + (p j : ℝ)) := fun b ↦ by
        simp [SimpleGraph.adjMatrix_apply, Ne.symm hij, x]
      rw [Finset.sum_congr rfl fun b _ ↦ hconst b, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hsum_ite : ∑ j : Fin k, (if j = i then (0 : ℝ) else (p j : ℝ) / (lam + (p j : ℝ))) =
      ∑ j ∈ Finset.univ.erase i, (p j : ℝ) / (lam + (p j : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1
  have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ (p j : ℝ) / (lam + (p j : ℝ)))
    (Finset.mem_univ i)
  rw [← multipartitePsi_apply, hpsi] at hadd
  rw [hsum_ite, show ∑ j ∈ Finset.univ.erase i, (p j : ℝ) / (lam + (p j : ℝ)) =
    1 - (p i : ℝ) / (lam + (p i : ℝ)) by linarith]
  change _ = lam * (1 / (lam + (p i : ℝ))); field_simp [hne i]; ring

end DispersionAndQuotient

/-! ### 2. Dispersion Bound and Spectrum Containment -/

section DispersionBoundAndContainment

/-- Sedrakyan/Cauchy–Schwarz upper bound for `multipartitePsi` on positive arguments:
`multipartitePsi p lam ≤ m / (lam + m / k)` where `m = ∑ i, p i`. -/
theorem multipartitePsi_le_div_add_div {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    multipartitePsi p lam ≤
      ((∑ i : Fin k, p i : ℕ) : ℝ) / (lam + ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ)) := by
  let m : ℝ := ((∑ i : Fin k, p i : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hterm : ∀ i : Fin k, (p i : ℝ) / (lam + (p i : ℝ)) = 1 - lam / (lam + (p i : ℝ)) :=
    fun i ↦ by have hne : lam + (p i : ℝ) ≠ 0 := by positivity
               field_simp [hne]; ring
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin k))
    (fun _ ↦ (1 : ℝ)) (g := fun i ↦ lam + (p i : ℝ)) (fun i _ ↦ by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_pow,
    Finset.sum_add_distrib, ← Nat.cast_sum] at hcs
  have hpsi : multipartitePsi p lam = (k : ℝ) - lam * ∑ i : Fin k, 1 / (lam + (p i : ℝ)) := by
    rw [multipartitePsi_apply, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hle : multipartitePsi p lam ≤ (k : ℝ) - lam * ((k : ℝ) ^ 2 / ((k : ℝ) * lam + m)) :=
    hpsi.symm ▸ sub_le_sub_left (mul_le_mul_of_nonneg_left hcs hlam.le) (k : ℝ)
  have heq : (k : ℝ) - lam * ((k : ℝ) ^ 2 / ((k : ℝ) * lam + m)) = m / (lam + m / (k : ℝ)) := by
    have hd1 : (k : ℝ) * lam + m ≠ 0 := by dsimp only [m]; positivity
    have hd2 : lam + m / (k : ℝ) ≠ 0 := by dsimp only [m]; positivity
    field_simp [hk_pos.ne', hd1, hd2]; ring
  exact hle.trans_eq heq

/-- Every adjacency eigenvalue of `completeMultipartiteGraphFin p` lies in
`[-p (k - 1), m - m / k]` for `2 ≤ k`, monotone `p`, and nonempty parts. -/
theorem adjEigenvalues_completeMultipartiteGraphFin_mem_Icc {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → ℕ} (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i)
    (j : Fin (Fintype.card (Σ i : Fin k, Fin (p i)))) :
    -(p ⟨k - 1, by omega⟩ : ℝ) ≤
        (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j ∧
      (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j ≤
        ((∑ i : Fin k, p i : ℕ) : ℝ) - ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) := by
  let lam := (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j
  have hpos_p : ∀ i : Fin k, (1 : ℝ) ≤ (p i : ℝ) := fun i ↦ Nat.one_le_cast.mpr (hp i)
  refine ⟨?_, ?_⟩
  · by_contra hlt; rw [not_le] at hlt
    have hlam_neg : ∀ i : Fin k, lam + (p i : ℝ) < 0 := fun i ↦ by
      have hle : (p i : ℝ) ≤ (p ⟨k - 1, by omega⟩ : ℝ) :=
        Nat.cast_le.mpr (hmono (by simp [Fin.le_def]; omega))
      linarith
    have hnotmem : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ)) := fun ⟨i, hi⟩ ↦ by
      linarith [hlam_neg i]
    have hne0 : lam ≠ 0 := by linarith [hlam_neg ⟨0, by omega⟩, hpos_p ⟨0, by omega⟩]
    have hpsi := (exists_adjEigenvalues_eq_iff_multipartitePsi_eq_one hp hne0 hnotmem).mp ⟨j, rfl⟩
    have hnonpos : multipartitePsi p lam ≤ 0 := by
      rw [multipartitePsi_apply]
      exact Finset.sum_nonpos fun i _ ↦
        div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlam_neg i).le
    linarith
  · by_cases hpos : 0 < lam
    · have hnotmem : lam ∉ Set.range (fun i : Fin k ↦ -(p i : ℝ)) := fun ⟨i, hi⟩ ↦ by
        linarith [hpos_p i]
      have hpsi := (exists_adjEigenvalues_eq_iff_multipartitePsi_eq_one hp hpos.ne' hnotmem).mp
        ⟨j, rfl⟩
      have hbound := multipartitePsi_le_div_add_div (by omega) p hpos
      rw [hpsi] at hbound
      have hk_pos : (0 : ℝ) < k := by positivity
      have hm_nn : (0 : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hd_pos : 0 < lam + ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) := by positivity
      linarith [(one_le_div hd_pos).mp hbound]
    · rw [not_lt] at hpos
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hm_nn : (0 : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [div_le_self hm_nn (by linarith : (1 : ℝ) ≤ (k : ℝ))]

end DispersionBoundAndContainment

/-! ### 3. Strict-Interval Roots and Equal-Block Multiplicities -/

section StrictIntervalRootsAndMultiplicities

private lemma charpoly_multipartiteQuotientMatrix_eq_mul_of_mem {k : ℕ} (p : Fin k → ℕ)
    (v : ℕ) (hv : ∃ i : Fin k, p i = v) :
    ∃ H : ℝ[X], (multipartiteQuotientMatrix p).charpoly =
        (Polynomial.X - Polynomial.C (-(v : ℝ))) ^
          ((Finset.univ.filter fun i : Fin k ↦ p i = v).card - 1) * H ∧
      (1 ≤ v → H.eval (-(v : ℝ)) ≠ 0) := by
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ p i = v
  let q : ℝ[X] := Polynomial.X + Polynomial.C (v : ℝ)
  let R : ℝ[X] := ∏ j ∈ Finset.univ \ S, (Polynomial.X + Polynomial.C (p j : ℝ))
  have hS_ne : S.Nonempty := by
    obtain ⟨i0, hi0⟩ := hv
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
  have hc_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hpow_c : q ^ S.card = q ^ (S.card - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hc_pos]
  have hprod_S : ∏ r ∈ S, (Polynomial.X + Polynomial.C (p r : ℝ)) = q ^ S.card := by
    calc ∏ r ∈ S, (Polynomial.X + Polynomial.C (p r : ℝ)) = ∏ _r ∈ S, q :=
          Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    _ = q ^ S.card := Finset.prod_const q
  have hprod_all : ∏ r : Fin k, (Polynomial.X + Polynomial.C (p r : ℝ)) =
      q ^ (S.card - 1) * (q * R) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), hprod_S, hpow_c]; ring
  have hsum_in : ∀ r ∈ S, Polynomial.C (p r : ℝ) *
      ∏ j ∈ Finset.univ.erase r, (Polynomial.X + Polynomial.C (p j : ℝ)) =
      q ^ (S.card - 1) * (Polynomial.C (v : ℝ) * R) := by
    intro r hr
    have hsub : S.erase r ⊆ Finset.univ.erase r :=
      Finset.erase_subset_erase r (Finset.subset_univ S)
    have hdiff : (Finset.univ.erase r) \ (S.erase r) = Finset.univ \ S := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨hne, h⟩ hjS ↦ h ⟨hne, hjS⟩,
        fun h ↦ ⟨fun heq ↦ h (heq ▸ hr), fun ⟨_, hjS⟩ ↦ h hjS⟩⟩
    have hS_er : ∏ j ∈ S.erase r, (Polynomial.X + Polynomial.C (p j : ℝ)) = q ^ (S.card - 1) := by
      calc ∏ j ∈ S.erase r, (Polynomial.X + Polynomial.C (p j : ℝ)) = ∏ _j ∈ S.erase r, q :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [(Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2]
      _ = q ^ (S.erase r).card := Finset.prod_const q
      _ = q ^ (S.card - 1) := by rw [Finset.card_erase_of_mem hr]
    rw [← Finset.prod_sdiff hsub, hdiff, hS_er, (Finset.mem_filter.mp hr).2]; ring
  have hdvd_out : q ^ S.card ∣ ∑ r ∈ Finset.univ \ S, Polynomial.C (p r : ℝ) *
      ∏ j ∈ Finset.univ.erase r, (Polynomial.X + Polynomial.C (p j : ℝ)) := by
    refine Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right ?_ _
    have hsub : S ⊆ Finset.univ.erase r :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ S, (Finset.mem_sdiff.mp hr).2⟩
    rw [← Finset.prod_sdiff hsub, hprod_S]
    exact dvd_mul_left _ _
  obtain ⟨T, hT⟩ := hdvd_out
  let H : ℝ[X] := q * R - Polynomial.C ((S.card : ℝ) * (v : ℝ)) * R - q * T
  refine ⟨H, ?_, fun hv_pos ↦ ?_⟩
  · rw [charpoly_multipartiteQuotientMatrix, hprod_all,
      ← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_congr rfl hsum_in, Finset.sum_const,
      nsmul_eq_mul, hT, hpow_c]
    have hq_eq : q = Polynomial.X - Polynomial.C (-(v : ℝ)) := by
      simp [q, sub_neg_eq_add]
    rw [← hq_eq]
    simp only [H, map_mul, map_natCast]; ring
  · have hq0 : q.eval (-(v : ℝ)) = 0 := by simp [q]
    have hR_ne : R.eval (-(v : ℝ)) ≠ 0 := by
      dsimp only [R]
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro j hj
      have hjv : p j ≠ v := fun heq ↦ (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro h0; apply hjv
      exact_mod_cast (show (p j : ℝ) = (v : ℝ) by linarith)
    have hcv_ne : (S.card : ℝ) * (v : ℝ) ≠ 0 := by positivity
    have hHeval : H.eval (-(v : ℝ)) = -((S.card : ℝ) * (v : ℝ)) * R.eval (-(v : ℝ)) := by
      simp [H, hq0]
    rw [hHeval]
    exact mul_ne_zero (neg_ne_zero.mpr hcv_ne) hR_ne

/-- Direct divisibility of `(multipartiteQuotientMatrix p).charpoly` by
`(X + C v) ^ (block.card - 1)` for every `v : ℕ`. -/
theorem X_add_C_pow_sub_one_dvd_charpoly_multipartiteQuotientMatrix {k : ℕ}
    (p : Fin k → ℕ) (v : ℕ) :
    (Polynomial.X + Polynomial.C (v : ℝ)) ^
        ((Finset.univ.filter fun i : Fin k ↦ p i = v).card - 1) ∣
      (multipartiteQuotientMatrix p).charpoly := by
  by_cases hv : ∃ i : Fin k, p i = v
  · obtain ⟨H, hfac, -⟩ := charpoly_multipartiteQuotientMatrix_eq_mul_of_mem p v hv
    rw [hfac, show Polynomial.X + Polynomial.C (v : ℝ) = Polynomial.X - Polynomial.C (-(v : ℝ))
      by simp [sub_neg_eq_add]]
    exact dvd_mul_right _ _
  · have hemp : (Finset.univ.filter fun i : Fin k ↦ p i = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hv ⟨i, h⟩
    simp [hemp]

/-- Exact multiplicity of `-(p i : ℝ)` in `(completeMultipartiteGraphFin p).adjMatrix ℝ`'s
characteristic polynomial. -/
theorem rootMultiplicity_completeMultipartiteGraphFin_eq_card_filter_sub_one {k : ℕ}
    {p : Fin k → ℕ} (hp : ∀ r : Fin k, 1 ≤ p r) (i : Fin k) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.rootMultiplicity
        (-(p i : ℝ)) =
      (Finset.univ.filter fun r : Fin k ↦ p r = p i).card - 1 := by
  obtain ⟨H, hfac, hHeval_fn⟩ :=
    charpoly_multipartiteQuotientMatrix_eq_mul_of_mem p (p i) ⟨i, rfl⟩
  have hHeval : H.eval (-(p i : ℝ)) ≠ 0 := hHeval_fn (hp i)
  have hmul1 :
      Polynomial.X ^ ((∑ r : Fin k, p r) - k) * (multipartiteQuotientMatrix p).charpoly ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_pow _).ne_zero
      (multipartiteQuotientMatrix p).charpoly_monic.ne_zero
  have hne0 : -(p i : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (p i : ℝ) := Nat.one_le_cast.mpr (hp i)
    linarith
  have hroot0 : (Polynomial.X ^ ((∑ r : Fin k, p r) - k)).rootMultiplicity (-(p i : ℝ)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hne0])
  have hH_ne : H ≠ 0 := fun h0 ↦ hHeval (by simp [h0])
  have hmul2 : (Polynomial.X - Polynomial.C (-(p i : ℝ))) ^
      ((Finset.univ.filter fun r : Fin k ↦ p r = p i).card - 1) * H ≠ 0 :=
    mul_ne_zero ((Polynomial.monic_X_sub_C _).pow _).ne_zero hH_ne
  rw [charpoly_adjMatrix_completeMultipartiteGraphFin_eq_X_pow_mul hp,
    Polynomial.rootMultiplicity_mul hmul1, hroot0, zero_add, hfac,
    Polynomial.rootMultiplicity_mul hmul2, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hHeval, add_zero]

/-- Lower bound `j ≤ rootMultiplicity (-(p i : ℝ))` for any contiguous `j + 1` equal parts
`p i = ... = p (i + j)`. -/
theorem le_rootMultiplicity_completeMultipartiteGraphFin {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ r : Fin k, 1 ≤ p r) {i j : ℕ} (hij : i + j < k)
    (heq : ∀ r : ℕ, (hr1 : i ≤ r) → (hr2 : r ≤ i + j) → p ⟨r, by omega⟩ = p ⟨i, by omega⟩) :
    j ≤ ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.rootMultiplicity
      (-(p ⟨i, by omega⟩ : ℝ)) := by
  rw [rootMultiplicity_completeMultipartiteGraphFin_eq_card_filter_sub_one hp ⟨i, by omega⟩]
  let I : Finset (Fin k) := (Finset.Icc i (i + j)).attach.map
    ⟨fun r ↦ ⟨r.1, by have := Finset.mem_Icc.mp r.2; omega⟩,
      fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩
  have hI_card : I.card = j + 1 := by
    rw [Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
  have hI_sub : I ⊆ Finset.univ.filter fun r : Fin k ↦ p r = p ⟨i, by omega⟩ := by
    intro r hr
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_map.mp hr
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq a ha1 ha2⟩
  have hle := Finset.card_le_card hI_sub
  omega

/-- Exact multiplicity `j` for a maximal contiguous equal block `p i = ... = p (i + j)`. -/
theorem rootMultiplicity_completeMultipartiteGraphFin_eq {k : ℕ} {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ r : Fin k, 1 ≤ p r) {i j : ℕ} (hij : i + j < k)
    (heq : ∀ r : ℕ, (hr1 : i ≤ r) → (hr2 : r ≤ i + j) → p ⟨r, by omega⟩ = p ⟨i, by omega⟩)
    (hleft : ∀ h : 0 < i, p ⟨i - 1, by omega⟩ < p ⟨i, by omega⟩)
    (hright : ∀ h : i + j + 1 < k, p ⟨i + j, by omega⟩ < p ⟨i + j + 1, h⟩) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.rootMultiplicity
        (-(p ⟨i, by omega⟩ : ℝ)) = j := by
  rw [rootMultiplicity_completeMultipartiteGraphFin_eq_card_filter_sub_one hp ⟨i, by omega⟩]
  have hfilt : (Finset.univ.filter fun r : Fin k ↦ p r = p ⟨i, by omega⟩) =
      (Finset.Icc i (i + j)).attach.map
        ⟨fun r ↦ ⟨r.1, by have := Finset.mem_Icc.mp r.2; omega⟩,
          fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hr
      have hi1 : i ≤ r.1 := by
        by_contra hlt
        have hle : p r ≤ p ⟨i - 1, by omega⟩ := hmono (Fin.le_def.mpr (by dsimp; omega))
        have := hleft (by omega)
        omega
      have hi2 : r.1 ≤ i + j := by
        by_contra hlt
        have hle : p ⟨i + j + 1, by omega⟩ ≤ p r := hmono (Fin.le_def.mpr (by dsimp; omega))
        have := hright (by omega)
        have heq' := heq (i + j) (by omega) le_rfl
        omega
      exact ⟨⟨r.1, Finset.mem_Icc.mpr ⟨hi1, hi2⟩⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    · rintro ⟨⟨a, ha⟩, -, hre⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
      have hre' : (⟨a, by omega⟩ : Fin k) = r := hre
      rw [← hre']
      exact heq a ha1 ha2
  rw [hfilt, Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega

private lemma sum_ge_k_of_one_le {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i : Fin k, 1 ≤ p i) :
    k ≤ ∑ i : Fin k, p i := by
  calc k = ∑ _i : Fin k, 1 := by simp
  _ ≤ ∑ i : Fin k, p i := Finset.sum_le_sum fun i _ ↦ hp i

/-- Whenever `p i < p (i + 1)`, `completeMultipartiteGraphFin p` has a unique eigenvalue in the
open interval `(-p (i + 1), -p i)`. -/
theorem existsUnique_adjEigenvalues_in_Ioo_of_lt {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) (i : Fin (k - 1))
    (hlt : p ⟨i.1, by omega⟩ < p ⟨i.1 + 1, by omega⟩) :
    ∃! lam : ℝ,
      -(p ⟨i.1 + 1, by omega⟩ : ℝ) < lam ∧ lam < -(p ⟨i.1, by omega⟩ : ℝ) ∧
        ∃ j : Fin (Fintype.card (Σ r : Fin k, Fin (p r))),
          (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j = lam := by
  let G := SimpleGraph.completeMultipartiteGraphFin p
  let m : ℕ := ∑ r : Fin k, p r
  have hm_ge : k ≤ m := sum_ge_k_of_one_le hp
  have hcard : Fintype.card (Σ r : Fin k, Fin (p r)) = m := by simp [m, Fintype.card_sigma]
  let idx : Fin (Fintype.card (Σ r : Fin k, Fin (p r))) :=
    ⟨m - k + 1 + i.1, by rw [hcard]; omega⟩
  let lam := G.adjEigenvalues idx
  have hint := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono hp i
  have hle_right : lam ≤ -(p ⟨i.1, by omega⟩ : ℝ) := by linarith [hint.1]
  have hle_left : -(p ⟨i.1 + 1, by omega⟩ : ℝ) ≤ lam := by linarith [hint.2]
  have hcount_eq : ∀ v : ℕ,
      (Finset.univ.filter fun j : Fin (Fintype.card (Σ r : Fin k, Fin (p r))) ↦
        G.adjEigenvalues j = -(v : ℝ)).card =
      ((G.adjMatrix ℝ).charpoly).rootMultiplicity (-(v : ℝ)) := fun v ↦ by
    have hf : Multiset.filter (fun j ↦ -(v : ℝ) = G.adjEigenvalues j) Finset.univ.val =
        Multiset.filter (fun j ↦ G.adjEigenvalues j = -(v : ℝ)) Finset.univ.val :=
      Multiset.filter_congr fun _ _ ↦ eq_comm
    rw [← Polynomial.count_roots, G.roots_charpoly_adjMatrix_real, Multiset.count_map,
      Finset.card_def, Finset.filter_val, hf]
  have hlt_right : lam < -(p ⟨i.1, by omega⟩ : ℝ) := by
    refine lt_of_le_of_ne hle_right fun heq ↦ ?_
    let v := p ⟨i.1, by omega⟩
    let S := Finset.univ.filter fun r : Fin k ↦ p r = v
    have hS_inj : ∀ r ∈ S, r.1 ≤ i.1 := fun r hr ↦ by
      by_contra hgt
      have h1 : p ⟨i.1 + 1, by omega⟩ ≤ p r := hmono (Fin.le_def.mpr (by dsimp; omega))
      have h2 := (Finset.mem_filter.mp hr).2
      omega
    let f : Fin k → Fin (Fintype.card (Σ r : Fin k, Fin (p r))) := fun r ↦
      if hr : r.1 < k - 1 then ⟨m - k + 1 + r.1, by rw [hcard]; omega⟩ else idx
    have hf_injOn : Set.InjOn f S := fun a ha b hb hab ↦ by
      have ha' : a.1 < k - 1 := (hS_inj a ha).trans_lt i.isLt
      have hb' : b.1 < k - 1 := (hS_inj b hb).trans_lt i.isLt
      simp only [f, ha', hb', ↓reduceDIte, Fin.ext_iff] at hab
      exact Fin.ext (by omega)
    have hsub : S.image f ⊆ Finset.univ.filter fun j ↦ G.adjEigenvalues j = -(v : ℝ) := by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hr_lt : r.1 < k - 1 := (hS_inj r hr).trans_lt i.isLt
      have hfr_eq : f r = ⟨m - k + 1 + r.1, by rw [hcard]; omega⟩ := by simp [f, hr_lt]
      by_cases hri : r.1 = i.1
      · rw [show f r = idx from Fin.ext (by simp [hfr_eq, idx, hri])]; exact heq
      · have hrlt : r.1 < i.1 := lt_of_le_of_ne (hS_inj r hr) hri
        have hpr : p r = v := (Finset.mem_filter.mp hr).2
        have hr1 : p ⟨r.1 + 1, by omega⟩ = v := le_antisymm
          (hmono (Fin.le_def.mpr (by dsimp; omega)))
          (hpr ▸ hmono (Fin.le_def.mpr (by dsimp; omega)))
        have hr_int := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono
          hp ⟨r.1, by omega⟩
        have hfr : f r = ⟨m - k + 1 + (⟨r.1, by omega⟩ : Fin (k - 1)).1,
            by rw [hcard]; omega⟩ := hfr_eq
        rw [hfr]; linarith [hr_int.1, hr_int.2,
          show (p ⟨r.1, by omega⟩ : ℝ) = (v : ℝ) from congrArg Nat.cast hpr,
          show (p ⟨r.1 + 1, by omega⟩ : ℝ) = (v : ℝ) from congrArg Nat.cast hr1]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hf_injOn, hcount_eq,
      rootMultiplicity_completeMultipartiteGraphFin_eq_card_filter_sub_one hp ⟨i.1, by omega⟩]
      at hcard_le
    have hpos : 1 ≤ S.card :=
      Finset.card_pos.mpr ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    dsimp only [S, v] at hcard_le hpos; omega
  have hlt_left : -(p ⟨i.1 + 1, by omega⟩ : ℝ) < lam := by
    refine lt_of_le_of_ne hle_left fun heq ↦ ?_
    let v' := p ⟨i.1 + 1, by omega⟩
    let S' := Finset.univ.filter fun r : Fin k ↦ p r = v'
    have hS'_inj : ∀ r ∈ S', i.1 + 1 ≤ r.1 := fun r hr ↦ by
      by_contra hlt'
      have h1 : p r ≤ p ⟨i.1, by omega⟩ := hmono (Fin.le_def.mpr (by dsimp; omega))
      have h2 := (Finset.mem_filter.mp hr).2
      omega
    let g : Fin k → Fin (Fintype.card (Σ r : Fin k, Fin (p r))) := fun r ↦
      ⟨m - k + r.1, by have := r.isLt; rw [hcard]; omega⟩
    have hg_inj : Function.Injective g := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only [g] at this; omega)
    have hsub : S'.image g ⊆ Finset.univ.filter fun j ↦ G.adjEigenvalues j = -(v' : ℝ) := by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hri : r.1 = i.1 + 1
      · rw [show g r = idx from Fin.ext (by simp [g, idx, hri]; omega)]; exact heq.symm
      · have hrgt : i.1 + 1 < r.1 := lt_of_le_of_ne (hS'_inj r hr) (Ne.symm hri)
        have hpr : p r = v' := (Finset.mem_filter.mp hr).2
        have hr1 : p ⟨r.1 - 1, by omega⟩ = v' := le_antisymm
          (hpr ▸ hmono (Fin.le_def.mpr (by dsimp; omega)))
          (hmono (Fin.le_def.mpr (by dsimp; omega)))
        have hr_int := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono
          hp ⟨r.1 - 1, by omega⟩
        have hgr : g r = ⟨m - k + 1 + (⟨r.1 - 1, by omega⟩ : Fin (k - 1)).1,
            by rw [hcard]; omega⟩ := Fin.ext (by simp [g]; omega)
        rw [hgr]; linarith [hr_int.1, hr_int.2,
          show (p ⟨(⟨r.1 - 1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : ℝ) = (v' : ℝ) from
            congrArg Nat.cast hr1,
          show (p ⟨(⟨r.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : ℝ) = (v' : ℝ) from
            congrArg Nat.cast ((congrArg p (Fin.ext (by simp; omega))).trans hpr)]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, hcount_eq,
      rootMultiplicity_completeMultipartiteGraphFin_eq_card_filter_sub_one hp
        ⟨i.1 + 1, by omega⟩] at hcard_le
    have hpos : 1 ≤ S'.card :=
      Finset.card_pos.mpr ⟨⟨i.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    dsimp only [S', v'] at hcard_le hpos; omega
  refine ⟨lam, ⟨hlt_left, hlt_right, ⟨idx, rfl⟩⟩, ?_⟩
  rintro y ⟨hy1, hy2, j, rfl⟩
  have hy_neg : G.adjEigenvalues j < 0 := by
    have : (0 : ℝ) ≤ (p ⟨i.1, by omega⟩ : ℝ) := Nat.cast_nonneg _
    linarith
  have hj_gt : m - k < j.1 := by
    by_contra hle; rw [not_lt] at hle
    by_cases hj0 : j.1 = 0
    · have h0 := (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero hk hmono hp).2
      rw [show j = ⟨0, by rw [hcard]; omega⟩ from Fin.ext hj0] at hy_neg; linarith
    · have := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_middle hk hmono hp j
        (by omega) hle
      linarith
  have hj_lt : j.1 < m := Nat.lt_of_lt_of_eq j.isLt hcard
  let r : Fin (k - 1) := ⟨j.1 - (m - k + 1), by omega⟩
  have hjr : j = ⟨m - k + 1 + r.1, by rw [hcard]; omega⟩ :=
    Fin.ext (by simp [r]; omega)
  have hr_int := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono hp r
  rw [hjr] at hy1 hy2 ⊢
  have hri : r.1 = i.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hrlt | hrgt
    · have hple : (p ⟨r.1 + 1, by omega⟩ : ℝ) ≤ (p ⟨i.1, by omega⟩ : ℝ) :=
        Nat.cast_le.mpr (hmono (Fin.le_def.mpr (by dsimp; omega)))
      linarith [hr_int.2]
    · have hple : (p ⟨i.1 + 1, by omega⟩ : ℝ) ≤ (p ⟨r.1, by omega⟩ : ℝ) :=
        Nat.cast_le.mpr (hmono (Fin.le_def.mpr (by dsimp; omega)))
      linarith [hr_int.1]
  exact congrArg G.adjEigenvalues (Fin.ext (by simp [idx, hri]))

end StrictIntervalRootsAndMultiplicities

/-! ### 4. Median Eigenvalues, Index Bounds, and Complete-Graph Attainment -/

section MedianEigenvaluesAndBounds

private lemma exists_eq_one_multipartitePsi_in_Ioo {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) (i₀ : Fin k) {a : ℝ}
    (ha_lt : a < -(p i₀ : ℝ)) (ha_psi : 1 < multipartitePsi p a)
    (hsep : ∀ r : Fin k, p r ≤ p i₀ ∨ 0 < a + (p r : ℝ)) :
    ∃ lam ∈ Set.Ioo a (-(p i₀ : ℝ)), multipartitePsi p lam = 1 := by
  let b : ℝ := -(p i₀ : ℝ)
  let M : ℝ := ((∑ r : Fin k, p r : ℕ) : ℝ)
  have hM : (1 : ℝ) ≤ M := by
    have h1 : 1 ≤ ∑ r : Fin k, p r := (hp i₀).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    dsimp only [M]; exact_mod_cast h1
  let δ : ℝ := min ((b - a) / 2) (1 / (4 * M + 4))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_half : δ ≤ (b - a) / 2 := min_le_left _ _
  have hδ_bound : δ ≤ 1 / (4 * M + 4) := min_le_right _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := hδ_bound.trans (by
    rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]; linarith)
  have hab : a < b - δ := by linarith
  have hcont : ContinuousOn (multipartitePsi p) (Set.Icc a (b - δ)) := by
    rw [multipartitePsi_def p]
    refine continuousOn_finsetSum Finset.univ fun r _ ↦ ContinuousOn.div continuousOn_const
      (continuousOn_id.add continuousOn_const) fun lam hlam ↦ ?_
    rcases hsep r with hr | hr
    · have hpr : (p r : ℝ) ≤ (p i₀ : ℝ) := Nat.cast_le.mpr hr
      linarith [hlam.2]
    · linarith [hlam.1]
  have hpsi_b : multipartitePsi p (b - δ) < 1 := by
    have hi₀_term : (p i₀ : ℝ) / (b - δ + (p i₀ : ℝ)) ≤ -(4 * M + 4) := by
      have hden : b - δ + (p i₀ : ℝ) = -δ := by simp only [b]; ring
      have hp0 : (1 : ℝ) ≤ (p i₀ : ℝ) := Nat.one_le_cast.mpr (hp i₀)
      have hinv : 4 * M + 4 ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr
        (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M + 4)).mp hδ_bound])
      rw [hden, div_neg, le_neg_iff_add_nonpos_left]
      nlinarith [div_le_div_of_nonneg_right hp0 hδ_pos.le]
    have hother : ∀ r ∈ Finset.univ.erase i₀,
        (p r : ℝ) / (b - δ + (p r : ℝ)) ≤ 2 * (p r : ℝ) := fun r _ ↦ by
      by_cases hr : p r ≤ p i₀
      · have hpr : (p r : ℝ) ≤ (p i₀ : ℝ) := Nat.cast_le.mpr hr
        have h1 : (p r : ℝ) / (b - δ + (p r : ℝ)) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by simp only [b]; linarith)
        linarith [show (0 : ℝ) ≤ 2 * (p r : ℝ) by positivity]
      · have hgt : p i₀ + 1 ≤ p r := by omega
        have hpr : (p i₀ : ℝ) + 1 ≤ (p r : ℝ) := by exact_mod_cast hgt
        have hden : (1 / 2 : ℝ) ≤ b - δ + (p r : ℝ) := by simp only [b]; linarith
        calc (p r : ℝ) / (b - δ + (p r : ℝ)) ≤ (p r : ℝ) / (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hden
        _ = 2 * (p r : ℝ) := by ring
    have hsum_erase : ∑ r ∈ Finset.univ.erase i₀, (p r : ℝ) / (b - δ + (p r : ℝ)) ≤ 2 * M := by
      calc ∑ r ∈ Finset.univ.erase i₀, (p r : ℝ) / (b - δ + (p r : ℝ))
          ≤ ∑ r ∈ Finset.univ.erase i₀, 2 * (p r : ℝ) := Finset.sum_le_sum hother
      _ ≤ ∑ r : Fin k, 2 * (p r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = 2 * M := by rw [← Finset.mul_sum, ← Nat.cast_sum]
    rw [multipartitePsi_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (multipartitePsi p (b - δ)) (multipartitePsi p a) :=
    ⟨hpsi_b.le, ha_psi.le⟩
  obtain ⟨lam, hlam_icc, hlam_eq⟩ := intermediate_value_Icc' hab.le hcont hmem
  have hne_a : lam ≠ a := fun h ↦ by linarith [h ▸ hlam_eq]
  have hne_b : lam ≠ b - δ := fun h ↦ by linarith [h ▸ hlam_eq]
  exact ⟨lam, ⟨lt_of_le_of_ne hlam_icc.1 hne_a.symm,
    (lt_of_le_of_ne hlam_icc.2 hne_b).trans (by linarith)⟩, hlam_eq⟩

/-- For `2 ≤ k`, monotone `p`, and nonempty parts, `lambdaPlus (completeMultipartiteGraphFin p)`
coincides with `adjEigenvalues ⟨0, _⟩`. -/
theorem lambdaPlus_completeMultipartiteGraphFin_eq {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    lambdaPlus (SimpleGraph.completeMultipartiteGraphFin p) =
      (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues
        ⟨0, by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
               have := sum_ge_k_of_one_le hp; omega⟩ := by
  have hm_ge := sum_ge_k_of_one_le hp
  let i0 : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) :=
    ⟨0, by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; omega⟩
  have h0_pos : 0 < (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues i0 :=
    (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero hk hmono hp).2
  refine lambdaPlus_eq_of_mem_of_le ⟨i0, rfl⟩ h0_pos fun j hj ↦ ?_
  by_cases hj0 : j.1 = 0
  · rw [show j = i0 from Fin.ext hj0]
  · exfalso
    have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i : Fin k, p i := by
      simp [Fintype.card_sigma]
    rcases le_or_gt j.1 ((∑ i : Fin k, p i) - k) with hmid | htail
    · have := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_middle hk hmono hp j
        (by omega) hmid
      linarith
    · let t : Fin (k - 1) := ⟨j.1 - ((∑ i : Fin k, p i) - k + 1), by have := j.isLt; omega⟩
      have hjeq : j = ⟨(∑ i : Fin k, p i) - k + 1 + t.1, by rw [hcard]; omega⟩ :=
        Fin.ext (by dsimp only [t]; omega)
      have hneg :=
        (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono hp t).1
      have hpos_p : (1 : ℝ) ≤ (p ⟨t.1, by omega⟩ : ℝ) := Nat.one_le_cast.mpr (hp _)
      rw [hjeq] at hj; linarith

/-- Bounds `0 < lambdaPlus ≤ m - m / k` for `completeMultipartiteGraphFin p`. -/
theorem lambdaPlus_completeMultipartiteGraphFin_bounds {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    0 < lambdaPlus (SimpleGraph.completeMultipartiteGraphFin p) ∧
      lambdaPlus (SimpleGraph.completeMultipartiteGraphFin p) ≤
        ((∑ i : Fin k, p i : ℕ) : ℝ) - ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) := by
  have hm_ge := sum_ge_k_of_one_le hp
  let i0 : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) :=
    ⟨0, by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; omega⟩
  rw [lambdaPlus_completeMultipartiteGraphFin_eq hk hmono hp]
  exact ⟨(SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero hk hmono hp).2,
    (adjEigenvalues_completeMultipartiteGraphFin_mem_Icc hk hmono hp i0).2⟩

/-- For `2 ≤ k`, monotone `p`, and nonempty parts, `lambdaMinus (completeMultipartiteGraphFin p)`
coincides with `adjEigenvalues ⟨(∑ i, p i) - k + 1, _⟩`. -/
theorem lambdaMinus_completeMultipartiteGraphFin_eq {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    lambdaMinus (SimpleGraph.completeMultipartiteGraphFin p) =
      (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues
        ⟨(∑ i : Fin k, p i) - k + 1, by
          rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
          have := sum_ge_k_of_one_le hp; omega⟩ := by
  have hm_ge := sum_ge_k_of_one_le hp
  have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i : Fin k, p i := by
    simp [Fintype.card_sigma]
  let idx : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) :=
    ⟨(∑ i : Fin k, p i) - k + 1, by rw [hcard]; omega⟩
  have hidx_eq : idx = ⟨(∑ i : Fin k, p i) - k + 1 + (⟨0, by omega⟩ : Fin (k - 1)).1,
      by rw [hcard]; omega⟩ := Fin.ext (by simp [idx])
  have hneg : (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues idx < 0 := by
    have h1 := (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono hp
      ⟨0, by omega⟩).1
    have hp0 : (1 : ℝ) ≤ (p ⟨0, by omega⟩ : ℝ) := Nat.one_le_cast.mpr (hp _)
    rw [hidx_eq]; linarith
  refine lambdaMinus_eq_of_mem_of_ge ⟨idx, rfl⟩ hneg fun j hj ↦ ?_
  have hge : idx ≤ j := by
    by_contra hlt; rw [not_le] at hlt
    have hj_lt : j.1 < (∑ i : Fin k, p i) - k + 1 := hlt
    by_cases hj0 : j.1 = 0
    · have h0 := (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero hk hmono hp).2
      rw [show j = ⟨0, by rw [hcard]; omega⟩ from Fin.ext hj0] at hj; linarith
    · have := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_middle hk hmono hp j
        (by omega) (by omega)
      linarith
  exact (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues_antitone hge

/-- Bounds `-m / k ≤ lambdaMinus < 0` for `completeMultipartiteGraphFin p`. -/
theorem lambdaMinus_completeMultipartiteGraphFin_bounds {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    -((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) ≤
        lambdaMinus (SimpleGraph.completeMultipartiteGraphFin p) ∧
      lambdaMinus (SimpleGraph.completeMultipartiteGraphFin p) < 0 := by
  have hm_ge := sum_ge_k_of_one_le hp
  have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i : Fin k, p i := by
    simp [Fintype.card_sigma]
  rw [lambdaMinus_completeMultipartiteGraphFin_eq hk hmono hp]
  let idx : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) :=
    ⟨(∑ i : Fin k, p i) - k + 1, by rw [hcard]; omega⟩
  have hint := SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono hp
    ⟨0, by omega⟩
  have hidx_eq : idx = ⟨(∑ i : Fin k, p i) - k + 1 + (⟨0, by omega⟩ : Fin (k - 1)).1,
      by rw [hcard]; omega⟩ := Fin.ext (by simp [idx])
  have hneg : (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues idx < 0 := by
    have hp0 : (1 : ℝ) ≤ (p ⟨0, by omega⟩ : ℝ) := Nat.one_le_cast.mpr (hp _)
    rw [hidx_eq]; linarith [hint.1]
  refine ⟨?_, hneg⟩
  let m : ℝ := ((∑ i : Fin k, p i : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < k := by positivity
  by_cases hmk : (p ⟨1, by omega⟩ : ℝ) ≤ m / (k : ℝ)
  · change -m / (k : ℝ) ≤ (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues idx
    rw [hidx_eq, neg_div]
    have h1 := hint.2; simp only [add_zero, zero_add] at h1 ⊢; linarith
  · rw [not_le] at hmk
    let a : ℝ := -(m / (k : ℝ))
    have ha_sep : ∀ r : Fin k, p r ≤ p ⟨0, by omega⟩ ∨ 0 < a + (p r : ℝ) := fun r ↦ by
      by_cases hr : r.1 = 0
      · exact Or.inl (by rw [show r = ⟨0, by omega⟩ from Fin.ext hr])
      · have h1 : (p ⟨1, by omega⟩ : ℝ) ≤ (p r : ℝ) :=
          Nat.cast_le.mpr (hmono (by simp [Fin.le_def]; omega))
        exact Or.inr (by dsimp only [a]; linarith)
    let S : Finset (Fin k) := Finset.univ.erase ⟨0, by omega⟩
    have hS_card : S.card = k - 1 := by simp [S]
    have hS_pos : ∀ r ∈ S, 0 < a + (p r : ℝ) := fun r hr ↦ by
      have hr0 : r.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      have h1 : (p ⟨1, by omega⟩ : ℝ) ≤ (p r : ℝ) :=
        Nat.cast_le.mpr (hmono (by simp [Fin.le_def]; omega))
      dsimp only [a]; linarith
    have hS_sum : ∑ r ∈ S, (a + (p r : ℝ)) = -(a + (p ⟨0, by omega⟩ : ℝ)) := by
      have hm_split : m = (p ⟨0, by omega⟩ : ℝ) + ∑ r ∈ S, (p r : ℝ) := by
        dsimp only [m, S]
        rw [Nat.cast_sum, Finset.add_sum_erase Finset.univ (fun r : Fin k ↦ (p r : ℝ))
          (Finset.mem_univ ⟨0, by omega⟩)]
      rw [Finset.sum_add_distrib, Finset.sum_const, hS_card, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have ha_mul : (k : ℝ) * a = -m := by dsimp only [a]; field_simp
      linarith
    have ha_lt : a < -(p ⟨0, by omega⟩ : ℝ) := by
      have hsum_pos : 0 < ∑ r ∈ S, (a + (p r : ℝ)) :=
        Finset.sum_pos hS_pos ⟨⟨1, by omega⟩, Finset.mem_erase.mpr
          ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
      linarith
    have ha_psi : 1 < multipartitePsi p a := by
      have hcs := Finset.sq_sum_div_le_sum_sq_div S (fun _ ↦ (1 : ℝ)) hS_pos
      have hsum1 : ∑ _r ∈ S, (1 : ℝ) = ((k - 1 : ℕ) : ℝ) := by simp [hS_card]
      rw [hsum1, hS_sum] at hcs; simp only [one_pow] at hcs
      have hterm : ∀ r ∈ S, (p r : ℝ) / (a + (p r : ℝ)) = 1 - a / (a + (p r : ℝ)) :=
        fun r hr ↦ by have hne := (hS_pos r hr).ne'; field_simp [hne]; ring
      have hpsi_eq : multipartitePsi p a = (p ⟨0, by omega⟩ : ℝ) / (a + (p ⟨0, by omega⟩ : ℝ)) +
          (((k - 1 : ℕ) : ℝ) - a * ∑ r ∈ S, 1 / (a + (p r : ℝ))) := by
        rw [multipartitePsi_apply, ← Finset.add_sum_erase Finset.univ
          (fun r : Fin k ↦ (p r : ℝ) / (a + (p r : ℝ))) (Finset.mem_univ ⟨0, by omega⟩)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hS_card,
          nsmul_eq_mul, mul_one, Finset.mul_sum]
        have heq_sum : ∑ r ∈ S, a / (a + (p r : ℝ)) = ∑ r ∈ S, a * (1 / (a + (p r : ℝ))) :=
          Finset.sum_congr rfl fun r _ ↦ div_eq_mul_one_div _ _
        rw [heq_sum]
      have hneg_a : 0 ≤ -a := by
        dsimp only [a]; have : 0 ≤ m / (k : ℝ) := by dsimp only [m]; positivity
        linarith
      have hS_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      have hden_pos : 0 < -(a + (p ⟨0, by omega⟩ : ℝ)) := by linarith
      have hcs_mul := mul_le_mul_of_nonneg_left hcs hneg_a
      have hsq_ge : -a / -(a + (p ⟨0, by omega⟩ : ℝ)) ≤
          -a * (((k - 1 : ℕ) : ℝ) ^ 2 / -(a + (p ⟨0, by omega⟩ : ℝ))) := by
        have h1sq : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        calc -a / -(a + (p ⟨0, by omega⟩ : ℝ))
            = (-a * 1) / -(a + (p ⟨0, by omega⟩ : ℝ)) := by ring
        _ ≤ (-a * ((k - 1 : ℕ) : ℝ) ^ 2) / -(a + (p ⟨0, by omega⟩ : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1sq hneg_a) hden_pos.le
        _ = -a * (((k - 1 : ℕ) : ℝ) ^ 2 / -(a + (p ⟨0, by omega⟩ : ℝ))) := by ring
      have hid : (p ⟨0, by omega⟩ : ℝ) / (a + (p ⟨0, by omega⟩ : ℝ)) +
          (-a / -(a + (p ⟨0, by omega⟩ : ℝ))) = 1 := by
        have hne : a + (p ⟨0, by omega⟩ : ℝ) ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hpsi_eq]; linarith
    obtain ⟨lam, hlam_ioo, hlam_psi⟩ :=
      exists_eq_one_multipartitePsi_in_Ioo hp ⟨0, by omega⟩ ha_lt ha_psi ha_sep
    have hnot_pole : lam ∉ Set.range (fun r : Fin k ↦ -(p r : ℝ)) := by
      rintro ⟨r, rfl⟩
      by_cases hr : r.1 = 0
      · rw [show r = ⟨0, by omega⟩ from Fin.ext hr] at hlam_ioo; linarith [hlam_ioo.2]
      · have : (p ⟨1, by omega⟩ : ℝ) ≤ (p r : ℝ) :=
          Nat.cast_le.mpr (hmono (by simp [Fin.le_def]; omega))
        dsimp only [a] at hlam_ioo; linarith [hlam_ioo.1]
    obtain ⟨j, hj⟩ := exists_adjEigenvalues_eq_of_multipartitePsi_eq_one hp hnot_pole hlam_psi
    have hj_neg : (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j < 0 := by
      have hp0 : (1 : ℝ) ≤ (p ⟨0, by omega⟩ : ℝ) := Nat.one_le_cast.mpr (hp _)
      rw [hj]; linarith [hlam_ioo.2]
    have hj_le := le_lambdaMinus_of_neg hj_neg
    rw [lambdaMinus_completeMultipartiteGraphFin_eq hk hmono hp, hj] at hj_le
    change -m / (k : ℝ) ≤ _
    rw [neg_div]
    exact hlam_ioo.1.le.trans hj_le

/-- `spectralGap (completeMultipartiteGraphFin p) ≤ m`. -/
theorem spectralGap_completeMultipartiteGraphFin_le {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    spectralGap (SimpleGraph.completeMultipartiteGraphFin p) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) := by
  have hp_bd := (lambdaPlus_completeMultipartiteGraphFin_bounds hk hmono hp).2
  have hn_bd := (lambdaMinus_completeMultipartiteGraphFin_bounds hk hmono hp).1
  rw [neg_div] at hn_bd
  have hle := spectralGap_le_of_bounds hp_bd hn_bd
  linarith

/-- `spectralIndex (completeMultipartiteGraphFin p) ≤ m - 1`. -/
theorem spectralIndex_completeMultipartiteGraphFin_le {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    spectralIndex (SimpleGraph.completeMultipartiteGraphFin p) ≤
      ((∑ i : Fin k, p i : ℕ) : ℝ) - 1 := by
  have hm_ge := sum_ge_k_of_one_le hp
  have hm2 : (2 : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ ∑ i, p i)
  have hk_le_m : (k : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) := by exact_mod_cast hm_ge
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_bd := lambdaPlus_completeMultipartiteGraphFin_bounds hk hmono hp
  have hn_bd := lambdaMinus_completeMultipartiteGraphFin_bounds hk hmono hp
  have hp_ne : (posSpectrum (SimpleGraph.completeMultipartiteGraphFin p)).Nonempty :=
    (posSpectrum_nonempty_iff _).mpr ⟨⟨0, by rw [Fintype.card_sigma]; simp; omega⟩,
      (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero hk hmono hp).2⟩
  have hn_ne : (negSpectrum (SimpleGraph.completeMultipartiteGraphFin p)).Nonempty := by
    rw [negSpectrum_nonempty_iff]
    refine ⟨⟨(∑ i : Fin k, p i) - k + 1, by rw [Fintype.card_sigma]; simp; omega⟩, ?_⟩
    rw [← lambdaMinus_completeMultipartiteGraphFin_eq hk hmono hp]
    exact hn_bd.2
  have hn1 : -(((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ)) ≤
      lambdaMinus (SimpleGraph.completeMultipartiteGraphFin p) := by
    rw [← neg_div]; exact hn_bd.1
  have hle := spectralIndex_le_of_bounds hp_ne hn_ne hp_bd.2 hn1
  have h1 : 1 ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) :=
    (one_le_div (by linarith)).mpr hk_le_m
  have h2 : ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hk2
  refine hle.trans (max_le (by linarith) ?_)
  linarith

/-- `spectralPower (completeMultipartiteGraphFin p) =
2 * lambdaPlus (completeMultipartiteGraphFin p)`. -/
theorem spectralPower_completeMultipartiteGraphFin_eq_two_mul_lambdaPlus {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → ℕ} (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    spectralPower (SimpleGraph.completeMultipartiteGraphFin p) =
      2 * lambdaPlus (SimpleGraph.completeMultipartiteGraphFin p) := by
  have hm_ge := sum_ge_k_of_one_le hp
  have hcard : Fintype.card (Σ i : Fin k, Fin (p i)) = ∑ i : Fin k, p i := by
    simp [Fintype.card_sigma]
  let i0 : Fin (Fintype.card (Σ i : Fin k, Fin (p i))) := ⟨0, by rw [hcard]; omega⟩
  rw [spectralPower_eq_two_mul_sum_pos, lambdaPlus_completeMultipartiteGraphFin_eq hk hmono hp]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h0_pos : 0 < (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues i0 :=
    (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_zero hk hmono hp).2
  have hrest : ∑ j ∈ Finset.univ.erase i0,
      (if 0 < (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j then
        (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hle0 : (SimpleGraph.completeMultipartiteGraphFin p).adjEigenvalues j ≤ 0 := by
      rcases le_or_gt j.1 ((∑ i : Fin k, p i) - k) with hmid | htail
      · exact (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_middle hk hmono hp j
          (by omega) hmid).le
      · let t : Fin (k - 1) := ⟨j.1 - ((∑ i : Fin k, p i) - k + 1), by have := j.isLt; omega⟩
        have hjeq : j = ⟨(∑ i : Fin k, p i) - k + 1 + t.1, by rw [hcard]; omega⟩ :=
          Fin.ext (by dsimp only [t]; omega)
        have hneg :=
          (SimpleGraph.adjEigenvalues_completeMultipartiteGraphFin_interlace hk hmono hp t).1
        have hp_pos : (1 : ℝ) ≤ (p ⟨t.1, by omega⟩ : ℝ) := Nat.one_le_cast.mpr (hp _)
        rw [hjeq]; linarith
    simp [not_lt.mpr hle0]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0_pos h), hrest, add_zero]

/-- `spectralPower (completeMultipartiteGraphFin p) ≤ 2 * (m - m / k)`. -/
theorem spectralPower_completeMultipartiteGraphFin_le {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hmono : Monotone p) (hp : ∀ i : Fin k, 1 ≤ p i) :
    spectralPower (SimpleGraph.completeMultipartiteGraphFin p) ≤
      2 * (((∑ i : Fin k, p i : ℕ) : ℝ) - ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ)) := by
  rw [spectralPower_completeMultipartiteGraphFin_eq_two_mul_lambdaPlus hk hmono hp]
  linarith [(lambdaPlus_completeMultipartiteGraphFin_bounds hk hmono hp).2]

private lemma roots_charpoly_top_fin {m : ℕ} (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots =
      {(m : ℝ) - 1} + Multiset.replicate (m - 1) (-1 : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [SimpleGraph.charpoly_adjMatrix_top_real, Fintype.card_fin]
  have h1 : Polynomial.X - Polynomial.C ((m : ℝ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + (1 : ℝ[X])) ^ (m - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow (m - 1)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
    show (Polynomial.X + (1 : ℝ[X])) ^ (m - 1) =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (m - 1) by simp [sub_neg_eq_add],
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- For `2 ≤ m`, `lambdaPlus (⊤ : SimpleGraph (Fin m)) = m - 1`. -/
theorem lambdaPlus_top {m : ℕ} (hm : 2 ≤ m) :
    lambdaPlus (⊤ : SimpleGraph (Fin m)) = (m : ℝ) - 1 := by
  have hroots := roots_charpoly_top_fin (by omega : 1 ≤ m)
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmem : (m : ℝ) - 1 ∈ ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots := by
    rw [hroots]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
  rw [(⊤ : SimpleGraph (Fin m)).roots_charpoly_adjMatrix_real, Multiset.mem_map] at hmem
  obtain ⟨i0, -, hi0⟩ := hmem
  refine lambdaPlus_eq_of_mem_of_le ⟨i0, hi0⟩ (by linarith) fun j hj ↦ ?_
  have hjmem : (⊤ : SimpleGraph (Fin m)).adjEigenvalues j ∈
      ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots := by
    rw [(⊤ : SimpleGraph (Fin m)).roots_charpoly_adjMatrix_real, Multiset.mem_map]
    exact ⟨j, Finset.mem_def.mp (Finset.mem_univ j), rfl⟩
  rw [hroots, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hjmem
  rcases hjmem with h | ⟨-, h⟩
  · exact h.ge
  · linarith

/-- For `2 ≤ m`, `lambdaMinus (⊤ : SimpleGraph (Fin m)) = -1`. -/
theorem lambdaMinus_top {m : ℕ} (hm : 2 ≤ m) :
    lambdaMinus (⊤ : SimpleGraph (Fin m)) = -1 := by
  have hroots := roots_charpoly_top_fin (by omega : 1 ≤ m)
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmem : (-1 : ℝ) ∈ ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots := by
    rw [hroots]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  rw [(⊤ : SimpleGraph (Fin m)).roots_charpoly_adjMatrix_real, Multiset.mem_map] at hmem
  obtain ⟨i0, -, hi0⟩ := hmem
  refine lambdaMinus_eq_of_mem_of_ge ⟨i0, hi0⟩ (by norm_num) fun j hj ↦ ?_
  have hjmem : (⊤ : SimpleGraph (Fin m)).adjEigenvalues j ∈
      ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots := by
    rw [(⊤ : SimpleGraph (Fin m)).roots_charpoly_adjMatrix_real, Multiset.mem_map]
    exact ⟨j, Finset.mem_def.mp (Finset.mem_univ j), rfl⟩
  rw [hroots, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hjmem
  rcases hjmem with h | ⟨-, h⟩
  · linarith
  · exact h.le

/-- For `2 ≤ m`, `spectralGap (⊤ : SimpleGraph (Fin m)) = m`. -/
theorem spectralGap_top {m : ℕ} (hm : 2 ≤ m) :
    spectralGap (⊤ : SimpleGraph (Fin m)) = (m : ℝ) := by
  rw [spectralGap_def, lambdaPlus_top hm, lambdaMinus_top hm]; ring

/-- For `2 ≤ m`, `spectralIndex (⊤ : SimpleGraph (Fin m)) = m - 1`. -/
theorem spectralIndex_top {m : ℕ} (hm : 2 ≤ m) :
    spectralIndex (⊤ : SimpleGraph (Fin m)) = (m : ℝ) - 1 := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [spectralIndex_def, lambdaPlus_top hm, lambdaMinus_top hm,
    abs_of_nonneg (by linarith), show |(-1 : ℝ)| = 1 by norm_num]
  exact max_eq_left (by linarith)

/-- For `2 ≤ m`, `spectralPower (⊤ : SimpleGraph (Fin m)) = 2 * (m - 1)`. -/
theorem spectralPower_top {m : ℕ} (hm : 2 ≤ m) :
    spectralPower (⊤ : SimpleGraph (Fin m)) = 2 * ((m : ℝ) - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [spectralPower_eq_energy, SimpleGraph.energy_top_of_nonempty, Fintype.card_fin]

end MedianEigenvaluesAndBounds

/-! ### 5. Esser–Harary Comparison, Quotient Eigenvectors, and Bipartite/Tripartite Cases -/

section RemarksAndSpecializations

/-- Esser–Harary comparison: `m - m / k ≤ m - p 0` for `1 ≤ k` and monotone `p`. -/
theorem sub_div_le_sub_first {k : ℕ} (hk : 1 ≤ k) {p : Fin k → ℕ} (hmono : Monotone p) :
    ((∑ i : Fin k, p i : ℕ) : ℝ) - ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) ≤
      ((∑ i : Fin k, p i : ℕ) : ℝ) - (p ⟨0, by omega⟩ : ℝ) := by
  have hsum : k * p ⟨0, by omega⟩ ≤ ∑ i : Fin k, p i := by
    calc k * p ⟨0, by omega⟩ = ∑ _i : Fin k, p ⟨0, by omega⟩ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin k, p i := Finset.sum_le_sum fun i _ ↦ hmono (Fin.le_def.mpr (Nat.zero_le _))
  have hk_pos : (0 : ℝ) < k := by positivity
  have hcast : (k : ℝ) * (p ⟨0, by omega⟩ : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hle : (p ⟨0, by omega⟩ : ℝ) ≤ ((∑ i : Fin k, p i : ℕ) : ℝ) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by linarith)
  linarith

/-- Root characterization of `(multipartiteQuotientMatrix p).charpoly` via right eigenvectors. -/
theorem isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_mulVec {k : ℕ}
    (p : Fin k → ℕ) (lam : ℝ) :
    (multipartiteQuotientMatrix p).charpoly.IsRoot lam ↔
      ∃ z : Fin k → ℝ, z ≠ 0 ∧ multipartiteQuotientMatrix p *ᵥ z = lam • z := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  have hsc : Matrix.scalar (Fin k) lam *ᵥ z = lam • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hsc, sub_eq_zero, eq_comm]

/-- Root characterization of `(multipartiteQuotientMatrix p).charpoly` via eigenvectors of
`(multipartiteQuotientMatrix p)ᵀ`. -/
theorem isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_transpose_mulVec {k : ℕ}
    (p : Fin k → ℕ) (lam : ℝ) :
    (multipartiteQuotientMatrix p).charpoly.IsRoot lam ↔
      ∃ z : Fin k → ℝ, z ≠ 0 ∧ (multipartiteQuotientMatrix p)ᵀ *ᵥ z = lam • z := by
  rw [← Matrix.charpoly_transpose (multipartiteQuotientMatrix p), Polynomial.IsRoot,
    Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  have hsc : Matrix.scalar (Fin k) lam *ᵥ z = lam • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hsc, sub_eq_zero, eq_comm]

/-- Block-sum projection of an adjacency eigenvector `x` of `completeMultipartiteGraphFin p`
yields an eigenvector identity `(multipartiteQuotientMatrix p)ᵀ *ᵥ z = lam • z`. -/
theorem transpose_multipartiteQuotientMatrix_mulVec_blockSum {k : ℕ} {p : Fin k → ℕ}
    {lam : ℝ} {x : (Σ i : Fin k, Fin (p i)) → ℝ}
    (hx : (SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ *ᵥ x = lam • x) :
    let z : Fin k → ℝ := fun i ↦ ∑ a : Fin (p i), x ⟨i, a⟩
    (multipartiteQuotientMatrix p)ᵀ *ᵥ z = lam • z := by
  intro z; ext i
  have hrow : ∀ a : Fin (p i), ∑ j ∈ Finset.univ.erase i, z j = lam * x ⟨i, a⟩ := fun a ↦ by
    have h1 := congrFun hx ⟨i, a⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    have hsplit : ∀ j : Fin k,
        (∑ b : Fin (p j),
          (SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ ⟨i, a⟩ ⟨j, b⟩ * x ⟨j, b⟩) =
          if j = i then 0 else z j := fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp [SimpleGraph.adjMatrix_apply]
      · simp only [hij, ↓reduceIte, z]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [SimpleGraph.adjMatrix_apply, Ne.symm hij]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1).symm
  have hlhs : ((multipartiteQuotientMatrix p)ᵀ *ᵥ z) i =
      (p i : ℝ) * ∑ j ∈ Finset.univ.erase i, z j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Matrix.transpose_apply, multipartiteQuotientMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Matrix.transpose_apply, (Finset.mem_erase.mp hj).1]
  have hrhs : (lam • z) i = ∑ a : Fin (p i), lam * x ⟨i, a⟩ := by
    simp only [Pi.smul_apply, smul_eq_mul, z, Finset.mul_sum]
  rw [hlhs, hrhs, Finset.sum_congr rfl fun a _ ↦ (hrow a).symm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Root characterization of `(completeMultipartiteGraphFin p).adjMatrix ℝ`'s characteristic
polynomial in terms of `(lam = 0 ∧ k < m)` and quotient eigenvectors. -/
theorem isRoot_charpoly_completeMultipartiteGraphFin_iff_exists_mulVec {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i : Fin k, 1 ≤ p i) (lam : ℝ) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.IsRoot lam ↔
      (lam = 0 ∧ k < ∑ i : Fin k, p i) ∨
        ∃ z : Fin k → ℝ, z ≠ 0 ∧ multipartiteQuotientMatrix p *ᵥ z = lam • z := by
  have hk_le : k ≤ ∑ i : Fin k, p i := sum_ge_k_of_one_le hp
  rw [Polynomial.IsRoot, charpoly_adjMatrix_completeMultipartiteGraphFin_eq_X_pow_mul hp,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, pow_eq_zero_iff',
    Nat.sub_ne_zero_iff_lt]
  exact or_congr_right (isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_mulVec p lam)

/-- Transpose quotient eigenvector characterization of eigenvalues of
`completeMultipartiteGraphFin p`. -/
theorem isRoot_charpoly_completeMultipartiteGraphFin_iff_exists_transpose_mulVec {k : ℕ}
    {p : Fin k → ℕ} (hp : ∀ i : Fin k, 1 ≤ p i) (lam : ℝ) :
    ((SimpleGraph.completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly.IsRoot lam ↔
      (lam = 0 ∧ k < ∑ i : Fin k, p i) ∨
        ∃ z : Fin k → ℝ, z ≠ 0 ∧ (multipartiteQuotientMatrix p)ᵀ *ᵥ z = lam • z := by
  rw [isRoot_charpoly_completeMultipartiteGraphFin_iff_exists_mulVec hp lam]
  exact or_congr_right
    ((isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_mulVec p lam).symm.trans
      (isRoot_charpoly_multipartiteQuotientMatrix_iff_exists_transpose_mulVec p lam))

/-- Counterexample at `λ = 0` to `paper-clean.tex:212` on `K_{2,2}`: `0` is an eigenvalue,
yet `0` is not an eigenvalue of `(multipartiteQuotientMatrix p)ᵀ` or `multipartiteQuotientMatrix p`.
-/
theorem completeMultipartiteGraphFin_two_two_quotient_zero_counterexample :
    let p : Fin 2 → ℕ := ![2, 2]
    let G := SimpleGraph.completeMultipartiteGraphFin p
    G.Connected ∧
      (∃ j : Fin (Fintype.card (Σ i : Fin 2, Fin (p i))), G.adjEigenvalues j = 0) ∧
      ((G.adjMatrix ℝ).charpoly.IsRoot 0) ∧
      (¬ ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ (multipartiteQuotientMatrix p)ᵀ *ᵥ z = (0 : ℝ) • z) ∧
      (¬ ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ multipartiteQuotientMatrix p *ᵥ z = (0 : ℝ) • z) := by
  intro p G
  have hroot : (G.adjMatrix ℝ).charpoly.IsRoot 0 :=
    (isRoot_charpoly_completeMultipartiteGraphFin_iff_exists_transpose_mulVec
      (fun i ↦ by fin_cases i <;> decide) 0).mpr (Or.inl ⟨rfl, by simp [p]⟩)
  have hconn : G.Connected :=
    let w0 : Σ i : Fin 2, Fin (p i) := ⟨0, ⟨0, by decide⟩⟩
    let w1 : Σ i : Fin 2, Fin (p i) := ⟨1, ⟨0, by decide⟩⟩
    { nonempty := ⟨w0⟩
      preconnected := fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
        fin_cases i <;> fin_cases j
        · exact (SimpleGraph.Adj.reachable (G := G) (u := ⟨0, a⟩) (v := w1)
            (by simp [G, w1])).trans
            (SimpleGraph.Adj.reachable (G := G) (u := w1) (v := ⟨0, b⟩) (by simp [G, w1]))
        · exact SimpleGraph.Adj.reachable (G := G) (by simp [G])
        · exact SimpleGraph.Adj.reachable (G := G) (by simp [G])
        · exact (SimpleGraph.Adj.reachable (G := G) (u := ⟨1, a⟩) (v := w0)
            (by simp [G, w0])).trans
            (SimpleGraph.Adj.reachable (G := G) (u := w0) (v := ⟨1, b⟩) (by simp [G, w0])) }
  refine ⟨hconn, (isRoot_charpoly_adjMatrix_iff_exists_adjEigenvalues G 0).mp hroot, hroot, ?_, ?_⟩
  · rintro ⟨z, hz, heq⟩; apply hz; ext i
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p] at h0 h1; fin_cases i <;> simp [h0, h1]
  · rintro ⟨z, hz, heq⟩; apply hz; ext i
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p] at h0 h1; fin_cases i <;> simp [h0, h1]

/-- Graph isomorphism between `completeBipartiteGraph (Fin m₁) (Fin m₂)` and
`completeMultipartiteGraphFin ![m₁, m₂]`. -/
def completeBipartiteIsoMultipartite (m₁ m₂ : ℕ) :
    completeBipartiteGraph (Fin m₁) (Fin m₂) ≃g
      SimpleGraph.completeMultipartiteGraphFin ![m₁, m₂] where
  toFun | .inl a => ⟨0, a⟩ | .inr b => ⟨1, b⟩
  invFun | ⟨0, a⟩ => .inl a | ⟨1, b⟩ => .inr b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨i, a⟩; fin_cases i <;> rfl
  map_rel_iff' := by rintro (a | b) (a' | b') <;> simp

/-- Characteristic polynomial of `completeBipartiteGraph (Fin m₁) (Fin m₂)` for `1 ≤ m₁, 1 ≤ m₂`.
-/
theorem charpoly_adjMatrix_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    ((completeBipartiteGraph (Fin m₁) (Fin m₂)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (m₁ + m₂ - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m₁ : ℝ) * (m₂ : ℝ))) := by
  rw [(completeBipartiteIsoMultipartite m₁ m₂).charpoly_adjMatrix_eq ℝ]
  exact SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin_two h1 h2

/-- Root multiset of `completeBipartiteGraph (Fin m₁) (Fin m₂)` for `1 ≤ m₁, 1 ≤ m₂`. -/
theorem roots_charpoly_adjMatrix_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    ((completeBipartiteGraph (Fin m₁) (Fin m₂)).adjMatrix ℝ).charpoly.roots =
      {Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))} + Multiset.replicate (m₁ + m₂ - 2) 0 +
        {-Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))} := by
  let s : ℝ := Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))
  have hsq : s * s = (m₁ : ℝ) * (m₂ : ℝ) := Real.mul_self_sqrt (by positivity)
  have hfac : Polynomial.X ^ 2 - Polynomial.C ((m₁ : ℝ) * (m₂ : ℝ)) =
      (Polynomial.X - Polynomial.C s) * (Polynomial.X + Polynomial.C s) := by
    rw [← hsq, map_mul]; ring
  rw [charpoly_adjMatrix_completeBipartiteGraph h1 h2, hfac]
  have hx : (Polynomial.X : ℝ[X]) ^ (m₁ + m₂ - 2) ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
  have hp1 : Polynomial.X - Polynomial.C s ≠ 0 := Polynomial.X_sub_C_ne_zero s
  have hp2 : Polynomial.X + Polynomial.C s ≠ 0 := (Polynomial.monic_X_add_C s).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hx (mul_ne_zero hp1 hp2)),
    Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_X_pow, Multiset.nsmul_singleton,
    Polynomial.roots_X_sub_C,
    show Polynomial.X + Polynomial.C s = Polynomial.X - Polynomial.C (-s) by
      simp [sub_neg_eq_add],
    Polynomial.roots_X_sub_C]
  abel

/-- Ordered eigenvalues of `completeBipartiteGraph (Fin m₁) (Fin m₂)` for `1 ≤ m₁, 1 ≤ m₂`. -/
theorem adjEigenvalues_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj]
    (i : Fin (Fintype.card (Fin m₁ ⊕ Fin m₂))) :
    (completeBipartiteGraph (Fin m₁) (Fin m₂)).adjEigenvalues i =
      if i.1 = 0 then Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))
      else if i.1 ≤ m₁ + m₂ - 2 then 0
      else -Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  let G := completeBipartiteGraph (Fin m₁) (Fin m₂)
  let s : ℝ := Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hcard : Fintype.card (Fin m₁ ⊕ Fin m₂) = m₁ + m₂ := by simp
  let f : Fin (Fintype.card (Fin m₁ ⊕ Fin m₂)) → ℝ := fun j ↦
    if j.1 = 0 then s else if j.1 ≤ m₁ + m₂ - 2 then 0 else -s
  have hf_anti : Antitone f := fun a b (hab : a.1 ≤ b.1) ↦ by
    dsimp only [f]; split_ifs <;> first | omega | linarith
  have hroots : (G.adjMatrix ℝ).charpoly.roots = ↑(List.ofFn f) := by
    rw [roots_charpoly_adjMatrix_completeBipartiteGraph h1 h2]
    have hlist : List.ofFn f = [s] ++ List.replicate (m₁ + m₂ - 2) 0 ++ [-s] := by
      refine List.ext_getElem (by simp [hcard]; omega) fun k hk1 _ ↦ ?_
      rw [List.length_ofFn] at hk1; rw [List.getElem_ofFn]
      by_cases hk0 : k = 0
      · subst hk0; simp [f]
      · by_cases hkmid : k ≤ m₁ + m₂ - 2
        · have hk_lt : k < ([s] ++ List.replicate (m₁ + m₂ - 2) (0 : ℝ)).length := by
            simp; omega
          rw [List.getElem_append_left hk_lt, List.getElem_append_right (by simp; omega)]
          simp [f, hk0, hkmid]
        · have hk_ge : ([s] ++ List.replicate (m₁ + m₂ - 2) (0 : ℝ)).length ≤ k := by
            simp; omega
          rw [List.getElem_append_right hk_ge]
          simp [f, hk0, hkmid]
    rw [hlist, ← Multiset.coe_add, ← Multiset.coe_add]
    simp only [Multiset.coe_replicate, Multiset.coe_singleton, s]
  have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, show (RCLike.re : ℝ → ℝ) = id from rfl, Multiset.map_coe, List.map_id,
    Multiset.coe_sort, List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf_anti.sortedGE_ofFn), ← G.adjEigenvalues_def] at hsort
  exact congrFun (List.ofFn_inj.mp hsort.symm) i

/-- `lambdaPlus (completeBipartiteGraph (Fin m₁) (Fin m₂)) = √(m₁ * m₂)`. -/
theorem lambdaPlus_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    lambdaPlus (completeBipartiteGraph (Fin m₁) (Fin m₂)) =
      Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  have hs_pos : 0 < Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  let i0 : Fin (Fintype.card (Fin m₁ ⊕ Fin m₂)) := ⟨0, by simp; omega⟩
  have heig0 : (completeBipartiteGraph (Fin m₁) (Fin m₂)).adjEigenvalues i0 =
      Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
    rw [adjEigenvalues_completeBipartiteGraph h1 h2 i0]; simp [i0]
  refine lambdaPlus_eq_of_mem_of_le ⟨i0, heig0⟩ hs_pos fun j hj ↦ ?_
  rw [adjEigenvalues_completeBipartiteGraph h1 h2 j] at hj ⊢
  split_ifs at hj ⊢ <;> linarith

/-- `lambdaMinus (completeBipartiteGraph (Fin m₁) (Fin m₂)) = -√(m₁ * m₂)`. -/
theorem lambdaMinus_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    lambdaMinus (completeBipartiteGraph (Fin m₁) (Fin m₂)) =
      -Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  have hs_pos : 0 < Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  let il : Fin (Fintype.card (Fin m₁ ⊕ Fin m₂)) := ⟨m₁ + m₂ - 1, by simp; omega⟩
  have heigl : (completeBipartiteGraph (Fin m₁) (Fin m₂)).adjEigenvalues il =
      -Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
    rw [adjEigenvalues_completeBipartiteGraph h1 h2 il]
    simp [il, show m₁ + m₂ - 1 ≠ 0 by omega, show ¬ (m₁ + m₂ - 1 ≤ m₁ + m₂ - 2) by omega]
  refine lambdaMinus_eq_of_mem_of_ge ⟨il, heigl⟩ (by linarith) fun j hj ↦ ?_
  rw [adjEigenvalues_completeBipartiteGraph h1 h2 j] at hj ⊢
  split_ifs at hj ⊢ <;> linarith

/-- `spectralGap (completeBipartiteGraph (Fin m₁) (Fin m₂)) = 2 * √(m₁ * m₂)`. -/
theorem spectralGap_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    spectralGap (completeBipartiteGraph (Fin m₁) (Fin m₂)) =
      2 * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  rw [spectralGap_def, lambdaPlus_completeBipartiteGraph h1 h2,
    lambdaMinus_completeBipartiteGraph h1 h2]; ring

/-- `spectralPower (completeBipartiteGraph (Fin m₁) (Fin m₂)) = 2 * √(m₁ * m₂)`. -/
theorem spectralPower_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    spectralPower (completeBipartiteGraph (Fin m₁) (Fin m₂)) =
      2 * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  rw [spectralPower_eq_energy, (completeBipartiteIsoMultipartite m₁ m₂).energy_eq,
    ← (SimpleGraph.completeMultipartiteGraphFin ![m₁, m₂]).weightedEnergy_adjWeight_eq_energy,
    SimpleGraph.weightedEnergy_completeBipartiteFin h1 h2 SimpleGraph.adjWeight
      SimpleGraph.adjWeight_comm, SimpleGraph.adjWeight_def, abs_one, mul_one]

/-- `spectralIndex (completeBipartiteGraph (Fin m₁) (Fin m₂)) = √(m₁ * m₂)`. -/
theorem spectralIndex_completeBipartiteGraph {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    [DecidableRel (completeBipartiteGraph (Fin m₁) (Fin m₂)).Adj] :
    spectralIndex (completeBipartiteGraph (Fin m₁) (Fin m₂)) =
      Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := by
  rw [spectralIndex_def, lambdaPlus_completeBipartiteGraph h1 h2,
    lambdaMinus_completeBipartiteGraph h1 h2, abs_neg, max_self,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- For `1 ≤ n`, `K_{n, n}` and `K_{2 * n}` both attain the extremal spectral gap `2 * n`. -/
theorem spectralGap_completeBipartiteGraph_eq_top {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    spectralGap (completeBipartiteGraph (Fin n) (Fin n)) = 2 * (n : ℝ) ∧
      spectralGap (⊤ : SimpleGraph (Fin (2 * n))) = 2 * (n : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [spectralGap_completeBipartiteGraph hn hn, Real.sqrt_mul_self (Nat.cast_nonneg n)]
  · rw [spectralGap_top (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]

/-- Roots of `((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).charpoly` are `3` and `-1` (thrice). -/
theorem roots_charpoly_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).charpoly.roots =
      {(3 : ℝ)} + Multiset.replicate 3 (-1 : ℝ) := by
  have h := roots_charpoly_top_fin (m := 4) (by decide)
  rwa [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, show 4 - 1 = 3 by decide] at h

/-- `spectralGap (⊤ : SimpleGraph (Fin 4)) = 4`. -/
theorem spectralGap_top_fin_four :
    spectralGap (⊤ : SimpleGraph (Fin 4)) = 4 := by
  rw [spectralGap_top (by decide)]; norm_num

/-- Graph isomorphism `SimpleGraph.cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)`. -/
def cycleGraph_four_iso_completeBipartiteGraph_two_two :
    SimpleGraph.cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  invFun
    | Sum.inl a => if a = 0 then 0 else 2
    | Sum.inr b => if b = 0 then 1 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with a | b <;> [fin_cases a; fin_cases b] <;> rfl
  map_rel_iff' := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp only [completeBipartiteGraph_adj, SimpleGraph.cycleGraph_adj] <;> decide

/-- Roots of `((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly` are `{2, 0, 0, -2}`. -/
theorem roots_charpoly_cycleGraph_four :
    ((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly.roots =
      {(2 : ℝ)} + Multiset.replicate 2 (0 : ℝ) + {(-2 : ℝ)} := by
  classical
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  rw [cycleGraph_four_iso_completeBipartiteGraph_two_two.charpoly_adjMatrix_eq ℝ,
    roots_charpoly_adjMatrix_completeBipartiteGraph (by decide) (by decide)]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
  norm_num; rw [h4]

/-- `spectralGap (completeBipartiteGraph (Fin 2) (Fin 2)) = 4`. -/
theorem spectralGap_completeBipartiteGraph_two_two
    {_ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj} :
    spectralGap (completeBipartiteGraph (Fin 2) (Fin 2)) = 4 := by
  rw [spectralGap_completeBipartiteGraph (by decide) (by decide)]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
  norm_num; rw [h4]; norm_num

/-- `spectralGap (SimpleGraph.cycleGraph 4) = 4`. -/
theorem spectralGap_cycleGraph_four :
    spectralGap (SimpleGraph.cycleGraph 4) = 4 := by
  classical
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  rw [iso_spectralGap_eq cycleGraph_four_iso_completeBipartiteGraph_two_two,
    spectralGap_completeBipartiteGraph_two_two]

/-- Depressed cubic factorization of the characteristic polynomial of the complete tripartite
graph `completeMultipartiteGraphFin ![a, b, c]`. -/
theorem charpoly_adjMatrix_completeMultipartiteGraphFin_three_cubic {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    let r : ℝ := -((a : ℝ) * b + a * c + b * c)
    let s : ℝ := -(2 * (a : ℝ) * b * c)
    ((SimpleGraph.completeMultipartiteGraphFin ![a, b, c]).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (a + b + c - 3) *
        (Polynomial.X ^ 3 + Polynomial.C r * Polynomial.X + Polynomial.C s) := by
  intro r s
  rw [SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin_three ha hb hc]
  congr 1; dsimp only [r, s]; rw [map_neg, map_neg]; ring

/-- For non-equipartite complete tripartite graphs (`¬ (a = b ∧ b = c)`), the depressed cubic
discriminant `-(4 * r ^ 3 + 27 * s ^ 2)` is strictly positive. -/
theorem tripartiteDiscriminant_pos_of_not_all_eq {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hneq : ¬ (a = b ∧ b = c)) :
    let r : ℝ := -((a : ℝ) * b + a * c + b * c)
    let s : ℝ := -(2 * (a : ℝ) * b * c)
    0 < -(4 * r ^ 3 + 27 * s ^ 2) := by
  intro r s
  let x : ℝ := (b : ℝ) * (c : ℝ); let y : ℝ := (a : ℝ) * (c : ℝ)
  let z : ℝ := (a : ℝ) * (b : ℝ)
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hz : 0 < z := by positivity
  have hdiscr : -(4 * r ^ 3 + 27 * s ^ 2) =
      2 * ((x + y + 7 * z) * (x - y) ^ 2 + (y + z + 7 * x) * (y - z) ^ 2 +
        (z + x + 7 * y) * (z - x) ^ 2) := by dsimp only [r, s, x, y, z]; ring
  have hxy_or : x ≠ y ∨ y ≠ z := by
    by_contra hxy; rw [not_or, not_ne_iff, not_ne_iff] at hxy
    have ha_pos : (0 : ℝ) < a := by positivity
    have hc_pos : (0 : ℝ) < c := by positivity
    exact hneq ⟨by exact_mod_cast (mul_right_cancel₀ hc_pos.ne' hxy.1).symm,
      by exact_mod_cast (mul_left_cancel₀ ha_pos.ne' hxy.2).symm⟩
  have h1 : 0 ≤ (x + y + 7 * z) * (x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (y + z + 7 * x) * (y - z) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ (z + x + 7 * y) * (z - x) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [hdiscr]; rcases hxy_or with hxy | hyz
  · linarith [mul_pos (by linarith : 0 < x + y + 7 * z) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]
  · linarith [mul_pos (by linarith : 0 < y + z + 7 * x) (sq_pos_of_ne_zero (sub_ne_zero.mpr hyz))]

end RemarksAndSpecializations

end Papers.arxiv_2306_06860
