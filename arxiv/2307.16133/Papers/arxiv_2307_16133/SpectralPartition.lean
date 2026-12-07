module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplacian Eigenbasis, Spectral Partition Tree, and Vertex-Transitive Weights

Formalizes Lemma 2 (`main.tex:116-124`), Definition 1 (`main.tex:138-166`), Example 1 (Fig. 1,
`main.tex:169-219`), and Eqs. (2)–(6) and unnumbered equations (`main.tex:336-343`)
from Wang, Jiang, Feng, and Li (`arXiv:2307.16133v4`).

## Main definitions

* `Papers.arxiv_2307_16133.realToComplexVec`: canonical embedding `EuclideanSpace ℝ V →
  EuclideanSpace ℂ V`.
* `Papers.arxiv_2307_16133.lambdaIdx` / `Papers.arxiv_2307_16133.lambdaBarIdx`: recursive
  spectral partition index sets `Λ_k` and `\overline{Λ}_k` from Definition 1(i).
* `Papers.arxiv_2307_16133.spectralDepth`: minimal `d_M` such that `Λ_{d_M}` contains only `0`.
* `Papers.arxiv_2307_16133.subsetWeight` / `Papers.arxiv_2307_16133.subsetState`: squared
  amplitude weight and normalized projection state onto an eigenindex subset.
* `Papers.arxiv_2307_16133.wVec` / `Papers.arxiv_2307_16133.wBarVec`: recursive unit states
  `|w_k⟩` and `|\overline{w}_k⟩` from Definition 1(ii).
* `Papers.arxiv_2307_16133.example1Lam`: the 6-eigenvalue spectrum `(0, 1, 3, 6, 64, 64)` from
  Example 1 (Fig. 1, `main.tex:169-219`).

## Main results

* `Papers.arxiv_2307_16133.lemma2_i_simple_zero_eigenvalue`: Lemma 2(i) (`main.tex:118`).
* `Papers.arxiv_2307_16133.lemma2_ii_real_eigenbasis`: Lemma 2(ii) (`main.tex:119`).
* `Papers.arxiv_2307_16133.exp_neg_I_mul_div_setGcd_eq_one_iff` /
  `Papers.arxiv_2307_16133.exp_neg_I_mul_div_setGcd_eq_neg_one_iff`: equivalence between
  Definition 1(i)'s exponential condition and `2 * gcd(Λ_k) ∣ λ`.
* `Papers.arxiv_2307_16133.spectralDepth_lt_card_image`: `d_M < #(distinct eigenvalues)`.
* `Papers.arxiv_2307_16133.toEuclideanLin_walkOp_wVec_succ` /
  `Papers.arxiv_2307_16133.toEuclideanLin_walkOp_wVec_reflect`: Eqs. (3)–(5) & unnumbered Eq.
  (`main.tex:312`).
* `Papers.arxiv_2307_16133.example1_spectralDepth`: Example 1 (`d_M = 3`, Fig. 1).
* `Papers.arxiv_2307_16133.IsVertexTransitive.lapSpectralProj_diag_eq`: constant diagonal of
  spectral projections on vertex-transitive graphs.
* `Papers.arxiv_2307_16133.vertexTransitive_subsetWeight_lambdaIdx` /
  `Papers.arxiv_2307_16133.vertexTransitive_inner_wVec_succ`: Eqs. (2) & (6).
* `Papers.arxiv_2307_16133.connected_wVec_spectralDepth_eq_uniformState`: unnumbered Eq.
  (`main.tex:336-343`).
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Real-to-Complex Embedding and Lemma 2 -/

section Lemma2

/-- Canonical real-to-complex embedding `EuclideanSpace ℝ V → EuclideanSpace ℂ V`. -/
def realToComplexVec {V : Type*} (v : EuclideanSpace ℝ V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 (fun u ↦ (v.ofLp u : ℂ))

@[simp]
theorem realToComplexVec_apply {V : Type*} (v : EuclideanSpace ℝ V) (u : V) :
    (realToComplexVec v).ofLp u = (v.ofLp u : ℂ) := by rfl

/-- `realToComplexVec` preserves inner products (up to coercion `ℝ → ℂ`). -/
theorem inner_realToComplexVec {V : Type*} [Fintype V] (v w : EuclideanSpace ℝ V) :
    ⟪realToComplexVec v, realToComplexVec w⟫_ℂ = (inner ℝ v w : ℂ) := by
  simp only [PiLp.inner_apply, realToComplexVec_apply, RCLike.inner_apply, Complex.conj_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

/-- `realToComplexVec` preserves norms. -/
theorem norm_realToComplexVec {V : Type*} [Fintype V] (v : EuclideanSpace ℝ V) :
    ‖realToComplexVec v‖ = ‖v‖ := by
  have hsq : ‖realToComplexVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := inner_realToComplexVec v v
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h)
  nlinarith [norm_nonneg (realToComplexVec v), norm_nonneg v]

/-- Complex inner product of a basis state `|u⟩` with `realToComplexVec v` equals `(v u : ℂ)`. -/
theorem inner_ket_realToComplexVec {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (v : EuclideanSpace ℝ V) :
    ⟪ket u, realToComplexVec v⟫_ℂ = (v.ofLp u : ℂ) := by
  simp [PiLp.inner_apply, ket_apply, realToComplexVec_apply]

/-- Complex inner product of `realToComplexVec v` with a basis state `|u⟩` equals `(v u : ℂ)`. -/
theorem inner_realToComplexVec_ket {V : Type*} [Fintype V] [DecidableEq V]
    (v : EuclideanSpace ℝ V) (u : V) :
    ⟪realToComplexVec v, ket u⟫_ℂ = (v.ofLp u : ℂ) := by
  rw [← inner_conj_symm, inner_ket_realToComplexVec, Complex.conj_ofReal]

/-- The real Laplacian matrix coerces entrywise to the complex Laplacian matrix. -/
theorem lapMatrix_real_map_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).map Complex.ofReal = G.lapMatrix ℂ := by
  ext u v
  simp only [Matrix.map_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;> simp [huv, hadj]

/-- **Lemma 2(i) (`main.tex:118`)**: For a connected finite simple graph `G`, `0` is a simple
eigenvalue of `G.lapMatrix ℝ` (algebraic multiplicity `1`), and the `0`-eigenspace is spanned by
the all-ones vector `(1, ..., 1)^T`. -/
theorem lemma2_i_simple_zero_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ((G.lapMatrix ℝ).charpoly).roots.count (0 : ℝ) = 1 ∧
      G.lapMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 ∧
      G.lapEuclideanEigenspace 0 = Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))} := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hne : WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) ≠ (0 : EuclideanSpace ℝ V) := by
    intro h0
    have hv := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) h0
    simp at hv
  refine ⟨?_, G.lapMatrix_mulVec_one_eq_zero ℝ, hG.lapEuclideanEigenspace_zero⟩
  rw [← G.finrank_lapEuclideanEigenspace_eq_count_roots 0, hG.lapEuclideanEigenspace_zero,
    finrank_span_singleton hne]

/-- **Lemma 2(ii) (`main.tex:119`)**: Every real symmetric matrix (in particular `G.lapMatrix ℂ`)
admits an orthonormal eigenbasis `η` in `EuclideanSpace ℂ V` with spectral decomposition
`L = ∑_i λ_i |η_i⟩⟨η_i|` whose vertex amplitudes `⟪|v⟩, η_i⟫` are all real. -/
theorem lemma2_ii_real_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
    (∀ i, ‖η i‖ = 1) ∧
    (∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0) ∧
    (∀ i, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η i) = (hL.eigenvalues i : ℂ) • η i) ∧
    G.lapMatrix ℂ = ∑ i : V, (hL.eigenvalues i : ℂ) • rankOneOp (η i) ∧
    (∀ (v i : V), (⟪ket v, η i⟫_ℂ).im = 0) := by
  intro hL η
  have horth : Orthonormal ℝ hL.eigenvectorBasis := hL.eigenvectorBasis.orthonormal
  have hnorm : ∀ i, ‖η i‖ = 1 := fun i ↦ by
    rw [norm_realToComplexVec, horth.1 i]
  have hpair : ∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0 := fun i j hij ↦ by
    rw [inner_realToComplexVec, horth.2 hij, Complex.ofReal_zero]
  have heig : ∀ i, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η i) =
      (hL.eigenvalues i : ℂ) • η i := by
    intro i
    have hreal := hL.mulVec_eigenvectorBasis i
    ext u
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [← lapMatrix_real_map_ofReal G, Matrix.mulVec, dotProduct]
    have hru := congrFun hreal u
    rw [Matrix.mulVec, dotProduct] at hru
    simp only [η, Matrix.map_apply, realToComplexVec_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact_mod_cast hru
  have hdecomp : G.lapMatrix ℂ = ∑ i : V, (hL.eigenvalues i : ℂ) • rankOneOp (η i) := by
    apply Matrix.toEuclideanLin.injective
    ext x u
    have hbasis : ∀ v : EuclideanSpace ℂ V, v = ∑ i : V, ⟪η i, v⟫_ℂ • η i := by
      intro v
      let vre : EuclideanSpace ℝ V := WithLp.toLp 2 (fun w ↦ (v.ofLp w).re)
      let vim : EuclideanSpace ℝ V := WithLp.toLp 2 (fun w ↦ (v.ofLp w).im)
      have hv_split : v = realToComplexVec vre + Complex.I • realToComplexVec vim := by
        ext w
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          realToComplexVec_apply, vre, vim]
        rw [mul_comm Complex.I, Complex.re_add_im]
      have hlift : ∀ y : EuclideanSpace ℝ V,
          realToComplexVec y = ∑ i : V, ⟪η i, realToComplexVec y⟫_ℂ • η i := by
        intro y
        have hy := hL.eigenvectorBasis.sum_repr' y
        ext w
        have hyw := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp w) hy.symm
        simp only [realToComplexVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at hyw ⊢
        rw [hyw, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [η, inner_realToComplexVec, realToComplexVec_apply, Complex.ofReal_mul]
      conv_lhs => rw [hv_split, hlift vre, hlift vim, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hv_split, inner_add_right, inner_smul_right, add_smul, smul_smul]
    have hlhs : Matrix.toEuclideanLin (G.lapMatrix ℂ) x =
        ∑ i : V, ((hL.eigenvalues i : ℂ) * ⟪η i, x⟫_ℂ) • η i := by
      conv_lhs => rw [hbasis x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, heig i, smul_smul, mul_comm]
    have hrhs : Matrix.toEuclideanLin (∑ i : V, (hL.eigenvalues i : ℂ) • rankOneOp (η i)) x =
        ∑ i : V, ((hL.eigenvalues i : ℂ) * ⟪η i, x⟫_ℂ) • η i := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneOp, smul_smul]
    exact congrArg (fun z : EuclideanSpace ℂ V ↦ z.ofLp u) (hlhs.trans hrhs.symm)
  refine ⟨hnorm, hpair, heig, hdecomp, fun v i ↦ ?_⟩
  rw [inner_ket_realToComplexVec, Complex.ofReal_im]

/-- Every vertex state `|m⟩` expands in the real Laplacian eigenbasis with real coefficients
`α_i = (eigenvectorBasis i) m`. -/
theorem ket_eq_sum_real_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
    let α : V → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
    ket m = ∑ i : V, (α i : ℂ) • η i := by
  intro hL η α
  let em : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single m (1 : ℝ))
  have hem : realToComplexVec em = ket m := by
    ext u
    simp only [realToComplexVec_apply, em, ket_apply]
    by_cases h : u = m <;> simp [h]
  have hre := hL.eigenvectorBasis.sum_repr' em
  have hcoeff : ∀ i : V, inner ℝ (hL.eigenvectorBasis i) em = α i := fun i ↦ by
    simp [em, α, PiLp.inner_apply]
  rw [← hem]
  ext u
  have hu := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp u) hre.symm
  simp only [realToComplexVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hu ⊢
  rw [hu, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [η, realToComplexVec_apply, hcoeff i, Complex.ofReal_mul]

end Lemma2

/-! ### 2. Definition 1: Recursive Spectral Partition Tree and States `|w_k⟩`, `|\overline{w}_k⟩` -/

section SpectralPartitionDef

/-- Recursive even-quotient index subset `Λ_k` from Definition 1(i) (`main.tex:141-145`). -/
def lambdaIdx {ι : Type*} [Fintype ι] (lam : ι → ℤ) : ℕ → Finset ι
  | 0 => Finset.univ
  | k + 1 =>
    let S := lambdaIdx lam k
    let g := setGcd (S.image lam)
    S.filter fun i ↦ ((2 * g : ℕ) : ℤ) ∣ lam i

/-- Recursive odd-quotient index subset `\overline{Λ}_k` from Definition 1(i) (`main.tex:146-149`).
For `k = 0`, set to `∅`. -/
def lambdaBarIdx {ι : Type*} [Fintype ι] (lam : ι → ℤ) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 =>
    let S := lambdaIdx lam k
    let g := setGcd (S.image lam)
    S.filter fun i ↦ ¬ ((2 * g : ℕ) : ℤ) ∣ lam i

@[simp]
theorem lambdaIdx_zero {ι : Type*} [Fintype ι] (lam : ι → ℤ) :
    lambdaIdx lam 0 = Finset.univ := by rfl

theorem lambdaIdx_succ {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ) :
    lambdaIdx lam (k + 1) =
      (lambdaIdx lam k).filter fun i ↦
        ((2 * setGcd ((lambdaIdx lam k).image lam) : ℕ) : ℤ) ∣ lam i := by rfl

theorem lambdaBarIdx_succ {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ) :
    lambdaBarIdx lam (k + 1) =
      (lambdaIdx lam k).filter fun i ↦
        ¬ ((2 * setGcd ((lambdaIdx lam k).image lam) : ℕ) : ℤ) ∣ lam i := by rfl

/-- `Λ_{k+1} ⊆ Λ_k`. -/
theorem lambdaIdx_succ_subset {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ) :
    lambdaIdx lam (k + 1) ⊆ lambdaIdx lam k :=
  Finset.filter_subset _ _

/-- `\overline{Λ}_{k+1} ⊆ Λ_k`. -/
theorem lambdaBarIdx_succ_subset {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ) :
    lambdaBarIdx lam (k + 1) ⊆ lambdaIdx lam k :=
  Finset.filter_subset _ _

/-- `Λ_{k+1}` and `\overline{Λ}_{k+1}` are disjoint. -/
theorem disjoint_lambdaIdx_lambdaBarIdx {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ) :
    Disjoint (lambdaIdx lam (k + 1)) (lambdaBarIdx lam (k + 1)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1

/-- `Λ_k = Λ_{k+1} ∪ \overline{Λ}_{k+1}` (`main.tex:235`). -/
theorem lambdaIdx_union_lambdaBarIdx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℤ) (k : ℕ) :
    lambdaIdx lam (k + 1) ∪ lambdaBarIdx lam (k + 1) = lambdaIdx lam k := by
  ext i
  simp only [Finset.mem_union, lambdaIdx_succ, lambdaBarIdx_succ, Finset.mem_filter]
  tauto

/-- Every zero-eigenvalue index belongs to `Λ_k` for all `k : ℕ`. -/
theorem mem_lambdaIdx_of_eq_zero {ι : Type*} [Fintype ι] (lam : ι → ℤ) {i : ι}
    (hi : lam i = 0) (k : ℕ) :
    i ∈ lambdaIdx lam k := by
  induction k with
  | zero => exact Finset.mem_univ i
  | succ k ih =>
    rw [lambdaIdx_succ, Finset.mem_filter]
    exact ⟨ih, hi ▸ dvd_zero _⟩

/-- Membership in `Λ_k` depends only on the eigenvalue `lam i`. -/
theorem mem_lambdaIdx_iff_of_eq {ι : Type*} [Fintype ι] (lam : ι → ℤ) {i j : ι}
    (hij : lam i = lam j) (k : ℕ) :
    i ∈ lambdaIdx lam k ↔ j ∈ lambdaIdx lam k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [lambdaIdx_succ, Finset.mem_filter, ih, hij]

/-- Membership in `\overline{Λ}_k` depends only on the eigenvalue `lam i`. -/
theorem mem_lambdaBarIdx_iff_of_eq {ι : Type*} [Fintype ι] (lam : ι → ℤ) {i j : ι}
    (hij : lam i = lam j) (k : ℕ) :
    i ∈ lambdaBarIdx lam k ↔ j ∈ lambdaBarIdx lam k := by
  cases k with
  | zero => simp [lambdaBarIdx]
  | succ k =>
    simp only [lambdaBarIdx_succ, Finset.mem_filter, mem_lambdaIdx_iff_of_eq lam hij k, hij]

/-- Complex exponential evaluation at an integer multiple of `-i π`. -/
private lemma exp_neg_I_mul_int_mul_pi (q : ℤ) :
    Complex.exp (-Complex.I * (Real.pi : ℂ) * (q : ℂ)) = if (2 : ℤ) ∣ q then 1 else -1 := by
  have h1 : Complex.exp (-Complex.I * (Real.pi : ℂ) * (q : ℂ)) =
      (Complex.exp (-Complex.I * (Real.pi : ℂ))) ^ q := by
    rw [← Complex.exp_int_mul]
    congr 1; ring
  have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = (-1 : ℂ) := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h1, hpi]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    rw [zpow_mul, show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, q = 2 * r + 1 := by
      refine ⟨q / 2, ?_⟩
      have hmod : q % 2 = 1 := by
        have h01 := Int.emod_two_eq_zero_or_one q
        rcases h01 with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) h
        · exact h1
      omega
    rw [hr, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
      show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul, zpow_one]

/-- **Definition 1(i) (`main.tex:143`)**: for `i ∈ Λ_k`,
`exp(-i λ_i π / gcd(Λ_k)) = 1 ↔ 2 * gcd(Λ_k) ∣ λ_i`. -/
theorem exp_neg_I_mul_div_setGcd_eq_one_iff {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ) {i : ι}
    (hi : i ∈ lambdaIdx lam k) :
    Complex.exp (-Complex.I * ((Real.pi / (setGcd ((lambdaIdx lam k).image lam) : ℝ) : ℝ) : ℂ) *
        (lam i : ℂ)) = 1 ↔
      ((2 * setGcd ((lambdaIdx lam k).image lam) : ℕ) : ℤ) ∣ lam i := by
  set g : ℕ := setGcd ((lambdaIdx lam k).image lam)
  have hg_pos : 0 < g := setGcd_pos _
  have hdvd : (g : ℤ) ∣ lam i := setGcd_dvd (Finset.mem_image_of_mem lam hi)
  obtain ⟨q, hq⟩ := hdvd
  have harg : -Complex.I * ((Real.pi / (g : ℝ) : ℝ) : ℂ) * (lam i : ℂ) =
      -Complex.I * (Real.pi : ℂ) * (q : ℂ) := by
    have hg_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [hq]; push_cast; field_simp
  rw [harg, exp_neg_I_mul_int_mul_pi]
  have hdvd_iff : ((2 * g : ℕ) : ℤ) ∣ lam i ↔ (2 : ℤ) ∣ q := by
    rw [hq, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      exact mul_left_cancel₀ hg_ne (by linarith)
    · rintro ⟨r, rfl⟩
      exact ⟨r, by ring⟩
  rw [hdvd_iff]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    norm_num

/-- **Definition 1(i) (`main.tex:147`)**: for `i ∈ Λ_k`,
`exp(-i λ_i π / gcd(Λ_k)) = -1 ↔ ¬ (2 * gcd(Λ_k) ∣ λ_i)`. -/
theorem exp_neg_I_mul_div_setGcd_eq_neg_one_iff {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ)
    {i : ι} (hi : i ∈ lambdaIdx lam k) :
    Complex.exp (-Complex.I * ((Real.pi / (setGcd ((lambdaIdx lam k).image lam) : ℝ) : ℝ) : ℂ) *
        (lam i : ℂ)) = -1 ↔
      ¬ ((2 * setGcd ((lambdaIdx lam k).image lam) : ℕ) : ℤ) ∣ lam i := by
  set g : ℕ := setGcd ((lambdaIdx lam k).image lam)
  have hg_pos : 0 < g := setGcd_pos _
  have hdvd : (g : ℤ) ∣ lam i := setGcd_dvd (Finset.mem_image_of_mem lam hi)
  obtain ⟨q, hq⟩ := hdvd
  have harg : -Complex.I * ((Real.pi / (g : ℝ) : ℝ) : ℂ) * (lam i : ℂ) =
      -Complex.I * (Real.pi : ℂ) * (q : ℂ) := by
    have hg_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [hq]; push_cast; field_simp
  rw [harg, exp_neg_I_mul_int_mul_pi]
  have hdvd_iff : ((2 * g : ℕ) : ℤ) ∣ lam i ↔ (2 : ℤ) ∣ q := by
    rw [hq, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      exact mul_left_cancel₀ hg_ne (by linarith)
    · rintro ⟨r, rfl⟩
      exact ⟨r, by ring⟩
  rw [hdvd_iff]
  split_ifs with h
  · constructor
    · intro h1; exfalso; norm_num at h1
    · intro hn; exact absurd h hn
  · simp [h]

/-- Distinct nonzero eigenvalues strictly decrease at every step while nonempty. -/
private lemma card_nonzero_image_lt {ι : Type*} [Fintype ι] (lam : ι → ℤ) (k : ℕ)
    (hne : (((lambdaIdx lam k).image lam).filter (· ≠ 0)).Nonempty) :
    (((lambdaIdx lam (k + 1)).image lam).filter (· ≠ 0)).card <
      (((lambdaIdx lam k).image lam).filter (· ≠ 0)).card := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_image] at hx ⊢
    obtain ⟨⟨i, hi, rfl⟩, hne0⟩ := hx
    exact ⟨⟨i, lambdaIdx_succ_subset lam k hi, rfl⟩, hne0⟩
  · intro hsub
    obtain ⟨x, hx_mem, hx_ndvd⟩ := exists_not_two_mul_setGcd_dvd hne
    have hx_ne0 : x ≠ 0 := fun h0 ↦ hx_ndvd (h0 ▸ dvd_zero _)
    have hx_in : x ∈ ((lambdaIdx lam (k + 1)).image lam).filter (· ≠ 0) :=
      hsub (Finset.mem_filter.mpr ⟨hx_mem, hx_ne0⟩)
    rw [Finset.mem_filter, Finset.mem_image] at hx_in
    obtain ⟨⟨i, hi, rfl⟩, _⟩ := hx_in
    rw [lambdaIdx_succ, Finset.mem_filter] at hi
    exact hx_ndvd hi.2

/-- Termination of Definition 1(i): after at most `#(distinct nonzero eigenvalues)` steps, `Λ_k`
contains only `0`. -/
theorem exists_lambdaIdx_all_zero {ι : Type*} [Fintype ι] (lam : ι → ℤ) :
    ∃ k : ℕ, ∀ i ∈ lambdaIdx lam k, lam i = 0 := by
  have hbound : ∀ m : ℕ,
      (((lambdaIdx lam m).image lam).filter (· ≠ 0)).card ≤
        (((Finset.univ.image lam).filter (· ≠ 0)).card) - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hne : (((lambdaIdx lam m).image lam).filter (· ≠ 0)).Nonempty
      · have hlt := card_nonzero_image_lt lam m hne
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsub : (((lambdaIdx lam (m + 1)).image lam).filter (· ≠ 0)) ⊆
            (((lambdaIdx lam m).image lam).filter (· ≠ 0)) := by
          intro x hx
          rw [Finset.mem_filter, Finset.mem_image] at hx ⊢
          obtain ⟨⟨i, hi, rfl⟩, hne0⟩ := hx
          exact ⟨⟨i, lambdaIdx_succ_subset lam m hi, rfl⟩, hne0⟩
        rw [hne, Finset.subset_empty] at hsub
        rw [hsub, Finset.card_empty]
        exact Nat.zero_le _
  refine ⟨((Finset.univ.image lam).filter (· ≠ 0)).card, fun i hi ↦ ?_⟩
  have h0 := hbound ((Finset.univ.image lam).filter (· ≠ 0)).card
  rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at h0
  by_contra hne0
  have hmem : lam i ∈ ((lambdaIdx lam
      ((Finset.univ.image lam).filter (· ≠ 0)).card).image lam).filter (· ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem lam hi, hne0⟩
  rw [h0] at hmem
  exact Finset.notMem_empty _ hmem

/-- **Definition 1(i) (`main.tex:150`)**: the minimal step count `d_M` such that `Λ_{d_M}` contains
only `0`. -/
def spectralDepth {ι : Type*} [Fintype ι] (lam : ι → ℤ) : ℕ :=
  Nat.find (exists_lambdaIdx_all_zero lam)

/-- At `k = spectralDepth lam`, every element of `Λ_{d_M}` is `0`. -/
theorem lambdaIdx_spectralDepth_all_zero {ι : Type*} [Fintype ι] (lam : ι → ℤ) :
    ∀ i ∈ lambdaIdx lam (spectralDepth lam), lam i = 0 :=
  Nat.find_spec (exists_lambdaIdx_all_zero lam)

/-- At `k = spectralDepth lam`, `Λ_{d_M} = {i | lam i = 0}`. -/
theorem lambdaIdx_spectralDepth_eq_filter_zero {ι : Type*} [Fintype ι] (lam : ι → ℤ) :
    lambdaIdx lam (spectralDepth lam) = Finset.univ.filter fun i ↦ lam i = 0 := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨lambdaIdx_spectralDepth_all_zero lam i, fun h ↦ mem_lambdaIdx_of_eq_zero lam h _⟩

/-- For every `k < spectralDepth lam`, `Λ_k` contains at least one nonzero eigenvalue. -/
theorem exists_nonzero_of_lt_spectralDepth {ι : Type*} [Fintype ι] (lam : ι → ℤ) {k : ℕ}
    (hk : k < spectralDepth lam) :
    ∃ i ∈ lambdaIdx lam k, lam i ≠ 0 := by
  have h := Nat.find_min (exists_lambdaIdx_all_zero lam) hk
  push Not at h
  exact h

/-- Characterization of `spectralDepth lam = d`. -/
theorem spectralDepth_eq_iff {ι : Type*} [Fintype ι] (lam : ι → ℤ) (d : ℕ) :
    spectralDepth lam = d ↔
      (∀ i ∈ lambdaIdx lam d, lam i = 0) ∧
      (∀ m < d, ∃ i ∈ lambdaIdx lam m, lam i ≠ 0) := by
  constructor
  · rintro rfl
    exact ⟨lambdaIdx_spectralDepth_all_zero lam,
      fun m hm ↦ exists_nonzero_of_lt_spectralDepth lam hm⟩
  · rintro ⟨hd, hlt⟩
    have hle : spectralDepth lam ≤ d := Nat.find_min' (exists_lambdaIdx_all_zero lam) hd
    by_contra hne
    have hlt' : spectralDepth lam < d := lt_of_le_of_ne hle hne
    obtain ⟨i, hi, hne0⟩ := hlt _ hlt'
    exact hne0 (lambdaIdx_spectralDepth_all_zero lam i hi)

/-- For every `k < spectralDepth lam`, `\overline{Λ}_{k+1}` is nonempty (`main.tex:233`). -/
theorem lambdaBarIdx_succ_nonempty {ι : Type*} [Fintype ι] (lam : ι → ℤ) {k : ℕ}
    (hk : k < spectralDepth lam) :
    (lambdaBarIdx lam (k + 1)).Nonempty := by
  obtain ⟨i₀, hi₀, hne0⟩ := exists_nonzero_of_lt_spectralDepth lam hk
  have hne : (((lambdaIdx lam k).image lam).filter (· ≠ 0)).Nonempty :=
    ⟨lam i₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem lam hi₀, hne0⟩⟩
  obtain ⟨x, hx_mem, hx_ndvd⟩ := exists_not_two_mul_setGcd_dvd hne
  rw [Finset.mem_image] at hx_mem
  obtain ⟨i, hi, rfl⟩ := hx_mem
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hx_ndvd⟩⟩

/-- If `0` occurs as an eigenvalue, then `Λ_k` is nonempty for all `k`. -/
theorem lambdaIdx_nonempty_of_exists_zero {ι : Type*} [Fintype ι] (lam : ι → ℤ)
    (h0 : ∃ i : ι, lam i = 0) (k : ℕ) :
    (lambdaIdx lam k).Nonempty := by
  obtain ⟨i, hi⟩ := h0
  exact ⟨i, mem_lambdaIdx_of_eq_zero lam hi k⟩

/-- **`d_M` is strictly less than the number of distinct eigenvalues (`main.tex:235, 374`)**. -/
theorem spectralDepth_lt_card_image {ι : Type*} [Fintype ι] (lam : ι → ℤ)
    (h0 : ∃ i : ι, lam i = 0) :
    spectralDepth lam < (Finset.univ.image lam).card := by
  have hle : spectralDepth lam ≤ ((Finset.univ.image lam).filter (· ≠ 0)).card := by
    refine Nat.find_min' (exists_lambdaIdx_all_zero lam) ?_
    have hbound : ∀ m : ℕ,
        (((lambdaIdx lam m).image lam).filter (· ≠ 0)).card ≤
          (((Finset.univ.image lam).filter (· ≠ 0)).card) - m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hne : (((lambdaIdx lam m).image lam).filter (· ≠ 0)).Nonempty
        · have hlt := card_nonzero_image_lt lam m hne; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsub : (((lambdaIdx lam (m + 1)).image lam).filter (· ≠ 0)) ⊆
              (((lambdaIdx lam m).image lam).filter (· ≠ 0)) := by
            intro x hx
            rw [Finset.mem_filter, Finset.mem_image] at hx ⊢
            obtain ⟨⟨i, hi, rfl⟩, hne0⟩ := hx
            exact ⟨⟨i, lambdaIdx_succ_subset lam m hi, rfl⟩, hne0⟩
          rw [hne, Finset.subset_empty] at hsub
          rw [hsub, Finset.card_empty]; exact Nat.zero_le _
    intro i hi
    have hcard0 := hbound ((Finset.univ.image lam).filter (· ≠ 0)).card
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hcard0
    by_contra hne0
    have hmem : lam i ∈ ((lambdaIdx lam
        ((Finset.univ.image lam).filter (· ≠ 0)).card).image lam).filter (· ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem lam hi, hne0⟩
    rw [hcard0] at hmem
    exact Finset.notMem_empty _ hmem
  have hlt : ((Finset.univ.image lam).filter (· ≠ 0)).card < (Finset.univ.image lam).card := by
    obtain ⟨i₀, hi₀⟩ := h0
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
    have hmem := hsub (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
    exact (Finset.mem_filter.mp hmem).2 rfl
  omega

/-- Squared-amplitude weight `∑_{i ∈ S} α_i²` of an eigenindex subset `S`. -/
def subsetWeight {ι : Type*} (α : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, α i ^ 2

theorem subsetWeight_nonneg {ι : Type*} (α : ι → ℝ) (S : Finset ι) : 0 ≤ subsetWeight α S :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem subsetWeight_union {ι : Type*} [DecidableEq ι] {α : ι → ℝ} {S T : Finset ι}
    (h : Disjoint S T) :
    subsetWeight α (S ∪ T) = subsetWeight α S + subsetWeight α T :=
  Finset.sum_union h

/-- Normalized eigenbasis-projection state `(∑_{i ∈ S} α_i²)^{-1/2} ∑_{i ∈ S} α_i |η_i⟩`. -/
noncomputable def subsetState {ι V : Type*} (η : ι → EuclideanSpace ℂ V) (α : ι → ℝ)
    (S : Finset ι) : EuclideanSpace ℂ V :=
  ((Real.sqrt (subsetWeight α S))⁻¹ : ℂ) • ∑ i ∈ S, (α i : ℂ) • η i

theorem subsetState_eq {ι V : Type*} (η : ι → EuclideanSpace ℂ V) (α : ι → ℝ) (S : Finset ι) :
    subsetState η α S =
      ((Real.sqrt (subsetWeight α S))⁻¹ : ℂ) • ∑ i ∈ S, (α i : ℂ) • η i := by rfl

/-- Recursive states `|w_k⟩` from Definition 1(ii) (`main.tex:156-160`). -/
noncomputable def wVec {ι V : Type*} [Fintype ι] (lam : ι → ℤ) (η : ι → EuclideanSpace ℂ V)
    (α : ι → ℝ) (k : ℕ) : EuclideanSpace ℂ V :=
  if k = 0 then ∑ i : ι, (α i : ℂ) • η i else subsetState η α (lambdaIdx lam k)

theorem wVec_zero {ι V : Type*} [Fintype ι] (lam : ι → ℤ) (η : ι → EuclideanSpace ℂ V)
    (α : ι → ℝ) :
    wVec lam η α 0 = ∑ i : ι, (α i : ℂ) • η i := by
  simp [wVec]

theorem wVec_succ {ι V : Type*} [Fintype ι] (lam : ι → ℤ) (η : ι → EuclideanSpace ℂ V)
    (α : ι → ℝ) (k : ℕ) :
    wVec lam η α (k + 1) = subsetState η α (lambdaIdx lam (k + 1)) := by
  simp [wVec]

/-- Recursive complementary states `|\overline{w}_k⟩` from Definition 1(ii) (`main.tex:161-164`). -/
noncomputable def wBarVec {ι V : Type*} [Fintype ι] (lam : ι → ℤ) (η : ι → EuclideanSpace ℂ V)
    (α : ι → ℝ) (k : ℕ) : EuclideanSpace ℂ V :=
  subsetState η α (lambdaBarIdx lam k)

theorem wBarVec_eq {ι V : Type*} [Fintype ι] (lam : ι → ℤ) (η : ι → EuclideanSpace ℂ V)
    (α : ι → ℝ) (k : ℕ) :
    wBarVec lam η α k = subsetState η α (lambdaBarIdx lam k) := by rfl

/-- When `∑_i α_i² = 1`, `wVec lam η α k = subsetState η α (lambdaIdx lam k)` for ALL `k : ℕ`
(including `k = 0`). -/
theorem wVec_eq_subsetState {ι V : Type*} [Fintype ι] (lam : ι → ℤ) (η : ι → EuclideanSpace ℂ V)
    {α : ι → ℝ} (hsum : subsetWeight α Finset.univ = 1) (k : ℕ) :
    wVec lam η α k = subsetState η α (lambdaIdx lam k) := by
  cases k with
  | zero =>
    simp [wVec, subsetState, hsum]
  | succ k =>
    simp [wVec]

/-- Inner product of two unnormalized eigenbasis sums `∑_{i ∈ S} α_i |η_i⟩` and
`∑_{j ∈ T} α_j |η_j⟩` equals `∑_{i ∈ S ∩ T} α_i²`. -/
private lemma inner_sum_smul_orthonormal {ι V : Type*} [DecidableEq ι] [Fintype V]
    {η : ι → EuclideanSpace ℂ V} (hnorm : ∀ i, ‖η i‖ = 1)
    (horth : ∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0) (α : ι → ℝ) (S T : Finset ι) :
    ⟪∑ i ∈ S, (α i : ℂ) • η i, ∑ j ∈ T, (α j : ℂ) • η j⟫_ℂ =
      ((subsetWeight α (S ∩ T) : ℝ) : ℂ) := by
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hrow : ∀ i ∈ S,
      ∑ j ∈ T, (α j : ℂ) * ((α i : ℂ) * ⟪η i, η j⟫_ℂ) =
        if i ∈ T then ((α i ^ 2 : ℝ) : ℂ) else 0 := by
    intro i _
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · have hii : ⟪η i, η i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm i]; norm_num
        rw [hii, mul_one]; push_cast; ring
      · intro j _ hji; rw [horth i j hji.symm, mul_zero, mul_zero]
      · intro hnot; exact absurd hiT hnot
    · simp only [hiT, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hiT (h ▸ hj)
      rw [horth i j hne, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, subsetWeight, Complex.ofReal_sum]
  refine Finset.sum_congr ?_ fun i _ ↦ by push_cast; rfl
  ext i
  simp [Finset.mem_inter]

/-- `subsetState` has unit norm whenever its weight is strictly positive. -/
theorem norm_subsetState {ι V : Type*} [Fintype V]
    {η : ι → EuclideanSpace ℂ V} (hnorm : ∀ i, ‖η i‖ = 1)
    (horth : ∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0) {α : ι → ℝ} {S : Finset ι}
    (hw : 0 < subsetWeight α S) :
    ‖subsetState η α S‖ = 1 := by
  classical
  have hsq : ‖subsetState η α S‖ ^ 2 = 1 := by
    have h1 : ⟪subsetState η α S, subsetState η α S⟫_ℂ = 1 := by
      simp only [subsetState, inner_smul_left, inner_smul_right,
        inner_sum_smul_orthonormal hnorm horth, Finset.inter_self]
      have hconj : starRingEnd ℂ ((Real.sqrt (subsetWeight α S) : ℂ)⁻¹) =
          ((Real.sqrt (subsetWeight α S) : ℂ)⁻¹) := by
        rw [map_inv₀, Complex.conj_ofReal]
      rw [hconj]
      have hne : (Real.sqrt (subsetWeight α S) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne'
      have hmul : (Real.sqrt (subsetWeight α S) : ℂ) ^ 2 = (subsetWeight α S : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
      field_simp
      rw [← hmul]
    rw [inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)
  nlinarith [norm_nonneg (subsetState η α S)]

/-- `subsetState` vectors on disjoint eigenindex subsets are orthogonal. -/
theorem inner_subsetState_of_disjoint {ι V : Type*} [Fintype V]
    {η : ι → EuclideanSpace ℂ V} (hnorm : ∀ i, ‖η i‖ = 1)
    (horth : ∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0) {α : ι → ℝ} {S T : Finset ι}
    (hdisj : Disjoint S T) :
    ⟪subsetState η α S, subsetState η α T⟫_ℂ = 0 := by
  classical
  simp only [subsetState, inner_smul_left, inner_smul_right,
    inner_sum_smul_orthonormal hnorm horth, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
    subsetWeight, Finset.sum_empty, Complex.ofReal_zero, mul_zero]

/-- **Eq. (6) general form (`main.tex:283-285`)**: for `T ⊆ S` with positive weights,
`⟪subsetState η α S, subsetState η α T⟫ = √(W(T) / W(S))`. -/
theorem inner_subsetState_of_subset {ι V : Type*} [Fintype V]
    {η : ι → EuclideanSpace ℂ V} (hnorm : ∀ i, ‖η i‖ = 1)
    (horth : ∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0) {α : ι → ℝ} {S T : Finset ι}
    (hTS : T ⊆ S) (hS : 0 < subsetWeight α S) (hT : 0 < subsetWeight α T) :
    ⟪subsetState η α S, subsetState η α T⟫_ℂ =
      (Real.sqrt (subsetWeight α T / subsetWeight α S) : ℂ) := by
  classical
  simp only [subsetState, inner_smul_left, inner_smul_right,
    inner_sum_smul_orthonormal hnorm horth, Finset.inter_eq_right.mpr hTS]
  have hconj : starRingEnd ℂ ((Real.sqrt (subsetWeight α S) : ℂ)⁻¹) =
      ((Real.sqrt (subsetWeight α S) : ℂ)⁻¹) := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [hconj, Real.sqrt_div hT.le, Complex.ofReal_div]
  have hS_ne : (Real.sqrt (subsetWeight α S) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hS).ne'
  have hT_ne : (Real.sqrt (subsetWeight α T) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hT).ne'
  have hmul : (Real.sqrt (subsetWeight α T) : ℂ) ^ 2 = (subsetWeight α T : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hT.le]
  field_simp
  rw [← hmul]

/-- **Unnumbered decomposition (`main.tex:264`)**: decomposition of `subsetState η α (S₁ ∪ S₂)`
in the orthonormal pair `{subsetState η α S₁, subsetState η α S₂}`. -/
theorem subsetState_union_decomp {ι V : Type*} [DecidableEq ι]
    (η : ι → EuclideanSpace ℂ V) {α : ι → ℝ} {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (h1 : 0 < subsetWeight α S₁) (h2 : 0 < subsetWeight α S₂) :
    subsetState η α (S₁ ∪ S₂) =
      (Real.sqrt (subsetWeight α S₁ / subsetWeight α (S₁ ∪ S₂)) : ℂ) • subsetState η α S₁ +
      (Real.sqrt (subsetWeight α S₂ / subsetWeight α (S₁ ∪ S₂)) : ℂ) • subsetState η α S₂ := by
  have h12 : 0 < subsetWeight α (S₁ ∪ S₂) := by
    rw [subsetWeight_union hdisj]; linarith
  simp only [subsetState, Finset.sum_union hdisj, smul_add, smul_smul]
  congr 1
  · congr 1
    rw [Real.sqrt_div h1.le, Complex.ofReal_div]
    have hne : (Real.sqrt (subsetWeight α S₁) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1).ne'
    have hne' : (Real.sqrt (subsetWeight α (S₁ ∪ S₂)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h12).ne'
    field_simp
  · congr 1
    rw [Real.sqrt_div h2.le, Complex.ofReal_div]
    have hne : (Real.sqrt (subsetWeight α S₂) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2).ne'
    have hne' : (Real.sqrt (subsetWeight α (S₁ ∪ S₂)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h12).ne'
    field_simp

/-- **Eqs. (3)–(4) (`main.tex:257-273`)**: At `t_k = π / gcd(Λ_k)`, `walkOp M t_k` fixes
`|w_{k+1}⟩` and negates `|\overline{w}_{k+1}⟩`. -/
theorem toEuclideanLin_walkOp_wVec_succ {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} {lam : ι → ℤ} {η : ι → EuclideanSpace ℂ V}
    (heig : ∀ i, Matrix.toEuclideanLin M (η i) = (lam i : ℂ) • η i)
    (α : ι → ℝ) (k : ℕ) :
    let t : ℝ := Real.pi / (setGcd ((lambdaIdx lam k).image lam) : ℝ)
    Matrix.toEuclideanLin (walkOp M t) (wVec lam η α (k + 1)) = wVec lam η α (k + 1) ∧
    Matrix.toEuclideanLin (walkOp M t) (wBarVec lam η α (k + 1)) = -(wBarVec lam η α (k + 1)) := by
  intro t
  constructor
  · simp only [wVec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, subsetState,
      map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [toEuclideanLin_walkOp_of_eigenvector (heig i)]
    have hmem : i ∈ lambdaIdx lam k := lambdaIdx_succ_subset lam k hi
    have hdvd : ((2 * setGcd ((lambdaIdx lam k).image lam) : ℕ) : ℤ) ∣ lam i :=
      (Finset.mem_filter.mp hi).2
    have hexp : Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ)) = 1 :=
      (exp_neg_I_mul_div_setGcd_eq_one_iff lam k hmem).mpr hdvd
    rw [hexp, one_smul]
  · simp only [wBarVec, subsetState, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [toEuclideanLin_walkOp_of_eigenvector (heig i)]
    have hmem : i ∈ lambdaIdx lam k := lambdaBarIdx_succ_subset lam k hi
    have hndvd : ¬ ((2 * setGcd ((lambdaIdx lam k).image lam) : ℕ) : ℤ) ∣ lam i :=
      (Finset.mem_filter.mp hi).2
    have hexp : Complex.exp (-Complex.I * (t : ℂ) * (lam i : ℂ)) = -1 :=
      (exp_neg_I_mul_div_setGcd_eq_neg_one_iff lam k hmem).mpr hndvd
    rw [hexp, neg_one_smul]

/-- **Eq. (5) & unnumbered Eq. (`main.tex:276-281, 312`)**: Restricted to
`span{|w_{k+1}⟩, |\overline{w}_{k+1}⟩}`, `walkOp M (π / gcd(Λ_k))` acts as the Householder
reflection `2|w_{k+1}⟩⟨w_{k+1}| - I` on `|w_k⟩`. -/
theorem toEuclideanLin_walkOp_wVec_reflect {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} {lam : ι → ℤ} {η : ι → EuclideanSpace ℂ V}
    (hnorm : ∀ i, ‖η i‖ = 1) (horth : ∀ i j, i ≠ j → ⟪η i, η j⟫_ℂ = 0)
    (heig : ∀ i, Matrix.toEuclideanLin M (η i) = (lam i : ℂ) • η i)
    {α : ι → ℝ} (hsum : subsetWeight α Finset.univ = 1) (k : ℕ)
    (hw1 : 0 < subsetWeight α (lambdaIdx lam (k + 1)))
    (hw2 : 0 < subsetWeight α (lambdaBarIdx lam (k + 1))) :
    let t : ℝ := Real.pi / (setGcd ((lambdaIdx lam k).image lam) : ℝ)
    Matrix.toEuclideanLin (walkOp M t) (wVec lam η α k) =
      (2 * ⟪wVec lam η α (k + 1), wVec lam η α k⟫_ℂ) • wVec lam η α (k + 1) - wVec lam η α k := by
  classical
  intro t
  have hdisj := disjoint_lambdaIdx_lambdaBarIdx lam k
  have hunion := lambdaIdx_union_lambdaBarIdx lam k
  have hwk_pos : 0 < subsetWeight α (lambdaIdx lam k) := by
    rw [← hunion, subsetWeight_union hdisj]; linarith
  have hdecomp : wVec lam η α k =
      (Real.sqrt (subsetWeight α (lambdaIdx lam (k + 1)) /
        subsetWeight α (lambdaIdx lam k)) : ℂ) • wVec lam η α (k + 1) +
      (Real.sqrt (subsetWeight α (lambdaBarIdx lam (k + 1)) /
        subsetWeight α (lambdaIdx lam k)) : ℂ) • wBarVec lam η α (k + 1) := by
    rw [wVec_eq_subsetState lam η hsum k, wVec_eq_subsetState lam η hsum (k + 1), wBarVec, ← hunion]
    exact subsetState_union_decomp η hdisj hw1 hw2
  have hact := toEuclideanLin_walkOp_wVec_succ heig α k
  have hinner : ⟪wVec lam η α (k + 1), wVec lam η α k⟫_ℂ =
      (Real.sqrt (subsetWeight α (lambdaIdx lam (k + 1)) /
        subsetWeight α (lambdaIdx lam k)) : ℂ) := by
    rw [← inner_conj_symm, wVec_eq_subsetState lam η hsum k,
      wVec_eq_subsetState lam η hsum (k + 1),
      inner_subsetState_of_subset hnorm horth (lambdaIdx_succ_subset lam k) hwk_pos hw1,
      Complex.conj_ofReal]
  rw [hinner, hdecomp, map_add, map_smul, map_smul, hact.1, hact.2, smul_neg]
  ext u
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SpectralPartitionDef

/-! ### 3. Example 1 (Fig. 1, `main.tex:169-219`) -/

section Example1

/-- The six integer eigenvalues `(0, 1, 3, 6, 64, 64)` from Example 1 (`main.tex:173-176`). -/
def example1Lam : Fin 6 → ℤ := ![0, 1, 3, 6, 64, 64]

/-- **Example 1 (`main.tex:169-219`, Fig. 1)**: exact partition sets `Λ_0, ..., Λ_3`,
`\overline{Λ}_1, ..., \overline{Λ}_3`, and depth `d_M = 3`. -/
theorem example1_partition_and_depth :
    lambdaIdx example1Lam 0 = Finset.univ ∧
    lambdaBarIdx example1Lam 1 = {1, 2} ∧
    lambdaIdx example1Lam 1 = {0, 3, 4, 5} ∧
    lambdaBarIdx example1Lam 2 = {3} ∧
    lambdaIdx example1Lam 2 = {0, 4, 5} ∧
    lambdaBarIdx example1Lam 3 = {4, 5} ∧
    lambdaIdx example1Lam 3 = {0} ∧
    spectralDepth example1Lam = 3 := by
  have hg0 : setGcd ((lambdaIdx example1Lam 0).image example1Lam) = 1 := by
    rw [setGcd_eq, lambdaIdx_zero]; decide
  have h1 : lambdaIdx example1Lam 1 = {0, 3, 4, 5} := by
    rw [lambdaIdx_succ, hg0, lambdaIdx_zero]; decide
  have hb1 : lambdaBarIdx example1Lam 1 = {1, 2} := by
    rw [lambdaBarIdx_succ, hg0, lambdaIdx_zero]; decide
  have hg1 : setGcd ((lambdaIdx example1Lam 1).image example1Lam) = 2 := by
    rw [setGcd_eq, h1]; decide
  have h2 : lambdaIdx example1Lam 2 = {0, 4, 5} := by
    rw [lambdaIdx_succ, hg1, h1]; decide
  have hb2 : lambdaBarIdx example1Lam 2 = {3} := by
    rw [lambdaBarIdx_succ, hg1, h1]; decide
  have hg2 : setGcd ((lambdaIdx example1Lam 2).image example1Lam) = 64 := by
    rw [setGcd_eq, h2]; decide
  have h3 : lambdaIdx example1Lam 3 = {0} := by
    rw [lambdaIdx_succ, hg2, h2]; decide
  have hb3 : lambdaBarIdx example1Lam 3 = {4, 5} := by
    rw [lambdaBarIdx_succ, hg2, h2]; decide
  have hd : spectralDepth example1Lam = 3 := by
    rw [spectralDepth_eq_iff]
    refine ⟨fun i hi ↦ ?_, fun m hm ↦ ?_⟩
    · rw [h3, Finset.mem_singleton] at hi
      subst hi; rfl
    · interval_cases m
      · exact ⟨1, Finset.mem_univ 1, by decide⟩
      · exact ⟨3, by rw [h1]; decide, by decide⟩
      · exact ⟨4, by rw [h2]; decide, by decide⟩
  exact ⟨rfl, hb1, h1, hb2, h2, hb3, h3, hd⟩

/-- **Example 1 state formulas (Fig. 1, `main.tex:185-196`)**: explicit expressions for
`|w_3⟩` and `|\overline{w}_3⟩` matching the leaves of Fig. 1. -/
theorem example1_leaf_states {V : Type*} (η : Fin 6 → EuclideanSpace ℂ V) (α : Fin 6 → ℝ) :
    wVec example1Lam η α 3 = ((Real.sqrt (α 0 ^ 2))⁻¹ : ℂ) • ((α 0 : ℂ) • η 0) ∧
    wBarVec example1Lam η α 3 =
      ((Real.sqrt (α 4 ^ 2 + α 5 ^ 2))⁻¹ : ℂ) • ((α 4 : ℂ) • η 4 + (α 5 : ℂ) • η 5) := by
  obtain ⟨_, _, _, _, _, hb3, h3, _⟩ := example1_partition_and_depth
  constructor
  · simp [wVec, subsetState, subsetWeight, h3]
  · simp [wBarVec, subsetState, subsetWeight, hb3]

end Example1

/-! ### 4. Vertex-Transitive Laplacian Weights (`Eqs. (2), (6)`, unnumbered `main.tex:336`) -/

section VertexTransitiveWeights

/-- Graph isomorphisms preserve Laplacian spectral projection entries
(`P_μ(e u, e v) = P_μ(u, v)`). -/
theorem iso_lapSpectralProj_apply {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) (u v : V) :
    H.lapSpectralProj μ (e u) (e v) = G.lapSpectralProj μ u v := by
  have hlap : ∀ x y : V, H.lapMatrix ℝ (e x) (e y) = G.lapMatrix ℝ x y := by
    intro x y
    have hc := iso_lapMatrix_complex_apply e x y
    rw [← lapMatrix_real_map_ofReal H, ← lapMatrix_real_map_ofReal G, Matrix.map_apply,
      Matrix.map_apply] at hc
    exact Complex.ofReal_injective hc
  let reidx : EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun w ↦ x.ofLp (e.symm w))
      invFun := fun y ↦ WithLp.toLp 2 (fun x ↦ y.ofLp (e x))
      left_inv := fun x ↦ by ext a; simp
      right_inv := fun y ↦ by ext w; simp
      map_add' := fun _ _ ↦ by ext w; rfl
      map_smul' := fun _ _ ↦ by ext w; rfl
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 (fun w ↦ x.ofLp (e.symm w))‖ = ‖x‖
        have hsq : ‖WithLp.toLp 2 (fun w ↦ x.ofLp (e.symm w))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact e.symm.toEquiv.sum_comp (fun a : V ↦ ‖x.ofLp a‖ ^ 2)
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun w ↦ x.ofLp (e.symm w))), norm_nonneg x] }
  have hreidx_apply : ∀ (x : EuclideanSpace ℝ V) (w : W),
      (reidx x).ofLp w = x.ofLp (e.symm w) := fun _ _ ↦ rfl
  have hmem_iff : ∀ x : EuclideanSpace ℝ V,
      reidx x ∈ H.lapEuclideanEigenspace μ ↔ x ∈ G.lapEuclideanEigenspace μ := by
    intro x
    rw [H.mem_lapEuclideanEigenspace_iff, G.mem_lapEuclideanEigenspace_iff]
    constructor
    · intro h
      funext a
      have ha := congrFun h (e a)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hreidx_apply,
        e.symm_apply_apply] at ha ⊢
      rw [← e.toEquiv.sum_comp (fun w ↦ H.lapMatrix ℝ (e a) w * x.ofLp (e.symm w))] at ha
      have hsum : ∑ b : V, G.lapMatrix ℝ a b * x.ofLp b =
          ∑ b : V, H.lapMatrix ℝ (e a) (e.toEquiv b) * x.ofLp (e.symm (e.toEquiv b)) :=
        Finset.sum_congr rfl fun b _ ↦ by
          change G.lapMatrix ℝ a b * x.ofLp b = H.lapMatrix ℝ (e a) (e b) * x.ofLp (e.symm (e b))
          rw [hlap a b, e.symm_apply_apply]
      rwa [hsum]
    · intro h
      funext w
      have ha := congrFun h (e.symm w)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hreidx_apply] at ha ⊢
      rw [← e.toEquiv.sum_comp (fun y ↦ H.lapMatrix ℝ w y * x.ofLp (e.symm y))]
      have hsum : ∑ b : V, H.lapMatrix ℝ w (e.toEquiv b) * x.ofLp (e.symm (e.toEquiv b)) =
          ∑ b : V, G.lapMatrix ℝ (e.symm w) b * x.ofLp b :=
        Finset.sum_congr rfl fun b _ ↦ by
          change H.lapMatrix ℝ w (e b) * x.ofLp (e.symm (e b)) =
            G.lapMatrix ℝ (e.symm w) b * x.ofLp b
          have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
          conv_lhs => rw [hw, hlap (e.symm w) b, e.symm_apply_apply]
      rwa [hsum]
  have hproj_comm : ∀ x : EuclideanSpace ℝ V,
      (H.lapEuclideanEigenspace μ).starProjection (reidx x) =
        reidx ((G.lapEuclideanEigenspace μ).starProjection x) := by
    intro x
    set p₁ := (H.lapEuclideanEigenspace μ).starProjection (reidx x)
    set p₂ := reidx ((G.lapEuclideanEigenspace μ).starProjection x)
    have hp₁_mem : p₁ ∈ H.lapEuclideanEigenspace μ :=
      (H.lapEuclideanEigenspace μ).starProjection_apply_mem (reidx x)
    have hp₂_mem : p₂ ∈ H.lapEuclideanEigenspace μ :=
      (hmem_iff _).mpr ((G.lapEuclideanEigenspace μ).starProjection_apply_mem x)
    have hp₁_ort : reidx x - p₁ ∈ (H.lapEuclideanEigenspace μ)ᗮ :=
      (H.lapEuclideanEigenspace μ).sub_starProjection_mem_orthogonal (reidx x)
    have hp₂_ort : reidx x - p₂ ∈ (H.lapEuclideanEigenspace μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [← reidx.apply_symm_apply y, ← map_sub, reidx.inner_map_map]
      have hy' : reidx.symm y ∈ G.lapEuclideanEigenspace μ := by
        rw [← hmem_iff, reidx.apply_symm_apply]
        exact hy
      exact (Submodule.mem_orthogonal _ _).mp
        ((G.lapEuclideanEigenspace μ).sub_starProjection_mem_orthogonal x) _ hy'
    have hdiff_mem : p₁ - p₂ ∈ H.lapEuclideanEigenspace μ := Submodule.sub_mem _ hp₁_mem hp₂_mem
    have hdiff_ort : p₁ - p₂ ∈ (H.lapEuclideanEigenspace μ)ᗮ := by
      have heq : p₁ - p₂ = (reidx x - p₂) - (reidx x - p₁) := by abel
      rw [heq]
      exact Submodule.sub_mem _ hp₂_ort hp₁_ort
    have hzero : inner ℝ (p₁ - p₂) (p₁ - p₂) = 0 :=
      (Submodule.mem_orthogonal _ _).mp hdiff_ort _ hdiff_mem
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hsingle : reidx (WithLp.toLp 2 (Pi.single v (1 : ℝ))) =
      WithLp.toLp 2 (Pi.single (e v) (1 : ℝ)) := by
    ext w
    simp only [hreidx_apply, Pi.single_apply, e.symm_apply_eq]
  rw [H.lapSpectralProj_apply, G.lapSpectralProj_apply, ← hsingle, hproj_comm]
  exact congrArg (fun a ↦ ((G.lapEuclideanEigenspace μ).starProjection
    (WithLp.toLp 2 (Pi.single v 1))).ofLp a) (e.symm_apply_apply u)

/-- Helper: orthogonal projection onto `E_μ` kills any eigenvector of a distinct eigenvalue. -/
private lemma starProjection_lapEuclideanEigenspace_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ ν : ℝ} (hne : ν ≠ μ)
    {x : EuclideanSpace ℝ V} (hx : x ∈ G.lapEuclideanEigenspace ν) :
    (G.lapEuclideanEigenspace μ).starProjection x = 0 := by
  have hproj_ν : (G.lapEuclideanEigenspace ν).starProjection x = x :=
    (G.lapEuclideanEigenspace ν).starProjection_eq_self_iff.mpr hx
  have hmul := G.lapSpectralProj_mul_lapSpectralProj_of_ne (Ne.symm hne)
  have hvec : WithLp.toLp 2 (G.lapSpectralProj μ *ᵥ (G.lapSpectralProj ν *ᵥ x.ofLp)) = 0 := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]; rfl
  rw [G.toLp_lapSpectralProj_mulVec, G.toLp_lapSpectralProj_mulVec] at hvec
  have hx' : WithLp.toLp 2 x.ofLp = x := rfl
  rwa [hx', hproj_ν] at hvec

/-- Trace of `G.lapSpectralProj μ` equals `Module.finrank ℝ (G.lapEuclideanEigenspace μ)`. -/
theorem trace_lapSpectralProj_eq_finrank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    Matrix.trace (G.lapSpectralProj μ) = (Module.finrank ℝ (G.lapEuclideanEigenspace μ) : ℝ) := by
  let hL := G.isHermitian_lapMatrix ℝ
  let B := hL.eigenvectorBasis
  have hdiag : ∀ i : V,
      inner ℝ (B i) (Matrix.toEuclideanLin (G.lapSpectralProj μ) (B i)) =
        if hL.eigenvalues i = μ then 1 else 0 := by
    intro i
    rw [G.toEuclideanLin_lapSpectralProj]
    simp only [ContinuousLinearMap.coe_coe]
    by_cases hμ : hL.eigenvalues i = μ
    · simp only [hμ, ↓reduceIte]
      have hmem : B i ∈ G.lapEuclideanEigenspace μ := by
        rw [G.mem_lapEuclideanEigenspace_iff, ← hμ]
        exact hL.mulVec_eigenvectorBasis i
      rw [(G.lapEuclideanEigenspace μ).starProjection_eq_self_iff.mpr hmem,
        real_inner_self_eq_norm_sq, B.orthonormal.1 i, one_pow]
    · simp only [hμ, ↓reduceIte]
      have hmem : B i ∈ G.lapEuclideanEigenspace (hL.eigenvalues i) := by
        rw [G.mem_lapEuclideanEigenspace_iff]
        exact hL.mulVec_eigenvectorBasis i
      rw [starProjection_lapEuclideanEigenspace_of_ne G hμ hmem, inner_zero_right]
  have htrace_basis : Matrix.trace (G.lapSpectralProj μ) =
      ∑ i : V, inner ℝ (B i) (Matrix.toEuclideanLin (G.lapSpectralProj μ) (B i)) := by
    have htr := LinearMap.trace_eq_matrix_trace ℝ B.toBasis
      (Matrix.toEuclideanLin (G.lapSpectralProj μ))
    have hstd : LinearMap.trace ℝ (EuclideanSpace ℝ V)
        (Matrix.toEuclideanLin (G.lapSpectralProj μ)) = Matrix.trace (G.lapSpectralProj μ) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun V ℝ).toBasis]
      congr 1
      ext u v
      simp only [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, G.toEuclideanLin_lapSpectralProj,
        ContinuousLinearMap.coe_coe]
      rw [G.lapSpectralProj_apply]
      rfl
    rw [← hstd, htr, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [htrace_basis]
  simp_rw [hdiag, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : V ↦ hL.eigenvalues i = μ).card =
      Module.finrank ℝ (G.lapEuclideanEigenspace μ) := by
    rw [G.finrank_lapEuclideanEigenspace_eq_count_roots, hL.roots_charpoly_eq_eigenvalues,
      Multiset.count_map]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  rw [hcard]

/-- On any vertex-transitive graph `G`, every diagonal entry of `G.lapSpectralProj μ` equals
`finrank(E_μ) / |V|`. -/
theorem IsVertexTransitive.lapSpectralProj_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive)
    (μ : ℝ) (u : V) :
    G.lapSpectralProj μ u u =
      (Module.finrank ℝ (G.lapEuclideanEigenspace μ) : ℝ) / (Fintype.card V : ℝ) := by
  have hconst : ∀ v : V, G.lapSpectralProj μ v v = G.lapSpectralProj μ u u := by
    intro v
    obtain ⟨φ, hφ⟩ := hvt u v
    rw [← hφ, iso_lapSpectralProj_apply φ μ u u]
  have hsum : (Fintype.card V : ℝ) * G.lapSpectralProj μ u u =
      (Module.finrank ℝ (G.lapEuclideanEigenspace μ) : ℝ) := by
    rw [← trace_lapSpectralProj_eq_finrank G μ, Matrix.trace]
    calc (Fintype.card V : ℝ) * G.lapSpectralProj μ u u
        = ∑ _v : V, G.lapSpectralProj μ u u := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ v : V, G.lapSpectralProj μ v v := Finset.sum_congr rfl fun v _ ↦ (hconst v).symm
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (eq_div_iff hcard_ne).mpr (by linarith)

/-- Diagonal entry of `G.lapSpectralProj μ` equals the sum of squared eigenbasis amplitudes over
indices with eigenvalue `μ`. -/
theorem lapSpectralProj_diag_eq_sum_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (m : V) :
    let hL := G.isHermitian_lapMatrix ℝ
    G.lapSpectralProj μ m m =
      ∑ i ∈ Finset.univ.filter (fun i : V ↦ hL.eigenvalues i = μ),
        ((hL.eigenvectorBasis i).ofLp m) ^ 2 := by
  intro hL
  let B := hL.eigenvectorBasis
  let em : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single m (1 : ℝ))
  have hem_decomp : em = ∑ i : V, ((B i).ofLp m) • B i := by
    have h := (B.sum_repr' em).symm
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    simp [em, PiLp.inner_apply]
  have hproj_B : ∀ i : V,
      (G.lapEuclideanEigenspace μ).starProjection (B i) =
        if hL.eigenvalues i = μ then B i else 0 := by
    intro i
    by_cases hμ : hL.eigenvalues i = μ
    · simp only [hμ, ↓reduceIte]
      exact (G.lapEuclideanEigenspace μ).starProjection_eq_self_iff.mpr
        ((G.mem_lapEuclideanEigenspace_iff μ (B i)).mpr (hμ ▸ hL.mulVec_eigenvectorBasis i))
    · simp only [hμ, ↓reduceIte]
      have hmem : B i ∈ G.lapEuclideanEigenspace (hL.eigenvalues i) :=
        (G.mem_lapEuclideanEigenspace_iff _ _).mpr (hL.mulVec_eigenvectorBasis i)
      exact starProjection_lapEuclideanEigenspace_of_ne G hμ hmem
  rw [G.lapSpectralProj_apply]
  change ((G.lapEuclideanEigenspace μ).starProjection em).ofLp m = _
  conv_lhs => rw [hem_decomp]
  rw [map_sum]
  simp only [map_smul, hproj_B, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ i : V,
      (((B i).ofLp m) • (if hL.eigenvalues i = μ then B i else 0)).ofLp m =
        if hL.eigenvalues i = μ then ((hL.eigenvectorBasis i).ofLp m) ^ 2 else 0 := by
    intro i
    by_cases hμ : hL.eigenvalues i = μ
    · simp [hμ, B, sq]
    · simp [hμ]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_filter]

/-- **Eq. (2) (`main.tex:227-232`)**: For any eigenvalue-invariant index subset `S` on a
vertex-transitive graph with integer Laplacian eigenvalues `lam`, the squared-amplitude weight
equals `|S| / N` (independent of the marked vertex `m`). -/
theorem IsVertexTransitive.subsetWeight_eq_card_div {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) {S : Finset V} (hS : ∀ i j, lam i = lam j → (i ∈ S ↔ j ∈ S)) :
    subsetWeight (fun i ↦ ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis i).ofLp m) S =
      (S.card : ℝ) / (Fintype.card V : ℝ) := by
  let hL := G.isHermitian_lapMatrix ℝ
  let α : V → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
  have hfiber : ∀ z ∈ S.image lam,
      Finset.univ.filter (fun i : V ↦ hL.eigenvalues i = (z : ℝ)) =
        S.filter (fun i : V ↦ lam i = z) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨j, hjS, rfl⟩ := hz
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlam, Int.cast_inj]
    exact ⟨fun hij ↦ ⟨(hS i j hij).mpr hjS, hij⟩, fun h ↦ h.2⟩
  have hcard_fiber : ∀ z ∈ S.image lam,
      (Module.finrank ℝ (G.lapEuclideanEigenspace (z : ℝ)) : ℝ) =
        ((S.filter fun i ↦ lam i = z).card : ℝ) := by
    intro z hz
    rw [G.finrank_lapEuclideanEigenspace_eq_count_roots, hL.roots_charpoly_eq_eigenvalues,
      Multiset.count_map]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
    have h1 : (Multiset.filter (fun i : V ↦ (z : ℝ) = hL.eigenvalues i) Finset.univ.val).card =
        (Finset.univ.filter fun i : V ↦ hL.eigenvalues i = (z : ℝ)).card := by
      simp only [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
    rw [h1, hfiber z hz]
  have hsum_w : subsetWeight α S = ∑ z ∈ S.image lam, G.lapSpectralProj (z : ℝ) m m := by
    rw [subsetWeight, ← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem lam hi)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [lapSpectralProj_diag_eq_sum_sq G (z : ℝ) m, hfiber z hz]
  rw [hsum_w]
  calc ∑ z ∈ S.image lam, G.lapSpectralProj (z : ℝ) m m
      = ∑ z ∈ S.image lam,
          (Module.finrank ℝ (G.lapEuclideanEigenspace (z : ℝ)) : ℝ) / (Fintype.card V : ℝ) :=
        Finset.sum_congr rfl fun z _ ↦ IsVertexTransitive.lapSpectralProj_diag_eq hvt (z : ℝ) m
    _ = (∑ z ∈ S.image lam, ((S.filter fun i ↦ lam i = z).card : ℝ)) / (Fintype.card V : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z hz ↦ by rw [hcard_fiber z hz]
    _ = (S.card : ℝ) / (Fintype.card V : ℝ) := by
        congr 1
        norm_cast
        exact Finset.sum_card_fiberwise_eq_card_filter S (S.image lam) lam
          |>.trans (by rw [Finset.filter_true_of_mem fun i hi ↦ Finset.mem_image_of_mem lam hi])

/-- **Eq. (2) for `Λ_k` (`main.tex:229`)**: `∑_{i ∈ Λ_k} α_i² = |Λ_k| / N`. -/
theorem vertexTransitive_subsetWeight_lambdaIdx {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) (k : ℕ) :
    subsetWeight (fun i ↦ ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis i).ofLp m)
        (lambdaIdx lam k) =
      ((lambdaIdx lam k).card : ℝ) / (Fintype.card V : ℝ) :=
  IsVertexTransitive.subsetWeight_eq_card_div hvt hlam m fun _ _ h ↦ mem_lambdaIdx_iff_of_eq lam h k

/-- **Eq. (2) for `\overline{Λ}_k` (`main.tex:230`)**:
`∑_{i ∈ \overline{Λ}_k} α_i² = |\overline{Λ}_k| / N`. -/
theorem vertexTransitive_subsetWeight_lambdaBarIdx {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) (k : ℕ) :
    subsetWeight (fun i ↦ ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis i).ofLp m)
        (lambdaBarIdx lam k) =
      ((lambdaBarIdx lam k).card : ℝ) / (Fintype.card V : ℝ) :=
  IsVertexTransitive.subsetWeight_eq_card_div hvt hlam m
    fun _ _ h ↦ mem_lambdaBarIdx_iff_of_eq lam h k

/-- **Eq. (6) (`main.tex:283-285`)**: On a connected vertex-transitive graph with integer Laplacian
eigenvalues, `⟪w_k, w_{k+1}⟫ = √(|Λ_{k+1}| / |Λ_k|)` (independent of `m`). -/
theorem vertexTransitive_inner_wVec_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) (k : ℕ) :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
    let α : V → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
    ⟪wVec lam η α k, wVec lam η α (k + 1)⟫_ℂ =
      (Real.sqrt (((lambdaIdx lam (k + 1)).card : ℝ) / ((lambdaIdx lam k).card : ℝ)) : ℂ) := by
  intro hL η α
  have : Nonempty V := hconn.nonempty
  obtain ⟨hnorm, horth, _, _, _⟩ := lemma2_ii_real_eigenbasis G
  have h0_exists : ∃ i : V, lam i = 0 := by
    have hmem : (0 : ℝ) ∈ G.lapSpectrumFinset := G.zero_mem_lapSpectrumFinset
    rw [G.mem_lapSpectrumFinset_iff_roots, hL.roots_charpoly_eq_eigenvalues,
      Multiset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, by exact_mod_cast (hlam i).symm.trans hi⟩
  have hsum1 : subsetWeight α Finset.univ = 1 := by
    have h := vertexTransitive_subsetWeight_lambdaIdx hvt hlam m 0
    rw [lambdaIdx_zero, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h
    exact h
  have hcard_pos : ∀ j, (0 : ℝ) < ((lambdaIdx lam j).card : ℝ) := fun j ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr (lambdaIdx_nonempty_of_exists_zero lam h0_exists j))
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_k : 0 < subsetWeight α (lambdaIdx lam k) := by
    rw [vertexTransitive_subsetWeight_lambdaIdx hvt hlam m k]
    exact div_pos (hcard_pos k) hN_pos
  have hw_k1 : 0 < subsetWeight α (lambdaIdx lam (k + 1)) := by
    rw [vertexTransitive_subsetWeight_lambdaIdx hvt hlam m (k + 1)]
    exact div_pos (hcard_pos (k + 1)) hN_pos
  rw [wVec_eq_subsetState lam η hsum1 k, wVec_eq_subsetState lam η hsum1 (k + 1),
    inner_subsetState_of_subset hnorm horth (lambdaIdx_succ_subset lam k) hw_k hw_k1,
    vertexTransitive_subsetWeight_lambdaIdx hvt hlam m k,
    vertexTransitive_subsetWeight_lambdaIdx hvt hlam m (k + 1),
    div_div_div_cancel_right₀ hN_pos.ne']

/-- **Unnumbered Eq. (`main.tex:336-343`)**: On a connected graph with integer Laplacian
eigenvalues, `|w_{d_L}⟩ = ± |s⟩`. -/
theorem connected_wVec_spectralDepth_eq_uniformState {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    (m : V) :
    let hL := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
    let α : V → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      wVec lam η α (spectralDepth lam) = (sgn : ℂ) • uniformState V := by
  intro hL η α
  have : Nonempty V := hconn.nonempty
  obtain ⟨hcount, _, hspan⟩ := lemma2_i_simple_zero_eigenvalue hconn
  have hcard1 : (Finset.univ.filter fun i : V ↦ lam i = 0).card = 1 := by
    have h1 : (Finset.univ.filter fun i : V ↦ hL.eigenvalues i = 0).card = 1 := by
      rw [hL.roots_charpoly_eq_eigenvalues, Multiset.count_map] at hcount
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hcount
      have heq : (Multiset.filter (fun i : V ↦ (0 : ℝ) = hL.eigenvalues i) Finset.univ.val).card =
          (Finset.univ.filter fun i : V ↦ hL.eigenvalues i = 0).card := by
        simp only [Finset.card_def, Finset.filter_val]
        exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
      omega
    convert h1 using 2
    ext i
    simp [hlam i]
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hi₀_zero : lam i₀ = 0 := by
    have hmem : i₀ ∈ Finset.univ.filter fun i : V ↦ lam i = 0 := by rw [hi₀_eq]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hB_mem : hL.eigenvectorBasis i₀ ∈ G.lapEuclideanEigenspace 0 := by
    rw [G.mem_lapEuclideanEigenspace_iff, zero_smul]
    have h := hL.mulVec_eigenvectorBasis i₀
    rw [hlam i₀, hi₀_zero, Int.cast_zero, zero_smul] at h
    exact h
  rw [hspan, Submodule.mem_span_singleton] at hB_mem
  obtain ⟨c, hc⟩ := hB_mem
  have hc_norm : |c| = (Real.sqrt (Fintype.card V : ℝ))⁻¹ := by
    have h1 : ‖hL.eigenvectorBasis i₀‖ = 1 := hL.eigenvectorBasis.orthonormal.1 i₀
    rw [← hc, norm_smul, Real.norm_eq_abs] at h1
    have hone : ‖WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))‖ = Real.sqrt (Fintype.card V : ℝ) := by
      have hsq : ‖WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))‖ ^ 2 = (Fintype.card V : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hone] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hα_i₀ : α i₀ = c := by
    simp only [α, ← hc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hc_norm
    exact (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).ne hc_norm
  have hη_i₀ : η i₀ = (c * Real.sqrt (Fintype.card V : ℝ) : ℂ) • uniformState V := by
    ext u
    simp only [η, realToComplexVec_apply, ← hc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      uniformState_apply, mul_one]
    have hsq_ne : (Real.sqrt (Fintype.card V : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    field_simp
  have hsum1 : subsetWeight α Finset.univ = 1 := by
    have hnorm_ket : ‖ket m‖ = 1 := norm_ket m
    obtain ⟨hnorm, horth, _, _, _⟩ := lemma2_ii_real_eigenbasis G
    have hk := ket_eq_sum_real_eigenbasis G m
    have h1 : ⟪ket m, ket m⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm_ket]; norm_num
    rw [hk, inner_sum_smul_orthonormal hnorm horth, Finset.inter_self] at h1
    exact Complex.ofReal_injective h1
  have hlamd : lambdaIdx lam (spectralDepth lam) = {i₀} := by
    rw [lambdaIdx_spectralDepth_eq_filter_zero, hi₀_eq]
  rw [wVec_eq_subsetState lam η hsum1 (spectralDepth lam), hlamd]
  simp only [subsetState, subsetWeight, Finset.sum_singleton, hα_i₀, hη_i₀, smul_smul,
    Real.sqrt_sq_eq_abs]
  refine ⟨1, Or.inl rfl, ?_⟩
  have hcoeff : ((|c| : ℝ) : ℂ)⁻¹ * (c : ℂ) * ((c : ℂ) * (Real.sqrt (Fintype.card V : ℝ) : ℂ)) =
      1 := by
    have hc_sq : (c : ℂ) * (c : ℂ) = ((|c| : ℝ) : ℂ) * ((|c| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, sq_abs]
    have habs_ne : ((|c| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hc_ne).ne'
    have hprod : ((|c| : ℝ) : ℂ) * (Real.sqrt (Fintype.card V : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hc_norm,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne',
        Complex.ofReal_one]
    calc ((|c| : ℝ) : ℂ)⁻¹ * (c : ℂ) * ((c : ℂ) * (Real.sqrt (Fintype.card V : ℝ) : ℂ))
        = ((|c| : ℝ) : ℂ)⁻¹ * ((c : ℂ) * (c : ℂ)) * (Real.sqrt (Fintype.card V : ℝ) : ℂ) := by
            ring
      _ = ((|c| : ℝ) : ℂ)⁻¹ * (((|c| : ℝ) : ℂ) * ((|c| : ℝ) : ℂ)) *
            (Real.sqrt (Fintype.card V : ℝ) : ℂ) := by rw [hc_sq]
      _ = ((|c| : ℝ) : ℂ) * (Real.sqrt (Fintype.card V : ℝ) : ℂ) := by field_simp
      _ = 1 := hprod
  rw [← mul_assoc, hcoeff, Complex.ofReal_one]

end VertexTransitiveWeights

end Papers.arxiv_2307_16133
