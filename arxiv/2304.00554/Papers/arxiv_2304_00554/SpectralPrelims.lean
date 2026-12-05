module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00554.Defs
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Preliminaries for $A_\alpha$-Eigenvalues and $A_\alpha$-Energy

Formalizes the spectral and matrix lemmas and propositions from Section 2 of Konch–Bharali–Pirzada
(`arXiv:2304.00554`), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `lemma_1_convexAdjCharpoly_top`, `lemma_1_convexAdjSpectrum_top`,
  `lemma_1_sortedConvexAdjEigenvalue_top`: $A_\alpha$-spectrum of the complete graph $K_n$.
* `lemma_2_sum_eigenvalues`, `lemma_2_sum_deviation_eq_zero`, `lemma_2_sum_sq_eigenvalues`,
  `lemma_2_sum_sq_deviation`, `convexAdjEnergyVar_eq_alpha_sq_degVar_add`,
  `convexAdjEnergyVar_nonneg`, `convexAdjEnergyVar_pos`: trace and second-moment identities.
* `lemma_3_oboudi_ineq`, `lemma_3_oboudi_eq_iff`: Oboudi's sum-of-squares inequality (generalized
  without requiring nonnegativity of terms).
* `lemma_4_maxEigenvalue_ge`, `lemma_4_maxEigenvalue_eq_iff_isRegular`: spectral radius lower
  bound $p_1 \ge 2m/n$.
* `lemma_5_symm_maxEigenvalue_le`, `lemma_5_symm_maxEigenvalue_eq_iff`,
  `lemma_5_symm_abs_eigenvalue_sub_trace_div_le`: symmetric Chen–Wang spectral bound (see
  `README.md#formalization-notes` for non-symmetric counterexamples) and deviation bound for all
  eigenvalues.
* `proposition_1_eigenvalueMultiplicity_maxEigenvalue`,
  `proposition_1_sortedConvexAdjEigenvalue_lt_zero`, `proposition_2_pos_of_nonneg_eigenvector`,
  `proposition_2_eigenvector_unique_up_to_scaling`, `proposition_2_posSemidef_convexAdjMatrix`:
  Perron–Frobenius simplicity, uniqueness, and PSD threshold $\alpha \ge 1/2$.
* `theorem_1_1_cauchy_interlacing_le`, `theorem_1_1_cauchy_interlacing_ge`: Cauchy interlacing.
* `lemma_bapat_srg_matrix_sq`: Bapat's SRG adjacency-square identity.

## Source correspondence (`main.tex`, `arXiv:2304.00554`)

* `\label{lemma 1}` (`L70-72`): `lemma_1_*`.
* `\label{lemma 2}` (`L73-81`): `lemma_2_*` (without unused connectedness hypothesis).
* `\label{Lemma 3}` (`L82-84`): `lemma_3_oboudi_*` (without unused nonnegativity hypothesis).
* `\label{Lemma 4}` (`L85-87`): `lemma_4_*`.
* `\label{lemma 5}` (`L88-93`): `lemma_5_symm_*` (repaired to symmetric matrices).
* `\label{proposition1}` (`L97-99`): `proposition_1_*` (explicit `0 ≤ α < 1`).
* first `\label{proposition2}` (`L100-102`): `proposition_2_{pos_of_nonneg,eigenvector_unique}*`.
* second `\label{proposition2}` (`L103-105`): `proposition_2_posSemidef_convexAdjMatrix`.
* `\label{theorem 1.1}` (`L106-108`): `theorem_1_1_cauchy_interlacing_{le,ge}`.
* unnumbered Bapat Lemma (`L123-126`): `lemma_bapat_srg_matrix_sq`.
-/

public section

open scoped Matrix Polynomial Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Spectrum of the Complete Graph -/

section Lemma1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a nonempty vertex type of size $n$, the characteristic polynomial of $A_\alpha(K_V)$ is
$(x - (n - 1))(x - (\alpha n - 1))^{n - 1}$. -/
theorem lemma_1_convexAdjCharpoly_top [Nonempty V] (α : ℝ) :
    (⊤ : SimpleGraph V).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 1)) ^
          (Fintype.card V - 1) := by
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  let e := Fintype.equivFin V
  have hmat : ((⊤ : SimpleGraph V).convexAdjMatrix α).reindex e e =
      (α * ((n - 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 - α) • Matrix.onesSubOne (Fin n) ℝ := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [IsRegularOfDegree.top.degree_eq (e.symm i), n]
    · simp [e.symm.injective.ne hij, hij]
  have hlin : ((α * ((n - 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 - α) • Matrix.onesSubOne (Fin n) ℝ).mulVecLin =
      ((1 - α) • Matrix.onesSubOne (Fin n) ℝ).mulVecLin +
        (α * ((n - 1 : ℕ) : ℝ)) • (1 : Module.End ℝ (Fin n → ℝ)) := by
    ext x v; simp [add_comm]
  rw [convexAdjCharpoly_def, ← Matrix.charpoly_reindex e _, hmat, ← Matrix.charpoly_mulVecLin,
    hlin, LinearMap.charpoly_add_smul, Matrix.charpoly_mulVecLin,
    Matrix.charpoly_smul_onesSubOne hn (1 - α), Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_comp]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  congr 1
  · rw [show Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ)) -
        Polynomial.C (((n - 1 : ℕ) : ℝ) * (1 - α)) =
        Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (1 - α)) by
      rw [map_add]; ring]
    congr 2; rw [hcast]; ring
  · congr 1
    have hC := map_sub (Polynomial.C (R := ℝ)) (α * ((n - 1 : ℕ) : ℝ)) (1 - α)
    rw [show Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ)) + Polynomial.C (1 - α) =
        Polynomial.X - Polynomial.C (α * ((n - 1 : ℕ) : ℝ) - (1 - α)) by rw [hC]; ring]
    congr 2; rw [hcast]; ring

/-- The $A_\alpha$-spectrum multiset of $K_V$ is $\{ (n - 1), [\alpha n - 1]^{n - 1} \}$. -/
theorem lemma_1_convexAdjSpectrum_top [Nonempty V] (α : ℝ) :
    (⊤ : SimpleGraph V).convexAdjSpectrum α =
      {(Fintype.card V : ℝ) - 1} +
        Multiset.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 1) := by
  have h1 := Polynomial.X_sub_C_ne_zero ((Fintype.card V : ℝ) - 1)
  have h2 : (Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 1)) ^
      (Fintype.card V - 1) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [convexAdjSpectrum_def, lemma_1_convexAdjCharpoly_top α,
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Sorted $A_\alpha$-eigenvalues of $K_V$ for $\alpha \le 1$:
$p_1 = n - 1$ and $p_k = \alpha n - 1$ for $2 \le k \le n$. -/
theorem lemma_1_sortedConvexAdjEigenvalue_top [Nonempty V] {α : ℝ} (hα : α ≤ 1) :
    (⊤ : SimpleGraph V).sortedConvexAdjEigenvalue α =
      fun i : Fin (Fintype.card V) ↦
        if i.1 = 0 then (Fintype.card V : ℝ) - 1 else α * (Fintype.card V : ℝ) - 1 := by
  have hle : α * (Fintype.card V : ℝ) - 1 ≤ (Fintype.card V : ℝ) - 1 := by
    have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine sortedConvexAdjEigenvalue_eq_of_antitone (⊤ : SimpleGraph V) α
    (fun i j hij ↦ by split_ifs <;> first | exact le_rfl | exact hle | omega) ?_
  let z0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
      z0 ::ₘ (Finset.univ.erase z0).val := by
    have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ z0)).symm
    rwa [Finset.insert_val_of_notMem (Finset.notMem_erase z0 Finset.univ)] at h1
  rw [lemma_1_convexAdjSpectrum_top α, hval, Multiset.map_cons,
    show (if z0.1 = 0 then (Fintype.card V : ℝ) - 1 else α * (Fintype.card V : ℝ) - 1) =
      (Fintype.card V : ℝ) - 1 by simp [z0],
    Multiset.map_congr rfl (g := fun _ ↦ α * (Fintype.card V : ℝ) - 1) fun x hx ↦ by
      have : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_def.mpr hx)).1 (Fin.ext h)
      simp [this],
    Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ z0),
    Finset.card_univ, Fintype.card_fin, Multiset.singleton_add]

end Lemma1

/-! ### 2. Trace and Second-Moment Identities -/

section Lemma2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Trace identity $\sum_{i=1}^n p_i = 2 \alpha m$ for any finite simple graph. -/
theorem lemma_2_sum_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i = 2 * α * (#G.edgeFinset : ℝ) := by
  have htr := (G.isHermitian_convexAdjMatrix α).sum_eigenvalues₀_eq_re_trace
  rw [← sortedConvexAdjEigenvalue_def] at htr
  rw [htr, RCLike.re_to_real, Matrix.trace]
  simp only [Matrix.diag_apply, convexAdjMatrix_apply_self, ← Finset.mul_sum]
  have hdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
  rw [hdeg]; ring

/-- Centered eigenvalue deviations sum to zero on any nonempty graph: $\sum_{i=1}^n \eta_i = 0$.
-/
theorem lemma_2_sum_deviation_eq_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    ∑ i : Fin (Fintype.card V), convexAdjDeviation G α i = 0 := by
  simp_rw [convexAdjDeviation_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    lemma_2_sum_eigenvalues, convexAdjMean_def]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; ring

/-- Second-moment identity $\sum_{i=1}^n p_i^2 = \alpha^2 M_1(G) + (1 - \alpha)^2 2m$. -/
theorem lemma_2_sum_sq_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i ^ 2 =
      α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) := by
  have hH := G.isHermitian_convexAdjMatrix α
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hpow : ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i ^ 2 =
      ((G.convexAdjMatrix α) ^ 2).trace := by
    rw [hH.trace_pow_eq_sum_eigenvalues_pow 2]
    refine Fintype.sum_equiv e (fun i ↦ G.sortedConvexAdjEigenvalue α i ^ 2)
      (fun j ↦ (hH.eigenvalues j : ℝ) ^ 2) fun i ↦ ?_
    simp [sortedConvexAdjEigenvalue_def, Matrix.IsHermitian.eigenvalues, e]
  rw [hpow, sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hsplit : ∀ u : V, ∑ v : V, G.convexAdjMatrix α u v * G.convexAdjMatrix α v u =
      (α * (G.degree u : ℝ)) ^ 2 +
        ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then (1 - α) ^ 2 else 0) := fun u ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), convexAdjMatrix_apply_self, sq]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    rw [convexAdjMatrix_apply_ne G α hvu.symm, convexAdjMatrix_apply_ne G α hvu]
    by_cases hadj : G.Adj u v
    · simp [hadj, G.adj_comm v u, sq]
    · simp [hadj, G.adj_comm v u]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hoff : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then (1 - α) ^ 2 else 0) =
      (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) := by
    have hrow : ∀ u : V, ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then (1 - α) ^ 2 else 0) =
        (1 - α) ^ 2 * (G.degree u : ℝ) := fun u ↦ by
      have hsub : Finset.univ.filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
        ext v; simp [mem_neighborFinset]
      have hcond : ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then (1 - α) ^ 2 else 0) =
          ∑ v : V, (if G.Adj u v then (1 - α) ^ 2 else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        simp
      rw [hcond, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hsub,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
    simp_rw [hrow, ← Finset.mul_sum]
    have hdeg : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    rw [hdeg]
  rw [hoff]
  have hsq : ∑ u : V, (α * (G.degree u : ℝ)) ^ 2 = α ^ 2 * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsq, ← G.firstZagrebIndex_eq_sum_degree_sq]

/-- Variance identity $\sum_{i=1}^n \eta_i^2 = y = \alpha^2 M_1(G) + (1 - \alpha)^2 2m -
\frac{4\alpha^2 m^2}{n}$. -/
theorem lemma_2_sum_sq_deviation [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    ∑ i : Fin (Fintype.card V), convexAdjDeviation G α i ^ 2 = convexAdjEnergyVar G α := by
  simp_rw [convexAdjDeviation_def, sub_sq]
  have hmul : ∑ i : Fin (Fintype.card V),
      2 * G.sortedConvexAdjEigenvalue α i * convexAdjMean G α =
      2 * convexAdjMean G α *
        ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, lemma_2_sum_sq_eigenvalues,
    hmul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    lemma_2_sum_eigenvalues, convexAdjMean_def, convexAdjEnergyVar_def]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; ring

end Lemma2

section Lemma2NoDecEq

variable {V : Type*} [Fintype V]

/-- Variance identity $y = \alpha^2 n \mathrm{Var}(G) + (1 - \alpha)^2 2m$. -/
theorem convexAdjEnergyVar_eq_alpha_sq_degVar_add [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergyVar G α =
      α ^ 2 * ((Fintype.card V : ℝ) * G.degreeVariance) +
        (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) := by
  rw [convexAdjEnergyVar_def, G.card_mul_degreeVariance_eq_firstZagrebIndex_sub,
    averageDegree_def]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; ring

/-- Nonnegativity of `convexAdjEnergyVar G α` on nonempty graphs. -/
theorem convexAdjEnergyVar_nonneg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ convexAdjEnergyVar G α := by
  rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add]
  have h1 : 0 ≤ α ^ 2 * ((Fintype.card V : ℝ) * G.degreeVariance) :=
    mul_nonneg (sq_nonneg α) (mul_nonneg (Nat.cast_nonneg _) G.degreeVariance_nonneg)
  have h2 : 0 ≤ (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  exact add_nonneg h1 h2

/-- Strict positivity of `convexAdjEnergyVar G α` whenever $1 \le m$ and $\alpha < 1$. -/
theorem convexAdjEnergyVar_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα : α < 1) :
    0 < convexAdjEnergyVar G α := by
  rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add]
  have h1 : 0 ≤ α ^ 2 * ((Fintype.card V : ℝ) * G.degreeVariance) :=
    mul_nonneg (sq_nonneg α) (mul_nonneg (Nat.cast_nonneg _) G.degreeVariance_nonneg)
  have h2 : 0 < (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hα)) (by exact_mod_cast (by omega : 0 < 2 * #G.edgeFinset))
  linarith

end Lemma2NoDecEq

/-! ### 3. Oboudi's Inequality -/

section Lemma3

/-- Oboudi's inequality (generalized without requiring nonnegativity of terms):
for $n \ge 1$ and $a_0 \ge a_1 \ge \dots \ge a_{n-1}$,
$(a_0 + a_{n-1}) \sum_{i=0}^{n-1} a_i \ge \sum_{i=0}^{n-1} a_i^2 + n a_0 a_{n-1}$. -/
theorem lemma_3_oboudi_ineq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : Antitone a) :
    ∑ i : Fin n, a i ^ 2 + (n : ℝ) * a ⟨0, hn⟩ * a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤
      (∑ i : Fin n, a i) * (a ⟨0, hn⟩ + a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  let a0 := a ⟨0, hn⟩
  let alast := a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hdiff :
      (∑ i : Fin n, a i) * (a0 + alast) - (∑ i : Fin n, a i ^ 2 + (n : ℝ) * a0 * alast) =
        ∑ i : Fin n, (a0 - a i) * (a i - alast) := by
    have hterm : ∀ i : Fin n,
        (a0 - a i) * (a i - alast) = a0 * a i + alast * a i - a i ^ 2 - a0 * alast := fun i ↦ by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← sub_nonneg, hdiff]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)
  · exact ha (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  · exact ha (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))

/-- Equality characterization for Oboudi's inequality:
equality holds iff there exists $s \in \{1, \dots, n\}$ such that $a_0 = \dots = a_{s-1}$ and
$a_s = \dots = a_{n-1}$. -/
theorem lemma_3_oboudi_eq_iff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : Antitone a) :
    (∑ i : Fin n, a i) * (a ⟨0, hn⟩ + a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
        ∑ i : Fin n, a i ^ 2 + (n : ℝ) * a ⟨0, hn⟩ * a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧
        (∀ i : Fin n, i.1 < s → a i = a ⟨0, hn⟩) ∧
        (∀ i : Fin n, s ≤ i.1 → a i = a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  let a0 := a ⟨0, hn⟩
  let alast := a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hdiff :
      (∑ i : Fin n, a i) * (a0 + alast) - (∑ i : Fin n, a i ^ 2 + (n : ℝ) * a0 * alast) =
        ∑ i : Fin n, (a0 - a i) * (a i - alast) := by
    have hterm : ∀ i : Fin n,
        (a0 - a i) * (a i - alast) = a0 * a i + alast * a i - a i ^ 2 - a0 * alast := fun i ↦ by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (ha (Fin.mk_le_mk.mpr (Nat.zero_le i.1))))
      (sub_nonneg.mpr (ha (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))))]
  constructor
  · intro h
    let S := Finset.univ.filter fun i : Fin n ↦ a i = a0
    have h0S : ⟨0, hn⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine ⟨S.card, Finset.card_pos.mpr ⟨_, h0S⟩, S.card_le_univ.trans_eq (Fintype.card_fin n),
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_contra hne
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        have hji : a j ≤ a i := ha (not_lt.mp hle)
        rw [(Finset.mem_filter.mp hj).2] at hji
        exact hne (le_antisymm (ha (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) hji)
      have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) =
          Finset.image (fun k : Fin i.1 ↦ (⟨k.1, lt_trans k.isLt i.isLt⟩ : Fin n)) Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      have hcard : S.card ≤ i.1 := by
        calc S.card ≤ (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)).card :=
              Finset.card_le_card hsub
          _ = i.1 := by
              rw [himg, Finset.card_image_of_injective Finset.univ
                (f := fun k : Fin i.1 ↦ (⟨k.1, lt_trans k.isLt i.isLt⟩ : Fin n))
                fun ⟨_, _⟩ ⟨_, _⟩ hk ↦ Fin.ext (Fin.mk.inj hk), Finset.card_univ, Fintype.card_fin]
      omega
    · have hiS : i ∉ S := by
        intro him
        have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) ⊆ S := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hij : a i ≤ a j := ha (Finset.mem_filter.mp hj).2
          rw [(Finset.mem_filter.mp him).2] at hij
          exact le_antisymm (ha (Fin.mk_le_mk.mpr (Nat.zero_le j.1))) hij
        have himg : (Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1) =
            Finset.image (fun k : Fin (i.1 + 1) ↦
              (⟨k.1, by have := k.isLt; have := i.isLt; omega⟩ : Fin n)) Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hj ↦ ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩,
            fun ⟨k, hk⟩ ↦ hk ▸ Nat.lt_succ_iff.mp k.isLt⟩
        have hle : i.1 + 1 ≤ S.card := by
          have hcl := Finset.card_le_card hsub
          have hfi : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1)).card = i.1 + 1 := by
            rw [himg, Finset.card_image_of_injective Finset.univ
              (f := fun k : Fin (i.1 + 1) ↦
                (⟨k.1, by have := k.isLt; have := i.isLt; omega⟩ : Fin n))
              fun ⟨_, _⟩ ⟨_, _⟩ hk ↦ Fin.ext (Fin.mk.inj hk), Finset.card_univ, Fintype.card_fin]
          omega
        omega
      have hi_ne : a i ≠ a0 := fun heq ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h2
      · exact absurd (eq_of_sub_eq_zero h1).symm hi_ne
      · exact sub_eq_zero.mp h2
  · rintro ⟨s, _, _, hs1, hs2⟩ i _
    rcases lt_or_ge i.1 s with hi | hi
    · rw [hs1 i hi, sub_self, zero_mul]
    · rw [hs2 i hi, sub_self, mul_zero]

end Lemma3

/-! ### 4. Spectral Radius Bounds -/

section Lemma4And5

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma convexAdjMatrix_mulVec_ones (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (u : V) :
    (G.convexAdjMatrix α *ᵥ Function.const V 1) u = (G.degree u : ℝ) := by
  rw [convexAdjMatrix_mulVec_apply]
  simp only [Function.const_apply, mul_one, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

/-- Spectral radius lower bound: for any nonempty graph and any $\alpha \in \mathbb{R}$,
$\frac{2m}{n} \le \rho(A_\alpha(G))$. -/
theorem lemma_4_maxEigenvalue_ge [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) ≤ G.convexAdjSpectralRadius α := by
  let ones : V → ℝ := Function.const V 1
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 v₀)
  have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ ones) = 2 * (#G.edgeFinset : ℝ) := by
    simp only [dotProduct, ones, Function.const_apply, one_mul, convexAdjMatrix_mulVec_ones]
    simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply G.le_convexAdjSpectralRadius_of_dotProduct_mulVec α hones_ne
  rw [hdot, hquad, div_mul_cancel₀ _ hn]

/-- For $\alpha \in [0, 1]$, the $A_\alpha$-spectral radius equals $\frac{2m}{n}$ iff `G` is
regular. -/
theorem lemma_4_maxEigenvalue_eq_iff_isRegular [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α = 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) ↔
      G.IsRegular := by
  rw [G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1]
  let ones : V → ℝ := Function.const V 1
  have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ ones) = 2 * (#G.edgeFinset : ℝ) := by
    simp only [dotProduct, ones, Function.const_apply, one_mul, convexAdjMatrix_mulVec_ones]
    simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro heq
    have hray : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ ones) =
        (G.isSymm_convexAdjMatrix α).maxEigenvalue * (ones ⬝ᵥ ones) := by
      rw [hdot, hquad, heq, div_mul_cancel₀ _ hn]
    have heig := (G.isSymm_convexAdjMatrix α).mulVec_eq_maxEigenvalue_smul_of_dotProduct hray
    refine (G.isRegular_iff).mpr ⟨G.minDegree, fun u ↦ ?_⟩
    obtain ⟨w₀, hw₀⟩ := G.exists_minimal_degree_vertex
    have hu_eq : (G.degree u : ℝ) = (G.minDegree : ℝ) := by
      have hu := congrFun heig u
      have hw := congrFun heig w₀
      simp only [convexAdjMatrix_mulVec_ones, Pi.smul_apply, ones, Function.const_apply,
        smul_eq_mul, mul_one] at hu hw
      rw [hu, ← hw, hw₀]
    exact Nat.cast_injective hu_eq
  · intro hreg
    obtain ⟨d, hd⟩ := (G.isRegular_iff).mp hreg
    have havg : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) = (d : ℝ) := by
      rw [← G.averageDegree_def, hd.averageDegree_eq]
    rw [havg]
    obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
    have hsum_pos : 0 < ones ⬝ᵥ v := by
      simp only [dotProduct, ones, Function.const_apply, one_mul]
      exact Finset.sum_pos' (fun u _ ↦ hv_nn u) ⟨u₀, Finset.mem_univ u₀, (hv_nn u₀).lt_of_ne' hu₀⟩
    have hones_eig : G.convexAdjMatrix α *ᵥ ones = (d : ℝ) • ones := by
      ext u
      dsimp only [ones]
      rw [convexAdjMatrix_mulVec_ones, hd u]
      simp
    have hdot_eq : (G.isSymm_convexAdjMatrix α).maxEigenvalue * (ones ⬝ᵥ v) =
        (d : ℝ) * (ones ⬝ᵥ v) := by
      have h1 : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) =
          (G.isSymm_convexAdjMatrix α).maxEigenvalue * (ones ⬝ᵥ v) := by
        rw [heig, dotProduct_smul, smul_eq_mul]
      have h2 : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) = (d : ℝ) * (ones ⬝ᵥ v) := by
        rw [(G.isSymm_convexAdjMatrix α).dotProduct_mulVec_comm, hones_eig, dotProduct_smul,
          smul_eq_mul, dotProduct_comm]
      exact h1.symm.trans h2
    exact mul_right_cancel₀ hsum_pos.ne' hdot_eq

/-- For any real symmetric $n \times n$ matrix `B` with $n \ge 1$ and any index $k$,
$|\lambda_k(B) - \frac{\mathrm{tr} B}{n}| \le
\sqrt{\frac{n - 1}{n}\left(\mathrm{tr}(B^2) - \frac{(\mathrm{tr} B)^2}{n}\right)}$. -/
theorem lemma_5_symm_abs_eigenvalue_sub_trace_div_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm) (k : Fin (Fintype.card ι)) :
    |(Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀ k -
        B.trace / (Fintype.card ι : ℝ)| ≤
      Real.sqrt (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
        ((B ^ 2).trace - B.trace ^ 2 / (Fintype.card ι : ℝ))) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let a := B.trace
  let b := (B ^ 2).trace
  let μ : Fin (Fintype.card ι) → ℝ := fun i ↦ hH.eigenvalues₀ i - a / n
  have hsum_eig : ∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i = a := by
    simpa [a] using hH.sum_eigenvalues₀_eq_re_trace
  have hsum_sq_eig : ∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i ^ 2 = b := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    dsimp only [b]
    rw [hH.trace_pow_eq_sum_eigenvalues_pow 2]
    exact Fintype.sum_equiv e (fun i ↦ hH.eigenvalues₀ i ^ 2)
      (fun j ↦ (hH.eigenvalues j : ℝ) ^ 2) fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
  have hsum_μ : ∑ i : Fin (Fintype.card ι), μ i = 0 := by
    simp only [μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_eig]
    dsimp only [a, n]
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; ring
  have hsum_sq_μ : ∑ i : Fin (Fintype.card ι), μ i ^ 2 = b - a ^ 2 / n := by
    simp_rw [μ, sub_sq]
    have hmul : ∑ i : Fin (Fintype.card ι), 2 * hH.eigenvalues₀ i * (a / n) =
        2 * (a / n) * ∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_sq_eig, hmul, hsum_eig,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a, b, n]
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; ring
  let s := Finset.univ.erase k
  have hcs : (∑ i ∈ s, μ i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, μ i ^ 2 := sq_sum_le_card_mul_sum_sq
  have hs_sum : ∑ i ∈ s, μ i = -μ k := by
    have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ k); linarith
  have hs_sq : ∑ i ∈ s, μ i ^ 2 = b - a ^ 2 / n - μ k ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun i ↦ μ i ^ 2) (Finset.mem_univ k); linarith
  have hs_card : (s.card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hs_sum, hs_sq, hs_card, neg_sq] at hcs
  have hsq_le : μ k ^ 2 ≤ (n - 1) / n * (b - a ^ 2 / n) := by
    have hmul : n * μ k ^ 2 ≤ (n - 1) * (b - a ^ 2 / n) := by nlinarith
    have hn_ne : n ≠ 0 := hn_pos.ne'
    calc μ k ^ 2 = n * μ k ^ 2 / n := by field_simp
      _ ≤ (n - 1) * (b - a ^ 2 / n) / n := div_le_div_of_nonneg_right hmul hn_pos.le
      _ = (n - 1) / n * (b - a ^ 2 / n) := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- Symmetric Chen–Wang spectral bound (see `README.md#formalization-notes` for non-symmetric
counterexamples):
for any real symmetric $n \times n$ matrix `B` with $n \ge 1$,
$\lambda_{\max}(B) \le \frac{\mathrm{tr} B}{n} + \sqrt{\frac{n - 1}{n}
\left(\mathrm{tr}(B^2) - \frac{(\mathrm{tr} B)^2}{n}\right)}$. -/
theorem lemma_5_symm_maxEigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    hB.maxEigenvalue ≤
      B.trace / (Fintype.card ι : ℝ) +
        Real.sqrt (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
          ((B ^ 2).trace - B.trace ^ 2 / (Fintype.card ι : ℝ))) := by
  rw [hB.maxEigenvalue_eq_eigenvalues₀_zero]
  have h := lemma_5_symm_abs_eigenvalue_sub_trace_div_le hB ⟨0, Fintype.card_pos⟩
  linarith [(le_abs_self _).trans h]

/-- Equality characterization for `lemma_5_symm_maxEigenvalue_le` when $2 \le n$:
equality holds iff all eigenvalues except the first are equal. -/
theorem lemma_5_symm_maxEigenvalue_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    hB.maxEigenvalue =
        B.trace / (Fintype.card ι : ℝ) +
          Real.sqrt (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
            ((B ^ 2).trace - B.trace ^ 2 / (Fintype.card ι : ℝ))) ↔
      ∃ c : ℝ, ∀ i : Fin (Fintype.card ι), i.1 ≠ 0 →
        (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀ i = c := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1_pos : 0 < n - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    dsimp only [n]; linarith
  let a := B.trace
  let b := (B ^ 2).trace
  let μ : Fin (Fintype.card ι) → ℝ := fun i ↦ hH.eigenvalues₀ i - a / n
  have hsum_eig : ∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i = a := by
    simpa [a] using hH.sum_eigenvalues₀_eq_re_trace
  have hsum_sq_eig : ∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i ^ 2 = b := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    dsimp only [b]
    rw [hH.trace_pow_eq_sum_eigenvalues_pow 2]
    exact Fintype.sum_equiv e (fun i ↦ hH.eigenvalues₀ i ^ 2)
      (fun j ↦ (hH.eigenvalues j : ℝ) ^ 2) fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
  have hsum_μ : ∑ i : Fin (Fintype.card ι), μ i = 0 := by
    simp only [μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_eig]
    dsimp only [a, n]
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; ring
  have hsum_sq_μ : ∑ i : Fin (Fintype.card ι), μ i ^ 2 = b - a ^ 2 / n := by
    simp_rw [μ, sub_sq]
    have hmul : ∑ i : Fin (Fintype.card ι), 2 * hH.eigenvalues₀ i * (a / n) =
        2 * (a / n) * ∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_sq_eig, hmul, hsum_eig,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a, b, n]
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; ring
  let z0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let s := Finset.univ.erase z0
  have hμ0_nonneg : 0 ≤ μ z0 := by
    have hle : ∑ i : Fin (Fintype.card ι), μ i ≤ n * μ z0 := by
      calc ∑ i : Fin (Fintype.card ι), μ i ≤ ∑ _i : Fin (Fintype.card ι), μ z0 :=
            Finset.sum_le_sum fun i _ ↦
              sub_le_sub_right (hH.eigenvalues₀_antitone (Fin.zero_le i)) _
        _ = n * μ z0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_μ] at hle
    exact nonneg_of_mul_nonneg_right hle hn_pos
  have hs_sum : ∑ i ∈ s, μ i = -μ z0 := by
    have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ z0); linarith
  have hs_sq : ∑ i ∈ s, μ i ^ 2 = b - a ^ 2 / n - μ z0 ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun i ↦ μ i ^ 2) (Finset.mem_univ z0); linarith
  have hs_card : (s.card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  let c0 := (∑ i ∈ s, μ i) / (n - 1)
  have hvar : ∑ i ∈ s, (μ i - c0) ^ 2 =
      (b - a ^ 2 / n - μ z0 ^ 2) - (-μ z0) ^ 2 / (n - 1) := by
    simp_rw [sub_sq]
    have hmul : ∑ i ∈ s, 2 * μ i * c0 = 2 * c0 * ∑ i ∈ s, μ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hmul, Finset.sum_const, nsmul_eq_mul,
      hs_card, hs_sq, hs_sum]
    have hc0 : c0 = -μ z0 / (n - 1) := by simp [c0, hs_sum]
    rw [hc0]; field_simp [hn1_pos.ne']; ring
  rw [hB.maxEigenvalue_eq_eigenvalues₀_zero, show hH.eigenvalues₀ z0 = a / n + μ z0 by simp [μ],
    add_right_inj, eq_comm, Real.sqrt_eq_iff_eq_sq (mul_nonneg (div_nonneg hn1_pos.le hn_pos.le)
      (by rw [← hsum_sq_μ]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hμ0_nonneg]
  have heq_iff : (n - 1) / n * (b - a ^ 2 / n) = μ z0 ^ 2 ↔ ∑ i ∈ s, (μ i - c0) ^ 2 = 0 := by
    rw [hvar]
    have hmul : ((n - 1) / n * (b - a ^ 2 / n) - μ z0 ^ 2) * (n * (n - 1)) =
        (n - 1) ^ 2 * ((b - a ^ 2 / n - μ z0 ^ 2) - (-μ z0) ^ 2 / (n - 1)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have hpos_prod : 0 < n * (n - 1) := mul_pos hn_pos hn1_pos
    have hpos_sq : 0 < (n - 1) ^ 2 := sq_pos_of_pos hn1_pos
    constructor <;> intro h
    · nlinarith [sub_eq_zero.mpr h]
    · have : ((n - 1) / n * (b - a ^ 2 / n) - μ z0 ^ 2) * (n * (n - 1)) = 0 := by
        rw [hmul, h, mul_zero]
      exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero hpos_prod.ne' this)
  rw [heq_iff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    refine ⟨c0 + a / n, fun i hi ↦ ?_⟩
    have his : i ∈ s := Finset.mem_erase.mpr ⟨fun h0 ↦ hi (congrArg Fin.val h0), Finset.mem_univ _⟩
    have hsub := sq_eq_zero_iff.mp (h i his)
    linarith [show μ i = hH.eigenvalues₀ i - a / n from rfl]
  · rintro ⟨c, hc⟩ i hi
    have hconst : ∀ j ∈ s, μ j = c - a / n := fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      simp [μ, hc j hj0]
    have hc0 : c0 = c - a / n := by
      rw [show c0 = (∑ j ∈ s, μ j) / (n - 1) from rfl, Finset.sum_congr rfl hconst,
        Finset.sum_const, nsmul_eq_mul, hs_card, mul_comm, mul_div_cancel_right₀ _ hn1_pos.ne']
    rw [hconst i hi, hc0, sub_self, sq_eq_zero_iff.mpr rfl]

end Lemma4And5

/-! ### 5. Perron–Frobenius and Positive Semidefiniteness -/

section Propositions1And2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any connected graph and $\alpha \in [0, 1)$, the multiplicity of the largest
$A_\alpha$-eigenvalue is `1`. -/
theorem proposition_1_eigenvalueMultiplicity_maxEigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjMultiplicity G α (G.convexAdjSpectralRadius α) = 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, hv1, hv_eig⟩ := hG.exists_pos_unit_eigenvector_convexAdjMatrix hα0 hα1
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hr : G.convexAdjSpectralRadius α = (G.isSymm_convexAdjMatrix α).maxEigenvalue :=
    G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le
  have hspan : convexAdjEigenspace G α (G.convexAdjSpectralRadius α) = Submodule.span ℝ {v} := by
    refine le_antisymm (fun w hw ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((mem_convexAdjEigenspace_iff _ _ _ _).mpr
        (by rwa [hr])))
    let s : Finset ℝ := Finset.univ.image fun x ↦ w x / v x
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (s.min'_mem (Finset.univ_nonempty.image _))
    set c : ℝ := s.min' (Finset.univ_nonempty.image _)
    let u : V → ℝ := w - c • v
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ by
      simpa [u, sub_nonneg] using (le_div_iff₀ (hv_pos x)).mp
        (Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    have hu_eig : G.convexAdjMatrix α *ᵥ u = G.convexAdjSpectralRadius α • u := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, (mem_convexAdjEigenspace_iff _ _ _ _).mp hw,
        hv_eig, ← hr, smul_comm, smul_sub]
    have hu0 : u = 0 := by
      by_contra hne
      exact (hG.pos_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hu_nn hne hu_eig x₀).ne'
        (by simp [u, ← hx₀, div_mul_cancel₀ _ (hv_pos x₀).ne'])
    rw [sub_eq_zero.mp hu0]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
  rw [← finrank_convexAdjEigenspace_eq_convexAdjMultiplicity, hspan, finrank_span_singleton hv_ne]

/-- For connected `G` and $\alpha \in [0, 1)$, eigenvalues after the first are strictly less than
the largest eigenvalue: $p_i < p_1$ for $i > 0$. -/
theorem proposition_1_sortedConvexAdjEigenvalue_lt_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {i : Fin (Fintype.card V)} (hi : 0 < i.1) :
    G.sortedConvexAdjEigenvalue α i <
      G.sortedConvexAdjEigenvalue α ⟨0, Nat.zero_lt_of_lt (lt_trans hi i.isLt)⟩ := by
  have hle : G.sortedConvexAdjEigenvalue α i ≤
      G.sortedConvexAdjEigenvalue α ⟨0, Nat.zero_lt_of_lt (lt_trans hi i.isLt)⟩ :=
    G.sortedConvexAdjEigenvalue_antitone α (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  refine hle.lt_of_ne fun heq ↦ ?_
  have : Nonempty V := hG.nonempty
  have h0 : G.sortedConvexAdjEigenvalue α ⟨0, Nat.zero_lt_of_lt (lt_trans hi i.isLt)⟩ =
      G.convexAdjSpectralRadius α :=
    (G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le).symm
  have hmult := proposition_1_eigenvalueMultiplicity_maxEigenvalue hG hα0 hα1
  rw [convexAdjMultiplicity_eq_card_filter] at hmult
  have hpair : ({⟨0, Nat.zero_lt_of_lt (lt_trans hi i.isLt)⟩, i} :
        Finset (Fin (Fintype.card V))) ⊆
      Finset.univ.filter fun j ↦ G.sortedConvexAdjEigenvalue α j = G.convexAdjSpectralRadius α := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hj with rfl | rfl <;> [exact h0; exact heq.trans h0]
  have h2 := Finset.card_le_card hpair
  have hne : (⟨0, Nat.zero_lt_of_lt (lt_trans hi i.isLt)⟩ : Fin (Fintype.card V)) ≠ i :=
    Fin.ne_of_val_ne (by dsimp; omega)
  rw [Finset.card_pair hne, hmult] at h2
  omega

/-- For $\alpha \in [0, 1)$ and connected `G`, any nonzero nonnegative eigenvector `x` of
$A_\alpha(G)$ has strictly positive entries. -/
theorem proposition_2_pos_of_nonneg_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (hx_ne : x ≠ 0) {r : ℝ} (heig : G.convexAdjMatrix α *ᵥ x = r • x) (v : V) :
    0 < x v :=
  hG.pos_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hx_nn hx_ne heig v

/-- Any eigenvector `y` of $A_\alpha(G)$ for the spectral radius is a scalar multiple of a nonzero
nonnegative eigenvector `x` for $A_\alpha(G)$. -/
theorem proposition_2_eigenvector_unique_up_to_scaling {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {x y : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0) {r : ℝ}
    (hx_eig : G.convexAdjMatrix α *ᵥ x = r • x)
    (hy_eig : G.convexAdjMatrix α *ᵥ y = G.convexAdjSpectralRadius α • y) :
    ∃ c : ℝ, y = c • x := by
  have : Nonempty V := hG.nonempty
  have hr_eq : r = (G.isSymm_convexAdjMatrix α).maxEigenvalue :=
    hG.eq_maxEigenvalue_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hx_nn hx_ne hx_eig
  have hx_mem : x ∈ convexAdjEigenspace G α (G.convexAdjSpectralRadius α) := by
    rw [mem_convexAdjEigenspace_iff, hx_eig, hr_eq,
      G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le]
  have hy_mem : y ∈ convexAdjEigenspace G α (G.convexAdjSpectralRadius α) :=
    (mem_convexAdjEigenspace_iff _ _ _ _).mpr hy_eig
  have hfin : Module.finrank ℝ (convexAdjEigenspace G α (G.convexAdjSpectralRadius α)) = 1 := by
    rw [finrank_convexAdjEigenspace_eq_convexAdjMultiplicity]
    exact proposition_1_eigenvalueMultiplicity_maxEigenvalue hG hα0 hα1
  have hspan : Submodule.span ℝ {x} = convexAdjEigenspace G α (G.convexAdjSpectralRadius α) := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx_mem) ?_
    rw [finrank_span_singleton hx_ne, hfin]
  rw [← hspan, Submodule.mem_span_singleton] at hy_mem
  obtain ⟨c, hc⟩ := hy_mem
  exact ⟨c, hc.symm⟩

/-- For $\alpha \ge 1/2$, $A_\alpha(G)$ is positive semidefinite. -/
theorem proposition_2_posSemidef_convexAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα : 1 / 2 ≤ α) :
    (G.convexAdjMatrix α).PosSemidef :=
  G.posSemidef_convexAdjMatrix hα

end Propositions1And2

/-! ### 6. Cauchy Interlacing and Bapat's SRG Lemma -/

section InterlacingAndBapat

/-- Upper Cauchy interlacing: for a real symmetric $n \times n$ matrix `A` and principal submatrix
along `f : W ↪ V`, $\lambda_i(B) \le \lambda_i(A)$. -/
theorem theorem_1_1_cauchy_interlacing_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : Matrix V V ℝ} (hA : A.IsHermitian) (f : W ↪ V)
    (i : Fin (Fintype.card W)) :
    (hA.submatrix f).eigenvalues₀ i ≤
      hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) :=
  hA.eigenvalues₀_submatrix_le f i

/-- Lower Cauchy interlacing: for a real symmetric $n \times n$ matrix `A` and principal submatrix
along `f : W ↪ V`, $\lambda_{n - m + i}(A) \le \lambda_i(B)$. -/
theorem theorem_1_1_cauchy_interlacing_ge {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : Matrix V V ℝ} (hA : A.IsHermitian) (f : W ↪ V)
    (i : Fin (Fintype.card W)) :
    hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (i.addNat (Fintype.card V - Fintype.card W))) ≤ (hA.submatrix f).eigenvalues₀ i :=
  hA.eigenvalues₀_le_eigenvalues₀_submatrix f i

/-- Bapat's SRG identity: for a strongly regular graph `G` with parameters `(n, r, a, c)`,
$A^2 = r I + a A + c (J - I - A)$. -/
theorem lemma_bapat_srg_matrix_sq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n r a c : ℕ} (R : Type*) [Ring R] (hG : G.IsSRGWith n r a c) :
    (G.adjMatrix R) ^ 2 =
      (r : R) • (1 : Matrix V V R) + (a : R) • G.adjMatrix R +
        (c : R) • (Matrix.of (fun _ _ ↦ (1 : R)) - 1 - G.adjMatrix R) := by
  have h := hG.adjMatrix_sq_add_smul_adjMatrix R
  ext u v
  have huv := congrArg (fun M : Matrix V V R ↦ M u v) h
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, mul_sub, sub_mul, mul_one] at huv ⊢
  have hsub : (G.adjMatrix R ^ 2) u v +
      ((c : R) * G.adjMatrix R u v - (a : R) * G.adjMatrix R u v) +
      ((c : R) * (if u = v then (1 : R) else 0) - (r : R) * (if u = v then (1 : R) else 0)) -
      (c : R) = 0 := sub_eq_zero.mpr huv
  have hcalc : (G.adjMatrix R ^ 2) u v =
      ((r : R) * (if u = v then (1 : R) else 0) + (a : R) * G.adjMatrix R u v +
        ((c : R) - (c : R) * (if u = v then (1 : R) else 0) - (c : R) * G.adjMatrix R u v)) +
      ((G.adjMatrix R ^ 2) u v + ((c : R) * G.adjMatrix R u v - (a : R) * G.adjMatrix R u v) +
        ((c : R) * (if u = v then (1 : R) else 0) - (r : R) * (if u = v then (1 : R) else 0)) -
        (c : R)) := by abel
  rw [hcalc, hsub, add_zero]

end InterlacingAndBapat

end Papers.arxiv_2304_00554
