module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v1),
   https://arxiv.org/abs/2311.11320v1, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_11320.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# One-Dimensional Anti-Symmetrized Adjacency Diagonalization and Betti Bounds

This module formalizes the one-dimensional anti-symmetrized adjacency diagonalization and Betti
number bounds on `Digraph.directedCycle N` ($D_{\mathrm{c}}$) and `Digraph.orientedPath N`
($D_{\mathrm{p}}$) from Jun Yumoto and Tatsuhiro Misumi, *"Equivalence of lattice operators and
graph matrices"* (`arXiv:2311.11320v1`), under standard Lean axioms: real-complex rank/nullity
invariance, unitary Fourier and discrete-sine diagonalizations, zero-mode parity counts,
first-Betti lower bounds, special-parity Betti-sum equalities, and universal one-dimensional
kernel upper bounds.

## Source correspondence

- `draft_lesson.tex`:
  - Section 3.2.1, Theorem 3 (, Eqs. `\ref{ineq:thm3}` & `\ref{ineq:thm3_v2}`,
    i.e. Eqs. (22)–(23)), Eq. (24), Eq. (`\ref{eq:cyc_diag}`) (Eq. (25)), Eq. (27), and
    Eq. (`\ref{eq:simpath_diag}`) (Eq. (28)) (lines 511–662).
  - Section 3.2.2, Theorem 4 (, Eqs. `\ref{eq:thm4}` & `\ref{eq:thm4_v2}`, i.e.
    Eqs. (30)–(31)) and general 1D upper bound Eq. (32) (lines 827–862).
-/

public section

namespace Papers.arxiv_2311_11320

open Finset Function Matrix
open scoped Matrix

/-! ### 1. Rank-Nullity, Real-Complex Invariance, and Unitary Diagonalization Helpers -/

/-- Extending scalars from $\mathbb{R}$ to $\mathbb{C}$ maps `antiSymmAdjMatrix D ℝ` to
`antiSymmAdjMatrix D ℂ`. -/
theorem map_ofReal_antiSymmAdjMatrix {V : Type*} (D : Digraph V) :
    (antiSymmAdjMatrix D ℝ).map Complex.ofRealHom = antiSymmAdjMatrix D ℂ := by
  classical
  ext i j; simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, antiSymmAdjMatrix_apply]
  split_ifs <;> norm_num

/-- Matrix rank and kernel dimension of `antiSymmAdjMatrix` agree over $\mathbb{C}$ and
$\mathbb{R}$. -/
theorem rank_antiSymmAdjMatrix_complex_eq_real {V : Type*} [Fintype V] (D : Digraph V) :
    (antiSymmAdjMatrix D ℂ).rank = (antiSymmAdjMatrix D ℝ).rank := by
  rw [← map_ofReal_antiSymmAdjMatrix D, Matrix.rank_map]

theorem finrank_ker_toLin'_add_rank {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (M : Matrix V V K) : Module.finrank K (Matrix.toLin' M).ker + M.rank = Fintype.card V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn; rw [Matrix.toLin'_apply', Matrix.rank]; omega

theorem sub_rank_eq_finrank_ker_toLin' {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (M : Matrix V V K) : Fintype.card V - M.rank = Module.finrank K (Matrix.toLin' M).ker := by
  have h := finrank_ker_toLin'_add_rank M; omega

theorem finrank_ker_antiSymmAdjMatrix_complex_eq_real {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix D ℂ)).ker =
      Module.finrank ℝ (Matrix.toLin' (antiSymmAdjMatrix D ℝ)).ker := by
  rw [← sub_rank_eq_finrank_ker_toLin', ← sub_rank_eq_finrank_ker_toLin',
    rank_antiSymmAdjMatrix_complex_eq_real]

private lemma rank_eq_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℂ} {d : n → ℂ} (hU : Uᴴ * U = 1) (hdiag : Uᴴ * A * U = Matrix.diagonal d) :
    A.rank = (Matrix.diagonal d).rank := by
  let uUstar : (Matrix n n ℂ)ˣ := ⟨Uᴴ, U, hU, mul_eq_one_comm.mp hU⟩
  have hr : (Uᴴ).rank = Fintype.card n := Matrix.rank_unit uUstar
  rw [← Matrix.rank_conjTranspose_of_field A,
    ← Matrix.rank_mul_eq_right_of_rank_eq_card Uᴴ Aᴴ hr, ← Matrix.conjTranspose_mul,
    Matrix.rank_conjTranspose_of_field, ← Matrix.rank_mul_eq_right_of_rank_eq_card Uᴴ (A * U) hr,
    ← Matrix.mul_assoc, hdiag]

private lemma finrank_ker_eq_card_zero_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℂ} {d : n → ℂ} [DecidablePred fun m ↦ d m = 0]
    (hU : Uᴴ * U = 1) (hdiag : Uᴴ * A * U = Matrix.diagonal d) :
    Module.finrank ℂ (Matrix.toLin' A).ker = (Finset.univ.filter fun m : n ↦ d m = 0).card := by
  classical
  have hrank : A.rank = (Finset.univ.filter fun m : n ↦ ¬ d m = 0).card := by
    rw [rank_eq_of_unitary_diag hU hdiag, Matrix.rank_diagonal, Fintype.card_of_subtype]; simp
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun m : n ↦ d m = 0)
  rw [Finset.card_univ] at hpart; have hrn := finrank_ker_toLin'_add_rank A; omega

/-! ### 2. Cycle Digraph Orientation, Betti Invariants, and Unitary Fourier Diagonalization -/

/-- For $N \ge 3$, `Digraph.directedCycle N` is asymmetric (`IsOriented`) and orients
`SimpleGraph.cycleGraph N`. -/
theorem isOriented_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    (Digraph.directedCycle N).IsOriented := by
  rw [Digraph.isOriented_iff]; intro u v huv hvu
  rw [Digraph.directedCycle_adj] at huv hvu; have hu := u.isLt; have hv := v.isLt
  by_cases hu1 : u.val + 1 < N <;> by_cases hv1 : v.val + 1 < N
  · rw [Nat.mod_eq_of_lt hu1] at huv; rw [Nat.mod_eq_of_lt hv1] at hvu; omega
  · rw [Nat.mod_eq_of_lt hu1] at huv; rw [show v.val + 1 = N by omega, Nat.mod_self] at hvu; omega
  · rw [show u.val + 1 = N by omega, Nat.mod_self] at huv; rw [Nat.mod_eq_of_lt hv1] at hvu; omega
  · rw [show u.val + 1 = N by omega, Nat.mod_self] at huv; omega

theorem isOrientationOf_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    (Digraph.directedCycle N).IsOrientationOf (SimpleGraph.cycleGraph N) := by
  rw [Digraph.isOrientationOf_iff]; refine ⟨isOriented_directedCycle hN, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    Digraph.directedCycle_adj, SimpleGraph.cycleGraph_adj, ne_eq]
  have hsub (a b : Fin (n + 3)) : a - b = 1 ↔ (b.val + 1) % (n + 3) = a.val := by
    rw [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, Fin.val_one (n + 1), eq_comm]
  rw [hsub u v, hsub v u]; refine ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨?_, h.symm⟩⟩
  rintro rfl; rw [or_self] at h; by_cases hu : u.val + 1 < n + 3
  · rw [Nat.mod_eq_of_lt hu] at h; omega
  · rw [show u.val + 1 = n + 3 by have := u.isLt; omega, Nat.mod_self] at h; omega

/-- Connectivity, edge count $|E| = N$, and Betti numbers $\beta_0 = \beta_1 = 1$ ($N \ge 3$). -/
theorem connected_cycleGraph {N : ℕ} (hN : 3 ≤ N) : (SimpleGraph.cycleGraph N).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one
theorem card_edgeFinset_cycleGraph {N : ℕ} (hN : 3 ≤ N) :
    (SimpleGraph.cycleGraph N).edgeFinset.card = N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := SimpleGraph.cycleGraph (n + 3))
  have hdeg : ∑ v : Fin (n + 3), (SimpleGraph.cycleGraph (n + 3)).degree v = 2 * (n + 3) := by
    simp [SimpleGraph.cycleGraph_degree_three_le, mul_comm]
  omega
theorem bettiZero_cycleGraph {N : ℕ} (hN : 3 ≤ N) : bettiZero (SimpleGraph.cycleGraph N) = 1 :=
  bettiZero_eq_one_of_connected (connected_cycleGraph hN)
theorem cyclomaticNumber_cycleGraph {N : ℕ} (hN : 3 ≤ N) :
    (SimpleGraph.cycleGraph N).cyclomaticNumber = 1 := by
  have hc := (connected_cycleGraph hN).cyclomaticNumber_add_card_verts
  rw [Fintype.card_fin, card_edgeFinset_cycleGraph hN] at hc; omega
theorem antiSymmAdjMatrix_directedCycle_apply {N : ℕ} (hN : 3 ≤ N) (R : Type*) [Ring R]
    (i j : Fin N) : antiSymmAdjMatrix (Digraph.directedCycle N) R i j =
      if (i.val + 1) % N = j.val then 1 else if (j.val + 1) % N = i.val then -1 else 0 := by
  classical
  simpa only [Digraph.directedCycle_adj] using
    antiSymmAdjMatrix_apply_of_isOriented (isOriented_directedCycle hN) R i j

/-- Unitary discrete Fourier matrix $U_{j m} = N^{-1/2} \exp(2 \pi i j m / N)$ on `Fin N`. -/
noncomputable def cycleUnitaryMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (j m : Fin N) ↦ ((Real.sqrt N : ℂ)⁻¹) *
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ))
theorem cycleUnitaryMatrix_def (N : ℕ) :
    cycleUnitaryMatrix N = Matrix.of fun (j m : Fin N) ↦ ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by rfl
@[simp, grind =] theorem cycleUnitaryMatrix_apply (N : ℕ) (j m : Fin N) :
    cycleUnitaryMatrix N j m = ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by rfl

/-- Discrete lattice momentum $k_m = \sin(2 \pi m / N)$ on `Digraph.directedCycle N`. -/
noncomputable def cycleMomentum (N : ℕ) (m : Fin N) : ℝ :=
  Real.sin (2 * Real.pi * (m.val : ℝ) / (N : ℝ))
theorem cycleMomentum_def (N : ℕ) :
    cycleMomentum N = fun m : Fin N ↦ Real.sin (2 * Real.pi * (m.val : ℝ) / (N : ℝ)) := by rfl
@[simp, grind =] theorem cycleMomentum_apply (N : ℕ) (m : Fin N) :
    cycleMomentum N m = Real.sin (2 * Real.pi * (m.val : ℝ) / (N : ℝ)) := by rfl

private lemma sum_exp_fin_eq_ite {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.val : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    rw [Finset.sum_congr rfl fun r _ ↦ show Complex.exp (2 * Real.pi * Complex.I *
        (((N : ℤ) * q : ℤ) : ℂ) * (r.val : ℂ) / (N : ℂ)) = 1 by
      rw [show 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) * (r.val : ℂ) / (N : ℂ) =
        ((q * (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _, Finset.sum_const, Finset.card_fin, nsmul_one]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkq : (k : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hq
      exact hk ⟨q, by exact_mod_cast (show (k : ℂ) = (N : ℂ) * (q : ℂ) by rw [← hkq]; field_simp)⟩
    have hzN : z ^ N = 1 := by
      rw [← hz_pow N, show 2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (N : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.val : ℂ) / (N : ℂ)) =
      ∑ r ∈ Finset.range N, z ^ r by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ hz_pow r,
      geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

/-- Unitarity of the cycle Fourier matrix: $U^\dagger U = U U^\dagger = \mathbf{1}_N$. -/
theorem conjTranspose_cycleUnitaryMatrix_mul_self (N : ℕ) :
    (cycleUnitaryMatrix N)ᴴ * cycleUnitaryMatrix N = 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · ext i j; exact i.elim0
  · have : NeZero N := ⟨hN0⟩; have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hsq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
        Complex.ofReal_natCast]
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (r : Fin N) : (cycleUnitaryMatrix N)ᴴ i r * cycleUnitaryMatrix N r j =
        (N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
          (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℂ) * (r.val : ℂ) / (N : ℂ)) := by
      simp only [Matrix.conjTranspose_apply, cycleUnitaryMatrix_apply, RCLike.star_def, map_mul,
        map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [show starRingEnd ℂ (2 * Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (N : ℂ)) =
          -2 * Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (N : ℂ) by
        simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat],
        mul_mul_mul_comm, hsq, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_exp_fin_eq_ite]
    have hdvd : (N : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ)) ↔ i = j := ⟨fun ⟨q, hq⟩ ↦ Fin.ext <| by
      have hq0 : q = 0 := by nlinarith [Int.ofNat_lt.mpr i.2, Int.ofNat_lt.mpr j.2]
      rw [hq0, mul_zero] at hq; omega, fun h ↦ by subst h; simp⟩
    by_cases hij : i = j <;> simp [hdvd, hij, hNne]
theorem cycleUnitaryMatrix_mul_conjTranspose_self (N : ℕ) :
    cycleUnitaryMatrix N * (cycleUnitaryMatrix N)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_cycleUnitaryMatrix_mul_self N)

private lemma exp_cycle_shift {N : ℕ} (hNne : (N : ℂ) ≠ 0) {a b q : ℤ}
    (hab : a = b + q * (N : ℤ)) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (m : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (m : ℂ) / (N : ℂ)) := by
  rw [hab, show 2 * Real.pi * Complex.I * ((b + q * (N : ℤ) : ℤ) : ℂ) * (m : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) * (m : ℂ) / (N : ℂ) +
        ((q * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Eigenvector equation $A_{\mathrm{as}}(D_{\mathrm{c}}) U = U\,\mathrm{diag}(2 i k_m)$
and unitary diagonalization ($N \ge 3$). -/
theorem antiSymmAdjMatrix_directedCycle_mul_cycleUnitaryMatrix {N : ℕ} (hN : 3 ≤ N) :
    antiSymmAdjMatrix (Digraph.directedCycle N) ℂ * cycleUnitaryMatrix N =
      cycleUnitaryMatrix N *
        Matrix.diagonal (fun m : Fin N ↦ (2 * Complex.I) * (cycleMomentum N m : ℂ)) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hNne : ((n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j m; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have h1val (a : Fin (n + 3)) : (a + 1).val = (a.val + 1) % (n + 3) := by
    rw [Fin.val_add, Fin.val_one (n + 1)]
  have hNext (k : Fin (n + 3)) : (Digraph.directedCycle (n + 3)).Adj j k ↔ k = j + 1 := by
    rw [Digraph.directedCycle_adj, ← h1val j, Fin.ext_iff, eq_comm]
  have hPrev (k : Fin (n + 3)) : (Digraph.directedCycle (n + 3)).Adj k j ↔ k = j - 1 := by
    rw [Digraph.directedCycle_adj, ← h1val k, ← Fin.ext_iff, eq_sub_iff_add_eq]
  have hsum : ∑ k : Fin (n + 3),
      antiSymmAdjMatrix (Digraph.directedCycle (n + 3)) ℂ j k * cycleUnitaryMatrix (n + 3) k m =
        cycleUnitaryMatrix (n + 3) (j + 1) m - cycleUnitaryMatrix (n + 3) (j - 1) m := by
    simp_rw [antiSymmAdjMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      hNext, hPrev]; simp [Finset.sum_ite_eq']
  set θ : ℝ := 2 * Real.pi * (m.val : ℝ) / ((n + 3 : ℕ) : ℝ)
  have hstep (k : Fin (n + 3)) (s q : ℤ)
      (hq : (k.val : ℤ) = (j.val : ℤ) + s + q * ((n + 3 : ℕ) : ℤ)) :
      cycleUnitaryMatrix (n + 3) k m =
        cycleUnitaryMatrix (n + 3) j m * Complex.exp ((s : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [cycleUnitaryMatrix_apply, cycleUnitaryMatrix_apply,
      mul_assoc ((Real.sqrt (n + 3 : ℕ) : ℂ)⁻¹), ← Complex.exp_add]
    congr 1; simpa only [Int.cast_natCast] using exp_cycle_shift hNne hq m.val |>.trans
      (by congr 1; simp only [θ]; push_cast; ring)
  have hq₁ : ((j + 1).val : ℤ) =
      (j.val : ℤ) + 1 + (-(((j.val + 1) / (n + 3) : ℕ) : ℤ)) * ((n + 3 : ℕ) : ℤ) := by
    rw [h1val j]; have hd := Nat.div_add_mod (j.val + 1) (n + 3); push_cast; linarith
  have hq₂ : ((j - 1).val : ℤ) =
      (j.val : ℤ) + -1 + ((((j - 1).val + 1) / (n + 3) : ℕ) : ℤ) * ((n + 3 : ℕ) : ℤ) := by
    have hadd := h1val (j - 1); rw [sub_add_cancel] at hadd
    have hd := Nat.div_add_mod ((j - 1).val + 1) (n + 3); push_cast; linarith
  rw [hsum, hstep (j + 1) 1 _ hq₁, hstep (j - 1) (-1) _ hq₂, ← mul_sub]; congr 1
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, ← neg_mul]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, cycleMomentum_apply]
  change (Complex.cos θ + Complex.sin θ * Complex.I) -
    (Complex.cos θ + -Complex.sin θ * Complex.I) = (2 * Complex.I) * (Real.sin θ : ℂ)
  rw [← Complex.ofReal_sin]; ring
theorem conjTranspose_mul_antiSymmAdjMatrix_directedCycle_mul {N : ℕ} (hN : 3 ≤ N) :
    (cycleUnitaryMatrix N)ᴴ * antiSymmAdjMatrix (Digraph.directedCycle N) ℂ *
      cycleUnitaryMatrix N =
      Matrix.diagonal (fun m : Fin N ↦ (2 * Complex.I) * (cycleMomentum N m : ℂ)) := by
  rw [Matrix.mul_assoc, antiSymmAdjMatrix_directedCycle_mul_cycleUnitaryMatrix hN,
    ← Matrix.mul_assoc, conjTranspose_cycleUnitaryMatrix_mul_self N, Matrix.one_mul]

/-- Zero-mode characterization on `Digraph.directedCycle N`:
$\sin(2 \pi m / N) = 0 \leftrightarrow m = 0 \lor 2 m = N$. -/
theorem cycleMomentum_eq_zero_iff {N : ℕ} (m : Fin N) :
    cycleMomentum N m = 0 ↔ m.val = 0 ∨ 2 * m.val = N := by
  have hNpos : 0 < N := Nat.zero_lt_of_lt m.isLt
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cycleMomentum_apply, Real.sin_eq_zero_iff]; constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ℝ) * Real.pi * (N : ℝ) = 2 * Real.pi * (m.val : ℝ) := by
      rw [hk]; field_simp [hNne]
    have hkN : (k : ℝ) * (N : ℝ) = 2 * (m.val : ℝ) :=
      mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk')
    have hkZ : k * (N : ℤ) = 2 * (m.val : ℤ) := by exact_mod_cast hkN
    have hmLt := Int.ofNat_lt.mpr m.isLt; have hNposZ : (0 : ℤ) < (N : ℤ) := by omega
    have hk0 := nonneg_of_mul_nonneg_left (by omega : 0 ≤ k * (N : ℤ)) hNposZ
    have hk2 := lt_of_mul_lt_mul_right (by omega : k * (N : ℤ) < 2 * (N : ℤ)) hNposZ.le
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  · rintro (hm | hm)
    · exact ⟨0, by simp [hm]⟩
    · refine ⟨1, ?_⟩; have hmR : (N : ℝ) = 2 * (m.val : ℝ) := by exact_mod_cast hm.symm
      have hmne : (m.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hmR]; push_cast; field_simp [hmne]

/-- Kernel dimension and co-rank parity formulas for `Digraph.directedCycle N` ($N \ge 3$). -/
theorem finrank_ker_antiSymmAdjMatrix_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker =
      if Even N then 2 else 1 := by
  classical
  rw [finrank_ker_eq_card_zero_of_unitary_diag (conjTranspose_cycleUnitaryMatrix_mul_self N)
    (conjTranspose_mul_antiSymmAdjMatrix_directedCycle_mul hN)]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hiff (m : Fin N) :
      (2 * Complex.I) * (cycleMomentum N m : ℂ) = 0 ↔ m.val = 0 ∨ 2 * m.val = N := by
    rw [mul_eq_zero, or_iff_right h2I, Complex.ofReal_eq_zero, cycleMomentum_eq_zero_iff]
  let m₀ : Fin N := ⟨0, by omega⟩
  split_ifs with hEven
  · obtain ⟨k, hk⟩ := hEven; let m₁ : Fin N := ⟨k, by omega⟩
    have hset : (Finset.univ.filter fun m : Fin N ↦
        (2 * Complex.I) * (cycleMomentum N m : ℂ) = 0) = {m₀, m₁} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, m₀, m₁]; omega
    rw [hset, Finset.card_pair]; intro heq; rw [Fin.ext_iff] at heq; simp [m₀, m₁] at heq; omega
  · have hset : (Finset.univ.filter fun m : Fin N ↦
        (2 * Complex.I) * (cycleMomentum N m : ℂ) = 0) = {m₀} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_singleton,
        Fin.ext_iff, m₀]
      exact ⟨fun h ↦ h.elim id fun h2 ↦ False.elim (hEven ⟨m.val, by omega⟩), Or.inl⟩
    rw [hset, Finset.card_singleton]
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_real {N : ℕ} (hN : 3 ≤ N) :
    Module.finrank ℝ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℝ)).ker =
      if Even N then 2 else 1 := by
  rw [← finrank_ker_antiSymmAdjMatrix_complex_eq_real,
    finrank_ker_antiSymmAdjMatrix_directedCycle hN]
theorem sub_rank_antiSymmAdjMatrix_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ).rank = if Even N then 2 else 1 := by
  simpa only [Fintype.card_fin] using
    (sub_rank_eq_finrank_ker_toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).trans
      (finrank_ker_antiSymmAdjMatrix_directedCycle hN)
theorem sub_rank_antiSymmAdjMatrix_directedCycle_real {N : ℕ} (hN : 3 ≤ N) :
    N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℝ).rank = if Even N then 2 else 1 := by
  rw [← rank_antiSymmAdjMatrix_complex_eq_real, sub_rank_antiSymmAdjMatrix_directedCycle hN]
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_of_odd {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker = 1 := by
  rw [finrank_ker_antiSymmAdjMatrix_directedCycle hN,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hOdd)]
theorem sub_rank_antiSymmAdjMatrix_directedCycle_of_odd {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N) :
    N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ).rank = 1 := by
  rw [sub_rank_antiSymmAdjMatrix_directedCycle hN,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hOdd)]
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_of_even {N : ℕ} (hN : 3 ≤ N) (hEven : Even N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker = 2 := by
  rw [finrank_ker_antiSymmAdjMatrix_directedCycle hN, ite_eq_left_iff.mpr fun h ↦ absurd hEven h]
theorem sub_rank_antiSymmAdjMatrix_directedCycle_of_even {N : ℕ} (hN : 3 ≤ N) (hEven : Even N) :
    N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ).rank = 2 := by
  rw [sub_rank_antiSymmAdjMatrix_directedCycle hN, ite_eq_left_iff.mpr fun h ↦ absurd hEven h]

/-! ### 3. Simple Directed Path Orientation, Betti Invariants, and Sine Diagonalization -/

/-- `Digraph.orientedPath N` is an orientation of `SimpleGraph.pathGraph N`. -/
theorem isOrientationOf_orientedPath (N : ℕ) :
    (Digraph.orientedPath N).IsOrientationOf (SimpleGraph.pathGraph N) :=
  Digraph.isOrientationOf_iff.mpr
    ⟨Digraph.isOriented_orientedPath N, Digraph.toSimpleGraphInclusive_orientedPath N⟩
theorem connected_pathGraph_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    (SimpleGraph.pathGraph N).Connected := SimpleGraph.connected_pathGraph.mpr (by omega)
theorem card_edgeFinset_pathGraph (N : ℕ) :
    (SimpleGraph.pathGraph N).edgeFinset.card = N - 1 := by
  rcases N with _ | n
  · simp [Finset.eq_empty_of_isEmpty (SimpleGraph.pathGraph 0).edgeFinset]
  · have hc : (SimpleGraph.pathGraph (n + 1)).edgeFinset.card + 1 = Fintype.card (Fin (n + 1)) :=
      (SimpleGraph.isTree_pathGraph.mpr (Nat.succ_ne_zero n)).card_edgeFinset
    rw [Fintype.card_fin] at hc; omega
theorem bettiZero_pathGraph {N : ℕ} (hN : 1 ≤ N) : bettiZero (SimpleGraph.pathGraph N) = 1 :=
  bettiZero_eq_one_of_connected (connected_pathGraph_of_one_le hN)
theorem cyclomaticNumber_pathGraph (N : ℕ) : (SimpleGraph.pathGraph N).cyclomaticNumber = 0 :=
  SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr (SimpleGraph.isAcyclic_pathGraph N)
theorem antiSymmAdjMatrix_orientedPath_apply (N : ℕ) (R : Type*) [Ring R] (i j : Fin N) :
    antiSymmAdjMatrix (Digraph.orientedPath N) R i j =
      if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0 := by
  classical
  simpa only [Digraph.orientedPath_adj] using
    antiSymmAdjMatrix_apply_of_isOriented (Digraph.isOriented_orientedPath N) R i j

private noncomputable def pathAngle (N : ℕ) (m : Fin N) : ℝ :=
  ((m.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)
private lemma pathAngle_mem_Ioo (N : ℕ) (m : Fin N) :
    0 < pathAngle N m ∧ pathAngle N m < Real.pi := by
  refine ⟨by unfold pathAngle; positivity, ?_⟩
  unfold pathAngle; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)), mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right m.isLt 1) Real.pi_pos

/-- Discrete lattice momentum $k_m = \cos((m + 1) \pi / (N + 1))$ on `Digraph.orientedPath N`. -/
noncomputable def pathMomentum (N : ℕ) (m : Fin N) : ℝ :=
  Real.cos (((m.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ))
theorem pathMomentum_def (N : ℕ) : pathMomentum N =
    fun m : Fin N ↦ Real.cos (((m.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by rfl
@[simp, grind =] theorem pathMomentum_apply (N : ℕ) (m : Fin N) :
    pathMomentum N m = Real.cos (((m.val + 1 : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) := by rfl
theorem strictAnti_pathMomentum (N : ℕ) : StrictAnti (pathMomentum N) := fun m₁ m₂ hm ↦ by
  have h₁ := pathAngle_mem_Ioo N m₁; have h₂ := pathAngle_mem_Ioo N m₂
  refine Real.strictAntiOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩
    (div_lt_div_of_pos_right ?_ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)))
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hm 1) Real.pi_pos

/-- Unnormalized standing-wave eigenmode $v_m(j) = i^{j+1} \sin((j + 1)(m + 1) \pi / (N + 1))$. -/
noncomputable def pathEigenmode (N : ℕ) (m j : Fin N) : ℂ :=
  Complex.I ^ (j.val + 1) *
    (Real.sin ((((j.val + 1) * (m.val + 1) : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ)
theorem pathEigenmode_def (N : ℕ) (m : Fin N) :
    pathEigenmode N m = fun j : Fin N ↦ Complex.I ^ (j.val + 1) *
      (Real.sin ((((j.val + 1) * (m.val + 1) : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ) := by
  rfl
@[simp, grind =] theorem pathEigenmode_apply (N : ℕ) (m j : Fin N) :
    pathEigenmode N m j = Complex.I ^ (j.val + 1) *
      (Real.sin ((((j.val + 1) * (m.val + 1) : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ) := by
  rfl

private noncomputable def pathExtMode (θ : ℝ) (r : ℕ) : ℂ :=
  Complex.I ^ r * (Real.sin ((r : ℝ) * θ) : ℂ)
private lemma pathEigenmode_eq_ext (N : ℕ) (m j : Fin N) :
    pathEigenmode N m j = pathExtMode (pathAngle N m) (j.val + 1) := by
  simp only [pathEigenmode_apply, pathExtMode, pathAngle]; congr 3; push_cast; ring

private lemma mulVec_antiSymmAdjMatrix_orientedPath_pathEigenmode (N : ℕ) (m : Fin N) :
    antiSymmAdjMatrix (Digraph.orientedPath N) ℂ *ᵥ pathEigenmode N m =
      ((2 * Complex.I) * (pathMomentum N m : ℂ)) • pathEigenmode N m := by
  classical
  ext j; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; set θ := pathAngle N m
  have h1 : ∑ k : Fin N,
      (if (Digraph.orientedPath N).Adj j k then (1 : ℂ) else 0) * pathEigenmode N m k =
      pathExtMode θ (j.val + 2) := by
    by_cases hj1 : j.val + 1 < N
    · let k₁ : Fin N := ⟨j.val + 1, hj1⟩
      simp_rw [show ∀ k : Fin N, (Digraph.orientedPath N).Adj j k ↔ k = k₁ from
        fun k ↦ by rw [Digraph.orientedPath_adj, Fin.ext_iff, eq_comm], ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ k₁]
      simp only [Finset.mem_univ, ↓reduceIte, pathEigenmode_eq_ext, k₁]; rfl
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ by
          rw [Digraph.orientedPath_adj] at h; have := k.isLt; omega, zero_mul]]
      have hNne : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have harg : (((N + 1 : ℕ) : ℝ) * θ) = ((m.val + 1 : ℤ) : ℝ) * Real.pi := by
        simp only [θ, pathAngle]; push_cast; field_simp [hNne]
      simp only [pathExtMode, show j.val + 2 = N + 1 by have := j.isLt; omega, harg,
        Real.sin_int_mul_pi, Complex.ofReal_zero, mul_zero]
  have h2 : ∑ k : Fin N,
      (if (Digraph.orientedPath N).Adj k j then (1 : ℂ) else 0) * pathEigenmode N m k =
      pathExtMode θ j.val := by
    by_cases hj0 : j.val = 0
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ by rw [Digraph.orientedPath_adj] at h; omega, zero_mul],
        hj0]
      simp [pathExtMode]
    · let k₂ : Fin N := ⟨j.val - 1, by have := j.isLt; omega⟩
      simp_rw [show ∀ k : Fin N, (Digraph.orientedPath N).Adj k j ↔ k = k₂ from
        fun k ↦ by rw [Digraph.orientedPath_adj, Fin.ext_iff]; simp only [k₂]; omega,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ k₂]
      simp only [Finset.mem_univ, ↓reduceIte, pathEigenmode_eq_ext]
      rw [show k₂.val + 1 = j.val by simp only [k₂]; omega]
  simp_rw [antiSymmAdjMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2, pathEigenmode_eq_ext]
  change pathExtMode θ (j.val + 2) - pathExtMode θ j.val =
    (2 * Complex.I) * (Real.cos θ : ℂ) * pathExtMode θ (j.val + 1)
  simp only [pathExtMode]
  rw [show ((j.val + 2 : ℕ) : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
    show (j.val : ℝ) * θ = ((j.val + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
    Real.sin_add, Real.sin_sub]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  have hI2 : Complex.I ^ (j.val + 2) = -Complex.I ^ j.val := by rw [pow_add, Complex.I_sq]; ring
  have hI1 : Complex.I * Complex.I ^ (j.val + 1) = -Complex.I ^ j.val := by
    rw [pow_succ, ← mul_assoc, mul_comm Complex.I (Complex.I ^ j.val), mul_assoc, ← sq,
      Complex.I_sq]; ring
  rw [hI2]
  linear_combination 2 * (Real.sin (((j.val + 1 : ℕ) : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ) * hI1.symm

private lemma star_pathEigenmode_dotProduct_eq_zero {N : ℕ} {m₁ m₂ : Fin N} (hne : m₁ ≠ m₂) :
    star (pathEigenmode N m₁) ⬝ᵥ pathEigenmode N m₂ = 0 := by
  let A := antiSymmAdjMatrix (Digraph.orientedPath N) ℂ
  let v₁ := pathEigenmode N m₁; let v₂ := pathEigenmode N m₂
  let c₁ : ℂ := (2 * Complex.I) * (pathMomentum N m₁ : ℂ)
  let c₂ : ℂ := (2 * Complex.I) * (pathMomentum N m₂ : ℂ)
  have hv₁ : A *ᵥ v₁ = c₁ • v₁ := mulVec_antiSymmAdjMatrix_orientedPath_pathEigenmode N m₁
  have hv₂ : A *ᵥ v₂ = c₂ • v₂ := mulVec_antiSymmAdjMatrix_orientedPath_pathEigenmode N m₂
  have hright : star v₁ ⬝ᵥ (A *ᵥ v₂) = c₂ * (star v₁ ⬝ᵥ v₂) := by
    rw [hv₂, dotProduct_smul, smul_eq_mul]
  have hleft : star v₁ ⬝ᵥ (A *ᵥ v₂) = c₁ * (star v₁ ⬝ᵥ v₂) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose A, ← Matrix.star_mulVec,
      conjTranspose_antiSymmAdjMatrix, Matrix.neg_mulVec, hv₁, star_neg, star_smul,
      neg_dotProduct, smul_dotProduct, smul_eq_mul, ← neg_mul, show -star c₁ = c₁ by
        simp only [c₁, RCLike.star_def, map_mul, map_ofNat, Complex.conj_I,
          Complex.conj_ofReal]; ring]
  rcases mul_eq_zero.mp (show (c₁ - c₂) * (star v₁ ⬝ᵥ v₂) = 0 by
      linear_combination hleft.symm.trans hright) with hc | hdot
  · exfalso; have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hc' : (2 * Complex.I) * ((pathMomentum N m₁ : ℂ) - (pathMomentum N m₂ : ℂ)) = 0 := by
      simpa [c₁, c₂, mul_sub] using hc
    exact hne ((strictAnti_pathMomentum N).injective
      (Complex.ofReal_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_left h2I))))
  · exact hdot

private lemma sum_normSq_pathEigenmode_pos (N : ℕ) (m : Fin N) :
    0 < ∑ j : Fin N, Complex.normSq (pathEigenmode N m j) := by
  let j₀ : Fin N := ⟨0, Nat.zero_lt_of_lt m.isLt⟩
  have hθ := pathAngle_mem_Ioo N m
  have hsin : 0 < Real.sin (pathAngle N m) := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hj₀ : 0 < Complex.normSq (pathEigenmode N m j₀) := by
    simp only [pathEigenmode_apply, j₀, zero_add, pow_one, one_mul, map_mul, Complex.normSq_I,
      Complex.normSq_ofReal]; exact mul_pos hsin hsin
  exact lt_of_lt_of_le hj₀
    (Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j₀))

/-- Unitary discrete-sine matrix $V$ normalizing `pathEigenmode N m`. -/
noncomputable def pathUnitaryMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (j m : Fin N) ↦
    ((Real.sqrt (∑ k : Fin N, Complex.normSq (pathEigenmode N m k)) : ℂ)⁻¹) * pathEigenmode N m j
theorem pathUnitaryMatrix_def (N : ℕ) :
    pathUnitaryMatrix N = Matrix.of fun (j m : Fin N) ↦
      ((Real.sqrt (∑ k : Fin N, Complex.normSq (pathEigenmode N m k)) : ℂ)⁻¹) *
        pathEigenmode N m j := by rfl
@[simp, grind =] theorem pathUnitaryMatrix_apply (N : ℕ) (j m : Fin N) :
    pathUnitaryMatrix N j m =
      ((Real.sqrt (∑ k : Fin N, Complex.normSq (pathEigenmode N m k)) : ℂ)⁻¹) *
        pathEigenmode N m j := by rfl

/-- Unitarity of the discrete-sine path matrix: $V^\dagger V = V V^\dagger = \mathbf{1}_N$. -/
theorem conjTranspose_pathUnitaryMatrix_mul_self (N : ℕ) :
    (pathUnitaryMatrix N)ᴴ * pathUnitaryMatrix N = 1 := by
  ext m₁ m₂; rw [Matrix.mul_apply, Matrix.one_apply]
  set s₁ : ℝ := ∑ k : Fin N, Complex.normSq (pathEigenmode N m₁ k)
  set s₂ : ℝ := ∑ k : Fin N, Complex.normSq (pathEigenmode N m₂ k)
  simp_rw [show ∀ j : Fin N, (pathUnitaryMatrix N)ᴴ m₁ j * pathUnitaryMatrix N j m₂ =
      (((Real.sqrt s₁ : ℂ)⁻¹) * ((Real.sqrt s₂ : ℂ)⁻¹)) *
        (star (pathEigenmode N m₁ j) * pathEigenmode N m₂ j) from fun j ↦ by
    simp only [Matrix.conjTranspose_apply, pathUnitaryMatrix_apply, RCLike.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal]; ring, ← Finset.mul_sum]
  by_cases hm : m₁ = m₂
  · subst hm; have hs_pos : 0 < s₁ := sum_normSq_pathEigenmode_pos N m₁
    simp_rw [show ∀ j : Fin N, star (pathEigenmode N m₁ j) * pathEigenmode N m₁ j =
      (Complex.normSq (pathEigenmode N m₁ j) : ℂ) from
        fun j ↦ by rw [RCLike.star_def, mul_comm, Complex.mul_conj], ← Complex.ofReal_sum]
    simpa only [↓reduceIte] using (show ((Real.sqrt s₁ : ℂ)⁻¹) * ((Real.sqrt s₁ : ℂ)⁻¹) *
      (s₁ : ℂ) = 1 by rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hs_pos.le,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')])
  · rw [show ∑ j : Fin N, star (pathEigenmode N m₁ j) * pathEigenmode N m₂ j = 0 from
      star_pathEigenmode_dotProduct_eq_zero hm, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
theorem pathUnitaryMatrix_mul_conjTranspose_self (N : ℕ) :
    pathUnitaryMatrix N * (pathUnitaryMatrix N)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_pathUnitaryMatrix_mul_self N)

/-- Eigenvector equation $A_{\mathrm{as}}(D_{\mathrm{p}}) V = V\,\mathrm{diag}(2 i k_m)$ and
unitary discrete-sine diagonalization. -/
theorem antiSymmAdjMatrix_orientedPath_mul_pathUnitaryMatrix (N : ℕ) :
    antiSymmAdjMatrix (Digraph.orientedPath N) ℂ * pathUnitaryMatrix N =
      pathUnitaryMatrix N *
        Matrix.diagonal (fun m : Fin N ↦ (2 * Complex.I) * (pathMomentum N m : ℂ)) := by
  ext j m; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  set c : ℂ := ((Real.sqrt (∑ k : Fin N, Complex.normSq (pathEigenmode N m k)) : ℂ)⁻¹)
  have hcol : ∑ k : Fin N,
      antiSymmAdjMatrix (Digraph.orientedPath N) ℂ j k * pathUnitaryMatrix N k m =
      c * (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ *ᵥ pathEigenmode N m) j := by
    simp only [pathUnitaryMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcol, mulVec_antiSymmAdjMatrix_orientedPath_pathEigenmode N m, Pi.smul_apply, smul_eq_mul,
    pathUnitaryMatrix_apply]; ring
theorem conjTranspose_mul_antiSymmAdjMatrix_orientedPath_mul (N : ℕ) :
    (pathUnitaryMatrix N)ᴴ * antiSymmAdjMatrix (Digraph.orientedPath N) ℂ * pathUnitaryMatrix N =
      Matrix.diagonal (fun m : Fin N ↦ (2 * Complex.I) * (pathMomentum N m : ℂ)) := by
  rw [Matrix.mul_assoc, antiSymmAdjMatrix_orientedPath_mul_pathUnitaryMatrix N,
    ← Matrix.mul_assoc, conjTranspose_pathUnitaryMatrix_mul_self N, Matrix.one_mul]

/-- Zero-mode characterization on `Digraph.orientedPath N`:
$\cos((m + 1) \pi / (N + 1)) = 0 \leftrightarrow 2 (m + 1) = N + 1$. -/
theorem pathMomentum_eq_zero_iff {N : ℕ} (m : Fin N) :
    pathMomentum N m = 0 ↔ 2 * (m.val + 1) = N + 1 := by
  have hθ := pathAngle_mem_Ioo N m; have hNne : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  change Real.cos (pathAngle N m) = 0 ↔ _
  rw [← Real.cos_pi_div_two, Real.strictAntiOn_cos.injOn.eq_iff ⟨hθ.1.le, hθ.2.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; unfold pathAngle
  refine ⟨fun h ↦ by exact_mod_cast (show 2 * ((m.val + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) by
    field_simp [hNne] at h; linarith), fun h ↦ ?_⟩
  have hR : 2 * ((m.val + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hmne : (((m.val + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [← hR]; field_simp [hmne]

/-- Kernel dimension and co-rank parity formulas for `Digraph.orientedPath N`. -/
theorem finrank_ker_antiSymmAdjMatrix_orientedPath (N : ℕ) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker =
      if Odd N then 1 else 0 := by
  classical
  rw [finrank_ker_eq_card_zero_of_unitary_diag (conjTranspose_pathUnitaryMatrix_mul_self N)
    (conjTranspose_mul_antiSymmAdjMatrix_orientedPath_mul N)]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hiff (m : Fin N) :
      (2 * Complex.I) * (pathMomentum N m : ℂ) = 0 ↔ 2 * (m.val + 1) = N + 1 := by
    rw [mul_eq_zero, or_iff_right h2I, Complex.ofReal_eq_zero, pathMomentum_eq_zero_iff]
  split_ifs with hOdd
  · obtain ⟨k, rfl⟩ := hOdd; let m₀ : Fin (2 * k + 1) := ⟨k, by omega⟩
    have hset : (Finset.univ.filter fun m : Fin (2 * k + 1) ↦
        (2 * Complex.I) * (pathMomentum (2 * k + 1) m : ℂ) = 0) = {m₀} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.mem_singleton,
        Fin.ext_iff, m₀]; omega
    rw [hset, Finset.card_singleton]
  · rw [Nat.not_odd_iff_even] at hOdd; obtain ⟨k, rfl⟩ := hOdd
    have hset : (Finset.univ.filter fun m : Fin (k + k) ↦
        (2 * Complex.I) * (pathMomentum (k + k) m : ℂ) = 0) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, Finset.notMem_empty,
        iff_false]; omega
    rw [hset, Finset.card_empty]
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_real (N : ℕ) :
    Module.finrank ℝ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℝ)).ker =
      if Odd N then 1 else 0 := by
  rw [← finrank_ker_antiSymmAdjMatrix_complex_eq_real, finrank_ker_antiSymmAdjMatrix_orientedPath]
theorem sub_rank_antiSymmAdjMatrix_orientedPath (N : ℕ) :
    N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ).rank = if Odd N then 1 else 0 := by
  simpa only [Fintype.card_fin] using
    (sub_rank_eq_finrank_ker_toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).trans
      (finrank_ker_antiSymmAdjMatrix_orientedPath N)
theorem sub_rank_antiSymmAdjMatrix_orientedPath_real (N : ℕ) :
    N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℝ).rank = if Odd N then 1 else 0 := by
  rw [← rank_antiSymmAdjMatrix_complex_eq_real, sub_rank_antiSymmAdjMatrix_orientedPath]
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_of_odd {N : ℕ} (hOdd : Odd N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker = 1 := by
  rw [finrank_ker_antiSymmAdjMatrix_orientedPath N, ite_eq_left_iff.mpr fun h ↦ absurd hOdd h]
theorem sub_rank_antiSymmAdjMatrix_orientedPath_of_odd {N : ℕ} (hOdd : Odd N) :
    N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ).rank = 1 := by
  rw [sub_rank_antiSymmAdjMatrix_orientedPath N, ite_eq_left_iff.mpr fun h ↦ absurd hOdd h]
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_of_even {N : ℕ} (hEven : Even N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker = 0 := by
  rw [finrank_ker_antiSymmAdjMatrix_orientedPath N,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hEven)]
theorem sub_rank_antiSymmAdjMatrix_orientedPath_of_even {N : ℕ} (hEven : Even N) :
    N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ).rank = 0 := by
  rw [sub_rank_antiSymmAdjMatrix_orientedPath N,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hEven)]

/-! ### 4. Lower Bounds, Special-Parity Equalities, and Universal Upper Bounds -/

/-- First-Betti lower bound $\beta_1(G) \le |V| - \mathrm{rank}\,A_{\mathrm{as}}(D_{\mathrm{c}})$
and $\mathbb{Z}$-Euler form ($N \ge 3$). -/
theorem cyclomaticNumber_le_sub_rank_antiSymmAdjMatrix_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    (SimpleGraph.cycleGraph N).cyclomaticNumber ≤
      N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ).rank := by
  rw [cyclomaticNumber_cycleGraph hN, sub_rank_antiSymmAdjMatrix_directedCycle hN]
  split_ifs <;> omega
theorem cyclomaticNumber_le_sub_rank_antiSymmAdjMatrix_directedCycle_real {N : ℕ} (hN : 3 ≤ N) :
    (SimpleGraph.cycleGraph N).cyclomaticNumber ≤
      N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℝ).rank := by
  rw [← rank_antiSymmAdjMatrix_complex_eq_real]
  exact cyclomaticNumber_le_sub_rank_antiSymmAdjMatrix_directedCycle hN
theorem euler_lower_bound_finrank_ker_antiSymmAdjMatrix_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    (1 : ℤ) - (N : ℤ) + ((SimpleGraph.cycleGraph N).edgeFinset.card : ℤ) ≤
      (Module.finrank ℂ
        (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker : ℤ) := by
  rw [card_edgeFinset_cycleGraph hN, finrank_ker_antiSymmAdjMatrix_directedCycle hN]
  split_ifs <;> omega
theorem euler_lower_bound_finrank_ker_antiSymmAdjMatrix_directedCycle_real {N : ℕ} (hN : 3 ≤ N) :
    (1 : ℤ) - (N : ℤ) + ((SimpleGraph.cycleGraph N).edgeFinset.card : ℤ) ≤
      (Module.finrank ℝ
        (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℝ)).ker : ℤ) := by
  rw [← finrank_ker_antiSymmAdjMatrix_complex_eq_real]
  exact euler_lower_bound_finrank_ker_antiSymmAdjMatrix_directedCycle hN

/-- First-Betti lower bound $\beta_1(G) \le |V| - \mathrm{rank}\,A_{\mathrm{as}}(D_{\mathrm{p}})$
and $\mathbb{Z}$-Euler form ($N \ge 2$). -/
theorem cyclomaticNumber_le_sub_rank_antiSymmAdjMatrix_orientedPath {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).cyclomaticNumber ≤
      N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ).rank := by
  have hc := (connected_pathGraph_of_one_le (by omega : 1 ≤ N)).cyclomaticNumber_add_card_verts
  rw [Fintype.card_fin, card_edgeFinset_pathGraph N] at hc
  rw [sub_rank_antiSymmAdjMatrix_orientedPath N]; split_ifs <;> omega
theorem cyclomaticNumber_le_sub_rank_antiSymmAdjMatrix_orientedPath_real {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).cyclomaticNumber ≤
      N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℝ).rank := by
  rw [← rank_antiSymmAdjMatrix_complex_eq_real]
  exact cyclomaticNumber_le_sub_rank_antiSymmAdjMatrix_orientedPath hN
theorem euler_lower_bound_finrank_ker_antiSymmAdjMatrix_orientedPath {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℤ) - (N : ℤ) + ((SimpleGraph.pathGraph N).edgeFinset.card : ℤ) ≤
      (Module.finrank ℂ
        (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker : ℤ) := by
  rw [card_edgeFinset_pathGraph N, finrank_ker_antiSymmAdjMatrix_orientedPath N]
  split_ifs <;> omega
theorem euler_lower_bound_finrank_ker_antiSymmAdjMatrix_orientedPath_real {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℤ) - (N : ℤ) + ((SimpleGraph.pathGraph N).edgeFinset.card : ℤ) ≤
      (Module.finrank ℝ
        (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℝ)).ker : ℤ) := by
  rw [← finrank_ker_antiSymmAdjMatrix_complex_eq_real]
  exact euler_lower_bound_finrank_ker_antiSymmAdjMatrix_orientedPath hN

/-- Exact Betti-sum identity $|V| - \mathrm{rank}\,A_{\mathrm{as}}(D_{\mathrm{c}}) =
\beta_0(G) + \beta_1(G)$ and $\mathbb{Z}$-Euler form for even $N \ge 3$. -/
theorem sub_rank_antiSymmAdjMatrix_directedCycle_eq_betti_sum {N : ℕ} (hN : 3 ≤ N)
    (hEven : Even N) : N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ).rank =
      bettiZero (SimpleGraph.cycleGraph N) + (SimpleGraph.cycleGraph N).cyclomaticNumber := by
  rw [sub_rank_antiSymmAdjMatrix_directedCycle_of_even hN hEven, bettiZero_cycleGraph hN,
    cyclomaticNumber_cycleGraph hN]
theorem sub_rank_antiSymmAdjMatrix_directedCycle_real_eq_betti_sum {N : ℕ} (hN : 3 ≤ N)
    (hEven : Even N) : N - (antiSymmAdjMatrix (Digraph.directedCycle N) ℝ).rank =
      bettiZero (SimpleGraph.cycleGraph N) + (SimpleGraph.cycleGraph N).cyclomaticNumber := by
  rw [← rank_antiSymmAdjMatrix_complex_eq_real]
  exact sub_rank_antiSymmAdjMatrix_directedCycle_eq_betti_sum hN hEven
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_int_eq_euler {N : ℕ} (hN : 3 ≤ N)
    (hEven : Even N) :
    (Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker : ℤ) =
      (2 : ℤ) - (N : ℤ) + ((SimpleGraph.cycleGraph N).edgeFinset.card : ℤ) := by
  rw [finrank_ker_antiSymmAdjMatrix_directedCycle_of_even hN hEven, card_edgeFinset_cycleGraph hN]
  omega

/-- Exact Betti-sum identity $|V| - \mathrm{rank}\,A_{\mathrm{as}}(D_{\mathrm{p}}) =
\beta_0(G) + \beta_1(G)$ and $\mathbb{Z}$-Euler form for odd $N \ge 2$. -/
theorem sub_rank_antiSymmAdjMatrix_orientedPath_eq_betti_sum {N : ℕ} (hN : 2 ≤ N)
    (hOdd : Odd N) :
    N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ).rank =
      bettiZero (SimpleGraph.pathGraph N) + (SimpleGraph.pathGraph N).cyclomaticNumber := by
  rw [sub_rank_antiSymmAdjMatrix_orientedPath_of_odd hOdd, bettiZero_pathGraph (by omega),
    cyclomaticNumber_pathGraph N, add_zero]
theorem sub_rank_antiSymmAdjMatrix_orientedPath_real_eq_betti_sum {N : ℕ} (hN : 2 ≤ N)
    (hOdd : Odd N) : N - (antiSymmAdjMatrix (Digraph.orientedPath N) ℝ).rank =
      bettiZero (SimpleGraph.pathGraph N) + (SimpleGraph.pathGraph N).cyclomaticNumber := by
  rw [← rank_antiSymmAdjMatrix_complex_eq_real]
  exact sub_rank_antiSymmAdjMatrix_orientedPath_eq_betti_sum hN hOdd
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_int_eq_euler {N : ℕ} (hN : 2 ≤ N)
    (hOdd : Odd N) :
    (Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker : ℤ) =
      (2 : ℤ) - (N : ℤ) + ((SimpleGraph.pathGraph N).edgeFinset.card : ℤ) := by
  rw [finrank_ker_antiSymmAdjMatrix_orientedPath_of_odd hOdd, card_edgeFinset_pathGraph N]; omega

/-- Universal 1D upper bound $\dim \ker A_{\mathrm{as}}(G) \le \beta_0(G) + \beta_1(G) =
2 - |V| + |E|$ for `Digraph.directedCycle N` ($N \ge 3$) and `Digraph.orientedPath N`
($N \ge 2$). -/
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_le_betti_sum {N : ℕ} (hN : 3 ≤ N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker ≤
      bettiZero (SimpleGraph.cycleGraph N) + (SimpleGraph.cycleGraph N).cyclomaticNumber := by
  rw [finrank_ker_antiSymmAdjMatrix_directedCycle hN, bettiZero_cycleGraph hN,
    cyclomaticNumber_cycleGraph hN]; split_ifs <;> omega
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_real_le_betti_sum {N : ℕ} (hN : 3 ≤ N) :
    Module.finrank ℝ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℝ)).ker ≤
      bettiZero (SimpleGraph.cycleGraph N) + (SimpleGraph.cycleGraph N).cyclomaticNumber := by
  rw [← finrank_ker_antiSymmAdjMatrix_complex_eq_real]
  exact finrank_ker_antiSymmAdjMatrix_directedCycle_le_betti_sum hN
theorem finrank_ker_antiSymmAdjMatrix_directedCycle_int_le_euler {N : ℕ} (hN : 3 ≤ N) :
    (Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.directedCycle N) ℂ)).ker : ℤ) ≤
      (2 : ℤ) - (N : ℤ) + ((SimpleGraph.cycleGraph N).edgeFinset.card : ℤ) := by
  rw [finrank_ker_antiSymmAdjMatrix_directedCycle hN, card_edgeFinset_cycleGraph hN]
  split_ifs <;> omega
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_le_betti_sum {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker ≤
      bettiZero (SimpleGraph.pathGraph N) + (SimpleGraph.pathGraph N).cyclomaticNumber := by
  rw [finrank_ker_antiSymmAdjMatrix_orientedPath N, bettiZero_pathGraph (by omega),
    cyclomaticNumber_pathGraph N]; split_ifs <;> omega
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_real_le_betti_sum {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℝ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℝ)).ker ≤
      bettiZero (SimpleGraph.pathGraph N) + (SimpleGraph.pathGraph N).cyclomaticNumber := by
  rw [← finrank_ker_antiSymmAdjMatrix_complex_eq_real]
  exact finrank_ker_antiSymmAdjMatrix_orientedPath_le_betti_sum hN
theorem finrank_ker_antiSymmAdjMatrix_orientedPath_int_le_euler {N : ℕ} (hN : 2 ≤ N) :
    (Module.finrank ℂ (Matrix.toLin' (antiSymmAdjMatrix (Digraph.orientedPath N) ℂ)).ker : ℤ) ≤
      (2 : ℤ) - (N : ℤ) + ((SimpleGraph.pathGraph N).edgeFinset.card : ℤ) := by
  rw [finrank_ker_antiSymmAdjMatrix_orientedPath N, card_edgeFinset_pathGraph N]
  split_ifs <;> omega

end Papers.arxiv_2311_11320

end
