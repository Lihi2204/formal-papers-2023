module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integer or Irrational Laplacian Eigenvalues and Minimal `λ`-Soft Graphs

Formalizes Section 2.1 (`ck.tex:260-316`) and Section 6.1 (`ck.tex:1024-1046`) of Caputo and
Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`).

## Main declarations

- `isLapEigenvalue_iff_isRoot_charpoly`: characteristic-polynomial root characterization of
  `IsLapEigenvalue`.
- `exists_int_eigenvector_of_int_eigenvalue`, `exists_int_lapMatrix_eigenvector`: Theorem 2.8
  (`ck.tex:267-276`), integer Laplacian eigenvalues admit nonzero integer eigenvectors.
- `rational_root_dvd_coeff_zero_and_leadingCoeff`: Lemma 2.9 (`ck.tex:285-291`), Rational Root
  Lemma for integer polynomials.
- `int_or_irrational_of_isLapEigenvalue`: Theorem 2.10 (`\label{eintirra}`, `ck.tex:295-309`),
  every eigenvalue of a graph Laplacian is either an integer or irrational.
- `IsLambdaGraph`, `IsLambdaSoftGraph`, `IsLambdaMinimal`, `IsLambdaSoftMinimal`: Definitions
  6.1-6.3 (`ck.tex:1029-1041`).
- `exists_isLambdaMinimal_of_isLambdaGraph`, `exists_isLambdaSoftMinimal_of_isLambdaSoftGraph`,
  `Connected.three_le_card_of_isLambdaSoftGraph`: existence of minimal connected `λ`-graphs and
  `λ`-soft graphs (`ck.tex:1042`) and `|V| ≥ 3` lower bound for connected `λ`-soft graphs.

## Source correspondence

- `ck.tex:267-309` (Theorem 2.8, Lemma 2.9, `\label{eintirra}`):
  `exists_int_eigenvector_of_int_eigenvalue`, `rational_root_dvd_coeff_zero_and_leadingCoeff`,
  `int_or_irrational_of_isLapEigenvalue`.
- `ck.tex:1029-1042` (Definitions 6.1-6.3): `IsLambdaGraph`,
  `IsLambdaSoftGraph`, `IsLambdaMinimal`, `IsLambdaSoftMinimal`,
  `exists_isLambdaMinimal_of_isLambdaGraph`, `exists_isLambdaSoftMinimal_of_isLambdaSoftGraph`,
  `Connected.three_le_card_of_isLambdaSoftGraph`.
-/

public section

open scoped Matrix BigOperators Polynomial SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Section 2.1: Integer Eigenvectors and Eigenvalues Are Integers or Irrationals -/

section IntegralityAndIrrationality

variable {V : Type*} [Fintype V]

private lemma scalar_mulVec {R : Type*} [CommRing R] [DecidableEq V] (c : R) (x : V → R) :
    Matrix.scalar V c *ᵥ x = c • x := by
  rw [Matrix.scalar_apply]
  ext v
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- Equivalence between `IsLapEigenvalue G lam` and `lam` being a root of
`(G.lapMatrix ℝ).charpoly`. -/
theorem isLapEigenvalue_iff_isRoot_charpoly [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ} :
    IsLapEigenvalue G lam ↔ (G.lapMatrix ℝ).charpoly.IsRoot lam := by
  rw [isLapEigenvalue_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ ?_
  rw [isLapEigenvector_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero, eq_comm]

/-- Theorem 2.8 (`ck.tex:267-276`): if an integer `m : ℤ` is an eigenvalue of `G.lapMatrix ℝ`, then
there exists a nonzero integer eigenvector `z : V → ℤ` satisfying `G.lapMatrix ℤ *ᵥ z = m • z`
(whose real cast is a real Laplacian eigenvector for `m`). -/
theorem exists_int_eigenvector_of_int_eigenvalue (G : SimpleGraph V)
    {m : ℤ} (hm : IsLapEigenvalue G (m : ℝ)) :
    ∃ z : V → ℤ, z ≠ 0 ∧ (let _ := Classical.decEq V; let _ := Classical.decRel G.Adj;
      G.lapMatrix ℤ *ᵥ z = m • z) ∧
      IsLapEigenvector G (m : ℝ) (fun v ↦ (z v : ℝ)) := by
  classical
  have hroot : (G.lapMatrix ℝ).charpoly.IsRoot (m : ℝ) :=
    (isLapEigenvalue_iff_isRoot_charpoly G).mp hm
  have hmapR : (G.lapMatrix ℚ).map (algebraMap ℚ ℝ) = G.lapMatrix ℝ := by
    ext i j
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply, map_sub]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij, map_zero, zero_sub]
      split_ifs <;> simp
  have hrootQ : (G.lapMatrix ℚ).charpoly.IsRoot (m : ℚ) := by
    have heval : Polynomial.eval (m : ℝ) ((G.lapMatrix ℚ).map (algebraMap ℚ ℝ)).charpoly = 0 := by
      rwa [hmapR]
    rw [Matrix.charpoly_map, Polynomial.eval_map] at heval
    have hcast : (algebraMap ℚ ℝ) (Polynomial.eval (m : ℚ) (G.lapMatrix ℚ).charpoly) = 0 := by
      rw [Polynomial.eval_eq_sum_range]
      simp only [Polynomial.eval₂_eq_sum_range, eq_ratCast] at heval
      simpa [Polynomial.eval_eq_sum_range] using heval
    exact (map_eq_zero_iff (algebraMap ℚ ℝ) (RingHom.injective _)).mp hcast
  have hdetQ : (Matrix.scalar V (m : ℚ) - G.lapMatrix ℚ).det = 0 := by
    rwa [← Matrix.eval_charpoly]
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hy_eig : G.lapMatrix ℚ *ᵥ y = (m : ℚ) • y := by
    rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at hy
    exact hy.symm
  let D : ℕ := ∏ v : V, (y v).den
  have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (y v).pos
  let z : V → ℤ := fun v ↦ ((D : ℚ) * y v).num
  have hz_cast : ∀ v : V, (z v : ℚ) = (D : ℚ) * y v := by
    intro v
    obtain ⟨k, hk⟩ : (y v).den ∣ D :=
      Finset.dvd_prod_of_mem (fun u ↦ (y u).den) (Finset.mem_univ v)
    have hq : (D : ℚ) * y v = ((k : ℤ) * (y v).num : ℤ) := by
      have hy_div : y v = ((y v).num : ℚ) / ((y v).den : ℚ) := (Rat.num_div_den (y v)).symm
      have hden_ne : ((y v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y v).den_nz
      calc (D : ℚ) * y v
          = (((y v).den * k : ℕ) : ℚ) * (((y v).num : ℚ) / ((y v).den : ℚ)) := by
              rw [← hk, ← hy_div]
        _ = ((k : ℤ) * (y v).num : ℤ) := by
              push_cast
              field_simp [hden_ne]
    have hnum : z v = (k : ℤ) * (y v).num := by
      dsimp [z]
      rw [hq, Rat.num_intCast]
    rw [hnum, hq]
  have hz0 : z ≠ 0 := by
    intro hz
    apply hy0
    funext v
    have hv : (z v : ℚ) = 0 := by simp [hz]
    rw [hz_cast] at hv
    exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hz_eq : G.lapMatrix ℤ *ᵥ z = m • z := by
    ext v
    have hqv : (G.lapMatrix ℚ *ᵥ fun u ↦ (z u : ℚ)) v = ((m : ℚ) • fun u ↦ (z u : ℚ)) v := by
      have hfun : (fun u ↦ (z u : ℚ)) = (D : ℚ) • y := by
        funext u; simp [hz_cast]
      rw [hfun, Matrix.mulVec_smul, hy_eig, smul_comm]
    simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hqv ⊢
    exact_mod_cast hqv
  refine ⟨z, hz0, ?_, ?_⟩
  · convert hz_eq
  · rw [isLapEigenvector_iff]
    refine ⟨fun hR ↦ hz0 ?_, ?_⟩
    · funext v
      have hv : (z v : ℝ) = 0 := congr_fun hR v
      exact Int.cast_eq_zero.mp hv
    · ext v
      have hzv := congr_fun hz_eq v
      simp only [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hzv ⊢
      exact_mod_cast hzv

/-- Explicit matrix-form specialization of `exists_int_eigenvector_of_int_eigenvalue`. -/
theorem exists_int_lapMatrix_eigenvector [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℤ} (hm : IsLapEigenvalue G (m : ℝ)) :
    ∃ z : V → ℤ, z ≠ 0 ∧ G.lapMatrix ℤ *ᵥ z = m • z ∧
      IsLapEigenvector G (m : ℝ) (fun v ↦ (z v : ℝ)) := by
  obtain ⟨z, hz0, hzeq, hzR⟩ := exists_int_eigenvector_of_int_eigenvalue G hm
  refine ⟨z, hz0, ?_, hzR⟩
  convert hzeq

/-- Lemma 2.9 (`ck.tex:285-291`, Rational Root Lemma): if `P : ℤ[X]` vanishes at `p / q` with
`q ≠ 0` and `IsCoprime p q`, then `p ∣ P.coeff 0` and `q ∣ P.leadingCoeff`. -/
theorem rational_root_dvd_coeff_zero_and_leadingCoeff (P : ℤ[X]) {p q : ℤ}
    (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hroot : Polynomial.aeval ((p : ℚ) / (q : ℚ)) P = 0) :
    p ∣ P.coeff 0 ∧ q ∣ P.leadingCoeff := by
  by_cases hP : P = 0
  · subst hP; simp
  set n := P.natDegree
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hsumQ : ∑ i ∈ Finset.range (n + 1),
      (P.coeff i : ℚ) * (p : ℚ) ^ i * (q : ℚ) ^ (n - i) = 0 := by
    have hev : ∑ i ∈ Finset.range (n + 1), (P.coeff i : ℚ) * ((p : ℚ) / (q : ℚ)) ^ i = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, n] using hroot
    have hmul := congr_arg (· * (q : ℚ) ^ n) hev
    simp only [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (q : ℚ) ^ n = (q : ℚ) ^ i * (q : ℚ) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [div_pow, hpow]
    field_simp [hqQ]
  have hsumZ : ∑ i ∈ Finset.range (n + 1), P.coeff i * p ^ i * q ^ (n - i) = 0 := by
    exact_mod_cast hsumQ
  constructor
  · have hsplit := Finset.sum_range_succ' (fun i ↦ P.coeff i * p ^ i * q ^ (n - i)) n
    rw [hsumZ] at hsplit
    simp only [pow_zero, mul_one, Nat.sub_zero] at hsplit
    have hdvd_sum : p ∣ ∑ k ∈ Finset.range n,
        P.coeff (k + 1) * p ^ (k + 1) * q ^ (n - (k + 1)) := by
      refine Finset.dvd_sum fun k _ ↦ ?_
      exact ⟨P.coeff (k + 1) * p ^ k * q ^ (n - (k + 1)), by ring⟩
    obtain ⟨c, hc⟩ := hdvd_sum
    have hmul_dvd : p ∣ P.coeff 0 * q ^ n := ⟨-c, by linarith⟩
    exact (hcop.pow_right).dvd_of_dvd_mul_right hmul_dvd
  · have hsplit := Finset.sum_range_succ (fun i ↦ P.coeff i * p ^ i * q ^ (n - i)) n
    rw [hsumZ] at hsplit
    simp only [Nat.sub_self, pow_zero, mul_one] at hsplit
    have hdvd_sum : q ∣ ∑ k ∈ Finset.range n, P.coeff k * p ^ k * q ^ (n - k) := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      obtain ⟨r, hr⟩ : ∃ r, n - k = r + 1 := ⟨n - k - 1, by omega⟩
      rw [hr]
      exact ⟨P.coeff k * p ^ k * q ^ r, by ring⟩
    obtain ⟨c, hc⟩ := hdvd_sum
    have hmul_dvd : q ∣ P.leadingCoeff * p ^ n := by
      refine ⟨-c, ?_⟩
      rw [Polynomial.leadingCoeff]
      change P.coeff n * p ^ n = q * (-c)
      linarith
    exact (hcop.symm.pow_right).dvd_of_dvd_mul_right hmul_dvd

/-- Theorem 2.10 (`\label{eintirra}`, `ck.tex:295-309`): every eigenvalue of the combinatorial
Laplacian `G.lapMatrix ℝ` of a finite simple graph is either an integer or irrational. -/
theorem int_or_irrational_of_isLapEigenvalue (G : SimpleGraph V) {lam : ℝ}
    (hlam : IsLapEigenvalue G lam) :
    (∃ m : ℤ, lam = (m : ℝ)) ∨ Irrational lam := by
  classical
  by_cases hirr : Irrational lam
  · exact Or.inr hirr
  · left
    rw [irrational_iff_ne_rational] at hirr
    push Not at hirr
    obtain ⟨a, b, hb, rfl⟩ := hirr
    let r : ℚ := (a : ℚ) / (b : ℚ)
    have hlam_eq : (a : ℝ) / (b : ℝ) = (r : ℝ) := by simp [r]
    rw [hlam_eq] at hlam ⊢
    have hrootR : (G.lapMatrix ℝ).charpoly.IsRoot (r : ℝ) :=
      (isLapEigenvalue_iff_isRoot_charpoly G).mp hlam
    let P : ℤ[X] := (G.lapMatrix ℤ).charpoly
    have hP_monic : P.Monic := Matrix.charpoly_monic (G.lapMatrix ℤ)
    have hmapR : (G.lapMatrix ℤ).map (Int.castRingHom ℝ) = G.lapMatrix ℝ := by
      ext i j
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply, map_sub]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Matrix.diagonal_apply_ne _ hij, map_zero, zero_sub]
        split_ifs <;> simp
    have haevalQ : Polynomial.aeval ((r.num : ℚ) / (r.den : ℚ)) P = 0 := by
      rw [Rat.num_div_den]
      have hevalR : Polynomial.eval (r : ℝ) (P.map (Int.castRingHom ℝ)) = 0 := by
        have hcp : P.map (Int.castRingHom ℝ) = (G.lapMatrix ℝ).charpoly := by
          rw [← hmapR, Matrix.charpoly_map]
        rw [hcp]
        exact hrootR
      have hcast : ((Polynomial.aeval r P : ℚ) : ℝ) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hevalR
        push_cast
        simpa using hevalR
      exact Rat.cast_eq_zero.mp hcast
    have hcop : IsCoprime r.num (r.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact r.reduced
    have hden_ne : (r.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hdvd : (r.den : ℤ) ∣ P.leadingCoeff :=
      (rational_root_dvd_coeff_zero_and_leadingCoeff P hden_ne hcop haevalQ).2
    rw [hP_monic.leadingCoeff] at hdvd
    have hden_one : r.den = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd)
    refine ⟨r.num, ?_⟩
    have hr_int : r = (r.num : ℚ) := by
      have := Rat.num_div_den r
      rw [hden_one, Nat.cast_one, div_one] at this
      exact this.symm
    exact_mod_cast hr_int

end IntegralityAndIrrationality

/-! ### Section 6.1: `λ`-Graphs, `λ`-Soft Graphs, and Inclusion-Minimal Soft Graphs -/

section LambdaSoftAndMinimal

variable {V : Type*} [Fintype V]

/-- Definition 6.1 (`ck.tex:1029-1032`): a graph `G` is a `λ`-graph if it affords a Laplacian
eigenvector for eigenvalue `lam`. -/
def IsLambdaGraph (G : SimpleGraph V) (lam : ℝ) : Prop :=
  ∃ x : V → ℝ, IsLapEigenvector G lam x

theorem isLambdaGraph_def (G : SimpleGraph V) (lam : ℝ) :
    IsLambdaGraph G lam = (∃ x : V → ℝ, IsLapEigenvector G lam x) := by
  unfold IsLambdaGraph; rfl

@[simp]
theorem isLambdaGraph_iff_isLapEigenvalue (G : SimpleGraph V) {lam : ℝ} :
    IsLambdaGraph G lam ↔ IsLapEigenvalue G lam := by
  rw [isLambdaGraph_def, isLapEigenvalue_def]

/-- Definition 6.2 (`ck.tex:1033-1036`): a graph `G` is `λ`-soft if it affords a Laplacian
eigenvector `x` for `lam` with at least one zero component `x v = 0`. -/
def IsLambdaSoftGraph (G : SimpleGraph V) (lam : ℝ) : Prop :=
  ∃ x : V → ℝ, IsLapEigenvector G lam x ∧ ∃ v : V, x v = 0

theorem isLambdaSoftGraph_def (G : SimpleGraph V) (lam : ℝ) :
    IsLambdaSoftGraph G lam = (∃ x : V → ℝ, IsLapEigenvector G lam x ∧ ∃ v : V, x v = 0) := by
  unfold IsLambdaSoftGraph; rfl

@[simp]
theorem isLambdaSoftGraph_iff (G : SimpleGraph V) {lam : ℝ} :
    IsLambdaSoftGraph G lam ↔ ∃ x : V → ℝ, IsLapEigenvector G lam x ∧ ∃ v : V, x v = 0 := by
  rw [isLambdaSoftGraph_def]

/-- `G` is `λ`-soft if and only if `G` possesses at least one soft node for `lam`. -/
theorem isLambdaSoftGraph_iff_exists_isSoftNode (G : SimpleGraph V) {lam : ℝ} :
    IsLambdaSoftGraph G lam ↔ ∃ s : V, IsSoftNode G lam s := by
  simp only [isLambdaSoftGraph_iff, isSoftNode_iff]
  exact ⟨fun ⟨x, hx, s, hxs⟩ ↦ ⟨s, x, hx, hxs⟩, fun ⟨s, x, hx, hxs⟩ ↦ ⟨x, hx, s, hxs⟩⟩

/-- Every `λ`-soft graph is a `λ`-graph. -/
theorem IsLambdaSoftGraph.isLambdaGraph {G : SimpleGraph V} {lam : ℝ}
    (h : IsLambdaSoftGraph G lam) : IsLambdaGraph G lam := by
  rcases (isLambdaSoftGraph_iff G).mp h with ⟨x, hx, _⟩
  exact (isLambdaGraph_iff_isLapEigenvalue G).mpr ((isLapEigenvalue_iff G).mpr ⟨x, hx⟩)

/-- `IsLambdaSoftGraph` is invariant under graph isomorphism. -/
theorem IsLambdaSoftGraph.of_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) {lam : ℝ} (h : IsLambdaSoftGraph G lam) : IsLambdaSoftGraph H lam := by
  rcases (isLambdaSoftGraph_iff G).mp h with ⟨x, hx, v, hxv⟩
  exact (isLambdaSoftGraph_iff H).mpr ⟨x ∘ e, hx.comp_iso e, e.symm v, by simp [hxv]⟩

/-- Definition 6.3 (`ck.tex:1037-1041`): a connected graph `G` is `λ`-minimal if `G` is a
connected `λ`-graph and no proper connected subgraph `H < ⊤` of `G` is a `λ`-graph. -/
def IsLambdaMinimal (G : SimpleGraph V) (lam : ℝ) : Prop :=
  G.Connected ∧ IsLambdaGraph G lam ∧
    ∀ H : G.Subgraph, H ≠ ⊤ →
      ∀ [Fintype H.verts], H.coe.Connected → ¬ IsLambdaGraph H.coe lam

theorem isLambdaMinimal_def (G : SimpleGraph V) (lam : ℝ) :
    IsLambdaMinimal G lam = (G.Connected ∧ IsLambdaGraph G lam ∧
      ∀ H : G.Subgraph, H ≠ ⊤ →
        ∀ [Fintype H.verts], H.coe.Connected → ¬ IsLambdaGraph H.coe lam) := by
  unfold IsLambdaMinimal; rfl

@[simp]
theorem isLambdaMinimal_iff (G : SimpleGraph V) {lam : ℝ} :
    IsLambdaMinimal G lam ↔ G.Connected ∧ IsLambdaGraph G lam ∧
      ∀ H : G.Subgraph, H ≠ ⊤ →
        ∀ [Fintype H.verts], H.coe.Connected → ¬ IsLambdaGraph H.coe lam := by
  rw [isLambdaMinimal_def]

/-- Minimal `λ`-soft graph (`ck.tex:1026, 1568-1595`): a connected `λ`-soft graph `G` containing
no proper connected `λ`-soft subgraph `H < ⊤`. -/
def IsLambdaSoftMinimal (G : SimpleGraph V) (lam : ℝ) : Prop :=
  G.Connected ∧ IsLambdaSoftGraph G lam ∧
    ∀ H : G.Subgraph, H ≠ ⊤ →
      ∀ [Fintype H.verts], H.coe.Connected → ¬ IsLambdaSoftGraph H.coe lam

theorem isLambdaSoftMinimal_def (G : SimpleGraph V) (lam : ℝ) :
    IsLambdaSoftMinimal G lam = (G.Connected ∧ IsLambdaSoftGraph G lam ∧
      ∀ H : G.Subgraph, H ≠ ⊤ →
        ∀ [Fintype H.verts], H.coe.Connected → ¬ IsLambdaSoftGraph H.coe lam) := by
  unfold IsLambdaSoftMinimal; rfl

@[simp]
theorem isLambdaSoftMinimal_iff (G : SimpleGraph V) {lam : ℝ} :
    IsLambdaSoftMinimal G lam ↔ G.Connected ∧ IsLambdaSoftGraph G lam ∧
      ∀ H : G.Subgraph, H ≠ ⊤ →
        ∀ [Fintype H.verts], H.coe.Connected → ¬ IsLambdaSoftGraph H.coe lam := by
  rw [isLambdaSoftMinimal_def]

private lemma card_verts_or_edges_lt_of_ne_top {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : G.Subgraph} (hH : H ≠ ⊤) [Fintype H.verts]
    [DecidableRel H.coe.Adj] :
    Fintype.card H.verts < Fintype.card V ∨
      (Fintype.card H.verts = Fintype.card V ∧ H.coe.edgeFinset.card < G.edgeFinset.card) := by
  classical
  by_cases hverts : H.verts = Set.univ
  · right
    have hcard : Fintype.card H.verts = Fintype.card V := by
      have heq : H.verts.toFinset = Finset.univ := by
        ext v; simp [hverts]
      rw [← Set.toFinset_card, heq, Finset.card_univ]
    refine ⟨hcard, ?_⟩
    have hadj_not : ¬ ∀ u v : V, G.Adj u v → H.Adj u v := by
      intro hall
      apply hH
      ext u v
      · simp [hverts]
      · exact ⟨fun h ↦ H.adj_sub h, fun h ↦ hall u v h⟩
    push Not at hadj_not
    obtain ⟨u₀, v₀, huvG, huvH⟩ := hadj_not
    let f : Sym2 H.verts → Sym2 V := Sym2.map Subtype.val
    have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
    have hmap_sub : H.coe.edgeFinset.map ⟨f, hf_inj⟩ ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he' ⊢
        exact H.adj_sub he'
    have hstrict : H.coe.edgeFinset.map ⟨f, hf_inj⟩ ⊂ G.edgeFinset := by
      refine ssubset_iff_subset_ne.mpr ⟨hmap_sub, fun heq ↦ ?_⟩
      have hmem : s(u₀, v₀) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huvG
      rw [← heq] at hmem
      rcases Finset.mem_map.mp hmem with ⟨e', he', hfe'⟩
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
        have hab : s((a : V), (b : V)) = s(u₀, v₀) := hfe'
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huvH he'
        · exact huvH (H.adj_symm he')
    simpa using Finset.card_lt_card hstrict
  · left
    have hsub : H.verts.toFinset ⊂ Finset.univ := by
      refine ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ hverts ?_⟩
      ext v
      have : v ∈ H.verts.toFinset := heq ▸ Finset.mem_univ v
      simpa using this
    simpa [Set.toFinset_card] using Finset.card_lt_card hsub

/-- General well-foundedness helper for isomorphism-invariant properties of connected subgraphs. -/
private lemma exists_minimal_connected_subgraph {G : SimpleGraph V}
    (Q : ∀ {W : Type _} [Fintype W], SimpleGraph W → Prop)
    (hQ_iso : ∀ {W₁ W₂ : Type _} [Fintype W₁] [Fintype W₂] {G₁ : SimpleGraph W₁}
      {G₂ : SimpleGraph W₂}, (G₁ ≃g G₂) → Q G₂ → Q G₁)
    (hconn : G.Connected) (hQG : Q G) :
    ∃ H : G.Subgraph, ∀ [Fintype H.verts], H.coe.Connected ∧ Q H.coe ∧
      ∀ K : H.coe.Subgraph, K ≠ ⊤ →
        ∀ [Fintype K.verts], K.coe.Connected → ¬ Q K.coe := by
  classical
  let size : G.Subgraph → ℕ := fun H ↦
    let _ := Fintype.ofFinite H.verts
    let _ := Classical.decRel H.coe.Adj
    Fintype.card H.verts * (G.edgeFinset.card + 1) + H.coe.edgeFinset.card
  let P : G.Subgraph → Prop := fun H ↦
    let _ := Fintype.ofFinite H.verts
    H.coe.Connected ∧ Q H.coe
  have htop : P ⊤ := by
    dsimp [P]
    let e : (⊤ : G.Subgraph).coe ≃g G := SimpleGraph.Subgraph.topIso
    exact ⟨e.symm.connected_iff.mp hconn, @hQ_iso _ _ (Fintype.ofFinite _) _ _ _ e hQG⟩
  let S : Set ℕ := {k | ∃ H : G.Subgraph, P H ∧ size H = k}
  have hS : S.Nonempty := ⟨size ⊤, ⊤, htop, rfl⟩
  obtain ⟨H₀, hPH₀, hmin⟩ := Nat.find_spec hS
  refine ⟨H₀, ?_⟩
  intro instFin
  have hsub : instFin = Fintype.ofFinite H₀.verts := Subsingleton.elim _ _
  subst hsub
  refine ⟨hPH₀.1, hPH₀.2, fun K hK _ hKconn hQK ↦ ?_⟩
  let K' : G.Subgraph :=
    { verts := {a : V | ∃ ha : a ∈ H₀.verts, (⟨a, ha⟩ : H₀.verts) ∈ K.verts}
      Adj := fun a b ↦ ∃ (ha : a ∈ H₀.verts) (hb : b ∈ H₀.verts), K.Adj ⟨a, ha⟩ ⟨b, hb⟩
      adj_sub := fun ⟨_, _, hadj⟩ ↦ H₀.adj_sub (K.adj_sub hadj)
      edge_vert := fun ⟨ha, _, hadj⟩ ↦ ⟨ha, K.edge_vert hadj⟩
      symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, K.adj_symm hadj⟩⟩ }
  let eK : K'.coe ≃g K.coe :=
    { toFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun v ↦ ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.Subgraph.coe_adj, K']
        exact ⟨fun h ↦ ⟨a.2.1, b.2.1, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
  have hPK' : P K' := by
    dsimp [P]
    exact ⟨eK.connected_iff.mpr hKconn, @hQ_iso _ _ (Fintype.ofFinite _) _ _ _ eK hQK⟩
  have hsize_lt : size K' < size H₀ := by
    dsimp [size]
    let _ := Fintype.ofFinite H₀.verts
    let _ := Fintype.ofFinite K'.verts
    let _ := Classical.decRel H₀.coe.Adj
    let _ := Classical.decRel K'.coe.Adj
    let _ := Classical.decRel K.coe.Adj
    have hcardV : Fintype.card K'.verts = Fintype.card K.verts := Fintype.card_congr eK.toEquiv
    have hcardE : K'.coe.edgeFinset.card = K.coe.edgeFinset.card := by
      refine Finset.card_bij (fun s _ ↦ Sym2.map eK s) ?_ ?_ ?_
      · intro s hs
        induction s using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs ⊢
          exact eK.map_rel_iff.mpr hs
      · intro s₁ _ s₂ _ heq
        exact Sym2.map.injective eK.injective heq
      · intro t ht
        refine ⟨Sym2.map eK.symm t, ?_, by simp [Sym2.map_map]⟩
        induction t using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at ht ⊢
          exact eK.symm.map_rel_iff.mpr ht
    have hK_le_G : K.coe.edgeFinset.card ≤ G.edgeFinset.card := by
      rw [← hcardE]
      let f : Sym2 K'.verts → Sym2 V := Sym2.map Subtype.val
      have hmap : K'.coe.edgeFinset.map ⟨f, Sym2.map.injective Subtype.val_injective⟩ ⊆
          G.edgeFinset := by
        intro s hs
        rcases Finset.mem_map.mp hs with ⟨s', hs', rfl⟩
        induction s' using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs' ⊢
          exact K'.adj_sub hs'
      calc K'.coe.edgeFinset.card
          = (K'.coe.edgeFinset.map ⟨f, Sym2.map.injective Subtype.val_injective⟩).card :=
              (Finset.card_map _).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card hmap
    rcases card_verts_or_edges_lt_of_ne_top hK with hlt | ⟨heq, hlt⟩
    · rw [hcardV, hcardE]
      have h1 : (Fintype.card K.verts + 1) * (G.edgeFinset.card + 1) ≤
          Fintype.card H₀.verts * (G.edgeFinset.card + 1) :=
        Nat.mul_le_mul_right _ hlt
      nlinarith
    · rw [hcardV, hcardE, heq]
      omega
  have hge : Nat.find hS ≤ size K' := Nat.find_min' hS ⟨K', hPK', rfl⟩
  omega

/-- Every connected `λ`-graph contains a `λ`-minimal connected subgraph (`ck.tex:1042`). -/
theorem exists_isLambdaMinimal_of_isLambdaGraph {G : SimpleGraph V} {lam : ℝ}
    (hconn : G.Connected) (hlam : IsLambdaGraph G lam) :
    ∃ H : G.Subgraph, ∀ [Fintype H.verts], IsLambdaMinimal H.coe lam := by
  obtain ⟨H, hH⟩ := exists_minimal_connected_subgraph
    (fun H' ↦ IsLambdaGraph H' lam)
    (fun e h ↦ (isLambdaGraph_iff_isLapEigenvalue _).mpr
      (((isLambdaGraph_iff_isLapEigenvalue _).mp h).of_iso e))
    hconn hlam
  exact ⟨H, fun [Fintype H.verts] ↦ (isLambdaMinimal_iff H.coe).mpr hH⟩

/-- Every connected `λ`-soft graph contains a `λ`-soft minimal connected subgraph. -/
theorem exists_isLambdaSoftMinimal_of_isLambdaSoftGraph {G : SimpleGraph V} {lam : ℝ}
    (hconn : G.Connected) (hlam : IsLambdaSoftGraph G lam) :
    ∃ H : G.Subgraph, ∀ [Fintype H.verts], IsLambdaSoftMinimal H.coe lam := by
  obtain ⟨H, hH⟩ := exists_minimal_connected_subgraph
    (fun H' ↦ IsLambdaSoftGraph H' lam)
    (fun e h ↦ h.of_iso e)
    hconn hlam
  exact ⟨H, fun [Fintype H.verts] ↦ (isLambdaSoftMinimal_iff H.coe).mpr hH⟩

/-- In any connected `λ`-soft graph, some soft node `s` has both a strictly positive neighbor and a
strictly negative neighbor in the same eigenvector, so `Fintype.card V ≥ 3`. -/
theorem Connected.three_le_card_of_isLambdaSoftGraph {G : SimpleGraph V}
    (hconn : G.Connected) {lam : ℝ} (hsoft : IsLambdaSoftGraph G lam) :
    3 ≤ Fintype.card V := by
  classical
  rcases (isLambdaSoftGraph_iff G).mp hsoft with ⟨x, hx, s₀, hxs₀⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, x w₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx.ne_zero (funext h)
  obtain ⟨p⟩ := hconn s₀ w₀
  have hex_edge : ∃ s u : V, G.Adj s u ∧ x s = 0 ∧ x u ≠ 0 := by
    clear hsoft
    induction p with
    | nil => exact absurd hxs₀ hw₀
    | @cons a b c hadj q ih =>
      by_cases hxb : x b = 0
      · exact ih hxb hw₀
      · exact ⟨a, b, hadj, hxs₀, hxb⟩
  obtain ⟨s, u, hadj_su, hxs, hxu⟩ := hex_edge
  obtain ⟨y, hy, hys, hyu_pos⟩ :
      ∃ y : V → ℝ, IsLapEigenvector G lam y ∧ y s = 0 ∧ 0 < y u := by
    rcases lt_or_gt_of_ne hxu with hneg | hpos
    · exact ⟨-x, hx.neg, by simp [hxs], by simp [hneg]⟩
    · exact ⟨x, hx, hxs, hpos⟩
  have hsum_nb : ∑ v ∈ G.neighborFinset s, y v = 0 := by
    have heq := hy.degree_mul_sub_sum_eq s
    rw [hys] at heq
    linarith
  have hu_mem : u ∈ G.neighborFinset s := (G.mem_neighborFinset s u).mpr hadj_su
  obtain ⟨v, hv_mem, hyv_neg⟩ : ∃ v ∈ G.neighborFinset s, y v < 0 := by
    by_contra h
    push Not at h
    have hge : y u ≤ ∑ w ∈ G.neighborFinset s, y w :=
      Finset.single_le_sum (fun w hw ↦ h w hw) hu_mem
    linarith
  have hsu : s ≠ u := G.ne_of_adj hadj_su
  have hsv : s ≠ v := G.ne_of_adj ((G.mem_neighborFinset s v).mp hv_mem)
  have huv : u ≠ v := fun h ↦ by subst h; linarith
  have hcard : ({s, u, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
    simp [hsu, hsv]
  calc 3 = ({s, u, v} : Finset V).card := hcard.symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

end LambdaSoftAndMinimal

end Papers.arxiv_2301_08369
