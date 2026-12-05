module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Golden–Thompson Inequality and Lie–Trotter Formula (`arXiv:2311.04686`)

This module proves the matrix-analytic foundation needed for the self-contained Ahlswede–Winter
i.i.d. Matrix Bernstein proof of Theorem 2 (`theo:RFF_approx_spectral`) in `MatrixBernstein.lean`,
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Log-majorization power-sum inequality** (`sum_pow_le_of_prod_le`) via Abel summation.
* **Real orthogonal Schur / Weyl dyadic trace power inequality** (`trace_mul_pow_two_pow_le`):
  `tr((X * Y)^{2^k}) ≤ tr(X^{2^k} * Y^{2^k})` for symmetric positive-definite `X, Y ∈ ℝ^{n × n}`.
* **Lie–Trotter product formula** (`tendsto_exp_div_mul_exp_div_pow`) under the `ℓ²` operator norm.
* **Golden–Thompson inequality** (`golden_thompson`):
  `tr(exp(A + B)) ≤ tr(exp A * exp B)` for all real symmetric `A, B ∈ ℝ^{n × n}`.
-/

public section

noncomputable section

open Real Filter Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2311_04686

/-! ### 1. Log-Majorization Power-Sum Inequality -/

section LogMajorization

/-- Abel summation lower bound: if `w : Fin n → ℝ` is antitone and nonnegative and the partial
sums `∑_{i < k} d i` are nonnegative for all `k ≤ n`, then `∑ i, w i * d i ≥ 0`. -/
private lemma abel_sum_nonneg {n : ℕ} {w d : Fin n → ℝ}
    (hw_anti : Antitone w) (hw_nn : ∀ i, 0 ≤ w i)
    (hd_sum : ∀ k : ℕ, k ≤ n → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), d i) :
    0 ≤ ∑ i : Fin n, w i * d i := by
  let T : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), d i
  have hT_nn : ∀ k ≤ n, 0 ≤ T k := hd_sum
  have hT0 : T 0 = 0 := by simp [T]
  have hT_step : ∀ i : Fin n, d i = T ((i : ℕ) + 1) - T (i : ℕ) := by
    intro i
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) := by simp
    dsimp only [T]
    rw [hsplit, Finset.sum_insert hnot]
    ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum_eq : ∑ i : Fin n, w i * d i =
        w ⟨n - 1, by omega⟩ * T n +
        ∑ i : Fin (n - 1),
          (w ⟨i.1, by omega⟩ - w ⟨i.1 + 1, by omega⟩) * T (i.1 + 1) := by
      have h1 : ∑ i : Fin n, w i * d i =
          ∑ i : Fin n, w i * T ((i : ℕ) + 1) - ∑ i : Fin n, w i * T (i : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hT_step i]; ring
      rw [h1]
      have hA : ∑ i : Fin n, w i * T ((i : ℕ) + 1) =
          w ⟨n - 1, by omega⟩ * T n +
          ∑ i : Fin (n - 1), w ⟨i.1, by omega⟩ * T (i.1 + 1) := by
        have hrew : ∑ i : Fin n, w i * T ((i : ℕ) + 1) =
            ∑ i : Fin ((n - 1) + 1), w ⟨i.1, by omega⟩ * T ((i : ℕ) + 1) := by
          refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
        rw [hrew, Fin.sum_univ_castSucc, add_comm]
        simp [Fin.last, show n - 1 + 1 = n by omega]
      have hB : ∑ i : Fin n, w i * T (i : ℕ) =
          ∑ i : Fin (n - 1), w ⟨i.1 + 1, by omega⟩ * T (i.1 + 1) := by
        have hrew : ∑ i : Fin n, w i * T (i : ℕ) =
            ∑ i : Fin ((n - 1) + 1), w ⟨i.1, by omega⟩ * T (i : ℕ) := by
          refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
        rw [hrew, Fin.sum_univ_succ]
        simp only [Fin.val_zero, hT0, mul_zero, zero_add, Fin.val_succ]
      rw [hA, hB]
      have hsub : ∑ i : Fin (n - 1), w ⟨i.1, by omega⟩ * T (i.1 + 1) -
          ∑ i : Fin (n - 1), w ⟨i.1 + 1, by omega⟩ * T (i.1 + 1) =
          ∑ i : Fin (n - 1), (w ⟨i.1, by omega⟩ - w ⟨i.1 + 1, by omega⟩) * T (i.1 + 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    rw [hsum_eq]
    refine add_nonneg (mul_nonneg (hw_nn _) (hT_nn n le_rfl)) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hle : (⟨i.1, by omega⟩ : Fin n) ≤ ⟨i.1 + 1, by omega⟩ := by simp [Fin.le_iff_val_le_val]
    exact mul_nonneg (sub_nonneg.mpr (hw_anti hle)) (hT_nn (i.1 + 1) (by omega))

/-- **Weyl / Karamata log-majorization power-sum inequality**:
if `a, b : Fin n → ℝ` are strictly positive, `a` is antitone, and
`∏_{i < k} a i ≤ ∏_{i < k} b i` for every `k ≤ n`, then for every integer `m : ℕ`,
`∑ i, a i ^ m ≤ ∑ i, b i ^ m`. -/
private lemma sum_pow_le_of_prod_le {n : ℕ} {a b : Fin n → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i) (ha_anti : Antitone a)
    (hprod : ∀ k : ℕ, k ≤ n →
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), a i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), b i)
    (m : ℕ) :
    ∑ i : Fin n, a i ^ m ≤ ∑ i : Fin n, b i ^ m := by
  let x : Fin n → ℝ := fun i ↦ Real.log (a i)
  let y : Fin n → ℝ := fun i ↦ Real.log (b i)
  let w : Fin n → ℝ := fun i ↦ (m : ℝ) * Real.exp ((m : ℝ) * x i)
  have hw_anti : Antitone w := by
    intro i j hij
    dsimp only [w, x]
    have hlog : Real.log (a j) ≤ Real.log (a i) := Real.log_le_log (ha_pos j) (ha_anti hij)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)))
      (Nat.cast_nonneg m)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (Nat.cast_nonneg m) (Real.exp_pos _).le
  have hd_sum : ∀ k : ℕ, k ≤ n →
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (y i - x i) := by
    intro k hk
    rw [Finset.sum_sub_distrib, sub_nonneg]
    have hpa : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), a i :=
      Finset.prod_pos fun i _ ↦ ha_pos i
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), x i =
        Real.log (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), a i) := by
      rw [Real.log_prod fun i _ ↦ (ha_pos i).ne']
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), y i =
        Real.log (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), b i) := by
      rw [Real.log_prod fun i _ ↦ (hb_pos i).ne']
    rw [h1, h2]
    exact Real.log_le_log hpa (hprod k hk)
  have habel := abel_sum_nonneg hw_anti hw_nn hd_sum
  have hpoint : ∀ i : Fin n, w i * (y i - x i) ≤ b i ^ m - a i ^ m := by
    intro i
    have ha_eq : a i ^ m = Real.exp ((m : ℝ) * x i) := by
      rw [← Real.rpow_natCast (a i) m, Real.rpow_def_of_pos (ha_pos i), mul_comm]
    have hb_eq : b i ^ m = Real.exp ((m : ℝ) * y i) := by
      rw [← Real.rpow_natCast (b i) m, Real.rpow_def_of_pos (hb_pos i), mul_comm]
    rw [ha_eq, hb_eq]
    have hexp := Real.add_one_le_exp ((m : ℝ) * (y i - x i))
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos ((m : ℝ) * x i)).le
    have hprod_exp : Real.exp ((m : ℝ) * x i) * Real.exp ((m : ℝ) * (y i - x i)) =
        Real.exp ((m : ℝ) * y i) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [hprod_exp] at hmul
    dsimp only [w]
    linarith
  have hsum_diff : 0 ≤ ∑ i : Fin n, (b i ^ m - a i ^ m) :=
    le_trans habel (Finset.sum_le_sum fun i _ ↦ hpoint i)
  rw [Finset.sum_sub_distrib] at hsum_diff
  linarith

end LogMajorization

/-! ### 2. Real Orthogonal Schur, Weyl Trace Power Inequality, and Golden–Thompson -/

section GoldenThompson

/-- Two real symmetric matrices with the same characteristic polynomial have identical ordered
eigenvalues `eigenvalues₀`. -/
private lemma eigenvalues₀_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  exact List.ofFn_injective hlist

/-- Trace of a power of a real symmetric matrix equals the sum of powers of its eigenvalues. -/
private lemma trace_pow_eq_sum_eigenvalues₀_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (r : ℕ) :
    (A ^ r).trace = ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i ^ r := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAeq : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) * star U := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU1]
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [hAeq]
      calc
        U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) * star U *
            (U * Matrix.diagonal hA.eigenvalues * star U)
          = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) * (star U * U) *
              Matrix.diagonal hA.eigenvalues * star U := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) *
              Matrix.diagonal hA.eigenvalues) * star U := by
            rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ (k + 1)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            rfl
  rw [hpow r, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
    Matrix.trace_diagonal]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact Finset.sum_equiv e.symm (by simp) fun i _ ↦ rfl

/-- Similarity preserves traces of powers: if `U` is invertible, `tr((U * A * U⁻¹)^k) = tr(A^k)`. -/
private lemma trace_conj_pow {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) (k : ℕ) :
    ((U * A * U⁻¹) ^ k).trace = (A ^ k).trace := by
  have hU1 : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hpow : (U * A * U⁻¹) ^ k = U * A ^ k * U⁻¹ := by
    induction k with
    | zero =>
      simp [Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        U * A ^ k * U⁻¹ * (U * A * U⁻¹)
          = U * A ^ k * (U⁻¹ * U) * A * U⁻¹ := by simp [Matrix.mul_assoc]
        _ = U * (A ^ k * A) * U⁻¹ := by rw [hU1, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- **One-step Weyl trace power inequality**:
for symmetric positive-definite `X, Y ∈ ℝ^{n × n}` and any integer `m : ℕ`,
`tr((X * Y)^{2 m}) ≤ tr((X² * Y²)^m)`. -/
private lemma trace_mul_pow_two_mul_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (m : ℕ) :
    ((X * Y) ^ (2 * m)).trace ≤ ((X * X * (Y * Y)) ^ m).trace := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hR_sym : R.IsSymm := hR_psd.isHermitian.isSymm
  have hR_sq : R * R = X := by
    have h := hX.posSemidef.sqrt_mul_transpose_sqrt
    change R * Rᵀ = X at h
    rwa [hR_sym] at h
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hX.isUnit_det_sqrt
  let S : Matrix (Fin n) (Fin n) ℝ := R * Y * R
  have hS_pd : S.PosDef := by
    have hconj : S = Rᴴ * Y * R := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR_sym]
    rw [hconj]
    exact hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hR_unit)
  let M : Matrix (Fin n) (Fin n) ℝ := X * Y
  have hM_unit : IsUnit M := hX.isUnit.mul hY.isUnit
  have hMM_pd : (Mᵀ * M).PosDef := by
    have h : Mᵀ * M = Mᴴ * M := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [h]
    exact Matrix.PosDef.conjTranspose_mul_self M (Matrix.mulVec_injective_iff_isUnit.mpr hM_unit)
  -- Sorted eigenbasis of `S` indexed by `Fin n`
  have hfin_card : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp
  have hTsym : S.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_pd.isHermitian
  let lam : Fin n → ℝ := fun i ↦ hS_pd.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  let u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (hTsym.eigenvectorBasis finrank_euclideanSpace).reindex
      (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  have hSu_eig : ∀ i : Fin n, S *ᵥ (u i).ofLp = lam i • (u i).ofLp := fun i ↦ by
    have h := congrArg WithLp.ofLp
      (hTsym.apply_eigenvectorBasis finrank_euclideanSpace
        ((Fin.castOrderIso (Fintype.card_fin n)).symm i))
    have heq : i.cast (Fintype.card_fin n).symm =
        (Fin.castOrderIso (Fintype.card_fin n)).symm i := rfl
    dsimp only [u, lam, Matrix.IsHermitian.eigenvalues₀]
    rw [OrthonormalBasis.reindex_apply, heq]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] at h
    convert h <;> rfl
  have hlam_anti : Antitone lam := fun i j hij ↦
    hS_pd.isHermitian.eigenvalues₀_antitone hij
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    have hne : (u i).ofLp ≠ 0 := fun h ↦ u.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hS_pd).2 hne
    have hdot1 : (u i).ofLp ⬝ᵥ (u i).ofLp = 1 := by
      have h := EuclideanSpace.norm_sq_eq (u i)
      rw [u.norm_eq_one i, one_pow] at h
      simpa [dotProduct, Real.norm_eq_abs, sq] using h.symm
    simpa [star_trivial, hSu_eig i, dotProduct_smul, hdot1, smul_eq_mul] using hq
  -- Eigenvectors `v i = R (u i)` of `M = X * Y`
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ R.toEuclideanLin (u i)
  have hv_eig : ∀ i : Fin n, M.toEuclideanLin (v i) = lam i • v i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    have hMR : M * R = R * S := by
      dsimp only [M, S]
      rw [← hR_sq]
      simp [Matrix.mul_assoc]
    simp only [Matrix.toLpLin_apply, v, WithLp.ofLp_smul, Matrix.mulVec_mulVec, hMR]
    rw [← Matrix.mulVec_mulVec, hSu_eig i, Matrix.mulVec_smul]
  have hv_linind : LinearIndependent ℝ v := by
    have hinj : Function.Injective R.toEuclideanLin := by
      intro a b hab
      apply WithLp.ofLp_injective 2
      exact Matrix.mulVec_injective_iff_isUnit.mpr hR_unit (congrArg WithLp.ofLp hab)
    exact u.toBasis.linearIndependent.map' R.toEuclideanLin (LinearMap.ker_eq_bot.mpr hinj)
  -- Real orthogonal Schur basis via Gram–Schmidt on `v`
  let q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hfin_card v
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ (q b).ofLp a
  have hQ_orth : Qᵀ * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hinn : ∑ x : Fin n, (q a).ofLp x * (q b).ofLp x = ⟪q a, q b⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinn, orthonormal_iff_ite.mp q.orthonormal]
  have hQ_orth' : Q * Qᵀ = 1 := by
    have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr
      (right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hQ_orth, Matrix.det_one]))
    have hQinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ_orth
    rw [← hQinv]
    exact Matrix.mul_nonsing_inv Q hQunit
  let T : Matrix (Fin n) (Fin n) ℝ := Qᵀ * M * Q
  have hT_apply : ∀ i j : Fin n, T i j = ⟪q i, M.toEuclideanLin (q j)⟫_ℝ := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_trivial]
    calc
      ∑ k : Fin n, (∑ r : Fin n, (q i).ofLp r * M r k) * (q j).ofLp k
        = ∑ k : Fin n, ∑ r : Fin n, (q i).ofLp r * M r k * (q j).ofLp k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
      _ = ∑ r : Fin n, ∑ k : Fin n, (q i).ofLp r * M r k * (q j).ofLp k := Finset.sum_comm
      _ = ∑ r : Fin n, (∑ k : Fin n, M r k * (q j).ofLp k) * (q i).ofLp r :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- `T` is upper triangular with diagonal `lam`
  have hgs_ne : ∀ r : Fin n, InnerProductSpace.gramSchmidtNormed ℝ v r ≠ 0 := fun r ↦ by
    have h1 := InnerProductSpace.gramSchmidtNormed_unit_length r hv_linind
    exact norm_ne_zero_iff.mp (by rw [h1]; norm_num)
  have hT_tri_diag : ∀ i j : Fin n, j ≤ i → T i j = if i = j then lam j else 0 := by
    intro i j hji
    have hq_mem : q j ∈ Submodule.span ℝ (v '' Set.Iic j) := by
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply (h := hfin_card) (hgs_ne j)]
      have hspan := InnerProductSpace.span_gramSchmidt_Iic (𝕜 := ℝ) v j
      rw [← InnerProductSpace.span_gramSchmidtNormed] at hspan
      rw [← hspan]
      exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hdiff_mem : M.toEuclideanLin (q j) - lam j • q j ∈ Submodule.span ℝ (v '' Set.Iio j) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq_mem
      · rintro _ ⟨r, hr, rfl⟩
        rw [hv_eig r, ← sub_smul]
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hr) with rfl | hlt
        · simp
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hlt, rfl⟩)
      · simp
      · intro a b _ _ ha hb
        rw [map_add, smul_add, add_sub_add_comm]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [map_smul, smul_comm, ← smul_sub]
        exact Submodule.smul_mem _ c ha
    have hdiff_mem_q : M.toEuclideanLin (q j) - lam j • q j ∈
        Submodule.span ℝ (q '' Set.Iio j) := by
      have h1 := InnerProductSpace.span_gramSchmidt_Iio (𝕜 := ℝ) v j
      rw [← InnerProductSpace.span_gramSchmidtNormed] at h1
      have h2 : InnerProductSpace.gramSchmidtNormed ℝ v '' Set.Iio j = q '' Set.Iio j := by
        ext x
        simp only [Set.mem_image]
        constructor <;> rintro ⟨r, hr, rfl⟩
        · exact ⟨r, hr,
            InnerProductSpace.gramSchmidtOrthonormalBasis_apply (h := hfin_card) (hgs_ne r)⟩
        · exact ⟨r, hr,
            (InnerProductSpace.gramSchmidtOrthonormalBasis_apply (h := hfin_card) (hgs_ne r)).symm⟩
      rw [h2] at h1
      rwa [h1]
    have horth : ⟪q i, M.toEuclideanLin (q j) - lam j • q j⟫_ℝ = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hdiff_mem_q
      · rintro _ ⟨r, hr, rfl⟩
        exact q.orthonormal.2 (ne_of_gt (lt_of_lt_of_le hr hji))
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at horth
    rw [hT_apply i j, horth, orthonormal_iff_ite.mp q.orthonormal]
    split_ifs <;> ring
  -- Leading `k × k` product inequality via `det_le_det` + Cauchy interlacing
  have hTT_sym : (Tᵀ * T).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose])
  have hTT_cp : (Tᵀ * T).charpoly = (Mᵀ * M).charpoly := by
    have hTT_eq : Tᵀ * T = Qᵀ * (Mᵀ * M) * Q := by
      dsimp only [T]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        Qᵀ * (Mᵀ * Q) * (Qᵀ * M * Q)
          = Qᵀ * Mᵀ * (Q * Qᵀ) * M * Q := by simp [Matrix.mul_assoc]
        _ = Qᵀ * (Mᵀ * M) * Q := by rw [hQ_orth', Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hTT_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_orth', Matrix.one_mul]
  have heig_TT : hTT_sym.eigenvalues₀ = hMM_pd.isHermitian.eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq hTT_sym hMM_pd.isHermitian hTT_cp
  let a : Fin n → ℝ := fun i ↦ lam i ^ 2
  let b : Fin n → ℝ := fun i ↦ hMM_pd.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ sq_pos_of_pos (hlam_pos i)
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have h := hMM_pd.eigenvalues_pos (e (i.cast (Fintype.card_fin n).symm))
    simpa [b, Matrix.IsHermitian.eigenvalues, e] using h
  have ha_anti : Antitone a := fun i j hij ↦ by
    dsimp only [a]
    nlinarith [hlam_anti hij, hlam_pos j]
  have hprod : ∀ k : ℕ, k ≤ n →
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), a i) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), b i := by
    intro k hk
    let emb : Fin k ↪ Fin n := Fin.castLEEmb hk
    let Tk : Matrix (Fin k) (Fin k) ℝ := T.submatrix emb emb
    have hTk_ut : Tk.IsUpperTriangular := by
      intro i j hij
      dsimp only [id_eq] at hij
      have hle : emb j ≤ emb i := by
        simp only [emb, Fin.castLEEmb_apply, Fin.le_iff_val_le_val, Fin.val_castLE]
        exact le_of_lt hij
      have hne : emb i ≠ emb j := fun h ↦ by
        have := emb.injective h
        exact ne_of_gt hij this
      exact (hT_tri_diag (emb i) (emb j) hle).trans (by simp [hne])
    have hTk_diag : ∀ i : Fin k, Tk i i = lam (emb i) := fun i ↦ by
      simpa [Tk] using hT_tri_diag (emb i) (emb i) le_rfl
    have hdet_Tk : (Tkᵀ * Tk).det = ∏ i : Fin k, lam (emb i) ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isUpperTriangular hTk_ut,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hTk_diag i, sq]
    have hTk_psd : (Tkᵀ * Tk).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self Tk
    have hloewner : Tkᵀ * Tk ≤ (Tᵀ * T).submatrix emb emb := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(hTT_sym.submatrix emb).sub hTk_psd.isHermitian, fun z ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
      let zhat : Fin n → ℝ := fun r ↦ if hr : (r : ℕ) < k then z ⟨r.1, hr⟩ else 0
      have h1 : z ⬝ᵥ ((Tkᵀ * Tk) *ᵥ z) = ∑ r : Fin k, ((T *ᵥ zhat) (emb r)) ^ 2 := by
        have hl : z ⬝ᵥ ((Tkᵀ * Tk) *ᵥ z) = (Tk *ᵥ z) ⬝ᵥ (Tk *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm]
        rw [hl]
        simp only [dotProduct, sq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hent : (Tk *ᵥ z) r = (T *ᵥ zhat) (emb r) := by
          simp only [Matrix.mulVec, dotProduct, Tk, Matrix.submatrix_apply]
          have hsupp : ∑ s : Fin n, T (emb r) s * zhat s =
              ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ (s : ℕ) < k), T (emb r) s * zhat s := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : (s : ℕ) < k <;> simp [zhat, hs]
          rw [hsupp]
          refine Finset.sum_bij (fun (s : Fin k) _ ↦ emb s)
            (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
            (fun a _ b _ h ↦ emb.injective h)
            (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun s _ ↦ by simp [zhat, emb, s.isLt])
        rw [hent]
      have h2 : z ⬝ᵥ (((Tᵀ * T).submatrix emb emb) *ᵥ z) = ∑ r : Fin n, ((T *ᵥ zhat) r) ^ 2 := by
        have hl : z ⬝ᵥ (((Tᵀ * T).submatrix emb emb) *ᵥ z) = zhat ⬝ᵥ ((Tᵀ * T) *ᵥ zhat) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
          have hsupp1 : ∑ r : Fin n, zhat r * ∑ s : Fin n, (Tᵀ * T) r s * zhat s =
              ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < k),
                zhat r * ∑ s : Fin n, (Tᵀ * T) r s * zhat s := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hr : (r : ℕ) < k <;> simp [zhat, hr]
          rw [hsupp1]
          refine Finset.sum_bij (fun (r : Fin k) _ ↦ emb r)
            (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
            (fun a _ b _ h ↦ emb.injective h)
            (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun r _ ↦ ?_)
          simp only [zhat, emb, Fin.castLEEmb_apply, Fin.val_castLE, r.isLt, ↓reduceDIte]
          congr 1
          have hsupp2 : ∑ s : Fin n, (Tᵀ * T) (Fin.castLE hk r) s *
              (if hs : (s : ℕ) < k then z ⟨s.1, hs⟩ else 0) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ (s : ℕ) < k),
                (Tᵀ * T) (Fin.castLE hk r) s * (if hs : (s : ℕ) < k then z ⟨s.1, hs⟩ else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : (s : ℕ) < k <;> simp [hs]
          rw [hsupp2]
          exact Finset.sum_bij (fun (s : Fin k) _ ↦ Fin.castLE hk s)
            (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩)
            (fun a _ b _ h ↦ Fin.castLE_injective hk h)
            (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun s _ ↦ by simp [s.isLt])
        rw [hl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
        simp [dotProduct, sq]
      rw [h1, h2]
      have hinj : (Finset.univ.image emb) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_image (f := fun r : Fin n ↦ ((T *ᵥ zhat) r) ^ 2)
        (fun a _ b _ h ↦ emb.injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ ↦ sq_nonneg _
    have hdet_le := hTk_psd.det_le_det hloewner
    have hsub_psd : ((Tᵀ * T).submatrix emb emb).PosSemidef :=
      Matrix.PosSemidef.submatrix (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self T) emb
    have hdet_sub : ((Tᵀ * T).submatrix emb emb).det =
        ∏ i : Fin (Fintype.card (Fin k)), (hTT_sym.submatrix emb).eigenvalues₀ i := by
      rw [(hTT_sym.submatrix emb).det_eq_prod_eigenvalues]
      let ek := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
      exact Finset.prod_equiv ek.symm (by simp) fun i _ ↦ rfl
    have hinter : ∏ i : Fin (Fintype.card (Fin k)), (hTT_sym.submatrix emb).eigenvalues₀ i ≤
        ∏ i : Fin k, b (emb i) := by
      have hcast_prod : ∏ i : Fin (Fintype.card (Fin k)), (hTT_sym.submatrix emb).eigenvalues₀ i =
          ∏ i : Fin k, (hTT_sym.submatrix emb).eigenvalues₀ (i.cast (Fintype.card_fin k).symm) := by
        refine Finset.prod_bij (fun i _ ↦ i.cast (Fintype.card_fin k))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x _ y _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨j.cast (Fintype.card_fin k).symm, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ by simp)
      rw [hcast_prod]
      gcongr with i
      · exact fun i _ ↦ Matrix.PosSemidef.eigenvalues₀_nonneg hsub_psd _
      · have hle := hTT_sym.eigenvalues₀_submatrix_le emb (i.cast (Fintype.card_fin k).symm)
        rw [heig_TT] at hle
        exact hle.trans_eq (congrArg _ (Fin.ext rfl))
    have hprod_a : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), a i =
        ∏ i : Fin k, lam (emb i) ^ 2 := by
      refine (Finset.prod_bij (fun (i : Fin k) _ ↦ emb i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun x _ y _ h ↦ emb.injective h)
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hprod_b : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), b i =
        ∏ i : Fin k, b (emb i) := by
      refine (Finset.prod_bij (fun (i : Fin k) _ ↦ emb i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun x _ y _ h ↦ emb.injective h)
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hprod_a, hprod_b, ← hdet_Tk]
    exact le_trans hdet_le (by rw [hdet_sub]; exact hinter)
  -- Apply log-majorization power-sum inequality and identify both traces
  have hsum_le := sum_pow_le_of_prod_le ha_pos hb_pos ha_anti hprod m
  have hlhs : ((X * Y) ^ (2 * m)).trace = ∑ i : Fin n, a i ^ m := by
    have hS_conj : S = R⁻¹ * (X * Y) * R := by
      have hRinv : R⁻¹ * R = 1 :=
        Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
      dsimp only [S]
      rw [← hR_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRinv, Matrix.one_mul]
    have htrS : (S ^ (2 * m)).trace = ((X * Y) ^ (2 * m)).trace := by
      have hRinv_unit : IsUnit R⁻¹ := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact left_ne_zero_of_mul_eq_one (by
          rw [← Matrix.det_mul,
            Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit),
            Matrix.det_one])
      have hS_conj' : S = R⁻¹ * (X * Y) * (R⁻¹)⁻¹ := by
        rw [Matrix.nonsing_inv_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)]
        exact hS_conj
      rw [hS_conj']
      exact trace_conj_pow hRinv_unit (2 * m)
    rw [← htrS, trace_pow_eq_sum_eigenvalues₀_pow hS_pd.isHermitian (2 * m)]
    refine (Finset.sum_bij (fun i _ ↦ i.cast (Fintype.card_fin n).symm)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ y _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨j.cast (Fintype.card_fin n), Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)).symm
    dsimp only [a, lam]
    rw [← pow_mul]
  have hrhs : ((X * X * (Y * Y)) ^ m).trace = ∑ i : Fin n, b i ^ m := by
    have hMM_conj : Mᵀ * M = Y * (X * X * (Y * Y)) * Y⁻¹ := by
      have hXsym : Xᵀ = X := hX.isHermitian.isSymm
      have hYsym : Yᵀ = Y := hY.isHermitian.isSymm
      have hYmul : Y * Y⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit)
      dsimp only [M]
      rw [Matrix.transpose_mul, hXsym, hYsym]
      calc
        Y * X * (X * Y) = Y * (X * X * (Y * (Y * Y⁻¹))) := by
          rw [hYmul, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = Y * (X * X * (Y * Y)) * Y⁻¹ := by simp [Matrix.mul_assoc]
    have htrM : ((Mᵀ * M) ^ m).trace = ((X * X * (Y * Y)) ^ m).trace := by
      rw [hMM_conj]
      exact trace_conj_pow hY.isUnit m
    rw [← htrM, trace_pow_eq_sum_eigenvalues₀_pow hMM_pd.isHermitian m]
    refine (Finset.sum_bij (fun i _ ↦ i.cast (Fintype.card_fin n).symm)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ y _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨j.cast (Fintype.card_fin n), Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hlhs, hrhs]
  exact hsum_le

/-- **Dyadic Weyl trace power inequality**:
for symmetric positive-definite `X, Y ∈ ℝ^{n × n}` and every `k : ℕ`,
`tr((X * Y)^{2^k}) ≤ tr(X^{2^k} * Y^{2^k})`. -/
private lemma trace_mul_pow_two_pow_le {n : ℕ} (k : ℕ) :
    ∀ {X Y : Matrix (Fin n) (Fin n) ℝ}, X.PosDef → Y.PosDef →
      ((X * Y) ^ (2 ^ k)).trace ≤ (X ^ (2 ^ k) * Y ^ (2 ^ k)).trace := by
  induction k with
  | zero => intro X Y _ _; simp
  | succ k ih =>
    intro X Y hX hY
    have hX2 : (X * X).PosDef := by
      have h : X * X = Xᴴ * X := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hX.isHermitian.isSymm]
      rw [h]
      exact Matrix.PosDef.conjTranspose_mul_self X
        (Matrix.mulVec_injective_iff_isUnit.mpr hX.isUnit)
    have hY2 : (Y * Y).PosDef := by
      have h : Y * Y = Yᴴ * Y := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hY.isHermitian.isSymm]
      rw [h]
      exact Matrix.PosDef.conjTranspose_mul_self Y
        (Matrix.mulVec_injective_iff_isUnit.mpr hY.isUnit)
    have h1 : ((X * Y) ^ (2 ^ (k + 1))).trace ≤ ((X * X * (Y * Y)) ^ (2 ^ k)).trace := by
      rw [pow_succ']
      exact trace_mul_pow_two_mul_le hX hY (2 ^ k)
    have h2 : ((X * X * (Y * Y)) ^ (2 ^ k)).trace ≤
        ((X * X) ^ (2 ^ k) * (Y * Y) ^ (2 ^ k)).trace := ih hX2 hY2
    have hXpow : (X * X) ^ (2 ^ k) = X ^ (2 ^ (k + 1)) := by
      rw [← pow_two, ← pow_mul, ← pow_succ']
    have hYpow : (Y * Y) ^ (2 ^ k) = Y ^ (2 ^ (k + 1)) := by
      rw [← pow_two, ← pow_mul, ← pow_succ']
    rw [hXpow, hYpow] at h2
    exact le_trans h1 h2

/-- Second-order remainder bound for the matrix exponential under the `ℓ²` operator norm:
`‖exp W - 1 - W‖ ≤ ‖W‖² * exp ‖W‖`. -/
private lemma norm_exp_sub_one_sub_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp W - 1 - W‖ ≤ ‖W‖ ^ 2 * Real.exp ‖W‖ := by
  let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hq : ∀ (q : ℚ) (M : Matrix (Fin n) (Fin n) ℝ), q • M = (q : ℝ) • M := fun q M ↦
    (Rat.cast_smul_eq_qsmul ℝ q M).symm
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • W ^ k) := by
    refine Summable.of_norm_bounded
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖W‖).summable fun k ↦ ?_
    rw [hq, norm_smul]
    simp only [Rat.cast_inv, Rat.cast_natCast, Real.norm_eq_abs, abs_inv, Nat.abs_cast, smul_eq_mul]
    have hpow : ‖W ^ k‖ ≤ ‖W‖ ^ k := by
      cases k with
      | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)
      | succ m => exact norm_pow_le' W (Nat.succ_pos m)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hexp : NormedSpace.exp W = ∑' k : ℕ, ((k.factorial : ℚ)⁻¹) • W ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℚ) W
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℚ)⁻¹) • W ^ i = 1 + W := by
    simp [Finset.sum_range_succ]
  rw [h01] at hsplit
  have hdiff : NormedSpace.exp W - 1 - W =
      ∑' k : ℕ, (((k + 2).factorial : ℚ)⁻¹) • W ^ (k + 2) := by
    rw [hexp, ← hsplit]
    abel
  rw [hdiff]
  have hrhs : HasSum (fun k : ℕ ↦ ‖W‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖W‖ ^ k))
      (‖W‖ ^ 2 * Real.exp ‖W‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖W‖).mul_left (‖W‖ ^ 2)
  refine tsum_of_norm_bounded hrhs fun k ↦ ?_
  rw [hq, norm_smul]
  simp only [Rat.cast_inv, Rat.cast_natCast, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hpow : ‖W ^ (k + 2)‖ ≤ ‖W‖ ^ (k + 2) := norm_pow_le' W (Nat.succ_pos _)
  have hfact : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
  have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) hfact
  calc
    (((k + 2).factorial : ℝ)⁻¹) * ‖W ^ (k + 2)‖
      ≤ (k.factorial : ℝ)⁻¹ * ‖W‖ ^ (k + 2) :=
        mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
    _ = ‖W‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖W‖ ^ k) := by rw [pow_add]; ring

/-- Noncommutative telescoping identity for `X ^ m - Y ^ m`. -/
private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (X Y : R) (m : ℕ) :
    X ^ m - Y ^ m = ∑ j : Fin m, X ^ (j : ℕ) * (X - Y) * Y ^ (m - 1 - (j : ℕ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hrew : ∑ i : Fin m, X ^ (i : ℕ) * (X - Y) * Y ^ (m - (i : ℕ)) =
        (∑ i : Fin m, X ^ (i : ℕ) * (X - Y) * Y ^ (m - 1 - (i : ℕ))) * Y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, mul_assoc, ← pow_succ, show m - 1 - (i : ℕ) + 1 = m - (i : ℕ) by omega,
        ← mul_assoc]
    rw [hrew, ← ih, pow_succ, pow_succ]
    noncomm_ring

/-- **Lie–Trotter product formula** for real matrices:
`(exp((m : ℝ)⁻¹ • A) * exp((m : ℝ)⁻¹ • B)) ^ m → exp(A + B)` as `m → ∞`. -/
theorem tendsto_exp_div_mul_exp_div_pow {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto
      (fun m : ℕ ↦ (NormedSpace.exp (((m : ℝ)⁻¹) • A) * NormedSpace.exp (((m : ℝ)⁻¹) • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let +nondep : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let M : ℝ := ‖A‖ + ‖B‖
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg A) (norm_nonneg B)
  let C : ℝ := Real.exp M * (‖A‖ * ‖B‖ + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖A + B‖ ^ 2 +
    ‖A‖ * ‖B‖ ^ 2 + ‖A‖ ^ 2 * ‖B‖ + ‖A‖ ^ 2 * ‖B‖ ^ 2) * Real.exp (2 * M))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C / ε)
  refine ⟨max N0 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (m : ℝ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hmpos
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm1)
  let X : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (t • A) * NormedSpace.exp (t • B)
  let Y : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (t • (A + B))
  have hYm : Y ^ m = NormedSpace.exp (A + B) := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hmpos.ne',
      one_smul]
  rw [dist_eq_norm, ← hYm]
  have hnorm_eA : ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * ‖A‖) := by
    have h := TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)) (t • A)
    exact le_trans h (Real.exp_le_exp.mpr (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]))
  have hnorm_eB : ‖NormedSpace.exp (t • B)‖ ≤ Real.exp (t * ‖B‖) := by
    have h := TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)) (t • B)
    exact le_trans h (Real.exp_le_exp.mpr (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]))
  have hnorm_X : ‖X‖ ≤ Real.exp (t * M) := by
    calc
      ‖X‖ ≤ ‖NormedSpace.exp (t • A)‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
      _ ≤ Real.exp (t * ‖A‖) * Real.exp (t * ‖B‖) :=
          mul_le_mul hnorm_eA hnorm_eB (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (t * M) := by rw [← Real.exp_add]; congr 1; ring
  have hnorm_Y : ‖Y‖ ≤ Real.exp (t * M) := by
    have h := TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
      (t • (A + B))
    refine le_trans h (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_add_le A B) ht_pos.le
  let RA := NormedSpace.exp (t • A) - 1 - t • A
  let RB := NormedSpace.exp (t • B) - 1 - t • B
  let RAB := NormedSpace.exp (t • (A + B)) - 1 - t • (A + B)
  have hRA : ‖RA‖ ≤ t ^ 2 * ‖A‖ ^ 2 * Real.exp M := by
    have h := norm_exp_sub_one_sub_le (t • A)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h
    refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : t * ‖A‖ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg A)
    linarith [norm_nonneg B]
  have hRB : ‖RB‖ ≤ t ^ 2 * ‖B‖ ^ 2 * Real.exp M := by
    have h := norm_exp_sub_one_sub_le (t • B)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h
    refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : t * ‖B‖ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg B)
    linarith [norm_nonneg A]
  have hRAB : ‖RAB‖ ≤ t ^ 2 * ‖A + B‖ ^ 2 * Real.exp M := by
    have h := norm_exp_sub_one_sub_le (t • (A + B))
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h
    refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    calc
      t * ‖A + B‖ ≤ 1 * ‖A + B‖ := mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg _)
      _ ≤ M := by simpa [M] using norm_add_le A B
  have hXY_eq : X - Y =
      t ^ 2 • (A * B) + RA + RB - RAB + (t • A) * RB + RA * (t • B) + RA * RB := by
    have hA_eq : NormedSpace.exp (t • A) = 1 + t • A + RA := by dsimp [RA]; abel
    have hB_eq : NormedSpace.exp (t • B) = 1 + t • B + RB := by dsimp [RB]; abel
    have hAB_eq : NormedSpace.exp (t • (A + B)) = 1 + t • (A + B) + RAB := by dsimp [RAB]; abel
    change NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B)) = _
    rw [hA_eq, hB_eq, hAB_eq, smul_add]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq]
    abel
  have hexp2 : Real.exp M ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
  have hexp_sq : Real.exp M * Real.exp M = Real.exp (2 * M) := by rw [← Real.exp_add]; ring_nf
  have hstep : ‖X - Y‖ ≤ t ^ 2 * (‖A‖ * ‖B‖ + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖A + B‖ ^ 2 +
      ‖A‖ * ‖B‖ ^ 2 + ‖A‖ ^ 2 * ‖B‖ + ‖A‖ ^ 2 * ‖B‖ ^ 2) * Real.exp (2 * M)) := by
    rw [hXY_eq]
    have ht1 : ‖t ^ 2 • (A * B)‖ ≤ t ^ 2 * (‖A‖ * ‖B‖) := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_left (norm_mul_le A B) (sq_nonneg t)
    have ht5 : ‖(t • A) * RB‖ ≤ t ^ 2 * (‖A‖ * ‖B‖ ^ 2 * Real.exp (2 * M)) := by
      calc
        ‖(t • A) * RB‖ ≤ ‖t • A‖ * ‖RB‖ := norm_mul_le _ _
        _ ≤ (t * ‖A‖) * (t ^ 2 * ‖B‖ ^ 2 * Real.exp M) := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
            exact mul_le_mul_of_nonneg_left hRB (by positivity)
        _ ≤ (1 * ‖A‖) * (t ^ 2 * ‖B‖ ^ 2 * Real.exp (2 * M)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg A))
              (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (by positivity) (by positivity)
        _ = t ^ 2 * (‖A‖ * ‖B‖ ^ 2 * Real.exp (2 * M)) := by ring
    have ht6 : ‖RA * (t • B)‖ ≤ t ^ 2 * (‖A‖ ^ 2 * ‖B‖ * Real.exp (2 * M)) := by
      calc
        ‖RA * (t • B)‖ ≤ ‖RA‖ * ‖t • B‖ := norm_mul_le _ _
        _ ≤ (t ^ 2 * ‖A‖ ^ 2 * Real.exp M) * (t * ‖B‖) := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
            exact mul_le_mul_of_nonneg_right hRA (by positivity)
        _ ≤ (t ^ 2 * ‖A‖ ^ 2 * Real.exp (2 * M)) * (1 * ‖B‖) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (by positivity))
              (mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg B)) (by positivity) (by positivity)
        _ = t ^ 2 * (‖A‖ ^ 2 * ‖B‖ * Real.exp (2 * M)) := by ring
    have ht7 : ‖RA * RB‖ ≤ t ^ 2 * (‖A‖ ^ 2 * ‖B‖ ^ 2 * Real.exp (2 * M)) := by
      have ht4_le : t ^ 4 ≤ t ^ 2 := by
        have : t ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg t]
      calc
        ‖RA * RB‖ ≤ ‖RA‖ * ‖RB‖ := norm_mul_le _ _
        _ ≤ (t ^ 2 * ‖A‖ ^ 2 * Real.exp M) * (t ^ 2 * ‖B‖ ^ 2 * Real.exp M) :=
            mul_le_mul hRA hRB (norm_nonneg _) (by positivity)
        _ = t ^ 4 * (‖A‖ ^ 2 * ‖B‖ ^ 2 * Real.exp (2 * M)) := by rw [← hexp_sq]; ring
        _ ≤ t ^ 2 * (‖A‖ ^ 2 * ‖B‖ ^ 2 * Real.exp (2 * M)) :=
            mul_le_mul_of_nonneg_right ht4_le (by positivity)
    have hRA2 : ‖RA‖ ≤ t ^ 2 * (‖A‖ ^ 2 * Real.exp (2 * M)) := by
      calc ‖RA‖ ≤ t ^ 2 * ‖A‖ ^ 2 * Real.exp M := hRA
        _ ≤ t ^ 2 * ‖A‖ ^ 2 * Real.exp (2 * M) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = t ^ 2 * (‖A‖ ^ 2 * Real.exp (2 * M)) := by ring
    have hRB2 : ‖RB‖ ≤ t ^ 2 * (‖B‖ ^ 2 * Real.exp (2 * M)) := by
      calc ‖RB‖ ≤ t ^ 2 * ‖B‖ ^ 2 * Real.exp M := hRB
        _ ≤ t ^ 2 * ‖B‖ ^ 2 * Real.exp (2 * M) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = t ^ 2 * (‖B‖ ^ 2 * Real.exp (2 * M)) := by ring
    have hRAB2 : ‖RAB‖ ≤ t ^ 2 * (‖A + B‖ ^ 2 * Real.exp (2 * M)) := by
      calc ‖RAB‖ ≤ t ^ 2 * ‖A + B‖ ^ 2 * Real.exp M := hRAB
        _ ≤ t ^ 2 * ‖A + B‖ ^ 2 * Real.exp (2 * M) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = t ^ 2 * (‖A + B‖ ^ 2 * Real.exp (2 * M)) := by ring
    have htri : ‖t ^ 2 • (A * B) + RA + RB - RAB + (t • A) * RB + RA * (t • B) + RA * RB‖ ≤
        ‖t ^ 2 • (A * B)‖ + ‖RA‖ + ‖RB‖ + ‖RAB‖ + ‖(t • A) * RB‖ + ‖RA * (t • B)‖ +
          ‖RA * RB‖ := by
      have h1 := norm_add_le (t ^ 2 • (A * B) + RA + RB - RAB + (t • A) * RB + RA * (t • B))
        (RA * RB)
      have h2 := norm_add_le (t ^ 2 • (A * B) + RA + RB - RAB + (t • A) * RB) (RA * (t • B))
      have h3 := norm_add_le (t ^ 2 • (A * B) + RA + RB - RAB) ((t • A) * RB)
      have h4 := norm_sub_le (t ^ 2 • (A * B) + RA + RB) RAB
      have h5 := norm_add_le (t ^ 2 • (A * B) + RA) RB
      have h6 := norm_add_le (t ^ 2 • (A * B)) RA
      linarith
    linarith
  have hpow_le : ∀ {Z : Matrix (Fin n) (Fin n) ℝ} (k : ℕ), ‖Z‖ ≤ Real.exp (t * M) →
      ‖Z ^ k‖ ≤ Real.exp (t * M) ^ k := by
    intro Z k hZ
    cases k with
    | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)
    | succ k =>
      exact le_trans (norm_pow_le' Z (Nat.succ_pos k)) (pow_le_pow_left₀ (norm_nonneg Z) hZ _)
  have htel : ‖X ^ m - Y ^ m‖ ≤ C / (m : ℝ) := by
    rw [pow_sub_pow_eq_sum]
    have hterm : ∀ j : Fin m,
        ‖X ^ (j : ℕ) * (X - Y) * Y ^ (m - 1 - (j : ℕ))‖ ≤ Real.exp M * ‖X - Y‖ := by
      intro j
      calc
        ‖X ^ (j : ℕ) * (X - Y) * Y ^ (m - 1 - (j : ℕ))‖
          ≤ ‖X ^ (j : ℕ)‖ * ‖X - Y‖ * ‖Y ^ (m - 1 - (j : ℕ))‖ :=
            le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ Real.exp (t * M) ^ (j : ℕ) * ‖X - Y‖ * Real.exp (t * M) ^ (m - 1 - (j : ℕ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hpow_le j.1 hnorm_X) (norm_nonneg _))
              (hpow_le (m - 1 - j.1) hnorm_Y) (norm_nonneg _) (by positivity)
        _ = Real.exp (t * M) ^ (m - 1) * ‖X - Y‖ := by
            rw [mul_right_comm, ← pow_add, show (j : ℕ) + (m - 1 - (j : ℕ)) = m - 1 by omega]
        _ ≤ Real.exp (t * M) ^ m * ‖X - Y‖ := by
            have hge1 : 1 ≤ Real.exp (t * M) := Real.one_le_exp (by positivity)
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hge1 (by omega : m - 1 ≤ m)) (norm_nonneg _)
        _ = Real.exp M * ‖X - Y‖ := by
            rw [← Real.exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
    calc
      ‖∑ j : Fin m, X ^ (j : ℕ) * (X - Y) * Y ^ (m - 1 - (j : ℕ))‖
        ≤ ∑ j : Fin m, ‖X ^ (j : ℕ) * (X - Y) * Y ^ (m - 1 - (j : ℕ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, Real.exp M * ‖X - Y‖ := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℝ) * (Real.exp M * ‖X - Y‖) := by simp
      _ ≤ (m : ℝ) * (Real.exp M * (t ^ 2 * (‖A‖ * ‖B‖ + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖A + B‖ ^ 2 +
            ‖A‖ * ‖B‖ ^ 2 + ‖A‖ ^ 2 * ‖B‖ + ‖A‖ ^ 2 * ‖B‖ ^ 2) * Real.exp (2 * M)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstep (Real.exp_pos M).le) hmpos.le
      _ = C / (m : ℝ) := by
          dsimp only [C, t]
          field_simp [hmpos.ne']
  have hlt : C / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmpos]
    have hN : (N0 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hm)
    have hgt : C / ε < (m : ℝ) := lt_of_lt_of_le hN0 hN
    linarith [(div_lt_iff₀ hε).mp hgt]
  exact lt_of_le_of_lt htel hlt

/-- The exponential of a real symmetric matrix is positive definite. -/
theorem posDef_exp_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosDef := by
  have hhalf : (NormedSpace.exp ((1 / 2 : ℝ) • A)).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).exp
  have h := Matrix.PosDef.conjTranspose_mul_self (NormedSpace.exp ((1 / 2 : ℝ) • A))
    (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))
  rwa [hhalf.eq, ← Matrix.exp_eq_mul_exp_half A] at h

/-- **Golden–Thompson inequality**:
for any two real symmetric matrices `A, B ∈ ℝ^{n × n}`,
`tr(exp(A + B)) ≤ tr(exp A * exp B)`. -/
theorem golden_thompson {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  have hsubseq : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.lt_two_pow_self.le) tendsto_id
  have htend : Tendsto (fun k : ℕ ↦
      ((NormedSpace.exp (((2 ^ k : ℕ) : ℝ)⁻¹ • A) *
        NormedSpace.exp (((2 ^ k : ℕ) : ℝ)⁻¹ • B)) ^ (2 ^ k)).trace)
      atTop (𝓝 (NormedSpace.exp (A + B)).trace) := by
    have htr_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.trace) := by
      let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ := Matrix.traceLinearMap (Fin n) ℝ ℝ
      exact (f.mkContinuous (Fintype.card (Fin n)) fun M ↦ by
        simpa [f] using Matrix.norm_trace_le_card_mul_l2_opNorm M).continuous
    exact (htr_cont.tendsto _).comp ((tendsto_exp_div_mul_exp_div_pow A B).comp hsubseq)
  refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  have hAk : ((((2 ^ k : ℕ) : ℝ)⁻¹) • A).IsHermitian := hA.smul (IsSelfAdjoint.all _)
  have hBk : ((((2 ^ k : ℕ) : ℝ)⁻¹) • B).IsHermitian := hB.smul (IsSelfAdjoint.all _)
  have hle := trace_mul_pow_two_pow_le k (posDef_exp_of_isHermitian hAk)
    (posDef_exp_of_isHermitian hBk)
  have h2k_pos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hApow : NormedSpace.exp ((((2 ^ k : ℕ) : ℝ)⁻¹) • A) ^ (2 ^ k) = NormedSpace.exp A := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ h2k_pos,
      one_smul]
  have hBpow : NormedSpace.exp ((((2 ^ k : ℕ) : ℝ)⁻¹) • B) ^ (2 ^ k) = NormedSpace.exp B := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ h2k_pos,
      one_smul]
  rwa [hApow, hBpow] at hle

end GoldenThompson

end Papers.arxiv_2311_04686
