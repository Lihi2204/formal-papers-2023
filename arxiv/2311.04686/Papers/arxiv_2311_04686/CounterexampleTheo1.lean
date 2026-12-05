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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.DavisKahanWedin
public import Papers.arxiv_2311_04686.CounterexampleTheo1Setup
public import Papers.arxiv_2311_04686.Defs
public import Papers.arxiv_2311_04686.PerformanceGuarantee

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04686.CounterexampleHelpers
import Papers.arxiv_2311_04686.CounterexampleTheo1Solver
import Papers.arxiv_2311_04686.LinearAlgebra

/-!
# Counterexample to Literal Theorem 1 (`arXiv:2311.04686`, `theo:perf_RF_TCA`)

This module proves `theo_perf_rf_tca_literal_false`, refuting the literal statement of Theorem 1
(`theo:perf_RF_TCA`, `main.tex:517-525`) under all standing hypotheses of the paper on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the proof of Theorem 1 (`main.tex:1763`), the authors omit the factor `γ⁻¹` when comparing
`A_RF = γ⁻¹ H K̃_RF H` with `A_R = γ⁻¹ H K̃_R H`, omit the conditioning factor
`κ = ‖ℓ‖₂² ‖K‖₂ / γ` inherited from Corollary 1, and omit column sign alignment. For any purported
constant `C > 0` depending only on the normalized spectral gap `Δ̃_λ = (λ₀(A_R) - λ₁(A_R)) / ‖K‖₂`,
we construct a 4-point 2D dataset `theo1X D` (`D ∈ (1, 2]`, `n_S = n_T = 2`, `K > 0`, `Δ̃_λ = 1`)
and small `γ > 0` with `N ≥ C · r(K) · log 4 / (1 / 10)²` where an `AEStronglyMeasurable` RF-TCA
top-eigenvector solver exists yet every measurable solver incurs expected aligned Frobenius error
strictly greater than `1 / 10` against every `W ∈ ℝ^{4 × 1}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2311_04686

section MainCounterexample

/-- Openness of the high-probability good frequency set `U_k` for
`theo_perf_rf_tca_literal_false`. -/
private lemma isOpen_theo1GoodSet (N k : ℕ) :
    IsOpen {ω : Fin N → Fin 2 → ℝ |
      1 / ((k : ℝ) + 1) < limitDenom ω ∧
      1 / ((k : ℝ) + 1) < |limitGapPoly ω| ∧
      ∀ (r : Fin N) (d : Fin 2), |ω r d| < (1 / ((k : ℝ) + 1))⁻¹} := by
  have hd_c : Continuous (limitDenom (N := N)) := continuous_limitDenom N
  have hP_c : Continuous (limitGapPoly (N := N)) := continuous_limitGapPoly N
  have hset : {ω : Fin N → Fin 2 → ℝ |
        1 / ((k : ℝ) + 1) < limitDenom ω ∧
        1 / ((k : ℝ) + 1) < |limitGapPoly ω| ∧
        ∀ (r : Fin N) (d : Fin 2), |ω r d| < (1 / ((k : ℝ) + 1))⁻¹} =
      ({ω | 1 / ((k : ℝ) + 1) < limitDenom ω} ∩ {ω | 1 / ((k : ℝ) + 1) < |limitGapPoly ω|}) ∩
        ⋂ r : Fin N, ⋂ d : Fin 2, {ω : Fin N → Fin 2 → ℝ | |ω r d| < (1 / ((k : ℝ) + 1))⁻¹} := by
    ext ω; simp [and_assoc]
  rw [hset]
  exact ((isOpen_lt continuous_const hd_c).inter (isOpen_lt continuous_const hP_c.abs)).inter
    (isOpen_iInter_of_finite fun r ↦ isOpen_iInter_of_finite fun d ↦
      isOpen_lt (continuous_abs.comp ((continuous_apply d).comp (continuous_apply r)))
        continuous_const)

/-- Rayleigh quotient upper bound by the top eigenvalue for a real Hermitian `4 × 4` matrix. -/
private lemma rayleigh_le_topEigVal_fin4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian)
    {x : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (M *ᵥ x) ≤ Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 x
  have hq : x ⬝ᵥ (M *ᵥ x) =
      ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hM i * (bas.repr y i) ^ 2 := by
    have hy : y = ∑ i : Fin 4, (bas.repr y i) • bas i := (bas.sum_repr y).symm
    have hMy : Matrix.toEuclideanLin M y =
        ∑ i : Fin 4, (bas.repr y i * Matrix.OrderedSVD.hermitianEigVal hM i) • bas i := by
      conv_lhs => rw [hy]; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hsym.apply_eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)),
        Matrix.OrderedSVD.hermitianEigVal_def, smul_smul]
      simp only [RCLike.ofReal_real_eq_id, id_eq]; rfl
    have hinn : x ⬝ᵥ (M *ᵥ x) = ⟪y, Matrix.toEuclideanLin M y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.toLpLin_apply, y, mul_comm]
    rw [hinn, hMy, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← OrthonormalBasis.repr_apply_apply]; ring
  have hsum1 : ∑ i : Fin 4, (bas.repr y i) ^ 2 = 1 := by
    have h1 : ∑ i : Fin 4, (bas.repr y i) ^ 2 = ‖y‖ ^ 2 := by
      rw [← bas.repr.norm_map y, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h1, EuclideanSpace.norm_sq_eq]
    simpa [dotProduct, y, Real.norm_eq_abs, sq_abs, sq] using hx
  rw [hq]
  calc
    ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hM i * (bas.repr y i) ^ 2
        ≤ ∑ i : Fin 4, Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ *
            (bas.repr y i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Matrix.OrderedSVD.hermitianEigVal_antitone hM (Fin.zero_le i)) (sq_nonneg _)
    _ = Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ := by
          rw [← Finset.mul_sum, hsum1, mul_one]

/-- If the top eigenvalue of a real Hermitian `4 × 4` matrix is strictly simple, any top
eigenvector lies in `hermitianEigenSpan hM {0}`. -/
private lemma mem_topEigenSpan_of_eig_fin4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsHermitian)
    (hgap : 0 < Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ -
      Matrix.OrderedSVD.hermitianEigVal hM ⟨1, by omega⟩)
    {y : EuclideanSpace ℝ (Fin 4)}
    (hy : M *ᵥ y.ofLp = Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ • y.ofLp) :
    y ∈ Matrix.OrderedSVD.hermitianEigenSpan hM {⟨0, by omega⟩} := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let bas := hsym.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have hcoeff0 : ∀ j : Fin 4, j ≠ ⟨0, by omega⟩ → bas.repr y j = 0 := fun j hj ↦ by
    have hge1 : (⟨1, by omega⟩ : Fin 4) ≤ j := by
      rw [Fin.le_iff_val_le_val]
      have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      change 1 ≤ (j : ℕ); omega
    have hlt : Matrix.OrderedSVD.hermitianEigVal hM j <
        Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ :=
      lt_of_le_of_lt (Matrix.OrderedSVD.hermitianEigVal_antitone hM hge1) (by linarith)
    have h1 : (Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal hM j) * bas.repr y j = 0 := by
      have ha : Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ * bas.repr y j =
          ⟪bas j, Matrix.toEuclideanLin M y⟫_ℝ := by
        rw [OrthonormalBasis.repr_apply_apply]
        have hMy : Matrix.toEuclideanLin M y =
            Matrix.OrderedSVD.hermitianEigVal hM ⟨0, by omega⟩ • y := by
          apply WithLp.ofLp_injective 2; exact hy
        rw [hMy, inner_smul_right]
      have hb : Matrix.OrderedSVD.hermitianEigVal hM j * bas.repr y j =
          ⟪bas j, Matrix.toEuclideanLin M y⟫_ℝ := by
        rw [OrthonormalBasis.repr_apply_apply, ← hsym (bas j) y,
          hsym.apply_eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)),
          Matrix.OrderedSVD.hermitianEigVal_def, inner_smul_left]
        simp only [RCLike.ofReal_real_eq_id, id_eq, conj_trivial]; rfl
      linarith
    exact (mul_eq_zero.mp h1).resolve_left (by linarith)
  have hy_eq : y = (bas.repr y ⟨0, by omega⟩) • bas ⟨0, by omega⟩ := by
    conv_lhs => rw [← bas.sum_repr y]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro j _ hj; rw [hcoeff0 j hj, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hy_eq, ← hermitianEigenSpan_singleton]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Congruence of `hermitianEigenSpan` along matrix equality. -/
private lemma hermitianEigenSpan_eq_of_eq {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (heq : M₁ = M₂) (S : Set (Fin n)) :
    Matrix.OrderedSVD.hermitianEigenSpan h₁ S = Matrix.OrderedSVD.hermitianEigenSpan h₂ S := by
  subst heq; rfl

/-- Deterministic perturbation bound `‖γ · A_RF(ω, D, γ) - limitOp ω‖ ≤ η / 800` on the good
frequency set. -/
private lemma theo1_operator_perturbation {N : ℕ} (hN : 1 ≤ N) {η D γ : ℝ}
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hγ0 : 0 < γ)
    (hD_gt1 : 1 < D) (hD_sub : D - 1 ≤ 2 * Real.exp 8 * γ)
    (hγL : ((1 + 48 / η ^ 2) * (16 * η⁻¹ * (2 * Real.exp 8)) + 32 / η ^ 2) * γ ≤ η / 800)
    (ω : Fin N → Fin 2 → ℝ) (hd1_gt : η < limitDenom ω)
    (hω_bd : ∀ (r : Fin N) (d : Fin 2), |ω r d| < η⁻¹) :
    ‖γ • rfTcaOperator (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ - limitOp ω‖ ≤
      η / 800 := by
  let L_lip : ℝ := (1 + 48 / η ^ 2) * (16 * η⁻¹ * (2 * Real.exp 8)) + 32 / η ^ 2
  set KD := rffGramMatrix (Matrix.of ω) (theo1X D)
  set K1 := rffGramMatrix (Matrix.of ω) (theo1X 1)
  have hKD_norm : ‖KD‖ ≤ 4 := by
    simpa using norm_rffGramMatrix_le hN (Matrix.of ω) (theo1X D)
  have hK1_norm : ‖K1‖ ≤ 4 := by
    simpa using norm_rffGramMatrix_le hN (Matrix.of ω) (theo1X 1)
  have hK_diff : ‖KD - K1‖ ≤ 16 * η⁻¹ * (D - 1) := by
    have hent : ∀ i j : Fin 4, |KD i j - K1 i j| ≤ 4 * η⁻¹ * (D - 1) := fun i j ↦ by
      dsimp only [KD, K1]
      rw [rffGramMatrix_eq_avg_atoms, rffGramMatrix_eq_avg_atoms]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, rffAtomMatrix_apply,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      rw [abs_of_pos (inv_pos.mpr hN0)]
      have hterm : ∀ r : Fin N,
          |Real.cos (∑ a : Fin 2, ω r a * (theo1X D a i - theo1X D a j)) -
            Real.cos (∑ a : Fin 2, ω r a * (theo1X 1 a i - theo1X 1 a j))| ≤
            4 * η⁻¹ * (D - 1) := fun r ↦ by
        have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ |x - y| := fun x y ↦ by
          rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h1 := Real.abs_sin_le_one ((x + y) / 2)
          have h2 := Real.abs_sin_le_abs (x := (x - y) / 2)
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
          calc
            2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
                ≤ 2 * 1 * (|x - y| / 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                    (abs_nonneg _) (by norm_num)
            _ = |x - y| := by ring
        refine le_trans (hcos_lip _ _) ?_
        have hdiff_arg :
            (∑ a : Fin 2, ω r a * (theo1X D a i - theo1X D a j)) -
              (∑ a : Fin 2, ω r a * (theo1X 1 a i - theo1X 1 a j)) =
            ω r 1 * ((theo1X D 1 i - theo1X 1 1 i) - (theo1X D 1 j - theo1X 1 1 j)) := by
          simp only [Fin.sum_univ_two, theo1X_row0_eq D]
          ring
        rw [hdiff_arg, abs_mul]
        have h1 : ∀ a : Fin 4, |theo1X D 1 a - theo1X 1 1 a| ≤ D - 1 := fun a ↦ by
          fin_cases a
          · change |(0 : ℝ) - 0| ≤ D - 1; simp; linarith
          · change |(0 : ℝ) - 0| ≤ D - 1; simp; linarith
          · change |-D - -1| ≤ D - 1
            rw [show -D - -1 = -(D - 1) by ring, abs_neg, abs_of_pos (by linarith)]
          · change |D - 1| ≤ D - 1
            rw [abs_of_pos (by linarith)]
        have h2 : |(theo1X D 1 i - theo1X 1 1 i) - (theo1X D 1 j - theo1X 1 1 j)| ≤
            2 * (D - 1) := by
          have hab := abs_sub (theo1X D 1 i - theo1X 1 1 i) (theo1X D 1 j - theo1X 1 1 j)
          linarith [hab, h1 i, h1 j]
        have hω1 : |ω r 1| ≤ η⁻¹ := (hω_bd r 1).le
        calc
          |ω r 1| * |(theo1X D 1 i - theo1X 1 1 i) - (theo1X D 1 j - theo1X 1 1 j)|
              ≤ η⁻¹ * (2 * (D - 1)) := mul_le_mul hω1 h2 (abs_nonneg _) (by positivity)
          _ ≤ 4 * η⁻¹ * (D - 1) := by
                nlinarith [show (0 : ℝ) < D - 1 by linarith, inv_pos.mpr hη_pos]
      calc
        (N : ℝ)⁻¹ * |∑ r : Fin N,
            (Real.cos (∑ a : Fin 2, ω r a * (theo1X D a i - theo1X D a j)) -
              Real.cos (∑ a : Fin 2, ω r a * (theo1X 1 a i - theo1X 1 a j)))|
            ≤ (N : ℝ)⁻¹ * ∑ r : Fin N,
                |Real.cos (∑ a : Fin 2, ω r a * (theo1X D a i - theo1X D a j)) -
                  Real.cos (∑ a : Fin 2, ω r a * (theo1X 1 a i - theo1X 1 a j))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _r : Fin N, (4 * η⁻¹ * (D - 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (by positivity)
        _ = 4 * η⁻¹ * (D - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hN0.ne']
    have hfrob : ‖KD - K1‖ ≤ Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2) := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖((Matrix.toEuclideanLin (KD - K1)).toContinuousLinearMap) x‖ ^ 2 ≤
          (∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcomp : (((Matrix.toEuclideanLin (KD - K1)).toContinuousLinearMap) x).ofLp i =
            ∑ j : Fin 4, (KD - K1) i j * x.ofLp j := rfl
        rw [Real.norm_eq_abs, sq_abs, hcomp]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (KD - K1) i j) (fun j ↦ x.ofLp j)
      have hS_nn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq2 : (Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2) * ‖x‖) ^ 2 =
          (∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS_nn]
      change ‖((Matrix.toEuclideanLin (KD - K1)).toContinuousLinearMap) x‖ ≤ _
      nlinarith [norm_nonneg (((Matrix.toEuclideanLin (KD - K1)).toContinuousLinearMap) x),
        mul_nonneg (Real.sqrt_nonneg (∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2))
          (norm_nonneg x)]
    have hfrob_le : Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2) ≤
        16 * η⁻¹ * (D - 1) := by
      have hsum : ∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2 ≤
          (16 * η⁻¹ * (D - 1)) ^ 2 := by
        calc
          ∑ i : Fin 4, ∑ j : Fin 4, ((KD - K1) i j) ^ 2
              ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (4 * η⁻¹ * (D - 1)) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                  rw [Matrix.sub_apply, ← sq_abs]
                  have hnn : (0 : ℝ) ≤ 4 * η⁻¹ * (D - 1) := by
                    have : 0 < D - 1 := by linarith
                    positivity
                  exact sq_le_sq' (by linarith [abs_nonneg (KD i j - K1 i j)]) (hent i j)
          _ = (16 * η⁻¹ * (D - 1)) ^ 2 := by simp; ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
    exact le_trans hfrob hfrob_le
  have hγA : γ • rfTcaOperator (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ =
      centeringMatrix 4 * schurTcaKernel KD eL γ * centeringMatrix 4 := by
    rw [rfTcaOperator_eq_rTcaOperator, ← rffGramMatrix_eq_mul, rTcaOperator_eq_smul,
      smul_smul, mul_inv_cancel₀ hγ0.ne', one_smul, theo1_label_vals.2.2]
  rw [hγA, centeringMatrix_schur_sub_limitOp]
  have hH_le : ‖centeringMatrix 4 * (schurTcaKernel KD eL γ -
      (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))) *
      centeringMatrix 4‖ ≤
      ‖schurTcaKernel KD eL γ -
        (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))‖ := by
    have hH1 := norm_centeringMatrix_le_one 4
    calc
      ‖centeringMatrix 4 * (schurTcaKernel KD eL γ -
          (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))) *
          centeringMatrix 4‖
          ≤ ‖centeringMatrix 4 * (schurTcaKernel KD eL γ -
              (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)))‖ *
            ‖centeringMatrix 4‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖centeringMatrix 4‖ * ‖schurTcaKernel KD eL γ -
              (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))‖) *
            ‖centeringMatrix 4‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖schurTcaKernel KD eL γ -
              (K1 - (limitDenom ω)⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))‖) * 1 := by
            gcongr
      _ = _ := by ring
  refine le_trans hH_le ?_
  set dD := γ + eL ⬝ᵥ (KD *ᵥ eL)
  set d1 := limitDenom ω
  have hdD_gt : η / 2 ≤ dD := by
    have hdiff_d : |eL ⬝ᵥ (KD *ᵥ eL) - d1| ≤ ‖KD - K1‖ := by
      have h1 : eL ⬝ᵥ (KD *ᵥ eL) - d1 = eL ⬝ᵥ ((KD - K1) *ᵥ eL) :=
        limitDenom_sub_quad ω KD
      rw [h1]
      have hLL : eL ⬝ᵥ eL = 1 := by simpa using theo1_basis_orthonormal 2 2
      simpa [hLL] using abs_dotProduct_mulVec_le_norm (KD - K1) eL
    have hsmall : ‖KD - K1‖ ≤ η / 2 := by
      have h1 : 16 * η⁻¹ * (D - 1) ≤ (16 * η⁻¹ * (2 * Real.exp 8)) * γ := by
        have := mul_le_mul_of_nonneg_left hD_sub (by positivity : (0 : ℝ) ≤ 16 * η⁻¹)
        linarith
      have h2 : 16 * η⁻¹ * (2 * Real.exp 8) ≤ L_lip := by
        dsimp only [L_lip]
        nlinarith [show (0 : ℝ) ≤ 48 / η ^ 2 * (16 * η⁻¹ * (2 * Real.exp 8)) by positivity,
          show (0 : ℝ) ≤ 32 / η ^ 2 by positivity]
      have h3 : (16 * η⁻¹ * (2 * Real.exp 8)) * γ ≤ L_lip * γ :=
        mul_le_mul_of_nonneg_right h2 hγ0.le
      linarith
    linarith [(abs_le.mp hdiff_d).1]
  have hdD_pos : 0 < dD := by linarith
  have hd1_pos : 0 < d1 := by linarith
  rw [schurTcaKernel_eq_sub]
  have hsplit : (KD - dD⁻¹ • Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL)) -
      (K1 - d1⁻¹ • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) =
      (KD - K1) -
      dD⁻¹ • (Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) - Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) -
      (dD⁻¹ - d1⁻¹) • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL) := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hnorm_vv : ∀ v w : Fin 4 → ℝ,
      ‖Matrix.vecMulVec v w‖ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ := fun v w ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hact : ((Matrix.toEuclideanLin (Matrix.vecMulVec v w)).toContinuousLinearMap) x =
        (w ⬝ᵥ x.ofLp) • WithLp.toLp 2 v := by
      apply WithLp.ofLp_injective 2
      ext i
      change ∑ j : Fin 4, v i * w j * x.ofLp j = (∑ j : Fin 4, w j * x.ofLp j) * v i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    change ‖((Matrix.toEuclideanLin (Matrix.vecMulVec v w)).toContinuousLinearMap) x‖ ≤ _
    rw [hact, norm_smul, Real.norm_eq_abs]
    have hcs : |w ⬝ᵥ x.ofLp| ≤ ‖WithLp.toLp 2 w‖ * ‖x‖ := by
      have h1 : w ⬝ᵥ x.ofLp = ⟪WithLp.toLp 2 w, x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      rw [h1]; exact abs_real_inner_le_norm _ _
    calc
      |w ⬝ᵥ x.ofLp| * ‖WithLp.toLp 2 v‖ ≤ (‖WithLp.toLp 2 w‖ * ‖x‖) * ‖WithLp.toLp 2 v‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖ * ‖x‖ := by ring
  have heL_norm : ‖WithLp.toLp 2 eL‖ = 1 := by
    have h1 : ‖WithLp.toLp 2 eL‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hLL : eL ⬝ᵥ eL = 1 := by simpa using theo1_basis_orthonormal 2 2
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hLL
    nlinarith [norm_nonneg (WithLp.toLp 2 eL)]
  have hmul_norm : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
      ‖WithLp.toLp 2 (M *ᵥ eL)‖ ≤ ‖M‖ := fun M ↦ by
    have h1 : WithLp.toLp 2 (M *ᵥ eL) =
        ((Matrix.toEuclideanLin M).toContinuousLinearMap) (WithLp.toLp 2 eL) := by
      apply WithLp.ofLp_injective 2; rfl
    rw [h1]
    have hle := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin M).toContinuousLinearMap) (WithLp.toLp 2 eL)
    rw [heL_norm, mul_one] at hle
    exact hle
  have hvv_diff : ‖Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) -
      Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)‖ ≤ 8 * ‖KD - K1‖ := by
    have hdec : Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) - Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL) =
        Matrix.vecMulVec ((KD - K1) *ᵥ eL) (KD *ᵥ eL) +
        Matrix.vecMulVec (K1 *ᵥ eL) ((KD - K1) *ᵥ eL) := by
      ext i j; simp [Matrix.vecMulVec_apply, Matrix.sub_mulVec]; ring
    rw [hdec]
    have h1 := le_trans (hnorm_vv _ _)
      (mul_le_mul (hmul_norm (KD - K1)) (le_trans (hmul_norm KD) hKD_norm) (norm_nonneg _)
        (norm_nonneg _))
    have h2 := le_trans (hnorm_vv _ _)
      (mul_le_mul (le_trans (hmul_norm K1) hK1_norm) (hmul_norm (KD - K1)) (norm_nonneg _)
        (by norm_num))
    linarith [norm_add_le (Matrix.vecMulVec ((KD - K1) *ᵥ eL) (KD *ᵥ eL))
      (Matrix.vecMulVec (K1 *ᵥ eL) ((KD - K1) *ᵥ eL))]
  have hvv_K1 : ‖Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)‖ ≤ 16 := by
    have h1 := le_trans (hnorm_vv _ _)
      (mul_le_mul (le_trans (hmul_norm K1) hK1_norm) (le_trans (hmul_norm K1) hK1_norm)
        (norm_nonneg _) (by norm_num))
    linarith
  have hinv_diff : |dD⁻¹ - d1⁻¹| ≤ (γ + ‖KD - K1‖) / (η ^ 2 / 2) := by
    have hsub_inv : dD⁻¹ - d1⁻¹ = (d1 - dD) / (dD * d1) := by
      field_simp [hdD_pos.ne', hd1_pos.ne']
    rw [hsub_inv, abs_div, abs_of_pos (mul_pos hdD_pos hd1_pos)]
    have hnum : |d1 - dD| ≤ γ + ‖KD - K1‖ := by
      have h1 : d1 - dD = -γ - eL ⬝ᵥ ((KD - K1) *ᵥ eL) := by
        have hsub := limitDenom_sub_quad ω KD
        dsimp only [d1, dD]; linarith
      have hLL : eL ⬝ᵥ eL = 1 := by simpa using theo1_basis_orthonormal 2 2
      have h2 : |eL ⬝ᵥ ((KD - K1) *ᵥ eL)| ≤ ‖KD - K1‖ := by
        simpa [hLL] using abs_dotProduct_mulVec_le_norm (KD - K1) eL
      rw [h1]
      linarith [abs_sub (-γ) (eL ⬝ᵥ ((KD - K1) *ᵥ eL)), abs_neg γ, abs_of_pos hγ0]
    have hden : η ^ 2 / 2 ≤ dD * d1 := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have ht1 : ‖dD⁻¹ • (Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) -
      Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))‖ ≤ (16 / η) * ‖KD - K1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdD_pos)]
    have hinv : dD⁻¹ ≤ 2 / η := by
      rw [inv_le_iff_one_le_mul₀ hdD_pos]
      have h1 : (1 : ℝ) = (2 / η) * (η / 2) := by field_simp [hη_pos.ne']
      have h2 : (2 / η) * (η / 2) ≤ (2 / η) * dD := mul_le_mul_of_nonneg_left hdD_gt (by positivity)
      linarith
    calc
      dD⁻¹ * ‖Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) - Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)‖
          ≤ (2 / η) * (8 * ‖KD - K1‖) := mul_le_mul hinv hvv_diff (norm_nonneg _) (by positivity)
      _ = (16 / η) * ‖KD - K1‖ := by ring
  have ht2 : ‖(dD⁻¹ - d1⁻¹) • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)‖ ≤
      (32 / η ^ 2) * (γ + ‖KD - K1‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |dD⁻¹ - d1⁻¹| * ‖Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)‖
          ≤ ((γ + ‖KD - K1‖) / (η ^ 2 / 2)) * 16 :=
            mul_le_mul hinv_diff hvv_K1 (norm_nonneg _) (by positivity)
      _ = (32 / η ^ 2) * (γ + ‖KD - K1‖) := by ring
  have htri : ‖(KD - K1) -
      dD⁻¹ • (Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) - Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)) -
      (dD⁻¹ - d1⁻¹) • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)‖ ≤
      ‖KD - K1‖ + (16 / η) * ‖KD - K1‖ + (32 / η ^ 2) * (γ + ‖KD - K1‖) := by
    have h1 := norm_sub_le ((KD - K1) - dD⁻¹ • (Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) -
        Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)))
      ((dD⁻¹ - d1⁻¹) • Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL))
    have h2 := norm_sub_le (KD - K1) (dD⁻¹ • (Matrix.vecMulVec (KD *ᵥ eL) (KD *ᵥ eL) -
        Matrix.vecMulVec (K1 *ᵥ eL) (K1 *ᵥ eL)))
    linarith
  have hcomb : ‖KD - K1‖ + (16 / η) * ‖KD - K1‖ + (32 / η ^ 2) * (γ + ‖KD - K1‖) ≤
      L_lip * γ := by
    have h1 : ‖KD - K1‖ ≤ (16 * η⁻¹ * (2 * Real.exp 8)) * γ := by
      have := mul_le_mul_of_nonneg_left hD_sub (by positivity : (0 : ℝ) ≤ 16 * η⁻¹)
      linarith
    have h16 : 16 / η ≤ 16 / η ^ 2 := by
      have hsq : η ^ 2 ≤ η := by nlinarith
      have hinv := one_div_le_one_div_of_le (sq_pos_of_pos hη_pos) hsq
      have h16' := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 16)
      rw [mul_one_div, mul_one_div] at h16'
      exact h16'
    have hcoeff : 1 + 16 / η + 32 / η ^ 2 ≤ 1 + 48 / η ^ 2 := by
      linarith [show 16 / η ^ 2 + 32 / η ^ 2 = 48 / η ^ 2 by ring]
    have hprod := mul_le_mul hcoeff h1 (norm_nonneg _) (by positivity)
    dsimp only [L_lip]
    linarith
  exact le_trans htri (le_trans hcomb hγL)

/-- Davis–Kahan closeness of a feasible RF-TCA top eigenvector to a unit top eigenvector of
`limitOp ω`. -/
private lemma theo1_davis_kahan_close {N : ℕ} (hN : 1 ≤ N) {η D γ : ℝ}
    (hη_pos : 0 < η) (hγ0 : 0 < γ) (ω : Fin N → Fin 2 → ℝ)
    (hd1_gt : η < limitDenom ω) (hP_gt : η < |limitGapPoly ω|)
    (hpert : ‖γ • rfTcaOperator (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ - limitOp ω‖ ≤
      η / 800)
    (W_ω : Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ)
    (hfeas : IsRfTcaFeasible (rffMatrix (Matrix.of ω) (theo1X D)) W_ω)
    (heig : WithLp.toLp 2 (fun i : Fin 4 ↦
        (centeringMatrix 4 * (rffMatrix (Matrix.of ω) (theo1X D))ᵀ * W_ω) i 0) ∈
      Matrix.OrderedSVD.hermitianEigenSpan
        (rfTcaOperator_isHermitian (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ)
        {⟨0, by omega⟩})
    (u0 : EuclideanSpace ℝ (Fin 4)) (hu0_norm : ‖u0‖ = 1)
    (hu0_mem : u0 ∈ Matrix.OrderedSVD.hermitianEigenSpan (limitOp_isHermitian ω) {⟨0, by omega⟩}) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖s • WithLp.toLp 2 (fun i : Fin 4 ↦
        (centeringMatrix 4 * (rffMatrix (Matrix.of ω) (theo1X D))ᵀ * W_ω) i 0) - u0‖ ≤ 1 / 50 := by
  let uVec : Fin 4 → ℝ :=
    fun i ↦ (centeringMatrix 4 * (rffMatrix (Matrix.of ω) (theo1X D))ᵀ * W_ω) i 0
  let A0 := limitOp ω
  let hA0 := limitOp_isHermitian ω
  let Aγ := rfTcaOperator (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ
  let hAγ := rfTcaOperator_isHermitian (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ
  let Bγ := γ • Aγ
  have hBγ : Bγ.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hAγ.eq]
  let E := Bγ - A0
  have hE : E.IsHermitian := hBγ.sub hA0
  have hA0E : A0 + E = Bγ := by dsimp only [E]; abel
  have hE_norm : ‖E‖ ≤ η / 800 := hpert
  have hd_le4 : limitDenom ω ≤ 4 := by
    have hK1_le4 : ‖rffGramMatrix (Matrix.of ω) (theo1X 1)‖ ≤ 4 := by
      simpa using norm_rffGramMatrix_le hN (Matrix.of ω) (theo1X 1)
    have hLL : eL ⬝ᵥ eL = 1 := by simpa using theo1_basis_orthonormal 2 2
    have h1 := abs_dotProduct_mulVec_le_norm (rffGramMatrix (Matrix.of ω) (theo1X 1)) eL
    rw [hLL, mul_one] at h1
    exact le_trans (le_abs_self _) (le_trans h1 hK1_le4)
  have hgap0 : η / 4 ≤ Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ -
      Matrix.OrderedSVD.hermitianEigVal hA0 ⟨1, by omega⟩ := by
    have h1 := (limitOp_spectrum_and_orth ω (lt_trans hη_pos hd1_gt)
      (abs_pos.mp (lt_trans hη_pos hP_gt))).1
    have h2 : η / 4 ≤ |limitGapPoly ω| / limitDenom ω := by
      rw [div_le_div_iff₀ (by norm_num) (lt_trans hη_pos hd1_gt)]
      nlinarith [hP_gt]
    exact le_trans h2 h1
  have hBγ_gap : 0 < Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ -
      Matrix.OrderedSVD.hermitianEigVal hBγ ⟨1, by omega⟩ := by
    have hw0 : |Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩| ≤ ‖E‖ := by
      rw [Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀,
        Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀]
      exact Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hBγ hA0 _
    have hw1 : |Matrix.OrderedSVD.hermitianEigVal hBγ ⟨1, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal hA0 ⟨1, by omega⟩| ≤ ‖E‖ := by
      rw [Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀,
        Matrix.OrderedSVD.hermitianEigVal_eq_eigenvalues₀]
      exact Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hBγ hA0 _
    have h0' : Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ - η / 800 ≤
        Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ := by
      linarith [(abs_le.mp (le_trans hw0 hE_norm)).1]
    have h1' : Matrix.OrderedSVD.hermitianEigVal hBγ ⟨1, by omega⟩ ≤
        Matrix.OrderedSVD.hermitianEigVal hA0 ⟨1, by omega⟩ + η / 800 := by
      linarith [(abs_le.mp (le_trans hw1 hE_norm)).2]
    linarith
  have hu_norm : ‖WithLp.toLp 2 uVec‖ = 1 := by
    have horth := (isRfTcaFeasible_iff_orthonormalCols _ _).mp hfeas
    have h1 : ‖WithLp.toLp 2 uVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let M := centeringMatrix 4 * (rffMatrix (Matrix.of ω) (theo1X D))ᵀ * W_ω
      have h : (Mᵀ * M) 0 0 = 1 := congrFun (congrFun horth 0) 0
      rw [Matrix.mul_apply] at h
      simpa [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq, uVec, M] using h
    nlinarith [norm_nonneg (WithLp.toLp 2 uVec)]
  have hu_eig_Bγ : Bγ *ᵥ uVec = Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ • uVec := by
    have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAγ
    have hspanA := hermitianEigenSpan_singleton hAγ ⟨0, by omega⟩
    dsimp only at hspanA
    rw [← hspanA, Submodule.mem_span_singleton] at heig
    obtain ⟨c, hc⟩ := heig
    have hA_act : Aγ *ᵥ uVec = Matrix.OrderedSVD.hermitianEigVal hAγ ⟨0, by omega⟩ • uVec := by
      have hb := hsymA.apply_eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) ⟨0, by omega⟩
      have h1 : Matrix.toEuclideanLin Aγ (WithLp.toLp 2 uVec) =
          Matrix.OrderedSVD.hermitianEigVal hAγ ⟨0, by omega⟩ • WithLp.toLp 2 uVec := by
        rw [← hc, map_smul, hb, Matrix.OrderedSVD.hermitianEigVal_def, smul_comm]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      exact congrArg WithLp.ofLp h1
    have hB_act : Bγ *ᵥ uVec =
        (γ * Matrix.OrderedSVD.hermitianEigVal hAγ ⟨0, by omega⟩) • uVec := by
      dsimp only [Bγ]; rw [Matrix.smul_mulVec, hA_act, smul_smul]
    have hlam_eq : γ * Matrix.OrderedSVD.hermitianEigVal hAγ ⟨0, by omega⟩ =
        Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ := by
      have hu_dot : uVec ⬝ᵥ uVec = 1 := by
        have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 uVec)
        rw [hu_norm, one_pow] at h
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
      have hle : γ * Matrix.OrderedSVD.hermitianEigVal hAγ ⟨0, by omega⟩ ≤
          Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ := by
        have h1 := rayleigh_le_topEigVal_fin4 hBγ hu_dot
        rwa [hB_act, dotProduct_smul, hu_dot, smul_eq_mul, mul_one] at h1
      have hge : Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ ≤
          γ * Matrix.OrderedSVD.hermitianEigVal hAγ ⟨0, by omega⟩ := by
        have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBγ
        let v0 := hsymB.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
          ⟨0, by omega⟩
        have hv0_dot : v0.ofLp ⬝ᵥ v0.ofLp = 1 := by
          have h := EuclideanSpace.norm_sq_eq v0
          rw [OrthonormalBasis.norm_eq_one _ _, one_pow] at h
          simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
        have hv0_eig : Bγ *ᵥ v0.ofLp =
            Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ • v0.ofLp := by
          have hb := hsymB.apply_eigenvectorBasis
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) ⟨0, by omega⟩
          rw [Matrix.OrderedSVD.hermitianEigVal_def]; exact congrArg WithLp.ofLp hb
        have h1 := rayleigh_le_topEigVal_fin4 hAγ hv0_dot
        have h2 := mul_le_mul_of_nonneg_left h1 hγ0.le
        have h3 : γ * (v0.ofLp ⬝ᵥ (Aγ *ᵥ v0.ofLp)) =
            Matrix.OrderedSVD.hermitianEigVal hBγ ⟨0, by omega⟩ := by
          rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec]
          change v0.ofLp ⬝ᵥ (Bγ *ᵥ v0.ofLp) = _
          rw [hv0_eig, dotProduct_smul, hv0_dot, smul_eq_mul, mul_one]
        linarith
      exact le_antisymm hle hge
    rwa [hlam_eq] at hB_act
  have hu_mem_Bγ : WithLp.toLp 2 uVec ∈
      Matrix.OrderedSVD.hermitianEigenSpan (hA0.add hE) {⟨0, by omega⟩} := by
    rw [hermitianEigenSpan_eq_of_eq (hA0.add hE) hBγ hA0E]
    exact mem_topEigenSpan_of_eig_fin4 hBγ hBγ_gap hu_eig_Bγ
  have hsin := davis_kahan_eigenvector_sinTheta hA0 hE ⟨0, by omega⟩
    (by positivity : 0 < η / 4) (fun h ↦ by simp at h) (fun _ ↦ hgap0)
    hu0_norm hu_norm hu0_mem hu_mem_Bγ
  let s : ℝ := if 0 ≤ ⟪WithLp.toLp 2 uVec, u0⟫_ℝ then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
  have hs_abs : |s| = 1 := by rcases hs_cases with h | h <;> rw [h] <;> norm_num
  have hsu_norm : ‖s • WithLp.toLp 2 uVec‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs_abs, hu_norm, mul_one]
  have hinner_nn : 0 ≤ ⟪s • WithLp.toLp 2 uVec, u0⟫_ℝ := by
    rw [inner_smul_left, conj_trivial]
    dsimp only [s]; split_ifs with h <;> linarith
  have hsub := norm_sub_le_sqrt_two_mul_sinThetaVec hsu_norm hu0_norm hinner_nn
  have hsin_same : sinThetaVec (s • WithLp.toLp 2 uVec) u0 =
      sinThetaVec (WithLp.toLp 2 uVec) u0 := by
    rw [sinThetaVec_eq_sqrt_of_norm_one hsu_norm hu0_norm,
      sinThetaVec_eq_sqrt_of_norm_one hu_norm hu0_norm, inner_smul_left, conj_trivial]
    rcases hs_cases with h | h <;> rw [h] <;> simp
  rw [hsin_same] at hsub
  have hsin_le : sinThetaVec (WithLp.toLp 2 uVec) u0 ≤ 1 / 100 := by
    have hdiv : 2 * ‖E‖ / (η / 4) ≤ 2 * (η / 800) / (η / 4) := by gcongr
    have hval : 2 * (η / 800) / (η / 4) = 1 / 100 := by field_simp [hη_pos.ne']; ring
    linarith
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  exact ⟨s, hs_cases, by nlinarith [Real.sqrt_nonneg 2]⟩

/-- **Counterexample to Literal Theorem 1 (`theo:perf_RF_TCA`, `main.tex:517`)**:
For every purported constant `C > 0` depending only on the relative eigen-gap `Δ̃_λ`, there exist
`N ≥ 1`, a pairwise-distinct 4-point 2D dataset `X ∈ ℝ^{2 × 4}` with balanced split
`n_S = n_T = 2`, and `γ > 0` such that:
1. `K = gaussianKernelMatrix 1 X` is strictly positive definite;
2. `(λ_0(A_R) - λ_1(A_R)) / ‖K‖₂ = 1` identically;
3. `C * intrinsicDim K * Real.log 4 / (1 / 10)² ≤ N`;
4. an `AEStronglyMeasurable` RF-TCA top-eigenvector solver `WRF` genuinely exists; and
5. for EVERY `AEStronglyMeasurable` RF-TCA top-eigenvector solver `WRF` and EVERY `W ∈ ℝ^{4 × 1}`,
   even under optimal per-sample sign alignment, the expected Frobenius error strictly exceeds
   `1 / 10`. -/
theorem theo_perf_rf_tca_literal_false (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (_ : 1 ≤ N)
      (X : Matrix (Fin 2) (Fin 4) ℝ) (isSource : Fin 4 → Bool) (γ : ℝ),
      0 < γ ∧
      (∀ i j : Fin 4, i ≠ j → (fun d ↦ X d i) ≠ (fun d ↦ X d j)) ∧
      sourceCount isSource = 2 ∧ targetCount isSource = 2 ∧
      (gaussianKernelMatrix 1 X).PosDef ∧
      (Matrix.OrderedSVD.hermitianEigVal
          (rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 X)
            (tcaLabelVec isSource) γ)
          ⟨0, by omega⟩ -
        Matrix.OrderedSVD.hermitianEigVal
          (rTcaOperator_isHermitian (gaussianKernelMatrix_isHermitian 1 X)
            (tcaLabelVec isSource) γ)
          ⟨1, by omega⟩) / ‖gaussianKernelMatrix 1 X‖ = 1 ∧
      C * intrinsicDim (gaussianKernelMatrix 1 X) * Real.log 4 / (1 / 10 : ℝ) ^ 2 ≤ N ∧
      (∃ WRF : Matrix (Fin N) (Fin 2) ℝ → Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ,
        AEStronglyMeasurable WRF (rffMeasure N 2 1) ∧
        (∀ᵐ Ω ∂(rffMeasure N 2 1), IsRfTcaFeasible (rffMatrix Ω X) (WRF Ω)) ∧
        (∀ᵐ Ω ∂(rffMeasure N 2 1),
          WithLp.toLp 2 (fun i : Fin 4 ↦
              (centeringMatrix 4 * (rffMatrix Ω X)ᵀ * WRF Ω) i 0) ∈
            Matrix.OrderedSVD.hermitianEigenSpan
              (rfTcaOperator_isHermitian (rffMatrix Ω X) (tcaLabelVec isSource) γ)
              {⟨0, by omega⟩})) ∧
      (∀ (WRF : Matrix (Fin N) (Fin 2) ℝ → Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ),
        AEStronglyMeasurable WRF (rffMeasure N 2 1) →
        (∀ᵐ Ω ∂(rffMeasure N 2 1), IsRfTcaFeasible (rffMatrix Ω X) (WRF Ω)) →
        (∀ᵐ Ω ∂(rffMeasure N 2 1),
          WithLp.toLp 2 (fun i : Fin 4 ↦
              (centeringMatrix 4 * (rffMatrix Ω X)ᵀ * WRF Ω) i 0) ∈
            Matrix.OrderedSVD.hermitianEigenSpan
              (rfTcaOperator_isHermitian (rffMatrix Ω X) (tcaLabelVec isSource) γ)
              {⟨0, by omega⟩}) →
        ∀ W : Matrix (Fin 4) (Fin 1) ℝ,
          (1 / 10 : ℝ) <
            ∫ Ω : Matrix (Fin N) (Fin 2) ℝ,
              min
                (frobNorm (centeringMatrix 4 * (rffMatrix Ω X)ᵀ * WRF Ω -
                  centeringMatrix 4 * gaussianKernelMatrix 1 X * W))
                (frobNorm (-(centeringMatrix 4 * (rffMatrix Ω X)ᵀ * WRF Ω) -
                  centeringMatrix 4 * gaussianKernelMatrix 1 X * W))
              ∂(rffMeasure N 2 1)) := by
  let N : ℕ := Nat.ceil (C * 4 * Real.log 4 / (1 / 10 : ℝ) ^ 2) + 1
  have hN : 1 ≤ N := by omega
  let μN := Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1
  have _ : IsProbabilityMeasure (rffRowMeasure 2 1) := isProbabilityMeasure_rffRowMeasure 2 1
  have _ : IsProbabilityMeasure μN := Measure.pi.instIsProbabilityMeasure _
  let U : ℕ → Set (Fin N → Fin 2 → ℝ) := fun k ↦
    let η : ℝ := 1 / ((k : ℝ) + 1)
    {ω | η < limitDenom ω ∧ η < |limitGapPoly ω| ∧ ∀ (r : Fin N) (d : Fin 2), |ω r d| < η⁻¹}
  have hU_mono : Monotone U := fun k₁ k₂ hk ω hω ↦ by
    have hη : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hinv : (1 / ((k₁ : ℝ) + 1))⁻¹ ≤ (1 / ((k₂ : ℝ) + 1))⁻¹ := by
      simp only [one_div, inv_inv]; exact_mod_cast Nat.add_le_add_right hk 1
    exact ⟨lt_of_le_of_lt hη hω.1, lt_of_le_of_lt hη hω.2.1,
      fun r d ↦ lt_of_lt_of_le (hω.2.2 r d) hinv⟩
  have hU_union : ⋃ k : ℕ, U k = {ω | 0 < limitDenom ω ∧ limitGapPoly ω ≠ 0} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, U]
    constructor
    · rintro ⟨k, h1, h2, _⟩
      have hη_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨lt_trans hη_pos h1, abs_pos.mp (lt_trans hη_pos h2)⟩
    · rintro ⟨hd, hP⟩
      have hP_pos : 0 < |limitGapPoly ω| := abs_pos.mpr hP
      let Mω : ℝ := Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin 2 ↦ |ω p.1 p.2|
      let k : ℕ := Nat.ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω) + 1
      refine ⟨k, ?_, ?_, ?_⟩
      · have hk_gt : 1 / limitDenom ω < (k : ℝ) + 1 := by
          have hc := Nat.le_ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω)
          have h1 : 1 / limitDenom ω ≤ max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have hk' : (Nat.ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω) : ℝ) + 1 ≤
              (k : ℝ) := by exact_mod_cast le_rfl
          linarith
        rw [one_div_lt (by positivity) hd]
        exact hk_gt
      · have hk_gt : 1 / |limitGapPoly ω| < (k : ℝ) + 1 := by
          have hc := Nat.le_ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω)
          have h1 : 1 / |limitGapPoly ω| ≤ max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω :=
            le_trans (le_max_right _ _) (le_max_left _ _)
          have hk' : (Nat.ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω) : ℝ) + 1 ≤
              (k : ℝ) := by exact_mod_cast le_rfl
          linarith
        rw [one_div_lt (by positivity) hP_pos]
        exact hk_gt
      · intro r d
        rw [one_div, inv_inv]
        have hle : |ω r d| ≤ Mω := Finset.le_sup' (f := fun p : Fin N × Fin 2 ↦ |ω p.1 p.2|)
          (Finset.mem_univ (r, d))
        have hc := Nat.le_ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω)
        have h1 : Mω ≤ max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω := le_max_right _ _
        have hk' : (Nat.ceil (max (max (1 / limitDenom ω) (1 / |limitGapPoly ω|)) Mω) : ℝ) + 1 ≤
            (k : ℝ) := by exact_mod_cast le_rfl
        linarith
  have hU_full : μN (⋃ k : ℕ, U k) = 1 := by
    rw [hU_union]
    have hcompl : {ω : Fin N → Fin 2 → ℝ | 0 < limitDenom ω ∧ limitGapPoly ω ≠ 0}ᶜ =
        {ω | limitDenom ω * limitGapPoly ω = 0} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mul_eq_zero]
      have hd_nn : 0 ≤ limitDenom ω := limitDenom_nonneg ω
      constructor
      · intro h
        by_cases hd0 : limitDenom ω = 0
        · exact Or.inl hd0
        · exact Or.inr (by_contra fun hP ↦ h ⟨lt_of_le_of_ne hd_nn (Ne.symm hd0), hP⟩)
      · rintro (hd0 | hP0) ⟨hd, hP⟩
        · linarith
        · exact hP hP0
    have hnull : μN {ω : Fin N → Fin 2 → ℝ | 0 < limitDenom ω ∧ limitGapPoly ω ≠ 0}ᶜ = 0 := by
      rw [hcompl]; exact rff_limit_nonzero_ae hN
    have hmeas_union : MeasurableSet (⋃ k : ℕ, U k) :=
      MeasurableSet.iUnion fun k ↦ (isOpen_theo1GoodSet N k).measurableSet
    rw [hU_union] at hmeas_union
    exact (MeasureTheory.prob_compl_eq_zero_iff hmeas_union).mp hnull
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μN) hU_mono
  rw [hU_full] at htend
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal (9 / 10 : ℝ) < μN (U k) :=
    htend.eventually (Ioi_mem_nhds (by
      rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)))
  obtain ⟨k0, hk0⟩ := hev.exists
  set η : ℝ := 1 / ((k0 : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k0]) (by positivity)
  have hμU_ge : (9 / 10 : ℝ) ≤ μN.real (U k0) := by
    rw [Measure.real_def]
    have := ENNReal.toReal_mono (measure_ne_top μN (U k0)) hk0.le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  let L_lip : ℝ := (1 + 48 / η ^ 2) * (16 * η⁻¹ * (2 * Real.exp 8)) + 32 / η ^ 2
  have hL_pos : 0 < L_lip := by positivity
  let γ : ℝ := min (1 / 100) ((η / 800) / L_lip)
  have hγ0 : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le100 : γ ≤ 1 / 100 := min_le_left _ _
  have hγL : L_lip * γ ≤ η / 800 := by
    have h1 : γ ≤ (η / 800) / L_lip := min_le_right _ _
    rwa [le_div_iff₀ hL_pos, mul_comm] at h1
  obtain ⟨D, hD_gt1, hD_le2, hD_sub, hgap_one⟩ := theo1_exists_D_gap_one hγ0 hγ_le100
  obtain ⟨hX_dist, hK_pd⟩ := theo1X_distinct_and_posDef (by linarith : 0 < D)
  obtain ⟨hS_cnt, hT_cnt, _⟩ := theo1_label_vals
  have hdim_le4 : intrinsicDim (gaussianKernelMatrix 1 (theo1X D)) ≤ 4 := by
    rw [intrinsicDim_gaussianKernelMatrix]
    simp only [Nat.cast_ofNat]
    exact div_le_of_le_mul₀ (norm_gaussianKernelMatrix_pos (by omega) 1 (theo1X D)).le
      (by norm_num) (by linarith [one_le_norm_gaussianKernelMatrix (by omega) 1 (theo1X D)])
  have hN_req : C * intrinsicDim (gaussianKernelMatrix 1 (theo1X D)) * Real.log 4 /
      (1 / 10 : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 : C * intrinsicDim (gaussianKernelMatrix 1 (theo1X D)) * Real.log 4 /
        (1 / 10 : ℝ) ^ 2 ≤ C * 4 * Real.log 4 / (1 / 10 : ℝ) ^ 2 := by gcongr
    have h2 : C * 4 * Real.log 4 / (1 / 10 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (C * 4 * Real.log 4 / (1 / 10 : ℝ) ^ 2)
      have hN' : (Nat.ceil (C * 4 * Real.log 4 / (1 / 10 : ℝ) ^ 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_succ _
      linarith
    exact le_trans h1 h2
  have hex_solver := exists_measurable_rfTca_solver (N := N) hN (D := D) hγ0 hγ_le100
  refine ⟨N, hN, theo1X D, theo1IsSource, γ, hγ0, hX_dist, hS_cnt, hT_cnt, hK_pd,
    hgap_one, hN_req, hex_solver, ?_⟩
  intro WRF hWRF_meas hWRF_feas hWRF_eig W
  let K := gaussianKernelMatrix 1 (theo1X D)
  let mVec : Fin 4 → ℝ := fun i ↦ (centeringMatrix 4 * K * W) i 0
  let uOf : Matrix (Fin N) (Fin 2) ℝ → Fin 4 → ℝ :=
    fun Ω i ↦ (centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω) i 0
  let errOf : Matrix (Fin N) (Fin 2) ℝ → ℝ := fun Ω ↦
    min (frobNorm (centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω -
          centeringMatrix 4 * K * W))
        (frobNorm (-(centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω) -
          centeringMatrix 4 * K * W))
  have herr_eq_vec : ∀ Ω, errOf Ω =
      min ‖WithLp.toLp 2 (uOf Ω) - WithLp.toLp 2 mVec‖
          ‖-(WithLp.toLp 2 (uOf Ω)) - WithLp.toLp 2 mVec‖ := fun Ω ↦ by
    have hcol : ∀ (M : Matrix (Fin 4) (Fin 1) ℝ),
        frobNorm M = ‖WithLp.toLp 2 (fun i : Fin 4 ↦ M i 0)‖ := fun M ↦ by
      rw [frobNorm_eq_sqrt_sum_col_sq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [errOf]
    rw [hcol, hcol]
    refine congrArg₂ min (congrArg norm ?_) (congrArg norm ?_)
    · apply WithLp.ofLp_injective 2; ext i; simp [uOf, mVec]
    · apply WithLp.ofLp_injective 2; ext i; simp [uOf, mVec]
  have hB_pert : ∀ ω ∈ U k0,
      ‖γ • rfTcaOperator (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ - limitOp ω‖ ≤
        η / 800 := fun ω hω ↦
    theo1_operator_perturbation hN hη_pos hη_le1 hγ0 hD_gt1 hD_sub hγL ω hω.1 hω.2.2
  have hUk0_meas : MeasurableSet (U k0) := (isOpen_theo1GoodSet N k0).measurableSet
  have hU_rot : rot90 N ⁻¹' U k0 = U k0 := by
    ext ω
    simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, limitDenom_rot90, limitGapPoly_rot90,
      abs_neg]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r d ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun r d ↦ ?_⟩⟩
    · fin_cases d
      · simpa [rot90_apply_one] using h3 r 1
      · simpa [rot90_apply_zero] using h3 r 0
    · fin_cases d
      · simpa [rot90_apply_zero] using h3 r 1
      · simpa [rot90_apply_one] using h3 r 0
  have hmp_of := measurePreserving_of_rffMeasure N 2 1
  have hmp_rot := measurePreserving_rot90 N
  have hfeas_ae : ∀ᵐ ω ∂μN,
      IsRfTcaFeasible (rffMatrix (Matrix.of ω) (theo1X D)) (WRF (Matrix.of ω)) :=
    hmp_of.quasiMeasurePreserving.ae hWRF_feas
  have heig_ae : ∀ᵐ ω ∂μN,
      WithLp.toLp 2 (uOf (Matrix.of ω)) ∈
        Matrix.OrderedSVD.hermitianEigenSpan
          (rfTcaOperator_isHermitian (rffMatrix (Matrix.of ω) (theo1X D)) theo1ℓ γ)
          {⟨0, by omega⟩} :=
    hmp_of.quasiMeasurePreserving.ae hWRF_eig
  have hfeas_rot_ae : ∀ᵐ ω ∂μN,
      IsRfTcaFeasible (rffMatrix (Matrix.of (rot90 N ω)) (theo1X D))
        (WRF (Matrix.of (rot90 N ω))) :=
    hmp_rot.quasiMeasurePreserving.ae hfeas_ae
  have heig_rot_ae : ∀ᵐ ω ∂μN,
      WithLp.toLp 2 (uOf (Matrix.of (rot90 N ω))) ∈
        Matrix.OrderedSVD.hermitianEigenSpan
          (rfTcaOperator_isHermitian (rffMatrix (Matrix.of (rot90 N ω)) (theo1X D)) theo1ℓ γ)
          {⟨0, by omega⟩} :=
    hmp_rot.quasiMeasurePreserving.ae heig_ae
  have hpair_lb : ∀ᵐ ω ∂μN, ω ∈ U k0 →
      (1 : ℝ) ≤ errOf (Matrix.of ω) + errOf (Matrix.of (rot90 N ω)) := by
    filter_upwards [hfeas_ae, heig_ae, hfeas_rot_ae, heig_rot_ae] with ω hf1 he1 hf2 he2 hω
    have hω_rot : rot90 N ω ∈ U k0 := by rwa [← Set.mem_preimage, hU_rot]
    let hA0 := limitOp_isHermitian ω
    let hA0r := limitOp_isHermitian (rot90 N ω)
    let hsym0 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA0
    let u0 : EuclideanSpace ℝ (Fin 4) :=
      hsym0.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) ⟨0, by omega⟩
    have hu0_norm : ‖u0‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    have hu0_mem : u0 ∈ Matrix.OrderedSVD.hermitianEigenSpan hA0 {⟨0, by omega⟩} := by
      rw [← hermitianEigenSpan_singleton]
      exact Submodule.subset_span (Set.mem_singleton _)
    let v0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (rotQ *ᵥ u0.ofLp)
    have hu0_dot : u0.ofLp ⬝ᵥ u0.ofLp = 1 := by
      have h := EuclideanSpace.norm_sq_eq u0
      rw [hu0_norm, one_pow] at h
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
    have hv0_norm : ‖v0‖ = 1 := by
      have hdot : v0.ofLp ⬝ᵥ v0.ofLp = 1 := by
        dsimp only [v0]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          rotQ_transpose_mul, Matrix.one_mulVec, dotProduct_comm, hu0_dot]
      have h1 : ‖v0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot
      nlinarith [norm_nonneg v0]
    have hv0_mem : v0 ∈ Matrix.OrderedSVD.hermitianEigenSpan hA0r {⟨0, by omega⟩} := by
      have hsymr := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA0r
      let basr := hsymr.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
      have hA0_v0 : limitOp (rot90 N ω) *ᵥ v0.ofLp =
          Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ • v0.ofLp := by
        have hbu : limitOp ω *ᵥ u0.ofLp =
            Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ • u0.ofLp := by
          rw [Matrix.OrderedSVD.hermitianEigVal_def]
          exact congrArg WithLp.ofLp (hsym0.apply_eigenvectorBasis
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) ⟨0, by omega⟩)
        dsimp only [v0]
        rw [limitOp_rot90, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u0.ofLp rotQᵀ rotQ,
          rotQ_transpose_mul, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hbu, Matrix.mulVec_smul]
      have hlam_eq : Matrix.OrderedSVD.hermitianEigVal hA0r ⟨0, by omega⟩ =
          Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ := by
        have hge : Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ ≤
            Matrix.OrderedSVD.hermitianEigVal hA0r ⟨0, by omega⟩ := by
          have hv0_dot : v0.ofLp ⬝ᵥ v0.ofLp = 1 := by
            have h := EuclideanSpace.norm_sq_eq v0
            rw [hv0_norm, one_pow] at h
            simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
          have h1 : v0.ofLp ⬝ᵥ (limitOp (rot90 N ω) *ᵥ v0.ofLp) =
              Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ := by
            rw [hA0_v0, dotProduct_smul, hv0_dot, smul_eq_mul, mul_one]
          linarith [rayleigh_le_topEigVal_fin4 hA0r hv0_dot]
        have hle : Matrix.OrderedSVD.hermitianEigVal hA0r ⟨0, by omega⟩ ≤
            Matrix.OrderedSVD.hermitianEigVal hA0 ⟨0, by omega⟩ := by
          let w0 := basr ⟨0, by omega⟩
          let z0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (rotQᵀ *ᵥ w0.ofLp)
          have hw0_dot : w0.ofLp ⬝ᵥ w0.ofLp = 1 := by
            have h := EuclideanSpace.norm_sq_eq w0
            rw [OrthonormalBasis.norm_eq_one _ _, one_pow] at h
            simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h.symm
          have hz0_dot : z0.ofLp ⬝ᵥ z0.ofLp = 1 := by
            dsimp only [z0]
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              Matrix.mulVec_mulVec, rotQ_mul_transpose, Matrix.one_mulVec, dotProduct_comm, hw0_dot]
          have h1 : z0.ofLp ⬝ᵥ (limitOp ω *ᵥ z0.ofLp) =
              Matrix.OrderedSVD.hermitianEigVal hA0r ⟨0, by omega⟩ := by
            have hbw : limitOp (rot90 N ω) *ᵥ w0.ofLp =
                Matrix.OrderedSVD.hermitianEigVal hA0r ⟨0, by omega⟩ • w0.ofLp := by
              rw [Matrix.OrderedSVD.hermitianEigVal_def]
              exact congrArg WithLp.ofLp (hsymr.apply_eigenvectorBasis
                (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) ⟨0, by omega⟩)
            have hq : z0.ofLp ⬝ᵥ (limitOp ω *ᵥ z0.ofLp) =
                w0.ofLp ⬝ᵥ (limitOp (rot90 N ω) *ᵥ w0.ofLp) := by
              dsimp only [z0]
              conv_rhs =>
                rw [limitOp_rot90, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            rw [hq, hbw, dotProduct_smul, hw0_dot, smul_eq_mul, mul_one]
          linarith [rayleigh_le_topEigVal_fin4 hA0 hz0_dot]
        exact le_antisymm hle hge
      rw [← hlam_eq] at hA0_v0
      have hgapr : 0 < Matrix.OrderedSVD.hermitianEigVal hA0r ⟨0, by omega⟩ -
          Matrix.OrderedSVD.hermitianEigVal hA0r ⟨1, by omega⟩ := by
        have h1 := (limitOp_spectrum_and_orth (rot90 N ω) (lt_trans hη_pos hω_rot.1)
          (abs_pos.mp (lt_trans hη_pos hω_rot.2.1))).1
        exact lt_of_lt_of_le (div_pos (lt_trans hη_pos hω_rot.2.1) (lt_trans hη_pos hω_rot.1)) h1
      exact mem_topEigenSpan_of_eig_fin4 hA0r hgapr hA0_v0
    obtain ⟨s1, hs1, hdk1⟩ := theo1_davis_kahan_close hN hη_pos hγ0 ω hω.1 hω.2.1
      (hB_pert ω hω) (WRF (Matrix.of ω)) hf1 he1 u0 hu0_norm hu0_mem
    obtain ⟨s2, hs2, hdk2⟩ := theo1_davis_kahan_close hN hη_pos hγ0 (rot90 N ω) hω_rot.1
      hω_rot.2.1 (hB_pert (rot90 N ω) hω_rot) (WRF (Matrix.of (rot90 N ω))) hf2 he2 v0
      hv0_norm hv0_mem
    have horth_uv : ⟪v0, u0⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have h := (limitOp_spectrum_and_orth ω (lt_trans hη_pos hω.1)
        (abs_pos.mp (lt_trans hη_pos hω.2.1))).2 u0.ofLp hu0_dot hu0_mem
      simpa [dotProduct, v0, mul_comm] using h
    have hdist_orth : ∀ (t1 t2 : ℝ), (t1 = 1 ∨ t1 = -1) → (t2 = 1 ∨ t2 = -1) →
        Real.sqrt 2 ≤ ‖t1 • u0 - WithLp.toLp 2 mVec‖ + ‖t2 • v0 - WithLp.toLp 2 mVec‖ := by
      intro t1 t2 ht1 ht2
      have htri := norm_sub_le (t1 • u0 - WithLp.toLp 2 mVec) (t2 • v0 - WithLp.toLp 2 mVec)
      have hsub : (t1 • u0 - WithLp.toLp 2 mVec) - (t2 • v0 - WithLp.toLp 2 mVec) =
          t1 • u0 - t2 • v0 := by abel
      rw [hsub] at htri
      have hsq : ‖t1 • u0 - t2 • v0‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu0_norm, hv0_norm, mul_one, mul_one, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_comm v0 u0, horth_uv]
        have h1 : |t1| = 1 := by rcases ht1 with h | h <;> rw [h] <;> norm_num
        have h2 : |t2| = 1 := by rcases ht2 with h | h <;> rw [h] <;> norm_num
        rw [h1, h2]; ring
      have hnorm_eq : ‖t1 • u0 - t2 • v0‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      linarith
    have hpert_min : ∀ (x y : EuclideanSpace ℝ (Fin 4)) (s : ℝ),
        (s = 1 ∨ s = -1) → ‖s • x - y‖ ≤ 1 / 50 →
        min ‖y - WithLp.toLp 2 mVec‖ ‖-y - WithLp.toLp 2 mVec‖ - 1 / 50 ≤
          min ‖x - WithLp.toLp 2 mVec‖ ‖-x - WithLp.toLp 2 mVec‖ := fun x y s hs hxy ↦ by
      have h1 : ‖y - WithLp.toLp 2 mVec‖ - 1 / 50 ≤ ‖s • x - WithLp.toLp 2 mVec‖ := by
        have := norm_add_le (s • x - WithLp.toLp 2 mVec) (y - s • x)
        have hadd : (s • x - WithLp.toLp 2 mVec) + (y - s • x) = y - WithLp.toLp 2 mVec := by abel
        rw [hadd, norm_sub_rev y (s • x)] at this
        linarith
      have h2 : ‖-y - WithLp.toLp 2 mVec‖ - 1 / 50 ≤ ‖-(s • x) - WithLp.toLp 2 mVec‖ := by
        have := norm_add_le (-(s • x) - WithLp.toLp 2 mVec) (s • x - y)
        have hadd : (-(s • x) - WithLp.toLp 2 mVec) + (s • x - y) = -y - WithLp.toLp 2 mVec := by
          abel
        rw [hadd] at this
        linarith
      rcases hs with rfl | rfl
      · simp only [one_smul] at h1 h2
        exact le_min (le_trans (sub_le_sub_right (min_le_left _ _) _) h1)
          (le_trans (sub_le_sub_right (min_le_right _ _) _) h2)
      · simp only [neg_one_smul, neg_neg] at h1 h2
        exact le_min (le_trans (sub_le_sub_right (min_le_right _ _) _) h2)
          (le_trans (sub_le_sub_right (min_le_left _ _) _) h1)
    have hp1 := hpert_min (WithLp.toLp 2 (uOf (Matrix.of ω))) u0 s1 hs1 hdk1
    have hp2 := hpert_min (WithLp.toLp 2 (uOf (Matrix.of (rot90 N ω)))) v0 s2 hs2 hdk2
    have hsum_uv : Real.sqrt 2 ≤
        min ‖u0 - WithLp.toLp 2 mVec‖ ‖-u0 - WithLp.toLp 2 mVec‖ +
        min ‖v0 - WithLp.toLp 2 mVec‖ ‖-v0 - WithLp.toLp 2 mVec‖ := by
      rcases le_total ‖u0 - WithLp.toLp 2 mVec‖ ‖-u0 - WithLp.toLp 2 mVec‖ with hu | hu <;>
      rcases le_total ‖v0 - WithLp.toLp 2 mVec‖ ‖-v0 - WithLp.toLp 2 mVec‖ with hv | hv
      · rw [min_eq_left hu, min_eq_left hv]
        simpa using hdist_orth 1 1 (Or.inl rfl) (Or.inl rfl)
      · rw [min_eq_left hu, min_eq_right hv]
        simpa using hdist_orth 1 (-1) (Or.inl rfl) (Or.inr rfl)
      · rw [min_eq_right hu, min_eq_left hv]
        simpa using hdist_orth (-1) 1 (Or.inr rfl) (Or.inl rfl)
      · rw [min_eq_right hu, min_eq_right hv]
        simpa using hdist_orth (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have hsqrt2_gt : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [herr_eq_vec (Matrix.of ω), herr_eq_vec (Matrix.of (rot90 N ω))]
    linarith
  have herr_meas : AEStronglyMeasurable errOf (rffMeasure N 2 1) := by
    have hWRF_ent : ∀ (r : Fin N ⊕ Fin N) (j : Fin 1),
        AEStronglyMeasurable (fun Ω ↦ WRF Ω r j) (rffMeasure N 2 1) := fun r j ↦
      ((continuous_apply j).comp (continuous_apply r) :
        Continuous fun M : Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ ↦ M r j).comp_aestronglyMeasurable
          hWRF_meas
    have hrff_ent : ∀ (r : Fin N ⊕ Fin N) (i : Fin 4),
        Continuous (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦ rffMatrix Ω (theo1X D) r i) := fun r i ↦ by
      have hΩ : ∀ (k : Fin N) (a : Fin 2), Continuous fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦ Ω k a :=
        fun k a ↦ (continuous_apply a).comp (continuous_apply k)
      cases r with
      | inl k =>
        simp_rw [rffMatrix_inl_apply, Matrix.mul_apply]
        fun_prop
      | inr k =>
        simp_rw [rffMatrix_inr_apply, Matrix.mul_apply]
        fun_prop
    have hu_ent : ∀ i : Fin 4,
        AEStronglyMeasurable (fun Ω ↦ uOf Ω i) (rffMeasure N 2 1) := fun i ↦ by
      simp_rw [uOf, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦ ?_
      have h1 : AEStronglyMeasurable (fun Ω : Matrix (Fin N) (Fin 2) ℝ ↦
          ∑ a : Fin 4, centeringMatrix 4 i a * rffMatrix Ω (theo1X D) r a) (rffMeasure N 2 1) :=
        Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦
          (continuous_const.mul (hrff_ent r a)).aestronglyMeasurable
      exact h1.mul (hWRF_ent r 0)
    have hnorm_meas : ∀ s : ℝ, AEStronglyMeasurable
        (fun Ω ↦ Real.sqrt (∑ i : Fin 4, (s * uOf Ω i - mVec i) ^ 2)) (rffMeasure N 2 1) :=
      fun s ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (((aestronglyMeasurable_const.mul (hu_ent i)).sub aestronglyMeasurable_const).pow 2))
    have hrew : errOf = fun Ω ↦
        min (Real.sqrt (∑ i : Fin 4, (1 * uOf Ω i - mVec i) ^ 2))
            (Real.sqrt (∑ i : Fin 4, ((-1) * uOf Ω i - mVec i) ^ 2)) := by
      ext Ω
      rw [herr_eq_vec Ω]
      refine congrArg₂ min ?_ ?_ <;>
        (rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_;
          simp [Real.norm_eq_abs, sq_abs])
    rw [hrew]
    exact (continuous_fst.min continuous_snd).comp_aestronglyMeasurable
      ((hnorm_meas 1).prodMk (hnorm_meas (-1)))
  have herr_int : Integrable errOf (rffMeasure N 2 1) := by
    refine Integrable.of_bound herr_meas (1 + ‖WithLp.toLp 2 mVec‖) ?_
    filter_upwards [hWRF_feas] with Ω hfeas
    have hu_norm : ‖WithLp.toLp 2 (uOf Ω)‖ = 1 := by
      have horth := (isRfTcaFeasible_iff_orthonormalCols _ _).mp hfeas
      have h1 : ‖WithLp.toLp 2 (uOf Ω)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        let M := centeringMatrix 4 * (rffMatrix Ω (theo1X D))ᵀ * WRF Ω
        have h : (Mᵀ * M) 0 0 = 1 := congrFun (congrFun horth 0) 0
        rw [Matrix.mul_apply] at h
        simpa [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq, uOf, M] using h
      nlinarith [norm_nonneg (WithLp.toLp 2 (uOf Ω))]
    have herr_nn : 0 ≤ errOf Ω := by
      rw [herr_eq_vec Ω]; exact le_min (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg herr_nn, herr_eq_vec Ω]
    exact le_trans (min_le_left _ _)
      (le_trans (norm_sub_le _ _) (by rw [hu_norm]))
  have herr_pi_int : Integrable (fun ω : Fin N → Fin 2 → ℝ ↦ errOf (Matrix.of ω)) μN :=
    hmp_of.integrable_comp_of_integrable herr_int
  have hrot_int :
      ∫ ω in U k0, errOf (Matrix.of (rot90 N ω)) ∂μN = ∫ ω in U k0, errOf (Matrix.of ω) ∂μN := by
    have hpre_ind :
        ∫ ω in U k0, errOf (Matrix.of (rot90 N ω)) ∂μN =
          ∫ ω, Set.indicator (U k0) (fun ω ↦ errOf (Matrix.of ω)) (rot90 N ω) ∂μN := by
      rw [← integral_indicator hUk0_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ U k0
      · have hω' : rot90 N ω ∈ U k0 := by rwa [← Set.mem_preimage, hU_rot]
        simp [Set.indicator_of_mem, hω, hω']
      · have hω' : rot90 N ω ∉ U k0 := by rwa [← Set.mem_preimage, hU_rot]
        simp [Set.indicator_of_notMem, hω, hω']
    have hm : Measure.map (rot90 N) μN = μN := hmp_rot.map_eq
    have hmap := integral_map (μ := μN) (φ := rot90 N)
      (f := Set.indicator (U k0) (fun ω ↦ errOf (Matrix.of ω)))
      hmp_rot.measurable.aemeasurable
      (by rw [hm]; exact (herr_pi_int.indicator hUk0_meas).aestronglyMeasurable)
    rw [hm] at hmap
    rw [hpre_ind, ← hmap, integral_indicator hUk0_meas]
  have hbridge := integral_rffMeasure N 2 1 (f := errOf) herr_meas
  change (1 / 10 : ℝ) < ∫ Ω, errOf Ω ∂(rffMeasure N 2 1)
  rw [hbridge]
  have hset_le : ∫ ω in U k0, errOf (Matrix.of ω) ∂μN ≤ ∫ ω, errOf (Matrix.of ω) ∂μN :=
    setIntegral_le_integral (s := U k0) herr_pi_int (Filter.Eventually.of_forall fun ω ↦ by
      change (0 : ℝ) ≤ errOf (Matrix.of ω)
      rw [herr_eq_vec]; exact le_min (norm_nonneg _) (norm_nonneg _))
  have hsum_ge : μN.real (U k0) ≤
      ∫ ω in U k0, (errOf (Matrix.of ω) + errOf (Matrix.of (rot90 N ω))) ∂μN := by
    have hrot_int' : IntegrableOn (fun ω ↦ errOf (Matrix.of (rot90 N ω))) (U k0) μN :=
      (hmp_rot.integrable_comp_of_integrable herr_pi_int).integrableOn
    calc
      μN.real (U k0) = ∫ _ω in U k0, (1 : ℝ) ∂μN := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω in U k0, (errOf (Matrix.of ω) + errOf (Matrix.of (rot90 N ω))) ∂μN :=
          setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μN (U k0)))
            (herr_pi_int.integrableOn.add hrot_int')
            (by
              change ∀ᵐ ω ∂(μN.restrict (U k0)),
                (1 : ℝ) ≤ errOf (Matrix.of ω) + errOf (Matrix.of (rot90 N ω))
              rw [ae_restrict_iff' hUk0_meas]
              exact hpair_lb)
  have hrot_int' : IntegrableOn (fun ω ↦ errOf (Matrix.of (rot90 N ω))) (U k0) μN :=
    (hmp_rot.integrable_comp_of_integrable herr_pi_int).integrableOn
  rw [integral_add herr_pi_int.integrableOn hrot_int', hrot_int] at hsum_ge
  linarith

end MainCounterexample

end Papers.arxiv_2311_04686
