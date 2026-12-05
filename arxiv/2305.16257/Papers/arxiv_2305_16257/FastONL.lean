module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v1),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.OnlineAlgorithms
public import Papers.arxiv_2305_16257.SpectralApproximation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FastONL Regret Bounds (Theorem 5.3) and Complexity Corollary 5.4 (`arXiv:2305.16257v1`)

Formalizes Section 5.2 (Repaired Theorem 5.3 and Corollary 5.4) and Appendix C.1 of Baojian Zhou,
Yifan Sun, and Reza Babanezhad (*"Fast Online Node Labeling for Very Large Graphs"*,
`arXiv:2305.16257v1`) under standard Lean axioms, together with a joint non-vacuity witness on
`K_4`.

## Main declarations

* `Papers.«arxiv-2305.16257».theorem_5_2_kernelInv3_universal`,
  `Papers.«arxiv-2305.16257».theorem_5_2_kernelInv3_alg3`,
  `Papers.«arxiv-2305.16257».theorem_5_2_kernelInv4_universal`,
  `Papers.«arxiv-2305.16257».theorem_5_2_kernelInv4_alg3`,
  `Papers.«arxiv-2305.16257».theorem_5_2_kernelInv4_one_alg3`: repaired `FastONL` regret bounds
  (`thm:regret-fastonl`).
* `Papers.«arxiv-2305.16257».l2_opNorm_invSqrtDegDiag_mul_resMat_mul_sqrtDegDiag_le`,
  `Papers.«arxiv-2305.16257».cor_5_3_epsilon_sufficient`,
  `Papers.«arxiv-2305.16257».cor_5_3_per_iteration_complexity`: unweighted residual norm bound and
  `O(log n) ⊆ O(log^{3/2} n)` per-iteration complexity (`corollary:total-time-complexity`).
* `Papers.«arxiv-2305.16257».exists_fastONL_joint_witness`: `K_4` witness jointly inhabiting
  Theorems 5.1, 5.3, and Corollary 5.4.

## Source correspondence

* `main.tex:466-483`, `appendix.tex:960-1024` (`thm:regret-fastonl`,
  `corollary:total-time-complexity`).

## Conventions and clarifications

* Theorem 5.3 (`main.tex:466-472`, `appendix.tex:960-1024`) requires the repaired spectral
  conditions of Lemma B.3 (not `‖Z‖_2 ≤ 1 / α`) for PSDness of `symMat M_ε` and uses the
  corrected upper bound `λ_max(M) ≤ 2 n^γ` (`appendix.tex:1018` omits `2` and combines
  `√a + √b` as `√(a + b)` at `appendix.tex:1022`). The universal bound `D √(8 n^{1 + γ})` holds
  for all `k ≥ 2` and `D`, while `D √((1 + k^2) n^{1 + γ})` holds for all `k ≥ 3` and also for
  `k = 2` under Algorithm 3 (`D = √k`).
-/

public section

namespace Papers.arxiv_2305_16257

open Matrix BigOperators
open scoped Matrix.Norms.L2Operator

/-! ### 1. Repaired Theorem 5.3 (`thm:regret-fastonl`, `main.tex:466-472`,
`appendix.tex:960-1024`) -/

private lemma posSemidef_kernelInv3_Icc {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : (G.kernelInv3 β).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    change (G.kernelInv3 β)ᴴ = G.kernelInv3 β
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, G.kernelInv3_def, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul, ← G.normAdj_def, G.isSymm_normAdj.eq]) fun x ↦ ?_
  rw [star_trivial, G.kernelInv3_def, ← G.normAdj_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [G.dotProduct_normAdj_mulVec_le x]

private lemma fastONL_scaledOnlineRegret_le_of_approx {k n : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] [NeZero k] (hk : 2 ≤ k) (hcard : 2 ≤ Fintype.card V) {γ : ℝ}
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) (e : Fin n ≃ V) (y : Fin n → Fin k)
    {Mε : Matrix V V ℝ} (hMε_psd : (symMat Mε).PosSemidef)
    (hMε_tr : Mε.trace ≤ 2 * (Fintype.card V : ℝ) ^ (1 + γ))
    (hM_quad : ∀ x : V → ℝ, dotProduct x (regularizedKernel Kinv ((Fintype.card V : ℝ) ^ γ) *ᵥ x) ≤
      2 * (Fintype.card V : ℝ) ^ γ * dotProduct x x)
    {D Dgrad : ℝ} (hD_ge : Dgrad ≤ D)
    (hDgrad : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ Dgrad)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling Kinv ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let q := onlinePredictions (approxHalvedScore Mε D e) y
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
        (D + Dgrad) * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        (D + Dgrad) * Real.sqrt (2 * nV ^ (1 + γ)) := by
  intro nV lam q
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hDgrad_nn : 0 ≤ Dgrad :=
    (by rw [l2VecNorm_def]; exact norm_nonneg _ : 0 ≤ l2VecNorm (surrogateSubgrad 0 0)).trans
      (hDgrad 0 0)
  have hD_nn : 0 ≤ D := hDgrad_nn.trans hD_ge
  let score := approxHalvedScore (k := k) Mε D e
  let grads := onlineGrads score y
  let ψ := onlineScores score y
  have hgrads_Dg : ∀ t, l2VecNorm (grads t) ≤ Dgrad := fun t ↦ by
    dsimp only [grads]; rw [onlineGrads_apply_eq]; exact hDgrad (ψ t) (y t)
  have hgrads_D : ∀ t, l2VecNorm (grads t) ≤ D := fun t ↦ (hgrads_Dg t).trans hD_ge
  have hψ_grad : ∀ t : Fin n, surrogateSubgrad (ψ t) (y t) = grads t := fun t ↦
    (onlineGrads_apply_eq score y t).symm
  have htele := sum_dotProduct_approxHalvedScore_le hMε_psd e grads hgrads_D
  rw [approxRelaxation_zero_equiv Mε hD_nn e Fin.elim0, approxRelaxation_last] at htele
  have hQε_nn : 0 ≤ quadSmoothness Mε (aggGradMatrix grads e) := by
    rw [quadSmoothness_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← dotProduct_symMat_mulVec]
    simpa [star_trivial] using hMε_psd.dotProduct_mulVec_nonneg (aggGradMatrix grads e i)
  have hsqrtQε_nn : 0 ≤ Real.sqrt (quadSmoothness Mε (aggGradMatrix grads e)) := Real.sqrt_nonneg _
  have htrace_le : D * Real.sqrt Mε.trace ≤ D * Real.sqrt (2 * nV ^ (1 + γ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMε_tr) hD_nn
  have hQ_exact_le : quadSmoothness (regularizedKernel Kinv lam) (aggGradMatrix grads e) ≤
      Dgrad ^ 2 * (2 * nV ^ (1 + γ)) := by
    let G := aggGradMatrix grads e
    have hG_norm : ∑ i : Fin k, dotProduct (G i) (G i) ≤ nV * Dgrad ^ 2 := by
      have hG_eq : G = Matrix.of fun i u ↦ grads (e.symm u) i := aggGradMatrix_of_equiv grads e
      have hn_eq : (Fintype.card (Fin n) : ℝ) = nV := by
        simpa [nV] using congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr e)
      calc ∑ i : Fin k, dotProduct (G i) (G i)
          = ∑ i : Fin k, ∑ u : V, (grads (e.symm u) i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
              rw [hG_eq, Matrix.of_apply, sq]
        _ = ∑ u : V, ∑ i : Fin k, (grads (e.symm u) i) ^ 2 := Finset.sum_comm
        _ = ∑ t : Fin n, ∑ i : Fin k, (grads t i) ^ 2 :=
              Fintype.sum_equiv e.symm _ (fun t ↦ ∑ i : Fin k, (grads t i) ^ 2) fun _ ↦ rfl
        _ = ∑ t : Fin n, l2VecNorm (grads t) ^ 2 :=
              Finset.sum_congr rfl fun t _ ↦ (l2VecNorm_sq (grads t)).symm
        _ ≤ ∑ _t : Fin n, Dgrad ^ 2 := Finset.sum_le_sum fun t _ ↦ by
              have h0 : 0 ≤ l2VecNorm (grads t) := by rw [l2VecNorm_def]; exact norm_nonneg _
              nlinarith [hgrads_Dg t]
        _ = nV * Dgrad ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn_eq]
    have hquad : quadSmoothness (regularizedKernel Kinv lam) G ≤
        2 * nV ^ γ * ∑ i : Fin k, dotProduct (G i) (G i) := by
      rw [quadSmoothness_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hM_quad (G i)
    have h2lam_nn : 0 ≤ 2 * nV ^ γ := by positivity
    calc quadSmoothness (regularizedKernel Kinv lam) G
        ≤ 2 * nV ^ γ * (nV * Dgrad ^ 2) :=
            hquad.trans (mul_le_mul_of_nonneg_left hG_norm h2lam_nn)
      _ = Dgrad ^ 2 * (2 * (nV ^ (1 : ℝ) * nV ^ γ)) := by rw [Real.rpow_one]; ring
      _ = Dgrad ^ 2 * (2 * nV ^ (1 + γ)) := by rw [← Real.rpow_add hn]
  have hsqrtQ_exact : Real.sqrt (quadSmoothness (regularizedKernel Kinv lam)
      (aggGradMatrix grads e)) ≤ Dgrad * Real.sqrt (2 * nV ^ (1 + γ)) := by
    calc Real.sqrt (quadSmoothness (regularizedKernel Kinv lam) (aggGradMatrix grads e))
        ≤ Real.sqrt (Dgrad ^ 2 * (2 * nV ^ (1 + γ))) := Real.sqrt_le_sqrt hQ_exact_le
      _ = Real.sqrt (Dgrad ^ 2) * Real.sqrt (2 * nV ^ (1 + γ)) := Real.sqrt_mul (sq_nonneg Dgrad) _
      _ = Dgrad * Real.sqrt (2 * nV ^ (1 + γ)) := by rw [Real.sqrt_sq hDgrad_nn]
  have hreg1 : scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
      (D + Dgrad) * Real.sqrt (2 * nV ^ (1 + γ)) := by
    have hcomb := scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness_equiv hk hK hlam ψ e y
      hFne
    have hsum_eq : (∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t)) =
        ∑ t : Fin n, dotProduct (grads t) (approxHalvedScore Mε D e t
          (fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)) :=
      Finset.sum_congr rfl fun t _ ↦ by
        dsimp only [ψ]
        rw [hψ_grad t, onlineScores_eq]
    have hagg_eq : (Matrix.of fun i u ↦ surrogateSubgrad (ψ (e.symm u)) (y (e.symm u)) i) =
        aggGradMatrix grads e := by
      rw [aggGradMatrix_of_equiv]; congr 1; ext i u; rw [hψ_grad (e.symm u)]
    have hq_eq : q = fun t ↦ simplexProjPMF (ψ t) := funext fun t ↦ by
      dsimp only [q, ψ]; rw [onlinePredictions_def, onlineScores_def]
    rw [hsum_eq, hagg_eq, ← hq_eq] at hcomb
    dsimp only [nV, lam] at *
    linarith [show (D + Dgrad) * Real.sqrt (2 * (Fintype.card V : ℝ) ^ (1 + γ)) =
      D * Real.sqrt (2 * (Fintype.card V : ℝ) ^ (1 + γ)) +
        Dgrad * Real.sqrt (2 * (Fintype.card V : ℝ) ^ (1 + γ)) by ring]
  exact ⟨hreg1, (scaledOnlineRegret_paper_scale_le (by omega) Kinv lam e q y).trans hreg1⟩

private lemma two_mul_sqrt_le_paper_const {k : ℕ} (hk : 3 ≤ k) {D nV γ : ℝ} (hD : 0 ≤ D)
    (hnV : 0 ≤ nV) :
    2 * D * Real.sqrt (2 * nV ^ (1 + γ)) ≤ D * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by
  have h8 : (8 : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hcoef : 2 * Real.sqrt 2 ≤ Real.sqrt (1 + (k : ℝ) ^ 2) := by
    have hsq8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact hsq8 ▸ Real.sqrt_le_sqrt h8
  have hpow_nn : 0 ≤ nV ^ (1 + γ) := Real.rpow_nonneg hnV _
  calc 2 * D * Real.sqrt (2 * nV ^ (1 + γ))
      = D * ((2 * Real.sqrt 2) * Real.sqrt (nV ^ (1 + γ))) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
    _ ≤ D * (Real.sqrt (1 + (k : ℝ) ^ 2) * Real.sqrt (nV ^ (1 + γ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hD
    _ = D * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by
          rw [← Real.sqrt_mul (by positivity)]

private lemma alg3_subgrad_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ Dgrad : ℝ, Dgrad ≤ Real.sqrt (k : ℝ) ∧
      (∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ Dgrad) ∧
      ∀ {nV γ : ℝ}, 0 ≤ nV →
        (Real.sqrt (k : ℝ) + Dgrad) * Real.sqrt (2 * nV ^ (1 + γ)) ≤
          Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by
  let Dgrad : ℝ := if k = 2 then 1 / Real.sqrt 2 else Real.sqrt (k : ℝ)
  refine ⟨Dgrad, ?_, ?_, fun {nV γ} hnV ↦ ?_⟩
  · by_cases hk2 : k = 2
    · subst hk2; simp only [Dgrad, ↓reduceIte]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos), Nat.cast_ofNat, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · simp only [Dgrad, hk2, ↓reduceIte, le_rfl]
  · intro ψ c
    by_cases hk2 : k = 2
    · subst hk2; simpa [Dgrad] using l2VecNorm_surrogateSubgrad_le_fin_two ψ c
    · simp only [Dgrad, hk2, ↓reduceIte]
      exact l2VecNorm_surrogateSubgrad_le_sqrt_card hk ψ c
  · have hcoef : Real.sqrt (k : ℝ) + Dgrad ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) / 2) := by
      by_cases hk2 : k = 2
      · subst hk2; simp only [Dgrad, ↓reduceIte, Nat.cast_ofNat]
        have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        have h1 : Real.sqrt 2 + 1 / Real.sqrt 2 = 3 / Real.sqrt 2 := by
          field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
        have h2 : 3 / Real.sqrt 2 ≤ Real.sqrt 2 * Real.sqrt ((1 + (2 : ℝ) ^ 2) / 2) := by
          rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * ((1 + (2 : ℝ) ^ 2) / 2) = 5 by norm_num,
            div_le_iff₀ hsqrt2_pos, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) 2]
          nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · have hk3 : 3 ≤ k := by omega
        simp only [Dgrad, hk2, ↓reduceIte]
        calc Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) * 2 := by ring
          _ ≤ Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) / 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                refine Real.sqrt_le_sqrt ?_
                have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
                nlinarith
    have hpow_nn : 0 ≤ nV ^ (1 + γ) := Real.rpow_nonneg hnV _
    calc (Real.sqrt (k : ℝ) + Dgrad) * Real.sqrt (2 * nV ^ (1 + γ))
        ≤ (Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) / 2)) *
            Real.sqrt (2 * nV ^ (1 + γ)) :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
      _ = Real.sqrt (k : ℝ) *
            (Real.sqrt ((1 + (k : ℝ) ^ 2) / 2) * Real.sqrt (2 * nV ^ (1 + γ))) := by ring
      _ = Real.sqrt (k : ℝ) * Real.sqrt (((1 + (k : ℝ) ^ 2) / 2) * (2 * nV ^ (1 + γ))) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by ring_nf

/-- **Repaired Theorem 5.3 (Kernel 3, universal bound)**: for all `k ≥ 2`, `D ≥ max ‖∇_t‖_2`,
and `√((2 - α) / α) ‖D^{-1/2} R_ε D^{1/2}‖_2 ≤ 1`, `FastONL` satisfies
`symMat M_ε ≽ 0` and regret `≤ 2 D √(2 n^{1 + γ}) = D √(8 n^{1 + γ})` (and
`≤ D √((1 + k^2) n^{1 + γ})` whenever `k ≥ 3`). -/
theorem theorem_5_2_kernelInv3_universal {k n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero k] (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    (hcard : 2 ≤ Fintype.card V) {γ ε : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (e : Fin n ≃ V) (y : Fin n → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hZ : let nV : ℝ := (Fintype.card V : ℝ)
      let α : ℝ := nV / (nV + nV ^ γ)
      Real.sqrt ((2 - α) / α) *
        ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤ 1)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling (G.kernelInv3 ((Fintype.card V : ℝ) ^ (γ - 1)))
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let β : ℝ := nV ^ (γ - 1)
    let Kinv := G.kernelInv3 β
    let Mε := fastONLKernel3Mat G β lam ε
    let q := onlinePredictions (approxHalvedScore Mε D e) y
    (symMat Mε).PosSemidef ∧
      scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
        2 * D * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        2 * D * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      (3 ≤ k → scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        D * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ))) := by
  intro nV lam β Kinv Mε q
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hn _
  have hβ_le : β ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hn1 (sub_neg.mpr hγ.2)).le
  have hβ1 : β * nV < nV + lam := by
    have hbn : β * nV = lam := by
      dsimp only [β, lam]; rw [← Real.rpow_add_one hn.ne', sub_add_cancel]
    linarith
  have hα_eq : (nV + lam - β * nV) / (nV + lam) = nV / (nV + lam) := by
    have hbn : β * nV = lam := by
      dsimp only [β, lam]; rw [← Real.rpow_add_one hn.ne', sub_add_cancel]
    rw [hbn]; ring
  have hZ' : Real.sqrt ((2 - (nV + lam - β * nV) / (nV + lam)) /
      ((nV + lam - β * nV) / (nV + lam))) *
      ‖G.invSqrtDegDiag * fifoPushNormResMat G ε ((nV + lam - β * nV) / (nV + lam)) *
        G.sqrtDegDiag‖ ≤ 1 := by
    simpa only [hα_eq] using hZ
  have hMε_psd : (symMat Mε).PosSemidef := by
    simpa only [Mε, fastONLKernel3Mat_def] using
      posSemidef_symMat_approx_kernelInv3 G hG hlam hβ0 hβ1 hZ'
  have hMε_tr : Mε.trace ≤ 2 * nV ^ (1 + γ) :=
    (trace_fastONLKernel3Mat_le G hG hlam hβ0 hβ1 hε).2.trans
      (trace_regularizedKernel_kernelInv3_rpow_le G hcard γ)
  have hK : Kinv.PosSemidef := posSemidef_kernelInv3_Icc G hβ0.le hβ_le
  have hreg := fastONL_scaledOnlineRegret_le_of_approx hk hcard hK e y hMε_psd hMε_tr
    (dotProduct_regularizedKernel_kernelInv3_rpow_mulVec_le G hcard γ) le_rfl hD hFne
  have hD_nn : 0 ≤ D :=
    (by rw [l2VecNorm_def]; exact norm_nonneg _ : 0 ≤ l2VecNorm (surrogateSubgrad 0 0)).trans
      (hD 0 0)
  have h8 : (D + D) * Real.sqrt (2 * nV ^ (1 + γ)) = 2 * D * Real.sqrt (2 * nV ^ (1 + γ)) := by
    ring
  dsimp only at hreg
  rw [h8] at hreg
  exact ⟨hMε_psd, hreg.1, hreg.2, fun hk3 ↦
    hreg.2.trans (two_mul_sqrt_le_paper_const hk3 hD_nn hn.le)⟩

/-- **Repaired Theorem 5.3 (Kernel 3, Algorithm 3 `k · T_t`)**: with `D = √k` as in
Algorithm 3 (`main.tex:455`), the literal regret bound `√k · √((1 + k^2) n^{1 + γ})` holds
for ALL `k ≥ 2` (including `k = 2`). -/
theorem theorem_5_2_kernelInv3_alg3 {k n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [NeZero k]
    (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) (hcard : 2 ≤ Fintype.card V)
    {γ ε : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε) (e : Fin n ≃ V) (y : Fin n → Fin k)
    (hZ : let nV : ℝ := (Fintype.card V : ℝ)
      let α : ℝ := nV / (nV + nV ^ γ)
      Real.sqrt ((2 - α) / α) *
        ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤ 1)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling (G.kernelInv3 ((Fintype.card V : ℝ) ^ (γ - 1)))
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let β : ℝ := nV ^ (γ - 1)
    let Mε := fastONLKernel3Mat G β lam ε
    let q := onlinePredictions (fastONLScore Mε e) y
    (symMat Mε).PosSemidef ∧
      scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) (G.kernelInv3 β) lam e q y ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) (G.kernelInv3 β) lam e q y ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by
  intro nV lam β Mε q
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hn _
  have hβ_le : β ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hn1 (sub_neg.mpr hγ.2)).le
  have hβ1 : β * nV < nV + lam := by
    have hbn : β * nV = lam := by
      dsimp only [β, lam]; rw [← Real.rpow_add_one hn.ne', sub_add_cancel]
    linarith
  have hα_eq : (nV + lam - β * nV) / (nV + lam) = nV / (nV + lam) := by
    have hbn : β * nV = lam := by
      dsimp only [β, lam]; rw [← Real.rpow_add_one hn.ne', sub_add_cancel]
    rw [hbn]; ring
  have hZ' : Real.sqrt ((2 - (nV + lam - β * nV) / (nV + lam)) /
      ((nV + lam - β * nV) / (nV + lam))) *
      ‖G.invSqrtDegDiag * fifoPushNormResMat G ε ((nV + lam - β * nV) / (nV + lam)) *
        G.sqrtDegDiag‖ ≤ 1 := by
    simpa only [hα_eq] using hZ
  have hMε_psd : (symMat Mε).PosSemidef := by
    simpa only [Mε, fastONLKernel3Mat_def] using
      posSemidef_symMat_approx_kernelInv3 G hG hlam hβ0 hβ1 hZ'
  have hMε_tr : Mε.trace ≤ 2 * nV ^ (1 + γ) :=
    (trace_fastONLKernel3Mat_le G hG hlam hβ0 hβ1 hε).2.trans
      (trace_regularizedKernel_kernelInv3_rpow_le G hcard γ)
  have hK : (G.kernelInv3 β).PosSemidef := posSemidef_kernelInv3_Icc G hβ0.le hβ_le
  obtain ⟨Dgrad, hD_ge, hDgrad, hconst⟩ := alg3_subgrad_bound hk
  have hreg := fastONL_scaledOnlineRegret_le_of_approx hk hcard hK e y hMε_psd hMε_tr
    (dotProduct_regularizedKernel_kernelInv3_rpow_mulVec_le G hcard γ) hD_ge hDgrad hFne
  have hconst' := hconst (γ := γ) hn.le
  have hq_eq : q = onlinePredictions (approxHalvedScore Mε (Real.sqrt (k : ℝ)) e) y := by
    dsimp only [q]; congr 1; funext t hist; exact fastONLScore_def Mε e t hist
  rw [hq_eq]
  exact ⟨hMε_psd, hreg.1.trans hconst', hreg.2.trans hconst'⟩

private lemma kernel4_params {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let β : ℝ := 1 - lam / nV
    0 < nV ∧ 0 < lam ∧ 0 < β ∧ (nV * β + lam) / nV = 1 ∧ 0 < nV * β + lam := by
  intro nV lam β
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hlam_lt : lam < nV := by
    calc lam = nV ^ γ := rfl
      _ < nV ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn1 hγ.2
      _ = nV := Real.rpow_one nV
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hn).mpr hlam_lt)
  have hα1 : (nV * β + lam) / nV = 1 := by dsimp only [β]; field_simp [hn.ne']; ring
  have hα_num : 0 < nV * β + lam := by
    rw [← div_mul_cancel₀ (nV * β + lam) hn.ne', hα1]; positivity
  exact ⟨hn, hlam, hβ, hα1, hα_num⟩

/-- **Repaired Theorem 5.3 (Kernel 4, general positive `s`, universal bound)**: for `k ≥ 2`,
`D ≥ max ‖∇_t‖_2`, `s > 0`, and `√κ(M) ‖S^{-1/2} R_ε S^{1/2}‖_2 ≤ 1` (`α = 1`), `FastONL`
satisfies `symMat M_ε ≽ 0` and regret `≤ 2 D √(2 n^{1 + γ})` (and `≤ D √((1 + k^2) n^{1 + γ})`
when `k ≥ 3`). -/
theorem theorem_5_2_kernelInv4_universal {k n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [NeZero k] (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    (hcard : 2 ≤ Fintype.card V) {γ ε : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {s : V → ℝ} (hs : ∀ u, 0 < s u) (e : Fin n ≃ V) (y : Fin n → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hZ : Real.sqrt (spectralCondNum
        (posDef_regularizedKernel_kernelInv4_rpow G hcard γ s)) *
        ‖invSqrtDiag s * fifoPushUnnormScaledResMat G s ε 1 * sqrtDiag s‖ ≤ 1)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling (G.kernelInv4 (1 - (Fintype.card V : ℝ) ^ γ / (Fintype.card V : ℝ)) s)
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let β : ℝ := 1 - lam / nV
    let Kinv := G.kernelInv4 β s
    let Mε := fastONLKernel4Mat G s β lam ε
    let q := onlinePredictions (approxHalvedScore Mε D e) y
    (symMat Mε).PosSemidef ∧
      scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
        2 * D * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        2 * D * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      (3 ≤ k → scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        D * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ))) := by
  intro nV lam β Kinv Mε q
  obtain ⟨hn, hlam, hβ, hα1, hα_num⟩ := kernel4_params (V := V) hcard hγ
  have hZ' : (nV * β + lam) / nV *
      Real.sqrt (spectralCondNum (posDef_regularizedKernel_kernelInv4_rpow G hcard γ s)) *
      ‖invSqrtDiag s * fifoPushUnnormScaledResMat G s ε ((nV * β + lam) / nV) * sqrtDiag s‖ ≤
      1 := by
    have hα1' : (nV * β + lam) / nV = 1 := hα1
    simpa only [hα1', one_mul] using hZ
  have hMε_psd : (symMat Mε).PosSemidef := by
    simpa only [Mε, fastONLKernel4Mat_def] using
      posSemidef_symMat_approx_kernelInv4 G hG hlam hs hα_num hε
        (posDef_regularizedKernel_kernelInv4_rpow G hcard γ s) hZ'
  have hMε_tr : Mε.trace ≤ 2 * nV ^ (1 + γ) :=
    (trace_fastONLKernel4Mat_le G hG hlam hs hα_num hε).2.trans
      (trace_regularizedKernel_kernelInv4_rpow_le G hcard γ s)
  have hK : Kinv.PosSemidef := by
    dsimp only [Kinv]; rw [G.kernelInv4_def]
    exact (G.posDef_shift_conj_unnormLaplacian hβ s).posSemidef
  have hreg := fastONL_scaledOnlineRegret_le_of_approx hk hcard hK e y hMε_psd hMε_tr
    (dotProduct_regularizedKernel_kernelInv4_rpow_mulVec_le G hcard γ s) le_rfl hD hFne
  have hD_nn : 0 ≤ D :=
    (by rw [l2VecNorm_def]; exact norm_nonneg _ : 0 ≤ l2VecNorm (surrogateSubgrad 0 0)).trans
      (hD 0 0)
  have h8 : (D + D) * Real.sqrt (2 * nV ^ (1 + γ)) = 2 * D * Real.sqrt (2 * nV ^ (1 + γ)) := by
    ring
  dsimp only at hreg
  rw [h8] at hreg
  exact ⟨hMε_psd, hreg.1, hreg.2, fun hk3 ↦
    hreg.2.trans (two_mul_sqrt_le_paper_const hk3 hD_nn hn.le)⟩

/-- **Repaired Theorem 5.3 (Kernel 4, Algorithm 3 `k · T_t`)**: with `D = √k` (`main.tex:455`),
`FastONL` achieves `symMat M_ε ≽ 0` and regret `≤ √k √((1 + k^2) n^{1 + γ})` for all `k ≥ 2`. -/
theorem theorem_5_2_kernelInv4_alg3 {k n : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [NeZero k] (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    (hcard : 2 ≤ Fintype.card V) {γ ε : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {s : V → ℝ} (hs : ∀ u, 0 < s u) (e : Fin n ≃ V) (y : Fin n → Fin k)
    (hZ : Real.sqrt (spectralCondNum
        (posDef_regularizedKernel_kernelInv4_rpow G hcard γ s)) *
        ‖invSqrtDiag s * fifoPushUnnormScaledResMat G s ε 1 * sqrtDiag s‖ ≤ 1)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling (G.kernelInv4 (1 - (Fintype.card V : ℝ) ^ γ / (Fintype.card V : ℝ)) s)
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let β : ℝ := 1 - lam / nV
    let Mε := fastONLKernel4Mat G s β lam ε
    let q := onlinePredictions (fastONLScore Mε e) y
    (symMat Mε).PosSemidef ∧
      scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) (G.kernelInv4 β s) lam e q y ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) (G.kernelInv4 β s) lam e q y ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by
  intro nV lam β Mε q
  obtain ⟨hn, hlam, hβ, hα1, hα_num⟩ := kernel4_params (V := V) hcard hγ
  have hZ' : (nV * β + lam) / nV *
      Real.sqrt (spectralCondNum (posDef_regularizedKernel_kernelInv4_rpow G hcard γ s)) *
      ‖invSqrtDiag s * fifoPushUnnormScaledResMat G s ε ((nV * β + lam) / nV) * sqrtDiag s‖ ≤
      1 := by
    have hα1' : (nV * β + lam) / nV = 1 := hα1
    simpa only [hα1', one_mul] using hZ
  have hMε_psd : (symMat Mε).PosSemidef := by
    simpa only [Mε, fastONLKernel4Mat_def] using
      posSemidef_symMat_approx_kernelInv4 G hG hlam hs hα_num hε
        (posDef_regularizedKernel_kernelInv4_rpow G hcard γ s) hZ'
  have hMε_tr : Mε.trace ≤ 2 * nV ^ (1 + γ) :=
    (trace_fastONLKernel4Mat_le G hG hlam hs hα_num hε).2.trans
      (trace_regularizedKernel_kernelInv4_rpow_le G hcard γ s)
  have hK : (G.kernelInv4 β s).PosSemidef := by
    rw [G.kernelInv4_def]
    exact (G.posDef_shift_conj_unnormLaplacian hβ s).posSemidef
  obtain ⟨Dgrad, hD_ge, hDgrad, hconst⟩ := alg3_subgrad_bound hk
  have hreg := fastONL_scaledOnlineRegret_le_of_approx hk hcard hK e y hMε_psd hMε_tr
    (dotProduct_regularizedKernel_kernelInv4_rpow_mulVec_le G hcard γ s) hD_ge hDgrad hFne
  have hconst' := hconst (γ := γ) hn.le
  have hq_eq : q = onlinePredictions (approxHalvedScore Mε (Real.sqrt (k : ℝ)) e) y := by
    dsimp only [q]; congr 1; funext t hist; exact fastONLScore_def Mε e t hist
  rw [hq_eq]
  exact ⟨hMε_psd, hreg.1.trans hconst', hreg.2.trans hconst'⟩

/-- Unit-scaling (`s = 1`) specialization of **Repaired Theorem 5.3 (Kernel 4, Algorithm 3)**
using the explicit condition-number bound `√(1 + 2 D_max) ‖R_ε‖_2 ≤ 1`. -/
theorem theorem_5_2_kernelInv4_one_alg3 {k n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [NeZero k] (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    (hcard : 2 ≤ Fintype.card V) {γ ε : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (e : Fin n ≃ V) (y : Fin n → Fin k)
    (hZ : Real.sqrt (1 + 2 * G.maxWeightedDeg) * ‖fifoPushUnnormResMat G ε 1‖ ≤ 1)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling
        (G.kernelInv4 (1 - (Fintype.card V : ℝ) ^ γ / (Fintype.card V : ℝ)) (fun _ ↦ 1))
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let β : ℝ := 1 - lam / nV
    let Mε := fastONLKernel4Mat G (fun _ ↦ 1) β lam ε
    let q := onlinePredictions (fastONLScore Mε e) y
    (symMat Mε).PosSemidef ∧
      scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) (G.kernelInv4 β (fun _ ↦ 1)) lam e q y ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) (G.kernelInv4 β (fun _ ↦ 1)) lam e q y ≤
        Real.sqrt (k : ℝ) * Real.sqrt ((1 + (k : ℝ) ^ 2) * nV ^ (1 + γ)) := by
  intro nV lam β Mε q
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hn, hlam, hβ, hα1, hα_num⟩ := kernel4_params (V := V) hcard hγ
  have hs1 : invSqrtDiag (fun _ : V ↦ (1 : ℝ)) = (1 : Matrix V V ℝ) ∧
      sqrtDiag (fun _ : V ↦ (1 : ℝ)) = (1 : Matrix V V ℝ) := by
    refine ⟨?_, ?_⟩
    · rw [invSqrtDiag_def, show (fun _ : V ↦ (Real.sqrt (1 : ℝ))⁻¹) = fun _ ↦ (1 : ℝ) by
          ext; simp, Matrix.diagonal_one]
    · rw [sqrtDiag_def, show (fun _ : V ↦ Real.sqrt (1 : ℝ)) = fun _ ↦ (1 : ℝ) by ext; simp,
        Matrix.diagonal_one]
  have hM_pos := posDef_regularizedKernel_kernelInv4_rpow G hcard γ (fun _ ↦ 1)
  have hMε_psd : (symMat Mε).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_symMat _) fun x ↦ ?_
    rw [star_trivial]
    have hB3 := repaired_lemma_B3_kernelInv4_one G hG hlam hα_num hε x
    dsimp only at hB3
    have hM_eq : (2 * lam) • fifoPushUnnormEstMat G ε ((nV * β + lam) / nV) = Mε := by
      dsimp only [Mε]
      rw [fastONLKernel4Mat_def, hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one,
        show nV = (Fintype.card V : ℝ) from rfl]
      congr 2; ext i s
      simp [fifoPushUnnormEstMat_apply, fifoPushUnnormScaledEstMat_apply, fifoPushUnnorm_def]
    have hα1' : (nV * β + lam) / nV = 1 := hα1
    rw [show (Fintype.card V : ℝ) = nV from rfl] at hB3
    rw [hM_eq, hα1'] at hB3
    have hq_nn : 0 ≤ dotProduct x (regularizedKernel (G.kernelInv4 β (fun _ ↦ 1)) lam *ᵥ x) := by
      simpa using hM_pos.posSemidef.dotProduct_mulVec_nonneg x
    exact (mul_nonneg hq_nn (sub_nonneg.mpr (by simpa using hZ))).trans hB3
  have hMε_tr : Mε.trace ≤ 2 * nV ^ (1 + γ) :=
    (trace_fastONLKernel4Mat_le G hG hlam (fun _ ↦ one_pos) hα_num hε).2.trans
      (trace_regularizedKernel_kernelInv4_rpow_le G hcard γ (fun _ ↦ 1))
  have hK : (G.kernelInv4 β (fun _ ↦ 1)).PosSemidef := by
    rw [G.kernelInv4_def]
    exact (G.posDef_shift_conj_unnormLaplacian hβ (fun _ ↦ 1)).posSemidef
  obtain ⟨Dgrad, hD_ge, hDgrad, hconst⟩ := alg3_subgrad_bound hk
  have hreg := fastONL_scaledOnlineRegret_le_of_approx hk hcard hK e y hMε_psd hMε_tr
    (dotProduct_regularizedKernel_kernelInv4_rpow_mulVec_le G hcard γ (fun _ ↦ 1))
    hD_ge hDgrad hFne
  have hconst' := hconst (γ := γ) hn.le
  have hq_eq : q = onlinePredictions (approxHalvedScore Mε (Real.sqrt (k : ℝ)) e) y := by
    dsimp only [q]; congr 1; funext t hist; exact fastONLScore_def Mε e t hist
  rw [hq_eq]
  exact ⟨hMε_psd, hreg.1.trans hconst', hreg.2.trans hconst'⟩

/-! ### 2. Corollary 5.4 (`corollary:total-time-complexity`, `main.tex:474-483`) -/

/-- Frobenius/L2-operator norm bound `‖D^{-1/2} R_ε D^{1/2}‖_2 ≤ ε vol(V) ≤ ε n^2` on an
unweighted graph with strictly positive degrees. -/
theorem l2_opNorm_invSqrtDegDiag_mul_resMat_mul_sqrtDegDiag_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) (hUnw : G.IsUnweighted)
    {ε α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤
        ε * G.subsetVolume Finset.univ ∧
      ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
  let Z : Matrix V V ℝ := G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag
  have hZ_entry : ∀ i j : V, 0 ≤ Z i j ∧
      Z i j ≤ ε * Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree j : ℝ) := by
    intro i j
    have hdi : 0 < (G.degree i : ℝ) :=
      Nat.cast_pos.mpr ((G.weightedDeg_pos_iff_degree_pos i).mp (G.hasPosDegrees_iff.mp hG i))
    have hZij : Z i j = (Real.sqrt (G.degree i : ℝ))⁻¹ * fifoPushNormResMat G ε α i j *
        Real.sqrt (G.degree j : ℝ) := by
      have hL : (G.invSqrtDegDiag * fifoPushNormResMat G ε α) i j =
          (Real.sqrt (G.degree i : ℝ))⁻¹ * fifoPushNormResMat G ε α i j := by
        rw [G.invSqrtDegDiag_def, invSqrtDiag_def, Matrix.diagonal_mul,
          G.weightedDeg_eq_degree_of_isUnweighted hUnw i]
      dsimp only [Z]
      rw [G.sqrtDegDiag_def, sqrtDiag_def, Matrix.mul_diagonal, hL,
        G.weightedDeg_eq_degree_of_isUnweighted hUnw j]
    have hr_nn := fifoPushNormResMat_nonneg hG hα hε i j
    have hr_lt := (fifoPushNormResMat_lt hG hα hε i j).le
    rw [hZij]
    refine ⟨mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hr_nn)
        (Real.sqrt_nonneg _), ?_⟩
    have hmul : (Real.sqrt (G.degree i : ℝ))⁻¹ * (ε * (G.degree i : ℝ)) =
        ε * Real.sqrt (G.degree i : ℝ) := by
      field_simp [Real.sqrt_ne_zero'.mpr hdi]
      rw [Real.sq_sqrt hdi.le]
    calc (Real.sqrt (G.degree i : ℝ))⁻¹ * fifoPushNormResMat G ε α i j *
          Real.sqrt (G.degree j : ℝ)
        ≤ (Real.sqrt (G.degree i : ℝ))⁻¹ * (ε * (G.degree i : ℝ)) *
            Real.sqrt (G.degree j : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lt
              (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
      _ = ε * Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree j : ℝ) := by rw [hmul]
  have hfrob : frobNormSq Z ≤ (ε * G.subsetVolume Finset.univ) ^ 2 := by
    rw [frobNormSq_def]
    calc ∑ i : V, ∑ j : V, Z i j ^ 2
        ≤ ∑ i : V, ∑ j : V, (ε ^ 2 * (G.degree i : ℝ)) * (G.degree j : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h0 := (hZ_entry i j).1
            have h1 := (hZ_entry i j).2
            calc Z i j ^ 2 ≤ (ε * Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree j : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ h0 h1 2
              _ = ε ^ 2 * Real.sqrt (G.degree i : ℝ) ^ 2 * Real.sqrt (G.degree j : ℝ) ^ 2 := by ring
              _ = (ε ^ 2 * (G.degree i : ℝ)) * (G.degree j : ℝ) := by
                  rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = (ε * G.subsetVolume Finset.univ) ^ 2 := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, G.subsetVolume_def]; ring
  have h1 : ‖Z‖ ≤ ε * G.subsetVolume Finset.univ :=
    (l2_opNorm_le_sqrt_frobNormSq Z).trans ((Real.sqrt_le_sqrt hfrob).trans_eq
      (Real.sqrt_sq (mul_nonneg hε.le (G.subsetVolume_nonneg _))))
  have hvol_le : G.subsetVolume Finset.univ ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [G.subsetVolume_def]
    calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, (Fintype.card V : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hdeg : G.degree v ≤ Fintype.card V := by
            classical rw [G.degree_def]; exact (G.graph.degree_lt_card_verts v).le
          exact_mod_cast hdeg
      _ = (Fintype.card V : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hvol_le hε.le)⟩

/-- **Corollary 5.4 (sufficiency part)**: on an unweighted graph `G` with `G.HasPosDegrees` and
`2 ≤ n = |V|`, any `0 < ε ≤ 1 / (2 vol(V))` (in particular `ε ≤ 1 / (2 n^2)`, or `ε = O(n^{-1})`
on sparse graphs) satisfies Theorem 5.3's spectral residual threshold
`√((2 - α) / α) ‖D^{-1/2} R_ε D^{1/2}‖_2 ≤ 1` for Kernel 3 and triggers `1 ≤ T` active epochs at
every source node `s`. -/
theorem cor_5_3_epsilon_sufficient {V : Type*} [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) (hUnw : G.IsUnweighted)
    (hcard : 2 ≤ Fintype.card V) {γ ε : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hε_le : ε ≤ 1 / (2 * G.subsetVolume Finset.univ)) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := nV / (nV + nV ^ γ)
    α ∈ Set.Ioo 0 1 ∧ (2 - α) / α < 3 ∧
      Real.sqrt ((2 - α) / α) *
        ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤ 1 ∧
      ∀ s : V, 1 ≤ (fifoPushNorm G ε α s).epochs.length := by
  intro nV α
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hlam : 0 < nV ^ γ := Real.rpow_pos_of_pos hn γ
  have hlam_lt : nV ^ γ < nV := by
    calc nV ^ γ < nV ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn1 hγ.2
      _ = nV := Real.rpow_one nV
  have hα : α ∈ Set.Ioo 0 1 :=
    ⟨div_pos hn (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hratio : (2 - α) / α < 3 := by
    have h_eq : (2 - α) / α = 1 + 2 * (nV ^ γ / nV) := by
      dsimp only [α]; field_simp [hn.ne', (by linarith : nV + nV ^ γ ≠ 0)]; ring
    rw [h_eq]; linarith [(div_lt_one hn).mpr hlam_lt]
  have hvol_pos : 0 < G.subsetVolume Finset.univ := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    rw [G.subsetVolume_def]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨v₀, Finset.mem_univ _,
      Nat.cast_pos.mpr ((G.weightedDeg_pos_iff_degree_pos v₀).mp (G.hasPosDegrees_iff.mp hG v₀))⟩
  have hnorm_le : ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤ 1 / 2 := by
    have h1 := (l2_opNorm_invSqrtDegDiag_mul_resMat_mul_sqrtDegDiag_le G hG hUnw hα hε).1
    have h2 : ε * G.subsetVolume Finset.univ ≤ 1 / 2 := by
      calc ε * G.subsetVolume Finset.univ
          ≤ (1 / (2 * G.subsetVolume Finset.univ)) * G.subsetVolume Finset.univ :=
            mul_le_mul_of_nonneg_right hε_le (G.subsetVolume_nonneg _)
        _ = 1 / 2 := by field_simp [hvol_pos.ne']
    exact h1.trans h2
  have hres : Real.sqrt ((2 - α) / α) *
      ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤ 1 := by
    have hrt3 : Real.sqrt ((2 - α) / α) ≤ 2 :=
      (Real.sqrt_le_sqrt hratio.le).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    calc Real.sqrt ((2 - α) / α) * ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖
        ≤ 2 * (1 / 2) := mul_le_mul hrt3 hnorm_le (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hT : ∀ s : V, 1 ≤ (fifoPushNorm G ε α s).epochs.length := fun s ↦ by
    rw [one_le_epochs_length_iff hG hα hε s]
    have hd_le : (G.degree s : ℝ) ≤ G.subsetVolume Finset.univ := by
      rw [G.subsetVolume_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ s)
    calc ε * (G.degree s : ℝ)
        ≤ (1 / (2 * G.subsetVolume Finset.univ)) * G.subsetVolume Finset.univ :=
          mul_le_mul hε_le hd_le (Nat.cast_nonneg _) (div_nonneg zero_le_one (by positivity))
      _ = 1 / 2 := by field_simp [hvol_pos.ne']
      _ ≤ 1 := by norm_num
  exact ⟨hα, hratio, hres, hT⟩

/-- **Corollary 5.4 (`corollary:total-time-complexity`, `main.tex:474-483`)**: on an unweighted
graph `G` with `G.HasPosDegrees` and `2 ≤ n = |V|`, choosing `ε = 1 / (2 n^2)` guarantees both
Theorem 5.3's residual condition for Kernel 3 and the per-iteration local complexity bound
`R_T ≤ 5 · (vol(𝒮_{1:T}) / (α · η_{1:T})) · log n`, and hence
`≤ 5 · (vol(𝒮_{1:T}) / (α · η_{1:T})) · (log n)^{3/2}` whenever `n ≥ 3`. -/
theorem cor_5_3_per_iteration_complexity {V : Type*} [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) (hUnw : G.IsUnweighted)
    (hcard : 2 ≤ Fintype.card V) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (s : V) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let ε : ℝ := 1 / (2 * nV ^ 2)
    let α : ℝ := nV / (nV + nV ^ γ)
    0 < ε ∧
      Real.sqrt ((2 - α) / α) *
        ‖G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag‖ ≤ 1 ∧
      1 ≤ (fifoPushNorm G ε α s).epochs.length ∧
      fifoPushNormTotalOps G ε α s ≤
        5 * (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) * Real.log nV ∧
      (3 ≤ Fintype.card V → fifoPushNormTotalOps G ε α s ≤
        5 * (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) *
          Real.log nV ^ (3 / 2 : ℝ)) := by
  intro nV ε α
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hvol_le : G.subsetVolume Finset.univ ≤ nV ^ 2 := by
    rw [G.subsetVolume_def]
    calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, nV := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hdeg : G.degree v ≤ Fintype.card V := by
            classical rw [G.degree_def]; exact (G.graph.degree_lt_card_verts v).le
          dsimp only [nV]; exact_mod_cast hdeg
      _ = nV ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  have hvol_pos : 0 < G.subsetVolume Finset.univ := by
    rw [G.subsetVolume_def]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨s, Finset.mem_univ _,
      Nat.cast_pos.mpr ((G.weightedDeg_pos_iff_degree_pos s).mp (G.hasPosDegrees_iff.mp hG s))⟩
  have hε_le : ε ≤ 1 / (2 * G.subsetVolume Finset.univ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨hα, _, hres, hT_all⟩ := cor_5_3_epsilon_sufficient G hG hUnw hcard hγ hε hε_le
  have hT := hT_all s
  have hconv := fifoPushNorm_local_convergence_of_isUnweighted hG hUnw hα hε hT
  have hcard_I : (1 : ℝ) ≤ ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ) := by
    exact_mod_cast (fifoPushNorm_exists_active_neighbor hG hα hε hT).1.card_pos
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ nV := Nat.ofNat_le_cast.mpr hcard
  have hlam : 0 < nV ^ γ := Real.rpow_pos_of_pos hn γ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hinv_1α : 1 / (1 - α) ≤ 2 * nV := by
    have heq : 1 / (1 - α) = nV / nV ^ γ + 1 := by
      dsimp only [α]; field_simp [(by linarith : nV + nV ^ γ ≠ 0), hlam.ne']; ring
    have hdiv : nV / nV ^ γ ≤ nV := by
      rw [div_le_iff₀ hlam]
      have h1 : 1 ≤ nV ^ γ := Real.one_le_rpow hn1.le hγ.1.le
      nlinarith
    rw [heq]; linarith
  have hden_pos : 0 < ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ) :=
    mul_pos (mul_pos hε h1α) (zero_lt_one.trans_le hcard_I)
  have harg_le : 1 / (ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ)) ≤ nV ^ 5 := by
    have hstep1 : 1 / (ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ)) ≤
        1 / (ε * (1 - α)) := by
      refine one_div_le_one_div_of_le (mul_pos hε h1α) ?_
      exact le_mul_of_one_le_right (mul_pos hε h1α).le hcard_I
    have hstep2 : 1 / (ε * (1 - α)) = (2 * nV ^ 2) * (1 / (1 - α)) := by
      dsimp only [ε]; field_simp [hn.ne', h1α.ne']
    have h4 : (4 : ℝ) ≤ nV ^ 2 := by nlinarith
    calc 1 / (ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ))
        ≤ (2 * nV ^ 2) * (1 / (1 - α)) := hstep1.trans_eq hstep2
      _ ≤ (2 * nV ^ 2) * (2 * nV) := mul_le_mul_of_nonneg_left hinv_1α (by positivity)
      _ = 4 * nV ^ 3 := by ring
      _ ≤ nV ^ 2 * nV ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = nV ^ 5 := by ring
  have hlog_le : Real.log (1 / (ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ))) ≤
      5 * Real.log nV := by
    have h1 := Real.log_le_log (one_div_pos.mpr hden_pos) harg_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hcoef_nn : 0 ≤ fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s) := by
    have hη := (fifoPushNormAvgFactor_mem_Ioc hG hα hε hT).1
    have hvol_nn : 0 ≤ fifoPushNormAvgVol G ε α s := by
      rw [fifoPushNormAvgVol_def, fifoPushNormTotalOps_def]
      refine div_nonneg (List.sum_nonneg fun x hx ↦ ?_) (Nat.cast_nonneg _)
      rcases List.mem_map.mp hx with ⟨ep, _, rfl⟩
      exact G.subsetVolume_nonneg _
    exact div_nonneg hvol_nn (mul_pos hα.1 hη).le
  have hbound1 : fifoPushNormTotalOps G ε α s ≤
      5 * (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) * Real.log nV := by
    calc fifoPushNormTotalOps G ε α s
        ≤ (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) *
            Real.log (1 / (ε * (1 - α) * ((vecSupport (fifoPushNorm G ε α s).r).card : ℝ))) :=
            hconv
      _ ≤ (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) * (5 * Real.log nV) :=
            mul_le_mul_of_nonneg_left hlog_le hcoef_nn
      _ = 5 * (fifoPushNormAvgVol G ε α s / (α * fifoPushNormAvgFactor G ε α s)) * Real.log nV := by
            ring
  refine ⟨hε, hres, hT, hbound1, fun hk3 ↦ hbound1.trans ?_⟩
  have hlog_ge_one : 1 ≤ Real.log nV := by
    have h3n : (3 : ℝ) ≤ nV := Nat.ofNat_le_cast.mpr hk3
    have h2e : Real.exp 1 < 3 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
      norm_num at hb
      linarith [le_abs_self (Real.exp 1 - 2)]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (h2e.le.trans h3n)
  have hrpow : Real.log nV ≤ Real.log nV ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (Real.log nV)]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge_one (by norm_num)
  exact mul_le_mul_of_nonneg_left hrpow (mul_nonneg (by norm_num) hcoef_nn)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness on `K_4` -/

/-- **Joint Non-Vacuity Witness (`K_4`)**: on the connected unit-weight complete graph `K_4`
(`Fin 4`, `n = 4 ≥ 3`), with `k = 3`, `γ = 1 / 2`, `λ = 2`, `β = 1 / 2`, `ε = 1 / 32`, and
monochromatic labeling `Y`, all standing hypotheses and conclusions of **Theorem 5.1**, **Repaired
Theorem 5.3** (both Kernel 3 and Kernel 4), and **Corollary 5.4** hold jointly. -/
theorem exists_fastONL_joint_witness :
    let G := EdgeWeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let γ : ℝ := 1 / 2
    let lam : ℝ := (4 : ℝ) ^ γ
    let β3 : ℝ := (4 : ℝ) ^ (γ - 1)
    let β4 : ℝ := 1 - lam / 4
    let ε : ℝ := 1 / 32
    let e : Fin 4 ≃ Fin 4 := Equiv.refl (Fin 4)
    let y : Fin 4 → Fin 3 := fun _ ↦ 0
    let Y : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i _ ↦ oneHot (0 : Fin 3) i
    G.graph.Connected ∧ G.IsUnweighted ∧ G.HasPosDegrees ∧ γ ∈ Set.Ioo 0 1 ∧ lam = 2 ∧
      β3 = 1 / 2 ∧ β4 = 1 / 2 ∧
      IsSmoothLabeling (G.kernelInv3 β3) lam Y ∧
      IsSmoothLabeling (G.kernelInv4 β4 (fun _ ↦ 1)) lam Y ∧
      (∑ t, expectedZeroOneLoss
        (onlinePredictions (relaxationScore (regularizedKernel (G.kernelInv3 β3) lam)
          (Real.sqrt 3) e) y t) (oneHot (y t))) ≤
        Real.sqrt 3 * Real.sqrt (2 * (4 : ℝ) ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (3 : ℝ) - 1) / (3 : ℝ)) (G.kernelInv3 β3) lam e
        (onlinePredictions (fastONLScore (fastONLKernel3Mat G β3 lam ε) e) y) y ≤
        Real.sqrt 3 * Real.sqrt ((1 + (3 : ℝ) ^ 2) * (4 : ℝ) ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (3 : ℝ) - 1) / (3 : ℝ)) (G.kernelInv4 β4 (fun _ ↦ 1)) lam e
        (onlinePredictions (fastONLScore (fastONLKernel4Mat G (fun _ ↦ 1) β4 lam ε) e) y) y ≤
        Real.sqrt 3 * Real.sqrt ((1 + (3 : ℝ) ^ 2) * (4 : ℝ) ^ (1 + γ)) ∧
      1 ≤ (fifoPushNorm G ε ((4 : ℝ) / ((4 : ℝ) + lam)) 0).epochs.length ∧
      fifoPushNormTotalOps G ε ((4 : ℝ) / ((4 : ℝ) + lam)) 0 ≤
        5 * (fifoPushNormAvgVol G ε ((4 : ℝ) / ((4 : ℝ) + lam)) 0 /
          (((4 : ℝ) / ((4 : ℝ) + lam)) *
            fifoPushNormAvgFactor G ε ((4 : ℝ) / ((4 : ℝ) + lam)) 0)) *
          Real.log 4 ^ (3 / 2 : ℝ) := by
  intro G γ lam β3 β4 ε e y Y
  have hconn : G.graph.Connected := by
    rw [EdgeWeightedGraph.ofSimpleGraph_graph]; exact SimpleGraph.connected_top
  have hUnw : G.IsUnweighted := EdgeWeightedGraph.isUnweighted_ofSimpleGraph _
  have hd : ∀ u : Fin 4, G.degree u = 3 := fun u ↦ by
    rw [EdgeWeightedGraph.degree_ofSimpleGraph]
    fin_cases u <;> decide
  have hwd : ∀ u : Fin 4, G.weightedDeg u = 3 := fun u ↦ by
    rw [G.weightedDeg_eq_degree_of_isUnweighted hUnw, hd u]; norm_num
  have hpos : G.HasPosDegrees := G.hasPosDegrees_iff.mpr fun u ↦ by rw [hwd u]; norm_num
  have hmax : G.maxWeightedDeg = 3 := by
    refine le_antisymm ?_ (hwd 0 ▸ G.weightedDeg_le_maxWeightedDeg 0)
    rw [EdgeWeightedGraph.maxWeightedDeg_def, Finset.fold_max_le]
    exact ⟨by norm_num, fun u _ ↦ (hwd u).le⟩
  have hγ : γ ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : lam = 2 := by
    dsimp only [lam, γ]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hβ3 : β3 = 1 / 2 := by
    dsimp only [β3, γ]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 from hlam]
    norm_num
  have hβ4 : β4 = 1 / 2 := by dsimp only [β4]; rw [hlam]; norm_num
  have hY_allow : IsAllowedLabeling Y :=
    isAllowedLabeling_iff.mpr ⟨fun i _ ↦ by fin_cases i <;> simp [Y], fun _ ↦ by simp [Y]⟩
  have hY0 : Y 0 = fun _ : Fin 4 ↦ (1 : ℝ) := by ext j; simp [Y]
  have hY1 : Y 1 = 0 := by ext j; simp [Y]
  have hY2 : Y 2 = 0 := by ext j; simp [Y]
  have hY_k3 : IsSmoothLabeling (G.kernelInv3 β3) lam Y := by
    refine isSmoothLabeling_iff.mpr ⟨hY_allow, ?_⟩
    have hK3 : G.kernelInv3 β3 *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = fun _ ↦ 1 / 2 := by
      ext u
      rw [G.kernelInv3_def, hβ3, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      have hinv1 : G.invSqrtDegDiag *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) =
          fun _ ↦ (Real.sqrt 3)⁻¹ := by
        ext v; rw [G.invSqrtDegDiag_def, invSqrtDiag_def, mulVec_diagonal, mul_one, hwd v]
      have hW1 : G.weight *ᵥ (fun _ : Fin 4 ↦ (Real.sqrt 3)⁻¹) = fun _ ↦ 3 * (Real.sqrt 3)⁻¹ := by
        ext v; rw [mulVec, dotProduct, ← Finset.sum_mul, ← G.weightedDeg_def, hwd v]
      have hinv2 : G.invSqrtDegDiag *ᵥ (fun _ : Fin 4 ↦ 3 * (Real.sqrt 3)⁻¹) = fun _ ↦ 1 := by
        ext v; rw [G.invSqrtDegDiag_def, invSqrtDiag_def, mulVec_diagonal, hwd v]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
        rw [Real.sq_sqrt (by norm_num)]
      change (1 : ℝ) - (1 / 2 : ℝ) * (G.invSqrtDegDiag *ᵥ (G.weight *ᵥ
        (G.invSqrtDegDiag *ᵥ fun _ ↦ 1))) u = 1 / 2
      rw [hinv1, hW1, hinv2]; norm_num
    rw [quadSmoothness_def, Fin.sum_univ_three, hY0, hY1, hY2, hK3, hlam]
    simp [dotProduct]; norm_num
  have hY_k4 : IsSmoothLabeling (G.kernelInv4 β4 (fun _ ↦ 1)) lam Y := by
    refine isSmoothLabeling_iff.mpr ⟨hY_allow, ?_⟩
    have hs1 : invSqrtDiag (fun _ : Fin 4 ↦ (1 : ℝ)) = 1 := by rw [invSqrtDiag_def]; simp
    rw [quadSmoothness_def, G.kernelInv4_def, hs1, Matrix.one_mul, Matrix.mul_one,
      Fin.sum_univ_three, hY0, hY1, hY2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      G.unnormLaplacian_mulVec_one, add_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero,
      add_zero, dotProduct_smul, smul_eq_mul, hβ4, hlam]
    simp [dotProduct]; norm_num
  have h4 : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
  have hε : 0 < ε := by norm_num [ε]
  have hthm51 := theorem_5_1_kernelInv3_of_smooth_labels (by decide : 2 ≤ 3) G
    (by decide : 2 ≤ Fintype.card (Fin 4)) hγ e y
    (fun ψ c ↦ l2VecNorm_surrogateSubgrad_le_sqrt_card (by decide : 2 ≤ 3) ψ c)
    (by rw [h4]; exact hY_k3)
  have hcor := cor_5_3_per_iteration_complexity G hpos hUnw (by decide : 2 ≤ Fintype.card (Fin 4))
    hγ (0 : Fin 4)
  have hε_eq : (1 : ℝ) / (2 * (4 : ℝ) ^ 2) = ε := by norm_num [ε]
  dsimp only at hcor
  rw [h4, hε_eq] at hcor
  have hthm3 := theorem_5_2_kernelInv3_alg3 (by decide : 2 ≤ 3) G hpos
    (by decide : 2 ≤ Fintype.card (Fin 4)) hγ hε e y
    (by dsimp only; rw [h4]; exact hcor.2.1) ⟨Y, by rw [h4]; exact hY_k3⟩
  have hR4_norm : ‖fifoPushUnnormResMat G ε 1‖ ≤ 3 / 8 := by
    have hfrob : frobNormSq (fifoPushUnnormResMat G ε 1) ≤ (3 / 8 : ℝ) ^ 2 := by
      rw [frobNormSq_def]
      have hent : ∀ i s : Fin 4, fifoPushUnnormResMat G ε 1 i s ^ 2 ≤ (3 * ε) ^ 2 := fun i s ↦ by
        have h1 : 0 ≤ fifoPushUnnormResMat G ε 1 i s :=
          fifoPushUnnormResMat_nonneg hpos one_pos hε i s
        have h2 : fifoPushUnnormResMat G ε 1 i s ≤ 3 * ε := by
          have hlt := (fifoPushUnnormResMat_lt hpos one_pos hε i s).le
          rwa [hd i, Nat.cast_ofNat, mul_comm ε 3] at hlt
        exact pow_le_pow_left₀ h1 h2 2
      calc ∑ i : Fin 4, ∑ s : Fin 4, fifoPushUnnormResMat G ε 1 i s ^ 2
          ≤ ∑ _i : Fin 4, ∑ _s : Fin 4, (3 * ε) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ hent i s
        _ = (3 / 8 : ℝ) ^ 2 := by simp [ε]; norm_num
    exact (l2_opNorm_le_sqrt_frobNormSq _).trans
      ((Real.sqrt_le_sqrt hfrob).trans_eq (Real.sqrt_sq (by norm_num)))
  have hZ4 : Real.sqrt (1 + 2 * G.maxWeightedDeg) * ‖fifoPushUnnormResMat G ε 1‖ ≤ 1 := by
    rw [hmax, show (1 + 2 * (3 : ℝ)) = 7 by norm_num]
    calc Real.sqrt 7 * ‖fifoPushUnnormResMat G ε 1‖
        ≤ Real.sqrt 7 * (3 / 8) :=
          mul_le_mul_of_nonneg_left hR4_norm (Real.sqrt_nonneg _)
      _ = Real.sqrt (7 * (9 / 64)) := by
          rw [Real.sqrt_mul (by norm_num), show (9 / 64 : ℝ) = (3 / 8) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 := Real.sqrt_one
  have hthm4 := theorem_5_2_kernelInv4_one_alg3 (by decide : 2 ≤ 3) G hpos
    (by decide : 2 ≤ Fintype.card (Fin 4)) hγ hε e y hZ4
    ⟨Y, by rw [h4]; exact hY_k4⟩
  dsimp only at hthm51 hthm3 hthm4
  rw [h4] at hthm51 hthm3 hthm4
  refine ⟨hconn, hUnw, hpos, hγ, hlam, hβ3, hβ4, hY_k3, hY_k4, hthm51, hthm3.2.2, hthm4.2.2,
    hcor.2.2.1, hcor.2.2.2.2 (by decide)⟩

end Papers.arxiv_2305_16257
