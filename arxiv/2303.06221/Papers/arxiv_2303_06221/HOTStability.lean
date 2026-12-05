module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ParameterConvergence
public import Papers.arxiv_2303_06221.MSACStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Closed-Loop MSAC High-Order Tuner PE Bridge, Finite-Time Accuracy, and Uniform Asymptotic
Stability

Formalization in Lean with standard axioms of the closed-loop MSAC High-Order Tuner persistent
excitation bridge, Lemma 1, Theorem 3 (`\label{thm: PE}`,
Section IV.A.3), and the Section IV.A.1 full-column-rank matching implication of Sunbochen Tang
and Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`:

1. **Full column rank and Gram-matrix invertibility**:
   - `exists_isFullColumnRank_sv`: deduces `IsUnit (B_mᵀ * B_m)` and the positive minimum singular
     value bound `∃ σ_min > 0, ∀ v, σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖` from full column rank
     of `B_m` and `IsPlantMatched`.
2. **Closed-loop MSAC to High-Order Tuner PE error system bridge**:
   - `isHOTPESystem_of_msac`, `isHOTPESystem_of_msac_closedLoop`, and
     `isHOTPESystem_of_msac_unsaturated`: show for arbitrary saturated or unsaturated inputs
     that any MSAC closed-loop trajectory satisfies `IsHOTPESystem` with mask `augParamMask`,
     block weight `augBlockWeight lam`, minimum weight `min lam_min 1`, and explicit Lyapunov
     decay rates `c_e = q_min / 2` and `c_θ = 2 * β * min lam_min 1 / γ`.
3. **Finite-time parameter estimation accuracy (Lemma 1)**:
   - `exists_frobNormSq_augParamErr_le_of_pe`,
     `exists_frobNormSq_augParamErr_le_of_peSubinterval`,
     `exists_frobNormSq_msac_augParamErr_le_of_pe`, and
     `exists_frobNormSq_msac_augParamErr_le_of_peSubinterval`: under integral (`Definition 1`) or
     subinterval (`Definition 2`) persistent excitation of `Φ_a` and full column
     rank of `B_p`, any trajectory starting in a ball of radius `ε₁` reaches
     `frobNormSq (Θ_tilde t₂) ≤ δ ^ 2` within a uniform horizon `T > 0`.
4. **Uniform asymptotic stability of the error origin (Theorem 3)**:
   - `isUniformlyAsymptoticallyStable_msac_origin`,
     `isUniformlyAsymptoticallyStable_msac_origin_of_peSubinterval`,
     `isUniformlyAsymptoticallyStable_msac_augOrigin`, and
     `isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval`: establish uniform asymptotic
     stability of `(e_u, Ξ_a, Θ_tilde) = (0, 0, 0)` under either persistent excitation definition.

## Main declarations

- `Papers.arxiv_2303_06221.exists_isFullColumnRank_sv`,
  `Papers.arxiv_2303_06221.isHOTPESystem_of_msac`,
  `Papers.arxiv_2303_06221.isHOTPESystem_of_msac_closedLoop`,
  `Papers.arxiv_2303_06221.isHOTPESystem_of_msac_unsaturated`,
  `Papers.arxiv_2303_06221.exists_frobNormSq_augParamErr_le_of_pe`,
  `Papers.arxiv_2303_06221.exists_frobNormSq_augParamErr_le_of_peSubinterval`,
  `Papers.arxiv_2303_06221.exists_frobNormSq_msac_augParamErr_le_of_pe`,
  `Papers.arxiv_2303_06221.exists_frobNormSq_msac_augParamErr_le_of_peSubinterval`,
  `Papers.arxiv_2303_06221.isUniformlyAsymptoticallyStable_msac_origin`,
  `Papers.arxiv_2303_06221.isUniformlyAsymptoticallyStable_msac_origin_of_peSubinterval`,
  `Papers.arxiv_2303_06221.isUniformlyAsymptoticallyStable_msac_augOrigin`,
  `Papers.arxiv_2303_06221.isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval`,
  `Papers.arxiv_2303_06221.printedTheorem3Origin_not_equilibrium_fin1`.

## Source correspondence

Anchored to `main.tex` (lines 252, 259–263, 285–347, and 398–416):
- `\label{equ:ref_sys}`, `\label{equ:feedback_r}`: `exists_isFullColumnRank_sv`.
- `\label{equ:e_u_dyn}`, `\label{equ:Lyapunov}`: `isHOTPESystem_of_msac`,
  `isHOTPESystem_of_msac_closedLoop`, `isHOTPESystem_of_msac_unsaturated`.
- `\label{lemma: theta_bound}`: `exists_frobNormSq_augParamErr_le_of_pe`,
  `exists_frobNormSq_augParamErr_le_of_peSubinterval`,
  `exists_frobNormSq_msac_augParamErr_le_of_pe`,
  `exists_frobNormSq_msac_augParamErr_le_of_peSubinterval`.
- `\label{thm: PE}`: `isUniformlyAsymptoticallyStable_msac_origin`,
  `isUniformlyAsymptoticallyStable_msac_origin_of_peSubinterval`,
  `isUniformlyAsymptoticallyStable_msac_augOrigin`,
  `isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval`,
  `printedTheorem3Origin_not_equilibrium_fin1`.

## Formalization notes

- **HOT normalization**: `isHOTPESystem_of_msac` and its corollaries use
  the repaired Lyapunov gain threshold `hμ` documented in `MSACStability.lean` and `README.md`.
- **Explicit regularity, rank, and horizon (`Lemma 1`, `main.tex:406–408`)**:
  `exists_frobNormSq_augParamErr_le_of_pe` and its corollaries explicitly include boundedness of
  `Φ'_a`, full column rank of `B_p`, inclusion of `Ξ_a - Θ_a` in `z(t₁)`, and `[t₁, t₁ + T]`.
- **Shifted error-coordinate origin (`Theorem 3`, `main.tex:411`)**:
  `isUniformlyAsymptoticallyStable_msac_origin` and its corollaries formulate UAS around the
  shifted error-coordinate origin `(e_u, Ξ_a - Θ_a, Θ̃_a) = (0, 0, 0)` (printed in the paper as
  `e_u = 0, Ξ_a = 0, Θ_a = 0`; `printedTheorem3Origin_not_equilibrium_fin1` proves that the
  unshifted point `(0, 0, 0)` is not an equilibrium when `Θ_a ≠ 0`).
-/

public section

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2303_06221

section PrivateHelpers

private lemma frobNormSq_nonneg' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma blockWeightMul_augBlockWeight {n_x n_u : ℕ} (lam : Fin n_u → ℝ)
    (M : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    blockWeightMul (augBlockWeight lam) M = augBlockMul lam M := by
  ext i j
  simp [blockWeightMul_apply, augBlockMul_apply]

private lemma augBlockWeight_ge_min' {n_x n_u : ℕ} {lam : Fin n_u → ℝ} {lam_min : ℝ}
    (hlam : ∀ i, lam_min ≤ lam i) (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    min lam_min 1 ≤ augBlockWeight (n_x := n_x) lam i j := by
  rw [augBlockWeight_def]
  cases splitAugCol j with
  | inl _ => exact (min_le_left lam_min 1).trans (hlam i)
  | inr _ => exact min_le_right lam_min 1

private lemma isUnit_of_toEuclideanLin_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Function.Injective M.toEuclideanLin) : IsUnit M := by
  have hsurj : Function.Surjective M.toEuclideanLin := LinearMap.injective_iff_surjective.mp hM
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective M.toEuclideanLin ⟨hM, hsurj⟩
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm e.symm.toLinearMap
  have he : ∀ w, e w = M.toEuclideanLin w := fun _ ↦ rfl
  have hMN : M * N = 1 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦ by
    have h1 : (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hN : N.toEuclideanLin v = e.symm v := by simp [N]
    rw [h1, hN, ← he, e.apply_symm_apply]
    simp
  have hNM : N * M = 1 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦ by
    have h1 : (N * M).toEuclideanLin v = N.toEuclideanLin (M.toEuclideanLin v) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hN : N.toEuclideanLin (M.toEuclideanLin v) = e.symm (e v) := by
      rw [← he]; simp [N]
    rw [h1, hN, e.symm_apply_apply]
    simp
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

private lemma exists_pos_sv_of_injective {n_x n_u : ℕ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    (hB : Function.Injective B.toEuclideanLin) :
    ∃ σ_min > 0, ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B.toEuclideanLin v‖ := by
  by_cases hn : n_u = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv; simp
  · have hne : Nonempty (Fin n_u) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin n_u)) := inferInstance
    let f : EuclideanSpace ℝ (Fin n_u) → ℝ := fun u ↦ ‖B.toEuclideanLin u‖
    have hf_cont : Continuous f := B.toEuclideanLin.toContinuousLinearMap.continuous.norm
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n_u)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n_u)) 1).exists_isMinOn
        hs_ne hf_cont.continuousOn
    have hu_min_ne : u_min ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu_min_mem
      norm_num at hu_min_mem
    have hBu_ne : B.toEuclideanLin u_min ≠ 0 := fun h0 ↦
      hu_min_ne (hB (h0.trans (map_zero B.toEuclideanLin).symm))
    have hσ_pos : 0 < f u_min := norm_pos_iff.mpr hBu_ne
    refine ⟨f u_min, hσ_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : EuclideanSpace ℝ (Fin n_u) := (‖v‖)⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n_u)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hmin_le : f u_min ≤ (‖v‖)⁻¹ * ‖B.toEuclideanLin v‖ := by
        have hu_eq : f u = (‖v‖)⁻¹ * ‖B.toEuclideanLin v‖ := by
          dsimp only [f, u]
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
        exact hu_eq ▸ hu_min hu_mem
      calc f u_min * ‖v‖ = ‖v‖ * f u_min := mul_comm _ _
        _ ≤ ‖v‖ * ((‖v‖)⁻¹ * ‖B.toEuclideanLin v‖) :=
            mul_le_mul_of_nonneg_left hmin_le hv_pos.le
        _ = ‖B.toEuclideanLin v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]

end PrivateHelpers

/-! ### Full Column Rank and Matching Implication
-/

/-- **Full column rank and matching implication (`\label{equ:ref_sys}`,
Section IV.A.1)**: whenever the reference input matrix `B_m` has full column rank
(`Function.Injective B_m.toEuclideanLin`) and the plant satisfies the model-matching identity
`IsPlantMatched A_p B_p lam A_m B_m K_x K_r` (`B_p diag(lam) K_r = B_m`), the Gram matrix
`B_mᵀ * B_m` is invertible (`IsUnit`) for the reference input formula `\label{equ:feedback_r}` and
the plant input matrix `B_p` inherits full column rank with a strictly positive minimum singular
value bound `∃ σ_min > 0, ∀ v, σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖`. (In particular, full column
rank of `B_m` together with `B_p diag(lam) K_r = B_m` automatically forces `diag(lam) * K_r`
invertible and every `lam i ≠ 0`.) -/
theorem exists_isFullColumnRank_sv {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hBm : Function.Injective B_m.toEuclideanLin)
    (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r) :
    IsUnit (B_mᵀ * B_m) ∧
      ∃ σ_min > 0, ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖ := by
  have hGram_inj : Function.Injective (B_mᵀ * B_m).toEuclideanLin := by
    intro v₁ v₂ h12
    have h0 : (B_mᵀ * B_m).toEuclideanLin (v₁ - v₂) = 0 := by rw [map_sub, h12, sub_self]
    have hmul : (B_mᵀ * B_m).toEuclideanLin (v₁ - v₂) =
        B_mᵀ.toEuclideanLin (B_m.toEuclideanLin (v₁ - v₂)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hnorm : ‖B_m.toEuclideanLin (v₁ - v₂)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, Optimization.isAdjointPair_toEuclideanLin_transpose,
        ← hmul, h0, inner_zero_right]
    have hB0 : B_m.toEuclideanLin (v₁ - v₂) = 0 := by
      have hn0 : ‖B_m.toEuclideanLin (v₁ - v₂)‖ = 0 := by
        nlinarith [norm_nonneg (B_m.toEuclideanLin (v₁ - v₂))]
      exact norm_eq_zero.mp hn0
    exact sub_eq_zero.mp (hBm (hB0.trans (map_zero B_m.toEuclideanLin).symm))
  have hBp_inj : Function.Injective B_p.toEuclideanLin := by
    let R_mat : Matrix (Fin n_u) (Fin n_u) ℝ := Matrix.diagonal lam * K_r
    have hfac : B_p * R_mat = B_m := by
      dsimp only [R_mat]
      rw [← Matrix.mul_assoc, ← effInputMatrix_def]
      exact hMatch.2
    have hcomp : ∀ v, B_p.toEuclideanLin (R_mat.toEuclideanLin v) = B_m.toEuclideanLin v := by
      intro v
      rw [← hfac]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hR_inj : Function.Injective R_mat.toEuclideanLin := fun v₁ v₂ hv ↦ by
      apply hBm
      rw [← hcomp v₁, ← hcomp v₂, hv]
    have hR_surj : Function.Surjective R_mat.toEuclideanLin :=
      LinearMap.injective_iff_surjective.mp hR_inj
    intro w₁ w₂ hw
    obtain ⟨v₁, rfl⟩ := hR_surj w₁
    obtain ⟨v₂, rfl⟩ := hR_surj w₂
    have hv : v₁ = v₂ := hBm (by rw [← hcomp v₁, ← hcomp v₂, hw])
    rw [hv]
  exact ⟨isUnit_of_toEuclideanLin_injective hGram_inj, exists_pos_sv_of_injective hBp_inj⟩

/-! ### Closed-Loop MSAC High-Order Tuner PE Bridge -/

/-- **MSAC Closed-Loop to High-Order Tuner PE System Bridge**: for arbitrary saturated or
unsaturated inputs, any MSAC High-Order Tuner trajectory satisfying the augmented error
differential equation and the High-Order Tuner adaptation laws forms a valid `IsHOTPESystem` in
shifted parameter-error coordinates `(e_u, Ξ_a - Θ_a, Θ̂_a - Θ_a)` with mask `augParamMask`,
block weight `augBlockWeight lam`, minimum weight `min lam_min 1`, and explicit Lyapunov decay
constants `c_e = q_min / 2` and `c_θ = 2 * β * min lam_min 1 / γ`. -/
theorem isHOTPESystem_of_msac {n_x n_u : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {q_min lam_min lam_max γ β μ t₀ u_max : ℝ}
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ}
    {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q)
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max)
    (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (he_u : ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
          B_p.toEuclideanLin
            ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
              (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
              (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
                (satDiscrepancy u_max
                  (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s))) :
    IsHOTPESystem A_m P Q B_p augParamMask (augBlockWeight lam) (min lam_min 1) γ β μ
      (q_min / 2) (2 * β * min lam_min 1 / γ) t₀
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ Ξ_a s - augParamTrue K_x K_r lam)
      (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) - augParamTrue K_x K_r lam) := by
  let du : ℝ → EuclideanSpace ℝ (Fin n_u) :=
    fun s ↦ satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))
  let Φ_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u)) :=
    fun s ↦ augRegressor (x_p s) (r s) (du s)
  let e_u : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (x_p s - x_m s) - e_Δ s
  let Θ_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ := augParamTrue K_x K_r lam
  let Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ :=
    fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)
  let Ξ_a_sh : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ := fun s ↦ Ξ_a s - Θ_a
  let Θ_tilde : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ := fun s ↦ Θ_hat_a s - Θ_a
  have hw_min_pos : 0 < min lam_min 1 := lt_min hlam_min zero_lt_one
  have hμ_nonneg : 0 ≤ μ := (by positivity :
    0 ≤ 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min)).trans hμ
  have he_u_sys : ∀ t ≥ t₀,
      HasDerivAt e_u
        (A_m.toEuclideanLin (e_u t) +
          B_p.toEuclideanLin
            ((blockWeightMul (augBlockWeight lam) (Θ_tilde t)).toEuclideanLin (Φ_a t))) t :=
    fun t ht ↦ by
      refine (he_u t ht).congr_deriv ?_
      dsimp only [e_u, Θ_tilde, Θ_hat_a, Θ_a, Φ_a, du]
      rw [blockWeightMul_augBlockWeight, effInputMatrix_augParamErr_eq]
  have hXi_sys : ∀ t ≥ t₀, ∀ i j, augParamMask i j = true →
      HasDerivAt (fun s ↦ Ξ_a_sh s i j)
        ((-γ) * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * Φ_a t j) t := by
    intro t ht i j hmask
    refine ((hHOT.1 t ht i j hmask).1.sub_const (Θ_a i j)).congr_deriv ?_
    rfl
  have hTh_sys : ∀ t ≥ t₀, ∀ i j, augParamMask i j = true →
      HasDerivAt (fun s ↦ Θ_tilde s i j)
        ((-β * (1 + μ * ‖Φ_a t‖ ^ 2)) * (Θ_tilde t i j - Ξ_a_sh t i j)) t := by
    intro t ht i j hmask
    refine ((hHOT.1 t ht i j hmask).2.sub_const (Θ_a i j)).congr_deriv ?_
    simp only [Θ_tilde, Ξ_a_sh, Θ_hat_a, Φ_a, du, hotNormFactor_def, Matrix.sub_apply,
      sub_sub_sub_cancel_right]
  refine
    { P_symm := hLyap.1
      P_posDef := hLyap.2.1
      Q_symm := hLyap.2.2.1
      Q_posDef := hLyap.2.2.2.1
      lyap_eq := hLyap.2.2.2.2
      w_min_pos := hw_min_pos
      w_ge := fun i j _ ↦ augBlockWeight_ge_min' (fun k ↦ (hlam_bounds k).1) i j
      γ_pos := hγ
      β_pos := hβ
      μ_nonneg := hμ_nonneg
      c_e_pos := half_pos hq_min
      c_θ_pos := by positivity
      mask_Ξ := fun s i j hm ↦ by
        simp only [Matrix.sub_apply, (hHOT.2 i j hm s).1,
          augParamTrue_eq_zero_of_mask_false K_x K_r lam hm, sub_zero]
      mask_Θ := fun s i j hm ↦ by
        simp only [Matrix.sub_apply, (hHOT.2 i j hm s).2,
          augParamTrue_eq_zero_of_mask_false K_x K_r lam hm, sub_zero]
      hasDerivAt_e_u := he_u_sys
      hasDerivAt_Ξ_a := hXi_sys
      hasDerivAt_Θ_tilde := hTh_sys
      lyap_decay := fun t ht ↦ ?_ }
  have hd := hasDerivAt_msacLyapunov hLyap hγ.ne' ht (he_u t ht) hHOT
  have heq : (fun s ↦ msacLyapunov P γ lam (e_u s) (Ξ_a s) Θ_a (Θ_hat_a s)) =
      fun s ↦ blockHotLyapunov P (augBlockWeight lam) γ
        (e_u s) (Ξ_a_sh s) (Θ_tilde s) := by
    ext s
    exact msacLyapunov_eq_blockHotLyapunov P γ lam (e_u s) (Ξ_a s) Θ_a (Θ_hat_a s)
  refine ⟨_, heq ▸ hd, ?_⟩
  have hle := deriv_msacLyapunov_le_zero hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower
    (e_u t) (Φ_a t) (Ξ_a t) (Θ_hat_a t)
  have hfn : frobNormSq (Θ_tilde t - Ξ_a_sh t) =
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a t i j - Ξ_a t i j) ^ 2 := by
    rw [frobNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Θ_tilde, Ξ_a_sh, Matrix.sub_apply, sub_sub_sub_cancel_right]
  dsimp only [e_u, Θ_tilde, Ξ_a_sh, Θ_hat_a, Θ_a] at hfn ⊢
  rw [hfn]
  exact hle

/-- Closed-loop plant, reference model, and auxiliary saturation-error ODE form of
`isHOTPESystem_of_msac`, deriving `hasDerivAt_augError` from `IsPlantMatched`. -/
theorem isHOTPESystem_of_msac_closedLoop {n_x n_u : ℕ}
    {A_p A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {q_min lam_min lam_max γ β μ t₀ u_max : ℝ}
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ}
    {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q)
    (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max)
    (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (hxp : ∀ t ≥ t₀, HasDerivAt x_p
      (plantRHS A_p B_p lam u_max (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t)
    (hxm : ∀ t ≥ t₀, HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t)
    (heΔ : ∀ t ≥ t₀, HasDerivAt e_Δ
      (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
        (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s))) :
    IsHOTPESystem A_m P Q B_p augParamMask (augBlockWeight lam) (min lam_min 1) γ β μ
      (q_min / 2) (2 * β * min lam_min 1 / γ) t₀
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ Ξ_a s - augParamTrue K_x K_r lam)
      (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) - augParamTrue K_x K_r lam) :=
  isHOTPESystem_of_msac hLyap hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower
    (fun t ht ↦ hasDerivAt_augError hMatch (hxp t ht) (hxm t ht) (heΔ t ht)) hHOT

/-- Unsaturated-regime specialization of `isHOTPESystem_of_msac`: whenever the adaptive control
command stays inside the admissible ball `‖u(t)‖ ≤ u_max` for all `t ≥ t₀`, `satDiscrepancy = 0`
and the closed-loop MSAC trajectory forms an `IsHOTPESystem` with simplified regressor
`fun s ↦ augRegressor (x_p s) (r s) 0`. -/
theorem isHOTPESystem_of_msac_unsaturated {n_x n_u : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {q_min lam_min lam_max γ β μ t₀ u_max : ℝ}
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ}
    {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q)
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max)
    (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (he_u : ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
          B_p.toEuclideanLin
            ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
              (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
              (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
                (satDiscrepancy u_max
                  (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
    (hunsat : ∀ t ≥ t₀, ‖msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)‖ ≤ u_max) :
    IsHOTPESystem A_m P Q B_p augParamMask (augBlockWeight lam) (min lam_min 1) γ β μ
      (q_min / 2) (2 * β * min lam_min 1 / γ) t₀
      (fun s ↦ augRegressor (x_p s) (r s) 0)
      (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ Ξ_a s - augParamTrue K_x K_r lam)
      (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) - augParamTrue K_x K_r lam) := by
  have hsys := isHOTPESystem_of_msac hLyap hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower he_u hHOT
  have hdu : ∀ t ≥ t₀, satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)) =
    0 :=
    fun t ht ↦ by rw [satDiscrepancy_def, ballSat_of_norm_le (hunsat t ht), sub_self]
  exact
    { P_symm := hsys.P_symm
      P_posDef := hsys.P_posDef
      Q_symm := hsys.Q_symm
      Q_posDef := hsys.Q_posDef
      lyap_eq := hsys.lyap_eq
      w_min_pos := hsys.w_min_pos
      w_ge := hsys.w_ge
      γ_pos := hsys.γ_pos
      β_pos := hsys.β_pos
      μ_nonneg := hsys.μ_nonneg
      c_e_pos := hsys.c_e_pos
      c_θ_pos := hsys.c_θ_pos
      mask_Ξ := hsys.mask_Ξ
      mask_Θ := hsys.mask_Θ
      hasDerivAt_e_u := fun t ht ↦ by have h := hsys.hasDerivAt_e_u t ht; rwa [hdu t ht] at h
      hasDerivAt_Ξ_a := fun t ht i j hm ↦ by
        have h := hsys.hasDerivAt_Ξ_a t ht i j hm; rwa [hdu t ht] at h
      hasDerivAt_Θ_tilde := fun t ht i j hm ↦ by
        have h := hsys.hasDerivAt_Θ_tilde t ht i j hm; rwa [hdu t ht] at h
      lyap_decay := hsys.lyap_decay }

/-! ### Finite-Time Parameter Accuracy (Lemma 1) and Uniform Asymptotic Stability (Theorem 3) -/

/-- **Finite-Time Parameter Error Bound**: given `ε₁ > 0`
and `δ > 0`, there exists `T > 0` depending only on `ε₁`, `δ`, and the system constants such that
for any `t₁ ≥ t₀` and any solution `(e_u, Ξ_a, Θ_tilde)` of the High-Order Tuner error system
with `adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2`, there exists
`t₂ ∈ Icc t₁ (t₁ + T)` satisfying `frobNormSq (Θ_tilde t₂) ≤ δ ^ 2`. -/
theorem exists_frobNormSq_augParamErr_le_of_pe {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)}
    (hP : P.PosDef) (hw_pos : 0 < w_min) (hw_ge : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hpe : IsPersistentlyExciting t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖)
    {ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hδ : 0 < δ) :
    ∃ T > 0,
      ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
        IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2 →
        ∃ t₂ ∈ Icc t₁ (t₁ + T), frobNormSq (Θ_tilde t₂) ≤ δ ^ 2 := by
  obtain ⟨p_min, hp_min, _, _, hP_bounds⟩ := exists_pos_weightedNormSq_bounds hP
  set c_lo : ℝ := min p_min (w_min / (3 * γ))
  have hc_lo_pos : 0 < c_lo := lt_min hp_min (div_pos hw_pos (by positivity))
  obtain ⟨T, hT, hlyap⟩ := exists_time_hotLyapunov_le hP hw_pos hw_ge hγ hβ hμ hce hcθ
    hpe hΦ' hσ_pos hBp hε₁ (mul_pos hc_lo_pos (sq_pos_of_pos hδ))
  refine ⟨T, hT, fun e_u Ξ_a Θ_tilde hsys t₁ ht₁ hinit ↦ ?_⟩
  obtain ⟨t₂, ht₂, hV⟩ := hlyap e_u Ξ_a Θ_tilde hsys t₁ ht₁ hinit
  have hlow := (hotLyapunov_lower mask hw_pos hγ (fun v ↦ (hP_bounds v).1) hw_ge
    (e_u t₂) (hsys.mask_Ξ t₂) (hsys.mask_Θ t₂)).trans hV
  have hsq_le : adaptiveErrorNormSq (e_u t₂) (Ξ_a t₂) (Θ_tilde t₂) ≤ δ ^ 2 := by
    dsimp only [c_lo] at hlow; nlinarith only [hlow, hc_lo_pos]
  rw [adaptiveErrorNormSq_def] at hsq_le
  exact ⟨t₂, ht₂, by linarith only [hsq_le, sq_nonneg ‖e_u t₂‖, frobNormSq_nonneg' (Ξ_a t₂)]⟩

/-- **Finite-Time Parameter Error Bound under Subinterval PE (`\label{lemma: theta_bound}` and
`\label{equ:PE}`)**: direct corollary of `exists_frobNormSq_augParamErr_le_of_pe` when persistent
excitation is stated via the subinterval average condition `IsPersistentlyExcitingSubinterval`. -/
theorem exists_frobNormSq_augParamErr_le_of_peSubinterval {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)}
    (hP : P.PosDef) (hw_pos : 0 < w_min) (hw_ge : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hpe : IsPersistentlyExcitingSubinterval t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖)
    {ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hδ : 0 < δ) :
    ∃ T > 0,
      ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin p) ℝ),
        IsHOTPESystem A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2 →
        ∃ t₂ ∈ Icc t₁ (t₁ + T), frobNormSq (Θ_tilde t₂) ≤ δ ^ 2 :=
  exists_frobNormSq_augParamErr_le_of_pe hP hw_pos hw_ge hγ hβ hμ hce hcθ
    ((isPersistentlyExciting_iff_subinterval hΦ').mpr hpe) hΦ' hσ_pos hBp hε₁ hδ

/-- MSAC block-weight specialization of `exists_frobNormSq_augParamErr_le_of_pe` for
`mask = augParamMask`, `w = augBlockWeight lam`, `w_min = min lam_min 1`, `c_e = q_min / 2`, and
`c_θ = 2 * β * min lam_min 1 / γ`. -/
theorem exists_frobNormSq_msac_augParamErr_le_of_pe {n_x n_u : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {q_min lam_min γ β μ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    (hP : P.PosDef) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_ge : ∀ i, lam_min ≤ lam i) (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hpe : IsPersistentlyExciting t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖)
    {ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hδ : 0 < δ) :
    ∃ T > 0,
      ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ),
        IsHOTPESystem A_m P Q B_p augParamMask (augBlockWeight lam) (min lam_min 1)
          γ β μ (q_min / 2) (2 * β * min lam_min 1 / γ) t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2 →
        ∃ t₂ ∈ Icc t₁ (t₁ + T), frobNormSq (Θ_tilde t₂) ≤ δ ^ 2 := by
  have hw_pos : 0 < min lam_min 1 := lt_min hlam_min zero_lt_one
  exact exists_frobNormSq_augParamErr_le_of_pe hP hw_pos
    (fun i j _ ↦ augBlockWeight_ge_min' hlam_ge i j) hγ hβ hμ (half_pos hq_min)
    (by positivity) hpe hΦ' hσ_pos hBp hε₁ hδ

/-- MSAC block-weight specialization of `exists_frobNormSq_augParamErr_le_of_peSubinterval` for
`mask = augParamMask`, `w = augBlockWeight lam`, `w_min = min lam_min 1`, `c_e = q_min / 2`, and
`c_θ = 2 * β * min lam_min 1 / γ`, matching `\label{lemma: theta_bound}` under
`\label{equ:PE}`. -/
theorem exists_frobNormSq_msac_augParamErr_le_of_peSubinterval {n_x n_u : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {q_min lam_min γ β μ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    (hP : P.PosDef) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_ge : ∀ i, lam_min ≤ lam i) (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hpe : IsPersistentlyExcitingSubinterval t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖)
    {ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hδ : 0 < δ) :
    ∃ T > 0,
      ∀ (e_u : ℝ → EuclideanSpace ℝ (Fin n_x))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ),
        IsHOTPESystem A_m P Q B_p augParamMask (augBlockWeight lam) (min lam_min 1)
          γ β μ (q_min / 2) (2 * β * min lam_min 1 / γ) t₀ Φ_a e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ t₀, adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ ε₁ ^ 2 →
        ∃ t₂ ∈ Icc t₁ (t₁ + T), frobNormSq (Θ_tilde t₂) ≤ δ ^ 2 :=
  exists_frobNormSq_msac_augParamErr_le_of_pe hP hq_min hlam_min hlam_ge hγ hβ hμ
    ((isPersistentlyExciting_iff_subinterval hΦ').mpr hpe) hΦ' hσ_pos hBp hε₁ hδ

/-- **Uniform Asymptotic Stability under Persistent Excitation**:
when the augmented regressor `Φ_a` is persistently exciting with bounded derivative and `B_p` has
full column rank, the shifted origin `(e_u, Ξ_a, Θ_tilde) = (0, 0, 0)` of the High-Order Tuner
adaptive error system is uniformly asymptotically stable. -/
theorem isUniformlyAsymptoticallyStable_msac_origin {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)}
    (hP : P.PosDef) (hw_pos : 0 < w_min) (hw_ge : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hpe : IsPersistentlyExciting t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖) :
    IsUniformlyAsymptoticallyStableOrigin A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a := by
  rw [isUniformlyAsymptoticallyStableOrigin_def]
  obtain ⟨p_min, hp_min, p_max, hp_max, hP_bounds⟩ := exists_pos_weightedNormSq_bounds hP
  have hw_max_pos : 0 < wMax mask w := wMax_pos mask w
  set c_lo : ℝ := min p_min (w_min / (3 * γ))
  have hc_lo_pos : 0 < c_lo := lt_min hp_min (div_pos hw_pos (by positivity))
  set C_hi : ℝ := max p_max (3 * wMax mask w / γ)
  have hC_hi_pos : 0 < C_hi := lt_max_of_lt_left hp_max
  refine ⟨fun ε hε ↦ ?_, ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩⟩
  · set η : ℝ := Real.sqrt (c_lo / C_hi) * ε
    refine ⟨η, mul_pos (Real.sqrt_pos.mpr (div_pos hc_lo_pos hC_hi_pos)) hε,
      fun e_u Ξ_a Θ_tilde hsys t₁ ht₁ hinit t ht ↦ ?_⟩
    have hmono := hotLyapunov_antitone hsys ht₁ (ht₁.trans ht) ht
    have hlow := hotLyapunov_lower mask hw_pos hγ (fun v ↦ (hP_bounds v).1) hw_ge
      (e_u t) (hsys.mask_Ξ t) (hsys.mask_Θ t)
    have hup := hotLyapunov_upper mask hw_max_pos hγ (fun v ↦ (hP_bounds v).2)
      (fun _ _ hm ↦ le_wMax mask w hm) (e_u t₁) (hsys.mask_Ξ t₁) (hsys.mask_Θ t₁)
    have hη_sq : C_hi * η ^ 2 = c_lo * ε ^ 2 := by
      dsimp only [η]; rw [mul_pow, Real.sq_sqrt (div_nonneg hc_lo_pos.le hC_hi_pos.le)]
      field_simp [hC_hi_pos.ne']
    have hlt : c_lo * adaptiveErrorNormSq (e_u t) (Ξ_a t) (Θ_tilde t) < c_lo * ε ^ 2 := by
      dsimp only [c_lo, C_hi] at hlow hup ⊢
      nlinarith only [hmono, hlow, hup, hinit, hη_sq, hC_hi_pos]
    nlinarith only [hlt, hc_lo_pos]
  · obtain ⟨T, hT, hlyap⟩ := exists_time_hotLyapunov_le hP hw_pos hw_ge hγ hβ hμ hce hcθ
      hpe hΦ' hσ_pos hBp zero_lt_one (div_pos (mul_pos hc_lo_pos (sq_pos_of_pos hδ)) zero_lt_two)
    refine ⟨T, hT, fun e_u Ξ_a Θ_tilde hsys t₁ ht₁ hinit t ht ↦ ?_⟩
    obtain ⟨t₂, ht₂, hVt₂⟩ := hlyap e_u Ξ_a Θ_tilde hsys t₁ ht₁ (by linarith only [hinit])
    have ht2_le_t : t₂ ≤ t := by linarith only [ht₂.2, ht]
    have hmono := hotLyapunov_antitone hsys (ht₁.trans ht₂.1)
      (ht₁.trans (ht₂.1.trans ht2_le_t)) ht2_le_t
    have hlow := hotLyapunov_lower mask hw_pos hγ (fun v ↦ (hP_bounds v).1) hw_ge
      (e_u t) (hsys.mask_Ξ t) (hsys.mask_Θ t)
    have hlt : c_lo * adaptiveErrorNormSq (e_u t) (Ξ_a t) (Θ_tilde t) < c_lo * δ ^ 2 := by
      dsimp only [c_lo] at hlow ⊢; nlinarith only [hmono, hlow, hVt₂, hc_lo_pos, sq_pos_of_pos hδ]
    nlinarith only [hlt, hc_lo_pos]

/-- **Uniform Asymptotic Stability under Subinterval PE (`\label{thm: PE}` and
`\label{equ:PE}`)**: direct corollary of `isUniformlyAsymptoticallyStable_msac_origin` taking the
subinterval persistent excitation condition `IsPersistentlyExcitingSubinterval`. -/
theorem isUniformlyAsymptoticallyStable_msac_origin_of_peSubinterval {n_x n_u p : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {mask : Fin n_u → Fin p → Bool} {w : Fin n_u → Fin p → ℝ}
    {w_min γ β μ c_e c_θ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin p)}
    (hP : P.PosDef) (hw_pos : 0 < w_min) (hw_ge : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ) (hce : 0 < c_e) (hcθ : 0 < c_θ)
    (hpe : IsPersistentlyExcitingSubinterval t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖) :
    IsUniformlyAsymptoticallyStableOrigin A_m P Q B_p mask w w_min γ β μ c_e c_θ t₀ Φ_a :=
  isUniformlyAsymptoticallyStable_msac_origin hP hw_pos hw_ge hγ hβ hμ hce hcθ
    ((isPersistentlyExciting_iff_subinterval hΦ').mpr hpe) hΦ' hσ_pos hBp

/-- MSAC block-weight specialization of `isUniformlyAsymptoticallyStable_msac_origin` for
`mask = augParamMask`, `w = augBlockWeight lam`, `w_min = min lam_min 1`, `c_e = q_min / 2`, and
`c_θ = 2 * β * min lam_min 1 / γ`, matching `isHOTPESystem_of_msac_closedLoop`. -/
theorem isUniformlyAsymptoticallyStable_msac_augOrigin {n_x n_u : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {q_min lam_min γ β μ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    (hP : P.PosDef) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_ge : ∀ i, lam_min ≤ lam i) (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hpe : IsPersistentlyExciting t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖) :
    IsUniformlyAsymptoticallyStableOrigin A_m P Q B_p augParamMask (augBlockWeight lam)
      (min lam_min 1) γ β μ (q_min / 2) (2 * β * min lam_min 1 / γ) t₀ Φ_a := by
  have hw_pos : 0 < min lam_min 1 := lt_min hlam_min zero_lt_one
  exact isUniformlyAsymptoticallyStable_msac_origin hP hw_pos
    (fun i j _ ↦ augBlockWeight_ge_min' hlam_ge i j) hγ hβ hμ (half_pos hq_min)
    (by positivity) hpe hΦ' hσ_pos hBp

/-- MSAC block-weight specialization of
`isUniformlyAsymptoticallyStable_msac_origin_of_peSubinterval` for `mask = augParamMask`,
`w = augBlockWeight lam`, `w_min = min lam_min 1`, `c_e = q_min / 2`, and
`c_θ = 2 * β * min lam_min 1 / γ`, matching `\label{thm: PE}` under `\label{equ:PE}` with the
augmented regressor `augRegressor`. -/
theorem isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval {n_x n_u : ℕ}
    {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {q_min lam_min γ β μ t₀ L_φ σ_min : ℝ}
    {Φ_a Φ'_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    (hP : P.PosDef) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_ge : ∀ i, lam_min ≤ lam i) (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 ≤ μ)
    (hpe : IsPersistentlyExcitingSubinterval t₀ Φ_a)
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ_a (Φ'_a t) t ∧ ‖Φ'_a t‖ ≤ L_φ)
    (hσ_pos : 0 < σ_min)
    (hBp : ∀ v : EuclideanSpace ℝ (Fin n_u), σ_min * ‖v‖ ≤ ‖B_p.toEuclideanLin v‖) :
    IsUniformlyAsymptoticallyStableOrigin A_m P Q B_p augParamMask (augBlockWeight lam)
      (min lam_min 1) γ β μ (q_min / 2) (2 * β * min lam_min 1 / γ) t₀ Φ_a :=
  isUniformlyAsymptoticallyStable_msac_augOrigin hP hq_min hlam_min hlam_ge hγ hβ hμ
    ((isPersistentlyExciting_iff_subinterval hΦ').mpr hpe) hΦ' hσ_pos hBp

/-- **Statement-discrepancy witness (`\label{thm: PE}`, `main.tex:411`)**:
`Theorem 3` prints the equilibrium origin of `\label{equ:HT_adap}` as `e_u = 0, Ξ_a = 0, Θ_a = 0`.
For any matched plant with nonzero true parameters `Θ_a = augParamTrue K_x K_r lam ≠ 0`, the
unshifted point `(e_u, Ξ_a, Θ̂_a) ≡ (0, 0, 0)` (constant zero tracking error and zero estimates
`K̂_x = 0`, `K̂_r = 0`, `λ̂ = 0`) satisfies the High-Order Tuner adaptation equations `IsMSACHOTSol`
yet fails to be an equilibrium of the coupled augmented-error ODE whenever
`Φ_a` excites `Θ_a`. On `Fin 1 × Fin 1`, `IsPlantMatched`, `IsHurwitzLyapunov`, `Θ_a ≠ 0`, and
`IsMSACHOTSol` hold at `(0, 0, 0)`, yet the `\label{equ:e_u_dyn}` right-hand side evaluates to
`!₂[1] ≠ 0`, contradicting `HasDerivAt (fun _ ↦ (0 : _)) _ 0`. -/
theorem printedTheorem3Origin_not_equilibrium_fin1 :
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := ![1]
    let A_m : Matrix (Fin 1) (Fin 1) ℝ := -1
    let B_m : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K_x : Matrix (Fin 1) (Fin 1) ℝ := -1
    let K_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let Θ_a : Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := augParamTrue K_x K_r lam
    let x_p : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
    let r : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let du : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let e_u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Ξ_a : ℝ → Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := fun _ ↦ 0
    let K_x_hat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let K_r_hat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let lam_hat : ℝ → Fin 1 → ℝ := fun _ ↦ 0
    let Θ_hat_a : ℝ → Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ :=
      fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)
    let Φ_a : ℝ → EuclideanSpace ℝ (Fin (1 + 2 * 1)) :=
      fun s ↦ augRegressor (x_p s) (r s) (du s)
    IsPlantMatched A_p B_p lam A_m B_m K_x K_r ∧
      IsHurwitzLyapunov A_m P Q ∧
      Θ_a ≠ 0 ∧
      IsMSACHOTSol B_p P 1 1 4 0 e_u Φ_a Ξ_a Θ_hat_a ∧
      ¬ (∀ t ≥ (0 : ℝ),
        HasDerivAt e_u
          (A_m.toEuclideanLin (e_u t) +
            B_p.toEuclideanLin
              ((augBlockMul lam (Θ_hat_a t - Θ_a)).toEuclideanLin (Φ_a t))) t) := by
  intro A_p B_p lam A_m B_m K_x K_r P Q Θ_a x_p r du e_u Ξ_a K_x_hat K_r_hat lam_hat
    Θ_hat_a Φ_a
  have hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r := by
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A_p, B_p, lam, A_m, B_m, K_x, K_r, effInputMatrix_def]
  have hLyap : IsHurwitzLyapunov A_m P Q := ⟨Matrix.isSymm_one, Matrix.PosDef.one,
    Matrix.isSymm_one.smul 2, Matrix.PosDef.one.smul (by norm_num),
    by ext i j; fin_cases i; fin_cases j; simp [A_m, P, Q]; norm_num⟩
  have hΘ_ne : Θ_a ≠ 0 := by
    intro h0
    have hentry := congr_fun (congr_fun h0 0) (augColKx 0)
    simp [Θ_a, K_x] at hentry
  have hΘhat_zero : ∀ s i j, Θ_hat_a s i j = 0 := fun s i j ↦ by
    dsimp only [Θ_hat_a, augParamEst_def, augParamTrue_def, Matrix.of_apply]
    rcases splitAugCol j with (_ | _) | _ <;> simp [K_x_hat, K_r_hat, lam_hat, Matrix.diagonal]
  have hHOT : IsMSACHOTSol B_p P 1 1 4 0 e_u Φ_a Ξ_a Θ_hat_a := by
    refine ⟨fun t _ i j _ ↦ ⟨?_, ?_⟩, fun i j _ s ↦ ⟨rfl, hΘhat_zero s i j⟩⟩
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [e_u])
    · rw [show (fun s ↦ Θ_hat_a s i j) = fun _ ↦ 0 from funext fun s ↦ hΘhat_zero s i j]
      exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [Ξ_a, hΘhat_zero t i j])
  refine ⟨hMatch, hLyap, hΘ_ne, hHOT, fun hDeriv ↦ ?_⟩
  have heq := HasDerivAt.unique (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 1)))
    (hDeriv 0 le_rfl)
  have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
  have hrhs : (A_m.toEuclideanLin (e_u 0) +
      B_p.toEuclideanLin ((augBlockMul lam (Θ_hat_a 0 - Θ_a)).toEuclideanLin (Φ_a 0))) 0 = 1 := by
    dsimp only [e_u, Θ_hat_a, Θ_a, Φ_a]
    rw [effInputMatrix_augParamErr_eq]
    simp [A_m, B_p, lam, K_x_hat, K_r_hat, lam_hat, K_x, K_r, x_p, r, du, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  rw [hrhs] at h0
  simp at h0

end Papers.arxiv_2303_06221
