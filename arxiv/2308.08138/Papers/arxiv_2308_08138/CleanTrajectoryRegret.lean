module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.RegretDecomposition
public import Papers.arxiv_2308_08138.TrajectoryEstimation

/-!
# Clean-Trajectory $\mathcal{O}(\sqrt{T})$ Regret and Shift Lemmas (Theorem 1)

This module formalizes Theorem 1 of Liu and Chen (`arXiv:2308.08138v1`, `paper.tex:272-278`,
`\label{thm: sqrt-T regret}`), proving $\mathrm{rgt}_T(\mathcal{A}_0, \Pi^{\mathrm{ADAC}}) \le
C_0 \sqrt{T}$ for Algorithm 3 (`cleanTrajADACPolicy`) when supplied with a clean persistently
exciting trajectory $(u^d, x^d)$, together with the trajectory-shift and geometric-convolution
estimates used in the Stage 1 to Stage 2 transition analysis.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator InnerProductSpace ProbabilityTheory

/-! ### 1. Clean-Trajectory $\mathcal{O}(\sqrt{T})$ Regret (Theorem 2) -/

section CleanTrajectoryRegret

/-- Closed-loop state sequence in `cleanTrajADACHistory` coincides with `noisyTrajectory` driven
by `cleanTrajADACPolicy`. -/
theorem cleanTrajADACHistory_state_eq_noisyTrajectory {n m L N T : ℕ}
    (lti : LTIMatrices n m) (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (w : ℕ → Fin n → ℝ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) (t : ℕ) :
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).1 t =
      noisyTrajectory lti 0 (cleanTrajADACPolicy lti c w T L N hL hM G uData xHatData) w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    rw [Function.update_self, ih, noisyTrajectory_succ, cleanTrajADACPolicy_def,
      cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    rw [Function.update_self]

/-- Operator norm bound $\|H_1\| \le \|B\| / (1 - \rho)$ for the clean Hankel predictor input
block $H_1 = [A^{L-2} B \;\cdots\; B]$. -/
lemma norm_predictorH1_le {n m L N : ℕ} {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData) :
    ‖predictorH1 L N hL uData xData‖ ≤ ‖lti.B‖ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hab.2.rho_lt_one
  have hblocks := (hankelPredictor_blocks_eq hab hL hN hclean hpe).2.2.2
  refine l2_opNorm_le_of_sq_mulVec_le _ (by positivity) fun v ↦ ?_
  have hvec : euclideanVecNorm
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin (L - 1) × Fin m)
        (predictorH1 L N hL uData xData) v).ofLp) ≤
      (‖lti.B‖ / (1 - ρ)) * ‖v‖ := by
    have hsumEq :
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin (L - 1) × Fin m)
          (predictorH1 L N hL uData xData) v).ofLp =
        ∑ p : Fin (L - 1),
          (lti.A ^ (L - 2 - p.1) * lti.B) *ᵥ (fun j : Fin m ↦ v.ofLp (p, j)) := by
      ext r
      rw [toEuclideanLin_ofLp_eq_mulVec]
      simp only [hblocks, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
        Finset.sum_apply]
    rw [hsumEq]
    have hgeom : ∑ p : Fin (L - 1), ρ ^ (L - 2 - p.1) ≤ 1 / (1 - ρ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ρ ^ (L - 2 - k)) (L - 1),
        ← Finset.sum_range_reflect (fun k ↦ ρ ^ (L - 2 - k)) (L - 1)]
      have heqPow : ∑ j ∈ Finset.range (L - 1), ρ ^ (L - 2 - (L - 1 - 1 - j)) =
          ∑ j ∈ Finset.range (L - 1), ρ ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        congr 1; omega
      rw [heqPow, geom_sum_eq (ne_of_lt hab.2.rho_lt_one), ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hab.2.rho_pos.le (L - 1)]) h1ρ.le
    calc euclideanVecNorm
          (∑ p : Fin (L - 1),
            (lti.A ^ (L - 2 - p.1) * lti.B) *ᵥ (fun j : Fin m ↦ v.ofLp (p, j)))
        ≤ ∑ p : Fin (L - 1),
            euclideanVecNorm
              ((lti.A ^ (L - 2 - p.1) * lti.B) *ᵥ (fun j : Fin m ↦ v.ofLp (p, j))) :=
          euclideanVecNorm_sum_le _ _
      _ ≤ ∑ p : Fin (L - 1), (ρ ^ (L - 2 - p.1) * ‖lti.B‖) * ‖v‖ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hslice : euclideanVecNorm (fun j : Fin m ↦ v.ofLp (p, j)) ≤ ‖v‖ := by
            have hsq : euclideanVecNorm (fun j : Fin m ↦ v.ofLp (p, j)) ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fintype.sum_prod_type]
              simp only [Real.norm_eq_abs, sq_abs]
              exact Finset.single_le_sum
                (f := fun q : Fin (L - 1) ↦ ∑ r : Fin m, v.ofLp (q, r) ^ 2)
                (fun q _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
            exact (sq_le_sq₀ (euclideanVecNorm_nonneg _) (norm_nonneg _)).mp hsq
          calc euclideanVecNorm
                ((lti.A ^ (L - 2 - p.1) * lti.B) *ᵥ (fun j : Fin m ↦ v.ofLp (p, j)))
              ≤ ‖lti.A ^ (L - 2 - p.1) * lti.B‖ *
                  euclideanVecNorm (fun j : Fin m ↦ v.ofLp (p, j)) :=
                euclideanVecNorm_mulVec_le _ _
            _ ≤ (ρ ^ (L - 2 - p.1) * ‖lti.B‖) * ‖v‖ :=
                mul_le_mul
                  ((Matrix.l2_opNorm_mul _ _).trans
                    (mul_le_mul_of_nonneg_right
                      (hab.2.norm_pow_le_one (L - 2 - p.1)) (norm_nonneg _)))
                  hslice (euclideanVecNorm_nonneg _)
                  (mul_nonneg (pow_nonneg hab.2.rho_pos.le _) (norm_nonneg _))
      _ = (∑ p : Fin (L - 1), ρ ^ (L - 2 - p.1)) * (‖lti.B‖ * ‖v‖) := by
          simp_rw [mul_assoc]
          rw [← Finset.sum_mul]
      _ ≤ (1 / (1 - ρ)) * (‖lti.B‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = (‖lti.B‖ / (1 - ρ)) * ‖v‖ := by ring
  have hnormEq :
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin (L - 1) × Fin m)
        (predictorH1 L N hL uData xData) v)‖ =
      euclideanVecNorm
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin (L - 1) × Fin m)
          (predictorH1 L N hL uData xData) v).ofLp) := rfl
  rw [hnormEq]
  exact pow_le_pow_left₀ (euclideanVecNorm_nonneg _) hvec 2

/-- Uniform state norm bound for `noisyTrajectory lti 0 u w` when `‖u t‖ ≤ Bu` for `t < K`. -/
lemma noisyTrajectory_norm_le_of_bound {n m : ℕ} (lti : LTIMatrices n m)
    {u : ℕ → Fin m → ℝ} {w : ℕ → Fin n → ℝ} {ρ ε Bu : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    (hBu : 0 ≤ Bu) {K : ℕ} (hu : ∀ t < K, euclideanVecNorm (u t) ≤ Bu)
    {t : ℕ} (ht : t ≤ K) :
    euclideanVecNorm (noisyTrajectory lti 0 u w t) ≤ (‖lti.B‖ * Bu + ε) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  induction t with
  | zero =>
    rw [noisyTrajectory_zero, euclideanVecNorm_zero]
    have hε := hw.1
    positivity
  | succ t ih =>
    rw [noisyTrajectory_succ]
    have hprev := ih (Nat.le_of_succ_le ht)
    have hA1 : ‖lti.A‖ ≤ ρ := by simpa using hA.norm_pow_le_one 1
    calc euclideanVecNorm (lti.A *ᵥ noisyTrajectory lti 0 u w t + lti.B *ᵥ u t + w t)
        ≤ euclideanVecNorm (lti.A *ᵥ noisyTrajectory lti 0 u w t + lti.B *ᵥ u t) +
            euclideanVecNorm (w t) := euclideanVecNorm_add_le _ _
      _ ≤ (euclideanVecNorm (lti.A *ᵥ noisyTrajectory lti 0 u w t) +
            euclideanVecNorm (lti.B *ᵥ u t)) + euclideanVecNorm (w t) :=
          add_le_add (euclideanVecNorm_add_le _ _) le_rfl
      _ ≤ (‖lti.A‖ * euclideanVecNorm (noisyTrajectory lti 0 u w t) +
            ‖lti.B‖ * euclideanVecNorm (u t)) + euclideanVecNorm (w t) :=
          add_le_add (add_le_add (euclideanVecNorm_mulVec_le _ _)
            (euclideanVecNorm_mulVec_le _ _)) le_rfl
      _ ≤ ρ * ((‖lti.B‖ * Bu + ε) / (1 - ρ)) + ‖lti.B‖ * Bu + ε := by
          refine add_le_add (add_le_add ?_ ?_) (hw.2 t)
          · exact mul_le_mul hA1 hprev (euclideanVecNorm_nonneg _) hA.rho_pos.le
          · exact mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _)
      _ = (‖lti.B‖ * Bu + ε) / (1 - ρ) := by field_simp [h1ρ.ne']; ring

/-- Uniform $\ell^2$-norm bound on open-loop ADAC controls `adacPolicyControl M wAcc t`. -/
lemma adacPolicyControl_norm_le {n m L : ℕ}
    {M : Fin L → Matrix (Fin m) (Fin n) ℝ} {D Bw : ℝ}
    (hD : 0 ≤ D) (hBw : 0 ≤ Bw) (hM : ∀ i : Fin L, ‖M i‖ ≤ D)
    {wAcc : ℕ → Fin n → ℝ} (hw : ∀ t : ℕ, euclideanVecNorm (wAcc t) ≤ Bw) (t : ℕ) :
    euclideanVecNorm (adacPolicyControl M wAcc t) ≤ (L : ℝ) * D * Bw := by
  rw [adacPolicyControl_def]
  calc euclideanVecNorm (∑ i : Fin L, M i *ᵥ histVec wAcc t (i.1 + 1))
      ≤ ∑ i : Fin L, euclideanVecNorm (M i *ᵥ histVec wAcc t (i.1 + 1)) :=
        euclideanVecNorm_sum_le _ _
    _ ≤ ∑ _i : Fin L, D * Bw := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hhist : euclideanVecNorm (histVec wAcc t (i.1 + 1)) ≤ Bw := by
          by_cases hle : i.1 + 1 ≤ t
          · rw [histVec_of_le _ hle]; exact hw _
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), euclideanVecNorm_zero]; exact hBw
        exact (euclideanVecNorm_mulVec_le _ _).trans
          (mul_le_mul (hM i) hhist (euclideanVecNorm_nonneg _) hD)
    _ = (L : ℝ) * D * Bw := by simp [mul_assoc]

/-- Uniform $\ell^2$-norm bound on reference ADAC trajectories `adacPolicyState`. -/
lemma adacPolicyState_norm_le {n m L : ℕ} (lti : LTIMatrices n m)
    {w : ℕ → Fin n → ℝ} {ρ ε D : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} (hM : IsConvexControllerSet L Mset D)
    {M : Fin L → Matrix (Fin m) (Fin n) ℝ} (hMin : M ∈ Mset) (t : ℕ) :
    euclideanVecNorm (adacPolicyState lti w M (accDisturbance lti.A w) t) ≤
      stage2StateBoundC5 ρ ε ‖lti.B‖ D L := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hε := hw.1
  have hu : ∀ s < t,
      euclideanVecNorm (adacPolicyControl M (accDisturbance lti.A w) s) ≤
        (L : ℝ) * D * (ε / (1 - ρ)) :=
    fun s _ ↦ adacPolicyControl_norm_le hDpos.le (by positivity)
      (hM.2.2.2.2 M hMin) (euclideanVecNorm_accDisturbance_le hA hw) s
  have htraj := noisyTrajectory_norm_le_of_bound lti hA hw (by positivity) hu le_rfl
  have hEq : (‖lti.B‖ * ((L : ℝ) * D * (ε / (1 - ρ))) + ε) / (1 - ρ) =
      stage2StateBoundC5 ρ ε ‖lti.B‖ D L := by
    rw [stage2StateBoundC5_def]; field_simp [h1ρ.ne']; ring
  rwa [hEq] at htraj

/-- Reduction of `policyRegret` over `adacTrajectorySet` to a uniform cumulative-cost gap bound
against every `MStar ∈ Mset`. -/
lemma policyRegret_adacTrajectorySet_le_of_forall {n m L T : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G B : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} (hM : IsConvexControllerSet L Mset D)
    (uAlg : ℕ → Fin m → ℝ) (xAlg : ℕ → Fin n → ℝ)
    (hgap : ∀ MStar ∈ Mset,
      totalCost c uAlg xAlg T -
        totalCost c (adacPolicyControl MStar (accDisturbance lti.A w))
          (adacPolicyState lti w MStar (accDisturbance lti.A w)) T ≤ B) :
    policyRegret c uAlg xAlg (adacTrajectorySet lti w Mset) T ≤ B := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hε := hw.1
  let S : Set ℝ :=
    { J : ℝ | ∃ traj ∈ adacTrajectorySet lti w Mset, J = totalCost c traj.1 traj.2 T }
  obtain ⟨M₀, hM₀⟩ := hM.1
  have hSne : S.Nonempty := ⟨_, ⟨_, ⟨M₀, hM₀, rfl⟩, rfl⟩⟩
  let K₀ : ℝ := G * ((L : ℝ) * D * (ε / (1 - ρ)) + stage2StateBoundC5 ρ ε ‖lti.B‖ D L)
  have hSbdd : BddBelow S := by
    refine ⟨totalCost c 0 0 T - (T : ℝ) * K₀, ?_⟩
    rintro J ⟨traj, ⟨M, hMin, rfl⟩, rfl⟩
    have hsum : ∑ t ∈ Finset.range T,
        (c t 0 0 - c t (adacPolicyControl M (accDisturbance lti.A w) t)
          (adacPolicyState lti w M (accDisturbance lti.A w) t)) ≤ (T : ℝ) * K₀ := by
      calc ∑ t ∈ Finset.range T,
            (c t 0 0 - c t (adacPolicyControl M (accDisturbance lti.A w) t)
              (adacPolicyState lti w M (accDisturbance lti.A w) t))
          ≤ ∑ _t ∈ Finset.range T, K₀ := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hlip := hc.abs_sub_le t 0 (adacPolicyControl M (accDisturbance lti.A w) t)
              0 (adacPolicyState lti w M (accDisturbance lti.A w) t)
            have hu := adacPolicyControl_norm_le hDpos.le (by positivity)
              (hM.2.2.2.2 M hMin) (euclideanVecNorm_accDisturbance_le hA hw) t
            have hx := adacPolicyState_norm_le lti hA hw hM hMin t
            have hsum : euclideanVecNorm (0 - adacPolicyControl M (accDisturbance lti.A w) t) +
                euclideanVecNorm (0 - adacPolicyState lti w M (accDisturbance lti.A w) t) ≤
                (L : ℝ) * D * (ε / (1 - ρ)) + stage2StateBoundC5 ρ ε ‖lti.B‖ D L := by
              have h1 : euclideanVecNorm (0 - adacPolicyControl M (accDisturbance lti.A w) t) ≤
                  (L : ℝ) * D * (ε / (1 - ρ)) := by
                simpa [euclideanVecNorm_def] using hu
              have h2 : euclideanVecNorm (0 - adacPolicyState lti w M (accDisturbance lti.A w) t) ≤
                  stage2StateBoundC5 ρ ε ‖lti.B‖ D L := by
                simpa [euclideanVecNorm_def] using hx
              exact add_le_add h1 h2
            exact (le_abs_self _).trans
              (hlip.trans (mul_le_mul_of_nonneg_left hsum hGpos.le))
        _ = (T : ℝ) * K₀ := by simp
    have hdiff : totalCost c 0 0 T - totalCost c (adacPolicyControl M (accDisturbance lti.A w))
        (adacPolicyState lti w M (accDisturbance lti.A w)) T ≤ (T : ℝ) * K₀ := by
      simpa [totalCost_def, Finset.sum_sub_distrib] using hsum
    linarith
  have hleSinf : totalCost c uAlg xAlg T - B ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro J ⟨traj, ⟨MStar, hMStar, rfl⟩, rfl⟩
    have h := hgap MStar hMStar
    linarith
  change totalCost c uAlg xAlg T - sInf S ≤ B
  linarith

/-- Explicit polynomial regret constant $C_0$ for Algorithm 1 (`cleanTrajADACPolicy`, Theorem 2,
`paper.tex:275-277`). -/
noncomputable def cleanTrajADACRegretConstant (G D ρ ε normB : ℝ) (L m n : ℕ) : ℝ :=
  let r : ℝ := (1 + ρ ^ (L - 1)) / 2
  let Bw : ℝ := ε / (1 - ρ)
  let BH1 : ℝ := normB / (1 - ρ)
  let Gogd : ℝ := stage2OGDGradBound G Bw BH1 0 r L
  stage2RegretR1Constant G D Bw BH1 Gogd r 1 L m n

/-- Theorem 2 (`paper.tex:272-278`, `\label{thm: sqrt-T regret}`): when $(u^d, x^d)$ is a clean
persistently exciting trajectory of order $L + 2n$ with $2 \le L$ and $L + 2n \le N$, Algorithm 1
($\mathcal{A}_0$, `cleanTrajADACPolicy`) achieves
$\mathrm{rgt}_T(\mathcal{A}_0, \Pi^{\mathrm{ADAC}}) \le C_0 \sqrt{T}$. -/
theorem cleanTrajADACPolicy_regret_le {n m L N T : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ}
    (hab : IsControllableStable lti ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    (hL2 : 2 ≤ L) (hN : L + 2 * n ≤ N) (hTpos : 0 < T)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)}
    (hM : IsConvexControllerSet L Mset D)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hxDataClean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData) :
    let hL : 0 < L := by omega
    let uAlg := cleanTrajADACPolicy lti c w T L N hL hM G uData xData
    policyRegret c uAlg (noisyTrajectory lti 0 uAlg w) (adacTrajectorySet lti w Mset) T ≤
      cleanTrajADACRegretConstant G D ρ ε ‖lti.B‖ L m n * Real.sqrt T := by
  intro hL uAlg
  refine policyRegret_adacTrajectorySet_le_of_forall hab.2 hw hc hM _ _ fun MStar hMStar ↦ ?_
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hab.2.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hρnn : 0 ≤ ρ := hab.2.rho_pos.le
  have hblocks := hankelPredictor_blocks_eq hab hL hN hxDataClean hpe
  have hH0Zero : predictorH0 L N hL uData xData = 0 := hblocks.2.2.1
  have hH2Eq : predictorH2 L N hL uData xData = lti.A ^ (L - 1) := hblocks.2.1
  have hH1Le : ‖predictorH1 L N hL uData xData‖ ≤ ‖lti.B‖ / (1 - ρ) :=
    norm_predictorH1_le hab hL hN hxDataClean hpe
  have hPowLtOne : ρ ^ (L - 1) < 1 := pow_lt_one₀ hab.2.rho_pos.le hab.2.rho_lt_one (by omega)
  have hr0 : 0 ≤ (1 + ρ ^ (L - 1)) / 2 := by
    have := pow_nonneg hab.2.rho_pos.le (L - 1); linarith
  have hr1 : (1 + ρ ^ (L - 1)) / 2 < 1 := by linarith
  have h1r : 0 < 1 - (1 + ρ ^ (L - 1)) / 2 := sub_pos.mpr hr1
  have hH2Norm : ‖predictorH2 L N hL uData xData‖ ≤ (1 + ρ ^ (L - 1)) / 2 := by
    rw [hH2Eq]
    calc ‖lti.A ^ (L - 1)‖ ≤ ρ ^ (L - 1) := hab.2.norm_pow_le_one (L - 1)
      _ ≤ (1 + ρ ^ (L - 1)) / 2 := by linarith
  have hStateEq : ∀ t : ℕ,
      (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).1 t =
        noisyTrajectory lti 0 uAlg w t :=
    fun t ↦ cleanTrajADACHistory_state_eq_noisyTrajectory lti c w hL hM G uData xData t
  obtain ⟨hxPref, huPref, hwPref⟩ :=
    cleanTrajADACHistory_prefix lti c w T L N hL hM G uData xData
  have hwHatClean : ∀ t : ℕ,
      (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.2.1 t =
        accDisturbance lti.A w t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xData
      let xSeq : ℕ → Fin n → ℝ := fun s ↦ (hist s).1 s
      let wHat : ℕ → Fin n → ℝ := fun s ↦ (hist (s + 1)).2.2.1 s
      have hStepRec : wHat t =
          accNoiseAlg L N hL uData xData (uStepWindow L uAlg t)
            (histVec xSeq (t + 1) (L - 1)) (xSeq (t + 1)) (histVec wHat t (L - 1)) := by
        change (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.2.1 t = _
        rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
        dsimp only
        rw [Function.update_self]
        have hxNextEq : xSeq (t + 1) =
            lti.A *ᵥ (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).1 t +
              lti.B *ᵥ adacPolicyControl
                (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.2
                (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.1 t + w t := by
          change (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).1 (t + 1) = _
          rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
          dsimp only
          rw [Function.update_self]
        have hwinU : uStepWindow L
            (Function.update (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.1 t
              (adacPolicyControl
                (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.2
                (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.1 t)) t =
            uStepWindow L uAlg t := by
          ext k r
          simp only [uStepWindow_def]
          split_ifs with hk
          · by_cases hle : L - 1 - k.1 ≤ t + 1
            · rw [histVec_of_le _ hle, histVec_of_le _ hle]
              have hst : t + 1 - (L - 1 - k.1) ≤ t := by omega
              rcases Nat.lt_or_eq_of_le hst with hlt | heq
              · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
                exact congr_fun (huPref t _ hlt) r
              · rw [heq, Function.update_self]
                change adacPolicyControl
                  (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.2
                  (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.1 t r =
                  (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.1 t r
                rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
                dsimp only
                rw [Function.update_self]
            · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
          · rfl
        have hwinX : histVec
            (Function.update (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).1 (t + 1)
              (lti.A *ᵥ (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).1 t +
                lti.B *ᵥ adacPolicyControl
                  (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.2
                  (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.1 t + w t))
            (t + 1) (L - 1) = histVec xSeq (t + 1) (L - 1) := by
          by_cases hle : L - 1 ≤ t + 1
          · rw [histVec_of_le _ hle, histVec_of_le _ hle]
            have hst : t + 1 - (L - 1) ≤ t + 1 := Nat.sub_le _ _
            rcases Nat.lt_or_eq_of_le hst with hlt | heq
            · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
              exact hxPref t _ (by omega)
            · rw [heq, Function.update_self, hxNextEq]
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
        have hwinW : histVec
            (cleanTrajADACHistory lti c w T L N hL hM G uData xData t).2.2.1 t (L - 1) =
            histVec wHat t (L - 1) := by
          by_cases hle : L - 1 ≤ t
          · rw [histVec_of_le _ hle, histVec_of_le _ hle]
            exact hwPref t _ (by omega)
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
        rw [hwinU, hwinX, hwinW, ← hxNextEq]
      have hxSeqEq : xSeq = noisyTrajectory lti 0 uAlg w := funext hStateEq
      rw [hxSeqEq] at hStepRec
      have hFict := fictitious_lStep_representation hL uData xData uAlg
        (noisyTrajectory lti 0 uAlg w) wHat t hStepRec
      have hTrue := lStep_representation_of_trajectory hab hL hN hxDataClean hpe rfl
        (fun s ↦ noisyTrajectory_succ lti 0 uAlg w s) t
      have hHistEq : histVec wHat t (L - 1) = histVec (accDisturbance lti.A w) t (L - 1) := by
        by_cases hle : L - 1 ≤ t
        · rw [histVec_of_le _ hle, histVec_of_le _ hle]
          exact ih (t - (L - 1)) (by omega)
        · have hlt : t < L - 1 := Nat.not_le.mp hle
          rw [histVec_of_lt _ hlt, histVec_of_lt _ hlt]
      rw [hHistEq] at hFict
      have hDiff0 :
          (predictorH2 L N hL uData xData *ᵥ
            histVec (noisyTrajectory lti 0 uAlg w) (t + 1) (L - 1) +
            predictorH1 L N hL uData xData *ᵥ uStepBlock L uAlg t +
            (wHat t - predictorH2 L N hL uData xData *ᵥ
              histVec (accDisturbance lti.A w) t (L - 1))) -
          (predictorH2 L N hL uData xData *ᵥ
            histVec (noisyTrajectory lti 0 uAlg w) (t + 1) (L - 1) +
            predictorH1 L N hL uData xData *ᵥ uStepBlock L uAlg t +
            (accDisturbance lti.A w t - predictorH2 L N hL uData xData *ᵥ
              histVec (accDisturbance lti.A w) t (L - 1))) = 0 := by
        rw [← hFict, ← hTrue, sub_self]
      have hSub : wHat t - accDisturbance lti.A w t = 0 := by
        convert hDiff0 using 1
        abel
      exact sub_eq_zero.mp hSub
  have hR1 := stage2_regret_R1_bound_of_wHat (T := T) (T₂ := T) (C_H := 0) (δ_d := 0) (C₄ := 0)
    hab.2 hw hc hL2 hTpos le_rfl hM le_rfl le_rfl hH2Norm (by simp [hH0Zero])
    (fun s ↦ by rw [hwHatClean s, sub_self, euclideanVecNorm_zero]; norm_num) hMStar
  dsimp only at hR1
  have hBH0Zero : ‖predictorH0 L N hL uData xData‖ = 0 := by rw [hH0Zero, norm_zero]
  have hSqrtDiv : Real.sqrt T / Real.sqrt T = 1 :=
    div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hTpos)).ne'
  have hwHatFun :
      (fun t ↦ (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.2.1 t) =
        accDisturbance lti.A w := funext hwHatClean
  rw [hBH0Zero, hSqrtDiv, hwHatFun] at hR1
  simp only [mul_zero, add_zero, zero_mul] at hR1
  have hStarStateEq : ∀ t : ℕ,
      lStepPolicyState (predictorH1 L N hL uData xData) (predictorH2 L N hL uData xData)
        (adacPolicyControl MStar (accDisturbance lti.A w)) (accDisturbance lti.A w) t =
        adacPolicyState lti w MStar (accDisturbance lti.A w) t :=
    fun t ↦ lStepPolicyState_eq_noisyTrajectory hab hL hL2 hN hxDataClean hpe
      (adacPolicyControl MStar (accDisturbance lti.A w)) w t
  have hRegEq : totalCost c uAlg (noisyTrajectory lti 0 uAlg w) T -
      totalCost c (adacPolicyControl MStar (accDisturbance lti.A w))
        (adacPolicyState lti w MStar (accDisturbance lti.A w)) T =
      ∑ t ∈ Finset.range T,
        (c t ((cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.1 t)
            ((cleanTrajADACHistory lti c w T L N hL hM G uData xData t).1 t) -
          c t (adacPolicyControl MStar (accDisturbance lti.A w) t)
            (lStepPolicyState (predictorH1 L N hL uData xData) (predictorH2 L N hL uData xData)
              (adacPolicyControl MStar (accDisturbance lti.A w)) (accDisturbance lti.A w) t)) := by
    rw [totalCost_def, totalCost_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hStateEq t, hStarStateEq t]
    rfl
  set r : ℝ := (1 + ρ ^ (L - 1)) / 2
  set Bw : ℝ := ε / (1 - ρ)
  set BH1_act : ℝ := ‖predictorH1 L N hL uData xData‖
  set BH1_0 : ℝ := ‖lti.B‖ / (1 - ρ)
  have hBwNN : 0 ≤ Bw := by have hε := hw.1; positivity
  have hGogdActNN : 0 ≤ stage2OGDGradBound G Bw BH1_act 0 r L := by
    rw [stage2OGDGradBound_def]; positivity
  have hGogdLe : stage2OGDGradBound G Bw BH1_act 0 r L ≤ stage2OGDGradBound G Bw BH1_0 0 r L := by
    rw [stage2OGDGradBound_def, stage2OGDGradBound_def]
    gcongr
  have hGogd0NN : 0 ≤ stage2OGDGradBound G Bw BH1_0 0 r L := by
    rw [stage2OGDGradBound_def]; positivity
  have hC6Le :
      stage2RegretR1Constant G D Bw BH1_act (stage2OGDGradBound G Bw BH1_act 0 r L) r 1 L m n ≤
        cleanTrajADACRegretConstant G D ρ ε ‖lti.B‖ L m n := by
    dsimp [cleanTrajADACRegretConstant]
    rw [stage2RegretR1Constant_def, stage2RegretR1Constant_def]
    gcongr
  rw [hRegEq]
  exact hR1.trans (mul_le_mul_of_nonneg_right hC6Le (Real.sqrt_nonneg _))

end CleanTrajectoryRegret

/-! ### 2. Trajectory Shift and Geometric Convolution Estimates -/

section TrajectoryShiftHelpers

/-- Tail norm bound between the global accumulated disturbance and the Stage-2 shifted accumulated
disturbance starting at time $T_s$. -/
lemma accDisturbance_shift_sub_norm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε : ℝ}
    (hA : ExpStable A 1 ρ) (hw : IsBoundedDisturbance w ε) (T_s s : ℕ) :
    euclideanVecNorm
        (accDisturbance A w (T_s + s) - accDisturbance A (fun k ↦ w (T_s + k)) s) ≤
      ρ ^ (s + 1) * (ε / (1 - ρ)) := by
  cases T_s with
  | zero =>
    simp only [Nat.zero_add, sub_self, euclideanVecNorm_zero]
    have := hw.1
    have := hA.rho_pos.le
    have := sub_pos.mpr hA.rho_lt_one
    positivity
  | succ T₀ =>
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
    have hsplit : accDisturbance A w (T₀ + 1 + s) =
        accDisturbance A (fun k ↦ w (T₀ + 1 + k)) s +
          (A ^ (s + 1)) *ᵥ accDisturbance A w T₀ := by
      induction s with
      | zero =>
        rw [Nat.add_zero, accDisturbance_succ, accDisturbance_zero, pow_one, add_comm]
      | succ s ih =>
        rw [show T₀ + 1 + (s + 1) = (T₀ + 1 + s) + 1 by omega, accDisturbance_succ, ih,
          accDisturbance_succ, mulVec_add, mulVec_mulVec, ← pow_succ']
        abel
    rw [hsplit, add_sub_cancel_left]
    calc euclideanVecNorm ((A ^ (s + 1)) *ᵥ accDisturbance A w T₀)
        ≤ ‖A ^ (s + 1)‖ * euclideanVecNorm (accDisturbance A w T₀) :=
          euclideanVecNorm_mulVec_le _ _
      _ ≤ ρ ^ (s + 1) * (ε / (1 - ρ)) :=
          mul_le_mul (hA.norm_pow_le_one (s + 1))
            (euclideanVecNorm_accDisturbance_le hA hw T₀)
            (euclideanVecNorm_nonneg _) (pow_nonneg hA.rho_pos.le (s + 1))

/-- Shift decomposition of `noisyTrajectory` starting from time $T_s$. -/
lemma noisyTrajectory_shift_eq_add {n m : ℕ} (lti : LTIMatrices n m)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (T_s s : ℕ) :
    noisyTrajectory lti 0 u w (T_s + s) =
      (lti.A ^ s) *ᵥ noisyTrajectory lti 0 u w T_s +
        noisyTrajectory lti 0 (fun k ↦ u (T_s + k)) (fun k ↦ w (T_s + k)) s := by
  induction s with
  | zero =>
    simp [noisyTrajectory_zero, pow_zero, Matrix.one_mulVec]
  | succ s ih =>
    rw [show T_s + (s + 1) = (T_s + s) + 1 by omega, noisyTrajectory_succ, ih,
      noisyTrajectory_succ, mulVec_add, mulVec_mulVec, ← pow_succ']
    abel

/-- Control-difference sensitivity bound for zero-initialized `noisyTrajectory`. -/
lemma noisyTrajectory_control_diff_norm_le {n m : ℕ} (lti : LTIMatrices n m)
    {u₁ u₂ : ℕ → Fin m → ℝ} {w : ℕ → Fin n → ℝ} {ρ : ℝ}
    (hA : ExpStable lti.A 1 ρ) (s : ℕ) :
    euclideanVecNorm (noisyTrajectory lti 0 u₁ w s - noisyTrajectory lti 0 u₂ w s) ≤
      ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * ‖lti.B‖ * euclideanVecNorm (u₁ j - u₂ j) := by
  induction s with
  | zero => simp [noisyTrajectory_zero, euclideanVecNorm_zero]
  | succ s ih =>
    have hsub : noisyTrajectory lti 0 u₁ w (s + 1) - noisyTrajectory lti 0 u₂ w (s + 1) =
        lti.A *ᵥ (noisyTrajectory lti 0 u₁ w s - noisyTrajectory lti 0 u₂ w s) +
          lti.B *ᵥ (u₁ s - u₂ s) := by
      rw [noisyTrajectory_succ, noisyTrajectory_succ, mulVec_sub, mulVec_sub]
      abel
    have hA1 : ‖lti.A‖ ≤ ρ := by simpa using hA.norm_pow_le_one 1
    rw [hsub, Finset.sum_range_succ]
    have hsumShift : ∑ j ∈ Finset.range s, ρ ^ (s + 1 - 1 - j) * ‖lti.B‖ *
        euclideanVecNorm (u₁ j - u₂ j) =
        ρ * ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * ‖lti.B‖ * euclideanVecNorm (u₁ j - u₂ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [show s + 1 - 1 - j = (s - 1 - j) + 1 by omega, pow_succ']
      ring
    rw [hsumShift, show s + 1 - 1 - s = 0 by omega, pow_zero, one_mul]
    calc euclideanVecNorm (lti.A *ᵥ (noisyTrajectory lti 0 u₁ w s - noisyTrajectory lti 0 u₂ w s) +
            lti.B *ᵥ (u₁ s - u₂ s))
        ≤ euclideanVecNorm (lti.A *ᵥ (noisyTrajectory lti 0 u₁ w s -
              noisyTrajectory lti 0 u₂ w s)) +
            euclideanVecNorm (lti.B *ᵥ (u₁ s - u₂ s)) := euclideanVecNorm_add_le _ _
      _ ≤ ‖lti.A‖ * euclideanVecNorm (noisyTrajectory lti 0 u₁ w s - noisyTrajectory lti 0 u₂ w s) +
            ‖lti.B‖ * euclideanVecNorm (u₁ s - u₂ s) :=
          add_le_add (euclideanVecNorm_mulVec_le _ _) (euclideanVecNorm_mulVec_le _ _)
      _ ≤ ρ * ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * ‖lti.B‖ * euclideanVecNorm (u₁ j - u₂ j) +
            ‖lti.B‖ * euclideanVecNorm (u₁ s - u₂ s) :=
          add_le_add (mul_le_mul hA1 ih (euclideanVecNorm_nonneg _) hA.rho_pos.le) le_rfl

/-- Triangular geometric convolution sum bound. -/
lemma sum_range_convolution_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (T₂ : ℕ) :
    ∑ s ∈ Finset.range T₂, ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * a j ≤
      (1 / (1 - ρ)) * ∑ j ∈ Finset.range T₂, a j := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hswap : ∑ s ∈ Finset.range T₂, ∑ j ∈ Finset.range s, ρ ^ (s - 1 - j) * a j =
      ∑ j ∈ Finset.range T₂,
        (∑ s ∈ (Finset.range T₂).filter (fun s ↦ j < s), ρ ^ (s - 1 - j)) * a j := by
    simp_rw [Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro ⟨s, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp.1, hp.2⟩
    · intro ⟨s₁, j₁⟩ _ ⟨s₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨j, s⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hq
      refine ⟨⟨s, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hq.2.1, hq.2.2⟩
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have hgeom : ∑ s ∈ (Finset.range T₂).filter (fun s ↦ j < s), ρ ^ (s - 1 - j) ≤ 1 / (1 - ρ) := by
    calc ∑ s ∈ (Finset.range T₂).filter (fun s ↦ j < s), ρ ^ (s - 1 - j)
        ≤ ∑ k ∈ Finset.range T₂, ρ ^ k := by
          refine Finset.sum_le_sum_of_injOn (fun s ↦ s - 1 - j) ?_ ?_ (fun _ _ ↦ le_rfl)
            (fun k _ _ ↦ pow_nonneg hρ0 k)
          · intro s₁ hs₁ s₂ hs₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
            dsimp only at heq
            omega
          · intro s hs
            rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
            rw [Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_range]
            omega
      _ ≤ 1 / (1 - ρ) := by
          rw [geom_sum_eq (ne_of_lt hρ1), ← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 T₂]) h1ρ.le
  exact mul_le_mul_of_nonneg_right hgeom (ha j)

/-- Euclidean norm bound $\le \sqrt{m}$ for a $\{-1, +1\}^m$ Rademacher vector. -/
lemma rademacher_vec_norm_le {m : ℕ} {u : Fin m → ℝ}
    (hu : ∀ j : Fin m, u j ∈ ({-1, 1} : Set ℝ)) :
    euclideanVecNorm u ≤ Real.sqrt m := by
  have hsq : euclideanVecNorm u ^ 2 ≤ (Real.sqrt m) ^ 2 := by
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ j : Fin m, ‖u j‖ ^ 2
        ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := hu j
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          rcases hj with h1 | h1 <;> simp [h1]
      _ = (m : ℝ) := by simp
  exact (sq_le_sq₀ (euclideanVecNorm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Cumulative Stage-2 control warmup bound between the global benchmark policy $u^*$ and its
Stage-2 restarted counterpart. -/
lemma sum_stage2_control_shift_diff_le {n m L : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D : ℝ}
    (hA : ExpStable A 1 ρ) (hw : IsBoundedDisturbance w ε)
    {M : Fin L → Matrix (Fin m) (Fin n) ℝ} (hD : 0 ≤ D) (hM : ∀ i : Fin L, ‖M i‖ ≤ D)
    (T_s T₂ : ℕ) :
    ∑ s ∈ Finset.range T₂,
      euclideanVecNorm
        (adacPolicyControl M (accDisturbance A w) (T_s + s) -
          adacPolicyControl M (accDisturbance A (fun k ↦ w (T_s + k))) s) ≤
      (L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hρnn : 0 ≤ ρ := hA.rho_pos.le
  have hε := hw.1
  let wAcc := accDisturbance A w
  let wAccShift := accDisturbance A (fun k ↦ w (T_s + k))
  have hterm : ∀ s ∈ Finset.range T₂,
      euclideanVecNorm (adacPolicyControl M wAcc (T_s + s) - adacPolicyControl M wAccShift s) ≤
        ∑ i : Fin L,
          ((if s < i.1 + 1 then D * (ε / (1 - ρ)) else 0) +
            (if i.1 + 1 ≤ s then D * (ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ))) else 0)) := by
    intro s _
    have hdiff : adacPolicyControl M wAcc (T_s + s) - adacPolicyControl M wAccShift s =
        ∑ i : Fin L, M i *ᵥ (histVec wAcc (T_s + s) (i.1 + 1) - histVec wAccShift s (i.1 + 1)) := by
      simp only [adacPolicyControl_def, ← Finset.sum_sub_distrib, Matrix.mulVec_sub]
    rw [hdiff]
    refine (euclideanVecNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (euclideanVecNorm_mulVec_le _ _).trans ?_
    have hhistLe : euclideanVecNorm
        (histVec wAcc (T_s + s) (i.1 + 1) - histVec wAccShift s (i.1 + 1)) ≤
        (if s < i.1 + 1 then ε / (1 - ρ) else 0) +
          (if i.1 + 1 ≤ s then ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ)) else 0) := by
      by_cases hsi : i.1 + 1 ≤ s
      · have hnot : ¬ (s < i.1 + 1) := by omega
        simp only [hnot, hsi, ite_false, ite_true, zero_add]
        rw [histVec_of_le _ (by omega : i.1 + 1 ≤ T_s + s), histVec_of_le _ hsi,
          show T_s + s - (i.1 + 1) = T_s + (s - (i.1 + 1)) by omega]
        refine (accDisturbance_shift_sub_norm_le hA hw T_s (s - (i.1 + 1))).trans ?_
        have hpow : ρ ^ (s - (i.1 + 1) + 1) ≤ ρ ^ (s - (i.1 + 1)) := by
          rw [pow_succ']
          nlinarith [pow_nonneg hA.rho_pos.le (s - (i.1 + 1)), hA.rho_lt_one]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      · have hlt : s < i.1 + 1 := by omega
        simp only [hlt, hsi, ite_true, ite_false, add_zero]
        rw [histVec_of_lt _ hlt, sub_zero]
        by_cases htsi : i.1 + 1 ≤ T_s + s
        · rw [histVec_of_le _ htsi]; exact euclideanVecNorm_accDisturbance_le hA hw _
        · rw [histVec_of_lt _ (Nat.not_le.mp htsi), euclideanVecNorm_zero]; positivity
    calc ‖M i‖ * euclideanVecNorm
          (histVec wAcc (T_s + s) (i.1 + 1) - histVec wAccShift s (i.1 + 1))
        ≤ D * ((if s < i.1 + 1 then ε / (1 - ρ) else 0) +
            (if i.1 + 1 ≤ s then ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ)) else 0)) :=
          mul_le_mul (hM i) hhistLe (euclideanVecNorm_nonneg _) hD
      _ = (if s < i.1 + 1 then D * (ε / (1 - ρ)) else 0) +
            (if i.1 + 1 ≤ s then D * (ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ))) else 0) := by
          split_ifs <;> ring
  calc _ ≤ ∑ s ∈ Finset.range T₂, ∑ i : Fin L,
          ((if s < i.1 + 1 then D * (ε / (1 - ρ)) else 0) +
            (if i.1 + 1 ≤ s then D * (ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ))) else 0)) :=
        Finset.sum_le_sum hterm
    _ = ∑ i : Fin L,
          ((∑ s ∈ Finset.range T₂, if s < i.1 + 1 then D * (ε / (1 - ρ)) else 0) +
            (∑ s ∈ Finset.range T₂,
              if i.1 + 1 ≤ s then D * (ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ))) else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    _ ≤ ∑ _i : Fin L, ((L : ℝ) * (D * (ε / (1 - ρ))) + D * (ε / (1 - ρ) ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
        · have hsub : (Finset.range T₂).filter (fun s ↦ s < i.1 + 1) ⊆ Finset.range L := by
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
            omega
          calc (∑ s ∈ Finset.range T₂, if s < i.1 + 1 then D * (ε / (1 - ρ)) else 0)
              = ∑ _s ∈ (Finset.range T₂).filter (fun s ↦ s < i.1 + 1),
                  D * (ε / (1 - ρ)) := by rw [← Finset.sum_filter]
            _ ≤ ∑ _s ∈ Finset.range L, D * (ε / (1 - ρ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ = (L : ℝ) * (D * (ε / (1 - ρ))) := by simp
        · calc (∑ s ∈ Finset.range T₂,
                  if i.1 + 1 ≤ s then D * (ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ))) else 0)
              = ∑ s ∈ (Finset.range T₂).filter (fun s ↦ i.1 + 1 ≤ s),
                  D * (ρ ^ (s - (i.1 + 1)) * (ε / (1 - ρ))) := by rw [← Finset.sum_filter]
            _ ≤ ∑ k ∈ Finset.range T₂, D * (ρ ^ k * (ε / (1 - ρ))) := by
                refine Finset.sum_le_sum_of_injOn (fun s ↦ s - (i.1 + 1)) ?_ ?_
                  (fun _ _ ↦ le_rfl) (fun k _ _ ↦ by positivity)
                · intro s₁ hs₁ s₂ hs₂ heq
                  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
                  dsimp only at heq
                  omega
                · intro s hs
                  rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
                  rw [Finset.mem_filter, Finset.mem_range] at hx
                  rw [Finset.mem_range]
                  omega
            _ = (∑ k ∈ Finset.range T₂, ρ ^ k) * (D * (ε / (1 - ρ))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ ≤ (1 / (1 - ρ)) * (D * (ε / (1 - ρ))) :=
                mul_le_mul_of_nonneg_right
                  (geom_sum_range_le hA.rho_pos.le hA.rho_lt_one T₂) (by positivity)
            _ = D * (ε / (1 - ρ) ^ 2) := by field_simp [h1ρ.ne']
    _ = (L : ℝ) ^ 2 * D * ε / (1 - ρ) + (L : ℝ) * D * ε / (1 - ρ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end TrajectoryShiftHelpers

end Papers.arxiv_2308_08138
