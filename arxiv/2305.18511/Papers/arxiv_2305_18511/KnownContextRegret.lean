module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.KnownContextBandit
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contextual Bandits with Budgeted Information Reveal: Regret Bounds under Known Context Law

This module formalizes the bandit learning loss decomposition, the repaired finite-horizon
bandit learning loss bound (`thm:bandit_learning`, Proposition 2), the sublinear threshold
rate corollary (`remark:regret`, Remark D.1), and the repaired global regret bound
(`thm:mainresult`, Theorem 1) for Algorithm 2 (`alg:learning-reward`) under known context
distributions, all under standard Lean axioms.

## Main declarations
- `alg3OptPart`, `alg3LearnPart`, `alg3BanditLoss`, `alg3CovariateMismatch`, `alg3GoodEvent`:
  bandit learning loss, optimization/learning split, covariate mismatch term, and high-probability
  ellipsoid concentration event.
- `alg3BanditLoss_eq_opt_add_learn`, `alg3BanditLoss_eq_argmax`, `alg3_good_event_compl_le`:
  exact algebraic decomposition, argmax equivalence, and complement probability bound.
- `alg3_learn_part_integral_le`, `alg3_opt_part_le_on_good_event`,
  `alg3_bandit_learning_loss_le`, `alg3_bandit_learning_loss_sqrt_le`: repaired Proposition 2
  and Remark D.1 learning-loss bounds.
- `alg3Value`, `alg3AuxValue`, `alg2AuxValue`, `alg3Regret`,
  `alg3_aux_value_sub_alg3_value`, `alg3_regret_le`, `alg3_regret_sqrt_le`: value functions,
  bridging decomposition, and repaired Theorem 1 regret bounds.

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
- Section 4 (`UCB.tex`): Algorithm 2 (`alg:learning-reward`), Proposition 2
  (`thm:bandit_learning`), and Theorem 1 (`thm:mainresult`).
- Appendix D (`proofs.tex`): Proposition D.2 (`prop:concentration`) and Remark D.1
  (`remark:regret`).

## Formalization Notes
- The bound on `alg3OptPart` explicitly tracks `2 * alg3Gamma * alg3CovariateMismatch` arising
  when replacing `barPhi (tildeA_t)` by realized covariates `phi (S_t, hatA_t)` in `alg3TildeV`,
  and avoids dropping a `√2` factor by merging `O_t` and `1 - O_t` on `alg3FullCovariates`.
- In `alg3_regret_le`, the competitive ratio parameter is `α = η_{min}^+ (1 - 1 / (1 + 1/B)^B)`
  (repairing the inverted expression in `UCB.tex`) and the discrepancy `alg2AuxValue -
  alg3AuxValue` between the oracle Algorithm 1 and realized Algorithm 2 trajectories is retained.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

section BanditLearningLossDefs

variable {Ω : Type*} {K A d : ℕ} [NeZero A] (M : LinearContextualBandit K A d)
  (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)

/-- Optimization component of the bandit learning loss incurred by Algorithm 2's UCB choices
`(tildeA'_t, tildeA_t)` relative to `(u^*_{S_t}, v^*)`. -/
noncomputable def alg3OptPart (ω : Ω) : ℝ :=
  ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
      (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
    ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
      (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)

theorem alg3OptPart_def (ω : Ω) :
    alg3OptPart M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) := by rfl

/-- Learning-constraint discrepancy component of the bandit learning loss between the revealer's
action `tildeA_t` and the recommender's action `hatA_t` when `O_t = 0`. -/
noncomputable def alg3LearnPart (ω : Ω) : ℝ :=
  ∑ t : Fin T, inner ℝ M.thetaStar (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
    M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) * (1 - O t.1 ω)

theorem alg3LearnPart_def (ω : Ω) :
    alg3LearnPart M T B W δ beta0 S O η ω =
      ∑ t : Fin T, inner ℝ M.thetaStar (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
        M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) * (1 - O t.1 ω) := by rfl

/-- Total pathwise bandit learning loss `BLL_T` of Algorithm 2. -/
noncomputable def alg3BanditLoss (ω : Ω) : ℝ :=
  ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
      (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
    ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
      (M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)

theorem alg3BanditLoss_def (ω : Ω) :
    alg3BanditLoss M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) := by rfl

/-- Exact decomposition `alg3BanditLoss = alg3OptPart + alg3LearnPart`. -/
theorem alg3BanditLoss_eq_opt_add_learn (ω : Ω) :
    alg3BanditLoss M T B W δ beta0 S O η ω =
      alg3OptPart M T B W δ beta0 S O η ω + alg3LearnPart M T B W δ beta0 S O η ω := by
  rw [alg3BanditLoss_def, alg3OptPart_def, alg3LearnPart_def, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_sub_right]
  ring

/-- Equality between `alg3BanditLoss` and the inner-product gap against any optimal action
selectors `AStar` achieving `u^*_{S_t}` and `aStar` achieving `v^*`. -/
theorem alg3BanditLoss_eq_argmax (ω : Ω) (AStar : Fin T → Fin A) (aStar : Fin A)
    (hAStar : ∀ t : Fin T, inner ℝ M.thetaStar (M.phi (S t.1 ω) (AStar t)) = M.uStar (S t.1 ω))
    (haStar : inner ℝ M.thetaStar (M.barPhi aStar) = M.vStar) :
    alg3BanditLoss M T B W δ beta0 S O η ω =
      ∑ t : Fin T, inner ℝ (M.phi (S t.1 ω) (AStar t) - M.phi (S t.1 ω)
          (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1) M.thetaStar * O t.1 ω +
        ∑ t : Fin T, inner ℝ (M.barPhi aStar - M.barPhi
          (alg3HatPair M B W δ beta0 S O η t.1 ω).1) M.thetaStar * (1 - O t.1 ω) := by
  rw [alg3BanditLoss_def]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hAStar t, inner_sub_left, real_inner_comm M.thetaStar, real_inner_comm M.thetaStar]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← haStar, inner_sub_left, real_inner_comm M.thetaStar, real_inner_comm M.thetaStar]

/-- Truncated elliptical covariate-mismatch penalty between `barPhi (tildeA_t)` and the
realized covariate `phi (S_t, A_t)` on unrevealed rounds `O_t = 0`. -/
noncomputable def alg3CovariateMismatch (ω : Ω) : ℝ :=
  ∑ t : Fin T, (1 - O t.1 ω) * min 1 (Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
    (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
      M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)))

theorem alg3CovariateMismatch_def (ω : Ω) :
    alg3CovariateMismatch M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (1 - O t.1 ω) * min 1 (Matrix.quadNorm
        (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
        (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
          M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))) := by rfl

/-- High-probability event on which `θ_*` remains inside the revealer's confidence ellipsoid
for all rounds `n ≤ T`. -/
def alg3GoodEvent : Set Ω :=
  {ω | ∀ n ≤ T, Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
    (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω) ≤
    alg3TildeRadius M B W δ beta0 S O η n ω}

theorem alg3GoodEvent_def :
    alg3GoodEvent M T B W δ beta0 S O η =
      {ω | ∀ n ≤ T, Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω) ≤
        alg3TildeRadius M B W δ beta0 S O η n ω} := by rfl

@[simp]
theorem mem_alg3GoodEvent_iff {ω : Ω} :
    ω ∈ alg3GoodEvent M T B W δ beta0 S O η ↔
      ∀ n ≤ T, Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω) ≤
        alg3TildeRadius M B W δ beta0 S O η n ω := by rfl

/-- Complement probability bound `P((alg3GoodEvent)ᶜ) ≤ δ` from Proposition D.2
(`prop:concentration`). -/
theorem alg3_good_event_compl_le {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) :
    P.real (alg3GoodEvent M T B W δ beta0 S O η)ᶜ ≤ δ := by
  have hsub : (alg3GoodEvent M T B W δ beta0 S O η)ᶜ ⊆
      {ω | ∃ n, alg3TildeRadius M B W δ beta0 S O η n ω <
        Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
          (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_alg3GoodEvent_iff, not_forall, not_le] at hω
    obtain ⟨n, _, hn⟩ := hω
    exact ⟨n, hn⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (alg3_ridge_concentration h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas hη hW hδ
      hθ)

end BanditLearningLossDefs

section MeasurabilityHelpers

private theorem measurable_euclid_apply {d : ℕ} (i : Fin d) :
    Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private theorem measurable_det_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) :
    Measurable[m] (fun ω ↦ (A ω).det) := by
  rw [show (fun ω ↦ (A ω).det) = fun ω ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A ω (σ i) i from
    funext fun ω ↦ Matrix.det_apply' (A ω)]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private theorem measurable_matrix_inv_entry {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} (hV : Measurable[m] V) (i j : Fin d) :
    Measurable[m] (fun ω ↦ (V ω)⁻¹ i j) := by
  have hVe : ∀ r c : Fin d, Measurable[m] (fun ω ↦ V ω r c) := fun r c ↦
    (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ r c).comp hV
  have hadj : Measurable[m] (fun ω ↦ (V ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_det_of_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simpa [Matrix.updateRow_ne hr] using hVe r c
  rw [show (fun ω ↦ (V ω)⁻¹ i j) = fun ω ↦ (V ω).det⁻¹ * (V ω).adjugate i j from by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (measurable_det_of_entries hVe).inv.mul hadj

private theorem measurable_quadNorm {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable[m] V) (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (V ω) (w ω)) := by
  simp only [Matrix.quadNorm_def, Matrix.quadNormSq_def, dotProduct, Matrix.mulVec]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_euclid_apply i).comp hw).mul ?_).sqrt
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ i j).comp hV).mul
      ((measurable_euclid_apply j).comp hw)

private theorem measurable_quadNorm_inv {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable[m] V) (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (V ω)⁻¹ (w ω)) := by
  simp only [Matrix.quadNorm_def, Matrix.quadNormSq_def, dotProduct, Matrix.mulVec]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_euclid_apply i).comp hw).mul ?_).sqrt
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_matrix_inv_entry hV i j).mul ((measurable_euclid_apply j).comp hw)

private theorem measurable_of_fin {Ω α : Type*} {m : MeasurableSpace Ω} {N : ℕ}
    [MeasurableSpace α] {X : Ω → Fin N} (hX : Measurable[m] X)
    (f : Fin N → α) : Measurable[m] (fun ω ↦ f (X ω)) :=
  (Measurable.of_discrete (f := f)).comp hX

private theorem measurable_of_fin_pair {Ω α : Type*} {m : MeasurableSpace Ω} {K A : ℕ}
    [MeasurableSpace α] {X : Ω → Fin K} {Y : Ω → Fin A}
    (hX : Measurable[m] X) (hY : Measurable[m] Y) (f : Fin K → Fin A → α) :
    Measurable[m] (fun ω ↦ f (X ω) (Y ω)) :=
  (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ f p.1 p.2)).comp (hX.prodMk hY)

private theorem measurable_of_fin_triple {Ω α : Type*} {m : MeasurableSpace Ω} {K A B : ℕ}
    [MeasurableSpace α] {X : Ω → Fin K} {Y : Ω → Fin A}
    {Z : Ω → Fin B} (hX : Measurable[m] X) (hY : Measurable[m] Y) (hZ : Measurable[m] Z)
    (f : Fin K → Fin A → Fin B → α) :
    Measurable[m] (fun ω ↦ f (X ω) (Y ω) (Z ω)) :=
  (Measurable.of_discrete (f := fun p : Fin K × Fin A × Fin B ↦ f p.1 p.2.1 p.2.2)).comp
    (hX.prodMk (hY.prodMk hZ))

private theorem integrable_of_measurable_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private theorem measurable_comp_fin_pi {Ω ι α : Type*} [MeasurableSpace Ω] [Finite ι]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → ι → α} (hX : ∀ i, Measurable (fun ω ↦ X ω i)) (F : (ι → α) → ℝ) :
    Measurable (fun ω ↦ F (X ω)) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  have hsum : (fun ω ↦ F (X ω)) = fun ω ↦ ∑ z : ι → α, if X ω = z then F z else 0 := by
    ext ω; simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
  have hset : MeasurableSet {ω | X ω = z} := by
    rw [show {ω | X ω = z} = ⋂ i : ι, (fun ω ↦ X ω i) ⁻¹' {z i} by
      ext ω; simp [funext_iff]]
    exact MeasurableSet.iInter fun i ↦ (hX i) (measurableSet_singleton (z i))
  exact Measurable.ite hset measurable_const measurable_const

private theorem integrable_comp_fin_pi {Ω ι α : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] [Finite ι] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → ι → α} (hX : ∀ i, Measurable (fun ω ↦ X ω i)) (F : (ι → α) → ℝ) :
    Integrable (fun ω ↦ F (X ω)) P := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  exact integrable_of_measurable_bound (measurable_comp_fin_pi hX F) (∑ z : ι → α, |F z|)
    (fun ω ↦ Finset.single_le_sum (f := fun z ↦ |F z|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (X ω)))

private theorem abs_inner_barPhi_sub_le {K A d : ℕ} (M : LinearContextualBandit K A d)
    (a₁ a₂ : Fin A) :
    |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂)| ≤
      ∑ x : Fin A, ∑ y : Fin A, |inner ℝ M.thetaStar (M.barPhi x - M.barPhi y)| :=
  (Finset.single_le_sum (f := fun y ↦ |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi y)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a₂)).trans
    (Finset.single_le_sum
      (f := fun x ↦ ∑ y : Fin A, |inner ℝ M.thetaStar (M.barPhi x - M.barPhi y)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a₁))

private theorem learnDiff_le_sum {K A d : ℕ} (M : LinearContextualBandit K A d)
    (a₁ a₂ : Fin A) :
    M.learnDiff a₁ a₂ ≤ ∑ x : Fin A, ∑ y : Fin A, M.learnDiff x y :=
  (Finset.single_le_sum (f := fun y ↦ M.learnDiff a₁ y)
    (fun _ _ ↦ M.learnDiff_nonneg _ _) (Finset.mem_univ a₂)).trans
    (Finset.single_le_sum (f := fun x ↦ ∑ y : Fin A, M.learnDiff x y)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ M.learnDiff_nonneg _ _) (Finset.mem_univ a₁))

private theorem abs_one_sub_le_one_of_bin {x : ℝ} (hx : x = 0 ∨ x = 1) : |1 - x| ≤ 1 := by
  rcases hx with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem integrable_alg3BetaFinal_at {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) {B : ℝ} (hB : 0 < B) (W δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) (t : ℕ) :
    Integrable (alg3BetaFinal M B W δ beta0 S O η t) P := by
  have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t
  have hctx_le : ℱ_ctx t ≤ mΩ := (h_ctx_act t).trans (ℱ_act.le t)
  refine integrable_of_measurable_bound (hm.2.2.2.2.2.2.2.2.2.2.1.mono hctx_le le_rfl)
    (∑ x : Fin A, ∑ y : Fin A, M.learnDiff x y) fun ω ↦ ?_
  have hinv := alg3Prefix_pd_invariants M hB W δ hβ S O η t ω
  rw [abs_of_nonneg hinv.2.2.2.2.2.2.1]
  exact hinv.2.2.2.2.2.2.2.trans (learnDiff_le_sum M _ _)

private theorem alg3_sum_beta_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 1 < B) (W δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    {c : ℝ} (hc : 0 ≤ c)
    (hβ_bound : ∀ t : Fin T, ∀ ω,
      alg3BetaFinal M B W δ beta0 S O η t.1 ω ≤ c / (Real.sqrt ((t.1 : ℝ) + 1) * Real.log B)) :
    ∑ t : Fin T, ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P ≤
      2 * c * Real.sqrt T / Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  calc
    ∑ t : Fin T, ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P
      ≤ ∑ t : Fin T, c / (Real.sqrt ((t.1 : ℝ) + 1) * Real.log B) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hbeta_int := integrable_alg3BetaFinal_at h_pre_ctx h_ctx_act h_act_pre M hB0 W δ hβ
          P hS hO hη_meas t.1
        calc
          ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P
            ≤ ∫ _, c / (Real.sqrt ((t.1 : ℝ) + 1) * Real.log B) ∂P :=
              integral_mono hbeta_int (integrable_const _) (hβ_bound t)
          _ = c / (Real.sqrt ((t.1 : ℝ) + 1) * Real.log B) := by simp
    _ ≤ 2 * c * Real.sqrt T / Real.log B := sum_beta_sqrt_le T hc hB

end MeasurabilityHelpers

section RepairedProp3

private theorem min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
  · rw [min_eq_right ha1, min_eq_right hb1]; exact min_le_right 1 (a + b)
  · rw [min_eq_left hb1]
    exact (min_le_left 1 (a + b)).trans (le_add_of_nonneg_left (le_min zero_le_one ha))
  · rw [min_eq_left ha1]
    exact (min_le_left 1 (a + b)).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  · rw [min_eq_left ha1, min_eq_left hb1]; linarith [min_le_left 1 (a + b)]

private theorem min_one_mul_le {γ x : ℝ} (hγ : 1 ≤ γ) :
    min 1 (2 * γ * x) ≤ 2 * γ * min 1 x := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_right hx]; exact min_le_right 1 _
  · rw [min_eq_left hx, mul_one]; exact (min_le_left 1 _).trans (by linarith)

/-- Expectation bound on the learning-constraint discrepancy `alg3LearnPart` via conditional
expectation given `ℱ_ctx t` and Algorithm 2's adaptive threshold `alg3BetaFinal`. -/
theorem alg3_learn_part_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (W δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg3RevealProb M B W δ beta0 S O η t)
    (hθ : ‖M.thetaStar‖ ≤ W) :
    ∫ ω, alg3LearnPart M T B W δ beta0 S O η ω ∂P ≤
      W * ∑ t : Fin T, ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P := by
  have hW_nn : 0 ≤ W := (norm_nonneg M.thetaStar).trans hθ
  let g : Fin T → Ω → ℝ := fun t ω ↦ inner ℝ M.thetaStar
    (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
      M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1)
  have hg_ctx : ∀ t : Fin T, Measurable[ℱ_ctx t.1] (g t) := fun t ↦ by
    have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
    exact measurable_of_fin_pair (hm.2.2.2.1.mono (h_pre_ctx t.1) le_rfl)
      (hm.2.2.2.2.2.1.mono (h_pre_ctx t.1) le_rfl)
      (fun a₁ a₂ ↦ inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂))
  have hprod_int : ∀ t : Fin T, Integrable (fun ω ↦ g t ω * (1 - O t.1 ω)) P := fun t ↦ by
    have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    have hO_meas : Measurable (O t.1) := (hO t.1).mono (ℱ_act.le t.1) le_rfl
    refine integrable_of_measurable_bound
      (((hg_ctx t).mono hctx_le le_rfl).mul ((measurable_const (a := (1 : ℝ))).sub hO_meas))
      (∑ x : Fin A, ∑ y : Fin A, |inner ℝ M.thetaStar (M.barPhi x - M.barPhi y)|) fun ω ↦ ?_
    rw [abs_mul]
    calc
      |g t ω| * |1 - O t.1 ω| ≤ |g t ω| * 1 :=
          mul_le_mul_of_nonneg_left (abs_one_sub_le_one_of_bin (hO_bin t.1 ω)) (abs_nonneg _)
      _ ≤ (∑ x : Fin A, ∑ y : Fin A,
            |inner ℝ M.thetaStar (M.barPhi x - M.barPhi y)|) * 1 :=
          mul_le_mul_of_nonneg_right (abs_inner_barPhi_sub_le M _ _) zero_le_one
      _ = ∑ x : Fin A, ∑ y : Fin A, |inner ℝ M.thetaStar (M.barPhi x - M.barPhi y)| := mul_one _
  have hterm_le : ∀ t : Fin T, ∫ ω, g t ω * (1 - O t.1 ω) ∂P ≤
      W * ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P := fun t ↦ by
    have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    have hO_meas : Measurable (O t.1) := (hO t.1).mono (ℱ_act.le t.1) le_rfl
    have hO_int : Integrable (O t.1) P := integrable_of_measurable_bound hO_meas 1 fun ω ↦ by
      rcases hO_bin t.1 ω with h0 | h1
      · simp [h0]
      · simp [h1]
    have h1mO_int : Integrable (fun ω ↦ 1 - O t.1 ω) P := (integrable_const 1).sub hO_int
    have hbeta_int := integrable_alg3BetaFinal_at h_pre_ctx h_ctx_act h_act_pre M hB W δ hβ
      P hS hO hη_meas t.1
    have hce_1mO : P[fun ω ↦ 1 - O t.1 ω | ℱ_ctx t.1] =ᵐ[P]
        fun ω ↦ 1 - alg3RevealProb M B W δ beta0 S O η t.1 ω := by
      filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hO_int (ℱ_ctx t.1),
        hO_cond t.1] with ω hsub hOeq
      have hc : (P[fun _ : Ω ↦ (1 : ℝ) | ℱ_ctx t.1]) ω = 1 := by
        rw [condExp_const hctx_le (1 : ℝ)]
      rw [Pi.sub_apply, hc] at hsub
      exact hsub.trans (by rw [hOeq])
    have hce_prod : P[fun ω ↦ g t ω * (1 - O t.1 ω) | ℱ_ctx t.1] =ᵐ[P]
        fun ω ↦ g t ω * (1 - alg3RevealProb M B W δ beta0 S O η t.1 ω) := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (hg_ctx t).stronglyMeasurable
        (hprod_int t) h1mO_int
      filter_upwards [hpull, hce_1mO] with ω hp hc
      exact hp.trans (by rw [Pi.mul_apply, hc])
    have hpw : ∀ ω, g t ω * (1 - alg3RevealProb M B W δ beta0 S O η t.1 ω) ≤
        W * alg3BetaFinal M B W δ beta0 S O η t.1 ω := fun ω ↦ by
      have hinv := alg3Prefix_pd_invariants M hB W δ hβ S O η t.1 ω
      have h1mo : 0 ≤ 1 - alg3RevealProb M B W δ beta0 S O η t.1 ω :=
        sub_nonneg.mpr hinv.2.2.2.2.1
      have hg_le : g t ω ≤ W * M.learnDiff (alg3TildePair M B W δ beta0 S O η t.1 ω).1
          (alg3HatPair M B W δ beta0 S O η t.1 ω).1 := by
        rw [M.learnDiff_eq_norm]
        calc
          g t ω ≤ |g t ω| := le_abs_self _
          _ ≤ ‖M.thetaStar‖ * ‖M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
                M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1‖ := abs_real_inner_le_norm _ _
          _ ≤ W * ‖M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
                M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1‖ :=
              mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
      calc
        g t ω * (1 - alg3RevealProb M B W δ beta0 S O η t.1 ω)
          ≤ (W * M.learnDiff (alg3TildePair M B W δ beta0 S O η t.1 ω).1
              (alg3HatPair M B W δ beta0 S O η t.1 ω).1) *
              (1 - alg3RevealProb M B W δ beta0 S O η t.1 ω) :=
            mul_le_mul_of_nonneg_right hg_le h1mo
        _ = W * (M.learnDiff (alg3TildePair M B W δ beta0 S O η t.1 ω).1
              (alg3HatPair M B W δ beta0 S O η t.1 ω).1 *
              (1 - alg3RevealProb M B W δ beta0 S O η t.1 ω)) := by ring
        _ ≤ W * alg3BetaFinal M B W δ beta0 S O η t.1 ω :=
            mul_le_mul_of_nonneg_left hinv.2.2.2.2.2.1 hW_nn
    calc
      ∫ ω, g t ω * (1 - O t.1 ω) ∂P
        = ∫ ω, (P[fun ω ↦ g t ω * (1 - O t.1 ω) | ℱ_ctx t.1]) ω ∂P :=
          (integral_condExp hctx_le).symm
      _ ≤ ∫ ω, W * alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P :=
          integral_mono_ae integrable_condExp (hbeta_int.const_mul W)
            (hce_prod.mono fun ω hω ↦ hω ▸ hpw ω)
      _ = W * ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P := integral_const_mul W _
  calc
    ∫ ω, alg3LearnPart M T B W δ beta0 S O η ω ∂P
      = ∫ ω, ∑ t : Fin T, g t ω * (1 - O t.1 ω) ∂P := by
        rw [show alg3LearnPart M T B W δ beta0 S O η =
          fun ω ↦ ∑ t : Fin T, g t ω * (1 - O t.1 ω) from
            funext fun ω ↦ alg3LearnPart_def M T B W δ beta0 S O η ω]
    _ = ∑ t : Fin T, ∫ ω, g t ω * (1 - O t.1 ω) ∂P :=
        integral_finsetSum _ fun t _ ↦ hprod_int t
    _ ≤ ∑ t : Fin T, W * ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P :=
        Finset.sum_le_sum fun t _ ↦ hterm_le t
    _ = W * ∑ t : Fin T, ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P :=
        (Finset.mul_sum _ _ _).symm

/-- Pathwise bound on `alg3OptPart` on the high-probability good concentration event
`alg3GoodEvent`, retaining `2 * alg3Gamma * alg3CovariateMismatch` and merging `O_t` and `1 - O_t`
on `alg3FullCovariates` without dropping `√2`. -/
theorem alg3_opt_part_le_on_good_event {Ω : Type*} {K A d : ℕ} [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W L δ : ℝ) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) {ω : Ω}
    (hgood : ω ∈ alg3GoodEvent M T B W δ beta0 S O η)
    (hW : 0 < W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1) :
    alg3OptPart M T B W δ beta0 S O η ω ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω := by
  set γ := alg3Gamma d T W L δ
  have hγ1 : 1 ≤ γ := one_le_alg3Gamma d T W L δ
  have hγ_nn : 0 ≤ γ := zero_le_one.trans hγ1
  have hterm : ∀ t : Fin T,
      (M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω)
          (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) ≤
      2 * γ * min 1 (Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
        (alg3FullCovariates M B W δ beta0 S O η t.1 ω)) +
      2 * γ * ((1 - O t.1 ω) * min 1 (Matrix.quadNorm
        (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
        (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
          M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)))) := fun t ↦ by
    set V := alg3TildeV M B W δ beta0 S O η t.1 ω
    set thetaBar := alg3TildeThetaBar M B W δ beta0 S O η t.1 ω
    set r := alg3TildeRadius M B W δ beta0 S O η t.1 ω
    have hV : V.PosDef := posDef_alg3TildeV M hW beta0 S O η t.1 ω
    have hr1 : 1 ≤ r := by
      rw [show r = alg3Radius d (1 / W ^ 2) δ V from
        alg3TildeRadius_def M B W δ beta0 S O η t.1 ω]
      exact one_le_alg3Radius d (1 / W ^ 2) δ V
    have hr_nn : 0 ≤ r := zero_le_one.trans hr1
    have hrγ : r ≤ γ := alg3TildeRadius_le_alg3Gamma M t.isLt.le B hW hφ beta0 S O η ω
    have hgood' := hgood
    rw [mem_alg3GoodEvent_iff] at hgood'
    have hθ_mem : M.thetaStar ∈ ellipsoid V thetaBar r :=
      (mem_ellipsoid_iff).mpr (hgood' t.1 t.isLt.le)
    rcases hO_bin t.1 ω with hO0 | hO1
    · simp only [hO0, mul_zero, sub_zero, mul_one, zero_add]
      obtain ⟨aStar, haStar⟩ := M.exists_action_eq_vStar
      set tildeP := alg3TildePair M B W δ beta0 S O η t.1 ω
      have htildeP_eq : tildeP = ucbBestPair V thetaBar r M.barPhi :=
        alg3TildePair_def M B W δ beta0 S O η t.1 ω
      have htilde_mem : tildeP.2 ∈ ellipsoid V thetaBar r := by
        rw [htildeP_eq]; exact ucbBestPair_mem hV thetaBar hr_nn M.barPhi
      have hucb : M.vStar ≤ inner ℝ (M.barPhi tildeP.1) tildeP.2 := by
        rw [← haStar, real_inner_comm, htildeP_eq]
        exact ucbBestPair_isMax hV thetaBar r M.barPhi aStar hθ_mem
      have hgap_le_cs : M.vStar - inner ℝ M.thetaStar (M.barPhi tildeP.1) ≤
          2 * γ * Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1) := by
        have h1 : M.vStar - inner ℝ M.thetaStar (M.barPhi tildeP.1) ≤
            inner ℝ (tildeP.2 - M.thetaStar) (M.barPhi tildeP.1) := by
          rw [inner_sub_left]
          linarith [hucb, real_inner_comm tildeP.2 (M.barPhi tildeP.1)]
        have hcs := (le_abs_self _).trans (Matrix.inner_le_quadNorm_mul_quadNorm_inv hV
          (tildeP.2 - M.thetaStar) (M.barPhi tildeP.1))
        have hdiam : Matrix.quadNorm V (tildeP.2 - M.thetaStar) ≤ 2 * γ := by
          rw [show tildeP.2 - M.thetaStar = (tildeP.2 - thetaBar) - (M.thetaStar - thetaBar) from
            by abel]
          have htri := Matrix.quadNorm_sub_le_of_posDef hV (tildeP.2 - thetaBar)
            (M.thetaStar - thetaBar)
          linarith [mem_ellipsoid_iff.mp htilde_mem, mem_ellipsoid_iff.mp hθ_mem]
        calc
          M.vStar - inner ℝ M.thetaStar (M.barPhi tildeP.1)
            ≤ Matrix.quadNorm V (tildeP.2 - M.thetaStar) *
                Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1) := h1.trans hcs
          _ ≤ (2 * γ) * Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1) :=
              mul_le_mul_of_nonneg_right hdiam (Matrix.quadNorm_nonneg _ _)
      have hgap_le_one : M.vStar - inner ℝ M.thetaStar (M.barPhi tildeP.1) ≤ 1 := by
        have hv := M.vStar_mem_Icc_of_unit_rewards hReward
        have hb := M.inner_thetaStar_barPhi_mem_Icc hReward tildeP.1
        linarith [hv.2, hb.1]
      have hgap_min : M.vStar - inner ℝ M.thetaStar (M.barPhi tildeP.1) ≤
          2 * γ * min 1 (Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1)) :=
        (le_min hgap_le_one hgap_le_cs).trans (min_one_mul_le hγ1)
      have htri_bar : Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1) ≤
          Matrix.quadNorm V⁻¹ (alg3FullCovariates M B W δ beta0 S O η t.1 ω) +
          Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1 -
            M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)) := by
        rw [alg3FullCovariates_def]
        have hadd := Matrix.quadNorm_add_le_of_posDef hV.inv
          (M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))
          (M.barPhi tildeP.1 - M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))
        simpa [add_sub_cancel] using hadd
      have hmin_bar : min 1 (Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1)) ≤
          min 1 (Matrix.quadNorm V⁻¹ (alg3FullCovariates M B W δ beta0 S O η t.1 ω)) +
          min 1 (Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1 -
            M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))) :=
        (min_le_min_left 1 htri_bar).trans
          (min_one_add_le (Matrix.quadNorm_nonneg _ _) (Matrix.quadNorm_nonneg _ _))
      calc
        M.vStar - inner ℝ M.thetaStar (M.barPhi tildeP.1)
          ≤ 2 * γ * min 1 (Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1)) := hgap_min
        _ ≤ 2 * γ * (min 1 (Matrix.quadNorm V⁻¹ (alg3FullCovariates M B W δ beta0 S O η t.1 ω)) +
              min 1 (Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1 -
                M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)))) :=
            mul_le_mul_of_nonneg_left hmin_bar (by linarith)
        _ = 2 * γ * min 1 (Matrix.quadNorm V⁻¹ (alg3FullCovariates M B W δ beta0 S O η t.1 ω)) +
              2 * γ * (1 * min 1 (Matrix.quadNorm V⁻¹ (M.barPhi tildeP.1 -
                M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)))) := by ring
    · simp only [hO1, mul_one, sub_self, zero_mul, mul_zero, add_zero]
      obtain ⟨aStar, haStar⟩ := M.exists_action_eq_uStar (S t.1 ω)
      set tildePP := alg3TildePrimePair M B W δ beta0 S O η t.1 ω
      have htildePP_eq : tildePP = ucbBestPair V thetaBar r (M.phi (S t.1 ω)) :=
        alg3TildePrimePair_def M B W δ beta0 S O η t.1 ω
      have htilde_mem : tildePP.2 ∈ ellipsoid V thetaBar r := by
        rw [htildePP_eq]; exact ucbBestPair_mem hV thetaBar hr_nn (M.phi (S t.1 ω))
      have hucb : M.uStar (S t.1 ω) ≤ inner ℝ (M.phi (S t.1 ω) tildePP.1) tildePP.2 := by
        rw [← haStar, real_inner_comm, htildePP_eq]
        exact ucbBestPair_isMax hV thetaBar r (M.phi (S t.1 ω)) aStar hθ_mem
      have hgap_le_cs : M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) tildePP.1) ≤
          2 * γ * Matrix.quadNorm V⁻¹ (M.phi (S t.1 ω) tildePP.1) := by
        have h1 : M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) tildePP.1) ≤
            inner ℝ (tildePP.2 - M.thetaStar) (M.phi (S t.1 ω) tildePP.1) := by
          rw [inner_sub_left]
          linarith [hucb, real_inner_comm tildePP.2 (M.phi (S t.1 ω) tildePP.1)]
        have hcs := (le_abs_self _).trans (Matrix.inner_le_quadNorm_mul_quadNorm_inv hV
          (tildePP.2 - M.thetaStar) (M.phi (S t.1 ω) tildePP.1))
        have hdiam : Matrix.quadNorm V (tildePP.2 - M.thetaStar) ≤ 2 * γ := by
          rw [show tildePP.2 - M.thetaStar =
              (tildePP.2 - thetaBar) - (M.thetaStar - thetaBar) from by abel]
          have htri := Matrix.quadNorm_sub_le_of_posDef hV (tildePP.2 - thetaBar)
            (M.thetaStar - thetaBar)
          linarith [mem_ellipsoid_iff.mp htilde_mem, mem_ellipsoid_iff.mp hθ_mem]
        calc
          M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) tildePP.1)
            ≤ Matrix.quadNorm V (tildePP.2 - M.thetaStar) *
                Matrix.quadNorm V⁻¹ (M.phi (S t.1 ω) tildePP.1) := h1.trans hcs
          _ ≤ (2 * γ) * Matrix.quadNorm V⁻¹ (M.phi (S t.1 ω) tildePP.1) :=
              mul_le_mul_of_nonneg_right hdiam (Matrix.quadNorm_nonneg _ _)
      have hgap_le_one :
          M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω) tildePP.1) ≤ 1 := by
        have hu := M.uStar_mem_Icc_of_unit_rewards hReward (S t.1 ω)
        have hp := hReward (S t.1 ω) tildePP.1
        linarith [hu.2, hp.1]
      have hcov_eq :
          alg3FullCovariates M B W δ beta0 S O η t.1 ω = M.phi (S t.1 ω) tildePP.1 := by
        simp [alg3FullCovariates_def, alg3Action_def, hO1, tildePP]
      rw [hcov_eq]
      exact (le_min hgap_le_one hgap_le_cs).trans (min_one_mul_le hγ1)
  have hsum_full :
      ∑ t : Fin T, min 1 (Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
          (alg3FullCovariates M B W δ beta0 S O η t.1 ω)) ≤
        Real.sqrt (2 * T * ((d : ℝ) * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d))) := by
    let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω
    have hlam : 0 < 1 / W ^ 2 := by positivity
    have hx_norm : ∀ k < T, ‖x k‖ ≤ L := fun k _ ↦ by
      dsimp only [x]; rw [alg3FullCovariates_def]; exact hφ _ _
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
    have hdet := Matrix.log_det_ridgeDesign_div_pow_le_of_norm_le hlam x T hx_norm
    simp only [Fintype.card_fin] at hdet
    have hW_ne : W ≠ 0 := hW.ne'
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [show (T : ℝ) * L ^ 2 / (1 / W ^ 2 * (d : ℝ)) =
      ((d : ℝ) + T * W ^ 2 * L ^ 2) / d - 1 by field_simp; ring] at hdet
    have hdet' : Real.log ((Matrix.ridgeDesign (1 / W ^ 2) x T).det / (1 / W ^ 2) ^ d) ≤
        (d : ℝ) * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d) := by
      simpa [add_sub_cancel] using hdet
    calc
      ∑ t : Fin T, min 1 (Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹ (x t.1))
        = ∑ k ∈ Finset.range T, min 1 (Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2) x k)⁻¹
            (x k)) := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦
            min 1 (Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η k ω)⁻¹ (x k)))]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [alg3TildeV_eq_full]
      _ ≤ Real.sqrt (2 * T *
            Real.log ((Matrix.ridgeDesign (1 / W ^ 2) x T).det / (1 / W ^ 2) ^ d)) := by
          simpa only [Fintype.card_fin] using Matrix.sum_min_one_quadNorm_inv_le hlam x T
      _ ≤ Real.sqrt (2 * T * ((d : ℝ) * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdet' (by positivity))
  have hsqrt_eq : 2 * γ * Real.sqrt
      (2 * T * ((d : ℝ) * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d))) =
      Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * γ), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  calc
    alg3OptPart M T B W δ beta0 S O η ω
      = ∑ t : Fin T, ((M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω)
            (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
          (M.vStar - inner ℝ M.thetaStar
            (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)) := by
        rw [alg3OptPart_def, Finset.sum_add_distrib]
    _ ≤ ∑ t : Fin T, (2 * γ * min 1 (Matrix.quadNorm
            (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
            (alg3FullCovariates M B W δ beta0 S O η t.1 ω)) +
          2 * γ * ((1 - O t.1 ω) * min 1 (Matrix.quadNorm
            (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
            (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
              M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))))) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = 2 * γ * (∑ t : Fin T, min 1 (Matrix.quadNorm
            (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
            (alg3FullCovariates M B W δ beta0 S O η t.1 ω))) +
          2 * γ * alg3CovariateMismatch M T B W δ beta0 S O η ω := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, alg3CovariateMismatch_def]
    _ ≤ 2 * γ * Real.sqrt
            (2 * T * ((d : ℝ) * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d))) +
          2 * γ * alg3CovariateMismatch M T B W δ beta0 S O η ω := by
        gcongr
    _ = Real.sqrt (8 * T * d * γ ^ 2 * Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
          2 * γ * alg3CovariateMismatch M T B W δ beta0 S O η ω := by rw [hsqrt_eq]

private theorem measurable_alg3OptPart {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) :
    Measurable (alg3OptPart M T B W δ beta0 S O η) := by
  rw [show alg3OptPart M T B W δ beta0 S O η = fun ω ↦
      ∑ t : Fin T, (M.uStar (S t.1 ω) - inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
        ∑ t : Fin T, (M.vStar - inner ℝ M.thetaStar
          (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω) from
    funext (alg3OptPart_def M T B W δ beta0 S O η)]
  refine (Finset.measurable_sum Finset.univ fun t _ ↦ ?_).add
    (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
  · have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
    have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    have hS_m := (hS t.1).mono hctx_le le_rfl
    have htp_m := hm.2.2.2.2.2.2.2.1.mono hctx_le le_rfl
    have hO_m := (hO t.1).mono (ℱ_act.le t.1) le_rfl
    exact (measurable_of_fin_pair hS_m htp_m
      (fun k a ↦ M.uStar k - inner ℝ M.thetaStar (M.phi k a))).mul hO_m
  · have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
    have hpre_le : ℱ_pre t.1 ≤ mΩ :=
      (h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))
    have htP_m := hm.2.2.2.1.mono hpre_le le_rfl
    have hO_m := (hO t.1).mono (ℱ_act.le t.1) le_rfl
    exact (measurable_of_fin htP_m
      (fun a ↦ M.vStar - inner ℝ M.thetaStar (M.barPhi a))).mul
      ((measurable_const (a := (1 : ℝ))).sub hO_m)

private theorem measurable_alg3LearnPart {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) :
    Measurable (alg3LearnPart M T B W δ beta0 S O η) := by
  rw [show alg3LearnPart M T B W δ beta0 S O η = fun ω ↦
      ∑ t : Fin T, inner ℝ M.thetaStar (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
        M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) * (1 - O t.1 ω) from
    funext (alg3LearnPart_def M T B W δ beta0 S O η)]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
  have hpre_le : ℱ_pre t.1 ≤ mΩ := (h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))
  have hg_m := measurable_of_fin_pair (hm.2.2.2.1.mono hpre_le le_rfl)
    (hm.2.2.2.2.2.1.mono hpre_le le_rfl)
    (fun a₁ a₂ ↦ inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂))
  exact hg_m.mul ((measurable_const (a := (1 : ℝ))).sub ((hO t.1).mono (ℱ_act.le t.1) le_rfl))

private theorem measurable_alg3CovariateMismatch {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) :
    Measurable (alg3CovariateMismatch M T B W δ beta0 S O η) := by
  rw [show alg3CovariateMismatch M T B W δ beta0 S O η = fun ω ↦
      ∑ t : Fin T, (1 - O t.1 ω) * min 1 (Matrix.quadNorm
        (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
        (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
          M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))) from
    funext (alg3CovariateMismatch_def M T B W δ beta0 S O η)]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
  have hpre_le : ℱ_pre t.1 ≤ mΩ := (h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))
  have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
  have hV_m := hm.1.mono hpre_le le_rfl
  have hS_m := (hS t.1).mono hctx_le le_rfl
  have htP_m := hm.2.2.2.1.mono hpre_le le_rfl
  have hact_m := hm.2.2.2.2.2.2.2.2.2.2.2.1.mono (ℱ_act.le t.1) le_rfl
  have hO_m := (hO t.1).mono (ℱ_act.le t.1) le_rfl
  have hdiff_m : Measurable (fun ω ↦ M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
      M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)) :=
    measurable_of_fin_triple htP_m hS_m hact_m (fun a₁ k a₂ ↦ M.barPhi a₁ - M.phi k a₂)
  exact ((measurable_const (a := (1 : ℝ))).sub hO_m).mul
    ((measurable_const (a := (1 : ℝ))).min (measurable_quadNorm_inv hV_m hdiff_m))

private theorem measurableSet_alg3GoodEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) :
    MeasurableSet (alg3GoodEvent M T B W δ beta0 S O η) := by
  have heq : alg3GoodEvent M T B W δ beta0 S O η =
      ⋂ n ∈ Finset.range (T + 1), {ω | Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω) ≤
        alg3TildeRadius M B W δ beta0 S O η n ω} := by
    ext ω; simp [mem_alg3GoodEvent_iff]
  rw [heq]
  refine MeasurableSet.biInter (Finset.range (T + 1)).finite_toSet.countable fun n _ ↦ ?_
  have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas n
  have hpre_le : ℱ_pre n ≤ mΩ := (h_pre_ctx n).trans ((h_ctx_act n).trans (ℱ_act.le n))
  have hqn := measurable_quadNorm (hm.1.mono hpre_le le_rfl)
    ((measurable_const (a := M.thetaStar)).sub (hm.2.1.mono hpre_le le_rfl))
  exact measurableSet_le hqn (hm.2.2.1.mono hpre_le le_rfl)

/-- Unconditional expected bandit learning loss bound for Algorithm 2 (repaired Proposition 2,
`thm:bandit_learning`). -/
theorem alg3_bandit_learning_loss_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (W L δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg3RevealProb M B W δ beta0 S O η t)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, alg3BanditLoss M T B W δ beta0 S O η ω ∂P ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      W * ∑ t : Fin T, ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P +
      2 * alg3Gamma d T W L δ * ∫ ω, alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P +
      (T : ℝ) * δ := by
  have hopt_meas := measurable_alg3OptPart h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0 hS hO
    hη_meas
  have hopt_bd : ∀ ω, |alg3OptPart M T B W δ beta0 S O η ω| ≤ T := fun ω ↦ by
    rw [alg3OptPart_def, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ t : Fin T, |(M.uStar (S t.1 ω) - inner ℝ M.thetaStar (M.phi (S t.1 ω)
          (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1)) * O t.1 ω +
          (M.vStar - inner ℝ M.thetaStar (M.barPhi
            (alg3TildePair M B W δ beta0 S O η t.1 ω).1)) * (1 - O t.1 ω)|
        ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
          have hu := M.uStar_mem_Icc_of_unit_rewards hReward (S t.1 ω)
          have hp := hReward (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1
          have hv := M.vStar_mem_Icc_of_unit_rewards hReward
          have hb := M.inner_thetaStar_barPhi_mem_Icc hReward
            (alg3TildePair M B W δ beta0 S O η t.1 ω).1
          rcases hO_bin t.1 ω with h0 | h1
          · rw [h0, mul_zero, sub_zero, mul_one, zero_add, abs_le]
            exact ⟨by linarith [hv.1, hb.2], by linarith [hv.2, hb.1]⟩
          · rw [h1, mul_one, sub_self, mul_zero, add_zero, abs_le]
            exact ⟨by linarith [hu.1, hp.2], by linarith [hu.2, hp.1]⟩
      _ = T := by simp
  have hopt_int : Integrable (alg3OptPart M T B W δ beta0 S O η) P :=
    integrable_of_measurable_bound hopt_meas T hopt_bd
  have hmis_meas := measurable_alg3CovariateMismatch h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0
    hS hO hη_meas
  have hmis_nn : ∀ ω, 0 ≤ alg3CovariateMismatch M T B W δ beta0 S O η ω := fun ω ↦ by
    rw [alg3CovariateMismatch_def]
    refine Finset.sum_nonneg fun t _ ↦
      mul_nonneg ?_ (le_min zero_le_one (Matrix.quadNorm_nonneg _ _))
    rcases hO_bin t.1 ω with h0 | h1 <;> linarith
  have hmis_bd : ∀ ω, |alg3CovariateMismatch M T B W δ beta0 S O η ω| ≤ T := fun ω ↦ by
    rw [abs_of_nonneg (hmis_nn ω), alg3CovariateMismatch_def]
    calc
      ∑ t : Fin T, (1 - O t.1 ω) * min 1 (Matrix.quadNorm
          (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
          (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
            M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω)))
        ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
          rcases hO_bin t.1 ω with h0 | h1
          · rw [h0, sub_zero, one_mul]; exact min_le_left _ _
          · rw [h1, sub_self, zero_mul]; exact zero_le_one
      _ = T := by simp
  have hmis_int : Integrable (alg3CovariateMismatch M T B W δ beta0 S O η) P :=
    integrable_of_measurable_bound hmis_meas T hmis_bd
  have hgood_meas := measurableSet_alg3GoodEvent h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0
    hS hO hη_meas
  let C : ℝ := Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
    Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hγ_nn : 0 ≤ 2 * alg3Gamma d T W L δ := by linarith [one_le_alg3Gamma d T W L δ]
  have hopt_pw : ∀ ω, alg3OptPart M T B W δ beta0 S O η ω ≤
      C + 2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω +
        (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ alg3GoodEvent M T B W δ beta0 S O η
    · have hgood_le := alg3_opt_part_le_on_good_event M T B W L δ beta0 S O η hω hW hφ
        hReward hO_bin
      have hind_nn : 0 ≤ (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω :=
        Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg T) _
      linarith
    · have hind_eq : (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω = T :=
        Set.indicator_of_mem hω _
      rw [hind_eq]
      have hT_le := (le_abs_self (alg3OptPart M T B W δ beta0 S O η ω)).trans (hopt_bd ω)
      have hmis_term :
          0 ≤ 2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω :=
        mul_nonneg hγ_nn (hmis_nn ω)
      linarith [hT_le, hmis_term, hC_nn]
  have hind_int : Integrable
      ((alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ))) P :=
    integrable_of_measurable_bound (measurable_const.indicator hgood_meas.compl) T fun ω ↦ by
      by_cases hω : ω ∈ (alg3GoodEvent M T B W δ beta0 S O η)ᶜ
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (Nat.cast_nonneg T)]
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact Nat.cast_nonneg T
  have hrhs_int : Integrable (fun ω ↦
      (C + 2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω) +
        (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω) P :=
    ((integrable_const C).add (hmis_int.const_mul _)).add hind_int
  have hopt_int_le : ∫ ω, alg3OptPart M T B W δ beta0 S O η ω ∂P ≤
      C + 2 * alg3Gamma d T W L δ * ∫ ω, alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P +
        (T : ℝ) * δ := by
    have hmono := integral_mono hopt_int hrhs_int hopt_pw
    have h1 : ∫ ω, (C + 2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω) +
          (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω ∂P =
        ∫ ω, C + 2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P +
          ∫ ω, (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω ∂P :=
      integral_add ((integrable_const C).add (hmis_int.const_mul _)) hind_int
    have h2 :
        ∫ ω, C + 2 * alg3Gamma d T W L δ * alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P =
          C + 2 * alg3Gamma d T W L δ *
            ∫ ω, alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P := by
      rw [integral_add (integrable_const C) (hmis_int.const_mul _), integral_const_mul]
      simp
    have h3 : ∫ ω, (alg3GoodEvent M T B W δ beta0 S O η)ᶜ.indicator (fun _ ↦ (T : ℝ)) ω ∂P =
        P.real (alg3GoodEvent M T B W δ beta0 S O η)ᶜ * (T : ℝ) := by
      rw [integral_indicator hgood_meas.compl, setIntegral_const, smul_eq_mul]
    have hcompl := alg3_good_event_compl_le M T B W δ beta0 S O η h_pre_ctx h_ctx_act h_act_pre
      hS hO hη_meas hη hW hδ hθ
    have hcompl_T : P.real (alg3GoodEvent M T B W δ beta0 S O η)ᶜ * (T : ℝ) ≤ (T : ℝ) * δ :=
      (mul_le_mul_of_nonneg_right hcompl (Nat.cast_nonneg T)).trans_eq (mul_comm _ _)
    linarith [hmono, h1, h2, h3, hcompl_T]
  have hlearn_meas := measurable_alg3LearnPart h_pre_ctx h_ctx_act h_act_pre M T B W δ beta0
    hS hO hη_meas
  have hlearn_bd : ∀ ω, |alg3LearnPart M T B W δ beta0 S O η ω| ≤
      T * ∑ a₁ : Fin A, ∑ a₂ : Fin A, |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂)| :=
    fun ω ↦ by
      rw [alg3LearnPart_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ t : Fin T, |inner ℝ M.thetaStar (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
              M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) * (1 - O t.1 ω)|
          ≤ ∑ _ : Fin T, ∑ a₁ : Fin A, ∑ a₂ : Fin A,
              |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂)| :=
            Finset.sum_le_sum fun t _ ↦ by
              rw [abs_mul]
              calc
                |inner ℝ M.thetaStar (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
                    M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1)| * |1 - O t.1 ω|
                  ≤ |inner ℝ M.thetaStar (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
                      M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1)| * 1 :=
                    mul_le_mul_of_nonneg_left (abs_one_sub_le_one_of_bin (hO_bin t.1 ω))
                      (abs_nonneg _)
                _ ≤ (∑ a₁ : Fin A, ∑ a₂ : Fin A,
                      |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂)|) * 1 :=
                    mul_le_mul_of_nonneg_right (abs_inner_barPhi_sub_le M _ _) zero_le_one
                _ = ∑ a₁ : Fin A, ∑ a₂ : Fin A,
                      |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂)| := mul_one _
        _ = T * ∑ a₁ : Fin A, ∑ a₂ : Fin A,
              |inner ℝ M.thetaStar (M.barPhi a₁ - M.barPhi a₂)| := by simp
  have hlearn_int : Integrable (alg3LearnPart M T B W δ beta0 S O η) P :=
    integrable_of_measurable_bound hlearn_meas _ hlearn_bd
  have hlearn_int_le := alg3_learn_part_integral_le h_pre_ctx h_ctx_act h_act_pre M T hB W δ hβ
    hS hO hη_meas hO_bin hO_cond hθ
  have hloss_eq : (fun ω ↦ alg3BanditLoss M T B W δ beta0 S O η ω) =
      fun ω ↦ alg3OptPart M T B W δ beta0 S O η ω + alg3LearnPart M T B W δ beta0 S O η ω :=
    funext fun ω ↦ alg3BanditLoss_eq_opt_add_learn M T B W δ beta0 S O η ω
  rw [hloss_eq, integral_add hopt_int hlearn_int]
  linarith

/-- Remark D.1 (`remark:regret`) corollary: when `alg3BetaFinal ≤ c / (√(t + 1) * log B)` for
`1 < B`, the learning-constraint term in `alg3_bandit_learning_loss_le` is bounded by
`2 * W * c * √T / log B`. -/
theorem alg3_bandit_learning_loss_sqrt_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 1 < B) (W L δ : ℝ)
    {beta0 : ℕ → ℝ} (hβ : ∀ t, 0 ≤ beta0 t) {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg3RevealProb M B W δ beta0 S O η t)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hβ_bound : ∀ t : Fin T, ∀ ω,
      alg3BetaFinal M B W δ beta0 S O η t.1 ω ≤ c / (Real.sqrt ((t.1 : ℝ) + 1) * Real.log B)) :
    ∫ ω, alg3BanditLoss M T B W δ beta0 S O η ω ∂P ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      W * (2 * c * Real.sqrt T / Real.log B) +
      2 * alg3Gamma d T W L δ * ∫ ω, alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P +
      (T : ℝ) * δ := by
  have hbase := alg3_bandit_learning_loss_le h_pre_ctx h_ctx_act h_act_pre M T
    (zero_lt_one.trans hB) W L δ hβ hS hO hη_meas hη hO_bin hO_cond hW hδ hθ hφ hReward
  have hsum_beta := alg3_sum_beta_integral_le h_pre_ctx h_ctx_act h_act_pre M T hB W δ hβ
    P hS hO hη_meas hc hβ_bound
  linarith [mul_le_mul_of_nonneg_left hsum_beta hW.le]

end RepairedProp3

section RepairedTheorem1

/-- Realized auxiliary reward value `V^{Aux,Alg2}` using optimal context-aware/unaware rewards
at the realized reveal decisions `O_t`. -/
noncomputable def alg3AuxValue {Ω : Type*} {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (S : ℕ → Ω → Fin K) (O : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin T, (M.uStar (S t.1 ω) * O t.1 ω + M.vStar * (1 - O t.1 ω))

theorem alg3AuxValue_def {Ω : Type*} {K A d : ℕ} (M : LinearContextualBandit K A d)
    (T : ℕ) (S : ℕ → Ω → Fin K) (O : ℕ → Ω → ℝ) (ω : Ω) :
    alg3AuxValue M T S O ω =
      ∑ t : Fin T, (M.uStar (S t.1 ω) * O t.1 ω + M.vStar * (1 - O t.1 ω)) := by rfl

variable {Ω : Type*} {K A d : ℕ} [NeZero A] (M : LinearContextualBandit K A d)
  (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)

/-- Realized expected reward value `V^{ALG}` collected by Algorithm 2 over horizon `T`. -/
noncomputable def alg3Value (ω : Ω) : ℝ :=
  ∑ t : Fin T, (inner ℝ M.thetaStar
      (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1) * O t.1 ω +
    inner ℝ M.thetaStar (M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) * (1 - O t.1 ω))

theorem alg3Value_def (ω : Ω) :
    alg3Value M T B W δ beta0 S O η ω =
      ∑ t : Fin T, (inner ℝ M.thetaStar
          (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1) * O t.1 ω +
        inner ℝ M.thetaStar (M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) *
          (1 - O t.1 ω)) := by rfl

/-- Auxiliary reward value `V^{Aux,Alg1}` obtained by running the oracle learning-constrained
primal-dual Algorithm 1 (`alg:primal-dual-step-constraint`) with true `(u^*, v^*)` on the
Algorithm 2 (`alg:learning-reward`) trajectory `(tildeA, hatA, S)`. -/
noncomputable def alg2AuxValue (ω : Ω) : ℝ :=
  clairvoyantRewardObj M T (fun t ↦ S t.1 ω)
    (primalDualWithLearn M T B
      (fun t ↦ (alg3TildePair M B W δ beta0 S O η t.1 ω).1)
      (fun t ↦ (alg3HatPair M B W δ beta0 S O η t.1 ω).1)
      (fun t ↦ beta0 t.1) (fun t ↦ S t.1 ω)).o

theorem alg2AuxValue_def (ω : Ω) :
    alg2AuxValue M T B W δ beta0 S O η ω =
      clairvoyantRewardObj M T (fun t ↦ S t.1 ω)
        (primalDualWithLearn M T B
          (fun t ↦ (alg3TildePair M B W δ beta0 S O η t.1 ω).1)
          (fun t ↦ (alg3HatPair M B W δ beta0 S O η t.1 ω).1)
          (fun t ↦ beta0 t.1) (fun t ↦ S t.1 ω)).o := by rfl

/-- Pathwise regret `V^{Clairvoyant} - V^{ALG}` of Algorithm 2 relative to the offline Clairvoyant
benchmark. -/
noncomputable def alg3Regret (ω : Ω) : ℝ :=
  clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) - alg3Value M T B W δ beta0 S O η ω

theorem alg3Regret_def (ω : Ω) :
    alg3Regret M T B W δ beta0 S O η ω =
      clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) -
        alg3Value M T B W δ beta0 S O η ω := by rfl

/-- Exact pathwise identity `alg3AuxValue - alg3Value = alg3BanditLoss`. -/
theorem alg3_aux_value_sub_alg3_value (ω : Ω) :
    alg3AuxValue M T S O ω - alg3Value M T B W δ beta0 S O η ω =
      alg3BanditLoss M T B W δ beta0 S O η ω := by
  rw [alg3AuxValue_def, alg3Value_def, alg3BanditLoss_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Repaired Theorem 1 (`thm:mainresult`): expected regret bound for Algorithm 2
(`alg:learning-reward`) combining the expected bandit learning loss, the
`η_{min}^+ (1 - 1 / (1 + 1/B)^B)` competitive ratio bound for Algorithm 1
(`alg:primal-dual-step-constraint`, Corollary 1, `cor:competitive_with_learning`), and the
bridging discrepancy `alg2AuxValue - alg3AuxValue`. -/
theorem alg3_regret_le {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) [NeZero d]
    (hB : 0 < B) (hβ : ∀ t, 0 ≤ beta0 t) {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg3RevealProb M B W δ beta0 S O η t)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) {L : ℝ} (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, alg3Regret M T B W δ beta0 S O η ω ∂P ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      W * ∑ t : Fin T, ∫ ω, alg3BetaFinal M B W δ beta0 S O η t.1 ω ∂P +
      2 * alg3Gamma d T W L δ * ∫ ω, alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P +
      (T : ℝ) * δ +
      (1 - M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) *
        ∫ ω, clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) ∂P +
      ∫ ω, (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) ∂P := by
  let X : Ω → Fin T → Fin A × Fin A × Fin K := fun ω t ↦
    ((alg3TildePair M B W δ beta0 S O η t.1 ω).1,
     (alg3HatPair M B W δ beta0 S O η t.1 ω).1, S t.1 ω)
  have hX : ∀ t : Fin T, Measurable (fun ω ↦ X ω t) := fun t ↦ by
    have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
    have hpre_le : ℱ_pre t.1 ≤ mΩ := (h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))
    have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    exact (hm.2.2.2.1.mono hpre_le le_rfl).prodMk
      ((hm.2.2.2.2.2.1.mono hpre_le le_rfl).prodMk ((hS t.1).mono hctx_le le_rfl))
  have hcl_int : Integrable (fun ω ↦ clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω)) P :=
    integrable_comp_fin_pi P hX fun z ↦ clairvoyantRewardOptVal M T B fun t ↦ (z t).2.2
  have ha2_int : Integrable (alg2AuxValue M T B W δ beta0 S O η) P := by
    rw [show alg2AuxValue M T B W δ beta0 S O η = fun ω ↦
        clairvoyantRewardObj M T (fun t ↦ S t.1 ω)
          (primalDualWithLearn M T B
            (fun t ↦ (alg3TildePair M B W δ beta0 S O η t.1 ω).1)
            (fun t ↦ (alg3HatPair M B W δ beta0 S O η t.1 ω).1)
            (fun t ↦ beta0 t.1) (fun t ↦ S t.1 ω)).o from
      funext (alg2AuxValue_def M T B W δ beta0 S O η)]
    exact integrable_comp_fin_pi P hX fun z ↦ clairvoyantRewardObj M T (fun t ↦ (z t).2.2)
      (primalDualWithLearn M T B (fun t ↦ (z t).1) (fun t ↦ (z t).2.1)
        (fun t ↦ beta0 t.1) (fun t ↦ (z t).2.2)).o
  have hval_meas : Measurable (alg3Value M T B W δ beta0 S O η) := by
    rw [show alg3Value M T B W δ beta0 S O η = fun ω ↦
        ∑ t : Fin T, (inner ℝ M.thetaStar
            (M.phi (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1) * O t.1 ω +
          inner ℝ M.thetaStar (M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) *
            (1 - O t.1 ω)) from funext (alg3Value_def M T B W δ beta0 S O η)]
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1
    have hpre_le : ℱ_pre t.1 ≤ mΩ := (h_pre_ctx t.1).trans ((h_ctx_act t.1).trans (ℱ_act.le t.1))
    have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    have h1 := (measurable_of_fin_pair ((hS t.1).mono hctx_le le_rfl)
      (hm.2.2.2.2.2.2.2.1.mono hctx_le le_rfl)
      (fun k a ↦ inner ℝ M.thetaStar (M.phi k a))).mul ((hO t.1).mono (ℱ_act.le t.1) le_rfl)
    have h2 := (measurable_of_fin (hm.2.2.2.2.2.1.mono hpre_le le_rfl)
      (fun a ↦ inner ℝ M.thetaStar (M.barPhi a))).mul
      ((measurable_const (a := (1 : ℝ))).sub ((hO t.1).mono (ℱ_act.le t.1) le_rfl))
    exact h1.add h2
  have hval_int : Integrable (alg3Value M T B W δ beta0 S O η) P :=
    integrable_of_measurable_bound hval_meas T fun ω ↦ by
      rw [alg3Value_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ t : Fin T, |inner ℝ M.thetaStar (M.phi (S t.1 ω)
              (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1) * O t.1 ω +
            inner ℝ M.thetaStar (M.barPhi (alg3HatPair M B W δ beta0 S O η t.1 ω).1) *
              (1 - O t.1 ω)|
          ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have hp := hReward (S t.1 ω) (alg3TildePrimePair M B W δ beta0 S O η t.1 ω).1
            have hb := M.inner_thetaStar_barPhi_mem_Icc hReward
              (alg3HatPair M B W δ beta0 S O η t.1 ω).1
            rcases hO_bin t.1 ω with h0 | h1
            · simp only [h0, mul_zero, sub_zero, mul_one, zero_add, abs_le]
              exact ⟨by linarith [hb.1], hb.2⟩
            · simp only [h1, mul_one, sub_self, mul_zero, add_zero, abs_le]
              exact ⟨by linarith [hp.1], hp.2⟩
        _ = T := by simp
  have haux3_meas : Measurable (alg3AuxValue M T S O) := by
    rw [show alg3AuxValue M T S O = fun ω ↦
        ∑ t : Fin T, (M.uStar (S t.1 ω) * O t.1 ω + M.vStar * (1 - O t.1 ω)) from
      funext (alg3AuxValue_def M T S O)]
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hctx_le : ℱ_ctx t.1 ≤ mΩ := (h_ctx_act t.1).trans (ℱ_act.le t.1)
    exact ((measurable_of_fin ((hS t.1).mono hctx_le le_rfl) M.uStar).mul
      ((hO t.1).mono (ℱ_act.le t.1) le_rfl)).add
      ((measurable_const (a := M.vStar)).mul
        ((measurable_const (a := (1 : ℝ))).sub ((hO t.1).mono (ℱ_act.le t.1) le_rfl)))
  have haux3_int : Integrable (alg3AuxValue M T S O) P :=
    integrable_of_measurable_bound haux3_meas T fun ω ↦ by
      rw [alg3AuxValue_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ t : Fin T, |M.uStar (S t.1 ω) * O t.1 ω + M.vStar * (1 - O t.1 ω)|
          ≤ ∑ _ : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have hu := M.uStar_mem_Icc_of_unit_rewards hReward (S t.1 ω)
            have hv := M.vStar_mem_Icc_of_unit_rewards hReward
            rcases hO_bin t.1 ω with h0 | h1
            · simp only [h0, mul_zero, sub_zero, mul_one, zero_add, abs_le]
              exact ⟨by linarith [hv.1], hv.2⟩
            · simp only [h1, mul_one, sub_self, mul_zero, add_zero, abs_le]
              exact ⟨by linarith [hu.1], hu.2⟩
        _ = T := by simp
  have hreg_int : Integrable (alg3Regret M T B W δ beta0 S O η) P := by
    have heq : alg3Regret M T B W δ beta0 S O η =
        fun ω ↦ clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) -
          alg3Value M T B W δ beta0 S O η ω := funext (alg3Regret_def M T B W δ beta0 S O η)
    rw [heq]; exact hcl_int.sub hval_int
  have hloss_int : Integrable (alg3BanditLoss M T B W δ beta0 S O η) P := by
    have heq : alg3BanditLoss M T B W δ beta0 S O η =
        fun ω ↦ alg3AuxValue M T S O ω - alg3Value M T B W δ beta0 S O η ω :=
      (funext (alg3_aux_value_sub_alg3_value M T B W δ beta0 S O η)).symm
    rw [heq]; exact haux3_int.sub hval_int
  let α : ℝ := M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)
  have hpw : ∀ ω, alg3Regret M T B W δ beta0 S O η ω ≤
      (1 - α) * clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) +
        (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) +
        alg3BanditLoss M T B W δ beta0 S O η ω := fun ω ↦ by
    have hpd := primalDualWithLearn_reward_info_reveal_loss_le_of_unit_rewards M T hB
      (fun t ↦ (alg3TildePair M B W δ beta0 S O η t.1 ω).1)
      (fun t ↦ (alg3HatPair M B W δ beta0 S O η t.1 ω).1)
      (fun t ↦ beta0 t.1) (fun t ↦ hβ t.1) (fun t ↦ S t.1 ω) hReward
    dsimp only at hpd
    rw [← alg2AuxValue_def] at hpd
    rw [alg3Regret_def, ← alg3_aux_value_sub_alg3_value M T B W δ beta0 S O η ω]
    linarith
  have hrhs_int : Integrable (fun ω ↦
      ((1 - α) * clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) +
        (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω)) +
        alg3BanditLoss M T B W δ beta0 S O η ω) P :=
    ((hcl_int.const_mul (1 - α)).add (ha2_int.sub haux3_int)).add hloss_int
  have hint_le : ∫ ω, alg3Regret M T B W δ beta0 S O η ω ∂P ≤
      (1 - α) * ∫ ω, clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) ∂P +
        ∫ ω, (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) ∂P +
        ∫ ω, alg3BanditLoss M T B W δ beta0 S O η ω ∂P := by
    have hm := integral_mono hreg_int hrhs_int hpw
    have h1 : ∫ ω, ((1 - α) * clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) +
          (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω)) +
          alg3BanditLoss M T B W δ beta0 S O η ω ∂P =
        ∫ ω, (1 - α) * clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) +
          (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) ∂P +
          ∫ ω, alg3BanditLoss M T B W δ beta0 S O η ω ∂P :=
      integral_add ((hcl_int.const_mul (1 - α)).add (ha2_int.sub haux3_int)) hloss_int
    have h2 : ∫ ω, (1 - α) * clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) +
          (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) ∂P =
        (1 - α) * ∫ ω, clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) ∂P +
          ∫ ω, (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) ∂P := by
      have h1_int : Integrable
          (fun ω ↦ (1 - α) * clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω)) P :=
        hcl_int.const_mul (1 - α)
      have h2_int : Integrable
          (fun ω ↦ alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) P :=
        ha2_int.sub haux3_int
      rw [integral_add h1_int h2_int, integral_const_mul]
    linarith [hm, h1, h2]
  have hbll := alg3_bandit_learning_loss_le h_pre_ctx h_ctx_act h_act_pre M T hB W L δ hβ
    hS hO hη_meas hη hO_bin hO_cond hW hδ hθ hφ hReward
  linarith

/-- Remark D.1 (`remark:regret`) regret corollary when `alg3BetaFinal ≤ c / (√(t + 1) * log B)`
for `1 < B`. -/
theorem alg3_regret_sqrt_le {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) [NeZero d]
    (hB : 1 < B) (hβ : ∀ t, 0 ≤ beta0 t) {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hO_bin : ∀ t ω, O t ω = 0 ∨ O t ω = 1)
    (hO_cond : ∀ t, P[O t | ℱ_ctx t] =ᵐ[P] alg3RevealProb M B W δ beta0 S O η t)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) {L : ℝ} (hφ : ∀ k a, ‖M.phi k a‖ ≤ L)
    (hReward : ∀ k a, inner ℝ M.thetaStar (M.phi k a) ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hβ_bound : ∀ t : Fin T, ∀ ω,
      alg3BetaFinal M B W δ beta0 S O η t.1 ω ≤ c / (Real.sqrt ((t.1 : ℝ) + 1) * Real.log B)) :
    ∫ ω, alg3Regret M T B W δ beta0 S O η ω ∂P ≤
      Real.sqrt (8 * T * d * alg3Gamma d T W L δ ^ 2 *
        Real.log (((d : ℝ) + T * W ^ 2 * L ^ 2) / d)) +
      W * (2 * c * Real.sqrt T / Real.log B) +
      2 * alg3Gamma d T W L δ * ∫ ω, alg3CovariateMismatch M T B W δ beta0 S O η ω ∂P +
      (T : ℝ) * δ +
      (1 - M.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) *
        ∫ ω, clairvoyantRewardOptVal M T B (fun t ↦ S t.1 ω) ∂P +
      ∫ ω, (alg2AuxValue M T B W δ beta0 S O η ω - alg3AuxValue M T S O ω) ∂P := by
  have hbase := alg3_regret_le M T B W δ beta0 S O η h_pre_ctx h_ctx_act h_act_pre
    (zero_lt_one.trans hB) hβ hS hO hη_meas hη hO_bin hO_cond hW hδ hθ hφ hReward
  have hsum_beta := alg3_sum_beta_integral_le h_pre_ctx h_ctx_act h_act_pre M T hB W δ hβ
    P hS hO hη_meas hc hβ_bound
  linarith [mul_le_mul_of_nonneg_left hsum_beta hW.le]

end RepairedTheorem1

end Papers.arxiv_2305_18511

end
