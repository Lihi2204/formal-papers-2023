module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v2), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.AcceleratedAlgorithm

/-!
# Adaptive Accelerated Type I Outer Loop, Termination, and Trajectories

Formalization under standard Lean axioms of the adaptive accelerated Type I outer loop
(Algorithm 7 in `accelerated_algorithm_full.tex:45-85`) for Damien Scieur,
*Adaptive Quasi-Newton and Anderson Acceleration Framework with Explicit Global (Accelerated)
Convergence Rates* (`arXiv:2305.19179v2`).

## Main declarations

* `norm_one_sub_gramProj_mul_gradDiffMatrix_div_le`: out-of-subspace secant Hessian error
  `‖(I - P) G‖ / ‖D‖ ≤ (L / 2) δ + ‖(I - P) ∇²f(x) P‖`.
* `AccelOuterStep`, `AccelOuterStepLiteral`: single outer iteration of Algorithm 7;
  `AccelOuterStep` uses the repaired `(b_t, B_{t+1})` weight thresholds (`missingproofs.tex:646`,
  `665`), whereas `AccelOuterStepLiteral` uses the literal `(b_{t+1}, B_t)` thresholds printed at
  `accelerated_algorithm_full.tex:74, 76`.
* `exists_accelOuterStep`, `exists_accelOuterStepLiteral`: finite inner-loop termination under
  Lipschitz Hessian, Requirement 1b, Requirement 2, and Requirement 3 along the trial curve.
* `IsAccelTrajectory`, `IsAccelTrajectoryLiteral`: multi-step accelerated trajectories starting
  with `Type1BacktrackStep ... (M 0)` at `t = 0` (`accelerated_algorithm_full.tex:51`) and
  `λ_1^{(1)} = λ_1^{(2)} = 0`, followed by `AccelOuterStep` / `AccelOuterStepLiteral` for
  `1 ≤ i < T`.
* `IsAccelTrajectoryWith.{pos_M, nn_lam, mono_lam, M_le_max, recursion_phi}`,
  `IsAccelTrajectory.{nn_lam, mono_lam}`, `exists_isAccelTrajectory`, and
  `exists_isAccelTrajectoryLiteral`: structural invariants and infinite trajectory existence.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section TrajectoryHelpers

variable {d N : ℕ}

private lemma l2_opNorm_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(A * B).toEuclideanLin v‖ ≤ (‖A‖ * ‖B‖) * ‖v‖
  rw [← toEuclideanLin_mul_apply, mul_assoc]
  exact (norm_toEuclideanLin_le A _).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B v) (norm_nonneg A))

/-- Out-of-subspace secant residual normalized by `‖D‖` (`missingproofs.tex:701-707`):
`‖(I - P) G‖ / ‖D‖ ≤ (L / 2) * δ + ‖(I - P) * ∇²f(x) * P‖`. -/
theorem norm_one_sub_gramProj_mul_gradDiffMatrix_div_le {L δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} (hN : 0 < N)
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (hε : ReqBoundedEpsilon (dirMatrix y z) (errorVector y z x) δ) :
    ‖(1 - gramProj (dirMatrix y z)) * gradDiffMatrix f y z‖ / ‖dirMatrix y z‖ ≤
      (L / 2) * δ +
        ‖(1 - gramProj (dirMatrix y z)) * hessianMatrix f x * gramProj (dirMatrix y z)‖ := by
  set D := dirMatrix y z
  set G := gradDiffMatrix f y z
  set P := gramProj D
  set H := hessianMatrix f x
  have hD_pos : 0 < ‖D‖ :=
    lt_of_le_of_ne (norm_nonneg _) (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD).symm
  have hsplit : (1 - P) * G = (1 - P) * (G - H * D) + (1 - P) * H * P * D := by
    calc (1 - P) * G = (1 - P) * (G - H * D) + (1 - P) * H * D := by
          rw [Matrix.mul_sub, Matrix.mul_assoc (1 - P) H D, sub_add_cancel]
      _ = (1 - P) * (G - H * D) + (1 - P) * H * (P * D) := by
          rw [gramProj_mul_self_right hD]
      _ = (1 - P) * (G - H * D) + (1 - P) * H * P * D := by
          simp only [Matrix.mul_assoc]
  have h1 : ‖(1 - P) * (G - H * D)‖ ≤ (L / 2) * δ * ‖D‖ := by
    have hP1 : ‖1 - P‖ ≤ 1 := l2_opNorm_one_sub_gramProj_le_one hD
    have hsec : ‖G - H * D‖ ≤ (L / 2) * ‖errorVector y z x‖ := by
      rw [← norm_neg, neg_sub]
      exact l2_opNorm_hessian_dirMatrix_sub_gradDiffMatrix_le hf y z x
    calc ‖(1 - P) * (G - H * D)‖ ≤ ‖1 - P‖ * ‖G - H * D‖ := l2_opNorm_mul_le _ _
      _ ≤ 1 * ((L / 2) * ‖errorVector y z x‖) :=
          mul_le_mul hP1 hsec (norm_nonneg _) zero_le_one
      _ ≤ (L / 2) * (δ * ‖D‖) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hε.2 (div_nonneg hf.nonneg zero_le_two)
      _ = (L / 2) * δ * ‖D‖ := by ring
  have h2 : ‖(1 - P) * H * P * D‖ ≤ ‖(1 - P) * H * P‖ * ‖D‖ := l2_opNorm_mul_le _ _
  have hnum : ‖(1 - P) * G‖ ≤ ((L / 2) * δ + ‖(1 - P) * H * P‖) * ‖D‖ := by
    calc ‖(1 - P) * G‖ ≤ ‖(1 - P) * (G - H * D)‖ + ‖(1 - P) * H * P * D‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (L / 2) * δ * ‖D‖ + ‖(1 - P) * H * P‖ * ‖D‖ := add_le_add h1 h2
      _ = ((L / 2) * δ + ‖(1 - P) * H * P‖) * ‖D‖ := by ring
  exact (div_le_iff₀ hD_pos).mpr hnum

private lemma accelLinVec_eq_zero_of_zero_lam_lower {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ} {c : ℝ}
    (h : ∀ w, c ≤ accelPhi f x 0 0 t w) : accelLinVec f x t = 0 := by
  by_contra hne
  have hn_pos : 0 < ‖accelLinVec f x t‖ := norm_pos_iff.mpr hne
  have hn2 : ‖accelLinVec f x t‖ ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
  let w : EuclideanSpace ℝ (Fin d) :=
    -(((accelLinConst f x t - c + 1) / ‖accelLinVec f x t‖ ^ 2) • accelLinVec f x t)
  have hw := h w
  simp only [accelPhi_def, accelObj_apply, zero_div, zero_mul, add_zero] at hw
  have hin : ⟪accelLinVec f x t, w⟫_ℝ = -(accelLinConst f x t - c + 1) := by
    dsimp only [w]
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn2]
  linarith only [hw, hin]

private lemma accelRadius_le_div (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 ≤ lam₂) :
    accelRadius ℓ₁ lam₁ lam₂ ≤ ‖ℓ₁‖ / lam₁ := by
  rcases hlam₂.eq_or_lt with rfl | h2
  · rw [accelRadius_of_pos_zero ℓ₁ hlam₁]
  · rw [accelRadius_of_pos ℓ₁ lam₁ h2, div_le_div_iff₀ h2 hlam₁]
    set s := Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)
    have hs_sq : s ^ 2 = lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖ := Real.sq_sqrt (by positivity)
    have hsq : (lam₁ * s) ^ 2 ≤ (lam₁ ^ 2 + lam₂ * ‖ℓ₁‖) ^ 2 := by
      have hdiff : (lam₁ ^ 2 + lam₂ * ‖ℓ₁‖) ^ 2 - (lam₁ * s) ^ 2 = (lam₂ * ‖ℓ₁‖) ^ 2 := by
        rw [mul_pow, hs_sq]; ring
      linarith only [hdiff, sq_nonneg (lam₂ * ‖ℓ₁‖)]
    have hlin : lam₁ * s ≤ lam₁ ^ 2 + lam₂ * ‖ℓ₁‖ :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    linarith only [hlin]

private lemma accelRadius_le_sqrt (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) :
    accelRadius ℓ₁ lam₁ lam₂ ≤ Real.sqrt (2 * ‖ℓ₁‖ / lam₂) := by
  rw [accelRadius_of_pos ℓ₁ lam₁ hlam₂]
  have hsq : Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖) ≤ lam₁ + Real.sqrt (2 * lam₂ * ‖ℓ₁‖) := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    have hmul : 0 ≤ 2 * lam₁ * Real.sqrt (2 * lam₂ * ‖ℓ₁‖) := by positivity
    rw [add_sq, Real.sq_sqrt (by positivity)]
    linarith only [hmul]
  have h1 : (-lam₁ + Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)) / lam₂ ≤
      Real.sqrt (2 * lam₂ * ‖ℓ₁‖) / lam₂ :=
    div_le_div_of_nonneg_right (by linarith only [hsq]) hlam₂.le
  refine h1.trans_eq ?_
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hlam₂.ne']

private lemma pow_card_sub_one_mul_le_of_doubling {a : ℕ → ℝ} {r₀ : ℕ} {c : ℝ}
    (hmono : ∀ i j, i ≤ j → a i ≤ a j) :
    ∀ k (S : Finset ℕ), S.card = k → (hS : S.Nonempty) →
      (∀ r ∈ S, r₀ < r) → (∀ r ∈ S, c ≤ a r) → (∀ r ∈ S, 2 * a r ≤ a (r + 1)) →
      (2 : ℝ) ^ (S.card - 1) * c ≤ a (S.max' hS) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk hS hgt hstart hdbl
    by_cases h1 : S.card = 1
    · rw [h1, Nat.sub_self, pow_zero, one_mul]
      exact hstart _ (S.max'_mem hS)
    · have hcard2 : 2 ≤ S.card := by have hpos := Finset.card_pos.mpr hS; omega
      set m := S.max' hS
      set S' := S.erase m
      have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one (S.max'_mem hS)
      have hS'_pos : 0 < S'.card := by omega
      have hS' : S'.Nonempty := Finset.card_pos.mp hS'_pos
      have hih := ih S'.card (by omega) S' rfl hS'
        (fun r hr ↦ hgt r (Finset.erase_subset m S hr))
        (fun r hr ↦ hstart r (Finset.erase_subset m S hr))
        (fun r hr ↦ hdbl r (Finset.erase_subset m S hr))
      set m' := S'.max' hS'
      have hm'_mem : m' ∈ S := Finset.erase_subset m S (S'.max'_mem hS')
      have hm'_ne : m' ≠ m := (Finset.mem_erase.mp (S'.max'_mem hS')).1
      have hm'_lt : m' < m := lt_of_le_of_ne (S.le_max' m' hm'_mem) hm'_ne
      have h2m' : 2 * a m' ≤ a m :=
        (hdbl m' hm'_mem).trans (hmono (m' + 1) m hm'_lt)
      have hpow_eq : S.card - 1 = (S'.card - 1) + 1 := by omega
      rw [hpow_eq, pow_succ', mul_assoc]
      calc (2 : ℝ) * ((2 : ℝ) ^ (S'.card - 1) * c)
          ≤ 2 * a m' := mul_le_mul_of_nonneg_left hih zero_le_two
        _ ≤ a m := h2m'

private lemma card_filter_doubling_le {a : ℕ → ℝ} {P : ℕ → Prop} [DecidablePred P]
    {r₀ K : ℕ} {c B : ℝ} (hc : 0 < c) (hKB : B < (2 : ℝ) ^ K * c)
    (hmono : ∀ i j, i ≤ j → a i ≤ a j)
    (hmin : ∀ r, P r → r₀ ≤ r)
    (hstart : ∀ r, r₀ < r → P r → c ≤ a r)
    (hdbl : ∀ r, r₀ < r → P r → 2 * a r ≤ a (r + 1))
    (hbd : ∀ r, P r → a r ≤ B) (n : ℕ) :
    ((Finset.range n).filter P).card ≤ K + 1 := by
  set S_all := (Finset.range n).filter P
  set S := (Finset.range n).filter fun r ↦ r₀ < r ∧ P r
  have hsub : S_all ⊆ insert r₀ S := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rcases (hmin r hr.2).eq_or_lt with rfl | hgt
    · exact Finset.mem_insert_self r₀ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr.1, hgt, hr.2⟩)
  have hS_card : S.card ≤ K := by
    by_cases hS : S.Nonempty
    · have hpow := pow_card_sub_one_mul_le_of_doubling hmono S.card S rfl hS
        (fun r hr ↦ (Finset.mem_filter.mp hr).2.1)
        (fun r hr ↦ hstart r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2)
        (fun r hr ↦ hdbl r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2)
      have hmax_mem := Finset.mem_filter.mp (S.max'_mem hS)
      have hlt_pow : (2 : ℝ) ^ (S.card - 1) * c < (2 : ℝ) ^ K * c :=
        (hpow.trans (hbd _ hmax_mem.2.2)).trans_lt hKB
      have h2pow : (2 : ℝ) ^ (S.card - 1) < (2 : ℝ) ^ K := lt_of_mul_lt_mul_right hlt_pow hc.le
      have hexp : S.card - 1 < K := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2pow
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le K
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private lemma accelLinConst_congr (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x x' : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ max 1 t → x j = x' j) :
    accelLinConst f x t = accelLinConst f x' t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => exact congrArg (fun z ↦ f z) (h 1 le_rfl le_rfl)
    | 1 => exact congrArg (fun z ↦ f z) (h 1 le_rfl le_rfl)
    | k + 2 =>
      have hk1 : accelLinConst f x (k + 1) = accelLinConst f x' (k + 1) :=
        ih (k + 1) (Nat.lt_succ_self _) (fun j hj1 hjk ↦
          h j hj1 (hjk.trans (max_le (by omega) (by omega))))
      have hx2 : x (k + 2) = x' (k + 2) := h (k + 2) (by omega) (le_max_right _ _)
      rw [accelLinConst_succ (Nat.succ_pos k) f x,
        accelLinConst_succ (Nat.succ_pos k) f x', hk1, hx2]

private lemma accelLinVec_congr (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x x' : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ max 1 t → x j = x' j) :
    accelLinVec f x t = accelLinVec f x' t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : accelLinVec f x (k + 1) = accelLinVec f x' (k + 1) :=
        ih (k + 1) (Nat.lt_succ_self _) (fun j hj1 hjk ↦
          h j hj1 (hjk.trans (max_le (by omega) (by omega))))
      have hx2 : x (k + 2) = x' (k + 2) := h (k + 2) (by omega) (le_max_right _ _)
      rw [accelLinVec_succ (Nat.succ_pos k) f x,
        accelLinVec_succ (Nat.succ_pos k) f x', hk1, hx2]

private lemma accelPhi_congr (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x x' : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ j ≤ max 1 t, x j = x' j) (lam₁ lam₂ : ℝ) :
    accelPhi f x lam₁ lam₂ t = accelPhi f x' lam₁ lam₂ t := by
  funext v
  rw [accelPhi_def, accelPhi_def, h 0 (Nat.zero_le _),
    accelLinConst_congr f (fun j _ hj ↦ h j hj),
    accelLinVec_congr f (fun j _ hj ↦ h j hj)]

private lemma accelPhiTrial_congr (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x x' : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h : ∀ j ≤ max 1 t, x j = x' j) (x_next : EuclideanSpace ℝ (Fin d)) (lam₁' lam₂' : ℝ) :
    accelPhiTrial f x t x_next lam₁' lam₂' = accelPhiTrial f x' t x_next lam₁' lam₂' := by
  funext w
  rw [accelPhiTrial_def, accelPhiTrial_def, h 0 (Nat.zero_le _),
    accelLinConst_congr f (fun j _ hj ↦ h j hj),
    accelLinVec_congr f (fun j _ hj ↦ h j hj)]

end TrajectoryHelpers

section OuterLoopAndTrajectories

variable {d N : ℕ}

/-- Repaired small-step initialization factor `b_t^2 / (2 B_{t+1})` from `missingproofs.tex:665`. -/
def accelLam1Weight (t : ℕ) : ℝ :=
  accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1))

/-- Repaired large-step initialization factor `(4 / √3) * (b_t^3 / B_{t+1}^2)` from
`missingproofs.tex:646`. -/
def accelLam2Weight (t : ℕ) : ℝ :=
  (4 / Real.sqrt 3) * (accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2)

/-- Literal small-step initialization factor `b_{t+1}^2 / B_t` from
`accelerated_algorithm_full.tex:76` (Algorithm 7). -/
def accelLam1WeightLiteral (t : ℕ) : ℝ :=
  accelStepWeight (t + 1) ^ 2 / accelCumWeight t

/-- Literal large-step initialization factor `(4 / √3) * (b_{t+1}^3 / B_t^2)` from
`accelerated_algorithm_full.tex:74` (Algorithm 7). -/
def accelLam2WeightLiteral (t : ℕ) : ℝ :=
  (4 / Real.sqrt 3) * (accelStepWeight (t + 1) ^ 3 / accelCumWeight t ^ 2)

theorem accelLam1Weight_def (t : ℕ) :
    accelLam1Weight t = accelStepWeight t ^ 2 / (2 * accelCumWeight (t + 1)) := by
  with_unfolding_all rfl

theorem accelLam2Weight_def (t : ℕ) :
    accelLam2Weight t =
      (4 / Real.sqrt 3) * (accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2) := by
  with_unfolding_all rfl

theorem accelLam1WeightLiteral_def (t : ℕ) :
    accelLam1WeightLiteral t = accelStepWeight (t + 1) ^ 2 / accelCumWeight t := by
  with_unfolding_all rfl

theorem accelLam2WeightLiteral_def (t : ℕ) :
    accelLam2WeightLiteral t =
      (4 / Real.sqrt 3) * (accelStepWeight (t + 1) ^ 3 / accelCumWeight t ^ 2) := by
  with_unfolding_all rfl

theorem accelLam1Weight_pos (t : ℕ) : 0 < accelLam1Weight t := by
  have hb := accelStepWeight_pos t
  have hB1 := accelCumWeight_pos (Nat.succ_pos t)
  rw [accelLam1Weight_def]; positivity

theorem accelLam2Weight_pos (t : ℕ) : 0 < accelLam2Weight t := by
  have hb := accelStepWeight_pos t
  have hB1 := accelCumWeight_pos (Nat.succ_pos t)
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [accelLam2Weight_def]; positivity

theorem accelLam1Weight_le_literal {t : ℕ} (ht : 1 ≤ t) :
    accelLam1Weight t ≤ accelLam1WeightLiteral t := by
  rw [accelLam1Weight_def, accelLam1WeightLiteral_def]
  have hb := accelStepWeight_pos t
  have hB := accelCumWeight_pos ht
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hb.le (accelStepWeight_le_succ t) 2)
    hB (by linarith only [accelCumWeight_le_succ t, hB])

theorem accelLam2Weight_le_literal {t : ℕ} (ht : 1 ≤ t) :
    accelLam2Weight t ≤ accelLam2WeightLiteral t := by
  rw [accelLam2Weight_def, accelLam2WeightLiteral_def]
  have hb := accelStepWeight_pos t
  have hb1 := accelStepWeight_pos (t + 1)
  have hB := accelCumWeight_pos ht
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hb.le (accelStepWeight_le_succ t) 3)
    (sq_pos_of_pos hB) (pow_le_pow_left₀ hB.le (accelCumWeight_le_succ t) 2)

theorem accelLam1WeightLiteral_pos {t : ℕ} (ht : 1 ≤ t) : 0 < accelLam1WeightLiteral t :=
  lt_of_lt_of_le (accelLam1Weight_pos t) (accelLam1Weight_le_literal ht)

theorem accelLam2WeightLiteral_pos {t : ℕ} (ht : 1 ≤ t) : 0 < accelLam2WeightLiteral t :=
  lt_of_lt_of_le (accelLam2Weight_pos t) (accelLam2Weight_le_literal ht)

/-- Parameterized single outer step `t` with `(w₁ t, w₂ t)` lambda-initialization factors. -/
@[expose]
def AccelOuterStepWith (w₁ w₂ : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t m : ℕ)
    (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ)
    (x_out : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (v_tr : ℕ → EuclideanSpace ℝ (Fin d)) (L1 L2 : ℕ → ℝ)
    (k_tr : ℕ → ℕ) (flag_tr : ℕ → AccelExitFlag)
    (M_tr : ℕ → ℝ) (α_tr : ℕ → EuclideanSpace ℝ (Fin N))
    (x_tr : ℕ → EuclideanSpace ℝ (Fin d)),
    L1 0 = lam₁_in ∧ L2 0 = lam₂_in ∧
    (∀ r ≤ m,
      v_tr r = accelMinimizer (x 0) (accelLinVec f x t) (L1 r) (L2 r) ∧
      IsMinOn (accelPhi f x (L1 r) (L2 r) t) Set.univ (v_tr r) ∧
      y_tr r = (1 - accelMixBeta t) • x t + accelMixBeta t • v_tr r ∧
      AccelSubroutineStep f (Y_tr r) (Z_tr r) (y_tr r) (M_in / 2)
        (k_tr r) (flag_tr r) (M_tr r) (α_tr r) (x_tr r)) ∧
    (∀ r < m,
      (¬ ∀ w, accelCumWeight (t + 1) * f (x_tr r) ≤
          accelPhiTrial f x t (x_tr r) (L1 r) (L2 r) w) ∧
      match flag_tr r with
      | .largeStep =>
          L1 (r + 1) = L1 r ∧
          L2 (r + 1) = if L2 r = 0 then w₂ t * M_tr r else 2 * L2 r
      | .smallStep =>
          L2 (r + 1) = L2 r ∧
          L1 (r + 1) = if L1 r = 0 then
            w₁ t * M_tr r *
              (accelGamma (dirMatrix (Y_tr r) (Z_tr r)) (gradDiffMatrix f (Y_tr r) (Z_tr r))
                (errorVector (Y_tr r) (Z_tr r) (y_tr r)) (M_tr r) +
                ‖(dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r)‖)
          else 2 * L1 r) ∧
    (∀ w, accelCumWeight (t + 1) * f (x_tr m) ≤
        accelPhiTrial f x t (x_tr m) (L1 m) (L2 m) w) ∧
    M_out = M_tr m ∧ lam₁_out = L1 m ∧ lam₂_out = L2 m ∧ x_out = x_tr m

/-- Single outer step `t` of the repaired adaptive accelerated algorithm
(Algorithm 7, `accelerated_algorithm_full.tex:59-81`, using the proved
`(b_t, B_{t+1})` weight thresholds from `missingproofs.tex:646, 665`). -/
abbrev AccelOuterStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t m : ℕ)
    (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ)
    (x_out : EuclideanSpace ℝ (Fin d)) : Prop :=
  AccelOuterStepWith accelLam1Weight accelLam2Weight f x t m y_tr Y_tr Z_tr
    M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out x_out

/-- Single outer step `t` using the literal Algorithm 7 (`accelerated_algorithm_full.tex:74, 76`)
`(b_{t+1}, B_t)` lambda-initialization thresholds. -/
abbrev AccelOuterStepLiteral (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t m : ℕ)
    (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ)
    (x_out : EuclideanSpace ℝ (Fin d)) : Prop :=
  AccelOuterStepWith accelLam1WeightLiteral accelLam2WeightLiteral f x t m y_tr Y_tr Z_tr
    M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out x_out

theorem accelOuterStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t m : ℕ)
    (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ)
    (x_out : EuclideanSpace ℝ (Fin d)) :
    AccelOuterStep f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out x_out =
      AccelOuterStepWith accelLam1Weight accelLam2Weight f x t m y_tr Y_tr Z_tr
        M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out x_out := by with_unfolding_all rfl

private lemma accelOuterStepWith_congr {w₁ w₂ : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x' : ℕ → EuclideanSpace ℝ (Fin d)} {t m : ℕ}
    (ht : 1 ≤ t) (hx : ∀ j ≤ t, x j = x' j)
    {y_tr : ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ}
    {x_out : EuclideanSpace ℝ (Fin d)}
    (hstep : AccelOuterStepWith w₁ w₂ f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
      M_out lam₁_out lam₂_out x_out) :
    AccelOuterStepWith w₁ w₂ f x' t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
      M_out lam₁_out lam₂_out x_out := by
  have hmax : ∀ j ≤ max 1 t, x j = x' j := fun j hj ↦ hx j (by omega)
  have hlinV := accelLinVec_congr f (fun j _ hj ↦ hmax j hj)
  have hphi := accelPhi_congr f hmax
  have hphiT := accelPhiTrial_congr f hmax
  obtain ⟨v_tr, L1, L2, k_tr, flag_tr, M_tr, α_tr, x_tr, hL1_0, hL2_0, htr, hfail, hacc, hMo,
    hl1o, hl2o, hxo⟩ := hstep
  refine ⟨v_tr, L1, L2, k_tr, flag_tr, M_tr, α_tr, x_tr, hL1_0, hL2_0, fun r hr ↦ ?_,
    fun r hr ↦ ?_, ?_, hMo, hl1o, hl2o, hxo⟩
  · obtain ⟨hv, hmin, hy, hsub⟩ := htr r hr
    refine ⟨?_, ?_, ?_, hsub⟩
    · rw [hv, hx 0 (Nat.zero_le _), hlinV]
    · rwa [← hphi (L1 r) (L2 r)]
    · rw [hy, hx t le_rfl]
  · obtain ⟨hnot, hm⟩ := hfail r hr
    refine ⟨fun hw ↦ hnot fun w ↦ ?_, hm⟩
    rw [hphiT]; exact hw w
  · intro w; rw [← hphiT]; exact hacc w

theorem accelOuterStepWith_pos_M {w₁ w₂ : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t m : ℕ}
    {y_tr : ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ}
    {x_out : EuclideanSpace ℝ (Fin d)} (hM : 0 < M_in)
    (hstep : AccelOuterStepWith w₁ w₂ f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
      M_out lam₁_out lam₂_out x_out) :
    0 < M_out := by
  obtain ⟨_, _, _, _, _, M_tr, _, _, _, _, htr, _, _, hMo, _⟩ := hstep
  rw [hMo]
  exact accelSubroutineStep_pos_M (half_pos hM) (htr m le_rfl).2.2.2

theorem accelOuterStep_pos_M {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t m : ℕ} {y_tr : ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ} {x_out : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M_in) (hstep : AccelOuterStep f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
      M_out lam₁_out lam₂_out x_out) : 0 < M_out :=
  accelOuterStepWith_pos_M hM hstep

theorem accelOuterStepWith_lam_nonneg_mono {w₁ w₂ : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t m : ℕ} {y_tr : ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ} {x_out : EuclideanSpace ℝ (Fin d)}
    (hw₁ : 0 ≤ w₁ t) (hw₂ : 0 ≤ w₂ t) (hM : 0 < M_in) (hlam₁ : 0 ≤ lam₁_in) (hlam₂ : 0 ≤ lam₂_in)
    (hstep : AccelOuterStepWith w₁ w₂ f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
      M_out lam₁_out lam₂_out x_out) :
    0 ≤ lam₁_out ∧ 0 ≤ lam₂_out ∧ lam₁_in ≤ lam₁_out ∧ lam₂_in ≤ lam₂_out := by
  obtain ⟨_, L1, L2, _, flag_tr, M_tr, _, _, hL1_0, hL2_0, htr, hfail, _, _, hl1o, hl2o, _⟩ :=
    hstep
  have hinv : ∀ r ≤ m, 0 ≤ L1 r ∧ 0 ≤ L2 r ∧ lam₁_in ≤ L1 r ∧ lam₂_in ≤ L2 r := fun r hr ↦ by
    induction r with
    | zero => rw [hL1_0, hL2_0]; exact ⟨hlam₁, hlam₂, le_rfl, le_rfl⟩
    | succ r ih =>
      have ihr := ih (Nat.le_of_lt hr)
      have hMr : 0 < M_tr r :=
        accelSubroutineStep_pos_M (half_pos hM) (htr r (Nat.le_of_lt hr)).2.2.2
      obtain ⟨-, hmatch⟩ := hfail r hr
      cases hfl : flag_tr r <;> simp only [hfl] at hmatch
      · obtain ⟨h1, h2⟩ := hmatch
        have h2_nn : 0 ≤ L2 (r + 1) := by
          rw [h2]; split_ifs <;> [positivity; linarith only [ihr.2.1]]
        have h2_ge : L2 r ≤ L2 (r + 1) := by
          by_cases h0 : L2 r = 0
          · rw [h0]; exact h2_nn
          · rw [h2, ite_eq_right h0]; linarith only [ihr.2.1]
        exact ⟨h1 ▸ ihr.1, h2_nn, h1 ▸ ihr.2.2.1, ihr.2.2.2.trans h2_ge⟩
      · obtain ⟨h2, h1⟩ := hmatch
        have h1_nn : 0 ≤ L1 (r + 1) := by
          rw [h1]; split_ifs
          · have hg := accelGamma_nonneg (dirMatrix (Y_tr r) (Z_tr r))
              (gradDiffMatrix f (Y_tr r) (Z_tr r)) (errorVector (Y_tr r) (Z_tr r) (y_tr r)) hMr.le
            positivity
          · linarith only [ihr.1]
        have h1_ge : L1 r ≤ L1 (r + 1) := by
          by_cases h0 : L1 r = 0
          · rw [h0]; exact h1_nn
          · rw [h1, ite_eq_right h0]; linarith only [ihr.1]
        exact ⟨h1_nn, h2 ▸ ihr.2.1, ihr.2.2.1.trans h1_ge, h2 ▸ ihr.2.2.2⟩
  rw [hl1o, hl2o]; exact hinv m le_rfl

theorem accelOuterStep_lam_nonneg_mono {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t m : ℕ} {y_tr : ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out : ℝ} {x_out : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M_in) (hlam₁ : 0 ≤ lam₁_in) (hlam₂ : 0 ≤ lam₂_in)
    (hstep : AccelOuterStep f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out
      x_out) : 0 ≤ lam₁_out ∧ 0 ≤ lam₂_out ∧ lam₁_in ≤ lam₁_out ∧ lam₂_in ≤ lam₂_out :=
  accelOuterStepWith_lam_nonneg_mono (accelLam1Weight_pos t).le (accelLam2Weight_pos t).le
    hM hlam₁ hlam₂ hstep

private lemma exists_accelOuterStepWith {w₁ w₂ : ℕ → ℝ} {L δ κ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hw₁ : accelLam1Weight t ≤ w₁ t) (hw₂ : accelLam2Weight t ≤ w₂ t)
    {M_in lam₁_in lam₂_in : ℝ} (hM_in : 0 < M_in)
    (hlam₁_in : 0 ≤ lam₁_in) (hlam₂_in : 0 ≤ lam₂_in)
    (hpos_lam : 0 < lam₁_in ∨ 0 < lam₂_in ∨ accelLinVec f x t = 0)
    (hlow_t : accelCumWeight t * f (x t) ≤
      accelPhi f x lam₁_in lam₂_in t
        (accelMinimizer (x 0) (accelLinVec f x t) lam₁_in lam₂_in)) :
    ∃ (m : ℕ) (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
      (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
      (M_out lam₁_out lam₂_out : ℝ) (x_out : EuclideanSpace ℝ (Fin d)),
      (∀ r ≤ m, Y_tr r = (dirPair (y_tr r)).1 ∧ Z_tr r = (dirPair (y_tr r)).2) ∧
      AccelOuterStepWith w₁ w₂ f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
        M_out lam₁_out lam₂_out x_out := by
  classical
  let ℓ₁ := accelLinVec f x t
  let B1 := accelCumWeight (t + 1)
  have hB1_pos : 0 < B1 := accelCumWeight_pos (Nat.succ_pos t)
  have hw₁_pos : 0 < w₁ t := lt_of_lt_of_le (accelLam1Weight_pos t) hw₁
  have hw₂_pos : 0 < w₂ t := lt_of_lt_of_le (accelLam2Weight_pos t) hw₂
  have hex_sub : ∀ y : EuclideanSpace ℝ (Fin d),
      ∃ k flag M_out α x_plus,
        AccelSubroutineStep f (dirPair y).1 (dirPair y).2 y (M_in / 2) k flag M_out α x_plus :=
    fun y ↦ exists_accelSubroutineStep hf hN (hκ y).1 (hP y) (half_pos hM_in)
  choose subK subFlag subM subAlpha subX hsub using hex_sub
  let vOf : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun l1 l2 ↦ accelMinimizer (x 0) ℓ₁ l1 l2
  let yOf : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun l1 l2 ↦
    (1 - accelMixBeta t) • x t + accelMixBeta t • vOf l1 l2
  have hlow_of : ∀ l1 l2, lam₁_in ≤ l1 → lam₂_in ≤ l2 →
      accelCumWeight t * f (x t) ≤ accelPhi f x l1 l2 t (vOf l1 l2) := fun l1 l2 h1 h2 ↦ by
    have hv0 : IsMinOn (accelPhi f x lam₁_in lam₂_in t) Set.univ
        (accelMinimizer (x 0) ℓ₁ lam₁_in lam₂_in) :=
      isMinOn_accelObj (x 0) (accelLinConst f x t) ℓ₁ hlam₁_in hlam₂_in hpos_lam
    exact hlow_t.trans ((hv0 (Set.mem_univ (vOf l1 l2))).trans
      (accelPhi_mono_lam f x h1 h2 t (vOf l1 l2)))
  let stepLam : ℝ × ℝ → ℝ × ℝ := fun p ↦
    let l1 := p.1; let l2 := p.2
    let y := yOf l1 l2
    let Y := (dirPair y).1; let Z := (dirPair y).2
    let flag := subFlag y; let M_next := subM y; let α := subAlpha y; let x_next := subX y
    if ∀ w, B1 * f x_next ≤ accelPhiTrial f x t x_next l1 l2 w then (l1, l2)
    else match flag with
      | .largeStep => (l1, if l2 = 0 then w₂ t * M_next else 2 * l2)
      | .smallStep =>
          (if l1 = 0 then w₁ t * M_next *
              (accelGamma (dirMatrix Y Z) (gradDiffMatrix f Y Z) (errorVector Y Z y) M_next +
                ‖(dirMatrix Y Z).toEuclideanLin α‖)
            else 2 * l1, l2)
  let lamPair : ℕ → ℝ × ℝ := Nat.rec (lam₁_in, lam₂_in) (fun _ p ↦ stepLam p)
  let L1 : ℕ → ℝ := fun r ↦ (lamPair r).1
  let L2 : ℕ → ℝ := fun r ↦ (lamPair r).2
  let v_tr : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ vOf (L1 r) (L2 r)
  let y_tr : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ yOf (L1 r) (L2 r)
  let Y_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun r ↦ (dirPair (y_tr r)).1
  let Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun r ↦ (dirPair (y_tr r)).2
  let k_tr : ℕ → ℕ := fun r ↦ subK (y_tr r)
  let flag_tr : ℕ → AccelExitFlag := fun r ↦ subFlag (y_tr r)
  let M_tr : ℕ → ℝ := fun r ↦ subM (y_tr r)
  let α_tr : ℕ → EuclideanSpace ℝ (Fin N) := fun r ↦ subAlpha (y_tr r)
  let x_tr : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ subX (y_tr r)
  have hsub_tr : ∀ r, AccelSubroutineStep f (Y_tr r) (Z_tr r) (y_tr r) (M_in / 2)
      (k_tr r) (flag_tr r) (M_tr r) (α_tr r) (x_tr r) := fun r ↦ hsub (y_tr r)
  have hM_tr_pos : ∀ r, 0 < M_tr r := fun r ↦
    accelSubroutineStep_pos_M (half_pos hM_in) (hsub_tr r)
  have hinv : ∀ r, 0 ≤ L1 r ∧ 0 ≤ L2 r ∧ lam₁_in ≤ L1 r ∧ lam₂_in ≤ L2 r ∧
      (0 < L1 r ∨ 0 < L2 r ∨ ℓ₁ = 0) := fun r ↦ by
    induction r with
    | zero => exact ⟨hlam₁_in, hlam₂_in, le_rfl, le_rfl, hpos_lam⟩
    | succ r ih =>
      obtain ⟨hl1, hl2, hl1_in, hl2_in, hpos_r⟩ := ih
      change 0 ≤ (stepLam (lamPair r)).1 ∧ 0 ≤ (stepLam (lamPair r)).2 ∧
        lam₁_in ≤ (stepLam (lamPair r)).1 ∧ lam₂_in ≤ (stepLam (lamPair r)).2 ∧
        (0 < (stepLam (lamPair r)).1 ∨ 0 < (stepLam (lamPair r)).2 ∨ ℓ₁ = 0)
      by_cases hacc : ∀ w, B1 * f (x_tr r) ≤ accelPhiTrial f x t (x_tr r) (L1 r) (L2 r) w
      · have hp : stepLam (lamPair r) = (L1 r, L2 r) := by
          dsimp only [stepLam]; exact ite_eq_left hacc
        rw [hp]
        exact ⟨hl1, hl2, hl1_in, hl2_in, hpos_r⟩
      · have hMr : 0 < M_tr r := hM_tr_pos r
        have hmin_r : IsMinOn (accelPhi f x (L1 r) (L2 r) t) Set.univ (v_tr r) :=
          isMinOn_accelObj (x 0) (accelLinConst f x t) ℓ₁ hl1 hl2 hpos_r
        have hlow_r : accelCumWeight t * f (x t) ≤ accelPhi f x (L1 r) (L2 r) t (v_tr r) :=
          hlow_of (L1 r) (L2 r) hl1_in hl2_in
        have hp : stepLam (lamPair r) = match flag_tr r with
            | .largeStep => (L1 r, if L2 r = 0 then w₂ t * M_tr r else 2 * L2 r)
            | .smallStep =>
                (if L1 r = 0 then w₁ t * M_tr r *
                    (accelGamma (dirMatrix (Y_tr r) (Z_tr r)) (gradDiffMatrix f (Y_tr r) (Z_tr r))
                      (errorVector (Y_tr r) (Z_tr r) (y_tr r)) (M_tr r) +
                      ‖(dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r)‖)
                  else 2 * L1 r, L2 r) := by
          dsimp only [stepLam]; exact ite_eq_right hacc
        rw [hp]
        cases hfl : flag_tr r <;> dsimp only
        · have h2_pos : 0 < if L2 r = 0 then w₂ t * M_tr r else 2 * L2 r := by
            split_ifs with hl20
            · exact mul_pos hw₂_pos hMr
            · exact mul_pos zero_lt_two (lt_of_le_of_ne hl2 (Ne.symm hl20))
          have h2_ge : L2 r ≤ if L2 r = 0 then w₂ t * M_tr r else 2 * L2 r := by
            split_ifs with hl20
            · rw [hl20]; positivity
            · linarith only [hl2]
          exact ⟨hl1, h2_pos.le, hl1_in, hl2_in.trans h2_ge, Or.inr (Or.inl h2_pos)⟩
        · have hsmall : IsAccelSmallStep f (dirMatrix (Y_tr r) (Z_tr r))
              (gradDiffMatrix f (Y_tr r) (Z_tr r)) (errorVector (Y_tr r) (Z_tr r) (y_tr r))
              (M_tr r) (y_tr r) (α_tr r) := by
            have ha := (hsub_tr r).2.2.2.1; rwa [hfl, AccelExitFlag.accepts_smallStep] at ha
          have hx_eq : x_tr r = y_tr r + (dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r) :=
            (hsub_tr r).2.1
          set gam_sum := accelGamma (dirMatrix (Y_tr r) (Z_tr r))
            (gradDiffMatrix f (Y_tr r) (Z_tr r))
            (errorVector (Y_tr r) (Z_tr r) (y_tr r)) (M_tr r) +
            ‖(dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r)‖
          have hgam_nn : 0 ≤ gam_sum := by
            have hg := accelGamma_nonneg (dirMatrix (Y_tr r) (Z_tr r))
              (gradDiffMatrix f (Y_tr r) (Z_tr r))
              (errorVector (Y_tr r) (Z_tr r) (y_tr r)) hMr.le
            positivity
          set thr₁ := w₁ t * M_tr r * gam_sum
          have hthr_gt : L1 r < thr₁ := by
            by_contra hle
            have hbase : accelLam1Weight t * M_tr r * gam_sum ≤ L1 r :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw₁ hMr.le)
                hgam_nn).trans (not_lt.mp hle)
            exact hacc fun w ↦ recursion_phi_step_trial hf.differentiable hf_conv hl1 hl2
              le_rfl le_rfl hMr hmin_r hlow_r rfl hx_eq (Or.inr ⟨hsmall, hbase⟩) w
          have h1_pos : 0 < if L1 r = 0 then thr₁ else 2 * L1 r := by
            split_ifs with hl10
            · simpa [hl10] using hthr_gt
            · exact mul_pos zero_lt_two (lt_of_le_of_ne hl1 (Ne.symm hl10))
          have h1_ge : L1 r ≤ if L1 r = 0 then thr₁ else 2 * L1 r := by
            split_ifs with hl10
            · rw [hl10]; exact (hl10 ▸ hthr_gt).le
            · linarith only [hl1]
          exact ⟨h1_pos.le, hl2, hl1_in.trans h1_ge, hl2_in, Or.inl h1_pos⟩
  let Accepts : ℕ → Prop := fun r ↦
    ∀ w, B1 * f (x_tr r) ≤ accelPhiTrial f x t (x_tr r) (L1 r) (L2 r) w
  have hex_acc : ∃ m : ℕ, Accepts m := by
    by_contra hno
    have hfail_all : ∀ r, ¬ Accepts r := fun r hr ↦ hno ⟨r, hr⟩
    have hstep_match : ∀ r,
        match flag_tr r with
        | .largeStep =>
            L1 (r + 1) = L1 r ∧
            L2 (r + 1) = if L2 r = 0 then w₂ t * M_tr r else 2 * L2 r
        | .smallStep =>
            L2 (r + 1) = L2 r ∧
            L1 (r + 1) = if L1 r = 0 then
              w₁ t * M_tr r *
                (accelGamma (dirMatrix (Y_tr r) (Z_tr r)) (gradDiffMatrix f (Y_tr r) (Z_tr r))
                  (errorVector (Y_tr r) (Z_tr r) (y_tr r)) (M_tr r) +
                  ‖(dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r)‖)
            else 2 * L1 r := fun r ↦ by
      have hfail_r : ¬ ∀ w, B1 * f (x_tr r) ≤ accelPhiTrial f x t (x_tr r) (L1 r) (L2 r) w :=
        hfail_all r
      change (match flag_tr r with | .largeStep => _ | .smallStep => _)
      have h1 : L1 (r + 1) = (stepLam (lamPair r)).1 := rfl
      have h2 : L2 (r + 1) = (stepLam (lamPair r)).2 := rfl
      rw [h1, h2]
      dsimp only [stepLam]
      rw [ite_eq_right hfail_r]
      cases hfl : flag_tr r <;> simp [flag_tr, hfl, L1, L2, Y_tr, Z_tr, y_tr, M_tr, α_tr]
    have hmono1 : ∀ i j, i ≤ j → L1 i ≤ L1 j := fun i j hij ↦ by
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih =>
        refine ih.trans ?_
        have hs := hstep_match k
        cases hfl : flag_tr k <;> simp only [hfl] at hs
        · exact hs.1.symm.le
        · by_cases h0 : L1 k = 0
          · rw [h0]; exact (hinv (k + 1)).1
          · rw [hs.2, ite_eq_right h0]; linarith only [(hinv k).1]
    have hmono2 : ∀ i j, i ≤ j → L2 i ≤ L2 j := fun i j hij ↦ by
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih =>
        refine ih.trans ?_
        have hs := hstep_match k
        cases hfl : flag_tr k <;> simp only [hfl] at hs
        · by_cases h0 : L2 k = 0
          · rw [h0]; exact (hinv (k + 1)).2.1
          · rw [hs.2, ite_eq_right h0]; linarith only [(hinv k).2.1]
        · exact hs.1.symm.le
    let R_v : ℝ :=
      (if 0 < lam₁_in then ‖ℓ₁‖ / lam₁_in else 0) +
        (if 0 < lam₂_in then Real.sqrt (2 * ‖ℓ₁‖ / lam₂_in) else 0)
    have hR_v_nn : 0 ≤ R_v := by dsimp only [R_v]; split_ifs <;> positivity
    have hv_bd : ∀ r, ‖v_tr r - x 0‖ ≤ R_v := fun r ↦ by
      have hnr : ‖v_tr r - x 0‖ = accelRadius ℓ₁ (L1 r) (L2 r) :=
        accelMinimizer_norm_sub (x 0) ℓ₁ (hinv r).1 (hinv r).2.1
      rw [hnr]
      rcases hpos_lam with h1 | h2 | h0
      · have hL1 : 0 < L1 r := lt_of_lt_of_le h1 (hinv r).2.2.1
        have hle1 : accelRadius ℓ₁ (L1 r) (L2 r) ≤ ‖ℓ₁‖ / L1 r :=
          accelRadius_le_div ℓ₁ hL1 (hinv r).2.1
        have hle2 : ‖ℓ₁‖ / L1 r ≤ ‖ℓ₁‖ / lam₁_in :=
          div_le_div_of_nonneg_left (norm_nonneg _) h1 (hinv r).2.2.1
        have hRv : ‖ℓ₁‖ / lam₁_in ≤ R_v := by
          dsimp only [R_v]; rw [ite_eq_left h1]
          linarith only [show 0 ≤ if 0 < lam₂_in then Real.sqrt (2 * ‖ℓ₁‖ / lam₂_in) else 0 by
            split_ifs <;> positivity]
        exact hle1.trans (hle2.trans hRv)
      · have hL2 : 0 < L2 r := lt_of_lt_of_le h2 (hinv r).2.2.2.1
        have hle1 : accelRadius ℓ₁ (L1 r) (L2 r) ≤ Real.sqrt (2 * ‖ℓ₁‖ / L2 r) :=
          accelRadius_le_sqrt ℓ₁ (hinv r).1 hL2
        have hle2 : Real.sqrt (2 * ‖ℓ₁‖ / L2 r) ≤ Real.sqrt (2 * ‖ℓ₁‖ / lam₂_in) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) h2 (hinv r).2.2.2.1)
        have hRv : Real.sqrt (2 * ‖ℓ₁‖ / lam₂_in) ≤ R_v := by
          dsimp only [R_v]; rw [ite_eq_left h2]
          linarith only [show 0 ≤ if 0 < lam₁_in then ‖ℓ₁‖ / lam₁_in else 0 by
            split_ifs <;> positivity]
        exact hle1.trans (hle2.trans hRv)
      · rw [show ℓ₁ = 0 from h0, accelRadius_eq_zero_of_ell_eq_zero (hinv r).1 (hinv r).2.1]
        exact hR_v_nn
    let R_y : ℝ := ‖x t - x 0‖ + R_v
    have hy_bd : ∀ r, ‖y_tr r - x 0‖ ≤ R_y := fun r ↦ by
      have hβ := accelMixBeta_mem_Icc t
      have hdecomp : y_tr r - x 0 =
          (1 - accelMixBeta t) • (x t - x 0) + accelMixBeta t • (v_tr r - x 0) := by
        change yOf (L1 r) (L2 r) - x 0 = _
        dsimp only [yOf]; module
      rw [hdecomp]
      calc ‖(1 - accelMixBeta t) • (x t - x 0) + accelMixBeta t • (v_tr r - x 0)‖
          ≤ ‖(1 - accelMixBeta t) • (x t - x 0)‖ + ‖accelMixBeta t • (v_tr r - x 0)‖ :=
            norm_add_le _ _
        _ = (1 - accelMixBeta t) * ‖x t - x 0‖ + accelMixBeta t * ‖v_tr r - x 0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ.2),
              Real.norm_of_nonneg hβ.1]
        _ ≤ 1 * ‖x t - x 0‖ + 1 * R_v := add_le_add
            (mul_le_mul_of_nonneg_right (by linarith only [hβ.1]) (norm_nonneg _))
            (mul_le_mul hβ.2 (hv_bd r) (norm_nonneg _) zero_le_one)
        _ = R_y := by ring
    let H_max : ℝ := ‖hessianMatrix f (x 0)‖ + L * R_y
    have hH_bd : ∀ r, ‖hessianMatrix f (y_tr r)‖ ≤ H_max := fun r ↦ by
      have htri : ‖hessianMatrix f (y_tr r)‖ ≤
          ‖hessianMatrix f (y_tr r) - hessianMatrix f (x 0)‖ + ‖hessianMatrix f (x 0)‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (hessianMatrix f (y_tr r) - hessianMatrix f (x 0)) (hessianMatrix f (x 0))
      have hlip := (hessianMatrix_sub_norm_le hf (y_tr r) (x 0)).trans
        (mul_le_mul_of_nonneg_left (hy_bd r) hf.nonneg)
      linarith only [htri, hlip]
    let M_max : ℝ := max M_in (4 * L)
    have hM_max_pos : 0 < M_max := lt_of_lt_of_le hM_in (le_max_left _ _)
    have hM_bd : ∀ r, M_tr r ≤ M_max := fun r ↦ by
      have hb := accelSubroutineStep_bound hf hN (hκ (y_tr r)).1 (hP (y_tr r))
        (half_pos hM_in) (hsub_tr r)
      have hmax_eq : max (2 * (M_in / 2)) (4 * L) = M_max := by
        dsimp only [M_max]; rw [show 2 * (M_in / 2) = M_in by ring]
      exact (hmax_eq ▸ hb).le
    let B₂ : ℝ := w₂ t * M_max
    have hL_nn : 0 ≤ L := hf.nonneg
    have hδ : 0 ≤ δ := (hε (x 0)).1
    have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans (hκ (x 0)).2
    have hH_max_nn : 0 ≤ H_max := (norm_nonneg _).trans (hH_bd 0)
    let B₁ : ℝ := w₁ t * (1 + 4 / (Real.sqrt 3 - 1)) * κ *
      ((3 / 2) * M_max * δ + 2 * ((L / 2) * δ + H_max))
    have hsqrt_gt1 : 0 < Real.sqrt 3 - 1 := by
      have h : (1 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith only [h]
    have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
    have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
    have hlow_r : ∀ r, accelCumWeight t * f (x t) ≤ accelPhi f x (L1 r) (L2 r) t (v_tr r) :=
      fun r ↦ hlow_of (L1 r) (L2 r) (hinv r).2.2.1 (hinv r).2.2.2.1
    let P₁ : ℕ → Prop := fun r ↦ flag_tr r = .smallStep
    let P₂ : ℕ → Prop := fun r ↦ flag_tr r = .largeStep
    have hP₂_bd : ∀ r, P₂ r → L2 r ≤ B₂ := fun r hr ↦ by
      have hmin_r : IsMinOn (accelPhi f x (L1 r) (L2 r) t) Set.univ (v_tr r) :=
        isMinOn_accelObj (x 0) (accelLinConst f x t) ℓ₁ (hinv r).1 (hinv r).2.1
          (hinv r).2.2.2.2
      have hlarge :
          IsAccelLargeStep f (dirMatrix (Y_tr r) (Z_tr r)) (M_tr r) (y_tr r) (α_tr r) := by
        have ha := (hsub_tr r).2.2.2.1; change (flag_tr r).Accepts _ _ _ _ _ _ _ at ha
        rwa [show flag_tr r = .largeStep from hr, AccelExitFlag.accepts_largeStep] at ha
      have hx_eq : x_tr r = y_tr r + (dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r) :=
        (hsub_tr r).2.1
      have hlt : L2 r < w₂ t * M_tr r := by
        by_contra hge
        have hbase : accelLam2Weight t * M_tr r ≤ L2 r :=
          (mul_le_mul_of_nonneg_right hw₂ (hM_tr_pos r).le).trans (not_lt.mp hge)
        exact hfail_all r fun w ↦ recursion_phi_step_trial hf.differentiable hf_conv
          (hinv r).1 (hinv r).2.1 le_rfl le_rfl (hM_tr_pos r)
          (G := gradDiffMatrix f (Y_tr r) (Z_tr r)) (ε := errorVector (Y_tr r) (Z_tr r) (y_tr r))
          hmin_r (hlow_r r) rfl hx_eq (Or.inl ⟨hlarge, hbase⟩) w
      have hthr_le : w₂ t * M_tr r ≤ B₂ :=
        mul_le_mul_of_nonneg_left (hM_bd r) hw₂_pos.le
      exact hlt.le.trans hthr_le
    have hP₁_bd : ∀ r, P₁ r → L1 r ≤ B₁ := fun r hr ↦ by
      have hmin_r : IsMinOn (accelPhi f x (L1 r) (L2 r) t) Set.univ (v_tr r) :=
        isMinOn_accelObj (x 0) (accelLinConst f x t) ℓ₁ (hinv r).1 (hinv r).2.1
          (hinv r).2.2.2.2
      have hsmall : IsAccelSmallStep f (dirMatrix (Y_tr r) (Z_tr r))
          (gradDiffMatrix f (Y_tr r) (Z_tr r)) (errorVector (Y_tr r) (Z_tr r) (y_tr r))
          (M_tr r) (y_tr r) (α_tr r) := by
        have ha := (hsub_tr r).2.2.2.1; change (flag_tr r).Accepts _ _ _ _ _ _ _ at ha
        rwa [show flag_tr r = .smallStep from hr, AccelExitFlag.accepts_smallStep] at ha
      have hx_eq : x_tr r = y_tr r + (dirMatrix (Y_tr r) (Z_tr r)).toEuclideanLin (α_tr r) :=
        (hsub_tr r).2.1
      set D := dirMatrix (Y_tr r) (Z_tr r)
      set G := gradDiffMatrix f (Y_tr r) (Z_tr r)
      set ε := errorVector (Y_tr r) (Z_tr r) (y_tr r)
      set γ := accelGamma D G ε (M_tr r)
      have hMr_pos : 0 < M_tr r := hM_tr_pos r
      have hγ_nn : 0 ≤ γ := accelGamma_nonneg D G ε hMr_pos.le
      have hlt : L1 r < w₁ t * M_tr r * (γ + ‖D.toEuclideanLin (α_tr r)‖) := by
        by_contra hge
        have hbase : accelLam1Weight t * M_tr r * (γ + ‖D.toEuclideanLin (α_tr r)‖) ≤ L1 r :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw₁ hMr_pos.le)
            (by positivity)).trans (not_lt.mp hge)
        exact hfail_all r fun w ↦ recursion_phi_step_trial hf.differentiable hf_conv
          (hinv r).1 (hinv r).2.1 le_rfl le_rfl hMr_pos hmin_r (hlow_r r) rfl hx_eq
          (Or.inr ⟨hsmall, hbase⟩) w
      have hD_unit : IsUnit (Dᵀ * D) := (hκ (y_tr r)).1
      have hD_pos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _)
        (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD_unit).symm
      have hstep_le := ((isAccelSmallStep_iff).mp hsmall).2.2
      have hsum_γ : γ + ‖D.toEuclideanLin (α_tr r)‖ ≤ (1 + 4 / (Real.sqrt 3 - 1)) * γ := by
        linarith only [hstep_le, show (1 + 4 / (Real.sqrt 3 - 1)) * γ =
          γ + 4 * γ / (Real.sqrt 3 - 1) by ring]
      have hsec_div : ‖(1 - gramProj D) * G‖ / ‖D‖ ≤ (L / 2) * δ + H_max := by
        have h1 := norm_one_sub_gramProj_mul_gradDiffMatrix_div_le hf hN hD_unit (y_tr r)
          (hε (y_tr r))
        have hproj_bd : ‖(1 - gramProj D) * hessianMatrix f (y_tr r) * gramProj D‖ ≤ H_max := by
          have hP1 := l2_opNorm_one_sub_gramProj_le_one hD_unit
          have hP2 := l2_opNorm_gramProj_le_one hD_unit
          calc ‖(1 - gramProj D) * hessianMatrix f (y_tr r) * gramProj D‖
              ≤ ‖(1 - gramProj D) * hessianMatrix f (y_tr r)‖ * ‖gramProj D‖ :=
                l2_opNorm_mul_le _ _
            _ ≤ (‖1 - gramProj D‖ * ‖hessianMatrix f (y_tr r)‖) * ‖gramProj D‖ :=
                mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
            _ ≤ (1 * H_max) * 1 :=
                mul_le_mul (mul_le_mul hP1 (hH_bd r) (norm_nonneg _) zero_le_one) hP2
                  (norm_nonneg _) (by linarith only [hH_max_nn])
            _ = H_max := by ring
        linarith only [h1, hproj_bd]
      have hMγ_le : M_tr r * γ ≤ κ * ((3 / 2) * M_max * δ + 2 * ((L / 2) * δ + H_max)) := by
        have hε_div : ‖ε‖ / ‖D‖ ≤ δ := (div_le_iff₀ hD_pos).mpr (hε (y_tr r)).2
        have heq : M_tr r * γ = condNumber D * ((3 / 2) * M_tr r * (‖ε‖ / ‖D‖) +
            2 * (‖(1 - gramProj D) * G‖ / ‖D‖)) := by
          dsimp only [γ]; rw [accelGamma_def]; field_simp [hD_pos.ne', hMr_pos.ne']
        have hinner_le : (3 / 2) * M_tr r * (‖ε‖ / ‖D‖) + 2 * (‖(1 - gramProj D) * G‖ / ‖D‖) ≤
            (3 / 2) * M_max * δ + 2 * ((L / 2) * δ + H_max) := by
          have hm1 : (3 / 2) * M_tr r * (‖ε‖ / ‖D‖) ≤ (3 / 2) * M_max * δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd r) (by norm_num)) hε_div
              (div_nonneg (norm_nonneg _) hD_pos.le) (by positivity)
          linarith only [hm1, hsec_div]
        have hinner_nn : 0 ≤ (3 / 2) * M_tr r * (‖ε‖ / ‖D‖) +
            2 * (‖(1 - gramProj D) * G‖ / ‖D‖) := by positivity
        rw [heq]
        exact mul_le_mul (hκ (y_tr r)).2 hinner_le hinner_nn hκ_nn
      have hthr_le : w₁ t * M_tr r * (γ + ‖D.toEuclideanLin (α_tr r)‖) ≤ B₁ := by
        calc w₁ t * M_tr r * (γ + ‖D.toEuclideanLin (α_tr r)‖)
            ≤ w₁ t * M_tr r * ((1 + 4 / (Real.sqrt 3 - 1)) * γ) :=
              mul_le_mul_of_nonneg_left hsum_γ (by positivity)
          _ = w₁ t * (1 + 4 / (Real.sqrt 3 - 1)) * (M_tr r * γ) := by ring
          _ ≤ w₁ t * (1 + 4 / (Real.sqrt 3 - 1)) *
                (κ * ((3 / 2) * M_max * δ + 2 * ((L / 2) * δ + H_max))) :=
              mul_le_mul_of_nonneg_left hMγ_le (by positivity)
          _ = B₁ := by dsimp only [B₁]; ring
      exact hlt.le.trans hthr_le
    have hK₁ : ∃ K₁ : ℕ, ∀ n, ((Finset.range n).filter P₁).card ≤ K₁ := by
      by_cases hex1 : ∃ r, P₁ r
      · let r₁ := Nat.find hex1
        have hr₁ : P₁ r₁ := Nat.find_spec hex1
        have hstep₁ := hstep_match r₁
        dsimp only [P₁] at hr₁; rw [hr₁] at hstep₁
        have hc₁ : 0 < L1 (r₁ + 1) := by
          by_cases h0 : L1 r₁ = 0
          · rw [hstep₁.2, ite_eq_left h0]
            have hnot := hfail_all r₁
            have hsmall : IsAccelSmallStep f (dirMatrix (Y_tr r₁) (Z_tr r₁))
                (gradDiffMatrix f (Y_tr r₁) (Z_tr r₁))
                (errorVector (Y_tr r₁) (Z_tr r₁) (y_tr r₁)) (M_tr r₁) (y_tr r₁) (α_tr r₁) := by
              have ha := (hsub_tr r₁).2.2.2.1; change (flag_tr r₁).Accepts _ _ _ _ _ _ _ at ha
              rwa [hr₁, AccelExitFlag.accepts_smallStep] at ha
            have hmin_r := isMinOn_accelObj (x 0) (accelLinConst f x t) ℓ₁
              (hinv r₁).1 (hinv r₁).2.1 (hinv r₁).2.2.2.2
            set gam₁ := accelGamma (dirMatrix (Y_tr r₁) (Z_tr r₁))
                (gradDiffMatrix f (Y_tr r₁) (Z_tr r₁))
                (errorVector (Y_tr r₁) (Z_tr r₁) (y_tr r₁)) (M_tr r₁) +
                ‖(dirMatrix (Y_tr r₁) (Z_tr r₁)).toEuclideanLin (α_tr r₁)‖
            have hg_nn : 0 ≤ gam₁ := by
              have hg := accelGamma_nonneg (dirMatrix (Y_tr r₁) (Z_tr r₁))
                (gradDiffMatrix f (Y_tr r₁) (Z_tr r₁))
                (errorVector (Y_tr r₁) (Z_tr r₁) (y_tr r₁)) (hM_tr_pos r₁).le
              positivity
            by_contra hle0
            have hbase : accelLam1Weight t * M_tr r₁ * gam₁ ≤ L1 r₁ := by
              rw [h0]
              exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw₁ (hM_tr_pos r₁).le)
                hg_nn).trans (not_lt.mp hle0)
            exact hnot fun w ↦ recursion_phi_step_trial hf.differentiable hf_conv
              (hinv r₁).1 (hinv r₁).2.1 le_rfl le_rfl (hM_tr_pos r₁) hmin_r (hlow_r r₁) rfl
              (hsub_tr r₁).2.1 (Or.inr ⟨hsmall, hbase⟩) w
          · rw [hstep₁.2, ite_eq_right h0]
            exact mul_pos zero_lt_two (lt_of_le_of_ne (hinv r₁).1 (Ne.symm h0))
        obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt (B₁ / L1 (r₁ + 1)) (by norm_num : (1 : ℝ) < 2)
        have hKB₁ : B₁ < (2 : ℝ) ^ K₁ * L1 (r₁ + 1) := (div_lt_iff₀ hc₁).mp hK₁
        refine ⟨K₁ + 1, fun n ↦ card_filter_doubling_le hc₁ hKB₁ hmono1
          (fun r hr ↦ Nat.find_min' hex1 hr) (fun r hr _ ↦ hmono1 (r₁ + 1) r hr)
          (fun r hr hPr ↦ ?_) hP₁_bd n⟩
        have hsr := hstep_match r; dsimp only [P₁] at hPr; rw [hPr] at hsr
        rw [hsr.2, ite_eq_right (lt_of_lt_of_le hc₁ (hmono1 (r₁ + 1) r hr)).ne']
      · refine ⟨0, fun n ↦ ?_⟩
        rw [Finset.filter_eq_empty_iff.mpr (fun r _ hr ↦ hex1 ⟨r, hr⟩), Finset.card_empty]
    have hK₂ : ∃ K₂ : ℕ, ∀ n, ((Finset.range n).filter P₂).card ≤ K₂ := by
      by_cases hex2 : ∃ r, P₂ r
      · let r₂ := Nat.find hex2
        have hr₂ : P₂ r₂ := Nat.find_spec hex2
        have hstep₂ := hstep_match r₂
        dsimp only [P₂] at hr₂; rw [hr₂] at hstep₂
        have hc₂ : 0 < L2 (r₂ + 1) := by
          rw [hstep₂.2]; split_ifs with h0
          · exact mul_pos hw₂_pos (hM_tr_pos r₂)
          · exact mul_pos zero_lt_two (lt_of_le_of_ne (hinv r₂).2.1 (Ne.symm h0))
        obtain ⟨K₂, hK₂⟩ := pow_unbounded_of_one_lt (B₂ / L2 (r₂ + 1)) (by norm_num : (1 : ℝ) < 2)
        have hKB₂ : B₂ < (2 : ℝ) ^ K₂ * L2 (r₂ + 1) := (div_lt_iff₀ hc₂).mp hK₂
        refine ⟨K₂ + 1, fun n ↦ card_filter_doubling_le hc₂ hKB₂ hmono2
          (fun r hr ↦ Nat.find_min' hex2 hr) (fun r hr _ ↦ hmono2 (r₂ + 1) r hr)
          (fun r hr hPr ↦ ?_) hP₂_bd n⟩
        have hsr := hstep_match r; dsimp only [P₂] at hPr; rw [hPr] at hsr
        rw [hsr.2, ite_eq_right (lt_of_lt_of_le hc₂ (hmono2 (r₂ + 1) r hr)).ne']
      · refine ⟨0, fun n ↦ ?_⟩
        rw [Finset.filter_eq_empty_iff.mpr (fun r _ hr ↦ hex2 ⟨r, hr⟩), Finset.card_empty]
    obtain ⟨K₁, hK₁⟩ := hK₁
    obtain ⟨K₂, hK₂⟩ := hK₂
    let n : ℕ := K₁ + K₂ + 1
    have hsplit_sub : Finset.range n ⊆ (Finset.range n).filter P₁ ∪ (Finset.range n).filter P₂ := by
      intro r hr
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      cases hfl : flag_tr r
      · exact Or.inr ⟨hr, hfl⟩
      · exact Or.inl ⟨hr, hfl⟩
    have hcard := (Finset.card_le_card hsplit_sub).trans
      ((Finset.card_union_le _ _).trans (add_le_add (hK₁ n) (hK₂ n)))
    rw [Finset.card_range] at hcard
    omega
  let m : ℕ := Nat.find hex_acc
  have hm_acc : Accepts m := Nat.find_spec hex_acc
  refine ⟨m, y_tr, Y_tr, Z_tr, M_tr m, L1 m, L2 m, x_tr m, fun _ _ ↦ ⟨rfl, rfl⟩,
    v_tr, L1, L2, k_tr, flag_tr, M_tr, α_tr, x_tr, rfl, rfl, fun r _ ↦ ?_, fun r hr ↦ ?_,
    hm_acc, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, isMinOn_accelObj (x 0) (accelLinConst f x t) ℓ₁ (hinv r).1 (hinv r).2.1
      (hinv r).2.2.2.2, rfl, hsub_tr r⟩
  · have hfail_r : ¬ Accepts r := Nat.find_min hex_acc hr
    refine ⟨hfail_r, ?_⟩
    have h1 : L1 (r + 1) = (stepLam (lamPair r)).1 := rfl
    have h2 : L2 (r + 1) = (stepLam (lamPair r)).2 := rfl
    rw [h1, h2]
    dsimp only [stepLam]
    rw [ite_eq_right hfail_r]
    cases hfl : flag_tr r <;> simp [flag_tr, hfl, L1, L2, Y_tr, Z_tr, y_tr, M_tr, α_tr]

/-- Finite termination of the inner `(λ_t^{(1)}, λ_t^{(2)})` adjustment loop for `AccelOuterStep`
(`accelerated_algorithm_full.tex:59-81`, using the proved `(b_t, B_{t+1})` weight thresholds). -/
theorem exists_accelOuterStep {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {M_in lam₁_in lam₂_in : ℝ} (hM_in : 0 < M_in)
    (hlam₁_in : 0 ≤ lam₁_in) (hlam₂_in : 0 ≤ lam₂_in)
    (hpos_lam : 0 < lam₁_in ∨ 0 < lam₂_in ∨ accelLinVec f x t = 0)
    (hlow_t : accelCumWeight t * f (x t) ≤
      accelPhi f x lam₁_in lam₂_in t
        (accelMinimizer (x 0) (accelLinVec f x t) lam₁_in lam₂_in)) :
    ∃ (m : ℕ) (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
      (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
      (M_out lam₁_out lam₂_out : ℝ) (x_out : EuclideanSpace ℝ (Fin d)),
      (∀ r ≤ m, Y_tr r = (dirPair (y_tr r)).1 ∧ Z_tr r = (dirPair (y_tr r)).2) ∧
      AccelOuterStep f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in M_out lam₁_out lam₂_out x_out :=
  exists_accelOuterStepWith hf hf_conv hN dirPair hP hε hκ x t le_rfl le_rfl
    hM_in hlam₁_in hlam₂_in hpos_lam hlow_t

/-- Finite termination of the inner adjustment loop for `AccelOuterStepLiteral` (`1 ≤ t`,
using the literal Algorithm 7 (`accelerated_algorithm_full.tex:74, 76`)
`(b_{t+1}, B_t)` thresholds). -/
theorem exists_accelOuterStepLiteral {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t)
    {M_in lam₁_in lam₂_in : ℝ} (hM_in : 0 < M_in)
    (hlam₁_in : 0 ≤ lam₁_in) (hlam₂_in : 0 ≤ lam₂_in)
    (hpos_lam : 0 < lam₁_in ∨ 0 < lam₂_in ∨ accelLinVec f x t = 0)
    (hlow_t : accelCumWeight t * f (x t) ≤
      accelPhi f x lam₁_in lam₂_in t
        (accelMinimizer (x 0) (accelLinVec f x t) lam₁_in lam₂_in)) :
    ∃ (m : ℕ) (y_tr : ℕ → EuclideanSpace ℝ (Fin d))
      (Y_tr Z_tr : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
      (M_out lam₁_out lam₂_out : ℝ) (x_out : EuclideanSpace ℝ (Fin d)),
      (∀ r ≤ m, Y_tr r = (dirPair (y_tr r)).1 ∧ Z_tr r = (dirPair (y_tr r)).2) ∧
      AccelOuterStepLiteral f x t m y_tr Y_tr Z_tr M_in lam₁_in lam₂_in
        M_out lam₁_out lam₂_out x_out :=
  exists_accelOuterStepWith hf hf_conv hN dirPair hP hε hκ x t
    (accelLam1Weight_le_literal ht) (accelLam2Weight_le_literal ht)
    hM_in hlam₁_in hlam₂_in hpos_lam hlow_t


/-- Parameterized multi-step adaptive accelerated Type I trajectory: step `0` runs
`Type1BacktrackStep` with `(M 0)` (`accelerated_algorithm_full.tex:51`), `λ_1^(1) = λ_1^(2) = 0`,
and each step `1 ≤ i < T` executes `AccelOuterStepWith w₁ w₂`. -/
@[expose]
def IsAccelTrajectoryWith (w₁ w₂ : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d))
    (y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
    (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M lam₁ lam₂ : ℕ → ℝ) (T : ℕ) : Prop :=
  Type1BacktrackStep f y₀ z₀ (x 0) (M 0) k₀ (M 1) α₀ (x 1) ∧
  lam₁ 1 = 0 ∧ lam₂ 1 = 0 ∧
  ∀ i : ℕ, 1 ≤ i → i < T →
    AccelOuterStepWith w₁ w₂ f x i (m i) (y_tr i) (Y_tr i) (Z_tr i)
      (M i) (lam₁ i) (lam₂ i) (M (i + 1)) (lam₁ (i + 1)) (lam₂ (i + 1)) (x (i + 1))

/-- Repaired multi-step adaptive accelerated Type I trajectory (Algorithm 7,
using the proved `(b_t, B_{t+1})` weight thresholds `accelLam1Weight`, `accelLam2Weight`). -/
abbrev IsAccelTrajectory (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d))
    (y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
    (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M lam₁ lam₂ : ℕ → ℝ) (T : ℕ) : Prop :=
  IsAccelTrajectoryWith accelLam1Weight accelLam2Weight f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr
    M lam₁ lam₂ T

/-- Literal multi-step adaptive accelerated Type I trajectory using the `(b_{t+1}, B_t)`
weight thresholds printed at `accelerated_algorithm_full.tex:74, 76`. -/
abbrev IsAccelTrajectoryLiteral (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d))
    (y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
    (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M lam₁ lam₂ : ℕ → ℝ) (T : ℕ) : Prop :=
  IsAccelTrajectoryWith accelLam1WeightLiteral accelLam2WeightLiteral f x y₀ z₀ α₀ k₀ m
    y_tr Y_tr Z_tr M lam₁ lam₂ T

theorem isAccelTrajectory_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d))
    (y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
    (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M lam₁ lam₂ : ℕ → ℝ) (T : ℕ) :
    IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T =
      (Type1BacktrackStep f y₀ z₀ (x 0) (M 0) k₀ (M 1) α₀ (x 1) ∧
        lam₁ 1 = 0 ∧ lam₂ 1 = 0 ∧
        ∀ i : ℕ, 1 ≤ i → i < T →
          AccelOuterStep f x i (m i) (y_tr i) (Y_tr i) (Z_tr i)
            (M i) (lam₁ i) (lam₂ i) (M (i + 1)) (lam₁ (i + 1)) (lam₂ (i + 1)) (x (i + 1))) := by
  with_unfolding_all rfl

/-- Strict positivity of `M i` for all `i ≤ T` along an `IsAccelTrajectoryWith`. -/
theorem IsAccelTrajectoryWith.pos_M {w₁ w₂ : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ} (hM₀ : 0 < M 0)
    (htraj : IsAccelTrajectoryWith w₁ w₂ f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i ≤ T, 0 < M i := fun i hi ↦ by
  induction i with
  | zero => exact hM₀
  | succ j ih =>
    rcases j with _ | k
    · rw [htraj.1.2.1]; positivity
    · have hk_lt : k + 1 < T := Nat.lt_of_succ_le hi
      exact accelOuterStepWith_pos_M (ih hk_lt.le)
        (htraj.2.2.2 (k + 1) (Nat.succ_pos k) hk_lt)

/-- Nonnegativity of `lam₁ i` and `lam₂ i` for `1 ≤ i ≤ max 1 T` along `IsAccelTrajectoryWith`. -/
theorem IsAccelTrajectoryWith.nn_lam {w₁ w₂ : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ}
    (hw₁ : ∀ i, 1 ≤ i → i < T → 0 ≤ w₁ i) (hw₂ : ∀ i, 1 ≤ i → i < T → 0 ≤ w₂ i)
    (hM₀ : 0 < M 0)
    (htraj : IsAccelTrajectoryWith w₁ w₂ f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i, 1 ≤ i → i ≤ max 1 T → 0 ≤ lam₁ i ∧ 0 ≤ lam₂ i := fun i hi hiT ↦ by
  induction i, hi using Nat.le_induction with
  | base => rw [htraj.2.1, htraj.2.2.1]; exact ⟨le_rfl, le_rfl⟩
  | succ k hk ih =>
    have hkT : k < T := by omega
    have hnn := ih (le_max_of_le_right hkT.le)
    have hMk := htraj.pos_M hM₀ k hkT.le
    have hlm := accelOuterStepWith_lam_nonneg_mono (hw₁ k hk hkT) (hw₂ k hk hkT) hMk hnn.1 hnn.2
      (htraj.2.2.2 k hk hkT)
    exact ⟨hlm.1, hlm.2.1⟩

/-- Nonnegativity of `lam₁ i` and `lam₂ i` along an `IsAccelTrajectory`. -/
theorem IsAccelTrajectory.nn_lam {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ} (hM₀ : 0 < M 0)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i, 1 ≤ i → i ≤ max 1 T → 0 ≤ lam₁ i ∧ 0 ≤ lam₂ i :=
  IsAccelTrajectoryWith.nn_lam (fun i _ _ ↦ (accelLam1Weight_pos i).le)
    (fun i _ _ ↦ (accelLam2Weight_pos i).le) hM₀ htraj

/-- Monotonicity of `lam₁` and `lam₂` along outer steps `1 ≤ i < T`. -/
theorem IsAccelTrajectoryWith.mono_lam {w₁ w₂ : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ}
    (hw₁ : ∀ i, 1 ≤ i → i < T → 0 ≤ w₁ i) (hw₂ : ∀ i, 1 ≤ i → i < T → 0 ≤ w₂ i)
    (hM₀ : 0 < M 0)
    (htraj : IsAccelTrajectoryWith w₁ w₂ f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i, 1 ≤ i → i < T → lam₁ i ≤ lam₁ (i + 1) ∧ lam₂ i ≤ lam₂ (i + 1) := fun i hi hiT ↦ by
  have hnn := htraj.nn_lam hw₁ hw₂ hM₀ i hi (le_max_of_le_right hiT.le)
  have hMi := htraj.pos_M hM₀ i hiT.le
  have hlm := accelOuterStepWith_lam_nonneg_mono (hw₁ i hi hiT) (hw₂ i hi hiT) hMi hnn.1 hnn.2
    (htraj.2.2.2 i hi hiT)
  exact ⟨hlm.2.2.1, hlm.2.2.2⟩

/-- Monotonicity of `lam₁` and `lam₂` along outer steps of an `IsAccelTrajectory`. -/
theorem IsAccelTrajectory.mono_lam {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ} (hM₀ : 0 < M 0)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i, 1 ≤ i → i < T → lam₁ i ≤ lam₁ (i + 1) ∧ lam₂ i ≤ lam₂ (i + 1) :=
  IsAccelTrajectoryWith.mono_lam (fun i _ _ ↦ (accelLam1Weight_pos i).le)
    (fun i _ _ ↦ (accelLam2Weight_pos i).le) hM₀ htraj

/-- Monotonicity of `lam₁` and `lam₂` along outer steps of an `IsAccelTrajectoryLiteral`. -/
theorem IsAccelTrajectoryLiteral.mono_lam {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ} (hM₀ : 0 < M 0)
    (htraj : IsAccelTrajectoryLiteral f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i, 1 ≤ i → i < T → lam₁ i ≤ lam₁ (i + 1) ∧ lam₂ i ≤ lam₂ (i + 1) :=
  IsAccelTrajectoryWith.mono_lam (fun _ hi _ ↦ (accelLam1WeightLiteral_pos hi).le)
    (fun _ hi _ ↦ (accelLam2WeightLiteral_pos hi).le) hM₀ htraj

/-- Uniform upper bound `M i ≤ max (M 0) (4 * L)` for all `i ≤ T` along `IsAccelTrajectoryWith`. -/
theorem IsAccelTrajectoryWith.M_le_max {w₁ w₂ : ℕ → ℝ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ} (hN : 0 < N) (hM₀ : 0 < M 0)
    (hD₀ : IsUnit ((dirMatrix y₀ z₀)ᵀ * dirMatrix y₀ z₀))
    (hD : ∀ i, 1 ≤ i → i < T → ∀ r ≤ m i,
      IsUnit ((dirMatrix (Y_tr i r) (Z_tr i r))ᵀ * dirMatrix (Y_tr i r) (Z_tr i r)))
    (hP : ∀ i, 1 ≤ i → i < T → ∀ r ≤ m i,
      ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r))
    (htraj : IsAccelTrajectoryWith w₁ w₂ f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    ∀ i ≤ T, M i ≤ max (M 0) (4 * L) := fun i hi ↦ by
  induction i with
  | zero => exact le_max_left _ _
  | succ j ih =>
    rcases j with _ | k
    · by_cases hk0 : k₀ = 1
      · rw [htraj.1.2.1, hk0, Nat.sub_self, pow_zero, one_mul]; exact le_max_left _ _
      · have hk0_ge2 : 2 ≤ k₀ := by have := htraj.1.1; omega
        have hlt := type1BacktrackStep_lt_two_mul_of_two_le hf hD₀ hM₀ hk0_ge2 htraj.1
        exact (hlt.le.trans (by linarith only [hf.nonneg])).trans (le_max_right _ _)
    · have hk_lt : k + 1 < T := Nat.lt_of_succ_le hi
      have hMk_pos : 0 < M (k + 1) := htraj.pos_M hM₀ (k + 1) hk_lt.le
      obtain ⟨_, _, _, _, _, M_tr, _, _, _, _, htr, _, _, hMo, _⟩ :=
        htraj.2.2.2 (k + 1) (Nat.succ_pos k) hk_lt
      have hsub := accelSubroutineStep_bound hf hN (hD (k + 1) (Nat.succ_pos k) hk_lt (m (k + 1))
        le_rfl) (hP (k + 1) (Nat.succ_pos k) hk_lt (m (k + 1)) le_rfl) (half_pos hMk_pos)
        (htr (m (k + 1)) le_rfl).2.2.2
      rw [hMo]
      have hmax_eq : max (2 * (M (k + 1) / 2)) (4 * L) = max (M (k + 1)) (4 * L) := by
        simp [show 2 * (M (k + 1) / 2) = M (k + 1) by ring]
      exact (hmax_eq ▸ hsub).le.trans (max_le (ih hk_lt.le) (le_max_right _ _))

/-- Estimate-sequence invariant (Proposition 14) along `IsAccelTrajectoryWith`. -/
theorem IsAccelTrajectoryWith.recursion_phi {w₁ w₂ : ℕ → ℝ} {L M₁ δ κ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {T : ℕ} (hM₀ : 0 < M 0) (hM₁ : M 1 = M₁)
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ)
    (htraj : IsAccelTrajectoryWith w₁ w₂ f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    let til₁ := accelTilLam1 f (dirMatrix y₀ z₀) (x 0) L δ κ M₁
    let til₂ := accelTilLam2 L M₁
    ∀ i, 1 ≤ i → i ≤ T → ∀ w,
      accelCumWeight i * f (x i) ≤ accelPhi f x (lam₁ i) (lam₂ i) i w ∧
        accelPhi f x (lam₁ i) (lam₂ i) i w ≤
          accelCumWeight i * f w + ((lam₁ i + til₁) / 2) * ‖w - x 0‖ ^ 2 +
            ((lam₂ i + til₂) / 6) * ‖w - x 0‖ ^ 3 := by
  intro til₁ til₂ i hi hiT w
  induction i, hi using Nat.le_induction generalizing w with
  | base =>
    have hM₁_nn : 0 ≤ M₁ := by rw [← hM₁]; exact (htraj.pos_M hM₀ 1 hiT).le
    refine ⟨?_, accelPhi_upper_one hf hP₀ hε₀ hκ₀ hM₁_nn (hM₁ ▸ htraj.1.2.2.1)
      (lam₁ 1) (lam₂ 1) w⟩
    rw [accelPhi_one, accelCumWeight_one, one_mul, htraj.2.1, htraj.2.2.1]; simp
  | succ k hk ih =>
    have hkT : k < T := hiT
    obtain ⟨_, _, _, _, _, _, _, x_tr, _, _, _, _, hacc, _, hl1o, hl2o, hxo⟩ :=
      htraj.2.2.2 k hk hkT
    refine ⟨?_, ?_⟩
    · rw [← accelPhiTrial_eq_accelPhi hk f x (lam₁ (k + 1)) (lam₂ (k + 1)) w, hl1o, hl2o, hxo]
      exact hacc w
    · exact accelPhi_upper_step hk hf.differentiable hf_conv (fun u ↦ (ih hkT.le u).2) w

private structure AccelPrefix (w₁ w₂ : ℕ → ℝ) (d N : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (M₀ : ℝ) (n : ℕ) where
  x : ℕ → EuclideanSpace ℝ (Fin d)
  M : ℕ → ℝ
  lam₁ : ℕ → ℝ
  lam₂ : ℕ → ℝ
  m : ℕ → ℕ
  y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)
  Y_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  k₀ : ℕ
  α₀ : EuclideanSpace ℝ (Fin N)
  hx0 : x 0 = x₀
  hM0 : M 0 = M₀
  htraj : IsAccelTrajectoryWith w₁ w₂ f x (dirPair x₀).1 (dirPair x₀).2 α₀ k₀ m y_tr Y_tr Z_tr
    M lam₁ lam₂ (n + 1)
  hdir : ∀ i, 1 ≤ i → i ≤ n → ∀ r ≤ m i,
    Y_tr i r = (dirPair (y_tr i r)).1 ∧ Z_tr i r = (dirPair (y_tr i r)).2

private def accelPrefixZero (w₁ w₂ : ℕ → ℝ) {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (x₀ : EuclideanSpace ℝ (Fin d))
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hD0 : IsUnit ((dirMatrix (dirPair x₀).1 (dirPair x₀).2)ᵀ *
      dirMatrix (dirPair x₀).1 (dirPair x₀).2))
    {M₀ : ℝ} (hM₀ : 0 < M₀) : AccelPrefix w₁ w₂ d N f x₀ dirPair M₀ 0 :=
  let ex := exists_type1BacktrackStep hf hD0 x₀ hM₀
  { x := fun j ↦ if j = 0 then x₀ else ex.choose_spec.choose_spec.choose_spec.choose
    M := fun j ↦ if j = 0 then M₀ else ex.choose_spec.choose
    lam₁ := fun _ ↦ 0, lam₂ := fun _ ↦ 0, m := fun _ ↦ 0,
    y_tr := fun _ _ ↦ x₀, Y_tr := fun _ _ ↦ (dirPair x₀).1, Z_tr := fun _ _ ↦ (dirPair x₀).2,
    k₀ := ex.choose, α₀ := ex.choose_spec.choose_spec.choose,
    hx0 := rfl, hM0 := rfl,
    htraj := ⟨ex.choose_spec.choose_spec.choose_spec.choose_spec, rfl, rfl, fun _ _ hlt ↦ by omega⟩
    hdir := fun _ _ hle _ _ ↦ by omega }

private def accelPrefixSucc {w₁ w₂ : ℕ → ℝ} {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (hw₁ : ∀ t, 1 ≤ t → accelLam1Weight t ≤ w₁ t)
    (hw₂ : ∀ t, 1 ≤ t → accelLam2Weight t ≤ w₂ t)
    {x₀ : EuclideanSpace ℝ (Fin d)} {M₀ : ℝ} (hM₀ : 0 < M₀) {n : ℕ}
    (p : AccelPrefix w₁ w₂ d N f x₀ dirPair M₀ n) :
    AccelPrefix w₁ w₂ d N f x₀ dirPair M₀ (n + 1) :=
  let t := n + 1
  have hM₀_p : 0 < p.M 0 := by rw [p.hM0]; exact hM₀
  have hP₀_p : ReqProjectorGrad f (dirMatrix (dirPair x₀).1 (dirPair x₀).2) (p.x 0) := by
    rw [p.hx0]; exact hP x₀
  have hε₀_p : ReqBoundedEpsilon (dirMatrix (dirPair x₀).1 (dirPair x₀).2)
      (errorVector (dirPair x₀).1 (dirPair x₀).2 (p.x 0)) δ := by
    rw [p.hx0]; exact hε x₀
  have hM_pos : 0 < p.M t := p.htraj.pos_M hM₀_p t le_rfl
  have hlam_nn := p.htraj.nn_lam
    (fun i hi _ ↦ (lt_of_lt_of_le (accelLam1Weight_pos i) (hw₁ i hi)).le)
    (fun i hi _ ↦ (lt_of_lt_of_le (accelLam2Weight_pos i) (hw₂ i hi)).le)
    hM₀_p t (Nat.succ_pos n) (le_max_right _ _)
  have hpos_lam : 0 < p.lam₁ t ∨ 0 < p.lam₂ t ∨ accelLinVec f p.x t = 0 := by
    by_cases h1 : 0 < p.lam₁ t
    · exact Or.inl h1
    · by_cases h2 : 0 < p.lam₂ t
      · exact Or.inr (Or.inl h2)
      · have hl1_0 : p.lam₁ t = 0 := le_antisymm (not_lt.mp h1) hlam_nn.1
        have hl2_0 : p.lam₂ t = 0 := le_antisymm (not_lt.mp h2) hlam_nn.2
        have hrec := p.htraj.recursion_phi hf hf_conv hM₀_p rfl hP₀_p hε₀_p (hκ x₀)
          t (Nat.succ_pos n) le_rfl
        refine Or.inr (Or.inr (accelLinVec_eq_zero_of_zero_lam_lower
          (c := accelCumWeight t * f (p.x t)) fun w ↦ ?_))
        simpa only [hl1_0, hl2_0] using (hrec w).1
  have hlow_t : accelCumWeight t * f (p.x t) ≤ accelPhi f p.x (p.lam₁ t) (p.lam₂ t) t
      (accelMinimizer (p.x 0) (accelLinVec f p.x t) (p.lam₁ t) (p.lam₂ t)) :=
    (p.htraj.recursion_phi hf hf_conv hM₀_p rfl hP₀_p hε₀_p (hκ x₀) t (Nat.succ_pos n) le_rfl _).1
  let ex := exists_accelOuterStepWith hf hf_conv hN dirPair hP hε hκ p.x t
    (hw₁ t (Nat.succ_pos n)) (hw₂ t (Nat.succ_pos n)) hM_pos hlam_nn.1 hlam_nn.2 hpos_lam hlow_t
  let m_s := ex.choose; let y_s := ex.choose_spec.choose
  let Y_s := ex.choose_spec.choose_spec.choose
  let Z_s := ex.choose_spec.choose_spec.choose_spec.choose
  let M_o := ex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hex5 := ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let l1_o := hex5.choose; let l2_o := hex5.choose_spec.choose
  let x_o := hex5.choose_spec.choose_spec.choose
  have hex_spec := hex5.choose_spec.choose_spec.choose_spec
  { x := fun j ↦ if j = n + 2 then x_o else p.x j
    M := fun j ↦ if j = n + 2 then M_o else p.M j
    lam₁ := fun j ↦ if j = n + 2 then l1_o else p.lam₁ j
    lam₂ := fun j ↦ if j = n + 2 then l2_o else p.lam₂ j
    m := fun i ↦ if i = n + 1 then m_s else p.m i
    y_tr := fun i ↦ if i = n + 1 then y_s else p.y_tr i
    Y_tr := fun i ↦ if i = n + 1 then Y_s else p.Y_tr i
    Z_tr := fun i ↦ if i = n + 1 then Z_s else p.Z_tr i
    k₀ := p.k₀, α₀ := p.α₀,
    hx0 := by simp [p.hx0]
    hM0 := by simp [p.hM0]
    htraj := by
      refine ⟨?_, by simp [p.htraj.2.1], by simp [p.htraj.2.2.1], fun i hi hlt ↦ ?_⟩
      · simp only [ite_eq_right (by omega : (0 : ℕ) ≠ n + 2),
          ite_eq_right (by omega : (1 : ℕ) ≠ n + 2)]
        exact p.htraj.1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · simp only [ite_eq_right hlt'.ne, ite_eq_right (by omega : i ≠ n + 2),
            ite_eq_right (by omega : i + 1 ≠ n + 2)]
          exact accelOuterStepWith_congr hi (fun j hj ↦ (ite_eq_right (by omega : j ≠ n + 2)).symm)
            (p.htraj.2.2.2 i hi hlt')
        · simp only [ite_eq_right (by omega : n + 1 ≠ n + 2)]
          exact accelOuterStepWith_congr hi (fun j hj ↦ (ite_eq_right (by omega : j ≠ n + 2)).symm)
            hex_spec.2
    hdir := fun i hi hle r hr ↦ by
      by_cases heq : i = n + 1
      · subst heq; simp only at hr ⊢; exact hex_spec.1 r hr
      · simp only [ite_eq_right heq] at hr ⊢; exact p.hdir i hi (by omega) r hr }

private lemma exists_isAccelTrajectoryWith {w₁ w₂ : ℕ → ℝ} {L δ κ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (hw₁ : ∀ t, 1 ≤ t → accelLam1Weight t ≤ w₁ t)
    (hw₂ : ∀ t, 1 ≤ t → accelLam2Weight t ≤ w₂ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
      (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (M lam₁ lam₂ : ℕ → ℝ),
      x 0 = x₀ ∧ M 0 = M₀ ∧
      (∀ i, 1 ≤ i → ∀ r ≤ m i,
        Y_tr i r = (dirPair (y_tr i r)).1 ∧ Z_tr i r = (dirPair (y_tr i r)).2) ∧
      ∀ T : ℕ, IsAccelTrajectoryWith w₁ w₂ f x (dirPair x₀).1 (dirPair x₀).2 α₀ k₀ m y_tr
        Y_tr Z_tr M lam₁ lam₂ T := by
  let pref : ∀ n : ℕ, AccelPrefix w₁ w₂ d N f x₀ dirPair M₀ n :=
    Nat.rec (accelPrefixZero w₁ w₂ hf x₀ dirPair (hκ x₀).1 hM₀)
      (fun _ p ↦ accelPrefixSucc hf hf_conv hN dirPair hP hε hκ hw₁ hw₂ hM₀ p)
  have hstab_state : ∀ n q, n ≤ q →
      (∀ j ≤ n + 1, (pref q).x j = (pref n).x j ∧ (pref q).M j = (pref n).M j ∧
        (pref q).lam₁ j = (pref n).lam₁ j ∧ (pref q).lam₂ j = (pref n).lam₂ j) ∧
      (∀ i ≤ n, (pref q).m i = (pref n).m i ∧ (pref q).y_tr i = (pref n).y_tr i ∧
        (pref q).Y_tr i = (pref n).Y_tr i ∧ (pref q).Z_tr i = (pref n).Z_tr i) ∧
      (pref q).k₀ = (pref n).k₀ ∧ (pref q).α₀ = (pref n).α₀ := fun n q hnq ↦ by
    induction q, hnq using Nat.le_induction with
    | base => exact ⟨fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | succ r hnr ih =>
      have hstep : pref (r + 1) =
          accelPrefixSucc hf hf_conv hN dirPair hP hε hκ hw₁ hw₂ hM₀ (pref r) := rfl
      refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · have hne : j ≠ r + 2 := by omega
        rw [hstep]
        exact ⟨(ite_eq_right hne).trans (ih.1 j hj).1, (ite_eq_right hne).trans (ih.1 j hj).2.1,
          (ite_eq_right hne).trans (ih.1 j hj).2.2.1,
          (ite_eq_right hne).trans (ih.1 j hj).2.2.2⟩
      · have hne : i ≠ r + 1 := by omega
        rw [hstep]
        exact ⟨(ite_eq_right hne).trans (ih.2.1 i hi).1,
          (ite_eq_right hne).trans (ih.2.1 i hi).2.1,
          (ite_eq_right hne).trans (ih.2.1 i hi).2.2.1,
          (ite_eq_right hne).trans (ih.2.1 i hi).2.2.2⟩
      · exact (show (pref (r + 1)).k₀ = (pref r).k₀ by rw [hstep]; rfl).trans ih.2.2.1
      · exact (show (pref (r + 1)).α₀ = (pref r).α₀ by rw [hstep]; rfl).trans ih.2.2.2
  let x_g : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ (pref j).x j
  let M_g : ℕ → ℝ := fun j ↦ (pref j).M j
  let lam₁_g : ℕ → ℝ := fun j ↦ (pref j).lam₁ j
  let lam₂_g : ℕ → ℝ := fun j ↦ (pref j).lam₂ j
  refine ⟨x_g, (pref 0).α₀, (pref 0).k₀, fun i ↦ (pref i).m i, fun i ↦ (pref i).y_tr i,
    fun i ↦ (pref i).Y_tr i, fun i ↦ (pref i).Z_tr i, M_g, lam₁_g, lam₂_g, (pref 0).hx0,
    (pref 0).hM0, fun i hi r hr ↦ (pref i).hdir i hi le_rfl r hr,
    fun T ↦ ⟨?_, ?_, ?_, fun i hi _ ↦ ?_⟩⟩
  · have h1 := hstab_state 0 1 (Nat.zero_le 1)
    rw [show x_g 0 = (pref 0).x 0 from rfl, show M_g 0 = (pref 0).M 0 from rfl,
      show x_g 1 = (pref 0).x 1 from (h1.1 1 le_rfl).1,
      show M_g 1 = (pref 0).M 1 from (h1.1 1 le_rfl).2.1]
    exact (pref 0).htraj.1
  · exact (pref 1).htraj.2.1
  · exact (pref 1).htraj.2.2.1
  · have h_step := (pref i).htraj.2.2.2 i hi (Nat.lt_succ_self i)
    have hi1 := hstab_state i (i + 1) (Nat.le_succ i)
    have hx_agree : ∀ j ≤ i, (pref i).x j = x_g j := fun j hj ↦
      ((hstab_state j i hj).1 j (Nat.le_succ j)).1
    have hcongr := accelOuterStepWith_congr hi hx_agree h_step
    rw [← (hi1.1 (i + 1) le_rfl).1, ← (hi1.1 (i + 1) le_rfl).2.1,
      ← (hi1.1 (i + 1) le_rfl).2.2.1, ← (hi1.1 (i + 1) le_rfl).2.2.2] at hcongr
    exact hcongr

/-- Existence of an infinite `IsAccelTrajectory` (Algorithm 7,
`accelerated_algorithm_full.tex:45-85`, repaired weights) for any valid direction-update oracle. -/
theorem exists_isAccelTrajectory {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
      (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (M lam₁ lam₂ : ℕ → ℝ),
      x 0 = x₀ ∧ M 0 = M₀ ∧
      (∀ i, 1 ≤ i → ∀ r ≤ m i,
        Y_tr i r = (dirPair (y_tr i r)).1 ∧ Z_tr i r = (dirPair (y_tr i r)).2) ∧
      ∀ T : ℕ, IsAccelTrajectory f x (dirPair x₀).1 (dirPair x₀).2 α₀ k₀ m y_tr Y_tr Z_tr
        M lam₁ lam₂ T :=
  exists_isAccelTrajectoryWith hf hf_conv hN dirPair hP hε hκ
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x₀ hM₀

/-- Existence of an infinite `IsAccelTrajectoryLiteral` using the literal
`accelerated_algorithm_full.tex:74, 76` `(b_{t+1}, B_t)` lambda-initialization thresholds. -/
theorem exists_isAccelTrajectoryLiteral {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (dirPair : EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hP : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y)
    (hε : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) δ)
    (hκ : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (α₀ : EuclideanSpace ℝ (Fin N)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
      (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (M lam₁ lam₂ : ℕ → ℝ),
      x 0 = x₀ ∧ M 0 = M₀ ∧
      (∀ i, 1 ≤ i → ∀ r ≤ m i,
        Y_tr i r = (dirPair (y_tr i r)).1 ∧ Z_tr i r = (dirPair (y_tr i r)).2) ∧
      ∀ T : ℕ, IsAccelTrajectoryLiteral f x (dirPair x₀).1 (dirPair x₀).2 α₀ k₀ m y_tr
        Y_tr Z_tr M lam₁ lam₂ T :=
  exists_isAccelTrajectoryWith hf hf_conv hN dirPair hP hε hκ
    (fun _ ht ↦ accelLam1Weight_le_literal ht) (fun _ ht ↦ accelLam2Weight_le_literal ht) x₀ hM₀

end OuterLoopAndTrajectories

end Papers.arxiv_2305_19179
