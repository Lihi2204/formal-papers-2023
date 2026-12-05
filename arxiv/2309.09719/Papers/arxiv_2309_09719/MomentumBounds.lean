module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FedLALR Bounded Momenta, Adaptive-Rate Lipschitz Bounds, and Monotonicity

Formalizes the trajectory boundedness, reciprocal square-root Lipschitz bounds, client dispersion
inequalities, coordinatewise monotonicity, telescoping identities, and Popoviciu variance bound of
Appendix 1.2 of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng
Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data"*
(`arXiv:2309.09719v1`), under standard Lean axioms, unified across arbitrary positive adaptive
schedules `K : ℕ → ℕ`, both momentum strategies, and both second-moment synchronizations.

## Main declarations

- **Trajectory API & bounded momenta/rates (Lemmas 3–5)**:
  `IsBoundedTrajectoryGrad`, `abs_localM_le`, `norm_ofLp_localM_le`, `norm_ofLp_flatM_le`,
  `roundState_vHat_bounds`, `localVHat_bounds`, `flatVHat_bounds`, `flatVHatBar_bounds`,
  `localEta_bounds`, `flatTheta_bounds`, `flatThetaBar_bounds`, `sqrt_flatThetaBar_bounds`.
- **Reciprocal square-root Lipschitz bounds (Lemma 12, Remarks 5–8)**:
  `abs_inv_sqrt_sub_le`, `norm_l1_vecInvSqrt_sub_le`, `sq_norm_l1_vecInvSqrt_sub_le`,
  `norm_sq_vecInvSqrt_sub_le`, `norm_l1_flatTheta_sub_le`, `sq_norm_l1_flatTheta_sub_le`,
  `norm_sq_flatTheta_sub_le`, `norm_l1_flatTheta_sub_bar_le`, `norm_sq_flatTheta_sub_bar_le`.
- **Dispersion, monotonicity, telescoping, and Popoviciu (Lemmas 13–17, Remarks 9–10,
  Lemmas 21–23)**:
  `sum_abs_sub_avg_le`, `sum_norm_l1_sub_avg_le`, `sum_abs_sub_lower_eq`,
  `sum_norm_l1_sub_lower_eq`, `localVHat_mono_k`, `flatVHatBar_mono`, `norm_l1_add_of_mono`,
  `sum_norm_l1_of_mono`, `sum_sq_norm_l1_le_of_mono`, `norm_l1_localVHat_add`,
  `norm_l1_flatVHatBar_add`,
  `sum_sq_sub_avg_le`, `sum_norm_sq_sub_avg_le`, `sum_norm_sq_sub_lower_le`,
  `sum_sq_sub_avg_le_quarter`.

## Source correspondence

- `6-Appendix.tex:642-672`: Lemmas 3–5.
- `6-Appendix.tex:756-804` (`\label{lemma:l1-t-t-1}`–`\label{lemma:l2square-t-square}`):
  Lemma 12 and Remarks 5–8.
- `6-Appendix.tex:806-950` (`\label{lemma:a-abar}`–`\label{lemma:baseeq2-v}`):
  Lemmas 13–17 and Remarks 9–10.
- `6-Appendix.tex:1046-1132` (`\label{lemma:a-abar-square}`–`\label{lemma:l2-square-a-amin}`):
  Lemmas 21–23.

## Formalization Notes

- Lemma 4 (`\label{lemma:boundv}`, `6-Appendix.tex:657`) and Lemma 5 (`\label{lemma:boundeta}`,
  `6-Appendix.tex:666`) require `ε ≤ G_inf` so that the initial stabilizer `ε ^ 2` satisfies
  `ε ^ 2 ≤ G_inf ^ 2`; unconditional lower/upper bounds requiring only `0 < ε` are also provided
  as `eps_sq_le_flatVHat` and `flatTheta_nonneg_and_le`.
-/

@[expose] public section

namespace Papers.arxiv_2309_09719

/-- Coordinate evaluation of a finite sum in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclid_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem le_avg_of_forall_le {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ a i) : c ≤ (1 / (N : ℝ)) * ∑ i : Fin N, a i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (by field_simp [hNpos.ne'] : c = (1 / (N : ℝ)) * ((N : ℝ) * c)).trans_le
    (mul_le_mul_of_nonneg_left ((by simp : (N : ℝ) * c = ∑ _i : Fin N, c).trans_le
      (Finset.sum_le_sum fun i _ ↦ h i)) (by positivity))

private theorem avg_le_of_forall_le {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} {c : ℝ}
    (h : ∀ i, a i ≤ c) : (1 / (N : ℝ)) * ∑ i : Fin N, a i ≤ c := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq
    (by simp : ∑ _i : Fin N, c = (N : ℝ) * c)) (by positivity)).trans_eq
    (by field_simp [hNpos.ne'])

/-! ### 1. Trajectory Bounded-Gradient Predicate and Local Rollout API -/

section TrajectoryAPI
variable {d N : ℕ}

/-- Uniform `L^∞` bound `‖(g t k i).ofLp‖ ≤ G_inf` along a deterministic gradient trajectory. -/
def IsBoundedTrajectoryGrad (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (G_inf : ℝ) : Prop :=
  ∀ (t k : ℕ) (i : Fin N), ‖(g t k i).ofLp‖ ≤ G_inf

theorem IsBoundedTrajectoryGrad_def (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (G_inf : ℝ) :
    IsBoundedTrajectoryGrad g G_inf = ∀ (t k : ℕ) (i : Fin N), ‖(g t k i).ofLp‖ ≤ G_inf := rfl

@[simp, grind =] theorem isBoundedTrajectoryGrad_iff
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (G_inf : ℝ) :
    IsBoundedTrajectoryGrad g G_inf ↔ ∀ (t k : ℕ) (i : Fin N), ‖(g t k i).ofLp‖ ≤ G_inf := Iff.rfl

theorem IsBoundedTrajectoryGrad.abs_apply_le {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {G_inf : ℝ} (hg : IsBoundedTrajectoryGrad g G_inf) (t k : ℕ) (i : Fin N) (j : Fin d) :
    |g t k i j| ≤ G_inf :=
  (abs_apply_le_norm_ofLp (g t k i) j).trans (hg t k i)

theorem IsBoundedTrajectoryGrad.nonneg {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hN : 0 < N) (hg : IsBoundedTrajectoryGrad g G_inf) : 0 ≤ G_inf :=
  (norm_nonneg _).trans (hg 0 0 ⟨0, hN⟩)

/-- Uniform `L^∞` bound on flattened gradients `flatG K g r i`. -/
theorem norm_ofLp_flatG_le {K : ℕ → ℕ} {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (r : ℕ) (i : Fin N) :
    ‖(flatG K g r i).ofLp‖ ≤ G_inf := by
  rw [flatG_def]; split_ifs
  · simpa using hG
  · exact hg _ _ i

/-- A uniformly `L^∞`-bounded sample gradient oracle induces a bounded realized trajectory. -/
theorem isBoundedTrajectoryGrad_realizedGrad {Ξ : Type*} {mom : MomentumStrategy}
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
    (hbd : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ), ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (ξPath : ℕ → ℕ → Fin N → Ξ) :
    IsBoundedTrajectoryGrad (realizedGrad mom sync x0 α β₁ β₂ ε K gradSample ξPath) G_inf :=
  fun _ _ i ↦ by rw [realizedGrad_def]; exact hbd i _ _

variable {mom : MomentumStrategy} {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ} {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}

@[simp] theorem localTrace_zero (t : ℕ) (i : Fin N) :
    localTrace mom sync x0 α β₁ β₂ ε K g t 0 i =
      initLocalState mom (roundState mom sync x0 α β₁ β₂ ε K g t) := rfl

@[simp] theorem localTrace_succ (t k : ℕ) (i : Fin N) :
    localTrace mom sync x0 α β₁ β₂ ε K g t (k + 1) i =
      localStep α β₁ β₂ (localTrace mom sync x0 α β₁ β₂ ε K g t k i) (g t (k + 1) i) := rfl

@[simp] theorem localX_zero (t : ℕ) (i : Fin N) :
    localX mom sync x0 α β₁ β₂ ε K g t 0 i = (roundState mom sync x0 α β₁ β₂ ε K g t).x := rfl

@[simp] theorem localX_one (t : ℕ) (i : Fin N) :
    localX mom sync x0 α β₁ β₂ ε K g t 1 i = (roundState mom sync x0 α β₁ β₂ ε K g t).x := rfl

@[simp] theorem localX_succ_of_pos (t : ℕ) {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    localX mom sync x0 α β₁ β₂ ε K g t (k + 1) i = localX mom sync x0 α β₁ β₂ ε K g t k i -
      α • hadamard (localM mom sync x0 α β₁ β₂ ε K g t k i)
        (localEta mom sync x0 α β₁ β₂ ε K g t k i) := by
  cases k with
  | zero => omega
  | succ _ => rfl

@[simp] theorem localM_zero (t : ℕ) (i : Fin N) :
    localM mom sync x0 α β₁ β₂ ε K g t 0 i =
      (initLocalState mom (roundState mom sync x0 α β₁ β₂ ε K g t)).m := rfl

@[simp] theorem localM_succ (t k : ℕ) (i : Fin N) :
    localM mom sync x0 α β₁ β₂ ε K g t (k + 1) i =
      β₁ • localM mom sync x0 α β₁ β₂ ε K g t k i + (1 - β₁) • g t (k + 1) i := rfl

@[simp] theorem localV_zero (t : ℕ) (i : Fin N) :
    localV mom sync x0 α β₁ β₂ ε K g t 0 i = (roundState mom sync x0 α β₁ β₂ ε K g t).vHat := rfl

@[simp] theorem localV_succ (t k : ℕ) (i : Fin N) :
    localV mom sync x0 α β₁ β₂ ε K g t (k + 1) i =
      β₂ • localV mom sync x0 α β₁ β₂ ε K g t k i + (1 - β₂) • vecSq (g t (k + 1) i) := rfl

@[simp] theorem localVHat_zero (t : ℕ) (i : Fin N) :
    localVHat mom sync x0 α β₁ β₂ ε K g t 0 i =
      (roundState mom sync x0 α β₁ β₂ ε K g t).vHat := rfl

@[simp] theorem localVHat_succ (t k : ℕ) (i : Fin N) :
    localVHat mom sync x0 α β₁ β₂ ε K g t (k + 1) i =
      localVHat mom sync x0 α β₁ β₂ ε K g t k i ⊔ localV mom sync x0 α β₁ β₂ ε K g t (k + 1) i :=
  rfl

theorem localEta_apply (t k : ℕ) (i : Fin N) (j : Fin d) :
    localEta mom sync x0 α β₁ β₂ ε K g t k i j =
      1 / Real.sqrt (localVHat mom sync x0 α β₁ β₂ ε K g t k i j) := rfl

end TrajectoryAPI

/-! ### 2. Bounded Momenta and Adaptive Learning Rates (Lemmas 3–5) -/

section BoundedMomentaAndRates
variable {d N : ℕ} {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
  (hN : 0 < N) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
  (hε : 0 < ε) (hεG : ε ≤ G_inf) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf)

section
include hβ₁0 hβ₁1 hG
private theorem abs_localRollout_m_le {srv : ServerState d}
    {gClient : ℕ → EuclideanSpace ℝ (Fin d)}
    (hsrv : ∀ j : Fin d, |srv.m j| ≤ G_inf) (hgC : ∀ (k : ℕ) (j : Fin d), |gClient k j| ≤ G_inf)
    (k : ℕ) (j : Fin d) : |(localRollout mom α β₁ β₂ srv gClient k).m j| ≤ G_inf := by
  induction k with
  | zero => rw [localRollout_zero, initLocalState_m]; cases mom <;> simp [hsrv j, hG]
  | succ k ih =>
    rw [localRollout_succ, localStep_m, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hb1' : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁1.le
    have h1 := abs_add_le (β₁ * (localRollout mom α β₁ β₂ srv gClient k).m j)
      ((1 - β₁) * gClient (k + 1) j)
    rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg hb1'] at h1
    linarith [mul_le_mul_of_nonneg_left ih hβ₁0, mul_le_mul_of_nonneg_left (hgC (k + 1) j) hb1']

include hN hg
/-- Coordinatewise bound `|(roundState ... t).m j| ≤ G_inf` across communication rounds. -/
theorem abs_roundState_m_le (t : ℕ) (j : Fin d) :
    |(roundState mom sync x0 α β₁ β₂ ε K g t).m j| ≤ G_inf := by
  induction t generalizing j with
  | zero => rw [roundState_zero, initServerState_m]; simpa using hG
  | succ t ih =>
    rw [roundState_succ, serverUpdate_m]; cases mom with
    | restartZero => simpa using hG
    | syncAverage =>
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun i _ ↦ abs_localRollout_m_le hβ₁0 hβ₁1 hG ih (fun k j' ↦ hg.abs_apply_le t k i j')
          (K t) j)) (by positivity)).trans_eq (by simp [hNpos.ne'])

/-- Coordinatewise bound `|localM ... t k i j| ≤ G_inf` on client first-order momenta. -/
theorem abs_localM_le (t k : ℕ) (i : Fin N) (j : Fin d) :
    |localM mom sync x0 α β₁ β₂ ε K g t k i j| ≤ G_inf :=
  abs_localRollout_m_le hβ₁0 hβ₁1 hG (abs_roundState_m_le hN hβ₁0 hβ₁1 hG hg t)
    (fun κ j' ↦ hg.abs_apply_le t κ i j') k j

/-- `L^∞` bound `‖(localM ... t k i).ofLp‖ ≤ G_inf` on client first-order momenta. -/
theorem norm_ofLp_localM_le (t k : ℕ) (i : Fin N) :
    ‖(localM mom sync x0 α β₁ β₂ ε K g t k i).ofLp‖ ≤ G_inf :=
  (norm_ofLp_le_iff hG).mpr (abs_localM_le hN hβ₁0 hβ₁1 hG hg t k i)

/-- Coordinatewise bound `|flatM ... r i j| ≤ G_inf` on flattened first-order momenta. -/
theorem abs_flatM_le (r : ℕ) (i : Fin N) (j : Fin d) :
    |flatM mom sync x0 α β₁ β₂ ε K g r i j| ≤ G_inf := by
  rw [flatM_def]; split_ifs
  · simpa using hG
  · exact abs_localM_le hN hβ₁0 hβ₁1 hG hg _ _ i j

/-- `L^∞` bound `‖(flatM ... r i).ofLp‖ ≤ G_inf` on flattened first-order momenta. -/
theorem norm_ofLp_flatM_le (r : ℕ) (i : Fin N) :
    ‖(flatM mom sync x0 α β₁ β₂ ε K g r i).ofLp‖ ≤ G_inf :=
  (norm_ofLp_le_iff hG).mpr (abs_flatM_le hN hβ₁0 hβ₁1 hG hg r i)

/-- Squared Euclidean norm bound `‖localM ... t k i‖ ^ 2 ≤ d * G_inf ^ 2`. -/
theorem norm_sq_localM_le (t k : ℕ) (i : Fin N) :
    ‖localM mom sync x0 α β₁ β₂ ε K g t k i‖ ^ 2 ≤ (d : ℝ) * G_inf ^ 2 :=
  norm_sq_le_card_mul_sq (abs_localM_le hN hβ₁0 hβ₁1 hG hg t k i)

/-- Squared Euclidean norm bound `‖flatM ... r i‖ ^ 2 ≤ d * G_inf ^ 2`. -/
theorem norm_sq_flatM_le (r : ℕ) (i : Fin N) :
    ‖flatM mom sync x0 α β₁ β₂ ε K g r i‖ ^ 2 ≤ (d : ℝ) * G_inf ^ 2 :=
  norm_sq_le_card_mul_sq (abs_flatM_le hN hβ₁0 hβ₁1 hG hg r i)
end

section
include hβ₂0 hβ₂1
private theorem localRollout_v_vHat_bounds {srv : ServerState d}
    {gClient : ℕ → EuclideanSpace ℝ (Fin d)} (hsrv_low : ∀ j : Fin d, ε ^ 2 ≤ srv.vHat j)
    (hsrv_high : ∀ j : Fin d, srv.vHat j ≤ G_inf ^ 2)
    (hgC : ∀ (k : ℕ) (j : Fin d), |gClient k j| ≤ G_inf) (k : ℕ) (j : Fin d) :
    (0 ≤ (localRollout mom α β₁ β₂ srv gClient k).v j ∧
      (localRollout mom α β₁ β₂ srv gClient k).v j ≤ G_inf ^ 2) ∧
    (ε ^ 2 ≤ (localRollout mom α β₁ β₂ srv gClient k).vHat j ∧
      (localRollout mom α β₁ β₂ srv gClient k).vHat j ≤ G_inf ^ 2) := by
  induction k with
  | zero =>
    rw [localRollout_zero, initLocalState_v, initLocalState_vHat]
    exact ⟨⟨(sq_nonneg ε).trans (hsrv_low j), hsrv_high j⟩, ⟨hsrv_low j, hsrv_high j⟩⟩
  | succ k ih =>
    rw [localRollout_succ, localStep_v, localStep_vHat, sup_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply]
    have hb2' : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂1.le
    have hgsq : (gClient (k + 1) j) ^ 2 ≤ G_inf ^ 2 := by
      rw [← sq_abs (gClient (k + 1) j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hgC (k + 1) j) 2
    have hv_hi : β₂ * (localRollout mom α β₁ β₂ srv gClient k).v j +
        (1 - β₂) * (gClient (k + 1) j) ^ 2 ≤ G_inf ^ 2 := by nlinarith [ih.1.2, hgsq]
    exact ⟨⟨add_nonneg (mul_nonneg hβ₂0 ih.1.1) (mul_nonneg hb2' (sq_nonneg _)), hv_hi⟩,
      ⟨ih.2.1.trans (le_max_left _ _), max_le ih.2.2 hv_hi⟩⟩
end

section
include hN
/-- Unconditional lower bound `ε ^ 2 ≤ (roundState ... t).vHat j` when `0 < N`. -/
theorem eps_sq_le_roundState_vHat (t : ℕ) (j : Fin d) :
    ε ^ 2 ≤ (roundState mom sync x0 α β₁ β₂ ε K g t).vHat j := by
  have hroll : ∀ (srv : ServerState d) (gC : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ),
      ε ^ 2 ≤ srv.vHat j → ε ^ 2 ≤ (localRollout mom α β₁ β₂ srv gC k).vHat j := fun _ _ k h0 ↦ by
    induction k with
    | zero => simpa only [localRollout_zero, initLocalState_vHat] using h0
    | succ k ih =>
      rw [localRollout_succ, localStep_vHat, sup_apply]; exact ih.trans (le_max_left _ _)
  induction t with
  | zero => simp only [roundState_zero, initServerState_vHat, constVec_apply, le_refl]
  | succ t ih =>
    rw [roundState_succ, serverUpdate_vHat]; cases sync with
    | average =>
      simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
      exact le_avg_of_forall_le hN fun i ↦ hroll _ _ _ ih
    | maximize =>
      exact (hroll _ (fun k ↦ g t k ⟨0, hN⟩) (K t) ih).trans
        (le_clientVecMax_apply _ (fun i ↦ (localRollout mom α β₁ β₂
          (roundState mom .maximize x0 α β₁ β₂ ε K g t) (fun k ↦ g t k i) (K t)).vHat) ⟨0, hN⟩ j)

/-- Unconditional lower bound `ε ^ 2 ≤ localVHat ... t k i j` when `0 < N`. -/
theorem eps_sq_le_localVHat (t k : ℕ) (i : Fin N) (j : Fin d) :
    ε ^ 2 ≤ localVHat mom sync x0 α β₁ β₂ ε K g t k i j := by
  induction k with
  | zero => rw [localVHat_zero]; exact eps_sq_le_roundState_vHat hN t j
  | succ k ih => rw [localVHat_succ, sup_apply]; exact ih.trans (le_max_left _ _)

/-- Unconditional lower bound `ε ^ 2 ≤ flatVHat ... r i j` when `0 < N`. -/
theorem eps_sq_le_flatVHat (r : ℕ) (i : Fin N) (j : Fin d) :
    ε ^ 2 ≤ flatVHat mom sync x0 α β₁ β₂ ε K g r i j := by
  rw [flatVHat_def]; split_ifs
  · simp only [constVec_apply, le_refl]
  · exact eps_sq_le_localVHat hN _ _ i j

/-- Unconditional lower bound `ε ^ 2 ≤ flatVHatBar ... r j` when `0 < N`. -/
theorem eps_sq_le_flatVHatBar (r : ℕ) (j : Fin d) :
    ε ^ 2 ≤ flatVHatBar mom sync x0 α β₁ β₂ ε K g r j := by
  rw [flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  exact le_avg_of_forall_le hN fun i ↦ eps_sq_le_flatVHat hN r i j
end

section
include hN hβ₂0 hβ₂1 hε hεG hg
/-- Two-sided bounds `ε ^ 2 ≤ (roundState ... t).vHat j ≤ G_inf ^ 2` for both `sync` variants. -/
theorem roundState_vHat_bounds (t : ℕ) (j : Fin d) :
    ε ^ 2 ≤ (roundState mom sync x0 α β₁ β₂ ε K g t).vHat j ∧
      (roundState mom sync x0 α β₁ β₂ ε K g t).vHat j ≤ G_inf ^ 2 := by
  refine ⟨eps_sq_le_roundState_vHat hN t j, ?_⟩; induction t generalizing j with
  | zero =>
    rw [roundState_zero, initServerState_vHat, constVec_apply]; exact pow_le_pow_left₀ hε.le hεG 2
  | succ t ih =>
    rw [roundState_succ, serverUpdate_vHat]
    have hcl : ∀ i : Fin N, (localRollout mom α β₁ β₂ (roundState mom sync x0 α β₁ β₂ ε K g t)
        (fun k ↦ g t k i) (K t)).vHat j ≤ G_inf ^ 2 := fun i ↦
      (localRollout_v_vHat_bounds hβ₂0 hβ₂1 (eps_sq_le_roundState_vHat hN t) ih
        (fun k j' ↦ hg.abs_apply_le t k i j') (K t) j).2.2
    cases sync with
    | average =>
      simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]; exact avg_le_of_forall_le hN hcl
    | maximize => exact (clientVecMax_apply_le_iff hN).mpr hcl

/-- Two-sided bounds `0 ≤ localV ... t k i j ≤ G_inf ^ 2` on raw second-order momenta. -/
theorem localV_bounds (t k : ℕ) (i : Fin N) (j : Fin d) :
    0 ≤ localV mom sync x0 α β₁ β₂ ε K g t k i j ∧
      localV mom sync x0 α β₁ β₂ ε K g t k i j ≤ G_inf ^ 2 :=
  let hb := fun j' ↦ roundState_vHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (K := K) hN hβ₂0 hβ₂1 hε hεG hg t j'
  (localRollout_v_vHat_bounds hβ₂0 hβ₂1 (fun j' ↦ (hb j').1) (fun j' ↦ (hb j').2)
    (fun κ j' ↦ hg.abs_apply_le t κ i j') k j).1

/-- Two-sided bounds `ε ^ 2 ≤ localVHat ... t k i j ≤ G_inf ^ 2` on local `vHat`. -/
theorem localVHat_bounds (t k : ℕ) (i : Fin N) (j : Fin d) :
    ε ^ 2 ≤ localVHat mom sync x0 α β₁ β₂ ε K g t k i j ∧
      localVHat mom sync x0 α β₁ β₂ ε K g t k i j ≤ G_inf ^ 2 :=
  let hb := fun j' ↦ roundState_vHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (K := K) hN hβ₂0 hβ₂1 hε hεG hg t j'
  (localRollout_v_vHat_bounds hβ₂0 hβ₂1 (fun j' ↦ (hb j').1) (fun j' ↦ (hb j').2)
    (fun κ j' ↦ hg.abs_apply_le t κ i j') k j).2

/-- Two-sided bounds `ε ^ 2 ≤ flatVHat ... r i j ≤ G_inf ^ 2` on flattened `vHat`. -/
theorem flatVHat_bounds (r : ℕ) (i : Fin N) (j : Fin d) :
    ε ^ 2 ≤ flatVHat mom sync x0 α β₁ β₂ ε K g r i j ∧
      flatVHat mom sync x0 α β₁ β₂ ε K g r i j ≤ G_inf ^ 2 := by
  rw [flatVHat_def]; split_ifs
  · exact ⟨le_rfl, pow_le_pow_left₀ hε.le hεG 2⟩
  · exact localVHat_bounds hN hβ₂0 hβ₂1 hε hεG hg _ _ i j

/-- Two-sided bounds `ε ^ 2 ≤ flatVHatBar ... r j ≤ G_inf ^ 2` on client-averaged `vHat`. -/
theorem flatVHatBar_bounds (r : ℕ) (j : Fin d) :
    ε ^ 2 ≤ flatVHatBar mom sync x0 α β₁ β₂ ε K g r j ∧
      flatVHatBar mom sync x0 α β₁ β₂ ε K g r j ≤ G_inf ^ 2 := by
  refine ⟨eps_sq_le_flatVHatBar hN r j, ?_⟩
  rw [flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  exact avg_le_of_forall_le hN fun i ↦ (flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG hg r i j).2
end

private theorem inv_sqrt_nonneg_and_le {x : ℝ} (hε : 0 < ε) (hlow : ε ^ 2 ≤ x) :
    0 ≤ 1 / Real.sqrt x ∧ 1 / Real.sqrt x ≤ 1 / ε :=
  ⟨by positivity, one_div_le_one_div_of_le hε
    (by rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt hlow)⟩

private theorem inv_sqrt_bounds_of_sq_bounds {x : ℝ} (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hlow : ε ^ 2 ≤ x) (hhigh : x ≤ G_inf ^ 2) :
    1 / G_inf ≤ 1 / Real.sqrt x ∧ 1 / Real.sqrt x ≤ 1 / ε := by
  have h1 : ε ≤ Real.sqrt x := by rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt hlow
  have h2 : Real.sqrt x ≤ G_inf := by
    rw [← Real.sqrt_sq (lt_of_lt_of_le hε hεG).le]; exact Real.sqrt_le_sqrt hhigh
  exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le hε h1) h2, one_div_le_one_div_of_le hε h1⟩

section
include hN hε
/-- Unconditional bounds `0 ≤ localEta ... t k i j ≤ 1 / ε`. -/
theorem localEta_nonneg_and_le (t k : ℕ) (i : Fin N) (j : Fin d) :
    0 ≤ localEta mom sync x0 α β₁ β₂ ε K g t k i j ∧
      localEta mom sync x0 α β₁ β₂ ε K g t k i j ≤ 1 / ε :=
  inv_sqrt_nonneg_and_le hε (eps_sq_le_localVHat hN t k i j)

/-- Unconditional bounds `0 ≤ flatTheta ... r i j ≤ 1 / ε`. -/
theorem flatTheta_nonneg_and_le (r : ℕ) (i : Fin N) (j : Fin d) :
    0 ≤ flatTheta mom sync x0 α β₁ β₂ ε K g r i j ∧
      flatTheta mom sync x0 α β₁ β₂ ε K g r i j ≤ 1 / ε :=
  inv_sqrt_nonneg_and_le hε (eps_sq_le_flatVHat hN r i j)

/-- Unconditional bounds `0 ≤ flatThetaBar ... r j ≤ 1 / ε`. -/
theorem flatThetaBar_nonneg_and_le (r : ℕ) (j : Fin d) :
    0 ≤ flatThetaBar mom sync x0 α β₁ β₂ ε K g r j ∧
      flatThetaBar mom sync x0 α β₁ β₂ ε K g r j ≤ 1 / ε :=
  inv_sqrt_nonneg_and_le hε (eps_sq_le_flatVHatBar hN r j)

/-- Unconditional bounds `0 ≤ vecSqrt (flatThetaBar ... r) j ≤ 1 / √ε`. -/
theorem sqrt_flatThetaBar_nonneg_and_le (r : ℕ) (j : Fin d) :
    0 ≤ vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K g r) j ∧
      vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K g r) j ≤ 1 / Real.sqrt ε := by
  have hb := flatThetaBar_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (β₂ := β₂) (K := K) (g := g) hN hε r j
  rw [vecSqrt_apply, one_div, ← Real.sqrt_inv]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by simpa only [one_div] using hb.2)⟩

include hβ₂0 hβ₂1 hεG hg
/-- Two-sided bounds `1 / G_inf ≤ localEta ... t k i j ≤ 1 / ε`. -/
theorem localEta_bounds (t k : ℕ) (i : Fin N) (j : Fin d) :
    1 / G_inf ≤ localEta mom sync x0 α β₁ β₂ ε K g t k i j ∧
      localEta mom sync x0 α β₁ β₂ ε K g t k i j ≤ 1 / ε :=
  let hb := localVHat_bounds hN hβ₂0 hβ₂1 hε hεG hg t k i j
  inv_sqrt_bounds_of_sq_bounds hε hεG hb.1 hb.2

/-- Two-sided bounds `1 / G_inf ≤ flatTheta ... r i j ≤ 1 / ε`. -/
theorem flatTheta_bounds (r : ℕ) (i : Fin N) (j : Fin d) :
    1 / G_inf ≤ flatTheta mom sync x0 α β₁ β₂ ε K g r i j ∧
      flatTheta mom sync x0 α β₁ β₂ ε K g r i j ≤ 1 / ε :=
  let hb := flatVHat_bounds hN hβ₂0 hβ₂1 hε hεG hg r i j
  inv_sqrt_bounds_of_sq_bounds hε hεG hb.1 hb.2

/-- Two-sided bounds `1 / G_inf ≤ flatThetaBar ... r j ≤ 1 / ε`. -/
theorem flatThetaBar_bounds (r : ℕ) (j : Fin d) :
    1 / G_inf ≤ flatThetaBar mom sync x0 α β₁ β₂ ε K g r j ∧
      flatThetaBar mom sync x0 α β₁ β₂ ε K g r j ≤ 1 / ε :=
  let hb := flatVHatBar_bounds hN hβ₂0 hβ₂1 hε hεG hg r j
  inv_sqrt_bounds_of_sq_bounds hε hεG hb.1 hb.2

/-- Two-sided square-root bounds `1 / √G_inf ≤ vecSqrt (flatThetaBar ... r) j ≤ 1 / √ε`. -/
theorem sqrt_flatThetaBar_bounds (r : ℕ) (j : Fin d) :
    1 / Real.sqrt G_inf ≤ vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K g r) j ∧
      vecSqrt (flatThetaBar mom sync x0 α β₁ β₂ ε K g r) j ≤ 1 / Real.sqrt ε := by
  have hb := flatThetaBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (K := K) hN hβ₂0 hβ₂1 hε hεG hg r j
  rw [vecSqrt_apply, one_div, one_div, ← Real.sqrt_inv, ← Real.sqrt_inv]
  exact ⟨Real.sqrt_le_sqrt (by simpa only [one_div] using hb.1),
    Real.sqrt_le_sqrt (by simpa only [one_div] using hb.2)⟩
end
end BoundedMomentaAndRates

/-! ### 3. Reciprocal Square-Root Lipschitz Bounds (Lemma 12 & Remarks 5–8) -/

section ReciprocalSqrtLipschitz
variable {d N : ℕ}

/-- Scalar Lipschitz bound `|1 / √a - 1 / √b| ≤ |b - a| / (2 * ε ^ 3)` for `a, b ≥ ε ^ 2`. -/
theorem abs_inv_sqrt_sub_le {ε a b : ℝ} (hε : 0 < ε) (ha : ε ^ 2 ≤ a) (hb : ε ^ 2 ≤ b) :
    |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ (1 / (2 * ε ^ 3)) * |b - a| := by
  have ha0 : 0 < a := lt_of_lt_of_le (sq_pos_of_pos hε) ha
  have hb0 : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hε) hb
  have hsa : ε ≤ Real.sqrt a := by rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt ha
  have hsb : ε ≤ Real.sqrt b := by rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt hb
  have hsa0 : 0 < Real.sqrt a := lt_of_lt_of_le hε hsa
  have hsb0 : 0 < Real.sqrt b := lt_of_lt_of_le hε hsb
  have hid : 1 / Real.sqrt a - 1 / Real.sqrt b =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a)) := by
    have hmul : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le]
    field_simp [hsa0.ne', hsb0.ne', (add_pos hsb0 hsa0).ne']; linarith
  have hge : 2 * ε ^ 3 ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a) := by
    nlinarith [show ε ^ 2 ≤ Real.sqrt a * Real.sqrt b by nlinarith]
  have hden : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a) := by positivity
  rw [hid, abs_div, abs_of_pos hden, div_eq_mul_inv, mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hge) (abs_nonneg _)

/-- `L¹` Lipschitz bound on `vecInvSqrt` over coordinates bounded below by `ε ^ 2`. -/
theorem norm_l1_vecInvSqrt_sub_le {ε : ℝ} {u v : EuclideanSpace ℝ (Fin d)} (hε : 0 < ε)
    (hu : ∀ j, ε ^ 2 ≤ u j) (hv : ∀ j, ε ^ 2 ≤ v j) :
    ‖WithLp.toLp 1 (vecInvSqrt u - vecInvSqrt v).ofLp‖ ≤
      (1 / (2 * ε ^ 3)) * ‖WithLp.toLp 1 (v - u).ofLp‖ := by
  rw [norm_toLp_one_eq_sum, norm_toLp_one_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    simp only [PiLp.sub_apply, vecInvSqrt_apply]; exact abs_inv_sqrt_sub_le hε (hu j) (hv j)

/-- Squared `L¹` Lipschitz bound on `vecInvSqrt`. -/
theorem sq_norm_l1_vecInvSqrt_sub_le {ε : ℝ} {u v : EuclideanSpace ℝ (Fin d)} (hε : 0 < ε)
    (hu : ∀ j, ε ^ 2 ≤ u j) (hv : ∀ j, ε ^ 2 ≤ v j) :
    ‖WithLp.toLp 1 (vecInvSqrt u - vecInvSqrt v).ofLp‖ ^ 2 ≤
      (1 / (4 * ε ^ 6)) * ‖WithLp.toLp 1 (v - u).ofLp‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_l1_vecInvSqrt_sub_le hε hu hv) 2).trans_eq (by ring)

/-- Squared `L²` Lipschitz bound on `vecInvSqrt`. -/
theorem norm_sq_vecInvSqrt_sub_le {ε : ℝ} {u v : EuclideanSpace ℝ (Fin d)} (hε : 0 < ε)
    (hu : ∀ j, ε ^ 2 ≤ u j) (hv : ∀ j, ε ^ 2 ≤ v j) :
    ‖vecInvSqrt u - vecInvSqrt v‖ ^ 2 ≤ (1 / (4 * ε ^ 6)) * ‖v - u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_inv_sqrt_sub_le hε (hu j) (hv j)) 2
  simp only [PiLp.sub_apply, vecInvSqrt_apply, sq_abs] at h ⊢
  exact h.trans_eq (by rw [mul_pow, sq_abs]; ring)

section
variable {mom : MomentumStrategy} {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ} {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
  (hN : 0 < N) (hε : 0 < ε)
include hN hε

/-- `L¹` Lipschitz bound between `flatTheta ... r₁ i` and `flatTheta ... r₂ i`. -/
theorem norm_l1_flatTheta_sub_le (r₁ r₂ : ℕ) (i : Fin N) :
    ‖WithLp.toLp 1 (flatTheta mom sync x0 α β₁ β₂ ε K g r₁ i -
        flatTheta mom sync x0 α β₁ β₂ ε K g r₂ i).ofLp‖ ≤
      (1 / (2 * ε ^ 3)) * ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r₂ i -
        flatVHat mom sync x0 α β₁ β₂ ε K g r₁ i).ofLp‖ :=
  norm_l1_vecInvSqrt_sub_le hε (eps_sq_le_flatVHat hN r₁ i) (eps_sq_le_flatVHat hN r₂ i)

/-- Squared `L¹` Lipschitz bound between `flatTheta ... r₁ i` and `flatTheta ... r₂ i`. -/
theorem sq_norm_l1_flatTheta_sub_le (r₁ r₂ : ℕ) (i : Fin N) :
    ‖WithLp.toLp 1 (flatTheta mom sync x0 α β₁ β₂ ε K g r₁ i -
        flatTheta mom sync x0 α β₁ β₂ ε K g r₂ i).ofLp‖ ^ 2 ≤
      (1 / (4 * ε ^ 6)) * ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r₂ i -
        flatVHat mom sync x0 α β₁ β₂ ε K g r₁ i).ofLp‖ ^ 2 :=
  sq_norm_l1_vecInvSqrt_sub_le hε (eps_sq_le_flatVHat hN r₁ i) (eps_sq_le_flatVHat hN r₂ i)

/-- Squared `L²` Lipschitz bound between `flatTheta ... r₁ i` and `flatTheta ... r₂ i`. -/
theorem norm_sq_flatTheta_sub_le (r₁ r₂ : ℕ) (i : Fin N) :
    ‖flatTheta mom sync x0 α β₁ β₂ ε K g r₁ i - flatTheta mom sync x0 α β₁ β₂ ε K g r₂ i‖ ^ 2 ≤
      (1 / (4 * ε ^ 6)) * ‖flatVHat mom sync x0 α β₁ β₂ ε K g r₂ i -
        flatVHat mom sync x0 α β₁ β₂ ε K g r₁ i‖ ^ 2 :=
  norm_sq_vecInvSqrt_sub_le hε (eps_sq_le_flatVHat hN r₁ i) (eps_sq_le_flatVHat hN r₂ i)

/-- `L¹` Lipschitz bound between `flatTheta ... r i` and `flatThetaBar ... r`. -/
theorem norm_l1_flatTheta_sub_bar_le (r : ℕ) (i : Fin N) :
    ‖WithLp.toLp 1 (flatTheta mom sync x0 α β₁ β₂ ε K g r i -
        flatThetaBar mom sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      (1 / (2 * ε ^ 3)) * ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r).ofLp‖ := by
  rw [norm_toLp_one_sub_comm (flatVHat _ _ _ _ _ _ _ _ _ r i)]
  exact norm_l1_vecInvSqrt_sub_le hε (eps_sq_le_flatVHat hN r i) (eps_sq_le_flatVHatBar hN r)

/-- Squared `L²` Lipschitz bound between `flatTheta ... r i` and `flatThetaBar ... r`. -/
theorem norm_sq_flatTheta_sub_bar_le (r : ℕ) (i : Fin N) :
    ‖flatTheta mom sync x0 α β₁ β₂ ε K g r i - flatThetaBar mom sync x0 α β₁ β₂ ε K g r‖ ^ 2 ≤
      (1 / (4 * ε ^ 6)) * ‖flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r‖ ^ 2 := by
  rw [norm_sub_rev (flatVHat _ _ _ _ _ _ _ _ _ r i)]
  exact norm_sq_vecInvSqrt_sub_le hε (eps_sq_le_flatVHat hN r i) (eps_sq_le_flatVHatBar hN r)

/-- `L¹` Lipschitz bound between `flatTheta ... r i` and `localEta ... t k i`. -/
theorem norm_l1_flatTheta_sub_localEta_le (r t k : ℕ) (i : Fin N) :
    ‖WithLp.toLp 1 (flatTheta mom sync x0 α β₁ β₂ ε K g r i -
        localEta mom sync x0 α β₁ β₂ ε K g t k i).ofLp‖ ≤
      (1 / (2 * ε ^ 3)) * ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        localVHat mom sync x0 α β₁ β₂ ε K g t k i).ofLp‖ := by
  rw [norm_toLp_one_sub_comm (flatVHat _ _ _ _ _ _ _ _ _ r i)]
  exact norm_l1_vecInvSqrt_sub_le hε (eps_sq_le_flatVHat hN r i) (eps_sq_le_localVHat hN t k i)
end
end ReciprocalSqrtLipschitz

/-! ### 4. Dispersion, Monotonicity, Telescoping, and Popoviciu (Lemmas 13–17, 21–23) -/

section DispersionAndMonotonicity
variable {d N : ℕ} (hN : 0 < N)

section
include hN
/-- Scalar `L¹` dispersion bound around the mean for values bounded below by `aTilde`. -/
theorem sum_abs_sub_avg_le (a : Fin N → ℝ) (aTilde : ℝ) (hlow : ∀ i, aTilde ≤ a i) :
    ∑ i : Fin N, |a i - (1 / (N : ℝ)) * ∑ i' : Fin N, a i'| ≤
      2 * ((N : ℝ) - 1) * ((1 / (N : ℝ)) * ∑ i' : Fin N, a i' - aTilde) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set aBar : ℝ := (1 / (N : ℝ)) * ∑ i' : Fin N, a i'
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ a i ≤ aBar
  have hsz : ∑ i : Fin N, (a i - aBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [aBar]; field_simp [hNpos.ne']; ring
  have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ a i ≤ aBar)
    (fun i ↦ a i - aBar)).trans hsz
  have hpart : ∑ i : Fin N, |a i - aBar| = 2 * ∑ i ∈ S, (aBar - a i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ a i ≤ aBar),
      Finset.sum_congr rfl fun i hi ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (Finset.mem_filter.mp hi).2), neg_sub],
      Finset.sum_congr rfl fun i hi ↦
        abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2).le)]
    have h3 : ∑ i ∈ S, (aBar - a i) = - ∑ i ∈ S, (a i - aBar) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [S] at h3 ⊢; linarith
  have hbar : 0 ≤ aBar - aTilde := sub_nonneg.mpr (le_avg_of_forall_le hN hlow)
  rw [hpart]; by_cases hS : S = Finset.univ
  · have h0 : ∑ i ∈ S, (aBar - a i) = 0 := by
      rw [hS, show ∑ i : Fin N, (aBar - a i) = - ∑ i : Fin N, (a i - aBar) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsz, neg_zero]
    rw [h0, mul_zero]
    exact mul_nonneg (by have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith) hbar
  · have hSc : (S.card : ℝ) ≤ (N : ℝ) - 1 := by
      have hlt : S.card < N := by
        simpa [Fintype.card_fin] using Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hS⟩)
      have hc := (Nat.cast_le (α := ℝ)).mpr (Nat.le_sub_one_of_lt hlt)
      rwa [Nat.cast_sub hN, Nat.cast_one] at hc
    have hle : ∑ i ∈ S, (aBar - a i) ≤ (S.card : ℝ) * (aBar - aTilde) :=
      (Finset.sum_le_sum fun i _ ↦ show aBar - a i ≤ aBar - aTilde by linarith [hlow i]).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    nlinarith

/-- Vector `L¹` dispersion bound around the mean for vectors bounded below by `aTilde`. -/
theorem sum_norm_l1_sub_avg_le (a : Fin N → EuclideanSpace ℝ (Fin d))
    (aTilde : EuclideanSpace ℝ (Fin d)) (hlow : ∀ i j, aTilde j ≤ a i j) :
    ∑ i : Fin N, ‖WithLp.toLp 1 (a i - (1 / (N : ℝ)) • ∑ i' : Fin N, a i').ofLp‖ ≤
      2 * ((N : ℝ) - 1) * ‖WithLp.toLp 1 ((1 / (N : ℝ)) • ∑ i' : Fin N, a i' - aTilde).ofLp‖ := by
  simp_rw [norm_toLp_one_eq_sum]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  rw [abs_of_nonneg (sub_nonneg.mpr (le_avg_of_forall_le hN fun i ↦ hlow i j))]
  exact sum_abs_sub_avg_le hN (fun i ↦ a i j) (aTilde j) (fun i ↦ hlow i j)

/-- Exact scalar `L¹` sum from a common lower bound `aTilde`. -/
theorem sum_abs_sub_lower_eq (a : Fin N → ℝ) (aTilde : ℝ) (hlow : ∀ i, aTilde ≤ a i) :
    ∑ i : Fin N, |a i - aTilde| = (N : ℝ) * |(1 / (N : ℝ)) * ∑ i' : Fin N, a i' - aTilde| := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [abs_of_nonneg (sub_nonneg.mpr (le_avg_of_forall_le hN hlow)),
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (hlow i)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

/-- Exact vector `L¹` sum from a common coordinatewise lower bound `aTilde`. -/
theorem sum_norm_l1_sub_lower_eq (a : Fin N → EuclideanSpace ℝ (Fin d))
    (aTilde : EuclideanSpace ℝ (Fin d)) (hlow : ∀ i j, aTilde j ≤ a i j) :
    ∑ i : Fin N, ‖WithLp.toLp 1 (a i - aTilde).ofLp‖ =
      (N : ℝ) * ‖WithLp.toLp 1 ((1 / (N : ℝ)) • ∑ i' : Fin N, a i' - aTilde).ofLp‖ := by
  simp_rw [norm_toLp_one_eq_sum]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  exact sum_abs_sub_lower_eq hN (fun i ↦ a i j) (aTilde j) (fun i ↦ hlow i j)
end

section Monotonicity
variable {mom : MomentumStrategy} {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ} {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
  (hK : ∀ τ, 0 < K τ) (hε : 0 < ε)

/-- Monotonicity of `localVHat` in the local step index `k`. -/
theorem localVHat_mono_k (t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin N) (j : Fin d) :
    localVHat mom sync x0 α β₁ β₂ ε K g t k₁ i j ≤
      localVHat mom sync x0 α β₁ β₂ ε K g t k₂ i j := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [localVHat_succ, sup_apply]; exact ih.trans (le_max_left _ _)

/-- Server round-start `vHat` is bounded coordinatewise by every local `vHat` within that round. -/
theorem roundState_vHat_le_localVHat (t k : ℕ) (i : Fin N) (j : Fin d) :
    (roundState mom sync x0 α β₁ β₂ ε K g t).vHat j ≤
      localVHat mom sync x0 α β₁ β₂ ε K g t k i j := by
  simpa only [localVHat_zero] using localVHat_mono_k (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (g := g) t (Nat.zero_le k) i j

section
include hN hK
/-- Round-boundary `flatVHatBar` is bounded coordinatewise by `(roundState ... t).vHat`. -/
theorem flatVHatBar_cumSteps_le_roundState_vHat (t : ℕ) (j : Fin d) :
    flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t) j ≤
      (roundState mom sync x0 α β₁ β₂ ε K g t).vHat j := by
  cases t with
  | zero => rw [cumSteps_zero, flatVHatBar_zero hN, roundState_zero, initServerState_vHat]
  | succ t =>
    rw [roundState_succ, serverUpdate_vHat, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul,
      euclid_sum_apply]
    have hc : ∀ i : Fin N, flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1)) i j =
        (localRollout mom α β₁ β₂ (roundState mom sync x0 α β₁ β₂ ε K g t)
          (fun k ↦ g t k i) (K t)).vHat j := fun i ↦ by
      rw [cumSteps_succ, flatVHat_cumSteps_add hK t (hK t) le_rfl i, localVHat_def, localTrace_def]
    simp_rw [hc]; cases sync with
    | average => simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, le_refl]
    | maximize =>
      dsimp only; exact avg_le_of_forall_le hN fun i ↦
        le_clientVecMax_apply (roundState mom .maximize x0 α β₁ β₂ ε K g t).vHat
          (fun i' ↦ (localRollout mom α β₁ β₂ (roundState mom .maximize x0 α β₁ β₂ ε K g t)
            (fun k ↦ g t k i') (K t)).vHat) i j

/-- Round-start `flatVHatBar` bounds every client's `flatVHat` throughout round `t`. -/
theorem flatVHatBar_cumSteps_le_flatVHat_cumSteps_add (t : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ K t)
    (i : Fin N) (j : Fin d) :
    flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t) j ≤
      flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i j := by
  rw [flatVHat_cumSteps_add hK t hk1 hk2 i]
  exact (flatVHatBar_cumSteps_le_roundState_vHat hN hK t j).trans
    (roundState_vHat_le_localVHat t k i j)

/-- Global coordinatewise monotonicity of `flatVHatBar` in `r`. -/
theorem flatVHatBar_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (j : Fin d) :
    flatVHatBar mom sync x0 α β₁ β₂ ε K g r₁ j ≤ flatVHatBar mom sync x0 α β₁ β₂ ε K g r₂ j := by
  induction r₂, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    refine ih.trans ?_; set t := adapRound K (r + 1); set k := adapLocalStep K (r + 1)
    have hdec : cumSteps K t + k = r + 1 := cumSteps_adapRound_add_adapLocalStep (Nat.succ_pos r)
    have hk1 : 1 ≤ k := adapLocalStep_pos K (r + 1)
    have hk2 : k ≤ K t := adapLocalStep_le hK (r + 1)
    rcases eq_or_lt_of_le hk1 with hke | hkg
    · rw [← hdec, show r = cumSteps K t by omega, flatVHatBar_def (r := cumSteps K t + k),
        PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
      exact le_avg_of_forall_le hN fun i ↦
        flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK t hk1 hk2 i j
    · rw [← hdec, show r = cumSteps K t + (k - 1) by omega, flatVHatBar_def, flatVHatBar_def]
      simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      rw [flatVHat_cumSteps_add hK t (by omega) (by omega) i, flatVHat_cumSteps_add hK t hk1 hk2 i]
      exact localVHat_mono_k t (Nat.sub_le k 1) i j

/-- Round-boundary `L¹` jump relative to `(roundState t).vHat` vs `flatVHatBar (cumSteps K t)`. -/
theorem norm_l1_flatVHat_cumSteps_add_one_sub_roundState_le (t : ℕ) (i : Fin N) :
    ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i -
        (roundState mom sync x0 α β₁ β₂ ε K g t).vHat).ofLp‖ ≤
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t)).ofLp‖ := by
  simp_rw [norm_toLp_one_eq_sum, PiLp.sub_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := flatVHatBar_cumSteps_le_roundState_vHat (mom := mom) (sync := sync) (x0 := x0)
    (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (g := g) hN hK t j
  have h2 : (roundState mom sync x0 α β₁ β₂ ε K g t).vHat j ≤
      flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i j := by
    rw [flatVHat_cumSteps_add hK t le_rfl (hK t) i]; exact roundState_vHat_le_localVHat t 1 i j
  rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith

include hε
/-- Round-boundary adaptive-rate jump `L¹` bound for both `sync = .average` and `.maximize`. -/
theorem norm_l1_flatTheta_cumSteps_add_one_sub_localEta_zero_le (t : ℕ) (i : Fin N) :
    ‖WithLp.toLp 1 (flatTheta mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i -
        localEta mom sync x0 α β₁ β₂ ε K g t 0 i).ofLp‖ ≤
      (1 / (2 * ε ^ 3)) * ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t)).ofLp‖ :=
  (norm_l1_flatTheta_sub_localEta_le hN hε (cumSteps K t + 1) t 0 i).trans
    (mul_le_mul_of_nonneg_left (by rw [localVHat_zero]; exact
      norm_l1_flatVHat_cumSteps_add_one_sub_roundState_le hN hK t i) (by positivity))
end
end Monotonicity

/-- Exact `L¹` additivity along coordinatewise nondecreasing triples. -/
theorem norm_l1_add_of_mono {a b c : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ j, a j ≤ b j) (hbc : ∀ j, b j ≤ c j) :
    ‖WithLp.toLp 1 (c - b).ofLp‖ + ‖WithLp.toLp 1 (b - a).ofLp‖ =
      ‖WithLp.toLp 1 (c - a).ofLp‖ := by
  simp only [norm_toLp_one_eq_sum, PiLp.sub_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hbc j)), abs_of_nonneg (sub_nonneg.mpr (hab j)),
    abs_of_nonneg (sub_nonneg.mpr ((hab j).trans (hbc j)))]; ring

/-- Exact `L¹` telescoping for a coordinatewise nondecreasing sequence. -/
theorem sum_norm_l1_of_mono {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ t₁ t₂ j, t₁ ≤ t₂ → u t₁ j ≤ u t₂ j) (m : ℕ) :
    ∑ t ∈ Finset.range m, ‖WithLp.toLp 1 (u (t + 1) - u t).ofLp‖ =
      ‖WithLp.toLp 1 (u m - u 0).ofLp‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    exact norm_l1_add_of_mono (hmono 0 m · (Nat.zero_le m)) (hmono m (m + 1) · (Nat.le_succ m))

/-- Sum of squared `L¹` increments of a coordinatewise nondecreasing sequence. -/
theorem sum_sq_norm_l1_le_of_mono {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ t₁ t₂ j, t₁ ≤ t₂ → u t₁ j ≤ u t₂ j) (m : ℕ) :
    ∑ t ∈ Finset.range m, ‖WithLp.toLp 1 (u (t + 1) - u t).ofLp‖ ^ 2 ≤
      ‖WithLp.toLp 1 (u m - u 0).ofLp‖ ^ 2 := by
  rw [← sum_norm_l1_of_mono hmono m]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- Sum of squared `L²` increments of a coordinatewise nondecreasing sequence. -/
theorem sum_norm_sq_le_of_mono {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hmono : ∀ t₁ t₂ j, t₁ ≤ t₂ → u t₁ j ≤ u t₂ j) (m : ℕ) :
    ∑ t ∈ Finset.range m, ‖u (t + 1) - u t‖ ^ 2 ≤ ‖u m - u 0‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.sum_sq_le_sq_sum_of_nonneg fun t _ ↦
    sub_nonneg.mpr (hmono t (t + 1) j (Nat.le_succ t))).trans_eq
    (by rw [Finset.sum_range_sub (fun t ↦ u t j) m])

/-- `L¹` additivity along any ordered triple of `localVHat` iterates within round `t`. -/
theorem norm_l1_localVHat_add {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (t : ℕ) {k₁ k₂ k₃ : ℕ}
    (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (i : Fin N) :
    ‖WithLp.toLp 1 (localVHat mom sync x0 α β₁ β₂ ε K g t k₃ i -
        localVHat mom sync x0 α β₁ β₂ ε K g t k₂ i).ofLp‖ +
      ‖WithLp.toLp 1 (localVHat mom sync x0 α β₁ β₂ ε K g t k₂ i -
        localVHat mom sync x0 α β₁ β₂ ε K g t k₁ i).ofLp‖ =
      ‖WithLp.toLp 1 (localVHat mom sync x0 α β₁ β₂ ε K g t k₃ i -
        localVHat mom sync x0 α β₁ β₂ ε K g t k₁ i).ofLp‖ :=
  norm_l1_add_of_mono (localVHat_mono_k t h12 i) (localVHat_mono_k t h23 i)

section
include hN
/-- `L¹` additivity along any ordered triple of `flatVHatBar` iterates. -/
theorem norm_l1_flatVHatBar_add {mom : MomentumStrategy} {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hK : ∀ τ, 0 < K τ)
    {r₁ r₂ r₃ : ℕ} (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) :
    ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g r₃ -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r₂).ofLp‖ +
      ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g r₂ -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r₁).ofLp‖ =
      ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g r₃ -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r₁).ofLp‖ :=
  norm_l1_add_of_mono (flatVHatBar_mono hN hK h12) (flatVHatBar_mono hN hK h23)

/-- Sharp scalar squared dispersion bound from a common lower bound `aTilde`. -/
theorem sum_sq_sub_avg_le (a : Fin N → ℝ) (aTilde : ℝ) (hlow : ∀ i, aTilde ≤ a i) :
    ∑ i : Fin N, (a i - (1 / (N : ℝ)) * ∑ i' : Fin N, a i') ^ 2 ≤
      (N : ℝ) * ((N : ℝ) - 1) * ((1 / (N : ℝ)) * ∑ i' : Fin N, a i' - aTilde) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set aBar : ℝ := (1 / (N : ℝ)) * ∑ i' : Fin N, a i'
  have hsy : ∑ i : Fin N, (a i - aTilde) = (N : ℝ) * (aBar - aTilde) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [aBar]; field_simp [hNpos.ne']
  have hvar : ∑ i : Fin N, (a i - aBar) ^ 2 =
      (∑ i : Fin N, (a i - aTilde) ^ 2) - (N : ℝ) * (aBar - aTilde) ^ 2 := by
    simp_rw [show ∀ i, (a i - aBar) ^ 2 = (a i - aTilde) ^ 2 - 2 * (aBar - aTilde) * (a i - aTilde)
      + (aBar - aTilde) ^ 2 from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsq : ∑ i : Fin N, (a i - aTilde) ^ 2 ≤ (∑ i : Fin N, (a i - aTilde)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hlow i)
  rw [hsy] at hsq; linarith

/-- Vector squared `L²` dispersion bound around the mean from a common lower bound `aTilde`. -/
theorem sum_norm_sq_sub_avg_le (a : Fin N → EuclideanSpace ℝ (Fin d))
    (aTilde : EuclideanSpace ℝ (Fin d)) (hlow : ∀ i j, aTilde j ≤ a i j) :
    ∑ i : Fin N, ‖a i - (1 / (N : ℝ)) • ∑ i' : Fin N, a i'‖ ^ 2 ≤
      (N : ℝ) * ((N : ℝ) - 1) * ‖(1 / (N : ℝ)) • ∑ i' : Fin N, a i' - aTilde‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  exact sum_sq_sub_avg_le hN (fun i ↦ a i j) (aTilde j) (fun i ↦ hlow i j)

/-- Vector squared `L²` bound relative to a common coordinatewise lower bound `aTilde`. -/
theorem sum_norm_sq_sub_lower_le (a : Fin N → EuclideanSpace ℝ (Fin d))
    (aTilde : EuclideanSpace ℝ (Fin d)) (hlow : ∀ i j, aTilde j ≤ a i j) :
    ∑ i : Fin N, ‖a i - aTilde‖ ^ 2 ≤
      (N : ℝ) ^ 2 * ‖(1 / (N : ℝ)) • ∑ i' : Fin N, a i' - aTilde‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
  have hs : ∑ i : Fin N, (a i j - aTilde j) =
      (N : ℝ) * ((1 / (N : ℝ)) * ∑ i' : Fin N, a i' j - aTilde j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  exact (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hlow i j)).trans_eq
    (by rw [hs]; ring)

/-- Popoviciu variance bound: for `0 ≤ u i ≤ B`, `∑ i, (u i - uBar) ^ 2 ≤ N * B ^ 2 / 4`. -/
theorem sum_sq_sub_avg_le_quarter {u : Fin N → ℝ} {B : ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) :
    ∑ i : Fin N, (u i - (1 / (N : ℝ)) * ∑ i' : Fin N, u i') ^ 2 ≤ (N : ℝ) * B ^ 2 / 4 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set uBar : ℝ := (1 / (N : ℝ)) * ∑ i' : Fin N, u i'
  have hsu : ∑ i : Fin N, u i = (N : ℝ) * uBar := by simp only [uBar]; field_simp [hNpos.ne']
  have hvar : ∑ i : Fin N, (u i - uBar) ^ 2 = (∑ i : Fin N, (u i) ^ 2) - (N : ℝ) * uBar ^ 2 := by
    simp_rw [show ∀ i, (u i - uBar) ^ 2 = (u i) ^ 2 - 2 * uBar * u i + uBar ^ 2 from fun _ ↦ by
      ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsu, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsq : ∑ i : Fin N, (u i) ^ 2 ≤ (N : ℝ) * B * uBar :=
    (Finset.sum_le_sum fun i _ ↦ show (u i) ^ 2 ≤ B * u i by nlinarith [hu0 i, huB i]).trans_eq
      (by rw [← Finset.mul_sum, hsu]; ring)
  nlinarith [hvar, hsq, sq_nonneg (uBar - B / 2), hNpos]
end
end DispersionAndMonotonicity

end Papers.arxiv_2309_09719
