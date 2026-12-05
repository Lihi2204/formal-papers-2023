module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements
public import Papers.arxiv_2305_17136.KineticProjection
public import Papers.arxiv_2305_17136.AccelerationEquations
public import Papers.arxiv_2305_17136.NonlinearConstraintExamples
public import Papers.arxiv_2305_17136.MotionExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Worked Example & Acceleration Errata Counterexamples (`arXiv:2305.17136v1`)

Explicit genuine-carrier counterexamples under all standing physical, rank, and regularity
hypotheses refuting the literal printed errata in Examples 12–15 and the acceleration-vector
coefficient displays of `nonolesempi.tex`:

- `ex12_samevel_eq2_literal_counterexample`: omitted `M^{(r)}` in `\label{eqsamevel}` eq. 2.
- `ex13_literal_counterexample`: `\mathcal{F}^{(q_1)}` and `+M_2(\alpha_1/\dot{q}_3)d\alpha_1` in
  Example 13.
- `coeffcdef_literal_overcount_counterexample`, `coeffrid_time_counterexample`: nested-sum
  over-counting in `\label{coeffcdef}` (`k = 2`) and omitted `\partial_t \alpha` in
  `\label{coeffrid}`.
- `ex14_psi_literal_counterexample`: printed `\Psi` in Example 14.
- `ex15_literal_counterexample`: spurious `M` in `C_i^i` and `\mathcal{F}^{(q_1)}` in
  `\label{velcost}` eq. 2.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix Topology

section Helpers

private lemma coord_pi_diff' {d : ℕ} {f : ℝ → Fin d → ℝ} {t : ℝ}
    (h : ∀ i : Fin d, DifferentiableAt ℝ (fun τ ↦ f τ i) t) :
    DifferentiableAt ℝ f t := differentiableAt_pi.mpr h

private lemma coord_diffAt' {d : ℕ} (j : Fin d) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ w j) v :=
  differentiableAt_pi.mp differentiableAt_id j

private lemma hasDerivAt_const_mul_cos' (c τ : ℝ) :
    HasDerivAt (fun s ↦ c * Real.cos s) (-(c * Real.sin τ)) τ := by
  simpa [mul_neg] using (Real.hasDerivAt_cos τ).const_mul c

private lemma hasDerivAt_const_mul_sin' (c τ : ℝ) :
    HasDerivAt (fun s ↦ c * Real.sin s) (c * Real.cos τ) τ :=
  (Real.hasDerivAt_sin τ).const_mul c

private lemma full_rank_square_rightInv {n : ℕ} (B G : Matrix (Fin n) (Fin n) ℝ)
    (hBG : B * G = 1) : B.rank = n := by
  refine le_antisymm (by simpa [Fintype.card_fin] using B.rank_le_card_height) ?_
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = (1 : Matrix (Fin n) (Fin n) ℝ).rank := Matrix.rank_one.symm
    _ = (B * G).rank := by rw [hBG]
    _ ≤ B.rank := Matrix.rank_mul_le_left B G

end Helpers

/-! ### Worked Examples 12–15 and Acceleration Coefficients -/

section WorkedExamplesErrata

/-- Counterexample showing literal equation 2 of `\label{eqsamevel}` (`nonolesempi.tex:1519`,
omitting the mass factor `M^{(r)}` on the second LHS term) fails on a genuine `N = 2` equal-speed
trajectory satisfying all hypotheses of `ex12SameSpeed_equationsOfMotion`. -/
theorem ex12_samevel_eq2_literal_counterexample :
    ∃ (M : Fin 2 → ℝ) (q : ℝ → Fin (2 * 2 + 1 + (2 - 1)) → ℝ)
      (F Φ : ℝ → Fin (3 * 2) → ℝ) (t : ℝ),
      (∀ i : Fin 2, 0 < M i) ∧
      (∀ j : Fin (2 - 1), 0 < (deriv q t ⟨0, by omega⟩) ^ 2 + (deriv q t ⟨1, by omega⟩) ^ 2 +
        (deriv q t ⟨2, by omega⟩) ^ 2 - ((deriv q t ⟨2 * j.val + 3, by omega⟩) ^ 2 +
          (deriv q t ⟨2 * j.val + 4, by omega⟩) ^ 2)) ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ) ∧
      (∀ᶠ τ in 𝓝 t, ∀ j : Fin (2 - 1),
        explicitConstraint (ex12SameSpeedAlpha 2 1) j (q τ) (deriv q τ) τ = 0) ∧
      SatisfiesNewton (massOfCoord M) (fun τ ↦ ex12SameSpeedCoords 2 (by decide) (q τ) τ) F Φ t ∧
      (∀ w : Fin (2 * 2 + 1) → ℝ, dotProduct (Φ t) (nncVirtualDisp
        (ex12SameSpeedCoords 2 (by decide)) (ex12SameSpeedAlpha 2 1) (q t)
        (projFirst (2 * 2 + 1) (2 - 1) (deriv q t)) t w) = 0) ∧
      let v_m := projFirst (2 * 2 + 1) (2 - 1) (deriv q t)
      let R₀ := ex12SameSpeedR 2 0 v_m
      let dR₀ := deriv (fun τ ↦ ex12SameSpeedR 2 0 (projFirst (2 * 2 + 1) (2 - 1) (deriv q τ))) t
      let Fq := fun k ↦ generalizedForce (F t) (ex12SameSpeedCoords 2 (by decide)) (q t) t k
      M 1 * deriv (fun τ ↦ deriv q τ (Fin.castAdd 1 3)) t - (v_m 3 / R₀) * dR₀ ≠
        Fq (Fin.castAdd 1 3) - (v_m 3 / R₀) * Fq (Fin.natAdd 5 0) := by
  let M : Fin 2 → ℝ := ![1, 2]
  let t₀ : ℝ := Real.pi / 6
  let q : ℝ → Fin 6 → ℝ := fun τ ↦ ![2 * τ, 0, 0, -2 * Real.cos τ, 0, 2 * Real.sin τ]
  let dq : ℝ → Fin 6 → ℝ := fun τ ↦ ![2, 0, 0, 2 * Real.sin τ, 0, 2 * Real.cos τ]
  let ddq : ℝ → Fin 6 → ℝ := fun τ ↦ ![0, 0, 0, 2 * Real.cos τ, 0, -2 * Real.sin τ]
  let F : ℝ → Fin 6 → ℝ := fun τ ↦
    linearMomentum (massOfCoord M) (ex12SameSpeedCoords 2 (by decide) (ddq τ) τ)
  let Φ : ℝ → Fin 6 → ℝ := fun _ ↦ 0
  have hq_diff : ∀ τ : ℝ, DifferentiableAt ℝ q τ := fun τ ↦ coord_pi_diff' fun i ↦ by
    fin_cases i
    · exact differentiableAt_id.const_mul _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact Real.differentiableAt_cos.const_mul _
    · exact differentiableAt_const _
    · exact Real.differentiableAt_sin.const_mul _
  have hdq_eq : deriv q = dq := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) τ :=
        ((hasDerivAt_id τ).const_mul 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      change deriv (fun s : ℝ ↦ 2 * s) τ = dq τ 0
      rw [hd.deriv]; simp [dq]
    · simp [q, dq]
    · simp [q, dq]
    · change deriv (fun s ↦ -2 * Real.cos s) τ = dq τ 3
      rw [(hasDerivAt_const_mul_cos' (-2) τ).deriv]; simp [dq]
    · simp [q, dq]
    · change deriv (fun s ↦ 2 * Real.sin s) τ = dq τ 5
      rw [(hasDerivAt_const_mul_sin' 2 τ).deriv]; simp [dq]
  have hdq_diff : ∀ τ : ℝ, DifferentiableAt ℝ (deriv q) τ := fun τ ↦ by
    rw [hdq_eq]; exact coord_pi_diff' fun i ↦ by
      fin_cases i
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact Real.differentiableAt_sin.const_mul _
      · exact differentiableAt_const _
      · exact Real.differentiableAt_cos.const_mul _
  have hddq_eq : deriv (deriv q) = ddq := by
    ext τ i; rw [← deriv_coord_apply (hdq_diff τ) i, hdq_eq]; fin_cases i
    · simp [dq, ddq]
    · simp [dq, ddq]
    · simp [dq, ddq]
    · change deriv (fun s ↦ 2 * Real.sin s) τ = ddq τ 3
      rw [(hasDerivAt_const_mul_sin' 2 τ).deriv]; simp [ddq]
    · simp [dq, ddq]
    · change deriv (fun s ↦ 2 * Real.cos s) τ = ddq τ 5
      rw [(hasDerivAt_const_mul_cos' 2 τ).deriv]; simp [ddq]
  have hnbhd : ∀ᶠ τ in 𝓝 t₀, 0 < τ ∧ τ < Real.pi / 2 :=
    isOpen_Ioo.mem_nhds ⟨by dsimp [t₀]; positivity, by dsimp [t₀]; linarith [Real.pi_pos]⟩
  have hconstr : ∀ᶠ τ in 𝓝 t₀, ∀ j : Fin 1,
      explicitConstraint (ex12SameSpeedAlpha 2 1) j (q τ) (deriv q τ) τ = 0 :=
    hnbhd.mono fun τ ⟨_, hhi⟩ j ↦ by
      obtain rfl := Subsingleton.elim j 0
      have hcpos : 0 ≤ 2 * Real.cos τ :=
        mul_nonneg (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).le
      rw [explicitConstraint_apply, ex12SameSpeedAlpha_apply, hdq_eq]
      simp only [projFirst_apply, dq]
      change 2 * Real.cos τ -
          1 * Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 - ((2 * Real.sin τ) ^ 2 + 0 ^ 2)) = 0
      rw [one_mul, show (2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 - ((2 * Real.sin τ) ^ 2 + 0 ^ 2) =
          (2 * Real.cos τ) ^ 2 by
        linear_combination -4 * Real.sin_sq_add_cos_sq τ, Real.sqrt_sq hcpos, sub_self]
  have hpos : ∀ j : Fin 1, 0 < (deriv q t₀ ⟨0, by omega⟩) ^ 2 + (deriv q t₀ ⟨1, by omega⟩) ^ 2 +
      (deriv q t₀ ⟨2, by omega⟩) ^ 2 - ((deriv q t₀ ⟨2 * j.val + 3, by omega⟩) ^ 2 +
        (deriv q t₀ ⟨2 * j.val + 4, by omega⟩) ^ 2) := fun j ↦ by
    obtain rfl := Subsingleton.elim j 0
    rw [hdq_eq]; simp [dq, t₀, Real.sin_pi_div_six]
  have hnewton : SatisfiesNewton (massOfCoord M)
      (fun τ ↦ ex12SameSpeedCoords 2 (by decide) (q τ) τ) F Φ t₀ := by
    rw [satisfiesNewton_iff]
    have hQ : (fun τ ↦ linearMomentum (massOfCoord M)
        (deriv (fun s ↦ ex12SameSpeedCoords 2 (by decide) (q s) s) τ)) =
        fun τ ↦ linearMomentum (massOfCoord M) (ex12SameSpeedCoords 2 (by decide) (dq τ) τ) := by
      ext τ i; rw [linearMomentum_apply, linearMomentum_apply]; congr 1
      have hcdq : DifferentiableAt ℝ (fun s ↦ ex12SameSpeedCoords 2 (by decide) (q s) s) τ :=
        coord_pi_diff' fun a ↦ by
          simp only [ex12SameSpeedCoords_apply]; exact differentiableAt_pi.mp (hq_diff τ) _
      rw [← deriv_coord_apply hcdq i]
      simp only [ex12SameSpeedCoords_apply, ← hdq_eq, deriv_coord_apply (hq_diff τ)]
    rw [hQ]; ext i; simp only [Φ, Pi.add_apply, Pi.zero_apply, add_zero]
    have hd_all : ∀ j : Fin 6, DifferentiableAt ℝ (fun τ ↦ linearMomentum (massOfCoord M)
        (ex12SameSpeedCoords 2 (by decide) (dq τ) τ) j) t₀ := fun j ↦ by
      simp only [linearMomentum_apply, ex12SameSpeedCoords_apply]
      have hd_c : ∀ k : Fin 6, DifferentiableAt ℝ (fun τ ↦ dq τ k) t₀ := by
        rw [← hdq_eq]; exact differentiableAt_pi.mp (hdq_diff t₀)
      exact (hd_c _).const_mul _
    rw [← deriv_coord_apply (coord_pi_diff' hd_all) i]
    have hddq_c : ∀ k : Fin 6, deriv (fun τ ↦ dq τ k) t₀ = ddq t₀ k := fun k ↦ by
      rw [← hdq_eq, deriv_coord_apply (hdq_diff t₀), hddq_eq]
    simp only [F, linearMomentum_apply, ex12SameSpeedCoords_apply, deriv_const_mul_field']
    rw [hddq_c]
  have heq := (ex12SameSpeed_equationsOfMotion (by decide : 1 ≤ 2) (one_pow 2) M q F Φ t₀ hpos
    (Filter.Eventually.of_forall hq_diff) (Filter.Eventually.of_forall hdq_diff) hconstr hnewton
    (fun _ ↦ by simp [Φ, dotProduct])).2 3 (by decide)
  refine ⟨M, q, F, Φ, t₀, fun i ↦ by fin_cases i <;> norm_num [M], hpos,
    Filter.Eventually.of_forall hq_diff, Filter.Eventually.of_forall hdq_diff, hconstr, hnewton,
    fun _ ↦ by simp [Φ, dotProduct], ?_⟩
  have hdR : deriv (fun τ ↦ ex12SameSpeedR 2 0 (projFirst 5 1 (deriv q τ))) t₀ = -1 := by
    have hev : (fun τ ↦ ex12SameSpeedR 2 0 (projFirst 5 1 (deriv q τ))) =ᶠ[𝓝 t₀]
        fun τ ↦ 2 * Real.cos τ := hnbhd.mono fun τ ⟨_, hhi⟩ ↦ by
      have hcpos : 0 ≤ 2 * Real.cos τ :=
        mul_nonneg (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).le
      dsimp only; rw [ex12SameSpeedR_apply, hdq_eq]; simp only [projFirst_apply, dq]
      change Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 - ((2 * Real.sin τ) ^ 2 + 0 ^ 2)) =
          2 * Real.cos τ
      rw [show (2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 - ((2 * Real.sin τ) ^ 2 + 0 ^ 2) =
          (2 * Real.cos τ) ^ 2 by
        linear_combination -4 * Real.sin_sq_add_cos_sq τ, Real.sqrt_sq hcpos]
    rw [hev.deriv_eq, (hasDerivAt_const_mul_cos' 2 t₀).deriv, Real.sin_pi_div_six]; norm_num
  have hvm3 : projFirst 5 1 (deriv q t₀) 3 = 1 := by
    rw [projFirst_apply, hdq_eq]; simp [dq, t₀, Real.sin_pi_div_six]
  have hR0 : ex12SameSpeedR 2 0 (projFirst 5 1 (deriv q t₀)) = Real.sqrt 3 := by
    rw [ex12SameSpeedR_apply, projFirst_apply, hdq_eq]; simp [dq, t₀, Real.sin_pi_div_six]
    norm_num
  dsimp only at heq ⊢
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    show (⟨((3 : Fin 5).val - 3) / 2, by decide⟩ : Fin 1) = 0 from rfl,
    show (⟨((3 : Fin 5).val - 3) / 2 + 1, by decide⟩ : Fin 2) = 1 from rfl, one_mul] at heq
  intro hbad
  rw [hdR, hvm3, hR0] at heq hbad
  have hdiff : M 1 * (1 / Real.sqrt 3 * -1) = (1 / Real.sqrt 3 * -1) := by
    linarith [heq, hbad]
  have hM1 : M 1 = 2 := rfl
  rw [hM1] at hdiff
  have hinv : (1 : ℝ) / Real.sqrt 3 = 0 := by linarith
  simp at hinv

/-- Counterexample showing the literal Example 13 equations (`nonolesempi.tex:1614-1621`, using
`\mathcal{F}^{(q_1)}` in eq. 2 and `+ M_2 (\alpha_1/\dot{q}_3) d\alpha_1` in eq. 3) fail on a
genuine two-particle trajectory satisfying all hypotheses of `ex13_equationsOfMotion`. -/
theorem ex13_literal_counterexample :
    ∃ (M₁ M₂ : ℝ) (q : ℝ → Fin (5 + 1) → ℝ) (F Φ : ℝ → Fin 6 → ℝ) (t : ℝ),
      0 < M₁ ∧ 0 < M₂ ∧ deriv q t 2 ≠ 0 ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ) ∧
      (∀ᶠ τ in 𝓝 t, explicitConstraint ex13Alpha 0 (q τ) (deriv q τ) τ = 0) ∧
      SatisfiesNewton (ex13Mass M₁ M₂) q F Φ t ∧
      (∀ w : Fin 5 → ℝ, dotProduct (Φ t)
        (nncVirtualDisp (fun q' _ ↦ q') ex13Alpha (q t) (projFirst 5 1 (deriv q t)) t w) = 0) ∧
      let v₂ := deriv q t 2
      let v₄ := deriv q t 4
      let a₁ := deriv (fun τ ↦ deriv q τ 1) t; let a₂ := deriv (fun τ ↦ deriv q τ 2) t
      let α₁ := ex13Alpha 0 (q t) (projFirst 5 1 (deriv q t)) t
      let dα₁ := deriv (fun τ ↦ ex13Alpha 0 (q τ) (projFirst 5 1 (deriv q τ)) τ) t
      M₁ * a₁ - M₂ * (v₄ / v₂) * dα₁ ≠ F t 0 - (v₄ / v₂) * F t 5 ∧
      M₁ * a₂ + M₂ * (α₁ / v₂) * dα₁ ≠ F t 2 - (α₁ / v₂) * F t 5 := by
  let M₁ : ℝ := 1
  let M₂ : ℝ := 2
  let q : ℝ → Fin 6 → ℝ := fun τ ↦ ![τ, (1 / 2 : ℝ) * τ ^ 2, τ, 0, τ, -((1 / 2 : ℝ) * τ ^ 2)]
  let dq : ℝ → Fin 6 → ℝ := fun τ ↦ ![1, τ, 1, 0, 1, -τ]
  let F : ℝ → Fin 6 → ℝ := fun _ ↦ ![0, 1, 0, 0, 0, -2]
  let Φ : ℝ → Fin 6 → ℝ := fun _ ↦ 0
  have hq_diff : ∀ τ : ℝ, DifferentiableAt ℝ q τ := fun τ ↦ coord_pi_diff' fun i ↦ by
    fin_cases i <;> first | exact differentiableAt_id | exact differentiableAt_const _ |
      exact ((differentiableAt_id.pow 2).const_mul _) |
      exact ((differentiableAt_id.pow 2).const_mul _).neg
  have hdq_eq : deriv q = dq := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · simp [q, dq]
    · have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
          ((1 / 2 : ℝ) * (2 * τ ^ (2 - 1) * 1)) τ :=
        (((hasDerivAt_id τ).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) τ = dq τ 1
      rw [hd.deriv]; simp [dq]
    · simp [q, dq]
    · simp [q, dq]
    · simp [q, dq]
    · have hd : HasDerivAt (fun s ↦ -((1 / 2 : ℝ) * s ^ 2))
          (-((1 / 2 : ℝ) * (2 * τ ^ (2 - 1) * 1))) τ :=
        ((((hasDerivAt_id τ).pow 2).const_mul (1 / 2 : ℝ)).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun s ↦ -((1 / 2 : ℝ) * s ^ 2)) τ = dq τ 5
      rw [hd.deriv]; simp [dq]
  have hdq_diff : ∀ τ : ℝ, DifferentiableAt ℝ (deriv q) τ := fun τ ↦ by
    rw [hdq_eq]; exact coord_pi_diff' fun i ↦ by
      fin_cases i <;> first | exact differentiableAt_id | exact differentiableAt_id.neg |
        exact differentiableAt_const _
  have hconstr : ∀ τ : ℝ, explicitConstraint ex13Alpha 0 (q τ) (deriv q τ) τ = 0 := fun τ ↦ by
    rw [explicitConstraint_apply, ex13Alpha_apply, hdq_eq]; simp [dq, projFirst_apply]
  have hnewton : SatisfiesNewton (ex13Mass M₁ M₂) q F Φ 1 := by
    rw [satisfiesNewton_iff]
    have hQ : (fun τ ↦ linearMomentum (ex13Mass M₁ M₂) (deriv q τ)) =
        fun τ ↦ ![1, τ, 1, 0, 2, -2 * τ] := by
      ext τ i; rw [linearMomentum_apply, hdq_eq]; fin_cases i <;>
        simp [ex13Mass_apply, dq, M₁, M₂]
    rw [hQ]; ext i
    have hd_all : DifferentiableAt ℝ (fun τ : ℝ ↦ (![1, τ, 1, 0, 2, -2 * τ] : Fin 6 → ℝ)) 1 :=
      coord_pi_diff' fun j ↦ by
        fin_cases j <;> first | exact differentiableAt_const _ | exact differentiableAt_id |
          exact differentiableAt_id.const_mul (-2)
    rw [← deriv_coord_apply hd_all i]; fin_cases i
    · simp [F, Φ]
    · simp [F, Φ]
    · simp [F, Φ]
    · simp [F, Φ]
    · simp [F, Φ]
    · change deriv (fun τ : ℝ ↦ -2 * τ) 1 = F 1 5 + Φ 1 5
      rw [((hasDerivAt_id 1).const_mul (-2)).deriv]; norm_num [F, Φ]
  have hv2 : deriv q 1 2 ≠ 0 := by rw [hdq_eq]; simp [dq]
  refine ⟨M₁, M₂, q, F, Φ, 1, by norm_num, by norm_num, hv2,
    Filter.Eventually.of_forall hq_diff, Filter.Eventually.of_forall hdq_diff,
    Filter.Eventually.of_forall hconstr, hnewton, fun _ ↦ by simp [Φ, dotProduct], ?_⟩
  have hdα : deriv (fun τ ↦ ex13Alpha 0 (q τ) (projFirst 5 1 (deriv q τ)) τ) 1 = -1 := by
    have hev : (fun τ ↦ ex13Alpha 0 (q τ) (projFirst 5 1 (deriv q τ)) τ) = fun τ ↦ -τ :=
      funext fun τ ↦ by rw [ex13Alpha_apply, hdq_eq]; simp [dq, projFirst_apply]
    rw [hev]; norm_num
  have ha1 : deriv (fun τ ↦ deriv q τ 1) 1 = 1 := by rw [hdq_eq]; simp [dq]
  have ha2 : deriv (fun τ ↦ deriv q τ 2) 1 = 0 := by rw [hdq_eq]; simp [dq]
  dsimp only
  rw [hdα, ha1, ha2, hdq_eq]
  simp [dq, ex13Alpha_apply, projFirst_apply, F, M₁, M₂]; norm_num

/-- Counterexample showing literal `\label{coeffcdef}` (`nonolesempi.tex:1678-1694`, placing
single-index terms inside `\sum_{\nu,\mu=1}^k` / `\sum_{\nu,\mu,p=1}^k`) strictly over-counts all
three coefficients `C_r^j`, `E_r^j`, and `G_r` when `k = 2`, under full mass positivity, full
coordinate-map rank, and `C^3` / `C^2` regularity hypotheses. -/
theorem coeffcdef_literal_overcount_counterexample :
    ∃ (mMass : Fin 3 → ℝ) (X : (Fin (1 + 2) → ℝ) → ℝ → Fin 3 → ℝ)
      (α : Fin 2 → (Fin (1 + 2) → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ)
      (q : Fin (1 + 2) → ℝ) (v_m : Fin 1 → ℝ) (t : ℝ),
      (∀ i : Fin 3, 0 < mMass i) ∧
      (posParamJacobian X q t).rank = 3 ∧
      (∀ a : Fin 3, ContDiffAt ℝ 3 (fun p : (Fin (1 + 2) → ℝ) × ℝ ↦ X p.1 p.2 a) (q, t)) ∧
      (∀ ν : Fin 2, ContDiffAt ℝ 2
        (fun p : (Fin (1 + 2) → ℝ) × (Fin 1 → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) (q, v_m, t)) ∧
      let g := metricCoeff mMass X q t
      let ξ := accelXi mMass X q t
      let η := accelEta mMass X q t
      let ζ := accelZeta mMass X q t
      let da := fun (r : Fin 1) (ν : Fin 2) ↦ partialDeriv r (fun w ↦ α ν q w t) v_m
      let dqa := fun (j : Fin (1 + 2)) (ν : Fin 2) ↦ partialDeriv j (fun q' ↦ α ν q' v_m t) q
      let dta := fun ν : Fin 2 ↦ deriv (fun s ↦ α ν q v_m s) t
      let litC := g (Fin.castAdd 2 0) (Fin.castAdd 2 0) + ∑ ν : Fin 2, ∑ μ : Fin 2,
        (g (Fin.castAdd 2 0) (Fin.natAdd 1 ν) * da 0 ν +
         g (Fin.natAdd 1 ν) (Fin.castAdd 2 0) * da 0 ν +
         g (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) * da 0 μ * da 0 ν)
      let litE := ∑ ν : Fin 2, ∑ μ : Fin 2,
          (2 * ξ (Fin.castAdd 2 0) (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) * α ν q v_m t +
           g (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) * dqa (Fin.castAdd 2 0) ν +
           2 * η (Fin.castAdd 2 0) (Fin.natAdd 1 μ)) * da 0 μ +
        ∑ ν : Fin 2, (2 * ξ (Fin.castAdd 2 0) (Fin.natAdd 1 ν) (Fin.castAdd 2 0) * α ν q v_m t +
           g (Fin.natAdd 1 ν) (Fin.castAdd 2 0) * dqa (Fin.castAdd 2 0) ν) +
        2 * η (Fin.castAdd 2 0) (Fin.castAdd 2 0)
      let litG := ∑ ν : Fin 2, ∑ μ : Fin 2, ∑ p : Fin 2,
          (α μ q v_m t * (ξ (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) (Fin.natAdd 1 p) * α ν q v_m t +
             g (Fin.natAdd 1 ν) (Fin.natAdd 1 p) * dqa (Fin.natAdd 1 μ) ν) +
           2 * η (Fin.natAdd 1 ν) (Fin.natAdd 1 p) * α ν q v_m t +
           g (Fin.natAdd 1 ν) (Fin.natAdd 1 p) * dta ν + ζ (Fin.natAdd 1 p)) * da 0 p +
        ∑ ν : Fin 2, ∑ μ : Fin 2, α μ q v_m t *
          (ξ (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) (Fin.castAdd 2 0) * α ν q v_m t +
           g (Fin.natAdd 1 ν) (Fin.castAdd 2 0) * dqa (Fin.natAdd 1 μ) ν) +
        ∑ ν : Fin 2, (2 * η (Fin.natAdd 1 ν) (Fin.castAdd 2 0) * α ν q v_m t +
           g (Fin.natAdd 1 ν) (Fin.castAdd 2 0) * dta ν) +
        ζ (Fin.castAdd 2 0)
      litC ≠ accelCoeffC mMass X α q v_m t 0 0 ∧
      litE ≠ accelCoeffE mMass X α q v_m t 0 0 ∧
      litG ≠ accelCoeffG mMass X α q v_m t 0 := by
  let mMass : Fin 3 → ℝ := ![1, 1, 1]
  let X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ := fun q s ↦
    ![q 0 + q 1 + q 2, s * q 0 + s * q 1, s ^ 2 * q 1]
  let α : Fin 2 → (Fin 3 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ := fun _ q w s ↦ w 0 + s
  let q₀ : Fin 3 → ℝ := 0
  let v₀ : Fin 1 → ℝ := ![1]
  have hX0 (s : ℝ) : (fun q' : Fin 3 → ℝ ↦ X q' s 0) = fun q' ↦ q' 0 + q' 1 + q' 2 := rfl
  have hX1 (s : ℝ) : (fun q' : Fin 3 → ℝ ↦ X q' s 1) = fun q' ↦ s * q' 0 + s * q' 1 := rfl
  have hX2 (s : ℝ) : (fun q' : Fin 3 → ℝ ↦ X q' s 2) = fun q' ↦ s ^ 2 * q' 1 := rfl
  have hpos_X (k : Fin 3) (q' : Fin 3 → ℝ) (s : ℝ) : posParamPartial X q' s k = match k with
      | 0 => ![1, s, 0] | 1 => ![1, s, s ^ 2] | 2 => ![1, 0, 0] := by
    ext p; rw [posParamPartial_apply]
    have hc := fun i : Fin 3 ↦ coord_diffAt' i q'
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl <;>
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) p with rfl | rfl | rfl
    · rw [hX0, partialDeriv_add _ ((hc 0).fun_add (hc 1)) (hc 2),
        partialDeriv_add _ (hc 0) (hc 1), partialDeriv_coord, partialDeriv_coord,
        partialDeriv_coord]; norm_num
    · rw [hX1, partialDeriv_add _ ((hc 0).const_mul s) ((hc 1).const_mul s),
        partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
      norm_num
    · rw [hX2, partialDeriv_const_mul, partialDeriv_coord]; norm_num
    · rw [hX0, partialDeriv_add _ ((hc 0).fun_add (hc 1)) (hc 2),
        partialDeriv_add _ (hc 0) (hc 1), partialDeriv_coord, partialDeriv_coord,
        partialDeriv_coord]; norm_num
    · rw [hX1, partialDeriv_add _ ((hc 0).const_mul s) ((hc 1).const_mul s),
        partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
      norm_num
    · rw [hX2, partialDeriv_const_mul, partialDeriv_coord]; norm_num
    · rw [hX0, partialDeriv_add _ ((hc 0).fun_add (hc 1)) (hc 2),
        partialDeriv_add _ (hc 0) (hc 1), partialDeriv_coord, partialDeriv_coord,
        partialDeriv_coord]; norm_num
    · rw [hX1, partialDeriv_add _ ((hc 0).const_mul s) ((hc 1).const_mul s),
        partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
      norm_num
    · rw [hX2, partialDeriv_const_mul, partialDeriv_coord]; norm_num
  have hrank : (posParamJacobian X q₀ 1).rank = 3 := by
    let G : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, -1], ![0, 0, 1], ![1, -1, 0]]
    refine full_rank_square_rightInv _ G ?_
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [posParamJacobian_apply, hpos_X]
    fin_cases a <;> fin_cases b <;> simp [G]
  have hX_cd : ∀ a : Fin 3,
      ContDiffAt ℝ 3 (fun p : (Fin (1 + 2) → ℝ) × ℝ ↦ X p.1 p.2 a) (q₀, 1) := fun a ↦ by
    have hq0 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_fst
    have hq1 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_fst
    have hq2 : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_fst
    have hs : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2) := contDiff_snd
    fin_cases a
    · exact ((hq0.add hq1).add hq2).contDiffAt
    · exact ((hs.mul hq0).add (hs.mul hq1)).contDiffAt
    · exact ((hs.pow 2).mul hq1).contDiffAt
  have hα_cd : ∀ ν : Fin 2, ContDiffAt ℝ 2
      (fun p : (Fin (1 + 2) → ℝ) × (Fin 1 → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q₀, v₀, 1) := fun _ ↦
    (((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_snd)).add
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  have htime_X (q' : Fin 3 → ℝ) (s : ℝ) :
      timeParamPartial X q' s = ![0, q' 0 + q' 1, 2 * s * q' 1] := by
    ext p; rw [timeParamPartial_apply]
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) p with rfl | rfl | rfl
    · simp [X]
    · have h1 : HasDerivAt (fun τ ↦ τ * q' 0 + τ * q' 1) (1 * q' 0 + 1 * q' 1) s :=
        (((hasDerivAt_id s).mul_const (q' 0)).add ((hasDerivAt_id s).mul_const (q' 1))
          ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun τ ↦ τ * q' 0 + τ * q' 1) s = q' 0 + q' 1
      rw [h1.deriv]; ring
    · have h2 : HasDerivAt (fun τ ↦ τ ^ 2 * q' 1) (2 * s ^ (2 - 1) * 1 * q' 1) s :=
        (((hasDerivAt_id s).pow 2).mul_const (q' 1)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      change deriv (fun τ ↦ τ ^ 2 * q' 1) s = 2 * s * q' 1
      rw [h2.deriv]; ring
  have hg (a b : Fin 3) : metricCoeff mMass X q₀ 1 a b =
      dotProduct (posParamPartial X q₀ 1 a) (posParamPartial X q₀ 1 b) := by
    simp only [metricCoeff_apply, dotProduct, linearMomentum_apply, mMass]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    fin_cases p <;> simp
  have hda (ν : Fin 2) : partialDeriv 0 (fun w ↦ α ν q₀ w 1) v₀ = 1 := by
    rw [show (fun w ↦ α ν q₀ w 1) = fun w ↦ w 0 + 1 from rfl,
      partialDeriv_add 0 (coord_diffAt' 0 v₀) (differentiableAt_const 1),
      partialDeriv_coord_self, partialDeriv_const, add_zero]
  have hdqa (j : Fin 3) (ν : Fin 2) : partialDeriv j (fun q' ↦ α ν q' v₀ 1) q₀ = 0 := by
    rw [show (fun q' ↦ α ν q' v₀ 1) = fun _ ↦ v₀ 0 + 1 from rfl, partialDeriv_const]
  have hdta (ν : Fin 2) : deriv (fun s ↦ α ν q₀ v₀ s) 1 = 1 := by simp [α]
  have hξ (a b c : Fin 3) : accelXi mMass X q₀ 1 a b c = 0 := by
    simp only [accelXi_apply, dotProduct, linearMomentum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [show (fun q' ↦ posParamPartial X q' 1 b p) = fun _ ↦ posParamPartial X q₀ 1 b p from
      funext fun q' ↦ by rw [hpos_X b q' 1, hpos_X b q₀ 1], partialDeriv_const]
    simp
  have hη (a b : Fin 3) : accelEta mMass X q₀ 1 a b = match a, b with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 3 | _, _ => 0 := by
    have hpd (a' p : Fin 3) : partialDeriv a' (fun q' ↦ timeParamPartial X q' 1 p) q₀ =
        match a', p with | 0, 1 => 1 | 1, 1 => 1 | 1, 2 => 2 | _, _ => 0 := by
      have hc := fun i : Fin 3 ↦ coord_diffAt' i q₀
      have ht0 : (fun q' : Fin 3 → ℝ ↦ timeParamPartial X q' 1 0) = fun _ ↦ 0 :=
        funext fun q' ↦ by rw [htime_X]; rfl
      have ht1 : (fun q' : Fin 3 → ℝ ↦ timeParamPartial X q' 1 1) = fun q' ↦ q' 0 + q' 1 :=
        funext fun q' ↦ by rw [htime_X]; rfl
      have ht2 : (fun q' : Fin 3 → ℝ ↦ timeParamPartial X q' 1 2) = fun q' ↦ 2 * q' 1 :=
        funext fun q' ↦ by rw [htime_X]; simp
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a' with rfl | rfl | rfl <;>
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) p with rfl | rfl | rfl
      · rw [ht0, partialDeriv_const]; rfl
      · rw [ht1, partialDeriv_add _ (hc 0) (hc 1), partialDeriv_coord, partialDeriv_coord]
        norm_num
      · rw [ht2, partialDeriv_const_mul, partialDeriv_coord]; norm_num
      · rw [ht0, partialDeriv_const]; rfl
      · rw [ht1, partialDeriv_add _ (hc 0) (hc 1), partialDeriv_coord, partialDeriv_coord]
        norm_num
      · rw [ht2, partialDeriv_const_mul, partialDeriv_coord]; norm_num
      · rw [ht0, partialDeriv_const]; rfl
      · rw [ht1, partialDeriv_add _ (hc 0) (hc 1), partialDeriv_coord, partialDeriv_coord]
        norm_num
      · rw [ht2, partialDeriv_const_mul, partialDeriv_coord]; norm_num
    simp only [accelEta_apply, dotProduct, linearMomentum_apply, mMass, Fin.sum_univ_three,
      hpos_X, hpd]
    fin_cases a <;> fin_cases b <;> simp
    norm_num
  have hζ (a : Fin 3) : accelZeta mMass X q₀ 1 a = 0 := by
    have htp : ∀ p : Fin 3, (fun s ↦ timeParamPartial X q₀ s p) = fun _ ↦ 0 := fun p ↦
      funext fun s ↦ by rw [htime_X]; fin_cases p <;> simp [q₀]
    rw [accelZeta_apply]
    simp only [htp, deriv_const, linearMomentum_apply, mul_zero, dotProduct, zero_mul,
      Finset.sum_const_zero]
  refine ⟨mMass, X, α, q₀, v₀, 1, fun i ↦ by fin_cases i <;> norm_num [mMass], hrank, hX_cd,
    hα_cd, ?_⟩
  dsimp only
  rw [accelCoeffC_apply, accelCoeffE_apply, accelCoeffG_apply]
  simp only [Fin.sum_univ_two, Fin.reduceCastAdd, Fin.reduceNatAdd,
    hg, hpos_X, hda, hdqa, hdta, hξ, hη, hζ, dotProduct, Fin.sum_univ_three]
  dsimp only [α, v₀]
  norm_num

/-- Counterexample showing the Cartesian remainder formula `\label{coeffrid}`
(`nonolesempi.tex:1752-1755`) omits the explicit time-derivative term `\partial_t \alpha_\nu` when
`\alpha_\nu` depends explicitly on `t`, under mass positivity and `C^2` regularity. -/
theorem coeffrid_time_counterexample :
    ∃ (mMass : Fin (1 + 1) → ℝ)
      (α : Fin 1 → (Fin (1 + 1) → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ)
      (q : Fin (1 + 1) → ℝ) (v_m : Fin 1 → ℝ) (t : ℝ),
      (∀ i : Fin (1 + 1), 0 < mMass i) ∧
      (∀ ν : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin (1 + 1) → ℝ) × (Fin 1 → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) (q, v_m, t)) ∧
      accelCoeffG mMass (fun q' _ ↦ q') α q v_m t 0 ≠
        ∑ ν : Fin 1, ∑ μ : Fin 1, mMass (Fin.natAdd 1 ν) * α μ q v_m t *
          partialDeriv (Fin.natAdd 1 μ) (fun q' ↦ α ν q' v_m t) q *
          partialDeriv 0 (fun w ↦ α ν q w t) v_m := by
  have hcd : ∀ ν : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin (1 + 1) → ℝ) × (Fin 1 → ℝ) × ℝ ↦ p.2.2 * p.2.1 0) (0, ![1], 1) := fun _ ↦
    ((contDiff_snd.comp contDiff_snd).mul
      ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
        (contDiff_fst.comp contDiff_snd))).contDiffAt
  refine ⟨![1, 1], fun _ _ w s ↦ s * w 0, 0, ![1], 1,
    fun i ↦ by fin_cases i <;> norm_num, hcd, ?_⟩
  rw [accelCoeffG_cartesian]
  have h1 : partialDeriv 0 (fun w : Fin 1 → ℝ ↦ (1 : ℝ) * w 0) ![1] = 1 := by
    rw [partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  have h2 : partialDeriv (Fin.natAdd 1 (0 : Fin 1))
      (fun _ : Fin (1 + 1) → ℝ ↦ (1 : ℝ) * (![1] : Fin 1 → ℝ) 0) 0 = 0 := by
    rw [partialDeriv_const]
  have h3 : deriv (fun s : ℝ ↦ s * (![1] : Fin 1 → ℝ) 0) 1 = 1 := by simp
  simp only [Fin.sum_univ_one, h1, h2, h3]
  norm_num [Fin.natAdd]

/-- Counterexample showing the literal `\Psi` printed in Example 14 (`nonolesempi.tex:1795`)
breaks the second nonholonomic pendulum equation of motion along a genuine trajectory
satisfying all hypotheses of `ex14_equationsOfMotion`. -/
theorem ex14_psi_literal_counterexample :
    ∃ (a b : ℝ) (M : Fin 4 → ℝ) (q : ℝ → Fin (3 + 1) → ℝ) (F Φ : ℝ → Fin 4 → ℝ) (t : ℝ),
      (∀ i : Fin 4, 0 < M i) ∧
      nonolPendD a b (q t) (projFirst 3 1 (deriv q t)) ≠ 0 ∧
      nonolPendP a b (q t) ≠ 0 ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) ∧
      DifferentiableAt ℝ (deriv q) t ∧
      (∀ᶠ τ in 𝓝 t, explicitConstraint (nonolPendAlpha a b) 0 (q τ) (deriv q τ) τ = 0) ∧
      SatisfiesNewton M q F Φ t ∧
      (∀ w : Fin 3 → ℝ, dotProduct (Φ t) (nncVirtualDisp (fun q' _ ↦ q')
        (nonolPendAlpha a b) (q t) (projFirst 3 1 (deriv q t)) t w) = 0) ∧
      let v_m := projFirst 3 1 (deriv q t)
      let a_m := fun j : Fin 3 ↦ deriv (fun τ ↦ deriv q τ (Fin.castAdd 1 j)) t
      let N := nonolPendN a b (q t) v_m
      let D := nonolPendD a b (q t) v_m
      let P := nonolPendP a b (q t)
      let litPsi := M 3 * (P / D ^ 4) * (P * v_m 2 * (v_m 1 * a_m 0 - v_m 0 * a_m 1) -
        N * D * a_m 2 - (b * v_m 0 - a * v_m 1) * ((a * (q t 2) + b * (q t 3)) *
          (v_m 0 ^ 2 + v_m 1 ^ 2) - v_m 2 * (D - (N / D) * v_m 2)))
      M 1 * a_m 1 - v_m 0 * v_m 2 * (litPsi + (P / D ^ 2) * F t 3) ≠ F t 1 := by
  let M : Fin 4 → ℝ := fun _ ↦ 1
  let q : ℝ → Fin 4 → ℝ := fun τ ↦ ![1 + τ, 1, τ, Real.sqrt (1 + 2 * τ)]
  let dq : ℝ → Fin 4 → ℝ := fun τ ↦ ![1, 0, 1, (Real.sqrt (1 + 2 * τ))⁻¹]
  let F : ℝ → Fin 4 → ℝ := fun _ ↦ ![0, 0, 0, -1]
  let Φ : ℝ → Fin 4 → ℝ := fun _ ↦ 0
  have hnbhd : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + 2 * τ :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.eventually
      (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 + 2 * (0 : ℝ))))
  have hsqrt_d : ∀ τ : ℝ, 0 < 1 + 2 * τ →
      HasDerivAt (fun s ↦ Real.sqrt (1 + 2 * s)) (Real.sqrt (1 + 2 * τ))⁻¹ τ := fun τ hτ ↦ by
    have h12 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) (0 + 2 * 1) τ :=
      (hasDerivAt_const τ (1 : ℝ)).fun_add ((hasDerivAt_id τ).const_mul 2)
    have hsq := h12.sqrt hτ.ne'
    convert hsq using 1
    have hne : Real.sqrt (1 + 2 * τ) ≠ 0 := Real.sqrt_ne_zero'.mpr hτ
    field_simp [hne]; ring
  have hq_diff : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ q τ := hnbhd.mono fun τ hτ ↦
    coord_pi_diff' fun i ↦ by
      fin_cases i
      · exact (differentiableAt_const _).add differentiableAt_id
      · exact differentiableAt_const _
      · exact differentiableAt_id
      · exact (hsqrt_d τ hτ).differentiableAt
  have hdq_ev : deriv q =ᶠ[𝓝 (0 : ℝ)] dq := hnbhd.mono fun τ hτ ↦ by
    have hqτ : DifferentiableAt ℝ q τ := coord_pi_diff' fun i ↦ by
      fin_cases i
      · exact (differentiableAt_const _).add differentiableAt_id
      · exact differentiableAt_const _
      · exact differentiableAt_id
      · exact (hsqrt_d τ hτ).differentiableAt
    ext i; rw [← deriv_coord_apply hqτ i]; fin_cases i
    · simp [q, dq]
    · simp [q, dq]
    · simp [q, dq]
    · exact (hsqrt_d τ hτ).deriv
  have hinv_d : HasDerivAt (fun s ↦ (Real.sqrt (1 + 2 * s))⁻¹) (-1) 0 := by
    have h12 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) (0 + 2 * 1) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    have hsq := (h12.sqrt (by norm_num)).inv (by norm_num)
    convert hsq using 1
    norm_num
  have hdq_diff : DifferentiableAt ℝ (deriv q) 0 := by
    refine (coord_pi_diff' fun i ↦ ?_).congr_of_eventuallyEq hdq_ev
    fin_cases i <;> first | exact differentiableAt_const _ | exact hinv_d.differentiableAt
  have hconstr : ∀ᶠ τ in 𝓝 (0 : ℝ),
      explicitConstraint (nonolPendAlpha 0 1) 0 (q τ) (deriv q τ) τ = 0 :=
    (hnbhd.and hdq_ev).mono fun τ ⟨hτ, hdτ⟩ ↦ by
      rw [explicitConstraint_apply, nonolPendAlpha_apply, hdτ]
      simp [q, dq, projFirst_apply]
  have hnewton : SatisfiesNewton M q F Φ 0 := by
    rw [satisfiesNewton_iff]
    have hQ : (fun τ ↦ linearMomentum M (deriv q τ)) =ᶠ[𝓝 (0 : ℝ)] dq := hdq_ev.mono fun τ h ↦ by
      ext i; simp [linearMomentum_apply, h, M]
    have hd_all : DifferentiableAt ℝ dq 0 := coord_pi_diff' fun j ↦ by
      fin_cases j <;> first | exact differentiableAt_const _ | exact hinv_d.differentiableAt
    have hdd : deriv dq 0 = ![0, 0, 0, -1] := by
      ext i; rw [← deriv_coord_apply hd_all i]; fin_cases i
      · simp [dq]
      · simp [dq]
      · simp [dq]
      · exact hinv_d.deriv
    rw [hQ.deriv_eq, hdd]; ext i; fin_cases i <;> simp [F, Φ]
  have hD : nonolPendD 0 1 (q 0) (projFirst 3 1 (deriv q 0)) ≠ 0 := by
    rw [hdq_ev.self_of_nhds]; simp [nonolPendD_apply, q, dq, projFirst_apply]
  have hP : nonolPendP 0 1 (q 0) ≠ 0 := by simp [nonolPendP_apply, q]
  have heq := (ex14_equationsOfMotion 0 1 M q F Φ 0 hD hP hq_diff hdq_diff hconstr hnewton
    (fun _ ↦ by simp [Φ, dotProduct])).2.1
  refine ⟨0, 1, M, q, F, Φ, 0, fun _ ↦ zero_lt_one, hD, hP, hq_diff, hdq_diff, hconstr,
    hnewton, fun _ ↦ by simp [Φ, dotProduct], ?_⟩
  have hderiv0 : deriv (fun τ ↦ deriv q τ 0) 0 = 0 := by
    have hev : (fun τ ↦ deriv q τ 0) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 1 :=
      hdq_ev.mono fun τ h ↦ by simp [h, dq]
    rw [hev.deriv_eq, deriv_const]
  have hderiv1 : deriv (fun τ ↦ deriv q τ 1) 0 = 0 := by
    have hev : (fun τ ↦ deriv q τ 1) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 :=
      hdq_ev.mono fun τ h ↦ by simp [h, dq]
    rw [hev.deriv_eq, deriv_const]
  have hderiv2 : deriv (fun τ ↦ deriv q τ 2) 0 = 0 := by
    have hev : (fun τ ↦ deriv q τ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 1 :=
      hdq_ev.mono fun τ h ↦ by simp [h, dq]
    rw [hev.deriv_eq, deriv_const]
  dsimp only at heq ⊢
  simp only [Fin.reduceCastAdd, hderiv0, hderiv1, hderiv2] at heq ⊢
  rw [hdq_ev.self_of_nhds] at heq ⊢
  simp only [dq, q, projFirst_apply, nonolPendN_apply, nonolPendD_apply, nonolPendP_apply,
    ex14Psi_apply, F, M, mul_zero, add_zero, sub_zero, zero_mul, one_mul] at heq ⊢
  norm_num at heq ⊢

/-- Counterexample showing both printed discrepancies in Example 15 (`nonolesempi.tex:1810, 1825`:
spurious mass factor `M` in `C_i^i` and wrong force index `\mathcal{F}^{(q_1)}` in equation 2 of
`\label{velcost}`) fail on a genuine constant-speed trajectory with `0 < M` and `0 < C`. -/
theorem ex15_literal_counterexample :
    ∃ (M C s : ℝ) (q : ℝ → Fin (2 + 1) → ℝ) (F Φ : ℝ → Fin 3 → ℝ) (t : ℝ),
      0 < M ∧ 0 < C ∧ s ^ 2 = 1 ∧ 0 < C ^ 2 - (deriv q t 0 ^ 2 + deriv q t 1 ^ 2) ∧
      (∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) ∧
      DifferentiableAt ℝ (deriv q) t ∧
      (∀ᶠ τ in 𝓝 t,
        explicitConstraint (constSpeedAlpha s (fun _ ↦ C)) 0 (q τ) (deriv q τ) τ = 0) ∧
      SatisfiesNewton (fun _ : Fin 3 ↦ M) q F Φ t ∧
      (∀ w : Fin 2 → ℝ, dotProduct (Φ t) (nncVirtualDisp (fun q' _ ↦ q')
        (constSpeedAlpha s (fun _ ↦ C)) (q t) (projFirst 2 1 (deriv q t)) t w) = 0) ∧
      let v₀ := deriv q t 0; let v₁ := deriv q t 1
      let a₀ := deriv (fun τ ↦ deriv q τ 0) t; let a₁ := deriv (fun τ ↦ deriv q τ 1) t
      let R := C ^ 2 - (v₀ ^ 2 + v₁ ^ 2)
      accelCoeffC (fun _ ↦ M) (fun q' _ ↦ q') (constSpeedAlpha s (fun _ ↦ C)) (q t)
        (projFirst 2 1 (deriv q t)) t 1 1 ≠ M * (1 + M * v₁ ^ 2 / R) ∧
      M * ((v₀ * v₁) / R) * a₀ + M * ((C ^ 2 - v₀ ^ 2) / R) * a₁ ≠
        F t 0 - s * F t 2 * (v₁ / Real.sqrt R) := by
  let M : ℝ := 2
  let C : ℝ := 2
  let t₀ : ℝ := Real.pi / 4
  let q : ℝ → Fin 3 → ℝ := fun τ ↦ ![-(Real.sqrt 3) * Real.cos τ, τ, Real.sqrt 3 * Real.sin τ]
  let dq : ℝ → Fin 3 → ℝ := fun τ ↦ ![Real.sqrt 3 * Real.sin τ, 1, Real.sqrt 3 * Real.cos τ]
  let ddq : ℝ → Fin 3 → ℝ := fun τ ↦ ![Real.sqrt 3 * Real.cos τ, 0, -(Real.sqrt 3) * Real.sin τ]
  let F : ℝ → Fin 3 → ℝ := fun τ ↦
    ![2 * (Real.sqrt 3 * Real.cos τ), 0, 2 * (-(Real.sqrt 3) * Real.sin τ)]
  let Φ : ℝ → Fin 3 → ℝ := fun _ ↦ 0
  have hq_diff : ∀ τ : ℝ, DifferentiableAt ℝ q τ := fun τ ↦ coord_pi_diff' fun i ↦ by
    fin_cases i
    · exact Real.differentiableAt_cos.const_mul _
    · exact differentiableAt_id
    · exact Real.differentiableAt_sin.const_mul _
  have hdq_eq : deriv q = dq := by
    ext τ i; rw [← deriv_coord_apply (hq_diff τ) i]; fin_cases i
    · change deriv (fun s ↦ -(Real.sqrt 3) * Real.cos s) τ = dq τ 0
      rw [(hasDerivAt_const_mul_cos' (-(Real.sqrt 3)) τ).deriv]; simp [dq]
    · simp [q, dq]
    · change deriv (fun s ↦ Real.sqrt 3 * Real.sin s) τ = dq τ 2
      rw [(hasDerivAt_const_mul_sin' (Real.sqrt 3) τ).deriv]; simp [dq]
  have hdq_diff : ∀ τ : ℝ, DifferentiableAt ℝ (deriv q) τ := fun τ ↦ by
    rw [hdq_eq]; exact coord_pi_diff' fun i ↦ by
      fin_cases i
      · exact Real.differentiableAt_sin.const_mul _
      · exact differentiableAt_const _
      · exact Real.differentiableAt_cos.const_mul _
  have hddq_eq : deriv (deriv q) = ddq := by
    ext τ i; rw [← deriv_coord_apply (hdq_diff τ) i, hdq_eq]; fin_cases i
    · change deriv (fun s ↦ Real.sqrt 3 * Real.sin s) τ = ddq τ 0
      rw [(hasDerivAt_const_mul_sin' (Real.sqrt 3) τ).deriv]; simp [ddq]
    · simp [dq, ddq]
    · change deriv (fun s ↦ Real.sqrt 3 * Real.cos s) τ = ddq τ 2
      rw [(hasDerivAt_const_mul_cos' (Real.sqrt 3) τ).deriv]; simp [ddq]
  have hnbhd : ∀ᶠ τ in 𝓝 t₀, 0 < τ ∧ τ < Real.pi / 2 :=
    isOpen_Ioo.mem_nhds ⟨by dsimp [t₀]; positivity, by dsimp [t₀]; linarith [Real.pi_pos]⟩
  have hconstr : ∀ᶠ τ in 𝓝 t₀,
      explicitConstraint (constSpeedAlpha 1 (fun _ ↦ C)) 0 (q τ) (deriv q τ) τ = 0 :=
    hnbhd.mono fun τ ⟨_, hhi⟩ ↦ by
      have hcpos : 0 ≤ Real.sqrt 3 * Real.cos τ :=
        mul_nonneg (Real.sqrt_nonneg _)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩).le
      rw [explicitConstraint_apply, constSpeedAlpha_apply, hdq_eq]
      simp only [projFirst_apply, dq, C]
      change Real.sqrt 3 * Real.cos τ -
          1 * Real.sqrt ((2 : ℝ) ^ 2 - ((Real.sqrt 3 * Real.sin τ) ^ 2 + 1 ^ 2)) = 0
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqeq : (2 : ℝ) ^ 2 - ((Real.sqrt 3 * Real.sin τ) ^ 2 + 1 ^ 2) =
          (Real.sqrt 3 * Real.cos τ) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq τ
        nlinarith [mul_pow (Real.sqrt 3) (Real.sin τ) 2, mul_pow (Real.sqrt 3) (Real.cos τ) 2]
      rw [one_mul, hsqeq, Real.sqrt_sq hcpos, sub_self]
  have hnewton : SatisfiesNewton (fun _ : Fin 3 ↦ M) q F Φ t₀ := by
    rw [satisfiesNewton_iff]
    have hQ : (fun τ ↦ linearMomentum (fun _ : Fin 3 ↦ M) (deriv q τ)) =
        fun τ ↦ ![2 * (Real.sqrt 3 * Real.sin τ), 2, 2 * (Real.sqrt 3 * Real.cos τ)] := by
      ext τ i; rw [linearMomentum_apply, hdq_eq]; fin_cases i <;> simp [M, dq]
    rw [hQ]; ext i
    have hd_all : ∀ j : Fin 3, DifferentiableAt ℝ (fun τ ↦
        (![2 * (Real.sqrt 3 * Real.sin τ), 2, 2 * (Real.sqrt 3 * Real.cos τ)] : Fin 3 → ℝ) j)
        t₀ := fun j ↦ by
      fin_cases j <;> first | exact differentiableAt_const _ |
        exact (Real.differentiableAt_sin.const_mul _).const_mul _ |
        exact (Real.differentiableAt_cos.const_mul _).const_mul _
    rw [← deriv_coord_apply (coord_pi_diff' hd_all) i]; fin_cases i
    · simp only [F, Φ, Pi.add_apply, Pi.zero_apply, add_zero]
      change deriv (fun τ ↦ 2 * (Real.sqrt 3 * Real.sin τ)) t₀ = 2 * (Real.sqrt 3 * Real.cos t₀)
      rw [((hasDerivAt_const_mul_sin' (Real.sqrt 3) t₀).const_mul 2).deriv]
    · simp [F, Φ]
    · simp only [F, Φ, Pi.add_apply, Pi.zero_apply, add_zero]
      change deriv (fun τ ↦ 2 * (Real.sqrt 3 * Real.cos τ)) t₀ = 2 * (-(Real.sqrt 3) * Real.sin t₀)
      rw [((hasDerivAt_const_mul_cos' (Real.sqrt 3) t₀).const_mul 2).deriv]; ring
  have hv0 : deriv q t₀ 0 = Real.sqrt 3 * (Real.sqrt 2 / 2) := by
    rw [hdq_eq]; simp [dq, t₀, Real.sin_pi_div_four]
  have hv1 : deriv q t₀ 1 = 1 := by rw [hdq_eq]; simp [dq]
  have hR : 0 < C ^ 2 - (deriv q t₀ 0 ^ 2 + deriv q t₀ 1 ^ 2) := by
    rw [hv0, hv1]; norm_num [C]
    rw [show (Real.sqrt 3 * (Real.sqrt 2 / 2)) ^ 2 = (3 : ℝ) / 2 by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith]
    norm_num
  have hR' : 0 < C ^ 2 - (projFirst 2 1 (deriv q t₀) 0 ^ 2 +
      projFirst 2 1 (deriv q t₀) 1 ^ 2) := by simpa [projFirst_apply] using hR
  have hC11 := (ex15_cartesianCoeffC M C 1 (one_pow 2) (q t₀)
    (projFirst 2 1 (deriv q t₀)) t₀ hR').1 1
  have heq := (ex15_equationsOfMotion_via_accel M C 1 (one_pow 2) q F Φ t₀ hR
    (Filter.Eventually.of_forall hq_diff) (hdq_diff t₀) hconstr hnewton
    (fun _ ↦ by simp [Φ, dotProduct])).2
  refine ⟨M, C, 1, q, F, Φ, t₀, by norm_num, by norm_num, one_pow 2, hR,
    Filter.Eventually.of_forall hq_diff, hdq_diff t₀, hconstr, hnewton,
    fun _ ↦ by simp [Φ, dotProduct], ?_, ?_⟩
  · rw [hC11]; simp only [projFirst_apply, Fin.reduceCastAdd]
    rw [hv0, hv1]
    have hRval : C ^ 2 - ((Real.sqrt 3 * (Real.sqrt 2 / 2)) ^ 2 + 1 ^ 2) = 3 / 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp [C]; nlinarith
    rw [hRval]; norm_num [M]
  · intro hbad
    have hF01 : F t₀ 0 = F t₀ 1 := by linarith [heq, hbad]
    simp [F, t₀, Real.cos_pi_div_four] at hF01

end WorkedExamplesErrata

end Papers.arxiv_2305_17136
