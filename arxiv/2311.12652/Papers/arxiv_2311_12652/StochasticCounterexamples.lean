module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12652.RademacherModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharpness Counterexamples for Section 5 and Appendix G (FedDRO)

Constructs four genuine Algorithm 2 (`FedDRO`) counterexamples on `(FedDROHistSpace,
fedDROHistMeasure)` under standard Lean axioms establishing that the unrepaired statements of
Theorem 5.1, Theorem G.1, Lemma G.3, Lemma G.5, Lemma G.6, and Theorem G.7 in arXiv:2311.12652v1
each fail under their stated assumptions without the sharp hypothesis repairs proved in
`DescentLemmas`:

* `descent_phi_unrepaired_false_of_bg_lt_one` (App. G, Lem. G.3):
  the unrepaired coefficient $4 B_g^4 L_f^2 \eta^t$ on the $\bar{y}^t$ tracking error (in place of
  $4 B_g^2 L_f^2 \eta^t$) fails when $B_g = 1 / 10 < 1$.
* `radSyncH`, `radSyncF`, `radSyncG`, `radSyncGradHStoch`, `radSyncGStoch`, `radSyncAdjJacGStoch`,
  `descent_y_unrepaired_false_at_sync` (App. G, Lem. G.5):
  the unrepaired inner-embedding recursion omits client-drift reset across synchronization rounds
  $(t + 1) \bmod I = 0$ and fails under $B_g = 1 \ge 1$, $T = 800 \ge T_{\mathrm{th}}$, and
  $\beta \in (0, 1)$.
* `descent_potential_unrepaired_false_of_beta_gt_one` (App. G, Lem. G.6 & Thm. G.7):
  both the one-step and telescoped Lyapunov potential bounds fail when $\beta = c_\beta \eta = 10 >
  1$ despite $T = 1600 \ge T_{\mathrm{th}}$ and all stated step-size bounds holding.
* `fedDRO_convergence_unrepaired_false_of_beta_gt_one` (Sec. 5, Thm. 5.1, `\label{Thm: FL}` &
  App. G, Thm. G.1):
  both the main-text Theorem 5.1 stationarity bound and the Appendix G Theorem G.1 stationarity
  bound are strictly violated when $T = 4 \times 10^8 \ge T_{\mathrm{th}}$ omits $\beta \le 1$
  ($\beta = 2 > 1$), producing a persistent 2-cycle in $\bar{y}^t$ that freezes $\bar{x}^t$ at a
  point of unit gradient norm.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] instMeasurableSpaceFedDROHistSpace
  isProbabilityMeasure_fedDROBatchHMeasure isProbabilityMeasure_fedDROBatchGMeasure
  isProbabilityMeasure_fedDROStepMeasure isProbabilityMeasure_fedDROHistMeasure

private lemma integral_const_prob {α : Type*} {_ : MeasurableSpace α} (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) : (∫ _ : α, c ∂μ) = c := by
  rw [integral_const, probReal_univ, one_smul]

/-! ## Section 1: Lemma G.3 Counterexample (`descent_phi_unrepaired_false_of_bg_lt_one`) -/

private noncomputable def sinOuter1D (y : ℝ^1) : ℝ := Real.sin (y 0)
private lemma gradient_sinOuter1D (y : ℝ^1) : gradient sinOuter1D y = vec1 (Real.cos (y 0)) :=
  gradient_fin1_of_hasDerivAt y (Real.hasDerivAt_sin (y 0))

private lemma lipAssump_bg_lt_one :
    LipAssump (fun _ : Fin 1 ↦ fun _ : ℝ^1 ↦ (0 : ℝ)) sinOuter1D
      (fun _ : Fin 1 ↦ fun x : ℝ^1 ↦ (1 / 10 : ℝ) • x) 1 1 1 1 (1 / 10) :=
  ⟨isLipschitzSmoothScalar_fin1 zero_lt_one Real.hasDerivAt_sin fun t₁ t₂ ↦ by
      rw [one_mul]; exact Real.abs_cos_sub_cos_le t₁ t₂,
    fun _ ↦ ⟨differentiable_const 0, zero_lt_one, fun _ _ ↦ by simp⟩,
    fun _ ↦ ⟨((1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (ℝ^1)).differentiable, zero_lt_one,
      fun _ _ ↦ by rw [adjointJacobian_smul_id, adjointJacobian_smul_id, sub_self, norm_zero]
                   positivity⟩,
    isLipschitzFun_fin1 zero_lt_one fun t₁ t₂ ↦ by
      rw [one_mul]; exact Real.abs_sin_sub_sin_le t₁ t₂,
    fun _ ↦ ⟨by norm_num, fun x₁ x₂ ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]⟩⟩

/-- Counterexample on `fedDROHistMeasure` demonstrating that the unrepaired Lemma G.3 bound (with
coefficient $4 B_g^4 L_f^2 \eta^0$ on the $\bar{y}^0$ tracking error in place of
$4 B_g^2 L_f^2 \eta^0$, `main.tex` lines 961–964) is strictly violated when $B_g = 1/10 < 1$. -/
theorem descent_phi_unrepaired_false_of_bg_lt_one :
    ∃ (h : Fin 1 → ℝ^1 → ℝ) (f : ℝ^1 → ℝ) (g : Fin 1 → ℝ^1 → ℝ^1)
      (gradHStoch : Fin 1 → ℝ^1 → Unit → ℝ^1) (gStoch : Fin 1 → ℝ^1 → Unit → ℝ^1)
      (adjJacGStoch : Fin 1 → ℝ^1 → Unit → (ℝ^1 →L[ℝ] ℝ^1))
      (μ_h μ_g : Fin 1 → Measure Unit) (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g : ℝ)
      (η β : ℕ → ℝ) (I : ℕ) (x₀ y₀ : ℝ^1),
      (∀ k, IsProbabilityMeasure (μ_h k)) ∧ (∀ k, IsProbabilityMeasure (μ_g k)) ∧
      0 < I ∧ B_g < 1 ∧ 0 < η 0 ∧ β 1 = 4 * B_g ^ 4 * L_f ^ 2 * η 0 ∧ 0 < β 1 ∧ β 1 < 1 ∧
      StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g ∧
      BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g ∧
      BoundedHeteroAssump h g Δ_h Δ_g ∧
      let μH0 := fedDROHistMeasure 1 1 μ_h μ_g 0; let μH1 := fedDROHistMeasure 1 1 μ_h μ_g 1;
      let bX := fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀;
      let bY := fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀;
      let X := fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀;
      let gC := fedDROGradPhiCond (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀
        y₀ h g;
      -(η 0 / 2) * (∫ ω, ‖gradient (fedCompositeObj h f g) (bX 0 ω)‖ ^ 2 ∂μH0) -
        (η 0 / 2 - (η 0) ^ 2 * phiSmoothConst L_h B_f L_g B_g L_f) *
          (∫ ω, ‖clientAverage (gC 0 ω)‖ ^ 2 ∂μH0) +
        η 0 * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) *
          ((1 : ℝ)⁻¹ * ∑ k : Fin 1, ∫ ω, ‖X 0 ω k - bX 0 ω‖ ^ 2 ∂μH0) +
        4 * B_g ^ 4 * L_f ^ 2 * η 0 *
          (∫ ω, ‖bY 0 ω - clientAverage (fun k ↦ g k (X 0 ω k))‖ ^ 2 ∂μH0) +
        2 * (η 0) ^ 2 * phiSmoothConst L_h B_f L_g B_g L_f * σ_h ^ 2 / ((1 : ℝ) * 1) +
        2 * (η 0) ^ 2 * phiSmoothConst L_h B_f L_g B_g L_f * B_f ^ 2 * σ_g ^ 2 / ((1 : ℝ) * 1) <
      (∫ ω', fedCompositeObj h f g (bX 1 ω') ∂μH1) -
        (∫ ω, fedCompositeObj h f g (bX 0 ω) ∂μH0) := by
  let h : Fin 1 → ℝ^1 → ℝ := fun _ _ ↦ 0; let f : ℝ^1 → ℝ := sinOuter1D
  let g : Fin 1 → ℝ^1 → ℝ^1 := fun _ x ↦ (1 / 10 : ℝ) • x
  let gradHStoch : Fin 1 → ℝ^1 → Unit → ℝ^1 := fun k x _ ↦ gradient (h k) x
  let gStoch : Fin 1 → ℝ^1 → Unit → ℝ^1 := fun k x _ ↦ g k x
  let adjJacGStoch : Fin 1 → ℝ^1 → Unit → (ℝ^1 →L[ℝ] ℝ^1) := fun k x _ ↦ adjointJacobian (g k) x
  let η : ℕ → ℝ := fun _ ↦ 1 / 10; let β : ℕ → ℝ := fun _ ↦ 4 * (1 / 10 : ℝ) ^ 4 * 1 ^ 2 * (1 / 10)
  let x₀ : ℝ^1 := vec1 0; let y₀ : ℝ^1 := vec1 (Real.pi / 2)
  have hLip := lipAssump_bg_lt_one
  have hHet : BoundedHeteroAssump h g 1 1 := ⟨zero_lt_one, zero_lt_one,
    fun _ x ↦ by rw [gradient_globalNonCompObj h x (fun _ ↦ differentiableAt_const 0)]
                 simp [h, clientAverage_const Nat.one_pos],
    fun _ x ↦ by rw [adjointJacobian_globalInnerObj g x (fun m ↦ (hLip.smooth_g m).1 x)]
                 simp [g, adjointJacobian_smul_id, clientAverage_const Nat.one_pos]⟩
  refine ⟨h, f, g, gradHStoch, gStoch, adjJacGStoch, fun _ ↦ Measure.dirac (),
    fun _ ↦ Measure.dirac (), 1, 1, 1, 1, 1 / 10, 1 / 100, 1 / 100, 1, 1, η, β, 1, x₀, y₀,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, Nat.one_pos, by norm_num, by norm_num, rfl,
    by norm_num, by norm_num, hLip.toStochLipAssump_dirac,
    hLip.boundedVarAssump_dirac (by norm_num) (by norm_num), hHet, ?_⟩
  dsimp only
  have : ∀ t, IsProbabilityMeasure (fedDROHistMeasure 1 1 (fun _ : Fin 1 ↦ Measure.dirac ())
      (fun _ : Fin 1 ↦ Measure.dirac ()) t) :=
    fun t ↦ isProbabilityMeasure_fedDROHistMeasure 1 1 _ _ t
  have hgradF_y0 : gradient f y₀ = 0 := by
    rw [gradient_sinOuter1D]; ext i; simp [y₀, Real.cos_pi_div_two]
  have hgS0 : ∀ ω', fedDROGradPhiStoch (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch
      η β 1 x₀ y₀ 0 ω' = 0 := fun ω' ↦ by
    ext k i; rw [fedDROGradPhiStoch_def, localStochGrad_def, fedDROBarY_zero Nat.one_pos, hgradF_y0]
    simp [gradHStoch, h]
  have hbX1 : ∀ ω', fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
      1 ω' = x₀ := fun ω' ↦ by
    rw [fedDROBarX_succ Nat.one_pos, fedDROBarX_zero Nat.one_pos, hgS0,
      show (0 : Fin 1 → ℝ^1) = fun _ ↦ 0 from rfl, clientAverage_zero, smul_zero, sub_zero]
  have hgC0 : ∀ ω, clientAverage (fedDROGradPhiCond (b_h := 1) (b_g := 1) f gradHStoch gStoch
      adjJacGStoch η β 1 x₀ y₀ h g 0 ω) = 0 := fun ω ↦ by
    rw [show fedDROGradPhiCond (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
      h g 0 ω = fun _ ↦ 0 from funext fun k ↦ by
        ext i; rw [fedDROGradPhiCond_def, expectedLocalGrad_def, fedDROBarY_zero Nat.one_pos,
          hgradF_y0]; simp [h], clientAverage_zero]
  have hgradPhi_x0 : ‖gradient (fedCompositeObj h f g) x₀‖ ^ 2 = 1 / 100 := by
    rw [gradient_fedCompositeObj h f g x₀ (fun _ ↦ differentiableAt_const 0)
      (fun m ↦ (hLip.smooth_g m).1 x₀) (hLip.smooth_f.1 _)]
    have hgx0 : globalInnerObj g x₀ = vec1 0 := by
      rw [globalInnerObj_def, clientAverage_const Nat.one_pos]; simp [x₀]
    rw [show (fun k : Fin 1 ↦ gradient (h k) x₀ +
        adjointJacobian (g k) x₀ (gradient f (globalInnerObj g x₀))) = fun _ ↦ vec1 (1 / 10) from
      funext fun k ↦ by
        ext i; rw [hgx0]; dsimp only [g, f]; rw [adjointJacobian_smul_id, gradient_sinOuter1D]
        simp [h], clientAverage_const Nat.one_pos, norm_vec1]; norm_num
  have hgx0' : ∀ k, g k x₀ = 0 := fun _ ↦ by simp [g, x₀]
  have hy_norm : ‖y₀‖ ^ 2 ≤ 4 := by
    rw [norm_vec1, sq_abs]; nlinarith [Real.pi_le_four, Real.pi_pos]
  simp_rw [hbX1, fedDROBarX_zero Nat.one_pos, fedDROBarY_zero Nat.one_pos, fedDROX_zero, hgC0,
    hgx0', clientAverage_zero, sub_self, sub_zero, norm_zero, zero_pow two_ne_zero, integral_zero,
    Finset.sum_const_zero, hgradPhi_x0, phiSmoothConst_def]
  rw [integral_const_prob, integral_const_prob, integral_const_prob, integral_const_prob, sub_self]
  dsimp only [η]; nlinarith

/-! ## Section 2: Lemma G.5 Synchronization Counterexample (`descent_y_unrepaired_false_at_sync`) -/

/-- Two-client linear local objectives $h_0(x) = x_0$, $h_1(x) = -x_0$. -/
def radSyncH (k : Fin 2) (x : ℝ^1) : ℝ := if k = 0 then x 0 else -(x 0)

/-- Unfolding lemma for `radSyncH`. -/
theorem radSyncH_def (k : Fin 2) (x : ℝ^1) : radSyncH k x = if k = 0 then x 0 else -(x 0) := rfl

/-- Zero outer function $f(y) = 0$ for the synchronization counterexample. -/
def radSyncF (_ : ℝ^1) : ℝ := 0

/-- Unfolding lemma for `radSyncF`. -/
theorem radSyncF_def (y : ℝ^1) : radSyncF y = 0 := rfl

/-- Zero mean inner mappings $g_k(x) = 0$ for the synchronization counterexample. -/
def radSyncG (_ : Fin 2) (_ : ℝ^1) : ℝ^1 := 0

/-- Unfolding lemma for `radSyncG`. -/
theorem radSyncG_def (k : Fin 2) (x : ℝ^1) : radSyncG k x = 0 := rfl

/-- Exact local gradient estimator for `radSyncH`. -/
noncomputable def radSyncGradHStoch (k : Fin 2) (x : ℝ^1) (_ : Unit) : ℝ^1 :=
  gradient (radSyncH k) x

/-- Unfolding lemma for `radSyncGradHStoch`. -/
theorem radSyncGradHStoch_def (k : Fin 2) (x : ℝ^1) (u : Unit) :
    radSyncGradHStoch k x u = gradient (radSyncH k) x := rfl

/-- Zero-mean Rademacher stochastic inner mapping $g_k(x; b) = \mathrm{radSign}(b)\sin x_0$. -/
noncomputable def radSyncGStoch (_ : Fin 2) (x : ℝ^1) (b : Bool) : ℝ^1 :=
  vec1 (radSign b * Real.sin (x 0))

/-- Unfolding lemma for `radSyncGStoch`. -/
theorem radSyncGStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radSyncGStoch k x b = vec1 (radSign b * Real.sin (x 0)) := rfl

/-- Samplewise adjoint Jacobian $(\mathrm{radSign}(b)\cos x_0)\,\mathrm{id}$ of `radSyncGStoch`. -/
noncomputable def radSyncAdjJacGStoch (_ : Fin 2) (x : ℝ^1) (b : Bool) : ℝ^1 →L[ℝ] ℝ^1 :=
  (radSign b * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1)

/-- Unfolding lemma for `radSyncAdjJacGStoch`. -/
theorem radSyncAdjJacGStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radSyncAdjJacGStoch k x b =
      (radSign b * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1) := rfl

private lemma gradient_radSyncF (y : ℝ^1) : gradient radSyncF y = 0 :=
  (gradient_fin1_of_hasDerivAt y (hasDerivAt_const (y 0) (0 : ℝ))).trans vec1_zero

private lemma adjointJacobian_radSyncG (k : Fin 2) (x : ℝ^1) :
    adjointJacobian (radSyncG k) x = 0 := by
  have h : radSyncG k = fun z : ℝ^1 ↦ (0 : ℝ) • z := by ext z i; simp [radSyncG_def]
  rw [h, adjointJacobian_smul_id]; ext v i; simp

private lemma gradient_radSyncH (k : Fin 2) (x : ℝ^1) :
    gradient (radSyncH k) x = vec1 (if k = 0 then 1 else -1) := by
  have hfun : radSyncH k = fun y : ℝ^1 ↦ (if k = 0 then (1 : ℝ) else -1) * y 0 := by
    ext y; fin_cases k <;> simp [radSyncH_def]
  rw [hfun]; exact gradient_fin1_of_hasDerivAt x (by simpa using (hasDerivAt_id (x 0)).const_mul _)

private lemma stochLipAssump_radSync :
    StochLipAssump (fun _ : Fin 2 ↦ rademacherMeasure) radSyncH radSyncF radSyncG radSyncGStoch
      (1 / 100) (1 / 100) (1 / 100) (1 / 100) 1 := by
  refine ⟨⟨differentiable_const 0, by norm_num, fun _ _ ↦ by
      rw [gradient_radSyncF, gradient_radSyncF, sub_self, norm_zero]; positivity⟩,
    fun k ↦ ⟨?_, by norm_num, fun _ _ ↦ by
      rw [gradient_radSyncH, gradient_radSyncH, sub_self, norm_zero]; positivity⟩,
    fun k ↦ ⟨differentiable_const 0, by norm_num, fun _ _ ↦ by
      rw [adjointJacobian_radSyncG, adjointJacobian_radSyncG, sub_self, norm_zero]; positivity⟩,
    ⟨by norm_num, fun _ _ ↦ by simp [radSyncF_def]⟩,
    fun k ↦ ⟨zero_lt_one, fun _ _ ↦ integrable_rademacherMeasure _, fun x₁ x₂ ↦ ?_⟩⟩
  · have hfun : radSyncH k = fun y : ℝ^1 ↦ (if k = 0 then (1 : ℝ) else -1) * y 0 := by
      ext y; fin_cases k <;> simp [radSyncH_def]
    rw [hfun]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable).const_mul _
  · have hpt : ∀ b : Bool, ‖radSyncGStoch k x₁ b - radSyncGStoch k x₂ b‖ ^ 2 ≤
        1 ^ 2 * ‖x₁ - x₂‖ ^ 2 := fun b ↦ by
      rw [radSyncGStoch_def, radSyncGStoch_def, ← vec1_sub, norm_vec1, norm_sub_fin1, ← mul_sub,
        abs_mul, abs_radSign, one_mul, one_pow, one_mul]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0)) 2).trans_eq
        (by simp [sq_abs])
    rw [integral_rademacherMeasure_real]; linarith [hpt true, hpt false]

private lemma boundedVarAssump_radSync :
    BoundedVarAssump (fun _ : Fin 2 ↦ Measure.dirac ())
      (fun _ : Fin 2 ↦ rademacherMeasure) radSyncH radSyncG radSyncGradHStoch radSyncGStoch
      radSyncAdjJacGStoch (1 / 100) 1 :=
  { sigma_h_pos := by norm_num, sigma_g_pos := zero_lt_one
    joint_meas_grad_h := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ ↦ by simp_rw [radSyncGradHStoch_def, gradient_radSyncH]; fun_prop)
      fun _ ↦ stronglyMeasurable_const
    joint_meas_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ ↦ continuous_vec1.comp
        (continuous_const.mul (Real.continuous_sin.comp continuous_coord0)))
      fun _ ↦ StronglyMeasurable.of_discrete
    joint_meas_adjJac_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ ↦ (continuous_const.mul (Real.continuous_cos.comp continuous_coord0)).smul
        continuous_const)
      fun _ ↦ StronglyMeasurable.of_discrete
    int_var_grad_h := fun _ _ ↦ by simp_rw [radSyncGradHStoch_def]; exact integrable_const _
    int_var_g := fun _ _ ↦ integrable_rademacherMeasure _
    int_var_adjJac_g := fun _ _ ↦ integrable_rademacherMeasure _
    unbiased_grad_h := fun _ _ ↦ by simp [radSyncGradHStoch_def]
    unbiased_g := fun _ _ ↦ by
      rw [integral_rademacherMeasure]; ext i; simp [radSyncGStoch_def, radSyncG_def]
    unbiased_adjJac_g := fun _ _ ↦ by
      rw [integral_rademacherMeasure, adjointJacobian_radSyncG]
      ext v i; simp [radSyncAdjJacGStoch_def]
    unbiased_comp := fun _ _ _ ↦ by
      rw [integral_rademacherMeasure, adjointJacobian_radSyncG]
      ext i; simp [radSyncAdjJacGStoch_def]
    var_grad_h := fun _ _ ↦ by simp [radSyncGradHStoch_def]
    var_g := fun _ x ↦ by
      rw [integral_rademacherMeasure_real]
      simp only [radSyncGStoch_def, radSyncG_def, sub_zero, norm_vec1, sq_abs, radSign_true,
        radSign_false, one_mul, neg_one_mul, neg_sq]; linarith [Real.sin_sq_le_one (x 0)]
    var_adjJac_g := fun _ x ↦ by
      rw [integral_rademacherMeasure_real, adjointJacobian_radSyncG]
      simp only [radSyncAdjJacGStoch_def, sub_zero, norm_smul_id_fin1, sq_abs, radSign_true,
        radSign_false, one_mul, neg_one_mul, neg_sq]; linarith [Real.cos_sq_le_one (x 0)] }

private lemma boundedHeteroAssump_radSync : BoundedHeteroAssump radSyncH radSyncG 1 (1 / 100) := by
  have hgn : globalNonCompObj radSyncH = radSyncF := by
    ext x; rw [globalNonCompObj_def, radSyncF_def, Fin.sum_univ_two]; simp [radSyncH_def]
  have hgi : globalInnerObj radSyncG = radSyncG 0 := by
    ext x i; rw [globalInnerObj_def, show (fun k ↦ radSyncG k x) = fun _ ↦ 0 from rfl,
      clientAverage_zero]; simp [radSyncG_def]
  refine ⟨zero_lt_one, by norm_num, fun k _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [hgn, gradient_radSyncH, gradient_radSyncF, sub_zero, norm_vec1, sq_abs]
    split_ifs <;> norm_num
  · rw [hgi, adjointJacobian_radSyncG, adjointJacobian_radSyncG, sub_self, norm_zero,
      zero_pow two_ne_zero]; positivity

private lemma integral_radSync_batch_zero :
    (∫ ζ : FedDROBatchGSpace 2 1 Bool, vec1 ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2)
      ∂fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)) = 0 := by
  have := isProbabilityMeasure_rademacherMeasure
  let μ_g : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
  let μBG := fedDROBatchGMeasure 1 μ_g
  have hi : ∀ (c : ℝ) (k : Fin 2), Integrable (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
      c • vec1 (radSign (ζ k 0))) μBG := fun c k ↦ by
    dsimp [μBG]; rw [fedDROBatchGMeasure_def]
    exact Integrable.smul c (integrable_pi_apply₂ (K := 2) (b := 1) (μ := μ_g) k 0
      (φ := fun b ↦ vec1 (radSign b)) (integrable_rademacherMeasure _))
  rw [show (fun ζ : FedDROBatchGSpace 2 1 Bool ↦ vec1 ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2)) =
      fun ζ ↦ (-(1 / 2 : ℝ)) • vec1 (radSign (ζ 0 0)) + (1 / 2 : ℝ) • vec1 (radSign (ζ 1 0)) from
    funext fun ζ ↦ by ext i; simp; ring, integral_add (hi _ 0) (hi _ 1), integral_smul,
    integral_smul]
  dsimp [μBG]; rw [fedDROBatchGMeasure_def, integral_pi_apply₂ (μ := μ_g) 0 0
      (φ := fun b ↦ vec1 (radSign b)) StronglyMeasurable.of_discrete,
    integral_pi_apply₂ (μ := μ_g) 1 0 (φ := fun b ↦ vec1 (radSign b))
      StronglyMeasurable.of_discrete]
  dsimp [μ_g]; rw [integral_rademacherMeasure]; ext i; simp

private lemma integral_radSync_batch_sq :
    (∫ ζ : FedDROBatchGSpace 2 1 Bool, ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2) ^ 2
      ∂fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)) = 1 / 2 := by
  have := isProbabilityMeasure_rademacherMeasure
  let μ_g : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
  let μBG := fedDROBatchGMeasure 1 μ_g
  have hprod : ∀ ζ : FedDROBatchGSpace 2 1 Bool,
      radSign (ζ 0 0) * radSign (ζ 1 0) = ∏ k : Fin 2, radSign (ζ k 0) :=
    fun ζ ↦ (Fin.prod_univ_two fun k ↦ radSign (ζ k 0)).symm
  have hcross_int : Integrable (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
      radSign (ζ 0 0) * radSign (ζ 1 0)) μBG := by
    dsimp [μBG]; rw [fedDROBatchGMeasure_def]; simp_rw [hprod]
    exact Integrable.fintype_prod_dep (f := fun _ (s : Fin 1 → Bool) ↦ radSign (s 0)) fun k ↦
      integrable_comp_eval (μ := fun _ : Fin 1 ↦ μ_g k) (i := 0) (integrable_rademacherMeasure _)
  have hcross_eq : (∫ ζ : FedDROBatchGSpace 2 1 Bool,
      radSign (ζ 0 0) * radSign (ζ 1 0) ∂μBG) = 0 := by
    dsimp [μBG]; rw [fedDROBatchGMeasure_def]; simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (f := fun _ (s : Fin 1 → Bool) ↦ radSign (s 0)),
      Fin.prod_univ_two]
    dsimp [μ_g]; rw [integral_comp_eval (μ := fun _ : Fin 1 ↦ rademacherMeasure) (i := 0)
      StronglyMeasurable.of_discrete.aestronglyMeasurable, integral_radSign_eq_zero, zero_mul]
  have : IsProbabilityMeasure μBG := isProbabilityMeasure_fedDROBatchGMeasure 1 μ_g
  rw [show (fun ζ : FedDROBatchGSpace 2 1 Bool ↦ ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2) ^ 2) =
      fun ζ ↦ (1 / 2 : ℝ) + (-1 / 2 : ℝ) * (radSign (ζ 0 0) * radSign (ζ 1 0)) from
    funext fun ζ ↦ by have := radSign_sq (ζ 0 0); have := radSign_sq (ζ 1 0); nlinarith,
    integral_add (integrable_const _) (hcross_int.const_mul _), integral_const_prob,
    integral_const_mul, hcross_eq, mul_zero, add_zero]

/-- Counterexample on the two-client Rademacher process demonstrating that the unrepaired Lemma G.5
bound (`main.tex` lines 1179–1183, 1250–1252) is strictly violated on a synchronization step
$(t + 1) \bmod I = 0$ under Assumptions 1–3 and the exact step-size, momentum, and horizon regime
($T \ge T_{\mathrm{th}}$, $\eta = \sqrt{|b|K/T}$, $\beta = c_\beta \eta \in (0, 1)$, $B_g \ge 1$)
of Theorem G.1. -/
theorem descent_y_unrepaired_false_at_sync :
    ∃ (h : Fin 2 → ℝ^1 → ℝ) (f : ℝ^1 → ℝ) (g : Fin 2 → ℝ^1 → ℝ^1)
      (gradHStoch : Fin 2 → ℝ^1 → Unit → ℝ^1) (gStoch : Fin 2 → ℝ^1 → Bool → ℝ^1)
      (adjJacGStoch : Fin 2 → ℝ^1 → Bool → (ℝ^1 →L[ℝ] ℝ^1))
      (μ_h : Fin 2 → Measure Unit) (μ_g : Fin 2 → Measure Bool)
      (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g : ℝ)
      (η β : ℕ → ℝ) (I T t : ℕ) (x₀ y₀ : ℝ^1),
      (∀ k, IsProbabilityMeasure (μ_h k)) ∧ (∀ k, IsProbabilityMeasure (μ_g k)) ∧
      1 ≤ B_g ∧ 0 < I ∧ t < T ∧ (t + 1) % I = 0 ∧
      (∀ r, η r = Real.sqrt (((1 * 2 : ℕ) : ℝ) / (T : ℝ))) ∧
      (∀ r, β r = 4 * B_g ^ 4 * L_f ^ 2 * η r) ∧ (∀ r, 0 < β r ∧ β r < 1) ∧
      max (4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((1 * 2 : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2 /
          ((1 * 2 : ℕ) : ℝ))
        (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
            (((1 * 2 : ℕ) : ℝ) * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) ^ 2))
          ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((1 * 2 : ℕ) : ℝ))) ≤
        (T : ℝ) ∧
      StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g ∧
      BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g ∧
      BoundedHeteroAssump h g Δ_h Δ_g ∧
      let μHt := fedDROHistMeasure 1 1 μ_h μ_g t
      let μHt1 := fedDROHistMeasure 1 1 μ_h μ_g (t + 1)
      let bX := fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let bY := fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let X := fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let gC := fedDROGradPhiCond (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀
        y₀ h g
      (1 - β (t + 1)) ^ 2 * (∫ ω, ‖bY t ω - clientAverage (fun k ↦ g k (X t ω k))‖ ^ 2 ∂μHt) +
        8 * (η t) ^ 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / ((1 : ℝ) * 2) *
          (∫ ω, ‖clientAverage (gC t ω)‖ ^ 2 ∂μHt) +
        (η t) ^ 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) /
          ((1 : ℝ) * (2 : ℝ) ^ 2) * ∑ k : Fin 2, (∫ ω, ‖X t ω k - bX t ω‖ ^ 2 ∂μHt) +
        4 * (η t) ^ 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / ((1 : ℝ) * 2) * σ_h ^ 2 +
        (2 * (β (t + 1)) ^ 2 + 4 * (η t) ^ 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 * B_f ^ 2) /
          ((1 : ℝ) * 2) * σ_g ^ 2 +
        48 * (η t) ^ 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / ((1 : ℝ) * 2) * Δ_h ^ 2 +
        48 * (η t) ^ 2 * (1 - β (t + 1)) ^ 2 * B_f ^ 2 * B_g ^ 2 / ((1 : ℝ) * 2) * Δ_g ^ 2 <
      ∫ ω', ‖bY (t + 1) ω' - clientAverage (fun k ↦ g k (X (t + 1) ω' k))‖ ^ 2 ∂μHt1 := by
  have := isProbabilityMeasure_rademacherMeasure
  let μ_h : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
  let μ_g : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
  let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 2 : ℕ) : ℝ) / (800 : ℝ))
  let β : ℕ → ℝ := fun r ↦ 4 * (1 : ℝ) ^ 4 * (1 / 100 : ℝ) ^ 2 * η r
  have hη_val : ∀ r, η r = 1 / 20 := fun _ ↦ by
    dsimp [η]; rw [show (2 : ℝ) / (800 : ℝ) = (1 / 20 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hβ_val : ∀ r, β r = 1 / 50000 := fun r ↦ by dsimp [β]; rw [hη_val r]; norm_num
  refine ⟨radSyncH, radSyncF, radSyncG, radSyncGradHStoch, radSyncGStoch, radSyncAdjJacGStoch,
    μ_h, μ_g, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 1, 1 / 100, 1, 1, 1 / 100, η, β, 11, 800, 10,
    0, 0, fun _ ↦ inferInstance, fun _ ↦ isProbabilityMeasure_rademacherMeasure, le_rfl,
    by omega, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl,
    fun r ↦ by rw [hβ_val r]; constructor <;> norm_num,
    by rw [phiSmoothConst_def, max_le_iff, max_le_iff]
       exact ⟨by norm_num, by norm_num, by norm_num⟩,
    stochLipAssump_radSync, boundedVarAssump_radSync, boundedHeteroAssump_radSync, ?_⟩
  dsimp only
  let sX := fedDROX (b_h := 1) (b_g := 1) radSyncF radSyncGradHStoch radSyncGStoch
    radSyncAdjJacGStoch η β 11 0 0
  let sbX := fedDROBarX (b_h := 1) (b_g := 1) radSyncF radSyncGradHStoch radSyncGStoch
    radSyncAdjJacGStoch η β 11 0 0
  let sbY := fedDROBarY (b_h := 1) (b_g := 1) radSyncF radSyncGradHStoch radSyncGStoch
    radSyncAdjJacGStoch η β 11 0 0
  let sgS := fedDROGradPhiStoch (b_h := 1) (b_g := 1) radSyncF radSyncGradHStoch radSyncGStoch
    radSyncAdjJacGStoch η β 11 0 0
  have hgS_eq : ∀ r ω' k, sgS r ω' k = vec1 (if k = 0 then 1 else -1) := fun r ω' k ↦ by
    ext i; dsimp only [sgS]; rw [fedDROGradPhiStoch_def, localStochGrad_def, gradient_radSyncF]
    simp [radSyncGradHStoch_def, gradient_radSyncH, clientAverage_const Nat.one_pos]
  have hbX_eq : ∀ r ω, sbX r ω = 0 := by
    intro r; induction r with
    | zero => intro ω; exact fedDROBarX_zero Nat.two_pos ω
    | succ r ih =>
      intro ω'; dsimp only [sbX]; rw [fedDROBarX_succ Nat.two_pos]; change sbX r ω'.1 - _ = 0
      rw [ih]; ext i; simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
        clientAverage_euclidean_apply, Fin.sum_univ_two]
      change 0 - η r * ((2 : ℝ)⁻¹ * ((sgS r ω' 0).ofLp i + (sgS r ω' 1).ofLp i)) = 0
      rw [hgS_eq r ω' 0, hgS_eq r ω' 1]; norm_num
  have hX_le10 : ∀ r, r ≤ 10 → ∀ ω k,
      sX r ω k = vec1 ((if k = 0 then -(1 : ℝ) else 1) * r / 20) := by
    intro r; induction r with
    | zero => intro _ _ _; simp [sX]
    | succ r ih =>
      intro hr ω' k; have hns : (r + 1) % 11 ≠ 0 := by omega
      have hxstep := fedDROX_succ_not_sync (b_h := 1) (b_g := 1) (f := radSyncF)
        (gradHStoch := radSyncGradHStoch) (gStoch := radSyncGStoch)
        (adjJacGStoch := radSyncAdjJacGStoch) (η := η) (β := β) (I := 11) (x₀ := 0) (y₀ := 0)
        r hns ω' k
      dsimp only [sX]; rw [hxstep]; change sX r ω'.1 k - η r • sgS r ω' k = _
      rw [ih (by omega) ω'.1 k, hgS_eq r ω' k, hη_val r]
      ext i; simp; split_ifs <;> ring
  have hX10 : ∀ ω k, sX 10 ω k = vec1 (if k = 0 then -(1 / 2 : ℝ) else 1 / 2) := fun ω k ↦ by
    rw [hX_le10 10 le_rfl]; congr 1; split_ifs <;> norm_num
  have hX11 : ∀ ω' k, sX 11 ω' k = 0 := fun ω' _ ↦ by
    dsimp only [sX]; rw [fedDROX_succ_sync Nat.two_pos 10 (by omega)]; exact hbX_eq 11 ω'
  let μH10 := fedDROHistMeasure 1 1 μ_h μ_g 10; let μS := fedDROStepMeasure 1 1 μ_h μ_g
  let μBG := fedDROBatchGMeasure 1 μ_g
  have : IsProbabilityMeasure μH10 := isProbabilityMeasure_fedDROHistMeasure 1 1 μ_h μ_g 10
  have : IsProbabilityMeasure (fedDROHistMeasure 1 1 μ_h μ_g 11) :=
    isProbabilityMeasure_fedDROHistMeasure 1 1 μ_h μ_g 11
  let u : FedDROHistSpace 2 1 1 Unit Bool 10 → ℝ^1 := fun ω ↦ (1 - β 11) • sbY 10 ω
  let vBG : FedDROBatchGSpace 2 1 Bool → ℝ^1 := fun ζ ↦
    (-(1 - β 11) * Real.sin (1 / 2)) • vec1 ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2)
  let v : FedDROStepSpace 2 1 1 Unit Bool → ℝ^1 := fun s ↦ vBG s.2
  have hbY11 : ∀ ω s, sbY 11 (ω, s) = u ω + v s := fun ω s ↦ by
    have hy := fun k ↦ fedDROY_succ (b_h := 1) (b_g := 1) (f := radSyncF)
      (gradHStoch := radSyncGradHStoch) (gStoch := radSyncGStoch)
      (adjJacGStoch := radSyncAdjJacGStoch) (η := η) (β := β) (I := 11) (x₀ := 0) (y₀ := 0)
      10 (ω, s) k
    ext i; dsimp only [sbY]; rw [fedDROBarY_def, clientAverage_euclidean_apply, Fin.sum_univ_two,
      hy 0, hy 1, localEmbeddingUpdate_def, localEmbeddingUpdate_def]
    change (2 : ℝ)⁻¹ * (((1 - β 11) • (fedDROY (b_h := 1) (b_g := 1) radSyncF radSyncGradHStoch
        radSyncGStoch radSyncAdjJacGStoch η β 11 0 0 10 ω 0 -
        clientAverage fun j ↦ radSyncGStoch 0 (sX 10 ω 0) (s.2 0 j)) +
        clientAverage fun j ↦ radSyncGStoch 0 (sX 11 (ω, s) 0) (s.2 0 j)) i +
      ((1 - β 11) • (fedDROY (b_h := 1) (b_g := 1) radSyncF radSyncGradHStoch radSyncGStoch
        radSyncAdjJacGStoch η β 11 0 0 10 ω 1 -
        clientAverage fun j ↦ radSyncGStoch 1 (sX 10 ω 1) (s.2 1 j)) +
        clientAverage fun j ↦ radSyncGStoch 1 (sX 11 (ω, s) 1) (s.2 1 j)) i) = _
    rw [hX11 (ω, s) 0, hX11 (ω, s) 1, hX10 ω 0, hX10 ω 1]
    simp only [u, v, vBG, sbY, fedDROBarY_def, clientAverage_const Nat.one_pos, radSyncGStoch_def,
      Fin.isValue, ↓reduceIte, one_ne_zero, vec1_zero, PiLp.zero_apply, Real.sin_zero, mul_zero,
      add_zero, Real.sin_neg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      clientAverage_euclidean_apply, Fin.sum_univ_two, Fin.sum_univ_one, vec1_apply, smul_eq_mul]
    ring
  have hmu := (stronglyMeasurable_fedDROBarY (b_h := 1) (b_g := 1) (η := η) (β := β) (I := 11)
    (x₀ := 0) (y₀ := 0) (h := radSyncH) (g := radSyncG) stochLipAssump_radSync
    boundedVarAssump_radSync 10).const_smul (1 - β 11)
  have hiu2 : Integrable (fun ω ↦ ‖(1 - β 11) • sbY 10 ω‖ ^ 2) μH10 := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      (integrable_norm_fedDROBarY_sq (b_h := 1) (b_g := 1) (η := η) (β := β) (I := 11)
        (x₀ := 0) (y₀ := 0) (h := radSyncH) (g := radSyncG) stochLipAssump_radSync
        boundedVarAssump_radSync 10).const_mul ((1 - β 11) ^ 2)
  have hmvBG : StronglyMeasurable vBG := StronglyMeasurable.of_discrete
  have hivBG2 : Integrable (fun ζ ↦ ‖vBG ζ‖ ^ 2) μBG := by
    refine (integrable_const (((1 - β 11) * Real.sin (1 / 2)) ^ 2)).mono'
      (hmvBG.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [vBG]
    rw [norm_smul, Real.norm_eq_abs, norm_vec1, mul_pow, sq_abs, sq_abs]
    have hle : ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2) ^ 2 ≤ 1 := by
      cases ζ 0 0 <;> cases ζ 1 0 <;> norm_num
    nlinarith
  have hv0 : (∫ s, v s ∂μS) = 0 := by
    dsimp [μS, v]; rw [fedDROStepMeasure_def, integral_fun_snd vBG, probReal_univ, one_smul]
    dsimp [vBG, μBG, μ_g]; rw [integral_smul, integral_radSync_batch_zero, smul_zero]
  have hv2_eq : (∫ s, ‖v s‖ ^ 2 ∂μS) = (1 / 2) * (1 - β 11) ^ 2 * Real.sin (1 / 2) ^ 2 := by
    dsimp [μS, v]; rw [fedDROStepMeasure_def, integral_fun_snd (fun ζ ↦ ‖vBG ζ‖ ^ 2),
      probReal_univ, one_smul]
    simp_rw [fun ζ ↦ show ‖vBG ζ‖ ^ 2 = ((1 - β 11) ^ 2 * Real.sin (1 / 2) ^ 2) *
        ((-radSign (ζ 0 0) + radSign (ζ 1 0)) / 2) ^ 2 by
      dsimp [vBG]; rw [norm_smul, Real.norm_eq_abs, norm_vec1, mul_pow, sq_abs, sq_abs]; ring]
    dsimp [μBG, μ_g]; rw [integral_const_mul, integral_radSync_batch_sq]; ring
  have hLHS : (∫ ω', ‖sbY 11 ω'‖ ^ 2 ∂fedDROHistMeasure 1 1 μ_h μ_g 11) =
      (1 - β 11) ^ 2 * (∫ ω, ‖sbY 10 ω‖ ^ 2 ∂μH10) +
        (1 / 2) * (1 - β 11) ^ 2 * Real.sin (1 / 2) ^ 2 := by
    rw [show (11 : ℕ) = 10 + 1 from rfl, fedDROHistMeasure_succ]
    have hsplit : (fun q : FedDROHistSpace 2 1 1 Unit Bool 10 × FedDROStepSpace 2 1 1 Unit Bool ↦
        ‖sbY 11 q‖ ^ 2) = fun q ↦ ‖u q.1 + v q.2‖ ^ 2 := funext fun ⟨ω, s⟩ ↦ by rw [hbY11 ω s]
    have hmu' : @StronglyMeasurable _ _ _ (instMeasurableSpaceFedDROHistSpace 10) u := hmu
    have hmv : StronglyMeasurable v := hmvBG.comp_measurable measurable_snd
    have hiv2 : Integrable (fun s ↦ ‖v s‖ ^ 2) μS := hivBG2.comp_snd _
    rw [hsplit, integral_prod_add_sq (instα := instMeasurableSpaceFedDROHistSpace 10)
      hmu' hmv hiu2 hiv2 hv0, hv2_eq]
    simp_rw [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  have hgC10 : ∀ ω, clientAverage (fedDROGradPhiCond (b_h := 1) (b_g := 1) radSyncF
      radSyncGradHStoch radSyncGStoch radSyncAdjJacGStoch η β 11 0 0 radSyncH radSyncG 10 ω) = 0 :=
    fun _ ↦ by ext i; simp [fedDROGradPhiCond_def, expectedLocalGrad_def, gradient_radSyncF,
      gradient_radSyncH, Fin.sum_univ_two]
  have hdrift10 : ∑ k : Fin 2, (∫ ω, ‖sX 10 ω k - sbX 10 ω‖ ^ 2 ∂μH10) = 1 / 2 := by
    rw [Fin.sum_univ_two]; simp_rw [hbX_eq, sub_zero, hX10, norm_vec1, sq_abs]
    rw [integral_const_prob, integral_const_prob]; norm_num
  have hsin_lb : (23 / 48 : ℝ) ^ 2 < Real.sin (1 / 2) ^ 2 := by
    have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 = 23 / 48 by norm_num] at hgt
    exact pow_lt_pow_left₀ hgt (by norm_num) two_ne_zero
  simp_rw [radSyncG_def, clientAverage_zero, sub_zero, hgC10, norm_zero, zero_pow two_ne_zero]
  rw [integral_const_prob (fedDROHistMeasure 1 1 μ_h μ_g 10) 0, hLHS,
    show (∑ k : Fin 2, ∫ ω, ‖sX 10 ω k - sbX 10 ω‖ ^ 2 ∂fedDROHistMeasure 1 1 μ_h μ_g 10) =
      1 / 2 from hdrift10]
  simp_rw [hη_val, hβ_val]; nlinarith

/-! ## Section 3: Lemma G.6 & Theorem G.7 Potential Counterexample
(`descent_potential_unrepaired_false_of_beta_gt_one`) -/

private noncomputable def highCurvCosF (y : ℝ^1) : ℝ := (1 / 10 : ℝ) * (1 - Real.cos (10 * y 0))
private lemma hasDerivAt_highCurvCos_aux (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 10 : ℝ) * (1 - Real.cos (10 * t))) (Real.sin (10 * u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 10 * t) 10 u := by
    simpa using (hasDerivAt_id u).const_mul (10 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (10 * t)) (-Real.sin (10 * u) * 10) u :=
    (Real.hasDerivAt_cos (10 * u)).comp u h1
  convert ((hasDerivAt_const u (1 : ℝ)).sub h2).const_mul (1 / 10 : ℝ) using 1; ring
private lemma gradient_highCurvCosF (y : ℝ^1) :
    gradient highCurvCosF y = vec1 (Real.sin (10 * y 0)) :=
  gradient_fin1_of_hasDerivAt y (hasDerivAt_highCurvCos_aux (y 0))

private lemma lipAssump_beta_gt_one :
    LipAssump (fun _ : Fin 1 ↦ fun _ : ℝ^1 ↦ (0 : ℝ)) highCurvCosF (fun _ : Fin 1 ↦ id)
      10 1 1 1 1 := by
  have hAdj : ∀ x : ℝ^1, adjointJacobian (id : ℝ^1 → ℝ^1) x = ContinuousLinearMap.id ℝ (ℝ^1) :=
    fun _ ↦ by
      have hid : (id : ℝ^1 → ℝ^1) = fun z : ℝ^1 ↦ (1 : ℝ) • z := by ext z i; simp
      rw [hid, adjointJacobian_smul_id, one_smul]
  refine ⟨isLipschitzSmoothScalar_fin1 (by norm_num) hasDerivAt_highCurvCos_aux fun t₁ t₂ ↦ by
      calc |Real.sin (10 * t₁) - Real.sin (10 * t₂)| ≤ |10 * t₁ - 10 * t₂| :=
            Real.abs_sin_sub_sin_le _ _
        _ = 10 * |t₁ - t₂| := by rw [← mul_sub, abs_mul]; norm_num,
    fun _ ↦ ⟨differentiable_const 0, zero_lt_one, fun _ _ ↦ by simp⟩,
    fun _ ↦ ⟨differentiable_id, zero_lt_one, fun _ _ ↦ by
      rw [hAdj, hAdj, sub_self, norm_zero]; positivity⟩,
    isLipschitzFun_fin1 zero_lt_one fun t₁ t₂ ↦ by
      rw [one_mul,
        show (1 / 10 : ℝ) * (1 - Real.cos (10 * t₁)) - (1 / 10) * (1 - Real.cos (10 * t₂)) =
          (1 / 10) * (Real.cos (10 * t₂) - Real.cos (10 * t₁)) by ring,
        abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
      calc (1 / 10 : ℝ) * |Real.cos (10 * t₁) - Real.cos (10 * t₂)|
          ≤ (1 / 10) * |10 * t₁ - 10 * t₂| :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (by norm_num)
        _ = |t₁ - t₂| := by rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]; ring,
    fun _ ↦ ⟨zero_lt_one, fun _ _ ↦ by simp⟩⟩

/-- Counterexample on `fedDROHistMeasure` demonstrating that both the one-step potential descent
bound of Lemma G.6 (`main.tex` lines 1264–1274) and the telescoped potential bound of Theorem G.7
(`main.tex` lines 1297–1308) are strictly violated when $\beta = c_\beta \eta = 10 > 1$, even when
Assumptions 1–3, $B_g \ge 1$, both step-size upper bounds of Lemma G.6, the step-size bound of
Theorem G.7, and $T = 1600 \ge T_{\mathrm{th}}$ of Theorem G.1 all hold simultaneously. -/
theorem descent_potential_unrepaired_false_of_beta_gt_one :
    ∃ (h : Fin 1 → ℝ^1 → ℝ) (f : ℝ^1 → ℝ) (g : Fin 1 → ℝ^1 → ℝ^1)
      (gradHStoch : Fin 1 → ℝ^1 → Unit → ℝ^1) (gStoch : Fin 1 → ℝ^1 → Unit → ℝ^1)
      (adjJacGStoch : Fin 1 → ℝ^1 → Unit → (ℝ^1 →L[ℝ] ℝ^1))
      (μ_h μ_g : Fin 1 → Measure Unit) (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g : ℝ)
      (η β : ℕ → ℝ) (I T : ℕ) (x₀ y₀ : ℝ^1),
      (∀ k, IsProbabilityMeasure (μ_h k)) ∧ (∀ k, IsProbabilityMeasure (μ_g k)) ∧
      1 ≤ B_g ∧ 0 < I ∧ 0 < T ∧
      (∀ r, η r = Real.sqrt (((1 * 1 : ℕ) : ℝ) / (T : ℝ))) ∧
      (∀ r, β r = 4 * B_g ^ 4 * L_f ^ 2 * η r) ∧ 1 < β 1 ∧
      η 0 ≤ ((1 : ℝ) * 1) / (2 * (phiSmoothConst L_h B_f L_g B_g L_f * 1 * 1 + 8 * B_g ^ 2)) ∧
      η 0 ≤ ((1 : ℝ) * 1 * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2)) /
        (B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2)) ∧
      η 0 ≤ 1 / (3 * (I : ℝ) * Real.sqrt (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2)) ∧
      max (4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((1 * 1 : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2 /
          ((1 * 1 : ℕ) : ℝ))
        (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
            (((1 * 1 : ℕ) : ℝ) * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) ^ 2))
          ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((1 * 1 : ℕ) : ℝ))) ≤
        (T : ℝ) ∧
      StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g ∧
      BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g ∧
      BoundedHeteroAssump h g Δ_h Δ_g ∧
      let μH := fedDROHistMeasure 1 1 μ_h μ_g
      let bX := fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let X := fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let V := fedDROPotVal 1 1 f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ μ_h μ_g h g
      let L_Φ := phiSmoothConst L_h B_f L_g B_g L_f; let c_β := 4 * B_g ^ 4 * L_f ^ 2
      (-(η 0 / 2) * (∫ ω, ‖gradient (fedCompositeObj h f g) (bX 0 ω)‖ ^ 2 ∂(μH 0)) +
        η 0 * (2 * L_h ^ 2 + 4 * B_f ^ 2 * L_g ^ 2 + 8 * B_g ^ 4 * L_f ^ 2) *
          ((1 : ℝ)⁻¹ * ∑ k : Fin 1, ∫ ω, ‖X 0 ω k - bX 0 ω‖ ^ 2 ∂(μH 0)) +
        2 * (η 0) ^ 2 * L_Φ * σ_h ^ 2 / ((1 : ℝ) * 1) +
        4 * (η 0) ^ 2 * B_g ^ 2 * σ_h ^ 2 / ((1 : ℝ) * 1) +
        2 * (η 0) ^ 2 * L_Φ * B_f ^ 2 * σ_g ^ 2 / ((1 : ℝ) * 1) +
        (η 0) ^ 2 * (2 * c_β ^ 2 + 4 * B_g ^ 2 * B_f ^ 2) * σ_g ^ 2 / ((1 : ℝ) * 1) +
        48 * (η 0) ^ 2 * B_g ^ 2 * Δ_h ^ 2 / ((1 : ℝ) * 1) +
        48 * (η 0) ^ 2 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2 / ((1 : ℝ) * 1) < V 1 - V 0) ∧
      (-(η 0 / 2) * (∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient (fedCompositeObj h f g) (bX t ω)‖ ^ 2 ∂(μH t)) +
        (η 0) ^ 3 * ((I : ℝ) - 1) ^ 2 * (10 * L_h ^ 2 + 20 * B_f ^ 2 * L_g ^ 2 +
          40 * B_g ^ 4 * L_f ^ 2) / 1 * σ_h ^ 2 * (T : ℝ) +
        2 * (η 0) ^ 2 * L_Φ / ((1 : ℝ) * 1) * σ_h ^ 2 * (T : ℝ) +
        4 * (η 0) ^ 2 * B_g ^ 2 / ((1 : ℝ) * 1) * σ_h ^ 2 * (T : ℝ) +
        (η 0) ^ 3 * ((I : ℝ) - 1) ^ 2 * (10 * B_f ^ 2 * L_h ^ 2 + 20 * B_f ^ 4 * L_g ^ 2 +
          40 * B_f ^ 2 * B_g ^ 4 * L_f ^ 2) / 1 * σ_g ^ 2 * (T : ℝ) +
        2 * (η 0) ^ 2 * L_Φ * B_f ^ 2 / ((1 : ℝ) * 1) * σ_g ^ 2 * (T : ℝ) +
        (η 0) ^ 2 * (2 * c_β ^ 2 + 4 * B_f ^ 2 * B_g ^ 2) / ((1 : ℝ) * 1) * σ_g ^ 2 * (T : ℝ) +
        (η 0) ^ 3 * ((I : ℝ) - 1) ^ 2 * (30 * L_h ^ 2 + 60 * B_f ^ 2 * L_g ^ 2 +
          120 * B_g ^ 4 * L_f ^ 2) * Δ_h ^ 2 * (T : ℝ) +
        48 * (η 0) ^ 2 * B_g ^ 2 / ((1 : ℝ) * 1) * Δ_h ^ 2 * (T : ℝ) +
        (η 0) ^ 3 * ((I : ℝ) - 1) ^ 2 * (30 * B_f ^ 2 * L_h ^ 2 + 60 * B_f ^ 4 * L_g ^ 2 +
          120 * B_f ^ 2 * B_g ^ 4 * L_f ^ 2) * Δ_g ^ 2 * (T : ℝ) +
        48 * (η 0) ^ 2 * B_f ^ 2 * B_g ^ 2 / ((1 : ℝ) * 1) * Δ_g ^ 2 * (T : ℝ) < V T - V 0) := by
  let h : Fin 1 → ℝ^1 → ℝ := fun _ _ ↦ 0; let f : ℝ^1 → ℝ := highCurvCosF
  let g : Fin 1 → ℝ^1 → ℝ^1 := fun _ ↦ id
  let gradHStoch : Fin 1 → ℝ^1 → Unit → ℝ^1 := fun k x _ ↦ gradient (h k) x
  let gStoch : Fin 1 → ℝ^1 → Unit → ℝ^1 := fun k x _ ↦ g k x
  let adjJacGStoch : Fin 1 → ℝ^1 → Unit → (ℝ^1 →L[ℝ] ℝ^1) := fun k x _ ↦ adjointJacobian (g k) x
  let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 1 : ℕ) : ℝ) / (1600 : ℝ))
  let β : ℕ → ℝ := fun r ↦ 4 * (1 : ℝ) ^ 4 * (10 : ℝ) ^ 2 * η r
  let x₀ : ℝ^1 := 0; let y₀ : ℝ^1 := vec1 (2 * Real.pi)
  have hLip := lipAssump_beta_gt_one
  have hη_val : ∀ r, η r = 1 / 40 := fun _ ↦ by
    dsimp [η]; rw [Nat.cast_one, show (1 : ℝ) / (1600 : ℝ) = (1 / 40 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hβ_val : ∀ r, β r = 10 := fun r ↦ by dsimp [β]; rw [hη_val r]; norm_num
  have hHet : BoundedHeteroAssump h g (1 / 100) (1 / 100) := ⟨by norm_num, by norm_num,
    fun _ x ↦ by rw [gradient_globalNonCompObj h x (fun _ ↦ differentiableAt_const 0)]
                 simp [h, clientAverage_const Nat.one_pos],
    fun _ x ↦ by rw [adjointJacobian_globalInnerObj g x (fun _ ↦ differentiableAt_id)]
                 simp [g, clientAverage_const Nat.one_pos]⟩
  have hη_thm7 : η 0 ≤ 1 / (3 * ((1 : ℕ) : ℝ) * Real.sqrt (24 * 1 ^ 2 + 24 * 1 ^ 2 * 1 ^ 2)) := by
    rw [hη_val 0, Nat.cast_one, mul_one, div_le_div_iff₀ (by norm_num) (by positivity), one_mul,
      one_mul]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  refine ⟨h, f, g, gradHStoch, gStoch, adjJacGStoch, fun _ ↦ Measure.dirac (),
    fun _ ↦ Measure.dirac (), 10, 1, 1, 1, 1, 1 / 100, 1 / 100, 1 / 100, 1 / 100, η, β, 1, 1600,
    x₀, y₀, fun _ ↦ inferInstance, fun _ ↦ inferInstance, le_rfl, Nat.one_pos, by omega,
    fun _ ↦ rfl, fun _ ↦ rfl, by rw [hβ_val 1]; norm_num,
    by rw [hη_val 0, phiSmoothConst_def]; norm_num, by rw [hη_val 0]; norm_num, hη_thm7,
    by rw [phiSmoothConst_def, max_le_iff, max_le_iff]
       exact ⟨by norm_num, by norm_num, by norm_num⟩,
    hLip.toStochLipAssump_dirac, hLip.boundedVarAssump_dirac (by norm_num) (by norm_num), hHet, ?_⟩
  dsimp only
  have : ∀ t, IsProbabilityMeasure (fedDROHistMeasure 1 1 (fun _ : Fin 1 ↦ Measure.dirac ())
      (fun _ : Fin 1 ↦ Measure.dirac ()) t) :=
    fun t ↦ isProbabilityMeasure_fedDROHistMeasure 1 1 _ _ t
  let pX := fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
  let pY := fedDROY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
  let pV := fedDROPotVal 1 1 f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
    (fun _ ↦ Measure.dirac ()) (fun _ ↦ Measure.dirac ()) h g
  have hXY : ∀ t ω, pX t ω 0 = 0 ∧ pY t ω 0 = ((-9 : ℝ) ^ t) • y₀ := by
    intro t; induction t with
    | zero => intro _; simp [pX, pY, x₀]
    | succ t ih =>
      intro ω'
      have hbYt : fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
          t ω'.1 = ((-9 : ℝ) ^ t) • y₀ := by
        rw [fedDROBarY_def, show fedDROY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
          β 1 x₀ y₀ t ω'.1 = fun _ ↦ ((-9 : ℝ) ^ t) • y₀ from funext fun k ↦ by
            rw [Subsingleton.elim k 0]; exact (ih ω'.1).2, clientAverage_const Nat.one_pos]
      have hgradFt : gradient f (fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch
          adjJacGStoch η β 1 x₀ y₀ t ω'.1) = 0 := by
        rw [hbYt, gradient_highCurvCosF]; ext i
        simp only [vec1_apply, PiLp.zero_apply, y₀, PiLp.smul_apply, smul_eq_mul]
        rw [show 10 * ((-9 : ℝ) ^ t * (2 * Real.pi)) =
          (((20 * (-9 : ℤ) ^ t : ℤ)) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
      have hgSt : fedDROGradPhiStoch (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch
          η β 1 x₀ y₀ t ω' = 0 := by
        ext k i; rw [fedDROGradPhiStoch_def, localStochGrad_def, hgradFt]; simp [gradHStoch, h]
      have hXnext : pX (t + 1) ω' 0 = 0 := by
        dsimp only [pX]; rw [fedDROX_succ_sync Nat.one_pos t (Nat.mod_one _),
          fedDROBarX_succ Nat.one_pos, fedDROBarX_def]
        rw [show fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀ t ω'.1 =
          fun _ ↦ 0 from funext fun k ↦ by rw [Subsingleton.elim k 0]; exact (ih ω'.1).1,
          clientAverage_zero, hgSt, show (0 : Fin 1 → ℝ^1) = fun _ ↦ 0 from rfl,
          clientAverage_zero, smul_zero, sub_zero]
      refine ⟨hXnext, ?_⟩
      dsimp only [pY]; rw [fedDROY_succ, localEmbeddingUpdate_def]
      change (1 - β (t + 1)) • (pY t ω'.1 0 - clientAverage fun _ ↦ gStoch 0 (pX t ω'.1 0) ()) +
        clientAverage (fun _ ↦ gStoch 0 (pX (t + 1) ω' 0) ()) = _
      rw [(ih ω'.1).2, (ih ω'.1).1, hXnext, hβ_val (t + 1)]
      simp [gStoch, g, pow_succ, mul_comm ((-9 : ℝ) ^ t) (-9), smul_smul]; norm_num
  have hbX_zero : ∀ t ω, fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1
      x₀ y₀ t ω = 0 := fun t ω ↦ by
    rw [fedDROBarX_def, show fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1
      x₀ y₀ t ω = fun _ ↦ 0 from funext fun k ↦ by rw [Subsingleton.elim k 0]; exact (hXY t ω).1,
      clientAverage_zero]
  have hPhi0 : fedCompositeObj h f g 0 = 0 := by
    rw [fedCompositeObj_def, globalNonCompObj_zero, globalInnerObj_def]; simp [g, f, highCurvCosF]
  have hgradPhi0 : gradient (fedCompositeObj h f g) 0 = 0 := by
    have hId : fedCompositeObj h f g = f := by
      ext x; rw [fedCompositeObj_def, globalNonCompObj_zero, globalInnerObj_def]
      dsimp only [g, id]; rw [clientAverage_const Nat.one_pos, zero_add]
    rw [hId, gradient_highCurvCosF]; simp
  have hV_eq : ∀ t : ℕ, pV t = (81 : ℝ) ^ t * (4 * Real.pi ^ 2) := fun t ↦ by
    dsimp only [pV]; rw [fedDROPotVal_def, potentialFn_def]
    have hbYt : ∀ ω, fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀
        y₀ t ω = ((-9 : ℝ) ^ t) • y₀ := fun ω ↦ by
      rw [fedDROBarY_def, show fedDROY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β
        1 x₀ y₀ t ω = fun _ ↦ ((-9 : ℝ) ^ t) • y₀ from funext fun k ↦ by
          rw [Subsingleton.elim k 0]; exact (hXY t ω).2, clientAverage_const Nat.one_pos]
    have hgXt : ∀ ω, clientAverage (fun k ↦ g k (fedDROX (b_h := 1) (b_g := 1) f gradHStoch
        gStoch adjJacGStoch η β 1 x₀ y₀ t ω k)) = 0 := fun ω ↦ by
      rw [show (fun k ↦ g k (fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1
        x₀ y₀ t ω k)) = fun _ ↦ 0 from funext fun k ↦ by
          rw [Subsingleton.elim k 0]; change g 0 (pX t ω 0) = 0; rw [(hXY t ω).1]; simp [g],
        clientAverage_zero]
    simp_rw [← fedDROBarX_def, hbX_zero, hPhi0, hbYt, hgXt, sub_zero, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, y₀, norm_vec1, sq_abs]
    rw [integral_zero, zero_add, integral_const_prob, show ((-9 : ℝ) ^ t) ^ 2 = (81 : ℝ) ^ t by
      rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num]; ring
  have hpi4 : 16 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hpow1600 : (81 : ℝ) ^ 1 ≤ (81 : ℝ) ^ 1600 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hX0_zero : ∀ ω k, fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀
      y₀ 0 ω k = 0 := fun ω k ↦ by rw [Subsingleton.elim k 0]; exact (hXY 0 ω).1
  have hV1_le : (81 : ℝ) ^ 1 * (4 * Real.pi ^ 2) - (81 : ℝ) ^ 0 * (4 * Real.pi ^ 2) ≤
      (81 : ℝ) ^ 1600 * (4 * Real.pi ^ 2) - (81 : ℝ) ^ 0 * (4 * Real.pi ^ 2) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right hpow1600 (by positivity)) _
  dsimp only [pV] at hV_eq
  simp_rw [hbX_zero, hgradPhi0, hX0_zero, sub_zero, norm_zero, zero_pow two_ne_zero,
    integral_const_prob, Finset.sum_const_zero, hV_eq, hη_val, phiSmoothConst_def]
  push_cast; refine ⟨by nlinarith, lt_of_lt_of_le (by nlinarith) hV1_le⟩

/-! ## Section 4: Theorem 5.1 & Theorem G.1 Stationarity Counterexample
(`fedDRO_convergence_unrepaired_false_of_beta_gt_one`) -/

private noncomputable def veryHighCurvCosF (y : ℝ^1) : ℝ :=
  (1 / 100 : ℝ) * (1 - Real.cos (100 * y 0))

private lemma hasDerivAt_veryHighCurvCos_aux (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 100 : ℝ) * (1 - Real.cos (100 * t)))
      (Real.sin (100 * u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 100 * t) 100 u := by
    simpa using (hasDerivAt_id u).const_mul (100 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (100 * t)) (-Real.sin (100 * u) * 100) u :=
    (Real.hasDerivAt_cos (100 * u)).comp u h1
  convert ((hasDerivAt_const u (1 : ℝ)).sub h2).const_mul (1 / 100 : ℝ) using 1; ring

private lemma gradient_veryHighCurvCosF (y : ℝ^1) :
    gradient veryHighCurvCosF y = vec1 (Real.sin (100 * y 0)) :=
  gradient_fin1_of_hasDerivAt y (hasDerivAt_veryHighCurvCos_aux (y 0))

private lemma lipAssump_conv_beta_gt_one :
    LipAssump (fun _ : Fin 1 ↦ fun _ : ℝ^1 ↦ (0 : ℝ)) veryHighCurvCosF (fun _ : Fin 1 ↦ id)
      100 (1 / 1000) (1 / 1000) 1 1 := by
  have hAdj : ∀ x : ℝ^1, adjointJacobian (id : ℝ^1 → ℝ^1) x = ContinuousLinearMap.id ℝ (ℝ^1) :=
    fun _ ↦ by
      have hid : (id : ℝ^1 → ℝ^1) = fun z : ℝ^1 ↦ (1 : ℝ) • z := by ext z i; simp
      rw [hid, adjointJacobian_smul_id, one_smul]
  refine ⟨isLipschitzSmoothScalar_fin1 (by norm_num) hasDerivAt_veryHighCurvCos_aux
      fun t₁ t₂ ↦ by
        calc |Real.sin (100 * t₁) - Real.sin (100 * t₂)| ≤ |100 * t₁ - 100 * t₂| :=
              Real.abs_sin_sub_sin_le _ _
          _ = 100 * |t₁ - t₂| := by rw [← mul_sub, abs_mul]; norm_num,
    fun _ ↦ ⟨differentiable_const 0, by norm_num, fun _ _ ↦ by simp⟩,
    fun _ ↦ ⟨differentiable_id, by norm_num, fun _ _ ↦ by
      rw [hAdj, hAdj, sub_self, norm_zero]; positivity⟩,
    isLipschitzFun_fin1 zero_lt_one fun t₁ t₂ ↦ by
      rw [one_mul,
        show (1 / 100 : ℝ) * (1 - Real.cos (100 * t₁)) -
            (1 / 100) * (1 - Real.cos (100 * t₂)) =
          (1 / 100) * (Real.cos (100 * t₂) - Real.cos (100 * t₁)) by ring,
        abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
      calc (1 / 100 : ℝ) * |Real.cos (100 * t₁) - Real.cos (100 * t₂)|
          ≤ (1 / 100) * |100 * t₁ - 100 * t₂| :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (by norm_num)
        _ = |t₁ - t₂| := by rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]; ring,
    fun _ ↦ ⟨zero_lt_one, fun _ _ ↦ by simp⟩⟩

/-- Counterexample on `fedDROHistMeasure` demonstrating that the main stationarity convergence
bounds of both Theorem G.1 (`main.tex` lines 932–946) and Theorem 5.1 (`main.tex` lines 536–547,
1399–1404) are strictly violated when $T = 4 \times 10^8 \ge T_{\mathrm{th}}$ omits $\beta \le 1$:
with $\beta = c_\beta \eta = 2 > 1$, the inner-embedding tracker $\bar{y}^t$ oscillates in a
period-2 cycle between $0$ and $\mathrm{vec1}(\pi / 100)$ where $\nabla f(\bar{y}^t) = 0$, freezing
$\bar{x}^t$ at $x_0 = \mathrm{vec1}(\pi / 200)$ where $\|\nabla \Phi(\bar{x}^t)\|^2 = 1$. -/
theorem fedDRO_convergence_unrepaired_false_of_beta_gt_one :
    ∃ (h : Fin 1 → ℝ^1 → ℝ) (f : ℝ^1 → ℝ) (g : Fin 1 → ℝ^1 → ℝ^1)
      (gradHStoch : Fin 1 → ℝ^1 → Unit → ℝ^1) (gStoch : Fin 1 → ℝ^1 → Unit → ℝ^1)
      (adjJacGStoch : Fin 1 → ℝ^1 → Unit → (ℝ^1 →L[ℝ] ℝ^1))
      (μ_h μ_g : Fin 1 → Measure Unit) (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g : ℝ)
      (η β : ℕ → ℝ) (I T : ℕ) (x₀ y₀ xStar : ℝ^1),
      (∀ k, IsProbabilityMeasure (μ_h k)) ∧ (∀ k, IsProbabilityMeasure (μ_g k)) ∧
      1 ≤ B_g ∧ 0 < I ∧ 0 < T ∧ (T - 1) % I = 0 ∧
      (∀ x, fedCompositeObj h f g xStar ≤ fedCompositeObj h f g x) ∧
      (∀ r, η r = Real.sqrt (((1 * 1 : ℕ) : ℝ) / (T : ℝ))) ∧
      (∀ r, β r = 4 * B_g ^ 4 * L_f ^ 2 * η r) ∧ 1 < β 1 ∧
      max (4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((1 * 1 : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2 /
          ((1 * 1 : ℕ) : ℝ))
        (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
            (((1 * 1 : ℕ) : ℝ) * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) ^ 2))
          ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((1 * 1 : ℕ) : ℝ))) ≤
        (T : ℝ) ∧
      StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g ∧
      BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g ∧
      BoundedHeteroAssump h g Δ_h Δ_g ∧
      let μH := fedDROHistMeasure 1 1 μ_h μ_g
      let bX := fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let bY := fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
      let L_Φ := phiSmoothConst L_h B_f L_g B_g L_f; let c_β := 4 * B_g ^ 4 * L_f ^ 2
      let barL := 10 * L_h ^ 2 + 20 * B_f ^ 2 * L_g ^ 2 + 40 * B_g ^ 4 * L_f ^ 2
      let rateC := max ((((1 * 1 : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2) / (T : ℝ))
        (1 / Real.sqrt (((1 * 1 : ℕ) : ℝ) * (T : ℝ)))
      (2 * (fedCompositeObj h f g (bX 0 PUnit.unit) - fedCompositeObj h f g xStar +
            ‖bY 0 PUnit.unit - globalInnerObj g (bX 0 PUnit.unit)‖ ^ 2) /
          Real.sqrt (((1 * 1 : ℕ) : ℝ) * (T : ℝ)) +
        ((1 : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) *
          (2 * barL * σ_h ^ 2 + 2 * B_f ^ 2 * barL * σ_g ^ 2) +
        (1 / Real.sqrt (((1 * 1 : ℕ) : ℝ) * (T : ℝ))) *
          ((4 * L_Φ + 8 * B_g ^ 2) * σ_h ^ 2 +
            (4 * L_Φ * B_f ^ 2 + 4 * c_β ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2) +
        (((1 * 1 : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) *
          (6 * barL * Δ_h ^ 2 + 6 * B_f ^ 2 * barL * Δ_g ^ 2) +
        (1 / Real.sqrt (((1 * 1 : ℕ) : ℝ) * (T : ℝ))) *
          (96 * B_g ^ 2 * Δ_h ^ 2 + 96 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient (fedCompositeObj h f g) (bX t ω)‖ ^ 2 ∂(μH t)) ∧
      (2 * (fedCompositeObj h f g (bX 0 PUnit.unit) - fedCompositeObj h f g xStar +
            ‖bY 0 PUnit.unit - globalInnerObj g (bX 0 PUnit.unit)‖ ^ 2) /
          Real.sqrt (((1 * 1 : ℕ) : ℝ) * (T : ℝ)) +
        rateC * ((2 * barL + 4 * L_Φ + 8 * B_g ^ 2) * σ_h ^ 2 +
          (2 * B_f ^ 2 * barL + 4 * L_Φ * B_f ^ 2 + 4 * c_β ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) *
            σ_g ^ 2) +
        rateC * ((6 * barL + 96 * B_g ^ 2) * Δ_h ^ 2 +
          (6 * B_f ^ 2 * barL + 96 * B_f ^ 2 * B_g ^ 2) * Δ_g ^ 2) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖gradient (fedCompositeObj h f g) (bX t ω)‖ ^ 2 ∂(μH t)) := by
  let h : Fin 1 → ℝ^1 → ℝ := fun _ _ ↦ 0; let f : ℝ^1 → ℝ := veryHighCurvCosF
  let g : Fin 1 → ℝ^1 → ℝ^1 := fun _ ↦ id
  let gradHStoch : Fin 1 → ℝ^1 → Unit → ℝ^1 := fun k x _ ↦ gradient (h k) x
  let gStoch : Fin 1 → ℝ^1 → Unit → ℝ^1 := fun k x _ ↦ g k x
  let adjJacGStoch : Fin 1 → ℝ^1 → Unit → (ℝ^1 →L[ℝ] ℝ^1) := fun k x _ ↦ adjointJacobian (g k) x
  let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 1 : ℕ) : ℝ) / (400000000 : ℝ))
  let β : ℕ → ℝ := fun r ↦ 4 * (1 : ℝ) ^ 4 * (100 : ℝ) ^ 2 * η r
  let x₀ : ℝ^1 := vec1 (Real.pi / 200); let y₀ : ℝ^1 := 0
  have hLip := lipAssump_conv_beta_gt_one
  have hId : fedCompositeObj h f g = f := by
    ext x; rw [fedCompositeObj_def, globalNonCompObj_zero, globalInnerObj_def]
    dsimp only [g, id]; rw [clientAverage_const Nat.one_pos, zero_add]
  have hMin : ∀ x, fedCompositeObj h f g 0 ≤ fedCompositeObj h f g x := fun x ↦ by
    rw [hId]; simp only [f, veryHighCurvCosF, PiLp.zero_apply, mul_zero, Real.cos_zero, sub_self]
    linarith [Real.cos_le_one (100 * x 0)]
  have hη_val : ∀ r, η r = 1 / 20000 := fun _ ↦ by
    dsimp [η]; rw [Nat.cast_one, show (1 : ℝ) / (400000000 : ℝ) = (1 / 20000 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hβ_val : ∀ r, β r = 2 := fun r ↦ by dsimp [β]; rw [hη_val r]; norm_num
  have hHet : BoundedHeteroAssump h g (1 / 1000000) (1 / 1000000) := ⟨by norm_num, by norm_num,
    fun _ x ↦ by rw [gradient_globalNonCompObj h x (fun _ ↦ differentiableAt_const 0)]
                 simp [h, clientAverage_const Nat.one_pos],
    fun _ x ↦ by rw [adjointJacobian_globalInnerObj g x (fun _ ↦ differentiableAt_id)]
                 simp [g, clientAverage_const Nat.one_pos]⟩
  refine ⟨h, f, g, gradHStoch, gStoch, adjJacGStoch, fun _ ↦ Measure.dirac (),
    fun _ ↦ Measure.dirac (), 100, 1 / 1000, 1 / 1000, 1, 1, 1 / 1000000, 1 / 1000000,
    1 / 1000000, 1 / 1000000, η, β, 1, 400000000, x₀, y₀, 0,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, le_rfl, Nat.one_pos, by omega, Nat.mod_one _,
    hMin, fun _ ↦ rfl, fun _ ↦ rfl, by rw [hβ_val 1]; norm_num,
    by rw [phiSmoothConst_def, max_le_iff, max_le_iff]
       exact ⟨by norm_num, by norm_num, by norm_num⟩,
    hLip.toStochLipAssump_dirac, hLip.boundedVarAssump_dirac (by norm_num) (by norm_num), hHet, ?_⟩
  dsimp only
  have : ∀ t, IsProbabilityMeasure (fedDROHistMeasure 1 1 (fun _ : Fin 1 ↦ Measure.dirac ())
      (fun _ : Fin 1 ↦ Measure.dirac ()) t) :=
    fun t ↦ isProbabilityMeasure_fedDROHistMeasure 1 1 _ _ t
  let pX := fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
  let pY := fedDROY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
  have hXY : ∀ t ω,
      pX t ω 0 = x₀ ∧ pY t ω 0 = if t % 2 = 0 then 0 else vec1 (Real.pi / 100) := by
    intro t; induction t with
    | zero => intro _; simp [pX, pY, y₀]
    | succ t ih =>
      intro ω'
      have hbYt : fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀
          t ω'.1 = if t % 2 = 0 then 0 else vec1 (Real.pi / 100) := by
        rw [fedDROBarY_def, show fedDROY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
          β 1 x₀ y₀ t ω'.1 = fun _ ↦ if t % 2 = 0 then 0 else vec1 (Real.pi / 100) from
            funext fun k ↦ by rw [Subsingleton.elim k 0]; exact (ih ω'.1).2,
          clientAverage_const Nat.one_pos]
      have hgradFt : gradient f (fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch
          adjJacGStoch η β 1 x₀ y₀ t ω'.1) = 0 := by
        rw [hbYt, gradient_veryHighCurvCosF]; ext i
        split_ifs <;> simp [show (100 : ℝ) * (Real.pi / 100) = Real.pi by ring, Real.sin_pi]
      have hgSt : fedDROGradPhiStoch (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch
          η β 1 x₀ y₀ t ω' = 0 := by
        ext k i; rw [fedDROGradPhiStoch_def, localStochGrad_def, hgradFt]; simp [gradHStoch, h]
      have hXnext : pX (t + 1) ω' 0 = x₀ := by
        dsimp only [pX]; rw [fedDROX_succ_sync Nat.one_pos t (Nat.mod_one _),
          fedDROBarX_succ Nat.one_pos, fedDROBarX_def]
        rw [show fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀ t ω'.1 =
          fun _ ↦ x₀ from funext fun k ↦ by rw [Subsingleton.elim k 0]; exact (ih ω'.1).1,
          clientAverage_const Nat.one_pos, hgSt, show (0 : Fin 1 → ℝ^1) = fun _ ↦ 0 from rfl,
          clientAverage_zero, smul_zero, sub_zero]
      refine ⟨hXnext, ?_⟩
      dsimp only [pY]; rw [fedDROY_succ, localEmbeddingUpdate_def]
      change (1 - β (t + 1)) • (pY t ω'.1 0 - clientAverage fun _ ↦ gStoch 0 (pX t ω'.1 0) ()) +
        clientAverage (fun _ ↦ gStoch 0 (pX (t + 1) ω' 0) ()) = _
      rw [(ih ω'.1).2, (ih ω'.1).1, hXnext, hβ_val (t + 1)]
      dsimp only [gStoch, g, id]; rw [clientAverage_const Nat.one_pos]
      by_cases ht : t % 2 = 0
      · have ht1 : (t + 1) % 2 ≠ 0 := by omega
        simp only [ht, ht1, ↓reduceIte]; ext i; simp [x₀]; ring
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp only [ht, ht1, ↓reduceIte]; ext i; simp [x₀]; ring
  have hbX_eq : ∀ t ω, fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1
      x₀ y₀ t ω = x₀ := fun t ω ↦ by
    rw [fedDROBarX_def, show fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η β 1
      x₀ y₀ t ω = fun _ ↦ x₀ from funext fun k ↦ by rw [Subsingleton.elim k 0]; exact (hXY t ω).1,
      clientAverage_const Nat.one_pos]
  have hgradPhi_x0 : ‖gradient (fedCompositeObj h f g) x₀‖ ^ 2 = 1 := by
    rw [hId, gradient_veryHighCurvCosF, show 100 * (x₀ 0) = Real.pi / 2 by simp [x₀]; ring,
      Real.sin_pi_div_two, norm_vec1]; norm_num
  have hPhi_x0 : fedCompositeObj h f g x₀ = 1 / 100 := by
    rw [hId]; dsimp only [f, veryHighCurvCosF]
    rw [show 100 * (x₀ 0) = Real.pi / 2 by simp [x₀]; ring, Real.cos_pi_div_two]; norm_num
  have hPhi_0 : fedCompositeObj h f g 0 = 0 := by
    rw [hId]; simp [f, veryHighCurvCosF]
  have hInitTrack : ‖y₀ - globalInnerObj g x₀‖ ^ 2 ≤ 4 / 10000 := by
    rw [globalInnerObj_def, show (fun k ↦ g k x₀) = fun _ ↦ x₀ from rfl,
      clientAverage_const Nat.one_pos]
    dsimp only [y₀, x₀]; rw [zero_sub, norm_neg, norm_vec1, sq_abs]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have hSqrt : Real.sqrt (((1 * 1 : ℕ) : ℝ) * ((400000000 : ℕ) : ℝ)) = 20000 := by
    rw [show (((1 * 1 : ℕ) : ℝ) * ((400000000 : ℕ) : ℝ)) = (20000 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  simp_rw [hbX_eq, fedDROBarY_zero Nat.one_pos, hgradPhi_x0, integral_const_prob,
    hPhi_x0, hPhi_0, hSqrt, phiSmoothConst_def]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hRate : max ((((1 * 1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) ^ 2) / ((400000000 : ℕ) : ℝ))
      (1 / 20000) = 1 / 20000 := by norm_num
  rw [hRate]
  constructor <;> nlinarith

end Papers.arxiv_2311_12652
