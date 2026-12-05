module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2306_05765.PerturbedSystem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Well Duffing Witnesses and Source Discrepancy Counterexamples

Genuine figure-eight double-well Hamiltonian systems instantiating `PerturbedHamSystem` in 1 and 2
DOF for Anatoly Neishtadt, "On change of slow variables at crossing the separatrices"
(`arXiv:2306.05765`), plus counterexamples for three source misprints in Sections 2, 3.2(b), 4.2.

## Main declarations

- `Papers.arxiv_2306_05765.asymmDuffingPotential`, `asymmDuffingSystem`: $C^3$ asymmetric
  double-well potential (`d = 1`) with hyperbolic saddle `asymmDuffingSystem_isSaddleAt`, explicit
  homoclinic orbits `asymmRightOrbit`/`asymmLeftOrbit`, loop areas `asymmArea₁` (`asymmArea₁_def`),
  `asymmArea₂` (`asymmArea₂_def`), `asymmArea₃` (`asymmArea₃_def`), derivatives
  (`hasDerivAt_asymmArea₃`), and positive rates $\Theta_1(0)=8/3, \Theta_2(0)=4/3, \Theta_3(0)=4$.
- `Papers.arxiv_2306_05765.duffingLoopPeriod`: period scaling `duffingLoopPeriod_scaling`, lower
  bound `duffingLoopPeriod_add_log_gt`, and `tendsto_duffingLoopPeriod_add_log` ($b_0 = \ln 16$).
- `Papers.arxiv_2306_05765.slowFastDuffingH`, `slowFastDuffingSystem`: two-DOF double-well
  system (`d = 2`) with saddle, loop area `slowFastArea`, Poisson bracket
  `slowFastPoisson_area_saddleEnergy` ($\Theta_1=\Theta_2=2\sqrt{2+y+x}>0$), and $z=0$ orbits.
- `Papers.arxiv_2306_05765.erratum_innerAvgUh1_blowup`, `erratum_innerAvgUh1_witness`,
  `erratum_trap_extra_a_discrepancy`, `erratum_trap_extra_a_witness`,
  `erratum_slowFast_fzSaddle_witness`: formal counterexamples for the three source discrepancies.

## Source correspondence
From `slow_jump.tex`: Sections 1–2 ->
`asymmDuffingSystem`, `duffingLoopPeriod`; Section 4.1 -> `asymmArea₁`–`₃`; Section 4.2 ->
`slowFastDuffingSystem`, `slowFastArea`, `slowFastPoisson`.

## Formalization Notes
- Section 2 (`innerAvgUh1` misprint `b₁` for `bᵢ`): `erratum_innerAvgUh1_blowup`/`witness`.
- Section 3.2(b) (extra factor `a` on `-a \ln(h_n + \varepsilon \Theta_1)`):
  `erratum_trap_extra_a_discrepancy`, `erratum_trap_extra_a_witness`.
- Section 4.2 ($f_{z,C}=(-\partial_x h_C, \partial_x h_C)$ misprint):
  `erratum_slowFast_fzSaddle_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2306_05765

open Filter Topology
open scoped Real Interval InnerProductSpace

private noncomputable abbrev projP (d : ℕ) : ℝ × ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d))
private noncomputable abbrev projQ (d : ℕ) : ℝ × ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)))
private noncomputable abbrev projZ {d : ℕ} (i : Fin d) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp ((ContinuousLinearMap.snd ℝ ℝ
    (EuclideanSpace ℝ (Fin d))).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d))))
private lemma hasFDerivAt_projP {d : ℕ} (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ y.1) (projP d) x := hasFDerivAt_fst
private lemma hasFDerivAt_projQ {d : ℕ} (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ y.2.1) (projQ d) x :=
  hasFDerivAt_fst.comp x hasFDerivAt_snd
private lemma hasFDerivAt_projZ {d : ℕ} (i : Fin d) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ y.2.2.ofLp i) (projZ i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
private lemma hasFDerivAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (c : ℝ) :
    HasFDerivAt (fun y ↦ f y / c) (c⁻¹ • f') x :=
  ((hf.mul_const c⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (div_eq_mul_inv (f y) c).symm)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

/-! ### Smoothness and derivatives of the asymmetric double-well potential -/

section AsymmetricPotential

private noncomputable def posPartPow (k : ℕ) (q : ℝ) : ℝ := if 0 ≤ q then q ^ k else 0
private lemma continuous_posPartPow_one : Continuous (posPartPow 1) := by
  have hfun : posPartPow 1 = fun q : ℝ ↦ max q 0 := by
    ext q; unfold posPartPow; split_ifs with hq
    · simpa [pow_one] using (max_eq_left hq).symm
    · exact (max_eq_right (lt_of_not_ge hq).le).symm
  rw [hfun]; exact continuous_id.max continuous_const
private lemma hasDerivAt_posPartPow {k : ℕ} (hk : 2 ≤ k) (q : ℝ) :
    HasDerivAt (posPartPow k) (k * posPartPow (k - 1) q) q := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [show (k : ℝ) * posPartPow (k - 1) q = 0 by simp [posPartPow, hq.not_ge] ]
    exact (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hq) fun y hy ↦ by simp [posPartPow, hy.not_ge])
  · rw [show (k : ℝ) * posPartPow (k - 1) 0 = 0 by simp [posPartPow, zero_pow hk1] ]
    have hR : HasDerivWithinAt (posPartPow k) 0 (Set.Ici 0) 0 := by
      have hpow := (hasDerivAt_pow k (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      rw [zero_pow hk1, mul_zero] at hpow
      exact hpow.congr (fun y hy ↦ by simp [posPartPow, Set.mem_Ici.mp hy])
        (by simp [posPartPow, zero_pow hk0])
    have hL : HasDerivWithinAt (posPartPow k) 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr (fun y hy ↦ ?_)
        (by simp [posPartPow, zero_pow hk0])
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
      · simp [posPartPow, zero_pow hk0]
      · simp [posPartPow, hlt.not_ge]
    simpa [Set.Ici_union_Iic, hasDerivWithinAt_univ] using hR.union hL
  · rw [show (k : ℝ) * posPartPow (k - 1) q = k * q ^ (k - 1) by simp [posPartPow, hq.le] ]
    exact (hasDerivAt_pow k q).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hq) fun y hy ↦ by simp [posPartPow, hy.le])
private lemma contDiff_posPartPow : ∀ n : ℕ, ContDiff ℝ n (posPartPow (n + 1))
  | 0 => contDiff_zero.mpr continuous_posPartPow_one
  | n + 1 => by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun q ↦ (hasDerivAt_posPartPow (by omega) q).differentiableAt, by simp, ?_⟩
    rw [show deriv (posPartPow (n + 2)) = fun q ↦ ((n + 2 : ℕ) : ℝ) * posPartPow (n + 1) q from
      funext fun q ↦ by simpa [Nat.add_sub_cancel] using
        (hasDerivAt_posPartPow (k := n + 2) (by omega) q).deriv]
    exact contDiff_const.mul (contDiff_posPartPow n)

/-- Asymmetric piecewise-quartic double-well potential:
$V(\beta, \gamma, q) = -q^2/2 + \beta q^4/4$ ($q \ge 0$) or $-q^2/2 + \gamma q^4/4$ ($q < 0$). -/
noncomputable def asymmDuffingPotential (β γ q : ℝ) : ℝ :=
  if 0 ≤ q then -q ^ 2 / 2 + β * q ^ 4 / 4 else -q ^ 2 / 2 + γ * q ^ 4 / 4
/-- Definitional equality for `asymmDuffingPotential`. -/
lemma asymmDuffingPotential_def (β γ : ℝ) : asymmDuffingPotential β γ = fun q ↦
    if 0 ≤ q then -q ^ 2 / 2 + β * q ^ 4 / 4 else -q ^ 2 / 2 + γ * q ^ 4 / 4 := rfl
/-- Pointwise evaluation of `asymmDuffingPotential`. -/
@[simp, grind =] lemma asymmDuffingPotential_apply (β γ q : ℝ) : asymmDuffingPotential β γ q =
    if 0 ≤ q then -q ^ 2 / 2 + β * q ^ 4 / 4 else -q ^ 2 / 2 + γ * q ^ 4 / 4 := rfl
private lemma asymmDuffingPotential_eq_posPart (β γ q : ℝ) : asymmDuffingPotential β γ q =
    -q ^ 2 / 2 + γ * q ^ 4 / 4 + ((β - γ) / 4) * posPartPow 4 q := by
  simp only [asymmDuffingPotential_apply, posPartPow]; split_ifs <;> ring
/-- Evaluation of `asymmDuffingPotential` for $q \ge 0$. -/
lemma asymmDuffingPotential_of_nonneg (β γ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    asymmDuffingPotential β γ q = -q ^ 2 / 2 + β * q ^ 4 / 4 := by simp [hq]
/-- Evaluation of `asymmDuffingPotential` for $q \le 0$. -/
lemma asymmDuffingPotential_of_nonpos (β γ : ℝ) {q : ℝ} (hq : q ≤ 0) :
    asymmDuffingPotential β γ q = -q ^ 2 / 2 + γ * q ^ 4 / 4 := by
  rcases eq_or_lt_of_le hq with rfl | hlt <;> [simp; simp [hlt.not_ge] ]
/-- Exact first derivative of `asymmDuffingPotential β γ` at every $q \in \mathbb{R}$. -/
theorem hasDerivAt_asymmDuffingPotential (β γ q : ℝ) : HasDerivAt (asymmDuffingPotential β γ)
    (if 0 ≤ q then -q + β * q ^ 3 else -q + γ * q ^ 3) q := by
  rw [show asymmDuffingPotential β γ = fun y ↦ -y ^ 2 / 2 + γ * y ^ 4 / 4 +
      ((β - γ) / 4) * posPartPow 4 y from funext (asymmDuffingPotential_eq_posPart β γ)]
  refine (((((hasDerivAt_pow 2 q).neg).div_const 2).add
    (((hasDerivAt_pow 4 q).const_mul γ).div_const 4)).add
    ((hasDerivAt_posPartPow (k := 4) (by omega) q).const_mul ((β - γ) / 4))).congr_deriv ?_
  simp only [posPartPow, Nat.cast_ofNat]; split_ifs <;> ring
/-- Exact first derivative of `asymmDuffingPotential β γ` for $q \ge 0$. -/
lemma hasDerivAt_asymmDuffingPotential_nonneg (β γ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (asymmDuffingPotential β γ) (-q + β * q ^ 3) q := by
  simpa [hq] using hasDerivAt_asymmDuffingPotential β γ q
/-- Exact first derivative of `asymmDuffingPotential β γ` for $q \le 0$. -/
lemma hasDerivAt_asymmDuffingPotential_nonpos (β γ : ℝ) {q : ℝ} (hq : q ≤ 0) :
    HasDerivAt (asymmDuffingPotential β γ) (-q + γ * q ^ 3) q := by
  have h := hasDerivAt_asymmDuffingPotential β γ q
  rcases eq_or_lt_of_le hq with rfl | hlt <;> [simpa using h; simpa [hlt.not_ge] using h]
/-- Exact second derivative of `asymmDuffingPotential β γ` at every $q \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_asymmDuffingPotential (β γ q : ℝ) :
    HasDerivAt (deriv (asymmDuffingPotential β γ))
      (if 0 ≤ q then -1 + 3 * β * q ^ 2 else -1 + 3 * γ * q ^ 2) q := by
  rw [show deriv (asymmDuffingPotential β γ) = fun y : ℝ ↦
      -y + γ * y ^ 3 + (β - γ) * posPartPow 3 y from funext fun y ↦ by
    rw [(hasDerivAt_asymmDuffingPotential β γ y).deriv]; simp only [posPartPow]; split_ifs <;> ring]
  refine ((((hasDerivAt_id q).neg).add ((hasDerivAt_pow 3 q).const_mul γ)).add
    ((hasDerivAt_posPartPow (k := 3) (by omega) q).const_mul (β - γ))).congr_deriv ?_
  simp only [posPartPow, Nat.cast_ofNat]; split_ifs <;> ring
/-- Exact second derivative of `asymmDuffingPotential β γ` for $q \ge 0$. -/
lemma hasDerivAt_deriv_asymmDuffingPotential_nonneg (β γ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (deriv (asymmDuffingPotential β γ)) (-1 + 3 * β * q ^ 2) q := by
  simpa [hq] using hasDerivAt_deriv_asymmDuffingPotential β γ q
/-- Exact second derivative of `asymmDuffingPotential β γ` for $q \le 0$. -/
lemma hasDerivAt_deriv_asymmDuffingPotential_nonpos (β γ : ℝ) {q : ℝ} (hq : q ≤ 0) :
    HasDerivAt (deriv (asymmDuffingPotential β γ)) (-1 + 3 * γ * q ^ 2) q := by
  have h := hasDerivAt_deriv_asymmDuffingPotential β γ q
  rcases eq_or_lt_of_le hq with rfl | hlt <;> [simpa using h; simpa [hlt.not_ge] using h]
/-- `asymmDuffingPotential β γ` is $C^3$ on all of $\mathbb{R}$. -/
theorem contDiff_asymmDuffingPotential (β γ : ℝ) : ContDiff ℝ 3 (asymmDuffingPotential β γ) := by
  rw [show asymmDuffingPotential β γ = fun y ↦ -y ^ 2 / 2 + γ * y ^ 4 / 4 +
      ((β - γ) / 4) * posPartPow 4 y from funext (asymmDuffingPotential_eq_posPart β γ)]
  exact (((((contDiff_id.pow 2).neg).div_const 2).add
    ((contDiff_const.mul (contDiff_id.pow 4)).div_const 4)).of_le le_top).add
    (contDiff_const.mul (contDiff_posPartPow 3))
/-- `asymmDuffingPotential β γ` is $C^2$ at $q = 0$. -/
theorem contDiffAt_asymmDuffingPotential_zero (β γ : ℝ) :
    ContDiffAt ℝ 2 (asymmDuffingPotential β γ) 0 :=
  ((contDiff_asymmDuffingPotential β γ).of_le (by norm_num)).contDiffAt

end AsymmetricPotential

/-! ### Asymmetric time-dependent double-well Hamiltonian system (`d = 1`) -/

section AsymmetricDuffingSystem

/-- Time-dependent asymmetric double-well perturbed Hamiltonian system with $d = 1$ slow variable
$z = (\tau)$, $H(p, q, z) = p^2 / 2 + V(e^{-\tau}, e^{-2\tau}, q)$, $\dot\tau = \varepsilon$. -/
noncomputable def asymmDuffingSystem : PerturbedHamSystem 1 where
  H := fun x ↦ x.1 ^ 2 / 2 +
    asymmDuffingPotential (Real.exp (-x.2.2.ofLp 0)) (Real.exp (-2 * x.2.2.ofLp 0)) x.2.1
  fp := fun _ _ ↦ 0; fq := fun _ _ ↦ 0; fz := fun _ _ ↦ WithLp.toLp 2 ![1]
  saddleP := fun _ ↦ 0; saddleQ := fun _ ↦ 0
/-- Definitional equality for `asymmDuffingSystem`. -/
lemma asymmDuffingSystem_def : asymmDuffingSystem =
    { H := fun x ↦ x.1 ^ 2 / 2 + asymmDuffingPotential
        (Real.exp (-x.2.2.ofLp 0)) (Real.exp (-2 * x.2.2.ofLp 0)) x.2.1
      fp := fun _ _ ↦ 0, fq := fun _ _ ↦ 0, fz := fun _ _ ↦ WithLp.toLp 2 ![1]
      saddleP := fun _ ↦ 0, saddleQ := fun _ ↦ 0 } := rfl
/-- Hamiltonian evaluation of `asymmDuffingSystem`. -/
@[simp, grind =] lemma asymmDuffingSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.H x = x.1 ^ 2 / 2 + asymmDuffingPotential
      (Real.exp (-x.2.2.ofLp 0)) (Real.exp (-2 * x.2.2.ofLp 0)) x.2.1 := rfl
/-- Fast momentum perturbation of `asymmDuffingSystem`. -/
@[simp, grind =] lemma asymmDuffingSystem_fp (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    asymmDuffingSystem.fp x ε = 0 := rfl
/-- Fast position perturbation of `asymmDuffingSystem`. -/
@[simp, grind =] lemma asymmDuffingSystem_fq (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    asymmDuffingSystem.fq x ε = 0 := rfl
/-- Slow perturbation of `asymmDuffingSystem`. -/
@[simp, grind =] lemma asymmDuffingSystem_fz (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    asymmDuffingSystem.fz x ε = WithLp.toLp 2 ![1] := rfl
/-- Saddle momentum coordinate of `asymmDuffingSystem`. -/
@[simp, grind =] lemma asymmDuffingSystem_saddleP (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.saddleP z = 0 := rfl
/-- Saddle position coordinate of `asymmDuffingSystem`. -/
@[simp, grind =] lemma asymmDuffingSystem_saddleQ (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.saddleQ z = 0 := rfl
private lemma asymmDuffingSystem_H_eq (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.H x = x.1 ^ 2 / 2 - x.2.1 ^ 2 / 2 +
      (Real.exp (-2 * x.2.2.ofLp 0) / 4) * x.2.1 ^ 4 +
      ((Real.exp (-x.2.2.ofLp 0) - Real.exp (-2 * x.2.2.ofLp 0)) / 4) * posPartPow 4 x.2.1 := by
  rw [asymmDuffingSystem_H, asymmDuffingPotential_eq_posPart]; ring
private lemma contDiff_asymmDuffingSystem_H : ContDiff ℝ 2 asymmDuffingSystem.H := by
  rw [show asymmDuffingSystem.H = fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      x.1 ^ 2 / 2 - x.2.1 ^ 2 / 2 + (Real.exp (-2 * x.2.2.ofLp 0) / 4) * x.2.1 ^ 4 +
        ((Real.exp (-x.2.2.ofLp 0) - Real.exp (-2 * x.2.2.ofLp 0)) / 4) * posPartPow 4 x.2.1 from
    funext asymmDuffingSystem_H_eq]
  have hq : ContDiff ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hz0 : ContDiff ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.2.ofLp 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.of_le le_top).comp
      (contDiff_snd.comp contDiff_snd)
  exact ((((contDiff_fst.pow 2).div_const 2).sub ((hq.pow 2).div_const 2)).add
    ((((((contDiff_const (c := (-2 : ℝ))).mul hz0).exp).div_const 4).mul (hq.pow 4)))).add
    ((((hz0.neg.exp.sub ((contDiff_const (c := (-2 : ℝ))).mul hz0).exp).div_const 4).mul
      (((contDiff_posPartPow 3).of_le (by norm_num)).comp hq)))
private lemma hasFDerivAt_asymmDuffingSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt asymmDuffingSystem.H (x.1 • projP 1 +
        ((-x.2.1 + Real.exp (-2 * x.2.2.ofLp 0) * x.2.1 ^ 3 +
          (Real.exp (-x.2.2.ofLp 0) - Real.exp (-2 * x.2.2.ofLp 0)) * posPartPow 3 x.2.1) •
            projQ 1) +
        ((-2 * (Real.exp (-2 * x.2.2.ofLp 0) / 4) * x.2.1 ^ 4 +
          ((-Real.exp (-x.2.2.ofLp 0) + 2 * Real.exp (-2 * x.2.2.ofLp 0)) / 4) *
            posPartPow 4 x.2.1) • projZ (0 : Fin 1))) x := by
  have hβ := (Real.hasDerivAt_exp (-x.2.2.ofLp 0)).comp_hasFDerivAt x (hasFDerivAt_projZ 0 x).neg
  have hγ := (Real.hasDerivAt_exp (-2 * x.2.2.ofLp 0)).comp_hasFDerivAt x
    ((hasFDerivAt_projZ 0 x).const_mul (-2))
  have hpos := (hasDerivAt_posPartPow (k := 4) (by omega) x.2.1).comp_hasFDerivAt x
    (hasFDerivAt_projQ x)
  refine ((((((hasFDerivAt_div_const ((hasFDerivAt_projP x).pow 2) 2).sub
    (hasFDerivAt_div_const ((hasFDerivAt_projQ x).pow 2) 2)).add
    ((hasFDerivAt_div_const hγ 4).mul ((hasFDerivAt_projQ x).pow 4))).add
    ((hasFDerivAt_div_const (hβ.sub hγ) 4).mul hpos))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ asymmDuffingSystem_H_eq y)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
private lemma partialP_asymmDuffingSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    partialP asymmDuffingSystem.H x = x.1 := by
  rw [partialP_eq_of_hasFDerivAt (hasFDerivAt_asymmDuffingSystem_H x)]; simp
private lemma partialQ_asymmDuffingSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    partialQ asymmDuffingSystem.H x = -x.2.1 + Real.exp (-2 * x.2.2.ofLp 0) * x.2.1 ^ 3 +
      (Real.exp (-x.2.2.ofLp 0) - Real.exp (-2 * x.2.2.ofLp 0)) * posPartPow 3 x.2.1 := by
  rw [partialQ_eq_of_hasFDerivAt (hasFDerivAt_asymmDuffingSystem_H x)]; simp
private lemma partialQ_asymmDuffingSystem_H_ite (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    partialQ asymmDuffingSystem.H x =
      if 0 ≤ x.2.1 then -x.2.1 + Real.exp (-x.2.2.ofLp 0) * x.2.1 ^ 3
      else -x.2.1 + Real.exp (-2 * x.2.2.ofLp 0) * x.2.1 ^ 3 := by
  rw [partialQ_asymmDuffingSystem_H]; simp only [posPartPow]; split_ifs <;> ring
private lemma hasFDerivAt_partialQ_asymmDuffingSystem_H
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (partialQ asymmDuffingSystem.H)
      ((-1 + 3 * Real.exp (-2 * x.2.2.ofLp 0) * x.2.1 ^ 2 +
          3 * (Real.exp (-x.2.2.ofLp 0) - Real.exp (-2 * x.2.2.ofLp 0)) * posPartPow 2 x.2.1) •
            projQ 1 +
        ((-2 * Real.exp (-2 * x.2.2.ofLp 0) * x.2.1 ^ 3 +
          (-Real.exp (-x.2.2.ofLp 0) + 2 * Real.exp (-2 * x.2.2.ofLp 0)) * posPartPow 3 x.2.1) •
            projZ (0 : Fin 1))) x := by
  have hβ := (Real.hasDerivAt_exp (-x.2.2.ofLp 0)).comp_hasFDerivAt x (hasFDerivAt_projZ 0 x).neg
  have hγ := (Real.hasDerivAt_exp (-2 * x.2.2.ofLp 0)).comp_hasFDerivAt x
    ((hasFDerivAt_projZ 0 x).const_mul (-2))
  have hpos := (hasDerivAt_posPartPow (k := 3) (by omega) x.2.1).comp_hasFDerivAt x
    (hasFDerivAt_projQ x)
  rw [show partialQ asymmDuffingSystem.H = fun y ↦
      -y.2.1 + Real.exp (-2 * y.2.2.ofLp 0) * y.2.1 ^ 3 +
        (Real.exp (-y.2.2.ofLp 0) - Real.exp (-2 * y.2.2.ofLp 0)) * posPartPow 3 y.2.1 from
    funext partialQ_asymmDuffingSystem_H]
  refine ((((hasFDerivAt_projQ x).neg.add (hγ.mul ((hasFDerivAt_projQ x).pow 3))).add
    ((hβ.sub hγ).mul hpos))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)

/-- $(0, 0)$ is a non-degenerate hyperbolic saddle point of `asymmDuffingSystem` for all $z$. -/
theorem asymmDuffingSystem_isSaddleAt (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.IsSaddleAt z ∧
      partialPP asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) = 1 ∧
      partialQQ asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) = -1 ∧
      partialPQ asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) = 0 := by
  have hdp : HasFDerivAt (partialP asymmDuffingSystem.H) (projP 1)
      (asymmDuffingSystem.saddlePt z) := by
    rw [show partialP asymmDuffingSystem.H = fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1 from
      funext partialP_asymmDuffingSystem_H]; exact hasFDerivAt_fst
  have hpp : partialPP asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) = 1 := by
    rw [partialPP_def]; dsimp only; rw [partialP_eq_of_hasFDerivAt hdp]; simp
  have hpq : partialPQ asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) = 0 := by
    rw [partialPQ_def]; dsimp only; rw [partialQ_eq_of_hasFDerivAt hdp]; simp
  have hqq : partialQQ asymmDuffingSystem.H (asymmDuffingSystem.saddlePt z) = -1 := by
    rw [partialQQ_def]; dsimp only
    rw [partialQ_eq_of_hasFDerivAt (hasFDerivAt_partialQ_asymmDuffingSystem_H _)]; simp [posPartPow]
  refine ⟨?_, hpp, hqq, hpq⟩
  rw [PerturbedHamSystem.isSaddleAt_iff]
  refine ⟨contDiff_asymmDuffingSystem_H.contDiffAt, by rw [partialP_asymmDuffingSystem_H]; simp,
    by rw [partialQ_asymmDuffingSystem_H]; simp [posPartPow], by rw [hpp, hqq, hpq]; norm_num⟩
/-- Unperturbed saddle energy of `asymmDuffingSystem` vanishes identically. -/
@[grind =] theorem asymmDuffingSystem_saddleEnergy (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.saddleEnergy z = 0 := by simp [PerturbedHamSystem.saddleEnergy_apply]
/-- Slow perturbation of `asymmDuffingSystem` at the saddle curve equals `![1]`. -/
@[simp, grind =] theorem asymmDuffingSystem_fzSaddle (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.fzSaddle z = WithLp.toLp 2 ![1] := rfl
/-- Explicit right homoclinic orbit ($l_2$, $q > 0$) of `asymmDuffingSystem` at $z$. -/
noncomputable def asymmRightOrbit (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin 1) :=
  let c := Real.sqrt (2 / Real.exp (-z.ofLp 0))
  (-c * Real.sinh t / (Real.cosh t) ^ 2, c / Real.cosh t, z)
/-- Definitional equality for `asymmRightOrbit`. -/
lemma asymmRightOrbit_def (z : EuclideanSpace ℝ (Fin 1)) : asymmRightOrbit z = fun t ↦
    let c := Real.sqrt (2 / Real.exp (-z.ofLp 0))
    (-c * Real.sinh t / (Real.cosh t) ^ 2, c / Real.cosh t, z) := rfl
/-- Pointwise evaluation of `asymmRightOrbit`. -/
@[simp, grind =] lemma asymmRightOrbit_apply (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    asymmRightOrbit z t =
      (-Real.sqrt (2 / Real.exp (-z.ofLp 0)) * Real.sinh t / (Real.cosh t) ^ 2,
        Real.sqrt (2 / Real.exp (-z.ofLp 0)) / Real.cosh t, z) := rfl
/-- Explicit left homoclinic orbit ($l_1$, $q < 0$) of `asymmDuffingSystem` at $z$. -/
noncomputable def asymmLeftOrbit (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin 1) :=
  let c := Real.sqrt (2 / Real.exp (-2 * z.ofLp 0))
  (c * Real.sinh t / (Real.cosh t) ^ 2, -c / Real.cosh t, z)
/-- Definitional equality for `asymmLeftOrbit`. -/
lemma asymmLeftOrbit_def (z : EuclideanSpace ℝ (Fin 1)) : asymmLeftOrbit z = fun t ↦
    let c := Real.sqrt (2 / Real.exp (-2 * z.ofLp 0))
    (c * Real.sinh t / (Real.cosh t) ^ 2, -c / Real.cosh t, z) := rfl
/-- Pointwise evaluation of `asymmLeftOrbit`. -/
@[simp, grind =] lemma asymmLeftOrbit_apply (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    asymmLeftOrbit z t =
      (Real.sqrt (2 / Real.exp (-2 * z.ofLp 0)) * Real.sinh t / (Real.cosh t) ^ 2,
        -Real.sqrt (2 / Real.exp (-2 * z.ofLp 0)) / Real.cosh t, z) := rfl

private lemma hasDerivAt_sech_orbit {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (α c t : ℝ) :
    HasDerivAt (fun s ↦ (-c * α * Real.sinh (α * s) / (Real.cosh (α * s)) ^ 2,
        c / Real.cosh (α * s), z))
      (c * α ^ 2 * ((Real.cosh (α * t))⁻¹ - 2 * ((Real.cosh (α * t))⁻¹) ^ 3),
        -c * α * Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2,
        (0 : EuclideanSpace ℝ (Fin d))) t := by
  have hch : Real.cosh (α * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hlin : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hc : HasDerivAt (fun s ↦ Real.cosh (α * s)) (Real.sinh (α * t) * α) t :=
    (Real.hasDerivAt_cosh (α * t)).comp t hlin
  have hs : HasDerivAt (fun s ↦ Real.sinh (α * s)) (Real.cosh (α * t) * α) t :=
    (Real.hasDerivAt_sinh (α * t)).comp t hlin
  have hc2 : HasDerivAt (fun s ↦ (Real.cosh (α * s)) ^ 2) (Real.sinh (α * t) * α *
      Real.cosh (α * t) + Real.cosh (α * t) * (Real.sinh (α * t) * α)) t :=
    (hc.mul hc).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Pi.mul_apply]; ring)
  have hq : HasDerivAt (fun s ↦ c / Real.cosh (α * s))
      (-c * α * Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2) t :=
    (((hc.inv hch).const_mul c).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [div_eq_mul_inv])).congr_deriv (by ring)
  have hp : HasDerivAt (fun s ↦ -c * α * Real.sinh (α * s) / (Real.cosh (α * s)) ^ 2)
      (c * α ^ 2 * ((Real.cosh (α * t))⁻¹ - 2 * ((Real.cosh (α * t))⁻¹) ^ 3)) t := by
    have hsq : (Real.sinh (α * t)) ^ 2 = (Real.cosh (α * t)) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (α * t)]
    refine ((hs.const_mul (-c * α)).div hc2 (pow_ne_zero 2 hch)).congr_deriv ?_
    field_simp [hch]; rw [hsq]; ring
  refine hp.prodMk (hq.prodMk (hasDerivAt_const t z))
private lemma tendsto_sech_orbit {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α)
    (c : ℝ) :
    Tendsto (fun t ↦ (-c * α * Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2,
        c / Real.cosh (α * t), z)) atTop (𝓝 (0, 0, z)) ∧
      Tendsto (fun t ↦ (-c * α * Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2,
        c / Real.cosh (α * t), z)) atBot (𝓝 (0, 0, z)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (α * t) / 2) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_id (α := ℝ)).const_mul_atTop hα)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)
  have hinv_top : Tendsto (fun t : ℝ ↦ (Real.cosh (α * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t ↦ by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(α * t))]) hexp)
  have hinv_bot : Tendsto (fun t : ℝ ↦ (Real.cosh (α * t))⁻¹) atBot (𝓝 0) :=
    (hinv_top.comp tendsto_neg_atBot_atTop).congr fun t ↦ by
      simp only [Function.comp_apply, mul_neg, Real.cosh_neg]
  have hsh_top : Tendsto (fun t : ℝ ↦ Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun t ↦ ?_) hinv_top
    have hch : 0 < Real.cosh (α * t) := Real.cosh_pos _
    have habs : |Real.sinh (α * t)| ≤ Real.cosh (α * t) := abs_le.mpr
      (abs_le_of_sq_le_sq' (by linarith [Real.cosh_sq_sub_sinh_sq (α * t)]) hch.le)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hch]
    exact (div_le_div_of_nonneg_right habs (sq_nonneg _)).trans_eq (by field_simp [hch.ne'])
  have hsh_bot : Tendsto (fun t : ℝ ↦ Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2) atBot
      (𝓝 0) := by
    have hneg := hsh_top.neg.comp tendsto_neg_atBot_atTop; rw [neg_zero] at hneg
    exact hneg.congr fun t ↦ by
      simp only [Function.comp_apply, mul_neg, Real.sinh_neg, Real.cosh_neg]; ring
  have hp_top : Tendsto (fun t ↦ -c * α * Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2) atTop
      (𝓝 0) := by simpa only [mul_zero] using (hsh_top.const_mul (-c * α)).congr fun t ↦ by ring
  have hp_bot : Tendsto (fun t ↦ -c * α * Real.sinh (α * t) / (Real.cosh (α * t)) ^ 2) atBot
      (𝓝 0) := by simpa only [mul_zero] using (hsh_bot.const_mul (-c * α)).congr fun t ↦ by ring
  have hq_top : Tendsto (fun t ↦ c / Real.cosh (α * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv_top.const_mul c
  have hq_bot : Tendsto (fun t ↦ c / Real.cosh (α * t)) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv_bot.const_mul c
  exact ⟨hp_top.prodMk_nhds (hq_top.prodMk_nhds tendsto_const_nhds),
    hp_bot.prodMk_nhds (hq_bot.prodMk_nhds tendsto_const_nhds)⟩

private lemma asymm_orbit_spec_aux (z : EuclideanSpace ℝ (Fin 1)) (k c : ℝ) (hk : 0 < k)
    (hc_sq : c ^ 2 = 2 / k) (hk_ite : ∀ t : ℝ, (if 0 ≤ c / Real.cosh t then Real.exp (-z.ofLp 0)
        else Real.exp (-2 * z.ofLp 0)) = k) :
    let γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (-c * Real.sinh t / (Real.cosh t) ^ 2, c / Real.cosh t, z)
    asymmDuffingSystem.IsPerturbedTrajectory 0 Set.univ γ ∧
      (∀ t : ℝ, asymmDuffingSystem.relEnergy (γ t) = 0) ∧
      Tendsto γ atTop (𝓝 (0, 0, z)) ∧ Tendsto γ atBot (𝓝 (0, 0, z)) := by
  intro γ; have hkc : k * c ^ 2 = 2 := by rw [hc_sq]; field_simp [hk.ne']
  have hlim : Tendsto γ atTop (𝓝 (0, 0, z)) ∧ Tendsto γ atBot (𝓝 (0, 0, z)) := by
    simpa [γ, one_mul] using tendsto_sech_orbit z one_pos c
  refine ⟨?_, ?_, hlim.1, hlim.2⟩
  · rw [PerturbedHamSystem.isPerturbedTrajectory_iff]
    have hderiv : ∀ t : ℝ, HasDerivAt γ (asymmDuffingSystem.perturbedField 0 (γ t)) t := fun t ↦ by
      have hd : HasDerivAt γ (c * 1 ^ 2 * ((Real.cosh (1 * t))⁻¹ -
            2 * ((Real.cosh (1 * t))⁻¹) ^ 3),
          -c * 1 * Real.sinh (1 * t) / (Real.cosh (1 * t)) ^ 2,
          (0 : EuclideanSpace ℝ (Fin 1))) t :=
        (hasDerivAt_sech_orbit z 1 c t).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp [γ, one_mul])
      refine hd.congr_deriv ?_
      simp only [PerturbedHamSystem.perturbedField_zero, partialP_asymmDuffingSystem_H,
        partialQ_asymmDuffingSystem_H_ite, γ, one_mul]
      ext
      · have hk' := hk_ite t
        rw [show (if 0 ≤ c / Real.cosh t then
            -(c / Real.cosh t) + Real.exp (-z.ofLp 0) * (c / Real.cosh t) ^ 3
          else -(c / Real.cosh t) + Real.exp (-2 * z.ofLp 0) * (c / Real.cosh t) ^ 3) =
            -(c / Real.cosh t) + k * (c / Real.cosh t) ^ 3 by
            split_ifs at hk' ⊢ <;> rw [hk'], ← hkc]
        field_simp [(Real.cosh_pos t).ne']; ring
      · ring
      · rfl
    exact ⟨fun t _ ↦ (hderiv t).hasDerivWithinAt, fun t _ ↦ hderiv t⟩
  · intro t; rw [PerturbedHamSystem.relEnergy_apply]
    simp only [asymmDuffingSystem_H, asymmDuffingSystem_saddleP, asymmDuffingSystem_saddleQ,
      asymmDuffingPotential_apply, γ]
    have hsq : (Real.sinh t) ^ 2 = (Real.cosh t) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hk' := hk_ite t
    rw [show (if 0 ≤ c / Real.cosh t then
          -(c / Real.cosh t) ^ 2 / 2 + Real.exp (-z.ofLp 0) * (c / Real.cosh t) ^ 4 / 4
        else -(c / Real.cosh t) ^ 2 / 2 + Real.exp (-2 * z.ofLp 0) * (c / Real.cosh t) ^ 4 / 4) =
          -(c / Real.cosh t) ^ 2 / 2 + k * (c / Real.cosh t) ^ 4 / 4 by
        split_ifs at hk' ⊢ <;> rw [hk'],
      show (if (0 : ℝ) ≤ 0 then -0 ^ 2 / 2 + Real.exp (-z.ofLp 0) * 0 ^ 4 / 4
        else -0 ^ 2 / 2 + Real.exp (-2 * z.ofLp 0) * 0 ^ 4 / 4) = 0 by split_ifs <;> ring]
    field_simp [(Real.cosh_pos t).ne']; rw [hsq]; ring_nf
    rw [show c ^ 4 * k = c ^ 2 * (k * c ^ 2) by ring, hkc]; ring

/-- `asymmRightOrbit z` is an exact unperturbed homoclinic orbit of `asymmDuffingSystem`. -/
theorem asymmRightOrbit_spec (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.IsPerturbedTrajectory 0 Set.univ (asymmRightOrbit z) ∧
      (∀ t : ℝ, asymmDuffingSystem.relEnergy (asymmRightOrbit z t) = 0) ∧
      Tendsto (asymmRightOrbit z) atTop (𝓝 (0, 0, z)) ∧
      Tendsto (asymmRightOrbit z) atBot (𝓝 (0, 0, z)) := by
  refine asymm_orbit_spec_aux z (Real.exp (-z.ofLp 0)) (Real.sqrt (2 / Real.exp (-z.ofLp 0)))
    (Real.exp_pos _) (Real.sq_sqrt (by positivity)) fun t ↦ ?_
  have hpos : 0 ≤ Real.sqrt (2 / Real.exp (-z.ofLp 0)) / Real.cosh t :=
    div_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos t).le
  split_ifs with hq <;> [rfl; exact False.elim (hq hpos)]
/-- `asymmLeftOrbit z` is an exact unperturbed homoclinic orbit of `asymmDuffingSystem`. -/
theorem asymmLeftOrbit_spec (z : EuclideanSpace ℝ (Fin 1)) :
    asymmDuffingSystem.IsPerturbedTrajectory 0 Set.univ (asymmLeftOrbit z) ∧
      (∀ t : ℝ, asymmDuffingSystem.relEnergy (asymmLeftOrbit z t) = 0) ∧
      Tendsto (asymmLeftOrbit z) atTop (𝓝 (0, 0, z)) ∧
      Tendsto (asymmLeftOrbit z) atBot (𝓝 (0, 0, z)) := by
  have heq : asymmLeftOrbit z = fun t ↦
      (-(-Real.sqrt (2 / Real.exp (-2 * z.ofLp 0))) * Real.sinh t / (Real.cosh t) ^ 2,
        -Real.sqrt (2 / Real.exp (-2 * z.ofLp 0)) / Real.cosh t, z) := by
    ext t <;> simp [asymmLeftOrbit_apply]
  rw [heq]; refine asymm_orbit_spec_aux z (Real.exp (-2 * z.ofLp 0))
    (-Real.sqrt (2 / Real.exp (-2 * z.ofLp 0))) (Real.exp_pos _)
    (by rw [neg_sq, Real.sq_sqrt (by positivity)]) fun t ↦ ?_
  have hneg : -Real.sqrt (2 / Real.exp (-2 * z.ofLp 0)) / Real.cosh t < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.cosh_pos t)
  split_ifs with hq <;> [exact False.elim (hneg.not_ge hq); rfl]

/-! ### Exact loop areas and positive rates $\Theta_1, \Theta_2, \Theta_3$ -/

/-- Exact closed-form evaluation of the Duffing separatrix loop area integral:
$2 \int_0^{\sqrt{2/\beta}} q \sqrt{1 - \beta q^2 / 2}\, dq = 4 / (3\beta)$. -/
theorem duffing_separatrix_area_integral {β : ℝ} (hβ : 0 < β) :
    2 * ∫ q in (0 : ℝ)..(Real.sqrt (2 / β)), q * Real.sqrt (1 - β * q ^ 2 / 2) = 4 / (3 * β) := by
  let u : ℝ → ℝ := fun q ↦ 1 - β * q ^ 2 / 2
  have hu : ∀ q ∈ [[(0 : ℝ), Real.sqrt (2 / β)]], HasDerivAt u (-β * q) q := fun q _ ↦ by
    convert (hasDerivAt_const q (1 : ℝ)).sub (((hasDerivAt_pow 2 q).const_mul β).div_const 2)
      using 1; ring
  have hcomp := intervalIntegral.integral_comp_mul_deriv hu
    ((continuous_const.mul continuous_id).continuousOn) Real.continuous_sqrt
  rw [show u 0 = 1 by simp [u], show u (Real.sqrt (2 / β)) = 0 by
      simp only [u, Real.sq_sqrt (by positivity : 0 ≤ 2 / β)]; field_simp [hβ.ne']; ring,
    intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1),
    show ∫ s in (0 : ℝ)..1, Real.sqrt s = 2 / 3 by
      rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) fun s _ ↦ Real.sqrt_eq_rpow s,
        integral_rpow (Or.inl (by norm_num))]; norm_num] at hcomp
  rw [show (∫ q in (0 : ℝ)..(Real.sqrt (2 / β)), q * Real.sqrt (1 - β * q ^ 2 / 2)) =
      (-1 / β) * ∫ q in (0 : ℝ)..(Real.sqrt (2 / β)), (Real.sqrt ∘ u) q * (-β * q) by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun q _ ↦ ?_
    simp only [Function.comp_apply, u]; field_simp [hβ.ne'], hcomp]
  field_simp [hβ.ne']; norm_num

/-- Area $S_1(\tau) = \frac{4}{3} e^{2\tau}$ enclosed by the left separatrix loop $l_1$. -/
noncomputable def asymmArea₁ (τ : ℝ) : ℝ := 4 / 3 * Real.exp (2 * τ)
/-- Definitional equality for `asymmArea₁`. -/
lemma asymmArea₁_def : asymmArea₁ = fun τ ↦ 4 / 3 * Real.exp (2 * τ) := rfl
/-- Pointwise evaluation of `asymmArea₁`. -/
@[simp, grind =] lemma asymmArea₁_apply (τ : ℝ) : asymmArea₁ τ = 4 / 3 * Real.exp (2 * τ) := rfl
/-- Area $S_2(\tau) = \frac{4}{3} e^{\tau}$ enclosed by the right separatrix loop $l_2$. -/
noncomputable def asymmArea₂ (τ : ℝ) : ℝ := 4 / 3 * Real.exp τ
/-- Definitional equality for `asymmArea₂`. -/
lemma asymmArea₂_def : asymmArea₂ = fun τ ↦ 4 / 3 * Real.exp τ := rfl
/-- Pointwise evaluation of `asymmArea₂`. -/
@[simp, grind =] lemma asymmArea₂_apply (τ : ℝ) : asymmArea₂ τ = 4 / 3 * Real.exp τ := rfl
/-- Total area $S_3(\tau) = S_1(\tau) + S_2(\tau)$ enclosed by the figure-eight separatrix. -/
noncomputable def asymmArea₃ (τ : ℝ) : ℝ := asymmArea₁ τ + asymmArea₂ τ
/-- Definitional equality for `asymmArea₃`. -/
lemma asymmArea₃_def : asymmArea₃ = fun τ ↦ asymmArea₁ τ + asymmArea₂ τ := rfl
/-- Pointwise evaluation of `asymmArea₃`. -/
@[simp, grind =] lemma asymmArea₃_apply (τ : ℝ) : asymmArea₃ τ = asymmArea₁ τ + asymmArea₂ τ := rfl

/-- Exact area integral representation of `asymmArea₂ τ` in terms of `asymmDuffingPotential`. -/
theorem asymmArea₂_eq_integral (τ : ℝ) :
    asymmArea₂ τ = 2 * ∫ q in (0 : ℝ)..(Real.sqrt (2 / Real.exp (-τ))),
      Real.sqrt (-2 * asymmDuffingPotential (Real.exp (-τ)) (Real.exp (-2 * τ)) q) := by
  set β : ℝ := Real.exp (-τ)
  rw [show (∫ q in (0 : ℝ)..(Real.sqrt (2 / β)),
      Real.sqrt (-2 * asymmDuffingPotential β (Real.exp (-2 * τ)) q)) =
      ∫ q in (0 : ℝ)..(Real.sqrt (2 / β)), q * Real.sqrt (1 - β * q ^ 2 / 2) by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hq
    rw [asymmDuffingPotential_of_nonneg _ _ hq.1,
      show -2 * (-q ^ 2 / 2 + β * q ^ 4 / 4) = q ^ 2 * (1 - β * q ^ 2 / 2) by ring,
      Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.1],
    duffing_separatrix_area_integral (Real.exp_pos _), asymmArea₂_apply, Real.exp_neg]
  field_simp [(Real.exp_pos τ).ne']

/-- Exact area integral representation of `asymmArea₁ τ` in terms of `asymmDuffingPotential`. -/
theorem asymmArea₁_eq_integral (τ : ℝ) :
    asymmArea₁ τ = 2 * ∫ q in (-Real.sqrt (2 / Real.exp (-2 * τ)))..(0 : ℝ),
      Real.sqrt (-2 * asymmDuffingPotential (Real.exp (-τ)) (Real.exp (-2 * τ)) q) := by
  set γ : ℝ := Real.exp (-2 * τ)
  have hneg : (∫ q in (-Real.sqrt (2 / γ))..(0 : ℝ),
      Real.sqrt (-2 * asymmDuffingPotential (Real.exp (-τ)) γ q)) =
      ∫ q in (0 : ℝ)..(Real.sqrt (2 / γ)), q * Real.sqrt (1 - γ * q ^ 2 / 2) := by
    have hsym := (intervalIntegral.integral_comp_neg
      (fun q ↦ Real.sqrt (-2 * asymmDuffingPotential (Real.exp (-τ)) γ q))
      (a := (0 : ℝ)) (b := Real.sqrt (2 / γ))).symm
    simp only [neg_zero] at hsym; rw [hsym]
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
      intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ ?_
    rw [asymmDuffingPotential_of_nonpos _ _ (by linarith [hq.1]),
      show -2 * (-(-q) ^ 2 / 2 + γ * (-q) ^ 4 / 4) = q ^ 2 * (1 - γ * q ^ 2 / 2) by ring,
      Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.1.le]
  rw [hneg, duffing_separatrix_area_integral (Real.exp_pos _), asymmArea₁_apply,
    show -2 * τ = -(2 * τ) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos (2 * τ)).ne']

/-- Exact derivative $\Theta_1(\tau) = \frac{d S_1}{d\tau} = \frac{8}{3} e^{2\tau}$. -/
theorem hasDerivAt_asymmArea₁ (τ : ℝ) : HasDerivAt asymmArea₁ (8 / 3 * Real.exp (2 * τ)) τ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by simpa using (hasDerivAt_id τ).const_mul 2
  exact (((Real.hasDerivAt_exp (2 * τ)).comp τ hlin).const_mul (4 / 3 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp) |>.congr_deriv (by ring)
/-- Exact derivative $\Theta_2(\tau) = \frac{d S_2}{d\tau} = \frac{4}{3} e^{\tau}$. -/
theorem hasDerivAt_asymmArea₂ (τ : ℝ) : HasDerivAt asymmArea₂ (4 / 3 * Real.exp τ) τ :=
  ((Real.hasDerivAt_exp τ).const_mul (4 / 3 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp)
/-- Exact derivative $\Theta_3(\tau) = \frac{d S_3}{d\tau} = \frac{8}{3} e^{2\tau} +
\frac{4}{3} e^{\tau}$. -/
theorem hasDerivAt_asymmArea₃ (τ : ℝ) :
    HasDerivAt asymmArea₃ (8 / 3 * Real.exp (2 * τ) + 4 / 3 * Real.exp τ) τ := by
  rw [asymmArea₃_def]; exact (hasDerivAt_asymmArea₁ τ).add (hasDerivAt_asymmArea₂ τ)
/-- Positivity of $\Theta_1(\tau), \Theta_2(\tau), \Theta_3(\tau) > 0$ for all $\tau$,
together with $\Theta_1(0) = 8/3$, $\Theta_2(0) = 4/3$, and $\Theta_3(0) = 4$. -/
theorem asymmArea_rates (τ : ℝ) :
    0 < deriv asymmArea₁ τ ∧ 0 < deriv asymmArea₂ τ ∧ 0 < deriv asymmArea₃ τ ∧
      deriv asymmArea₁ 0 = 8 / 3 ∧ deriv asymmArea₂ 0 = 4 / 3 ∧ deriv asymmArea₃ 0 = 4 := by
  rw [(hasDerivAt_asymmArea₁ τ).deriv, (hasDerivAt_asymmArea₂ τ).deriv,
    (hasDerivAt_asymmArea₃ τ).deriv, (hasDerivAt_asymmArea₁ 0).deriv,
    (hasDerivAt_asymmArea₂ 0).deriv, (hasDerivAt_asymmArea₃ 0).deriv]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩ <;> norm_num

end AsymmetricDuffingSystem

/-! ### Exact period scaling and positivity of $b_0$ -/

section PeriodAsymptotic

/-- Symmetric single-loop period integral for $V(q) = -\frac{q^2}{2} + \frac{\beta q^4}{4}$ at
energy $h \in (-1/(4\beta), 0)$. -/
noncomputable def duffingLoopPeriod (β h : ℝ) : ℝ :=
  2 * ∫ q in
    (Real.sqrt (1 - Real.sqrt (1 + 4 * β * h)) / Real.sqrt β)..
    (Real.sqrt (1 + Real.sqrt (1 + 4 * β * h)) / Real.sqrt β),
    (Real.sqrt (2 * (h + q ^ 2 / 2 - β * q ^ 4 / 4)))⁻¹
/-- Definitional equality for `duffingLoopPeriod`. -/
lemma duffingLoopPeriod_def : duffingLoopPeriod = fun β h ↦
    2 * ∫ q in (Real.sqrt (1 - Real.sqrt (1 + 4 * β * h)) / Real.sqrt β)..
      (Real.sqrt (1 + Real.sqrt (1 + 4 * β * h)) / Real.sqrt β),
      (Real.sqrt (2 * (h + q ^ 2 / 2 - β * q ^ 4 / 4)))⁻¹ := rfl
/-- Pointwise evaluation of `duffingLoopPeriod`. -/
@[simp, grind =] lemma duffingLoopPeriod_apply (β h : ℝ) : duffingLoopPeriod β h =
    2 * ∫ q in (Real.sqrt (1 - Real.sqrt (1 + 4 * β * h)) / Real.sqrt β)..
      (Real.sqrt (1 + Real.sqrt (1 + 4 * β * h)) / Real.sqrt β),
      (Real.sqrt (2 * (h + q ^ 2 / 2 - β * q ^ 4 / 4)))⁻¹ := rfl

/-- Exact scaling invariance $T(\beta, h) = T(1, \beta h)$ via $u = \sqrt{\beta} q$
for $\beta > 0$. -/
theorem duffingLoopPeriod_scaling {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    duffingLoopPeriod β h = duffingLoopPeriod 1 (β * h) := by
  rw [duffingLoopPeriod_apply, duffingLoopPeriod_apply]
  set s : ℝ := Real.sqrt β; have hs : 0 < s := Real.sqrt_pos.mpr hβ
  have hint_eq :
      (∫ q in (Real.sqrt (1 - Real.sqrt (1 + 4 * β * h)) / s)..
          (Real.sqrt (1 + Real.sqrt (1 + 4 * β * h)) / s),
          (Real.sqrt (2 * (h + q ^ 2 / 2 - β * q ^ 4 / 4)))⁻¹) =
        s * ∫ q in (Real.sqrt (1 - Real.sqrt (1 + 4 * β * h)) / s)..
          (Real.sqrt (1 + Real.sqrt (1 + 4 * β * h)) / s),
          (Real.sqrt (2 * (β * h + (s * q) ^ 2 / 2 - (s * q) ^ 4 / 4)))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun q _ ↦ ?_
    rw [show 2 * (β * h + (s * q) ^ 2 / 2 - (s * q) ^ 4 / 4) =
        s ^ 2 * (2 * (h + q ^ 2 / 2 - β * q ^ 4 / 4)) by rw [← Real.sq_sqrt hβ.le]; ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, mul_inv]; field_simp [hs.ne']
  rw [hint_eq, intervalIntegral.integral_comp_mul_left
    (fun u ↦ (Real.sqrt (2 * (β * h + u ^ 2 / 2 - u ^ 4 / 4)))⁻¹) hs.ne',
    show s * (Real.sqrt (1 - Real.sqrt (1 + 4 * β * h)) / s) =
      Real.sqrt (1 - Real.sqrt (1 + 4 * 1 * (β * h))) / Real.sqrt 1 by
      field_simp [hs.ne']; simp [Real.sqrt_one],
    show s * (Real.sqrt (1 + Real.sqrt (1 + 4 * β * h)) / s) =
      Real.sqrt (1 + Real.sqrt (1 + 4 * 1 * (β * h))) / Real.sqrt 1 by
      field_simp [hs.ne']; simp [Real.sqrt_one],
    smul_eq_mul, ← mul_assoc s s⁻¹ _, mul_inv_cancel₀ hs.ne', one_mul]
  simp only [one_mul]

private lemma duffing_delta_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    0 < Real.sqrt (1 - 4 * r) ∧ Real.sqrt (1 - 4 * r) < 1 ∧
      (Real.sqrt (1 - 4 * r)) ^ 2 = 1 - 4 * r := by
  have h14 : 0 < 1 - 4 * r := by linarith
  exact ⟨Real.sqrt_pos.mpr h14, (Real.sqrt_lt_sqrt h14.le (by linarith)).trans_eq Real.sqrt_one,
    Real.sq_sqrt h14.le⟩
private noncomputable def duffingS (r θ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * r)) * (Real.cos θ) ^ 2 +
    (1 + Real.sqrt (1 - 4 * r)) * (Real.sin θ) ^ 2
@[fun_prop]
private lemma continuous_duffingS (r : ℝ) : Continuous (duffingS r) := by unfold duffingS; fun_prop
private lemma duffingS_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) (θ : ℝ) :
    0 < duffingS r θ := by
  obtain ⟨_, hδ1, _⟩ := duffing_delta_bounds hr0 hr1
  have hcs := Real.cos_sq_add_sin_sq θ; unfold duffingS; nlinarith [sq_nonneg (Real.sin θ)]
private lemma hasDerivAt_duffingS (r θ : ℝ) :
    HasDerivAt (duffingS r) (2 * ((1 + Real.sqrt (1 - 4 * r)) - (1 - Real.sqrt (1 - 4 * r))) *
      Real.sin θ * Real.cos θ) θ := by
  have h := (((Real.hasDerivAt_cos θ).pow 2).const_mul (1 - Real.sqrt (1 - 4 * r))).add
    (((Real.hasDerivAt_sin θ).pow 2).const_mul (1 + Real.sqrt (1 - 4 * r)))
  refine h.congr_deriv ?_; rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring

private lemma integral_cos_div_sqrt_add_sin_sq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / Real.sqrt (a + c * (Real.sin θ) ^ 2) =
      (Real.sqrt c)⁻¹ * Real.log ((Real.sqrt c + Real.sqrt (a + c)) / Real.sqrt a) := by
  let g : ℝ → ℝ := fun θ ↦ Real.cos θ / Real.sqrt (a + c * (Real.sin θ) ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := (Continuous.continuousOn
    Real.continuous_cos).div (Continuous.continuousOn (Continuous.sqrt (by fun_prop))) fun θ _ ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hF_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ ↦ (Real.sqrt c)⁻¹ *
        Real.log (Real.sqrt c * Real.sin θ + Real.sqrt (a + c * (Real.sin θ) ^ 2))) (g θ) θ := by
    intro θ hθ; rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hθ
    have hsin := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have hD_pos : 0 < Real.sqrt (a + c * (Real.sin θ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have harg : 0 < Real.sqrt c * Real.sin θ + Real.sqrt (a + c * (Real.sin θ) ^ 2) := by positivity
    have h2 : HasDerivAt (fun t ↦ a + c * (Real.sin t) ^ 2)
        (2 * c * Real.sin θ * Real.cos θ) θ := by
      convert (((Real.hasDerivAt_sin θ).pow 2).const_mul c).const_add a using 1; ring
    have hD : HasDerivAt (fun t ↦ Real.sqrt (a + c * (Real.sin t) ^ 2))
        (c * Real.sin θ * Real.cos θ / Real.sqrt (a + c * (Real.sin θ) ^ 2)) θ := by
      convert h2.sqrt (by positivity) using 1; ring
    refine ((((Real.hasDerivAt_sin θ).const_mul (Real.sqrt c)).add hD).log
      harg.ne').const_mul (Real.sqrt c)⁻¹ |>.congr_deriv ?_
    dsimp only [Pi.add_apply, g]; field_simp [(Real.sqrt_pos.mpr hc).ne', hD_pos.ne', harg.ne']
    ring_nf; rw [Real.sq_sqrt hc.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hg_cont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le)]
  simp only [Real.sin_pi_div_two, Real.sin_zero, mul_one, mul_zero, zero_add, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [← mul_sub, ← Real.log_div (by positivity) (Real.sqrt_pos.mpr ha).ne']

/-- Smooth trigonometric reparameterization of `duffingLoopPeriod 1 (-r)` for $0 < r < 1 / 4$. -/
theorem duffingLoopPeriod_neg_eq_trig {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    duffingLoopPeriod 1 (-r) = 2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.sqrt ((1 - Real.sqrt (1 - 4 * r)) * (Real.cos θ) ^ 2 +
        (1 + Real.sqrt (1 - 4 * r)) * (Real.sin θ) ^ 2))⁻¹ := by
  obtain ⟨_, hδ1, hδ_sq⟩ := duffing_delta_bounds hr0 hr1
  set δ : ℝ := Real.sqrt (1 - 4 * r); set a : ℝ := 1 - δ; set b : ℝ := 1 + δ
  have hba : 0 < b - a := by linarith [duffing_delta_bounds hr0 hr1]
  let q : ℝ → ℝ := fun θ ↦ Real.sqrt (duffingS r θ)
  let q' : ℝ → ℝ := fun θ ↦ (b - a) * Real.sin θ * Real.cos θ / q θ
  have hq_pos : ∀ θ : ℝ, 0 < q θ := fun θ ↦ Real.sqrt_pos.mpr (duffingS_pos hr0 hr1 θ)
  have hq_deriv : ∀ θ : ℝ, HasDerivAt q (q' θ) θ := fun θ ↦ by
    convert ((hasDerivAt_duffingS r θ).sqrt (duffingS_pos hr0 hr1 θ).ne') using 1
    simp only [q', q, a, b, δ]; field_simp [(hq_pos θ).ne']
  have hq'_nonneg : ∀ θ ∈ Set.Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)), 0 ≤ q' θ := by
    intro θ hθ; rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at hθ
    exact div_nonneg (mul_nonneg (mul_nonneg hba.le
      (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)) (hq_pos θ).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := q) (f' := q')
    (g := fun u ↦ (Real.sqrt (2 * (-r + u ^ 2 / 2 - 1 * u ^ 4 / 4)))⁻¹)
    (Continuous.sqrt (by fun_prop)).continuousOn (fun θ _ ↦ hq_deriv θ) hq'_nonneg
  have hq0 : q 0 = Real.sqrt (1 - Real.sqrt (1 + 4 * 1 * (-r))) / Real.sqrt 1 := by
    simp [q, duffingS]; ring_nf
  have hq1 : q (Real.pi / 2) = Real.sqrt (1 + Real.sqrt (1 + 4 * 1 * (-r))) / Real.sqrt 1 := by
    simp [q, duffingS]; ring_nf
  rw [hq0, hq1] at hsub
  have hae : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((fun u ↦ (Real.sqrt (2 * (-r + u ^ 2 / 2 - 1 * u ^ 4 / 4)))⁻¹) ∘ q) θ * q' θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt 2 * (q θ)⁻¹ := by
    have hle := Real.pi_div_two_pos.le
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcs := Real.cos_sq_add_sin_sq θ
    have hapb : a + b = 2 := by simp only [a, b]; ring
    have hab : a * b = 4 * r := by simp only [a, b]; linarith [hδ_sq]
    have hpoly : 2 * (-r + (q θ) ^ 2 / 2 - 1 * (q θ) ^ 4 / 4) =
        ((b - a) * Real.sin θ * Real.cos θ) ^ 2 / 2 := by
      rw [show (q θ) ^ 4 = ((q θ) ^ 2) ^ 2 by ring, Real.sq_sqrt (duffingS_pos hr0 hr1 θ).le]
      have h1 : 2 * (-r + duffingS r θ / 2 - 1 * (duffingS r θ) ^ 2 / 4) =
          (duffingS r θ - a) * (b - duffingS r θ) / 2 := by
        calc 2 * (-r + duffingS r θ / 2 - 1 * (duffingS r θ) ^ 2 / 4)
            = ((a + b) * duffingS r θ - (duffingS r θ) ^ 2 - a * b) / 2 := by
              rw [hapb, hab]; ring
          _ = (duffingS r θ - a) * (b - duffingS r θ) / 2 := by ring
      have h2 : duffingS r θ - a = (b - a) * (Real.sin θ) ^ 2 := by
        unfold duffingS; simp only [a, b, δ]; nlinarith [hcs]
      have h3 : b - duffingS r θ = (b - a) * (Real.cos θ) ^ 2 := by
        unfold duffingS; simp only [a, b, δ]; nlinarith [hcs]
      rw [h1, h2, h3]; ring
    have hnum_pos : 0 < (b - a) * Real.sin θ * Real.cos θ := by positivity
    have hrt : Real.sqrt (2 * (-r + (q θ) ^ 2 / 2 - 1 * (q θ) ^ 4 / 4)) =
        (b - a) * Real.sin θ * Real.cos θ / Real.sqrt 2 := by
      rw [hpoly, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnum_pos.le]
    simp only [Function.comp_apply, q', hrt]; field_simp [hnum_pos.ne', (hq_pos θ).ne']
  rw [duffingLoopPeriod_apply, ← hsub, hae, intervalIntegral.integral_const_mul]
  simp only [q, duffingS]; ring

/-- Global positive lower bound $\ln 2 < T(1, -r) + \ln r$ for all $r \in (0, 1 / 4)$. -/
theorem duffingLoopPeriod_add_log_gt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    Real.log 2 < duffingLoopPeriod 1 (-r) + Real.log r := by
  rw [duffingLoopPeriod_neg_eq_trig hr0 hr1]
  obtain ⟨_, hδ1, hδ_sq⟩ := duffing_delta_bounds hr0 hr1
  set δ : ℝ := Real.sqrt (1 - 4 * r); set a : ℝ := 1 - δ; set b : ℝ := 1 + δ
  have ha0 : 0 < a := by linarith
  have ha4r : a < 4 * r := by
    have hap : a * (1 + δ) = 4 * r := by simp only [a]; linarith [hδ_sq]
    nlinarith [duffing_delta_bounds hr0 hr1]
  let f : ℝ → ℝ := fun θ ↦ (Real.sqrt (duffingS r θ))⁻¹
  let g : ℝ → ℝ := fun θ ↦ Real.cos θ / Real.sqrt (a + 2 * (Real.sin θ) ^ 2)
  have hf_eq : (fun θ ↦ (Real.sqrt (a * (Real.cos θ) ^ 2 + b * (Real.sin θ) ^ 2))⁻¹) = f := rfl
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) := (Continuous.continuousOn
    (Continuous.sqrt (continuous_duffingS r))).inv₀ fun θ _ ↦
      (Real.sqrt_pos.mpr (duffingS_pos hr0 hr1 θ)).ne'
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := (Continuous.continuousOn
    Real.continuous_cos).div (Continuous.continuousOn (Continuous.sqrt (by fun_prop))) fun θ _ ↦
      (Real.sqrt_pos.mpr (by linarith [sq_nonneg (Real.sin θ)])).ne'
  have hmono : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    refine intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
      (hg_cont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le)
      (hf_cont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le) fun θ _ ↦ ?_
    have hS_le : duffingS r θ ≤ a + 2 * (Real.sin θ) ^ 2 := by
      have hc2 := Real.cos_sq_le_one θ; unfold duffingS; nlinarith [sq_nonneg (Real.sin θ)]
    calc g θ = Real.cos θ * (Real.sqrt (a + 2 * (Real.sin θ) ^ 2))⁻¹ := by simp [g, div_eq_mul_inv]
      _ ≤ 1 * (Real.sqrt (a + 2 * (Real.sin θ) ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (Real.cos_le_one θ) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (a + 2 * (Real.sin θ) ^ 2))⁻¹ := one_mul _
      _ ≤ f θ := inv_anti₀ (Real.sqrt_pos.mpr (duffingS_pos hr0 hr1 θ)) (Real.sqrt_le_sqrt hS_le)
  have hlog_cmp : Real.log (Real.sqrt (2 / r)) <
      Real.log ((Real.sqrt 2 + Real.sqrt (a + 2)) / Real.sqrt a) := by
    refine Real.log_lt_log (Real.sqrt_pos.mpr (by positivity)) ?_
    have hnum : 2 * Real.sqrt 2 < Real.sqrt 2 + Real.sqrt (a + 2) := by
      linarith [Real.sqrt_lt_sqrt (by norm_num) (by linarith : (2 : ℝ) < a + 2)]
    have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hden : Real.sqrt a < 2 * Real.sqrt r :=
      (Real.sqrt_lt_sqrt ha0.le ha4r).trans_eq (by rw [Real.sqrt_mul (by norm_num), hsq4])
    calc Real.sqrt (2 / r) = (2 * Real.sqrt 2) / (2 * Real.sqrt r) := by
          rw [Real.sqrt_div (by norm_num)]; ring
      _ < (Real.sqrt 2 + Real.sqrt (a + 2)) / (2 * Real.sqrt r) :=
          div_lt_div_of_pos_right hnum (by positivity)
      _ < _ := div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr ha0) hden
  have h2sq : 2 * Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 2 := by
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  calc Real.log 2 = 2 * Real.log (Real.sqrt (2 / r)) + Real.log r := by
        rw [Real.sqrt_div (by norm_num), Real.log_div (Real.sqrt_pos.mpr two_pos).ne'
          (Real.sqrt_pos.mpr hr0).ne', Real.log_sqrt (by norm_num), Real.log_sqrt hr0.le]; ring
    _ < 2 * Real.log ((Real.sqrt 2 + Real.sqrt (a + 2)) / Real.sqrt a) + Real.log r := by linarith
    _ = 2 * Real.sqrt 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) + Real.log r := by
        rw [integral_cos_div_sqrt_add_sin_sq ha0 two_pos, ← mul_assoc, h2sq]
    _ ≤ 2 * Real.sqrt 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + Real.log r := by
        linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * Real.sqrt 2)]
    _ = _ := by rw [hf_eq]

private lemma duffing_M_eval {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    let δ : ℝ := Real.sqrt (1 - 4 * r)
    2 * Real.sqrt 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / Real.sqrt (duffingS r θ)) +
        Real.log r = (2 / Real.sqrt δ) *
        Real.log ((Real.sqrt (2 * δ) + Real.sqrt (1 + δ)) * Real.sqrt (1 + δ) / 2) +
        (1 - (Real.sqrt δ)⁻¹) * Real.log r := by
  intro δ; obtain ⟨hδ0, hδ1, hδ_sq⟩ := duffing_delta_bounds hr0 hr1
  set a : ℝ := 1 - δ; set b : ℝ := 1 + δ; have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 + δ := by linarith
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / Real.sqrt (duffingS r θ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / Real.sqrt (a + 2 * δ * (Real.sin θ) ^ 2) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; have hcs := Real.cos_sq_add_sin_sq θ
    rw [show duffingS r θ = a + 2 * δ * (Real.sin θ) ^ 2 by
      unfold duffingS; linear_combination (1 - δ) * hcs]
  have hcoeff : 2 * Real.sqrt 2 * (Real.sqrt (2 * δ))⁻¹ = 2 / Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hδ0).ne']
  have harg_div : (Real.sqrt (2 * δ) + Real.sqrt (a + 2 * δ)) / Real.sqrt a =
      ((Real.sqrt (2 * δ) + Real.sqrt (1 + δ)) * Real.sqrt (1 + δ) / 2) * (Real.sqrt r)⁻¹ := by
    have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hprod : Real.sqrt a * Real.sqrt (1 + δ) = 2 * Real.sqrt r := by
      rw [← Real.sqrt_mul ha0.le, show a * (1 + δ) = 4 * r by simp only [a]; linarith [hδ_sq],
        Real.sqrt_mul (by norm_num), hsq4]
    have hden : Real.sqrt (1 + δ) / (2 * Real.sqrt r) = (Real.sqrt a)⁻¹ := by
      rw [← hprod]; field_simp [(Real.sqrt_pos.mpr ha0).ne', (Real.sqrt_pos.mpr hb0).ne']
    rw [show a + 2 * δ = 1 + δ by simp only [a]; ring,
      div_eq_mul_inv (Real.sqrt (2 * δ) + Real.sqrt (1 + δ)), ← hden]; ring
  rw [hcongr, integral_cos_div_sqrt_add_sin_sq ha0 (by positivity : 0 < 2 * δ), ← mul_assoc,
    hcoeff, harg_div, Real.log_mul (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr hr0)).ne',
    Real.log_inv, Real.log_sqrt hr0.le]; ring

private lemma duffing_delta_lim :
    Tendsto (fun r : ℝ ↦ Real.sqrt (1 - 4 * r)) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ ↦ 1 - 4 * r) (𝓝 0) (𝓝 (1 - 4 * 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_id (α := ℝ)).const_mul (4 : ℝ))
  simpa using (h0.mono_left nhdsWithin_le_nhds).sqrt

private lemma duffing_R_tendsto :
    Tendsto (fun r ↦ 2 * Real.sqrt 2 *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ) / Real.sqrt (duffingS r θ))
      (𝓝[>] 0) (𝓝 (Real.log 4)) := by
  let f_lim : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ / (1 + Real.cos θ)
  have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hF_meas : ∀ᶠ r in 𝓝[>] (0 : ℝ), MeasureTheory.AEStronglyMeasurable
      (fun θ ↦ (1 - Real.cos θ) / Real.sqrt (duffingS r θ))
      (MeasureTheory.volume.restrict (Ι 0 (Real.pi / 2))) :=
    Eventually.mono hmem fun r hr ↦ ((continuous_const.sub Real.continuous_cos).div
      (Continuous.sqrt (continuous_duffingS r)) fun θ ↦
      (Real.sqrt_pos.mpr (duffingS_pos hr.1 hr.2 θ)).ne').aestronglyMeasurable
  have h_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ θ ∂MeasureTheory.volume,
      θ ∈ Ι (0 : ℝ) (Real.pi / 2) → ‖(1 - Real.cos θ) / Real.sqrt (duffingS r θ)‖ ≤ (1 : ℝ) := by
    filter_upwards [hmem] with r hr; refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at hθ
    obtain ⟨_, _, _⟩ := duffing_delta_bounds hr.1 hr.2
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hS : (1 - Real.cos θ) ^ 2 ≤ duffingS r θ := by
      have hcs := Real.cos_sq_add_sin_sq θ
      have hsin_le : (Real.sin θ) ^ 2 ≤ duffingS r θ := by
        unfold duffingS; nlinarith [Real.sqrt_nonneg (1 - 4 * r), sq_nonneg (Real.sin θ),
          sq_nonneg (Real.cos θ)]
      nlinarith [Real.cos_le_one θ]
    have hrt_le := (Real.sqrt_sq (by linarith [Real.cos_le_one θ])).symm.trans_le
      (Real.sqrt_le_sqrt hS)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by linarith [Real.cos_le_one θ]),
      abs_of_pos (Real.sqrt_pos.mpr (duffingS_pos hr.1 hr.2 θ))]
    exact (div_le_one (Real.sqrt_pos.mpr (duffingS_pos hr.1 hr.2 θ))).mpr hrt_le
  have h_lim : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Ι (0 : ℝ) (Real.pi / 2) →
      Tendsto (fun r ↦ (1 - Real.cos θ) / Real.sqrt (duffingS r θ)) (𝓝[>] 0)
        (𝓝 ((1 - Real.cos θ) / (Real.sqrt 2 * Real.sin θ))) := by
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at hθ
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hrt := ((((tendsto_const_nhds (x := (1 : ℝ))).sub duffing_delta_lim).mul_const
      ((Real.cos θ) ^ 2)).add (((tendsto_const_nhds (x := (1 : ℝ))).add
      duffing_delta_lim).mul_const ((Real.sin θ) ^ 2))).sqrt
    rw [sub_self, zero_mul, zero_add, one_add_one_eq_two, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hsin.le] at hrt
    exact tendsto_const_nhds.div hrt (by positivity)
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) hF_meas h_bound intervalIntegrable_const h_lim
  have hlim_int : (2 * Real.sqrt 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (1 - Real.cos θ) / (Real.sqrt 2 * Real.sin θ) = Real.log 4 := by
    have hcongr : (2 * Real.sqrt 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 - Real.cos θ) / (Real.sqrt 2 * Real.sin θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), f_lim θ := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
        intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
      have hcs := Real.cos_sq_add_sin_sq θ; simp only [f_lim]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsin.ne',
        show 1 + Real.cos θ ≠ 0 by linarith]; nlinarith [hcs]
    have hG : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun θ ↦ -2 * Real.log (1 + Real.cos θ)) (f_lim θ) θ := fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hθ
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      convert (((Real.hasDerivAt_cos θ).const_add 1).log (by linarith)).const_mul (-2 : ℝ)
        using 1; simp only [f_lim]; ring
    have hf : ContinuousOn f_lim (Set.Icc 0 (Real.pi / 2)) := (continuous_const.mul
      Real.continuous_sin).continuousOn.div (continuous_const.add Real.continuous_cos).continuousOn
        fun θ hθ ↦ by linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (hf.intervalIntegrable_of_Icc Real.pi_div_two_pos.le)]
    simp only [Real.cos_pi_div_two, Real.cos_zero, add_zero, Real.log_one, mul_zero,
      zero_sub, neg_mul, neg_neg]
    rw [show (2 : ℝ) * Real.log (1 + 1) = Real.log ((1 + 1) ^ 2) by rw [Real.log_pow]; norm_num]
    norm_num
  have hmul := hdct.const_mul (2 * Real.sqrt 2); rwa [hlim_int] at hmul

/-- Exact near-separatrix logarithmic asymptotic constant $b_0 = \ln 16 > 0$ for $\beta = 1$. -/
theorem tendsto_duffingLoopPeriod_add_log :
    Tendsto (fun r ↦ duffingLoopPeriod 1 (-r) + Real.log r) (𝓝[>] 0) (𝓝 (Real.log 16)) := by
  let δ : ℝ → ℝ := fun r ↦ Real.sqrt (1 - 4 * r)
  let M : ℝ → ℝ := fun r ↦
    2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / Real.sqrt (duffingS r θ)
  let R : ℝ → ℝ := fun r ↦
    2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ) / Real.sqrt (duffingS r θ)
  have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hsplit : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      duffingLoopPeriod 1 (-r) + Real.log r = (M r + Real.log r) + R r := by
    filter_upwards [hmem] with r hr; rw [duffingLoopPeriod_neg_eq_trig hr.1 hr.2]
    have h1 : IntervalIntegrable (fun θ ↦ Real.cos θ / Real.sqrt (duffingS r θ))
        MeasureTheory.volume 0 (Real.pi / 2) :=
      ((Real.continuous_cos.div (Continuous.sqrt (continuous_duffingS r)) fun θ ↦
        (Real.sqrt_pos.mpr (duffingS_pos hr.1 hr.2 θ)).ne').continuousOn).intervalIntegrable
    have h2 : IntervalIntegrable (fun θ ↦ (1 - Real.cos θ) / Real.sqrt (duffingS r θ))
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (((continuous_const.sub Real.continuous_cos).div (Continuous.sqrt (continuous_duffingS r))
        fun θ ↦ (Real.sqrt_pos.mpr (duffingS_pos hr.1 hr.2 θ)).ne').continuousOn).intervalIntegrable
    have hsum : (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (duffingS r θ))⁻¹) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ / Real.sqrt (duffingS r θ)) +
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos θ) / Real.sqrt (duffingS r θ) := by
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [← add_div, inv_eq_one_div]; ring
    simp only [M, R, duffingS] at hsum ⊢; rw [hsum]; ring
  have hM_lim : Tendsto (fun r ↦ M r + Real.log r) (𝓝[>] 0) (𝓝 (Real.log 4)) := by
    have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul duffing_delta_lim).sqrt
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add duffing_delta_lim).sqrt
    have harg : Tendsto (fun r ↦ (Real.sqrt (2 * δ r) + Real.sqrt (1 + δ r)) *
        Real.sqrt (1 + δ r) / 2) (𝓝[>] 0) (𝓝 2) := by
      have ht := ((h1.add h2).mul h2).div_const 2
      rwa [mul_one, one_add_one_eq_two, show (Real.sqrt 2 + Real.sqrt 2) * Real.sqrt 2 / 2 = 2 by
        calc _ = (Real.sqrt 2) ^ 2 := by ring
          _ = 2 := Real.sq_sqrt (by norm_num)] at ht
    have hpre0 : Tendsto (fun r ↦ 2 / Real.sqrt (δ r)) (𝓝[>] 0) (𝓝 (2 / Real.sqrt 1)) :=
      tendsto_const_nhds.div duffing_delta_lim.sqrt (by norm_num)
    have hpre : Tendsto (fun r ↦ 2 / Real.sqrt (δ r)) (𝓝[>] 0) (𝓝 2) := by simpa using hpre0
    have hterm1 : Tendsto (fun r ↦ (2 / Real.sqrt (δ r)) * Real.log
        ((Real.sqrt (2 * δ r) + Real.sqrt (1 + δ r)) * Real.sqrt (1 + δ r) / 2))
        (𝓝[>] 0) (𝓝 (Real.log 4)) := by
      have hp := hpre.mul ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp harg)
      rwa [show (2 : ℝ) * Real.log 2 = Real.log 4 by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]; norm_num] at hp
    have hterm2 : Tendsto (fun r ↦ (1 - (Real.sqrt (δ r))⁻¹) * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      have hfac : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 - (Real.sqrt (δ r))⁻¹) * Real.log r =
          (-4 / (Real.sqrt (δ r) * (Real.sqrt (δ r) + 1) * (1 + δ r))) * (r * Real.log r) := by
        filter_upwards [hmem] with r hr
        obtain ⟨hδ0, _, hδ_sq⟩ := duffing_delta_bounds hr.1 hr.2
        have hsr : Real.sqrt (δ r) ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
        have hnum : (Real.sqrt (δ r) - 1) * (Real.sqrt (δ r) + 1) * (1 + δ r) = -4 * r := by
          calc _ = ((Real.sqrt (δ r)) ^ 2 - 1) * (1 + δ r) := by ring
            _ = (δ r) ^ 2 - 1 := by rw [Real.sq_sqrt hδ0.le]; ring
            _ = -4 * r := by linarith [hδ_sq]
        have h1' : 1 - (Real.sqrt (δ r))⁻¹ =
            -4 * r / (Real.sqrt (δ r) * (Real.sqrt (δ r) + 1) * (1 + δ r)) := by
          rw [← hnum, div_eq_mul_inv]
          field_simp [hsr, show Real.sqrt (δ r) + 1 ≠ 0 by positivity,
            show 1 + δ r ≠ 0 by positivity]
        rw [h1']; ring
      have hcoeff : Tendsto (fun r ↦ -4 / (Real.sqrt (δ r) * (Real.sqrt (δ r) + 1) * (1 + δ r)))
          (𝓝[>] 0) (𝓝 (-1)) := by
        have hsq := duffing_delta_lim.sqrt
        have hdiv := (tendsto_const_nhds (x := (-4 : ℝ))).div
          ((hsq.mul (hsq.add (tendsto_const_nhds (x := (1 : ℝ))))).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).add duffing_delta_lim))
          (by norm_num : Real.sqrt 1 * (Real.sqrt 1 + 1) * (1 + 1) ≠ 0)
        rwa [show (-4 : ℝ) / (Real.sqrt 1 * (Real.sqrt 1 + 1) * (1 + 1)) = -1 by norm_num] at hdiv
      have hprod := hcoeff.mul (by simpa using
        (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0))
      rw [mul_zero] at hprod; exact hprod.congr' (hfac.mono fun _ h ↦ h.symm)
    have hadd := hterm1.add hterm2; rw [add_zero] at hadd
    exact hadd.congr'
      ((Eventually.mono hmem fun r hr ↦ duffing_M_eval hr.1 hr.2).mono fun _ h ↦ h.symm)
  have htot := hM_lim.add duffing_R_tendsto
  rw [show Real.log 4 + Real.log 4 = Real.log 16 by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num] at htot
  exact htot.congr' (hsplit.mono fun _ h ↦ h.symm)

/-- Scaled near-separatrix logarithmic asymptotic:
$\lim_{r \to 0^+} (T(\beta, -r) + \ln r) = \ln(16 / \beta)$. -/
theorem tendsto_duffingLoopPeriod_add_log_scaled {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun r ↦ duffingLoopPeriod β (-r) + Real.log r) (𝓝[>] 0)
      (𝓝 (Real.log (16 / β))) := by
  have h0 : Tendsto (fun r : ℝ ↦ β * r) (𝓝 0) (𝓝 (β * 0)) := (tendsto_id (α := ℝ)).const_mul β
  have hmul : Tendsto (fun r : ℝ ↦ β * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun r hr ↦ mul_pos hβ hr)
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), duffingLoopPeriod 1 (-(β * r)) + Real.log (β * r) -
      Real.log β = duffingLoopPeriod β (-r) + Real.log r := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (4 * β))] with r hr
    rw [show -(β * r) = β * (-r) by ring, duffingLoopPeriod_scaling hβ (-r),
      Real.log_mul hβ.ne' hr.1.ne']
    ring
  rw [Real.log_div (by norm_num) hβ.ne']
  exact ((tendsto_duffingLoopPeriod_add_log.comp hmul).sub_const (Real.log β)).congr' heq

end PeriodAsymptotic

/-! ### Genuine 2-DOF slow-fast double-well Hamiltonian (`d = 2`) -/

section SlowFastDuffingSystem

/-- Unperturbed Hamiltonian of the two-DOF slow-fast double-well system with $z = (y, x)$:
$H(p, q, y, x) = \frac{1}{2} p^2 - (2 + y + x)\frac{q^2}{2} + \frac{q^4}{4} + 2y + x$. -/
noncomputable def slowFastDuffingH (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.1 ^ 2 / 2 - (2 + x.2.2.ofLp 0 + x.2.2.ofLp 1) * x.2.1 ^ 2 / 2 + x.2.1 ^ 4 / 4 +
    2 * x.2.2.ofLp 0 + x.2.2.ofLp 1
/-- Definitional equality for `slowFastDuffingH`. -/
lemma slowFastDuffingH_def : slowFastDuffingH = fun x ↦ x.1 ^ 2 / 2 - (2 + x.2.2.ofLp 0 +
    x.2.2.ofLp 1) * x.2.1 ^ 2 / 2 + x.2.1 ^ 4 / 4 + 2 * x.2.2.ofLp 0 + x.2.2.ofLp 1 := rfl
/-- Pointwise evaluation of `slowFastDuffingH`. -/
@[simp, grind =] lemma slowFastDuffingH_apply (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingH x = x.1 ^ 2 / 2 - (2 + x.2.2.ofLp 0 + x.2.2.ofLp 1) * x.2.1 ^ 2 / 2 +
      x.2.1 ^ 4 / 4 + 2 * x.2.2.ofLp 0 + x.2.2.ofLp 1 := rfl

/-- Two-DOF slow-fast double-well Hamiltonian system with $z = (y, x)$ and
$f_z = (-\partial_x H, \partial_y H)$. -/
noncomputable def slowFastDuffingSystem : PerturbedHamSystem 2 where
  H := slowFastDuffingH; fp := fun _ _ ↦ 0; fq := fun _ _ ↦ 0
  fz := fun x _ ↦ WithLp.toLp 2 ![x.2.1 ^ 2 / 2 - 1, -x.2.1 ^ 2 / 2 + 2]
  saddleP := fun _ ↦ 0; saddleQ := fun _ ↦ 0
/-- Definitional equality for `slowFastDuffingSystem`. -/
lemma slowFastDuffingSystem_def : slowFastDuffingSystem =
    { H := slowFastDuffingH, fp := fun _ _ ↦ 0, fq := fun _ _ ↦ 0
      fz := fun x _ ↦ WithLp.toLp 2 ![x.2.1 ^ 2 / 2 - 1, -x.2.1 ^ 2 / 2 + 2]
      saddleP := fun _ ↦ 0, saddleQ := fun _ ↦ 0 } := rfl
/-- Hamiltonian evaluation of `slowFastDuffingSystem`. -/
@[simp, grind =] lemma slowFastDuffingSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.H x = slowFastDuffingH x := rfl
/-- Fast momentum perturbation of `slowFastDuffingSystem`. -/
@[simp, grind =] lemma slowFastDuffingSystem_fp (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    slowFastDuffingSystem.fp x ε = 0 := rfl
/-- Fast position perturbation of `slowFastDuffingSystem`. -/
@[simp, grind =] lemma slowFastDuffingSystem_fq (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    slowFastDuffingSystem.fq x ε = 0 := rfl
/-- Slow perturbation of `slowFastDuffingSystem`. -/
@[simp, grind =] lemma slowFastDuffingSystem_fz (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    slowFastDuffingSystem.fz x ε =
      WithLp.toLp 2 ![x.2.1 ^ 2 / 2 - 1, -x.2.1 ^ 2 / 2 + 2] := rfl
/-- Saddle momentum coordinate of `slowFastDuffingSystem`. -/
@[simp, grind =] lemma slowFastDuffingSystem_saddleP (z : EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.saddleP z = 0 := rfl
/-- Saddle position coordinate of `slowFastDuffingSystem`. -/
@[simp, grind =] lemma slowFastDuffingSystem_saddleQ (z : EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.saddleQ z = 0 := rfl

private lemma contDiff_slowFastDuffingH : ContDiff ℝ 2 slowFastDuffingH := by
  have hq : ContDiff ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ y.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hz : ∀ i : Fin 2, ContDiff ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ y.2.2.ofLp i) :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le le_top).comp
      (contDiff_snd.comp contDiff_snd)
  rw [slowFastDuffingH_def]
  exact (((((contDiff_fst.pow 2).div_const 2).sub
    ((((contDiff_const.add (hz 0)).add (hz 1)).mul (hq.pow 2)).div_const 2)).add
      ((hq.pow 4).div_const 4)).add (contDiff_const.mul (hz 0))).add (hz 1)
private lemma hasFDerivAt_slowFastDuffingH (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt slowFastDuffingH (x.1 • projP 2 +
        ((-(2 + x.2.2.ofLp 0 + x.2.2.ofLp 1) * x.2.1 + x.2.1 ^ 3) • projQ 2) +
        ((-x.2.1 ^ 2 / 2 + 2) • projZ (0 : Fin 2)) +
        ((-x.2.1 ^ 2 / 2 + 1) • projZ (1 : Fin 2))) x := by
  have hy := hasFDerivAt_projZ (0 : Fin 2) x; have hx := hasFDerivAt_projZ (1 : Fin 2) x
  have hmid := hasFDerivAt_div_const ((((hasFDerivAt_const (2 : ℝ) x).add hy).add hx).mul
    ((hasFDerivAt_projQ x).pow 2)) 2
  refine (((((hasFDerivAt_div_const ((hasFDerivAt_projP x).pow 2) 2).sub hmid).add
    (hasFDerivAt_div_const ((hasFDerivAt_projQ x).pow 4) 4)).add
    (hy.const_mul 2)).add hx).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ slowFastDuffingH_apply y) |>.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
private lemma partialP_slowFastDuffingH (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    partialP slowFastDuffingH x = x.1 := by
  rw [partialP_eq_of_hasFDerivAt (hasFDerivAt_slowFastDuffingH x)]; simp
private lemma partialQ_slowFastDuffingH (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    partialQ slowFastDuffingH x = -(2 + x.2.2.ofLp 0 + x.2.2.ofLp 1) * x.2.1 + x.2.1 ^ 3 := by
  rw [partialQ_eq_of_hasFDerivAt (hasFDerivAt_slowFastDuffingH x)]; simp
/-- Verification that `slowFastDuffingSystem.fz` equals $(-\partial_x H, \partial_y H)$. -/
theorem slowFastDuffingSystem_fz_eq_partialZ (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    slowFastDuffingSystem.fz x ε =
      WithLp.toLp 2 ![-partialZ slowFastDuffingH x (WithLp.toLp 2 ![0, 1]),
          partialZ slowFastDuffingH x (WithLp.toLp 2 ![1, 0])] := by
  have hx' : partialZ slowFastDuffingH x (WithLp.toLp 2 ![0, 1]) = -x.2.1 ^ 2 / 2 + 1 := by
    rw [partialZ_eq_of_hasFDerivAt (hasFDerivAt_slowFastDuffingH x)]; simp
  have hy' : partialZ slowFastDuffingH x (WithLp.toLp 2 ![1, 0]) = -x.2.1 ^ 2 / 2 + 2 := by
    rw [partialZ_eq_of_hasFDerivAt (hasFDerivAt_slowFastDuffingH x)]; simp
  rw [slowFastDuffingSystem_fz, hx', hy']; ext i; fin_cases i <;> simp ; ring
/-- Whenever $2 + y + x > 0$, $(0, 0)$ is a non-degenerate hyperbolic saddle point of
`slowFastDuffingSystem`. -/
theorem slowFastDuffingSystem_isSaddleAt {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < 2 + z.ofLp 0 + z.ofLp 1) : slowFastDuffingSystem.IsSaddleAt z := by
  have hdp : HasFDerivAt (partialP slowFastDuffingH) (projP 2)
      (slowFastDuffingSystem.saddlePt z) := by
    rw [show partialP slowFastDuffingH = fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦ y.1 from
      funext partialP_slowFastDuffingH]; exact hasFDerivAt_fst
  have hdq : HasFDerivAt (partialQ slowFastDuffingH)
      (-(2 + z.ofLp 0 + z.ofLp 1) • projQ 2) (slowFastDuffingSystem.saddlePt z) := by
    have hα := ((hasFDerivAt_const (2 : ℝ) (slowFastDuffingSystem.saddlePt z)).add
      (hasFDerivAt_projZ (0 : Fin 2) _)).add (hasFDerivAt_projZ (1 : Fin 2) _)
    rw [show partialQ slowFastDuffingH = fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) ↦
        -(2 + y.2.2.ofLp 0 + y.2.2.ofLp 1) * y.2.1 + y.2.1 ^ 3 from
      funext partialQ_slowFastDuffingH]
    exact ((hα.neg.mul (hasFDerivAt_projQ _)).add ((hasFDerivAt_projQ _).pow 3)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
  rw [PerturbedHamSystem.isSaddleAt_iff, show slowFastDuffingSystem.H = slowFastDuffingH from rfl]
  refine ⟨contDiff_slowFastDuffingH.contDiffAt, by rw [partialP_slowFastDuffingH]; simp,
    by rw [partialQ_slowFastDuffingH]; simp, ?_⟩
  rw [partialPP_def, partialQQ_def, partialPQ_def]; dsimp only
  rw [partialP_eq_of_hasFDerivAt hdp, partialQ_eq_of_hasFDerivAt hdp,
    partialQ_eq_of_hasFDerivAt hdq]; simp; linarith
/-- Saddle verification of `slowFastDuffingSystem` at $z = 0$. -/
theorem slowFastDuffingSystem_isSaddleAt_zero : slowFastDuffingSystem.IsSaddleAt 0 :=
  slowFastDuffingSystem_isSaddleAt (by simp)
/-- Unperturbed saddle energy $h_C(z) = 2y + x$ of `slowFastDuffingSystem`. -/
@[grind =] theorem slowFastDuffingSystem_saddleEnergy (z : EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.saddleEnergy z = 2 * z.ofLp 0 + z.ofLp 1 := by
  simp [PerturbedHamSystem.saddleEnergy_apply]
/-- Slow perturbation at the saddle curve: $f_{z,C}(z) = (-1, 2)$ for all $z$. -/
@[grind =] theorem slowFastDuffingSystem_fzSaddle (z : EuclideanSpace ℝ (Fin 2)) :
    slowFastDuffingSystem.fzSaddle z = WithLp.toLp 2 ![-1, 2] := by
  simp [PerturbedHamSystem.fzSaddle_apply]
/-- Separatrix loop area $S_i(z) = \frac{4}{3} (2 + y + x)^{3/2}$ of `slowFastDuffingSystem`. -/
noncomputable def slowFastArea (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 / 3 * (2 + z.ofLp 0 + z.ofLp 1) ^ (3 / 2 : ℝ)
/-- Definitional equality for `slowFastArea`. -/
lemma slowFastArea_def :
    slowFastArea = fun z ↦ 4 / 3 * (2 + z.ofLp 0 + z.ofLp 1) ^ (3 / 2 : ℝ) := rfl
/-- Pointwise evaluation of `slowFastArea`. -/
@[simp, grind =] lemma slowFastArea_apply (z : EuclideanSpace ℝ (Fin 2)) :
    slowFastArea z = 4 / 3 * (2 + z.ofLp 0 + z.ofLp 1) ^ (3 / 2 : ℝ) := rfl
/-- Exact area integral evaluation proving `slowFastArea z` equals the phase-space loop area. -/
theorem slowFastArea_eq_integral {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < 2 + z.ofLp 0 + z.ofLp 1) :
    slowFastArea z = 2 * ∫ q in (0 : ℝ)..(Real.sqrt (2 * (2 + z.ofLp 0 + z.ofLp 1))),
        Real.sqrt (-2 * (slowFastDuffingH (0, q, z) - slowFastDuffingSystem.saddleEnergy z)) := by
  set α : ℝ := 2 + z.ofLp 0 + z.ofLp 1; have hα : α ≠ 0 := hz.ne'
  have hcongr : (∫ q in (0 : ℝ)..(Real.sqrt (2 * α)),
      Real.sqrt (-2 * (slowFastDuffingH (0, q, z) - slowFastDuffingSystem.saddleEnergy z))) =
      Real.sqrt α * ∫ q in (0 : ℝ)..(Real.sqrt (2 / α⁻¹)),
        q * Real.sqrt (1 - α⁻¹ * q ^ 2 / 2) := by
    rw [show 2 / α⁻¹ = 2 * α by field_simp [hα], ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hq
    simp only [slowFastDuffingH_apply, slowFastDuffingSystem_saddleEnergy]
    rw [show -2 * (0 ^ 2 / 2 - α * q ^ 2 / 2 + q ^ 4 / 4 + 2 * z.ofLp 0 + z.ofLp 1 -
        (2 * z.ofLp 0 + z.ofLp 1)) = α * q ^ 2 * (1 - α⁻¹ * q ^ 2 / 2) by field_simp [hα]; ring,
      Real.sqrt_mul (mul_nonneg hz.le (sq_nonneg q)), Real.sqrt_mul hz.le, Real.sqrt_sq hq.1]; ring
  rw [hcongr, ← mul_assoc, mul_comm (2 : ℝ) (Real.sqrt α), mul_assoc,
    duffing_separatrix_area_integral (inv_pos.mpr hz), slowFastArea_apply,
    show α ^ (3 / 2 : ℝ) = Real.sqrt α * α by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hz, Real.rpow_one,
        ← Real.sqrt_eq_rpow] ]
  field_simp [hα]

/-- Poisson bracket $\{a, b\} = a_x b_y - a_y b_x$ with respect to $z = (y, x) = (z_0, z_1)$. -/
noncomputable def slowFastPoisson (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f z (WithLp.toLp 2 ![0, 1]) * fderiv ℝ g z (WithLp.toLp 2 ![1, 0]) -
    fderiv ℝ f z (WithLp.toLp 2 ![1, 0]) * fderiv ℝ g z (WithLp.toLp 2 ![0, 1])
/-- Definitional equality for `slowFastPoisson`. -/
lemma slowFastPoisson_def (f g : EuclideanSpace ℝ (Fin 2) → ℝ) : slowFastPoisson f g = fun z ↦
    fderiv ℝ f z (WithLp.toLp 2 ![0, 1]) * fderiv ℝ g z (WithLp.toLp 2 ![1, 0]) -
      fderiv ℝ f z (WithLp.toLp 2 ![1, 0]) * fderiv ℝ g z (WithLp.toLp 2 ![0, 1]) := rfl
/-- Pointwise evaluation of `slowFastPoisson`. -/
@[simp, grind =] lemma slowFastPoisson_apply (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : slowFastPoisson f g z =
    fderiv ℝ f z (WithLp.toLp 2 ![0, 1]) * fderiv ℝ g z (WithLp.toLp 2 ![1, 0]) -
      fderiv ℝ f z (WithLp.toLp 2 ![1, 0]) * fderiv ℝ g z (WithLp.toLp 2 ![0, 1]) := rfl
private lemma hasFDerivAt_slowFastArea {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < 2 + z.ofLp 0 + z.ofLp 1) :
    HasFDerivAt slowFastArea ((2 * Real.sqrt (2 + z.ofLp 0 + z.ofLp 1)) •
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z := by
  have hα := ((hasFDerivAt_const (2 : ℝ) z).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z))).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z))
  have hrpow : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (3 / 2 : ℝ))
      (2 * Real.sqrt (2 + z.ofLp 0 + z.ofLp 1)) (2 + z.ofLp 0 + z.ofLp 1) := by
    convert (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hz.ne')).const_mul (4 / 3 : ℝ)
      using 1; rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  exact ((hrpow.comp_hasFDerivAt z hα).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [slowFastArea_apply])).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
private lemma hasFDerivAt_slowFastSaddleEnergy (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt slowFastDuffingSystem.saddleEnergy ((2 : ℝ) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
  rw [show slowFastDuffingSystem.saddleEnergy = fun w : EuclideanSpace ℝ (Fin 2) ↦
      2 * w.ofLp 0 + w.ofLp 1 from funext slowFastDuffingSystem_saddleEnergy]
  exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).const_mul 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])

/-- Exact Poisson bracket $\Theta_1(z) = \Theta_2(z) = \{S_i, h_C\}(z) = 2\sqrt{2 + y + x} > 0$. -/
theorem slowFastPoisson_area_saddleEnergy {z : EuclideanSpace ℝ (Fin 2)}
    (hz : 0 < 2 + z.ofLp 0 + z.ofLp 1) :
    slowFastPoisson slowFastArea slowFastDuffingSystem.saddleEnergy z =
      2 * Real.sqrt (2 + z.ofLp 0 + z.ofLp 1) ∧
      0 < slowFastPoisson slowFastArea slowFastDuffingSystem.saddleEnergy z := by
  rw [slowFastPoisson_apply, (hasFDerivAt_slowFastArea hz).fderiv,
    (hasFDerivAt_slowFastSaddleEnergy z).fderiv]
  set r := 2 * Real.sqrt (2 + z.ofLp 0 + z.ofLp 1)
  have h1 : (r • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) (WithLp.toLp 2 ![0, 1]) = r := by simp
  have h2 : (r • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) (WithLp.toLp 2 ![1, 0]) = r := by simp
  have h3 : ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (WithLp.toLp 2 ![0, 1]) = 1 := by simp
  have h4 : ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (WithLp.toLp 2 ![1, 0]) = 2 := by simp
  rw [h1, h2, h3, h4, show r * 2 - r * 1 = r by ring]; exact ⟨rfl, by positivity⟩
/-- Explicit positive homoclinic orbit of `slowFastDuffingSystem` at $z = 0$. -/
noncomputable def slowFastZeroOrbitPos (t : ℝ) : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) :=
  (-2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
    2 / Real.cosh (Real.sqrt 2 * t), 0)
/-- Definitional equality for `slowFastZeroOrbitPos`. -/
lemma slowFastZeroOrbitPos_def : slowFastZeroOrbitPos = fun t ↦
    (-2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
      2 / Real.cosh (Real.sqrt 2 * t), 0) := rfl
/-- Pointwise evaluation of `slowFastZeroOrbitPos`. -/
@[simp, grind =] lemma slowFastZeroOrbitPos_apply (t : ℝ) : slowFastZeroOrbitPos t =
    (-2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
      2 / Real.cosh (Real.sqrt 2 * t), 0) := rfl
/-- Explicit negative homoclinic orbit of `slowFastDuffingSystem` at $z = 0$. -/
noncomputable def slowFastZeroOrbitNeg (t : ℝ) : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) :=
  (2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
    -2 / Real.cosh (Real.sqrt 2 * t), 0)
/-- Definitional equality for `slowFastZeroOrbitNeg`. -/
lemma slowFastZeroOrbitNeg_def : slowFastZeroOrbitNeg = fun t ↦
    (2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
      -2 / Real.cosh (Real.sqrt 2 * t), 0) := rfl
/-- Pointwise evaluation of `slowFastZeroOrbitNeg`. -/
@[simp, grind =] lemma slowFastZeroOrbitNeg_apply (t : ℝ) : slowFastZeroOrbitNeg t =
    (2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
      -2 / Real.cosh (Real.sqrt 2 * t), 0) := rfl
private lemma slowFastZeroOrbit_spec_aux (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let c : ℝ := 2 * s
    let γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (-c * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) / (Real.cosh (Real.sqrt 2 * t)) ^ 2,
        c / Real.cosh (Real.sqrt 2 * t), 0)
    slowFastDuffingSystem.IsPerturbedTrajectory 0 Set.univ γ ∧
      (∀ t : ℝ, slowFastDuffingSystem.relEnergy (γ t) = 0) ∧
      Tendsto γ atTop (𝓝 (0, 0, (0 : EuclideanSpace ℝ (Fin 2)))) ∧
      Tendsto γ atBot (𝓝 (0, 0, (0 : EuclideanSpace ℝ (Fin 2)))) := by
  intro c γ; have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc2 : c ^ 2 = 4 := by rcases hs with rfl | rfl <;> norm_num [c]
  have hlim := tendsto_sech_orbit (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt_pos.mpr two_pos) c
  refine ⟨?_, ?_, hlim.1, hlim.2⟩
  · rw [PerturbedHamSystem.isPerturbedTrajectory_iff]
    have hderiv : ∀ t : ℝ, HasDerivAt γ (slowFastDuffingSystem.perturbedField 0 (γ t)) t :=
      fun t ↦ (hasDerivAt_sech_orbit (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) c t).congr_deriv
        (by rw [PerturbedHamSystem.perturbedField_zero, show slowFastDuffingSystem.H =
            slowFastDuffingH from rfl]; simp only [partialP_slowFastDuffingH,
            partialQ_slowFastDuffingH, γ]; ext <;> [simp only [PiLp.zero_apply, add_zero]; ring;
            rfl]; field_simp [(Real.cosh_pos (Real.sqrt 2 * t)).ne']; rw [hsq2, hc2]; ring)
    exact ⟨fun t _ ↦ (hderiv t).hasDerivWithinAt, fun t _ ↦ hderiv t⟩
  · intro t; rw [PerturbedHamSystem.relEnergy_apply]
    simp only [slowFastDuffingSystem_H, slowFastDuffingH_apply, slowFastDuffingSystem_saddleP,
      slowFastDuffingSystem_saddleQ, PiLp.zero_apply, add_zero, mul_zero, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, sub_zero, γ]
    have hsq : (Real.sinh (Real.sqrt 2 * t)) ^ 2 = (Real.cosh (Real.sqrt 2 * t)) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * t)]
    field_simp [(Real.cosh_pos (Real.sqrt 2 * t)).ne']; rw [hsq, hsq2, hc2]; ring
/-- `slowFastZeroOrbitPos` is an exact unperturbed trajectory of `slowFastDuffingSystem`. -/
theorem slowFastZeroOrbitPos_spec :
    slowFastDuffingSystem.IsPerturbedTrajectory 0 Set.univ slowFastZeroOrbitPos ∧
      (∀ t : ℝ, slowFastDuffingSystem.relEnergy (slowFastZeroOrbitPos t) = 0) ∧
      Tendsto slowFastZeroOrbitPos atTop (𝓝 (0, 0, (0 : EuclideanSpace ℝ (Fin 2)))) ∧
      Tendsto slowFastZeroOrbitPos atBot (𝓝 (0, 0, (0 : EuclideanSpace ℝ (Fin 2)))) := by
  rw [show slowFastZeroOrbitPos = fun t ↦ (-(2 * 1) * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) /
      (Real.cosh (Real.sqrt 2 * t)) ^ 2, (2 * 1) / Real.cosh (Real.sqrt 2 * t), 0) from
    funext fun _ ↦ by simp [slowFastZeroOrbitPos_apply] ]
  exact slowFastZeroOrbit_spec_aux 1 (Or.inl rfl)
/-- `slowFastZeroOrbitNeg` is an exact unperturbed trajectory of `slowFastDuffingSystem`. -/
theorem slowFastZeroOrbitNeg_spec :
    slowFastDuffingSystem.IsPerturbedTrajectory 0 Set.univ slowFastZeroOrbitNeg ∧
      (∀ t : ℝ, slowFastDuffingSystem.relEnergy (slowFastZeroOrbitNeg t) = 0) ∧
      Tendsto slowFastZeroOrbitNeg atTop (𝓝 (0, 0, (0 : EuclideanSpace ℝ (Fin 2)))) ∧
      Tendsto slowFastZeroOrbitNeg atBot (𝓝 (0, 0, (0 : EuclideanSpace ℝ (Fin 2)))) := by
  rw [show slowFastZeroOrbitNeg = fun t ↦ (-(2 * -1) * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) /
      (Real.cosh (Real.sqrt 2 * t)) ^ 2, (2 * -1) / Real.cosh (Real.sqrt 2 * t), 0) from
    funext fun _ ↦ by simp [slowFastZeroOrbitNeg_apply] ]
  exact slowFastZeroOrbit_spec_aux (-1) (Or.inr rfl)

end SlowFastDuffingSystem

/-! ### Source discrepancy counterexample witnesses -/

section SourceErrata

/-- Refutation of the inner $u_{h,1}$ denominator misprint (`b₁` instead of `bᵢ` for $i = 2$):
$|u_{h,1}^{\text{misprint}}(h) - u_{h,1}(h)| / \sqrt{|h|} \to +\infty$ as $h \to 0^-$. -/
theorem erratum_innerAvgUh1_blowup {a b₁ b₂ d₂ : ℝ} (ha : a ≠ 0) (hb : b₁ ≠ b₂) (hd : d₂ ≠ 0) :
    Tendsto (fun h : ℝ ↦ |innerAvgUh1 a b₁ d₂ h - innerAvgUh1 a b₂ d₂ h| / Real.sqrt |h|)
      (𝓝[<] 0) atTop := by
  have hIoo : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hneg_gt : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ -h) (𝓝 0) (𝓝 (-0 : ℝ)) :=
      (continuous_neg (G := ℝ)).continuousAt.tendsto
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hh ↦ neg_pos.mpr hh)
  have hlog_sq_sqrt : Tendsto (fun h : ℝ ↦ (Real.log (-h)) ^ 2 * Real.sqrt (-h))
      (𝓝[<] 0) (𝓝 0) := by
    have ht := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 4)).pow 2
    rw [zero_pow (by norm_num)] at ht
    refine (ht.comp hneg_gt).congr' (Eventually.mono hIoo fun h hh ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mul_pow, ← Real.rpow_natCast ((-h) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (neg_pos.mpr hh.2).le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hlog_atBot : Tendsto (fun h : ℝ ↦ Real.log (-h)) (𝓝[<] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hneg_gt
  have hden_ne : ∀ b : ℝ, ∀ᶠ h in 𝓝[<] (0 : ℝ), -a * Real.log (-h) + b ≠ 0 := fun b ↦ by
    rcases lt_or_gt_of_ne ha with _ | _
    · exact ((hlog_atBot.const_mul_atBot (by linarith : 0 < -a)).atBot_add
        (tendsto_const_nhds (x := b))).eventually_ne_atBot 0
    · exact ((hlog_atBot.const_mul_atBot_of_neg (by linarith : -a < 0)).atTop_add
        (tendsto_const_nhds (x := b))).eventually_ne_atTop 0
  have hinv_top : Tendsto (fun h : ℝ ↦ ((Real.log (-h)) ^ 2 * Real.sqrt (-h))⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hlog_sq_sqrt (Eventually.mono hIoo fun h hh ↦ mul_pos (sq_pos_of_neg
        (Real.log_neg (neg_pos.mpr hh.2) (by linarith [hh.1])))
        (Real.sqrt_pos.mpr (neg_pos.mpr hh.2))))
  have hlower : ∀ᶠ h in 𝓝[<] (0 : ℝ),
      (|d₂ * (b₁ - b₂)| / (4 * a ^ 2)) * ((Real.log (-h)) ^ 2 * Real.sqrt (-h))⁻¹ ≤
        |innerAvgUh1 a b₁ d₂ h - innerAvgUh1 a b₂ d₂ h| / Real.sqrt |h| := by
    have h_abs := tendsto_abs_atBot_atTop.comp hlog_atBot
    filter_upwards [eventually_nhdsWithin_of_forall fun _ hh ↦ hh, hden_ne b₁, hden_ne b₂,
      (h_abs.const_mul_atTop (by positivity : 0 < |a| / 2)).eventually_ge_atTop |b₁|,
      (h_abs.const_mul_atTop (by positivity : 0 < |a| / 2)).eventually_ge_atTop |b₂|,
      hlog_atBot.eventually_lt_atBot 0] with h hh hd1 hd2 hb1 hb2 hln
    dsimp only [Function.comp_apply] at hb1 hb2
    rw [abs_of_neg hh, innerAvgUh1_def, innerAvgUh1_def, abs_of_neg hh]
    have hdiff : -d₂ / (-a * Real.log (-h) + b₁) - -d₂ / (-a * Real.log (-h) + b₂) =
        d₂ * (b₁ - b₂) / ((-a * Real.log (-h) + b₁) * (-a * Real.log (-h) + b₂)) := by
      have hd1' : -(a * Real.log (-h)) + b₁ ≠ 0 := by simpa [neg_mul] using hd1
      have hd2' : -(a * Real.log (-h)) + b₂ ≠ 0 := by simpa [neg_mul] using hd2
      simp only [neg_mul]; field_simp [hd1', hd2']; ring
    have hbd : ∀ b : ℝ, |b| ≤ |a| / 2 * |Real.log (-h)| →
        |-a * Real.log (-h) + b| ≤ 2 * |a| * |Real.log (-h)| := fun b hb ↦
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_neg]; linarith [show 0 ≤ |a| * |Real.log (-h)| by positivity])
    have hprod : |-a * Real.log (-h) + b₁| * |-a * Real.log (-h) + b₂| ≤
        4 * a ^ 2 * (Real.log (-h)) ^ 2 :=
      (mul_le_mul (hbd b₁ hb1) (hbd b₂ hb2) (abs_nonneg _) (by positivity)).trans_eq
        (by rw [← sq_abs a, ← sq_abs (Real.log (-h))]; ring)
    have hsq := Real.sqrt_pos.mpr (neg_pos.mpr hh)
    rw [hdiff, abs_div, abs_mul (-a * Real.log (-h) + b₁)]
    calc (|d₂ * (b₁ - b₂)| / (4 * a ^ 2)) * ((Real.log (-h)) ^ 2 * Real.sqrt (-h))⁻¹
        = |d₂ * (b₁ - b₂)| / (4 * a ^ 2 * (Real.log (-h)) ^ 2 * Real.sqrt (-h)) := by
          field_simp [ha, hln.ne, hsq.ne']
      _ ≤ |d₂ * (b₁ - b₂)| / (|-a * Real.log (-h) + b₁| * |-a * Real.log (-h) + b₂| *
            Real.sqrt (-h)) := div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (mul_pos
          (abs_pos.mpr hd1) (abs_pos.mpr hd2)) hsq) (mul_le_mul_of_nonneg_right hprod hsq.le)
      _ = _ := by ring
  exact tendsto_atTop_mono' (𝓝[<] 0) hlower (hinv_top.const_mul_atTop
    (div_pos (abs_pos.mpr (mul_ne_zero hd (sub_ne_zero.mpr hb))) (by positivity)))

/-- Concrete parameter witness (`a = 1, b₁ = 0, b₂ = 1, d₂ = 1`) refuting the inner $u_{h,1}$
$O(\sqrt{|h|})$ bound when the misprinted `b₁` denominator is used in place of `b₂`. -/
theorem erratum_innerAvgUh1_witness :
    Tendsto (fun h : ℝ ↦ |innerAvgUh1 1 0 1 h - innerAvgUh1 1 1 1 h| / Real.sqrt |h|)
      (𝓝[<] 0) atTop ∧ ¬ ∃ C : ℝ, ∀ᶠ h in 𝓝[<] (0 : ℝ),
        |innerAvgUh1 1 0 1 h - innerAvgUh1 1 1 1 h| ≤ C * Real.sqrt |h| := by
  have hblow := erratum_innerAvgUh1_blowup (a := 1) (b₁ := 0) (b₂ := 1) (d₂ := 1)
    one_ne_zero zero_ne_one one_ne_zero
  refine ⟨hblow, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨_, hgt, hle⟩ := ((hblow.eventually_gt_atTop C).and
    (((eventually_nhdsWithin_of_forall fun _ hh ↦ hh).and hC).mono fun _ ⟨hh, hle⟩ ↦
      (div_le_iff₀ (Real.sqrt_pos.mpr (abs_pos.mpr hh.ne))).mpr hle)).exists
  linarith

/-- Exact algebraic discrepancy for the trapezoidal sum misprint carrying an extra factor `a`
on `-a \ln(h_n + \varepsilon \Theta_1)`. -/
theorem erratum_trap_extra_a_discrepancy (a ε Θ₁ Θ₃ h₀ h₁ : ℝ) :
    (a * ((∫ u in h₀..h₁, -2 * Real.log u) - ε * Θ₃ * (-(1 / 2) * Real.log h₀ -
        a * Real.log (h₀ + ε * Θ₁) - (1 / 2) * Real.log h₁))) -
      (a * ((∫ u in h₀..h₁, -2 * Real.log u) - ε * Θ₃ * (-(1 / 2) * Real.log h₀ -
        Real.log (h₀ + ε * Θ₁) - (1 / 2) * Real.log h₁))) =
      a * (a - 1) * ε * Θ₃ * Real.log (h₀ + ε * Θ₁) := by ring
/-- Concrete nonzero witness ($a = 2$) showing that the misprinted trapezoidal bracket disagrees
with the true trapezoidal step. -/
theorem erratum_trap_extra_a_witness :
    (2 * ((∫ u in (1 / 4 : ℝ)..(5 / 4 : ℝ), -2 * Real.log u) - (1 / 4 : ℝ) * 1 *
        (-(1 / 2) * Real.log (1 / 4) - 2 * Real.log (1 / 4 + 1 / 4 * 1) -
          (1 / 2) * Real.log (5 / 4)))) ≠
      (2 * ((∫ u in (1 / 4 : ℝ)..(5 / 4 : ℝ), -2 * Real.log u) - (1 / 4 : ℝ) * 1 *
        (-(1 / 2) * Real.log (1 / 4) - Real.log (1 / 4 + 1 / 4 * 1) -
          (1 / 2) * Real.log (5 / 4)))) := by
  intro heq; have hsub := erratum_trap_extra_a_discrepancy 2 (1 / 4) 1 1 (1 / 4) (5 / 4)
  rw [heq, sub_self] at hsub
  linarith [show 2 * (2 - 1) * (1 / 4 : ℝ) * 1 * Real.log (1 / 4 + 1 / 4 * 1) < 0 by
    nlinarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 4 + 1 / 4 * 1) (by norm_num)] ]

/-- Concrete counterexample on `slowFastDuffingSystem` at $z = 0$ refuting the two-DOF slow
vector field misprint $f_{z,C} = (-\partial_x h_C, \partial_x h_C)$. -/
theorem erratum_slowFast_fzSaddle_witness :
    let dxHC := fderiv ℝ slowFastDuffingSystem.saddleEnergy 0 (WithLp.toLp 2 ![0, 1])
    let misprinted : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-dxHC, dxHC]
    let gradS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![fderiv ℝ slowFastArea 0 (WithLp.toLp 2 ![1, 0]),
        fderiv ℝ slowFastArea 0 (WithLp.toLp 2 ![0, 1])]
    misprinted = WithLp.toLp 2 ![-1, 1] ∧ misprinted ≠ slowFastDuffingSystem.fzSaddle 0 ∧
      ⟪gradS, misprinted⟫_ℝ = 0 ∧ ⟪gradS, slowFastDuffingSystem.fzSaddle 0⟫_ℝ = 2 * Real.sqrt 2 ∧
      ⟪gradS, slowFastDuffingSystem.fzSaddle 0⟫_ℝ =
        slowFastPoisson slowFastArea slowFastDuffingSystem.saddleEnergy 0 ∧
      (0 : ℝ) ≠ 2 * Real.sqrt 2 := by
  have hdx : fderiv ℝ slowFastDuffingSystem.saddleEnergy 0 (WithLp.toLp 2 ![0, 1]) = 1 := by
    rw [(hasFDerivAt_slowFastSaddleEnergy 0).fderiv]; simp
  have hS := (hasFDerivAt_slowFastArea (z := 0) (by simp)).fderiv
  have hSy : fderiv ℝ slowFastArea 0 (WithLp.toLp 2 ![1, 0]) = 2 * Real.sqrt 2 := by rw [hS]; simp
  have hSx : fderiv ℝ slowFastArea 0 (WithLp.toLp 2 ![0, 1]) = 2 * Real.sqrt 2 := by rw [hS]; simp
  refine ⟨by dsimp only; rw [hdx], ?_, ?_, ?_, ?_, (by positivity : (0 : ℝ) < 2 * Real.sqrt 2).ne⟩
    <;> dsimp only
  · rw [hdx, slowFastDuffingSystem_fzSaddle]
    intro heq; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq; norm_num at h1
  all_goals rw [EuclideanSpace.inner_eq_star_dotProduct]
  · rw [hdx, hSy, hSx]; simp [dotProduct, Fin.sum_univ_two]
  · rw [hSy, hSx, slowFastDuffingSystem_fzSaddle]; simp [dotProduct, Fin.sum_univ_two]; ring
  · rw [hSy, hSx, slowFastDuffingSystem_fzSaddle,
      (slowFastPoisson_area_saddleEnergy (z := 0) (by simp)).1]
    simp [dotProduct, Fin.sum_univ_two]; ring

end SourceErrata

end Papers.arxiv_2306_05765
