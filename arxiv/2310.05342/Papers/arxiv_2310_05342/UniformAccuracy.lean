module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.Stability
public import Papers.arxiv_2310_05342.Regularity
public import Papers.arxiv_2310_05342.Applications

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform Accuracy of IMEX-BDF Fourier-Galerkin Schemes

Uniform-in-$\varepsilon$ truncation error and global $L^2$ error estimates of fully discretized
$q$-step $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin spectral schemes ($1 \le q \le 4$) for
canonical linear hyperbolic relaxation systems under standard Lean axioms, together with a
concrete counterexample on the linearized Grad moment system refuting the un-squared stiff initial
error norm.

## Main declarations

* `Papers.arxiv_2310_05342.IsType1InitialData`, `Papers.arxiv_2310_05342.IsType2InitialData`,
  `Papers.arxiv_2310_05342.IsAdmissibleInitialData`: well-prepared and post-initial-layer
  Sobolev initial data classes.
* `Papers.arxiv_2310_05342.imexBdfTruncationError`,
  `Papers.arxiv_2310_05342.imexBdf_truncation_error_bound`,
  `Papers.arxiv_2310_05342.imexBdf_truncation_error_bound_type1`,
  `Papers.arxiv_2310_05342.imexBdf_truncation_error_bound_type2`: uniform
  $\mathcal{O}(\Delta t^{q+1})$ $L^2$ truncation error estimate.
* `Papers.arxiv_2310_05342.imexBdfInitError`,
  `Papers.arxiv_2310_05342.imexBdf_uniform_accuracy`,
  `Papers.arxiv_2310_05342.imexBdf_uniform_accuracy_type1`,
  `Papers.arxiv_2310_05342.imexBdf_uniform_accuracy_type2`,
  `Papers.arxiv_2310_05342.imexBdf_uniform_accuracy_unsquared_counterexample`: uniform $q$-th
  order $L^2$ accuracy under $\Delta t \le c_{\mathrm{CFL}} / N^2$ and Grad counterexample to the
  un-squared stiff initial norm.

## Source correspondence

* `arXiv:2310.05342v1`, Subsection `\label{subsec:uniform-accuracy}` (`main.tex` lines 768–961):
  initial data classes (`main.tex` lines 774–791), `\label{lemma-truncation}` (`main.tex` lines
  793–875), and `\label{thm:uniform-accuracy}` (`main.tex` lines 877–961).

## Formalization Notes

* In `arXiv:2310.05342v1`, `\label{thm:uniform-accuracy}` (`main.tex` line 887), the display
  formula for $e_{\mathrm{init}}$ omits the exponent $2$ on $\|W(\cdot, t_i) - W_N^i\|$, whereas
  the proof uses $(1 + \Delta t / \varepsilon) \|\delta W^i\|^2$ (`main.tex` line 958);
  `imexBdf_uniform_accuracy_unsquared_counterexample` refutes the un-squared formula on the
  $6 \times 6$ Grad system and `imexBdfInitError` includes the square.
-/

public section

open Matrix WithLp MeasureTheory Set intervalIntegral

namespace Papers.arxiv_2310_05342

local notation:max "Vec[" d "]" => EuclideanSpace ℝ (Fin d)
local notation:max "Field[" d "]" => ℝ → EuclideanSpace ℝ (Fin d)

/-! ### Initial Data Classes and IMEX-BDF Truncation Error -/

/-- Well-prepared initial data class for $q$-step $\mathrm{IMEX\text{-}BDF}$ schemes starting at
$T_0 \ge 0$, requiring uniform spatial Sobolev bounds on $\partial_t^{q+1} U(\cdot, 0)$ in $H^1$
and $\partial_t^q U(\cdot, 0)$ in $H^2$. -/
def IsType1InitialData {n : ℕ} (q : ℕ) (C₀ T₀ : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ T₀ ∧
    periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U 0) +
      periodicSobolevNorm 2 (mixedSpaceTimeDeriv q 0 U 0) ≤ C₀

theorem isType1InitialData_def {n : ℕ} (q : ℕ) (C₀ T₀ : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsType1InitialData q C₀ T₀ U =
      (0 ≤ T₀ ∧ periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U 0) +
        periodicSobolevNorm 2 (mixedSpaceTimeDeriv q 0 U 0) ≤ C₀) := by rfl

@[simp, grind =] theorem isType1InitialData_iff {n : ℕ} (q : ℕ) (C₀ T₀ : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsType1InitialData q C₀ T₀ U ↔
      0 ≤ T₀ ∧ periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U 0) +
        periodicSobolevNorm 2 (mixedSpaceTimeDeriv q 0 U 0) ≤ C₀ := by rfl

/-- General $H^{q+2}$ initial data class for $q$-step $\mathrm{IMEX\text{-}BDF}$ schemes applied
after the initial relaxation layer
$T_0 \ge \max(0, 2 \delta_0^{-1} (q + 2) \varepsilon \log(1 / \varepsilon))$. -/
def IsType2InitialData {n r : ℕ} (hr_pos : 0 < r) {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef) (q : ℕ) (C₀ ε T₀ : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ T₀ ∧
    2 * (dampingConst hr_pos hA₀₂ hM)⁻¹ * ((q + 2 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ ∧
    periodicSobolevNorm (q + 2) (U 0) ≤ C₀

theorem isType2InitialData_def {n r : ℕ} (hr_pos : 0 < r) {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef) (q : ℕ) (C₀ ε T₀ : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsType2InitialData hr_pos hA₀₂ hM q C₀ ε T₀ U =
      (0 ≤ T₀ ∧
        2 * (dampingConst hr_pos hA₀₂ hM)⁻¹ * ((q + 2 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ ∧
        periodicSobolevNorm (q + 2) (U 0) ≤ C₀) := by rfl

@[simp, grind =] theorem isType2InitialData_iff {n r : ℕ} (hr_pos : 0 < r)
    {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ} (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef)
    (q : ℕ) (C₀ ε T₀ : ℝ) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsType2InitialData hr_pos hA₀₂ hM q C₀ ε T₀ U ↔
      0 ≤ T₀ ∧
        2 * (dampingConst hr_pos hA₀₂ hM)⁻¹ * ((q + 2 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ ∧
        periodicSobolevNorm (q + 2) (U 0) ≤ C₀ := by rfl

/-- Disjunction of the well-prepared and post-initial-layer initial data classes for uniform
$q$-th order $\mathrm{IMEX\text{-}BDF}$ accuracy. -/
def IsAdmissibleInitialData {n r : ℕ} (hr_pos : 0 < r) {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef) (q : ℕ) (C₀ ε T₀ : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsType1InitialData q C₀ T₀ U ∨ IsType2InitialData hr_pos hA₀₂ hM q C₀ ε T₀ U

theorem isAdmissibleInitialData_def {n r : ℕ} (hr_pos : 0 < r)
    {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ} (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef)
    (q : ℕ) (C₀ ε T₀ : ℝ) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleInitialData hr_pos hA₀₂ hM q C₀ ε T₀ U =
      (IsType1InitialData q C₀ T₀ U ∨ IsType2InitialData hr_pos hA₀₂ hM q C₀ ε T₀ U) := by rfl

@[simp, grind =] theorem isAdmissibleInitialData_iff {n r : ℕ} (hr_pos : 0 < r)
    {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ} (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef)
    (q : ℕ) (C₀ ε T₀ : ℝ) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleInitialData hr_pos hA₀₂ hM q C₀ ε T₀ U ↔
      IsType1InitialData q C₀ T₀ U ∨ IsType2InitialData hr_pos hA₀₂ hM q C₀ ε T₀ U := by rfl

/-- Spatial-temporal local truncation error $R_U^m(x)$ of the $q$-step $\mathrm{IMEX\text{-}BDF}$
scheme evaluated on a space-time field $U$ starting at time $T_0$ with step $\Delta t$. -/
noncomputable def imexBdfTruncationError (q : ℕ) (T₀ dt ε : ℝ) {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n))
    (m : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (∑ i : Fin (q + 1), imexBdfAlpha q i • U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt) x) +
    dt • Matrix.toEuclideanLin A
      (∑ i : Fin q, imexBdfGamma q i • deriv (U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt)) x) -
    (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U (T₀ + ((m + q : ℕ) : ℝ) * dt) x)

theorem imexBdfTruncationError_def (q : ℕ) (T₀ dt ε : ℝ) {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    imexBdfTruncationError q T₀ dt ε A Q U = fun m x ↦
      (∑ i : Fin (q + 1), imexBdfAlpha q i • U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt) x) +
        dt • Matrix.toEuclideanLin A
          (∑ i : Fin q, imexBdfGamma q i • deriv (U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt)) x) -
        (imexBdfBeta q * dt / ε) •
          Matrix.toEuclideanLin Q (U (T₀ + ((m + q : ℕ) : ℝ) * dt) x) := by rfl

@[simp, grind =] theorem imexBdfTruncationError_apply (q : ℕ) (T₀ dt ε : ℝ) {n : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℝ) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (m : ℕ) (x : ℝ) :
    imexBdfTruncationError q T₀ dt ε A Q U m x =
      (∑ i : Fin (q + 1), imexBdfAlpha q i • U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt) x) +
        dt • Matrix.toEuclideanLin A
          (∑ i : Fin q, imexBdfGamma q i • deriv (U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt)) x) -
        (imexBdfBeta q * dt / ε) •
          Matrix.toEuclideanLin Q (U (T₀ + ((m + q : ℕ) : ℝ) * dt) x) := by rfl

section TruncationError

private lemma deriv_timeDeriv_eq_of_contDiff {d : ℕ} {U : ℝ → Field[d]}
    (hU : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry U)) (t x : ℝ) :
    deriv (timeDeriv U t) x = timeDeriv (fun τ ↦ deriv (U τ)) t x := by
  set F := Function.uncurry U
  have hDF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hDF_diff := (hDF.differentiable (by simp) (t, x)).hasFDerivAt
  let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have ht_eq (τ y : ℝ) : timeDeriv U τ y = fderiv ℝ F (τ, y) e₁ := by
    rw [timeDeriv_apply]
    have hγ : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
    exact (((hU.differentiable (by simp) (τ, y)).hasFDerivAt).comp_hasDerivAt τ hγ).deriv
  have hx_eq (τ y : ℝ) : deriv (U τ) y = fderiv ℝ F (τ, y) e₂ := by
    have hγ : HasDerivAt (fun z : ℝ ↦ (τ, z)) (0, 1) y :=
      (hasDerivAt_const y τ).prodMk (hasDerivAt_id y)
    exact (((hU.differentiable (by simp) (τ, y)).hasFDerivAt).comp_hasDerivAt y hγ).deriv
  have hγ₁ : HasDerivAt (fun y : ℝ ↦ (t, y)) e₂ x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have hγ₂ : HasDerivAt (fun τ : ℝ ↦ (τ, x)) e₁ t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h₁ : HasDerivAt (timeDeriv U t) (fderiv ℝ (fderiv ℝ F) (t, x) e₂ e₁) x := by
    rw [show timeDeriv U t = fun y ↦ (ContinuousLinearMap.apply ℝ Vec[d] e₁) (fderiv ℝ F (t, y))
      from funext (ht_eq t)]
    exact (ContinuousLinearMap.apply ℝ Vec[d] e₁).hasFDerivAt.comp_hasDerivAt x
      (hDF_diff.comp_hasDerivAt x hγ₁)
  have h₂ : HasDerivAt (fun τ ↦ deriv (U τ) x) (fderiv ℝ (fderiv ℝ F) (t, x) e₁ e₂) t := by
    rw [show (fun τ ↦ deriv (U τ) x) =
      fun τ ↦ (ContinuousLinearMap.apply ℝ Vec[d] e₂) (fderiv ℝ F (τ, x))
      from funext fun τ ↦ hx_eq τ x]
    exact (ContinuousLinearMap.apply ℝ Vec[d] e₂).hasFDerivAt.comp_hasDerivAt t
      (hDF_diff.comp_hasDerivAt t hγ₂)
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hsym : IsSymmSndFDerivAt ℝ F (t, x) :=
    (hU.contDiffAt.of_le hle2).isSymmSndFDerivAt (by simp)
  rw [h₁.deriv, timeDeriv_apply, h₂.deriv, hsym.eq e₂ e₁]

private lemma iteratedDeriv_spaceDeriv_eq_mixed {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {U : ℝ → Field[n]} (hU : IsRelaxationPdeSol A Q ε U) (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun τ ↦ deriv (U τ) x) t = mixedSpaceTimeDeriv k 1 U t x := by
  induction k generalizing U with
  | zero => rw [iteratedDeriv_zero, mixedSpaceTimeDeriv_zero_left, iteratedDeriv_one]
  | succ k ih =>
    have hcd := ((isRelaxationPdeSol_iff _ _ _ _).mp hU).1
    have hd : deriv (fun τ ↦ deriv (U τ) x) = fun τ ↦ deriv (timeDeriv U τ) x := by
      ext τ; rw [← timeDeriv_apply (fun s ↦ deriv (U s)) τ x, ← deriv_timeDeriv_eq_of_contDiff hcd]
    rw [iteratedDeriv_succ', hd, ih hU.timeDeriv, ← mixedSpaceTimeDeriv_succ_left]

private lemma isPeriodicSmooth_truncationError {n : ℕ} (q : ℕ) (T₀ dt ε : ℝ)
    (A Q : Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Field[n]}
    (hU : IsRelaxationPdeSol A Q ε U) (m : ℕ) :
    IsPeriodicSmooth (imexBdfTruncationError q T₀ dt ε A Q U m) := by
  rw [show imexBdfTruncationError q T₀ dt ε A Q U m =
      (fun x ↦ ∑ i : Fin (q + 1), imexBdfAlpha q i • U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt) x) +
        dt • (fun x ↦ Matrix.toEuclideanLin A
          (∑ i : Fin q, imexBdfGamma q i • deriv (U (T₀ + ((m + i.1 : ℕ) : ℝ) * dt)) x)) -
        (imexBdfBeta q * dt / ε) •
          fun x ↦ Matrix.toEuclideanLin Q (U (T₀ + ((m + q : ℕ) : ℝ) * dt) x)
    by ext x; simp [imexBdfTruncationError_apply]]
  exact ((IsPeriodicSmooth.sum Finset.univ fun _ _ ↦ (hU.isPeriodicSmooth _).smul _).add
    (((IsPeriodicSmooth.sum Finset.univ fun _ _ ↦
      (hU.isPeriodicSmooth _).deriv.smul _).toEuclideanLin A).smul dt)).sub
    (((hU.isPeriodicSmooth _).toEuclideanLin Q).smul _)

private lemma truncationError_eq_defects {n : ℕ} (q : ℕ) (T₀ dt ε : ℝ)
    (A Q : Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Field[n]}
    (hU : IsRelaxationPdeSol A Q ε U) (m : ℕ) (x : ℝ) :
    let t_m := T₀ + (m : ℝ) * dt
    imexBdfTruncationError q T₀ dt ε A Q U m x =
      ((∑ i : Fin (q + 1), imexBdfAlpha q i • U (t_m + (i.1 : ℝ) * dt) x) -
        (imexBdfBeta q * dt) • deriv (fun τ ↦ U τ x) (t_m + (q : ℝ) * dt)) +
      Matrix.toEuclideanLin A
        (dt • (∑ i : Fin q, imexBdfGamma q i • deriv (U (t_m + (i.1 : ℝ) * dt)) x) -
          (imexBdfBeta q * dt) • deriv (U (t_m + (q : ℝ) * dt)) x) := by
  intro t_m
  have ht_shift (k : ℕ) : T₀ + ((m + k : ℕ) : ℝ) * dt = t_m + (k : ℝ) * dt := by
    dsimp [t_m]; push_cast; ring
  have hscale := congrArg (fun v ↦ (imexBdfBeta q * dt) • v)
    (((isRelaxationPdeSol_iff A Q ε U).mp hU).2.2 (t_m + (q : ℝ) * dt) x)
  rw [smul_add, smul_smul, mul_one_div, timeDeriv_apply] at hscale
  rw [imexBdfTruncationError_apply]; simp_rw [ht_shift]
  rw [map_sub, map_smul, map_smul, ← hscale]; abel

private lemma admissible_deriv_sup_bounds {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (hC₀ : 0 ≤ C₀) :
    ∃ M > 0, ∀ {ε T₀ : ℝ} {U : ℝ → Field[n]}, 0 < ε →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsAdmissibleInitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      ∀ {t : ℝ}, T₀ ≤ t → ∀ x : ℝ,
        ‖mixedSpaceTimeDeriv (q + 1) 0 U t x‖ ≤ M ∧ ‖mixedSpaceTimeDeriv q 1 U t x‖ ≤ M := by
  obtain ⟨C₁, hC₁_pos, hHs1⟩ := relaxation_pde_regularity_hs h 1
  obtain ⟨C₂, hC₂_pos, hHs2⟩ := relaxation_pde_regularity_hs h 2
  obtain ⟨C_mix, hCm_pos, hMix⟩ := relaxation_pde_regularity_mixed h (q + 2)
  set K_sob := Real.sqrt (1 + 4 * Real.pi ^ 2)
  have hK_pos : 0 < K_sob := Real.sqrt_pos.mpr (by positivity)
  let B_sob : ℝ := max (Real.sqrt C₁ * C₀)
    (max (Real.sqrt C₂ * C₀) (Real.sqrt (2 * C_mix) * C₀))
  have hB_nn : 0 ≤ B_sob := le_trans (mul_nonneg (Real.sqrt_nonneg _) hC₀) (le_max_left _ _)
  let M : ℝ := K_sob * B_sob + 1
  refine ⟨M, by positivity, fun {ε T₀ U} hε hU hAdm {t} htT₀ x ↦ ?_⟩
  have hH1 : periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U t) ≤ B_sob ∧
      periodicSobolevNorm 1 (mixedSpaceTimeDeriv q 1 U t) ≤ B_sob := by
    rcases (isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mp hAdm with hT1 | hT2
    · rcases (isType1InitialData_iff _ _ _ _).mp hT1 with ⟨hT₀_nn, hsum⟩
      have ht_nn : 0 ≤ t := hT₀_nn.trans htT₀
      have h0_a : periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U 0) ≤ C₀ :=
        by linarith [periodicSobolevNorm_nonneg 2 (mixedSpaceTimeDeriv q 0 U 0)]
      have h0_b : periodicSobolevNorm 2 (mixedSpaceTimeDeriv q 0 U 0) ≤ C₀ :=
        by linarith [periodicSobolevNorm_nonneg 1 (mixedSpaceTimeDeriv (q + 1) 0 U 0)]
      have ha_sq : periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U t) ^ 2 ≤
          (Real.sqrt C₁ * C₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₁_pos.le]
        exact (hHs1 hε (hU.mixedSpaceTimeDeriv (q + 1) 0) ht_nn).trans
          (mul_le_mul_of_nonneg_left
            (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) hC₀ |>.mpr h0_a) hC₁_pos.le)
      have hb_sq : periodicSobolevNorm 2 (mixedSpaceTimeDeriv q 0 U t) ^ 2 ≤
          (Real.sqrt C₂ * C₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₂_pos.le]
        exact (hHs2 hε (hU.mixedSpaceTimeDeriv q 0) ht_nn).trans
          (mul_le_mul_of_nonneg_left
            (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) hC₀ |>.mpr h0_b) hC₂_pos.le)
      have ha := (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (by positivity)).mp ha_sq
      have hb2 := (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (by positivity)).mp hb_sq
      have hb : periodicSobolevNorm 1 (mixedSpaceTimeDeriv q 1 U t) ≤ Real.sqrt C₂ * C₀ := by
        rw [mixedSpaceTimeDeriv_succ_right q 0 U t]
        exact (periodicSobolevNorm_deriv_le 1 _).trans hb2
      exact ⟨ha.trans (le_max_left _ _), hb.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · rcases (isType2InitialData_iff _ _ _ _ _ _ _ _).mp hT2 with ⟨hT₀_nn, hLayer, hU0_le⟩
      have ht_nn : 0 ≤ t := hT₀_nn.trans htT₀
      have ht_lay := hLayer.trans htT₀
      have hU0_sq := sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) hC₀ |>.mpr hU0_le
      have h_m (r₁ r₂ : ℕ) (hr : r₁ + r₂ ≤ q + 2) :
          periodicL2Norm (mixedSpaceTimeDeriv r₁ r₂ U t) ^ 2 ≤ C_mix * C₀ ^ 2 :=
        (hMix hε hU hr ht_nn ht_lay).trans (mul_le_mul_of_nonneg_left hU0_sq hCm_pos.le)
      have ha_sq : periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U t) ^ 2 ≤
          (Real.sqrt (2 * C_mix) * C₀) ^ 2 := by
        rw [periodicSobolevNorm_sq, Finset.sum_range_succ, Finset.sum_range_one,
          iteratedDeriv_zero, iteratedDeriv_one, ← mixedSpaceTimeDeriv_succ_right,
          mul_pow, Real.sq_sqrt (by positivity)]
        linarith [h_m (q + 1) 0 (by omega), h_m (q + 1) 1 (by omega)]
      have hb_sq : periodicSobolevNorm 1 (mixedSpaceTimeDeriv q 1 U t) ^ 2 ≤
          (Real.sqrt (2 * C_mix) * C₀) ^ 2 := by
        rw [periodicSobolevNorm_sq, Finset.sum_range_succ, Finset.sum_range_one,
          iteratedDeriv_zero, iteratedDeriv_one, ← mixedSpaceTimeDeriv_succ_right,
          mul_pow, Real.sq_sqrt (by positivity)]
        linarith [h_m q 1 (by omega), h_m q 2 (by omega)]
      have ha := (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (by positivity)).mp ha_sq
      have hb := (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (by positivity)).mp hb_sq
      exact ⟨ha.trans ((le_max_right _ _).trans (le_max_right _ _)),
        hb.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hlinf_a := (norm_apply_le_periodicSobolevNorm_one
    ((hU.mixedSpaceTimeDeriv (q + 1) 0).isPeriodicSmooth t) x).trans
    (mul_le_mul_of_nonneg_left hH1.1 hK_pos.le)
  have hlinf_b := (norm_apply_le_periodicSobolevNorm_one
    ((hU.mixedSpaceTimeDeriv q 1).isPeriodicSmooth t) x).trans
    (mul_le_mul_of_nonneg_left hH1.2 hK_pos.le)
  exact ⟨by dsimp [M, K_sob] at *; linarith, by dsimp [M, K_sob] at *; linarith⟩

/-- Uniform-in-$\varepsilon$ spatial $L^2$ truncation error estimate
$\|R_U^m\| \le C (\Delta t)^{q+1}$ for $1 \le q \le 4$ under either admissible initial data
class. -/
theorem imexBdf_truncation_error_bound {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ dt →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsAdmissibleInitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      ∀ m : ℕ,
        periodicL2Norm
          (imexBdfTruncationError q T₀ dt ε A (lowerRightBlock hr_le S_hat) U m) ≤
            C * dt ^ (q + 1) := by
  obtain ⟨M, hM_pos, hSup⟩ := admissible_deriv_sup_bounds (q := q) h hC₀
  obtain ⟨C_imp, hCi_pos, hImp⟩ := exists_imexBdf_implicit_defect_bound hq1 hq4
  obtain ⟨C_exp, hCe_pos, hExp⟩ := exists_imexBdf_explicit_defect_bound hq1 hq4
  set LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let C_tot : ℝ := (C_imp + ‖LA‖ * C_exp) * M + 1
  refine ⟨C_tot, by positivity, fun {ε T₀ dt U} hε hdt hU hAdm m ↦ ?_⟩
  set Q := lowerRightBlock hr_le S_hat; set t_m := T₀ + (m : ℝ) * dt
  have ht_m_ge : T₀ ≤ t_m := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hdt)
  have hU_cd := ((isRelaxationPdeSol_iff A Q ε U).mp hU).1
  have hUx_cd := ((isRelaxationPdeSol_iff A Q ε (fun τ ↦ deriv (U τ))).mp hU.spaceDeriv).1
  refine periodicL2Norm_le_of_norm_le
    (isPeriodicSmooth_truncationError q T₀ dt ε A Q hU m).continuous (by positivity) fun x ↦ ?_
  rw [truncationError_eq_defects q T₀ dt ε A Q hU m x]
  have hu_cd : ContDiff ℝ (q + 1 : ℕ) (fun τ ↦ U τ x) :=
    (hU_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hv_cd : ContDiff ℝ (q : ℕ) (fun τ ↦ deriv (U τ) x) :=
    (hUx_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hb_imp := hImp (fun τ ↦ U τ x) t_m dt M hu_cd hdt fun τ hτ ↦ by
    rw [← congrFun (mixedSpaceTimeDeriv_zero_right (q + 1) U τ) x]
    exact (hSup hε hU hAdm (ht_m_ge.trans hτ.1) x).1
  have hb_exp := hExp (fun τ ↦ deriv (U τ) x) t_m dt M hv_cd hdt fun τ hτ ↦ by
    rw [iteratedDeriv_spaceDeriv_eq_mixed hU q τ x]
    exact (hSup hε hU hAdm (ht_m_ge.trans hτ.1) x).2
  set d₁ := (∑ i : Fin (q + 1), imexBdfAlpha q i • U (t_m + (i.1 : ℝ) * dt) x) -
    (imexBdfBeta q * dt) • deriv (fun τ ↦ U τ x) (t_m + (q : ℝ) * dt)
  set d₂ := dt • (∑ i : Fin q, imexBdfGamma q i • deriv (U (t_m + (i.1 : ℝ) * dt)) x) -
    (imexBdfBeta q * dt) • deriv (U (t_m + (q : ℝ) * dt)) x
  calc
    ‖d₁ + Matrix.toEuclideanLin A d₂‖
        ≤ ‖d₁‖ + ‖Matrix.toEuclideanLin A d₂‖ := norm_add_le _ _
    _ ≤ C_imp * M * dt ^ (q + 1) + ‖LA‖ * (C_exp * M * dt ^ (q + 1)) :=
          add_le_add hb_imp ((LA.le_opNorm d₂).trans
            (mul_le_mul_of_nonneg_left hb_exp (norm_nonneg LA)))
    _ = ((C_imp + ‖LA‖ * C_exp) * M) * dt ^ (q + 1) := by ring
    _ ≤ C_tot * dt ^ (q + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) (pow_nonneg hdt (q + 1))

/-- Specialization of `imexBdf_truncation_error_bound` to well-prepared (`IsType1InitialData`)
initial data starting at $T_0 \ge 0$. -/
theorem imexBdf_truncation_error_bound_type1 {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ dt →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsType1InitialData q C₀ T₀ U →
      ∀ m : ℕ, periodicL2Norm
        (imexBdfTruncationError q T₀ dt ε A (lowerRightBlock hr_le S_hat) U m) ≤
          C * dt ^ (q + 1) := by
  obtain ⟨C, hC_pos, hB⟩ := imexBdf_truncation_error_bound h hq1 hq4 hC₀
  exact ⟨C, hC_pos, fun hε hdt hU hT1 ↦
    hB hε hdt hU ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inl hT1))⟩

/-- Specialization of `imexBdf_truncation_error_bound` to general $H^{q+2}$
(`IsType2InitialData`) initial data after the initial layer. -/
theorem imexBdf_truncation_error_bound_type2 {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ} {C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ dt →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsType2InitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      ∀ m : ℕ, periodicL2Norm
        (imexBdfTruncationError q T₀ dt ε A (lowerRightBlock hr_le S_hat) U m) ≤
          C * dt ^ (q + 1) := by
  obtain ⟨C, hC_pos, hB⟩ := imexBdf_truncation_error_bound h hq1 hq4 hC₀
  exact ⟨C, hC_pos, fun hε hdt hU hT2 ↦
    hB hε hdt hU ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inr hT2))⟩

end TruncationError

/-! ### Uniform $q$-th Order Accuracy and Un-Squared Initial Error Counterexample -/

/-- Multistep initial error functional
$e_{\mathrm{init}} = \sum_{i=0}^{q-1} \bigl(\|V(t_i) - V_N^i\|^2 +
(1 + \Delta t / \varepsilon) \|W(t_i) - W_N^i\|^2\bigr)$ across the first $q$ starting levels. -/
noncomputable def imexBdfInitError {n r : ℕ} (hr_le : r ≤ n) (q : ℕ) (T₀ dt ε : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin q,
    (periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
      (1 + dt / ε) *
        periodicL2Norm (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2)

theorem imexBdfInitError_def {n r : ℕ} (hr_le : r ≤ n) (q : ℕ) (T₀ dt ε : ℝ) :
    imexBdfInitError hr_le q T₀ dt ε = fun U U_N ↦
      ∑ i : Fin q,
        (periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
          (1 + dt / ε) * periodicL2Norm
            (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2) := by rfl

@[simp, grind =] theorem imexBdfInitError_apply {n r : ℕ} (hr_le : r ≤ n) (q : ℕ) (T₀ dt ε : ℝ)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) :
    imexBdfInitError hr_le q T₀ dt ε U U_N =
      ∑ i : Fin q,
        (periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
          (1 + dt / ε) * periodicL2Norm
            (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2) := by rfl

section UniformAccuracyTheorem

private lemma projected_error_isResidueSol {n q N : ℕ} (T₀ dt ε : ℝ)
    (A Q : Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Field[n]} {U_N : ℕ → Field[n]}
    (hU : IsRelaxationPdeSol A Q ε U) (hUN : IsImexBdfSpectralSol q N dt ε A Q U_N) :
    IsImexBdfSpectralResidueSol q N dt ε A Q
      (fun k ↦ fourierProj N (imexBdfTruncationError q T₀ dt ε A Q U k))
      (fun k ↦ fourierProj N (U (T₀ + (k : ℝ) * dt)) - U_N k) := by
  rcases (isImexBdfSpectralSol_iff q N dt ε A Q U_N).mp hUN with ⟨hUN_poly, hUN_eq⟩
  let P_U : ℕ → Field[n] := fun k ↦ fourierProj N (U (T₀ + (k : ℝ) * dt))
  have hPU_poly (k : ℕ) : IsTrigPoly N (P_U k) := isTrigPoly_fourierProj N _
  rw [isImexBdfSpectralResidueSol_iff]
  refine ⟨fun k ↦ (hPU_poly k).sub (hUN_poly k), fun k x ↦ ?_⟩
  have hps (j : ℕ) : IsPeriodicSmooth (U (T₀ + ((k + j : ℕ) : ℝ) * dt)) := hU.isPeriodicSmooth _
  let s₁ : Field[n] := fun y ↦
    ∑ i : Fin (q + 1), imexBdfAlpha q i • U (T₀ + ((k + i.1 : ℕ) : ℝ) * dt) y
  let sg : Field[n] := fun y ↦
    ∑ i : Fin q, imexBdfGamma q i • deriv (U (T₀ + ((k + i.1 : ℕ) : ℝ) * dt)) y
  let s₂ : Field[n] := dt • fun y ↦ Matrix.toEuclideanLin A (sg y)
  let s₃ : Field[n] :=
    (imexBdfBeta q * dt / ε) • fun y ↦ Matrix.toEuclideanLin Q (U (T₀ + ((k + q : ℕ) : ℝ) * dt) y)
  have hs₁_c : Continuous s₁ :=
    (IsPeriodicSmooth.sum Finset.univ fun i _ ↦ (hps i.1).smul _).continuous
  have hsg_c : Continuous sg :=
    (IsPeriodicSmooth.sum Finset.univ fun i _ ↦ (hps i.1).deriv.smul _).continuous
  have hs₂_c : Continuous s₂ :=
    (((IsPeriodicSmooth.sum Finset.univ fun i _ ↦ (hps i.1).deriv.smul _).toEuclideanLin A).smul
      dt).continuous
  have hs₃_c : Continuous s₃ := (((hps q).toEuclideanLin Q).smul _).continuous
  have hR_eq : imexBdfTruncationError q T₀ dt ε A Q U k = s₁ + s₂ - s₃ := by
    ext y; simp [imexBdfTruncationError_apply, s₁, s₂, sg, s₃]
  have hPs₁ : fourierProj N s₁ x = ∑ i : Fin (q + 1), imexBdfAlpha q i • P_U (k + i.1) x := by
    rw [congrFun (fourierProj_sum N Finset.univ fun i _ ↦ ((hps i.1).smul _).continuous) x]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change fourierProj N (imexBdfAlpha q i • U (T₀ + ((k + i.1 : ℕ) : ℝ) * dt)) x = _
      rw [fourierProj_smul, Pi.smul_apply]
  have hPs₂ : fourierProj N s₂ x = dt • Matrix.toEuclideanLin A
      (∑ i : Fin q, imexBdfGamma q i • deriv (P_U (k + i.1)) x) := by
    dsimp [s₂]
    rw [fourierProj_smul, Pi.smul_apply, congrFun (fourierProj_toEuclideanLin N A hsg_c) x,
      congrFun (fourierProj_sum N Finset.univ fun i _ ↦ ((hps i.1).deriv.smul _).continuous) x]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change fourierProj N (imexBdfGamma q i • deriv (U (T₀ + ((k + i.1 : ℕ) : ℝ) * dt))) x = _
    rw [fourierProj_smul, Pi.smul_apply, deriv_fourierProj N (hps i.1)]
  have hPs₃ : fourierProj N s₃ x =
      (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (P_U (k + q) x) := by
    dsimp [s₃]
    rw [fourierProj_smul, Pi.smul_apply,
      congrFun (fourierProj_toEuclideanLin N Q (hps q).continuous) x]
  have hPR : fourierProj N (imexBdfTruncationError q T₀ dt ε A Q U k) x =
      (∑ i : Fin (q + 1), imexBdfAlpha q i • P_U (k + i.1) x) +
        dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (P_U (k + i.1)) x) -
        (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (P_U (k + q) x) := by
    rw [hR_eq, fourierProj_sub N (hs₁_c.add hs₂_c) hs₃_c, fourierProj_add N hs₁_c hs₂_c,
      Pi.sub_apply, Pi.add_apply, hPs₁, hPs₂, hPs₃]
  have hderiv_sub (i : Fin q) :
      deriv (fourierProj N (U (T₀ + ((k + i.1 : ℕ) : ℝ) * dt)) - U_N (k + i.1)) x =
        deriv (P_U (k + i.1)) x - deriv (U_N (k + i.1)) x :=
    deriv_sub ((hPU_poly (k + i.1)).isPeriodicSmooth.differentiable x)
      ((hUN_poly (k + i.1)).isPeriodicSmooth.differentiable x)
  rw [hPR]
  simp_rw [hderiv_sub]
  change (∑ i : Fin (q + 1), imexBdfAlpha q i • (P_U (k + i.1) x - U_N (k + i.1) x)) +
      dt • Matrix.toEuclideanLin A
        (∑ i : Fin q, imexBdfGamma q i • (deriv (P_U (k + i.1)) x - deriv (U_N (k + i.1)) x)) -
      (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (P_U (k + q) x - U_N (k + q) x) = _
  simp only [smul_sub, Finset.sum_sub_distrib, map_sub]
  have hu_scheme := sub_eq_zero.mpr (hUN_eq k x)
  calc
    ((∑ i : Fin (q + 1), imexBdfAlpha q i • P_U (k + i.1) x -
        ∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (k + i.1) x) +
      (dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (P_U (k + i.1)) x) -
        dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (k + i.1)) x)) -
      ((imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (P_U (k + q) x) -
        (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (k + q) x)))
      = ((∑ i : Fin (q + 1), imexBdfAlpha q i • P_U (k + i.1) x) +
          dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (P_U (k + i.1)) x) -
          (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (P_U (k + q) x)) -
        ((∑ i : Fin (q + 1), imexBdfAlpha q i • U_N (k + i.1) x) +
          dt • Matrix.toEuclideanLin A (∑ i : Fin q, imexBdfGamma q i • deriv (U_N (k + i.1)) x) -
          (imexBdfBeta q * dt / ε) • Matrix.toEuclideanLin Q (U_N (k + q) x)) := by abel
    _ = _ := by rw [hu_scheme, sub_zero]

/-- Uniform-in-$\varepsilon$ $q$-th order global $L^2$ accuracy of the $q$-step
$\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin scheme ($1 \le q \le 4$) under the parabolic-type
$\mathrm{CFL}$ condition $\Delta t \le c_{\mathrm{CFL}} / N^2$. -/
theorem imexBdf_uniform_accuracy {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {N : ℕ}
      {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ T₀ → T₀ ≤ T → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsAdmissibleInitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
        periodicL2Norm (U (T₀ + (m : ℝ) * dt) - U_N m) ^ 2 ≤
          C * (dt ^ (2 * q) + imexBdfInitError hr_le q T₀ dt ε U U_N) := by
  obtain ⟨B_res, hB_pos, hTrunc⟩ := imexBdf_truncation_error_bound h hq1 hq4 hC₀
  obtain ⟨C_stab, hCs_pos, hStab⟩ :=
    imexBdf_inhomogeneous_stability h hq1 hq4 hcfl (T₀ := (0 : ℝ)) (T := T) hT
  obtain ⟨C_hs0, hChs_pos, hHs0⟩ := relaxation_pde_regularity_hs h 0
  let C_tot : ℝ := max (C_stab * B_res ^ 2) (C_hs0 + C_stab) + 1
  refine ⟨C_tot, by positivity,
    fun {ε T₀ dt N U U_N} hε hT₀_nn _hT₀_le hdt hN hCFL hU hAdm hUN m hmT ↦ ?_⟩
  set Q := lowerRightBlock hr_le S_hat; set t_m := T₀ + (m : ℝ) * dt
  have hUN_poly := ((isImexBdfSpectralSol_iff q N dt ε A Q U_N).mp hUN).1
  have hPyth := periodicL2Norm_sub_sq_eq_orthog (hU.isPeriodicSmooth t_m) (hUN_poly m)
  have hInitTerm_nn (i : Fin q) :
      0 ≤ periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
        (1 + dt / ε) *
          periodicL2Norm (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
  have hInit_nn : 0 ≤ imexBdfInitError hr_le q T₀ dt ε U U_N := by
    rw [imexBdfInitError_apply]; exact Finset.sum_nonneg fun i _ ↦ hInitTerm_nn i
  let U_tail : ℝ → Field[n] := fun t ↦ U t - fourierProj N (U t)
  have hTail_prop := hHs0 hε ((hU.sub_fourierProj N).time_shift T₀)
    (t := (m : ℝ) * dt) (mul_nonneg (Nat.cast_nonneg m) hdt.le)
  simp only [periodicSobolevNorm_zero_eq_periodicL2Norm, zero_add] at hTail_prop
  rw [show (m : ℝ) * dt + T₀ = t_m by dsimp [t_m]; ring] at hTail_prop
  let i₀ : Fin q := ⟨0, hq1⟩
  have hTail0_le : periodicL2Norm (U_tail T₀) ^ 2 ≤ imexBdfInitError hr_le q T₀ dt ε U U_N := by
    have hp0 := periodicL2Norm_sub_sq_eq_orthog (hU.isPeriodicSmooth T₀) (hUN_poly 0)
    have h1 : periodicL2Norm (U_tail T₀) ^ 2 ≤ periodicL2Norm (U T₀ - U_N 0) ^ 2 := by
      dsimp [U_tail]; linarith [sq_nonneg (periodicL2Norm (fourierProj N (U T₀) - U_N 0))]
    have hsplit := periodicL2Norm_sq_eq_equilPart_add_stiffPart hr_le
      ((hU.isPeriodicSmooth T₀).continuous.sub (hUN_poly 0).continuous)
    have h2 : periodicL2Norm (U T₀ - U_N 0) ^ 2 ≤
        periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i₀.1 : ℝ) * dt) x - U_N i₀.1 x)) ^ 2 +
          (1 + dt / ε) * periodicL2Norm
            (fun x ↦ stiffPart hr_le (U (T₀ + (i₀.1 : ℝ) * dt) x - U_N i₀.1 x)) ^ 2 := by
      dsimp [i₀]; simp only [Nat.cast_zero, zero_mul, add_zero]
      have hextra : 0 ≤ (dt / ε) *
          periodicL2Norm (fun x ↦ stiffPart hr_le (U T₀ x - U_N 0 x)) ^ 2 :=
        mul_nonneg (div_nonneg hdt.le hε.le) (sq_nonneg _)
      change periodicL2Norm (U T₀ - U_N 0) ^ 2 ≤ _
      change periodicL2Norm (U T₀ - U_N 0) ^ 2 =
        periodicL2Norm (fun x ↦ equilPart hr_le (U T₀ x - U_N 0 x)) ^ 2 +
          periodicL2Norm (fun x ↦ stiffPart hr_le (U T₀ x - U_N 0 x)) ^ 2 at hsplit
      linarith
    rw [imexBdfInitError_apply]
    exact h1.trans (h2.trans (Finset.single_le_sum (fun i _ ↦ hInitTerm_nn i) (Finset.mem_univ i₀)))
  have hTail_bound : periodicL2Norm (U t_m - fourierProj N (U t_m)) ^ 2 ≤
      C_hs0 * imexBdfInitError hr_le q T₀ dt ε U U_N :=
    hTail_prop.trans (mul_le_mul_of_nonneg_left hTail0_le hChs_pos.le)
  let R_N : ℕ → Field[n] := fun k ↦ fourierProj N (imexBdfTruncationError q T₀ dt ε A Q U k)
  let E_N : ℕ → Field[n] := fun k ↦ fourierProj N (U (T₀ + (k : ℝ) * dt)) - U_N k
  have hRN_bound (k : ℕ) (_hk : (0 : ℝ) + ((k + q : ℕ) : ℝ) * dt ≤ T) :
      periodicL2Norm (R_N k) ≤ B_res * dt ^ (q + 1) :=
    (periodicL2Norm_fourierProj_le N (isPeriodicSmooth_truncationError q T₀ dt ε A Q hU k)).trans
      (hTrunc hε hdt.le hU hAdm k)
  have hStab_m := hStab ε dt B_res N R_N E_N hε hdt hN hCFL hB_pos.le
    (fun _ ↦ (isTrigPoly_fourierProj N _).continuous)
    (projected_error_isResidueSol T₀ dt ε A Q hU hUN) hRN_bound m (by linarith)
  have hEN_init_le :
      (∑ i : Fin q, (periodicL2Norm (E_N i.1) ^ 2 +
        (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (E_N i.1 x)) ^ 2)) ≤
        imexBdfInitError hr_le q T₀ dt ε U U_N := by
    rw [imexBdfInitError_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let d_i : Field[n] := U (T₀ + (i.1 : ℝ) * dt) - U_N i.1
    have hd_ps : IsPeriodicSmooth d_i :=
      (hU.isPeriodicSmooth _).sub (hUN_poly i.1).isPeriodicSmooth
    have hEN_eq : E_N i.1 = fourierProj N d_i := by
      dsimp [E_N, d_i]
      rw [fourierProj_sub N (hU.isPeriodicSmooth _).continuous (hUN_poly i.1).continuous,
        fourierProj_eq_self_of_isTrigPoly (hUN_poly i.1)]
    have hL2_le : periodicL2Norm (E_N i.1) ^ 2 ≤ periodicL2Norm d_i ^ 2 := by
      rw [hEN_eq]
      exact sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicL2Norm_nonneg _) |>.mpr
        (periodicL2Norm_fourierProj_le N hd_ps)
    have hW_le : periodicL2Norm (fun x ↦ stiffPart hr_le (E_N i.1 x)) ^ 2 ≤
        periodicL2Norm (fun y ↦ stiffPart hr_le (d_i y)) ^ 2 := by
      rw [show (fun x ↦ stiffPart hr_le (E_N i.1 x)) =
          fourierProj N (fun y ↦ stiffPart hr_le (d_i y)) from
        funext fun x ↦ by rw [hEN_eq, stiffPart_fourierProj]]
      exact sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicL2Norm_nonneg _) |>.mpr
        (periodicL2Norm_fourierProj_le N (hd_ps.stiffPart hr_le))
    have hsplit := periodicL2Norm_sq_eq_equilPart_add_stiffPart hr_le hd_ps.continuous
    have hW_mul := mul_le_mul_of_nonneg_left hW_le (div_nonneg hdt.le hε.le)
    change periodicL2Norm d_i ^ 2 =
      periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
        periodicL2Norm (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2
      at hsplit
    change (dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (E_N i.1 x)) ^ 2 ≤
      (dt / ε) * periodicL2Norm
        (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 at hW_mul
    linarith
  have hGal_bound : periodicL2Norm (fourierProj N (U t_m) - U_N m) ^ 2 ≤
      C_stab * (B_res ^ 2 * dt ^ (2 * q) + imexBdfInitError hr_le q T₀ dt ε U U_N) :=
    hStab_m.trans (by gcongr)
  have hdt2q_nn : 0 ≤ dt ^ (2 * q) := pow_nonneg hdt.le (2 * q)
  have hc1 : C_stab * B_res ^ 2 ≤ C_tot := by
    dsimp [C_tot]; linarith [le_max_left (C_stab * B_res ^ 2) (C_hs0 + C_stab)]
  have hc2 : C_hs0 + C_stab ≤ C_tot := by
    dsimp [C_tot]; linarith [le_max_right (C_stab * B_res ^ 2) (C_hs0 + C_stab)]
  calc
    periodicL2Norm (U t_m - U_N m) ^ 2
        = periodicL2Norm (U t_m - fourierProj N (U t_m)) ^ 2 +
            periodicL2Norm (fourierProj N (U t_m) - U_N m) ^ 2 := hPyth
    _ ≤ (C_stab * B_res ^ 2) * dt ^ (2 * q) +
          (C_hs0 + C_stab) * imexBdfInitError hr_le q T₀ dt ε U U_N := by
          linarith [hTail_bound, hGal_bound]
    _ ≤ C_tot * dt ^ (2 * q) + C_tot * imexBdfInitError hr_le q T₀ dt ε U U_N :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hdt2q_nn)
            (mul_le_mul_of_nonneg_right hc2 hInit_nn)
    _ = C_tot * (dt ^ (2 * q) + imexBdfInitError hr_le q T₀ dt ε U U_N) := by ring

/-- Specialization of `imexBdf_uniform_accuracy` to well-prepared (`IsType1InitialData`) initial
data starting at $T_0 \ge 0$. -/
theorem imexBdf_uniform_accuracy_type1 {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {N : ℕ}
      {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ T₀ → T₀ ≤ T → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsType1InitialData q C₀ T₀ U →
      IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
        periodicL2Norm (U (T₀ + (m : ℝ) * dt) - U_N m) ^ 2 ≤
          C * (dt ^ (2 * q) + imexBdfInitError hr_le q T₀ dt ε U U_N) := by
  obtain ⟨C, hC_pos, hAcc⟩ := imexBdf_uniform_accuracy h hq1 hq4 hcfl hT hC₀
  exact ⟨C, hC_pos, fun hε hT₀ hT₀T hdt hN hCFL hU hT1 hUN ↦
    hAcc hε hT₀ hT₀T hdt hN hCFL hU
      ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inl hT1)) hUN⟩

/-- Specialization of `imexBdf_uniform_accuracy` to general $H^{q+2}$ (`IsType2InitialData`)
initial data after the initial layer. -/
theorem imexBdf_uniform_accuracy_type2 {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T C₀ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {N : ℕ}
      {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ T₀ → T₀ ≤ T → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsType2InitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
        periodicL2Norm (U (T₀ + (m : ℝ) * dt) - U_N m) ^ 2 ≤
          C * (dt ^ (2 * q) + imexBdfInitError hr_le q T₀ dt ε U U_N) := by
  obtain ⟨C, hC_pos, hAcc⟩ := imexBdf_uniform_accuracy h hq1 hq4 hcfl hT hC₀
  exact ⟨C, hC_pos, fun hε hT₀ hT₀T hdt hN hCFL hU hT2 hUN ↦
    hAcc hε hT₀ hT₀T hdt hN hCFL hU
      ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inr hT2)) hUN⟩

private lemma periodicL2Norm_const {d : ℕ} (v : Vec[d]) :
    periodicL2Norm (fun _ : ℝ ↦ v) = ‖v‖ := by
  rw [← sq_eq_sq₀ (periodicL2Norm_nonneg _) (norm_nonneg v), periodicL2Norm_sq,
    periodicL2Inner_def, real_inner_self_eq_norm_sq, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private lemma isRelaxationPdeSol_zero {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    IsRelaxationPdeSol A Q ε 0 := by
  rw [isRelaxationPdeSol_iff]
  refine ⟨contDiff_const, fun _ _ ↦ rfl, fun t x ↦ ?_⟩
  have ht : timeDeriv (0 : ℝ → Field[n]) t x = 0 := by
    rw [timeDeriv_apply]; exact deriv_const t (0 : Vec[n])
  have hx : deriv ((0 : ℝ → Field[n]) t) x = 0 := deriv_const x (0 : Vec[n])
  rw [ht, hx, map_zero, add_zero, Pi.zero_apply, Pi.zero_apply, map_zero, smul_zero]

private lemma periodicSobolevNorm_zero_field {d : ℕ} (s : ℕ) :
    periodicSobolevNorm s (0 : Field[d]) = 0 := by
  have hj (j : ℕ) : iteratedDeriv j (0 : Field[d]) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iteratedDeriv_succ, ih]; exact funext fun x ↦ deriv_const x (0 : Vec[d])
  rw [periodicSobolevNorm_def]
  have hsum : (∑ j ∈ Finset.range (s + 1),
      periodicL2Norm (iteratedDeriv j (0 : Field[d])) ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hj j, periodicL2Norm_zero, zero_pow two_ne_zero]
  rw [hsum, Real.sqrt_zero]

/-- On the $6 \times 6$ linearized Grad moment system ($M = 5$, stiff rank $r = 3$), replacing
the squared stiff norm $\|W(t_i) - W_N^i\|^2$ in `imexBdfInitError` by the un-squared norm
$\|W(t_i) - W_N^i\|$ fails for every $1 \le q \le 4$: no constant $C > 0$ satisfies the
resulting inequality across all valid solutions and $\mathrm{IMEX\text{-}BDF}$ trajectories. -/
theorem imexBdf_uniform_accuracy_unsquared_counterexample {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≤ 4) :
    let hCan := gradM5_isCanonicalRelaxation
    ¬ ∃ C > 0, ∀ {ε T₀ dt : ℝ} {N : ℕ}
      {U : ℝ → ℝ → EuclideanSpace ℝ (Fin 6)} {U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin 6)},
      0 < ε → 0 ≤ T₀ → T₀ ≤ (1 : ℝ) → 0 < dt → 0 < N → dt ≤ (1 : ℝ) / (N : ℝ) ^ 2 →
      IsRelaxationPdeSol gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) ε U →
      IsAdmissibleInitialData (by decide : 0 < 3)
        ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1
        hCan.posDef_neg_mul q 0 ε T₀ U →
      IsImexBdfSpectralSol q N dt ε gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) U_N →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ (1 : ℝ) →
        periodicL2Norm (U (T₀ + (m : ℝ) * dt) - U_N m) ^ 2 ≤
          C * (dt ^ (2 * q) +
            ∑ i : Fin q,
              (periodicL2Norm (fun x ↦ equilPart (by decide : 3 ≤ 6)
                  (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
                (1 + dt / ε) * periodicL2Norm (fun x ↦ stiffPart (by decide : 3 ≤ 6)
                  (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)))) := by
  intro hCan ⟨C, hC_pos, hBad⟩
  set hr_le : 3 ≤ 6 := by decide
  let M : ℝ := 2 * C + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let e₀ : Vec[3] := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let w_M : Vec[6] := combineParts hr_le 0 (M • e₀)
  have hw_stiff : stiffPart hr_le w_M = M • e₀ := stiffPart_combineParts hr_le 0 (M • e₀)
  have hw_equil : equilPart hr_le w_M = 0 := equilPart_combineParts hr_le 0 (M • e₀)
  have hw_norm_sq : ‖w_M‖ ^ 2 = M ^ 2 := by
    rw [norm_sq_eq_equilPart_add_stiffPart hr_le w_M, hw_equil, hw_stiff, norm_zero,
      norm_smul, he₀_norm, Real.norm_of_nonneg hM_pos.le, mul_one, zero_pow two_ne_zero, zero_add]
  let U₀ : Fin q → Field[6] := fun i ↦ if i.1 = 0 then (fun _ ↦ w_M) else 0
  have hU₀_poly (i : Fin q) : IsTrigPoly 1 (U₀ i) := by
    by_cases hi0 : i.1 = 0
    · simpa [U₀, hi0] using IsTrigPoly.const 1 w_M
    · simpa [U₀, hi0] using isTrigPoly_zero (d := 6) 1
  let U_N := imexBdfTrajectory hCan hq1 hq4 (dt := (1 / 2 : ℝ)) (ε := (1 : ℝ))
    (by norm_num) zero_lt_one hU₀_poly
  have hUN_sol := imexBdfTrajectory_spec hCan hq1 hq4 (dt := (1 / 2 : ℝ)) (ε := (1 : ℝ))
    (by norm_num) zero_lt_one hU₀_poly
  have hZeroAdm : IsAdmissibleInitialData (by decide : 0 < 3)
      ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1
      hCan.posDef_neg_mul q 0 1 0 (0 : ℝ → Field[6]) := by
    rw [isAdmissibleInitialData_iff]; right; rw [isType2InitialData_iff]
    exact ⟨le_rfl, by simp [Real.log_one], by rw [Pi.zero_apply, periodicSobolevNorm_zero_field]⟩
  have hApp := hBad (ε := 1) (T₀ := 0) (dt := 1 / 2) (N := 1) (U := 0) (U_N := U_N)
    zero_lt_one le_rfl zero_le_one (by norm_num) zero_lt_one (by norm_num)
    (isRelaxationPdeSol_zero _ _ _) hZeroAdm hUN_sol 0 (by norm_num)
  have hUN0 : U_N 0 = fun _ ↦ w_M := by
    have hi := imexBdfTrajectory_init hCan hq1 hq4 (dt := (1 / 2 : ℝ)) (ε := (1 : ℝ))
      (by norm_num) zero_lt_one hU₀_poly ⟨0, hq1⟩
    simpa [U_N, U₀] using hi
  have hlhs :
      periodicL2Norm ((0 : ℝ → Field[6]) (0 + ((0 : ℕ) : ℝ) * (1 / 2)) - U_N 0) ^ 2 = M ^ 2 := by
    rw [Pi.zero_apply, zero_sub, periodicL2Norm_neg, hUN0, periodicL2Norm_const, hw_norm_sq]
  have hsum_eq :
      (∑ i : Fin q,
        (periodicL2Norm (fun x ↦ equilPart hr_le
            ((0 : ℝ → Field[6]) (0 + (i.1 : ℝ) * (1 / 2)) x - U_N i.1 x)) ^ 2 +
          (1 + (1 / 2 : ℝ) / 1) * periodicL2Norm (fun x ↦ stiffPart hr_le
            ((0 : ℝ → Field[6]) (0 + (i.1 : ℝ) * (1 / 2)) x - U_N i.1 x)))) =
        (3 / 2 : ℝ) * M := by
    rw [Finset.sum_eq_single ⟨0, hq1⟩]
    · simp only [Pi.zero_apply, zero_sub, hUN0, map_neg, hw_equil, hw_stiff, neg_zero]
      have hc0 : (fun _ : ℝ ↦ (0 : Vec[3])) = 0 := rfl
      have hcw : (fun _ : ℝ ↦ -(M • e₀)) = -(fun _ : ℝ ↦ M • e₀) := rfl
      rw [hc0, periodicL2Norm_zero, hcw, periodicL2Norm_neg, periodicL2Norm_const,
        norm_smul, he₀_norm, Real.norm_of_nonneg hM_pos.le]; ring
    · intro i _ hi_ne
      have hi_val : i.1 ≠ 0 := fun h0 ↦ hi_ne (Fin.ext h0)
      have hUi : U_N i.1 = 0 := by
        have hinit := imexBdfTrajectory_init hCan hq1 hq4 (dt := (1 / 2 : ℝ)) (ε := (1 : ℝ))
          (by norm_num) zero_lt_one hU₀_poly i
        simp [U_N, U₀, hi_val, hinit]
      simp [hUi, show (fun _ : ℝ ↦ (0 : Vec[3])) = 0 from rfl]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hdt_le : (1 / 2 : ℝ) ^ (2 * q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [hlhs] at hApp
  change M ^ 2 ≤ C * ((1 / 2 : ℝ) ^ (2 * q) + ∑ i : Fin q,
    (periodicL2Norm (fun x ↦ equilPart hr_le
        ((0 : ℝ → Field[6]) (0 + (i.1 : ℝ) * (1 / 2)) x - U_N i.1 x)) ^ 2 +
      (1 + (1 / 2 : ℝ) / 1) * periodicL2Norm (fun x ↦ stiffPart hr_le
        ((0 : ℝ → Field[6]) (0 + (i.1 : ℝ) * (1 / 2)) x - U_N i.1 x)))) at hApp
  rw [hsum_eq] at hApp
  have hbound : M ^ 2 ≤ C * (1 + (3 / 2 : ℝ) * M) :=
    hApp.trans (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
  dsimp [M] at hbound; nlinarith

end UniformAccuracyTheorem

end Papers.arxiv_2310_05342
