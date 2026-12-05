module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.RiccatiODE
public import Papers.arxiv_2303_09320.SobolevDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Section 5–6 Counterexamples and Dual $p$-Euler–Lagrange IBP Bound

Explicit 2D complex Hilbert Jordan-shift contraction semigroup refuting the unmodified $p \ne 2$
stability estimates of Sections 5–6, regularity and integration-by-parts refutations for Helffer's
primal Riccati candidate at $p = 3$ and $p = 3/2$, and the exact dual $p$-Euler–Lagrange Riccati
lower bound on `variationalSup` for B. Helffer,
*Stability estimates for semigroups in the Banach case* (`main.tex`).

## Main declarations

* `Papers.arxiv_2303_09320.jordanShiftSemigroup`,
  `Papers.arxiv_2303_09320.jordanShiftSemigroup_isComplexLinear`,
  `Papers.arxiv_2303_09320.norm_jordanShiftSemigroup_le_one`,
  `Papers.arxiv_2303_09320.norm_jordanShiftSemigroup_le_exp_mul`,
  `Papers.arxiv_2303_09320.duhamelENorm_jordanShiftSemigroup_le`,
  `Papers.arxiv_2303_09320.prop4_9_counterexample_p20`: 2D complex Hilbert contraction
  semigroup $S_0(t)(z_0, z_1) = (e^{-t}(z_0 + 2t z_1), e^{-t} z_1)$ and its rescaling
  $S(t) = S_0(K_{0,20} t)$ refuting `\eqref{eq:thintro}` and `\eqref{eq:thintrobis}` at $p = 20$.
* `Papers.arxiv_2303_09320.helfferPrimalCandidate`,
  `Papers.arxiv_2303_09320.not_memLp_helffer_primal_p3`,
  `Papers.arxiv_2303_09320.helffer_primal_ibp_strict_lt_p3_2`: refutation of the Section 5
  primal $(1, p)$-harmonic extremal membership and integration-by-parts identity for $p \ne 2$.
* `Papers.arxiv_2303_09320.elDualEta`,
  `Papers.arxiv_2303_09320.elDualExtremalExactFn`,
  `Papers.arxiv_2303_09320.le_variationalSup_elRiccati_conj`: sharp dual $p$-Euler–Lagrange
  integration-by-parts lower bound using $q = p / (p - 1)$.

## Source correspondence

* `main.tex`, Sections 5–6 (lines 804–873), `\eqref{mh.10}`,
  `\eqref{defa*}`, Proposition `\ref{prop4.9}` (`\eqref{eq:thintro}`), and
  Theorem `\ref{prop4.9bis}` (`\eqref{eq:thintrobis}`).

## Formalization Notes

* For $p = 20$, $m \equiv 1$, and $t = 7/20$, the rescaled 2D complex Hilbert contraction semigroup
  `timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20)` satisfies
  $\hat{r}_{20}(0) = 1$ and $\|S(s)\| \le 1$, yet $2 a^*(1, 20) < 7/20$ and
  $\exp(2 a^*(1, 20)) < \exp(7/20) \|S(7/20)\|$, refuting `\eqref{eq:thintro}` and
  `\eqref{eq:thintrobis}` for $p \ne 2$.
* For $p = 3$ and $m \equiv 1$, Helffer's $(1, 3)$-harmonic extremal candidate
  $u_3(s) = (\sin s / \sin a)^{1/2}$ fails $u_3' \in L^3(0, a)$ (`not_memLp_helffer_primal_p3`),
  and for $p = 3/2$ the Section 5 integration-by-parts equality fails strictly
  (`helffer_primal_ibp_strict_lt_p3_2`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Explicit 2D complex Hilbert semigroup counterexample -/

private def jordanShiftNilp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 1 else 0)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1
    (fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp)

private lemma jordanShiftNilp_apply_zero (z : EuclideanSpace ℂ (Fin 2)) :
    jordanShiftNilp z 0 = z 1 := by
  simp [jordanShiftNilp]

private lemma jordanShiftNilp_apply_one (z : EuclideanSpace ℂ (Fin 2)) :
    jordanShiftNilp z 1 = 0 := by
  simp [jordanShiftNilp]

private lemma norm_jordanShiftNilp_le_one : ‖jordanShiftNilp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def jordanShiftCLM (t : ℝ≥0) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((Real.exp (-(t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) +
    ((2 * (t : ℝ) * Real.exp (-(t : ℝ)) : ℂ) • jordanShiftNilp)

private lemma jordanShiftCLM_apply_zero (t : ℝ≥0) (z : EuclideanSpace ℂ (Fin 2)) :
    jordanShiftCLM t z 0 = (Real.exp (-(t : ℝ)) : ℂ) * (z 0 + (2 * (t : ℝ) : ℂ) * z 1) := by
  change ((Real.exp (-(t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
    (2 * (t : ℝ) * Real.exp (-(t : ℝ)) : ℂ) • jordanShiftNilp) z 0 = _
  rw [add_apply, PiLp.add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, jordanShiftNilp_apply_zero]
  push_cast
  ring

private lemma jordanShiftCLM_apply_one (t : ℝ≥0) (z : EuclideanSpace ℂ (Fin 2)) :
    jordanShiftCLM t z 1 = (Real.exp (-(t : ℝ)) : ℂ) * z 1 := by
  change ((Real.exp (-(t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
    (2 * (t : ℝ) * Real.exp (-(t : ℝ)) : ℂ) • jordanShiftNilp) z 1 = _
  rw [add_apply, PiLp.add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, jordanShiftNilp_apply_one,
    mul_zero, add_zero]

/-- Explicit 2D complex Hilbert Jordan-shift contraction semigroup on $\mathbb{C}^2$:
$S_0(t)(z_0, z_1) = (e^{-t}(z_0 + 2 t z_1), e^{-t} z_1)$. -/
def jordanShiftSemigroup : StronglyContinuousSemigroup (EuclideanSpace ℂ (Fin 2)) where
  toFun t := (jordanShiftCLM t).restrictScalars ℝ
  map_zero' := by
    ext z i
    fin_cases i
    · change jordanShiftCLM 0 z 0 = z 0; simp [jordanShiftCLM_apply_zero]
    · change jordanShiftCLM 0 z 1 = z 1; simp [jordanShiftCLM_apply_one]
  map_add' s t := by
    ext z i
    fin_cases i
    · change jordanShiftCLM (s + t) z 0 = jordanShiftCLM s (jordanShiftCLM t z) 0
      rw [jordanShiftCLM_apply_zero, jordanShiftCLM_apply_zero, jordanShiftCLM_apply_zero,
        jordanShiftCLM_apply_one, NNReal.coe_add, neg_add, Real.exp_add]
      push_cast
      ring
    · change jordanShiftCLM (s + t) z 1 = jordanShiftCLM s (jordanShiftCLM t z) 1
      rw [jordanShiftCLM_apply_one, jordanShiftCLM_apply_one, jordanShiftCLM_apply_one,
        NNReal.coe_add, neg_add, Real.exp_add]
      push_cast
      ring
  continuousAt_zero' z := by
    have hc : Continuous (fun t : ℝ≥0 ↦ jordanShiftCLM t z) := by
      simp only [jordanShiftCLM, add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq]
      fun_prop
    exact hc.continuousAt

/-- `jordanShiftSemigroup` is complex linear on $\mathbb{C}^2$. -/
theorem jordanShiftSemigroup_isComplexLinear : jordanShiftSemigroup.IsComplexLinear :=
  jordanShiftSemigroup.isComplexLinear_iff.mpr fun t z x ↦ (jordanShiftCLM t).map_smul z x

/-- Coordinate evaluation of `jordanShiftSemigroup.realOperator t z` for $t \ge 0$. -/
theorem jordanShiftSemigroup_realOperator_apply {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℂ (Fin 2)) :
    jordanShiftSemigroup.realOperator t z 0 =
        (Real.exp (-t) : ℂ) * (z 0 + (2 * t : ℂ) * z 1) ∧
      jordanShiftSemigroup.realOperator t z 1 = (Real.exp (-t) : ℂ) * z 1 := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  change (jordanShiftCLM t.toNNReal).restrictScalars ℝ z 0 = _ ∧
    (jordanShiftCLM t.toNNReal).restrictScalars ℝ z 1 = _
  simp only [ContinuousLinearMap.coe_restrictScalars', jordanShiftCLM_apply_zero,
    jordanShiftCLM_apply_one, Real.coe_toNNReal t ht, and_self]

private lemma two_mul_le_exp_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    2 * t ≤ Real.exp t - Real.exp (-t) := by
  let f : ℝ → ℝ := fun r ↦ Real.exp r - Real.exp (-r) - 2 * r
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun r _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-r)) r := by
      convert HasDerivAt.comp r (Real.hasDerivAt_exp (-r)) (hasDerivAt_neg r) using 1
      · rfl
      · ring
    have hd : HasDerivAt f (Real.exp r + Real.exp (-r) - 2) r :=
      (((Real.hasDerivAt_exp r).sub h1).sub ((hasDerivAt_id r).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    have hsq : 0 ≤ (Real.exp (r / 2) - Real.exp (-(r / 2))) ^ 2 := sq_nonneg _
    have hexp : Real.exp (r / 2) * Real.exp (-(r / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp1 : Real.exp r = Real.exp (r / 2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-r) = Real.exp (-(r / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith
  have h0 : f 0 ≤ f t := hf_mono self_mem_Ici ht ht
  dsimp only [f] at h0
  simp only [Real.exp_zero, neg_zero, sub_self, mul_zero] at h0
  linarith

/-- Contractivity of `jordanShiftSemigroup` at all nonnegative times:
$\|S_0(t)\| \le 1$ for all $t \ge 0$. -/
theorem norm_jordanShiftSemigroup_le_one :
    ∀ t ≥ 0, ‖jordanShiftSemigroup.realOperator t‖ ≤ 1 := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [jordanShiftSemigroup.realOperator_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  obtain ⟨h0, h1⟩ := jordanShiftSemigroup_realOperator_apply ht z
  rw [h0, h1]
  set a : ℝ := ‖z 0‖
  set b : ℝ := ‖z 1‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hnorm0 : ‖(Real.exp (-t) : ℂ) * (z 0 + (2 * t : ℂ) * z 1)‖ ≤
      Real.exp (-t) * (a + 2 * t * b) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    calc ‖z 0 + (2 * t : ℂ) * z 1‖ ≤ ‖z 0‖ + ‖(2 * t : ℂ) * z 1‖ := norm_add_le _ _
      _ = a + 2 * t * b := by
          rw [norm_mul, show (2 * t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm1 : ‖(Real.exp (-t) : ℂ) * z 1‖ = Real.exp (-t) * b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hsq_le : ‖(Real.exp (-t) : ℂ) * (z 0 + (2 * t : ℂ) * z 1)‖ ^ 2 +
      ‖(Real.exp (-t) : ℂ) * z 1‖ ^ 2 ≤ Real.exp (-2 * t) * ((a + 2 * t * b) ^ 2 + b ^ 2) := by
    have h0_sq : ‖(Real.exp (-t) : ℂ) * (z 0 + (2 * t : ℂ) * z 1)‖ ^ 2 ≤
        (Real.exp (-t) * (a + 2 * t * b)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (by positivity))).mpr hnorm0
    have hexp2t : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hnorm1, hexp2t]
    nlinarith
  have hE_pos : 0 < Real.exp (2 * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hid : (Real.exp (2 * t) - 1) * ((Real.exp (2 * t) - 1) * a ^ 2 - 4 * t * b * a +
      (Real.exp (2 * t) - 1 - 4 * t ^ 2) * b ^ 2) =
      ((Real.exp (2 * t) - 1) * a - 2 * t * b) ^ 2 +
        b ^ 2 * ((Real.exp (2 * t) - 1 - 2 * t * Real.exp t) *
          (Real.exp (2 * t) - 1 + 2 * t * Real.exp t)) := by
    have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [he2]; ring
  have hfac1 : 0 ≤ Real.exp (2 * t) - 1 - 2 * t * Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_right (two_mul_le_exp_sub_exp_neg ht) (Real.exp_pos t).le
    have hprod : (Real.exp t - Real.exp (-t)) * Real.exp t = Real.exp (2 * t) - 1 := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; congr 1; ring_nf
    linarith
  have hfac2 : 0 ≤ Real.exp (2 * t) - 1 + 2 * t * Real.exp t := by positivity
  have hquad_nonneg : 0 ≤ (Real.exp (2 * t) - 1) * a ^ 2 - 4 * t * b * a +
      (Real.exp (2 * t) - 1 - 4 * t ^ 2) * b ^ 2 := by
    have hrhs : 0 ≤ ((Real.exp (2 * t) - 1) * a - 2 * t * b) ^ 2 +
        b ^ 2 * ((Real.exp (2 * t) - 1 - 2 * t * Real.exp t) *
          (Real.exp (2 * t) - 1 + 2 * t * Real.exp t)) := by positivity
    rw [← hid] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hE_pos
  have hexp_diff : (a + 2 * t * b) ^ 2 + b ^ 2 ≤ Real.exp (2 * t) * (a ^ 2 + b ^ 2) := by linarith
  have hexp_mul := mul_le_mul_of_nonneg_left hexp_diff (Real.exp_nonneg (-2 * t))
  have hcancel : Real.exp (-2 * t) * (Real.exp (2 * t) * (a ^ 2 + b ^ 2)) = a ^ 2 + b ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul]
  exact hsq_le.trans (hexp_mul.trans_eq hcancel)

/-- Exponential decay bound for `jordanShiftSemigroup`:
$\|S_0(t)\| \le e^{-t}(1 + 2 t)$ for all $t \ge 0$. -/
theorem norm_jordanShiftSemigroup_le_exp_mul :
    ∀ t ≥ 0, ‖jordanShiftSemigroup.realOperator t‖ ≤ Real.exp (-t) * (1 + 2 * t) := by
  intro t ht
  rw [StronglyContinuousSemigroup.realOperator_def]
  change ‖(jordanShiftCLM t.toNNReal).restrictScalars ℝ‖ ≤ _
  rw [ContinuousLinearMap.norm_restrictScalars, jordanShiftCLM, Real.coe_toNNReal t ht]
  have h1 : ‖(Real.exp (-t) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖ ≤
      Real.exp (-t) * 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
  have h2 : ‖(2 * t * Real.exp (-t) : ℂ) • jordanShiftNilp‖ ≤ (2 * t * Real.exp (-t)) * 1 := by
    rw [norm_smul, show (2 * t * Real.exp (-t) : ℂ) = ((2 * t * Real.exp (-t) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left norm_jordanShiftNilp_le_one (by positivity)
  calc ‖((Real.exp (-t) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) +
        ((2 * t * Real.exp (-t) : ℂ) • jordanShiftNilp)‖
      ≤ ‖(Real.exp (-t) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖ +
          ‖(2 * t * Real.exp (-t) : ℂ) • jordanShiftNilp‖ := norm_add_le _ _
    _ ≤ Real.exp (-t) * 1 + (2 * t * Real.exp (-t)) * 1 := add_le_add h1 h2
    _ = Real.exp (-t) * (1 + 2 * t) := by ring

private lemma hasDerivAt_antideriv_exp_neg (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-x) * (2 * x + 3)) (Real.exp (-r) * (1 + 2 * r)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-r)) r := by
    convert (HasDerivAt.comp r (Real.hasDerivAt_exp (-r)) (hasDerivAt_neg r)).neg using 1
    · ext x; simp
    · ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x + 3) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).add_const 3
  exact (h1.mul h2).congr_deriv (by ring)

private lemma tendsto_antideriv_exp_neg :
    Tendsto (fun r : ℝ ↦ -Real.exp (-r) * (2 * r + 3)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
  have heq : (fun r : ℝ ↦ -Real.exp (-r) * (2 * r + 3)) =
      fun r ↦ -(2 * (r ^ 1 * Real.exp (-r)) + 3 * Real.exp (-r)) := by
    ext r; simp only [pow_one]; ring
  rw [heq]
  simpa using ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).neg

private lemma lintegral_Ioi_exp_neg_mul_one_add_two_mul :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r) * (1 + 2 * r)) = ENNReal.ofReal 3 := by
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-r) * (1 + 2 * r) := fun r hr ↦
    mul_nonneg (Real.exp_nonneg _) (by linarith [mem_Ioi.mp hr])
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun r _ ↦ hasDerivAt_antideriv_exp_neg r) hnn tendsto_antideriv_exp_neg
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ ↦ hasDerivAt_antideriv_exp_neg r) hnn tendsto_antideriv_exp_neg
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    hval]
  norm_num

/-- $L^p$ Duhamel operator norm bound for `jordanShiftSemigroup`:
$K_{0, p}(S_0) \le 3$ for all $1 < p$. -/
theorem duhamelENorm_jordanShiftSemigroup_le :
    ∀ {p : ℝ}, 1 < p → duhamelENorm jordanShiftSemigroup 0 p ≤ ENNReal.ofReal 3 := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ → ℝ → EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    fun t s ↦ if s < t then jordanShiftSemigroup.realOperator (t - s) else 0
  have hcont_op : Continuous (fun r : ℝ ↦ jordanShiftSemigroup.realOperator r) := by
    have h1 : Continuous (fun r : ℝ≥0 ↦ (jordanShiftCLM r).restrictScalars ℝ) := by
      have heq : (fun r : ℝ≥0 ↦ (jordanShiftCLM r).restrictScalars ℝ) =
          fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ)) •
              (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).restrictScalars ℝ +
            (2 * (r : ℝ) * Real.exp (-(r : ℝ))) • jordanShiftNilp.restrictScalars ℝ := by
        ext r z i
        simp only [jordanShiftCLM, ContinuousLinearMap.coe_restrictScalars',
          add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [heq]
      fun_prop
    rw [show (fun r : ℝ ↦ jordanShiftSemigroup.realOperator r) =
      (fun r : ℝ≥0 ↦ (jordanShiftCLM r).restrictScalars ℝ) ∘ Real.toNNReal by
      ext r; rw [StronglyContinuousSemigroup.realOperator_def]; rfl]
    exact h1.comp continuous_real_toNNReal
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have heq : Function.uncurry K = {q : ℝ × ℝ | q.2 < q.1}.indicator
        (fun q ↦ jordanShiftSemigroup.realOperator (q.1 - q.2)) := by
      ext ⟨t, s⟩; simp [K, Set.indicator_apply]
    rw [heq]
    exact ((hcont_op.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).indicator hset
  let g : ℝ → ℝ≥0∞ := fun r ↦ if 0 < r then ENNReal.ofReal (Real.exp (-r) * (1 + 2 * r)) else 0
  have hg_lint : ∫⁻ r, g r = ENNReal.ofReal 3 := by
    have heq : g = (Ioi (0 : ℝ)).indicator
        (fun r ↦ ENNReal.ofReal (Real.exp (-r) * (1 + 2 * r))) := by
      ext r; by_cases hr : 0 < r <;> simp [g, hr]
    rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_Ioi_exp_neg_mul_one_add_two_mul]
  have hK_le : ∀ t s, ‖K t s‖ₑ ≤ g (t - s) := fun t s ↦ by
    by_cases hst : s < t
    · have hpos : 0 < t - s := sub_pos.mpr hst
      simp only [K, hst, ↓reduceIte, g, hpos]
      exact (ENNReal.ofReal_le_ofReal (norm_jordanShiftSemigroup_le_exp_mul _ hpos.le)).trans_eq'
        (by rw [ofReal_norm])
    · simp [K, hst]
  have hrow : ∀ᵐ t ∂μ, ∫⁻ s, ‖K t s‖ₑ ∂μ ≤ ENNReal.ofReal 3 := by
    refine ae_of_all _ fun t ↦ ?_
    calc ∫⁻ s, ‖K t s‖ₑ ∂μ
        ≤ ∫⁻ s, g (t - s) ∂μ := lintegral_mono (hK_le t)
      _ ≤ ∫⁻ s, g (t - s) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ r, g r :=
          (Measure.measurePreserving_sub_left volume t).lintegral_comp_emb
            (MeasurableEquiv.subLeft t).measurableEmbedding g
      _ = ENNReal.ofReal 3 := hg_lint
  have hcol : ∀ᵐ s ∂μ, ∫⁻ t, ‖K t s‖ₑ ∂μ ≤ ENNReal.ofReal 3 := by
    refine ae_of_all _ fun s ↦ ?_
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.subLeft s).trans (MeasurableEquiv.neg ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_neg volume).comp (Measure.measurePreserving_sub_left volume s)
    have heq : (fun t : ℝ ↦ g (t - s)) = fun t : ℝ ↦ g (e t) := by
      ext t; congr 1; change t - s = -(s - t); ring
    calc ∫⁻ t, ‖K t s‖ₑ ∂μ ≤ ∫⁻ t, g (t - s) ∂μ := lintegral_mono fun t ↦ hK_le t s
      _ ≤ ∫⁻ t, g (t - s) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ t, g (e t) := by rw [heq]
      _ = ∫⁻ r, g r := hmp.lintegral_comp_emb e.measurableEmbedding g
      _ = ENNReal.ofReal 3 := hg_lint
  refine duhamelENorm_le_of_forall_le fun u ↦ ?_
  have hu_meas : AEStronglyMeasurable u μ :=
    aestronglyMeasurable_weightedHalfLineMeasure_iff.mp (Lp.aestronglyMeasurable u)
  have hconv_eq : duhamelConv jordanShiftSemigroup u = fun t ↦ ∫ s, K t s (u s) ∂μ := by
    ext t
    rw [duhamelConv_apply]
    have hind : (fun s ↦ K t s (u s)) =
        (Iio t).indicator (fun s ↦ jordanShiftSemigroup.realOperator (t - s) (u s)) := by
      ext s; by_cases h : s < t <;> simp [K, h]
    rw [hind, setIntegral_indicator measurableSet_Iio]
    simp [Ioi_inter_Iio]
  rw [eLpNorm_weightedHalfLineMeasure_eq 0 hp0 _, expWeightedLpENorm_zero_weight,
    ofReal_norm_weightedHalfLineLp_eq hp0 u, expWeightedLpENorm_zero_weight, hconv_eq]
  have hschur := TauCeti.eLpNorm_integral_apply_le hK_meas hu_meas hp1 hrow hcol
  have h3_ne0 : (ENNReal.ofReal 3) ≠ 0 := by simp
  have h3_add : ENNReal.ofReal 3 ^ (1 - (ENNReal.ofReal p).toReal⁻¹) *
      ENNReal.ofReal 3 ^ (ENNReal.ofReal p).toReal⁻¹ = ENNReal.ofReal 3 := by
    rw [← ENNReal.rpow_add _ _ h3_ne0 ENNReal.ofReal_ne_top, sub_add_cancel, ENNReal.rpow_one]
  exact hschur.trans_eq (by rw [h3_add])

/-- Strict positivity of the $L^p$ Duhamel operator norm `duhamelNorm jordanShiftSemigroup 0 p`
for $1 < p$. -/
theorem duhamelNorm_jordanShiftSemigroup_pos {p : ℝ} (hp : 1 < p) :
    0 < duhamelNorm jordanShiftSemigroup 0 p :=
  duhamelNorm_pos hp.le
    ((duhamelENorm_jordanShiftSemigroup_le hp).trans_lt ENNReal.ofReal_lt_top).ne

/-- Real-valued $L^p$ Duhamel operator norm bound `duhamelNorm jordanShiftSemigroup 0 p ≤ 3` for
$1 < p$. -/
theorem duhamelNorm_jordanShiftSemigroup_le {p : ℝ} (hp : 1 < p) :
    duhamelNorm jordanShiftSemigroup 0 p ≤ 3 := by
  rw [duhamelNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_three (duhamelENorm_jordanShiftSemigroup_le hp)

private lemma riccatiCriticalTime_const_one_le_ennreal {p : ℝ} (hp : 1 < p) :
    riccatiCriticalTime (fun _ ↦ 1) p ≤ ENNReal.ofReal (1 / (p - 1)) := by
  rw [riccatiCriticalTime_def]
  refine sSup_le ?_
  rintro _ ⟨a, ⟨_, η, hη0, hd, hIoo⟩, rfl⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity), ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  by_contra hlt
  push Not at hlt
  let s₁ : ℝ := 1 / (p - 1)
  have hs₁_pos : 0 < s₁ := one_div_pos.mpr (sub_pos.mpr hp)
  have hs₁_mem : s₁ ∈ Icc (0 : ℝ) a := ⟨hs₁_pos.le, hlt.le⟩
  let g : ℝ → ℝ := fun s ↦ η s - (p - 1) * s
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) a) :=
    ContinuousOn.sub (fun s hs ↦ (hd s hs).continuousWithinAt)
      (continuousOn_const.mul continuousOn_id)
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) a) hg_cont
      (f' := fun s ↦ riccatiInvField (fun _ ↦ 1) p s (η s) - (p - 1)) ?_ fun s hs ↦ ?_
    · intro s hs
      rw [interior_Icc] at hs
      convert (((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
        ((hasDerivAt_id s).const_mul (p - 1))).hasDerivWithinAt using 1
      · ext y; simp [g]
      · ring
    · rw [interior_Icc] at hs
      rw [riccatiInvField_apply,
        show derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) s = 0 from
          congr_fun (derivWithin_const (Ici 0) (1 : ℝ)) s,
        zero_div, mul_zero, zero_mul, add_zero]
      linarith [mul_nonneg (one_div_nonneg.mpr (sub_pos.mpr hp).le) (sq_nonneg (η s))]
  have hg0 : g 0 ≤ g s₁ := hg_mono (left_mem_Icc.mpr a.2) hs₁_mem hs₁_pos.le
  simp only [g, hη0, mul_zero, sub_zero] at hg0
  have hη_s₁ : 1 ≤ η s₁ := by
    have : (p - 1) * s₁ = 1 := mul_one_div_cancel (sub_pos.mpr hp).ne'
    linarith
  linarith [(hIoo s₁ ⟨hs₁_pos, hlt⟩).2]

/-- Finiteness of $a^*(1, p)$ for all $p > 1$. -/
theorem riccatiCriticalTime_const_one_lt_top {p : ℝ} (hp : 1 < p) :
    riccatiCriticalTime (fun _ ↦ 1) p < ⊤ :=
  (riccatiCriticalTime_const_one_le_ennreal hp).trans_lt ENNReal.ofReal_lt_top

/-- Upper bound $a^*(1, p) \le 1 / (p - 1)$ on the critical Riccati radius for $m \equiv 1$
and $p > 1$. -/
theorem riccatiCriticalTime_const_one_le {p : ℝ} (hp : 1 < p) :
    (riccatiCriticalTime (fun _ ↦ 1) p).toReal ≤ 1 / (p - 1) :=
  ENNReal.toReal_le_of_le_ofReal (one_div_nonneg.mpr (sub_pos.mpr hp).le)
    (riccatiCriticalTime_const_one_le_ennreal hp)

/-- Explicit counterexample at $p = 20$, $m \equiv 1$, and $t = 7/20$ refuting Helffer's
unmodified $p \ne 2$ Proposition `\ref{prop4.9}` (`\eqref{eq:thintro}`) and
Theorem `\ref{prop4.9bis}` (`\eqref{eq:thintrobis}`): the rescaled 2D complex Hilbert contraction
semigroup $S(t) = S_0(K_{0, 20} t)$ satisfies $\hat{r}_{20}(0) = 1$ and $\|S(s)\| \le 1$ for all
$s \ge 0$, yet $2 a^*(1, 20) < 7/20$ and $\exp(2 a^*(1, 20)) < \exp(7/20) \|S(7/20)\|$. -/
theorem prop4_9_counterexample_p20 :
    let S := timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20)
    S.IsComplexLinear ∧ duhamelRadius S 0 20 = 1 ∧ (∀ s ≥ 0, ‖S.realOperator s‖ ≤ 1) ∧
      2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal < 7 / 20 ∧
      Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal) * 1 ^ 2 <
        Real.exp (7 / 20) * ‖S.realOperator (7 / 20)‖ := by
  intro S
  have hp20 : (1 : ℝ) < 20 := by norm_num
  have hK_pos : 0 < duhamelNorm jordanShiftSemigroup 0 20 :=
    duhamelNorm_jordanShiftSemigroup_pos hp20
  have hK_le : duhamelNorm jordanShiftSemigroup 0 20 ≤ 3 :=
    duhamelNorm_jordanShiftSemigroup_le hp20
  have hS_lin : S.IsComplexLinear := by
    rw [show S = timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20) from rfl,
      (timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20)).isComplexLinear_iff]
    intro t z x
    have h_op : ∀ y,
        (timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20)) t y =
          (timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20)).realOperator
            t y := fun _ ↦ by
      rw [StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe]
    rw [h_op, h_op, timeScale_realOperator_apply jordanShiftSemigroup hK_pos.le (t : ℝ),
      timeScale_realOperator_apply jordanShiftSemigroup hK_pos.le (t : ℝ),
      StronglyContinuousSemigroup.realOperator_def]
    exact jordanShiftSemigroup.isComplexLinear_iff.mp jordanShiftSemigroup_isComplexLinear
      (duhamelNorm jordanShiftSemigroup 0 20 * (t : ℝ)).toNNReal z x
  have hS_rad : duhamelRadius S 0 20 = 1 := by
    rw [show S = timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20) from rfl]
    have hts := duhamelRadius_timeScale jordanShiftSemigroup hK_pos 0 (by positivity : (0 : ℝ) < 20)
    rw [mul_zero] at hts
    rw [hts, duhamelRadius_eq_one_div_duhamelNorm, mul_one_div_cancel hK_pos.ne']
  have hS_norm : ∀ s ≥ 0, ‖S.realOperator s‖ ≤ 1 := fun s hs ↦ by
    rw [show S = timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20) from rfl,
      timeScale_realOperator jordanShiftSemigroup hK_pos.le s]
    exact norm_jordanShiftSemigroup_le_one _ (mul_nonneg hK_pos.le hs)
  have ha_le : (riccatiCriticalTime (fun _ ↦ 1) 20).toReal ≤ 1 / 19 := by
    simpa [show (20 : ℝ) - 1 = 19 by norm_num] using riccatiCriticalTime_const_one_le hp20
  have ha_lt : 2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal < 7 / 20 := by linarith
  let v : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun _ : Fin 2 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ))
  have hv_norm : ‖v‖ = 1 := by
    have h2 : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity), h2, Real.sqrt_one]
  let s : ℝ := duhamelNorm jordanShiftSemigroup 0 20 * (7 / 20)
  have hs_pos : 0 < s := by positivity
  let s₀ : ℝ := 21 / 20
  have hs_le : s ≤ s₀ := by dsimp only [s, s₀]; linarith
  have hSv_sq : ‖S.realOperator (7 / 20) v‖ ^ 2 =
      Real.exp (-2 * s) * (1 + 2 * s + 2 * s ^ 2) := by
    rw [show S = timeScale jordanShiftSemigroup (duhamelNorm jordanShiftSemigroup 0 20) from rfl,
      timeScale_realOperator_apply jordanShiftSemigroup hK_pos.le (7 / 20) v]
    change ‖jordanShiftSemigroup.realOperator s v‖ ^ 2 = _
    obtain ⟨h0, h1⟩ := jordanShiftSemigroup_realOperator_apply hs_pos.le v
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
    simp only [v]
    have hc0 : (Real.exp (-s) : ℂ) *
        (((1 / Real.sqrt 2 : ℝ) : ℂ) + (2 * s : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        ((Real.exp (-s) * ((1 + 2 * s) / Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    have hc1 : (Real.exp (-s) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        ((Real.exp (-s) * (1 / Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc0, hc1, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (Real.exp (-s) * ((1 + 2 * s) / Real.sqrt 2)) ^ 2 +
          (Real.exp (-s) * (1 / Real.sqrt 2)) ^ 2
        = Real.exp (-s) ^ 2 * (((1 + 2 * s) ^ 2 + 1) / Real.sqrt 2 ^ 2) := by ring
      _ = Real.exp (-2 * s) * (1 + 2 * s + 2 * s ^ 2) := by
          rw [hexp, hsqrt]; ring
  have hexp_tay : 1 + 2 * (s₀ - s) + 2 * (s₀ - s) ^ 2 ≤ Real.exp (2 * (s₀ - s)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 2 * (s₀ - s)) (by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    ring_nf at hsum ⊢
    linarith
  have hmono_sq : Real.exp (-2 * s₀) * (1 + 2 * s₀ + 2 * s₀ ^ 2) ≤
      Real.exp (-2 * s) * (1 + 2 * s + 2 * s ^ 2) := by
    have hmul_nonneg : 1 + 2 * s₀ + 2 * s₀ ^ 2 ≤
        Real.exp (2 * (s₀ - s)) * (1 + 2 * s + 2 * s ^ 2) := by
      have h1 : 1 + 2 * s₀ + 2 * s₀ ^ 2 ≤
          (1 + 2 * (s₀ - s) + 2 * (s₀ - s) ^ 2) * (1 + 2 * s + 2 * s ^ 2) := by
        have hpoly : (1 + 2 * (s₀ - s) + 2 * (s₀ - s) ^ 2) * (1 + 2 * s + 2 * s ^ 2) =
            (1 + 2 * s₀ + 2 * s₀ ^ 2) + 4 * s * (s₀ - s) * s₀ + 4 * s ^ 2 * (s₀ - s) ^ 2 := by
          ring
        rw [hpoly]
        have h_extra : 0 ≤ 4 * s * (s₀ - s) * s₀ + 4 * s ^ 2 * (s₀ - s) ^ 2 := by
          have : 0 ≤ s₀ - s := sub_nonneg.mpr hs_le
          have : 0 ≤ s₀ := by dsimp [s₀]; norm_num
          positivity
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hexp_tay (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hmul_nonneg (Real.exp_nonneg (-2 * s₀))
    rwa [← mul_assoc, ← Real.exp_add, show -2 * s₀ + 2 * (s₀ - s) = -2 * s by ring] at h2
  have hexp_bound : Real.exp (153 / 190 : ℝ) ^ 2 < 1061 / 200 := by
    have hb := Real.exp_bound' (x := 153 / 190) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hb' : Real.exp (153 / 190 : ℝ) < 23 / 10 := by linarith
    nlinarith [Real.exp_pos (153 / 190 : ℝ)]
  have hnorm_ge : ‖S.realOperator (7 / 20) v‖ ≤ ‖S.realOperator (7 / 20)‖ := by
    simpa [hv_norm] using (S.realOperator (7 / 20)).le_opNorm v
  have h_final_sq : Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal + 7 / 10) ^ 2 <
      1061 / 200 := by
    have hle := Real.exp_le_exp.mpr
      (show 2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal + 7 / 10 ≤ 153 / 190 by linarith)
    nlinarith [Real.exp_pos (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal + 7 / 10),
      Real.exp_pos (153 / 190 : ℝ)]
  have h_core : Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal + 7 / 10) <
      Real.sqrt (1 + 2 * s₀ + 2 * s₀ ^ 2) := by
    have h1061 : 1 + 2 * s₀ + 2 * s₀ ^ 2 = 1061 / 200 := by dsimp [s₀]; norm_num
    rw [h1061, Real.lt_sqrt (Real.exp_nonneg _)]
    exact h_final_sq
  have h_rhs : Real.exp (-s₀) * Real.sqrt (1 + 2 * s₀ + 2 * s₀ ^ 2) ≤
      ‖S.realOperator (7 / 20) v‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [hSv_sq, mul_pow, Real.sq_sqrt (by dsimp [s₀]; positivity),
      show Real.exp (-s₀) ^ 2 = Real.exp (-2 * s₀) by rw [sq, ← Real.exp_add]; congr 1; ring]
    exact hmono_sq
  have h_ineq : Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal) * 1 ^ 2 <
      Real.exp (7 / 20) * ‖S.realOperator (7 / 20)‖ := by
    have hmul := mul_lt_mul_of_pos_left h_core (Real.exp_pos (7 / 20 - s₀))
    have hleft : Real.exp (7 / 20 - s₀) *
        Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal + 7 / 10) =
        Real.exp (2 * (riccatiCriticalTime (fun _ ↦ 1) 20).toReal) * 1 ^ 2 := by
      rw [one_pow, mul_one, ← Real.exp_add]; congr 1; dsimp [s₀]; ring
    have hright : Real.exp (7 / 20 - s₀) * Real.sqrt (1 + 2 * s₀ + 2 * s₀ ^ 2) =
        Real.exp (7 / 20) * (Real.exp (-s₀) * Real.sqrt (1 + 2 * s₀ + 2 * s₀ ^ 2)) := by
      rw [show (7 / 20 - s₀ : ℝ) = 7 / 20 + -s₀ by ring, Real.exp_add, mul_assoc]
    rw [hleft, hright] at hmul
    exact hmul.trans_le (mul_le_mul_of_nonneg_left (h_rhs.trans hnorm_ge) (Real.exp_nonneg _))
  exact ⟨hS_lin, hS_rad, hS_norm, ha_lt, h_ineq⟩

/-! ### Section 2: Section 5 primal extremal regularity and IBP counterexamples -/

/-- Helffer's Section 5 primal extremal candidate
$u_p(s) = \exp(-\int_s^a \psi_{m, p}(r)\,dr)$ built from the unmodified Riccati solution
`riccatiSolution m p` (with $u_p(s) = 0$ for $s \le 0$). -/
def helfferPrimalCandidate (m : ℝ → ℝ) (p a s : ℝ) : ℝ :=
  if 0 < s then Real.exp (-∫ r in s..a, riccatiSolution m p r) else 0

/-- Equational unfolding of `helfferPrimalCandidate`. -/
theorem helfferPrimalCandidate_def (m : ℝ → ℝ) (p a s : ℝ) :
    helfferPrimalCandidate m p a s =
      if 0 < s then Real.exp (-∫ r in s..a, riccatiSolution m p r) else 0 := by
  rw [helfferPrimalCandidate]

private lemma hasDerivAt_tan_mul_sub_one {p a s : ℝ} (hp : 1 < p) (ha_pi : a < Real.pi / 2)
    (hs : s ∈ Icc 0 a) :
    HasDerivAt (fun r ↦ (p - 1) * Real.tan r)
      (riccatiInvField (fun _ ↦ 1) p s ((p - 1) * Real.tan s)) s := by
  have hcos_ne : Real.cos s ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_gt_three], hs.2.trans_lt ha_pi⟩).ne'
  convert (Real.hasDerivAt_tan hcos_ne).const_mul (p - 1) using 1
  rw [riccatiInvField_apply,
    show derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) s = 0 from
      congr_fun (derivWithin_const (Ici 0) (1 : ℝ)) s,
    zero_div, mul_zero, zero_mul, add_zero, Real.tan_eq_sin_div_cos]
  have hc2 : Real.cos s ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
  field_simp [hc2, (sub_pos.mpr hp).ne']
  linarith [Real.sin_sq_add_cos_sq s]

private lemma monotoneOn_tan_Icc {a : ℝ} (ha_pi : a < Real.pi / 2) :
    MonotoneOn Real.tan (Icc 0 a) := by
  have hcos_ne : ∀ s ∈ Icc 0 a, Real.cos s ≠ 0 := fun s hs ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_gt_three], hs.2.trans_lt ha_pi⟩).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
    (fun s hs ↦ (Real.hasDerivAt_tan (hcos_ne s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (Real.hasDerivAt_tan (hcos_ne s
      (interior_subset hs))).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [(Real.hasDerivAt_tan (hcos_ne s (interior_subset hs))).deriv]
  positivity

private lemma riccatiInvSolution_const_one_eq_tan {p a : ℝ} (hp : 1 < p) (ha : 0 < a)
    (ha_pi : a < Real.pi / 2) (ha_lt : ENNReal.ofReal a < riccatiCriticalTime (fun _ ↦ 1) p) :
    EqOn (riccatiInvSolution (fun _ ↦ 1) p) (fun s ↦ (p - 1) * Real.tan s) (Icc 0 a) := by
  have hm_c1 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) := contDiffOn_const
  have hm_pos : ∀ s ≥ (0 : ℝ), 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let R : ℝ := max 1 ((p - 1) * |Real.tan a| + 1)
  have hR_pos : 0 < R := by positivity
  let L_lip : ℝ≥0 := ⟨(2 / (p - 1)) * R, by positivity⟩
  let η₁ : ℝ → ℝ := riccatiInvSolution (fun _ ↦ 1) p
  let η₂ : ℝ → ℝ := fun s ↦ (p - 1) * Real.tan s
  let v : ℝ → ℝ → ℝ := fun _ y ↦ (p - 1) + (1 / (p - 1)) * y ^ 2
  have hv_lip : ∀ s ∈ Ico (0 : ℝ) a, LipschitzOnWith L_lip (v s) (closedBall 0 R) := by
    intro _ _
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy₁ hy₂
    rw [Real.dist_eq, Real.dist_eq,
      show v 0 y₁ - v 0 y₂ = (1 / (p - 1)) * (y₁ + y₂) * (y₁ - y₂) by dsimp [v]; ring,
      abs_mul, abs_mul]
    have hcoeff : |(1 / (p - 1))| * |y₁ + y₂| ≤ L_lip := by
      rw [abs_of_pos (one_div_pos.mpr hp1)]
      change (1 / (p - 1)) * |y₁ + y₂| ≤ (2 / (p - 1)) * R
      have hsum : |y₁ + y₂| ≤ 2 * R := by linarith [abs_add_le y₁ y₂]
      calc (1 / (p - 1)) * |y₁ + y₂| ≤ (1 / (p - 1)) * (2 * R) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 / (p - 1)) * R := by ring
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hη₁_cont : ContinuousOn η₁ (Icc 0 a) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact (hasDerivWithinAt_riccatiInvSolution_zero hp hm_c1 hm_pos).continuousWithinAt.mono
        Icc_subset_Ici_self
    · exact (hasDerivAt_riccatiInvSolution hp hm_c1 hm_pos hs_pos
        ((ENNReal.ofReal_le_ofReal hs.2).trans_lt ha_lt)).1.continuousAt.continuousWithinAt
  have hη₁_d : ∀ s ∈ Ico 0 a, HasDerivWithinAt η₁ (v s (η₁ s)) (Ici s) s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa [v, η₁, riccatiInvSolution_zero] using
        hasDerivWithinAt_riccatiInvSolution_zero hp hm_c1 hm_pos
    · have hds := (hasDerivAt_riccatiInvSolution hp hm_c1 hm_pos hs_pos
        ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hs.2 |>.trans ha_lt)).1
      rw [riccatiInvField_apply,
        show derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) s = 0 from
          congr_fun (derivWithin_const (Ici 0) (1 : ℝ)) s,
        zero_div, mul_zero, zero_mul, add_zero] at hds
      simpa [v, η₁] using hds.hasDerivWithinAt
  have hη₁_mem : ∀ s ∈ Ico 0 a, η₁ s ∈ closedBall 0 R := fun s hs ↦ by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp only [η₁, riccatiInvSolution_zero, abs_zero]; positivity
    · have h01 := (hasDerivAt_riccatiInvSolution hp hm_c1 hm_pos hs_pos
        ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hs.2 |>.trans ha_lt)).2
      rw [abs_of_pos h01.1]
      exact h01.2.le.trans (le_max_left _ _)
  have hη₂_d : ∀ s ∈ Icc 0 a, HasDerivAt η₂ (v s (η₂ s)) s := fun s hs ↦ by
    have h := hasDerivAt_tan_mul_sub_one hp ha_pi hs
    rw [riccatiInvField_apply,
      show derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) s = 0 from
        congr_fun (derivWithin_const (Ici 0) (1 : ℝ)) s,
      zero_div, mul_zero, zero_mul, add_zero] at h
    exact h
  have hη₂_cont : ContinuousOn η₂ (Icc 0 a) :=
    fun s hs ↦ (hη₂_d s hs).continuousAt.continuousWithinAt
  have hη₂_mem : ∀ s ∈ Ico 0 a, η₂ s ∈ closedBall 0 R := fun s hs ↦ by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hmono := monotoneOn_tan_Icc ha_pi
    have hnn : 0 ≤ Real.tan s :=
      Real.tan_zero ▸ hmono (left_mem_Icc.mpr ha.le) (Ico_subset_Icc_self hs) hs.1
    have hle : Real.tan s ≤ Real.tan a :=
      hmono (Ico_subset_Icc_self hs) (right_mem_Icc.mpr ha.le) hs.2.le
    rw [show η₂ s = (p - 1) * Real.tan s from rfl, abs_of_nonneg (by positivity)]
    have : (p - 1) * Real.tan s ≤ (p - 1) * |Real.tan a| + 1 := by
      nlinarith [le_abs_self (Real.tan a)]
    exact this.trans (le_max_right _ _)
  exact ODE_solution_unique_of_mem_Icc_right hv_lip hη₁_cont hη₁_d hη₁_mem hη₂_cont
    (fun s hs ↦ (hη₂_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hη₂_mem
    (by simp [riccatiInvSolution_zero])

/-- Counterexample refuting Helffer's Section 5 primal membership and IBP claim (lines 814–823)
at $p = 3$ and $m \equiv 1$: Helffer's $(1, 3)$-harmonic extremal candidate
$u_3(s) = \exp(-\int_s^a \psi_{1,3}(r)\,dr) = (\sin s / \sin a)^{1/2}$ does not have derivative in
$L^3(]0, a[)$, so no function in $W^{1,3}(]0, a[)$ represents $u_3$. -/
theorem not_memLp_helffer_primal_p3 {a : ℝ} (ha : 0 < a)
    (ha_lt : ENNReal.ofReal a < riccatiCriticalTime (fun _ ↦ 1) 3) :
    ¬ MemLp (deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a)) (ENNReal.ofReal 3)
        (volume.restrict (Ioo 0 a)) ∧
      ¬ ∃ U : IntervalW1p 0 a 3,
        ∀ᵐ s ∂volume.restrict (Ioo 0 a),
          TauCeti.W1p.value U s = helfferPrimalCandidate (fun _ ↦ 1) 3 a s := by
  have hp3 : (1 : ℝ) < 3 := by norm_num
  have ha_le : a ≤ 1 / 2 := by
    have hle := riccatiCriticalTime_const_one_le hp3
    have hlt := (ENNReal.ofReal_lt_iff_lt_toReal ha.le
      (riccatiCriticalTime_const_one_lt_top hp3).ne).mp ha_lt
    linarith
  have ha_pi : a < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hη := riccatiInvSolution_const_one_eq_tan hp3 ha ha_pi ha_lt
  have hsin_pos : ∀ s ∈ Ioc 0 a, 0 < Real.sin s := fun s hs ↦
    Real.sin_pos_of_mem_Ioo ⟨hs.1, hs.2.trans_lt (by linarith [Real.pi_gt_three])⟩
  have hcos_pos : ∀ s ∈ Ioc 0 a, 0 < Real.cos s := fun s hs ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_gt_three], hs.2.trans_lt ha_pi⟩
  have hψ_eq : ∀ s ∈ Ioc 0 a,
      riccatiSolution (fun _ ↦ 1) 3 s = Real.cos s / (2 * Real.sin s) := fun s hs ↦ by
    rw [riccatiSolution_apply, hη (Ioc_subset_Icc_self hs)]
    dsimp only
    rw [Real.tan_eq_sin_div_cos]
    field_simp [(hsin_pos s hs).ne', (hcos_pos s hs).ne']; norm_num
  have hu_eq : ∀ s ∈ Ioc 0 a,
      helfferPrimalCandidate (fun _ ↦ 1) 3 a s = Real.sqrt (Real.sin s / Real.sin a) := by
    intro s hs
    simp only [helfferPrimalCandidate_def, hs.1, ↓reduceIte]
    let L : ℝ → ℝ := fun r ↦ (1 / 2) * Real.log (Real.sin r)
    have hL_deriv : ∀ r ∈ Icc s a, HasDerivAt L (Real.cos r / (2 * Real.sin r)) r := fun r hr ↦ by
      have hsr : 0 < Real.sin r := hsin_pos r ⟨hs.1.trans_le hr.1, hr.2⟩
      convert ((Real.hasDerivAt_sin r).log hsr.ne').const_mul (1 / 2) using 1
      ring
    have hL_cont : ContinuousOn L (Icc s a) :=
      fun r hr ↦ (hL_deriv r hr).continuousAt.continuousWithinAt
    have hcont_rhs : ContinuousOn (fun r ↦ Real.cos r / (2 * Real.sin r)) (Icc s a) :=
      Real.continuous_cos.continuousOn.div (continuousOn_const.mul Real.continuous_sin.continuousOn)
        fun r hr ↦ mul_ne_zero two_ne_zero (hsin_pos r ⟨hs.1.trans_le hr.1, hr.2⟩).ne'
    have hint : ∫ r in s..a, riccatiSolution (fun _ ↦ 1) 3 r =
        (1 / 2) * Real.log (Real.sin a / Real.sin s) := by
      have h1 : ∫ r in s..a, riccatiSolution (fun _ ↦ 1) 3 r =
          ∫ r in s..a, Real.cos r / (2 * Real.sin r) :=
        intervalIntegral.integral_congr fun r hr ↦
          hψ_eq r ⟨hs.1.trans_le (uIcc_of_le hs.2 ▸ hr).1, (uIcc_of_le hs.2 ▸ hr).2⟩
      rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hL_cont
        (fun r hr ↦ hL_deriv r (Ioo_subset_Icc_self hr))
        ((uIcc_of_le hs.2 ▸ hcont_rhs).intervalIntegrable)]
      dsimp only [L]
      rw [← mul_sub, Real.log_div (hsin_pos a ⟨ha, le_rfl⟩).ne' (hsin_pos s hs).ne']
    rw [hint, neg_mul_eq_mul_neg, ← Real.log_inv, inv_div, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (div_pos (hsin_pos s hs) (hsin_pos a ⟨ha, le_rfl⟩))]
    ring_nf
  have hdu_eq : ∀ s ∈ Ioo 0 a,
      deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a) s =
        Real.cos s / (2 * Real.sqrt (Real.sin a) * Real.sqrt (Real.sin s)) := by
    intro s hs
    have hsa := hsin_pos a ⟨ha, le_rfl⟩
    have hss := hsin_pos s ⟨hs.1, hs.2.le⟩
    have hd_sqrt : HasDerivAt (fun r ↦ Real.sqrt (Real.sin r / Real.sin a))
        ((Real.cos s / Real.sin a) / (2 * Real.sqrt (Real.sin s / Real.sin a))) s := by
      have hd1 : HasDerivAt (fun r ↦ (Real.sin r / Real.sin a) ^ (1 / 2 : ℝ))
          ((Real.cos s / Real.sin a) * (1 / 2 : ℝ) *
            (Real.sin s / Real.sin a) ^ ((1 / 2 : ℝ) - 1)) s :=
        ((Real.hasDerivAt_sin s).div_const (Real.sin a)).rpow_const
          (Or.inl (div_pos hss hsa).ne')
      simp_rw [← Real.sqrt_eq_rpow] at hd1
      refine hd1.congr_deriv ?_
      have hx : 0 < Real.sin s / Real.sin a := div_pos hss hsa
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
        ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hx).ne']
    have hlocal : (helfferPrimalCandidate (fun _ ↦ 1) 3 a) =ᶠ[𝓝 s]
        fun r ↦ Real.sqrt (Real.sin r / Real.sin a) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact hu_eq r ⟨hr.1, hr.2.le⟩
    rw [hlocal.deriv_eq, hd_sqrt.deriv, Real.sqrt_div hss.le]
    have hsq : Real.sqrt (Real.sin a) ^ 2 = Real.sin a := Real.sq_sqrt hsa.le
    field_simp [hsa.ne', (Real.sqrt_pos.mpr hss).ne', (Real.sqrt_pos.mpr hsa).ne']
    rw [hsq]
  have hnot_mem : ¬ MemLp (deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a)) (ENNReal.ofReal 3)
      (volume.restrict (Ioo 0 a)) := by
    intro hmem
    have hint3 : IntegrableOn (fun s ↦ ‖deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a) s‖ ^ (3 : ℝ))
        (Ioo 0 a) volume := by
      have h := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 3)).ne'
        ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    let c₀ : ℝ := Real.cos a / (2 * Real.sqrt (Real.sin a))
    have hc₀_pos : 0 < c₀ := div_pos (hcos_pos a ⟨ha, le_rfl⟩)
      (mul_pos two_pos (Real.sqrt_pos.mpr (hsin_pos a ⟨ha, le_rfl⟩)))
    have hc_cos : ∀ s ∈ Ioo 0 a, Real.cos a ≤ Real.cos s := fun s hs ↦
      Real.strictAntiOn_cos.antitoneOn
        ⟨hs.1.le, hs.2.le.trans (by linarith [Real.pi_gt_three])⟩
        ⟨ha.le, by linarith [Real.pi_gt_three]⟩ hs.2.le
    have hlow : ∀ s ∈ Ioo 0 a, c₀ ^ (3 : ℝ) * s ^ (-3 / 2 : ℝ) ≤
        ‖deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a) s‖ ^ (3 : ℝ) := fun s hs ↦ by
      have hcos_nn : 0 ≤ Real.cos s := (hcos_pos s ⟨hs.1, hs.2.le⟩).le
      rw [hdu_eq s hs, Real.norm_of_nonneg (by positivity)]
      have hge_base : c₀ * s ^ (-1 / 2 : ℝ) ≤
          Real.cos s / (2 * Real.sqrt (Real.sin a) * Real.sqrt (Real.sin s)) := by
        rw [show s ^ (-1 / 2 : ℝ) = (Real.sqrt s)⁻¹ by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]; norm_num,
          show c₀ * (Real.sqrt s)⁻¹ = Real.cos a / (2 * Real.sqrt (Real.sin a) * Real.sqrt s) by
            dsimp [c₀]; ring]
        have hsin_nn : 0 ≤ Real.sin s := (hsin_pos s ⟨hs.1, hs.2.le⟩).le
        have hsina_nn : 0 ≤ Real.sin a := (hsin_pos a ⟨ha, le_rfl⟩).le
        have hden_pos : 0 < 2 * Real.sqrt (Real.sin a) * Real.sqrt (Real.sin s) :=
          mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hsin_pos a ⟨ha, le_rfl⟩)))
            (Real.sqrt_pos.mpr (hsin_pos s ⟨hs.1, hs.2.le⟩))
        exact div_le_div₀ hcos_nn (hc_cos s hs) hden_pos
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sin_le hs.1.le)) (by positivity))
      calc c₀ ^ (3 : ℝ) * s ^ (-3 / 2 : ℝ)
          = (c₀ * s ^ (-1 / 2 : ℝ)) ^ (3 : ℝ) := by
            have hsnn : 0 ≤ s ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hs.1.le _
            rw [Real.mul_rpow hc₀_pos.le hsnn, ← Real.rpow_mul hs.1.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hs.1.le _))
            hge_base (by norm_num)
    let M : ℝ := ∫ s in Ioo 0 a, ‖deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a) s‖ ^ (3 : ℝ)
    let ε : ℝ :=
      min (a / 2) ((2 * c₀ ^ (3 : ℝ) / (M + 2 * c₀ ^ (3 : ℝ) * a ^ (-1 / 2 : ℝ) + 1)) ^ 2)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < a := (min_le_left _ _).trans_lt (half_lt_self ha)
    have h_int_eps : ∫ s in Ioo ε a, c₀ ^ (3 : ℝ) * s ^ (-3 / 2 : ℝ) ≤ M := by
      have hint_low : IntegrableOn (fun s ↦ c₀ ^ (3 : ℝ) * s ^ (-3 / 2 : ℝ)) (Ioo ε a) volume :=
        ((continuousOn_const.mul ((continuousOn_id' (Icc ε a)).rpow_const
          fun (s : ℝ) (hs : s ∈ Icc ε a) ↦
            Or.inl (lt_of_lt_of_le hε_pos hs.1).ne')).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      calc ∫ s in Ioo ε a, c₀ ^ (3 : ℝ) * s ^ (-3 / 2 : ℝ)
          ≤ ∫ s in Ioo ε a, ‖deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a) s‖ ^ (3 : ℝ) :=
            setIntegral_mono_on hint_low (hint3.mono_set (Ioo_subset_Ioo_left hε_pos.le))
              measurableSet_Ioo fun s hs ↦ hlow s ⟨hε_pos.trans hs.1, hs.2⟩
        _ ≤ M := setIntegral_mono_set hint3 (ae_of_all _ fun _ ↦ by positivity)
            (Eventually.of_forall (Ioo_subset_Ioo_left hε_pos.le))
    have h_eval : ∫ s in Ioo ε a, c₀ ^ (3 : ℝ) * s ^ (-3 / 2 : ℝ) =
        2 * c₀ ^ (3 : ℝ) * (ε ^ (-1 / 2 : ℝ) - a ^ (-1 / 2 : ℝ)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_lt.le,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hε_pos ha⟩)]
      norm_num; ring
    rw [h_eval, show ε ^ (-1 / 2 : ℝ) = (Real.sqrt ε)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε_pos.le]; norm_num] at h_int_eps
    have hsqrt_le : Real.sqrt ε ≤
        2 * c₀ ^ (3 : ℝ) / (M + 2 * c₀ ^ (3 : ℝ) * a ^ (-1 / 2 : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ 2 * c₀ ^ (3 : ℝ) / (M + 2 * c₀ ^ (3 : ℝ) * a ^ (-1 / 2 : ℝ) + 1))]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have h_div_lt : M + 2 * c₀ ^ (3 : ℝ) * a ^ (-1 / 2 : ℝ) + 1 ≤
        2 * c₀ ^ (3 : ℝ) * (Real.sqrt ε)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hε_pos), mul_comm]
      exact (le_div_iff₀ (by positivity :
        0 < M + 2 * c₀ ^ (3 : ℝ) * a ^ (-1 / 2 : ℝ) + 1)).mp hsqrt_le
    linarith
  refine ⟨hnot_mem, ?_⟩
  rintro ⟨U, hU⟩
  have hcont_u : ContinuousOn (helfferPrimalCandidate (fun _ ↦ 1) 3 a) (Ioo 0 a) :=
    (((Real.continuous_sin.continuousOn).div_const _).sqrt).congr
      fun s hs ↦ hu_eq s ⟨hs.1, hs.2.le⟩
  have heq_on : EqOn (w1pRep ha U) (helfferPrimalCandidate (fun _ ↦ 1) 3 a) (Ioo 0 a) :=
    Measure.eqOn_open_of_ae_eq ((value_ae_eq_w1pRep ha U).symm.trans hU) isOpen_Ioo
      (continuous_w1pRep ha U).continuousOn hcont_u
  have hderiv_ae1 : deriv (helfferPrimalCandidate (fun _ ↦ 1) 3 a) =ᵐ[volume.restrict (Ioo 0 a)]
      deriv (w1pRep ha U) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ (heq_on hr).symm).deriv_eq
  have hmemU : MemLp (w1pDeriv U) (ENNReal.ofReal 3) (volume.restrict (Ioo 0 a)) :=
    memLp_w1pDeriv (by norm_num) U
  exact hnot_mem (hmemU.ae_eq (hderiv_ae1.trans (deriv_w1pRep_ae_eq ha U)).symm)

/-- Derivative discrepancy of Helffer's Section 5 IBP quantity
$m(s)^p \psi_{m,p}(s)^{p-1} u_p(s)^p$: for $p \ne 2$ and $m \equiv 1$, its derivative equals
$(u_p'(s))^p - u_p(s)^p + u_p(s)^p (-(p-2)(p-1)\psi_{1,p}(s)^p + (1 - \psi_{1,p}(s)^{p-2}))$,
strictly exceeding $(u_p'(s))^p - u_p(s)^p$ on $(0, a)$ whenever $1 < p < 2$. -/
theorem hasDerivAt_helffer_ibp_const_one {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a)
    (ha_lt : ENNReal.ofReal a < riccatiCriticalTime (fun _ ↦ 1) p) {s : ℝ} (hs : s ∈ Ioo 0 a) :
    let u := helfferPrimalCandidate (fun _ ↦ 1) p a
    let ψ := riccatiSolution (fun _ ↦ 1) p
    HasDerivAt (fun r ↦ ψ r ^ (p - 1) * u r ^ p)
      ((deriv u s ^ p - u s ^ p) +
        u s ^ p * (-(p - 2) * (p - 1) * ψ s ^ p + (1 - ψ s ^ (p - 2)))) s := by
  intro u ψ
  have hm_c1 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) := contDiffOn_const
  have hm_pos : ∀ r ≥ (0 : ℝ), 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  have hp_pos : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hψ_d : ∀ r ∈ Ioo 0 a,
      HasDerivAt ψ (-((p - 1) * ψ r ^ 2 + 1 / (p - 1))) r ∧ 1 < ψ r := fun r hr ↦ by
    have hlt := (ENNReal.ofReal_lt_ofReal_iff ha).mpr hr.2 |>.trans ha_lt
    have hd := hasDerivAt_riccatiSolution hp hm_c1 hm_pos hr.1 hlt
    rw [logDeriv_apply, deriv_const, zero_div, mul_zero, zero_mul, add_zero] at hd
    exact ⟨hd, riccatiSolution_gt_one hp hm_c1 hm_pos hr.1 hlt⟩
  have hψ_cont : ContinuousOn ψ (Icc (s / 2) a) := fun r hr ↦ by
    have hlt := (ENNReal.ofReal_le_ofReal hr.2).trans_lt ha_lt
    exact (hasDerivAt_riccatiSolution hp hm_c1 hm_pos ((half_pos hs.1).trans_le hr.1)
      hlt).continuousAt.continuousWithinAt
  have hd_int : HasDerivAt (fun x ↦ ∫ r in x..a, ψ r) (-ψ s) s := by
    have hψ_int : IntervalIntegrable ψ volume s a :=
      (hψ_cont.mono
        (uIcc_of_le hs.2.le ▸ Icc_subset_Icc_left (half_le_self hs.1.le))).intervalIntegrable
    simpa using intervalIntegral.integral_hasDerivAt_left hψ_int
      ((hψ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
        ⟨half_lt_self hs.1, hs.2⟩)
      (hψ_cont.continuousAt (Icc_mem_nhds (half_lt_self hs.1) hs.2))
  have hu_pos : 0 < u s := by
    dsimp only [u, helfferPrimalCandidate]; rw [ite_eq_left hs.1]; exact Real.exp_pos _
  have hu_deriv : HasDerivAt u (ψ s * u s) s := by
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (-∫ r in x..a, ψ r))
        (ψ s * Real.exp (-∫ r in s..a, ψ r)) s := by
      convert hd_int.neg.exp using 1; simp only [Pi.neg_apply]; ring
    rw [show u s = Real.exp (-∫ r in s..a, ψ r) by
      dsimp only [u, helfferPrimalCandidate]; rw [ite_eq_left hs.1]]
    refine hd_exp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun x hx ↦ ?_)
    dsimp only [u, helfferPrimalCandidate]; rw [ite_eq_left (mem_Ioi.mp hx)]
  have hψs := (hψ_d s hs).2
  have hψp_d : HasDerivAt (fun r ↦ ψ r ^ (p - 1)) ((p - 1) * ψ s ^ (p - 2) *
      (-((p - 1) * ψ s ^ 2 + 1 / (p - 1)))) s := by
    convert (hψ_d s hs).1.rpow_const (Or.inl (zero_lt_one.trans hψs).ne') using 1
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  have hup_d : HasDerivAt (fun r ↦ u r ^ p) (p * ψ s * u s ^ p) s := by
    convert hu_deriv.rpow_const (Or.inl hu_pos.ne') using 1
    rw [Real.rpow_sub_one hu_pos.ne']; field_simp [hu_pos.ne']
  convert hψp_d.mul hup_d using 1
  rw [hu_deriv.deriv, Real.mul_rpow (zero_lt_one.trans hψs).le hu_pos.le]
  have hψ_a : ψ s ^ p = ψ s ^ (p - 2) * ψ s ^ 2 := by
    rw [← Real.rpow_natCast (ψ s) 2, ← Real.rpow_add (zero_lt_one.trans hψs)]; congr 1; ring
  have hψ_b : ψ s ^ (p - 1) = ψ s ^ (p - 2) * ψ s := by
    rw [← Real.rpow_add_one (zero_lt_one.trans hψs).ne']; congr 1; ring
  rw [hψ_a, hψ_b]
  field_simp [hp1]; ring

/-- Refutation of Helffer's Section 5 integration-by-parts equality (lines 820–823) at $p = 3/2$,
$m \equiv 1$, and $a = 1/2$: $u_{3/2}(s) = (\sin s / \sin(1/2))^2 \in W^{1, 3/2}(]0, 1/2[)$, yet
$\int_0^{1/2} (|u_{3/2}'(s)|^{3/2} - |u_{3/2}(s)|^{3/2})\,ds < \psi_{1, 3/2}(1/2)^{1/2}$. -/
theorem helffer_primal_ibp_strict_lt_p3_2 :
    ENNReal.ofReal (1 / 2) < riccatiCriticalTime (fun _ ↦ 1) (3 / 2) ∧
      let u := helfferPrimalCandidate (fun _ ↦ 1) (3 / 2) (1 / 2)
      (∃ U : IntervalW1p 0 (1 / 2) (3 / 2),
        U ∈ sobolevH (by norm_num : (0 : ℝ) < 1 / 2) ∧
          ∀ s ∈ Icc 0 (1 / 2), w1pRep (by norm_num : (0 : ℝ) < 1 / 2) U s = u s) ∧
      ∫ s in Ioo 0 (1 / 2), (|deriv u s| ^ (3 / 2 : ℝ) - |u s| ^ (3 / 2 : ℝ)) <
        riccatiSolution (fun _ ↦ 1) (3 / 2) (1 / 2) ^ ((3 / 2 : ℝ) - 1) := by
  have hp : (1 : ℝ) < 3 / 2 := by norm_num
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 3 / 5 := by norm_num
  have hb_pi : (3 / 5 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have ha_pi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hm_c1 : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) := contDiffOn_const
  have hm_pos : ∀ r ≥ (0 : ℝ), 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  have htan_b_lt : Real.tan (3 / 5) < 2 := by
    have hcos_lb : 3 / 10 < Real.cos (3 / 5) := by
      have hsin : Real.sin (3 / 10) ≤ 3 / 10 := Real.sin_le (by norm_num)
      rw [show (3 / 5 : ℝ) = 2 * (3 / 10) by norm_num, Real.cos_two_mul]
      nlinarith [sq_le_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num)
        (by linarith [Real.pi_gt_three])) (by norm_num : (0 : ℝ) ≤ 3 / 10) |>.mpr hsin,
        Real.sin_sq_add_cos_sq (3 / 10)]
    have hsin_ub : Real.sin (3 / 5) ≤ 3 / 5 := Real.sin_le (by norm_num)
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
    linarith
  have hcrit_lt : ENNReal.ofReal (1 / 2) < riccatiCriticalTime (fun _ ↦ 1) (3 / 2) := by
    have hmem : (⟨3 / 5, hb.le⟩ : ℝ≥0) ∈ {a : ℝ≥0 | 0 < a ∧ ∃ η : ℝ → ℝ, η 0 = 0 ∧
        (∀ s ∈ Icc (0 : ℝ) a,
          HasDerivWithinAt η (riccatiInvField (fun _ ↦ 1) (3 / 2) s (η s)) (Icc (0 : ℝ) a) s) ∧
        ∀ s ∈ Ioo (0 : ℝ) a, 0 < η s ∧ η s < 1} := by
      refine ⟨NNReal.coe_pos.mp hb, fun s ↦ ((3 / 2 : ℝ) - 1) * Real.tan s, by simp,
        fun s hs ↦ (hasDerivAt_tan_mul_sub_one hp hb_pi hs).hasDerivWithinAt, fun s hs ↦ ?_⟩
      have hmono := monotoneOn_tan_Icc hb_pi
      have hsb_pi : (3 / 5 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have htan_pos : 0 < Real.tan s := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_mem_Ioo ⟨hs.1, hs.2.trans hsb_pi⟩)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, hsb_pi], hs.2.trans hb_pi⟩)
      have htan_le : Real.tan s ≤ Real.tan (3 / 5) :=
        hmono (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hb.le) hs.2.le
      exact ⟨by positivity, by linarith⟩
    have hle : ENNReal.ofReal (3 / 5) ≤ riccatiCriticalTime (fun _ ↦ 1) (3 / 2) := by
      rw [riccatiCriticalTime_def, ENNReal.ofReal_eq_coe_nnreal hb.le]
      exact le_sSup (mem_image_of_mem _ hmem)
    exact ((ENNReal.ofReal_lt_ofReal_iff hb).mpr (by norm_num)).trans_le hle
  refine ⟨hcrit_lt, ?_⟩
  intro u
  set ψ := riccatiSolution (fun _ ↦ 1) (3 / 2)
  have hη := riccatiInvSolution_const_one_eq_tan hp ha ha_pi hcrit_lt
  have hsin_pos : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), 0 < Real.sin s := fun s hs ↦
    Real.sin_pos_of_mem_Ioo ⟨hs.1, hs.2.trans_lt (by linarith [Real.pi_gt_three])⟩
  have hcos_pos : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), 0 < Real.cos s := fun s hs ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_gt_three], hs.2.trans_lt ha_pi⟩
  have hψ_eq : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ψ s = 2 * Real.cos s / Real.sin s := fun s hs ↦ by
    rw [show ψ s = riccatiSolution (fun _ ↦ 1) (3 / 2) s from rfl,
      riccatiSolution_apply, hη (Ioc_subset_Icc_self hs)]
    dsimp only
    rw [Real.tan_eq_sin_div_cos]
    field_simp [(hsin_pos s hs).ne', (hcos_pos s hs).ne']; ring
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) (1 / 2), u s = (Real.sin s / Real.sin (1 / 2)) ^ 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [u, helfferPrimalCandidate_def]
    · simp only [u, helfferPrimalCandidate_def, hs_pos, ↓reduceIte]
      let L : ℝ → ℝ := fun r ↦ 2 * Real.log (Real.sin r)
      have hL_deriv : ∀ r ∈ Icc s (1 / 2), HasDerivAt L (2 * Real.cos r / Real.sin r) r :=
        fun r hr ↦ by
          convert ((Real.hasDerivAt_sin r).log
            (hsin_pos r ⟨hs_pos.trans_le hr.1, hr.2⟩).ne').const_mul 2 using 1
          ring
      have hcont_rhs : ContinuousOn (fun r ↦ 2 * Real.cos r / Real.sin r) (Icc s (1 / 2)) :=
        (continuousOn_const.mul Real.continuous_cos.continuousOn).div
          Real.continuous_sin.continuousOn
          fun r hr ↦ (hsin_pos r ⟨hs_pos.trans_le hr.1, hr.2⟩).ne'
      have hint : ∫ r in s..(1 / 2), riccatiSolution (fun _ ↦ 1) (3 / 2) r =
          2 * Real.log (Real.sin (1 / 2) / Real.sin s) := by
        have h1 : ∫ r in s..(1 / 2), riccatiSolution (fun _ ↦ 1) (3 / 2) r =
            ∫ r in s..(1 / 2), 2 * Real.cos r / Real.sin r :=
          intervalIntegral.integral_congr fun r hr ↦
            hψ_eq r ⟨hs_pos.trans_le (uIcc_of_le hs.2 ▸ hr).1, (uIcc_of_le hs.2 ▸ hr).2⟩
        rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
          (fun r hr ↦ (hL_deriv r hr).continuousAt.continuousWithinAt)
          (fun r hr ↦ hL_deriv r (Ioo_subset_Icc_self hr))
          ((uIcc_of_le hs.2 ▸ hcont_rhs).intervalIntegrable)]
        dsimp only [L]
        rw [← mul_sub, Real.log_div (hsin_pos (1 / 2) ⟨ha, le_rfl⟩).ne'
          (hsin_pos s ⟨hs_pos, hs.2⟩).ne']
      rw [hint, neg_mul_eq_mul_neg, ← Real.log_inv, inv_div, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (div_pos (hsin_pos s ⟨hs_pos, hs.2⟩) (hsin_pos (1 / 2) ⟨ha, le_rfl⟩))]
      push_cast; ring_nf
  have hdu_all : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun r ↦ (Real.sin r / Real.sin (1 / 2)) ^ 2)
        (2 * Real.sin s * Real.cos s / Real.sin (1 / 2) ^ 2) s := fun s _ ↦ by
    convert (((Real.hasDerivAt_sin s).div_const (Real.sin (1 / 2))).pow 2) using 1
    ring
  have hdu_ioo : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt u (2 * Real.sin s * Real.cos s / Real.sin (1 / 2) ^ 2) s := fun s hs ↦
    (hdu_all s (Ioo_subset_Icc_self hs)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
        fun r hr ↦ hu_eq r (Ioo_subset_Icc_self hr))
  have hdu_mem : MemLp (deriv u) (ENNReal.ofReal (3 / 2)) (volume.restrict (Ioo 0 (1 / 2))) := by
    rw [memLp_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hdu_ioo s hs).deriv)]
    exact (by fun_prop : ContinuousOn (fun s ↦ 2 * Real.sin s * Real.cos s / Real.sin (1 / 2) ^ 2)
      (Icc 0 (1 / 2))).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self _
  have hu_cont : ContinuousOn u (Icc 0 (1 / 2)) :=
    (by fun_prop : ContinuousOn (fun s ↦ (Real.sin s / Real.sin (1 / 2)) ^ 2)
      (Icc 0 (1 / 2))).congr fun s hs ↦ hu_eq s hs
  have hu_ac : AbsolutelyContinuousOnInterval u 0 (1 / 2) :=
    (uIcc_of_le ha.le ▸ hu_cont).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun s hs ↦ by
        rw [min_eq_left ha.le, max_eq_right ha.le, sdiff_empty] at hs
        have hd := hdu_ioo s hs; rwa [← hd.deriv] at hd)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
        (hdu_mem.integrable (ENNReal.one_le_ofReal.mpr hp.le)))
  obtain ⟨U, ⟨hU_rep, hU_deriv⟩, _⟩ := existsUnique_intervalW1p_of_ac ha hp.le hu_ac hdu_mem
  have hψ_gt : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), 1 < ψ s := fun s hs ↦
    riccatiSolution_gt_one hp hm_c1 hm_pos hs.1
      ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hcrit_lt)
  have hU_mem : U ∈ sobolevH ha := by
    rw [mem_sobolevH_iff, mem_sobolevWST_iff, hU_rep 0 (left_mem_Icc.mpr ha.le),
      hU_rep (1 / 2) (right_mem_Icc.mpr ha.le), hu_eq 0 (left_mem_Icc.mpr ha.le),
      hu_eq (1 / 2) (right_mem_Icc.mpr ha.le)]
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · simp only [div_self (hsin_pos (1 / 2) ⟨ha, le_rfl⟩).ne', one_pow]
    filter_upwards [hU_deriv, ae_restrict_mem measurableSet_Ioo] with s hds hs
    rw [hU_rep s (Ioo_subset_Icc_self hs), hds, (hdu_ioo s hs).deriv,
      hu_eq s (Ioo_subset_Icc_self hs)]
    refine ⟨sq_nonneg _, ?_⟩
    have hψ_s := hψ_gt s ⟨hs.1, hs.2.le⟩
    rw [hψ_eq s ⟨hs.1, hs.2.le⟩, one_lt_div (hsin_pos s ⟨hs.1, hs.2.le⟩)] at hψ_s
    have hsin_s := hsin_pos s ⟨hs.1, hs.2.le⟩
    have hsin_a := hsin_pos (1 / 2) ⟨ha, le_rfl⟩
    calc (Real.sin s / Real.sin (1 / 2)) ^ 2
        = Real.sin s * Real.sin s / Real.sin (1 / 2) ^ 2 := by ring
      _ ≤ (2 * Real.cos s) * Real.sin s / Real.sin (1 / 2) ^ 2 := by gcongr
      _ = 2 * Real.sin s * Real.cos s / Real.sin (1 / 2) ^ 2 := by ring
  refine ⟨⟨U, hU_mem, hU_rep⟩, ?_⟩
  let F : ℝ → ℝ := fun s ↦ if 0 < s then ψ s ^ ((3 / 2 : ℝ) - 1) * u s ^ (3 / 2 : ℝ) else 0
  let f₁ : ℝ → ℝ := fun s ↦ |deriv u s| ^ (3 / 2 : ℝ) - |u s| ^ (3 / 2 : ℝ)
  let f₂ : ℝ → ℝ := fun s ↦
    u s ^ (3 / 2 : ℝ) * ((1 / 4) * ψ s ^ (3 / 2 : ℝ) + (1 - ψ s ^ (-1 / 2 : ℝ)))
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt F (f₁ s + f₂ s) s := by
    intro s hs
    have hd := hasDerivAt_helffer_ibp_const_one hp ha hcrit_lt hs
    have hev : F =ᶠ[𝓝 s] fun r ↦
        riccatiSolution (fun _ ↦ 1) (3 / 2) r ^ ((3 / 2 : ℝ) - 1) *
          helfferPrimalCandidate (fun _ ↦ 1) (3 / 2) (1 / 2) r ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      dsimp only [F]; rw [ite_eq_left (mem_Ioi.mp hr)]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hdu_nn : 0 ≤ deriv u s := by
      rw [(hdu_ioo s hs).deriv]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hsin_pos s ⟨hs.1, hs.2.le⟩).le)
        (hcos_pos s ⟨hs.1, hs.2.le⟩).le) (sq_nonneg _)
    have hu_nn : 0 ≤ u s := by rw [hu_eq s (Ioo_subset_Icc_self hs)]; exact sq_nonneg _
    dsimp only [f₁, f₂]
    rw [abs_of_nonneg hdu_nn, abs_of_nonneg hu_nn]
    dsimp only [u, ψ]
    simp only [riccatiSolution_apply]
    norm_num
  have hF_tendsto0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    let C : ℝ := 2 ^ (1 / 2 : ℝ) / Real.sin (1 / 2) ^ (3 : ℝ)
    have h0 : Tendsto (fun s : ℝ ↦ C * Real.sin s) (𝓝[>] 0) (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = C * Real.sin 0 by simp]
      exact tendsto_const_nhds.mul
        ((Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      simp only [F, hs.1, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans (hψ_gt s ⟨hs.1, hs.2.le⟩)).le _)
        (Real.rpow_nonneg (by rw [hu_eq s (Ioo_subset_Icc_self hs)]; exact sq_nonneg _) _)
    · filter_upwards [Ioo_mem_nhdsGT ha] with s hs
      simp only [F, hs.1, ↓reduceIte]
      have hss := hsin_pos s ⟨hs.1, hs.2.le⟩
      have hsa := hsin_pos (1 / 2) ⟨ha, le_rfl⟩
      have hsin_le1 : Real.sin s ≤ 1 := Real.sin_le_one s
      have hψ_ub : ψ s ^ ((3 / 2 : ℝ) - 1) ≤ 2 ^ (1 / 2 : ℝ) * Real.sin s ^ (-1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, hψ_eq s ⟨hs.1, hs.2.le⟩]
        calc (2 * Real.cos s / Real.sin s) ^ (1 / 2 : ℝ)
            ≤ (2 / Real.sin s) ^ (1 / 2 : ℝ) := by
              refine Real.rpow_le_rpow
                (div_nonneg (mul_nonneg zero_le_two (hcos_pos s ⟨hs.1, hs.2.le⟩).le) hss.le)
                ?_ (by norm_num)
              exact (div_le_div_iff_of_pos_right hss).mpr (by linarith [Real.cos_le_one s])
          _ = 2 ^ (1 / 2 : ℝ) * Real.sin s ^ (-1 / 2 : ℝ) := by
              rw [Real.div_rpow zero_le_two hss.le, div_eq_mul_inv, ← Real.rpow_neg hss.le]
              norm_num
      have hu_ub : u s ^ (3 / 2 : ℝ) ≤ Real.sin s ^ (3 : ℝ) / Real.sin (1 / 2) ^ (3 : ℝ) := by
        rw [hu_eq s (Ioo_subset_Icc_self hs), ← Real.rpow_natCast,
          ← Real.rpow_mul (div_nonneg hss.le hsa.le), Real.div_rpow hss.le hsa.le]; norm_num
      have hu_nonneg : 0 ≤ u s ^ (3 / 2 : ℝ) :=
        Real.rpow_nonneg (by rw [hu_eq s (Ioo_subset_Icc_self hs)]; exact sq_nonneg _) _
      calc ψ s ^ ((3 / 2 : ℝ) - 1) * u s ^ (3 / 2 : ℝ)
          ≤ (2 ^ (1 / 2 : ℝ) * Real.sin s ^ (-1 / 2 : ℝ)) *
              (Real.sin s ^ (3 : ℝ) / Real.sin (1 / 2) ^ (3 : ℝ)) :=
            mul_le_mul hψ_ub hu_ub hu_nonneg
              (mul_nonneg (by positivity) (Real.rpow_nonneg hss.le _))
        _ = C * (Real.sin s ^ (-1 / 2 : ℝ) * Real.sin s ^ (3 : ℝ)) := by dsimp [C]; ring
        _ ≤ C * Real.sin s := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add hss, show (-1 / 2 : ℝ) + 3 = 5 / 2 by norm_num]
            simpa using
              Real.rpow_le_rpow_of_exponent_ge hss hsin_le1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have hF_tendsto_a : Tendsto F (𝓝[<] (1 / 2)) (𝓝 (F (1 / 2))) := by
    have hψ_a : ContinuousAt (fun r ↦ ψ r ^ ((3 / 2 : ℝ) - 1)) (1 / 2) :=
      (hasDerivAt_riccatiSolution hp hm_c1 hm_pos ha hcrit_lt).continuousAt.rpow_const
        (Or.inl (zero_lt_one.trans (hψ_gt (1 / 2) ⟨ha, le_rfl⟩)).ne')
    have hu_a : ContinuousWithinAt (fun r ↦ u r ^ (3 / 2 : ℝ)) (Iio (1 / 2)) (1 / 2) :=
      ((hu_cont (1 / 2) (right_mem_Icc.mpr ha.le)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT ha) Ioo_subset_Icc_self)).rpow_const
        (Or.inr (by norm_num))
    exact ((hψ_a.continuousWithinAt).mul hu_a).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT ha) fun r hr ↦ by
        simp only [Pi.mul_apply, F, ite_eq_left hr.1])
      (by simp only [Pi.mul_apply, F, ite_eq_left ha])
  have hf1_int : IntegrableOn f₁ (Ioo 0 (1 / 2)) volume := by
    have hdu_p : IntegrableOn (fun s ↦ ‖deriv u s‖ ^ (3 / 2 : ℝ)) (Ioo 0 (1 / 2)) volume := by
      have h := hdu_mem.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    have hu_p : IntegrableOn (fun s ↦ ‖u s‖ ^ (3 / 2 : ℝ)) (Ioo 0 (1 / 2)) volume := by
      have h := (hu_cont.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal (3 / 2))).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    have hsub : IntegrableOn (fun s ↦ ‖deriv u s‖ ^ (3 / 2 : ℝ) - ‖u s‖ ^ (3 / 2 : ℝ))
        (Ioo 0 (1 / 2)) volume := hdu_p.sub hu_p
    simpa only [f₁, Real.norm_eq_abs] using hsub
  have hf2_pos : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 < f₂ s := fun s hs ↦ by
    have hψ_s := hψ_gt s ⟨hs.1, hs.2.le⟩
    have hu_s : 0 < u s := by
      rw [hu_eq s (Ioo_subset_Icc_self hs)]
      exact sq_pos_of_pos (div_pos (hsin_pos s ⟨hs.1, hs.2.le⟩) (hsin_pos (1 / 2) ⟨ha, le_rfl⟩))
    have hinv_lt : ψ s ^ (-1 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hψ_s (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos hu_s _) (by positivity)
  have hf2_cont : ContinuousOn f₂ (Ioo 0 (1 / 2)) := by
    have hψ_ioo : ContinuousOn ψ (Ioo 0 (1 / 2)) := fun s hs ↦
      (hasDerivAt_riccatiSolution hp hm_c1 hm_pos hs.1
        (((ENNReal.ofReal_lt_ofReal_iff ha).mpr hs.2).trans hcrit_lt)).continuousAt
          |>.continuousWithinAt
    exact (hu_cont.mono Ioo_subset_Icc_self |>.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
      ((continuousOn_const.mul (hψ_ioo.rpow_const fun _ _ ↦ Or.inr (by norm_num))).add
        (continuousOn_const.sub (hψ_ioo.rpow_const fun s hs ↦
          Or.inl (zero_lt_one.trans (hψ_gt s ⟨hs.1, hs.2.le⟩)).ne')))
  have hf2_int : IntegrableOn f₂ (Ioo 0 (1 / 2)) volume := by
    let M₂ : ℝ := (1 / Real.sin (1 / 2) ^ (3 : ℝ)) * ((1 / 4) * 2 ^ (3 / 2 : ℝ) + 1)
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M₂)).mono'
      (hf2_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
    have hss := hsin_pos s ⟨hs.1, hs.2.le⟩
    have hsa := hsin_pos (1 / 2) ⟨ha, le_rfl⟩
    rw [Real.norm_of_nonneg (hf2_pos s hs).le]
    have hu_eq' : u s ^ (3 / 2 : ℝ) = Real.sin s ^ (3 : ℝ) / Real.sin (1 / 2) ^ (3 : ℝ) := by
      rw [hu_eq s (Ioo_subset_Icc_self hs), ← Real.rpow_natCast,
        ← Real.rpow_mul (div_nonneg hss.le hsa.le), Real.div_rpow hss.le hsa.le]; norm_num
    have hψ_le : ψ s ≤ 2 / Real.sin s := by
      rw [hψ_eq s ⟨hs.1, hs.2.le⟩]
      exact div_le_div_of_nonneg_right (by linarith [Real.cos_le_one s]) hss.le
    have hψ_rpow : ψ s ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * Real.sin s ^ (-3 / 2 : ℝ) := by
      calc ψ s ^ (3 / 2 : ℝ) ≤ (2 / Real.sin s) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (zero_lt_one.trans (hψ_gt s ⟨hs.1, hs.2.le⟩)).le hψ_le (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * Real.sin s ^ (-3 / 2 : ℝ) := by
            rw [Real.div_rpow zero_le_two hss.le, div_eq_mul_inv, ← Real.rpow_neg hss.le]; norm_num
    have hsin3_le : Real.sin s ^ (3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hss.le (Real.sin_le_one s) (by norm_num)
    have hsin32_le : Real.sin s ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hss.le (Real.sin_le_one s) (by norm_num)
    dsimp only [f₂]; rw [hu_eq']
    calc (Real.sin s ^ (3 : ℝ) / Real.sin (1 / 2) ^ (3 : ℝ)) *
          ((1 / 4) * ψ s ^ (3 / 2 : ℝ) + (1 - ψ s ^ (-1 / 2 : ℝ)))
        ≤ (Real.sin s ^ (3 : ℝ) / Real.sin (1 / 2) ^ (3 : ℝ)) *
            ((1 / 4) * (2 ^ (3 / 2 : ℝ) * Real.sin s ^ (-3 / 2 : ℝ)) + 1) := by
          gcongr
          linarith [Real.rpow_nonneg (zero_lt_one.trans (hψ_gt s ⟨hs.1, hs.2.le⟩)).le (-1 / 2 : ℝ)]
      _ = (1 / Real.sin (1 / 2) ^ (3 : ℝ)) *
            ((1 / 4) * 2 ^ (3 / 2 : ℝ) * (Real.sin s ^ (3 : ℝ) * Real.sin s ^ (-3 / 2 : ℝ)) +
              Real.sin s ^ (3 : ℝ)) := by ring
      _ ≤ M₂ := by
          have hmerge :
              Real.sin s ^ (3 : ℝ) * Real.sin s ^ (-3 / 2 : ℝ) = Real.sin s ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hss]; congr 1; norm_num
          rw [hmerge]; dsimp [M₂]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [show (0 : ℝ) ≤ (1 / 4) * 2 ^ (3 / 2 : ℝ) by positivity]
  have hibp : ∫ s in (0 : ℝ)..(1 / 2), (f₁ s + f₂ s) = ψ (1 / 2) ^ ((3 / 2 : ℝ) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha hF_deriv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr (hf1_int.add hf2_int))
      hF_tendsto0 hF_tendsto_a]
    simp only [F, ha, ↓reduceIte, hu_eq (1 / 2) (right_mem_Icc.mpr ha.le),
      div_self (hsin_pos (1 / 2) ⟨ha, le_rfl⟩).ne', one_pow, Real.one_rpow, mul_one, sub_zero]
  have hf2_int_pos : 0 < ∫ s in Ioo (0 : ℝ) (1 / 2), f₂ s := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hf2_pos s hs).le) hf2_int]
    have hsupp : Ioo (0 : ℝ) (1 / 2) ⊆ Function.support f₂ := fun s hs ↦ (hf2_pos s hs).ne'
    rw [inter_eq_right.mpr hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hsum_eq : ∫ s in (0 : ℝ)..(1 / 2), (f₁ s + f₂ s) =
      (∫ s in Ioo (0 : ℝ) (1 / 2), f₁ s) + (∫ s in Ioo (0 : ℝ) (1 / 2), f₂ s) := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
      integral_add hf1_int hf2_int]
  linarith

end Papers.arxiv_2303_09320

end
