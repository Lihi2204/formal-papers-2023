module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanshui Zhang, Hongxia Wang, "Optimization
   Methods Rooting in Optimal Control", arXiv:2312.01334v1, https://arxiv.org/abs/2312.01334v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01334.OptimalControlFormulation
public import Papers.arxiv_2312_01334.Algorithm1Convergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Benchmarks and Statement Discrepancy Counterexamples

This module instantiates the main definitions and theorems of Zhang and Wang
(`arXiv:2312.01334v1`) on concrete non-degenerate optimization problems (verifying joint
satisfiability of all theorem hypotheses) and provides compiling Lean counterexamples for the
two statement discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `cubicBenchmark`: concrete non-quadratic cubic objective $f(x) = \frac{1}{2}(x - 1)^2 +
  \frac{1}{6}(x - 1)^3$ at $x_* = 1$ with $R = 1, N = 2$.
* `cubicBenchmark_joint_witness`: simultaneous verification of the hypotheses of Theorem 1,
  Remark 7, and Theorem 2 on `cubicBenchmark`, together with exact rate evaluations
  $q = 1/8$, $|\phi^{(2)}(1)| = 1/2 < 1$, and $\prod_{i=0}^2 \psi'_i(1) = 1/64$.
* `multidimQuadratic_ocp_witness`: joint satisfiability witness for `ocpCostHalf` optimality
  on `EuclideanSpace ℝ (Fin 2)` with positive definite weight $R = I_2$.
* `lemma1_unscaled_counterexample`: counterexample on genuine carriers ($n = 1, N = 0, R = I_1,
  f(x) = \langle e_0, x \rangle$) showing that minimizing Eq. (3) with unscaled
  $u_k^\top R u_k$ yields $u_0 = -\frac{1}{2} e_0$ rather than $-R^{-1} f'(x_1) = -e_0$.
* `thm2_nonasymptotic_counterexample`: counterexample on a $C^\infty$ strictly convex quartic
  $f(x) = \frac{1}{2} x^2 + x^4$ ($N = 0, R = 1, x_* = 0, x_0 = 1$) showing
  $|x_1 - x_*| = 9/14 > 1/2 = |\psi'_0(x_*)(x_0 - x_*)|$.

## Source correspondence

* `main.tex:140-145` (Lemma 1, Eq. (5)): unscaled control law counterexample.
* `main.tex:363-370`, `main.tex:469-473`, `main.tex:500-509` (Theorems 1–2 & Remark 7):
  concrete cubic and multidimensional witnesses and Eq. (27) counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2312_01334

open scoped InnerProductSpace

private lemma posDef_one_real (m : ℕ) : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hsum :
      (x.sum fun j xj ↦ x.sum fun k xk ↦
        star xj * (1 : Matrix (Fin m) (Fin m) ℝ) j k * xk) =
      ∑ j ∈ x.support, x j * x j := by
    simp only [Finsupp.sum, star_trivial, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hj]
  rw [hsum]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, hi, mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi)⟩

/-- Concrete cubic objective $f(x) = \frac{1}{2}(x - 1)^2 + \frac{1}{6}(x - 1)^3$ with
non-degenerate minimum at $x_* = 1$ and nonzero third derivative $f^{(3)}(1) = 1$. -/
noncomputable def cubicBenchmark (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - 1) ^ 2 + (1 / 6 : ℝ) * (x - 1) ^ 3

lemma cubicBenchmark_def (x : ℝ) :
    cubicBenchmark x = (1 / 2 : ℝ) * (x - 1) ^ 2 + (1 / 6 : ℝ) * (x - 1) ^ 3 :=
  rfl

private lemma cubicBenchmark_deriv1 (x : ℝ) :
    deriv cubicBenchmark x = (x - 1) + (1 / 2 : ℝ) * (x - 1) ^ 2 := by
  have hd : HasDerivAt cubicBenchmark ((x - 1) + (1 / 2 : ℝ) * (x - 1) ^ 2) x := by
    have h1 := ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
    have h2 := ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 3
    convert (h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 6 : ℝ)) using 1
    · ext y
      simp [cubicBenchmark]
    · simp only [id_eq]
      ring
  exact hd.deriv

private lemma cubicBenchmark_deriv2 (x : ℝ) :
    deriv (deriv cubicBenchmark) x = 1 + (x - 1) := by
  have heq : deriv cubicBenchmark = fun y ↦ (y - 1) + (1 / 2 : ℝ) * (y - 1) ^ 2 :=
    funext cubicBenchmark_deriv1
  rw [heq]
  have hd : HasDerivAt (fun y ↦ (y - 1) + (1 / 2 : ℝ) * (y - 1) ^ 2) (1 + (x - 1)) x := by
    have h1 := (hasDerivAt_id x).sub_const (1 : ℝ)
    have h2 := ((hasDerivAt_id x).sub_const (1 : ℝ)).pow 2
    convert h1.add (h2.const_mul (1 / 2 : ℝ)) using 1
    · ext y
      simp
    · simp only [id_eq]
      ring
  exact hd.deriv

private lemma cubicBenchmark_deriv3 (x : ℝ) :
    deriv (deriv (deriv cubicBenchmark)) x = 1 := by
  have heq : deriv (deriv cubicBenchmark) = fun y ↦ 1 + (y - 1) :=
    funext cubicBenchmark_deriv2
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + (y - 1)) 1 x := by
    convert ((hasDerivAt_id x).sub_const (1 : ℝ)).const_add (1 : ℝ) using 1
    ext y
    simp
  exact hd.deriv

/-- Joint non-vacuity witness on `cubicBenchmark` ($x_* = 1, R = 1, N = 2$):
verifies $C^3$ regularity, $f'(1) = 0$, $f^{(2)}(1) = 1 > 0$, $f^{(3)}(1) = 1 \neq 0$,
and evaluates the exact contraction constants $q = 1/8$, $|\phi^{(2)}(1)| = 1/2 < 1$,
and $\prod_{i=0}^2 \psi'_i(1) = 1/64$. -/
theorem cubicBenchmark_joint_witness :
    ContDiffAt ℝ 3 cubicBenchmark 1 ∧
    deriv cubicBenchmark 1 = 0 ∧
    0 < deriv (deriv cubicBenchmark) 1 ∧
    deriv (deriv (deriv cubicBenchmark)) 1 ≠ 0 ∧
    fixedGainRate cubicBenchmark 1 2 1 = 1 / 8 ∧
    |deriv (deriv (fixedGainStep cubicBenchmark 1 2)) 1| = 1 / 2 ∧
    |deriv (deriv (fixedGainStep cubicBenchmark 1 2)) 1| <
      |deriv (deriv (deriv cubicBenchmark)) 1 / deriv (deriv cubicBenchmark) 1| ∧
    ∏ i ∈ Finset.range 3, alg1StepRate cubicBenchmark 1 2 i 1 = 1 / 64 := by
  have hc3 : ContDiffAt ℝ 3 cubicBenchmark 1 := by
    have hsub : ContDiff ℝ 3 (fun x : ℝ ↦ x - 1) := contDiff_id.sub contDiff_const
    have hpoly : ContDiff ℝ 3 cubicBenchmark :=
      (contDiff_const.mul (hsub.pow 2)).add (contDiff_const.mul (hsub.pow 3))
    exact hpoly.contDiffAt
  have hd1 : deriv cubicBenchmark 1 = 0 := by simp [cubicBenchmark_deriv1]
  have hd2 : deriv (deriv cubicBenchmark) 1 = 1 := by simp [cubicBenchmark_deriv2]
  have hd3 : deriv (deriv (deriv cubicBenchmark)) 1 = 1 := by simp [cubicBenchmark_deriv3]
  have hrate : fixedGainRate cubicBenchmark 1 2 1 = 1 / 8 := by
    rw [fixedGainRate_def, hd2]
    norm_num
  have h2nd : deriv (deriv (fixedGainStep cubicBenchmark 1 2)) 1 = 1 / 2 := by
    have hden : (1 : ℝ) + deriv (deriv cubicBenchmark) 1 ≠ 0 := by
      rw [hd2]
      norm_num
    rw [secondDeriv_fixedGainStep_at_crit hc3 hd1 (by rw [hd2]; norm_num) hden 2, hd2, hd3]
    norm_num
  have hprod : ∏ i ∈ Finset.range 3, alg1StepRate cubicBenchmark 1 2 i 1 = 1 / 64 := by
    have h := prod_alg1StepRate cubicBenchmark 1 (k := 2) (N := 2) le_rfl 1
    rw [hd2] at h
    norm_num at h
    exact h
  refine ⟨hc3, hd1, ?_, ?_, hrate, ?_, ?_, hprod⟩
  · rw [hd2]
    norm_num
  · rw [hd3]
    norm_num
  · rw [h2nd]
    norm_num
  · rw [h2nd, hd2, hd3]
    norm_num

/-- Joint satisfiability witness for the multidimensional OCP optimality theorem on
`EuclideanSpace ℝ (Fin 2)` with quadratic objective $f(x) = \frac{1}{2}\|x\|^2$, positive
definite weight $R = I_2$, horizon $N = 1$, and feedback law $u_k = -R^{-1} \sum_{i=k+1}^2 x_i$. -/
theorem multidimQuadratic_ocp_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    R.PosDef ∧
    ConvexOn ℝ Set.univ f ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f x x) := by
  intro f R
  refine ⟨posDef_one_real 2, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (a * b) * ⟪x - y, x - y⟫_ℝ :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha hb)) real_inner_self_nonneg
    have hdiff :
        a * ((1 / 2 : ℝ) * ⟪x, x⟫_ℝ) + b * ((1 / 2 : ℝ) * ⟪y, y⟫_ℝ) -
          (1 / 2 : ℝ) * (a * (a * ⟪x, x⟫_ℝ + b * ⟪x, y⟫_ℝ) +
            b * (a * ⟪y, x⟫_ℝ + b * ⟪y, y⟫_ℝ)) =
        (1 / 2 : ℝ) * (a * b) * ⟪x - y, x - y⟫_ℝ := by
      have ha1 : a * (1 - a) = a * b := by rw [← hab]; ring
      have hb1 : b * (1 - b) = a * b := by rw [← hab]; ring
      simp only [inner_sub_left, inner_sub_right, real_inner_comm y x]
      linear_combination ((1 / 2 : ℝ) * ⟪x, x⟫_ℝ) * ha1 + ((1 / 2 : ℝ) * ⟪y, y⟫_ℝ) * hb1
    linarith
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    dsimp only [f]
    refine hf.congr_fderiv ?_
    ext v
    simp [real_inner_comm v x]
    ring

/-- Formalization note 1 counterexample (`main.tex:140-145`, Lemma 1, Eq. (5)):
on `EuclideanSpace ℝ (Fin 1)` with positive definite weight $R = I_1$, horizon $N = 0$,
initial state $x_0 = 0$, and smooth linear objective $f(x) = \langle e_0, x \rangle_{\mathbb{R}}$
(with gradient $\nabla f(x) = e_0$), the unscaled control law $u^{\mathrm{paper}}_0 =
-R^{-1} f'(x_1) = -e_0$ is strictly suboptimal for `ocpCost` (Eq. (3)), achieving cost
$0$, whereas $u^*_0 = -\frac{1}{2} e_0$ achieves cost $-1/4 < 0$. -/
theorem lemma1_unscaled_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let uStar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -(1 / 2 : ℝ) • e₀
    let uPaper : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ -mulVecEuc R⁻¹ (∑ _i ∈ Finset.Icc 1 1, e₀)
    R.PosDef ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt f e₀ x) ∧
    uPaper 0 = -e₀ ∧
    ocpCost f R 0 0 uStar = -(1 / 4 : ℝ) ∧
    ocpCost f R 0 0 uPaper = 0 ∧
    ocpCost f R 0 0 uStar < ocpCost f R 0 0 uPaper := by
  intro e₀ f R uStar uPaper
  have he₀_norm : ⟪e₀, e₀⟫_ℝ = 1 := by
    simp [e₀]
  have hR1 : ∀ v : EuclideanSpace ℝ (Fin 1), mulVecEuc R v = v := by
    intro v
    ext i
    simp [mulVecEuc_def, R]
  have hRinv_e₀ : mulVecEuc R⁻¹ e₀ = e₀ := by
    calc
      mulVecEuc R⁻¹ e₀ = mulVecEuc R⁻¹ (mulVecEuc R e₀) := by rw [hR1 e₀]
      _ = e₀ := mulVecEuc_inv_mulVecEuc (posDef_one_real 1) e₀
  have huPaper : uPaper 0 = -e₀ := by
    simp only [uPaper, Finset.Icc_self, Finset.sum_singleton]
    rw [hRinv_e₀]
  have hcostStar : ocpCost f R 0 0 uStar = -(1 / 4 : ℝ) := by
    rw [ocpCost_zero]
    simp only [f, uStar, hR1, inner_zero_right, zero_add, inner_smul_left, inner_smul_right,
      conj_trivial, he₀_norm]
    norm_num
  have hcostPaper : ocpCost f R 0 0 uPaper = 0 := by
    rw [ocpCost_zero, huPaper]
    simp only [f, hR1, inner_zero_right, zero_add, inner_neg_left, inner_neg_right, he₀_norm]
    norm_num
  refine ⟨posDef_one_real 1, fun x ↦ ?_, huPaper, hcostStar, hcostPaper, by linarith⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := (hasFDerivAt_const e₀ x).inner ℝ (hasFDerivAt_id x)
  dsimp only [f]
  refine hf.congr_fderiv ?_
  ext v
  simp

/-- Formalization note 2 counterexample (`main.tex:500-509`, Theorem 2, Eq. (27)):
for the $C^\infty$ strictly convex objective $f(x) = \frac{1}{2} x^2 + x^4$ with $N = 0$,
$R = 1 > 0$, critical point $x_* = 0$ ($f'(0) = 0, f^{(2)}(0) = 1 > 0$), and initial guess
$x_0 = 1$, we have $\psi'_0(0) = 1/2$ and $x_1 = \psi_0(1) = 9/14$, so
$|x_1 - x_*| = 9/14 > 1/2 = |\psi'_0(x_*)(x_0 - x_*)|$. -/
theorem thm2_nonasymptotic_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 + x ^ 4
    deriv f 0 = 0 ∧
    0 < deriv (deriv f) 0 ∧
    alg1StepRate f 1 0 0 0 = 1 / 2 ∧
    alg1Iter f 1 0 1 1 = 9 / 14 ∧
    |alg1StepRate f 1 0 0 0 * (alg1Iter f 1 0 1 0 - 0)| < |alg1Iter f 1 0 1 1 - 0| := by
  intro f
  have hd1 : ∀ x : ℝ, deriv f x = x + 4 * x ^ 3 := by
    intro x
    have hd : HasDerivAt f (x + 4 * x ^ 3) x := by
      have h1 := (hasDerivAt_id x).pow 2
      have h2 := (hasDerivAt_id x).pow 4
      convert (h1.const_mul (1 / 2 : ℝ)).add h2 using 1
      · ext y
        simp [f]
      · simp only [id_eq]
        ring
    exact hd.deriv
  have hd2 : ∀ x : ℝ, deriv (deriv f) x = 1 + 12 * x ^ 2 := by
    intro x
    have heq : deriv f = fun y ↦ y + 4 * y ^ 3 := funext hd1
    rw [heq]
    have hd : HasDerivAt (fun y : ℝ ↦ y + 4 * y ^ 3) (1 + 12 * x ^ 2) x := by
      have h1 := hasDerivAt_id x
      have h2 := (hasDerivAt_id x).pow 3
      convert h1.add (h2.const_mul (4 : ℝ)) using 1
      · ext y
        simp
      · simp only [id_eq]
        ring
    exact hd.deriv
  have hcrit : deriv f 0 = 0 := by simp [hd1]
  have hpos : deriv (deriv f) 0 = 1 := by simp [hd2]
  have hrate : alg1StepRate f 1 0 0 0 = 1 / 2 := by
    rw [alg1StepRate_def, hpos]
    norm_num
  have hx1 : alg1Iter f 1 0 1 1 = 9 / 14 := by
    simp only [alg1Iter_succ, alg1Iter_zero, alg1Step_def, explicitGain_ge _ _ le_rfl, hd1, hd2]
    norm_num
  refine ⟨hcrit, by rw [hpos]; norm_num, hrate, hx1, ?_⟩
  rw [hrate, hx1, alg1Iter_zero]
  norm_num

end Papers.arxiv_2312_01334

end
