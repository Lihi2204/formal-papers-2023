module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi Zhou, "Finite-sample analysis of
   rotation operator under $l_2$ norm and $l_\infty$ norm", arXiv:2309.04867 (v1),
   https://arxiv.org/abs/2309.04867. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2309_04867.Preliminaries

/-!
# Finite-Sample Analysis Under the $\ell_2$ Norm

This module formalizes the deterministic $\ell_2$-norm convergence and finite-sample analysis of
the two-dimensional rotation operator under Krasnoselskii–Mann (KM) iteration:

- The normalized $\ell_2$ Krasnoselskii–Mann update `kmL2NormalizedStep`, its unconditional
  equivalence with standard Krasnoselskii averaging `kmL2NormalizedStep_eq_krasnoselskiiAvg`
  (including at the origin $x = 0$), and the one-indexed KM sequence `kmL2Seq` together with its
  constant-step-size iteration characterization `kmL2Seq_const_eq_iterate`.
- Exact Euclidean operator norm `opNorm_rotL2_eq_one` ($\|R(\theta)\|_2 = 1$) and global
  non-expansiveness `rotL2_nonexpansive` of the 2D rotation operator.
- The averaged rotation matrix `avgRotMatrix` and continuous linear operator `avgRotL2`, the
  orthogonality identity `avgRotMatrix_transpose_mul_self` for $P^\top P$, the contraction factor
  `l2ContractionFactor` ($g(\theta, \alpha) = (\alpha - 1)^2 + 2\alpha(1 - \alpha)\cos\theta +
  \alpha^2$), strict contraction for $\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$
  (`l2ContractionFactor_lt_one`, `contractingWith_avgRotL2`), global optimality of the midpoint
  step size $\alpha = 1/2$ (`l2ContractionFactor_one_half`, `l2ContractionFactor_ge_one_half`),
  and exact vector and operator norms (`norm_avgRotL2_sq`, `norm_avgRotL2`, `opNorm_avgRotL2`).
- Exact finite-sample distance formulas (`l2_finite_sample_eq`, `l2_finite_sample_eq_natCast`) and
  finite-sample bounds (`l2_finite_sample_bound`, `l2_finite_sample_bound_fixedPt`), the sharp
  $\theta = \pi$ specialization (`l2_finite_sample_bound_pi`,
  `l2_finite_sample_bound_pi_of_le_half`), and a counterexample witness
  (`not_l2_pi_bound_without_abs_witness`) showing that absolute values around $1 - 2\alpha$ are
  necessary when $\theta = \pi$ and $\alpha \in (1/2, 1)$.

## Main declarations

- `kmL2NormalizedStep`, `kmL2NormalizedStep_def`, `kmL2NormalizedStep_apply`,
  `kmL2NormalizedStep_eq_krasnoselskiiAvg`
- `kmL2Seq`, `kmL2Seq_def`, `kmL2Seq_zero`, `kmL2Seq_one`, `kmL2Seq_succ_of_pos`,
  `kmL2Seq_eq_krasnoselskiiMann`, `kmL2Seq_const_eq_iterate`
- `opNorm_rotL2_eq_one`, `rotL2_nonexpansive`
- `avgRotMatrix`, `avgRotMatrix_def`, `avgRotMatrix_transpose_mul_self`
- `avgRotL2`, `avgRotL2_def`, `avgRotL2_apply`, `avgRotL2_eq_krasnoselskiiAvg`,
  `avgRotL2_apply_eq_mulVec`
- `l2ContractionFactor`, `l2ContractionFactor_def`, `l2ContractionFactor_eq_quadratic`,
  `l2ContractionFactor_eq_sum_sq`, `l2ContractionFactor_nonneg`, `l2ContractionFactor_lt_one`,
  `l2ContractionFactor_pi`, `l2ContractionFactor_one_half`, `l2ContractionFactor_ge_one_half`
- `norm_avgRotL2_sq`, `norm_avgRotL2`, `opNorm_avgRotL2`, `contractingWith_avgRotL2`,
  `kmL2Seq_const_eq_iterate_avgRotL2`
- `l2_finite_sample_eq`, `l2_finite_sample_eq_natCast`, `l2_finite_sample_bound`,
  `l2_finite_sample_bound_fixedPt`, `l2_finite_sample_eq_pi`, `l2_finite_sample_bound_pi`,
  `l2_finite_sample_bound_pi_of_le_half`, `not_l2_pi_bound_without_abs_witness`

## Source correspondence

Anchored to Section 2.2 (`Problem Description: $l_2$ norm`, `root.tex` lines 151–229) of Mi Zhou,
*"Finite-sample analysis of rotation operator under $l_2$ norm and $l_\infty$ norm"*
(`arXiv:2309.04867v1`):
- Normalized $\ell_2$ KM iteration (Eq. (3)): `kmL2NormalizedStep`,
  `kmL2NormalizedStep_eq_krasnoselskiiAvg`, `kmL2Seq`, `kmL2Seq_succ_of_pos`,
  `kmL2Seq_const_eq_iterate`.
- Operator norm and non-expansiveness of $R(\theta)$: `opNorm_rotL2_eq_one`, `rotL2_nonexpansive`.
- Averaged operator $P(\theta, \alpha)$, $P^\top P$ identity, contraction factor
  $g(\theta, \alpha)$, and optimality of $\alpha = 1/2$: `avgRotMatrix`,
  `avgRotMatrix_transpose_mul_self`, `avgRotL2`, `l2ContractionFactor`,
  `l2ContractionFactor_eq_quadratic`, `l2ContractionFactor_nonneg`, `l2ContractionFactor_lt_one`,
  `l2ContractionFactor_pi`, `l2ContractionFactor_one_half`, `l2ContractionFactor_ge_one_half`,
  `norm_avgRotL2_sq`, `norm_avgRotL2`, `opNorm_avgRotL2`.
- Finite-sample bound (Eq. (7)), exact iteration norm formula, and $\theta = \pi$
  specialization: `l2_finite_sample_eq`, `l2_finite_sample_eq_natCast`, `l2_finite_sample_bound`,
  `l2_finite_sample_bound_fixedPt`, `l2_finite_sample_bound_pi`,
  `l2_finite_sample_bound_pi_of_le_half`, `not_l2_pi_bound_without_abs_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04867

open scoped Matrix Matrix.Norms.Operator

noncomputable section

private lemma norm_mkEuclid2_one_zero : ‖mkEuclid2 1 0‖ = 1 := by
  rw [norm_euclid2_eq]
  simp

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos θ < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one θ) fun hcos ↦ ?_
  have h0 : θ = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos]) hθ.2).mp hcos
  exact hθ.1.ne' h0

private lemma sqrt_pow_eq_rpow_div_two {g : ℝ} (hg : 0 ≤ g) (m : ℕ) :
    Real.sqrt g ^ m = g ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hg]
  congr 1
  ring

private lemma sq_rpow_div_two_eq_abs_pow (y : ℝ) (m : ℕ) :
    (y ^ 2) ^ ((m : ℝ) / 2) = |y| ^ m := by
  rw [← sq_abs y, ← Real.rpow_two |y|, ← Real.rpow_mul (abs_nonneg y), ← Real.rpow_natCast]
  congr 1
  ring

/-! ### Normalized $\ell_2$ KM Step and One-Indexed KM Sequence -/

section NormalizedKM

/-- Normalized Krasnoselskii–Mann update step under the $\ell_2$ norm:
$x \mapsto (1 - \alpha) x + \alpha \frac{\|x\|_2}{\|R(\theta) x\|_2} R(\theta) x$. -/
def kmL2NormalizedStep (θ α : ℝ) (x : Euclid2) : Euclid2 :=
  (1 - α) • x + α • ((‖x‖ / ‖rotL2 θ x‖) • rotL2 θ x)

/-- Definitional equality for `kmL2NormalizedStep`. -/
theorem kmL2NormalizedStep_def (θ α : ℝ) (x : Euclid2) :
    kmL2NormalizedStep θ α x = (1 - α) • x + α • ((‖x‖ / ‖rotL2 θ x‖) • rotL2 θ x) :=
  rfl

/-- Pointwise evaluation formula for `kmL2NormalizedStep`. -/
@[simp, grind =]
theorem kmL2NormalizedStep_apply (θ α : ℝ) (x : Euclid2) :
    kmL2NormalizedStep θ α x = (1 - α) • x + α • ((‖x‖ / ‖rotL2 θ x‖) • rotL2 θ x) :=
  rfl

/-- Because `rotL2 θ` preserves the Euclidean norm (`norm_rotL2`) and maps $0$ to $0$, the
normalized $\ell_2$ Krasnoselskii–Mann update coincides with `krasnoselskiiAvg α (rotL2 θ)` for
every $x \in \mathbb{R}^2$. -/
theorem kmL2NormalizedStep_eq_krasnoselskiiAvg (θ α : ℝ) (x : Euclid2) :
    kmL2NormalizedStep θ α x = krasnoselskiiAvg α (rotL2 θ) x := by
  rw [kmL2NormalizedStep_apply, krasnoselskiiAvg_apply]
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [norm_rotL2, div_self (norm_ne_zero_iff.mpr hx), one_smul]

/-- One-indexed normalized $\ell_2$ Krasnoselskii–Mann sequence $(x_k)_{k \ge 1}$ with initial
point $x_1$ and step-size schedule $(\alpha_k)$, padded at index $0$ by $x_0 = x_1$. -/
def kmL2Seq (θ : ℝ) (α : ℕ → ℝ) (x₁ : Euclid2) : ℕ → Euclid2
  | 0 => x₁
  | 1 => x₁
  | k + 2 => kmL2NormalizedStep θ (α (k + 1)) (kmL2Seq θ α x₁ (k + 1))

/-- Definitional characterization of `kmL2Seq`. -/
theorem kmL2Seq_def (θ : ℝ) (α : ℕ → ℝ) (x₁ : Euclid2) :
    kmL2Seq θ α x₁ = fun k ↦ match k with
      | 0 => x₁
      | 1 => x₁
      | m + 2 => kmL2NormalizedStep θ (α (m + 1)) (kmL2Seq θ α x₁ (m + 1)) := by
  funext k
  rcases k with _ | _ | m <;> rfl

/-- Padded value of `kmL2Seq` at index `0`. -/
@[simp, grind =]
theorem kmL2Seq_zero (θ : ℝ) (α : ℕ → ℝ) (x₁ : Euclid2) : kmL2Seq θ α x₁ 0 = x₁ :=
  rfl

/-- Initial value of the one-indexed sequence `kmL2Seq` at index `1`. -/
@[simp, grind =]
theorem kmL2Seq_one (θ : ℝ) (α : ℕ → ℝ) (x₁ : Euclid2) : kmL2Seq θ α x₁ 1 = x₁ :=
  rfl

/-- One-step recurrence of the one-indexed $\ell_2$ Krasnoselskii–Mann sequence for $k \ge 1$. -/
@[simp, grind =]
theorem kmL2Seq_succ_of_pos (θ : ℝ) (α : ℕ → ℝ) (x₁ : Euclid2) {k : ℕ} (hk : 1 ≤ k) :
    kmL2Seq θ α x₁ (k + 1) = kmL2NormalizedStep θ (α k) (kmL2Seq θ α x₁ k) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- The one-indexed normalized $\ell_2$ Krasnoselskii–Mann sequence agrees with the shifted
standard Krasnoselskii–Mann sequence `krasnoselskiiMann` of `rotL2 θ`. -/
theorem kmL2Seq_eq_krasnoselskiiMann (θ : ℝ) (α : ℕ → ℝ) (x₁ : Euclid2) (k : ℕ) :
    kmL2Seq θ α x₁ k = krasnoselskiiMann (rotL2 θ) (fun i ↦ α (i + 1)) x₁ (k - 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih =>
    rw [kmL2Seq_succ_of_pos _ _ _ (by omega), kmL2NormalizedStep_eq_krasnoselskiiAvg, ih]
    simp [krasnoselskiiAvg_apply]

/-- Constant-step-size one-indexed $\ell_2$ Krasnoselskii–Mann iteration equals Picard iteration
of the averaged rotation operator `krasnoselskiiAvg α (rotL2 θ)`. -/
theorem kmL2Seq_const_eq_iterate (θ α : ℝ) (x₁ : Euclid2) (k : ℕ) :
    kmL2Seq θ (fun _ ↦ α) x₁ k = (krasnoselskiiAvg α (rotL2 θ))^[k - 1] x₁ := by
  rw [kmL2Seq_eq_krasnoselskiiMann]
  exact krasnoselskiiMann_const_eq_iterate (rotL2 θ) α x₁ (k - 1)

end NormalizedKM

/-! ### Operator Norm and Non-Expansiveness of `rotL2` -/

section OperatorNorm

/-- The Euclidean operator norm of `rotL2 θ` equals $1$ for every rotation angle
$\theta \in \mathbb{R}$. -/
theorem opNorm_rotL2_eq_one (θ : ℝ) : ‖rotL2 θ‖ = 1 := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one
    (fun x ↦ by rw [norm_rotL2, one_mul]) fun N _ hN ↦ ?_
  have h := hN (mkEuclid2 1 0)
  rwa [norm_rotL2, norm_mkEuclid2_one_zero, mul_one] at h

/-- Two-dimensional counter-clockwise rotation `rotL2 θ` is non-expansive on $\mathbb{R}^2$ under
the $\ell_2$ norm. -/
theorem rotL2_nonexpansive (θ : ℝ) : IsNonexpansiveOn Set.univ (rotL2 θ) := by
  intro x _ y _
  rw [← map_sub]
  simpa [opNorm_rotL2_eq_one] using (rotL2 θ).le_opNorm (x - y)

end OperatorNorm

/-! ### Averaged Rotation Operator and Contraction Factor -/

section AveragedRotation

/-- Two-dimensional averaged rotation matrix
$P(\theta, \alpha) = (1 - \alpha) I + \alpha R(\theta)$. -/
def avgRotMatrix (θ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - α) • 1 + α • rotMatrix θ

/-- Definitional equality for `avgRotMatrix`. -/
theorem avgRotMatrix_def (θ α : ℝ) :
    avgRotMatrix θ α = (1 - α) • 1 + α • rotMatrix θ :=
  rfl

/-- Gram matrix identity $P(\theta, \alpha)^\top P(\theta, \alpha) =
((\alpha - 1)^2 + 2\alpha(1 - \alpha)\cos\theta + \alpha^2) I$. -/
theorem avgRotMatrix_transpose_mul_self (θ α : ℝ) :
    (avgRotMatrix θ α)ᵀ * avgRotMatrix θ α =
      ((α - 1) ^ 2 + 2 * α * (1 - α) * Real.cos θ + α ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [avgRotMatrix_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, rotMatrix_transpose_mul_self,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have hgroup :
      ((1 - α) * (1 - α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((1 - α) * α) • rotMatrix θ +
          ((α * (1 - α)) • (rotMatrix θ)ᵀ + (α * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        ((1 - α) * (1 - α) + α * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((1 - α) * α) • (rotMatrix θ + (rotMatrix θ)ᵀ) := by
    rw [add_smul, smul_add, mul_comm α (1 - α)]
    abel
  rw [hgroup, rotMatrix_add_transpose, smul_smul, ← add_smul]
  congr 1
  ring

/-- Averaged two-dimensional rotation operator
$P(\theta, \alpha) = (1 - \alpha) I + \alpha R(\theta)$ on `Euclid2`. -/
def avgRotL2 (θ α : ℝ) : Euclid2 →L[ℝ] Euclid2 :=
  (1 - α) • ContinuousLinearMap.id ℝ Euclid2 + α • rotL2 θ

/-- Definitional equality for `avgRotL2`. -/
theorem avgRotL2_def (θ α : ℝ) :
    avgRotL2 θ α = (1 - α) • ContinuousLinearMap.id ℝ Euclid2 + α • rotL2 θ :=
  rfl

/-- Pointwise evaluation formula for `avgRotL2`. -/
@[simp, grind =]
theorem avgRotL2_apply (θ α : ℝ) (x : Euclid2) :
    avgRotL2 θ α x = (1 - α) • x + α • rotL2 θ x :=
  rfl

/-- As a map on `Euclid2`, `avgRotL2 θ α` coincides with `krasnoselskiiAvg α (rotL2 θ)`. -/
theorem avgRotL2_eq_krasnoselskiiAvg (θ α : ℝ) :
    (avgRotL2 θ α : Euclid2 → Euclid2) = krasnoselskiiAvg α (rotL2 θ) := by
  funext x
  rfl

/-- Matrix-vector realization of `avgRotL2` via `avgRotMatrix`. -/
theorem avgRotL2_apply_eq_mulVec (θ α : ℝ) (x : Euclid2) :
    avgRotL2 θ α x = WithLp.toLp 2 (avgRotMatrix θ α *ᵥ WithLp.ofLp x) := by
  ext <;>
    simp [avgRotL2_apply, avgRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Squared $\ell_2$ contraction factor
$g(\theta, \alpha) = (\alpha - 1)^2 + 2\alpha(1 - \alpha)\cos\theta + \alpha^2$ of the averaged
rotation operator. -/
def l2ContractionFactor (θ α : ℝ) : ℝ :=
  (α - 1) ^ 2 + 2 * α * (1 - α) * Real.cos θ + α ^ 2

/-- Definitional equality for `l2ContractionFactor`. -/
theorem l2ContractionFactor_def (θ α : ℝ) :
    l2ContractionFactor θ α = (α - 1) ^ 2 + 2 * α * (1 - α) * Real.cos θ + α ^ 2 :=
  rfl

/-- Quadratic expansion of `l2ContractionFactor` in $\alpha$:
$g(\theta, \alpha) = (2 - 2\cos\theta)\alpha^2 + (2\cos\theta - 2)\alpha + 1$. -/
theorem l2ContractionFactor_eq_quadratic (θ α : ℝ) :
    l2ContractionFactor θ α = (2 - 2 * Real.cos θ) * α ^ 2 + (2 * Real.cos θ - 2) * α + 1 := by
  rw [l2ContractionFactor_def]
  ring

/-- Sum-of-squares representation of `l2ContractionFactor`:
$g(\theta, \alpha) = (1 - \alpha + \alpha\cos\theta)^2 + (\alpha\sin\theta)^2$. -/
theorem l2ContractionFactor_eq_sum_sq (θ α : ℝ) :
    l2ContractionFactor θ α = (1 - α + α * Real.cos θ) ^ 2 + (α * Real.sin θ) ^ 2 := by
  rw [l2ContractionFactor_def]
  linear_combination -α ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Nonnegativity of `l2ContractionFactor` for all $\theta, \alpha \in \mathbb{R}$. -/
theorem l2ContractionFactor_nonneg (θ α : ℝ) : 0 ≤ l2ContractionFactor θ α := by
  rw [l2ContractionFactor_eq_sum_sq]
  positivity

/-- Strict contraction bound $g(\theta, \alpha) < 1$ whenever $\theta \in (0, 2\pi)$ and
$\alpha \in (0, 1)$. -/
theorem l2ContractionFactor_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : l2ContractionFactor θ α < 1 := by
  have hcos : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one_of_mem_Ioo hθ)
  have hpos : 0 < 2 * α * (1 - α) * (1 - Real.cos θ) :=
    mul_pos (mul_pos (mul_pos two_pos hα.1) (sub_pos.mpr hα.2)) hcos
  have hid : 1 - l2ContractionFactor θ α = 2 * α * (1 - α) * (1 - Real.cos θ) := by
    rw [l2ContractionFactor_def]
    ring
  linarith [hid, hpos]

/-- Specialization of `l2ContractionFactor` at $\theta = \pi$:
$g(\pi, \alpha) = (1 - 2\alpha)^2$. -/
theorem l2ContractionFactor_pi (α : ℝ) : l2ContractionFactor Real.pi α = (1 - 2 * α) ^ 2 := by
  rw [l2ContractionFactor_def, Real.cos_pi]
  ring

/-- Value of `l2ContractionFactor` at the midpoint step size $\alpha = 1/2$:
$g(\theta, 1/2) = \frac{1 + \cos\theta}{2}$. -/
theorem l2ContractionFactor_one_half (θ : ℝ) :
    l2ContractionFactor θ (1 / 2) = (1 + Real.cos θ) / 2 := by
  rw [l2ContractionFactor_def]
  ring

/-- Global optimality of $\alpha = 1/2$: for every $\theta \in \mathbb{R}$ and
$\alpha \in \mathbb{R}$, $g(\theta, 1/2) \le g(\theta, \alpha)$. -/
theorem l2ContractionFactor_ge_one_half (θ α : ℝ) :
    l2ContractionFactor θ (1 / 2) ≤ l2ContractionFactor θ α := by
  have hdiff :
      l2ContractionFactor θ α - l2ContractionFactor θ (1 / 2) =
        (1 - Real.cos θ) / 2 * (2 * α - 1) ^ 2 := by
    rw [l2ContractionFactor_def, l2ContractionFactor_def]
    ring
  have hnonneg : 0 ≤ (1 - Real.cos θ) / 2 * (2 * α - 1) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) zero_le_two) (sq_nonneg _)
  linarith

/-- Exact squared Euclidean norm identity $\|P(\theta, \alpha) x\|_2^2 =
g(\theta, \alpha) \|x\|_2^2$. -/
theorem norm_avgRotL2_sq (θ α : ℝ) (x : Euclid2) :
    ‖avgRotL2 θ α x‖ ^ 2 = l2ContractionFactor θ α * ‖x‖ ^ 2 := by
  rw [norm_euclid2_sq, norm_euclid2_sq, l2ContractionFactor_eq_sum_sq]
  simp only [avgRotL2_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotL2_zero, rotL2_one]
  ring

/-- Exact Euclidean norm scaling identity $\|P(\theta, \alpha) x\|_2 =
\sqrt{g(\theta, \alpha)} \|x\|_2$. -/
theorem norm_avgRotL2 (θ α : ℝ) (x : Euclid2) :
    ‖avgRotL2 θ α x‖ = Real.sqrt (l2ContractionFactor θ α) * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_avgRotL2_sq,
    Real.sqrt_mul (l2ContractionFactor_nonneg θ α), Real.sqrt_sq (norm_nonneg x)]

/-- Exact Euclidean operator norm of the averaged rotation operator:
$\|P(\theta, \alpha)\|_2 = \sqrt{g(\theta, \alpha)}$. -/
theorem opNorm_avgRotL2 (θ α : ℝ) :
    ‖avgRotL2 θ α‖ = Real.sqrt (l2ContractionFactor θ α) := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds (Real.sqrt_nonneg _)
    (fun x ↦ (norm_avgRotL2 θ α x).le) fun N _ hN ↦ ?_
  have h := hN (mkEuclid2 1 0)
  simpa only [norm_avgRotL2, norm_mkEuclid2_one_zero, mul_one] using h

/-- For $\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$, the averaged rotation operator
`avgRotL2 θ α` is a strict contraction on `Euclid2` with contraction factor
$\sqrt{g(\theta, \alpha)} < 1$. -/
theorem contractingWith_avgRotL2 {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContractingWith (Real.sqrt (l2ContractionFactor θ α)).toNNReal (avgRotL2 θ α) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · exact Real.toNNReal_lt_one.mpr
      ((Real.sqrt_lt' one_pos).mpr (by simpa using l2ContractionFactor_lt_one hθ hα))
  · rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_avgRotL2,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)]

/-- Constant-step-size one-indexed $\ell_2$ Krasnoselskii–Mann iteration equals Picard iteration
of `avgRotL2 θ α`. -/
theorem kmL2Seq_const_eq_iterate_avgRotL2 (θ α : ℝ) (x₁ : Euclid2) (k : ℕ) :
    kmL2Seq θ (fun _ ↦ α) x₁ k = (avgRotL2 θ α)^[k - 1] x₁ := by
  rw [kmL2Seq_const_eq_iterate, avgRotL2_eq_krasnoselskiiAvg]

end AveragedRotation

/-! ### Finite-Sample Bounds Under the $\ell_2$ Norm and $\theta = \pi$ Erratum -/

section FiniteSampleBounds

private lemma norm_iterate_avgRotL2 (θ α : ℝ) (x₁ : Euclid2) (m : ℕ) :
    ‖(avgRotL2 θ α)^[m] x₁‖ = Real.sqrt (l2ContractionFactor θ α) ^ m * ‖x₁‖ := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', norm_avgRotL2, ih, pow_succ', mul_assoc]

/-- Exact finite-sample distance formula for constant-step-size $\ell_2$ Krasnoselskii–Mann
iteration for all $k \ge 1$:
$\|x_k - 0\|_2 = g(\theta, \alpha)^{(k - 1)/2} \mathrm{dist}(x_1, 0)$. -/
theorem l2_finite_sample_eq (θ α : ℝ) (x₁ : Euclid2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq θ (fun _ ↦ α) x₁ k - 0‖ =
      l2ContractionFactor θ α ^ (((k : ℝ) - 1) / 2) * dist x₁ 0 := by
  rw [sub_zero, dist_zero_right, kmL2Seq_const_eq_iterate_avgRotL2, norm_iterate_avgRotL2,
    sqrt_pow_eq_rpow_div_two (l2ContractionFactor_nonneg θ α), Nat.cast_sub hk, Nat.cast_one]

/-- Exact finite-sample distance formula for constant-step-size $\ell_2$ Krasnoselskii–Mann
iteration using the natural-number exponent cast `((k - 1 : ℕ) : ℝ)`. -/
theorem l2_finite_sample_eq_natCast (θ α : ℝ) (x₁ : Euclid2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq θ (fun _ ↦ α) x₁ k - 0‖ =
      l2ContractionFactor θ α ^ (((k - 1 : ℕ) : ℝ) / 2) * dist x₁ 0 := by
  rw [l2_finite_sample_eq θ α x₁ hk, Nat.cast_sub hk, Nat.cast_one]

/-- Finite-sample bound for constant-step-size $\ell_2$ Krasnoselskii–Mann iteration when
$\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$:
$\|x_k - 0\|_2 \le g(\theta, \alpha)^{(k - 1)/2} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem l2_finite_sample_bound {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Euclid2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq θ (fun _ ↦ α) x₁ k - 0‖ ≤
      l2ContractionFactor θ α ^ (((k : ℝ) - 1) / 2) * dist x₁ 0 := by
  have hlip :=
    ((contractingWith_avgRotL2 hθ hα).toLipschitzWith.iterate (k - 1)).dist_le_mul x₁ 0
  have hzero : (avgRotL2 θ α)^[k - 1] 0 = 0 :=
    Function.IsFixedPt.iterate (map_zero (avgRotL2 θ α)) (k - 1)
  rw [hzero, dist_zero_right, ← kmL2Seq_const_eq_iterate_avgRotL2, NNReal.coe_pow,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    sqrt_pow_eq_rpow_div_two (l2ContractionFactor_nonneg θ α), Nat.cast_sub hk,
    Nat.cast_one] at hlip
  simpa only [sub_zero] using hlip

/-- Finite-sample bound for constant-step-size $\ell_2$ Krasnoselskii–Mann iteration relative to
any fixed point $x^* \in \mathrm{Fix}(R(\theta))$ when $\theta \in (0, 2\pi)$ and
$\alpha \in (0, 1)$. -/
theorem l2_finite_sample_bound_fixedPt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Euclid2) {xStar : Euclid2}
    (hxStar : xStar ∈ Function.fixedPoints (rotL2 θ)) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq θ (fun _ ↦ α) x₁ k - xStar‖ ≤
      l2ContractionFactor θ α ^ (((k : ℝ) - 1) / 2) * dist x₁ xStar := by
  rw [fixedPoints_rotL2_eq_zero hθ, Set.mem_singleton_iff] at hxStar
  subst hxStar
  exact l2_finite_sample_bound hθ hα x₁ hk

/-- Exact finite-sample distance formula at rotation angle $\theta = \pi$:
$\|x_k - 0\|_2 = |1 - 2\alpha|^{k - 1} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem l2_finite_sample_eq_pi (α : ℝ) (x₁ : Euclid2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq Real.pi (fun _ ↦ α) x₁ k - 0‖ = |1 - 2 * α| ^ (k - 1) * dist x₁ 0 := by
  rw [l2_finite_sample_eq_natCast Real.pi α x₁ hk, l2ContractionFactor_pi,
    sq_rpow_div_two_eq_abs_pow]

/-- Sharp finite-sample bound at $\theta = \pi$ for $\alpha \in (0, 1)$:
$\|x_k - 0\|_2 \le |1 - 2\alpha|^{k - 1} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem l2_finite_sample_bound_pi {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Euclid2)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq Real.pi (fun _ ↦ α) x₁ k - 0‖ ≤ |1 - 2 * α| ^ (k - 1) * dist x₁ 0 := by
  have hpi : Real.pi ∈ Set.Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have h := l2_finite_sample_bound hpi hα x₁ hk
  rwa [← Nat.cast_one, ← Nat.cast_sub hk, l2ContractionFactor_pi,
    sq_rpow_div_two_eq_abs_pow] at h

/-- Finite-sample bound at $\theta = \pi$ without absolute values when $0 < \alpha \le 1/2$:
$\|x_k - 0\|_2 \le (1 - 2\alpha)^{k - 1} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem l2_finite_sample_bound_pi_of_le_half {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (x₁ : Euclid2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmL2Seq Real.pi (fun _ ↦ α) x₁ k - 0‖ ≤ (1 - 2 * α) ^ (k - 1) * dist x₁ 0 := by
  have hα : α ∈ Set.Ioo 0 1 := ⟨hα0, by linarith⟩
  have h := l2_finite_sample_bound_pi hα x₁ hk
  rwa [abs_of_nonneg (by linarith)] at h

/-- Counterexample showing that for $\theta = \pi$ and $\alpha \in (0, 1)$, the bound
$\|x_k - 0\|_2 \le (1 - 2\alpha)^{k - 1} \mathrm{dist}(x_1, 0)$ without absolute values fails
(witnessed by $\alpha = 3 / 4$, $x_1 = [1, 0]^\top$, and $k = 2$). -/
theorem not_l2_pi_bound_without_abs_witness :
    ∃ (α : ℝ) (x₁ : Euclid2) (k : ℕ), α ∈ Set.Ioo 0 1 ∧ 1 ≤ k ∧
      ¬ (‖kmL2Seq Real.pi (fun _ ↦ α) x₁ k - 0‖ ≤ (1 - 2 * α) ^ (k - 1) * dist x₁ 0) := by
  refine ⟨3 / 4, mkEuclid2 1 0, 2, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [l2_finite_sample_eq_pi (3 / 4) (mkEuclid2 1 0) (by norm_num), dist_zero_right,
    norm_mkEuclid2_one_zero]
  norm_num

end FiniteSampleBounds

end

end Papers.arxiv_2309_04867
