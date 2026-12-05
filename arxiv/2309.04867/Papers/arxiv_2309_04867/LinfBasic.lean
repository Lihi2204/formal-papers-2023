module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi Zhou, "Finite-sample analysis of
   rotation operator under $l_2$ norm and $l_\infty$ norm", arXiv:2309.04867 (v1),
   https://arxiv.org/abs/2309.04867. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_04867/README.md.
-/

public import Papers.arxiv_2309_04867.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Basic $\ell_\infty$ Analysis: Non-Expansiveness, Quasi-Nonexpansiveness, and Special Angles

This module formalizes the foundational $\ell_\infty$-norm analysis of the two-dimensional
rotation operator and its Krasnoselskii–Mann (KM) iteration:

- The $\ell_\infty$-normalization ratio $\gamma(\theta, x) = \|x\|_\infty / \|R(\theta) x\|_\infty$,
  the normalized rotation operator $R_{\infty,\theta}(x) = \gamma(\theta, x) R(\theta) x$, the KM
  step $P_\alpha(x) = (1 - \alpha) x + \alpha R_{\infty,\theta}(x)$, and the one-indexed KM
  sequence $(x_k)_{k \ge 1}$.
- Core structural properties: kernel triviality of `rotLinf θ`, norm preservation
  $\|R_{\infty,\theta}(x)\|_\infty = \|x\|_\infty$, sharp scaling bounds
  $\frac{\sqrt{2}}{2} \le \gamma(\theta, x) \le \sqrt{2}$ for $x \ne 0$, positive homogeneity,
  quarter-turn symmetry via `rotQuarterLinf`, continuity of `rotLinfNormed θ` away from the origin,
  and global continuity of `kmLinfStep θ α`.
- Exact characterization of non-expansiveness of $R_{\infty,\theta}$ on $(0, \pi]$
  ($\theta \in \{\pi/2, \pi\}$) and on $(0, 2\pi)$ ($\theta \in \{\pi/2, \pi, 3\pi/2\}$), together
  with the explicit counterexample at $\theta = \pi/4$.
- Global quasi-nonexpansiveness and fixed-point uniqueness ($\mathrm{Fix}(P_\alpha) = \{0\}$) of the
  averaged operator `kmLinfStep θ α` for $\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$, and
  norm antitonicity along the KM sequence.
- Sharp finite-sample convergence bounds for $\theta = \pi$, $\theta = \pi/2$, $\theta = 3\pi/2$,
  and $(\theta, \alpha) = (3\pi/4, 1/2)$, together with explicit counterexamples to the unguarded
  bounds in the source preprint.

## Main declarations

- `gammaLinf`, `gammaLinf_def`, `gammaLinf_zero`, `gammaLinf_neg`, `rotLinfNormed`,
  `rotLinfNormed_def`, `rotLinfNormed_apply`, `rotLinfNormed_zero`, `rotLinfNormed_neg`,
  `kmLinfStep`, `kmLinfStep_def`, `kmLinfStep_apply`, `kmLinfStep_eq_krasnoselskiiAvg`,
  `kmLinfStep_zero`, `kmLinfSeq`, `kmLinfSeq_def`, `kmLinfSeq_zero`, `kmLinfSeq_one`,
  `kmLinfSeq_succ_of_pos`, `kmLinfSeq_const_eq_iterate`
- `rotLinf_eq_zero_iff`, `norm_rotLinfNormed`, `gammaLinf_bounds`, `gammaLinf_smul_pos`,
  `rotLinfNormed_smul_nonneg`, `kmLinfStep_smul_nonneg`, `rotQuarterLinf`, `rotQuarterLinf_def`,
  `rotQuarterLinf_apply`, `norm_rotQuarterLinf`, `rotQuarterLinf_rotQuarterLinf`,
  `rotLinf_rotQuarterLinf`, `gammaLinf_rotQuarterLinf`, `rotLinfNormed_rotQuarterLinf`,
  `kmLinfStep_rotQuarterLinf`, `kmLinfStep_neg`, `continuousAt_rotLinfNormed_of_ne_zero`,
  `continuous_kmLinfStep`
- `isNonexpansive_rotLinfNormed_pi_div_two`, `isNonexpansive_rotLinfNormed_pi`,
  `isNonexpansive_rotLinfNormed_three_pi_div_two`,
  `not_isNonexpansive_rotLinfNormed_pi_div_four`,
  `isNonexpansive_rotLinfNormed_iff_of_mem_Ioc`,
  `isNonexpansive_rotLinfNormed_iff_of_mem_Ioo`
- `rotLinfNormed_eq_self_iff`, `norm_kmLinfStep_le`, `kmLinfStep_eq_self_iff`,
  `fixedPoints_kmLinfStep_eq_zero`, `isQuasiNonexpansive_kmLinfStep`, `antitone_norm_kmLinfSeq`
- `linf_finite_sample_bound_pi`, `linf_finite_sample_bound_pi_of_le_half`,
  `linf_finite_sample_bound_pi_div_two`, `linf_finite_sample_bound_pi_div_two_half`,
  `linf_finite_sample_bound_three_pi_div_two`,
  `linf_finite_sample_bound_three_pi_div_two_half`,
  `linf_finite_sample_bound_three_pi_div_four`,
  `not_linf_pi_bound_without_abs_witness`, `not_linf_pi_div_two_half_bound_witness`

## Source correspondence

Anchored to Section 2.3 (`\label{sec:problem}`, up to the $\theta = 3\pi/4$ calculation) of Mi
Zhou, *"Finite-sample analysis of rotation operator under $l_2$ norm and $l_\infty$ norm"*
(`arXiv:2309.04867v1`):
- Normalized $\ell_\infty$ rotation and KM iteration (`\eqref{eqn:inf_KM}`): `gammaLinf`,
  `rotLinfNormed`, `kmLinfStep`, `kmLinfSeq`.
- Non-expansiveness classification and $\theta = \pi/4$ counterexample:
  `isNonexpansive_rotLinfNormed_pi_div_two`, `isNonexpansive_rotLinfNormed_pi`,
  `isNonexpansive_rotLinfNormed_three_pi_div_two`,
  `not_isNonexpansive_rotLinfNormed_pi_div_four`,
  `isNonexpansive_rotLinfNormed_iff_of_mem_Ioc`,
  `isNonexpansive_rotLinfNormed_iff_of_mem_Ioo`.
- Quasi-nonexpansiveness of the averaged operator and scaling bounds:
  `norm_kmLinfStep_le`, `kmLinfStep_eq_self_iff`, `fixedPoints_kmLinfStep_eq_zero`,
  `isQuasiNonexpansive_kmLinfStep`, `gammaLinf_bounds`, `antitone_norm_kmLinfSeq`.
- Finite-sample bounds for $\theta \in \{\pi/2, \pi, 3\pi/2\}$ (`\eqref{eqn:infpiover2}`) and
  $\theta = 3\pi/4$ at $\alpha = 1/2$: `linf_finite_sample_bound_pi`,
  `linf_finite_sample_bound_pi_of_le_half`, `linf_finite_sample_bound_pi_div_two`,
  `linf_finite_sample_bound_pi_div_two_half`, `linf_finite_sample_bound_three_pi_div_two`,
  `linf_finite_sample_bound_three_pi_div_two_half`,
  `linf_finite_sample_bound_three_pi_div_four`.

## Formalization Notes

1. For $\theta = \pi$, the finite-sample bound in `\eqref{eqn:infpiover2}` states
   $\|x_k - x^*\|_\infty \le (1 - 2\alpha)^{k-1} D$ without absolute values around $1 - 2\alpha$,
   which yields a negative right-hand side for even $k$ when $\alpha \in (1/2, 1)$
   (`not_linf_pi_bound_without_abs_witness`, e.g., $\alpha = 3/4$, $x_1 = (1, 0)^\top$, $k = 2$).
   The sharp bound replaces $1 - 2\alpha$ by $|1 - 2\alpha|$ (`linf_finite_sample_bound_pi`) and
   recovers $(1 - 2\alpha)^{k-1} D$ when $0 < \alpha \le 1/2$
   (`linf_finite_sample_bound_pi_of_le_half`).
2. For $\theta = \pi/2$, the finite-sample bound in `\eqref{eqn:infpiover2}` states
   $\|x_k - x^*\|_\infty \le (0.5)^{\lfloor(k-1)/2\rfloor} D$ without restricting the step size to
   $\alpha = 1/2$; for $\alpha \in (0, 1) \setminus \{1/2\}$, the two-step $\ell_\infty$ operator
   norm is $|1 - 2\alpha| + 2\alpha(1 - \alpha) > 1/2$
   (`not_linf_pi_div_two_half_bound_witness`, e.g., $\alpha = 1/4$, $x_1 = (1, 1)^\top$, $k = 3$).
   The general bound `linf_finite_sample_bound_pi_div_two` uses
   $(|1 - 2\alpha| + 2\alpha(1 - \alpha))^{\lfloor(k-1)/2\rfloor} D$, specializing to
   $(1/2)^{\lfloor(k-1)/2\rfloor} D$ at $\alpha = 1/2$ (`linf_finite_sample_bound_pi_div_two_half`).
-/

@[expose] public section

namespace Papers.arxiv_2309_04867

noncomputable section

/-! ### Normalized $\ell_\infty$ Rotation Operator and KM Iteration -/

section Definitions

/-- The $\ell_\infty$-normalization ratio
$\gamma(\theta, x) = \|x\|_\infty / \|R(\theta) x\|_\infty$ on `Linf2`. -/
def gammaLinf (θ : ℝ) (x : Linf2) : ℝ :=
  ‖x‖ / ‖rotLinf θ x‖

/-- Definitional equality for `gammaLinf`. -/
theorem gammaLinf_def (θ : ℝ) (x : Linf2) : gammaLinf θ x = ‖x‖ / ‖rotLinf θ x‖ :=
  rfl

/-- At the origin, `gammaLinf θ 0 = 0`. -/
@[simp]
theorem gammaLinf_zero (θ : ℝ) : gammaLinf θ 0 = 0 := by
  simp [gammaLinf_def]

/-- Negation invariance of `gammaLinf`: $\gamma(\theta, -x) = \gamma(\theta, x)$. -/
@[simp]
theorem gammaLinf_neg (θ : ℝ) (x : Linf2) : gammaLinf θ (-x) = gammaLinf θ x := by
  rw [gammaLinf_def, gammaLinf_def, map_neg, norm_neg, norm_neg]

/-- The $\ell_\infty$-normalized rotation operator
$R_{\infty,\theta}(x) = \gamma(\theta, x) R(\theta) x$ on `Linf2`. -/
def rotLinfNormed (θ : ℝ) (x : Linf2) : Linf2 :=
  gammaLinf θ x • rotLinf θ x

/-- Definitional equality for `rotLinfNormed`. -/
theorem rotLinfNormed_def (θ : ℝ) :
    rotLinfNormed θ = fun x ↦ gammaLinf θ x • rotLinf θ x :=
  rfl

/-- Pointwise evaluation formula for `rotLinfNormed`. -/
@[simp, grind =]
theorem rotLinfNormed_apply (θ : ℝ) (x : Linf2) :
    rotLinfNormed θ x = gammaLinf θ x • rotLinf θ x :=
  rfl

/-- The $\ell_\infty$-normalized rotation maps the origin to itself. -/
theorem rotLinfNormed_zero (θ : ℝ) : rotLinfNormed θ 0 = 0 := by
  simp

/-- Oddness of `rotLinfNormed`: $R_{\infty,\theta}(-x) = -R_{\infty,\theta}(x)$. -/
theorem rotLinfNormed_neg (θ : ℝ) (x : Linf2) : rotLinfNormed θ (-x) = -rotLinfNormed θ x := by
  rw [rotLinfNormed_apply, rotLinfNormed_apply, gammaLinf_neg, map_neg, smul_neg]

/-- One-step Krasnoselskii–Mann update operator
$P_\alpha(x) = (1 - \alpha) x + \alpha R_{\infty,\theta}(x)$ under the $\ell_\infty$ norm. -/
def kmLinfStep (θ α : ℝ) (x : Linf2) : Linf2 :=
  (1 - α) • x + α • rotLinfNormed θ x

/-- Definitional equality for `kmLinfStep`. -/
theorem kmLinfStep_def (θ α : ℝ) :
    kmLinfStep θ α = fun x ↦ (1 - α) • x + α • rotLinfNormed θ x :=
  rfl

/-- Pointwise evaluation formula for `kmLinfStep`. -/
@[simp, grind =]
theorem kmLinfStep_apply (θ α : ℝ) (x : Linf2) :
    kmLinfStep θ α x = (1 - α) • x + α • rotLinfNormed θ x :=
  rfl

/-- Identification of `kmLinfStep θ α` with the Krasnoselskii average
`krasnoselskiiAvg α (rotLinfNormed θ)`. -/
theorem kmLinfStep_eq_krasnoselskiiAvg (θ α : ℝ) :
    kmLinfStep θ α = krasnoselskiiAvg α (rotLinfNormed θ) :=
  rfl

/-- The origin is fixed by `kmLinfStep θ α`. -/
theorem kmLinfStep_zero (θ α : ℝ) : kmLinfStep θ α 0 = 0 := by
  simp

/-- One-indexed Krasnoselskii–Mann sequence $(x_k)_{k \ge 1}$ under the $\ell_\infty$ norm,
initialized at $x_1$ (with $x_0 = x_1$) and satisfying $x_{k+1} = P_\alpha(x_k)$ for $k \ge 1$. -/
def kmLinfSeq (θ α : ℝ) (x₁ : Linf2) : ℕ → Linf2
  | 0 => x₁
  | 1 => x₁
  | k + 2 => kmLinfStep θ α (kmLinfSeq θ α x₁ (k + 1))

/-- Definitional equality for `kmLinfSeq`. -/
theorem kmLinfSeq_def (θ α : ℝ) (x₁ : Linf2) :
    kmLinfSeq θ α x₁ = fun n ↦ match n with
      | 0 => x₁
      | 1 => x₁
      | k + 2 => kmLinfStep θ α (kmLinfSeq θ α x₁ (k + 1)) := by
  ext (_ | _ | k) <;> rfl

/-- Value of `kmLinfSeq` at dummy index `0`. -/
@[simp, grind =]
theorem kmLinfSeq_zero (θ α : ℝ) (x₁ : Linf2) : kmLinfSeq θ α x₁ 0 = x₁ :=
  rfl

/-- Initial value of the one-indexed sequence `kmLinfSeq` at index `1`. -/
@[simp, grind =]
theorem kmLinfSeq_one (θ α : ℝ) (x₁ : Linf2) : kmLinfSeq θ α x₁ 1 = x₁ :=
  rfl

/-- Recurrence relation for `kmLinfSeq` at positive indices $k \ge 1$. -/
theorem kmLinfSeq_succ_of_pos (θ α : ℝ) (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    kmLinfSeq θ α x₁ (k + 1) = kmLinfStep θ α (kmLinfSeq θ α x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Expressing the $k$-th iterate of `kmLinfSeq` as the $(k - 1)$-fold Picard iterate of
`kmLinfStep θ α`. -/
theorem kmLinfSeq_const_eq_iterate (θ α : ℝ) (x₁ : Linf2) (k : ℕ) :
    kmLinfSeq θ α x₁ k = (kmLinfStep θ α)^[k - 1] x₁ := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ j ih =>
      rw [kmLinfSeq_succ_of_pos θ α x₁ (by omega), ih, Function.iterate_succ_apply']

end Definitions

/-! ### Core Structural Properties, Quarter-Turn Symmetry, and Continuity -/

section CoreProperties

private lemma toLinf2_symm_rotLinf (θ : ℝ) (x : Linf2) :
    toLinf2.symm (rotLinf θ x) = rotL2 θ (toLinf2.symm x) := by
  apply toLinf2.injective
  rw [toLinf2.apply_symm_apply, toLinf2_rotL2, toLinf2.apply_symm_apply]

/-- For every angle $\theta \in \mathbb{R}$, `rotLinf θ x = 0` if and only if $x = 0$. -/
theorem rotLinf_eq_zero_iff (θ : ℝ) (x : Linf2) : rotLinf θ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hnorm : ‖toLinf2.symm x‖ = 0 := by
    rw [← norm_rotL2 θ (toLinf2.symm x), ← toLinf2_symm_rotLinf, h, map_zero, norm_zero]
  exact (map_eq_zero_iff toLinf2.symm toLinf2.symm.injective).mp (norm_eq_zero.mp hnorm)

/-- The $\ell_\infty$-normalized rotation preserves the $\ell_\infty$ norm for every
$x \in \mathbb{R}^2$, including $x = 0$. -/
theorem norm_rotLinfNormed (θ : ℝ) (x : Linf2) : ‖rotLinfNormed θ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hrx : ‖rotLinf θ x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((rotLinf_eq_zero_iff θ x).not.mpr hx)
    have hg : 0 ≤ gammaLinf θ x := by
      rw [gammaLinf_def]
      exact div_nonneg (norm_nonneg x) (norm_nonneg (rotLinf θ x))
    rw [rotLinfNormed_apply, norm_smul_of_nonneg hg, gammaLinf_def, div_mul_cancel₀ _ hrx]

/-- For every nonzero $x \in \mathbb{R}^2$ and every $\theta \in \mathbb{R}$, the normalization
ratio satisfies $\frac{\sqrt{2}}{2} \le \gamma(\theta, x) \le \sqrt{2}$. -/
theorem gammaLinf_bounds {θ : ℝ} {x : Linf2} (hx : x ≠ 0) :
    Real.sqrt 2 / 2 ≤ gammaLinf θ x ∧ gammaLinf θ x ≤ Real.sqrt 2 := by
  have hrx_pos : 0 < ‖rotLinf θ x‖ :=
    norm_pos_iff.mpr ((rotLinf_eq_zero_iff θ x).not.mpr hx)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hrot_norm : ‖toLinf2.symm (rotLinf θ x)‖ = ‖toLinf2.symm x‖ := by
    rw [toLinf2_symm_rotLinf, norm_rotL2]
  rw [gammaLinf_def]
  refine ⟨?_, ?_⟩
  · have h1 : ‖rotLinf θ x‖ ≤ Real.sqrt 2 * ‖x‖ := by
      calc ‖rotLinf θ x‖ ≤ ‖toLinf2.symm (rotLinf θ x)‖ := norm_le_norm_toLinf2_symm _
        _ = ‖toLinf2.symm x‖ := hrot_norm
        _ ≤ Real.sqrt 2 * ‖x‖ := norm_toLinf2_symm_le x
    rw [div_le_div_iff₀ two_pos hrx_pos]
    calc Real.sqrt 2 * ‖rotLinf θ x‖ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
      _ = (Real.sqrt 2 * Real.sqrt 2) * ‖x‖ := by ring
      _ = 2 * ‖x‖ := by rw [Real.mul_self_sqrt two_pos.le]
      _ = ‖x‖ * 2 := mul_comm _ _
  · have h2 : ‖x‖ ≤ Real.sqrt 2 * ‖rotLinf θ x‖ := by
      calc ‖x‖ ≤ ‖toLinf2.symm x‖ := norm_le_norm_toLinf2_symm x
        _ = ‖toLinf2.symm (rotLinf θ x)‖ := hrot_norm.symm
        _ ≤ Real.sqrt 2 * ‖rotLinf θ x‖ := norm_toLinf2_symm_le _
    exact (div_le_iff₀ hrx_pos).mpr (by simpa [mul_comm] using h2)

/-- Positive scalar invariance of `gammaLinf`: $\gamma(\theta, c x) = \gamma(\theta, x)$ for
$c > 0$. -/
theorem gammaLinf_smul_pos (θ : ℝ) {c : ℝ} (hc : 0 < c) (x : Linf2) :
    gammaLinf θ (c • x) = gammaLinf θ x := by
  rw [gammaLinf_def, gammaLinf_def, map_smul, norm_smul_of_nonneg hc.le,
    norm_smul_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']

/-- Nonnegative positive homogeneity of `rotLinfNormed`:
$R_{\infty,\theta}(c x) = c R_{\infty,\theta}(x)$ for $c \ge 0$. -/
theorem rotLinfNormed_smul_nonneg (θ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Linf2) :
    rotLinfNormed θ (c • x) = c • rotLinfNormed θ x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [rotLinfNormed_apply, rotLinfNormed_apply, gammaLinf_smul_pos θ hc_pos, map_smul, smul_comm]

/-- Nonnegative positive homogeneity of `kmLinfStep`:
$P_\alpha(c x) = c P_\alpha(x)$ for $c \ge 0$. -/
theorem kmLinfStep_smul_nonneg (θ α : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Linf2) :
    kmLinfStep θ α (c • x) = c • kmLinfStep θ α x := by
  rw [kmLinfStep_apply, kmLinfStep_apply, rotLinfNormed_smul_nonneg θ hc]
  module

/-- Counter-clockwise quarter-turn linear operator $(x_0, x_1)^\top \mapsto (-x_1, x_0)^\top$ on
`Linf2`. -/
def rotQuarterLinf : Linf2 →ₗ[ℝ] Linf2 where
  toFun x := mkLinf2 (-x 1) (x 0)
  map_add' x y := by
    ext <;> simp [add_comm]
  map_smul' c x := by
    ext <;> simp

/-- Definitional equality for `rotQuarterLinf`. -/
theorem rotQuarterLinf_def :
    (rotQuarterLinf : Linf2 → Linf2) = fun x ↦ mkLinf2 (-x 1) (x 0) :=
  rfl

/-- Pointwise evaluation formula for `rotQuarterLinf`. -/
@[simp, grind =]
theorem rotQuarterLinf_apply (x : Linf2) : rotQuarterLinf x = mkLinf2 (-x 1) (x 0) :=
  rfl

/-- Quarter-turn rotation preserves the $\ell_\infty$ norm. -/
theorem norm_rotQuarterLinf (x : Linf2) : ‖rotQuarterLinf x‖ = ‖x‖ := by
  rw [rotQuarterLinf_apply, norm_linf2_eq, norm_linf2_eq]
  simp [max_comm]

/-- Applying `rotQuarterLinf` twice negates the vector. -/
theorem rotQuarterLinf_rotQuarterLinf (x : Linf2) :
    rotQuarterLinf (rotQuarterLinf x) = -x := by
  ext <;> simp

/-- `rotLinf θ` commutes with `rotQuarterLinf`. -/
theorem rotLinf_rotQuarterLinf (θ : ℝ) (x : Linf2) :
    rotLinf θ (rotQuarterLinf x) = rotQuarterLinf (rotLinf θ x) := by
  ext
  · rw [rotLinf_zero, rotQuarterLinf_apply, rotQuarterLinf_apply, rotLinf_one]
    simp only [mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [rotLinf_one, rotQuarterLinf_apply, rotQuarterLinf_apply, rotLinf_zero]
    simp only [mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Quarter-turn invariance of `gammaLinf`. -/
theorem gammaLinf_rotQuarterLinf (θ : ℝ) (x : Linf2) :
    gammaLinf θ (rotQuarterLinf x) = gammaLinf θ x := by
  rw [gammaLinf_def, gammaLinf_def, norm_rotQuarterLinf, rotLinf_rotQuarterLinf,
    norm_rotQuarterLinf]

/-- `rotLinfNormed θ` commutes with `rotQuarterLinf`. -/
theorem rotLinfNormed_rotQuarterLinf (θ : ℝ) (x : Linf2) :
    rotLinfNormed θ (rotQuarterLinf x) = rotQuarterLinf (rotLinfNormed θ x) := by
  rw [rotLinfNormed_apply, rotLinfNormed_apply, gammaLinf_rotQuarterLinf,
    rotLinf_rotQuarterLinf, map_smul]

/-- `kmLinfStep θ α` commutes with `rotQuarterLinf`. -/
theorem kmLinfStep_rotQuarterLinf (θ α : ℝ) (x : Linf2) :
    kmLinfStep θ α (rotQuarterLinf x) = rotQuarterLinf (kmLinfStep θ α x) := by
  rw [kmLinfStep_apply, kmLinfStep_apply, rotLinfNormed_rotQuarterLinf, map_add, map_smul,
    map_smul]

/-- Oddness of `kmLinfStep`: $P_\alpha(-x) = -P_\alpha(x)$. -/
theorem kmLinfStep_neg (θ α : ℝ) (x : Linf2) : kmLinfStep θ α (-x) = -kmLinfStep θ α x := by
  rw [← rotQuarterLinf_rotQuarterLinf x, kmLinfStep_rotQuarterLinf, kmLinfStep_rotQuarterLinf,
    rotQuarterLinf_rotQuarterLinf]

/-- `rotLinfNormed θ` is continuous at every nonzero point $x \ne 0$. -/
theorem continuousAt_rotLinfNormed_of_ne_zero {θ : ℝ} {x : Linf2} (hx : x ≠ 0) :
    ContinuousAt (rotLinfNormed θ) x := by
  have hrx : ‖rotLinf θ x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((rotLinf_eq_zero_iff θ x).not.mpr hx)
  have hgamma : ContinuousAt (gammaLinf θ) x :=
    continuous_norm.continuousAt.div (rotLinf θ).continuous.norm.continuousAt hrx
  exact hgamma.smul (rotLinf θ).continuous.continuousAt

/-- `kmLinfStep θ α` is globally continuous on `Linf2` for every $\theta, \alpha \in \mathbb{R}$. -/
theorem continuous_kmLinfStep (θ α : ℝ) : Continuous (kmLinfStep θ α) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hden : 0 < |1 - α| + |α| + 1 := by positivity
    refine ⟨ε / (|1 - α| + |α| + 1), div_pos hε hden, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    rw [dist_eq_norm, kmLinfStep_zero, sub_zero]
    calc ‖kmLinfStep θ α y‖ = ‖(1 - α) • y + α • rotLinfNormed θ y‖ := rfl
      _ ≤ ‖(1 - α) • y‖ + ‖α • rotLinfNormed θ y‖ := norm_add_le _ _
      _ = |1 - α| * ‖y‖ + |α| * ‖rotLinfNormed θ y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (|1 - α| + |α|) * ‖y‖ := by rw [norm_rotLinfNormed]; ring
      _ ≤ (|1 - α| + |α|) * (ε / (|1 - α| + |α| + 1)) :=
        mul_le_mul_of_nonneg_left hy.le (by positivity)
      _ < (|1 - α| + |α| + 1) * (ε / (|1 - α| + |α| + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hden)
      _ = ε := mul_div_cancel₀ ε hden.ne'
  · refine ((continuousAt_id.const_smul (1 - α)).add
      ((continuousAt_rotLinfNormed_of_ne_zero hx).const_smul α)).congr
      (Filter.Eventually.of_forall fun y ↦ rfl)

end CoreProperties

/-! ### Non-Expansiveness Characterization of `rotLinfNormed` -/

section Nonexpansiveness

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.sin_pi,
    Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

private lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

private lemma rotLinf_pi_div_two (x : Linf2) :
    rotLinf (Real.pi / 2) x = rotQuarterLinf x := by
  ext
  · rw [rotLinf_zero, rotQuarterLinf_apply]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rw [rotLinf_one, rotQuarterLinf_apply]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma rotLinfNormed_pi_div_two (x : Linf2) :
    rotLinfNormed (Real.pi / 2) x = rotQuarterLinf x := by
  rcases eq_or_ne x 0 with rfl | hx
  · ext <;> simp
  · have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [rotLinfNormed_apply, gammaLinf_def, rotLinf_pi_div_two, norm_rotQuarterLinf,
      div_self hx_norm, one_smul]

private lemma rotLinf_pi (x : Linf2) : rotLinf Real.pi x = -x := by
  ext
  · rw [rotLinf_zero]
    simp [Real.cos_pi, Real.sin_pi]
  · rw [rotLinf_one]
    simp [Real.cos_pi, Real.sin_pi]

private lemma rotLinfNormed_pi (x : Linf2) : rotLinfNormed Real.pi x = -x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [rotLinfNormed_apply, gammaLinf_def, rotLinf_pi, norm_neg, div_self hx_norm, one_smul]

private lemma rotLinf_three_pi_div_two (x : Linf2) :
    rotLinf (3 * Real.pi / 2) x = -rotQuarterLinf x := by
  ext
  · rw [rotLinf_zero, PiLp.neg_apply, rotQuarterLinf_apply]
    simp [cos_three_pi_div_two, sin_three_pi_div_two]
  · rw [rotLinf_one, PiLp.neg_apply, rotQuarterLinf_apply]
    simp [cos_three_pi_div_two, sin_three_pi_div_two]

private lemma rotLinfNormed_three_pi_div_two (x : Linf2) :
    rotLinfNormed (3 * Real.pi / 2) x = -rotQuarterLinf x := by
  rcases eq_or_ne x 0 with rfl | hx
  · ext <;> simp
  · have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [rotLinfNormed_apply, gammaLinf_def, rotLinf_three_pi_div_two, norm_neg,
      norm_rotQuarterLinf, div_self hx_norm, one_smul]

/-- At $\theta = \pi / 2$, `rotLinfNormed (Real.pi / 2)` is non-expansive on `Linf2`. -/
theorem isNonexpansive_rotLinfNormed_pi_div_two :
    IsNonexpansiveOn Set.univ (rotLinfNormed (Real.pi / 2)) := by
  intro x _ y _
  rw [rotLinfNormed_pi_div_two, rotLinfNormed_pi_div_two, ← map_sub, norm_rotQuarterLinf]

/-- At $\theta = \pi$, `rotLinfNormed Real.pi` is non-expansive on `Linf2`. -/
theorem isNonexpansive_rotLinfNormed_pi :
    IsNonexpansiveOn Set.univ (rotLinfNormed Real.pi) := by
  intro x _ y _
  rw [rotLinfNormed_pi, rotLinfNormed_pi, neg_sub_neg, norm_sub_rev]

/-- At $\theta = 3\pi / 2$, `rotLinfNormed (3 * Real.pi / 2)` is non-expansive on `Linf2`. -/
theorem isNonexpansive_rotLinfNormed_three_pi_div_two :
    IsNonexpansiveOn Set.univ (rotLinfNormed (3 * Real.pi / 2)) := by
  intro x _ y _
  rw [rotLinfNormed_three_pi_div_two, rotLinfNormed_three_pi_div_two, neg_sub_neg,
    ← map_sub, norm_rotQuarterLinf, norm_sub_rev]

private lemma not_isNonexpansive_rotLinfNormed_of_mem_Ioo_zero_pi_div_two
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ IsNonexpansiveOn Set.univ (rotLinfNormed θ) := by
  intro hne
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  set x : Linf2 := mkLinf2 1 0
  set y : Linf2 := mkLinf2 0 1
  have hxy : ‖x - y‖ = 1 := by
    rw [norm_linf2_eq]
    simp [x, y]
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_linf2_eq]
    simp [x]
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_linf2_eq]
    simp [y]
  set m : ℝ := max (Real.cos θ) (Real.sin θ)
  have hm_pos : 0 < m := lt_max_of_lt_left hcos
  have hrx : ‖rotLinf θ x‖ = m := by
    rw [norm_linf2_eq, rotLinf_zero, rotLinf_one]
    simp [x, abs_of_pos hcos, abs_of_pos hsin, m]
  have hry : ‖rotLinf θ y‖ = m := by
    rw [norm_linf2_eq, rotLinf_zero, rotLinf_one]
    simp [y, abs_of_pos hcos, abs_of_pos hsin, max_comm, m]
  have h0_eq : (rotLinfNormed θ x - rotLinfNormed θ y) 0 = (Real.cos θ + Real.sin θ) / m := by
    rw [PiLp.sub_apply, rotLinfNormed_apply, rotLinfNormed_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, gammaLinf_def, gammaLinf_def,
      hx_norm, hy_norm, hrx, hry, rotLinf_zero, rotLinf_zero]
    simp only [x, y, mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hm_lt : m < Real.cos θ + Real.sin θ :=
    max_lt (lt_add_of_pos_right _ hsin) (lt_add_of_pos_left _ hcos)
  have hle : ‖rotLinfNormed θ x - rotLinfNormed θ y‖ ≤ 1 := by
    simpa [hxy] using hne (Set.mem_univ x) (Set.mem_univ y)
  have hcoord : (Real.cos θ + Real.sin θ) / m ≤ ‖rotLinfNormed θ x - rotLinfNormed θ y‖ := by
    rw [norm_linf2_eq, h0_eq, abs_of_pos (div_pos (add_pos hcos hsin) hm_pos)]
    exact le_max_left _ _
  have hlt : 1 < (Real.cos θ + Real.sin θ) / m := (one_lt_div hm_pos).mpr hm_lt
  linarith

/-- Counterexample at $\theta = \pi / 4$: `rotLinfNormed (Real.pi / 4)` is not non-expansive on
`Linf2` (comparing `mkLinf2 1 0` and `mkLinf2 0 1`, whose distance is $1$ while their images
have distance $2$). -/
theorem not_isNonexpansive_rotLinfNormed_pi_div_four :
    ¬ IsNonexpansiveOn Set.univ (rotLinfNormed (Real.pi / 4)) :=
  not_isNonexpansive_rotLinfNormed_of_mem_Ioo_zero_pi_div_two
    ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma rotLinf_add_pi_div_two (θ : ℝ) (x : Linf2) :
    rotLinf (θ + Real.pi / 2) x = rotLinf θ (rotQuarterLinf x) := by
  ext
  · rw [rotLinf_zero, rotLinf_zero, rotQuarterLinf_apply, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    simp only [mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [rotLinf_one, rotLinf_one, rotQuarterLinf_apply, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    simp only [mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma rotLinfNormed_add_pi_div_two (θ : ℝ) (x : Linf2) :
    rotLinfNormed (θ + Real.pi / 2) x = rotLinfNormed θ (rotQuarterLinf x) := by
  rw [rotLinfNormed_apply, rotLinfNormed_apply, gammaLinf_def, gammaLinf_def,
    norm_rotQuarterLinf, rotLinf_add_pi_div_two]

private lemma rotLinf_add_pi (θ : ℝ) (x : Linf2) :
    rotLinf (θ + Real.pi) x = -rotLinf θ x := by
  ext
  · rw [rotLinf_zero, PiLp.neg_apply, rotLinf_zero, Real.cos_add_pi, Real.sin_add_pi]
    ring
  · rw [rotLinf_one, PiLp.neg_apply, rotLinf_one, Real.cos_add_pi, Real.sin_add_pi]
    ring

private lemma rotLinfNormed_add_pi (θ : ℝ) (x : Linf2) :
    rotLinfNormed (θ + Real.pi) x = -rotLinfNormed θ x := by
  rw [rotLinfNormed_apply, rotLinfNormed_apply, gammaLinf_def, gammaLinf_def,
    rotLinf_add_pi, norm_neg, smul_neg]

private lemma isNonexpansive_rotLinfNormed_add_pi_iff (θ : ℝ) :
    IsNonexpansiveOn Set.univ (rotLinfNormed (θ + Real.pi)) ↔
      IsNonexpansiveOn Set.univ (rotLinfNormed θ) := by
  simp only [isNonexpansiveOn_iff, Set.mem_univ, forall_true_left, rotLinfNormed_add_pi,
    neg_sub_neg, norm_sub_rev]

/-- On $(0, \pi]$, `rotLinfNormed θ` is non-expansive on `Linf2` if and only if
$\theta = \pi / 2$ or $\theta = \pi$. -/
theorem isNonexpansive_rotLinfNormed_iff_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 Real.pi) :
    IsNonexpansiveOn Set.univ (rotLinfNormed θ) ↔ θ = Real.pi / 2 ∨ θ = Real.pi := by
  refine ⟨fun hne ↦ ?_, ?_⟩
  · rcases lt_trichotomy θ (Real.pi / 2) with hlt | rfl | hgt
    · exact False.elim (not_isNonexpansive_rotLinfNormed_of_mem_Ioo_zero_pi_div_two
        ⟨hθ.1, hlt⟩ hne)
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
      · exact Or.inr rfl
      · exfalso
        refine not_isNonexpansive_rotLinfNormed_of_mem_Ioo_zero_pi_div_two
          (θ := θ - Real.pi / 2) ⟨sub_pos.mpr hgt, by linarith⟩ fun {u} _ {v} _ ↦ ?_
        set u' : Linf2 := mkLinf2 (u 1) (-u 0)
        set v' : Linf2 := mkLinf2 (v 1) (-v 0)
        have hu' : rotQuarterLinf u' = u := by
          ext <;> simp [u']
        have hv' : rotQuarterLinf v' = v := by
          ext <;> simp [v']
        have hsub : θ = (θ - Real.pi / 2) + Real.pi / 2 := by ring
        calc ‖rotLinfNormed (θ - Real.pi / 2) u - rotLinfNormed (θ - Real.pi / 2) v‖
            = ‖rotLinfNormed θ u' - rotLinfNormed θ v'‖ := by
              conv_rhs => rw [hsub, rotLinfNormed_add_pi_div_two, rotLinfNormed_add_pi_div_two,
                hu', hv']
          _ ≤ ‖u' - v'‖ := hne (Set.mem_univ u') (Set.mem_univ v')
          _ = ‖rotQuarterLinf (u' - v')‖ := (norm_rotQuarterLinf _).symm
          _ = ‖u - v‖ := by rw [map_sub, hu', hv']
  · rintro (rfl | rfl)
    · exact isNonexpansive_rotLinfNormed_pi_div_two
    · exact isNonexpansive_rotLinfNormed_pi

/-- On $(0, 2\pi)$, `rotLinfNormed θ` is non-expansive on `Linf2` if and only if
$\theta \in \{\pi / 2, \pi, 3\pi / 2\}$. -/
theorem isNonexpansive_rotLinfNormed_iff_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    IsNonexpansiveOn Set.univ (rotLinfNormed θ) ↔
      θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 3 * Real.pi / 2 := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · rw [isNonexpansive_rotLinfNormed_iff_of_mem_Ioc ⟨hθ.1, hle⟩]
    refine ⟨fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl), ?_⟩
    rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · linarith [Real.pi_pos]
  · have hφ : θ - Real.pi ∈ Set.Ioc 0 Real.pi := ⟨sub_pos.mpr hgt, by linarith [hθ.2]⟩
    have hadd : θ = (θ - Real.pi) + Real.pi := by ring
    rw [hadd, isNonexpansive_rotLinfNormed_add_pi_iff,
      isNonexpansive_rotLinfNormed_iff_of_mem_Ioc hφ]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inr (by linarith))
      · linarith [hθ.2]
    · rintro (h | h | h)
      · linarith [Real.pi_pos]
      · linarith
      · exact Or.inl (by linarith)

end Nonexpansiveness

/-! ### Quasi-Nonexpansiveness of the Averaged Operator -/

section QuasiNonexpansiveness

/-- For $\theta \in (0, 2\pi)$, $x \in \mathbb{R}^2$ is fixed by `rotLinfNormed θ` if and only
if $x = 0$. -/
theorem rotLinfNormed_eq_self_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (x : Linf2) :
    rotLinfNormed θ x = x ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hx
  have hy : toLinf2.symm x ≠ 0 :=
    (map_ne_zero_iff toLinf2.symm toLinf2.symm.injective).mpr hx
  have hynorm : ‖toLinf2.symm x‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hg_nonneg : 0 ≤ gammaLinf θ x := by
    rw [gammaLinf_def]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnorm_eq : gammaLinf θ x * ‖toLinf2.symm x‖ = ‖toLinf2.symm x‖ := by
    calc gammaLinf θ x * ‖toLinf2.symm x‖
        = gammaLinf θ x * ‖rotL2 θ (toLinf2.symm x)‖ := by rw [norm_rotL2]
      _ = ‖gammaLinf θ x • rotL2 θ (toLinf2.symm x)‖ :=
          (norm_smul_of_nonneg hg_nonneg _).symm
      _ = ‖toLinf2.symm (rotLinfNormed θ x)‖ := by
          rw [rotLinfNormed_apply, map_smul, toLinf2_symm_rotLinf]
      _ = ‖toLinf2.symm x‖ := by rw [h]
  have hg_one : gammaLinf θ x = 1 :=
    mul_right_cancel₀ hynorm (by simpa using hnorm_eq)
  have hrot : rotLinf θ x = x := by
    calc rotLinf θ x = (1 : ℝ) • rotLinf θ x := (one_smul ℝ _).symm
      _ = gammaLinf θ x • rotLinf θ x := by rw [hg_one]
      _ = rotLinfNormed θ x := (rotLinfNormed_apply θ x).symm
      _ = x := h
  exact hx ((rotLinf_eq_self_iff hθ x).mp hrot)

/-- Norm contraction toward the origin for `kmLinfStep θ α`:
$\|P_\alpha(x)\|_\infty \le \|x\|_\infty$ for all $\alpha \in [0, 1]$ and
$x \in \mathbb{R}^2$. -/
theorem norm_kmLinfStep_le (θ : ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x : Linf2) :
    ‖kmLinfStep θ α x‖ ≤ ‖x‖ := by
  calc ‖kmLinfStep θ α x‖ = ‖(1 - α) • x + α • rotLinfNormed θ x‖ := rfl
    _ ≤ ‖(1 - α) • x‖ + ‖α • rotLinfNormed θ x‖ := norm_add_le _ _
    _ = |1 - α| * ‖x‖ + |α| * ‖rotLinfNormed θ x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - α) * ‖x‖ + α * ‖x‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hα.2), abs_of_nonneg hα.1, norm_rotLinfNormed]
    _ = ‖x‖ := by ring

/-- For $\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$, $x \in \mathbb{R}^2$ is fixed by
`kmLinfStep θ α` if and only if $x = 0$. -/
theorem kmLinfStep_eq_self_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : Linf2) :
    kmLinfStep θ α x = x ↔ x = 0 := by
  rw [kmLinfStep_eq_krasnoselskiiAvg]
  exact (isFixedPt_krasnoselskiiAvg_iff hα.1.ne').trans (rotLinfNormed_eq_self_iff hθ x)

/-- For $\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$, the fixed-point set of `kmLinfStep θ α`
is $\{0\}$. -/
theorem fixedPoints_kmLinfStep_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Function.fixedPoints (kmLinfStep θ α) = {0} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, kmLinfStep_eq_self_iff hθ hα,
    Set.mem_singleton_iff]

/-- For every $\theta \in (0, 2\pi)$ and $\alpha \in (0, 1)$, the averaged operator
`kmLinfStep θ α` is quasi-nonexpansive on `Linf2`. -/
theorem isQuasiNonexpansive_kmLinfStep {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsQuasiNonexpansiveOn Set.univ (kmLinfStep θ α) := by
  rw [isQuasiNonexpansiveOn_iff, fixedPointsOn_univ, fixedPoints_kmLinfStep_eq_zero hθ hα]
  refine ⟨⟨0, Set.mem_singleton 0⟩, fun {x} _ {p} hp ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hp with rfl
  simpa using norm_kmLinfStep_le θ ⟨hα.1.le, hα.2.le⟩ x

/-- Along any `kmLinfSeq θ α x₁` orbit with $\alpha \in [0, 1]$, the $\ell_\infty$ norm is
monotone nonincreasing for indices $1 \le m \le n$. -/
theorem antitone_norm_kmLinfSeq {θ : ℝ} {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x₁ : Linf2)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ‖kmLinfSeq θ α x₁ n‖ ≤ ‖kmLinfSeq θ α x₁ m‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, kmLinfSeq_succ_of_pos θ α x₁ (by omega)]
    exact (norm_kmLinfStep_le θ hα _).trans (ih (by omega))

end QuasiNonexpansiveness

/-! ### Finite-Sample Bounds at Special Angles and Source Discrepancy Witnesses -/

section SpecialAnglesAndErrata

private lemma kmLinfStep_pi (α : ℝ) (x : Linf2) :
    kmLinfStep Real.pi α x = (1 - 2 * α) • x := by
  rw [kmLinfStep_apply, rotLinfNormed_pi]
  module

private lemma iterate_kmLinfStep_pi (α : ℝ) (x : Linf2) (n : ℕ) :
    (kmLinfStep Real.pi α)^[n] x = (1 - 2 * α) ^ n • x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, kmLinfStep_pi, smul_smul, pow_succ']

/-- Finite-sample convergence bound for $\theta = \pi$ and $\alpha \in \mathbb{R}$:
$\|x_k - 0\|_\infty \le |1 - 2\alpha|^{k - 1} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_pi (α : ℝ) (x₁ : Linf2)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq Real.pi α x₁ k - 0‖ ≤ |1 - 2 * α| ^ (k - 1) * dist x₁ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sub_zero, Nat.add_sub_cancel, kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel,
    iterate_kmLinfStep_pi, norm_smul, Real.norm_eq_abs, abs_pow, dist_zero_right]

/-- Finite-sample convergence bound for $\theta = \pi$ and $\alpha \le 1/2$:
$\|x_k - 0\|_\infty \le (1 - 2\alpha)^{k - 1} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_pi_of_le_half {α : ℝ} (hα1 : α ≤ 1 / 2)
    (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq Real.pi α x₁ k - 0‖ ≤ (1 - 2 * α) ^ (k - 1) * dist x₁ 0 := by
  have h := linf_finite_sample_bound_pi α x₁ hk
  rwa [abs_of_nonneg (by linarith)] at h

private lemma kmLinfStep_pi_div_two (α : ℝ) (x : Linf2) :
    kmLinfStep (Real.pi / 2) α x = (1 - α) • x + α • rotQuarterLinf x := by
  rw [kmLinfStep_apply, rotLinfNormed_pi_div_two]

private lemma kmLinfStep_pi_div_two_sq (α : ℝ) (x : Linf2) :
    kmLinfStep (Real.pi / 2) α (kmLinfStep (Real.pi / 2) α x) =
      (1 - 2 * α) • x + (2 * α * (1 - α)) • rotQuarterLinf x := by
  rw [kmLinfStep_pi_div_two, kmLinfStep_pi_div_two, map_add, map_smul, map_smul,
    rotQuarterLinf_rotQuarterLinf]
  module

private lemma norm_kmLinfStep_pi_div_two_sq_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : Linf2) :
    ‖(kmLinfStep (Real.pi / 2) α)^[2] x‖ ≤
      (|1 - 2 * α| + 2 * α * (1 - α)) * ‖x‖ := by
  rw [Function.iterate_succ_apply', Function.iterate_one, kmLinfStep_pi_div_two_sq]
  have h2α : 0 ≤ 2 * α * (1 - α) := by nlinarith [hα.1, hα.2]
  calc ‖(1 - 2 * α) • x + (2 * α * (1 - α)) • rotQuarterLinf x‖
      ≤ ‖(1 - 2 * α) • x‖ + ‖(2 * α * (1 - α)) • rotQuarterLinf x‖ := norm_add_le _ _
    _ = |1 - 2 * α| * ‖x‖ + (2 * α * (1 - α)) * ‖rotQuarterLinf x‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_smul_of_nonneg h2α]
    _ = (|1 - 2 * α| + 2 * α * (1 - α)) * ‖x‖ := by rw [norm_rotQuarterLinf]; ring

private lemma norm_iterate_two_mul_kmLinfStep_pi_div_two_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (x : Linf2) (q : ℕ) :
    ‖(kmLinfStep (Real.pi / 2) α)^[2 * q] x‖ ≤
      (|1 - 2 * α| + 2 * α * (1 - α)) ^ q * ‖x‖ := by
  have hc : 0 ≤ |1 - 2 * α| + 2 * α * (1 - α) := by
    have h2α : 0 ≤ 2 * α * (1 - α) := by nlinarith [hα.1, hα.2]
    exact add_nonneg (abs_nonneg _) h2α
  induction q with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, Function.iterate_add_apply]
    calc ‖(kmLinfStep (Real.pi / 2) α)^[2] ((kmLinfStep (Real.pi / 2) α)^[2 * m] x)‖
        ≤ (|1 - 2 * α| + 2 * α * (1 - α)) * ‖(kmLinfStep (Real.pi / 2) α)^[2 * m] x‖ :=
          norm_kmLinfStep_pi_div_two_sq_le hα _
      _ ≤ (|1 - 2 * α| + 2 * α * (1 - α)) *
            ((|1 - 2 * α| + 2 * α * (1 - α)) ^ m * ‖x‖) :=
          mul_le_mul_of_nonneg_left ih hc
      _ = (|1 - 2 * α| + 2 * α * (1 - α)) ^ (m + 1) * ‖x‖ := by
          rw [pow_succ']; ring

/-- Finite-sample convergence bound for $\theta = \pi / 2$ and $\alpha \in (0, 1)$:
$\|x_k - 0\|_\infty \le (|1 - 2\alpha| + 2\alpha(1 - \alpha))^{\lfloor(k - 1)/2\rfloor}
\mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Linf2)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq (Real.pi / 2) α x₁ k - 0‖ ≤
      (|1 - 2 * α| + 2 * α * (1 - α)) ^ ((k - 1) / 2) * dist x₁ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sub_zero, Nat.add_sub_cancel, kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel,
    dist_zero_right]
  have hc_pow : 0 ≤ (|1 - 2 * α| + 2 * α * (1 - α)) ^ (m / 2) := by
    have h2α : 0 ≤ 2 * α * (1 - α) := by nlinarith [hα.1, hα.2]
    exact pow_nonneg (add_nonneg (abs_nonneg _) h2α) _
  have hrem : ‖(kmLinfStep (Real.pi / 2) α)^[m % 2] x₁‖ ≤ ‖x₁‖ := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0, Function.iterate_zero_apply]
    · rw [h1, Function.iterate_one]
      exact norm_kmLinfStep_le (Real.pi / 2) ⟨hα.1.le, hα.2.le⟩ x₁
  have hdecomp : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  nth_rw 1 [hdecomp]
  rw [Function.iterate_add_apply]
  exact (norm_iterate_two_mul_kmLinfStep_pi_div_two_le hα _ (m / 2)).trans
    (mul_le_mul_of_nonneg_left hrem hc_pow)

/-- Finite-sample convergence bound for $\theta = \pi / 2$ at optimal step size $\alpha = 1/2$:
$\|x_k - 0\|_\infty \le (1/2)^{\lfloor(k - 1)/2\rfloor} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_pi_div_two_half (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq (Real.pi / 2) (1 / 2) x₁ k - 0‖ ≤
      (1 / 2 : ℝ) ^ ((k - 1) / 2) * dist x₁ 0 := by
  have h := linf_finite_sample_bound_pi_div_two (α := 1 / 2) ⟨by norm_num, by norm_num⟩ x₁ hk
  have hconst : |1 - 2 * (1 / 2 : ℝ)| + 2 * (1 / 2) * (1 - 1 / 2) = 1 / 2 := by norm_num
  rwa [hconst] at h

private lemma kmLinfStep_three_pi_div_two (α : ℝ) (x : Linf2) :
    kmLinfStep (3 * Real.pi / 2) α x = (1 - α) • x + (-α) • rotQuarterLinf x := by
  rw [kmLinfStep_apply, rotLinfNormed_three_pi_div_two]
  module

private lemma kmLinfStep_three_pi_div_two_sq (α : ℝ) (x : Linf2) :
    kmLinfStep (3 * Real.pi / 2) α (kmLinfStep (3 * Real.pi / 2) α x) =
      (1 - 2 * α) • x + (-(2 * α * (1 - α))) • rotQuarterLinf x := by
  rw [kmLinfStep_three_pi_div_two, kmLinfStep_three_pi_div_two, map_add, map_smul, map_smul,
    rotQuarterLinf_rotQuarterLinf]
  module

private lemma norm_kmLinfStep_three_pi_div_two_sq_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : Linf2) :
    ‖(kmLinfStep (3 * Real.pi / 2) α)^[2] x‖ ≤
      (|1 - 2 * α| + 2 * α * (1 - α)) * ‖x‖ := by
  rw [Function.iterate_succ_apply', Function.iterate_one, kmLinfStep_three_pi_div_two_sq]
  have h2α : 0 ≤ 2 * α * (1 - α) := by nlinarith [hα.1, hα.2]
  calc ‖(1 - 2 * α) • x + (-(2 * α * (1 - α))) • rotQuarterLinf x‖
      ≤ ‖(1 - 2 * α) • x‖ + ‖(-(2 * α * (1 - α))) • rotQuarterLinf x‖ := norm_add_le _ _
    _ = |1 - 2 * α| * ‖x‖ + (2 * α * (1 - α)) * ‖rotQuarterLinf x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg h2α]
    _ = (|1 - 2 * α| + 2 * α * (1 - α)) * ‖x‖ := by rw [norm_rotQuarterLinf]; ring

private lemma norm_iterate_two_mul_kmLinfStep_three_pi_div_two_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (x : Linf2) (q : ℕ) :
    ‖(kmLinfStep (3 * Real.pi / 2) α)^[2 * q] x‖ ≤
      (|1 - 2 * α| + 2 * α * (1 - α)) ^ q * ‖x‖ := by
  have hc : 0 ≤ |1 - 2 * α| + 2 * α * (1 - α) := by
    have h2α : 0 ≤ 2 * α * (1 - α) := by nlinarith [hα.1, hα.2]
    exact add_nonneg (abs_nonneg _) h2α
  induction q with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, Function.iterate_add_apply]
    calc ‖(kmLinfStep (3 * Real.pi / 2) α)^[2] ((kmLinfStep (3 * Real.pi / 2) α)^[2 * m] x)‖
        ≤ (|1 - 2 * α| + 2 * α * (1 - α)) * ‖(kmLinfStep (3 * Real.pi / 2) α)^[2 * m] x‖ :=
          norm_kmLinfStep_three_pi_div_two_sq_le hα _
      _ ≤ (|1 - 2 * α| + 2 * α * (1 - α)) *
            ((|1 - 2 * α| + 2 * α * (1 - α)) ^ m * ‖x‖) :=
          mul_le_mul_of_nonneg_left ih hc
      _ = (|1 - 2 * α| + 2 * α * (1 - α)) ^ (m + 1) * ‖x‖ := by
          rw [pow_succ']; ring

/-- Finite-sample convergence bound for $\theta = 3\pi / 2$ and $\alpha \in (0, 1)$:
$\|x_k - 0\|_\infty \le (|1 - 2\alpha| + 2\alpha(1 - \alpha))^{\lfloor(k - 1)/2\rfloor}
\mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_three_pi_div_two {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Linf2)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq (3 * Real.pi / 2) α x₁ k - 0‖ ≤
      (|1 - 2 * α| + 2 * α * (1 - α)) ^ ((k - 1) / 2) * dist x₁ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sub_zero, Nat.add_sub_cancel, kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel,
    dist_zero_right]
  have hc_pow : 0 ≤ (|1 - 2 * α| + 2 * α * (1 - α)) ^ (m / 2) := by
    have h2α : 0 ≤ 2 * α * (1 - α) := by nlinarith [hα.1, hα.2]
    exact pow_nonneg (add_nonneg (abs_nonneg _) h2α) _
  have hrem : ‖(kmLinfStep (3 * Real.pi / 2) α)^[m % 2] x₁‖ ≤ ‖x₁‖ := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0, Function.iterate_zero_apply]
    · rw [h1, Function.iterate_one]
      exact norm_kmLinfStep_le (3 * Real.pi / 2) ⟨hα.1.le, hα.2.le⟩ x₁
  have hdecomp : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  nth_rw 1 [hdecomp]
  rw [Function.iterate_add_apply]
  exact (norm_iterate_two_mul_kmLinfStep_three_pi_div_two_le hα _ (m / 2)).trans
    (mul_le_mul_of_nonneg_left hrem hc_pow)

/-- Finite-sample convergence bound for $\theta = 3\pi / 2$ at optimal step size $\alpha = 1/2$:
$\|x_k - 0\|_\infty \le (1/2)^{\lfloor(k - 1)/2\rfloor} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_three_pi_div_two_half (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq (3 * Real.pi / 2) (1 / 2) x₁ k - 0‖ ≤
      (1 / 2 : ℝ) ^ ((k - 1) / 2) * dist x₁ 0 := by
  have h :=
    linf_finite_sample_bound_three_pi_div_two (α := 1 / 2) ⟨by norm_num, by norm_num⟩ x₁ hk
  have hconst : |1 - 2 * (1 / 2 : ℝ)| + 2 * (1 / 2) * (1 - 1 / 2) = 1 / 2 := by norm_num
  rwa [hconst] at h

private lemma norm_kmLinfStep_three_pi_div_four_half_le (x : Linf2) :
    ‖kmLinfStep (3 * Real.pi / 4) (1 / 2) x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hγ_hi : gammaLinf (3 * Real.pi / 4) x ≤ Real.sqrt 2 := (gammaLinf_bounds hx).2
    have hγ_nonneg : 0 ≤ gammaLinf (3 * Real.pi / 4) x := by
      rw [gammaLinf_def]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    set c : ℝ := gammaLinf (3 * Real.pi / 4) x * Real.sqrt 2 / 4
    have hc_nonneg : 0 ≤ c := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      positivity
    have hc_le : c ≤ 1 / 2 := by
      calc c = gammaLinf (3 * Real.pi / 4) x * Real.sqrt 2 / 4 := rfl
        _ ≤ Real.sqrt 2 * Real.sqrt 2 / 4 := by gcongr
        _ = 2 / 4 := by rw [Real.mul_self_sqrt two_pos.le]
        _ = 1 / 2 := by norm_num
    have h0_eq : kmLinfStep (3 * Real.pi / 4) (1 / 2) x 0 = (1 / 2 - c) * x 0 + (-c) * x 1 := by
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, rotLinf_zero, cos_three_pi_div_four, sin_three_pi_div_four, c]
      ring
    have h1_eq : kmLinfStep (3 * Real.pi / 4) (1 / 2) x 1 = c * x 0 + (1 / 2 - c) * x 1 := by
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, rotLinf_one, cos_three_pi_div_four, sin_three_pi_div_four, c]
      ring
    have hx0 : |x 0| ≤ ‖x‖ := by
      rw [norm_linf2_eq]
      exact le_max_left _ _
    have hx1 : |x 1| ≤ ‖x‖ := by
      rw [norm_linf2_eq]
      exact le_max_right _ _
    have hsub_nonneg : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hc_le
    have hb0 : |kmLinfStep (3 * Real.pi / 4) (1 / 2) x 0| ≤ (1 / 2 : ℝ) * ‖x‖ := by
      rw [h0_eq]
      calc |(1 / 2 - c) * x 0 + (-c) * x 1|
          ≤ |(1 / 2 - c) * x 0| + |(-c) * x 1| := abs_add_le _ _
        _ = (1 / 2 - c) * |x 0| + c * |x 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hsub_nonneg, abs_neg, abs_of_nonneg hc_nonneg]
        _ ≤ (1 / 2 - c) * ‖x‖ + c * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx0 hsub_nonneg)
            (mul_le_mul_of_nonneg_left hx1 hc_nonneg)
        _ = (1 / 2 : ℝ) * ‖x‖ := by ring
    have hb1 : |kmLinfStep (3 * Real.pi / 4) (1 / 2) x 1| ≤ (1 / 2 : ℝ) * ‖x‖ := by
      rw [h1_eq]
      calc |c * x 0 + (1 / 2 - c) * x 1|
          ≤ |c * x 0| + |(1 / 2 - c) * x 1| := abs_add_le _ _
        _ = c * |x 0| + (1 / 2 - c) * |x 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hsub_nonneg]
        _ ≤ c * ‖x‖ + (1 / 2 - c) * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx0 hc_nonneg)
            (mul_le_mul_of_nonneg_left hx1 hsub_nonneg)
        _ = (1 / 2 : ℝ) * ‖x‖ := by ring
    rw [norm_linf2_eq]
    exact max_le hb0 hb1

/-- Finite-sample convergence bound for $\theta = 3\pi / 4$ at step size $\alpha = 1/2$:
$\|x_k - 0\|_\infty \le (1/2)^{k - 1} \mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_three_pi_div_four (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq (3 * Real.pi / 4) (1 / 2) x₁ k - 0‖ ≤ (1 / 2 : ℝ) ^ (k - 1) * dist x₁ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [sub_zero, Nat.add_sub_cancel, kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel,
    dist_zero_right]
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc ‖kmLinfStep (3 * Real.pi / 4) (1 / 2)
            ((kmLinfStep (3 * Real.pi / 4) (1 / 2))^[j] x₁)‖
        ≤ (1 / 2 : ℝ) * ‖(kmLinfStep (3 * Real.pi / 4) (1 / 2))^[j] x₁‖ :=
          norm_kmLinfStep_three_pi_div_four_half_le _
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * ‖x₁‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (j + 1) * ‖x₁‖ := by
          rw [pow_succ]; ring

/-- Counterexample witness showing that for $\theta = \pi$ and $\alpha \in (1/2, 1)$, the
unguarded bound $\|x_k - 0\|_\infty \le (1 - 2\alpha)^{k - 1} \mathrm{dist}(x_1, 0)$ fails
(for $\alpha = 3/4$, $x_1 = (1, 0)^\top$, and $k = 2$, the left-hand side is $1/2$ while the
right-hand side is $-1/2$). -/
theorem not_linf_pi_bound_without_abs_witness :
    ∃ (α : ℝ) (x₁ : Linf2) (k : ℕ), α ∈ Set.Ioo 0 1 ∧ 1 ≤ k ∧
      ¬ (‖kmLinfSeq Real.pi α x₁ k - 0‖ ≤ (1 - 2 * α) ^ (k - 1) * dist x₁ 0) := by
  refine ⟨3 / 4, mkLinf2 1 0, 2, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  have hseq : kmLinfSeq Real.pi (3 / 4) (mkLinf2 1 0) 2 = (-1 / 2 : ℝ) • mkLinf2 1 0 := by
    rw [kmLinfSeq_const_eq_iterate]
    simp only [Nat.add_one_sub_one, Function.iterate_one, kmLinfStep_pi]
    norm_num
  have hx1 : ‖mkLinf2 1 0‖ = 1 := by
    rw [norm_linf2_eq]
    simp
  rw [sub_zero, hseq, dist_zero_right, norm_smul, Real.norm_eq_abs, hx1]
  norm_num

/-- Counterexample witness showing that for $\theta = \pi / 2$, the bound
$\|x_k - 0\|_\infty \le (1/2)^{\lfloor(k - 1)/2\rfloor} \mathrm{dist}(x_1, 0)$ fails when
$\alpha \ne 1/2$ (for $\alpha = 1/4$, $x_1 = (1, 1)^\top$, and $k = 3$, the left-hand side is
$7/8$ while the right-hand side is $1/2$). -/
theorem not_linf_pi_div_two_half_bound_witness :
    ∃ (α : ℝ) (x₁ : Linf2) (k : ℕ), α ∈ Set.Ioo 0 1 ∧ 1 ≤ k ∧
      ¬ (‖kmLinfSeq (Real.pi / 2) α x₁ k - 0‖ ≤
        (1 / 2 : ℝ) ^ ((k - 1) / 2) * dist x₁ 0) := by
  refine ⟨1 / 4, mkLinf2 1 1, 3, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  have hseq : kmLinfSeq (Real.pi / 2) (1 / 4) (mkLinf2 1 1) 3 = mkLinf2 (1 / 8) (7 / 8) := by
    rw [kmLinfSeq_const_eq_iterate]
    change (kmLinfStep (Real.pi / 2) (1 / 4))^[2] (mkLinf2 1 1) = mkLinf2 (1 / 8) (7 / 8)
    rw [Function.iterate_succ_apply', Function.iterate_one, kmLinfStep_pi_div_two_sq]
    ext <;> simp <;> norm_num
  have hnorm_seq : ‖mkLinf2 (1 / 8) (7 / 8)‖ = 7 / 8 := by
    rw [norm_linf2_eq]
    norm_num
  have hx1 : ‖mkLinf2 1 1‖ = 1 := by
    rw [norm_linf2_eq]
    simp
  rw [sub_zero, hseq, hnorm_seq, dist_zero_right, hx1]
  norm_num

end SpecialAnglesAndErrata

end

end Papers.arxiv_2309_04867
