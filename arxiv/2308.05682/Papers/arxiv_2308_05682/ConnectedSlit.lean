module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Connected Sigma-Model Branch-Cut Root and Fourier Kernel Holomorphy

Definitions and complex-analytic properties of the square-root branch
$a(q) = \sqrt{q^2 + 2\gamma\lambda_1 q + \gamma^2}$ on $\mathbb{C} \setminus [q_-, q_+]$ and
the analytically continued kernel $\phi(k, q)$ in Section 2.2 of Yan V. Fyodorov
(`arXiv:2308.05682v1`, line 270).

## Main declarations

- `slitRootPlus`, `slitRootMinus`, `slitBranchRoot`, `slitCutSqrt`, `slitCutCompl`: branch points
  $q_\pm = -\gamma(\lambda_1 \mp \sqrt{\lambda_1^2 - 1})$, holomorphic branch of
  $\sqrt{q^2 + 2\gamma\lambda_1 q + \gamma^2}$, slit-plane complement, and cut square root
  $s(\lambda_1, v)$.
- `phiKernel`, `slitKernelArg`, `slitKernelArgD1`, `slitKernelDiff`: analytically continued
  Fourier kernel $\phi(k, q)$ and explicit derivatives on $\mathbb{C} \setminus [q_-, q_+]$.
- `slitBranchRoot_sq`, `slitBranchRoot_ofReal_gt`, `slitBranchRoot_ofReal_pos`: algebraic
  identities and positive real-axis specialization.
- `hasDerivAt_slitBranchRoot`, `hasDerivAt_slitKernelArg`, `hasDerivAt_slitKernelArgD1`,
  `phiKernel_eq_slitKernelDiff`: complex differentiability and closed form on
  $\mathbb{C} \setminus [q_-, q_+]$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 268–276, Eq. `\ref{slitphiA}`).

## Formalization notes

- Line 270 defines $\phi(k, q)$ without the $(2\pi)^{-1}$ prefactor from line 177; see
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

/-! ### 1. Branch Points, Slit Square Root, and `phiKernel` Definitions -/

/-- Upper branch point $q_+ = -\gamma(\lambda_1 - \sqrt{\lambda_1^2 - 1}) < 0$ of
$q^2 + 2\gamma\lambda_1 q + \gamma^2$. -/
noncomputable def slitRootPlus (γ lam1 : ℝ) : ℝ :=
  -γ * (lam1 - Real.sqrt (lam1 ^ 2 - 1))

/-- Unfolding lemma for `slitRootPlus`. -/
theorem slitRootPlus_def (γ lam1 : ℝ) :
    slitRootPlus γ lam1 = -γ * (lam1 - Real.sqrt (lam1 ^ 2 - 1)) := by
  unfold slitRootPlus
  rfl

/-- Lower branch point $q_- = -\gamma(\lambda_1 + \sqrt{\lambda_1^2 - 1}) < 0$ of
$q^2 + 2\gamma\lambda_1 q + \gamma^2$. -/
noncomputable def slitRootMinus (γ lam1 : ℝ) : ℝ :=
  -γ * (lam1 + Real.sqrt (lam1 ^ 2 - 1))

/-- Unfolding lemma for `slitRootMinus`. -/
theorem slitRootMinus_def (γ lam1 : ℝ) :
    slitRootMinus γ lam1 = -γ * (lam1 + Real.sqrt (lam1 ^ 2 - 1)) := by
  unfold slitRootMinus
  rfl

/-- Holomorphic branch of $\sqrt{q^2 + 2\gamma\lambda_1 q + \gamma^2}$ on the slit plane
$\mathbb{C} \setminus [q_-, q_+]$ agreeing with $+\sqrt{q^2 + 2\gamma\lambda_1 q + \gamma^2}$
on $(q_+, \infty)$. -/
noncomputable def slitBranchRoot (γ lam1 : ℝ) (q : ℂ) : ℂ :=
  (q - (slitRootPlus γ lam1 : ℂ)) *
    Complex.exp ((1 / 2 : ℂ) *
      Complex.log ((q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ))))

/-- Unfolding lemma for `slitBranchRoot`. -/
theorem slitBranchRoot_def (γ lam1 : ℝ) (q : ℂ) :
    slitBranchRoot γ lam1 q =
      (q - (slitRootPlus γ lam1 : ℂ)) *
        Complex.exp ((1 / 2 : ℂ) *
          Complex.log ((q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)))) := by
  unfold slitBranchRoot
  rfl

/-- Slit square root $s(\lambda_1, v) = \sqrt{2\gamma\lambda_1 v - v^2 - \gamma^2}$ along the
branch cut $q = -v$ ($v > 0$). -/
noncomputable def slitCutSqrt (γ lam1 v : ℝ) : ℝ :=
  Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2)

/-- Unfolding lemma for `slitCutSqrt`. -/
theorem slitCutSqrt_def (γ lam1 v : ℝ) :
    slitCutSqrt γ lam1 v = Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) := by
  unfold slitCutSqrt
  rfl

/-- Complement $\mathbb{C} \setminus [q_-, q_+]$ of the branch cut. -/
def slitCutCompl (γ lam1 : ℝ) : Set ℂ :=
  {q : ℂ | q.im ≠ 0 ∨ q.re < slitRootMinus γ lam1 ∨ slitRootPlus γ lam1 < q.re}

/-- Unfolding lemma for `slitCutCompl`. -/
theorem slitCutCompl_def (γ lam1 : ℝ) (q : ℂ) :
    q ∈ slitCutCompl γ lam1 ↔
      q.im ≠ 0 ∨ q.re < slitRootMinus γ lam1 ∨ slitRootPlus γ lam1 < q.re := by
  unfold slitCutCompl
  rfl

/-- Pre-differentiated kernel factor $w \frac{e^{-|k| a(w)}}{a(w)}$ inside $\phi(k, q)$. -/
noncomputable def slitKernelArg (γ lam1 k : ℝ) (w : ℂ) : ℂ :=
  w * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w) / slitBranchRoot γ lam1 w

/-- Unfolding lemma for `slitKernelArg`. -/
theorem slitKernelArg_def (γ lam1 k : ℝ) (w : ℂ) :
    slitKernelArg γ lam1 k w =
      w * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w) /
        slitBranchRoot γ lam1 w := by
  unfold slitKernelArg
  rfl

/-- Explicit first complex derivative $\partial_w (w e^{-|k| a(w)} / a(w))$ on
$\mathbb{C} \setminus [q_-, q_+]$. -/
noncomputable def slitKernelArgD1 (γ lam1 k : ℝ) (w : ℂ) : ℂ :=
  let a := slitBranchRoot γ lam1 w
  let c : ℂ := ((|k| : ℝ) : ℂ)
  Complex.exp (-c * a) *
    (((γ : ℂ) * ((lam1 : ℂ) * w + (γ : ℂ)) - c * w * (w + (γ : ℂ) * (lam1 : ℂ)) * a) /
      a ^ 3)

/-- Unfolding lemma for `slitKernelArgD1`. -/
theorem slitKernelArgD1_def (γ lam1 k : ℝ) (w : ℂ) :
    slitKernelArgD1 γ lam1 k w =
      let a := slitBranchRoot γ lam1 w
      let c : ℂ := ((|k| : ℝ) : ℂ)
      Complex.exp (-c * a) *
        (((γ : ℂ) * ((lam1 : ℂ) * w + (γ : ℂ)) - c * w * (w + (γ : ℂ) * (lam1 : ℂ)) * a) /
          a ^ 3) := by
  unfold slitKernelArgD1
  rfl

/-- Explicit closed-form value of $(\partial_w^2 - k^2)(w e^{-|k| a(w)} / a(w))$ on
$\mathbb{C} \setminus [q_-, q_+]$. -/
noncomputable def slitKernelDiff (γ lam1 k : ℝ) (w : ℂ) : ℂ :=
  let a := slitBranchRoot γ lam1 w
  let c : ℂ := ((|k| : ℝ) : ℂ)
  let Q := (γ : ℂ) * (-2 * (lam1 : ℂ) * w ^ 2 -
    (γ : ℂ) * ((lam1 : ℂ) ^ 2 + 3) * w - 2 * (γ : ℂ) ^ 2 * (lam1 : ℂ))
  Complex.exp (-c * a) *
    (c ^ 2 * (γ : ℂ) ^ 2 * ((lam1 : ℂ) ^ 2 - 1) * w / a ^ 3 + (1 + c * a) * Q / a ^ 5)

/-- Unfolding lemma for `slitKernelDiff`. -/
theorem slitKernelDiff_def (γ lam1 k : ℝ) (w : ℂ) :
    slitKernelDiff γ lam1 k w =
      let a := slitBranchRoot γ lam1 w
      let c : ℂ := ((|k| : ℝ) : ℂ)
      let Q := (γ : ℂ) * (-2 * (lam1 : ℂ) * w ^ 2 -
        (γ : ℂ) * ((lam1 : ℂ) ^ 2 + 3) * w - 2 * (γ : ℂ) ^ 2 * (lam1 : ℂ))
      Complex.exp (-c * a) *
        (c ^ 2 * (γ : ℂ) ^ 2 * ((lam1 : ℂ) ^ 2 - 1) * w / a ^ 3 + (1 + c * a) * Q / a ^ 5) := by
  unfold slitKernelDiff
  rfl

/-- Analytically continued Fourier kernel $\phi(k, q) = \frac{\pi\gamma}{2}
(\partial_q^2 - k^2)\bigl(q \frac{e^{-|k| a(q)}}{a(q)}\bigr)$ of Section 2.2 (line 270). -/
noncomputable def phiKernel (γ lam1 k : ℝ) (q : ℂ) : ℂ :=
  ((Real.pi * γ / 2 : ℝ) : ℂ) *
    (deriv (deriv (fun w : ℂ ↦
      w * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w) /
        slitBranchRoot γ lam1 w)) q -
      ((k ^ 2 : ℝ) : ℂ) *
        (q * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 q) /
          slitBranchRoot γ lam1 q))

/-- Unfolding lemma for `phiKernel`. -/
theorem phiKernel_def (γ lam1 k : ℝ) (q : ℂ) :
    phiKernel γ lam1 k q =
      ((Real.pi * γ / 2 : ℝ) : ℂ) *
        (deriv (deriv (fun w : ℂ ↦
          w * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w) /
            slitBranchRoot γ lam1 w)) q -
          ((k ^ 2 : ℝ) : ℂ) *
            (q * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 q) /
              slitBranchRoot γ lam1 q)) := by
  unfold phiKernel
  rfl

/-! ### 2. Branch-Point Algebra and Holomorphy Outside `[q_-, q_+]` -/

private lemma slitRoot_sum (γ lam1 : ℝ) :
    slitRootPlus γ lam1 + slitRootMinus γ lam1 = -2 * γ * lam1 := by
  rw [slitRootPlus_def, slitRootMinus_def]
  ring

private lemma slitRoot_mul (γ lam1 : ℝ) (hlam1 : 1 ≤ lam1) :
    slitRootPlus γ lam1 * slitRootMinus γ lam1 = γ ^ 2 := by
  rw [slitRootPlus_def, slitRootMinus_def]
  have hsq : Real.sqrt (lam1 ^ 2 - 1) ^ 2 = lam1 ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  nlinarith

/-- Factorization $(q - q_+)(q - q_-) = q^2 + 2\gamma\lambda_1 q + \gamma^2$ in $\mathbb{C}$. -/
lemma slitRoot_factorization_complex (γ lam1 : ℝ) (hlam1 : 1 ≤ lam1) (q : ℂ) :
    (q - (slitRootPlus γ lam1 : ℂ)) * (q - (slitRootMinus γ lam1 : ℂ)) =
      q ^ 2 + 2 * (γ : ℂ) * (lam1 : ℂ) * q + (γ : ℂ) ^ 2 := by
  have hsum : (slitRootPlus γ lam1 : ℂ) + (slitRootMinus γ lam1 : ℂ) =
      -2 * (γ : ℂ) * (lam1 : ℂ) := by
    exact_mod_cast slitRoot_sum γ lam1
  have hmul : (slitRootPlus γ lam1 : ℂ) * (slitRootMinus γ lam1 : ℂ) = (γ : ℂ) ^ 2 := by
    exact_mod_cast slitRoot_mul γ lam1 hlam1
  linear_combination -q * hsum + hmul

/-- Real factorization $(q - q_+)(q - q_-) = q^2 + 2\gamma\lambda_1 q + \gamma^2$. -/
lemma slitRoot_factorization_real (γ lam1 : ℝ) (hlam1 : 1 ≤ lam1) (q : ℝ) :
    (q - slitRootPlus γ lam1) * (q - slitRootMinus γ lam1) =
      q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 := by
  have h := congrArg Complex.re (slitRoot_factorization_complex γ lam1 hlam1 (q : ℂ))
  exact_mod_cast h

/-- Ordering $q_- \le q_+ < 0$ for $\gamma > 0$ and $\lambda_1 \ge 1$. -/
lemma slitRootMinus_le_slitRootPlus {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) :
    slitRootMinus γ lam1 ≤ slitRootPlus γ lam1 ∧ slitRootPlus γ lam1 < 0 := by
  rw [slitRootMinus_def, slitRootPlus_def]
  have h0 : 0 ≤ Real.sqrt (lam1 ^ 2 - 1) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (lam1 ^ 2 - 1) < lam1 := by
    have h1 : Real.sqrt (lam1 ^ 2 - 1) ^ 2 = lam1 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict ordering $q_- < q_+ < 0$ for $\gamma > 0$ and $\lambda_1 > 1$. -/
lemma slitRootMinus_lt_slitRootPlus {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 < lam1) :
    slitRootMinus γ lam1 < slitRootPlus γ lam1 ∧ slitRootPlus γ lam1 < 0 := by
  have hpos : 0 < Real.sqrt (lam1 ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  refine ⟨?_, (slitRootMinus_le_slitRootPlus hγ hlam1.le).2⟩
  rw [slitRootMinus_def, slitRootPlus_def]
  nlinarith

/-- For $\lambda_1 \ge 1$ and $q \notin \{q_-, q_+\}$,
`slitBranchRoot γ lam1 q ^ 2 = q^2 + 2γλ₁q + γ^2`. -/
theorem slitBranchRoot_sq (γ lam1 : ℝ) (hlam1 : 1 ≤ lam1) {q : ℂ}
    (hqp : q ≠ (slitRootPlus γ lam1 : ℂ)) (hqm : q ≠ (slitRootMinus γ lam1 : ℂ)) :
    slitBranchRoot γ lam1 q ^ 2 = q ^ 2 + 2 * (γ : ℂ) * (lam1 : ℂ) * q + (γ : ℂ) ^ 2 := by
  rw [slitBranchRoot_def, mul_pow, ← Complex.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) *
      Complex.log ((q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)))) =
      Complex.log ((q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ))) := by
    push_cast; ring
  have hdiv_ne : (q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hqm) (sub_ne_zero.mpr hqp)
  have hp_ne : q - (slitRootPlus γ lam1 : ℂ) ≠ 0 := sub_ne_zero.mpr hqp
  rw [h2, Complex.exp_log hdiv_ne, ← slitRoot_factorization_complex γ lam1 hlam1 q]
  field_simp [hp_ne]

/-- For real $q > q_+$ (in particular all $q > 0$ when $\gamma > 0, \lambda_1 \ge 1$),
`slitBranchRoot γ lam1 q = Real.sqrt (q^2 + 2γλ₁q + γ^2)`. -/
theorem slitBranchRoot_ofReal_gt (γ lam1 : ℝ) (hlam1 : 1 ≤ lam1) {q : ℝ}
    (hγ : 0 < γ) (hq : slitRootPlus γ lam1 < q) :
    slitBranchRoot γ lam1 (q : ℂ) =
      (Real.sqrt (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) : ℂ) := by
  have hqm : slitRootMinus γ lam1 < q :=
    lt_of_le_of_lt (slitRootMinus_le_slitRootPlus hγ hlam1).1 hq
  have hp_pos : 0 < q - slitRootPlus γ lam1 := sub_pos.mpr hq
  have hm_pos : 0 < q - slitRootMinus γ lam1 := sub_pos.mpr hqm
  have hr_pos : 0 < (q - slitRootMinus γ lam1) / (q - slitRootPlus γ lam1) :=
    div_pos hm_pos hp_pos
  rw [slitBranchRoot_def]
  have hcast : ((q : ℂ) - (slitRootMinus γ lam1 : ℂ)) / ((q : ℂ) - (slitRootPlus γ lam1 : ℂ)) =
      (((q - slitRootMinus γ lam1) / (q - slitRootPlus γ lam1) : ℝ) : ℂ) := by
    push_cast; rfl
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_log hr_pos.le, h12, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hr_pos, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hm_pos.le, ← slitRoot_factorization_real γ lam1 hlam1 q,
    Real.sqrt_mul hp_pos.le]
  have hsne : Real.sqrt (q - slitRootPlus γ lam1) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  field_simp [hsne]
  exact (Real.sq_sqrt hp_pos.le).symm

/-- Specialization of `slitBranchRoot_ofReal_gt` to $q > 0$ (for $\gamma > 0, \lambda_1 \ge 1$). -/
theorem slitBranchRoot_ofReal_pos (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) {q : ℝ}
    (hq : 0 < q) :
    slitBranchRoot γ lam1 (q : ℂ) =
      (Real.sqrt (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) : ℂ) :=
  slitBranchRoot_ofReal_gt γ lam1 hlam1 hγ ((slitRootMinus_le_slitRootPlus hγ hlam1).2.trans hq)

/-- Openness of the branch-cut complement $\mathbb{C} \setminus [q_-, q_+]$. -/
lemma isOpen_slitCutCompl (γ lam1 : ℝ) : IsOpen (slitCutCompl γ lam1) := by
  rw [show slitCutCompl γ lam1 =
      {q : ℂ | q.im ≠ 0} ∪ ({q : ℂ | q.re < slitRootMinus γ lam1} ∪
        {q : ℂ | slitRootPlus γ lam1 < q.re}) from rfl]
  refine IsOpen.union (isOpen_ne.preimage Complex.continuous_im) ?_
  exact IsOpen.union (isOpen_Iio.preimage Complex.continuous_re)
    (isOpen_Ioi.preimage Complex.continuous_re)

/-- Points in $\mathbb{C} \setminus [q_-, q_+]$ avoid both branch points $q_+$ and $q_-$. -/
lemma slitCutCompl_ne_roots {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) {q : ℂ}
    (hq : q ∈ slitCutCompl γ lam1) :
    q ≠ (slitRootPlus γ lam1 : ℂ) ∧ q ≠ (slitRootMinus γ lam1 : ℂ) := by
  have hle := (slitRootMinus_le_slitRootPlus hγ hlam1).1
  rw [slitCutCompl_def] at hq
  rcases hq with him | hlt | hgt
  · constructor <;> intro h0 <;> apply him <;> simp [h0]
  · constructor <;> intro h0 <;> have hre := congrArg Complex.re h0 <;> simp at hre <;> linarith
  · constructor <;> intro h0 <;> have hre := congrArg Complex.re h0 <;> simp at hre <;> linarith

private lemma ratio_mem_slitPlane_of_im_ne_zero {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    {q : ℂ} (him : q.im ≠ 0) :
    (q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hp_ne : q - (slitRootPlus γ lam1 : ℂ) ≠ 0 := by
    intro h0
    have h := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h
    exact him h
  by_cases h1 : lam1 = 1
  · subst h1
    have heq : slitRootMinus γ 1 = slitRootPlus γ 1 := by
      rw [slitRootMinus_def, slitRootPlus_def]; norm_num
    rw [heq, div_self hp_ne]
    exact Or.inl zero_lt_one
  · have hlt1 : 1 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm h1)
    have hdiff_pos : 0 < slitRootPlus γ lam1 - slitRootMinus γ lam1 := by
      linarith [(slitRootMinus_lt_slitRootPlus hγ hlt1).1]
    have hsplit : (q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)) =
        1 + ((slitRootPlus γ lam1 - slitRootMinus γ lam1 : ℝ) : ℂ) *
          (q - (slitRootPlus γ lam1 : ℂ))⁻¹ := by
      rw [← div_eq_mul_inv]
      field_simp [hp_ne]; push_cast; ring
    rw [hsplit]
    right
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
    have hns_pos : 0 < Complex.normSq (q - (slitRootPlus γ lam1 : ℂ)) :=
      Complex.normSq_pos.mpr hp_ne
    have hw_im : (q - (slitRootPlus γ lam1 : ℂ)).im = q.im := by simp
    rw [hw_im]
    exact mul_ne_zero hdiff_pos.ne' (div_ne_zero (neg_ne_zero.mpr him) hns_pos.ne')

private lemma ratio_mem_slitPlane_of_not_mem_Icc {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    {q : ℂ} (hq : q ∈ slitCutCompl γ lam1) :
    (q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)) ∈ Complex.slitPlane := by
  by_cases him : q.im ≠ 0
  · exact ratio_mem_slitPlane_of_im_ne_zero hγ hlam1 him
  · have him0 : q.im = 0 := not_not.mp him
    have hqre : (q.re : ℂ) = q := Complex.ext (by simp) him0.symm
    rw [slitCutCompl_def] at hq
    rcases hq with hne | hlt | hgt
    · exact absurd him0 hne
    · have hle := (slitRootMinus_le_slitRootPlus hγ hlam1).1
      have hr : 0 < (q.re - slitRootMinus γ lam1) / (q.re - slitRootPlus γ lam1) :=
        div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hcast : (q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)) =
          (((q.re - slitRootMinus γ lam1) / (q.re - slitRootPlus γ lam1) : ℝ) : ℂ) := by
        rw [← hqre]; push_cast; rfl
      rw [hcast, Complex.mem_slitPlane_iff]
      exact Or.inl (by rw [Complex.ofReal_re]; exact hr)
    · have hle := (slitRootMinus_le_slitRootPlus hγ hlam1).1
      have hr : 0 < (q.re - slitRootMinus γ lam1) / (q.re - slitRootPlus γ lam1) :=
        div_pos (by linarith) (by linarith)
      have hcast : (q - (slitRootMinus γ lam1 : ℂ)) / (q - (slitRootPlus γ lam1 : ℂ)) =
          (((q.re - slitRootMinus γ lam1) / (q.re - slitRootPlus γ lam1) : ℝ) : ℂ) := by
        rw [← hqre]; push_cast; rfl
      rw [hcast, Complex.mem_slitPlane_iff]
      exact Or.inl (by rw [Complex.ofReal_re]; exact hr)

/-- Nonvanishing of `slitBranchRoot γ lam1 q` whenever $q \ne q_+$. -/
lemma slitBranchRoot_ne_zero_of_ne {γ lam1 : ℝ} {q : ℂ}
    (hqp : q ≠ (slitRootPlus γ lam1 : ℂ)) : slitBranchRoot γ lam1 q ≠ 0 := by
  rw [slitBranchRoot_def]
  exact mul_ne_zero (sub_ne_zero.mpr hqp) (Complex.exp_ne_zero _)

/-- Holomorphic complex derivative of `slitBranchRoot γ lam1` on $\mathbb{C} \setminus [q_-, q_+]$:
$\frac{d}{dq} a(q) = \frac{q + \gamma\lambda_1}{a(q)}$. -/
theorem hasDerivAt_slitBranchRoot {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) {q : ℂ}
    (hq : q ∈ slitCutCompl γ lam1) :
    HasDerivAt (slitBranchRoot γ lam1)
      ((q + (γ : ℂ) * (lam1 : ℂ)) / slitBranchRoot γ lam1 q) q := by
  obtain ⟨hqp, hqm⟩ := slitCutCompl_ne_roots hγ hlam1 hq
  have hp_ne : q - (slitRootPlus γ lam1 : ℂ) ≠ 0 := sub_ne_zero.mpr hqp
  have hm_ne : q - (slitRootMinus γ lam1 : ℂ) ≠ 0 := sub_ne_zero.mpr hqm
  have ha_ne : slitBranchRoot γ lam1 q ≠ 0 := slitBranchRoot_ne_zero_of_ne hqp
  let r : ℂ → ℂ := fun w ↦ (w - (slitRootMinus γ lam1 : ℂ)) / (w - (slitRootPlus γ lam1 : ℂ))
  have hr_deriv : HasDerivAt r
      (((slitRootMinus γ lam1 : ℂ) - (slitRootPlus γ lam1 : ℂ)) /
        (q - (slitRootPlus γ lam1 : ℂ)) ^ 2) q := by
    have h1 := ((hasDerivAt_id q).sub_const (slitRootMinus γ lam1 : ℂ)).div
      ((hasDerivAt_id q).sub_const (slitRootPlus γ lam1 : ℂ)) hp_ne
    refine (h1.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv ?_
    simp only [id_eq]; ring
  have hr_mem : r q ∈ Complex.slitPlane := ratio_mem_slitPlane_of_not_mem_Icc hγ hlam1 hq
  have hlog : HasDerivAt (fun w ↦ Complex.log (r w))
      (((slitRootMinus γ lam1 : ℂ) - (slitRootPlus γ lam1 : ℂ)) /
        ((q - (slitRootMinus γ lam1 : ℂ)) * (q - (slitRootPlus γ lam1 : ℂ)))) q := by
    refine ((Complex.hasDerivAt_log hr_mem).comp q hr_deriv).congr_deriv ?_
    dsimp [r]
    field_simp [hp_ne, hm_ne]
  have hexp : HasDerivAt (fun w ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (r w)))
      (Complex.exp ((1 / 2 : ℂ) * Complex.log (r q)) *
        ((1 / 2 : ℂ) * (((slitRootMinus γ lam1 : ℂ) - (slitRootPlus γ lam1 : ℂ)) /
          ((q - (slitRootMinus γ lam1 : ℂ)) * (q - (slitRootPlus γ lam1 : ℂ)))))) q :=
    (hlog.const_mul (1 / 2 : ℂ)).cexp
  have hmul : HasDerivAt (slitBranchRoot γ lam1)
      (1 * Complex.exp ((1 / 2 : ℂ) * Complex.log (r q)) +
        (q - (slitRootPlus γ lam1 : ℂ)) *
          (Complex.exp ((1 / 2 : ℂ) * Complex.log (r q)) *
            ((1 / 2 : ℂ) * (((slitRootMinus γ lam1 : ℂ) - (slitRootPlus γ lam1 : ℂ)) /
              ((q - (slitRootMinus γ lam1 : ℂ)) * (q - (slitRootPlus γ lam1 : ℂ))))))) q :=
    (((hasDerivAt_id q).sub_const (slitRootPlus γ lam1 : ℂ)).mul hexp).congr_of_eventuallyEq
      (.of_forall fun w ↦ (slitBranchRoot_def γ lam1 w))
  refine hmul.congr_deriv ?_
  have hsum : (slitRootPlus γ lam1 : ℂ) + (slitRootMinus γ lam1 : ℂ) =
      -2 * (γ : ℂ) * (lam1 : ℂ) := by
    exact_mod_cast slitRoot_sum γ lam1
  have hsq : slitBranchRoot γ lam1 q ^ 2 =
      (q - (slitRootPlus γ lam1 : ℂ)) * (q - (slitRootMinus γ lam1 : ℂ)) := by
    rw [slitBranchRoot_sq γ lam1 hlam1 hqp hqm, slitRoot_factorization_complex γ lam1 hlam1 q]
  set E := Complex.exp ((1 / 2 : ℂ) * Complex.log (r q))
  have ha_eq : slitBranchRoot γ lam1 q = (q - (slitRootPlus γ lam1 : ℂ)) * E :=
    slitBranchRoot_def γ lam1 q
  have hE_sq : (q - (slitRootPlus γ lam1 : ℂ)) * E ^ 2 = q - (slitRootMinus γ lam1 : ℂ) := by
    rw [ha_eq, mul_pow] at hsq
    exact mul_left_cancel₀ hp_ne (by linear_combination hsq)
  rw [eq_div_iff ha_ne, ha_eq]
  field_simp [hp_ne, hm_ne]
  have hrew : E ^ 2 * (q - (slitRootPlus γ lam1 : ℂ)) = (q - (slitRootPlus γ lam1 : ℂ)) * E ^ 2 :=
    mul_comm _ _
  rw [hrew, hE_sq]
  linear_combination -(q - (slitRootMinus γ lam1 : ℂ)) * hsum

/-! ### 3. Explicit Derivatives of `slitKernelArg` and `phiKernel` Closed Form -/

/-- First complex derivative of `slitKernelArg γ lam1 k` on $\mathbb{C} \setminus [q_-, q_+]$. -/
theorem hasDerivAt_slitKernelArg {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℂ} (hq : q ∈ slitCutCompl γ lam1) :
    HasDerivAt (slitKernelArg γ lam1 k) (slitKernelArgD1 γ lam1 k q) q := by
  obtain ⟨hqp, hqm⟩ := slitCutCompl_ne_roots hγ hlam1 hq
  have ha_ne : slitBranchRoot γ lam1 q ≠ 0 := slitBranchRoot_ne_zero_of_ne hqp
  have ha_d := hasDerivAt_slitBranchRoot hγ hlam1 hq
  set c : ℂ := ((|k| : ℝ) : ℂ)
  have he_d : HasDerivAt (fun w : ℂ ↦ Complex.exp (-c * slitBranchRoot γ lam1 w))
      (Complex.exp (-c * slitBranchRoot γ lam1 q) *
        (-c * ((q + (γ : ℂ) * (lam1 : ℂ)) / slitBranchRoot γ lam1 q))) q :=
    (ha_d.const_mul (-c)).cexp
  have hdiv : HasDerivAt (slitKernelArg γ lam1 k)
      (((1 * Complex.exp (-c * slitBranchRoot γ lam1 q) +
          q * (Complex.exp (-c * slitBranchRoot γ lam1 q) *
            (-c * ((q + (γ : ℂ) * (lam1 : ℂ)) / slitBranchRoot γ lam1 q)))) *
          slitBranchRoot γ lam1 q -
        q * Complex.exp (-c * slitBranchRoot γ lam1 q) *
          ((q + (γ : ℂ) * (lam1 : ℂ)) / slitBranchRoot γ lam1 q)) /
        slitBranchRoot γ lam1 q ^ 2) q :=
    (((hasDerivAt_id q).mul he_d).div ha_d ha_ne).congr_of_eventuallyEq
      (.of_forall fun w ↦ slitKernelArg_def γ lam1 k w)
  refine hdiv.congr_deriv ?_
  rw [slitKernelArgD1_def]
  have ha2 : slitBranchRoot γ lam1 q ^ 2 =
      q ^ 2 + 2 * (γ : ℂ) * (lam1 : ℂ) * q + (γ : ℂ) ^ 2 :=
    slitBranchRoot_sq γ lam1 hlam1 hqp hqm
  have hexp_eq : Complex.exp (-(c * slitBranchRoot γ lam1 q)) =
      Complex.exp (-(slitBranchRoot γ lam1 q * ((|k| : ℝ) : ℂ))) := by
    congr 2; dsimp only [c]; ring
  dsimp only
  field_simp [ha_ne]
  rw [hexp_eq]
  dsimp only [c]
  linear_combination
    Complex.exp (-(slitBranchRoot γ lam1 q * ((|k| : ℝ) : ℂ))) * ha2

/-- Second complex derivative identity for `slitKernelArgD1 γ lam1 k` on
$\mathbb{C} \setminus [q_-, q_+]$. -/
theorem hasDerivAt_slitKernelArgD1 {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℂ} (hq : q ∈ slitCutCompl γ lam1) :
    HasDerivAt (slitKernelArgD1 γ lam1 k)
      (slitKernelDiff γ lam1 k q + ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k q) q := by
  obtain ⟨hqp, hqm⟩ := slitCutCompl_ne_roots hγ hlam1 hq
  have ha_ne : slitBranchRoot γ lam1 q ≠ 0 := slitBranchRoot_ne_zero_of_ne hqp
  have ha_d := hasDerivAt_slitBranchRoot hγ hlam1 hq
  set a := slitBranchRoot γ lam1 q
  set c : ℂ := ((|k| : ℝ) : ℂ)
  set e := Complex.exp (-c * a)
  have he_d : HasDerivAt (fun w : ℂ ↦ Complex.exp (-c * slitBranchRoot γ lam1 w))
      (e * (-c * ((q + (γ : ℂ) * (lam1 : ℂ)) / a))) q :=
    (ha_d.const_mul (-c)).cexp
  let N : ℂ → ℂ := fun w ↦
    (γ : ℂ) * ((lam1 : ℂ) * w + (γ : ℂ)) - c * w * (w + (γ : ℂ) * (lam1 : ℂ)) *
      slitBranchRoot γ lam1 w
  have hN_lin : HasDerivAt (fun w : ℂ ↦ (γ : ℂ) * ((lam1 : ℂ) * w + (γ : ℂ)))
      ((γ : ℂ) * (lam1 : ℂ)) q := by
    have h1 := (((hasDerivAt_id q).const_mul (lam1 : ℂ)).add_const (γ : ℂ)).const_mul (γ : ℂ)
    exact (h1.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv (by simp)
  have hpoly : HasDerivAt (fun w : ℂ ↦ c * w * (w + (γ : ℂ) * (lam1 : ℂ)))
      (c * (2 * q + (γ : ℂ) * (lam1 : ℂ))) q := by
    have h1 :=
      ((hasDerivAt_id q).const_mul c).mul ((hasDerivAt_id q).add_const ((γ : ℂ) * (lam1 : ℂ)))
    exact (h1.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv (by simp; ring)
  have hN_d : HasDerivAt N
      ((γ : ℂ) * (lam1 : ℂ) -
        (c * (2 * q + (γ : ℂ) * (lam1 : ℂ)) * a +
          c * q * (q + (γ : ℂ) * (lam1 : ℂ)) * ((q + (γ : ℂ) * (lam1 : ℂ)) / a))) q :=
    (hN_lin.sub (hpoly.mul ha_d)).congr_of_eventuallyEq (.of_forall fun w ↦ rfl)
  have ha3_d : HasDerivAt (fun w : ℂ ↦ slitBranchRoot γ lam1 w ^ 3)
      (3 * a ^ 2 * ((q + (γ : ℂ) * (lam1 : ℂ)) / a)) q := by
    have h := (hasDerivAt_pow 3 a).comp q ha_d
    exact (h.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv (by norm_num)
  have hquot := hN_d.div ha3_d (pow_ne_zero 3 ha_ne)
  have htot := (he_d.mul hquot).congr_of_eventuallyEq
    (.of_forall fun w ↦ slitKernelArgD1_def γ lam1 k w)
  refine htot.congr_deriv ?_
  rw [slitKernelDiff_def, slitKernelArg_def]
  dsimp only [Pi.div_apply, N, e, a]
  have hc2 : c ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; rw [← Complex.ofReal_pow, sq_abs]
  have ha2 : slitBranchRoot γ lam1 q ^ 2 =
      q ^ 2 + 2 * (γ : ℂ) * (lam1 : ℂ) * q + (γ : ℂ) ^ 2 :=
    slitBranchRoot_sq γ lam1 hlam1 hqp hqm
  change _ = Complex.exp (-c * slitBranchRoot γ lam1 q) *
    (c ^ 2 * (γ : ℂ) ^ 2 * ((lam1 : ℂ) ^ 2 - 1) * q / slitBranchRoot γ lam1 q ^ 3 +
      (1 + c * slitBranchRoot γ lam1 q) *
        ((γ : ℂ) * (-2 * (lam1 : ℂ) * q ^ 2 - (γ : ℂ) * ((lam1 : ℂ) ^ 2 + 3) * q -
          2 * (γ : ℂ) ^ 2 * (lam1 : ℂ))) / slitBranchRoot γ lam1 q ^ 5) +
    ((k ^ 2 : ℝ) : ℂ) * (q * Complex.exp (-c * slitBranchRoot γ lam1 q) / slitBranchRoot γ lam1 q)
  rw [← hc2]
  field_simp [show slitBranchRoot γ lam1 q ≠ 0 from ha_ne]
  ring_nf
  rw [show slitBranchRoot γ lam1 q ^ 3 =
      slitBranchRoot γ lam1 q ^ 2 * slitBranchRoot γ lam1 q by ring,
    show slitBranchRoot γ lam1 q ^ 4 = (slitBranchRoot γ lam1 q ^ 2) ^ 2 by ring, ha2]
  ring

/-- Explicit closed form
$\phi(k, q) = \frac{\pi\gamma}{2}\,\mathrm{slitKernelDiff}(\gamma, \lambda_1, k, q)$
on $\mathbb{C} \setminus [q_-, q_+]$. -/
theorem phiKernel_eq_slitKernelDiff {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℂ} (hq : q ∈ slitCutCompl γ lam1) :
    phiKernel γ lam1 k q = ((Real.pi * γ / 2 : ℝ) : ℂ) * slitKernelDiff γ lam1 k q := by
  rw [phiKernel_def]
  have h1_ev : (fun w ↦ deriv (slitKernelArg γ lam1 k) w) =ᶠ[nhds q] slitKernelArgD1 γ lam1 k := by
    filter_upwards [(isOpen_slitCutCompl γ lam1).mem_nhds hq] with w hw
    exact (hasDerivAt_slitKernelArg hγ hlam1 k hw).deriv
  have hd2 : deriv (fun w ↦ deriv (slitKernelArg γ lam1 k) w) q =
      slitKernelDiff γ lam1 k q + ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k q := by
    rw [h1_ev.deriv_eq]
    exact (hasDerivAt_slitKernelArgD1 hγ hlam1 k hq).deriv
  change ((Real.pi * γ / 2 : ℝ) : ℂ) *
      (deriv (fun w ↦ deriv (slitKernelArg γ lam1 k) w) q -
        ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k q) = _
  rw [hd2, add_sub_cancel_right]

end

end Papers.arxiv_2308_05682
