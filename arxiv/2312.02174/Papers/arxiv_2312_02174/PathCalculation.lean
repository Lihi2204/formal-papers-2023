module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v2),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 3: Path Choice, Path Calculation, Root Exchange, and Loop Homotopy

This module formalizes Section 3 ("Permutation": Subsection 3.1 "Path choice" and Subsection 3.2
"Path calculation") of Alexey Kanel-Belov and Rodion Zaytsev,
*"Insolvability of $x^x = a$ in elementary functions"* (`arXiv:2312.02174v2`):

1. **First part of the path (Section 3.2, equations (99)–(103), Figures 2 & 3)**:
   - Starting from $a = 0$ and the unique real root $x_0 = \mathrm{realRoot}$ of $x + e^x = 0$,
     the vertical line segment $z_1(t) = x_0 + i t$ (`zPathFirst`) maps under $f(z) = z + e^z$
     to $a_1(t) = x_0(1 - \cos t) + i(t - x_0 \sin t)$ (`aPathFirst`, equation (101)).
   - At every critical height $t = y_k = (2k + 1)\pi$, $a_1(y_k) = 2x_0 + i(2k + 1)\pi$
     (equation (102)), whose real part satisfies $2x_0 < -1 = \mathrm{Re}(a_k)$ (line 103).
   - Because $\frac{d}{dt}(t - x_0 \sin t) = 1 - x_0 \cos t \ge 1 + x_0 > 0$, the imaginary part
     $\mathrm{Im}(a_1(t))$ is strictly increasing, so $\mathrm{Im}(a_1(t)) = y_k \iff t = y_k$,
     proving that $a_1(t)$ bends to the left of and avoids every critical value $a_k$.
2. **Second part of the path (Section 3.2, equation (104) and line 105, Figures 2 & 3)**:
   - At height $y_n = (2n + 1)\pi$, the horizontal path $z_2(n, s) = s + i y_n$ (`zPathSecond`)
     for $s \in [x_0, 0]$ maps to the horizontal line $a_2(n, s) = (s - e^s) + i y_n$
     (`aPathSecond`, equation (104)), approaching $a_n = -1 + i y_n$ from the left and avoiding
     all critical values for $s \neq 0$ (`sub_exp_lt_neg_one_of_ne_zero`,
     `aPathSecond_ne_criticalValue`).
3. **Two-root merging and semi-loop exchange around $z_n$ (Section 2.2 line 83, Section 3.1
   lines 92–95, Section 3.2 line 105, Figure 2)**:
   - On the horizontal line $\mathrm{Im}(z) = y_n$, $s \mapsto s - e^s$ is strictly increasing on
     $(-\infty, 0]$ (`strictMonoOn_sub_exp_Iic`) and strictly decreasing on $[0, \infty)$
     (`strictAntiOn_sub_exp_Ici`). For every $s < 0$, there is a unique partner parameter
     $\tilde{s} > 0$ (`existsUnique_pos_sub_exp_eq`, `mirrorParam s`) with
     $\tilde{s} - e^{\tilde{s}} = s - e^s$,
     giving two distinct roots $z_2(n, s)$ and $z_2(n, \tilde{s})$ (`zPartnerBranch n s`) of
     $f(z) = a_2(n, s)$ that merge at $z_n$ as $s \to 0^-$ and are exchanged by the semi-loop
     `zSemiLoop n r` around $z_n$.
4. **Explicit homotopy to a simple loop approach (Section 3.2, lines 111–115, Figures 3 & 4)**:
   - The explicit homotopy `approachHomotopy` continuously deforms `aPathFirst` within the
     punctured plane $\mathbb{C} \setminus \{a_k : k \in \mathbb{Z}\}$ (fixing the endpoints at
     $t = 0$ and $t = y_n$) into a non-oscillating curve in the left half-plane
     $\mathrm{Re}(a) \le 2x_0 < -1$.
-/

public section

namespace Papers.arxiv_2312_02174

open Set

/-! ### Section 3.2 (Part 1): First Part of the Path $z_1(t) = x_0 + i t$ -/

/-- The first part of the path in the $z$-plane, $z_1(t) = x_0 + i t$, moving vertically from the
real root $x_0$ at $t = 0$ to $x_0 + i(2n + 1)\pi$ at $t = y_n$
(Section 3.2, equation (99) and Figure 2). -/
noncomputable def zPathFirst (t : ℝ) : ℂ :=
  (realRoot : ℂ) + (t : ℂ) * Complex.I

theorem zPathFirst_def (t : ℝ) :
    zPathFirst t = (realRoot : ℂ) + (t : ℂ) * Complex.I := by rfl

@[grind =]
theorem zPathFirst_apply (t : ℝ) :
    zPathFirst t = (realRoot : ℂ) + (t : ℂ) * Complex.I := by rfl

@[simp]
theorem zPathFirst_re (t : ℝ) : (zPathFirst t).re = realRoot := by
  simp [zPathFirst]

@[simp]
theorem zPathFirst_im (t : ℝ) : (zPathFirst t).im = t := by
  simp [zPathFirst]

@[simp]
theorem zPathFirst_zero : zPathFirst 0 = (realRoot : ℂ) := by
  simp [zPathFirst]

@[continuity, fun_prop]
theorem continuous_zPathFirst : Continuous zPathFirst :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The first part of the image path in the $a$-plane, $a_1(t) = f(x_0 + i t)$
(Section 3.2, equation (101) and Figure 3). -/
noncomputable def aPathFirst (t : ℝ) : ℂ :=
  expAddMap (zPathFirst t)

theorem aPathFirst_def (t : ℝ) : aPathFirst t = expAddMap (zPathFirst t) := by rfl

@[grind =]
theorem aPathFirst_apply (t : ℝ) : aPathFirst t = expAddMap (zPathFirst t) := by rfl

@[simp]
theorem aPathFirst_zero : aPathFirst 0 = 0 := by
  simp [aPathFirst]

@[continuity, fun_prop]
theorem continuous_aPathFirst : Continuous aPathFirst :=
  differentiable_expAddMap.continuous.comp continuous_zPathFirst

/-- Real part of $a_1(t)$: $\mathrm{Re}(a_1(t)) = x_0(1 - \cos t)$
(Section 3.2, equation (101)). -/
@[simp]
theorem aPathFirst_re (t : ℝ) : (aPathFirst t).re = realRoot * (1 - Real.cos t) := by
  rw [aPathFirst_apply, expAddMap_re, zPathFirst_re, zPathFirst_im, exp_realRoot]
  ring

/-- Imaginary part of $a_1(t)$: $\mathrm{Im}(a_1(t)) = t - x_0 \sin t$
(Section 3.2, equation (101)). -/
@[simp]
theorem aPathFirst_im (t : ℝ) : (aPathFirst t).im = t - realRoot * Real.sin t := by
  rw [aPathFirst_apply, expAddMap_im, zPathFirst_re, zPathFirst_im, exp_realRoot]
  ring

/-- **First Part of the Path Formula (Section 3.2, equation (101))**:
Using $e^{x_0} = -x_0$,
$a_1(t) = x_0 + i t + e^{x_0 + i t} = x_0(1 - \cos t) + i(t - x_0 \sin t)$. -/
theorem aPathFirst_eq (t : ℝ) :
    aPathFirst t =
      ((realRoot * (1 - Real.cos t) : ℝ) : ℂ) +
        ((t - realRoot * Real.sin t : ℝ) : ℂ) * Complex.I := by
  rw [← Complex.re_add_im (aPathFirst t), aPathFirst_re, aPathFirst_im]

/-- Lower bound $2 x_0 \le \mathrm{Re}(a_1(t))$ along the first part of the path. -/
theorem two_mul_realRoot_le_aPathFirst_re (t : ℝ) : 2 * realRoot ≤ (aPathFirst t).re := by
  rw [aPathFirst_re]
  nlinarith [realRoot_neg, Real.neg_one_le_cos t]

/-- Upper bound $\mathrm{Re}(a_1(t)) \le 0$ along the first part of the path. -/
theorem aPathFirst_re_le_zero (t : ℝ) : (aPathFirst t).re ≤ 0 := by
  rw [aPathFirst_re]
  nlinarith [realRoot_neg, Real.cos_le_one t]

/-- The vertical path $z_1(t) = x_0 + i t$ has real part $x_0 < 0$ and thus avoids all critical
points $z_n = i(2n + 1)\pi$. -/
theorem zPathFirst_ne_criticalPoint (t : ℝ) (n : ℤ) : zPathFirst t ≠ criticalPoint n := by
  intro h
  have hre := congrArg Complex.re h
  rw [zPathFirst_re, criticalPoint_re] at hre
  exact ne_of_lt realRoot_neg hre

theorem deriv_expAddMap_zPathFirst_ne_zero (t : ℝ) :
    deriv expAddMap (zPathFirst t) ≠ 0 := by
  intro h
  rcases (deriv_expAddMap_eq_zero_iff (zPathFirst t)).mp h with ⟨n, hn⟩
  exact zPathFirst_ne_criticalPoint t n hn

theorem cos_critIm (k : ℤ) : Real.cos (critIm k) = -1 := by
  have h := congrArg Complex.re (exp_criticalPoint k)
  rw [Complex.exp_re, criticalPoint_re, criticalPoint_im, Real.exp_zero, one_mul,
    Complex.neg_re, Complex.one_re] at h
  exact h

theorem sin_critIm (k : ℤ) : Real.sin (critIm k) = 0 := by
  have h := congrArg Complex.im (exp_criticalPoint k)
  rw [Complex.exp_im, criticalPoint_re, criticalPoint_im, Real.exp_zero, one_mul,
    Complex.neg_im, Complex.one_im, neg_zero] at h
  exact h

theorem aPathFirst_critIm_re (k : ℤ) : (aPathFirst (critIm k)).re = 2 * realRoot := by
  rw [aPathFirst_re, cos_critIm]
  ring

theorem aPathFirst_critIm_im (k : ℤ) : (aPathFirst (critIm k)).im = critIm k := by
  rw [aPathFirst_im, sin_critIm]
  ring

/-- **Path Value at Critical Heights (Section 3.2, equation (102))**:
When $t = (2k + 1)\pi = \mathrm{critIm}\ k$, $a_1(t) = 2x_0 + i(2k + 1)\pi$. -/
theorem aPathFirst_critIm (k : ℤ) :
    aPathFirst (critIm k) = ((2 * realRoot : ℝ) : ℂ) + (critIm k : ℂ) * Complex.I := by
  rw [← Complex.re_add_im (aPathFirst (critIm k)), aPathFirst_critIm_re, aPathFirst_critIm_im]

/-- **Bending Left of the Critical Values (Section 3.2, line 103)**:
At $t = (2k + 1)\pi$, $\mathrm{Re}(a_1(t)) = 2x_0 < -1 = \mathrm{Re}(a_k)$, so $a_1(t)$ passes
strictly to the left of $a_k$. -/
theorem aPathFirst_critIm_re_lt_criticalValue_re (k : ℤ) :
    (aPathFirst (critIm k)).re < (criticalValue k).re := by
  rw [aPathFirst_critIm_re, criticalValue_re]
  exact two_mul_realRoot_lt_neg_one

/-- For any weight $c \in [0, 1]$, the function $t \mapsto t - c x_0 \sin t$ has positive
derivative $1 - c x_0 \cos t > 0$ everywhere and is therefore strictly increasing on
$\mathbb{R}$. -/
private theorem strictMono_sub_mul_realRoot_sin {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    StrictMono (fun t : ℝ => t - c * realRoot * Real.sin t) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => u - c * realRoot * Real.sin u)
        (1 - c * realRoot * Real.cos t) t := by
    intro t
    exact (hasDerivAt_id t).sub ((Real.hasDerivAt_sin t).const_mul (c * realRoot))
  apply strictMono_of_deriv_pos
  intro t
  rw [(hderiv t).deriv]
  have h1 : 0 ≤ c * (-realRoot) := mul_nonneg hc0 (by linarith [realRoot_neg])
  have h2 : c * (-realRoot) < 1 := by nlinarith [neg_one_lt_realRoot, realRoot_neg]
  have h3 : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have h4 : 0 ≤ c * (-realRoot) * (1 + Real.cos t) := mul_nonneg h1 h3
  linarith

/-- The imaginary part $\mathrm{Im}(a_1(t)) = t - x_0 \sin t$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_aPathFirst_im : StrictMono (fun t : ℝ => (aPathFirst t).im) := by
  have h : (fun t : ℝ => (aPathFirst t).im) =
      (fun t : ℝ => t - 1 * realRoot * Real.sin t) := by
    ext t
    rw [aPathFirst_im, one_mul]
  rw [h]
  exact strictMono_sub_mul_realRoot_sin zero_le_one le_rfl

/-- Along the first part of the path, $\mathrm{Im}(a_1(t)) = (2k + 1)\pi$ holds if and only if
$t = (2k + 1)\pi$. -/
theorem aPathFirst_im_eq_critIm_iff (t : ℝ) (k : ℤ) :
    (aPathFirst t).im = critIm k ↔ t = critIm k := by
  refine ⟨fun h => ?_, fun h => h ▸ aPathFirst_critIm_im k⟩
  exact strictMono_aPathFirst_im.injective (h.trans (aPathFirst_critIm_im k).symm)

/-- **Avoidance of Critical Values on the First Part of the Path (Section 3.2, lines 101–103)**:
The curve $a_1(t)$ avoids every critical value $a_k$ for all $t \in \mathbb{R}$. -/
theorem aPathFirst_ne_criticalValue (t : ℝ) (k : ℤ) :
    aPathFirst t ≠ criticalValue k := by
  intro h
  have him : (aPathFirst t).im = critIm k := by
    simpa [criticalValue_im] using congrArg Complex.im h
  have ht : t = critIm k := (aPathFirst_im_eq_critIm_iff t k).mp him
  subst ht
  have hre : (aPathFirst (critIm k)).re = (criticalValue k).re :=
    congrArg Complex.re h
  exact ne_of_lt (aPathFirst_critIm_re_lt_criticalValue_re k) hre

/-! ### Section 3.2 (Part 2): Second Part of the Path $z_2(n, s) = s + i y_n$ -/

/-- The second part of the path in the $z$-plane, $z_2(n, s) = s + i y_n$, moving horizontally at
height $y_n = (2n + 1)\pi$ from $s = x_0$ to the critical point $z_n = i y_n$ at $s = 0$
(Section 3.2, equation (104) and Figure 2). -/
noncomputable def zPathSecond (n : ℤ) (s : ℝ) : ℂ :=
  (s : ℂ) + (critIm n : ℂ) * Complex.I

theorem zPathSecond_def (n : ℤ) (s : ℝ) :
    zPathSecond n s = (s : ℂ) + (critIm n : ℂ) * Complex.I := by rfl

@[grind =]
theorem zPathSecond_apply (n : ℤ) (s : ℝ) :
    zPathSecond n s = (s : ℂ) + (critIm n : ℂ) * Complex.I := by rfl

@[simp]
theorem zPathSecond_re (n : ℤ) (s : ℝ) : (zPathSecond n s).re = s := by
  simp [zPathSecond]

@[simp]
theorem zPathSecond_im (n : ℤ) (s : ℝ) : (zPathSecond n s).im = critIm n := by
  simp [zPathSecond]

@[continuity, fun_prop]
theorem continuous_zPathSecond (n : ℤ) : Continuous (zPathSecond n) :=
  Complex.continuous_ofReal.add continuous_const

/-- The second part of the image path in the $a$-plane, $a_2(n, s) = f(s + i y_n)$
(Section 3.2, equation (104) and Figure 3). -/
noncomputable def aPathSecond (n : ℤ) (s : ℝ) : ℂ :=
  expAddMap (zPathSecond n s)

theorem aPathSecond_def (n : ℤ) (s : ℝ) :
    aPathSecond n s = expAddMap (zPathSecond n s) := by rfl

@[grind =]
theorem aPathSecond_apply (n : ℤ) (s : ℝ) :
    aPathSecond n s = expAddMap (zPathSecond n s) := by rfl

@[continuity, fun_prop]
theorem continuous_aPathSecond (n : ℤ) : Continuous (aPathSecond n) :=
  differentiable_expAddMap.continuous.comp (continuous_zPathSecond n)

/-- Real part of $a_2(n, s)$: $\mathrm{Re}(a_2(n, s)) = s - e^s$
(Section 3.2, equation (104)). -/
@[simp]
theorem aPathSecond_re (n : ℤ) (s : ℝ) : (aPathSecond n s).re = s - Real.exp s := by
  rw [aPathSecond_apply, expAddMap_re, zPathSecond_re, zPathSecond_im, cos_critIm]
  ring

/-- Imaginary part of $a_2(n, s)$: $\mathrm{Im}(a_2(n, s)) = y_n = (2n + 1)\pi$
(Section 3.2, equation (104) and line 105). -/
@[simp]
theorem aPathSecond_im (n : ℤ) (s : ℝ) : (aPathSecond n s).im = critIm n := by
  rw [aPathSecond_apply, expAddMap_im, zPathSecond_re, zPathSecond_im, sin_critIm]
  ring

/-- **Second Part of the Path Formula (Section 3.2, equation (104) and line 105)**:
$a_2(n, s) = f(s + i y_n) = (s - e^s) + i y_n$, moving in a straight line parallel to the real
axis at height $y_n = (2n + 1)\pi$. -/
theorem aPathSecond_eq (n : ℤ) (s : ℝ) :
    aPathSecond n s = ((s - Real.exp s : ℝ) : ℂ) + (critIm n : ℂ) * Complex.I := by
  rw [← Complex.re_add_im (aPathSecond n s), aPathSecond_re, aPathSecond_im]

/-- At $s = x_0$, the second part of the $z$-path joins the endpoint of the first part at
$t = y_n$. -/
@[simp]
theorem zPathSecond_realRoot (n : ℤ) :
    zPathSecond n realRoot = zPathFirst (critIm n) := by rfl

/-- At $s = x_0$, the second part of the $a$-path joins the endpoint of the first part at
$t = y_n$. -/
@[simp]
theorem aPathSecond_realRoot (n : ℤ) :
    aPathSecond n realRoot = aPathFirst (critIm n) := by rfl

/-- At $s = 0$, the second part of the $z$-path reaches the critical point $z_n$. -/
@[simp]
theorem zPathSecond_zero (n : ℤ) : zPathSecond n 0 = criticalPoint n := by
  rw [zPathSecond_apply, criticalPoint_def, Complex.ofReal_zero, zero_add]

/-- At $s = 0$, the second part of the $a$-path reaches the critical value $a_n$. -/
@[simp]
theorem aPathSecond_zero (n : ℤ) : aPathSecond n 0 = criticalValue n := by
  rw [aPathSecond_apply, zPathSecond_zero, expAddMap_criticalPoint]

/-- For every $s \neq 0$, $s - e^s < -1$. -/
theorem sub_exp_lt_neg_one_of_ne_zero {s : ℝ} (hs : s ≠ 0) : s - Real.exp s < -1 := by
  linarith [Real.add_one_lt_exp hs]

/-- For every $s \neq 0$, $a_2(n, s)$ lies strictly to the left of the critical value $a_n$. -/
theorem aPathSecond_re_lt_criticalValue_re (n : ℤ) {s : ℝ} (hs : s ≠ 0) :
    (aPathSecond n s).re < (criticalValue n).re := by
  rw [aPathSecond_re, criticalValue_re]
  exact sub_exp_lt_neg_one_of_ne_zero hs

/-- For every $s \neq 0$, $a_2(n, s)$ avoids all critical values $a_k$. -/
theorem aPathSecond_ne_criticalValue (n k : ℤ) {s : ℝ} (hs : s ≠ 0) :
    aPathSecond n s ≠ criticalValue k := by
  intro h
  have hre : (aPathSecond n s).re = (criticalValue k).re := congrArg Complex.re h
  rw [aPathSecond_re, criticalValue_re] at hre
  exact ne_of_lt (sub_exp_lt_neg_one_of_ne_zero hs) hre

/-- For every $s \neq 0$, $z_2(n, s)$ avoids all critical points $z_k$. -/
theorem zPathSecond_ne_criticalPoint (n k : ℤ) {s : ℝ} (hs : s ≠ 0) :
    zPathSecond n s ≠ criticalPoint k := by
  intro h
  have hre : (zPathSecond n s).re = (criticalPoint k).re := congrArg Complex.re h
  rw [zPathSecond_re, criticalPoint_re] at hre
  exact hs hre

/-! ### Section 3.1 & 3.2: Two-Root Merging and Semi-Loop Exchange Around $z_n$ -/

private theorem hasDerivAt_sub_exp (s : ℝ) :
    HasDerivAt (fun u : ℝ => u - Real.exp u) (1 - Real.exp s) s :=
  (hasDerivAt_id s).sub (Real.hasDerivAt_exp s)

/-- On $(-\infty, 0]$, $s \mapsto s - e^s$ is strictly increasing up to its maximum $-1$ at
$s = 0$. -/
theorem strictMonoOn_sub_exp_Iic :
    StrictMonoOn (fun s : ℝ => s - Real.exp s) (Iic 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic 0)
  · exact (continuous_id.sub Real.continuous_exp).continuousOn
  · intro s hs
    rw [interior_Iic] at hs
    rw [(hasDerivAt_sub_exp s).deriv]
    have hexp : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs
    linarith

/-- On $[0, \infty)$, $s \mapsto s - e^s$ is strictly decreasing from its maximum $-1$ at
$s = 0$. -/
theorem strictAntiOn_sub_exp_Ici :
    StrictAntiOn (fun s : ℝ => s - Real.exp s) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact (continuous_id.sub Real.continuous_exp).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_sub_exp s).deriv]
    have hexp : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    linarith

/-- **Two Merging Real-Line Parameters at Height $y_n$ (Section 2.2 line 83, Section 3.1 line 92)**:
For every $s < 0$, there exists a unique positive real parameter $u > 0$ such that
$u - e^u = s - e^s$. As $s \to 0^-$, both $s + i y_n$ and $u + i y_n$ merge at the first-order
critical point $z_n = i y_n$. -/
theorem existsUnique_pos_sub_exp_eq {s : ℝ} (hs : s < 0) :
    ∃! u : ℝ, 0 < u ∧ u - Real.exp u = s - Real.exp s := by
  set d := Real.exp s - s
  have hd : 1 < d := by
    have h1 := sub_exp_lt_neg_one_of_ne_zero (ne_of_lt hs)
    linarith
  set B := 2 * d
  have hBpos : 0 ≤ B := by linarith
  have hB_val : B - Real.exp B ≤ s - Real.exp s := by
    have hexp2 : Real.exp B = Real.exp d * Real.exp d := by
      have h2d : B = d + d := by ring
      rw [h2d, Real.exp_add]
    have hle : d + 1 ≤ Real.exp d := Real.add_one_le_exp d
    have hd0 : 0 ≤ d + 1 := by linarith
    have hsq : (d + 1) * (d + 1) ≤ Real.exp B := by
      rw [hexp2]
      exact mul_self_le_mul_self hd0 hle
    nlinarith
  have h0_val : s - Real.exp s ≤ (0 : ℝ) - Real.exp 0 := by
    have h1 := sub_exp_lt_neg_one_of_ne_zero (ne_of_lt hs)
    rw [Real.exp_zero]
    linarith
  have hcont : ContinuousOn (fun u : ℝ => u - Real.exp u) (Icc 0 B) :=
    (continuous_id.sub Real.continuous_exp).continuousOn
  rcases intermediate_value_Icc' hBpos hcont ⟨hB_val, h0_val⟩ with ⟨u, huIcc, hu_eq⟩
  dsimp only at hu_eq
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne huIcc.1 ?_
    intro hu0
    subst hu0
    have h1 := sub_exp_lt_neg_one_of_ne_zero (ne_of_lt hs)
    rw [Real.exp_zero] at hu_eq
    linarith
  refine ⟨u, ⟨hu_pos, hu_eq⟩, ?_⟩
  rintro v ⟨hv_pos, hv_eq⟩
  exact strictAntiOn_sub_exp_Ici.injOn (le_of_lt hv_pos) (le_of_lt hu_pos) (hv_eq.trans hu_eq.symm)

/-- The positive partner parameter $\tilde{s} > 0$ satisfying $\tilde{s} - e^{\tilde{s}} = s - e^s$
for $s < 0$ (and $-s$ otherwise). -/
noncomputable def mirrorParam (s : ℝ) : ℝ :=
  if hs : s < 0 then (existsUnique_pos_sub_exp_eq hs).choose else -s

theorem mirrorParam_def (s : ℝ) :
    mirrorParam s = if hs : s < 0 then (existsUnique_pos_sub_exp_eq hs).choose else -s := by rfl

theorem mirrorParam_pos {s : ℝ} (hs : s < 0) : 0 < mirrorParam s := by
  rw [mirrorParam_def]
  split_ifs
  exact (existsUnique_pos_sub_exp_eq hs).choose_spec.1.1

theorem mirrorParam_sub_exp {s : ℝ} (hs : s < 0) :
    mirrorParam s - Real.exp (mirrorParam s) = s - Real.exp s := by
  rw [mirrorParam_def]
  split_ifs
  exact (existsUnique_pos_sub_exp_eq hs).choose_spec.1.2

@[simp]
theorem mirrorParam_zero : mirrorParam 0 = 0 := by
  simp [mirrorParam]

/-- The partner root branch $z_2(n, \tilde{s}) = \tilde{s} + i y_n$ on the right of the critical
point $z_n = i y_n$ that shares the same image $a_2(n, s)$ under $f(z) = z + e^z$ as $z_2(n, s)$
(Section 3.1, line 92 and Figure 2). -/
noncomputable def zPartnerBranch (n : ℤ) (s : ℝ) : ℂ :=
  zPathSecond n (mirrorParam s)

theorem zPartnerBranch_def (n : ℤ) (s : ℝ) :
    zPartnerBranch n s = zPathSecond n (mirrorParam s) := by rfl

@[grind =]
theorem zPartnerBranch_apply (n : ℤ) (s : ℝ) :
    zPartnerBranch n s = zPathSecond n (mirrorParam s) := by rfl

@[simp]
theorem zPartnerBranch_zero (n : ℤ) : zPartnerBranch n 0 = criticalPoint n := by
  rw [zPartnerBranch_apply, mirrorParam_zero, zPathSecond_zero]

/-- For every $s < 0$, the incoming branch $z_2(n, s)$ ($\mathrm{Re} = s < 0$) and the partner
branch $z_2(n, \tilde{s})$ ($\mathrm{Re} = \tilde{s} > 0$) are distinct points in $\mathbb{C}$. -/
theorem zPartnerBranch_ne_zPathSecond (n : ℤ) {s : ℝ} (hs : s < 0) :
    zPartnerBranch n s ≠ zPathSecond n s := by
  intro h
  have hre := congrArg Complex.re h
  simp only [zPartnerBranch_apply, zPathSecond_re] at hre
  linarith [mirrorParam_pos hs]

/-- **Partner Branch Sharing the Same Parameter Value $a_2(n, s)$
(Section 2.2 line 83, Section 3.1 line 92)**:
For every $s < 0$, $f(z_2(n, \tilde{s})) = a_2(n, s) = f(z_2(n, s))$. -/
theorem expAddMap_zPartnerBranch (n : ℤ) {s : ℝ} (hs : s < 0) :
    expAddMap (zPartnerBranch n s) = aPathSecond n s := by
  rw [zPartnerBranch_apply, ← aPathSecond_apply, aPathSecond_eq, aPathSecond_eq,
    mirrorParam_sub_exp hs]

/-- The semi-loop $z_{\mathrm{loop}}(n, r, \theta) = z_n - r e^{i\theta}$ ($\theta \in [0, \pi]$)
around the $n$-th critical point $z_n$, connecting $z_2(n, -r) = -r + i y_n$ at $\theta = 0$ to
$z_2(n, r) = r + i y_n$ at $\theta = \pi$ while avoiding $z_n$ (Section 3.1, line 92, Figure 2). -/
noncomputable def zSemiLoop (n : ℤ) (r θ : ℝ) : ℂ :=
  criticalPoint n - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

theorem zSemiLoop_def (n : ℤ) (r θ : ℝ) :
    zSemiLoop n r θ = criticalPoint n - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rfl

@[grind =]
theorem zSemiLoop_apply (n : ℤ) (r θ : ℝ) :
    zSemiLoop n r θ = criticalPoint n - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rfl

@[simp]
theorem zSemiLoop_zero (n : ℤ) (r : ℝ) :
    zSemiLoop n r 0 = zPathSecond n (-r) := by
  simp only [zSemiLoop_apply, zPathSecond_apply, criticalPoint_def, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_neg]
  ring

@[simp]
theorem zSemiLoop_pi (n : ℤ) (r : ℝ) :
    zSemiLoop n r Real.pi = zPathSecond n r := by
  simp only [zSemiLoop_apply, zPathSecond_apply, criticalPoint_def, Complex.exp_pi_mul_I]
  ring

theorem zSemiLoop_ne_criticalPoint (n : ℤ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    zSemiLoop n r θ ≠ criticalPoint n := by
  rw [zSemiLoop_apply, Ne, sub_eq_self]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)

/-! ### Section 3.2 (Figures 3 & 4): Explicit Homotopy in $\mathbb{C} \setminus \{a_k\}$ -/

/-- The cutoff profile $\phi(t) = \min(1, |t|/\pi)$ used to deform the oscillating approach path
$a_1(t)$ into the left half-plane $\mathrm{Re}(a) \le 2x_0 < -1$ (Section 3.2, Figure 4). -/
noncomputable def leftShiftProfile (t : ℝ) : ℝ :=
  min 1 (|t| / Real.pi)

theorem leftShiftProfile_def (t : ℝ) :
    leftShiftProfile t = min 1 (|t| / Real.pi) := by rfl

@[grind =]
theorem leftShiftProfile_apply (t : ℝ) :
    leftShiftProfile t = min 1 (|t| / Real.pi) := by rfl

@[continuity, fun_prop]
theorem continuous_leftShiftProfile : Continuous leftShiftProfile :=
  continuous_const.min (continuous_abs.div_const Real.pi)

@[simp]
theorem leftShiftProfile_zero : leftShiftProfile 0 = 0 := by
  simp [leftShiftProfile]

private theorem one_le_abs_two_mul_int_add_one (n : ℤ) : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by
  have h1 : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs (by omega)
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|2 * n + 1| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem leftShiftProfile_critIm (n : ℤ) : leftShiftProfile (critIm n) = 1 := by
  rw [leftShiftProfile_apply, critIm_apply, abs_mul, abs_of_pos Real.pi_pos,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, min_eq_left]
  exact one_le_abs_two_mul_int_add_one n

/-- Explicit homotopy $H(\lambda, t)$ ($\lambda \in [0, 1]$) deforming the oscillating curve
$a_1(t) = x_0(1 - \cos t) + i(t - x_0 \sin t)$ (Figure 3) at $\lambda = 0$ to the non-oscillating
curve $2x_0 \phi(t) + i t$ (Figure 4) at $\lambda = 1$ inside
$\mathbb{C} \setminus \{a_k : k \in \mathbb{Z}\}$ (Section 3.2, lines 111–115). -/
noncomputable def approachHomotopy (lam t : ℝ) : ℂ :=
  (((1 - lam) * realRoot * (1 - Real.cos t) +
      lam * (2 * realRoot * leftShiftProfile t) : ℝ) : ℂ) +
    ((t - (1 - lam) * realRoot * Real.sin t : ℝ) : ℂ) * Complex.I

theorem approachHomotopy_def (lam t : ℝ) :
    approachHomotopy lam t =
      (((1 - lam) * realRoot * (1 - Real.cos t) +
          lam * (2 * realRoot * leftShiftProfile t) : ℝ) : ℂ) +
        ((t - (1 - lam) * realRoot * Real.sin t : ℝ) : ℂ) * Complex.I := by rfl

@[grind =]
theorem approachHomotopy_apply (lam t : ℝ) :
    approachHomotopy lam t =
      (((1 - lam) * realRoot * (1 - Real.cos t) +
          lam * (2 * realRoot * leftShiftProfile t) : ℝ) : ℂ) +
        ((t - (1 - lam) * realRoot * Real.sin t : ℝ) : ℂ) * Complex.I := by rfl

@[simp]
theorem approachHomotopy_re (lam t : ℝ) :
    (approachHomotopy lam t).re =
      (1 - lam) * realRoot * (1 - Real.cos t) +
        lam * (2 * realRoot * leftShiftProfile t) := by
  rw [approachHomotopy_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

@[simp]
theorem approachHomotopy_im (lam t : ℝ) :
    (approachHomotopy lam t).im = t - (1 - lam) * realRoot * Real.sin t := by
  rw [approachHomotopy_apply]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

theorem continuous_approachHomotopy : Continuous (Function.uncurry approachHomotopy) := by
  have hre : Continuous (fun p : ℝ × ℝ =>
      (1 - p.1) * realRoot * (1 - Real.cos p.2) +
        p.1 * (2 * realRoot * leftShiftProfile p.2)) :=
    (((continuous_const.sub continuous_fst).mul continuous_const).mul
      (continuous_const.sub (Real.continuous_cos.comp continuous_snd))).add
      (continuous_fst.mul
        (continuous_const.mul (continuous_leftShiftProfile.comp continuous_snd)))
  have him : Continuous (fun p : ℝ × ℝ =>
      p.2 - (1 - p.1) * realRoot * Real.sin p.2) :=
    continuous_snd.sub
      (((continuous_const.sub continuous_fst).mul continuous_const).mul
        (Real.continuous_sin.comp continuous_snd))
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)

/-- At $\lambda = 0$, the homotopy starts at `aPathFirst`. -/
@[simp]
theorem approachHomotopy_zero_left (t : ℝ) :
    approachHomotopy 0 t = aPathFirst t := by
  rw [approachHomotopy_apply, aPathFirst_eq]
  simp

/-- At $\lambda = 1$, the homotopy ends at the simple curve $2x_0 \phi(t) + i t$ in the left
half-plane (Figure 4). -/
@[simp]
theorem approachHomotopy_one_left (t : ℝ) :
    approachHomotopy 1 t =
      ((2 * realRoot * leftShiftProfile t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  rw [approachHomotopy_apply]
  simp

/-- The homotopy fixes the basepoint $a = 0$ at $t = 0$ for all $\lambda \in \mathbb{R}$. -/
@[simp]
theorem approachHomotopy_zero_right (lam : ℝ) :
    approachHomotopy lam 0 = 0 := by
  simp [approachHomotopy]

/-- The homotopy fixes the critical-height endpoints $a_1(y_n) = 2x_0 + i(2n + 1)\pi$ for all
$\lambda \in \mathbb{R}$. -/
theorem approachHomotopy_critIm_right (lam : ℝ) (n : ℤ) :
    approachHomotopy lam (critIm n) = aPathFirst (critIm n) := by
  apply Complex.ext
  · rw [approachHomotopy_re, aPathFirst_critIm_re, cos_critIm, leftShiftProfile_critIm]
    ring
  · rw [approachHomotopy_im, aPathFirst_critIm_im, sin_critIm]
    ring

/-- **Homotopy Avoidance of Critical Values (Section 3.2, lines 111–115, Figures 3 & 4)**:
For every $\lambda \in [0, 1]$, $t \in \mathbb{R}$, and $k \in \mathbb{Z}$, the deformed path point
$H(\lambda, t)$ avoids the critical value $a_k$. -/
theorem approachHomotopy_ne_criticalValue {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (t : ℝ) (k : ℤ) :
    approachHomotopy lam t ≠ criticalValue k := by
  intro h
  have him : (approachHomotopy lam t).im = critIm k := by
    simpa [criticalValue_im] using congrArg Complex.im h
  have hmono : StrictMono (fun u : ℝ => (approachHomotopy lam u).im) := by
    have hfun : (fun u : ℝ => (approachHomotopy lam u).im) =
        (fun u : ℝ => u - (1 - lam) * realRoot * Real.sin u) := by
      ext u
      exact approachHomotopy_im lam u
    rw [hfun]
    exact strictMono_sub_mul_realRoot_sin (by linarith) (by linarith)
  have him_crit : (approachHomotopy lam (critIm k)).im = critIm k := by
    rw [approachHomotopy_critIm_right, aPathFirst_critIm_im]
  have ht : t = critIm k := hmono.injective (him.trans him_crit.symm)
  subst ht
  rw [approachHomotopy_critIm_right] at h
  exact aPathFirst_ne_criticalValue (critIm k) k h

end Papers.arxiv_2312_02174

end
