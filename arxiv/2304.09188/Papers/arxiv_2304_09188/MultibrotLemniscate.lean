module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Stålhammar, Cristiane Morais Smith,
   "Fractal Nodal Band Structures", arXiv:2304.09188 (v1), https://arxiv.org/abs/2304.09188v1,
   DOI: https://doi.org/10.1103/PhysRevResearch.5.043043. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Ring

/-!
# Multibrot and Newton Lemniscate Iterations

This module formalizes the complex polynomial recurrence $z_{n+1} = z_n^d + c$, the Bernoulli
lemniscate equipotential contours
$\mathrm{Re}[F(x,y,d)]^2 + \mathrm{Im}[F(x,y,d)]^2 = r^2$,
the $|d - 1|$-fold discrete rotational symmetry of Multibrot iterates for integer $d \ge 2$, and the
damped Newton iteration $z_{n+1} = z_n - a\,p(z_n)/p'(z_n)$ from Sections 2 and 5 of
Stålhammar and Morais Smith (`arXiv:2304.09188v1`).

## Main declarations

* `Papers.arxiv_2304_09188.multibrotIter`: the $n$-step Multibrot iterate $F_n(c, d)$ defined
  recursively by $F_0(c, d) = 0$ and $F_{n+1}(c, d) = F_n(c, d)^d + c$ (so $F_1(c, d) = c$,
  $F_2(c, d) = c^d + c$, etc.).
* `Papers.arxiv_2304_09188.multibrotLemniscate`,
  `Papers.arxiv_2304_09188.multibrotInterior`,
  `Papers.arxiv_2304_09188.multibrotExterior`: the Bernoulli lemniscate contour
  $|F_n(c, d)|^2 = r^2$, interior $|F_n(c, d)|^2 < r^2$, and exterior $|F_n(c, d)|^2 > r^2$.
* `Papers.arxiv_2304_09188.multibrotIter_zero`: vanishing $F_n(0, d) = 0$ for $d \ge 1$.
* `Papers.arxiv_2304_09188.multibrotIter_mul_rootOfUnity`,
  `Papers.arxiv_2304_09188.mem_multibrotLemniscate_mul_rootOfUnity`: $|d - 1|$-fold discrete
  rotational equivariance of $F_n$ and invariance of the Multibrot lemniscate under
  multiplication by $(d - 1)$-st roots of unity for integer $d \ge 2$.
* `Papers.arxiv_2304_09188.newtonStep`, `Papers.arxiv_2304_09188.newtonIter`,
  `Papers.arxiv_2304_09188.newtonLemniscate`: damped complex Newton iteration and its
  equipotential contour $|z_n|^2 = r^2$.

## Source correspondence

* `Main_Resub.tex` (`arXiv:2304.09188v1`):
  - Eq. (1) `\label{eq:iteration}` -> `multibrotIter`, `multibrotIter_zero_step`,
    `multibrotIter_succ_step`, `multibrotIter_one_step`, `multibrotIter_two_step`
  - Eq. (2) `\label{eq:fractalboundary}` -> `multibrotLemniscate`, `mem_multibrotLemniscate_iff`,
    `multibrotInterior`, `mem_multibrotInterior_iff`, `multibrotExterior`,
    `mem_multibrotExterior_iff`
  - Section 2, line 126 (`|d-1|`-fold rotational symmetry) ->
    `multibrotIter_mul_rootOfUnity`, `mem_multibrotLemniscate_mul_rootOfUnity`,
    `mem_multibrotInterior_mul_rootOfUnity`
  - Section 5, Eq. (11) `\label{eq:Newton}` & Fig. `\ref{fig:Newton}` -> `newtonStep`,
    `newtonIter`, `newtonLemniscate`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09188

/-- The $n$-step Multibrot polynomial iterate $F_n(c, d)$ defined by $F_0(c, d) = 0$ and
$F_{n+1}(c, d) = F_n(c, d)^d + c$, so that $F_1(c, d) = c$, $F_2(c, d) = c + c^d$, and
$F_n(x + i y, d)$ gives the $n$-step nested expression in Eq. (1). -/
@[expose] def multibrotIter (d : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, c => multibrotIter d n c ^ d + c

/-- Definitional unfolding of `multibrotIter`. -/
theorem multibrotIter_def (d n : ℕ) (c : ℂ) :
    multibrotIter d n c = Nat.rec (fun _ ↦ (0 : ℂ)) (fun _ ih z ↦ ih z ^ d + z) n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [multibrotIter, ih]

@[simp]
theorem multibrotIter_zero_step (d : ℕ) (c : ℂ) : multibrotIter d 0 c = 0 := rfl

@[simp]
theorem multibrotIter_succ_step (d n : ℕ) (c : ℂ) :
    multibrotIter d (n + 1) c = multibrotIter d n c ^ d + c := rfl

/-- For $d \ge 1$, after one step $F_1(c, d) = c$. -/
theorem multibrotIter_one_step {d : ℕ} (hd : 1 ≤ d) (c : ℂ) : multibrotIter d 1 c = c := by
  have hd0 : d ≠ 0 := by omega
  simp [zero_pow hd0]

/-- For $d \ge 1$, after two steps $F_2(c, d) = c^d + c$. -/
theorem multibrotIter_two_step {d : ℕ} (hd : 1 ≤ d) (c : ℂ) :
    multibrotIter d 2 c = c ^ d + c := by
  rw [multibrotIter_succ_step, multibrotIter_one_step hd]

/-- For $d \ge 1$, the origin $c = 0$ is fixed at $0$ for every iteration depth $n$. -/
@[simp]
theorem multibrotIter_zero {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : multibrotIter d n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd0 : d ≠ 0 := by omega
    simp [ih, zero_pow hd0]

/-- Equivariance of the Multibrot iterate under multiplication by a $(d - 1)$-st root of unity
$\zeta$ ($\zeta^{d - 1} = 1$, $d \ge 2$): $F_n(\zeta c, d) = \zeta F_n(c, d)$. -/
theorem multibrotIter_mul_rootOfUnity {d : ℕ} (hd : 2 ≤ d) {ζ : ℂ} (hζ : ζ ^ (d - 1) = 1)
    (n : ℕ) (c : ℂ) :
    multibrotIter d n (ζ * c) = ζ * multibrotIter d n c := by
  have hζd : ζ ^ d = ζ := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ, hζ, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [multibrotIter_succ_step, ih, mul_pow, hζd]
    ring

/-- The $n$-step Bernoulli lemniscate contour $\mathrm{Re}[F_n(x+iy, d)]^2 +
\mathrm{Im}[F_n(x+iy, d)]^2 = r^2$ approximating the Multibrot boundary. -/
@[expose] def multibrotLemniscate (d n : ℕ) (r : ℝ) : Set ℂ :=
  {c : ℂ | (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 = r ^ 2}

/-- The interior region $\mathrm{Re}[F_n(x+iy, d)]^2 + \mathrm{Im}[F_n(x+iy, d)]^2
< r^2$ enclosed by the $n$-step Multibrot lemniscate. -/
@[expose] def multibrotInterior (d n : ℕ) (r : ℝ) : Set ℂ :=
  {c : ℂ | (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 < r ^ 2}

/-- The exterior region $\mathrm{Re}[F_n(x+iy, d)]^2 + \mathrm{Im}[F_n(x+iy, d)]^2
> r^2$ outside the $n$-step Multibrot lemniscate. -/
@[expose] def multibrotExterior (d n : ℕ) (r : ℝ) : Set ℂ :=
  {c : ℂ | r ^ 2 < (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2}

@[simp]
theorem mem_multibrotLemniscate_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    c ∈ multibrotLemniscate d n r ↔
      (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 = r ^ 2 := Iff.rfl

@[simp]
theorem mem_multibrotInterior_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    c ∈ multibrotInterior d n r ↔
      (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 < r ^ 2 := Iff.rfl

@[simp]
theorem mem_multibrotExterior_iff (d n : ℕ) (r : ℝ) (c : ℂ) :
    c ∈ multibrotExterior d n r ↔
      r ^ 2 < (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 := Iff.rfl

/-- For $d \ge 1$ and $r \ne 0$, the origin $0$ lies strictly inside `multibrotInterior d n r`. -/
theorem zero_mem_multibrotInterior {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (0 : ℂ) ∈ multibrotInterior d n r := by
  simp [multibrotIter_zero hd n, sq_pos_of_ne_zero hr]

/-- Consequently, for $d \ge 1$ and $r \ne 0$, the origin $0$ never lies on the lemniscate
boundary `multibrotLemniscate d n r`. -/
theorem zero_notMem_multibrotLemniscate {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (0 : ℂ) ∉ multibrotLemniscate d n r := by
  simp only [mem_multibrotLemniscate_iff, multibrotIter_zero hd n, Complex.zero_re,
    Complex.zero_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Ne.symm (pow_ne_zero 2 hr)

private theorem re_sq_add_im_sq_mul_unit {ζ z : ℂ} (hζ : ζ.re ^ 2 + ζ.im ^ 2 = 1) :
    (ζ * z).re ^ 2 + (ζ * z).im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simp only [Complex.mul_re, Complex.mul_im]
  calc
    (ζ.re * z.re - ζ.im * z.im) ^ 2 + (ζ.re * z.im + ζ.im * z.re) ^ 2
        = (ζ.re ^ 2 + ζ.im ^ 2) * (z.re ^ 2 + z.im ^ 2) := by ring
    _ = 1 * (z.re ^ 2 + z.im ^ 2) := by rw [hζ]
    _ = z.re ^ 2 + z.im ^ 2 := one_mul _

private theorem re_sq_add_im_sq_eq_one_of_pow_eq_one {k : ℕ} (hk : k ≠ 0) {ζ : ℂ}
    (hζ : ζ ^ k = 1) : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ k = 1 := by rw [← norm_pow, hζ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hk).mp hpow
  have hnsq : ‖ζ‖ ^ 2 = 1 := by rw [hζ_norm, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hnsq
  calc
    ζ.re ^ 2 + ζ.im ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by ring
    _ = 1 := hnsq

/-- $|d - 1|$-fold discrete rotational invariance of the Multibrot lemniscate contour: if
$d \ge 2$ and $\zeta^{d - 1} = 1$, then $\zeta c \in \text{multibrotLemniscate } d\ n\ r$ if and
only if $c \in \text{multibrotLemniscate } d\ n\ r$. -/
theorem mem_multibrotLemniscate_mul_rootOfUnity {d : ℕ} (hd : 2 ≤ d) {ζ : ℂ}
    (hζ : ζ ^ (d - 1) = 1) (n : ℕ) (r : ℝ) (c : ℂ) :
    ζ * c ∈ multibrotLemniscate d n r ↔ c ∈ multibrotLemniscate d n r := by
  have hζ_unit := re_sq_add_im_sq_eq_one_of_pow_eq_one (by omega : d - 1 ≠ 0) hζ
  simp only [mem_multibrotLemniscate_iff, multibrotIter_mul_rootOfUnity hd hζ,
    re_sq_add_im_sq_mul_unit hζ_unit]

/-- $|d - 1|$-fold discrete rotational invariance of the Multibrot interior region. -/
theorem mem_multibrotInterior_mul_rootOfUnity {d : ℕ} (hd : 2 ≤ d) {ζ : ℂ}
    (hζ : ζ ^ (d - 1) = 1) (n : ℕ) (r : ℝ) (c : ℂ) :
    ζ * c ∈ multibrotInterior d n r ↔ c ∈ multibrotInterior d n r := by
  have hζ_unit := re_sq_add_im_sq_eq_one_of_pow_eq_one (by omega : d - 1 ≠ 0) hζ
  simp only [mem_multibrotInterior_iff, multibrotIter_mul_rootOfUnity hd hζ,
    re_sq_add_im_sq_mul_unit hζ_unit]

/-- One step of the damped Newton map $z \mapsto z - a\,p(z)/p'(z)$ for a complex polynomial $p$
and relaxation parameter $a \in \mathbb{C}$. -/
@[expose] noncomputable def newtonStep (p : Polynomial ℂ) (a z : ℂ) : ℂ :=
  z - a * (p.eval z / (Polynomial.derivative p).eval z)

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def (p : Polynomial ℂ) (a z : ℂ) :
    newtonStep p a z = z - a * (p.eval z / (Polynomial.derivative p).eval z) := rfl

/-- The $n$-step damped Newton iterate $z_n$ starting from $z_0 = z$. -/
@[expose] noncomputable def newtonIter (p : Polynomial ℂ) (a : ℂ) : ℕ → ℂ → ℂ
  | 0, z => z
  | n + 1, z => newtonStep p a (newtonIter p a n z)

@[simp]
theorem newtonIter_zero_step (p : Polynomial ℂ) (a z : ℂ) : newtonIter p a 0 z = z := rfl

@[simp]
theorem newtonIter_succ_step (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    newtonIter p a (n + 1) z = newtonStep p a (newtonIter p a n z) := rfl

/-- Equipotential Newton lemniscate contour $\mathrm{Re}(z_n)^2 + \mathrm{Im}(z_n)^2
= r^2$ used in Section 5 (`Fig. 4`) to construct exceptional Newton fractals. -/
@[expose] def newtonLemniscate (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) : Set ℂ :=
  {z : ℂ | (newtonIter p a n z).re ^ 2 + (newtonIter p a n z).im ^ 2 = r ^ 2}

@[simp]
theorem mem_newtonLemniscate_iff (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :
    z ∈ newtonLemniscate p a n r ↔
      (newtonIter p a n z).re ^ 2 + (newtonIter p a n z).im ^ 2 = r ^ 2 := Iff.rfl

end Papers.arxiv_2304_09188
