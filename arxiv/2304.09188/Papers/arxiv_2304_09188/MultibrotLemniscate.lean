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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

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
  `Papers.arxiv_2304_09188.IsNewtonStepDomain`, `Papers.arxiv_2304_09188.IsNewtonDomain`,
  `Papers.arxiv_2304_09188.newtonLemniscate`: damped complex Newton iteration, non-vanishing
  derivative domain guards $p'(z_k) \ne 0$, equipotential contour $|z_n|^2 = r^2$, and Fig. 4
  non-vacuity witnesses.

## Source correspondence

* `Main_Resub.tex` (`arXiv:2304.09188v1`):
  - Eq. (1) -> `multibrotIter`, `multibrotIter_zero_step`,
    `multibrotIter_succ_step`, `multibrotIter_one_step`, `multibrotIter_two_step`
  - Eq. (2) -> `multibrotLemniscate`, `mem_multibrotLemniscate_iff`,
    `multibrotInterior`, `mem_multibrotInterior_iff`, `multibrotExterior`,
    `mem_multibrotExterior_iff`, `multibrotLemniscate_of_complex`
  - Section 2, line 126 (`|d-1|`-fold rotational symmetry) ->
    `multibrotIter_mul_rootOfUnity`, `mem_multibrotLemniscate_mul_rootOfUnity`,
    `mem_multibrotInterior_mul_rootOfUnity`
  - Section 5, Eq. (11) & Fig. 4 -> `newtonStep`,
    `newtonIter`, `IsNewtonDomain`, `newtonLemniscate`, `exists_newtonLemniscate_fig4_a`,
    `exists_newtonLemniscate_fig4_b`

## Formalization Notes

* `multibrotIter` and `multibrotLemniscate` parameterize the finite truncation depth `n : ℕ`
  (matching the finite-step lemniscates in Figs. 1–8) and integer exponent `d : ℕ` ($d \ge 2$ for
  Multibrot sets and $|d - 1|$-fold rotational symmetry).
* `multibrotLemniscate` and `newtonLemniscate` take `r : ℝ` (matching the real parameter
  $d_{I,y} = r$ in Eq. (5) and all Hamiltonian models; `multibrotLemniscate_of_complex` records
  that $|F_n|^2 = |r|^2$ for $r \in \mathbb{C}$ agrees with `r := ‖r‖`).
* `newtonStep` uses Lean's totalized complex division; `IsNewtonStepDomain` and
  `IsNewtonDomain` explicitly guard $p'(z_k) \ne 0$ along the iteration, and
  `newtonLemniscate` conjoins `IsNewtonDomain p a n z`.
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

/-- Equivalent norm-squared form of `multibrotLemniscate` matching $|F_n(c, d)|^2 = |r|^2$ in
`Eq. (2)` for complex radius `r : ℂ`. -/
theorem multibrotLemniscate_of_complex (d n : ℕ) (r : ℂ) :
    {c : ℂ | (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 = ‖r‖ ^ 2} =
      multibrotLemniscate d n ‖r‖ := rfl

/-- Domain-regularity predicate for a single Newton step: $p'(z) \ne 0$, guarding against
totalized division by zero in `newtonStep`. -/
@[expose] def IsNewtonStepDomain (p : Polynomial ℂ) (z : ℂ) : Prop :=
  (Polynomial.derivative p).eval z ≠ 0

theorem isNewtonStepDomain_def (p : Polynomial ℂ) (z : ℂ) :
    IsNewtonStepDomain p z ↔ (Polynomial.derivative p).eval z ≠ 0 := Iff.rfl

/-- Clearing denominators in `newtonStep` whenever $p'(z) \ne 0$:
$p'(z)(z_{\mathrm{next}} - z) = -a\,p(z)$. -/
theorem derivative_mul_newtonStep_sub {p : Polynomial ℂ} {a z : ℂ}
    (hz : IsNewtonStepDomain p z) :
    (Polynomial.derivative p).eval z * (newtonStep p a z - z) = -(a * p.eval z) := by
  rw [newtonStep_def]
  have hne : (Polynomial.derivative p).eval z ≠ 0 := hz
  calc
    (Polynomial.derivative p).eval z * (z - a * (p.eval z / (Polynomial.derivative p).eval z) - z)
        = (Polynomial.derivative p).eval z *
            (-(a * (p.eval z / (Polynomial.derivative p).eval z))) := by ring
    _ = -(a * ((Polynomial.derivative p).eval z *
          (p.eval z / (Polynomial.derivative p).eval z))) := by ring
    _ = -(a * p.eval z) := by rw [mul_div_cancel₀ _ hne]

/-- Domain-regularity predicate for $n$ steps of the damped Newton iteration:
$p'(z_k) \ne 0$ for every $0 \le k < n$. -/
@[expose] def IsNewtonDomain (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (z : ℂ) : Prop :=
  ∀ k < n, (Polynomial.derivative p).eval (newtonIter p a k z) ≠ 0

theorem isNewtonDomain_def (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    IsNewtonDomain p a n z ↔
      ∀ k < n, (Polynomial.derivative p).eval (newtonIter p a k z) ≠ 0 := Iff.rfl

@[simp]
theorem isNewtonDomain_zero (p : Polynomial ℂ) (a z : ℂ) : IsNewtonDomain p a 0 z := by
  intro k hk; omega

theorem isNewtonDomain_succ_iff (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    IsNewtonDomain p a (n + 1) z ↔
      IsNewtonDomain p a n z ∧ IsNewtonStepDomain p (newtonIter p a n z) := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨hn, hstep⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact hn k hk'
    · exact hstep

theorem isNewtonDomain_mono {p : Polynomial ℂ} {a : ℂ} {m n : ℕ} (hmn : m ≤ n) {z : ℂ}
    (hz : IsNewtonDomain p a n z) : IsNewtonDomain p a m z :=
  fun k hk ↦ hz k (lt_of_lt_of_le hk hmn)

/-- Equipotential Newton lemniscate contour $\mathrm{Re}(z_n)^2 + \mathrm{Im}(z_n)^2
= r^2$ restricted to the regular domain `IsNewtonDomain p a n` (where $p'(z_k) \ne 0$ for all
$0 \le k < n$), used in Section 5 (`Fig. 4`) to construct exceptional Newton fractals. -/
@[expose] def newtonLemniscate (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) : Set ℂ :=
  {z : ℂ | IsNewtonDomain p a n z ∧
    (newtonIter p a n z).re ^ 2 + (newtonIter p a n z).im ^ 2 = r ^ 2}

theorem mem_newtonLemniscate_iff (p : Polynomial ℂ) (a : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :
    z ∈ newtonLemniscate p a n r ↔
      IsNewtonDomain p a n z ∧
        (newtonIter p a n z).re ^ 2 + (newtonIter p a n z).im ^ 2 = r ^ 2 := Iff.rfl

theorem isNewtonDomain_of_mem_newtonLemniscate {p : Polynomial ℂ} {a : ℂ} {n : ℕ} {r : ℝ}
    {z : ℂ} (hz : z ∈ newtonLemniscate p a n r) : IsNewtonDomain p a n z :=
  hz.1

/-- At $z = 1$, $p(z) = z^3 - 1$ is fixed by `newtonStep` for any $a \in \mathbb{C}$, with
$p'(1) = 3 \ne 0$. -/
theorem newtonIter_cubic_one (a : ℂ) (n : ℕ) :
    newtonIter (Polynomial.X ^ 3 - 1) a n 1 = 1 ∧
      IsNewtonDomain (Polynomial.X ^ 3 - 1) a n 1 := by
  have hp : (Polynomial.X ^ 3 - 1 : Polynomial ℂ).eval 1 = 0 := by simp
  have hdp : (Polynomial.derivative (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).eval 1 = 3 := by
    simp [Polynomial.derivative_sub]; norm_num
  have hfix : ∀ k, newtonIter (Polynomial.X ^ 3 - 1) a k 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [newtonIter_succ_step, ih, newtonStep_def, hp]
  refine ⟨hfix n, fun k _ ↦ ?_⟩
  rw [hfix k, hdp]
  norm_num

private noncomputable def fig4StepA (x : ℝ) : ℝ := x - (x ^ 3 - 1) / (3 * x ^ 2)

private noncomputable def fig4StepB (x : ℝ) : ℝ := x + (x ^ 3 - 1) / (6 * x ^ 2)

private noncomputable def fig4IterA : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => fig4StepA (fig4IterA n x)

private noncomputable def fig4IterB : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => fig4StepB (fig4IterB n x)

private theorem fig4StepA_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ fig4StepA x := by
  rw [fig4StepA, le_sub_iff_add_le]
  have hx0 : 0 < 3 * x ^ 2 := by positivity
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hx0]
  nlinarith [sq_nonneg (x - 1)]

private theorem fig4StepA_ge_two_thirds {x : ℝ} (hx : 1 ≤ x) : 2 / 3 * x ≤ fig4StepA x := by
  rw [fig4StepA, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  have hx0 : 0 < 3 * x ^ 2 := by positivity
  rw [div_le_iff₀ hx0]
  nlinarith [sq_nonneg x]

private theorem fig4IterA_bounds :
    ∀ (k : ℕ) {x : ℝ}, 1 ≤ x → 1 ≤ fig4IterA k x ∧ (2 / 3 : ℝ) ^ k * x ≤ fig4IterA k x
  | 0, x, hx => ⟨hx, by simp [fig4IterA]⟩
  | k + 1, x, hx => by
      have ih := fig4IterA_bounds k hx
      refine ⟨fig4StepA_ge_one ih.1, ?_⟩
      calc
        (2 / 3 : ℝ) ^ (k + 1) * x = (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * x) := by ring
        _ ≤ (2 / 3 : ℝ) * fig4IterA k x := by nlinarith
        _ ≤ fig4StepA (fig4IterA k x) := fig4StepA_ge_two_thirds ih.1

private theorem newtonIter_cubic_one_ofReal {x : ℝ} (hx : 1 ≤ x) :
    ∀ k : ℕ, newtonIter (Polynomial.X ^ 3 - 1) 1 k (x : ℂ) = ((fig4IterA k x : ℝ) : ℂ)
  | 0 => rfl
  | k + 1 => by
      rw [newtonIter_succ_step, newtonIter_cubic_one_ofReal hx k, fig4IterA, newtonStep_def,
        fig4StepA]
      have hdp : (Polynomial.derivative (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).eval
          ((fig4IterA k x : ℝ) : ℂ) = ((3 * fig4IterA k x ^ 2 : ℝ) : ℂ) := by
        simp [Polynomial.derivative_sub]; norm_num
      have hp : (Polynomial.X ^ 3 - 1 : Polynomial ℂ).eval ((fig4IterA k x : ℝ) : ℂ) =
          ((fig4IterA k x ^ 3 - 1 : ℝ) : ℂ) := by simp
      rw [hdp, hp, one_mul]
      push_cast
      rfl

private theorem continuousOn_fig4IterA (k : ℕ) : ContinuousOn (fig4IterA k) (Set.Ici (1 : ℝ)) := by
  induction k with
  | zero => exact continuous_id.continuousOn
  | succ k ih =>
      refine ih.sub ((ContinuousOn.sub (ih.pow 3) continuousOn_const).div
        (continuousOn_const.mul (ih.pow 2)) ?_)
      intro x hx
      have hx1 : 1 ≤ fig4IterA k x := (fig4IterA_bounds k hx).1
      positivity

private theorem fig4StepB_ge {x : ℝ} (hx : 1 ≤ x) : x ≤ fig4StepB x := by
  rw [fig4StepB, le_add_iff_nonneg_right]
  have hx0 : 0 ≤ x ^ 3 - 1 := by nlinarith [sq_nonneg x]
  positivity

private theorem fig4IterB_ge : ∀ (k : ℕ) {x : ℝ}, 1 ≤ x → x ≤ fig4IterB k x
  | 0, x, _ => le_rfl
  | k + 1, x, hx => by
      have ih := fig4IterB_ge k hx
      exact le_trans ih (fig4StepB_ge (le_trans hx ih))

private theorem newtonIter_cubic_negHalf_ofReal {x : ℝ} (hx : 1 ≤ x) :
    ∀ k : ℕ, newtonIter (Polynomial.X ^ 3 - 1) (-(1 / 2 : ℂ)) k (x : ℂ) =
      ((fig4IterB k x : ℝ) : ℂ)
  | 0 => rfl
  | k + 1 => by
      rw [newtonIter_succ_step, newtonIter_cubic_negHalf_ofReal hx k, fig4IterB, newtonStep_def,
        fig4StepB]
      have hdp : (Polynomial.derivative (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).eval
          ((fig4IterB k x : ℝ) : ℂ) = ((3 * fig4IterB k x ^ 2 : ℝ) : ℂ) := by
        simp [Polynomial.derivative_sub]; norm_num
      have hp : (Polynomial.X ^ 3 - 1 : Polynomial ℂ).eval ((fig4IterB k x : ℝ) : ℂ) =
          ((fig4IterB k x ^ 3 - 1 : ℝ) : ℂ) := by simp
      rw [hdp, hp]
      push_cast
      ring

private theorem continuousOn_fig4IterB (k : ℕ) : ContinuousOn (fig4IterB k) (Set.Ici (1 : ℝ)) := by
  induction k with
  | zero => exact continuous_id.continuousOn
  | succ k ih =>
      refine ih.add ((ContinuousOn.sub (ih.pow 3) continuousOn_const).div
        (continuousOn_const.mul (ih.pow 2)) ?_)
      intro x hx
      have hx1 : 1 ≤ fig4IterB k x := le_trans hx (fig4IterB_ge k hx)
      positivity

/-- Non-vacuity and domain-regularity witness for `Fig. 4(a)` ($p(z) = z^3 - 1$, $a = 1$,
$n = 5$, $r = 2$): there exists $z \in \mathbb{C}$ satisfying both `IsNewtonDomain`
($p'(z_k) \ne 0$ at every step) and membership in `newtonLemniscate`. -/
theorem exists_newtonLemniscate_fig4_a :
    ∃ z : ℂ, IsNewtonDomain (Polynomial.X ^ 3 - 1) 1 5 z ∧
      z ∈ newtonLemniscate (Polynomial.X ^ 3 - 1) 1 5 2 := by
  have h1 : fig4IterA 5 1 = 1 := by
    have hfix : ∀ k, fig4IterA k 1 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [fig4IterA, ih, fig4StepA]
    exact hfix 5
  have h20 : (2 : ℝ) ≤ fig4IterA 5 20 := by
    have hb := (fig4IterA_bounds 5 (by norm_num : (1 : ℝ) ≤ 20)).2
    linarith [show (2 : ℝ) ≤ (2 / 3 : ℝ) ^ 5 * 20 by norm_num]
  have hcont : ContinuousOn (fig4IterA 5) (Set.Icc 1 20) :=
    (continuousOn_fig4IterA 5).mono (fun _ hx ↦ hx.1)
  have hmem : (2 : ℝ) ∈ Set.Icc (fig4IterA 5 1) (fig4IterA 5 20) := by
    rw [h1]; exact ⟨by norm_num, h20⟩
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 20) hcont hmem with ⟨t, ht, hft⟩
  have hdom : IsNewtonDomain (Polynomial.X ^ 3 - 1) 1 5 (t : ℂ) := by
    intro k _
    rw [newtonIter_cubic_one_ofReal ht.1 k]
    have hdp : (Polynomial.derivative (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).eval
        ((fig4IterA k t : ℝ) : ℂ) = ((3 * fig4IterA k t ^ 2 : ℝ) : ℂ) := by
      simp [Polynomial.derivative_sub]; norm_num
    rw [hdp]
    have hk1 : 1 ≤ fig4IterA k t := (fig4IterA_bounds k ht.1).1
    exact_mod_cast (by positivity : (0 : ℝ) < 3 * fig4IterA k t ^ 2).ne'
  refine ⟨(t : ℂ), hdom, hdom, ?_⟩
  rw [newtonIter_cubic_one_ofReal ht.1 5, hft]
  norm_num

/-- Non-vacuity and domain-regularity witness for `Fig. 4(b)` ($p(z) = z^3 - 1$, $a = -1/2$,
$n = 5$, $r = 2$): there exists $z \in \mathbb{C}$ satisfying both `IsNewtonDomain`
($p'(z_k) \ne 0$ at every step) and membership in `newtonLemniscate`. -/
theorem exists_newtonLemniscate_fig4_b :
    ∃ z : ℂ, IsNewtonDomain (Polynomial.X ^ 3 - 1) (-(1 / 2 : ℂ)) 5 z ∧
      z ∈ newtonLemniscate (Polynomial.X ^ 3 - 1) (-(1 / 2 : ℂ)) 5 2 := by
  have h1 : fig4IterB 5 1 = 1 := by
    have hfix : ∀ k, fig4IterB k 1 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [fig4IterB, ih, fig4StepB]
    exact hfix 5
  have h3 : (2 : ℝ) ≤ fig4IterB 5 3 := by
    linarith [fig4IterB_ge 5 (by norm_num : (1 : ℝ) ≤ 3)]
  have hcont : ContinuousOn (fig4IterB 5) (Set.Icc 1 3) :=
    (continuousOn_fig4IterB 5).mono (fun _ hx ↦ hx.1)
  have hmem : (2 : ℝ) ∈ Set.Icc (fig4IterB 5 1) (fig4IterB 5 3) := by
    rw [h1]; exact ⟨by norm_num, h3⟩
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hcont hmem with ⟨t, ht, hft⟩
  have hdom : IsNewtonDomain (Polynomial.X ^ 3 - 1) (-(1 / 2 : ℂ)) 5 (t : ℂ) := by
    intro k _
    rw [newtonIter_cubic_negHalf_ofReal ht.1 k]
    have hdp : (Polynomial.derivative (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).eval
        ((fig4IterB k t : ℝ) : ℂ) = ((3 * fig4IterB k t ^ 2 : ℝ) : ℂ) := by
      simp [Polynomial.derivative_sub]; norm_num
    rw [hdp]
    have hk1 : 1 ≤ fig4IterB k t := le_trans ht.1 (fig4IterB_ge k ht.1)
    exact_mod_cast (by positivity : (0 : ℝ) < 3 * fig4IterB k t ^ 2).ne'
  refine ⟨(t : ℂ), hdom, hdom, ?_⟩
  rw [newtonIter_cubic_negHalf_ofReal ht.1 5, hft]
  norm_num

end Papers.arxiv_2304_09188
