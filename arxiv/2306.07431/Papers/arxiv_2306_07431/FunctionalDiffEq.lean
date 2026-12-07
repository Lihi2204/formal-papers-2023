module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v3), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.Derivatives
public import Papers.arxiv_2306_07431.SpecializationsAndInfProd
public import Papers.arxiv_2306_07431.Convergence
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Proportional Functional Difference and Delay Differential Equations (Section 3.3)

This module formalizes Section 3.3 (`main.tex` lines 545–573) of Ronald Orozco López, *Deformed
Newton's $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial
Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v3`), under standard Lean axioms.

## Main declarations

- `deformedBinomSeries_one_left_scale`, `deformedBinomPow_one_left_scale`: parameter reduction
  from $(u, v)$ to $(1, uv)$ (Remark 1, line 548).
- `deformedBinomSeries_one_left_zero`: initial value $(1 \oplus_{1,v} 0)_{s,t}^{(\alpha)} = 1$
  (line 558).
- `deformedBinomSeries_gpfde`: generalized proportional functional difference equation `eqn_gpfde`
  (Theorem 6(1), line 556).
- `deformedBinomSeries_ppfde`: proportional functional difference equation `eqn_ppfde` at
  $v = \varphi_{s,t}\varphi'_{s,t}$ (Theorem 6(2), line 560).
- `classicalBinomSeries`, `classicalBinomSeries_def`, `hasDerivAt_classicalBinomSeries`,
  `classicalBinomSeries_pfde`: classical deformed series $(1 \oplus_{1,v} x)^{(\alpha)}$ and the
  pantograph / proportional delay differential equation `eqn_pfde` (Theorem 6(3), line 564).
- `deformedBinomPow_ppfde_sol`, `deformedBinomSeries_ppfde_sol_q_analog`,
  `deformedInfProd_q_analog_ppfde`: infinite-product representations and solutions of `eqn_ppfde`
  (line 572) for integer $n \in \mathbb{N}$ and complex $\alpha \in \mathbb{C}$ in the $q$-analog
  regime $(s, t) = (1 + q, -q)$, $\lVert q \rVert < 1$.
- `deformedBinomSeries_gpfde_witness`, `deformedBinomSeries_ppfde_witness`,
  `classicalBinomSeries_pfde_witness`, `deformedBinomPow_ppfde_sol_witness`: joint non-vacuity
  witnesses discharging all summability, multipliability, and denominator hypotheses.
-/

namespace Papers.arxiv_2306_07431

open Filter Topology

public section

/-! ### Section 3.3: Parameter Reduction and Initial Value (Remark 1) -/

/-- Remark 1 (line 548): parameter reduction
$(1 \oplus_{u,v} x)_{s,t}^{(\alpha)} =
u^{\binom{\alpha}{2}} (1 \oplus_{1, uv} u^{-\alpha + 1} x)_{s,t}^{(\alpha)}$ for $u \ne 0$. -/
theorem deformedBinomSeries_one_left_scale (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (v x α : ℂ) :
    deformedBinomSeries s t u v 1 x α =
      u ^ chooseTwo α * deformedBinomSeries s t 1 (u * v) 1 (u ^ (-α + 1) * x) α := by
  simp only [deformedBinomSeries_def, Complex.one_cpow, mul_one, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have huv_k : (u * v) ^ chooseTwo (k : ℂ) = u ^ chooseTwo (k : ℂ) * v ^ chooseTwo (k : ℂ) := by
    rw [chooseTwo_natCast, Complex.cpow_natCast, mul_pow, ← Complex.cpow_natCast,
      ← Complex.cpow_natCast]
  have hu_k : (u ^ (-α + 1)) ^ k = u ^ ((-α + 1) * k) := by rw [← Complex.cpow_mul_nat]
  have hu_all : u ^ chooseTwo α * (u ^ chooseTwo (k : ℂ) * u ^ ((-α + 1) * k)) =
      u ^ chooseTwo (α - k) := by
    rw [← Complex.cpow_add _ _ hu, ← Complex.cpow_add _ _ hu]
    congr 1
    simp only [chooseTwo_def]
    ring
  rw [huv_k, mul_pow, hu_k]
  calc
    fibonomial s t α k * u ^ chooseTwo (α - ↑k) * v ^ chooseTwo ↑k * x ^ k =
      fibonomial s t α k * (u ^ chooseTwo α * (u ^ chooseTwo ↑k * u ^ ((-α + 1) * ↑k))) *
        v ^ chooseTwo ↑k * x ^ k := by rw [hu_all]
    _ = _ := by ring

/-- Polynomial version of Remark 1 (line 548) for $n \in \mathbb{N}$:
$(1 \oplus_{u,v} x)_{s,t}^{(n)} =
u^{\binom{n}{2}} (1 \oplus_{1, uv} u^{-n + 1} x)_{s,t}^{(n)}$ for $u \ne 0$. -/
theorem deformedBinomPow_one_left_scale (s t : ℂ) {u : ℂ} (hu : u ≠ 0) (v x : ℂ) (n : ℕ) :
    deformedBinomPow s t u v 1 x n =
      u ^ chooseTwo n * deformedBinomPow s t 1 (u * v) 1 (u ^ (-(n : ℂ) + 1) * x) n := by
  rw [← deformedBinomSeries_natCast, ← deformedBinomSeries_natCast]
  exact deformedBinomSeries_one_left_scale s t hu v x n

/-- Initial value $f(0) = 1$ for $f(x) = (1 \oplus_{1,v} x)_{s,t}^{(\alpha)}$ (line 558). -/
theorem deformedBinomSeries_one_left_zero (s t v α : ℂ) :
    deformedBinomSeries s t 1 v 1 0 α = 1 := by
  rw [deformedBinomSeries_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-! ### Section 3.3: Proportional Functional Difference Equations (Theorem 6) -/

/-- Theorem 6(1) (`eqn_gpfde`, line 556): $f(x) = (1 \oplus_{1,v} x)_{s,t}^{(\alpha)}$ satisfies
the generalized proportional functional difference equation
$(\mathbf{D}_{s,t} f)(\varphi_{s,t} x / v) + \varphi'_{s,t}{}^{\alpha - 1} x
(\mathbf{D}_{s,t} f)(x / \varphi'_{s,t}) = \{\alpha\}_{s,t} f(x)$. -/
theorem deformedBinomSeries_gpfde {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    {v : ℂ} (hv : v ≠ 0) (x α : ℂ) {R : ℝ}
    (hR_φ2v : ‖phi s t ^ 2 * x / v‖ < R)
    (hR_φ'v : ‖phi' s t * phi s t * x / v‖ < R)
    (hR_φφ' : ‖phi s t * x / phi' s t‖ < R)
    (hR_x : ‖x‖ < R)
    (hsum_R : Summable (fun k : ℕ => deformedBinomCoeff s t 1 v α k * (R : ℂ) ^ k))
    (hsum_φx : Summable (fun k : ℕ =>
      deformedBinomCoeff s t 1 v (α - 1) k * (phi s t * x) ^ k))
    (hsum_φ'2 : Summable (fun k : ℕ =>
      deformedBinomCoeff s t 1 v (α - 1) k * (v * x / phi' s t) ^ k)) :
    let f : ℂ → ℂ := fun z => deformedBinomSeries s t 1 v 1 z α
    stDeriv s t f (phi s t * x / v) +
      phi' s t ^ (α - 1) * x * stDeriv s t f (x / phi' s t) =
        genFib s t α * f x := by
  intro f
  have hφ' := phi'_ne_zero s ht
  have hsum_R' : Summable (fun k : ℕ =>
      fibonomial s t α k * (1 : ℂ) ^ chooseTwo (α - k) * v ^ chooseTwo k *
        (1 : ℂ) ^ (α - k) * (R : ℂ) ^ k) := by
    simpa [deformedBinomCoeff_def] using hsum_R
  have hd1 := stDeriv_deformedBinom_right hd hfk 1 v 1 (phi s t * x / v) α (R := R)
    (by simpa [sq, mul_assoc, mul_div_assoc] using hR_φ2v)
    (by simpa [mul_assoc, mul_div_assoc] using hR_φ'v) hsum_R'
  have hd2 := stDeriv_deformedBinom_right hd hfk 1 v 1 (x / phi' s t) α (R := R)
    (by simpa [mul_div_assoc] using hR_φφ')
    (by simpa [mul_div_cancel₀ _ hφ'] using hR_x) hsum_R'
  have hv1 : v * (phi s t * x / v) = phi s t * x := mul_div_cancel₀ _ hv
  have hv2 : phi' s t * (v * (x / phi' s t)) = v * x := by
    rw [mul_left_comm, mul_div_cancel₀ _ hφ']
  have harg1 : (1 : ℂ).arg + (1 : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp [Real.pi_pos, Real.pi_pos.le]
  have harg2 : (phi' s t).arg + (1 : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [Complex.arg_one, add_zero]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hhom := deformedBinomSeries_homog s t 1 v 1 (v * (x / phi' s t)) hφ'
    one_ne_zero harg2 (α - 1)
  rw [mul_one, hv2] at hhom
  have hsucc := deformedBinomSeries_succ₁ ht hd hfk one_ne_zero one_ne_zero harg1 harg2 (α - 1)
    (by
      have hrew : (fun k : ℕ =>
          fibonomial s t (α - 1) k * (1 : ℂ) ^ chooseTwo (α - 1 - k) * v ^ chooseTwo k *
            ((1 : ℂ) * 1) ^ (α - 1 - k) * (phi s t * x) ^ k) =
          fun k : ℕ => deformedBinomCoeff s t 1 v (α - 1) k * (phi s t * x) ^ k := by
        ext k
        simp [deformedBinomCoeff_def]
      rw [hrew]
      exact hsum_φx)
    (by
      have hrew : (fun k : ℕ =>
          fibonomial s t (α - 1) k * (1 : ℂ) ^ chooseTwo (α - 1 - k) * v ^ chooseTwo k *
            (phi' s t * 1) ^ (α - 1 - k) * (v * x) ^ k) =
          fun k : ℕ =>
            phi' s t ^ (α - 1) *
              (deformedBinomCoeff s t 1 v (α - 1) k * (v * x / phi' s t) ^ k) := by
        ext k
        simp only [deformedBinomCoeff_def, Complex.one_cpow, mul_one,
          Complex.cpow_sub _ _ hφ', Complex.cpow_natCast, div_pow]
        have hφ'k : phi' s t ^ k ≠ 0 := pow_ne_zero k hφ'
        field_simp [hφ'k]
      rw [hrew]
      exact hsum_φ'2.mul_left _)
  have hα : α - 1 + 1 = α := sub_add_cancel α 1
  rw [hα, mul_one, mul_one] at hsucc
  dsimp only [f]
  rw [hd1, hd2, hv1]
  calc
    genFib s t α * deformedBinomSeries s t 1 v 1 (phi s t * x) (α - 1) +
        phi' s t ^ (α - 1) * x *
          (genFib s t α * deformedBinomSeries s t 1 v 1 (v * (x / phi' s t)) (α - 1)) =
      genFib s t α *
        (1 * deformedBinomSeries s t 1 v 1 (phi s t * x) (α - 1) +
          x * (phi' s t ^ (α - 1) *
            deformedBinomSeries s t 1 v 1 (v * (x / phi' s t)) (α - 1))) := by ring
    _ = genFib s t α *
        (1 * deformedBinomSeries s t 1 v 1 (phi s t * x) (α - 1) +
          x * deformedBinomSeries s t 1 v (phi' s t) (v * x) (α - 1)) := by rw [hhom]
    _ = genFib s t α * deformedBinomSeries s t 1 v 1 x α := by rw [← hsucc]

/-- Theorem 6(2) (`eqn_ppfde`, line 560): when $v = \varphi_{s,t}\varphi'_{s,t}$ and
$1 + \varphi'_{s,t}{}^{\alpha - 1} x \ne 0$, $f(x) = (1 \oplus_{1,v} x)_{s,t}^{(\alpha)}$
satisfies
$(\mathbf{D}_{s,t} f)(x / \varphi'_{s,t}) =
\frac{\{\alpha\}_{s,t} f(x)}{1 + \varphi'_{s,t}{}^{\alpha - 1} x}$. -/
theorem deformedBinomSeries_ppfde {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (x α : ℂ) (hden : 1 + phi' s t ^ (α - 1) * x ≠ 0) {R : ℝ}
    (hR_φφ' : ‖phi s t * x / phi' s t‖ < R)
    (hR_x : ‖x‖ < R)
    (hsum_R : Summable (fun k : ℕ =>
      deformedBinomCoeff s t 1 (phi s t * phi' s t) α k * (R : ℂ) ^ k))
    (hsum_φx : Summable (fun k : ℕ =>
      deformedBinomCoeff s t 1 (phi s t * phi' s t) (α - 1) k * (phi s t * x) ^ k)) :
    let v : ℂ := phi s t * phi' s t
    let f : ℂ → ℂ := fun z => deformedBinomSeries s t 1 v 1 z α
    stDeriv s t f (x / phi' s t) =
      genFib s t α * f x / (1 + phi' s t ^ (α - 1) * x) := by
  intro v f
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hv : v ≠ 0 := mul_ne_zero hφ hφ'
  have harg_eq : phi s t * x / v = x / phi' s t := mul_div_mul_left x (phi' s t) hφ
  have hφ2v : phi s t ^ 2 * x / v = phi s t * x / phi' s t := by
    dsimp only [v]
    rw [sq]
    field_simp [hφ, hφ']
  have hφ'v : phi' s t * phi s t * x / v = x := by
    dsimp only [v]
    field_simp [hφ, hφ']
  have hvxφ' : v * x / phi' s t = phi s t * x := by
    dsimp only [v]
    field_simp [hφ']
  have hg := deformedBinomSeries_gpfde ht hd hfk hv x α
    (by simpa only [hφ2v] using hR_φφ') (by simpa only [hφ'v] using hR_x)
    hR_φφ' hR_x hsum_R hsum_φx (by simpa only [hvxφ'] using hsum_φx)
  dsimp only [f] at hg ⊢
  rw [harg_eq] at hg
  have hlin : (1 + phi' s t ^ (α - 1) * x) *
      stDeriv s t (fun z => deformedBinomSeries s t 1 v 1 z α) (x / phi' s t) =
      genFib s t α * deformedBinomSeries s t 1 v 1 x α := by linear_combination hg
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hlin)

/-- Term-by-term differentiability of `classicalBinomSeries 1 v · α` on any disk `Metric.ball 0 R`
on which the differentiated majorant series converges. -/
theorem hasDerivAt_classicalBinomSeries {v α : ℂ} {R : ℝ} (hR0 : 0 < R)
    (hR : Summable (fun k : ℕ =>
      ‖classicalBinomCoeff 1 v α (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (fun w => classicalBinomSeries 1 v w α)
      (∑' k : ℕ, classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k) z := by
  let g : ℕ → ℂ → ℂ := fun k w => classicalBinomCoeff 1 v α k * w ^ k
  let g' : ℕ → ℂ → ℂ := fun k w =>
    if k = 0 then 0 else classicalBinomCoeff 1 v α k * (k : ℂ) * w ^ (k - 1)
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ‖classicalBinomCoeff 1 v α k‖ * (k : ℝ) * R ^ (k - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using hR
  have hg : ∀ k y, y ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', pow_zero, mul_one, ↓reduceIte]
      exact hasDerivAt_const y _
    | succ m =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simpa [mul_assoc] using
        ((hasDerivAt_pow (m + 1) y).const_mul (classicalBinomCoeff 1 v α (m + 1)))
  have hg' : ∀ k y, y ∈ Metric.ball (0 : ℂ) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_pow,
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy.le m) (by positivity)
  have hg0 : Summable (fun k : ℕ => g k 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [g, hk0]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR0) hg0
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hsum_g' : Summable (fun k : ℕ => g' k z) :=
    Summable.of_norm_bounded hu fun k => hg' k z (by simpa [Metric.mem_ball] using hz)
  have hshift : (∑' k : ℕ, g' k z) =
      ∑' k : ℕ, classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g']
  simpa only [classicalBinomSeries_def, g, hshift] using hd

/-- Theorem 6(3) (`eqn_pfde`, line 564): for $f(x) = (1 \oplus_{1,v} x)^{(\alpha)}$ with
$v \ne 0$, $f$ solves the proportional delay differential equation
$f'(x/v) + x f'(x) = \alpha f(x)$ inside the disk of convergence. -/
theorem classicalBinomSeries_pfde {v x α : ℂ} (hv : v ≠ 0) {R : ℝ} (hR0 : 0 < R)
    (hR : Summable (fun k : ℕ =>
      ‖classicalBinomCoeff 1 v α (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k))
    (hx : ‖x‖ < R) (hxv : ‖x / v‖ < R) :
    let f : ℂ → ℂ := fun z => classicalBinomSeries 1 v z α
    deriv f (x / v) + x * deriv f x = α * f x := by
  intro f
  have hbound : ∀ {w : ℂ}, ‖w‖ < R → Summable (fun k : ℕ =>
      classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * w ^ k) := fun hw =>
    Summable.of_norm_bounded hR fun k => by
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le k) (by positivity)
  have hsum_xv := hbound hxv
  have hsum_x := hbound hx
  have hsum_x_shift : Summable (fun k : ℕ =>
      classicalBinomCoeff 1 v α k * (k : ℂ) * x ^ k) := by
    rw [← summable_nat_add_iff 1]
    have h1 := hsum_x.mul_left x
    have heq : (fun k : ℕ =>
          x * (classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * x ^ k)) =
        fun k : ℕ => classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * x ^ (k + 1) := by
      ext k
      rw [pow_succ]
      ring
    rwa [heq] at h1
  have hterm_xv : ∀ k : ℕ,
      classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * (x / v) ^ k =
        α * (classicalBinomCoeff 1 v (α - 1) k * x ^ k) := by
    intro k
    have hprod :
        ((∏ j ∈ Finset.range (k + 1), (α - j)) / ((k + 1).factorial : ℂ)) * ((k + 1 : ℕ) : ℂ) =
          α * ((∏ j ∈ Finset.range k, (α - 1 - j)) / (k.factorial : ℂ)) := by
      rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hsub : (∏ j ∈ Finset.range k, (α - ((j + 1 : ℕ) : ℂ))) =
          ∏ j ∈ Finset.range k, (α - 1 - j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hsub]
      simp only [Nat.cast_zero, sub_zero]
      field_simp [hk1, hkf]
    have hv_pow :
        v ^ chooseTwo ((k + 1 : ℕ) : ℂ) * (x / v) ^ k = v ^ chooseTwo (k : ℂ) * x ^ k := by
      rw [chooseTwo_natCast, chooseTwo_natCast, Complex.cpow_natCast, Complex.cpow_natCast,
        div_pow]
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hch, pow_add]
      field_simp [pow_ne_zero k hv]
    simp only [classicalBinomCoeff_def, Complex.one_cpow, mul_one]
    calc
      ((∏ j ∈ Finset.range (k + 1), (α - ↑j)) / ((k + 1).factorial : ℂ)) *
            v ^ chooseTwo ↑(k + 1) * ((k + 1 : ℕ) : ℂ) * (x / v) ^ k =
          (((∏ j ∈ Finset.range (k + 1), (α - ↑j)) / ((k + 1).factorial : ℂ)) *
            ((k + 1 : ℕ) : ℂ)) * (v ^ chooseTwo ↑(k + 1) * (x / v) ^ k) := by ring
      _ = (α * ((∏ j ∈ Finset.range k, (α - 1 - ↑j)) / (k.factorial : ℂ))) *
            (v ^ chooseTwo ↑k * x ^ k) := by rw [hprod, hv_pow]
      _ = _ := by ring
  have hterm_all : ∀ k : ℕ,
      α * (classicalBinomCoeff 1 v (α - 1) k * x ^ k) +
        classicalBinomCoeff 1 v α k * (k : ℂ) * x ^ k =
        α * (classicalBinomCoeff 1 v α k * x ^ k) := by
    intro k
    cases k with
    | zero => simp [classicalBinomCoeff_def]
    | succ m =>
      simp only [classicalBinomCoeff_def, Complex.one_cpow, mul_one]
      have hprod :
          α * ((∏ j ∈ Finset.range (m + 1), (α - 1 - j)) / ((m + 1).factorial : ℂ)) +
            ((∏ j ∈ Finset.range (m + 1), (α - j)) / ((m + 1).factorial : ℂ)) *
              ((m + 1 : ℕ) : ℂ) =
            α * ((∏ j ∈ Finset.range (m + 1), (α - j)) / ((m + 1).factorial : ℂ)) := by
        have h1 : α * ∏ j ∈ Finset.range (m + 1), (α - 1 - j) =
            (∏ j ∈ Finset.range (m + 1), (α - j)) * (α - ((m + 1 : ℕ) : ℂ)) := by
          have hsucc1 := Finset.prod_range_succ (fun j : ℕ => α - (j : ℂ)) (m + 1)
          have hsucc2 := Finset.prod_range_succ' (fun j : ℕ => α - (j : ℂ)) (m + 1)
          have hsub : (∏ j ∈ Finset.range (m + 1), (α - ((j + 1 : ℕ) : ℂ))) =
              ∏ j ∈ Finset.range (m + 1), (α - 1 - j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            push_cast
            ring
          rw [hsub] at hsucc2
          simp only [Nat.cast_zero, sub_zero] at hsucc2
          calc
            α * ∏ j ∈ Finset.range (m + 1), (α - 1 - ↑j) =
                (∏ j ∈ Finset.range (m + 1), (α - 1 - ↑j)) * α := mul_comm _ _
            _ = ∏ k ∈ Finset.range (m + 1 + 1), (α - ↑k) := hsucc2.symm
            _ = (∏ j ∈ Finset.range (m + 1), (α - ↑j)) * (α - ↑(m + 1)) := hsucc1
        have hfac : ((m + 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
        field_simp [hfac]
        linear_combination h1
      calc
        α * (((∏ j ∈ Finset.range (m + 1), (α - 1 - ↑j)) / ((m + 1).factorial : ℂ)) *
              v ^ chooseTwo ↑(m + 1) * x ^ (m + 1)) +
            ((∏ j ∈ Finset.range (m + 1), (α - ↑j)) / ((m + 1).factorial : ℂ)) *
              v ^ chooseTwo ↑(m + 1) * ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) =
          (α * ((∏ j ∈ Finset.range (m + 1), (α - 1 - ↑j)) / ((m + 1).factorial : ℂ)) +
            ((∏ j ∈ Finset.range (m + 1), (α - ↑j)) / ((m + 1).factorial : ℂ)) *
              ((m + 1 : ℕ) : ℂ)) * (v ^ chooseTwo ↑(m + 1) * x ^ (m + 1)) := by ring
        _ = (α * ((∏ j ∈ Finset.range (m + 1), (α - ↑j)) / ((m + 1).factorial : ℂ))) *
              (v ^ chooseTwo ↑(m + 1) * x ^ (m + 1)) := by rw [hprod]
        _ = _ := by ring
  have hsum_xv' : Summable (fun k : ℕ => α * (classicalBinomCoeff 1 v (α - 1) k * x ^ k)) := by
    simpa only [hterm_xv] using hsum_xv
  have hx_tsum :
      x * (∑' k : ℕ, classicalBinomCoeff 1 v α (k + 1) * ((k + 1 : ℕ) : ℂ) * x ^ k) =
        ∑' k : ℕ, classicalBinomCoeff 1 v α k * (k : ℂ) * x ^ k := by
    rw [← tsum_mul_left, hsum_x_shift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    rw [pow_succ]
    ring
  dsimp only [f]
  rw [(hasDerivAt_classicalBinomSeries hR0 hR hxv).deriv,
    (hasDerivAt_classicalBinomSeries hR0 hR hx).deriv,
    classicalBinomSeries_def, hx_tsum]
  conv_rhs => rw [← tsum_mul_left]
  simp_rw [hterm_xv]
  rw [← hsum_xv'.tsum_add hsum_x_shift]
  exact tsum_congr hterm_all

/-! ### Section 3.3: Infinite-Product Solutions of `eqn_ppfde` (Line 572) -/

/-- Infinite-product solution of `eqn_ppfde` (line 572) for integer exponent $n \in \mathbb{N}$:
$(1 \oplus_{1, -t} x)_{s,t}^{(n)} =
\varphi_{s,t}^{-\binom{n}{2}}
\frac{(1 \oplus_{\varphi, \varphi'} \varphi_{s,t}^{n - 1} x)_{s,t}^{(\infty)}}
{(\varphi_{s,t}^n \oplus_{\varphi, \varphi'} (-t)^n \varphi_{s,t}^{-1} x)_{s,t}^{(\infty)}}$
under multipliability and nonvanishing of the denominator. -/
theorem deformedBinomPow_ppfde_sol {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (x : ℂ) (n : ℕ)
    (hmult : Multipliable (fun k : ℕ =>
      phi s t ^ k * (phi s t ^ n) +
        phi' s t ^ k * ((-t) ^ n * phi s t ^ (-1 : ℂ) * x)))
    (hden : deformedInfProd s t (phi s t ^ n) ((-t) ^ n * phi s t ^ (-1 : ℂ) * x) ≠ 0) :
    deformedBinomPow s t 1 (-t) 1 x n =
      phi s t ^ (-chooseTwo n) *
        (deformedInfProd s t 1 (phi s t ^ ((n : ℂ) - 1) * x) /
          deformedInfProd s t (phi s t ^ n) ((-t) ^ n * phi s t ^ (-1 : ℂ) * x)) := by
  have hφ := phi_ne_zero s ht
  have hscale := deformedBinomPow_one_left_scale s t hφ (phi' s t) (phi s t ^ ((n : ℂ) - 1) * x) n
  have hφ_cancel : phi s t ^ (-(n : ℂ) + 1) * (phi s t ^ ((n : ℂ) - 1) * x) = x := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ hφ, show (-(n : ℂ) + 1) + ((n : ℂ) - 1) = 0 by ring,
      Complex.cpow_zero, one_mul]
  rw [phi_mul_phi' s t, hφ_cancel] at hscale
  have hφ_neg : phi s t ^ (-chooseTwo n) * phi s t ^ chooseTwo n = 1 := by
    rw [← Complex.cpow_add _ _ hφ, neg_add_cancel, Complex.cpow_zero]
  have harg1 : (1 : ℂ) * phi s t ^ n = phi s t ^ n := one_mul _
  have harg2 : (phi s t ^ ((n : ℂ) - 1) * x) * phi' s t ^ n =
      (-t) ^ n * phi s t ^ (-1 : ℂ) * x := by
    have hsplit : phi s t ^ ((n : ℂ) - 1) = phi s t ^ n * phi s t ^ (-1 : ℂ) := by
      rw [show (n : ℂ) - 1 = (n : ℂ) + (-1 : ℂ) by ring, Complex.cpow_add _ _ hφ,
        Complex.cpow_natCast]
    rw [hsplit]
    calc
      (phi s t ^ n * phi s t ^ (-1 : ℂ) * x) * phi' s t ^ n =
        (phi s t * phi' s t) ^ n * phi s t ^ (-1 : ℂ) * x := by rw [mul_pow]; ring
      _ = (-t) ^ n * phi s t ^ (-1 : ℂ) * x := by rw [phi_mul_phi' s t]
  have hinf := deformedBinomPow_phi_eq_div_infProd ht hd hfk 1 (phi s t ^ ((n : ℂ) - 1) * x) n
    (by simpa only [harg1, harg2] using hmult) (by simpa only [harg1, harg2] using hden)
  rw [harg1, harg2] at hinf
  calc
    deformedBinomPow s t 1 (-t) 1 x n =
      phi s t ^ (-chooseTwo n) * (phi s t ^ chooseTwo n * deformedBinomPow s t 1 (-t) 1 x n) := by
      rw [← mul_assoc, hφ_neg, one_mul]
    _ = _ := by rw [← hscale, hinf]

/-- Complex-exponent $q$-analog version of the infinite-product solution of `eqn_ppfde`
(line 572) at $(s, t) = (1 + q, -q)$ with $\lVert q \rVert < 1$ and $\lVert q^\alpha x \rVert < 1$
(where $\varphi = 1$, $\varphi' = q$, and $-t = q$). -/
theorem deformedBinomSeries_ppfde_sol_q_analog {q x : ℂ} (hq : ‖q‖ < 1) (α : ℂ)
    (hx : ‖q ^ α * x‖ < 1) :
    deformedBinomSeries (1 + q) (-q) 1 q 1 x α =
      phi (1 + q) (-q) ^ (-chooseTwo α) *
        (deformedInfProd (1 + q) (-q) 1 (phi (1 + q) (-q) ^ (α - 1) * x) /
          deformedInfProd (1 + q) (-q) (phi (1 + q) (-q) ^ α)
            (q ^ α * phi (1 + q) (-q) ^ (-1 : ℂ) * x)) := by
  have hφ := phi_one_add_q hq
  rw [hφ, Complex.one_cpow, Complex.one_cpow, Complex.one_cpow, Complex.one_cpow,
    one_mul, one_mul, mul_one]
  exact deformedBinomSeries_q_analog_eq_div_infProd hq α hx

/-- Direct verification that the line 572 infinite-product quotient solves `eqn_ppfde` for
complex exponent $\alpha \in \mathbb{C}$ in the $q$-analog regime $(s, t) = (1 + q, -q)$ with
$q \ne 0$, $\lVert q \rVert < 1$, $\lVert q^{\alpha - 1} x \rVert < 1$, and
$1 + q^{\alpha - 1} x \ne 0$. -/
theorem deformedInfProd_q_analog_ppfde {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (x α : ℂ) (hx1 : ‖q ^ (α - 1) * x‖ < 1)
    (hden : 1 + q ^ (α - 1) * x ≠ 0) :
    let g : ℂ → ℂ := fun z =>
      phi (1 + q) (-q) ^ (-chooseTwo α) *
        (deformedInfProd (1 + q) (-q) 1 (phi (1 + q) (-q) ^ (α - 1) * z) /
          deformedInfProd (1 + q) (-q) (phi (1 + q) (-q) ^ α)
            (q ^ α * phi (1 + q) (-q) ^ (-1 : ℂ) * z))
    stDeriv (1 + q) (-q) g (x / phi' (1 + q) (-q)) =
      genFib (1 + q) (-q) α * g x / (1 + phi' (1 + q) (-q) ^ (α - 1) * x) := by
  intro g
  have ht : (-q : ℂ) ≠ 0 := neg_ne_zero.mpr hq0
  have hq1 : q ≠ 1 := fun h => by subst h; norm_num at hq
  have hd : (1 + q) ^ 2 + 4 * (-q) ≠ 0 := by
    rw [show (1 + q) ^ 2 + 4 * (-q) = (1 - q) ^ 2 by ring]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hq1.symm)
  have hφ := phi_one_add_q hq
  have hφ' := phi'_one_add_q hq
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib (1 + q) (-q) k ≠ 0 := fun k hk => by
    rw [genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast]
    refine div_ne_zero (sub_ne_zero.mpr fun h1 => ?_) (sub_ne_zero.mpr hq1.symm)
    have hnorm : ‖q ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [← h1, norm_one] at hnorm
    linarith
  have hq_pow : q ^ α = q ^ (α - 1) * q := by
    have h1 := Complex.cpow_add (α - 1) 1 hq0
    rw [sub_add_cancel, Complex.cpow_one] at h1
    exact h1
  have hq_div : q ^ α * (x / q) = q ^ (α - 1) * x := by
    rw [hq_pow]
    field_simp [hq0]
  have hx_q : ‖q ^ α * (x / q)‖ < 1 := by rwa [hq_div]
  have hx_α : ‖q ^ α * x‖ < 1 := by
    rw [hq_pow, show q ^ (α - 1) * q * x = q * (q ^ (α - 1) * x) by ring, norm_mul]
    have hle : ‖q‖ * ‖q ^ (α - 1) * x‖ ≤ 1 * ‖q ^ (α - 1) * x‖ :=
      mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)
    linarith
  have hsum_fn : ∀ {β z : ℂ}, ‖q ^ β * z‖ < 1 →
      Summable (fun k : ℕ =>
        deformedBinomCoeff (1 + q) (-q) 1 (phi (1 + q) (-q) * phi' (1 + q) (-q)) β k *
          z ^ k) := fun {β z} hz => by
    have hqβ : 0 < ‖q ^ β‖ := norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
    have hrad : ‖z‖ < ‖phi (1 + q) (-q)‖ * ‖(1 : ℂ) ^ (β - 1)‖ / ‖phi' (1 + q) (-q) ^ β‖ := by
      rw [hφ, hφ', Complex.one_cpow, norm_one, mul_one, lt_div_iff₀ hqβ, mul_comm, ← norm_mul]
      exact hz
    exact deformedBinom_summable_of_mul_eq_lt_one ht hd one_ne_zero hfk
      (by rw [hφ, hφ', div_one]; exact hq)
      (by rw [hφ, hφ', one_mul, one_mul, norm_neg]) β z hrad
  have hqα_pos : 0 < ‖q ^ α‖ := norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
  have hrad_xq : ‖x / q‖ < 1 / ‖q ^ α‖ := by
    rw [lt_div_iff₀ hqα_pos, mul_comm, ← norm_mul]; exact hx_q
  have hrad_x : ‖x‖ < 1 / ‖q ^ α‖ := by
    rw [lt_div_iff₀ hqα_pos, mul_comm, ← norm_mul]; exact hx_α
  set R : ℝ := (max ‖x / q‖ ‖x‖ + 1 / ‖q ^ α‖) / 2
  have hmax_lt : max ‖x / q‖ ‖x‖ < 1 / ‖q ^ α‖ := max_lt hrad_xq hrad_x
  have hR_xq : ‖x / q‖ < R := by
    dsimp only [R]; linarith [le_max_left ‖x / q‖ ‖x‖]
  have hR_x : ‖x‖ < R := by
    dsimp only [R]; linarith [le_max_right ‖x / q‖ ‖x‖]
  have hR_lt : R < 1 / ‖q ^ α‖ := by dsimp only [R]; linarith
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hR_x.le
  have hqR : ‖q ^ α * (R : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0, mul_comm, ← lt_div_iff₀ hqα_pos]
    exact hR_lt
  have hpp := deformedBinomSeries_ppfde ht hd hfk x α (by simpa [hφ'] using hden) (R := R)
    (by simpa [hφ, hφ', one_mul] using hR_xq) hR_x (hsum_fn hqR)
    (hsum_fn (by simpa [hφ, one_mul] using hx1))
  have hg_eq : ∀ {z : ℂ}, ‖q ^ α * z‖ < 1 →
      g z = deformedBinomSeries (1 + q) (-q) 1 q 1 z α := fun hz =>
    (deformedBinomSeries_ppfde_sol_q_analog hq α hz).symm
  have hst : stDeriv (1 + q) (-q) g (x / phi' (1 + q) (-q)) =
      stDeriv (1 + q) (-q) (fun z => deformedBinomSeries (1 + q) (-q) 1 q 1 z α)
        (x / phi' (1 + q) (-q)) := by
    by_cases hx0 : x = 0
    · subst hx0
      have hev : g =ᶠ[nhds 0] fun z => deformedBinomSeries (1 + q) (-q) 1 q 1 z α := by
        refine Filter.eventually_of_mem
          (Metric.ball_mem_nhds 0 (one_div_pos.mpr hqα_pos)) fun z hz => ?_
        rw [Metric.mem_ball, dist_zero_right] at hz
        refine hg_eq ?_
        rw [norm_mul, mul_comm, ← lt_div_iff₀ hqα_pos]
        exact hz
      rw [zero_div, stDeriv_at_zero hd, stDeriv_at_zero hd, hev.deriv_eq]
    · have hxq_ne : x / phi' (1 + q) (-q) ≠ 0 := by rw [hφ']; exact div_ne_zero hx0 hq0
      have harg_φ : phi (1 + q) (-q) * (x / phi' (1 + q) (-q)) = x / q := by
        rw [hφ, hφ', one_mul]
      have harg_φ' : phi' (1 + q) (-q) * (x / phi' (1 + q) (-q)) = x := by
        rw [hφ', mul_div_cancel₀ _ hq0]
      rw [stDeriv_of_disc_ne_zero hd _ hxq_ne, stDeriv_of_disc_ne_zero hd _ hxq_ne,
        harg_φ, harg_φ', hg_eq hx_q, hg_eq hx_α]
  rw [hst, hg_eq hx_α]
  simpa [hφ, hφ', one_mul] using hpp

/-! ### Joint Non-Vacuity Witnesses -/

private lemma phi_three_neg_two : phi 3 (-2) = 2 := by
  have hdisc : ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  simp only [phi_def, hdisc]
  norm_num

private lemma phi'_three_neg_two : phi' 3 (-2) = 1 := by
  have hdisc : ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 := by
    rw [show (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 by norm_num, Complex.one_cpow]
  simp only [phi'_def, hdisc]
  norm_num

private lemma genFib_three_neg_two_nat_ne_zero :
    ∀ k : ℕ, 1 ≤ k → genFib 3 (-2) k ≠ 0 := fun k hk => by
  rw [genFib_def, phi_three_neg_two, phi'_three_neg_two, Complex.cpow_natCast,
    Complex.cpow_natCast, one_pow, show (2 : ℂ) - 1 = 1 by norm_num, div_one]
  intro h0
  have hnorm := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_pow, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm
  linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : k ≠ 0)]

private lemma classicalBinom_diff_majorant_summable {v : ℂ} (hv : ‖v‖ < 1) (α : ℂ)
    {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℕ =>
      ‖classicalBinomCoeff 1 v α (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k) := by
  let a : ℕ → ℝ := fun k => ‖classicalBinomCoeff 1 v α (k + 1)‖ * ((k + 1 : ℕ) : ℝ) * R ^ k
  have hlim : Tendsto (fun k : ℕ => (‖α‖ + 1) * R * ‖v‖ ^ (k + 1)) atTop (nhds 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg v) hv
    simpa [pow_succ] using (hg.mul_const ‖v‖).const_mul ((‖α‖ + 1) * R)
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [(tendsto_order.mp hlim).2 (1 / 2) (by norm_num)] with k hk
  have ha_nn : 0 ≤ a k := by dsimp only [a]; positivity
  have ha1_nn : 0 ≤ a (k + 1) := by dsimp only [a]; positivity
  rw [Real.norm_of_nonneg ha1_nn, Real.norm_of_nonneg ha_nn]
  have hcoeff := norm_classicalBinomCoeff_succ (v := v) one_ne_zero α (k + 1)
  rw [one_mul, Complex.one_cpow, norm_one, div_one] at hcoeff
  have hk2_eq : ‖(((k + 1 + 1 : ℕ) : ℂ))‖ = ((k + 2 : ℕ) : ℝ) := by
    rw [Complex.norm_natCast]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hα_le : ‖α - ((k + 1 : ℕ) : ℂ)‖ / ((k + 1 : ℕ) : ℝ) ≤ ‖α‖ + 1 := by
    rw [div_le_iff₀ hk1_pos]
    have htri := norm_sub_le α ((k + 1 : ℕ) : ℂ)
    rw [Complex.norm_natCast] at htri
    have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith [norm_nonneg α]
  have hstep : a (k + 1) = a k * ((‖α - ((k + 1 : ℕ) : ℂ)‖ / ((k + 1 : ℕ) : ℝ)) *
      R * ‖v‖ ^ (k + 1)) := by
    dsimp only [a]
    rw [hcoeff, hk2_eq, pow_succ R k]
    push_cast
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk1_ne, hk2_ne]
    ring
  have hratio_le : (‖α - ((k + 1 : ℕ) : ℂ)‖ / ((k + 1 : ℕ) : ℝ)) * R * ‖v‖ ^ (k + 1) ≤ 1 / 2 := by
    calc
      (‖α - ((k + 1 : ℕ) : ℂ)‖ / ((k + 1 : ℕ) : ℝ)) * R * ‖v‖ ^ (k + 1) ≤
          (‖α‖ + 1) * R * ‖v‖ ^ (k + 1) := by gcongr
      _ ≤ 1 / 2 := hk.le
  calc
    a (k + 1) = a k * ((‖α - ((k + 1 : ℕ) : ℂ)‖ / ((k + 1 : ℕ) : ℝ)) * R * ‖v‖ ^ (k + 1)) :=
      hstep
    _ ≤ a k * (1 / 2) := mul_le_mul_of_nonneg_left hratio_le ha_nn
    _ = (1 / 2) * a k := mul_comm _ _

/-- Joint non-vacuity witness for `deformedBinomSeries_gpfde` at
$(s, t, v, x, \alpha) = (3, -2, 1, 1, 1/2)$, where $\lvert uv \rvert = 1 < 2 = \lvert t \rvert$,
discharging all `Summable` hypotheses at $R = 5$ via `deformedBinom_summable_of_mul_lt`. -/
theorem deformedBinomSeries_gpfde_witness :
    let f : ℂ → ℂ := fun z => deformedBinomSeries 3 (-2) 1 1 1 z ((1 : ℂ) / 2)
    stDeriv 3 (-2) f (phi 3 (-2) * 1 / 1) +
      phi' 3 (-2) ^ ((1 : ℂ) / 2 - 1) * 1 * stDeriv 3 (-2) f (1 / phi' 3 (-2)) =
        genFib 3 (-2) ((1 : ℂ) / 2) * f 1 := by
  have hd : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 := by norm_num
  have hq : ‖phi' 3 (-2) / phi 3 (-2)‖ ≠ 1 := by
    rw [phi_three_neg_two, phi'_three_neg_two]
    norm_num
  have hs : ∀ β w : ℂ, Summable (fun k : ℕ => deformedBinomCoeff 3 (-2) 1 1 β k * w ^ k) :=
    fun β w => deformedBinom_summable_of_mul_lt (by norm_num) hd one_ne_zero
      genFib_three_neg_two_nat_ne_zero hq (by norm_num) β w
  exact deformedBinomSeries_gpfde (by norm_num) hd genFib_three_neg_two_nat_ne_zero
    one_ne_zero 1 ((1 : ℂ) / 2) (R := 5)
    (by rw [phi_three_neg_two]; norm_num)
    (by rw [phi_three_neg_two, phi'_three_neg_two]; norm_num)
    (by rw [phi_three_neg_two, phi'_three_neg_two]; norm_num)
    (by norm_num) (hs _ _) (hs _ _) (hs _ _)

/-- Joint non-vacuity witness for `deformedBinomSeries_ppfde` at
$(s, t, x, \alpha) = (3, -2, 1/4, 1/2)$, where $v = \varphi\varphi' = 2$,
$\lvert 1 \cdot 2 \rvert = \lvert -2 \rvert$, $\lvert q \rvert = 1/2 < 1$, and radius $2$,
discharging the `Summable` hypotheses at $R = 1$ via `deformedBinom_summable_of_mul_eq_lt_one`. -/
theorem deformedBinomSeries_ppfde_witness :
    let v : ℂ := phi 3 (-2) * phi' 3 (-2)
    let f : ℂ → ℂ := fun z => deformedBinomSeries 3 (-2) 1 v 1 z ((1 : ℂ) / 2)
    1 + phi' 3 (-2) ^ ((1 : ℂ) / 2 - 1) * (1 / 4) ≠ 0 ∧
      stDeriv 3 (-2) f ((1 / 4) / phi' 3 (-2)) =
        genFib 3 (-2) ((1 : ℂ) / 2) * f (1 / 4) /
          (1 + phi' 3 (-2) ^ ((1 : ℂ) / 2 - 1) * (1 / 4)) := by
  have hd : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 := by norm_num
  have hden : 1 + phi' 3 (-2) ^ ((1 : ℂ) / 2 - 1) * (1 / 4) ≠ 0 := by
    rw [phi'_three_neg_two, Complex.one_cpow]
    norm_num
  have hs : ∀ β w : ℂ, ‖w‖ < 2 →
      Summable (fun k : ℕ =>
        deformedBinomCoeff 3 (-2) 1 (phi 3 (-2) * phi' 3 (-2)) β k * w ^ k) :=
    fun β w hw => by
      have hrad : ‖w‖ < ‖phi 3 (-2)‖ * ‖(1 : ℂ) ^ (β - 1)‖ / ‖phi' 3 (-2) ^ β‖ := by
        rw [phi_three_neg_two, phi'_three_neg_two, Complex.one_cpow, Complex.one_cpow]
        simpa using hw
      exact deformedBinom_summable_of_mul_eq_lt_one (by norm_num) hd one_ne_zero
        genFib_three_neg_two_nat_ne_zero
        (by rw [phi_three_neg_two, phi'_three_neg_two]; norm_num)
        (by rw [phi_three_neg_two, phi'_three_neg_two]; norm_num)
        β w hrad
  refine ⟨hden, deformedBinomSeries_ppfde (by norm_num) hd genFib_three_neg_two_nat_ne_zero
    (1 / 4) ((1 : ℂ) / 2) hden (R := 1)
    (by rw [phi_three_neg_two, phi'_three_neg_two]; norm_num) (by norm_num) ?_ ?_⟩
  · exact hs _ _ (by norm_num)
  · exact hs _ _ (by rw [phi_three_neg_two]; norm_num)

/-- Joint non-vacuity witness for `classicalBinomSeries_pfde` at
$(v, x, \alpha) = (1/2, 1, 1/2)$, discharging the differentiated majorant `Summable` hypothesis at
$R = 3$ (so $\lVert x \rVert = 1 < 3$ and $\lVert x / v \rVert = 2 < 3$). -/
theorem classicalBinomSeries_pfde_witness :
    let f : ℂ → ℂ := fun z => classicalBinomSeries 1 (1 / 2) z ((1 : ℂ) / 2)
    deriv f (1 / (1 / 2)) + 1 * deriv f 1 = ((1 : ℂ) / 2) * f 1 := by
  have hR : Summable (fun k : ℕ =>
      ‖classicalBinomCoeff 1 (1 / 2 : ℂ) ((1 : ℂ) / 2) (k + 1)‖ *
        ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k) :=
    classicalBinom_diff_majorant_summable (v := (1 / 2 : ℂ)) (by norm_num) ((1 : ℂ) / 2)
      (by norm_num)
  exact classicalBinomSeries_pfde (v := (1 / 2 : ℂ)) (x := (1 : ℂ)) (α := (1 / 2 : ℂ))
    (by norm_num) (by norm_num : (0 : ℝ) < 3) hR (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for `deformedBinomPow_ppfde_sol` at
$(s, t, x, n) = (3/2, -1/2, 1/4, 2)$ (where $s = 1 + q$, $t = -q$ at $q = 1/2$, so
$\varphi = 1$ and $\varphi' = 1/2$): establishes multipliability, nonvanishing of the denominator
infinite product, the quotient identity, and the concrete value $45/32$. -/
theorem deformedBinomPow_ppfde_sol_witness :
    Multipliable (fun k : ℕ =>
      phi (3 / 2) (-1 / 2) ^ k * (phi (3 / 2) (-1 / 2) ^ 2) +
        phi' (3 / 2) (-1 / 2) ^ k *
          ((-(-1 / 2 : ℂ)) ^ 2 * phi (3 / 2) (-1 / 2) ^ (-1 : ℂ) * (1 / 4))) ∧
    deformedInfProd (3 / 2) (-1 / 2) (phi (3 / 2) (-1 / 2) ^ 2)
      ((-(-1 / 2 : ℂ)) ^ 2 * phi (3 / 2) (-1 / 2) ^ (-1 : ℂ) * (1 / 4)) ≠ 0 ∧
    deformedBinomPow (3 / 2) (-1 / 2) 1 (-(-1 / 2)) 1 (1 / 4) 2 =
      phi (3 / 2) (-1 / 2) ^ (-chooseTwo 2) *
        (deformedInfProd (3 / 2) (-1 / 2) 1
            (phi (3 / 2) (-1 / 2) ^ ((2 : ℂ) - 1) * (1 / 4)) /
          deformedInfProd (3 / 2) (-1 / 2) (phi (3 / 2) (-1 / 2) ^ 2)
            ((-(-1 / 2 : ℂ)) ^ 2 * phi (3 / 2) (-1 / 2) ^ (-1 : ℂ) * (1 / 4))) ∧
    deformedBinomPow (3 / 2) (-1 / 2) 1 (-(-1 / 2)) 1 (1 / 4) 2 = 45 / 32 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hs : (3 / 2 : ℂ) = 1 + 1 / 2 := by norm_num
  have ht' : (-1 / 2 : ℂ) = -(1 / 2) := by norm_num
  have hφ : phi (3 / 2) (-1 / 2) = 1 := by rw [hs, ht', phi_one_add_q hq]
  have hφ' : phi' (3 / 2) (-1 / 2) = 1 / 2 := by rw [hs, ht', phi'_one_add_q hq]
  have hmult : Multipliable (fun k : ℕ =>
      phi (3 / 2) (-1 / 2) ^ k * (phi (3 / 2) (-1 / 2) ^ 2) +
        phi' (3 / 2) (-1 / 2) ^ k *
          ((-(-1 / 2 : ℂ)) ^ 2 * phi (3 / 2) (-1 / 2) ^ (-1 : ℂ) * (1 / 4))) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-(1 / 8 : ℂ))).congr fun k => by
      rw [hφ, hφ', Complex.one_cpow]
      ring
  have hden : deformedInfProd (3 / 2) (-1 / 2) (phi (3 / 2) (-1 / 2) ^ 2)
      ((-(-1 / 2 : ℂ)) ^ 2 * phi (3 / 2) (-1 / 2) ^ (-1 : ℂ) * (1 / 4)) ≠ 0 := by
    rw [hφ, one_pow, Complex.one_cpow, mul_one, hs, ht',
      show (-(-(1 / 2 : ℂ))) ^ 2 * (1 / 4) = 1 / 16 by norm_num, deformedInfProd_one_add_q_eq hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib (3 / 2) (-1 / 2) k ≠ 0 := fun k hk => by
    rw [genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast]
    refine div_ne_zero (sub_ne_zero.mpr fun h1 => ?_) (by norm_num)
    have hnorm : ‖(1 / 2 : ℂ) ^ k‖ = (1 / 2 : ℝ) ^ k := by norm_num
    rw [← h1, norm_one] at hnorm
    have hlt : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have heq := deformedBinomPow_ppfde_sol (s := (3 / 2 : ℂ)) (t := (-1 / 2 : ℂ))
    (by norm_num) (by norm_num) hfk (1 / 4) 2 hmult hden
  have hval : deformedBinomPow (3 / 2) (-1 / 2) 1 (-(-1 / 2)) 1 (1 / 4) 2 = 45 / 32 := by
    have hf2 : genFib (3 / 2) (-1 / 2) 2 ≠ 0 := hfk 2 (by omega)
    have hgf2 : genFib (3 / 2) (-1 / 2) 2 = 3 / 2 := by
      simpa using (genFib_natCast (by norm_num : (3 / 2 : ℂ) ^ 2 + 4 * (-1 / 2) ≠ 0) 2).trans
        (genFibSeq_two (3 / 2 : ℂ) (-1 / 2))
    rw [deformedBinomPow_two (by norm_num) hf2, hgf2]
    norm_num
  exact ⟨hmult, hden, heq, hval⟩

end

end Papers.arxiv_2306_07431
