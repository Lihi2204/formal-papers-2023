module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam Stability For A Type Of Discrete Hill Equation", arXiv:2303.10072,
   https://arxiv.org/abs/2303.10072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_10072.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_10072.FirstOrder
import Papers.arxiv_2303_10072.SecondOrderHill

/-!
# Trigonometric 3-Cycle Example for the Discrete Hill Equation

Formalization of the trigonometric 3-cycle worked example in Section 4 of Anderson and Onitsuka
(`arXiv:2303.10072`), including the 3-cycle sinusoidal coefficient
$\lambda(t) = \frac{2A}{\sqrt{3}}\sin\left(\frac{2\pi t}{3h}\right)$, the induced discrete Hill
coefficient, closed-form cyclic sums $S_k(\pm\lambda)$ and one-period products
$e_{\pm\lambda}(3h)$, failure of Hyers-Ulam stability for both first-order factor equations at
$A = \sqrt{2}/h$, exact piecewise maxima of $S_k(\pm\lambda)$, the repaired piecewise Hyers-Ulam
stability constant, and a compiling counterexample for the overlapping third-branch boundary
documented in `Papers/arxiv_2303_10072/README.md` (`## Formalization Notes`).

All proofs use standard Lean axioms.

## Main declarations
- `Papers.arxiv_2303_10072.tripleCycle`: explicit 3-tuple `(a, b, c) : Fin 3 → ℝ`.
- `Papers.arxiv_2303_10072.example41Cycle`, `example41Lam`, `example41Lam_isNCycle`,
  `example41_hillCoeff_isNCycle`: sinusoidal 3-cycle coefficient and induced Hill coefficient.
- `Papers.arxiv_2303_10072.example41_sums_pos`, `example41_sums_neg`, `example41_cycleProd`:
  closed-form cyclic sums $S_k(\pm\lambda)$ and one-period products $e_{\pm\lambda}(3h)$.
- `Papers.arxiv_2303_10072.example41_not_firstOrder_hus_at_sqrt_two`: instability of both
  first-order factor equations at $A = \sqrt{2}/h$.
- `Papers.arxiv_2303_10072.example41_maxCycleSum_pos`, `example41_maxCycleSum_neg`,
  `example41_hus_const`: exact piecewise maxima and repaired stability constant.
- `Papers.arxiv_2303_10072.example41_branch_overlap_counterexample`: counterexample showing
  that at $h = 1, A = 2$, the third branch $A \in [\sqrt{2}/h, \infty)$ understates
  $K_0(\lambda) K_0(-\lambda)$.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072`), Section 4,
  first example (lines 358–399).

## Formalization notes
See `Papers/arxiv_2303_10072/README.md` (`## Formalization Notes`) for the overlapping boundary
on the third branch of the piecewise stability constant, verified by
`example41_branch_overlap_counterexample`.
-/

public section

namespace Papers.arxiv_2303_10072

noncomputable section

/-- Explicit 3-tuple `(a, b, c) : Fin 3 → ℝ`. -/
@[expose] def tripleCycle (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

private theorem cycleSum_three_zero (h a b c : ℝ) :
    cycleSum h 3 (tripleCycle a b c) 0 =
      1 / |1 + h * a| + 1 / (|1 + h * a| * |1 + h * b|) +
        1 / (|1 + h * a| * |1 + h * b| * |1 + h * c|) := by
  rw [cycleSum_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, tripleCycle]; ring

private theorem cycleSum_three_one (h a b c : ℝ) :
    cycleSum h 3 (tripleCycle a b c) 1 =
      1 / |1 + h * b| + 1 / (|1 + h * b| * |1 + h * c|) +
        1 / (|1 + h * a| * |1 + h * b| * |1 + h * c|) := by
  rw [cycleSum_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, tripleCycle]; ring

private theorem cycleSum_three_two (h a b c : ℝ) :
    cycleSum h 3 (tripleCycle a b c) 2 =
      1 / |1 + h * c| + 1 / (|1 + h * a| * |1 + h * c|) +
        1 / (|1 + h * a| * |1 + h * b| * |1 + h * c|) := by
  rw [cycleSum_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, tripleCycle]; ring

private theorem cycleProd_three (h a b c : ℝ) :
    cycleProd h 3 (tripleCycle a b c) = (1 + h * a) * (1 + h * b) * (1 + h * c) := by
  rw [cycleProd_def, Fin.prod_univ_three]; rfl

private theorem maxCycleSum_three (h : ℝ) (c : Fin 3 → ℝ) :
    maxCycleSum h 3 (by omega) c =
      max (max (cycleSum h 3 c 0) (cycleSum h 3 c 1)) (cycleSum h 3 c 2) := by
  rw [maxCycleSum_def]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le (max_le ?_ ?_) ?_
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 3)))
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Fin 3)))
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 3)))

private theorem sin_add_nat_mul_two_pi (x : ℝ) (q : ℕ) :
    Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    have h1 : x + ((q : ℝ) + 1) * (2 * Real.pi) =
        (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_two_pi, ih]

private theorem sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private theorem sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.sin_two_pi_sub,
    sin_two_pi_div_three]

/-! ### Trigonometric 3-Cycle Coefficient -/

/-- The 3-tuple $(0, A, -A)$ generating the sinusoidal 3-cycle coefficient. -/
@[expose] def example41Cycle (A : ℝ) : Fin 3 → ℝ :=
  tripleCycle 0 A (-A)

/-- The sinusoidal coefficient $\lambda(t) = \frac{2A}{\sqrt{3}} \sin\left(\frac{2\pi t}{3h}\right)$
on $\mathcal{H}$. -/
@[expose] def example41Lam (h A : ℝ) (t : meshSet h) : ℝ :=
  (2 * A / Real.sqrt 3) * Real.sin (2 * Real.pi * (t : ℝ) / (3 * h))

/-- Verification that `example41Lam h A` is the 3-cycle $(0, A, -A)$ on $\mathcal{H}$. -/
theorem example41Lam_isNCycle {h : ℝ} (hh : 0 < h) (A : ℝ) :
    IsNCycle h 3 (example41Lam h A) (example41Cycle A) := by
  refine ⟨by omega, fun k _ => ?_⟩
  have hdiv : k = k % 3 + 3 * (k / 3) := by omega
  have harg :
      2 * Real.pi * ((meshPoint h k : meshSet h) : ℝ) / (3 * h) =
        2 * Real.pi * ((k % 3 : ℕ) : ℝ) / 3 + ((k / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [meshPoint_coe]; conv_lhs => rw [hdiv]
    push_cast; field_simp [hh.ne']
  rw [example41Lam, harg, sin_add_nat_mul_two_pi]
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr
  · simp [hr, example41Cycle, tripleCycle]
  · simp only [hr, Nat.cast_one, mul_one, sin_two_pi_div_three]
    change (2 * A / Real.sqrt 3) * (Real.sqrt 3 / 2) = A; field_simp [hsqrt]
  · simp only [hr, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (2 : ℝ) / 3 = 4 * Real.pi / 3 by ring, sin_four_pi_div_three]
    change (2 * A / Real.sqrt 3) * -(Real.sqrt 3 / 2) = -A; field_simp [hsqrt]

/-- The discrete Hill coefficient $\Delta_h \lambda(t) - \lambda(t)\lambda(t+h)$ for the
sinusoidal 3-cycle is the 3-cycle $\{A/h, A(Ah-2)/h, A/h\}$. -/
theorem example41_hillCoeff_isNCycle {h : ℝ} (hh : 0 < h) (A : ℝ) :
    IsNCycle h 3
      (fun t => fwdDiff h (example41Lam h A) t -
        example41Lam h A t * example41Lam h A (stepMesh h t))
      (tripleCycle (A / h) (A * (A * h - 2) / h) (A / h)) := by
  have hcyc := example41Lam_isNCycle hh A
  refine ⟨by omega, fun k _ => ?_⟩
  dsimp only
  rw [fwdDiff_meshPoint, stepMesh_meshPoint, hcyc.2 k (by omega), hcyc.2 (k + 1) (by omega)]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr
  · simp only [hr, show (k + 1) % 3 = 1 by omega]
    change (A - 0) / h - 0 * A = A / h; ring
  · simp only [hr, show (k + 1) % 3 = 2 by omega]
    change (-A - A) / h - A * (-A) = A * (A * h - 2) / h; field_simp [hh.ne']; ring
  · simp only [hr, show (k + 1) % 3 = 0 by omega]
    change (0 - -A) / h - (-A) * 0 = A / h; ring

/-- Closed forms for $S_0(\lambda), S_1(\lambda), S_2(\lambda)$ for the sinusoidal 3-cycle. -/
theorem example41_sums_pos (h A : ℝ) :
    cycleSum h 3 (example41Cycle A) 0 =
      1 + 1 / |1 + A * h| + 1 / (|1 + A * h| * |1 - A * h|) ∧
    cycleSum h 3 (example41Cycle A) 1 =
      1 / |1 + A * h| + 2 / (|1 + A * h| * |1 - A * h|) ∧
    cycleSum h 3 (example41Cycle A) 2 =
      2 / |1 - A * h| + 1 / (|1 + A * h| * |1 - A * h|) := by
  have h0 : |1 + h * (0 : ℝ)| = 1 := by norm_num
  have hp : |1 + h * A| = |1 + A * h| := by ring_nf
  have hm : |1 + h * (-A)| = |1 - A * h| := by rw [show 1 + h * (-A) = 1 - A * h by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [example41Cycle, cycleSum_three_zero, h0, hp, hm]; ring
  · rw [example41Cycle, cycleSum_three_one, h0, hp, hm]; ring
  · rw [example41Cycle, cycleSum_three_two, h0, hp, hm]; ring

/-- Closed forms for $S_0(-\lambda), S_1(-\lambda), S_2(-\lambda)$ for the sinusoidal 3-cycle. -/
theorem example41_sums_neg (h A : ℝ) :
    cycleSum h 3 (fun i => -example41Cycle A i) 0 =
      1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * |1 + A * h|) ∧
    cycleSum h 3 (fun i => -example41Cycle A i) 1 =
      1 / |1 - A * h| + 2 / (|1 - A * h| * |1 + A * h|) ∧
    cycleSum h 3 (fun i => -example41Cycle A i) 2 =
      2 / |1 + A * h| + 1 / (|1 - A * h| * |1 + A * h|) := by
  have hneg : (fun i => -example41Cycle A i) = tripleCycle (-0) (-A) (-(-A)) := by
    ext i; fin_cases i <;> rfl
  have h0 : |1 + h * -(0 : ℝ)| = 1 := by norm_num
  have hp : |1 + h * -A| = |1 - A * h| := by rw [show 1 + h * -A = 1 - A * h by ring]
  have hm : |1 + h * -(-A)| = |1 + A * h| := by rw [show 1 + h * -(-A) = 1 + A * h by ring]
  rw [hneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [cycleSum_three_zero, h0, hp, hm]; ring
  · rw [cycleSum_three_one, h0, hp, hm]; ring
  · rw [cycleSum_three_two, h0, hp, hm]; ring

/-- One-period product $e_{\pm\lambda}(3h) = 1 - h^2 A^2$ for the sinusoidal 3-cycle. -/
theorem example41_cycleProd (h A : ℝ) :
    cycleProd h 3 (example41Cycle A) = 1 - h ^ 2 * A ^ 2 ∧
    cycleProd h 3 (fun i => -example41Cycle A i) = 1 - h ^ 2 * A ^ 2 := by
  have hneg : (fun i => -example41Cycle A i) = tripleCycle (-0) (-A) (-(-A)) := by
    ext i; fin_cases i <;> rfl
  exact ⟨by rw [example41Cycle, cycleProd_three]; ring, by rw [hneg, cycleProd_three]; ring⟩

/-- At the critical parameter $A = \sqrt{2}/h$, both one-period products satisfy
$|e_{\pm\lambda}(3h)| = 1$, and neither the homogeneous nor any non-homogeneous first-order
factor equation is Hyers-Ulam stable. -/
theorem example41_not_firstOrder_hus_at_sqrt_two {h A : ℝ} (hh : 0 < h)
    (hA : A = Real.sqrt 2 / h) :
    |cycleProd h 3 (example41Cycle A)| = 1 ∧
    |cycleProd h 3 (fun i => -example41Cycle A i)| = 1 ∧
    ¬ IsFirstOrderHomHUS h (example41Lam h A) ∧
    ∀ f : meshSet h → ℝ, ¬ IsFirstOrderNonhomHUS h (example41Lam h A) f := by
  have hhA : h * A = Real.sqrt 2 := by rw [hA]; field_simp [hh.ne']
  have hsq : h ^ 2 * A ^ 2 = 2 := by
    rw [show h ^ 2 * A ^ 2 = (h * A) ^ 2 by ring, hhA, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hp_prod, hn_prod⟩ := example41_cycleProd h A
  have hprod_pos : |cycleProd h 3 (example41Cycle A)| = 1 := by rw [hp_prod, hsq]; norm_num
  have hprod_neg : |cycleProd h 3 (fun i => -example41Cycle A i)| = 1 := by
    rw [hn_prod, hsq]; norm_num
  have h1lt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_pos : ∀ i : Fin 3, 1 + h * example41Cycle A i ≠ 0 := by
    intro i; fin_cases i <;> simp only [example41Cycle, tripleCycle]
    · norm_num
    · linarith
    · linarith
  have hc_neg : ∀ i : Fin 3, 1 - h * example41Cycle A i ≠ 0 := by
    intro i; fin_cases i <;> simp only [example41Cycle, tripleCycle]
    · norm_num
    · linarith
    · linarith
  have hcyc := example41Lam_isNCycle hh A
  exact ⟨hprod_pos, hprod_neg,
    firstOrderHom_not_hus_of_abs_cycleProd_eq_one hh hcyc hc_pos hprod_pos,
    fun f => firstOrderNonhom_not_hus_of_abs_cycleProd_eq_one hh hcyc hc_neg hprod_neg f⟩

/-- Exact maximum cyclic sum $\max\{S_0(\lambda), S_1(\lambda), S_2(\lambda)\}$ for the
sinusoidal 3-cycle. -/
theorem example41_maxCycleSum_pos {h A : ℝ} (hh : 0 < h) (hA : 0 < A) (hA1 : A ≠ 1 / h) :
    maxCycleSum h 3 (by omega) (example41Cycle A) =
      if A < (1 + Real.sqrt 17) / (2 * h) then
        cycleSum h 3 (example41Cycle A) 2
      else
        cycleSum h 3 (example41Cycle A) 0 := by
  obtain ⟨hS0, hS1, hS2⟩ := example41_sums_pos h A
  rw [maxCycleSum_three, hS0, hS1, hS2]
  have hx0 : 0 < A * h := mul_pos hA hh
  have hx1 : A * h ≠ 1 := fun heq => hA1 ((eq_div_iff hh.ne').mpr heq)
  have hp : |1 + A * h| = 1 + A * h := abs_of_pos (by linarith)
  have hm_pos : 0 < |1 - A * h| := abs_pos.mpr (sub_ne_zero.mpr hx1.symm)
  have h1p_pos : 0 < 1 + A * h := by linarith
  have hS1_le_S2 :
      1 / |1 + A * h| + 2 / (|1 + A * h| * |1 - A * h|) ≤
        2 / |1 - A * h| + 1 / (|1 + A * h| * |1 - A * h|) := by
    rw [hp, ← sub_nonneg]
    have hid :
        2 / |1 - A * h| + 1 / ((1 + A * h) * |1 - A * h|) -
          (1 / (1 + A * h) + 2 / ((1 + A * h) * |1 - A * h|)) =
        (2 * A * h + 1 - |1 - A * h|) / ((1 + A * h) * |1 - A * h|) := by
      field_simp [h1p_pos.ne', hm_pos.ne']; ring
    rw [hid]
    refine div_nonneg ?_ (mul_nonneg h1p_pos.le hm_pos.le)
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  rw [max_assoc, max_eq_right hS1_le_S2, hp]
  split_ifs with hlt
  · rw [max_eq_right]
    have hlt' : 2 * A * h < 1 + Real.sqrt 17 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp hlt; linarith
    rw [← sub_nonneg]
    have hid :
        2 / |1 - A * h| + 1 / ((1 + A * h) * |1 - A * h|) -
          (1 + 1 / (1 + A * h) + 1 / ((1 + A * h) * |1 - A * h|)) =
        (2 * (A * h + 1) - (A * h + 2) * |1 - A * h|) / ((1 + A * h) * |1 - A * h|) := by
      field_simp [h1p_pos.ne', hm_pos.ne']; ring
    rw [hid]
    refine div_nonneg ?_ (mul_nonneg h1p_pos.le hm_pos.le)
    rcases lt_or_gt_of_ne hx1 with hx_lt | hx_gt
    · rw [abs_of_pos (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith)]
      have hsq : (2 * A * h - 1) ^ 2 < 17 := by
        have hsq1 : (2 * A * h - 1) ^ 2 < (Real.sqrt 17) ^ 2 :=
          sq_lt_sq.mpr (by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg 17)]; linarith)
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)] at hsq1
      nlinarith
  · rw [max_eq_left]
    push Not at hlt
    have hge' : 1 + Real.sqrt 17 ≤ 2 * A * h := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp hlt; linarith
    have hx_gt : 1 < A * h := by
      have hsqrt17 : 4 < Real.sqrt 17 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [← sub_nonneg]
    have hid :
        1 + 1 / (1 + A * h) + 1 / ((1 + A * h) * |1 - A * h|) -
          (2 / |1 - A * h| + 1 / ((1 + A * h) * |1 - A * h|)) =
        ((A * h + 2) * |1 - A * h| - 2 * (A * h + 1)) / ((1 + A * h) * |1 - A * h|) := by
      field_simp [h1p_pos.ne', hm_pos.ne']; ring
    rw [hid, abs_of_neg (by linarith)]
    refine div_nonneg ?_ (mul_nonneg h1p_pos.le (by linarith))
    have hsq : 17 ≤ (2 * A * h - 1) ^ 2 := by
      have hsq1 : (Real.sqrt 17) ^ 2 ≤ (2 * A * h - 1) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg 17), abs_of_nonneg (by linarith)]; linarith)
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)] at hsq1
    nlinarith

/-- Exact maximum cyclic sum $\max\{S_0(-\lambda), S_1(-\lambda), S_2(-\lambda)\}$ for the
sinusoidal 3-cycle. -/
theorem example41_maxCycleSum_neg {h A : ℝ} (hh : 0 < h) (hA : 0 < A) (hA1 : A ≠ 1 / h) :
    maxCycleSum h 3 (by omega) (fun i => -example41Cycle A i) =
      if A < Real.sqrt 2 / h then
        cycleSum h 3 (fun i => -example41Cycle A i) 1
      else
        cycleSum h 3 (fun i => -example41Cycle A i) 0 := by
  obtain ⟨hS0, hS1, hS2⟩ := example41_sums_neg h A
  rw [maxCycleSum_three, hS0, hS1, hS2]
  have hx0 : 0 < A * h := mul_pos hA hh
  have hx1 : A * h ≠ 1 := fun heq => hA1 ((eq_div_iff hh.ne').mpr heq)
  have hp : |1 + A * h| = 1 + A * h := abs_of_pos (by linarith)
  have hm_pos : 0 < |1 - A * h| := abs_pos.mpr (sub_ne_zero.mpr hx1.symm)
  have h1p_pos : 0 < 1 + A * h := by linarith
  rw [hp]
  split_ifs with hlt
  · have hlt' : A * h < Real.sqrt 2 := (lt_div_iff₀ hh).mp hlt
    have hsq : (A * h) ^ 2 < 2 := by
      have hsq1 : (A * h) ^ 2 < (Real.sqrt 2) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hx0, abs_of_nonneg (Real.sqrt_nonneg 2)]; exact hlt')
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
    have h01 :
        1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * (1 + A * h)) ≤
          1 / |1 - A * h| + 2 / (|1 - A * h| * (1 + A * h)) := by
      rw [← sub_nonneg]
      have hid :
          1 / |1 - A * h| + 2 / (|1 - A * h| * (1 + A * h)) -
            (1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * (1 + A * h))) =
          (1 - |1 - A * h| * (1 + A * h)) / (|1 - A * h| * (1 + A * h)) := by
        field_simp [hm_pos.ne', h1p_pos.ne']; ring
      rw [hid]
      refine div_nonneg ?_ (mul_nonneg hm_pos.le h1p_pos.le)
      rcases lt_or_gt_of_ne hx1 with hx_lt | hx_gt
      · rw [abs_of_pos (by linarith)]; nlinarith
      · rw [abs_of_neg (by linarith)]; nlinarith
    have h21 :
        2 / (1 + A * h) + 1 / (|1 - A * h| * (1 + A * h)) ≤
          1 / |1 - A * h| + 2 / (|1 - A * h| * (1 + A * h)) := by
      rw [← sub_nonneg]
      have hid :
          1 / |1 - A * h| + 2 / (|1 - A * h| * (1 + A * h)) -
            (2 / (1 + A * h) + 1 / (|1 - A * h| * (1 + A * h))) =
          (A * h + 2 - 2 * |1 - A * h|) / (|1 - A * h| * (1 + A * h)) := by
        field_simp [hm_pos.ne', h1p_pos.ne']; ring
      rw [hid]
      refine div_nonneg ?_ (mul_nonneg hm_pos.le h1p_pos.le)
      rcases lt_or_gt_of_ne hx1 with hx_lt | hx_gt
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; nlinarith
    rw [max_eq_right h01, max_eq_left h21]
  · push Not at hlt
    have hge' : Real.sqrt 2 ≤ A * h := (div_le_iff₀ hh).mp hlt
    have hsq : 2 ≤ (A * h) ^ 2 := by
      have hsq1 : (Real.sqrt 2) ^ 2 ≤ (A * h) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos hx0]; exact hge')
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
    have hx_gt : 1 < A * h := by nlinarith
    have h10 :
        1 / |1 - A * h| + 2 / (|1 - A * h| * (1 + A * h)) ≤
          1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * (1 + A * h)) := by
      rw [← sub_nonneg]
      have hid :
          1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * (1 + A * h)) -
            (1 / |1 - A * h| + 2 / (|1 - A * h| * (1 + A * h))) =
          (|1 - A * h| * (1 + A * h) - 1) / (|1 - A * h| * (1 + A * h)) := by
        field_simp [hm_pos.ne', h1p_pos.ne']; ring
      rw [hid, abs_of_neg (by linarith)]
      refine div_nonneg ?_ (mul_nonneg (by linarith) h1p_pos.le)
      nlinarith
    have h20 :
        2 / (1 + A * h) + 1 / (|1 - A * h| * (1 + A * h)) ≤
          1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * (1 + A * h)) := by
      rw [← sub_nonneg]
      have hid :
          1 + 1 / |1 - A * h| + 1 / (|1 - A * h| * (1 + A * h)) -
            (2 / (1 + A * h) + 1 / (|1 - A * h| * (1 + A * h))) =
          ((A * h - 1) * |1 - A * h| + A * h + 1) / (|1 - A * h| * (1 + A * h)) := by
        field_simp [hm_pos.ne', h1p_pos.ne']; ring
      rw [hid, abs_of_neg (by linarith)]
      refine div_nonneg ?_ (mul_nonneg (by linarith) h1p_pos.le)
      nlinarith
    rw [max_eq_left h10, max_eq_left h20]

/-- Repaired piecewise Hyers-Ulam stability constant for the sinusoidal 3-cycle discrete Hill
equation, with the non-overlapping boundary $A \in [(1 + \sqrt{17})/(2h), \infty)$ on the third
branch. -/
theorem example41_hus_const {h A : ℝ} (hh : 0 < h) (hA : 0 < A)
    (hA1 : A ≠ 1 / h) (hA2 : A ≠ Real.sqrt 2 / h) :
    IsDiscreteHillHomHUSConst h (example41Lam h A)
      ((h ^ 2 * |1 - h ^ 2 * A ^ 2| ^ 2 / |1 - (|1 - h ^ 2 * A ^ 2|)| ^ 2) *
        (if A < Real.sqrt 2 / h then
          cycleSum h 3 (example41Cycle A) 2 * cycleSum h 3 (fun i => -example41Cycle A i) 1
        else if A < (1 + Real.sqrt 17) / (2 * h) then
          cycleSum h 3 (example41Cycle A) 2 * cycleSum h 3 (fun i => -example41Cycle A i) 0
        else
          cycleSum h 3 (example41Cycle A) 0 * cycleSum h 3 (fun i => -example41Cycle A i) 0)) := by
  have hx0 : 0 < A * h := mul_pos hA hh
  have hx1 : A * h ≠ 1 := fun heq => hA1 ((eq_div_iff hh.ne').mpr heq)
  have hx2 : A * h ≠ Real.sqrt 2 := fun heq => hA2 ((eq_div_iff hh.ne').mpr heq)
  have hc_pos : ∀ i : Fin 3, 1 + h * example41Cycle A i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [example41Cycle, tripleCycle]
    · norm_num
    · linarith
    · intro h0; apply hx1; linarith
  have hc_neg : ∀ i : Fin 3, 1 - h * example41Cycle A i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [example41Cycle, tripleCycle]
    · norm_num
    · intro h0; apply hx1; linarith
    · linarith
  obtain ⟨hp_prod, hn_prod⟩ := example41_cycleProd h A
  have hne_1 : |1 - h ^ 2 * A ^ 2| ≠ 1 := by
    intro heq
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with h1 | hm1
    · nlinarith [sq_pos_of_pos hh, sq_pos_of_pos hA]
    · have hsq : (A * h) ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [show (A * h) ^ 2 = h ^ 2 * A ^ 2 by ring]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact hx2 hpos
      · have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        linarith
  have hne_pos : |cycleProd h 3 (example41Cycle A)| ≠ 1 := by rwa [hp_prod]
  have hne_neg : |cycleProd h 3 (fun i => -example41Cycle A i)| ≠ 1 := by rwa [hn_prod]
  have hmain := discreteHillHom_hus_const hh (example41Lam_isNCycle hh A)
    hc_pos hc_neg hne_pos hne_neg
  have hKeq :
      hyersUlamConst0 h 3 (by omega) (example41Cycle A) *
          hyersUlamConst0 h 3 (by omega) (fun i => -example41Cycle A i) =
        (h ^ 2 * |1 - h ^ 2 * A ^ 2| ^ 2 / |1 - (|1 - h ^ 2 * A ^ 2|)| ^ 2) *
          (if A < Real.sqrt 2 / h then
            cycleSum h 3 (example41Cycle A) 2 * cycleSum h 3 (fun i => -example41Cycle A i) 1
          else if A < (1 + Real.sqrt 17) / (2 * h) then
            cycleSum h 3 (example41Cycle A) 2 * cycleSum h 3 (fun i => -example41Cycle A i) 0
          else
            cycleSum h 3 (example41Cycle A) 0 * cycleSum h 3 (fun i => -example41Cycle A i) 0) := by
    rw [hyersUlamConst0_def, hyersUlamConst0_def, hp_prod, hn_prod,
      example41_maxCycleSum_pos hh hA hA1, example41_maxCycleSum_neg hh hA hA1]
    have hlt_imp : A < Real.sqrt 2 / h → A < (1 + Real.sqrt 17) / (2 * h) := by
      intro hlt
      have h1 : 2 * Real.sqrt 2 < 1 + Real.sqrt 17 := by
        have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hsqrt17 : 4 < Real.sqrt 17 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have h2 : Real.sqrt 2 / h < (1 + Real.sqrt 17) / (2 * h) := by
        rw [div_lt_div_iff₀ hh (by positivity : (0 : ℝ) < 2 * h)]
        nlinarith
      exact lt_trans hlt h2
    by_cases hA_lt2 : A < Real.sqrt 2 / h <;>
      by_cases hA_lt17 : A < (1 + Real.sqrt 17) / (2 * h)
    · simp only [hA_lt2, hA_lt17, ↓reduceIte]; ring
    · exact absurd (hlt_imp hA_lt2) hA_lt17
    · simp only [hA_lt2, hA_lt17, ↓reduceIte]; ring
    · simp only [hA_lt2, hA_lt17, ↓reduceIte]; ring
  rwa [hKeq] at hmain

/-- Counterexample for the overlapping third-branch boundary in the sinusoidal 3-cycle piecewise
stability constant: at $h = 1, A = 2$, $A$ lies in $[\sqrt{2}/h, (1 + \sqrt{17})/(2h))$, where
$S_0(\lambda) = 5/3 < 7/3 = S_2(\lambda)$ and
$S_0(\lambda) S_0(-\lambda) = 35/9 < 49/9 = S_2(\lambda) S_0(-\lambda)$, so the third branch
$A \in [\sqrt{2}/h, \infty)$ understates $K_0(\lambda) K_0(-\lambda)$. -/
theorem example41_branch_overlap_counterexample :
    Real.sqrt 2 / 1 ≤ (2 : ℝ) ∧
    (2 : ℝ) < (1 + Real.sqrt 17) / (2 * 1) ∧
    cycleSum 1 3 (example41Cycle 2) 0 < cycleSum 1 3 (example41Cycle 2) 2 ∧
    cycleSum 1 3 (example41Cycle 2) 0 * cycleSum 1 3 (fun i => -example41Cycle 2 i) 0 <
      cycleSum 1 3 (example41Cycle 2) 2 * cycleSum 1 3 (fun i => -example41Cycle 2 i) 0 := by
  obtain ⟨hS0, _, hS2⟩ := example41_sums_pos 1 2
  obtain ⟨hSn0, _, _⟩ := example41_sums_neg 1 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · have hsqrt17 : 3 < Real.sqrt 17 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [hS0, hS2]
    norm_num
  · rw [hS0, hS2, hSn0]
    norm_num

end

end Papers.arxiv_2303_10072
