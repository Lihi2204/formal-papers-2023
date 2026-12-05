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

public import Papers.arxiv_2303_10072.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_10072.FirstOrder
import Papers.arxiv_2303_10072.SecondOrderHill

/-!
# General 2-Cycle Example for the Discrete Hill Equation

Formalization of the general 2-cycle worked example in Section 4 of Anderson and Onitsuka
(`arXiv:2303.10072`), including closed-form cyclic sums and products for 2-cycles, instability of
the first-order factor equations when $|e_{\pm\lambda}(2h)| = 1$, exact characterization of the
excluded parameter curves where $|e_{-\lambda}(2h)| = 1$, exact piecewise maxima of
$S_k(\pm\lambda)$, the repaired Hyers-Ulam stability constant for the homogeneous discrete Hill
equation, and a compiling counterexample for the omitted exclusion documented in
`Papers/arxiv_2303_10072/README.md` (`## Formalization Notes`).

All proofs use standard Lean axioms.

## Main declarations
- `Papers.arxiv_2303_10072.pairCycle`: explicit 2-tuple `(a, b) : Fin 2 → ℝ`.
- `Papers.arxiv_2303_10072.cycleSum_two_zero`, `cycleSum_two_one`, `cycleProd_two`,
  `maxCycleSum_two`, `cancel_two_cycle_S0`, `cancel_two_cycle_S1`: closed-form 2-cycle identities.
- `Papers.arxiv_2303_10072.example42Cycle`, `example42Lam`, `example42Lam_isNCycle`,
  `example42_hillCoeff_isNCycle`, `example42_sums_and_prods`: 2-cycle coefficient, induced Hill
  coefficient, and cyclic sums/products.
- `Papers.arxiv_2303_10072.example42_not_firstOrder_hus_of_abs_prod_eq_one`: failure of
  Hyers-Ulam stability for the first-order factor equations when $|e_{\pm\lambda}(2h)| = 1$.
- `Papers.arxiv_2303_10072.example42_abs_cycleProd_neg_ne_one_iff`: exact equivalence
  characterizing $|e_{-\lambda}(2h)| \ne 1$ in terms of the excluded curves in $(A, B, h)$.
- `Papers.arxiv_2303_10072.example42_maxCycleSum_pos`, `example42_maxCycleSum_neg`,
  `example42_hus_const`, `example42_hus_const_of_exclusions`: piecewise maximum cyclic sums and
  repaired Hyers-Ulam stability constant (in product and excluded-curve forms).
- `Papers.arxiv_2303_10072.example42_missing_exclusion_counterexample`: counterexample showing
  that the omitted $|e_{-\lambda}(2h)| = 1$ curve intersects the fourth branch at
  $h = 1, A = 3, B = 1/2$ and breaks first-order non-homogeneous Hyers-Ulam stability.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072`), Section 4,
  Example `Two-Cycle` (lines 403–455).

## Formalization notes
See `Papers/arxiv_2303_10072/README.md` (`## Formalization Notes`) for the omitted exclusion
$|e_{-\lambda}(2h)| \ne 1$ in the summary formula, verified by
`example42_missing_exclusion_counterexample`.
-/

public section

namespace Papers.arxiv_2303_10072

noncomputable section

/-- Explicit 2-tuple `(a, b) : Fin 2 → ℝ`. -/
@[expose] def pairCycle (a b : ℝ) : Fin 2 → ℝ
  | 0 => a
  | 1 => b

@[simp]
theorem pairCycle_zero (a b : ℝ) : pairCycle a b 0 = a :=
  rfl

@[simp]
theorem pairCycle_one (a b : ℝ) : pairCycle a b 1 = b :=
  rfl

/-- Closed form for $S_0$ of a 2-cycle `(a, b)`. -/
theorem cycleSum_two_zero (h a b : ℝ) :
    cycleSum h 2 (pairCycle a b) 0 =
      1 / |1 + h * a| + 1 / (|1 + h * a| * |1 + h * b|) := by
  rw [cycleSum_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, pairCycle]
  ring

/-- Closed form for $S_1$ of a 2-cycle `(a, b)`. -/
theorem cycleSum_two_one (h a b : ℝ) :
    cycleSum h 2 (pairCycle a b) 1 =
      1 / |1 + h * b| + 1 / (|1 + h * a| * |1 + h * b|) := by
  rw [cycleSum_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, pairCycle]
  ring

/-- Closed form for the one-period product of a 2-cycle `(a, b)`. -/
theorem cycleProd_two (h a b : ℝ) :
    cycleProd h 2 (pairCycle a b) = (1 + h * a) * (1 + h * b) := by
  rw [cycleProd_def, Fin.prod_univ_two]
  rfl

/-- Maximum cyclic sum of a 2-cycle equals the binary maximum of $S_0$ and $S_1$. -/
theorem maxCycleSum_two (h : ℝ) (c : Fin 2 → ℝ) :
    maxCycleSum h 2 (by omega) c = max (cycleSum h 2 c 0) (cycleSum h 2 c 1) := by
  rw [maxCycleSum_def]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 2)))
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (1 : Fin 2)))

/-- Algebraic cancellation identity for a 2-cycle stability constant using $S_0$. -/
theorem cancel_two_cycle_S0 {h m1 m2 p : ℝ} (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0) :
    h * (m1 * m2) / p * (1 / m1 + 1 / (m1 * m2)) = h * (m2 + 1) / p := by
  field_simp [hm1, hm2, hp]

/-- Algebraic cancellation identity for a 2-cycle stability constant using $S_1$. -/
theorem cancel_two_cycle_S1 {h m1 m2 p : ℝ} (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0) :
    h * (m1 * m2) / p * (1 / m2 + 1 / (m1 * m2)) = h * (m1 + 1) / p := by
  field_simp [hm1, hm2, hp]

/-- The 2-tuple $(A, B)$ generating the general 2-cycle coefficient. -/
@[expose] def example42Cycle (A B : ℝ) : Fin 2 → ℝ :=
  pairCycle A B

theorem example42Cycle_def (A B : ℝ) : example42Cycle A B = pairCycle A B :=
  rfl

@[simp]
theorem example42Cycle_apply (A B : ℝ) (i : Fin 2) :
    example42Cycle A B i = pairCycle A B i :=
  rfl

/-- The 2-cycle coefficient $\lambda(t) = A$ for $t/h \equiv 0 \pmod 2$ and $B$ for
$t/h \equiv 1 \pmod 2$. -/
@[expose] def example42Lam (h A B : ℝ) (t : meshSet h) : ℝ :=
  if meshIndex h t % 2 = 0 then A else B

theorem example42Lam_def (h A B : ℝ) :
    example42Lam h A B = fun t => if meshIndex h t % 2 = 0 then A else B :=
  rfl

@[simp]
theorem example42Lam_apply (h A B : ℝ) (t : meshSet h) :
    example42Lam h A B t = if meshIndex h t % 2 = 0 then A else B :=
  rfl

/-- Verification that `example42Lam h A B` is the 2-cycle $(A, B)$ on $\mathcal{H}$. -/
theorem example42Lam_isNCycle {h : ℝ} (hh : 0 < h) (A B : ℝ) :
    IsNCycle h 2 (example42Lam h A B) (example42Cycle A B) := by
  refine ⟨by omega, fun k _ => ?_⟩
  simp only [example42Lam_apply, meshIndex_meshPoint hh, example42Cycle_apply]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hr | hr
  · simp [hr]
  · simp [hr]

/-- The discrete Hill coefficient $\Delta_h \lambda(t) - \lambda(t)\lambda(t+h)$ for the general
2-cycle is the 2-cycle $\{(B - A(1 + Bh))/h, (A - B(1 + Ah))/h\}$. -/
theorem example42_hillCoeff_isNCycle {h : ℝ} (hh : 0 < h) (A B : ℝ) :
    IsNCycle h 2
      (fun t => fwdDiff h (example42Lam h A B) t -
        example42Lam h A B t * example42Lam h A B (stepMesh h t))
      (pairCycle ((B - A * (1 + B * h)) / h) ((A - B * (1 + A * h)) / h)) := by
  have hcyc := example42Lam_isNCycle hh A B
  refine ⟨by omega, fun k _ => ?_⟩
  dsimp only
  rw [fwdDiff_meshPoint, stepMesh_meshPoint, hcyc.2 k (by omega), hcyc.2 (k + 1) (by omega)]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hr | hr
  · have hr1 : (k + 1) % 2 = 1 := by omega
    simp only [hr, hr1]
    change (B - A) / h - A * B = (B - A * (1 + B * h)) / h
    field_simp [hh.ne']
    ring
  · have hr1 : (k + 1) % 2 = 0 := by omega
    simp only [hr, hr1]
    change (A - B) / h - B * A = (A - B * (1 + A * h)) / h
    field_simp [hh.ne']
    ring

/-- Closed forms for $S_0(\pm\lambda), S_1(\pm\lambda)$ and $e_{\pm\lambda}(2h)$ of the general
2-cycle coefficient. -/
theorem example42_sums_and_prods (h A B : ℝ) :
    cycleSum h 2 (example42Cycle A B) 0 =
      1 / |1 + A * h| + 1 / (|1 + A * h| * |1 + B * h|) ∧
    cycleSum h 2 (example42Cycle A B) 1 =
      1 / |1 + B * h| + 1 / (|1 + A * h| * |1 + B * h|) ∧
    cycleSum h 2 (fun i => -example42Cycle A B i) 0 =
      1 / |1 - A * h| + 1 / (|1 - A * h| * |1 - B * h|) ∧
    cycleSum h 2 (fun i => -example42Cycle A B i) 1 =
      1 / |1 - B * h| + 1 / (|1 - A * h| * |1 - B * h|) ∧
    cycleProd h 2 (example42Cycle A B) = (1 + A * h) * (1 + B * h) ∧
    cycleProd h 2 (fun i => -example42Cycle A B i) = (1 - A * h) * (1 - B * h) := by
  have hneg : (fun i => -example42Cycle A B i) = pairCycle (-A) (-B) := by
    ext i
    fin_cases i <;> rfl
  have hpA : |1 + h * A| = |1 + A * h| := by ring_nf
  have hpB : |1 + h * B| = |1 + B * h| := by ring_nf
  have hmA : |1 + h * -A| = |1 - A * h| := by
    have : 1 + h * -A = 1 - A * h := by ring
    rw [this]
  have hmB : |1 + h * -B| = |1 - B * h| := by
    have : 1 + h * -B = 1 - B * h := by ring
    rw [this]
  rw [hneg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [example42Cycle_def, cycleSum_two_zero, hpA, hpB]
  · rw [example42Cycle_def, cycleSum_two_one, hpA, hpB]
  · rw [cycleSum_two_zero, hmA, hmB]
  · rw [cycleSum_two_one, hmA, hmB]
  · rw [example42Cycle_def, cycleProd_two]
    ring
  · rw [cycleProd_two]
    ring

/-- Failure of Hyers-Ulam stability for the first-order homogeneous and non-homogeneous 2-cycle
equations when $|e_{\lambda}(2h)| = 1$ or $|e_{-\lambda}(2h)| = 1$, respectively. -/
theorem example42_not_firstOrder_hus_of_abs_prod_eq_one {h A B : ℝ} (hh : 0 < h) :
    ((1 + h * A ≠ 0 → 1 + h * B ≠ 0 →
        |cycleProd h 2 (example42Cycle A B)| = 1 →
        ¬ IsFirstOrderHomHUS h (example42Lam h A B)) ∧
     (∀ f : meshSet h → ℝ, 1 - h * A ≠ 0 → 1 - h * B ≠ 0 →
        |cycleProd h 2 (fun i => -example42Cycle A B i)| = 1 →
        ¬ IsFirstOrderNonhomHUS h (example42Lam h A B) f)) := by
  refine ⟨?_, ?_⟩
  · intro hA hB heq1
    refine firstOrderHom_not_hus_of_abs_cycleProd_eq_one hh (example42Lam_isNCycle hh A B) ?_ heq1
    intro i
    fin_cases i
    · simpa only [example42Cycle, pairCycle] using hA
    · simpa only [example42Cycle, pairCycle] using hB
  · intro f hA hB heq1
    refine firstOrderNonhom_not_hus_of_abs_cycleProd_eq_one hh
      (example42Lam_isNCycle hh A B) ?_ heq1 f
    intro i
    fin_cases i
    · simpa only [example42Cycle, pairCycle] using hA
    · simpa only [example42Cycle, pairCycle] using hB

/-- Exact characterization of $|e_{-\lambda}(2h)| \ne 1$ in terms of the excluded parameter curves
for $h, A, B > 0$ with $B \ne 1/h$. -/
theorem example42_abs_cycleProd_neg_ne_one_iff {h A B : ℝ} (hh : 0 < h) (hA : 0 < A) (hB : 0 < B)
    (hB1 : B ≠ 1 / h) :
    |cycleProd h 2 (fun i => -example42Cycle A B i)| ≠ 1 ↔
      (1 / h < B → A ≠ B / (-1 + B * h)) ∧
      ((B < 1 / h ∨ 2 / h < B) → A ≠ (2 - B * h) / (h * (1 - B * h))) := by
  obtain ⟨_, _, _, _, _, hn_prod⟩ := example42_sums_and_prods h A B
  rw [hn_prod, ne_eq, abs_eq zero_le_one, not_or]
  have hBh_ne : B * h ≠ 1 := fun heq => hB1 ((eq_div_iff hh.ne').mpr heq)
  have h1mBh : 1 - B * h ≠ 0 := sub_ne_zero.mpr hBh_ne.symm
  have hm1pBh : -1 + B * h ≠ 0 := fun h0 => hBh_ne (by linarith)
  have hh1mBh : h * (1 - B * h) ≠ 0 := mul_ne_zero hh.ne' h1mBh
  refine and_congr ?_ ?_
  · constructor
    · intro hne _ hAeq
      apply hne
      rw [hAeq]
      field_simp [hm1pBh]
      ring
    · intro himp heq
      have hmul_h : A * (-1 + B * h) * h = B * h := by
        have hid : A * (-1 + B * h) * h - B * h = (1 - A * h) * (1 - B * h) - 1 := by ring
        linarith
      have hmul : A * (-1 + B * h) = B := mul_right_cancel₀ hh.ne' hmul_h
      have hm1_pos : 0 < -1 + B * h := by nlinarith
      have hBgt : 1 / h < B := (div_lt_iff₀ hh).mpr (by linarith)
      exact himp hBgt ((eq_div_iff hm1pBh).mpr hmul)
  · constructor
    · intro hne _ hAeq
      apply hne
      rw [hAeq]
      field_simp [hh.ne', h1mBh]
      ring
    · intro himp heq
      have hmul : A * (h * (1 - B * h)) = 2 - B * h := by
        have hid : A * (h * (1 - B * h)) - (2 - B * h) = -((1 - A * h) * (1 - B * h) + 1) := by
          ring
        linarith
      have hrange : B < 1 / h ∨ 2 / h < B := by
        rcases lt_or_gt_of_ne hBh_ne with hlt | hgt
        · exact Or.inl ((lt_div_iff₀ hh).mpr (by linarith))
        · have hneg : h * (1 - B * h) < 0 := mul_neg_of_pos_of_neg hh (by linarith)
          have h2lt : 2 < B * h := by nlinarith
          exact Or.inr ((div_lt_iff₀ hh).mpr (by linarith))
      exact himp hrange ((eq_div_iff hh1mBh).mpr hmul)

/-- Exact maximum cyclic sum $\max\{S_0(\lambda), S_1(\lambda)\}$ for the general 2-cycle. -/
theorem example42_maxCycleSum_pos {h A B : ℝ} (hh : 0 < h) (hA : 0 < A) (hB : 0 < B) :
    maxCycleSum h 2 (by omega) (example42Cycle A B) =
      if A ≤ B then
        cycleSum h 2 (example42Cycle A B) 0
      else
        cycleSum h 2 (example42Cycle A B) 1 := by
  obtain ⟨hS0, hS1, _, _, _, _⟩ := example42_sums_and_prods h A B
  rw [maxCycleSum_two, hS0, hS1, abs_of_pos (by nlinarith : 0 < 1 + A * h),
    abs_of_pos (by nlinarith : 0 < 1 + B * h)]
  split_ifs with hAB
  · exact max_eq_left (add_le_add_left (one_div_le_one_div_of_le (by nlinarith) (by nlinarith)) _)
  · push Not at hAB
    exact max_eq_right (add_le_add_left (one_div_le_one_div_of_le (by nlinarith) (by nlinarith)) _)

/-- Exact maximum cyclic sum $\max\{S_0(-\lambda), S_1(-\lambda)\}$ for the general 2-cycle. -/
theorem example42_maxCycleSum_neg {h A B : ℝ} (hh : 0 < h) (hA : 0 < A) (hB : 0 < B)
    (hA1 : A ≠ 1 / h) (hB1 : B ≠ 1 / h) :
    maxCycleSum h 2 (by omega) (fun i => -example42Cycle A B i) =
      if (A < B ∧ 2 / (A + B) < h) ∨ (B < A ∧ h < 2 / (A + B)) then
        cycleSum h 2 (fun i => -example42Cycle A B i) 0
      else
        cycleSum h 2 (fun i => -example42Cycle A B i) 1 := by
  obtain ⟨_, _, hS0, hS1, _, _⟩ := example42_sums_and_prods h A B
  rw [maxCycleSum_two, hS0, hS1]
  have hmA_pos : 0 < |1 - A * h| :=
    abs_pos.mpr (sub_ne_zero.mpr fun heq => hA1 ((eq_div_iff hh.ne').mpr heq.symm))
  have hmB_pos : 0 < |1 - B * h| :=
    abs_pos.mpr (sub_ne_zero.mpr fun heq => hB1 ((eq_div_iff hh.ne').mpr heq.symm))
  have hAB_pos : 0 < A + B := by linarith
  have hsq_diff :
      |1 - B * h| ^ 2 - |1 - A * h| ^ 2 = (A - B) * h * (2 - (A + B) * h) := by
    rw [sq_abs, sq_abs]
    ring
  split_ifs with hcond
  · refine max_eq_left (add_le_add_left (one_div_le_one_div_of_le hmA_pos ?_) _)
    have hprod : 0 ≤ (|1 - B * h| - |1 - A * h|) * (|1 - B * h| + |1 - A * h|) := by
      have hsq : (|1 - B * h| - |1 - A * h|) * (|1 - B * h| + |1 - A * h|) =
          |1 - B * h| ^ 2 - |1 - A * h| ^ 2 := by ring
      rw [hsq, hsq_diff]
      rcases hcond with ⟨hAB, hhgt⟩ | ⟨hBA, hhlt⟩
      · have h2 : 2 < h * (A + B) := (div_lt_iff₀ hAB_pos).mp hhgt
        have h1 : (A - B) * h < 0 := mul_neg_of_neg_of_pos (by linarith) hh
        nlinarith
      · have h2 : h * (A + B) < 2 := (lt_div_iff₀ hAB_pos).mp hhlt
        have h1 : 0 < (A - B) * h := mul_pos (by linarith) hh
        nlinarith
    linarith [nonneg_of_mul_nonneg_left hprod (by linarith)]
  · refine max_eq_right (add_le_add_left (one_div_le_one_div_of_le hmB_pos ?_) _)
    have hprod : 0 ≤ (|1 - A * h| - |1 - B * h|) * (|1 - A * h| + |1 - B * h|) := by
      have hsq : (|1 - A * h| - |1 - B * h|) * (|1 - A * h| + |1 - B * h|) =
          -(|1 - B * h| ^ 2 - |1 - A * h| ^ 2) := by ring
      rw [hsq, hsq_diff]
      rcases lt_trichotomy A B with hAB | rfl | hBA
      · have hhle : h ≤ 2 / (A + B) := by
          by_contra hgt; push Not at hgt; exact hcond (Or.inl ⟨hAB, hgt⟩)
        have h2 : h * (A + B) ≤ 2 := (le_div_iff₀ hAB_pos).mp hhle
        have h1 : (A - B) * h < 0 := mul_neg_of_neg_of_pos (by linarith) hh
        nlinarith
      · simp
      · have hhge : 2 / (A + B) ≤ h := by
          by_contra hlt; push Not at hlt; exact hcond (Or.inr ⟨hBA, hlt⟩)
        have h2 : 2 ≤ h * (A + B) := (div_le_iff₀ hAB_pos).mp hhge
        have h1 : 0 < (A - B) * h := mul_pos (by linarith) hh
        nlinarith
    linarith [nonneg_of_mul_nonneg_left hprod (by linarith)]

/-- Repaired Hyers-Ulam stability constant for the general 2-cycle discrete Hill equation,
explicitly retaining the exclusion $|(1 - Ah)(1 - Bh)| \ne 1$. -/
theorem example42_hus_const {h A B : ℝ} (hh : 0 < h) (hA : 0 < A) (hB : 0 < B)
    (hA1 : A ≠ 1 / h) (hB1 : B ≠ 1 / h)
    (hne_neg_val : |(1 - A * h) * (1 - B * h)| ≠ 1) :
    IsDiscreteHillHomHUSConst h (example42Lam h A B)
      ((h ^ 2 * |1 - A ^ 2 * h ^ 2| * |1 - B ^ 2 * h ^ 2| /
          (|1 - (|1 + A * h| * |1 + B * h|)| * |1 - (|1 - A * h| * |1 - B * h|)|)) *
        ((if A ≤ B then cycleSum h 2 (example42Cycle A B) 0
          else cycleSum h 2 (example42Cycle A B) 1) *
         (if (A < B ∧ 2 / (A + B) < h) ∨ (B < A ∧ h < 2 / (A + B)) then
            cycleSum h 2 (fun i => -example42Cycle A B i) 0
          else
            cycleSum h 2 (fun i => -example42Cycle A B i) 1))) := by
  have hc_pos : ∀ i : Fin 2, 1 + h * example42Cycle A B i ≠ 0 := by
    intro i
    fin_cases i
    · simp only [example42Cycle, pairCycle]; nlinarith
    · simp only [example42Cycle, pairCycle]; nlinarith
  have hc_neg : ∀ i : Fin 2, 1 - h * example42Cycle A B i ≠ 0 := by
    intro i
    fin_cases i
    · simp only [example42Cycle, pairCycle]
      exact sub_ne_zero.mpr (fun heq => hA1 ((eq_div_iff hh.ne').mpr (by linarith)))
    · simp only [example42Cycle, pairCycle]
      exact sub_ne_zero.mpr (fun heq => hB1 ((eq_div_iff hh.ne').mpr (by linarith)))
  have hne_pos_val : |(1 + A * h) * (1 + B * h)| ≠ 1 := by
    have hgt1 : 1 < (1 + A * h) * (1 + B * h) := by nlinarith [mul_pos hA hh, mul_pos hB hh]
    rw [abs_of_pos (by linarith)]
    exact hgt1.ne'
  obtain ⟨_, _, _, _, hp_prod, hn_prod⟩ := example42_sums_and_prods h A B
  have hne_pos : |cycleProd h 2 (example42Cycle A B)| ≠ 1 := by rwa [hp_prod]
  have hne_neg : |cycleProd h 2 (fun i => -example42Cycle A B i)| ≠ 1 := by rwa [hn_prod]
  have hmain := discreteHillHom_hus_const hh (example42Lam_isNCycle hh A B)
    hc_pos hc_neg hne_pos hne_neg
  have hKeq :
      hyersUlamConst0 h 2 (by omega) (example42Cycle A B) *
          hyersUlamConst0 h 2 (by omega) (fun i => -example42Cycle A B i) =
        (h ^ 2 * |1 - A ^ 2 * h ^ 2| * |1 - B ^ 2 * h ^ 2| /
            (|1 - (|1 + A * h| * |1 + B * h|)| * |1 - (|1 - A * h| * |1 - B * h|)|)) *
          ((if A ≤ B then cycleSum h 2 (example42Cycle A B) 0
            else cycleSum h 2 (example42Cycle A B) 1) *
           (if (A < B ∧ 2 / (A + B) < h) ∨ (B < A ∧ h < 2 / (A + B)) then
              cycleSum h 2 (fun i => -example42Cycle A B i) 0
            else
              cycleSum h 2 (fun i => -example42Cycle A B i) 1)) := by
    rw [hyersUlamConst0_def, hyersUlamConst0_def, hp_prod, hn_prod,
      example42_maxCycleSum_pos hh hA hB, example42_maxCycleSum_neg hh hA hB hA1 hB1]
    have habs_p : |(1 + A * h) * (1 + B * h)| = |1 + A * h| * |1 + B * h| := abs_mul _ _
    have habs_m : |(1 - A * h) * (1 - B * h)| = |1 - A * h| * |1 - B * h| := abs_mul _ _
    have hprod_id :
        |1 + A * h| * |1 + B * h| * (|1 - A * h| * |1 - B * h|) =
          |1 - A ^ 2 * h ^ 2| * |1 - B ^ 2 * h ^ 2| := by
      calc
        |1 + A * h| * |1 + B * h| * (|1 - A * h| * |1 - B * h|) =
            (|1 + A * h| * |1 - A * h|) * (|1 + B * h| * |1 - B * h|) := by ring
        _ = |(1 + A * h) * (1 - A * h)| * |(1 + B * h) * (1 - B * h)| := by
            rw [← abs_mul, ← abs_mul]
        _ = |1 - A ^ 2 * h ^ 2| * |1 - B ^ 2 * h ^ 2| := by
            congr 2 <;> ring
    rw [habs_p, habs_m]
    calc
      h * (|1 + A * h| * |1 + B * h|) / |1 - (|1 + A * h| * |1 + B * h|)| *
          (if A ≤ B then cycleSum h 2 (example42Cycle A B) 0
           else cycleSum h 2 (example42Cycle A B) 1) *
        (h * (|1 - A * h| * |1 - B * h|) / |1 - (|1 - A * h| * |1 - B * h|)| *
          (if (A < B ∧ 2 / (A + B) < h) ∨ (B < A ∧ h < 2 / (A + B)) then
            cycleSum h 2 (fun i => -example42Cycle A B i) 0
          else
            cycleSum h 2 (fun i => -example42Cycle A B i) 1))
        = (h ^ 2 * (|1 + A * h| * |1 + B * h| * (|1 - A * h| * |1 - B * h|)) /
            (|1 - (|1 + A * h| * |1 + B * h|)| * |1 - (|1 - A * h| * |1 - B * h|)|)) *
          ((if A ≤ B then cycleSum h 2 (example42Cycle A B) 0
            else cycleSum h 2 (example42Cycle A B) 1) *
           (if (A < B ∧ 2 / (A + B) < h) ∨ (B < A ∧ h < 2 / (A + B)) then
              cycleSum h 2 (fun i => -example42Cycle A B i) 0
            else
              cycleSum h 2 (fun i => -example42Cycle A B i) 1)) := by ring
      _ = _ := by rw [hprod_id]; ring
  rwa [hKeq] at hmain

/-- Repaired Hyers-Ulam stability constant for the general 2-cycle discrete Hill equation under
the explicit excluded-curve conditions on $(A, B, h)$. -/
theorem example42_hus_const_of_exclusions {h A B : ℝ} (hh : 0 < h) (hA : 0 < A) (hB : 0 < B)
    (hA1 : A ≠ 1 / h) (hB1 : B ≠ 1 / h)
    (hcurv1 : 1 / h < B → A ≠ B / (-1 + B * h))
    (hcurv2 : (B < 1 / h ∨ 2 / h < B) → A ≠ (2 - B * h) / (h * (1 - B * h))) :
    IsDiscreteHillHomHUSConst h (example42Lam h A B)
      ((h ^ 2 * |1 - A ^ 2 * h ^ 2| * |1 - B ^ 2 * h ^ 2| /
          (|1 - (|1 + A * h| * |1 + B * h|)| * |1 - (|1 - A * h| * |1 - B * h|)|)) *
        ((if A ≤ B then cycleSum h 2 (example42Cycle A B) 0
          else cycleSum h 2 (example42Cycle A B) 1) *
         (if (A < B ∧ 2 / (A + B) < h) ∨ (B < A ∧ h < 2 / (A + B)) then
            cycleSum h 2 (fun i => -example42Cycle A B i) 0
          else
            cycleSum h 2 (fun i => -example42Cycle A B i) 1))) := by
  obtain ⟨_, _, _, _, _, hn_prod⟩ := example42_sums_and_prods h A B
  have hne_neg : |cycleProd h 2 (fun i => -example42Cycle A B i)| ≠ 1 :=
    (example42_abs_cycleProd_neg_ne_one_iff hh hA hB hB1).mpr ⟨hcurv1, hcurv2⟩
  rw [hn_prod] at hne_neg
  exact example42_hus_const hh hA hB hA1 hB1 hne_neg

/-- Counterexample for the omitted $|e_{-\lambda}(2h)| \ne 1$ exclusion in the general 2-cycle
summary: at $h = 1, A = 3, B = 1/2$, all stated parameter hypotheses and the fourth branch
condition $h \in (2/(A+B), 1/B)$ hold, yet $|e_{-\lambda}(2h)| = 1$, the denominator
$|1 - |1 - Ah||1 - Bh||$ vanishes, and the non-homogeneous first-order factor equation is not
Hyers-Ulam stable for any forcing term. -/
theorem example42_missing_exclusion_counterexample :
    (0 : ℝ) < 1 ∧ (3 : ℝ) > 1 / 2 ∧ (1 / 2 : ℝ) > 0 ∧ (1 : ℝ) < 3 ∧
    (3 : ℝ) ≠ 1 / 1 ∧ (1 / 2 : ℝ) ≠ 1 / 1 ∧
    2 / ((3 : ℝ) + 1 / 2) < 1 ∧ (1 : ℝ) < 1 / (1 / 2) ∧
    |cycleProd 1 2 (fun i => -example42Cycle 3 (1 / 2) i)| = 1 ∧
    |1 - (|1 - 3 * (1 : ℝ)| * |1 - (1 / 2) * 1|)| = 0 ∧
    ∀ f : meshSet 1 → ℝ, ¬ IsFirstOrderNonhomHUS 1 (example42Lam 1 3 (1 / 2)) f := by
  obtain ⟨_, _, _, _, _, hn_prod⟩ := example42_sums_and_prods 1 3 (1 / 2)
  have hprod : |cycleProd 1 2 (fun i => -example42Cycle 3 (1 / 2) i)| = 1 := by
    rw [hn_prod]
    norm_num
  have hnot : ∀ f : meshSet 1 → ℝ, ¬ IsFirstOrderNonhomHUS 1 (example42Lam 1 3 (1 / 2)) f :=
    fun f => (example42_not_firstOrder_hus_of_abs_prod_eq_one zero_lt_one).2 f
      (by norm_num) (by norm_num) hprod
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hprod, by norm_num, hnot⟩

end

end Papers.arxiv_2303_10072
