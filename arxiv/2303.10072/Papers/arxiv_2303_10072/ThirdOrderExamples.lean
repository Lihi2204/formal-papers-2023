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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_10072.Defs
public import Papers.arxiv_2303_10072.FirstOrder
public import Papers.arxiv_2303_10072.ThirdOrder
public import Papers.arxiv_2303_10072.TwoCycleExamples

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Third-Order 2-Cycle Worked Example

Formalization of the third-order 2-cycle worked example in Section 5 (Example 5.6) of Anderson and
Onitsuka (`arXiv:2303.10072`), including the repaired 2-cycle coefficients $(p, q, r)$, closed
forms for $K_0(\lambda)$ and $K_0(-\lambda)$ across the five disjoint intervals of $h > 0$
(including $h = 2/(3\pi)$, removing the unnecessary source hypothesis $h \ne 2/(3\pi)$), the
repaired Hyers-Ulam stability constant $K = K_0(\lambda) K_0(-\lambda)^2$, and compiling
counterexamples for the odd-index coefficient $r(t)$, piecewise-interval / denominator-$\pi$
discrepancies, and the omitted exclusion $|e_{-\lambda}(2h)| = 1$ documented in
`Papers/arxiv_2303_10072/README.md` (`## Formalization Notes`).

All proofs use standard Lean axioms.

## Main declarations
- `Papers.arxiv_2303_10072.example56Cycle`, `example56Lam`: the 2-tuple $(\pi, 2\pi)$ and
  associated 2-cycle coefficient $\lambda(t) \in \{\pi, 2\pi\}$ on $\mathcal{H}$.
- `Papers.arxiv_2303_10072.example56_coeffs_isNCycle`: repaired 2-cycle coefficient formulas
  for $(p(t), q(t), r(t))$.
- `Papers.arxiv_2303_10072.example56_const0_pos`, `example56_const0_neg`: closed forms for
  $K_0(\lambda)$ and $K_0(-\lambda)$ (without requiring $h \ne 2/(3\pi)$).
- `Papers.arxiv_2303_10072.example56_hus_const`: repaired Hyers-Ulam stability constant across
  the five disjoint intervals of $h > 0$ (including $h = 2/(3\pi)$).
- `Papers.arxiv_2303_10072.example56_r_odd_counterexample`: counterexample for the odd-index
  coefficient $r(t)$ at $h = 1$.
- `Papers.arxiv_2303_10072.example56_const_intervals_counterexample`: counterexamples at
  $h = 3/(4\pi)$, $h = 5/(4\pi)$, $h = 3/(2\pi)$ (universally quantified over forcing terms), and
  $h = 2/\pi$ (missing denominator factor $\pi$ in branch 4 of $K$).

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072`), Section 5,
  Example 5.6 (lines 666–724).

## Formalization notes
See `Papers/arxiv_2303_10072/README.md` (`## Formalization Notes`) for the odd-index $r(t)$
coefficient discrepancy, the piecewise-interval and branch-4 denominator-$\pi$ discrepancies, and
the omitted-exclusion discrepancy verified by `example56_r_odd_counterexample` and
`example56_const_intervals_counterexample`.
-/

public section

namespace Papers.arxiv_2303_10072

noncomputable section

/-- The 2-tuple $(\pi, 2\pi)$ generating the third-order 2-cycle coefficient. -/
@[expose] def example56Cycle : Fin 2 → ℝ :=
  example42Cycle Real.pi (2 * Real.pi)

theorem example56Cycle_def : example56Cycle = example42Cycle Real.pi (2 * Real.pi) :=
  rfl

@[simp]
theorem example56Cycle_apply (i : Fin 2) :
    example56Cycle i = example42Cycle Real.pi (2 * Real.pi) i :=
  rfl

/-- The 2-cycle coefficient $\lambda(t) \in \{\pi, 2\pi\}$ on $\mathcal{H}$. -/
@[expose] def example56Lam (h : ℝ) (t : meshSet h) : ℝ :=
  example42Lam h Real.pi (2 * Real.pi) t

theorem example56Lam_def (h : ℝ) :
    example56Lam h = example42Lam h Real.pi (2 * Real.pi) :=
  rfl

@[simp]
theorem example56Lam_apply (h : ℝ) (t : meshSet h) :
    example56Lam h t = example42Lam h Real.pi (2 * Real.pi) t :=
  rfl

/-- Repaired 2-cycle coefficient formulas `(p(t), q(t), r(t))` for the third-order 2-cycle
equation (with $r(t) = 2\pi/h^2 - 2\pi^2/h - 4\pi^3$ for $t/h \equiv 1 \pmod 2$). -/
theorem example56_coeffs_isNCycle {h : ℝ} (hh : 0 < h) :
    IsNCycle h 2 (thirdOrderP1 h (example56Lam h)) (pairCycle Real.pi (2 * Real.pi)) ∧
    IsNCycle h 2 (thirdOrderQ1 h (example56Lam h))
      (pairCycle (-Real.pi / h - 2 * Real.pi ^ 2) (Real.pi / h - 2 * Real.pi ^ 2)) ∧
    IsNCycle h 2 (thirdOrderR1 h (example56Lam h))
      (pairCycle (-2 * Real.pi / h ^ 2 + Real.pi ^ 2 / h - 2 * Real.pi ^ 3)
        (2 * Real.pi / h ^ 2 - 2 * Real.pi ^ 2 / h - 4 * Real.pi ^ 3)) := by
  have hlam : IsNCycle h 2 (example56Lam h) (example42Cycle Real.pi (2 * Real.pi)) :=
    example42Lam_isNCycle hh Real.pi (2 * Real.pi)
  refine ⟨⟨by omega, fun k _ => ?_⟩, ⟨by omega, fun k _ => ?_⟩, ⟨by omega, fun k _ => ?_⟩⟩
  · rw [thirdOrderP1_def, stepMesh_meshPoint, stepMesh_meshPoint, Nat.add_assoc,
      hlam.2 (k + 2) (by omega)]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr
    · simp [hr, show (k + 2) % 2 = 0 by omega]
    · simp [hr, show (k + 2) % 2 = 1 by omega]
  · rw [thirdOrderQ1_def, stepMesh_meshPoint, stepMesh_meshPoint, stepMesh_meshPoint,
      fwdDiff_meshPoint, fwdDiff_meshPoint, show k + 1 + 1 = k + 2 by omega,
      show k + 2 + 1 = k + 3 by omega, hlam.2 (k + 1) (by omega),
      hlam.2 (k + 2) (by omega), hlam.2 (k + 3) (by omega)]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr <;>
    · simp only [hr, show (k + 1) % 2 = (1 - k % 2) by omega,
        show (k + 2) % 2 = k % 2 by omega, show (k + 3) % 2 = (1 - k % 2) by omega,
        Nat.sub_zero, Nat.sub_self, example42Cycle_apply, Fin.mk_zero, Fin.mk_one,
        pairCycle_zero, pairCycle_one]
      field_simp [hh.ne']
      ring
  · simp only [thirdOrderR1_def, fwdDiff2_def, stepMesh_meshPoint, fwdDiff_meshPoint]
    rw [show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
      hlam.2 k (by omega), hlam.2 (k + 1) (by omega), hlam.2 (k + 2) (by omega),
      hlam.2 (k + 3) (by omega)]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr <;>
    · simp only [hr, show (k + 1) % 2 = (1 - k % 2) by omega,
        show (k + 2) % 2 = k % 2 by omega, show (k + 3) % 2 = (1 - k % 2) by omega,
        Nat.sub_zero, Nat.sub_self, example42Cycle_apply, Fin.mk_zero, Fin.mk_one,
        pairCycle_zero, pairCycle_one]
      field_simp [hh.ne']
      ring

/-- Closed form for $K_0(\lambda) = \frac{2(1 + h\pi)}{\pi(3 + 2h\pi)}$ of the $(\pi, 2\pi)$
2-cycle. -/
theorem example56_const0_pos {h : ℝ} (hh : 0 < h) :
    hyersUlamConst0 h 2 (by omega) example56Cycle =
      2 * (1 + h * Real.pi) / (Real.pi * (3 + 2 * h * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hB : 0 < 2 * Real.pi := by linarith
  have hAB : Real.pi ≤ 2 * Real.pi := by linarith
  obtain ⟨hS0, _, _, _, hp_prod, _⟩ := example42_sums_and_prods h Real.pi (2 * Real.pi)
  rw [hyersUlamConst0_def, example56Cycle_def, hp_prod,
    example42_maxCycleSum_pos hh hpi hB, hS0]
  simp only [hAB, ↓reduceIte]
  have hp1 : |1 + Real.pi * h| = 1 + Real.pi * h := abs_of_pos (by nlinarith)
  have hp2 : |1 + 2 * Real.pi * h| = 1 + 2 * Real.pi * h := abs_of_pos (by nlinarith)
  have hprod_pos : 0 < (1 + Real.pi * h) * (1 + 2 * Real.pi * h) := by positivity
  have hden_eq : |1 - (1 + Real.pi * h) * (1 + 2 * Real.pi * h)| =
      h * Real.pi * (3 + 2 * h * Real.pi) := by
    rw [abs_of_neg (by nlinarith [mul_pos hpi hh])]; ring
  have hp_ne : h * Real.pi * (3 + 2 * h * Real.pi) ≠ 0 := by positivity
  rw [hp1, hp2, abs_of_pos hprod_pos, hden_eq,
    cancel_two_cycle_S0 (by nlinarith) (by nlinarith) hp_ne]
  field_simp [hpi.ne', (by nlinarith : 3 + 2 * h * Real.pi ≠ 0)]
  ring

/-- Repaired closed form for $K_0(-\lambda)$ across the five disjoint intervals of $h > 0$
separated by $\frac{1}{2\pi} < \frac{2}{3\pi} < \frac{1}{\pi} < \frac{3}{2\pi}$
(covering $h = \frac{2}{3\pi}$, where branches 2 and 3 agree). -/
theorem example56_const0_neg {h : ℝ} (hh : 0 < h)
    (hh1 : h ≠ 1 / (2 * Real.pi))
    (hh3 : h ≠ 1 / Real.pi) (hh4 : h ≠ 3 / (2 * Real.pi)) :
    hyersUlamConst0 h 2 (by omega) (fun i => -example56Cycle i) =
      if h < 1 / (2 * Real.pi) then
        (2 - h * Real.pi) / (Real.pi * (3 - 2 * h * Real.pi))
      else if h < 2 / (3 * Real.pi) then
        h * (2 - h * Real.pi) / (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2)
      else if h < 1 / Real.pi then
        2 * h ^ 2 * Real.pi / (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2)
      else if h < 3 / (2 * Real.pi) then
        2 * h / (3 - 2 * h * Real.pi)
      else
        2 * h / (2 * h * Real.pi - 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hA1 : Real.pi ≠ 1 / h := fun heq =>
    hh3 ((eq_div_iff hpi.ne').mpr (by linarith [(eq_div_iff hh.ne').mp heq]))
  have hB1 : 2 * Real.pi ≠ 1 / h := fun heq =>
    hh1 ((eq_div_iff h2pi.ne').mpr (by linarith [(eq_div_iff hh.ne').mp heq]))
  have h2AB : 2 / (Real.pi + 2 * Real.pi) = 2 / (3 * Real.pi) := by ring
  obtain ⟨_, _, hS0, hS1, _, hn_prod⟩ := example42_sums_and_prods h Real.pi (2 * Real.pi)
  rw [hyersUlamConst0_def, example56Cycle_def, hn_prod,
    example42_maxCycleSum_neg hh hpi h2pi hA1 hB1, h2AB, hS0, hS1, abs_mul]
  have hcond_iff :
      ((Real.pi < 2 * Real.pi ∧ 2 / (3 * Real.pi) < h) ∨
        (2 * Real.pi < Real.pi ∧ h < 2 / (3 * Real.pi))) ↔ 2 / (3 * Real.pi) < h :=
    ⟨fun h' => h'.elim (fun ⟨_, hgt⟩ => hgt) (fun ⟨hlt, _⟩ => by linarith),
      fun hgt => Or.inl ⟨by linarith, hgt⟩⟩
  simp only [hcond_iff]
  by_cases h1 : h < 1 / (2 * Real.pi)
  · have hlt2 : h < 2 / (3 * Real.pi) :=
      lt_trans h1 (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
    simp only [h1, not_lt.mpr hlt2.le, ↓reduceIte]
    have hlt_2pi : 2 * Real.pi * h < 1 := by
      linarith [(lt_div_iff₀ h2pi).mp h1, show 2 * Real.pi * h = h * (2 * Real.pi) by ring]
    have h1_pos : 0 < 1 - Real.pi * h := by nlinarith
    have h2_pos : 0 < 1 - 2 * Real.pi * h := by linarith
    have h3_gt : 0 < 3 - 2 * h * Real.pi := by linarith
    have hp_pos : 0 < 1 - (1 - Real.pi * h) * (1 - 2 * Real.pi * h) := by
      have : 1 - (1 - Real.pi * h) * (1 - 2 * Real.pi * h) =
          h * Real.pi * (3 - 2 * h * Real.pi) := by ring
      rw [this]; positivity
    have hpm : |1 - (|1 - Real.pi * h| * |1 - 2 * Real.pi * h|)| =
        h * Real.pi * (3 - 2 * h * Real.pi) := by
      rw [abs_of_pos h1_pos, abs_of_pos h2_pos, abs_of_pos hp_pos]; ring
    have hp_ne : h * Real.pi * (3 - 2 * h * Real.pi) ≠ 0 := by positivity
    rw [hpm, abs_of_pos h1_pos, abs_of_pos h2_pos,
      cancel_two_cycle_S1 h1_pos.ne' h2_pos.ne' hp_ne]
    field_simp [hpi.ne', h3_gt.ne']; ring
  · have hh_gt1 : 1 / (2 * Real.pi) < h := lt_of_le_of_ne (not_lt.mp h1) hh1.symm
    have hgt_2pi : 1 < 2 * Real.pi * h := by
      linarith [(div_lt_iff₀ h2pi).mp hh_gt1, show 2 * Real.pi * h = h * (2 * Real.pi) by ring]
    have h2m : |1 - 2 * Real.pi * h| = 2 * Real.pi * h - 1 := by
      rw [abs_of_neg (by linarith)]; ring
    by_cases h3 : h < 1 / Real.pi
    · have hlt_pi : Real.pi * h < 1 := by
        linarith [(lt_div_iff₀ hpi).mp h3, show Real.pi * h = h * Real.pi by ring]
      have h1_pos : 0 < 1 - Real.pi * h := by linarith
      have hprod_eq : |1 - Real.pi * h| * |1 - 2 * Real.pi * h| =
          (1 - Real.pi * h) * (2 * Real.pi * h - 1) := by rw [abs_of_pos h1_pos, h2m]
      have hden_pos : 0 < 1 - |1 - Real.pi * h| * |1 - 2 * Real.pi * h| := by
        rw [hprod_eq]; nlinarith [sq_nonneg (2 * h * Real.pi - 3 / 2)]
      have hpm : |1 - (|1 - Real.pi * h| * |1 - 2 * Real.pi * h|)| =
          2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2 := by
        rw [abs_of_pos hden_pos, hprod_eq]; ring
      have hquad : 0 < 2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2 := by linarith
      by_cases h2 : h < 2 / (3 * Real.pi)
      · simp only [h1, h2, not_lt.mpr h2.le, ↓reduceIte]
        rw [hpm, abs_of_pos h1_pos, h2m,
          cancel_two_cycle_S1 h1_pos.ne' (by linarith) hquad.ne']
        ring
      · rcases eq_or_lt_of_le (not_lt.mp h2) with heq2 | hh_gt2
        · have hnotgt2 : ¬ 2 / (3 * Real.pi) < h := not_lt.mpr heq2.symm.le
          simp only [h1, h2, h3, hnotgt2, ↓reduceIte]
          rw [hpm, abs_of_pos h1_pos, h2m,
            cancel_two_cycle_S1 h1_pos.ne' (by linarith) hquad.ne']
          have h3hpi : 3 * h * Real.pi = 2 := by
            rw [← heq2]; field_simp [hpi.ne']
          congr 1
          calc
            h * ((1 - Real.pi * h) + 1) = h * (2 - h * Real.pi) := by ring
            _ = h * (3 * h * Real.pi - h * Real.pi) := by rw [h3hpi]
            _ = 2 * h ^ 2 * Real.pi := by ring
        · simp only [h1, h2, h3, hh_gt2, ↓reduceIte]
          rw [hpm, abs_of_pos h1_pos, h2m,
            cancel_two_cycle_S0 h1_pos.ne' (by linarith) hquad.ne']
          ring
    · have hh_gt3 : 1 / Real.pi < h := lt_of_le_of_ne (not_lt.mp h3) hh3.symm
      have hh_gt2 : 2 / (3 * Real.pi) < h :=
        lt_trans (by rw [div_lt_div_iff₀ (by positivity) hpi]; linarith) hh_gt3
      have h2 : ¬ h < 2 / (3 * Real.pi) := not_lt.mpr hh_gt2.le
      have hgt_pi : 1 < Real.pi * h := by
        linarith [(div_lt_iff₀ hpi).mp hh_gt3, show Real.pi * h = h * Real.pi by ring]
      have h1m : |1 - Real.pi * h| = Real.pi * h - 1 := by
        rw [abs_of_neg (by linarith)]; ring
      have hprod_eq : |1 - Real.pi * h| * |1 - 2 * Real.pi * h| =
          (Real.pi * h - 1) * (2 * Real.pi * h - 1) := by rw [h1m, h2m]
      by_cases h4 : h < 3 / (2 * Real.pi)
      · simp only [h1, h2, h3, h4, hh_gt2, ↓reduceIte]
        have h3_gt : 0 < 3 - 2 * h * Real.pi := by
          linarith [(lt_div_iff₀ h2pi).mp h4, show 2 * Real.pi * h = h * (2 * Real.pi) by ring]
        have hpm : |1 - (|1 - Real.pi * h| * |1 - 2 * Real.pi * h|)| =
            h * Real.pi * (3 - 2 * h * Real.pi) := by
          rw [abs_of_pos (by rw [hprod_eq]; nlinarith), hprod_eq]; ring
        have hp_ne : h * Real.pi * (3 - 2 * h * Real.pi) ≠ 0 := by positivity
        rw [hpm, h1m, h2m, cancel_two_cycle_S0 (by linarith) (by linarith) hp_ne]
        field_simp [hpi.ne', h3_gt.ne']; ring
      · have hh_gt4 : 3 / (2 * Real.pi) < h := lt_of_le_of_ne (not_lt.mp h4) hh4.symm
        simp only [h1, h2, h3, h4, hh_gt2, ↓reduceIte]
        have h3_lt : 0 < 2 * h * Real.pi - 3 := by
          linarith [(div_lt_iff₀ h2pi).mp hh_gt4, show 2 * Real.pi * h = h * (2 * Real.pi) by ring]
        have hpm : |1 - (|1 - Real.pi * h| * |1 - 2 * Real.pi * h|)| =
            h * Real.pi * (2 * h * Real.pi - 3) := by
          rw [abs_of_neg (by rw [hprod_eq]; nlinarith), hprod_eq]; ring
        have hp_ne : h * Real.pi * (2 * h * Real.pi - 3) ≠ 0 := by positivity
        rw [hpm, h1m, h2m, cancel_two_cycle_S0 (by linarith) (by linarith) hp_ne]
        field_simp [hpi.ne', h3_lt.ne']; ring

/-- Repaired Hyers-Ulam stability constant for the third-order $(\pi, 2\pi)$ 2-cycle equation
across the five disjoint intervals of $h > 0$ (covering $h = \frac{2}{3\pi}$). -/
theorem example56_hus_const {h : ℝ} (hh : 0 < h)
    (hh1 : h ≠ 1 / (2 * Real.pi))
    (hh3 : h ≠ 1 / Real.pi) (hh4 : h ≠ 3 / (2 * Real.pi)) :
    IsThirdOrderHUSConst h
      (thirdOrderP1 h (example56Lam h))
      (thirdOrderQ1 h (example56Lam h))
      (thirdOrderR1 h (example56Lam h))
      (if h < 1 / (2 * Real.pi) then
        2 * (1 + h * Real.pi) * (2 - h * Real.pi) ^ 2 /
          (Real.pi ^ 3 * (3 + 2 * h * Real.pi) * (3 - 2 * h * Real.pi) ^ 2)
      else if h < 2 / (3 * Real.pi) then
        2 * h ^ 2 * (1 + h * Real.pi) * (2 - h * Real.pi) ^ 2 /
          (Real.pi * (3 + 2 * h * Real.pi) * (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2) ^ 2)
      else if h < 1 / Real.pi then
        8 * h ^ 4 * Real.pi * (1 + h * Real.pi) /
          ((3 + 2 * h * Real.pi) * (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2) ^ 2)
      else if h < 3 / (2 * Real.pi) then
        8 * h ^ 2 * (1 + h * Real.pi) /
          (Real.pi * (3 + 2 * h * Real.pi) * (3 - 2 * h * Real.pi) ^ 2)
      else
        8 * h ^ 2 * (1 + h * Real.pi) /
          (Real.pi * (3 + 2 * h * Real.pi) * (2 * h * Real.pi - 3) ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : ∀ i : Fin 2, 1 + h * example56Cycle i ≠ 0 := by
    intro i; fin_cases i
    · simp only [example56Cycle_apply, example42Cycle_apply, Fin.mk_zero, pairCycle_zero]
      nlinarith
    · simp only [example56Cycle_apply, example42Cycle_apply, Fin.mk_one, pairCycle_one]
      nlinarith
  have hc_neg : ∀ i : Fin 2, 1 - h * example56Cycle i ≠ 0 := by
    intro i; fin_cases i
    · simp only [example56Cycle_apply, example42Cycle_apply, Fin.mk_zero, pairCycle_zero]
      intro heq; exact hh3 ((eq_div_iff hpi.ne').mpr (by linarith))
    · simp only [example56Cycle_apply, example42Cycle_apply, Fin.mk_one, pairCycle_one]
      intro heq
      exact hh1 ((eq_div_iff (by positivity : (0 : ℝ) < 2 * Real.pi).ne').mpr (by linarith))
  obtain ⟨_, _, _, _, hp_prod, hn_prod⟩ := example42_sums_and_prods h Real.pi (2 * Real.pi)
  have hne_pos : |cycleProd h 2 example56Cycle| ≠ 1 := by
    rw [example56Cycle_def, hp_prod, abs_of_pos (by positivity)]
    intro heq; nlinarith [sq_pos_of_pos hh, sq_pos_of_pos hpi]
  have hne_neg : |cycleProd h 2 (fun i => -example56Cycle i)| ≠ 1 := by
    rw [example56Cycle_def, hn_prod]
    intro heq
    rcases (abs_eq zero_le_one).mp heq with h1 | hm1
    · have hfac : h * Real.pi * (2 * h * Real.pi - 3) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h3
      · rcases mul_eq_zero.mp h0 with h0' | hpi0
        · linarith
        · exact hpi.ne' hpi0
      · exact hh4 ((eq_div_iff (by positivity : (0 : ℝ) < 2 * Real.pi).ne').mpr (by linarith))
    · nlinarith [sq_nonneg (2 * h * Real.pi - 3 / 2)]
  have hmain := thirdOrder1_hus_const hh
    (example42Lam_isNCycle hh Real.pi (2 * Real.pi)) hc_pos hc_neg hne_pos hne_neg
  have hKeq :
      hyersUlamConst0 h 2 (by omega) example56Cycle *
          hyersUlamConst0 h 2 (by omega) (fun i => -example56Cycle i) ^ 2 =
        if h < 1 / (2 * Real.pi) then
          2 * (1 + h * Real.pi) * (2 - h * Real.pi) ^ 2 /
            (Real.pi ^ 3 * (3 + 2 * h * Real.pi) * (3 - 2 * h * Real.pi) ^ 2)
        else if h < 2 / (3 * Real.pi) then
          2 * h ^ 2 * (1 + h * Real.pi) * (2 - h * Real.pi) ^ 2 /
            (Real.pi * (3 + 2 * h * Real.pi) * (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2) ^ 2)
        else if h < 1 / Real.pi then
          8 * h ^ 4 * Real.pi * (1 + h * Real.pi) /
            ((3 + 2 * h * Real.pi) * (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2) ^ 2)
        else if h < 3 / (2 * Real.pi) then
          8 * h ^ 2 * (1 + h * Real.pi) /
            (Real.pi * (3 + 2 * h * Real.pi) * (3 - 2 * h * Real.pi) ^ 2)
        else
          8 * h ^ 2 * (1 + h * Real.pi) /
            (Real.pi * (3 + 2 * h * Real.pi) * (2 * h * Real.pi - 3) ^ 2) := by
    rw [example56_const0_pos hh, example56_const0_neg hh hh1 hh3 hh4]
    split_ifs <;> field_simp [hpi.ne'] <;> ring
  rw [← hKeq]
  exact hmain

/-! ### Compiling Counterexamples for Source Discrepancies -/

/-- Counterexample for the odd-index coefficient $r(t)$: at $h = 1$,
$r(h) = 2\pi - 2\pi^2 - 4\pi^3 \ne 4\pi - 2\pi^2 - 4\pi^3$. -/
theorem example56_r_odd_counterexample :
    thirdOrderR1 1 (example56Lam 1) (meshPoint 1 1) =
      2 * Real.pi - 2 * Real.pi ^ 2 - 4 * Real.pi ^ 3 ∧
    thirdOrderR1 1 (example56Lam 1) (meshPoint 1 1) ≠
      4 * Real.pi - 2 * Real.pi ^ 2 - 4 * Real.pi ^ 3 := by
  obtain ⟨_, _, hr⟩ := example56_coeffs_isNCycle zero_lt_one
  have hval := hr.2 1 (by omega)
  simp only [Nat.one_mod, Fin.mk_one, pairCycle_one] at hval
  have hsimp : 2 * Real.pi / 1 ^ 2 - 2 * Real.pi ^ 2 / 1 - 4 * Real.pi ^ 3 =
      2 * Real.pi - 2 * Real.pi ^ 2 - 4 * Real.pi ^ 3 := by ring
  rw [hsimp] at hval
  exact ⟨hval, fun heq => Real.pi_ne_zero (by linarith)⟩

private theorem example56_const0_neg_rat {r : ℚ} (hr0 : 0 < r)
    (hr1 : r ≠ 1 / 2) (hr3 : r ≠ 1) (hr4 : r ≠ 3 / 2) :
    let h := (r : ℝ) / Real.pi
    hyersUlamConst0 h 2 (by omega) (fun i => -example56Cycle i) =
      if r < 1 / 2 then (2 - h * Real.pi) / (Real.pi * (3 - 2 * h * Real.pi))
      else if r < 2 / 3 then
        h * (2 - h * Real.pi) / (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2)
      else if r < 1 then
        2 * h ^ 2 * Real.pi / (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2)
      else if r < 3 / 2 then 2 * h / (3 - 2 * h * Real.pi)
      else 2 * h / (2 * h * Real.pi - 3) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hh : 0 < (r : ℝ) / Real.pi := div_pos (by exact_mod_cast hr0) hpi
  have h_cmp : ∀ q : ℚ, ((r : ℝ) / Real.pi < (q : ℝ) / Real.pi ↔ r < q) := fun q => by
    rw [div_lt_div_iff_of_pos_right hpi]; exact_mod_cast Iff.rfl
  have h_ne : ∀ q : ℚ, r ≠ q → (r : ℝ) / Real.pi ≠ (q : ℝ) / Real.pi := fun q hne heq =>
    hne (by exact_mod_cast (div_left_inj₀ hpi.ne').mp heq)
  rw [example56_const0_neg hh
    (by convert h_ne (1 / 2) hr1 using 1; push_cast; ring)
    (by convert h_ne 1 hr3 using 1; push_cast; ring)
    (by convert h_ne (3 / 2) hr4 using 1; push_cast; ring)]
  have hc1 : ((r : ℝ) / Real.pi < 1 / (2 * Real.pi)) ↔ r < 1 / 2 := by
    convert h_cmp (1 / 2) using 2; push_cast; ring
  have hc2 : ((r : ℝ) / Real.pi < 2 / (3 * Real.pi)) ↔ r < 2 / 3 := by
    convert h_cmp (2 / 3) using 2; push_cast; ring
  have hc3 : ((r : ℝ) / Real.pi < 1 / Real.pi) ↔ r < 1 := by
    convert h_cmp 1 using 2; push_cast; ring
  have hc4 : ((r : ℝ) / Real.pi < 3 / (2 * Real.pi)) ↔ r < 3 / 2 := by
    convert h_cmp (3 / 2) using 2; push_cast; ring
  simp only [hc1, hc2, hc3, hc4]

/-- Counterexamples for the piecewise-interval, denominator-$\pi$, and omitted-exclusion
discrepancies:
- at $h = 3/(4\pi) \in (2/(3\pi), 1/\pi)$, both $K_0(-\lambda)$ and
  $K = K_0(\lambda) K_0(-\lambda)^2$ disagree with the printed formulas on $(1/(2\pi), 1/\pi)$;
- at $h = 5/(4\pi) \in (1/\pi, 3/(2\pi))$, both $K_0(-\lambda)$ and
  $K = K_0(\lambda) K_0(-\lambda)^2$ disagree with the printed formulas on $(1/\pi, 3/(2\pi))$;
- at $h = 3/(2\pi) \in (2/(3\pi), \infty)$, $|e_{-\lambda}(2h)| = 1$ and the non-homogeneous
  first-order factor equation is not Hyers-Ulam stable for any forcing term $f$;
- at $h = 2/\pi \in (3/(2\pi), \infty)$, the printed branch-4 formula for $K$ (omitting $\pi$ in
  the denominator) disagrees with $K_0(\lambda) K_0(-\lambda)^2$. -/
theorem example56_const_intervals_counterexample :
    (let h := 3 / (4 * Real.pi)
     let kPos := hyersUlamConst0 h 2 (by omega) example56Cycle
     let kNeg := hyersUlamConst0 h 2 (by omega) (fun i => -example56Cycle i)
     let printedKNeg := h * (2 - h * Real.pi) / (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2)
     let printedK :=
       2 * h ^ 2 * (1 + h * Real.pi) * (2 - h * Real.pi) ^ 2 /
         (Real.pi * (3 + 2 * h * Real.pi) * (2 * h ^ 2 * Real.pi ^ 2 - 3 * h * Real.pi + 2) ^ 2)
     kNeg = 9 / (7 * Real.pi) ∧ printedKNeg = 15 / (14 * Real.pi) ∧ kNeg ≠ printedKNeg ∧
     kPos * kNeg ^ 2 = 9 / (7 * Real.pi ^ 3) ∧ printedK = 25 / (28 * Real.pi ^ 3) ∧
     kPos * kNeg ^ 2 ≠ printedK) ∧
    (let h := 5 / (4 * Real.pi)
     let kPos := hyersUlamConst0 h 2 (by omega) example56Cycle
     let kNeg := hyersUlamConst0 h 2 (by omega) (fun i => -example56Cycle i)
     let printedKNeg := (2 - h * Real.pi) / (Real.pi * (3 - 2 * h * Real.pi))
     let printedK :=
       2 * (1 + h * Real.pi) * (2 - h * Real.pi) ^ 2 /
         (Real.pi ^ 3 * (3 + 2 * h * Real.pi) * (3 - 2 * h * Real.pi) ^ 2)
     kNeg = 5 / Real.pi ∧ printedKNeg = 3 / (2 * Real.pi) ∧ kNeg ≠ printedKNeg ∧
     kPos * kNeg ^ 2 = 225 / (11 * Real.pi ^ 3) ∧ printedK = 81 / (44 * Real.pi ^ 3) ∧
     kPos * kNeg ^ 2 ≠ printedK) ∧
    (|cycleProd (3 / (2 * Real.pi)) 2 (fun i => -example56Cycle i)| = 1 ∧
     ∀ f : meshSet (3 / (2 * Real.pi)) → ℝ,
       ¬ IsFirstOrderNonhomHUS (3 / (2 * Real.pi)) (example56Lam (3 / (2 * Real.pi))) f) ∧
    (let h := 2 / Real.pi
     let kPos := hyersUlamConst0 h 2 (by omega) example56Cycle
     let kNeg := hyersUlamConst0 h 2 (by omega) (fun i => -example56Cycle i)
     let printedK4 :=
       8 * h ^ 2 * (1 + h * Real.pi) / ((3 + 2 * h * Real.pi) * (3 - 2 * h * Real.pi) ^ 2)
     kPos * kNeg ^ 2 = 96 / (7 * Real.pi ^ 3) ∧ printedK4 = 96 / (7 * Real.pi ^ 2) ∧
     kPos * kNeg ^ 2 ≠ printedK4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hpos : hyersUlamConst0 (3 / (4 * Real.pi)) 2 (by omega) example56Cycle =
        7 / (9 * Real.pi) := by
      rw [example56_const0_pos (by positivity)]; field_simp [hpi_ne]; ring
    have hneg : hyersUlamConst0 (3 / (4 * Real.pi)) 2 (by omega) (fun i => -example56Cycle i) =
        9 / (7 * Real.pi) := by
      have hval := example56_const0_neg_rat (r := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      dsimp only at hval; norm_num at hval; rw [div_div] at hval
      simp only [example56Cycle_apply, example42Cycle_apply]; rw [hval]
      field_simp [hpi_ne]; ring
    have hpNeg : (3 / (4 * Real.pi)) * (2 - 3 / (4 * Real.pi) * Real.pi) /
        (2 * (3 / (4 * Real.pi)) ^ 2 * Real.pi ^ 2 - 3 * (3 / (4 * Real.pi)) * Real.pi + 2) =
        15 / (14 * Real.pi) := by field_simp [hpi_ne]; ring
    have hpK : 2 * (3 / (4 * Real.pi)) ^ 2 * (1 + 3 / (4 * Real.pi) * Real.pi) *
        (2 - 3 / (4 * Real.pi) * Real.pi) ^ 2 /
        (Real.pi * (3 + 2 * (3 / (4 * Real.pi)) * Real.pi) *
          (2 * (3 / (4 * Real.pi)) ^ 2 * Real.pi ^ 2 -
            3 * (3 / (4 * Real.pi)) * Real.pi + 2) ^ 2) =
        25 / (28 * Real.pi ^ 3) := by field_simp [hpi_ne]; ring
    have hK : hyersUlamConst0 (3 / (4 * Real.pi)) 2 (by omega) example56Cycle *
        hyersUlamConst0 (3 / (4 * Real.pi)) 2 (by omega) (fun i => -example56Cycle i) ^ 2 =
        9 / (7 * Real.pi ^ 3) := by rw [hpos, hneg]; field_simp [hpi_ne]
    refine ⟨hneg, hpNeg, ?_, hK, hpK, ?_⟩
    · rw [hneg, hpNeg]; intro heq; field_simp [hpi_ne] at heq; linarith
    · rw [hK, hpK]; intro heq; field_simp [hpi_ne] at heq; linarith
  · dsimp only
    have hpos : hyersUlamConst0 (5 / (4 * Real.pi)) 2 (by omega) example56Cycle =
        9 / (11 * Real.pi) := by
      rw [example56_const0_pos (by positivity)]; field_simp [hpi_ne]; ring
    have hneg : hyersUlamConst0 (5 / (4 * Real.pi)) 2 (by omega) (fun i => -example56Cycle i) =
        5 / Real.pi := by
      have hval := example56_const0_neg_rat (r := 5 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      dsimp only at hval; norm_num at hval; rw [div_div] at hval
      simp only [example56Cycle_apply, example42Cycle_apply]; rw [hval]
      field_simp [hpi_ne]; ring
    have hpNeg : (2 - 5 / (4 * Real.pi) * Real.pi) /
        (Real.pi * (3 - 2 * (5 / (4 * Real.pi)) * Real.pi)) =
        3 / (2 * Real.pi) := by field_simp [hpi_ne]; ring
    have hpK : 2 * (1 + 5 / (4 * Real.pi) * Real.pi) * (2 - 5 / (4 * Real.pi) * Real.pi) ^ 2 /
        (Real.pi ^ 3 * (3 + 2 * (5 / (4 * Real.pi)) * Real.pi) *
          (3 - 2 * (5 / (4 * Real.pi)) * Real.pi) ^ 2) =
        81 / (44 * Real.pi ^ 3) := by field_simp [hpi_ne]; ring
    have hK : hyersUlamConst0 (5 / (4 * Real.pi)) 2 (by omega) example56Cycle *
        hyersUlamConst0 (5 / (4 * Real.pi)) 2 (by omega) (fun i => -example56Cycle i) ^ 2 =
        225 / (11 * Real.pi ^ 3) := by rw [hpos, hneg]; field_simp [hpi_ne]; ring
    refine ⟨hneg, hpNeg, ?_, hK, hpK, ?_⟩
    · rw [hneg, hpNeg]; intro heq; field_simp [hpi_ne] at heq; linarith
    · rw [hK, hpK]; intro heq; field_simp [hpi_ne] at heq; linarith
  · have hh : (0 : ℝ) < 3 / (2 * Real.pi) := by positivity
    obtain ⟨_, _, _, _, _, hn_prod⟩ :=
      example42_sums_and_prods (3 / (2 * Real.pi)) Real.pi (2 * Real.pi)
    have hprod : |cycleProd (3 / (2 * Real.pi)) 2 (fun i => -example56Cycle i)| = 1 := by
      rw [example56Cycle_def, hn_prod]
      have hval : (1 - Real.pi * (3 / (2 * Real.pi))) *
          (1 - 2 * Real.pi * (3 / (2 * Real.pi))) = 1 := by field_simp [hpi_ne]; ring
      rw [hval, abs_one]
    have hA : 1 - 3 / (2 * Real.pi) * Real.pi ≠ 0 := by
      intro heq; field_simp [hpi_ne] at heq; linarith
    have hB : 1 - 3 / (2 * Real.pi) * (2 * Real.pi) ≠ 0 := by
      intro heq; field_simp [hpi_ne] at heq; linarith
    exact ⟨hprod,
      fun f => (example42_not_firstOrder_hus_of_abs_prod_eq_one hh).2 f hA hB hprod⟩
  · dsimp only
    have hpos : hyersUlamConst0 (2 / Real.pi) 2 (by omega) example56Cycle =
        6 / (7 * Real.pi) := by
      rw [example56_const0_pos (by positivity)]
      have hpi2 : 2 / Real.pi * Real.pi = 2 := div_mul_cancel₀ 2 hpi_ne
      have hpi4 : 2 * (2 / Real.pi) * Real.pi = 4 := by rw [mul_assoc, hpi2]; norm_num
      rw [hpi2, hpi4]; ring
    have hneg : hyersUlamConst0 (2 / Real.pi) 2 (by omega) (fun i => -example56Cycle i) =
        4 / Real.pi := by
      have hval := example56_const0_neg_rat (r := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      dsimp only at hval
      norm_num at hval
      simp only [example56Cycle_apply, example42Cycle_apply]
      rw [hval]
      have hden : 2 * (2 / Real.pi) * Real.pi - 3 = 1 := by
        rw [mul_assoc, div_mul_cancel₀ _ hpi_ne]; norm_num
      rw [hden]; ring
    have hK : hyersUlamConst0 (2 / Real.pi) 2 (by omega) example56Cycle *
        hyersUlamConst0 (2 / Real.pi) 2 (by omega) (fun i => -example56Cycle i) ^ 2 =
        96 / (7 * Real.pi ^ 3) := by
      rw [hpos, hneg]; ring
    have hpK4 : 8 * (2 / Real.pi) ^ 2 * (1 + 2 / Real.pi * Real.pi) /
        ((3 + 2 * (2 / Real.pi) * Real.pi) * (3 - 2 * (2 / Real.pi) * Real.pi) ^ 2) =
        96 / (7 * Real.pi ^ 2) := by
      have hpi2 : 2 / Real.pi * Real.pi = 2 := div_mul_cancel₀ 2 hpi_ne
      have hpi4 : 2 * (2 / Real.pi) * Real.pi = 4 := by rw [mul_assoc, hpi2]; norm_num
      rw [hpi2, hpi4]; ring
    refine ⟨hK, hpK4, ?_⟩
    rw [hK, hpK4]
    intro heq
    have h96 : (96 : ℝ) = 96 * Real.pi := by
      calc (96 : ℝ)
        _ = (96 / (7 * Real.pi ^ 3)) * (7 * Real.pi ^ 3) := by field_simp [hpi_ne]
        _ = (96 / (7 * Real.pi ^ 2)) * (7 * Real.pi ^ 3) := by rw [heq]
        _ = 96 * Real.pi := by field_simp [hpi_ne]
    linarith [Real.two_le_pi]

end

end Papers.arxiv_2303_10072
