module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.SixPointSmallA
public import Papers.arxiv_2307_15822.SixPointLinearizationBounds
public import Papers.arxiv_2307_15822.SixPointAnalyticRegions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2307_15822.SixPointLinearizationGrid

/-!
# Six-Point Critical Region (`a ≥ 9.6`) and `L`-Universal Optimality of `omega6Star`

Formalizes Section 5.3 of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the
Plane* (`arXiv:2307.15822v4`), establishing `g6Large a ≤ tildeFL a` across all subregions A, B, C,
D, and E of the critical region for `a ≥ 96 / 10`, unifying with Section 5.2 (`0 < a ≤ π²`) for all
`0 < a`, and proving `L`-universal optimality of `omega6Star` and every coset configuration of
`rotHexLattice ⧸ rectLatticeL`, proved under standard Lean axioms:

* Lemma `linearization1`: `g6Large a ≤ tildeFL a` on Region A
  `[-1, -√2 / 2] × [0, 1 / 2]` with equality if and only if `p = (-1, 1 / 2)`.
* Lemma `t1deriv`: strict inequality `g6Large a < tildeFL a` on Region B
  `[-√2 / 2, 1] × [0, 1 / 2]`.
* Lemma `gradientcomp`: `g6Large a ≤ tildeFL a` on Region C
  `[0, 1] × [-1 / 2, 0]` with equality if and only if `p = (1, -1 / 2)`.
* Lemma `linearization2`: strict inequality `g6Large a < tildeFL a` on
  Region D `[-√2 / 2, 0] × [-1 / 5, 0]`.
* Lemma `logderivprop`: strict inequality `g6Large a < tildeFL a` on
  Region E `([-1, 0] × [-1 / 2, -1 / 5]) ∪ ([-1, -√2 / 2] × [-1 / 2, 0])`.
* Full-square dominance `g6Large_le_tildeFL_large_a` (`a ≥ 96 / 10`) and `g6Large_le_tildeFL`
  (all `0 < a`), together with `L`-universal optimality theorems
  `isLatticeUniversallyOptimal_sixPoint` and `isLatticeUniversallyOptimal_omega6Star`.

## Source correspondence

Corresponds to Section 5.3 (`\label{linearization1}`, lines 1683–1821) of
`main.tex` (`arXiv:2307.15822v4`).

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`), Section 5.3:
* Line 1770 prints `D = [-\sqrt{2}/2, 0] \times [\frac{1}{5}, 0]`
  omitting the minus sign on `-1 / 5`; `linearization2_printed_interval_empty` notes that the
  printed second-coordinate interval `[1 / 5, 0]` is empty, while `linearization2` proves the
  intended inequality on `[-√2 / 2, 0] × [-1 / 5, 0]` (matching line 1773).
* Line 1811 prints `\partial L_2 / \partial t_1 = -\tilde{f}_1'' \tilde{f}_1 / (\tilde{f}_1')^2 - 1`
  with a spurious extra `- 1`, already recorded in `SixPointAnalyticRegions.lean`.
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Real Set

/-! ### 1. Region A (`[-1, -√2 / 2] × [0, 1 / 2]`): Lemma `linearization1` -/

private lemma six_pt_subrect_pos {d' d : ℝ} (hd'_nn : 0 ≤ d') (hdd : d' ≤ d) (hd_le : d ≤ 1 / 2)
    (has4 : ∀ p ∈ rectBdry (-1) (-Real.sqrt 2 / 2) d' d \
        {q ∈ rectBdry (-1) (-Real.sqrt 2 / 2) d' d | q.1 = -1 ∨ q.2 = d},
      ConvexOn ℝ (Set.Ici (96 / 10))
          (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a (-1) d p)) ∧
        0 ≤ tildeFT6 (96 / 10) p - g6StarPos (96 / 10) (-1) d p ∧
        ∃ d₀ ≥ 0, HasDerivAt
          (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarPos a (-1) d p)) d₀ (96 / 10))
    (hR'_le : ∀ b ≥ 96 / 10,
      ∀ p ∈ {q ∈ rectBdry (-1) (-Real.sqrt 2 / 2) d' d | q.1 = -1 ∨ q.2 = d},
        g6Large b p ≤ tildeFL b p) :
    (∀ b ≥ 96 / 10, ∀ p ∈ rectSet (-1) (-Real.sqrt 2 / 2) d' d, g6Large b p ≤ tildeFL b p) ∧
      ∀ b ≥ 96 / 10, ∀ p ∈ rectSet (-1) (-Real.sqrt 2 / 2) d' d,
        g6Large b p = tildeFL b p →
          p ∈ {q ∈ rectBdry (-1) (-Real.sqrt 2 / 2) d' d | q.1 = -1 ∨ q.2 = d} := by
  have hs2 := sqrt_two_bounds
  have hc_le : (-1 : ℝ) ≤ -Real.sqrt 2 / 2 := by linarith [hs2.2]
  have hrect_sub : ∀ {q : ℝ × ℝ}, q ∈ rectSet (-1) (-Real.sqrt 2 / 2) d' d →
      q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) 1 := fun ⟨hq1, hq2⟩ ↦
    ⟨⟨hq1.1, by linarith [hq1.2, hs2.1]⟩,
      ⟨by linarith [hq2.1, hd'_nn], by linarith [hq2.2, hd_le]⟩⟩
  have hrect_sq : ∀ {q : ℝ × ℝ}, q ∈ rectSet (-1) (-Real.sqrt 2 / 2) d' d →
      q ∈ rectSet (-1) 1 (-1) 1 := fun hq ↦
    ⟨(hrect_sub hq).1, ⟨by linarith [(hrect_sub hq).2.1], (hrect_sub hq).2.2⟩⟩
  have hll := linearizationlemma hc_le hdd
    (g := g6Large) (g_cd := fun b ↦ g6Linearized b (-1) d)
    (g_cd_star := fun b ↦ g6StarPos b (-1) d) (FT := tildeFT6) (F := tildeFL)
    (R' := {q ∈ rectBdry (-1) (-Real.sqrt 2 / 2) d' d | q.1 = -1 ∨ q.2 = d}) Subset.rfl
    (fun b hb q hq ↦
      ⟨(g6Large_le_g6Linearized hb hq).1,
        g6Linearized_le_g6StarPos hb (by norm_num) (le_trans hd'_nn hdd)
          (by linarith [hq.1.2, hs2.1]) (le_trans hd'_nn hq.2.1),
        (g6Large_le_g6Linearized hb hq).2⟩)
    (fun b hb q hq ↦ tildeFT6_le_tildeFL hb (hrect_sub hq).1 (hrect_sub hq).2)
    (fun b hb ↦ (contDiff_tildeFL_sub_g6Linearized (by linarith) (-1) d).of_le (by simp))
    (fun b hb q hq ↦ hessianDet_tildeFL_sub_g6Linearized_neg hb (-1) d
      (hrect_sq ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩))
    has4 hR'_le
  exact ⟨hll.1, fun b hb p hp heq ↦ hll.2.2 b hb
    (fun q hq ↦ tildeFT6_lt_tildeFL hb (hrect_sub hq.1.1).1 (hrect_sub hq.1.1).2) p hp heq⟩

/-- **Lemma `linearization1`**: for `a ≥ 96 / 10` and
`p ∈ [-1, -√2 / 2] × [0, 1 / 2]`, `g6Large a p ≤ tildeFL a p` with equality if and only if
`p = (-1, 1 / 2)`. -/
theorem linearization1 {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet (-1) (-Real.sqrt 2 / 2) 0 (1 / 2)) :
    g6Large a p ≤ tildeFL a p ∧ (g6Large a p = tildeFL a p ↔ p = (-1, 1 / 2)) := by
  have hR1 := six_pt_subrect_pos (d' := 1 / 4) (d := 1 / 2) (by norm_num) (by norm_num) le_rfl
    (fun _ hp ↦ has4_linearization1_upper hp) fun b hb q ⟨hq_bd, hq_or⟩ ↦ by
      have hb0 : 0 < b := by linarith
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      have hs2 := sqrt_two_bounds
      rcases hq_or with h1 | h2
      · rw [show q = (-1, q.2) from Prod.ext h1 rfl]
        exact (leftboundary hb0 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩).1
      · rw [show q = (q.1, 1 / 2) from Prod.ext rfl h2]
        exact (tildeFL_ge_g6Large_upper_strip hb0 (p := (q.1, 1 / 2))
          ⟨⟨hq1.1, by linarith [hq1.2, hs2.1]⟩, ⟨le_rfl, by norm_num⟩⟩).1
  have hR1_full : ∀ b ≥ 96 / 10, ∀ q ∈ rectSet (-1) (-Real.sqrt 2 / 2) (1 / 4) (1 / 2),
      g6Large b q ≤ tildeFL b q ∧ (g6Large b q = tildeFL b q ↔ q = (-1, 1 / 2)) := by
    intro b hb q hq
    refine ⟨hR1.1 b hb q hq, ⟨fun heq ↦ ?_, fun hq_eq ↦ by
      rw [hq_eq, g6Large_eval_neg_one_half (by linarith)]⟩⟩
    have hb0 : 0 < b := by linarith
    obtain ⟨hq_bd, hq_or⟩ := hR1.2 b hb q hq heq
    obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
    have hs2 := sqrt_two_bounds
    rcases hq_or with h1 | h2
    · rw [show q = (-1, q.2) from Prod.ext h1 rfl] at heq
      rcases (leftboundary hb0 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩).2.mp heq with
        hm1 | hh
      · linarith [hq2.1]
      · exact Prod.ext h1 hh
    · rw [show q = (q.1, 1 / 2) from Prod.ext rfl h2] at heq
      have hup := (tildeFL_ge_g6Large_upper_strip hb0 (p := (q.1, 1 / 2))
        ⟨⟨hq1.1, by linarith [hq1.2, hs2.1]⟩, ⟨le_rfl, by norm_num⟩⟩).2.mp heq
      exact Prod.ext (Prod.mk.inj hup).1 h2
  have hR2 := six_pt_subrect_pos (d' := 0) (d := 1 / 4) le_rfl (by norm_num) (by norm_num)
    (fun _ hp ↦ has4_linearization1_lower hp) fun b hb q ⟨hq_bd, hq_or⟩ ↦ by
      have hb0 : 0 < b := by linarith
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      rcases hq_or with h1 | h2
      · rw [show q = (-1, q.2) from Prod.ext h1 rfl]
        exact (leftboundary hb0 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩).1
      · exact (hR1_full b hb q ⟨hq1, ⟨h2.symm.le, by linarith [h2]⟩⟩).1
  have hR2_strict : ∀ b ≥ 96 / 10, ∀ q ∈ rectSet (-1) (-Real.sqrt 2 / 2) 0 (1 / 4),
      g6Large b q < tildeFL b q := fun b hb q hq ↦
    lt_of_le_of_ne (hR2.1 b hb q hq) fun heq ↦ by
      have hb0 : 0 < b := by linarith
      obtain ⟨hq_bd, hq_or⟩ := hR2.2 b hb q hq heq
      obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_bd.1
      rcases hq_or with h1 | h2
      · rw [show q = (-1, q.2) from Prod.ext h1 rfl] at heq
        rcases (leftboundary hb0 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩).2.mp heq with
          hm1 | hh <;> linarith [hq2.1, hq2.2]
      · have hq_eq := (hR1_full b hb q ⟨hq1, ⟨h2.symm.le, by linarith [h2]⟩⟩).2.mp heq
        have : q.2 = 1 / 2 := (Prod.mk.inj hq_eq).2
        linarith [h2]
  obtain ⟨hp1, hp2⟩ := mem_rectSet_iff.mp hp
  by_cases hp4 : 1 / 4 ≤ p.2
  · exact hR1_full a ha p ⟨hp1, ⟨hp4, hp2.2⟩⟩
  · have hlt := hR2_strict a ha p ⟨hp1, ⟨hp2.1, le_of_not_ge hp4⟩⟩
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun hp_eq ↦ by
      have : p.2 = 1 / 2 := (Prod.mk.inj hp_eq).2
      linarith⟩⟩

/-! ### 2. Region B (`[-√2 / 2, 1] × [0, 1 / 2]`): Lemma `t1deriv` -/

/-- **Lemma `t1deriv`**: for `a ≥ 96 / 10` and
`p ∈ [-√2 / 2, 1] × [0, 1 / 2]`, `g6Large a p < tildeFL a p`. -/
theorem t1deriv {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet (-Real.sqrt 2 / 2) 1 0 (1 / 2)) :
    g6Large a p < tildeFL a p := by
  have ha0 : 0 < a := by linarith
  have hs2 := sqrt_two_bounds
  obtain ⟨hp1, hp2⟩ := mem_rectSet_iff.mp hp
  have hs_mem : -Real.sqrt 2 / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
  have hleft_lt : g6Large a (-Real.sqrt 2 / 2, p.2) < tildeFL a (-Real.sqrt 2 / 2, p.2) := by
    have h1 := linearization1 ha (p := (-Real.sqrt 2 / 2, p.2)) ⟨⟨by linarith [hs2.2], le_rfl⟩, hp2⟩
    exact lt_of_le_of_ne h1.1 fun heq ↦ by
      have hfst : -Real.sqrt 2 / 2 = -1 := (Prod.mk.inj (h1.2.mp heq)).1
      linarith [hs2.2]
  rcases eq_or_lt_of_le hp1.1 with hs_eq | hs_lt
  · rw [show p = (-Real.sqrt 2 / 2, p.2) from Prod.ext hs_eq.symm rfl]; exact hleft_lt
  let φ : ℝ → ℝ := fun t₂ ↦ deriv (fun u₁ ↦ tildeFL a (u₁, t₂) - g6Large a (u₁, t₂))
    (-Real.sqrt 2 / 2)
  have hφ_eq : φ = fun t₂ ↦
      deriv (f1Large a) (-Real.sqrt 2 / 2) * f2Large a t₂ - (a10Large a + a02Large a * t₂) :=
    funext fun t₂ ↦ deriv_tildeFL_sub_g6Large_fst_eq ha0 (-Real.sqrt 2 / 2, t₂)
  let φ' : ℝ → ℝ := fun t₂ ↦
    deriv (f1Large a) (-Real.sqrt 2 / 2) * deriv (f2Large a) t₂ - a02Large a
  have hφ_cd : ContDiff ℝ ⊤ φ := by
    rw [hφ_eq]
    exact (contDiff_const.mul (contDiff_f2Large ha0)).sub
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hφ_deriv : ∀ t₂, HasDerivAt φ (φ' t₂) t₂ := fun t₂ ↦ by
    have h1 := ((contDiff_f2Large ha0).differentiable (by simp) t₂).hasDerivAt.const_mul
      (deriv (f1Large a) (-Real.sqrt 2 / 2))
    have h2 := ((hasDerivAt_const t₂ (a10Large a)).add
      ((hasDerivAt_id' t₂).const_mul (a02Large a))).congr_deriv (by ring)
    have hsub : HasDerivAt
        (fun s₂ ↦ deriv (f1Large a) (-Real.sqrt 2 / 2) * f2Large a s₂ -
          (a10Large a + a02Large a * s₂)) (φ' t₂) t₂ := h1.sub h2
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hφ_eq))
  have hφ'_deriv : ∀ t₂,
      HasDerivAt φ' (deriv (f1Large a) (-Real.sqrt 2 / 2) * iteratedDeriv 2 (f2Large a) t₂) t₂ :=
    fun t₂ ↦ by
      have hdf2 : Differentiable ℝ (deriv (f2Large a)) := by
        rw [f2Large_eq_f1Large_fun]
        exact (((contDiff_f1Large (by positivity : 0 < 3 * a)).of_le
          (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)
      have hd : HasDerivAt (deriv (f2Large a)) (iteratedDeriv 2 (f2Large a) t₂) t₂ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hdf2 t₂).hasDerivAt
      exact ((hd.const_mul (deriv (f1Large a) (-Real.sqrt 2 / 2))).sub
        (hasDerivAt_const t₂ (a02Large a))).congr_deriv (by ring)
  have hφ'_mono : StrictMonoOn φ' (Set.Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t₂ _ ↦ (hφ'_deriv t₂).continuousAt.continuousWithinAt)
      (fun t₂ _ ↦ (hφ'_deriv t₂).hasDerivWithinAt) fun t₂ ht₂ ↦ by
        rw [f2Large_eq_f1Large_fun]
        exact mul_pos (deriv_f1Large_pos ha0 hs_mem)
          (iteratedDeriv_f1Large_pos (by positivity) 2 (interior_subset ht₂))
  have hφ_nhalf_neg : φ (-1 / 2) < 0 := by
    let ψ : ℝ → ℝ := fun s₁ ↦ deriv (fun u₁ ↦ tildeFL a (u₁, -1 / 2) - g6Large a (u₁, -1 / 2)) s₁
    have hψ_eq : ψ = fun s₁ ↦
        deriv (f1Large a) s₁ * f2Large a (-1 / 2) - (a10Large a + a02Large a * (-1 / 2)) :=
      funext fun s₁ ↦ deriv_tildeFL_sub_g6Large_fst_eq ha0 (s₁, -1 / 2)
    have hψ_deriv : ∀ s₁, HasDerivAt ψ (iteratedDeriv 2 (f1Large a) s₁ * f2Large a (-1 / 2)) s₁ :=
      fun s₁ ↦ by
        have hdf1 : Differentiable ℝ (deriv (f1Large a)) :=
          (((contDiff_f1Large ha0).of_le
            (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)
        have hd : HasDerivAt (deriv (f1Large a)) (iteratedDeriv 2 (f1Large a) s₁) s₁ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
          exact (hdf1 s₁).hasDerivAt
        have hsub : HasDerivAt
            (fun u₁ ↦ deriv (f1Large a) u₁ * f2Large a (-1 / 2) -
              (a10Large a + a02Large a * (-1 / 2)))
            (iteratedDeriv 2 (f1Large a) s₁ * f2Large a (-1 / 2)) s₁ :=
          ((hd.mul_const (f2Large a (-1 / 2))).sub
            (hasDerivAt_const s₁ (a10Large a + a02Large a * (-1 / 2)))).congr_deriv (sub_zero _)
        exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hψ_eq))
    have hψ_mono : StrictMonoOn ψ (Set.Icc (-1 : ℝ) 1) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun s₁ _ ↦ (hψ_deriv s₁).continuousAt.continuousWithinAt)
        (fun s₁ _ ↦ (hψ_deriv s₁).hasDerivWithinAt) fun s₁ hs₁ ↦
          mul_pos (iteratedDeriv_f1Large_pos ha0 2 (interior_subset hs₁))
            (f2Large_pos ha0 (by norm_num))
    have hlt := hψ_mono hs_mem ⟨by norm_num, le_rfl⟩ (by linarith [hs2.1] : -Real.sqrt 2 / 2 < 1)
    exact lt_trans hlt (necConds ha0).2.2
  have hφ_zero_pos : 0 < φ 0 := deriv_tildeFL_sub_g6Large_fst_neg_sqrt2_zero_pos ha
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (-1 / 2 : ℝ) < 0)
    (fun t₂ _ ↦ (hφ_deriv t₂).continuousAt.continuousWithinAt) (fun t₂ _ ↦ hφ_deriv t₂)
  have hc_pos : 0 < φ' c := by
    rw [hslope]
    exact div_pos (by linarith) (by norm_num)
  have hφ_mono : StrictMonoOn φ (Set.Icc (0 : ℝ) (1 / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t₂ _ ↦ (hφ_deriv t₂).continuousAt.continuousWithinAt)
      (fun t₂ _ ↦ (hφ_deriv t₂).hasDerivWithinAt) fun t₂ ht₂ ↦ by
        have ht₂' := interior_subset ht₂
        have hlt := hφ'_mono ⟨by linarith [hc.1], by linarith [hc.2]⟩
          ⟨by linarith [ht₂'.1], by linarith [ht₂'.2]⟩ (lt_of_lt_of_le hc.2 ht₂'.1)
        linarith
  have hφ_p2_pos : 0 < φ p.2 :=
    lt_of_lt_of_le hφ_zero_pos (hφ_mono.monotoneOn ⟨le_rfl, by norm_num⟩ hp2 hp2.1)
  have htan := tangent_tildeFL_sub_g6Large_lt ha0 (t₂ := p.2) (s := -Real.sqrt 2 / 2) (x := p.1)
    ⟨by linarith [hp2.1], by linarith [hp2.2]⟩ hs_mem ⟨by linarith [hs2.2, hp1.1], hp1.2⟩
    hs_lt.ne'
  have hmul_pos : 0 < (p.1 - -Real.sqrt 2 / 2) * φ p.2 := mul_pos (sub_pos.mpr hs_lt) hφ_p2_pos
  have hgoal : g6Large a (p.1, p.2) < tildeFL a (p.1, p.2) := by
    dsimp only [φ] at hmul_pos
    linarith
  rwa [← Prod.mk.eta (p := p)] at hgoal

/-! ### 3. Region C (`[0, 1] × [-1 / 2, 0]`): Lemma `gradientcomp` -/

private lemma deriv_nonpos_of_isMaxOn_Icc_right {φ : ℝ → ℝ} {d x b : ℝ} (hxb : x < b)
    (hderiv : HasDerivAt φ d x) (hmax : ∀ y ∈ Set.Icc x b, φ y ≤ φ x) : d ≤ 0 := by
  by_contra! hd_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (hasDerivAt_iff_tendsto_slope.mp hderiv (Metric.ball_mem_nhds d (half_pos hd_pos)))
  let y := x + min (δ / 2) ((b - x) / 2)
  have hy_gt : x < y :=
    lt_add_of_pos_right x (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hxb)))
  have hy_le : y ≤ b := by dsimp only [y]; linarith [min_le_right (δ / 2) ((b - x) / 2)]
  have hy_ball : y ∈ Metric.ball x δ ∩ {x}ᶜ := by
    refine ⟨?_, hy_gt.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
    dsimp only [y]; linarith [min_le_left (δ / 2) ((b - x) / 2)]
  have hdist := hδ hy_ball
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, slope_def_field] at hdist
  have hslope_pos : 0 < (φ y - φ x) / (y - x) := by linarith [(abs_lt.mp hdist).1]
  have hslope_le : (φ y - φ x) / (y - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax y ⟨hy_gt.le, hy_le⟩))
      (sub_pos.mpr hy_gt).le
  linarith

private lemma deriv_nonneg_of_isMaxOn_Icc_left {φ : ℝ → ℝ} {d a x : ℝ} (hax : a < x)
    (hderiv : HasDerivAt φ d x) (hmax : ∀ y ∈ Set.Icc a x, φ y ≤ φ x) : 0 ≤ d := by
  by_contra! hd_neg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hasDerivAt_iff_tendsto_slope.mp
    hderiv (Metric.ball_mem_nhds d (half_pos (neg_pos.mpr hd_neg))))
  let y := x - min (δ / 2) ((x - a) / 2)
  have hy_lt : y < x := sub_lt_self x (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hax)))
  have hy_ge : a ≤ y := by dsimp only [y]; linarith [min_le_right (δ / 2) ((x - a) / 2)]
  have hy_ball : y ∈ Metric.ball x δ ∩ {x}ᶜ := by
    refine ⟨?_, hy_lt.ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
    dsimp only [y]; linarith [min_le_left (δ / 2) ((x - a) / 2)]
  have hdist := hδ hy_ball
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, slope_def_field] at hdist
  have hslope_neg : (φ y - φ x) / (y - x) < 0 := by linarith [(abs_lt.mp hdist).2]
  have hslope_nn : 0 ≤ (φ y - φ x) / (y - x) :=
    div_nonneg_of_nonpos (sub_nonpos.mpr (hmax y ⟨hy_ge, hy_lt.le⟩)) (sub_neg.mpr hy_lt).le
  linarith

/-- **Lemma `gradientcomp`**: for `a ≥ 96 / 10` and
`p ∈ [0, 1] × [-1 / 2, 0]`, `g6Large a p ≤ tildeFL a p` with equality if and only if
`p = (1, -1 / 2)`. -/
theorem gradientcomp {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet 0 1 (-1 / 2) 0) :
    g6Large a p ≤ tildeFL a p ∧ (g6Large a p = tildeFL a p ↔ p = (1, -1 / 2)) := by
  have ha0 : 0 < a := by linarith
  let C : Set (ℝ × ℝ) := rectSet 0 1 (-1 / 2) 0
  let h : ℝ × ℝ → ℝ := fun q ↦ g6Large a q - tildeFL a q
  have hC_ne : C.Nonempty := ⟨(1, -1 / 2), ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
  have hC_comp : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hh_cont : Continuous h := by
    have hg : Continuous (g6Large a) := by
      rw [show g6Large a = fun q : ℝ × ℝ ↦ a00Large a + a10Large a * q.1 + a01Large a * q.2 +
          a02Large a * (q.1 * q.2 + q.2 ^ 2 + 1 / 4) from funext (g6Large_def a)]
      fun_prop
    have hF : Continuous (tildeFL a) := by
      have heq : tildeFL a = fun q : ℝ × ℝ ↦ f1Large a q.1 * f2Large a q.2 :=
        funext fun q ↦ tildeFL_eq_f1Large_mul_f2Large ha0 q
      rw [heq]
      exact ((contDiff_f1Large ha0).continuous.comp continuous_fst).mul
        ((contDiff_f2Large ha0).continuous.comp continuous_snd)
    exact hg.sub hF
  have hh_corner : h (1, -1 / 2) = 0 := by
    dsimp only [h]; rw [g6Large_eval_one_neg_half ha0, sub_self]
  have hno_bad : ∀ q ∈ C, q ≠ (1, -1 / 2) → h q < 0 := by
    by_contra! hbad
    obtain ⟨p₀, hp₀_mem, hp₀_ne, hp₀_nn⟩ := hbad
    obtain ⟨q_max, hqmax_mem, hqmax_is⟩ := hC_comp.exists_isMaxOn hC_ne hh_cont.continuousOn
    obtain ⟨q, hq_mem, hq_ne, hq_max⟩ : ∃ q ∈ C, q ≠ (1, -1 / 2) ∧ IsMaxOn h C q := by
      by_cases hpos : 0 < h q_max
      · exact ⟨q_max, hqmax_mem, fun heq ↦ by rw [heq, hh_corner] at hpos; linarith, hqmax_is⟩
      · exact ⟨p₀, hp₀_mem, hp₀_ne, fun r hr ↦ le_trans (hqmax_is hr) (by linarith)⟩
    obtain ⟨hq1, hq2⟩ := mem_rectSet_iff.mp hq_mem
    have hq1_lt1 : q.1 < 1 := lt_of_le_of_ne hq1.2 fun h1 ↦ by
      have hrb := rightboundary ha0 (t₂ := q.2) ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
      have hq_eta : q = (1, q.2) := Prod.ext h1 rfl
      have hq2_ne : q.2 ≠ -1 / 2 := fun h2 ↦ hq_ne (Prod.ext h1 h2)
      have hlt : g6Large a q < tildeFL a q :=
        hq_eta ▸ lt_of_le_of_ne hrb.1 (fun heq ↦ hq2_ne (hrb.2.mp heq))
      have hge := hq_max (show (1, -1 / 2) ∈ C from ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩)
      change h (1, -1 / 2) ≤ h q at hge; rw [hh_corner] at hge; dsimp only [h] at hge; linarith
    have hq2_gt : -1 / 2 < q.2 := lt_of_le_of_ne hq2.1 fun h2 ↦ by
      have hls := tildeFL_ge_g6Large_lower_strip ha0 (p := q)
        ⟨⟨by linarith [hq1.1], hq1.2⟩, ⟨by linarith [hq2.1], h2.symm.le⟩⟩
      have hlt : g6Large a q < tildeFL a q := lt_of_le_of_ne hls.1 fun heq ↦ by
        rcases hls.2.mp heq with hm1 | h1m
        · have : q.1 = -1 := (Prod.mk.inj hm1).1; linarith [hq1.1]
        · exact hq_ne h1m
      have hge := hq_max (show (1, -1 / 2) ∈ C from ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩)
      change h (1, -1 / 2) ≤ h q at hge; rw [hh_corner] at hge; dsimp only [h] at hge; linarith
    have hd1_le : deriv (fun s₁ ↦ g6Large a (s₁, q.2)) q.1 ≤
        deriv (fun s₁ ↦ tildeFL a (s₁, q.2)) q.1 := by
      have hd_g : HasDerivAt
          (fun s₁ : ℝ ↦ (a00Large a + a01Large a * q.2 + a02Large a * (q.2 ^ 2 + 1 / 4)) +
            s₁ * (a10Large a + a02Large a * q.2))
          (a10Large a + a02Large a * q.2) q.1 :=
        ((hasDerivAt_const q.1 _).add
          ((hasDerivAt_id q.1).mul_const (a10Large a + a02Large a * q.2))).congr_deriv (by ring)
      have hd_g' : HasDerivAt (fun s₁ ↦ g6Large a (s₁, q.2))
          (deriv (fun s₁ ↦ g6Large a (s₁, q.2)) q.1) q.1 := by
        rw [deriv_g6Large_fst_eq]
        exact hd_g.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s₁ ↦ by
          dsimp only; rw [g6Large_def]; ring)
      have hd_F : HasDerivAt (fun s₁ ↦ tildeFL a (s₁, q.2))
          (deriv (fun s₁ ↦ tildeFL a (s₁, q.2)) q.1) q.1 := by
        rw [deriv_tildeFL_fst_eq ha0]
        have hf1 := ((contDiff_f1Large ha0).differentiable (by simp) q.1).hasDerivAt.mul_const
          (f2Large a q.2)
        exact hf1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s₁ ↦ by
          dsimp only; rw [tildeFL_eq_f1Large_mul_f2Large ha0])
      have hle0 := deriv_nonpos_of_isMaxOn_Icc_right hq1_lt1 (hd_g'.sub hd_F) fun s₁ hs₁ ↦
        hq_max (show (s₁, q.2) ∈ C from ⟨⟨le_trans hq1.1 hs₁.1, hs₁.2⟩, hq2⟩)
      linarith
    have hd2_ge : deriv (fun s₂ ↦ tildeFL a (q.1, s₂)) q.2 ≤
        deriv (fun s₂ ↦ g6Large a (q.1, s₂)) q.2 := by
      have hd_g : HasDerivAt (fun s₂ ↦ g6Large a (q.1, s₂))
          (deriv (fun s₂ ↦ g6Large a (q.1, s₂)) q.2) q.2 := by
        rw [deriv_g6Large_snd_eq]
        have hlin : HasDerivAt (fun s₂ : ℝ ↦ (a00Large a + a10Large a * q.1 + a02Large a / 4) +
            (a01Large a + a02Large a * q.1) * s₂ + a02Large a * s₂ ^ 2)
            (a01Large a + a02Large a * (q.1 + 2 * q.2)) q.2 :=
          (((hasDerivAt_const q.2 _).add ((hasDerivAt_id q.2).const_mul _)).add
            ((hasDerivAt_pow 2 q.2).const_mul (a02Large a))).congr_deriv (by push_cast; ring)
        exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s₂ ↦ by
          dsimp only; rw [g6Large_def]; ring)
      have hd_F : HasDerivAt (fun s₂ ↦ tildeFL a (q.1, s₂))
          (deriv (fun s₂ ↦ tildeFL a (q.1, s₂)) q.2) q.2 := by
        rw [deriv_tildeFL_snd_eq ha0]
        have hf2 := ((contDiff_f2Large ha0).differentiable (by simp) q.2).hasDerivAt.const_mul
          (f1Large a q.1)
        exact hf2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s₂ ↦ by
          dsimp only; rw [tildeFL_eq_f1Large_mul_f2Large ha0])
      have hge0 := deriv_nonneg_of_isMaxOn_Icc_left hq2_gt (hd_g.sub hd_F) fun s₂ hs₂ ↦
        hq_max (show (q.1, s₂) ∈ C from ⟨hq1, ⟨hs₂.1, le_trans hs₂.2 hq2.2⟩⟩)
      linarith
    have hq1_full : q.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq1.1], hq1.2⟩
    have hq2_full : q.2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
    have hdg1_pos : 0 < deriv (fun s₁ ↦ g6Large a (s₁, q.2)) q.1 :=
      deriv_g6Large_fst_pos_of_ge_neg_half ha hq2.1
    have hdF1_pos : 0 < deriv (f1Large a) q.1 * f2Large a q.2 :=
      mul_pos (deriv_f1Large_pos ha0 hq1_full) (f2Large_pos ha0 hq2_full.1)
    have hdf2_pos : 0 < deriv (f2Large a) q.2 := by
      rw [f2Large_eq_f1Large_fun]
      exact deriv_f1Large_pos (by positivity) hq2_full
    have hdF2_pos : 0 < f1Large a q.1 * deriv (f2Large a) q.2 :=
      mul_pos (f1Large_pos ha0 hq1_full.1) hdf2_pos
    rw [deriv_tildeFL_fst_eq ha0] at hd1_le
    rw [deriv_tildeFL_snd_eq ha0] at hd2_ge
    have hrat_le : (deriv (f2Large a) q.2 * f1Large a q.1) /
          (deriv (f1Large a) q.1 * f2Large a q.2) ≤
        deriv (fun s₂ ↦ g6Large a (q.1, s₂)) q.2 / deriv (fun s₁ ↦ g6Large a (s₁, q.2)) q.1 := by
      have h1 : (deriv (f2Large a) q.2 * f1Large a q.1) / (deriv (f1Large a) q.1 * f2Large a q.2) ≤
          deriv (fun s₂ ↦ g6Large a (q.1, s₂)) q.2 / (deriv (f1Large a) q.1 * f2Large a q.2) :=
        div_le_div_of_nonneg_right (by linarith) hdF1_pos.le
      have h2 : deriv (fun s₂ ↦ g6Large a (q.1, s₂)) q.2 /
            (deriv (f1Large a) q.1 * f2Large a q.2) ≤
          deriv (fun s₂ ↦ g6Large a (q.1, s₂)) q.2 / deriv (fun s₁ ↦ g6Large a (s₁, q.2)) q.1 :=
        div_le_div_of_nonneg_left (le_trans hdF2_pos.le hd2_ge) hdg1_pos hd1_le
      exact le_trans h1 h2
    have hL1_np : sixPtL1 a q ≤ 0 := by rw [sixPtL1_apply]; linarith
    have hL1_pos := sixPtL1_pos ha hq1 hq2
    linarith
  rcases eq_or_ne p (1, -1 / 2) with rfl | hp_ne
  · exact ⟨(g6Large_eval_one_neg_half ha0).le, ⟨fun _ ↦ rfl, fun _ ↦ g6Large_eval_one_neg_half ha0⟩⟩
  · have hlt : g6Large a p < tildeFL a p := by
      have := hno_bad p hp hp_ne; dsimp only [h] at this; linarith
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun heq ↦ (hp_ne heq).elim⟩⟩

/-! ### 4. Region D (`[-√2 / 2, 0] × [-1 / 5, 0]`): Lemma `linearization2` -/

/-- Counterexample showing that the printed second-coordinate interval `[1 / 5, 0]` in
`main.tex` line 1770 is empty (missing the minus sign on `-1 / 5`). -/
theorem linearization2_printed_interval_empty : Set.Icc (1 / 5 : ℝ) 0 = ∅ :=
  Set.Icc_eq_empty_of_lt (by norm_num)

private lemma six_pt_subrect_neg {d' d : ℝ} (hd'_lo : -1 / 5 ≤ d') (hdd : d' ≤ d) (hd_np : d ≤ 0)
    (has4 : ∀ p ∈ rectBdry (-Real.sqrt 2 / 2) 0 d' d \
        {q ∈ rectBdry (-Real.sqrt 2 / 2) 0 d' d | q.2 = d},
      ConvexOn ℝ (Set.Ici (96 / 10))
          (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarNeg a (-Real.sqrt 2 / 2) d p)) ∧
        0 ≤ tildeFT6 (96 / 10) p - g6StarNeg (96 / 10) (-Real.sqrt 2 / 2) d p ∧
        ∃ d₀ ≥ 0, HasDerivAt
          (fun a ↦ Real.exp (a / 3) * (tildeFT6 a p - g6StarNeg a (-Real.sqrt 2 / 2) d p))
          d₀ (96 / 10))
    (hR'_lt : ∀ b ≥ 96 / 10,
      ∀ p ∈ {q ∈ rectBdry (-Real.sqrt 2 / 2) 0 d' d | q.2 = d}, g6Large b p < tildeFL b p) :
    ∀ b ≥ 96 / 10, ∀ p ∈ rectSet (-Real.sqrt 2 / 2) 0 d' d, g6Large b p < tildeFL b p := by
  have hs2 := sqrt_two_bounds
  have hc_le : -Real.sqrt 2 / 2 ≤ (0 : ℝ) := by linarith [hs2.1]
  have hrect_sub : ∀ {q : ℝ × ℝ}, q ∈ rectSet (-Real.sqrt 2 / 2) 0 d' d →
      q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) 1 := fun ⟨hq1, hq2⟩ ↦
    ⟨⟨by linarith [hq1.1, hs2.2], by linarith [hq1.2]⟩,
      ⟨by linarith [hq2.1, hd'_lo], by linarith [hq2.2, hd_np]⟩⟩
  have hrect_sq : ∀ {q : ℝ × ℝ}, q ∈ rectSet (-Real.sqrt 2 / 2) 0 d' d →
      q ∈ rectSet (-1) 1 (-1) 1 := fun hq ↦
    ⟨(hrect_sub hq).1, ⟨by linarith [(hrect_sub hq).2.1], (hrect_sub hq).2.2⟩⟩
  let R' := {q ∈ rectBdry (-Real.sqrt 2 / 2) 0 d' d | q.2 = d}
  have hR'_sub : R' ⊆ {q ∈ rectBdry (-Real.sqrt 2 / 2) 0 d' d |
      q.1 = -Real.sqrt 2 / 2 ∨ q.2 = d} := fun _ hq ↦ ⟨hq.1, Or.inr hq.2⟩
  have hll := linearizationlemma hc_le hdd
    (g := g6Large) (g_cd := fun b ↦ g6Linearized b (-Real.sqrt 2 / 2) d)
    (g_cd_star := fun b ↦ g6StarNeg b (-Real.sqrt 2 / 2) d) (FT := tildeFT6) (F := tildeFL)
    (R' := R') hR'_sub
    (fun b hb q hq ↦
      ⟨(g6Large_le_g6Linearized hb hq).1,
        g6Linearized_le_g6StarNeg hb hc_le hd_np hq.1.1 hq.1.2 hq.2.2,
        (g6Large_le_g6Linearized hb hq).2⟩)
    (fun b hb q hq ↦ tildeFT6_le_tildeFL hb (hrect_sub hq).1 (hrect_sub hq).2)
    (fun b hb ↦ (contDiff_tildeFL_sub_g6Linearized (by linarith) (-Real.sqrt 2 / 2) d).of_le
      (by simp))
    (fun b hb q hq ↦ hessianDet_tildeFL_sub_g6Linearized_neg hb (-Real.sqrt 2 / 2) d
      (hrect_sq ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩))
    has4 (fun b hb q hq ↦ (hR'_lt b hb q hq).le)
  intro b hb p hp
  exact lt_of_le_of_ne (hll.1 b hb p hp) fun heq ↦
    (hR'_lt b hb p (hll.2.2 b hb
      (fun q hq ↦ tildeFT6_lt_tildeFL hb (hrect_sub hq.1.1).1 (hrect_sub hq.1.1).2) p hp heq)).ne
      heq

/-- **Lemma `linearization2`**: for `a ≥ 96 / 10` and
`p ∈ [-√2 / 2, 0] × [-1 / 5, 0]`, `g6Large a p < tildeFL a p`. -/
theorem linearization2 {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ rectSet (-Real.sqrt 2 / 2) 0 (-1 / 5) 0) :
    g6Large a p < tildeFL a p := by
  have hR1 : ∀ b ≥ 96 / 10, ∀ q ∈ rectSet (-Real.sqrt 2 / 2) 0 (-1 / 10) 0,
      g6Large b q < tildeFL b q :=
    six_pt_subrect_neg (d' := -1 / 10) (d := 0) (by norm_num) (by norm_num) le_rfl
      (fun _ hp ↦ has4_linearization2_upper hp) fun b hb q ⟨hq_bd, hq_eq⟩ ↦ by
        obtain ⟨hq1, _⟩ := mem_rectSet_iff.mp hq_bd.1
        exact t1deriv hb ⟨⟨hq1.1, by linarith [hq1.2]⟩, ⟨hq_eq.symm.le, by norm_num [hq_eq]⟩⟩
  have hR2 : ∀ b ≥ 96 / 10, ∀ q ∈ rectSet (-Real.sqrt 2 / 2) 0 (-1 / 5) (-1 / 10),
      g6Large b q < tildeFL b q :=
    six_pt_subrect_neg (d' := -1 / 5) (d := -1 / 10) le_rfl (by norm_num) (by norm_num)
      (fun _ hp ↦ has4_linearization2_lower hp) fun b hb q ⟨hq_bd, hq_eq⟩ ↦
        hR1 b hb q ⟨(mem_rectSet_iff.mp hq_bd.1).1, ⟨hq_eq.symm.le, by norm_num [hq_eq]⟩⟩
  obtain ⟨hp1, hp2⟩ := mem_rectSet_iff.mp hp
  rcases le_or_gt (-1 / 10 : ℝ) p.2 with hge | hlt
  · exact hR1 a ha p ⟨hp1, ⟨hge, hp2.2⟩⟩
  · exact hR2 a ha p ⟨hp1, ⟨hp2.1, hlt.le⟩⟩

/-! ### 5. Region E and Global Dominance/Optimality (`logderivprop`, `0 < a`) -/

/-- **Lemma `logderivprop`**: for `a ≥ 96 / 10` and
`p ∈ ([-1, 0] × [-1 / 2, -1 / 5]) ∪ ([-1, -√2 / 2] × [-1 / 2, 0])`,
`g6Large a p < tildeFL a p`. -/
theorem logderivprop {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 / 2 : ℝ) (-1 / 5)) ∪
      (Set.Icc (-1 : ℝ) (-Real.sqrt 2 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) 0)) :
    g6Large a p < tildeFL a p := by
  have ha0 : 0 < a := by linarith
  have hs2 := sqrt_two_bounds
  have hrat_mono : ∀ {t₂ x_hi : ℝ} (ht₂ : t₂ ∈ Set.Icc (-1 / 2 : ℝ) 0)
      (hx_hi : x_hi ≤ 0) (hx_sub : ∀ s₁ ∈ Set.Icc (-1 : ℝ) x_hi,
        (s₁, t₂) ∈ (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 / 2 : ℝ) (-1 / 5)) ∪
          (Set.Icc (-1 : ℝ) (-Real.sqrt 2 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) 0))
      (hright : g6Large a (x_hi, t₂) < tildeFL a (x_hi, t₂))
      {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) x_hi),
      g6Large a (t₁, t₂) < tildeFL a (t₁, t₂) := by
    intro t₂ x_hi ht₂ hx_hi hx_sub hright t₁ ht₁
    rcases eq_or_lt_of_le ht₁.2 with rfl | ht₁_lt
    · exact hright
    let c : ℝ := a10Large a + a02Large a * t₂
    have hc_pos : 0 < c := by
      have := deriv_g6Large_fst_pos_of_ge_neg_half ha (p := (0, t₂)) ht₂.1
      rwa [deriv_g6Large_fst_eq] at this
    have hc_ne : a10Large a + a02Large a * t₂ ≠ 0 := hc_pos.ne'
    have ht₂_full : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have hf2_pos : 0 < f2Large a t₂ := f2Large_pos ha0 ht₂_full.1
    let r : ℝ → ℝ := fun s₁ ↦ g6Large a (s₁, t₂) / tildeFL a (s₁, t₂)
    have hr_deriv : ∀ s₁ ∈ Set.Icc (-1 : ℝ) x_hi,
        HasDerivAt r
          (f2Large a t₂ * deriv (f1Large a) s₁ * c * sixPtL2 a (s₁, t₂) /
            (tildeFL a (s₁, t₂)) ^ 2) s₁ := fun s₁ hs₁ ↦ by
      have hs₁_full : s₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs₁.1, by linarith [hs₁.2, hx_hi]⟩
      have hdf1_pos : 0 < deriv (f1Large a) s₁ := deriv_f1Large_pos ha0 hs₁_full
      have hF_pos : 0 < tildeFL a (s₁, t₂) := by
        rw [tildeFL_eq_f1Large_mul_f2Large ha0]
        exact mul_pos (f1Large_pos ha0 hs₁_full.1) hf2_pos
      have hd_g : HasDerivAt (fun u ↦ g6Large a (u, t₂)) c s₁ := by
        have hlin : HasDerivAt (fun u : ℝ ↦ g6Large a (0, t₂) + c * u) c s₁ :=
          ((hasDerivAt_const s₁ (g6Large a (0, t₂))).add
            ((hasDerivAt_id s₁).const_mul c)).congr_deriv (by ring)
        exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [c]; rw [g6Large_def, g6Large_def]; ring)
      have hd_F : HasDerivAt (fun u ↦ tildeFL a (u, t₂))
          (deriv (f1Large a) s₁ * f2Large a t₂) s₁ := by
        have hf1 := ((contDiff_f1Large ha0).differentiable (by simp) s₁).hasDerivAt.mul_const
          (f2Large a t₂)
        exact hf1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          dsimp only; rw [tildeFL_eq_f1Large_mul_f2Large ha0])
      refine (hd_g.div hd_F hF_pos.ne').congr_deriv ?_
      have hg_exp : g6Large a (s₁, t₂) = g6Large a (0, t₂) + c * s₁ := by
        dsimp only [c]; rw [g6Large_def, g6Large_def]; ring
      rw [tildeFL_eq_f1Large_mul_f2Large ha0 (s₁, t₂), sixPtL2_apply, hg_exp]
      dsimp only [c]
      field_simp [hdf1_pos.ne', hc_ne, hf2_pos.ne', (f1Large_pos ha0 hs₁_full.1).ne']
      ring
    have hr_mono : MonotoneOn r (Set.Icc (-1 : ℝ) x_hi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s₁ hs₁ ↦ (hr_deriv s₁ hs₁).continuousAt.continuousWithinAt)
        (fun s₁ hs₁ ↦ (hr_deriv s₁ (interior_subset hs₁)).differentiableAt.differentiableWithinAt)
        fun s₁ hs₁ ↦ by
          have hs₁_in : s₁ ∈ Set.Icc (-1 : ℝ) x_hi := interior_subset hs₁
          have hs₁_full : s₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs₁_in.1, by linarith [hs₁_in.2, hx_hi]⟩
          rw [(hr_deriv s₁ hs₁_in).deriv]
          have hL2_pos := sixPtL2_pos_on_regionE ha (hx_sub s₁ hs₁_in)
          have hdf1_pos := deriv_f1Large_pos ha0 hs₁_full
          exact div_nonneg (by positivity) (sq_nonneg _)
    have hx_hi_mem : x_hi ∈ Set.Icc (-1 : ℝ) x_hi := ⟨le_trans ht₁.1 ht₁.2, le_rfl⟩
    have hF_t1_pos : 0 < tildeFL a (t₁, t₂) := by
      rw [tildeFL_eq_f1Large_mul_f2Large ha0]
      exact mul_pos (f1Large_pos ha0 ht₁.1) hf2_pos
    have hF_hi_pos : 0 < tildeFL a (x_hi, t₂) := by
      rw [tildeFL_eq_f1Large_mul_f2Large ha0]
      exact mul_pos (f1Large_pos ha0 hx_hi_mem.1) hf2_pos
    have hr_lt1 : r x_hi < 1 := (div_lt_one hF_hi_pos).mpr hright
    have hr_t1_lt1 : r t₁ < 1 := lt_of_le_of_lt (hr_mono ht₁ hx_hi_mem ht₁.2) hr_lt1
    exact (div_lt_one hF_t1_pos).mp hr_t1_lt1
  rcases p with ⟨t₁, t₂⟩
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · have hright : g6Large a (0, t₂) < tildeFL a (0, t₂) := by
      have hgc := gradientcomp ha (p := (0, t₂))
        ⟨⟨le_rfl, zero_le_one⟩, ⟨hp2.1, by linarith [hp2.2]⟩⟩
      exact lt_of_le_of_ne hgc.1 fun heq ↦ by
        have : (0 : ℝ) = 1 := (Prod.mk.inj (hgc.2.mp heq)).1
        norm_num at this
    exact hrat_mono ⟨hp2.1, by linarith [hp2.2]⟩ le_rfl
      (fun s₁ hs₁ ↦ Or.inl ⟨hs₁, hp2⟩) hright hp1
  · rcases le_or_gt t₂ (-1 / 5) with hle5 | hgt5
    · have hright : g6Large a (0, t₂) < tildeFL a (0, t₂) := by
        have hgc := gradientcomp ha (p := (0, t₂))
          ⟨⟨le_rfl, zero_le_one⟩, ⟨hp2.1, by linarith [hle5]⟩⟩
        exact lt_of_le_of_ne hgc.1 fun heq ↦ by
          have : (0 : ℝ) = 1 := (Prod.mk.inj (hgc.2.mp heq)).1
          norm_num at this
      exact hrat_mono hp2 le_rfl (fun s₁ hs₁ ↦ Or.inl ⟨hs₁, ⟨hp2.1, hle5⟩⟩) hright
        ⟨hp1.1, by linarith [hp1.2, hs2.1]⟩
    · have hright : g6Large a (-Real.sqrt 2 / 2, t₂) < tildeFL a (-Real.sqrt 2 / 2, t₂) :=
        linearization2 ha ⟨⟨le_rfl, by linarith [hs2.1]⟩, ⟨hgt5.le, hp2.2⟩⟩
      exact hrat_mono hp2 (by linarith [hs2.1]) (fun s₁ hs₁ ↦ Or.inr ⟨hs₁, hp2⟩) hright hp1

/-- Full-square dominance and sharp three-node equality characterization of `g6Large a ≤ tildeFL a`
on `[-1, 1]²` for all `a ≥ 96 / 10`. -/
theorem g6Large_le_tildeFL_large_a {a : ℝ} (ha : 96 / 10 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    g6Large a p ≤ tildeFL a p ∧
      (g6Large a p = tildeFL a p ↔ p = (-1, -1) ∨ p = (1, -1 / 2) ∨ p = (-1, 1 / 2)) := by
  have ha0 : 0 < a := by linarith
  rcases p with ⟨t₁, t₂⟩
  obtain ⟨ht₁, ht₂⟩ := hp
  rcases le_or_gt t₂ (-1 / 2) with hlo | hgt_lo
  · have hlow := tildeFL_ge_g6Large_lower_strip ha0 (p := (t₁, t₂)) ⟨ht₁, ⟨ht₂.1, hlo⟩⟩
    refine ⟨hlow.1, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
    · rcases hlow.2.mp heq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rcases h with h1 | h2 | h3
      · exact hlow.2.mpr (Or.inl h1)
      · exact hlow.2.mpr (Or.inr h2)
      · rcases Prod.mk.inj h3 with ⟨_, rfl⟩; norm_num at hlo
  rcases le_or_gt (1 / 2) t₂ with hhi | hlt_hi
  · have hup := tildeFL_ge_g6Large_upper_strip ha0 (p := (t₁, t₂)) ⟨ht₁, ⟨hhi, ht₂.2⟩⟩
    refine ⟨hup.1, ⟨fun heq ↦ Or.inr (Or.inr (hup.2.mp heq)), fun h ↦ ?_⟩⟩
    rcases h with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; norm_num at hhi
    · rcases Prod.mk.inj h2 with ⟨_, rfl⟩; norm_num at hhi
    · exact hup.2.mpr h3
  rcases le_or_gt 0 t₂ with hnn2 | hneg2
  · rcases le_or_gt t₁ (-Real.sqrt 2 / 2) with hle_s | hgt_s
    · have hA := linearization1 ha (p := (t₁, t₂)) ⟨⟨ht₁.1, hle_s⟩, ⟨hnn2, hlt_hi.le⟩⟩
      refine ⟨hA.1, ⟨fun heq ↦ Or.inr (Or.inr (hA.2.mp heq)), fun h ↦ ?_⟩⟩
      rcases h with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; norm_num at hnn2
      · rcases Prod.mk.inj h2 with ⟨_, rfl⟩; norm_num at hnn2
      · exact hA.2.mpr h3
    · have hB := t1deriv ha (p := (t₁, t₂)) ⟨⟨hgt_s.le, ht₁.2⟩, ⟨hnn2, hlt_hi.le⟩⟩
      exact ⟨hB.le, ⟨fun heq ↦ absurd heq hB.ne, fun h ↦ by
        rcases h with h1 | h2 | h3
        · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; norm_num at hnn2
        · rcases Prod.mk.inj h2 with ⟨_, rfl⟩; norm_num at hnn2
        · rcases Prod.mk.inj h3 with ⟨rfl, _⟩; linarith [sqrt_two_bounds.2, hgt_s]⟩⟩
  · rcases le_or_gt 0 t₁ with hnn1 | hneg1
    · have hC := gradientcomp ha (p := (t₁, t₂)) ⟨⟨hnn1, ht₁.2⟩, ⟨hgt_lo.le, hneg2.le⟩⟩
      refine ⟨hC.1, ⟨fun heq ↦ Or.inr (Or.inl (hC.2.mp heq)), fun h ↦ ?_⟩⟩
      rcases h with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨rfl, _⟩; norm_num at hnn1
      · exact hC.2.mpr h2
      · rcases Prod.mk.inj h3 with ⟨rfl, _⟩; norm_num at hnn1
    · by_cases hD_case : -Real.sqrt 2 / 2 ≤ t₁ ∧ -1 / 5 ≤ t₂
      · have hD := linearization2 ha (p := (t₁, t₂))
          ⟨⟨hD_case.1, hneg1.le⟩, ⟨hD_case.2, hneg2.le⟩⟩
        exact ⟨hD.le, ⟨fun heq ↦ absurd heq hD.ne, fun h ↦ by
          rcases h with h1 | h2 | h3
          · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; norm_num at hD_case
          · rcases Prod.mk.inj h2 with ⟨rfl, _⟩; norm_num at hneg1
          · rcases Prod.mk.inj h3 with ⟨_, rfl⟩; norm_num at hneg2⟩⟩
      · have hE_mem : (t₁, t₂) ∈
            (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 / 2 : ℝ) (-1 / 5)) ∪
              (Set.Icc (-1 : ℝ) (-Real.sqrt 2 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) 0) := by
          rcases not_and_or.mp hD_case with hleft | hlow
          · exact Or.inr ⟨⟨ht₁.1, (lt_of_not_ge hleft).le⟩, ⟨hgt_lo.le, hneg2.le⟩⟩
          · exact Or.inl ⟨⟨ht₁.1, hneg1.le⟩, ⟨hgt_lo.le, (lt_of_not_ge hlow).le⟩⟩
        have hE := logderivprop ha hE_mem
        exact ⟨hE.le, ⟨fun heq ↦ absurd heq hE.ne, fun h ↦ by
          rcases h with h1 | h2 | h3
          · rcases Prod.mk.inj h1 with ⟨_, rfl⟩; linarith
          · rcases Prod.mk.inj h2 with ⟨rfl, _⟩; norm_num at hneg1
          · rcases Prod.mk.inj h3 with ⟨_, rfl⟩; norm_num at hneg2⟩⟩

/-- **Global Six-Point Magic Interpolant Dominance** (`0 < a`): for every `0 < a` and
`p ∈ [-1, 1]²`, `g6Large a p ≤ tildeFL a p` with equality if and only if
`p ∈ {(-1, -1), (1, -1 / 2), (-1, 1 / 2)}`. -/
theorem g6Large_le_tildeFL {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    g6Large a p ≤ tildeFL a p ∧
      (g6Large a p = tildeFL a p ↔ p = (-1, -1) ∨ p = (1, -1 / 2) ∨ p = (-1, 1 / 2)) := by
  by_cases ha_hi : 96 / 10 ≤ a
  · exact g6Large_le_tildeFL_large_a ha_hi hp
  · have ha_pi : a ≤ Real.pi ^ 2 := by
      have hpi := Real.pi_gt_d2
      nlinarith
    exact g6Large_le_tildeFL_small_a ha ha_pi hp

/-- **`L`-Universal Optimality of Every Six-Point `rotHexLattice ⧸ rectLatticeL` Coset
Configuration**: every complete system of coset representatives `ω : Fin 6 → ℝ²` for
`((1 / √3) A₂^{π/6}) ⧸ L` minimizes the `L`-periodic Gaussian energy
`gaussianPeriodicPotential a rectLatticeL` for every `0 < a`. -/
theorem isLatticeUniversallyOptimal_sixPoint {ω : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hω : IsCosetReps rectLatticeL rotHexLattice ω) :
    IsLatticeUniversallyOptimal rectLatticeL ω := by
  rw [isLatticeUniversallyOptimal_iff]
  intro a ha
  obtain ⟨_, ha01, ha10, ha02, _⟩ := nonnegcoeff ha
  exact isOptimalConfig_sixPoint_of_interpolant ha ha10.le ha01.le ha02.le ha02.le
    (fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [← g6Large_eq_monomial a (t₁, t₂)]
      exact (g6Large_le_tildeFL ha ⟨ht₁, ht₂⟩).1)
    (by rw [← g6Large_eq_monomial a (-1, -1)]; exact g6Large_eval_neg_one_neg_one ha)
    (by rw [← g6Large_eq_monomial a (1, -1 / 2)]; exact g6Large_eval_one_neg_half ha)
    (by rw [← g6Large_eq_monomial a (-1, 1 / 2)]; exact g6Large_eval_neg_one_half ha) hω

/-- **`L`-Universal Optimality of `omega6Star`**: the canonical six-point configuration `omega6Star`
is `rectLatticeL`-universally optimal. -/
theorem isLatticeUniversallyOptimal_omega6Star :
    IsLatticeUniversallyOptimal rectLatticeL omega6Star :=
  isLatticeUniversallyOptimal_sixPoint isCosetReps_omega6Star

end

end Papers.arxiv_2307_15822
