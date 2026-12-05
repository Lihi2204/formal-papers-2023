module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fundamental Cylinders, Diameters, and Infinite $\theta$-Expansions

This module formalizes (`arXiv:2309.12662v1`):
1. Fundamental cylinder interval inclusions `cylinder_subset_cylinderHalfOpen`,
   `cylinderOpen_inter_omegaSet_subset_cylinder`, exact boundary characterizations
   `cylinder_eq_halfOpen_inter_of_gt` and `cylinder_eq_open_inter_of_eq`, nonemptiness, prefix
   nesting, prefix-incomparable disjointness, and bounded-digit prefix decompositions.
2. Exact extended and real cylinder diameters `ediam_cylinder`, `diam_cylinder`,
   `diam_cylinder_bounds`, `diam_cylinder_append_singleton`, and `diam_cylinder_le_pow`.
3. Convergence and digit recovery for infinite $\theta$-expansions `tendsto_finThetaEvalSeq`,
   `infThetaEval_mem_Ioo`, `infThetaEval_mem_cylinderOpen`, `digit_infThetaEval`,
   `infThetaEval_injective`, `eq_infThetaEval_of_digit_ne_top`, countable difference invariance
   `dimH_sdiff_countable`, and boundary/expansion witnesses.

## Main declarations

- `Papers.arxiv_2309_12662.cylinder_subset_cylinderHalfOpen`,
  `Papers.arxiv_2309_12662.cylinderOpen_inter_omegaSet_subset_cylinder`,
  `Papers.arxiv_2309_12662.cylinder_eq_halfOpen_inter_of_gt`,
  `Papers.arxiv_2309_12662.cylinder_eq_open_inter_of_eq`,
  `Papers.arxiv_2309_12662.cylinder_eq_halfOpen_inter_of_length_one`,
  `Papers.arxiv_2309_12662.counterexample_eq_3_1_endpoint`: fundamental cylinder interval
  relations and boundary witness.
- `Papers.arxiv_2309_12662.cylinder_nonempty`,
  `Papers.arxiv_2309_12662.cylinderOpen_append_subset`,
  `Papers.arxiv_2309_12662.cylinderClosed_append_subset`,
  `Papers.arxiv_2309_12662.disjoint_cylinderOpen_of_not_prefix`,
  `Papers.arxiv_2309_12662.disjoint_cylinder_of_length_eq_ne`,
  `Papers.arxiv_2309_12662.exceptionalBoundedPrefix_antitone`,
  `Papers.arxiv_2309_12662.iInter_exceptionalBoundedPrefix_eq`,
  `Papers.arxiv_2309_12662.exceptionalBoundedPrefix_eq_biUnion_cylinder`: cylinder nesting,
  disjointness, and bounded-digit prefix decompositions.
- `Papers.arxiv_2309_12662.ediam_cylinderClosed`,
  `Papers.arxiv_2309_12662.ediam_cylinderOpen`,
  `Papers.arxiv_2309_12662.ediam_cylinder`,
  `Papers.arxiv_2309_12662.diam_cylinder`,
  `Papers.arxiv_2309_12662.diam_cylinder_bounds`,
  `Papers.arxiv_2309_12662.diam_cylinder_append_singleton`,
  `Papers.arxiv_2309_12662.diam_cylinder_le_pow`: exact cylinder diameter formulas and bounds.
- `Papers.arxiv_2309_12662.tendsto_finThetaEvalSeq`,
  `Papers.arxiv_2309_12662.infThetaEval_eq_finThetaEvalReal`,
  `Papers.arxiv_2309_12662.infThetaEval_mem_Ioo`,
  `Papers.arxiv_2309_12662.infThetaEval_mem_cylinderOpen`,
  `Papers.arxiv_2309_12662.infThetaEval_mem_cylinderClosed`,
  `Papers.arxiv_2309_12662.digit_infThetaEval`,
  `Papers.arxiv_2309_12662.infThetaEval_injective`,
  `Papers.arxiv_2309_12662.eq_infThetaEval_of_digit_ne_top`,
  `Papers.arxiv_2309_12662.dimH_sdiff_countable`: infinite $\theta$-expansion convergence, digit
  recovery, and countable difference invariance.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - Equations `(3.1)`–`(3.5)`: `cylinder_subset_cylinderHalfOpen`,
    `cylinderOpen_inter_omegaSet_subset_cylinder`, `diam_cylinder`, `diam_cylinder_bounds`,
    `diam_cylinder_append_singleton`, `exceptionalBoundedPrefix_antitone`,
    `iInter_exceptionalBoundedPrefix_eq`, `exceptionalBoundedPrefix_eq_biUnion_cylinder`

## Formalization Notes

See `README.md#formalization-notes` for details on eq. `(3.1)` endpoint membership and
rational/finite $\theta$-expansions when $m \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter Set Topology
open scoped ENNReal NNReal

private lemma eq_finThetaEvalReal_of_digits {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    {x : ℝ} (hx0 : 0 ≤ x) (hxθ : x < theta m)
    (hdig : ∀ (i : ℕ) (hi : i < l.length), digit m (i + 1) x = (l[i] : ℕ∞)) :
    x = finThetaEvalReal m l ((gaussMap m)^[l.length] x) := by
  induction l generalizing x with
  | nil => simp
  | cons a rest ih =>
    have hd1 : digitOne m x = (a : ℕ∞) := by
      have h0 := hdig 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      simpa [digit_one] using h0
    have hx_ne : x ≠ 0 := by
      rintro rfl
      rw [digitOne_zero] at hd1
      exact ENat.top_ne_natCast a hd1
    have hx_pos : 0 < x := lt_of_le_of_ne hx0 hx_ne.symm
    have hfloor : ⌊(x * theta m)⁻¹⌋ = (a : ℤ) := by
      rw [digitOne_of_ne_zero hx_ne, Nat.cast_inj] at hd1
      have hpos_inv : 0 ≤ (x * theta m)⁻¹ := inv_nonneg.mpr (mul_pos hx_pos (theta_pos hm)).le
      have hfl_nn : 0 ≤ ⌊(x * theta m)⁻¹⌋ := Int.floor_nonneg.mpr hpos_inv
      omega
    have hstep : x = ((a : ℝ) * theta m + gaussMap m x)⁻¹ := by
      rw [eq_comm, inv_eq_iff_eq_inv, gaussMap_of_ne_zero hx_ne, hfloor, Int.cast_natCast]
      ring
    have hg0 : 0 ≤ gaussMap m x := gaussMap_nonneg_of_pos hm hx_pos
    have hgθ : gaussMap m x < theta m := gaussMap_lt_theta_of_pos hm hx_pos
    have hdig_rest : ∀ (i : ℕ) (hi : i < rest.length),
        digit m (i + 1) (gaussMap m x) = (rest[i] : ℕ∞) := by
      intro i hi
      have h1 : digit m (i + 2) x = (rest[i] : ℕ∞) :=
        hdig (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rwa [digit_succ (by omega) x] at h1
    rw [List.length_cons, Function.iterate_succ_apply, finThetaEvalReal_cons,
      ← ih hg0 hgθ hdig_rest, ← hstep]

/-- Fundamental cylinder inclusion: for `1 ≤ m` and `∀ a ∈ l, m ≤ a`,
$I_n(a_1, \dots, a_n) \subseteq \widetilde{I}_n(a_1, \dots, a_n) \cap \Omega$. -/
theorem cylinder_subset_cylinderHalfOpen {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    cylinder m l ⊆ cylinderHalfOpen m l ∩ omegaSet m := by
  intro x hx
  rcases mem_cylinder_iff.mp hx with ⟨hxΩ, hdig⟩
  refine ⟨(mem_cylinderHalfOpen_iff hm hl).mpr ⟨(gaussMap m)^[l.length] x, ?_, ?_⟩, hxΩ⟩
  · have hxIco := mem_omegaSet_iff.mp hxΩ
    exact gaussMap_iterate_mem_Ico hm hxIco.1 hxIco.2.1 l.length
  · have hxIco := mem_omegaSet_iff.mp hxΩ
    exact eq_finThetaEvalReal_of_digits hm hxIco.1 hxIco.2.1 hdig

/-- Open cylinder inclusion: for `1 ≤ m` and `∀ a ∈ l, m ≤ a`,
$\mathring{I}_n(a_1, \dots, a_n) \cap \Omega \subseteq I_n(a_1, \dots, a_n)$. -/
theorem cylinderOpen_inter_omegaSet_subset_cylinder {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    cylinderOpen m l ∩ omegaSet m ⊆ cylinder m l := by
  intro x ⟨hx_open, hxΩ⟩
  rcases (mem_cylinderOpen_iff hm hl).mp hx_open with ⟨y, hy, rfl⟩
  exact mem_cylinder_iff.mpr
    ⟨hxΩ, fun i hi ↦ digit_finThetaEvalReal_of_mem_Ioo hm l hl hy.1 hy.2 hi⟩

/-- Exact cylinder characterization when the terminal partial quotient satisfies $a_n \ge m + 1$:
$I_n(a_1, \dots, a_n) = \widetilde{I}_n(a_1, \dots, a_n) \cap \Omega$. -/
theorem cylinder_eq_halfOpen_inter_of_gt {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a)
    (hlast : m + 1 ≤ l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one)) :
    cylinder m l = cylinderHalfOpen m l ∩ omegaSet m := by
  refine subset_antisymm (cylinder_subset_cylinderHalfOpen hm hl) ?_
  intro x ⟨hx_ho, hxΩ⟩
  rcases (mem_cylinderHalfOpen_iff hm hl).mp hx_ho with ⟨y, ⟨hy0, hyθ⟩, rfl⟩
  refine mem_cylinder_iff.mpr ⟨hxΩ, fun i hi ↦ ?_⟩
  rcases eq_or_lt_of_le hy0 with rfl | hy0'
  · exact digit_finThetaEvalReal_zero_of_last_gt hm hl_ne hl hlast i hi
  · exact digit_finThetaEvalReal_of_mem_Ioo hm l hl hy0' hyθ hi

/-- Exact cylinder characterization when $n \ge 1$ and the terminal partial quotient satisfies
$a_n = m$: $I_n(a_1, \dots, a_n) = \mathring{I}_n(a_1, \dots, a_n) \cap \Omega$ (at $n = 1$,
$p_1 / q_1 = \theta \notin \Omega$; for $n \ge 2$, $a_{n-1}(p_n/q_n) = a_{n-1} + 1 \ne a_{n-1}$). -/
theorem cylinder_eq_open_inter_of_eq {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a)
    (hlast : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one) = m) :
    cylinder m l = cylinderOpen m l ∩ omegaSet m := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · exact absurd rfl hl_ne
  · rcases u.eq_nil_or_concat with rfl | ⟨v, b, rfl⟩
    · have ha : a = m := by simpa using hlast
      subst a
      change cylinder m [m] = cylinderOpen m [m] ∩ omegaSet m
      refine subset_antisymm ?_ (cylinderOpen_inter_omegaSet_subset_cylinder hm (by simp))
      intro x hx
      rcases cylinder_subset_cylinderHalfOpen hm (by simp) hx with ⟨hx_ho, hxΩ⟩
      refine ⟨?_, hxΩ⟩
      have he_theta : convNum m [m] / convDen m [m] = theta m := by
        have hdiv := finThetaEvalReal_eq_div hm (l := [m]) (by simp) le_rfl
        simp only [finThetaEvalReal_cons, finThetaEvalReal_nil, add_zero, zero_mul] at hdiv
        rw [← hdiv]
        exact inv_mul_theta_eq_theta hm
      have hne_ev : ¬ Even ([m] : List ℕ).length := by simp
      rw [cylinderHalfOpen_def] at hx_ho
      rw [cylinderOpen_def]
      simp only [hne_ev, ↓reduceIte, Set.mem_Ioc, he_theta] at hx_ho
      simp only [hne_ev, ↓reduceIte, Set.mem_Ioo, he_theta]
      exact ⟨hx_ho.1, (mem_omegaSet_iff.mp hxΩ).2.1⟩
    · have hlast' : ((v ++ [b]) ++ [a])[((v ++ [b]) ++ [a]).length - 1] = m := by
        simpa [List.concat_eq_append] using hlast
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.getElem_append_right, le_refl, Nat.sub_self, List.getElem_singleton] at hlast'
      have hl' : ∀ c ∈ (v ++ [b]) ++ [m], m ≤ c := by
        simpa [List.concat_eq_append, hlast'] using hl
      rw [List.concat_eq_append, List.concat_eq_append, hlast']
      refine subset_antisymm ?_ (cylinderOpen_inter_omegaSet_subset_cylinder hm hl')
      intro x hx
      have hx_ho := cylinder_subset_cylinderHalfOpen hm hl' hx
      rcases hx_ho with ⟨hx_ho, hxΩ⟩
      refine ⟨?_, hxΩ⟩
      have he0 : convNum m ((v ++ [b]) ++ [m]) / convDen m ((v ++ [b]) ++ [m]) =
          finThetaEvalReal m ((v ++ [b]) ++ [m]) 0 := by
        rw [finThetaEvalReal_eq_div hm hl' le_rfl]
        simp
      have hnot_mem :
          finThetaEvalReal m ((v ++ [b]) ++ [m]) 0 ∉ cylinder m ((v ++ [b]) ++ [m]) := by
        intro hmem
        have hcollapse : finThetaEvalReal m ((v ++ [b]) ++ [m]) 0 =
            finThetaEvalReal m (v ++ [b + 1]) 0 := by
          simp only [finThetaEvalReal_append, finThetaEvalReal_cons, finThetaEvalReal_nil, add_zero]
          congr 1
          rw [inv_mul_theta_eq_theta hm]
          push_cast
          ring
        have hb : m ≤ b := hl' b (by simp)
        have hv1 : ∀ c ∈ v ++ [b + 1], m ≤ c := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hl' c (by simp [hc])
          · rw [List.mem_singleton.mp hc]
            exact hb.trans (Nat.le_succ b)
        have hne_ne : v ++ [b + 1] ≠ [] :=
          List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil (b + 1) [])
        have hv_lt : v.length < (v ++ [b + 1]).length := by simp
        have hd_col : digit m (v.length + 1) (finThetaEvalReal m (v ++ [b + 1]) 0) =
            ((b + 1 : ℕ) : ℕ∞) := by
          have := digit_finThetaEvalReal_zero_of_last_gt hm hne_ne hv1 (by simpa using hb)
            v.length hv_lt
          simpa using this
        have hv_lt2 : v.length < ((v ++ [b]) ++ [m]).length := by simp
        have hd_orig : digit m (v.length + 1) (finThetaEvalReal m ((v ++ [b]) ++ [m]) 0) =
            (b : ℕ∞) := by
          have hget : ((v ++ [b]) ++ [m])[v.length]'hv_lt2 = b := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
            simp
          rw [(mem_cylinder_iff.mp hmem).2 v.length hv_lt2, hget]
        rw [hcollapse, hd_col, Nat.cast_inj] at hd_orig
        omega
      have hx_ne : x ≠ convNum m ((v ++ [b]) ++ [m]) / convDen m ((v ++ [b]) ++ [m]) := by
        intro heq
        rw [heq, he0] at hx
        exact hnot_mem hx
      rw [cylinderHalfOpen_def] at hx_ho
      rw [cylinderOpen_def]
      rcases Nat.even_or_odd ((v ++ [b]) ++ [m]).length with he | ho
      · simp only [he, ↓reduceIte, Set.mem_Ico] at hx_ho
        simp only [he, ↓reduceIte, Set.mem_Ioo]
        exact ⟨lt_of_le_of_ne hx_ho.1 hx_ne.symm, hx_ho.2⟩
      · have hne_ev : ¬ Even ((v ++ [b]) ++ [m]).length := Nat.not_even_iff_odd.mpr ho
        simp only [hne_ev, ↓reduceIte, Set.mem_Ioc] at hx_ho
        simp only [hne_ev, ↓reduceIte, Set.mem_Ioo]
        exact ⟨hx_ho.1, lt_of_le_of_ne hx_ho.2 hx_ne⟩

/-- Exact cylinder characterization for first-order cylinders ($n = 1$, $a_1 \ge m$):
$I_1(a_1) = \widetilde{I}_1(a_1) \cap \Omega$ holds for every $a_1 \ge m$ (including $a_1 = m$,
since $p_1(m) / q_1(m) = \theta \notin \Omega$). -/
theorem cylinder_eq_halfOpen_inter_of_length_one {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hlen : l.length = 1) (hl : ∀ a ∈ l, m ≤ a) :
    cylinder m l = cylinderHalfOpen m l ∩ omegaSet m := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  have ha : m ≤ a := hl a (by simp)
  rcases eq_or_lt_of_le ha with heq | hgt
  · subst a
    refine subset_antisymm (cylinder_subset_cylinderHalfOpen hm hl) ?_
    rintro x ⟨hx_ho, hxΩ⟩
    rw [cylinder_eq_open_inter_of_eq hm (by simp) hl (by simp)]
    refine ⟨?_, hxΩ⟩
    have he_theta : convNum m [m] / convDen m [m] = theta m := by
      have hdiv := finThetaEvalReal_eq_div hm (l := [m]) (by simp) le_rfl
      simp only [finThetaEvalReal_cons, finThetaEvalReal_nil, add_zero, zero_mul] at hdiv
      rw [← hdiv]
      exact inv_mul_theta_eq_theta hm
    have hne_ev : ¬ Even ([m] : List ℕ).length := by simp
    rw [cylinderHalfOpen_def] at hx_ho
    rw [cylinderOpen_def]
    simp only [hne_ev, ↓reduceIte, Set.mem_Ioc, he_theta] at hx_ho
    simp only [hne_ev, ↓reduceIte, Set.mem_Ioo, he_theta]
    exact ⟨hx_ho.1, (mem_omegaSet_iff.mp hxΩ).2.1⟩
  · exact cylinder_eq_halfOpen_inter_of_gt hm (by simp) hl (by simpa using hgt)

/-- Explicit boundary counterexample for $m = 2$, $l = [2, 2]$: the endpoint
$x = p_2(2, 2) / q_2(2, 2) = \sqrt{2} / 3$ satisfies
$x \in \widetilde{I}_2(2, 2) \cap \Omega$ while $x \notin I_2(2, 2)$ because $a_1(x) = 3 \ne 2$. -/
theorem counterexample_eq_3_1_endpoint :
    let x : ℝ := convNum 2 [2, 2] / convDen 2 [2, 2]
    x = Real.sqrt 2 / 3 ∧
      x ∈ cylinderHalfOpen 2 [2, 2] ∩ omegaSet 2 ∧
      x ∉ cylinder 2 [2, 2] := by
  intro x
  have hθ2 : theta 2 = (Real.sqrt 2)⁻¹ := by simp [theta_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx_val : x = Real.sqrt 2 / 3 := by
    simp only [x, convNum_cons, convDen_singleton, convDen_cons_cons, convDen_nil, hθ2]
    push_cast
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq2]
  have hirr : Irrational x := by
    rw [hx_val, show Real.sqrt 2 / 3 = Real.sqrt 2 * ((1 / 3 : ℚ) : ℝ) by push_cast; ring]
    exact irrational_sqrt_two.mul_ratCast (q := (1 / 3 : ℚ)) (by norm_num)
  have hxΩ : x ∈ omegaSet 2 := by
    rw [mem_omegaSet_iff]
    refine ⟨by rw [hx_val]; positivity, ?_, hirr⟩
    rw [hx_val, hθ2, ← one_div, div_lt_div_iff₀ (by norm_num) hsqrt_pos]
    nlinarith [hsq2]
  have hl2 : ∀ a ∈ ([2, 2] : List ℕ), 2 ≤ a := by simp
  have hx_ho : x ∈ cylinderHalfOpen 2 [2, 2] := by
    rw [mem_cylinderHalfOpen_iff (by norm_num) hl2]
    refine ⟨0, ⟨le_rfl, theta_pos (by norm_num)⟩, ?_⟩
    rw [finThetaEvalReal_eq_div (by norm_num) hl2 le_rfl]
    simp [x]
  have hx_not_cyl : x ∉ cylinder 2 [2, 2] := by
    rw [cylinder_eq_open_inter_of_eq (by norm_num) (by simp) hl2 (by simp), cylinderOpen_def]
    simp [x]
  exact ⟨hx_val, ⟨hx_ho, hxΩ⟩, hx_not_cyl⟩

/-- Every fundamental cylinder `cylinder m l` with `1 ≤ m` and `∀ a ∈ l, m ≤ a` is nonempty. -/
theorem cylinder_nonempty {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    (cylinder m l).Nonempty := by
  have hθ := theta_pos hm
  have he0 : finThetaEvalReal m l 0 = convNum m l / convDen m l := by
    rw [finThetaEvalReal_eq_div hm hl le_rfl]
    simp
  have heθ : finThetaEvalReal m l (theta m) =
      (convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l) :=
    finThetaEvalReal_eq_div hm hl hθ.le
  set a := min (convNum m l / convDen m l)
    ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  set b := max (convNum m l / convDen m l)
    ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  have hab : a < b := by
    rcases Nat.even_or_odd l.length with he | ho
    · have hlt := (cylinder_endpoints_lt hm hl).1 he
      dsimp only [a, b]
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact hlt
    · have hlt := (cylinder_endpoints_lt hm hl).2 ho
      dsimp only [a, b]
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact hlt
  have ha0 : 0 ≤ a := by
    rcases eq_or_ne l [] with rfl | hl_ne
    · simp only [a, convNum_nil, convDen_nil, convNumPrev_nil, convDenPrev_nil,
        mul_one, zero_add, mul_zero, add_zero, div_one, le_min_iff, le_refl, true_and]
      exact hθ.le
    · have h1 := (finThetaEvalReal_zero_mem_Ioc hm hl_ne hl).1
      have h2 := (finThetaEvalReal_theta_mem_Ioo hm hl_ne hl).1
      rw [he0] at h1
      rw [heθ] at h2
      exact le_min h1.le h2.le
  have hbθ : b ≤ theta m := by
    rcases eq_or_ne l [] with rfl | hl_ne
    · simp only [b, convNum_nil, convDen_nil, convNumPrev_nil, convDenPrev_nil,
        mul_one, zero_add, mul_zero, add_zero, div_one, max_le_iff, le_refl, and_true]
      exact hθ.le
    · have h1 := (finThetaEvalReal_zero_mem_Ioc hm hl_ne hl).2
      have h2 := (finThetaEvalReal_theta_mem_Ioo hm hl_ne hl).2
      rw [he0] at h1
      rw [heθ] at h2
      exact max_le h1 h2.le
  obtain ⟨x, hirr, hx_mem⟩ := exists_irrational_btwn hab
  have hx_open : x ∈ cylinderOpen m l := by
    rw [cylinderOpen_def]
    rcases Nat.even_or_odd l.length with he | ho
    · have hlt := (cylinder_endpoints_lt hm hl).1 he
      simp only [a, min_eq_left hlt.le, b, max_eq_right hlt.le] at hx_mem
      simp [he, hx_mem]
    · have hlt := (cylinder_endpoints_lt hm hl).2 ho
      have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
      simp only [a, min_eq_right hlt.le, b, max_eq_left hlt.le] at hx_mem
      simp [hne_ev, hx_mem]
  have hxΩ : x ∈ omegaSet m :=
    mem_omegaSet_iff.mpr ⟨ha0.trans hx_mem.1.le, hx_mem.2.trans_le hbθ, hirr⟩
  exact ⟨x, cylinderOpen_inter_omegaSet_subset_cylinder hm hl ⟨hx_open, hxΩ⟩⟩

/-- Prefix nesting for open cylinder intervals: `cylinderOpen m (u ++ v) ⊆ cylinderOpen m u`. -/
theorem cylinderOpen_append_subset {m : ℕ} (hm : 1 ≤ m) {u v : List ℕ}
    (hu : ∀ a ∈ u, m ≤ a) (hv : ∀ a ∈ v, m ≤ a) :
    cylinderOpen m (u ++ v) ⊆ cylinderOpen m u := by
  intro x hx
  have huv : ∀ a ∈ u ++ v, m ≤ a := fun a ha ↦
    (List.mem_append.mp ha).elim (hu a) (hv a)
  rcases (mem_cylinderOpen_iff hm huv).mp hx with ⟨y, hy, rfl⟩
  rw [finThetaEvalReal_append]
  exact (mem_cylinderOpen_iff hm hu).mpr ⟨_, finThetaEvalReal_mem_Ioo hm v hv hy.1 hy.2, rfl⟩

/-- Prefix nesting for closed cylinder intervals:
`cylinderClosed m (u ++ v) ⊆ cylinderClosed m u`. -/
theorem cylinderClosed_append_subset {m : ℕ} (hm : 1 ≤ m) {u v : List ℕ}
    (hu : ∀ a ∈ u, m ≤ a) (hv : ∀ a ∈ v, m ≤ a) :
    cylinderClosed m (u ++ v) ⊆ cylinderClosed m u := by
  intro x hx
  have huv : ∀ a ∈ u ++ v, m ≤ a := fun a ha ↦
    (List.mem_append.mp ha).elim (hu a) (hv a)
  rcases (mem_cylinderClosed_iff hm huv).mp hx with ⟨y, ⟨hy0, hyθ⟩, rfl⟩
  rw [finThetaEvalReal_append]
  refine (mem_cylinderClosed_iff hm hu).mpr ⟨_, ⟨?_, ?_⟩, rfl⟩
  · rcases eq_or_ne v [] with rfl | hv_ne
    · simpa using hy0
    · exact (finThetaEvalReal_pos hm hv_ne hv hy0).le
  · rcases eq_or_ne v [] with rfl | hv_ne
    · simpa using hyθ
    · rcases eq_or_lt_of_le hyθ with rfl | hyθ'
      · exact (finThetaEvalReal_theta_mem_Ioo hm hv_ne hv).2.le
      · rcases eq_or_lt_of_le hy0 with rfl | hy0'
        · exact (finThetaEvalReal_zero_mem_Ioc hm hv_ne hv).2
        · exact (finThetaEvalReal_mem_Ioo hm v hv hy0' hyθ').2.le

private lemma exists_diff_idx_of_not_prefix {α : Type*} {u v : List α}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ∃ (k : ℕ) (hku : k < u.length) (hkv : k < v.length), u[k] ≠ v[k] := by
  classical
  by_contra hall
  push Not at hall
  rcases le_total u.length v.length with hlen | hlen
  · apply h1
    exact List.prefix_iff_getElem.mpr ⟨hlen, fun i hi ↦ hall i hi (lt_of_lt_of_le hi hlen)⟩
  · apply h2
    exact List.prefix_iff_getElem.mpr
      ⟨hlen, fun i hi ↦ (hall i (lt_of_lt_of_le hi hlen) hi).symm⟩

/-- Disjointness of open cylinder intervals for prefix-incomparable digit lists. -/
theorem disjoint_cylinderOpen_of_not_prefix {m : ℕ} (hm : 1 ≤ m) {u v : List ℕ}
    (hu : ∀ a ∈ u, m ≤ a) (hv : ∀ a ∈ v, m ≤ a) (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    Disjoint (cylinderOpen m u) (cylinderOpen m v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  obtain ⟨y, hy, rfl⟩ := (mem_cylinderOpen_iff hm hu).mp hxu
  obtain ⟨z, hz, heq⟩ := (mem_cylinderOpen_iff hm hv).mp hxv
  obtain ⟨k, hku, hkv, hne⟩ := exists_diff_idx_of_not_prefix h1 h2
  have hdu := digit_finThetaEvalReal_of_mem_Ioo hm u hu hy.1 hy.2 hku
  have hdv := digit_finThetaEvalReal_of_mem_Ioo hm v hv hz.1 hz.2 hkv
  rw [heq, hdv, Nat.cast_inj] at hdu
  exact hne hdu.symm

/-- Disjointness of equal-length distinct cylinders. -/
theorem disjoint_cylinder_of_length_eq_ne {m : ℕ} {l₁ l₂ : List ℕ}
    (hlen : l₁.length = l₂.length) (hne : l₁ ≠ l₂) :
    Disjoint (cylinder m l₁) (cylinder m l₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : ¬ l₁ <+: l₂ := fun hp ↦ hne (hp.eq_of_length hlen)
  have h2 : ¬ l₂ <+: l₁ := fun hp ↦ hne (hp.eq_of_length hlen.symm).symm
  obtain ⟨k, hk₁, hk₂, hne_k⟩ := exists_diff_idx_of_not_prefix h1 h2
  have hd₁ := (mem_cylinder_iff.mp hx₁).2 k hk₁
  have hd₂ := (mem_cylinder_iff.mp hx₂).2 k hk₂
  rw [hd₁, Nat.cast_inj] at hd₂
  exact hne_k hd₂

/-- Antitonicity of bounded-digit prefix approximations $E_M^{n_2} \subseteq E_M^{n_1}$ for
$n_1 \le n_2$. -/
theorem exceptionalBoundedPrefix_antitone {m M n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    exceptionalBoundedPrefix m M n₂ ⊆ exceptionalBoundedPrefix m M n₁ := by
  intro x hx
  rcases mem_exceptionalBoundedPrefix_iff.mp hx with ⟨hxΩ, hdig⟩
  exact mem_exceptionalBoundedPrefix_iff.mpr ⟨hxΩ, fun i hi1 hin₁ ↦ hdig i hi1 (hin₁.trans hn)⟩

/-- Intersection identity $E_M = \bigcap_{n \ge 1} E_M^n$. -/
theorem iInter_exceptionalBoundedPrefix_eq (m M : ℕ) :
    (⋂ n : {n : ℕ // 1 ≤ n}, exceptionalBoundedPrefix m M n.1) = exceptionalBounded m M := by
  ext x
  simp only [Set.mem_iInter, mem_exceptionalBoundedPrefix_iff, mem_exceptionalBounded_iff]
  constructor
  · intro hx
    exact ⟨(hx ⟨1, le_rfl⟩).1, fun n hn ↦ (hx ⟨n, hn⟩).2 n hn le_rfl⟩
  · rintro ⟨hxΩ, hbd⟩ ⟨n, _⟩
    exact ⟨hxΩ, fun i hi1 _ ↦ hbd i hi1⟩

/-- Partition of $E_M^n$ into $n$-th order fundamental cylinders:
$E_M^n = \bigcup_{l \in \{m, \dots, M\}^n} I_n(l)$. -/
theorem exceptionalBoundedPrefix_eq_biUnion_cylinder (m M n : ℕ) :
    exceptionalBoundedPrefix m M n =
      ⋃ l ∈ {l : List ℕ | l.length = n ∧ ∀ a ∈ l, m ≤ a ∧ a ≤ M}, cylinder m l := by
  ext x
  simp only [mem_exceptionalBoundedPrefix_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_cylinder_iff]
  constructor
  · rintro ⟨hxΩ, hbd⟩
    have hfin : ∀ i, 1 ≤ i → i ≤ n → digit m i x ≠ ⊤ := fun i hi1 hin ↦
      lt_top_iff_ne_top.mp ((hbd i hi1 hin).2.trans_lt (ENat.natCast_lt_top M))
    refine ⟨(List.range n).map (fun j ↦ (digit m (j + 1) x).toNat), ⟨by simp, ?_⟩, hxΩ, ?_⟩
    · intro a ha
      rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
      have hj_lt : j < n := List.mem_range.mp hj
      have h := hbd (j + 1) (by omega) (by omega)
      rwa [← ENat.natCast_toNat (hfin (j + 1) (by omega) (by omega)), Nat.cast_le,
        Nat.cast_le] at h
    · intro i hi
      have hi_n : i < n := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact (ENat.natCast_toNat (hfin (i + 1) (by omega) (by omega))).symm
  · rintro ⟨l, ⟨hlen, hl_bd⟩, hxΩ, hdig⟩
    refine ⟨hxΩ, fun i hi1 hin ↦ ?_⟩
    have hi_lt : i - 1 < l.length := by omega
    have hi_eq : i - 1 + 1 = i := by omega
    have hd := hdig (i - 1) hi_lt
    rw [hi_eq] at hd
    have hmem : l[i - 1] ∈ l := List.getElem_mem hi_lt
    rw [hd, Nat.cast_le, Nat.cast_le]
    exact hl_bd l[i - 1] hmem

private lemma ediam_cylinderOpen_eq_closed {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    Metric.ediam (cylinderClosed m l) =
      ENNReal.ofReal (theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l))) ∧
    Metric.ediam (cylinderOpen m l) =
      ENNReal.ofReal (theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l))) := by
  have hdiff := convNum_div_convDen_sub_shift hm hl
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hden : 0 < convDen m l * (convDen m l + theta m * convDenPrev m l) := by positivity
  rw [cylinderClosed_def, cylinderOpen_def]
  rcases Nat.even_or_odd l.length with he | ho
  · have hlt := (cylinder_endpoints_lt hm hl).1 he
    simp only [he, ↓reduceIte, Real.ediam_Icc, Real.ediam_Ioo]
    have hsub : (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l) - convNum m l / convDen m l =
        theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
      rw [← neg_sub, hdiff, pow_succ, he.neg_one_pow, one_mul, neg_mul, neg_div, neg_neg, one_mul]
    rw [hsub]
    exact ⟨rfl, rfl⟩
  · have hlt := (cylinder_endpoints_lt hm hl).2 ho
    have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
    simp only [hne_ev, ↓reduceIte, Real.ediam_Icc, Real.ediam_Ioo]
    have hsub : convNum m l / convDen m l -
          (convNum m l + theta m * convNumPrev m l) /
            (convDen m l + theta m * convDenPrev m l) =
        theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
      rw [hdiff, pow_succ, ho.neg_one_pow, neg_one_mul, neg_neg, one_mul]
    rw [hsub]
    exact ⟨rfl, rfl⟩

/-- Exact extended diameter `Metric.ediam (cylinderClosed m l)`. -/
theorem ediam_cylinderClosed {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    Metric.ediam (cylinderClosed m l) =
      ENNReal.ofReal (theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l))) :=
  (ediam_cylinderOpen_eq_closed hm hl).1

/-- Exact extended diameter `Metric.ediam (cylinderOpen m l)`. -/
theorem ediam_cylinderOpen {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    Metric.ediam (cylinderOpen m l) =
      ENNReal.ofReal (theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l))) :=
  (ediam_cylinderOpen_eq_closed hm hl).2

/-- Exact extended diameter `Metric.ediam (cylinder m l)`. -/
theorem ediam_cylinder {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    Metric.ediam (cylinder m l) =
      ENNReal.ofReal (theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l))) := by
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  set L := theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l))
  have hL_pos : 0 < L := by positivity
  have h_sub_closed : cylinder m l ⊆ cylinderClosed m l := by
    intro x hx
    rcases (mem_cylinderHalfOpen_iff hm hl).mp (cylinder_subset_cylinderHalfOpen hm hl hx).1 with
      ⟨y, hy, rfl⟩
    exact (mem_cylinderClosed_iff hm hl).mpr ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩
  refine le_antisymm ((Metric.ediam_mono h_sub_closed).trans_eq (ediam_cylinderClosed hm hl)) ?_
  refine ENNReal.ofReal_le_of_le_toReal ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := min (ε / 2) (L / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδL : 2 * δ < L := by
    have : δ ≤ L / 4 := min_le_right _ _
    linarith
  have he0 : finThetaEvalReal m l 0 = convNum m l / convDen m l := by
    rw [finThetaEvalReal_eq_div hm hl le_rfl]
    simp
  have heθ : finThetaEvalReal m l (theta m) =
      (convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l) :=
    finThetaEvalReal_eq_div hm hl hθ.le
  set a := min (convNum m l / convDen m l)
    ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  set b := max (convNum m l / convDen m l)
    ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  have hab_eq : b - a = L := by
    have hdiff := convNum_div_convDen_sub_shift hm hl
    rcases Nat.even_or_odd l.length with he | ho
    · have hlt := (cylinder_endpoints_lt hm hl).1 he
      simp only [a, min_eq_left hlt.le, b, max_eq_right hlt.le, L]
      rw [← neg_sub, hdiff, pow_succ, he.neg_one_pow, one_mul, neg_mul, neg_div, neg_neg, one_mul]
    · have hlt := (cylinder_endpoints_lt hm hl).2 ho
      simp only [a, min_eq_right hlt.le, b, max_eq_left hlt.le, L]
      rw [hdiff, pow_succ, ho.neg_one_pow, neg_one_mul, neg_neg, one_mul]
  have ha0 : 0 ≤ a := by
    rcases eq_or_ne l [] with rfl | hl_ne
    · simp only [a, convNum_nil, convDen_nil, convNumPrev_nil, convDenPrev_nil,
        mul_one, zero_add, mul_zero, add_zero, div_one, le_min_iff, le_refl, true_and]
      exact hθ.le
    · have h1 := (finThetaEvalReal_zero_mem_Ioc hm hl_ne hl).1
      have h2 := (finThetaEvalReal_theta_mem_Ioo hm hl_ne hl).1
      rw [he0] at h1
      rw [heθ] at h2
      exact le_min h1.le h2.le
  have hbθ : b ≤ theta m := by
    rcases eq_or_ne l [] with rfl | hl_ne
    · simp only [b, convNum_nil, convDen_nil, convNumPrev_nil, convDenPrev_nil,
        mul_one, zero_add, mul_zero, add_zero, div_one, max_le_iff, le_refl, and_true]
      exact hθ.le
    · have h1 := (finThetaEvalReal_zero_mem_Ioc hm hl_ne hl).2
      have h2 := (finThetaEvalReal_theta_mem_Ioo hm hl_ne hl).2
      rw [he0] at h1
      rw [heθ] at h2
      exact max_le h1 h2.le
  obtain ⟨x₁, hirr₁, hx₁⟩ := exists_irrational_btwn (show a < a + δ by linarith)
  obtain ⟨x₂, hirr₂, hx₂⟩ := exists_irrational_btwn (show b - δ < b by linarith)
  have hx₁_cyl : x₁ ∈ cylinder m l := by
    refine cylinderOpen_inter_omegaSet_subset_cylinder hm hl ⟨?_, ?_⟩
    · rw [cylinderOpen_def]
      have hx₁' : a < x₁ ∧ x₁ < b := ⟨hx₁.1, hx₁.2.trans (by linarith)⟩
      rcases Nat.even_or_odd l.length with he | ho
      · have hlt := (cylinder_endpoints_lt hm hl).1 he
        simp only [a, min_eq_left hlt.le, b, max_eq_right hlt.le] at hx₁'
        simp [he, hx₁']
      · have hlt := (cylinder_endpoints_lt hm hl).2 ho
        have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
        simp only [a, min_eq_right hlt.le, b, max_eq_left hlt.le] at hx₁'
        simp [hne_ev, hx₁']
    · exact mem_omegaSet_iff.mpr
        ⟨ha0.trans hx₁.1.le, (hx₁.2.trans (by linarith)).trans_le hbθ, hirr₁⟩
  have hx₂_cyl : x₂ ∈ cylinder m l := by
    refine cylinderOpen_inter_omegaSet_subset_cylinder hm hl ⟨?_, ?_⟩
    · rw [cylinderOpen_def]
      have hx₂' : a < x₂ ∧ x₂ < b := ⟨(by linarith : a < b - δ).trans hx₂.1, hx₂.2⟩
      rcases Nat.even_or_odd l.length with he | ho
      · have hlt := (cylinder_endpoints_lt hm hl).1 he
        simp only [a, min_eq_left hlt.le, b, max_eq_right hlt.le] at hx₂'
        simp [he, hx₂']
      · have hlt := (cylinder_endpoints_lt hm hl).2 ho
        have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
        simp only [a, min_eq_right hlt.le, b, max_eq_left hlt.le] at hx₂'
        simp [hne_ev, hx₂']
    · exact mem_omegaSet_iff.mpr
        ⟨ha0.trans ((by linarith : a < b - δ).trans hx₂.1).le, hx₂.2.trans_le hbθ, hirr₂⟩
  have hdiam_ne_top : Metric.ediam (cylinder m l) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Metric.ediam_mono h_sub_closed).trans_eq (ediam_cylinderClosed hm hl))
  have hdist_le : dist x₁ x₂ ≤ (Metric.ediam (cylinder m l)).toReal :=
    Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hdiam_ne_top) hx₁_cyl hx₂_cyl
  have hdist_ge : L - ε ≤ dist x₁ x₂ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hx₁.2, hx₂.1]), neg_sub]
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    linarith [hx₁.2, hx₂.1]
  linarith

/-- Exact real diameter of a fundamental cylinder:
$|I_n(a_1, \dots, a_n)| = \frac{\theta}{q_n (q_n + \theta q_{n-1})}$. -/
theorem diam_cylinder {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    Metric.diam (cylinder m l) =
      theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hnn : 0 ≤ theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
    positivity
  rw [Metric.diam, ediam_cylinder hm hl, ENNReal.toReal_ofReal hnn]

/-- Positivity of `Metric.diam (cylinder m l)`. -/
theorem diam_cylinder_pos {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    0 < Metric.diam (cylinder m l) := by
  rw [diam_cylinder hm hl]
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  positivity

/-- Two-sided diameter bounds:
$\frac{\theta}{(1 + \theta^2) q_n^2} \le |I_n(a_1, \dots, a_n)| \le \frac{\theta}{q_n^2}$. -/
theorem diam_cylinder_bounds {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    theta m / ((1 + theta m ^ 2) * convDen m l ^ 2) ≤ Metric.diam (cylinder m l) ∧
      Metric.diam (cylinder m l) ≤ theta m / convDen m l ^ 2 := by
  rw [diam_cylinder hm hl]
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hle_prev := convDenPrev_le_theta_mul_convDen hm hl
  have hden_pos : 0 < convDen m l * (convDen m l + theta m * convDenPrev m l) := by positivity
  constructor
  · refine div_le_div_of_nonneg_left hθ.le hden_pos ?_
    calc
      convDen m l * (convDen m l + theta m * convDenPrev m l)
        ≤ convDen m l * (convDen m l + theta m * (theta m * convDen m l)) := by gcongr
      _ = (1 + theta m ^ 2) * convDen m l ^ 2 := by ring
  · refine div_le_div_of_nonneg_left hθ.le (by positivity) ?_
    calc
      convDen m l ^ 2 = convDen m l * (convDen m l + 0) := by ring
      _ ≤ convDen m l * (convDen m l + theta m * convDenPrev m l) := by gcongr; positivity

/-- One-step child cylinder diameter formula:
$|I_{n+1}(a_1, \dots, a_n, k)| =
\frac{\theta}{(k \theta q_n + q_{n-1})((k + 1)\theta q_n + q_{n-1})}$. -/
theorem diam_cylinder_append_singleton {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {k : ℕ} (hk : m ≤ k) :
    Metric.diam (cylinder m (l ++ [k])) =
      theta m /
        (((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
          (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l)) := by
  have hlk : ∀ a ∈ l ++ [k], m ≤ a := fun a ha ↦
    (List.mem_append.mp ha).elim (hl a) fun h ↦ by rwa [List.mem_singleton.mp h]
  rw [diam_cylinder hm hlk, convDen_append_singleton, convDenPrev_append_singleton]
  congr 2
  push_cast
  ring

/-- Uniform exponential diameter decay: $|I_n(l)| \le \theta (m + 1)^{-(n - 1)}$
for nonempty $l$. -/
theorem diam_cylinder_le_pow {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a) :
    Metric.diam (cylinder m l) ≤ theta m / ((m : ℝ) + 1) ^ (l.length - 1) := by
  have hbd := (diam_cylinder_bounds hm hl).2
  have hq := convDen_ge_pow hm hl_ne hl
  have hθ := theta_pos hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ (l.length - 1) := pow_pos hm1_pos _
  have hsq : ((m : ℝ) + 1) ^ (l.length - 1) ≤ convDen m l ^ 2 := by
    have h1 : (((l.length - 1 : ℕ) : ℝ)) = (l.length : ℝ) - 1 := by
      have hlen1 : 1 ≤ l.length := List.length_pos_of_ne_nil hl_ne
      rw [Nat.cast_sub hlen1, Nat.cast_one]
    calc
      ((m : ℝ) + 1) ^ (l.length - 1)
        = ((m : ℝ) + 1) ^ ((((l.length : ℝ) - 1) / 2) * 2) := by
          rw [← Real.rpow_natCast, h1, div_mul_cancel₀ _ (by norm_num)]
      _ = (((m : ℝ) + 1) ^ (((l.length : ℝ) - 1) / 2)) ^ (2 : ℕ) := by
          rw [Real.rpow_mul hm1_pos.le, Real.rpow_two]
      _ ≤ convDen m l ^ 2 := by gcongr
  exact hbd.trans (div_le_div_of_nonneg_left hθ.le hpow_pos hsq)

/-! ### Infinite $\theta$-Expansion Convergence and Digit Recovery -/

private lemma finThetaEvalSeq_append_split (m : ℕ) (α : ℕ → ℕ) (n k : ℕ) :
    finThetaEvalSeq m α (n + k) =
      finThetaEvalReal m ((List.range n).map α) (finThetaEvalSeq m (fun i ↦ α (n + i)) k) := by
  rw [finThetaEvalSeq_def, finThetaEvalSeq_def, ← finThetaEvalReal_zero_eq,
    ← finThetaEvalReal_zero_eq, ← finThetaEvalReal_append, List.range_add, List.map_append,
    List.map_map]
  rfl

private lemma abs_finThetaEvalSeq_add_sub {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) {n k : ℕ} (hk : 1 ≤ k) :
    |finThetaEvalSeq m α (n + k) - finThetaEvalSeq m α n| ≤
      theta m / ((m : ℝ) + 1) ^ (n - 1) := by
  set l := (List.range n).map α
  have hl : ∀ a ∈ l, m ≤ a := fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hα i
  have htail : finThetaEvalSeq m (fun i ↦ α (n + i)) k ∈ Set.Icc 0 (theta m) := by
    rw [finThetaEvalSeq_def, ← finThetaEvalReal_zero_eq]
    have hne : (List.range k).map (fun i ↦ α (n + i)) ≠ [] := by
      simp [List.range_eq_nil, Nat.pos_iff_ne_zero.mp hk]
    have hmem := finThetaEvalReal_zero_mem_Ioc hm hne fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      exact hα (n + i)
    exact ⟨hmem.1.le, hmem.2⟩
  have hsplit : finThetaEvalSeq m α (n + k) =
      finThetaEvalReal m l (finThetaEvalSeq m (fun i ↦ α (n + i)) k) :=
    finThetaEvalSeq_append_split m α n k
  have hseq_n : finThetaEvalSeq m α n = finThetaEvalReal m l 0 := by
    rw [finThetaEvalSeq_def, finThetaEvalReal_zero_eq]
  rw [hsplit, hseq_n]
  have h1 := (mem_cylinderClosed_iff hm hl).mpr
    ⟨finThetaEvalSeq m (fun i ↦ α (n + i)) k, htail, rfl⟩
  have h2 := (mem_cylinderClosed_iff hm hl).mpr
    ⟨0, ⟨le_rfl, (theta_pos hm).le⟩, rfl⟩
  have hdiam_eq : Metric.diam (cylinderClosed m l) =
      theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
    have hθ := theta_pos hm
    have hq := convDen_pos hm hl
    have hqp := convDenPrev_nonneg hm hl
    have hnn : 0 ≤ theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
      positivity
    rw [Metric.diam, ediam_cylinderClosed hm hl, ENNReal.toReal_ofReal hnn]
  have hne_top : Metric.ediam (cylinderClosed m l) ≠ ⊤ := by
    rw [ediam_cylinderClosed hm hl]
    exact ENNReal.ofReal_ne_top
  have hdist : |finThetaEvalReal m l (finThetaEvalSeq m (fun i ↦ α (n + i)) k) -
      finThetaEvalReal m l 0| ≤ Metric.diam (cylinderClosed m l) := by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hne_top) h1 h2
  rcases eq_or_ne n 0 with rfl | hn_ne
  · have hθ := theta_pos hm
    have hq := convDen_pos hm hl
    have hqp := convDenPrev_nonneg hm hl
    have hle1 : Metric.diam (cylinderClosed m l) ≤ theta m / convDen m l ^ 2 := by
      rw [hdiam_eq]
      refine div_le_div_of_nonneg_left hθ.le (by positivity) ?_
      calc
        convDen m l ^ 2 = convDen m l * (convDen m l + 0) := by ring
        _ ≤ convDen m l * (convDen m l + theta m * convDenPrev m l) := by gcongr; positivity
    simpa [l] using hdist.trans hle1
  · have hl_ne : l ≠ [] := by simp [l, List.range_eq_nil, hn_ne]
    have hlen_l : l.length = n := by simp [l]
    have hdiam_cyl : Metric.diam (cylinderClosed m l) = Metric.diam (cylinder m l) := by
      rw [hdiam_eq, diam_cylinder hm hl]
    have hpow := diam_cylinder_le_pow hm hl_ne hl
    rw [hlen_l] at hpow
    exact hdist.trans (hdiam_cyl ▸ hpow)

/-- Convergence of finite $\theta$-expansion convergents `finThetaEvalSeq m α n` to
`infThetaEval m α` for any sequence `α : ℕ → ℕ` with `∀ i, m ≤ α i`. -/
theorem tendsto_finThetaEvalSeq {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ} (hα : ∀ i, m ≤ α i) :
    Tendsto (finThetaEvalSeq m α) atTop (𝓝 (infThetaEval m α)) := by
  have hcauchy : CauchySeq (finThetaEvalSeq m α) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε (theta_pos hm)) (inv_lt_one_of_one_lt₀ hm1_gt)
    refine ⟨N + 1, fun p hp q hq ↦ ?_⟩
    wlog hpq : p ≤ q generalizing p q
    · exact dist_comm (finThetaEvalSeq m α p) (finThetaEvalSeq m α q) ▸
        this q hq p hp (le_of_not_ge hpq)
    rcases eq_or_lt_of_le hpq with rfl | hpq_lt
    · simpa using hε
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpq_lt
      rw [Real.dist_eq, abs_sub_comm, add_assoc, add_comm k 1]
      have hbd := abs_finThetaEvalSeq_add_sub hm hα (n := p) (k := 1 + k) (by omega)
      refine hbd.trans_lt ?_
      have hθ := theta_pos hm
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle_pow : ((m : ℝ) + 1) ^ N ≤ ((m : ℝ) + 1) ^ (p - 1) :=
        pow_le_pow_right₀ hm1_gt.le (by omega)
      have hdiv_lt : theta m / ((m : ℝ) + 1) ^ (p - 1) < ε := by
        calc
          theta m / ((m : ℝ) + 1) ^ (p - 1) ≤ theta m / ((m : ℝ) + 1) ^ N :=
            div_le_div_of_nonneg_left hθ.le (pow_pos hm1_pos N) hle_pow
          _ = theta m * (((m : ℝ) + 1)⁻¹ ^ N) := by rw [inv_pow, div_eq_mul_inv]
          _ < theta m * (ε / theta m) := mul_lt_mul_of_pos_left hN hθ
          _ = ε := mul_div_cancel₀ ε hθ.ne'
      exact hdiv_lt
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [infThetaEval_def, hL.limUnder_eq]
  exact hL

private lemma continuousOn_finThetaEvalReal {m : ℕ} (hm : 1 ≤ m) (l : List ℕ)
    (hl : ∀ a ∈ l, m ≤ a) :
    ContinuousOn (finThetaEvalReal m l) (Set.Ici 0) := by
  induction l with
  | nil =>
    have hid : finThetaEvalReal m [] = id := by
      ext t
      simp
    rw [hid]
    exact continuousOn_id
  | cons a rest ih =>
    have ha : m ≤ a := hl a List.mem_cons_self
    have hrest : ∀ b ∈ rest, m ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    have hθ := theta_pos hm
    have ha_pos : 0 < (a : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm ha)) hθ
    have hcont : ContinuousOn (fun t ↦ ((a : ℝ) * theta m + finThetaEvalReal m rest t)⁻¹)
        (Set.Ici 0) := by
      refine ContinuousOn.inv₀ (continuousOn_const.add (ih hrest)) fun t ht ↦ ?_
      rw [Set.mem_Ici] at ht
      have htail : 0 ≤ finThetaEvalReal m rest t := by
        rw [finThetaEvalReal_eq_div hm hrest ht]
        have hq := convDen_pos hm hrest
        have hqp := convDenPrev_nonneg hm hrest
        exact div_nonneg
          (add_nonneg (convNum_nonneg hm hrest) (mul_nonneg ht (convNumPrev_nonneg hm hrest)))
          (by positivity)
      linarith [ha_pos, htail]
    exact hcont.congr fun t _ ↦ finThetaEvalReal_cons m a rest t

/-- Recursive prefix splitting for infinite $\theta$-expansions:
`infThetaEval m α =
finThetaEvalReal m ((List.range n).map α) (infThetaEval m (fun i ↦ α (n + i)))`. -/
theorem infThetaEval_eq_finThetaEvalReal {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) (n : ℕ) :
    infThetaEval m α =
      finThetaEvalReal m ((List.range n).map α) (infThetaEval m fun i ↦ α (n + i)) := by
  have hshift : ∀ i, m ≤ α (n + i) := fun i ↦ hα (n + i)
  have ht1 : Tendsto (fun k ↦ finThetaEvalSeq m α (n + k)) atTop (𝓝 (infThetaEval m α)) := by
    simp_rw [add_comm n]
    exact (tendsto_finThetaEvalSeq hm hα).comp (tendsto_add_atTop_nat n)
  have ht_tail : Tendsto (finThetaEvalSeq m fun i ↦ α (n + i)) atTop
      (𝓝 (infThetaEval m fun i ↦ α (n + i))) :=
    tendsto_finThetaEvalSeq hm hshift
  have hnonneg : ∀ k, 0 ≤ finThetaEvalSeq m (fun i ↦ α (n + i)) k := by
    intro k
    rw [finThetaEvalSeq_def, ← finThetaEvalReal_zero_eq]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (finThetaEvalReal_zero_mem_Ioc hm (by simp [List.range_eq_nil, hk]) fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        exact hshift i).1.le
  have hlim_nonneg : 0 ≤ infThetaEval m fun i ↦ α (n + i) :=
    ge_of_tendsto ht_tail (Eventually.of_forall hnonneg)
  have hl : ∀ a ∈ (List.range n).map α, m ≤ a := fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hα i
  have hcont : ContinuousWithinAt (finThetaEvalReal m ((List.range n).map α)) (Set.Ici 0)
      (infThetaEval m fun i ↦ α (n + i)) :=
    continuousOn_finThetaEvalReal hm _ hl _ hlim_nonneg
  have ht2 : Tendsto
      (fun k ↦ finThetaEvalReal m ((List.range n).map α)
        (finThetaEvalSeq m (fun i ↦ α (n + i)) k))
      atTop (𝓝 (finThetaEvalReal m ((List.range n).map α)
        (infThetaEval m fun i ↦ α (n + i)))) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tail
      (Eventually.of_forall hnonneg))
  have hcongr : (fun k ↦ finThetaEvalSeq m α (n + k)) =
      (fun k ↦ finThetaEvalReal m ((List.range n).map α)
        (finThetaEvalSeq m (fun i ↦ α (n + i)) k)) := by
    ext k
    exact finThetaEvalSeq_append_split m α n k
  rw [hcongr] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Strict interior inclusion: for any sequence `α : ℕ → ℕ` with `∀ i, m ≤ α i`,
`infThetaEval m α ∈ (0, theta m)`. -/
theorem infThetaEval_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ} (hα : ∀ i, m ≤ α i) :
    infThetaEval m α ∈ Set.Ioo 0 (theta m) := by
  have hsplit1 : infThetaEval m α =
      finThetaEvalReal m [α 0] (infThetaEval m fun i ↦ α (1 + i)) := by
    simpa using infThetaEval_eq_finThetaEvalReal hm hα 1
  have hr2 : (List.range 2).map α = [α 0, α 1] := by simp [List.range_succ]
  have hsplit3 : infThetaEval m α =
      finThetaEvalReal m [α 0, α 1] (infThetaEval m fun i ↦ α (2 + i)) := by
    simpa [hr2] using infThetaEval_eq_finThetaEvalReal hm hα 2
  have ht_tail1 : Tendsto (finThetaEvalSeq m fun i ↦ α (1 + i)) atTop
      (𝓝 (infThetaEval m fun i ↦ α (1 + i))) :=
    tendsto_finThetaEvalSeq hm fun i ↦ hα (1 + i)
  have ht_tail2 : Tendsto (finThetaEvalSeq m fun i ↦ α (2 + i)) atTop
      (𝓝 (infThetaEval m fun i ↦ α (2 + i))) :=
    tendsto_finThetaEvalSeq hm fun i ↦ hα (2 + i)
  have hy1_nn : 0 ≤ infThetaEval m fun i ↦ α (1 + i) := by
    refine ge_of_tendsto ht_tail1 (Eventually.of_forall fun k ↦ ?_)
    rw [finThetaEvalSeq_def, ← finThetaEvalReal_zero_eq]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (finThetaEvalReal_zero_mem_Ioc hm (by simp [List.range_eq_nil, hk]) fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        exact hα (1 + i)).1.le
  have hy2_nn : 0 ≤ infThetaEval m fun i ↦ α (2 + i) := by
    refine ge_of_tendsto ht_tail2 (Eventually.of_forall fun k ↦ ?_)
    rw [finThetaEvalSeq_def, ← finThetaEvalReal_zero_eq]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (finThetaEvalReal_zero_mem_Ioc hm (by simp [List.range_eq_nil, hk]) fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        exact hα (2 + i)).1.le
  have hpos : 0 < infThetaEval m α := by
    rw [hsplit1]
    exact finThetaEvalReal_pos hm (List.cons_ne_nil (α 0) [])
      (fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact hα 0) hy1_nn
  have hlt : infThetaEval m α < theta m := by
    rw [hsplit3]
    have hθ := theta_pos hm
    have h2_pos : 0 < finThetaEvalReal m [α 1] (infThetaEval m fun i ↦ α (2 + i)) :=
      finThetaEvalReal_pos hm (List.cons_ne_nil (α 1) [])
        (fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact hα 1) hy2_nn
    simp only [finThetaEvalReal_cons, finThetaEvalReal_nil] at h2_pos ⊢
    have ha0θ : (m : ℝ) * theta m ≤ (α 0 : ℝ) * theta m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hα 0)) hθ.le
    have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr hm) hθ
    calc
      ((α 0 : ℝ) * theta m + ((α 1 : ℝ) * theta m + infThetaEval m fun i ↦ α (2 + i))⁻¹)⁻¹
        < ((m : ℝ) * theta m)⁻¹ :=
          inv_lt_inv₀ (by linarith) hm_pos |>.mpr (by linarith)
      _ = theta m := inv_mul_theta_eq_theta hm
  exact ⟨hpos, hlt⟩

/-- Open cylinder membership for infinite $\theta$-expansions. -/
theorem infThetaEval_mem_cylinderOpen {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) (n : ℕ) :
    infThetaEval m α ∈ cylinderOpen m ((List.range n).map α) := by
  rw [infThetaEval_eq_finThetaEvalReal hm hα n]
  refine (mem_cylinderOpen_iff hm fun a ha ↦ ?_).mpr
    ⟨infThetaEval m fun i ↦ α (n + i), infThetaEval_mem_Ioo hm fun i ↦ hα (n + i), rfl⟩
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  exact hα i

/-- Closed cylinder membership for infinite $\theta$-expansions. -/
theorem infThetaEval_mem_cylinderClosed {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) (n : ℕ) :
    infThetaEval m α ∈ cylinderClosed m ((List.range n).map α) := by
  rw [infThetaEval_eq_finThetaEvalReal hm hα n]
  have hmem := infThetaEval_mem_Ioo hm fun i ↦ hα (n + i)
  refine (mem_cylinderClosed_iff hm fun a ha ↦ ?_).mpr
    ⟨infThetaEval m fun i ↦ α (n + i), ⟨hmem.1.le, hmem.2.le⟩, rfl⟩
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  exact hα i

/-- Exact digit recovery for infinite $\theta$-expansions:
$a_{n+1}([\alpha_0 \theta, \alpha_1 \theta, \dots]) = \alpha_n$ for every $n \in \mathbb{N}$. -/
theorem digit_infThetaEval {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ} (hα : ∀ i, m ≤ α i) (n : ℕ) :
    digit m (n + 1) (infThetaEval m α) = (α n : ℕ∞) := by
  have hopen := infThetaEval_mem_cylinderOpen hm hα (n + 1)
  rcases (mem_cylinderOpen_iff hm fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hα i).mp hopen with ⟨y, hy, heq⟩
  have hlt : n < ((List.range (n + 1)).map α).length := by simp
  have hd := digit_finThetaEvalReal_of_mem_Ioo hm ((List.range (n + 1)).map α)
    (fun a ha ↦ by rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact hα i) hy.1 hy.2 hlt
  rw [← heq] at hd
  simpa using hd

/-- Injectivity of `infThetaEval m` on sequences `α : ℕ → ℕ` with `∀ i, m ≤ α i`. -/
theorem infThetaEval_injective {m : ℕ} (hm : 1 ≤ m) {α β : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) (hβ : ∀ i, m ≤ β i)
    (heq : infThetaEval m α = infThetaEval m β) : α = β := by
  ext n
  have hdα := digit_infThetaEval hm hα n
  have hdβ := digit_infThetaEval hm hβ n
  rw [heq, hdβ, Nat.cast_inj] at hdα
  exact hdα.symm

/-- Reconstruction theorem: any $x \in [0, \theta)$ whose partial quotients are all finite
equals `infThetaEval m (fun n ↦ (digit m (n + 1) x).toNat)`. -/
theorem eq_infThetaEval_of_digit_ne_top {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hxθ : x < theta m) (hfin : ∀ n, 1 ≤ n → digit m n x ≠ ⊤) :
    (∀ n, m ≤ (digit m (n + 1) x).toNat) ∧
      x = infThetaEval m (fun n ↦ (digit m (n + 1) x).toNat) := by
  set α : ℕ → ℕ := fun n ↦ (digit m (n + 1) x).toNat
  have hα : ∀ n, m ≤ α n := by
    intro n
    have hne : digit m (n + 1) x ≠ ⊤ := hfin (n + 1) (by omega)
    have hIco := gaussMap_iterate_mem_Ico hm hx0 hxθ n
    have hne0 : (gaussMap m)^[n] x ≠ 0 := by
      intro hz
      apply hne
      rw [digit_add_one, hz, digitOne_zero]
    have hle := le_digitOne_of_mem_Ioc hm (lt_of_le_of_ne hIco.1 hne0.symm) hIco.2.le
    rw [← digit_add_one, ← ENat.natCast_toNat hne, Nat.cast_le] at hle
    exact hle
  refine ⟨hα, ?_⟩
  have ht1 : Tendsto (fun n : ℕ ↦ finThetaEvalSeq m α n) atTop (𝓝 (infThetaEval m α)) :=
    tendsto_finThetaEvalSeq hm hα
  have ht2 : Tendsto (fun n : ℕ ↦ finThetaEvalSeq m α n) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε (theta_pos hm)) (inv_lt_one_of_one_lt₀ hm1_gt)
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    set l := (List.range n).map α
    have hl : ∀ a ∈ l, m ≤ a := fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      exact hα i
    have hlen_l : l.length = n := by simp [l]
    have hdig : ∀ (i : ℕ) (hi : i < l.length), digit m (i + 1) x = (l[i] : ℕ∞) := by
      intro i hi
      have hget : l[i] = α i := by simp [l]
      rw [hget]
      exact (ENat.natCast_toNat (hfin (i + 1) (by omega))).symm
    have hx_eq := eq_finThetaEvalReal_of_digits hm hx0 hxθ hdig
    have htail_Ico := gaussMap_iterate_mem_Ico hm hx0 hxθ n
    have hx_closed : x ∈ cylinderClosed m l := by
      rw [hx_eq]
      refine (mem_cylinderClosed_iff hm hl).mpr ⟨(gaussMap m)^[l.length] x, ?_, rfl⟩
      rw [hlen_l]
      exact ⟨htail_Ico.1, htail_Ico.2.le⟩
    have hf_closed : finThetaEvalSeq m α n ∈ cylinderClosed m l := by
      rw [finThetaEvalSeq_def, ← finThetaEvalReal_zero_eq]
      exact (mem_cylinderClosed_iff hm hl).mpr ⟨0, ⟨le_rfl, (theta_pos hm).le⟩, rfl⟩
    have hdiam_eq : Metric.diam (cylinderClosed m l) =
        theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
      have hθ := theta_pos hm
      have hq := convDen_pos hm hl
      have hqp := convDenPrev_nonneg hm hl
      have hnn : 0 ≤ theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
        positivity
      rw [Metric.diam, ediam_cylinderClosed hm hl, ENNReal.toReal_ofReal hnn]
    have hne_top : Metric.ediam (cylinderClosed m l) ≠ ⊤ := by
      rw [ediam_cylinderClosed hm hl]
      exact ENNReal.ofReal_ne_top
    have hdist : dist (finThetaEvalSeq m α n) x ≤ Metric.diam (cylinderClosed m l) :=
      Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hne_top) hf_closed hx_closed
    have hl_ne : l ≠ [] := by
      have : n ≠ 0 := by omega
      simp [l, List.range_eq_nil, this]
    have hdiam_cyl : Metric.diam (cylinderClosed m l) = Metric.diam (cylinder m l) := by
      rw [hdiam_eq, diam_cylinder hm hl]
    have hpow := diam_cylinder_le_pow hm hl_ne hl
    rw [hlen_l] at hpow
    have hθ := theta_pos hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle_pow : ((m : ℝ) + 1) ^ N ≤ ((m : ℝ) + 1) ^ (n - 1) :=
      pow_le_pow_right₀ hm1_gt.le (by omega)
    have hdiv_lt : theta m / ((m : ℝ) + 1) ^ (n - 1) < ε := by
      calc
        theta m / ((m : ℝ) + 1) ^ (n - 1) ≤ theta m / ((m : ℝ) + 1) ^ N :=
          div_le_div_of_nonneg_left hθ.le (pow_pos hm1_pos N) hle_pow
        _ = theta m * (((m : ℝ) + 1)⁻¹ ^ N) := by rw [inv_pow, div_eq_mul_inv]
        _ < theta m * (ε / theta m) := mul_lt_mul_of_pos_left hN hθ
        _ = ε := mul_div_cancel₀ ε hθ.ne'
    exact (hdist.trans (hdiam_cyl ▸ hpow)).trans_lt hdiv_lt
  exact tendsto_nhds_unique ht2 ht1

/-- Hausdorff dimension invariance under removal of any countable set $T$:
$\dim_H(S \setminus T) = \dim_H(S)$. -/
theorem dimH_sdiff_countable (S T : Set ℝ) (hT : T.Countable) :
    dimH (S \ T) = dimH S := by
  refine le_antisymm (dimH_mono Set.sdiff_subset) ?_
  have hsub : S ⊆ (S \ T) ∪ T := Set.subset_sdiff_union S T
  calc
    dimH S ≤ dimH ((S \ T) ∪ T) := dimH_mono hsub
    _ = max (dimH (S \ T)) (dimH T) := dimH_union (S \ T) T
    _ = max (dimH (S \ T)) 0 := by rw [hT.dimH_zero]
    _ = dimH (S \ T) := by simp

/-- Irrational element of $\Omega = [0, 1/\sqrt{2}) \setminus \mathbb{Q}$ with finite
$\theta$-expansion: $x = \sqrt{2} / 3 \in \Omega$ has $a_1(x) = 3$ and $a_2(x) = \infty$. -/
theorem counterexample_irrational_finite_theta_expansion :
    let x : ℝ := Real.sqrt 2 / 3
    x ∈ omegaSet 2 ∧ digit 2 1 x = 3 ∧ digit 2 2 x = ⊤ := by
  intro x
  have hθ2 : theta 2 = (Real.sqrt 2)⁻¹ := by simp [theta_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational x := by
    rw [show x = Real.sqrt 2 * ((1 / 3 : ℚ) : ℝ) by push_cast; ring]
    exact irrational_sqrt_two.mul_ratCast (q := (1 / 3 : ℚ)) (by norm_num)
  have hxΩ : x ∈ omegaSet 2 := by
    rw [mem_omegaSet_iff]
    refine ⟨by positivity, ?_, hirr⟩
    rw [hθ2, ← one_div, div_lt_div_iff₀ (by norm_num) hsqrt_pos]
    nlinarith [hsq2]
  have hx_ne : x ≠ 0 := by positivity
  have hmul : (x * theta 2)⁻¹ = (3 : ℝ) := by
    simp only [x, hθ2]
    field_simp [hsqrt_pos.ne']
  have hd1 : digit 2 1 x = 3 := by
    rw [digit_one, digitOne_of_ne_zero hx_ne, hmul]
    simp
  have hgauss : gaussMap 2 x = 0 := by
    rw [gaussMap_of_ne_zero hx_ne, hmul]
    simp only [Int.floor_ofNat, Int.cast_ofNat, x, hθ2]
    field_simp [hsqrt_pos.ne']
    ring
  have hd2 : digit 2 2 x = ⊤ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, digit_add_one, Function.iterate_one, hgauss, digitOne_zero]
  exact ⟨hxΩ, hd1, hd2⟩

/-- Rational number $z = 1/2 \notin \Omega$ with an infinite periodic $\theta$-expansion for
$m = 2$ ($\theta = 1/\sqrt{2}$): $z = [2\theta, \overline{2\theta, 4\theta}]$ has all partial
quotients in $\{2, 4\} \subseteq [2, 4]$. -/
theorem counterexample_rational_infinite_theta_expansion :
    let z : ℝ := 1 / 2
    z ∈ Set.Ico 0 (theta 2) ∧
      z ∉ omegaSet 2 ∧
      (∀ n, 1 ≤ n → (2 : ℕ∞) ≤ digit 2 n z ∧ digit 2 n z ≤ (4 : ℕ∞)) := by
  intro z
  have hθ2 : theta 2 = (Real.sqrt 2)⁻¹ := by simp [theta_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by nlinarith [hsq2, hsqrt_pos]
  have hzIco : z ∈ Set.Ico 0 (theta 2) := by
    refine ⟨by norm_num, ?_⟩
    rw [hθ2, ← one_div]
    exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt2
  have hzNotΩ : z ∉ omegaSet 2 := by
    intro hmem
    exact (mem_omegaSet_iff.mp hmem).2.2.ne_rat (1 / 2 : ℚ) (by push_cast; rfl)
  set u : ℝ := 2 - Real.sqrt 2
  set v : ℝ := 1 - Real.sqrt 2 / 2
  have hu_ne : u ≠ 0 := by linarith [hsqrt_lt2]
  have hv_ne : v ≠ 0 := by
    intro h
    dsimp only [v] at h
    have h2 : Real.sqrt 2 = 2 := by linarith
    exact absurd (congrArg (· ^ 2) h2) (by norm_num [hsq2])
  have hu_inv : (u * theta 2)⁻¹ = Real.sqrt 2 + 1 := by
    simp only [u, hθ2]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq2]
  have hv_inv : (v * theta 2)⁻¹ = 2 * Real.sqrt 2 + 2 := by
    simp only [v, hθ2]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq2]
  have hfl_u : ⌊(u * theta 2)⁻¹⌋ = 2 := by
    rw [hu_inv]
    exact Int.floor_eq_iff.mpr
      ⟨by norm_num; nlinarith [hsq2, hsqrt_pos], by norm_num; nlinarith [hsq2, hsqrt_pos]⟩
  have hfl_v : ⌊(v * theta 2)⁻¹⌋ = 4 := by
    rw [hv_inv]
    exact Int.floor_eq_iff.mpr
      ⟨by norm_num; nlinarith [hsq2, hsqrt_pos], by norm_num; nlinarith [hsq2, hsqrt_pos]⟩
  have hgu : gaussMap 2 u = v := by
    rw [gaussMap_of_ne_zero hu_ne, hfl_u, Int.cast_ofNat]
    simp only [u, v, hθ2]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq2]
  have hgv : gaussMap 2 v = u := by
    rw [gaussMap_of_ne_zero hv_ne, hfl_v, Int.cast_ofNat]
    simp only [u, v, hθ2]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq2]
  have hdu : digitOne 2 u = 2 := by
    rw [digitOne_of_ne_zero hu_ne, hfl_u]
    rfl
  have hdv : digitOne 2 v = 4 := by
    rw [digitOne_of_ne_zero hv_ne, hfl_v]
    rfl
  have hz_ne : z ≠ 0 := by norm_num
  have hfl_z : ⌊(z * theta 2)⁻¹⌋ = 2 := by
    have hz_inv : (z * theta 2)⁻¹ = 2 * Real.sqrt 2 := by
      simp only [z, hθ2]
      field_simp [hsqrt_pos.ne']
    rw [hz_inv]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num; nlinarith [hsq2, hsqrt_pos]⟩
  have hgz : gaussMap 2 z = u := by
    rw [gaussMap_of_ne_zero hz_ne, hfl_z, Int.cast_ofNat]
    simp only [z, u, hθ2]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq2]
  have hdz : digitOne 2 z = 2 := by
    rw [digitOne_of_ne_zero hz_ne, hfl_z]
    rfl
  have hiter : ∀ k : ℕ, (gaussMap 2)^[k + 1] z = if Even k then u else v := by
    intro k
    induction k with
    | zero => simpa using hgz
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases Nat.even_or_odd r with he | ho
      · have hodd : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr he.add_one
        simp [he, hodd, hgu]
      · have hev : Even (r + 1) := ho.add_one
        simp [Nat.not_even_iff_odd.mpr ho, hev, hgv]
  refine ⟨hzIco, hzNotΩ, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · rw [digit_one, hdz]
    exact ⟨le_rfl, by norm_num⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 = (k + 1) + 1 from rfl, digit_add_one, hiter k]
    rcases Nat.even_or_odd k with he | ho
    · simp only [he, ↓reduceIte, hdu]
      exact ⟨le_rfl, by norm_num⟩
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, hdv]
      exact ⟨by norm_num, le_rfl⟩

end Papers.arxiv_2309_12662
