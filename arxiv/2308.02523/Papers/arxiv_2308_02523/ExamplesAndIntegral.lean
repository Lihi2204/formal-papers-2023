module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed points of four generalized contractive mappings in ordered partial metric
   spaces", arXiv:2308.02523 (v1), https://arxiv.org/abs/2308.02523. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02523.CommonFixedPoint
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Example 2.2, Remark 2.5, and Implicit Integral Equations

Formalization of Example 2.2 (`NaSeExample2.2`), Remark 2.5, and Section 3 (implicit integral
equations) of Talat Nazir and Sergei Silvestrov, *Unique common fixed points of four generalized
contractive mappings in ordered partial metric spaces* (`arXiv:2308.02523v1`), under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Example 2.2 (`NaSeExample2.2`)**: `ex22PartialDist`, `isPartialMetric_ex22PartialDist`,
  `ex22Psi`, `isDoricPsi_ex22Psi`, `ex22Phi`, `isDoricPhi_ex22Phi`, `ex22F`, `ex22G`, `ex22T`,
  `ex22S`; errata `example2_2_not_complete` and `example2_2_contraction_fails`; sharp repair
  `Ex22Domain`, `example2_2_repaired`, `example2_2_repaired_k2`.
- **Remark 2.5**: `remark2_5_dutta_choudhury_specialCase`, `remark2_5_metric_contraction_fails`,
  `remark2_5_fourMap_generalization`.
- **Section 3 (`t.OMSeq1.16`)**: `NonnegContinuousOmega`, errata
  `section3_max_sup_not_partialMetric` and `section3_max_essSup_not_partialMetric_L2`, direct
  zero solution `section3_zero_is_direct_solution`, repaired partial metric `supPlusPartialDist`
  (`isPartialMetric_supPlusPartialDist`, `not_isMetric_supPlusPartialDist`,
  `isMetricLikeComplete_supPlusPartialDist`), and `section3_integral_equation_repaired`.
-/

public section

namespace Papers.arxiv_2308_02523

open Filter Set MeasureTheory PaperLib
open scoped Topology

/-! ### Example 2.2: Definitions and Basic Properties -/

section Example22Definitions

/-- The piecewise partial metric on $[0, \infty)$ from Example 2.2:
$p(x, y) = |x - y|$ when $x, y < 1$, and $p(x, y) = \max\{x, y\}$ otherwise. -/
noncomputable def ex22PartialDist (x y : ℝ) : ℝ :=
  if x < 1 ∧ y < 1 then |x - y| else max x y

/-- Definitional unfolding of `ex22PartialDist`. -/
lemma ex22PartialDist_def :
    ex22PartialDist = fun x y : ℝ ↦ if x < 1 ∧ y < 1 then |x - y| else max x y := by rfl

/-- Pointwise evaluation of `ex22PartialDist`. -/
@[simp, grind =]
lemma ex22PartialDist_apply (x y : ℝ) :
    ex22PartialDist x y = if x < 1 ∧ y < 1 then |x - y| else max x y := by rfl

/-- Symmetry of `ex22PartialDist`. -/
lemma ex22PartialDist_symm (x y : ℝ) : ex22PartialDist x y = ex22PartialDist y x := by
  simp only [ex22PartialDist_apply, and_comm, abs_sub_comm, max_comm]

/-- `ex22PartialDist` satisfies the partial metric axioms on $[0, \infty)$. -/
theorem isPartialMetric_ex22PartialDist :
    Metric.IsPartialMetric (fun x y : Ici (0 : ℝ) ↦ ex22PartialDist x.1 y.1) := by
  rw [Metric.isPartialMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ex22PartialDist_symm x.1 y.1,
    fun x y z ↦ ?_⟩
  · rw [ex22PartialDist_apply]
    split_ifs <;> [exact abs_nonneg _; exact le_trans x.2 (le_max_left _ _)]
  · refine ⟨by rintro rfl; simp only [and_self], fun ⟨h1, h2⟩ ↦ Subtype.ext ?_⟩
    by_cases hx : x.1 < 1 <;> by_cases hy : y.1 < 1 <;>
      simp only [ex22PartialDist_apply, hx, hy, and_self, ↓reduceIte, sub_self, abs_zero,
        max_self] at h1 h2
    · exact sub_eq_zero.mp (abs_eq_zero.mp h2.symm)
    · linarith [x.2]
    · linarith [y.2]
    · exact h1
  · simp only [ex22PartialDist_apply, and_self, sub_self, abs_zero, max_self]
    by_cases hx : x.1 < 1 <;> by_cases hy : y.1 < 1 <;>
      simp only [hx, hy, and_self, and_false, false_and, ↓reduceIte, le_max_left]
    · exact abs_nonneg _
    · exact le_trans x.2 (le_max_left _ _)
  · simp only [ex22PartialDist_apply]
    by_cases hy : y.1 < 1
    · by_cases hx : x.1 < 1 <;> by_cases hz : z.1 < 1 <;>
        simp only [hx, hy, hz, and_self, and_true, and_false, ↓reduceIte, sub_self, abs_zero,
          sub_zero] <;> first
        | exact abs_sub_le x.1 y.1 z.1
        | exact max_le
            (by linarith [le_max_left x.1 y.1, le_max_right y.1 z.1,
              abs_nonneg (x.1 - y.1), abs_nonneg (y.1 - z.1)])
            (by linarith [le_max_left x.1 y.1, le_max_right y.1 z.1,
              abs_nonneg (x.1 - y.1), abs_nonneg (y.1 - z.1)])
    · have hy1 : 1 ≤ y.1 := not_lt.mp hy
      simp only [hy, and_false, false_and, ↓reduceIte, max_self]; split_ifs with hxz
      · have habs : |x.1 - z.1| ≤ 1 := abs_le.mpr
          ⟨by linarith [show 0 ≤ x.1 from x.2, hxz.2], by linarith [show 0 ≤ z.1 from z.2, hxz.1]⟩
        linarith [habs, hy1, le_max_right x.1 y.1, le_max_left y.1 z.1]
      · exact max_le (by linarith [le_max_left x.1 y.1, le_max_left y.1 z.1])
          (by linarith [le_max_right x.1 y.1, le_max_right y.1 z.1])

/-- The Dorić upper control function $\psi$ from Example 2.2. -/
noncomputable def ex22Psi (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 / 3 then 3 * t else if 1 / 3 < t ∧ t ≤ 1 then 1 else t

/-- Definitional unfolding of `ex22Psi`. -/
lemma ex22Psi_def :
    ex22Psi = fun t : ℝ ↦
      if 0 ≤ t ∧ t ≤ 1 / 3 then 3 * t else if 1 / 3 < t ∧ t ≤ 1 then 1 else t := by rfl

/-- Pointwise evaluation of `ex22Psi`. -/
@[simp, grind =]
lemma ex22Psi_apply (t : ℝ) :
    ex22Psi t = if 0 ≤ t ∧ t ≤ 1 / 3 then 3 * t else if 1 / 3 < t ∧ t ≤ 1 then 1 else t := by
  rfl

private lemma ex22Psi_eqOn_Ici :
    EqOn ex22Psi (fun t : ℝ ↦ max (min (3 * t) 1) t) (Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht; rw [ex22Psi_apply]; dsimp only; split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right (by linarith [h2.1]), max_eq_left h2.2]
  · have ht1 : 1 < t := by
      by_contra hle
      rcases le_or_gt t (1 / 3) with h | h <;> [exact h1 ⟨ht0, h⟩; exact h2 ⟨h, not_lt.mp hle⟩]
    rw [min_eq_right (by linarith), max_eq_right ht1.le]

/-- `ex22Psi` is a Dorić upper control function (`IsDoricPsi`). -/
theorem isDoricPsi_ex22Psi : IsDoricPsi ex22Psi := by
  rw [isDoricPsi_iff]
  have hcont : ContinuousOn (fun t : ℝ ↦ max (min (3 * t) 1) t) (Ici 0) :=
    (((continuous_const.mul continuous_id).min continuous_const).max continuous_id).continuousOn
  have hmono : MonotoneOn (fun t : ℝ ↦ max (min (3 * t) 1) t) (Ici 0) :=
    fun _ _ _ _ hab ↦ max_le_max (min_le_min (by linarith) le_rfl) hab
  refine ⟨fun t ht ↦ ?_, hcont.congr ex22Psi_eqOn_Ici, hmono.congr ex22Psi_eqOn_Ici.symm,
    fun t ht ↦ ?_⟩
  · rw [mem_Ici, ex22Psi_eqOn_Ici ht]; exact le_trans ht (le_max_right _ _)
  · rw [ex22Psi_eqOn_Ici ht]
    exact ⟨fun h ↦ by linarith [le_max_right (min (3 * t) 1) t, show 0 ≤ t from ht],
      fun h ↦ by rw [h]; norm_num⟩

/-- The Dorić lower control function $\varphi$ from Example 2.2. -/
noncomputable def ex22Phi (t : ℝ) : ℝ :=
  if t = 0 then 0 else if 0 < t ∧ t ≤ 1 / 3 then t / 3 else 1 / 9

/-- Definitional unfolding of `ex22Phi`. -/
lemma ex22Phi_def :
    ex22Phi = fun t : ℝ ↦
      if t = 0 then 0 else if 0 < t ∧ t ≤ 1 / 3 then t / 3 else 1 / 9 := by rfl

/-- Pointwise evaluation of `ex22Phi`. -/
@[simp, grind =]
lemma ex22Phi_apply (t : ℝ) :
    ex22Phi t = if t = 0 then 0 else if 0 < t ∧ t ≤ 1 / 3 then t / 3 else 1 / 9 := by rfl

private lemma ex22Phi_eqOn_Ici :
    EqOn ex22Phi (fun t : ℝ ↦ min (t / 3) (1 / 9)) (Ici 0) := fun t ht ↦ by
  have ht0 : 0 ≤ t := ht; rw [ex22Phi_apply]; dsimp only; split_ifs with h0 h1
  · simp [h0]
  · exact (min_eq_left (by linarith [h1.2])).symm
  · have ht13 : 1 / 3 < t := by
      by_contra hle; exact h1 ⟨lt_of_le_of_ne ht0 (Ne.symm h0), not_lt.mp hle⟩
    exact (min_eq_right (by linarith)).symm

/-- `ex22Phi` is a Dorić lower control function (`IsDoricPhi`). -/
theorem isDoricPhi_ex22Phi : IsDoricPhi ex22Phi := by
  rw [isDoricPhi_iff]
  have hcont : ContinuousOn ex22Phi (Ici 0) :=
    ((continuous_id.div_const 3).min continuous_const).continuousOn.congr ex22Phi_eqOn_Ici
  refine ⟨fun t ht ↦ ?_, hcont.lowerSemicontinuousOn, fun t ht ↦ ?_⟩
  · rw [mem_Ici, ex22Phi_eqOn_Ici ht]
    exact le_min (by linarith [show 0 ≤ t from ht]) (by norm_num)
  · rw [ex22Phi_eqOn_Ici ht]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
    rcases min_cases (t / 3) (1 / 9) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- The mapping $f$ from Example 2.2. -/
noncomputable def ex22F (x : ℝ) : ℝ := if x ≤ 1 / 3 then x / 6 else 1 / 18

/-- Definitional unfolding of `ex22F`. -/
lemma ex22F_def : ex22F = fun x : ℝ ↦ if x ≤ 1 / 3 then x / 6 else 1 / 18 := by rfl

/-- Pointwise evaluation of `ex22F`. -/
@[simp, grind =]
lemma ex22F_apply (x : ℝ) : ex22F x = if x ≤ 1 / 3 then x / 6 else 1 / 18 := by rfl

/-- The mapping $g$ from Example 2.2. -/
noncomputable def ex22G (x : ℝ) : ℝ := if x ≤ 1 / 3 then 0 else 1 / 3

/-- Definitional unfolding of `ex22G`. -/
lemma ex22G_def : ex22G = fun x : ℝ ↦ if x ≤ 1 / 3 then 0 else 1 / 3 := by rfl

/-- Pointwise evaluation of `ex22G`. -/
@[simp, grind =]
lemma ex22G_apply (x : ℝ) : ex22G x = if x ≤ 1 / 3 then 0 else 1 / 3 := by rfl

/-- The mapping $T$ from Example 2.2 with upper parameter $k$. -/
noncomputable def ex22T (k x : ℝ) : ℝ := if x = 0 then 0 else if x ≤ 1 / 3 then x else k

/-- Definitional unfolding of `ex22T`. -/
lemma ex22T_def (k : ℝ) :
    ex22T k = fun x : ℝ ↦ if x = 0 then 0 else if x ≤ 1 / 3 then x else k := by rfl

/-- Pointwise evaluation of `ex22T`. -/
@[simp, grind =]
lemma ex22T_apply (k x : ℝ) :
    ex22T k x = if x = 0 then 0 else if x ≤ 1 / 3 then x else k := by rfl

/-- The mapping $S$ from Example 2.2 with upper parameter $k$. -/
noncomputable def ex22S (k x : ℝ) : ℝ := if x = 0 then 0 else if x ≤ 1 / 3 then 1 / 3 else k

/-- Definitional unfolding of `ex22S`. -/
lemma ex22S_def (k : ℝ) :
    ex22S k = fun x : ℝ ↦ if x = 0 then 0 else if x ≤ 1 / 3 then 1 / 3 else k := by rfl

/-- Pointwise evaluation of `ex22S`. -/
@[simp, grind =]
lemma ex22S_apply (k x : ℝ) :
    ex22S k x = if x = 0 then 0 else if x ≤ 1 / 3 then 1 / 3 else k := by rfl

end Example22Definitions

/-! ### Example 2.2 Erratum Disproofs -/

section Example22Errata

/-- Erratum 2.2(a): for every $k \ge 1$, the closed interval $[0, k]$ equipped with
`ex22PartialDist` is **not** a complete partial metric space, because the sequence
$x_n = 1 - 1 / (n + 2)$ is Cauchy in $[0, k]$ yet fails $p^S$-convergence to every $u \in [0, k]$.
-/
theorem example2_2_not_complete {k : ℝ} (hk : 1 ≤ k) :
    ¬ Metric.IsMetricLikeComplete (fun x y : Icc (0 : ℝ) k ↦ ex22PartialDist x.1 y.1) := by
  intro hcomp
  let x : ℕ → Icc (0 : ℝ) k := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2), by
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩⟩
  have hx_lt : ∀ n : ℕ, (x n).1 < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hx_tend : Tendsto (fun n : ℕ ↦ (x n).1) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0))
  have hsub : Tendsto (fun q : ℕ × ℕ ↦ |(x q.1).1 - (x q.2).1|) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [sub_self, abs_zero, Function.comp_apply] using
      ((hx_tend.comp tendsto_fst).sub (hx_tend.comp tendsto_snd)).abs
  have hp_zero : Tendsto (fun q : ℕ × ℕ ↦ ex22PartialDist (x q.1).1 (x q.2).1)
      (atTop ×ˢ atTop) (𝓝 0) := hsub.congr fun q ↦ by
    simp only [ex22PartialDist_apply, hx_lt q.1, hx_lt q.2, and_self, ↓reduceIte]
  obtain ⟨u, hu_tend, hu_prod⟩ := hcomp x ⟨0, hp_zero⟩
  have huu : ex22PartialDist u.1 u.1 = 0 := tendsto_nhds_unique hu_prod hp_zero
  by_cases hu_lt : u.1 < 1
  · have hlim : Tendsto (fun n ↦ ex22PartialDist (x n).1 u.1) atTop (𝓝 |1 - u.1|) :=
      ((hx_tend.sub tendsto_const_nhds).abs).congr fun n ↦ by
        simp only [ex22PartialDist_apply, hx_lt n, hu_lt, and_self, ↓reduceIte]
    have heq : |1 - u.1| = ex22PartialDist u.1 u.1 := tendsto_nhds_unique hlim hu_tend
    rw [huu, abs_eq_zero, sub_eq_zero] at heq; linarith
  · simp only [ex22PartialDist_apply, hu_lt, and_self, ↓reduceIte, max_self] at huu
    linarith [not_lt.mp hu_lt]

/-- Erratum 2.2(b): for $9/10 \le k < 10/9$, the generalized contraction in Example 2.2 fails at
$(x, y) = (0, k)$: $\psi(M_p(0, k)) - \varphi(M_p(0, k)) < \psi(p(f(0), g(k)))$. -/
theorem example2_2_contraction_fails {k : ℝ} (hk0 : 9 / 10 ≤ k) (hk1 : k < 10 / 9) :
    ex22Psi (fourMapMax ex22PartialDist ex22F ex22G (ex22S k) (ex22T k) 0 k) -
        ex22Phi (fourMapMax ex22PartialDist ex22F ex22G (ex22S k) (ex22T k) 0 k) <
      ex22Psi (ex22PartialDist (ex22F 0) (ex22G k)) := by
  have hf0 : ex22F 0 = 0 := by norm_num [ex22F_apply]
  have hS0 : ex22S k 0 = 0 := by simp [ex22S_apply]
  have hgk : ex22G k = 1 / 3 := by rw [ex22G_apply]; split_ifs <;> linarith
  have hTk : ex22T k k = k := by rw [ex22T_apply]; split_ifs <;> linarith
  have hψ_fg : ex22Psi (ex22PartialDist (ex22F 0) (ex22G k)) = 1 := by
    rw [hf0, hgk, ex22PartialDist_apply, ite_eq_left_iff.mpr fun h ↦ by norm_num at h]
    norm_num [ex22Psi_apply]
  have hp0k : ex22PartialDist 0 k = k := by
    rw [ex22PartialDist_apply]; split_ifs <;>
      [rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)]
  have hp13k : ex22PartialDist (1 / 3) k ≤ k := by
    rw [ex22PartialDist_apply]; split_ifs <;>
      [rw [abs_of_nonpos (by linarith)]; exact le_of_eq (max_eq_right (by linarith))]; linarith
  have hM : fourMapMax ex22PartialDist ex22F ex22G (ex22S k) (ex22T k) 0 k = k := by
    rw [fourMapMax_apply, hS0, hTk, hf0, hgk, hp0k,
      show ex22PartialDist 0 0 = 0 by simp [ex22PartialDist_apply],
      show ex22PartialDist 0 (1 / 3) = 1 / 3 by
        rw [ex22PartialDist_apply, ite_eq_left_iff.mpr fun h ↦ by norm_num at h]; norm_num]
    exact max_eq_left (max_le (by linarith) (max_le hp13k (by linarith)))
  rw [hM, hψ_fg, ex22Phi_apply, ex22Psi_apply]; split_ifs <;> linarith

end Example22Errata

/-! ### Sharp Repair of Example 2.2 -/

section Example22Repaired

/-- The repaired complete subspace $[0, 9/10] \cup [1, k]$ for Example 2.2 with $k \ge 10/9$. -/
abbrev Ex22Domain (k : ℝ) : Type :=
  { x : ℝ // (0 ≤ x ∧ x ≤ 9 / 10) ∨ (1 ≤ x ∧ x ≤ k) }

private lemma ex22Domain_nonneg {k : ℝ} (x : Ex22Domain k) : 0 ≤ x.1 := by
  rcases x.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- Every point of `Ex22Domain k` is mapped into `Ex22Domain k` by `ex22F`. -/
lemma ex22F_mem {k : ℝ} (x : Ex22Domain k) :
    (0 ≤ ex22F x.1 ∧ ex22F x.1 ≤ 9 / 10) ∨ (1 ≤ ex22F x.1 ∧ ex22F x.1 ≤ k) := by
  left; have := ex22Domain_nonneg x; rw [ex22F_apply]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Every point of `Ex22Domain k` is mapped into `Ex22Domain k` by `ex22G`. -/
lemma ex22G_mem {k : ℝ} (x : Ex22Domain k) :
    (0 ≤ ex22G x.1 ∧ ex22G x.1 ≤ 9 / 10) ∨ (1 ≤ ex22G x.1 ∧ ex22G x.1 ≤ k) := by
  left; rw [ex22G_apply]; split_ifs <;> constructor <;> norm_num

/-- Every point of `Ex22Domain k` is mapped into `Ex22Domain k` by `ex22S k` for $k \ge 10/9$. -/
lemma ex22S_mem {k : ℝ} (hk : 10 / 9 ≤ k) (x : Ex22Domain k) :
    (0 ≤ ex22S k x.1 ∧ ex22S k x.1 ≤ 9 / 10) ∨ (1 ≤ ex22S k x.1 ∧ ex22S k x.1 ≤ k) := by
  rw [ex22S_apply]; split_ifs
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  · exact Or.inr ⟨by linarith, le_rfl⟩

/-- Every point of `Ex22Domain k` is mapped into `Ex22Domain k` by `ex22T k` for $k \ge 10/9$. -/
lemma ex22T_mem {k : ℝ} (hk : 10 / 9 ≤ k) (x : Ex22Domain k) :
    (0 ≤ ex22T k x.1 ∧ ex22T k x.1 ≤ 9 / 10) ∨ (1 ≤ ex22T k x.1 ∧ ex22T k x.1 ≤ k) := by
  have hx0 := ex22Domain_nonneg x; rw [ex22T_apply]; split_ifs
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  · exact Or.inl ⟨hx0, by linarith⟩
  · exact Or.inr ⟨by linarith, le_rfl⟩

/-- Restriction of `ex22F` to `Ex22Domain k`. -/
noncomputable def ex22FDom (k : ℝ) (x : Ex22Domain k) : Ex22Domain k := ⟨ex22F x.1, ex22F_mem x⟩

/-- Real value of `ex22FDom`. -/
@[simp, grind =]
lemma ex22FDom_coe (k : ℝ) (x : Ex22Domain k) : (ex22FDom k x).1 = ex22F x.1 := by rfl

/-- Restriction of `ex22G` to `Ex22Domain k`. -/
noncomputable def ex22GDom (k : ℝ) (x : Ex22Domain k) : Ex22Domain k := ⟨ex22G x.1, ex22G_mem x⟩

/-- Real value of `ex22GDom`. -/
@[simp, grind =]
lemma ex22GDom_coe (k : ℝ) (x : Ex22Domain k) : (ex22GDom k x).1 = ex22G x.1 := by rfl

/-- Restriction of `ex22S k` to `Ex22Domain k` for $k \ge 10/9$. -/
noncomputable def ex22SDom (k : ℝ) (hk : 10 / 9 ≤ k) (x : Ex22Domain k) : Ex22Domain k :=
  ⟨ex22S k x.1, ex22S_mem hk x⟩

/-- Real value of `ex22SDom`. -/
@[simp, grind =]
lemma ex22SDom_coe (k : ℝ) (hk : 10 / 9 ≤ k) (x : Ex22Domain k) :
    (ex22SDom k hk x).1 = ex22S k x.1 := by rfl

/-- Restriction of `ex22T k` to `Ex22Domain k` for $k \ge 10/9$. -/
noncomputable def ex22TDom (k : ℝ) (hk : 10 / 9 ≤ k) (x : Ex22Domain k) : Ex22Domain k :=
  ⟨ex22T k x.1, ex22T_mem hk x⟩

/-- Real value of `ex22TDom`. -/
@[simp, grind =]
lemma ex22TDom_coe (k : ℝ) (hk : 10 / 9 ≤ k) (x : Ex22Domain k) :
    (ex22TDom k hk x).1 = ex22T k x.1 := by rfl

private lemma partialSymmDist_ex22_ge_abs (x y : Ici (0 : ℝ)) :
    |x.1 - y.1| ≤
      Metric.partialSymmDist (fun a b : Ici (0 : ℝ) ↦ ex22PartialDist a.1 b.1) x y := by
  have hx0 : 0 ≤ x.1 := x.2; have hy0 : 0 ≤ y.1 := y.2
  rw [Metric.partialSymmDist_apply]
  by_cases hx : x.1 < 1 <;> by_cases hy : y.1 < 1 <;>
    simp only [ex22PartialDist_apply, hx, hy, and_self, and_false, false_and, ↓reduceIte,
      sub_self, abs_zero, sub_zero, max_self]
  · linarith [abs_nonneg (x.1 - y.1)]
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rcases le_total x.1 y.1 with h | h <;>
      [rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)];
       rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith

private lemma partialSymmDist_ex22Domain_le_two_mul {k : ℝ} (x y : Ex22Domain k)
    (hxy : |x.1 - y.1| < 1 / 10) :
    Metric.partialSymmDist (fun a b : Ex22Domain k ↦ ex22PartialDist a.1 b.1) x y ≤
      2 * |x.1 - y.1| := by
  rw [Metric.partialSymmDist_apply]
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
    try (exfalso; linarith [abs_sub_lt_iff.mp hxy])
  · simp only [ex22PartialDist_apply, show x.1 < 1 by linarith, show y.1 < 1 by linarith,
      and_self, ↓reduceIte, sub_self, abs_zero, sub_zero, le_rfl]
  · simp only [ex22PartialDist_apply, show ¬ x.1 < 1 by linarith, show ¬ y.1 < 1 by linarith,
      and_self, ↓reduceIte, max_self]
    rcases le_total x.1 y.1 with h | h <;>
      [rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)];
       rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith

private lemma ex22Domain_tendsto_real {k : ℝ}
    (hp : Metric.IsPartialMetric (fun x y : Ex22Domain k ↦ ex22PartialDist x.1 y.1))
    {s : ℕ → Ex22Domain k} {u : Ex22Domain k}
    (hs : Tendsto s atTop (@nhds (Ex22Domain k)
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u)) :
    Tendsto (fun n ↦ (s n).1) atTop (𝓝 u.1) := by
  rw [@tendsto_iff_dist_tendsto_zero _ _ hp.partialSymmMetricSpace.toPseudoMetricSpace] at hs
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  rw [Real.dist_eq, hp.partialSymmMetricSpace_dist]
  exact partialSymmDist_ex22_ge_abs ⟨(s n).1, ex22Domain_nonneg _⟩ ⟨u.1, ex22Domain_nonneg _⟩

/-- `ex22PartialDist` restricts to a partial metric on `Ex22Domain k`. -/
theorem isPartialMetric_ex22Domain (k : ℝ) :
    Metric.IsPartialMetric (fun x y : Ex22Domain k ↦ ex22PartialDist x.1 y.1) := by
  let ι : Ex22Domain k → Ici (0 : ℝ) := fun x ↦ ⟨x.1, ex22Domain_nonneg x⟩
  have hι : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun u : Ici (0 : ℝ) ↦ u.1) h)
  have hp := isPartialMetric_ex22PartialDist; rw [Metric.isPartialMetric_iff] at hp ⊢
  exact ⟨fun x y ↦ hp.1 (ι x) (ι y), fun x y ↦ by simpa only [hι.eq_iff] using hp.2.1 (ι x) (ι y),
    fun x y ↦ hp.2.2.1 (ι x) (ι y), fun x y ↦ hp.2.2.2.1 (ι x) (ι y),
    fun x y z ↦ hp.2.2.2.2 (ι x) (ι y) (ι z)⟩

/-- `Ex22Domain k` equipped with `ex22PartialDist` is a complete partial metric space. -/
theorem isMetricLikeComplete_ex22Domain (k : ℝ) :
    Metric.IsMetricLikeComplete (fun x y : Ex22Domain k ↦ ex22PartialDist x.1 y.1) := by
  have hp := isPartialMetric_ex22Domain k
  rw [hp.isMetricLikeComplete_iff_completeSpace_partialSymm]
  refine @Metric.complete_of_cauchySeq_tendsto (Ex22Domain k)
    hp.partialSymmMetricSpace.toPseudoMetricSpace fun a ha ↦ ?_
  have ha_eps := (@Metric.cauchySeq_iff (Ex22Domain k) ℕ
    hp.partialSymmMetricSpace.toPseudoMetricSpace inferInstance inferInstance a).mp ha
  simp only [hp.partialSymmMetricSpace_dist] at ha_eps
  have ha_real : CauchySeq (fun n ↦ (a n).1) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := ha_eps ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [Real.dist_eq]
    exact partialSymmDist_ex22_ge_abs
      ⟨(a m).1, ex22Domain_nonneg _⟩ ⟨(a n).1, ex22Domain_nonneg _⟩
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete ha_real
  have hu_mem : u ∈ Icc (0 : ℝ) (9 / 10) ∪ Icc 1 k :=
    (isClosed_Icc.union isClosed_Icc).mem_of_tendsto hu (Eventually.of_forall fun n ↦ (a n).2)
  refine ⟨⟨u, hu_mem⟩, ?_⟩
  rw [@tendsto_iff_dist_tendsto_zero _ _ hp.partialSymmMetricSpace.toPseudoMetricSpace]
  simp only [hp.partialSymmMetricSpace_dist]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa only [Real.dist_eq, mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hu).const_mul 2)
    (Eventually.of_forall fun _ ↦ Metric.IsPartialMetric.partialSymmDist_nonneg hp _ _) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hu).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with n hn
  rw [Real.dist_eq] at hn; exact partialSymmDist_ex22Domain_le_two_mul (a n) ⟨u, hu_mem⟩ hn

private lemma monotoneOn_ex22Psi_sub_phi :
    MonotoneOn (fun t : ℝ ↦ ex22Psi t - ex22Phi t) (Ici 0) := fun a ha b hb hab ↦ by
  have hval : ∀ t : ℝ, 0 ≤ t → ex22Psi t - ex22Phi t =
      if t ≤ 1 / 3 then 8 / 3 * t else if t ≤ 1 then 8 / 9 else t - 1 / 9 := fun t ht ↦ by
    rw [ex22Psi_eqOn_Ici ht, ex22Phi_eqOn_Ici ht]; dsimp only; split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left h2, min_eq_right (by linarith)]; norm_num
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
  dsimp only; rw [hval a ha, hval b hb]; split_ifs <;> linarith

/-- The four maps of repaired Example 2.2 satisfy the comparable-pair contraction (1) on
`Ex22Domain k` for every $k \ge 10/9$. -/
theorem ex22_contraction_on_domain {k : ℝ} (hk : 10 / 9 ≤ k) :
    let p : Ex22Domain k → Ex22Domain k → ℝ := fun x y ↦ ex22PartialDist x.1 y.1
    ∀ x y : Ex22Domain k, (x ≤ y ∨ y ≤ x) →
      ex22Psi (p (ex22FDom k x) (ex22GDom k y)) ≤
        ex22Psi (fourMapMax p (ex22FDom k) (ex22GDom k) (ex22SDom k hk) (ex22TDom k hk) x y) -
          ex22Phi
            (fourMapMax p (ex22FDom k) (ex22GDom k) (ex22SDom k hk) (ex22TDom k hk) x y) := by
  intro p x y _
  have hp := isPartialMetric_ex22Domain k
  set M := fourMapMax p (ex22FDom k) (ex22GDom k) (ex22SDom k hk) (ex22TDom k hk) x y
  have hM_nn : 0 ≤ M := fourMapMax_nonneg hp _ _ _ _ x y
  have hmono : ∀ {L : ℝ}, 0 ≤ L → L ≤ M → ex22Psi L - ex22Phi L ≤ ex22Psi M - ex22Phi M :=
    fun hL0 hLM ↦ monotoneOn_ex22Psi_sub_phi hL0 hM_nn hLM
  have hk_bound : k ≤ M → 1 ≤ ex22Psi M - ex22Phi M := fun h ↦ by
    have hψk : ex22Psi k = k := by rw [ex22Psi_apply]; split_ifs <;> linarith
    have hφk : ex22Phi k = 1 / 9 := by rw [ex22Phi_apply]; split_ifs <;> linarith
    linarith [hmono (by linarith) h]
  have hp_k : ∀ a : ℝ, a ≤ k → ex22PartialDist a k = k := fun a ha ↦ by
    rw [ex22PartialDist_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2], max_eq_right ha]
  have hx0 := ex22Domain_nonneg x
  have hfg_le_one : ex22Psi (p (ex22FDom k x) (ex22GDom k y)) ≤ 1 := by
    have hfx : 0 ≤ ex22F x.1 ∧ ex22F x.1 ≤ 1 / 6 := by
      rw [ex22F_apply]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hgy : 0 ≤ ex22G y.1 ∧ ex22G y.1 ≤ 1 / 3 := by
      rw [ex22G_apply]; split_ifs <;> constructor <;> norm_num
    have hp_le : p (ex22FDom k x) (ex22GDom k y) ≤ 1 := by
      change ex22PartialDist (ex22F x.1) (ex22G y.1) ≤ 1
      rw [ex22PartialDist_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by linarith, by linarith⟩)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [ex22Psi_eqOn_Ici (hp.nonneg _ _)]; exact max_le (min_le_right _ _) hp_le
  by_cases hx_zero : x.1 = 0
  · by_cases hy13 : y.1 ≤ 1 / 3
    · have hlhs : ex22Psi (p (ex22FDom k x) (ex22GDom k y)) = 0 := by
        simp only [p, ex22FDom_coe, ex22GDom_coe, ex22F_apply, ex22G_apply, hx_zero, hy13,
          ↓reduceIte, zero_div, ex22PartialDist_apply]; norm_num [ex22Psi_apply]
      have hψ0 : ex22Psi 0 = 0 := by norm_num [ex22Psi_apply]
      have hφ0 : ex22Phi 0 = 0 := by norm_num [ex22Phi_apply]
      linarith [hmono le_rfl hM_nn]
    · have hST : p (ex22SDom k hk x) (ex22TDom k hk y) = k := by
        simp only [p, ex22SDom_coe, ex22TDom_coe, ex22S_apply, ex22T_apply, hx_zero,
          ↓reduceIte, show y.1 ≠ 0 by linarith, hy13]; exact hp_k 0 (by linarith)
      exact hfg_le_one.trans (hk_bound (hST ▸ apply_le_fourMapMax p _ _ _ _ x y))
  · by_cases hx13 : x.1 ≤ 1 / 3
    · by_cases hy13 : y.1 ≤ 1 / 3
      · have hpf_le : p (ex22FDom k x) (ex22GDom k y) ≤ 1 / 18 := by
          simp only [p, ex22FDom_coe, ex22GDom_coe, ex22F_apply, ex22G_apply, hx13, hy13,
            ↓reduceIte, ex22PartialDist_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by linarith, by norm_num⟩),
            sub_zero, abs_of_nonneg (by linarith)]; linarith
        have hlhs : ex22Psi (p (ex22FDom k x) (ex22GDom k y)) ≤ 1 / 6 := by
          have hψ18 : ex22Psi (1 / 18) = 1 / 6 := by norm_num [ex22Psi_apply]
          linarith [isDoricPsi_ex22Psi.monotoneOn (hp.nonneg _ _) (by norm_num : (0 : ℝ) ≤ 1 / 18)
            hpf_le]
        have hfx_Sx : 5 / 18 ≤ p (ex22FDom k x) (ex22SDom k hk x) := by
          simp only [p, ex22FDom_coe, ex22SDom_coe, ex22F_apply, ex22S_apply, hx_zero, hx13,
            ↓reduceIte, ex22PartialDist_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by linarith, by norm_num⟩),
            abs_of_nonpos (by linarith)]; linarith
        have h518 : ex22Psi (5 / 18) - ex22Phi (5 / 18) = 20 / 27 := by
          norm_num [ex22Psi_apply, ex22Phi_apply]
        linarith [hmono (by norm_num) (hfx_Sx.trans (left_self_le_fourMapMax p _ _ _ _ x y))]
      · have hgy_Ty : p (ex22GDom k y) (ex22TDom k hk y) = k := by
          simp only [p, ex22GDom_coe, ex22TDom_coe, ex22G_apply, ex22T_apply,
            show y.1 ≠ 0 by linarith [not_le.mp hy13], hy13, ↓reduceIte]
          exact hp_k (1 / 3) (by linarith)
        exact hfg_le_one.trans (hk_bound (hgy_Ty ▸ right_self_le_fourMapMax p _ _ _ _ x y))
    · have hfx_Sx : p (ex22FDom k x) (ex22SDom k hk x) = k := by
        simp only [p, ex22FDom_coe, ex22SDom_coe, ex22F_apply, ex22S_apply, hx_zero, hx13,
          ↓reduceIte]; exact hp_k (1 / 18) (by linarith)
      exact hfg_le_one.trans (hk_bound (hfx_Sx ▸ left_self_le_fourMapMax p _ _ _ _ x y))

/-- **Sharp repair of Example 2.2**: on `Ex22Domain k = [0, 9/10] ∪ [1, k]` with $k \ge 10/9$,
$(X, \le, p)$ is a genuinely non-metric complete ordered partial metric space ($p(k, k) = k > 0$)
jointly satisfying every hypothesis of Theorem 2.1
(`existsUnique_commonFixedPt_fourMaps_iff_wellOrdered`) — domination, range inclusions, Dorić
control functions, comparable-pair contraction (1), $p^S$-order regularity, compatibility and
$p^S$-continuity of $\{f, S\}$, and weak compatibility of $\{g, T\}$ — with $0$ as the unique
common fixed point. -/
theorem example2_2_repaired {k : ℝ} (hk : 10 / 9 ≤ k) :
    let p : Ex22Domain k → Ex22Domain k → ℝ := fun x y ↦ ex22PartialDist x.1 y.1
    let f := ex22FDom k
    let g := ex22GDom k
    let S := ex22SDom k hk
    let T := ex22TDom k hk
    ∃ hp : Metric.IsPartialMetric p, Metric.IsMetricLikeComplete p ∧
      IsDominated f ∧ IsDominated g ∧ IsDominating S ∧ IsDominating T ∧
      Set.range f ⊆ Set.range T ∧ Set.range g ⊆ Set.range S ∧
      IsDoricPsi ex22Psi ∧ IsDoricPhi ex22Phi ∧
      (∀ x y : Ex22Domain k, (x ≤ y ∨ y ≤ x) →
        ex22Psi (p (f x) (g y)) ≤
          ex22Psi (fourMapMax p f g S T x y) - ex22Phi (fourMapMax p f g S T x y)) ∧
      (∀ (a b : ℕ → Ex22Domain k) (u : Ex22Domain k), Antitone a → (∀ n, a n ≤ b n) →
        Tendsto a atTop
          (@nhds (Ex22Domain k) hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
        ∀ n, u ≤ b n) ∧
      @Function.MetricCompatible (Ex22Domain k)
        hp.partialSymmMetricSpace.toPseudoMetricSpace f S ∧
      @Continuous (Ex22Domain k) (Ex22Domain k)
        hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
        hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∧
      Function.WeaklyCompatible g T ∧
      (∃ z : Ex22Domain k, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      (∃! z : Ex22Domain k, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      (∀ z : Ex22Domain k, (f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ↔ z.1 = 0) ∧
      p ⟨k, Or.inr ⟨by linarith, le_rfl⟩⟩ ⟨k, Or.inr ⟨by linarith, le_rfl⟩⟩ = k ∧ 0 < k := by
  intro p f g S T
  have hp := isPartialMetric_ex22Domain k
  have hcomp := isMetricLikeComplete_ex22Domain k
  have : Nonempty (Ex22Domain k) := ⟨⟨0, Or.inl ⟨le_rfl, by norm_num⟩⟩⟩
  have hx_ub : ∀ x : Ex22Domain k, x.1 ≤ k := fun x ↦ by
    rcases x.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hf_dom : IsDominated f := isDominated_iff.mpr fun x ↦ by
    change ex22F x.1 ≤ x.1; have := ex22Domain_nonneg x; rw [ex22F_apply]; split_ifs <;> linarith
  have hg_dom : IsDominated g := isDominated_iff.mpr fun x ↦ by
    change ex22G x.1 ≤ x.1; have := ex22Domain_nonneg x; rw [ex22G_apply]; split_ifs <;> linarith
  have hS_dom : IsDominating S := isDominating_iff.mpr fun x ↦ by
    change x.1 ≤ ex22S k x.1; have := hx_ub x; rw [ex22S_apply]; split_ifs <;> linarith
  have hT_dom : IsDominating T := isDominating_iff.mpr fun x ↦ by
    change x.1 ≤ ex22T k x.1; have := hx_ub x; rw [ex22T_apply]; split_ifs <;> linarith
  have h_fT : Set.range f ⊆ Set.range T := by
    rintro _ ⟨x, rfl⟩; refine ⟨f x, Subtype.ext ?_⟩
    change ex22T k (ex22F x.1) = ex22F x.1
    have := ex22Domain_nonneg x; rw [ex22F_apply, ex22T_apply]; split_ifs <;> linarith
  have h_gS : Set.range g ⊆ Set.range S := by
    rintro _ ⟨x, rfl⟩; by_cases hx13 : x.1 ≤ 1 / 3
    · refine ⟨⟨0, Or.inl ⟨le_rfl, by norm_num⟩⟩, Subtype.ext ?_⟩
      change ex22S k 0 = ex22G x.1; rw [ex22S_apply, ex22G_apply]; simp only [hx13, ↓reduceIte]
    · refine ⟨⟨1 / 3, Or.inl ⟨by norm_num, by norm_num⟩⟩, Subtype.ext ?_⟩
      change ex22S k (1 / 3) = ex22G x.1
      rw [ex22S_apply, ex22G_apply, ite_eq_right_iff.mpr (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hx13 h)]
  have hord : ∀ (a b : ℕ → Ex22Domain k) (u : Ex22Domain k), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop
        (@nhds (Ex22Domain k) hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n := fun a b u ha_anti hab ha_tend n ↦
    (le_of_tendsto (ex22Domain_tendsto_real hp ha_tend)
      (eventually_atTop.mpr ⟨n, fun _ hm ↦ ha_anti hm⟩)).trans (hab n)
  have hf_cont : @Continuous (Ex22Domain k) (Ex22Domain k)
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
      hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f := by
    rw [@Metric.continuous_iff _ _ hp.partialSymmMetricSpace.toPseudoMetricSpace
      hp.partialSymmMetricSpace.toPseudoMetricSpace]
    refine fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
    have hfx_lt : ex22F x.1 < 1 := by rw [ex22F_apply]; split_ifs <;> linarith
    have hfy_lt : ex22F y.1 < 1 := by rw [ex22F_apply]; split_ifs <;> linarith
    have hf_lip : |ex22F y.1 - ex22F x.1| ≤ (1 / 6) * |y.1 - x.1| := by
      have ha := neg_abs_le (y.1 - x.1); have hb := le_abs_self (y.1 - x.1)
      rw [ex22F_apply, ex22F_apply]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hp.partialSymmMetricSpace_dist] at hy ⊢; rw [Metric.partialSymmDist_apply]
    dsimp only [p, f]
    simp only [ex22FDom_coe, ex22PartialDist_apply, hfy_lt, hfx_lt, and_self, ↓reduceIte,
      sub_self, abs_zero, sub_zero]
    have hxy : |y.1 - x.1| ≤ Metric.partialSymmDist p y x :=
      partialSymmDist_ex22_ge_abs ⟨y.1, ex22Domain_nonneg y⟩ ⟨x.1, ex22Domain_nonneg x⟩
    linarith
  have hcompat_fS :
      @Function.MetricCompatible (Ex22Domain k)
        hp.partialSymmMetricSpace.toPseudoMetricSpace f S := fun a z hfa hSa ↦ by
    have hz_le : z.1 ≤ 1 / 18 := le_of_tendsto (ex22Domain_tendsto_real hp hfa)
      (Eventually.of_forall fun n ↦ by
        change ex22F (a n).1 ≤ 1 / 18; rw [ex22F_apply]; split_ifs <;> linarith)
    have ha_zero : ∀ᶠ n in atTop, (a n).1 = 0 :=
      ((ex22Domain_tendsto_real hp hSa).eventually
        (Iio_mem_nhds (by linarith : z.1 < 1 / 3))).mono fun n hn ↦ by
          by_contra hne; change ex22S k (a n).1 < 1 / 3 at hn
          rw [ex22S_apply] at hn; split_ifs at hn <;> linarith
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (ha_zero.mono fun n hn ↦ ?_)
    have hfeq : f (S (a n)) = S (f (a n)) := Subtype.ext (by
      change ex22F (ex22S k (a n).1) = ex22S k (ex22F (a n).1)
      simp [hn, ex22F_apply, ex22S_apply])
    dsimp only; rw [hfeq, @dist_self _ hp.partialSymmMetricSpace.toPseudoMetricSpace]
  have hweak_gT : Function.WeaklyCompatible g T := fun x hx ↦ by
    have hxeq : ex22G x.1 = ex22T k x.1 := congrArg Subtype.val hx
    have hx0 : x.1 = 0 := by
      by_contra hne; rw [ex22G_apply, ex22T_apply] at hxeq
      split_ifs at hxeq <;> first | exact hne hxeq.symm | linarith
    exact Subtype.ext (by
      change ex22G (ex22T k x.1) = ex22T k (ex22G x.1); simp [hx0, ex22G_apply, ex22T_apply])
  have hcontr := ex22_contraction_on_domain hk
  have hthm := existsUnique_commonFixedPt_fourMaps_iff_wellOrdered hp hcomp hf_dom hg_dom hS_dom
    hT_dom h_fT h_gS isDoricPsi_ex22Psi isDoricPhi_ex22Phi hcontr hord
    (Or.inl ⟨hcompat_fS, Or.inl hf_cont, hweak_gT⟩)
  have hcfp_iff : ∀ z : Ex22Domain k, (f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ↔ z.1 = 0 := fun z ↦
    ⟨fun ⟨_, hgz, _, _⟩ ↦ by
      have hge : ex22G z.1 = z.1 := congrArg Subtype.val hgz
      rw [ex22G_apply] at hge; split_ifs at hge <;> linarith,
     fun hz0 ↦ by
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
        simp [f, g, S, T, hz0, ex22F_apply, ex22G_apply, ex22S_apply, ex22T_apply]⟩
  have hpk : p ⟨k, Or.inr ⟨by linarith, le_rfl⟩⟩ ⟨k, Or.inr ⟨by linarith, le_rfl⟩⟩ = k := by
    simp only [p, ex22PartialDist_apply, show ¬ k < 1 by linarith, and_self, ↓reduceIte, max_self]
  exact ⟨hp, hcomp, hf_dom, hg_dom, hS_dom, hT_dom, h_fT, h_gS, isDoricPsi_ex22Psi,
    isDoricPhi_ex22Phi, hcontr, hord, hcompat_fS, hf_cont, hweak_gT, hthm.1,
    hthm.2.mp fun u v _ _ ↦ le_total u v, hcfp_iff, hpk, by linarith⟩

/-- Concrete instantiation of `example2_2_repaired` at $k = 2$. -/
theorem example2_2_repaired_k2 :
    let p : Ex22Domain 2 → Ex22Domain 2 → ℝ := fun x y ↦ ex22PartialDist x.1 y.1
    let f := ex22FDom 2
    let g := ex22GDom 2
    let S := ex22SDom 2 (by norm_num)
    let T := ex22TDom 2 (by norm_num)
    Metric.IsPartialMetric p ∧ Metric.IsMetricLikeComplete p ∧
      (∃! z : Ex22Domain 2, f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ∧
      (∀ z : Ex22Domain 2, (f z = z ∧ g z = z ∧ S z = z ∧ T z = z) ↔ z.1 = 0) ∧
      p ⟨2, Or.inr ⟨by norm_num, le_rfl⟩⟩ ⟨2, Or.inr ⟨by norm_num, le_rfl⟩⟩ = 2 := by
  obtain ⟨hp, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, huniq, hiff, hpk, _⟩ :=
    example2_2_repaired (k := 2) (by norm_num)
  exact ⟨hp, hcomp, huniq, hiff, hpk⟩

end Example22Repaired


/-! ### Remark 2.5 -/

section Remark25

private lemma single_cfp_of_fourMap {X : Type*} [PartialOrder X] {f : X → X}
    (h : (∃ z : X, f z = z ∧ f z = z ∧ id z = z ∧ id z = z) ∧
      ((∀ u v : X, (f u = u ∧ f u = u ∧ id u = u ∧ id u = u) →
          (f v = v ∧ f v = v ∧ id v = v ∧ id v = v) → u ≤ v ∨ v ≤ u) ↔
        ∃! z : X, f z = z ∧ f z = z ∧ id z = z ∧ id z = z)) :
    (∃ z : X, f z = z) ∧
      ((∀ u v : X, f u = u → f v = v → u ≤ v ∨ v ≤ u) ↔ ∃! z : X, f z = z) := by
  refine ⟨⟨h.1.choose, h.1.choose_spec.1⟩, fun hwo ↦ ?_, fun ⟨w, _, huniq⟩ u v hu hv ↦ ?_⟩
  · obtain ⟨w, hw, huniq⟩ := h.2.mp fun u v hu hv ↦ hwo u v hu.1 hv.1
    exact ⟨w, hw.1, fun y hy ↦ huniq y ⟨hy, hy, rfl, rfl⟩⟩
  · rw [huniq u hu, huniq v hv]; exact Or.inl le_rfl

/-- **Remark 2.5 (1)**: specializing Corollary 2.3
(`existsUnique_commonFixedPt_fourMaps_pair_iff`) at $g = f$ and $S = T = \mathrm{id}$ extends
Dutta–Choudhury's ordered weak contraction fixed-point theorem to complete ordered partial metric
spaces. -/
theorem remark2_5_dutta_choudhury_specialCase {X : Type*} [Nonempty X] [PartialOrder X]
    {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f : X → X} (hf_dom : IsDominated f)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) → ψ (p (f x) (f y)) ≤ ψ (p x y) - φ (p x y))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n) :
    (∃ z : X, f z = z) ∧
      ((∀ u v : X, f u = u → f v = v → u ≤ v ∨ v ≤ u) ↔ ∃! z : X, f z = z) :=
  single_cfp_of_fourMap <| existsUnique_commonFixedPt_fourMaps_pair_iff hp hcomp hf_dom hf_dom
    (isDominating_iff.mpr fun _ ↦ le_rfl) (isDominating_iff.mpr fun _ ↦ le_rfl) (by simp)
    (by simp) hψ hφ hcontr hord (Or.inl
      ⟨@Function.metricCompatible_id_right X hp.partialSymmMetricSpace.toPseudoMetricSpace f,
        Or.inr (@continuous_id X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace),
        Function.weaklyCompatible_id_right f⟩)

/-- **Remark 2.5 (2)**: in the Euclidean metric setup on $[0, 2]$, the pairwise contraction of
Corollary 2.3 fails at $x = y = 2 \in (1/3, 2]$. -/
theorem remark2_5_metric_contraction_fails :
    (2 : ℝ) ∈ Ioc (1 / 3 : ℝ) 2 ∧
      ex22Psi (dist (ex22S 2 2) (ex22T 2 2)) - ex22Phi (dist (ex22S 2 2) (ex22T 2 2)) <
        ex22Psi (dist (ex22F 2) (ex22G 2)) := by
  refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
  simp only [ex22S_apply, ex22T_apply, ex22F_apply, ex22G_apply]
  norm_num [dist_self, Real.dist_eq, ex22Psi_apply, ex22Phi_apply]

/-- **Remark 2.5 (3)**: specializing Theorem 2.1
(`existsUnique_commonFixedPt_fourMaps_iff_wellOrdered`) at $g = f$ and $S = T = \mathrm{id}$
recovers the single-map ordered Dorić partial-metric fixed-point theorem. -/
theorem remark2_5_fourMap_generalization {X : Type*} [Nonempty X] [PartialOrder X]
    {p : X → X → ℝ} (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f : X → X} (hf_dom : IsDominated f)
    {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y : X, (x ≤ y ∨ y ≤ x) →
      ψ (p (f x) (f y)) ≤
        ψ (fourMapMax p f f id id x y) - φ (fourMapMax p f f id id x y))
    (hord : ∀ (a b : ℕ → X) (u : X), Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n) :
    (∃ z : X, f z = z) ∧
      ((∀ u v : X, f u = u → f v = v → u ≤ v ∨ v ≤ u) ↔ ∃! z : X, f z = z) :=
  single_cfp_of_fourMap <| existsUnique_commonFixedPt_fourMaps_iff_wellOrdered hp hcomp hf_dom
    hf_dom (isDominating_iff.mpr fun _ ↦ le_rfl) (isDominating_iff.mpr fun _ ↦ le_rfl) (by simp)
    (by simp) hψ hφ hcontr hord (Or.inl
      ⟨@Function.metricCompatible_id_right X hp.partialSymmMetricSpace.toPseudoMetricSpace f,
        Or.inr (@continuous_id X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace),
        Function.weaklyCompatible_id_right f⟩)

end Remark25

/-! ### Section 3: Implicit Integral Equations -/

section ImplicitIntegralEquations

/-- Nonnegative continuous functions on $[0, 1]$, ordered pointwise. -/
abbrev NonnegContinuousOmega : Type :=
  { x : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ x t }

/-- Erratum 3(a) on $C([0, 1], \mathbb{R}_{\ge 0})$:
$p(x, y) = \max(\sup_{t \in [0, 1]} x(t), \sup_{t \in [0, 1]} y(t))$ is **not** a partial metric,
as witnessed by $x(t) = 1$ and $y(t) = t$. -/
theorem section3_max_sup_not_partialMetric :
    ¬ Metric.IsPartialMetric
      (fun x y : NonnegContinuousOmega ↦ max (⨆ t, x.1 t) (⨆ t, y.1 t)) := by
  intro hp
  let x₀ : NonnegContinuousOmega := ⟨ContinuousMap.const (Icc (0 : ℝ) 1) 1, fun _ ↦ zero_le_one⟩
  let y₀ : NonnegContinuousOmega :=
    ⟨⟨fun t : Icc (0 : ℝ) 1 ↦ t.1, continuous_subtype_val⟩, fun t ↦ t.2.1⟩
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hx_sup : (⨆ t : Icc (0 : ℝ) 1, x₀.1 t) = 1 := ciSup_const
  have hy_sup : (⨆ t : Icc (0 : ℝ) 1, y₀.1 t) = 1 := le_antisymm (ciSup_le fun t ↦ t.2.2)
    (le_ciSup (f := fun t : Icc (0 : ℝ) 1 ↦ y₀.1 t) ⟨1, by rintro _ ⟨t, rfl⟩; exact t.2.2⟩
      ⟨1, right_mem_Icc.mpr zero_le_one⟩)
  have hxy : x₀ = y₀ := (hp.eq_iff x₀ y₀).mpr (by rw [hx_sup, hy_sup]; exact ⟨rfl, rfl⟩)
  have h0 := congrArg (fun f : NonnegContinuousOmega ↦ f.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩) hxy
  norm_num [x₀, y₀] at h0

/-- Erratum 3(a) on $L^2([0, 1])$:
$p(u, v) = \max(\mathrm{ess\,sup}\, u, \mathrm{ess\,sup}\, v)$ is **not** a partial metric on
$L^2([0, 1])$, as witnessed by the classes of $1$ and $t \mapsto t$. -/
theorem section3_max_essSup_not_partialMetric_L2 :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    ¬ Metric.IsPartialMetric (fun u v : Lp ℝ 2 μ ↦
        max (essSup (fun t ↦ u t) μ) (essSup (fun t ↦ v t) μ)) := by
  intro μ hp
  have hx_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := monotoneOn_const.memLp_isCompact isCompact_Icc
  have hy_mem : MemLp (fun t : ℝ ↦ t) 2 μ := monotoneOn_id.memLp_isCompact isCompact_Icc
  let xL2 : Lp ℝ 2 μ := hx_mem.toLp (fun _ ↦ (1 : ℝ))
  let yL2 : Lp ℝ 2 μ := hy_mem.toLp (fun t ↦ t)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    simpa [μ, Real.volume_Icc] using congrArg (fun m : Measure ℝ ↦ m (Icc (0 : ℝ) 1)) h0
  have hx_ess : essSup (fun t ↦ xL2 t) μ = 1 := by
    rw [essSup_congr_ae (MemLp.coeFn_toLp hx_mem), essSup_const 1 hμ_ne]
  have hy_ess : essSup (fun t ↦ yL2 t) μ = 1 := by
    rw [essSup_congr_ae (MemLp.coeFn_toLp hy_mem), essSup_eq_sInf]
    have h1_mem : (1 : ℝ) ∈ { a : ℝ | μ { t | a < t } = 0 } := by
      change μ { t | (1 : ℝ) < t } = 0
      rw [Measure.restrict_apply₀ (by measurability), show { t : ℝ | (1 : ℝ) < t } ∩ Icc 0 1 = ∅
        from eq_empty_iff_forall_notMem.mpr fun t ⟨(h1 : (1 : ℝ) < t), _, h2⟩ ↦ by linarith,
        measure_empty]
    have hlb : ∀ a ∈ { a : ℝ | μ { t | a < t } = 0 }, (1 : ℝ) ≤ a := fun a ha ↦ by
      by_contra hnot
      have hsub : Ioc (max a 0) 1 ⊆ { t : ℝ | a < t } ∩ Icc 0 1 := fun t ⟨h1, h2⟩ ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) h1, (le_max_right _ _).trans h1.le, h2⟩
      have hmeas : μ { t | a < t } = 0 := ha
      rw [Measure.restrict_apply₀ (by measurability)] at hmeas
      have hvol0 := measure_mono_null hsub hmeas
      rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol0
      linarith [max_lt (lt_of_not_ge hnot) zero_lt_one]
    exact le_antisymm (csInf_le ⟨1, hlb⟩ h1_mem) (le_csInf ⟨1, h1_mem⟩ hlb)
  have heq : xL2 = yL2 := (hp.eq_iff xL2 yL2).mpr (by rw [hx_ess, hy_ess]; exact ⟨rfl, rfl⟩)
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[μ] (fun t : ℝ ↦ t) :=
    (MemLp.coeFn_toLp hx_mem).symm.trans (EventuallyEq.trans
      (Eventually.of_forall (congrFun (congrArg (fun u : Lp ℝ 2 μ ↦ (u : ℝ → ℝ)) heq)))
      (MemLp.coeFn_toLp hy_mem))
  have hnull : μ { t : ℝ | (1 : ℝ) ≠ t } = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply₀ (by measurability)] at hnull
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ { t : ℝ | (1 : ℝ) ≠ t } ∩ Icc 0 1 := fun t ⟨h0, h12⟩ ↦
    ⟨ne_of_gt (by linarith), h0.le, by linarith⟩
  have hvol0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith

/-- Erratum 3(b): under nonnegativity together with Section 3 assumptions (i) and (ii),
$x \equiv 0$ immediately satisfies $F(t, 0) = \int_0^1 \kappa(t, s, 0)\,ds$ for all
$t \in [0, 1]$ without any fixed-point theorem. -/
theorem section3_zero_is_direct_solution {F : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ} {h : ℝ}
    (hF_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ≥ 0, 0 ≤ F t u)
    (hF_ub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ≥ 0, F t u ≤ h * u)
    (hκ_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ≥ 0, 0 ≤ κ t s u)
    (hκ_ub : ∀ (v : NonnegContinuousOmega) (t : Icc (0 : ℝ) 1),
      (∫ s in (0 : ℝ)..1, κ t.1 s (IccExtend zero_le_one v.1 s)) ≤ 2 * h * v.1 t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F t 0 = ∫ s in (0 : ℝ)..1, κ t s 0 := by
  have hF0 : F t 0 = 0 := le_antisymm (by simpa using hF_ub t ht 0 le_rfl) (hF_nn t ht 0 le_rfl)
  have hk_nn : 0 ≤ ∫ s in (0 : ℝ)..1, κ t s 0 :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hκ_nn t ht s hs 0 le_rfl
  have hk_le : (∫ s in (0 : ℝ)..1, κ t s 0) ≤ 0 := by
    simpa only [IccExtend_apply, ContinuousMap.coe_zero, Pi.zero_apply, mul_zero] using
      hκ_ub (⟨0, fun _ ↦ le_rfl⟩ : NonnegContinuousOmega) ⟨t, ht⟩
  linarith

/-- The repaired partial metric $p_\varepsilon(x, y) = \varepsilon\,\mathrm{dist}(x, y) +
\max(\|x\|, \|y\|)$ on `NonnegContinuousOmega`. -/
noncomputable def supPlusPartialDist (ε : ℝ) (x y : NonnegContinuousOmega) : ℝ :=
  ε * dist x.1 y.1 + max ‖x.1‖ ‖y.1‖

/-- Definitional unfolding of `supPlusPartialDist`. -/
lemma supPlusPartialDist_def (ε : ℝ) :
    supPlusPartialDist ε = fun x y : NonnegContinuousOmega ↦
      ε * dist x.1 y.1 + max ‖x.1‖ ‖y.1‖ := by rfl

/-- Pointwise evaluation of `supPlusPartialDist`. -/
@[simp, grind =]
lemma supPlusPartialDist_apply (ε : ℝ) (x y : NonnegContinuousOmega) :
    supPlusPartialDist ε x y = ε * dist x.1 y.1 + max ‖x.1‖ ‖y.1‖ := by rfl

/-- For every $\varepsilon > 0$, `supPlusPartialDist ε` is a partial metric on
`NonnegContinuousOmega`. -/
theorem isPartialMetric_supPlusPartialDist {ε : ℝ} (hε : 0 < ε) :
    Metric.IsPartialMetric (supPlusPartialDist ε) := by
  rw [Metric.isPartialMetric_iff]
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg hε.le dist_nonneg) (le_trans (norm_nonneg _)
    (le_max_left _ _)), fun x y ↦ ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ ?_⟩, fun x y ↦ ?_,
    fun x y ↦ by simp only [supPlusPartialDist_apply, dist_comm, max_comm], fun x y z ↦ ?_⟩
  · simp only [supPlusPartialDist_apply, dist_self, mul_zero, zero_add, max_self] at h1 h2
    rw [h1, max_self] at h2
    exact Subtype.ext (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x.1) (y := y.1)]))
  · simp only [supPlusPartialDist_apply, dist_self, mul_zero, zero_add, max_self]
    linarith [le_max_left ‖x.1‖ ‖y.1‖, mul_nonneg hε.le (dist_nonneg (x := x.1) (y := y.1))]
  · simp only [supPlusPartialDist_apply, dist_self, mul_zero, zero_add, max_self]
    have htri : dist x.1 z.1 ≤ dist x.1 y.1 + dist y.1 z.1 := dist_triangle _ _ _
    have hmax : max ‖x.1‖ ‖z.1‖ ≤ max ‖x.1‖ ‖y.1‖ + max ‖y.1‖ ‖z.1‖ - ‖y.1‖ := max_le
      (by linarith [le_max_left ‖x.1‖ ‖y.1‖, le_max_left ‖y.1‖ ‖z.1‖])
      (by linarith [le_max_right ‖x.1‖ ‖y.1‖, le_max_right ‖y.1‖ ‖z.1‖])
    nlinarith

/-- For every $\varepsilon : \mathbb{R}$, `supPlusPartialDist ε` is genuinely non-metric on
`NonnegContinuousOmega` (the constant function $1$ has self-distance $1 > 0$). -/
theorem not_isMetric_supPlusPartialDist (ε : ℝ) :
    ¬ ∃ m : MetricSpace NonnegContinuousOmega,
      ∀ x y, @dist NonnegContinuousOmega m.toDist x y = supPlusPartialDist ε x y := by
  rintro ⟨m, hm⟩
  let x₁ : NonnegContinuousOmega := ⟨1, fun _ ↦ zero_le_one⟩
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hself := hm x₁ x₁
  rw [@dist_self NonnegContinuousOmega m.toPseudoMetricSpace x₁, supPlusPartialDist_apply,
    dist_self, mul_zero, zero_add, max_self, norm_one] at hself
  linarith

private lemma partialSymmDist_supPlusPartialDist (ε : ℝ) (x y : NonnegContinuousOmega) :
    Metric.partialSymmDist (supPlusPartialDist ε) x y =
      2 * ε * dist x.1 y.1 + |‖x.1‖ - ‖y.1‖| := by
  rw [Metric.partialSymmDist_apply]
  simp only [supPlusPartialDist_apply, dist_self, mul_zero, zero_add, max_self]
  rcases le_total ‖x.1‖ ‖y.1‖ with h | h <;>
    [rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)];
     rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]] <;> ring

private lemma two_mul_eps_dist_le_partialSymm (ε : ℝ) (x y : NonnegContinuousOmega) :
    2 * ε * dist x.1 y.1 ≤ Metric.partialSymmDist (supPlusPartialDist ε) x y := by
  rw [partialSymmDist_supPlusPartialDist]; linarith [abs_nonneg (‖x.1‖ - ‖y.1‖)]

private lemma continuousMap_tendsto_eval {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {s : ℕ → C(α, ℝ)} {u : C(α, ℝ)} (hs : Tendsto s atTop (𝓝 u)) (t : α) :
    Tendsto (fun m ↦ s m t) atTop (𝓝 (u t)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
  rw [Real.dist_eq, dist_eq_norm]; exact (s m - u).norm_coe_le_norm t

private lemma supPlusPartialDist_tendsto_eval {ε : ℝ} (hε : 0 < ε)
    (hp : Metric.IsPartialMetric (supPlusPartialDist ε))
    {s : ℕ → NonnegContinuousOmega} {u : NonnegContinuousOmega}
    (hs : Tendsto s atTop
      (@nhds NonnegContinuousOmega hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u))
    (t : Icc (0 : ℝ) 1) :
    Tendsto (fun m ↦ (s m).1 t) atTop (𝓝 (u.1 t)) := by
  rw [@tendsto_iff_dist_tendsto_zero _ _ hp.partialSymmMetricSpace.toPseudoMetricSpace] at hs
  simp only [hp.partialSymmMetricSpace_dist] at hs
  refine continuousMap_tendsto_eval (tendsto_iff_dist_tendsto_zero.mpr ?_) t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hs.const_mul (1 / (2 * ε))) (fun _ ↦ dist_nonneg) fun m ↦ ?_
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith [two_mul_eps_dist_le_partialSymm ε (s m) u]

/-- For every $\varepsilon > 0$, `supPlusPartialDist ε` is complete on `NonnegContinuousOmega`. -/
theorem isMetricLikeComplete_supPlusPartialDist {ε : ℝ} (hε : 0 < ε) :
    Metric.IsMetricLikeComplete (supPlusPartialDist ε) := by
  have hp := isPartialMetric_supPlusPartialDist hε
  rw [hp.isMetricLikeComplete_iff_completeSpace_partialSymm]
  refine @Metric.complete_of_cauchySeq_tendsto NonnegContinuousOmega
    hp.partialSymmMetricSpace.toPseudoMetricSpace fun a ha ↦ ?_
  have ha_eps := (@Metric.cauchySeq_iff NonnegContinuousOmega ℕ
    hp.partialSymmMetricSpace.toPseudoMetricSpace inferInstance inferInstance a).mp ha
  simp only [hp.partialSymmMetricSpace_dist] at ha_eps
  have ha_cont : CauchySeq (fun n ↦ (a n).1) := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := ha_eps (2 * ε * δ) (by positivity)
    exact ⟨N, fun m hm n hn ↦ lt_of_mul_lt_mul_left
      ((two_mul_eps_dist_le_partialSymm ε (a m) (a n)).trans_lt (hN m hm n hn)) (by positivity)⟩
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete ha_cont
  have hu_nn : ∀ t : Icc (0 : ℝ) 1, 0 ≤ u t :=
    fun t ↦ ge_of_tendsto' (continuousMap_tendsto_eval hu t) fun n ↦ (a n).2 t
  refine ⟨⟨u, hu_nn⟩, ?_⟩
  rw [@tendsto_iff_dist_tendsto_zero _ _ hp.partialSymmMetricSpace.toPseudoMetricSpace]
  simp only [hp.partialSymmMetricSpace_dist]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hu).const_mul (2 * ε + 1))
    (fun _ ↦ Metric.IsPartialMetric.partialSymmDist_nonneg hp _ _) fun n ↦ ?_
  rw [partialSymmDist_supPlusPartialDist]
  linarith [show |‖(a n).1‖ - ‖u‖| ≤ dist (a n).1 u by
    simpa only [dist_eq_norm] using abs_norm_sub_norm_le (a n).1 u]

/-- **Repaired Section 3 implicit integral equation theorem**: under Section 3 hypotheses
(with $0 \le h < 1/4$ and $\psi(a) + \varphi(2a) \le \psi(2a)$), choosing
$\varepsilon = 1 - 4h > 0$ gives $2h(1 + \varepsilon) \le 1/2$ and yields a common fixed point
$x \in \mathrm{NonnegContinuousOmega}$ via Theorem 2.1 (`exists_commonFixedPt_fourMaps`) under
`supPlusPartialDist ε` solving $F(t, x(t)) = \int_0^1 \kappa(t, s, x(s))\,ds$, and this common
fixed point uniquely equals $0$. -/
theorem section3_integral_equation_repaired {F : ℝ → ℝ → ℝ} {κ : ℝ → ℝ → ℝ → ℝ} {h : ℝ}
    {ψ φ : ℝ → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hκ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ κ q.1 q.2.1 q.2.2))
    (hh_nn : 0 ≤ h) (hh_lt : h < 1 / 4)
    (hF_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ≥ 0, 0 ≤ F t u)
    (hF_ub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ≥ 0, F t u ≤ h * u)
    (hκ_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ≥ 0, 0 ≤ κ t s u)
    (hκ_ub : ∀ (v : NonnegContinuousOmega) (t : Icc (0 : ℝ) 1),
      (∫ s in (0 : ℝ)..1, κ t.1 s (IccExtend zero_le_one v.1 s)) ≤ 2 * h * v.1 t)
    (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hψφ : ∀ a ≥ 0, ψ a + φ (2 * a) ≤ ψ (2 * a)) :
    ∃ x : NonnegContinuousOmega,
      (∀ t : Icc (0 : ℝ) 1,
        F t.1 (x.1 t) = ∫ s in (0 : ℝ)..1, κ t.1 s (IccExtend zero_le_one x.1 s)) ∧
      (∀ y : NonnegContinuousOmega,
        (∀ t : Icc (0 : ℝ) 1,
          F t.1 (y.1 t) = y.1 t ∧
            (∫ s in (0 : ℝ)..1, κ t.1 s (IccExtend zero_le_one y.1 s)) = y.1 t) →
        y = x) ∧
      (∀ t : Icc (0 : ℝ) 1, x.1 t = 0) := by
  let ε : ℝ := 1 - 4 * h
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hε_bound : 2 * h * (1 + ε) ≤ 1 / 2 := by dsimp only [ε]; linarith [sq_nonneg (h - 1 / 4)]
  let p := supPlusPartialDist ε
  have hp := isPartialMetric_supPlusPartialDist hε
  have hcomp := isMetricLikeComplete_supPlusPartialDist hε
  have : Nonempty NonnegContinuousOmega := ⟨⟨0, fun _ ↦ le_rfl⟩⟩
  let f : NonnegContinuousOmega → NonnegContinuousOmega := fun x ↦
    ⟨⟨fun t ↦ F t.1 (x.1 t), hF_cont.comp (continuous_subtype_val.prodMk x.1.continuous)⟩,
      fun t ↦ hF_nn t.1 t.2 (x.1 t) (x.2 t)⟩
  let g : NonnegContinuousOmega → NonnegContinuousOmega := fun x ↦
    ⟨⟨fun t ↦ ∫ s in (0 : ℝ)..1, κ t.1 s (IccExtend zero_le_one x.1 s), by
      have hcont_cur : Continuous (fun q : Icc (0 : ℝ) 1 × ℝ ↦
          κ q.1.1 q.2 (IccExtend zero_le_one x.1 q.2)) :=
        hκ_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.prodMk ((ContinuousMap.IccExtend zero_le_one x.1).continuous.comp
            continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_cur 0 1⟩,
      fun t ↦ intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        hκ_nn t.1 t.2 s hs (IccExtend zero_le_one x.1 s)
          (by rw [IccExtend_of_mem zero_le_one _ hs]; exact x.2 ⟨s, hs⟩)⟩
  have hf_dom : IsDominated f := isDominated_iff.mpr fun x t ↦
    (hF_ub t.1 t.2 (x.1 t) (x.2 t)).trans (mul_le_of_le_one_left (x.2 t) (by linarith))
  have hg_dom : IsDominated g := isDominated_iff.mpr fun x t ↦
    (hκ_ub x t).trans (mul_le_of_le_one_left (x.2 t) (by linarith))
  have hS_dom : IsDominating (id : NonnegContinuousOmega → NonnegContinuousOmega) :=
    isDominating_iff.mpr fun _ ↦ le_rfl
  have hcontr : ∀ x y : NonnegContinuousOmega, (x ≤ y ∨ y ≤ x) →
      ψ (p (f x) (g y)) ≤ ψ (fourMapMax p f g id id x y) - φ (fourMapMax p f g id id x y) := by
    intro x y _
    set m := max ‖x.1‖ ‖y.1‖
    have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
    have h2hm_nn : 0 ≤ 2 * h * m := mul_nonneg (by positivity) hm_nn
    have hfx_norm : ‖(f x).1‖ ≤ 2 * h * m := (ContinuousMap.norm_le _ h2hm_nn).mpr fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((f x).2 t)]
      exact (hF_ub t.1 t.2 (x.1 t) (x.2 t)).trans (mul_le_mul (by linarith)
        ((x.1.apply_le_norm t).trans (le_max_left _ _)) (x.2 t) (by positivity))
    have hgy_norm : ‖(g y).1‖ ≤ 2 * h * m := (ContinuousMap.norm_le _ h2hm_nn).mpr fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((g y).2 t)]
      exact (hκ_ub y t).trans (mul_le_mul_of_nonneg_left
        ((y.1.apply_le_norm t).trans (le_max_right _ _)) (by positivity))
    have hdist_fg : dist (f x).1 (g y).1 ≤ 2 * h * m := by
      rw [dist_eq_norm, ContinuousMap.norm_le _ h2hm_nn]; intro t
      have h1 := (le_trans (le_abs_self _) ((f x).1.norm_coe_le_norm t)).trans hfx_norm
      have h2 := (le_trans (le_abs_self _) ((g y).1.norm_coe_le_norm t)).trans hgy_norm
      exact abs_sub_le_iff.mpr ⟨by linarith [(g y).2 t], by linarith [(f x).2 t]⟩
    set M := fourMapMax p f g id id x y
    have hM_nn : 0 ≤ M := fourMapMax_nonneg hp f g id id x y
    have hm_le_M : m ≤ M := (le_add_of_nonneg_left (mul_nonneg hε.le dist_nonneg)).trans
      (apply_le_fourMapMax p f g id id x y)
    have hp_le : p (f x) (g y) ≤ M / 2 := calc
      p (f x) (g y) ≤ ε * (2 * h * m) + 2 * h * m :=
        add_le_add (mul_le_mul_of_nonneg_left hdist_fg hε.le) (max_le hfx_norm hgy_norm)
      _ = (2 * h * (1 + ε)) * m := by ring
      _ ≤ (1 / 2) * M := (mul_le_mul_of_nonneg_right hε_bound hm_nn).trans
        (mul_le_mul_of_nonneg_left hm_le_M (by norm_num))
      _ = M / 2 := by ring
    have hψ_mono := hψ.monotoneOn (hp.nonneg _ _) (mem_Ici.mpr (by linarith)) hp_le
    have hpair := hψφ (M / 2) (by linarith)
    rw [show 2 * (M / 2) = M by ring] at hpair; linarith
  have hord : ∀ (a b : ℕ → NonnegContinuousOmega) (u : NonnegContinuousOmega),
      Antitone a → (∀ n, a n ≤ b n) →
      Tendsto a atTop (@nhds NonnegContinuousOmega
        hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) →
      ∀ n, u ≤ b n := fun a b u ha_anti hab ha_tend n t ↦
    (le_of_tendsto (supPlusPartialDist_tendsto_eval hε hp ha_tend t)
      (eventually_atTop.mpr ⟨n, fun _ hm ↦ ha_anti hm t⟩)).trans (hab n t)
  obtain ⟨x, hfx, hgx, _, _⟩ := exists_commonFixedPt_fourMaps hp hcomp hf_dom hg_dom hS_dom
    hS_dom (by simp) (by simp) hψ hφ hcontr hord (Or.inl
      ⟨@Function.metricCompatible_id_right NonnegContinuousOmega
          hp.partialSymmMetricSpace.toPseudoMetricSpace f,
        Or.inr (@continuous_id NonnegContinuousOmega
          hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace),
        Function.weaklyCompatible_id_right g⟩)
  have h_zero_of_fix : ∀ y : NonnegContinuousOmega,
      (∀ t : Icc (0 : ℝ) 1, F t.1 (y.1 t) = y.1 t) → ∀ t : Icc (0 : ℝ) 1, y.1 t = 0 :=
    fun y hy t ↦ by have h1 := hy t; have h2 := hF_ub t.1 t.2 (y.1 t) (y.2 t); nlinarith [y.2 t]
  have hx0 : ∀ t : Icc (0 : ℝ) 1, x.1 t = 0 :=
    h_zero_of_fix x fun t ↦ congrArg (fun u : NonnegContinuousOmega ↦ u.1 t) hfx
  refine ⟨x, fun t ↦ ?_, fun y hy ↦ Subtype.ext (ContinuousMap.ext fun t ↦ ?_), hx0⟩
  · exact (congrArg (fun u : NonnegContinuousOmega ↦ u.1 t) hfx).trans
      (congrArg (fun u : NonnegContinuousOmega ↦ u.1 t) hgx).symm
  · rw [h_zero_of_fix y (fun s ↦ (hy s).1) t, hx0 t]

end ImplicitIntegralEquations

end Papers.arxiv_2308_02523
