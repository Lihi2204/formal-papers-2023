module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, Arsalan
   Hojjat Ansari, "C-class functions and fixed points for weakly contractive mappings in
   rectangular b-metric spaces", arXiv:2305.11925, https://arxiv.org/abs/2305.11925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularBMetricSpace.ControlFunction

import Mathlib.Tactic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Preliminaries for $C$-Class Functions and Weakly Contractive Mappings in Rectangular $b$-Metrics

This module formalizes Section 2 (`main.tex`, lines 97–420) of
Mohamed Rossafi, Abdelkarim Kari, and Arsalan Hojjat Ansari, *"C-class functions and fixed points
for weakly contractive mappings in rectangular $b$-metric spaces"* (`arXiv:2305.11925`, CC BY 4.0),
verified in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Harmonic-interval space**: `harmonicIntervalSet`, `HarmonicIntervalSpace`,
  `harmonicIntervalDist`, `isRectangularBMetric_harmonicIntervalDist`,
  `isComplete_harmonicIntervalDist`, `not_isBMetric_three_harmonicIntervalDist`,
  `not_forall_ne_rect_harmonicIntervalDist`.
- **Asymptotic distortion & non-Cauchy extraction**: `asymp_dist_bounds_of_convergesTo`,
  `exists_counterexample_lemma23a_without_eventually_ne`,
  `asymp_dist_bounds_of_isCauchySeq_injective`,
  `exists_subseq_bounds_of_not_isCauchySeq_injective`,
  `exists_counterexample_lemma24_without_injective`.
- **Altering gauges & Cho's theorem**: `isAlteringDistanceFun_psi1`, `isAlteringDistanceFun_psi2`,
  `isAlteringDistanceFun_psi3`, `choMaxTerm`, `choRightTerm`, `IsChoWeakContraction`,
  `existsUnique_fixedPt_of_isChoWeakContraction`.
- **$C$-class catalog**: `isCClassFunction_ex212_1` through `isCClassFunction_ex212_16`, plus
  counterexamples and repaired statements for items (4), (5), and (15).
- **Rossafi–Kari generalized weak contractions**: `weakContractionMax`,
  `IsGeneralizedWeakContraction`, `existsUnique_fixedPt_of_isGeneralizedWeakContraction`,
  `IsGeneralizedPsiPhiContraction`, `upperSemicontinuousOn_Ici_zero_iff_seq_limsup`,
  `existsUnique_fixedPt_of_isGeneralizedPsiPhiContraction`.

## Source correspondence

All declarations live in `namespace Papers.arxiv_2305_11925` (`main.tex`, lines 97–420):
- Lines 102–118 (Definition 2.1): `BRectangularMetric.IsRectangularBMetric`,
  `not_forall_ne_rect_harmonicIntervalDist`.
- Lines 120–144 (Example 2.2): `harmonicIntervalSet`, `HarmonicIntervalSpace`,
  `nonempty_harmonicIntervalSpace`, `infinite_harmonicIntervalSpace`, `harmonicIntervalDist`,
  `isRectangularBMetric_harmonicIntervalDist`, `isComplete_harmonicIntervalDist`,
  `not_isBMetric_three_harmonicIntervalDist`.
- Lines 146–171 (Lemma 2.3): `asymp_dist_bounds_of_convergesTo`,
  `exists_counterexample_lemma23a_without_eventually_ne`,
  `asymp_dist_bounds_of_isCauchySeq_injective`.
- Lines 173–207 (Lemma 2.4):
  `exists_subseq_bounds_of_not_isCauchySeq_injective`,
  `exists_counterexample_lemma24_without_injective`.
- Lines 209–245 (Definitions 2.5–2.7 & Example 2.8): `BRectangularMetric.IsSeqLowerSemicontinuous`,
  `BRectangularMetric.IsSeqUpperSemicontinuous`, `IsAlteringDistanceFun`,
  `isAlteringDistanceFun_psi1`, `isAlteringDistanceFun_psi2`, `isAlteringDistanceFun_psi3`.
- Lines 247–281 (Definition 2.9 & Theorem 2.10): `choMaxTerm`, `choRightTerm`,
  `IsChoWeakContraction`, `existsUnique_fixedPt_of_isChoWeakContraction`.
- Lines 286–348 (Definition 2.11 & Example 2.12):
  `IsCClassFunction`, `isCClassFunction_ex212_1`–`16`, and counterexamples/repairs (4), (5), (15).
- Lines 350–390 (Definitions 2.13–2.14 & Theorem 2.15):
  `IsAnsariControlFun`, `weakContractionMax`, `IsGeneralizedWeakContraction`,
  `existsUnique_fixedPt_of_isGeneralizedWeakContraction`.
- Lines 392–419 (Definition 2.16 & Theorem 2.17):
  `IsGeneralizedPsiPhiContraction`, `upperSemicontinuousOn_Ici_zero_iff_seq_limsup`,
  `existsUnique_fixedPt_of_isGeneralizedPsiPhiContraction`.

## Formalization Notes

1. **Definition 2.1 (`main.tex:105`)**: The quadrilateral inequality omits excluding
   $u, v \in \{x, y\}$. Taken literally with only $u \ne v$, any such space collapses to a
   $b$-metric space (`BRectangularMetric.isBMetric_of_forall_ne_rect`), and Example 2.2 fails it
   (`not_forall_ne_rect_harmonicIntervalDist`, `not_isBMetric_three_harmonicIntervalDist`). With
   $u, v \in X \setminus \{x, y\}$ distinct, Example 2.2 holds with $s = 3$
   (`isRectangularBMetric_harmonicIntervalDist`).
2. **Lemma 2.3(a) (`main.tex:151–159`)**: Eventual separation $x_n \ne y_n$ is omitted;
   `exists_counterexample_lemma23a_without_eventually_ne` refutes the unguarded bound on
   `(Bool ⊕ ℕ, RectangularMetric.nonHausdorffDist)`, and `∀ᶠ n in atTop, x_seq n ≠ y_seq n`
   repairs it (`asymp_dist_bounds_of_convergesTo`).
3. **Lemma 2.4 (`main.tex:174–207`)**: Pairwise distinctness of $\{x_n\}$ is omitted;
   `BRectangularMetric.stutterNonCauchySeq` violates all four $\liminf$ lower bounds
   (`exists_counterexample_lemma24_without_injective`), and `Function.Injective` repairs it
   (`exists_subseq_bounds_of_not_isCauchySeq_injective`).
4. **Example 2.12 items (4), (5), and (15) (`main.tex:313–316, 343–345`)**:
   - Item (4): $\log(t + a^s)/(1 + t)$ fails $F(0, 1) \le 0$ (`not_isCClassFunction_ex212_4`);
     repaired $\log_a\bigl(\frac{t + a^s}{1 + t}\bigr)$ ($a > 1$) and
     $\log\bigl(\frac{t + a^s}{1 + t}\bigr)$ ($0 < a \le e$) lie in $\mathcal{C}$.
   - Item (5): $\ln(1 + a^s)/2$ fails at $(0, 0)$ (`not_isCClassFunction_ex212_5_unparen`), and
     $\ln\bigl(\frac{1 + a^s}{2}\bigr)$ fails for $a > e$
     (`not_isCClassFunction_ex212_5_gt_exp_one`); for $a > 0$, it lies in $\mathcal{C}$ iff
     $a \le e$ (`isCClassFunction_ex212_5_repaired`,
     `PaperLib.isCClassFunction_log_one_add_rpow_div_two_inside_iff`).
   - Item (15): Upper semicontinuity of $\phi$ with $\phi(0) = 0$ and $\phi(t) < t$ ($t > 0$) does
     not make $(s, t) \mapsto \phi(s)$ continuous (`not_isCClassFunction_ex212_15_usc`);
     `ContinuousOn ϕ (Ici 0)` is necessary and sufficient (`isCClassFunction_ex212_15_repaired`).
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2305_11925

/-! ### Definition 2.1 and Example 2.2: Harmonic-Interval Rectangular $b$-Metric Space -/

section HarmonicIntervalSpace

/-- Underlying carrier subset
$\{1/2, 1/3, 1/4, 1/5, 1/6, 1/7\} \cup [1, 2] \subseteq \mathbb{R}$ of the harmonic-interval
rectangular $b$-metric space. -/
@[expose] noncomputable def harmonicIntervalSet : Set ℝ :=
  ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) ∪ Set.Icc 1 2

/-- Unfolding identity for `harmonicIntervalSet`. -/
lemma harmonicIntervalSet_def :
    harmonicIntervalSet =
      ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) ∪ Set.Icc 1 2 :=
  rfl

/-- Membership characterization for `harmonicIntervalSet`. -/
@[grind =]
lemma mem_harmonicIntervalSet_iff (r : ℝ) :
    r ∈ harmonicIntervalSet ↔
      r ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) ∨ r ∈ Set.Icc 1 2 :=
  Iff.rfl

/-- Subtype carrier $\{1/2, 1/3, 1/4, 1/5, 1/6, 1/7\} \cup [1, 2]$ equipped with
`harmonicIntervalDist`. -/
abbrev HarmonicIntervalSpace : Type := ↥harmonicIntervalSet

/-- `HarmonicIntervalSpace` is nonempty (witnessed by $1 \in [1, 2]$). -/
theorem nonempty_harmonicIntervalSpace : Nonempty HarmonicIntervalSpace :=
  ⟨⟨1, Or.inr ⟨le_rfl, one_le_two⟩⟩⟩

/-- `HarmonicIntervalSpace` is infinite (since $[1, 2] \subseteq \mathbb{R}$ is infinite). -/
theorem infinite_harmonicIntervalSpace : Infinite HarmonicIntervalSpace := by
  have hIcc : Infinite (Set.Icc (1 : ℝ) 2) := (Set.Icc_infinite one_lt_two).to_subtype
  exact Infinite.of_injective
    (fun x : Set.Icc (1 : ℝ) 2 ↦ (⟨x.1, Or.inr x.2⟩ : HarmonicIntervalSpace))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : HarmonicIntervalSpace → ℝ) h)

/-- Symmetric distance function on `HarmonicIntervalSpace` with explicit values on the $15$
unordered pairs in $\{1/2, \dots, 1/7\}$ and squared Euclidean distance $(x - y)^2$ otherwise. -/
@[expose] noncomputable def harmonicIntervalDist (x y : HarmonicIntervalSpace) : ℝ :=
  let a := min (x : ℝ) (y : ℝ)
  let b := max (x : ℝ) (y : ℝ)
  if (a = 1 / 3 ∧ b = 1 / 2) ∨ (a = 1 / 5 ∧ b = 1 / 4) ∨ (a = 1 / 7 ∧ b = 1 / 6) then 1 / 20
  else if (a = 1 / 4 ∧ b = 1 / 2) ∨ (a = 1 / 7 ∧ b = 1 / 3) ∨ (a = 1 / 6 ∧ b = 1 / 5) then 2 / 25
  else if (a = 1 / 6 ∧ b = 1 / 2) ∨ (a = 1 / 4 ∧ b = 1 / 3) ∨ (a = 1 / 7 ∧ b = 1 / 5) then 2 / 5
  else if (a = 1 / 5 ∧ b = 1 / 2) ∨ (a = 1 / 6 ∧ b = 1 / 3) ∨ (a = 1 / 7 ∧ b = 1 / 4) then 6 / 25
  else if (a = 1 / 7 ∧ b = 1 / 2) ∨ (a = 1 / 5 ∧ b = 1 / 3) ∨ (a = 1 / 6 ∧ b = 1 / 4) then 3 / 20
  else ((x : ℝ) - (y : ℝ)) ^ 2

/-- Definitional unfolding of `harmonicIntervalDist`. -/
lemma harmonicIntervalDist_def :
    harmonicIntervalDist = fun x y : HarmonicIntervalSpace ↦
    let a := min (x : ℝ) (y : ℝ)
    let b := max (x : ℝ) (y : ℝ)
    if (a = 1 / 3 ∧ b = 1 / 2) ∨ (a = 1 / 5 ∧ b = 1 / 4) ∨ (a = 1 / 7 ∧ b = 1 / 6) then 1 / 20
    else if (a = 1 / 4 ∧ b = 1 / 2) ∨ (a = 1 / 7 ∧ b = 1 / 3) ∨ (a = 1 / 6 ∧ b = 1 / 5) then 2 / 25
    else if (a = 1 / 6 ∧ b = 1 / 2) ∨ (a = 1 / 4 ∧ b = 1 / 3) ∨ (a = 1 / 7 ∧ b = 1 / 5) then 2 / 5
    else if (a = 1 / 5 ∧ b = 1 / 2) ∨ (a = 1 / 6 ∧ b = 1 / 3) ∨ (a = 1 / 7 ∧ b = 1 / 4) then 6 / 25
    else if (a = 1 / 7 ∧ b = 1 / 2) ∨ (a = 1 / 5 ∧ b = 1 / 3) ∨ (a = 1 / 6 ∧ b = 1 / 4) then 3 / 20
    else ((x : ℝ) - (y : ℝ)) ^ 2 :=
  rfl

/-- Evaluation formula for `harmonicIntervalDist x y`. -/
@[simp, grind =]
lemma harmonicIntervalDist_apply (x y : HarmonicIntervalSpace) :
    harmonicIntervalDist x y =
    let a := min (x : ℝ) (y : ℝ)
    let b := max (x : ℝ) (y : ℝ)
    if (a = 1 / 3 ∧ b = 1 / 2) ∨ (a = 1 / 5 ∧ b = 1 / 4) ∨ (a = 1 / 7 ∧ b = 1 / 6) then 1 / 20
    else if (a = 1 / 4 ∧ b = 1 / 2) ∨ (a = 1 / 7 ∧ b = 1 / 3) ∨ (a = 1 / 6 ∧ b = 1 / 5) then 2 / 25
    else if (a = 1 / 6 ∧ b = 1 / 2) ∨ (a = 1 / 4 ∧ b = 1 / 3) ∨ (a = 1 / 7 ∧ b = 1 / 5) then 2 / 5
    else if (a = 1 / 5 ∧ b = 1 / 2) ∨ (a = 1 / 6 ∧ b = 1 / 3) ∨ (a = 1 / 7 ∧ b = 1 / 4) then 6 / 25
    else if (a = 1 / 7 ∧ b = 1 / 2) ∨ (a = 1 / 5 ∧ b = 1 / 3) ∨ (a = 1 / 6 ∧ b = 1 / 4) then 3 / 20
    else ((x : ℝ) - (y : ℝ)) ^ 2 :=
  rfl

/-- Symmetry of `harmonicIntervalDist`. -/
theorem harmonicIntervalDist_comm (x y : HarmonicIntervalSpace) :
    harmonicIntervalDist x y = harmonicIntervalDist y x := by
  simp only [harmonicIntervalDist_apply, min_comm (x : ℝ) (y : ℝ), max_comm (x : ℝ) (y : ℝ)]
  congr 1; split_ifs <;> ring

/-- Self-distance vanishes identically for `harmonicIntervalDist`. -/
theorem harmonicIntervalDist_self (x : HarmonicIntervalSpace) :
    harmonicIntervalDist x x = 0 := by
  simp only [harmonicIntervalDist_apply, min_self, max_self]
  split_ifs with h1 h2 h3 h4 h5
  rotate_right 1; · ring
  all_goals rcases (by assumption : (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)) with
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith

private lemma sq_sub_eq_min_sub_max_sq (r s : ℝ) : (r - s) ^ 2 = (min r s - max r s) ^ 2 := by
  rcases le_total r s with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h]; ring

private lemma sq_le_harmonicIntervalDist (x y : HarmonicIntervalSpace) :
    ((x : ℝ) - (y : ℝ)) ^ 2 ≤ harmonicIntervalDist x y := by
  rw [sq_sub_eq_min_sub_max_sq]
  simp only [harmonicIntervalDist_apply]
  split_ifs with h1 h2 h3 h4 h5
  rotate_right 1; · rw [← sq_sub_eq_min_sub_max_sq]
  all_goals rcases (by assumption : (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)) with
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> norm_num

private lemma harmonicIntervalDist_nonneg (x y : HarmonicIntervalSpace) :
    0 ≤ harmonicIntervalDist x y :=
  (sq_nonneg _).trans (sq_le_harmonicIntervalDist x y)

private lemma harmonicIntervalDist_eq_zero_iff (x y : HarmonicIntervalSpace) :
    harmonicIntervalDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ harmonicIntervalDist_self x⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (h ▸ sq_le_harmonicIntervalDist x y) (sq_nonneg _)))

private lemma mem_harmonicDiscrete_bounds {r : ℝ}
    (hr : r ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ)) :
    1 / 7 ≤ r ∧ r ≤ 1 / 2 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num

private lemma harmonicIntervalDist_eq_sq_of_mem_Icc {x y : HarmonicIntervalSpace}
    (h : (x : ℝ) ∈ Set.Icc (1 : ℝ) 2 ∨ (y : ℝ) ∈ Set.Icc (1 : ℝ) 2) :
    harmonicIntervalDist x y = ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have hmax : 1 ≤ max (x : ℝ) (y : ℝ) :=
    h.elim (fun hx ↦ hx.1.trans (le_max_left _ _)) (fun hy ↦ hy.1.trans (le_max_right _ _))
  simp only [harmonicIntervalDist_apply]
  split_ifs with h1 h2 h3 h4 h5
  rotate_right 1; · rfl
  all_goals rcases (by assumption : (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)) with
    ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith

private lemma quarter_le_harmonicIntervalDist_of_discrete_Icc {x y : HarmonicIntervalSpace}
    (hx : (x : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (hy : (y : ℝ) ∈ Set.Icc (1 : ℝ) 2) :
    1 / 4 ≤ harmonicIntervalDist x y := by
  rw [harmonicIntervalDist_eq_sq_of_mem_Icc (Or.inr hy)]
  have hx2 : (x : ℝ) ≤ 1 / 2 := (mem_harmonicDiscrete_bounds hx).2
  have hy1 : 1 ≤ (y : ℝ) := hy.1
  nlinarith

private lemma harmonicIntervalDist_discrete_trichotomy {x y : HarmonicIntervalSpace}
    (hx : (x : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (hy : (y : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ)) (hxy : x ≠ y) :
    (((min (x : ℝ) (y : ℝ) = 1 / 3 ∧ max (x : ℝ) (y : ℝ) = 1 / 2) ∨
        (min (x : ℝ) (y : ℝ) = 1 / 5 ∧ max (x : ℝ) (y : ℝ) = 1 / 4) ∨
        (min (x : ℝ) (y : ℝ) = 1 / 7 ∧ max (x : ℝ) (y : ℝ) = 1 / 6)) ∧
        harmonicIntervalDist x y = 1 / 20) ∨
      (2 / 25 ≤ harmonicIntervalDist x y ∧ harmonicIntervalDist x y ≤ 2 / 5) := by
  have hne : (x : ℝ) ≠ (y : ℝ) := fun h ↦ hxy (Subtype.ext h)
  have hlt : min (x : ℝ) (y : ℝ) < max (x : ℝ) (y : ℝ) := by
    rcases lt_trichotomy (x : ℝ) (y : ℝ) with h | h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · exact absurd h hne
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  simp only [harmonicIntervalDist_apply]
  split_ifs with h1 h2 h3 h4 h5
  · exact Or.inl ⟨h1, rfl⟩
  iterate 4 exact Or.inr (by norm_num)
  · exfalso
    have ha_mem :
        min (x : ℝ) (y : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) := by
      rcases min_choice (x : ℝ) (y : ℝ) with hm | hm <;> rw [hm] <;> assumption
    have hb_mem :
        max (x : ℝ) (y : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ) := by
      rcases max_choice (x : ℝ) (y : ℝ) with hm | hm <;> rw [hm] <;> assumption
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
    rcases ha_mem with ha | ha | ha | ha | ha | ha <;>
      rcases hb_mem with hb | hb | hb | hb | hb | hb
    all_goals
      first
      | (rw [ha, hb] at hlt; linarith)
      | (simp only [ha, hb] at h1 h2 h3 h4 h5; norm_num at *)

private lemma discrete_dist_bounds {x y : HarmonicIntervalSpace}
    (hx : (x : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (hy : (y : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ)) (hxy : x ≠ y) :
    1 / 20 ≤ harmonicIntervalDist x y ∧ harmonicIntervalDist x y ≤ 2 / 5 := by
  rcases harmonicIntervalDist_discrete_trichotomy hx hy hxy with ⟨_, heq⟩ | ⟨hlo, hhi⟩
  · rw [heq]; norm_num
  · exact ⟨by linarith, hhi⟩

private noncomputable def harmonicMatchPartner (r : ℝ) : ℝ :=
  if r = 1 / 2 then 1 / 3 else if r = 1 / 3 then 1 / 2
  else if r = 1 / 4 then 1 / 5 else if r = 1 / 5 then 1 / 4
  else if r = 1 / 6 then 1 / 7 else 1 / 6

private lemma eq_harmonicMatchPartner_of_min_max {r s : ℝ}
    (h : (min r s = 1 / 3 ∧ max r s = 1 / 2) ∨
      (min r s = 1 / 5 ∧ max r s = 1 / 4) ∨
      (min r s = 1 / 7 ∧ max r s = 1 / 6)) :
    r = harmonicMatchPartner s := by
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs, max_eq_right hrs] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [harmonicMatchPartner]
  · rw [min_eq_right hsr, max_eq_left hsr] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [harmonicMatchPartner]

private lemma two_twentyfifths_le_of_not_match {x y z : HarmonicIntervalSpace}
    (hx : (x : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (hy : (y : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (hz : (z : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ))
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hmatch : harmonicIntervalDist x y = 1 / 20) :
    2 / 25 ≤ harmonicIntervalDist y z := by
  rcases harmonicIntervalDist_discrete_trichotomy hy hz hyz with ⟨h_yz, _⟩ | ⟨hlo, _⟩
  · exfalso
    rcases harmonicIntervalDist_discrete_trichotomy hx hy hxy with ⟨h_xy, _⟩ | ⟨_, _⟩
    · have h1 := eq_harmonicMatchPartner_of_min_max h_xy
      have h2 := eq_harmonicMatchPartner_of_min_max
        (by rwa [min_comm (z : ℝ) (y : ℝ), max_comm (z : ℝ) (y : ℝ)])
      exact hxz (Subtype.ext (h1.trans h2.symm))
    · linarith
  · exact hlo

/-- The harmonic-interval space `(HarmonicIntervalSpace, harmonicIntervalDist)` is a rectangular
$b$-metric space with coefficient $s = 3$. -/
theorem isRectangularBMetric_harmonicIntervalDist :
    BRectangularMetric.IsRectangularBMetric 3 harmonicIntervalDist := by
  rw [BRectangularMetric.isRectangularBMetric_iff_pairwise_ne]
  refine ⟨by norm_num, harmonicIntervalDist_nonneg, harmonicIntervalDist_eq_zero_iff,
    harmonicIntervalDist_comm, fun x y u v hxy hux huy hvx hvy huv ↦ ?_⟩
  rcases x.2 with hxA | hxB <;> rcases y.2 with hyA | hyB
  · have hxy_le : harmonicIntervalDist x y ≤ 2 / 5 := (discrete_dist_bounds hxA hyA hxy).2
    rcases u.2 with huA | huB <;> rcases v.2 with hvA | hvB
    · by_cases huv_match : harmonicIntervalDist u v = 1 / 20
      · have hxu : 2 / 25 ≤ harmonicIntervalDist x u := by
          rw [harmonicIntervalDist_comm x u]
          exact two_twentyfifths_le_of_not_match hvA huA hxA huv.symm hux hvx
            (by rwa [harmonicIntervalDist_comm])
        have hvy' := two_twentyfifths_le_of_not_match huA hvA hyA huv hvy huy huv_match
        linarith
      · rcases harmonicIntervalDist_discrete_trichotomy huA hvA huv with ⟨_, heq⟩ | ⟨huv_ge, _⟩
        · exact absurd heq huv_match
        · linarith [(discrete_dist_bounds hxA huA hux.symm).1,
            (discrete_dist_bounds hvA hyA hvy).1]
    · have hvy' := quarter_le_harmonicIntervalDist_of_discrete_Icc hyA hvB
      rw [harmonicIntervalDist_comm] at hvy'
      linarith [harmonicIntervalDist_nonneg x u, harmonicIntervalDist_nonneg u v]
    · have hxu := quarter_le_harmonicIntervalDist_of_discrete_Icc hxA huB
      linarith [harmonicIntervalDist_nonneg u v, harmonicIntervalDist_nonneg v y]
    · have hxu := quarter_le_harmonicIntervalDist_of_discrete_Icc hxA huB
      linarith [harmonicIntervalDist_nonneg u v, harmonicIntervalDist_nonneg v y]
  all_goals
    have hxy_sq : harmonicIntervalDist x y = ((x : ℝ) - (y : ℝ)) ^ 2 :=
      harmonicIntervalDist_eq_sq_of_mem_Icc (by tauto)
    have hrect_sq := BRectangularMetric.isRectangularBMetric_three_sqDist.rect
      (x := (x : ℝ)) (y := (y : ℝ)) (u := (u : ℝ)) (v := (v : ℝ))
      (fun h ↦ hux (Subtype.ext h)) (fun h ↦ huy (Subtype.ext h))
      (fun h ↦ hvx (Subtype.ext h)) (fun h ↦ hvy (Subtype.ext h))
      (fun h ↦ huv (Subtype.ext h))
    simp only [BMetric.sqDist_apply] at hrect_sq
    linarith [sq_le_harmonicIntervalDist x u, sq_le_harmonicIntervalDist u v,
      sq_le_harmonicIntervalDist v y]

/-- The harmonic-interval rectangular $b$-metric space is complete. -/
theorem isComplete_harmonicIntervalDist :
    BRectangularMetric.IsComplete harmonicIntervalDist := by
  intro u hu
  rcases hu (1 / 20) (by norm_num) with ⟨N, hN⟩
  by_cases hex : ∃ m ≥ N, (u m : ℝ) ∈ ({1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7} : Set ℝ)
  · rcases hex with ⟨m, hm, hmA⟩
    have hev : ∀ n ≥ N, u n = u m := fun n hn ↦ by
      have hlt : harmonicIntervalDist (u m) (u n) < 1 / 20 := hN m hm n hn
      rcases (u n).2 with hnA | hnB
      · by_contra hne
        linarith [(discrete_dist_bounds hmA hnA (Ne.symm hne)).1]
      · linarith [quarter_le_harmonicIntervalDist_of_discrete_Icc hmA hnB]
    exact ⟨u m, isRectangularBMetric_harmonicIntervalDist.convergesTo_of_eventually_eq
      (eventually_atTop.mpr ⟨N, hev⟩)⟩
  · push Not at hex
    have hIcc : ∀ n ≥ N, (u n : ℝ) ∈ Set.Icc (1 : ℝ) 2 := fun n hn ↦
      (u n).2.resolve_left (hex n hn)
    have hcauchy : CauchySeq (fun n ↦ (u n : ℝ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hu (ε ^ 2) (sq_pos_of_pos hε) with ⟨M, hM⟩
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hsq : ((u m : ℝ) - (u n : ℝ)) ^ 2 < ε ^ 2 :=
        (sq_le_harmonicIntervalDist (u m) (u n)).trans_lt (hM m hm n hn)
      rw [Real.dist_eq]
      simpa [abs_of_pos hε] using sq_lt_sq.mp hsq
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
    have hl_mem : l ∈ Set.Icc (1 : ℝ) 2 :=
      isClosed_Icc.mem_of_tendsto hl (eventually_atTop.mpr ⟨N, hIcc⟩)
    refine ⟨⟨l, Or.inr hl_mem⟩, ?_⟩
    rw [BRectangularMetric.convergesTo_iff]
    have hsub : Tendsto (fun n ↦ ((u n : ℝ) - l) ^ 2) atTop (nhds 0) := by
      simpa using (hl.sub_const l).pow 2
    refine hsub.congr' (eventually_atTop.mpr ⟨N, fun n _ ↦ ?_⟩)
    exact (harmonicIntervalDist_eq_sq_of_mem_Icc (x := u n) (y := ⟨l, Or.inr hl_mem⟩)
      (Or.inr hl_mem)).symm

/-- `harmonicIntervalDist` is not a Bakhtin–Czerwik $b$-metric with constant $s = 3$, as witnessed
by $1/3, 1/4, 1/2$ where $d(1/3, 1/4) = 2/5 > 39/100 = 3(d(1/3, 1/2) + d(1/2, 1/4))$. -/
theorem not_isBMetric_three_harmonicIntervalDist :
    ¬ BMetric.IsBMetric 3 harmonicIntervalDist := by
  intro hb
  let x : HarmonicIntervalSpace := ⟨1 / 3, Or.inl (by simp)⟩
  let y : HarmonicIntervalSpace := ⟨1 / 4, Or.inl (by simp)⟩
  let z : HarmonicIntervalSpace := ⟨1 / 2, Or.inl (by simp)⟩
  have htri := hb.triangle x y z
  simp only [harmonicIntervalDist_apply, x, y, z] at htri
  norm_num at htri

/-- Refutation of the unguarded quadrilateral inequality on `HarmonicIntervalSpace`: dropping the
endpoint exclusions $u, v \notin \{x, y\}$ fails at $x = u = 1/3$, $y = 1/4$, $v = 1/2$. -/
theorem not_forall_ne_rect_harmonicIntervalDist :
    ¬ ∀ x y u v : HarmonicIntervalSpace, u ≠ v →
      harmonicIntervalDist x y ≤
        3 * (harmonicIntervalDist x u + harmonicIntervalDist u v + harmonicIntervalDist v y) := by
  intro hrect
  exact not_isBMetric_three_harmonicIntervalDist
    (BRectangularMetric.isBMetric_of_forall_ne_rect (by norm_num) harmonicIntervalDist_nonneg
      harmonicIntervalDist_eq_zero_iff harmonicIntervalDist_comm hrect)

end HarmonicIntervalSpace

/-! ### Lemmas 2.3 and 2.4: Asymptotic Distortion and Non-Cauchy Subsequence Extraction -/

section AsymptoticLemmas

/-- Repaired two-sequence asymptotic distortion bound: adding eventual separation
`∀ᶠ n in atTop, x_seq n ≠ y_seq n` yields the $\frac{1}{s} d(x, y) \le \liminf d(x_n, y_n) \le
\limsup d(x_n, y_n) \le s\,d(x, y)$ sandwich. -/
theorem asymp_dist_bounds_of_convergesTo {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {x_seq y_seq : ℕ → X} {x y : X}
    (hx : BRectangularMetric.ConvergesTo d x_seq x)
    (hy : BRectangularMetric.ConvergesTo d y_seq y) (hxy : x ≠ y)
    (hxne : ∀ n, x_seq n ≠ x) (hyne : ∀ n, y_seq n ≠ y)
    (hsep : ∀ᶠ n in atTop, x_seq n ≠ y_seq n) :
    d x y / s ≤ liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop ∧
      liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop ≤
        limsup (fun n ↦ d (x_seq n) (y_seq n)) atTop ∧
      limsup (fun n ↦ d (x_seq n) (y_seq n)) atTop ≤ s * d x y := by
  have h := hd.dist_div_le_liminf_le_limsup_le_mul_of_convergesTo hx hy hxy hxne hyne hsep
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Counterexample showing that omitting eventual separation $x_n \ne y_n$ breaks the lower
bound $\frac{1}{s} d(x, y) \le \liminf d(x_n, y_n)$. -/
theorem exists_counterexample_lemma23a_without_eventually_ne :
    ∃ (X : Type) (s : ℝ) (d : X → X → ℝ) (x_seq y_seq : ℕ → X) (x y : X),
      BRectangularMetric.IsRectangularBMetric s d ∧
      BRectangularMetric.ConvergesTo d x_seq x ∧
      BRectangularMetric.ConvergesTo d y_seq y ∧ x ≠ y ∧
      (∀ n, x_seq n ≠ x) ∧ (∀ n, y_seq n ≠ y) ∧
      ¬ (d x y / s ≤ liminf (fun n ↦ d (x_seq n) (y_seq n)) atTop) := by
  have h := BRectangularMetric.exists_not_dist_div_le_liminf_without_eventually_ne
  exact ⟨Bool ⊕ ℕ, 1, RectangularMetric.nonHausdorffDist, Sum.inr, Sum.inr,
    Sum.inl false, Sum.inl true, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, not_le_of_gt h.2.2.2.2.2.2.2⟩

/-- One-sequence asymptotic distortion bound for injective Cauchy sequences converging to
$x \ne y$. -/
theorem asymp_dist_bounds_of_isCauchySeq_injective {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {x_seq : ℕ → X} {x y : X}
    (hc : BRectangularMetric.IsCauchySeq d x_seq) (hinj : Function.Injective x_seq)
    (hx : BRectangularMetric.ConvergesTo d x_seq x) (hxy : x ≠ y) :
    d x y / s ≤ liminf (fun n ↦ d (x_seq n) y) atTop ∧
      liminf (fun n ↦ d (x_seq n) y) atTop ≤
        limsup (fun n ↦ d (x_seq n) y) atTop ∧
      limsup (fun n ↦ d (x_seq n) y) atTop ≤ s * d x y := by
  have h := hd.dist_div_le_liminf_le_limsup_le_mul_of_isCauchySeq_of_injective hc hinj hx hxy
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Repaired non-Cauchy subsequence extraction for injective sequences with vanishing one-step and
two-step displacements. -/
theorem exists_subseq_bounds_of_not_isCauchySeq_injective {X : Type*} {s : ℝ} {d : X → X → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d) {x_seq : ℕ → X}
    (hinj : Function.Injective x_seq)
    (hstep1 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (nhds 0))
    (hstep2 : Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (nhds 0))
    (hnc : ¬ BRectangularMetric.IsCauchySeq d x_seq) :
    ∃ (ε : ℝ) (m n : ℕ → ℕ),
      0 < ε ∧ StrictMono m ∧ StrictMono n ∧ (∀ k, 0 < m k ∧ 0 < n k ∧ m k + 3 ≤ n k) ∧
      (ε ≤ liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ∧
        liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ≤
          limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ∧
        limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ∧
        liminf (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ≤
          limsup (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ∧
        limsup (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ≤ s * ε) ∧
      (ε ≤ liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ∧
        liminf (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ≤
          limsup (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ∧
        limsup (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop ≤ s ^ 2 * ε) := by
  rcases hd.exists_liminf_limsup_of_not_isCauchySeq_of_injective hinj hstep1 hstep2 hnc with
    ⟨ε, m, n, hε, hm, hn, hgap, h1, h2, h3, h4⟩
  refine ⟨ε, m, n, hε, hm, hn, fun k ↦ ?_, h1, h2, h3, h4⟩
  have hk := hgap k
  omega

/-- Counterexample refuting the non-Cauchy subsequence extraction bounds when injectivity of the
sequence is omitted. -/
theorem exists_counterexample_lemma24_without_injective :
    ∃ (X : Type) (s : ℝ) (d : X → X → ℝ) (x_seq : ℕ → X),
      BRectangularMetric.IsRectangularBMetric s d ∧
      Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 1))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ d (x_seq n) (x_seq (n + 2))) atTop (nhds 0) ∧
      ¬ BRectangularMetric.IsCauchySeq d x_seq ∧
      ∀ (ε : ℝ) (m n : ℕ → ℕ), 0 < ε →
        ¬ (ε ≤ liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k))) atTop ∧
          ε ≤ liminf (fun k ↦ d (x_seq (n k)) (x_seq (m k + 1))) atTop ∧
          ε ≤ liminf (fun k ↦ d (x_seq (m k)) (x_seq (n k + 1))) atTop ∧
          ε / s ≤ liminf (fun k ↦ d (x_seq (m k + 1)) (x_seq (n k + 1))) atTop) :=
  ⟨Bool ⊕ ℕ, 1, RectangularMetric.nonHausdorffDist, BRectangularMetric.stutterNonCauchySeq,
    BRectangularMetric.isRectangularBMetric_nonHausdorffDist le_rfl,
    BRectangularMetric.tendsto_nonHausdorffDist_stutterNonCauchySeq_succ,
    BRectangularMetric.tendsto_nonHausdorffDist_stutterNonCauchySeq_add_two,
    BRectangularMetric.not_isCauchySeq_stutterNonCauchySeq,
    fun _ m n hε ↦ BRectangularMetric.not_all_liminf_ge_stutterNonCauchySeq le_rfl hε m n⟩

end AsymptoticLemmas

/-! ### Definitions 2.5–2.7 and Example 2.8: Altering Distance Functions -/

section AlteringDistanceExamples

/-- The identity function $t \mapsto t$ is an altering distance function in $\Phi$. -/
theorem isAlteringDistanceFun_psi1 : IsAlteringDistanceFun (fun t : ℝ ↦ t) :=
  isAlteringDistanceFun_id

/-- The doubling function $t \mapsto 2t$ is an altering distance function in $\Phi$. -/
theorem isAlteringDistanceFun_psi2 : IsAlteringDistanceFun (fun t : ℝ ↦ 2 * t) :=
  isAlteringDistanceFun_two_mul

/-- The squaring function $t \mapsto t^2$ is an altering distance function in $\Phi$. -/
theorem isAlteringDistanceFun_psi3 : IsAlteringDistanceFun (fun t : ℝ ↦ t ^ 2) :=
  isAlteringDistanceFun_sq

end AlteringDistanceExamples

/-! ### Shared Orbit and Semicontinuity Helpers -/

section OrbitHelpers

private lemma antitone_nonneg_tendsto {f : ℕ → ℝ} (hf : Antitone f) (hnn : ∀ n, 0 ≤ f n) :
    ∃ r : ℝ, Tendsto f atTop (nhds r) := by
  rcases tendsto_atTop_of_antitone hf with hbot | ⟨r, hr⟩
  · exfalso
    rcases (hbot.eventually (Iio_mem_atBot (0 : ℝ))).exists with ⟨n, hn⟩
    linarith [hnn n]
  · exact ⟨r, hr⟩

private lemma le_zero_of_lowerSemicontinuousOn_of_tendsto {ϕ : ℝ → ℝ}
    (hϕ : LowerSemicontinuousOn ϕ (Ici 0)) {u : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hL_nn : 0 ≤ L) (hu : Tendsto u atTop (nhds L))
    {w : ℕ → ℝ} (hw : Tendsto w atTop (nhds 0)) (hle : ∀ n, ϕ (u n) ≤ w n) :
    ϕ L ≤ 0 := by
  by_contra! hpos
  have hu_within : Tendsto u atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hu_nn)
  have hev_lsc : ∀ᶠ n in atTop, ϕ L / 2 < ϕ (u n) :=
    hu_within.eventually (hϕ L hL_nn (ϕ L / 2) (half_lt_self hpos))
  have hev_w : ∀ᶠ n in atTop, w n < ϕ L / 2 := hw.eventually (Iio_mem_nhds (half_pos hpos))
  rcases (hev_lsc.and hev_w).exists with ⟨n, hn1, hn2⟩
  linarith [hle n]

private lemma le_of_upperSemicontinuousOn_of_tendsto {ϕ : ℝ → ℝ}
    (hϕ : UpperSemicontinuousOn ϕ (Ici 0)) {u : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hL_nn : 0 ≤ L) (hu : Tendsto u atTop (nhds L))
    {w : ℕ → ℝ} {M : ℝ} (hw : Tendsto w atTop (nhds M)) (hle : ∀ n, w n ≤ ϕ (u n)) :
    M ≤ ϕ L := by
  by_contra! hlt
  let c : ℝ := (ϕ L + M) / 2
  have hc1 : ϕ L < c := by dsimp only [c]; linarith
  have hc2 : c < M := by dsimp only [c]; linarith
  have hv_within : Tendsto u atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hu_nn)
  have hev_usc : ∀ᶠ n in atTop, ϕ (u n) < c := hv_within.eventually (hϕ L hL_nn c hc1)
  have hev_w : ∀ᶠ n in atTop, c < w n := hw.eventually (Ioi_mem_nhds hc2)
  rcases (hev_usc.and hev_w).exists with ⟨n, hn1, hn2⟩
  linarith [hle n]

private lemma periodic_fixedPt_of_tendsto_orbit_sum {X : Type*} {d : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ d x y) (heq_zero : ∀ x y, d x y = 0 → x = y)
    {T : X → X} {φ : X → ℝ} (hφ_nn : ∀ x, 0 ≤ φ x)
    (hstep : ∀ y₀ : X,
      Tendsto (fun n ↦ d ((T^[n]) y₀) ((T^[n + 1]) y₀) + φ ((T^[n]) y₀) + φ ((T^[n + 1]) y₀))
        atTop (nhds 0))
    {x₀ : X} (hninj : ¬ Function.Injective (fun n ↦ (T^[n]) x₀)) :
    ∃ z : X, T z = z ∧ φ z = 0 := by
  rw [Function.Injective] at hninj
  push Not at hninj
  rcases hninj with ⟨p, q, hpq, hne⟩
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let z : X := (T^[p]) x₀
  let m : ℕ := q - p
  have hTm : (T^[m]) z = z := by
    dsimp only [z]
    rw [← Function.iterate_add_apply T m p x₀, Nat.sub_add_cancel hlt.le, hpq]
  have hTkm : ∀ k : ℕ, (T^[k * m]) z = z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hTm, ih]
  let b : ℕ → ℝ := fun n ↦
    d ((T^[n]) z) ((T^[n + 1]) z) + φ ((T^[n]) z) + φ ((T^[n + 1]) z)
  have hb_const : ∀ k : ℕ, b (k * m) = b 0 := fun k ↦ by
    have hk1 : (T^[k * m + 1]) z = T z := by
      rw [add_comm (k * m) 1, Function.iterate_add_apply, hTkm k, Function.iterate_one]
    simp only [b, hTkm k, hk1, Function.iterate_zero_apply, zero_add, Function.iterate_one]
  have hm_top : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
    (strictMono_mul_right_of_pos (Nat.sub_pos_of_lt hlt)).tendsto_atTop
  have hb0 : b 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (((hstep z).comp hm_top).congr fun k ↦ hb_const k)
  simp only [b, Function.iterate_zero_apply, zero_add, Function.iterate_one] at hb0
  exact ⟨z, (heq_zero z (T z) (by linarith [hnonneg z (T z), hφ_nn z, hφ_nn (T z)])).symm,
    by linarith [hnonneg z (T z), hφ_nn z, hφ_nn (T z)]⟩

end OrbitHelpers

/-! ### Definition 2.9 and Theorem 2.10: Cho's Generalized Weakly Contractive Mappings -/

section ChoTheorem

/-- Auxiliary maximum term $m(x, y, \mathrm{dist}, T, \varphi)$ in Cho's generalized weak
contraction condition on a metric space. -/
@[expose] noncomputable def choMaxTerm {X : Type*} [Dist X]
    (T : X → X) (φ : X → ℝ) (x y : X) : ℝ :=
  max (dist x y + φ x + φ y)
    (max (dist x (T x) + φ x + φ (T x))
      (max (dist y (T y) + φ y + φ (T y))
        ((1 / 2 : ℝ) * (dist x (T y) + φ x + φ (T y) + dist y (T x) + φ (T x) + φ y))))

/-- Definitional unfolding of `choMaxTerm`. -/
lemma choMaxTerm_def {X : Type*} [Dist X] (T : X → X) (φ : X → ℝ) (x y : X) :
    choMaxTerm T φ x y =
      max (dist x y + φ x + φ y)
        (max (dist x (T x) + φ x + φ (T x))
          (max (dist y (T y) + φ y + φ (T y))
            ((1 / 2 : ℝ) * (dist x (T y) + φ x + φ (T y) + dist y (T x) + φ (T x) + φ y)))) :=
  rfl

/-- Evaluation formula for `choMaxTerm T φ x y`. -/
@[simp, grind =]
lemma choMaxTerm_apply {X : Type*} [Dist X] (T : X → X) (φ : X → ℝ) (x y : X) :
    choMaxTerm T φ x y =
      max (dist x y + φ x + φ y)
        (max (dist x (T x) + φ x + φ (T x))
          (max (dist y (T y) + φ y + φ (T y))
            ((1 / 2 : ℝ) * (dist x (T y) + φ x + φ (T y) + dist y (T x) + φ (T x) + φ y)))) :=
  rfl

/-- Auxiliary two-term maximum $l(x, y, \mathrm{dist}, T, \varphi)$ in Cho's generalized weak
contraction condition on a metric space. -/
@[expose] def choRightTerm {X : Type*} [Dist X] (T : X → X) (φ : X → ℝ) (x y : X) : ℝ :=
  max (dist x y + φ x + φ y) (dist y (T y) + φ y + φ (T y))

/-- Definitional unfolding of `choRightTerm`. -/
lemma choRightTerm_def {X : Type*} [Dist X] (T : X → X) (φ : X → ℝ) (x y : X) :
    choRightTerm T φ x y = max (dist x y + φ x + φ y) (dist y (T y) + φ y + φ (T y)) :=
  rfl

/-- Evaluation formula for `choRightTerm T φ x y`. -/
@[simp, grind =]
lemma choRightTerm_apply {X : Type*} [Dist X] (T : X → X) (φ : X → ℝ) (x y : X) :
    choRightTerm T φ x y = max (dist x y + φ x + φ y) (dist y (T y) + φ y + φ (T y)) :=
  rfl

/-- Cho's generalized weakly contractive mapping condition on a metric space $(X, \mathrm{dist})$:
$\varphi \ge 0$ is lower semicontinuous, $\psi : [0, \infty) \to [0, \infty)$ is continuous and
vanishes only at $0$ (without assuming monotonicity), $\phi : [0, \infty) \to [0, \infty)$ is
lower semicontinuous and vanishes only at $0$, and
$\psi(d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le \psi(m(x, y)) - \phi(l(x, y))$. -/
@[expose] def IsChoWeakContraction {X : Type*} [MetricSpace X] (T : X → X) (φ : X → ℝ)
    (ψ ϕ : ℝ → ℝ) : Prop :=
  LowerSemicontinuous φ ∧ (∀ x, 0 ≤ φ x) ∧ MapsTo ψ (Ici 0) (Ici 0) ∧
    ContinuousOn ψ (Ici 0) ∧ (∀ t ≥ 0, ψ t = 0 ↔ t = 0) ∧
    MapsTo ϕ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn ϕ (Ici 0) ∧
    (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
    ∀ x y : X, ψ (dist (T x) (T y) + φ (T x) + φ (T y)) ≤
      ψ (choMaxTerm T φ x y) - ϕ (choRightTerm T φ x y)

/-- Definitional unfolding of `IsChoWeakContraction`. -/
lemma isChoWeakContraction_def {X : Type*} [MetricSpace X] (T : X → X) (φ : X → ℝ)
    (ψ ϕ : ℝ → ℝ) :
    IsChoWeakContraction T φ ψ ϕ =
      (LowerSemicontinuous φ ∧ (∀ x, 0 ≤ φ x) ∧ MapsTo ψ (Ici 0) (Ici 0) ∧
        ContinuousOn ψ (Ici 0) ∧ (∀ t ≥ 0, ψ t = 0 ↔ t = 0) ∧
        MapsTo ϕ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn ϕ (Ici 0) ∧
        (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
        ∀ x y : X, ψ (dist (T x) (T y) + φ (T x) + φ (T y)) ≤
          ψ (choMaxTerm T φ x y) - ϕ (choRightTerm T φ x y)) :=
  rfl

/-- Unfolding characterization of `IsChoWeakContraction`. -/
@[grind =]
lemma isChoWeakContraction_iff {X : Type*} [MetricSpace X] {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} :
    IsChoWeakContraction T φ ψ ϕ ↔
      LowerSemicontinuous φ ∧ (∀ x, 0 ≤ φ x) ∧ MapsTo ψ (Ici 0) (Ici 0) ∧
        ContinuousOn ψ (Ici 0) ∧ (∀ t ≥ 0, ψ t = 0 ↔ t = 0) ∧
        MapsTo ϕ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn ϕ (Ici 0) ∧
        (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
        ∀ x y : X, ψ (dist (T x) (T y) + φ (T x) + φ (T y)) ≤
          ψ (choMaxTerm T φ x y) - ϕ (choRightTerm T φ x y) :=
  Iff.rfl

private lemma cho_limit_eq_zero {ψ ϕ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ici 0))
    (hϕ_maps : MapsTo ϕ (Ici 0) (Ici 0)) (hϕ_lsc : LowerSemicontinuousOn ϕ (Ici 0))
    (hϕ_zero : ∀ t ≥ 0, ϕ t = 0 ↔ t = 0) {u v w : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n) (hw_nn : ∀ n, 0 ≤ w n) (hL_nn : 0 ≤ L)
    (hu : Tendsto u atTop (nhds L)) (hv : Tendsto v atTop (nhds L)) (hw : Tendsto w atTop (nhds L))
    (hineq : ∀ n, ψ (u n) ≤ ψ (v n) - ϕ (w n)) :
    L = 0 := by
  have hψu : Tendsto (fun n ↦ ψ (u n)) atTop (nhds (ψ L)) :=
    (hψ_cont L hL_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hu_nn))
  have hψv : Tendsto (fun n ↦ ψ (v n)) atTop (nhds (ψ L)) :=
    (hψ_cont L hL_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv (Eventually.of_forall hv_nn))
  have hdiff : Tendsto (fun n ↦ ψ (v n) - ψ (u n)) atTop (nhds 0) := by
    simpa only [sub_self] using hψv.sub hψu
  have hϕL : ϕ L ≤ 0 := le_zero_of_lowerSemicontinuousOn_of_tendsto hϕ_lsc hw_nn hL_nn hw hdiff
    fun n ↦ by linarith [hineq n]
  exact (hϕ_zero L hL_nn).mp (le_antisymm hϕL (hϕ_maps hL_nn))

private lemma cho_orbit_tendsto_zero {X : Type*} [MetricSpace X] {T : X → X} {φ : X → ℝ}
    {ψ ϕ : ℝ → ℝ} (h : IsChoWeakContraction T φ ψ ϕ) (x₀ : X) :
    Tendsto (fun n ↦ dist ((T^[n]) x₀) ((T^[n + 1]) x₀) +
      φ ((T^[n]) x₀) + φ ((T^[n + 1]) x₀)) atTop (nhds 0) := by
  rcases h with ⟨_, hφ_nn, _, hψ_cont, _, hϕ_maps, hϕ_lsc, hϕ_zero, hcontr⟩
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  let b : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦
    add_nonneg (add_nonneg dist_nonneg (hφ_nn (x n))) (hφ_nn (x (n + 1)))
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  have hstep : ∀ n, choMaxTerm T φ (x n) (x (n + 1)) = max (b n) (b (n + 1)) ∧
      choRightTerm T φ (x n) (x (n + 1)) = max (b n) (b (n + 1)) := fun n ↦ by
    have htri := dist_triangle (x n) (x (n + 1)) (x (n + 2))
    have havg : (1 / 2 : ℝ) * (dist (x n) (x (n + 2)) + φ (x n) + φ (x (n + 2)) +
        dist (x (n + 1)) (x (n + 1)) + φ (x (n + 1)) + φ (x (n + 1))) ≤ max (b n) (b (n + 1)) := by
      rw [dist_self]
      have h1 : (1 / 2 : ℝ) * (b n + b (n + 1)) ≤ max (b n) (b (n + 1)) := by
        rcases le_total (b n) (b (n + 1)) with hbn | hbn <;>
          linarith [le_max_left (b n) (b (n + 1)), le_max_right (b n) (b (n + 1))]
      linarith [show dist (x n) (x (n + 2)) + φ (x n) + φ (x (n + 2)) + 0 + φ (x (n + 1)) +
        φ (x (n + 1)) ≤ b n + b (n + 1) by simp only [b]; linarith]
    simp only [choMaxTerm_apply, choRightTerm_apply, hTx]
    change max (b n) (max (b n) (max (b (n + 1)) _)) = max (b n) (b (n + 1)) ∧
      max (b n) (b (n + 1)) = max (b n) (b (n + 1))
    exact ⟨by rw [← max_assoc (b n) (b n), max_self, ← max_assoc, max_eq_left havg], rfl⟩
  have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n ↦ by
    by_contra! hlt
    have hineq := hcontr (x n) (x (n + 1))
    rw [(hstep n).1, (hstep n).2, max_eq_right hlt.le, hTx, hTx] at hineq
    change ψ (b (n + 1)) ≤ ψ (b (n + 1)) - ϕ (b (n + 1)) at hineq
    have hb0 := (hϕ_zero (b (n + 1)) (hb_nn (n + 1))).mp
      (le_antisymm (by linarith) (hϕ_maps (hb_nn (n + 1))))
    linarith [hb_nn n]
  obtain ⟨r, hr⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hb_anti) hb_nn
  have hr0 : r = 0 := cho_limit_eq_zero hψ_cont hϕ_maps hϕ_lsc hϕ_zero (fun n ↦ hb_nn (n + 1))
      hb_nn hb_nn (ge_of_tendsto' hr hb_nn) ((tendsto_add_atTop_iff_nat 1).mpr hr) hr hr fun n ↦ by
    have hineq := hcontr (x n) (x (n + 1))
    rwa [(hstep n).1, (hstep n).2, max_eq_left (hb_anti n), hTx, hTx] at hineq
  simpa only [b, x, hr0] using hr

/-- **Cho's fixed-point theorem**: on a nonempty complete metric space, every Cho generalized
weakly contractive mapping $T$ admits a unique fixed point $z \in X$, and every fixed point
satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_isChoWeakContraction {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ}
    (h : IsChoWeakContraction T φ ψ ϕ) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  have horbit_zero := fun y₀ : X ↦ cho_orbit_tendsto_zero h y₀
  rcases h with ⟨hφ_lsc, hφ_nn, _, hψ_cont, _, hϕ_maps, hϕ_lsc, hϕ_zero, hcontr⟩
  have hφ_of_fixed : ∀ u : X, T u = u → φ u = 0 := fun u huT ↦ by
    have h2nn : 0 ≤ 2 * φ u := by linarith [hφ_nn u]
    have hineq := hcontr u u
    simp only [choMaxTerm_apply, choRightTerm_apply, huT, dist_self, zero_add,
      show φ u + φ u = 2 * φ u by ring,
      show (1 / 2 : ℝ) * (2 * φ u + 0 + φ u + φ u) = 2 * φ u by ring, max_self] at hineq
    linarith [(hϕ_zero (2 * φ u) h2nn).mp (le_antisymm (by linarith) (hϕ_maps h2nn))]
  have h_uniq : ∀ {z u : X}, T z = z → φ z = 0 → T u = u → φ u = 0 → z = u := by
    intro z u hzT hzφ huT huφ
    have hineq := hcontr z u
    have hmax : choMaxTerm T φ z u = dist z u := by
      simp only [choMaxTerm_apply, hzT, huT, hzφ, huφ, dist_self, add_zero, dist_comm u z]
      have hhalf : (1 / 2 : ℝ) * (dist z u + dist z u) = dist z u := by ring
      rw [hhalf, max_eq_right dist_nonneg, max_eq_right dist_nonneg, max_self]
    have hright : choRightTerm T φ z u = dist z u := by
      simp only [choRightTerm_apply, huT, hzφ, huφ, dist_self, add_zero, max_eq_left dist_nonneg]
    rw [hzT, huT, hzφ, huφ, add_zero, add_zero, hmax, hright] at hineq
    exact dist_eq_zero.mp ((hϕ_zero (dist z u) dist_nonneg).mp
      (le_antisymm (by linarith) (hϕ_maps dist_nonneg)))
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  by_cases hinj : Function.Injective x
  · let b : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
    have hb_tend : Tendsto b atTop (nhds 0) := horbit_zero x₀
    have hstep1 : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ by linarith [hφ_nn (x n), hφ_nn (x (n + 1))]) hb_tend
    have hφ_tend : Tendsto (fun n ↦ φ (x n)) atTop (nhds 0) :=
      squeeze_zero (fun n ↦ hφ_nn (x n))
        (fun n ↦ by linarith [dist_nonneg (x := x n) (y := x (n + 1)), hφ_nn (x (n + 1))]) hb_tend
    have hstep2 : Tendsto (fun n ↦ dist (x n) (x (n + 2))) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle (x n) (x (n + 1)) (x (n + 2)))
        (by simpa only [add_zero] using hstep1.add ((tendsto_add_atTop_iff_nat 1).mpr hstep1))
    have hcauchy : CauchySeq x := by
      by_contra hnc
      rw [← BRectangularMetric.isCauchySeq_dist_iff] at hnc
      have hrec : BRectangularMetric.IsRectangularBMetric 1 (dist : X → X → ℝ) :=
        BRectangularMetric.isRectangularBMetric_dist
      rcases hrec.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1 hstep2 hnc with
        ⟨ε, m, n, L₁, L₂, L₃, L₄, hε, hm, hn, _, ht1, ht2, ht3, ht4, hL1, hL2, hL3, hL4⟩
      rw [show L₁ = ε by linarith [hL1.1, hL1.2]] at ht1
      rw [show L₂ = ε by linarith [hL2.1, hL2.2]] at ht2
      rw [show L₃ = ε by linarith [hL3.1, hL3.2]] at ht3
      rw [show L₄ = ε by linarith [hL4.1, hL4.2]] at ht4
      have hφm : Tendsto (fun k ↦ φ (x (m k))) atTop (nhds 0) := hφ_tend.comp hm.tendsto_atTop
      have hφm1 : Tendsto (fun k ↦ φ (x (m k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hm.tendsto_atTop)
      have hφn : Tendsto (fun k ↦ φ (x (n k))) atTop (nhds 0) := hφ_tend.comp hn.tendsto_atTop
      have hφn1 : Tendsto (fun k ↦ φ (x (n k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hn.tendsto_atTop)
      have hbm : Tendsto (fun k ↦ b (m k)) atTop (nhds 0) := hb_tend.comp hm.tendsto_atTop
      have hbn : Tendsto (fun k ↦ b (n k)) atTop (nhds 0) := hb_tend.comp hn.tendsto_atTop
      let lhs : ℕ → ℝ := fun k ↦
        dist (x (m k + 1)) (x (n k + 1)) + φ (x (m k + 1)) + φ (x (n k + 1))
      let M : ℕ → ℝ := fun k ↦ choMaxTerm T φ (x (m k)) (x (n k))
      let L : ℕ → ℝ := fun k ↦ choRightTerm T φ (x (m k)) (x (n k))
      have hterm1 : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) + φ (x (m k)) + φ (x (n k)))
          atTop (nhds ε) := by simpa only [add_zero] using (ht1.add hφm).add hφn
      have hterm4 : Tendsto (fun k ↦ (1 / 2 : ℝ) * (dist (x (m k)) (x (n k + 1)) + φ (x (m k)) +
          φ (x (n k + 1)) + dist (x (n k)) (x (m k + 1)) + φ (x (m k + 1)) + φ (x (n k))))
          atTop (nhds ε) := by
        have hsum := (((((ht3.add hφm).add hφn1).add ht2).add hφm1).add hφn).const_mul (1 / 2 : ℝ)
        simpa only [add_zero, show (1 / 2 : ℝ) * (ε + ε) = ε by ring] using hsum
      have hε0 : ε = 0 := cho_limit_eq_zero (u := lhs) (v := M) (w := L)
        hψ_cont hϕ_maps hϕ_lsc hϕ_zero
        (fun _ ↦ add_nonneg (add_nonneg dist_nonneg (hφ_nn _)) (hφ_nn _))
        (fun _ ↦ le_max_of_le_left (add_nonneg (add_nonneg dist_nonneg (hφ_nn _)) (hφ_nn _)))
        (fun _ ↦ le_max_of_le_left (add_nonneg (add_nonneg dist_nonneg (hφ_nn _)) (hφ_nn _)))
        hε.le (by simpa only [lhs, add_zero] using (ht4.add hφm1).add hφn1)
        (by simpa only [M, choMaxTerm_apply, b, hTx, max_eq_right hε.le, max_self] using
          hterm1.max (hbm.max (hbn.max hterm4)))
        (by simpa only [L, choRightTerm_apply, b, hTx, max_eq_left hε.le] using hterm1.max hbn)
        fun k ↦ by simpa only [lhs, M, L, hTx] using hcontr (x (m k)) (x (n k))
      linarith
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hφz : φ z = 0 := le_antisymm (by
      by_contra! hpos
      rcases ((hz.eventually (hφ_lsc z (φ z / 2) (half_lt_self hpos))).and
        (hφ_tend.eventually (Iio_mem_nhds (half_pos hpos)))).exists with ⟨n, hn1, hn2⟩
      linarith) (hφ_nn z)
    let δ : ℝ := dist z (T z) + φ (T z)
    have hδ_nn : 0 ≤ δ := add_nonneg dist_nonneg (hφ_nn (T z))
    let lhs : ℕ → ℝ := fun n ↦ dist (x (n + 1)) (T z) + φ (x (n + 1)) + φ (T z)
    let M : ℕ → ℝ := fun n ↦ choMaxTerm T φ (x n) z
    let L : ℕ → ℝ := fun n ↦ choRightTerm T φ (x n) z
    have hz1 : Tendsto (fun n ↦ x (n + 1)) atTop (nhds z) := (tendsto_add_atTop_iff_nat 1).mpr hz
    have hφ1 : Tendsto (fun n ↦ φ (x (n + 1))) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hφ_tend
    have hterm1 : Tendsto (fun n ↦ dist (x n) z + φ (x n) + φ z) atTop (nhds 0) := by
      simpa only [hφz, add_zero] using (tendsto_iff_dist_tendsto_zero.mp hz).add hφ_tend
    have hterm4 : Tendsto (fun n ↦ (1 / 2 : ℝ) * (dist (x n) (T z) + φ (x n) + φ (T z) +
        dist z (x (n + 1)) + φ (x (n + 1)) + φ z)) atTop (nhds ((1 / 2 : ℝ) * δ)) := by
      have h1 := hz.dist (tendsto_const_nhds (x := T z))
      have h2 : Tendsto (fun n ↦ dist z (x (n + 1))) atTop (nhds 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := z)).dist hz1
      simpa only [δ, hφz, add_zero] using (((((h1.add hφ_tend).add
        (tendsto_const_nhds (x := φ (T z)))).add h2).add hφ1).add
        (tendsto_const_nhds (x := φ z))).const_mul (1 / 2 : ℝ)
    have heq : max δ ((1 / 2 : ℝ) * δ) = δ := max_eq_left (by linarith)
    have hδ0 : δ = 0 := cho_limit_eq_zero (u := lhs) (v := M) (w := L)
      hψ_cont hϕ_maps hϕ_lsc hϕ_zero
      (fun _ ↦ add_nonneg (add_nonneg dist_nonneg (hφ_nn _)) (hφ_nn _))
      (fun _ ↦ le_max_of_le_left (add_nonneg (add_nonneg dist_nonneg (hφ_nn _)) (hφ_nn _)))
      (fun _ ↦ le_max_of_le_left (add_nonneg (add_nonneg dist_nonneg (hφ_nn _)) (hφ_nn _)))
      hδ_nn (by
        simpa only [lhs, δ, add_zero] using
          ((hz1.dist (tendsto_const_nhds (x := T z))).add hφ1).add (tendsto_const_nhds))
      (by
        simpa only [M, choMaxTerm_apply, b, hTx, hφz, add_zero, δ, heq,
          max_eq_right hδ_nn] using
          hterm1.max (hb_tend.max ((tendsto_const_nhds (x := δ)).max hterm4)))
      (by simpa only [L, choRightTerm_apply, hφz, add_zero, δ, max_eq_right hδ_nn] using
        hterm1.max (tendsto_const_nhds (x := δ)))
      fun n ↦ by simpa only [lhs, M, L, hTx] using hcontr (x n) z
    have hTz : T z = z :=
      (dist_eq_zero.mp (by linarith [dist_nonneg (x := z) (y := T z), hφ_nn (T z)])).symm
    exact ⟨⟨z, hTz, fun u huT ↦ (h_uniq hTz hφz huT (hφ_of_fixed u huT)).symm⟩, hφ_of_fixed⟩
  · rcases periodic_fixedPt_of_tendsto_orbit_sum (fun _ _ ↦ dist_nonneg)
        (fun _ _ ↦ dist_eq_zero.mp) hφ_nn horbit_zero hinj with ⟨z, hzT, hzφ⟩
    exact ⟨⟨z, hzT, fun u huT ↦ (h_uniq hzT hzφ huT (hφ_of_fixed u huT)).symm⟩, hφ_of_fixed⟩

end ChoTheorem

/-! ### Definition 2.11, Example 2.12 (Items (1)–(16)), and Definition 2.13: $C$-Class Catalog -/

section CClassExamples

/-- Item (1) of the $C$-class catalog: $(s, t) \mapsto s - t$ belongs to $\mathcal{C}$. -/
theorem isCClassFunction_ex212_1 : IsCClassFunction (fun s t : ℝ ↦ s - t) :=
  isCClassFunction_sub

/-- Item (2) of the $C$-class catalog: $(s, t) \mapsto ms$ belongs to $\mathcal{C}$ for
$m \in (0, 1)$. -/
theorem isCClassFunction_ex212_2 {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    IsCClassFunction (fun s _ : ℝ ↦ m * s) :=
  isCClassFunction_const_mul hm.2

/-- Item (3) of the $C$-class catalog: $(s, t) \mapsto \frac{s}{(1 + t)^r}$ belongs to $\mathcal{C}$
for every $r > 0$. -/
theorem isCClassFunction_ex212_3 {r : ℝ} (hr : 0 < r) :
    IsCClassFunction (fun s t : ℝ ↦ s / (1 + t) ^ r) :=
  isCClassFunction_div_one_add_rpow hr

/-- Item (4) counterexample: unparenthesized $(s, t) \mapsto \frac{\log(t + a^s)}{1 + t}$ fails
`IsCClassFunction` for every $a \in \mathbb{R}$. -/
theorem not_isCClassFunction_ex212_4 (a : ℝ) :
    ¬ IsCClassFunction (fun s t : ℝ ↦ Real.log (t + a ^ s) / (1 + t)) :=
  not_isCClassFunction_logAddRpowDivOneAdd a

/-- Item (4) repaired base-$a$ form: $(s, t) \mapsto \log_a\bigl(\frac{t + a^s}{1 + t}\bigr)$
belongs to $\mathcal{C}$ for every $a > 1$. -/
theorem isCClassFunction_ex212_4_repaired_logb {a : ℝ} (ha : 1 < a) :
    IsCClassFunction (fun s t : ℝ ↦ Real.logb a ((t + a ^ s) / (1 + t))) :=
  isCClassFunction_ansariLogBaseCClass ha

/-- Item (4) repaired natural-logarithm form: $(s, t) \mapsto \log\bigl(\frac{t + a^s}{1 + t}\bigr)$
belongs to $\mathcal{C}$ for $0 < a \le e$. -/
theorem isCClassFunction_ex212_4_repaired_log {a : ℝ} (ha0 : 0 < a) (hae : a ≤ Real.exp 1) :
    IsCClassFunction (fun s t : ℝ ↦ Real.log ((t + a ^ s) / (1 + t))) :=
  isCClassFunction_ansariLogCClass ha0 hae

/-- Item (5) unparenthesized counterexample: $(s, t) \mapsto \frac{\log(1 + a^s)}{2}$ fails
`IsCClassFunction` for every $a \in \mathbb{R}$. -/
theorem not_isCClassFunction_ex212_5_unparen (a : ℝ) :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ Real.log (1 + a ^ s) / 2) :=
  not_isCClassFunction_log_one_add_rpow_div_two a

/-- Item (5) range counterexample: even parenthesized
$(s, t) \mapsto \log\bigl(\frac{1 + a^s}{2}\bigr)$ fails `IsCClassFunction` when $a > e$. -/
theorem not_isCClassFunction_ex212_5_gt_exp_one {a : ℝ} (ha : Real.exp 1 < a) :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) :=
  not_isCClassFunction_log_one_add_rpow_div_two_inside_of_exp_one_lt ha

/-- Item (5) repaired form: $(s, t) \mapsto \log\bigl(\frac{1 + a^s}{2}\bigr)$ belongs to
$\mathcal{C}$ when $0 < a \le e$. -/
theorem isCClassFunction_ex212_5_repaired {a : ℝ} (ha0 : 0 < a) (hae : a ≤ Real.exp 1) :
    IsCClassFunction (fun s _ : ℝ ↦ Real.log ((1 + a ^ s) / 2)) :=
  isCClassFunction_log_one_add_rpow_div_two_inside ha0 hae

/-- Item (6) of the $C$-class catalog: $(s, t) \mapsto (s + l)^{1 / (1 + t)^r} - l$ belongs to
$\mathcal{C}$ for $l > 1$ and $r > 0$. -/
theorem isCClassFunction_ex212_6 {l r : ℝ} (hl : 1 < l) (hr : 0 < r) :
    IsCClassFunction (fun s t : ℝ ↦ (s + l) ^ (1 / (1 + t) ^ r) - l) :=
  isCClassFunction_add_rpow_inv_one_add_rpow_sub hl hr

/-- Item (7) of the $C$-class catalog: $(s, t) \mapsto s \log_{t + a}(a)$ belongs to $\mathcal{C}$
for $a > 1$. -/
theorem isCClassFunction_ex212_7 {a : ℝ} (ha : 1 < a) :
    IsCClassFunction (fun s t : ℝ ↦ s * Real.logb (t + a) a) :=
  isCClassFunction_mul_logb_add ha

/-- Item (8) of the $C$-class catalog:
$(s, t) \mapsto s - \frac{1 + s}{2 + s} \cdot \frac{t}{1 + t}$ belongs to $\mathcal{C}$. -/
theorem isCClassFunction_ex212_8 :
    IsCClassFunction (fun s t : ℝ ↦ s - (1 + s) / (2 + s) * (t / (1 + t))) :=
  isCClassFunction_sub_one_add_div_two_add_mul

/-- Item (9) of the $C$-class catalog: $(s, t) \mapsto s\,\beta(s)$ belongs to $\mathcal{C}$ for
continuous $\beta : [0, \infty) \to (0, 1)$. -/
theorem isCClassFunction_ex212_9 {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Ici 0))
    (hβ_maps : MapsTo β (Ici 0) (Set.Ioo 0 1)) :
    IsCClassFunction (fun s _ : ℝ ↦ s * β s) :=
  isCClassFunction_mul_of_lt_one hβ_cont fun _ hs ↦ (hβ_maps hs).2

/-- Item (10) of the $C$-class catalog: $(s, t) \mapsto s - \frac{t}{k + t}$ belongs to
$\mathcal{C}$ for every $k > 0$. -/
theorem isCClassFunction_ex212_10 {k : ℝ} (hk : 0 < k) :
    IsCClassFunction (fun s t : ℝ ↦ s - t / (k + t)) :=
  isCClassFunction_sub_div_const_add hk

/-- Exact parameter equivalence for item (10) of the $C$-class catalog. -/
theorem isCClassFunction_ex212_10_iff {k : ℝ} :
    IsCClassFunction (fun s t : ℝ ↦ s - t / (k + t)) ↔ 0 < k :=
  isCClassFunction_sub_div_const_add_iff

/-- Item (11) of the $C$-class catalog: $(s, t) \mapsto s - \varphi(s)$ belongs to $\mathcal{C}$
for continuous $\varphi : [0, \infty) \to [0, \infty)$ with $\varphi(t) = 0 \iff t = 0$. -/
theorem isCClassFunction_ex212_11 {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_zero : ∀ t ≥ 0, φ t = 0 ↔ t = 0) :
    IsCClassFunction (fun s _ : ℝ ↦ s - φ s) :=
  isCClassFunction_sub_left_of_zero_iff hφ_cont hφ_nn fun s hs ↦ (hφ_zero s hs).mp

/-- Item (12) of the $C$-class catalog: $(s, t) \mapsto s\,h(s, t)$ belongs to $\mathcal{C}$ for
continuous $h$ on $[0, \infty)^2$ with $h(s, t) < 1$ on $(0, \infty)^2$. -/
theorem isCClassFunction_ex212_12 {h : ℝ → ℝ → ℝ}
    (hh_cont : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ici 0))
    (hh_lt : ∀ s > 0, ∀ t > 0, h s t < 1) :
    IsCClassFunction (fun s t : ℝ ↦ s * h s t) :=
  isCClassFunction_mul_of_lt_one_pos hh_cont hh_lt

/-- Item (13) of the $C$-class catalog:
$(s, t) \mapsto s - \frac{2 + t}{1 + t} t$ belongs to $\mathcal{C}$. -/
theorem isCClassFunction_ex212_13 :
    IsCClassFunction (fun s t : ℝ ↦ s - (2 + t) / (1 + t) * t) :=
  isCClassFunction_sub_two_add_div_one_add_mul

/-- Item (14) of the $C$-class catalog: $(s, t) \mapsto (\log(1 + s^n))^{1 / n}$ belongs to
$\mathcal{C}$ for every natural number $n \ge 1$. -/
theorem isCClassFunction_ex212_14 {n : ℕ} (hn : 1 ≤ n) :
    IsCClassFunction (fun s _ : ℝ ↦ (Real.log (1 + s ^ n)) ^ (1 / (n : ℝ))) :=
  isCClassFunction_log_one_add_pow_rpow_inv hn

/-- Item (15) counterexample: upper semicontinuity alone on $\phi : [0, \infty) \to [0, \infty)$
with $\phi(0) = 0$ and $\phi(t) < t$ ($t > 0$) does not make $(s, t) \mapsto \phi(s)$ continuous on
$[0, \infty)^2$ or a $C$-class function. -/
theorem not_isCClassFunction_ex212_15_usc :
    ∃ ϕ : ℝ → ℝ, (∀ t ≥ 0, 0 ≤ ϕ t) ∧ UpperSemicontinuous ϕ ∧ ϕ 0 = 0 ∧
      (∀ t > 0, ϕ t < t) ∧ ¬ IsCClassFunction (fun s _ : ℝ ↦ ϕ s) :=
  ⟨uscSpikeGauge, fun s _ ↦ uscSpikeGauge_nonneg s, upperSemicontinuous_uscSpikeGauge,
    uscSpikeGauge_zero, fun _ hs ↦ uscSpikeGauge_lt_self hs, not_isCClassFunction_uscSpikeGauge⟩

/-- Item (15) repaired characterization: when $\phi(0) = 0$ and $\phi(t) < t$ for $t > 0$,
$(s, t) \mapsto \phi(s)$ belongs to $\mathcal{C}$ if and only if $\phi$ is continuous on
$[0, \infty)$. -/
theorem isCClassFunction_ex212_15_repaired {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0)
    (hϕ_lt : ∀ s > 0, ϕ s < s) :
    IsCClassFunction (fun s _ : ℝ ↦ ϕ s) ↔ ContinuousOn ϕ (Ici 0) :=
  isCClassFunction_const_right_iff_continuousOn hϕ0 hϕ_lt

/-- Item (16) of the $C$-class catalog: $(s, t) \mapsto \frac{s}{(1 + s)^r}$ belongs to
$\mathcal{C}$ for every $r > 0$. -/
theorem isCClassFunction_ex212_16 {r : ℝ} (hr : 0 < r) :
    IsCClassFunction (fun s _ : ℝ ↦ s / (1 + s) ^ r) :=
  isCClassFunction_div_one_add_left_rpow hr

end CClassExamples

/-! ### Shared `weakContractionMax`, Definitions 2.14 & 2.16, and Theorems 2.15 & 2.17 -/

section RossafiKariTheorems

/-- Shared three-term maximum $M(x, y, d, T, \varphi)$ used in generalized weak contractions,
$(\psi, \varphi, \phi)$-contractions, and $C$-class $F$-generalized weak contractions on a
rectangular $b$-metric space $(X, d)$. -/
@[expose] def weakContractionMax {X : Type*} (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (x y : X) : ℝ :=
  max (d x y + φ x + φ y) (max (d x (T x) + φ x + φ (T x)) (d y (T y) + φ y + φ (T y)))

/-- Definitional unfolding of `weakContractionMax`. -/
lemma weakContractionMax_def {X : Type*} (d : X → X → ℝ) (T : X → X) (φ : X → ℝ) (x y : X) :
    weakContractionMax d T φ x y =
      max (d x y + φ x + φ y) (max (d x (T x) + φ x + φ (T x)) (d y (T y) + φ y + φ (T y))) :=
  rfl

/-- Evaluation formula for `weakContractionMax d T φ x y`. -/
@[simp, grind =]
lemma weakContractionMax_apply {X : Type*} (d : X → X → ℝ) (T : X → X) (φ : X → ℝ) (x y : X) :
    weakContractionMax d T φ x y =
      max (d x y + φ x + φ y) (max (d x (T x) + φ x + φ (T x)) (d y (T y) + φ y + φ (T y))) :=
  rfl

/-- Symmetry of `weakContractionMax` when $d$ is symmetric. -/
theorem weakContractionMax_symm {X : Type*} {d : X → X → ℝ} (hd : ∀ a b, d a b = d b a)
    (T : X → X) (φ : X → ℝ) (x y : X) :
    weakContractionMax d T φ x y = weakContractionMax d T φ y x := by
  simp only [weakContractionMax_apply, hd x y, add_assoc]
  rw [add_comm (φ x) (φ y), max_comm (d x (T x) + (φ x + φ (T x))) (d y (T y) + (φ y + φ (T y)))]

/-- Nonnegativity of `weakContractionMax` when $d$ and $\varphi$ are nonnegative. -/
theorem weakContractionMax_nonneg {X : Type*} {d : X → X → ℝ} {T : X → X} {φ : X → ℝ}
    {x y : X} (hd : 0 ≤ d x y) (hx : 0 ≤ φ x) (hy : 0 ≤ φ y) :
    0 ≤ weakContractionMax d T φ x y :=
  le_max_of_le_left (add_nonneg (add_nonneg hd hx) hy)

/-- Rossafi–Kari generalized weakly contractive mapping on $(X, d)$ with dilation parameter $s$:
$\varphi : X \to [0, \infty)$ is sequentially lower semicontinuous, $\psi \in \Phi$ is an altering
distance function, $\phi : [0, \infty) \to [0, \infty)$ is lower semicontinuous and vanishes
exclusively at $0$, and
$\psi(s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le \psi(M(x, y)) - \phi(M(x, y))$. -/
@[expose] def IsGeneralizedWeakContraction {X : Type*} (s : ℝ) (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) : Prop :=
  BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
    MapsTo ϕ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn ϕ (Ici 0) ∧
    (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
    ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      ψ (weakContractionMax d T φ x y) - ϕ (weakContractionMax d T φ x y)

/-- Definitional unfolding of `IsGeneralizedWeakContraction`. -/
lemma isGeneralizedWeakContraction_def {X : Type*} (s : ℝ) (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) :
    IsGeneralizedWeakContraction s d T φ ψ ϕ =
      (BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
        MapsTo ϕ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn ϕ (Ici 0) ∧
        (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          ψ (weakContractionMax d T φ x y) - ϕ (weakContractionMax d T φ x y)) :=
  rfl

/-- Unfolding characterization of `IsGeneralizedWeakContraction`. -/
@[grind =]
lemma isGeneralizedWeakContraction_iff {X : Type*} {s : ℝ} {d : X → X → ℝ} {T : X → X}
    {φ : X → ℝ} {ψ ϕ : ℝ → ℝ} :
    IsGeneralizedWeakContraction s d T φ ψ ϕ ↔
      BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
        MapsTo ϕ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn ϕ (Ici 0) ∧
        (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          ψ (weakContractionMax d T φ x y) - ϕ (weakContractionMax d T φ x y) :=
  Iff.rfl

/-- Equivalence on $[0, \infty)$ between topological `UpperSemicontinuousOn ϕ (Ici 0)` (together
with nonnegativity) and sequential extended-real $\limsup$ upper semicontinuity along nonnegative
convergent sequences. -/
theorem upperSemicontinuousOn_Ici_zero_iff_seq_limsup {ϕ : ℝ → ℝ} :
    ((∀ t ≥ 0, 0 ≤ ϕ t) ∧ UpperSemicontinuousOn ϕ (Ici 0)) ↔
      (∀ t ≥ 0, 0 ≤ ϕ t) ∧
        ∀ t ≥ 0, ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto u atTop (nhds t) →
          limsup (fun n ↦ (ϕ (u n) : EReal)) atTop ≤ (ϕ t : EReal) := by
  refine and_congr_right fun _ ↦ ⟨fun husc t ht u hu_nn hu ↦ ?_, fun hseq t ht c hc ↦ ?_⟩
  · by_contra! hgt
    obtain ⟨c, hϕt_lt, hlt_c⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
    have hc_gt : ϕ t < c := EReal.coe_lt_coe_iff.mp hϕt_lt
    have hu_within : Tendsto u atTop (𝓝[Ici 0] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall hu_nn)
    have hev : ∀ᶠ n in atTop, (ϕ (u n) : EReal) ≤ (c : EReal) :=
      (hu_within.eventually (husc t ht c hc_gt)).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le
    exact not_le_of_gt hlt_c (limsup_le_of_le (by isBoundedDefault) hev)
  · rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    by_contra! hnot
    have hstep : ∀ n : ℕ, ∃ y ∈ Ici (0 : ℝ), dist y t < 1 / ((n : ℝ) + 1) ∧ c ≤ ϕ y := fun n ↦ by
      rcases hnot (1 / ((n : ℝ) + 1)) (by positivity) with ⟨y, ⟨hy_ball, hy_mem⟩, hcy⟩
      exact ⟨y, hy_mem, Metric.mem_ball.mp hy_ball, hcy⟩
    choose u hu_nn hu_dist hu_le using hstep
    have hu_tend : Tendsto u atTop (nhds t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ (hu_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩
    have hge : (c : EReal) ≤ limsup (fun n ↦ (ϕ (u n) : EReal)) atTop :=
      le_limsup_of_frequently_le
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hu_le n)).frequently
    have hle : c ≤ ϕ t := EReal.coe_le_coe_iff.mp (hge.trans (hseq t ht u hu_nn hu_tend))
    linarith

/-- Bridge from global `BRectangularMetric.IsSeqUpperSemicontinuous dist ϕ` to nonnegativity and
`UpperSemicontinuousOn ϕ (Ici 0)`. -/
theorem upperSemicontinuousOn_Ici_zero_of_isSeqUpperSemicontinuous {ϕ : ℝ → ℝ}
    (hϕ : BRectangularMetric.IsSeqUpperSemicontinuous (dist : ℝ → ℝ → ℝ) ϕ) :
    (∀ t ≥ 0, 0 ≤ ϕ t) ∧ UpperSemicontinuousOn ϕ (Ici 0) := by
  have h := BRectangularMetric.isSeqUpperSemicontinuous_dist_iff.mp hϕ
  exact ⟨fun t _ ↦ h.1 t, h.2.upperSemicontinuousOn (Ici 0)⟩

/-- Rossafi–Kari generalized $(\psi, \varphi, \phi)$-contractive mapping on $(X, d)$ with
dilation parameter $s$: $\varphi : X \to [0, \infty)$ is sequentially lower semicontinuous,
$\psi \in \Phi$ is an altering distance function, $\phi : [0, \infty) \to [0, \infty)$ is
upper semicontinuous on $[0, \infty)$ satisfying $\phi(t) < \psi(t)$ for $t > 0$ and
$\phi(t) = 0 \iff t = 0$, and
$\psi(s^2 d(Tx, Ty) + \varphi(Tx) + \varphi(Ty)) \le \phi(M(x, y))$. -/
@[expose] def IsGeneralizedPsiPhiContraction {X : Type*} (s : ℝ) (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) : Prop :=
  BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
    (∀ t ≥ 0, 0 ≤ ϕ t) ∧ UpperSemicontinuousOn ϕ (Ici 0) ∧
    (∀ t > 0, ϕ t < ψ t) ∧ (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
    ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      ϕ (weakContractionMax d T φ x y)

/-- Definitional unfolding of `IsGeneralizedPsiPhiContraction`. -/
lemma isGeneralizedPsiPhiContraction_def {X : Type*} (s : ℝ) (d : X → X → ℝ) (T : X → X)
    (φ : X → ℝ) (ψ ϕ : ℝ → ℝ) :
    IsGeneralizedPsiPhiContraction s d T φ ψ ϕ =
      (BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
        (∀ t ≥ 0, 0 ≤ ϕ t) ∧ UpperSemicontinuousOn ϕ (Ici 0) ∧
        (∀ t > 0, ϕ t < ψ t) ∧ (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          ϕ (weakContractionMax d T φ x y)) :=
  rfl

/-- Unfolding characterization of `IsGeneralizedPsiPhiContraction`. -/
@[grind =]
lemma isGeneralizedPsiPhiContraction_iff {X : Type*} {s : ℝ} {d : X → X → ℝ} {T : X → X}
    {φ : X → ℝ} {ψ ϕ : ℝ → ℝ} :
    IsGeneralizedPsiPhiContraction s d T φ ψ ϕ ↔
      BRectangularMetric.IsSeqLowerSemicontinuous d φ ∧ IsAlteringDistanceFun ψ ∧
        (∀ t ≥ 0, 0 ≤ ϕ t) ∧ UpperSemicontinuousOn ϕ (Ici 0) ∧
        (∀ t > 0, ϕ t < ψ t) ∧ (∀ t ≥ 0, ϕ t = 0 ↔ t = 0) ∧
        ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
          ϕ (weakContractionMax d T φ x y) :=
  Iff.rfl

/-- Constructor for `IsGeneralizedPsiPhiContraction` from global
`BRectangularMetric.IsSeqUpperSemicontinuous dist ϕ`. -/
theorem IsGeneralizedPsiPhiContraction.of_isSeqUpperSemicontinuous {X : Type*} {s : ℝ}
    {d : X → X → ℝ} {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ}
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ) (hψ : IsAlteringDistanceFun ψ)
    (hϕ_usc : BRectangularMetric.IsSeqUpperSemicontinuous (dist : ℝ → ℝ → ℝ) ϕ)
    (hϕ_lt : ∀ t > 0, ϕ t < ψ t) (hϕ_zero : ∀ t ≥ 0, ϕ t = 0 ↔ t = 0)
    (hcontr : ∀ x y : X, ψ (s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y)) ≤
      ϕ (weakContractionMax d T φ x y)) :
    IsGeneralizedPsiPhiContraction s d T φ ψ ϕ :=
  let ⟨hnn, husc⟩ := upperSemicontinuousOn_Ici_zero_of_isSeqUpperSemicontinuous hϕ_usc
  ⟨hφ, hψ, hnn, husc, hϕ_lt, hϕ_zero, hcontr⟩

private lemma existsUnique_fixedPt_of_contraction_engine {X : Type*} [Nonempty X] {s : ℝ}
    {d : X → X → ℝ} (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d) {T : X → X} {φ : X → ℝ}
    (hφ : BRectangularMetric.IsSeqLowerSemicontinuous d φ)
    (hφ_fixed : ∀ u : X, T u = u → φ u = 0)
    (h_step_le : ∀ {a b : ℝ} {x y : X}, 0 ≤ a → 0 ≤ b →
      a ≤ s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y) → b = weakContractionMax d T φ x y → a ≤ b)
    (h_elim : ∀ {u v : ℕ → ℝ} {A B : ℝ}, (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ v k) →
      0 < B → B ≤ A → Tendsto u atTop (nhds A) → Tendsto v atTop (nhds B) →
      (∀ k, ∃ x y : X, u k ≤ s ^ 2 * d (T x) (T y) + φ (T x) + φ (T y) ∧
        v k = weakContractionMax d T φ x y) → False) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  have hs1 : 1 ≤ s := hd.one_le
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hle_step : ∀ u v : X,
      d (T u) (T v) + φ (T u) + φ (T v) ≤ s ^ 2 * d (T u) (T v) + φ (T u) + φ (T v) :=
    fun u v ↦ by linarith [le_mul_of_one_le_left (hd.nonneg (T u) (T v)) hs2]
  have h_orbit_steps : ∀ y₀ : X,
      Tendsto (fun n ↦ d ((T^[n]) y₀) ((T^[n + 1]) y₀) + φ ((T^[n]) y₀) + φ ((T^[n + 1]) y₀))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ d ((T^[n]) y₀) ((T^[n + 2]) y₀)) atTop (nhds 0) := by
    intro y₀
    let x : ℕ → X := fun n ↦ (T^[n]) y₀
    let b : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
    have hb_nn : ∀ n, 0 ≤ b n := fun n ↦
      add_nonneg (add_nonneg (hd.nonneg _ _) (hφ.nonneg _)) (hφ.nonneg _)
    have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k y₀).symm
    have hmax_b : ∀ n, weakContractionMax d T φ (x n) (x (n + 1)) = max (b n) (b (n + 1)) := by
      intro n; simp only [weakContractionMax_apply, hTx]
      change max (b n) (max (b n) (b (n + 1))) = max (b n) (b (n + 1))
      rw [← max_assoc, max_self]
    have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n ↦ by
      by_contra! hlt
      refine h_elim (fun _ ↦ hb_nn (n + 1)) (fun _ ↦ hb_nn (n + 1)) ((hb_nn n).trans_lt hlt)
        le_rfl tendsto_const_nhds tendsto_const_nhds fun _ ↦ ⟨x n, x (n + 1),
          by simpa only [b, hTx] using hle_step (x n) (x (n + 1)),
          by rw [hmax_b n, max_eq_right hlt.le]⟩
    obtain ⟨r, hr⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hb_anti) hb_nn
    have hr0 : r = 0 := by
      by_contra hne
      refine h_elim (fun n ↦ hb_nn (n + 1)) hb_nn
        (lt_of_le_of_ne (ge_of_tendsto' hr hb_nn) (Ne.symm hne)) le_rfl
        ((tendsto_add_atTop_iff_nat 1).mpr hr) hr fun n ↦ ⟨x n, x (n + 1),
          by simpa only [b, hTx] using hle_step (x n) (x (n + 1)),
          by rw [hmax_b n, max_eq_left (hb_anti n)]⟩
    have hb_zero : Tendsto b atTop (nhds 0) := by simpa only [hr0] using hr
    refine ⟨hb_zero, ?_⟩
    let a : ℕ → ℝ := fun n ↦ d (x n) (x (n + 2)) + φ (x n) + φ (x (n + 2))
    let c : ℕ → ℝ := fun n ↦ max (a n) (b n)
    have ha_nn : ∀ n, 0 ≤ a n := fun n ↦
      add_nonneg (add_nonneg (hd.nonneg _ _) (hφ.nonneg _)) (hφ.nonneg _)
    have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ le_max_of_le_left (ha_nn n)
    have hmax_a : ∀ n, weakContractionMax d T φ (x n) (x (n + 2)) = c n := fun n ↦ by
      simp only [weakContractionMax_apply, hTx]
      change max (a n) (max (b n) (b (n + 2))) = max (a n) (b n)
      rw [max_eq_left ((hb_anti (n + 1)).trans (hb_anti n))]
    have hc_anti : ∀ n, c (n + 1) ≤ c n := fun n ↦ max_le (h_step_le (ha_nn (n + 1)) (hc_nn n)
      (by simpa only [a, hTx] using hle_step (x n) (x (n + 2))) (hmax_a n).symm)
      ((hb_anti n).trans (le_max_right (a n) (b n)))
    obtain ⟨L, hL⟩ := antitone_nonneg_tendsto (antitone_nat_of_succ_le hc_anti) hc_nn
    have hL0 : L = 0 := by
      by_contra hne
      have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hL hc_nn) (Ne.symm hne)
      have hL_le : ∀ n, L ≤ c n := fun n ↦
        le_of_tendsto hL (eventually_atTop.mpr ⟨n, fun _ hm ↦ antitone_nat_of_succ_le hc_anti hm⟩)
      rcases eventually_atTop.mp (((tendsto_add_atTop_iff_nat 1).mpr hb_zero).eventually
        (Iio_mem_nhds hL_pos)) with ⟨N, hN⟩
      have hc_eq_a : ∀ n, c (n + N + 1) = a (n + N + 1) := fun n ↦
        max_eq_left (le_of_not_gt fun hlt ↦ absurd
          ((hN (n + N) (by omega)).trans_le ((hL_le (n + N + 1)).trans_eq (max_eq_right hlt.le)))
          (lt_irrefl _))
      have hc_shift : Tendsto (fun n ↦ c (n + N)) atTop (nhds L) :=
        (tendsto_add_atTop_iff_nat N).mpr hL
      refine h_elim (fun n ↦ hc_nn (n + N + 1)) (fun n ↦ hc_nn (n + N)) hL_pos le_rfl
        (by simpa only [Nat.add_right_comm] using (tendsto_add_atTop_iff_nat 1).mpr hc_shift)
        hc_shift fun n ↦ ⟨x (n + N), x (n + N + 2), ?_, (hmax_a (n + N)).symm⟩
      rw [hc_eq_a n]
      simpa only [a, hTx] using hle_step (x (n + N)) (x (n + N + 2))
    exact squeeze_zero (fun _ ↦ hd.nonneg _ _)
      (fun n ↦ (show d (x n) (x (n + 2)) ≤ a n by
        linarith [hφ.nonneg (x n), hφ.nonneg (x (n + 2))]).trans (le_max_left (a n) (b n)))
      (by simpa only [hL0] using hL)
  have huniq : ∀ {z u : X}, T z = z → φ z = 0 → T u = u → φ u = 0 → z = u := by
    intro z u hzT hzφ huT huφ
    by_contra hne
    have hdzu : 0 < d z u := hd.pos_of_ne hne
    refine h_elim (fun _ ↦ mul_nonneg (sq_nonneg s) hdzu.le) (fun _ ↦ hdzu.le) hdzu
      (le_mul_of_one_le_left hdzu.le hs2) tendsto_const_nhds tendsto_const_nhds fun _ ↦
      ⟨z, u, by simp [hzT, huT, hzφ, huφ],
        by simp [weakContractionMax_apply, hzT, huT, hzφ, huφ, hd.self, max_eq_left hdzu.le]⟩
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hTx : ∀ k, T (x k) = x (k + 1) := fun k ↦ (Function.iterate_succ_apply' T k x₀).symm
  by_cases hinj : Function.Injective x
  · let b : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1)) + φ (x n) + φ (x (n + 1))
    have hb_tend : Tendsto b atTop (nhds 0) := (h_orbit_steps x₀).1
    have hstep1 : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ hd.nonneg _ _)
        (fun n ↦ by linarith [hφ.nonneg (x n), hφ.nonneg (x (n + 1))]) hb_tend
    have hφ_tend : Tendsto (fun n ↦ φ (x n)) atTop (nhds 0) :=
      squeeze_zero (fun n ↦ hφ.nonneg (x n))
        (fun n ↦ by linarith [hd.nonneg (x n) (x (n + 1)), hφ.nonneg (x (n + 1))]) hb_tend
    have hcauchy : BRectangularMetric.IsCauchySeq d x := by
      by_contra hnc
      rcases hd.exists_subseq_tendsto_of_not_isCauchySeq_of_injective hinj hstep1
          (h_orbit_steps x₀).2 hnc with
        ⟨ε, m, n, L₁, _, _, L₄, hε, hm, hn, _, ht1, _, _, ht4, hL1, _, _, hL4⟩
      have hφm : Tendsto (fun k ↦ φ (x (m k))) atTop (nhds 0) := hφ_tend.comp hm.tendsto_atTop
      have hφm1 : Tendsto (fun k ↦ φ (x (m k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hm.tendsto_atTop)
      have hφn : Tendsto (fun k ↦ φ (x (n k))) atTop (nhds 0) := hφ_tend.comp hn.tendsto_atTop
      have hφn1 : Tendsto (fun k ↦ φ (x (n k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hn.tendsto_atTop)
      have hbm : Tendsto (fun k ↦ b (m k)) atTop (nhds 0) := hb_tend.comp hm.tendsto_atTop
      have hbn : Tendsto (fun k ↦ b (n k)) atTop (nhds 0) := hb_tend.comp hn.tendsto_atTop
      let u : ℕ → ℝ := fun k ↦
        s ^ 2 * d (x (m k + 1)) (x (n k + 1)) + φ (x (m k + 1)) + φ (x (n k + 1))
      let v : ℕ → ℝ := fun k ↦ weakContractionMax d T φ (x (m k)) (x (n k))
      have hL1_pos : 0 < L₁ := lt_of_lt_of_le hε hL1.1
      have hL1_le : L₁ ≤ s ^ 2 * L₄ := by
        have hmul := mul_le_mul_of_nonneg_left hL4.1 (sq_nonneg s)
        have heq : s ^ 2 * (ε / s) = s * ε := by field_simp [hd.pos.ne']
        linarith [hL1.2]
      refine h_elim (u := u) (v := v)
        (fun _ ↦ add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _))
          (hφ.nonneg _)) (hφ.nonneg _))
        (fun _ ↦ weakContractionMax_nonneg (hd.nonneg _ _) (hφ.nonneg _) (hφ.nonneg _))
        hL1_pos hL1_le
        (by simpa only [u, add_zero] using ((ht4.const_mul (s ^ 2)).add hφm1).add hφn1)
        (by simpa only [v, weakContractionMax_apply, b, hTx, add_zero, max_self,
          max_eq_left hL1_pos.le] using ((ht1.add hφm).add hφn).max (hbm.max hbn))
        fun k ↦ ⟨x (m k), x (n k), by simp only [u, hTx, le_rfl], rfl⟩
    obtain ⟨z, hz⟩ := hcomp x hcauchy
    have hφz : φ z = 0 := le_antisymm (hφ.le_of_tendsto hz hφ_tend) (hφ.nonneg z)
    have hzT : T z = z := by
      by_contra hne
      rcases hd.exists_subseq_tendsto_dist_of_isCauchySeq_of_injective (hcauchy.shift 1)
          (fun _ _ h ↦ by have := hinj h; omega) (hz.shift 1) (Ne.symm hne) with
        ⟨L, σ, hσ, htL, hL_lo, _⟩
      let u : ℕ → ℝ := fun k ↦ s ^ 2 * d (x (σ k + 1)) (T z) + φ (x (σ k + 1)) + φ (T z)
      let v : ℕ → ℝ := fun k ↦ weakContractionMax d T φ (x (σ k)) z
      let B : ℝ := d z (T z) + φ (T z)
      have hB_pos : 0 < B := add_pos_of_pos_of_nonneg (hd.pos_of_ne (Ne.symm hne)) (hφ.nonneg (T z))
      have hB_le : B ≤ s ^ 2 * L + φ (T z) := by
        have hmul := mul_le_mul_of_nonneg_left hL_lo (sq_nonneg s)
        have heq : s ^ 2 * (d z (T z) / s) = s * d z (T z) := by field_simp [hd.pos.ne']
        have hsd : d z (T z) ≤ s * d z (T z) := le_mul_of_one_le_left (hd.nonneg _ _) hs1
        linarith
      have hφσ1 : Tendsto (fun k ↦ φ (x (σ k + 1))) atTop (nhds 0) :=
        hφ_tend.comp ((tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop)
      exact h_elim (u := u) (v := v)
        (fun _ ↦ add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hd.nonneg _ _))
          (hφ.nonneg _)) (hφ.nonneg _))
        (fun _ ↦ weakContractionMax_nonneg (hd.nonneg _ _) (hφ.nonneg _) (hφ.nonneg _))
        hB_pos hB_le
        (by
          simpa only [u, add_zero] using
            ((htL.const_mul (s ^ 2)).add hφσ1).add (tendsto_const_nhds (x := φ (T z))))
        (by
          have hφσ : Tendsto (fun k ↦ φ (x (σ k))) atTop (nhds 0) := hφ_tend.comp hσ.tendsto_atTop
          have hbσ : Tendsto (fun k ↦ b (σ k)) atTop (nhds 0) := hb_tend.comp hσ.tendsto_atTop
          have h1 : Tendsto (fun k ↦ d (x (σ k)) z + φ (x (σ k)) + φ z) atTop (nhds 0) := by
            simpa only [hφz, add_zero] using
              (hz.subseq_strictMono hσ :
                BRectangularMetric.ConvergesTo d (fun k ↦ x (σ k)) z).add hφσ
          have h2 : Tendsto (fun k ↦ max (b (σ k)) B) atTop (nhds B) := by
            simpa only [max_eq_right hB_pos.le] using hbσ.max (tendsto_const_nhds (x := B))
          simpa only [v, weakContractionMax_apply, b, hTx, hφz, add_zero, B,
            max_eq_right hB_pos.le] using h1.max h2)
        fun k ↦ ⟨x (σ k), z, by simp only [u, hTx, le_rfl], rfl⟩
    exact ⟨⟨z, hzT, fun u huT ↦ (huniq hzT hφz huT (hφ_fixed u huT)).symm⟩, hφ_fixed⟩
  · rcases periodic_fixedPt_of_tendsto_orbit_sum hd.nonneg (fun _ _ h ↦ hd.eq_zero_iff.mp h)
        (fun a ↦ hφ.nonneg a) (fun y₀ ↦ (h_orbit_steps y₀).1) hinj with ⟨z, hzT, hzφ⟩
    exact ⟨⟨z, hzT, fun u huT ↦ (huniq hzT hzφ huT (hφ_fixed u huT)).symm⟩, hφ_fixed⟩

/-- **Rossafi–Kari fixed-point theorem for generalized weak contractions**: on a nonempty
complete rectangular $b$-metric space $(X, d)$ with coefficient $s \ge 1$, every generalized
weakly contractive mapping $T$ has a unique fixed point $z \in X$, and every fixed point
satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_isGeneralizedWeakContraction {X : Type*} [Nonempty X] {s : ℝ}
    {d : X → X → ℝ} {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hT : IsGeneralizedWeakContraction s d T φ ψ ϕ) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  rcases hT with ⟨hφ, hψ, hϕ_maps, hϕ_lsc, hϕ_zero, hcontr⟩
  refine existsUnique_fixedPt_of_contraction_engine hd hcomp hφ (fun u huT ↦ by
      have h2nn : 0 ≤ 2 * φ u := by linarith [hφ.nonneg u]
      have hineq := hcontr u u
      simp only [huT, hd.self, mul_zero, zero_add, weakContractionMax_apply, max_self] at hineq
      rw [show φ u + φ u = 2 * φ u by ring] at hineq
      linarith [(hϕ_zero (2 * φ u) h2nn).mp (le_antisymm (by linarith) (hϕ_maps h2nn))])
    (fun {a b x y} ha hb hau hbv ↦ by
      by_contra! hlt
      have hineq := (hψ.monotoneOn ha (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s)
        (hd.nonneg _ _)) (hφ.nonneg _)) (hφ.nonneg _)) hau).trans (hcontr x y)
      rw [← hbv] at hineq
      have hψb : ψ b ≤ ψ a := hψ.monotoneOn hb ha hlt.le
      have hϕ0 : ϕ b = 0 := le_antisymm (by linarith) (hϕ_maps hb)
      have hb0 : b = 0 := (hϕ_zero b hb).mp hϕ0
      have ha0 : a = 0 := (hψ.map_eq_zero_iff ha).mp (le_antisymm
        (by rw [hb0, hψ.map_zero] at hineq; rw [hb0] at hϕ0; linarith) (hψ.map_nonneg ha))
      linarith)
    (fun {u v A B} hu_nn hv_nn hB_pos hBA hu_tend hv_tend hxy ↦ by
      have hA_nn : 0 ≤ A := hB_pos.le.trans hBA
      have hψu : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ A)) :=
        (hψ.continuousOn A hA_nn).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall hu_nn))
      have hψv : Tendsto (fun k ↦ ψ (v k)) atTop (nhds (ψ B)) :=
        (hψ.continuousOn B hB_pos.le).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
            (Eventually.of_forall hv_nn))
      have hle_diff : ∀ k, ϕ (v k) ≤ ψ (v k) - ψ (u k) := fun k ↦ by
        rcases hxy k with ⟨x, y, hux, hvy⟩
        have hineq := (hψ.monotoneOn (hu_nn k) (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s)
          (hd.nonneg _ _)) (hφ.nonneg _)) (hφ.nonneg _)) hux).trans (hcontr x y)
        rw [← hvy] at hineq; linarith
      have hψBA : ψ B ≤ ψ A := hψ.monotoneOn hB_pos.le hA_nn hBA
      have hdiff0 : Tendsto (fun k ↦ ψ (v k) - ψ (u k) - (ψ B - ψ A)) atTop (nhds 0) := by
        simpa only [sub_self] using (hψv.sub hψu).sub (tendsto_const_nhds (x := ψ B - ψ A))
      have hϕB := le_zero_of_lowerSemicontinuousOn_of_tendsto hϕ_lsc hv_nn hB_pos.le hv_tend
        hdiff0 fun k ↦ by linarith [hle_diff k]
      exact hB_pos.ne' ((hϕ_zero B hB_pos.le).mp (le_antisymm hϕB (hϕ_maps hB_pos.le))))

/-- **Rossafi–Kari fixed-point theorem for generalized $(\psi, \varphi, \phi)$-contractions**:
on a nonempty complete rectangular $b$-metric space $(X, d)$ with coefficient $s \ge 1$, every
generalized $(\psi, \varphi, \phi)$-contractive mapping $T$ has a unique fixed point $z \in X$,
and every fixed point satisfies $\varphi(z) = 0$. -/
theorem existsUnique_fixedPt_of_isGeneralizedPsiPhiContraction {X : Type*} [Nonempty X] {s : ℝ}
    {d : X → X → ℝ} {T : X → X} {φ : X → ℝ} {ψ ϕ : ℝ → ℝ}
    (hd : BRectangularMetric.IsRectangularBMetric s d)
    (hcomp : BRectangularMetric.IsComplete d)
    (hT : IsGeneralizedPsiPhiContraction s d T φ ψ ϕ) :
    (∃! z : X, T z = z) ∧ ∀ z : X, T z = z → φ z = 0 := by
  rcases hT with ⟨hφ, hψ, _, hϕ_usc, hϕ_lt, hϕ_zero, hcontr⟩
  refine existsUnique_fixedPt_of_contraction_engine hd hcomp hφ (fun u huT ↦ by
      by_contra! hne
      have hpos : 0 < φ u := lt_of_le_of_ne (hφ.nonneg u) (Ne.symm hne)
      have hineq := hcontr u u
      simp only [huT, hd.self, mul_zero, zero_add, weakContractionMax_apply, max_self] at hineq
      linarith [hϕ_lt (φ u + φ u) (by linarith)])
    (fun {a b x y} ha hb hau hbv ↦ by
      by_contra! hlt
      have hineq := (hψ.monotoneOn ha (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s)
        (hd.nonneg _ _)) (hφ.nonneg _)) (hφ.nonneg _)) hau).trans (hcontr x y)
      rw [← hbv] at hineq
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [(hϕ_zero 0 le_rfl).mpr rfl] at hineq
        exact not_lt_of_ge hineq (hψ.map_pos (hb.trans_lt hlt))
      · have hψb : ψ b ≤ ψ a := hψ.monotoneOn hb ha hlt.le; linarith [hϕ_lt b hb_pos])
    (fun {u v A B} hu_nn hv_nn hB_pos hBA hu_tend hv_tend hxy ↦ by
      have hA_nn : 0 ≤ A := hB_pos.le.trans hBA
      have hψu : Tendsto (fun k ↦ ψ (u k)) atTop (nhds (ψ A)) :=
        (hψ.continuousOn A hA_nn).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall hu_nn))
      have hle_ϕ : ∀ k, ψ (u k) ≤ ϕ (v k) := fun k ↦ by
        rcases hxy k with ⟨x, y, hux, hvy⟩
        have hineq := (hψ.monotoneOn (hu_nn k) (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s)
          (hd.nonneg _ _)) (hφ.nonneg _)) (hφ.nonneg _)) hux).trans (hcontr x y)
        rwa [← hvy] at hineq
      have hψA_le_ϕB := le_of_upperSemicontinuousOn_of_tendsto
        hϕ_usc hv_nn hB_pos.le hv_tend hψu hle_ϕ
      have hψB_le_ψA : ψ B ≤ ψ A := hψ.monotoneOn hB_pos.le hA_nn hBA
      linarith [hϕ_lt B hB_pos])

end RossafiKariTheorems

end Papers.arxiv_2305_11925
