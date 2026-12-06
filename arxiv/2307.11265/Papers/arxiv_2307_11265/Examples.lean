module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed point results for four weakly commuting maps in $G$-metric spaces",
   arXiv:2307.11265v1, https://arxiv.org/abs/2307.11265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.GMetricSpace.MustafaSimsConvergence
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric

import Mathlib.Tactic

/-!
# Foundations, Constructions, and Examples of $G$-Metric Spaces

This module formalizes Section 1 of Talat Nazir and
Sergei Silvestrov, *"Unique common fixed point results for four weakly commuting maps in
$G$-metric spaces"* (`arXiv:2307.11265v1`), together with the shared Jungck-iteration construction
used in Section 2:

1. **Definition 1 (`main.tex:142-157`)**: `IsPaperGMetric` and its equivalence
   `isPaperGMetric_iff_isMustafaSimsGMetric` with `GMetric.IsMustafaSimsGMetric`.
2. **Examples 1–3 (`main.tex:158-193`)**: the sum and maximum $G$-metrics `metricSumGMetric` and
   `metricMaxGMetric` induced by a metric space, the discrete $G$-metric `discreteGMetric`, and
   `nnrealMaxGMetric` on $\mathbb{R}_{\ge 0}$, with completeness proofs for `discreteGMetric`.
3. **Proposition 1 (`(E1)`–`(E4)`, `main.tex:195-212`)**: `scaleGMetric`, `minConstGMetric`,
   `quotientOneAddGMetric`, and `partitionGMetric`, each proved to be a Mustafa–Sims $G$-metric.
4. **Propositions 2, 3, and 4, and Examples 4 and 5 (`main.tex:216-367`)**: three-point
   inequalities (with the repaired pivot forms of `(ii)` and `(vi)`), the four-way convergence
   equivalence, the induced metric $d_G$ and two-sided bounds, the concrete three-point asymmetric
   $G$-metric `finThreeAsymGMetric`, the symmetric scaled $G$-metric `scaledMetricGMetric`
   (correcting the inconsistent formula at `main.tex:325-337`), and commuting / weakly commuting
   maps.
5. **Jungck alternating iteration (`main.tex:416-478`, `main.tex:730-784`)**: `jungckSeq`,
   `jungckImageSeq`, and the geometric $G$-Cauchy criterion `isMustafaSimsCauchySeq_of_pair_geom`.

## Main declarations

- `Papers.arxiv_2307_11265.IsPaperGMetric`,
  `Papers.arxiv_2307_11265.isPaperGMetric_iff_isMustafaSimsGMetric`.
- `Papers.arxiv_2307_11265.metricSumGMetric`, `Papers.arxiv_2307_11265.metricMaxGMetric`,
  `Papers.arxiv_2307_11265.discreteGMetric`, `Papers.arxiv_2307_11265.nnrealMaxGMetric`.
- `Papers.arxiv_2307_11265.scaleGMetric`, `Papers.arxiv_2307_11265.minConstGMetric`,
  `Papers.arxiv_2307_11265.quotientOneAddGMetric`, `Papers.arxiv_2307_11265.partitionGMetric`.
- `Papers.arxiv_2307_11265.finThreeAsymGMetric`,
  `Papers.arxiv_2307_11265.scaledMetricGMetric`.
- `Papers.arxiv_2307_11265.jungckSeq`, `Papers.arxiv_2307_11265.jungckImageSeq`,
  `Papers.arxiv_2307_11265.isMustafaSimsCauchySeq_of_pair_geom`.

## Source correspondence

- `main.tex`:
  - Definition 1 (`main.tex:142-157`): `IsPaperGMetric`,
    `isPaperGMetric_iff_isMustafaSimsGMetric`.
  - Example 1 (`main.tex:158-169`): `metricSumGMetric`, `metricMaxGMetric`,
    `isMustafaSimsGMetric_metricSumGMetric`, `isMustafaSimsGMetric_metricMaxGMetric`.
  - Example 2 (`main.tex:170-179`): `discreteGMetric`, `isMustafaSimsGMetric_discreteGMetric`,
    `isMustafaSimsComplete_discreteGMetric`.
  - Example 3 (`main.tex:181-193`): `nnrealMaxGMetric`, `isMustafaSimsGMetric_nnrealMaxGMetric`.
  - Proposition 1 (`main.tex:195-212`): `scaleGMetric`, `minConstGMetric`,
    `quotientOneAddGMetric`, `partitionGMetric`.
  - Proposition 2 (`main.tex:216-231`): `proposition_gProp1`.
  - Proposition 3 (`main.tex:251-260`), Definition 4 (`main.tex:262-265`), and Proposition 4
    (`main.tex:267-286`): `proposition_1_3`, `IsSymmetricGMetric`, `proposition_1_5`.
  - Examples 4–5 (`main.tex:289-337`): `finThreeAsymGMetric`, `scaledMetricGMetric`.
  - Definitions 5–7 (`main.tex:339-367`): `Function.Commute`, `Function.MetricWeaklyCommuting`,
    `GMetric.WeaklyCommuting`.

## Formalization notes

- In Proposition 2(ii) (`main.tex:221`), the paper writes
  $G(r, y, s) \le G(r, r, y) + G(y, s, y)$, which fails for asymmetric $G$-metrics; the true
  inequality is $G(r, y, s) \le G(r, y, y) + G(y, s, y)$ (`proposition_gProp1`).
- In Proposition 2(vi) (`main.tex:225`), the paper writes
  $G(r, u, s) \le G(r, y, y) + G(y, u, y) + G(x, x, s)$ with an unquantified $x$; the intended
  statement has $G(y, y, s)$ (`proposition_gProp1`).
- In Example 4 (`main.tex:322`), the paper cites $G(a, a, c) \ne G(a, c, c)$
  (both equal $3$ in the table), whereas $G(a, a, b) = 2 \ne 1 = G(a, b, b)$ witnesses asymmetry
  (`not_symm_finThreeAsymGMetric`).
- In Example 5 (`main.tex:325-337`), setting $G(x, x, y) = \kappa d(x, y)$ and
  $G(x, y, y) = 2\kappa d(x, y)$ for all $x, y$ violates $S_3$ symmetry $G(x, y, y) = G(y, y, x)$
  (as swapping $x$ and $y$ in the first formula gives $G(y, y, x) = \kappa d(x, y)$) whenever
  $\kappa > 0$ and $d(x, y) > 0$ (`scaledMetricGMetric` gives the consistent symmetric scaling).
-/

public section

namespace Papers.arxiv_2307_11265

open Filter Set PaperLib PaperLib.GMetric
open scoped Topology

/-! ### Definition 1 and Equivalence with `GMetric.IsMustafaSimsGMetric` -/

section DefinitionOneOne

variable {X : Type*}

/-- Literal formulation of Definition 1 (`main.tex:142-157`): `G : X → X → X → ℝ` is
nonnegative and satisfies `(G1)`–`(G5)`. -/
@[expose] def IsPaperGMetric (G : X → X → X → ℝ) : Prop :=
  (∀ x y z, 0 ≤ G x y z) ∧
  (∀ x y z, x = y ∧ y = z → G x y z = 0) ∧
  (∀ x y z, x ≠ y → 0 < G x y z) ∧
  (∀ x y z, y ≠ z → G x x y ≤ G x y z) ∧
  (∀ x y z, G x y z = G x z y ∧ G x y z = G y x z) ∧
  (∀ x y z a, G x y z ≤ G x a a + G a y z)

/-- Definitional unfolding of `IsPaperGMetric`. -/
lemma isPaperGMetric_def (G : X → X → X → ℝ) :
    IsPaperGMetric G =
      ((∀ x y z, 0 ≤ G x y z) ∧
      (∀ x y z, x = y ∧ y = z → G x y z = 0) ∧
      (∀ x y z, x ≠ y → 0 < G x y z) ∧
      (∀ x y z, y ≠ z → G x x y ≤ G x y z) ∧
      (∀ x y z, G x y z = G x z y ∧ G x y z = G y x z) ∧
      (∀ x y z a, G x y z ≤ G x a a + G a y z)) := rfl

/-- Unfolding characterization of `IsPaperGMetric`. -/
@[grind =]
lemma isPaperGMetric_iff {G : X → X → X → ℝ} :
    IsPaperGMetric G ↔
      (∀ x y z, 0 ≤ G x y z) ∧
      (∀ x y z, x = y ∧ y = z → G x y z = 0) ∧
      (∀ x y z, x ≠ y → 0 < G x y z) ∧
      (∀ x y z, y ≠ z → G x x y ≤ G x y z) ∧
      (∀ x y z, G x y z = G x z y ∧ G x y z = G y x z) ∧
      (∀ x y z a, G x y z ≤ G x a a + G a y z) := Iff.rfl

/-- Definition 1 (`IsPaperGMetric`) is logically equivalent to the canonical
`GMetric.IsMustafaSimsGMetric`. -/
theorem isPaperGMetric_iff_isMustafaSimsGMetric {G : X → X → X → ℝ} :
    IsPaperGMetric G ↔ IsMustafaSimsGMetric G := by
  rw [isPaperGMetric_iff, isMustafaSimsGMetric_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, fun x ↦ h2 x x x ⟨rfl, rfl⟩, fun x y hxy ↦ ?_,
      fun x y z hzy ↦ h4 x y z (Ne.symm hzy), h5, h6⟩
    rw [(h5 x x y).1, (h5 x y x).2]
    exact h3 y x x (Ne.symm hxy)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, fun x y z hxy ↦ ?_, fun x y z hyz ↦ h4 x y z (Ne.symm hyz), h5, h6⟩
    · rintro x y z ⟨rfl, rfl⟩
      exact h2 x
    · by_cases hzy : z = y
      · subst hzy
        rw [(h5 x z z).2, (h5 z x z).1]
        exact h3 z x (Ne.symm hxy)
      · exact lt_of_lt_of_le (h3 x y hxy) (h4 x y z hzy)

end DefinitionOneOne

/-! ### Examples 1, 2, and 3 (`main.tex:158-193`) -/

section BasicExamples

/-- Example 1 (`main.tex:158-169`, first $G$-metric):
$G_1(x, y, z) = d(x, y) + d(y, z) + d(z, x)$. -/
@[expose] def metricSumGMetric {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  dist x y + dist y z + dist z x

/-- Definitional unfolding of `metricSumGMetric`. -/
lemma metricSumGMetric_def {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    metricSumGMetric x y z = dist x y + dist y z + dist z x := rfl

/-- Evaluation of `metricSumGMetric`. -/
@[simp, grind =]
lemma metricSumGMetric_apply {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    metricSumGMetric x y z = dist x y + dist y z + dist z x := rfl

/-- On any metric space, `metricSumGMetric` is a Mustafa–Sims $G$-metric (Example 1,
`main.tex:158-169`). -/
theorem isMustafaSimsGMetric_metricSumGMetric {X : Type*} [MetricSpace X] :
    IsMustafaSimsGMetric (metricSumGMetric (X := X)) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ ?_, fun x ↦ by simp, fun x y hxy ↦ ?_,
    fun x y z _ ↦ ?_, fun x y z ↦ ⟨?_, ?_⟩, fun x y z a ↦ ?_⟩
  · have h1 : 0 ≤ dist x y := dist_nonneg
    have h2 : 0 ≤ dist y z := dist_nonneg
    have h3 : 0 ≤ dist z x := dist_nonneg
    simp only [metricSumGMetric_apply]
    linarith
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    simp only [metricSumGMetric_apply, dist_self, zero_add]
    linarith [dist_comm y x]
  · simp only [metricSumGMetric_apply, dist_self, zero_add]
    have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have h2 : dist y x = dist x y := dist_comm y x
    have h3 : dist y z = dist z y := dist_comm y z
    have h4 : dist z x = dist x z := dist_comm z x
    linarith
  · simp only [metricSumGMetric_apply]
    rw [dist_comm y z, dist_comm z x, dist_comm y x]
    ring
  · simp only [metricSumGMetric_apply]
    rw [dist_comm x y, dist_comm y z, dist_comm z x]
    ring
  · simp only [metricSumGMetric_apply, dist_self, add_zero]
    have h1 : dist x y ≤ dist x a + dist a y := dist_triangle x a y
    have h2 : dist z x ≤ dist z a + dist a x := dist_triangle z a x
    have h3 : dist a x = dist x a := dist_comm a x
    have h4 : dist z a = dist a z := dist_comm z a
    linarith

/-- Example 1 (`main.tex:158-169`, second $G$-metric):
$G_2(x, y, z) = \max \{d(x, y), d(y, z), d(z, x)\}$. -/
@[expose] def metricMaxGMetric {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  max (dist x y) (max (dist y z) (dist z x))

/-- Definitional unfolding of `metricMaxGMetric`. -/
lemma metricMaxGMetric_def {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    metricMaxGMetric x y z = max (dist x y) (max (dist y z) (dist z x)) := rfl

/-- Evaluation of `metricMaxGMetric`. -/
@[simp, grind =]
lemma metricMaxGMetric_apply {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    metricMaxGMetric x y z = max (dist x y) (max (dist y z) (dist z x)) := rfl

/-- On any metric space, `metricMaxGMetric` is a Mustafa–Sims $G$-metric (Example 1,
`main.tex:158-169`). -/
theorem isMustafaSimsGMetric_metricMaxGMetric {X : Type*} [MetricSpace X] :
    IsMustafaSimsGMetric (metricMaxGMetric (X := X)) := by
  have heq : (metricMaxGMetric (X := X)) = fun x y z ↦ supDist 2 ![x, y, z] := by
    ext x y z
    rw [supDist_two_eq, metricMaxGMetric_apply, dist_comm z x, max_comm (dist y z) (dist x z)]
  rw [heq]
  exact (isGMetric_supDist (X := X) (by decide : 1 ≤ 2)).isMustafaSimsGMetric

/-- Example 2 (`main.tex:170-179`): discrete $G$-metric on any type `X`. -/
@[expose] noncomputable def discreteGMetric (X : Type*) (x y z : X) : ℝ :=
  @ite _ (x = y ∧ y = z) (Classical.propDecidable _) 0 1

/-- Definitional unfolding of `discreteGMetric`. -/
lemma discreteGMetric_def (X : Type*) (x y z : X) :
    discreteGMetric X x y z = @ite _ (x = y ∧ y = z) (Classical.propDecidable _) 0 1 := rfl

private lemma discreteGMetric_eq_zero {X : Type*} {x y z : X} (h : x = y ∧ y = z) :
    discreteGMetric X x y z = 0 := by
  dsimp only [discreteGMetric]
  simp only [h, and_self, ite_true]

private lemma discreteGMetric_eq_one {X : Type*} {x y z : X} (h : ¬ (x = y ∧ y = z)) :
    discreteGMetric X x y z = 1 := by
  dsimp only [discreteGMetric]
  simp only [h, ite_false]

/-- `discreteGMetric X` is a Mustafa–Sims $G$-metric on any type `X` (Example 2,
`main.tex:170-179`). -/
theorem isMustafaSimsGMetric_discreteGMetric (X : Type*) :
    IsMustafaSimsGMetric (discreteGMetric X) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ ?_, fun x ↦ discreteGMetric_eq_zero ⟨rfl, rfl⟩,
    fun x y hxy ↦ ?_, fun x y z hzy ↦ ?_, fun x y z ↦ ⟨?_, ?_⟩, fun x y z a ↦ ?_⟩
  · by_cases h : x = y ∧ y = z
    · rw [discreteGMetric_eq_zero h]
    · rw [discreteGMetric_eq_one h]; exact zero_le_one
  · rw [discreteGMetric_eq_one (fun h ↦ hxy h.2)]
    exact zero_lt_one
  · rw [discreteGMetric_eq_one (fun h ↦ hzy h.2.symm)]
    by_cases h1 : x = x ∧ x = y
    · rw [discreteGMetric_eq_zero h1]; exact zero_le_one
    · rw [discreteGMetric_eq_one h1]
  · by_cases h : x = y ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      rw [discreteGMetric_eq_zero ⟨rfl, rfl⟩]
    · have h' : ¬ (x = z ∧ z = y) := fun ⟨h1, h2⟩ ↦ h ⟨h1.trans h2, h2.symm⟩
      rw [discreteGMetric_eq_one h, discreteGMetric_eq_one h']
  · by_cases h : x = y ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      rw [discreteGMetric_eq_zero ⟨rfl, rfl⟩]
    · have h'' : ¬ (y = x ∧ x = z) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h1.trans h2⟩
      rw [discreteGMetric_eq_one h, discreteGMetric_eq_one h'']
  · by_cases h : x = y ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      rw [discreteGMetric_eq_zero ⟨rfl, rfl⟩]
      by_cases hxa : x = a
      · subst hxa; rw [discreteGMetric_eq_zero ⟨rfl, rfl⟩]; norm_num
      · rw [discreteGMetric_eq_one (fun h0 ↦ hxa h0.1),
          discreteGMetric_eq_one (fun h0 ↦ hxa h0.1.symm)]
        norm_num
    · rw [discreteGMetric_eq_one h]
      by_cases hxa : x = a
      · subst hxa
        rw [discreteGMetric_eq_zero ⟨rfl, rfl⟩, discreteGMetric_eq_one h, zero_add]
      · rw [discreteGMetric_eq_one (fun h0 ↦ hxa h0.1)]
        by_cases hayz : a = y ∧ y = z
        · rw [discreteGMetric_eq_zero hayz, add_zero]
        · rw [discreteGMetric_eq_one hayz]; norm_num

/-- `discreteGMetric X` is $G$-complete on any type `X`. -/
theorem isMustafaSimsComplete_discreteGMetric (X : Type*) :
    IsMustafaSimsComplete (discreteGMetric X) := by
  intro xseq hcauchy
  rcases hcauchy 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨xseq N, fun ε hε ↦ ⟨N, fun m n hm hn ↦ ?_⟩⟩
  have h1 := hN N m n le_rfl hm hn
  by_cases heq : xseq N = xseq m ∧ xseq m = xseq n
  · rw [discreteGMetric_eq_zero heq]; exact hε
  · rw [discreteGMetric_eq_one heq] at h1; linarith

/-- Example 3 (`main.tex:181-193`): $G$-metric on $\mathbb{R}_{\ge 0}$ (`NNReal`) given by
$G(x, y, z) = 0$ if $x = y = z$ and $\max \{x, y, z\}$ otherwise. -/
@[expose] noncomputable def nnrealMaxGMetric (x y z : NNReal) : ℝ :=
  @ite _ (x = y ∧ y = z) (Classical.propDecidable _) 0 ((max x (max y z) : NNReal) : ℝ)

/-- Definitional unfolding of `nnrealMaxGMetric`. -/
lemma nnrealMaxGMetric_def (x y z : NNReal) :
    nnrealMaxGMetric x y z =
      @ite _ (x = y ∧ y = z) (Classical.propDecidable _) 0 ((max x (max y z) : NNReal) : ℝ) := rfl

private lemma nnrealMaxGMetric_eq_zero {x y z : NNReal} (h : x = y ∧ y = z) :
    nnrealMaxGMetric x y z = 0 := by
  dsimp only [nnrealMaxGMetric]
  simp only [h, and_self, ite_true]

private lemma nnrealMaxGMetric_eq_max {x y z : NNReal} (h : ¬ (x = y ∧ y = z)) :
    nnrealMaxGMetric x y z = ((max x (max y z) : NNReal) : ℝ) := by
  dsimp only [nnrealMaxGMetric]
  simp only [h, ite_false]

/-- `nnrealMaxGMetric` is a Mustafa–Sims $G$-metric on $\mathbb{R}_{\ge 0}$ (Example 3,
`main.tex:181-193`). -/
theorem isMustafaSimsGMetric_nnrealMaxGMetric :
    IsMustafaSimsGMetric nnrealMaxGMetric := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ ?_, fun x ↦ nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩,
    fun x y hxy ↦ ?_, fun x y z hzy ↦ ?_, fun x y z ↦ ⟨?_, ?_⟩, fun x y z a ↦ ?_⟩
  · by_cases h : x = y ∧ y = z
    · rw [nnrealMaxGMetric_eq_zero h]
    · rw [nnrealMaxGMetric_eq_max h]; exact NNReal.coe_nonneg _
  · rw [nnrealMaxGMetric_eq_max (fun h ↦ hxy h.2)]
    have hpos : (0 : NNReal) < max x (max x y) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hxy.symm)
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hx0) (le_max_left _ _)
    exact_mod_cast hpos
  · rw [nnrealMaxGMetric_eq_max (fun h ↦ hzy h.2.symm)]
    by_cases h1 : x = x ∧ x = y
    · rw [nnrealMaxGMetric_eq_zero h1]; exact NNReal.coe_nonneg _
    · rw [nnrealMaxGMetric_eq_max h1]
      have hle : max x (max x y) ≤ max x (max y z) := by
        apply max_le (le_max_left _ _)
        apply max_le (le_max_left _ _)
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact_mod_cast hle
  · by_cases h : x = y ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      rw [nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩]
    · have h' : ¬ (x = z ∧ z = y) := fun ⟨h1, h2⟩ ↦ h ⟨h1.trans h2, h2.symm⟩
      rw [nnrealMaxGMetric_eq_max h, nnrealMaxGMetric_eq_max h', max_comm y z]
  · by_cases h : x = y ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      rw [nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩]
    · have h'' : ¬ (y = x ∧ x = z) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h1.trans h2⟩
      rw [nnrealMaxGMetric_eq_max h, nnrealMaxGMetric_eq_max h'', max_left_comm]
  · by_cases h : x = y ∧ y = z
    · rcases h with ⟨rfl, rfl⟩
      rw [nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩]
      by_cases hxa : x = a
      · subst hxa; rw [nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩]; norm_num
      · rw [nnrealMaxGMetric_eq_max (fun h0 ↦ hxa h0.1),
          nnrealMaxGMetric_eq_max (fun h0 ↦ hxa h0.1.symm)]
        positivity
    · rw [nnrealMaxGMetric_eq_max h]
      by_cases hxa : x = a
      · subst hxa
        rw [nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩, nnrealMaxGMetric_eq_max h, zero_add]
      · rw [nnrealMaxGMetric_eq_max (fun h0 ↦ hxa h0.1)]
        by_cases hayz : a = y ∧ y = z
        · rcases hayz with ⟨rfl, rfl⟩
          rw [nnrealMaxGMetric_eq_zero ⟨rfl, rfl⟩, add_zero]
        · rw [nnrealMaxGMetric_eq_max hayz]
          have h1' : (x : ℝ) ≤ ((max x (max a a) : NNReal) : ℝ) := by
            exact_mod_cast le_max_left x (max a a)
          have h2' : ((max y z : NNReal) : ℝ) ≤ ((max a (max y z) : NNReal) : ℝ) := by
            exact_mod_cast le_max_right a (max y z)
          have h3' : ((max x (max y z) : NNReal) : ℝ) = max (x : ℝ) ((max y z : NNReal) : ℝ) := by
            exact_mod_cast rfl
          rw [h3']
          exact max_le (by linarith [NNReal.coe_nonneg (max a (max y z))])
            (by linarith [NNReal.coe_nonneg (max x (max a a))])

end BasicExamples

/-! ### Transformations `(E1)`–`(E4)` (`main.tex:195-212`) -/

section Transformations

variable {X : Type*}

/-- Transformation `(E1)`: $G_1(r, u, s) = \kappa G(r, u, s)$ for $\kappa > 0$. -/
@[expose] def scaleGMetric (κ : ℝ) (G : X → X → X → ℝ) (r u s : X) : ℝ :=
  κ * G r u s

/-- Definitional unfolding of `scaleGMetric`. -/
lemma scaleGMetric_def (κ : ℝ) (G : X → X → X → ℝ) (r u s : X) :
    scaleGMetric κ G r u s = κ * G r u s := rfl

/-- Evaluation of `scaleGMetric`. -/
@[simp, grind =]
lemma scaleGMetric_apply (κ : ℝ) (G : X → X → X → ℝ) (r u s : X) :
    scaleGMetric κ G r u s = κ * G r u s := rfl

/-- `(E1)`: scaling a Mustafa–Sims $G$-metric by $\kappa > 0$ yields a $G$-metric. -/
theorem isMustafaSimsGMetric_scaleGMetric {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {κ : ℝ} (hκ : 0 < κ) : IsMustafaSimsGMetric (scaleGMetric κ G) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ mul_nonneg hκ.le (hG.nonneg x y z), fun x ↦ by simp [hG.self x],
    fun x y hxy ↦ mul_pos hκ (hG.pos_of_ne hxy),
    fun x y z hzy ↦ mul_le_mul_of_nonneg_left (hG.le_of_ne hzy) hκ.le,
    fun x y z ↦ ⟨by simp [hG.symm_xzy x y z], by simp [hG.symm_yxz x y z]⟩,
    fun x y z a ↦ ?_⟩
  simp only [scaleGMetric_apply]
  calc
    κ * G x y z ≤ κ * (G x a a + G a y z) :=
      mul_le_mul_of_nonneg_left (hG.rect_ineq x y z a) hκ.le
    _ = κ * G x a a + κ * G a y z := mul_add _ _ _

/-- Transformation `(E2)`: $G_1(r, u, s) = \min \{\kappa, G(r, u, s)\}$ for $\kappa > 0$. -/
@[expose] def minConstGMetric (κ : ℝ) (G : X → X → X → ℝ) (r u s : X) : ℝ :=
  min κ (G r u s)

/-- Definitional unfolding of `minConstGMetric`. -/
lemma minConstGMetric_def (κ : ℝ) (G : X → X → X → ℝ) (r u s : X) :
    minConstGMetric κ G r u s = min κ (G r u s) := rfl

/-- Evaluation of `minConstGMetric`. -/
@[simp, grind =]
lemma minConstGMetric_apply (κ : ℝ) (G : X → X → X → ℝ) (r u s : X) :
    minConstGMetric κ G r u s = min κ (G r u s) := rfl

/-- `(E2)`: truncating a Mustafa–Sims $G$-metric by $\kappa > 0$ yields a $G$-metric. -/
theorem isMustafaSimsGMetric_minConstGMetric {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {κ : ℝ} (hκ : 0 < κ) : IsMustafaSimsGMetric (minConstGMetric κ G) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ le_min hκ.le (hG.nonneg x y z),
    fun x ↦ by simp [hG.self x, hκ.le],
    fun x y hxy ↦ lt_min hκ (hG.pos_of_ne hxy),
    fun x y z hzy ↦ min_le_min_left κ (hG.le_of_ne hzy),
    fun x y z ↦ ⟨by simp [hG.symm_xzy x y z], by simp [hG.symm_yxz x y z]⟩,
    fun x y z a ↦ ?_⟩
  simp only [minConstGMetric_apply]
  by_cases h1 : κ ≤ G x a a
  · exact le_trans (min_le_left _ _)
      (le_add_of_le_of_nonneg (le_min le_rfl h1) (le_min hκ.le (hG.nonneg a y z)))
  · by_cases h2 : κ ≤ G a y z
    · exact le_trans (min_le_left _ _)
        (le_add_of_nonneg_of_le (le_min hκ.le (hG.nonneg x a a)) (le_min le_rfl h2))
    · push Not at h1 h2
      rw [min_eq_right h1.le, min_eq_right h2.le]
      exact le_trans (min_le_right _ _) (hG.rect_ineq x y z a)

/-- Transformation `(E3)`: $G_2(r, u, s) = \frac{G(r, u, s)}{1 + G(r, u, s)}$. -/
@[expose] noncomputable def quotientOneAddGMetric (G : X → X → X → ℝ) (r u s : X) : ℝ :=
  G r u s / (1 + G r u s)

/-- Definitional unfolding of `quotientOneAddGMetric`. -/
lemma quotientOneAddGMetric_def (G : X → X → X → ℝ) (r u s : X) :
    quotientOneAddGMetric G r u s = G r u s / (1 + G r u s) := rfl

/-- Evaluation of `quotientOneAddGMetric`. -/
@[simp, grind =]
lemma quotientOneAddGMetric_apply (G : X → X → X → ℝ) (r u s : X) :
    quotientOneAddGMetric G r u s = G r u s / (1 + G r u s) := rfl

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

private lemma div_one_add_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  have h1 : 0 < 1 + (a + b) := by linarith
  have h2 : 0 < 1 + a := by linarith
  have h3 : 0 < 1 + b := by linarith
  rw [div_le_iff₀ h1]
  have hsum :
      (a / (1 + a) + b / (1 + b)) * (1 + (a + b)) =
        a + b + a * b * (2 + a + b) / ((1 + a) * (1 + b)) := by
    field_simp
    ring
  rw [hsum]
  have hnonneg : 0 ≤ a * b * (2 + a + b) / ((1 + a) * (1 + b)) := by positivity
  linarith

/-- `(E3)`: $G / (1 + G)$ is a Mustafa–Sims $G$-metric whenever $G$ is. -/
theorem isMustafaSimsGMetric_quotientOneAddGMetric {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) : IsMustafaSimsGMetric (quotientOneAddGMetric G) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ div_nonneg (hG.nonneg x y z) (by linarith [hG.nonneg x y z]),
    fun x ↦ by simp [hG.self x],
    fun x y hxy ↦ div_pos (hG.pos_of_ne hxy) (by linarith [hG.nonneg x x y]),
    fun x y z hzy ↦ div_one_add_mono (hG.nonneg x x y) (hG.le_of_ne hzy),
    fun x y z ↦ ⟨by simp [hG.symm_xzy x y z], by simp [hG.symm_yxz x y z]⟩,
    fun x y z a ↦ ?_⟩
  simp only [quotientOneAddGMetric_apply]
  have h1 := div_one_add_mono (hG.nonneg x y z) (hG.rect_ineq x y z a)
  have h2 := div_one_add_subadd (hG.nonneg x a a) (hG.nonneg a y z)
  exact h1.trans h2

/-- Transformation `(E4)`: given a partition $X = \bigsqcup_{i \in I} A_i$ and $\kappa > 0$,
$G_3(r, u, s) = G(r, u, s)$ if $r, u, s \in A_i$ for some $i$, and $\kappa + G(r, u, s)$
otherwise. -/
@[expose] noncomputable def partitionGMetric {ι : Type*} (A : ι → Set X) (κ : ℝ)
    (G : X → X → X → ℝ) (r u s : X) : ℝ :=
  @ite _ (∃ i, r ∈ A i ∧ u ∈ A i ∧ s ∈ A i) (Classical.propDecidable _)
    (G r u s) (κ + G r u s)

/-- Definitional unfolding of `partitionGMetric`. -/
lemma partitionGMetric_def {ι : Type*} (A : ι → Set X) (κ : ℝ)
    (G : X → X → X → ℝ) (r u s : X) :
    partitionGMetric A κ G r u s =
      @ite _ (∃ i, r ∈ A i ∧ u ∈ A i ∧ s ∈ A i) (Classical.propDecidable _)
        (G r u s) (κ + G r u s) := rfl

private lemma partitionGMetric_eq_of_mem {ι : Type*} {A : ι → Set X} {κ : ℝ}
    {G : X → X → X → ℝ} {r u s : X} (h : ∃ i, r ∈ A i ∧ u ∈ A i ∧ s ∈ A i) :
    partitionGMetric A κ G r u s = G r u s := by
  dsimp only [partitionGMetric]
  simp only [h, ite_true]

private lemma partitionGMetric_eq_of_not_mem {ι : Type*} {A : ι → Set X} {κ : ℝ}
    {G : X → X → X → ℝ} {r u s : X} (h : ¬ ∃ i, r ∈ A i ∧ u ∈ A i ∧ s ∈ A i) :
    partitionGMetric A κ G r u s = κ + G r u s := by
  dsimp only [partitionGMetric]
  simp only [h, ite_false]

/-- `(E4)`: if $\{A_i\}_{i \in I}$ partitions `X` and $\kappa > 0$, then `partitionGMetric A κ G`
is a Mustafa–Sims $G$-metric. -/
theorem isMustafaSimsGMetric_partitionGMetric {ι : Type*} {A : ι → Set X}
    (hcover : ∀ x : X, ∃ i, x ∈ A i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {κ : ℝ} (hκ : 0 < κ) {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G) :
    IsMustafaSimsGMetric (partitionGMetric A κ G) := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨fun x y z ↦ ?_, fun x ↦ ?_, fun x y hxy ↦ ?_, fun x y z hzy ↦ ?_,
    fun x y z ↦ ⟨?_, ?_⟩, fun x y z a ↦ ?_⟩
  · by_cases h : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
    · rw [partitionGMetric_eq_of_mem h]; exact hG.nonneg x y z
    · rw [partitionGMetric_eq_of_not_mem h]; linarith [hG.nonneg x y z]
  · rcases hcover x with ⟨i, hxi⟩
    rw [partitionGMetric_eq_of_mem ⟨i, hxi, hxi, hxi⟩, hG.self x]
  · by_cases h : ∃ i, x ∈ A i ∧ x ∈ A i ∧ y ∈ A i
    · rw [partitionGMetric_eq_of_mem h]; exact hG.pos_of_ne hxy
    · rw [partitionGMetric_eq_of_not_mem h]; linarith [hG.nonneg x x y]
  · have hle : G x x y ≤ G x y z := hG.le_of_ne (x := x) (y := y) (z := z) hzy
    by_cases h2 : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
    · rcases h2 with ⟨i, hxi, hyi, hzi⟩
      rw [partitionGMetric_eq_of_mem ⟨i, hxi, hxi, hyi⟩,
        partitionGMetric_eq_of_mem ⟨i, hxi, hyi, hzi⟩]
      exact hle
    · rw [partitionGMetric_eq_of_not_mem h2]
      by_cases h1 : ∃ i, x ∈ A i ∧ x ∈ A i ∧ y ∈ A i
      · rw [partitionGMetric_eq_of_mem h1]; linarith
      · rw [partitionGMetric_eq_of_not_mem h1]; linarith
  · have heq : (∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i) ↔ (∃ i, x ∈ A i ∧ z ∈ A i ∧ y ∈ A i) :=
      ⟨fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, h1, h3, h2⟩, fun ⟨i, h1, h3, h2⟩ ↦ ⟨i, h1, h2, h3⟩⟩
    by_cases h : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
    · rw [partitionGMetric_eq_of_mem h, partitionGMetric_eq_of_mem (heq.mp h),
        hG.symm_xzy x y z]
    · have h' : ¬ ∃ i, x ∈ A i ∧ z ∈ A i ∧ y ∈ A i := fun h0 ↦ h (heq.mpr h0)
      rw [partitionGMetric_eq_of_not_mem h, partitionGMetric_eq_of_not_mem h',
        hG.symm_xzy x y z]
  · have heq : (∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i) ↔ (∃ i, y ∈ A i ∧ x ∈ A i ∧ z ∈ A i) :=
      ⟨fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, h2, h1, h3⟩, fun ⟨i, h2, h1, h3⟩ ↦ ⟨i, h1, h2, h3⟩⟩
    by_cases h : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
    · rw [partitionGMetric_eq_of_mem h, partitionGMetric_eq_of_mem (heq.mp h),
        hG.symm_yxz x y z]
    · have h' : ¬ ∃ i, y ∈ A i ∧ x ∈ A i ∧ z ∈ A i := fun h0 ↦ h (heq.mpr h0)
      rw [partitionGMetric_eq_of_not_mem h, partitionGMetric_eq_of_not_mem h',
        hG.symm_yxz x y z]
  · have hrect := hG.rect_ineq x y z a
    by_cases h1 : ∃ i, x ∈ A i ∧ a ∈ A i ∧ a ∈ A i
    · by_cases h2 : ∃ i, a ∈ A i ∧ y ∈ A i ∧ z ∈ A i
      · rcases h1 with ⟨i, hxi, hai, _⟩
        rcases h2 with ⟨j, haj, hyj, hzj⟩
        have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj i j hne) hai haj
        subst hij
        rw [partitionGMetric_eq_of_mem ⟨i, hxi, hyj, hzj⟩,
          partitionGMetric_eq_of_mem ⟨i, hxi, hai, hai⟩,
          partitionGMetric_eq_of_mem ⟨i, hai, hyj, hzj⟩]
        exact hrect
      · rw [partitionGMetric_eq_of_mem h1, partitionGMetric_eq_of_not_mem h2]
        by_cases h3 : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
        · rw [partitionGMetric_eq_of_mem h3]; linarith
        · rw [partitionGMetric_eq_of_not_mem h3]; linarith
    · rw [partitionGMetric_eq_of_not_mem h1]
      by_cases h2 : ∃ i, a ∈ A i ∧ y ∈ A i ∧ z ∈ A i
      · rw [partitionGMetric_eq_of_mem h2]
        by_cases h3 : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
        · rw [partitionGMetric_eq_of_mem h3]; linarith
        · rw [partitionGMetric_eq_of_not_mem h3]; linarith
      · rw [partitionGMetric_eq_of_not_mem h2]
        by_cases h3 : ∃ i, x ∈ A i ∧ y ∈ A i ∧ z ∈ A i
        · rw [partitionGMetric_eq_of_mem h3]; linarith
        · rw [partitionGMetric_eq_of_not_mem h3]; linarith

end Transformations

/-! ### Proposition 2 (`main.tex:216-231`), Symmetric $G$-Metrics, and Examples -/

section PropositionOneAndAsymExamples

variable {X : Type*}

/-- Definition 4 (`main.tex:262-265`): a $G$-metric is *symmetric* if
$G(x, y, y) = G(y, x, x)$ for all $x, y \in X$. -/
@[expose] def IsSymmetricGMetric (G : X → X → X → ℝ) : Prop :=
  ∀ x y : X, G x y y = G y x x

/-- Definitional unfolding of `IsSymmetricGMetric`. -/
lemma isSymmetricGMetric_def (G : X → X → X → ℝ) :
    IsSymmetricGMetric G = ∀ x y : X, G x y y = G y x x := rfl

/-- Unfolding characterization of `IsSymmetricGMetric`. -/
@[simp, grind =]
lemma isSymmetricGMetric_iff {G : X → X → X → ℝ} :
    IsSymmetricGMetric G ↔ ∀ x y : X, G x y y = G y x x := Iff.rfl

/-- Proposition 2 (`main.tex:216-231`): parts `(i)`, repaired `(ii)`, `(iii)`–`(v)`,
repaired `(vi)`, and `(vii)`–`(x)`. -/
theorem proposition_gProp1 {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (r u s y x : X) :
    (G r u s = 0 → r = s ∧ s = u) ∧
    G r y s ≤ G r y y + G y s y ∧
    G r r u ≤ 2 * G u r u ∧
    G r u s ≤ G r x s + G x u s ∧
    G r u s ≤ (2 / 3 : ℝ) * (G r u y + G r y s + G y u s) ∧
    G r u s ≤ G r y y + G y u y + G y y s ∧
    |G r u s - G r u y| ≤ max (G y s s) (G s y y) ∧
    |G r u s - G r u x| ≤ G r x s ∧
    |G r u s - G u s s| ≤ max (G r s s) (G s r r) ∧
    |G r y y - G y r r| ≤ max (G y r r) (G r y y) := by
  refine ⟨fun h0 ↦ ?_, hG.le_pair_add_self r y s, hG.pair_le_two_symm r u,
    hG.le_add_mid r u s x, hG.le_two_thirds_sum r u s y, hG.le_three_stars r u s y,
    hG.abs_sub_le_max r u s y, hG.abs_sub_le_triple r u s x,
    hG.abs_sub_pair_le_max r u s, ?_⟩
  · rcases hG.eq_zero_iff.mp h0 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [hG.nonneg y r r, le_max_right (G y r r) (G r y y)]
    · linarith [hG.nonneg r y y, le_max_left (G y r r) (G r y y)]

/-- Proposition 3 (`main.tex:251-260`): four-way equivalence of sequential
$G$-convergence. -/
theorem proposition_1_3 {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    (xseq : ℕ → X) (x : X) :
    (MustafaSimsConvergesTo G xseq x ↔
      Tendsto (fun n ↦ G (xseq n) (xseq n) x) atTop (𝓝 0)) ∧
    (MustafaSimsConvergesTo G xseq x ↔
      Tendsto (fun n ↦ G (xseq n) x x) atTop (𝓝 0)) ∧
    (MustafaSimsConvergesTo G xseq x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m → G (xseq n) (xseq m) x < ε) := by
  refine ⟨hG.mustafaSimsConvergesTo_iff_tendsto_self,
    hG.mustafaSimsConvergesTo_iff_tendsto_point, ?_⟩
  rw [mustafaSimsConvergesTo_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n m hn hm ↦ ?_⟩
    rw [hG.symm_zxy (xseq n) (xseq m) x]
    exact hN n m hn hm
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    rw [← hG.symm_zxy (xseq m) (xseq n) x]
    exact hN m n hm hn

/-- Proposition 4 (`main.tex:267-286`): properties of the induced metric $d_G$. -/
theorem proposition_1_5 {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G) :
    (IsSymmetricGMetric G → ∀ x y, mustafaSimsDist G x y = 2 * G x y y) ∧
    (∀ x y, (3 / 2 : ℝ) * G x y y ≤ mustafaSimsDist G x y ∧
      mustafaSimsDist G x y ≤ 3 * G x y y) ∧
    (∀ x y, G x x y ≤ 2 * G x y y) := by
  refine ⟨fun hsym x y ↦ mustafaSimsDist_eq_two_mul_of_symm hsym x y,
    fun x y ↦ ⟨hG.three_halves_le_mustafaSimsDist x y, hG.mustafaSimsDist_le_three_mul x y⟩,
    fun x y ↦ ?_⟩
  have h1 := hG.pair_le_two_symm x y
  rwa [hG.symm_yxz y x y] at h1

/-- Explicit three-point non-symmetric $G$-metric from `main.tex:289-323` on `Fin 3`
(`0 ↦ a`, `1 ↦ b`, `2 ↦ c`). -/
def finThreeAsymGMetric (x y z : Fin 3) : ℝ :=
  if x = y ∧ y = z then 0
  else if (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ (z = 0 ∨ z = 1) then
    if (x = 0 ∧ y = 0) ∨ (x = 0 ∧ z = 0) ∨ (y = 0 ∧ z = 0) then 2 else 1
  else if (x = 1 ∨ x = 2) ∧ (y = 1 ∨ y = 2) ∧ (z = 1 ∨ z = 2) then
    if (x = 1 ∧ y = 1) ∨ (x = 1 ∧ z = 1) ∨ (y = 1 ∧ z = 1) then 4 else 2
  else if (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) ∧ (z = 0 ∨ z = 2) then 3
  else 4

/-- Evaluation of `finThreeAsymGMetric` at `(0, 0, 2)` (`main.tex:322`). -/
lemma finThreeAsymGMetric_zero_zero_two : finThreeAsymGMetric 0 0 2 = 3 := by
  norm_num [finThreeAsymGMetric]

/-- Evaluation of `finThreeAsymGMetric` at `(0, 2, 2)` (`main.tex:322`). -/
lemma finThreeAsymGMetric_zero_two_two : finThreeAsymGMetric 0 2 2 = 3 := by
  norm_num [finThreeAsymGMetric]

/-- `finThreeAsymGMetric` is a Mustafa–Sims $G$-metric on `Fin 3` (`main.tex:289-323`). -/
theorem isMustafaSimsGMetric_finThreeAsymGMetric :
    IsMustafaSimsGMetric finThreeAsymGMetric := by
  rw [isMustafaSimsGMetric_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [finThreeAsymGMetric]
  · intro x; fin_cases x <;> norm_num [finThreeAsymGMetric]
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [finThreeAsymGMetric]
  · intro x y z hzy; fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp_all [finThreeAsymGMetric] <;> norm_num
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [finThreeAsymGMetric]
  · intro x y z a; fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases a <;>
      norm_num [finThreeAsymGMetric]

/-- `finThreeAsymGMetric` is non-symmetric: $G(0, 0, 1) = 2 \ne 1 = G(0, 1, 1)$. -/
theorem not_symm_finThreeAsymGMetric : ¬ IsSymmetricGMetric finThreeAsymGMetric := by
  intro hsym
  have h := hsym 0 1
  norm_num [finThreeAsymGMetric] at h

/-- Consistent scaled $G$-metric $G(x, y, z) = \kappa(d(x, y) + d(y, z) + d(z, x))$ on a
metric space (`main.tex:325-337` repaired so $G(x, x, y) = G(x, y, y) = 2\kappa d(x, y)$). -/
@[expose] def scaledMetricGMetric {Y : Type*} [PseudoMetricSpace Y] (κ : ℝ) (x y z : Y) : ℝ :=
  κ * metricSumGMetric x y z

/-- Definitional unfolding of `scaledMetricGMetric`. -/
lemma scaledMetricGMetric_def {Y : Type*} [PseudoMetricSpace Y] (κ : ℝ) (x y z : Y) :
    scaledMetricGMetric κ x y z = κ * metricSumGMetric x y z := rfl

/-- Evaluation of `scaledMetricGMetric`. -/
@[simp, grind =]
lemma scaledMetricGMetric_apply {Y : Type*} [PseudoMetricSpace Y] (κ : ℝ) (x y z : Y) :
    scaledMetricGMetric κ x y z = κ * metricSumGMetric x y z := rfl

/-- For $\kappa > 0$, `scaledMetricGMetric κ` is a symmetric Mustafa–Sims $G$-metric on any
metric space. -/
theorem isMustafaSimsGMetric_scaledMetricGMetric {Y : Type*} [MetricSpace Y]
    {κ : ℝ} (hκ : 0 < κ) :
    IsMustafaSimsGMetric (scaledMetricGMetric (Y := Y) κ) :=
  isMustafaSimsGMetric_scaleGMetric isMustafaSimsGMetric_metricSumGMetric hκ

/-- `scaledMetricGMetric κ` is symmetric. -/
theorem isSymmetricGMetric_scaledMetricGMetric {Y : Type*} [PseudoMetricSpace Y] (κ : ℝ) :
    IsSymmetricGMetric (scaledMetricGMetric (Y := Y) κ) := by
  intro x y
  simp only [scaledMetricGMetric_apply, metricSumGMetric_apply, dist_self, add_zero]
  rw [dist_comm y x]

end PropositionOneAndAsymExamples

/-! ### Alternating Jungck Iteration and Geometric $G$-Cauchy Criterion -/

section JungckIteration

variable {X : Type*}

/-- Alternating Jungck sequence `(x_n)_{n ≥ 0}` associated to $A, B, S, T : X \to X$ with
$TX \subseteq AX$ and $SX \subseteq BX$, starting from $x_0 \in X$:
$x_0 = x_0$, $A x_{2k+1} = T x_{2k}$, and $B x_{2k+2} = S x_{2k+1}$. -/
noncomputable def jungckSeq {A B S T : X → X}
    (hTA : Set.range T ⊆ Set.range A) (hSB : Set.range S ⊆ Set.range B)
    (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    let prev := jungckSeq hTA hSB x₀ n
    if Even n then
      Classical.choose (hTA ⟨prev, rfl⟩)
    else
      Classical.choose (hSB ⟨prev, rfl⟩)

/-- Even step relation $A x_{2k+1} = T x_{2k}$ for `jungckSeq`. -/
theorem jungckSeq_even_spec {A B S T : X → X}
    (hTA : Set.range T ⊆ Set.range A) (hSB : Set.range S ⊆ Set.range B)
    (x₀ : X) (k : ℕ) :
    A (jungckSeq hTA hSB x₀ (2 * k + 1)) = T (jungckSeq hTA hSB x₀ (2 * k)) := by
  simp only [jungckSeq, even_two, Even.mul_right, ↓reduceIte]
  exact Classical.choose_spec (hTA ⟨jungckSeq hTA hSB x₀ (2 * k), rfl⟩)

/-- Odd step relation $B x_{2k+2} = S x_{2k+1}$ for `jungckSeq`. -/
theorem jungckSeq_odd_spec {A B S T : X → X}
    (hTA : Set.range T ⊆ Set.range A) (hSB : Set.range S ⊆ Set.range B)
    (x₀ : X) (k : ℕ) :
    B (jungckSeq hTA hSB x₀ (2 * k + 2)) = S (jungckSeq hTA hSB x₀ (2 * k + 1)) := by
  have hnot : ¬ Even (2 * k + 1) := by simp
  simp only [jungckSeq, hnot, ↓reduceIte]
  exact Classical.choose_spec (hSB ⟨jungckSeq hTA hSB x₀ (2 * k + 1), rfl⟩)

/-- Associated image sequence $y_n$ (`y_{2k} = T x_{2k} = A x_{2k+1}`,
`y_{2k+1} = S x_{2k+1} = B x_{2k+2}`). -/
noncomputable def jungckImageSeq {A B S T : X → X}
    (hTA : Set.range T ⊆ Set.range A) (hSB : Set.range S ⊆ Set.range B)
    (x₀ : X) (n : ℕ) : X :=
  if Even n then T (jungckSeq hTA hSB x₀ n) else S (jungckSeq hTA hSB x₀ n)

/-- Even entries of `jungckImageSeq`: $y_{2k} = T x_{2k}$ and $y_{2k} = A x_{2k+1}$. -/
theorem jungckImageSeq_even {A B S T : X → X}
    (hTA : Set.range T ⊆ Set.range A) (hSB : Set.range S ⊆ Set.range B)
    (x₀ : X) (k : ℕ) :
    jungckImageSeq hTA hSB x₀ (2 * k) = T (jungckSeq hTA hSB x₀ (2 * k)) ∧
    jungckImageSeq hTA hSB x₀ (2 * k) = A (jungckSeq hTA hSB x₀ (2 * k + 1)) := by
  have hev : Even (2 * k) := even_two.mul_right k
  simp only [jungckImageSeq, hev, ↓reduceIte]
  exact ⟨trivial, (jungckSeq_even_spec hTA hSB x₀ k).symm⟩

/-- Odd entries of `jungckImageSeq`: $y_{2k+1} = S x_{2k+1}$ and $y_{2k+1} = B x_{2k+2}$. -/
theorem jungckImageSeq_odd {A B S T : X → X}
    (hTA : Set.range T ⊆ Set.range A) (hSB : Set.range S ⊆ Set.range B)
    (x₀ : X) (k : ℕ) :
    jungckImageSeq hTA hSB x₀ (2 * k + 1) = S (jungckSeq hTA hSB x₀ (2 * k + 1)) ∧
    jungckImageSeq hTA hSB x₀ (2 * k + 1) = B (jungckSeq hTA hSB x₀ (2 * k + 2)) := by
  have hnot : ¬ Even (2 * k + 1) := by simp
  simp only [jungckImageSeq, hnot, ↓reduceIte]
  exact ⟨trivial, (jungckSeq_odd_spec hTA hSB x₀ k).symm⟩

/-- Geometric step decay $G(y_n, y_{n+1}, y_{n+1}) \le r^n C$ for $r \in [0, 1)$ implies
$(y_n)_{n \ge 0}$ is $G$-Cauchy (`main.tex:460-479`, `main.tex:767-785`). -/
theorem isMustafaSimsCauchySeq_of_pair_geom {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) {y : ℕ → X} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ n : ℕ, G (y n) (y (n + 1)) (y (n + 1)) ≤ r ^ n * C) :
    IsMustafaSimsCauchySeq G y := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hinv : ∀ n d : ℕ,
      G (y n) (y (n + d)) (y (n + d)) + r ^ (n + d) * C / (1 - r) ≤
        r ^ n * C / (1 - r) := by
    intro n d
    induction d with
    | zero =>
      simp only [Nat.add_zero, hG.self (y n), zero_add, le_rfl]
    | succ d ih =>
      have hrect : G (y n) (y (n + (d + 1))) (y (n + (d + 1))) ≤
          G (y n) (y (n + d)) (y (n + d)) +
            G (y (n + d)) (y (n + d + 1)) (y (n + d + 1)) := by
        rw [← Nat.add_assoc]
        exact hG.rect_ineq (y n) (y (n + d + 1)) (y (n + d + 1)) (y (n + d))
      have hterm := hstep (n + d)
      have hid : r ^ (n + d) * C + r ^ (n + (d + 1)) * C / (1 - r) =
          r ^ (n + d) * C / (1 - r) := by
        have hpow : r ^ (n + (d + 1)) = r ^ (n + d) * r := by
          rw [← Nat.add_assoc, pow_succ]
        rw [hpow]
        field_simp [h1r.ne']
        ring
      linarith
  have hbound : ∀ n d : ℕ,
      G (y n) (y (n + d)) (y (n + d)) ≤ r ^ n * C / (1 - r) := by
    intro n d
    have hnn : 0 ≤ r ^ (n + d) * C / (1 - r) :=
      div_nonneg (mul_nonneg (pow_nonneg hr0 _) hC) h1r.le
    linarith [hinv n d]
  have htend : Tendsto (fun N : ℕ ↦ 2 * (r ^ N * C / (1 - r))) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using ((hp.mul_const C).div_const (1 - r)).const_mul 2
  rw [hG.isMustafaSimsCauchySeq_iff_pair]
  intro ε hε
  rcases Metric.tendsto_atTop.mp htend ε hε with ⟨N, hN⟩
  refine ⟨N, fun n m hn hm ↦ ?_⟩
  have hNbound : 2 * (r ^ N * C / (1 - r)) < ε := by
    have hd := hN N le_rfl
    have hnn : 0 ≤ 2 * (r ^ N * C / (1 - r)) := by positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  rcases le_total n m with hnm | hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hb1 : G (y n) (y (n + d)) (y (n + d)) ≤ r ^ n * C / (1 - r) := hbound n d
    have hb2 : r ^ n * C / (1 - r) ≤ r ^ N * C / (1 - r) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hn) hC) h1r.le
    have hnn : 0 ≤ r ^ N * C / (1 - r) := div_nonneg (mul_nonneg (pow_nonneg hr0 N) hC) h1r.le
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsym : G (y (m + d)) (y m) (y m) ≤ 2 * G (y m) (y (m + d)) (y (m + d)) := by
      have hp := hG.pair_le_two_symm (y m) (y (m + d))
      rwa [hG.symm_zyx (y m) (y m) (y (m + d)), hG.symm_yxz (y (m + d)) (y m) (y (m + d))] at hp
    have hb1 : G (y m) (y (m + d)) (y (m + d)) ≤ r ^ m * C / (1 - r) := hbound m d
    have hb2 : r ^ m * C / (1 - r) ≤ r ^ N * C / (1 - r) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hm) hC) h1r.le
    linarith

end JungckIteration

end Papers.arxiv_2307_11265
