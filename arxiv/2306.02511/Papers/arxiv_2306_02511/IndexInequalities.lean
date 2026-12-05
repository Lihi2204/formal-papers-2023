module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Aguilar-Sanchez, J. A. Mendez-Bermudez,
   Jose M. Rodriguez, Jose M. Sigarreta, "Multiplicative topological indices: Analytical
   properties and application to random networks", arXiv:2306.02511,
   https://arxiv.org/abs/2306.02511. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02511.Indices

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2306_02511.ConvexInequalities

/-!
# Analytical Inequalities Between Additive and Multiplicative Topological Indices

Formalization of all inequalities relating vertex-based and edge-based additive and
multiplicative topological indices on finite simple graphs `G : SimpleGraph V`:
1. AM-GM inequalities between $X_{\Pi, F}(G)^{1/n}$ and $\frac{1}{n} X_{\Sigma, F}(G)$.
2. Converse AM-GM upper bounds on $\frac{1}{n} X_{\Sigma, F}(G)$ from logarithmic or direct
   range bounds on $F$, together with a counterexample on $K_2$ to the un-exponentiated literal
   statement.
3. Kober-type quadratic upper and lower bounds relating $X_{\Sigma, F^2}(G)$,
   $X_{\Sigma, F}(G)^2$, and $X_{\Pi, F}(G)^{2/n}$.
4. Petrović-type linear upper bounds $X_{\Sigma, F}(G) \le X_{\Pi, F}(G) + n - 1$ for
   $F \ge 1$ and exponential-logarithm lower bounds $X_{\Pi, F}(G) \ge X_{\Sigma, \ln F}(G) + 1$
   for $F > 0$.

## Main declarations

- `Papers.«arxiv-2306.02511».vertexDegreeProd_rpow_inv_card_le`
- `Papers.«arxiv-2306.02511».edgeDegreeProd_rpow_inv_card_le`
- `Papers.«arxiv-2306.02511».theorem_two_literal_counterexample`
- `Papers.«arxiv-2306.02511».converse_amgm_vertex_of_log_bounds`
- `Papers.«arxiv-2306.02511».converse_amgm_edge_of_log_bounds`
- `Papers.«arxiv-2306.02511».converse_amgm_vertex_of_bounds`
- `Papers.«arxiv-2306.02511».converse_amgm_edge_of_bounds`
- `Papers.«arxiv-2306.02511».kober_vertex_index_bounds`
- `Papers.«arxiv-2306.02511».kober_edge_index_bounds`
- `Papers.«arxiv-2306.02511».petrovic_vertex_sum_le_prod`
- `Papers.«arxiv-2306.02511».petrovic_edge_sum_le_prod`
- `Papers.«arxiv-2306.02511».petrovic_vertex_prod_ge_sum_log`
- `Papers.«arxiv-2306.02511».petrovic_edge_prod_ge_sum_log`

## Source correspondence

Corresponds to `multiplicative_v5.tex` (`arXiv:2306.02511v5`):
- `\label{p:Jensen}` (Section 2, Proposition 1): `vertexDegreeProd_rpow_inv_card_le`,
  `edgeDegreeProd_rpow_inv_card_le`.
- `\label{t:Jensen4}` (Section 2, Theorem 3): `theorem_two_literal_counterexample`,
  `converse_amgm_vertex_of_log_bounds`, `converse_amgm_edge_of_log_bounds`,
  `converse_amgm_vertex_of_bounds`, `converse_amgm_edge_of_bounds`.
- `\label{t:Kober}` (Section 2, Theorem 4): `kober_vertex_index_bounds`,
  `kober_edge_index_bounds`.
- `\label{t:Petrovic}` (Section 2, Theorem 7): `petrovic_vertex_sum_le_prod`,
  `petrovic_edge_sum_le_prod`.
- `\label{t:Petrovic}` (Section 2, Theorem 8, duplicate label in source):
  `petrovic_vertex_prod_ge_sum_log`, `petrovic_edge_prod_ge_sum_log`.

Note on Theorem 3 (`\label{t:Jensen4}`, lines 388–408): the hypothesis is written
$a_V \le F_V(d_u) \le b_V$ (and $a_E \le F_E(d_u, d_v) \le b_E$) while the conclusion uses
$e^{a_V}, e^{b_V}$ (as in the proof, which applies the reflection inequality to
$\log F_V(d_u) \in [a_V, b_V]$). Taking $G = K_2$ and $a_V = b_V = F_V(1) = 1$ yields
$1 \le 2e - e^2$, which is false (`theorem_two_literal_counterexample`); both sharp repairs
(with logarithmic bounds `a ≤ log F ≤ b` and with direct bounds `0 < a ≤ F ≤ b`) are proved
below.
-/

@[expose] public section

open MeasureTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_2306_02511

section AMGM

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Geometric-arithmetic mean inequality for vertex multiplicative indices**: for a nonempty
finite graph `G` with `n = |V|` vertices and `F(d_u) ≥ 0`,
`X_{\Pi, F}(G)^{1/n} ≤ (1 / n) X_{\Sigma, F}(G)`. -/
theorem vertexDegreeProd_rpow_inv_card_le [Nonempty V] {F : ℕ → ℝ}
    (hnn : ∀ u : V, 0 ≤ F (G.degree u)) :
    vertexDegreeProd G F ^ (1 / (Fintype.card V : ℝ)) ≤
      (1 / (Fintype.card V : ℝ)) * vertexDegreeSum G F := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : V ↦ (1 : ℝ))
    (fun u ↦ F (G.degree u))
    (fun _ _ ↦ zero_le_one)
    (by simp [hpos])
    (fun u _ ↦ hnn u)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hamgm
  rw [vertexDegreeProd_def, vertexDegreeSum_def, one_div, inv_mul_eq_div]
  exact hamgm

/-- **Geometric-arithmetic mean inequality for edge multiplicative indices**: for a finite graph
`G` with at least one edge (`m = |E| > 0`) and `F(d_u, d_v) ≥ 0` on edges,
`X_{\Pi, F}(G)^{1/m} ≤ (1 / m) X_{\Sigma, F}(G)`. -/
theorem edgeDegreeProd_rpow_inv_card_le (hne : G.edgeFinset.Nonempty) {F : ℕ → ℕ → ℝ}
    (hF : ∀ x y, F x y = F y x) (hnn : ∀ u v, G.Adj u v → 0 ≤ F (G.degree u) (G.degree v)) :
    G.edgeDegreeProd F hF ^ (1 / (#G.edgeFinset : ℝ)) ≤
      (1 / (#G.edgeFinset : ℝ)) * G.edgeDegreeSum F hF := by
  have hpos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hamgm := Real.geom_mean_le_arith_mean G.edgeFinset (fun _ ↦ (1 : ℝ))
    (Sym2.lift ⟨fun u v ↦ F (G.degree u) (G.degree v), fun _ _ ↦ hF _ _⟩)
    (fun _ _ ↦ zero_le_one)
    (by simp [hpos])
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v => exact hnn u v (G.mem_edgeFinset.mp he))
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hamgm
  rw [SimpleGraph.edgeDegreeProd_def, SimpleGraph.edgeWeightProd_def,
    SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def, one_div, inv_mul_eq_div]
  exact hamgm

end AMGM

section ConverseAMGM

private noncomputable def unnormFinsetMeasure {α : Type*} [MeasurableSpace α]
    (s : Finset α) : Measure α :=
  ∑ a ∈ s, Measure.dirac a

private lemma unnormFinsetMeasure_univ {α : Type*} [MeasurableSpace α] (s : Finset α) :
    unnormFinsetMeasure s Set.univ = (s.card : ℝ≥0∞) := by
  classical
  dsimp [unnormFinsetMeasure]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
    simp

private lemma integrable_unnormFinsetMeasure {α : Type*} [MeasurableSpace α]
    (s : Finset α) {g : α → ℝ} (hg : Measurable g) :
    Integrable g (unnormFinsetMeasure s) := by
  classical
  dsimp [unnormFinsetMeasure]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact integrable_zero_measure
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_dirac' hg.stronglyMeasurable eNorm_lt_top).add_measure ih

private lemma integral_unnormFinsetMeasure {α : Type*} [MeasurableSpace α]
    (s : Finset α) {g : α → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(unnormFinsetMeasure s) = ∑ x ∈ s, g x := by
  classical
  dsimp [unnormFinsetMeasure]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact integral_zero_measure g
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (integrable_dirac' hg.stronglyMeasurable eNorm_lt_top)
        (by simpa [unnormFinsetMeasure] using integrable_unnormFinsetMeasure t hg),
      integral_dirac' g a hg.stronglyMeasurable, ih]

private lemma jensen_reflection_finset_sum_le {α : Type*} [MeasurableSpace α]
    (s : Finset α) (hs : s.Nonempty) {a b : ℝ} (hab : a ≤ b) {f : α → ℝ} {φ : ℝ → ℝ}
    (hf : Measurable f) (hφf : Measurable (fun x ↦ φ (f x)))
    (hbnd : ∀ x, f x ∈ Icc a b) (hconv : ConvexOn ℝ (Icc a b) φ) :
    φ (a + b - (∑ x ∈ s, f x) / (s.card : ℝ)) ≤
      φ a + φ b - (∑ x ∈ s, φ (f x)) / (s.card : ℝ) := by
  let μ : Measure α := (s.card⁻¹ : ℝ≥0∞) • unnormFinsetMeasure s
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [smul_apply, unnormFinsetMeasure_univ, smul_eq_mul]
    have hcard : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    exact ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top s.card)
  have hjen := (jensen_reflection_integral_le (μ := μ) hab hf hbnd hconv).2.2
  have hint1 : ∫ x, f x ∂μ = (∑ x ∈ s, f x) / (s.card : ℝ) := by
    dsimp [μ]
    rw [integral_smul_measure, integral_unnormFinsetMeasure s hf,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]
  have hint2 : ∫ x, φ (f x) ∂μ = (∑ x ∈ s, φ (f x)) / (s.card : ℝ) := by
    dsimp [μ]
    rw [integral_smul_measure, integral_unnormFinsetMeasure s hφf,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]
  rwa [hint1, hint2] at hjen

/-- **Counterexample to the literal range hypothesis in Theorem 3 (`\label{t:Jensen4}`)**:
for `G = K₂` (`⊤ : SimpleGraph (Fin 2)`), `a = b = 1`, and constant weights `F_V(d) = 1`,
`F_E(d₁, d₂) = 1`, the hypothesis `a ≤ F ≤ b` holds while both inequalities with `e^a, e^b`
fail (`1 > 2e - e^2`). -/
theorem theorem_two_literal_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let a : ℝ := 1
    let b : ℝ := 1
    let FV : ℕ → ℝ := fun _ ↦ 1
    let FE : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    a ≤ b ∧
      (∀ u : Fin 2, FV (G.degree u) ∈ Icc a b) ∧
      (∀ u v : Fin 2, G.Adj u v → FE (G.degree u) (G.degree v) ∈ Icc a b) ∧
      ¬ ((1 / (Fintype.card (Fin 2) : ℝ)) * vertexDegreeSum G FV ≤
          Real.exp a + Real.exp b -
            Real.exp (a + b) / vertexDegreeProd G FV ^ (1 / (Fintype.card (Fin 2) : ℝ))) ∧
      ¬ ((1 / (#G.edgeFinset : ℝ)) * G.edgeDegreeSum FE (fun _ _ ↦ rfl) ≤
          Real.exp a + Real.exp b -
            Real.exp (a + b) /
              G.edgeDegreeProd FE (fun _ _ ↦ rfl) ^ (1 / (#G.edgeFinset : ℝ))) := by
  dsimp only
  refine ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · simp only [vertexDegreeSum_const, vertexDegreeProd_const, one_pow, Real.one_rpow, div_one,
      Fintype.card_fin, Nat.cast_ofNat]
    intro h
    have hexp2 : Real.exp (1 + 1) = Real.exp 1 ^ 2 := by rw [Real.exp_add, sq]
    rw [hexp2] at h
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by
      intro heq
      have hlog := congrArg Real.log heq
      simp at hlog))
    linarith
  · have hedges : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
    simp only [SimpleGraph.edgeDegreeSum_const, SimpleGraph.edgeDegreeProd_const, one_pow,
      Real.one_rpow, div_one, hedges, Nat.cast_one]
    intro h
    have hexp2 : Real.exp (1 + 1) = Real.exp 1 ^ 2 := by rw [Real.exp_add, sq]
    rw [hexp2] at h
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by
      intro heq
      have hlog := congrArg Real.log heq
      simp at hlog))
    linarith

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Converse AM-GM upper bound for vertex indices (logarithmic range form)**: if `G` is
nonempty (`n = |V| > 0`), `F(d_u) > 0`, and `a ≤ ln F(d_u) ≤ b` for all `u ∈ V`, then
`(1 / n) X_{\Sigma, F}(G) ≤ e^a + e^b - e^{a + b} / X_{\Pi, F}(G)^{1/n}`. -/
theorem converse_amgm_vertex_of_log_bounds [Nonempty V] {a b : ℝ} (hab : a ≤ b) {F : ℕ → ℝ}
    (hpos : ∀ u : V, 0 < F (G.degree u)) (hbnd : ∀ u : V, Real.log (F (G.degree u)) ∈ Icc a b) :
    (1 / (Fintype.card V : ℝ)) * vertexDegreeSum G F ≤
      Real.exp a + Real.exp b -
        Real.exp (a + b) / vertexDegreeProd G F ^ (1 / (Fintype.card V : ℝ)) := by
  have hjen := @jensen_reflection_finset_sum_le V ⊤ Finset.univ Finset.univ_nonempty a b hab
    (fun u : V ↦ Real.log (F (G.degree u))) Real.exp
    (@measurable_from_top V ℝ _ _) (@measurable_from_top V ℝ _ _)
    hbnd (convexOn_exp.subset (subset_univ _) (convex_Icc a b))
  have hint1 : (∑ u : V, Real.log (F (G.degree u))) / ((Finset.univ : Finset V).card : ℝ) =
      (1 / (Fintype.card V : ℝ)) * Real.log (vertexDegreeProd G F) := by
    rw [log_vertexDegreeProd G hpos, vertexDegreeSum_def, Finset.card_univ, div_eq_inv_mul,
      ← one_div]
  have hint2 : (∑ u : V, Real.exp (Real.log (F (G.degree u)))) /
      ((Finset.univ : Finset V).card : ℝ) =
      (1 / (Fintype.card V : ℝ)) * vertexDegreeSum G F := by
    rw [Finset.card_univ, div_eq_inv_mul, ← one_div, vertexDegreeSum_def]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ Real.exp_log (hpos u)
  rw [hint1, hint2] at hjen
  have hexp_lhs : Real.exp (a + b - (1 / (Fintype.card V : ℝ)) * Real.log (vertexDegreeProd G F)) =
      Real.exp (a + b) / vertexDegreeProd G F ^ (1 / (Fintype.card V : ℝ)) := by
    rw [Real.exp_sub, mul_comm (1 / _), Real.exp_mul, Real.exp_log (vertexDegreeProd_pos G hpos),
      div_eq_mul_inv]
  rw [hexp_lhs] at hjen
  linarith

/-- **Converse AM-GM upper bound for edge indices (logarithmic range form)**: if `G` has at
least one edge (`m = |E| > 0`), `F(d_u, d_v) > 0`, and `a ≤ ln F(d_u, d_v) ≤ b` on all edges,
then `(1 / m) X_{\Sigma, F}(G) ≤ e^a + e^b - e^{a + b} / X_{\Pi, F}(G)^{1/m}`. -/
theorem converse_amgm_edge_of_log_bounds (hne : G.edgeFinset.Nonempty) {a b : ℝ} (hab : a ≤ b)
    {F : ℕ → ℕ → ℝ} (hF : ∀ x y, F x y = F y x)
    (hpos : ∀ u v, G.Adj u v → 0 < F (G.degree u) (G.degree v))
    (hbnd : ∀ u v, G.Adj u v → Real.log (F (G.degree u) (G.degree v)) ∈ Icc a b) :
    (1 / (#G.edgeFinset : ℝ)) * G.edgeDegreeSum F hF ≤
      Real.exp a + Real.exp b -
        Real.exp (a + b) / G.edgeDegreeProd F hF ^ (1 / (#G.edgeFinset : ℝ)) := by
  classical
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ Real.log (F (G.degree u) (G.degree v)),
      fun _ _ ↦ by dsimp only; rw [hF]⟩
  have hg_mem : ∀ e : Sym2 V, (if e ∈ G.edgeFinset then g e else a) ∈ Icc a b := by
    intro e
    split_ifs with he
    · induction e using Sym2.ind with
      | _ u v => exact hbnd u v (G.mem_edgeFinset.mp he)
    · exact ⟨le_rfl, hab⟩
  have hjen := @jensen_reflection_finset_sum_le (Sym2 V) ⊤ G.edgeFinset hne a b hab
    (fun e ↦ if e ∈ G.edgeFinset then g e else a) Real.exp
    (@measurable_from_top (Sym2 V) ℝ _ _) (@measurable_from_top (Sym2 V) ℝ _ _)
    hg_mem (convexOn_exp.subset (subset_univ _) (convex_Icc a b))
  have hint1 : (∑ e ∈ G.edgeFinset, if e ∈ G.edgeFinset then g e else a) /
      (#G.edgeFinset : ℝ) =
      (1 / (#G.edgeFinset : ℝ)) * Real.log (G.edgeDegreeProd F hF) := by
    rw [G.log_edgeDegreeProd hF hpos, SimpleGraph.edgeDegreeSum_def,
      SimpleGraph.edgeWeightSum_def, div_eq_inv_mul, ← one_div]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [he, ↓reduceIte]
    induction e using Sym2.ind with | _ u v => rfl
  have hint2 : (∑ e ∈ G.edgeFinset, Real.exp (if e ∈ G.edgeFinset then g e else a)) /
      (#G.edgeFinset : ℝ) =
      (1 / (#G.edgeFinset : ℝ)) * G.edgeDegreeSum F hF := by
    rw [div_eq_inv_mul, ← one_div, SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [he, ↓reduceIte]
    induction e using Sym2.ind with
    | _ u v => exact Real.exp_log (hpos u v (G.mem_edgeFinset.mp he))
  rw [hint1, hint2] at hjen
  have hexp_lhs : Real.exp (a + b - (1 / (#G.edgeFinset : ℝ)) * Real.log (G.edgeDegreeProd F hF)) =
      Real.exp (a + b) / G.edgeDegreeProd F hF ^ (1 / (#G.edgeFinset : ℝ)) := by
    rw [Real.exp_sub, mul_comm (1 / _), Real.exp_mul, Real.exp_log (G.edgeDegreeProd_pos hF hpos),
      div_eq_mul_inv]
  rw [hexp_lhs] at hjen
  linarith

/-- **Converse AM-GM upper bound for vertex indices (direct range form)**: if `G` is nonempty
(`n = |V| > 0`) and `0 < a ≤ F(d_u) ≤ b` for all `u ∈ V`, then
`(1 / n) X_{\Sigma, F}(G) ≤ a + b - a b / X_{\Pi, F}(G)^{1/n}`. -/
theorem converse_amgm_vertex_of_bounds [Nonempty V] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {F : ℕ → ℝ} (hbnd : ∀ u : V, F (G.degree u) ∈ Icc a b) :
    (1 / (Fintype.card V : ℝ)) * vertexDegreeSum G F ≤
      a + b - a * b / vertexDegreeProd G F ^ (1 / (Fintype.card V : ℝ)) := by
  have hb : 0 < b := ha.trans_le hab
  have h := converse_amgm_vertex_of_log_bounds G (Real.log_le_log ha hab)
    (fun u ↦ ha.trans_le (hbnd u).1)
    (fun u ↦ ⟨Real.log_le_log ha (hbnd u).1,
      Real.log_le_log (ha.trans_le (hbnd u).1) (hbnd u).2⟩)
  rwa [Real.exp_add, Real.exp_log ha, Real.exp_log hb] at h

/-- **Converse AM-GM upper bound for edge indices (direct range form)**: if `G` has at least
one edge (`m = |E| > 0`) and `0 < a ≤ F(d_u, d_v) ≤ b` on all edges, then
`(1 / m) X_{\Sigma, F}(G) ≤ a + b - a b / X_{\Pi, F}(G)^{1/m}`. -/
theorem converse_amgm_edge_of_bounds (hne : G.edgeFinset.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) {F : ℕ → ℕ → ℝ} (hF : ∀ x y, F x y = F y x)
    (hbnd : ∀ u v, G.Adj u v → F (G.degree u) (G.degree v) ∈ Icc a b) :
    (1 / (#G.edgeFinset : ℝ)) * G.edgeDegreeSum F hF ≤
      a + b - a * b / G.edgeDegreeProd F hF ^ (1 / (#G.edgeFinset : ℝ)) := by
  have hb : 0 < b := ha.trans_le hab
  have h := converse_amgm_edge_of_log_bounds G hne (Real.log_le_log ha hab) hF
    (fun u v hadj ↦ ha.trans_le (hbnd u v hadj).1)
    (fun u v hadj ↦ ⟨Real.log_le_log ha (hbnd u v hadj).1,
      Real.log_le_log (ha.trans_le (hbnd u v hadj).1) (hbnd u v hadj).2⟩)
  rwa [Real.exp_add, Real.exp_log ha, Real.exp_log hb] at h

end ConverseAMGM

section KoberIndexBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Kober-type quadratic bounds for vertex topological indices**: for `F(d_u) > 0` and
`n = |V|`,
`X_{\Sigma, F^2}(G) + n(n - 1) X_{\Pi, F}(G)^{2/n} ≤ X_{\Sigma, F}(G)^2 ≤
(n - 1) X_{\Sigma, F^2}(G) + n X_{\Pi, F}(G)^{2/n}`. -/
theorem kober_vertex_index_bounds {F : ℕ → ℝ} (hpos : ∀ u : V, 0 < F (G.degree u)) :
    vertexDegreeSum G (fun d ↦ F d ^ 2) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
          vertexDegreeProd G F ^ (2 / (Fintype.card V : ℝ)) ≤
      vertexDegreeSum G F ^ 2 ∧
    vertexDegreeSum G F ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * vertexDegreeSum G (fun d ↦ F d ^ 2) +
        (Fintype.card V : ℝ) * vertexDegreeProd G F ^ (2 / (Fintype.card V : ℝ)) := by
  have hlow := kober_le_sq_sum_sqrt (Finset.univ : Finset V) (a := fun u ↦ F (G.degree u) ^ 2)
    (fun u _ ↦ sq_pos_of_pos (hpos u))
  have hup := kober_sq_sum_sqrt_le (Finset.univ : Finset V) (a := fun u ↦ F (G.degree u) ^ 2)
    (fun u _ ↦ sq_pos_of_pos (hpos u))
  have hsqrt : ∑ u : V, Real.sqrt (F (G.degree u) ^ 2) = vertexDegreeSum G F := by
    rw [vertexDegreeSum_def]
    exact Finset.sum_congr rfl fun u _ ↦ Real.sqrt_sq (hpos u).le
  have hpow : (∏ u : V, F (G.degree u) ^ 2) ^ (1 / (Fintype.card V : ℝ)) =
      vertexDegreeProd G F ^ (2 / (Fintype.card V : ℝ)) := by
    rw [Finset.prod_pow, ← vertexDegreeProd_def,
      ← Real.rpow_natCast (vertexDegreeProd G F) 2,
      ← Real.rpow_mul (vertexDegreeProd_nonneg G fun u ↦ (hpos u).le)]
    congr 1
    ring
  simp only [Finset.card_univ, hsqrt, hpow] at hlow hup
  exact ⟨hlow, hup⟩

/-- **Kober-type quadratic bounds for edge topological indices**: for `F(d_u, d_v) > 0` on edges
and `m = |E|`,
`X_{\Sigma, F^2}(G) + m(m - 1) X_{\Pi, F}(G)^{2/m} ≤ X_{\Sigma, F}(G)^2 ≤
(m - 1) X_{\Sigma, F^2}(G) + m X_{\Pi, F}(G)^{2/m}`. -/
theorem kober_edge_index_bounds {F : ℕ → ℕ → ℝ} (hF : ∀ x y, F x y = F y x)
    (hpos : ∀ u v, G.Adj u v → 0 < F (G.degree u) (G.degree v)) :
    G.edgeDegreeSum (fun x y ↦ F x y ^ 2) (fun x y ↦ by rw [hF]) +
        (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - 1) *
          G.edgeDegreeProd F hF ^ (2 / (#G.edgeFinset : ℝ)) ≤
      G.edgeDegreeSum F hF ^ 2 ∧
    G.edgeDegreeSum F hF ^ 2 ≤
      ((#G.edgeFinset : ℝ) - 1) * G.edgeDegreeSum (fun x y ↦ F x y ^ 2) (fun x y ↦ by rw [hF]) +
        (#G.edgeFinset : ℝ) * G.edgeDegreeProd F hF ^ (2 / (#G.edgeFinset : ℝ)) := by
  let w : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ F (G.degree u) (G.degree v), fun _ _ ↦ hF _ _⟩
  have hw_pos : ∀ e ∈ G.edgeFinset, 0 < w e := by
    intro e he
    induction e using Sym2.ind with | _ u v => exact hpos u v (G.mem_edgeFinset.mp he)
  have hlow := kober_le_sq_sum_sqrt G.edgeFinset (a := fun e ↦ w e ^ 2)
    (fun e he ↦ sq_pos_of_pos (hw_pos e he))
  have hup := kober_sq_sum_sqrt_le G.edgeFinset (a := fun e ↦ w e ^ 2)
    (fun e he ↦ sq_pos_of_pos (hw_pos e he))
  have hsqrt : ∑ e ∈ G.edgeFinset, Real.sqrt (w e ^ 2) = G.edgeDegreeSum F hF := by
    rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
    exact Finset.sum_congr rfl fun e he ↦ Real.sqrt_sq (hw_pos e he).le
  have hsum2 : ∑ e ∈ G.edgeFinset, w e ^ 2 =
      G.edgeDegreeSum (fun x y ↦ F x y ^ 2) (fun x y ↦ by rw [hF]) := by
    rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => rfl
  have hpow : (∏ e ∈ G.edgeFinset, w e ^ 2) ^ (1 / (#G.edgeFinset : ℝ)) =
      G.edgeDegreeProd F hF ^ (2 / (#G.edgeFinset : ℝ)) := by
    rw [Finset.prod_pow,
      show ∏ e ∈ G.edgeFinset, w e = G.edgeDegreeProd F hF by rfl,
      ← Real.rpow_natCast (G.edgeDegreeProd F hF) 2,
      ← Real.rpow_mul (G.edgeDegreeProd_nonneg hF fun u v hadj ↦ (hpos u v hadj).le)]
    congr 1
    ring
  simp only [hsqrt, hsum2, hpow] at hlow hup
  exact ⟨hlow, hup⟩

end KoberIndexBounds

section PetrovicIndexBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Petrović linear upper bound for vertex topological indices**: for a finite graph
`G` with `n = |V|` vertices and `F(d_u) ≥ 1` for all `u ∈ V`,
`X_{\Sigma, F}(G) ≤ X_{\Pi, F}(G) + n - 1`. -/
theorem petrovic_vertex_sum_le_prod {F : ℕ → ℝ}
    (hge1 : ∀ u : V, 1 ≤ F (G.degree u)) :
    vertexDegreeSum G F ≤ vertexDegreeProd G F + ((Fintype.card V : ℝ) - 1) := by
  have hpos : ∀ u : V, 0 < F (G.degree u) := fun u ↦ zero_lt_one.trans_le (hge1 u)
  let t : V → ℝ := fun u ↦ Real.log (F (G.degree u))
  have ht_nonneg : ∀ u ∈ (Finset.univ : Finset V), 0 ≤ t u :=
    fun u _ ↦ Real.log_nonneg (hge1 u)
  set S := ∑ u : V, t u
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg ht_nonneg
  have hexp_sum : ∀ u : V, Real.exp (t u) = F (G.degree u) :=
    fun u ↦ Real.exp_log (hpos u)
  have hexp_S : Real.exp S = vertexDegreeProd G F := by
    rw [vertexDegreeProd_eq_exp_vertexDegreeSum_log G hpos, vertexDegreeSum_def]
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have ht0 : ∀ u : V, t u = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg ht_nonneg).mp hS0.symm
      exact fun u ↦ h u (Finset.mem_univ u)
    have hFeq1 : ∀ u : V, F (G.degree u) = 1 := fun u ↦ by
      rw [← hexp_sum u, ht0 u, Real.exp_zero]
    simp [vertexDegreeSum_def, vertexDegreeProd_def, hFeq1]
  · have hpet := unweighted_petrovic_le (Finset.univ : Finset V) (a := S)
      (convexOn_exp.subset (subset_univ _) (convex_Icc 0 S))
      (fun u _ ↦ ⟨ht_nonneg u (Finset.mem_univ u),
        Finset.single_le_sum ht_nonneg (Finset.mem_univ u)⟩)
      hS_pos le_rfl
    simp only [Real.exp_zero, mul_one, Finset.card_univ, hexp_sum,
      ← vertexDegreeSum_def] at hpet
    rw [← show S = ∑ u : V, t u from rfl, hexp_S] at hpet
    exact hpet

/-- **Petrović linear upper bound for edge topological indices**: for a finite graph `G` with
`m = |E|` edges and `F(d_u, d_v) ≥ 1` on all edges,
`X_{\Sigma, F}(G) ≤ X_{\Pi, F}(G) + m - 1`. -/
theorem petrovic_edge_sum_le_prod {F : ℕ → ℕ → ℝ}
    (hF : ∀ x y, F x y = F y x) (hge1 : ∀ u v, G.Adj u v → 1 ≤ F (G.degree u) (G.degree v)) :
    G.edgeDegreeSum F hF ≤ G.edgeDegreeProd F hF + ((#G.edgeFinset : ℝ) - 1) := by
  have hpos : ∀ u v, G.Adj u v → 0 < F (G.degree u) (G.degree v) :=
    fun u v hadj ↦ zero_lt_one.trans_le (hge1 u v hadj)
  let t : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ Real.log (F (G.degree u) (G.degree v)), fun _ _ ↦ by dsimp only; rw [hF]⟩
  have ht_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ t e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact Real.log_nonneg (hge1 u v (G.mem_edgeFinset.mp he))
  set S := ∑ e ∈ G.edgeFinset, t e
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg ht_nonneg
  have hexp_sum : ∑ e ∈ G.edgeFinset, Real.exp (t e) = G.edgeDegreeSum F hF := by
    rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v => exact Real.exp_log (hpos u v (G.mem_edgeFinset.mp he))
  have hexp_S : Real.exp S = G.edgeDegreeProd F hF := by
    rw [edgeDegreeProd_eq_exp_edgeDegreeSum_log G hF hpos, SimpleGraph.edgeDegreeSum_def,
      SimpleGraph.edgeWeightSum_def]
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have ht0 := (Finset.sum_eq_zero_iff_of_nonneg ht_nonneg).mp hS0.symm
    have hFeq1 : ∀ e ∈ G.edgeFinset, Real.exp (t e) = 1 := fun e he ↦ by
      rw [ht0 e he, Real.exp_zero]
    have hsum1 : G.edgeDegreeSum F hF = (#G.edgeFinset : ℝ) := by
      rw [← hexp_sum, Finset.sum_congr rfl hFeq1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hprod1 : G.edgeDegreeProd F hF = 1 := by
      rw [← hexp_S, hS0.symm, Real.exp_zero]
    linarith
  · have hpet := unweighted_petrovic_le G.edgeFinset (a := S)
      (convexOn_exp.subset (subset_univ _) (convex_Icc 0 S))
      (fun e he ↦ ⟨ht_nonneg e he, Finset.single_le_sum ht_nonneg he⟩)
      hS_pos le_rfl
    simp only [Real.exp_zero, mul_one, hexp_sum] at hpet
    rw [← show S = ∑ e ∈ G.edgeFinset, t e from rfl, hexp_S] at hpet
    exact hpet

/-- **Exponential-logarithm lower bound for vertex multiplicative indices**: for `F(d_u) > 0`,
`X_{\Sigma, \ln F}(G) + 1 ≤ X_{\Pi, F}(G)`. -/
theorem petrovic_vertex_prod_ge_sum_log {F : ℕ → ℝ} (hpos : ∀ u : V, 0 < F (G.degree u)) :
    vertexDegreeSum G (fun d ↦ Real.log (F d)) + 1 ≤ vertexDegreeProd G F := by
  rw [vertexDegreeProd_eq_exp_vertexDegreeSum_log G hpos]
  linarith [Real.add_one_le_exp (vertexDegreeSum G (fun d ↦ Real.log (F d)))]

/-- **Exponential-logarithm lower bound for edge multiplicative indices**: for `F(d_u, d_v) > 0`
on edges, `X_{\Sigma, \ln F}(G) + 1 ≤ X_{\Pi, F}(G)`. -/
theorem petrovic_edge_prod_ge_sum_log {F : ℕ → ℕ → ℝ} (hF : ∀ x y, F x y = F y x)
    (hpos : ∀ u v, G.Adj u v → 0 < F (G.degree u) (G.degree v)) :
    G.edgeDegreeSum (fun x y ↦ Real.log (F x y)) (fun x y ↦ by rw [hF]) + 1 ≤
      G.edgeDegreeProd F hF := by
  rw [edgeDegreeProd_eq_exp_edgeDegreeSum_log G hF hpos]
  linarith [Real.add_one_le_exp
    (G.edgeDegreeSum (fun x y ↦ Real.log (F x y)) (fun x y ↦ by rw [hF]))]

end PetrovicIndexBounds

end Papers.arxiv_2306_02511
