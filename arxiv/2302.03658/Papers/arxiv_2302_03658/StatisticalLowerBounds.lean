module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.Model
public import PaperLib.Statistics.LowDegree.Basic
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Statistical Lower Bounds for Planted Bipartite Graph Detection

This module formalizes the information-theoretic impossibility results of `arXiv:2302.03658`
(Section 3, Theorem 1 and eqs. (7) and (9); Section 4.1, lines 889–1015; all declarations inside
`namespace Papers.arxiv_2302_03658`) under standard Lean axioms:

1. **Exact second-moment identity and Cauchy–Schwarz decoupling** for the planted bipartite
   likelihood ratio under `binomialRandomMeasure`.
2. **Hypergeometric conditioning and double-binomial MGF domination** (`doubleBinMGF`).
3. **Pointwise / quadratic-exponential MGF bounds and cross-term monotonicity** closing finite-`n`
   impossibility (`theorem_sparse_finite`).
4. **Asymptotic impossibility and dense / sparse regime reductions** (`theorem_sparse`,
   `dense_impossibility_of_polyLess`, `sparse_impossibility_of_bigO`).

## Main declarations

- `card_inter_plantedBipartiteGraph`, `probNormSq_likelihoodRatio_plantedBipartiteMeasure`,
  `probNormSq_likelihoodRatio_plantedBipartiteMeasure_le_exp`,
  `sq_probNormSq_likelihoodRatio_plantedBipartiteMeasure_le`.
- `doubleBinMGF`, `doubleBinMGF_def`, `doubleBinMGF_eq_integral`, `doubleBinMGF_comm`,
  `bipartiteConfigs_exp_mul_inter_le_doubleBinMGF`,
  `bipartiteConfigs_cross_exp_mul_inter_le_doubleBinMGF`, `doubleBinMGF_lt_two_method1`,
  `doubleBinMGF_lt_two_method2`, `mul_log_one_add_div_monoOn`, `max_plantedGamma_div_le_cross`.
- `probNormSq_likelihoodRatio_plantedBipartiteMeasure_lt_two`, `theorem_sparse_finite`,
  `theorem_sparse`, `plantedGamma_ge_mul_min`, `bernoulliChiSq_le_inv_of_pos_le_lt`,
  `isBigO_bernoulliChiSq_one_of_dense`, `dense_impossibility_of_polyLess`,
  `sparse_impossibility_of_bigO`.

## Source correspondence

`main.tex`:
- Section 3, Theorem 1 (`\label{thm:sparse}`, eqs. (5a)–(5c)) and eqs. (7), (9):
  `probNormSq_likelihoodRatio_plantedBipartiteMeasure_lt_two`, `theorem_sparse_finite`,
  `theorem_sparse`, `dense_impossibility_of_polyLess`, `sparse_impossibility_of_bigO`.
- Section 4.1 (eqs. (18)–(26)): `card_inter_plantedBipartiteGraph`,
  `probNormSq_likelihoodRatio_plantedBipartiteMeasure`,
  `sq_probNormSq_likelihoodRatio_plantedBipartiteMeasure_le`,
  `bipartiteConfigs_exp_mul_inter_le_doubleBinMGF`, `doubleBinMGF_lt_two_method1`,
  `doubleBinMGF_lt_two_method2`, `mul_log_one_add_div_monoOn`.

## Formalization Notes

- **Cross-term bound under `(5b)` (`main.tex` lines 1010–1014)**: `main.tex` applies Method 2
  using a bound only assumed in `(5c)`; we close `(5b)` via Method 1 using
  `mul_log_one_add_div_monoOn` (`max_plantedGamma_div_le_cross`).
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators ProbabilityTheory unitInterval
open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### 1. Exact Second-Moment Identity and Cauchy–Schwarz Decoupling -/

section SecondMoment

/-- Exact edge-intersection cardinality of two planted bipartite graphs on valid configurations:
`|E(K_{R,L}) ∩ E(K_{R',L'})| = |R ∩ R'| * |L ∩ L'| + |R ∩ L'| * |L ∩ R'|`. -/
theorem card_inter_plantedBipartiteGraph {V : Type*} [Fintype V] [DecidableEq V]
    {kR kL : ℕ} {cfg₁ cfg₂ : Finset V × Finset V}
    (h₁ : cfg₁ ∈ bipartiteConfigs V kR kL) (h₂ : cfg₂ ∈ bipartiteConfigs V kR kL) :
    #((plantedBipartiteGraph cfg₁.1 cfg₁.2).edgeFinset ∩
        (plantedBipartiteGraph cfg₂.1 cfg₂.2).edgeFinset) =
      #(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) +
        #(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) := by
  classical
  rcases mem_bipartiteConfigs_iff.mp h₁ with ⟨_, _, hD₁⟩
  rcases mem_bipartiteConfigs_iff.mp h₂ with ⟨_, _, hD₂⟩
  rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_disjSum]
  symm
  refine Finset.card_bij
    (fun x _ ↦ match x with | Sum.inl uv => s(uv.1, uv.2) | Sum.inr uv => s(uv.1, uv.2))
    ?_ ?_ ?_
  · rintro (⟨u, v⟩ | ⟨u, v⟩) hx
    · simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_inter] at hx
      have hne : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hD₁ hx.1.1 (hEq ▸ hx.2.1)
      simp only [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, plantedBipartiteGraph_adj]
      exact ⟨⟨hne, Or.inl ⟨hx.1.1, hx.2.1⟩⟩, ⟨hne, Or.inl ⟨hx.1.2, hx.2.2⟩⟩⟩
    · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_inter] at hx
      have hne : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hD₁ hx.1.1 (hEq ▸ hx.2.1)
      simp only [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, plantedBipartiteGraph_adj]
      exact ⟨⟨hne, Or.inl ⟨hx.1.1, hx.2.1⟩⟩, ⟨hne, Or.inr ⟨hx.1.2, hx.2.2⟩⟩⟩
  · rintro (⟨u₁, v₁⟩ | ⟨u₁, v₁⟩) hx₁ (⟨u₂, v₂⟩ | ⟨u₂, v₂⟩) hx₂ hEq <;> dsimp only at hEq
    · simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_inter] at hx₁ hx₂
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hD₁ hx₁.1.1 (h1 ▸ hx₂.2.1))
    · simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_product,
        Finset.mem_inter] at hx₁ hx₂
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact False.elim (Finset.disjoint_left.mp hD₂ hx₁.1.2 (h1 ▸ hx₂.1.2))
      · exact False.elim (Finset.disjoint_left.mp hD₁ hx₁.1.1 (h1 ▸ hx₂.2.1))
    · simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_product,
        Finset.mem_inter] at hx₁ hx₂
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact False.elim (Finset.disjoint_right.mp hD₂ hx₁.1.2 (h1 ▸ hx₂.1.2))
      · exact False.elim (Finset.disjoint_left.mp hD₁ hx₁.1.1 (h1 ▸ hx₂.2.1))
    · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_inter] at hx₁ hx₂
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hD₁ hx₁.1.1 (h1 ▸ hx₂.2.1))
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_inter, mem_edgeFinset, mem_edgeSet, plantedBipartiteGraph_adj] at he
    rcases he with ⟨⟨_, ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩⟩, ⟨_, ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩⟩⟩
    · exact ⟨Sum.inl (a, b), by simp [ha1, ha2, hb1, hb2], rfl⟩
    · exact ⟨Sum.inr (a, b), by simp [ha1, ha2, hb1, hb2], rfl⟩
    · exact ⟨Sum.inr (b, a), by simp [ha1, ha2, hb1, hb2], Sym2.eq_swap⟩
    · exact ⟨Sum.inl (b, a), by simp [ha1, ha2, hb1, hb2], Sym2.eq_swap⟩

private lemma sum_prod_inhomogeneousWeight_div_binomial {V : Type*} [Fintype V] [DecidableEq V]
    (R₁ L₁ R₂ L₂ : Finset V) (p q : unitInterval) (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ G : SimpleGraph V,
        (inhomogeneousWeight (plantedBipartiteEdgeProb R₁ L₁ p q) G *
          inhomogeneousWeight (plantedBipartiteEdgeProb R₂ L₂ p q) G) /
          (binomialRandomMeasure V q).real {G} =
      (1 + bernoulliChiSq (p : ℝ) (q : ℝ)) ^
        #((plantedBipartiteGraph R₁ L₁).edgeFinset ∩
          (plantedBipartiteGraph R₂ L₂).edgeFinset) := by
  classical
  have hq0 : (q : ℝ) ≠ 0 := hq.1.ne'
  have h1q0 : 1 - (q : ℝ) ≠ 0 := (sub_pos.mpr hq.2).ne'
  let G₁ := plantedBipartiteGraph R₁ L₁
  let G₂ := plantedBipartiteGraph R₂ L₂
  let p₁ := plantedBipartiteEdgeProb R₁ L₁ p q
  let p₂ := plantedBipartiteEdgeProb R₂ L₂ p q
  let a : NonDiagPair V → ℝ := fun e ↦ (p₁ e.1 : ℝ) * (p₂ e.1 : ℝ) / (q : ℝ)
  let b : NonDiagPair V → ℝ := fun e ↦ (1 - (p₁ e.1 : ℝ)) * (1 - (p₂ e.1 : ℝ)) / (1 - (q : ℝ))
  have hGweight : ∀ G : SimpleGraph V,
      (inhomogeneousWeight p₁ G * inhomogeneousWeight p₂ G) /
          (binomialRandomMeasure V q).real {G} =
        ∏ e : NonDiagPair V,
          if e ∈ simpleGraphEquivNonDiagSubset V G then a e else b e := fun G ↦ by
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure,
      inhomogeneousRandomMeasure_real_singleton, inhomogeneousWeight_def, inhomogeneousWeight_def,
      inhomogeneousWeight_def, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_bij (fun e he ↦ ⟨e, mem_nonDiagSym2Finset_iff.mp he⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e _ ↦ ⟨e.1, mem_nonDiagSym2Finset_iff.mpr e.2, rfl⟩) fun e heND ↦ ?_
    have hnd : ¬ e.IsDiag := mem_nonDiagSym2Finset_iff.mp heND
    by_cases he : e ∈ G.edgeSet
    · have he' : (⟨e, hnd⟩ : NonDiagPair V) ∈ simpleGraphEquivNonDiagSubset V G :=
        mem_simpleGraphEquivNonDiagSubset_iff.mpr he
      simp only [he, ↓reduceIte, he', a]
    · have he' : (⟨e, hnd⟩ : NonDiagPair V) ∉ simpleGraphEquivNonDiagSubset V G :=
        fun hmem ↦ he (mem_simpleGraphEquivNonDiagSubset_iff.mp hmem)
      simp only [he, ↓reduceIte, he', b]
  have hSumEquiv :
      (∑ G : SimpleGraph V, (inhomogeneousWeight p₁ G * inhomogeneousWeight p₂ G) /
          (binomialRandomMeasure V q).real {G}) =
        ∑ S ∈ (Finset.univ : Finset (NonDiagPair V)).powerset,
          (∏ e ∈ S, a e) * (∏ e ∈ (Finset.univ : Finset (NonDiagPair V)) \ S, b e) := by
    rw [Finset.sum_congr rfl fun G _ ↦ hGweight G,
      Fintype.sum_equiv (simpleGraphEquivNonDiagSubset V) _
        (fun S : Finset (NonDiagPair V) ↦ ∏ e : NonDiagPair V, if e ∈ S then a e else b e)
        fun _ ↦ rfl]
    simp only [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_ite]
    refine congr_arg₂ (· * ·) (Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl)
      (Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl)
  rw [hSumEquiv, ← Finset.prod_add]
  have hPair : ∀ e : NonDiagPair V,
      a e + b e =
        if e.1 ∈ G₁.edgeSet ∩ G₂.edgeSet then 1 + bernoulliChiSq (p : ℝ) (q : ℝ) else 1 := by
    intro e
    dsimp only [a, b, p₁, p₂, G₁, G₂]
    by_cases he1 : e.1 ∈ (plantedBipartiteGraph R₁ L₁).edgeSet <;>
      by_cases he2 : e.1 ∈ (plantedBipartiteGraph R₂ L₂).edgeSet
    · simp only [Set.mem_inter_iff, he1, he2, and_self, ↓reduceIte,
        plantedBipartiteEdgeProb_of_mem _ _ _ _ he1, plantedBipartiteEdgeProb_of_mem _ _ _ _ he2]
      rw [← bernoulli_second_moment_eq_one_add_chiSq (p : ℝ) hq]; ring
    all_goals
      simp only [Set.mem_inter_iff, he1, he2, and_false, false_and, ↓reduceIte,
        plantedBipartiteEdgeProb_of_mem, plantedBipartiteEdgeProb_of_notMem, not_false_eq_true]
      field_simp [hq0, h1q0]; ring
  simp_rw [hPair, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at he
    simpa only [Finset.mem_inter, mem_edgeFinset] using he
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_inter, mem_edgeFinset] at he
    exact ⟨⟨e, G₁.not_isDiag_of_mem_edgeSet he.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- Exact second-moment identity for the planted bipartite likelihood ratio:
`‖dP_{H₁}/dP_{H₀}‖² = N⁻¹² ∑_{cfg₁, cfg₂} (1 + χ²(p ‖ q))^{|E(K₁) ∩ E(K₂)|}`. -/
theorem probNormSq_likelihoodRatio_plantedBipartiteMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (kR kL : ℕ) (p : unitInterval)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    probNormSq (binomialRandomMeasure V q)
        (likelihoodRatio (binomialRandomMeasure V q) (plantedBipartiteMeasure V kR kL p q)) =
      (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
        ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          (1 + bernoulliChiSq (p : ℝ) (q : ℝ)) ^
            #((plantedBipartiteGraph cfg₁.1 cfg₁.2).edgeFinset ∩
              (plantedBipartiteGraph cfg₂.1 cfg₂.2).edgeFinset) := by
  classical
  let μ₀ := binomialRandomMeasure V q
  let μ₁ := plantedBipartiteMeasure V kR kL p q
  let C := bipartiteConfigs V kR kL
  rw [probNormSq_eq_sum]
  have hterm : ∀ G : SimpleGraph V,
      μ₀.real {G} * (likelihoodRatio μ₀ μ₁ G) ^ 2 =
        (#C : ℝ)⁻¹ ^ 2 * ∑ cfg₁ ∈ C, ∑ cfg₂ ∈ C,
          (inhomogeneousWeight (plantedBipartiteEdgeProb cfg₁.1 cfg₁.2 p q) G *
            inhomogeneousWeight (plantedBipartiteEdgeProb cfg₂.1 cfg₂.2 p q) G) /
            μ₀.real {G} := fun G ↦ by
    have hpos : 0 < μ₀.real {G} := binomialRandomMeasure_real_singleton_pos hq G
    rw [likelihoodRatio_def, show μ₀.real {G} * (μ₁.real {G} / μ₀.real {G}) ^ 2 =
      (μ₁.real {G}) ^ 2 / μ₀.real {G} by field_simp [hpos.ne']]
    rw [show μ₁ = plantedBipartiteMeasure V kR kL p q from rfl,
      plantedBipartiteMeasure_real_singleton]
    simp_rw [fixedPlantedBipartiteMeasure_real_singleton]
    set S : ℝ := ∑ x ∈ bipartiteConfigs V kR kL,
      inhomogeneousWeight (plantedBipartiteEdgeProb x.1 x.2 p q) G
    rw [mul_pow, sq S, Finset.sum_mul, mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun cfg₁ _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_congr rfl fun G _ ↦ hterm G, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cfg₁ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun cfg₂ _ ↦
    sum_prod_inhomogeneousWeight_div_binomial cfg₁.1 cfg₁.2 cfg₂.1 cfg₂.2 p q hq

/-- Exponential upper bound on the planted bipartite likelihood-ratio second moment. -/
theorem probNormSq_likelihoodRatio_plantedBipartiteMeasure_le_exp {V : Type*} [Fintype V]
    [DecidableEq V] (kR kL : ℕ) (p : unitInterval)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    probNormSq (binomialRandomMeasure V q)
        (likelihoodRatio (binomialRandomMeasure V q) (plantedBipartiteMeasure V kR kL p q)) ≤
      (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
        ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          Real.exp (bernoulliChiSq (p : ℝ) (q : ℝ) *
            ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) +
              #(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ)) := by
  rw [probNormSq_likelihoodRatio_plantedBipartiteMeasure kR kL p hq]
  gcongr with cfg₁ hcfg₁ cfg₂ hcfg₂
  have h1 : 0 ≤ 1 + bernoulliChiSq (p : ℝ) (q : ℝ) := by
    linarith [bernoulliChiSq_nonneg (p : ℝ) hq]
  have hexp : 1 + bernoulliChiSq (p : ℝ) (q : ℝ) ≤ Real.exp (bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    linarith [Real.add_one_le_exp (bernoulliChiSq (p : ℝ) (q : ℝ))]
  calc
    (1 + bernoulliChiSq (p : ℝ) (q : ℝ)) ^
        #((plantedBipartiteGraph cfg₁.1 cfg₁.2).edgeFinset ∩
          (plantedBipartiteGraph cfg₂.1 cfg₂.2).edgeFinset)
      ≤ (Real.exp (bernoulliChiSq (p : ℝ) (q : ℝ))) ^ _ := pow_le_pow_left₀ h1 hexp _
    _ = Real.exp (bernoulliChiSq (p : ℝ) (q : ℝ) *
          (#((plantedBipartiteGraph cfg₁.1 cfg₁.2).edgeFinset ∩
            (plantedBipartiteGraph cfg₂.1 cfg₂.2).edgeFinset) : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm]
    _ = _ := by rw [card_inter_plantedBipartiteGraph hcfg₁ hcfg₂]

/-- Cauchy–Schwarz decoupling: the squared second moment is bounded by the product of the
aligned-overlap MGF and the cross-overlap MGF. -/
theorem sq_probNormSq_likelihoodRatio_plantedBipartiteMeasure_le {V : Type*} [Fintype V]
    [DecidableEq V] (kR kL : ℕ) (p : unitInterval)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (probNormSq (binomialRandomMeasure V q)
        (likelihoodRatio (binomialRandomMeasure V q) (plantedBipartiteMeasure V kR kL p q))) ^ 2 ≤
      ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
        ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          Real.exp (2 * bernoulliChiSq (p : ℝ) (q : ℝ) *
            ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ))) *
      ((#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
        ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          Real.exp (2 * bernoulliChiSq (p : ℝ) (q : ℝ) *
            ((#(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ))) := by
  let chi2 := bernoulliChiSq (p : ℝ) (q : ℝ)
  let C := bipartiteConfigs V kR kL
  let f : Finset V × Finset V → Finset V × Finset V → ℝ := fun cfg₁ cfg₂ ↦
    Real.exp (chi2 * ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ))
  let g : Finset V × Finset V → Finset V × Finset V → ℝ := fun cfg₁ cfg₂ ↦
    Real.exp (chi2 * ((#(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ))
  have hle := probNormSq_likelihoodRatio_plantedBipartiteMeasure_le_exp (V := V) kR kL p hq
  have hsq : (probNormSq (binomialRandomMeasure V q)
      (likelihoodRatio (binomialRandomMeasure V q) (plantedBipartiteMeasure V kR kL p q))) ^ 2 ≤
      ((#C : ℝ)⁻¹ ^ 2 * ∑ cfg ∈ C ×ˢ C, f cfg.1 cfg.2 * g cfg.1 cfg.2) ^ 2 := by
    refine pow_le_pow_left₀ (probNormSq_nonneg _ _) (hle.trans_eq ?_) 2
    rw [Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun cfg₁ _ ↦ Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
    dsimp only [f, g, chi2]
    rw [← Real.exp_add]
    congr 1; push_cast; ring
  refine hsq.trans ?_
  rw [mul_pow]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (C ×ˢ C)
    (fun cfg ↦ f cfg.1 cfg.2) (fun cfg ↦ g cfg.1 cfg.2)
  have hf2 : ∑ cfg ∈ C ×ˢ C, (f cfg.1 cfg.2) ^ 2 =
      ∑ cfg₁ ∈ C, ∑ cfg₂ ∈ C,
        Real.exp (2 * chi2 * ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun cfg₁ _ ↦ Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
    dsimp only [f]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg2 : ∑ cfg ∈ C ×ˢ C, (g cfg.1 cfg.2) ^ 2 =
      ∑ cfg₁ ∈ C, ∑ cfg₂ ∈ C,
        Real.exp (2 * chi2 * ((#(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun cfg₁ _ ↦ Finset.sum_congr rfl fun cfg₂ _ ↦ ?_
    dsimp only [g]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hf2, hg2] at hCS
  refine (mul_le_mul_of_nonneg_left hCS (sq_nonneg ((#C : ℝ)⁻¹ ^ 2))).trans_eq ?_
  ring

end SecondMoment

/-! ### 2. Hypergeometric Conditioning and Double-Binomial Domination -/

section DoubleBinomialDomination

/-- Double-binomial moment generating expectation
`E_{X ~ Bin(k₁, r₁), Y ~ Bin(k₂, r₂)}[exp(c * X * Y)]`. -/
noncomputable def doubleBinMGF (k₁ k₂ : ℕ) (r₁ r₂ : unitInterval) (c : ℝ) : ℝ :=
  ∫ x, (∫ y, Real.exp (c * x * y) ∂Bin(ℝ, k₂, r₂)) ∂Bin(ℝ, k₁, r₁)

/-- Definitional expansion of `doubleBinMGF`. -/
theorem doubleBinMGF_def (k₁ k₂ : ℕ) (r₁ r₂ : unitInterval) (c : ℝ) :
    doubleBinMGF k₁ k₂ r₁ r₂ c =
      ∫ x, (∫ y, Real.exp (c * x * y) ∂Bin(ℝ, k₂, r₂)) ∂Bin(ℝ, k₁, r₁) := by rfl

/-- Evaluation of the inner binomial MGF in `doubleBinMGF`. -/
theorem doubleBinMGF_eq_integral (k₁ k₂ : ℕ) (r₁ r₂ : unitInterval) (c : ℝ) :
    doubleBinMGF k₁ k₂ r₁ r₂ c =
      ∫ x, (1 - (r₂ : ℝ) + (r₂ : ℝ) * Real.exp (c * x)) ^ k₂ ∂Bin(ℝ, k₁, r₁) := by
  rw [doubleBinMGF_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact TauCeti.Probability.mgf_id_map_cast_binomial k₂ r₂ (c * x)

/-- Symmetry of `doubleBinMGF` under swapping `(k₁, r₁)` and `(k₂, r₂)`. -/
theorem doubleBinMGF_comm (k₁ k₂ : ℕ) (r₁ r₂ : unitInterval) (c : ℝ) :
    doubleBinMGF k₁ k₂ r₁ r₂ c = doubleBinMGF k₂ k₁ r₂ r₁ c := by
  rw [doubleBinMGF_def, doubleBinMGF_def]
  simp_rw [integral_map_cast_binomial, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show c * (i : ℝ) * (j : ℝ) = c * (j : ℝ) * (i : ℝ) by ring]
  ring

private lemma uniformPowerset_avg_exp_card_inter_le_binomial {V : Type*} [DecidableEq V]
    (s T : Finset V) {m K : ℕ} (hm : m ≤ #s) (hK : K ≤ #s) (hTK : #(T ∩ s) ≤ K)
    {r : unitInterval} (hr : (K : ℝ) / (#s : ℝ) ≤ (r : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (((#s).choose m : ℝ)⁻¹) * ∑ u ∈ s.powersetCard m, Real.exp (t * (#(u ∩ T) : ℝ)) ≤
      ∫ x, Real.exp (t * x) ∂Bin(ℝ, m, r) := by
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  obtain ⟨U, hUsub, hUcard⟩ :=
    Finset.exists_subset_card_eq (show K - #(T ∩ s) ≤ #(s \ (T ∩ s)) by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega)
  let A : Finset V := (T ∩ s) ∪ U
  have hAs : A ⊆ s :=
    Finset.union_subset Finset.inter_subset_right (hUsub.trans Finset.sdiff_subset)
  have hAcard : #A = K := by
    have hDisj : Disjoint (T ∩ s) U :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (hUsub hx2)).2 hx1
    rw [Finset.card_union_of_disjoint hDisj, hUcard]; omega
  have hSumLe :
      (((#s).choose m : ℝ)⁻¹) * ∑ u ∈ s.powersetCard m, Real.exp (t * (#(u ∩ T) : ℝ)) ≤
        (((#s).choose m : ℝ)⁻¹) * ∑ u ∈ s.powersetCard m, Real.exp (t * (#(u ∩ A) : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦ ?_)
      (inv_nonneg.mpr (by positivity))
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ht)
    refine Finset.card_le_card fun x hx ↦ ?_
    rcases Finset.mem_inter.mp hx with ⟨hxu, hxT⟩
    exact Finset.mem_inter.mpr ⟨hxu, Finset.mem_union_left U
      (Finset.mem_inter.mpr ⟨hxT, (Finset.mem_powersetCard.mp hu).1 hxu⟩)⟩
  have hUnif :
      (((#s).choose m : ℝ)⁻¹) * ∑ u ∈ s.powersetCard m, Real.exp (t * (#(u ∩ A) : ℝ)) =
        ∫ u, Real.exp (t * (#(u ∩ A) : ℝ)) ∂(uniformOn (s.powersetCard m : Set (Finset V))) := by
    rw [Finset.integral_uniformOn_finset, Finset.card_powersetCard, smul_eq_mul]
  have hMap :
      (uniformOn (s.powersetCard m : Set (Finset V))).map (fun u ↦ #(u ∩ A)) =
        TauCeti.Probability.hypergeometricMeasure (#s) K m := by
    rw [Finset.map_card_inter_uniformOn_powersetCard, Finset.inter_eq_right.mpr hAs, hAcard]
  have hIntEq :
      ∫ u, Real.exp (t * (#(u ∩ A) : ℝ)) ∂(uniformOn (s.powersetCard m : Set (Finset V))) =
        mgf id ((TauCeti.Probability.hypergeometricMeasure (#s) K m).map
          (Nat.cast : ℕ → ℝ)) t := by
    have hm1 : AEMeasurable (fun u : Finset V ↦ #(u ∩ A))
        (uniformOn (s.powersetCard m : Set (Finset V))) :=
      Finset.aemeasurable_uniformOn_finset _ _
    calc
      ∫ u, Real.exp (t * (#(u ∩ A) : ℝ)) ∂(uniformOn (s.powersetCard m : Set (Finset V)))
        = ∫ k : ℕ, Real.exp (t * (k : ℝ))
            ∂((uniformOn (s.powersetCard m : Set (Finset V))).map (fun u ↦ #(u ∩ A))) := by
            rw [integral_map hm1 Measurable.of_discrete.aestronglyMeasurable]
      _ = ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂(TauCeti.Probability.hypergeometricMeasure (#s) K m) :=
            by rw [hMap]
      _ = mgf id ((TauCeti.Probability.hypergeometricMeasure (#s) K m).map (Nat.cast : ℕ → ℝ))
            t := by
            change _ = ∫ x : ℝ, Real.exp (t * x)
              ∂((TauCeti.Probability.hypergeometricMeasure (#s) K m).map (Nat.cast : ℕ → ℝ))
            rw [integral_map Measurable.of_discrete.aemeasurable
              (by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (t * x))).aestronglyMeasurable]
  let p₀ : unitInterval :=
    ⟨(K : ℝ) / (#s : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)⟩
  have hHG := TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure_le_binomial
    hK hm (p := p₀) rfl t
  have hexp0 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have hBinLe : mgf id Bin(ℝ, m, p₀) t ≤ mgf id Bin(ℝ, m, r) t := by
    rw [TauCeti.Probability.mgf_id_map_cast_binomial,
      TauCeti.Probability.mgf_id_map_cast_binomial]
    refine pow_le_pow_left₀ ?_ ?_ m
    · exact add_nonneg (sub_nonneg.mpr p₀.2.2) (mul_nonneg p₀.2.1 (Real.exp_pos _).le)
    · have hle : (p₀ : ℝ) ≤ (r : ℝ) := hr; nlinarith
  exact hSumLe.trans (hUnif ▸ hIntEq ▸ hHG.trans hBinLe)

private lemma sum_bipartiteConfigs_eq {V : Type*} [Fintype V] [DecidableEq V] (k₁ k₂ : ℕ)
    (f : Finset V → Finset V → ℝ) :
    ∑ cfg ∈ bipartiteConfigs V k₁ k₂, f cfg.1 cfg.2 =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard k₁,
        ∑ B ∈ ((Finset.univ : Finset V) \ A).powersetCard k₂, f A B := by
  let S : Finset ((A : Finset V) × Finset V) :=
    (Finset.univ.powersetCard k₁).sigma fun A ↦ ((Finset.univ : Finset V) \ A).powersetCard k₂
  have hBij : ∑ cfg ∈ bipartiteConfigs V k₁ k₂, f cfg.1 cfg.2 = ∑ x ∈ S, f x.1 x.2 := by
    refine Finset.sum_bij (fun cfg _ ↦ ⟨cfg.1, cfg.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hA, hB, hD⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩, ?_⟩
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hB⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hD hx⟩
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      exact Prod.ext hEq.1 hEq.2
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_powersetCard.mp hx1 with ⟨_, hA⟩
      rcases Finset.mem_powersetCard.mp hx2 with ⟨hSub, hB⟩
      exact ⟨(x.1, x.2), mem_bipartiteConfigs_iff.mpr ⟨hA, hB,
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦ (Finset.mem_sdiff.mp (hSub hv2)).2 hv1⟩, rfl⟩
  rw [hBij, Finset.sum_sigma]

/-- General double-binomial domination for bipartite configuration overlaps. -/
theorem bipartiteConfigs_exp_mul_inter_le_doubleBinMGF {V : Type*} [Fintype V] [DecidableEq V]
    {k₁ k₂ k₃ k₄ : ℕ} (hk3 : 1 ≤ k₃)
    (h21 : 2 * k₁ ≤ Fintype.card V) (h22 : 2 * k₂ ≤ Fintype.card V)
    (h23 : 2 * k₃ ≤ Fintype.card V) (h24 : 2 * k₄ ≤ Fintype.card V)
    {c : ℝ} (hc : 0 ≤ c) :
    (#(bipartiteConfigs V k₁ k₂) : ℝ)⁻¹ * (#(bipartiteConfigs V k₃ k₄) : ℝ)⁻¹ *
        ∑ cfg₁ ∈ bipartiteConfigs V k₁ k₂, ∑ cfg₂ ∈ bipartiteConfigs V k₃ k₄,
          Real.exp (c * ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ)) ≤
      doubleBinMGF k₃ k₄
        ⟨(2 * k₁ : ℝ) / (Fintype.card V : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast h21) (Nat.cast_nonneg _)⟩
        ⟨(2 * k₂ : ℝ) / (Fintype.card V : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast h22) (Nat.cast_nonneg _)⟩
        c := by
  let n := Fintype.card V
  let r₁ : unitInterval := ⟨(2 * k₁ : ℝ) / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast h21) (Nat.cast_nonneg _)⟩
  let r₂ : unitInterval := ⟨(2 * k₂ : ℝ) / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast h22) (Nat.cast_nonneg _)⟩
  suffices (#(bipartiteConfigs V k₁ k₂) : ℝ)⁻¹ * (#(bipartiteConfigs V k₃ k₄) : ℝ)⁻¹ *
      ∑ cfg₁ ∈ bipartiteConfigs V k₁ k₂, ∑ cfg₂ ∈ bipartiteConfigs V k₃ k₄,
        Real.exp (c * ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ)) ≤
      doubleBinMGF k₃ k₄ r₁ r₂ c by simpa [r₁, r₂] using this
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h12 : k₁ + k₂ ≤ n := by omega
  have h34 : k₃ + k₄ ≤ n := by omega
  have hr2 : (k₂ : ℝ) / ((n - k₃ : ℕ) : ℝ) ≤ (r₂ : ℝ) := by
    have hdenPos : (0 : ℝ) < ((n - k₃ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k₃)
    have hn_le : (n : ℝ) ≤ 2 * ((n - k₃ : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : n ≤ 2 * (n - k₃))
    rw [div_le_iff₀ hdenPos]
    change (k₂ : ℝ) ≤ ((2 * k₂ : ℝ) / (n : ℝ)) * ((n - k₃ : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hnPos]
    nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
  have hr1 : (k₁ : ℝ) / (n : ℝ) ≤ (r₁ : ℝ) := by
    change (k₁ : ℝ) / (n : ℝ) ≤ (2 * k₁ : ℝ) / (n : ℝ)
    gcongr; linarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hInnerSum (A₁ B₁ : Finset V) :
      ∑ cfg₂ ∈ bipartiteConfigs V k₃ k₄,
        Real.exp (c * ((#(A₁ ∩ cfg₂.1) * #(B₁ ∩ cfg₂.2) : ℕ) : ℝ)) =
      ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
        ∑ B₂ ∈ ((Finset.univ : Finset V) \ A₂).powersetCard k₄,
          Real.exp (c * ((#(A₁ ∩ A₂) * #(B₁ ∩ B₂) : ℕ) : ℝ)) :=
    sum_bipartiteConfigs_eq k₃ k₄
      (fun A₂ B₂ ↦ Real.exp (c * ((#(A₁ ∩ A₂) * #(B₁ ∩ B₂) : ℕ) : ℝ)))
  rw [sum_bipartiteConfigs_eq k₁ k₂ (fun A₁ B₁ ↦ ∑ cfg₂ ∈ bipartiteConfigs V k₃ k₄,
    Real.exp (c * ((#(A₁ ∩ cfg₂.1) * #(B₁ ∩ cfg₂.2) : ℕ) : ℝ))),
    card_bipartiteConfigs, card_bipartiteConfigs]
  simp_rw [hInnerSum]
  have hInner :
      ∀ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
        ∀ B₁ ∈ ((Finset.univ : Finset V) \ A₁).powersetCard k₂,
          ∀ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
            (((n - k₃).choose k₄ : ℝ)⁻¹) *
                ∑ B₂ ∈ ((Finset.univ : Finset V) \ A₂).powersetCard k₄,
                  Real.exp (c * ((#(A₁ ∩ A₂) * #(B₁ ∩ B₂) : ℕ) : ℝ)) ≤
              ∫ y, Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * y) ∂Bin(ℝ, k₄, r₂) := by
    intro A₁ _ B₁ hB₁ A₂ hA₂
    have hsCard : #((Finset.univ : Finset V) \ A₂) = n - k₃ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        (Finset.mem_powersetCard.mp hA₂).2]
    have hInterLe : #(B₁ ∩ ((Finset.univ : Finset V) \ A₂)) ≤ k₂ :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.mem_powersetCard.mp hB₁).2
    have hBase := uniformPowerset_avg_exp_card_inter_le_binomial
      ((Finset.univ : Finset V) \ A₂) B₁ (m := k₄) (K := k₂) (r := r₂)
      (t := c * (#(A₁ ∩ A₂) : ℝ)) (by omega) (by omega) hInterLe (hsCard ▸ hr2)
      (mul_nonneg hc (Nat.cast_nonneg #(A₁ ∩ A₂)))
    rw [hsCard] at hBase
    refine (le_of_eq ?_).trans hBase
    congr 1; refine Finset.sum_congr rfl fun B₂ _ ↦ ?_
    rw [Finset.inter_comm B₂ B₁]; push_cast; ring_nf
  refine le_trans ?_ (show ((n.choose k₁ : ℝ)⁻¹) * ((n.choose k₃ : ℝ)⁻¹) *
      ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
        ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
          ∫ y, Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * y) ∂Bin(ℝ, k₄, r₂) ≤
      doubleBinMGF k₃ k₄ r₁ r₂ c from ?_)
  · calc
      ((n.choose k₁ * (n - k₁).choose k₂ : ℕ) : ℝ)⁻¹ *
          ((n.choose k₃ * (n - k₃).choose k₄ : ℕ) : ℝ)⁻¹ *
          ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
            ∑ B₁ ∈ ((Finset.univ : Finset V) \ A₁).powersetCard k₂,
              ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                ∑ B₂ ∈ ((Finset.univ : Finset V) \ A₂).powersetCard k₄,
                  Real.exp (c * ((#(A₁ ∩ A₂) * #(B₁ ∩ B₂) : ℕ) : ℝ))
        = (n.choose k₁ : ℝ)⁻¹ * (n.choose k₃ : ℝ)⁻¹ *
            ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
              ((n - k₁).choose k₂ : ℝ)⁻¹ *
                ∑ B₁ ∈ ((Finset.univ : Finset V) \ A₁).powersetCard k₂,
                  ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                    (((n - k₃).choose k₄ : ℝ)⁻¹ *
                      ∑ B₂ ∈ ((Finset.univ : Finset V) \ A₂).powersetCard k₄,
                        Real.exp (c * ((#(A₁ ∩ A₂) * #(B₁ ∩ B₂) : ℕ) : ℝ))) := by
            simp_rw [← Finset.mul_sum]; push_cast; ring
      _ ≤ (n.choose k₁ : ℝ)⁻¹ * (n.choose k₃ : ℝ)⁻¹ *
            ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
              ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                ∫ y, Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * y) ∂Bin(ℝ, k₄, r₂) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A₁ hA₁ ↦ ?_) (by positivity)
          calc
            ((n - k₁).choose k₂ : ℝ)⁻¹ *
                ∑ B₁ ∈ ((Finset.univ : Finset V) \ A₁).powersetCard k₂,
                  ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                    (((n - k₃).choose k₄ : ℝ)⁻¹ *
                      ∑ B₂ ∈ ((Finset.univ : Finset V) \ A₂).powersetCard k₄,
                        Real.exp (c * ((#(A₁ ∩ A₂) * #(B₁ ∩ B₂) : ℕ) : ℝ)))
              ≤ ((n - k₁).choose k₂ : ℝ)⁻¹ *
                  ∑ _B₁ ∈ ((Finset.univ : Finset V) \ A₁).powersetCard k₂,
                    ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                      ∫ y, Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * y) ∂Bin(ℝ, k₄, r₂) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B₁ hB₁ ↦
                    Finset.sum_le_sum fun A₂ hA₂ ↦ hInner A₁ hA₁ B₁ hB₁ A₂ hA₂) (by positivity)
            _ = ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                  ∫ y, Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * y) ∂Bin(ℝ, k₄, r₂) := by
                  rw [Finset.sum_const, Finset.card_powersetCard,
                    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                    (Finset.mem_powersetCard.mp hA₁).2, nsmul_eq_mul, ← mul_assoc,
                    inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne', one_mul]
  simp_rw [integral_map_cast_binomial, smul_eq_mul]
  have hSwap :
      (n.choose k₁ : ℝ)⁻¹ * (n.choose k₃ : ℝ)⁻¹ *
          ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
            ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
              ∑ j ∈ Finset.Iic k₄,
                (k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j) *
                  Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * (j : ℝ)) =
        ∑ j ∈ Finset.Iic k₄,
          ((k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j)) *
            ((n.choose k₁ : ℝ)⁻¹ *
              ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
                ((n.choose k₃ : ℝ)⁻¹ *
                  ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
                    Real.exp (c * (j : ℝ) * (#(A₂ ∩ A₁) : ℝ)))) := by
    trans ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
        ∑ j ∈ Finset.Iic k₄,
          ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
            (n.choose k₁ : ℝ)⁻¹ * (n.choose k₃ : ℝ)⁻¹ *
              ((k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j) *
                Real.exp (c * (#(A₁ ∩ A₂) : ℝ) * (j : ℝ)))
    · simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_congr rfl fun A₂ _ ↦ ?_
      rw [Finset.inter_comm A₁ A₂, mul_right_comm c (#(A₂ ∩ A₁) : ℝ) (j : ℝ)]
      ring
  rw [hSwap, doubleBinMGF_comm, doubleBinMGF_def, integral_map_cast_binomial]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [smul_eq_mul]
  have hw0 : 0 ≤ (k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j) := by
    have h1r : 0 ≤ 1 - (r₂ : ℝ) := sub_nonneg.mpr r₂.2.2; positivity
  have hInner2 : ∀ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
      (n.choose k₃ : ℝ)⁻¹ * ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
          Real.exp (c * (j : ℝ) * (#(A₂ ∩ A₁) : ℝ)) ≤
        ∫ x, Real.exp (c * (j : ℝ) * x) ∂Bin(ℝ, k₃, r₁) := fun A₁ hA₁ ↦ by
    have hInterLe : #(A₁ ∩ (Finset.univ : Finset V)) ≤ k₁ := by
      simp [(Finset.mem_powersetCard.mp hA₁).2]
    simpa [Finset.card_univ] using uniformPowerset_avg_exp_card_inter_le_binomial
      (Finset.univ : Finset V) A₁ (m := k₃) (K := k₁) (r := r₁) (t := c * (j : ℝ))
      (by simpa using (by omega : k₃ ≤ n)) (by simpa using (by omega : k₁ ≤ n))
      hInterLe (by simpa using hr1) (mul_nonneg hc (Nat.cast_nonneg j))
  calc
    (k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j) *
        ((n.choose k₁ : ℝ)⁻¹ * ∑ A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
          ((n.choose k₃ : ℝ)⁻¹ * ∑ A₂ ∈ (Finset.univ : Finset V).powersetCard k₃,
            Real.exp (c * (j : ℝ) * (#(A₂ ∩ A₁) : ℝ))))
      ≤ (k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j) *
          ((n.choose k₁ : ℝ)⁻¹ * ∑ _A₁ ∈ (Finset.univ : Finset V).powersetCard k₁,
            ∫ x, Real.exp (c * (j : ℝ) * x) ∂Bin(ℝ, k₃, r₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun A₁ hA₁ ↦ hInner2 A₁ hA₁) (by positivity)) hw0
    _ = (k₄.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₄ - j) *
          ∫ x, Real.exp (c * (j : ℝ) * x) ∂Bin(ℝ, k₃, r₁) := by
        congr 1
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne', one_mul]

/-- Cross-overlap specialization of `bipartiteConfigs_exp_mul_inter_le_doubleBinMGF`. -/
theorem bipartiteConfigs_cross_exp_mul_inter_le_doubleBinMGF {V : Type*} [Fintype V]
    [DecidableEq V] {kR kL : ℕ} (hkR : 1 ≤ kR)
    (h2R : 2 * kR ≤ Fintype.card V) (h2L : 2 * kL ≤ Fintype.card V) {c : ℝ} (hc : 0 ≤ c) :
    (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
        ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          Real.exp (c * ((#(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ)) ≤
      doubleBinMGF kR kL
        ⟨(2 * kL : ℝ) / (Fintype.card V : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast h2L) (Nat.cast_nonneg _)⟩
        ⟨(2 * kR : ℝ) / (Fintype.card V : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast h2R) (Nat.cast_nonneg _)⟩ c := by
  have hcard : #(bipartiteConfigs V kR kL) = #(bipartiteConfigs V kL kR) :=
    Finset.card_bij (fun cfg _ ↦ (cfg.2, cfg.1))
      (fun cfg h ↦ by rcases mem_bipartiteConfigs_iff.mp h with ⟨a, b, d⟩; simp [a, b, d.symm])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by cases hEq; rfl)
      (fun cfg h ↦ by
        rcases mem_bipartiteConfigs_iff.mp h with ⟨a, b, d⟩
        exact ⟨(cfg.2, cfg.1), by simp [a, b, d.symm], rfl⟩)
  have hsum :
      ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          Real.exp (c * ((#(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ)) =
        ∑ cfg₁ ∈ bipartiteConfigs V kL kR, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
          Real.exp (c * ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ)) :=
    Finset.sum_bij (fun cfg _ ↦ (cfg.2, cfg.1))
      (fun cfg h ↦ by rcases mem_bipartiteConfigs_iff.mp h with ⟨a, b, d⟩; simp [a, b, d.symm])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by cases hEq; rfl)
      (fun cfg h ↦ by
        rcases mem_bipartiteConfigs_iff.mp h with ⟨a, b, d⟩
        exact ⟨(cfg.2, cfg.1), by simp [a, b, d.symm], rfl⟩)
      (fun cfg₁ _ ↦ Finset.sum_congr rfl fun cfg₂ _ ↦ by
        rw [mul_comm #(cfg₁.1 ∩ cfg₂.2) #(cfg₁.2 ∩ cfg₂.1)])
  rw [sq, hsum]; conv_lhs => arg 1; arg 1; rw [hcard]
  exact bipartiteConfigs_exp_mul_inter_le_doubleBinMGF hkR h2L h2R h2R h2L hc

end DoubleBinomialDomination

/-! ### 3. Analytic Bounds and Finite Risk Bound -/

section AnalyticBounds

/-- Pointwise inner-variable truncation bound: if `r₁ * (exp (c * k₂) - 1) ≤ log 2 / k₁`, then
`doubleBinMGF k₁ k₂ r₁ r₂ c < 2`. -/
theorem doubleBinMGF_lt_two_method1 {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (r₁ r₂ : unitInterval)
    {c : ℝ} (hc : 0 ≤ c) (hbound : (r₁ : ℝ) * (Real.exp (c * (k₂ : ℝ)) - 1) ≤ Real.log 2 / k₁) :
    doubleBinMGF k₁ k₂ r₁ r₂ c < 2 := by
  rw [doubleBinMGF_comm, doubleBinMGF_eq_integral]
  have h1r₁ : 0 ≤ 1 - (r₁ : ℝ) := sub_nonneg.mpr r₁.2.2
  have hr0 : 0 ≤ (r₁ : ℝ) := r₁.2.1
  have hbasePos : 0 ≤ 1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (k₂ : ℝ)) :=
    add_nonneg h1r₁ (mul_nonneg hr0 (Real.exp_pos _).le)
  have hstep1 :
      ∫ y, (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * y)) ^ k₁ ∂Bin(ℝ, k₂, r₂) ≤
        (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (k₂ : ℝ))) ^ k₁ := by
    rw [integral_map_cast_binomial]
    have hsum1 : ∑ j ∈ Finset.Iic k₂,
        (k₂.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₂ - j) = 1 := by
      rw [← Nat.range_succ_eq_Iic]
      simpa [add_sub_cancel, mul_comm, mul_left_comm, mul_assoc] using
        (add_pow (r₂ : ℝ) (1 - (r₂ : ℝ)) k₂).symm
    calc
      ∑ j ∈ Finset.Iic k₂, ((k₂.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₂ - j)) •
            (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (j : ℝ))) ^ k₁
        ≤ ∑ j ∈ Finset.Iic k₂, ((k₂.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₂ - j)) *
            (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (k₂ : ℝ))) ^ k₁ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_; rw [smul_eq_mul]
          have h1r₂ : 0 ≤ 1 - (r₂ : ℝ) := sub_nonneg.mpr r₂.2.2
          have hexp : Real.exp (c * (j : ℝ)) ≤ Real.exp (c * (k₂ : ℝ)) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_Iic.mp hj)) hc)
          have hbj : 0 ≤ 1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (j : ℝ)) :=
            add_nonneg h1r₁ (mul_nonneg hr0 (Real.exp_pos _).le)
          have hw0 : 0 ≤ (k₂.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₂ - j) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg r₂.2.1 _)) (pow_nonneg h1r₂ _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbj (by nlinarith) k₁) hw0
      _ = (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (k₂ : ℝ))) ^ k₁ := by
          rw [← Finset.sum_mul, hsum1, one_mul]
  have hk1Pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk1
  have hlt : 1 + Real.log 2 / (k₁ : ℝ) < Real.exp (Real.log 2 / (k₁ : ℝ)) := by
    simpa [add_comm] using Real.add_one_lt_exp (div_pos (Real.log_pos (by norm_num)) hk1Pos).ne'
  calc
    ∫ y, (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * y)) ^ k₁ ∂Bin(ℝ, k₂, r₂)
      ≤ (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (k₂ : ℝ))) ^ k₁ := hstep1
    _ ≤ (1 + Real.log 2 / (k₁ : ℝ)) ^ k₁ := pow_le_pow_left₀ hbasePos (by linarith) k₁
    _ < (Real.exp (Real.log 2 / (k₁ : ℝ))) ^ k₁ :=
        pow_lt_pow_left₀ hlt (by positivity) (by omega)
    _ = 2 := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk1Pos.ne', Real.exp_log (by norm_num)]

/-- Quadratic-exponential MGF bound: if `c * k₂ ≤ 1` and
`r₂ * (exp (2 * k₁ * r₁ * c) - 1) ≤ log 2 / k₂`, then `doubleBinMGF k₁ k₂ r₁ r₂ c < 2`. -/
theorem doubleBinMGF_lt_two_method2 {k₁ k₂ : ℕ} (hk2 : 1 ≤ k₂)
    (r₁ r₂ : unitInterval) {c : ℝ} (hc : 0 ≤ c) (hck2 : c * (k₂ : ℝ) ≤ 1)
    (hbound : (r₂ : ℝ) * (Real.exp (2 * (k₁ : ℝ) * (r₁ : ℝ) * c) - 1) ≤ Real.log 2 / k₂) :
    doubleBinMGF k₁ k₂ r₁ r₂ c < 2 := by
  rw [doubleBinMGF_comm, doubleBinMGF_eq_integral]
  have hstep1 :
      ∫ y, (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * y)) ^ k₁ ∂Bin(ℝ, k₂, r₂) ≤
        ∫ y, Real.exp ((2 * (k₁ : ℝ) * (r₁ : ℝ) * c) * y) ∂Bin(ℝ, k₂, r₂) := by
    rw [integral_map_cast_binomial, integral_map_cast_binomial]
    refine Finset.sum_le_sum fun j hj ↦ ?_; simp only [smul_eq_mul]
    have h1r₂ : 0 ≤ 1 - (r₂ : ℝ) := sub_nonneg.mpr r₂.2.2
    have hw0 : 0 ≤ (k₂.choose j : ℝ) * (r₂ : ℝ) ^ j * (1 - (r₂ : ℝ)) ^ (k₂ - j) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg r₂.2.1 _)) (pow_nonneg h1r₂ _)
    refine mul_le_mul_of_nonneg_left ?_ hw0
    have hjLe : (j : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr (Finset.mem_Iic.mp hj)
    have hcj0 : 0 ≤ c * (j : ℝ) := mul_nonneg hc (Nat.cast_nonneg j)
    have hcj1 : c * (j : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hjLe hc).trans hck2
    have hben := ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi
      (b := 1) (t := 1) (x := c * (j : ℝ)) one_pos zero_le_one hcj1
    have hphi : ProbabilityTheory.bennettPhi 1 ≤ 1 := by
      rw [ProbabilityTheory.bennettPhi_def]; linarith [Real.exp_one_lt_d9]
    have hsq : (c * (j : ℝ)) ^ 2 ≤ c * (j : ℝ) := by nlinarith
    simp only [one_mul, div_one, one_pow] at hben
    have hexp_le : Real.exp (c * (j : ℝ)) - 1 ≤ 2 * (c * (j : ℝ)) := by nlinarith
    have h1r₁ : 0 ≤ 1 - (r₁ : ℝ) := sub_nonneg.mpr r₁.2.2
    have hr0 : 0 ≤ (r₁ : ℝ) := r₁.2.1
    have hbj : 0 ≤ 1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (j : ℝ)) :=
      add_nonneg h1r₁ (mul_nonneg hr0 (Real.exp_pos _).le)
    have hbaseLe : 1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (j : ℝ)) ≤
        Real.exp (2 * (r₁ : ℝ) * c * (j : ℝ)) := by
      have h1 : 1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (j : ℝ)) ≤
          1 + 2 * (r₁ : ℝ) * c * (j : ℝ) := by nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * (r₁ : ℝ) * c * (j : ℝ))])
    calc
      (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * (j : ℝ))) ^ k₁
        ≤ (Real.exp (2 * (r₁ : ℝ) * c * (j : ℝ))) ^ k₁ := pow_le_pow_left₀ hbj hbaseLe k₁
      _ = Real.exp ((2 * (k₁ : ℝ) * (r₁ : ℝ) * c) * (j : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hmgf :
      ∫ y, Real.exp ((2 * (k₁ : ℝ) * (r₁ : ℝ) * c) * y) ∂Bin(ℝ, k₂, r₂) =
        (1 - (r₂ : ℝ) + (r₂ : ℝ) * Real.exp (2 * (k₁ : ℝ) * (r₁ : ℝ) * c)) ^ k₂ := by
    change mgf id Bin(ℝ, k₂, r₂) (2 * (k₁ : ℝ) * (r₁ : ℝ) * c) = _
    exact TauCeti.Probability.mgf_id_map_cast_binomial k₂ r₂ _
  have hk2Pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk2
  have hlt : 1 + Real.log 2 / (k₂ : ℝ) < Real.exp (Real.log 2 / (k₂ : ℝ)) := by
    simpa [add_comm] using Real.add_one_lt_exp (div_pos (Real.log_pos (by norm_num)) hk2Pos).ne'
  have hbasePos : 0 ≤ 1 - (r₂ : ℝ) + (r₂ : ℝ) * Real.exp (2 * (k₁ : ℝ) * (r₁ : ℝ) * c) :=
    add_nonneg (sub_nonneg.mpr r₂.2.2) (mul_nonneg r₂.2.1 (Real.exp_pos _).le)
  calc
    ∫ y, (1 - (r₁ : ℝ) + (r₁ : ℝ) * Real.exp (c * y)) ^ k₁ ∂Bin(ℝ, k₂, r₂)
      ≤ (1 - (r₂ : ℝ) + (r₂ : ℝ) * Real.exp (2 * (k₁ : ℝ) * (r₁ : ℝ) * c)) ^ k₂ :=
        hstep1.trans_eq hmgf
    _ ≤ (1 + Real.log 2 / (k₂ : ℝ)) ^ k₂ := pow_le_pow_left₀ hbasePos (by linarith) k₂
    _ < (Real.exp (Real.log 2 / (k₂ : ℝ))) ^ k₂ :=
        pow_lt_pow_left₀ hlt (by positivity) (by omega)
    _ = 2 := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk2Pos.ne', Real.exp_log (by norm_num)]

/-- Monotonicity of `x ↦ x * log (1 + A / x)` on `(0, ∞)` for `0 < A`. -/
theorem mul_log_one_add_div_monoOn {A x y : ℝ} (hA : 0 < A) (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.log (1 + A / x) ≤ y * Real.log (1 + A / y) := by
  let f : ℝ → ℝ := fun z ↦ z * Real.log (1 + A / z)
  have hMono : StrictMonoOn f (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · refine ContinuousOn.mul continuousOn_id (ContinuousOn.log ?_
        fun z hz ↦ (add_pos one_pos (div_pos hA hz)).ne')
      exact continuousOn_const.add (continuousOn_const.div continuousOn_id fun z hz ↦ hz.ne')
    · intro z hz; rw [interior_Ioi] at hz
      have hz0 : z ≠ 0 := hz.ne'
      have hargPos : 0 < 1 + A / z := add_pos one_pos (div_pos hA hz)
      have hdiv : HasDerivAt (fun w : ℝ ↦ 1 + A / w) (-A / z ^ 2) z := by
        simpa [div_eq_mul_inv, mul_neg, neg_mul] using
          ((hasDerivAt_inv hz0).const_mul A).const_add (1 : ℝ)
      have hmul : HasDerivAt f (1 * Real.log (1 + A / z) + z * ((-A / z ^ 2) / (1 + A / z))) z :=
        (hasDerivAt_id z).mul (hdiv.log hargPos.ne')
      rw [hmul.deriv]
      have hInvNe : (1 + A / z)⁻¹ ≠ 1 := by
        linarith [inv_lt_one_of_one_lt₀ (by linarith [div_pos hA hz] : 1 < 1 + A / z)]
      have hLogLt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hargPos) hInvNe
      rw [Real.log_inv] at hLogLt
      have hSub : z * ((-A / z ^ 2) / (1 + A / z)) = (1 + A / z)⁻¹ - 1 := by
        have hzA : z + A ≠ 0 := by linarith [show 0 < z from hz]
        field_simp [hz0, hargPos.ne', hzA]; ring
      linarith
  exact hMono.monotoneOn hx (lt_of_lt_of_le hx hxy) hxy

/-- Dominating the cross-overlap `plantedGamma` threshold by the aligned `plantedGamma` threshold
via `mul_log_one_add_div_monoOn`. -/
theorem max_plantedGamma_div_le_cross (n kR kL : ℕ) (hn : 1 ≤ n) (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) :
    max (plantedGamma n kR kR / (2 * (kL : ℝ))) (plantedGamma n kL kL / (2 * (kR : ℝ))) ≤
      max (plantedGamma n kR kL / (2 * (kL : ℝ))) (plantedGamma n kR kL / (2 * (kR : ℝ))) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAux : ∀ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b), a ≤ b →
      plantedGamma n a a / (2 * (b : ℝ)) ≤ plantedGamma n a b / (2 * (a : ℝ)) := by
    intro a b ha hb hab
    have haPos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    let A : ℝ := ((n : ℝ) / (a : ℝ)) * (Real.log 2 / 2)
    have hMono := mul_log_one_add_div_monoOn (by positivity : 0 < A) haPos
      (Nat.cast_le.mpr hab : (a : ℝ) ≤ (b : ℝ))
    have h1 : (a : ℝ) * Real.log (1 + A / (a : ℝ)) = (a : ℝ) * plantedGamma n a a := by
      rw [plantedGamma_def]; congr 2; dsimp only [A]; field_simp [haPos.ne']
    have h2 : (b : ℝ) * Real.log (1 + A / (b : ℝ)) = (b : ℝ) * plantedGamma n a b := by
      rw [plantedGamma_def]; congr 2; dsimp only [A]; field_simp [haPos.ne', hbPos.ne']
    rw [h1, h2] at hMono; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rcases le_total kR kL with hRL | hLR
  · have h2 : plantedGamma n kL kL / (2 * (kR : ℝ)) ≤ plantedGamma n kR kL / (2 * (kR : ℝ)) := by
      gcongr; rw [plantedGamma_def, plantedGamma_def]
      exact Real.log_le_log (by positivity) (by gcongr)
    exact max_le ((hAux hkR hkL hRL).trans (le_max_right _ _)) (h2.trans (le_max_right _ _))
  · have h1 : plantedGamma n kR kR / (2 * (kL : ℝ)) ≤ plantedGamma n kR kL / (2 * (kL : ℝ)) := by
      gcongr; rw [plantedGamma_def, plantedGamma_def]
      exact Real.log_le_log (by positivity) (by gcongr)
    have h2 := hAux hkL hkR hLR
    rw [plantedGamma_comm n kL kR] at h2
    exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _))

private lemma exp_plantedGamma_sub_one (n x y : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.exp (plantedGamma n x y) - 1 = ((n : ℝ) / ((x : ℝ) * (y : ℝ))) * (Real.log 2 / 2) := by
  have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hyPos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [plantedGamma_def, Real.exp_log (by positivity)]; ring

private lemma method1_of_gamma {n k₁ k₂ d : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (hd : 1 ≤ d) {r₁ r₂ : unitInterval} (hr1 : (r₁ : ℝ) = (2 * d : ℝ) / (n : ℝ)) {chi2 : ℝ}
    (hchi : 0 ≤ chi2) (hbd : chi2 ≤ plantedGamma n k₁ d / (2 * (k₂ : ℝ))) :
    doubleBinMGF k₁ k₂ r₁ r₂ (2 * chi2) < 2 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk1Pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk1
  have hk2Pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk2
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine doubleBinMGF_lt_two_method1 hk1 r₁ r₂ (by positivity) ?_
  have hexp : Real.exp (2 * chi2 * (k₂ : ℝ)) ≤ Real.exp (plantedGamma n k₁ d) := by
    refine Real.exp_le_exp.mpr ?_; rw [le_div_iff₀ (mul_pos two_pos hk2Pos)] at hbd; linarith
  have hmul : (r₁ : ℝ) * (Real.exp (2 * chi2 * (k₂ : ℝ)) - 1) ≤
      (r₁ : ℝ) * (Real.exp (plantedGamma n k₁ d) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) r₁.2.1
  refine hmul.trans_eq ?_; rw [exp_plantedGamma_sub_one n k₁ d hn hk1 hd, hr1]
  field_simp [hnPos.ne', hk1Pos.ne', hdPos.ne']

private lemma method2_of_gamma {n k₁ k₂ a b : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {r₁ r₂ : unitInterval}
    (hr1 : (r₁ : ℝ) = (2 * a : ℝ) / (n : ℝ)) (hr2 : (r₂ : ℝ) = (2 * b : ℝ) / (n : ℝ))
    {chi2 : ℝ} (hchi : 0 ≤ chi2) (hHalf : chi2 ≤ 1 / (2 * (k₂ : ℝ)))
    (hGam : chi2 ≤ (n : ℝ) * plantedGamma n b k₂ / (8 * (k₁ : ℝ) * (a : ℝ))) :
    doubleBinMGF k₁ k₂ r₁ r₂ (2 * chi2) < 2 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk1Pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk1
  have hk2Pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk2
  have haPos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine doubleBinMGF_lt_two_method2 hk2 r₁ r₂ (by positivity) ?_ ?_
  · rw [le_div_iff₀ (mul_pos two_pos hk2Pos)] at hHalf; linarith
  · have hexp : Real.exp (2 * (k₁ : ℝ) * (r₁ : ℝ) * (2 * chi2)) ≤
        Real.exp (plantedGamma n b k₂) := by
      refine Real.exp_le_exp.mpr ?_
      rw [le_div_iff₀ (by positivity : 0 < 8 * (k₁ : ℝ) * (a : ℝ))] at hGam
      rw [hr1, show 2 * (k₁ : ℝ) * ((2 * a : ℝ) / (n : ℝ)) * (2 * chi2) =
        (8 * (k₁ : ℝ) * (a : ℝ) * chi2) / (n : ℝ) by ring, div_le_iff₀ hnPos]
      linarith
    have hmul : (r₂ : ℝ) * (Real.exp (2 * (k₁ : ℝ) * (r₁ : ℝ) * (2 * chi2)) - 1) ≤
        (r₂ : ℝ) * (Real.exp (plantedGamma n b k₂) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) r₂.2.1
    refine hmul.trans_eq ?_; rw [exp_plantedGamma_sub_one n b k₂ hn hb hk2, hr2]
    field_simp [hnPos.ne', hk2Pos.ne', hbPos.ne']

/-- Core finite-sample second-moment bound (`probNormSq < 2`) on any finite vertex type `V` with
`2 * kR ≤ |V|` and `2 * kL ≤ |V|` under the aligned and cross-overlap `plantedGamma` bounds. -/
theorem probNormSq_likelihoodRatio_plantedBipartiteMeasure_lt_two {V : Type*} [Fintype V]
    [DecidableEq V] {kR kL : ℕ} (hkR : 1 ≤ kR) (hkL : 1 ≤ kL)
    (h2R : 2 * kR ≤ Fintype.card V) (h2L : 2 * kL ≤ Fintype.card V) {p q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h5a : bernoulliChiSq (p : ℝ) (q : ℝ) ≤
      (Fintype.card V : ℝ) * plantedGamma (Fintype.card V) kR kL / (8 * (kR : ℝ) * (kL : ℝ)))
    (h5bc :
      bernoulliChiSq (p : ℝ) (q : ℝ) ≤
        max (plantedGamma (Fintype.card V) kR kR / (2 * (kL : ℝ)))
          (plantedGamma (Fintype.card V) kL kL / (2 * (kR : ℝ))) ∨
      bernoulliChiSq (p : ℝ) (q : ℝ) ≤
        max (min (1 / (2 * (kL : ℝ)))
              ((Fintype.card V : ℝ) * plantedGamma (Fintype.card V) kL kL / (8 * (kR : ℝ) ^ 2)))
            (min (1 / (2 * (kR : ℝ)))
              ((Fintype.card V : ℝ) * plantedGamma (Fintype.card V) kR kR /
                (8 * (kL : ℝ) ^ 2)))) :
    probNormSq (binomialRandomMeasure V q)
        (likelihoodRatio (binomialRandomMeasure V q)
          (plantedBipartiteMeasure V kR kL p q)) < 2 := by
  set n := Fintype.card V
  have hn : 1 ≤ n := by omega
  let chi2 := bernoulliChiSq (p : ℝ) (q : ℝ)
  have hchi : 0 ≤ chi2 := bernoulliChiSq_nonneg (p : ℝ) hq
  let rR : unitInterval := ⟨(2 * kR : ℝ) / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast h2R) (Nat.cast_nonneg _)⟩
  let rL : unitInterval := ⟨(2 * kL : ℝ) / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast h2L) (Nat.cast_nonneg _)⟩
  have hDirectDom := bipartiteConfigs_exp_mul_inter_le_doubleBinMGF
    hkR h2R h2L h2R h2L (show 0 ≤ 2 * chi2 by positivity)
  have hCrossDom := bipartiteConfigs_cross_exp_mul_inter_le_doubleBinMGF hkR h2R h2L
    (show 0 ≤ 2 * chi2 by positivity)
  have hDirectLt2 : doubleBinMGF kR kL rR rL (2 * chi2) < 2 := by
    rcases h5bc with h5b | h5c
    · rcases le_max_iff.mp h5b with h1 | h2
      · exact method1_of_gamma hn hkR hkL hkR (r₁ := rR) (r₂ := rL) rfl hchi h1
      · rw [doubleBinMGF_comm]
        exact method1_of_gamma hn hkL hkR hkL (r₁ := rL) (r₂ := rR) rfl hchi h2
    · rcases le_max_iff.mp h5c with h1 | h2
      · rcases le_min_iff.mp h1 with ⟨hHalf, hGam⟩
        exact method2_of_gamma hn hkR hkL hkR hkL rfl rfl hchi hHalf
          (by simpa only [sq, mul_assoc] using hGam)
      · rcases le_min_iff.mp h2 with ⟨hHalf, hGam⟩
        rw [doubleBinMGF_comm]
        exact method2_of_gamma hn hkL hkR hkL hkR rfl rfl hchi hHalf
          (by simpa only [sq, mul_assoc] using hGam)
  have hCrossLt2 : doubleBinMGF kR kL rL rR (2 * chi2) < 2 := by
    rcases h5bc with h5b | h5c
    · rcases le_max_iff.mp (h5b.trans (max_plantedGamma_div_le_cross n kR kL hn hkR hkL))
        with h1 | h2
      · exact method1_of_gamma hn hkR hkL hkL (r₁ := rL) (r₂ := rR) rfl hchi h1
      · rw [doubleBinMGF_comm]
        exact method1_of_gamma hn hkL hkR hkR (r₁ := rR) (r₂ := rL) rfl hchi
          (by simpa only [plantedGamma_comm] using h2)
    · rcases le_max_iff.mp h5c with h1 | h2
      · exact method2_of_gamma hn hkR hkL hkL hkR rfl rfl hchi (le_min_iff.mp h1).1 h5a
      · rw [doubleBinMGF_comm]
        exact method2_of_gamma hn hkL hkR hkR hkL rfl rfl hchi (le_min_iff.mp h2).1
          (by simpa only [plantedGamma_comm, mul_comm (kR : ℝ) (kL : ℝ), mul_assoc] using h5a)
  have hCS := sq_probNormSq_likelihoodRatio_plantedBipartiteMeasure_le (V := V) kR kL p hq
  set D : ℝ := (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
    ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
      Real.exp (2 * chi2 * ((#(cfg₁.1 ∩ cfg₂.1) * #(cfg₁.2 ∩ cfg₂.2) : ℕ) : ℝ))
  set K : ℝ := (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ ^ 2 *
    ∑ cfg₁ ∈ bipartiteConfigs V kR kL, ∑ cfg₂ ∈ bipartiteConfigs V kR kL,
      Real.exp (2 * chi2 * ((#(cfg₁.1 ∩ cfg₂.2) * #(cfg₁.2 ∩ cfg₂.1) : ℕ) : ℝ))
  have hD0 : 0 ≤ D := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hDlt : D < 2 := by simpa only [D, sq] using hDirectDom.trans_lt hDirectLt2
  have hKlt : K < 2 := hCrossDom.trans_lt hCrossLt2
  have hProdLt : D * K < 4 := by nlinarith
  have h0 : 0 ≤ probNormSq (binomialRandomMeasure V q)
      (likelihoodRatio (binomialRandomMeasure V q) (plantedBipartiteMeasure V kR kL p q)) :=
    probNormSq_nonneg _ _
  nlinarith [hCS, hProdLt]

/-- Non-asymptotic finite-`n` statistical impossibility bound: for `1 ≤ kR, kL`, `2 * kR ≤ n`,
`2 * kL ≤ n`, and `q ∈ (0, 1)`, under the aligned and cross-overlap `plantedGamma` thresholds on
`bernoulliChiSq`, the optimal testing risk strictly exceeds `1 / 2`. -/
theorem theorem_sparse_finite {n kR kL : ℕ} (hkR : 1 ≤ kR) (hkL : 1 ≤ kL)
    (h2R : 2 * kR ≤ n) (h2L : 2 * kL ≤ n) {p q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h5a : bernoulliChiSq (p : ℝ) (q : ℝ) ≤
      (n : ℝ) * plantedGamma n kR kL / (8 * (kR : ℝ) * (kL : ℝ)))
    (h5bc :
      bernoulliChiSq (p : ℝ) (q : ℝ) ≤
        max (plantedGamma n kR kR / (2 * (kL : ℝ))) (plantedGamma n kL kL / (2 * (kR : ℝ))) ∨
      bernoulliChiSq (p : ℝ) (q : ℝ) ≤
        max (min (1 / (2 * (kL : ℝ)))
              ((n : ℝ) * plantedGamma n kL kL / (8 * (kR : ℝ) ^ 2)))
            (min (1 / (2 * (kR : ℝ)))
              ((n : ℝ) * plantedGamma n kR kR / (8 * (kL : ℝ) ^ 2)))) :
    (1 / 2 : ℝ) <
      optimalTestRisk (binomialRandomMeasure (Fin n) q)
        (plantedBipartiteMeasure (Fin n) kR kL p q) := by
  have _ := isProbabilityMeasure_plantedBipartiteMeasure
    (V := Fin n) (by simp; omega : kR + kL ≤ Fintype.card (Fin n)) p q
  refine half_lt_optimalTestRisk_of_probNormSq_lt_two
    (fun G ↦ binomialRandomMeasure_real_singleton_pos hq G) ?_
  simpa using probNormSq_likelihoodRatio_plantedBipartiteMeasure_lt_two
    (V := Fin n) hkR hkL (by simpa using h2R) (by simpa using h2L) hq
    (by simpa using h5a) (by simpa using h5bc)

end AnalyticBounds

/-! ### 4. Asymptotic Statistical Lower Bound and Dense / Sparse Simplifications -/

section AsymptoticsAndRegimes

/-- Asymptotic statistical lower bound: under `kR + kL = o(n)` and eventual `plantedGamma` upper
bounds on `bernoulliChiSq`, the optimal testing risk eventually strictly exceeds `1 / 2` and
strong detection is impossible. -/
theorem theorem_sparse {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h5a : ∀ᶠ n in Filter.atTop, bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
      (n : ℝ) * plantedGamma n (kR n) (kL n) / (8 * (kR n : ℝ) * (kL n : ℝ)))
    (h5bc : ∀ᶠ n in Filter.atTop,
      bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
        max (plantedGamma n (kR n) (kR n) / (2 * (kL n : ℝ)))
          (plantedGamma n (kL n) (kL n) / (2 * (kR n : ℝ))) ∨
      bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
        max (min (1 / (2 * (kL n : ℝ)))
              ((n : ℝ) * plantedGamma n (kL n) (kL n) / (8 * (kR n : ℝ) ^ 2)))
            (min (1 / (2 * (kR n : ℝ)))
              ((n : ℝ) * plantedGamma n (kR n) (kR n) / (8 * (kL n : ℝ) ^ 2)))) :
    (∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) <
        optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
      StrongDetectionImpossible
        (fun n ↦ binomialRandomMeasure (Fin n) (q n))
        (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  have hHalfK : ∀ᶠ n in Filter.atTop, 2 * kR n ≤ n ∧ 2 * kL n ≤ n := by
    have hBound := (Asymptotics.isLittleO_iff.mp hSmall) (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hBound] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (kR n + kL n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
    have hnNat : 2 * (kR n + kL n) ≤ n := by
      exact_mod_cast (by linarith : 2 * ((kR n : ℝ) + (kL n : ℝ)) ≤ (n : ℝ))
    omega
  have hHalf : ∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) <
        optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
    filter_upwards [hkPos, hHalfK, hq, h5a, h5bc] with n ⟨hkR, hkL⟩ ⟨h2R, h2L⟩ hqn h5an h5bcn
    exact theorem_sparse_finite hkR hkL h2R h2L hqn h5an h5bcn
  have hProbPlanted : ∀ᶠ n in Filter.atTop,
      IsProbabilityMeasure (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
    filter_upwards [hHalfK] with n ⟨h2R, h2L⟩
    exact isProbabilityMeasure_plantedBipartiteMeasure (by simp; omega) (p n) (q n)
  exact ⟨hHalf, strongDetectionImpossible_of_eventually_half_lt_optimalTestRisk
    (Filter.Eventually.of_forall fun _ ↦ inferInstance) hProbPlanted hHalf⟩

/-- Uniform linear-and-constant lower bound on `plantedGamma`:
`(log 2 / 4) * min 1 (n / (x * y)) ≤ plantedGamma n x y`. -/
theorem plantedGamma_ge_mul_min (n x y : ℕ) :
    (Real.log 2 / 4) * min (1 : ℝ) ((n : ℝ) / ((x : ℝ) * (y : ℝ))) ≤ plantedGamma n x y := by
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2Lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  let m : ℝ := min (1 : ℝ) ((n : ℝ) / ((x : ℝ) * (y : ℝ)))
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmU : m ≤ (n : ℝ) / ((x : ℝ) * (y : ℝ)) := min_le_right _ _
  let t : ℝ := m * (Real.log 2 / 2)
  have ht0 : 0 ≤ t := mul_nonneg hm0 (by positivity)
  have ht1 : t ≤ 1 := by dsimp only [t]; nlinarith
  have hGam : Real.log (1 + t) ≤ plantedGamma n x y := by
    rw [plantedGamma_def]
    refine Real.log_le_log (by linarith) ?_
    dsimp only [t]
    gcongr
  have hLogLow : t / 2 ≤ Real.log (1 + t) := by
    have hInv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + t))
    rw [Real.log_inv] at hInv
    have h1 : t / (1 + t) ≤ Real.log (1 + t) := by
      have hEq : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring
      linarith
    exact (div_le_div_of_nonneg_left ht0 (by linarith) (by linarith)).trans h1
  calc
    (Real.log 2 / 4) * m = t / 2 := by dsimp only [t]; ring
    _ ≤ Real.log (1 + t) := hLogLow
    _ ≤ plantedGamma n x y := hGam

/-- Dense regime `χ²` bound: if `0 < q₀ ≤ q < p ≤ 1`, then `χ²(p ‖ q) ≤ 1 / q₀`. -/
theorem bernoulliChiSq_le_inv_of_pos_le_lt {p q : unitInterval} {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hle : q₀ ≤ (q : ℝ)) (hlt : (q : ℝ) < (p : ℝ)) :
    bernoulliChiSq (p : ℝ) (q : ℝ) ≤ 1 / q₀ := by
  have h1qPos : 0 < 1 - (q : ℝ) := sub_pos.mpr (lt_of_lt_of_le hlt p.2.2)
  have hqPos : 0 < (q : ℝ) := lt_of_lt_of_le hq₀ hle
  have hDiff : (p : ℝ) - (q : ℝ) ≤ 1 - (q : ℝ) := sub_le_sub_right p.2.2 _
  have hDiffPos : 0 ≤ (p : ℝ) - (q : ℝ) := sub_nonneg.mpr hlt.le
  rw [bernoulliChiSq_def]
  calc
    ((p : ℝ) - (q : ℝ)) ^ 2 / ((q : ℝ) * (1 - (q : ℝ)))
      ≤ (1 - (q : ℝ)) ^ 2 / ((q : ℝ) * (1 - (q : ℝ))) := by gcongr
    _ = (1 - (q : ℝ)) / (q : ℝ) := by field_simp [hqPos.ne', h1qPos.ne']
    _ ≤ 1 / q₀ := div_le_div₀ zero_le_one (by linarith [q.2.1]) hq₀ hle

/-- In the dense regime (`q₀ ≤ q n < p n`), `χ²(p_n ‖ q_n) = O(1)`. -/
theorem isBigO_bernoulliChiSq_one_of_dense {p q : ℕ → unitInterval} {q₀ : ℝ} (hq₀ : 0 < q₀)
    (hDense : ∀ᶠ n in Filter.atTop, q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) < (p n : ℝ)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / q₀, ?_⟩
  filter_upwards [hDense] with n ⟨hle, hlt⟩
  have hq : (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hq₀ hle, lt_of_lt_of_le hlt (p n).2.2⟩
  have hle' := bernoulliChiSq_le_inv_of_pos_le_lt hq₀ hle hlt
  rwa [Real.norm_eq_abs, abs_of_nonneg (bernoulliChiSq_nonneg _ hq),
    Real.norm_eq_abs, abs_one, mul_one]

/-- Dense-regime impossibility criterion: for every polynomial gap `ε > 0` and uniform `χ²`-bound
`M > 0`, there exists `c₀ > 0` depending only on `(ε, M)` such that whenever
`max(kR^2, kL^2) = O(n^(1 - ε))`, `χ²(p_n ‖ q_n) ≤ M` eventually, and `min(kR, kL) ≤ c₀ * log n`
eventually, `1 / 2 < optimalTestRisk` holds eventually and strong detection is impossible. -/
theorem dense_impossibility_of_polyLess {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ c₀ > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))
        (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) →
      (∀ᶠ n in Filter.atTop, bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤ M) →
      (∀ᶠ n in Filter.atTop, (min (kR n) (kL n) : ℝ) ≤ c₀ * Real.log (n : ℝ)) →
      (∀ᶠ n in Filter.atTop,
        (1 / 2 : ℝ) <
          optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
            (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
        StrongDetectionImpossible
          (fun n ↦ binomialRandomMeasure (Fin n) (q n))
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  let c₀ : ℝ := ε' / (4 * M)
  refine ⟨c₀, by positivity, fun {kR kL p q} hkPos hq hO hChiBound hMinLog ↦ ?_⟩
  rcases Asymptotics.isBigO_iff'.mp hO with ⟨C₁, hC₁, hKBound⟩
  have hKPow : ∀ᶠ n in Filter.atTop,
      max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) ≤ C₁ * (n : ℝ) ^ (1 - ε') := by
    filter_upwards [hKBound, Filter.eventually_ge_atTop 1] with n hn hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)),
      abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] at hn
    have hrpow : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - ε') :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (sub_le_sub_left (min_le_left _ _) 1)
    exact hn.trans (by gcongr)
  have hMaxSqFn : ∀ n, max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) =
      (max (kR n : ℝ) (kL n : ℝ)) ^ 2 := fun n ↦ by
    rcases le_total (kR n : ℝ) (kL n : ℝ) with h | h
    · rw [max_eq_right h, max_eq_right (sq_le_sq' (by linarith) h)]
    · rw [max_eq_left h, max_eq_left (sq_le_sq' (by linarith) h)]
  have hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hTend : Filter.Tendsto (fun n : ℕ ↦ C₁ * (n : ℝ) ^ (-ε')) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hε').comp tendsto_natCast_atTop_atTop).const_mul C₁
    filter_upwards [hKPow, Filter.eventually_ge_atTop 1,
      hTend.eventually (Metric.ball_mem_nhds 0 (show 0 < (δ / 2) ^ 2 by positivity))]
      with n hnK hn1 hBall
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hBall
    have hMaxSq : (max (kR n : ℝ) (kL n : ℝ)) ^ 2 ≤ (δ / 2 * (n : ℝ)) ^ 2 := by
      calc
        (max (kR n : ℝ) (kL n : ℝ)) ^ 2
          = max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) := (hMaxSqFn n).symm
        _ ≤ C₁ * (n : ℝ) ^ (1 - ε') := hnK
        _ = (C₁ * (n : ℝ) ^ (-ε')) * (n : ℝ) := by
            rw [sub_eq_add_neg, Real.rpow_add hnPos, Real.rpow_one]; ring
        _ ≤ (δ / 2) ^ 2 * (n : ℝ) := by gcongr
        _ ≤ (δ / 2) ^ 2 * (n : ℝ) ^ 2 := by
            gcongr; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
        _ = (δ / 2 * (n : ℝ)) ^ 2 := by ring
    have hMaxLe : max (kR n : ℝ) (kL n : ℝ) ≤ δ / 2 * (n : ℝ) := by
      nlinarith [show 0 ≤ max (kR n : ℝ) (kL n : ℝ) by positivity,
        show 0 ≤ δ / 2 * (n : ℝ) by positivity]
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (kR n + kL n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
      (show (kR n : ℝ) + (kL n : ℝ) ≤ δ * (n : ℝ) by
        linarith [le_max_left (kR n : ℝ) (kL n : ℝ), le_max_right (kR n : ℝ) (kL n : ℝ)])
  have h5a : ∀ᶠ n in Filter.atTop, bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
      (n : ℝ) * plantedGamma n (kR n) (kL n) / (8 * (kR n : ℝ) * (kL n : ℝ)) := by
    have hTend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε') Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε').comp tendsto_natCast_atTop_atTop
    have hcGam : 0 < Real.log (1 + Real.log 2 / 2) :=
      Real.log_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    filter_upwards [hkPos, hKPow, hChiBound, Filter.eventually_ge_atTop 1,
      hTend.eventually_ge_atTop (max C₁ (8 * C₁ * M / Real.log (1 + Real.log 2 / 2)))]
      with n ⟨hkR, hkL⟩ hnK hChiLeM hn1 hBig
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hRpowPos : 0 < (n : ℝ) ^ ε' := Real.rpow_pos_of_pos hnPos ε'
    have hProdLeMax : (kR n : ℝ) * (kL n : ℝ) ≤ C₁ * ((n : ℝ) / (n : ℝ) ^ ε') := by
      have hRL : (kR n : ℝ) * (kL n : ℝ) ≤ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) := by
        rw [hMaxSqFn]
        exact (mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _)
          (by positivity)).trans_eq (sq _).symm
      refine hRL.trans (hnK.trans_eq ?_)
      rw [sub_eq_add_neg, Real.rpow_add hnPos, Real.rpow_neg hnPos.le, Real.rpow_one,
        div_eq_mul_inv]
    have hn_ge_prod : (kR n : ℝ) * (kL n : ℝ) ≤ (n : ℝ) := by
      have hCdiv : C₁ / (n : ℝ) ^ ε' ≤ 1 :=
        (div_le_one hRpowPos).mpr ((le_max_left _ _).trans hBig)
      have hEq : C₁ * ((n : ℝ) / (n : ℝ) ^ ε') = (C₁ / (n : ℝ) ^ ε') * (n : ℝ) := by ring
      rw [hEq] at hProdLeMax; exact hProdLeMax.trans (by nlinarith)
    have hGamLow : Real.log (1 + Real.log 2 / 2) ≤ plantedGamma n (kR n) (kL n) := by
      rw [plantedGamma_def]
      refine Real.log_le_log (by positivity) ?_
      have h1div : 1 ≤ (n : ℝ) / ((kR n : ℝ) * (kL n : ℝ)) :=
        (one_le_div (by positivity : 0 < (kR n : ℝ) * (kL n : ℝ))).mpr hn_ge_prod
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith [mul_le_mul_of_nonneg_right h1div (by positivity : 0 ≤ Real.log 2 / 2)]
    have hRatio :
        M / Real.log (1 + Real.log 2 / 2) ≤ (n : ℝ) / (8 * (kR n : ℝ) * (kL n : ℝ)) := by
      have hBig2 := (le_max_right _ _).trans hBig
      rw [div_le_iff₀ hcGam] at hBig2
      have hStep : M / Real.log (1 + Real.log 2 / 2) ≤ (n : ℝ) ^ ε' / (8 * C₁) := by
        rw [div_le_div_iff₀ hcGam (by positivity)]; linarith
      refine hStep.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity : 0 < 8 * (kR n : ℝ) * (kL n : ℝ))]
      calc
        (n : ℝ) ^ ε' * (8 * (kR n : ℝ) * (kL n : ℝ))
          = 8 * (n : ℝ) ^ ε' * ((kR n : ℝ) * (kL n : ℝ)) := by ring
        _ ≤ 8 * (n : ℝ) ^ ε' * (C₁ * ((n : ℝ) / (n : ℝ) ^ ε')) := by gcongr
        _ = (n : ℝ) * (8 * C₁) := by field_simp [hRpowPos.ne']
    calc
      bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤ M := hChiLeM
      _ = M / Real.log (1 + Real.log 2 / 2) * Real.log (1 + Real.log 2 / 2) :=
          (div_mul_cancel₀ M hcGam.ne').symm
      _ ≤ ((n : ℝ) / (8 * (kR n : ℝ) * (kL n : ℝ))) * plantedGamma n (kR n) (kL n) :=
          mul_le_mul hRatio hGamLow hcGam.le (by positivity)
      _ = (n : ℝ) * plantedGamma n (kR n) (kL n) / (8 * (kR n : ℝ) * (kL n : ℝ)) := by ring
  have h5b : ∀ᶠ n in Filter.atTop,
      bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
        max (plantedGamma n (kR n) (kR n) / (2 * (kL n : ℝ)))
          (plantedGamma n (kL n) (kL n) / (2 * (kR n : ℝ))) := by
    have hTend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε' / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (half_pos hε')).comp tendsto_natCast_atTop_atTop
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hkPos, hKPow, hChiBound, hMinLog, Filter.eventually_ge_atTop 2,
      hTend.eventually_ge_atTop (2 * C₁ / Real.log 2)]
      with n ⟨hkR, hkL⟩ hnK hChiLeM hMin hn2 hBig
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hTermGe : (n : ℝ) ^ (ε' / 2) ≤
        1 + ((n : ℝ) / (max (kR n : ℝ) (kL n : ℝ)) ^ 2) * (Real.log 2 / 2) := by
      have hHalfPos : 0 < (n : ℝ) ^ (ε' / 2) := Real.rpow_pos_of_pos hnPos (ε' / 2)
      have hProd : (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (ε' / 2) = (n : ℝ) ^ ε' := by
        rw [← Real.rpow_add hnPos, add_halves]
      have hPowRel : (n : ℝ) / (n : ℝ) ^ (1 - ε') = (n : ℝ) ^ ε' := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hnPos _).ne', ← Real.rpow_add hnPos,
          add_sub_cancel, Real.rpow_one]
      have h1 : (n : ℝ) ^ (ε' / 2) ≤ (n : ℝ) ^ ε' * (Real.log 2 / (2 * C₁)) := by
        rw [← hProd, mul_assoc]
        refine le_mul_of_one_le_right hHalfPos.le ?_
        rw [← div_le_iff₀ (by positivity : 0 < Real.log 2 / (2 * C₁)), one_div, inv_div]
        exact hBig
      have hMaxK2 : (max (kR n : ℝ) (kL n : ℝ)) ^ 2 ≤ C₁ * (n : ℝ) ^ (1 - ε') := by
        rw [← hMaxSqFn]; exact hnK
      have h2 : (n : ℝ) ^ ε' * (Real.log 2 / (2 * C₁)) ≤
          ((n : ℝ) / (max (kR n : ℝ) (kL n : ℝ)) ^ 2) * (Real.log 2 / 2) := by
        rw [← hPowRel]
        calc
          ((n : ℝ) / (n : ℝ) ^ (1 - ε')) * (Real.log 2 / (2 * C₁))
            = ((n : ℝ) / (C₁ * (n : ℝ) ^ (1 - ε'))) * (Real.log 2 / 2) := by
                field_simp [hC₁.ne']
          _ ≤ ((n : ℝ) / (max (kR n : ℝ) (kL n : ℝ)) ^ 2) * (Real.log 2 / 2) := by gcongr
      linarith [h1.trans h2]
    have hGamLog : (ε' / 2) * Real.log (n : ℝ) ≤
        Real.log (1 + ((n : ℝ) / (max (kR n : ℝ) (kL n : ℝ)) ^ 2) * (Real.log 2 / 2)) := by
      rw [← Real.log_rpow hnPos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hnPos _) hTermGe
    have hMinPos : 0 < (min (kR n) (kL n) : ℝ) := by
      exact_mod_cast (lt_min hkR hkL : 0 < min (kR n) (kL n))
    have hBranch : M ≤ Real.log (1 + ((n : ℝ) / (max (kR n : ℝ) (kL n : ℝ)) ^ 2) *
        (Real.log 2 / 2)) / (2 * (min (kR n) (kL n) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        M * (2 * (min (kR n) (kL n) : ℝ)) ≤ M * (2 * (c₀ * Real.log (n : ℝ))) := by gcongr
        _ = (ε' / 2) * Real.log (n : ℝ) := by dsimp only [c₀]; field_simp [hM.ne']; ring
        _ ≤ _ := hGamLog
    refine hChiLeM.trans (hBranch.trans ?_)
    rcases le_total (kR n) (kL n) with hRL | hLR
    · rw [max_eq_right (by exact_mod_cast hRL : (kR n : ℝ) ≤ (kL n : ℝ)),
        min_eq_left (by exact_mod_cast hRL : (kR n : ℝ) ≤ (kL n : ℝ)), sq, ← plantedGamma_def]
      exact le_max_right _ _
    · rw [max_eq_left (by exact_mod_cast hLR : (kL n : ℝ) ≤ (kR n : ℝ)),
        min_eq_right (by exact_mod_cast hLR : (kL n : ℝ) ≤ (kR n : ℝ)), sq, ← plantedGamma_def]
      exact le_max_left _ _
  exact theorem_sparse hkPos hSmall hq h5a (h5b.mono fun _ h ↦ Or.inl h)

private lemma sparse_branch_le {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc₀Half : Real.log 2 / 32 ≤ 1 / 2) :
    (Real.log 2 / 32) * min (1 / (a : ℝ))
        (min ((n : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ((n : ℝ) / (b : ℝ) ^ 2)) ≤
      min (1 / (2 * (a : ℝ))) ((n : ℝ) * plantedGamma n a a / (8 * (b : ℝ) ^ 2)) := by
  have haPos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc₀ : 0 ≤ Real.log 2 / 32 := div_nonneg (Real.log_pos (by norm_num)).le (by norm_num)
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₀).trans ?_
    calc
      (Real.log 2 / 32) * (1 / (a : ℝ)) ≤ (1 / 2) * (1 / (a : ℝ)) :=
        mul_le_mul_of_nonneg_right hc₀Half (by positivity)
      _ = 1 / (2 * (a : ℝ)) := by ring
  · have hGam := plantedGamma_ge_mul_min n a a
    have hBound : (Real.log 2 / 32) * min ((n : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2))
        ((n : ℝ) / (b : ℝ) ^ 2) ≤
        ((n : ℝ) / (8 * (b : ℝ) ^ 2)) *
          ((Real.log 2 / 4) * min (1 : ℝ) ((n : ℝ) / ((a : ℝ) * (a : ℝ)))) := by
      rcases le_total (1 : ℝ) ((n : ℝ) / ((a : ℝ) * (a : ℝ))) with hU | hU
      · rw [min_eq_left hU, mul_one]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀).trans_eq ?_
        ring
      · rw [min_eq_right hU]
        refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₀).trans_eq ?_
        field_simp [haPos.ne', hbPos.ne']; ring
    calc
      (Real.log 2 / 32) * min (1 / (a : ℝ))
          (min ((n : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ((n : ℝ) / (b : ℝ) ^ 2))
        ≤ (Real.log 2 / 32) * min ((n : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2))
            ((n : ℝ) / (b : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀
      _ ≤ ((n : ℝ) / (8 * (b : ℝ) ^ 2)) *
            ((Real.log 2 / 4) * min (1 : ℝ) ((n : ℝ) / ((a : ℝ) * (a : ℝ)))) := hBound
      _ ≤ ((n : ℝ) / (8 * (b : ℝ) ^ 2)) * plantedGamma n a a := by gcongr
      _ = (n : ℝ) * plantedGamma n a a / (8 * (b : ℝ) ^ 2) := by ring

/-- Sparse-regime impossibility criterion: there exists an absolute constant `c₀ > 0` such that
`χ²(p_n ‖ q_n) ≤ c₀ * min (1 / (kR ⊓ kL)) (min (n^2 / (kR^2 kL^2)) (n / (kR ⊔ kL)^2))`
eventually implies `1 / 2 < optimalTestRisk` and impossibility of strong detection. -/
theorem sparse_impossibility_of_bigO :
    ∃ c₀ > (0 : ℝ), ∀ {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval},
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) →
      (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)) →
      (∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) →
      (∀ᶠ n in Filter.atTop, bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
        c₀ * min (1 / (min (kR n) (kL n) : ℝ))
          (min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
            ((n : ℝ) / ((max (kR n) (kL n) : ℝ) ^ 2)))) →
      (∀ᶠ n in Filter.atTop,
        (1 / 2 : ℝ) <
          optimalTestRisk (binomialRandomMeasure (Fin n) (q n))
            (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n))) ∧
        StrongDetectionImpossible
          (fun n ↦ binomialRandomMeasure (Fin n) (q n))
          (fun n ↦ plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) := by
  let c₀ : ℝ := Real.log 2 / 32
  have hc₀ : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc₀Half : c₀ ≤ 1 / 2 := by
    have hlog2 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
    dsimp only [c₀]; linarith
  refine ⟨c₀, hc₀, fun {kR kL p q} hkPos hSmall hq hChi ↦ ?_⟩
  have hLeN : ∀ᶠ n in Filter.atTop, kR n + kL n ≤ n := by
    have hBound := (Asymptotics.isLittleO_iff.mp hSmall) (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hBound] with n hn
    simp only [one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (kR n + kL n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
    exact_mod_cast hn
  have h5a : ∀ᶠ n in Filter.atTop, bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
      (n : ℝ) * plantedGamma n (kR n) (kL n) / (8 * (kR n : ℝ) * (kL n : ℝ)) := by
    filter_upwards [hkPos, hLeN, hChi] with n ⟨hkR, hkL⟩ hkn hcn
    have hkRPos : (0 : ℝ) < (kR n : ℝ) := by exact_mod_cast hkR
    have hkLPos : (0 : ℝ) < (kL n : ℝ) := by exact_mod_cast hkL
    have hMinLe : 1 / min (kR n : ℝ) (kL n : ℝ) ≤ (n : ℝ) / ((kR n : ℝ) * (kL n : ℝ)) := by
      rcases le_total (kR n) (kL n) with hRL | hLR
      · rw [min_eq_left (by exact_mod_cast hRL : (kR n : ℝ) ≤ (kL n : ℝ)),
          div_le_div_iff₀ hkRPos (by positivity)]
        have : (kL n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : kL n ≤ n)
        nlinarith
      · rw [min_eq_right (by exact_mod_cast hLR : (kL n : ℝ) ≤ (kR n : ℝ)),
          div_le_div_iff₀ hkLPos (by positivity)]
        have : (kR n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : kR n ≤ n)
        nlinarith
    have hBound : c₀ * min (1 / min (kR n : ℝ) (kL n : ℝ))
        (min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
          ((n : ℝ) / max (kR n : ℝ) (kL n : ℝ) ^ 2)) ≤
        ((n : ℝ) / (8 * (kR n : ℝ) * (kL n : ℝ))) *
          ((Real.log 2 / 4) * min (1 : ℝ) ((n : ℝ) / ((kR n : ℝ) * (kL n : ℝ)))) := by
      rcases le_total (1 : ℝ) ((n : ℝ) / ((kR n : ℝ) * (kL n : ℝ))) with hU | hU
      · rw [min_eq_left hU, mul_one]
        refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hMinLe) hc₀.le).trans_eq ?_
        dsimp only [c₀]; ring
      · rw [min_eq_right hU]
        refine (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (min_le_left _ _)) hc₀.le).trans_eq ?_
        dsimp only [c₀]; field_simp [hkRPos.ne', hkLPos.ne']; ring
    calc
      bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤ _ := hcn
      _ ≤ ((n : ℝ) / (8 * (kR n : ℝ) * (kL n : ℝ))) *
            ((Real.log 2 / 4) * min (1 : ℝ) ((n : ℝ) / ((kR n : ℝ) * (kL n : ℝ)))) := hBound
      _ ≤ ((n : ℝ) / (8 * (kR n : ℝ) * (kL n : ℝ))) * plantedGamma n (kR n) (kL n) := by
          gcongr; exact plantedGamma_ge_mul_min n (kR n) (kL n)
      _ = (n : ℝ) * plantedGamma n (kR n) (kL n) / (8 * (kR n : ℝ) * (kL n : ℝ)) := by ring
  have h5c : ∀ᶠ n in Filter.atTop,
      bernoulliChiSq (p n : ℝ) (q n : ℝ) ≤
        max (min (1 / (2 * (kL n : ℝ)))
              ((n : ℝ) * plantedGamma n (kL n) (kL n) / (8 * (kR n : ℝ) ^ 2)))
            (min (1 / (2 * (kR n : ℝ)))
              ((n : ℝ) * plantedGamma n (kR n) (kR n) / (8 * (kL n : ℝ) ^ 2))) := by
    filter_upwards [hkPos, hChi] with n ⟨hkR, hkL⟩ hcn
    refine hcn.trans ?_
    rcases le_total (kR n) (kL n) with hRL | hLR
    · rw [min_eq_left (by exact_mod_cast hRL : (kR n : ℝ) ≤ (kL n : ℝ)),
        max_eq_right (by exact_mod_cast hRL : (kR n : ℝ) ≤ (kL n : ℝ))]
      exact (sparse_branch_le hkR hkL hc₀Half).trans (le_max_right _ _)
    · rw [min_eq_right (by exact_mod_cast hLR : (kL n : ℝ) ≤ (kR n : ℝ)),
        max_eq_left (by exact_mod_cast hLR : (kL n : ℝ) ≤ (kR n : ℝ)),
        mul_comm ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)]
      exact (sparse_branch_le hkL hkR hc₀Half).trans (le_max_left _ _)
  exact theorem_sparse hkPos hSmall hq h5a (h5c.mono fun _ h ↦ Or.inr h)

end AsymptoticsAndRegimes

end Papers.arxiv_2302_03658
