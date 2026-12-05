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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Low-Degree Variational Optimality and Fourier–Walsh Parseval Decomposition

This module establishes the spectral and combinatorial core of the low-degree polynomial
analysis for planted bipartite subgraph detection $\mathsf{PDBS}(n, k_{\mathrm{R}},
k_{\mathrm{L}}, p, q)$ (`arXiv:2302.03658`, all declarations inside
`namespace Papers.arxiv_2302_03658`):

1. **Variational optimality of $L_{\le D}$ (Lemma 1)**:
   `integral_le_probNorm_lowDegreeLikelihoodRatio`,
   `integral_eq_probNorm_lowDegreeLikelihoodRatio_iff`,
   `isGreatest_integral_unitSphere_lowDegree`, and `existsUnique_maximizer_lowDegree`.
2. **Exact Fourier–Walsh coefficients and Parseval formula (eqs. (27)–(35))**:
   `integral_graphChar_fixedPlantedBipartiteMeasure`, `bipartiteCoverProb`,
   `integral_graphChar_plantedBipartiteMeasure`, `sq_integral_graphChar_plantedBipartiteMeasure`,
   `probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure`, and the bipartite-only
   reduction `probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_bipartite`.
3. **Bipartition counting, Cauchy–Schwarz bound, and binomial bounds**:
   `edgeSupport`, `compatibleBipartitions`, `card_compatibleBipartitions_le_two_pow`,
   `card_bipartiteConfigs_filter_subset`, `bipartiteCoverProb_sq_le`,
   `bipartiteCoverProb_ge_of_mem_compatibleBipartitions`, binomial ratio/size bounds, and
   edge-set counting helpers for grouping Parseval sums.

## Main declarations

- `integral_le_probNorm_lowDegreeLikelihoodRatio`,
  `integral_eq_probNorm_lowDegreeLikelihoodRatio_iff`,
  `isGreatest_integral_unitSphere_lowDegree`, `existsUnique_maximizer_lowDegree`.
- `integral_graphChar_fixedPlantedBipartiteMeasure`, `bipartiteCoverProb`,
  `bipartiteCoverProb_def`, `integral_graphChar_plantedBipartiteMeasure`,
  `sq_integral_graphChar_plantedBipartiteMeasure`,
  `probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure`,
  `probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_bipartite`.
- `edgeSupport`, `edgeSupport_def`, `compatibleBipartitions`, `compatibleBipartitions_def`,
  `card_compatibleBipartitions_le_two_pow`, `card_bipartiteConfigs_filter_subset`,
  `bipartiteCoverProb_eq_sum_compatibleBipartitions`, `bipartiteCoverProb_sq_le`,
  `bipartiteCoverProb_ge_of_mem_compatibleBipartitions`, `choose_le_exp_mul_div_pow`,
  `div_pow_le_choose`, `choose_div_choose_le_pow`, `pow_div_exp_le_choose_div_choose`.

## Source correspondence

`main.tex`:
- Section 3, Lemma 1 (`lem:Dmitriy`, lines 482–493):
  `integral_le_probNorm_lowDegreeLikelihoodRatio`,
  `integral_eq_probNorm_lowDegreeLikelihoodRatio_iff`,
  `isGreatest_integral_unitSphere_lowDegree`, `existsUnique_maximizer_lowDegree`.
- Section 6, Proof of Theorem 3, eqs. (27)–(35) (lines 1136–1196):
  `integral_graphChar_fixedPlantedBipartiteMeasure`,
  `integral_graphChar_plantedBipartiteMeasure`,
  `probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure`,
  `probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_bipartite`.
- Section 6, eqs. (37)–(38) & (66) (lines 1201–1203, 1303, 1381–1382):
  `card_compatibleBipartitions_le_two_pow`, `card_bipartiteConfigs_filter_subset`,
  `bipartiteCoverProb_sq_le`, `choose_div_choose_le_pow`, `pow_div_exp_le_choose_div_choose`.

## Formalization Notes

None in this module; the disconnected-graph Cauchy–Schwarz factor $2^{|S|}$ and the exact
hypergeometric denominator $\binom{n}{v_1}\binom{n-v_1}{v_2}$ repair the implicit
single-orientation and denominator conventions of `main.tex` lines 1201 and 1381.
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators
open SimpleGraph MeasureTheory ProbabilityTheory unitInterval

/-! ### 1. Variational Optimality of $L_{\le D}$ (Lemma 1) -/

section Lemma1Optimality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Low-degree optimality upper bound**: for every polynomial `f` of degree at most
`D` with unit second moment under `G(V, q)`, `E_ν[f] ≤ ‖L_{≤ D}‖_{G(V, q)}`. -/
theorem integral_le_probNorm_lowDegreeLikelihoodRatio {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν]
    {D : ℕ} {f : SimpleGraph V → ℝ} (hf : f ∈ lowDegreeSubspace V D)
    (hfNorm : probNormSq (binomialRandomMeasure V q) f = 1) :
    ∫ G, f G ∂ν ≤ probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) := by
  rw [lowDegreeLikelihoodRatio_def]
  exact integral_le_probNorm_probProj (binomialRandomMeasure_real_singleton_pos hq) ν hf hfNorm

/-- **Unique maximizer characterization**: `f ∈ lowDegreeSubspace V D` with
`‖f‖² = 1` attains `E_ν[f] = ‖L_{≤ D}‖` if and only if `f = ‖L_{≤ D}‖⁻¹ • L_{≤ D}`. -/
theorem integral_eq_probNorm_lowDegreeLikelihoodRatio_iff {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν]
    {D : ℕ} {f : SimpleGraph V → ℝ} (hf : f ∈ lowDegreeSubspace V D)
    (hfNorm : probNormSq (binomialRandomMeasure V q) f = 1) :
    ∫ G, f G ∂ν = probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) ↔
      f = (probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D))⁻¹ •
        lowDegreeLikelihoodRatio q ν D := by
  rw [lowDegreeLikelihoodRatio_def]
  exact integral_eq_probNorm_probProj_iff (binomialRandomMeasure_real_singleton_pos hq) ν
    (one_mem_lowDegreeSubspace V D) hf hfNorm

/-- **Variational optimality identity**: `‖L_{≤ D}‖` is the greatest value of
`E_ν[f]` over all `f ∈ lowDegreeSubspace V D` satisfying `‖f‖² = 1`. -/
theorem isGreatest_integral_unitSphere_lowDegree {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν]
    (D : ℕ) :
    IsGreatest {x : ℝ | ∃ f ∈ lowDegreeSubspace V D,
        probNormSq (binomialRandomMeasure V q) f = 1 ∧ ∫ G, f G ∂ν = x}
      (probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D)) := by
  rw [lowDegreeLikelihoodRatio_def]
  exact isGreatest_integral_unitSphere_probProj (binomialRandomMeasure_real_singleton_pos hq) ν
    (one_mem_lowDegreeSubspace V D)

/-- **Unique optimizer existence**: there is a unique unit-$L^2(G(V, q))$ polynomial
in `lowDegreeSubspace V D` attaining the maximum `‖L_{≤ D}‖`, namely `‖L_{≤ D}‖⁻¹ • L_{≤ D}`. -/
theorem existsUnique_maximizer_lowDegree {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν]
    (D : ℕ) :
    ∃! f : SimpleGraph V → ℝ, f ∈ lowDegreeSubspace V D ∧
      probNormSq (binomialRandomMeasure V q) f = 1 ∧
      ∫ G, f G ∂ν = probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) := by
  rcases (isGreatest_integral_unitSphere_lowDegree hq ν D).1 with ⟨fstar, hfstar, hNorm, hInt⟩
  refine ⟨fstar, ⟨hfstar, hNorm, hInt⟩, ?_⟩
  rintro g ⟨hg, hgNorm, hgInt⟩
  have h1 := (integral_eq_probNorm_lowDegreeLikelihoodRatio_iff hq ν hfstar hNorm).mp hInt
  have h2 := (integral_eq_probNorm_lowDegreeLikelihoodRatio_iff hq ν hg hgNorm).mp hgInt
  exact h2.trans h1.symm

end Lemma1Optimality

/-! ### 2. Exact Fourier–Walsh Coefficients and Parseval Formula -/

section FourierWalshParseval

/-- Probability that a uniformly random configuration `(R, L) ∈ bipartiteConfigs V kR kL`
covers all pairs in `S` as edges of `plantedBipartiteGraph R L`. -/
noncomputable def bipartiteCoverProb (V : Type*) [Fintype V] [DecidableEq V]
    (kR kL : ℕ) (S : Finset (NonDiagPair V)) : ℝ :=
  (((bipartiteConfigs V kR kL).filter
    (fun cfg ↦ ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)).card : ℝ) /
    (#(bipartiteConfigs V kR kL) : ℝ)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact expectation of `graphChar (q : ℝ) S` conditioned on a fixed planted biclique
`(R, L)`: it equals `((p - q) / √(q (1 - q))) ^ |S|` when every edge of `S` lies in
`plantedBipartiteGraph R L`, and `0` otherwise. -/
theorem integral_graphChar_fixedPlantedBipartiteMeasure (R L : Finset V) (p q : unitInterval)
    (S : Finset (NonDiagPair V)) :
    ∫ G, graphChar (q : ℝ) S G ∂(fixedPlantedBipartiteMeasure V R L p q) =
      if ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph R L).edgeSet then
        (((p : ℝ) - (q : ℝ)) / Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))) ^ S.card
      else 0 := by
  classical
  rw [fixedPlantedBipartiteMeasure_def, integral_graphChar_inhomogeneousRandomMeasure]
  by_cases hSub : ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph R L).edgeSet
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hSub h)]
    have hProd : ∏ e ∈ S, (((plantedBipartiteEdgeProb R L p q e.1 : ℝ) - (q : ℝ)) /
        Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))) =
        ∏ _e ∈ S, (((p : ℝ) - (q : ℝ)) / Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      rw [plantedBipartiteEdgeProb_of_mem _ _ _ _ (hSub e he)]
    rw [hProd, Finset.prod_const]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSub)]
    push Not at hSub
    rcases hSub with ⟨e₀, he₀S, he₀Not⟩
    refine Finset.prod_eq_zero he₀S ?_
    rw [plantedBipartiteEdgeProb_of_notMem _ _ _ _ he₀Not, sub_self, zero_div]

/-- Definitional expansion of `bipartiteCoverProb`. -/
theorem bipartiteCoverProb_def (kR kL : ℕ) (S : Finset (NonDiagPair V)) :
    bipartiteCoverProb V kR kL S =
      (((bipartiteConfigs V kR kL).filter
        (fun cfg ↦ ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)).card : ℝ) /
        (#(bipartiteConfigs V kR kL) : ℝ) := by rfl

/-- `bipartiteCoverProb V kR kL S` is nonnegative. -/
theorem bipartiteCoverProb_nonneg (kR kL : ℕ) (S : Finset (NonDiagPair V)) :
    0 ≤ bipartiteCoverProb V kR kL S := by
  rw [bipartiteCoverProb_def]
  positivity

/-- `bipartiteCoverProb V kR kL S ≤ 1`. -/
theorem bipartiteCoverProb_le_one (kR kL : ℕ) (S : Finset (NonDiagPair V)) :
    bipartiteCoverProb V kR kL S ≤ 1 := by
  rw [bipartiteCoverProb_def]
  by_cases h0 : (#(bipartiteConfigs V kR kL) : ℝ) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))]
    exact_mod_cast Finset.card_filter_le _ _

/-- For `kR + kL ≤ |V|`, `bipartiteCoverProb V kR kL ∅ = 1`. -/
@[simp]
theorem bipartiteCoverProb_empty {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V) :
    bipartiteCoverProb V kR kL ∅ = 1 := by
  rw [bipartiteCoverProb_def]
  have hpos : (#(bipartiteConfigs V kR kL) : ℝ) ≠ 0 := by
    exact_mod_cast ((card_bipartiteConfigs_pos_iff V kR kL).mpr h).ne'
  simp [hpos]

/-- Symmetry of `bipartiteCoverProb` under swapping `kR` and `kL`. -/
theorem bipartiteCoverProb_comm (kR kL : ℕ) (S : Finset (NonDiagPair V)) :
    bipartiteCoverProb V kR kL S = bipartiteCoverProb V kL kR S := by
  rw [bipartiteCoverProb_def, bipartiteCoverProb_def]
  have htot : #(bipartiteConfigs V kR kL) = #(bipartiteConfigs V kL kR) := by
    refine Finset.card_bij (fun cfg _ ↦ (cfg.2, cfg.1)) ?_ ?_ ?_
    · intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
      exact mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq; cases hEq; rfl
    · intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨h1, h2, hD⟩
      exact ⟨(cfg.2, cfg.1), mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩, rfl⟩
  have hfilt :
      ((bipartiteConfigs V kR kL).filter
        (fun cfg ↦ ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)).card =
      ((bipartiteConfigs V kL kR).filter
        (fun cfg ↦ ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)).card := by
    refine Finset.card_bij (fun cfg _ ↦ (cfg.2, cfg.1)) ?_ ?_ ?_
    · intro cfg hcfg
      rcases Finset.mem_filter.mp hcfg with ⟨hMem, hCov⟩
      rcases mem_bipartiteConfigs_iff.mp hMem with ⟨h1, h2, hD⟩
      refine Finset.mem_filter.mpr ⟨mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩, ?_⟩
      intro e he
      rw [plantedBipartiteGraph_comm]
      exact hCov e he
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ hEq; cases hEq; rfl
    · intro cfg hcfg
      rcases Finset.mem_filter.mp hcfg with ⟨hMem, hCov⟩
      rcases mem_bipartiteConfigs_iff.mp hMem with ⟨h1, h2, hD⟩
      refine ⟨(cfg.2, cfg.1), Finset.mem_filter.mpr
        ⟨mem_bipartiteConfigs_iff.mpr ⟨h2, h1, hD.symm⟩, ?_⟩, rfl⟩
      intro e he
      rw [plantedBipartiteGraph_comm]
      exact hCov e he
  rw [htot, hfilt]

/-- Exact Fourier–Walsh coefficient of `plantedBipartiteMeasure V kR kL p q` at `S`. -/
theorem integral_graphChar_plantedBipartiteMeasure (kR kL : ℕ) (p q : unitInterval)
    (S : Finset (NonDiagPair V)) :
    ∫ G, graphChar (q : ℝ) S G ∂(plantedBipartiteMeasure V kR kL p q) =
      (((p : ℝ) - (q : ℝ)) / Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))) ^ S.card *
        bipartiteCoverProb V kR kL S := by
  classical
  rw [integral_plantedBipartiteMeasure]
  simp_rw [integral_graphChar_fixedPlantedBipartiteMeasure]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    bipartiteCoverProb_def]
  simp only [div_eq_mul_inv]
  ring

/-- Exact squared Fourier–Walsh coefficient under `plantedBipartiteMeasure V kR kL p q`:
`(E_{H_1}[χ_S])² = χ²(p ‖ q)^|S| * bipartiteCoverProb(S)²`. -/
theorem sq_integral_graphChar_plantedBipartiteMeasure (kR kL : ℕ) (p : unitInterval)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (S : Finset (NonDiagPair V)) :
    (∫ G, graphChar (q : ℝ) S G ∂(plantedBipartiteMeasure V kR kL p q)) ^ 2 =
      (bernoulliChiSq (p : ℝ) (q : ℝ)) ^ S.card * (bipartiteCoverProb V kR kL S) ^ 2 := by
  rw [integral_graphChar_plantedBipartiteMeasure, mul_pow, ← pow_mul, mul_comm S.card 2,
    pow_mul]
  congr 2
  rw [div_pow, Real.sq_sqrt (mul_pos hq.1 (sub_pos.mpr hq.2)).le, bernoulliChiSq_def]

/-- Exact Parseval expansion for `plantedBipartiteMeasure V kR kL p q`:
`‖L_{≤ D}‖² = 1 + ∑_{1 ≤ |S| ≤ D} χ²(p ‖ q)^|S| * bipartiteCoverProb(S)²`. -/
theorem probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure {kR kL : ℕ}
    (h : kR + kL ≤ Fintype.card V) (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) =
      1 + ∑ S ∈ (Finset.univ : Finset (Finset (NonDiagPair V))).filter
        (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D),
        (bernoulliChiSq (p : ℝ) (q : ℝ)) ^ S.card * (bipartiteCoverProb V kR kL S) ^ 2 := by
  have : IsProbabilityMeasure (plantedBipartiteMeasure V kR kL p q) :=
    isProbabilityMeasure_plantedBipartiteMeasure h p q
  rw [probNormSq_lowDegreeLikelihoodRatio_eq_one_add hq]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ sq_integral_graphChar_plantedBipartiteMeasure kR kL p hq S

end FourierWalshParseval

/-! ### 3. Bipartition Counting, Cauchy–Schwarz Bound, and Binomial Bounds -/

section BipartitionCounting

variable {V : Type*} [DecidableEq V]

/-- Non-isolated vertex support `V(S)` of an edge set `S : Finset (NonDiagPair V)`. -/
def edgeSupport (S : Finset (NonDiagPair V)) : Finset V :=
  S.biUnion (fun e ↦ e.1.toFinset)

/-- Definitional expansion of `edgeSupport`. -/
theorem edgeSupport_def (S : Finset (NonDiagPair V)) :
    edgeSupport S = S.biUnion (fun e ↦ e.1.toFinset) := by rfl

/-- Membership characterization for `edgeSupport`. -/
@[simp, grind =]
theorem mem_edgeSupport_iff {S : Finset (NonDiagPair V)} {v : V} :
    v ∈ edgeSupport S ↔ ∃ e ∈ S, v ∈ e.1 := by
  simp [edgeSupport_def]

/-- `edgeSupport ∅ = ∅`. -/
@[simp]
theorem edgeSupport_empty : edgeSupport (∅ : Finset (NonDiagPair V)) = ∅ := by
  simp [edgeSupport_def]

/-- `edgeSupport` under inserting a pair `e`. -/
theorem edgeSupport_insert (e : NonDiagPair V) (S : Finset (NonDiagPair V)) :
    edgeSupport (insert e S) = e.1.toFinset ∪ edgeSupport S := by
  simp [edgeSupport_def]

/-- Monotonicity of `edgeSupport`. -/
theorem edgeSupport_subset_of_subset {S₁ S₂ : Finset (NonDiagPair V)} (h : S₁ ⊆ S₂) :
    edgeSupport S₁ ⊆ edgeSupport S₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Every edge contributes two vertices, so `|V(S)| ≤ 2 * |S|`. -/
theorem card_edgeSupport_le_two_mul_card (S : Finset (NonDiagPair V)) :
    (edgeSupport S).card ≤ 2 * S.card := by
  calc
    (edgeSupport S).card ≤ ∑ e ∈ S, e.1.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum fun e _ ↦ by
      rcases e with ⟨eVal, _⟩
      induction eVal using Sym2.ind with | _ u v =>
      rw [Sym2.toFinset_mk_eq]
      exact Finset.card_le_two
    _ = 2 * S.card := by simp [mul_comm]

/-- A nonempty edge set has at least two non-isolated vertices: `2 ≤ |V(S)|`. -/
theorem two_le_card_edgeSupport {S : Finset (NonDiagPair V)} (hS : S.Nonempty) :
    2 ≤ (edgeSupport S).card := by
  rcases hS with ⟨⟨eVal, hnd⟩, heS⟩
  induction eVal using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using hnd
  have hSub : ({u, v} : Finset V) ⊆ edgeSupport S := by
    intro x hx
    rw [mem_edgeSupport_iff]
    refine ⟨⟨s(u, v), hnd⟩, heS, ?_⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  calc
    2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
    _ ≤ (edgeSupport S).card := Finset.card_le_card hSub

/-- Ordered bipartitions `(V₁, V₂)` of `edgeSupport S` such that every `e ∈ S` has one
endpoint in `V₁` and the other in `V₂`. -/
def compatibleBipartitions (S : Finset (NonDiagPair V)) : Finset (Finset V × Finset V) :=
  ((edgeSupport S).powerset.image (fun V₁ ↦ (V₁, edgeSupport S \ V₁))).filter
    (fun p ↦ ∀ e ∈ S, ∃ u ∈ p.1, ∃ v ∈ p.2, e.1 = s(u, v))

/-- Definitional expansion of `compatibleBipartitions`. -/
theorem compatibleBipartitions_def (S : Finset (NonDiagPair V)) :
    compatibleBipartitions S =
      ((edgeSupport S).powerset.image (fun V₁ ↦ (V₁, edgeSupport S \ V₁))).filter
        (fun p ↦ ∀ e ∈ S, ∃ u ∈ p.1, ∃ v ∈ p.2, e.1 = s(u, v)) := by rfl

/-- Membership characterization for `compatibleBipartitions`. -/
@[simp, grind =]
theorem mem_compatibleBipartitions_iff {S : Finset (NonDiagPair V)}
    {p : Finset V × Finset V} :
    p ∈ compatibleBipartitions S ↔
      Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = edgeSupport S ∧
        ∀ e ∈ S, ∃ u ∈ p.1, ∃ v ∈ p.2, e.1 = s(u, v) := by
  rw [compatibleBipartitions_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨V₁, _, rfl⟩, hEdges⟩
    exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      (Finset.mem_powerset.mp ‹_›), hEdges⟩
  · rintro ⟨hDisj, hUnion, hEdges⟩
    have hSub : p.1 ⊆ edgeSupport S := hUnion ▸ Finset.subset_union_left
    have hDiff : edgeSupport S \ p.1 = p.2 := by
      rw [← hUnion, Finset.union_sdiff_cancel_left hDisj]
    exact ⟨⟨p.1, Finset.mem_powerset.mpr hSub, Prod.ext rfl hDiff⟩, hEdges⟩

/-- Every compatible bipartition of a nonempty edge set `S` has both parts nonempty and at
most `|S|`. -/
theorem card_parts_of_mem_compatibleBipartitions {S : Finset (NonDiagPair V)}
    {p : Finset V × Finset V} (hp : p ∈ compatibleBipartitions S) :
    (S.Nonempty → 1 ≤ p.1.card ∧ 1 ≤ p.2.card) ∧
      p.1.card ≤ S.card ∧ p.2.card ≤ S.card := by
  rcases mem_compatibleBipartitions_iff.mp hp with ⟨hDisj, hUnion, hEdges⟩
  refine ⟨fun ⟨e, he⟩ ↦ ?_, ?_, ?_⟩
  · rcases hEdges e he with ⟨u, hu, v, hv, _⟩
    exact ⟨Finset.card_pos.mpr ⟨u, hu⟩, Finset.card_pos.mpr ⟨v, hv⟩⟩
  · have hCover : p.1 ⊆ S.biUnion (fun e ↦ (e.1.toFinset ∩ p.1)) := by
      intro x hx
      have hxSupp : x ∈ edgeSupport S := hUnion ▸ Finset.mem_union_left p.2 hx
      rcases mem_edgeSupport_iff.mp hxSupp with ⟨e, heS, hxe⟩
      exact Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hxe, hx⟩⟩
    calc
      p.1.card ≤ (S.biUnion (fun e ↦ e.1.toFinset ∩ p.1)).card := Finset.card_le_card hCover
      _ ≤ ∑ e ∈ S, (e.1.toFinset ∩ p.1).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ S, 1 := Finset.sum_le_sum fun e he ↦ ?_
      _ = S.card := by simp
    rcases hEdges e he with ⟨u, hu, v, hv, huv⟩
    have hInter : e.1.toFinset ∩ p.1 = {u} := by
      ext x
      rw [Finset.mem_inter, huv, Sym2.toFinset_mk_eq, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx1⟩
        · rfl
        · exact False.elim (Finset.disjoint_left.mp hDisj hx1 hv)
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
    rw [hInter, Finset.card_singleton]
  · have hCover : p.2 ⊆ S.biUnion (fun e ↦ (e.1.toFinset ∩ p.2)) := by
      intro x hx
      have hxSupp : x ∈ edgeSupport S := hUnion ▸ Finset.mem_union_right p.1 hx
      rcases mem_edgeSupport_iff.mp hxSupp with ⟨e, heS, hxe⟩
      exact Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hxe, hx⟩⟩
    calc
      p.2.card ≤ (S.biUnion (fun e ↦ e.1.toFinset ∩ p.2)).card := Finset.card_le_card hCover
      _ ≤ ∑ e ∈ S, (e.1.toFinset ∩ p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ S, 1 := Finset.sum_le_sum fun e he ↦ ?_
      _ = S.card := by simp
    rcases hEdges e he with ⟨u, hu, v, hv, huv⟩
    have hInter : e.1.toFinset ∩ p.2 = {v} := by
      ext x
      rw [Finset.mem_inter, huv, Sym2.toFinset_mk_eq, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx2⟩
        · exact False.elim (Finset.disjoint_left.mp hDisj hu hx2)
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv⟩
    rw [hInter, Finset.card_singleton]

private noncomputable def restrictBipartition (S : Finset (NonDiagPair V))
    (p : Finset V × Finset V) : Finset V × Finset V :=
  (p.1 ∩ edgeSupport S, p.2 ∩ edgeSupport S)

private lemma restrictBipartition_mem {e : NonDiagPair V} {S : Finset (NonDiagPair V)}
    {p : Finset V × Finset V} (hp : p ∈ compatibleBipartitions (insert e S)) :
    restrictBipartition S p ∈ compatibleBipartitions S := by
  rcases mem_compatibleBipartitions_iff.mp hp with ⟨hDisj, hUnion, hEdges⟩
  rw [mem_compatibleBipartitions_iff]
  refine ⟨hDisj.mono Finset.inter_subset_left Finset.inter_subset_left, ?_, ?_⟩
  · have hSub : edgeSupport S ⊆ p.1 ∪ p.2 :=
      hUnion ▸ edgeSupport_subset_of_subset (Finset.subset_insert e S)
    rw [restrictBipartition, ← Finset.union_inter_distrib_right, Finset.inter_eq_right.mpr hSub]
  · intro e' he'
    rcases hEdges e' (Finset.mem_insert_of_mem he') with ⟨u, hu, v, hv, huv⟩
    have huS : u ∈ edgeSupport S := mem_edgeSupport_iff.mpr ⟨e', he', huv ▸ by simp⟩
    have hvS : v ∈ edgeSupport S := mem_edgeSupport_iff.mpr ⟨e', he', huv ▸ by simp⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨hu, huS⟩, v, Finset.mem_inter.mpr ⟨hv, hvS⟩, huv⟩

/-- **Bipartition counting bound**: every edge set `S` admits at most `2 ^ |S|` ordered
compatible bipartitions `(V₁, V₂)` of `edgeSupport S`. -/
theorem card_compatibleBipartitions_le_two_pow (S : Finset (NonDiagPair V)) :
    #(compatibleBipartitions S) ≤ 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have hEq : compatibleBipartitions (∅ : Finset (NonDiagPair V)) = {(∅, ∅)} := by
      ext p
      rw [mem_compatibleBipartitions_iff, Finset.mem_singleton, edgeSupport_empty]
      constructor
      · rintro ⟨_, hUnion, _⟩
        rcases Finset.union_eq_empty.mp hUnion with ⟨h1, h2⟩
        exact Prod.ext h1 h2
      · rintro rfl; simp
    simp [hEq]
  | @insert e S heS ih =>
    rw [Finset.card_insert_of_notMem heS, pow_succ']
    have hFib : #(compatibleBipartitions (insert e S)) =
        ∑ q ∈ compatibleBipartitions S,
          #((compatibleBipartitions (insert e S)).filter
            (fun p ↦ restrictBipartition S p = q)) :=
      Finset.card_eq_sum_card_fiberwise fun _ hp ↦ restrictBipartition_mem hp
    rw [hFib]
    calc
      ∑ q ∈ compatibleBipartitions S,
          #((compatibleBipartitions (insert e S)).filter
            (fun p ↦ restrictBipartition S p = q))
        ≤ ∑ _q ∈ compatibleBipartitions S, 2 := Finset.sum_le_sum fun q _ ↦ ?_
      _ = 2 * #(compatibleBipartitions S) := by simp [mul_comm]
      _ ≤ 2 * 2 ^ S.card := Nat.mul_le_mul_left 2 ih
    rcases e with ⟨eVal, hnd⟩
    induction eVal using Sym2.ind with | _ a b =>
    have hSub : (compatibleBipartitions (insert ⟨s(a, b), hnd⟩ S)).filter
        (fun p ↦ restrictBipartition S p = q) ⊆
        {(insert a q.1, insert b q.2), (insert b q.1, insert a q.2)} := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpMem, hpRest⟩
      rcases mem_compatibleBipartitions_iff.mp hpMem with ⟨hDisj, hUnion, hEdges⟩
      rcases hEdges ⟨s(a, b), hnd⟩ (Finset.mem_insert_self _ _) with ⟨u, hu, v, hv, huv⟩
      dsimp only at huv
      have hSupp : edgeSupport (insert ⟨s(a, b), hnd⟩ S) = {a, b} ∪ edgeSupport S := by
        rw [edgeSupport_insert, Sym2.toFinset_mk_eq]
      have hRecon : ∀ (x y : V), x ∈ p.1 → y ∈ p.2 → s(x, y) = s(a, b) →
          p = (insert x q.1, insert y q.2) := fun x y hx hy hxyEq ↦ by
        have hxNot2 : x ∉ p.2 := Finset.disjoint_left.mp hDisj hx
        have hyNot1 : y ∉ p.1 := Finset.disjoint_right.mp hDisj hy
        have hxy : ({a, b} : Finset V) = {x, y} := by
          rcases Sym2.eq_iff.mp hxyEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.pair_comm _ _
        have h1 : p.1 = insert x q.1 := by
          ext z
          rw [Finset.mem_insert]
          constructor
          · intro hz
            have hzSupp : z ∈ {a, b} ∪ edgeSupport S :=
              hSupp ▸ hUnion ▸ Finset.mem_union_left p.2 hz
            rcases Finset.mem_union.mp hzSupp with hzab | hzS
            · rw [hxy] at hzab
              rcases Finset.mem_insert.mp hzab with rfl | hz'
              · exact Or.inl rfl
              · exact False.elim (hyNot1 (Finset.mem_singleton.mp hz' ▸ hz))
            · rw [← hpRest, restrictBipartition]
              exact Or.inr (Finset.mem_inter.mpr ⟨hz, hzS⟩)
          · rintro (rfl | hz)
            · exact hx
            · rw [← hpRest, restrictBipartition] at hz
              exact (Finset.mem_inter.mp hz).1
        have h2 : p.2 = insert y q.2 := by
          ext z
          rw [Finset.mem_insert]
          constructor
          · intro hz
            have hzSupp : z ∈ {a, b} ∪ edgeSupport S :=
              hSupp ▸ hUnion ▸ Finset.mem_union_right p.1 hz
            rcases Finset.mem_union.mp hzSupp with hzab | hzS
            · rw [hxy] at hzab
              rcases Finset.mem_insert.mp hzab with rfl | hz'
              · exact False.elim (hxNot2 hz)
              · exact Or.inl (Finset.mem_singleton.mp hz')
            · rw [← hpRest, restrictBipartition]
              exact Or.inr (Finset.mem_inter.mpr ⟨hz, hzS⟩)
          · rintro (rfl | hz)
            · exact hy
            · rw [← hpRest, restrictBipartition] at hz
              exact (Finset.mem_inter.mp hz).1
        exact Prod.ext h1 h2
      have hpEq : p = (insert u q.1, insert v q.2) := hRecon u v hu hv huv.symm
      rw [hpEq]
      rcases Sym2.eq_iff.mp huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.card_le_card hSub).trans Finset.card_le_two

section CoverProbability

variable [Fintype V]

/-- Characterization of configurations covering `S`: `(R, L) ∈ bipartiteConfigs V kR kL`
covers `S` iff there exists a unique `p ∈ compatibleBipartitions S` with `p.1 ⊆ R ∧ p.2 ⊆ L`.
-/
theorem mem_bipartiteConfigs_covers_iff {kR kL : ℕ} {S : Finset (NonDiagPair V)}
    {cfg : Finset V × Finset V} (hcfg : cfg ∈ bipartiteConfigs V kR kL) :
    (∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet) ↔
      ∃! p ∈ compatibleBipartitions S, p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2 := by
  rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨_, _, hDisj⟩
  constructor
  · intro hCov
    let V₁ := edgeSupport S ∩ cfg.1
    let V₂ := edgeSupport S ∩ cfg.2
    have hpMem : (V₁, V₂) ∈ compatibleBipartitions S := by
      rw [mem_compatibleBipartitions_iff]
      refine ⟨hDisj.mono Finset.inter_subset_right Finset.inter_subset_right, ?_, ?_⟩
      · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left]
        intro v hv
        rcases mem_edgeSupport_iff.mp hv with ⟨e, heS, hve⟩
        have heEdge := hCov e heS
        rcases e with ⟨eVal, _⟩
        induction eVal using Sym2.ind with | _ x y =>
        rw [mem_edgeSet, plantedBipartiteGraph_adj] at heEdge
        simp only [Sym2.mem_iff] at hve
        rcases heEdge.2 with ⟨hxR, hyL⟩ | ⟨hxL, hyR⟩
        · rcases hve with rfl | rfl
          · exact Finset.mem_union_left _ hxR
          · exact Finset.mem_union_right _ hyL
        · rcases hve with rfl | rfl
          · exact Finset.mem_union_right _ hxL
          · exact Finset.mem_union_left _ hyR
      · intro e heS
        have heEdge := hCov e heS
        rcases e with ⟨eVal, _⟩
        induction eVal using Sym2.ind with | _ x y =>
        rw [mem_edgeSet, plantedBipartiteGraph_adj] at heEdge
        have hxS : x ∈ edgeSupport S := mem_edgeSupport_iff.mpr ⟨⟨s(x, y), _⟩, heS, by simp⟩
        have hyS : y ∈ edgeSupport S := mem_edgeSupport_iff.mpr ⟨⟨s(x, y), _⟩, heS, by simp⟩
        rcases heEdge.2 with ⟨hxR, hyL⟩ | ⟨hxL, hyR⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxS, hxR⟩, y, Finset.mem_inter.mpr ⟨hyS, hyL⟩, rfl⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨hyS, hyR⟩, x, Finset.mem_inter.mpr ⟨hxS, hxL⟩,
            Sym2.eq_swap⟩
    refine ⟨(V₁, V₂), ⟨hpMem, Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
    rintro ⟨A, B⟩ ⟨hAB, hAR, hBL⟩
    rcases mem_compatibleBipartitions_iff.mp hAB with ⟨_, hUnion, _⟩
    have hA : A = V₁ := by
      ext x
      rw [Finset.mem_inter]
      refine ⟨fun hxA ↦ ⟨hUnion ▸ Finset.mem_union_left B hxA, hAR hxA⟩, fun ⟨hxS, hxR⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp (hUnion ▸ hxS) with hxA | hxB
      · exact hxA
      · exact False.elim (Finset.disjoint_left.mp hDisj hxR (hBL hxB))
    have hB : B = V₂ := by
      ext x
      rw [Finset.mem_inter]
      refine ⟨fun hxB ↦ ⟨hUnion ▸ Finset.mem_union_right A hxB, hBL hxB⟩, fun ⟨hxS, hxL⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp (hUnion ▸ hxS) with hxA | hxB
      · exact False.elim (Finset.disjoint_left.mp hDisj (hAR hxA) hxL)
      · exact hxB
    exact Prod.ext hA hB
  · rintro ⟨p, ⟨hp, h1, h2⟩, _⟩ e heS
    rcases (mem_compatibleBipartitions_iff.mp hp).2.2 e heS with ⟨u, hu, v, hv, huv⟩
    have huR : u ∈ cfg.1 := h1 hu
    have hvL : v ∈ cfg.2 := h2 hv
    have huvNe : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hDisj huR (hEq ▸ hvL)
    rw [huv, mem_edgeSet, plantedBipartiteGraph_adj]
    exact ⟨huvNe, Or.inl ⟨huR, hvL⟩⟩

/-- If `S` has no compatible bipartition (i.e., `S` is not bipartite), `bipartiteCoverProb`
vanishes. -/
theorem bipartiteCoverProb_eq_zero_of_compatibleBipartitions_eq_empty (kR kL : ℕ)
    {S : Finset (NonDiagPair V)} (hEmpty : compatibleBipartitions S = ∅) :
    bipartiteCoverProb V kR kL S = 0 := by
  rw [bipartiteCoverProb_def]
  have hFilt : (bipartiteConfigs V kR kL).filter
      (fun cfg ↦ ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro cfg hcfg hCov
    rcases (mem_bipartiteConfigs_covers_iff hcfg).mp hCov with ⟨p, ⟨hp, _⟩, _⟩
    simp [hEmpty] at hp
  rw [hFilt]
  simp

/-- Bipartite-only Parseval formula: summing only over `S` with
`(compatibleBipartitions S).Nonempty` and `1 ≤ S.card ≤ D`. -/
theorem probNormSq_lowDegreeLikelihoodRatio_plantedBipartite_bipartite {kR kL : ℕ}
    (h : kR + kL ≤ Fintype.card V) (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) =
      1 + ∑ S ∈ (Finset.univ : Finset (Finset (NonDiagPair V))).filter
        (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D ∧ (compatibleBipartitions S).Nonempty),
        (bernoulliChiSq (p : ℝ) (q : ℝ)) ^ S.card * (bipartiteCoverProb V kR kL S) ^ 2 := by
  rw [probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure h p hq D]
  congr 1
  symm
  refine Finset.sum_subset (fun S hS ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨hS.1, hS.2.1⟩) fun S hS hNot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hS hNot
  have hEmpty : ¬ (compatibleBipartitions S).Nonempty := hNot hS.1 hS.2
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  simp [bipartiteCoverProb_eq_zero_of_compatibleBipartitions_eq_empty kR kL hEmpty]

/-- Exact cardinality of planted configurations containing disjoint sets `V₁ ⊆ R` and
`V₂ ⊆ L`. -/
theorem card_bipartiteConfigs_filter_subset (kR kL : ℕ) {V₁ V₂ : Finset V}
    (hDisj : Disjoint V₁ V₂) (h1 : V₁.card ≤ kR) (h2 : V₂.card ≤ kL) :
    ((bipartiteConfigs V kR kL).filter (fun cfg ↦ V₁ ⊆ cfg.1 ∧ V₂ ⊆ cfg.2)).card =
      (Fintype.card V - V₁.card - V₂.card).choose (kR - V₁.card) *
        (Fintype.card V - kR - V₂.card).choose (kL - V₂.card) := by
  let U : Finset V := Finset.univ \ (V₁ ∪ V₂)
  let S := (U.powersetCard (kR - V₁.card)).sigma
    fun R' ↦ (U \ R').powersetCard (kL - V₂.card)
  have hUcard : U.card = Fintype.card V - V₁.card - V₂.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hDisj]
    omega
  have hBij :
      ((bipartiteConfigs V kR kL).filter (fun cfg ↦ V₁ ⊆ cfg.1 ∧ V₂ ⊆ cfg.2)).card =
        S.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ (V₁ ∪ x.1, V₂ ∪ x.2)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_powersetCard.mp hx1 with ⟨hR'U, hR'card⟩
      rcases Finset.mem_powersetCard.mp hx2 with ⟨hL'U, hL'card⟩
      have hDisj1 : Disjoint V₁ x.1 := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp (hR'U hv2)).2 (Finset.mem_union_left V₂ hv1)
      have hDisj2 : Disjoint V₂ x.2 := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_sdiff.mp (hL'U hv2)).1)).2
          (Finset.mem_union_right V₁ hv1)
      have hDisjRL : Disjoint (V₁ ∪ x.1) (V₂ ∪ x.2) := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hDisj, ?_⟩,
          Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
        · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hL'U hv2)).1).2
              (Finset.mem_union_left V₂ hv1)
        · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
            (Finset.mem_sdiff.mp (hR'U hv1)).2 (Finset.mem_union_right V₁ hv2)
        · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
            (Finset.mem_sdiff.mp (hL'U hv2)).2 hv1
      refine Finset.mem_filter.mpr ⟨mem_bipartiteConfigs_iff.mpr ⟨?_, ?_, hDisjRL⟩,
        Finset.subset_union_left, Finset.subset_union_left⟩
      · rw [Finset.card_union_of_disjoint hDisj1, hR'card]; omega
      · rw [Finset.card_union_of_disjoint hDisj2, hL'card]; omega
    · intro ⟨R₁, L₁⟩ hx1 ⟨R₂, L₂⟩ hx2 hEq
      have hx1' := Finset.mem_sigma.mp hx1
      have hx2' := Finset.mem_sigma.mp hx2
      have hR1 : Disjoint V₁ R₁ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hx1'.1).1 hv2)).2
          (Finset.mem_union_left V₂ hv1)
      have hR2 : Disjoint V₁ R₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hx2'.1).1 hv2)).2
          (Finset.mem_union_left V₂ hv1)
      have hL1 : Disjoint V₂ L₁ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
          ((Finset.mem_powersetCard.mp hx1'.2).1 hv2)).1).2 (Finset.mem_union_right V₁ hv1)
      have hL2 : Disjoint V₂ L₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
          ((Finset.mem_powersetCard.mp hx2'.2).1 hv2)).1).2 (Finset.mem_union_right V₁ hv1)
      have hReq : R₁ = R₂ := by
        have h := congrArg (· \ V₁) (congrArg Prod.fst hEq)
        simpa [Finset.union_sdiff_cancel_left hR1, Finset.union_sdiff_cancel_left hR2] using h
      have hLeq : L₁ = L₂ := by
        have h := congrArg (· \ V₂) (congrArg Prod.snd hEq)
        simpa [Finset.union_sdiff_cancel_left hL1, Finset.union_sdiff_cancel_left hL2] using h
      exact Sigma.ext hReq (heq_of_eq hLeq)
    · intro cfg hcfg
      rcases Finset.mem_filter.mp hcfg with ⟨hMem, hV1, hV2⟩
      rcases mem_bipartiteConfigs_iff.mp hMem with ⟨hRcard, hLcard, hDisjRL⟩
      have hR'sub : cfg.1 \ V₁ ⊆ U := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvR, hvNot1⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU ↦ ?_⟩
        rcases Finset.mem_union.mp hvU with hv1 | hv2
        · exact hvNot1 hv1
        · exact Finset.disjoint_left.mp hDisjRL hvR (hV2 hv2)
      have hL'sub : cfg.2 \ V₂ ⊆ U \ (cfg.1 \ V₁) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvL, hvNot2⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvU ↦ ?_⟩, ?_⟩
        · rcases Finset.mem_union.mp hvU with hv1 | hv2
          · exact Finset.disjoint_left.mp hDisjRL (hV1 hv1) hvL
          · exact hvNot2 hv2
        · exact fun hv' ↦ Finset.disjoint_left.mp hDisjRL (Finset.mem_sdiff.mp hv').1 hvL
      refine ⟨⟨cfg.1 \ V₁, cfg.2 \ V₂⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hR'sub, by rw [Finset.card_sdiff_of_subset hV1, hRcard]⟩,
         Finset.mem_powersetCard.mpr ⟨hL'sub, by rw [Finset.card_sdiff_of_subset hV2, hLcard]⟩⟩,
        Prod.ext (Finset.union_sdiff_of_subset hV1) (Finset.union_sdiff_of_subset hV2)⟩
  rw [hBij, Finset.card_sigma]
  have hInner : ∀ R' ∈ U.powersetCard (kR - V₁.card),
      #((U \ R').powersetCard (kL - V₂.card)) =
        (Fintype.card V - kR - V₂.card).choose (kL - V₂.card) := by
    intro R' hR'
    rcases Finset.mem_powersetCard.mp hR' with ⟨hR'U, hR'c⟩
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hR'U, hUcard, hR'c]
    congr 1
    omega
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    hUcard]

/-- Exact hypergeometric ratio formula for `P(V₁ ⊆ R ∧ V₂ ⊆ L)`. -/
theorem bipartiteConfigs_filter_subset_div_card {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V)
    {V₁ V₂ : Finset V} (hDisj : Disjoint V₁ V₂) (h1 : V₁.card ≤ kR) (h2 : V₂.card ≤ kL) :
    (((bipartiteConfigs V kR kL).filter (fun cfg ↦ V₁ ⊆ cfg.1 ∧ V₂ ⊆ cfg.2)).card : ℝ) /
        (#(bipartiteConfigs V kR kL) : ℝ) =
      ((kR.choose V₁.card * kL.choose V₂.card : ℕ) : ℝ) /
        (((Fintype.card V).choose V₁.card *
          (Fintype.card V - V₁.card).choose V₂.card : ℕ) : ℝ) := by
  rw [card_bipartiteConfigs_filter_subset kR kL hDisj h1 h2, card_bipartiteConfigs]
  set n := Fintype.card V
  set a := V₁.card
  set b := V₂.card
  have hDen1 : 0 < n.choose kR * (n - kR).choose kL :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hDen2 : 0 < n.choose a * (n - a).choose b :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  rw [div_eq_div_iff (by exact_mod_cast hDen1.ne') (by exact_mod_cast hDen2.ne')]
  norm_cast
  have hFacPos :
      0 < Nat.factorial a * Nat.factorial b * Nat.factorial (kR - a) *
        Nat.factorial (kL - b) * Nat.factorial (n - kR - kL) * Nat.factorial (n - a - b) := by
    positivity
  refine mul_right_cancel₀ hFacPos.ne' ?_
  have hC1 : (n - a - b).choose (kR - a) * Nat.factorial (kR - a) * Nat.factorial (n - kR - b) =
      Nat.factorial (n - a - b) := by
    have hEq : n - a - b - (kR - a) = n - kR - b := by omega
    simpa [hEq] using Nat.choose_mul_factorial_mul_factorial (show kR - a ≤ n - a - b by omega)
  have hC2 : (n - kR - b).choose (kL - b) * Nat.factorial (kL - b) * Nat.factorial (n - kR - kL) =
      Nat.factorial (n - kR - b) := by
    have hEq : n - kR - b - (kL - b) = n - kR - kL := by omega
    simpa [hEq] using Nat.choose_mul_factorial_mul_factorial (show kL - b ≤ n - kR - b by omega)
  have hC3 : n.choose a * Nat.factorial a * Nat.factorial (n - a) = Nat.factorial n :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hC4 : (n - a).choose b * Nat.factorial b * Nat.factorial (n - a - b) =
      Nat.factorial (n - a) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hD1 : n.choose kR * Nat.factorial kR * Nat.factorial (n - kR) = Nat.factorial n :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hD2 : (n - kR).choose kL * Nat.factorial kL * Nat.factorial (n - kR - kL) =
      Nat.factorial (n - kR) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hD3 : kR.choose a * Nat.factorial a * Nat.factorial (kR - a) = Nat.factorial kR :=
    Nat.choose_mul_factorial_mul_factorial h1
  have hD4 : kL.choose b * Nat.factorial b * Nat.factorial (kL - b) = Nat.factorial kL :=
    Nat.choose_mul_factorial_mul_factorial h2
  have hPosCancel :
      0 < Nat.factorial (n - kR - b) * Nat.factorial (n - a) * Nat.factorial (n - kR) *
        Nat.factorial kR * Nat.factorial kL := by positivity
  refine mul_right_cancel₀ hPosCancel.ne' ?_
  calc
    (n - a - b).choose (kR - a) * (n - kR - b).choose (kL - b) *
        (n.choose a * (n - a).choose b) *
        (Nat.factorial a * Nat.factorial b * Nat.factorial (kR - a) *
          Nat.factorial (kL - b) * Nat.factorial (n - kR - kL) * Nat.factorial (n - a - b)) *
        (Nat.factorial (n - kR - b) * Nat.factorial (n - a) * Nat.factorial (n - kR) *
          Nat.factorial kR * Nat.factorial kL)
      = ((n - a - b).choose (kR - a) * Nat.factorial (kR - a) * Nat.factorial (n - kR - b)) *
        ((n - kR - b).choose (kL - b) * Nat.factorial (kL - b) * Nat.factorial (n - kR - kL)) *
        (n.choose a * Nat.factorial a * Nat.factorial (n - a)) *
        ((n - a).choose b * Nat.factorial b * Nat.factorial (n - a - b)) *
        (Nat.factorial (n - kR) * Nat.factorial kR * Nat.factorial kL) := by ring
    _ = Nat.factorial (n - a - b) * Nat.factorial (n - kR - b) * Nat.factorial n *
        Nat.factorial (n - a) *
        (Nat.factorial (n - kR) * Nat.factorial kR * Nat.factorial kL) := by
        rw [hC1, hC2, hC3, hC4]
    _ = Nat.factorial (n - a - b) * Nat.factorial (n - kR - b) * Nat.factorial (n - a) *
        (n.choose kR * Nat.factorial kR * Nat.factorial (n - kR)) *
        ((n - kR).choose kL * Nat.factorial kL * Nat.factorial (n - kR - kL)) *
        (kR.choose a * Nat.factorial a * Nat.factorial (kR - a)) *
        (kL.choose b * Nat.factorial b * Nat.factorial (kL - b)) := by
        rw [hD1, hD2, hD3, hD4]; ring
    _ = kR.choose a * kL.choose b * (n.choose kR * (n - kR).choose kL) *
        (Nat.factorial a * Nat.factorial b * Nat.factorial (kR - a) *
          Nat.factorial (kL - b) * Nat.factorial (n - kR - kL) * Nat.factorial (n - a - b)) *
        (Nat.factorial (n - kR - b) * Nat.factorial (n - a) * Nat.factorial (n - kR) *
          Nat.factorial kR * Nat.factorial kL) := by ring

/-- Upper bound with the `(n - kR).choose |V₂|` denominator, valid for all disjoint `V₁, V₂`. -/
theorem bipartiteConfigs_filter_subset_div_card_le {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V)
    {V₁ V₂ : Finset V} (hDisj : Disjoint V₁ V₂) :
    (((bipartiteConfigs V kR kL).filter (fun cfg ↦ V₁ ⊆ cfg.1 ∧ V₂ ⊆ cfg.2)).card : ℝ) /
        (#(bipartiteConfigs V kR kL) : ℝ) ≤
      (kR.choose V₁.card * kL.choose V₂.card : ℝ) /
        ((Fintype.card V).choose V₁.card * (Fintype.card V - kR).choose V₂.card) := by
  by_cases h12 : V₁.card ≤ kR ∧ V₂.card ≤ kL
  · rw [bipartiteConfigs_filter_subset_div_card h hDisj h12.1 h12.2]
    push_cast
    have hDen1 : 0 < ((Fintype.card V).choose V₁.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hDen2 : 0 < ((Fintype.card V - kR).choose V₂.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    refine div_le_div_of_nonneg_left (by positivity) (mul_pos hDen1 hDen2) ?_
    refine mul_le_mul_of_nonneg_left ?_ hDen1.le
    exact_mod_cast Nat.choose_le_choose V₂.card (by omega : Fintype.card V - kR ≤
      Fintype.card V - V₁.card)
  · have hEmpty : (bipartiteConfigs V kR kL).filter
        (fun cfg ↦ V₁ ⊆ cfg.1 ∧ V₂ ⊆ cfg.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro cfg hcfg ⟨hV1, hV2⟩
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hR, hL, _⟩
      exact h12 ⟨(Finset.card_le_card hV1).trans_eq hR, (Finset.card_le_card hV2).trans_eq hL⟩
    rw [hEmpty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private lemma eq_inter_edgeSupport_of_mem_compatibleBipartitions {kR kL : ℕ}
    {S : Finset (NonDiagPair V)} {cfg p : Finset V × Finset V}
    (hcfg : cfg ∈ bipartiteConfigs V kR kL) (hp : p ∈ compatibleBipartitions S)
    (h1 : p.1 ⊆ cfg.1) (h2 : p.2 ⊆ cfg.2) :
    p = (edgeSupport S ∩ cfg.1, edgeSupport S ∩ cfg.2) := by
  rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨_, _, hDisj⟩
  rcases mem_compatibleBipartitions_iff.mp hp with ⟨_, hUnion, _⟩
  have hp1 : p.1 = edgeSupport S ∩ cfg.1 := by
    ext x
    rw [Finset.mem_inter]
    refine ⟨fun hx ↦ ⟨hUnion ▸ Finset.mem_union_left p.2 hx, h1 hx⟩, fun ⟨hxS, hxR⟩ ↦ ?_⟩
    rcases Finset.mem_union.mp (hUnion ▸ hxS) with hx1 | hx2
    · exact hx1
    · exact False.elim (Finset.disjoint_left.mp hDisj hxR (h2 hx2))
  have hp2 : p.2 = edgeSupport S ∩ cfg.2 := by
    ext x
    rw [Finset.mem_inter]
    refine ⟨fun hx ↦ ⟨hUnion ▸ Finset.mem_union_right p.1 hx, h2 hx⟩, fun ⟨hxS, hxL⟩ ↦ ?_⟩
    rcases Finset.mem_union.mp (hUnion ▸ hxS) with hx1 | hx2
    · exact False.elim (Finset.disjoint_left.mp hDisj (h1 hx1) hxL)
    · exact hx2
  exact Prod.ext hp1 hp2

/-- Decomposition of `bipartiteCoverProb` over `compatibleBipartitions S`. -/
theorem bipartiteCoverProb_eq_sum_compatibleBipartitions (kR kL : ℕ)
    (S : Finset (NonDiagPair V)) :
    bipartiteCoverProb V kR kL S =
      ∑ p ∈ compatibleBipartitions S,
        (((bipartiteConfigs V kR kL).filter
          (fun cfg ↦ p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2)).card : ℝ) /
          (#(bipartiteConfigs V kR kL) : ℝ) := by
  rw [bipartiteCoverProb_def, ← Finset.sum_div]
  congr 1
  norm_cast
  have hPart : (bipartiteConfigs V kR kL).filter
      (fun cfg ↦ ∀ e ∈ S, e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet) =
      (compatibleBipartitions S).biUnion
        (fun p ↦ (bipartiteConfigs V kR kL).filter (fun cfg ↦ p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2)) := by
    ext cfg
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hcfg, hCov⟩
      rcases (mem_bipartiteConfigs_covers_iff hcfg).mp hCov with ⟨p, ⟨hp, h1, h2⟩, _⟩
      exact ⟨p, hp, hcfg, h1, h2⟩
    · rintro ⟨p, hp, hcfg, h1, h2⟩
      refine ⟨hcfg, (mem_bipartiteConfigs_covers_iff hcfg).mpr ⟨p, ⟨hp, h1, h2⟩, ?_⟩⟩
      rintro q ⟨hq, hq1, hq2⟩
      exact (eq_inter_edgeSupport_of_mem_compatibleBipartitions hcfg hq hq1 hq2).trans
        (eq_inter_edgeSupport_of_mem_compatibleBipartitions hcfg hp h1 h2).symm
  rw [hPart, Finset.card_biUnion]
  intro p hp q hq hpq
  rw [Function.onFun, Finset.disjoint_left]
  intro cfg hc1 hc2
  rcases Finset.mem_filter.mp hc1 with ⟨hcfg, hp1, hp2⟩
  rcases Finset.mem_filter.mp hc2 with ⟨_, hq1, hq2⟩
  have hEq : p = q :=
    (eq_inter_edgeSupport_of_mem_compatibleBipartitions hcfg hp hp1 hp2).trans
      (eq_inter_edgeSupport_of_mem_compatibleBipartitions hcfg hq hq1 hq2).symm
  exact hpq hEq

/-- Lower bound on `bipartiteCoverProb V kR kL S` from any single compatible bipartition `p`. -/
theorem bipartiteCoverProb_ge_of_mem_compatibleBipartitions {kR kL : ℕ}
    (h : kR + kL ≤ Fintype.card V) {S : Finset (NonDiagPair V)} {p : Finset V × Finset V}
    (hp : p ∈ compatibleBipartitions S) (h1 : p.1.card ≤ kR) (h2 : p.2.card ≤ kL) :
    ((kR.choose p.1.card * kL.choose p.2.card : ℕ) : ℝ) /
        (((Fintype.card V).choose p.1.card *
          (Fintype.card V - p.1.card).choose p.2.card : ℕ) : ℝ) ≤
      bipartiteCoverProb V kR kL S := by
  rw [bipartiteCoverProb_eq_sum_compatibleBipartitions]
  have hDisj : Disjoint p.1 p.2 := (mem_compatibleBipartitions_iff.mp hp).1
  rw [← bipartiteConfigs_filter_subset_div_card h hDisj h1 h2]
  exact Finset.single_le_sum (f := fun q : Finset V × Finset V ↦
    (((bipartiteConfigs V kR kL).filter
      (fun cfg ↦ q.1 ⊆ cfg.1 ∧ q.2 ⊆ cfg.2)).card : ℝ) / (#(bipartiteConfigs V kR kL) : ℝ))
    (fun _ _ ↦ by positivity) hp

/-- Cauchy–Schwarz upper bound on `(bipartiteCoverProb V kR kL S)²` summing over
`compatibleBipartitions S`. -/
theorem bipartiteCoverProb_sq_le {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V)
    (S : Finset (NonDiagPair V)) :
    (bipartiteCoverProb V kR kL S) ^ 2 ≤
      (2 : ℝ) ^ S.card * ∑ p ∈ compatibleBipartitions S,
        ((kR.choose p.1.card * kL.choose p.2.card : ℝ) /
          ((Fintype.card V).choose p.1.card * (Fintype.card V - kR).choose p.2.card)) ^ 2 := by
  rw [bipartiteCoverProb_eq_sum_compatibleBipartitions]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (compatibleBipartitions S)
    (fun _ ↦ (1 : ℝ))
    (fun p ↦ (((bipartiteConfigs V kR kL).filter
      (fun cfg ↦ p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2)).card : ℝ) / (#(bipartiteConfigs V kR kL) : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  have hCard : (#(compatibleBipartitions S) : ℝ) ≤ (2 : ℝ) ^ S.card := by
    exact_mod_cast card_compatibleBipartitions_le_two_pow S
  have hSumLe :
      ∑ p ∈ compatibleBipartitions S,
        ((((bipartiteConfigs V kR kL).filter
          (fun cfg ↦ p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2)).card : ℝ) /
            (#(bipartiteConfigs V kR kL) : ℝ)) ^ 2 ≤
      ∑ p ∈ compatibleBipartitions S,
        ((kR.choose p.1.card * kL.choose p.2.card : ℝ) /
          ((Fintype.card V).choose p.1.card * (Fintype.card V - kR).choose p.2.card)) ^ 2 := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hDisj : Disjoint p.1 p.2 := (mem_compatibleBipartitions_iff.mp hp).1
    have hBound := bipartiteConfigs_filter_subset_div_card_le h hDisj
    exact pow_le_pow_left₀ (by positivity) hBound 2
  calc
    (∑ p ∈ compatibleBipartitions S,
      (((bipartiteConfigs V kR kL).filter
        (fun cfg ↦ p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2)).card : ℝ) /
          (#(bipartiteConfigs V kR kL) : ℝ)) ^ 2
      ≤ (#(compatibleBipartitions S) : ℝ) * ∑ p ∈ compatibleBipartitions S,
        ((((bipartiteConfigs V kR kL).filter
          (fun cfg ↦ p.1 ⊆ cfg.1 ∧ p.2 ⊆ cfg.2)).card : ℝ) /
            (#(bipartiteConfigs V kR kL) : ℝ)) ^ 2 := hCS
    _ ≤ (2 : ℝ) ^ S.card * ∑ p ∈ compatibleBipartitions S,
        ((kR.choose p.1.card * kL.choose p.2.card : ℝ) /
          ((Fintype.card V).choose p.1.card * (Fintype.card V - kR).choose p.2.card)) ^ 2 := by
      exact mul_le_mul hCard hSumLe (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

end CoverProbability

end BipartitionCounting

/-! ### 4. Binomial Bounds and Edge-Set Counting Helpers -/

section BinomialAndCounting

/-- Real power upper bound on binomial coefficients: `(n.choose a : ℝ) ≤ (n : ℝ) ^ a`. -/
theorem choose_le_pow_real (n a : ℕ) : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by
  exact_mod_cast Nat.choose_le_pow n a

/-- Lower bound `(n / a) ^ a ≤ n.choose a` for `a ≤ n`. -/
theorem div_pow_le_choose {n a : ℕ} (ha : a ≤ n) :
    ((n : ℝ) / (a : ℝ)) ^ a ≤ (n.choose a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · simp
  · have hEq : (n.choose a : ℝ) =
        ∏ i ∈ Finset.range a, (((n : ℝ) - i) / ((a : ℝ) - i)) := by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.cast_div (Nat.factorial_dvd_descFactorial n a)
          (by exact_mod_cast (Nat.factorial_pos a).ne'),
        Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_self a,
        Nat.descFactorial_eq_prod_range]
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiA : i < a := Finset.mem_range.mp hi
      have hSubN : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (by omega)
      have hSubA : ((a - i : ℕ) : ℝ) = (a : ℝ) - i := Nat.cast_sub (by omega)
      rw [hSubN, hSubA]
    have hPow : ((n : ℝ) / (a : ℝ)) ^ a =
        ∏ _i ∈ Finset.range a, ((n : ℝ) / (a : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hEq, hPow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hiA : i < a := Finset.mem_range.mp hi
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haPos
    have haiR : (0 : ℝ) < (a : ℝ) - i := by
      have : (i : ℝ) < (a : ℝ) := by exact_mod_cast hiA
      linarith
    rw [div_le_div_iff₀ haR haiR]
    have hna : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha
    nlinarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]

/-- Exponential-factorial upper bound `n.choose a ≤ (e * n / a) ^ a`. -/
theorem choose_le_exp_mul_div_pow (n a : ℕ) :
    (n.choose a : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · simp
  · have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haPos
    have hExp : (a : ℝ) ^ a / (Nat.factorial a : ℝ) ≤ Real.exp (a : ℝ) :=
      Real.pow_div_factorial_le_exp (a : ℝ) (Nat.cast_nonneg a) a
    have hExpEq : Real.exp (a : ℝ) = (Real.exp 1) ^ a := by
      rw [← Real.exp_nat_mul, mul_one]
    have hInvFac : (1 : ℝ) / (Nat.factorial a : ℝ) ≤ (Real.exp 1 / (a : ℝ)) ^ a := by
      rw [div_pow, le_div_iff₀ (pow_pos haR a), div_mul_eq_mul_div, one_mul, hExpEq.symm]
      exact hExp
    have hCh : (n.choose a : ℝ) ≤ (n : ℝ) ^ a / (Nat.factorial a : ℝ) :=
      Nat.choose_le_pow_div a n
    calc
      (n.choose a : ℝ) ≤ (n : ℝ) ^ a / (Nat.factorial a : ℝ) := hCh
      _ = (n : ℝ) ^ a * ((1 : ℝ) / (Nat.factorial a : ℝ)) := by rw [mul_one_div]
      _ ≤ (n : ℝ) ^ a * (Real.exp 1 / (a : ℝ)) ^ a :=
        mul_le_mul_of_nonneg_left hInvFac (pow_nonneg (Nat.cast_nonneg n) a)
      _ = (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a := by
        rw [← mul_pow, mul_div_assoc', mul_comm (n : ℝ) (Real.exp 1)]

/-- Exponential-factorial lower bound `(n / (e * a)) ^ a ≤ n.choose a` for `a ≤ n`. -/
theorem div_exp_mul_pow_le_choose {n a : ℕ} (ha : a ≤ n) :
    ((n : ℝ) / (Real.exp 1 * (a : ℝ))) ^ a ≤ (n.choose a : ℝ) := by
  calc
    ((n : ℝ) / (Real.exp 1 * (a : ℝ))) ^ a
      ≤ ((n : ℝ) / (a : ℝ)) ^ a := by
        refine pow_le_pow_left₀ (by positivity) ?_ a
        rcases Nat.eq_zero_or_pos a with rfl | haPos
        · simp
        · have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haPos
          have hExp1 : (1 : ℝ) ≤ Real.exp 1 := by simp
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) haR
            (le_mul_of_one_le_left haR.le hExp1)
    _ ≤ (n.choose a : ℝ) := div_pow_le_choose ha

/-- Ratio upper bound `k.choose a / n.choose a ≤ (k / n) ^ a` for `k ≤ n`. -/
theorem choose_div_choose_le_pow {k n a : ℕ} (hk : k ≤ n) :
    (k.choose a : ℝ) / (n.choose a : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · simp
  · by_cases hka : k < a
    · rw [Nat.choose_eq_zero_of_lt hka]
      simp only [Nat.cast_zero, zero_div]
      positivity
    · have hak : a ≤ k := not_lt.mp hka
      have han : a ≤ n := hak.trans hk
      have hkDesc : (k.choose a : ℝ) = (k.descFactorial a : ℝ) / (Nat.factorial a : ℝ) := by
        rw [Nat.choose_eq_descFactorial_div_factorial,
          Nat.cast_div (Nat.factorial_dvd_descFactorial k a)
            (by exact_mod_cast (Nat.factorial_pos a).ne')]
      have hnDesc : (n.choose a : ℝ) = (n.descFactorial a : ℝ) / (Nat.factorial a : ℝ) := by
        rw [Nat.choose_eq_descFactorial_div_factorial,
          Nat.cast_div (Nat.factorial_dvd_descFactorial n a)
            (by exact_mod_cast (Nat.factorial_pos a).ne')]
      have hfacNe : (Nat.factorial a : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
      have hPow : ((k : ℝ) / (n : ℝ)) ^ a =
          ∏ _i ∈ Finset.range a, ((k : ℝ) / (n : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hkDesc, hnDesc, div_div_div_cancel_right₀ hfacNe,
        Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      push_cast
      rw [← Finset.prod_div_distrib, hPow]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hiA : i < a := Finset.mem_range.mp hi
      have hSubK : ((k - i : ℕ) : ℝ) = (k : ℝ) - i := Nat.cast_sub (by omega)
      have hSubN : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (by omega)
      rw [hSubK, hSubN]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hniR : (0 : ℝ) < (n : ℝ) - i := by
        have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i < n)
        linarith
      rw [div_le_div_iff₀ hniR hnR]
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      nlinarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]

/-- Exponential-constant ratio upper bound `k.choose a / n.choose a ≤ (e * k / n) ^ a`. -/
theorem choose_div_choose_le_exp_pow {k n a : ℕ} (hk : k ≤ n) :
    (k.choose a : ℝ) / (n.choose a : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (n : ℝ)) ^ a := by
  refine (choose_div_choose_le_pow hk).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ a
  have hExp1 : (1 : ℝ) ≤ Real.exp 1 := by simp
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg k) hExp1)
    (Nat.cast_nonneg n)

/-- Ratio lower bound `(k / (e * n)) ^ a ≤ k.choose a / n.choose a` for `a ≤ k ≤ n`. -/
theorem pow_div_exp_le_choose_div_choose {k n a : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    ((k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ a ≤ (k.choose a : ℝ) / (n.choose a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · simp
  · have han : a ≤ n := hak.trans hkn
    have hNum : ((k : ℝ) / (a : ℝ)) ^ a ≤ (k.choose a : ℝ) := div_pow_le_choose hak
    have hDen : (n.choose a : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a :=
      choose_le_exp_mul_div_pow n a
    have hnChPos : (0 : ℝ) < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos han
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haPos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hDenPos : (0 : ℝ) < (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a := by positivity
    calc
      ((k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ a
        = ((k : ℝ) / (a : ℝ)) ^ a / (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a := by
          rw [← div_pow, div_div_div_cancel_right₀ haR.ne']
      _ ≤ (k.choose a : ℝ) / (n.choose a : ℝ) := by
          exact div_le_div₀ (by positivity) hNum hnChPos hDen

section EdgeCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All non-diagonal pairs with both endpoints in `V₀ : Finset V`. -/
def pairsWithin (V₀ : Finset V) : Finset (NonDiagPair V) :=
  Finset.univ.filter (fun e ↦ e.1.toFinset ⊆ V₀)

/-- Definitional expansion of `pairsWithin`. -/
theorem pairsWithin_def (V₀ : Finset V) :
    pairsWithin V₀ = Finset.univ.filter (fun e ↦ e.1.toFinset ⊆ V₀) := by rfl

/-- Membership characterization for `pairsWithin`. -/
@[simp, grind =]
theorem mem_pairsWithin_iff {V₀ : Finset V} {e : NonDiagPair V} :
    e ∈ pairsWithin V₀ ↔ e.1.toFinset ⊆ V₀ := by
  simp [pairsWithin_def]

/-- `pairsWithin V₀` has cardinality at most `V₀.card.choose 2`. -/
theorem card_pairsWithin_le (V₀ : Finset V) :
    (pairsWithin V₀).card ≤ V₀.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 V₀]
  refine Finset.card_le_card_of_injOn (fun e ↦ e.1.toFinset) ?_ ?_
  · intro e he
    rcases mem_pairsWithin_iff.mp he with hSub
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hSub, ?_⟩)
    rcases e with ⟨eVal, hnd⟩
    induction eVal using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa using hnd
    change s(u, v).toFinset.card = 2
    rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
  · intro e₁ _ e₂ _ hEq
    rcases e₁ with ⟨e1, hnd1⟩
    rcases e₂ with ⟨e2, hnd2⟩
    induction e1 using Sym2.ind with | _ u₁ v₁ =>
    induction e2 using Sym2.ind with | _ u₂ v₂ =>
    have huv1 : u₁ ≠ v₁ := by simpa using hnd1
    simp only [Sym2.toFinset_mk_eq] at hEq
    have h12 : u₁ ∈ ({u₂, v₂} : Finset V) := hEq ▸ Finset.mem_insert_self u₁ {v₁}
    have h21 : v₁ ∈ ({u₂, v₂} : Finset V) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h12 h21
    apply Subtype.ext
    rcases h12 with rfl | rfl <;> rcases h21 with rfl | rfl
    · exact False.elim (huv1 rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (huv1 rfl)

/-- If `edgeSupport S ⊆ V₀`, then `S ⊆ pairsWithin V₀`. -/
theorem subset_pairsWithin_of_edgeSupport_subset {S : Finset (NonDiagPair V)}
    {V₀ : Finset V} (h : edgeSupport S ⊆ V₀) : S ⊆ pairsWithin V₀ := by
  intro e heS
  rw [mem_pairsWithin_iff]
  intro v hv
  exact h (mem_edgeSupport_iff.mpr ⟨e, heS, Sym2.mem_toFinset.mp hv⟩)

/-- All non-diagonal pairs joining a vertex in `V₁` to a vertex in `V₂`. -/
def pairsBetween (V₁ V₂ : Finset V) : Finset (NonDiagPair V) :=
  Finset.univ.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e.1 = s(u, v))

/-- Definitional expansion of `pairsBetween`. -/
theorem pairsBetween_def (V₁ V₂ : Finset V) :
    pairsBetween V₁ V₂ =
      Finset.univ.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e.1 = s(u, v)) := by rfl

/-- Membership characterization for `pairsBetween`. -/
@[simp, grind =]
theorem mem_pairsBetween_iff {V₁ V₂ : Finset V} {e : NonDiagPair V} :
    e ∈ pairsBetween V₁ V₂ ↔ ∃ u ∈ V₁, ∃ v ∈ V₂, e.1 = s(u, v) := by
  simp [pairsBetween_def]

/-- `pairsBetween V₁ V₂` has cardinality at most `V₁.card * V₂.card`. -/
theorem card_pairsBetween_le (V₁ V₂ : Finset V) :
    (pairsBetween V₁ V₂).card ≤ V₁.card * V₂.card := by
  rw [← Finset.card_product]
  have hImg :
      (pairsBetween V₁ V₂).image Subtype.val ⊆
        (V₁ ×ˢ V₂).image (fun uv ↦ s(uv.1, uv.2)) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨eVal, _⟩, heMem, rfl⟩
    rcases mem_pairsBetween_iff.mp heMem with ⟨u, hu, v, hv, huv⟩
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, huv.symm⟩
  calc
    (pairsBetween V₁ V₂).card = ((pairsBetween V₁ V₂).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((V₁ ×ˢ V₂).image (fun uv ↦ s(uv.1, uv.2))).card := Finset.card_le_card hImg
    _ ≤ (V₁ ×ˢ V₂).card := Finset.card_image_le

/-- If `(V₁, V₂) ∈ compatibleBipartitions S`, then `S ⊆ pairsBetween V₁ V₂`. -/
theorem subset_pairsBetween_of_mem_compatibleBipartitions {S : Finset (NonDiagPair V)}
    {p : Finset V × Finset V} (hp : p ∈ compatibleBipartitions S) :
    S ⊆ pairsBetween p.1 p.2 := by
  intro e heS
  exact mem_pairsBetween_iff.mpr ((mem_compatibleBipartitions_iff.mp hp).2.2 e heS)

end EdgeCounting

end BinomialAndCounting

end Papers.arxiv_2302_03658

