module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Entropy API, Induced Edge Density, and Query-Independent Bounds (`arXiv:2310.06826`)

Foundational probability, base-2 entropy, induced edge-density, and query-independent upper-bound
results under standard Lean axioms for Endre Csóka and András Pongrácz, *Finding cliques and
dense subgraphs using edge queries* (`ECs_AP_cliques.tex`,
`arXiv:2310.06826`, DOI: `10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.continuous_binEntropyTwo`,
  `Papers.arxiv_2310_06826.strictMonoOn_binEntropyTwo`,
  `Papers.arxiv_2310_06826.strictAntiOn_binEntropyTwo`,
  `Papers.arxiv_2310_06826.hasDerivAt_binEntropyTwo`,
  `Papers.arxiv_2310_06826.rpow_tilt_eq_two_rpow_one_sub_binEntropyTwo`,
  `Papers.arxiv_2310_06826.mul_div_rpow_tilt_eq_two_rpow_one_sub_binEntropyTwo`:
  analytic and exponential-tilting identities for base-2 binary Shannon entropy `binEntropyTwo`.
- `Papers.arxiv_2310_06826.erdosRenyiHalf_real_singleton`,
  `Papers.arxiv_2310_06826.erdosRenyiHalf_real_apply`,
  `Papers.arxiv_2310_06826.integral_erdosRenyiHalf_eq_sum`,
  `Papers.arxiv_2310_06826.erdosRenyiHalf_real_le_div`:
  exact counting measure and Markov inequality bridge for `erdosRenyiHalf n`.
- `Papers.arxiv_2310_06826.exists_subset_card_eq_inducedEdgeDensity_ge`,
  `Papers.arxiv_2310_06826.achievesDense_one_iff_achievesClique`:
  exact-size subset averaging for induced edge density and `η = 1` clique equivalence.
- `Papers.arxiv_2310_06826.AchievesCliqueProbHalf`,
  `Papers.arxiv_2310_06826.AchievesDenseProbHalf`,
  `Papers.arxiv_2310_06826.alphaStarClique_le_two`,
  `Papers.arxiv_2310_06826.alphaStarDense_le_two_div`:
  probability-`1 / 2` thresholds and query-independent `2 log₂ n` / `2 / (1 - H(η)) log₂ n` bounds.

## Source correspondence

- Section 1, lines 199–308: binary Shannon entropy `H(p)`, induced edge
  density, `2 log₂ n` and `2 / (1 - H(η)) log₂ n` upper bounds, and equivalence of `η = 1` with
  cliques.
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory ProbabilityTheory SimpleGraph Filter

/-! ### Analytical Properties and Exponential Tilting for `binEntropyTwo` -/

/-- Continuity of base-2 binary Shannon entropy `binEntropyTwo` on `ℝ`. -/
theorem continuous_binEntropyTwo : Continuous binEntropyTwo := by
  rw [binEntropyTwo_def]
  exact Real.binEntropy_continuous.div_const (Real.log 2)

/-- Nonnegativity of `binEntropyTwo` on `[0, 1]`. -/
theorem binEntropyTwo_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : 0 ≤ binEntropyTwo p := by
  rw [binEntropyTwo_apply]
  exact div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) (Real.log_pos (by norm_num)).le

/-- Strict positivity of `binEntropyTwo` on `(0, 1)`. -/
theorem binEntropyTwo_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : 0 < binEntropyTwo p := by
  rw [binEntropyTwo_apply]
  exact div_pos (Real.binEntropy_pos hp₀ hp₁) (Real.log_pos (by norm_num))

/-- Global upper bound `binEntropyTwo p ≤ 1` for all `p : ℝ`. -/
theorem binEntropyTwo_le_one (p : ℝ) : binEntropyTwo p ≤ 1 := by
  rw [binEntropyTwo_apply]
  exact (div_le_one (Real.log_pos (by norm_num))).mpr Real.binEntropy_le_log_two

/-- Strict upper bound `binEntropyTwo p < 1` whenever `p ≠ 1 / 2`. -/
theorem binEntropyTwo_lt_one {p : ℝ} (hne : p ≠ 1 / 2) : binEntropyTwo p < 1 := by
  rw [binEntropyTwo_apply]
  refine (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.binEntropy_lt_log_two.mpr ?_)
  simpa only [one_div] using hne

/-- Strict monotonicity of `binEntropyTwo` on `[0, 1 / 2]`. -/
theorem strictMonoOn_binEntropyTwo : StrictMonoOn binEntropyTwo (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binEntropyTwo_apply, binEntropyTwo_apply]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos (by norm_num))
  exact Real.binEntropy_strictMonoOn (by simpa only [one_div] using hx)
    (by simpa only [one_div] using hy) hxy

/-- Strict antitonicity of `binEntropyTwo` on `[1 / 2, 1]`. -/
theorem strictAntiOn_binEntropyTwo : StrictAntiOn binEntropyTwo (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [binEntropyTwo_apply, binEntropyTwo_apply]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos (by norm_num))
  exact Real.binEntropy_strictAntiOn (by simpa only [one_div] using hx)
    (by simpa only [one_div] using hy) hxy

/-- Derivative of `binEntropyTwo` at any `p ∉ {0, 1}`. -/
theorem hasDerivAt_binEntropyTwo {p : ℝ} (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) :
    HasDerivAt binEntropyTwo (Real.logb 2 (1 - p) - Real.logb 2 p) p := by
  rw [binEntropyTwo_def]
  convert (Real.hasDerivAt_binEntropy hp₀ hp₁).div_const (Real.log 2) using 1
  simp [Real.logb, sub_div]

private lemma two_mul_eq_two_rpow_one_add_logb {x : ℝ} (hx : 0 < x) :
    2 * x = (2 : ℝ) ^ (1 + Real.logb 2 x) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- Exponential tilting identity `((2 p₀)^{p₀} (2 (1 - p₀))^{1 - p₀})^D = 2^{D (1 - H(p₀))}`
for `p₀ ∈ (0, 1)`. -/
theorem rpow_tilt_eq_two_rpow_one_sub_binEntropyTwo {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (D : ℝ) :
    ((2 * p₀) ^ p₀ * (2 * (1 - p₀)) ^ (1 - p₀)) ^ D =
      (2 : ℝ) ^ (D * (1 - binEntropyTwo p₀)) := by
  have hp1 : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
  rw [two_mul_eq_two_rpow_one_add_logb hp₀.1, two_mul_eq_two_rpow_one_add_logb hp1,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num), binEntropyTwo_eq_logb]
  congr 1; ring

/-- Factored exponential tilting identity
`(2 p₀)^D ((1 - p₀) / p₀)^{(1 - p₀) D} = 2^{D (1 - H(p₀))}` for `p₀ ∈ (0, 1)`. -/
theorem mul_div_rpow_tilt_eq_two_rpow_one_sub_binEntropyTwo {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (D : ℝ) :
    (2 * p₀) ^ D * ((1 - p₀) / p₀) ^ ((1 - p₀) * D) =
      (2 : ℝ) ^ (D * (1 - binEntropyTwo p₀)) := by
  have hp1 : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
  have hdiv : (1 - p₀) / p₀ = (2 : ℝ) ^ (Real.logb 2 (1 - p₀) - Real.logb 2 p₀) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp1,
      Real.rpow_logb (by norm_num) (by norm_num) hp₀.1]
  rw [two_mul_eq_two_rpow_one_add_logb hp₀.1, hdiv, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), binEntropyTwo_eq_logb]
  congr 1; ring

/-! ### Uniform Measure Formula and First-Moment Bridge for `erdosRenyiHalf` -/

private lemma edgeSet_ncard_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private lemma edgeSet_ncard_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical rw [edgeSet_ncard_eq_card_edgeFinset]; exact G.card_edgeFinset_le_card_choose_two

/-- Singleton probability `(erdosRenyiHalf n).real {G} = (1 / 2) ^ (n.choose 2)` on
`SimpleGraph (Fin n)`. -/
theorem erdosRenyiHalf_real_singleton {n : ℕ} (G : SimpleGraph (Fin n)) :
    (erdosRenyiHalf n).real {G} = (1 / 2 : ℝ) ^ (n.choose 2) := by
  rw [SimpleGraph.binomialRandom_real_singleton, coe_halfProb, Fintype.card_fin]
  have hle : G.edgeSet.ncard ≤ n.choose 2 := by
    simpa only [Fintype.card_fin] using edgeSet_ncard_le_choose_two G
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]

/-- Uniform counting probability formula `(erdosRenyiHalf n).real S = S.ncard / 2 ^ (n.choose 2)`
for any event `S : Set (SimpleGraph (Fin n))`. -/
theorem erdosRenyiHalf_real_apply {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    (erdosRenyiHalf n).real S = (S.ncard : ℝ) / (2 : ℝ) ^ (n.choose 2) := by
  classical
  let hfin : S.Finite := Set.toFinite S
  have hmeas : erdosRenyiHalf n S = ∑ G ∈ hfin.toFinset, erdosRenyiHalf n {G} := by
    simpa [Set.Finite.coe_toFinset] using
      (sum_measure_singleton (μ := erdosRenyiHalf n) (s := hfin.toFinset)).symm
  rw [measureReal_def, hmeas, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp only [← measureReal_def, erdosRenyiHalf_real_singleton, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card S hfin, one_div, inv_pow]
  rw [div_eq_mul_inv]

/-- Exact finite-sum expectation formula for `erdosRenyiHalf n`. -/
theorem integral_erdosRenyiHalf_eq_sum {n : ℕ} (Z : SimpleGraph (Fin n) → ℝ) :
    ∫ G, Z G ∂erdosRenyiHalf n =
      (∑ G : SimpleGraph (Fin n), Z G) / (2 : ℝ) ^ (n.choose 2) := by
  rw [integral_fintype (f := Z) (μ := erdosRenyiHalf n) Integrable.of_finite]
  simp only [smul_eq_mul, erdosRenyiHalf_real_singleton]
  rw [← Finset.mul_sum, one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-- First-moment / Markov inequality bridge on `SimpleGraph (Fin n)` under `erdosRenyiHalf n`. -/
theorem erdosRenyiHalf_real_le_div {n : ℕ} {Z : SimpleGraph (Fin n) → ℝ}
    {E : Set (SimpleGraph (Fin n))} {c : ℝ} (hZ : ∀ G, 0 ≤ Z G) (hc : 0 < c)
    (hE : ∀ G ∈ E, c ≤ Z G) :
    (erdosRenyiHalf n).real E ≤
      ((∑ G : SimpleGraph (Fin n), Z G) / (2 : ℝ) ^ (n.choose 2)) / c := by
  classical
  let hfin : E.Finite := Set.toFinite E
  have hcard : c * (E.ncard : ℝ) ≤ ∑ G : SimpleGraph (Fin n), Z G :=
    calc c * (E.ncard : ℝ) = ∑ _ ∈ hfin.toFinset, c := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E hfin, mul_comm]
      _ ≤ ∑ G ∈ hfin.toFinset, Z G :=
          Finset.sum_le_sum fun G hG ↦ hE G ((Set.Finite.mem_toFinset hfin).mp hG)
      _ ≤ ∑ G : SimpleGraph (Fin n), Z G := Finset.sum_le_univ_sum_of_nonneg hZ
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (n.choose 2) := by positivity
  rw [erdosRenyiHalf_real_apply, le_div_iff₀ hc, mul_comm _ c, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcard hpow.le

/-! ### Induced Edge Density, Cliques, and Exact-Size Subset Averaging -/

/-- Nonnegativity of `inducedEdgeDensity G S` for all `G` and `S`. -/
theorem inducedEdgeDensity_nonneg {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    0 ≤ inducedEdgeDensity G S := by
  rw [inducedEdgeDensity_apply]; positivity

/-- Upper bound `inducedEdgeDensity G S ≤ 1` for all `G` and `S`. -/
theorem inducedEdgeDensity_le_one {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeDensity G S ≤ 1 := by
  rw [inducedEdgeDensity_apply]
  rcases Nat.lt_or_ge S.card 2 with hlt | hge
  · simp [Nat.choose_eq_zero_of_lt hlt]
  · refine (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hge))).mpr ?_
    have hcard : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
    exact_mod_cast (hcard ▸ edgeSet_ncard_le_choose_two (G.induce (S : Set V)))

/-- An induced subgraph `G[S]` on `2 ≤ S.card` vertices has edge density `1` if and only if `S`
is a clique in `G`. -/
theorem inducedEdgeDensity_eq_one_iff_isClique {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : 2 ≤ S.card) :
    inducedEdgeDensity G S = 1 ↔ G.IsClique (S : Set V) := by
  classical
  rw [inducedEdgeDensity_apply, div_eq_one_iff_eq (Nat.cast_pos.mpr (Nat.choose_pos hS)).ne']
  norm_cast
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have hcardS : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  have htop : (⊤ : SimpleGraph ↥(S : Set V)).edgeFinset.card = S.card.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcardS]
  have hsub : (G.induce (S : Set V)).edgeFinset ⊆ (⊤ : SimpleGraph ↥(S : Set V)).edgeFinset :=
    fun _ he ↦ mem_edgeFinset.mpr (edgeSet_top.symm ▸
      (G.induce (S : Set V)).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
  refine ⟨fun heq u hu v hv huv ↦ ?_, fun hcl ↦ ?_⟩
  · have hset := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : s((⟨u, hu⟩ : ↥(S : Set V)), ⟨v, hv⟩) ∈ (G.induce (S : Set V)).edgeFinset := by
      rw [hset, mem_edgeFinset, edgeSet_top]; simpa [Sym2.IsDiag] using huv
    simpa [mem_edgeFinset] using hmem
  · rw [Finset.Subset.antisymm hsub fun e he ↦ ?_, htop]
    rw [mem_edgeFinset, edgeSet_top] at he; rw [mem_edgeFinset]
    induction e using Sym2.ind with | _ x y =>
    exact hcl x.2 y.2 (Subtype.coe_ne_coe.mpr (by simpa using he))

/-- On `2 ≤ S.card` vertices, `1 ≤ inducedEdgeDensity G S` holds if and only if `S` is a clique
in `G`. -/
theorem one_le_inducedEdgeDensity_iff_isClique {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : 2 ≤ S.card) :
    1 ≤ inducedEdgeDensity G S ↔ G.IsClique (S : Set V) := by
  rw [← inducedEdgeDensity_eq_one_iff_isClique hS]
  exact ⟨fun h ↦ le_antisymm (inducedEdgeDensity_le_one G S) h, fun h ↦ h.ge⟩

/-- Twice the number of induced edges on `T` equals the number of adjacent ordered vertex pairs in
`T × T`. -/
theorem two_mul_induce_edgeSet_ncard {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    2 * (G.induce (T : Set V)).edgeSet.ncard =
      {p : V × V | p.1 ∈ T ∧ p.2 ∈ T ∧ G.Adj p.1 p.2}.ncard := by
  classical
  have hfin : {p : V × V | p.1 ∈ T ∧ p.2 ∈ T ∧ G.Adj p.1 p.2} =
      ↑((T ×ˢ T).filter fun p ↦ G.Adj p.1 p.2) := by ext ⟨u, v⟩; simp [and_assoc]
  rw [hfin, Set.ncard_coe_finset, edgeSet_ncard_eq_card_edgeFinset,
    SimpleGraph.two_mul_card_edgeFinset]
  refine Finset.card_bij (fun p _ ↦ ((p.1 : V), (p.2 : V)))
    (fun ⟨x, y⟩ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩,
      (Finset.mem_filter.mp hp).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
      (Subtype.ext (Prod.mk.inj h).2)) fun ⟨u, v⟩ hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨huv, hadj⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

private lemma card_powersetCard_containing_pair {V : Type*} [DecidableEq V] {S : Finset V}
    {u v : V} {k : ℕ} (hk : 2 ≤ k) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    ((S.powersetCard k).filter fun S' ↦ u ∈ S' ∧ v ∈ S').card =
      (S.card - 2).choose (k - 2) := by
  let P0 : Finset V := {u, v}
  have hP0 : P0.card = 2 := Finset.card_pair huv
  have hpair : ∀ {A : Finset V}, u ∈ A → v ∈ A → P0 ⊆ A := fun ha hb x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact ha
    · exact Finset.mem_singleton.mp hx ▸ hb
  have hsd : ∀ {A : Finset V}, P0 ⊆ A → (A \ P0).card = A.card - 2 := fun hA ↦ by
    have := Finset.card_sdiff_add_card_eq_card hA; omega
  rw [← hsd (hpair hu hv), ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S' _ ↦ S' \ P0) (fun S' hS' ↦ ?_) (fun S₁ h1 S₂ h2 heq ↦ ?_)
    fun T hT ↦ ?_
  · rcases Finset.mem_filter.mp hS' with ⟨hpow, hu', hv'⟩
    rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, hcard⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl,
      by rw [hsd (hpair hu' hv'), hcard]⟩
  · rw [← Finset.sdiff_union_of_subset (hpair (Finset.mem_filter.mp h1).2.1
      (Finset.mem_filter.mp h1).2.2), ← Finset.sdiff_union_of_subset
      (hpair (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h2).2.2), heq]
  · rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hdisj : Disjoint T P0 := Disjoint.mono_left hTsub Finset.sdiff_disjoint
    refine ⟨T ∪ P0, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hTsub.trans Finset.sdiff_subset) (hpair hu hv), ?_⟩,
      Finset.mem_union_right _ (by simp [P0]), Finset.mem_union_right _ (by simp [P0])⟩,
      Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hTcard, Finset.card_pair huv]; omega

/-- Exact-size subset averaging for induced edge density: if `2 ≤ k ≤ S.card` and
`η ≤ inducedEdgeDensity G S`, then `S` contains a `k`-element subset `S'` with
`η ≤ inducedEdgeDensity G S'`. -/
theorem exists_subset_card_eq_inducedEdgeDensity_ge {V : Type*} (G : SimpleGraph V) (S : Finset V)
    {k : ℕ} {η : ℝ} (hk : 2 ≤ k) (hkS : k ≤ S.card) (hη : η ≤ inducedEdgeDensity G S) :
    ∃ S' ⊆ S, S'.card = k ∧ η ≤ inducedEdgeDensity G S' := by
  classical
  have hflt : ∀ T : Finset V, 2 * (G.induce (T : Set V)).edgeSet.ncard =
      ((T ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card := fun T ↦ by
    rw [two_mul_induce_edgeSet_ncard, ← Set.ncard_coe_finset]
    congr 1; ext ⟨u, v⟩; simp [and_assoc]
  let P := (S ×ˢ S).filter fun p ↦ G.Adj p.1 p.2
  have hsum_twice : ∑ S' ∈ S.powersetCard k, 2 * (G.induce (S' : Set V)).edgeSet.ncard =
      2 * (G.induce (S : Set V)).edgeSet.ncard * (S.card - 2).choose (k - 2) := by
    simp only [hflt]
    have hcongr : ∀ S' ∈ S.powersetCard k, ((S' ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) =
        P.filter fun p ↦ p.1 ∈ S' ∧ p.2 ∈ S' := fun S' hS' ↦ by
      have hsub := (Finset.mem_powersetCard.mp hS').1; ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨hu, hv⟩, ha⟩ ↦ ⟨⟨⟨hsub hu, hsub hv⟩, ha⟩, hu, hv⟩,
        fun ⟨⟨_, ha⟩, hu, hv⟩ ↦ ⟨⟨hu, hv⟩, ha⟩⟩
    calc ∑ S' ∈ S.powersetCard k, ((S' ×ˢ S').filter fun p ↦ G.Adj p.1 p.2).card
        = ∑ S' ∈ S.powersetCard k, ∑ p ∈ P, if p.1 ∈ S' ∧ p.2 ∈ S' then 1 else 0 :=
          Finset.sum_congr rfl fun S' hS' ↦ by rw [hcongr S' hS', Finset.card_filter]
      _ = ∑ p ∈ P, ((S.powersetCard k).filter fun S' ↦ p.1 ∈ S' ∧ p.2 ∈ S').card := by
          rw [Finset.sum_comm]; simp only [Finset.card_filter]
      _ = ∑ _ ∈ P, (S.card - 2).choose (k - 2) := Finset.sum_congr rfl fun ⟨u, v⟩ hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨huvS, hadj⟩
          rcases Finset.mem_product.mp huvS with ⟨hu, hv⟩
          exact card_powersetCard_containing_pair hk hu hv (G.ne_of_adj hadj)
      _ = P.card * (S.card - 2).choose (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_edges : ∑ S' ∈ S.powersetCard k, (G.induce (S' : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard * (S.card - 2).choose (k - 2) := by
    rw [← Finset.mul_sum, mul_assoc] at hsum_twice
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hsum_twice
  have hk2_pos : (0 : ℝ) < (k.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hS2_ne : (S.card.choose 2 : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (le_trans hk hkS))).ne'
  have havg : ∑ S' ∈ S.powersetCard k, inducedEdgeDensity G S' =
      ∑ _ ∈ S.powersetCard k, inducedEdgeDensity G S := by
    rw [Finset.sum_congr rfl (fun S' hS' ↦ by
        rw [inducedEdgeDensity_apply, (Finset.mem_powersetCard.mp hS').2]),
      ← Finset.sum_div, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      inducedEdgeDensity_apply, (by exact_mod_cast hsum_edges :
        (∑ x ∈ S.powersetCard k, ((G.induce (x : Set V)).edgeSet.ncard : ℝ)) =
          ((G.induce (S : Set V)).edgeSet.ncard : ℝ) * ((S.card - 2).choose (k - 2) : ℝ)),
      div_eq_iff hk2_pos.ne']
    have hch : (S.card.choose k : ℝ) * (k.choose 2 : ℝ) =
        (S.card.choose 2 : ℝ) * ((S.card - 2).choose (k - 2) : ℝ) := by
      exact_mod_cast Nat.choose_mul hk (n := S.card)
    field_simp [hS2_ne]; nlinarith [hch]
  obtain ⟨S', hS', hge⟩ := Finset.exists_le_of_sum_le
    (Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hkS)) havg.ge
  rcases Finset.mem_powersetCard.mp hS' with ⟨hsub, hcard⟩
  exact ⟨S', hsub, hcard, le_trans hη hge⟩

/-- For any positive size coefficient `0 < α`, achieving induced edge density `1` is equivalent to
achieving cliques. -/
theorem achievesDense_one_iff_achievesClique {δ α : ℝ} {ℓ : ℕ∞} (hα : 0 < α) :
    AchievesDense δ ℓ 1 α ↔ AchievesClique δ ℓ α := by
  rw [achievesDense_iff, achievesClique_iff]
  refine ⟨fun ⟨alg, hbud, hprob⟩ ↦ ⟨alg, hbud, tendsto_of_tendsto_of_tendsto_of_le_of_le' hprob
    tendsto_const_nhds (Eventually.of_forall fun n ↦ measureReal_mono
      (fun G ⟨hunc, hc2, hd, hs⟩ ↦ ⟨hunc, (one_le_inducedEdgeDensity_iff_isClique hc2).mp hd, hs⟩)
      (measure_ne_top _ _)) (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩, ?_⟩
  rintro ⟨alg, hbud, hprob⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ α * Real.logb 2 (n : ℝ) :=
    (Filter.Tendsto.const_mul_atTop hα ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop 2
  refine ⟨alg, hbud, hprob.congr' (hlog.mono fun n hn ↦ ?_)⟩
  congr 1; ext G
  refine ⟨fun ⟨hunc, hcl, hs⟩ ↦ ?_, fun ⟨hunc, hc2, hd, hs⟩ ↦
    ⟨hunc, (one_le_inducedEdgeDensity_iff_isClique hc2).mp hd, hs⟩⟩
  have hc2 : 2 ≤ ((alg n).2.output G).card := by exact_mod_cast le_trans hn hs
  exact ⟨hunc, hc2, (one_le_inducedEdgeDensity_iff_isClique hc2).mpr hcl, hs⟩

/-! ### Probability-`1 / 2` Threshold Definitions and Query-Independent Upper Bounds -/

/-- Asymptotic achievability of cliques of size `α log₂ n` in `G(n, 1 / 2)` with probability at
least `1 / 2` eventually, using at most `ℓ` rounds and at most `n ^ δ` edge queries. -/
def AchievesCliqueProbHalf (δ : ℝ) (ℓ : ℕ∞) (α : ℝ) : Prop :=
  ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
    (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
      ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
    ∀ᶠ n in atTop, 1 / 2 ≤ (erdosRenyiHalf n).real
      {G : SimpleGraph (Fin n) |
        (alg n).2.Uncovers G ((alg n).2.output G) ∧
        G.IsClique (((alg n).2.output G : Finset (Fin n)) : Set (Fin n)) ∧
        α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}

theorem achievesCliqueProbHalf_iff (δ : ℝ) (ℓ : ℕ∞) (α : ℝ) :
    AchievesCliqueProbHalf δ ℓ α ↔
      ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
        (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
          ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
        ∀ᶠ n in atTop, 1 / 2 ≤ (erdosRenyiHalf n).real
          {G : SimpleGraph (Fin n) |
            (alg n).2.Uncovers G ((alg n).2.output G) ∧
            G.IsClique (((alg n).2.output G : Finset (Fin n)) : Set (Fin n)) ∧
            α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)} := by
  rfl

/-- Asymptotic achievability of induced subgraphs of size `α log₂ n` and edge density `η` in
`G(n, 1 / 2)` with probability at least `1 / 2` eventually, using at most `ℓ` rounds and `n ^ δ`
edge queries. -/
def AchievesDenseProbHalf (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) : Prop :=
  ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
    (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
      ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
    ∀ᶠ n in atTop, 1 / 2 ≤ (erdosRenyiHalf n).real
      {G : SimpleGraph (Fin n) |
        (alg n).2.Uncovers G ((alg n).2.output G) ∧
        2 ≤ ((alg n).2.output G).card ∧
        η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
        α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}

theorem achievesDenseProbHalf_iff (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    AchievesDenseProbHalf δ ℓ η α ↔
      ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
        (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
          ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
        ∀ᶠ n in atTop, 1 / 2 ≤ (erdosRenyiHalf n).real
          {G : SimpleGraph (Fin n) |
            (alg n).2.Uncovers G ((alg n).2.output G) ∧
            2 ≤ ((alg n).2.output G).card ∧
            η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
            α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)} := by
  rfl

/-- High-probability clique achievability implies probability-`1 / 2` clique achievability. -/
theorem achievesCliqueProbHalf_of_achievesClique {δ α : ℝ} {ℓ : ℕ∞}
    (h : AchievesClique δ ℓ α) : AchievesCliqueProbHalf δ ℓ α := by
  rcases (achievesClique_iff δ ℓ α).mp h with ⟨alg, hbud, hprob⟩
  exact ⟨alg, hbud, (hprob.eventually (Ioi_mem_nhds (by norm_num))).mono fun _ hn ↦ hn.le⟩

/-- High-probability dense-subgraph achievability implies probability-`1 / 2` dense-subgraph
achievability. -/
theorem achievesDenseProbHalf_of_achievesDense {δ η α : ℝ} {ℓ : ℕ∞}
    (h : AchievesDense δ ℓ η α) : AchievesDenseProbHalf δ ℓ η α := by
  rcases (achievesDense_iff δ ℓ η α).mp h with ⟨alg, hbud, hprob⟩
  exact ⟨alg, hbud, (hprob.eventually (Ioi_mem_nhds (by norm_num))).mono fun _ hn ↦ hn.le⟩

/-- Zero clique size coefficient is unconditionally achievable via the empty 0-round algorithm. -/
theorem achievesClique_zero (δ : ℝ) (ℓ : ℕ∞) : AchievesClique δ ℓ 0 := by
  rw [achievesClique_iff]
  exact ⟨fun _ ↦ ⟨0, .done ∅⟩, Eventually.of_forall fun n ↦
    ⟨bot_le, fun _ ↦ by simpa using Real.rpow_nonneg (Nat.cast_nonneg n) δ⟩,
    tendsto_const_nhds.congr fun _ ↦ by simp⟩

private lemma erdosRenyiHalf_real_dense_subset_le {n : ℕ} (T : Finset (Fin n)) {η : ℝ}
    (hη₀ : 1 / 2 < η) (hη₁ : η ≤ 1) (hT : 2 ≤ T.card) :
    (erdosRenyiHalf n).real {G : SimpleGraph (Fin n) | η ≤ inducedEdgeDensity G T} ≤
      (2 : ℝ) ^ (-((T.card.choose 2 : ℕ) : ℝ) * (1 - binEntropyTwo η)) := by
  let D : ℕ := T.card.choose 2
  have hTcard : Fintype.card ↥(T : Set (Fin n)) = T.card := Fintype.card_coe T
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hT)
  have hmap := SimpleGraph.map_comap_binomialRandom
    (Subtype.val_injective (p := (· ∈ (T : Set (Fin n))))) halfProb
  have heq_prob : (erdosRenyiHalf n).real {G : SimpleGraph (Fin n) | η ≤ inducedEdgeDensity G T} =
      (SimpleGraph.binomialRandom ↥(T : Set (Fin n)) halfProb).real
        {H : SimpleGraph ↥(T : Set (Fin n)) | η * (D : ℝ) ≤ (H.edgeSet.ncard : ℝ)} := by
    have hpre : {G : SimpleGraph (Fin n) | η ≤ inducedEdgeDensity G T} =
        SimpleGraph.comap (Subtype.val : ↥(T : Set (Fin n)) → Fin n) ⁻¹'
          {H | η * (D : ℝ) ≤ (H.edgeSet.ncard : ℝ)} := by
      ext G; simp only [Set.mem_preimage, inducedEdgeDensity_apply, D]; exact le_div_iff₀ hD_pos
    rw [hpre, ← hmap, measureReal_def, measureReal_def,
      Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite _).measurableSet]
  rw [heq_prob]
  rcases eq_or_lt_of_le hη₁ with rfl | hη_lt
  · simp only [one_mul, binEntropyTwo_one, sub_zero, mul_one]
    have hsub : {H : SimpleGraph ↥(T : Set (Fin n)) | (D : ℝ) ≤ (H.edgeSet.ncard : ℝ)} ⊆
        {H | H.edgeSet.ncard = D} := fun H hH ↦
      le_antisymm (by simpa only [D, hTcard] using edgeSet_ncard_le_choose_two H)
        (by exact_mod_cast hH)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
    rw [SimpleGraph.binomialRandom_real_edgeSet_ncard_eq, hTcard, coe_halfProb]
    simp only [D, le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      pow_zero, mul_one, one_div, inv_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  · have hη_pos : 0 < η := by linarith
    let c : ℝ := (2 : ℝ) ^ ((D : ℝ) * (1 - binEntropyTwo η))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
    let Mset : Finset ℕ := (Finset.range (D + 1)).filter fun m : ℕ ↦ η * (D : ℝ) ≤ (m : ℝ)
    have hdecomp : {H : SimpleGraph ↥(T : Set (Fin n)) | η * (D : ℝ) ≤ (H.edgeSet.ncard : ℝ)} =
        ⋃ m ∈ Mset, {H | H.edgeSet.ncard = m} := by
      ext H; simp only [Mset, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun hH ↦ ⟨H.edgeSet.ncard, ⟨Nat.lt_succ_of_le
        (by simpa only [D, hTcard] using edgeSet_ncard_le_choose_two H), hH⟩, rfl⟩, ?_⟩
      rintro ⟨m, ⟨_, hm⟩, heq⟩
      change η * (D : ℝ) ≤ (H.edgeSet.ncard : ℝ)
      have heq' : H.edgeSet.ncard = m := heq
      rw [heq']; exact hm
    have hterm : ∀ m ∈ Mset, c * (SimpleGraph.binomialRandom ↥(T : Set (Fin n)) halfProb).real
        {H | H.edgeSet.ncard = m} ≤ (D.choose m : ℝ) * η ^ m * (1 - η) ^ (D - m) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_rng, hm_ge⟩
      have hm_le : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_rng)
      rw [SimpleGraph.binomialRandom_real_edgeSet_ncard_eq, hTcard, coe_halfProb]
      simp only [D, hm_le, ↓reduceIte]
      have hc_le : c ≤ (2 * η) ^ m * (2 * (1 - η)) ^ (D - m) := by
        have h1 := rpow_tilt_eq_two_rpow_one_sub_binEntropyTwo ⟨hη_pos, hη_lt⟩ (D : ℝ)
        change (2 : ℝ) ^ ((D : ℝ) * (1 - binEntropyTwo η)) ≤ _
        rw [← h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast]
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hm_ge)
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) ?_)
          (by positivity) (by positivity)
        rw [Nat.cast_sub hm_le]; linarith
      refine (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq ?_
      have h2m : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have h2dm : (2 : ℝ) ^ (D - m) * (1 / 2 : ℝ) ^ (D - m) = 1 := by rw [← mul_pow]; norm_num
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_pow, mul_pow]
      calc (2 ^ m * η ^ m * (2 ^ (D - m) * (1 - η) ^ (D - m))) *
            ((D.choose m : ℝ) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (D - m))
          = (D.choose m : ℝ) * ((2 : ℝ) ^ m * (1 / 2) ^ m) *
              ((2 : ℝ) ^ (D - m) * (1 / 2) ^ (D - m)) * η ^ m * (1 - η) ^ (D - m) := by ring
        _ = (D.choose m : ℝ) * η ^ m * (1 - η) ^ (D - m) := by rw [h2m, h2dm]; ring
    have hbound : c * (SimpleGraph.binomialRandom ↥(T : Set (Fin n)) halfProb).real
        {H | η * (D : ℝ) ≤ (H.edgeSet.ncard : ℝ)} ≤ 1 := by
      rw [hdecomp]
      calc c * (SimpleGraph.binomialRandom ↥(T : Set (Fin n)) halfProb).real _
          ≤ c * ∑ m ∈ Mset, (SimpleGraph.binomialRandom ↥(T : Set (Fin n)) halfProb).real
              {H | H.edgeSet.ncard = m} :=
            mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le Mset _) hc_pos.le
        _ ≤ ∑ m ∈ Mset, (D.choose m : ℝ) * η ^ m * (1 - η) ^ (D - m) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Finset.range (D + 1), (D.choose m : ℝ) * η ^ m * (1 - η) ^ (D - m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              by positivity
        _ = (η + (1 - η)) ^ D := by rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := by norm_num
    rw [neg_mul, Real.rpow_neg (by norm_num)]
    simpa only [c, D, mul_one] using (le_inv_mul_iff₀ hc_pos).mpr hbound

/-- Query-independent upper bound `α ≤ 2 / (1 - H(η))` for probability-`1 / 2` dense-subgraph
achievability (`η ∈ (1 / 2, 1]`). -/
theorem achievesDenseProbHalf_le_two_div {δ η α : ℝ} {ℓ : ℕ∞} (hη₀ : 1 / 2 < η)
    (hη₁ : η ≤ 1) (h : AchievesDenseProbHalf δ ℓ η α) :
    α ≤ 2 / (1 - binEntropyTwo η) := by
  by_contra hlt; push Not at hlt
  have h1mH : 0 < 1 - binEntropyTwo η := sub_pos.mpr (binEntropyTwo_lt_one (ne_of_gt hη₀))
  have hα_pos : 0 < α := lt_trans (div_pos (by norm_num) h1mH) hlt
  have hgap : 0 < α * (1 - binEntropyTwo η) / 2 - 1 := by
    linarith [(div_lt_iff₀ h1mH).mp hlt]
  rcases h with ⟨alg, _, hprob⟩
  obtain ⟨n, hn_prob, hn_log⟩ := (hprob.and (((Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (2 / α) ((2 + (1 - binEntropyTwo η) / 2) / (α * (1 - binEntropyTwo η) / 2 - 1))))).exists
  have hlog_ge1 : 2 / α ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_left _ _) hn_log
  have hlog_ge2 := le_trans (le_max_right _ _) hn_log
  let k : ℕ := ⌈α * Real.logb 2 (n : ℝ)⌉₊
  have hk_ge_real : α * Real.logb 2 (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : 2 ≤ k := by
    have h2 : (2 : ℝ) ≤ α * Real.logb 2 (n : ℝ) := by
      rwa [div_le_iff₀ hα_pos, mul_comm] at hlog_ge1
    exact_mod_cast le_trans h2 hk_ge_real
  let Pset : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : {G : SimpleGraph (Fin n) | (alg n).2.Uncovers G ((alg n).2.output G) ∧
      2 ≤ ((alg n).2.output G).card ∧ η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
      α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)} ⊆
      ⋃ T ∈ Pset, {G | η ≤ inducedEdgeDensity G T} := fun G ⟨_, _, hdens, hsize⟩ ↦ by
    obtain ⟨T, _, hTcard, hTdens⟩ := exists_subset_card_eq_inducedEdgeDensity_ge G
      ((alg n).2.output G) hk2 (Nat.ceil_le.mpr hsize) hdens
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩) hTdens
  have hle_sum : (erdosRenyiHalf n).real {G | (alg n).2.Uncovers G ((alg n).2.output G) ∧
      2 ≤ ((alg n).2.output G).card ∧ η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
      α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)} ≤
      (n : ℝ) ^ k * (2 : ℝ) ^ (-((k.choose 2 : ℕ) : ℝ) * (1 - binEntropyTwo η)) := by
    calc (erdosRenyiHalf n).real _
        ≤ ∑ T ∈ Pset, (erdosRenyiHalf n).real {G | η ≤ inducedEdgeDensity G T} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le Pset _)
      _ ≤ ∑ _ ∈ Pset, (2 : ℝ) ^ (-((k.choose 2 : ℕ) : ℝ) * (1 - binEntropyTwo η)) :=
          Finset.sum_le_sum fun T hT ↦ by
            have hTc := (Finset.mem_powersetCard.mp hT).2
            simpa only [hTc] using erdosRenyiHalf_real_dense_subset_le T hη₀ hη₁ (hTc ▸ hk2)
      _ ≤ (n : ℝ) ^ k * (2 : ℝ) ^ (-((k.choose 2 : ℕ) : ℝ) * (1 - binEntropyTwo η)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_pow n k) (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hn0; push Not at hn0
    have hn_eq : n = 0 := by exact_mod_cast le_antisymm hn0 (Nat.cast_nonneg n)
    subst hn_eq; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hα_pos,
      show Real.logb 2 (0 : ℝ) = 0 by simp]
  have hpow_eq : (n : ℝ) ^ k * (2 : ℝ) ^ (-((k.choose 2 : ℕ) : ℝ) * (1 - binEntropyTwo η)) =
      (2 : ℝ) ^ ((k : ℝ) *
        (Real.logb 2 (n : ℝ) - ((k : ℝ) - 1) / 2 * (1 - binEntropyTwo η))) := by
    have hn_eq : (n : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
      rw [← Real.rpow_natCast, mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [hn_eq, ← Real.rpow_add (by norm_num), Nat.cast_choose_two]; congr 1; ring
  have hexp :
      (k : ℝ) * (Real.logb 2 (n : ℝ) - ((k : ℝ) - 1) / 2 * (1 - binEntropyTwo η)) ≤ -2 := by
    have h1 := (div_le_iff₀ hgap).mp hlog_ge2
    dsimp only [Function.comp_apply] at h1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) hk2
    have hmul : (α * Real.logb 2 (n : ℝ) - 1) * (1 - binEntropyTwo η) ≤
        ((k : ℝ) - 1) * (1 - binEntropyTwo η) :=
      mul_le_mul_of_nonneg_right (by linarith) h1mH.le
    have hinner : Real.logb 2 (n : ℝ) - ((k : ℝ) - 1) / 2 * (1 - binEntropyTwo η) ≤ -2 := by
      linarith
    nlinarith
  have hle_q : (2 : ℝ) ^
      ((k : ℝ) * (Real.logb 2 (n : ℝ) - ((k : ℝ) - 1) / 2 * (1 - binEntropyTwo η))) ≤ 1 / 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (by norm_num)
  linarith [hle_sum, hpow_eq, hle_q, hn_prob]

/-- Trivial query-independent upper bound `α ≤ 2 / (1 - H(η))` for dense subgraphs of edge
density `η ∈ (1 / 2, 1]` in `G(n, 1 / 2)`. -/
theorem achievesDense_le_two_div {δ η α : ℝ} {ℓ : ℕ∞} (hη₀ : 1 / 2 < η) (hη₁ : η ≤ 1)
    (h : AchievesDense δ ℓ η α) : α ≤ 2 / (1 - binEntropyTwo η) :=
  achievesDenseProbHalf_le_two_div hη₀ hη₁ (achievesDenseProbHalf_of_achievesDense h)

/-- Query-independent upper bound `α ≤ 2` for probability-`1 / 2` clique achievability. -/
theorem achievesCliqueProbHalf_le_two {δ α : ℝ} {ℓ : ℕ∞}
    (h : AchievesCliqueProbHalf δ ℓ α) : α ≤ 2 := by
  rcases le_or_gt α 0 with hle | hpos
  · linarith
  · rcases h with ⟨alg, hbud, hprob⟩
    have hlog : ∀ᶠ n : ℕ in atTop, 2 ≤ α * Real.logb 2 (n : ℝ) :=
      (Filter.Tendsto.const_mul_atTop hpos ((Real.tendsto_logb_atTop (by norm_num)).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop 2
    have hd : AchievesDenseProbHalf δ ℓ 1 α := ⟨alg, hbud, (hprob.and hlog).mono
      fun n ⟨hn_prob, hn_log⟩ ↦ hn_prob.trans <| measureReal_mono (fun G ⟨hunc, hcl, hs⟩ ↦
        have hc2 : 2 ≤ ((alg n).2.output G).card := by exact_mod_cast le_trans hn_log hs
        ⟨hunc, hc2, (one_le_inducedEdgeDensity_iff_isClique hc2).mpr hcl, hs⟩)
        (measure_ne_top _ _)⟩
    simpa [binEntropyTwo_one] using achievesDenseProbHalf_le_two_div (by norm_num) le_rfl hd

/-- Trivial query-independent upper bound `α ≤ 2` for cliques in `G(n, 1 / 2)`. -/
theorem achievesClique_le_two {δ α : ℝ} {ℓ : ℕ∞} (h : AchievesClique δ ℓ α) : α ≤ 2 :=
  achievesCliqueProbHalf_le_two (achievesCliqueProbHalf_of_achievesClique h)

/-- The set of achievable clique size coefficients is bounded above by `2`. -/
theorem bddAbove_achievesClique (δ : ℝ) (ℓ : ℕ∞) : BddAbove {α : ℝ | AchievesClique δ ℓ α} :=
  ⟨2, fun _ h ↦ achievesClique_le_two h⟩

/-- Global upper bound `alphaStarClique δ ℓ ≤ 2`. -/
theorem alphaStarClique_le_two (δ : ℝ) (ℓ : ℕ∞) : alphaStarClique δ ℓ ≤ 2 := by
  rw [alphaStarClique_def]
  exact csSup_le ⟨0, achievesClique_zero δ ℓ⟩ fun _ h ↦ achievesClique_le_two h

/-- The set of achievable dense-subgraph size coefficients for `η ∈ (1 / 2, 1]` is bounded above
by `2 / (1 - H(η))`. -/
theorem bddAbove_achievesDense (δ : ℝ) (ℓ : ℕ∞) {η : ℝ} (hη₀ : 1 / 2 < η) (hη₁ : η ≤ 1) :
    BddAbove {α : ℝ | AchievesDense δ ℓ η α} :=
  ⟨2 / (1 - binEntropyTwo η), fun _ h ↦ achievesDense_le_two_div hη₀ hη₁ h⟩

/-- Global upper bound `alphaStarDense δ ℓ η ≤ 2 / (1 - H(η))` for `η ∈ (1 / 2, 1]`. -/
theorem alphaStarDense_le_two_div (δ : ℝ) (ℓ : ℕ∞) {η : ℝ} (hη₀ : 1 / 2 < η) (hη₁ : η ≤ 1) :
    alphaStarDense δ ℓ η ≤ 2 / (1 - binEntropyTwo η) := by
  rw [alphaStarDense_def]
  rcases Set.eq_empty_or_nonempty {α : ℝ | AchievesDense δ ℓ η α} with hemp | hne
  · rw [hemp, Real.sSup_empty]
    have := sub_pos.mpr (binEntropyTwo_lt_one (ne_of_gt hη₀)); positivity
  · exact csSup_le hne fun _ h ↦ achievesDense_le_two_div hη₀ hη₁ h

end Papers.arxiv_2310_06826
