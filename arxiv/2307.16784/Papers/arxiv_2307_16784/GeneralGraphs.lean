module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "On bipartite coverings of
   graphs and multigraphs", arXiv:2307.16784, https://arxiv.org/abs/2307.16784v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16784.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import TauCeti.Probability.Distributions.Uniform.Finite
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bipartite Coverings of General Graphs

Probabilistic capacity lower bounds for bipartite coverings of general finite simple graphs from
Noga Alon, *On bipartite coverings of graphs and multigraphs* (`arXiv:2307.16784v1`), formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_16784.sum_prob_div_le_one` and
  `Papers.arxiv_2307_16784.sum_prob_div_le_one_discrete`: weighted union bound for a finite
  family of events in a general or discrete probability space whose pointwise multiplicity at
  each `x ∈ E_i` is at most `a_i`.
- `Papers.arxiv_2307_16784.sum_two_pow_neg_bipartiteCoverMemDegree_div_localIndepNum_le_one`:
  the intermediate random-binary-vector inequality `∑ v, 2 ^ (-x_v) / α_v ≤ 1` for any bipartite
  covering `(L, R)` of `G`.
- `Papers.arxiv_2307_16784.sum_logb_card_div_localIndepNum_le_coverCapacity` and
  `Papers.arxiv_2307_16784.sum_logb_div_localIndepNum_le_coverCapacity_fin`: Alon's
  general-graph capacity lower bound `∑ v, log₂ (|V| / α_v) ≤ coverCapacity H`.
- `Papers.arxiv_2307_16784.sum_logb_card_div_sub_degree_le_coverCapacity` and
  `Papers.arxiv_2307_16784.sum_logb_div_sub_degree_le_coverCapacity_fin`: the Katona–Szemerédi
  degree lower bound `∑ v, log₂ (|V| / (|V| - d_v)) ≤ coverCapacity H`.
- `Papers.arxiv_2307_16784.card_mul_logb_le_coverCapacity_top` and
  `Papers.arxiv_2307_16784.mul_logb_le_minCoverCapacity_one`: Hansel's `n log₂ n` lower bound
  for bipartite coverings of complete graphs.
- `Papers.arxiv_2307_16784.cycleGraph_five_katona_szemeredi_lt_alon`,
  `Papers.arxiv_2307_16784.cycleFiveBipartiteCover`, and
  `Papers.arxiv_2307_16784.seven_le_coverCapacity_of_cycleGraph_five`: concrete strict
  improvement and exact capacity `7` on the `5`-cycle `SimpleGraph.cycleGraph 5`.

## Source correspondence

- `main.tex`, lines 86–90: Hansel's complete-graph lower bound
  (`card_mul_logb_le_coverCapacity_top`, `mul_logb_le_minCoverCapacity_one`).
- `main.tex`, lines 163–169, 181–183:
  Katona–Szemerédi general-graph bound (`sum_logb_card_div_sub_degree_le_coverCapacity`,
  `sum_logb_div_sub_degree_le_coverCapacity_fin`).
- `main.tex`, lines 172–179, 382–436: Alon's
  local-independence-number strengthening (`sum_logb_card_div_localIndepNum_le_coverCapacity`,
  `sum_logb_div_localIndepNum_le_coverCapacity_fin`).
- `main.tex`, lines 350–378:
  pointwise-multiplicity event bound (`sum_prob_div_le_one`, `sum_prob_div_le_one_discrete`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_16784

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Pointwise-Multiplicity Event Lemma -/

/-- Weighted union bound on an arbitrary probability space: if `E : I → Set Ω` is a finite family
of measurable events such that every point `x ∈ E i` belongs to at most `a i` of the events `E j`,
then `∑ i, μ.real (E i) / a i ≤ 1`. -/
theorem sum_prob_div_le_one {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (a : I → ℝ)
    (ha : ∀ x i, x ∈ E i → (({j : I | x ∈ E j}.ncard : ℕ) : ℝ) ≤ a i) :
    ∑ i : I, μ.real (E i) / a i ≤ 1 := by
  classical
  let f : I → Ω → ℝ := fun i ↦ (E i).indicator (fun _ ↦ 1 / a i)
  have hf_int : ∀ i : I, Integrable (f i) μ := fun i ↦
    (integrable_const (1 / a i)).indicator (hE i)
  have hf_eq : ∀ i : I, ∫ x, f i x ∂μ = μ.real (E i) / a i := by
    intro i
    rw [integral_indicator_const (1 / a i) (hE i), smul_eq_mul, mul_one_div]
  have hpt : ∀ x : Ω, ∑ i : I, f i x ≤ 1 := by
    intro x
    let S : Finset I := Finset.univ.filter fun j : I ↦ x ∈ E j
    have hS_coe : (S : Set I) = {j : I | x ∈ E j} := by
      ext j
      simp [S]
    have hS_ncard : ({j : I | x ∈ E j}.ncard : ℕ) = #S := by
      rw [← hS_coe, Set.ncard_coe_finset]
    have hsum_eq : ∑ i : I, f i x = ∑ i ∈ S, 1 / a i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [f, Set.indicator_apply]
    rw [hsum_eq]
    by_cases hS0 : #S = 0
    · rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty]
      norm_num
    · have hSpos : (0 : ℝ) < (#S : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      calc
        ∑ i ∈ S, 1 / a i ≤ ∑ _i ∈ S, 1 / (#S : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hxEi : x ∈ E i := (Finset.mem_filter.mp hi).2
          have hai : (#S : ℝ) ≤ a i := by
            rw [← hS_ncard]
            exact ha x i hxEi
          exact one_div_le_one_div_of_le hSpos hai
        _ = (#S : ℝ) * (1 / (#S : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := mul_one_div_cancel hSpos.ne'
  calc
    ∑ i : I, μ.real (E i) / a i = ∑ i : I, ∫ x, f i x ∂μ :=
      Finset.sum_congr rfl fun i _ ↦ (hf_eq i).symm
    _ = ∫ x, (∑ i : I, f i x) ∂μ :=
      (integral_finsetSum Finset.univ fun i _ ↦ hf_int i).symm
    _ ≤ ∫ _x : Ω, (1 : ℝ) ∂μ := by
      refine integral_mono ?_ (integrable_const 1) hpt
      fun_prop
    _ = 1 := by
      simp [integral_const]

/-- Discrete probability-space form of `sum_prob_div_le_one`, requiring no measurability
hypothesis on the events `E i`. -/
theorem sum_prob_div_le_one_discrete {Ω I : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype I]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (E : I → Set Ω) (a : I → ℝ)
    (ha : ∀ x i, x ∈ E i → (({j : I | x ∈ E j}.ncard : ℕ) : ℝ) ≤ a i) :
    ∑ i : I, μ.real (E i) / a i ≤ 1 :=
  sum_prob_div_le_one μ E (fun _ ↦ MeasurableSet.of_discrete) a ha

/-! ### 2. Random Binary Vector Events and Local Independence Bound -/

/-- Event `E_v ⊆ (ι → Bool)` requiring `ω i = false` whenever `v ∈ L i` and `ω i = true`
whenever `v ∈ R i`. -/
private def compatEvent {V ι : Type*} (L R : ι → Set V) (v : V) : Set (ι → Bool) :=
  {ω | (∀ i, v ∈ L i → ω i = false) ∧ (∀ i, v ∈ R i → ω i = true)}

/-- For pairwise disjoint color classes `(L i, R i)`, the number of binary vectors in
`compatEvent L R v` equals `2 ^ (|ι| - bipartiteCoverMemDegree L R v)`. -/
private theorem ncard_compatEvent {V ι : Type*} [Fintype ι] (L R : ι → Set V)
    (hdisj : ∀ i, Disjoint (L i) (R i)) (v : V) :
    (compatEvent L R v).ncard =
      2 ^ (Fintype.card ι - SimpleGraph.bipartiteCoverMemDegree L R v) := by
  classical
  let act : Finset ι := Finset.univ.filter fun i : ι ↦ v ∈ L i ∨ v ∈ R i
  have hact_coe : (act : Set ι) = {i : ι | v ∈ L i ∨ v ∈ R i} := by
    ext i
    simp [act]
  have hact_card : #act = SimpleGraph.bipartiteCoverMemDegree L R v := by
    rw [SimpleGraph.bipartiteCoverMemDegree_def, ← hact_coe, Set.ncard_coe_finset]
  let S : Finset (ι → Bool) :=
    Finset.univ.filter fun ω : ι → Bool ↦
      (∀ i, v ∈ L i → ω i = false) ∧ (∀ i, v ∈ R i → ω i = true)
  have hS_coe : (S : Set (ι → Bool)) = compatEvent L R v := by
    ext ω
    simp [S, compatEvent]
  let e : {ω : ι → Bool // ω ∈ S} ≃ ({i : ι // i ∉ act} → Bool) :=
    { toFun := fun ω i ↦ ω.1 i.1
      invFun := fun y ↦
        ⟨fun i ↦ if hi : i ∈ act then if v ∈ L i then false else true else y ⟨i, hi⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i hvL ↦ ?_, fun i hvR ↦ ?_⟩
          · have hi : i ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hvL⟩
            simp [hi, hvL]
          · have hi : i ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hvR⟩
            have hvL : v ∉ L i := fun h ↦ Set.disjoint_left.mp (hdisj i) h hvR
            simp [hi, hvL]⟩
      left_inv := by
        rintro ⟨ω, hω⟩
        apply Subtype.ext
        funext i
        have hωP := (Finset.mem_filter.mp hω).2
        by_cases hi : i ∈ act
        · rcases (Finset.mem_filter.mp hi).2 with hvL | hvR
          · simp [hi, hvL, hωP.1 i hvL]
          · have hvL : v ∉ L i := fun h ↦ Set.disjoint_left.mp (hdisj i) h hvR
            simp [hi, hvL, hωP.2 i hvR]
        · simp [hi]
      right_inv := by
        intro y
        funext ⟨i, hi⟩
        simp [hi] }
  calc
    (compatEvent L R v).ncard = #S := by
      rw [← hS_coe, Set.ncard_coe_finset]
    _ = Fintype.card ({i : ι // i ∉ act} → Bool) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr e
    _ = 2 ^ Fintype.card {i : ι // i ∉ act} := by
      rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (Fintype.card ι - SimpleGraph.bipartiteCoverMemDegree L R v) := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hact_card]

/-- Under any bipartite covering `(L, R)` of `G`, the set `{v : V | ω ∈ compatEvent L R v}` is an
independent set of `G` for every binary vector `ω : ι → Bool`. -/
private theorem isIndepSet_compatEvent {V ι : Type*} {G : SimpleGraph V} {L R : ι → Set V}
    (hcov : G.IsBipartiteCover L R) (ω : ι → Bool) :
    G.IsIndepSet {v : V | ω ∈ compatEvent L R v} := by
  intro u hu v hv _ huv
  obtain ⟨i, ⟨huL, hvR⟩ | ⟨hvL, huR⟩⟩ := hcov.2 u v huv
  · have hfalse : ω i = false := hu.1 i huL
    have htrue : ω i = true := hv.2 i hvR
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  · have hfalse : ω i = false := hv.1 i hvL
    have htrue : ω i = true := hu.2 i huR
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

private theorem bipartiteCoverMemDegree_le_card {V ι : Type*} [Fintype ι]
    (L R : ι → Set V) (v : V) :
    SimpleGraph.bipartiteCoverMemDegree L R v ≤ Fintype.card ι := by
  rw [SimpleGraph.bipartiteCoverMemDegree_def]
  calc
    {i : ι | v ∈ L i ∨ v ∈ R i}.ncard ≤ (Set.univ : Set ι).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card ι := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Intermediate random-binary-vector inequality for any bipartite covering `(L, R)` of `G`:
`∑ v : V, 2 ^ (-bipartiteCoverMemDegree L R v) / localIndepNum G v ≤ 1`. -/
theorem sum_two_pow_neg_bipartiteCoverMemDegree_div_localIndepNum_le_one
    {V ι : Type*} [Fintype V] [Fintype ι] (G : SimpleGraph V) (L R : ι → Set V)
    (hcov : G.IsBipartiteCover L R) :
    ∑ v : V,
        (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R v : ℤ)) /
          (localIndepNum G v : ℝ) ≤
      1 := by
  classical
  let mΩ : MeasurableSpace (ι → Bool) := ⊤
  let μ : @Measure (ι → Bool) mΩ := @uniformOn (ι → Bool) mΩ Set.univ
  have hprob : @IsProbabilityMeasure (ι → Bool) mΩ μ :=
    @instIsProbabilityMeasure_uniformOn_univ (ι → Bool) mΩ _ ⟨fun _ ↦ false⟩
  have hdisc : @DiscreteMeasurableSpace (ι → Bool) mΩ := inferInstance
  have hμ_ev : ∀ v : V,
      μ.real (compatEvent L R v) =
        (2 : ℝ) ^ (-(SimpleGraph.bipartiteCoverMemDegree L R v : ℤ)) := by
    intro v
    let S : Finset (ι → Bool) := (compatEvent L R v).toFinset
    have hS_coe : (S : Set (ι → Bool)) = compatEvent L R v := Set.coe_toFinset _
    have hS_card : #S = 2 ^ (Fintype.card ι - SimpleGraph.bipartiteCoverMemDegree L R v) := by
      rw [← Set.ncard_coe_finset, hS_coe]
      exact ncard_compatEvent L R hcov.1 v
    have hreal : μ.real (compatEvent L R v) = (#S : ℝ) / (Fintype.card (ι → Bool) : ℝ) := by
      rw [← hS_coe]
      exact @Finset.uniformOn_univ_real_finset (ι → Bool) mΩ
        (@DiscreteMeasurableSpace.toMeasurableSingletonClass (ι → Bool) mΩ hdisc) _ S
    have hle : SimpleGraph.bipartiteCoverMemDegree L R v ≤ Fintype.card ι :=
      bipartiteCoverMemDegree_le_card L R v
    rw [hreal, hS_card, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rw [div_eq_iff (by positivity : ((2 : ℝ) ^ Fintype.card ι) ≠ 0),
      ← zpow_natCast (2 : ℝ) (Fintype.card ι), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_natCast (2 : ℝ)]
    congr 1
    omega
  have hmult : ∀ (ω : ι → Bool) (v : V),
      ω ∈ compatEvent L R v →
        (({w : V | ω ∈ compatEvent L R w}.ncard : ℕ) : ℝ) ≤ (localIndepNum G v : ℝ) := by
    intro ω v hωv
    let J : Finset V := Finset.univ.filter fun w : V ↦ ω ∈ compatEvent L R w
    have hJ_coe : (J : Set V) = {w : V | ω ∈ compatEvent L R w} := by
      ext w
      simp [J]
    have hvJ : v ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hωv⟩
    have hJ_indep : G.IsIndepSet (J : Set V) := by
      rw [hJ_coe]
      exact isIndepSet_compatEvent hcov ω
    have hcard_le : {w : V | ω ∈ compatEvent L R w}.ncard ≤ localIndepNum G v := by
      rw [← hJ_coe, Set.ncard_coe_finset]
      exact card_le_localIndepNum_of_isIndepSet hvJ hJ_indep
    exact_mod_cast hcard_le
  have hbound :=
    @sum_prob_div_le_one_discrete (ι → Bool) V mΩ hdisc _ μ hprob (compatEvent L R)
      (fun v ↦ (localIndepNum G v : ℝ)) hmult
  simpa only [hμ_ev] using hbound

/-- **Alon's bipartite covering capacity lower bound for general graphs**: for any finite simple
graph `G : SimpleGraph V` and any bipartite subgraph covering `H` of `G`,
`∑ v : V, log₂ (|V| / localIndepNum G v) ≤ coverCapacity H`. -/
theorem sum_logb_card_div_localIndepNum_le_coverCapacity {V ι : Type*} [Fintype V]
    [Fintype ι] (G : SimpleGraph V) {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsBipartiteSubgraphCover G H) :
    ∑ v : V, Real.logb 2 ((Fintype.card V : ℝ) / (localIndepNum G v : ℝ)) ≤
      (coverCapacity H : ℝ) := by
  by_cases hV : IsEmpty V
  · simp
  · rw [not_isEmpty_iff] at hV
    obtain ⟨L, R, hcov, -, hcap⟩ := exists_bipartiteCover_of_isBipartiteSubgraphCover hH
    have hsum1 := sum_two_pow_neg_bipartiteCoverMemDegree_div_localIndepNum_le_one G L R hcov
    let n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    let x : V → ℕ := fun v ↦ SimpleGraph.bipartiteCoverMemDegree L R v
    let α : V → ℕ := fun v ↦ localIndepNum G v
    have hα_pos : ∀ v : V, (0 : ℝ) < (α v : ℝ) := fun v ↦
      Nat.cast_pos.mpr (localIndepNum_pos G v)
    let p : V → ℝ := fun v ↦ -((x v : ℝ) * Real.log 2 + Real.log (α v : ℝ))
    have hexp_p : ∀ v : V, Real.exp (p v) = (2 : ℝ) ^ (-(x v : ℤ)) / (α v : ℝ) := by
      intro v
      have hexp2 : Real.exp ((x v : ℝ) * Real.log 2) = (2 : ℝ) ^ (x v) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [show p v = -((x v : ℝ) * Real.log 2 + Real.log (α v : ℝ)) from rfl,
        Real.exp_neg, Real.exp_add, hexp2, Real.exp_log (hα_pos v), mul_inv, zpow_neg,
        zpow_natCast, div_eq_mul_inv]
    have hjensen :
        Real.exp (∑ v : V, (n : ℝ)⁻¹ * p v) ≤ ∑ v : V, (n : ℝ)⁻¹ * Real.exp (p v) := by
      have hw0 : ∀ v ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
        fun _ _ ↦ inv_nonneg.mpr hn_pos.le
      have hw1 : ∑ _v ∈ (Finset.univ : Finset V), (n : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
      simpa [smul_eq_mul] using
        convexOn_exp.map_sum_le hw0 hw1 (fun v _ ↦ Set.mem_univ (p v))
    have hexp_le : Real.exp (∑ v : V, (n : ℝ)⁻¹ * p v) ≤ Real.exp (-Real.log (n : ℝ)) := by
      calc
        Real.exp (∑ v : V, (n : ℝ)⁻¹ * p v) ≤ ∑ v : V, (n : ℝ)⁻¹ * Real.exp (p v) := hjensen
        _ = (n : ℝ)⁻¹ * ∑ v : V, ((2 : ℝ) ^ (-(x v : ℤ)) / (α v : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [hexp_p v]
        _ ≤ (n : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hn_pos.le)
        _ = Real.exp (-Real.log (n : ℝ)) := by
          rw [mul_one, Real.exp_neg, Real.exp_log hn_pos]
    have hlin : ∑ v : V, p v ≤ -(n : ℝ) * Real.log (n : ℝ) := by
      have h1 := Real.exp_le_exp.mp hexp_le
      rw [← Finset.mul_sum] at h1
      have h2 := (mul_le_mul_iff_right₀ hn_pos).mpr h1
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_neg] at h2
      linarith
    have hsum_p :
        ∑ v : V, p v =
          -(∑ v : V, (x v : ℝ)) * Real.log 2 - ∑ v : V, Real.log (α v : ℝ) := by
      calc
        ∑ v : V, p v = ∑ v : V, (-((x v : ℝ) * Real.log 2) - Real.log (α v : ℝ)) :=
          Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (∑ v : V, -((x v : ℝ) * Real.log 2)) - ∑ v : V, Real.log (α v : ℝ) :=
          Finset.sum_sub_distrib _ _
        _ = -(∑ v : V, (x v : ℝ)) * Real.log 2 - ∑ v : V, Real.log (α v : ℝ) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    have hlog_sum :
        ∑ v : V, (Real.log (n : ℝ) - Real.log (α v : ℝ)) ≤
          (∑ v : V, (x v : ℝ)) * Real.log 2 := by
      have hconst : ∑ _v : V, Real.log (n : ℝ) = (n : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_sub_distrib, hconst]
      linarith
    have hdiv_le :
        (∑ v : V, (Real.log (n : ℝ) - Real.log (α v : ℝ))) / Real.log 2 ≤
          ∑ v : V, (x v : ℝ) :=
      (div_le_iff₀ hlog2_pos).mpr hlog_sum
    calc
      ∑ v : V, Real.logb 2 ((n : ℝ) / (α v : ℝ))
          = ∑ v : V, (Real.log (n : ℝ) - Real.log (α v : ℝ)) / Real.log 2 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Real.logb, Real.log_div hn_pos.ne' (hα_pos v).ne']
      _ = (∑ v : V, (Real.log (n : ℝ) - Real.log (α v : ℝ))) / Real.log 2 :=
        (Finset.sum_div _ _ _).symm
      _ ≤ ∑ v : V, (x v : ℝ) := hdiv_le
      _ = (coverCapacity H : ℝ) := by
        rw [hcap]
        push_cast
        rfl

/-- Specialization of `sum_logb_card_div_localIndepNum_le_coverCapacity` to graphs on `Fin n`. -/
theorem sum_logb_div_localIndepNum_le_coverCapacity_fin {n : ℕ} {ι : Type*} [Fintype ι]
    (G : SimpleGraph (Fin n)) {H : ι → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hH : IsBipartiteSubgraphCover G H) :
    ∑ v : Fin n, Real.logb 2 ((n : ℝ) / (localIndepNum G v : ℝ)) ≤
      (coverCapacity H : ℝ) := by
  simpa using sum_logb_card_div_localIndepNum_le_coverCapacity G hH

/-! ### 3. Katona–Szemerédi Degree Lower Bound -/

/-- **Katona–Szemerédi bipartite covering capacity lower bound**: for any finite simple graph `G`
and any bipartite subgraph covering `H` of `G`,
`∑ v : V, log₂ (|V| / (|V| - G.degree v)) ≤ coverCapacity H`. -/
theorem sum_logb_card_div_sub_degree_le_coverCapacity {V ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsBipartiteSubgraphCover G H) :
    ∑ v : V,
        Real.logb 2 ((Fintype.card V : ℝ) / ((Fintype.card V - G.degree v : ℕ) : ℝ)) ≤
      (coverCapacity H : ℝ) := by
  refine le_trans ?_ (sum_logb_card_div_localIndepNum_le_coverCapacity G hH)
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  have hsub_pos : 0 < Fintype.card V - G.degree v :=
    Nat.sub_pos_of_lt (G.degree_lt_card_verts v)
  have hsub_posR : (0 : ℝ) < ((Fintype.card V - G.degree v : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hsub_pos
  have hα_posR : (0 : ℝ) < (localIndepNum G v : ℝ) :=
    Nat.cast_pos.mpr (localIndepNum_pos G v)
  have hα_le : (localIndepNum G v : ℝ) ≤ ((Fintype.card V - G.degree v : ℕ) : ℝ) := by
    exact_mod_cast localIndepNum_le_card_sub_degree G v
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hn_pos hsub_posR)
    (div_le_div_of_nonneg_left hn_pos.le hα_posR hα_le)

/-- Specialization of `sum_logb_card_div_sub_degree_le_coverCapacity` to graphs on `Fin n`. -/
theorem sum_logb_div_sub_degree_le_coverCapacity_fin {n : ℕ} {ι : Type*} [Fintype ι]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {H : ι → (⊤ : SimpleGraph (Fin n)).Subgraph} (hH : IsBipartiteSubgraphCover G H) :
    ∑ v : Fin n, Real.logb 2 ((n : ℝ) / ((n - G.degree v : ℕ) : ℝ)) ≤
      (coverCapacity H : ℝ) := by
  simpa using sum_logb_card_div_sub_degree_le_coverCapacity G hH

/-! ### 4. Hansel's Complete-Graph Lower Bound and Strict Improvement on the 5-Cycle -/

/-- **Hansel's bipartite covering capacity lower bound**: every bipartite subgraph covering `H` of
the complete graph `(⊤ : SimpleGraph V)` satisfies
`|V| * log₂ |V| ≤ coverCapacity H`. -/
theorem card_mul_logb_le_coverCapacity_top {V ι : Type*} [Fintype V] [Fintype ι]
    {H : ι → (⊤ : SimpleGraph V).Subgraph}
    (hH : IsBipartiteSubgraphCover (⊤ : SimpleGraph V) H) :
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤ (coverCapacity H : ℝ) := by
  have h := sum_logb_card_div_localIndepNum_le_coverCapacity (⊤ : SimpleGraph V) hH
  simpa [localIndepNum_top, div_one, Finset.sum_const, nsmul_eq_mul] using h

/-- Minimum-capacity form of Hansel's bound: `n * log₂ n ≤ minCoverCapacity n 1`. -/
theorem mul_logb_le_minCoverCapacity_one (n : ℕ) :
    (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (minCoverCapacity n 1 : ℝ) := by
  obtain ⟨m, H, hH, hcap⟩ := exists_isCompleteMultigraphBipartiteCover_eq_minCoverCapacity n 1
  have htop : IsBipartiteSubgraphCover (⊤ : SimpleGraph (Fin n)) H :=
    hH.toIsBipartiteSubgraphCover_top le_rfl
  simpa [Fintype.card_fin, hcap] using card_mul_logb_le_coverCapacity_top htop

private lemma cycleGraph_five_degree (v : Fin 5) : (SimpleGraph.cycleGraph 5).degree v = 2 :=
  SimpleGraph.cycleGraph_degree_three_le (n := 2) (v := v)

/-- Every vertex of the `5`-cycle `SimpleGraph.cycleGraph 5` has `localIndepNum = 2`. -/
@[simp]
theorem localIndepNum_cycleGraph_five (v : Fin 5) :
    localIndepNum (SimpleGraph.cycleGraph 5) v = 2 := by
  apply le_antisymm
  · obtain ⟨S, hvS, hS, hcard⟩ :=
      exists_isIndepSet_card_eq_localIndepNum (SimpleGraph.cycleGraph 5) v
    rw [← hcard]
    have hv1 : v + 1 ∉ S := fun h ↦ by
      have hadj : (SimpleGraph.cycleGraph 5).Adj v (v + 1) := by
        fin_cases v <;> decide
      exact hS hvS h hadj.ne hadj
    have hv4 : v + 4 ∉ S := fun h ↦ by
      have hadj : (SimpleGraph.cycleGraph 5).Adj v (v + 4) := by
        fin_cases v <;> decide
      exact hS hvS h hadj.ne hadj
    by_cases hv2 : v + 2 ∈ S
    · have hv3 : v + 3 ∉ S := fun h ↦ by
        have hadj : (SimpleGraph.cycleGraph 5).Adj (v + 2) (v + 3) := by
          fin_cases v <;> decide
        exact hS hv2 h hadj.ne hadj
      have hsub : S ⊆ {v, v + 2} := by
        intro w hw
        obtain ⟨d, rfl⟩ : ∃ d : Fin 5, w = v + d :=
          ⟨w - v, by fin_cases v <;> fin_cases w <;> rfl⟩
        fin_cases d
        · simp
        · exfalso; exact hv1 hw
        · simp
        · exfalso; exact hv3 hw
        · exfalso; exact hv4 hw
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have hsub : S ⊆ {v, v + 3} := by
        intro w hw
        obtain ⟨d, rfl⟩ : ∃ d : Fin 5, w = v + d :=
          ⟨w - v, by fin_cases v <;> fin_cases w <;> rfl⟩
        fin_cases d
        · simp
        · exfalso; exact hv1 hw
        · exfalso; exact hv2 hw
        · simp
        · exfalso; exact hv4 hw
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · let S : Finset (Fin 5) := {v, v + 2}
    have hv_ne : v ≠ v + 2 := by fin_cases v <;> decide
    have hnot_adj : ¬(SimpleGraph.cycleGraph 5).Adj v (v + 2) := by
      fin_cases v <;> decide
    have hS_indep : (SimpleGraph.cycleGraph 5).IsIndepSet (S : Set (Fin 5)) := by
      intro x hx y hy hxy hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hnot_adj hadj
      · exact hnot_adj hadj.symm
      · exact hxy rfl
    have hcardS : #S = 2 := Finset.card_pair hv_ne
    rw [← hcardS]
    exact card_le_localIndepNum_of_isIndepSet (Finset.mem_insert_self v {v + 2}) hS_indep

/-- On the `5`-cycle `SimpleGraph.cycleGraph 5`, Alon's lower bound `5 * log₂ (5 / 2)` is strictly
larger than the Katona–Szemerédi lower bound `5 * log₂ (5 / 3)`. -/
theorem cycleGraph_five_katona_szemeredi_lt_alon :
    (∑ v : Fin 5,
      Real.logb 2
        ((Fintype.card (Fin 5) : ℝ) /
          ((Fintype.card (Fin 5) - (SimpleGraph.cycleGraph 5).degree v : ℕ) : ℝ))) <
    ∑ v : Fin 5,
      Real.logb 2
        ((Fintype.card (Fin 5) : ℝ) /
          (localIndepNum (SimpleGraph.cycleGraph 5) v : ℝ)) := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ ?_
  simp only [Fintype.card_fin, cycleGraph_five_degree, localIndepNum_cycleGraph_five]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Disjointness of `{0, 2}` and `{1, 4}` in `Fin 5`. -/
theorem disjoint_cycleFive_part0 :
    Disjoint ({0, 2} : Set (Fin 5)) ({1, 4} : Set (Fin 5)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  fin_cases x <;> simp at hx1 hx2

/-- Disjointness of `{3}` and `{2, 4}` in `Fin 5`. -/
theorem disjoint_cycleFive_part1 :
    Disjoint ({3} : Set (Fin 5)) ({2, 4} : Set (Fin 5)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  fin_cases x <;> simp at hx1 hx2

/-- Explicit two-subgraph bipartite covering of `SimpleGraph.cycleGraph 5` attaining minimum
capacity `7`: `H 0` is `K_{2,2}` between `{0, 2}` and `{1, 4}`, and `H 1` is `K_{1,2}` between
`{3}` and `{2, 4}`. -/
def cycleFiveBipartiteCover : Fin 2 → (⊤ : SimpleGraph (Fin 5)).Subgraph
  | 0 => completeBipartiteSubgraph ({0, 2} : Set (Fin 5)) ({1, 4} : Set (Fin 5))
      disjoint_cycleFive_part0
  | 1 => completeBipartiteSubgraph ({3} : Set (Fin 5)) ({2, 4} : Set (Fin 5))
      disjoint_cycleFive_part1

@[simp]
theorem cycleFiveBipartiteCover_zero :
    cycleFiveBipartiteCover 0 =
      completeBipartiteSubgraph ({0, 2} : Set (Fin 5)) ({1, 4} : Set (Fin 5))
        disjoint_cycleFive_part0 := by
  rfl

@[simp]
theorem cycleFiveBipartiteCover_one :
    cycleFiveBipartiteCover 1 =
      completeBipartiteSubgraph ({3} : Set (Fin 5)) ({2, 4} : Set (Fin 5))
        disjoint_cycleFive_part1 := by
  rfl

/-- `cycleFiveBipartiteCover` is a bipartite subgraph covering of `SimpleGraph.cycleGraph 5`. -/
theorem isBipartiteSubgraphCover_cycleFiveBipartiteCover :
    IsBipartiteSubgraphCover (SimpleGraph.cycleGraph 5) cycleFiveBipartiteCover := by
  rw [isBipartiteSubgraphCover_iff]
  refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases i <;>
      exact isBipartite_coe_completeBipartiteSubgraph _ _ _
  · fin_cases u <;> fin_cases v
    all_goals
      try exact False.elim (by revert huv; decide)
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- The explicit covering `cycleFiveBipartiteCover` has capacity `7`. -/
@[simp]
theorem coverCapacity_cycleFiveBipartiteCover : coverCapacity cycleFiveBipartiteCover = 7 := by
  rw [coverCapacity_def, Fin.sum_univ_two]
  have h0 : (cycleFiveBipartiteCover 0).verts =
      (({0, 1, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
    ext x
    fin_cases x <;> simp
  have h1 : (cycleFiveBipartiteCover 1).verts =
      (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
    ext x
    fin_cases x <;> simp
  rw [h0, h1, Set.ncard_coe_finset, Set.ncard_coe_finset]
  decide

/-- Every bipartite subgraph covering of `SimpleGraph.cycleGraph 5` has capacity at least `7`,
matching `coverCapacity_cycleFiveBipartiteCover` while the Katona–Szemerédi degree bound is
strictly below `4`. -/
theorem seven_le_coverCapacity_of_cycleGraph_five {ι : Type*} [Fintype ι]
    {H : ι → (⊤ : SimpleGraph (Fin 5)).Subgraph}
    (hH : IsBipartiteSubgraphCover (SimpleGraph.cycleGraph 5) H) :
    7 ≤ coverCapacity H := by
  have hbound := sum_logb_div_localIndepNum_le_coverCapacity_fin (SimpleGraph.cycleGraph 5) hH
  simp only [localIndepNum_cycleGraph_five, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hbound
  have hgt6 : (6 : ℝ) < (5 : ℝ) * Real.logb 2 ((5 : ℝ) / (2 : ℝ)) := by
    have hlt : (6 : ℝ) / 5 < Real.logb 2 ((5 : ℝ) / 2) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5 / 2)]
      have hpow : ((2 : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) < ((5 : ℝ) / 2) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
    linarith
  have hlt_cap : (6 : ℝ) < (coverCapacity H : ℝ) := hgt6.trans_le hbound
  exact_mod_cast Nat.lt_iff_add_one_le.mp (by exact_mod_cast hlt_cap : 6 < coverCapacity H)

end Papers.arxiv_2307_16784
