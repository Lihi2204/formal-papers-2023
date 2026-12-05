module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.CentralityContinuity

import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centrality-Based Vertex Removal: Conditional Convergence and Component Corollaries

Pointed and conditional local weak convergence and local convergence in probability for `G(R, r)`,
giant-component upper bounds in probability and expectation, and connected-component count
convergence from Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after
centrality-based vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `tendstoLocallyWeakly_killedOpt`, `tendstoLocallyInProb_killedOpt`: unconditional continuity
  of local weak convergence and local convergence in probability into
  `Option RootedMultigraphClass`.
- `killedCondLimitMeasure`, `integral_killedCondLimitMeasure`,
  `tendstoLocallyInProb_killedGraph`: conditional local convergence in probability of `G_n(R, r)`
  given positive survival probability `0 < μ.real {x | R.evalClassUniv x ≤ r}`.
- `tendsto_maxComponentCard_killedGraph_le_one`,
  `limsup_expected_maxComponentCard_killedGraph_div_le`: giant-component upper bounds.
- `tendsto_componentCount_killedGraph_div_inProb`,
  `tendsto_expected_componentCount_killedGraph_div`: component-count convergence.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Theorem
  `\label{theorem-LC-vertex-removal}` (lines 154--156), Corollary
  `\label{upperbound for proportion}` (lines 161--165), Corollary `\label{connected component
  general}` (lines 170--179), and Section `\label{sec-proofs-LC}` (lines 620--679).
-/

public section

namespace Papers.arxiv_2303_16596

universe u v

open BoundedContinuousFunction Filter Graph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 3. Pointed and Conditional Local Convergence After Removal -/

/-- Theorem (`\label{theorem-LC-vertex-removal}`, local weak convergence into
`Option RootedMultigraphClass`). -/
theorem tendstoLocallyWeakly_killedOpt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {α : ℕ → Type u} {β : ℕ → Type v} {P : ∀ n, Measure (Ω n)}
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass} (hweak : TendstoLocallyWeakly P G hloc μ)
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (h : Option RootedMultigraphClass →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) (pullbackKilledOptBCF R r h) ∂P n)
      atTop (nhds (∫ x, h (killedClassOpt R r x) ∂(μ : Measure RootedMultigraphClass))) := by
  simpa [pullbackKilledOptBCF_apply] using
    (tendstoLocallyWeakly_iff P G hloc μ).mp hweak (pullbackKilledOptBCF R r h)

/-- Theorem (`\label{theorem-LC-vertex-removal}`, local convergence in probability into
`Option RootedMultigraphClass` via `TendstoInMeasure`). -/
theorem tendstoLocallyInProb_killedOpt {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {α : ℕ → Type u} {β : ℕ → Type v}
    {G : ∀ n, Ω₀ → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass}
    (hprob : TendstoLocallyInProb (fun _ ↦ P₀) G hloc μ)
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (h : Option RootedMultigraphClass →ᵇ ℝ) :
    TendstoInMeasure P₀
      (fun n ω ↦ (G n ω).empiricalRootedAvg (hloc n ω) (pullbackKilledOptBCF R r h))
      atTop (fun _ ↦ ∫ x, h (killedClassOpt R r x) ∂(μ : Measure RootedMultigraphClass)) := by
  simpa [pullbackKilledOptBCF_apply] using
    hprob.tendstoInMeasure_empiricalRootedAvg hfin hne (pullbackKilledOptBCF R r h)

/-- Conditional limiting distribution of the rooted component in `G(R, r)` given `R ≤ r`. -/
noncomputable def killedCondLimitMeasure {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) (μ : ProbabilityMeasure RootedMultigraphClass) :
    ProbabilityMeasure RootedMultigraphClass :=
  let S : Set RootedMultigraphClass := {x | R.evalClassUniv x ≤ r}
  if hS : (μ : Measure RootedMultigraphClass) S ≠ 0 then
    have : IsProbabilityMeasure (((μ : Measure RootedMultigraphClass)[|S]).map
        (killedClassSurv R r)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_killedClassSurv R r).measurable.aemeasurable).mpr
        (cond_isProbabilityMeasure hS)
    ⟨((μ : Measure RootedMultigraphClass)[|S]).map (killedClassSurv R r), this⟩
  else μ

theorem integral_killedCondLimitMeasure {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) (μ : ProbabilityMeasure RootedMultigraphClass)
    (hsurv : 0 < (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ r})
    (f : RootedMultigraphClass →ᵇ ℝ) :
    ∫ y, f y ∂(killedCondLimitMeasure R r μ : Measure RootedMultigraphClass) =
      (∫ x, pullbackKilledZeroBCF R r f x ∂(μ : Measure RootedMultigraphClass)) /
        (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ r} := by
  let S : Set RootedMultigraphClass := {x | R.evalClassUniv x ≤ r}
  have hS_ne : (μ : Measure RootedMultigraphClass) S ≠ 0 := fun h0 ↦ by
    simp [S, Measure.real_def, h0] at hsurv
  have hcond_eq : (μ : Measure RootedMultigraphClass)[|S] =
      ((μ : Measure RootedMultigraphClass) S)⁻¹ •
        (μ : Measure RootedMultigraphClass).restrict S := by
    ext t ht; rw [cond_apply' ht, smul_apply, Measure.restrict_apply ht, smul_eq_mul,
      Set.inter_comm]
  have hK_eq : (killedCondLimitMeasure R r μ : Measure RootedMultigraphClass) =
      ((μ : Measure RootedMultigraphClass)[|S]).map (killedClassSurv R r) := by
    rw [killedCondLimitMeasure]
    exact congrArg ProbabilityMeasure.toMeasure (dite_eq_left_of_eq_true (eq_true hS_ne))
  rw [hK_eq]
  rw [integral_map (continuous_killedClassSurv R r).measurable.aemeasurable
      f.continuous.aestronglyMeasurable, hcond_eq, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← Measure.real_def, div_eq_inv_mul]
  congr 1
  rw [← integral_indicator (R.isClopen_evalClassUniv_le r).isClosed.measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : R.evalClassUniv x ≤ r <;> simp [hx]

/-- Theorem (`\label{theorem-LC-vertex-removal}`, conditional local convergence in probability of
`G_n(R, r)` when `0 < μ.real {x | R.evalClassUniv x ≤ r}`). -/
theorem tendstoLocallyInProb_killedGraph {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {α : ℕ → Type u} {β : ℕ → Type v} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass} (hprob : TendstoLocallyInProb P G hloc μ)
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (hsurv : 0 < (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ r}) :
    TendstoLocallyInProb P (fun n ω ↦ killedGraph (G n ω) R r)
      (fun n ω ↦ killedGraph_isLocallyFinite (hloc n ω) R r) (killedCondLimitMeasure R r μ) := by
  rw [tendstoLocallyInProb_iff]; intro l _ z ε hε
  let f := RootedMultigraphClass.ballIndicatorBCF l z
  let f₁ := BoundedContinuousFunction.const RootedMultigraphClass (1 : ℝ)
  let p := (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ r}
  let L := ∫ x, pullbackKilledZeroBCF R r f x ∂(μ : Measure RootedMultigraphClass)
  have hp_int :
      ∫ x, pullbackKilledZeroBCF R r f₁ x ∂(μ : Measure RootedMultigraphClass) = p := by
    have hind : (fun x ↦ pullbackKilledZeroBCF R r f₁ x) =
        {x : RootedMultigraphClass | R.evalClassUniv x ≤ r}.indicator 1 := by
      ext x; by_cases hx : R.evalClassUniv x ≤ r <;> simp [f₁, hx]
    rw [hind, integral_indicator_one (R.isClopen_evalClassUniv_le r).isClosed.measurableSet]
  have hlim : (killedCondLimitMeasure R r μ : Measure RootedMultigraphClass).real
      {x | RootedMultigraphClass.ball l x = z} = L / p := by
    rw [← RootedMultigraphClass.integral_ballIndicatorBCF,
      integral_killedCondLimitMeasure R r μ hsurv f]
  have hL0 : 0 ≤ L := integral_nonneg fun x ↦ by
    rw [pullbackKilledZeroBCF_apply]
    split_ifs
    · exact RootedMultigraphClass.ballIndicatorBCF_nonneg l z (killedClassSurv R r x)
    · exact le_rfl
  have hLp : L ≤ p := by
    dsimp only [L]; rw [← hp_int]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ by
        rw [pullbackKilledZeroBCF_apply]
        split_ifs
        · exact RootedMultigraphClass.ballIndicatorBCF_nonneg l z (killedClassSurv R r x)
        · exact le_rfl)
      ((pullbackKilledZeroBCF R r f₁).integrable _)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [pullbackKilledZeroBCF_apply, pullbackKilledZeroBCF_apply]
        split_ifs
        · dsimp only [f₁, BoundedContinuousFunction.const_apply]
          exact RootedMultigraphClass.ballIndicatorBCF_le_one l z (killedClassSurv R r x)
        · exact le_rfl)
  let δ := min (p / 2) (ε * p / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have ht1 := hp_int ▸ ((tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob)
    (pullbackKilledZeroBCF R r f₁) δ hδ
  have ht2 := ((tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob)
    (pullbackKilledZeroBCF R r f) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ht1.add ht2)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hω; by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  obtain ⟨hs, ha⟩ := hnot
  let s := (G n ω).empiricalRootedAvg (hloc n ω) (pullbackKilledZeroBCF R r f₁)
  let a := (G n ω).empiricalRootedAvg (hloc n ω) (pullbackKilledZeroBCF R r f)
  have hs_half : p / 2 < s := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))).1]
  have hs_pos : 0 < s := by linarith
  have : Finite V(G n ω) := (hfin n ω).to_subtype
  have hGc : (Nat.card V(G n ω) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨(hne n ω).to_subtype, inferInstance⟩).ne'
  have hK_card := empiricalRootedAvg_pullbackKilledZeroBCF R r f₁ (G n ω) (hloc n ω)
  have hK_ball := empiricalRootedAvg_pullbackKilledZeroBCF R r f (G n ω) (hloc n ω)
  have : Finite V(killedGraph (G n ω) R r) := Set.Finite.to_subtype
    ((hfin n ω).subset fun _ h ↦ ((mem_vertexSet_killedGraph (G n ω) R r _).mp h).1)
  have hKne : V(killedGraph (G n ω) R r).Nonempty := by
    by_contra hneK
    rw [Set.not_nonempty_iff_eq_empty] at hneK
    have : IsEmpty V(killedGraph (G n ω) R r) := by rw [hneK]; infer_instance
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul] at hK_card
    linarith [(mul_eq_zero.mp hK_card.symm).resolve_left hGc]
  rw [show (f₁ : RootedMultigraphClass → ℝ) = fun _ ↦ 1 from by ext; simp [f₁],
    empiricalRootedAvg_const _ hKne, mul_one] at hK_card
  have hs_eq : (Nat.card V(killedGraph (G n ω) R r) : ℝ) / (Nat.card V(G n ω) : ℝ) = s := by
    rw [hK_card, mul_div_cancel_left₀ _ hGc]
  have hKc : (Nat.card V(killedGraph (G n ω) R r) : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hs_eq; linarith
  have hb_eq : (killedGraph (G n ω) R r).ballRootedProp
      (killedGraph_isLocallyFinite (hloc n ω) R r) l z = a / s := by
    rw [ballRootedProp_def, ← hs_eq]; field_simp [hGc, hKc] at hK_ball ⊢; linarith
  rw [Set.mem_ofPred_eq, hb_eq, hlim] at hω
  have hnum_lt : |a * p - s * L| < 2 * δ * p := by
    have h1 : |a * p - s * L| ≤ |a - L| * p + L * |s - p| := by
      have : a * p - s * L = (a - L) * p - L * (s - p) := by ring
      rw [this]; refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul, abs_of_pos hsurv, abs_of_nonneg hL0]
    nlinarith [mul_lt_mul_of_pos_right ha hsurv,
      mul_le_mul_of_nonneg_right hLp (abs_nonneg (s - p)), mul_lt_mul_of_pos_left hs hsurv]
  have hdiff : |a / s - L / p| < ε := by
    rw [div_sub_div _ _ hs_pos.ne' hsurv.ne', abs_div, abs_of_pos (mul_pos hs_pos hsurv)]
    calc |a * p - s * L| / (s * p)
      _ < (2 * δ * p) / (s * p) := div_lt_div_of_pos_right hnum_lt (mul_pos hs_pos hsurv)
      _ ≤ (2 * δ * p) / ((p / 2) * p) := div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul_of_nonneg_right hs_half.le hsurv.le)
      _ = 4 * δ / p := by field_simp [hsurv.ne']; ring
      _ ≤ ε := by
          calc 4 * δ / p ≤ 4 * (ε * p / 4) / p := by gcongr; exact min_le_right _ _
            _ = ε := by field_simp [hsurv.ne']; rw [div_self hsurv.ne']
  linarith

/-! ### 4. Upper Bound on Giant Component After Vertex Removal -/

private theorem tendsto_killedSurv_gtComponentCard_measure {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (μ : ProbabilityMeasure RootedMultigraphClass) :
    Tendsto (fun k : ℕ ↦ (μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ r ∧ (k : ℕ∞) < (killedClassSurv R r x).componentENCard})
      atTop (nhds ((μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ r ∧ (killedClassSurv R r x).componentENCard = ⊤})) := by
  let A : ℕ → Set RootedMultigraphClass :=
    fun k ↦ {x | R.evalClassUniv x ≤ r ∧ (k : ℕ∞) < (killedClassSurv R r x).componentENCard}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (R.isClopen_evalClassUniv_le r).isClosed.measurableSet.inter
      ((RootedMultigraphClass.isClopen_lt_componentENCard k).isClosed.measurableSet.preimage
        (continuous_killedClassSurv R r).measurable)
  have hA_inter : (⋂ k : ℕ, A k) =
      {x | R.evalClassUniv x ≤ r ∧ (killedClassSurv R r x).componentENCard = ⊤} := by
    ext x; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨(hx 0).1, ENat.eq_top_iff_forall_gt.mpr fun n ↦ (hx n).2⟩,
      fun ⟨h1, h2⟩ n ↦ ⟨h1, h2 ▸ ENat.natCast_lt_top n⟩⟩
  have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure RootedMultigraphClass))
    (fun k ↦ (hA_meas k).nullMeasurableSet)
    (fun _ _ h _ ⟨hx1, hx2⟩ ↦ ⟨hx1, lt_of_le_of_lt (Nat.cast_le.mpr h) hx2⟩)
    ⟨0, measure_ne_top _ _⟩
  rw [hA_inter] at ht
  exact (ENNReal.continuousAt_toReal
    (measure_ne_top (μ : Measure RootedMultigraphClass) _)).tendsto.comp ht

private theorem integral_pullbackKilledZeroBCF_gtComponentCardBCF {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (μ : ProbabilityMeasure RootedMultigraphClass) (k : ℕ) :
    ∫ x, pullbackKilledZeroBCF R r (RootedMultigraphClass.gtComponentCardBCF k) x
        ∂(μ : Measure RootedMultigraphClass) =
      (μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ r ∧ (k : ℕ∞) < (killedClassSurv R r x).componentENCard} := by
  let A := {x : RootedMultigraphClass |
    R.evalClassUniv x ≤ r ∧ (k : ℕ∞) < (killedClassSurv R r x).componentENCard}
  have hAk : MeasurableSet A := (R.isClopen_evalClassUniv_le r).isClosed.measurableSet.inter
    ((RootedMultigraphClass.isClopen_lt_componentENCard k).isClosed.measurableSet.preimage
      (continuous_killedClassSurv R r).measurable)
  have hind : (fun x ↦ pullbackKilledZeroBCF R r
        (RootedMultigraphClass.gtComponentCardBCF k) x) = A.indicator 1 := by
    ext x
    by_cases hx : R.evalClassUniv x ≤ r <;> by_cases hk' : (k : ℕ∞) <
        (killedClassSurv R r x).componentENCard <;>
      simp [A, hx, hk', RootedMultigraphClass.gtComponentCardBCF_apply]
  rw [hind, integral_indicator_one hAk]

private theorem killedGraph_maxComponentCard_div_le {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) {α : Type u} {β : Type v}
    (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite) (k : ℕ) :
    ((killedGraph G R r).maxComponentCard : ℝ) / (Nat.card V(G) : ℝ) ≤
      (k : ℝ) / (Nat.card V(G) : ℝ) + G.empiricalRootedAvg hloc
        (pullbackKilledZeroBCF R r (RootedMultigraphClass.gtComponentCardBCF k)) := by
  let K := killedGraph G R r
  have : Finite V(K) := Set.Finite.to_subtype
    ((Set.toFinite V(G)).subset fun _ hx ↦ ((mem_vertexSet_killedGraph G R r _).mp hx).1)
  by_cases hKne : V(K).Nonempty
  · have hGne : V(G).Nonempty :=
      ⟨hKne.some, ((mem_vertexSet_killedGraph G R r _).mp hKne.some_mem).1⟩
    have hKc : 0 < (Nat.card V(K) : ℝ) :=
      Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨hKne.to_subtype, inferInstance⟩)
    have hGc : 0 < (Nat.card V(G) : ℝ) :=
      Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨hGne.to_subtype, inferInstance⟩)
    have hbound := maxComponentCard_div_card_le_add_empiricalRootedAvg
      (killedGraph_isLocallyFinite hloc R r) k
    have hmul := mul_le_mul_of_nonneg_right hbound
      (by positivity : 0 ≤ (Nat.card V(K) : ℝ) / (Nat.card V(G) : ℝ))
    have havg := empiricalRootedAvg_pullbackKilledZeroBCF R r
      (RootedMultigraphClass.gtComponentCardBCF k) G hloc
    rw [add_mul] at hmul
    have h1 : ((K.maxComponentCard : ℝ) / (Nat.card V(K) : ℝ)) *
        ((Nat.card V(K) : ℝ) / (Nat.card V(G) : ℝ)) =
        (K.maxComponentCard : ℝ) / (Nat.card V(G) : ℝ) := by field_simp [hKc.ne']
    have h2 : ((k : ℝ) / (Nat.card V(K) : ℝ)) * ((Nat.card V(K) : ℝ) / (Nat.card V(G) : ℝ)) =
        (k : ℝ) / (Nat.card V(G) : ℝ) := by field_simp [hKc.ne']
    have h3 : K.empiricalRootedAvg (killedGraph_isLocallyFinite hloc R r)
          (RootedMultigraphClass.gtComponentCardBCF k) *
        ((Nat.card V(K) : ℝ) / (Nat.card V(G) : ℝ)) =
        G.empiricalRootedAvg hloc
          (pullbackKilledZeroBCF R r (RootedMultigraphClass.gtComponentCardBCF k)) := by
      rw [mul_div_assoc', mul_comm _ (Nat.card V(K) : ℝ), havg, mul_div_cancel_left₀ _ hGc.ne']
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    rw [maxComponentCard_eq_zero_iff.mpr hKne, Nat.cast_zero, zero_div]
    refine add_nonneg (by positivity) (empiricalRootedAvg_nonneg _ _ fun x ↦ ?_)
    rw [pullbackKilledZeroBCF_apply]; split_ifs
    · by_cases hk : (k : ℕ∞) < (killedClassSurv R r x).componentENCard
      · rw [RootedMultigraphClass.gtComponentCardBCF_eq_one hk]; norm_num
      · rw [RootedMultigraphClass.gtComponentCardBCF_eq_zero hk]
    · exact le_rfl

/-- Corollary (`\label{upperbound for proportion}`): under local convergence in probability, the
giant-component fraction in `G_n(R, r)` is bounded in probability by `ζ` unconditionally. -/
theorem tendsto_maxComponentCard_killedGraph_le_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {α : ℕ → Type u} {β : ℕ → Type v}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass} (hprob : TendstoLocallyInProb P G hloc μ)
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    (hcard : ∀ M : ℕ, Tendsto (fun n ↦ (P n).real {ω | Nat.card V(G n ω) < M}) atTop (nhds 0))
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω |
        ((killedGraph (G n ω) R r).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤
          (μ : Measure RootedMultigraphClass).real
            {x | R.evalClassUniv x ≤ r ∧
              RootedMultigraphClass.componentENCard (killedClassSurv R r x) = ⊤} + ε})
      atTop (nhds 1) := by
  let ζ := (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ r ∧
    RootedMultigraphClass.componentENCard (killedClassSurv R r x) = ⊤}
  obtain ⟨k, hk⟩ := ((tendsto_order.mp (tendsto_killedSurv_gtComponentCard_measure R r μ)).2
    (ζ + ε / 3) (by linarith)).exists
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * ((k : ℝ) + 1)) by positivity)
  have hM_div : (k : ℝ) / ((M + 1 : ℕ) : ℝ) < ε / 3 := by
    calc (k : ℝ) / ((M + 1 : ℕ) : ℝ)
      _ < ((k : ℝ) + 1) * (1 / ((M : ℝ) + 1)) := by
          rw [mul_one_div, Nat.cast_add, Nat.cast_one]
          exact div_lt_div_of_pos_right (by linarith) (by positivity)
      _ < ((k : ℝ) + 1) * (ε / (3 * ((k : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left (by simpa [Nat.cast_add] using hM) (by positivity)
      _ = ε / 3 := by field_simp
  let f := pullbackKilledZeroBCF R r (RootedMultigraphClass.gtComponentCardBCF k)
  have ht_prob := integral_pullbackKilledZeroBCF_gtComponentCardBCF R r μ k ▸
    ((tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob) f (ε / 3) (by positivity)
  have ht_compl : Tendsto (fun n ↦ (P n).real {ω |
      ((killedGraph (G n ω) R r).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤ ζ + ε}ᶜ)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (hcard (M + 1)).add ht_prob)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall fun n ↦
        le_trans (measureReal_mono ?_) (measureReal_union_le _ _))
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    have : Finite V(G n ω) := (hfin n ω).to_subtype
    have hcard_ge : M + 1 ≤ Nat.card V(G n ω) := Nat.le_of_not_lt hnot.1
    have hle := killedGraph_maxComponentCard_div_le R r (G n ω) (hloc n ω) k
    have hk_le : (k : ℝ) / (Nat.card V(G n ω) : ℝ) < ε / 3 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
        (Nat.cast_le.mpr hcard_ge)) hM_div
    have hf_upper : (G n ω).empiricalRootedAvg (hloc n ω) f < ζ + 2 * ε / 3 := by
      linarith [(abs_lt.mp (not_le.mp hnot.2)).2]
    exact hω (show _ ≤ ζ + ε by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub ht_compl)
    tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ by
      calc (P n).real _ ≤ (P n).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp)
  let A : Set (Ω n) := {ω |
    ((killedGraph (G n ω) R r).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤ ζ + ε}
  have h1 : (1 : ℝ) = (P n).real Set.univ := by simp
  have hsub : Set.univ ⊆ A ∪ Aᶜ := (Set.union_compl_self A).ge
  linarith [h1 ▸ measureReal_mono (μ := P n) hsub, measureReal_union_le (μ := P n) A Aᶜ]

/-- Expectation `limsup` upper bound on the giant-component fraction under local weak
convergence. -/
theorem limsup_expected_maxComponentCard_killedGraph_div_le {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {α : ℕ → Type u} {β : ℕ → Type v}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass}
    (hweak : TendstoLocallyWeakly P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    (hcard : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ω, M ≤ Nat.card V(G n ω))
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ)
    (hint_max : ∀ n, Integrable (fun ω ↦
      ((killedGraph (G n ω) R r).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ)) (P n))
    (hint_gt : ∀ k n, Integrable (fun ω ↦ (G n ω).empiricalRootedAvg (hloc n ω)
      (pullbackKilledZeroBCF R r (RootedMultigraphClass.gtComponentCardBCF k))) (P n)) :
    limsup (fun n ↦ ∫ ω, ((killedGraph (G n ω) R r).maxComponentCard : ℝ) /
        (Nat.card V(G n ω) : ℝ) ∂P n) atTop ≤
      (μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ r ∧
          RootedMultigraphClass.componentENCard (killedClassSurv R r x) = ⊤} := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ ∫ ω, ((killedGraph (G n ω) R r).maxComponentCard : ℝ) /
        (Nat.card V(G n ω) : ℝ) ∂P n) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦
      integral_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ge_of_tendsto (tendsto_killedSurv_gtComponentCard_measure R r μ)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  have ht_M : Tendsto (fun M : ℕ ↦ (k : ℝ) / (M : ℝ) +
      (μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ r ∧ (k : ℕ∞) < (killedClassSurv R r x).componentENCard})
      atTop (nhds ((μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ r ∧
          (k : ℕ∞) < (killedClassSurv R r x).componentENCard})) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add tendsto_const_nhds
  refine ge_of_tendsto ht_M (eventually_atTop.mpr ⟨1, fun M _ ↦ ?_⟩)
  let f := pullbackKilledZeroBCF R r (RootedMultigraphClass.gtComponentCardBCF k)
  have ht_w := (tendsto_const_nhds (x := (k : ℝ) / (M : ℝ))).add
    ((tendstoLocallyWeakly_iff P G hloc μ).mp hweak f)
  rw [integral_pullbackKilledZeroBCF_gtComponentCardBCF] at ht_w
  rw [← ht_w.limsup_eq]
  refine limsup_le_limsup ?_ hcob ht_w.isBoundedUnder_le
  filter_upwards [hcard M] with n hn
  calc ∫ ω, ((killedGraph (G n ω) R r).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ∂P n
    _ ≤ ∫ ω, ((k : ℝ) / (M : ℝ) + (G n ω).empiricalRootedAvg (hloc n ω) f) ∂P n := by
        refine integral_mono (hint_max n) ((integrable_const _).add (hint_gt k n)) fun ω ↦ ?_
        have : Finite V(G n ω) := (hfin n ω).to_subtype
        exact le_trans (killedGraph_maxComponentCard_div_le R r (G n ω) (hloc n ω) k)
          (add_le_add (by gcongr; exact_mod_cast hn ω) le_rfl)
    _ = (k : ℝ) / (M : ℝ) + ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂P n := by
        rw [integral_add (integrable_const _) (hint_gt k n), integral_const, smul_eq_mul,
          show (P n).real Set.univ = 1 from by simp, one_mul]

/-! ### 5. Number of Connected Components After Vertex Removal -/

private theorem componentCount_killedGraph_div_eq {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N)
    (r : ℝ) {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] (hloc : G.IsLocallyFinite) :
    ((killedGraph G R r).componentCount : ℝ) / (Nat.card V(G) : ℝ) =
      G.empiricalRootedAvg hloc
        (pullbackKilledZeroBCF R r RootedMultigraphClass.invComponentCardBCF) := by
  by_cases hGne : V(G).Nonempty
  · let K := killedGraph G R r
    have : Finite V(K) := Set.Finite.to_subtype
      ((Set.toFinite V(G)).subset fun _ hx ↦ ((mem_vertexSet_killedGraph G R r _).mp hx).1)
    have hGc : (Nat.card V(G) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨hGne.to_subtype, inferInstance⟩).ne'
    have hK_eq := empiricalRootedAvg_pullbackKilledZeroBCF R r
      RootedMultigraphClass.invComponentCardBCF G hloc
    conv_lhs at hK_eq =>
      rw [RootedMultigraphClass.invComponentCardBCF_def,
        ← componentCount_div_card_eq_empiricalRootedAvg (killedGraph_isLocallyFinite hloc R r)]
    by_cases hKne : V(K).Nonempty
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr
        ⟨hKne.to_subtype, inferInstance⟩).ne')] at hK_eq
      rw [hK_eq, mul_div_cancel_left₀ _ hGc]
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      have : IsEmpty V(K) := by rw [hKne]; infer_instance
      have hK0 : K.componentCount = 0 := componentCount_eq_zero_iff.mpr hKne
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul] at hK_eq
      rw [hK0, Nat.cast_zero, zero_div]
      exact ((mul_eq_zero.mp hK_eq.symm).resolve_left hGc).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hGne
    have : IsEmpty V(G) := by rw [hGne]; infer_instance
    have hK0 : V(killedGraph G R r) = ∅ := by ext v; simp [hGne]
    have : IsEmpty V(killedGraph G R r) := by rw [hK0]; infer_instance
    simp [Nat.card_of_isEmpty, empiricalRootedAvg_def]

/-- Corollary (`\label{connected component general}`, part (a)): convergence in probability of
`componentCount (G_n(R, r)) / |V(G_n)|`. -/
theorem tendsto_componentCount_killedGraph_div_inProb {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {α : ℕ → Type u} {β : ℕ → Type v}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Graph (α n) (β n)} {hloc : ∀ n ω, (G n ω).IsLocallyFinite}
    {μ : ProbabilityMeasure RootedMultigraphClass} (hprob : TendstoLocallyInProb P G hloc μ)
    (hfin : ∀ n ω, V(G n ω).Finite) (hne : ∀ n ω, V(G n ω).Nonempty)
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |((killedGraph (G n ω) R r).componentCount : ℝ) / (Nat.card V(G n ω) : ℝ) -
          ∫ x, pullbackKilledZeroBCF R r RootedMultigraphClass.invComponentCardBCF x
            ∂(μ : Measure RootedMultigraphClass)|})
      atTop (nhds 0) := by
  refine (((tendstoLocallyInProb_iff_forall_bcf hfin hne).mp hprob)
    (pullbackKilledZeroBCF R r RootedMultigraphClass.invComponentCardBCF) ε hε).congr fun n ↦
    congrArg (P n).real (Set.ext fun ω ↦ ?_)
  have : Finite V(G n ω) := (hfin n ω).to_subtype
  simp only [Set.mem_ofPred_eq]
  rw [componentCount_killedGraph_div_eq R r (G n ω) (hloc n ω)]

/-- Corollary (`\label{connected component general}`, part (b)): convergence of
`𝔼[componentCount (G_n(R, r)) / |V(G_n)|]` under local weak convergence. -/
theorem tendsto_expected_componentCount_killedGraph_div {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {α : ℕ → Type u} {β : ℕ → Type v}
    {P : ∀ n, Measure (Ω n)} {G : ∀ n, Ω n → Graph (α n) (β n)}
    {hloc : ∀ n ω, (G n ω).IsLocallyFinite} {μ : ProbabilityMeasure RootedMultigraphClass}
    (hweak : TendstoLocallyWeakly P G hloc μ) (hfin : ∀ n ω, V(G n ω).Finite)
    {N : ℕ} (R : StrictlyLocalCentrality.{u, v} N) (r : ℝ) :
    Tendsto (fun n ↦ ∫ ω, ((killedGraph (G n ω) R r).componentCount : ℝ) /
        (Nat.card V(G n ω) : ℝ) ∂P n) atTop
      (nhds (∫ x, pullbackKilledZeroBCF R r RootedMultigraphClass.invComponentCardBCF x
        ∂(μ : Measure RootedMultigraphClass))) := by
  refine ((tendstoLocallyWeakly_iff P G hloc μ).mp hweak
    (pullbackKilledZeroBCF R r RootedMultigraphClass.invComponentCardBCF)).congr fun n ↦
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have : Finite V(G n ω) := (hfin n ω).to_subtype
  exact (componentCount_killedGraph_div_eq R r (G n ω) (hloc n ω)).symm

end Papers.arxiv_2303_16596
