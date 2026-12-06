module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05998.ConditionedMarker

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Correlated Branching Brownian Motion Witness for Conditioned Lineages

This module constructs the correlated branching Brownian motion witness of Section 5
(`II.tex:280`) of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in
continuous-time branching trees under various sampling schemes* (`arXiv:2309.05998`,
`II.tex`), on top of
`Papers/arxiv_2309_05998/ConditionedMarker.lean`:

1. **Canonical BBM space & path positions**: `Papers.arxiv_2309_05998.bbmOffspringMeasure`,
   `Papers.arxiv_2309_05998.bbmMeasure`, and `Papers.arxiv_2309_05998.bbmPos`.
2. **Marker hypotheses `(M1)` and `(M2)`**:
`Papers.arxiv_2309_05998.isTreeIndependentMarker_bbmPos`
   (proving marginal `gaussianReal 0 T` conditional on survival) and
   `Papers.arxiv_2309_05998.hasPairwiseDistinctAliveMarkers_bbmPos` (almost-sure distinctness of
   markers across distinct alive nodes at `T = 1`).
3. **Genuine sibling correlation & Theorem 5.1 invocation**:
   `Papers.arxiv_2309_05998.covariance_bbmPos_root_children` (`cov = 1`),
   `Papers.arxiv_2309_05998.covariance_bbmPos_root_children_cond_pos` (`0 < cov` conditioned on
   root
   death by time `1`), and `Papers.arxiv_2309_05998.condKernel_bbm_eq` (invoking
   `Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_nnrealExpMeasure_eq`).

## Main declarations

- `Papers.arxiv_2309_05998.bbmOffspringMeasure`, `Papers.arxiv_2309_05998.bbmMeasure`,
  `Papers.arxiv_2309_05998.bbmPos`, `Papers.arxiv_2309_05998.hasLaw_fst_bbmMeasure`.
- `Papers.arxiv_2309_05998.isTreeIndependentMarker_bbmPos`,
  `Papers.arxiv_2309_05998.hasPairwiseDistinctAliveMarkers_bbmPos`.
- `Papers.arxiv_2309_05998.covariance_bbmPos_root_children`,
  `Papers.arxiv_2309_05998.covariance_bbmPos_root_children_cond_pos`,
  `Papers.arxiv_2309_05998.condKernel_bbm_eq`.

## Source correspondence

- `II.tex`:
  - Section 5 (`II.tex:280`):
    `Papers.arxiv_2309_05998.bbmMeasure`, `Papers.arxiv_2309_05998.bbmPos`,
    `Papers.arxiv_2309_05998.isTreeIndependentMarker_bbmPos`,
    `Papers.arxiv_2309_05998.hasPairwiseDistinctAliveMarkers_bbmPos`,
    `Papers.arxiv_2309_05998.covariance_bbmPos_root_children`,
    `Papers.arxiv_2309_05998.covariance_bbmPos_root_children_cond_pos`,
    `Papers.arxiv_2309_05998.condKernel_bbm_eq`.

## Formalization Notes

None (see `Papers/arxiv_2309_05998/ConditionedMarker.lean` for general Section 5 boundary notes).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory

open TauCeti.Probability

private lemma measurable_measure_prodMk_left {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable fun x : α ↦ μ (Prod.mk x ⁻¹' S) := by
  have heq : (fun x : α ↦ μ (Prod.mk x ⁻¹' S)) =
      fun x ↦ ∫⁻ y : β, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := by
    funext x; rw [← lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
    exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ S <;> simp [hy]
  rw [heq]; exact (measurable_const.indicator hS).lintegral_prod_right'

private lemma measurable_measure_prodMk_right {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SFinite μ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable fun y : β ↦ μ ((fun x : α ↦ (x, y)) ⁻¹' S) := by
  have heq : (fun y : β ↦ μ ((fun x : α ↦ (x, y)) ⁻¹' S)) =
      fun y ↦ ∫⁻ x : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := by
    funext y; rw [← lintegral_indicator_one (hS.preimage measurable_prodMk_right)]
    exact lintegral_congr fun x ↦ by by_cases hx : (x, y) ∈ S <;> simp [hx]
  rw [heq]; exact (measurable_const.indicator hS).lintegral_prod_left'

private lemma measurableSet_mem_bhAliveAtSet (u : List ℕ) (T : ℝ≥0) :
    MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T} := by
  rw [show {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T} =
      {ω | ulamHarrisAlive (bhOffspring ω) u = true} ∩
        ({ω | bhBirthTime ω u ≤ T} ∩ {ω | T < bhDeathTime ω u}) by
    ext ω; simp [mem_bhAliveAtSet_iff]]
  exact (((measurable_ulamHarrisAlive u).comp measurable_bhOffspring)
      (measurableSet_singleton true)).inter
    ((measurableSet_le (measurable_bhBirthTime u) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_bhDeathTime u)))

section BranchingBrownianMotion

/-- Supercritical binary offspring measure `π_{1/4, 0, 3/4}` (`m = 3 / 2`) for the branching
Brownian motion witness. -/
def bbmOffspringMeasure : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bbmOffspringMeasure`. -/
theorem bbmOffspringMeasure_def :
    bbmOffspringMeasure = binaryOffspringMeasure (1 / 4) 0 (3 / 4) := by rfl

instance instIsProbabilityMeasureBbmOffspringMeasure :
    IsProbabilityMeasure bbmOffspringMeasure := by
  rw [bbmOffspringMeasure_def]
  exact isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)

instance instHasFiniteOffspringMeanBbmOffspringMeasure :
    HasFiniteOffspringMean bbmOffspringMeasure := by
  rw [bbmOffspringMeasure_def]
  exact hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)
    (by norm_num)

/-- Canonical product probability space `(Ω_BBM, bbmMeasure)` carrying a supercritical Markov
Bellman–Harris tree (`π_{1/4, 0, 3/4}`, rate `1` exponential lifetimes) and independent i.i.d.
standard Gaussian edge/leaf increments at every Ulam–Harris node. -/
def bbmMeasure : Measure ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ)) :=
  (bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)).prod
    (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bbmMeasure`. -/
theorem bbmMeasure_def :
    bbmMeasure =
      (bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)).prod
        (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) := by rfl

instance instIsProbabilityMeasureBbmMeasure : IsProbabilityMeasure bbmMeasure := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  rw [bbmMeasure_def]; infer_instance

/-- Branching Brownian motion position `M_T(u)` of node `u` at horizon `T`, summing edge
increments along strict ancestors `u.take r` (`r < u.length`) plus the leaf increment from
`bhBirthTime` to `T`. -/
def bbmPos (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ)) (u : List ℕ) : ℝ :=
  (∑ r ∈ Finset.range u.length, √(bhLifetime ω.1 (u.take r) : ℝ) * (ω.2 (u.take r)).1) +
    √(max 0 ((T : ℝ) - bhBirthTime ω.1 u)) * (ω.2 u).2

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bbmPos`. -/
theorem bbmPos_def (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ)) (u : List ℕ) :
    bbmPos T ω u =
      (∑ r ∈ Finset.range u.length, √(bhLifetime ω.1 (u.take r) : ℝ) * (ω.2 (u.take r)).1) +
        √(max 0 ((T : ℝ) - bhBirthTime ω.1 u)) * (ω.2 u).2 := by rfl

/-- Measurability of `Papers.arxiv_2309_05998.bbmPos T · u`. -/
@[fun_prop]
theorem measurable_bbmPos (T : ℝ≥0) (u : List ℕ) : Measurable (fun ω ↦ bbmPos T ω u) := by
  rw [show (fun ω ↦ bbmPos T ω u) = fun ω ↦
      (∑ r ∈ Finset.range u.length, √(bhLifetime ω.1 (u.take r) : ℝ) * (ω.2 (u.take r)).1) +
        √(max 0 ((T : ℝ) - bhBirthTime ω.1 u)) * (ω.2 u).2 from
    funext fun ω ↦ bbmPos_def T ω u]
  refine (Finset.measurable_sum _ fun r _ ↦ ?_).add ?_
  · exact (((measurable_pi_apply (u.take r)).comp
      (measurable_bhLifetime.comp measurable_fst)).coe_nnreal_real.sqrt).mul
      (measurable_fst.comp ((measurable_pi_apply (u.take r)).comp measurable_snd))
  · exact ((measurable_const.max (measurable_const.sub
      ((measurable_bhBirthTime u).comp measurable_fst).coe_nnreal_real)).sqrt).mul
      (measurable_snd.comp ((measurable_pi_apply u).comp measurable_snd))

/-- The tree projection `Prod.fst` under `Papers.arxiv_2309_05998.bbmMeasure` has law
`bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)`. -/
theorem hasLaw_fst_bbmMeasure :
    HasLaw (Prod.fst : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ) → (List ℕ → ℕ × ℝ≥0))
      (bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)) bbmMeasure := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  exact ⟨measurable_fst.aemeasurable, by simp [bbmMeasure_def, Measure.map_fst_prod]⟩

private lemma sum_range_bhLifetime_take (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    (∑ r ∈ Finset.range u.length, bhLifetime ω (u.take r)) = bhBirthTime ω u := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih =>
    rw [List.length_cons, Finset.sum_range_succ', bhBirthTime_cons, List.take_zero,
      bhLifetime_apply, add_comm]
    congr 1; rw [← ih (bhShift [i] ω)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [List.take_succ_cons, bhLifetime_apply]

private lemma hasLaw_gaussFst (w : List ℕ) :
    HasLaw (fun ω₂ : List ℕ → ℝ × ℝ ↦ (ω₂ w).1) (gaussianReal 0 1)
      (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ⟨(measurable_fst.comp (measurable_pi_apply w)).aemeasurable, by
    rw [show (fun ω₂ : List ℕ → ℝ × ℝ ↦ (ω₂ w).1) = Prod.fst ∘ (fun ω₂ ↦ ω₂ w) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply w), Measure.infinitePi_map_eval]
    simp [Measure.map_fst_prod]⟩

private lemma hasLaw_gaussSnd (w : List ℕ) :
    HasLaw (fun ω₂ : List ℕ → ℝ × ℝ ↦ (ω₂ w).2) (gaussianReal 0 1)
      (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ⟨(measurable_snd.comp (measurable_pi_apply w)).aemeasurable, by
    rw [show (fun ω₂ : List ℕ → ℝ × ℝ ↦ (ω₂ w).2) = Prod.snd ∘ (fun ω₂ ↦ ω₂ w) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply w), Measure.infinitePi_map_eval]
    simp [Measure.map_snd_prod]⟩

private lemma memLp_two_of_hasLaw_gaussian01 {P : Measure (List ℕ → ℝ × ℝ)}
    {Z : (List ℕ → ℝ × ℝ) → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : MemLp Z 2 P :=
  (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp
    (hZ.map_eq ▸ memLp_id_gaussianReal 2)

private lemma hasLaw_bbmPos_of_birthTime_le (T : ℝ≥0) {ω₁ : List ℕ → ℕ × ℝ≥0} {u : List ℕ}
    (hb : bhBirthTime ω₁ u ≤ T) :
    HasLaw (fun ω₂ : List ℕ → ℝ × ℝ ↦ bbmPos T (ω₁, ω₂) u) (gaussianReal 0 T)
      (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let P_g : Measure (List ℕ → ℝ × ℝ) :=
    Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
  refine ⟨((measurable_bbmPos T u).comp (measurable_const.prodMk measurable_id)).aemeasurable,
    Measure.ext_of_charFun ?_⟩
  let n := u.length
  let g : Fin (n + 1) → List ℕ := fun i ↦ if i.1 < n then u.take i.1 else u
  have hg_len : ∀ i : Fin (n + 1), (g i).length = i.1 := fun i ↦ by
    dsimp only [g]; split_ifs with h
    · exact List.length_take_of_le h.le
    · omega
  have hg_inj : Function.Injective g := fun i j hij ↦ by ext; rw [← hg_len i, ← hg_len j, hij]
  let X : Fin (n + 1) → (List ℕ → ℝ × ℝ) → ℝ := fun i ω₂ ↦
    if i.1 < n then √(bhLifetime ω₁ (g i) : ℝ) * (ω₂ (g i)).1
    else √(max 0 ((T : ℝ) - bhBirthTime ω₁ u)) * (ω₂ (g i)).2
  let v : Fin (n + 1) → ℝ≥0 := fun i ↦
    if i.1 < n then bhLifetime ω₁ (g i) else T - bhBirthTime ω₁ u
  have hsum_X : (fun ω₂ : List ℕ → ℝ × ℝ ↦ bbmPos T (ω₁, ω₂) u) =
      fun ω₂ ↦ ∑ i : Fin (n + 1), X i ω₂ := by
    funext ω₂; rw [bbmPos_def, Fin.sum_univ_castSucc]; congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [X, g]
    · simp [X, g]
  have hX_meas : ∀ i : Fin (n + 1), Measurable (X i) := fun i ↦ by
    dsimp only [X]; split_ifs
    · exact measurable_const.mul (measurable_fst.comp (measurable_pi_apply (g i)))
    · exact measurable_const.mul (measurable_snd.comp (measurable_pi_apply (g i)))
  have hX_ind : iIndepFun X P_g := by
    let ψ : Fin (n + 1) → (ℝ × ℝ) → ℝ := fun i p ↦
      if i.1 < n then √(bhLifetime ω₁ (g i) : ℝ) * p.1
      else √(max 0 ((T : ℝ) - bhBirthTime ω₁ u)) * p.2
    have hψ : ∀ i : Fin (n + 1), Measurable (ψ i) := fun i ↦ by
      dsimp only [ψ]; split_ifs <;> fun_prop
    have hbase : iIndepFun (fun i (ω₂ : List ℕ → ℝ × ℝ) ↦ ω₂ (g i)) P_g :=
      (iIndepFun_infinitePi (X := fun (_ : List ℕ) (p : ℝ × ℝ) ↦ p)
        fun _ ↦ measurable_id).precomp hg_inj
    exact hbase.comp ψ hψ
  have hX_law : ∀ i : Fin (n + 1), HasLaw (X i) (gaussianReal 0 (v i)) P_g := fun i ↦ by
    dsimp only [X, v]; split_ifs with hi
    · convert gaussianReal_const_mul (hasLaw_gaussFst (g i)) √(bhLifetime ω₁ (g i) : ℝ) using 2
      · simp
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg _)]
    · have hnn : 0 ≤ (T : ℝ) - bhBirthTime ω₁ u := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hb)
      convert gaussianReal_const_mul (hasLaw_gaussSnd (g i))
        √(max 0 ((T : ℝ) - bhBirthTime ω₁ u)) using 2
      · simp
      · ext; simp [max_eq_right hnn, Real.sq_sqrt hnn, NNReal.coe_sub hb]
  have hsum_v : (∑ i : Fin (n + 1), v i) = T := by
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin n, v i.castSucc) = bhBirthTime ω₁ u := by
      rw [← sum_range_bhLifetime_take ω₁ u, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v, g, i.2]
    rw [h1]; simp [v, add_tsub_cancel_of_le hb]
  ext t
  rw [hsum_X, iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (hX_meas i).aemeasurable) hX_ind]
  simp_rw [fun i ↦ (hX_law i).map_eq]
  rw [Finset.prod_apply]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    ← Complex.ofReal_sum, ← NNReal.coe_sum, hsum_v]

/-- Marker hypothesis `(M1)` for the branching Brownian motion witness
`Papers.arxiv_2309_05998.bbmPos`
under `Papers.arxiv_2309_05998.bbmMeasure` with marginal law `gaussianReal 0 T`. -/
theorem isTreeIndependentMarker_bbmPos (T : ℝ≥0) :
    IsTreeIndependentMarker bbmMeasure Prod.fst (bbmPos T) (gaussianReal 0 T) T := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  rw [isTreeIndependentMarker_iff]
  refine ⟨fun u ↦ (measurable_bbmPos T u).aemeasurable, fun u {S B} hS hB ↦ ?_⟩
  let P_t := bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)
  let P_g : Measure (List ℕ → ℝ × ℝ) :=
    Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
  let E₁ : Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ)) :=
    {ω | u ∈ bhAliveAtSet ω.1 T ∧ ω.1 ∈ S ∧ bbmPos T ω u ∈ B}
  let E₂ : Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ)) :=
    {ω | u ∈ bhAliveAtSet ω.1 T ∧ ω.1 ∈ S}
  have hE₁ : MeasurableSet E₁ := by
    rw [show E₁ = (Prod.fst ⁻¹' {ω₁ | u ∈ bhAliveAtSet ω₁ T} ∩ Prod.fst ⁻¹' S) ∩
        ((fun ω ↦ bbmPos T ω u) ⁻¹' B) from by ext ω; simp [E₁, and_assoc]]
    exact (((measurableSet_mem_bhAliveAtSet u T).preimage measurable_fst).inter
      (hS.preimage measurable_fst)).inter ((measurable_bbmPos T u) hB)
  have hE₂ : MeasurableSet E₂ :=
    ((measurableSet_mem_bhAliveAtSet u T).preimage measurable_fst).inter
      (hS.preimage measurable_fst)
  rw [show bbmMeasure = P_t.prod P_g from rfl, Measure.prod_apply hE₁, Measure.prod_apply hE₂]
  have hsec : ∀ ω₁ : List ℕ → ℕ × ℝ≥0,
      P_g (Prod.mk ω₁ ⁻¹' E₁) = P_g (Prod.mk ω₁ ⁻¹' E₂) * gaussianReal 0 T B := fun ω₁ ↦ by
    by_cases hmem : u ∈ bhAliveAtSet ω₁ T ∧ ω₁ ∈ S
    · have hb : bhBirthTime ω₁ u ≤ T := (mem_bhAliveAtSet_iff.mp hmem.1).2.1
      have hm_sec : Measurable (fun ω₂ : List ℕ → ℝ × ℝ ↦ bbmPos T (ω₁, ω₂) u) :=
        (measurable_bbmPos T u).comp measurable_prodMk_left
      rw [show Prod.mk ω₁ ⁻¹' E₁ = (fun ω₂ ↦ bbmPos T (ω₁, ω₂) u) ⁻¹' B from
          by ext ω₂; simp [E₁, hmem],
        show Prod.mk ω₁ ⁻¹' E₂ = Set.univ from by ext ω₂; simp [E₂, hmem],
        measure_univ, one_mul, ← Measure.map_apply hm_sec hB]
      exact congrArg (fun m : Measure ℝ ↦ m B) (hasLaw_bbmPos_of_birthTime_le T hb).map_eq
    · have h1e : Prod.mk ω₁ ⁻¹' E₁ = ∅ := by
        ext ω₂; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, E₁]; exact fun h ↦ hmem ⟨h.1, h.2.1⟩
      have h2e : Prod.mk ω₁ ⁻¹' E₂ = ∅ := by
        ext ω₂; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, E₂]; exact hmem
      simp [h1e, h2e]
  simp_rw [hsec]
  exact lintegral_mul_const _ (measurable_measure_prodMk_left P_g hE₂)

private lemma ae_bhBirthTime_ne_one (u : List ℕ) :
    ∀ᵐ ω₁ ∂bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1), bhBirthTime ω₁ u ≠ 1 := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  let P_t := bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)
  rcases List.eq_nil_or_concat u with rfl | ⟨p, i, rfl⟩
  · exact ae_of_all _ fun _ ↦ by simp
  · rw [ae_iff]
    let S₁ : Set (List ℕ) := {p}
    let S₂ : Set (List ℕ) := {w : List ℕ | w.length < p.length}
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : List ℕ ↦ bbmOffspringMeasure.prod (nnrealExpMeasure 1))
      (Set.disjoint_singleton_left.mpr (fun h : p ∈ S₂ ↦ lt_irrefl p.length h))
    let birthOf : (↥S₂ → ℕ × ℝ≥0) → ℝ≥0 := fun f ↦
      ∑ r : Fin p.length,
        (f ⟨p.take r.1, by simp [S₂, List.length_take_of_le r.2.le, r.2]⟩).2
    have hbirth_eq : (fun ω₁ ↦ bhBirthTime ω₁ p) = fun ω₁ ↦ birthOf (S₂.domRestrict ω₁) := by
      funext ω₁; dsimp only [birthOf, Set.domRestrict]
      rw [← sum_range_bhLifetime_take ω₁ p, ← Fin.sum_univ_eq_sum_range]; rfl
    have hind' : IndepFun (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ p).2)
        (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ bhBirthTime ω₁ p) P_t := by
      let φ₀ : (↥S₁ → ℕ × ℝ≥0) → ℝ≥0 := fun f ↦ (f ⟨p, Set.mem_singleton p⟩).2
      have hφ₀ : Measurable φ₀ :=
        measurable_snd.comp (measurable_pi_apply (⟨p, Set.mem_singleton p⟩ : ↥S₁))
      have hbirth_m : Measurable birthOf :=
        Finset.measurable_sum _ fun r _ ↦ measurable_snd.comp
          (measurable_pi_apply (⟨p.take r.1, by
            simp [S₂, List.length_take_of_le r.2.le, r.2]⟩ : ↥S₂))
      rw [hbirth_eq]
      exact hind.comp hφ₀ hbirth_m
    have hlaw_p : P_t.map (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ p).2) = nnrealExpMeasure 1 := by
      dsimp only [P_t]
      rw [show (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ p).2) = Prod.snd ∘ (fun ω₁ ↦ ω₁ p) from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply p), bhTreeMeasure_map_eval,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hprod := hind'.map_prod_eq_prod_map_map
      (measurable_snd.comp (measurable_pi_apply p)).aemeasurable
      (measurable_bhBirthTime p).aemeasurable
    have hlaw_p' : P_t.map (Prod.snd ∘ fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ p) = nnrealExpMeasure 1 :=
      hlaw_p
    rw [hlaw_p'] at hprod
    have hpre : {ω₁ : List ℕ → ℕ × ℝ≥0 | ¬bhBirthTime ω₁ (p.concat i) ≠ 1} =
        (fun ω₁ ↦ ((Prod.snd ∘ fun ω₁ ↦ ω₁ p) ω₁, bhBirthTime ω₁ p)) ⁻¹'
          {q : ℝ≥0 × ℝ≥0 | q.2 + q.1 = 1} := by
      ext ω₁; simp [List.concat_eq_append]
    have hdiag : MeasurableSet {q : ℝ≥0 × ℝ≥0 | q.2 + q.1 = 1} :=
      measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
    rw [hpre]
    change P_t ((fun ω₁ ↦ ((Prod.snd ∘ fun ω₁ ↦ ω₁ p) ω₁, bhBirthTime ω₁ p)) ⁻¹'
        {q : ℝ≥0 × ℝ≥0 | q.2 + q.1 = 1}) = 0
    rw [← Measure.map_apply ((measurable_snd.comp (measurable_pi_apply p)).prodMk
        (measurable_bhBirthTime p)) hdiag, hprod, Measure.prod_apply_symm hdiag]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right (nnrealExpMeasure 1) hdiag) |>.mpr
      (ae_of_all _ fun b ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hb : b ≤ 1
    · have hsub : (fun x ↦ (x, b)) ⁻¹' {q : ℝ≥0 × ℝ≥0 | q.2 + q.1 = 1} = {1 - b} := by
        ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ eq_tsub_of_add_eq (add_comm b t ▸ h),
          fun h ↦ by rw [h, add_tsub_cancel_of_le hb]⟩
      rw [hsub]; exact measure_singleton (1 - b)
    · have hemp : (fun x ↦ (x, b)) ⁻¹' {q : ℝ≥0 × ℝ≥0 | q.2 + q.1 = 1} = ∅ := by
        ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hb (le_trans le_self_add h.le)
      rw [hemp, measure_empty]

private lemma insertU_map_infinitePi (u : List ℕ) :
    ((gaussianReal 0 1).prod
      (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))).map
        (fun (p : ℝ × (List ℕ → ℝ × ℝ)) w ↦ if w = u then ((p.2 u).1, p.1) else p.2 w) =
      Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  classical
  let μ₀ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let P_g := Measure.infinitePi fun _ : List ℕ ↦ μ₀
  let φ : ℝ × (List ℕ → ℝ × ℝ) → (List ℕ → ℝ × ℝ) :=
    fun p w ↦ if w = u then ((p.2 u).1, p.1) else p.2 w
  have hmφ : Measurable φ := measurable_pi_iff.mpr fun w ↦ by
    by_cases hw : w = u
    · simp only [φ, hw, ↓reduceIte]
      exact (measurable_fst.comp
        ((measurable_pi_apply u).comp measurable_snd)).prodMk measurable_fst
    · simp only [φ, hw, ↓reduceIte]; exact (measurable_pi_apply w).comp measurable_snd
  change ((gaussianReal 0 1).prod P_g).map φ = P_g
  refine Measure.eq_infinitePi (fun _ : List ℕ ↦ μ₀) fun s t ht ↦ ?_
  rw [Measure.map_apply hmφ (MeasurableSet.pi s.countable_toSet fun w _ ↦ ht w)]
  by_cases hu : u ∈ s
  · let s' := s.erase u
    have hpre : φ ⁻¹' Set.pi (s : Set (List ℕ)) t =
        {p : ℝ × (List ℕ → ℝ × ℝ) | ((p.2 u).1, p.1) ∈ t u ∧ ∀ w ∈ s', p.2 w ∈ t w} := by
      ext ⟨z, ω₂⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq, φ]
      refine ⟨fun h ↦ ⟨by simpa using h u hu, fun w hw ↦ by
          simpa [(Finset.mem_erase.mp hw).1] using h w (Finset.mem_erase.mp hw).2⟩,
        fun ⟨hu_m, hs'⟩ w hw ↦ by
          by_cases hwu : w = u
          · subst hwu; simpa using hu_m
          · simp only [hwu, ↓reduceIte]; exact hs' w (Finset.mem_erase.mpr ⟨hwu, hw⟩)⟩
    have hm_rest : MeasurableSet {p : ℝ × (List ℕ → ℝ × ℝ) | ∀ w ∈ s', p.2 w ∈ t w} := by
      rw [show {p : ℝ × (List ℕ → ℝ × ℝ) | ∀ w ∈ s', p.2 w ∈ t w} =
          ⋂ w ∈ s', (fun p : ℝ × (List ℕ → ℝ × ℝ) ↦ p.2 w) ⁻¹' (t w) by ext p; simp]
      exact MeasurableSet.biInter s'.countable_toSet fun w _ ↦
        ((measurable_pi_apply w).comp measurable_snd) (ht w)
    have hset_m : MeasurableSet
        {p : ℝ × (List ℕ → ℝ × ℝ) | ((p.2 u).1, p.1) ∈ t u ∧ ∀ w ∈ s', p.2 w ∈ t w} :=
      (((measurable_fst.comp ((measurable_pi_apply u).comp measurable_snd)).prodMk
        measurable_fst) (ht u)).inter hm_rest
    rw [hpre, Measure.prod_apply hset_m]
    have hdisj : Disjoint ({u} : Set (List ℕ)) (s' : Set (List ℕ)) :=
      Set.disjoint_singleton_left.mpr (by
        simp only [Finset.mem_coe, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          not_false_eq_true, s'])
    let φ₀ : (↥({u} : Set (List ℕ)) → ℝ × ℝ) → ℝ := fun y ↦ (y ⟨u, Set.mem_singleton u⟩).1
    have hφ₀ : Measurable φ₀ :=
      measurable_fst.comp (measurable_pi_apply (⟨u, Set.mem_singleton u⟩ : ↥({u} : Set (List ℕ))))
    have hind := (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : List ℕ ↦ μ₀) hdisj).comp hφ₀ measurable_id
    let B₂ : Set (↥(s' : Set (List ℕ)) → ℝ × ℝ) := Set.pi Set.univ fun w ↦ t w.1
    have hB₂_meas : MeasurableSet B₂ := MeasurableSet.univ_pi fun w ↦ ht w.1
    have hfst_m : Measurable (fun ω₂ : List ℕ → ℝ × ℝ ↦ (ω₂ u).1) :=
      measurable_fst.comp (measurable_pi_apply u)
    have hsec : ∀ z : ℝ, P_g (Prod.mk z ⁻¹' {p : ℝ × (List ℕ → ℝ × ℝ) |
            ((p.2 u).1, p.1) ∈ t u ∧ ∀ w ∈ s', p.2 w ∈ t w}) =
          (gaussianReal 0 1) {x : ℝ | (x, z) ∈ t u} * ∏ w ∈ s', μ₀ (t w) := fun z ↦ by
      let B₁ : Set ℝ := {x : ℝ | (x, z) ∈ t u}
      have hB₁_meas : MeasurableSet B₁ := (ht u).preimage measurable_prodMk_right
      have hinter : Prod.mk z ⁻¹' {p : ℝ × (List ℕ → ℝ × ℝ) |
            ((p.2 u).1, p.1) ∈ t u ∧ ∀ w ∈ s', p.2 w ∈ t w} =
          (φ₀ ∘ fun ω₂ : List ℕ → ℝ × ℝ ↦ ({u} : Set (List ℕ)).domRestrict ω₂) ⁻¹' B₁ ∩
            (id ∘ fun ω₂ : List ℕ → ℝ × ℝ ↦ (s' : Set (List ℕ)).domRestrict ω₂) ⁻¹' B₂ := by
        ext ω₂; simp [φ₀, B₁, B₂, Set.domRestrict]
      rw [hinter, hind.measure_inter_preimage_eq_mul _ _ hB₁_meas hB₂_meas,
        show (φ₀ ∘ fun ω₂ : List ℕ → ℝ × ℝ ↦ ({u} : Set (List ℕ)).domRestrict ω₂) =
          fun ω₂ ↦ (ω₂ u).1 from rfl,
        ← Measure.map_apply hfst_m hB₁_meas, (hasLaw_gaussFst u).map_eq]
      congr 1
      rw [show (id ∘ fun ω₂ : List ℕ → ℝ × ℝ ↦ (s' : Set (List ℕ)).domRestrict ω₂) ⁻¹' B₂ =
          Set.pi (s' : Set (List ℕ)) t from by ext ω₂; simp [B₂, Set.domRestrict],
        Measure.infinitePi_pi _ fun w _ ↦ ht w]
    simp_rw [hsec]
    rw [show (∫⁻ x : ℝ, (gaussianReal 0 1) {x_1 | (x_1, x) ∈ t u} * ∏ w ∈ s', μ₀ (t w)
          ∂gaussianReal 0 1) =
        (∫⁻ x : ℝ, (gaussianReal 0 1) ((fun x_1 ↦ (x_1, x)) ⁻¹' t u) ∂gaussianReal 0 1) *
          ∏ w ∈ s', μ₀ (t w) from
        lintegral_mul_const _ (measurable_measure_prodMk_right (gaussianReal 0 1) (ht u)),
      ← Measure.prod_apply_symm (ht u)]
    exact Finset.mul_prod_erase s (fun w ↦ μ₀ (t w)) hu
  · have hpre : φ ⁻¹' Set.pi (s : Set (List ℕ)) t = Set.univ ×ˢ Set.pi (s : Set (List ℕ)) t := by
      ext ⟨z, ω₂⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Set.mem_univ, true_and, φ]
      refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
      · have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw)
        simpa [hwu] using h w hw
      · have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw)
        simpa [hwu] using h w hw
    rw [hpre, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ fun w _ ↦ ht w]

private lemma ae_bbmPos_ne_of_ne {u v : List ℕ} (huv : u ≠ v) :
    ∀ᵐ ω ∂bbmMeasure, bhBirthTime ω.1 u < 1 → bbmPos 1 ω u ≠ bbmPos 1 ω v := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  let P_t := bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)
  let P_g : Measure (List ℕ → ℝ × ℝ) :=
    Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
  rw [ae_iff]
  let D : Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ)) :=
    {ω | bhBirthTime ω.1 u < 1 ∧ bbmPos 1 ω u = bbmPos 1 ω v}
  have hD_meas : MeasurableSet D :=
    (measurableSet_lt ((measurable_bhBirthTime u).comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (measurable_bbmPos 1 u) (measurable_bbmPos 1 v))
  rw [show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ) |
        ¬(bhBirthTime ω.1 u < 1 → bbmPos 1 ω u ≠ bbmPos 1 ω v)} = D from by ext ω; simp [D],
    show bbmMeasure = P_t.prod P_g from rfl, Measure.prod_apply hD_meas]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left P_g hD_meas) |>.mpr
    (ae_of_all _ fun ω₁ ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hlt : bhBirthTime ω₁ u < 1
  · let φ : ℝ × (List ℕ → ℝ × ℝ) → (List ℕ → ℝ × ℝ) :=
      fun p w ↦ if w = u then ((p.2 u).1, p.1) else p.2 w
    have hmφ : Measurable φ := measurable_pi_iff.mpr fun w ↦ by
      by_cases hw : w = u
      · simp only [φ, hw, ↓reduceIte]
        exact (measurable_fst.comp
          ((measurable_pi_apply u).comp measurable_snd)).prodMk measurable_fst
      · simp only [φ, hw, ↓reduceIte]; exact (measurable_pi_apply w).comp measurable_snd
    have hpre_sec : Prod.mk ω₁ ⁻¹' D =
        {ω₂ : List ℕ → ℝ × ℝ | bbmPos 1 (ω₁, ω₂) u = bbmPos 1 (ω₁, ω₂) v} := by
      ext ω₂; simp [D, hlt]
    have hsec_m : MeasurableSet
        {ω₂ : List ℕ → ℝ × ℝ | bbmPos 1 (ω₁, ω₂) u = bbmPos 1 (ω₁, ω₂) v} :=
      hpre_sec ▸ hD_meas.preimage measurable_prodMk_left
    rw [hpre_sec]; dsimp only [P_g]
    rw [← insertU_map_infinitePi u, Measure.map_apply hmφ hsec_m,
      Measure.prod_apply_symm (hmφ hsec_m)]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right (gaussianReal 0 1)
      (hmφ hsec_m)) |>.mpr (ae_of_all _ fun ω₂ ↦ ?_)
    dsimp only [Pi.zero_apply]
    let c : ℝ := √(max 0 ((1 : ℝ) - bhBirthTime ω₁ u))
    have hc_pos : 0 < c := by
      have hpos : 0 < (1 : ℝ) - bhBirthTime ω₁ u := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
      dsimp only [c]; rw [max_eq_right hpos.le]; exact Real.sqrt_pos.mpr hpos
    let A_u : ℝ := ∑ r ∈ Finset.range u.length, √(bhLifetime ω₁ (u.take r) : ℝ) * (ω₂ (u.take r)).1
    let B_v : ℝ := bbmPos 1 (ω₁, ω₂) v
    have hφ_u : ∀ z : ℝ, bbmPos 1 (ω₁, φ (z, ω₂)) u = A_u + c * z := fun z ↦ by
      rw [bbmPos_def]; congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hne : u.take r ≠ u := fun heq ↦ (Finset.mem_range.mp hr).ne
          (List.length_take_of_le (Finset.mem_range.mp hr).le ▸ congrArg List.length heq)
        simp [φ, hne]
      · simp [φ, c]
    have hφ_v : ∀ z : ℝ, bbmPos 1 (ω₁, φ (z, ω₂)) v = B_v := fun z ↦ by
      dsimp only [B_v]; rw [bbmPos_def, bbmPos_def]; congr 1
      · exact Finset.sum_congr rfl fun r _ ↦ by by_cases htake : v.take r = u <;> simp [φ, htake]
      · simp [φ, huv.symm]
    have hsub_eq : (fun z ↦ (z, ω₂)) ⁻¹' (φ ⁻¹'
          {ω₂' : List ℕ → ℝ × ℝ | bbmPos 1 (ω₁, ω₂') u = bbmPos 1 (ω₁, ω₂') v}) =
        {(B_v - A_u) / c} := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, hφ_u, hφ_v]
      exact ⟨fun h ↦ eq_div_of_mul_eq hc_pos.ne' (by linarith),
        fun h ↦ by rw [h, mul_div_cancel₀ _ hc_pos.ne']; ring⟩
    rw [hsub_eq]; exact (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton _
  · have hemp : Prod.mk ω₁ ⁻¹' D = ∅ := by ext ω₂; simp [D, hlt]
    rw [hemp, measure_empty]

/-- Marker hypothesis `(M2)` for the branching Brownian motion witness
`Papers.arxiv_2309_05998.bbmPos 1`
under `Papers.arxiv_2309_05998.bbmMeasure` at time `T = 1`. -/
theorem hasPairwiseDistinctAliveMarkers_bbmPos :
    HasPairwiseDistinctAliveMarkers bbmMeasure Prod.fst (bbmPos 1) 1 := by
  have hae_birth : ∀ᵐ ω ∂bbmMeasure, ∀ u : List ℕ, bhBirthTime ω.1 u ≠ 1 :=
    ae_all_iff.mpr fun u ↦ by
      have hm : MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | ¬bhBirthTime ω₁ u ≠ 1} := by
        simp_rw [not_not]; exact (measurable_bhBirthTime u) (measurableSet_singleton 1)
      rw [ae_iff, show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ) | ¬bhBirthTime ω.1 u ≠ 1} =
          Prod.fst ⁻¹' {ω₁ | ¬bhBirthTime ω₁ u ≠ 1} from rfl,
        ← Measure.map_apply measurable_fst hm, hasLaw_fst_bbmMeasure.map_eq]
      exact ae_iff.mp (ae_bhBirthTime_ne_one u)
  have hall_pair : ∀ᵐ ω ∂bbmMeasure, ∀ (u v : List ℕ), u ≠ v →
      bhBirthTime ω.1 u < 1 → bbmPos 1 ω u ≠ bbmPos 1 ω v :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦
      if huv : u = v then ae_of_all _ fun _ h ↦ (h huv).elim
      else by filter_upwards [ae_bbmPos_ne_of_ne huv] with ω h _; exact h
  rw [hasPairwiseDistinctAliveMarkers_iff]
  filter_upwards [hae_birth, hall_pair] with ω hbirth hpair u hu v hv huv
  exact hpair u v huv (lt_of_le_of_ne (mem_bhAliveAtSet_iff.mp hu).2.1 (hbirth u))

private lemma memLp_two_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  change MemLp ((fun p : α × β ↦ f p.1) * (fun p : α × β ↦ g p.2)) 2 (μ.prod ν)
  rw [memLp_two_iff_integrable_sq
    ((hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd))]
  simp only [Pi.mul_apply, mul_pow]
  exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).mul_prod
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)

private lemma covariance_prod_mul_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : α → ℝ} {U V : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hU : MemLp U 2 ν) (hV : MemLp V 2 ν) (hUV : IndepFun U V ν)
    (hUm : ∫ y, U y ∂ν = 0) (hVm : ∫ y, V y ∂ν = 0) :
    cov[fun p : α × β ↦ f p.1 * U p.2, fun p : α × β ↦ g p.1 * V p.2; μ.prod ν] = 0 := by
  rw [covariance_eq_sub (memLp_two_prod_mul hf hU) (memLp_two_prod_mul hg hV), Pi.mul_def,
    show (fun p : α × β ↦ (f p.1 * U p.2) * (g p.1 * V p.2)) =
      fun p ↦ (f p.1 * g p.1) * (U p.2 * V p.2) from funext fun p ↦ by ring,
    integral_prod_mul (f := fun x ↦ f x * g x) (g := fun y ↦ U y * V y),
    integral_prod_mul (f := f) (g := U), integral_prod_mul (f := g) (g := V), hUm, hVm,
    show (fun y ↦ U y * V y) = U * V from rfl,
    hUV.integral_mul_eq_mul_integral hU.aestronglyMeasurable hV.aestronglyMeasurable, hUm, hVm]
  ring

private lemma covariance_prod_mul_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} {U : β → ℝ} (hf : MemLp f 2 μ) (hU : MemLp U 2 ν)
    (hUm : ∫ y, U y ∂ν = 0) (hUsq : ∫ y, U y ^ 2 ∂ν = 1) :
    cov[fun p : α × β ↦ f p.1 * U p.2, fun p : α × β ↦ f p.1 * U p.2; μ.prod ν] =
      ∫ x, f x ^ 2 ∂μ := by
  rw [covariance_eq_sub (memLp_two_prod_mul hf hU) (memLp_two_prod_mul hf hU), Pi.mul_def,
    show (fun p : α × β ↦ (f p.1 * U p.2) * (f p.1 * U p.2)) =
      fun p ↦ f p.1 ^ 2 * U p.2 ^ 2 from funext fun p ↦ by ring,
    integral_prod_mul (f := fun x ↦ f x ^ 2) (g := fun y ↦ U y ^ 2),
    integral_prod_mul (f := f) (g := U), hUsq, hUm]
  ring

private lemma covariance_bbmPos_root_children_of_prod (Q : Measure (List ℕ → ℕ × ℝ≥0))
    [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ((ω₁ []).2 : ℝ)) Q) :
    cov[fun ω ↦ bbmPos 1 ω [0], fun ω ↦ bbmPos 1 ω [1];
        Q.prod (Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))] =
      ∫ ω₁ : List ℕ → ℕ × ℝ≥0, ((ω₁ []).2 : ℝ) ∂Q := by
  let P_g : Measure (List ℕ → ℝ × ℝ) :=
    Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
  let a : (List ℕ → ℕ × ℝ≥0) → ℝ := fun ω₁ ↦ √((ω₁ []).2 : ℝ)
  let b : (List ℕ → ℕ × ℝ≥0) → ℝ := fun ω₁ ↦ √(max 0 (1 - ((ω₁ []).2 : ℝ)))
  let Z₀ : (List ℕ → ℝ × ℝ) → ℝ := fun ω₂ ↦ (ω₂ []).1
  let Z₁ : (List ℕ → ℝ × ℝ) → ℝ := fun ω₂ ↦ (ω₂ [0]).2
  let Z₂ : (List ℕ → ℝ × ℝ) → ℝ := fun ω₂ ↦ (ω₂ [1]).2
  have ha_m : Measurable a := (measurable_snd.comp (measurable_pi_apply [])).coe_nnreal_real.sqrt
  have hb_m : Measurable b := (measurable_const.max (measurable_const.sub
    (measurable_snd.comp (measurable_pi_apply [])).coe_nnreal_real)).sqrt
  have ha_2 : MemLp a 2 Q := (memLp_two_iff_integrable_sq ha_m.aestronglyMeasurable).mpr
    (hQ.congr (ae_of_all _ fun ω₁ ↦ (Real.sq_sqrt (NNReal.coe_nonneg _)).symm))
  have hb_2 : MemLp b 2 Q := MemLp.of_bound hb_m.aestronglyMeasurable 1 (ae_of_all _ fun ω₁ ↦ by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (max_le zero_le_one (sub_le_self 1 (NNReal.coe_nonneg _))))
  have hZ0_2 := memLp_two_of_hasLaw_gaussian01 (hasLaw_gaussFst [])
  have hZ1_2 := memLp_two_of_hasLaw_gaussian01 (hasLaw_gaussSnd [0])
  have hZ2_2 := memLp_two_of_hasLaw_gaussian01 (hasLaw_gaussSnd [1])
  have hZ0_m : ∫ ω₂, Z₀ ω₂ ∂P_g = 0 := by
    rw [(hasLaw_gaussFst []).integral_eq, integral_id_gaussianReal]
  have hZ1_m : ∫ ω₂, Z₁ ω₂ ∂P_g = 0 := by
    rw [(hasLaw_gaussSnd [0]).integral_eq, integral_id_gaussianReal]
  have hZ2_m : ∫ ω₂, Z₂ ω₂ ∂P_g = 0 := by
    rw [(hasLaw_gaussSnd [1]).integral_eq, integral_id_gaussianReal]
  have hZ0_sq : ∫ ω₂, Z₀ ω₂ ^ 2 ∂P_g = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [← (hasLaw_gaussFst []).map_eq, variance_id_map (hasLaw_gaussFst []).aemeasurable,
      variance_eq_sub hZ0_2, hZ0_m, zero_pow two_ne_zero, sub_zero] at hvar
    simpa [Pi.pow_apply] using hvar
  have hind_01 : IndepFun Z₀ Z₁ P_g :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun
      (by simp : ([] : List ℕ) ≠ [0])).comp measurable_fst measurable_snd
  have hind_02 : IndepFun Z₀ Z₂ P_g :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun
      (by simp : ([] : List ℕ) ≠ [1])).comp measurable_fst measurable_snd
  have hind_12 : IndepFun Z₁ Z₂ P_g :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun
      (by simp : ([0] : List ℕ) ≠ [1])).comp measurable_snd measurable_snd
  have h0_eq : (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ) ↦ bbmPos 1 ω [0]) =
      (fun ω ↦ a ω.1 * Z₀ ω.2) + (fun ω ↦ b ω.1 * Z₁ ω.2) := by
    funext ω; simp [bbmPos_def, a, b, Z₀, Z₁]
  have h1_eq : (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ) ↦ bbmPos 1 ω [1]) =
      (fun ω ↦ a ω.1 * Z₀ ω.2) + (fun ω ↦ b ω.1 * Z₂ ω.2) := by
    funext ω; simp [bbmPos_def, a, b, Z₀, Z₂]
  rw [h0_eq, h1_eq,
    covariance_add_left (memLp_two_prod_mul ha_2 hZ0_2) (memLp_two_prod_mul hb_2 hZ1_2)
      ((memLp_two_prod_mul ha_2 hZ0_2).add (memLp_two_prod_mul hb_2 hZ2_2)),
    covariance_add_right (memLp_two_prod_mul ha_2 hZ0_2) (memLp_two_prod_mul ha_2 hZ0_2)
      (memLp_two_prod_mul hb_2 hZ2_2),
    covariance_add_right (memLp_two_prod_mul hb_2 hZ1_2) (memLp_two_prod_mul ha_2 hZ0_2)
      (memLp_two_prod_mul hb_2 hZ2_2),
    covariance_prod_mul_self ha_2 hZ0_2 hZ0_m hZ0_sq,
    covariance_prod_mul_eq_zero ha_2 hb_2 hZ0_2 hZ2_2 hind_02 hZ0_m hZ2_m,
    covariance_prod_mul_eq_zero hb_2 ha_2 hZ1_2 hZ0_2 hind_01.symm hZ1_m hZ0_m,
    covariance_prod_mul_eq_zero hb_2 hb_2 hZ1_2 hZ2_2 hind_12 hZ1_m hZ2_m,
    add_zero, add_zero, add_zero]
  exact integral_congr_ae (ae_of_all _ fun ω₁ ↦ Real.sq_sqrt (NNReal.coe_nonneg _))

private lemma map_bbmRootSnd :
    (bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)).map
        (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) = nnrealExpMeasure 1 := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  rw [show (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) = Prod.snd ∘ (fun ω₁ ↦ ω₁ []) from rfl,
    ← Measure.map_map measurable_snd (measurable_pi_apply []), bhTreeMeasure_map_eval,
    Measure.map_snd_prod]
  simp

/-- Genuine sibling correlation in the branching Brownian motion witness:
`cov[bbmPos 1 · [0], bbmPos 1 · [1]; bbmMeasure] = 1 ≠ 0`. -/
theorem covariance_bbmPos_root_children :
    cov[fun ω ↦ bbmPos 1 ω [0], fun ω ↦ bbmPos 1 ω [1]; bbmMeasure] = 1 := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  let P_t := bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)
  have hmeas_r : Measurable (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) :=
    measurable_snd.comp (measurable_pi_apply [])
  have hlaw_tau : HasLaw (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ((ω₁ []).2 : ℝ)) (expMeasure 1) P_t :=
    ⟨hmeas_r.coe_nnreal_real.aemeasurable, by
      rw [show (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ((ω₁ []).2 : ℝ)) =
          NNReal.toReal ∘ (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) from rfl,
        ← Measure.map_map measurable_coe_nnreal_real hmeas_r, map_bbmRootSnd, nnrealExpMeasure_def,
        Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      nth_rw 2 [← Measure.map_id (μ := expMeasure 1)]
      exact Measure.map_congr ((ae_pos_expMeasure 1).mono fun x hx ↦ Real.coe_toNNReal x hx.le)⟩
  have hQ_int : Integrable (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ((ω₁ []).2 : ℝ)) P_t :=
    (integrable_map_measure aestronglyMeasurable_id hlaw_tau.aemeasurable).mp
      (hlaw_tau.map_eq ▸ (integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all _ fun _ ↦ pow_one _))
  rw [bbmMeasure_def, covariance_bbmPos_root_children_of_prod P_t hQ_int,
    hlaw_tau.integral_eq, integral_id_expMeasure one_pos, inv_one]

/-- Strictly positive sibling covariance conditioned on the root dying at or before time `1`:
`0 < cov[bbmPos 1 · [0], bbmPos 1 · [1]; cond bbmMeasure {ω | (ω.1 []).2 ≤ 1}]`. -/
theorem covariance_bbmPos_root_children_cond_pos :
    0 < cov[fun ω ↦ bbmPos 1 ω [0], fun ω ↦ bbmPos 1 ω [1];
      cond bbmMeasure {ω | (ω.1 []).2 ≤ 1}] := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  let P_t := bhTreeMeasure bbmOffspringMeasure (nnrealExpMeasure 1)
  let P_g : Measure (List ℕ → ℝ × ℝ) :=
    Measure.infinitePi fun _ : List ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
  let S_t : Set (List ℕ → ℕ × ℝ≥0) := {ω₁ | (ω₁ []).2 ≤ 1}
  have hS_t : MeasurableSet S_t :=
    measurableSet_le (measurable_snd.comp (measurable_pi_apply [])) measurable_const
  have hmeas_r : Measurable (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) :=
    measurable_snd.comp (measurable_pi_apply [])
  have hPt_S : P_t S_t = ENNReal.ofReal (1 - Real.exp (-1)) := by
    rw [show S_t = (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) ⁻¹' Iic 1 from rfl,
      ← Measure.map_apply hmeas_r measurableSet_Iic, map_bbmRootSnd, ← compl_Ioi,
      measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
      ← ENNReal.ofReal_toReal (measure_ne_top (nnrealExpMeasure 1) _), ← Measure.real_def,
      measureReal_Ioi_nnrealExpMeasure one_pos 1]
    simp only [NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  have hPt_ne0 : P_t S_t ≠ 0 := by
    rw [hPt_S]
    exact (ENNReal.ofReal_pos.mpr
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])).ne'
  have hcond_prob : IsProbabilityMeasure (cond P_t S_t) := cond_isProbabilityMeasure hPt_ne0
  have hcond_eq : cond bbmMeasure {ω | (ω.1 []).2 ≤ 1} = (cond P_t S_t).prod P_g := by
    rw [bbmMeasure_def, show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ × ℝ) | (ω.1 []).2 ≤ 1} =
        S_t ×ˢ Set.univ from by ext ⟨ω₁, ω₂⟩; simp [S_t]]
    refine Measure.ext_prod fun {A B} _ _ ↦ ?_
    dsimp only [P_t, P_g]
    rw [Measure.prod_prod, cond_apply (hS_t.prod MeasurableSet.univ), cond_apply hS_t,
      Measure.prod_prod, Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod,
      measure_univ, mul_one, mul_assoc]
  have hQ_int : Integrable (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ((ω₁ []).2 : ℝ)) (cond P_t S_t) := by
    refine (integrable_const (1 : ℝ)).mono' hmeas_r.coe_nnreal_real.aestronglyMeasurable ?_
    filter_upwards [ae_cond_mem hS_t] with ω₁ hω₁
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact NNReal.coe_le_coe.mpr hω₁
  rw [hcond_eq, covariance_bbmPos_root_children_of_prod (cond P_t S_t) hQ_int]
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
    hQ_int).mpr ?_
  have h0 : P_t {ω₁ : List ℕ → ℕ × ℝ≥0 | (ω₁ []).2 = 0} = 0 := by
    rw [show {ω₁ : List ℕ → ℕ × ℝ≥0 | (ω₁ []).2 = 0} =
        (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ (ω₁ []).2) ⁻¹' {0} from rfl,
      ← Measure.map_apply hmeas_r (measurableSet_singleton 0), map_bbmRootSnd]
    exact measure_singleton 0
  have h0_cond : (cond P_t S_t) {ω₁ : List ℕ → ℕ × ℝ≥0 | (ω₁ []).2 = 0} = 0 := by
    rw [cond_apply hS_t, measure_mono_null Set.inter_subset_right h0, mul_zero]
  have hsupp : Function.support (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ((ω₁ []).2 : ℝ)) =ᵐ[cond P_t S_t]
      Set.univ := by
    rw [ae_eq_set]; refine ⟨by simp, ?_⟩
    convert h0_cond using 2; ext ω₁; simp [Function.mem_support]
  rw [measure_congr hsupp, measure_univ]; exact zero_lt_one

instance instIsFiniteMeasureBbmMarkedCampbell :
    IsFiniteMeasure (bhMarkedCampbell bbmMeasure Prod.fst (bbmPos 1) 1) := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  have h0 : offspringMean bbmOffspringMeasure * (nnrealExpMeasure 1).real {0} < 1 := by
    simp [Measure.real]
  exact isFiniteMeasure_bhMarkedCampbell h0 hasLaw_fst_bbmMeasure
    (isTreeIndependentMarker_bbmPos 1).aemeasurable 1

/-- Conditional lineage distribution for the correlated branching Brownian motion witness
`Papers.arxiv_2309_05998.bbmMeasure` / `Papers.arxiv_2309_05998.bbmPos 1`, invoking
`Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_nnrealExpMeasure_eq`: for `(gaussianReal 0
1)`-a.e.
`s : ℝ`, `(bhMarkedCampbell bbmMeasure Prod.fst (bbmPos 1) 1).condKernel s` assigns exact
measure `ENNReal.ofReal (3 / 2 * Real.exp (-3 / 2))` to the generation-`1` binary cylinder. -/
theorem condKernel_bbm_eq :
    ∀ᵐ s ∂(gaussianReal 0 1),
      (bhMarkedCampbell bbmMeasure Prod.fst (bbmPos 1) 1).condKernel s
          (bhLineageSet 1 Set.univ (fun _ ↦ 2)) =
        ENNReal.ofReal (3 / 2 * Real.exp (-3 / 2)) := by
  have h1 := isProbabilityMeasure_nnrealExpMeasure (r := 1) one_pos
  let ρ := bhMarkedCampbell bbmMeasure Prod.fst (bbmPos 1) 1
  have hmain := condKernel_bhMarkedCampbell_nnrealExpMeasure_eq (r := 1) one_pos 1
    hasLaw_fst_bbmMeasure (isTreeIndependentMarker_bbmPos 1) ρ.condKernel
    (ρ.disintegrate _).symm MeasurableSet.univ (fun _ : Fin 1 ↦ 2)
  have hm : offspringMean bbmOffspringMeasure = 3 / 2 := by
    rw [bbmOffspringMeasure_def, offspringMean_binaryOffspringMeasure (by norm_num) le_rfl
      (by norm_num)]; norm_num
  have hν2 : bbmOffspringMeasure {2} = ENNReal.ofReal (3 / 4) := by
    rw [bbmOffspringMeasure_def, binaryOffspringMeasure_apply]; simp
  have hpref : (∏ i : Fin 1, (((fun _ : Fin 1 ↦ 2) i : ℕ) : ℝ≥0∞) * bbmOffspringMeasure {2}) =
      ENNReal.ofReal (3 / 2) := by
    rw [Fin.prod_univ_one, hν2, show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvol : volume {t : Fin 1 → ℝ |
      StrictMono t ∧ (∀ i : Fin 1, 0 < t i ∧ t i < (1 : ℝ)) ∧
        (fun i : Fin 1 ↦ (t i).toNNReal) ∈ (Set.univ : Set (Fin 1 → ℝ≥0))} = 1 := by
    rw [show {t : Fin 1 → ℝ | StrictMono t ∧ (∀ i : Fin 1, 0 < t i ∧ t i < (1 : ℝ)) ∧
          (fun i : Fin 1 ↦ (t i).toNNReal) ∈ (Set.univ : Set (Fin 1 → ℝ≥0))} =
        Set.univ.pi (fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) from by
        ext t; simp [StrictMono, Fin.forall_fin_one],
      MeasureTheory.volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_fin, pow_one,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  filter_upwards [hmain] with s hs
  simp only [NNReal.coe_one, mul_one, one_pow] at hs
  rw [hs, hm, hpref, hvol, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  simp only [neg_div]
  congr 1; ring

end BranchingBrownianMotion

end Papers.arxiv_2309_05998
