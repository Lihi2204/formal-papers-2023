module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.Convergence

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Self-Similarity and Fixed-Point Characterization of `μ^{rec}_p`

This module formalizes Sections 4.1 and 1.3.1 (Lemma 4.1, Proposition 4.2, empirical block-gluing
identities, and Proposition 1.6) of Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of
random recursive separable permutations* (`arXiv:2306.04278`), built on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».recPermutonW1`,
  `Papers.«arxiv-2306.04278».contractingWith_blockGlueLaw`,
  `Papers.«arxiv-2306.04278».existsUnique_fixedPoint_blockGlueLaw`:
  the `W₁` law of `μ^{rec}_p` and Lemma 4.1 (`(2 / 3)`-contraction and unique fixed point of
  `Φ_p`).
* `Papers.«arxiv-2306.04278».discreteBlockGlue`,
  `Papers.«arxiv-2306.04278».discreteBlockGlueLaw`,
  `Papers.«arxiv-2306.04278».map_recSepPerm_eq_discreteBlockGlueLaw`,
  `Papers.«arxiv-2306.04278».map_recSepPerm_eq_add_discreteBlockGlue`:
  Proposition 4.2 (discrete self-similarity of `σ^{(n),p}` for `n = m + 2`).
* `Papers.«arxiv-2306.04278».empiricalPermuton_directSum`,
  `Papers.«arxiv-2306.04278».empiricalPermuton_skewSum`:
  exact block-gluing identities for empirical permutons of direct sums and skew sums.
* `Papers.«arxiv-2306.04278».recPermutonW1_isFixedPt`,
  `Papers.«arxiv-2306.04278».eq_recPermutonW1_of_isFixedPt`:
  Proposition 1.6 (`μ^{rec}_p =^d Φ_p(μ^{rec}_p)` and distributional characterization).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Contraction and Fixed-Point Uniqueness (Lemma 4.1) -/

/-- The distribution of `recPermuton` under `recProbMeasure p`, packaged in
`TauCeti.WassersteinSpace 1 Permuton.w1Subspace`. -/
def recPermutonW1 (p : unitInterval) : TauCeti.WassersteinSpace 1 Permuton.w1Subspace :=
  let f : ΩSeq → Permuton.w1Subspace := fun ω ↦
    Permuton.homeomorphW1Subspace (recPermuton ω.1 ω.2)
  let law : Measure Permuton.w1Subspace := (recProbMeasure p).map f
  have : IsProbabilityMeasure law :=
    (Measure.isProbabilityMeasure_map_iff
      (Permuton.measurable_homeomorphW1Subspace.comp measurable_recPermuton).aemeasurable).mpr
      inferInstance
  TauCeti.WassersteinSpace.mk law.toProbabilityMeasure
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
      (Classical.arbitrary Permuton.w1Subspace) isCompact_univ.isBounded
      (Eventually.of_forall fun _ ↦ Set.mem_univ _))

/-- Measure-level characterization of `recPermutonW1 p`. -/
theorem toMeasure_recPermutonW1 (p : unitInterval) :
    ((recPermutonW1 p : ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace) =
      (recProbMeasure p).map fun ω ↦ Permuton.homeomorphW1Subspace (recPermuton ω.1 ω.2) := by
  dsimp only [recPermutonW1]
  rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]

/-- Identification of `recPermutonW1 p` with the pushforward of `recMarkovPermutonLimit` under
`recMarkovMeasure p`. -/
theorem toMeasure_recPermutonW1_eq_map_recMarkovPermutonLimit (p : unitInterval) :
    ((recPermutonW1 p : ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace) =
      (recMarkovMeasure p).map fun c ↦
        Permuton.homeomorphW1Subspace (recMarkovPermutonLimit c) := by
  rw [toMeasure_recPermutonW1]
  change ((recProbMeasure p).map (Permuton.homeomorphW1Subspace ∘
      fun ω ↦ recPermuton ω.1 ω.2)) =
    (recMarkovMeasure p).map (Permuton.homeomorphW1Subspace ∘ recMarkovPermutonLimit)
  rw [← Measure.map_map Permuton.measurable_homeomorphW1Subspace measurable_recPermuton,
    ← map_recMarkovPermutonLimit p,
    Measure.map_map Permuton.measurable_homeomorphW1Subspace measurable_recMarkovPermutonLimit]

/-- **Lemma 4.1 (`lem:PhiP_contraction`)**: the block-gluing distributional operator
`Permuton.blockGlueLaw p` is a `(2 / 3)`-contraction in `W₁`. -/
theorem contractingWith_blockGlueLaw (p : unitInterval) :
    ContractingWith (2 / 3 : ℝ≥0) (Permuton.blockGlueLaw p) :=
  Permuton.contractingWith_blockGlueLaw p

/-- **Lemma 4.1 (`lem:PhiP_contraction`)**: `Permuton.blockGlueLaw p` has a unique fixed point in
`TauCeti.WassersteinSpace 1 Permuton.w1Subspace`. -/
theorem existsUnique_fixedPoint_blockGlueLaw (p : unitInterval) :
    ∃! P : TauCeti.WassersteinSpace 1 Permuton.w1Subspace, Permuton.blockGlueLaw p P = P :=
  Permuton.existsUnique_fixedPoint_blockGlueLaw p

/-! ### 2. Discrete Self-Similarity (Proposition 4.2) -/

/-- Discrete block sum of two permutations: `τ ⊕ ρ` for `s = true` and `τ ⊖ ρ` for `s = false`.
-/
def discreteBlockGlue (s : Bool) (τ ρ : PatternPerm) : PatternPerm :=
  if s then τ.directSum ρ else τ.skewSum ρ

/-- Definitional unfolding of `discreteBlockGlue`. -/
theorem discreteBlockGlue_def (s : Bool) (τ ρ : PatternPerm) :
    discreteBlockGlue s τ ρ = if s then τ.directSum ρ else τ.skewSum ρ := by rfl

/-- Direct-sum branch of `discreteBlockGlue`. -/
@[simp]
theorem discreteBlockGlue_true (τ ρ : PatternPerm) :
    discreteBlockGlue true τ ρ = τ.directSum ρ := by rfl

/-- Skew-sum branch of `discreteBlockGlue`. -/
@[simp]
theorem discreteBlockGlue_false (τ ρ : PatternPerm) :
    discreteBlockGlue false τ ρ = τ.skewSum ρ := by rfl

/-- Size of a discrete block sum equals the sum of the component sizes. -/
@[simp]
theorem size_discreteBlockGlue (s : Bool) (τ ρ : PatternPerm) :
    (discreteBlockGlue s τ ρ).size = τ.size + ρ.size := by
  cases s <;> simp

/-- Law of the discrete block-gluing `τ^{(I), p} ⊗_S ρ^{(m + 2 - I), p}` where
`I` is uniform on `{1, ..., m + 1}` and `S ~ Bernoulli(p)` independently of independent Markov
chains `τ, ρ`. -/
def discreteBlockGlueLaw (p : unitInterval) (m : ℕ) : Measure PatternPerm :=
  (((uniformOn (Set.univ : Set (Fin (m + 1)))).prod (bernoulliMeasure true false p)).prod
    ((recMarkovMeasure p).prod (recMarkovMeasure p))).map
    (fun q ↦ discreteBlockGlue q.1.2
      (recSepPerm q.2.1 (q.1.1.val + 1)) (recSepPerm q.2.2 (m + 1 - q.1.1.val)))

/-- Definitional unfolding of `discreteBlockGlueLaw`. -/
theorem discreteBlockGlueLaw_def (p : unitInterval) (m : ℕ) :
    discreteBlockGlueLaw p m =
      (((uniformOn (Set.univ : Set (Fin (m + 1)))).prod (bernoulliMeasure true false p)).prod
        ((recMarkovMeasure p).prod (recMarkovMeasure p))).map
        (fun q ↦ discreteBlockGlue q.1.2
          (recSepPerm q.2.1 (q.1.1.val + 1)) (recSepPerm q.2.2 (m + 1 - q.1.1.val))) := by rfl

private def recSepLaw (p : unitInterval) (k : ℕ) : Measure PatternPerm :=
  (recMarkovMeasure p).map fun c ↦ recSepPermPath c k

private lemma isProbabilityMeasure_recSepLaw (p : unitInterval) (k : ℕ) :
    IsProbabilityMeasure (recSepLaw p k) := by
  have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c k) :=
    (measurable_pi_apply k).comp measurable_recSepPermPath
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma ae_size_recSepLaw (p : unitInterval) (k : ℕ) :
    ∀ᵐ τ ∂(recSepLaw p k), τ.size = k + 1 := by
  have hm : Measurable (fun c : ΩMarkov ↦ recSepPermPath c k) :=
    (measurable_pi_apply k).comp measurable_recSepPermPath
  refine (ae_map_iff hm.aemeasurable
    (MeasurableSet.of_discrete (s := {τ : PatternPerm | τ.size = k + 1}))).mpr ?_
  exact Eventually.of_forall fun c ↦ size_recSepPermPath c k

private def inflateStep (p : unitInterval) (n : ℕ) (M : Measure PatternPerm) :
    Measure PatternPerm :=
  (M.prod ((uniformOn (Set.univ : Set (Fin (n + 1)))).prod
      (bernoulliMeasure true false p))).map
    fun q ↦ if h : q.1.size = n + 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1

private lemma recSepLaw_succ (p : unitInterval) (n : ℕ) :
    recSepLaw p (n + 1) = inflateStep p n (recSepLaw p n) := by
  have hm_pair : Measurable (fun c : ΩMarkov ↦ (recSepPermPath c n, c n)) :=
    ((measurable_pi_apply n).comp measurable_recSepPermPath).prodMk (measurable_pi_apply n)
  dsimp only [recSepLaw, inflateStep]
  rw [← map_recSepPermPath_prod_coord p n, Measure.map_map Measurable.of_discrete hm_pair]
  refine Measure.map_congr (Eventually.of_forall fun c ↦ ?_)
  dsimp only [Function.comp_def]
  rw [dite_eq_left (size_recSepPermPath c n), recSepPermPath_succ]

private lemma lintegral_uniformOn_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(uniformOn (Set.univ : Set α)) = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a := by
  rw [lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [uniformOn_univ, Measure.count_singleton, one_div, mul_comm]

private lemma lintegral_bernoulliMeasure (p : unitInterval) (φ : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, φ b ∂bernoulliMeasure true false p =
      ENNReal.ofReal (p : ℝ) * φ true + ENNReal.ofReal (1 - (p : ℝ)) * φ false := by
  rw [lintegral_fintype, Fintype.sum_bool,
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp),
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  simp_rw [mul_comm (φ _)]

private lemma lintegral_inflateStep (p : unitInterval) (n : ℕ) {M : Measure PatternPerm}
    (hM : ∀ᵐ τ ∂M, τ.size = n + 1) (F : PatternPerm → ℝ≥0∞) :
    ∫⁻ π, F π ∂(inflateStep p n M) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ τ,
        (if hτ : τ.size = n + 1 then
          ∑ r : Fin (n + 1), ∫⁻ s : Bool, F (τ.inflate s (r.cast hτ.symm))
            ∂(bernoulliMeasure true false p)
        else 0) ∂M := by
  have hm_step : Measurable (fun q : PatternPerm × (Fin (n + 1) × Bool) ↦
      F (if h : q.1.size = n + 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1)) :=
    Measurable.of_discrete
  rw [inflateStep, lintegral_map Measurable.of_discrete Measurable.of_discrete,
    lintegral_prod _ hm_step.aemeasurable]
  have hae : (fun τ : PatternPerm ↦ ∫⁻ q : Fin (n + 1) × Bool,
        F (if h : τ.size = n + 1 then τ.inflate q.2 (q.1.cast h.symm) else τ)
        ∂((uniformOn (Set.univ : Set (Fin (n + 1)))).prod (bernoulliMeasure true false p))) =ᵐ[M]
      fun τ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (if hτ : τ.size = n + 1 then
        ∑ r : Fin (n + 1), ∫⁻ s : Bool, F (τ.inflate s (r.cast hτ.symm))
          ∂(bernoulliMeasure true false p) else 0) := by
    filter_upwards [hM] with τ hτ
    rw [lintegral_prod _ (Measurable.of_discrete (f := fun q : Fin (n + 1) × Bool ↦
        F (if h : τ.size = n + 1 then τ.inflate q.2 (q.1.cast h.symm) else τ))).aemeasurable,
      lintegral_uniformOn_univ, Fintype.card_fin]
    simp only [hτ, ↓reduceDIte]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ Measurable.of_discrete]

private lemma inflate_discreteBlockGlue_left (s₀ : Bool) (τ ρ : PatternPerm) (s : Bool)
    {r : ℕ} (hr : r < τ.size) :
    discreteBlockGlue s₀ (τ.inflate s ⟨r, hr⟩) ρ =
      (discreteBlockGlue s₀ τ ρ).inflate s
        ⟨r, by rw [size_discreteBlockGlue]; omega⟩ := by
  cases s₀
  · exact PatternPerm.inflate_skewSum_left τ ρ s hr
  · exact PatternPerm.inflate_directSum_left τ ρ s hr

private lemma inflate_discreteBlockGlue_right (s₀ : Bool) (τ ρ : PatternPerm) (s : Bool)
    (r : Fin ρ.size) :
    discreteBlockGlue s₀ τ (ρ.inflate s r) =
      (discreteBlockGlue s₀ τ ρ).inflate s
        ⟨τ.size + r.val, by rw [size_discreteBlockGlue]; omega⟩ := by
  cases s₀
  · exact PatternPerm.inflate_skewSum_right τ ρ s r
  · exact PatternPerm.inflate_directSum_right τ ρ s r

private lemma measurable_discreteBlockGlue_prod (m : ℕ) :
    Measurable (fun q : (Fin (m + 1) × Bool) × (ΩMarkov × ΩMarkov) ↦
      discreteBlockGlue q.1.2
        (recSepPerm q.2.1 (q.1.1.val + 1)) (recSepPerm q.2.2 (m + 1 - q.1.1.val))) := by
  intro S _
  have hpre : (fun q : (Fin (m + 1) × Bool) × (ΩMarkov × ΩMarkov) ↦
        discreteBlockGlue q.1.2
          (recSepPerm q.2.1 (q.1.1.val + 1)) (recSepPerm q.2.2 (m + 1 - q.1.1.val))) ⁻¹' S =
      ⋃ k : Fin (m + 1), ⋃ s₀ : Bool,
        ({(k, s₀)} : Set (Fin (m + 1) × Bool)) ×ˢ
          ((fun c : ΩMarkov × ΩMarkov ↦ discreteBlockGlue s₀
            (recSepPermPath c.1 k.val) (recSepPermPath c.2 (m - k.val))) ⁻¹' S) := by
    ext ⟨⟨k', s'⟩, ⟨c₁, c₂⟩⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨k', s', ⟨rfl, rfl⟩, ?_⟩
      rwa [← recSepPerm_succ c₁ k'.val, ← recSepPerm_succ c₂ (m - k'.val),
        show (m - k'.val) + 1 = m + 1 - k'.val from by have := k'.isLt; omega]
    · rintro ⟨k, s₀, ⟨rfl, rfl⟩, h⟩
      rw [recSepPerm_succ c₁ k'.val,
        show m + 1 - k'.val = (m - k'.val) + 1 from by have := k'.isLt; omega,
        recSepPerm_succ c₂ (m - k'.val)]
      exact h
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun s₀ ↦ ?_
  refine (measurableSet_singleton _).prod ?_
  have hm_k : Measurable (fun c : ΩMarkov × ΩMarkov ↦ recSepPermPath c.1 k.val) :=
    (measurable_pi_apply k.val).comp (measurable_recSepPermPath.comp measurable_fst)
  have hm_mk : Measurable (fun c : ΩMarkov × ΩMarkov ↦ recSepPermPath c.2 (m - k.val)) :=
    (measurable_pi_apply (m - k.val)).comp (measurable_recSepPermPath.comp measurable_snd)
  exact ((Measurable.of_discrete (f := fun z : PatternPerm × PatternPerm ↦
    discreteBlockGlue s₀ z.1 z.2)).comp (hm_k.prodMk hm_mk)) MeasurableSet.of_discrete

private lemma lintegral_discreteBlockGlueLaw (p : unitInterval) (m : ℕ)
    (G : PatternPerm → ℝ≥0∞) :
    ∫⁻ π', G π' ∂(discreteBlockGlueLaw p m) =
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin (m + 1),
        ∫⁻ s₀ : Bool, ∫⁻ τ, ∫⁻ ρ, G (discreteBlockGlue s₀ τ ρ)
          ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p k.val) ∂(bernoulliMeasure true false p) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (m + 1)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hm_G : Measurable (fun q : (Fin (m + 1) × Bool) × (ΩMarkov × ΩMarkov) ↦
      G (discreteBlockGlue q.1.2 (recSepPerm q.2.1 (q.1.1.val + 1))
        (recSepPerm q.2.2 (m + 1 - q.1.1.val)))) :=
    (Measurable.of_discrete (f := G)).comp (measurable_discreteBlockGlue_prod m)
  rw [discreteBlockGlueLaw_def,
    lintegral_map (Measurable.of_discrete (f := G)) (measurable_discreteBlockGlue_prod m),
    lintegral_prod _ hm_G.aemeasurable]
  have h1 : (fun q₁ : Fin (m + 1) × Bool ↦
        ∫⁻ q₂ : ΩMarkov × ΩMarkov,
          G (discreteBlockGlue q₁.2 (recSepPerm q₂.1 (q₁.1.val + 1))
            (recSepPerm q₂.2 (m + 1 - q₁.1.val)))
          ∂((recMarkovMeasure p).prod (recMarkovMeasure p))) =
      fun q₁ : Fin (m + 1) × Bool ↦
        ∫⁻ τ, ∫⁻ ρ, G (discreteBlockGlue q₁.2 τ ρ)
          ∂(recSepLaw p (m - q₁.1.val)) ∂(recSepLaw p q₁.1.val) := by
    ext ⟨k, s₀⟩
    have hm1 : Measurable (fun c : ΩMarkov ↦ recSepPermPath c k.val) :=
      (measurable_pi_apply k.val).comp measurable_recSepPermPath
    have hm2 : Measurable (fun c : ΩMarkov ↦ recSepPermPath c (m - k.val)) :=
      (measurable_pi_apply (m - k.val)).comp measurable_recSepPermPath
    have hmap_M : ((recMarkovMeasure p).prod (recMarkovMeasure p)).map
        (Prod.map (fun c ↦ recSepPermPath c k.val) (fun c ↦ recSepPermPath c (m - k.val))) =
        (recSepLaw p k.val).prod (recSepLaw p (m - k.val)) := by
      rw [← Measure.map_prod_map _ _ hm1 hm2]; rfl
    have hcongr : (fun q₂ : ΩMarkov × ΩMarkov ↦
          G (discreteBlockGlue s₀ (recSepPerm q₂.1 (k.val + 1))
            (recSepPerm q₂.2 (m + 1 - k.val)))) =
        fun q₂ ↦ G (discreteBlockGlue s₀
          ((Prod.map (fun c ↦ recSepPermPath c k.val)
            (fun c ↦ recSepPermPath c (m - k.val)) q₂).1)
          ((Prod.map (fun c ↦ recSepPermPath c k.val)
            (fun c ↦ recSepPermPath c (m - k.val)) q₂).2)) := by
      ext ⟨c₁, c₂⟩; dsimp only [Prod.map_apply]
      rw [recSepPerm_succ c₁ k.val,
        show m + 1 - k.val = (m - k.val) + 1 from by have := k.isLt; omega,
        recSepPerm_succ c₂ (m - k.val)]
    have hprob2 : IsProbabilityMeasure (recSepLaw p (m - k.val)) :=
      isProbabilityMeasure_recSepLaw p _
    rw [hcongr, ← lintegral_map (Measurable.of_discrete (f := fun z : PatternPerm × PatternPerm ↦
        G (discreteBlockGlue s₀ z.1 z.2))) (hm1.prodMap hm2), hmap_M,
      lintegral_prod _ (Measurable.of_discrete (f := fun z : PatternPerm × PatternPerm ↦
        G (discreteBlockGlue s₀ z.1 z.2))).aemeasurable]
  rw [h1, lintegral_prod _ (Measurable.of_discrete (f := fun q₁ : Fin (m + 1) × Bool ↦
      ∫⁻ τ, ∫⁻ ρ, G (discreteBlockGlue q₁.2 τ ρ)
        ∂(recSepLaw p (m - q₁.1.val)) ∂(recSepLaw p q₁.1.val))).aemeasurable,
    lintegral_uniformOn_univ, Fintype.card_fin]

private lemma recSepLaw_one_eq_discreteBlockGlueLaw_zero (p : unitInterval) :
    recSepLaw p 1 = discreteBlockGlueLaw p 0 := by
  refine Measure.ext_of_singleton fun π ↦ ?_
  let ind : PatternPerm → ℝ≥0∞ := ({π} : Set PatternPerm).indicator (1 : PatternPerm → ℝ≥0∞)
  have h0_eq : recSepLaw p 0 = Measure.dirac PatternPerm.perm1 := by
    refine Measure.ext_of_singleton fun τ ↦ ?_
    rw [recSepLaw, Measure.map_congr (Eventually.of_forall fun c ↦ recSepPermPath_zero c),
      Measure.map_const, measure_univ, one_smul]
  rw [← lintegral_indicator_one (measurableSet_singleton π),
    ← lintegral_indicator_one (measurableSet_singleton π),
    recSepLaw_succ p 0, lintegral_inflateStep p 0 (ae_size_recSepLaw p 0) ind,
    lintegral_discreteBlockGlueLaw p 0 ind, h0_eq, lintegral_dirac,
    dite_eq_left PatternPerm.size_perm1, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, h0_eq, lintegral_dirac]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  cases s
  · rw [discreteBlockGlue_false]
    exact congrArg ind (by decide : PatternPerm.perm1.inflate false (Fin.cast rfl 0) =
      PatternPerm.perm1.skewSum PatternPerm.perm1)
  · rw [discreteBlockGlue_true]
    exact congrArg ind (by decide : PatternPerm.perm1.inflate true (Fin.cast rfl 0) =
      PatternPerm.perm1.directSum PatternPerm.perm1)

private lemma discreteBlockGlueLaw_succ (p : unitInterval) (m : ℕ) :
    discreteBlockGlueLaw p (m + 1) = inflateStep p (m + 1) (discreteBlockGlueLaw p m) := by
  refine Measure.ext_of_singleton fun π ↦ ?_
  let ind : PatternPerm → ℝ≥0∞ := ({π} : Set PatternPerm).indicator (1 : PatternPerm → ℝ≥0∞)
  have hae_D : ∀ᵐ τ₀ ∂(discreteBlockGlueLaw p m), τ₀.size = m + 2 := by
    rw [discreteBlockGlueLaw_def]
    refine (ae_map_iff (measurable_discreteBlockGlue_prod m).aemeasurable
      (MeasurableSet.of_discrete (s := {τ₀ : PatternPerm | τ₀.size = m + 2}))).mpr ?_
    refine Eventually.of_forall fun q ↦ ?_
    rw [size_discreteBlockGlue, size_recSepPerm q.2.1 (Nat.succ_pos _),
      size_recSepPerm q.2.2 (by have := q.1.1.isLt; omega)]
    have := q.1.1.isLt; omega
  have hterm_k : ∀ k : Fin (m + 1),
      (∫⁻ s₀ : Bool, ∫⁻ τ, ∫⁻ ρ,
          (if hτ₀ : (discreteBlockGlue s₀ τ ρ).size = m + 2 then
            ∑ r : Fin (m + 2), ∫⁻ s : Bool,
              ind ((discreteBlockGlue s₀ τ ρ).inflate s (r.cast hτ₀.symm))
              ∂(bernoulliMeasure true false p)
          else 0)
          ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p k.val) ∂(bernoulliMeasure true false p)) =
        ((k.val + 1 : ℕ) : ℝ≥0∞) * (∫⁻ s₀ : Bool, ∫⁻ τ', ∫⁻ ρ, ind (discreteBlockGlue s₀ τ' ρ)
            ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p (k.val + 1))
            ∂(bernoulliMeasure true false p)) +
          ((m - k.val + 1 : ℕ) : ℝ≥0∞) * (∫⁻ s₀ : Bool, ∫⁻ τ, ∫⁻ ρ',
            ind (discreteBlockGlue s₀ τ ρ')
            ∂(recSepLaw p (m - k.val + 1)) ∂(recSepLaw p k.val)
            ∂(bernoulliMeasure true false p)) := fun k ↦ by
    let e : Fin (k.val + 1) ⊕ Fin (m - k.val + 1) ≃ Fin (m + 2) :=
      finSumFinEquiv.trans (finCongr (by have := k.isLt; omega))
    have hprob_k : IsProbabilityMeasure (recSepLaw p k.val) := isProbabilityMeasure_recSepLaw p _
    have hprob_mk : IsProbabilityMeasure (recSepLaw p (m - k.val)) :=
      isProbabilityMeasure_recSepLaw p _
    have hprob_k1 : IsProbabilityMeasure (recSepLaw p (k.val + 1)) :=
      isProbabilityMeasure_recSepLaw p _
    have hs₀_eq : ∀ s₀ : Bool,
        (∫⁻ τ, ∫⁻ ρ,
            (if hτ₀ : (discreteBlockGlue s₀ τ ρ).size = m + 2 then
              ∑ r : Fin (m + 2), ∫⁻ s : Bool,
                ind ((discreteBlockGlue s₀ τ ρ).inflate s (r.cast hτ₀.symm))
                ∂(bernoulliMeasure true false p)
            else 0)
            ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p k.val)) =
          ((k.val + 1 : ℕ) : ℝ≥0∞) * (∫⁻ τ', ∫⁻ ρ, ind (discreteBlockGlue s₀ τ' ρ)
              ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p (k.val + 1))) +
            ((m - k.val + 1 : ℕ) : ℝ≥0∞) * (∫⁻ τ, ∫⁻ ρ', ind (discreteBlockGlue s₀ τ ρ')
              ∂(recSepLaw p (m - k.val + 1)) ∂(recSepLaw p k.val)) := fun s₀ ↦ by
      let A : PatternPerm → PatternPerm → ℝ≥0∞ := fun τ ρ ↦
        if hτ : τ.size = k.val + 1 then ∑ r₁ : Fin (k.val + 1), ∫⁻ s : Bool,
          ind (discreteBlockGlue s₀ (τ.inflate s (r₁.cast hτ.symm)) ρ)
          ∂(bernoulliMeasure true false p)
        else 0
      let B : PatternPerm → PatternPerm → ℝ≥0∞ := fun τ ρ ↦
        if hρ : ρ.size = m - k.val + 1 then ∑ r₂ : Fin (m - k.val + 1), ∫⁻ s : Bool,
          ind (discreteBlockGlue s₀ τ (ρ.inflate s (r₂.cast hρ.symm)))
          ∂(bernoulliMeasure true false p)
        else 0
      have hae_split : ∀ᵐ τ ∂(recSepLaw p k.val), ∀ᵐ ρ ∂(recSepLaw p (m - k.val)),
          (if hτ₀ : (discreteBlockGlue s₀ τ ρ).size = m + 2 then
            ∑ r : Fin (m + 2), ∫⁻ s : Bool,
              ind ((discreteBlockGlue s₀ τ ρ).inflate s (r.cast hτ₀.symm))
              ∂(bernoulliMeasure true false p)
          else 0) = A τ ρ + B τ ρ := by
        filter_upwards [ae_size_recSepLaw p k.val] with τ hτ
        filter_upwards [ae_size_recSepLaw p (m - k.val)] with ρ hρ
        have hτ₀ : (discreteBlockGlue s₀ τ ρ).size = m + 2 := by
          rw [size_discreteBlockGlue, hτ, hρ]; omega
        rw [dite_eq_left hτ₀, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        simp only [A, B, hτ, hρ, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl fun r₁ _ ↦
            lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          have hL := inflate_discreteBlockGlue_left s₀ τ ρ s (by rw [hτ]; exact r₁.isLt)
          have hidx : (⟨r₁.val, by rw [size_discreteBlockGlue, hτ, hρ]; omega⟩ :
              Fin (discreteBlockGlue s₀ τ ρ).size) = (e (Sum.inl r₁)).cast hτ₀.symm := by
            refine Fin.ext ?_; simp [e, finSumFinEquiv_apply_left]
          exact congrArg ind (by
            rw [← hidx, ← hL]
            exact congrArg (fun x ↦ discreteBlockGlue s₀ x ρ) (PatternPerm.inflate_congr rfl s rfl))
        · refine Finset.sum_congr rfl fun r₂ _ ↦
            lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          have hR := inflate_discreteBlockGlue_right s₀ τ ρ s (r₂.cast hρ.symm)
          have hidx : (⟨τ.size + (r₂.cast hρ.symm).val, by rw [size_discreteBlockGlue]; omega⟩ :
              Fin (discreteBlockGlue s₀ τ ρ).size) = (e (Sum.inr r₂)).cast hτ₀.symm := by
            refine Fin.ext ?_; simp [e, finSumFinEquiv_apply_right, hτ]
          exact congrArg ind (by rw [← hidx, ← hR])
      have hcongr_τ : (fun τ : PatternPerm ↦ ∫⁻ ρ,
            (if hτ₀ : (discreteBlockGlue s₀ τ ρ).size = m + 2 then
              ∑ r : Fin (m + 2), ∫⁻ s : Bool,
                ind ((discreteBlockGlue s₀ τ ρ).inflate s (r.cast hτ₀.symm))
                ∂(bernoulliMeasure true false p)
            else 0)
            ∂(recSepLaw p (m - k.val))) =ᵐ[recSepLaw p k.val]
          fun τ ↦ (∫⁻ ρ, A τ ρ ∂(recSepLaw p (m - k.val))) +
            ∫⁻ ρ, B τ ρ ∂(recSepLaw p (m - k.val)) :=
        hae_split.mono fun τ hτ ↦ by
          dsimp only; rw [lintegral_congr_ae hτ, lintegral_add_left Measurable.of_discrete]
      rw [lintegral_congr_ae hcongr_τ, lintegral_add_left Measurable.of_discrete]
      have hswap : ∀ (F : PatternPerm → PatternPerm → ℝ≥0∞) (m₁ m₂ : Measure PatternPerm)
          [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂],
          (∫⁻ τ, ∫⁻ ρ, F τ ρ ∂m₂ ∂m₁) = ∫⁻ ρ, ∫⁻ τ, F τ ρ ∂m₁ ∂m₂ := fun F m₁ m₂ _ _ ↦ by
        rw [← lintegral_prod _ (Measurable.of_discrete (f := fun z : PatternPerm × PatternPerm ↦
            F z.1 z.2)).aemeasurable,
          lintegral_prod_symm _ (Measurable.of_discrete (f := fun z : PatternPerm × PatternPerm ↦
            F z.1 z.2)).aemeasurable]
      have hA_eq : (∫⁻ τ, ∫⁻ ρ, A τ ρ ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p k.val)) =
          ((k.val + 1 : ℕ) : ℝ≥0∞) * ∫⁻ τ', ∫⁻ ρ, ind (discreteBlockGlue s₀ τ' ρ)
            ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p (k.val + 1)) := by
        rw [hswap A, hswap (fun τ' ρ ↦ ind (discreteBlockGlue s₀ τ' ρ)),
          ← lintegral_const_mul _ Measurable.of_discrete]
        refine lintegral_congr_ae (Eventually.of_forall fun ρ ↦ ?_); dsimp only
        rw [recSepLaw_succ p k.val, lintegral_inflateStep p k.val (ae_size_recSepLaw p k.val)
            (fun τ' ↦ ind (discreteBlockGlue s₀ τ' ρ)),
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
            (ENNReal.natCast_ne_top _), one_mul]
      have hB_eq : (∫⁻ τ, ∫⁻ ρ, B τ ρ ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p k.val)) =
          ((m - k.val + 1 : ℕ) : ℝ≥0∞) * ∫⁻ τ, ∫⁻ ρ', ind (discreteBlockGlue s₀ τ ρ')
            ∂(recSepLaw p (m - k.val + 1)) ∂(recSepLaw p k.val) := by
        rw [← lintegral_const_mul _ Measurable.of_discrete]
        refine lintegral_congr_ae (Eventually.of_forall fun τ ↦ ?_); dsimp only
        rw [recSepLaw_succ p (m - k.val),
          lintegral_inflateStep p (m - k.val) (ae_size_recSepLaw p (m - k.val))
            (fun ρ' ↦ ind (discreteBlockGlue s₀ τ ρ')),
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
            (ENNReal.natCast_ne_top _), one_mul]
      rw [hA_eq, hB_eq]
    simp_rw [hs₀_eq, lintegral_add_left Measurable.of_discrete,
      lintegral_const_mul _ Measurable.of_discrete]
  rw [← lintegral_indicator_one (measurableSet_singleton π),
    ← lintegral_indicator_one (measurableSet_singleton π),
    lintegral_discreteBlockGlueLaw p (m + 1) ind, lintegral_inflateStep p (m + 1) hae_D ind,
    lintegral_discreteBlockGlueLaw p m, ← mul_assoc,
    mul_comm ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹]
  simp_rw [hterm_k, Finset.sum_add_distrib]
  let H : ℕ → ℝ≥0∞ := fun j ↦ ∫⁻ s₀ : Bool, ∫⁻ τ, ∫⁻ ρ, ind (discreteBlockGlue s₀ τ ρ)
    ∂(recSepLaw p (m + 1 - j)) ∂(recSepLaw p j) ∂(bernoulliMeasure true false p)
  have hsum1 : (∑ k : Fin (m + 1), ((k.val + 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ s₀ : Bool, ∫⁻ τ', ∫⁻ ρ, ind (discreteBlockGlue s₀ τ' ρ)
          ∂(recSepLaw p (m - k.val)) ∂(recSepLaw p (k.val + 1))
          ∂(bernoulliMeasure true false p)) =
      ∑ j : Fin (m + 2), (j.val : ℝ≥0∞) * H j.val := by
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : m - k.val = m + 1 - (k.val + 1) := by have := k.isLt; omega
    simp only [H, heq]
  have hsum2 : (∑ k : Fin (m + 1), ((m - k.val + 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ s₀ : Bool, ∫⁻ τ, ∫⁻ ρ', ind (discreteBlockGlue s₀ τ ρ')
          ∂(recSepLaw p (m - k.val + 1)) ∂(recSepLaw p k.val)
          ∂(bernoulliMeasure true false p)) =
      ∑ j : Fin (m + 2), ((m + 1 - j.val : ℕ) : ℝ≥0∞) * H j.val := by
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : m - k.val + 1 = m + 1 - k.val := by have := k.isLt; omega
    simp only [H, heq]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  have hcomb : (∑ j : Fin (m + 2), ((j.val : ℝ≥0∞) * H j.val +
      ((m + 1 - j.val : ℕ) : ℝ≥0∞) * H j.val)) =
      ((m + 1 : ℕ) : ℝ≥0∞) * ∑ j : Fin (m + 2), H j.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← Nat.cast_add, show j.val + (m + 1 - j.val) = m + 1 from
      by have := j.isLt; omega]
  rw [hcomb, mul_assoc ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ((m + 2 : ℕ) : ℝ≥0∞)⁻¹,
    mul_left_comm ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ ((m + 1 : ℕ) : ℝ≥0∞) _,
    ← mul_assoc ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ((m + 1 : ℕ) : ℝ≥0∞) _,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (ENNReal.natCast_ne_top _), one_mul]

private lemma recSepLaw_succ_eq_discreteBlockGlueLaw (p : unitInterval) (m : ℕ) :
    recSepLaw p (m + 1) = discreteBlockGlueLaw p m := by
  induction m with
  | zero => exact recSepLaw_one_eq_discreteBlockGlueLaw_zero p
  | succ m ih => rw [recSepLaw_succ, ih, ← discreteBlockGlueLaw_succ]

/-- **Proposition 4.2 (`prop:self_similarity_discrete`)**: for every `m : ℕ` (i.e., `n = m + 2`),
the law of `σ^{(m + 2), p}` equals the discrete block-gluing `discreteBlockGlueLaw p m`. -/
theorem map_recSepPerm_eq_discreteBlockGlueLaw (p : unitInterval) (m : ℕ) :
    (recMarkovMeasure p).map (fun c ↦ recSepPerm c (m + 2)) = discreteBlockGlueLaw p m := by
  have hcongr : (fun c : ΩMarkov ↦ recSepPerm c (m + 2)) =
      fun c ↦ recSepPermPath c (m + 1) := by ext c; exact recSepPerm_succ c (m + 1)
  rw [hcongr]; exact recSepLaw_succ_eq_discreteBlockGlueLaw p m

/-- **Proposition 4.2 (`prop:self_similarity_discrete`)** (explicit convex combination form):
`Law(σ^{(m + 2), p}) = p Law(τ^{(I), p} ⊕ ρ^{(m + 2 - I), p}) +
(1 - p) Law(τ^{(I), p} ⊖ ρ^{(m + 2 - I), p})`. -/
theorem map_recSepPerm_eq_add_discreteBlockGlue (p : unitInterval) (m : ℕ) :
    (recMarkovMeasure p).map (fun c ↦ recSepPerm c (m + 2)) =
      ENNReal.ofReal (p : ℝ) •
          (((uniformOn (Set.univ : Set (Fin (m + 1)))).prod
              ((recMarkovMeasure p).prod (recMarkovMeasure p))).map
            fun q ↦ (recSepPerm q.2.1 (q.1.val + 1)).directSum
              (recSepPerm q.2.2 (m + 1 - q.1.val))) +
        ENNReal.ofReal (1 - (p : ℝ)) •
          (((uniformOn (Set.univ : Set (Fin (m + 1)))).prod
              ((recMarkovMeasure p).prod (recMarkovMeasure p))).map
            fun q ↦ (recSepPerm q.2.1 (q.1.val + 1)).skewSum
              (recSepPerm q.2.2 (m + 1 - q.1.val))) := by
  rw [map_recSepPerm_eq_discreteBlockGlueLaw]
  refine Measure.ext_of_singleton fun π ↦ ?_
  let ind : PatternPerm → ℝ≥0∞ := ({π} : Set PatternPerm).indicator (1 : PatternPerm → ℝ≥0∞)
  have hprob_U : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (m + 1)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hm_b : ∀ b : Bool, Measurable (fun q : Fin (m + 1) × (ΩMarkov × ΩMarkov) ↦
      discreteBlockGlue b (recSepPerm q.2.1 (q.1.val + 1))
        (recSepPerm q.2.2 (m + 1 - q.1.val))) := fun b ↦
    (measurable_discreteBlockGlue_prod m).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hm_ind : Measurable (fun q : (Fin (m + 1) × Bool) × (ΩMarkov × ΩMarkov) ↦
      ind (discreteBlockGlue q.1.2 (recSepPerm q.2.1 (q.1.1.val + 1))
        (recSepPerm q.2.2 (m + 1 - q.1.1.val)))) :=
    (Measurable.of_discrete (f := ind)).comp (measurable_discreteBlockGlue_prod m)
  have hm_ind_b : ∀ b : Bool, Measurable (fun q : Fin (m + 1) × (ΩMarkov × ΩMarkov) ↦
      ind (discreteBlockGlue b (recSepPerm q.2.1 (q.1.val + 1))
        (recSepPerm q.2.2 (m + 1 - q.1.val)))) := fun b ↦
    (Measurable.of_discrete (f := ind)).comp (hm_b b)
  let J : Bool → Fin (m + 1) → ℝ≥0∞ := fun b k ↦ ∫⁻ q₂ : ΩMarkov × ΩMarkov,
    ind (discreteBlockGlue b (recSepPerm q₂.1 (k.val + 1)) (recSepPerm q₂.2 (m + 1 - k.val)))
    ∂((recMarkovMeasure p).prod (recMarkovMeasure p))
  have hdir_eq : (fun q : Fin (m + 1) × (ΩMarkov × ΩMarkov) ↦
        (recSepPerm q.2.1 (q.1.val + 1)).directSum (recSepPerm q.2.2 (m + 1 - q.1.val))) =
      fun q ↦ discreteBlockGlue true (recSepPerm q.2.1 (q.1.val + 1))
        (recSepPerm q.2.2 (m + 1 - q.1.val)) := rfl
  have hskw_eq : (fun q : Fin (m + 1) × (ΩMarkov × ΩMarkov) ↦
        (recSepPerm q.2.1 (q.1.val + 1)).skewSum (recSepPerm q.2.2 (m + 1 - q.1.val))) =
      fun q ↦ discreteBlockGlue false (recSepPerm q.2.1 (q.1.val + 1))
        (recSepPerm q.2.2 (m + 1 - q.1.val)) := rfl
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← lintegral_indicator_one (measurableSet_singleton π),
    ← lintegral_indicator_one (measurableSet_singleton π),
    ← lintegral_indicator_one (measurableSet_singleton π),
    hdir_eq, hskw_eq, discreteBlockGlueLaw_def,
    lintegral_map (Measurable.of_discrete (f := ind)) (measurable_discreteBlockGlue_prod m),
    lintegral_map (Measurable.of_discrete (f := ind)) (hm_b true),
    lintegral_map (Measurable.of_discrete (f := ind)) (hm_b false),
    lintegral_prod _ hm_ind.aemeasurable,
    lintegral_prod _ (Measurable.of_discrete (f := fun q₁ : Fin (m + 1) × Bool ↦
      J q₁.2 q₁.1)).aemeasurable]
  have hinner : (fun k : Fin (m + 1) ↦ ∫⁻ b : Bool, J b k ∂(bernoulliMeasure true false p)) =
      fun k : Fin (m + 1) ↦
        ENNReal.ofReal (p : ℝ) * J true k + ENNReal.ofReal (1 - (p : ℝ)) * J false k := funext
    fun k ↦ lintegral_bernoulliMeasure p _
  rw [hinner, lintegral_add_left Measurable.of_discrete,
    lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
    ← lintegral_prod _ (hm_ind_b true).aemeasurable,
    ← lintegral_prod _ (hm_ind_b false).aemeasurable]

/-! ### 3. Empirical Block Gluing Identities -/

private lemma map_volume_restrict_Icc_affine {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    (volume.restrict (Set.Icc a b)).map (fun t : ℝ ↦ c * t + d) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Set.Icc (c * a + d) (c * b + d)) := by
  have hf : Measurable (fun t : ℝ ↦ c * t + d) := by fun_prop
  ext s hs
  rw [Measure.map_apply hf hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs.preimage hf), Measure.restrict_apply hs]
  have hpre : (fun t : ℝ ↦ c * t + d) ⁻¹' s ∩ Set.Icc a b =
      (fun t : ℝ ↦ c * t + d) ⁻¹' (s ∩ Set.Icc (c * a + d) (c * b + d)) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Icc, and_congr_right_iff]
    intro _
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  rw [hpre, ← Measure.map_apply hf (hs.inter measurableSet_Icc),
    TauCeti.map_volume_mul_add hc.ne' d, smul_apply, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc)]

private lemma map_volume_restrict_prod_affine {c : ℝ} (hc : 0 < c) (d₁ d₂ a₁ b₁ a₂ b₂ : ℝ) :
    (volume.restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)).map
        (fun p : ℝ × ℝ ↦ (c * p.1 + d₁, c * p.2 + d₂)) =
      (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹) •
        volume.restrict (Set.Icc (c * a₁ + d₁) (c * b₁ + d₁) ×ˢ
          Set.Icc (c * a₂ + d₂) (c * b₂ + d₂)) := by
  have hf₁ : Measurable (fun t : ℝ ↦ c * t + d₁) := by fun_prop
  have hf₂ : Measurable (fun t : ℝ ↦ c * t + d₂) := by fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    show (fun p : ℝ × ℝ ↦ (c * p.1 + d₁, c * p.2 + d₂)) =
      Prod.map (fun t ↦ c * t + d₁) (fun t ↦ c * t + d₂) from rfl,
    ← Measure.map_prod_map _ _ hf₁ hf₂,
    map_volume_restrict_Icc_affine hc d₁ a₁ b₁,
    map_volume_restrict_Icc_affine hc d₂ a₂ b₂,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]

private lemma map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

/-- Empirical permuton of a direct sum `π ⊕ τ`: equals `Permuton.blockGlue r true` of the
empirical permutons of `π` and `τ` with split ratio `r = |π| / (|π| + |τ|)`. -/
theorem empiricalPermuton_directSum (π τ : PatternPerm) :
    empiricalPermuton (π.directSum τ).perm =
      Permuton.blockGlue
        (⟨(π.size : ℝ) / ((π.size + τ.size : ℕ) : ℝ),
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right π.size τ.size)
            (Nat.cast_nonneg _)⟩ : unitInterval)
        true (empiricalPermuton π.perm) (empiricalPermuton τ.perm) := by
  refine Permuton.ext ?_
  let r : unitInterval :=
    ⟨(π.size : ℝ) / ((π.size + τ.size : ℕ) : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right π.size τ.size) (Nat.cast_nonneg _)⟩
  have hπ_pos : (0 : ℝ) < π.size := by exact_mod_cast π.size_pos
  have hτ_pos : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
  have hN_pos : (0 : ℝ) < ((π.size + τ.size : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_left π.size_pos τ.size
  have hr_pos : 0 < (r : ℝ) := div_pos hπ_pos hN_pos
  have h1r_eq : 1 - (r : ℝ) = (τ.size : ℝ) / ((π.size + τ.size : ℕ) : ℝ) := by
    dsimp [r]; rw [one_sub_div hN_pos.ne']; push_cast; ring
  have h1r_pos : 0 < 1 - (r : ℝ) := by rw [h1r_eq]; exact div_pos hτ_pos hN_pos
  have hf₁ : Measurable (fun p : ℝ × ℝ ↦ ((r : ℝ) * p.1, (r : ℝ) * p.2)) := by fun_prop
  have hf₂ : Measurable (fun p : ℝ × ℝ ↦
      ((r : ℝ) + (1 - (r : ℝ)) * p.1, (r : ℝ) + (1 - (r : ℝ)) * p.2)) := by fun_prop
  have hleft_end : ∀ k : ℕ, (r : ℝ) * ((k : ℝ) / π.size) = (k : ℝ) / (π.directSum τ).size :=
    fun k ↦ by rw [PatternPerm.size_directSum]; dsimp [r]; field_simp [hπ_pos.ne']
  have hleft_end1 : ∀ k : ℕ,
      (r : ℝ) * (((k : ℝ) + 1) / π.size) = ((k : ℝ) + 1) / (π.directSum τ).size := fun k ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using hleft_end (k + 1)
  have hright_end : ∀ k : ℕ,
      (1 - (r : ℝ)) * ((k : ℝ) / τ.size) + (r : ℝ) =
        ((π.size + k : ℕ) : ℝ) / (π.directSum τ).size := fun k ↦ by
    rw [h1r_eq, PatternPerm.size_directSum]; dsimp [r]; push_cast
    field_simp [hτ_pos.ne', hN_pos.ne']; ring
  have hright_end1 : ∀ k : ℕ,
      (1 - (r : ℝ)) * (((k : ℝ) + 1) / τ.size) + (r : ℝ) =
        (((π.size + k : ℕ) : ℝ) + 1) / (π.directSum τ).size := fun k ↦ by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hright_end (k + 1)
  have hval_castAdd : ∀ i : Fin π.size,
      ((Fin.castAdd τ.size i : Fin (π.directSum τ).size) : ℕ) = i.val := fun _ ↦ rfl
  have hval_natAdd : ∀ j : Fin τ.size,
      ((Fin.natAdd π.size j : Fin (π.directSum τ).size) : ℕ) = π.size + j.val := fun _ ↦ rfl
  rw [toMeasure_empiricalPermuton, Permuton.toMeasure_blockGlue_true,
    toMeasure_empiricalPermuton, toMeasure_empiricalPermuton,
    empiricalPermutonMeasure_def, empiricalPermutonMeasure_def, empiricalPermutonMeasure_def,
    map_finset_sum _ _ hf₁, map_finset_sum _ _ hf₂, Finset.smul_sum, Finset.smul_sum]
  have hLHS_split :
      (∑ x : Fin (π.directSum τ).size,
        ENNReal.ofReal ((π.directSum τ).size : ℝ) •
          volume.restrict (empiricalCell (π.directSum τ).size x ((π.directSum τ).perm x))) =
      (∑ i : Fin π.size, ENNReal.ofReal ((π.directSum τ).size : ℝ) •
          volume.restrict (empiricalCell (π.directSum τ).size (Fin.castAdd τ.size i)
            ((π.directSum τ).perm (Fin.castAdd τ.size i)))) +
        (∑ j : Fin τ.size, ENNReal.ofReal ((π.directSum τ).size : ℝ) •
          volume.restrict (empiricalCell (π.directSum τ).size (Fin.natAdd π.size j)
            ((π.directSum τ).perm (Fin.natAdd π.size j)))) := by
    change (∑ x : Fin (π.size + τ.size), _) = _
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; rfl
  rw [hLHS_split]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_smul _ hf₁.aemeasurable, smul_smul, empiricalCell_def,
      show (fun p : ℝ × ℝ ↦ ((r : ℝ) * p.1, (r : ℝ) * p.2)) =
        fun p : ℝ × ℝ ↦ ((r : ℝ) * p.1 + 0, (r : ℝ) * p.2 + 0) from by ext p <;> simp,
      map_volume_restrict_prod_affine hr_pos 0 0, smul_smul,
      PatternPerm.perm_directSum_castAdd,
      empiricalCell_def (π.directSum τ).size (Fin.castAdd τ.size i)
        (Fin.castAdd τ.size (π.perm i)),
      hval_castAdd, hval_castAdd]
    have hcoeff : ENNReal.ofReal (r : ℝ) * ENNReal.ofReal (π.size : ℝ) *
        (ENNReal.ofReal (r : ℝ)⁻¹ * ENNReal.ofReal (r : ℝ)⁻¹) =
        ENNReal.ofReal ((π.directSum τ).size : ℝ) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le), ← ENNReal.ofReal_mul hr_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hr_pos.le hπ_pos.le)]
      congr 1; dsimp [r]; field_simp [hr_pos.ne', hπ_pos.ne', hN_pos.ne']
    rw [hcoeff]
    simp only [add_zero]
    rw [hleft_end i.val, hleft_end1 i.val, hleft_end (π.perm i).val, hleft_end1 (π.perm i).val]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.map_smul _ hf₂.aemeasurable, smul_smul, empiricalCell_def,
      show (fun p : ℝ × ℝ ↦ ((r : ℝ) + (1 - (r : ℝ)) * p.1,
          (r : ℝ) + (1 - (r : ℝ)) * p.2)) =
        fun p : ℝ × ℝ ↦ ((1 - (r : ℝ)) * p.1 + (r : ℝ),
          (1 - (r : ℝ)) * p.2 + (r : ℝ)) from by ext p <;> simp [add_comm],
      map_volume_restrict_prod_affine h1r_pos (r : ℝ) (r : ℝ), smul_smul,
      PatternPerm.perm_directSum_natAdd,
      empiricalCell_def (π.directSum τ).size (Fin.natAdd π.size j)
        (Fin.natAdd π.size (τ.perm j)),
      hval_natAdd, hval_natAdd]
    have hcoeff : ENNReal.ofReal (1 - (r : ℝ)) * ENNReal.ofReal (τ.size : ℝ) *
        (ENNReal.ofReal (1 - (r : ℝ))⁻¹ * ENNReal.ofReal (1 - (r : ℝ))⁻¹) =
        ENNReal.ofReal ((π.directSum τ).size : ℝ) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h1r_pos.le), ← ENNReal.ofReal_mul h1r_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg h1r_pos.le hτ_pos.le)]
      congr 1; rw [h1r_eq, PatternPerm.size_directSum]
      field_simp [h1r_pos.ne', hτ_pos.ne', hN_pos.ne']
    rw [hcoeff, hright_end j.val, hright_end1 j.val,
      hright_end (τ.perm j).val, hright_end1 (τ.perm j).val]

private lemma reflectSnd_blockGlue_true (r : unitInterval) (μ ν : Permuton) :
    (Permuton.blockGlue r true μ ν).reflectSnd =
      Permuton.blockGlue r false μ.reflectSnd ν.reflectSnd := by
  refine Permuton.ext ?_
  have hm : Measurable (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by fun_prop
  have hf₁ : Measurable (fun p : ℝ × ℝ ↦ ((r : ℝ) * p.1, (r : ℝ) * p.2)) := by fun_prop
  have hf₂ : Measurable (fun p : ℝ × ℝ ↦
      ((r : ℝ) + (1 - (r : ℝ)) * p.1, (r : ℝ) + (1 - (r : ℝ)) * p.2)) := by fun_prop
  have hg₁ : Measurable (fun p : ℝ × ℝ ↦
      ((r : ℝ) * p.1, (1 - (r : ℝ)) + (r : ℝ) * p.2)) := by fun_prop
  have hg₂ : Measurable (fun p : ℝ × ℝ ↦
      ((r : ℝ) + (1 - (r : ℝ)) * p.1, (1 - (r : ℝ)) * p.2)) := by fun_prop
  rw [Permuton.toMeasure_reflectSnd, Permuton.toMeasure_blockGlue_true,
    Permuton.toMeasure_blockGlue_false, Permuton.toMeasure_reflectSnd,
    Permuton.toMeasure_reflectSnd, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm hf₁, Measure.map_map hm hf₂,
    Measure.map_map hg₁ hm, Measure.map_map hg₂ hm,
    show (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) ∘ (fun p : ℝ × ℝ ↦ ((r : ℝ) * p.1, (r : ℝ) * p.2)) =
      (fun p : ℝ × ℝ ↦ ((r : ℝ) * p.1, (1 - (r : ℝ)) + (r : ℝ) * p.2)) ∘
        fun p : ℝ × ℝ ↦ (p.1, 1 - p.2) from by ext p <;> [rfl; (dsimp; ring)],
    show (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) ∘
        (fun p : ℝ × ℝ ↦ ((r : ℝ) + (1 - (r : ℝ)) * p.1, (r : ℝ) + (1 - (r : ℝ)) * p.2)) =
      (fun p : ℝ × ℝ ↦ ((r : ℝ) + (1 - (r : ℝ)) * p.1, (1 - (r : ℝ)) * p.2)) ∘
        fun p : ℝ × ℝ ↦ (p.1, 1 - p.2) from by ext p <;> [rfl; (dsimp; ring)]]

/-- Empirical permuton of a skew sum `π ⊖ τ`: equals `Permuton.blockGlue r false` of the
empirical permutons of `π` and `τ` with split ratio `r = |π| / (|π| + |τ|)`. -/
theorem empiricalPermuton_skewSum (π τ : PatternPerm) :
    empiricalPermuton (π.skewSum τ).perm =
      Permuton.blockGlue
        (⟨(π.size : ℝ) / ((π.size + τ.size : ℕ) : ℝ),
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right π.size τ.size)
            (Nat.cast_nonneg _)⟩ : unitInterval)
        false (empiricalPermuton π.perm) (empiricalPermuton τ.perm) := by
  let r : unitInterval :=
    ⟨(π.size : ℝ) / ((π.size + τ.size : ℕ) : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right π.size τ.size) (Nat.cast_nonneg _)⟩
  have hskew : empiricalPermuton (π.skewSum τ).perm =
      empiricalPermuton (π.complement.directSum τ.complement).complement.perm :=
    congrArg (fun ρ : PatternPerm ↦ empiricalPermuton ρ.perm)
      (PatternPerm.skewSum_eq_complement_directSum π τ)
  have hcomp_emp : ∀ ρ : PatternPerm,
      empiricalPermuton ρ.complement.perm = (empiricalPermuton ρ.perm).reflectSnd := fun ρ ↦ by
    rw [reflectSnd_empiricalPermuton]; rfl
  have hcomp_inv : ∀ ρ : PatternPerm,
      (empiricalPermuton ρ.complement.perm).reflectSnd = empiricalPermuton ρ.perm := fun ρ ↦ by
    rw [← hcomp_emp ρ.complement]
    exact congrArg (fun x : PatternPerm ↦ empiricalPermuton x.perm)
      (PatternPerm.complement_complement ρ)
  have hdir := empiricalPermuton_directSum π.complement τ.complement
  have hr_eq : (⟨(π.complement.size : ℝ) / ((π.complement.size + τ.complement.size : ℕ) : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀
        (by exact_mod_cast Nat.le_add_right π.complement.size τ.complement.size)
        (Nat.cast_nonneg _)⟩ : unitInterval) = r := rfl
  rw [hr_eq] at hdir
  have href := congrArg Permuton.reflectSnd hdir
  rw [← hcomp_emp (π.complement.directSum τ.complement), ← hskew] at href
  rw [href, reflectSnd_blockGlue_true, hcomp_inv π, hcomp_inv τ]

/-! ### 4. Permuton Self-Similarity and Uniqueness (Proposition 1.6) -/

private def kDisc (m : ℕ) (u : unitInterval) : Fin (m + 1) :=
  ⟨min (Nat.floor ((m + 1 : ℝ) * (u : ℝ))) m, by omega⟩

private lemma preimage_kDisc_singleton_lt (m : ℕ) {i : Fin (m + 1)} (hi : i.val < m) :
    kDisc m ⁻¹' {i} =
      Subtype.val ⁻¹' Set.Ico ((i.val : ℝ) / (m + 1 : ℝ)) (((i.val : ℝ) + 1) / (m + 1 : ℝ)) := by
  ext u
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hmu_nonneg : 0 ≤ (m + 1 : ℝ) * (u : ℝ) := mul_nonneg hm_pos.le u.2.1
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Fin.ext_iff, kDisc]
  have hmin_iff : min (Nat.floor ((m + 1 : ℝ) * (u : ℝ))) m = i.val ↔
      Nat.floor ((m + 1 : ℝ) * (u : ℝ)) = i.val := by omega
  rw [hmin_iff, Nat.floor_eq_iff hmu_nonneg, div_le_iff₀ hm_pos, lt_div_iff₀ hm_pos,
    mul_comm (u : ℝ) (m + 1 : ℝ)]

private lemma preimage_kDisc_singleton_last (m : ℕ) {i : Fin (m + 1)} (hi : i.val = m) :
    kDisc m ⁻¹' {i} = Subtype.val ⁻¹' Set.Icc ((m : ℝ) / (m + 1 : ℝ)) 1 := by
  ext u
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hmu_nonneg : 0 ≤ (m + 1 : ℝ) * (u : ℝ) := mul_nonneg hm_pos.le u.2.1
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Icc, Fin.ext_iff, kDisc, hi]
  rw [min_eq_right_iff, Nat.le_floor_iff hmu_nonneg, div_le_iff₀ hm_pos,
    mul_comm (u : ℝ) (m + 1 : ℝ)]
  exact ⟨fun h ↦ ⟨h, u.2.2⟩, fun ⟨h, _⟩ ↦ h⟩

private lemma measurable_kDisc (m : ℕ) : Measurable (kDisc m) := by
  refine measurable_to_countable fun u ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (kDisc m u).isLt) with hlt | heq
  · rw [preimage_kDisc_singleton_lt m hlt]
    exact measurableSet_Ico.preimage continuous_subtype_val.measurable
  · rw [preimage_kDisc_singleton_last m heq]
    exact measurableSet_Icc.preimage continuous_subtype_val.measurable

private lemma map_volume_kDisc (m : ℕ) :
    (volume : Measure unitInterval).map (kDisc m) = uniformOn (Set.univ : Set (Fin (m + 1))) := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hm_cast : ENNReal.ofReal (m + 1 : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hm_pos, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) from by norm_cast,
      ENNReal.ofReal_natCast]
  rw [Measure.map_apply (measurable_kDisc m) (measurableSet_singleton i), uniformOn_univ,
    Measure.count_singleton, Fintype.card_fin, one_div]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
  · rw [preimage_kDisc_singleton_lt m hlt, unitInterval.measurePreserving_coe.measure_preimage
      measurableSet_Ico.nullMeasurableSet, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc
        (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
        ((div_le_one hm_pos).mpr
          (by exact_mod_cast Nat.succ_le_of_lt (hlt.trans (Nat.lt_succ_self m)))))),
      Real.volume_Ico,
      show ((i.val : ℝ) + 1) / (m + 1 : ℝ) - (i.val : ℝ) / (m + 1 : ℝ) = (m + 1 : ℝ)⁻¹ by
        field_simp [hm_pos.ne']; ring, hm_cast]
  · rw [preimage_kDisc_singleton_last m heq, unitInterval.measurePreserving_coe.measure_preimage
      measurableSet_Icc.nullMeasurableSet, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hm_pos.le) le_rfl),
      Real.volume_Icc,
      show (1 : ℝ) - (m : ℝ) / (m + 1 : ℝ) = (m + 1 : ℝ)⁻¹ by field_simp [hm_pos.ne']; ring,
      hm_cast]

private def rDisc (m : ℕ) (u : unitInterval) : unitInterval :=
  ⟨((kDisc m u).val + 1 : ℝ) / ((m + 2 : ℕ) : ℝ), div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr
      (by have := (kDisc m u).isLt; exact_mod_cast show (kDisc m u).val + 1 ≤ m + 2 by omega)⟩

private lemma ae_mem_Ioo_unitInterval :
    ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  unitInterval.measurePreserving_coe.quasiMeasurePreserving.ae
    (unitUniformMeasure_def ▸ ae_mem_Ioo_unitUniformMeasure)

private lemma tendsto_kDisc_val {u : unitInterval} (hu0 : 0 < (u : ℝ)) :
    Tendsto (fun m ↦ (kDisc m u).val) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (u : ℝ))
  refine ⟨max N M, fun m hm ↦ ?_⟩
  have h1 : M ≤ m := (le_max_right N M).trans hm
  have hN_m : (M : ℝ) / (u : ℝ) < m + 1 := hN.trans_le (by
    exact_mod_cast ((le_max_left N M).trans hm).trans (Nat.le_succ m))
  have h2 : M ≤ Nat.floor ((m + 1 : ℝ) * (u : ℝ)) := by
    rw [Nat.le_floor_iff (mul_nonneg (by positivity) hu0.le)]
    exact ((div_lt_iff₀ hu0).mp hN_m).le
  exact le_min h2 h1

private lemma tendsto_sub_kDisc_val {u : unitInterval} (hu1 : (u : ℝ) < 1) :
    Tendsto (fun m ↦ m - (kDisc m u).val) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr hu1
  obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / (1 - (u : ℝ)))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hNm : ((M : ℝ) + 1) / (1 - (u : ℝ)) < m := hN.trans_le (by exact_mod_cast hm)
  have hmul : (M : ℝ) + 1 < (m : ℝ) * (1 - (u : ℝ)) := (div_lt_iff₀ h1u).mp hNm
  have hfloor : ((kDisc m u).val : ℝ) ≤ (m + 1 : ℝ) * (u : ℝ) :=
    (Nat.cast_le.mpr (min_le_left (Nat.floor ((m + 1 : ℝ) * (u : ℝ))) m)).trans
      (Nat.floor_le (mul_nonneg (by positivity) u.2.1))
  have hreal : ((kDisc m u).val + M : ℝ) ≤ m := by linarith
  have hnat : (kDisc m u).val + M ≤ m := by exact_mod_cast hreal
  omega

private lemma tendsto_rDisc {u : unitInterval} (hu1 : (u : ℝ) < 1) :
    Tendsto (fun m ↦ rDisc m u) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr hu1
  obtain ⟨N, hN⟩ := exists_nat_gt ((u : ℝ) / (1 - (u : ℝ)))
  have hev : ∀ᶠ (m : ℕ) in atTop,
      ((m + 1 : ℝ) / (m + 2 : ℝ)) * (u : ℝ) ≤ (rDisc m u : ℝ) ∧
        (rDisc m u : ℝ) ≤ ((m + 1 : ℝ) * (u : ℝ) + 1) / (m + 2 : ℝ) := by
    refine eventually_atTop.mpr ⟨max N 1, fun m hm ↦ ?_⟩
    have hNm : (u : ℝ) / (1 - (u : ℝ)) < m :=
      hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hm)
    have hmu : (m + 1 : ℝ) * (u : ℝ) < m := by have := (div_lt_iff₀ h1u).mp hNm; linarith
    have hfl : Nat.floor ((m + 1 : ℝ) * (u : ℝ)) < m :=
      (Nat.floor_lt (mul_nonneg (by positivity) u.2.1)).mpr hmu
    have hk_eq : (kDisc m u).val = Nat.floor ((m + 1 : ℝ) * (u : ℝ)) := min_eq_left hfl.le
    dsimp [rDisc]
    rw [hk_eq]
    have hlo : (m + 1 : ℝ) * (u : ℝ) < (Nat.floor ((m + 1 : ℝ) * (u : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hhi : (Nat.floor ((m + 1 : ℝ) * (u : ℝ)) : ℝ) ≤ (m + 1 : ℝ) * (u : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) u.2.1)
    push_cast
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    refine ⟨?_, div_le_div_of_nonneg_right (by linarith) hpos.le⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlo.le hpos.le
  have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hratio : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 1) := by
    have hsub : (fun m : ℕ ↦ (m + 1 : ℝ) / (m + 2 : ℝ)) =
        fun m : ℕ ↦ 1 - ((m + 2 : ℝ)⁻¹) := by ext m; field_simp; ring
    rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hlo_t : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) / (m + 2 : ℝ)) * (u : ℝ)) atTop (𝓝 (u : ℝ)) := by
    simpa only [one_mul] using hratio.mul_const (u : ℝ)
  have hhi_t : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) * (u : ℝ) + 1) / (m + 2 : ℝ))
      atTop (𝓝 (u : ℝ)) := by
    have heq : (fun m : ℕ ↦ ((m + 1 : ℝ) * (u : ℝ) + 1) / (m + 2 : ℝ)) =
        fun m : ℕ ↦ ((m + 1 : ℝ) / (m + 2 : ℝ)) * (u : ℝ) + (m + 2 : ℝ)⁻¹ := by ext m; field_simp
    rw [heq]; simpa only [add_zero] using hlo_t.add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma empiricalPermuton_discreteBlockGlue_recSepPerm (m : ℕ) (u : unitInterval)
    (s₀ : Bool) (c₁ c₂ : ΩMarkov) :
    empiricalPermuton (discreteBlockGlue s₀
        (recSepPerm c₁ ((kDisc m u).val + 1)) (recSepPerm c₂ (m + 1 - (kDisc m u).val))).perm =
      Permuton.blockGlue (rDisc m u) s₀
        (empiricalPermuton (recSepPerm c₁ ((kDisc m u).val + 1)).perm)
        (empiricalPermuton (recSepPerm c₂ (m + 1 - (kDisc m u).val)).perm) := by
  let π₁ := recSepPerm c₁ ((kDisc m u).val + 1)
  let π₂ := recSepPerm c₂ (m + 1 - (kDisc m u).val)
  have hsz1 : π₁.size = (kDisc m u).val + 1 := size_recSepPerm c₁ (Nat.succ_pos _)
  have hsz2 : π₂.size = m + 1 - (kDisc m u).val :=
    size_recSepPerm c₂ (by have := (kDisc m u).isLt; omega)
  have hr : (⟨(π₁.size : ℝ) / ((π₁.size + π₂.size : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right π₁.size π₂.size)
          (Nat.cast_nonneg _)⟩ : unitInterval) = rDisc m u := by
    apply Subtype.ext; dsimp [rDisc]
    rw [hsz1, hsz2, show (kDisc m u).val + 1 + (m + 1 - (kDisc m u).val) = m + 2
      from by have := (kDisc m u).isLt; omega]
    push_cast; rfl
  cases s₀
  · rw [discreteBlockGlue_false, empiricalPermuton_skewSum, hr]
  · rw [discreteBlockGlue_true, empiricalPermuton_directSum, hr]

private lemma integral_recPermutonW1_eq_integral_blockGlueLaw (p : unitInterval)
    (f : Permuton.w1Subspace →ᵇ ℝ) :
    ∫ w, f w ∂((recPermutonW1 p : ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace) =
      ∫ w, f w ∂((Permuton.blockGlueLaw p (recPermutonW1 p) :
          ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace) := by
  let L : ΩMarkov → Permuton.w1Subspace := fun c ↦
    Permuton.homeomorphW1Subspace (recMarkovPermutonLimit c)
  have hL_meas : Measurable L :=
    Permuton.measurable_homeomorphW1Subspace.comp measurable_recMarkovPermutonLimit
  let X : ℕ → ΩMarkov → Permuton.w1Subspace := fun m c ↦
    Permuton.homeomorphW1Subspace (empiricalPermuton (recSepPerm c (m + 2)).perm)
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ by
    have hcomp : X m = (fun π : PatternPerm ↦
        Permuton.homeomorphW1Subspace (empiricalPermuton π.perm)) ∘
        fun c ↦ recSepPermPath c (m + 1) := by ext c; dsimp [X]; rw [recSepPerm_succ]
    rw [hcomp]
    exact (Permuton.measurable_homeomorphW1Subspace.comp
      PatternPerm.measurable_empiricalPermuton).comp
      ((measurable_pi_apply (m + 1)).comp measurable_recSepPermPath)
  have hf_cont : Continuous (f : Permuton.w1Subspace → ℝ) := f.continuous
  have hf_meas : Measurable (f : Permuton.w1Subspace → ℝ) := hf_cont.measurable
  have hLHS_lim : Tendsto (fun m ↦ ∫ c, f (X m c) ∂(recMarkovMeasure p)) atTop
      (𝓝 (∫ w, f w ∂((recPermutonW1 p : ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace))) := by
    rw [toMeasure_recPermutonW1_eq_map_recMarkovPermutonLimit p,
      integral_map hL_meas.aemeasurable hf_meas.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ (hf_meas.comp (hX_meas m)).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [ae_tendsto_empiricalPermuton_recSepPermPath p] with c ⟨_, hc⟩
    exact (hf_cont.tendsto _).comp ((Permuton.homeomorphW1Subspace.continuous.tendsto _).comp
      (hc.comp (tendsto_add_atTop_nat 2)))
  let ΩProd := (unitInterval × Bool) × (ΩMarkov × ΩMarkov)
  let μProd : Measure ΩProd :=
    ((volume : Measure unitInterval).prod (bernoulliMeasure true false p)).prod
      ((recMarkovMeasure p).prod (recMarkovMeasure p))
  let Y : ℕ → ΩProd → Permuton.w1Subspace := fun m q ↦
    Permuton.homeomorphW1Subspace
      (Permuton.blockGlue (rDisc m q.1.1) q.1.2
        (empiricalPermuton (recSepPerm q.2.1 ((kDisc m q.1.1).val + 1)).perm)
        (empiricalPermuton (recSepPerm q.2.2 (m + 1 - (kDisc m q.1.1).val)).perm))
  let Ylim : ΩProd → Permuton.w1Subspace := fun q ↦
    Permuton.homeomorphW1Subspace
      (Permuton.blockGlue q.1.1 q.1.2 (recMarkovPermutonLimit q.2.1)
        (recMarkovPermutonLimit q.2.2))
  have hY_meas : ∀ m, Measurable (Y m) := fun m ↦ by
    let F : (Fin (m + 1) × Bool) × (ΩMarkov × ΩMarkov) → Permuton.w1Subspace := fun x ↦
      Permuton.homeomorphW1Subspace (empiricalPermuton (discreteBlockGlue x.1.2
        (recSepPerm x.2.1 (x.1.1.val + 1)) (recSepPerm x.2.2 (m + 1 - x.1.1.val))).perm)
    have hF_meas : Measurable F :=
      (Permuton.measurable_homeomorphW1Subspace.comp PatternPerm.measurable_empiricalPermuton).comp
        (measurable_discreteBlockGlue_prod m)
    have hY_eq : Y m = F ∘ Prod.map (Prod.map (kDisc m) _root_.id) _root_.id := by
      funext q; dsimp only [Y, F, Function.comp_def, Prod.map_apply, id_eq]
      exact congrArg Permuton.homeomorphW1Subspace
        (empiricalPermuton_discreteBlockGlue_recSepPerm m q.1.1 q.1.2 q.2.1 q.2.2).symm
    rw [hY_eq]
    exact hF_meas.comp (((measurable_kDisc m).prodMap measurable_id).prodMap measurable_id)
  have hX_eq_Y : ∀ m, ∫ c, f (X m c) ∂(recMarkovMeasure p) = ∫ q, f (Y m q) ∂μProd := fun m ↦ by
    have hm_n2 : Measurable (fun c : ΩMarkov ↦ recSepPerm c (m + 2)) := by
      have hcongr : (fun c : ΩMarkov ↦ recSepPerm c (m + 2)) =
          fun c ↦ recSepPermPath c (m + 1) := by ext c; exact recSepPerm_succ c (m + 1)
      rw [hcongr]; exact (measurable_pi_apply (m + 1)).comp measurable_recSepPermPath
    have hmap_k : μProd.map (Prod.map (Prod.map (kDisc m) (_root_.id : Bool → Bool))
        (_root_.id : ΩMarkov × ΩMarkov → ΩMarkov × ΩMarkov)) =
        ((uniformOn (Set.univ : Set (Fin (m + 1)))).prod (bernoulliMeasure true false p)).prod
          ((recMarkovMeasure p).prod (recMarkovMeasure p)) := by
      rw [← Measure.map_prod_map _ _ ((measurable_kDisc m).prodMap measurable_id) measurable_id,
        ← Measure.map_prod_map _ _ (measurable_kDisc m) measurable_id,
        Measure.map_id, Measure.map_id, map_volume_kDisc m]
    have hm_left : Measurable (fun π : PatternPerm ↦
        f (Permuton.homeomorphW1Subspace (empiricalPermuton π.perm))) :=
      hf_meas.comp (Permuton.measurable_homeomorphW1Subspace.comp
        PatternPerm.measurable_empiricalPermuton)
    have hL : ∫ c, f (X m c) ∂(recMarkovMeasure p) =
        ∫ π : PatternPerm, f (Permuton.homeomorphW1Subspace (empiricalPermuton π.perm))
          ∂(discreteBlockGlueLaw p m) := by
      rw [← map_recSepPerm_eq_discreteBlockGlueLaw p m,
        integral_map hm_n2.aemeasurable hm_left.aestronglyMeasurable]
    have hR : ∫ π : PatternPerm, f (Permuton.homeomorphW1Subspace (empiricalPermuton π.perm))
          ∂(discreteBlockGlueLaw p m) = ∫ q, f (Y m q) ∂μProd := by
      rw [discreteBlockGlueLaw_def, ← hmap_k,
        Measure.map_map (measurable_discreteBlockGlue_prod m)
          (((measurable_kDisc m).prodMap measurable_id).prodMap measurable_id),
        integral_map ((measurable_discreteBlockGlue_prod m).comp
          (((measurable_kDisc m).prodMap measurable_id).prodMap measurable_id)).aemeasurable
          hm_left.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ⟨⟨u, s₀⟩, c₁, c₂⟩ ↦ ?_)
      dsimp only [Function.comp_def, Prod.map_apply, id_eq, Y]
      rw [empiricalPermuton_discreteBlockGlue_recSepPerm]
    exact hL.trans hR
  have hRHS_lim : Tendsto (fun m ↦ ∫ q, f (Y m q) ∂μProd) atTop
      (𝓝 (∫ q, f (Ylim q) ∂μProd)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ (hf_meas.comp (hY_meas m)).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _) ?_
    have hae_u : ∀ᵐ q ∂μProd, (q.1.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioo_unitInterval)
    have hae_c1 : ∀ᵐ q ∂μProd,
        Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPerm q.2.1 n).perm)
          atTop (𝓝 (recMarkovPermutonLimit q.2.1)) :=
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_tendsto_empiricalPermuton_recSepPermPath p))).mono fun _ ⟨_, h⟩ ↦ h
    have hae_c2 : ∀ᵐ q ∂μProd,
        Tendsto (fun n : ℕ ↦ empiricalPermuton (recSepPerm q.2.2 n).perm)
          atTop (𝓝 (recMarkovPermutonLimit q.2.2)) :=
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (ae_tendsto_empiricalPermuton_recSepPermPath p))).mono fun _ ⟨_, h⟩ ↦ h
    filter_upwards [hae_u, hae_c1, hae_c2] with q ⟨hu0, hu1⟩ hc1 hc2
    have h_p1 : Tendsto (fun m ↦
          empiricalPermuton (recSepPerm q.2.1 ((kDisc m q.1.1).val + 1)).perm)
        atTop (𝓝 (recMarkovPermutonLimit q.2.1)) :=
      hc1.comp ((tendsto_add_atTop_nat 1).comp (tendsto_kDisc_val hu0))
    have h_p2 : Tendsto (fun m ↦
          empiricalPermuton (recSepPerm q.2.2 (m + 1 - (kDisc m q.1.1).val)).perm)
        atTop (𝓝 (recMarkovPermutonLimit q.2.2)) :=
      hc2.comp (tendsto_atTop_mono (fun m ↦ by have := (kDisc m q.1.1).isLt; omega)
        (tendsto_sub_kDisc_val hu1))
    have h_tup : Tendsto (fun m ↦ (rDisc m q.1.1, q.1.2,
          empiricalPermuton (recSepPerm q.2.1 ((kDisc m q.1.1).val + 1)).perm,
          empiricalPermuton (recSepPerm q.2.2 (m + 1 - (kDisc m q.1.1).val)).perm))
        atTop (𝓝 (q.1.1, q.1.2, recMarkovPermutonLimit q.2.1, recMarkovPermutonLimit q.2.2)) :=
      (tendsto_rDisc hu1).prodMk_nhds
        ((tendsto_const_nhds (x := q.1.2)).prodMk_nhds (h_p1.prodMk_nhds h_p2))
    exact (hf_cont.tendsto _).comp
      ((Permuton.homeomorphW1Subspace.continuous.tendsto _).comp
        ((Permuton.continuous_blockGlue.tendsto _).comp h_tup))
  have hYlim_eq : ∫ q, f (Ylim q) ∂μProd =
      ∫ w, f w ∂((Permuton.blockGlueLaw p (recPermutonW1 p) :
          ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace) := by
    let ρ : Measure Permuton.w1Subspace :=
      ((recPermutonW1 p : ProbabilityMeasure Permuton.w1Subspace) : Measure Permuton.w1Subspace)
    have hρ_eq : ρ = (recMarkovMeasure p).map L :=
      toMeasure_recPermutonW1_eq_map_recMarkovPermutonLimit p
    let Ψ : ΩProd → (Permuton.w1Subspace × Permuton.w1Subspace) × (unitInterval × Bool) :=
      fun q ↦ ((L q.2.1, L q.2.2), q.1)
    have hΨ_meas : Measurable Ψ :=
      ((hL_meas.comp (measurable_fst.comp measurable_snd)).prodMk
        (hL_meas.comp (measurable_snd.comp measurable_snd))).prodMk measurable_fst
    have hmap_Ψ : μProd.map Ψ =
        (ρ.prod ρ).prod ((volume : Measure unitInterval).prod (bernoulliMeasure true false p)) := by
      have hΨ_comp : Ψ = Prod.swap ∘
          Prod.map (_root_.id : unitInterval × Bool → unitInterval × Bool) (Prod.map L L) := rfl
      rw [hΨ_comp,
        ← Measure.map_map measurable_swap (measurable_id.prodMap (hL_meas.prodMap hL_meas)),
        ← Measure.map_prod_map _ _ measurable_id (hL_meas.prodMap hL_meas),
        ← Measure.map_prod_map _ _ hL_meas hL_meas, Measure.map_id, ← hρ_eq, Measure.prod_swap]
    let glueW1 : (Permuton.w1Subspace × Permuton.w1Subspace) × (unitInterval × Bool) →
        Permuton.w1Subspace := fun z ↦
      Permuton.homeomorphW1Subspace (Permuton.blockGlue z.2.1 z.2.2
        (Permuton.homeomorphW1Subspace.symm z.1.1)
        (Permuton.homeomorphW1Subspace.symm z.1.2))
    have hglueW1_meas : Measurable glueW1 :=
      Permuton.measurable_homeomorphW1Subspace.comp <|
        Permuton.continuous_blockGlue.measurable.comp <|
          (measurable_fst.comp measurable_snd).prodMk <|
            (measurable_snd.comp measurable_snd).prodMk <|
              (Permuton.homeomorphW1Subspace.symm.continuous.measurable.comp
                (measurable_fst.comp measurable_fst)).prodMk <|
                Permuton.homeomorphW1Subspace.symm.continuous.measurable.comp
                  (measurable_snd.comp measurable_fst)
    have hYlim_comp : Ylim = glueW1 ∘ Ψ := by
      ext q; dsimp only [Ylim, glueW1, Ψ, Function.comp_def, L]
      rw [Permuton.homeomorphW1Subspace.symm_apply_apply,
        Permuton.homeomorphW1Subspace.symm_apply_apply]
    have hYlim_meas : Measurable Ylim := hYlim_comp ▸ hglueW1_meas.comp hΨ_meas
    rw [Permuton.toMeasure_blockGlueLaw, ← hmap_Ψ,
      Measure.map_map hglueW1_meas hΨ_meas, ← hYlim_comp,
      integral_map hYlim_meas.aemeasurable hf_meas.aestronglyMeasurable]
  simp_rw [hX_eq_Y] at hLHS_lim
  rw [← hYlim_eq]
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- **Proposition 1.6 (`prop:self_similarity`, part 1)**: the law `recPermutonW1 p` of `μ^{rec}_p`
is a fixed point of `Permuton.blockGlueLaw p`. -/
theorem recPermutonW1_isFixedPt (p : unitInterval) :
    Permuton.blockGlueLaw p (recPermutonW1 p) = recPermutonW1 p := by
  have hmeas_eq : ((Permuton.blockGlueLaw p (recPermutonW1 p) :
        ProbabilityMeasure Permuton.w1Subspace) : Measure Permuton.w1Subspace) =
      ((recPermutonW1 p : ProbabilityMeasure Permuton.w1Subspace) :
        Measure Permuton.w1Subspace) :=
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
      (integral_recPermutonW1_eq_integral_blockGlueLaw p f).symm
  exact TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective hmeas_eq)

/-- **Proposition 1.6 (`prop:self_similarity`, part 2)**: every fixed point `P` of
`Permuton.blockGlueLaw p` coincides with the law `recPermutonW1 p` of `μ^{rec}_p`. -/
theorem eq_recPermutonW1_of_isFixedPt (p : unitInterval)
    {P : TauCeti.WassersteinSpace 1 Permuton.w1Subspace}
    (hP : Permuton.blockGlueLaw p P = P) :
    P = recPermutonW1 p :=
  (existsUnique_fixedPoint_blockGlueLaw p).unique hP (recPermutonW1_isFixedPt p)

end Papers.arxiv_2306_04278
