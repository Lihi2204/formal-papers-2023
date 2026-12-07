module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08123.RootedHypergraphon
public import Papers.arxiv_2302_08123.SampleVertexExposure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of Minimum Positive `ℓ`-Degree in Random Hypergraphon Samples

Formalizes Lemma 7 (`\label{lm:CodegSample}`) and its Section 5 minimum `ℓ`-degree counterpart
from Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Lemma 7 (`lemma_codeg_sample`, `\label{lm:CodegSample}`)**:
   for `0 ≤ ℓ < k`, every `k`-hypergraphon `W`, and every `ε > 0`, there exists `n₀ : ℕ` such
   that for all `n ≥ n₀`,
   `ℙ_{G ~ 𝔾(n, W)}[|δ_ℓ^+(G) - δ_ℓ^+(W) · (n - ℓ).choose (k - ℓ)| >`
   `ε · (n - ℓ).choose (k - ℓ)] ≤ ε`.
2. **Section 5 counterpart (`lemma_min_codeg_sample`)**:
   under the same hypotheses,
   `ℙ_{G ~ 𝔾(n, W)}[|δ_ℓ(G) - δ_ℓ(W) · (n - ℓ).choose (k - ℓ)| > ε · (n - ℓ).choose (k - ℓ)] ≤ ε`.

## Main declarations

* `Papers.arxiv_2302_08123.lemma_codeg_sample`
* `Papers.arxiv_2302_08123.lemma_min_codeg_sample`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 3 & Section 4 (lines 432–438, 601–641), Lemma 7.
  - Section 5 (lines 645–656): `lemma_min_codeg_sample`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.UniformHypergraph
  UniformHypergraphon
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_08123

section SampleHelpers

/-- `restrictRootCoord hℓk φ` pushes `sampleMeasure k n` forward to `rootCubeMeasure ℓ`. -/
lemma measurePreserving_restrictRootCoord {k n ℓ : ℕ} (hℓk : ℓ ≤ k) (φ : Fin ℓ ↪ Fin n) :
    MeasurePreserving (restrictRootCoord (k := k) (n := n) hℓk φ)
      (sampleMeasure k n) (rootCubeMeasure ℓ) := by
  let emb : BoundedSubIdx (Fin ℓ) ℓ ↪ BoundedSubIdx (Fin n) k :=
    { toFun := fun T ↦ ⟨T.1.map φ, by simp [T.2.1], by
        have h1 : #(T.1.map φ) = #T.1 := Finset.card_map φ
        have h2 := T.2.2
        omega⟩
      inj' := fun T₁ T₂ h ↦ Subtype.ext (Finset.map_injective φ (congrArg Subtype.val h)) }
  have heq : restrictRootCoord (k := k) (n := n) hℓk φ = fun x a ↦ x (emb a) := rfl
  rw [sampleMeasure_def, rootCubeMeasure_def, heq]
  exact measurePreserving_pi_comp_emb unitIntervalMeasure emb.injective

/-- For a family of pairwise vertex-disjoint ordered embeddings `φ : Fin m → (Fin ℓ ↪ Fin n)`,
the induced root coordinate projections `s ↦ restrictRootCoord hℓk (φ s)` are jointly
`MeasurePreserving` onto the `m`-fold product `(Fin m → (BoundedSubIdx (Fin ℓ) ℓ → ℝ))`. -/
lemma measurePreserving_disjoint_restrictRootCoord {k n ℓ m : ℕ} (hℓk : ℓ ≤ k)
    (φ : Fin m → (Fin ℓ ↪ Fin n))
    (hdisj : Pairwise fun s₁ s₂ ↦ Disjoint (Finset.univ.image (φ s₁)) (Finset.univ.image (φ s₂))) :
    MeasurePreserving
      (fun ω : SampleSpace k n ↦ fun s : Fin m ↦ restrictRootCoord hℓk (φ s) ω)
      (sampleMeasure k n)
      (Measure.pi fun _ : Fin m ↦ rootCubeMeasure ℓ) := by
  classical
  let emb (p : Fin m × BoundedSubIdx (Fin ℓ) ℓ) : BoundedSubIdx (Fin n) k :=
    ⟨p.2.1.map (φ p.1), by simp [p.2.2.1], by
      have h1 : #(p.2.1.map (φ p.1)) = #p.2.1 := Finset.card_map (φ p.1)
      have h2 := p.2.2.2
      omega⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨s₁, T₁⟩ ⟨s₂, T₂⟩ hEq
    have hset : T₁.1.map (φ s₁) = T₂.1.map (φ s₂) := congrArg Subtype.val hEq
    by_cases hs : s₁ = s₂
    · subst hs
      exact Prod.ext rfl (Subtype.ext (Finset.map_injective (φ s₁) hset))
    · exfalso
      rcases Finset.card_pos.mp T₁.2.1 with ⟨j₁, hj₁⟩
      have hv1 : φ s₁ j₁ ∈ T₁.1.map (φ s₁) := Finset.mem_map_of_mem _ hj₁
      rw [hset] at hv1
      rcases Finset.mem_map.mp hv1 with ⟨j₂, _, hv2⟩
      exact Finset.disjoint_left.mp (hdisj hs)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
        (hv2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
  have hmp := measurePreserving_pi_comp_emb unitIntervalMeasure hemb_inj
  -- Uncurry `(Fin m × BoundedSubIdx (Fin ℓ) ℓ → ℝ) ≃ (Fin m → BoundedSubIdx (Fin ℓ) ℓ → ℝ)`
  let curryEquiv : (Fin m × BoundedSubIdx (Fin ℓ) ℓ → ℝ) ≃
      (Fin m → BoundedSubIdx (Fin ℓ) ℓ → ℝ) := Equiv.curry _ _ _
  let curryEquivM : (Fin m × BoundedSubIdx (Fin ℓ) ℓ → ℝ) ≃ᵐ
      (Fin m → BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
    { toEquiv := curryEquiv
      measurable_toFun :=
        measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun T ↦ measurable_pi_apply (s, T)
      measurable_invFun :=
        measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hmp_curry_symm : MeasurePreserving curryEquivM.symm
      (Measure.pi fun _ : Fin m ↦ rootCubeMeasure ℓ)
      (Measure.pi fun _ : Fin m × BoundedSubIdx (Fin ℓ) ℓ ↦ unitIntervalMeasure) := by
    refine ⟨curryEquivM.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [Measure.map_apply curryEquivM.symm.measurable (MeasurableSet.univ_pi ‹_›)]
    have hpre : curryEquivM.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin m ↦ Set.univ.pi fun T : BoundedSubIdx (Fin ℓ) ℓ ↦ s (i, T) := by
      ext f
      simp [curryEquivM, curryEquiv]
    rw [hpre, Measure.pi_pi _
      (fun i : Fin m ↦ Set.univ.pi fun T : BoundedSubIdx (Fin ℓ) ℓ ↦ s (i, T))]
    have hprod_i : ∀ i : Fin m,
        rootCubeMeasure ℓ (Set.univ.pi fun T : BoundedSubIdx (Fin ℓ) ℓ ↦ s (i, T)) =
          ∏ T : BoundedSubIdx (Fin ℓ) ℓ, unitIntervalMeasure (s (i, T)) := fun i ↦ by
      rw [rootCubeMeasure_def, Measure.pi_pi]
    simp_rw [hprod_i]
    exact (Fintype.prod_prod_type fun p : Fin m × BoundedSubIdx (Fin ℓ) ℓ ↦
      unitIntervalMeasure (s p)).symm
  have hmp_curry : MeasurePreserving curryEquivM
      (Measure.pi fun _ : Fin m × BoundedSubIdx (Fin ℓ) ℓ ↦ unitIntervalMeasure)
      (Measure.pi fun _ : Fin m ↦ rootCubeMeasure ℓ) := hmp_curry_symm.symm
  exact hmp_curry.comp hmp

/-- Probability that none of `m` pairwise vertex-disjoint `ℓ`-tuples hits a measurable event
`A ⊆ [0,1]^{r([ℓ])}` is `(1 - μ(A))^m`. -/
lemma prob_none_disjoint_hit {k n ℓ m : ℕ} (hℓk : ℓ ≤ k)
    (φ : Fin m → (Fin ℓ ↪ Fin n))
    (hdisj : Pairwise fun s₁ s₂ ↦ Disjoint (Finset.univ.image (φ s₁)) (Finset.univ.image (φ s₂)))
    {A : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ)} (hA : MeasurableSet A) :
    (sampleMeasure k n).real
        {ω : SampleSpace k n | ∀ s : Fin m, restrictRootCoord hℓk (φ s) ω ∉ A} =
      (1 - (rootCubeMeasure ℓ).real A) ^ m := by
  have hmp := measurePreserving_disjoint_restrictRootCoord hℓk φ hdisj
  let μM := Measure.pi fun _ : Fin m ↦ rootCubeMeasure ℓ
  let box : Set (Fin m → (BoundedSubIdx (Fin ℓ) ℓ → ℝ)) := Set.univ.pi fun _ : Fin m ↦ Aᶜ
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ hA.compl
  have hpre :
      (fun ω : SampleSpace k n ↦ fun s : Fin m ↦ restrictRootCoord hℓk (φ s) ω) ⁻¹' box =
      {ω : SampleSpace k n | ∀ s : Fin m, restrictRootCoord hℓk (φ s) ω ∉ A} := by
    ext ω
    simp [box]
  rw [← hpre]
  dsimp only [Measure.real]
  rw [← Measure.map_apply hmp.measurable hbox_meas, hmp.map_eq]
  dsimp only [box]
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle1 : rootCubeMeasure ℓ A ≤ 1 := (measure_mono (Set.subset_univ A)).trans_eq measure_univ
  have hcompl : (rootCubeMeasure ℓ Aᶜ).toReal = 1 - (rootCubeMeasure ℓ A).toReal := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [ENNReal.toReal_pow, hcompl]

/-- Asymptotic decay: for any `c > 0` and `d : ℕ`, `(n : ℝ) ^ d * Real.exp (-c * (n : ℝ)) → 0`
as `n → ∞`. -/
lemma tendsto_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ d * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ ↦ y ^ d * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
    have h3 : Tendsto (fun x : ℝ ↦ (c * x) ^ d * Real.exp (-(c * x))) atTop (𝓝 0) :=
      h2.comp (tendsto_id.const_mul_atTop hc)
    have h4 : (fun x : ℝ ↦ x ^ d * Real.exp (-c * x)) =
        fun x : ℝ ↦ (1 / c ^ d) * ((c * x) ^ d * Real.exp (-(c * x))) := by
      funext x
      rw [mul_pow, neg_mul]
      field_simp [hc.ne']
    rw [h4]
    simpa using h3.const_mul (1 / c ^ d)
  exact h1.comp tendsto_natCast_atTop_atTop

/-- Expected number of edges of `sampleHypergraph W hk n` is `W.homDensity F₀ * (n.choose k)`. -/
lemma integral_card_edges_sampleHypergraph {k ℓ : ℕ} (hℓk : ℓ < k) (W : Hypergraphon k) (n : ℕ) :
    (∫ ω, (#(sampleHypergraph W (by omega) n ω).edges : ℝ) ∂sampleMeasure k n) =
      W.homDensity (unlabel (edgeLabelled k ℓ hℓk.le)) * ((n.choose k : ℕ) : ℝ) := by
  classical
  have hk : 1 ≤ k := by omega
  let F₀ := unlabel (edgeLabelled k ℓ hℓk.le)
  have heq : (fun ω : SampleSpace k n ↦ (#(sampleHypergraph W hk n ω).edges : ℝ)) =
      fun ω ↦ ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0 := by
    funext ω
    symm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      and_iff_right_iff_imp]
    exact fun he ↦ (sampleHypergraph W hk n ω).edge_card e he
  rw [heq]
  have hint : ∀ e ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      Integrable (fun ω : SampleSpace k n ↦
        if e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0) (sampleMeasure k n) := by
    intro e _
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
    have hfun : (fun ω : SampleSpace k n ↦
          if e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0) =
        {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges}.indicator (fun _ ↦ 1) := by
      funext ω; simp [Set.indicator_apply]
    rw [hfun]
    exact (measurable_const.indicator
      (measurableSet_sampleHypergraph W hk n (fun G ↦ e ∈ G.edges))).aestronglyMeasurable
  rw [integral_finsetSum _ hint]
  have heach : ∀ e ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∫ ω : SampleSpace k n,
        (if e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0) ∂sampleMeasure k n) =
      W.homDensity F₀ := by
    intro e he
    have hek : #e = k := (Finset.mem_powersetCard.mp he).2
    have hfun : (fun ω : SampleSpace k n ↦
          if e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0) =
        {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges}.indicator (fun _ ↦ 1) := by
      funext ω; simp [Set.indicator_apply]
    rw [hfun, integral_indicator (measurableSet_sampleHypergraph W hk n (fun G ↦ e ∈ G.edges)),
      setIntegral_const, smul_eq_mul, mul_one]
    let Ge : UniformHypergraph k (Fin n) :=
      { edges := {e}
        edge_card := fun e' he' ↦ (Finset.mem_singleton.mp he') ▸ hek }
    have hprob := prob_edges_subset_sampleHypergraph W hk n Ge
    have hset : {ω : SampleSpace k n | Ge.edges ⊆ (sampleHypergraph W hk n ω).edges} =
        {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} := by
      ext ω; simp [Ge]
    rw [← hset, hprob]
    -- Show `W.homDensity Ge = W.homDensity F₀` by direct isomorphism on `Fin k ≃ e`
    rw [Hypergraphon.homDensity_def, Hypergraphon.homDensity_def]
    let m₀ := (edgeLabelled k ℓ hℓk.le).numUnlabelled
    have hm₀ : m₀ = k - ℓ := rfl
    let eqE : Fin (ℓ + m₀) ≃ e :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans
        (hek.trans (by rw [hm₀, Nat.add_sub_of_le hℓk.le])))).symm
    let eqIdx : BoundedSubIdx (Fin (ℓ + m₀)) (k - 1) ≃ BoundedSubIdx e (k - 1) :=
      { toFun := fun S ↦ ⟨S.1.map eqE.toEmbedding, by simp [S.2.1], by simp [S.2.2]⟩
        invFun := fun S ↦ ⟨S.1.map eqE.symm.toEmbedding, by simp [S.2.1], by simp [S.2.2]⟩
        left_inv := fun S ↦ Subtype.ext (by ext v; simp)
        right_inv := fun S ↦ Subtype.ext (by ext v; simp) }
    let embE : BoundedSubIdx e (k - 1) ↪ BoundedSubIdx (Fin n) (k - 1) :=
      { toFun := fun S ↦ ⟨S.1.map (Function.Embedding.subtype _), by simp [S.2.1], by simp [S.2.2]⟩
        inj' := fun S₁ S₂ h ↦ Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h)) }
    let projE : (BoundedSubIdx (Fin n) (k - 1) → ℝ) →
        (BoundedSubIdx (Fin (ℓ + m₀)) (k - 1) → ℝ) :=
      fun x S ↦ x (embE (eqIdx S))
    have hmpE : MeasurePreserving projE
        (Measure.pi fun _ : BoundedSubIdx (Fin n) (k - 1) ↦ unitIntervalMeasure)
        (Measure.pi fun _ : BoundedSubIdx (Fin (ℓ + m₀)) (k - 1) ↦ unitIntervalMeasure) :=
      measurePreserving_pi_comp_emb unitIntervalMeasure
        (embE.injective.comp eqIdx.injective)
    have hsing_Ge : Ge.edges.attach = {⟨e, Finset.mem_singleton_self e⟩} := by
      ext ⟨a, ha⟩
      simp only [Ge, Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff] at ha ⊢
      exact ha
    have hsing_F₀ : F₀.edges.attach =
        {⟨Finset.univ, by
          dsimp only [F₀]
          rw [unlabel_def, edgeLabelled_edges]
          exact Finset.mem_singleton_self _⟩} := by
      ext ⟨a, ha⟩
      dsimp only [F₀] at ha
      rw [unlabel_def, edgeLabelled_edges, Finset.mem_singleton] at ha
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact ha
    rw [hsing_Ge, hsing_F₀]
    simp_rw [Finset.prod_singleton]
    have hev_eq : ∀ x : BoundedSubIdx (Fin n) (k - 1) → ℝ,
        W.edgeEval e hek x =
        W.edgeEval (Finset.univ : Finset (Fin (ℓ + m₀)))
          ((edgeLabelled k ℓ hℓk.le).graph.edge_card Finset.univ (Finset.mem_singleton_self _))
          (projE x) := by
      intro x
      let φ₁ : Fin k ≃ e :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans hek)).symm
      let φ₂ : Fin k ≃ (Finset.univ : Finset (Fin (ℓ + m₀))) :=
        { toFun := fun i ↦ ⟨eqE.symm (φ₁ i), Finset.mem_univ _⟩
          invFun := fun v ↦ φ₁.symm (eqE v.1)
          left_inv := fun i ↦ by simp
          right_inv := fun v ↦ Subtype.ext (by simp) }
      rw [W.edgeEval_eq_of_equiv e hek φ₁, W.edgeEval_eq_of_equiv _ _ φ₂]
      congr 1
      ext A
      dsimp only [restrictEdge_apply, projE]
      congr 1
      apply Subtype.ext
      ext v
      change v ∈ A.1.map (φ₁.toEmbedding.trans (Function.Embedding.subtype _)) ↔
        v ∈ ((A.1.map (φ₂.toEmbedding.trans (Function.Embedding.subtype _))).map
          eqE.toEmbedding).map (Function.Embedding.subtype _)
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨φ₁ a, ⟨eqE.symm (φ₁ a), ⟨a, ha, rfl⟩, Equiv.apply_symm_apply eqE (φ₁ a)⟩, rfl⟩
      · rintro ⟨x, ⟨y, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, by
          change (φ₁ a).1 = (eqE (eqE.symm (φ₁ a))).1
          rw [Equiv.apply_symm_apply]⟩
    simp_rw [hev_eq]
    rw [← hmpE.map_eq, integral_map hmpE.measurable.aemeasurable
      (hmpE.map_eq.symm ▸ (W.measurable_edgeEval (Finset.univ : Finset (Fin (ℓ + m₀)))
        ((edgeLabelled k ℓ hℓk.le).graph.edge_card Finset.univ
          (Finset.mem_singleton_self _))).aestronglyMeasurable)]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end SampleHelpers

section CodegSampleProofs

/-- **Lemma 7 (`\label{lm:CodegSample}` in Pikhurko, `arXiv:2302.08123`)**: for `0 ≤ ℓ < k`, every
`k`-hypergraphon `W`, and every `ε > 0`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`,
`ℙ_{G ~ 𝔾(n, W)}[|δ_ℓ^+(G) - δ_ℓ^+(W) · (n - ℓ).choose (k - ℓ)| >`
`ε · (n - ℓ).choose (k - ℓ)] ≤ ε`. -/
theorem lemma_codeg_sample {k ℓ : ℕ} (hℓk : ℓ < k) (W : Hypergraphon k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (sampleMeasure k n).real
        {ω : SampleSpace k n |
          ε * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minPosCodegree ℓ (sampleHypergraph W (by omega) n ω) : ℝ) -
              hypergraphonMinPosCodegree k ℓ W * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} ≤ ε := by
  classical
  have hk : 1 ≤ k := by omega
  let F₀ := unlabel (edgeLabelled k ℓ hℓk.le)
  by_cases hpos : rootCubeMeasure ℓ (posDegRootSet k ℓ W) = 0
  · -- When `W` is zero, `δ_ℓ^+(W) = 0` and `𝔾(n, W)` is empty almost surely
    have hminW0 : hypergraphonMinPosCodegree k ℓ W = 0 := by
      rw [hypergraphonMinPosCodegree_def]
      simp [hpos]
    have hWF₀_0 : W.homDensity F₀ = 0 := by
      have hae0 : hypergraphonSubDegree k ℓ W =ᵐ[rootCubeMeasure ℓ] 0 := by
        filter_upwards [ae_iff.mpr (by
          have heq : {x | ¬ (hypergraphonSubDegree k ℓ W x = 0)} = posDegRootSet k ℓ W := by
            ext x; rw [mem_posDegRootSet_iff]; simp only [Set.mem_ofPred_eq]
            exact ⟨fun h ↦ lt_of_le_of_ne (hypergraphonSubDegree_nonneg k ℓ W x) (Ne.symm h),
              fun h ↦ h.ne'⟩
          rw [heq]; exact hpos)] with x hx
        exact hx
      rw [homDensity_unlabel hℓk (edgeLabelled k ℓ hℓk.le) W]
      have h1 : (∫ x, rootedHomDensity (edgeLabelled k ℓ hℓk.le) W x ∂rootCubeMeasure ℓ) =
          ∫ x, hypergraphonSubDegree k ℓ W x ∂rootCubeMeasure ℓ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ rootedHomDensity_edgeLabelled hℓk W x)
      rw [h1, integral_congr_ae hae0]
      simp
    refine ⟨k, fun n _ ↦ ?_⟩
    have hint0 : (∫ ω, (#(sampleHypergraph W hk n ω).edges : ℝ) ∂sampleMeasure k n) = 0 := by
      rw [integral_card_edges_sampleHypergraph hℓk W n, hWF₀_0, zero_mul]
    have hae_empty : ∀ᵐ ω ∂sampleMeasure k n, (sampleHypergraph W hk n ω).edges = ∅ := by
      have hg_meas :
          Measurable (fun ω : SampleSpace k n ↦ (#(sampleHypergraph W hk n ω).edges : ℝ)) := by
        convert measurable_subDegree_sampleHypergraph W hk (∅ : Finset (Fin n)) using 1
        funext ω
        simp
      have hae_card0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ Nat.cast_nonneg _)
        (Integrable.of_bound
          hg_meas.aestronglyMeasurable
          ((n.choose k : ℕ) : ℝ)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 := (sampleHypergraph W hk n ω).card_edges_le
            rw [Fintype.card_fin] at h1
            exact_mod_cast h1))).mp hint0
      change ∀ᵐ ω ∂sampleMeasure k n, (#(sampleHypergraph W hk n ω).edges : ℝ) = 0 at hae_card0
      filter_upwards [hae_card0] with ω hω
      exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hω)
    have hnull : (sampleMeasure k n).real
        {ω : SampleSpace k n |
          ε * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) -
              hypergraphonMinPosCodegree k ℓ W * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} = 0 := by
      rw [hminW0]
      dsimp only [Measure.real]
      have hm0 : sampleMeasure k n
          {ω : SampleSpace k n |
            ε * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
              |(minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) -
                0 * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} = 0 := by
        rw [ae_iff] at hae_empty
        refine measure_mono_null (fun ω hω ↦ ?_) hae_empty
        simp only [Set.mem_ofPred_eq, zero_mul, sub_zero] at hω
        rw [abs_of_nonneg (Nat.cast_nonneg (minPosCodegree ℓ (sampleHypergraph W hk n ω)))] at hω
        intro hemp
        have hG0 : sampleHypergraph W hk n ω = UniformHypergraph.empty k (Fin n) := by
          ext e; simp [hemp]
        rw [hG0, minPosCodegree_empty, Nat.cast_zero] at hω
        have hnonneg : 0 ≤ ε * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by positivity
        linarith
      rw [hm0, ENNReal.toReal_zero]
    linarith
  · -- When `W` is non-zero
    let δ := hypergraphonMinPosCodegree k ℓ W
    have hp₀_pos : 0 < W.homDensity F₀ := by
      have hF₀_eq : W.homDensity F₀ = ∫ x, hypergraphonSubDegree k ℓ W x ∂rootCubeMeasure ℓ := by
        rw [homDensity_unlabel hℓk (edgeLabelled k ℓ hℓk.le) W]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ rootedHomDensity_edgeLabelled hℓk W x)
      rw [hF₀_eq]
      by_contra hle0
      push Not at hle0
      have hint0 : (∫ x, hypergraphonSubDegree k ℓ W x ∂rootCubeMeasure ℓ) = 0 :=
        le_antisymm hle0 (integral_nonneg fun x ↦ hypergraphonSubDegree_nonneg k ℓ W x)
      have hae0 := (integral_eq_zero_iff_of_nonneg
        (fun x ↦ hypergraphonSubDegree_nonneg k ℓ W x)
        (Integrable.of_bound (measurable_hypergraphonSubDegree k ℓ W).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hypergraphonSubDegree_nonneg k ℓ W x)]
            exact hypergraphonSubDegree_le_one k ℓ W x))).mp hint0
      change ∀ᵐ x ∂rootCubeMeasure ℓ, hypergraphonSubDegree k ℓ W x = 0 at hae0
      rw [ae_iff] at hae0
      apply hpos
      have heq : posDegRootSet k ℓ W = {x | ¬ hypergraphonSubDegree k ℓ W x = 0} := by
        ext x
        rw [mem_posDegRootSet_iff]
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.ne', fun h ↦
          lt_of_le_of_ne (hypergraphonSubDegree_nonneg k ℓ W x) (Ne.symm h)⟩
      rw [heq]
      exact hae0
    let p₀ := W.homDensity F₀
    -- Event 1 threshold `N₁`: empty graph probability `≤ ε / 3`
    let c₁ : ℝ := 2 * p₀ ^ 2 / ((k : ℝ) ^ 2)
    have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
    have hlim₁ := tendsto_pow_mul_exp_neg_mul hc₁_pos 0
    rw [Metric.tendsto_atTop] at hlim₁
    obtain ⟨N₁, hN₁⟩ := hlim₁ (ε / 3) (by positivity)
    -- Event 2 threshold `N₂`: lower-tail union bound `≤ ε / 3`
    let c₂ : ℝ := 2 * ε ^ 2 / (((k - ℓ : ℕ) : ℝ) ^ 2)
    have hc₂_pos : 0 < c₂ := by
      dsimp only [c₂]
      have hkl : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
      positivity
    have hlim₂ := tendsto_pow_mul_exp_neg_mul hc₂_pos ℓ
    rw [Metric.tendsto_atTop] at hlim₂
    obtain ⟨N₂, hN₂⟩ := hlim₂ ((ε / 3) / ((2 : ℝ) ^ ℓ)) (by positivity)
    -- Event 3 setup: positive-measure `Z' := {x | η₀ ≤ deg_W(x) ≤ δ + ε / 2}`
    let Z_open : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
      {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < δ + ε / 2}
    have hZ_ne : rootCubeMeasure ℓ Z_open ≠ 0 :=
      ne_of_gt (measure_pos_hypergraphonSubDegree_lt k ℓ W hpos (half_pos hε))
    let Z_step (r : ℕ) : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
      {x | 1 / ((r + 1 : ℕ) : ℝ) ≤ hypergraphonSubDegree k ℓ W x ∧
        hypergraphonSubDegree k ℓ W x ≤ δ + ε / 2}
    have hZ_union : Z_open ⊆ ⋃ r : ℕ, Z_step r := by
      intro x hx
      simp only [Z_open, Z_step, Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / hypergraphonSubDegree k ℓ W x)
      refine ⟨r, ?_, hx.2.le⟩
      have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hr_pos]
      have h1 : 1 < (r : ℝ) * hypergraphonSubDegree k ℓ W x := (div_lt_iff₀ hx.1).mp hr
      push_cast
      nlinarith
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℕ, rootCubeMeasure ℓ (Z_step r) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hZ_ne (measure_mono_null hZ_union (measure_iUnion_null hall))
    let η₀ : ℝ := 1 / ((r₀ + 1 : ℕ) : ℝ)
    have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; positivity
    let Z' := Z_step r₀
    have hZ'_meas : MeasurableSet Z' :=
      ((measurable_hypergraphonSubDegree k ℓ W) measurableSet_Ici).inter
        ((measurable_hypergraphonSubDegree k ℓ W) measurableSet_Iic)
    let μZ : ℝ := (rootCubeMeasure ℓ).real Z'
    have hμZ_pos : 0 < μZ := by
      dsimp only [μZ, Measure.real]; exact ENNReal.toReal_pos hr₀ (measure_ne_top _ _)
    have hμZ_le_one : μZ ≤ 1 := by
      dsimp only [μZ]
      exact measureReal_le_one
    let c₃a : ℝ := 2 * (η₀ / 2) ^ 2 / (((k - ℓ : ℕ) : ℝ) ^ 2)
    let c₃b : ℝ := 2 * (ε / 2) ^ 2 / (((k - ℓ : ℕ) : ℝ) ^ 2)
    have hc₃a_pos : 0 < c₃a := by
      dsimp only [c₃a]
      have hkl : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
      positivity
    have hc₃b_pos : 0 < c₃b := by
      dsimp only [c₃b]
      have hkl : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
      positivity
    have hlim₃a := tendsto_pow_mul_exp_neg_mul hc₃a_pos 1
    have hlim₃b := tendsto_pow_mul_exp_neg_mul hc₃b_pos 1
    rw [Metric.tendsto_atTop] at hlim₃a hlim₃b
    obtain ⟨N₃a, hN₃a⟩ := hlim₃a (ε / 24) (by positivity)
    obtain ⟨N₃b, hN₃b⟩ := hlim₃b (ε / 24) (by positivity)
    have hlim_pow : Tendsto (fun m : ℕ ↦ (1 - μZ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    rw [Metric.tendsto_atTop] at hlim_pow
    obtain ⟨M₀, hM₀⟩ := hlim_pow (ε / 6) (by positivity)
    refine ⟨max (max (max N₁ (N₂ + ℓ)) (max (N₃a + ℓ) (N₃b + ℓ)))
        (max (max (k + 1) (2 * ℓ)) (M₀ * ℓ + ℓ)),
      fun n hn ↦ ?_⟩
    have hn_N₁ : N₁ ≤ n :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hn_N₂ : N₂ ≤ n - ℓ := by
      have h1 : N₂ + ℓ ≤ n :=
        (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      omega
    have hn_N₃a : N₃a ≤ n - ℓ := by
      have h1 : N₃a + ℓ ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      omega
    have hn_N₃b : N₃b ≤ n - ℓ := by
      have h1 : N₃b + ℓ ≤ n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      omega
    have hn_k1 : k + 1 ≤ n :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hn_2l : 2 * ℓ ≤ n :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hn_M₀ : M₀ * ℓ + ℓ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let ch : ℝ := (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)
    have hch_pos : 0 < ch := by dsimp only [ch]; exact_mod_cast Nat.choose_pos (by omega)
    -- Split bad event into `E₁ ∪ E₂ ∪ E₃`
    let E₁ : Set (SampleSpace k n) := {ω | (sampleHypergraph W hk n ω).edges = ∅}
    let E₂ : Set (SampleSpace k n) :=
      {ω | (sampleHypergraph W hk n ω).edges.Nonempty ∧
        (minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) < (δ - ε) * ch}
    let E₃ : Set (SampleSpace k n) :=
      {ω | (δ + ε) * ch < (minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ)}
    have hsub_union :
        {ω : SampleSpace k n |
          ε * ch < |(minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) - δ * ch|} ⊆
        (E₁ ∪ E₂) ∪ E₃ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, E₁, E₂, E₃] at hω ⊢
      by_cases hemp : (sampleHypergraph W hk n ω).edges = ∅
      · exact Or.inl (Or.inl hemp)
      · rw [lt_abs] at hω
        rcases hω with hgt | hlt
        · exact Or.inr (by linarith)
        · exact Or.inl (Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hemp, by linarith⟩)
    -- Bound 1: `(sampleMeasure k n).real E₁ ≤ ε / 3`
    have hE₁ : (sampleMeasure k n).real E₁ ≤ ε / 3 := by
      let g₁ : SampleSpace k n → ℝ := fun ω ↦ (#(sampleHypergraph W hk n ω).edges : ℝ)
      have hg₁_meas : Measurable g₁ := by
        convert measurable_subDegree_sampleHypergraph W hk (∅ : Finset (Fin n)) using 1
        funext ω
        simp [g₁]
      let B₁ : ℝ := (((n - 1).choose (k - 1) : ℕ) : ℝ)
      have hbd₁ : ∀ (i : Fin n) (ω ω' : SampleSpace k n),
          (∀ S : BoundedSubIdx (Fin n) k, S.1.max' (Finset.card_pos.mp S.2.1) ≠ i → ω S = ω' S) →
          |g₁ ω - g₁ ω'| ≤ B₁ := by
        intro i ω ω' hdiff
        let aff : Finset (Finset (Fin n)) :=
          ((Finset.univ \ {i}).powersetCard (k - 1)).image (fun T ↦ insert i T)
        have haff_card : #aff ≤ (n - 1).choose (k - 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
        have hsame : ∀ e : Finset (Fin n), e ∉ aff →
            (e ∈ (sampleHypergraph W hk n ω).edges ↔ e ∈ (sampleHypergraph W hk n ω').edges) := by
          intro e hnot
          by_cases hek : #e = k
          · have hi_not : i ∉ e := by
              intro hie
              apply hnot
              refine Finset.mem_image.mpr ⟨e.erase i, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
                Finset.insert_erase hie⟩
              · intro u hu
                exact Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr (Finset.mem_erase.mp hu).1⟩
              · rw [Finset.card_erase_of_mem hie, hek]
            have hcoord : ∀ S : BoundedSubIdx (Fin n) k, S.1 ⊆ e → ω S = ω' S := fun S hSe ↦
              hdiff S fun hmax ↦
                hi_not (hSe (hmax ▸ Finset.max'_mem S.1 (Finset.card_pos.mp S.2.1)))
            rw [mem_edges_sampleHypergraph_iff W hk n ω e hek,
              mem_edges_sampleHypergraph_iff W hk n ω' e hek,
              hcoord ⟨e, by omega, by omega⟩ le_rfl]
            have hedge_eq :
                W.edgeEval e hek (fun B ↦ ω ⟨B.1, B.2.1, by omega⟩) =
                W.edgeEval e hek (fun B ↦ ω' ⟨B.1, B.2.1, by omega⟩) := by
              rw [Hypergraphon.edgeEval_def, Hypergraphon.edgeEval_def]
              congr 1
              ext S
              dsimp only [restrictEdge_apply]
              exact hcoord _ fun u hu ↦ by
                rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
                exact ((Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans hek)).symm a).2
            rw [hedge_eq]
          · constructor
            · intro h; exact absurd ((sampleHypergraph W hk n ω).edge_card e h) hek
            · intro h; exact absurd ((sampleHypergraph W hk n ω').edge_card e h) hek
        dsimp only [g₁]
        let G₁ := (sampleHypergraph W hk n ω).edges
        let G₂ := (sampleHypergraph W hk n ω').edges
        have hs1 : G₁ \ G₂ ⊆ aff := fun e he ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
          by_contra hnot; exact h2 ((hsame e hnot).mp h1)
        have hs2 : G₂ \ G₁ ⊆ aff := fun e he ↦ by
          obtain ⟨h2, h1⟩ := Finset.mem_sdiff.mp he
          by_contra hnot; exact h1 ((hsame e hnot).mpr h2)
        have hc1 : #G₁ ≤ #G₂ + #aff := by
          calc #G₁ ≤ #(G₂ ∪ (G₁ \ G₂)) :=
                Finset.card_le_card fun e he ↦ by by_cases h : e ∈ G₂ <;> simp [h, he]
            _ ≤ #G₂ + #(G₁ \ G₂) := Finset.card_union_le _ _
            _ ≤ #G₂ + #aff := Nat.add_le_add_left (Finset.card_le_card hs1) _
        have hc2 : #G₂ ≤ #G₁ + #aff := by
          calc #G₂ ≤ #(G₁ ∪ (G₂ \ G₁)) :=
                Finset.card_le_card fun e he ↦ by by_cases h : e ∈ G₁ <;> simp [h, he]
            _ ≤ #G₁ + #(G₂ \ G₁) := Finset.card_union_le _ _
            _ ≤ #G₁ + #aff := Nat.add_le_add_left (Finset.card_le_card hs2) _
        rw [abs_le]
        have haff_r : (#aff : ℝ) ≤ B₁ := by dsimp only [B₁]; exact_mod_cast haff_card
        constructor <;> linarith [show (#G₁ : ℝ) ≤ (#G₂ : ℝ) + (#aff : ℝ) by exact_mod_cast hc1,
          show (#G₂ : ℝ) ≤ (#G₁ : ℝ) + (#aff : ℝ) by exact_mod_cast hc2]
      let t₁ : ℝ := p₀ * ((n.choose k : ℕ) : ℝ)
      have ht₁_nonneg : 0 ≤ t₁ := by dsimp only [t₁]; positivity
      have hint₁ : (∫ y, g₁ y ∂sampleMeasure k n) = t₁ :=
        integral_card_edges_sampleHypergraph hℓk W n
      have hsub₁ : E₁ ⊆ {ω | g₁ ω ≤ (∫ y, g₁ y ∂sampleMeasure k n) - t₁} := fun ω hω ↦ by
        simp only [E₁, g₁, Set.mem_ofPred_eq] at hω ⊢
        rw [hint₁, hω, Finset.card_empty, Nat.cast_zero, sub_self]
      have haz₁ := sample_vertex_exposure_lower g₁ hg₁_meas B₁ hbd₁ ht₁_nonneg
      have hexp₁ : -2 * t₁ ^ 2 / ((n : ℝ) * B₁ ^ 2) = -c₁ * (n : ℝ) := by
        have hcm := Nat.choose_mul (n := n) (k := k) (s := 1) (by omega)
        simp only [Nat.choose_one_right] at hcm
        have hchoose_id : (((n.choose k : ℕ) : ℝ)) * (k : ℝ) = (n : ℝ) * B₁ := by
          dsimp only [B₁]
          exact_mod_cast hcm
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hB₁_pos : (0 : ℝ) < B₁ := by
          dsimp only [B₁]; exact_mod_cast Nat.choose_pos (by omega)
        dsimp only [t₁, c₁]
        rw [show (((n.choose k : ℕ) : ℝ)) = (n : ℝ) * B₁ / (k : ℝ) by
          rw [eq_div_iff hk_pos.ne']; exact hchoose_id]
        field_simp [hn_pos.ne', hk_pos.ne', hB₁_pos.ne']
      have hN₁_b := hN₁ n hn_N₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₁_b
      simp only [pow_zero, one_mul] at hN₁_b
      calc (sampleMeasure k n).real E₁
          ≤ (sampleMeasure k n).real {ω | g₁ ω ≤ (∫ y, g₁ y ∂sampleMeasure k n) - t₁} :=
            measureReal_mono hsub₁ (measure_ne_top _ _)
        _ ≤ Real.exp (-2 * t₁ ^ 2 / ((n : ℝ) * B₁ ^ 2)) := haz₁
        _ = Real.exp (-c₁ * (n : ℝ)) := by rw [hexp₁]
        _ ≤ ε / 3 := hN₁_b.le
    -- Bound 2: `(sampleMeasure k n).real E₂ ≤ ε / 3`
    have hE₂ : (sampleMeasure k n).real E₂ ≤ ε / 3 := by
      by_cases hδε : δ ≤ ε
      · have hemp : E₂ = ∅ := by
          ext ω; simp only [E₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _
          have h1 : (δ - ε) * ch ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hch_pos.le
          have h2 : (0 : ℝ) ≤ (minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) :=
            Nat.cast_nonneg _
          linarith
        rw [hemp, measureReal_empty]; positivity
      · push Not at hδε
        have hsub₂ : E₂ ⊆ ⋃ φ : Fin ℓ ↪ Fin n,
            {ω : SampleSpace k n |
              0 < subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) ∧
              (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤
                (δ - ε) * ch} := by
          intro ω hω
          obtain ⟨hne, hlt⟩ := hω
          let cov := (sampleHypergraph W hk n ω).edges.biUnion (fun e ↦ e.powersetCard ℓ)
          have hcov_ne : cov.Nonempty := by
            rcases hne with ⟨e₀, he₀⟩
            obtain ⟨L₀, hL₀sub, hL₀card⟩ := Finset.exists_subset_card_eq
              (hℓk.le.trans_eq ((sampleHypergraph W hk n ω).edge_card e₀ he₀).symm)
            exact ⟨L₀, Finset.mem_biUnion.mpr
              ⟨e₀, he₀, Finset.mem_powersetCard.mpr ⟨hL₀sub, hL₀card⟩⟩⟩
          obtain ⟨L₀, hL₀_mem, hL₀_deg⟩ := Finset.mem_image.mp
            ((cov.image (subDegree (sampleHypergraph W hk n ω))).min'_mem (hcov_ne.image _))
          rcases Finset.mem_biUnion.mp hL₀_mem with ⟨e₀, he₀, hL₀e₀⟩
          obtain ⟨hL₀sub, hL₀card⟩ := Finset.mem_powersetCard.mp hL₀e₀
          have hL₀_pos : 0 < subDegree (sampleHypergraph W hk n ω) L₀ := by
            rw [subDegree_def]
            exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hL₀sub⟩⟩
          have hmin_eq : minPosCodegree ℓ (sampleHypergraph W hk n ω) =
              subDegree (sampleHypergraph W hk n ω) L₀ := by
            refine le_antisymm (minPosCodegree_le_subDegree hL₀card hL₀_pos) ?_
            rw [le_minPosCodegree_iff hℓk.le hne]
            intro L hL
            by_cases h0 : subDegree (sampleHypergraph W hk n ω) L = 0
            · exact Or.inl h0
            · right
              rw [subDegree_def] at h0
              obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
              have hLe := Finset.mem_filter.mp he
              have hLcov : L ∈ cov :=
                Finset.mem_biUnion.mpr ⟨e, hLe.1, Finset.mem_powersetCard.mpr ⟨hLe.2, hL⟩⟩
              rw [hL₀_deg]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hLcov)
          let eqL₀ : Fin ℓ ≃ L₀ :=
            (Fintype.equivFinOfCardEq ((Fintype.card_coe L₀).trans hL₀card)).symm
          let φ : Fin ℓ ↪ Fin n :=
            { toFun := fun j ↦ (eqL₀ j).1
              inj' := Subtype.val_injective.comp eqL₀.injective }
          have hφ_img : Finset.univ.image φ = L₀ := by
            ext a; simp only [φ, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqL₀ j).2, fun ha ↦ ⟨eqL₀.symm ⟨a, ha⟩, by simp⟩⟩
          refine Set.mem_iUnion.mpr ⟨φ, ?_⟩
          change 0 < subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) ∧
            (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤ (δ - ε) * ch
          rw [hφ_img, ← hmin_eq]
          refine ⟨minPosCodegree_pos_of_edges_nonempty hℓk.le hne, hlt.le⟩
        have heach_φ : ∀ φ : Fin ℓ ↪ Fin n,
            (sampleMeasure k n).real
              {ω : SampleSpace k n |
                0 < subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) ∧
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤
                  (δ - ε) * ch} ≤
              Real.exp (-c₂ * ((n - ℓ : ℕ) : ℝ)) := by
          intro φ
          let L := Finset.univ.image φ
          have hae_W := ae_hypergraphonMinPosCodegree_le k ℓ W
          have hmp_φ := measurePreserving_restrictRootCoord (k := k) (n := n) hℓk.le φ
          have hae_sample : ∀ᵐ ω ∂sampleMeasure k n,
              hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∨
              δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) :=
            hmp_φ.quasiMeasurePreserving.ae hae_W
          let NullCase := {ω : SampleSpace k n |
            hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∧
            0 < subDegree (sampleHypergraph W hk n ω) L}
          have hNull_zero : (sampleMeasure k n).real NullCase = 0 :=
            prob_hypergraphonSubDegree_eq_zero_and_pos_subDegree hℓk W φ
          have hsub_split :
              {ω : SampleSpace k n |
                0 < subDegree (sampleHypergraph W hk n ω) L ∧
                (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch} ⊆
              (NullCase ∪ {ω | ¬ (hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∨
                δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))}) ∪
              {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
                (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch} := by
            intro ω ⟨hposL, hleL⟩
            by_cases h0 : hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0
            · exact Or.inl (Or.inl ⟨h0, hposL⟩)
            · by_cases hδ : δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω)
              · exact Or.inr ⟨hδ, hleL⟩
              · exact Or.inl (Or.inr (not_or.mpr ⟨h0, hδ⟩))
          have hae_null : (sampleMeasure k n).real
              {ω | ¬ (hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∨
                δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))} = 0 := by
            rw [ae_iff] at hae_sample
            dsimp only [Measure.real]
            rw [hae_sample, ENNReal.toReal_zero]
          have hlink := sample_link_subDegree_lower hℓk (by omega) W φ (δ := δ) hε
          dsimp only at hlink
          calc (sampleMeasure k n).real
                {ω : SampleSpace k n |
                  0 < subDegree (sampleHypergraph W hk n ω) L ∧
                  (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch}
              ≤ (sampleMeasure k n).real
                  ((NullCase ∪ {ω |
                    ¬ (hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∨
                    δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))}) ∪
                  {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
                    (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch}) :=
                measureReal_mono hsub_split (measure_ne_top _ _)
            _ ≤ ((sampleMeasure k n).real NullCase + (sampleMeasure k n).real
                  {ω | ¬ (hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∨
                    δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))}) +
                (sampleMeasure k n).real
                  {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
                    (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch} :=
                (measureReal_union_le _ _).trans
                  (add_le_add (measureReal_union_le _ _) le_rfl)
            _ ≤ Real.exp (-c₂ * ((n - ℓ : ℕ) : ℝ)) := by
                rw [hNull_zero, hae_null, zero_add, zero_add]
                convert hlink using 2
                dsimp only [c₂]
                ring
        have hcard_emb :
            (Fintype.card (Fin ℓ ↪ Fin n) : ℝ) ≤ (2 : ℝ) ^ ℓ * (((n - ℓ : ℕ) : ℝ) ^ ℓ) := by
          have hle_pow : Fintype.card (Fin ℓ ↪ Fin n) ≤ n ^ ℓ := by
            calc Fintype.card (Fin ℓ ↪ Fin n) ≤ Fintype.card (Fin ℓ → Fin n) :=
                  Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
              _ = n ^ ℓ := by simp
          have hle_2nl : (n : ℝ) ≤ 2 * ((n - ℓ : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n ≤ 2 * (n - ℓ))
          calc (Fintype.card (Fin ℓ ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast hle_pow
            _ ≤ (2 * ((n - ℓ : ℕ) : ℝ)) ^ ℓ := pow_le_pow_left₀ (by positivity) hle_2nl ℓ
            _ = (2 : ℝ) ^ ℓ * (((n - ℓ : ℕ) : ℝ) ^ ℓ) := by ring
        have hN₂_b := hN₂ (n - ℓ) hn_N₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₂_b
        calc (sampleMeasure k n).real E₂
            ≤ (sampleMeasure k n).real (⋃ φ : Fin ℓ ↪ Fin n,
                {ω : SampleSpace k n |
                  0 < subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) ∧
                  (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤
                    (δ - ε) * ch}) :=
              measureReal_mono hsub₂ (measure_ne_top _ _)
          _ ≤ ∑ φ : Fin ℓ ↪ Fin n, (sampleMeasure k n).real
                {ω : SampleSpace k n |
                  0 < subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) ∧
                  (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤
                    (δ - ε) * ch} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _φ : Fin ℓ ↪ Fin n, Real.exp (-c₂ * ((n - ℓ : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun φ _ ↦ heach_φ φ
          _ = (Fintype.card (Fin ℓ ↪ Fin n) : ℝ) * Real.exp (-c₂ * ((n - ℓ : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ ℓ * (((n - ℓ : ℕ) : ℝ) ^ ℓ)) * Real.exp (-c₂ * ((n - ℓ : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_emb (Real.exp_nonneg _)
          _ = (2 : ℝ) ^ ℓ *
                ((((n - ℓ : ℕ) : ℝ) ^ ℓ) * Real.exp (-c₂ * ((n - ℓ : ℕ) : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ ℓ * ((ε / 3) / ((2 : ℝ) ^ ℓ)) :=
              mul_le_mul_of_nonneg_left hN₂_b.le (by positivity)
          _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
    -- Bound 3: `(sampleMeasure k n).real E₃ ≤ ε / 3`
    have hE₃ : (sampleMeasure k n).real E₃ ≤ ε / 3 := by
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        let φ₀ : Fin 0 ↪ Fin n := Function.Embedding.ofIsEmpty
        have hZ_ne' : Z'.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          simp [Z', μZ, hemp] at hμZ_pos
        rcases hZ_ne' with ⟨x₀, hx₀⟩
        have hsub_u : ∀ x y : BoundedSubIdx (Fin 0) 0 → ℝ, x = y := fun _ _ ↦
          funext fun S ↦ absurd S.2.1 (by have := S.2.2; omega)
        have hsub₃ : E₃ ⊆
            {ω : SampleSpace k n |
              hypergraphonSubDegree k 0 W (restrictRootCoord (Nat.zero_le k) φ₀ ω) ≤ δ + ε / 2 ∧
              (δ + ε / 2 + ε / 2) * (((n - 0).choose (k - 0) : ℕ) : ℝ) ≤
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ₀) : ℝ)} := by
          intro ω hω
          change hypergraphonSubDegree k 0 W (restrictRootCoord (Nat.zero_le k) φ₀ ω) ≤
              δ + ε / 2 ∧ _
          have hrest_eq : restrictRootCoord (Nat.zero_le k) φ₀ ω = x₀ := hsub_u _ _
          rw [hrest_eq]
          refine ⟨hx₀.2, ?_⟩
          have himg0 : Finset.univ.image φ₀ = (∅ : Finset (Fin n)) := by ext a; simp [φ₀]
          rw [himg0, subDegree_empty_set]
          have hne_edges : (sampleHypergraph W hk n ω).edges.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hG0 : sampleHypergraph W hk n ω = UniformHypergraph.empty k (Fin n) := by
              ext e; simp [hemp]
            change (δ + ε) * ch < (minPosCodegree 0 (sampleHypergraph W hk n ω) : ℝ) at hω
            rw [hG0, minPosCodegree_empty, Nat.cast_zero] at hω
            have hnonneg : 0 ≤ (δ + ε) * ch :=
              mul_nonneg (by linarith [hypergraphonMinPosCodegree_nonneg k 0 W]) hch_pos.le
            linarith
          have hmin_le : (minPosCodegree 0 (sampleHypergraph W hk n ω) : ℝ) ≤
              (#(sampleHypergraph W hk n ω).edges : ℝ) := by
            rw [← subDegree_empty_set]
            exact_mod_cast minPosCodegree_le_subDegree (L := ∅) rfl
              (by rw [subDegree_empty_set]; exact Finset.card_pos.mpr hne_edges)
          have hω' : (δ + ε) * ch < (minPosCodegree 0 (sampleHypergraph W hk n ω) : ℝ) := hω
          have heq_sum :
              (δ + ε / 2 + ε / 2) * (((n - 0).choose (k - 0) : ℕ) : ℝ) = (δ + ε) * ch := by
            dsimp only [ch]; ring
          linarith
        have hup :=
          sample_link_subDegree_upper hℓk (by omega) W φ₀ (δ := δ + ε / 2) (half_pos hε)
        dsimp only at hup
        have hN₃b_b := hN₃b (n - 0) hn_N₃b
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₃b_b
        have h1_le : (1 : ℝ) ≤ ((n - 0 : ℕ) : ℝ) ^ 1 := by
          simp only [pow_one]; exact_mod_cast (show 1 ≤ n - 0 by omega)
        calc (sampleMeasure k n).real E₃
            ≤ (sampleMeasure k n).real
                {ω : SampleSpace k n |
                  hypergraphonSubDegree k 0 W (restrictRootCoord (Nat.zero_le k) φ₀ ω) ≤ δ + ε / 2 ∧
                  (δ + ε / 2 + ε / 2) * (((n - 0).choose (k - 0) : ℕ) : ℝ) ≤
                    (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ₀) : ℝ)} :=
              measureReal_mono hsub₃ (measure_ne_top _ _)
          _ ≤ Real.exp (-2 * (ε / 2) ^ 2 * ((n - 0 : ℕ) : ℝ) / (((k - 0 : ℕ) : ℝ) ^ 2)) := hup
          _ = Real.exp (-c₃b * ((n - 0 : ℕ) : ℝ)) := by congr 1; dsimp only [c₃b]; ring
          _ ≤ ((n - 0 : ℕ) : ℝ) ^ 1 * Real.exp (-c₃b * ((n - 0 : ℕ) : ℝ)) :=
              le_mul_of_one_le_left (Real.exp_nonneg _) h1_le
          _ ≤ ε / 24 := hN₃b_b.le
          _ ≤ ε / 3 := by linarith
      · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
        let m : ℕ := n / ℓ
        have hm_ge : M₀ ≤ m := (Nat.le_div_iff_mul_le hℓ_pos).mpr (by omega)
        let φ_s (s : Fin m) : Fin ℓ ↪ Fin n :=
          { toFun := fun j ↦ ⟨s.1 * ℓ + j.1, calc
              s.1 * ℓ + j.1 < s.1 * ℓ + ℓ := Nat.add_lt_add_left j.2 _
              _ = (s.1 + 1) * ℓ := by ring
              _ ≤ (n / ℓ) * ℓ := Nat.mul_le_mul_right ℓ s.2
              _ ≤ n := Nat.div_mul_le_self n ℓ⟩
            inj' := fun j₁ j₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega) }
        have hdisj : Pairwise fun s₁ s₂ ↦
            Disjoint (Finset.univ.image (φ_s s₁)) (Finset.univ.image (φ_s s₂)) := by
          intro s₁ s₂ hne
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          rcases Finset.mem_image.mp ha₁ with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp ha₂ with ⟨j₂, _, hEq⟩
          have hval : s₁.1 * ℓ + j₁.1 = s₂.1 * ℓ + j₂.1 := (congrArg Fin.val hEq).symm
          exact hne (Fin.ext (by
            rcases lt_trichotomy s₁.1 s₂.1 with hlt | heq | hgt
            · have h1 : s₁.1 * ℓ + j₁.1 < s₁.1 * ℓ + ℓ := Nat.add_lt_add_left j₁.2 _
              have h2 : s₁.1 * ℓ + ℓ = (s₁.1 + 1) * ℓ := by ring
              have h3 : (s₁.1 + 1) * ℓ ≤ s₂.1 * ℓ := Nat.mul_le_mul_right ℓ hlt
              have h4 : s₂.1 * ℓ ≤ s₂.1 * ℓ + j₂.1 := Nat.le_add_right _ _
              exact absurd hval (ne_of_lt (lt_of_lt_of_le h1 (h2 ▸ h3.trans h4)))
            · exact heq
            · have h1 : s₂.1 * ℓ + j₂.1 < s₂.1 * ℓ + ℓ := Nat.add_lt_add_left j₂.2 _
              have h2 : s₂.1 * ℓ + ℓ = (s₂.1 + 1) * ℓ := by ring
              have h3 : (s₂.1 + 1) * ℓ ≤ s₁.1 * ℓ := Nat.mul_le_mul_right ℓ hgt
              have h4 : s₁.1 * ℓ ≤ s₁.1 * ℓ + j₁.1 := Nat.le_add_right _ _
              exact absurd hval.symm (ne_of_lt (lt_of_lt_of_le h1 (h2 ▸ h3.trans h4)))))
        let Miss := {ω : SampleSpace k n | ∀ s : Fin m, restrictRootCoord hℓk.le (φ_s s) ω ∉ Z'}
        let HitBad (s : Fin m) :=
          {ω : SampleSpace k n |
            restrictRootCoord hℓk.le (φ_s s) ω ∈ Z' ∧
            ((subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) ≤
                (η₀ / 2) * ch ∨
              (δ + ε) * ch ≤
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ))}
        have hsub₃ : E₃ ⊆ Miss ∪ ⋃ s : Fin m, HitBad s := by
          intro ω hω
          by_cases hmiss : ∀ s : Fin m, restrictRootCoord hℓk.le (φ_s s) ω ∉ Z'
          · exact Or.inl hmiss
          · push Not at hmiss
            rcases hmiss with ⟨s, hs⟩
            refine Or.inr (Set.mem_iUnion.mpr ⟨s, hs, ?_⟩)
            by_contra hnot
            push Not at hnot
            have hdeg_pos :
                0 < subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) := by
              by_contra h0
              have h0' :
                  (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) = 0 := by
                rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero]
              have hpos_rhs : 0 < (η₀ / 2) * ch := by positivity
              linarith [hnot.1]
            have hLs_card : #(Finset.univ.image (φ_s s)) = ℓ := by
              rw [Finset.card_image_of_injective _ (φ_s s).injective,
                Finset.card_univ, Fintype.card_fin]
            have hmin_le : (minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) ≤
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) := by
              exact_mod_cast minPosCodegree_le_subDegree hLs_card hdeg_pos
            have hω' : (δ + ε) * ch < (minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) := hω
            linarith [hnot.2]
        have hMiss_le : (sampleMeasure k n).real Miss ≤ ε / 6 := by
          rw [prob_none_disjoint_hit hℓk.le φ_s hdisj hZ'_meas]
          have hM₀_b := hM₀ m hm_ge
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) m)] at hM₀_b
          exact hM₀_b.le
        have hHit_le : ∀ s : Fin m,
            (sampleMeasure k n).real (HitBad s) ≤
              Real.exp (-c₃a * ((n - ℓ : ℕ) : ℝ)) + Real.exp (-c₃b * ((n - ℓ : ℕ) : ℝ)) := by
          intro s
          have hsub_s : HitBad s ⊆
              {ω : SampleSpace k n |
                η₀ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ∧
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) ≤
                  (η₀ - η₀ / 2) * ch} ∪
              {ω : SampleSpace k n |
                hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ≤ δ + ε / 2 ∧
                (δ + ε / 2 + ε / 2) * ch ≤
                  (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ)} := by
            intro ω ⟨hsZ, hor⟩
            rcases hor with hlow | hhigh
            · refine Or.inl ⟨hsZ.1, ?_⟩
              have heq1 : (η₀ - η₀ / 2) * ch = (η₀ / 2) * ch := by ring
              linarith
            · refine Or.inr ⟨hsZ.2, ?_⟩
              have heq2 : (δ + ε / 2 + ε / 2) * ch = (δ + ε) * ch := by ring
              linarith
          have hlow_b :=
            sample_link_subDegree_lower hℓk (by omega) W (φ_s s) (δ := η₀) (half_pos hη₀_pos)
          have hup_b :=
            sample_link_subDegree_upper hℓk (by omega) W (φ_s s) (δ := δ + ε / 2) (half_pos hε)
          dsimp only at hlow_b hup_b
          calc (sampleMeasure k n).real (HitBad s)
              ≤ (sampleMeasure k n).real
                  ({ω : SampleSpace k n |
                    η₀ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ∧
                    (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) ≤
                      (η₀ - η₀ / 2) * ch} ∪
                  {ω : SampleSpace k n |
                    hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ≤ δ + ε / 2 ∧
                    (δ + ε / 2 + ε / 2) * ch ≤
                      (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ)}) :=
                measureReal_mono hsub_s (measure_ne_top _ _)
            _ ≤ (sampleMeasure k n).real
                  {ω : SampleSpace k n |
                    η₀ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ∧
                    (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) ≤
                      (η₀ - η₀ / 2) * ch} +
                (sampleMeasure k n).real
                  {ω : SampleSpace k n |
                    hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ≤ δ + ε / 2 ∧
                    (δ + ε / 2 + ε / 2) * ch ≤
                      (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ)} :=
                measureReal_union_le _ _
            _ ≤ Real.exp (-c₃a * ((n - ℓ : ℕ) : ℝ)) + Real.exp (-c₃b * ((n - ℓ : ℕ) : ℝ)) := by
                refine add_le_add ?_ ?_
                · convert hlow_b using 2; dsimp only [c₃a]; ring
                · convert hup_b using 2; dsimp only [c₃b]; ring
        have hm_le_2nl : (m : ℝ) ≤ 2 * ((n - ℓ : ℕ) : ℝ) := by
          have hm_le_n : m ≤ n := Nat.div_le_self n ℓ
          exact_mod_cast (show m ≤ 2 * (n - ℓ) by omega)
        have hN₃a_b := hN₃a (n - ℓ) hn_N₃a
        have hN₃b_b := hN₃b (n - ℓ) hn_N₃b
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₃a_b hN₃b_b
        simp only [pow_one] at hN₃a_b hN₃b_b
        have hsum_hit : (sampleMeasure k n).real (⋃ s : Fin m, HitBad s) ≤ ε / 6 := by
          calc (sampleMeasure k n).real (⋃ s : Fin m, HitBad s)
              ≤ ∑ s : Fin m, (sampleMeasure k n).real (HitBad s) :=
                measureReal_iUnion_fintype_le _
            _ ≤ ∑ _s : Fin m,
                  (Real.exp (-c₃a * ((n - ℓ : ℕ) : ℝ)) + Real.exp (-c₃b * ((n - ℓ : ℕ) : ℝ))) :=
                Finset.sum_le_sum fun s _ ↦ hHit_le s
            _ = (m : ℝ) * (Real.exp (-c₃a * ((n - ℓ : ℕ) : ℝ)) +
                  Real.exp (-c₃b * ((n - ℓ : ℕ) : ℝ))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (2 * ((n - ℓ : ℕ) : ℝ)) * (Real.exp (-c₃a * ((n - ℓ : ℕ) : ℝ)) +
                  Real.exp (-c₃b * ((n - ℓ : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hm_le_2nl (by positivity)
            _ = 2 * (((n - ℓ : ℕ) : ℝ) * Real.exp (-c₃a * ((n - ℓ : ℕ) : ℝ)) +
                  ((n - ℓ : ℕ) : ℝ) * Real.exp (-c₃b * ((n - ℓ : ℕ) : ℝ))) := by ring
            _ ≤ 2 * (ε / 24 + ε / 24) := by linarith [hN₃a_b, hN₃b_b]
            _ = ε / 6 := by ring
        calc (sampleMeasure k n).real E₃
            ≤ (sampleMeasure k n).real (Miss ∪ ⋃ s : Fin m, HitBad s) :=
              measureReal_mono hsub₃ (measure_ne_top _ _)
          _ ≤ (sampleMeasure k n).real Miss +
                (sampleMeasure k n).real (⋃ s : Fin m, HitBad s) :=
              measureReal_union_le _ _
          _ ≤ ε / 6 + ε / 6 := add_le_add hMiss_le hsum_hit
          _ = ε / 3 := by ring
    calc (sampleMeasure k n).real
          {ω : SampleSpace k n |
            ε * ch < |(minPosCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) - δ * ch|}
        ≤ (sampleMeasure k n).real ((E₁ ∪ E₂) ∪ E₃) :=
          measureReal_mono hsub_union (measure_ne_top _ _)
      _ ≤ ((sampleMeasure k n).real E₁ + (sampleMeasure k n).real E₂) +
            (sampleMeasure k n).real E₃ :=
          (measureReal_union_le (E₁ ∪ E₂) E₃).trans
            (add_le_add (measureReal_union_le E₁ E₂) le_rfl)
      _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add hE₁ hE₂) hE₃
      _ = ε := by ring

/-- **Section 5 counterpart of Lemma 7**: for `0 ≤ ℓ < k`, every `k`-hypergraphon `W`, and every
`ε > 0`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`,
`ℙ_{G ~ 𝔾(n, W)}[|δ_ℓ(G) - δ_ℓ(W) · (n - ℓ).choose (k - ℓ)| > ε · (n - ℓ).choose (k - ℓ)] ≤ ε`. -/
theorem lemma_min_codeg_sample {k ℓ : ℕ} (hℓk : ℓ < k) (W : Hypergraphon k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (sampleMeasure k n).real
        {ω : SampleSpace k n |
          ε * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minCodegree ℓ (sampleHypergraph W (by omega) n ω) : ℝ) -
              hypergraphonMinCodegree k ℓ W * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} ≤ ε := by
  classical
  have hk : 1 ≤ k := by omega
  let δ := hypergraphonMinCodegree k ℓ W
  let c_low : ℝ := 2 * ε ^ 2 / (((k - ℓ : ℕ) : ℝ) ^ 2)
  have hc_low_pos : 0 < c_low := by
    dsimp only [c_low]
    have hkl : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
    positivity
  have hlim_low := tendsto_pow_mul_exp_neg_mul hc_low_pos ℓ
  rw [Metric.tendsto_atTop] at hlim_low
  obtain ⟨N_low, hN_low⟩ := hlim_low ((ε / 2) / ((2 : ℝ) ^ ℓ)) (by positivity)
  let Y : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
    {x | hypergraphonSubDegree k ℓ W x ≤ δ + ε / 2}
  have hY_meas : MeasurableSet Y :=
    (measurable_hypergraphonSubDegree k ℓ W) measurableSet_Iic
  have hY_pos : 0 < rootCubeMeasure ℓ Y := by
    refine lt_of_lt_of_le (measure_pos_hypergraphonMinCodegree_lt k ℓ W (half_pos hε)) ?_
    exact measure_mono fun _ (hx : hypergraphonSubDegree k ℓ W _ < δ + ε / 2) ↦ hx.le
  let μY : ℝ := (rootCubeMeasure ℓ).real Y
  have hμY_pos : 0 < μY := by
    dsimp only [μY, Measure.real]; exact ENNReal.toReal_pos hY_pos.ne' (measure_ne_top _ _)
  have hμY_le_one : μY ≤ 1 := by
    dsimp only [μY]
    exact measureReal_le_one
  let c_up : ℝ := 2 * (ε / 2) ^ 2 / (((k - ℓ : ℕ) : ℝ) ^ 2)
  have hc_up_pos : 0 < c_up := by
    dsimp only [c_up]
    have hkl : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
    positivity
  have hlim_up := tendsto_pow_mul_exp_neg_mul hc_up_pos 1
  rw [Metric.tendsto_atTop] at hlim_up
  obtain ⟨N_up, hN_up⟩ := hlim_up (ε / 8) (by positivity)
  have hlim_pow : Tendsto (fun m : ℕ ↦ (1 - μY) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  rw [Metric.tendsto_atTop] at hlim_pow
  obtain ⟨M₀, hM₀⟩ := hlim_pow (ε / 4) (by positivity)
  refine ⟨max (max (N_low + ℓ) (N_up + ℓ)) (max (max (k + 1) (2 * ℓ)) (M₀ * ℓ + ℓ)),
    fun n hn ↦ ?_⟩
  have hn_low : N_low ≤ n - ℓ := by
    have h1 : N_low + ℓ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    omega
  have hn_up : N_up ≤ n - ℓ := by
    have h1 : N_up + ℓ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    omega
  have hn_k1 : k + 1 ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_2l : 2 * ℓ ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_M₀ : M₀ * ℓ + ℓ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let ch : ℝ := (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)
  have hch_pos : 0 < ch := by dsimp only [ch]; exact_mod_cast Nat.choose_pos (by omega)
  let E_low : Set (SampleSpace k n) :=
    {ω | (minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) < (δ - ε) * ch}
  let E_up : Set (SampleSpace k n) :=
    {ω | (δ + ε) * ch < (minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ)}
  have hsub_union :
      {ω : SampleSpace k n |
        ε * ch < |(minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) - δ * ch|} ⊆
      E_low ∪ E_up := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E_low, E_up] at hω ⊢
    rw [lt_abs] at hω
    rcases hω with hgt | hlt
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  -- Lower bound: `(sampleMeasure k n).real E_low ≤ ε / 2`
  have hE_low : (sampleMeasure k n).real E_low ≤ ε / 2 := by
    by_cases hδε : δ ≤ ε
    · have hemp : E_low = ∅ := by
        ext ω; simp only [E_low, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have h1 : (δ - ε) * ch ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hch_pos.le
        have h2 : (0 : ℝ) ≤ (minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) := Nat.cast_nonneg _
        linarith
      rw [hemp, measureReal_empty]; positivity
    · push Not at hδε
      have hsub_low : E_low ⊆ ⋃ φ : Fin ℓ ↪ Fin n,
          {ω : SampleSpace k n |
            (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤ (δ - ε) * ch} := by
        intro ω hω
        change (minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) < (δ - ε) * ch at hω
        rw [minCodegree_def] at hω
        have hsubs_ne : ((Finset.univ : Finset (Fin n)).powersetCard ℓ).Nonempty :=
          Finset.powersetCard_nonempty.mpr (by simp; omega)
        simp only [hsubs_ne, ↓reduceDIte] at hω
        obtain ⟨L₀, hL₀_mem, hL₀_deg⟩ := Finset.mem_image.mp
          ((((Finset.univ : Finset (Fin n)).powersetCard ℓ).image
            (subDegree (sampleHypergraph W hk n ω))).min'_mem (hsubs_ne.image _))
        have hL₀_card : #L₀ = ℓ := (Finset.mem_powersetCard.mp hL₀_mem).2
        let eqL₀ : Fin ℓ ≃ L₀ :=
          (Fintype.equivFinOfCardEq ((Fintype.card_coe L₀).trans hL₀_card)).symm
        let φ : Fin ℓ ↪ Fin n :=
          { toFun := fun j ↦ (eqL₀ j).1
            inj' := Subtype.val_injective.comp eqL₀.injective }
        have hφ_img : Finset.univ.image φ = L₀ := by
          ext a; simp only [φ, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqL₀ j).2, fun ha ↦ ⟨eqL₀.symm ⟨a, ha⟩, by simp⟩⟩
        refine Set.mem_iUnion.mpr ⟨φ, ?_⟩
        change (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤ (δ - ε) * ch
        rw [hφ_img, hL₀_deg]
        exact hω.le
      have heach_φ : ∀ φ : Fin ℓ ↪ Fin n,
          (sampleMeasure k n).real
            {ω : SampleSpace k n |
              (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤ (δ - ε) * ch} ≤
            Real.exp (-c_low * ((n - ℓ : ℕ) : ℝ)) := by
        intro φ
        let L := Finset.univ.image φ
        have hae_W := ae_hypergraphonMinCodegree_le k ℓ W
        have hmp_φ := measurePreserving_restrictRootCoord (k := k) (n := n) hℓk.le φ
        have hae_sample : ∀ᵐ ω ∂sampleMeasure k n,
            δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) :=
          hmp_φ.quasiMeasurePreserving.ae hae_W
        have hsub_s :
            {ω : SampleSpace k n | (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch} ⊆
            {ω | ¬ (δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))} ∪
            {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
              (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch} := by
          intro ω hle
          by_cases hδ : δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω)
          · exact Or.inr ⟨hδ, hle⟩
          · exact Or.inl hδ
        have hae_null : (sampleMeasure k n).real
            {ω | ¬ (δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))} = 0 := by
          rw [ae_iff] at hae_sample
          dsimp only [Measure.real]
          rw [hae_sample, ENNReal.toReal_zero]
        have hlink := sample_link_subDegree_lower hℓk (by omega) W φ (δ := δ) hε
        dsimp only at hlink
        calc (sampleMeasure k n).real
              {ω : SampleSpace k n | (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch}
            ≤ (sampleMeasure k n).real
                ({ω | ¬ (δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))} ∪
                {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
                  (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch}) :=
              measureReal_mono hsub_s (measure_ne_top _ _)
          _ ≤ (sampleMeasure k n).real
                {ω | ¬ (δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω))} +
              (sampleMeasure k n).real
                {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
                  (subDegree (sampleHypergraph W hk n ω) L : ℝ) ≤ (δ - ε) * ch} :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-c_low * ((n - ℓ : ℕ) : ℝ)) := by
              rw [hae_null, zero_add]
              convert hlink using 2
              dsimp only [c_low]
              ring
      have hcard_emb :
          (Fintype.card (Fin ℓ ↪ Fin n) : ℝ) ≤ (2 : ℝ) ^ ℓ * (((n - ℓ : ℕ) : ℝ) ^ ℓ) := by
        have hle_pow : Fintype.card (Fin ℓ ↪ Fin n) ≤ n ^ ℓ := by
          calc Fintype.card (Fin ℓ ↪ Fin n) ≤ Fintype.card (Fin ℓ → Fin n) :=
                Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
            _ = n ^ ℓ := by simp
        have hle_2nl : (n : ℝ) ≤ 2 * ((n - ℓ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - ℓ))
        calc (Fintype.card (Fin ℓ ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast hle_pow
          _ ≤ (2 * ((n - ℓ : ℕ) : ℝ)) ^ ℓ := pow_le_pow_left₀ (by positivity) hle_2nl ℓ
          _ = (2 : ℝ) ^ ℓ * (((n - ℓ : ℕ) : ℝ) ^ ℓ) := by ring
      have hN_low_b := hN_low (n - ℓ) hn_low
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_low_b
      calc (sampleMeasure k n).real E_low
          ≤ (sampleMeasure k n).real (⋃ φ : Fin ℓ ↪ Fin n,
              {ω : SampleSpace k n |
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤
                  (δ - ε) * ch}) :=
            measureReal_mono hsub_low (measure_ne_top _ _)
        _ ≤ ∑ φ : Fin ℓ ↪ Fin n, (sampleMeasure k n).real
              {ω : SampleSpace k n |
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ) : ℝ) ≤ (δ - ε) * ch} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _φ : Fin ℓ ↪ Fin n, Real.exp (-c_low * ((n - ℓ : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun φ _ ↦ heach_φ φ
        _ = (Fintype.card (Fin ℓ ↪ Fin n) : ℝ) * Real.exp (-c_low * ((n - ℓ : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ ℓ * (((n - ℓ : ℕ) : ℝ) ^ ℓ)) * Real.exp (-c_low * ((n - ℓ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_emb (Real.exp_nonneg _)
        _ = (2 : ℝ) ^ ℓ *
              ((((n - ℓ : ℕ) : ℝ) ^ ℓ) * Real.exp (-c_low * ((n - ℓ : ℕ) : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ ℓ * ((ε / 2) / ((2 : ℝ) ^ ℓ)) :=
            mul_le_mul_of_nonneg_left hN_low_b.le (by positivity)
        _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  -- Upper bound: `(sampleMeasure k n).real E_up ≤ ε / 2`
  have hE_up : (sampleMeasure k n).real E_up ≤ ε / 2 := by
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      let φ₀ : Fin 0 ↪ Fin n := Function.Embedding.ofIsEmpty
      have hY_ne' : Y.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp [Y, μY, hemp] at hμY_pos
      rcases hY_ne' with ⟨x₀, hx₀⟩
      have hsub_u : ∀ x y : BoundedSubIdx (Fin 0) 0 → ℝ, x = y := fun _ _ ↦
        funext fun S ↦ absurd S.2.1 (by have := S.2.2; omega)
      have hsub_up : E_up ⊆
          {ω : SampleSpace k n |
            hypergraphonSubDegree k 0 W (restrictRootCoord (Nat.zero_le k) φ₀ ω) ≤ δ + ε / 2 ∧
            (δ + ε / 2 + ε / 2) * (((n - 0).choose (k - 0) : ℕ) : ℝ) ≤
              (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ₀) : ℝ)} := by
        intro ω hω
        change hypergraphonSubDegree k 0 W (restrictRootCoord (Nat.zero_le k) φ₀ ω) ≤
            δ + ε / 2 ∧ _
        have hrest_eq : restrictRootCoord (Nat.zero_le k) φ₀ ω = x₀ := hsub_u _ _
        rw [hrest_eq]
        refine ⟨hx₀, ?_⟩
        have himg0 : Finset.univ.image φ₀ = (∅ : Finset (Fin n)) := by ext a; simp [φ₀]
        rw [himg0, subDegree_empty_set]
        have hmin_le : (minCodegree 0 (sampleHypergraph W hk n ω) : ℝ) ≤
            (#(sampleHypergraph W hk n ω).edges : ℝ) := by
          rw [← subDegree_empty_set]
          rw [minCodegree_def]
          have hsubs_ne : ((Finset.univ : Finset (Fin n)).powersetCard 0).Nonempty := ⟨∅, by simp⟩
          simp only [hsubs_ne, ↓reduceDIte]
          exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp))
        have hω' : (δ + ε) * ch < (minCodegree 0 (sampleHypergraph W hk n ω) : ℝ) := hω
        have heq_sum : (δ + ε / 2 + ε / 2) * (((n - 0).choose (k - 0) : ℕ) : ℝ) = (δ + ε) * ch := by
          dsimp only [ch]; ring
        linarith
      have hup :=
        sample_link_subDegree_upper hℓk (by omega) W φ₀ (δ := δ + ε / 2) (half_pos hε)
      dsimp only at hup
      have hN_up_b := hN_up (n - 0) hn_up
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_up_b
      have h1_le : (1 : ℝ) ≤ ((n - 0 : ℕ) : ℝ) ^ 1 := by
        simp only [pow_one]; exact_mod_cast (show 1 ≤ n - 0 by omega)
      calc (sampleMeasure k n).real E_up
          ≤ (sampleMeasure k n).real
              {ω : SampleSpace k n |
                hypergraphonSubDegree k 0 W (restrictRootCoord (Nat.zero_le k) φ₀ ω) ≤ δ + ε / 2 ∧
                (δ + ε / 2 + ε / 2) * (((n - 0).choose (k - 0) : ℕ) : ℝ) ≤
                  (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image φ₀) : ℝ)} :=
            measureReal_mono hsub_up (measure_ne_top _ _)
        _ ≤ Real.exp (-2 * (ε / 2) ^ 2 * ((n - 0 : ℕ) : ℝ) / (((k - 0 : ℕ) : ℝ) ^ 2)) := hup
        _ = Real.exp (-c_up * ((n - 0 : ℕ) : ℝ)) := by congr 1; dsimp only [c_up]; ring
        _ ≤ ((n - 0 : ℕ) : ℝ) ^ 1 * Real.exp (-c_up * ((n - 0 : ℕ) : ℝ)) :=
            le_mul_of_one_le_left (Real.exp_nonneg _) h1_le
        _ ≤ ε / 8 := hN_up_b.le
        _ ≤ ε / 2 := by linarith
    · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
      let m : ℕ := n / ℓ
      have hm_ge : M₀ ≤ m := (Nat.le_div_iff_mul_le hℓ_pos).mpr (by omega)
      let φ_s (s : Fin m) : Fin ℓ ↪ Fin n :=
        { toFun := fun j ↦ ⟨s.1 * ℓ + j.1, calc
            s.1 * ℓ + j.1 < s.1 * ℓ + ℓ := Nat.add_lt_add_left j.2 _
            _ = (s.1 + 1) * ℓ := by ring
            _ ≤ (n / ℓ) * ℓ := Nat.mul_le_mul_right ℓ s.2
            _ ≤ n := Nat.div_mul_le_self n ℓ⟩
          inj' := fun j₁ j₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega) }
      have hdisj : Pairwise fun s₁ s₂ ↦
          Disjoint (Finset.univ.image (φ_s s₁)) (Finset.univ.image (φ_s s₂)) := by
        intro s₁ s₂ hne
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        rcases Finset.mem_image.mp ha₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp ha₂ with ⟨j₂, _, hEq⟩
        have hval : s₁.1 * ℓ + j₁.1 = s₂.1 * ℓ + j₂.1 := (congrArg Fin.val hEq).symm
        exact hne (Fin.ext (by
          rcases lt_trichotomy s₁.1 s₂.1 with hlt | heq | hgt
          · have h1 : s₁.1 * ℓ + j₁.1 < s₁.1 * ℓ + ℓ := Nat.add_lt_add_left j₁.2 _
            have h2 : s₁.1 * ℓ + ℓ = (s₁.1 + 1) * ℓ := by ring
            have h3 : (s₁.1 + 1) * ℓ ≤ s₂.1 * ℓ := Nat.mul_le_mul_right ℓ hlt
            have h4 : s₂.1 * ℓ ≤ s₂.1 * ℓ + j₂.1 := Nat.le_add_right _ _
            exact absurd hval (ne_of_lt (lt_of_lt_of_le h1 (h2 ▸ h3.trans h4)))
          · exact heq
          · have h1 : s₂.1 * ℓ + j₂.1 < s₂.1 * ℓ + ℓ := Nat.add_lt_add_left j₂.2 _
            have h2 : s₂.1 * ℓ + ℓ = (s₂.1 + 1) * ℓ := by ring
            have h3 : (s₂.1 + 1) * ℓ ≤ s₁.1 * ℓ := Nat.mul_le_mul_right ℓ hgt
            have h4 : s₁.1 * ℓ ≤ s₁.1 * ℓ + j₁.1 := Nat.le_add_right _ _
            exact absurd hval.symm (ne_of_lt (lt_of_lt_of_le h1 (h2 ▸ h3.trans h4)))))
      let Miss := {ω : SampleSpace k n | ∀ s : Fin m, restrictRootCoord hℓk.le (φ_s s) ω ∉ Y}
      let HitBad (s : Fin m) :=
        {ω : SampleSpace k n |
          restrictRootCoord hℓk.le (φ_s s) ω ∈ Y ∧
          (δ + ε) * ch ≤
            (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ)}
      have hsub_up : E_up ⊆ Miss ∪ ⋃ s : Fin m, HitBad s := by
        intro ω hω
        by_cases hmiss : ∀ s : Fin m, restrictRootCoord hℓk.le (φ_s s) ω ∉ Y
        · exact Or.inl hmiss
        · push Not at hmiss
          rcases hmiss with ⟨s, hs⟩
          refine Or.inr (Set.mem_iUnion.mpr ⟨s, hs, ?_⟩)
          by_contra hnot
          push Not at hnot
          have hLs_mem : Finset.univ.image (φ_s s) ∈
              (Finset.univ : Finset (Fin n)).powersetCard ℓ := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_image_of_injective _ (φ_s s).injective,
              Finset.card_univ, Fintype.card_fin]
          have hmin_le : (minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) ≤
              (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ) := by
            rw [minCodegree_def]
            have hsubs_ne : ((Finset.univ : Finset (Fin n)).powersetCard ℓ).Nonempty :=
              ⟨Finset.univ.image (φ_s s), hLs_mem⟩
            simp only [hsubs_ne, ↓reduceDIte]
            exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ hLs_mem)
          have hω' : (δ + ε) * ch < (minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) := hω
          linarith
      have hMiss_le : (sampleMeasure k n).real Miss ≤ ε / 4 := by
        rw [prob_none_disjoint_hit hℓk.le φ_s hdisj hY_meas]
        have hM₀_b := hM₀ m hm_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) m)] at hM₀_b
        exact hM₀_b.le
      have hHit_le : ∀ s : Fin m,
          (sampleMeasure k n).real (HitBad s) ≤ Real.exp (-c_up * ((n - ℓ : ℕ) : ℝ)) := by
        intro s
        have hup_b :=
          sample_link_subDegree_upper hℓk (by omega) W (φ_s s) (δ := δ + ε / 2) (half_pos hε)
        dsimp only at hup_b
        have hsub_s : HitBad s ⊆
            {ω : SampleSpace k n |
              hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ≤ δ + ε / 2 ∧
              (δ + ε / 2 + ε / 2) * ch ≤
                (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ)} := by
          intro ω ⟨hsY, hhigh⟩
          refine ⟨hsY, ?_⟩
          have heq2 : (δ + ε / 2 + ε / 2) * ch = (δ + ε) * ch := by ring
          linarith
        calc (sampleMeasure k n).real (HitBad s)
            ≤ (sampleMeasure k n).real
                {ω : SampleSpace k n |
                  hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le (φ_s s) ω) ≤ δ + ε / 2 ∧
                  (δ + ε / 2 + ε / 2) * ch ≤
                    (subDegree (sampleHypergraph W hk n ω) (Finset.univ.image (φ_s s)) : ℝ)} :=
              measureReal_mono hsub_s (measure_ne_top _ _)
          _ ≤ Real.exp (-c_up * ((n - ℓ : ℕ) : ℝ)) := by
              convert hup_b using 2; dsimp only [c_up]; ring
      have hm_le_2nl : (m : ℝ) ≤ 2 * ((n - ℓ : ℕ) : ℝ) := by
        have hm_le_n : m ≤ n := Nat.div_le_self n ℓ
        exact_mod_cast (show m ≤ 2 * (n - ℓ) by omega)
      have hN_up_b := hN_up (n - ℓ) hn_up
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_up_b
      simp only [pow_one] at hN_up_b
      have hsum_hit : (sampleMeasure k n).real (⋃ s : Fin m, HitBad s) ≤ ε / 4 := by
        calc (sampleMeasure k n).real (⋃ s : Fin m, HitBad s)
            ≤ ∑ s : Fin m, (sampleMeasure k n).real (HitBad s) :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _s : Fin m, Real.exp (-c_up * ((n - ℓ : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun s _ ↦ hHit_le s
          _ = (m : ℝ) * Real.exp (-c_up * ((n - ℓ : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (2 * ((n - ℓ : ℕ) : ℝ)) * Real.exp (-c_up * ((n - ℓ : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hm_le_2nl (Real.exp_nonneg _)
          _ = 2 * (((n - ℓ : ℕ) : ℝ) * Real.exp (-c_up * ((n - ℓ : ℕ) : ℝ))) := by ring
          _ ≤ 2 * (ε / 8) := mul_le_mul_of_nonneg_left hN_up_b.le (by positivity)
          _ = ε / 4 := by ring
      calc (sampleMeasure k n).real E_up
          ≤ (sampleMeasure k n).real (Miss ∪ ⋃ s : Fin m, HitBad s) :=
            measureReal_mono hsub_up (measure_ne_top _ _)
        _ ≤ (sampleMeasure k n).real Miss +
              (sampleMeasure k n).real (⋃ s : Fin m, HitBad s) :=
            measureReal_union_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add hMiss_le hsum_hit
        _ = ε / 2 := by ring
  calc (sampleMeasure k n).real
        {ω : SampleSpace k n |
          ε * ch < |(minCodegree ℓ (sampleHypergraph W hk n ω) : ℝ) - δ * ch|}
      ≤ (sampleMeasure k n).real (E_low ∪ E_up) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ (sampleMeasure k n).real E_low + (sampleMeasure k n).real E_up :=
        measureReal_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hE_low hE_up
    _ = ε := by ring

end CodegSampleProofs

end Papers.arxiv_2302_08123
