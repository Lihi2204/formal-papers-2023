module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2303_09771.Schedule

/-!
# Uniform Product Measure on Agent Schedules and Permutation Invariance

Probability measure infrastructure on the space of infinite agent schedules `ℕ → Fin n` and its
full-measure restriction `infiniteSchedules n` for the stochastic virus spread process (SVSP).

## Main declarations

- `Papers.arxiv_2303_09771.agentSeqMeasure`: infinite-product uniform probability measure
  $\mathbb{P}$ on `ℕ → Fin n`.
- `Papers.arxiv_2303_09771.agentSeqMeasure_compl_infiniteSchedules`,
  `agentSeqMeasure_infiniteSchedules`: proof that $N_\infty$ has full probability `1`.
- `Papers.arxiv_2303_09771.infiniteSchedulesMeasure`,
  `infiniteSchedulesMeasure_preimage`, `infiniteSchedulesMeasure_real_preimage`: restricted
  probability space $(N_\infty, \mathcal{F}, \mathbb{P})$.
- `Papers.arxiv_2303_09771.agentSeqMeasure_real_prefix_mem`,
  `agentSeqMeasure_real_apply_zero_eq`, `agentSeqMeasure_real_apply_zero_and_one_eq`: finite-prefix
  cylinder probabilities.
- `Papers.arxiv_2303_09771.agentSeqMeasure_map_perm`,
  `agentSeqMeasure_real_preimage_perm`, `exists_perm_fix_zero_map_finset`: coordinate-permutation
  invariance of `agentSeqMeasure` and subset transitivity fixing `0`.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:294-301`: product uniform probability space on
  $N^{\mathbb{N}_0}$, full measure of $N_\infty$, and restricted probability space
  $(N_\infty, \mathcal{F}, \mathbb{P})$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section InfiniteProductMeasure

/-- The uniform product probability measure $\mathbb{P}$ on infinite agent schedules
`ℕ → Fin n`, constructed as the countable product of `ProbabilityTheory.uniformOn Set.univ`. -/
noncomputable def agentSeqMeasure (n : ℕ) : MeasureTheory.Measure (ℕ → Fin n) :=
  MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))

theorem agentSeqMeasure_def (n : ℕ) :
    agentSeqMeasure n =
      MeasureTheory.Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) :=
  rfl

/-- For `n ≠ 0`, `agentSeqMeasure n` is a probability measure on `ℕ → Fin n`. -/
instance instIsProbabilityMeasureAgentSeqMeasure (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (agentSeqMeasure n) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    fun _ ↦ isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [agentSeqMeasure_def]
  infer_instance

private lemma uniformOn_univ_singleton_fin {n : ℕ} (i : Fin n) :
    uniformOn (Set.univ : Set (Fin n)) ({i} : Set (Fin n)) = 1 / (n : ℝ≥0∞) := by
  have h1 : ({i} : Set (Fin n)) = (({i} : Finset (Fin n)) : Set (Fin n)) := by simp
  have hu : (Set.univ : Set (Fin n)) = ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simp
  rw [h1, hu, uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin, Nat.cast_one]

private lemma uniformOn_univ_compl_singleton_fin {n : ℕ} (i : Fin n) :
    uniformOn (Set.univ : Set (Fin n)) ({i}ᶜ : Set (Fin n)) = ((n - 1 : ℕ) : ℝ≥0∞) / n := by
  have hc : ({i}ᶜ : Set (Fin n)) = ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)) := by
    ext x
    simp [eq_comm]
  have hu : (Set.univ : Set (Fin n)) = ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simp
  rw [hc, hu, uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Under the uniform product measure `agentSeqMeasure n`, the complement of `infiniteSchedules n`
has measure `0`: almost every schedule selects every agent infinitely often. -/
@[simp, grind =]
theorem agentSeqMeasure_compl_infiniteSchedules (n : ℕ) [NeZero n] :
    agentSeqMeasure n (infiniteSchedules n)ᶜ = 0 := by
  have h_compl :
      (infiniteSchedules n)ᶜ =
        ⋃ (i : Fin n) (t₀ : ℕ), {v : ℕ → Fin n | ∀ t ≥ t₀, v t ≠ i} := by
    ext v
    simp only [Set.mem_compl_iff, mem_infiniteSchedules_iff_forall_ge, not_forall, not_exists,
      not_and, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h_compl, measure_iUnion_null_iff]
  intro i
  rw [measure_iUnion_null_iff]
  intro t₀
  have h_prob : ∀ _ : ℕ, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    fun _ ↦ isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set r : ℝ≥0∞ := ((n - 1 : ℕ) : ℝ≥0∞) / n
  have hr_lt : r < 1 := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hntop), one_mul, Nat.cast_lt]
    exact Nat.sub_lt (NeZero.pos n) Nat.one_pos
  have h_le : ∀ k : ℕ, agentSeqMeasure n {v : ℕ → Fin n | ∀ t ≥ t₀, v t ≠ i} ≤ r ^ k := by
    intro k
    have hsub :
        {v : ℕ → Fin n | ∀ t ≥ t₀, v t ≠ i} ⊆
          (Finset.Ico t₀ (t₀ + k) : Set ℕ).pi (fun _ ↦ ({i}ᶜ : Set (Fin n))) := by
      intro v hv t ht
      exact hv t (Finset.mem_Ico.1 ht).1
    calc
      agentSeqMeasure n {v : ℕ → Fin n | ∀ t ≥ t₀, v t ≠ i}
          ≤ agentSeqMeasure n
              ((Finset.Ico t₀ (t₀ + k) : Set ℕ).pi fun _ ↦ ({i}ᶜ : Set (Fin n))) :=
        measure_mono hsub
      _ = ∏ _t ∈ Finset.Ico t₀ (t₀ + k),
            uniformOn (Set.univ : Set (Fin n)) ({i}ᶜ : Set (Fin n)) := by
        rw [agentSeqMeasure_def,
          Measure.infinitePi_pi _ fun _ _ ↦ (measurableSet_singleton i).compl]
      _ = r ^ k := by
        simp only [uniformOn_univ_compl_singleton_fin, Finset.prod_const, Nat.card_Ico,
          Nat.add_sub_cancel_left, r]
  exact nonpos_iff_eq_zero.1
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt) h_le)

/-- The set `infiniteSchedules n` of schedules in which every agent moves infinitely often has
probability `1` under `agentSeqMeasure n`. -/
@[simp, grind =]
theorem agentSeqMeasure_infiniteSchedules (n : ℕ) [NeZero n] :
    agentSeqMeasure n (infiniteSchedules n) = 1 := by
  have h := measure_add_measure_compl (μ := agentSeqMeasure n) (measurableSet_infiniteSchedules n)
  rw [agentSeqMeasure_compl_infiniteSchedules, add_zero, measure_univ] at h
  exact h

/-- Intersecting any subset `E` of `ℕ → Fin n` with `infiniteSchedules n` leaves its real-valued
measure under `agentSeqMeasure n` unchanged. -/
theorem agentSeqMeasure_real_inter_infiniteSchedules {n : ℕ} [NeZero n] (E : Set (ℕ → Fin n)) :
    (agentSeqMeasure n).real (E ∩ infiniteSchedules n) = (agentSeqMeasure n).real E := by
  have h := measureReal_inter_add_sdiff (μ := agentSeqMeasure n) (s := E)
    (measurableSet_infiniteSchedules n)
  have hdiff : (agentSeqMeasure n).real (E \ infiniteSchedules n) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun _ hx ↦ hx.2) (agentSeqMeasure_compl_infiniteSchedules n)
  rw [hdiff, add_zero] at h
  exact h

/-- The restricted probability measure on the subtype `infiniteSchedules n` induced by pulling back
`agentSeqMeasure n` along `Subtype.val`. -/
noncomputable def infiniteSchedulesMeasure (n : ℕ) :
    MeasureTheory.Measure (infiniteSchedules n) :=
  (agentSeqMeasure n).comap Subtype.val

theorem infiniteSchedulesMeasure_def (n : ℕ) :
    infiniteSchedulesMeasure n = (agentSeqMeasure n).comap Subtype.val :=
  rfl

/-- For any measurable event `E` on `ℕ → Fin n`, its preimage in `infiniteSchedules n` has the
same `infiniteSchedulesMeasure n` measure as `agentSeqMeasure n E`. -/
theorem infiniteSchedulesMeasure_preimage {n : ℕ} [NeZero n] {E : Set (ℕ → Fin n)}
    (hE : MeasurableSet E) :
    infiniteSchedulesMeasure n (Subtype.val ⁻¹' E) = agentSeqMeasure n E := by
  have he : MeasurableEmbedding (Subtype.val : infiniteSchedules n → (ℕ → Fin n)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_infiniteSchedules n)
  rw [infiniteSchedulesMeasure_def,
    Measure.comap_preimage Subtype.val (agentSeqMeasure n) Subtype.val_injective
      measurable_subtype_coe (fun _ ht ↦ (he.measurableSet_image.2 ht).nullMeasurableSet) hE,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have h := measure_inter_add_sdiff E (measurableSet_infiniteSchedules n) (μ := agentSeqMeasure n)
  have hdiff : agentSeqMeasure n (E \ infiniteSchedules n) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (agentSeqMeasure_compl_infiniteSchedules n)
  rw [hdiff, add_zero] at h
  exact h

/-- For `n ≠ 0`, `infiniteSchedulesMeasure n` is a probability measure on `infiniteSchedules n`. -/
instance instIsProbabilityMeasureInfiniteSchedulesMeasure (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (infiniteSchedulesMeasure n) where
  measure_univ := by
    have hu : (Set.univ : Set (infiniteSchedules n)) = Subtype.val ⁻¹' Set.univ := rfl
    rw [hu, infiniteSchedulesMeasure_preimage MeasurableSet.univ, measure_univ]

/-- Real-valued measure of a preimage event `Subtype.val ⁻¹' E` under `infiniteSchedulesMeasure n`
equals `(agentSeqMeasure n).real E` for every measurable `E`. -/
theorem infiniteSchedulesMeasure_real_preimage {n : ℕ} [NeZero n] {E : Set (ℕ → Fin n)}
    (hE : MeasurableSet E) :
    (infiniteSchedulesMeasure n).real (Subtype.val ⁻¹' E) = (agentSeqMeasure n).real E := by
  simp only [measureReal_def, infiniteSchedulesMeasure_preimage hE]

end InfiniteProductMeasure

section PrefixAndPerm

private lemma agentSeqMeasure_real_prefix_eq {n : ℕ} [NeZero n] (m : ℕ) (u : Fin m → Fin n) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | (fun s : Fin m ↦ v s.1) = u} =
      1 / (n : ℝ) ^ m := by
  have h_prob : ∀ _ : ℕ, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    fun _ ↦ isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let box : ℕ → Set (Fin n) := fun k ↦ if hk : k < m then {u ⟨k, hk⟩} else Set.univ
  have hset :
      {v : ℕ → Fin n | (fun s : Fin m ↦ v s.1) = u} =
        (Finset.range m : Set ℕ).pi box := by
    ext v
    simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, box]
    refine ⟨fun h k hk ↦ ?_, fun h s ↦ ?_⟩
    · rw [dite_eq_left hk, Set.mem_singleton_iff]
      exact h ⟨k, hk⟩
    · have hs := h s.1 s.2
      rwa [dite_eq_left s.2, Set.mem_singleton_iff] at hs
  have hmeas : ∀ k ∈ Finset.range m, MeasurableSet (box k) :=
    fun k _ ↦ (Set.toFinite _).measurableSet
  have hval :
      agentSeqMeasure n ((Finset.range m : Set ℕ).pi box) = (1 / (n : ℝ≥0∞)) ^ m := by
    rw [agentSeqMeasure_def, Measure.infinitePi_pi _ hmeas]
    have hcongr :
        ∏ k ∈ Finset.range m, uniformOn (Set.univ : Set (Fin n)) (box k) =
          ∏ _k ∈ Finset.range m, (1 / (n : ℝ≥0∞)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      simp only [box, dite_eq_left hkm, uniformOn_univ_singleton_fin]
    rw [hcongr, Finset.prod_const, Finset.card_range]
  rw [measureReal_def, hset, hval, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, one_div_pow]

/-- For any `m : ℕ` and finite set `S` of length-`m` prefixes `Fin m → Fin n`, the real measure of
schedules whose length-`m` prefix belongs to `S` equals `#S / n ^ m`. -/
theorem agentSeqMeasure_real_prefix_mem {n : ℕ} [NeZero n] (m : ℕ)
    (S : Finset (Fin m → Fin n)) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | (fun s : Fin m ↦ v s.1) ∈ S} =
      (#S : ℝ) / (n : ℝ) ^ m := by
  let proj : (ℕ → Fin n) → (Fin m → Fin n) := fun v s ↦ v s.1
  have hproj : Measurable proj := by fun_prop
  have hpre :
      {v : ℕ → Fin n | (fun s : Fin m ↦ v s.1) ∈ S} = proj ⁻¹' (S : Set (Fin m → Fin n)) := rfl
  rw [hpre, ← sum_measureReal_preimage_singleton S fun y _ ↦ hproj (measurableSet_singleton y)]
  have hsingle : ∀ u ∈ S, (agentSeqMeasure n).real (proj ⁻¹' {u}) = 1 / (n : ℝ) ^ m := by
    intro u _
    exact agentSeqMeasure_real_prefix_eq m u
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Under `agentSeqMeasure n`, epoch `0` selects a given agent `i` with probability `1 / n`. -/
theorem agentSeqMeasure_real_apply_zero_eq {n : ℕ} [NeZero n] (i : Fin n) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | v 0 = i} = 1 / (n : ℝ) := by
  have hset :
      {v : ℕ → Fin n | v 0 = i} =
        {v : ℕ → Fin n | (fun s : Fin 1 ↦ v s.1) ∈ ({fun _ : Fin 1 ↦ i} : Finset _)} := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, funext_iff, Fin.forall_fin_one,
      Fin.val_zero]
  rw [hset, agentSeqMeasure_real_prefix_mem, Finset.card_singleton, Nat.cast_one, pow_one]

/-- Under `agentSeqMeasure n`, epochs `0` and `1` select agents `i` and `j` with probability
`1 / n ^ 2`. -/
theorem agentSeqMeasure_real_apply_zero_and_one_eq {n : ℕ} [NeZero n] (i j : Fin n) :
    (agentSeqMeasure n).real {v : ℕ → Fin n | v 0 = i ∧ v 1 = j} = 1 / (n : ℝ) ^ 2 := by
  let u₀ : Fin 2 → Fin n := fun s ↦ if s = 0 then i else j
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hset :
      {v : ℕ → Fin n | v 0 = i ∧ v 1 = j} =
        {v : ℕ → Fin n | (fun s : Fin 2 ↦ v s.1) ∈ ({u₀} : Finset _)} := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
      Fin.val_zero, Fin.val_one, u₀, ↓reduceIte, h10]
  rw [hset, agentSeqMeasure_real_prefix_mem, Finset.card_singleton, Nat.cast_one]

private lemma uniformOn_univ_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (uniformOn (Set.univ : Set (Fin n))).map σ = uniformOn (Set.univ : Set (Fin n)) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  classical
  let fs : Finset (Fin n) := s.toFinset
  have hfs : (fs : Set (Fin n)) = s := Set.coe_toFinset s
  have hpre : σ ⁻¹' s = ((fs.map σ.symm.toEmbedding : Finset (Fin n)) : Set (Fin n)) := by
    ext x
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_map_equiv, Equiv.symm_symm,
      Set.mem_toFinset, fs]
  have hu : (Set.univ : Set (Fin n)) = ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simp
  rw [hpre, ← hfs, hu, uniformOn_apply_finset, uniformOn_apply_finset, Finset.univ_inter,
    Finset.univ_inter, Finset.card_map]

/-- Pushing `agentSeqMeasure n` forward by applying a permutation `σ` of `Fin n` pointwise at every
epoch leaves `agentSeqMeasure n` invariant. -/
@[simp]
theorem agentSeqMeasure_map_perm {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (agentSeqMeasure n).map (fun v t ↦ σ (v t)) = agentSeqMeasure n := by
  have h_prob : ∀ _ : ℕ, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    fun _ ↦ isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [agentSeqMeasure_def, Measure.infinitePi_map_pi _ fun _ ↦ measurable_of_countable σ]
  simp only [uniformOn_univ_map_perm]

/-- Pointwise relabeling of agents by a permutation `σ : Equiv.Perm (Fin n)` preserves the real
measure `(agentSeqMeasure n).real E` of any measurable schedule event `E`. -/
theorem agentSeqMeasure_real_preimage_perm {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    {E : Set (ℕ → Fin n)} (hE : MeasurableSet E) :
    (agentSeqMeasure n).real ((fun v t ↦ σ (v t)) ⁻¹' E) = (agentSeqMeasure n).real E := by
  have hm : Measurable (fun (v : ℕ → Fin n) (t : ℕ) ↦ σ (v t)) := by fun_prop
  rw [← map_measureReal_apply hm hE, agentSeqMeasure_map_perm]

/-- Any two finite agent sets `J₁, J₂ ⊆ Fin n` of equal cardinality both containing `0 : Fin n` are
related by a permutation `σ : Equiv.Perm (Fin n)` fixing `0`. -/
theorem exists_perm_fix_zero_map_finset {n : ℕ} [NeZero n] {J₁ J₂ : Finset (Fin n)}
    (h0₁ : (0 : Fin n) ∈ J₁) (h0₂ : (0 : Fin n) ∈ J₂) (hcard : #J₁ = #J₂) :
    ∃ σ : Equiv.Perm (Fin n), σ 0 = 0 ∧ J₁.map σ.toEmbedding = J₂ := by
  let A₁ : Finset (Fin n) := J₁.erase 0
  let A₂ : Finset (Fin n) := J₂.erase 0
  let B₁ : Finset (Fin n) := J₁ᶜ
  let B₂ : Finset (Fin n) := J₂ᶜ
  have hA : Fintype.card A₁ = Fintype.card A₂ := by
    simp only [Fintype.card_coe, A₁, A₂, Finset.card_erase_of_mem h0₁,
      Finset.card_erase_of_mem h0₂, hcard]
  have hB : Fintype.card B₁ = Fintype.card B₂ := by
    simp only [Fintype.card_coe, B₁, B₂, Finset.card_compl, hcard]
  let eA : A₁ ≃ A₂ := Fintype.equivOfCardEq hA
  let eB : B₁ ≃ B₂ := Fintype.equivOfCardEq hB
  let f : Fin n → Fin n := fun x ↦
    if hx0 : x = 0 then 0
    else if hxJ : x ∈ J₁ then (eA ⟨x, Finset.mem_erase.2 ⟨hx0, hxJ⟩⟩).1
    else (eB ⟨x, Finset.mem_compl.2 hxJ⟩).1
  let g : Fin n → Fin n := fun y ↦
    if hy0 : y = 0 then 0
    else if hyJ : y ∈ J₂ then (eA.symm ⟨y, Finset.mem_erase.2 ⟨hy0, hyJ⟩⟩).1
    else (eB.symm ⟨y, Finset.mem_compl.2 hyJ⟩).1
  have hgf : Function.LeftInverse g f := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; simp [f, g]
    · by_cases hxJ : x ∈ J₁
      · have hmem : (eA ⟨x, Finset.mem_erase.2 ⟨hx0, hxJ⟩⟩).1 ∈ A₂ := (eA _).2
        obtain ⟨hne0, hinJ₂⟩ := Finset.mem_erase.1 hmem
        simp only [f, g, dite_eq_right hx0, dite_eq_left hxJ, dite_eq_right hne0,
          dite_eq_left hinJ₂, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hmem : (eB ⟨x, Finset.mem_compl.2 hxJ⟩).1 ∈ B₂ := (eB _).2
        have hnotJ₂ : (eB ⟨x, Finset.mem_compl.2 hxJ⟩).1 ∉ J₂ := Finset.mem_compl.1 hmem
        have hne0 : (eB ⟨x, Finset.mem_compl.2 hxJ⟩).1 ≠ 0 := fun h0 ↦ hnotJ₂ (h0 ▸ h0₂)
        simp only [f, g, dite_eq_right hx0, dite_eq_right hxJ, dite_eq_right hne0,
          dite_eq_right hnotJ₂, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hfg : Function.RightInverse g f := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; simp [f, g]
    · by_cases hyJ : y ∈ J₂
      · have hmem : (eA.symm ⟨y, Finset.mem_erase.2 ⟨hy0, hyJ⟩⟩).1 ∈ A₁ := (eA.symm _).2
        obtain ⟨hne0, hinJ₁⟩ := Finset.mem_erase.1 hmem
        simp only [f, g, dite_eq_right hy0, dite_eq_left hyJ, dite_eq_right hne0,
          dite_eq_left hinJ₁, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hmem : (eB.symm ⟨y, Finset.mem_compl.2 hyJ⟩).1 ∈ B₁ := (eB.symm _).2
        have hnotJ₁ : (eB.symm ⟨y, Finset.mem_compl.2 hyJ⟩).1 ∉ J₁ := Finset.mem_compl.1 hmem
        have hne0 : (eB.symm ⟨y, Finset.mem_compl.2 hyJ⟩).1 ≠ 0 := fun h0 ↦ hnotJ₁ (h0 ▸ h0₁)
        simp only [f, g, dite_eq_right hy0, dite_eq_right hyJ, dite_eq_right hne0,
          dite_eq_right hnotJ₁, Subtype.coe_eta, Equiv.apply_symm_apply]
  let σ : Equiv.Perm (Fin n) := ⟨f, g, hgf, hfg⟩
  refine ⟨σ, by simp [σ, f], Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp [hcard])⟩
  obtain ⟨x, hxJ, rfl⟩ := Finset.mem_map.1 hy
  change f x ∈ J₂
  by_cases hx0 : x = 0
  · subst hx0; simpa [f] using h0₂
  · simp only [f, dite_eq_right hx0, dite_eq_left hxJ]
    exact Finset.mem_of_mem_erase (eA _).2

end PrefixAndPerm

end Papers.arxiv_2303_09771
