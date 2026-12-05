module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.Defs
public import Papers.arxiv_2312_13920.Kakutani
public import Papers.arxiv_2312_13920.ProductMeasures
public import Papers.arxiv_2312_13920.SheppDudley

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Products of Discrete Measures, Frequent Hypercyclicity, and Shepp Transfer

Sections 5.5, 6.3, and 6.4 (second part) of Grivaux, Matheron, and Menet (*arXiv:2312.13920v1*)
under standard Lean axioms:
- **Section 5.5 (`\label{gauss3}`)**: rigidity of non-orthogonal shift-invariant product measures
  with nonzero discrete parts not charging $\{0\}$, equal-support rigidity on compact or zero-free
  supports, characterization of non-orthogonality with respect to discrete-part product measures on
  $\ell_p(\mathbb{N}, \mathbb{R})$, and the $[1, 3]$ counterexample for non-equivalent measures.
- **Section 6.3**: the Charpentier–Menet proposition on identical frequently hypercyclic vectors
  when prefix-product ratios converge to a nonzero scalar.
- **Section 6.4 (`\label{Shepp}`)**: logarithmic pushforward reduction from shift-invariant product
  measures on $\mathbb{K}^{\mathbb{N}}$ not charging $\{0\}$ to Shepp's and Dudley's theorems.

## Main declarations

- `eventually_norm_weightProd_div_eq_const_of_discretePart_seq`,
  `eventually_norm_weightProd_div_eq_const_of_discretePart_lp`: Proposition `gauss3` (a).
- `norm_weightProd_div_eq_one_of_same_support_seq`, `eq_of_same_support_pos_weights_seq`,
  `norm_weightProd_div_eq_one_of_equivalent_product_seq`,
  `norm_weightProd_div_eq_one_of_same_support_lp`, `eq_of_same_support_pos_weights_lp`:
  Proposition `gauss3` (b).
- `not_areOrthogonalWRT_discretePart_iff_eventually_const`,
  `exists_equivalent_purelyDiscrete_invariant_product_lp`: Section 5.5 Corollary.
- `remarkUniformWeightU`, `remarkUniformWeightV`, `remarkUniformInitMeasure`,
  `remark_compact_zeroFree_not_mutuallySingular`: Section 5.5 Remark.
- `isFrequentlyHypercyclicVector_weightedShiftCLM_iff_of_tendsto`,
  `frequentlyHypercyclicVectors_eq_of_tendsto`: Section 6.3 Charpentier–Menet Proposition.
- `summable_one_sub_norm_mul_weightProd_div_sq_of_map`,
  `summable_log_norm_mul_weightProd_div_sq_of_map`,
  `exists_summable_one_sub_norm_mul_weightProd_div_sq_of_log_sq_integrable`,
  `integrable_log_norm_sq_restrict_compl_zero_iff`: Theorem `Shepp` (1) and (2).

`Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`): Section 5.5 (lines 1147–1213), Section 6.3 (lines 1354–1394), and
Section 6.4 (lines 1424–1462).
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

/-! ### 1. Section 5.5: Products of Discrete Measures (`gauss3`) -/

section DiscreteProductMeasures

private lemma rnDeriv_toReal_singleton_mul {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ξ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ξ]
    (hμξ : μ ≪ ξ) (s : X) : (μ.rnDeriv ξ s).toReal * ξ.real {s} = μ.real {s} := by
  have hset := Measure.setIntegral_toReal_rnDeriv hμξ ({s} : Set X)
  rw [integral_singleton, smul_eq_mul, mul_comm] at hset; exact hset

private lemma sq_sqrt_measureReal_singleton_sub_le {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (α β : Measure X) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (s : X) :
    (√(α.real {s}) - √(β.real {s})) ^ 2 ≤ 2 * (1 - InformationTheory.hellingerAffinity α β) := by
  set ρ := α + β
  have hαs := rnDeriv_toReal_singleton_mul α ρ (Measure.AbsolutelyContinuous.rfl.add_right β) s
  have hβs := rnDeriv_toReal_singleton_mul β ρ (Measure.AbsolutelyContinuous.rfl.add_right' α) s
  have hterm : (√(α.real {s}) - √(β.real {s})) ^ 2 =
      ∫ x in ({s} : Set X),
        (√((α.rnDeriv ρ x).toReal) - √((β.rnDeriv ρ x).toReal)) ^ 2 ∂ρ := by
    rw [integral_singleton, smul_eq_mul, mul_comm (ρ.real {s}), ← hαs, ← hβs,
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
      ← sub_mul, mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hg_int : Integrable
      (fun x ↦ (√((α.rnDeriv ρ x).toReal) - √((β.rnDeriv ρ x).toReal)) ^ 2) ρ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := α)).add
      (Measure.integrable_toReal_rnDeriv (μ := β))).const_mul 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (√((α.rnDeriv ρ x).toReal) + √((β.rnDeriv ρ x).toReal)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := α.rnDeriv ρ x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := β.rnDeriv ρ x))]
  rw [hterm, ← hellingerSq_eq_two_mul_one_sub_hellingerAffinity, hellingerSq_def]
  exact setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)

private lemma sum_measureReal_singleton_le_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (F : Finset X) :
    ∑ s ∈ F, μ.real {s} ≤ 1 := by
  classical
  have hunion : ∑ s ∈ F, μ {s} = μ (⋃ s ∈ F, ({s} : Set X)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert, ih,
        measure_union _ (s.measurableSet_biUnion fun _ _ ↦ measurableSet_singleton _)]
      simp only [disjoint_singleton_left, mem_iUnion, mem_singleton_iff, exists_prop]
      rintro ⟨b, hbs, rfl⟩; exact ha hbs
  have hle : ∑ s ∈ F, μ {s} ≤ 1 :=
    hunion ▸ (measure_mono (subset_univ _)).trans_eq measure_univ
  simpa only [ENNReal.toReal_sum fun s _ ↦ measure_ne_top μ {s}, measureReal_def,
    ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hle

private lemma finite_measureReal_singleton_ge {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    {t : X | δ ≤ μ.real {t}}.Finite := by
  by_contra hinf
  let K : ℕ := ⌊1 / δ⌋₊ + 1
  obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq K
  have hle : (K : ℝ) * δ ≤ 1 :=
    calc (K : ℝ) * δ = ∑ _ ∈ F, δ := by rw [Finset.sum_const, hF_card, nsmul_eq_mul]
      _ ≤ ∑ t ∈ F, μ.real {t} := Finset.sum_le_sum fun t ht ↦ hF_sub ht
      _ ≤ 1 := sum_measureReal_singleton_le_one μ F
  have hgt : 1 / δ < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (1 / δ)
  linarith [(div_lt_iff₀ hδ).mp hgt]

/-- **Proposition `gauss3` (a)** on $\mathbb{K}^{\mathbb{N}}$: non-orthogonal shift-invariant
product probability measures whose zeroth marginals have nonzero discrete parts and do not charge
$\{0\}$ force $\|u_0 \cdots u_{n-1} / (v_0 \cdots v_{n-1})\|$ to be eventually constant. -/
theorem eventually_norm_weightProd_div_eq_const_of_discretePart_seq {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hns : ¬ (Measure.infinitePi ν_u ⟂ₘ Measure.infinitePi ν_v))
    (hdisc_u : ∃ s : 𝕜, ν_u 0 {s} ≠ 0) (hdisc_v : ∃ s : 𝕜, ν_v 0 {s} ≠ 0)
    (hz_u : ν_u 0 {0} = 0) (hz_v : ν_v 0 {0} = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ‖weightProd u n / weightProd v n‖ = c := by
  classical
  have hsum := (hellingerProd_pos_iff_summable.mp
    (not_mutuallySingular_infinitePi_iff_hellingerProd_pos.mp hns)).2
  have htend0 : Tendsto (fun n ↦ 2 * (1 - hellingerAffinity (ν_u n) (ν_v n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsum.tendsto_atTop_zero.const_mul 2
  have hfac_u := (measurePreserving_weightedShiftSeq_infinitePi_iff_apply hu).mp hmp_u
  have hfac_v := (measurePreserving_weightedShiftSeq_infinitePi_iff_apply hv).mp hmp_v
  let f : 𝕜 → ℝ := fun t ↦ √((ν_u 0).real {t})
  let g : 𝕜 → ℝ := fun t ↦ √((ν_v 0).real {t})
  let lam : ℕ → 𝕜 := fun n ↦ weightProd u n / weightProd v n
  have hlam_ne : ∀ n, lam n ≠ 0 := fun n ↦
    div_ne_zero (weightProd_ne_zero fun k _ ↦ hu k) (weightProd_ne_zero fun k _ ↦ hv k)
  have hpt_lim : ∀ s : 𝕜, Tendsto (fun n ↦ f (lam n * s)) atTop (𝓝 (g s)) := fun s ↦ by
    have hsq_le : ∀ n : ℕ,
        (f (lam n * s) - g s) ^ 2 ≤ 2 * (1 - hellingerAffinity (ν_u n) (ν_v n)) := fun n ↦ by
      have hvp_ne : weightProd v n ≠ 0 := weightProd_ne_zero fun k _ ↦ hv k
      let t : 𝕜 := (weightProd v n)⁻¹ * s
      have hu_eq : weightProd u n * t = lam n * s := by
        dsimp only [t, lam]; rw [div_eq_mul_inv, mul_assoc]
      have hv_eq : weightProd v n * t = s := mul_inv_cancel_left₀ hvp_ne s
      have hu_t : (ν_u n).real {t} = (ν_u 0).real {lam n * s} := by
        simp only [measureReal_def, hfac_u n {t} (measurableSet_singleton t), image_singleton,
          hu_eq]
      have hv_t : (ν_v n).real {t} = (ν_v 0).real {s} := by
        simp only [measureReal_def, hfac_v n {t} (measurableSet_singleton t), image_singleton,
          hv_eq]
      simpa only [f, g, hu_t, hv_t] using sq_sqrt_measureReal_singleton_sub_le (ν_u n) (ν_v n) t
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le htend0)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
      using hsqrt
  obtain ⟨s₀, hs₀_meas⟩ := hdisc_v
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hs₀_meas (h0 ▸ hz_v)
  have hgs₀_pos : 0 < g s₀ :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos hs₀_meas (measure_ne_top (ν_v 0) _))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (hpt_lim s₀).eventually (Ici_mem_nhds (half_lt_self hgs₀_pos))
  have hfin_big : {t : 𝕜 | (g s₀ / 2) ^ 2 ≤ (ν_u 0).real {t}}.Finite :=
    finite_measureReal_singleton_ge (ν_u 0) (by positivity)
  have hfin_tail : (Set.range fun m : ℕ ↦ lam (m + N₀)).Finite := by
    refine Finite.of_finite_image (f := fun z : 𝕜 ↦ z * s₀) (hfin_big.subset ?_)
      (mul_left_injective₀ hs₀_ne).injOn
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    have hsq := pow_le_pow_left₀ (by positivity) (hN₀ (m + N₀) (Nat.le_add_left N₀ m)) 2
    change (g s₀ / 2) ^ 2 ≤ (ν_u 0).real {lam (m + N₀) * s₀}
    simpa only [f, Real.sq_sqrt measureReal_nonneg] using hsq
  have hfin_range : (Set.range lam).Finite := by
    refine ((Finset.range N₀).finite_toSet.image lam |>.union hfin_tail).subset ?_
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N₀ with hn | hn
    · exact Or.inl ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
    · exact Or.inr ⟨n - N₀, by dsimp only; rw [Nat.sub_add_cancel hn]⟩
  let R : Finset 𝕜 := hfin_range.toFinset
  let I : Finset 𝕜 := R.filter fun z ↦ {n : ℕ | lam n = z}.Infinite
  have hbad_fin : (⋃ z ∈ R \ I, {n : ℕ | lam n = z}).Finite :=
    (R \ I).finite_toSet.biUnion fun z hz ↦ by
      have hz' := Finset.mem_sdiff.mp hz
      exact Set.not_infinite.mp fun hinf ↦ hz'.2 (Finset.mem_filter.mpr ⟨hz'.1, hinf⟩)
  let B : Finset ℕ := hbad_fin.toFinset
  have hev_I : ∀ᶠ n : ℕ in atTop, lam n ∈ I := by
    refine eventually_atTop.mpr ⟨B.sup id + 1, fun n hn ↦ ?_⟩
    have hmemR : lam n ∈ R := hfin_range.mem_toFinset.mpr ⟨n, rfl⟩
    by_contra hnI
    have hnB : n ∈ B :=
      hbad_fin.mem_toFinset.mpr (mem_biUnion (Finset.mem_sdiff.mpr ⟨hmemR, hnI⟩) rfl)
    exact (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnB)).not_ge hn
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_I
  let z₀ : 𝕜 := lam N₁
  have hz₀_I : z₀ ∈ I := hN₁ N₁ le_rfl
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr (hlam_ne N₁)
  have hval_eq : ∀ z ∈ I, ∀ s : 𝕜, f (z * s) = g s := fun z hz s ↦ by
    have hinf : {n : ℕ | lam n = z}.Infinite := (Finset.mem_filter.mp hz).2
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hpt_lim s) ε hε
    obtain ⟨n, hn_mem⟩ := (hinf.sdiff (Finset.range M).finite_toSet).nonempty
    have hnz : lam n = z := hn_mem.1
    have hnM : M ≤ n := not_lt.mp fun hlt ↦ hn_mem.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    simpa only [hnz] using (hM n hnM).le
  have hnorm_eq : ∀ z ∈ I, ‖z‖ = ‖z₀‖ := fun z hz ↦ by
    by_contra hne
    have hz_ne : z ≠ 0 := by
      obtain ⟨n, rfl⟩ := hfin_range.mem_toFinset.mp (Finset.mem_filter.mp hz).1
      exact hlam_ne n
    have hz₀_ne : z₀ ≠ 0 := hlam_ne N₁
    let α : 𝕜 := z / z₀
    have hα_ne : α ≠ 0 := div_ne_zero hz_ne hz₀_ne
    have hα_norm_ne : ‖α‖ ≠ 1 := by
      dsimp only [α]; rw [norm_div]; exact fun h1 ↦ hne ((div_eq_one_iff_eq hz₀_pos.ne').mp h1)
    have hf_step : ∀ w : 𝕜, f (α * w) = f w := fun w ↦ by
      have h1 := hval_eq z hz (z₀⁻¹ * w); have h2 := hval_eq z₀ hz₀_I (z₀⁻¹ * w)
      have hmul1 : z * (z₀⁻¹ * w) = α * w := by dsimp only [α]; rw [div_eq_mul_inv, mul_assoc]
      rw [hmul1] at h1; rw [mul_inv_cancel_left₀ hz₀_ne w] at h2; exact h1.trans h2.symm
    have hf_pow : ∀ (k : ℕ) (w : 𝕜), f (α ^ k * w) = f w := fun k ↦ by
      induction k with
      | zero => intro w; simp
      | succ k ih => intro w; rw [pow_succ', mul_assoc, hf_step, ih]
    obtain ⟨s₁, hs₁_meas⟩ := hdisc_u
    have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ hs₁_meas (h0 ▸ hz_u)
    have hfs₁_pos : 0 < (ν_u 0).real {s₁} := ENNReal.toReal_pos hs₁_meas (measure_ne_top _ _)
    have hinj : Function.Injective (fun k : ℕ ↦ α ^ k * s₁) := by
      have hpow_inj : ∀ j k : ℕ, j ≤ k → α ^ j * s₁ = α ^ k * s₁ → j = k := fun j k hjk heq ↦ by
        by_contra hne_jk
        have hnpow : ‖α‖ ^ j = ‖α‖ ^ k := by
          simpa only [norm_pow] using congrArg norm (mul_right_cancel₀ hs₁_ne heq)
        have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
        rw [(Nat.add_sub_of_le hjk).symm, pow_add] at hnpow
        have h1 : ‖α‖ ^ (k - j) = 1 :=
          mul_left_cancel₀ (pow_pos hα_pos j).ne' (hnpow.symm.trans (mul_one _).symm)
        exact hα_norm_ne ((pow_eq_one_iff_of_nonneg hα_pos.le (by omega)).mp h1)
      intro j k heq
      exact (le_total j k).elim (fun h ↦ hpow_inj j k h heq) fun h ↦ (hpow_inj k j h heq.symm).symm
    refine ((Set.infinite_range_of_injective hinj).mono ?_).not_finite
      (finite_measureReal_singleton_ge (ν_u 0) hfs₁_pos)
    rintro _ ⟨k, rfl⟩
    have hfk := congrArg (· ^ 2) (hf_pow k s₁)
    dsimp only [f] at hfk
    rw [Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt measureReal_nonneg] at hfk
    exact hfk.symm.le
  exact ⟨‖z₀‖, hz₀_pos, hev_I.mono fun n hn ↦ hnorm_eq (lam n) hn⟩

private lemma not_mutuallySingular_infinitePi_of_comap_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ₁ μ₂ : Measure (ℕ → 𝕜)} {m₁ m₂ : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm₁ : m₁ = μ₁.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))
    (hm₂ : m₂ = μ₂.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))
    (hns : ¬ (m₁ ⟂ₘ m₂)) : ¬ (μ₁ ⟂ₘ μ₂) := by
  rintro ⟨S, hS_meas, hS₁, hS₂⟩
  have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top
  refine hns ⟨(fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) ⁻¹' S,
    hS_meas.preimage hemb.measurable, ?_, ?_⟩
  · rw [hm₁, hemb.comap_apply]; exact measure_mono_null (image_preimage_subset _ _) hS₁
  · rw [hm₂, hemb.comap_apply]
    exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx) hS₂

private lemma map_lpCoe_comap_eq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {P : Measure (ℕ → 𝕜)} [IsProbabilityMeasure P]
    (hlp : P (lpSet 𝕜 p) = 1) :
    (P.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))).map
      (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = P := by
  have hcompl : P (range (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))ᶜ = 0 := by
    rw [range_lpCoe, measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _),
      measure_univ, hlp, tsub_self]
  rw [(measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top).map_comap]
  exact Measure.restrict_eq_self_of_ae_mem hcompl

private lemma map_coordCLM_eq_factor {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {ν : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν n)]
    (hlp : Measure.infinitePi ν (lpSet 𝕜 p) = 1) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : m = (Measure.infinitePi ν).comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))
    (k : ℕ) : m.map (coordCLM k) = ν k := by
  have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top
  have hcomp : (⇑(coordCLM (𝕜 := 𝕜) (p := p) k)) =
      (fun y : ℕ → 𝕜 ↦ y k) ∘ (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply k) hemb.measurable, hm,
    map_lpCoe_comap_eq hp_top hlp, Measure.infinitePi_map_eval]

/-- **Proposition `gauss3` (a)** on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem eventually_norm_weightProd_div_eq_const_of_discretePart_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hinv_u : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hinv_v : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hprod_u : IsProductMeasureOnLp m_u) (hprod_v : IsProductMeasureOnLp m_v)
    (hns : ¬ (m_u ⟂ₘ m_v))
    (hdisc_u : ∃ s : 𝕜, (m_u.map (coordCLM 0)) {s} ≠ 0)
    (hdisc_v : ∃ s : 𝕜, (m_v.map (coordCLM 0)) {s} ≠ 0)
    (hz_u : (m_u.map (coordCLM 0)) {0} = 0) (hz_v : (m_v.map (coordCLM 0)) {0} = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ‖weightProd u n / weightProd v n‖ = c := by
  obtain ⟨ν_u, hprob_u, hlp_u, hm_u⟩ := hprod_u
  obtain ⟨ν_v, hprob_v, hlp_v, hm_v⟩ := hprod_v
  rw [map_coordCLM_eq_factor hp_top hlp_u hm_u 0] at hdisc_u hz_u
  rw [map_coordCLM_eq_factor hp_top hlp_v hm_v 0] at hdisc_v hz_v
  exact eventually_norm_weightProd_div_eq_const_of_discretePart_seq hu.ne_zero hv.ne_zero
    ((measurePreserving_weightedShiftCLM_iff_of_comap hp_top hu hlp_u hm_u).mp hinv_u.2)
    ((measurePreserving_weightedShiftCLM_iff_of_comap hp_top hv hlp_v hm_v).mp hinv_v.2)
    (not_mutuallySingular_infinitePi_of_comap_lp hp_top hm_u hm_v hns) hdisc_u hdisc_v hz_u hz_v

/-- Mutual absolute continuity of infinite product probability measures forces mutual absolute
continuity and identical topological supports of all coordinate factors. -/
theorem equivalent_and_support_eq_of_equivalent_infinitePi {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {ν₁ ν₂ : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (ν₁ n)] [∀ n, IsProbabilityMeasure (ν₂ n)]
    (hac₁ : Measure.infinitePi ν₁ ≪ Measure.infinitePi ν₂)
    (hac₂ : Measure.infinitePi ν₂ ≪ Measure.infinitePi ν₁) (n : ℕ) :
    (ν₁ n ≪ ν₂ n ∧ ν₂ n ≪ ν₁ n) ∧ (ν₁ n).support = (ν₂ n).support := by
  have h1 : ν₁ n ≪ ν₂ n := by
    rw [← Measure.infinitePi_map_eval ν₁ n, ← Measure.infinitePi_map_eval ν₂ n]
    exact hac₁.map (measurable_pi_apply n)
  have h2 : ν₂ n ≪ ν₁ n := by
    rw [← Measure.infinitePi_map_eval ν₂ n, ← Measure.infinitePi_map_eval ν₁ n]
    exact hac₂.map (measurable_pi_apply n)
  exact ⟨⟨h1, h2⟩, Subset.antisymm h1.support_mono h2.support_mono⟩

private lemma support_map_const_mul {𝕜 : Type*} [RCLike 𝕜] (μ : Measure 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    (μ.map (fun t ↦ c * t)).support = (fun t ↦ c * t) '' μ.support := by
  let e : 𝕜 ≃ₜ 𝕜 := Homeomorph.mulLeft₀ c hc
  have hcoe : (⇑e : 𝕜 → 𝕜) = fun t ↦ c * t := rfl
  ext y; simp only [Measure.support_eq_forall_isOpen, mem_ofPred_eq, mem_image, ← hcoe]
  constructor
  · intro hy; refine ⟨e.symm y, fun U hxU hU ↦ ?_, e.apply_symm_apply y⟩
    have hpos := hy (e '' U) ⟨e.symm y, hxU, e.apply_symm_apply y⟩ (e.isOpenMap U hU)
    rwa [Measure.map_apply e.continuous.measurable (e.isOpenMap U hU).measurableSet,
      e.injective.preimage_image] at hpos
  · rintro ⟨x, hx, rfl⟩ V hxV hV
    rw [Measure.map_apply e.continuous.measurable hV.measurableSet]
    exact hx (e ⁻¹' V) hxV (hV.preimage e.continuous)

private lemma exists_mem_support_ne_zero_of_ne_dirac_zero {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure 𝕜} [IsProbabilityMeasure μ] (hne : μ ≠ Measure.dirac 0) :
    ∃ x ∈ μ.support, x ≠ 0 := by
  by_contra h; push Not at h
  have hcompl0 : μ ({0} : Set 𝕜)ᶜ = 0 := measure_mono_null
    (show ({0} : Set 𝕜)ᶜ ⊆ μ.supportᶜ from fun x hx hmem ↦ hx (h x hmem))
    Measure.measure_compl_support
  have h1 : μ {0} = 1 := by
    simpa [hcompl0] using measure_add_measure_compl (μ := μ) (measurableSet_singleton (0 : 𝕜))
  exact hne (probMeasure_eq_dirac_iff.mpr h1)

/-- **Proposition `gauss3` (b)** on $\mathbb{K}^{\mathbb{N}}$: non-trivial shift-invariant product
probability measures sharing marginal supports for all $n \ge 0$ whose zeroth support is compact or
zero-free satisfy $\|u_0 \cdots u_{n-1} / (v_0 \cdots v_{n-1})\| = 1$ for all $n \in \mathbb{N}$. -/
theorem norm_weightProd_div_eq_one_of_same_support_seq {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hnt : ν_u 0 ≠ Measure.dirac 0) (hsupp : ∀ n : ℕ, (ν_u n).support = (ν_v n).support)
    (hS : IsCompact (ν_u 0).support ∨ (0 : 𝕜) ∉ (ν_u 0).support) (n : ℕ) :
    ‖weightProd u n / weightProd v n‖ = 1 := by
  have hfac_u := (measurePreserving_weightedShiftSeq_infinitePi_iff hu).mp hmp_u n
  have hfac_v := (measurePreserving_weightedShiftSeq_infinitePi_iff hv).mp hmp_v n
  let S : Set 𝕜 := (ν_u 0).support
  have hup_ne : weightProd u n ≠ 0 := weightProd_ne_zero fun k _ ↦ hu k
  have hvp_ne : weightProd v n ≠ 0 := weightProd_ne_zero fun k _ ↦ hv k
  have hsupp_n := hsupp n
  rw [hfac_u, hfac_v, support_map_const_mul (ν_u 0) (inv_ne_zero hup_ne),
    support_map_const_mul (ν_v 0) (inv_ne_zero hvp_ne), (hsupp 0).symm] at hsupp_n
  let lam : 𝕜 := weightProd u n / weightProd v n
  have hlam_ne : lam ≠ 0 := div_ne_zero hup_ne hvp_ne
  have hinv_S : ∀ c : 𝕜, (c = lam ∨ c = lam⁻¹) → ∀ x ∈ S, c * x ∈ S := by
    intro c hc x hx; rcases hc with rfl | rfl
    · have hmem : (weightProd v n)⁻¹ * x ∈ (fun t ↦ (weightProd u n)⁻¹ * t) '' S :=
        hsupp_n ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hyS, hy_eq⟩; dsimp only at hy_eq
      have hy : y = lam * x := by
        dsimp only [lam]; rw [div_eq_mul_inv, mul_assoc]
        exact (mul_inv_cancel_left₀ hup_ne y).symm.trans (by rw [hy_eq])
      exact hy ▸ hyS
    · have hmem : (weightProd u n)⁻¹ * x ∈ (fun t ↦ (weightProd v n)⁻¹ * t) '' S :=
        hsupp_n.symm ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hyS, hy_eq⟩; dsimp only at hy_eq
      have hy : y = lam⁻¹ * x := by
        dsimp only [lam]; rw [inv_div, div_eq_mul_inv, mul_assoc]
        exact (mul_inv_cancel_left₀ hvp_ne y).symm.trans (by rw [hy_eq])
      exact hy ▸ hyS
  by_contra hne1
  obtain ⟨c, hc_pos, hc_lt, hc_fwd, hc_bwd⟩ : ∃ c : 𝕜, 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      (∀ x ∈ S, c * x ∈ S) ∧ (∀ x ∈ S, c⁻¹ * x ∈ S) := by
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ⟨lam, norm_pos_iff.mpr hlam_ne, hlt, hinv_S lam (Or.inl rfl),
        hinv_S lam⁻¹ (Or.inr rfl)⟩
    · refine ⟨lam⁻¹, norm_pos_iff.mpr (inv_ne_zero hlam_ne), ?_, hinv_S lam⁻¹ (Or.inr rfl), ?_⟩
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      · simpa only [inv_inv] using hinv_S lam (Or.inl rfl)
  obtain ⟨x₀, hx₀S, hx₀_ne⟩ := exists_mem_support_ne_zero_of_ne_dirac_zero hnt
  rcases hS with hcomp | h0_notMem
  · have hbwd_pow : ∀ k : ℕ, (c⁻¹) ^ k * x₀ ∈ S := fun k ↦ by
      induction k with
      | zero => simpa using hx₀S
      | succ k ih => rw [pow_succ', mul_assoc]; exact hc_bwd _ ih
    obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
    have hgt1 : 1 < ‖c⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hc_pos).mpr hc_lt
    have hunb : Tendsto (fun k : ℕ ↦ ‖c⁻¹‖ ^ k * ‖x₀‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt1).atTop_mul_const (norm_pos_iff.mpr hx₀_ne)
    obtain ⟨k, hk⟩ := ((hunb.eventually_gt_atTop R).and (Eventually.of_forall hbwd_pow)).exists
    have hle : ‖c⁻¹‖ ^ k * ‖x₀‖ ≤ R := by simpa [norm_mul, norm_pow] using hR _ hk.2
    linarith [hk.1]
  · have hfwd_pow : ∀ k : ℕ, c ^ k * x₀ ∈ S := fun k ↦ by
      induction k with
      | zero => simpa using hx₀S
      | succ k ih => rw [pow_succ', mul_assoc]; exact hc_fwd _ ih
    have htend0 : Tendsto (fun k : ℕ ↦ c ^ k * x₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc_lt).mul_const x₀
    exact h0_notMem
      (Measure.isClosed_support.mem_of_tendsto htend0 (Eventually.of_forall hfwd_pow))

/-- Equivalent-measures specialization of `norm_weightProd_div_eq_one_of_same_support_seq`. -/
theorem norm_weightProd_div_eq_one_of_equivalent_product_seq {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hnt : ν_u 0 ≠ Measure.dirac 0)
    (heq_ac : Measure.infinitePi ν_u ≪ Measure.infinitePi ν_v ∧
      Measure.infinitePi ν_v ≪ Measure.infinitePi ν_u)
    (hS : IsCompact (ν_u 0).support ∨ (0 : 𝕜) ∉ (ν_u 0).support) (n : ℕ) :
    ‖weightProd u n / weightProd v n‖ = 1 :=
  norm_weightProd_div_eq_one_of_same_support_seq hu hv hmp_u hmp_v hnt
    (fun k ↦ (equivalent_and_support_eq_of_equivalent_infinitePi heq_ac.1 heq_ac.2 k).2) hS n

private lemma eq_of_forall_norm_weightProd_div_eq_one_pos {u v : ℕ → ℝ}
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (h1 : ∀ n : ℕ, ‖weightProd u n / weightProd v n‖ = 1) : u = v := by
  have hwp_eq : ∀ n : ℕ, weightProd u n = weightProd v n := fun n ↦ by
    have hup : 0 < weightProd u n := Finset.prod_pos fun k _ ↦ hu_pos k
    have hvp : 0 < weightProd v n := Finset.prod_pos fun k _ ↦ hv_pos k
    have hn := h1 n; rw [Real.norm_of_nonneg (div_pos hup hvp).le] at hn
    exact (div_eq_one_iff_eq hvp.ne').mp hn
  ext n
  have hsucc := hwp_eq (n + 1)
  rw [weightProd_succ, weightProd_succ, ← hwp_eq n] at hsucc
  exact mul_left_cancel₀ (Finset.prod_pos fun k _ ↦ hu_pos k).ne' hsucc

/-- Positive-weight conclusion of **Proposition `gauss3` (b)** on $\mathbb{R}^{\mathbb{N}}$. -/
theorem eq_of_same_support_pos_weights_seq {u v : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hv_pos : ∀ n, 0 < v n) {ν_u ν_v : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ν_u n)] [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hnt : ν_u 0 ≠ Measure.dirac 0) (hsupp : ∀ n : ℕ, (ν_u n).support = (ν_v n).support)
    (hS : IsCompact (ν_u 0).support ∨ (0 : ℝ) ∉ (ν_u 0).support) : u = v :=
  eq_of_forall_norm_weightProd_div_eq_one_pos hu_pos hv_pos
    (norm_weightProd_div_eq_one_of_same_support_seq (fun n ↦ (hu_pos n).ne')
      (fun n ↦ (hv_pos n).ne') hmp_u hmp_v hnt hsupp hS)

/-- **Proposition `gauss3` (b)** on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem norm_weightProd_div_eq_one_of_same_support_lp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hinv_u : IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hinv_v : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hprod_u : IsProductMeasureOnLp m_u) (hprod_v : IsProductMeasureOnLp m_v)
    (hsupp : ∀ n : ℕ, (m_u.map (coordCLM n)).support = (m_v.map (coordCLM n)).support)
    (hS : IsCompact (m_u.map (coordCLM 0)).support ∨ (0 : 𝕜) ∉ (m_u.map (coordCLM 0)).support)
    (n : ℕ) : ‖weightProd u n / weightProd v n‖ = 1 := by
  obtain ⟨ν_u, hprob_u, hlp_u, hm_u⟩ := hprod_u
  obtain ⟨ν_v, hprob_v, hlp_v, hm_v⟩ := hprod_v
  have hmp_u := (measurePreserving_weightedShiftCLM_iff_of_comap hp_top hu hlp_u hm_u).mp
    hinv_u.1.2
  have hmp_v := (measurePreserving_weightedShiftCLM_iff_of_comap hp_top hv hlp_v hm_v).mp hinv_v.2
  have hcoord_u : ∀ k, m_u.map (coordCLM k) = ν_u k := map_coordCLM_eq_factor hp_top hlp_u hm_u
  have hcoord_v : ∀ k, m_v.map (coordCLM k) = ν_v k := map_coordCLM_eq_factor hp_top hlp_v hm_v
  have hnt_0 : ν_u 0 ≠ Measure.dirac 0 := fun h0 ↦ hinv_u.2 <| by
    have _ : IsProbabilityMeasure m_u := hinv_u.1.1
    rw [probMeasure_eq_dirac_iff, hm_u, (measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top).comap_apply,
      show (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) '' {0} = {0} by
        ext y; simp only [mem_image, mem_singleton_iff]
        exact ⟨by rintro ⟨x, rfl, rfl⟩; rfl, fun hy ↦ ⟨0, rfl, hy.symm⟩⟩]
    have hfac := (measurePreserving_weightedShiftSeq_infinitePi_iff hu.ne_zero).mp hmp_u
    have hnu_all : ∀ k, ν_u k = (Measure.dirac 0 : Measure 𝕜) := fun k ↦ by
      rw [hfac k, h0, Measure.map_dirac' (by fun_prop), mul_zero]
    have h1 : Measure.infinitePi (fun _ : ℕ ↦ (Measure.dirac 0 : Measure 𝕜)) =
        Measure.dirac (0 : ℕ → 𝕜) := by
      symm
      refine Measure.eq_infinitePi (fun _ : ℕ ↦ (Measure.dirac 0 : Measure 𝕜)) fun s t ht ↦ ?_
      rw [Measure.dirac_apply' 0 (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
      by_cases h0s : ∀ i ∈ s, (0 : 𝕜) ∈ t i
      · rw [indicator_of_mem (show (0 : ℕ → 𝕜) ∈ (s : Set ℕ).pi t from fun i hi ↦ h0s i hi),
          Pi.one_apply]
        exact (Finset.prod_eq_one fun i hi ↦ by
          rw [Measure.dirac_apply' 0 (ht i), indicator_of_mem (h0s i hi), Pi.one_apply]).symm
      · rw [indicator_of_notMem
          (show (0 : ℕ → 𝕜) ∉ (s : Set ℕ).pi t from fun hmem ↦ h0s fun i hi ↦ hmem i hi)]
        push Not at h0s; obtain ⟨i, his, hi0⟩ := h0s
        exact (Finset.prod_eq_zero his (by
          rw [Measure.dirac_apply' 0 (ht i), indicator_of_notMem hi0])).symm
    rw [show Measure.infinitePi ν_u = Measure.dirac (0 : ℕ → 𝕜) by simpa [funext hnu_all] using h1]
    simp
  simp_rw [hcoord_u, hcoord_v] at hsupp; rw [hcoord_u 0] at hS
  exact norm_weightProd_div_eq_one_of_same_support_seq hu.ne_zero hv.ne_zero hmp_u hmp_v
    hnt_0 hsupp hS n

/-- Positive-weight conclusion of **Proposition `gauss3` (b)** on $\ell_p(\mathbb{N}, \mathbb{R})$
($1 \le p < \infty$), covering both equivalent and equal-support invariant product measures. -/
theorem eq_of_same_support_pos_weights_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hinv_u : IsNonTrivialInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hinv_v : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hprod_u : IsProductMeasureOnLp m_u) (hprod_v : IsProductMeasureOnLp m_v)
    (hsupp : (m_u ≪ m_v ∧ m_v ≪ m_u) ∨
      ∀ n : ℕ, (m_u.map (coordCLM n)).support = (m_v.map (coordCLM n)).support)
    (hS : IsCompact (m_u.map (coordCLM 0)).support ∨ (0 : ℝ) ∉ (m_u.map (coordCLM 0)).support) :
    u = v := by
  refine eq_of_forall_norm_weightProd_div_eq_one_pos hu_pos hv_pos
    (norm_weightProd_div_eq_one_of_same_support_lp hp_top hu hv hinv_u hinv_v hprod_u hprod_v
      ?_ hS)
  rcases hsupp with ⟨hac₁, hac₂⟩ | hsupp'
  · exact fun n ↦ Subset.antisymm
      (hac₁.map (coordCLM n).continuous.measurable).support_mono
      (hac₂.map (coordCLM n).continuous.measurable).support_mono
  · exact hsupp'

private def multGenBase (u v : ℕ → ℝ) : Set ℝ :=
  ({1} ∪ range u ∪ range v) ∪ Inv.inv '' ({1} ∪ range u ∪ range v)

private def multGenLevel (u v : ℕ → ℝ) : ℕ → Set ℝ
  | 0 => multGenBase u v
  | k + 1 => image2 (· * ·) (multGenLevel u v k) (multGenLevel u v k)

private def multGenGroup (u v : ℕ → ℝ) : Set ℝ := ⋃ k : ℕ, multGenLevel u v k

private lemma multGenGroup_props {u v : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n) :
    (multGenGroup u v).Countable ∧ (1 : ℝ) ∈ multGenGroup u v ∧
      (∀ x ∈ multGenGroup u v, 0 < x) ∧
      (∀ x ∈ multGenGroup u v, ∀ y ∈ multGenGroup u v, x * y ∈ multGenGroup u v) ∧
      (∀ x ∈ multGenGroup u v, x⁻¹ ∈ multGenGroup u v) ∧
      (∀ n, u n ∈ multGenGroup u v ∧ v n ∈ multGenGroup u v) := by
  have hbase_pos : ∀ x ∈ multGenBase u v, 0 < x := by
    rintro x (((rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨y, ((rfl | ⟨n, rfl⟩) | ⟨n, rfl⟩), rfl⟩)
    · exact zero_lt_one
    · exact hu_pos n
    · exact hv_pos n
    · simp
    · exact inv_pos.mpr (hu_pos n)
    · exact inv_pos.mpr (hv_pos n)
  have hlvl_pos : ∀ k x, x ∈ multGenLevel u v k → 0 < x := fun k ↦ by
    induction k with
    | zero => exact hbase_pos
    | succ k ih => rintro _ ⟨a, ha, b, hb, rfl⟩; exact mul_pos (ih a ha) (ih b hb)
  have hlvl_one : ∀ k, (1 : ℝ) ∈ multGenLevel u v k := fun k ↦ by
    induction k with
    | zero => exact Or.inl (Or.inl (Or.inl rfl))
    | succ k ih => exact ⟨1, ih, 1, ih, mul_one 1⟩
  have hlvl_mono : Monotone (multGenLevel u v) :=
    monotone_nat_of_le_succ fun k x hx ↦ ⟨x, hx, 1, hlvl_one k, mul_one x⟩
  have hlvl_inv : ∀ k x, x ∈ multGenLevel u v k → x⁻¹ ∈ multGenLevel u v k := fun k ↦ by
    induction k with
    | zero =>
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, hx, rfl⟩
      · rw [inv_inv]; exact Or.inl hy
    | succ k ih =>
      rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨a⁻¹, ih a ha, b⁻¹, ih b hb, (mul_inv a b).symm⟩
  have hlvl_cnt : ∀ k, (multGenLevel u v k).Countable := fun k ↦ by
    induction k with
    | zero =>
      have h0 : ({1} ∪ range u ∪ range v : Set ℝ).Countable :=
        ((countable_singleton 1).union (countable_range u)).union (countable_range v)
      exact h0.union (h0.image Inv.inv)
    | succ k ih => exact ih.image2 ih (· * ·)
  refine ⟨countable_iUnion hlvl_cnt, mem_iUnion.mpr ⟨0, hlvl_one 0⟩,
    fun x hx ↦ by obtain ⟨k, hk⟩ := mem_iUnion.mp hx; exact hlvl_pos k x hk,
    fun x hx y hy ↦ ?_,
    fun x hx ↦ by obtain ⟨k, hk⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨k, hlvl_inv k x hk⟩,
    fun n ↦ ⟨mem_iUnion.mpr ⟨0, Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))⟩,
      mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨n, rfl⟩)⟩⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨max i j + 1,
    ⟨x, hlvl_mono (le_max_left i j) hi, y, hlvl_mono (le_max_right i j) hj, rfl⟩⟩

/-- Constructive direction of the **Section 5.5 Corollary**: eventually constant prefix-product
ratios yield equivalent invariant product measures on $\ell_p(\mathbb{N}, \mathbb{R})$ with purely
discrete marginals supported on a countable zero-free subgroup $G \subseteq (0, \infty)$. -/
theorem exists_equivalent_purelyDiscrete_invariant_product_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal))
    (hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal))
    (hev : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, weightProd u n / weightProd v n = c) :
    ∃ (m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)) (G : Set ℝ),
      G.Countable ∧ (0 : ℝ) ∉ G ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
      IsProductMeasureOnLp m_u ∧ IsProductMeasureOnLp m_v ∧ (m_u ≪ m_v ∧ m_v ≪ m_u) ∧
      (∃ s : ℝ, (m_u.map (coordCLM 0)) {s} ≠ 0) ∧ (∃ s : ℝ, (m_v.map (coordCLM 0)) {s} ≠ 0) ∧
      (∀ n : ℕ, (m_u.map (coordCLM n)) Gᶜ = 0 ∧ (m_v.map (coordCLM n)) Gᶜ = 0) := by
  obtain ⟨c, hc_pos, hev_c⟩ := hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_c
  let G := multGenGroup u v
  obtain ⟨hG_cnt, h1G, hG_pos, hG_mul, hG_inv, huvG⟩ := multGenGroup_props hu_pos hv_pos
  have h0_notG : (0 : ℝ) ∉ G := fun h0 ↦ (hG_pos 0 h0).false
  have hwp_u_G : ∀ n, weightProd u n ∈ G := fun n ↦ by
    induction n with
    | zero => simpa using h1G
    | succ n ih => rw [weightProd_succ]; exact hG_mul _ ih _ (huvG n).1
  have hwp_v_G : ∀ n, weightProd v n ∈ G := fun n ↦ by
    induction n with
    | zero => simpa using h1G
    | succ n ih => rw [weightProd_succ]; exact hG_mul _ ih _ (huvG n).2
  have hcG : c ∈ G := by
    rw [← hN₀ N₀ le_rfl, div_eq_mul_inv]; exact hG_mul _ (hwp_u_G N₀) _ (hG_inv _ (hwp_v_G N₀))
  have _ : Countable G := hG_cnt.to_subtype
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat G
  have hp_real : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  let w : G → ℝ := fun s ↦ (1 / 2 : ℝ) ^ (enc s + 1) * min 1 ((s : ℝ) ^ (-p.toReal))
  have hw_pos : ∀ s : G, 0 < w s := fun s ↦
    mul_pos (by positivity) (lt_min zero_lt_one (Real.rpow_pos_of_pos (hG_pos s.1 s.2) _))
  have hgeom_sum : Summable (fun s : G ↦ (1 / 2 : ℝ) ^ (enc s + 1)) :=
    (summable_geometric_two.comp_injective (add_left_injective 1)).comp_injective henc
  have hw_sum : Summable w := hgeom_sum.of_nonneg_of_le (fun s ↦ (hw_pos s).le) fun s ↦ by
    dsimp only [w]; exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hw_mom_sum : Summable (fun s : G ↦ w s * ‖(s : ℝ)‖ ^ p.toReal) := by
    refine hgeom_sum.of_nonneg_of_le (fun s ↦ mul_nonneg (hw_pos s).le (by positivity)) fun s ↦ ?_
    have hs_pos : 0 < (s : ℝ) := hG_pos s.1 s.2
    dsimp only [w]; rw [Real.norm_of_nonneg hs_pos.le, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    calc min 1 ((s : ℝ) ^ (-p.toReal)) * (s : ℝ) ^ p.toReal
        ≤ (s : ℝ) ^ (-p.toReal) * (s : ℝ) ^ p.toReal :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
  let Z : ℝ := ∑' s : G, w s
  have hZ_pos : 0 < Z :=
    (hw_pos ⟨1, h1G⟩).trans_le (hw_sum.le_tsum ⟨1, h1G⟩ fun s _ ↦ (hw_pos s).le)
  let p_u : G → ℝ := fun s ↦ w s / Z
  have hp_u_pos : ∀ s : G, 0 < p_u s := fun s ↦ div_pos (hw_pos s) hZ_pos
  have hp_u_sum : Summable p_u := hw_sum.div_const Z
  have hp_u_tsum : ∑' s : G, p_u s = 1 := by
    dsimp only [p_u, Z]; rw [tsum_div_const, div_self hZ_pos.ne']
  let μ_u0 : Measure ℝ := Measure.sum (fun s : G ↦ ENNReal.ofReal (p_u s) • Measure.dirac (s : ℝ))
  have hμ_u0_prob : IsProbabilityMeasure μ_u0 := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ (hp_u_pos s).le) hp_u_sum, hp_u_tsum,
      ENNReal.ofReal_one]⟩
  let μ_v0 : Measure ℝ := μ_u0.map (fun t ↦ c⁻¹ * t)
  have hμ_v0_prob : IsProbabilityMeasure μ_v0 :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmom_u0 : ∫⁻ t : ℝ, ‖t‖ₑ ^ p.toReal ∂μ_u0 < ∞ := by
    rw [lintegral_sum_measure]
    have hterm : ∀ s : G,
        (∫⁻ t : ℝ, ‖t‖ₑ ^ p.toReal ∂(ENNReal.ofReal (p_u s) • Measure.dirac (s : ℝ))) =
          ENNReal.ofReal (p_u s * ‖(s : ℝ)‖ ^ p.toReal) := fun s ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul,
        ENNReal.ofReal_mul (hp_u_pos s).le,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_real.le, ofReal_norm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg (hp_u_pos s).le (by positivity))
      (by simpa only [p_u, div_mul_eq_mul_div] using hw_mom_sum.div_const Z)]
    exact ENNReal.ofReal_lt_top
  have hmom_v0 : ∫⁻ t : ℝ, ‖t‖ₑ ^ p.toReal ∂μ_v0 < ∞ := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    simp_rw [show ∀ t : ℝ, ‖c⁻¹ * t‖ₑ ^ p.toReal = (‖c⁻¹‖ₑ ^ p.toReal) * ‖t‖ₑ ^ p.toReal from
      fun t ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_real.le]]
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_real.le eNorm_ne_top) hmom_u0
  have hlp_u :=
    shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top hp_top hu.ne_zero hsum_u hmom_u0
  have hlp_v :=
    shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top hp_top hv.ne_zero hsum_v hmom_v0
  let m_u := (shiftInvariantProduct u μ_u0).comap (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (x : ℕ → ℝ))
  let m_v := (shiftInvariantProduct v μ_v0).comap (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (x : ℕ → ℝ))
  have hscale_null : ∀ {d : ℝ}, d ∈ G → ∀ {A : Set ℝ}, MeasurableSet A →
      ((μ_u0.map (fun t ↦ d * t)) A = 0 ↔ ∀ s : G, d * (s : ℝ) ∉ A) := fun {d} _ {A} hA ↦ by
    rw [Measure.map_apply (by fun_prop) hA, Measure.sum_apply _ (hA.preimage (by fun_prop)),
      tsum_eq_zero_iff]
    refine forall_congr' fun s ↦ ?_
    rw [smul_apply, smul_eq_mul, mul_eq_zero_iff_left (ENNReal.ofReal_pos.mpr (hp_u_pos s)).ne',
      Measure.dirac_apply' _ (hA.preimage (by fun_prop)), indicator_apply_eq_zero, mem_preimage]
    simp
  have hscale_complG : ∀ {d : ℝ}, d ∈ G → (μ_u0.map (fun t ↦ d * t)) Gᶜ = 0 := fun {d} hd ↦
    (hscale_null hd (hG_cnt.measurableSet).compl).mpr fun s hs ↦ hs (hG_mul d hd s.1 s.2)
  have hscale_ac : ∀ {d₁ d₂ : ℝ}, d₁ ∈ G → d₂ ∈ G →
      μ_u0.map (fun t ↦ d₁ * t) ≪ μ_u0.map (fun t ↦ d₂ * t) := fun {d₁ d₂} hd₁ hd₂ ↦
    Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ by
      have hall := (hscale_null hd₂ hA).mp hA0
      refine (hscale_null hd₁ hA).mpr fun s ↦ ?_
      have htG := hG_mul _ (hG_inv d₂ hd₂) _ (hG_mul d₁ hd₁ s.1 s.2)
      simpa only [mul_inv_cancel_left₀ (hG_pos d₂ hd₂).ne'] using
        hall ⟨d₂⁻¹ * (d₁ * (s : ℝ)), htG⟩
  have hfac_v_eq : ∀ n, shiftInvariantFactor v μ_v0 n =
      μ_u0.map (fun t ↦ ((weightProd v n)⁻¹ * c⁻¹) * t) := fun n ↦ by
    rw [shiftInvariantFactor_def]; dsimp only [μ_v0]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext t; simp [mul_assoc]
  have hdu_G : ∀ n, (weightProd u n)⁻¹ ∈ G := fun n ↦ hG_inv _ (hwp_u_G n)
  have hdv_G : ∀ n, (weightProd v n)⁻¹ * c⁻¹ ∈ G := fun n ↦
    hG_mul _ (hG_inv _ (hwp_v_G n)) _ (hG_inv c hcG)
  have heq_fac : ∀ n, shiftInvariantFactor u μ_u0 n ≪ shiftInvariantFactor v μ_v0 n ∧
      shiftInvariantFactor v μ_v0 n ≪ shiftInvariantFactor u μ_u0 n := fun n ↦ by
    rw [shiftInvariantFactor_def, hfac_v_eq n]
    exact ⟨hscale_ac (hdu_G n) (hdv_G n), hscale_ac (hdv_G n) (hdu_G n)⟩
  have hH_pos : ∀ n,
      0 < hellingerAffinity (shiftInvariantFactor u μ_u0 n) (shiftInvariantFactor v μ_v0 n) :=
    fun n ↦ lt_of_le_of_ne (hellingerAffinity_nonneg _ _) fun h0 ↦
      NeZero.ne (shiftInvariantFactor u μ_u0 n)
        (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (heq_fac n).1
          (hellingerAffinity_eq_zero_iff.mp h0.symm))
  have hH_tail : ∀ n ≥ N₀,
      hellingerAffinity (shiftInvariantFactor u μ_u0 n) (shiftInvariantFactor v μ_v0 n) = 1 :=
    fun n hn ↦ hellingerAffinity_eq_one_iff.mpr <| by
      rw [shiftInvariantFactor_def, hfac_v_eq n]
      have hup_eq := (div_eq_iff (hv.weightProd_ne_zero n)).mp (hN₀ n hn)
      simp_rw [show (weightProd u n)⁻¹ = (weightProd v n)⁻¹ * c⁻¹ by rw [hup_eq, mul_inv, mul_comm]]
  have heq_P := (equivalent_infinitePi_iff_hellingerProd_pos heq_fac).mpr <|
    hellingerProd_pos_iff_summable.mpr ⟨hH_pos,
      summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ by
        rw [hH_tail n (not_lt.mp (Finset.mem_range.not.mp hn)), sub_self]⟩
  have hemb := measurableEmbedding_lpCoe (𝕜 := ℝ) hp_top
  have hac_mu_mv : m_u ≪ m_v ∧ m_v ≪ m_u :=
    ⟨fun s hs0 ↦ by rw [hemb.comap_apply] at hs0 ⊢; exact heq_P.1 hs0,
      fun s hs0 ↦ by rw [hemb.comap_apply] at hs0 ⊢; exact heq_P.2 hs0⟩
  have hcoord_u : ∀ n, m_u.map (coordCLM n) = shiftInvariantFactor u μ_u0 n :=
    map_coordCLM_eq_factor hp_top hlp_u rfl
  have hcoord_v : ∀ n, m_v.map (coordCLM n) = shiftInvariantFactor v μ_v0 n :=
    map_coordCLM_eq_factor hp_top hlp_v rfl
  have hatom_u : ∃ s : ℝ, (m_u.map (coordCLM 0)) {s} ≠ 0 := ⟨1, fun h0 ↦ by
    rw [hcoord_u 0, shiftInvariantFactor_def] at h0
    have hall := (hscale_null (hdu_G 0) (measurableSet_singleton (1 : ℝ))).mp h0 ⟨1, h1G⟩
    simp at hall⟩
  have hatom_v : ∃ s : ℝ, (m_v.map (coordCLM 0)) {s} ≠ 0 := ⟨c⁻¹, fun h0 ↦ by
    rw [hcoord_v 0, hfac_v_eq 0] at h0
    have hall := (hscale_null (hdv_G 0) (measurableSet_singleton c⁻¹)).mp h0 ⟨1, h1G⟩
    simp at hall⟩
  refine ⟨m_u, m_v, G, hG_cnt, h0_notG,
    (isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hu hlp_u rfl).mpr
      (isInvariantProbMeasure_weightedShiftSeq_shiftInvariantProduct hu.ne_zero μ_u0),
    (isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hv hlp_v rfl).mpr
      (isInvariantProbMeasure_weightedShiftSeq_shiftInvariantProduct hv.ne_zero μ_v0),
    ⟨shiftInvariantFactor u μ_u0, fun _ ↦ inferInstance, hlp_u, rfl⟩,
    ⟨shiftInvariantFactor v μ_v0, fun _ ↦ inferInstance, hlp_v, rfl⟩,
    hac_mu_mv, hatom_u, hatom_v, fun n ↦ ?_⟩
  rw [hcoord_u n, hcoord_v n, shiftInvariantFactor_def, hfac_v_eq n]
  exact ⟨hscale_complG (hdu_G n), hscale_complG (hdv_G n)⟩

/-- **Section 5.5 Corollary**: characterization of non-orthogonality with respect to product
measures on $\ell_p(\mathbb{N}, \mathbb{R})$ whose zeroth marginals have nonzero discrete parts and
do not charge $\{0\}$. -/
theorem not_areOrthogonalWRT_discretePart_iff_eventually_const {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {u v : ℕ → ℝ} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal))
    (hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    ¬ AreOrthogonalWRT
        (fun m : Measure (lp (fun _ : ℕ ↦ ℝ) p) ↦
          IsProductMeasureOnLp m ∧ (∃ s : ℝ, (m.map (coordCLM 0)) {s} ≠ 0) ∧
            (m.map (coordCLM 0)) {0} = 0)
        (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, weightProd u n / weightProd v n = c := by
  constructor
  · intro hnot; rw [areOrthogonalWRT_iff] at hnot; push Not at hnot
    obtain ⟨m_u, m_v, hinv_u, hinv_v, ⟨hp_u, hd_u, hz_u⟩, ⟨hp_v, hd_v, hz_v⟩, hns⟩ := hnot
    obtain ⟨c, hc_pos, hev⟩ := eventually_norm_weightProd_div_eq_const_of_discretePart_lp
      hp_top hu hv hinv_u hinv_v hp_u hp_v hns hd_u hd_v hz_u hz_v
    refine ⟨c, hc_pos, hev.mono fun n hn ↦ ?_⟩
    have hdiv_pos : 0 < weightProd u n / weightProd v n :=
      div_pos (Finset.prod_pos fun k _ ↦ hu_pos k) (Finset.prod_pos fun k _ ↦ hv_pos k)
    rwa [Real.norm_of_nonneg hdiv_pos.le] at hn
  · intro hev horth
    obtain ⟨m_u, m_v, G, _, h0G, hinv_u, hinv_v, hp_u, hp_v, ⟨hac, _⟩, hd_u, hd_v, hcompl⟩ :=
      exists_equivalent_purelyDiscrete_invariant_product_lp hp_top hu hv hu_pos hv_pos
        hsum_u hsum_v hev
    have hz_u := measure_mono_null (singleton_subset_iff.mpr h0G) (hcompl 0).1
    have hz_v := measure_mono_null (singleton_subset_iff.mpr h0G) (hcompl 0).2
    have hms := horth m_u m_v hinv_u hinv_v ⟨hp_u, hd_u, hz_u⟩ ⟨hp_v, hd_v, hz_v⟩
    have _ : IsProbabilityMeasure m_u := hinv_u.1
    exact NeZero.ne m_u (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hms)

/-- Constant weight sequence $u_n = 2$ from the Section 5.5 Remark. -/
def remarkUniformWeightU : ℕ → ℝ := fun _ ↦ 2

lemma remarkUniformWeightU_def : remarkUniformWeightU = fun _ : ℕ ↦ (2 : ℝ) := by rfl

@[simp, grind =] lemma remarkUniformWeightU_apply (n : ℕ) : remarkUniformWeightU n = 2 := by rfl

/-- Perturbed weight sequence $v_0 = 1$, $v_1 = 4$, $v_{n+2} = 2$ from the Section 5.5 Remark. -/
def remarkUniformWeightV : ℕ → ℝ
  | 0 => 1
  | 1 => 4
  | _ + 2 => 2

lemma remarkUniformWeightV_def :
    remarkUniformWeightV = fun n : ℕ ↦ match n with | 0 => 1 | 1 => 4 | _ + 2 => 2 := by rfl

@[simp, grind =] lemma remarkUniformWeightV_zero : remarkUniformWeightV 0 = 1 := by rfl
@[simp, grind =] lemma remarkUniformWeightV_one : remarkUniformWeightV 1 = 4 := by rfl
@[simp, grind =] lemma remarkUniformWeightV_add_two (n : ℕ) :
    remarkUniformWeightV (n + 2) = 2 := by rfl

/-- Uniform probability distribution $\frac{1}{2} \lambda|_{[1, 3]}$ on $[1, 3]$ from the
Section 5.5 Remark. -/
def remarkUniformInitMeasure : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • (volume : Measure ℝ).restrict (Icc 1 3)

lemma remarkUniformInitMeasure_def :
    remarkUniformInitMeasure = ((2 : ℝ≥0∞)⁻¹) • (volume : Measure ℝ).restrict (Icc 1 3) := by rfl

private lemma isWeightSeq_remarkUniformWeightU : IsWeightSeq remarkUniformWeightU :=
  ⟨fun _ ↦ by norm_num, ⟨2, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩

private lemma isWeightSeq_remarkUniformWeightV : IsWeightSeq remarkUniformWeightV := by
  refine ⟨fun n ↦ ?_, ⟨4, ?_⟩⟩
  · rcases n with _ | _ | n <;> norm_num
  · rintro _ ⟨_ | _ | n, rfl⟩ <;> norm_num

private lemma isProbabilityMeasure_remarkUniformInitMeasure :
    IsProbabilityMeasure remarkUniformInitMeasure := ⟨by
  rw [remarkUniformInitMeasure_def, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul, show ENNReal.ofReal ((3 : ℝ) - 1) = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma support_remarkUniformInitMeasure :
    remarkUniformInitMeasure.support = Icc (1 : ℝ) 3 := by
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Icc ?_) ?_
  · rw [mem_ae_iff, remarkUniformInitMeasure_def, smul_apply,
      Measure.restrict_apply isClosed_Icc.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty, smul_zero]
  · have hIoo : Ioo (1 : ℝ) 3 ⊆ remarkUniformInitMeasure.support := fun x hx ↦ by
      rw [Measure.support_eq_forall_isOpen]; intro U hxU hU
      rw [remarkUniformInitMeasure_def, smul_apply, Measure.restrict_apply hU.measurableSet,
        smul_eq_mul]
      refine ENNReal.mul_pos (by norm_num) ?_
      exact (((hU.inter isOpen_Ioo).measure_pos volume ⟨x, hxU, hx⟩).trans_le
        (measure_mono (inter_subset_inter_right U Ioo_subset_Icc_self))).ne'
    exact (closure_Ioo (by norm_num : (1 : ℝ) ≠ 3)) ▸ closure_minimal hIoo Measure.isClosed_support

/-- **Section 5.5 Remark**: in Proposition `gauss3` (b), equivalence of invariant product measures
cannot be weakened to non-orthogonality, witnessed by $u \equiv 2$, $v = (1, 4, 2, 2, \dots)$, and
the uniform distribution on $[1, 3]$. -/
theorem remark_compact_zeroFree_not_mutuallySingular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    remarkUniformWeightU ≠ remarkUniformWeightV ∧
      remarkUniformInitMeasure.support = Icc 1 3 ∧
      IsCompact remarkUniformInitMeasure.support ∧
      (0 : ℝ) ∉ remarkUniformInitMeasure.support ∧
      ∃ (hu : IsWeightSeq remarkUniformWeightU) (hv : IsWeightSeq remarkUniformWeightV)
        (m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)),
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) remarkUniformWeightU hu)) m_u ∧
        IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) remarkUniformWeightV hv)) m_v ∧
        IsProductMeasureOnLp m_u ∧ IsProductMeasureOnLp m_v ∧
        m_u.map (coordCLM 0) = remarkUniformInitMeasure ∧
        m_v.map (coordCLM 0) = remarkUniformInitMeasure ∧
        ¬ (m_u ⟂ₘ m_v) := by
  have hne_uv : remarkUniformWeightU ≠ remarkUniformWeightV := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hsupp := support_remarkUniformInitMeasure
  have h0_not : (0 : ℝ) ∉ remarkUniformInitMeasure.support := by rw [hsupp]; norm_num
  have _ : IsProbabilityMeasure remarkUniformInitMeasure :=
    isProbabilityMeasure_remarkUniformInitMeasure
  let hu := isWeightSeq_remarkUniformWeightU
  let hv := isWeightSeq_remarkUniformWeightV
  have hwp_u : ∀ n : ℕ, weightProd remarkUniformWeightU n = (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [weightProd_succ, ih, remarkUniformWeightU_apply, pow_succ]
  have hwp_v_ge2 : ∀ m : ℕ, weightProd remarkUniformWeightV (m + 2) = (2 : ℝ) ^ (m + 2) :=
    fun m ↦ by
      induction m with
      | zero => simp [weightProd_succ]; norm_num
      | succ m ih =>
        rw [show (m + 1) + 2 = (m + 2) + 1 by omega, weightProd_succ, ih,
          remarkUniformWeightV_add_two, ← pow_succ]
  have hp_ge1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hgeom : Summable (fun n : ℕ ↦ (((2 : ℝ) ^ p.toReal)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith)))
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd remarkUniformWeightU n‖ ^ p.toReal) :=
    hgeom.congr fun n ↦ by
      rw [hwp_u n, Real.norm_of_nonneg (by positivity), inv_pow, one_div]; congr 1
      rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd remarkUniformWeightV n‖ ^ p.toReal) :=
    (summable_nat_add_iff 2).mp <| ((summable_nat_add_iff 2).mpr hsum_u).congr fun m ↦ by
      rw [hwp_u (m + 2), hwp_v_ge2 m]
  have hmom : ∫⁻ t : ℝ, ‖t‖ₑ ^ p.toReal ∂remarkUniformInitMeasure < ∞ := by
    rw [remarkUniformInitMeasure_def, lintegral_smul_measure]
    refine ENNReal.mul_lt_top (by norm_num) ((setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
      : _ ≤ ∫⁻ _ : ℝ in Icc 1 3, (3 : ℝ≥0∞) ^ p.toReal).trans_lt ?_)
    · refine ENNReal.rpow_le_rpow ?_ (by linarith)
      rw [← ofReal_norm, Real.norm_of_nonneg (by linarith [ht.1])]
      exact (ENNReal.ofReal_le_ofReal ht.2).trans_eq (by norm_num)
    · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num))
        ENNReal.ofReal_lt_top
  have hlp_u := shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top hp_top hu.ne_zero hsum_u hmom
  have hlp_v := shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top hp_top hv.ne_zero hsum_v hmom
  let P_u := shiftInvariantProduct remarkUniformWeightU remarkUniformInitMeasure
  let P_v := shiftInvariantProduct remarkUniformWeightV remarkUniformInitMeasure
  let m_u := P_u.comap (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (x : ℕ → ℝ))
  let m_v := P_v.comap (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (x : ℕ → ℝ))
  have hns_P : ¬ (P_u ⟂ₘ P_v) := by
    dsimp only [P_u, P_v]
    rw [shiftInvariantProduct_def, shiftInvariantProduct_def,
      not_mutuallySingular_infinitePi_iff_hellingerProd_pos, hellingerProd_pos_iff_summable]
    have htail_eq : ∀ n ≥ 2,
        shiftInvariantFactor remarkUniformWeightU remarkUniformInitMeasure n =
          shiftInvariantFactor remarkUniformWeightV remarkUniformInitMeasure n := fun n hn ↦ by
      have hm : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
      rw [shiftInvariantFactor_def, shiftInvariantFactor_def, hm, hwp_v_ge2 (n - 2), ← hm, hwp_u n]
    have hH1_pos : 0 < hellingerAffinity
        (shiftInvariantFactor remarkUniformWeightU remarkUniformInitMeasure 1)
        (shiftInvariantFactor remarkUniformWeightV remarkUniformInitMeasure 1) := by
      refine lt_of_le_of_ne (hellingerAffinity_nonneg _ _) fun h0 ↦ ?_
      obtain ⟨S, hS_meas, hSu, hSv⟩ := hellingerAffinity_eq_zero_iff.mp h0.symm
      let J : Set ℝ := Icc 1 (3 / 2)
      have hJ_meas : MeasurableSet J := measurableSet_Icc
      have hSJ_u : volume (S ∩ J) = 0 := by
        have h0u : shiftInvariantFactor remarkUniformWeightU remarkUniformInitMeasure 1
            (S ∩ J) = 0 := measure_mono_null inter_subset_left hSu
        rw [shiftInvariantFactor_apply_preimage _ _ 1 (hS_meas.inter hJ_meas),
          remarkUniformInitMeasure_def, smul_apply,
          Measure.restrict_apply ((hS_meas.inter hJ_meas).preimage (by fun_prop)),
          smul_eq_mul, mul_eq_zero] at h0u
        have hvol0 := h0u.resolve_left (by norm_num)
        have hsub_u : ((2⁻¹ : ℝ) • ·) ⁻¹' (S ∩ J) ⊆
            ((fun t : ℝ ↦ (weightProd remarkUniformWeightU 1)⁻¹ * t) ⁻¹' (S ∩ J)) ∩ Icc 1 3 := by
          rw [hwp_u 1, pow_one]; intro y hy
          simp only [J, mem_preimage, mem_inter_iff, mem_Icc, smul_eq_mul] at hy ⊢
          exact ⟨hy, by linarith [hy.2.1], by linarith [hy.2.2]⟩
        have hmap0 : ((volume : Measure ℝ).map ((2⁻¹ : ℝ) • ·)) (S ∩ J) = 0 := by
          rw [Measure.map_apply (by fun_prop) (hS_meas.inter hJ_meas)]
          exact measure_mono_null hsub_u hvol0
        rw [map_smul_volume_rclike (by norm_num : (2⁻¹ : ℝ) ≠ 0), Module.finrank_self, pow_one,
          smul_apply, smul_eq_mul, mul_eq_zero] at hmap0
        exact hmap0.resolve_left
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr (by norm_num)))).ne'
      have hSJ_v : volume (Sᶜ ∩ J) = 0 := by
        have h0v : shiftInvariantFactor remarkUniformWeightV remarkUniformInitMeasure 1
            (Sᶜ ∩ J) = 0 := measure_mono_null inter_subset_left hSv
        have hwp_v1 : weightProd remarkUniformWeightV 1 = 1 := by simp [weightProd_succ]
        rw [shiftInvariantFactor_apply_preimage _ _ 1 (hS_meas.compl.inter hJ_meas), hwp_v1,
          inv_one, show (fun t : ℝ ↦ (1 : ℝ) * t) = id from funext one_mul, preimage_id,
          remarkUniformInitMeasure_def, smul_apply,
          Measure.restrict_apply (hS_meas.compl.inter hJ_meas), smul_eq_mul, mul_eq_zero] at h0v
        have hinter : Sᶜ ∩ J ∩ Icc 1 3 = Sᶜ ∩ J := inter_eq_self_of_subset_left
          (inter_subset_right.trans (Icc_subset_Icc_right (by norm_num)))
        exact hinter ▸ h0v.resolve_left (by norm_num)
      have hJ_vol : volume J = 0 := by
        rw [show J = (S ∩ J) ∪ (Sᶜ ∩ J) by ext x; by_cases hx : x ∈ S <;> simp [hx]]
        exact measure_union_null hSJ_u hSJ_v
      rw [Real.volume_Icc] at hJ_vol; norm_num at hJ_vol
    refine ⟨fun n ↦ ?_, summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ ?_⟩
    · rcases n with _ | _ | m
      · rw [shiftInvariantFactor_zero, shiftInvariantFactor_zero,
          hellingerAffinity_eq_one_iff.mpr rfl]; exact zero_lt_one
      · exact hH1_pos
      · rw [htail_eq (m + 2) (by omega), hellingerAffinity_eq_one_iff.mpr rfl]; exact zero_lt_one
    · rw [htail_eq n (not_lt.mp (Finset.mem_range.not.mp hn)),
        hellingerAffinity_eq_one_iff.mpr rfl, sub_self]
  have hns_m : ¬ (m_u ⟂ₘ m_v) := fun hms ↦ hns_P <| by
    have hms' := (measurableEmbedding_lpCoe (𝕜 := ℝ) hp_top).mutuallySingular_map hms
    dsimp only [m_u, m_v] at hms'
    rwa [map_lpCoe_comap_eq hp_top hlp_u, map_lpCoe_comap_eq hp_top hlp_v] at hms'
  exact ⟨hne_uv, hsupp, hsupp ▸ isCompact_Icc, h0_not, hu, hv, m_u, m_v,
    (isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hu hlp_u rfl).mpr
      (isInvariantProbMeasure_weightedShiftSeq_shiftInvariantProduct hu.ne_zero _),
    (isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hv hlp_v rfl).mpr
      (isInvariantProbMeasure_weightedShiftSeq_shiftInvariantProduct hv.ne_zero _),
    ⟨_, fun _ ↦ inferInstance, hlp_u, rfl⟩, ⟨_, fun _ ↦ inferInstance, hlp_v, rfl⟩,
    (map_coordCLM_eq_factor hp_top hlp_u rfl 0).trans (shiftInvariantFactor_zero _ _),
    (map_coordCLM_eq_factor hp_top hlp_v rfl 0).trans (shiftInvariantFactor_zero _ _), hns_m⟩

end DiscreteProductMeasures

/-! ### 2. Section 6.3: Same Frequently Hypercyclic Vectors -/

section FrequentHypercyclicity

private lemma exists_one_le_norm_bound_of_tendsto {𝕜 : Type*} [NormedField 𝕜] {f : ℕ → 𝕜} {l : 𝕜}
    (hf : Tendsto f atTop (𝓝 l)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, ‖f n‖ ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let B : ℝ := max (‖l‖ + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖f k‖)
  refine ⟨max 1 B, le_max_left _ _, fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · have hlt := dist_eq_norm (f n) l ▸ hN n hn
    have hle : ‖f n‖ ≤ ‖l‖ + 1 := by linarith [norm_sub_norm_le (f n) l]
    exact hle.trans ((le_max_left _ _).trans (le_max_right 1 B))
  · exact (Finset.le_sup' (fun k ↦ ‖f k‖) (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans (le_max_right 1 B))

private lemma tendsto_sum_range_zero {D : ℕ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ k < D, Tendsto (g k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range D, g k n) atTop (𝓝 0) := by
  induction D with
  | zero => simp
  | succ d ih =>
    simp_rw [Finset.sum_range_succ]
    simpa only [add_zero] using
      (ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)).add (hg d (Nat.lt_succ_self d))

private lemma isFrequentlyHypercyclicVector_weightedShiftCLM_of_tendsto {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) {a : 𝕜} (ha : a ≠ 0)
    (hlim : Tendsto (fun n : ℕ ↦ weightProd u n / weightProd v n) atTop (𝓝 a))
    {x : lp (fun _ : ℕ ↦ 𝕜) p}
    (hx : IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) u hu)) x) :
    IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) v hv)) x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp_top
  let Bu := weightedShiftCLM (p := p) u hu
  let Bv := weightedShiftCLM (p := p) v hv
  obtain ⟨M₁, hM₁_ge1, hM₁⟩ := exists_one_le_norm_bound_of_tendsto hlim
  have hlim_inv : Tendsto (fun n : ℕ ↦ weightProd v n / weightProd u n) atTop (𝓝 a⁻¹) :=
    (hlim.inv₀ ha).congr fun n ↦ by simp [inv_div]
  obtain ⟨M₂, hM₂_ge1, hM₂⟩ := exists_one_le_norm_bound_of_tendsto hlim_inv
  let K : ℝ := M₁ * M₂
  have hK_pos : 0 < K := by positivity
  have hblock_le : ∀ k n : ℕ,
      ‖(∏ j ∈ Finset.range n, v (k + j)) / (∏ j ∈ Finset.range n, u (k + j))‖ ≤ K :=
    fun k n ↦ by
      have heq : (∏ j ∈ Finset.range n, v (k + j)) / (∏ j ∈ Finset.range n, u (k + j)) =
          (weightProd u k / weightProd v k) * (weightProd v (k + n) / weightProd u (k + n)) := by
        rw [hv.prod_range_add_eq_div k n, hu.prod_range_add_eq_div k n]
        have := hu.weightProd_ne_zero k; have := hv.weightProd_ne_zero k
        have := hu.weightProd_ne_zero (k + n); have := hv.weightProd_ne_zero (k + n); field_simp
      rw [heq, norm_mul]
      exact mul_le_mul (hM₁ k) (hM₂ (k + n)) (norm_nonneg _) (by positivity)
  intro U hU ⟨y₀, hy₀U⟩
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hU y₀ hy₀U
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hy₀_sum : Summable (fun k : ℕ ↦ ‖y₀ k‖ ^ p.toReal) := (memℓp_gen_iff hp).mp y₀.2
  have htail0 : Tendsto (fun D : ℕ ↦ ∑' m : ℕ, ‖y₀ (m + D)‖ ^ p.toReal) atTop (𝓝 0) := by
    have hsplit : ∀ D : ℕ, ∑' m : ℕ, ‖y₀ (m + D)‖ ^ p.toReal =
        (∑' k : ℕ, ‖y₀ k‖ ^ p.toReal) - ∑ k ∈ Finset.range D, ‖y₀ k‖ ^ p.toReal := fun D ↦ by
      linarith [hy₀_sum.sum_add_tsum_nat_add D]
    simp_rw [hsplit]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖y₀ k‖ ^ p.toReal)).sub hy₀_sum.hasSum.tendsto_sum_nat
  obtain ⟨D, hD_lt⟩ := (htail0.eventually (gt_mem_nhds (by positivity :
      0 < (ε / 2) ^ p.toReal))).exists
  have hy_mem : Memℓp (fun k : ℕ ↦ if k < D then y₀ k else 0) p :=
    memℓp_gen <| summable_of_ne_finset_zero (s := Finset.range D) fun k hk ↦ by
      simp [Finset.mem_range.not.mp hk, Real.zero_rpow hp.ne']
  let y : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun k ↦ if k < D then y₀ k else 0, hy_mem⟩
  have hy_zero : ∀ k, ¬ k < D → y k = 0 := fun k hk ↦ by simp [y, hk]
  have hy_dist : ‖y₀ - y‖ ≤ ε / 2 := by
    refine lp.norm_le_of_forall_sum_le hp (by positivity) fun s ↦ ?_
    classical
    let s' := s.filter (fun k ↦ ¬ k < D)
    have hsum_eq : ∑ k ∈ s, ‖(y₀ - y) k‖ ^ p.toReal = ∑ k ∈ s', ‖y₀ k‖ ^ p.toReal := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun k ↦ ¬ k < D)]
      have h2 : ∑ k ∈ s.filter (fun k ↦ ¬ ¬ k < D), ‖(y₀ - y) k‖ ^ p.toReal = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkD : k < D := not_not.mp (Finset.mem_filter.mp hk).2
          have hyk : y k = y₀ k := by simp [y, hkD]
          rw [lp.coeFn_sub, Pi.sub_apply, hyk, sub_self, norm_zero, Real.zero_rpow hp.ne']
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, hy_zero k (Finset.mem_filter.mp hk).2, sub_zero]
    rw [hsum_eq]
    let emb : ℕ ↪ ℕ := ⟨fun m ↦ m + D, add_left_injective D⟩
    have himg : s' = (s'.image (fun k ↦ k - D)).map emb := by
      ext k; simp only [Finset.mem_map, Finset.mem_image, emb, Function.Embedding.coeFn_mk]
      refine ⟨fun hk ↦ ⟨k - D, ⟨k, hk, rfl⟩, Nat.sub_add_cancel (not_lt.mp
        (Finset.mem_filter.mp hk).2)⟩, ?_⟩
      rintro ⟨m, ⟨j, hj, rfl⟩, rfl⟩
      rwa [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hj).2)]
    rw [himg, Finset.sum_map]
    exact (((summable_nat_add_iff D).mpr hy₀_sum).sum_le_tsum
      (s'.image (fun k ↦ k - D)) fun _ _ ↦ by positivity).trans hD_lt.le
  have hball_sub : Metric.ball y ε ⊆ U := fun w hw ↦ hball₀ <| by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    calc ‖w - y₀‖ = ‖(w - y) - (y₀ - y)‖ := by abel_nf
      _ ≤ ‖w - y‖ + ‖y₀ - y‖ := norm_sub_le _ _
      _ < ε + ε / 2 := add_lt_add_of_lt_of_le hw hy_dist
      _ < ε₀ := by dsimp only [ε]; linarith
  have hz_mem : Memℓp (fun k : ℕ ↦ a * (weightProd v k / weightProd u k) * y k) p :=
    memℓp_gen <| summable_of_ne_finset_zero (s := Finset.range D) fun k hk ↦ by
      simp [hy_zero k (Finset.mem_range.not.mp hk), Real.zero_rpow hp.ne']
  let z : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun k ↦ a * (weightProd v k / weightProd u k) * y k, hz_mem⟩
  have hzt_mem : ∀ n : ℕ, Memℓp (fun k : ℕ ↦
      ((∏ j ∈ Finset.range n, u (k + j)) / (∏ j ∈ Finset.range n, v (k + j))) * y k) p :=
    fun n ↦ memℓp_gen <| summable_of_ne_finset_zero (s := Finset.range D) fun k hk ↦ by
      simp [hy_zero k (Finset.mem_range.not.mp hk), Real.zero_rpow hp.ne']
  let zt : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun n ↦
    ⟨fun k ↦ ((∏ j ∈ Finset.range n, u (k + j)) / (∏ j ∈ Finset.range n, v (k + j))) * y k,
      hzt_mem n⟩
  have hzt_tendsto : Tendsto (fun n : ℕ ↦ ‖z - zt n‖) atTop (𝓝 0) := by
    have hsum_decomp : ∀ n : ℕ,
        z - zt n = ∑ k ∈ Finset.range D, lp.single p k ((z - zt n) k) := fun n ↦ by
      ext k; rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hk : k < D
      · rw [Finset.sum_eq_single k
          (fun j _ hj ↦ by simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hj)])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]
        simp [lp.single_apply]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
            have hne : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
            simp [lp.single_apply, Pi.single_eq_of_ne hne],
          lp.coeFn_sub, Pi.sub_apply]
        dsimp only [z, zt]; rw [hy_zero k hk, mul_zero, mul_zero, sub_self]
    have hle_sum : ∀ n : ℕ, ‖z - zt n‖ ≤
        ∑ k ∈ Finset.range D, ‖(a - weightProd u (k + n) / weightProd v (k + n)) *
          (weightProd v k / weightProd u k) * y k‖ := fun n ↦ by
      rw [hsum_decomp n]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [lp.norm_single hp_pos]; refine le_of_eq (congrArg norm ?_)
      dsimp only [z, zt, lp.coeFn_sub, Pi.sub_apply]
      rw [hu.prod_range_add_eq_div k n, hv.prod_range_add_eq_div k n]
      have := hu.weightProd_ne_zero k; have := hv.weightProd_ne_zero k
      have := hu.weightProd_ne_zero (k + n); have := hv.weightProd_ne_zero (k + n); field_simp
    have hsum0 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range D,
        ‖(a - weightProd u (k + n) / weightProd v (k + n)) *
          (weightProd v k / weightProd u k) * y k‖) atTop (𝓝 0) :=
      tendsto_sum_range_zero fun k _ ↦ by
        have hk_lim0 : Tendsto (fun n : ℕ ↦ a - weightProd u (n + k) / weightProd v (n + k))
            atTop (𝓝 0) := by
          simpa only [sub_self, Function.comp_def] using
            (tendsto_const_nhds (x := a)).sub (hlim.comp (tendsto_add_atTop_nat k))
        have hk_lim : Tendsto (fun n : ℕ ↦ a - weightProd u (k + n) / weightProd v (k + n))
            atTop (𝓝 0) :=
          hk_lim0.congr fun n ↦ by rw [Nat.add_comm]
        simpa only [zero_mul, norm_zero] using
          ((hk_lim.mul_const (weightProd v k / weightProd u k)).mul_const (y k)).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle_sum hsum0
  have hev_zt : ∀ᶠ n : ℕ in atTop, K * ‖z - zt n‖ < ε / 2 :=
    (by simpa only [mul_zero] using hzt_tendsto.const_mul K :
      Tendsto (fun n ↦ K * ‖z - zt n‖) atTop (𝓝 0)).eventually (gt_mem_nhds (half_pos hε_pos))
  have hBv_bound : ∀ n : ℕ, ‖(Bv ^ n) x - y‖ ≤ K * ‖(Bu ^ n) x - zt n‖ := fun n ↦ by
    refine lp.norm_le_of_forall_sum_le hp (mul_nonneg hK_pos.le (norm_nonneg _)) fun s ↦ ?_
    calc ∑ k ∈ s, ‖((Bv ^ n) x - y) k‖ ^ p.toReal
        ≤ ∑ k ∈ s, (K ^ p.toReal * ‖((Bu ^ n) x - zt n) k‖ ^ p.toReal) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hpt : ((Bv ^ n) x - y) k =
                ((∏ j ∈ Finset.range n, v (k + j)) / (∏ j ∈ Finset.range n, u (k + j))) *
                  (((Bu ^ n) x - zt n) k) := by
              simp only [Bu, Bv, zt, lp.coeFn_sub, Pi.sub_apply, weightedShiftCLM_pow_apply]
              have hu_prod : (∏ j ∈ Finset.range n, u (k + j)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun j _ ↦ hu.ne_zero (k + j)
              have hv_prod : (∏ j ∈ Finset.range n, v (k + j)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun j _ ↦ hv.ne_zero (k + j)
              field_simp
            rw [hpt, norm_mul, ← Real.mul_rpow hK_pos.le (norm_nonneg _)]
            exact Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_right (hblock_le k n) (norm_nonneg _)) hp.le
      _ = K ^ p.toReal * ∑ k ∈ s, ‖((Bu ^ n) x - zt n) k‖ ^ p.toReal :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (K * ‖(Bu ^ n) x - zt n‖) ^ p.toReal := by
          rw [Real.mul_rpow hK_pos.le (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp _ _) (by positivity)
  have hret_pos := hx (Metric.ball z (ε / (2 * K))) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (by positivity))
  refine hret_pos.of_eventually_mem (hev_zt.mono fun n hn_zt hn_Bu ↦ ?_)
  rw [returnSet_clm_eq] at hn_Bu ⊢
  dsimp only [Set.mem_ofPred_eq] at hn_Bu ⊢
  refine hball_sub ?_
  rw [Metric.mem_ball, dist_eq_norm] at hn_Bu ⊢
  have htri : ‖(Bu ^ n) x - zt n‖ ≤ ‖(Bu ^ n) x - z‖ + ‖z - zt n‖ :=
    calc ‖(Bu ^ n) x - zt n‖ = ‖((Bu ^ n) x - z) + (z - zt n)‖ := by abel_nf
      _ ≤ ‖(Bu ^ n) x - z‖ + ‖z - zt n‖ := norm_add_le _ _
  have hK_mul : K * (ε / (2 * K)) = ε / 2 := by have := hK_pos.ne'; field_simp
  calc ‖(Bv ^ n) x - y‖ ≤ K * ‖(Bu ^ n) x - zt n‖ := hBv_bound n
    _ ≤ K * ‖(Bu ^ n) x - z‖ + K * ‖z - zt n‖ := by nlinarith
    _ < K * (ε / (2 * K)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hn_Bu hK_pos) hn_zt
    _ = ε := by rw [hK_mul]; ring

/-- **Charpentier–Menet Proposition (Section 6.3)**: if
$u_0 \cdots u_{n-1} / (v_0 \cdots v_{n-1}) \to a \in \mathbb{K} \setminus \{0\}$, then
`weightedShiftCLM u hu` and `weightedShiftCLM v hv` share identical frequently hypercyclic
vectors on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$). -/
theorem isFrequentlyHypercyclicVector_weightedShiftCLM_iff_of_tendsto {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v) {a : 𝕜} (ha : a ≠ 0)
    (hlim : Tendsto (fun n : ℕ ↦ weightProd u n / weightProd v n) atTop (𝓝 a))
    (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) u hu)) x ↔
      IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) v hv)) x := by
  have hlim_inv : Tendsto (fun n : ℕ ↦ weightProd v n / weightProd u n) atTop (𝓝 a⁻¹) :=
    (hlim.inv₀ ha).congr fun n ↦ by simp [inv_div]
  exact ⟨isFrequentlyHypercyclicVector_weightedShiftCLM_of_tendsto hp_top hu hv ha hlim,
    isFrequentlyHypercyclicVector_weightedShiftCLM_of_tendsto hp_top hv hu (inv_ne_zero ha)
      hlim_inv⟩

/-- Set-equality form of the **Charpentier–Menet Proposition (Section 6.3)** under frequent
hypercyclicity of `weightedShiftCLM u hu` and `weightedShiftCLM v hv`. -/
theorem frequentlyHypercyclicVectors_eq_of_tendsto {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hv : IsWeightSeq v)
    (_hBu : IsFrequentlyHypercyclic (⇑(weightedShiftCLM (p := p) u hu)))
    (_hBv : IsFrequentlyHypercyclic (⇑(weightedShiftCLM (p := p) v hv)))
    {a : 𝕜} (ha : a ≠ 0)
    (hlim : Tendsto (fun n : ℕ ↦ weightProd u n / weightProd v n) atTop (𝓝 a)) :
    {x : lp (fun _ : ℕ ↦ 𝕜) p |
        IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) u hu)) x} =
      {x : lp (fun _ : ℕ ↦ 𝕜) p |
        IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) v hv)) x} := by
  ext x; exact isFrequentlyHypercyclicVector_weightedShiftCLM_iff_of_tendsto hp_top hu hv ha hlim x

end FrequentHypercyclicity

/-! ### 3. Section 6.4: Using Shepp's Theorem (`Shepp`) -/

section SheppTransfer

private lemma measurable_log_norm {𝕜 : Type*} [RCLike 𝕜] :
    Measurable (fun t : 𝕜 ↦ Real.log ‖t‖) :=
  Real.measurable_log.comp continuous_norm.measurable

private lemma map_log_norm_inv_mul_eq_translateMeasure {𝕜 : Type*} [RCLike 𝕜]
    {μ₀ : Measure 𝕜} (hz : μ₀ {0} = 0) {c : 𝕜} (hc : c ≠ 0) :
    (μ₀.map (fun t ↦ c⁻¹ * t)).map (fun t ↦ Real.log ‖t‖) =
      translateMeasure (μ₀.map (fun t ↦ Real.log ‖t‖)) (Real.log ‖c‖) := by
  rw [translateMeasure_def, Measure.map_map measurable_log_norm (by fun_prop),
    Measure.map_map (measurable_sub_const' _) measurable_log_norm]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ t ∂μ₀, t ≠ 0 := by rw [ae_iff]; simpa using hz
  filter_upwards [hae] with t ht
  dsimp only [Function.comp_apply]
  rw [norm_mul, norm_inv, Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hc))
    (norm_ne_zero_iff.mpr ht), Real.log_inv]; ring

private lemma not_mutuallySingular_of_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ μ₂ : Measure X} {f : X → Y} (hf : Measurable f) (hns : ¬ (μ₁ ⟂ₘ μ₂)) :
    ¬ (μ₁.map f ⟂ₘ μ₂.map f) := by
  rintro ⟨S, hS_meas, hS₁, hS₂⟩
  rw [Measure.map_apply hf hS_meas] at hS₁; rw [Measure.map_apply hf hS_meas.compl] at hS₂
  exact hns ⟨f ⁻¹' S, hS_meas.preimage hf, hS₁, hS₂⟩

private lemma not_mutuallySingular_log_pushforward {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hz_u : ν_u 0 {0} = 0) (hz_v : ν_v 0 {0} = 0)
    (hns : ¬ (Measure.infinitePi ν_u ⟂ₘ Measure.infinitePi ν_v)) :
    ¬ (Measure.infinitePi (fun _ : ℕ ↦ (ν_u 0).map (fun t ↦ Real.log ‖t‖)) ⟂ₘ
        translateMeasure
          (Measure.infinitePi (fun _ : ℕ ↦ (ν_v 0).map (fun t ↦ Real.log ‖t‖)))
          (fun n ↦ Real.log ‖weightProd v n‖ - Real.log ‖weightProd u n‖)) := by
  let L : (ℕ → 𝕜) → (ℕ → ℝ) := fun x n ↦ Real.log ‖x n‖
  have hL_meas : Measurable L :=
    measurable_pi_iff.mpr fun n ↦ measurable_log_norm.comp (measurable_pi_apply n)
  have hfac_u := (measurePreserving_weightedShiftSeq_infinitePi_iff hu).mp hmp_u
  have hfac_v := (measurePreserving_weightedShiftSeq_infinitePi_iff hv).mp hmp_v
  have hmap_u : (Measure.infinitePi ν_u).map L =
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ (ν_u 0).map (fun t ↦ Real.log ‖t‖)))
        (fun n ↦ Real.log ‖weightProd u n‖) := by
    change (Measure.infinitePi ν_u).map (fun x n ↦ Real.log ‖x n‖) = _
    rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_log_norm, translateMeasure_infinitePi]
    congr 1; ext n
    rw [hfac_u n, map_log_norm_inv_mul_eq_translateMeasure hz_u
      (weightProd_ne_zero fun k _ ↦ hu k)]
  have hmap_v : (Measure.infinitePi ν_v).map L =
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ (ν_v 0).map (fun t ↦ Real.log ‖t‖)))
        (fun n ↦ Real.log ‖weightProd v n‖) := by
    change (Measure.infinitePi ν_v).map (fun x n ↦ Real.log ‖x n‖) = _
    rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_log_norm, translateMeasure_infinitePi]
    congr 1; ext n
    rw [hfac_v n, map_log_norm_inv_mul_eq_translateMeasure hz_v
      (weightProd_ne_zero fun k _ ↦ hv k)]
  have hns_L := not_mutuallySingular_of_map hL_meas hns
  rw [hmap_u, hmap_v] at hns_L
  have htr := (not_mutuallySingular_translateMeasure_iff _ _
    (fun n ↦ -Real.log ‖weightProd u n‖)).mp hns_L
  rwa [translateMeasure_add, show (fun n ↦ Real.log ‖weightProd u n‖) +
      (fun n ↦ -Real.log ‖weightProd u n‖) = 0 from funext fun n ↦ add_neg_cancel _,
    translateMeasure_zero, translateMeasure_add] at htr

private lemma summable_one_sub_sq_of_summable_log_sq {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlog : Summable (fun n ↦ (Real.log (r n)) ^ 2)) :
    Summable (fun n ↦ (1 - r n) ^ 2) := by
  have hlim_abs : Tendsto (fun n ↦ |Real.log (r n)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hlog.tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim_abs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine (summable_nat_add_iff N₀).mp <|
    (((summable_nat_add_iff N₀).mpr hlog).mul_left 4).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun m ↦ ?_
  let u := Real.log (r (m + N₀))
  have h_abs := abs_lt.mp (hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  have hr_exp : r (m + N₀) = Real.exp u := (Real.exp_log (hr (m + N₀))).symm
  have hlow : 1 - Real.exp u ≤ 2 * |u| := by
    linarith [Real.add_one_le_exp u, neg_abs_le u, abs_nonneg u]
  have h1mu_pos : 0 < 1 - u := by linarith
  have hexp_inv : 1 - u ≤ (Real.exp u)⁻¹ := by
    simpa only [Real.exp_neg, neg_add_eq_sub, sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-u)
  have hexp_le : Real.exp u ≤ (1 - u)⁻¹ :=
    (le_inv_comm₀ h1mu_pos (Real.exp_pos u)).mp hexp_inv
  have hhigh : Real.exp u - 1 ≤ 2 * |u| := by
    have h1 : (1 - u)⁻¹ - 1 = u / (1 - u) := by have := h1mu_pos.ne'; field_simp; ring
    have h2 : u / (1 - u) ≤ 2 * |u| :=
      (div_le_iff₀ h1mu_pos).mpr (by nlinarith [le_abs_self u, abs_nonneg u])
    linarith
  have habs_le : |1 - Real.exp u| ≤ 2 * |u| := abs_le.mpr ⟨by linarith, hlow⟩
  calc (1 - r (m + N₀)) ^ 2 = |1 - Real.exp u| ^ 2 := by rw [hr_exp, sq_abs]
    _ ≤ (2 * |u|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ = 4 * u ^ 2 := by rw [mul_pow, sq_abs]; ring

/-- **Theorem `Shepp` (1)** (logarithmic series form): under the hypotheses of Theorem `Shepp` (1),
$\sum_{n=0}^\infty (\log \|a^{-1} \lambda_{n+1}\|)^2 < \infty$. -/
theorem summable_log_norm_mul_weightProd_div_sq_of_map {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hz_u : ν_u 0 {0} = 0) (hz_v : ν_v 0 {0} = 0)
    (hns : ¬ (Measure.infinitePi ν_u ⟂ₘ Measure.infinitePi ν_v)) {a : 𝕜} (ha : a ≠ 0)
    (hscale : ∀ A : Set 𝕜, MeasurableSet A → ν_v 0 A = ν_u 0 ((fun t ↦ a * t) '' A)) :
    Summable (fun n : ℕ ↦
      (Real.log ‖a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))‖) ^ 2) := by
  have hns_log := not_mutuallySingular_log_pushforward hu hv hmp_u hmp_v hz_u hz_v hns
  have hν_eq : ν_v 0 = (ν_u 0).map (fun t ↦ a⁻¹ * t) := by
    ext A hA; rw [hscale A hA, Measure.map_apply (by fun_prop) hA]
    congr 1; ext t; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨s, hs, hts⟩ ↦ hts ▸ (inv_mul_cancel_left₀ ha s).symm ▸ hs,
      fun ht ↦ ⟨a⁻¹ * t, ht, mul_inv_cancel_left₀ ha t⟩⟩
  rw [hν_eq, map_log_norm_inv_mul_eq_translateMeasure hz_u ha, ← translateMeasure_infinitePi,
    translateMeasure_add] at hns_log
  have hshepp := summable_sq_of_not_mutuallySingular_translate_infinitePi hns_log
  have hcongr : Summable (fun n : ℕ ↦
      (Real.log ‖a⁻¹ * (weightProd u n / weightProd v n)‖) ^ 2) :=
    hshepp.congr fun n ↦ by
      have hup : weightProd u n ≠ 0 := weightProd_ne_zero fun k _ ↦ hu k
      have hvp : weightProd v n ≠ 0 := weightProd_ne_zero fun k _ ↦ hv k
      rw [norm_mul, norm_inv, norm_div,
        Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr ha))
          (div_ne_zero (norm_ne_zero_iff.mpr hup) (norm_ne_zero_iff.mpr hvp)),
        Real.log_inv, Real.log_div (norm_ne_zero_iff.mpr hup) (norm_ne_zero_iff.mpr hvp)]
      simp only [Pi.add_apply]; ring
  exact (summable_nat_add_iff 1).mpr hcongr

/-- **Theorem `Shepp` (1)**: if $\bigotimes_{n \ge 0} \nu_{u,n}$ and
$\bigotimes_{n \ge 0} \nu_{v,n}$ are non-orthogonal shift-invariant product probability measures on
$\mathbb{K}^{\mathbb{N}}$ not charging $\{0\}$ at $n = 0$, and $\nu_{v,0}(A) = \nu_{u,0}(a A)$ for
all Borel sets $A \subseteq \mathbb{K}$ with $a \ne 0$, then
$\sum_{n=0}^\infty (1 - \|a^{-1} (u_0 \cdots u_n / (v_0 \cdots v_n))\|)^2 < \infty$. -/
theorem summable_one_sub_norm_mul_weightProd_div_sq_of_map {𝕜 : Type*} [RCLike 𝕜]
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hz_u : ν_u 0 {0} = 0) (hz_v : ν_v 0 {0} = 0)
    (hns : ¬ (Measure.infinitePi ν_u ⟂ₘ Measure.infinitePi ν_v)) {a : 𝕜} (ha : a ≠ 0)
    (hscale : ∀ A : Set 𝕜, MeasurableSet A → ν_v 0 A = ν_u 0 ((fun t ↦ a * t) '' A)) :
    Summable (fun n : ℕ ↦
      (1 - ‖a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))‖) ^ 2) :=
  summable_one_sub_sq_of_summable_log_sq
    (fun _ ↦ norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero ha)
      (div_ne_zero (weightProd_ne_zero fun k _ ↦ hu k) (weightProd_ne_zero fun k _ ↦ hv k))))
    (summable_log_norm_mul_weightProd_div_sq_of_map hu hv hmp_u hmp_v hz_u hz_v hns ha hscale)

/-- Equivalence between integrability of $t \mapsto (\log \|t\|)^2$ on $\mathbb{K} \setminus \{0\}$
and on all of $\mathbb{K}$ (since $\log \|0\| = \log 0 = 0$). -/
theorem integrable_log_norm_sq_restrict_compl_zero_iff {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure 𝕜) :
    Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) (μ.restrict ({0} : Set 𝕜)ᶜ) ↔
      Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) μ := by
  rw [← IntegrableOn, ← integrable_indicator_iff (measurableSet_singleton (0 : 𝕜)).compl]
  refine integrable_congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t = 0
  · subst ht; simp
  · exact indicator_of_mem ht _

/-- **Theorem `Shepp` (2)**: if $\bigotimes_{n \ge 0} \nu_{u,n}$ and
$\bigotimes_{n \ge 0} \nu_{v,n}$ are non-orthogonal shift-invariant product probability measures on
$\mathbb{K}^{\mathbb{N}}$ not charging $\{0\}$ at $n = 0$ with finite logarithmic second moments on
$\mathbb{K} \setminus \{0\}$, then there exists $a \in \mathbb{K} \setminus \{0\}$ such that
$\sum_{n=0}^\infty (1 - \|a^{-1} (u_0 \cdots u_n / (v_0 \cdots v_n))\|)^2 < \infty$. -/
theorem exists_summable_one_sub_norm_mul_weightProd_div_sq_of_log_sq_integrable
    {𝕜 : Type*} [RCLike 𝕜] {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {ν_u ν_v : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (ν_u n)]
    [∀ n, IsProbabilityMeasure (ν_v n)]
    (hmp_u : MeasurePreserving (weightedShiftSeq u)
      (Measure.infinitePi ν_u) (Measure.infinitePi ν_u))
    (hmp_v : MeasurePreserving (weightedShiftSeq v)
      (Measure.infinitePi ν_v) (Measure.infinitePi ν_v))
    (hz_u : ν_u 0 {0} = 0) (hz_v : ν_v 0 {0} = 0)
    (hns : ¬ (Measure.infinitePi ν_u ⟂ₘ Measure.infinitePi ν_v))
    (hint_u : Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) ((ν_u 0).restrict ({0} : Set 𝕜)ᶜ))
    (hint_v : Integrable (fun t : 𝕜 ↦ (Real.log ‖t‖) ^ 2) ((ν_v 0).restrict ({0} : Set 𝕜)ᶜ)) :
    ∃ a : 𝕜, a ≠ 0 ∧ Summable (fun n : ℕ ↦
      (1 - ‖a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))‖) ^ 2) := by
  have hns_log := not_mutuallySingular_log_pushforward hu hv hmp_u hmp_v hz_u hz_v hns
  rw [integrable_log_norm_sq_restrict_compl_zero_iff] at hint_u hint_v
  have hm2_u : Integrable (fun x : ℝ ↦ x ^ 2) ((ν_u 0).map (fun t ↦ Real.log ‖t‖)) :=
    (integrable_map_measure (by fun_prop) measurable_log_norm.aemeasurable).mpr hint_u
  have hm2_v : Integrable (fun x : ℝ ↦ x ^ 2) ((ν_v 0).map (fun t ↦ Real.log ‖t‖)) :=
    (integrable_map_measure (by fun_prop) measurable_log_norm.aemeasurable).mpr hint_v
  obtain ⟨c, hc_sum⟩ :=
    exists_summable_sub_sq_of_not_mutuallySingular_translate_infinitePi hm2_u hm2_v hns_log
  let a : 𝕜 := (Real.exp (-c) : 𝕜)
  have ha_ne : a ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.exp_pos (-c)).ne'
  have ha_norm : ‖a‖ = Real.exp (-c) := by
    dsimp only [a]; rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos (-c))]
  have hcongr : Summable (fun n : ℕ ↦
      (Real.log ‖a⁻¹ * (weightProd u n / weightProd v n)‖) ^ 2) :=
    hc_sum.congr fun n ↦ by
      have hup : weightProd u n ≠ 0 := weightProd_ne_zero fun k _ ↦ hu k
      have hvp : weightProd v n ≠ 0 := weightProd_ne_zero fun k _ ↦ hv k
      rw [norm_mul, norm_inv, norm_div,
        Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr ha_ne))
          (div_ne_zero (norm_ne_zero_iff.mpr hup) (norm_ne_zero_iff.mpr hvp)),
        Real.log_inv, ha_norm, Real.log_exp,
        Real.log_div (norm_ne_zero_iff.mpr hup) (norm_ne_zero_iff.mpr hvp)]
      ring
  exact ⟨a, ha_ne, summable_one_sub_sq_of_summable_log_sq
    (fun _ ↦ norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero ha_ne)
      (div_ne_zero (weightProd_ne_zero fun k _ ↦ hu k) (weightProd_ne_zero fun k _ ↦ hv k))))
    ((summable_nat_add_iff 1).mpr hcongr)⟩

end SheppTransfer

end Papers.arxiv_2312_13920
