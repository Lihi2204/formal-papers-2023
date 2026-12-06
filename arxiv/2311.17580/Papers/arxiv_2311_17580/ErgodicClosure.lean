module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Ergodic.AmenableDecomposition
public import Papers.arxiv_2311_17580.ScalingEntropy

/-!
# Essential Faithfulness, Countable Product Actions, and Ergodic Closure of the Gap

This module defines essentially faithful measure-preserving group actions (`IsEssentiallyFaithful`),
proves that the countable product action on `(ℕ → X, Measure.infinitePi fun _ : ℕ ↦ μ)` is
essentially free and preserves scaling entropy (`scalingEntropy_pi_nat_eq`), and deduces
Proposition 7 (`hasScalingEntropyGap_of_ergodic_essentiallyFree`): a scaling entropy growth gap
lower bound established on ergodic essentially free p.m.p. actions extends to all essentially
faithful p.m.p. actions on standard Borel probability spaces.

## Main declarations

- `IsEssentiallyFaithful`, `isEssentiallyFaithful_def`, `isEssentiallyFaithful_iff`,
  `IsEssentiallyFree.isEssentiallyFaithful`: essential faithfulness of group actions and
  implication from essential freeness.
- `measurableConstSMul_pi_nat`, `smulInvariantMeasure_pi_nat`,
  `IsEssentiallyFaithful.isEssentiallyFree_pi_nat`: measurability, measure preservation, and
  essential freeness of the coordinatewise power action on
  `(ℕ → X, Measure.infinitePi fun _ : ℕ ↦ μ)`.
- `scalingEntropy_pi_nat_eq`: invariance of `scalingEntropy` under countable product powers.
- `hasScalingEntropyGap_of_ergodic_essentiallyFree`,
  `hasScalingEntropyGap_iff_ergodic_essentiallyFree`: reduction of the scaling entropy growth
  gap from essentially faithful actions to ergodic essentially free actions via countable powers
  and ergodic decomposition.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1.2 (`lines 253–264`):
  - Equivalent gap characterization via ergodic essentially faithful actions (lines 253–254):
    `hasScalingEntropyGap_iff_ergodic_essentiallyFree`.
  - Proposition 7 (lines 256–264):
    `IsEssentiallyFaithful.isEssentiallyFree_pi_nat`, `scalingEntropy_pi_nat_eq`,
    `hasScalingEntropyGap_of_ergodic_essentiallyFree`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2311_17580

/-! ### Essentially faithful actions and countable product powers -/

section EssentiallyFaithfulAndPowers

/-- An action of a group `G` on a measurable space `(X, μ)` is **essentially faithful** if for every
non-identity element `g ≠ 1`, the set `(MulAction.fixedBy X g)ᶜ` of points moved by `g` has
strictly positive `μ`-measure. -/
@[mk_iff]
class IsEssentiallyFaithful (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) : Prop where
  /-- Every non-identity group element moves a set of strictly positive `μ`-measure. -/
  measure_compl_fixedBy_pos : ∀ g : G, g ≠ 1 → 0 < μ (MulAction.fixedBy X g)ᶜ

attribute [local grind =] isEssentiallyFaithful_iff

/-- Definitional characterization of `IsEssentiallyFaithful`. -/
theorem isEssentiallyFaithful_def (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) :
    IsEssentiallyFaithful G X μ = (∀ g : G, g ≠ 1 → 0 < μ (MulAction.fixedBy X g)ᶜ) :=
  propext (isEssentiallyFaithful_iff G X μ)

/-- Every essentially free action on a nonzero measure space is essentially faithful. -/
theorem IsEssentiallyFree.isEssentiallyFaithful {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] {μ : Measure X} [NeZero μ] [MulAction.IsEssentiallyFree G X μ] :
    IsEssentiallyFaithful G X μ := by
  refine ⟨fun g hg ↦ ?_⟩
  have hsub : MulAction.fixedBy X g ⊆ {x : X | MulAction.stabilizer G x = ⊥}ᶜ := fun x hx hbot ↦
    hg (Subgroup.mem_bot.mp (hbot ▸ (hx : g ∈ MulAction.stabilizer G x)))
  have hfix0 : μ (MulAction.fixedBy X g) = 0 :=
    measure_mono_null hsub MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero
  have huniv : μ Set.univ ≤ μ (MulAction.fixedBy X g) + μ (MulAction.fixedBy X g)ᶜ := by
    simpa only [Set.union_compl_self] using
      measure_union_le (MulAction.fixedBy X g) (MulAction.fixedBy X g)ᶜ
  rw [hfix0, zero_add] at huniv
  by_contra h0
  rw [nonpos_iff_eq_zero.mp (not_lt.mp h0)] at huniv
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp (le_antisymm huniv zero_le))

/-- Coordinatewise action of a group `G` on `ℕ → X` preserves measurability of translations. -/
theorem measurableConstSMul_pi_nat (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] :
    MeasurableConstSMul G (ℕ → X) where
  measurable_const_smul g :=
    Measurable.of_eval fun n ↦ (measurable_const_smul g).comp (measurable_pi_apply n)

/-- Coordinatewise action of a group `G` on `ℕ → X` preserves the countable product measure
`Measure.infinitePi fun _ : ℕ ↦ μ`. -/
theorem smulInvariantMeasure_pi_nat (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] :
    SMulInvariantMeasure G (ℕ → X) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have _ : MeasurableConstSMul G (ℕ → X) := measurableConstSMul_pi_nat G X
  let μN : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmap : ∀ g : G, μN.map (g • ·) = μN := fun g ↦ by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s E hE ↦ ?_
    rw [Measure.map_apply (measurable_const_smul g)
      (MeasurableSet.pi s.countable_toSet fun _ _ ↦ hE _)]
    have hpre : (g • ·) ⁻¹' (Set.pi (s : Set ℕ) E) =
        Set.pi (s : Set ℕ) (fun i ↦ (g • ·) ⁻¹' (E i)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Pi.smul_apply]
    rw [hpre, Measure.infinitePi_pi _ fun i _ ↦ (measurable_const_smul g) (hE i)]
    exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_smul μ g (E i)
  exact ⟨fun g s hs ↦ by rw [← Measure.map_apply (measurable_const_smul g) hs, hmap g]⟩

/-- If a countable group `G` acts measurably and essentially faithfully on a probability space
`(X, μ)` with measurable diagonal, then the coordinatewise power action on
`(ℕ → X, Measure.infinitePi fun _ : ℕ ↦ μ)` is essentially free. -/
theorem IsEssentiallyFaithful.isEssentiallyFree_pi_nat {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MeasurableEq X] [MulAction G X] [MeasurableConstSMul G X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hfaith : IsEssentiallyFaithful G X μ) :
    MulAction.IsEssentiallyFree G (ℕ → X) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  rw [MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  intro g hg
  let F : Set X := MulAction.fixedBy X g
  have hF_meas : MeasurableSet F := measurableSet_eq_fun (measurable_const_smul g) measurable_id
  have hpos_compl : 0 < μ Fᶜ := hfaith.measure_compl_fixedBy_pos g hg
  have hsum : μ F + μ Fᶜ = 1 := by rw [measure_add_measure_compl hF_meas, measure_univ]
  have hF_lt_one : μ F < 1 := by
    by_contra hge; push Not at hge
    have hlt : (1 : ℝ≥0∞) < 1 + μ Fᶜ := ENNReal.lt_add_right ENNReal.one_ne_top hpos_compl.ne'
    rw [le_antisymm prob_le_one hge] at hsum; rw [hsum] at hlt; exact lt_irrefl 1 hlt
  let r : ℝ := (μ F).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
    (by simpa [r, ENNReal.ofReal_toReal (measure_ne_top μ F)] using hF_lt_one)
  let μN : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hle_N : ∀ N : ℕ, μN (MulAction.fixedBy (ℕ → X) g) ≤ ENNReal.ofReal (r ^ N) := fun N ↦ by
    have hsub : MulAction.fixedBy (ℕ → X) g ⊆ Set.pi (Finset.range N : Set ℕ) (fun _ ↦ F) :=
      fun y hy n _ ↦ congrFun (MulAction.mem_fixedBy.mp hy) n
    refine (measure_mono hsub).trans ?_
    rw [Measure.infinitePi_pi _ fun _ _ ↦ hF_meas]
    simp only [Finset.prod_const, Finset.card_range]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ F), ← ENNReal.ofReal_pow hr0]
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (r ^ N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  exact le_antisymm (ge_of_tendsto' htend hle_N) zero_le

end EssentiallyFaithfulAndPowers

/-! ### Scaling entropy of countable product actions -/

section CountablePowerScalingEntropy

/-- The `[0, 1]`-bounded infinite-product metric
`ρ̃ y z = ∑' n : ℕ, (1 / 2) ^ (n + 1) * stdBorelMetric X (y n) (z n)` on `ℕ → X`. -/
private noncomputable def piNatMetric (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (y z : ℕ → X) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * stdBorelMetric X (y n) (z n)

private lemma hasSum_half_pow_succ : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  convert (by simpa [one_div] using hasSum_geometric_two :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2).mul_left (1 / 2 : ℝ) using 1
  · ext n; ring
  · norm_num

private lemma summable_piNatMetric_term (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (y z : ℕ → X) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * stdBorelMetric X (y n) (z n)) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (stdBorelMetric_nonneg X _ _))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (stdBorelMetric_le_one X _ _))
    hasSum_half_pow_succ.summable

private lemma piNatMetric_nonneg (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (y z : ℕ → X) : 0 ≤ piNatMetric X y z :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (stdBorelMetric_nonneg X _ _)

private lemma piNatMetric_le_one (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (y z : ℕ → X) : piNatMetric X y z ≤ 1 :=
  ((summable_piNatMetric_term X y z).tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (stdBorelMetric_le_one X _ _))
    hasSum_half_pow_succ.summable).trans_eq hasSum_half_pow_succ.tsum_eq

private lemma piNatMetric_sub_finset_range_le (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] (M : ℕ) (y z : ℕ → X) :
    piNatMetric X y z ≤
      (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * stdBorelMetric X (y n) (z n)) +
        (1 / 2 : ℝ) ^ M := by
  rw [piNatMetric, ← (summable_piNatMetric_term X y z).sum_add_tsum_nat_add M, add_le_add_iff_left]
  have htail_geom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + M + 1)) ((1 / 2 : ℝ) ^ M) := by
    convert hasSum_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ M) using 1 <;> (try ext k) <;> ring
  exact (((summable_nat_add_iff M).mpr (summable_piNatMetric_term X y z)).tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (stdBorelMetric_le_one X _ _))
    htail_geom.summable).trans_eq htail_geom.tsum_eq

private lemma isMeasurableSemimetric_piNatMetric (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] :
    IsMeasurableSemimetric (piNatMetric X) := by
  rw [isMeasurableSemimetric_iff]
  refine ⟨piNatMetric_nonneg X, fun y ↦ by simp [piNatMetric],
    fun y z ↦ by simp [piNatMetric, stdBorelMetric_symm], fun y w z ↦ ?_, ?_⟩
  · have htri : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * stdBorelMetric X (y n) (z n) ≤
        (1 / 2 : ℝ) ^ (n + 1) * stdBorelMetric X (y n) (w n) +
          (1 / 2 : ℝ) ^ (n + 1) * stdBorelMetric X (w n) (z n) := fun n ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((isMeasurableSemimetric_stdBorelMetric X).triangle (y n) (w n) (z n)) (by positivity)
    exact ((summable_piNatMetric_term X y z).tsum_le_tsum htri
      ((summable_piNatMetric_term X y w).add (summable_piNatMetric_term X w z))).trans_eq
      ((summable_piNatMetric_term X y w).tsum_add (summable_piNatMetric_term X w z))
  · let term : ℕ → (ℕ → X) × (ℕ → X) → ℝ := fun n p ↦
      (1 / 2 : ℝ) ^ (n + 1) * Function.uncurry (stdBorelMetric X) (p.1 n, p.2 n)
    have hterm_meas : ∀ n : ℕ, Measurable (term n) := fun n ↦
      measurable_const.mul ((isMeasurableSemimetric_stdBorelMetric X).measurable_uncurry.comp
        (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)))
    exact measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ hterm_meas n)
      (tendsto_pi_nhds.mpr fun p ↦
        (summable_piNatMetric_term X p.1 p.2).hasSum.tendsto_sum_nat)

private lemma isSummableSemimetric_piNatMetric {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsSummableSemimetric (Measure.infinitePi fun _ : ℕ ↦ μ) (piNatMetric X) :=
  (isMeasurableSemimetric_piNatMetric X).isSummableSemimetric_of_le (piNatMetric_le_one X)

private lemma isGeneratingSemimetric_piNatMetric (G : Type*) {X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] (μ : Measure X) :
    IsGeneratingSemimetric (G := G) (Measure.infinitePi fun _ : ℕ ↦ μ) (piNatMetric X) := by
  rw [isGeneratingSemimetric_iff]
  refine ⟨isMeasurableSemimetric_piNatMetric X, Set.univ, MeasurableSet.univ, by simp, ?_⟩
  intro y _ z _ hyz
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hyz
  refine ⟨1, ?_⟩
  simp only [one_smul]
  exact (mul_pos (by positivity) (stdBorelMetric_pos_iff.mpr hn)).trans_le
    ((summable_piNatMetric_term X y z).le_tsum n fun _ _ ↦
      mul_nonneg (by positivity) (stdBorelMetric_nonneg X _ _))

/-- Pullback of an `ε`-entropy cover along a measure-preserving measurable map. -/
private lemma isEpsEntropyCover_comp_of_measurePreserving {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω} {μ : Measure X}
    {f : Ω → X} (hf : MeasurePreserving f ν μ) (ω : X → X → ℝ) {ε : ℝ} {k : ℕ}
    (hcov : IsEpsEntropyCover μ ω ε k) :
    IsEpsEntropyCover ν (fun y z ↦ ω (f y) (f z)) ε k := by
  obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
  refine isEpsEntropyCover_iff.mpr ⟨hk, f ⁻¹' X₀, fun i ↦ f ⁻¹' P i, hf.measurable hX₀,
    fun i ↦ hf.measurable (hP i), ?_, ?_, fun i ↦ ?_⟩
  · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
  · rwa [hf.measure_preimage hX₀.nullMeasurableSet]
  · exact (semimetricDiam_comp ω f (f ⁻¹' P i)).trans_lt
      ((semimetricDiam_mono (Set.image_preimage_subset f (P i))).trans_lt (hdiam i))

private lemma isAdmissibleSemimetric_comp_of_measurePreserving {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {ν : Measure Ω} {μ : Measure X}
    {f : Ω → X} (hf : MeasurePreserving f ν μ) {ω : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ω) :
    IsAdmissibleSemimetric ν (fun y z ↦ ω (f y) (f z)) := by
  rw [isAdmissibleSemimetric_iff]
  refine ⟨hadm.isMeasurableSemimetric.comp hf.measurable, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := hadm.exists_isEpsEntropyCover hε
  exact ⟨k, isEpsEntropyCover_comp_of_measurePreserving hf ω hk⟩

private lemma isAdmissibleSemimetric_finset_range_half_pow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ω : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ω) (M : ℕ) :
    IsAdmissibleSemimetric (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun y z : ℕ → X ↦ ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * ω (y n) (z n)) := by
  let μN : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ μ
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · have hzero : (fun y z : ℕ → X ↦ ∑ n ∈ Finset.range 0, (1 / 2 : ℝ) ^ (n + 1) * ω (y n) (z n)) =
        fun _ _ ↦ 0 := by ext y z; simp
    rw [hzero]
    exact ((isAdmissibleSemimetric_comp_of_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0) hadm).const_mul le_rfl).of_le
      IsMeasurableSemimetric.zero fun _ _ ↦ by simp
  · let ρfin : Fin M → (ℕ → X) → (ℕ → X) → ℝ := fun i y z ↦
      (M : ℝ) * ((1 / 2 : ℝ) ^ (i.1 + 1) * ω (y i.1) (z i.1))
    have hadm_fin : ∀ i : Fin M, IsAdmissibleSemimetric μN (ρfin i) := fun i ↦
      ((isAdmissibleSemimetric_comp_of_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1) hadm).const_mul
        (by positivity)).const_mul (Nat.cast_nonneg M)
    have heq_avg : (fun y z ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ρfin i y z) =
        fun y z ↦ ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * ω (y n) (z n) := by
      ext y z
      simp only [ρfin, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ (k + 1) * ω (y k) (z k)) M,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne'), one_mul]
    exact heq_avg ▸ IsAdmissibleSemimetric.fin_avg hM_pos hadm_fin

private lemma isAdmissibleSemimetric_piNatMetric {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsAdmissibleSemimetric (Measure.infinitePi fun _ : ℕ ↦ μ) (piNatMetric X) := by
  let μN : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ μ
  rw [isAdmissibleSemimetric_iff]
  refine ⟨isMeasurableSemimetric_piNatMetric X, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨k, hcovM⟩ :=
    (isAdmissibleSemimetric_finset_range_half_pow μ (isAdmissibleSemimetric_stdBorelMetric μ) M
      ).exists_isEpsEntropyCover (half_pos hε)
  refine ⟨k, hcovM.of_perturbation (δ₁ := (1 / 2 : ℝ) ^ M) (ε := ε / 2) (ε' := ε)
    MeasurableSet.univ (le_refl 0) zero_lt_one (by positivity) (by simp)
    (fun y _ z _ ↦ ?_) (by linarith) (by linarith)⟩
  simpa only [one_mul] using piNatMetric_sub_finset_range_le X M y z

/-- Prepending a head coordinate `consNat x w : ℕ → X` preserves
`μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)`. -/
private def consNat {X : Type*} (x : X) (w : ℕ → X) : ℕ → X
  | 0 => x
  | n + 1 => w n

private lemma measurePreserving_consNat {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : X × (ℕ → X) ↦ consNat p.1 p.2)
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let f : X × (ℕ → X) → (ℕ → X) := fun p ↦ consNat p.1 p.2
  have hf_meas : Measurable f := Measurable.of_eval fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨hf_meas, Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s E hE ↦ ?_⟩
  rw [Measure.map_apply hf_meas (MeasurableSet.pi s.countable_toSet fun _ _ ↦ hE _)]
  let s' : Finset ℕ := (s.erase 0).image Nat.pred
  let E' : ℕ → Set X := fun k ↦ E (k + 1)
  have hE'_meas : ∀ k ∈ s', MeasurableSet (E' k) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hsucc : n.pred + 1 = n := Nat.succ_pred_eq_of_ne_zero hn0
    dsimp only [E']; rw [hsucc]; exact hE n
  have hprod_s' : (∏ k ∈ s', μ (E' k)) = ∏ n ∈ s.erase 0, μ (E n) := by
    rw [Finset.prod_image fun a ha b hb hab ↦ by
      have ha0 := (Finset.mem_erase.mp ha).1; have hb0 := (Finset.mem_erase.mp hb).1
      rcases a with _ | a <;> rcases b with _ | b <;> simp_all]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hn0 := (Finset.mem_erase.mp hn).1
    have hsucc : n.pred + 1 = n := Nat.succ_pred_eq_of_ne_zero hn0
    dsimp only [E']; rw [hsucc]
  have hw_mem : ∀ (x : X) (w : ℕ → X),
      w ∈ Set.pi (s' : Set ℕ) E' ↔ ∀ n ∈ s, n ≠ 0 → consNat x w n ∈ E n := fun x w ↦ by
    simp only [Set.mem_pi, Finset.mem_coe, s', Finset.mem_image, Finset.mem_erase, E']
    refine ⟨fun hw n hns hn0 ↦ ?_, ?_⟩
    · rcases n with _ | k
      · exact absurd rfl hn0
      · exact hw k ⟨k + 1, ⟨Nat.succ_ne_zero k, hns⟩, rfl⟩
    · rintro hw _ ⟨n, ⟨hn0, hns⟩, rfl⟩
      rcases n with _ | k
      · exact absurd rfl hn0
      · exact hw (k + 1) hns hn0
  by_cases h0 : 0 ∈ s
  · have hpre : f ⁻¹' (Set.pi (s : Set ℕ) E) = E 0 ×ˢ Set.pi (s' : Set ℕ) E' := by
      ext ⟨x, w⟩
      simp only [f, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hw_mem x w]
      refine ⟨fun h ↦ ⟨h 0 h0, fun n hns _ ↦ h n hns⟩, fun ⟨hx0, hw⟩ n hns ↦ ?_⟩
      cases n with
      | zero => exact hx0
      | succ k => exact hw _ hns (by simp)
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ hE'_meas, hprod_s',
      ← Finset.mul_prod_erase s (fun i ↦ μ (E i)) h0]
  · have hpre : f ⁻¹' (Set.pi (s : Set ℕ) E) = Set.univ ×ˢ Set.pi (s' : Set ℕ) E' := by
      ext ⟨x, w⟩
      simp only [f, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        true_and, hw_mem x w]
      exact ⟨fun h n hns _ ↦ h n hns, fun hw n hns ↦ by
        cases n with | zero => exact absurd hns h0 | succ k => exact hw _ hns (by simp)⟩
    rw [hpre, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ hE'_meas,
      hprod_s', Finset.erase_eq_of_notMem h0]

/-- `epsEntropy` on `(ℕ → X, Measure.infinitePi fun _ : ℕ ↦ μ)` of a single-coordinate pullback
`(y, z) ↦ ω (y k) (z k)` coincides with `epsEntropy μ ω`. -/
private lemma epsEntropy_pi_nat_eval_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ω : X → X → ℝ) (k : ℕ) (ε : ℝ) :
    epsEntropy (Measure.infinitePi fun _ : ℕ ↦ μ) (fun y z : ℕ → X ↦ ω (y k) (z k)) ε =
      epsEntropy μ ω ε := by
  let μN : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ μ
  have h0_eq : epsEntropy μN (fun y z : ℕ → X ↦ ω (y 0) (z 0)) ε = epsEntropy μ ω ε := by
    have hiff : ∀ m : ℕ,
        IsEpsEntropyCover μN (fun y z : ℕ → X ↦ ω (y 0) (z 0)) ε m ↔
          IsEpsEntropyCover μ ω ε m := fun m ↦ by
      refine ⟨fun hcov ↦ ?_,
        isEpsEntropyCover_comp_of_measurePreserving
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0) ω⟩
      obtain ⟨hm, Y₀, P, hY₀, hP, huniv, hμY₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
      have hmp := measurePreserving_consNat μ
      have hlint : ∫⁻ w : ℕ → X, μ ((fun x : X ↦ consNat x w) ⁻¹' Y₀) ∂μN = μN Y₀ := by
        rw [← hmp.measure_preimage hY₀.nullMeasurableSet,
          Measure.prod_apply_symm (hmp.measurable hY₀)]
        rfl
      have hex_w : ∃ w₀ : ℕ → X,
          μ ((fun x : X ↦ consNat x w₀) ⁻¹' Y₀) < ENNReal.ofReal ε := by
        by_contra hnone; push Not at hnone
        have hconst : ENNReal.ofReal ε = ∫⁻ _ : ℕ → X, ENNReal.ofReal ε ∂μN := by simp
        exact hμY₀.not_ge (hconst.trans_le ((lintegral_mono hnone).trans_eq hlint))
      obtain ⟨w₀, hw₀⟩ := hex_w
      let ι : X → (ℕ → X) := fun x ↦ consNat x w₀
      have hι_meas : Measurable ι :=
        hmp.measurable.comp (measurable_id.prodMk measurable_const)
      refine isEpsEntropyCover_iff.mpr ⟨hm, ι ⁻¹' Y₀, fun i ↦ ι ⁻¹' P i, hι_meas hY₀,
        fun i ↦ hι_meas (hP i), ?_, hw₀, fun i ↦ ?_⟩
      · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
      · exact ((semimetricDiam_comp (fun y z : ℕ → X ↦ ω (y 0) (z 0)) ι (ι ⁻¹' P i)).trans_lt
          ((semimetricDiam_mono (Set.image_preimage_subset _ _)).trans_lt (hdiam i)))
    have hmin : minEpsEntropyCover μN (fun y z : ℕ → X ↦ ω (y 0) (z 0)) ε =
        minEpsEntropyCover μ ω ε := by
      by_cases hex : ∃ m : ℕ, IsEpsEntropyCover μ ω ε m
      · obtain ⟨m₀, hm₀⟩ := hex
        have hex' : ∃ m : ℕ, IsEpsEntropyCover μN (fun y z : ℕ → X ↦ ω (y 0) (z 0)) ε m :=
          ⟨m₀, (hiff m₀).mpr hm₀⟩
        exact le_antisymm
          (minEpsEntropyCover_le ((hiff _).mpr (isEpsEntropyCover_minEpsEntropyCover ⟨m₀, hm₀⟩)))
          (minEpsEntropyCover_le ((hiff _).mp (isEpsEntropyCover_minEpsEntropyCover hex')))
      · have hex' : ¬ ∃ m : ℕ, IsEpsEntropyCover μN (fun y z : ℕ → X ↦ ω (y 0) (z 0)) ε m :=
          fun ⟨m, hm⟩ ↦ hex ⟨m, (hiff m).mp hm⟩
        classical
        simp only [minEpsEntropyCover_def, hex, hex', ↓reduceDIte]
    simp [epsEntropy_def, hmin]
  let e : (ℕ → X) ≃ᵐ (ℕ → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ X) (Equiv.swap 0 k)
  have he_mp : MeasurePreserving e μN μN :=
    ⟨e.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ) (Equiv.swap 0 k)⟩
  let ω₀ : (ℕ → X) → (ℕ → X) → ℝ := fun u v ↦ ω (u 0) (v 0)
  have he_apply : ∀ y : ℕ → X, e y 0 = y k := fun y ↦ by
    simpa [e, MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ : ℕ ↦ X) (Equiv.swap 0 k) y k
  have hfun_eq : (fun y z : ℕ → X ↦ ω₀ (e y) (e z)) = fun y z : ℕ → X ↦ ω (y k) (z k) := by
    ext y z; simp only [ω₀, he_apply]
  rw [← hfun_eq, epsEntropy_pullback_eq e he_mp ω₀ ε, h0_eq]

/-- The scaling entropy of the countable product action on
`(ℕ → X, Measure.infinitePi fun _ : ℕ ↦ μ)` coincides with the scaling entropy of the base
action on `(X, μ)`. -/
theorem scalingEntropy_pi_nat_eq {G X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) :
    scalingEntropy G (Measure.infinitePi fun _ : ℕ ↦ μ) F = scalingEntropy G μ F := by
  have _ : MeasurableConstSMul G (ℕ → X) := measurableConstSMul_pi_nat G X
  have _ : SMulInvariantMeasure G (ℕ → X) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    smulInvariantMeasure_pi_nat G X μ
  let μN : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ μ
  let d : X → X → ℝ := stdBorelMetric X
  let ρ : (ℕ → X) → (ℕ → X) → ℝ := piNatMetric X
  have hd_adm : IsAdmissibleSemimetric μ d := isAdmissibleSemimetric_stdBorelMetric μ
  have hρ_adm : IsAdmissibleSemimetric μN ρ := isAdmissibleSemimetric_piNatMetric μ
  rw [scalingEntropy_eq_scalingClassOf μN hF (isSummableSemimetric_piNatMetric μ) hρ_adm
      (isGeneratingSemimetric_piNatMetric G μ),
    scalingEntropy_def, scalingClassOf_eq_scalingClassOf_iff, scalingEquiv_iff]
  have havg_fin : ∀ (S : Finset G) (M : ℕ) (y z : ℕ → X),
      groupAvgSemimetric S
          (fun u v ↦ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * d (u k) (v k)) y z =
        ∑ k ∈ Finset.range M,
          (1 / 2 : ℝ) ^ (k + 1) * groupAvgSemimetric S d (y k) (z k) := fun S M y z ↦ by
    simp only [groupAvgSemimetric_def, Pi.smul_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, mul_left_comm]
  have havg_trunc : ∀ {S : Finset G} (hS : S.Nonempty) (M : ℕ) (y z : ℕ → X),
      groupAvgSemimetric S ρ y z ≤
        (∑ k ∈ Finset.range M,
          (1 / 2 : ℝ) ^ (k + 1) * groupAvgSemimetric S d (y k) (z k)) +
          (1 / 2 : ℝ) ^ M := fun {S} hS M y z ↦ by
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    rw [← havg_fin S M y z]; simp only [groupAvgSemimetric_def]
    calc (S.card : ℝ)⁻¹ * ∑ g ∈ S, ρ (g • y) (g • z)
      _ ≤ (S.card : ℝ)⁻¹ * ∑ g ∈ S,
            ((∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * d ((g • y) k) ((g • z) k)) +
              (1 / 2 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦
          piNatMetric_sub_finset_range_le X M (g • y) (g • z)) (inv_nonneg.mpr hS_pos.le)
      _ = (S.card : ℝ)⁻¹ * ∑ g ∈ S,
            (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * d ((g • y) k) ((g • z) k)) +
          (1 / 2 : ℝ) ^ M := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc,
          inv_mul_cancel₀ hS_pos.ne', one_mul]
  refine ⟨?_, ?_⟩
  · -- Upper bound: `Φ_ρ(μN) ≾ Φ_d(μ)`
    rw [scalingDominates_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds (half_pos hε))).exists
    let M : ℕ := max M₀ 1
    have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right M₀ 1)
    have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hpowM : (1 / 2 : ℝ) ^ M < ε / 2 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left M₀ 1)).trans_lt hM₀
    let δ₀ : ℝ := min (ε / (4 * (M : ℝ))) (1 / 2)
    let δ : ℝ := δ₀ ^ 2
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_one : δ < 1 := by have : δ₀ ≤ 1 / 2 := min_le_right _ _; nlinarith
    have h2sqrt : 2 * Real.sqrt δ ≤ ε / (2 * (M : ℝ)) := by
      rw [Real.sqrt_sq hδ₀_pos.le]
      have h1 : δ₀ ≤ ε / (4 * (M : ℝ)) := min_le_left _ _
      calc 2 * δ₀ ≤ 2 * (ε / (4 * (M : ℝ))) := by linarith
        _ = ε / (2 * (M : ℝ)) := by field_simp [hM_real_pos.ne']; ring
    have hδ_le_quarter : δ ≤ ε / (4 * (M : ℝ)) := by
      have h1 : δ₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
      exact (by nlinarith : δ ≤ δ₀).trans (min_le_left _ _)
    refine ⟨δ, hδ_pos, seqDominates_iff.mpr
      ⟨2 * (M : ℝ), by positivity, Eventually.of_forall fun n ↦ ?_⟩⟩
    rw [scalingEntropyFun_apply, scalingEntropyFun_apply]
    let ωn : X → X → ℝ := groupAvgSemimetric (F n) d
    have hωn_adm : IsAdmissibleSemimetric μ ωn := hd_adm.groupAvgSemimetric (F n)
    by_cases hent_pos : 0 < epsEntropy μ ωn δ
    · let ρM : (ℕ → X) → (ℕ → X) → ℝ := fun y z ↦
        ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * d (y k) (z k)
      have hρM_adm : IsAdmissibleSemimetric μN ρM :=
        isAdmissibleSemimetric_finset_range_half_pow μ hd_adm M
      have htrunc_step : epsEntropy μN (groupAvgSemimetric (F n) ρ) ε ≤
          epsEntropy μN (groupAvgSemimetric (F n) ρM) (ε / 2) := by
        refine epsEntropy_le_of_perturbation (hρ_adm.groupAvgSemimetric (F n))
          (hρM_adm.groupAvgSemimetric (F n)) MeasurableSet.univ (le_refl 0) zero_lt_one
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M) (half_pos hε) (by simp)
          (fun y _ z _ ↦ ?_) (by linarith) (by linarith)
        simpa only [one_mul, ← havg_fin (F n) M y z] using havg_trunc (hF.1 n) M y z
      let σ : Fin M → (ℕ → X) → (ℕ → X) → ℝ := fun i y z ↦ ωn (y i.1) (z i.1)
      have hσ_adm : ∀ i : Fin M, IsAdmissibleSemimetric μN (σ i) := fun i ↦
        isAdmissibleSemimetric_comp_of_measurePreserving
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1) hωn_adm
      have hσ_le : ∀ i : Fin M, ∀ᵐ p ∂(μN.prod μN), σ i p.1 p.2 ≤ 1 := fun _ ↦
        Eventually.of_forall fun _ ↦ groupAvgSemimetric_le_one (F n) (stdBorelMetric_le_one X) _ _
      have havg_step : epsEntropy μN (groupAvgSemimetric (F n) ρM) (ε / 2) ≤
          epsEntropy μN (fun y z ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, σ i y z) (2 * Real.sqrt δ) := by
        have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
        have hmul_le : (M : ℝ) * (2 * Real.sqrt δ) ≤ ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left h2sqrt hM_real_pos.le
          have h2 : (M : ℝ) * (ε / (2 * (M : ℝ))) = ε / 2 := by field_simp [hM_real_pos.ne']
          linarith
        refine epsEntropy_le_of_perturbation (hρM_adm.groupAvgSemimetric (F n))
          (IsAdmissibleSemimetric.fin_avg hM_pos hσ_adm) (ε' := ε / 2) MeasurableSet.univ
          (le_refl 0) hM_real_pos (le_refl 0)
          (mul_pos zero_lt_two (Real.sqrt_pos.mpr hδ_pos)) (by simp)
          (fun y _ z _ ↦ ?_) (by linarith) (by nlinarith)
        have hcancel : (M : ℝ) * ((M : ℝ)⁻¹ * ∑ i : Fin M, σ i y z) =
            ∑ k ∈ Finset.range M, ωn (y k) (z k) := by
          rw [← mul_assoc, mul_inv_cancel₀ hM_real_pos.ne', one_mul]
          exact Fin.sum_univ_eq_sum_range (fun k ↦ ωn (y k) (z k)) M
        rw [hcancel, add_zero, havg_fin (F n) M y z]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hω_nn : 0 ≤ ωn (y k) (z k) :=
          groupAvgSemimetric_nonneg (F n) (stdBorelMetric_nonneg X) (y k) (z k)
        nlinarith
      have hent_i : ∀ i : Fin M, epsEntropy μN (σ i) δ = epsEntropy μ ωn δ := fun i ↦
        epsEntropy_pi_nat_eval_eq μ ωn i.1 δ
      have hpz := epsEntropy_two_mul_sqrt_avg_le_two_mul_sum μN hM_pos σ hσ_adm hσ_le
        ⟨hδ_pos, hδ_lt_one⟩ (fun i ↦ (hent_i i).symm ▸ hent_pos)
      have hsum_eq : 2 * ∑ i : Fin M, epsEntropy μN (σ i) δ =
          2 * (M : ℝ) * epsEntropy μ ωn δ := by simp [hent_i]; ring
      exact htrunc_step.trans (havg_step.trans (hpz.trans_eq hsum_eq))
    · -- Degenerate case `epsEntropy μ ωn δ = 0`: `minEpsEntropyCover μ ωn δ = 1`
      have hzero : epsEntropy μ ωn δ = 0 :=
        le_antisymm (not_lt.mp hent_pos) (epsEntropy_nonneg μ ωn δ)
      have hmin1 : minEpsEntropyCover μ ωn δ = 1 := by
        have hpos_m := minEpsEntropyCover_pos (hωn_adm.exists_isEpsEntropyCover hδ_pos)
        by_contra hne1
        have h2m : 2 ≤ minEpsEntropyCover μ ωn δ := by omega
        have hpos' : 0 < epsEntropy μ ωn δ := by
          rw [epsEntropy_def]
          exact Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by norm_num) h2m))
        linarith
      obtain ⟨_, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp
        (hmin1 ▸ isEpsEntropyCover_minEpsEntropyCover (hωn_adm.exists_isEpsEntropyCover hδ_pos))
      have hU0 : (⋃ j : Fin 1, P j) = P 0 := by ext x; simp
      rw [hU0] at huniv
      let Y₀ : Set (ℕ → X) := ⋃ k ∈ Finset.range M, (Function.eval k) ⁻¹' X₀
      let Q₀ : Set (ℕ → X) := ⋂ k ∈ Finset.range M, (Function.eval k) ⁻¹' (P 0)
      have hcov_ρ : IsEpsEntropyCover μN (groupAvgSemimetric (F n) ρ) ε 1 := by
        refine isEpsEntropyCover_iff.mpr ⟨Nat.one_pos, Y₀, fun _ ↦ Q₀,
          MeasurableSet.biUnion (Finset.countable_toSet (Finset.range M)) fun k _ ↦
            measurable_pi_apply k hX₀,
          fun _ ↦ MeasurableSet.biInter (Finset.countable_toSet (Finset.range M)) fun k _ ↦
            measurable_pi_apply k (hP 0), ?_, ?_, fun _ ↦ ?_⟩
        · refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
          by_cases hyY₀ : y ∈ Y₀
          · exact Or.inl hyY₀
          · refine Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩)
            have hxk : y k ∉ X₀ := fun hm ↦ hyY₀ (Set.mem_biUnion hk (by simpa using hm))
            exact (huniv ▸ Set.mem_univ (y k) : y k ∈ X₀ ∪ P 0).resolve_left hxk
        · have hMδ_lt : (M : ℝ) * δ < ε := by
            have h1 := mul_le_mul_of_nonneg_left hδ_le_quarter hM_real_pos.le
            have h2 : (M : ℝ) * (ε / (4 * (M : ℝ))) = ε / 4 := by field_simp [hM_real_pos.ne']
            linarith
          have hfin_sum :
              (∑ _k ∈ Finset.range M, μ X₀) < ∑ _k ∈ Finset.range M, ENNReal.ofReal δ := by
            rw [← ENNReal.toReal_lt_toReal
                  (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ X₀)
                  (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top),
                ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ X₀),
                ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
            exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hM_pos.ne')
              fun _ _ ↦ (ENNReal.toReal_lt_toReal (measure_ne_top μ X₀) ENNReal.ofReal_ne_top).mpr
                hμX₀
          calc μN Y₀ ≤ ∑ k ∈ Finset.range M, μN ((Function.eval k) ⁻¹' X₀) :=
                measure_biUnion_finset_le _ _
            _ = ∑ _k ∈ Finset.range M, μ X₀ := Finset.sum_congr rfl fun k _ ↦
                (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).measure_preimage
                  hX₀.nullMeasurableSet
            _ < ∑ _k ∈ Finset.range M, ENNReal.ofReal δ := hfin_sum
            _ = ENNReal.ofReal ((M : ℝ) * δ) := by simp [ENNReal.ofReal_mul hM_real_pos.le]
            _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hMδ_lt
        · have hδ_pow_lt : δ + (1 / 2 : ℝ) ^ M < ε := by
            have h1 : δ ≤ ε / 4 := hδ_le_quarter.trans
              (div_le_div_of_nonneg_left hε.le (by positivity)
                (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM_pos]))
            linarith
          refine semimetricDiam_lt_ofReal_of_forall_le hε hδ_pow_lt fun y hy z hz ↦ ?_
          have hcoord_le : ∀ k ∈ Finset.range M, ωn (y k) (z k) ≤ δ := fun k hk ↦
            (lt_of_semimetricDiam_lt_ofReal (hdiam 0)
              (Set.mem_iInter₂.mp hy k hk) (Set.mem_iInter₂.mp hz k hk)).le
          have hsum_le : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * ωn (y k) (z k) ≤ δ := by
            refine (Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left (hcoord_le k hk) (by positivity)).trans ?_
            rw [← Finset.sum_mul]
            exact (mul_le_mul_of_nonneg_right
              ((Summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)
                hasSum_half_pow_succ.summable).trans_eq hasSum_half_pow_succ.tsum_eq)
              hδ_pos.le).trans_eq (one_mul δ)
          exact (havg_trunc (hF.1 n) M y z).trans (add_le_add_left hsum_le _)
      have hmin_ρ : minEpsEntropyCover μN (groupAvgSemimetric (F n) ρ) ε = 1 :=
        Nat.le_antisymm (minEpsEntropyCover_le hcov_ρ) (minEpsEntropyCover_pos ⟨1, hcov_ρ⟩)
      rw [epsEntropy_def, hmin_ρ, Nat.cast_one, Real.logb_one]
      exact mul_nonneg (by positivity) (epsEntropy_nonneg μ ωn δ)
  · -- Lower bound: `Φ_d(μ) ≾ Φ_ρ(μN)` via 0-th coordinate projection `Function.eval 0`
    rw [scalingDominates_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, seqDominates_iff.mpr
      ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩⟩
    rw [one_mul, scalingEntropyFun_apply, scalingEntropyFun_apply,
      ← epsEntropy_pi_nat_eval_eq μ (groupAvgSemimetric (F n) d) 0 ε]
    let ωn : X → X → ℝ := groupAvgSemimetric (F n) d
    refine epsEntropy_le_of_perturbation
      (isAdmissibleSemimetric_comp_of_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0) (hd_adm.groupAvgSemimetric (F n)))
      (hρ_adm.groupAvgSemimetric (F n)) (δ₁ := 0) (ε := ε / 2) (ε' := ε) MeasurableSet.univ
      (le_refl 0) (by norm_num : (0 : ℝ) < 2) (le_refl 0) (half_pos hε)
      (by simp) (fun y _ z _ ↦ ?_) (by linarith) (by linarith)
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
    have hterm0 : ∀ g : G, (1 / 2 : ℝ) * d (g • y 0) (g • z 0) ≤ ρ (g • y) (g • z) := fun g ↦ by
      dsimp only [d, ρ, piNatMetric]
      simpa [Pi.smul_apply] using
        (summable_piNatMetric_term X (g • y) (g • z)).le_tsum 0 fun _ _ ↦
          mul_nonneg (by positivity) (stdBorelMetric_nonneg X _ _)
    have hsum_le : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ((1 / 2 : ℝ) * d (g • y 0) (g • z 0)) ≤
        groupAvgSemimetric (F n) ρ y z := by
      rw [groupAvgSemimetric_apply]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hterm0 g)
        (inv_nonneg.mpr hFn_pos.le)
    have heq0 : ωn (y 0) (z 0) =
        2 * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ((1 / 2 : ℝ) * d (g • y 0) (g • z 0))) := by
      simp only [ωn, groupAvgSemimetric_def, ← Finset.mul_sum]; ring
    linarith

end CountablePowerScalingEntropy

/-! ### Proposition 7: Ergodic decomposition and reduction to ergodic essentially free actions -/

section ErgodicClosureProp7

/-- Universe-lowering equivalence from any standard Borel probability space `(X : Type u, μ)` with
an essentially free p.m.p. `G`-action to a subtype `Y : Type` of `ℝ`. -/
private lemma exists_typeZero_isEssentiallyFree_scalingEntropy_eq
    {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : Measure Y)
      (_ : IsProbabilityMeasure ν) (_ : MulAction G Y) (_ : MeasurableConstSMul G Y)
      (_ : SMulInvariantMeasure G Y ν) (_ : MulAction.IsEssentiallyFree G Y ν),
      scalingEntropy G μ F = scalingEntropy G ν F := by
  let emb := measurableEmbedding_embeddingReal X
  let Y : Set ℝ := Set.range (embeddingReal X)
  have hY_meas : MeasurableSet Y := emb.measurableSet_range
  have hY_sb : StandardBorelSpace Y := hY_meas.standardBorel
  let e₀ : X ≃ Y := Equiv.ofInjective (embeddingReal X) emb.injective
  let e : X ≃ᵐ Y :=
    { toEquiv := e₀
      measurable_toFun := emb.measurable.subtype_mk
      measurable_invFun := fun s hs ↦ by
        have himg : (e₀.symm ⁻¹' s) = Subtype.val ⁻¹' (embeddingReal X '' s) := by
          ext ⟨y, x, rfl⟩
          simp only [Set.mem_preimage, Set.mem_image]
          refine ⟨fun hx ↦ ⟨e₀.symm ⟨embeddingReal X x, ⟨x, rfl⟩⟩, hx,
              congrArg Subtype.val (e₀.apply_symm_apply _)⟩, fun ⟨x', hx', hxx'⟩ ↦ ?_⟩
          have heq : (⟨embeddingReal X x, ⟨x, rfl⟩⟩ : Y) = e₀ x' := Subtype.ext hxx'.symm
          rwa [heq, e₀.symm_apply_apply]
        rw [himg]; exact measurable_subtype_coe (emb.measurableSet_image.mpr hs) }
  let instMul : MulAction G Y :=
    { smul := fun g y ↦ e (g • e.symm y)
      one_smul := fun y ↦ by change e ((1 : G) • e.symm y) = y; simp
      mul_smul := fun g h y ↦ by
        change e ((g * h) • e.symm y) = e (g • e.symm (e (h • e.symm y))); simp [mul_smul] }
  let instMeasSMul : MeasurableConstSMul G Y :=
    { measurable_const_smul := fun g ↦
        e.measurable.comp ((measurable_const_smul g).comp e.symm.measurable) }
  let ν : Measure Y := μ.map e
  let instInv : SMulInvariantMeasure G Y ν :=
    { measure_preimage_smul := fun g s hs ↦ by
        rw [Measure.map_apply e.measurable ((measurable_const_smul g) hs),
          Measure.map_apply e.measurable hs]
        have hpre : e ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (e ⁻¹' s) := by
          ext x; change e (g • e.symm (e x)) ∈ s ↔ g • x ∈ e ⁻¹' s; simp
        rw [hpre, measure_preimage_smul] }
  have instFree : MulAction.IsEssentiallyFree G Y ν := by
    have : MeasurableEq Y := inferInstance
    rw [MulAction.isEssentiallyFree_iff]
    have hpre : e ⁻¹' {y : Y | MulAction.stabilizer G y = ⊥}ᶜ =
        {x : X | MulAction.stabilizer G x = ⊥}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Subgroup.eq_bot_iff_forall, MulAction.mem_stabilizer_iff]
      congr! 3 with g
      have hst : (g • e x = e x) ↔ (g • x = x) := by
        change (e (g • e.symm (e x)) = e x) ↔ (g • x = x)
        rw [e.symm_apply_apply, e.injective.eq_iff]
      exact ⟨fun h hg ↦ h (hst.mpr hg), fun h hg ↦ h (hst.mp hg)⟩
    have hcompl_eq : ({y : Y | MulAction.stabilizer G y = ⊥}ᶜ : Set Y) =
        ⋃ g ∈ {g : G | g ≠ 1}, MulAction.fixedBy Y g := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Subgroup.eq_bot_iff_forall,
        MulAction.mem_stabilizer_iff, Set.mem_iUnion, MulAction.mem_fixedBy, exists_prop]
      push Not; exact exists_congr fun _ ↦ and_comm
    have hmeas_compl : MeasurableSet ({y : Y | MulAction.stabilizer G y = ⊥}ᶜ : Set Y) := by
      rw [hcompl_eq]
      exact MeasurableSet.biUnion (Set.to_countable _) fun g _ ↦
        measurableSet_eq_fun (measurable_const_smul g) measurable_id
    rw [Measure.map_apply e.measurable hmeas_compl, hpre]
    exact MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero
  exact ⟨Y, inferInstance, hY_sb, ν, inferInstance, instMul,
    instMeasSMul, instInv, instFree, scalingEntropy_eq_of_measurableEquiv e ⟨e.measurable, rfl⟩
      (fun g x ↦ by change e (g • x) = e (g • e.symm (e x)); simp) hF⟩

/-- On any positive-measure subset `A` of a probability space `(Y, ν)` disintegrated by a Markov
kernel `κ` (`κ ∘ₘ ν = ν`), every `δ`-entropy cover of `(Y, ν, ρ)` with
`δ ≤ min (η / 2) ((ν A).toReal * η / 2)` induces an `η`-entropy cover of `(Y, κ z, ρ)` for at
least one fiber `z ∈ A`. -/
private lemma exists_fiber_epsEntropy_le_of_bind_eq {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel Y Y)
    (hbind : κ ∘ₘ ν = ν) {A : Set Y} (hA : 0 < ν A) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ρ : Y → Y → ℝ}, IsAdmissibleSemimetric ν ρ →
      ∃ z ∈ A, epsEntropy (κ z) ρ η ≤ epsEntropy ν ρ δ := by
  let α : ℝ := (ν A).toReal
  have hα_pos : 0 < α := ENNReal.toReal_pos hA.ne' (measure_ne_top ν A)
  let δ : ℝ := min (η / 2) (α * η / 2)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {ρ} hadm ↦ ?_⟩
  let k : ℕ := minEpsEntropyCover ν ρ δ
  obtain ⟨hk, Y₀, P, hY₀, hP, huniv, hνY₀, hdiam⟩ := isEpsEntropyCover_iff.mp
    (isEpsEntropyCover_minEpsEntropyCover (hadm.exists_isEpsEntropyCover hδ_pos))
  let B : Set Y := {z : Y | ENNReal.ofReal η ≤ κ z Y₀}
  have hmarkov : ENNReal.ofReal η * ν B ≤ ν Y₀ := by
    calc ENNReal.ofReal η * ν B
      _ ≤ ∫⁻ z, κ z Y₀ ∂ν := mul_meas_ge_le_lintegral (κ.measurable_coe hY₀) (ENNReal.ofReal η)
      _ = (κ ∘ₘ ν) Y₀ := (Measure.bind_apply hY₀ κ.aemeasurable).symm
      _ = ν Y₀ := by rw [hbind]
  have hδ_le_prod : δ ≤ α * η := by
    have h1 : δ ≤ α * η / 2 := min_le_right _ _; linarith [mul_pos hα_pos hη]
  have hνY₀_lt : ν Y₀ < ENNReal.ofReal η * ν A := by
    have hprod_eq : ENNReal.ofReal (α * η) = ENNReal.ofReal η * ν A := by
      rw [mul_comm, ENNReal.ofReal_mul hη.le, ENNReal.ofReal_toReal (measure_ne_top ν A)]
    exact hνY₀.trans_le ((ENNReal.ofReal_le_ofReal hδ_le_prod).trans_eq hprod_eq)
  have hB_lt_A : ν B < ν A :=
    (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).mp
      (hmarkov.trans_lt hνY₀_lt)
  obtain ⟨z, hzA, hzB⟩ := Set.not_subset.mp fun hsub ↦ hB_lt_A.not_ge (measure_mono hsub)
  have hcov_z : IsEpsEntropyCover (κ z) ρ η k :=
    isEpsEntropyCover_iff.mpr ⟨hk, Y₀, P, hY₀, hP, huniv, not_le.mp hzB, fun i ↦
      (hdiam i).trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (half_le_self hη.le)))⟩
  refine ⟨z, hzA, ?_⟩
  rw [epsEntropy_def, epsEntropy_def]
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (minEpsEntropyCover_pos ⟨k, hcov_z⟩))
    (Nat.cast_le.mpr (minEpsEntropyCover_le hcov_z))

/-- Proposition 7 in `Type 0` for essentially free actions: ergodic decomposition transfers the
lower bound (and unboundedness) from ergodic essentially free components to `(Y, ν)`. -/
private theorem scalingEntropy_le_of_ergodic_essentiallyFree_typeZero
    {G : Type*} [Group G] [Countable G] (hG : TauCeti.HasFoelnerSets G)
    (F : ℕ → Finset G) {φ : ℕ → ℝ} (hφ : ¬ BddAbove (Set.range φ))
    (hbound : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
      [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ]
      [ErgodicSMul G X μ],
      scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [MulAction G Y] [MeasurableConstSMul G Y]
    [SMulInvariantMeasure G Y ν] [MulAction.IsEssentiallyFree G Y ν] :
    scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G ν F ∧
      ∃ δ > 0, ¬ BddAbove (Set.range fun n ↦ scalingEntropyFun ν F (stdBorelMetric Y) n δ) := by
  obtain ⟨κ, hmarkov, hbind, herg_ae, hfree_ae⟩ :=
    MeasureTheory.exists_ergodicDecomposition_countable_amenable (G := G) ν hG
  have hfree_fib : ∀ᵐ z ∂ν, MulAction.IsEssentiallyFree G Y (κ z) := hfree_ae inferInstance
  let d : Y → Y → ℝ := stdBorelMetric Y
  have hd_adm : IsAdmissibleSemimetric ν d := isAdmissibleSemimetric_stdBorelMetric ν
  let E : ℕ × ℕ × ℕ → Set Y := fun p ↦
    {z : Y | ∀ n ≥ p.2.2,
      φ n ≤ ((p.2.1 + 1 : ℕ) : ℝ) * scalingEntropyFun (κ z) F d n (1 / ((p.1 : ℝ) + 1))}
  have hae_union : ∀ᵐ z ∂ν, z ∈ ⋃ p : ℕ × ℕ × ℕ, E p := by
    filter_upwards [herg_ae, hfree_fib] with z ⟨hinv_z, herg_z⟩ hfree_z
    have hprob_z : IsProbabilityMeasure (κ z) := IsMarkovKernel.isProbabilityMeasure z
    have hlow_z := hbound Y (κ z)
    rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hlow_z
    obtain ⟨δz, hδz_pos, Cz, hCz_pos, hev_z⟩ := by
      simpa only [seqDominates_iff] using hlow_z 1 zero_lt_one
    obtain ⟨Nz, hNz⟩ := eventually_atTop.mp hev_z
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδz_pos
    obtain ⟨K, hK⟩ := exists_nat_ge Cz
    refine Set.mem_iUnion.mpr ⟨(m, K, Nz), fun n hn ↦ ?_⟩
    have hanti := scalingEntropyFun_anti_eps (μ := κ z) F
      (isAdmissibleSemimetric_stdBorelMetric (κ z)) n (by positivity : 0 < 1 / ((m : ℝ) + 1)) hm.le
    have hnonneg : 0 ≤ scalingEntropyFun (κ z) F d n (1 / ((m : ℝ) + 1)) :=
      scalingEntropyFun_nonneg (κ z) F d n _
    have hC_le : Cz ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc φ n ≤ Cz * scalingEntropyFun (κ z) F d n δz := hNz n hn
      _ ≤ Cz * scalingEntropyFun (κ z) F d n (1 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hanti hCz_pos.le
      _ ≤ ((K + 1 : ℕ) : ℝ) * scalingEntropyFun (κ z) F d n (1 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hC_le hnonneg
  have hunion_ne_zero : ν (⋃ p : ℕ × ℕ × ℕ, E p) ≠ 0 := by
    intro h0
    have huniv0 : ν Set.univ = 0 := by
      rw [← Set.union_compl_self (⋃ p : ℕ × ℕ × ℕ, E p)]
      exact measure_union_null h0 (ae_iff.mp hae_union)
    simp at huniv0
  have hex_pos : ∃ p : ℕ × ℕ × ℕ, 0 < ν (E p) := by
    by_contra hnone; push Not at hnone
    exact hunion_ne_zero (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hnone p))
  obtain ⟨⟨m₀, K₀, N₀⟩, hEp_pos⟩ := hex_pos
  let η : ℝ := 1 / ((m₀ : ℝ) + 1)
  obtain ⟨δ, hδ_pos, hfib_δ⟩ :=
    exists_fiber_epsEntropy_le_of_bind_eq ν κ hbind hEp_pos (by positivity : 0 < η)
  have hpointwise : ∀ n ≥ N₀, φ n ≤ ((K₀ + 1 : ℕ) : ℝ) * scalingEntropyFun ν F d n δ := by
    intro n hn
    rw [scalingEntropyFun_apply]
    obtain ⟨z, hzE, hz_ent⟩ := hfib_δ (hd_adm.groupAvgSemimetric (F n))
    have hz_bound : φ n ≤ ((K₀ + 1 : ℕ) : ℝ) * epsEntropy (κ z) (groupAvgSemimetric (F n) d) η := by
      simpa [scalingEntropyFun_apply, η] using hzE n hn
    exact hz_bound.trans (mul_le_mul_of_nonneg_left hz_ent (by positivity))
  refine ⟨?_, δ, hδ_pos, ?_⟩
  · rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff]
    intro _ _
    exact ⟨δ, hδ_pos, seqDominates_iff.mpr
      ⟨((K₀ + 1 : ℕ) : ℝ), by positivity, eventually_atTop.mpr ⟨N₀, hpointwise⟩⟩⟩
  · rintro ⟨B, hB⟩
    obtain ⟨B₀, hB₀⟩ := ((Set.finite_lt_nat N₀).image φ).bddAbove
    refine hφ ⟨max B₀ (((K₀ + 1 : ℕ) : ℝ) * max B 0), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N₀ with hlt | hge
    · exact (hB₀ ⟨n, hlt, rfl⟩).trans (le_max_left _ _)
    · exact ((hpointwise n hge).trans (mul_le_mul_of_nonneg_left
        ((hB ⟨n, rfl⟩).trans (le_max_left B 0)) (by positivity))).trans (le_max_right _ _)

/-- **Proposition 7**: if `G` is a countable amenable group with
Følner sequence `F`, and an unbounded sequence `φ : ℕ → ℝ` satisfies
`scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F` for every ergodic essentially free p.m.p.
action `(X, μ)` of `G` on a standard Borel probability space, then the same lower bound holds for
every essentially faithful p.m.p. action `(X, μ)` on a standard Borel probability space in any
universe. -/
theorem hasScalingEntropyGap_of_ergodic_essentiallyFree {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F)
    {φ : ℕ → ℝ} (hφ : ¬ BddAbove (Set.range φ))
    (hbound : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
      [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ]
      [ErgodicSMul G X μ],
      scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F) :
    ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
      [SMulInvariantMeasure G X μ] [IsEssentiallyFaithful G X μ],
      scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F := by
  intro X _ _ μ _ _ _ _ hfaith
  have _ : MeasurableEq X := inferInstance
  have _ : MeasurableConstSMul G (ℕ → X) := measurableConstSMul_pi_nat G X
  have _ : SMulInvariantMeasure G (ℕ → X) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    smulInvariantMeasure_pi_nat G X μ
  have _ : MulAction.IsEssentiallyFree G (ℕ → X) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    hfaith.isEssentiallyFree_pi_nat
  obtain ⟨Y, _, _, ν, _, _, _, _, _, heq_Y⟩ :=
    exists_typeZero_isEssentiallyFree_scalingEntropy_eq (G := G)
      (Measure.infinitePi fun _ : ℕ ↦ μ) hF
  rw [← scalingEntropy_pi_nat_eq μ hF, heq_Y]
  exact (scalingEntropy_le_of_ergodic_essentiallyFree_typeZero hG F hφ hbound Y ν).1

/-- Equivalent characterization of the scaling entropy growth gap for countable amenable groups
(lines 253–254): `HasScalingEntropyGap G F` holds if and only if there exists an unbounded
sequence `φ : ℕ → ℝ` bounded above by `scalingEntropy G μ F` for every ergodic essentially free
p.m.p. action `(X, μ)` on a standard Borel probability space. -/
theorem hasScalingEntropyGap_iff_ergodic_essentiallyFree {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) :
    HasScalingEntropyGap G F ↔
      ∃ φ : ℕ → ℝ, ¬ BddAbove (Set.range φ) ∧
        ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
          (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
          [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ]
          [ErgodicSMul G X μ],
          scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F := by
  rw [hasScalingEntropyGap_def]
  refine ⟨fun ⟨_, φ, hφ, hbound⟩ ↦ ⟨φ, hφ, fun X _ _ μ _ _ _ _ _ _ ↦ hbound X μ⟩, ?_⟩
  rintro ⟨φ, hφ, hbound⟩
  refine ⟨hF, φ, hφ, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  have _ : IsEssentiallyFaithful G X μ := IsEssentiallyFree.isEssentiallyFaithful
  exact hasScalingEntropyGap_of_ergodic_essentiallyFree hG hF hφ hbound μ

end ErgodicClosureProp7

end Papers.arxiv_2311_17580
