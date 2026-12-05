module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.LowerBoundsFloodingDiameter
public import Papers.arxiv_2311_16088.UpperBoundsAsymptotics

/-!
# Long-Range First-Passage Percolation on the Torus: Main Theorems

This module assembles the two-sided asymptotic upper and lower bounds from
`Papers.«arxiv-2311.16088».UpperBoundsAsymptotics` and
`Papers.«arxiv-2311.16088».LowerBoundsFloodingDiameter` to formalize in Lean 4 with standard Lean
axioms the main convergence-in-probability theorems of Remco van der Hofstad and Bas Lodewijks,
*Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Main 1, 2, 3 scaling theorem (`thrm:fpp`)**: convergence in probability of the rescaled
   typical distance `X_{U,V} R_n / log n →^P 1` (`tendstoInProbability_typical_distance`, plus
   the one-fixed-endpoint strengthening `tendstoInProbability_typical_distance_fixed_left`),
   flooding time `max_{v ∈ T_n^d} X_{u,v} R_n / log n →^P 2`
   (`tendstoInProbability_floodingTime`), diameter `max_{u,v ∈ T_n^d} X_{u,v} R_n / log n →^P 3`
   (`tendstoInProbability_fppDiameter`), and the combined theorem `theorem_fpp`.
2. **Canonical sample-space non-vacuity instantiation**: `tendstoInProbability_canonical_fpp`,
   instantiating all three parts of `theorem_fpp` on `(CanonicalSampleSpace d m, canonicalMeasure
   d m)` for every `1 ≤ d`, `1 ≤ p`, and `0 ≤ α < d`.
3. **Complete-graph specialization (`rem-FPP-complete`, `α = 0`)**:
   `tendstoInProbability_complete_graph_fpp`, specializing `torusRateSum d m p 0` to `n - 1`.

## Main declarations

* `Papers.«arxiv-2311.16088».tendstoInProbability_typical_distance`
* `Papers.«arxiv-2311.16088».tendstoInProbability_typical_distance_fixed_left`
* `Papers.«arxiv-2311.16088».tendstoInProbability_floodingTime`
* `Papers.«arxiv-2311.16088».tendstoInProbability_fppDiameter`
* `Papers.«arxiv-2311.16088».theorem_fpp`
* `Papers.«arxiv-2311.16088».tendstoInProbability_canonical_fpp`
* `Papers.«arxiv-2311.16088».tendstoInProbability_complete_graph_fpp`

## Source correspondence

* Section 1.2 (`sec-main`, Theorem `thrm:fpp`, `typical`, `flooding`, `diameter`):
  `tendstoInProbability_typical_distance`, `tendstoInProbability_floodingTime`,
  `tendstoInProbability_fppDiameter`, `theorem_fpp`, and `tendstoInProbability_canonical_fpp`.
* Section 1.2 (`rem-FPP-complete`, `α = 0`): `tendstoInProbability_complete_graph_fpp`.
* Section 1.3 (`sec-disc-op`), Section 2.4 (`sec-LD-upper-bounds-typical-flooding`), and
  Section 3.1 (`sec-typical`): `tendstoInProbability_typical_distance_fixed_left`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_16088

/-! ### 1. Measurability and Rescaling Helpers -/

private lemma one_le_dim_of_lt_main {d : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    1 ≤ d := by
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt hα₀ hαd
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h ↦ by simp [h] at hd_pos

private lemma log_torusVol_pos_main {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    0 < Real.log ((m ^ d : ℕ) : ℝ) := by
  have h2 : (2 : ℕ) ≤ m ^ d := le_trans hm (Nat.le_self_pow (by omega : d ≠ 0) m)
  exact Real.log_pos (by exact_mod_cast (by omega : 1 < m ^ d))

private lemma measureReal_comp_eq_edgeSpace {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : TorusEdge d m → Ω → ℝ}
    (hE : IsIidRateOneExp P E) {A : Set (TorusEdge d m → ℝ)} (hA : MeasurableSet A) :
    P.real {ω | (fun e ↦ E e ω) ∈ A} = (edgeSpaceMeasure d m).real A := by
  have hlaw := hE.hasLaw_edgeSpaceMeasure
  rw [← hlaw.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA]
  rfl

private lemma aemeasurable_transmissionTime_pair {d m : ℕ} (hm : 2 ≤ m) (p : ℝ≥0∞) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    {U V : Ω → DiscreteTorus d m} (hU : Measurable U) (hV : Measurable V) :
    AEMeasurable (fun ω ↦
      transmissionTime p α (fun e ↦ E e ω) (U ω) (V ω) *
        (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) P := by
  have : NeZero m := ⟨by omega⟩
  have hbase : AEMeasurable (fun ω ↦
      ∑ uv : DiscreteTorus d m × DiscreteTorus d m,
        ((fun ω' ↦ (U ω', V ω')) ⁻¹' {uv}).indicator
          (fun ω' ↦ transmissionTime p α (fun e ↦ E e ω') uv.1 uv.2) ω) P := by
    refine Finset.aemeasurable_fun_sum (M := ℝ)
      (Finset.univ : Finset (DiscreteTorus d m × DiscreteTorus d m)) fun uv _ ↦ ?_
    exact ((measurable_transmissionTime p α uv.1 uv.2).comp_aemeasurable
      hE.hasLaw_edgeSpaceMeasure.aemeasurable).indicator
        ((measurableSet_singleton uv).preimage (hU.prodMk hV))
  refine (hbase.mul_const
    (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))).congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  congr 1
  rw [Finset.sum_eq_single (U ω, V ω)]
  · simp [Set.indicator_of_mem]
  · intro uv _ huv
    exact Set.indicator_of_notMem (by simp [huv.symm]) _
  · simp

private lemma rescaled_ge_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α x c : ℝ) :
    c ≤ x * (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ)) ↔
      c * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤ x := by
  have hlog : 0 < Real.log ((m ^ d : ℕ) : ℝ) := log_torusVol_pos_main hd hm
  have hR : 0 < torusRateSum d m p α := torusRateSum_pos hd hm hp α
  have hq : 0 < torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ) := div_pos hR hlog
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_right h
      (div_pos hlog hR).le
    have hmul' : c * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) ≤
        x * ((torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ)) *
          (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)) := by
      simpa [mul_assoc] using hmul
    rwa [div_mul_div_cancel₀ hlog.ne', div_self hR.ne', mul_one] at hmul'
  · have hmul := mul_le_mul_of_nonneg_right h hq.le
    have hmul' : c * ((Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) ≤
        x * (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ)) := by
      simpa [mul_assoc] using hmul
    rwa [div_mul_div_cancel₀ hR.ne', div_self hlog.ne', mul_one] at hmul'

private lemma rescaled_le_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (α x c : ℝ) :
    x * (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ)) ≤ c ↔
      x ≤ c * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α) := by
  have h := rescaled_ge_iff hd hm hp α (-x) (-c)
  simpa only [neg_mul, neg_le_neg_iff] using h

/-! ### 2. Main Convergence-in-Probability Theorems (`thrm:fpp`) -/

/-- Typical distance convergence in probability (`Theorem thrm:fpp`, `typical`): for `1 ≤ p`,
`0 ≤ α < d`, i.i.d. unit-rate exponential edge variables `E m`, and an independent uniformly random
distinct pair `(U m, V m)`, `X_{U m, V m} R_n / log n → 1` in probability as `m → ∞`. -/
theorem tendstoInProbability_typical_distance {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U V : ∀ m, Ω m → DiscreteTorus d m}
    (hUV : ∀ m : ℕ, 2 ≤ m → IsUniformDistinctPair (P m) (U m) (V m))
    (hind : ∀ m : ℕ, 2 ≤ m →
      IndepFun (fun ω ↦ (U m ω, V m ω)) (fun ω e ↦ E m e ω) (P m)) :
    TendstoInProbabilityConst atTop P
      (fun m ω ↦ transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω) *
        (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 1 := by
  have hd : 1 ≤ d := one_le_dim_of_lt_main hα₀ hαd
  refine tendstoInProbabilityConst_of_upper_lower ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    obtain ⟨hU, hV, _, _⟩ := (isUniformDistinctPair_iff _ _ _).mp (hUV m hm2)
    exact aemeasurable_transmissionTime_pair hm2 p α (hE m hm2) hU hV
  · intro ε hε
    refine (tendsto_prob_random_transmissionTime_ge_one_add hp hα₀ hαd hε hE hUV hind).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_ge_iff hd hm2 hp]
  · intro ε hε
    refine (tendsto_prob_typical_distance_le_one_sub hp hα₀ hαd hε hE hUV hind).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_le_iff hd hm2 hp]

/-- One-fixed-endpoint strengthening of the typical distance limit (`sec-typical`, `sec-disc-op`):
when `U m` is uniformly distributed on `DiscreteTorus d m`, independent of `E m`, and `v m` is an
arbitrary deterministic vertex, `X_{U m, v m} R_n / log n → 1` in probability as `m → ∞`. -/
theorem tendstoInProbability_typical_distance_fixed_left {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U : ∀ m, Ω m → DiscreteTorus d m}
    (hU_meas : ∀ m : ℕ, 2 ≤ m → Measurable (U m))
    (hU_unif : ∀ m : ℕ, 2 ≤ m → ∀ u : DiscreteTorus d m,
      (P m).real {ω | U m ω = u} = ((m ^ d : ℕ) : ℝ)⁻¹)
    (hind : ∀ m : ℕ, 2 ≤ m → IndepFun (U m) (fun ω e ↦ E m e ω) (P m))
    (v : ∀ m, DiscreteTorus d m) :
    TendstoInProbabilityConst atTop P
      (fun m ω ↦ transmissionTime p α (fun e ↦ E m e ω) (U m ω) (v m) *
        (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 1 := by
  have hd : 1 ≤ d := one_le_dim_of_lt_main hα₀ hαd
  refine tendstoInProbabilityConst_of_upper_lower ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    exact aemeasurable_transmissionTime_pair hm2 p α (hE m hm2) (hU_meas m hm2) measurable_const
  · intro ε hε
    obtain ⟨b, hb_lim, hb_ev⟩ := tendsto_mul_prob_transmissionTime_ge_le hp hα₀ hαd
      (k_mult := 0) le_rfl hε
    have hinv_lim : Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by omega : d ≠ 0)))
    have hsum_lim : Tendsto (fun m : ℕ ↦ (((m ^ d : ℕ) : ℝ))⁻¹ + b m) atTop (𝓝 0) := by
      simpa using hinv_lim.add hb_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 2, hb_ev] with m hm2 hm_bd
    have : NeZero m := ⟨by omega⟩
    let t : ℝ := (1 + ε) * (Real.log ((m ^ d : ℕ) : ℝ) / torusRateSum d m p α)
    let g : Ω m → TorusEdge d m → ℝ := fun ω e ↦ E m e ω
    let S : DiscreteTorus d m → Set (Ω m) := fun u ↦
      (U m) ⁻¹' {u} ∩ g ⁻¹' {E₀ | t ≤ transmissionTime p α E₀ u (v m)}
    have hcov : {ω | 1 + ε ≤ transmissionTime p α (g ω) (U m ω) (v m) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))} ⊆
        {ω | U m ω = v m} ∪ ⋃ u ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase (v m), S u := by
      intro ω hω
      rw [Set.mem_ofPred_eq, rescaled_ge_iff hd hm2 hp] at hω
      by_cases huv : U m ω = v m
      · exact Or.inl huv
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨U m ω, Finset.mem_erase.mpr
          ⟨huv, Finset.mem_univ _⟩, rfl, ?_⟩)
        exact hω
    have hdisj : (↑((Finset.univ : Finset (DiscreteTorus d m)).erase (v m)) :
        Set (DiscreteTorus d m)).Pairwise (AEDisjoint (P m) on S) := by
      intro u₁ _ u₂ _ hne
      dsimp [AEDisjoint, Function.onFun]
      have hempty : S u₁ ∩ S u₂ = ∅ := by
        ext ω; simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact hne (h1.symm.trans h2)
      change (P m) (S u₁ ∩ S u₂) = 0
      rw [hempty, measure_empty]
    have hnull_meas : ∀ u ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase (v m),
        NullMeasurableSet (S u) (P m) := fun u _ ↦
      ((measurableSet_singleton u).preimage (hU_meas m hm2)).nullMeasurableSet.inter
        ((hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable.nullMeasurable
          (measurableSet_le measurable_const (measurable_transmissionTime p α u (v m))))
    have hterm : ∀ u ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase (v m),
        (P m).real (S u) ≤ (((m ^ d : ℕ) : ℝ))⁻¹ * b m := fun u hu ↦ by
      have huv : u ≠ v m := (Finset.mem_erase.mp hu).1
      have him := (hind m hm2).measure_inter_preimage_eq_mul {u}
        {E₀ | t ≤ transmissionTime p α E₀ u (v m)} (measurableSet_singleton u)
        (measurableSet_le measurable_const (measurable_transmissionTime p α u (v m)))
      have hcomp : (P m).real {ω | t ≤ transmissionTime p α (g ω) u (v m)} =
          (edgeSpaceMeasure d m).real {E₀ | t ≤ transmissionTime p α E₀ u (v m)} :=
        measureReal_comp_eq_edgeSpace (hE m hm2)
          (measurableSet_le measurable_const (measurable_transmissionTime p α u (v m)))
      have hreal : (P m).real (S u) = (P m).real {ω | U m ω = u} *
          (edgeSpaceMeasure d m).real {E₀ | t ≤ transmissionTime p α E₀ u (v m)} := by
        have hset_u : (U m) ⁻¹' {u} = {ω | U m ω = u} := by ext ω; simp
        have hset_g : (fun ω e ↦ E m e ω) ⁻¹' {E₀ | t ≤ transmissionTime p α E₀ u (v m)} =
            {ω | t ≤ transmissionTime p α (g ω) u (v m)} := rfl
        change (P m).real ((U m) ⁻¹' {u} ∩ g ⁻¹' {E₀ | t ≤ transmissionTime p α E₀ u (v m)}) = _
        rw [measureReal_def, him, ENNReal.toReal_mul, hset_u, hset_g, ← measureReal_def,
          ← measureReal_def, hcomp]
      have hbd := hm_bd u (v m) huv
      rw [Real.rpow_zero, one_mul, ← show (1 : ℝ) + ε = 0 + 1 + ε by ring] at hbd
      rw [hreal, hU_unif m hm2 u]
      exact mul_le_mul_of_nonneg_left hbd (by positivity)
    have hcard : (((Finset.univ : Finset (DiscreteTorus d m)).erase (v m)).card : ℝ) ≤
        ((m ^ d : ℕ) : ℝ) := by
      have hnat : ((Finset.univ : Finset (DiscreteTorus d m)).erase (v m)).card ≤ m ^ d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_discreteTorus]
        exact Nat.sub_le _ 1
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := by positivity
    have hb_nn : 0 ≤ b m := by
      have : Nontrivial (DiscreteTorus d m) := nontrivial_discreteTorus hd hm2
      obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne (DiscreteTorus d m)
      have hbd := hm_bd u₀ v₀ huv₀
      rw [Real.rpow_zero, one_mul] at hbd
      exact measureReal_nonneg.trans hbd
    have hsum_le : (P m).real
          (⋃ u ∈ (Finset.univ : Finset (DiscreteTorus d m)).erase (v m), S u) ≤ b m := by
      rw [measureReal_biUnion_finset₀ hdisj hnull_meas]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact (measureReal_mono hcov).trans
      ((measureReal_union_le _ _).trans (add_le_add (le_of_eq (hU_unif m hm2 (v m))) hsum_le))
  · intro ε hε
    refine (tendsto_prob_typical_distance_fixed_le_one_sub hp hα₀ hαd hε hE hU_meas hU_unif
      hind v).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_le_iff hd hm2 hp]

/-- Flooding time convergence in probability (`Theorem thrm:fpp`, `flooding`): for `1 ≤ p`,
`0 ≤ α < d`, i.i.d. unit-rate exponential edge variables `E m`, and any deterministic vertex
sequence `u m`, `max_{v ∈ T_n^d} X_{u m, v} R_n / log n → 2` in probability as `m → ∞`. -/
theorem tendstoInProbability_floodingTime {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    (u : ∀ m, DiscreteTorus d m) :
    TendstoInProbabilityConst atTop P
      (fun m ω ↦ floodingTime p α (fun e ↦ E m e ω) (u m) *
        (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 2 := by
  have hd : 1 ≤ d := one_le_dim_of_lt_main hα₀ hαd
  refine tendstoInProbabilityConst_of_upper_lower ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    have : NeZero m := ⟨by omega⟩
    exact ((measurable_floodingTime p α (u m)).comp_aemeasurable
      (hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable).mul_const _
  · intro ε hε
    refine (tendsto_prob_floodingTime_ge_two_add hp hα₀ hαd hε hE u).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_ge_iff hd hm2 hp]
  · intro ε hε
    refine (tendsto_prob_floodingTime_le_two_sub hp hα₀ hαd hε hE u).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_le_iff hd hm2 hp]

/-- Diameter convergence in probability (`Theorem thrm:fpp`, `diameter`): for `1 ≤ p`,
`0 ≤ α < d`, and i.i.d. unit-rate exponential edge variables `E m`,
`max_{u, v ∈ T_n^d} X_{u, v} R_n / log n → 3` in probability as `m → ∞`. -/
theorem tendstoInProbability_fppDiameter {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m)) :
    TendstoInProbabilityConst atTop P
      (fun m ω ↦ fppDiameter p α (fun e ↦ E m e ω) *
        (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 3 := by
  have hd : 1 ≤ d := one_le_dim_of_lt_main hα₀ hαd
  refine tendstoInProbabilityConst_of_upper_lower ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm2
    have : NeZero m := ⟨by omega⟩
    exact ((measurable_fppDiameter p α).comp_aemeasurable
      (hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable).mul_const _
  · intro ε hε
    refine (tendsto_prob_fppDiameter_ge_three_add hp hα₀ hαd hε hE).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_ge_iff hd hm2 hp]
  · intro ε hε
    refine (tendsto_prob_fppDiameter_le_three_sub hp hα₀ hαd hε hE).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm2
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, rescaled_le_iff hd hm2 hp]

/-- Combined 1, 2, 3 theorem (`Theorem thrm:fpp`): typical distance converges in probability to
`1`, flooding time from any vertex sequence converges in probability to `2`, and diameter converges
in probability to `3` when rescaled by `R_n / log n`. -/
theorem theorem_fpp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U V : ∀ m, Ω m → DiscreteTorus d m}
    (hUV : ∀ m : ℕ, 2 ≤ m → IsUniformDistinctPair (P m) (U m) (V m))
    (hind : ∀ m : ℕ, 2 ≤ m →
      IndepFun (fun ω ↦ (U m ω, V m ω)) (fun ω e ↦ E m e ω) (P m)) :
    TendstoInProbabilityConst atTop P
        (fun m ω ↦ transmissionTime p α (fun e ↦ E m e ω) (U m ω) (V m ω) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 1 ∧
      (∀ u : ∀ m, DiscreteTorus d m,
        TendstoInProbabilityConst atTop P
          (fun m ω ↦ floodingTime p α (fun e ↦ E m e ω) (u m) *
            (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 2) ∧
      TendstoInProbabilityConst atTop P
        (fun m ω ↦ fppDiameter p α (fun e ↦ E m e ω) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 3 :=
  ⟨tendstoInProbability_typical_distance hp hα₀ hαd hE hUV hind,
    fun u ↦ tendstoInProbability_floodingTime hp hα₀ hαd hE u,
    tendstoInProbability_fppDiameter hp hα₀ hαd hE⟩

/-! ### 3. Canonical Sample Space Non-Vacuity and Complete-Graph Specialization -/

/-- Canonical sample-space instantiation of `theorem_fpp` on
`(CanonicalSampleSpace d m, canonicalMeasure d m)`, verifying joint satisfiability of all standing
hypotheses for every `1 ≤ d`, `1 ≤ p`, and `0 ≤ α < d`. -/
theorem tendstoInProbability_canonical_fpp {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) :
    TendstoInProbabilityConst atTop (fun m ↦ canonicalMeasure d m)
        (fun m ω ↦ transmissionTime p α (fun e ↦ canonicalEdges e ω)
            (canonicalU ω) (canonicalV ω) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 1 ∧
      (∀ u : ∀ m, DiscreteTorus d m,
        TendstoInProbabilityConst atTop (fun m ↦ canonicalMeasure d m)
          (fun m ω ↦ floodingTime p α (fun e ↦ canonicalEdges e ω) (u m) *
            (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 2) ∧
      TendstoInProbabilityConst atTop (fun m ↦ canonicalMeasure d m)
        (fun m ω ↦ fppDiameter p α (fun e ↦ canonicalEdges e ω) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))) 3 :=
  theorem_fpp hp hα₀ hαd
    (fun m hm ↦ let _ : NeZero m := ⟨by omega⟩; isIidRateOneExp_canonicalEdges)
    (fun _ hm ↦ isUniformDistinctPair_canonicalUV hd hm)
    (fun _ _ ↦ indepFun_canonicalUV_canonicalEdges)

/-- Complete-graph specialization (`rem-FPP-complete`, `α = 0`): when `α = 0` and `1 ≤ d`,
`torusRateSum d m p 0 = n - 1`, recovering Janson's `(1, 2, 3) log n / (n - 1)` asymptotics for
first-passage percolation on the complete graph. -/
theorem tendstoInProbability_complete_graph_fpp {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    {U V : ∀ m, Ω m → DiscreteTorus d m}
    (hUV : ∀ m : ℕ, 2 ≤ m → IsUniformDistinctPair (P m) (U m) (V m))
    (hind : ∀ m : ℕ, 2 ≤ m →
      IndepFun (fun ω ↦ (U m ω, V m ω)) (fun ω e ↦ E m e ω) (P m)) :
    TendstoInProbabilityConst atTop P
        (fun m ω ↦ transmissionTime p 0 (fun e ↦ E m e ω) (U m ω) (V m ω) *
          ((((m ^ d : ℕ) : ℝ) - 1) / Real.log ((m ^ d : ℕ) : ℝ))) 1 ∧
      (∀ u : ∀ m, DiscreteTorus d m,
        TendstoInProbabilityConst atTop P
          (fun m ω ↦ floodingTime p 0 (fun e ↦ E m e ω) (u m) *
            ((((m ^ d : ℕ) : ℝ) - 1) / Real.log ((m ^ d : ℕ) : ℝ))) 2) ∧
      TendstoInProbabilityConst atTop P
        (fun m ω ↦ fppDiameter p 0 (fun e ↦ E m e ω) *
          ((((m ^ d : ℕ) : ℝ) - 1) / Real.log ((m ^ d : ℕ) : ℝ))) 3 := by
  have hαd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨htyp, hflood, hdiam⟩ := theorem_fpp hp le_rfl hαd hE hUV hind
  have hcongr : ∀ {X : ∀ m, Ω m → ℝ} {c : ℝ},
      TendstoInProbabilityConst atTop P
        (fun m ω ↦ X m ω * (torusRateSum d m p 0 / Real.log ((m ^ d : ℕ) : ℝ))) c →
      TendstoInProbabilityConst atTop P
        (fun m ω ↦ X m ω * ((((m ^ d : ℕ) : ℝ) - 1) / Real.log ((m ^ d : ℕ) : ℝ))) c := by
    intro X c hXc
    rw [tendstoInProbabilityConst_iff] at hXc ⊢
    refine ⟨?_, fun ε hε ↦ (hXc.2 ε hε).congr' ?_⟩
    · filter_upwards [hXc.1, eventually_ge_atTop 2] with m hm hm2
      have : NeZero m := ⟨by omega⟩
      simpa [torusRateSum_zero_alpha hp] using hm
    · filter_upwards [eventually_ge_atTop 2] with m hm2
      have : NeZero m := ⟨by omega⟩
      simp [torusRateSum_zero_alpha hp]
  exact ⟨hcongr htyp, fun u ↦ hcongr (hflood u), hcongr hdiam⟩

end Papers.arxiv_2311_16088
