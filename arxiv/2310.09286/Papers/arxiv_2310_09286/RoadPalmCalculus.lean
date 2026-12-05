module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.RoadProcess
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import PaperLib.Probability.StochasticGeometry.PalmCalculus

import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Fastest Road Selection, Non-Explosion Ball Lemma, and Palm Conditioning

Formalization of the measurable fastest-road selector $(L_x, V_x)$, Lemma 1, and Lemma 2
(`\label{lem:mecke'}`) of Guillaume Blanc, *Percolation with invariant Poisson processes of lines
in the $3$-regular tree* (`arXiv:2310.09286v1`), under standard Lean axioms:

- Almost-sure uniqueness of road speeds (`ae_no_speed_ties`: $\Pi(\mathbb{L} \times \{v\}) \le 1$)
  and measurable selection of the fastest road $(L_x, V_x)$ (`fastestRoadAt`,
  `ae_fastestRoadAt_spec`).
- Lemma 1 (`no_explosion_of_ae_finite_drivingBall`): almost-sure finiteness of a driving-distance
  ball $\{x \in \mathbb{T} : T(\varnothing, x) \le t\}$ implies almost-sure non-explosion.
- Lemma 2 (`\label{lem:mecke'}`, `lintegral_fastestRoadAt` and
  `lintegral_fastestRoadAt_sub_dirac`): Slivnyak–Mecke conditioning identities on $(L_x, V_x)$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_09286

private lemma countableTree3 : Countable Tree3 := SimpleGraph.instCountableRegularTreeVertex 3

/-- Canonical `Encodable` instance on the countable vertex set `Tree3`. -/
@[instance_reducible] noncomputable def encodableTree3 : Encodable Tree3 :=
  @Encodable.ofCountable Tree3 (SimpleGraph.instCountableRegularTreeVertex 3)

attribute [local instance] encodableTree3

/-! ### 1. Almost-Sure Absence of Speed Ties -/

section NoSpeedTies

private lemma poissonMeasure_real_one_lt (r : ℝ≥0) :
    (poissonMeasure r).real {k : ℕ | 1 < k} ≤ (r : ℝ) ^ 2 := by
  have h1 : 1 - (r : ℝ) ≤ Real.exp (-(r : ℝ)) := by linarith [Real.add_one_le_exp (-(r : ℝ))]
  have h2 : (1 - (r : ℝ)) * (1 + (r : ℝ)) ≤ Real.exp (-(r : ℝ)) * (1 + (r : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [show {k : ℕ | 1 < k} = ({0, 1} : Set ℕ)ᶜ by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega,
    Measure.real, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_one, ← Set.singleton_union,
    measure_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.real,
    TauCeti.Probability.poissonMeasure_real_singleton_zero, poissonMeasure_singleton]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ))]
  linarith

/-- Almost surely, no two roads in $\Pi$ share the exact same speed:
$\Pi(\mathbb{L} \times \{v\}) \le 1$ for all $v \in \mathbb{R}_+^*$. -/
theorem ae_no_speed_ties (β : ℝ) :
    ∀ᵐ π ∂roadPoissonLaw β, ∀ v : SpeedPos, π (Set.univ ×ˢ {v}) ≤ 1 := by
  have _ := countableTree3
  let U (N : ℕ) : Set Line3 := ⋃ k ∈ Finset.range N,
    match Encodable.decode₂ Tree3 k with | none => ∅ | some x => linePasses x
  have hU_meas (N : ℕ) : MeasurableSet (U N) := Finset.measurableSet_biUnion _ fun k _ ↦ by
    cases Encodable.decode₂ Tree3 k; · exact MeasurableSet.empty
    · exact measurableSet_linePasses _
  have hU_fin (N : ℕ) : lineMeasure (U N) < ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ by
      cases Encodable.decode₂ Tree3 k; · simp
      · rw [lineMeasure_linePasses]; exact ENNReal.ofReal_lt_top)
  have hU_cov : ⋃ N : ℕ, U N = Set.univ := by
    ext ℓ; simp only [Set.mem_iUnion, U, Finset.mem_range, Set.mem_univ, iff_true]
    obtain ⟨a, _, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
    refine ⟨Encodable.encode (a 0) + 1, Encodable.encode (a 0), Nat.lt_succ_self _, ?_⟩
    rw [Encodable.decode₂_encode, mem_linePasses_iff, ha_range]; exact ⟨0, rfl⟩
  have hbox (N M : ℕ) : ∀ᵐ π ∂roadPoissonLaw β, ∀ v ∈ speedSpanSet M, π (U N ×ˢ {v}) ≤ 1 := by
    let a : ℝ := 1 / ((M : ℝ) + 1); let b : ℝ := (M : ℝ) + 2; have ha : 0 < a := by positivity
    have hba : 0 < b - a := by
      dsimp only [a, b]; rw [sub_pos, div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    let bin (n j : ℕ) : Set SpeedPos := Subtype.val ⁻¹' Set.Icc
      (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ n) (a + ((j + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ n)
    have hbin_meas (n j : ℕ) : MeasurableSet (bin n j) :=
      measurableSet_Icc.preimage continuous_subtype_val.measurable
    have hbin_cov (n : ℕ) : speedSpanSet M ⊆ ⋃ j ∈ Finset.range (2 ^ n), bin n j := by
      induction n with
      | zero =>
        intro v hv
        have hv' : v.1 ∈ Set.Ico (1 / ((M : ℝ) + 1)) ((M : ℝ) + 2) := hv
        simp only [bin, Set.mem_Ico] at hv' ⊢
        refine Set.mem_iUnion₂.mpr ⟨0, by simp, ?_, ?_⟩
        · dsimp only [a]; linarith [hv'.1]
        · dsimp only [a, b]; push_cast; ring_nf; linarith [hv'.2]
      | succ n ih =>
        intro v hv; obtain ⟨j, hj_mem, hvj⟩ := Set.mem_iUnion₂.mp (ih hv)
        simp only [bin, Set.mem_preimage, Set.mem_Icc] at hvj ⊢
        let mid : ℝ := a + ((2 * j + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (n + 1)
        rcases le_or_gt v.1 mid with hle | hgt
        · refine Set.mem_iUnion₂.mpr ⟨2 * j, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hj_mem; rw [pow_succ]; omega), ?_, hle⟩
          convert hvj.1 using 1; push_cast; ring
        · refine Set.mem_iUnion₂.mpr ⟨2 * j + 1, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hj_mem; rw [pow_succ]; omega), hgt.le, ?_⟩
          convert hvj.2 using 1; push_cast; ring
    let M_d : ℝ := |β - 1| * max (a ^ (-β)) (b ^ (-β))
    let D : ℝ := (lineMeasure (U N)).toReal * (M_d * (b - a))
    have hD0 : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by dsimp only [M_d]; positivity) hba.le)
    have hbin_mass (n j : ℕ) (hj : j + 1 ≤ 2 ^ n) :
        roadIntensity β (U N ×ˢ bin n j) ≤ ENNReal.ofReal (D / (2 : ℝ) ^ n) := by
      rw [roadIntensity_def, Measure.prod_prod]
      have hsm : speedMeasure β (bin n j) ≤ ENNReal.ofReal (M_d * (b - a) / (2 : ℝ) ^ n) := by
        rw [show speedMeasure β (bin n j) =
              speedBaseMeasure.withDensity (speedDensity β) (bin n j) from rfl,
          withDensity_apply _ (hbin_meas n j)]
        refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal M_d) measurable_const
          fun v hv ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
        · simp only [bin, Set.mem_preimage, Set.mem_Icc] at hv
          have h0 : 0 ≤ (j : ℝ) * (b - a) / (2 : ℝ) ^ n := by positivity
          have hv_ge : a ≤ v.1 := by linarith [hv.1]
          have hv_le : v.1 ≤ b := by
            have hcast : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hj
            have hstep : ((j + 1 : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ n ≤ b - a := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
            linarith [hv.2]
          have hrpow : (v.1) ^ (-β) ≤ max (a ^ (-β)) (b ^ (-β)) := by
            rcases le_or_gt 0 (-β) with hβ | hβ
            · exact le_max_of_le_right (Real.rpow_le_rpow v.2.le hv_le hβ)
            · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha hv_ge hβ.le)
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg v.2.le _)).trans
            (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _))
        · rw [setLIntegral_const, show speedBaseMeasure (bin n j) = volume (Subtype.val '' bin n j)
            from (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply volume _]
          have hvol : volume (Subtype.val '' bin n j) ≤
              ENNReal.ofReal ((b - a) / (2 : ℝ) ^ n) := by
            refine (measure_mono (Set.image_preimage_subset _ _)).trans ?_; rw [Real.volume_Icc]
            exact ENNReal.ofReal_le_ofReal (by push_cast; ring_nf; exact le_rfl)
          calc ENNReal.ofReal M_d * volume (Subtype.val '' bin n j)
            _ ≤ ENNReal.ofReal M_d * ENNReal.ofReal ((b - a) / (2 : ℝ) ^ n) :=
                mul_le_mul_right hvol _
            _ = ENNReal.ofReal (M_d * (b - a) / (2 : ℝ) ^ n) := by
                rw [← ENNReal.ofReal_mul (by dsimp only [M_d]; positivity)]; ring_nf
      calc lineMeasure (U N) * speedMeasure β (bin n j)
        _ ≤ ENNReal.ofReal (lineMeasure (U N)).toReal *
              ENNReal.ofReal (M_d * (b - a) / (2 : ℝ) ^ n) := by
            rw [ENNReal.ofReal_toReal (hU_fin N).ne]; exact mul_le_mul' le_rfl hsm
        _ = ENNReal.ofReal (D / (2 : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; dsimp only [D]; ring_nf
    rw [ae_iff]; push Not
    let bad (n : ℕ) : Set (Measure Road3) :=
      ⋃ j ∈ Finset.range (2 ^ n), {π | 1 < π (U N ×ˢ bin n j)}
    have hsub_bad : {π : Measure Road3 | ∃ v ∈ speedSpanSet M, 1 < π (U N ×ˢ {v})} ⊆
        ⋂ n : ℕ, bad n := by
      intro π ⟨v, hvM, hv_gt⟩; rw [Set.mem_iInter]; intro n
      obtain ⟨j, hj_mem, hvj⟩ := Set.mem_iUnion₂.mp (hbin_cov n hvM)
      exact Set.mem_iUnion₂.mpr ⟨j, hj_mem,
        hv_gt.trans_le (measure_mono (Set.prod_mono_right (Set.singleton_subset_iff.mpr hvj)))⟩
    have hbad_bound (n : ℕ) : (roadPoissonLaw β).real (bad n) ≤ D ^ 2 / (2 : ℝ) ^ n := by
      have hterm (j : ℕ) (hj : j + 1 ≤ 2 ^ n) :
          (roadPoissonLaw β).real {π | 1 < π (U N ×ˢ bin n j)} ≤ (D / (2 : ℝ) ^ n) ^ 2 := by
        have hmap := roadPoissonLaw_map_eval ((hU_meas N).prod (hbin_meas n j))
          ((hbin_mass n j hj).trans_lt ENNReal.ofReal_lt_top)
        let r := (roadIntensity β (U N ×ˢ bin n j)).toNNReal
        have hr_le : (r : ℝ) ≤ D / (2 : ℝ) ^ n := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbin_mass n j hj)
          rwa [ENNReal.toReal_ofReal (div_nonneg hD0 (by positivity))] at h1
        rw [show (roadPoissonLaw β).real {π | 1 < π (U N ×ˢ bin n j)} =
            (poissonMeasure r).real {k : ℕ | 1 < k} by
          rw [show {π : Measure Road3 | 1 < π (U N ×ˢ bin n j)} =
              (fun π ↦ π (U N ×ˢ bin n j)) ⁻¹' Set.Ioi (1 : ℝ≥0∞) from rfl,
            Measure.real, ← Measure.map_apply
              (Measure.measurable_coe ((hU_meas N).prod (hbin_meas n j))) measurableSet_Ioi,
            hmap, Measure.map_apply measurable_from_top measurableSet_Ioi,
            show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ioi (1 : ℝ≥0∞) = {k : ℕ | 1 < k} by ext k; simp]
          rfl]
        exact (poissonMeasure_real_one_lt r).trans (pow_le_pow_left₀ r.2 hr_le 2)
      have hreal_le : (roadPoissonLaw β).real (bad n) ≤
          ∑ j ∈ Finset.range (2 ^ n), (roadPoissonLaw β).real {π | 1 < π (U N ×ˢ bin n j)} := by
        have h1 := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top _ _).ne
          (measure_biUnion_finset_le (μ := roadPoissonLaw β) (Finset.range (2 ^ n))
            (fun j ↦ {π | 1 < π (U N ×ˢ bin n j)}))
        rwa [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)] at h1
      calc (roadPoissonLaw β).real (bad n) ≤ ∑ _ ∈ Finset.range (2 ^ n), (D / (2 : ℝ) ^ n) ^ 2 :=
            hreal_le.trans (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.mp hj))
        _ = D ^ 2 / (2 : ℝ) ^ n := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
            have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp
    have htend_bad : Tendsto (fun n : ℕ ↦ roadPoissonLaw β (bad n)) atTop (𝓝 0) := by
      refine Tendsto.congr (fun n ↦ ?_)
        (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            ((tendsto_const_nhds (x := D ^ 2)).div_atTop
              (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
            (fun _ ↦ measureReal_nonneg) hbad_bound))
      dsimp only [Function.comp_apply, Measure.real]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact measure_mono_null hsub_bad (nonpos_iff_eq_zero.mp
      (le_of_tendsto_of_tendsto tendsto_const_nhds htend_bad
        (Eventually.of_forall fun k ↦ measure_mono (Set.iInter_subset bad k))))
  filter_upwards [ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦ hbox N M] with π hπ v
  rw [show (Set.univ : Set Line3) ×ˢ {v} = ⋃ N : ℕ, U N ×ˢ {v} by
      rw [← Set.iUnion_prod_const, hU_cov],
    (Monotone.measure_iUnion (fun _ _ hmn ↦ Set.prod_mono_left (Set.biUnion_subset_biUnion_left
      (Finset.range_mono hmn))))]
  refine iSup_le fun N ↦ ?_
  obtain ⟨M, hvM⟩ := Set.mem_iUnion.mp (iUnion_speedSpanSet ▸ Set.mem_univ v)
  exact hπ N M v hvM

end NoSpeedTies

/-! ### 2. Measurable Fastest Road Selector $(L_x, V_x)$ and Standard Borel Space -/

section FastestRoadSelector

attribute [local instance] encodableTree3

private lemma measurableSet_mem_setTree3 (u : Tree3) : MeasurableSet {S : Set Tree3 | u ∈ S} := by
  rw [show {S : Set Tree3 | u ∈ S} = (fun S : Set Tree3 ↦ u ∈ S) ⁻¹' {True} by ext; simp]
  exact (measurable_set_iff.mp measurable_id) u (t := {True}) trivial

private lemma measurable_prop_of_measurableSet {α : Type*} [MeasurableSpace α] {P : α → Prop}
    (hP : MeasurableSet {a | P a}) : Measurable (fun a ↦ P a) := by
  classical
  intro s _; rw [show (fun a ↦ P a) ⁻¹' s =
      (if True ∈ s then {a | P a} else ∅) ∪ (if False ∈ s then {a | P a}ᶜ else ∅) by
    ext a; simp only [Set.mem_preimage, Set.mem_union]; by_cases h : P a <;> simp [h]]
  by_cases hT : True ∈ s <;> by_cases hF : False ∈ s <;> simp [hT, hF, hP, hP.compl]

private lemma measurable_to_tree3 {α : Type*} [MeasurableSpace α] {f : α → Tree3}
    (hf : ∀ v : Tree3, MeasurableSet (f ⁻¹' {v})) : Measurable f := by
  have _ := countableTree3; intro s _; rw [← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion (Set.to_countable s) fun v _ ↦ hf v

private lemma measurable_comp_tree3_pair {f₁ f₂ : Set Tree3 → Tree3}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {g : Tree3 → Tree3 → Set Tree3 → Tree3}
    (hg : ∀ u w, Measurable (g u w)) : Measurable (fun S ↦ g (f₁ S) (f₂ S) S) :=
  measurable_to_tree3 fun v ↦ by
    rw [show (fun S ↦ g (f₁ S) (f₂ S) S) ⁻¹' {v} =
        ⋃ u : Tree3, ⋃ w : Tree3, (f₁ ⁻¹' {u}) ∩ (f₂ ⁻¹' {w}) ∩ (g u w ⁻¹' {v}) by ext S; simp]
    have _ := countableTree3
    exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun w ↦
      ((hf₁ (measurableSet_singleton u)).inter (hf₂ (measurableSet_singleton w))).inter
        (hg u w (measurableSet_singleton v))

/-- Canonical measurable vertex selector choosing the smallest-code vertex in `S` satisfying `Q`,
or `fallback` if none exists. -/
noncomputable def findVertexInSet (Q : Tree3 → Prop) (fallback : Tree3)
    (S : Set Tree3) : Tree3 := by
  classical
  exact if h : ∃ n : ℕ, ∃ w : Tree3, Encodable.decode₂ Tree3 n = some w ∧ Q w ∧ w ∈ S then
    (Encodable.decode₂ Tree3 (Nat.find h)).getD fallback
  else fallback

private lemma findVertexInSet_spec {Q : Tree3 → Prop} {fallback : Tree3} {S : Set Tree3}
    (h : ∃ u : Tree3, Q u ∧ u ∈ S) :
    Q (findVertexInSet Q fallback S) ∧ findVertexInSet Q fallback S ∈ S := by
  classical
  obtain ⟨u, hQu, huS⟩ := h
  have hex : ∃ n : ℕ, ∃ w : Tree3, Encodable.decode₂ Tree3 n = some w ∧ Q w ∧ w ∈ S :=
    ⟨Encodable.encode u, u, Encodable.decode₂_encode u, hQu, huS⟩
  dsimp only [findVertexInSet]; rw [dite_eq_left hex]
  obtain ⟨w, hw_dec, hQw, hwS⟩ := Nat.find_spec hex
  rw [hw_dec, Option.getD_some]; exact ⟨hQw, hwS⟩

private lemma measurable_findVertexInSet (Q : Tree3 → Prop) (fallback : Tree3) :
    Measurable (findVertexInSet Q fallback) := by
  classical
  refine measurable_to_tree3 fun v ↦ ?_
  let P (S : Set Tree3) (n : ℕ) : Prop :=
    ∃ w : Tree3, Encodable.decode₂ Tree3 n = some w ∧ Q w ∧ w ∈ S
  have hPm (n : ℕ) : MeasurableSet {S : Set Tree3 | P S n} := by
    cases hdec : Encodable.decode₂ Tree3 n with
    | none => rw [show {S | P S n} = ∅ by ext S; simp [P, hdec]]; exact MeasurableSet.empty
    | some w =>
      rw [show {S : Set Tree3 | P S n} = if Q w then {S | w ∈ S} else ∅ by
        ext S; simp only [P, hdec, Option.some.injEq, exists_eq_left', Set.mem_ofPred_eq]
        by_cases h1 : Q w <;> simp [h1]]
      split_ifs; · exact measurableSet_mem_setTree3 w
      · exact MeasurableSet.empty
  have hex_v (u : Tree3) : MeasurableSet
      ({S : Set Tree3 | Q u} ∩ {S : Set Tree3 | u ∈ S} ∩
        ⋂ m ∈ Finset.range (Encodable.encode u), {S | P S m}ᶜ) :=
    ((MeasurableSet.const _).inter (measurableSet_mem_setTree3 u)).inter
      (Finset.measurableSet_biInter _ fun m _ ↦ (hPm m).compl)
  have hiff (u : Tree3) (S : Set Tree3) (h : ∃ n, P S n) :
      (Encodable.decode₂ Tree3 (Nat.find h)).getD fallback = u ↔
        Q u ∧ u ∈ S ∧ ∀ m < Encodable.encode u, ¬P S m := by
    obtain ⟨w, hw_dec, hQw, hwS⟩ := Nat.find_spec h; rw [hw_dec, Option.getD_some]
    refine ⟨?_, fun ⟨hQu, huS, hmin⟩ ↦ ?_⟩
    · rintro rfl; exact ⟨hQw, hwS, fun m hm hPm ↦
        Nat.find_min h (by simpa [Encodable.mem_decode₂.mp hw_dec] using hm) hPm⟩
    · rcases Nat.eq_or_lt_of_le (Nat.find_min' h ⟨u, Encodable.decode₂_encode u, hQu, huS⟩) with
        heq | hlt
      · rw [heq, Encodable.decode₂_encode, Option.some.injEq] at hw_dec; exact hw_dec.symm
      · exact False.elim (hmin _ hlt ⟨w, hw_dec, hQw, hwS⟩)
  by_cases hv : v = fallback
  · rw [hv, show findVertexInSet Q fallback ⁻¹' {fallback} = (⋃ n : ℕ, {S | P S n})ᶜ ∪
        ({S : Set Tree3 | Q fallback} ∩ {S : Set Tree3 | fallback ∈ S} ∩
          ⋂ m ∈ Finset.range (Encodable.encode fallback), {S | P S m}ᶜ) by
      ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq,
        findVertexInSet]
      split_ifs with h
      · exact ⟨fun h1 ↦ Or.inr (by have := (hiff fallback S h).mp h1; tauto), fun h2 ↦
          h2.elim (fun hn ↦ False.elim (hn h)) (fun h3 ↦ (hiff fallback S h).mpr (by tauto))⟩
      · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩]
    exact (MeasurableSet.iUnion hPm).compl.union (hex_v fallback)
  · rw [show findVertexInSet Q fallback ⁻¹' {v} =
        {S : Set Tree3 | Q v} ∩ {S : Set Tree3 | v ∈ S} ∩
          ⋂ m ∈ Finset.range (Encodable.encode v), {S | P S m}ᶜ by
      ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, findVertexInSet]
      split_ifs with h
      · have := hiff v S h; tauto
      · exact ⟨fun h1 ↦ False.elim (hv h1.symm), fun h2 ↦
          False.elim (h ⟨Encodable.encode v, ⟨v, Encodable.decode₂_encode v, h2.1.1, h2.1.2⟩⟩)⟩]
    exact hex_v v

/-- Deterministic step selecting the next vertex of a geodesic trace `S` after `(prev, curr)`. -/
noncomputable def nextVertexInSet (S : Set Tree3) (prev curr : Tree3) : Tree3 :=
  findVertexInSet (fun w ↦ tree3.Adj curr w ∧ w ≠ prev) curr S

/-- Forward ray traced inside `S` starting from `(prev, curr)`. -/
noncomputable def rayInSet (prev curr : Tree3) (S : Set Tree3) : ℕ → Tree3
  | 0 => curr
  | 1 => nextVertexInSet S prev curr
  | n + 2 => nextVertexInSet S (rayInSet prev curr S n) (rayInSet prev curr S (n + 1))

/-- Bi-infinite sequence traced inside `S` centered at `x`. -/
noncomputable def seqInSet (x : Tree3) (S : Set Tree3) (k : ℤ) : Tree3 :=
  if 0 ≤ k then rayInSet x x S k.toNat else rayInSet (rayInSet x x S 1) x S (-k).toNat

private lemma measurable_rayInSet (prev curr : Tree3) (n : ℕ) :
    Measurable (fun S : Set Tree3 ↦ rayInSet prev curr S n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact measurable_const
    · dsimp only [rayInSet, nextVertexInSet]; exact measurable_findVertexInSet _ curr
    · dsimp only [rayInSet, nextVertexInSet]
      exact measurable_comp_tree3_pair
        (g := fun prev' w ↦ findVertexInSet (fun z ↦ tree3.Adj w z ∧ z ≠ prev') w)
        (ih n (by omega)) (ih (n + 1) (by omega)) (fun _ w ↦ measurable_findVertexInSet _ w)

private lemma measurable_seqInSet (x : Tree3) (k : ℤ) :
    Measurable (fun S : Set Tree3 ↦ seqInSet x S k) := by
  dsimp only [seqInSet]; split_ifs
  · exact measurable_rayInSet x x k.toNat
  · exact measurable_comp_tree3_pair (measurable_rayInSet x x 1) (measurable_const (a := x))
      (fun u _ ↦ measurable_rayInSet u x (-k).toNat)

private lemma nextVertexInSet_lineVerts {ℓ : Line3} {a : ℤ → Tree3}
    (ha_geo : IsBiInfiniteGeodesic a) (ha_range : Set.range a = lineVerts ℓ) (k : ℤ) :
    nextVertexInSet (lineVerts ℓ) (a (k - 1)) (a k) = a (k + 1) := by
  obtain ⟨⟨hadjw, hnew⟩, hwL⟩ := findVertexInSet_spec
    (Q := fun w ↦ tree3.Adj (a k) w ∧ w ≠ a (k - 1)) (fallback := a k) (S := lineVerts ℓ)
    ⟨a (k + 1), ⟨tree3.dist_eq_one_iff_adj.mp (by rw [ha_geo]; omega),
      fun h ↦ by have hd := ha_geo (k + 1) (k - 1); rw [h, SimpleGraph.dist_self] at hd; omega⟩,
      ha_range ▸ ⟨k + 1, rfl⟩⟩
  rw [← ha_range] at hwL; obtain ⟨m, hm⟩ := hwL
  rw [ha_range] at hm
  have hd : (k - m).natAbs = 1 := by
    rw [← ha_geo, hm, tree3.dist_eq_one_iff_adj.mpr hadjw]
  change findVertexInSet (fun w ↦ tree3.Adj (a k) w ∧ w ≠ a (k - 1)) (a k) (lineVerts ℓ) = a (k + 1)
  rw [← hm] at hnew ⊢
  rcases (by omega : m = k + 1 ∨ m = k - 1) with rfl | rfl
  · rfl
  · exact False.elim (hnew rfl)

private lemma rayInSet_lineVerts {ℓ : Line3} {b : ℤ → Tree3} (hb_geo : IsBiInfiniteGeodesic b)
    (hb_range : Set.range b = lineVerts ℓ) {prev : Tree3}
    (h1 : nextVertexInSet (lineVerts ℓ) prev (b 0) = b 1) (n : ℕ) :
    rayInSet prev (b 0) (lineVerts ℓ) n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rfl
    · exact h1
    · dsimp only [rayInSet]; rw [ih n (by omega), ih (n + 1) (by omega),
        show (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
        nextVertexInSet_lineVerts hb_geo hb_range ((n + 1 : ℕ) : ℤ),
        show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring]

private lemma seqInSet_lineVerts {x : Tree3} {ℓ : Line3} (hx : x ∈ lineVerts ℓ) :
    IsBiInfiniteGeodesic (seqInSet x (lineVerts ℓ)) ∧
      Set.range (seqInSet x (lineVerts ℓ)) = lineVerts ℓ := by
  obtain ⟨a₀, ha₀_geo, ha₀_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  rw [ha₀_range] at hx; obtain ⟨m₀, rfl⟩ := hx
  let a₁ : ℤ → Tree3 := fun k ↦ a₀ (m₀ + k)
  have ha₁_geo : IsBiInfiniteGeodesic a₁ := fun m n ↦ by
    dsimp only [a₁]; rw [ha₀_geo]; congr 1; omega
  have ha₁_range : Set.range a₁ = lineVerts ℓ := by
    rw [ha₀_range]; ext u; refine ⟨fun ⟨k, hk⟩ ↦ ⟨m₀ + k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - m₀, ?_⟩⟩
    dsimp only [a₁]; rw [add_sub_cancel]; exact hk
  have h1_spec : rayInSet (a₁ 0) (a₁ 0) (lineVerts ℓ) 1 ∈ Set.range a₁ ∧
      tree3.Adj (a₁ 0) (rayInSet (a₁ 0) (a₁ 0) (lineVerts ℓ) 1) := by
    rw [ha₁_range]; dsimp only [rayInSet, nextVertexInSet]
    obtain ⟨⟨hadj, _⟩, hwL⟩ := findVertexInSet_spec
      (Q := fun w ↦ tree3.Adj (a₁ 0) w ∧ w ≠ a₁ 0) (fallback := a₁ 0) (S := lineVerts ℓ)
      ⟨a₁ 1, ⟨tree3.dist_eq_one_iff_adj.mp (by rw [ha₁_geo]; omega),
        fun h ↦ by have hd := ha₁_geo 1 0; rw [h, SimpleGraph.dist_self] at hd; omega⟩,
        ha₁_range ▸ ⟨1, rfl⟩⟩
    exact ⟨hwL, hadj⟩
  obtain ⟨k₁, hk₁⟩ := h1_spec.1
  have hdk₁ : (0 - k₁).natAbs = 1 := by
    rw [← ha₁_geo, hk₁, tree3.dist_eq_one_iff_adj.mpr h1_spec.2]
  let sgn : ℤ := if k₁ = 1 then 1 else -1
  let b : ℤ → Tree3 := fun k ↦ a₁ (sgn * k)
  have hb_geo : IsBiInfiniteGeodesic b := fun m n ↦ by
    dsimp only [b]; rw [ha₁_geo]; dsimp only [sgn]
    split_ifs
    · simp only [one_mul]
    · simp only [neg_mul, one_mul]; rw [show -m - -n = -(m - n) by ring, Int.natAbs_neg]
  have hb_range : Set.range b = lineVerts ℓ := by
    rw [← ha₁_range]; ext u; refine ⟨fun ⟨k, hk⟩ ↦ ⟨sgn * k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨sgn * k, ?_⟩⟩
    dsimp only [b, sgn] at hk ⊢; split_ifs <;> simpa [neg_neg] using hk
  have hb0 : b 0 = a₁ 0 := by simp [b]
  have hb1 : rayInSet (a₁ 0) (a₁ 0) (lineVerts ℓ) 1 = b 1 := by
    dsimp only [b, sgn]; rcases (by omega : k₁ = 1 ∨ k₁ = -1) with rfl | rfl <;> simp [← hk₁]
  let br : ℤ → Tree3 := fun k ↦ b (-k)
  have hbr_geo : IsBiInfiniteGeodesic br := fun m n ↦ by
    dsimp only [br]; rw [hb_geo, show -m - -n = -(m - n) by ring, Int.natAbs_neg]
  have hbr_range : Set.range br = lineVerts ℓ := by
    rw [← hb_range]; ext u
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa [br] using hk⟩⟩
  have hseq_eq : seqInSet (a₁ 0) (lineVerts ℓ) = b := by
    ext k; dsimp only [seqInSet]; split_ifs with hk
    · rw [← hb0, rayInSet_lineVerts hb_geo hb_range (hb0 ▸ hb1), Int.toNat_of_nonneg hk]
    · have hbr0 : br 0 = a₁ 0 := by simp [br, hb0]
      have hbr1 : nextVertexInSet (lineVerts ℓ) (rayInSet (br 0) (br 0) (lineVerts ℓ) 1) (br 0) =
          br 1 := by
        rw [hbr0, hb1, ← hb0]; exact nextVertexInSet_lineVerts hbr_geo hbr_range 0
      rw [← hbr0, rayInSet_lineVerts hbr_geo hbr_range hbr1]; dsimp only [br]
      rw [Int.ofNat_toNat, max_eq_left (by omega), neg_neg]
  have ha10 : a₁ 0 = a₀ m₀ := by dsimp only [a₁]; rw [add_zero]
  rw [← ha10, hseq_eq]; exact ⟨hb_geo, hb_range⟩

/-- Canonical default line passing through a vertex `x : Tree3`. -/
noncomputable def defaultLineAt (x : Tree3) : Line3 :=
  have hne : (linePasses x).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    have h0 := lineMeasure_linePasses x; rw [hemp, measure_empty] at h0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 4 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
    rw [← h0] at hpos; exact lt_irrefl _ hpos
  hne.choose

/-- Reconstructs the unique line in `Line3` having vertex set `S` when `S` traces a bi-infinite
geodesic through `x`, and returns `defaultLineAt x` otherwise. -/
noncomputable def lineOfVertexSet (x : Tree3) (S : Set Tree3) : Line3 :=
  @dite _ (IsBiInfiniteGeodesic (seqInSet x S)) (Classical.propDecidable _)
    (fun h ↦ lineOfBiInfiniteGeodesic h) (fun _ ↦ defaultLineAt x)

private lemma lineOfVertexSet_lineVerts {x : Tree3} {ℓ : Line3} (hx : x ∈ lineVerts ℓ) :
    lineOfVertexSet x (lineVerts ℓ) = ℓ := by
  obtain ⟨hgeo, hrange⟩ := seqInSet_lineVerts hx
  dsimp only [lineOfVertexSet]; rw [dite_eq_left hgeo]
  exact line_ext_of_lineVerts ((lineVerts_lineOfBiInfiniteGeodesic hgeo).trans hrange)

private lemma measurable_lineOfVertexSet (x : Tree3) : Measurable (lineOfVertexSet x) := by
  classical
  have _ := countableTree3
  have hgeo_meas : MeasurableSet {S : Set Tree3 | IsBiInfiniteGeodesic (seqInSet x S)} := by
    rw [show {S : Set Tree3 | IsBiInfiniteGeodesic (seqInSet x S)} =
        ⋂ (m : ℤ) (n : ℤ), {S | tree3.dist (seqInSet x S m) (seqInSet x S n) = (m - n).natAbs} by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; rfl]
    let d : Tree3 × Tree3 → ℕ := fun p ↦ tree3.dist p.1 p.2
    have hd_meas : Measurable d := fun s _ ↦ (Set.to_countable (d ⁻¹' s)).measurableSet
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
      measurableSet_eq_fun
        (hd_meas.comp ((measurable_seqInSet x m).prodMk (measurable_seqInSet x n)))
        measurable_const
  change @Measurable (Set Tree3) Line3 _ (borel Line3) (lineOfVertexSet x)
  rw [borel_eq_generateFrom_lineCylinderSystem]; refine measurable_generateFrom ?_
  rintro S₀ (⟨u, v, _, rfl⟩ | rfl)
  · rw [show (lineOfVertexSet x) ⁻¹' linePassesBoth u v =
        ({S : Set Tree3 | IsBiInfiniteGeodesic (seqInSet x S)} ∩
          ((⋃ m : ℤ, {S | seqInSet x S m = u}) ∩ (⋃ n : ℤ, {S | seqInSet x S n = v}))) ∪
        ({S : Set Tree3 | IsBiInfiniteGeodesic (seqInSet x S)}ᶜ ∩
          {S | defaultLineAt x ∈ linePassesBoth u v}) by
      ext S; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, lineOfVertexSet]
      by_cases hgeo : IsBiInfiniteGeodesic (seqInSet x S)
      · rw [dite_eq_left hgeo]
        simp [mem_linePassesBoth_iff, lineVerts_lineOfBiInfiniteGeodesic hgeo, hgeo]
      · rw [dite_eq_right hgeo]; simp [hgeo]]
    exact (hgeo_meas.inter
        ((MeasurableSet.iUnion fun m ↦ measurableSet_eq_fun (measurable_seqInSet x m)
          measurable_const).inter
         (MeasurableSet.iUnion fun n ↦ measurableSet_eq_fun (measurable_seqInSet x n)
          measurable_const))).union
      (hgeo_meas.compl.inter (MeasurableSet.const _))
  · exact MeasurableSet.empty

/-- Measurable selector $(L_x, V_x)$ of the fastest road of $\pi$ through $x \in \mathbb{T}$
(returning a canonical default road through $x$ when no unique fastest road exists). -/
noncomputable def fastestRoadAt (π : Measure Road3) (x : Tree3) : Road3 :=
  (lineOfVertexSet x {u : Tree3 |
    fastestSpeedIn π ((linePasses x ×ˢ Set.univ) ∩ (linePasses u ×ˢ Set.univ)) =
      fastestSpeedAt π x},
   if h : 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤ then
     ⟨(fastestSpeedAt π x).toReal, ENNReal.toReal_pos h.1.ne' h.2.ne⟩
   else ⟨1, zero_lt_one⟩)

theorem measurable_fastestRoadAt (x : Tree3) :
    Measurable (fun π : Measure Road3 ↦ fastestRoadAt π x) := by
  classical
  have h1 : Measurable (fun π : Measure Road3 ↦ lineOfVertexSet x {u : Tree3 |
      fastestSpeedIn π ((linePasses x ×ˢ Set.univ) ∩ (linePasses u ×ˢ Set.univ)) =
        fastestSpeedAt π x}) :=
    (measurable_lineOfVertexSet x).comp (measurable_set_iff.mpr fun u ↦
      measurable_prop_of_measurableSet (measurableSet_eq_fun (measurable_fastestSpeedIn
        (((measurableSet_linePasses x).prod MeasurableSet.univ).inter
          ((measurableSet_linePasses u).prod MeasurableSet.univ))) (measurable_fastestSpeedAt x)))
  have hset : MeasurableSet
      {π : Measure Road3 | 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤} :=
    (measurableSet_lt measurable_const (measurable_fastestSpeedAt x)).inter
      (measurableSet_lt (measurable_fastestSpeedAt x) measurable_const)
  have hpos_all : ∀ π : Measure Road3,
      0 < if 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤ then
        (fastestSpeedAt π x).toReal else 1 := fun π ↦ by
    split_ifs with h; · exact ENNReal.toReal_pos h.1.ne' h.2.ne
    · exact zero_lt_one
  have h2 : Measurable (fun π : Measure Road3 ↦
      if h : 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤ then
        (⟨(fastestSpeedAt π x).toReal, ENNReal.toReal_pos h.1.ne' h.2.ne⟩ : SpeedPos)
      else ⟨1, zero_lt_one⟩) := by
    rw [show (fun π : Measure Road3 ↦
        if h : 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤ then
          (⟨(fastestSpeedAt π x).toReal, ENNReal.toReal_pos h.1.ne' h.2.ne⟩ : SpeedPos)
        else ⟨1, zero_lt_one⟩) =
        (Set.Ioi (0 : ℝ)).codRestrict (fun π ↦ if 0 < fastestSpeedAt π x ∧ fastestSpeedAt π x < ⊤
          then (fastestSpeedAt π x).toReal else 1) (fun π ↦ Set.mem_Ioi.mpr (hpos_all π)) by
      ext π; dsimp only [Set.codRestrict]; split_ifs <;> rfl]
    exact ((ENNReal.measurable_toReal.comp (measurable_fastestSpeedAt x)).ite hset
      measurable_const).codRestrict (fun π ↦ Set.mem_Ioi.mpr (hpos_all π))
  exact h1.prodMk h2

instance instStandardBorelSpaceLine3 : StandardBorelSpace Line3 := by
  classical
  have _ := countableTree3
  have _ : StandardBorelSpace (Tree3 → Bool) := StandardBorelSpace.pi_countable
  let toBits (S : Set Tree3) : Tree3 → Bool := fun u ↦ decide (u ∈ S)
  let ofBits (f : Tree3 → Bool) : Set Tree3 := {u | f u = true}
  have hto : Measurable toBits := measurable_pi_iff.mpr fun u ↦
    Measurable.comp (measurable_from_top (f := fun P : Prop ↦ decide P))
      (measurable_prop_of_measurableSet (measurableSet_mem_setTree3 u))
  have hof : Measurable ofBits := measurable_set_iff.mpr fun u ↦
    measurable_prop_of_measurableSet (measurableSet_eq_fun (measurable_pi_apply u) measurable_const)
  let anyV := findVertexInSet (fun _ ↦ True) root3
  let g : (Tree3 → Bool) → Line3 := fun f ↦ lineOfVertexSet (anyV (ofBits f)) (ofBits f)
  have hg : Measurable g := by
    have h1 : Measurable (fun S : Set Tree3 ↦ lineOfVertexSet (anyV S) S) := fun s hs ↦ by
      rw [show (fun S : Set Tree3 ↦ lineOfVertexSet (anyV S) S) ⁻¹' s =
          ⋃ u : Tree3, (anyV ⁻¹' {u}) ∩ ((lineOfVertexSet u) ⁻¹' s) by ext S; simp]
      exact MeasurableSet.iUnion fun u ↦
        (measurable_findVertexInSet _ root3 (measurableSet_singleton u)).inter
          (measurable_lineOfVertexSet u hs)
    exact h1.comp hof
  let f : Line3 → (Tree3 → Bool) := fun ℓ ↦ toBits (lineVerts ℓ)
  have hf : Measurable f := measurable_pi_iff.mpr fun u ↦
    Measurable.comp (measurable_from_top (f := fun P : Prop ↦ decide P))
      (measurable_prop_of_measurableSet (measurableSet_linePasses u))
  have hgf : ∀ ℓ : Line3, g (f ℓ) = ℓ := fun ℓ ↦ by
    have hbits : ofBits (f ℓ) = lineVerts ℓ := by ext u; simp [ofBits, f, toBits]
    dsimp only [g]; rw [hbits]
    obtain ⟨a, _, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
    exact lineOfVertexSet_lineVerts
      (findVertexInSet_spec ⟨a 0, trivial, ha_range ▸ ⟨0, rfl⟩⟩).2
  let Lset : Set (Tree3 → Bool) := {x | f (g x) = x}
  have hLset : MeasurableSet Lset := measurableSet_eq_fun (hf.comp hg) measurable_id
  have hStd : StandardBorelSpace Lset := hLset.standardBorel
  obtain ⟨tL, htL_borel, htL_polish⟩ := hStd
  let e : Line3 ≃ᵐ Lset :=
    { toFun := fun ℓ ↦ ⟨f ℓ, by simp [Lset, hgf]⟩
      invFun := fun x ↦ g x.1
      left_inv := hgf
      right_inv := fun x ↦ Subtype.ext x.2
      measurable_toFun := @Measurable.subtype_mk Line3 (Tree3 → Bool) _ _
        (fun x ↦ x ∈ Lset) f hf (fun ℓ ↦ by simp [Lset, hgf])
      measurable_invFun := hg.comp (Measurable.subtype_val measurable_id) }
  let t : TopologicalSpace Line3 := TopologicalSpace.induced e tL
  have hcl_emb : @Topology.IsClosedEmbedding Line3 Lset t tL e :=
    { eq_induced := rfl
      injective := e.injective
      isClosed_range := by
        rw [e.surjective.range_eq]; exact @isClosed_univ Lset tL }
  have hp : @PolishSpace Line3 t :=
    @Topology.IsClosedEmbedding.polishSpace Line3 Lset t tL htL_polish e hcl_emb
  refine ⟨t, ⟨?_⟩, hp⟩
  rw [borel_comap, ← htL_borel.measurable_eq]
  refine le_antisymm (fun s hs ↦ ⟨e '' s, ?_, e.preimage_image s⟩) e.measurable.comap_le
  have himg : e '' s = e.symm ⁻¹' s := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
  rw [himg]; exact e.symm.measurable hs

private lemma exists_fintype_sum_dirac_of_isFinite_isIntegerValued {μ : Measure Road3}
    [IsFiniteMeasure μ] (hint : μ.IsIntegerValued) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Road3),
      μ = Measure.sum fun i : ι ↦ Measure.dirac (f i) := by
  have hfin_pos : μ.positiveSingletons.Finite := by
    by_contra hinf; obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌊(μ Set.univ).toReal⌋₊ + 1)
    have hcard_le : (s.card : ℝ≥0∞) ≤ μ Set.univ :=
      calc (s.card : ℝ≥0∞) = ∑ _ ∈ s, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ a ∈ s, μ {a} :=
          Finset.sum_le_sum fun a ha ↦ hint.one_le_apply (by simpa using hs_sub ha)
        _ = μ (⋃ a ∈ s, ({a} : Set Road3)) :=
          (measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun a _ ↦ measurableSet_singleton a)).symm
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    have hreal := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hcard_le
    rw [hs_card, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at hreal
    linarith [Nat.lt_floor_add_one (μ Set.univ).toReal]
  let _ : Fintype μ.positiveSingletons := hfin_pos.fintype
  have _ : StandardBorelSpace SpeedPos := (measurableSet_Ioi (a := (0 : ℝ))).standardBorel
  exact ⟨Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : Road3)}).toNNReal⌋₊, inferInstance,
    fun p ↦ (p.1 : Road3), hint.eq_sum_dirac⟩

private lemma ae_fin_linePasses_Ici {β : ℝ} (hβ : 1 < β) (x : Tree3) :
    ∀ᵐ π ∂roadPoissonLaw β, ∀ v : SpeedPos, π (linePasses x ×ˢ Set.Ici v) < ⊤ := by
  have hq : ∀ᵐ π ∂roadPoissonLaw β, ∀ (q : ℚ) (hq : 0 < q),
      π (linePasses x ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)) < ⊤ :=
    ae_all_iff.mpr fun q ↦ ae_iff.mpr (by
      by_cases hq : 0 < q
      · simp only [hq, forall_true_left]
        simpa only [id_eq, not_lt_top_iff] using ae_iff.mp
          ((isPoissonRandomMeasure_roadPoissonLaw β).ae_lt_top
            ((measurableSet_linePasses x).prod (measurableSet_Ici_speedPos _))
            (by rw [roadIntensity_linePasses_prod_Ici hβ x _]; exact ENNReal.ofReal_lt_top))
      · simp [hq])
  filter_upwards [hq] with π hπ v
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (half_lt_self v.2)
  have hq_pos : 0 < q := Rat.cast_pos.mp (lt_trans (half_pos v.2) hq_lo)
  exact (measure_mono (Set.prod_mono_right fun _ h ↦ le_trans hq_hi.le h)).trans_lt (hπ q hq_pos)

private lemma lt_of_le_of_no_speed_ties {π : Measure Road3} (hint : π.IsIntegerValued)
    (hno_tie : ∀ v : SpeedPos, π (Set.univ ×ˢ {v}) ≤ 1) {r r₀ : Road3} (hne : r ≠ r₀)
    (hr_pos : 0 < π {r}) (hr₀_atom : π {r₀} = 1) (hle : r.2.1 ≤ r₀.2.1) : r.2.1 < r₀.2.1 := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h2 : (2 : ℝ≥0∞) ≤ π (Set.univ ×ˢ {r₀.2}) :=
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ ≤ π {r} + π {r₀} := add_le_add (hint.one_le_apply hr_pos.ne') (by rw [hr₀_atom])
      _ = π (({r} : Set Road3) ∪ {r₀}) :=
        (measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton r₀)).symm
      _ ≤ π (Set.univ ×ˢ {r₀.2}) := measure_mono fun z hz ↦ by
        rcases hz with rfl | rfl; · exact ⟨trivial, Subtype.ext heq⟩
        · exact ⟨trivial, rfl⟩
  have h21 : (2 : ℝ≥0∞) ≤ 1 := h2.trans (hno_tie r₀.2); norm_num at h21

private lemma fastestSpeedIn_lt_of_atoms_lt {μ : Measure Road3} {F : Set Road3}
    (hint : μ.IsIntegerValued) (hF_meas : MeasurableSet F) {v₀ : SpeedPos}
    (hfin_half : μ (F ∩ (Set.univ ×ˢ Set.Ici ⟨v₀.1 / 2, half_pos v₀.2⟩)) < ⊤)
    (hatoms : ∀ r ∈ F, 0 < μ {r} → r.2.1 < v₀.1) :
    fastestSpeedIn μ F < ENNReal.ofReal v₀.1 := by
  classical
  let half : SpeedPos := ⟨v₀.1 / 2, half_pos v₀.2⟩
  let B : Set Road3 := F ∩ (Set.univ ×ˢ Set.Ici half); let μB : Measure Road3 := μ.restrict B
  have : IsFiniteMeasure μB := ⟨by simp [μB, B, half, hfin_half]⟩
  obtain ⟨ι, _, f, hμB_eq⟩ :=
    exists_fintype_sum_dirac_of_isFinite_isIntegerValued (hint.restrict (A := B))
  have hex_bound : ∃ M : ℝ, M < v₀.1 ∧ ∀ i : ι, (f i).2.1 ≤ M := by
    suffices h : ∀ s : Finset ι, ∃ M : ℝ, M < v₀.1 ∧ ∀ i ∈ s, (f i).2.1 ≤ M by
      obtain ⟨M, hM_lt, hM_le⟩ := h Finset.univ
      exact ⟨M, hM_lt, fun i ↦ hM_le i (Finset.mem_univ i)⟩
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨v₀.1 / 2, half_lt_self v₀.2, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨M, hM_lt, hM_le⟩ := ih
      have h1 : (1 : ℝ≥0∞) ≤ μB {f a} := by
        dsimp only [μB]; rw [hμB_eq, Measure.sum_apply _ (measurableSet_singleton _)]
        exact le_trans (by simp) (le_tsum (fun j ↦ Measure.dirac (f j) {f a}) a)
      have hfaB : f a ∈ B := by
        by_contra hnot
        have h0 : μB {f a} = 0 := by
          rw [Measure.restrict_apply (measurableSet_singleton _),
            Set.singleton_inter_of_notMem hnot, measure_empty]
        rw [h0] at h1; simp at h1
      have hfa_lt : (f a).2.1 < v₀.1 := hatoms (f a) hfaB.1
        (lt_of_lt_of_le zero_lt_one (h1.trans (Measure.restrict_apply_le B _)))
      exact ⟨max M (f a).2.1, max_lt hM_lt hfa_lt, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_max_right _ _
        · exact (hM_le i his).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_lt, hM_le⟩ := hex_bound
  let vcut : SpeedPos := ⟨(max half.1 M + v₀.1) / 2,
    half_pos (add_pos (lt_of_lt_of_le half.2 (le_max_left _ _)) v₀.2)⟩
  have hzero_above : μ (F ∩ (Set.univ ×ˢ Set.Ici vcut)) = 0 := by
    have hmeas_cut : MeasurableSet (F ∩ (Set.univ ×ˢ Set.Ici vcut)) :=
      hF_meas.inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos vcut))
    have hsubB : F ∩ (Set.univ ×ˢ Set.Ici vcut) ⊆ B := fun r ⟨hrF, _, hrv⟩ ↦ by
      have hge : vcut.1 ≤ r.2.1 := hrv; have h1 : v₀.1 / 2 ≤ max (v₀.1 / 2) M := le_max_left _ _
      have h2 : v₀.1 / 2 ≤ v₀.1 := (half_lt_self v₀.2).le; refine ⟨hrF, trivial, ?_⟩
      change half.1 ≤ r.2.1; dsimp only [vcut, half] at hge ⊢; linarith
    have hμB_eq' : (μ.restrict B) = Measure.sum fun i ↦ Measure.dirac (f i) := hμB_eq
    rw [show μ (F ∩ (Set.univ ×ˢ Set.Ici vcut)) = (μ.restrict B) (F ∩ (Set.univ ×ˢ Set.Ici vcut))
        by rw [Measure.restrict_apply hmeas_cut, Set.inter_eq_left.mpr hsubB],
      hμB_eq', Measure.sum_apply _ hmeas_cut, tsum_eq_zero_iff.mpr]
    intro i; rw [Measure.dirac_apply' _ hmeas_cut, Set.indicator_of_notMem]
    rintro ⟨_, _, hfi_vcut⟩
    have hle_max : (f i).2.1 ≤ max half.1 M := (hM_le i).trans (le_max_right _ _)
    have hge_cut : vcut.1 ≤ (f i).2.1 := hfi_vcut
    have h3 : max (v₀.1 / 2) M < v₀.1 := max_lt (half_lt_self v₀.2) hM_lt
    dsimp only [vcut, half] at hle_max hge_cut; linarith
  refine lt_of_le_of_lt (fastestSpeedIn_le_of_measure_eq_zero hzero_above)
    ((ENNReal.ofReal_lt_ofReal_iff v₀.2).mpr ?_)
  have h3 : max (v₀.1 / 2) M < v₀.1 := max_lt (half_lt_self v₀.2) hM_lt
  dsimp only [vcut, half]; linarith

/-- Almost surely, `fastestRoadAt π x` is the unique atom of $\Pi$ through $x$ achieving
`fastestSpeedAt π x`. -/
theorem ae_fastestRoadAt_spec {β : ℝ} (hβ : 1 < β) (x : Tree3) :
    ∀ᵐ π ∂roadPoissonLaw β,
      π {fastestRoadAt π x} = 1 ∧
        (fastestRoadAt π x).1 ∈ linePasses x ∧
        ENNReal.ofReal (fastestRoadAt π x).2.1 = fastestSpeedAt π x := by
  filter_upwards [ae_fastestSpeedAt_pos_and_lt_top hβ x, ae_no_speed_ties β,
    (isPoissonRandomMeasure_roadPoissonLaw β).ae_isIntegerValued, ae_fin_linePasses_Ici hβ x] with
    π ⟨hpos, hlt⟩ hno_tie hint hfin_Ici
  have hint' : π.IsIntegerValued := hint; let E : Set Road3 := linePasses x ×ˢ Set.univ
  have hEm : MeasurableSet E := (measurableSet_linePasses x).prod MeasurableSet.univ
  have hv_pos : 0 < (fastestSpeedAt π x).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (half_lt_self hv_pos)
  have hq₀_pos : 0 < q₀ := Rat.cast_pos.mp (lt_trans (half_pos hv_pos) hq₀_lo)
  let w₀ : SpeedPos := ⟨(q₀ : ℝ), Rat.cast_pos.mpr hq₀_pos⟩
  let B₀ : Set Road3 := E ∩ (Set.univ ×ˢ Set.Ici w₀)
  have hB₀m : MeasurableSet B₀ :=
    hEm.inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos w₀))
  have hfinB₀ : IsFiniteMeasure (π.restrict B₀) :=
    ⟨by simpa [show B₀ = linePasses x ×ˢ Set.Ici w₀ by ext r; simp [B₀, E]] using hfin_Ici w₀⟩
  obtain ⟨ι, _, f, hπB₀_eq⟩ := @exists_fintype_sum_dirac_of_isFinite_isIntegerValued
    (π.restrict B₀) hfinB₀ (hint'.restrict (A := B₀))
  have hι_ne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have hzero : π B₀ = 0 := by
      rw [← Measure.restrict_apply_self, hπB₀_eq, Measure.sum_apply _ hB₀m, tsum_empty]
    have hlt_w₀ : ENNReal.ofReal w₀.1 < fastestSpeedIn π E := by
      change ENNReal.ofReal w₀.1 < fastestSpeedAt π x
      rw [← ENNReal.ofReal_toReal hlt.ne]; exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hq₀_hi
    exact not_lt_of_ge (fastestSpeedIn_le_of_measure_eq_zero hzero) hlt_w₀
  let imax : ι :=
    (Finset.univ.exists_max_image (fun i : ι ↦ (f i).2.1) Finset.univ_nonempty).choose
  have himax_ge : ∀ i : ι, (f i).2.1 ≤ (f imax).2.1 := fun i ↦
    (Finset.univ.exists_max_image (fun i : ι ↦ (f i).2.1) Finset.univ_nonempty).choose_spec.2
      i (Finset.mem_univ i)
  let r₀ : Road3 := f imax
  have h1_r₀ : (1 : ℝ≥0∞) ≤ (π.restrict B₀) {r₀} := by
    rw [hπB₀_eq, Measure.sum_apply _ (measurableSet_singleton r₀)]
    exact le_trans (by rw [Measure.dirac_apply_of_mem rfl])
      (le_tsum (fun i ↦ Measure.dirac (f i) {r₀}) imax)
  have hr₀_B₀ : r₀ ∈ B₀ := by
    by_contra hnot
    have h0 : (π.restrict B₀) {r₀} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton r₀),
        Set.singleton_inter_of_notMem hnot, measure_empty]
    rw [h0] at h1_r₀; simp at h1_r₀
  have hr₀_pos : 0 < π {r₀} :=
    lt_of_lt_of_le zero_lt_one (h1_r₀.trans (Measure.restrict_apply_le B₀ _))
  have hr₀_atom : π {r₀} = 1 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr
      (show r₀ ∈ Set.univ ×ˢ {r₀.2} from ⟨trivial, rfl⟩))).trans (hno_tie r₀.2))
      (hint'.one_le_apply hr₀_pos.ne')
  have hspeed_r₀ : fastestSpeedAt π x = ENNReal.ofReal r₀.2.1 := by
    refine le_antisymm ?_ (ofReal_le_fastestSpeedIn_of_mem hr₀_B₀.1 hr₀_pos)
    refine iSup₂_le fun q hq ↦ iSup_le fun hposq ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hq_le_w₀ : (q : ℝ) ≤ w₀.1
    · exact hq_le_w₀.trans hr₀_B₀.2.2
    · push Not at hq_le_w₀
      let wq : SpeedPos := ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩
      have hm : MeasurableSet (E ∩ (Set.univ ×ˢ Set.Ici wq)) :=
        hEm.inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos wq))
      have hposB₀ : 0 < (π.restrict B₀) (E ∩ (Set.univ ×ˢ Set.Ici wq)) := by
        rw [Measure.restrict_apply hm, Set.inter_eq_left.mpr (Set.inter_subset_inter_right _
          (Set.prod_mono_right fun _ hv ↦ le_trans hq_le_w₀.le hv))]; exact hposq
      rw [hπB₀_eq, Measure.sum_apply _ hm] at hposB₀; by_contra hlt_q; push Not at hlt_q
      have hsum0 : ∑' i : ι, (Measure.dirac (f i)) (E ∩ (Set.univ ×ˢ Set.Ici wq)) = 0 := by
        refine tsum_eq_zero_iff.mpr fun i ↦ ?_
        rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
        rintro ⟨_, _, hfi_q⟩; have hle1 : (q : ℝ) ≤ (f i).2.1 := hfi_q
        have := himax_ge i; linarith
      rw [hsum0] at hposB₀; exact lt_irrefl _ hposB₀
  have hverts_eq : {u : Tree3 |
      fastestSpeedIn π ((linePasses x ×ˢ Set.univ) ∩ (linePasses u ×ˢ Set.univ)) =
        fastestSpeedAt π x} = lineVerts r₀.1 := by
    ext u; simp only [Set.mem_ofPred_eq, ← mem_linePasses_iff]
    refine ⟨fun heq ↦ ?_, fun hu ↦ ?_⟩
    · by_contra hnotu
      let half_r₀ : SpeedPos := ⟨r₀.2.1 / 2, half_pos r₀.2.2⟩
      have hfin_u : π (((linePasses x ×ˢ Set.univ) ∩ (linePasses u ×ˢ Set.univ)) ∩
          (Set.univ ×ˢ Set.Ici half_r₀)) < ⊤ :=
        (measure_mono fun r hr ↦ by
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and] at hr ⊢
          exact ⟨hr.1.1, hr.2⟩).trans_lt (hfin_Ici half_r₀)
      have hlt_u := fastestSpeedIn_lt_of_atoms_lt hint'
        (hEm.inter ((measurableSet_linePasses u).prod MeasurableSet.univ))
        hfin_u fun r hr hr_pos ↦ lt_of_le_of_no_speed_ties hint' hno_tie
          (fun h ↦ hnotu (h ▸ (hr.2).1)) hr_pos hr₀_atom (by
            have h : ENNReal.ofReal r.2.1 ≤ fastestSpeedAt π x :=
              ofReal_le_fastestSpeedIn_of_mem hr.1 hr_pos
            rw [hspeed_r₀] at h; exact (ENNReal.ofReal_le_ofReal_iff r₀.2.2.le).mp h)
      change fastestSpeedIn π ((linePasses x ×ˢ Set.univ) ∩ (linePasses u ×ˢ Set.univ)) <
        ENNReal.ofReal r₀.2.1 at hlt_u
      rw [heq, hspeed_r₀] at hlt_u; exact lt_irrefl _ hlt_u
    · refine le_antisymm (iSup₂_le fun q hq ↦ iSup_le fun hposq ↦ le_iSup₂_of_le q hq
        (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) (lt_of_lt_of_le hposq
          (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))))) ?_
      rw [hspeed_r₀]; exact ofReal_le_fastestSpeedIn_of_mem ⟨hr₀_B₀.1, ⟨hu, trivial⟩⟩ hr₀_pos
  have hroad_eq : fastestRoadAt π x = r₀ := by
    ext
    · dsimp only [fastestRoadAt]
      rw [hverts_eq, lineOfVertexSet_lineVerts (mem_linePasses_iff.mp hr₀_B₀.1.1)]
    · dsimp only [fastestRoadAt]; split_ifs with h_if
      · simp [hspeed_r₀, ENNReal.toReal_ofReal r₀.2.2.le]
      · exact False.elim (h_if ⟨hpos, hlt⟩)
  rw [hroad_eq]; exact ⟨hr₀_atom, hr₀_B₀.1.1, hspeed_r₀.symm⟩

end FastestRoadSelector

/-! ### 3. Non-Explosion from Almost-Sure Finiteness of Driving Distance Balls (Lemma 1) -/

section NonExplosionLemma

private def hasFarGeodesicFrom (π : Measure Road3) (x : Tree3) (t : ℝ) : Prop :=
  ∀ N : ℕ, ∃ y : Tree3, tree3.dist x y = N ∧ edrivingDist π x y ≤ ENNReal.ofReal t

private lemma measurableSet_hasFarGeodesicFrom (x : Tree3) (t : ℝ) :
    MeasurableSet {π : Measure Road3 | hasFarGeodesicFrom π x t} := by
  classical
  have _ := countableTree3
  rw [show {π : Measure Road3 | hasFarGeodesicFrom π x t} =
      ⋂ N : ℕ, ⋃ y : Tree3,
        if tree3.dist x y = N then {π | edrivingDist π x y ≤ ENNReal.ofReal t} else ∅ by
    ext π; simp only [hasFarGeodesicFrom, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine forall_congr' fun N ↦ exists_congr fun y ↦ ?_
    by_cases h : tree3.dist x y = N
    · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h), Set.mem_ofPred_eq]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩
    · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), Set.mem_empty_iff_false]
      exact ⟨fun h' ↦ h h'.1, False.elim⟩]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun y ↦ ?_
  split_ifs; · exact measurableSet_le (measurable_edrivingDist x y) measurable_const
  · exact MeasurableSet.empty

/-- **Lemma 1** (`\label{subsubsec:noexplosion}`): if there exists $t > 0$ such that the driving
distance ball $\{x \in \mathbb{T} : T(\varnothing, x) \le t\}$ is almost surely finite, then
almost surely there is no ray $(\varnothing = x_0, x_1, \dots)$ with
$\sum_{n \ge 1} T(x_{n-1}, x_n) < \infty$. -/
theorem no_explosion_of_ae_finite_drivingBall {β : ℝ} (hβ : 1 < β)
    (hball : ∃ t > 0, ∀ᵐ π ∂roadPoissonLaw β,
      {x : Tree3 | drivingDist π root3 x ≤ t ∧ edrivingDist π root3 x < ⊤}.Finite) :
    ∀ᵐ π ∂roadPoissonLaw β,
      ¬ ∃ ξ : Boundary3, Summable (fun n ↦ drivingDist π (ξ n) (ξ (n + 1))) := by
  obtain ⟨t, ht, hfin_ball⟩ := hball
  have hroot_null : roadPoissonLaw β {π | hasFarGeodesicFrom π root3 t} = 0 := by
    rw [ae_iff] at hfin_ball; refine measure_mono_null (fun π hπ ↦ ?_) hfin_ball
    intro hfin; have hfar : hasFarGeodesicFrom π root3 t := hπ
    refine (Set.infinite_range_of_injective (f := fun N ↦ (hfar N).choose) fun m n hmn ↦ by
      rw [← (hfar m).choose_spec.1, ← (hfar n).choose_spec.1]
      exact congrArg (tree3.dist root3) hmn) (hfin.subset ?_)
    rintro _ ⟨N, rfl⟩; have hle := (hfar N).choose_spec.2
    exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal ht.le),
      hle.trans_lt ENNReal.ofReal_lt_top⟩
  have hx_null (x : Tree3) : roadPoissonLaw β {π | hasFarGeodesicFrom π x t} = 0 := by
    obtain ⟨φ, hφr, _⟩ := exists_aut_pair_of_dist_eq
      (x := root3) (y := root3) (x' := x) (y' := x) (by simp only [SimpleGraph.dist_self])
    have hpre : (Measure.map (autRoad φ)) ⁻¹' {π | hasFarGeodesicFrom π x t} =
        {π | hasFarGeodesicFrom π root3 t} := by
      ext π; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hasFarGeodesicFrom]
      refine forall_congr' fun N ↦ ⟨fun ⟨y, hdy, hty⟩ ↦ ?_, fun ⟨y, hdy, hty⟩ ↦ ?_⟩
      · exact ⟨φ.symm y, by rw [← φ.dist_eq, φ.apply_symm_apply, hφr]; exact hdy,
          by rw [← edrivingDist_map_autRoad π φ, hφr, φ.apply_symm_apply]; exact hty⟩
      · exact ⟨φ y, by rw [← hφr, φ.dist_eq]; exact hdy,
          by rw [← hφr, edrivingDist_map_autRoad]; exact hty⟩
    have hmap_meas : Measurable (fun π : Measure Road3 ↦ Measure.map (autRoad φ) π) :=
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simpa only [Measure.map_apply (measurable_autRoad φ) hs] using
          Measure.measurable_coe ((measurable_autRoad φ) hs)
    rw [← map_autRoad_roadPoissonLaw β φ,
      Measure.map_apply hmap_meas (measurableSet_hasFarGeodesicFrom x t), hpre, hroot_null]
  have _ := countableTree3
  have hno_far : ∀ᵐ π ∂roadPoissonLaw β, ∀ x : Tree3, ¬ hasFarGeodesicFrom π x t :=
    ae_all_iff.mpr fun x ↦ ae_iff.mpr (by simpa using hx_null x)
  filter_upwards [ae_edrivingDist_lt_top hβ, hno_far] with π hlt_top hno_far ⟨ξ, hsum⟩
  let g : ℕ → ℝ := fun n ↦ drivingDist π (ξ n) (ξ (n + 1)); have hg_sum : Summable g := hsum
  have htend : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, drivingDist π (ξ (m + k)) (ξ (m + k + 1)))
      atTop (𝓝 0) := by
    have htail : ∀ m : ℕ, ∑' k : ℕ, g (m + k) =
        (∑' n : ℕ, g n) - ∑ i ∈ Finset.range m, g i := fun m ↦ eq_sub_of_add_eq'
      (by simpa [add_comm, add_left_comm, add_assoc] using hg_sum.sum_add_tsum_nat_add m)
    simpa [g, htail] using
      (tendsto_const_nhds (x := ∑' n : ℕ, g n)).sub hg_sum.hasSum.tendsto_sum_nat
  obtain ⟨m, hm⟩ := Eventually.exists (htend.eventually (gt_mem_nhds ht))
  have hdist_ray (k : ℕ) : tree3.dist root3 (ξ k) = k := by
    rw [← vertexLength_root3]; exact ξ.vertexLength_apply k
  refine hno_far (ξ m) fun N ↦ ⟨ξ (m + N), ?_, ?_⟩
  · have hanc := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
      (ξ.isAncestor_apply_of_le (by omega : m ≤ m + N))
    rw [hdist_ray m, hdist_ray (m + N)] at hanc; omega
  · have hseg : edrivingDist π (ξ m) (ξ (m + N)) =
        ∑ k ∈ Finset.range N, edrivingDist π (ξ (m + k)) (ξ (m + k + 1)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (ξ.isAncestor_apply_of_le (by omega : m ≤ m + N))
        have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (ξ.isAncestor_apply_of_le (by omega : m ≤ m + N + 1))
        have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (ξ.isAncestor_apply_of_le (by omega : m + N ≤ m + N + 1))
        rw [hdist_ray m, hdist_ray (m + N)] at h1; rw [hdist_ray m, hdist_ray (m + N + 1)] at h2
        rw [hdist_ray (m + N), hdist_ray (m + N + 1)] at h3
        have hmem_supp : ξ (m + N) ∈ (isTree_tree3.uniquePath (ξ m) (ξ (m + N + 1))).support := by
          rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]; omega
        rw [Finset.sum_range_succ, ← ih, ← add_assoc,
          edrivingDist_add_of_mem_uniquePath π hmem_supp]
    have hsum_m : Summable (fun k : ℕ ↦ drivingDist π (ξ (m + k)) (ξ (m + k + 1))) := by
      convert (summable_nat_add_iff m).mpr hsum using 1; ext k; ring_nf
    rw [hseg]
    calc ∑ k ∈ Finset.range N, edrivingDist π (ξ (m + k)) (ξ (m + k + 1)) =
          ∑ k ∈ Finset.range N, ENNReal.ofReal (drivingDist π (ξ (m + k)) (ξ (m + k + 1))) :=
        Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (hlt_top _ _).ne).symm
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, drivingDist π (ξ (m + k)) (ξ (m + k + 1))) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).symm
      _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal
        ((Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ ENNReal.toReal_nonneg) hsum_m).trans
          hm.le)

end NonExplosionLemma

/-! ### 4. Slivnyak–Mecke Conditioning on the Fastest Road Through a Vertex (Lemma 2) -/

section FastestRoadMecke

private lemma dirac_le_of_one_le_singleton {π : Measure Road3} {a : Road3} (h : 1 ≤ π {a}) :
    Measure.dirac a ≤ π :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.dirac_apply' _ hs]; by_cases ha : a ∈ s
    · simp only [ha, Set.indicator_of_mem, Pi.one_apply]
      exact h.trans (measure_mono (Set.singleton_subset_iff.mpr ha))
    · simp [ha]

/-- **Lemma 2 (`\label{lem:mecke'}`, insertion form)**: for every $x \in \mathbb{T}$ and
measurable $F : (\mathbb{L} \times \mathbb{R}_+^*) \times \mathbb{M} \to [0, \infty]$,
$$\mathbb{E}[F(L_x, V_x; \Pi)] = \int_{\langle x \rangle \times \mathbb{R}_+^*}
  \mathbb{E}[F(\ell, v; (\ell, v) \oplus \Pi) \mathbf{1}_{V_x < v}]\,\mathrm{d}\nu(\ell, v).$$ -/
theorem lintegral_fastestRoadAt {β : ℝ} (hβ : 1 < β) (x : Tree3)
    {F : Road3 × Measure Road3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ π, F (fastestRoadAt π x, π) ∂roadPoissonLaw β =
      ∫⁻ r in linePasses x ×ˢ Set.univ,
        ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal r.2.1},
          F (r, π + Measure.dirac r) ∂roadPoissonLaw β ∂roadIntensity β := by
  let S : Set (Road3 × Measure Road3) :=
    {p | p.1.1 ∈ linePasses x ∧ fastestSpeedAt p.2 x < ENNReal.ofReal p.1.2.1}
  have hSm : MeasurableSet S :=
    ((measurableSet_linePasses x).preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_lt ((measurable_fastestSpeedAt x).comp measurable_snd)
        (ENNReal.measurable_ofReal.comp
          (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst))))
  let g : Road3 × Measure Road3 → ℝ≥0∞ := S.indicator fun p ↦ F (p.1, p.2 + Measure.dirac p.1)
  have hg : Measurable g :=
    (hF.comp (measurable_fst.prodMk
      (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)))).indicator hSm
  have hmecke := (isPoissonRandomMeasure_roadPoissonLaw β).lintegral_reduced_mecke hg
  have hlhs : ∫⁻ π, ∫⁻ r, g (r, π - Measure.dirac r) ∂π ∂roadPoissonLaw β =
      ∫⁻ π, F (fastestRoadAt π x, π) ∂roadPoissonLaw β := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_fastestRoadAt_spec hβ x, ae_no_speed_ties β,
      (isPoissonRandomMeasure_roadPoissonLaw β).ae_isIntegerValued,
      (isPoissonRandomMeasure_roadPoissonLaw β).ae_sigmaFinite,
      ae_fin_linePasses_Ici hβ x] with
      π ⟨hr₀_atom, hr₀_x, hr₀_speed⟩ hno_tie hint hsf hfin_Ici
    have _ : StandardBorelSpace SpeedPos := (measurableSet_Ioi (a := (0 : ℝ))).standardBorel
    have hsf' : SigmaFinite π := hsf; let r₀ : Road3 := fastestRoadAt π x
    have hr₀_mem_pos : r₀ ∈ π.positiveSingletons :=
      (Measure.mem_positiveSingletons_iff π r₀).mpr (by rw [hr₀_atom]; exact one_ne_zero)
    have hint' : π.IsIntegerValued := hint
    have hr₀_dirac_le : Measure.dirac r₀ ≤ π := dirac_le_of_one_le_singleton (by rw [hr₀_atom])
    nth_rw 1 [hint'.eq_sum_smul_dirac]; rw [lintegral_sum_measure]
    have hsingle : ∀ a : π.positiveSingletons, a ≠ ⟨r₀, hr₀_mem_pos⟩ →
        ∫⁻ r, g (r, π - Measure.dirac r) ∂(π {(a : Road3)} • Measure.dirac (a : Road3)) = 0 := by
      intro a ha; rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_eq_zero]
      right; refine Set.indicator_of_notMem ?_ _; rintro ⟨hax, ha_fast⟩
      have hne_r : (a : Road3) ≠ r₀ := fun h ↦ ha (Subtype.ext h)
      have ha_ne : π {(a : Road3)} ≠ 0 := (Measure.mem_positiveSingletons_iff π a.1).mp a.2
      have hr₀_rem : 0 < (π - Measure.dirac (a : Road3)) {r₀} := by
        rw [Measure.sub_apply (measurableSet_singleton r₀)
            (dirac_le_of_one_le_singleton (hint'.one_le_apply ha_ne)),
          Measure.dirac_apply' _ (measurableSet_singleton r₀),
          Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne_r), tsub_zero, hr₀_atom]
        exact zero_lt_one
      have hge_r₀ := ofReal_le_fastestSpeedIn_of_mem
        (show r₀ ∈ linePasses x ×ˢ Set.univ from ⟨hr₀_x, trivial⟩) hr₀_rem
      have hle_r₀ : (a : Road3).2.1 ≤ r₀.2.1 := by
        have hle : ENNReal.ofReal (a : Road3).2.1 ≤ fastestSpeedAt π x :=
          ofReal_le_fastestSpeedIn_of_mem
            (show (a : Road3) ∈ linePasses x ×ˢ Set.univ from ⟨hax, trivial⟩)
            (pos_iff_ne_zero.mpr ha_ne)
        rw [← hr₀_speed] at hle; exact (ENNReal.ofReal_le_ofReal_iff r₀.2.2.le).mp hle
      have hlt_real :=
        (ENNReal.ofReal_lt_ofReal_iff (a : Road3).2.2).mp (lt_of_le_of_lt hge_r₀ ha_fast)
      linarith
    rw [tsum_eq_single ⟨r₀, hr₀_mem_pos⟩ hsingle, lintegral_smul_measure, lintegral_dirac,
      hr₀_atom, one_smul]
    let half_r₀ : SpeedPos := ⟨r₀.2.1 / 2, half_pos r₀.2.2⟩
    have hfin_half : (π - Measure.dirac r₀)
        ((linePasses x ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.Ici half_r₀)) < ⊤ := by
      refine (Measure.sub_le (μ := π) (ν := Measure.dirac r₀) _).trans_lt ?_
      rw [show (linePasses x ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.Ici half_r₀) =
        linePasses x ×ˢ Set.Ici half_r₀ by ext r; simp]
      exact hfin_Ici half_r₀
    have hmem_S : (r₀, π - Measure.dirac r₀) ∈ S := by
      refine ⟨hr₀_x, fastestSpeedIn_lt_of_atoms_lt (hint'.sub_dirac r₀)
        ((measurableSet_linePasses x).prod MeasurableSet.univ) hfin_half fun r hr hr_pos ↦ ?_⟩
      have hne_r₀ : r ≠ r₀ := by
        rintro rfl; rw [Measure.sub_apply (measurableSet_singleton r₀) hr₀_dirac_le,
          Measure.dirac_apply_of_mem rfl, hr₀_atom, tsub_self] at hr_pos
        exact lt_irrefl _ hr_pos
      have hrπ_pos : 0 < π {r} :=
        lt_of_lt_of_le hr_pos (Measure.sub_le (μ := π) (ν := Measure.dirac r₀) {r})
      exact lt_of_le_of_no_speed_ties hint' hno_tie hne_r₀ hrπ_pos hr₀_atom (by
        have h : ENNReal.ofReal r.2.1 ≤ fastestSpeedAt π x :=
          ofReal_le_fastestSpeedIn_of_mem hr hrπ_pos
        rw [← hr₀_speed] at h; exact (ENNReal.ofReal_le_ofReal_iff r₀.2.2.le).mp h)
    dsimp only [g]; rw [Set.indicator_of_mem hmem_S, Measure.sub_add_cancel_of_le hr₀_dirac_le]
  have hrhs : ∫⁻ r, ∫⁻ π, g (r, π) ∂roadPoissonLaw β ∂roadIntensity β =
      ∫⁻ r in linePasses x ×ˢ Set.univ,
        ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal r.2.1},
          F (r, π + Measure.dirac r) ∂roadPoissonLaw β ∂roadIntensity β := by
    rw [← lintegral_indicator ((measurableSet_linePasses x).prod MeasurableSet.univ)]
    refine lintegral_congr fun r ↦ ?_
    by_cases hrx : r.1 ∈ linePasses x
    · simp only [show r ∈ linePasses x ×ˢ (Set.univ : Set SpeedPos) from ⟨hrx, trivial⟩,
        Set.indicator_of_mem]
      rw [← lintegral_indicator (measurableSet_lt (measurable_fastestSpeedAt x) measurable_const)]
      refine lintegral_congr fun π ↦ ?_
      by_cases hπ : fastestSpeedAt π x < ENNReal.ofReal r.2.1
      · have hpS : (r, π) ∈ S := ⟨hrx, hπ⟩; simp [g, hpS, hπ]
      · have hpS : (r, π) ∉ S := fun h ↦ hπ (Set.mem_ofPred.mp h).2; simp [g, hpS, hπ]
    · simp only [show r ∉ linePasses x ×ˢ (Set.univ : Set SpeedPos) from fun h ↦ hrx h.1,
        not_false_eq_true, Set.indicator_of_notMem, g,
        Set.indicator_of_notMem (fun h : (r, _) ∈ S ↦ hrx h.1), lintegral_zero]
  exact hlhs.symm.trans (hmecke.trans hrhs)

/-- **Lemma 2 (`\label{lem:mecke'}`, reduced Palm form)**: for every $x \in \mathbb{T}$ and
measurable $G : (\mathbb{L} \times \mathbb{R}_+^*) \times \mathbb{M} \to [0, \infty]$,
$$\mathbb{E}[G(L_x, V_x; \Pi \ominus (L_x, V_x))] = \int_{\langle x \rangle \times \mathbb{R}_+^*}
  \mathbb{E}[G(\ell, v; \Pi) \mathbf{1}_{V_x < v}]\,\mathrm{d}\nu(\ell, v).$$ -/
theorem lintegral_fastestRoadAt_sub_dirac {β : ℝ} (hβ : 1 < β) (x : Tree3)
    {G : Road3 × Measure Road3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ π, G (fastestRoadAt π x, π - Measure.dirac (fastestRoadAt π x)) ∂roadPoissonLaw β =
      ∫⁻ r in linePasses x ×ˢ Set.univ,
        ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal r.2.1},
          G (r, π) ∂roadPoissonLaw β ∂roadIntensity β := by
  let E : ℕ → Set Road3 := spanningSets (roadIntensity β)
  let Ψ : Road3 × Measure Road3 → Measure Road3 := fun p ↦
    {q : Road3 × Measure Road3 | ∀ n, q.2 (E n) < ∞}.indicator
      (fun q ↦ q.2 - Measure.dirac q.1) p
  have hΨ : Measurable Ψ := Measure.measurable_indicator_forall_lt_top_sub_dirac
    (measurableSet_spanningSets (roadIntensity β)) (iUnion_spanningSets (roadIntensity β))
  let F : Road3 × Measure Road3 → ℝ≥0∞ := fun p ↦ G (p.1, Ψ p)
  have hF : Measurable F := hG.comp (measurable_fst.prodMk hΨ)
  have hae : ∀ᵐ π ∂roadPoissonLaw β, ∀ n, π (E n) < ∞ :=
    ae_all_iff.mpr fun n ↦ (isPoissonRandomMeasure_roadPoissonLaw β).ae_lt_top
      (measurableSet_spanningSets (roadIntensity β) n)
      (measure_spanningSets_lt_top (roadIntensity β) n)
  have hlhs :
      ∫⁻ π, G (fastestRoadAt π x, π - Measure.dirac (fastestRoadAt π x)) ∂roadPoissonLaw β =
      ∫⁻ π, F (fastestRoadAt π x, π) ∂roadPoissonLaw β := by
    refine lintegral_congr_ae (hae.mono fun π hπ ↦ ?_)
    have hmem : (fastestRoadAt π x, π) ∈ {q : Road3 × Measure Road3 | ∀ n, q.2 (E n) < ∞} := hπ
    dsimp only [F, Ψ]; rw [Set.indicator_of_mem hmem]
  have hrhs :
      (∫⁻ r in linePasses x ×ˢ Set.univ,
        ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal r.2.1},
          F (r, π + Measure.dirac r) ∂roadPoissonLaw β ∂roadIntensity β) =
      ∫⁻ r in linePasses x ×ˢ Set.univ,
        ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal r.2.1},
          G (r, π) ∂roadPoissonLaw β ∂roadIntensity β := by
    refine setLIntegral_congr_fun ((measurableSet_linePasses x).prod MeasurableSet.univ)
      fun r _ ↦ ?_
    have hm_set : MeasurableSet {π : Measure Road3 | fastestSpeedAt π x < ENNReal.ofReal r.2.1} :=
      measurableSet_lt (measurable_fastestSpeedAt x) measurable_const
    rw [← lintegral_indicator hm_set, ← lintegral_indicator hm_set]
    refine lintegral_congr_ae (hae.mono fun π hπ ↦ ?_)
    by_cases hmem : fastestSpeedAt π x < ENNReal.ofReal r.2.1
    · simp only [Set.mem_ofPred_eq, hmem, Set.indicator_of_mem]
      have hadd : (r, π + Measure.dirac r) ∈ {q : Road3 × Measure Road3 | ∀ n, q.2 (E n) < ∞} :=
        fun n ↦ by
          rw [add_apply]
          exact ENNReal.add_lt_top.mpr ⟨hπ n, (measure_mono (Set.subset_univ _)).trans_lt
            (by rw [Measure.dirac_apply_of_mem (Set.mem_univ r)]; exact ENNReal.one_lt_top)⟩
      dsimp only [F, Ψ]; rw [Set.indicator_of_mem hadd, Measure.add_dirac_sub_dirac]
    · simp [hmem]
  exact hlhs.trans ((lintegral_fastestRoadAt hβ x hF).trans hrhs)

end FastestRoadMecke

end Papers.arxiv_2310_09286
