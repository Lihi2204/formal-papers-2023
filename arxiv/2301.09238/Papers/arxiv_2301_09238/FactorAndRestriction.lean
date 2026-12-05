module

/- Source paper attribution (adapted work):
   Adapted from: Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   "Entropy of local homeomorphisms with applications to infinite alphabet shift spaces",
   arXiv:2301.09238 (published in Int. Math. Res. Not., 2023,
   https://doi.org/10.1093/imrn/rnad205), https://arxiv.org/abs/2301.09238.
   Copyright (c) 2023 Daniel Gonçalves, Danilo Royer, and Felipe Augusto Tasca,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2301_09238.MetricEntropy

/-!
# Uniform Factor Maps, Open Invariant Restrictions, and Metric-Entropy Witnesses

Metric entropy monotonicity under uniformly continuous factor maps, restriction formulas on finite
open invariant covers and disjoint decompositions, and concrete dynamical-distance and entropy
witnesses on `[0, 1)`, Cantor space `ℕ → Bool`, and discrete/Euclidean `ℝ`.

## Main declarations

* `Papers.arxiv_2301_09238.DR.factorMap_orbitDomainIndices_apply`,
  `Papers.arxiv_2301_09238.DR.sspanCard_le_of_uniformFactor`,
  `Papers.arxiv_2301_09238.DR.metricCompactEntropy_le_of_uniformFactor`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_le_of_uniformFactor`: metric entropy decreases under
  uniformly continuous compact-covering factor maps.
* `Papers.arxiv_2301_09238.DR.restrict_orbitDomainIndices`,
  `Papers.arxiv_2301_09238.DR.restrict_dynDist`,
  `Papers.arxiv_2301_09238.DR.restrict_ssepCard_le`,
  `Papers.arxiv_2301_09238.DR.metricCompactEntropy_restrict_le`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_restrict_le`,
  `Papers.arxiv_2301_09238.DR.iSup_metricEntropy_restrict_le`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_eq_iSup_restrict_of_isClosed`,
  `Papers.arxiv_2301_09238.DR.metricEntropy_eq_iSup_restrict_of_pairwiseDisjoint`: entropy bounds
  and finite-cover supremum identities for open invariant restrictions.
* `Papers.arxiv_2301_09238.halfDoublingMap_dynDist_three_zero_six_twentyfifths`,
  `Papers.arxiv_2301_09238.halfDoublingMap_dynDist_three_zero_quarter`,
  `Papers.arxiv_2301_09238.halfDoublingMap_dynDist_three_quarter_six_twentyfifths`,
  `Papers.arxiv_2301_09238.halfDoublingMap_dynDist_three_not_triangle`: failure of the triangle
  inequality for `dynDist 3` on `halfDoublingMap`.
* `Papers.arxiv_2301_09238.cantorBoolMetric`, `Papers.arxiv_2301_09238.cantorBlockShift`,
  `Papers.arxiv_2301_09238.cantorBlockShift_dom`,
  `Papers.arxiv_2301_09238.isClopen_cantorBlockShift_dom`,
  `Papers.arxiv_2301_09238.cantorBlockShift_iterDom`,
  `Papers.arxiv_2301_09238.cantorBlockShift_iter_apply`,
  `Papers.arxiv_2301_09238.cantorBlockShift_dynDist_two_not_triangle`: clopen-domain Cantor-space
  block shift whose `dynDist 2` still fails the triangle inequality.
* `Papers.arxiv_2301_09238.discreteRealMetric`,
  `Papers.arxiv_2301_09238.metricUniformlyContWrt_discreteRealMetric_real`,
  `Papers.arxiv_2301_09238.not_metricUniformlyContWrt_real_discreteRealMetric`,
  `Papers.arxiv_2301_09238.metricEntropy_discreteRealDoublingMap`,
  `Papers.arxiv_2301_09238.metricEntropy_realDoublingMap`,
  `Papers.arxiv_2301_09238.example_uniformContinuous_not_factor_entropy_increase`: exact metric
  entropies `0` and `ENNReal.ofReal (Real.log 2)` for the doubling map under discrete and
  Euclidean metrics, showing that compact covering cannot be omitted from factor-map entropy
  monotonicity.

## Source correspondence

* `main.tex` (Sections 3, 4, and 5):
  * `\label{contraexemplo}`: `halfDoublingMap_dynDist_three_zero_six_twentyfifths`,
    `halfDoublingMap_dynDist_three_zero_quarter`,
    `halfDoublingMap_dynDist_three_quarter_six_twentyfifths`,
    `halfDoublingMap_dynDist_three_not_triangle`.
  * `\label{siri}`: `cantorBoolMetric`, `cantorBlockShift`, `isClopen_cantorBlockShift_dom`,
    `cantorBlockShift_iterDom`, `cantorBlockShift_iter_apply`,
    `cantorBlockShift_dynDist_two_not_triangle`.
  * `\label{ex1}`: `discreteRealMetric`, `metricUniformlyContWrt_discreteRealMetric_real`,
    `not_metricUniformlyContWrt_real_discreteRealMetric`,
    `metricEntropy_discreteRealDoublingMap`, `metricEntropy_realDoublingMap`.
  * `\label{factorentropy}`: `DR.factorMap_orbitDomainIndices_apply`,
    `DR.sspanCard_le_of_uniformFactor`,
    `DR.metricCompactEntropy_le_of_uniformFactor`,
    `DR.metricEntropy_le_of_uniformFactor`,
    `example_uniformContinuous_not_factor_entropy_increase`.
  * `\label{prop:entropy-restriction}`: `DR.restrict_orbitDomainIndices`,
    `DR.restrict_dynDist`, `DR.restrict_ssepCard_le`,
    `DR.metricCompactEntropy_restrict_le`,
    `DR.metricEntropy_restrict_le`,
    `DR.iSup_metricEntropy_restrict_le`,
    `DR.metricEntropy_eq_iSup_restrict_of_isClosed`,
    `DR.metricEntropy_eq_iSup_restrict_of_pairwiseDisjoint`.

## Formalization Notes

* In `\label{siri}` (`Example 3.3`), the preprint indexes `X = \prod_{n=0}^{\infty} \{0, 1\}` from
  `0` while defining `[0^n] = \{(x_j)_j \in X : x_j = 0 \text{ for each } 1 \le j \le n\}`. With
  `1 \le j \le 3`, the `3`-shift `\sigma((x_i)_i) = (x_{i+3})_i` forgets coordinate `x_0` and
  the point `x = 000111\dots` lies outside `Dom(\sigma)` because `x_3 = 1`. Interpreting `[0^n]`
  with `0`-based indexing `0 \le j < n` makes `\sigma : [0^3] \to X` a homeomorphism onto `X` and
  yields `d_2(x, y) = 1` and `d_2(x, z) = d_2(z, y) = 1/4`.
* In `\label{factorentropy}`, the preprint chooses `\delta > 0` with
  `d(x, y) < \delta \implies d(\phi(x), \phi(y)) < \varepsilon` and applies it to spanning points
  satisfying `d_n(a, x) \le \delta`; using `\delta / 2` ensures the strict bound `< \delta`.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2301_09238

open PaperLib.Dynamics PaperLib.Dynamics.DeaconuRenaultMap

private lemma limsup_add_le_ennreal {α : Type*} {l : Filter α} (u v : α → ℝ≥0∞) :
    Filter.limsup (fun x ↦ u x + v x) l ≤ Filter.limsup u l + Filter.limsup v l := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top (Filter.limsup u l) with hu_top | hu_fin
  · rw [hu_top, top_add] at hc; exact absurd hc (not_lt_of_ge le_top)
  rcases eq_top_or_lt_top (Filter.limsup v l) with hv_top | hv_fin
  · rw [hv_top, add_top] at hc; exact absurd hc (not_lt_of_ge le_top)
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  set Lu := Filter.limsup u l; set Lv := Filter.limsup v l
  lift Lu to ℝ≥0 using hu_fin.ne with a ha
  lift Lv to ℝ≥0 using hv_fin.ne with b hb
  lift c to ℝ≥0 using hc_fin.ne with c' hc'
  have hlt : (a : ℝ) + b < c' := by
    exact_mod_cast ENNReal.coe_lt_coe.mp (by simpa [ENNReal.coe_add] using hc)
  let δ : ℝ≥0 := ⟨(c' - (a + b : ℝ)) / 2, by linarith⟩
  have hδ_pos : 0 < δ := by change (0 : ℝ) < (c' - (a + b : ℝ)) / 2; linarith
  have ha_lt : Filter.limsup u l < ((a + δ : ℝ≥0) : ℝ≥0∞) := by
    change Lu < _; rw [← ha]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right a hδ_pos)
  have hb_lt : Filter.limsup v l < ((b + δ : ℝ≥0) : ℝ≥0∞) := by
    change Lv < _; rw [← hb]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right b hδ_pos)
  have hsum_eq : ((a + δ : ℝ≥0) : ℝ≥0∞) + ((b + δ : ℝ≥0) : ℝ≥0∞) = (c' : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; apply NNReal.coe_injective
    have hδr : (δ : ℝ) = ((c' : ℝ) - ((a : ℝ) + (b : ℝ))) / 2 := rfl
    push_cast; linarith
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt ha_lt,
    Filter.eventually_lt_of_limsup_lt hb_lt] with x hux hvx
  exact (add_le_add hux.le hvx.le).trans_eq hsum_eq

private lemma limsup_cardLog_div_nat_eq_zero {c : ℕ∞} (hc : c ≠ ⊤) :
    Filter.limsup (fun n : ℕ ↦ cardLog c / (n : ℝ≥0∞)) Filter.atTop = 0 := by
  have hc' : cardLog c ≠ ⊤ := by simp [hc]
  have htend : Filter.Tendsto (fun n : ℕ ↦ cardLog c / (n : ℝ≥0∞)) Filter.atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc')
  exact htend.limsup_eq

/-! ### 1. Factor Maps Decrease Metric Entropy -/

namespace DR

section FactorEntropy

/-- A factor map preserves orbit domain index sets at every point. -/
theorem factorMap_orbitDomainIndices_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (hφ : IsFactorMap S T φ) (n : ℕ) (x : X) :
    DR.orbitDomainIndices T n (φ x) = DR.orbitDomainIndices S n x := by
  ext i
  simp only [DR.mem_orbitDomainIndices, ← hφ.preimage_iterDom_eq i,
    Set.mem_preimage]


/-- Under a continuous factor map `φ` sending `K_X` onto `K_Y`, uniform control at `(δ, ε)`
transfers `(n, δ / 2)`-spanning sets on `K_X` to `(n, ε)`-spanning sets on `K_Y`. -/
theorem sspanCard_le_of_uniformFactor {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (hφ : IsFactorMap S T φ) {K_X : Set X} {K_Y : Set Y} (himg : φ '' K_X = K_Y)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (huc : ∀ ⦃x₁ x₂ : X⦄, dist x₁ x₂ < δ → dist (φ x₁) (φ x₂) < ε) (n : ℕ) :
    DR.sspanCard T n ε K_Y ≤ DR.sspanCard S n (δ / 2) K_X := by
  refine iSup_le fun F ↦ iSup_le fun hF_closed ↦ iSup_le fun hF_sub ↦ ?_
  have hpre_closed : IsClosed (φ ⁻¹' F) := hF_closed.preimage hφ.1
  have hpre_sub : φ ⁻¹' F ⊆ S.iterDom (n - 1) := by
    rw [← hφ.preimage_iterDom_eq (n - 1)]
    exact Set.preimage_mono hF_sub
  refine le_trans ?_ (le_iSup₂_of_le (φ ⁻¹' F) hpre_closed (le_iSup_of_le hpre_sub le_rfl))
  refine (DR.le_spanCard_iff S).mpr fun B hB ↦ ?_
  have hB_img : DR.IsSpanning T (K_Y ∩ F) n ε (φ '' B) := by
    refine ⟨?_, fun z ⟨hzK, hzF⟩ ↦ ?_⟩
    · rintro _ ⟨x, hxB, rfl⟩
      have hx := hB.1 hxB
      exact ⟨himg ▸ ⟨x, hx.1, rfl⟩, hx.2⟩
    · obtain ⟨x, hxK, rfl⟩ : z ∈ φ '' K_X := himg ▸ hzK
      obtain ⟨a, haB, hax⟩ := hB.2 x ⟨hxK, hzF⟩
      refine ⟨φ a, ⟨a, haB, rfl⟩, ?_⟩
      cases n with
      | zero => simpa using hε
      | succ m =>
        rw [DR.dynDist_le_iff T (Nat.succ_pos m)]
        intro i hix hia
        rw [factorMap_orbitDomainIndices_apply hφ] at hix hia
        have hx_dom : x ∈ S.iterDom i := ((DR.mem_orbitDomainIndices S).mp hix).2
        have ha_dom : a ∈ S.iterDom i := ((DR.mem_orbitDomainIndices S).mp hia).2
        rw [hφ.apply_iter i hx_dom, hφ.apply_iter i ha_dom]
        have hdist_lt : dist (S.toFun^[i] x) (S.toFun^[i] a) < δ :=
          (DR.dist_iter_le_dynDist S hix hia).trans_lt (hax.trans_lt (half_lt_self hδ))
        exact (huc hdist_lt).le
  exact (DR.spanCard_le_encard T hB_img).trans (Set.encard_image_le φ B)

/-- Compact-set metric entropy decreases under uniformly continuous factor maps. -/
theorem metricCompactEntropy_le_of_uniformFactor {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (hφ : IsFactorMap S T φ) (huc : UniformContinuous φ) {K_X : Set X} {K_Y : Set Y}
    (himg : φ '' K_X = K_Y) :
    DR.metricCompactEntropy T K_Y ≤ DR.metricCompactEntropy S K_X := by
  rw [DR.metricCompactEntropy_eq_sspan T, DR.metricCompactEntropy_eq_sspan S]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)).trans
    (le_iSup₂_of_le (δ / 2) (half_pos hδ) le_rfl)
  exact ENNReal.div_le_div_right
    (cardLog_mono (sspanCard_le_of_uniformFactor hφ himg hε.le hδ (fun _ _ h ↦ hδuc h) n))
    (n : ℝ≥0∞)

/-- Metric entropy decreases under uniformly continuous factor maps. -/
theorem metricEntropy_le_of_uniformFactor {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (hφ : IsFactorMap S T φ) (huc : UniformContinuous φ) :
    DR.metricEntropy T ≤ DR.metricEntropy S := by
  refine iSup₂_le fun K_Y hK_Y ↦ ?_
  obtain ⟨K_X, hK_X, himg⟩ := hφ.2.1 hK_Y
  exact (metricCompactEntropy_le_of_uniformFactor hφ huc himg).trans
    (DR.metricCompactEntropy_le_metricEntropy S hK_X)

end FactorEntropy

end DR

/-! ### 2. Metric Entropy of Open Invariant Restrictions -/

section RestrictionEntropy

namespace DR

/-- Orbit domain index sets of `S.restrict hY_open hY_inv` agree with those of `S`. -/
theorem restrict_orbitDomainIndices {X : Type*} [TopologicalSpace X] (S : DeaconuRenaultMap X)
    {Y : Set X} (hY_open : IsOpen Y) (hY_inv : S.IsInvariant Y) (n : ℕ) (y : Y) :
    (DR.orbitDomainIndices (S.restrict hY_open hY_inv)) n y = DR.orbitDomainIndices S n y.1 := by
  ext i
  simp only [mem_orbitDomainIndices, restrict_mem_iterDom_iff]

/-- Dynamical distances of `S.restrict hY_open hY_inv` agree with those of `S`. -/
theorem restrict_dynDist {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)
    {Y : Set X} (hY_open : IsOpen Y) (hY_inv : S.IsInvariant Y) (n : ℕ) (y₁ y₂ : Y) :
    (DR.dynDist (S.restrict hY_open hY_inv)) n y₁ y₂ = DR.dynDist S n y₁.1 y₂.1 := by
  cases n with
  | zero => simp [dynDist_zero]
  | succ m =>
    let R := S.restrict hY_open hY_inv
    refine le_antisymm ?_ ?_
    · rw [DR.dynDist_le_iff R (Nat.succ_pos m)]
      intro i hi₁ hi₂
      have hy₁ : y₁ ∈ R.iterDom i := ((DR.mem_orbitDomainIndices R).mp hi₁).2
      have hy₂ : y₂ ∈ R.iterDom i := ((DR.mem_orbitDomainIndices R).mp hi₂).2
      rw [Subtype.dist_eq, S.restrict_iter_coe hY_open hY_inv i hy₁,
        S.restrict_iter_coe hY_open hY_inv i hy₂]
      rw [DR.restrict_orbitDomainIndices S hY_open hY_inv] at hi₁ hi₂
      exact DR.dist_iter_le_dynDist S hi₁ hi₂
    · rw [DR.dynDist_le_iff S (Nat.succ_pos m)]
      intro i hi₁ hi₂
      rw [← DR.restrict_orbitDomainIndices S hY_open hY_inv] at hi₁ hi₂
      have hy₁ : y₁ ∈ R.iterDom i := ((DR.mem_orbitDomainIndices R).mp hi₁).2
      have hy₂ : y₂ ∈ R.iterDom i := ((DR.mem_orbitDomainIndices R).mp hi₂).2
      rw [← S.restrict_iter_coe hY_open hY_inv i hy₁,
        ← S.restrict_iter_coe hY_open hY_inv i hy₂, ← Subtype.dist_eq]
      exact DR.dist_iter_le_dynDist R hi₁ hi₂

/-- `ssepCard` on `S.restrict hY_open hY_inv` is bounded above by `DR.ssepCard S` on the image
in `X`. -/
theorem restrict_ssepCard_le {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)
    {Y : Set X} (hY_open : IsOpen Y) (hY_inv : S.IsInvariant Y)
    (n : ℕ) (ε : ℝ) (K : Set Y) :
    (DR.ssepCard (S.restrict hY_open hY_inv)) n ε K ≤ DR.ssepCard S n ε (((↑) : Y → X) '' K) := by
  let R := S.restrict hY_open hY_inv
  rw [DR.ssepCard_eq_sepCard_inter_iterDom R, DR.ssepCard_eq_sepCard_inter_iterDom S,
    DR.sepCard_le_iff R]
  intro A hA
  have hA_img : DR.IsSeparated S ((((↑) : Y → X) '' K) ∩ S.iterDom (n - 1)) n ε
      (((↑) : Y → X) '' A) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hyA, rfl⟩
      have hy := hA.1 hyA
      exact ⟨⟨y, hy.1, rfl⟩, (S.restrict_mem_iterDom_iff hY_open hY_inv).mp hy.2⟩
    · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne
      rw [← DR.restrict_dynDist S hY_open hY_inv]
      exact hA.2 y₁ hy₁ y₂ hy₂ fun h ↦ hne (congrArg Subtype.val h)
  rw [← Subtype.coe_injective.encard_image A]
  exact DR.encard_le_sepCard S hA_img

/-- Compact-set metric entropy of an open invariant restriction is at most that of the image set
in `X`. -/
theorem metricCompactEntropy_restrict_le {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)
    {Y : Set X} (hY_open : IsOpen Y) (hY_inv : S.IsInvariant Y) (K : Set Y) :
    (DR.metricCompactEntropy (S.restrict hY_open hY_inv)) K ≤
      DR.metricCompactEntropy S (((↑) : Y → X) '' K) :=
  iSup₂_mono fun _ _ ↦ Filter.limsup_le_limsup <| Filter.Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (cardLog_mono (DR.restrict_ssepCard_le S hY_open hY_inv n _ K)) _

/-- The metric entropy of an open invariant restriction is at most `DR.metricEntropy S`. -/
theorem metricEntropy_restrict_le {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)
    {Y : Set X} (hY_open : IsOpen Y) (hY_inv : S.IsInvariant Y) :
    (DR.metricEntropy (S.restrict hY_open hY_inv)) ≤ DR.metricEntropy S :=
  iSup₂_le fun K hK ↦ (DR.metricCompactEntropy_restrict_le S hY_open hY_inv K).trans
    (DR.metricCompactEntropy_le_metricEntropy S (hK.image continuous_subtype_val))

/-- For any family of open invariant subsets `Y i`, the supremum of the restricted metric
entropies is at most `DR.metricEntropy S`. -/
theorem iSup_metricEntropy_restrict_le {X : Type*} [MetricSpace X] (S : DeaconuRenaultMap X)
    {ι : Type*} {Y : ι → Set X} (hopen : ∀ i, IsOpen (Y i))
    (hinv : ∀ i, S.IsInvariant (Y i)) :
    (⨆ i : ι, DR.metricEntropy (S.restrict (hopen i) (hinv i))) ≤ DR.metricEntropy S :=
  iSup_le fun i ↦ DR.metricEntropy_restrict_le S (hopen i) (hinv i)

private lemma encard_biUnion_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma ssepCard_le_card_mul_iSup_restrict {X : Type*} [MetricSpace X]
    (S : DeaconuRenaultMap X) {ι : Type*} [Fintype ι] {Y : ι → Set X}
    (hopen : ∀ i, IsOpen (Y i)) (hinv : ∀ i, S.IsInvariant (Y i))
    (hcover : ⋃ i, Y i = Set.univ) (n : ℕ) (ε : ℝ) (K : Set X) :
    DR.ssepCard S n ε K ≤
      (Fintype.card ι : ℕ∞) *
        ⨆ i : ι, DR.ssepCard (S.restrict (hopen i) (hinv i)) n ε (((↑) : Y i → X) ⁻¹' K) := by
  rw [DR.ssepCard_eq_sepCard_inter_iterDom S, DR.sepCard_le_iff S]
  intro A hA
  let A_i : ι → Set X := fun i ↦ ((↑) : Y i → X) '' (((↑) : Y i → X) ⁻¹' A)
  have hA_sub : A ⊆ ⋃ i ∈ Finset.univ, A_i i := fun x hxA ↦ by
    obtain ⟨i, hiY⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ⟨x, hiY⟩, hxA, rfl⟩
  refine ((Set.encard_mono hA_sub).trans (encard_biUnion_le Finset.univ A_i)).trans ?_
  calc ∑ i : ι, (A_i i).encard
      ≤ ∑ _i : ι, ⨆ j : ι,
          DR.ssepCard (S.restrict (hopen j) (hinv j)) n ε (((↑) : Y j → X) ⁻¹' K) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let R := S.restrict (hopen i) (hinv i)
        have hAi_sep : DR.IsSeparated R ((((↑) : Y i → X) ⁻¹' K) ∩ R.iterDom (n - 1)) n ε
            (((↑) : Y i → X) ⁻¹' A) :=
          ⟨fun y hy ↦ ⟨(hA.1 hy).1, (S.restrict_mem_iterDom_iff (hopen i) (hinv i)).mpr
            (hA.1 hy).2⟩, fun y₁ hy₁ y₂ hy₂ hne ↦ by
            rw [DR.restrict_dynDist S]; exact hA.2 y₁.1 hy₁ y₂.1 hy₂ fun h ↦ hne (Subtype.ext h)⟩
        rw [show (A_i i).encard = (((↑) : Y i → X) ⁻¹' A).encard from
          Subtype.coe_injective.encard_image _]
        refine le_iSup_of_le i ?_
        rw [DR.ssepCard_eq_sepCard_inter_iterDom R]
        exact DR.encard_le_sepCard R hAi_sep
    _ = (Fintype.card ι : ℕ∞) *
          ⨆ i : ι,
            DR.ssepCard (S.restrict (hopen i) (hinv i)) n ε (((↑) : Y i → X) ⁻¹' K) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- If a finite family of clopen invariant subsets `Y i` covers `X`, then `DR.metricEntropy S`
equals the supremum of the metric entropies of the restrictions `S.restrict (hopen i) (hinv i)`.
-/
theorem metricEntropy_eq_iSup_restrict_of_isClosed {X : Type*} [MetricSpace X]
    (S : DeaconuRenaultMap X) {ι : Type*} [Finite ι] {Y : ι → Set X}
    (hopen : ∀ i, IsOpen (Y i)) (hclosed : ∀ i, IsClosed (Y i))
    (hinv : ∀ i, S.IsInvariant (Y i)) (hcover : ⋃ i, Y i = Set.univ) :
    DR.metricEntropy S = ⨆ i : ι, DR.metricEntropy (S.restrict (hopen i) (hinv i)) := by
  let : Fintype ι := Fintype.ofFinite ι
  refine le_antisymm ?_ (DR.iSup_metricEntropy_restrict_le S hopen hinv)
  refine iSup₂_le fun K hK ↦ iSup₂_le fun ε hε ↦ ?_
  have hK_comp : ∀ i : ι, IsCompact (((↑) : Y i → X) ⁻¹' K) := fun i ↦ by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    exact hK.inter_left (hclosed i)
  let g : ι → ℕ → ℝ≥0∞ := fun i n ↦
    cardLog (DR.ssepCard (S.restrict (hopen i) (hinv i)) n ε (((↑) : Y i → X) ⁻¹' K)) /
      (n : ℝ≥0∞)
  have hstep : ∀ n : ℕ,
      cardLog (DR.ssepCard S n ε K) / (n : ℝ≥0∞) ≤
        cardLog (Fintype.card ι : ℕ∞) / (n : ℝ≥0∞) + ⨆ i : ι, g i n := fun n ↦ by
    rcases isEmpty_or_nonempty ι with hemp | hne
    · have hX : IsEmpty X := ⟨fun x ↦ by
        have hxU : x ∈ ⋃ i, Y i := hcover.symm ▸ Set.mem_univ x
        simp at hxU⟩
      rw [Set.eq_empty_of_isEmpty K, DR.ssepCard_eq_sepCard_inter_iterDom S, Set.empty_inter,
        DR.sepCard_empty S, cardLog_zero, ENNReal.zero_div]
      exact bot_le
    · let f : ι → ℕ∞ := fun i ↦
        DR.ssepCard (S.restrict (hopen i) (hinv i)) n ε (((↑) : Y i → X) ⁻¹' K)
      obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty f
      have hsup_eq : (⨆ i : ι, f i) = f i₀ :=
        le_antisymm (iSup_le fun i ↦ hi₀ ▸ Finset.le_sup' f (Finset.mem_univ i)) (le_iSup f i₀)
      have hmul :=
        (cardLog_mono (DR.ssepCard_le_card_mul_iSup_restrict S hopen hinv hcover n ε K)).trans
          (cardLog_mul_le _ _)
      change cardLog (DR.ssepCard S n ε K) ≤ cardLog (Fintype.card ι : ℕ∞) + cardLog (⨆ i : ι, f i)
        at hmul
      rw [hsup_eq] at hmul
      refine (ENNReal.div_le_div_right hmul (n : ℝ≥0∞)).trans ?_
      rw [ENNReal.add_div]
      exact add_le_add le_rfl (le_iSup (fun j ↦ g j n) i₀)
  have hsup_lim :
      Filter.limsup (fun n : ℕ ↦ ⨆ i : ι, g i n) Filter.atTop ≤
        ⨆ i : ι, Filter.limsup (g i) Filter.atTop := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦
      Filter.limsup_le_of_le (by isBoundedDefault) ?_
    have hev : ∀ i : ι, ∀ᶠ n in Filter.atTop, g i n ≤ b := fun i ↦
      (Filter.eventually_lt_of_limsup_lt
        ((le_iSup (fun j ↦ Filter.limsup (g j) Filter.atTop) i).trans_lt hb)).mono
          fun _ h ↦ h.le
    filter_upwards [Filter.eventually_all.mpr hev] with n hn
    exact iSup_le hn
  calc DR.metricScaleEntropy S K ε
      ≤ Filter.limsup (fun n : ℕ ↦ cardLog (Fintype.card ι : ℕ∞) / (n : ℝ≥0∞) + ⨆ i : ι, g i n)
          Filter.atTop := Filter.limsup_le_limsup (Filter.Eventually.of_forall hstep)
    _ ≤ Filter.limsup (fun n : ℕ ↦ cardLog (Fintype.card ι : ℕ∞) / (n : ℝ≥0∞)) Filter.atTop +
          Filter.limsup (fun n : ℕ ↦ ⨆ i : ι, g i n) Filter.atTop := limsup_add_le_ennreal _ _
    _ ≤ 0 + ⨆ i : ι, Filter.limsup (g i) Filter.atTop :=
        add_le_add (limsup_cardLog_div_nat_eq_zero (by simp)).le hsup_lim
    _ = ⨆ i : ι, Filter.limsup (g i) Filter.atTop := zero_add _
    _ ≤ ⨆ i : ι, DR.metricEntropy (S.restrict (hopen i) (hinv i)) :=
        iSup_mono fun i ↦ (le_iSup₂_of_le ε hε le_rfl).trans
          (DR.metricCompactEntropy_le_metricEntropy (S.restrict (hopen i) (hinv i)) (hK_comp i))

/-- If a finite family of pairwise disjoint open invariant subsets `Y i` covers `X`, then
`DR.metricEntropy S` equals the supremum of the metric entropies of `S.restrict (hopen i) (hinv i)`.
-/
theorem metricEntropy_eq_iSup_restrict_of_pairwiseDisjoint {X : Type*} [MetricSpace X]
    (S : DeaconuRenaultMap X) {ι : Type*} [Finite ι] {Y : ι → Set X}
    (hopen : ∀ i, IsOpen (Y i)) (hdisj : Pairwise (Disjoint on Y))
    (hinv : ∀ i, S.IsInvariant (Y i)) (hcover : ⋃ i, Y i = Set.univ) :
    DR.metricEntropy S = ⨆ i : ι, DR.metricEntropy (S.restrict (hopen i) (hinv i)) := by
  have hclosed : ∀ i : ι, IsClosed (Y i) := fun i ↦ by
    have hcompl : Y i = (⋃ (j : ι) (_ : j ≠ i), Y j)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      refine ⟨fun hxi j hji hxj ↦ (hdisj hji).le_bot ⟨hxj, hxi⟩, fun hnot ↦ ?_⟩
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
      exact (eq_or_ne j i).elim (fun h ↦ h ▸ hxj) fun hne ↦ absurd hxj (hnot j hne)
    rw [hcompl]
    exact (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen j).isClosed_compl
  exact DR.metricEntropy_eq_iSup_restrict_of_isClosed S hopen hclosed hinv hcover

end DR

end RestrictionEntropy

/-! ### 3. Concrete Dynamical-Distance Counterexamples -/

section ConcreteExamples

private lemma halfDoublingMap_orbitDomainIndices_of_lt {x : Set.Ico (0 : ℝ) 1}
    (hx : (x : ℝ) < 1 / 4) :
    DR.orbitDomainIndices halfDoublingMap 3 x = Finset.range 3 := by
  refine DR.orbitDomainIndices_eq_range_of_mem halfDoublingMap ?_
  rw [halfDoublingMap_iterDom]; simp only [Set.mem_ofPred_eq]; linarith

private lemma halfDoublingMap_orbitDomainIndices_quarter :
    DR.orbitDomainIndices halfDoublingMap 3 ⟨1 / 4, by norm_num⟩ = {0, 1} := by
  ext i
  rw [DR.mem_orbitDomainIndices, halfDoublingMap_iterDom]
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hi3, hlt⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi3 with hi2 | rfl
  · exact (Nat.lt_succ_iff_lt_or_eq.mp hi2).imp Nat.lt_one_iff.mp id
  · norm_num at hlt

private lemma halfDoublingMap_dynDist_three_eq {x y : Set.Ico (0 : ℝ) 1} {S : Finset ℕ}
    (hS : DR.orbitDomainIndices halfDoublingMap 3 x ∩
      DR.orbitDomainIndices halfDoublingMap 3 y = S)
    {k : ℕ} (hk : k ∈ S) {r : ℝ}
    (hle : ∀ i ∈ S, 2 ^ i * |(x : ℝ) - (y : ℝ)| ≤ r)
    (heq : 2 ^ k * |(x : ℝ) - (y : ℝ)| = r) :
    DR.dynDist halfDoublingMap 3 x y = r := by
  have hdist : ∀ {i : ℕ}, i ∈ DR.orbitDomainIndices halfDoublingMap 3 x →
      i ∈ DR.orbitDomainIndices halfDoublingMap 3 y →
      dist (halfDoublingMap.toFun^[i] x) (halfDoublingMap.toFun^[i] y) =
        2 ^ i * |(x : ℝ) - (y : ℝ)| := fun hix hiy ↦ by
    rw [Subtype.dist_eq, Real.dist_eq,
      halfDoublingMap_iter_val _ ((DR.mem_orbitDomainIndices halfDoublingMap).mp hix).2,
      halfDoublingMap_iter_val _ ((DR.mem_orbitDomainIndices halfDoublingMap).mp hiy).2,
      ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine le_antisymm ?_ ?_
  · rw [DR.dynDist_le_iff halfDoublingMap (by norm_num)]
    intro i hix hiy
    rw [hdist hix hiy]
    exact hle i (hS ▸ Finset.mem_inter.mpr ⟨hix, hiy⟩)
  · have hk' := Finset.mem_inter.mp (hS.symm ▸ hk)
    have hge := DR.dist_iter_le_dynDist halfDoublingMap hk'.1 hk'.2
    rwa [hdist hk'.1 hk'.2, heq] at hge

/-- For `halfDoublingMap` on `[0, 1)`, `d_3(0, 6 / 25) = 24 / 25`. -/
theorem halfDoublingMap_dynDist_three_zero_six_twentyfifths :
    DR.dynDist halfDoublingMap 3 ⟨0, by norm_num⟩ ⟨6 / 25, by norm_num⟩ = 24 / 25 := by
  refine halfDoublingMap_dynDist_three_eq (S := Finset.range 3) (k := 2) ?_
    (Finset.mem_range.mpr (by norm_num)) (fun i hi ↦ ?_) (by simp; norm_num)
  · rw [halfDoublingMap_orbitDomainIndices_of_lt (by norm_num),
      halfDoublingMap_orbitDomainIndices_of_lt (by norm_num), Finset.inter_self]
  · rw [Finset.mem_range] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> (simp; norm_num)

/-- For `halfDoublingMap` on `[0, 1)`, `d_3(0, 1 / 4) = 1 / 2`. -/
theorem halfDoublingMap_dynDist_three_zero_quarter :
    DR.dynDist halfDoublingMap 3 ⟨0, by norm_num⟩ ⟨1 / 4, by norm_num⟩ = 1 / 2 := by
  refine halfDoublingMap_dynDist_three_eq (S := {0, 1}) (k := 1) ?_ (by simp) (fun i hi ↦ ?_)
    (by simp; norm_num)
  · rw [halfDoublingMap_orbitDomainIndices_of_lt (by norm_num),
      halfDoublingMap_orbitDomainIndices_quarter]; decide
  · rcases Finset.mem_insert.mp hi with rfl | hi'
    · simp; norm_num
    · rw [Finset.mem_singleton.mp hi']; simp; norm_num

/-- For `halfDoublingMap` on `[0, 1)`, `d_3(1 / 4, 6 / 25) = 1 / 50`. -/
theorem halfDoublingMap_dynDist_three_quarter_six_twentyfifths :
    DR.dynDist halfDoublingMap 3 ⟨1 / 4, by norm_num⟩ ⟨6 / 25, by norm_num⟩ = 1 / 50 := by
  refine halfDoublingMap_dynDist_three_eq (S := {0, 1}) (k := 1) ?_ (by simp) (fun i hi ↦ ?_)
    (by simp; norm_num)
  · rw [halfDoublingMap_orbitDomainIndices_quarter,
      halfDoublingMap_orbitDomainIndices_of_lt (by norm_num)]; decide
  · rcases Finset.mem_insert.mp hi with rfl | hi'
    · simp; norm_num
    · rw [Finset.mem_singleton.mp hi']; simp; norm_num

/-- `DR.dynDist halfDoublingMap 3` fails the triangle inequality at `0`, `1 / 4`, `6 / 25`. -/
theorem halfDoublingMap_dynDist_three_not_triangle :
    DR.dynDist halfDoublingMap 3 ⟨0, by norm_num⟩ ⟨1 / 4, by norm_num⟩ +
      DR.dynDist halfDoublingMap 3 ⟨1 / 4, by norm_num⟩ ⟨6 / 25, by norm_num⟩ <
        DR.dynDist halfDoublingMap 3 ⟨0, by norm_num⟩ ⟨6 / 25, by norm_num⟩ := by
  rw [halfDoublingMap_dynDist_three_zero_quarter,
    halfDoublingMap_dynDist_three_quarter_six_twentyfifths,
    halfDoublingMap_dynDist_three_zero_six_twentyfifths]
  norm_num

/-- Ultrametric Cantor metric `d(x, y) = 2⁻¹ ^ firstDiff x y` on `ℕ → Bool`. -/
@[instance_reducible]
noncomputable def cantorBoolMetric : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpace

theorem cantorBoolMetric_dist_eq {x y : ℕ → Bool} (h : x ≠ y) :
    @dist (ℕ → Bool) cantorBoolMetric.toDist x y = (1 / 2 : ℝ) ^ PiNat.firstDiff x y :=
  PiNat.dist_eq_of_ne h

private lemma cantorBlockShift_dom_eq :
    {x : ℕ → Bool | ∀ j < 3, x j = false} =
      ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {false}) ∩ ((fun x : ℕ → Bool ↦ x 1) ⁻¹' {false}) ∩
        ((fun x : ℕ → Bool ↦ x 2) ⁻¹' {false}) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨⟨h 0 (by norm_num), h 1 (by norm_num)⟩, h 2 (by norm_num)⟩,
    fun ⟨⟨h0, h1⟩, h2⟩ j hj ↦ ?_⟩
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjc with rfl | rfl | rfl <;> assumption

private lemma isOpen_cantorBlockShift_dom :
    IsOpen {x : ℕ → Bool | ∀ j < 3, x j = false} := by
  rw [cantorBlockShift_dom_eq]
  exact (((isOpen_discrete _).preimage (continuous_apply 0)).inter
    ((isOpen_discrete _).preimage (continuous_apply 1))).inter
      ((isOpen_discrete _).preimage (continuous_apply 2))

/-- Cantor-space `3`-block shift on the clopen cylinder `{x : ℕ → Bool | ∀ j < 3, x j = false}`.
-/
noncomputable def cantorBlockShift : DeaconuRenaultMap (ℕ → Bool) where
  dom := {x : ℕ → Bool | ∀ j < 3, x j = false}
  toFun x i := x (i + 3)
  isOpen_dom := by exact isOpen_cantorBlockShift_dom
  isLocalHomeomorphOn := by
    let e : OpenPartialHomeomorph (ℕ → Bool) (ℕ → Bool) :=
      { toFun := fun x i ↦ x (i + 3)
        invFun := fun y i ↦ if i < 3 then false else y (i - 3)
        source := {x : ℕ → Bool | ∀ j < 3, x j = false}
        target := Set.univ
        map_source' := fun _ _ ↦ Set.mem_univ _
        map_target' := fun _ _ j hj ↦ by simp [hj]
        left_inv' := fun x hx ↦ by
          ext i; by_cases hi : i < 3
          · simp [hi, hx i hi]
          · simp [hi, Nat.sub_add_cancel (le_of_not_gt hi)]
        right_inv' := fun y _ ↦ by ext i; simp
        open_source := isOpen_cantorBlockShift_dom
        open_target := isOpen_univ
        continuousOn_toFun := (continuous_pi fun i ↦ continuous_apply (i + 3)).continuousOn
        continuousOn_invFun := (continuous_pi fun i ↦
          if hi : i < 3 then by simpa [hi] using continuous_const
          else by simpa [hi] using continuous_apply (i - 3)).continuousOn }
    exact fun _ hx ↦ ⟨e, hx, rfl⟩

/-- The domain of `cantorBlockShift` is `{x : ℕ → Bool | ∀ j < 3, x j = false}`. -/
theorem cantorBlockShift_dom :
    cantorBlockShift.dom = {x : ℕ → Bool | ∀ j < 3, x j = false} := rfl

@[simp, grind =]
theorem cantorBlockShift_toFun (x : ℕ → Bool) (i : ℕ) :
    cantorBlockShift.toFun x i = x (i + 3) := rfl

/-- The domain of `cantorBlockShift` is clopen in `ℕ → Bool`. -/
theorem isClopen_cantorBlockShift_dom : IsClopen cantorBlockShift.dom := by
  refine ⟨?_, cantorBlockShift.isOpen_dom⟩
  rw [cantorBlockShift_dom, cantorBlockShift_dom_eq]
  exact (((isClosed_discrete _).preimage (continuous_apply 0)).inter
    ((isClosed_discrete _).preimage (continuous_apply 1))).inter
      ((isClosed_discrete _).preimage (continuous_apply 2))

/-- For every `n : ℕ`, `(cantorBlockShift.toFun^[n] x) i = x (i + 3 * n)`. -/
theorem cantorBlockShift_iter_apply (n : ℕ) (x : ℕ → Bool) (i : ℕ) :
    (cantorBlockShift.toFun^[n] x) i = x (i + 3 * n) := by
  induction n generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cantorBlockShift_toFun, ih]
    congr 1; omega

/-- The `n`-th iterated domain of `cantorBlockShift` is `{x : ℕ → Bool | ∀ j < 3 * n, x j = false}`.
-/
theorem cantorBlockShift_iterDom (n : ℕ) :
    cantorBlockShift.iterDom n = {x : ℕ → Bool | ∀ j < 3 * n, x j = false} := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x
    rw [DeaconuRenaultMap.mem_iterDom_succ, cantorBlockShift_dom, ih]
    simp only [Set.mem_ofPred_eq, cantorBlockShift_toFun]
    refine ⟨fun ⟨hx0, hxn⟩ j hj ↦ ?_,
      fun hx ↦ ⟨fun j hj ↦ hx j (by omega), fun j hj ↦ hx (j + 3) (by omega)⟩⟩
    by_cases hj3 : j < 3
    · exact hx0 j hj3
    · have := hxn (j - 3) (by omega)
      rwa [Nat.sub_add_cancel (le_of_not_gt hj3)] at this

private lemma firstDiff_eq_of_lt {x y : ℕ → Bool} {n : ℕ}
    (hlt : ∀ m < n, x m = y m) (hne : x n ≠ y n) : PiNat.firstDiff x y = n := by
  have hxy : x ≠ y := fun h ↦ hne (congrFun h n)
  have hle : n ≤ PiNat.firstDiff x y :=
    (PiNat.mem_cylinder_iff_le_firstDiff hxy n).mp fun i hi ↦ hlt i hi
  have hnot : ¬ n < PiNat.firstDiff x y := fun h ↦ hne (PiNat.apply_eq_of_lt_firstDiff h)
  omega

/-- Under `cantorBoolMetric`, `DR.dynDist cantorBlockShift 2` fails the triangle inequality even
though `cantorBlockShift.dom` is clopen. -/
theorem cantorBlockShift_dynDist_two_not_triangle :
    let x : ℕ → Bool := fun i ↦ decide (3 ≤ i)
    let y : ℕ → Bool := fun i ↦ decide (4 ≤ i)
    let z : ℕ → Bool := fun i ↦ decide (2 ≤ i)
    @DR.dynDist (ℕ → Bool) cantorBoolMetric cantorBlockShift 2 x z = 1 / 4 ∧
      @DR.dynDist (ℕ → Bool) cantorBoolMetric cantorBlockShift 2 z y = 1 / 4 ∧
      @DR.dynDist (ℕ → Bool) cantorBoolMetric cantorBlockShift 2 x y = 1 ∧
      @DR.dynDist (ℕ → Bool) cantorBoolMetric cantorBlockShift 2 x z +
        @DR.dynDist (ℕ → Bool) cantorBoolMetric cantorBlockShift 2 z y <
        @DR.dynDist (ℕ → Bool) cantorBoolMetric cantorBlockShift 2 x y := by
  intro x y z
  let : MetricSpace (ℕ → Bool) := cantorBoolMetric
  have hx_dom : x ∈ cantorBlockShift.dom := by
    rw [cantorBlockShift_dom]; intro j hj; simp [x]; omega
  have hy_dom : y ∈ cantorBlockShift.dom := by
    rw [cantorBlockShift_dom]; intro j hj; simp [y]; omega
  have hz_ndom : z ∉ cantorBlockShift.dom := by
    rw [cantorBlockShift_dom]; intro h; have h2 := h 2 (by norm_num); simp [z] at h2
  have hIz : DR.orbitDomainIndices cantorBlockShift 2 z = {0} := by
    ext i; rw [DR.mem_orbitDomainIndices]
    refine ⟨fun ⟨hi2, hi_dom⟩ ↦ ?_, fun hi ↦ by rw [Finset.mem_singleton.mp hi]; norm_num⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | rfl
    · exact Finset.mem_singleton.mpr (Nat.lt_one_iff.mp hi1)
    · rw [DeaconuRenaultMap.iterDom_one] at hi_dom; exact absurd hi_dom hz_ndom
  have hIx : DR.orbitDomainIndices cantorBlockShift 2 x = {0, 1} := by
    rw [DR.orbitDomainIndices_eq_range_of_mem cantorBlockShift
      (by rw [DeaconuRenaultMap.iterDom_one]; exact hx_dom)]; decide
  have hIy : DR.orbitDomainIndices cantorBlockShift 2 y = {0, 1} := by
    rw [DR.orbitDomainIndices_eq_range_of_mem cantorBlockShift
      (by rw [DeaconuRenaultMap.iterDom_one]; exact hy_dom)]; decide
  have hxz_ne : x ≠ z := fun h ↦ by have := congrFun h 2; simp [x, z] at this
  have hzy_ne : z ≠ y := fun h ↦ by have := congrFun h 2; simp [z, y] at this
  have hxy_ne : x ≠ y := fun h ↦ by have := congrFun h 3; simp [x, y] at this
  have hsxy_ne : cantorBlockShift.toFun x ≠ cantorBlockShift.toFun y := fun h ↦ by
    have := congrFun h 0; simp [x, y] at this
  have hdiff_xz : PiNat.firstDiff x z = 2 :=
    firstDiff_eq_of_lt (fun m hm ↦ by simp [x, z]; omega) (by simp [x, z])
  have hdiff_zy : PiNat.firstDiff z y = 2 :=
    firstDiff_eq_of_lt (fun m hm ↦ by simp [z, y]; omega) (by simp [z, y])
  have hdiff_xy : PiNat.firstDiff x y = 3 :=
    firstDiff_eq_of_lt (fun m hm ↦ by simp [x, y]; omega) (by simp [x, y])
  have hdiff_sxy :
      PiNat.firstDiff (cantorBlockShift.toFun x) (cantorBlockShift.toFun y) = 0 :=
    firstDiff_eq_of_lt (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)) (by simp [x, y])
  have hdxz : DR.dynDist cantorBlockShift 2 x z = 1 / 4 := by
    rw [DR.dynDist_eq_dist_of_inter_singleton cantorBlockShift (by norm_num)
      (by rw [hIx, hIz]; decide), PiNat.dist_eq_of_ne hxz_ne, hdiff_xz]; norm_num
  have hdzy : DR.dynDist cantorBlockShift 2 z y = 1 / 4 := by
    rw [DR.dynDist_eq_dist_of_inter_singleton cantorBlockShift (by norm_num)
      (by rw [hIz, hIy]; decide), PiNat.dist_eq_of_ne hzy_ne, hdiff_zy]; norm_num
  have hdxy : DR.dynDist cantorBlockShift 2 x y = 1 := by
    refine le_antisymm ?_ ?_
    · rw [DR.dynDist_le_iff cantorBlockShift (by norm_num)]
      intro i hi₁ _; rw [hIx] at hi₁
      rcases Finset.mem_insert.mp hi₁ with rfl | hi'
      · simp only [Function.iterate_zero_apply]; rw [PiNat.dist_eq_of_ne hxy_ne, hdiff_xy]; norm_num
      · rw [Finset.mem_singleton.mp hi']; simp only [Function.iterate_one]
        rw [PiNat.dist_eq_of_ne hsxy_ne, hdiff_sxy]; norm_num
    · have hle := DR.dist_iter_le_dynDist cantorBlockShift
        (by rw [hIx]; simp : 1 ∈ DR.orbitDomainIndices cantorBlockShift 2 x)
        (by rw [hIy]; simp : 1 ∈ DR.orbitDomainIndices cantorBlockShift 2 y)
      simp only [Function.iterate_one] at hle
      rw [PiNat.dist_eq_of_ne hsxy_ne, hdiff_sxy] at hle; simpa using hle
  refine ⟨hdxz, hdzy, hdxy, ?_⟩
  rw [hdxz, hdzy, hdxy]; norm_num

end ConcreteExamples

/-! ### 4. Discrete vs Euclidean Doubling Map and Compact-Covering Sharpness -/

section RealDoublingExamples

/-- The `0`/`1` discrete metric on `ℝ`, inducing the discrete uniformity and discrete topology `⊥`.
-/
@[instance_reducible]
noncomputable def discreteRealMetric : MetricSpace ℝ := by
  classical
  refine @MetricSpace.replaceTopology ℝ ⊥
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
      eq_of_dist_eq_zero := fun {x y} h ↦ by by_contra hne; simp [hne] at h
      toUniformSpace := ⊥
      uniformity_dist := by
        have hbot : @uniformity ℝ ⊥ = Filter.principal SetRel.id := rfl
        refine le_antisymm ?_ ?_
        · refine le_iInf fun ε ↦ le_iInf fun hε ↦ ?_
          rw [hbot, Filter.le_principal_iff, Filter.mem_principal]
          rintro ⟨x, y⟩ hxy
          have heq : x = y := hxy
          subst heq
          simpa using hε
        · refine iInf_le_of_le (1 / 2 : ℝ) (iInf_le_of_le (by norm_num) ?_)
          rw [hbot, Filter.principal_mono]
          rintro ⟨x, y⟩ hxy
          simp only [Set.mem_ofPred_eq] at hxy
          split_ifs at hxy with heq
          · exact heq
          · norm_num at hxy }
    UniformSpace.toTopologicalSpace_bot

theorem discreteRealMetric_dist_eq (x y : ℝ) :
    @dist ℝ discreteRealMetric.toDist x y = if x = y then 0 else 1 := rfl

/-- The Euclidean metric on `ℝ` is uniformly continuous with respect to `discreteRealMetric`. -/
theorem metricUniformlyContWrt_discreteRealMetric_real :
    MetricUniformlyContWrt discreteRealMetric (inferInstance : MetricSpace ℝ) := by
  rw [metricUniformlyContWrt_iff]
  refine (@Metric.uniformContinuous_iff ℝ ℝ discreteRealMetric.toPseudoMetricSpace
    (inferInstance : MetricSpace ℝ).toPseudoMetricSpace id).mpr fun ε hε ↦
      ⟨1 / 2, by norm_num, fun {x y} hxy ↦ ?_⟩
  have heq : x = y := by
    by_contra hne
    have h1 : (1 : ℝ) < 1 / 2 := by simpa [discreteRealMetric_dist_eq, hne] using hxy
    norm_num at h1
  subst heq
  simpa using hε

/-- `discreteRealMetric` is not uniformly continuous with respect to the Euclidean metric on `ℝ`.
-/
theorem not_metricUniformlyContWrt_real_discreteRealMetric :
    ¬ MetricUniformlyContWrt (inferInstance : MetricSpace ℝ) discreteRealMetric := by
  rw [metricUniformlyContWrt_iff]
  intro huc
  obtain ⟨δ, hδ, hδuc⟩ := (@Metric.uniformContinuous_iff ℝ ℝ
    (inferInstance : MetricSpace ℝ).toPseudoMetricSpace
    discreteRealMetric.toPseudoMetricSpace id).mp huc (1 / 2) (by norm_num)
  have hlt : @dist ℝ (inferInstance : MetricSpace ℝ).toDist 0 (δ / 2) < δ := by
    simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have h1 : @dist ℝ discreteRealMetric.toDist 0 (δ / 2) < 1 / 2 := hδuc hlt
  have hne : (0 : ℝ) ≠ δ / 2 := ne_of_lt (half_pos hδ)
  simp only [discreteRealMetric_dist_eq, hne, ↓reduceIte] at h1
  norm_num at h1

private lemma metricEntropy_eq_zero_of_discrete {X : Type*} [MetricSpace X]
    [DiscreteTopology X] (S : DeaconuRenaultMap X) : DR.metricEntropy S = 0 := by
  refine le_antisymm (iSup₂_le fun K hK ↦ iSup₂_le fun ε _ ↦ ?_) bot_le
  have hssep_le : ∀ n : ℕ, DR.ssepCard S n ε K ≤ K.encard := fun n ↦ by
    rw [DR.ssepCard_eq_sepCard_inter_iterDom S, DR.sepCard_le_iff S]
    exact fun A hA ↦ Set.encard_mono (hA.1.trans Set.inter_subset_left)
  calc DR.metricScaleEntropy S K ε
      ≤ Filter.limsup (fun n : ℕ ↦ cardLog K.encard / (n : ℝ≥0∞)) Filter.atTop :=
        Filter.limsup_le_limsup <| Filter.Eventually.of_forall fun n ↦
          ENNReal.div_le_div_right (cardLog_mono (hssep_le n)) (n : ℝ≥0∞)
    _ = 0 := limsup_cardLog_div_nat_eq_zero hK.finite_of_discrete.encard_lt_top.ne

/-- The discrete doubling system on `(ℝ, discreteRealMetric)` has zero metric entropy. -/
theorem metricEntropy_discreteRealDoublingMap :
    @DR.metricEntropy ℝ discreteRealMetric discreteRealDoublingMap = 0 :=
  @metricEntropy_eq_zero_of_discrete ℝ discreteRealMetric (@DiscreteTopology.mk ℝ ⊥ rfl)
    discreteRealDoublingMap

private lemma realDoublingMap_iterDom (n : ℕ) : realDoublingMap.iterDom n = Set.univ := by
  induction n with
  | zero => simp
  | succ n ih => simp [DeaconuRenaultMap.iterDom_succ, realDoublingMap_dom, ih]

private lemma realDoublingMap_iter_apply (n : ℕ) (x : ℝ) :
    realDoublingMap.toFun^[n] x = 2 ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, realDoublingMap_toFun]; ring

private lemma realDoublingMap_dynDist {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    DR.dynDist realDoublingMap n x y = 2 ^ (n - 1) * |x - y| := by
  refine le_antisymm ?_ ?_
  · rw [DR.dynDist_le_iff realDoublingMap hn]
    intro i hi _
    have hlt : i < n := ((DR.mem_orbitDomainIndices realDoublingMap).mp hi).1
    rw [realDoublingMap_iter_apply, realDoublingMap_iter_apply, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_sub_one_of_lt hlt)) (abs_nonneg _)
  · have hlt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have hdom : ∀ z : ℝ, n - 1 ∈ DR.orbitDomainIndices realDoublingMap n z := fun z ↦
      (DR.mem_orbitDomainIndices realDoublingMap).mpr
        ⟨hlt, by rw [realDoublingMap_iterDom]; trivial⟩
    have hle := DR.dist_iter_le_dynDist realDoublingMap (hdom x) (hdom y)
    rwa [realDoublingMap_iter_apply, realDoublingMap_iter_apply, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_pos (by positivity)] at hle

private lemma tendsto_sub_one_div_mul_log_two :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.log 2))) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / n * Real.log 2) Filter.atTop
      (𝓝 (Real.log 2)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    have hcongr : (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / n * Real.log 2) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ)) * Real.log 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn0]
    exact (by simpa using h1.mul_const (Real.log 2) :
      Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ)) * Real.log 2)
        Filter.atTop (𝓝 (Real.log 2))).congr' hcongr.symm
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal

private lemma realDoublingMap_metricScaleEntropy_le {K : Set ℝ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    DR.metricScaleEntropy realDoublingMap K ε ≤ ENNReal.ofReal (Real.log 2) := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R :=
      Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hKR₀ hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact abs_le.mp hmem
  let M : ℕ := Nat.ceil (2 * R / ε) + 1
  have hssep_le : ∀ n ≥ 1,
      DR.ssepCard realDoublingMap n ε K ≤ ((M * 2 ^ (n - 1) : ℕ) : ℕ∞) := fun n hn ↦ by
    refine (DR.ssepCard_mono_subset realDoublingMap hK_sub).trans ?_
    rw [DR.ssepCard_eq_sepCard_inter_iterDom realDoublingMap, DR.sepCard_le_iff realDoublingMap]
    intro A hA
    let δ : ℝ := ε / 2 ^ (n - 1)
    have hδ : 0 < δ := by positivity
    let N : ℕ := Nat.floor (2 * R / δ)
    let bucket : A → Fin (N + 1) := fun x ↦
      ⟨Nat.floor ((x.1 + R) / δ), Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith [(hA.1 x.2).1.1, (hA.1 x.2).1.2]) hδ.le))⟩
    have hinj : Function.Injective bucket := fun x y hxy ↦ by
      have hfl : Nat.floor ((x.1 + R) / δ) = Nat.floor ((y.1 + R) / δ) := congrArg Fin.val hxy
      have hxm := Nat.floor_le (div_nonneg (by linarith [(hA.1 x.2).1.1] : 0 ≤ x.1 + R) hδ.le)
      have hmx := Nat.lt_floor_add_one ((x.1 + R) / δ)
      have hym := Nat.floor_le (div_nonneg (by linarith [(hA.1 y.2).1.1] : 0 ≤ y.1 + R) hδ.le)
      have hmy := Nat.lt_floor_add_one ((y.1 + R) / δ)
      rw [hfl] at hxm hmx
      have hdiff_lt : |(x.1 + R) / δ - (y.1 + R) / δ| < 1 :=
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      rw [show (x.1 + R) / δ - (y.1 + R) / δ = (x.1 - y.1) / δ by ring,
        abs_div, abs_of_pos hδ, div_lt_one hδ] at hdiff_lt
      have hdyn_lt : DR.dynDist realDoublingMap n x.1 y.1 < ε := by
        rw [realDoublingMap_dynDist hn]; dsimp [δ] at hdiff_lt
        exact (mul_lt_mul_of_pos_left hdiff_lt (by positivity)).trans_eq (by field_simp)
      by_contra hne
      exact absurd (hA.2 x.1 x.2 y.1 y.2 fun h ↦ hne (Subtype.ext h)) (not_lt.mpr hdyn_lt.le)
    refine (by simpa [ENat.card_coe_set_eq] using ENat.card_le_card_of_injective hinj :
      A.encard ≤ ((N + 1 : ℕ) : ℕ∞)).trans (Nat.cast_le.mpr ?_)
    have hN_le : (N : ℝ) ≤ (2 * R / ε) * 2 ^ (n - 1) := by
      refine (Nat.floor_le (by positivity)).trans_eq ?_
      dsimp [δ]; rw [div_div_eq_mul_div, mul_div_assoc, mul_comm (2 * R / ε)]; ring
    have hpow_ge : (1 : ℝ) ≤ 2 ^ (n - 1) := by exact_mod_cast Nat.one_le_pow (n - 1) 2 (by norm_num)
    have hceil : (2 * R / ε) * 2 ^ (n - 1) ≤ ((Nat.ceil (2 * R / ε) : ℕ) : ℝ) * 2 ^ (n - 1) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hcast : ((M * 2 ^ (n - 1) : ℕ) : ℝ) =
        ((Nat.ceil (2 * R / ε) : ℕ) : ℝ) * 2 ^ (n - 1) + 2 ^ (n - 1) := by
      dsimp [M]; push_cast; ring
    exact_mod_cast (by linarith : (N + 1 : ℝ) ≤ (M * 2 ^ (n - 1) : ℕ))
  have hbound : ∀ n ≥ 1,
      cardLog (DR.ssepCard realDoublingMap n ε K) / (n : ℝ≥0∞) ≤
        cardLog (M : ℕ∞) / (n : ℝ≥0∞) +
          ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2) := fun n hn ↦ by
    have hlog := cardLog_mono (hssep_le n hn)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlog
    have hmul := hlog.trans (cardLog_mul_le _ _)
    rw [show cardLog ((2 ^ (n - 1) : ℕ∞)) = ENNReal.ofReal ((n - 1 : ℕ) * Real.log 2) by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow, cardLog_coe, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_pow]] at hmul
    refine (ENNReal.div_le_div_right hmul (n : ℝ≥0∞)).trans ?_
    rw [ENNReal.add_div]
    refine add_le_add le_rfl (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
    congr 1; ring
  calc DR.metricScaleEntropy realDoublingMap K ε
      ≤ Filter.limsup (fun n : ℕ ↦ cardLog (M : ℕ∞) / (n : ℝ≥0∞) +
          ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2)) Filter.atTop :=
        Filter.limsup_le_limsup <| (Filter.eventually_ge_atTop 1).mono hbound
    _ ≤ Filter.limsup (fun n : ℕ ↦ cardLog (M : ℕ∞) / (n : ℝ≥0∞)) Filter.atTop +
          Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2))
            Filter.atTop := limsup_add_le_ennreal _ _
    _ = ENNReal.ofReal (Real.log 2) := by
        rw [limsup_cardLog_div_nat_eq_zero (by simp), zero_add,
          tendsto_sub_one_div_mul_log_two.limsup_eq]

/-- The Euclidean doubling system `realDoublingMap` has metric entropy
`ENNReal.ofReal (Real.log 2)`. -/
theorem metricEntropy_realDoublingMap :
    DR.metricEntropy realDoublingMap = ENNReal.ofReal (Real.log 2) := by
  refine le_antisymm
    (iSup₂_le fun K hK ↦ iSup₂_le fun ε hε ↦ realDoublingMap_metricScaleEntropy_le hK hε) ?_
  refine le_trans ?_ (DR.metricCompactEntropy_le_metricEntropy realDoublingMap
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  refine le_trans ?_ (le_iSup₂_of_le (1 / 2 : ℝ) (by norm_num) le_rfl)
  have hsep_ge : ∀ n ≥ 1,
      ((2 ^ (n - 1) : ℕ) : ℕ∞) ≤ DR.ssepCard realDoublingMap n (1 / 2) (Set.Icc 0 1) :=
    fun n hn ↦ by
      let pts : Fin (2 ^ (n - 1)) → ℝ := fun k ↦ (k : ℝ) / 2 ^ (n - 1)
      have hinj : Function.Injective pts := fun k j hkj ↦
        Fin.ext (Nat.cast_injective ((div_left_inj₀ (by positivity)).mp hkj))
      have hsep : DR.IsSeparated realDoublingMap (Set.Icc 0 1 ∩ realDoublingMap.iterDom (n - 1)) n
          (1 / 2) (Set.range pts) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨k, rfl⟩
          exact ⟨⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
            (div_le_one (by positivity)).mpr (by exact_mod_cast k.isLt.le)⟩,
            by rw [realDoublingMap_iterDom]; trivial⟩
        · rintro _ ⟨k, rfl⟩ _ ⟨j, rfl⟩ hne
          have hkj : (k : ℕ) ≠ j := fun h ↦ hne (by dsimp [pts]; rw [h])
          have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hkj) :
              (k : ℤ) - (j : ℤ) ≠ 0)
          rw [realDoublingMap_dynDist hn]
          have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
          rw [show pts k - pts j = ((k : ℝ) - (j : ℝ)) / 2 ^ (n - 1) by dsimp [pts]; ring,
            abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
          linarith
      rw [DR.ssepCard_eq_sepCard_inter_iterDom realDoublingMap]
      have hcard : (Set.range pts).encard = ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
        rw [← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ,
          ENat.card_eq_coe_natCard, Nat.card_fin]
      exact hcard ▸ DR.encard_le_sepCard realDoublingMap hsep
  have hlow : ∀ n ≥ 1,
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2) ≤
        cardLog (DR.ssepCard realDoublingMap n (1 / 2) (Set.Icc 0 1)) / (n : ℝ≥0∞) := fun n hn ↦ by
    have hlog := cardLog_mono (hsep_ge n hn)
    rw [cardLog_coe, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have heq : ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2) =
        ENNReal.ofReal ((n - 1 : ℕ) * Real.log 2) / (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
      congr 1; ring
    exact heq ▸ ENNReal.div_le_div_right hlog (n : ℝ≥0∞)
  calc ENNReal.ofReal (Real.log 2)
      = Filter.limsup
          (fun n : ℕ ↦ ENNReal.ofReal (((n - 1 : ℕ) : ℝ) / n * Real.log 2)) Filter.atTop :=
        tendsto_sub_one_div_mul_log_two.limsup_eq.symm
    _ ≤ DR.metricScaleEntropy realDoublingMap (Set.Icc 0 1) (1 / 2) :=
        Filter.limsup_le_limsup <| (Filter.eventually_ge_atTop 1).mono hlow

/-- Compact covering cannot be dropped from uniform-factor entropy monotonicity:
`ContinuousMap.discreteToReal` is a uniformly continuous equivariant bijection from
`discreteRealDoublingMap` (under `discreteRealMetric`) to `realDoublingMap`, yet it is not a
factor map and strictly increases metric entropy from `0` to `ENNReal.ofReal (Real.log 2)`. -/
theorem example_uniformContinuous_not_factor_entropy_increase :
    @UniformContinuous ℝ ℝ discreteRealMetric.toUniformSpace Real.metricSpace.toUniformSpace
        (@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
          (@ContinuousMap.instFunLike ℝ ℝ ⊥ _) PaperLib.ContinuousMap.discreteToReal) ∧
      Function.Bijective
        (@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
          (@ContinuousMap.instFunLike ℝ ℝ ⊥ _) PaperLib.ContinuousMap.discreteToReal) ∧
      (∀ x : ℝ,
        realDoublingMap.toFun
          ((@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
            (@ContinuousMap.instFunLike ℝ ℝ ⊥ _) PaperLib.ContinuousMap.discreteToReal) x) =
          (@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
            (@ContinuousMap.instFunLike ℝ ℝ ⊥ _) PaperLib.ContinuousMap.discreteToReal)
            (@DeaconuRenaultMap.toFun ℝ ⊥ discreteRealDoublingMap x)) ∧
      ¬ @IsFactorMap ℝ ℝ ⊥ _ discreteRealDoublingMap realDoublingMap
        (@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
          (@ContinuousMap.instFunLike ℝ ℝ ⊥ _) PaperLib.ContinuousMap.discreteToReal) ∧
      @DR.metricEntropy ℝ discreteRealMetric discreteRealDoublingMap <
        DR.metricEntropy realDoublingMap := by
  refine ⟨?_, PaperLib.ContinuousMap.bijective_discreteToReal, fun x ↦ ?_,
    not_isFactorMap_discreteToReal, ?_⟩
  · rw [PaperLib.ContinuousMap.coe_discreteToReal]
    exact metricUniformlyContWrt_discreteRealMetric_real
  · simp [PaperLib.ContinuousMap.discreteToReal_apply, realDoublingMap_toFun,
      discreteRealDoublingMap_toFun]
  · rw [metricEntropy_discreteRealDoublingMap, metricEntropy_realDoublingMap]
    exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)

end RealDoublingExamples

end Papers.arxiv_2301_09238
