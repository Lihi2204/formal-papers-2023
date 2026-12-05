module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.SmallPSiteKernel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decoupling Comparison Estimate for Finite-Volume Kernels

Coordinate-splicing map `spliceFin`, Bernoulli product integral decomposition, boundary-validity
predicate `ValidBdy`, exterior compatibility set `GoodSet`, numerator sums `approxNum`, and the
exponential Dobrushin comparison bound `approxVolKernel_integral_sub_le` under standard Lean
axioms.

## Main declarations

- `approxVolKernel_integral_sub_le`: exponential decay bound in `(N + 1)` for the difference of
  expectations of any `Δ`-cylinder observable under `approxVolKernel` with boundary configurations
  agreeing on `hG.ballFinset ρ (N + 1)`.

## Source correspondence

Formalizes the finite-volume numerator-denominator decoupling and Dobrushin comparison bound used
in the proof of Theorem 1 (`thm: NonGibbsGeneral`, part (a)) in
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

section DecouplingComparison

private noncomputable def spliceFin {V : Type*} [DecidableEq V] (Λ : Finset V) (ω : Λ → Bool)
    (σ : V → Bool) : V → Bool :=
  fun x ↦ if hx : x ∈ Λ then ω ⟨x, hx⟩ else σ x

private lemma measurable_spliceFin {V : Type*} [DecidableEq V] (Λ : Finset V) :
    Measurable fun q : (Λ → Bool) × (V → Bool) ↦ spliceFin Λ q.1 q.2 := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ Λ
  · simp only [spliceFin, hx, ↓reduceDIte]
    exact (measurable_pi_apply (⟨x, hx⟩ : ↥Λ)).comp measurable_fst
  · simp only [spliceFin, hx, ↓reduceDIte]; exact (measurable_pi_apply x).comp measurable_snd

private lemma bernoulliField_map_spliceFin_eq {V : Type*} [DecidableEq V] (Λ : Finset V)
    (p : ℝ) :
    ((Measure.pi fun _ : Λ ↦ ProbabilityTheory.bernoulliMeasure true false (unitClamp p)).prod
        (bernoulliField V p)).map (fun q ↦ spliceFin Λ q.1 q.2) = bernoulliField V p := by
  let β := ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
  rw [bernoulliField_def]; refine Measure.eq_infinitePi (fun _ : V ↦ β) (fun s t ht ↦ ?_)
  have hs_meas : MeasurableSet ((s : Set V).pi t) :=
    MeasurableSet.pi (Finset.countable_toSet s) fun i _ ↦ ht i
  let tΛ : Λ → Set Bool := fun y ↦ if y.1 ∈ s then t y.1 else Set.univ
  have hpre : (fun q : (Λ → Bool) × (V → Bool) ↦ spliceFin Λ q.1 q.2) ⁻¹' ((s : Set V).pi t) =
      ((Set.univ : Set Λ).pi tΛ) ×ˢ ((s \ Λ : Finset V) : Set V).pi t := by
    ext ⟨ω, σ⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      Set.mem_univ, forall_true_left, Finset.mem_sdiff, Subtype.forall, tΛ, spliceFin]
    refine ⟨fun h ↦ ⟨fun y hyΛ ↦ ?_, fun i ⟨his, hiΛ⟩ ↦ by simpa [hiΛ] using h i his⟩,
      fun ⟨h1, h2⟩ i his ↦ ?_⟩
    · by_cases hys : y ∈ s <;> [simpa [hys, hyΛ] using h y hys; simp [hys]]
    · by_cases hiΛ : i ∈ Λ
      · simpa [hiΛ, his] using h1 i hiΛ
      · simpa [hiΛ] using h2 i ⟨his, hiΛ⟩
  rw [Measure.map_apply (measurable_spliceFin Λ) hs_meas, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.infinitePi_pi _ (fun i _ ↦ ht i)]
  have hprod1 : ∏ y : Λ, β (tΛ y) = ∏ i ∈ s ∩ Λ, β (t i) := by
    have hcongr : ∏ i ∈ Λ.attach, β (tΛ i) = ∏ i ∈ Λ, if i ∈ s then β (t i) else 1 := by
      rw [← Finset.prod_attach Λ (fun i ↦ if i ∈ s then β (t i) else 1)]
      exact Finset.prod_congr rfl fun i _ ↦ by
        dsimp [tΛ]; split_ifs with his <;> [rfl; simp only [measure_univ]]
    rw [show ∏ y : Λ, β (tΛ y) = ∏ i ∈ Λ.attach, β (tΛ i) from rfl, hcongr,
      ← Finset.prod_filter, show Λ.filter (· ∈ s) = s ∩ Λ by ext; simp [and_comm]]
  rw [hprod1, ← Finset.prod_union (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma integral_bernoulliField_eq_sum_weight {V : Type*} [DecidableEq V] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (Λ : Finset V) {f : (V → Bool) → ℝ}
    (hf : Measurable f) {M : ℝ} (hf_bdd : ∀ σ, |f σ| ≤ M) :
    ∫ σ, f σ ∂(bernoulliField V p) =
      ∑ ω : Λ → Bool, (∏ y : Λ, if ω y then p else 1 - p) *
        ∫ σ, f (spliceFin Λ ω σ) ∂(bernoulliField V p) := by
  let β := ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
  let μΛ : Measure (Λ → Bool) := Measure.pi fun _ ↦ β
  have hint : Integrable (fun q : (Λ → Bool) × (V → Bool) ↦ f (spliceFin Λ q.1 q.2))
      (μΛ.prod (bernoulliField V p)) :=
    Integrable.of_bound (hf.comp (measurable_spliceFin Λ)).aestronglyMeasurable M
      (Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
  calc ∫ σ, f σ ∂(bernoulliField V p)
    _ = ∫ σ, f σ ∂((μΛ.prod (bernoulliField V p)).map (fun q ↦ spliceFin Λ q.1 q.2)) := by
      rw [bernoulliField_map_spliceFin_eq Λ p]
    _ = ∫ q, f (spliceFin Λ q.1 q.2) ∂(μΛ.prod (bernoulliField V p)) :=
      integral_map (measurable_spliceFin Λ).aemeasurable hf.aestronglyMeasurable
    _ = ∫ ω, (∫ σ, f (spliceFin Λ ω σ) ∂(bernoulliField V p)) ∂μΛ :=
      MeasureTheory.integral_prod _ hint
    _ = ∑ ω : Λ → Bool, μΛ.real {ω} • ∫ σ, f (spliceFin Λ ω σ) ∂(bernoulliField V p) :=
      MeasureTheory.integral_fintype hint.integral_prod_left
    _ = ∑ ω : Λ → Bool, (∏ y : Λ, if ω y then p else 1 - p) *
        ∫ σ, f (spliceFin Λ ω σ) ∂(bernoulliField V p) :=
      Finset.sum_congr rfl fun ω _ ↦ by
        rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
        exact congrArg (· * _)
          (Finset.prod_congr rfl fun y _ ↦ bernoulliMeasure_real_singleton hp _)

private lemma integral_bernoulliField_zeroOn_eq {V : Type*} [DecidableEq V] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (Λ : Finset V) {h : (V → Bool) → ℝ}
    (hh : Measurable h) {M : ℝ} (hh_bdd : ∀ σ, |h σ| ≤ M) :
    ∫ σ in { σ : V → Bool | ∀ y ∈ Λ, σ y = false },
        h (spliceFin Λ (fun _ ↦ false) σ) ∂(bernoulliField V p) =
      (1 - p) ^ Λ.card * ∫ σ, h (spliceFin Λ (fun _ ↦ false) σ) ∂(bernoulliField V p) := by
  let E₀ : Set (V → Bool) := { σ | ∀ y ∈ Λ, σ y = false }
  have hE₀ : MeasurableSet E₀ := by
    rw [show E₀ = ⋂ y ∈ Λ, { σ : V → Bool | σ y = false } from by ext σ; simp [E₀]]
    exact Finset.measurableSet_biInter _ fun y _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply y)
  have hcomp : Measurable fun σ : V → Bool ↦ h (spliceFin Λ (fun _ ↦ false) σ) :=
    hh.comp ((measurable_spliceFin Λ).comp ((@measurable_const (Λ → Bool) (V → Bool) _ _
      (fun _ ↦ false)).prodMk measurable_id))
  rw [show { σ : V → Bool | ∀ y ∈ Λ, σ y = false } = E₀ from rfl, ← integral_indicator hE₀,
    integral_bernoulliField_eq_sum_weight hp Λ (hcomp.indicator hE₀) (M := max M 0) (fun σ ↦ by
      by_cases hσ : σ ∈ E₀
      · rw [Set.indicator_of_mem hσ]; exact (hh_bdd _).trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem hσ, abs_zero]; exact le_max_right M 0),
    Finset.sum_eq_single (fun _ ↦ false)]
  · have heq_fun : ∀ σ : V → Bool, E₀.indicator (fun τ ↦ h (spliceFin Λ (fun _ ↦ false) τ))
        (spliceFin Λ (fun _ ↦ false) σ) = h (spliceFin Λ (fun _ ↦ false) σ) := fun σ ↦ by
      rw [Set.indicator_of_mem (fun y hy ↦ by simp [spliceFin, hy]),
        show spliceFin Λ (fun _ ↦ false) (spliceFin Λ (fun _ ↦ false) σ) =
          spliceFin Λ (fun _ ↦ false) σ from by
        ext x; by_cases hx : x ∈ Λ <;> simp [spliceFin, hx]]
    simp [integral_congr_ae (Eventually.of_forall heq_fun)]
  · intro ω _ hω
    obtain ⟨y, hy⟩ : ∃ y : Λ, ω y = true := by
      by_contra hno; push Not at hno; exact hω (funext fun y ↦ Bool.eq_false_iff.mpr (hno y))
    have hz : ∀ σ, E₀.indicator (fun τ ↦ h (spliceFin Λ (fun _ ↦ false) τ))
        (spliceFin Λ ω σ) = 0 := fun σ ↦ Set.indicator_of_notMem (fun hm ↦ by
      have := hm y.1 y.2; simp [spliceFin, y.2, hy] at this) _
    simp_rw [hz]; simp
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def ValidBdy {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (Λ : Finset V) (η' : secondLayerSpace G) (ωΛ : Λ → Bool) : Prop :=
  ∀ u ∈ isolatedBdy G Λ η', ∃ y : Λ, G.Adj u y.1 ∧ ωΛ y = true

private def GoodSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (Λ : Finset V) (η' : secondLayerSpace G) (ωΛ : Λ → Bool) : Set (V → Bool) :=
  { σ | ∀ v ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ, η'.1 v = false →
    (∃ y : Λ, G.Adj v y.1 ∧ ωΛ y = true) → σ v = false }

private lemma measurableSet_goodSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (Λ : Finset V) (η' : secondLayerSpace G) (ωΛ : Λ → Bool) :
    MeasurableSet (GoodSet G Λ η' ωΛ) := by
  classical
  let F := (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).filter
    fun v ↦ η'.1 v = false ∧ ∃ y : Λ, G.Adj v y.1 ∧ ωΛ y = true
  rw [show GoodSet G Λ η' ωΛ = ⋂ v ∈ F, { σ : V → Bool | σ v = false } from by
    ext σ; simp [GoodSet, F]]
  exact Finset.measurableSet_biInter _ fun v _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply v)

private lemma mem_condCylinder_spliceFin_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {Λ : Finset V} {η' : secondLayerSpace G} {n : ℕ}
    (hBn : ∀ u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ,
      u ∈ hG.ballFinset ρ n ∧ G.neighborFinset u ⊆ hG.ballFinset ρ n)
    (ωΛ : Λ → Bool) (σ₀ : V → Bool) :
    spliceFin Λ ωΛ σ₀ ∈ condCylinder hG ρ Λ η' n ↔
      spliceFin Λ (fun _ ↦ false) σ₀ ∈ baseCondSet hG ρ Λ η' n ∧
        ValidBdy G Λ η' ωΛ ∧ σ₀ ∈ GoodSet G Λ η' ωΛ := by
  let σ := spliceFin Λ ωΛ σ₀; let σz := spliceFin Λ (fun _ ↦ false) σ₀
  have hσz_le : ∀ x, σz x = true → σ x = true := fun x hx ↦ by
    by_cases hxΛ : x ∈ Λ
    · simp [σz, spliceFin, hxΛ] at hx
    · simpa [σ, σz, spliceFin, hxΛ] using hx
  have hnonbdy : ∀ u ∉ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ, u ∉ Λ →
      ∀ w ∈ insert u (G.neighborFinset u), σ w = σz w := fun u hub huΛ w hw ↦ by
    by_cases hwΛ : w ∈ Λ
    · exfalso; apply hub; refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hwΛ, ?_⟩, huΛ⟩
      rcases Finset.mem_insert.mp hw with rfl | hw_nb
      · exact absurd hwΛ huΛ
      · rw [G.mem_neighborFinset] at hw_nb ⊢; exact hw_nb.symm
    · simp [σ, σz, spliceFin, hwΛ]
  constructor
  · intro hσ
    have hbase : σz ∈ baseCondSet hG ρ Λ η' n := by
      rw [mem_baseCondSet_iff]
      refine ⟨fun y hy ↦ by simp [σz, spliceFin, hy], fun u hu ↦ ?_⟩
      have huΛ := (Finset.mem_sdiff.mp hu).2
      have hσu := (mem_condCylinder_iff hG).mp hσ u hu
      split_ifs with h_iso
      · rw [(mem_isolatedBdy_iff.mp h_iso).2.2.1, removeIsolated_apply_eq_true] at hσu
        simpa [σz, σ, spliceFin, huΛ] using hσu.1
      · by_cases hub : u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ
        · cases hηu : η'.1 u
          · rw [removeIsolated_apply_eq_false]; by_contra hcon; push Not at hcon
            obtain ⟨hzu, z, hadj, hzz⟩ := hcon
            have h := (removeIsolated_apply_eq_true G σ u).mpr
              ⟨hσz_le u (Bool.eq_true_of_not_eq_false hzu), z, hadj,
                hσz_le z (Bool.eq_true_of_not_eq_false hzz)⟩
            rw [hσu, hηu] at h; exact Bool.false_ne_true h
          · have hnot : ¬ ∀ v, G.Adj u v → v ∉ Λ → η'.1 v = false := fun hall ↦
              h_iso (mem_isolatedBdy_iff.mpr
                ⟨by simpa [G.mem_neighborFinset] using (Finset.mem_sdiff.mp hub).1,
                  huΛ, hηu, hall⟩)
            push Not at hnot; obtain ⟨v, hadj, hvΛ, hv_f⟩ := hnot
            have hσv := (mem_condCylinder_iff hG).mp hσ v (Finset.mem_sdiff.mpr
              ⟨(hBn u hub).2 ((G.mem_neighborFinset u v).mpr hadj), hvΛ⟩)
            rw [Bool.eq_true_of_not_eq_false hv_f, removeIsolated_apply_eq_true] at hσv
            rw [hηu, removeIsolated_apply_eq_true] at hσu
            exact (removeIsolated_apply_eq_true G σz u).mpr
              ⟨by simpa [σz, σ, spliceFin, huΛ] using hσu.1, v, hadj,
                by simpa [σz, σ, spliceFin, hvΛ] using hσv.1⟩
        · rw [← removeIsolated_depends_on_closedNeighbor G (hnonbdy u hub huΛ), hσu]
    have hval : ValidBdy G Λ η' ωΛ := fun u hu_iso ↦ by
      have hm := mem_isolatedBdy_iff.mp hu_iso
      have hub : u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr
          ⟨_, hm.1.choose_spec.1, (G.mem_neighborFinset _ _).mpr hm.1.choose_spec.2⟩, hm.2.1⟩
      have hσu := (mem_condCylinder_iff hG).mp hσ u (Finset.mem_sdiff.mpr ⟨(hBn u hub).1, hm.2.1⟩)
      rw [hm.2.2.1, removeIsolated_apply_eq_true] at hσu
      obtain ⟨hσut, y, hadj, hσyt⟩ := hσu
      by_cases hyΛ : y ∈ Λ
      · exact ⟨⟨y, hyΛ⟩, hadj, by simpa [σ, spliceFin, hyΛ] using hσyt⟩
      · exfalso
        have hσy := (mem_condCylinder_iff hG).mp hσ y (Finset.mem_sdiff.mpr
          ⟨(hBn u hub).2 ((G.mem_neighborFinset u y).mpr hadj), hyΛ⟩)
        rw [hm.2.2.2 y hadj hyΛ, removeIsolated_apply_eq_false] at hσy
        exact hσy.elim (fun hyf ↦ by simp [hyf] at hσyt)
          fun hnb ↦ by have := hnb u hadj.symm; simp [this] at hσut
    have hgood : σ₀ ∈ GoodSet G Λ η' ωΛ := by
      rintro v hv_bdy hηv ⟨y, hadj, hωy⟩
      have hσv := (mem_condCylinder_iff hG).mp hσ v
        (Finset.mem_sdiff.mpr ⟨(hBn v hv_bdy).1, (Finset.mem_sdiff.mp hv_bdy).2⟩)
      rw [hηv, removeIsolated_apply_eq_false] at hσv
      exact hσv.elim (fun hvf ↦ by simpa [spliceFin, (Finset.mem_sdiff.mp hv_bdy).2] using hvf)
        fun hnb ↦ by have hσy := hnb y.1 hadj; simp [spliceFin, y.2] at hσy; simp [hωy] at hσy
    exact ⟨hbase, hval, hgood⟩
  · rintro ⟨hbase, hval, hgood⟩
    rw [mem_condCylinder_iff hG]; intro u hu
    rw [mem_baseCondSet_iff] at hbase
    have huΛ := (Finset.mem_sdiff.mp hu).2; have hbu := hbase.2 u hu
    by_cases h_iso : u ∈ isolatedBdy G Λ η'
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h_iso h)] at hbu
      obtain ⟨y, hadj, hωy⟩ := hval u h_iso
      rw [(mem_isolatedBdy_iff.mp h_iso).2.2.1, removeIsolated_apply_eq_true]
      exact ⟨by simpa [spliceFin, huΛ] using hbu, y.1, hadj, by simp [spliceFin, y.2, hωy]⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h_iso)] at hbu
      cases hηu : η'.1 u
      · rw [hηu] at hbu
        by_cases hub : u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ
        · by_cases hex : ∃ y : Λ, G.Adj u y.1 ∧ ωΛ y = true
          · exact (removeIsolated_apply_eq_false G σ u).mpr
              (Or.inl (by simp [σ, spliceFin, huΛ, hgood u hub hηu hex]))
          · have hagree : ∀ w ∈ insert u (G.neighborFinset u), σ w = σz w := fun w hw ↦ by
              by_cases hwΛ : w ∈ Λ
              · rcases Finset.mem_insert.mp hw with rfl | hw_nb
                · exact absurd hwΛ huΛ
                · have hωf : ωΛ ⟨w, hwΛ⟩ = false := Bool.eq_false_iff.mpr fun ht ↦
                    hex ⟨⟨w, hwΛ⟩, (G.mem_neighborFinset u w).mp hw_nb, ht⟩
                  simp [σ, σz, spliceFin, hwΛ, hωf]
              · simp [σ, σz, spliceFin, hwΛ]
            rw [removeIsolated_depends_on_closedNeighbor G hagree, hbu]
        · rw [removeIsolated_depends_on_closedNeighbor G (hnonbdy u hub huΛ), hbu]
      · rw [hηu] at hbu; rw [removeIsolated_apply_eq_true] at hbu ⊢
        obtain ⟨hσzu, z, hadj, hσzz⟩ := hbu
        exact ⟨hσz_le u hσzu, z, hadj, hσz_le z hσzz⟩

private noncomputable def approxNum {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G)
    (n : ℕ) (g' : secondLayerSpace G → ℝ) : ℝ := by
  classical
  exact ∑ ωΛ : Λ → Bool, if ValidBdy G Λ η' ωΛ then
    (∏ y : Λ, if ωΛ y then p else 1 - p) *
      ∫ σ in GoodSet G Λ η' ωΛ, g' (removeIsolatedMap G (spliceFin Λ ωΛ σ))
        ∂(baseCondMeasure p hG ρ Λ η' n)
  else 0

private lemma bernoulliField_condCylinder_integral_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) {n : ℕ}
    (hBn : ∀ u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ,
      u ∈ hG.ballFinset ρ n ∧ G.neighborFinset u ⊆ hG.ballFinset ρ n)
    {h : secondLayerSpace G → ℝ} (hh : Measurable h) {Mh : ℝ} (hh_bdd : ∀ ω', |h ω'| ≤ Mh) :
    ∫ σ in condCylinder hG ρ Λ η' n, h (removeIsolatedMap G σ) ∂(bernoulliField V p) =
      ((bernoulliField V p).real (baseCondSet hG ρ Λ η' n) / (1 - p) ^ Λ.card) *
        approxNum p hG ρ Λ η' n h := by
  classical
  have := isProbabilityMeasure_baseCondMeasure hp hG ρ Λ η' n
  have h1p_pow_ne : (1 - p) ^ Λ.card ≠ 0 := pow_ne_zero _ (sub_pos.mpr hp.2).ne'
  have hbase_pos : 0 < (bernoulliField V p).real (baseCondSet hG ρ Λ η' n) :=
    measureReal_def _ _ ▸ ENNReal.toReal_pos
      (bernoulliField_baseCondSet_pos hG ρ hp Λ η' n).ne' (measure_ne_top _ _)
  let H : (V → Bool) → ℝ := fun σ ↦ h (removeIsolatedMap G σ)
  have hH : Measurable H := hh.comp (measurable_removeIsolatedMap G)
  let C := condCylinder hG ρ Λ η' n
  rw [← integral_indicator (measurableSet_condCylinder hG ρ Λ η' n),
    integral_bernoulliField_eq_sum_weight (Set.Ioo_subset_Icc_self hp) Λ
      (hH.indicator (measurableSet_condCylinder hG ρ Λ η' n)) (M := max Mh 0) (fun σ ↦ by
        by_cases hσ : σ ∈ C
        · rw [Set.indicator_of_mem hσ]; exact (hh_bdd _).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hσ, abs_zero]; exact le_max_right _ _)]
  have hterm : ∀ ωΛ : Λ → Bool, (∏ y : Λ, if ωΛ y then p else 1 - p) *
        ∫ σ, C.indicator H (spliceFin Λ ωΛ σ) ∂(bernoulliField V p) =
      ((bernoulliField V p).real (baseCondSet hG ρ Λ η' n) / (1 - p) ^ Λ.card) *
        if ValidBdy G Λ η' ωΛ then (∏ y : Λ, if ωΛ y then p else 1 - p) *
          ∫ σ in GoodSet G Λ η' ωΛ, h (removeIsolatedMap G (spliceFin Λ ωΛ σ))
            ∂(baseCondMeasure p hG ρ Λ η' n) else 0 := fun ωΛ ↦ by
    by_cases hval : ValidBdy G Λ η' ωΛ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hval h)]
      let F₀ : (V → Bool) → ℝ := (baseCondSet hG ρ Λ η' n).indicator
        (fun σ₀ ↦ (GoodSet G Λ η' ωΛ).indicator (fun σ₀ ↦ H (spliceFin Λ ωΛ σ₀)) σ₀)
      have hF₀_meas : Measurable F₀ :=
        ((hH.comp ((measurable_spliceFin Λ).comp
          (measurable_const.prodMk measurable_id))).indicator
          (measurableSet_goodSet Λ η' ωΛ)).indicator (measurableSet_baseCondSet hG ρ Λ η' n)
      have heq_F₀ : ∀ σ : V → Bool,
          C.indicator H (spliceFin Λ ωΛ σ) = F₀ (spliceFin Λ (fun _ ↦ false) σ) := fun σ ↦ by
        have hmem_iff := mem_condCylinder_spliceFin_iff hG (η' := η') hBn ωΛ σ
        have hsp : spliceFin Λ ωΛ (spliceFin Λ (fun _ ↦ false) σ) = spliceFin Λ ωΛ σ := by
          ext x; by_cases hx : x ∈ Λ <;> simp [spliceFin, hx]
        have hgood_iff : spliceFin Λ (fun _ ↦ false) σ ∈ GoodSet G Λ η' ωΛ ↔
            σ ∈ GoodSet G Λ η' ωΛ := forall₄_congr fun v hv _ _ ↦ by
          simp [spliceFin, (Finset.mem_sdiff.mp hv).2]
        by_cases h1 : spliceFin Λ ωΛ σ ∈ C
        · obtain ⟨hb, _, hg⟩ := hmem_iff.mp h1
          rw [Set.indicator_of_mem h1]; dsimp only [F₀]
          rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hgood_iff.mpr hg), hsp]
        · rw [Set.indicator_of_notMem h1]; dsimp only [F₀]
          by_cases hb : spliceFin Λ (fun _ ↦ false) σ ∈ baseCondSet hG ρ Λ η' n
          · have hng : spliceFin Λ (fun _ ↦ false) σ ∉ GoodSet G Λ η' ωΛ := fun hg' ↦
              h1 (hmem_iff.mpr ⟨hb, hval, hgood_iff.mp hg'⟩)
            rw [Set.indicator_of_mem hb, Set.indicator_of_notMem hng]
          · rw [Set.indicator_of_notMem hb]
      simp_rw [heq_F₀]
      have hzero := integral_bernoulliField_zeroOn_eq (Set.Ioo_subset_Icc_self hp) Λ
        hF₀_meas (M := max Mh 0) fun σ₀ ↦ by
          dsimp only [F₀]
          by_cases hb : σ₀ ∈ baseCondSet hG ρ Λ η' n
          · rw [Set.indicator_of_mem hb]
            by_cases hg : σ₀ ∈ GoodSet G Λ η' ωΛ
            · rw [Set.indicator_of_mem hg]; exact (hh_bdd _).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem hg, abs_zero]; exact le_max_right _ _
          · rw [Set.indicator_of_notMem hb, abs_zero]; exact le_max_right _ _
      have hset_eq : ∫ σ in { σ : V → Bool | ∀ y ∈ Λ, σ y = false },
          F₀ (spliceFin Λ (fun _ ↦ false) σ) ∂(bernoulliField V p) =
          ∫ σ in baseCondSet hG ρ Λ η' n,
            (GoodSet G Λ η' ωΛ).indicator (fun σ ↦ H (spliceFin Λ ωΛ σ)) σ
              ∂(bernoulliField V p) := by
        have hE₀m : MeasurableSet { σ : V → Bool | ∀ y ∈ Λ, σ y = false } := by
          rw [show { σ : V → Bool | ∀ y ∈ Λ, σ y = false } =
              ⋂ y ∈ Λ, { σ : V → Bool | σ y = false } from by ext; simp]
          exact Finset.measurableSet_biInter _ fun y _ ↦
            (measurableSet_singleton false).preimage (measurable_pi_apply y)
        rw [← integral_indicator hE₀m,
          ← integral_indicator (measurableSet_baseCondSet hG ρ Λ η' n)]
        refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
        by_cases hσ₀ : ∀ y ∈ Λ, σ y = false
        · have hE₀ : spliceFin Λ (fun _ ↦ false) σ = σ := by
            ext x; by_cases hx : x ∈ Λ <;> simp [spliceFin, hx, hσ₀]
          rw [Set.indicator_of_mem hσ₀, hE₀]
        · rw [Set.indicator_of_notMem hσ₀, Set.indicator_of_notMem fun hb ↦
            hσ₀ ((mem_baseCondSet_iff hG).mp hb).1]
      have hcond_int : ∫ σ in baseCondSet hG ρ Λ η' n,
          (GoodSet G Λ η' ωΛ).indicator (fun σ ↦ H (spliceFin Λ ωΛ σ)) σ ∂(bernoulliField V p) =
          (bernoulliField V p).real (baseCondSet hG ρ Λ η' n) *
            ∫ σ in GoodSet G Λ η' ωΛ, H (spliceFin Λ ωΛ σ) ∂(baseCondMeasure p hG ρ Λ η' n) := by
        rw [← integral_indicator (measurableSet_goodSet Λ η' ωΛ),
          baseCondMeasure_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
          ENNReal.toReal_inv, ← measureReal_def, mul_inv_cancel_left₀ hbase_pos.ne']
      rw [hset_eq, hcond_int] at hzero
      have hsol : ∫ σ, F₀ (spliceFin Λ (fun _ ↦ false) σ) ∂(bernoulliField V p) =
          ((bernoulliField V p).real (baseCondSet hG ρ Λ η' n) / (1 - p) ^ Λ.card) *
            ∫ σ in GoodSet G Λ η' ωΛ, H (spliceFin Λ ωΛ σ) ∂(baseCondMeasure p hG ρ Λ η' n) := by
        field_simp [h1p_pow_ne]; linarith
      rw [hsol]; dsimp [H]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hval), mul_zero]
      have hz : ∀ σ, C.indicator H (spliceFin Λ ωΛ σ) = 0 := fun σ ↦
        Set.indicator_of_notMem (fun hm ↦
          hval ((mem_condCylinder_spliceFin_iff hG (η' := η') hBn ωΛ σ).mp hm).2.1) _
      simp_rw [hz]; simp
  dsimp only [approxNum]; rw [Finset.sum_congr rfl fun ωΛ _ ↦ hterm ωΛ, ← Finset.mul_sum]

private lemma approxVolKernel_integral_eq_div {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (Λ : Finset V) (η' : secondLayerSpace G) {n : ℕ}
    (hBn : ∀ u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ,
      u ∈ hG.ballFinset ρ n ∧ G.neighborFinset u ⊆ hG.ballFinset ρ n)
    {g' : secondLayerSpace G → ℝ} (hg' : Measurable g') {M_g : ℝ}
    (hg'_bdd : ∀ ω', |g' ω'| ≤ M_g) :
    ∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n η') =
      approxNum p hG ρ Λ η' n g' / approxNum p hG ρ Λ η' n (fun _ ↦ 1) := by
  have hbase_ne : (bernoulliField V p).real (baseCondSet hG ρ Λ η' n) ≠ 0 :=
    (measureReal_def _ _ ▸ ENNReal.toReal_pos
      (bernoulliField_baseCondSet_pos hG ρ hp Λ η' n).ne' (measure_ne_top _ _)).ne'
  have hcond_pos : 0 < (bernoulliField V p).real (condCylinder hG ρ Λ η' n) :=
    measureReal_def _ _ ▸ ENNReal.toReal_pos
      (bernoulliField_condCylinder_pos hG ρ hp Λ η' n).ne' (measure_ne_top _ _)
  have hnum := bernoulliField_condCylinder_integral_eq hp hG ρ Λ η' hBn hg' hg'_bdd
  have hden := bernoulliField_condCylinder_integral_eq hp hG ρ Λ η' hBn
    (h := fun _ ↦ 1) measurable_const (Mh := 1) (fun _ ↦ by norm_num)
  rw [setIntegral_const, smul_eq_mul, mul_one] at hden
  have hden_ne : approxNum p hG ρ Λ η' n (fun _ ↦ 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden; exact hcond_pos.ne' hden
  rw [approxVolKernel_apply, integral_map (measurable_removeIsolatedMap G).aemeasurable
    hg'.aestronglyMeasurable, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← measureReal_def, hnum, hden]
  have hpow_ne : (1 - p) ^ Λ.card ≠ 0 := pow_ne_zero _ (sub_pos.mpr hp.2).ne'
  field_simp [hbase_ne, hden_ne, hpow_ne]

private lemma baseCondMeasure_goodAllTrue_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (Λ : Finset V) (η' : secondLayerSpace G) {N n : ℕ} (hN : radBound (G := G) Λ ρ ≤ N)
    (hNn : N + 1 ≤ n) :
    (1 - p) ^ (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).card ≤
      (baseCondMeasure p hG ρ Λ η' n).real (GoodSet G Λ η' (fun _ ↦ true)) := by
  classical
  let Q := baseCondMeasure p hG ρ Λ η' n; let π := baseSiteKernel p hG ρ Λ η' n
  have := isProbabilityMeasure_baseCondMeasure hp hG ρ Λ η' n
  let B₀ := (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).filter fun v ↦ η'.1 v = false
  have hGood_eq : GoodSet G Λ η' (fun _ ↦ true) =
      ⋂ v ∈ B₀, { σ : V → Bool | σ v = false } := by
    ext σ; simp only [GoodSet, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, B₀]
    refine ⟨fun h v ⟨hv_bdy, hηv⟩ ↦ ?_, fun h v hv_bdy hηv _ ↦ h v ⟨hv_bdy, hηv⟩⟩
    obtain ⟨y, hyΛ, hyu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv_bdy).1
    exact h v hv_bdy hηv ⟨⟨y, hyΛ⟩, (G.mem_neighborFinset y v).mp hyu |>.symm, trivial⟩
  have hpeel : ∀ F : Finset V, F ⊆ B₀ →
      (1 - p) ^ F.card ≤ Q.real (⋂ v ∈ F, { σ : V → Bool | σ v = false }) := by
    intro F hF; induction F using Finset.induction_on with
    | empty => simp
    | @insert v F hvF ih =>
      have hvB := hF (Finset.mem_insert_self v F)
      have hv_bdy := (Finset.mem_filter.mp hvB).1; have hηv := (Finset.mem_filter.mp hvB).2
      let E_F : Set (V → Bool) := ⋂ u ∈ F, { σ : V → Bool | σ u = false }
      let E_all : Set (V → Bool) := ⋂ u ∈ insert v F, { σ : V → Bool | σ u = false }
      have hE_F_meas : MeasurableSet E_F := Finset.measurableSet_biInter _ fun u _ ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply u)
      have hE_all_meas : MeasurableSet E_all := Finset.measurableSet_biInter _ fun u _ ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply u)
      have hsite := baseCondMeasure_siteDLR hp hG ρ Λ η' hNn
        (bdy_subset_ballFinset_of_radBound hG hN v hv_bdy)
        ((measurable_const : Measurable (fun _ : V → Bool ↦ (1 : ℝ))).indicator hE_all_meas)
        (M := 1) fun σ ↦ by by_cases hσ : σ ∈ E_all <;> simp [hσ]
      have hrhs_fn : ∀ σ : V → Bool,
          siteCondExp π v (E_all.indicator (fun _ ↦ (1 : ℝ))) σ =
            E_F.indicator (fun ζ ↦ (π v ζ).real {false}) σ := fun σ ↦ by
        rw [siteCondExp_apply]
        have hind_b : (fun b : Bool ↦ E_all.indicator (fun _ ↦ (1 : ℝ)) (updateCoord σ v b)) =
            fun b ↦ if σ ∈ E_F then ({false} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) b else 0 := by
          ext b
          have hEF_upd : updateCoord σ v b ∈ E_F ↔ σ ∈ E_F := by
            simp only [E_F, Set.mem_iInter, Set.mem_ofPred_eq]
            exact forall₂_congr fun u hu ↦ by
              rw [updateCoord_of_ne (show u ≠ v from fun h ↦ hvF (h ▸ hu))]
          rw [show E_all = { σ : V → Bool | σ v = false } ∩ E_F from by ext; simp [E_all, E_F]]
          by_cases hσF : σ ∈ E_F <;> by_cases hb : b = false
          · subst hb; simp [hσF, hEF_upd.mpr hσF]
          · simp [hσF, hb]
          · subst hb; simp [hσF, mt hEF_upd.mp hσF]
          · simp [hσF, hb]
        rw [hind_b]; by_cases hσF : σ ∈ E_F
        · simp only [hσF, ↓reduceIte]
          rw [integral_indicator (measurableSet_singleton false), setIntegral_const, smul_eq_mul,
            mul_one, Set.indicator_of_mem hσF]
        · simp [hσF]
      have hge_1mp : ∀ ζ : V → Bool, 1 - p ≤ (π v ζ).real {false} := fun ζ ↦ by
        dsimp only [π]; rw [baseSiteKernel_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_sdiff.mp hv_bdy).2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hηv]))]
        split_ifs
        · simp; linarith [hp.1]
        · simp; linarith [hp.1]
        · rw [bernoulliMeasure_real_singleton (Set.Ioo_subset_Icc_self hp) false]; simp
      have hint_ge : (1 - p) * Q.real E_F ≤ Q.real E_all := by
        rw [show Q.real E_all = ∫ σ, E_all.indicator (fun _ ↦ (1 : ℝ)) σ ∂Q by
            rw [integral_indicator hE_all_meas, setIntegral_const, smul_eq_mul, mul_one],
          hsite, show (1 - p) * Q.real E_F = ∫ σ, E_F.indicator (fun _ ↦ 1 - p) σ ∂Q by
            rw [integral_indicator hE_F_meas, setIntegral_const, smul_eq_mul, mul_comm]]
        change ∫ σ, E_F.indicator (fun _ ↦ 1 - p) σ ∂Q ≤
          ∫ σ, siteCondExp π v (E_all.indicator (fun _ ↦ (1 : ℝ))) σ ∂Q
        simp_rw [hrhs_fn]
        refine integral_mono ((integrable_const (1 - p)).indicator hE_F_meas)
          (Integrable.of_bound
            ((measurable_siteCondExp π v
              ((measurable_const : Measurable (fun _ : V → Bool ↦ (1 : ℝ))).indicator
                hE_all_meas)).aestronglyMeasurable.congr (Eventually.of_forall hrhs_fn))
            1 (Eventually.of_forall fun ζ ↦ by
              have := (instIsMarkovKernelBaseSiteKernel p hG ρ Λ η' n v).isProbabilityMeasure ζ
              by_cases hζ : ζ ∈ E_F
              · rw [Set.indicator_of_mem hζ, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
                exact measureReal_le_one
              · simp [hζ]))
          fun σ ↦ by by_cases hσ : σ ∈ E_F <;> simp [hσ, hge_1mp σ]
      calc (1 - p) ^ (insert v F).card
        _ = (1 - p) * (1 - p) ^ F.card := by rw [Finset.card_insert_of_notMem hvF, pow_succ']
        _ ≤ (1 - p) * Q.real E_F :=
          mul_le_mul_of_nonneg_left (ih (Finset.Subset.trans (Finset.subset_insert v F) hF))
            (sub_pos.mpr hp.2).le
        _ ≤ Q.real E_all := hint_ge
  rw [hGood_eq]
  exact (pow_le_pow_of_le_one (sub_pos.mpr hp.2).le (by linarith [hp.1])
    (Finset.card_le_card (Finset.filter_subset _ _))).trans (hpeel B₀ Finset.Subset.rfl)

private lemma approxNum_one_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V)
    (η' : secondLayerSpace G) {N n : ℕ} (hN : radBound (G := G) Λ ρ ≤ N) (hNn : N + 1 ≤ n) :
    p ^ Λ.card * (1 - p) ^ (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).card ≤
      approxNum p hG ρ Λ η' n (fun _ ↦ 1) := by
  classical
  have := isProbabilityMeasure_baseCondMeasure hp hG ρ Λ η' n
  let ω₁ : Λ → Bool := fun _ ↦ true
  have hval : ValidBdy G Λ η' ω₁ := fun u hu ↦ by
    obtain ⟨y, hyΛ, hyu⟩ := (mem_isolatedBdy_iff.mp hu).1; exact ⟨⟨y, hyΛ⟩, hyu.symm, rfl⟩
  dsimp only [approxNum]
  refine le_trans ?_ (Finset.single_le_sum (fun ωΛ _ ↦ by
    split_ifs
    · refine mul_nonneg (Finset.prod_nonneg fun y _ ↦ by
        split_ifs <;> linarith [hp.1.le, hp.2.le])
        (setIntegral_nonneg (measurableSet_goodSet Λ η' ωΛ) fun _ _ ↦ zero_le_one)
    · exact le_rfl) (Finset.mem_univ ω₁))
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hval h), setIntegral_const, smul_eq_mul, mul_one]
  simp only [ω₁, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  exact mul_le_mul_of_nonneg_left (baseCondMeasure_goodAllTrue_ge hp hG ρ Λ η' hN hNn)
    (pow_nonneg hp.1.le _)

private lemma measurableSet_goodSet_cylinderEvents {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (Λ : Finset V) (η' : secondLayerSpace G) (ωΛ : Λ → Bool) :
    MeasurableSet[cylinderEvents
        ((Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ : Finset V) : Set V)]
      (GoodSet G Λ η' ωΛ) := by
  classical
  let F := (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).filter
    fun v ↦ η'.1 v = false ∧ ∃ y : Λ, G.Adj v y.1 ∧ ωΛ y = true
  rw [show GoodSet G Λ η' ωΛ = ⋂ v ∈ F, (fun σ : V → Bool ↦ σ v) ⁻¹' {false} from by
    ext σ; simp [GoodSet, F]]
  exact MeasurableSet.biInter (Finset.countable_toSet F) fun v hv ↦
    (measurableSet_singleton false).preimage
      (measurable_cylinderEvent_apply (Finset.mem_coe.mpr (Finset.filter_subset _ _ hv)))

private lemma measurable_spliceRemove_cylinderEvents {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (Λ Δ : Finset V) (ωΛ : Λ → Bool) :
    @Measurable (V → Bool) (secondLayerSpace G)
      (cylinderEvents ((Δ ∪ Δ.biUnion (fun y ↦ G.neighborFinset y) : Finset V) : Set V))
      (cylinderEventsOn (secondLayerSpace G) (Δ : Set V))
      (fun σ ↦ removeIsolatedMap G (spliceFin Λ ωΛ σ)) := by
  classical
  let KΔ := Δ ∪ Δ.biUnion (fun y ↦ G.neighborFinset y)
  let φ : (V → Bool) → (Δ → Bool) := fun σ u ↦ removeIsolated G (spliceFin Λ ωΛ σ) u.1
  have hφ : @Measurable (V → Bool) (Δ → Bool) (cylinderEvents (KΔ : Set V)) inferInstance φ := by
    refine (@measurable_pi_iff (V → Bool) Δ (fun _ ↦ Bool)
      (cylinderEvents (KΔ : Set V)) _ φ).mpr fun u s _ ↦ ?_
    have hcoord : ∀ w ∈ KΔ, MeasurableSet[cylinderEvents (KΔ : Set V)]
        { σ : V → Bool | spliceFin Λ ωΛ σ w = true } := fun w hw ↦ by
      by_cases hwΛ : w ∈ Λ
      · by_cases hω : ωΛ ⟨w, hwΛ⟩ = true
        · rw [show { σ : V → Bool | spliceFin Λ ωΛ σ w = true } = Set.univ from by
            ext σ; simp [spliceFin, hwΛ, hω]]
          exact @MeasurableSet.univ _ (cylinderEvents (KΔ : Set V))
        · rw [show { σ : V → Bool | spliceFin Λ ωΛ σ w = true } = ∅ from by
            ext σ; simp [spliceFin, hwΛ, hω]]
          exact @MeasurableSet.empty _ (cylinderEvents (KΔ : Set V))
      · rw [show { σ : V → Bool | spliceFin Λ ωΛ σ w = true } =
            (fun σ : V → Bool ↦ σ w) ⁻¹' {true} from by ext σ; simp [spliceFin, hwΛ]]
        exact (measurableSet_singleton true).preimage
          (measurable_cylinderEvent_apply (Finset.mem_coe.mpr hw))
    have htrue : MeasurableSet[cylinderEvents (KΔ : Set V)]
        { σ : V → Bool | φ σ u = true } := by
      rw [show { σ : V → Bool | φ σ u = true } =
          { σ : V → Bool | spliceFin Λ ωΛ σ u.1 = true } ∩
            ⋃ v ∈ G.neighborFinset u.1, { σ : V → Bool | spliceFin Λ ωΛ σ v = true } from by
        ext σ; simp [φ, removeIsolated_apply_eq_true, G.mem_neighborFinset]]
      exact (hcoord u.1 (Finset.mem_union_left _ u.2)).inter
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun v hv ↦
          hcoord v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u.1, u.2, hv⟩)))
    have hsub : (fun σ : V → Bool ↦ φ σ u) ⁻¹' s =
        (if true ∈ s then { σ : V → Bool | φ σ u = true } else ∅) ∪
          (if false ∈ s then { σ : V → Bool | φ σ u = true }ᶜ else ∅) := by
      ext σ; cases h : φ σ u <;> simp [h]
    rw [hsub]
    refine @MeasurableSet.union _ (cylinderEvents (KΔ : Set V)) _ _ ?_ ?_ <;> split_ifs <;>
      first | exact @MeasurableSet.empty _ (cylinderEvents (KΔ : Set V))
            | exact htrue
            | exact htrue.compl
  change @Measurable (V → Bool) (secondLayerSpace G) (cylinderEvents (KΔ : Set V))
    (cylinderEventsOn (secondLayerSpace G) (Δ : Set V))
    (fun σ ↦ removeIsolatedMap G (spliceFin Λ ωΛ σ))
  rw [cylinderEventsOn_eq_comap_restrict, @measurable_iff_comap_le (V → Bool) (secondLayerSpace G)
    (cylinderEvents (KΔ : Set V))
    (MeasurableSpace.comap (fun (ω : secondLayerSpace G) (k : Δ) ↦ ω.1 k.1) inferInstance)
    (fun σ ↦ removeIsolatedMap G (spliceFin Λ ωΛ σ)), MeasurableSpace.comap_comp]
  rw [show (fun (ω : secondLayerSpace G) (k : Δ) ↦ ω.1 k.1) ∘
      (fun σ ↦ removeIsolatedMap G (spliceFin Λ ωΛ σ)) = φ from by
    ext σ k; exact congrFun (coe_removeIsolatedMap G _) k.1]
  exact (@measurable_iff_comap_le (V → Bool) (Δ → Bool) (cylinderEvents (KΔ : Set V))
    inferInstance φ).mp hφ

/-- Exponential Dobrushin comparison bound for expectations of `Δ`-cylinder observables under
`approxVolKernel` with boundary conditions agreeing on `hG.ballFinset ρ (N + 1)`. -/
theorem approxVolKernel_integral_sub_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dMax : ℕ} (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (hdeg : ∀ x, G.degree x ≤ dMax + 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (p1Threshold dMax)) (Λ Δ : Finset V) (M_g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g' : secondLayerSpace G → ℝ),
        Measurable[cylinderEventsOn (secondLayerSpace G) (Δ : Set V)] g' →
        (∀ ω', |g' ω'| ≤ M_g) →
        ∀ (N n₁ n₂ : ℕ) (η₁' η₂' : secondLayerSpace G),
          radBound (G := G) Λ ρ ≤ N → N + 1 ≤ n₁ → N + 1 ≤ n₂ →
          (∀ x ∈ hG.ballFinset ρ (N + 1), η₁'.1 x = η₂'.1 x) →
          |∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n₁ η₁') -
            ∫ ω', g' ω' ∂(approxVolKernel p hG ρ Λ n₂ η₂')| ≤
            C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) := by
  have hp01 := mem_Ioo_zero_one_of_mem_p1Threshold hp
  let c : ℝ := ((dMax : ℝ) + 1) * p
  have hc_nn : 0 ≤ c := mul_nonneg (by positivity) hp01.1.le
  have hc_half : c < 1 / 2 := dMax_add_one_mul_lt_half hp.2
  have hq_val : (1 + max c (1 / 2)) / (2 * max c (1 / 2)) = (3 / 2 : ℝ) := by
    rw [max_eq_right hc_half.le]; norm_num
  let M' : ℝ := max M_g 1; have hM'_ge1 : 1 ≤ M' := le_max_right M_g 1
  let K : Finset V := (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ) ∪
    (Δ ∪ Δ.biUnion (fun y ↦ G.neighborFinset y))
  let B_K : ℝ := 4 * ∑ i ∈ K, (2 * M') * (3 / 2 : ℝ) ^ (G.dist ρ i)
  have hB_K_nn : 0 ≤ B_K := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by linarith) (by positivity))
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp01.2
  let D_min : ℝ := p ^ Λ.card * (1 - p) ^ (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).card
  have hDmin_pos : 0 < D_min := mul_pos (pow_pos hp01.1 _) (pow_pos h1p_pos _)
  let C : ℝ := (1 + M') * B_K / D_min
  refine ⟨C, div_nonneg (mul_nonneg (by linarith) hB_K_nn) hDmin_pos.le,
    fun g' hg'_cyl hg'_bdd N n₁ n₂ η₁' η₂' hN hn₁ hn₂ heq_ball ↦ ?_⟩
  have := isProbabilityMeasure_baseCondMeasure hp01 hG ρ Λ η₁' n₁
  have := isProbabilityMeasure_baseCondMeasure hp01 hG ρ Λ η₂' n₂
  have hBn₁ := hBn_of_radBound hG hN hn₁; have hBn₂ := hBn_of_radBound hG hN hn₂
  have hg'_amb : Measurable g' :=
    hg'_cyl.mono (cylinderEventsOn_le (secondLayerSpace G) (Δ : Set V)) le_rfl
  have hM'_bdd : ∀ ω', |g' ω'| ≤ M' := fun ω' ↦ (hg'_bdd ω').trans (le_max_left M_g 1)
  have hiso_eq : isolatedBdy G Λ η₁' = isolatedBdy G Λ η₂' := by
    ext u; simp only [mem_isolatedBdy_iff]
    refine and_congr_right fun hm1 ↦ and_congr_right fun huΛ ↦ ?_
    have huN := bdy_subset_ballFinset_of_radBound hG hN u (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_, hm1.choose_spec.1,
        (G.mem_neighborFinset _ _).mpr hm1.choose_spec.2⟩, huΛ⟩)
    rw [heq_ball u (ballFinset_mono hG ρ (Nat.le_succ N) huN)]
    exact and_congr_right fun _ ↦ forall₃_congr fun v hadj _ ↦ by
      rw [heq_ball v (adj_mem_ballFinset_succ hG huN hadj)]
  have hgood_eq : ∀ ωΛ : Λ → Bool, GoodSet G Λ η₁' ωΛ = GoodSet G Λ η₂' ωΛ := fun ωΛ ↦ by
    ext σ; simp only [GoodSet, Set.mem_ofPred_eq]
    exact forall₂_congr fun v hv ↦ by
      rw [heq_ball v (ballFinset_mono hG ρ (Nat.le_succ N)
        (bdy_subset_ballFinset_of_radBound hG hN v hv))]
  let Q₁ := baseCondMeasure p hG ρ Λ η₁' n₁; let Q₂ := baseCondMeasure p hG ρ Λ η₂' n₂
  let b₀ : V → ℝ := fun j ↦ if j ∈ K then 2 * M' else 0
  have hcomp_one : ∀ (h : secondLayerSpace G → ℝ),
      Measurable[cylinderEventsOn (secondLayerSpace G) (Δ : Set V)] h → (∀ ω', |h ω'| ≤ M') →
      ∀ ωΛ : Λ → Bool,
        |∫ σ, (GoodSet G Λ η₁' ωΛ).indicator
            (fun σ ↦ h (removeIsolatedMap G (spliceFin Λ ωΛ σ))) σ ∂Q₁ -
          ∫ σ, (GoodSet G Λ η₂' ωΛ).indicator
            (fun σ ↦ h (removeIsolatedMap G (spliceFin Λ ωΛ σ))) σ ∂Q₂| ≤
          B_K * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) := fun h hh_cyl hh_bdd ωΛ ↦ by
    let F : (V → Bool) → ℝ := (GoodSet G Λ η₁' ωΛ).indicator
      fun σ ↦ h (removeIsolatedMap G (spliceFin Λ ωΛ σ))
    have hF_cyl : Measurable[cylinderEvents (K : Set V)] F :=
      (hh_cyl.comp ((measurable_spliceRemove_cylinderEvents Λ Δ ωΛ).mono
        (cylinderEvents_mono (Finset.coe_subset.mpr Finset.subset_union_right)) le_rfl)).indicator
        (cylinderEvents_mono (Finset.coe_subset.mpr Finset.subset_union_left) _
          (measurableSet_goodSet_cylinderEvents Λ η₁' ωΛ))
    have hF_bdd : ∀ σ, |F σ| ≤ M' := fun σ ↦ by
      dsimp [F]; by_cases hσ : σ ∈ GoodSet G Λ η₁' ωΛ <;>
        [simp [hσ, hh_bdd]; (simp [hσ]; linarith)]
    have hdob := abs_integral_sub_integral_le_of_eq_siteKernel_on_finset_of_cylinderEvents
      (fun j hj ↦ (hG.mem_ballFinset_iff).mpr (by simpa [SimpleGraph.vertexLength_def] using hj))
      hc_nn (hc_half.trans (by norm_num))
      (fun i _ η ζ heq ↦ baseSiteKernel_boundaryOnly p hG ρ Λ η₁' n₁ i η ζ heq)
      (fun i hi ↦ baseSiteKernel_eq_of_eq_on_ball p hG ρ Λ hn₁ hn₂ heq_ball hi)
      (fun i _ ↦ baseSiteKernel_quasilocal p hG ρ Λ η₁' n₁ i)
      (fun i _ ↦ ⟨G.neighborFinset i, baseSiteKernel_dobrushin_bound hp01 hG ρ Λ η₁' n₁ hdeg i⟩)
      (fun i hi f hf ⟨_, hMf⟩ ↦ baseCondMeasure_siteDLR hp01 hG ρ Λ η₁' hn₁ hi hf hMf)
      (fun i hi f hf ⟨_, hMf⟩ ↦ baseCondMeasure_siteDLR hp01 hG ρ Λ η₂' hn₂ hi hf hMf)
      K hF_cyl ⟨M', hF_bdd⟩ (b₀ := b₀) (fun j ↦ by dsimp only [b₀]; split_ifs <;> linarith)
      (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
      fun j η ζ heq ↦ by
        by_cases hj : j ∈ K
        · dsimp only [b₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
          exact (abs_sub _ _).trans ((add_le_add (hF_bdd η) (hF_bdd ζ)).trans_eq (two_mul M').symm)
        · dsimp only [b₀]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), eq_of_measurable_cylinderEvents hF_cyl
            fun k hk ↦ heq k (fun hkj ↦ hj (hkj ▸ Finset.mem_coe.mp hk)), sub_self, abs_zero]
    dsimp only at hdob; rw [hq_val] at hdob
    have hsum_eq : 4 * (∑ i ∈ K, b₀ i * (3 / 2 : ℝ) ^ (G.dist ρ i)) = B_K :=
      congrArg (4 * ·) (Finset.sum_congr rfl fun i hi ↦ by simp [b₀, hi])
    dsimp only [b₀] at hsum_eq; dsimp only [F] at hdob
    rw [hsum_eq] at hdob; rw [← hgood_eq ωΛ]; exact hdob
  have hsum_wt : ∑ ωΛ : Λ → Bool, ∏ y : Λ, (if ωΛ y then p else 1 - p) = 1 := by
    refine (Finset.sum_congr rfl fun ωΛ _ ↦ ?_).trans
      (sum_bernoulliWeight_eq_one p Λ (fun _ ↦ false))
    rw [bernoulliWeight_def, ← Finset.prod_coe_sort Λ]
    exact Finset.prod_congr rfl fun y _ ↦ by simp [y.2]
  have hN_diff : ∀ (h : secondLayerSpace G → ℝ),
      Measurable[cylinderEventsOn (secondLayerSpace G) (Δ : Set V)] h → (∀ ω', |h ω'| ≤ M') →
      |approxNum p hG ρ Λ η₁' n₁ h - approxNum p hG ρ Λ η₂' n₂ h| ≤
        B_K * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) := fun h hh_cyl hh_bdd ↦ by
    classical
    dsimp only [approxNum]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ωΛ _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hsum_wt, one_mul]))
    have hwt_nn : 0 ≤ ∏ y : Λ, if ωΛ y then p else 1 - p :=
      Finset.prod_nonneg fun y _ ↦ by split_ifs <;> linarith [hp01.1.le, hp01.2.le]
    have hv_iff : ValidBdy G Λ η₁' ωΛ ↔ ValidBdy G Λ η₂' ωΛ := by simp [ValidBdy, hiso_eq]
    by_cases hv : ValidBdy G Λ η₁' ωΛ
    · have hv2 := hv_iff.mp hv
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h), ite_eq_left_iff.mpr (fun h ↦ absurd hv2 h),
        ← mul_sub, abs_mul, abs_of_nonneg hwt_nn,
        ← integral_indicator (measurableSet_goodSet Λ η₁' ωΛ),
        ← integral_indicator (measurableSet_goodSet Λ η₂' ωΛ)]
      exact mul_le_mul_of_nonneg_left (hcomp_one h hh_cyl hh_bdd ωΛ) hwt_nn
    · have hv2 : ¬ ValidBdy G Λ η₂' ωΛ := fun h ↦ hv (hv_iff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv2), sub_self, abs_zero]
      exact mul_nonneg hwt_nn (mul_nonneg hB_K_nn (by positivity))
  have hN_g := hN_diff g' hg'_cyl hM'_bdd
  have hN_1 := hN_diff (fun _ ↦ 1) measurable_const (fun _ ↦ by rw [abs_one]; exact hM'_ge1)
  have hD₁_ge : D_min ≤ approxNum p hG ρ Λ η₁' n₁ (fun _ ↦ 1) :=
    approxNum_one_ge hp01 hG ρ Λ η₁' hN hn₁
  have hD₂_ge : D_min ≤ approxNum p hG ρ Λ η₂' n₂ (fun _ ↦ 1) :=
    approxNum_one_ge hp01 hG ρ Λ η₂' hN hn₂
  have hD₁_pos := hDmin_pos.trans_le hD₁_ge; have hD₂_pos := hDmin_pos.trans_le hD₂_ge
  have hN₂_bdd : |approxNum p hG ρ Λ η₂' n₂ g'| ≤
      M' * approxNum p hG ρ Λ η₂' n₂ (fun _ ↦ 1) := by
    classical
    dsimp only [approxNum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ωΛ _ ↦ ?_; split_ifs
    · have hwt_nn : 0 ≤ ∏ y : Λ, if ωΛ y then p else 1 - p :=
        Finset.prod_nonneg fun y _ ↦ by split_ifs <;> linarith [hp01.1.le, hp01.2.le]
      rw [abs_mul, abs_of_nonneg hwt_nn, ← mul_assoc, mul_comm M', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hwt_nn
      rw [setIntegral_const, smul_eq_mul, mul_one]
      have hbd := norm_setIntegral_le_of_norm_le_const (μ := Q₂) (s := GoodSet G Λ η₂' ωΛ)
        (f := fun σ ↦ g' (removeIsolatedMap G (spliceFin Λ ωΛ σ))) (C := M')
        (measure_lt_top Q₂ _) fun σ _ ↦ (Real.norm_eq_abs _).trans_le (hM'_bdd _)
      simpa only [Real.norm_eq_abs] using hbd
    · simp
  rw [approxVolKernel_integral_eq_div hp01 hG ρ Λ η₁' hBn₁ hg'_amb hg'_bdd,
    approxVolKernel_integral_eq_div hp01 hG ρ Λ η₂' hBn₂ hg'_amb hg'_bdd]
  let N₁ := approxNum p hG ρ Λ η₁' n₁ g'; let N₂ := approxNum p hG ρ Λ η₂' n₂ g'
  let D₁ := approxNum p hG ρ Λ η₁' n₁ (fun _ ↦ 1); let D₂ := approxNum p hG ρ Λ η₂' n₂ (fun _ ↦ 1)
  have hD₁_ne : D₁ ≠ 0 := hD₁_pos.ne'; have hD₂_ne : D₂ ≠ 0 := hD₂_pos.ne'
  have hsplit : N₁ / D₁ - N₂ / D₂ = ((N₁ - N₂) + (N₂ / D₂) * (D₂ - D₁)) / D₁ := by
    field_simp; ring
  have hN₂_div : |N₂ / D₂| ≤ M' := by
    rw [abs_div, abs_of_pos hD₂_pos, div_le_iff₀ hD₂_pos]; exact hN₂_bdd
  rw [hsplit, abs_div, abs_of_pos hD₁_pos]
  calc |N₁ - N₂ + N₂ / D₂ * (D₂ - D₁)| / D₁
    _ ≤ (|N₁ - N₂| + |N₂ / D₂| * |D₂ - D₁|) / D_min :=
      (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add_right (by rw [abs_mul]) _)) hD₁_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hDmin_pos hD₁_ge)
    _ ≤ (B_K * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) +
        M' * (B_K * ((3 / 2 : ℝ)⁻¹) ^ (N + 1))) / D_min :=
      div_le_div_of_nonneg_right (add_le_add hN_g (mul_le_mul hN₂_div
        (by simpa [abs_sub_comm] using hN_1) (abs_nonneg _) (by positivity))) hDmin_pos.le
    _ = C * ((3 / 2 : ℝ)⁻¹) ^ (N + 1) := by dsimp [C]; ring

end DecouplingComparison

end Papers.arxiv_2304_03102
