module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2307_03732.ArrivalObservables

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# One-Step Markov Conditional Expectations and Degree/Pair-Edge Transition Identities

Formalizes the one-step Markov conditional expectation with respect to `paFiltration`, the
subset-degree conditional expectation identity `condExp_subsetGraphDeg_succ`, its arrival-indexed
counterpart `condExp_indicator_sum_vertexDegree_succ`, and the birth and post-birth pair-edge
set-integral transition identities from `arXiv:2307.03732v1`.

## Main declarations

- `Papers.«arxiv-2307.03732».condExp_paFiltration_step_succ`,
  `Papers.«arxiv-2307.03732».subsetGraphDeg`,
  `Papers.«arxiv-2307.03732».condExp_subsetGraphDeg_succ`,
  `Papers.«arxiv-2307.03732».condExp_indicator_sum_vertexDegree_succ`,
  `Papers.«arxiv-2307.03732».setIntegral_pairEdgeCount_birth`,
  `Papers.«arxiv-2307.03732».setIntegral_pairEdgeCount_sub_succ`.

## Source correspondence

Corresponds to `{triangles,edgesghat}.tex` (`arXiv:2307.03732v1`):
`\label{thm:deglowerbound}` subset-degree martingale step, `\label{eq:tj}`, and `\label{eq:t}`
pair-edge transition identities.
-/

@[expose] public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Sym2 Topology

private def paUnprefixLocal (n : ℕ) (y : Fin (n + 1) → StepSample) : PASample :=
  fun k ↦ if hk : k < n + 1 then y ⟨k, hk⟩ else fun _ ↦ 0

/-- One-step Markov conditional expectation on `PASample`: for any bounded function
`g : PASample → StepSample → ℝ` that is `(paFiltration s).prod inferInstance`-measurable,
`paMeasure[fun ω ↦ g ω (ω (s + 1)) | paFiltration s] =ᵐ[paMeasure]
  fun ω ↦ ∫ x, g ω x ∂stepMeasure`. -/
theorem condExp_paFiltration_step_succ (s : ℕ) {g : PASample → StepSample → ℝ}
    (hg_meas : @Measurable (PASample × StepSample) ℝ
      ((paFiltration s).prod inferInstance) _ (Function.uncurry g))
    (C : ℝ) (hg_bdd : ∀ ω x, ‖g ω x‖ ≤ C) :
    paMeasure[fun ω ↦ g ω (ω (s + 1)) | paFiltration s] =ᵐ[paMeasure]
      fun ω ↦ ∫ x, g ω x ∂stepMeasure := by
  classical
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hg_bdd (fun _ _ ↦ 0) fun _ ↦ 0)
  have hprod_comap : (paFiltration s).prod (inferInstance : MeasurableSpace StepSample) =
      MeasurableSpace.comap (Prod.map (paPrefix s) id) inferInstance := by
    rw [paFiltration_apply]
    simp_rw [Prod.instMeasurableSpace, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp]
    rfl
  let u : ((Fin (s + 1) → StepSample) × StepSample) → PASample × StepSample :=
    Prod.map (paUnprefixLocal s) id
  let p : PASample × StepSample → (Fin (s + 1) → StepSample) × StepSample :=
    Prod.map (paPrefix s) id
  have hpu : ∀ w, p (u w) = w := fun ⟨y, x⟩ ↦
    Prod.ext (funext fun i ↦ by
      dsimp only [p, u, Prod.map_apply, id_eq]
      rw [paPrefix_apply]
      simp [paUnprefixLocal, i.2]) rfl
  have hu_meas : @Measurable ((Fin (s + 1) → StepSample) × StepSample) (PASample × StepSample)
      _ ((paFiltration s).prod inferInstance) u := by
    rw [hprod_comap]; rintro _ ⟨T, hT, rfl⟩
    change MeasurableSet ((fun w ↦ p (u w)) ⁻¹' T); simp_rw [hpu]; exact hT
  let h : (Fin (s + 1) → StepSample) → StepSample → ℝ := fun y x ↦ g (paUnprefixLocal s y) x
  have hh_meas : Measurable (Function.uncurry h) := hg_meas.comp hu_meas
  have hg_factor : ∀ ω x, g ω x = h (paPrefix s ω) x := fun ω x ↦ by
    have hsing := hg_meas (measurableSet_singleton (g ω x))
    rw [hprod_comap] at hsing; obtain ⟨T, _, hT_eq⟩ := hsing
    have hz₁ : (ω, x) ∈ Function.uncurry g ⁻¹' {g ω x} := rfl
    rw [← hT_eq] at hz₁
    have hz₂ : u (p (ω, x)) ∈ p ⁻¹' T := by change p (u (p (ω, x))) ∈ T; rw [hpu]; exact hz₁
    rw [hT_eq] at hz₂; exact hz₂.symm
  let μY : Measure (Fin (s + 1) → StepSample) := paMeasure.map (paPrefix s)
  have : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff (measurable_paPrefix s).aemeasurable).mpr inferInstance
  let φ : PASample → (Fin (s + 1) → StepSample) × StepSample := fun ω ↦ (paPrefix s ω, ω (s + 1))
  have hφ_meas : Measurable φ := (measurable_paPrefix s).prodMk (measurable_pi_apply (s + 1))
  have hmap_φ : paMeasure.map φ = μY.prod stepMeasure := by
    have hind := (indepFun_iff_map_prod_eq_prod_map_map' (measurable_paPrefix s).aemeasurable
      (measurable_pi_apply (s + 1)).aemeasurable inferInstance inferInstance).mp
      (indepFun_step_succ_paPrefix s).symm
    simpa only [φ, μY, (hasLaw_paMeasure_step (s + 1)).map_eq] using hind
  let lhs : PASample → ℝ := fun ω ↦ g ω (ω (s + 1))
  let bar : (Fin (s + 1) → StepSample) → ℝ := fun y ↦ ∫ x, h y x ∂stepMeasure
  let rhs : PASample → ℝ := fun ω ↦ ∫ x, g ω x ∂stepMeasure
  have hlhs_eq : lhs = fun ω ↦ Function.uncurry h (φ ω) := funext fun ω ↦ hg_factor ω (ω (s + 1))
  have hrhs_eq : rhs = fun ω ↦ bar (paPrefix s ω) := funext fun ω ↦ by simp_rw [rhs, bar, hg_factor]
  have hlhs_int : Integrable lhs paMeasure := Integrable.of_bound
    (hlhs_eq ▸ (hh_meas.comp hφ_meas).aestronglyMeasurable) C
    (.of_forall fun ω ↦ hg_bdd ω (ω (s + 1)))
  have hbar_sm : StronglyMeasurable bar := hh_meas.stronglyMeasurable.integral_prod_right'
  have hrhs_meas_filt : Measurable[paFiltration s] rhs := by
    rw [hrhs_eq, paFiltration_apply]; exact fun T hT ↦ ⟨bar ⁻¹' T, hbar_sm.measurable hT, rfl⟩
  have hrhs_sm_filt : StronglyMeasurable[paFiltration s] rhs := hrhs_meas_filt.stronglyMeasurable
  have hrhs_bdd : ∀ ω, ‖rhs ω‖ ≤ C := fun ω ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const C)
        (.of_forall fun x ↦ hg_bdd ω x)).trans_eq (by simp)
  have hrhs_int : Integrable rhs paMeasure := Integrable.of_bound
    (hrhs_sm_filt.mono (paFiltration.le s)).aestronglyMeasurable C (.of_forall hrhs_bdd)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (paFiltration.le s) hlhs_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun S hS _ ↦ ?_) hrhs_sm_filt.aestronglyMeasurable).symm
  rw [paFiltration_apply] at hS; obtain ⟨B, hB, rfl⟩ := hS
  have hmS : MeasurableSet (paPrefix s ⁻¹' B) := (measurable_paPrefix s) hB
  rw [← integral_indicator hmS, ← integral_indicator hmS]
  have h1 : (paPrefix s ⁻¹' B).indicator rhs = fun ω ↦ B.indicator bar (paPrefix s ω) :=
    funext fun ω ↦ by simp [Set.indicator, hrhs_eq]
  let H : ((Fin (s + 1) → StepSample) × StepSample) → ℝ :=
    (B ×ˢ univ).indicator (Function.uncurry h)
  have h2 : (paPrefix s ⁻¹' B).indicator lhs = fun ω ↦ H (φ ω) :=
    funext fun ω ↦ by simp [Set.indicator, H, hlhs_eq, φ]
  have hH_sm : StronglyMeasurable H := hh_meas.stronglyMeasurable.indicator (hB.prod .univ)
  have hH_int : Integrable H (μY.prod stepMeasure) := Integrable.of_bound hH_sm.aestronglyMeasurable
    C (.of_forall fun ⟨y, x⟩ ↦ by
      dsimp [H, Set.indicator]; split_ifs; exacts [hg_bdd _ x, by simp [hC0]])
  rw [h1, ← integral_map (measurable_paPrefix s).aemeasurable
    (hbar_sm.indicator hB).aestronglyMeasurable, h2,
    ← integral_map hφ_meas.aemeasurable (hmap_φ ▸ hH_sm.aestronglyMeasurable), hmap_φ,
    integral_prod H hH_int]
  refine congrArg (fun k : (Fin (s + 1) → StepSample) → ℝ ↦ ∫ y, k y ∂μY) (funext fun y ↦ ?_)
  by_cases hy : y ∈ B <;> simp [H, bar, hy]

private noncomputable def stepBox (S₀ S₁ S₂ : Set ℝ) : StepSample → ℝ :=
  (univ.pi ![S₀, S₁, S₂]).indicator 1

private lemma stepBox_apply (S₀ S₁ S₂ : Set ℝ) (x : StepSample)
    [Decidable (x 0 ∈ S₀)] [Decidable (x 1 ∈ S₁)] [Decidable (x 2 ∈ S₂)] :
    stepBox S₀ S₁ S₂ x = if x 0 ∈ S₀ ∧ x 1 ∈ S₁ ∧ x 2 ∈ S₂ then 1 else 0 := by
  have hiff : x ∈ univ.pi ![S₀, S₁, S₂] ↔ x 0 ∈ S₀ ∧ x 1 ∈ S₁ ∧ x 2 ∈ S₂ := by
    rw [mem_univ_pi]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun h i ↦ by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩
  by_cases hc : x 0 ∈ S₀ ∧ x 1 ∈ S₁ ∧ x 2 ∈ S₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, stepBox, Set.indicator_of_mem (hiff.mpr hc),
      Pi.one_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, stepBox, Set.indicator_of_notMem (mt hiff.mp hc)]

private lemma stepBox_bounds (S₀ S₁ S₂ : Set ℝ) (x : StepSample) :
    0 ≤ stepBox S₀ S₁ S₂ x ∧ stepBox S₀ S₁ S₂ x ≤ 1 := by
  classical rw [stepBox_apply]; split_ifs <;> norm_num

private lemma measurable_stepBox {S₀ S₁ S₂ : Set ℝ} (h₀ : MeasurableSet S₀)
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) : Measurable (stepBox S₀ S₁ S₂) :=
  measurable_const.indicator (MeasurableSet.univ_pi fun | 0 => h₀ | 1 => h₁ | 2 => h₂)

private lemma integrable_stepBox {S₀ S₁ S₂ : Set ℝ} (h₀ : MeasurableSet S₀)
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) : Integrable (stepBox S₀ S₁ S₂) stepMeasure :=
  (integrable_const (1 : ℝ)).indicator (MeasurableSet.univ_pi fun | 0 => h₀ | 1 => h₁ | 2 => h₂)

private lemma integral_stepBox {S₀ S₁ S₂ : Set ℝ} (h₀ : MeasurableSet S₀)
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) :
    ∫ x, stepBox S₀ S₁ S₂ x ∂stepMeasure =
      unitUniform.real S₀ * unitUniform.real S₁ * unitUniform.real S₂ := by
  have hm : MeasurableSet (univ.pi ![S₀, S₁, S₂]) :=
    MeasurableSet.univ_pi fun | 0 => h₀ | 1 => h₁ | 2 => h₂
  rw [stepBox, integral_indicator_one hm, stepMeasure_def, measureReal_def, Measure.pi_pi,
    Fin.prod_univ_three]
  simp [measureReal_def, ENNReal.toReal_mul, mul_assoc]

private lemma condExp_and_integrable_of_finite_state {α : Type*} {s : ℕ} {F : PASample → α}
    (hfin : (range F).Finite) (hF : ∀ a, MeasurableSet[paFiltration s] (F ⁻¹' {a}))
    {k : α → StepSample → ℝ} (hk : ∀ a, Measurable (k a)) (C : ℝ) (hbdd : ∀ a x, ‖k a x‖ ≤ C) :
    Integrable (fun ω ↦ k (F ω) (ω (s + 1))) paMeasure ∧
      paMeasure[fun ω ↦ k (F ω) (ω (s + 1)) | paFiltration s] =ᵐ[paMeasure]
        fun ω ↦ ∫ x, k (F ω) x ∂stepMeasure := by
  classical
  have hg_meas : @Measurable (PASample × StepSample) ℝ ((paFiltration s).prod inferInstance) _
      (Function.uncurry fun ω x ↦ k (F ω) x) := fun T hT ↦ by
    rw [show (Function.uncurry fun ω x ↦ k (F ω) x) ⁻¹' T =
        ⋃ a ∈ hfin.toFinset, (F ⁻¹' {a}) ×ˢ (k a ⁻¹' T) by
      ext ⟨ω, x⟩; simp only [Function.uncurry, mem_preimage, mem_iUnion, Finite.mem_toFinset,
        mem_range, mem_prod, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨F ω, ⟨ω, rfl⟩, rfl, h⟩, fun ⟨a, _, ha, hx⟩ ↦ ha ▸ hx⟩]
    exact hfin.toFinset.measurableSet_biUnion fun a _ ↦ (hF a).prod (hk a hT)
  have hm_step : Measurable fun ω : PASample ↦ k (F ω) (ω (s + 1)) := fun T hT ↦ by
    rw [show (fun ω : PASample ↦ k (F ω) (ω (s + 1))) ⁻¹' T =
        ⋃ a ∈ hfin.toFinset, (F ⁻¹' {a}) ∩ ((fun ω : PASample ↦ ω (s + 1)) ⁻¹' (k a ⁻¹' T)) by
      ext ω; simp only [mem_preimage, mem_iUnion, Finite.mem_toFinset, mem_range, mem_inter_iff,
        mem_singleton_iff]
      exact ⟨fun h ↦ ⟨F ω, ⟨ω, rfl⟩, rfl, h⟩, fun ⟨a, _, ha, hx⟩ ↦ ha ▸ hx⟩]
    exact hfin.toFinset.measurableSet_biUnion fun a _ ↦
      ((paFiltration.le s) _ (hF a)).inter ((measurable_pi_apply (s + 1)) (hk a hT))
  exact ⟨Integrable.of_bound hm_step.aestronglyMeasurable C (.of_forall fun ω ↦ hbdd _ _),
    condExp_paFiltration_step_succ s hg_meas C fun ω x ↦ hbdd (F ω) x⟩

private lemma setIntegral_of_finite_state {α : Type*} {s : ℕ} {F : PASample → α}
    (hfin : (range F).Finite) (hF : ∀ a, MeasurableSet[paFiltration s] (F ⁻¹' {a}))
    {k : α → StepSample → ℝ} (hk : ∀ a, Measurable (k a)) (C : ℝ) (hbdd : ∀ a x, ‖k a x‖ ≤ C)
    {E : Set PASample} (hE : MeasurableSet[paFiltration s] E) {f_obs r_obs : PASample → ℝ}
    (hf_on : ∀ ω ∈ E, f_obs ω = k (F ω) (ω (s + 1)))
    (hr_on : ∀ ω ∈ E, ∫ x, k (F ω) x ∂stepMeasure = r_obs ω) :
    ∫ ω in E, f_obs ω ∂paMeasure = ∫ ω in E, r_obs ω ∂paMeasure := by
  obtain ⟨hint, hce⟩ := condExp_and_integrable_of_finite_state hfin hF hk C hbdd
  have hE_top : MeasurableSet E := (paFiltration.le s) E hE
  rw [setIntegral_congr_fun hE_top hf_on, ← setIntegral_condExp (paFiltration.le s) hint hE]
  refine setIntegral_congr_ae hE_top ?_
  filter_upwards [hce] with ω hω hωE; exact hω.trans (hr_on ω hωE)

/-- Sum of multigraph degrees `∑ v ∈ B, G.degree v` over a vertex subset `B`. -/
noncomputable def subsetGraphDeg (G : Graph ℕ ℕ) (B : Finset ℕ) : ℕ := ∑ v ∈ B, G.degree v
lemma subsetGraphDeg_def (G : Graph ℕ ℕ) (B : Finset ℕ) :
    subsetGraphDeg G B = ∑ v ∈ B, G.degree v := rfl

/-- One-step conditional expectation of `subsetGraphDeg (paGraph f (s + 1) ω) B` wrt
`paFiltration s` for `IsEdgeStepFun f`, `1 ≤ s`, and `B ⊆ Finset.Icc 1 s`. -/
theorem condExp_subsetGraphDeg_succ {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℕ} (hs : 1 ≤ s)
    {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 s) :
    paMeasure[fun ω ↦ (subsetGraphDeg (paGraph f (s + 1) ω) B : ℝ) | paFiltration s]
      =ᵐ[paMeasure]
    fun ω ↦ (1 + 1 / (s : ℝ) - f (((s + 1 : ℕ) : ℝ)) / (2 * (s : ℝ))) *
      (subsetGraphDeg (paGraph f s ω) B : ℝ) := by
  classical
  let p := f (((s + 1 : ℕ) : ℝ))
  have hp : p ∈ Icc (0 : ℝ) 1 := hf _ (by positivity)
  let r₁ (G : Graph ℕ ℕ) (v : ℕ) := stepBox univ {r | sampleByDegree G s r = v} univ
  let r₂ (G : Graph ℕ ℕ) (v : ℕ) := stepBox (Iic p)ᶜ univ {r | sampleByDegree G s r = v}
  let cap (G : Graph ℕ ℕ) : ℕ := min (2 * s) (subsetGraphDeg G B)
  let k (G : Graph ℕ ℕ) (x : StepSample) : ℝ :=
    (cap G : ℝ) + ∑ v ∈ B, r₁ G v x + ∑ v ∈ B, r₂ G v x
  have hm_sel (G : Graph ℕ ℕ) (v : ℕ) : MeasurableSet {r : ℝ | sampleByDegree G s r = v} :=
    (measurable_sampleByDegree G s) (measurableSet_singleton v)
  have hk_meas : ∀ G, Measurable (k G) := fun G ↦
    (measurable_const.add (Finset.measurable_sum B fun v _ ↦
      measurable_stepBox .univ (hm_sel G v) .univ)).add
      (Finset.measurable_sum B fun v _ ↦
        measurable_stepBox measurableSet_Iic.compl .univ (hm_sel G v))
  have hbdd : ∀ G x, ‖k G x‖ ≤ 2 * (s : ℝ) + 2 * (B.card : ℝ) := fun G x ↦ by
    have h0 : 0 ≤ k G x := add_nonneg (add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun v _ ↦ (stepBox_bounds _ _ _ x).1))
      (Finset.sum_nonneg fun v _ ↦ (stepBox_bounds _ _ _ x).1)
    rw [Real.norm_of_nonneg h0]
    have hcap : (cap G : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast Nat.min_le_left _ _
    have hs1 : ∑ v ∈ B, r₁ G v x ≤ B.card :=
      (Finset.sum_le_sum fun v _ ↦ (stepBox_bounds _ _ _ x).2).trans_eq (by simp)
    have hs2 : ∑ v ∈ B, r₂ G v x ≤ B.card :=
      (Finset.sum_le_sum fun v _ ↦ (stepBox_bounds _ _ _ x).2).trans_eq (by simp)
    linarith [show k G x = _ from rfl]
  have hcap_pa : ∀ ω, cap (paGraph f s ω) = subsetGraphDeg (paGraph f s ω) B := fun ω ↦
    Nat.min_eq_right <| (Finset.sum_le_sum_of_subset hB).trans <| by
      have := sum_degree_Icc_paGraph f s ω; rw [max_eq_right hs] at this; exact this.le
  have hstep_eq : ∀ ω : PASample,
      (subsetGraphDeg (paGraph f (s + 1) ω) B : ℝ) = k (paGraph f s ω) (ω (s + 1)) := fun ω ↦ by
    set G := paGraph f s ω
    have he : s + 1 ∉ E(G) := by rw [edgeSet_paGraph, max_eq_right hs]; simp
    have hs1_notB : s + 1 ∉ B := fun hm ↦ by have := Finset.mem_Icc.mp (hB hm); omega
    have hadd : ∀ a b : ℕ, subsetGraphDeg (addLink G (s + 1) a b) B =
        subsetGraphDeg G B + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := fun a b ↦ by
      rw [subsetGraphDeg_def, subsetGraphDeg_def,
        Finset.sum_congr rfl fun v _ ↦
          degree_addLink (finite_edgeSet_paGraph f s ω : E(G).Finite) he a b v,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hsum₁ : ∑ v ∈ B, r₁ G v (ω (s + 1)) =
        if sampleByDegree G s (attachW (s + 1) ω) ∈ B then 1 else 0 := by
      have hpt : ∀ v, r₁ G v (ω (s + 1)) =
          if sampleByDegree G s (attachW (s + 1) ω) = v then 1 else 0 := fun v ↦ by
        dsimp only [r₁]; rw [stepBox_apply, ← attachW_def (s + 1) ω]; simp
      simp_rw [hpt, Finset.sum_ite_eq]
    have hsum₂ : ∑ v ∈ B, r₂ G v (ω (s + 1)) =
        if ¬ coinU (s + 1) ω ≤ p ∧ sampleByDegree G s (labelV (s + 1) ω) ∈ B then 1 else 0 := by
      have hpt : ∀ v, r₂ G v (ω (s + 1)) = if ¬ coinU (s + 1) ω ≤ p then
          (if sampleByDegree G s (labelV (s + 1) ω) = v then 1 else 0) else 0 := fun v ↦ by
        dsimp only [r₂]; rw [stepBox_apply, ← coinU_def (s + 1) ω, ← labelV_def (s + 1) ω]
        by_cases hc : coinU (s + 1) ω ≤ p <;> simp [hc, lt_of_not_ge]
      simp_rw [hpt]; by_cases hc : coinU (s + 1) ω ≤ p <;> simp [hc, Finset.sum_ite_eq]
    have hcap_G : cap G = subsetGraphDeg G B := hcap_pa ω
    rw [paGraph_succ f hs ω]; dsimp only [k]; rw [hcap_G, hsum₁, hsum₂]
    change (↑(subsetGraphDeg (if coinU (s + 1) ω ≤ p then
        addLink G (s + 1) (sampleByDegree G s (attachW (s + 1) ω)) (s + 1)
      else addLink G (s + 1) (sampleByDegree G s (attachW (s + 1) ω))
        (sampleByDegree G s (labelV (s + 1) ω))) B) : ℝ) = _
    by_cases hc : coinU (s + 1) ω ≤ p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hadd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hs1_notB]; push_cast
      have hnot : ¬ (¬ coinU (s + 1) ω ≤ p ∧ sampleByDegree G s (labelV (s + 1) ω) ∈ B) :=
        fun h ↦ h.1 hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, hadd]; push_cast
      by_cases ha : sampleByDegree G s (attachW (s + 1) ω) ∈ B <;>
        by_cases hb : sampleByDegree G s (labelV (s + 1) ω) ∈ B <;> simp [hc, ha, hb]
  have hint_eq : ∀ ω : PASample, ∫ x, k (paGraph f s ω) x ∂stepMeasure =
      (1 + 1 / (s : ℝ) - p / (2 * (s : ℝ))) * (subsetGraphDeg (paGraph f s ω) B : ℝ) := fun ω ↦ by
    set G := paGraph f s ω
    have hcap_G : cap G = subsetGraphDeg G B := hcap_pa ω
    have hcum : cumDegree G (s + 1) = 2 * s := by
      simpa [max_eq_right hs] using cumDegree_paGraph f s ω
    have hD : 0 < cumDegree G (s + 1) := by omega
    have hi₁ : ∀ v ∈ B, Integrable (r₁ G v) stepMeasure := fun v _ ↦
      integrable_stepBox .univ (hm_sel G v) .univ
    have hi₂ : ∀ v ∈ B, Integrable (r₂ G v) stepMeasure := fun v _ ↦
      integrable_stepBox measurableSet_Iic.compl .univ (hm_sel G v)
    have hi₀₁ : Integrable (fun x ↦ (subsetGraphDeg G B : ℝ) + ∑ v ∈ B, r₁ G v x) stepMeasure :=
      (integrable_const _).add (integrable_finsetSum B hi₁)
    dsimp only [k]
    rw [hcap_G, integral_add hi₀₁ (integrable_finsetSum B hi₂),
      integral_add (integrable_const _) (integrable_finsetSum B hi₁),
      integral_const, probReal_univ, one_smul, integral_finsetSum B hi₁, integral_finsetSum B hi₂]
    have hv₁ : ∑ v ∈ B, ∫ x, r₁ G v x ∂stepMeasure =
        (subsetGraphDeg G B : ℝ) / (2 * (s : ℝ)) := by
      have hterm : ∀ v ∈ B, ∫ x, r₁ G v x ∂stepMeasure = (G.degree v : ℝ) / (2 * (s : ℝ)) :=
        fun v hv ↦ by
          rw [integral_stepBox .univ (hm_sel G v) .univ, probReal_univ,
            unitUniform_real_sampleByDegree_eq hD (hB hv), hcum]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, subsetGraphDeg_def, Nat.cast_sum]
    have hv₂ : ∑ v ∈ B, ∫ x, r₂ G v x ∂stepMeasure =
        (1 - p) * ((subsetGraphDeg G B : ℝ) / (2 * (s : ℝ))) := by
      have hterm : ∀ v ∈ B, ∫ x, r₂ G v x ∂stepMeasure =
          (1 - p) * ((G.degree v : ℝ) / (2 * (s : ℝ))) := fun v hv ↦ by
        rw [integral_stepBox measurableSet_Iic.compl .univ (hm_sel G v),
          probReal_compl_eq_one_sub measurableSet_Iic, unitUniform_real_Iic hp, probReal_univ,
          unitUniform_real_sampleByDegree_eq hD (hB hv), hcum]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_div, subsetGraphDeg_def,
        Nat.cast_sum]
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hv₁, hv₂]; field_simp; ring
  simpa only [funext hstep_eq, funext hint_eq] using
    (condExp_and_integrable_of_finite_state (finite_range_paGraph f s)
      (fun G ↦ measurable_paGraph_paFiltration f s trivial) hk_meas _ hbdd).2

/-- One-step conditional expectation for arrival-index degree sums `∑ i ∈ I, vertexDegree f s i`
on any `paFiltration s`-measurable event `E ⊆ {ω | ∀ i ∈ I, 1 ≤ i ∧ i ≤ vertexCount f s ω}`. -/
theorem condExp_indicator_sum_vertexDegree_succ {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℕ}
    (hs : 1 ≤ s) (I : Finset ℕ) {E : Set PASample} (hE_meas : MeasurableSet[paFiltration s] E)
    (hE_sub : E ⊆ {ω : PASample | ∀ i ∈ I, 1 ≤ i ∧ i ≤ vertexCount f s ω}) :
    paMeasure[E.indicator (fun ω ↦ (∑ i ∈ I, vertexDegree f (s + 1) i ω : ℝ)) | paFiltration s]
      =ᵐ[paMeasure]
    E.indicator fun ω ↦ (1 + 1 / (s : ℝ) - f (((s + 1 : ℕ) : ℝ)) / (2 * (s : ℝ))) *
      (∑ i ∈ I, vertexDegree f s i ω : ℝ) := by
  classical
  let arrSet (ω : PASample) : Finset ℕ :=
    I.biUnion fun i ↦ (Finset.Icc 1 s).filter fun r ↦ arrivalTimeNat f i ω = r
  let EV (B : Finset ℕ) : Set PASample := E ∩ {ω | arrSet ω = B}
  have hm_arrSet : ∀ B : Finset ℕ, MeasurableSet[paFiltration s] {ω | arrSet ω = B} := fun B ↦ by
    by_cases hBsub : B ⊆ Finset.Icc 1 s
    · rw [show {ω : PASample | arrSet ω = B} =
          (⋂ i ∈ I, ⋂ r ∈ Finset.Icc 1 s,
            if r ∈ B then univ else {ω | arrivalTimeNat f i ω = r}ᶜ) ∩
            (⋂ r ∈ B, ⋃ i ∈ I, {ω | arrivalTimeNat f i ω = r}) by
        ext ω; simp only [arrSet, Finset.ext_iff, Finset.mem_biUnion, Finset.mem_filter,
          mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
        refine ⟨fun h ↦ ⟨fun i hi r hr ↦ ?_, fun r hr ↦ ?_⟩, fun ⟨h₁, h₂⟩ r ↦ ⟨?_, ?_⟩⟩
        · by_cases hrB : r ∈ B
          · simp [hrB]
          · simp only [hrB, ↓reduceIte, mem_compl_iff, mem_ofPred_eq]
            exact fun heq ↦ hrB ((h r).mp ⟨i, hi, hr, heq⟩)
        · obtain ⟨i, hi, _, heq⟩ := (h r).mpr hr; exact ⟨i, hi, heq⟩
        · rintro ⟨i, hi, hr, heq⟩
          have hm := h₁ i hi r hr
          by_cases hrB : r ∈ B; exacts [hrB, (by simp [hrB, heq] at hm : False).elim]
        · intro hrB; obtain ⟨i, hi, heq⟩ := h₂ r hrB; exact ⟨i, hi, hBsub hrB, heq⟩]
      refine (Finset.measurableSet_biInter I fun i _ ↦
        Finset.measurableSet_biInter (Finset.Icc 1 s) fun r hr ↦ ?_).inter
        (Finset.measurableSet_biInter B fun r hr ↦ Finset.measurableSet_biUnion I fun i _ ↦
          paFiltration.mono (Finset.mem_Icc.mp (hBsub hr)).2 _
            (measurableSet_arrivalTimeNat_eq f i (Finset.mem_Icc.mp (hBsub hr)).1))
      split_ifs
      · exact @MeasurableSet.univ _ (paFiltration s)
      · exact (paFiltration.mono (Finset.mem_Icc.mp hr).2 _
          (measurableSet_arrivalTimeNat_eq f i (Finset.mem_Icc.mp hr).1)).compl
    · rw [show {ω : PASample | arrSet ω = B} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hBsub (h ▸ fun r hr ↦ by
          obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hm).1)]
      exact @MeasurableSet.empty _ (paFiltration s)
  have hm_EV : ∀ B, MeasurableSet[paFiltration s] (EV B) := fun B ↦ hE_meas.inter (hm_arrSet B)
  have harr_on_E : ∀ ω ∈ E, arrSet ω ∈ (Finset.Icc 1 s).powerset ∧
      ∀ t : ℕ, s ≤ t → ∑ i ∈ I, vertexDegree f t i ω = subsetGraphDeg (paGraph f t ω) (arrSet ω) :=
    fun ω hω ↦ by
      have hI := hE_sub hω
      have himg : arrSet ω = I.image fun i ↦ arrivalTimeNat f i ω := by
        ext r; simp only [arrSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        refine ⟨fun ⟨i, hi, _, heq⟩ ↦ ⟨i, hi, heq⟩, fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, ?_, heq⟩⟩
        rw [← heq]
        exact Finset.mem_Icc.mpr ((arrivalTimeNat_le_iff f (hI i hi).1 hs ω).mpr (hI i hi).2)
      refine ⟨Finset.mem_powerset.mpr fun r hr ↦ by
        obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hm).1,
        fun t hst ↦ ?_⟩
      have hinj : Set.InjOn (fun i ↦ arrivalTimeNat f i ω) ↑I :=
        (strictMonoOn_arrivalTimeNat f hs ω).injOn.mono fun i hi ↦
          Finset.mem_coe.mpr (Finset.mem_Icc.mpr (hI i (Finset.mem_coe.mp hi)))
      rw [himg, subsetGraphDeg_def, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [vertexDegree_def, ite_eq_left_iff.mpr fun c ↦
        absurd ⟨(hI i hi).1, (hI i hi).2.trans (vertexCount_mono f hst ω)⟩ c]
  let P := (Finset.Icc 1 s).powerset
  let c := 1 + 1 / (s : ℝ) - f (((s + 1 : ℕ) : ℝ)) / (2 * (s : ℝ))
  let F₁ (B : Finset ℕ) : PASample → ℝ :=
    (EV B).indicator fun ω ↦ (subsetGraphDeg (paGraph f (s + 1) ω) B : ℝ)
  let F₀ (B : Finset ℕ) : PASample → ℝ :=
    (EV B).indicator fun ω ↦ c * (subsetGraphDeg (paGraph f s ω) B : ℝ)
  have hdecomp₁ : E.indicator (fun ω ↦ (∑ i ∈ I, vertexDegree f (s + 1) i ω : ℝ)) =
      ∑ B ∈ P, F₁ B := funext fun ω ↦ by
    rw [Finset.sum_apply]
    by_cases hω : ω ∈ E
    · obtain ⟨hpow, hdeg⟩ := harr_on_E ω hω
      rw [Finset.sum_congr rfl fun B _ ↦ (by by_cases hB : arrSet ω = B <;> simp [F₁, EV, hω, hB] :
        F₁ B ω = if arrSet ω = B then (subsetGraphDeg (paGraph f (s + 1) ω) B : ℝ) else 0),
        Finset.sum_ite_eq P (arrSet ω), ite_eq_left_iff.mpr fun hc ↦ absurd hpow hc]
      simp [Set.indicator, hω, ← hdeg (s + 1) (Nat.le_succ s)]
    · simp [F₁, EV, Set.indicator, hω]
  have hdecomp₀ : E.indicator (fun ω ↦ c * (∑ i ∈ I, vertexDegree f s i ω : ℝ)) =
      ∑ B ∈ P, F₀ B := funext fun ω ↦ by
    rw [Finset.sum_apply]
    by_cases hω : ω ∈ E
    · obtain ⟨hpow, hdeg⟩ := harr_on_E ω hω
      rw [Finset.sum_congr rfl fun B _ ↦ (by by_cases hB : arrSet ω = B <;> simp [F₀, EV, hω, hB] :
        F₀ B ω = if arrSet ω = B then c * (subsetGraphDeg (paGraph f s ω) B : ℝ) else 0),
        Finset.sum_ite_eq P (arrSet ω), ite_eq_left_iff.mpr fun hc ↦ absurd hpow hc]
      simp [Set.indicator, hω, ← hdeg s le_rfl]
    · simp [F₀, EV, Set.indicator, hω]
  have hint_deg : ∀ B : Finset ℕ,
      Integrable (fun ω ↦ (subsetGraphDeg (paGraph f (s + 1) ω) B : ℝ)) paMeasure := fun B ↦ by
    have hm : Measurable fun ω ↦ (subsetGraphDeg (paGraph f (s + 1) ω) B : ℝ) :=
      @Measurable.comp PASample (Graph ℕ ℕ) ℝ _ instMeasurableSpaceGraph _
        (fun G ↦ (subsetGraphDeg G B : ℝ)) (paGraph f (s + 1)) (fun _ _ ↦ trivial)
        (measurable_paGraph f (s + 1))
    refine Integrable.of_bound hm.aestronglyMeasurable (B.card * (2 * (s + 1 : ℕ) : ℝ))
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), subsetGraphDeg_def, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ ↦ (?_ : ((paGraph f (s + 1) ω).degree v : ℝ) ≤
      2 * ((s + 1 : ℕ) : ℝ))).trans_eq (by simp)
    by_cases hv : v ∈ Finset.Icc 1 (max 1 (s + 1))
    · have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv).trans_eq
        (sum_degree_Icc_paGraph f (s + 1) ω)
      rw [max_eq_right (by omega : 1 ≤ s + 1)] at hle; exact_mod_cast hle
    · have hnotV : v ∉ V(paGraph f (s + 1) ω) := fun hmV ↦
        hv (Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f (s + 1) ω hmV))
      rw [(paGraph f (s + 1) ω).degree_eq_zero_of_notMem hnotV, Nat.cast_zero]; positivity
  have hint_F₁ : ∀ B ∈ P, Integrable (F₁ B) paMeasure := fun B _ ↦
    (hint_deg B).indicator ((paFiltration.le s) _ (hm_EV B))
  rw [hdecomp₁, hdecomp₀]
  refine (condExp_finsetSum hint_F₁ (paFiltration s)).trans ?_
  have hall : ∀ᵐ ω ∂paMeasure, ∀ B ∈ P, paMeasure[F₁ B | paFiltration s] ω = F₀ B ω :=
    (ae_ball_iff P.countable_toSet).mpr fun B hB ↦ by
      refine (condExp_indicator (hint_deg B) (hm_EV B)).trans ?_
      filter_upwards [condExp_subsetGraphDeg_succ hf hs (Finset.mem_powerset.mp hB)] with ω hω
      by_cases hEV : ω ∈ EV B <;> simp [F₀, Set.indicator, hEV, hω, c]
  filter_upwards [hall] with ω hω
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl hω

private noncomputable def clampArr (f : ℝ → ℝ) (s i : ℕ) (ω : PASample) : ℕ :=
  if 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s then arrivalTimeNat f i ω else 1

private lemma clampArr_range_and_meas (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (i : ℕ) :
    (range (clampArr f s i)).Finite ∧
      ∀ a, MeasurableSet[paFiltration s] (clampArr f s i ⁻¹' {a}) := by
  refine ⟨(Finset.finite_toSet (Finset.Icc 1 s)).subset fun _ ⟨ω, hω⟩ ↦ ?_, fun a ↦ ?_⟩
  · rw [← hω]; simp only [clampArr]; split_ifs with h
    · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr h)
    · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)
  · by_cases ha : a ∈ Finset.Icc 1 s
    · have ha_mem := Finset.mem_Icc.mp ha
      by_cases ha1 : a = 1
      · subst ha1
        rw [show clampArr f s i ⁻¹' {1} = {ω | arrivalTimeNat f i ω = 1} ∪
            {ω | 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s}ᶜ by
          ext ω; simp only [mem_preimage, mem_singleton_iff, clampArr, mem_union, mem_ofPred_eq,
            mem_compl_iff]
          by_cases h : 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s <;> simp [h]]
        exact (paFiltration.mono hs _ (measurableSet_arrivalTimeNat_eq f i le_rfl)).union
          (measurableSet_arrivalTimeNat_le f i s).compl
      · rw [show clampArr f s i ⁻¹' {a} = {ω | arrivalTimeNat f i ω = a} by
          ext ω; simp only [mem_preimage, mem_singleton_iff, clampArr, mem_ofPred_eq]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · split_ifs at h with hc; exacts [h, absurd h.symm ha1]
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (h ▸ ha_mem) hc]; exact h]
        exact paFiltration.mono ha_mem.2 _ (measurableSet_arrivalTimeNat_eq f i ha_mem.1)
    · rw [show clampArr f s i ⁻¹' {a} = ∅ by
        ext ω; simp only [mem_preimage, mem_singleton_iff, clampArr, mem_empty_iff_false, iff_false]
        intro h; apply ha; rw [← h]; split_ifs with hc
        exacts [Finset.mem_Icc.mpr hc, Finset.mem_Icc.mpr ⟨le_rfl, hs⟩]]
      exact @MeasurableSet.empty _ (paFiltration s)

/-- Birth-step pair-edge expectation identity (`r = tj - 1`, `arXiv:2307.03732v1` Lemma 7.3):
for `IsEdgeStepFun f`, `1 ≤ i < j`, `2 ≤ tj`, and any `paFiltration (tj - 1)`-measurable event `A`,
`∫ ω in {ω | arrivalTimeNat f j ω = tj} ∩ A, (pairEdgeCount f tj i j ω : ℝ) ∂paMeasure =
  ∫ ω in {ω | arrivalTimeNat f j ω = tj} ∩ A,
    (vertexDegree f (tj - 1) i ω : ℝ) / (2 * ((tj - 1 : ℕ) : ℝ)) ∂paMeasure`. -/
theorem setIntegral_pairEdgeCount_birth {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {i j tj : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (htj : 2 ≤ tj) {A : Set PASample}
    (hA : MeasurableSet[paFiltration (tj - 1)] A) :
    ∫ ω in {ω : PASample | arrivalTimeNat f j ω = tj} ∩ A,
        (pairEdgeCount f tj i j ω : ℝ) ∂paMeasure =
      ∫ ω in {ω : PASample | arrivalTimeNat f j ω = tj} ∩ A,
        (vertexDegree f (tj - 1) i ω : ℝ) / (2 * ((tj - 1 : ℕ) : ℝ)) ∂paMeasure := by
  classical
  set s := tj - 1
  have hs : 1 ≤ s := by omega
  have hs_add : s + 1 = tj := Nat.sub_add_cancel (by omega)
  let p := f (tj : ℝ)
  have hp : p ∈ Icc (0 : ℝ) 1 := hf _ (by positivity)
  let E : Set PASample := {ω | vertexCount f s ω = j - 1} ∩ A
  have hE : MeasurableSet[paFiltration s] E :=
    (measurable_vertexCount_paFiltration f s (measurableSet_singleton (j - 1))).inter hA
  let Cset : Set PASample := {ω | coinU tj ω ≤ p}
  have hCset : MeasurableSet Cset := measurable_coinU tj measurableSet_Iic
  have hevent : {ω : PASample | arrivalTimeNat f j ω = tj} ∩ A = E ∩ Cset := by
    ext ω; simp only [E, Cset, p, mem_inter_iff, mem_ofPred_eq,
      arrivalTimeNat_eq_iff_of_two_le f htj ω, show 2 ≤ j by omega, true_and]; tauto
  obtain ⟨hfin_cl, hm_cl⟩ := clampArr_range_and_meas f hs i
  let state (ω : PASample) : Graph ℕ ℕ × ℕ := (paGraph f s ω, clampArr f s i ω)
  have hfin_st : (range state).Finite :=
    ((finite_range_paGraph f s).prod hfin_cl).subset fun _ ⟨ω, hω⟩ ↦
      hω ▸ ⟨mem_range_self ω, mem_range_self ω⟩
  have hm_st : ∀ q : Graph ℕ ℕ × ℕ, MeasurableSet[paFiltration s] (state ⁻¹' {q}) := fun ⟨G, u⟩ ↦ by
    rw [show state ⁻¹' {(G, u)} = (paGraph f s ⁻¹' {G}) ∩ (clampArr f s i ⁻¹' {u}) by
      ext ω; simp [state]]
    exact (measurable_paGraph_paFiltration f s trivial).inter (hm_cl u)
  let k₁ (q : Graph ℕ ℕ × ℕ) := stepBox (Iic p) {r | sampleByDegree q.1 s r = q.2} univ
  let k₂ (q : Graph ℕ ℕ × ℕ) (x : StepSample) : ℝ :=
    ((min (2 * s) (q.1.degree q.2) : ℕ) : ℝ) / (2 * (s : ℝ)) * stepBox (Iic p) univ univ x
  have hk₁_m : ∀ q, Measurable (k₁ q) := fun q ↦ measurable_stepBox measurableSet_Iic
    ((measurable_sampleByDegree q.1 s) (measurableSet_singleton _)) .univ
  have hk₂_m : ∀ q, Measurable (k₂ q) := fun _ ↦
    measurable_const.mul (measurable_stepBox measurableSet_Iic .univ .univ)
  have hb₁ : ∀ q x, ‖k₁ q x‖ ≤ 1 := fun q x ↦ by
    rw [Real.norm_of_nonneg (stepBox_bounds _ _ _ x).1]; exact (stepBox_bounds _ _ _ x).2
  have hb₂ : ∀ q x, ‖k₂ q x‖ ≤ 1 := fun q x ↦ by
    obtain ⟨h0, h1⟩ := stepBox_bounds (Iic p) univ univ x
    have hq0 : 0 ≤ ((min (2 * s) (q.1.degree q.2) : ℕ) : ℝ) / (2 * (s : ℝ)) := by positivity
    have hq1 : ((min (2 * s) (q.1.degree q.2) : ℕ) : ℝ) / (2 * (s : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.min_le_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg hq0 h0)]; nlinarith
  let mid (ω : PASample) : ℝ := p * ((vertexDegree f s i ω : ℝ) / (2 * (s : ℝ)))
  rw [hevent, ← setIntegral_indicator hCset, ← setIntegral_indicator hCset]
  refine (setIntegral_of_finite_state hfin_st hm_st hk₁_m 1 hb₁ hE (r_obs := mid)
    (fun ω ⟨hv, _⟩ ↦ ?_) (fun ω ⟨hv, _⟩ ↦ ?_)).trans
    (setIntegral_of_finite_state hfin_st hm_st hk₂_m 1 hb₂ hE (r_obs := mid)
      (fun ω ⟨hv, _⟩ ↦ ?_) (fun ω ⟨hv, _⟩ ↦ ?_)).symm
  · rw [mem_ofPred_eq] at hv
    have hi_le : i ≤ vertexCount f s ω := by omega
    have hτi := (arrivalTimeNat_le_iff f hi hs ω).mpr hi_le
    have hcl : clampArr f s i ω = arrivalTimeNat f i ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτi hc
    dsimp only [k₁, state]; rw [hs_add, hcl, stepBox_apply, ← coinU_def tj ω, ← attachW_def tj ω]
    by_cases hc : coinU tj ω ≤ p
    · have harr_j : arrivalTimeNat f j ω = tj :=
        (arrivalTimeNat_eq_iff_of_two_le f htj ω).mpr ⟨by omega, hv, hc⟩
      have hv_tj : vertexCount f tj ω = j := by
        conv_lhs => rw [← hs_add]
        rw [vertexCount_succ f hs ω, hs_add, hv, ite_eq_left_iff.mpr fun h ↦ absurd hc h]; omega
      have htj_notV : tj ∉ V(paGraph f s ω) := fun hm ↦ by
        have := Finset.mem_Icc.mp (Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω hm))
        rw [max_eq_right hs] at this; omega
      have hprev0 : {e ∈ E(paGraph f s ω) |
          (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) tj}.ncard = 0 := by
        rw [show {e ∈ E(paGraph f s ω) | (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) tj} = ∅ by
          ext e; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun ⟨_, hl⟩ ↦ htj_notV hl.right_mem, ncard_empty]
      have hD : 0 < cumDegree (paGraph f s ω) (s + 1) := by
        have := cumDegree_paGraph f s ω; rw [max_eq_right hs] at this; omega
      have hu_le := (sampleByDegree_mem_Icc hD (attachW tj ω)).2
      have hsym : s(arrivalTimeNat f i ω, tj) =
          s(sampleByDegree (paGraph f s ω) s (attachW tj ω), tj) ↔
          sampleByDegree (paGraph f s ω) s (attachW tj ω) = arrivalTimeNat f i ω := by
        rw [Sym2.eq_iff]; omega
      have hcC : ω ∈ Cset := hc
      rw [Set.indicator_of_mem hcC, pairEdgeCount_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, by omega, by omega, hv_tj.symm.le⟩ h, harr_j]
      conv_lhs => rw [← hs_add, ncard_isLink_paGraph_succ f hs]
      rw [hs_add, hprev0, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      by_cases hsel : sampleByDegree (paGraph f s ω) s (attachW tj ω) = arrivalTimeNat f i ω <;>
        simp [hsym, hsel, hc]
    · have hcC : ω ∉ Cset := hc
      rw [Set.indicator_of_notMem hcC]; simp [hc]
  · rw [mem_ofPred_eq] at hv
    have hi_le : i ≤ vertexCount f s ω := by omega
    have hτi := (arrivalTimeNat_le_iff f hi hs ω).mpr hi_le
    have hcl : clampArr f s i ω = arrivalTimeNat f i ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτi hc
    have hcum : cumDegree (paGraph f s ω) (s + 1) = 2 * s := by
      simpa [max_eq_right hs] using cumDegree_paGraph f s ω
    have hD : 0 < cumDegree (paGraph f s ω) (s + 1) := by omega
    have hm_sel : MeasurableSet
        {r : ℝ | sampleByDegree (paGraph f s ω) s r = arrivalTimeNat f i ω} :=
      (measurable_sampleByDegree (paGraph f s ω) s) (measurableSet_singleton _)
    dsimp only [k₁, state, mid]
    rw [hcl, integral_stepBox measurableSet_Iic hm_sel .univ,
      unitUniform_real_Iic hp, probReal_univ, mul_one,
      unitUniform_real_sampleByDegree_eq hD (Finset.mem_Icc.mpr hτi), hcum, vertexDegree_def,
      ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hi, hi_le⟩ hc]; push_cast; ring
  · rw [mem_ofPred_eq] at hv
    have hi_le : i ≤ vertexCount f s ω := by omega
    have hτi := (arrivalTimeNat_le_iff f hi hs ω).mpr hi_le
    have hcl : clampArr f s i ω = arrivalTimeNat f i ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτi hc
    have hdeg_le : (paGraph f s ω).degree (arrivalTimeNat f i ω) ≤ 2 * s := by
      have := vertexDegree_le_two_mul_max f s i ω
      rwa [vertexDegree_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hi, hi_le⟩ hc,
        max_eq_right hs] at this
    dsimp only [k₂, state]
    rw [hs_add, hcl, Nat.min_eq_right hdeg_le, stepBox_apply, ← coinU_def tj ω]
    by_cases hc : coinU tj ω ≤ p
    · have hcC : ω ∈ Cset := hc
      rw [Set.indicator_of_mem hcC, vertexDegree_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hi_le⟩ h]; simp [hc]
    · have hcC : ω ∉ Cset := hc
      rw [Set.indicator_of_notMem hcC]; simp [hc]
  · rw [mem_ofPred_eq] at hv
    have hi_le : i ≤ vertexCount f s ω := by omega
    have hτi := (arrivalTimeNat_le_iff f hi hs ω).mpr hi_le
    have hcl : clampArr f s i ω = arrivalTimeNat f i ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτi hc
    have hdeg_le : (paGraph f s ω).degree (arrivalTimeNat f i ω) ≤ 2 * s := by
      have := vertexDegree_le_two_mul_max f s i ω
      rwa [vertexDegree_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hi, hi_le⟩ hc,
        max_eq_right hs] at this
    dsimp only [k₂, state, mid]
    rw [hcl, Nat.min_eq_right hdeg_le, integral_const_mul,
      integral_stepBox measurableSet_Iic .univ .univ, unitUniform_real_Iic hp, probReal_univ,
      vertexDegree_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hi, hi_le⟩ hc]; ring

/-- Post-birth pair-edge increment expectation identity (`r ≥ tj ≥ 2`, `arXiv:2307.03732v1`
Lemma 7.3): for `IsEdgeStepFun f`, `1 ≤ i < j`, `2 ≤ tj ≤ r`, and any `paFiltration r`-measurable
event `A`,
`∫ ω in {ω | arrivalTimeNat f j ω = tj} ∩ A,
    ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) ∂paMeasure =
  (1 - f (((r + 1 : ℕ) : ℝ))) * ∫ ω in {ω | arrivalTimeNat f j ω = tj} ∩ A,
    (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2) ∂paMeasure`. -/
theorem setIntegral_pairEdgeCount_sub_succ {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {i j tj r : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (htj : 2 ≤ tj) (hr : tj ≤ r) {A : Set PASample}
    (hA : MeasurableSet[paFiltration r] A) :
    ∫ ω in {ω : PASample | arrivalTimeNat f j ω = tj} ∩ A,
        ((pairEdgeCount f (r + 1) i j ω : ℝ) - (pairEdgeCount f r i j ω : ℝ)) ∂paMeasure =
      (1 - f (((r + 1 : ℕ) : ℝ))) * ∫ ω in {ω : PASample | arrivalTimeNat f j ω = tj} ∩ A,
        (vertexDegree f r i ω : ℝ) * (vertexDegree f r j ω : ℝ) / (2 * (r : ℝ) ^ 2) ∂paMeasure := by
  classical
  have hr1 : 1 ≤ r := by omega
  let p := f (((r + 1 : ℕ) : ℝ))
  have hp : p ∈ Icc (0 : ℝ) 1 := hf _ (by positivity)
  let S : Set PASample := {ω | arrivalTimeNat f j ω = tj} ∩ A
  have hS : MeasurableSet[paFiltration r] S :=
    (paFiltration.mono hr _ (measurableSet_arrivalTimeNat_eq f j (by omega))).inter hA
  obtain ⟨hfin_cli, hm_cli⟩ := clampArr_range_and_meas f hr1 i
  obtain ⟨hfin_clj, hm_clj⟩ := clampArr_range_and_meas f hr1 j
  let state (ω : PASample) : Graph ℕ ℕ × ℕ × ℕ :=
    (paGraph f r ω, clampArr f r i ω, clampArr f r j ω)
  have hfin_st : (range state).Finite :=
    ((finite_range_paGraph f r).prod (hfin_cli.prod hfin_clj)).subset fun _ ⟨ω, hω⟩ ↦
      hω ▸ ⟨mem_range_self ω, mem_range_self ω, mem_range_self ω⟩
  have hm_st : ∀ q : Graph ℕ ℕ × ℕ × ℕ, MeasurableSet[paFiltration r] (state ⁻¹' {q}) :=
    fun ⟨G, u, v⟩ ↦ by
      rw [show state ⁻¹' {(G, u, v)} =
          (paGraph f r ⁻¹' {G}) ∩ ((clampArr f r i ⁻¹' {u}) ∩ (clampArr f r j ⁻¹' {v})) by
        ext ω; simp [state]]
      exact (measurable_paGraph_paFiltration f r trivial).inter ((hm_cli u).inter (hm_clj v))
  let rect (G : Graph ℕ ℕ) (a b : ℕ) :=
    stepBox (Iic p)ᶜ {z | sampleByDegree G r z = a} {z | sampleByDegree G r z = b}
  let k (q : Graph ℕ ℕ × ℕ × ℕ) (x : StepSample) : ℝ :=
    rect q.1 q.2.1 q.2.2 x + rect q.1 q.2.2 q.2.1 x
  have hk_m : ∀ q, Measurable (k q) := fun q ↦
    (measurable_stepBox measurableSet_Iic.compl
      ((measurable_sampleByDegree q.1 r) (measurableSet_singleton _))
      ((measurable_sampleByDegree q.1 r) (measurableSet_singleton _))).add
    (measurable_stepBox measurableSet_Iic.compl
      ((measurable_sampleByDegree q.1 r) (measurableSet_singleton _))
      ((measurable_sampleByDegree q.1 r) (measurableSet_singleton _)))
  have hbdd : ∀ q x, ‖k q x‖ ≤ 2 := fun q x ↦ by
    obtain ⟨h0₁, h1₁⟩ := stepBox_bounds (Iic p)ᶜ {z | sampleByDegree q.1 r z = q.2.1}
      {z | sampleByDegree q.1 r z = q.2.2} x
    obtain ⟨h0₂, h1₂⟩ := stepBox_bounds (Iic p)ᶜ {z | sampleByDegree q.1 r z = q.2.2}
      {z | sampleByDegree q.1 r z = q.2.1} x
    rw [Real.norm_of_nonneg (add_nonneg h0₁ h0₂)]; linarith [show k q x = _ from rfl]
  rw [← integral_const_mul]
  refine setIntegral_of_finite_state hfin_st hm_st hk_m 2 hbdd hS
    (fun ω ⟨harr_j, _⟩ ↦ ?_) (fun ω ⟨harr_j, _⟩ ↦ ?_)
  · rw [mem_ofPred_eq] at harr_j
    have hj_le : j ≤ vertexCount f r ω :=
      (arrivalTimeNat_le_iff f (by omega) hr1 ω).mp ⟨by rw [harr_j]; omega, harr_j ▸ hr⟩
    have hi_le : i ≤ vertexCount f r ω := hij.le.trans hj_le
    have hj_le' : j ≤ vertexCount f (r + 1) ω := hj_le.trans (vertexCount_mono f (Nat.le_succ r) ω)
    have hi_le' : i ≤ vertexCount f (r + 1) ω := hij.le.trans hj_le'
    have hτi := (arrivalTimeNat_le_iff f hi hr1 ω).mpr hi_le
    have hτj := (arrivalTimeNat_le_iff f (by omega) hr1 ω).mpr hj_le
    have hcli : clampArr f r i ω = arrivalTimeNat f i ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτi hc
    have hclj : clampArr f r j ω = arrivalTimeNat f j ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτj hc
    have hτlt : arrivalTimeNat f i ω < arrivalTimeNat f j ω :=
      strictMonoOn_arrivalTimeNat f hr1 ω
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hi, hi_le⟩))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩)) hij
    dsimp only [k, rect, state]
    rw [hcli, hclj, stepBox_apply, stepBox_apply,
      ← coinU_def (r + 1) ω, ← attachW_def (r + 1) ω, ← labelV_def (r + 1) ω,
      pairEdgeCount_def, pairEdgeCount_def,
      ite_eq_left_iff.mpr fun c ↦ absurd ⟨hi, hi_le', by omega, hj_le'⟩ c,
      ite_eq_left_iff.mpr fun c ↦ absurd ⟨hi, hi_le, by omega, hj_le⟩ c,
      ncard_isLink_paGraph_succ f hr1, Nat.cast_add, add_sub_cancel_left]
    change (((if coinU (r + 1) ω ≤ p then
          if s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) =
              s(sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω), r + 1) then 1 else 0
        else
          if s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) =
              s(sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω),
                sampleByDegree (paGraph f r ω) r (labelV (r + 1) ω)) then 1 else 0) : ℕ) : ℝ) = _
    have hnot_new : s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) ≠
        s(sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω), r + 1) := by
      rw [ne_eq, Sym2.eq_iff]; omega
    by_cases hc : coinU (r + 1) ω ≤ p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_new]; simp [not_lt_of_ge hc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      simp only [mem_ofPred_eq]
      set u := sampleByDegree (paGraph f r ω) r (attachW (r + 1) ω)
      set v := sampleByDegree (paGraph f r ω) r (labelV (r + 1) ω)
      have hsym : s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) = s(u, v) ↔
          (u = arrivalTimeNat f i ω ∧ v = arrivalTimeNat f j ω) ∨
            (u = arrivalTimeNat f j ω ∧ v = arrivalTimeNat f i ω) := by
        rw [Sym2.eq_iff]; tauto
      have hnc : coinU (r + 1) ω ∈ (Iic p)ᶜ := hc
      by_cases h1 : u = arrivalTimeNat f i ω ∧ v = arrivalTimeNat f j ω
      · have h2 : ¬ (u = arrivalTimeNat f j ω ∧ v = arrivalTimeNat f i ω) := by omega
        have hs' : s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) = s(u, v) := hsym.mpr (Or.inl h1)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnc, h1.1, h1.2⟩ h,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2⟩ h2]; norm_num
      · by_cases h2 : u = arrivalTimeNat f j ω ∧ v = arrivalTimeNat f i ω
        · have hs' : s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) = s(u, v) := hsym.mpr (Or.inr h2)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h,
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2⟩ h1,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnc, h2.1, h2.2⟩ h]; norm_num
        · have hs' : s(arrivalTimeNat f i ω, arrivalTimeNat f j ω) ≠ s(u, v) :=
            fun h ↦ (hsym.mp h).elim h1 h2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs',
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2⟩ h1,
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2⟩ h2]; norm_num
  · rw [mem_ofPred_eq] at harr_j
    have hj_le : j ≤ vertexCount f r ω :=
      (arrivalTimeNat_le_iff f (by omega) hr1 ω).mp ⟨by rw [harr_j]; omega, harr_j ▸ hr⟩
    have hi_le : i ≤ vertexCount f r ω := hij.le.trans hj_le
    have hτi := (arrivalTimeNat_le_iff f hi hr1 ω).mpr hi_le
    have hτj := (arrivalTimeNat_le_iff f (by omega) hr1 ω).mpr hj_le
    have hcli : clampArr f r i ω = arrivalTimeNat f i ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτi hc
    have hclj : clampArr f r j ω = arrivalTimeNat f j ω :=
      ite_eq_left_iff.mpr fun hc ↦ absurd hτj hc
    have hcum : cumDegree (paGraph f r ω) (r + 1) = 2 * r := by
      simpa [max_eq_right hr1] using cumDegree_paGraph f r ω
    have hD : 0 < cumDegree (paGraph f r ω) (r + 1) := by omega
    have hm_sel (a : ℕ) : MeasurableSet {z : ℝ | sampleByDegree (paGraph f r ω) r z = a} :=
      (measurable_sampleByDegree (paGraph f r ω) r) (measurableSet_singleton a)
    dsimp only [k, rect, state]
    rw [hcli, hclj, integral_add
      (integrable_stepBox measurableSet_Iic.compl (hm_sel _) (hm_sel _))
      (integrable_stepBox measurableSet_Iic.compl (hm_sel _) (hm_sel _)),
      integral_stepBox measurableSet_Iic.compl (hm_sel _) (hm_sel _),
      integral_stepBox measurableSet_Iic.compl (hm_sel _) (hm_sel _),
      probReal_compl_eq_one_sub measurableSet_Iic, unitUniform_real_Iic hp,
      unitUniform_real_sampleByDegree_eq hD (Finset.mem_Icc.mpr hτi),
      unitUniform_real_sampleByDegree_eq hD (Finset.mem_Icc.mpr hτj), hcum,
      vertexDegree_def, vertexDegree_def,
      ite_eq_left_iff.mpr fun c ↦ absurd ⟨hi, hi_le⟩ c,
      ite_eq_left_iff.mpr fun c ↦ absurd ⟨by omega, hj_le⟩ c]
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [p]; push_cast; field_simp; ring

end Papers.arxiv_2307_03732
