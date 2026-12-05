module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v3), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.CausalSpace
public import Papers.arxiv_2305_17139.CausalEffect
public import PaperLib.Probability.FunctionalLimit.Donsker

/-!
# Continuous-Time Brownian Causal Space and Absence of Parents

This module formalizes Section 4.3 (Example 4.4 and Remark 4.5) of Park, Buchholz, Schölkopf, and
Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v3`), under standard
Lean axioms:

1. **Pathwise Brownian splicing (`HasMaxIntervened`, `brownianSplice`)**: restarts a standard
   Brownian path `gluedWienerProcess` on `ℝ≥0 × Unit → ℝ` from the latest intervened value
   `ω (s*, ())` whenever `{s ≤ u.1 | (s, ()) ∈ S}` has a greatest element `s*`, and follows the
   unperturbed Wiener path otherwise, with joint measurability from
   `(cylinderEvents S).prod MeasurableSpace.pi`.
2. **Continuous-time Wiener causal space (`brownianCausalSpace`, Example 4.4)**: causal space built
   on `stdWienerInfinitePi` via `buildExogenousCausalSpace`, satisfying `RespectsTime`
   (Definition 4.3), exact forward interventional marginal
   `gaussianReal (ω (s, ())) (t - s)` for `s < t`, and unchanged backward interventional marginal
   `gaussianReal 0 s` for `s < t`.
3. **Absence of causal parents in dense continuous time
   (`brownianCausalSpace_active_and_screened_off`, Remark 4.5)**: for every `t < t₀` in `ℝ≥0`,
   `{(t, ())}` has an active causal effect on `cylinderEvents {(t₀, ())}`, yet every intermediate
   time `t' ∈ (t, t₀)` screens off `{(t, ())}` (`HasNoCausalEffectGiven`), precluding any
   finite-parent structural equation at `t₀`.

## Main declarations

- `Papers.arxiv_2305_17139.HasMaxIntervened`, `Papers.arxiv_2305_17139.hasMaxIntervened_iff`
- `Papers.arxiv_2305_17139.brownianSplice`, `Papers.arxiv_2305_17139.brownianSplice_of_isMax`,
  `Papers.arxiv_2305_17139.brownianSplice_of_not_exists`,
  `Papers.arxiv_2305_17139.brownianSplice_of_mem`,
  `Papers.arxiv_2305_17139.brownianSplice_empty`,
  `Papers.arxiv_2305_17139.measurable_brownianSplice`
- `Papers.arxiv_2305_17139.brownianCausalSpace`,
  `Papers.arxiv_2305_17139.brownianCausalSpace_kernel_eq_map`,
  `Papers.arxiv_2305_17139.brownianCausalSpace_obs_map_eval`
- `Papers.arxiv_2305_17139.brownianCausalSpace_respectsTime`
- `Papers.arxiv_2305_17139.brownianCausalSpace_kernel_lt`,
  `Papers.arxiv_2305_17139.brownianCausalSpace_kernel_gt`
- `Papers.arxiv_2305_17139.brownianCausalSpace_hasNoCausalEffectGiven_of_between`,
  `Papers.arxiv_2305_17139.brownianCausalSpace_active_and_screened_off`

## Source correspondence

- `neurips2023_final.tex`, Example 4.4 (lines 385–389): `HasMaxIntervened`,
  `brownianSplice`, `brownianCausalSpace`, `brownianCausalSpace_obs_map_eval`,
  `brownianCausalSpace_respectsTime`, `brownianCausalSpace_kernel_lt`,
  `brownianCausalSpace_kernel_gt`.
- `neurips2023_final.tex`, Remark 4.5 (lines 390–392):
  `brownianCausalSpace_hasNoCausalEffectGiven_of_between`,
  `brownianCausalSpace_active_and_screened_off`.
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section BrownianMotion

/-- Existence of a greatest intervened time at or before `t` in `S : Set (ℝ≥0 × Unit)`. -/
def HasMaxIntervened (S : Set (ℝ≥0 × Unit)) (t : ℝ≥0) : Prop :=
  ∃ sStar : ℝ≥0, (sStar, ()) ∈ S ∧ sStar ≤ t ∧ ∀ s : ℝ≥0, (s, ()) ∈ S → s ≤ t → s ≤ sStar

theorem hasMaxIntervened_iff (S : Set (ℝ≥0 × Unit)) (t : ℝ≥0) :
    HasMaxIntervened S t ↔
      ∃ sStar : ℝ≥0, (sStar, ()) ∈ S ∧ sStar ≤ t ∧
        ∀ s : ℝ≥0, (s, ()) ∈ S → s ≤ t → s ≤ sStar := by rfl

/-- Pathwise interventional Brownian splicing map on `ℝ≥0 × Unit`: if `{s ≤ u.1 | (s, ()) ∈ S}` has
a greatest element `sStar`, restarts the Brownian path `gluedWienerProcess` from `ω (sStar, ())` at
time `sStar`; otherwise follows the unperturbed path `gluedWienerProcess u.1 b`. -/
noncomputable def brownianSplice (S : Set (ℝ≥0 × Unit)) (ω : ℝ≥0 × Unit → ℝ)
    (b : ℕ → C(unitInterval, ℝ)) (u : ℝ≥0 × Unit) : ℝ := by
  classical
  exact if h : HasMaxIntervened S u.1 then
    ω (h.choose, ()) + (gluedWienerProcess u.1 b - gluedWienerProcess h.choose b)
  else
    gluedWienerProcess u.1 b

/-- Evaluation of `brownianSplice` whenever `s₁` is the greatest intervened time `≤ u.1`. -/
theorem brownianSplice_of_isMax {S : Set (ℝ≥0 × Unit)} {ω : ℝ≥0 × Unit → ℝ}
    {b : ℕ → C(unitInterval, ℝ)} {u : ℝ≥0 × Unit} {s₁ : ℝ≥0}
    (hs₁S : (s₁, ()) ∈ S) (hs₁u : s₁ ≤ u.1)
    (hmax : ∀ s : ℝ≥0, (s, ()) ∈ S → s ≤ u.1 → s ≤ s₁) :
    brownianSplice S ω b u =
      ω (s₁, ()) + (gluedWienerProcess u.1 b - gluedWienerProcess s₁ b) := by
  classical
  have hex : HasMaxIntervened S u.1 := ⟨s₁, hs₁S, hs₁u, hmax⟩
  simp only [brownianSplice, hex, ↓reduceDIte]
  obtain ⟨hcS, hcu, hcmax⟩ := hex.choose_spec
  have heq : hex.choose = s₁ := le_antisymm (hmax hex.choose hcS hcu) (hcmax s₁ hs₁S hs₁u)
  rw [heq]

/-- Evaluation of `brownianSplice` when no greatest intervened time `≤ u.1` exists. -/
theorem brownianSplice_of_not_exists {S : Set (ℝ≥0 × Unit)} {ω : ℝ≥0 × Unit → ℝ}
    {b : ℕ → C(unitInterval, ℝ)} {u : ℝ≥0 × Unit} (hnot : ¬ HasMaxIntervened S u.1) :
    brownianSplice S ω b u = gluedWienerProcess u.1 b := by
  simp only [brownianSplice, hnot, ↓reduceDIte]

/-- At any intervened index `u ∈ S`, `brownianSplice S ω b u = ω u`. -/
@[simp, grind =]
theorem brownianSplice_of_mem {S : Set (ℝ≥0 × Unit)} (ω : ℝ≥0 × Unit → ℝ)
    (b : ℕ → C(unitInterval, ℝ)) {u : ℝ≥0 × Unit} (hu : u ∈ S) :
    brownianSplice S ω b u = ω u := by
  have hu' : (u.1, ()) ∈ S := hu
  rw [brownianSplice_of_isMax hu' le_rfl (fun _ _ h ↦ h), sub_self, add_zero]

@[simp]
theorem brownianSplice_empty (ω : ℝ≥0 × Unit → ℝ) (b : ℕ → C(unitInterval, ℝ))
    (u : ℝ≥0 × Unit) :
    brownianSplice ∅ ω b u = gluedWienerProcess u.1 b :=
  brownianSplice_of_not_exists fun ⟨_, hS, _⟩ ↦ hS

/-- Joint measurability of `(ω, b) ↦ brownianSplice S ω b` from
`(cylinderEvents S).prod MeasurableSpace.pi` into `MeasurableSpace.pi`. -/
theorem measurable_brownianSplice (S : Set (ℝ≥0 × Unit)) :
    @Measurable ((ℝ≥0 × Unit → ℝ) × (ℕ → C(unitInterval, ℝ))) (ℝ≥0 × Unit → ℝ)
      ((cylinderEvents (X := fun _ : ℝ≥0 × Unit ↦ ℝ) S).prod MeasurableSpace.pi)
      MeasurableSpace.pi
      (fun p ↦ brownianSplice S p.1 p.2) := by
  let _ : MeasurableSpace ((ℝ≥0 × Unit → ℝ) × (ℕ → C(unitInterval, ℝ))) :=
    (cylinderEvents (X := fun _ : ℝ≥0 × Unit ↦ ℝ) S).prod MeasurableSpace.pi
  refine measurable_pi_iff.mpr fun u ↦ ?_
  by_cases hex : HasMaxIntervened S u.1
  · obtain ⟨hsS, hsu, hsmax⟩ := hex.choose_spec
    have heq : (fun p : (ℝ≥0 × Unit → ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
        brownianSplice S p.1 p.2 u) =
        fun p ↦ p.1 (hex.choose, ()) +
          (gluedWienerProcess u.1 p.2 - gluedWienerProcess hex.choose p.2) :=
      funext fun p ↦ brownianSplice_of_isMax hsS hsu hsmax
    rw [heq]
    exact ((measurable_cylinderEvent_apply hsS).comp measurable_fst).add
      (((measurable_gluedWienerProcess u.1).sub
        (measurable_gluedWienerProcess hex.choose)).comp measurable_snd)
  · have heq : (fun p : (ℝ≥0 × Unit → ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
        brownianSplice S p.1 p.2 u) = fun p ↦ gluedWienerProcess u.1 p.2 :=
      funext fun p ↦ brownianSplice_of_not_exists hex
    rw [heq]
    exact (measurable_gluedWienerProcess u.1).comp measurable_snd

/-- Continuous-time one-dimensional Brownian causal space on `ℝ≥0 × Unit → ℝ` induced by
`stdWienerInfinitePi` and `brownianSplice`. -/
noncomputable def brownianCausalSpace : CausalSpace (fun _ : ℝ≥0 × Unit ↦ ℝ) :=
  buildExogenousCausalSpace
    stdWienerInfinitePi
    (fun b u ↦ gluedWienerProcess u.1 b)
    brownianSplice
    measurable_brownianSplice
    (fun ω b ↦ funext fun u ↦ brownianSplice_empty ω b u)
    (fun _ ω b _ hu ↦ brownianSplice_of_mem ω b hu)

/-- Each causal kernel `brownianCausalSpace.kernel S ω` equals the pushforward of
`stdWienerInfinitePi` along `brownianSplice S ω`. -/
theorem brownianCausalSpace_kernel_eq_map (S : Set (ℝ≥0 × Unit)) (ω : ℝ≥0 × Unit → ℝ) :
    brownianCausalSpace.kernel S ω = stdWienerInfinitePi.map (brownianSplice S ω) :=
  buildExogenousCausalSpace_kernel_apply _ _ _ _ _ _ S ω

/-- Observational marginal of `brownianCausalSpace.obs` at time `t : ℝ≥0` is `gaussianReal 0 t`. -/
theorem brownianCausalSpace_obs_map_eval (t : ℝ≥0) :
    brownianCausalSpace.obs.map (Function.eval (t, ())) = gaussianReal 0 t := by
  have hm : Measurable (fun (b : ℕ → C(unitInterval, ℝ)) (u : ℝ≥0 × Unit) ↦
      gluedWienerProcess u.1 b) :=
    measurable_pi_iff.mpr fun u ↦ measurable_gluedWienerProcess u.1
  rw [brownianCausalSpace, buildExogenousCausalSpace_obs,
    Measure.map_map (measurable_pi_apply (t, ())) hm]
  have hsub : (Function.eval (t, ()) ∘ fun (b : ℕ → C(unitInterval, ℝ)) (u : ℝ≥0 × Unit) ↦
      gluedWienerProcess u.1 b) = gluedWienerProcess t - gluedWienerProcess 0 := by
    ext b
    simp [gluedWienerProcess_zero]
  rw [hsub]
  simpa using (hasLaw_sub_gluedWienerProcess zero_le).map_eq

/-- `brownianCausalSpace` is a time-respecting causal mechanism (`RespectsTime`). -/
theorem brownianCausalSpace_respectsTime : RespectsTime brownianCausalSpace := by
  rw [respectsTime_iff]
  intro w₁ w₂ hw
  rw [CausalSpace.hasNoCausalEffectSigma_iff]
  intro A hA
  rw [CausalSpace.hasNoCausalEffect_iff]
  intro S ω
  have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
  rw [brownianCausalSpace_kernel_eq_map, brownianCausalSpace_kernel_eq_map,
    Measure.map_apply (measurable_sol_right measurable_brownianSplice S ω) hAm,
    Measure.map_apply
      (measurable_sol_right measurable_brownianSplice (S \ ({w₂} ×ˢ univ)) ω) hAm]
  congr 1
  ext b
  refine mem_of_measurableSet_cylinderEvents hA fun u hu ↦ ?_
  have hu1 : u = (w₁, ()) := by
    rcases u with ⟨t, ⟨⟩⟩
    exact Prod.ext (mem_singleton_iff.mp hu.1) rfl
  rw [hu1]
  have hpred : ∀ s ≤ w₁, ((s, ()) ∈ S ↔ (s, ()) ∈ S \ ({w₂} ×ˢ univ)) := by
    intro s hs
    have hne : s ≠ w₂ := ne_of_lt (lt_of_le_of_lt hs hw)
    simp [hne]
  have hmax_iff : HasMaxIntervened S w₁ ↔ HasMaxIntervened (S \ ({w₂} ×ˢ univ)) w₁ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨sStar, hsS, hsw, hmax⟩
      exact ⟨sStar, (hpred sStar hsw).mp hsS, hsw,
        fun s hs hle ↦ hmax s ((hpred s hle).mpr hs) hle⟩
    · rintro ⟨sStar, hsS, hsw, hmax⟩
      exact ⟨sStar, (hpred sStar hsw).mpr hsS, hsw,
        fun s hs hle ↦ hmax s ((hpred s hle).mp hs) hle⟩
  by_cases hex : HasMaxIntervened S w₁
  · obtain ⟨sStar, hsS, hsw, hmax⟩ := hex
    rw [brownianSplice_of_isMax (u := (w₁, ())) hsS hsw hmax,
      brownianSplice_of_isMax (u := (w₁, ())) ((hpred sStar hsw).mp hsS) hsw
        (fun s hs hle ↦ hmax s ((hpred s hle).mpr hs) hle)]
  · rw [brownianSplice_of_not_exists hex, brownianSplice_of_not_exists (mt hmax_iff.mpr hex)]

/-- Forward Brownian intervention marginal: for `s < t` in `ℝ≥0` and any `ω`, intervening at time
`s` to fix value `ω (s, ())` restarts the Brownian motion from `ω (s, ())`, inducing law
`gaussianReal (ω (s, ())) (t - s)` at time `t`. -/
theorem brownianCausalSpace_kernel_lt {s t : ℝ≥0} (hst : s < t) (ω : ℝ≥0 × Unit → ℝ) :
    (brownianCausalSpace.kernel {(s, ())} ω).map (Function.eval (t, ())) =
      gaussianReal (ω (s, ())) (t - s) := by
  rw [brownianCausalSpace_kernel_eq_map,
    Measure.map_map (measurable_pi_apply (t, ()))
      (measurable_sol_right measurable_brownianSplice {(s, ())} ω)]
  have hcomp : (Function.eval (t, ()) ∘ brownianSplice {(s, ())} ω) =
      fun b ↦ ω (s, ()) + (gluedWienerProcess t b - gluedWienerProcess s b) := by
    ext b
    exact brownianSplice_of_isMax (u := (t, ())) (mem_singleton _) hst.le fun r hr _ ↦ by
      have hrs : r = s := by simpa using hr
      rw [hrs]
  rw [hcomp]
  simpa using (gaussianReal_const_add (hasLaw_sub_gluedWienerProcess hst.le) (ω (s, ()))).map_eq

/-- Backward Brownian intervention marginal: for `s < t` in `ℝ≥0` and any `ω`, intervening at a
future time `t` leaves the past marginal at time `s` equal to `gaussianReal 0 s`. -/
theorem brownianCausalSpace_kernel_gt {s t : ℝ≥0} (hst : s < t) (ω : ℝ≥0 × Unit → ℝ) :
    (brownianCausalSpace.kernel {(t, ())} ω).map (Function.eval (s, ())) = gaussianReal 0 s := by
  rw [brownianCausalSpace_kernel_eq_map,
    Measure.map_map (measurable_pi_apply (s, ()))
      (measurable_sol_right measurable_brownianSplice {(t, ())} ω)]
  have hnot : ¬ HasMaxIntervened {(t, ())} s := by
    rintro ⟨r, hr, hrs, -⟩
    have hrt : r = t := by simpa using hr
    exact not_le_of_gt hst (hrt ▸ hrs)
  have hcomp : (Function.eval (s, ()) ∘ brownianSplice {(t, ())} ω) =
      gluedWienerProcess s - gluedWienerProcess 0 := by
    ext b
    change brownianSplice {(t, ())} ω b (s, ()) = gluedWienerProcess s b - gluedWienerProcess 0 b
    rw [brownianSplice_of_not_exists hnot, gluedWienerProcess_zero, sub_zero]
  rw [hcomp]
  simpa using (hasLaw_sub_gluedWienerProcess zero_le).map_eq

/-- Screening off by any intermediate time `t'`: for `t < t' < t₀` in `ℝ≥0`, `{(t, ())}` has no
causal effect on `cylinderEvents {(t₀, ())}` given `{(t', ())}`. -/
theorem brownianCausalSpace_hasNoCausalEffectGiven_of_between {t t' t₀ : ℝ≥0}
    (htt' : t < t') (ht't₀ : t' < t₀) :
    HasNoCausalEffectGiven brownianCausalSpace {(t, ())}
      (cylinderEvents (X := fun _ : ℝ≥0 × Unit ↦ ℝ) {(t₀, ())}) {(t', ())} := by
  rw [hasNoCausalEffectGiven_iff]
  intro A hA
  rw [hasNoCausalEffectGivenEvent_iff]
  intro S ω
  let S₁ : Set (ℝ≥0 × Unit) := S ∪ {(t', ())}
  let S₂ : Set (ℝ≥0 × Unit) := (S ∪ {(t', ())}) \ ({(t, ())} \ {(t', ())})
  have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
  rw [brownianCausalSpace_kernel_eq_map, brownianCausalSpace_kernel_eq_map,
    Measure.map_apply (measurable_sol_right measurable_brownianSplice S₁ ω) hAm,
    Measure.map_apply (measurable_sol_right measurable_brownianSplice S₂ ω) hAm]
  congr 1
  ext b
  refine mem_of_measurableSet_cylinderEvents hA fun u hu ↦ ?_
  rw [mem_singleton_iff.mp hu]
  have ht'₁ : (t', ()) ∈ S₁ := mem_union_right _ (mem_singleton _)
  have ht'₂ : (t', ()) ∈ S₂ := ⟨ht'₁, fun h ↦ (ne_of_gt htt') (by simpa using h.1)⟩
  have hagree : ∀ s : ℝ≥0, t' ≤ s → ((s, ()) ∈ S₁ ↔ (s, ()) ∈ S₂) := by
    intro s hs
    have hne : s ≠ t := ne_of_gt (lt_of_lt_of_le htt' hs)
    simp [S₁, S₂, hne]
  have hmax_iff : HasMaxIntervened S₁ t₀ ↔ HasMaxIntervened S₂ t₀ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨sStar, hsS, hst₀, hmax⟩
      have ht'le : t' ≤ sStar := hmax t' ht'₁ ht't₀.le
      refine ⟨sStar, (hagree sStar ht'le).mp hsS, hst₀, fun s hs₂ hsl ↦ ?_⟩
      rcases lt_or_ge s t' with hlt | hge
      · exact hlt.le.trans ht'le
      · exact hmax s ((hagree s hge).mpr hs₂) hsl
    · rintro ⟨sStar, hsS, hst₀, hmax⟩
      have ht'le : t' ≤ sStar := hmax t' ht'₂ ht't₀.le
      refine ⟨sStar, (hagree sStar ht'le).mpr hsS, hst₀, fun s hs₁ hsl ↦ ?_⟩
      rcases lt_or_ge s t' with hlt | hge
      · exact hlt.le.trans ht'le
      · exact hmax s ((hagree s hge).mp hs₁) hsl
  by_cases hex : HasMaxIntervened S₁ t₀
  · obtain ⟨sStar, hsS, hst₀, hmax⟩ := hex
    have ht'le : t' ≤ sStar := hmax t' ht'₁ ht't₀.le
    rw [brownianSplice_of_isMax (u := (t₀, ())) hsS hst₀ hmax,
      brownianSplice_of_isMax (u := (t₀, ())) ((hagree sStar ht'le).mp hsS) hst₀ fun s hs₂ hsl ↦ by
        rcases lt_or_ge s t' with hlt | hge
        · exact hlt.le.trans ht'le
        · exact hmax s ((hagree s hge).mpr hs₂) hsl]
  · rw [brownianSplice_of_not_exists hex, brownianSplice_of_not_exists (mt hmax_iff.mpr hex)]

/-- Absence of causal parents in continuous-time Brownian motion: for every `t < t₀` in `ℝ≥0`,
`{(t, ())}` has an active causal effect on `cylinderEvents {(t₀, ())}`, yet there exists `t'` with
`t < t' < t₀` such that `{(t, ())}` has no causal effect on `cylinderEvents {(t₀, ())}` given
`{(t', ())}`. -/
theorem brownianCausalSpace_active_and_screened_off {t t₀ : ℝ≥0} (htt₀ : t < t₀) :
    brownianCausalSpace.HasActiveCausalEffectSigma {(t, ())}
        (cylinderEvents (X := fun _ : ℝ≥0 × Unit ↦ ℝ) {(t₀, ())}) ∧
      ∃ t' : ℝ≥0, t < t' ∧ t' < t₀ ∧
        HasNoCausalEffectGiven brownianCausalSpace {(t, ())}
          (cylinderEvents (X := fun _ : ℝ≥0 × Unit ↦ ℝ) {(t₀, ())}) {(t', ())} := by
  refine ⟨?_, ?_⟩
  · refine hasActiveCausalEffect_coord_of_map_ne brownianCausalSpace {(t, ())} (t₀, ())
      (ω₁ := fun _ ↦ 0) (ω₂ := fun _ ↦ 1) ?_
    rw [brownianCausalSpace_kernel_lt htt₀, brownianCausalSpace_kernel_lt htt₀,
      ne_eq, gaussianReal_ext_iff]
    norm_num
  · obtain ⟨t', htt', ht't₀⟩ := exists_between htt₀
    exact ⟨t', htt', ht't₀, brownianCausalSpace_hasNoCausalEffectGiven_of_between htt' ht't₀⟩

end BrownianMotion

end Papers.arxiv_2305_17139
