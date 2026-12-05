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

public import Papers.arxiv_2305_17139.Defs

import Mathlib.Probability.Kernel.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Causal Effects, Trivial Causal Kernels, and Conditional Causal Effects

This module formalizes Appendix B of Park, Buchholz, Schölkopf, and
Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v3`), on top of
the canonical shared carrier `ProbabilityTheory.CausalSpace`
(`PaperLib.Statistics.Causal.CausalSpace`) and the paper-specific predicates in
`Papers.arxiv_2305_17139.Defs`, under standard Lean axioms:

1. **Unconditional causal effects (Definition B.1 & Remark B.2, parts (a)–(i))**: properties of
   `ProbabilityTheory.CausalSpace.HasNoCausalEffect`, `HasActiveCausalEffect`,
   `HasDormantCausalEffect`, `HasNoCausalEffectSigma`, `HasActiveCausalEffectSigma`,
   `HasDormantCausalEffectSigma`, `HasCausalEffectOnEvent`, and `HasCausalEffect`, together with a
   coordinate-marginal active-effect criterion.
2. **Trivial causal kernels (Definition B.3)**: rectangle factorization
   $K_U(\omega, A \cap B) = 1_A(\omega)\mathbb{P}(B)$ and $\pi$-system uniqueness for
   `IsTrivialCausalKernel`.
3. **Conditional causal effects (Definition B.4 & Remark B.5, parts (a)–(d))**: self-conditioning,
   active/no-effect exclusivity, $V = \emptyset$ reductions at both event and $\sigma$-algebra
   levels, monotonicity from unconditional to conditional non-causality, and a concrete
   3-coordinate Markov chain ($X_0 \to X_1 \to X_2$) screening-off witness.

## Main declarations

- `Papers.arxiv_2305_17139.hasNoCausalEffect_apply_eq_obs`
- `Papers.arxiv_2305_17139.not_hasNoCausalEffect_and_hasActiveCausalEffect`
- `Papers.arxiv_2305_17139.hasCausalEffectOnEvent_iff_not_hasNoCausalEffect`
- `Papers.arxiv_2305_17139.hasCausalEffect_iff_not_hasNoCausalEffectSigma`
- `Papers.arxiv_2305_17139.hasNoCausalEffect_empty`, `hasNoCausalEffectSigma_empty`,
  `hasNoCausalEffectSigma_bot`
- `Papers.arxiv_2305_17139.hasActiveCausalEffectSigma_of_inf_ne_bot`,
  `hasActiveCausalEffectSigma_self`, `hasActiveCausalEffectSigma_univ_of_ne_bot`,
  `hasActiveCausalEffectSigma_pi_of_ne_bot`
- `Papers.arxiv_2305_17139.hasNoCausalEffectSigma_mono`, `hasNoCausalEffect_anti`,
  `hasCausalEffectOnEvent_mono`, `hasNoCausalEffect_apply_union_eq`,
  `hasNoCausalEffect_union`, `hasCausalEffectOnEvent_of_union`
- `Papers.arxiv_2305_17139.hasActiveCausalEffect_coord_of_map_ne`
- `Papers.arxiv_2305_17139.isTrivialCausalKernel_apply_inter`,
  `Papers.arxiv_2305_17139.isTrivialCausalKernel_eq_of_same_obs`
- `Papers.arxiv_2305_17139.hasNoCausalEffectGivenEvent_self`,
  `Papers.arxiv_2305_17139.hasNoCausalEffectGiven_self`
- `Papers.arxiv_2305_17139.hasNoCausalEffectGivenEvent_apply_union_eq`,
  `Papers.arxiv_2305_17139.not_hasNoCausalEffectGivenEvent_and_hasActiveCausalEffectGivenEvent`,
  `Papers.arxiv_2305_17139.hasCausalEffectGivenEvent_iff_not_hasNoCausalEffectGivenEvent`,
  `Papers.arxiv_2305_17139.hasCausalEffectGiven_iff_not_hasNoCausalEffectGiven`
- `Papers.arxiv_2305_17139.hasNoCausalEffectGivenEvent_empty_iff`,
  `Papers.arxiv_2305_17139.hasNoCausalEffectGiven_empty_iff`,
  `Papers.arxiv_2305_17139.hasActiveCausalEffectGivenEvent_empty_iff`,
  `Papers.arxiv_2305_17139.hasActiveCausalEffectGiven_empty_iff`,
  `Papers.arxiv_2305_17139.hasDormantCausalEffectGivenEvent_empty_iff`,
  `Papers.arxiv_2305_17139.hasDormantCausalEffectGiven_empty_iff`,
  `Papers.arxiv_2305_17139.hasCausalEffectGivenEvent_empty_iff`,
  `Papers.arxiv_2305_17139.hasCausalEffectGiven_empty_iff`
- `Papers.arxiv_2305_17139.hasNoCausalEffect_to_given`,
  `Papers.arxiv_2305_17139.hasNoCausalEffectSigma_to_given`,
  `Papers.arxiv_2305_17139.exists_hasActiveCausalEffect_and_hasNoCausalEffectGivenEvent`

## Source correspondence

- `neurips2023_final.tex`, Remark B.2 (lines 531–563): parts (a)–(i).
- `neurips2023_final.tex`, Definition B.3 (lines 565–569):
  `isTrivialCausalKernel_apply_inter`, `isTrivialCausalKernel_eq_of_same_obs`.
- `neurips2023_final.tex`, Remark B.5 (lines 590–603): parts (a)–(d).
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Unconditional Causal Effects (Appendix B, Remark B.2) -/

section CausalEffect

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Remark B.2(a): if $\mathscr{H}_U$ has no causal effect on an event $A$, then
$K_U(\omega, A) = \mathbb{P}(A)$ for all $\omega \in \Omega$. -/
theorem hasNoCausalEffect_apply_eq_obs {C : CausalSpace E} {U : Set T}
    {A : Set (∀ t, E t)} (h : C.HasNoCausalEffect U A) (ω : ∀ t, E t) :
    C.kernel U ω A = C.obs A := by
  have hU := h U ω
  rwa [Set.sdiff_self, C.kernel_empty_apply] at hU

/-- Remark B.2(a): $\mathscr{H}_U$ cannot simultaneously have no causal effect and an active
causal effect on an event $A$. -/
theorem not_hasNoCausalEffect_and_hasActiveCausalEffect (C : CausalSpace E)
    {U : Set T} {A : Set (∀ t, E t)} :
    ¬ (C.HasNoCausalEffect U A ∧ C.HasActiveCausalEffect U A) :=
  fun ⟨hno, hact⟩ ↦ hno.not_hasActiveCausalEffect hact

/-- Remark B.2(a): having a causal effect on an event $A$ is equivalent to not having no causal
effect on $A$. -/
theorem hasCausalEffectOnEvent_iff_not_hasNoCausalEffect (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} :
    HasCausalEffectOnEvent C U A ↔ ¬ C.HasNoCausalEffect U A := by
  rw [hasCausalEffectOnEvent_def, CausalSpace.hasDormantCausalEffect_def]
  refine ⟨?_, fun hno ↦ ?_⟩
  · rintro (hact | ⟨hno, _⟩)
    · exact fun hno ↦ hno.not_hasActiveCausalEffect hact
    · exact hno
  · by_cases hact : C.HasActiveCausalEffect U A
    · exact .inl hact
    · exact .inr ⟨hno, hact⟩

/-- Remark B.2(a): having a causal effect on a sub-$\sigma$-algebra $\mathscr{F}$ is equivalent
to not having no causal effect on $\mathscr{F}$. -/
theorem hasCausalEffect_iff_not_hasNoCausalEffectSigma (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    HasCausalEffect C U mF ↔ ¬ C.HasNoCausalEffectSigma U mF := by
  rw [hasCausalEffect_def, CausalSpace.hasDormantCausalEffectSigma_iff_neither]
  by_cases hact : C.HasActiveCausalEffectSigma U mF
  · simp only [hact, true_or, not_true_eq_false, and_false, true_iff]
    exact fun hno ↦ hno.not_hasActiveCausalEffectSigma hact
  · simp only [hact, false_or, not_false_eq_true, and_true]

/-- Remark B.2(b): $\mathscr{H}_\emptyset$ has no causal effect on any event $A$. -/
theorem hasNoCausalEffect_empty (C : CausalSpace E) (A : Set (∀ t, E t)) :
    C.HasNoCausalEffect ∅ A := by
  intro S ω
  rw [sdiff_empty]

/-- Remark B.2(b): $\mathscr{H}_\emptyset$ has no causal effect on any sub-$\sigma$-algebra
$\mathscr{F}$. -/
theorem hasNoCausalEffectSigma_empty (C : CausalSpace E) (mF : MeasurableSpace (∀ t, E t)) :
    C.HasNoCausalEffectSigma ∅ mF :=
  fun _ _ ↦ hasNoCausalEffect_empty C _

/-- Remark B.2(b): any $\mathscr{H}_U$ has no causal effect on the trivial $\sigma$-algebra `⊥`. -/
theorem hasNoCausalEffectSigma_bot (C : CausalSpace E) (U : Set T) :
    C.HasNoCausalEffectSigma U ⊥ := by
  intro A hA S ω
  rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl <;> simp

/-- Remark B.2(c): if $\mathscr{H}_U \cap \mathscr{F} \neq \{\emptyset, \Omega\}$ (i.e.
`cylinderEvents U ⊓ mF ≠ ⊥`), then $\mathscr{H}_U$ has an active causal effect on $\mathscr{F}$. -/
theorem hasActiveCausalEffectSigma_of_inf_ne_bot (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (hne : cylinderEvents U ⊓ mF ≠ ⊥) :
    C.HasActiveCausalEffectSigma U mF := by
  have hex : ∃ A : Set (∀ t, E t),
      MeasurableSet[cylinderEvents U ⊓ mF] A ∧ A.Nonempty ∧ A ≠ univ := by
    by_contra! hall
    apply hne
    ext A
    rw [MeasurableSpace.measurableSet_bot_iff]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · by_cases hAe : A = ∅
      · exact .inl hAe
      · exact .inr (hall A hA (nonempty_iff_ne_empty.mpr hAe))
    · rintro (rfl | rfl)
      · exact @MeasurableSet.empty _ (cylinderEvents U ⊓ mF)
      · exact @MeasurableSet.univ _ (cylinderEvents U ⊓ mF)
  obtain ⟨A, ⟨hAU, hAF⟩, ⟨ω₁, hω₁⟩, hAuniv⟩ := hex
  obtain ⟨ω₀, hω₀⟩ : (univ \ A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    apply hAuniv
    ext x
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ by_contra fun hx ↦ eq_empty_iff_forall_notMem.mp he x ⟨trivial, hx⟩⟩
  rw [CausalSpace.hasActiveCausalEffectSigma_iff]
  refine ⟨A, hAF, ?_⟩
  rw [CausalSpace.hasActiveCausalEffect_iff]
  by_cases hP : C.obs A = 1
  · refine ⟨ω₀, ?_⟩
    rw [C.kernel_apply_self U ω₀ hAU, indicator_of_notMem hω₀.2, hP]
    exact zero_ne_one
  · refine ⟨ω₁, ?_⟩
    rw [C.kernel_apply_self U ω₁ hAU, indicator_of_mem hω₁]
    exact Ne.symm hP

/-- Remark B.2(c): every non-trivial $\mathscr{H}_U$ has an active causal effect on itself. -/
theorem hasActiveCausalEffectSigma_self (C : CausalSpace E) {U : Set T}
    (hne : cylinderEvents (X := E) U ≠ ⊥) :
    C.HasActiveCausalEffectSigma U (cylinderEvents U) :=
  hasActiveCausalEffectSigma_of_inf_ne_bot C (by simpa using hne)

/-- Remark B.2(c): the full $\sigma$-algebra $\mathscr{H} = \mathscr{H}_T$ has an active causal
effect on every non-trivial sub-$\sigma$-algebra $\mathscr{F} \le \mathscr{H}$. -/
theorem hasActiveCausalEffectSigma_univ_of_ne_bot (C : CausalSpace E)
    {mF : MeasurableSpace (∀ t, E t)} (hmF : mF ≤ MeasurableSpace.pi) (hne : mF ≠ ⊥) :
    C.HasActiveCausalEffectSigma univ mF :=
  hasActiveCausalEffectSigma_of_inf_ne_bot C
    (by rwa [cylinderEvents_univ, inf_eq_right.mpr hmF])

/-- Remark B.2(c): every non-trivial $\mathscr{H}_U$ has an active causal effect on the full
$\sigma$-algebra $\mathscr{H}$. -/
theorem hasActiveCausalEffectSigma_pi_of_ne_bot (C : CausalSpace E) {U : Set T}
    (hne : cylinderEvents (X := E) U ≠ ⊥) :
    C.HasActiveCausalEffectSigma U MeasurableSpace.pi :=
  hasActiveCausalEffectSigma_of_inf_ne_bot C
    (by rwa [inf_eq_left.mpr cylinderEvents_le_pi])

/-- Remark B.2(d): monotonicity of `HasNoCausalEffectSigma` under sub-$\sigma$-algebra inclusion. -/
theorem hasNoCausalEffectSigma_mono {C : CausalSpace E} {U : Set T}
    {mF₁ mF₂ : MeasurableSpace (∀ t, E t)} (hle : mF₁ ≤ mF₂)
    (h : C.HasNoCausalEffectSigma U mF₂) :
    C.HasNoCausalEffectSigma U mF₁ :=
  fun _ hA ↦ h (hle _ hA)

/-- Remark B.2(e): if $\mathscr{H}_U$ has no causal effect on $A$ and $V \subseteq U$, then
$\mathscr{H}_V$ has no causal effect on $A$. -/
theorem hasNoCausalEffect_anti {C : CausalSpace E} {U V : Set T} {A : Set (∀ t, E t)}
    (hVU : V ⊆ U) (h : C.HasNoCausalEffect U A) :
    C.HasNoCausalEffect V A := by
  intro S ω
  have hset : (S \ V) \ U = S \ U := by ext t; simp; grind
  rw [h S ω, ← hset, ← h (S \ V) ω]

/-- Remark B.2(f): contrapositively, if $V \subseteq U$ and $\mathscr{H}_V$ has a causal effect on
an event $A$, then $\mathscr{H}_U$ has a causal effect on $A$. -/
theorem hasCausalEffectOnEvent_mono {C : CausalSpace E} {U V : Set T} {A : Set (∀ t, E t)}
    (hVU : V ⊆ U) (h : HasCausalEffectOnEvent C V A) :
    HasCausalEffectOnEvent C U A := by
  rw [hasCausalEffectOnEvent_iff_not_hasNoCausalEffect] at h ⊢
  exact fun hU ↦ h (hasNoCausalEffect_anti hVU hU)

/-- Remark B.2(g): if $\mathscr{H}_U$ has no causal effect on $A$, then
$K_V(\omega, A) = K_{U \cup V}(\omega, A)$ for every $V \subseteq T$ and $\omega \in \Omega$. -/
theorem hasNoCausalEffect_apply_union_eq {C : CausalSpace E} {U : Set T}
    {A : Set (∀ t, E t)} (h : C.HasNoCausalEffect U A) (V : Set T) (ω : ∀ t, E t) :
    C.kernel V ω A = C.kernel (U ∪ V) ω A := by
  have hUV : C.HasNoCausalEffect (U \ V) A := hasNoCausalEffect_anti sdiff_subset h
  have hset : (U ∪ V) \ (U \ V) = V := by ext t; simp; grind
  rw [hUV (U ∪ V) ω, hset]

/-- Remark B.2(h): if neither $\mathscr{H}_U$ nor $\mathscr{H}_V$ has a causal effect on $A$, then
$\mathscr{H}_{U \cup V}$ has no causal effect on $A$. -/
theorem hasNoCausalEffect_union {C : CausalSpace E} {U V : Set T} {A : Set (∀ t, E t)}
    (hU : C.HasNoCausalEffect U A) (hV : C.HasNoCausalEffect V A) :
    C.HasNoCausalEffect (U ∪ V) A := by
  intro S ω
  have hset : S \ (U ∪ V) = (S \ U) \ V := by ext t; simp; grind
  rw [hset, ← hV (S \ U) ω, ← hU S ω]

/-- Remark B.2(i): contrapositively, if $\mathscr{H}_{U \cup V}$ has a causal effect on an
event $A$, then either $\mathscr{H}_U$ or $\mathscr{H}_V$ has a causal effect on $A$. -/
theorem hasCausalEffectOnEvent_of_union {C : CausalSpace E} {U V : Set T} {A : Set (∀ t, E t)}
    (h : HasCausalEffectOnEvent C (U ∪ V) A) :
    HasCausalEffectOnEvent C U A ∨ HasCausalEffectOnEvent C V A := by
  rw [hasCausalEffectOnEvent_iff_not_hasNoCausalEffect] at h
  simp_rw [hasCausalEffectOnEvent_iff_not_hasNoCausalEffect]
  by_contra! hboth
  exact h (hasNoCausalEffect_union hboth.1 hboth.2)

/-- If the $u$-coordinate marginal pushforward of $K_U(\omega, \cdot)$ differs at two
configurations $\omega_1$ and $\omega_2$, then $\mathscr{H}_U$ has an active causal effect on
$\mathscr{H}_{\{u\}}$. -/
theorem hasActiveCausalEffect_coord_of_map_ne (C : CausalSpace E) (U : Set T) (u : T)
    {ω₁ ω₂ : ∀ t, E t}
    (hne : (C.kernel U ω₁).map (Function.eval u) ≠ (C.kernel U ω₂).map (Function.eval u)) :
    C.HasActiveCausalEffectSigma U (cylinderEvents {u}) := by
  have hexB : ∃ B : Set (E u), MeasurableSet B ∧
      (C.kernel U ω₁).map (Function.eval u) B ≠ (C.kernel U ω₂).map (Function.eval u) B := by
    by_contra! hall
    apply hne
    ext B hB
    exact hall B hB
  obtain ⟨B, hB, hBne⟩ := hexB
  rw [Measure.map_apply (measurable_pi_apply u) hB,
    Measure.map_apply (measurable_pi_apply u) hB] at hBne
  refine ⟨(Function.eval u) ⁻¹' B,
    measurable_cylinderEvent_apply (mem_singleton u) hB, ?_⟩
  by_cases h1 : C.kernel U ω₁ ((Function.eval u) ⁻¹' B) = C.obs ((Function.eval u) ⁻¹' B)
  · refine ⟨ω₂, ?_⟩
    rw [← h1]
    exact hBne.symm
  · exact ⟨ω₁, h1⟩

end CausalEffect

/-! ### 2. Trivial Causal Kernels (Appendix B, Definition B.3) -/

section TrivialKernel

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Factorization of a trivial causal kernel on measurable rectangles: for $A \in \mathscr{H}_U$
and $B \in \mathscr{H}_{T \setminus U}$, $K_U(\omega, A \cap B) = 1_A(\omega)\mathbb{P}(B)$. -/
theorem isTrivialCausalKernel_apply_inter {C : CausalSpace E} {U : Set T}
    (htriv : IsTrivialCausalKernel C U) (ω : ∀ t, E t) {A B : Set (∀ t, E t)}
    (hA : MeasurableSet[cylinderEvents U] A)
    (hB : MeasurableSet[cylinderEvents (univ \ U)] B) :
    C.kernel U ω (A ∩ B) = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * C.obs B := by
  rw [isTrivialCausalKernel_iff, CausalSpace.hasNoCausalEffectSigma_iff] at htriv
  have hBm : MeasurableSet B := cylinderEvents_le_pi B hB
  rw [C.kernel_inter_eq_indicator_mul U ω hA hBm,
    hasNoCausalEffect_apply_eq_obs (htriv hB) ω]
  rfl

/-- Two causal spaces sharing the same observational distribution $\mathbb{P}$ have identical
trivial causal kernels $K_U$ via $\pi$-system uniqueness on
$\mathscr{H}_U \vee \mathscr{H}_{T \setminus U} = \mathscr{H}$. -/
theorem isTrivialCausalKernel_eq_of_same_obs {C₁ C₂ : CausalSpace E} {U : Set T}
    (hobs : C₁.obs = C₂.obs) (h₁ : IsTrivialCausalKernel C₁ U)
    (h₂ : IsTrivialCausalKernel C₂ U) :
    C₁.kernel U = C₂.kernel U := by
  ext ω D hD
  have hsup : MeasurableSpace.pi = cylinderEvents (X := E) U ⊔ cylinderEvents (univ \ U) := by
    rw [← cylinderEvents_univ, ← cylinderEvents_union]
    congr 1; ext t; simp
  have hgen := hsup.trans
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet
      (cylinderEvents (X := E) U) (cylinderEvents (univ \ U)))
  have hpi := MeasurableSpace.isPiSystem_inter_measurableSet
    (cylinderEvents (X := E) U) (cylinderEvents (univ \ U))
  have heq_meas : C₁.kernel U ω = C₂.kernel U ω := by
    refine ext_of_generate_finite _ hgen hpi ?_ (by rw [measure_univ, measure_univ])
    rintro _ ⟨A, B, hA, hB, rfl⟩
    rw [isTrivialCausalKernel_apply_inter h₁ ω hA hB,
      isTrivialCausalKernel_apply_inter h₂ ω hA hB, hobs]
  rw [heq_meas]

end TrivialKernel

/-! ### 3. Conditional Causal Effects (Appendix B, Definition B.4 & Remark B.5) -/

section ConditionalCausalEffect

variable {T : Type*} {E : T → Type*} [∀ t, MeasurableSpace (E t)]

/-- Remark B.5(a): $\mathscr{H}_U$ has no causal effect on any event $A$ given itself. -/
@[simp]
theorem hasNoCausalEffectGivenEvent_self (C : CausalSpace E) (U : Set T)
    (A : Set (∀ t, E t)) :
    HasNoCausalEffectGivenEvent C U A U := by
  rw [hasNoCausalEffectGivenEvent_iff]
  intro S ω
  rw [Set.sdiff_self, sdiff_empty]

/-- Remark B.5(a): $\mathscr{H}_U$ has no causal effect on any sub-$\sigma$-algebra
$\mathscr{F}$ given itself. -/
@[simp]
theorem hasNoCausalEffectGiven_self (C : CausalSpace E) (U : Set T)
    (mF : MeasurableSpace (∀ t, E t)) :
    HasNoCausalEffectGiven C U mF U := by
  rw [hasNoCausalEffectGiven_iff]
  exact fun _ _ ↦ hasNoCausalEffectGivenEvent_self C U _

/-- Remark B.5(b): if $\mathscr{H}_U$ has no causal effect on $A$ given $\mathscr{H}_V$, then
$K_{U \cup V}(\omega, A) = K_V(\omega, A)$ for all $\omega \in \Omega$. -/
theorem hasNoCausalEffectGivenEvent_apply_union_eq {C : CausalSpace E} {U V : Set T}
    {A : Set (∀ t, E t)} (h : HasNoCausalEffectGivenEvent C U A V) (ω : ∀ t, E t) :
    C.kernel (U ∪ V) ω A = C.kernel V ω A := by
  rw [hasNoCausalEffectGivenEvent_iff] at h
  have hset : (U ∪ V) \ (U \ V) = V := by ext t; simp; grind
  rw [h U ω, hset]

/-- Remark B.5(b): $\mathscr{H}_U$ cannot simultaneously have no causal effect and an active
causal effect on $A$ given $\mathscr{H}_V$. -/
theorem not_hasNoCausalEffectGivenEvent_and_hasActiveCausalEffectGivenEvent
    (C : CausalSpace E) {U V : Set T} {A : Set (∀ t, E t)} :
    ¬ (HasNoCausalEffectGivenEvent C U A V ∧ HasActiveCausalEffectGivenEvent C U A V) := by
  rintro ⟨hno, ha⟩
  rw [hasActiveCausalEffectGivenEvent_iff] at ha
  obtain ⟨ω, hact⟩ := ha
  exact hact (hasNoCausalEffectGivenEvent_apply_union_eq hno ω)

/-- Remark B.5(b): having a causal effect on $A$ given $\mathscr{H}_V$ is equivalent to not
having no causal effect on $A$ given $\mathscr{H}_V$. -/
theorem hasCausalEffectGivenEvent_iff_not_hasNoCausalEffectGivenEvent
    (C : CausalSpace E) {U V : Set T} {A : Set (∀ t, E t)} :
    HasCausalEffectGivenEvent C U A V ↔ ¬ HasNoCausalEffectGivenEvent C U A V := by
  rw [hasCausalEffectGivenEvent_def, hasDormantCausalEffectGivenEvent_def]
  refine ⟨?_, fun hno ↦ ?_⟩
  · rintro (hact | ⟨hno, _⟩)
    · exact fun hno ↦
        not_hasNoCausalEffectGivenEvent_and_hasActiveCausalEffectGivenEvent C ⟨hno, hact⟩
    · exact hno
  · by_cases hact : HasActiveCausalEffectGivenEvent C U A V
    · exact .inl hact
    · exact .inr ⟨hno, hact⟩

/-- Remark B.5(b): having a causal effect on $\mathscr{F}$ given $\mathscr{H}_V$ is equivalent to
not having no causal effect on $\mathscr{F}$ given $\mathscr{H}_V$. -/
theorem hasCausalEffectGiven_iff_not_hasNoCausalEffectGiven
    (C : CausalSpace E) {U V : Set T} {mF : MeasurableSpace (∀ t, E t)} :
    HasCausalEffectGiven C U mF V ↔ ¬ HasNoCausalEffectGiven C U mF V := by
  rw [hasCausalEffectGiven_def, hasDormantCausalEffectGiven_def, hasNoCausalEffectGiven_def]
  simp_rw [hasDormantCausalEffectGivenEvent_def]
  refine ⟨?_, fun hno ↦ ?_⟩
  · rintro (hact | ⟨_, A, hAm, hno, _⟩) hall
    · rw [hasActiveCausalEffectGiven_iff] at hact
      obtain ⟨A, hAm, hact⟩ := hact
      exact not_hasNoCausalEffectGivenEvent_and_hasActiveCausalEffectGivenEvent C ⟨hall hAm, hact⟩
    · exact hno (hall hAm)
  · by_cases hact : HasActiveCausalEffectGiven C U mF V
    · exact .inl hact
    · push Not at hno
      obtain ⟨A, hAm, hnot⟩ := hno
      have hnot_act : ¬ HasActiveCausalEffectGivenEvent C U A V :=
        fun ha ↦ hact ((hasActiveCausalEffectGiven_iff (C := C)).mpr ⟨A, hAm, ha⟩)
      exact .inr ⟨hact, A, hAm, hnot, hnot_act⟩

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasNoCausalEffectGivenEvent` to
`CausalSpace.HasNoCausalEffect`. -/
@[simp]
theorem hasNoCausalEffectGivenEvent_empty_iff (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} :
    HasNoCausalEffectGivenEvent C U A ∅ ↔ C.HasNoCausalEffect U A := by
  rw [hasNoCausalEffectGivenEvent_iff, CausalSpace.hasNoCausalEffect_iff]
  refine ⟨fun h S ω ↦ ?_, fun h S ω ↦ ?_⟩
  · have hS := h S ω
    rwa [Set.union_empty, sdiff_empty] at hS
  · rw [Set.union_empty, sdiff_empty]
    exact h S ω

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasNoCausalEffectGiven` to
`CausalSpace.HasNoCausalEffectSigma`. -/
@[simp]
theorem hasNoCausalEffectGiven_empty_iff (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    HasNoCausalEffectGiven C U mF ∅ ↔ C.HasNoCausalEffectSigma U mF := by
  rw [hasNoCausalEffectGiven_iff, CausalSpace.hasNoCausalEffectSigma_iff]
  simp only [hasNoCausalEffectGivenEvent_empty_iff]

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasActiveCausalEffectGivenEvent` to
`CausalSpace.HasActiveCausalEffect`. -/
theorem hasActiveCausalEffectGivenEvent_empty_iff (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} :
    HasActiveCausalEffectGivenEvent C U A ∅ ↔ C.HasActiveCausalEffect U A := by
  rw [hasActiveCausalEffectGivenEvent_iff, CausalSpace.hasActiveCausalEffect_iff, Set.union_empty]
  simp_rw [C.kernel_empty_apply]

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasActiveCausalEffectGiven` to
`CausalSpace.HasActiveCausalEffectSigma`. -/
theorem hasActiveCausalEffectGiven_empty_iff (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    HasActiveCausalEffectGiven C U mF ∅ ↔ C.HasActiveCausalEffectSigma U mF := by
  simp only [hasActiveCausalEffectGiven_iff, CausalSpace.hasActiveCausalEffectSigma_iff,
    hasActiveCausalEffectGivenEvent_empty_iff]

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasDormantCausalEffectGivenEvent` to
`CausalSpace.HasDormantCausalEffect`. -/
@[simp]
theorem hasDormantCausalEffectGivenEvent_empty_iff (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} :
    HasDormantCausalEffectGivenEvent C U A ∅ ↔ C.HasDormantCausalEffect U A := by
  simp only [hasDormantCausalEffectGivenEvent_def, CausalSpace.hasDormantCausalEffect_iff,
    hasNoCausalEffectGivenEvent_empty_iff, hasActiveCausalEffectGivenEvent_empty_iff]

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasDormantCausalEffectGiven` to
`CausalSpace.HasDormantCausalEffectSigma`. -/
@[simp]
theorem hasDormantCausalEffectGiven_empty_iff (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    HasDormantCausalEffectGiven C U mF ∅ ↔ C.HasDormantCausalEffectSigma U mF := by
  rw [hasDormantCausalEffectGiven_def, CausalSpace.hasDormantCausalEffectSigma_iff_neither]
  simp only [hasActiveCausalEffectGiven_empty_iff, hasDormantCausalEffectGivenEvent_empty_iff,
    CausalSpace.hasDormantCausalEffect_iff, CausalSpace.hasNoCausalEffectSigma_iff,
    CausalSpace.hasActiveCausalEffectSigma_iff]
  refine ⟨fun ⟨hnact, A, hAm, hno, _⟩ ↦ ⟨fun hnoSig ↦ hno (hnoSig hAm), hnact⟩,
    fun ⟨hnoSig, hnact⟩ ↦ ?_⟩
  push Not at hnoSig
  obtain ⟨A, hAm, hno⟩ := hnoSig
  exact ⟨hnact, A, hAm, hno, fun hact ↦ hnact ⟨A, hAm, hact⟩⟩

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasCausalEffectGivenEvent` to
`HasCausalEffectOnEvent`. -/
@[simp]
theorem hasCausalEffectGivenEvent_empty_iff (C : CausalSpace E) {U : Set T}
    {A : Set (∀ t, E t)} :
    HasCausalEffectGivenEvent C U A ∅ ↔ HasCausalEffectOnEvent C U A := by
  simp only [hasCausalEffectGivenEvent_def, hasCausalEffectOnEvent_def,
    hasActiveCausalEffectGivenEvent_empty_iff, hasDormantCausalEffectGivenEvent_empty_iff]

/-- Remark B.5(c): conditioning on $V = \emptyset$ reduces `HasCausalEffectGiven` to
`HasCausalEffect`. -/
@[simp]
theorem hasCausalEffectGiven_empty_iff (C : CausalSpace E) {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} :
    HasCausalEffectGiven C U mF ∅ ↔ HasCausalEffect C U mF := by
  simp only [hasCausalEffectGiven_def, hasCausalEffect_def,
    hasActiveCausalEffectGiven_empty_iff, hasDormantCausalEffectGiven_empty_iff]

/-- Remark B.5(d): if $\mathscr{H}_U$ has no causal effect on $A$, then for every
$V \subseteq T$, $\mathscr{H}_U$ has no causal effect on $A$ given $\mathscr{H}_V$. -/
theorem hasNoCausalEffect_to_given {C : CausalSpace E} {U : Set T} {A : Set (∀ t, E t)}
    (h : C.HasNoCausalEffect U A) (V : Set T) :
    HasNoCausalEffectGivenEvent C U A V := by
  have hUV : C.HasNoCausalEffect (U \ V) A := hasNoCausalEffect_anti sdiff_subset h
  rw [hasNoCausalEffectGivenEvent_iff]
  exact fun S ω ↦ hUV (S ∪ V) ω

/-- Remark B.5(d): if $\mathscr{H}_U$ has no causal effect on $\mathscr{F}$, then for every
$V \subseteq T$, $\mathscr{H}_U$ has no causal effect on $\mathscr{F}$ given $\mathscr{H}_V$. -/
theorem hasNoCausalEffectSigma_to_given {C : CausalSpace E} {U : Set T}
    {mF : MeasurableSpace (∀ t, E t)} (h : C.HasNoCausalEffectSigma U mF) (V : Set T) :
    HasNoCausalEffectGiven C U mF V := by
  rw [hasNoCausalEffectGiven_iff]
  exact fun _ hA ↦ hasNoCausalEffect_to_given (h hA) V

end ConditionalCausalEffect

/-! ### 4. Remark B.5(d) Screening-Off Witness -/

/-- Concrete three-coordinate chain ($X_0 \to X_1 \to X_2$) in which $\mathscr{H}_{\{0\}}$ has an
active causal effect on $A = \{\omega \mid \omega_2 = \mathrm{true}\}$, yet $\mathscr{H}_{\{0\}}$
has no causal effect on $A$ given the mediator $\mathscr{H}_{\{1\}}$. -/
theorem exists_hasActiveCausalEffect_and_hasNoCausalEffectGivenEvent :
    ∃ (C : CausalSpace (fun _ : Fin 3 ↦ Bool)) (A : Set (Fin 3 → Bool)),
      MeasurableSet A ∧
      C.HasActiveCausalEffect {0} A ∧
      HasNoCausalEffectGivenEvent C {0} A {1} := by
  classical
  let propMap : Set (Fin 3) → (Fin 3 → Bool) → Fin 3 → Bool := fun S ω ↦
    let x₀ := if (0 : Fin 3) ∈ S then ω 0 else false
    let x₁ := if (1 : Fin 3) ∈ S then ω 1 else x₀
    let x₂ := if (2 : Fin 3) ∈ S then ω 2 else x₁
    ![x₀, x₁, x₂]
  have hmeas_prop : ∀ S, Measurable[cylinderEvents (X := fun _ : Fin 3 ↦ Bool) S,
      MeasurableSpace.pi] (propMap S) := by
    intro S
    let _ : MeasurableSpace (Fin 3 → Bool) := cylinderEvents (X := fun _ : Fin 3 ↦ Bool) S
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · dsimp [propMap]
      split_ifs with h0
      · exact measurable_cylinderEvent_apply h0
      · exact measurable_const
    · dsimp [propMap]
      split_ifs with h1 h0
      · exact measurable_cylinderEvent_apply h1
      · exact measurable_cylinderEvent_apply h0
      · exact measurable_const
    · dsimp [propMap]
      split_ifs with h2 h1 h0
      · exact measurable_cylinderEvent_apply h2
      · exact measurable_cylinderEvent_apply h1
      · exact measurable_cylinderEvent_apply h0
      · exact measurable_const
  let C : CausalSpace (fun _ : Fin 3 ↦ Bool) :=
    { obs := Measure.dirac (fun _ ↦ false)
      kernel := fun S ↦ @Kernel.deterministic (Fin 3 → Bool) (Fin 3 → Bool)
        (cylinderEvents S) MeasurableSpace.pi (propMap S) (hmeas_prop S)
      isMarkovKernel_kernel := fun S ↦
        @Kernel.isMarkovKernel_deterministic (Fin 3 → Bool) (Fin 3 → Bool)
          (cylinderEvents S) MeasurableSpace.pi _ _
      kernel_empty := fun ω ↦ by
        rw [Kernel.deterministic_apply]
        have hp : propMap ∅ ω = fun _ ↦ false := by ext i; fin_cases i <;> simp [propMap]
        rw [hp]
      kernel_inter_eq_indicator_mul := fun S ω {D B} hD hB ↦ by
        rw [Kernel.deterministic_apply,
          Measure.dirac_apply' _ ((cylinderEvents_le_pi D hD).inter hB),
          Measure.dirac_apply' _ hB]
        have hmem : (propMap S ω ∈ D) ↔ (ω ∈ D) := by
          refine mem_of_measurableSet_cylinderEvents hD fun i hi ↦ ?_
          fin_cases i
          · have h0 : (0 : Fin 3) ∈ S := hi; simp [propMap, h0]
          · have h1 : (1 : Fin 3) ∈ S := hi; simp [propMap, h1]
          · have h2 : (2 : Fin 3) ∈ S := hi; simp [propMap, h2]
        by_cases hω : ω ∈ D
        · have hp : propMap S ω ∈ D := hmem.mpr hω
          simp only [indicator_of_mem hω, Pi.one_apply, one_mul]
          by_cases hpB : propMap S ω ∈ B
          · have hpDB : propMap S ω ∈ D ∩ B := ⟨hp, hpB⟩
            rw [indicator_of_mem hpDB, indicator_of_mem hpB]
          · have hpDB : propMap S ω ∉ D ∩ B := fun h ↦ hpB h.2
            rw [indicator_of_notMem hpDB, indicator_of_notMem hpB]
        · have hp : propMap S ω ∉ D := mt hmem.mp hω
          have hpDB : propMap S ω ∉ D ∩ B := fun h ↦ hp h.1
          rw [indicator_of_notMem hω, indicator_of_notMem hpDB, zero_mul] }
  let A : Set (Fin 3 → Bool) := (fun ω : Fin 3 → Bool ↦ ω 2) ⁻¹' {true}
  have hA : MeasurableSet A := measurable_pi_apply (2 : Fin 3) (measurableSet_singleton true)
  refine ⟨C, A, hA, ?_, ?_⟩
  · rw [CausalSpace.hasActiveCausalEffect_iff]
    refine ⟨fun _ ↦ true, ?_⟩
    simp only [C, Kernel.deterministic_apply, Measure.dirac_apply' _ hA, A]
    simp [propMap]
  · rw [hasNoCausalEffectGivenEvent_iff]
    intro S ω
    simp only [C, Kernel.deterministic_apply]
    have heq : propMap (S ∪ {1}) ω 2 = propMap ((S ∪ {1}) \ ({0} \ {1})) ω 2 := by
      have h1L : (1 : Fin 3) ∈ S ∪ {1} := mem_union_right _ (mem_singleton 1)
      have h1R : (1 : Fin 3) ∈ (S ∪ {1}) \ ({0} \ {1}) := ⟨h1L, by simp⟩
      have h2 : ((2 : Fin 3) ∈ S ∪ {1}) ↔ ((2 : Fin 3) ∈ (S ∪ {1}) \ ({0} \ {1})) := by simp
      dsimp [propMap]
      simp only [h1L, h1R, ite_true]
      by_cases h2S : (2 : Fin 3) ∈ S ∪ {1}
      · have h2R : (2 : Fin 3) ∈ (S ∪ {1}) \ ({0} \ {1}) := h2.mp h2S
        simp only [h2S, h2R, ite_true]
      · have h2R : (2 : Fin 3) ∉ (S ∪ {1}) \ ({0} \ {1}) := mt h2.mpr h2S
        simp only [h2S, h2R, ite_false]
    by_cases hA1 : propMap (S ∪ {1}) ω 2 = true
    · have hm1 : propMap (S ∪ {1}) ω ∈ A := hA1
      have hm2 : propMap ((S ∪ {1}) \ ({0} \ {1})) ω ∈ A := by
        change propMap ((S ∪ {1}) \ ({0} \ {1})) ω 2 = true
        rwa [← heq]
      rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
        indicator_of_mem hm1, indicator_of_mem hm2]
      rfl
    · have hm1 : propMap (S ∪ {1}) ω ∉ A := hA1
      have hm2 : propMap ((S ∪ {1}) \ ({0} \ {1})) ω ∉ A := by
        change propMap ((S ∪ {1}) \ ({0} \ {1})) ω 2 ≠ true
        rwa [← heq]
      rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
        indicator_of_notMem hm1, indicator_of_notMem hm2]

end Papers.arxiv_2305_17139
