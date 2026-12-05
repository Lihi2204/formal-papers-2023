module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Mathlib.Data.Set.Defs
import Mathlib.Logic.Relation

/-!
# Barbed Reduction Systems and Weak Barbed Bisimulation

This module formalizes barbed reduction systems and weak barbed bisimulation (`≈̇`,
`WeakBarbedBisimilar`) following Sangiorgi and Walker (*The π-Calculus: A Theory of Mobile
Processes*) as used in Sections 5 and 7 of Meredith, Goertzel, Warrell, and Vandervorst,
"Meta-MeTTa: an operational semantics for MeTTa" (`arXiv:2305.17218`).

## Main definitions

- `SilentLabel`: single silent reduction label implementing `Cslib.HasTau`.
- `BarbedSystem`: a `Cslib.LTS` over `SilentLabel` equipped with an immediate barb predicate.
- `BarbedSystem.WeakStep` / `BarbedSystem.WeakBarb`: reflexive-transitive silent reduction `⇒`
  (via `Cslib.LTS.τSTr`) and weak barb `⇓`.
- `IsWeakBarbedBisimulation` / `WeakBarbedBisimilar` / `HomWeakBarbedBisimilar`: heterogeneous
  and homogeneous weak barbed bisimulation and bisimilarity.

## Main results

- `WeakBarbedBisimilar.symm`, `WeakBarbedBisimilar.trans`, `HomWeakBarbedBisimilar.equivalence`:
  weak barbed bisimilarity is symmetric, transitive, and an equivalence on any barbed system.
- `weakBarbedBisimilar_iff_of_bridge`: if every state `s` is weakly barbed bisimilar to its
  compiled image `compile s`, then `s₁ ≈̇ s₂ ↔ compile s₁ ≈̇ compile s₂`.
- `isWeakBarbedBisimulation_of_protocol`: general commit-protocol construction for heterogeneous
  weak barbed bisimulation when each source step compiles to a terminating, barb-subsumed
  multi-step target protocol.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w

/-- Single silent transition label for reduction systems represented via `Cslib.LTS`. -/
inductive SilentLabel : Type where
  | tau : SilentLabel
  deriving DecidableEq

instance instHasTauSilentLabel : Cslib.HasTau SilentLabel where
  τ := .tau

/-- A barbed reduction system consists of a one-step silent reduction `Cslib.LTS` together with
an observation set (`barbSet`) assigning observable barbs to states. -/
@[ext]
structure BarbedSystem (State : Type u) (Barb : Type v) where
  /-- One-step silent transition system. -/
  lts : Cslib.LTS State SilentLabel
  /-- Set of immediate `(state, barb)` observation pairs `s ↓ μ`. -/
  barbSet : Set (State × Barb)

namespace BarbedSystem

variable {State : Type u} {Barb : Type v}

/-- Immediate barb predicate `s ↓ μ`. -/
@[expose]
def barb (sys : BarbedSystem State Barb) (s : State) (μ : Barb) : Prop :=
  (s, μ) ∈ sys.barbSet

/-- Build a `BarbedSystem` directly from a binary reduction relation and a barb predicate. -/
@[expose]
def ofStep (step : State → State → Prop) (barb : State → Barb → Prop) :
    BarbedSystem State Barb where
  lts := { Tr := fun s _ s' ↦ step s s' }
  barbSet := { p | barb p.1 p.2 }

/-- One-step silent reduction `s → s'`. -/
@[expose]
def Step (sys : BarbedSystem State Barb) (s s' : State) : Prop :=
  sys.lts.Tr s .tau s'

/-- Reflexive-transitive silent reduction `s ⇒ s'`, reusing `Cslib.LTS.τSTr`. -/
@[expose]
def WeakStep (sys : BarbedSystem State Barb) (s s' : State) : Prop :=
  sys.lts.τSTr s s'

/-- Weak barb `s ⇓ μ`: `s` can silently reduce to a state exhibiting immediate barb `μ`. -/
@[expose]
def WeakBarb (sys : BarbedSystem State Barb) (s : State) (μ : Barb) : Prop :=
  ∃ s', sys.WeakStep s s' ∧ sys.barb s' μ

@[simp]
theorem step_ofStep_iff {step : State → State → Prop} {barb : State → Barb → Prop}
    {s s' : State} :
    (ofStep step barb).Step s s' ↔ step s s' :=
  Iff.rfl

@[simp]
theorem barb_ofStep_iff {step : State → State → Prop} {barb : State → Barb → Prop}
    {s : State} {μ : Barb} :
    (ofStep step barb).barb s μ ↔ barb s μ :=
  Iff.rfl

theorem weakStep_iff_reflTransGen (sys : BarbedSystem State Barb) {s s' : State} :
    sys.WeakStep s s' ↔ Relation.ReflTransGen sys.Step s s' :=
  Iff.rfl

theorem weakStep_refl (sys : BarbedSystem State Barb) (s : State) : sys.WeakStep s s :=
  Relation.ReflTransGen.refl

theorem weakStep_single {sys : BarbedSystem State Barb} {s s' : State} (h : sys.Step s s') :
    sys.WeakStep s s' :=
  Relation.ReflTransGen.single h

theorem weakStep_trans {sys : BarbedSystem State Barb} {s₁ s₂ s₃ : State}
    (h₁ : sys.WeakStep s₁ s₂) (h₂ : sys.WeakStep s₂ s₃) : sys.WeakStep s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem weakBarb_of_barb {sys : BarbedSystem State Barb} {s : State} {μ : Barb}
    (h : sys.barb s μ) : sys.WeakBarb s μ :=
  ⟨s, sys.weakStep_refl s, h⟩

theorem weakBarb_of_weakStep {sys : BarbedSystem State Barb} {s s' : State} {μ : Barb}
    (hstep : sys.WeakStep s s') (hbarb : sys.WeakBarb s' μ) : sys.WeakBarb s μ := by
  obtain ⟨s'', hstep', hb⟩ := hbarb
  exact ⟨s'', sys.weakStep_trans hstep hstep', hb⟩

end BarbedSystem

section Bisimulation

variable {State₁ : Type u} {State₂ : Type v} {State₃ : Type w} {Barb : Type*}

/-- A relation `R` between two barbed reduction systems over the same barb domain is a
(heterogeneous) weak barbed bisimulation if related states match each other's immediate barbs
weakly and simulate each other's single reductions via weak reductions. -/
structure IsWeakBarbedBisimulation
    (sys₁ : BarbedSystem State₁ Barb) (sys₂ : BarbedSystem State₂ Barb)
    (R : State₁ → State₂ → Prop) : Prop where
  /-- Forward barb preservation: `s₁ ↓ μ → s₂ ⇓ μ`. -/
  barb_fwd : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ μ, sys₁.barb s₁ μ → sys₂.WeakBarb s₂ μ
  /-- Backward barb preservation: `s₂ ↓ μ → s₁ ⇓ μ`. -/
  barb_bwd : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ μ, sys₂.barb s₂ μ → sys₁.WeakBarb s₁ μ
  /-- Forward reduction simulation: `s₁ → s₁' → ∃ s₂', s₂ ⇒ s₂' ∧ R s₁' s₂'`. -/
  step_fwd : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ s₁', sys₁.Step s₁ s₁' →
    ∃ s₂', sys₂.WeakStep s₂ s₂' ∧ R s₁' s₂'
  /-- Backward reduction simulation: `s₂ → s₂' → ∃ s₁', s₁ ⇒ s₁' ∧ R s₁' s₂'`. -/
  step_bwd : ∀ ⦃s₁ s₂⦄, R s₁ s₂ → ∀ s₂', sys₂.Step s₂ s₂' →
    ∃ s₁', sys₁.WeakStep s₁ s₁' ∧ R s₁' s₂'

/-- Two states across barbed reduction systems are weakly barbed bisimilar (`s₁ ≈̇ s₂`) if they
are related by some weak barbed bisimulation. -/
@[expose]
def WeakBarbedBisimilar
    (sys₁ : BarbedSystem State₁ Barb) (sys₂ : BarbedSystem State₂ Barb)
    (s₁ : State₁) (s₂ : State₂) : Prop :=
  ∃ R : State₁ → State₂ → Prop, R s₁ s₂ ∧ IsWeakBarbedBisimulation sys₁ sys₂ R

/-- Homogeneous weak barbed bisimilarity on a single barbed reduction system. -/
abbrev HomWeakBarbedBisimilar (sys : BarbedSystem State₁ Barb) : State₁ → State₁ → Prop :=
  WeakBarbedBisimilar sys sys

theorem IsWeakBarbedBisimulation.weakStep_fwd
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {R : State₁ → State₂ → Prop} (hR : IsWeakBarbedBisimulation sys₁ sys₂ R)
    {s₁ s₁' : State₁} {s₂ : State₂} (hr : R s₁ s₂) (hstep : sys₁.WeakStep s₁ s₁') :
    ∃ s₂', sys₂.WeakStep s₂ s₂' ∧ R s₁' s₂' := by
  induction hstep with
  | refl => exact ⟨s₂, sys₂.weakStep_refl s₂, hr⟩
  | tail _ hlast ih =>
    obtain ⟨s₂', hreach, hr'⟩ := ih
    obtain ⟨s₂'', hreach', hr''⟩ := hR.step_fwd hr' _ hlast
    exact ⟨s₂'', sys₂.weakStep_trans hreach hreach', hr''⟩

theorem IsWeakBarbedBisimulation.weakStep_bwd
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {R : State₁ → State₂ → Prop} (hR : IsWeakBarbedBisimulation sys₁ sys₂ R)
    {s₁ : State₁} {s₂ s₂' : State₂} (hr : R s₁ s₂) (hstep : sys₂.WeakStep s₂ s₂') :
    ∃ s₁', sys₁.WeakStep s₁ s₁' ∧ R s₁' s₂' := by
  induction hstep with
  | refl => exact ⟨s₁, sys₁.weakStep_refl s₁, hr⟩
  | tail _ hlast ih =>
    obtain ⟨s₁', hreach, hr'⟩ := ih
    obtain ⟨s₁'', hreach', hr''⟩ := hR.step_bwd hr' _ hlast
    exact ⟨s₁'', sys₁.weakStep_trans hreach hreach', hr''⟩

theorem IsWeakBarbedBisimulation.weakBarb_iff
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {R : State₁ → State₂ → Prop} (hR : IsWeakBarbedBisimulation sys₁ sys₂ R)
    {s₁ : State₁} {s₂ : State₂} (hr : R s₁ s₂) (μ : Barb) :
    sys₁.WeakBarb s₁ μ ↔ sys₂.WeakBarb s₂ μ := by
  constructor
  · rintro ⟨s₁', hreach, hbarb⟩
    obtain ⟨s₂', hreach₂, hr'⟩ := hR.weakStep_fwd hr hreach
    exact sys₂.weakBarb_of_weakStep hreach₂ (hR.barb_fwd hr' μ hbarb)
  · rintro ⟨s₂', hreach, hbarb⟩
    obtain ⟨s₁', hreach₁, hr'⟩ := hR.weakStep_bwd hr hreach
    exact sys₁.weakBarb_of_weakStep hreach₁ (hR.barb_bwd hr' μ hbarb)

theorem IsWeakBarbedBisimulation.eq (sys : BarbedSystem State₁ Barb) :
    IsWeakBarbedBisimulation sys sys Eq where
  barb_fwd := by rintro _ _ rfl μ h; exact sys.weakBarb_of_barb h
  barb_bwd := by rintro _ _ rfl μ h; exact sys.weakBarb_of_barb h
  step_fwd := by rintro _ _ rfl s' h; exact ⟨s', sys.weakStep_single h, rfl⟩
  step_bwd := by rintro _ _ rfl s' h; exact ⟨s', sys.weakStep_single h, rfl⟩

theorem IsWeakBarbedBisimulation.flip
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {R : State₁ → State₂ → Prop} (hR : IsWeakBarbedBisimulation sys₁ sys₂ R) :
    IsWeakBarbedBisimulation sys₂ sys₁ (fun s₂ s₁ ↦ R s₁ s₂) where
  barb_fwd := fun _ _ hr μ h ↦ hR.barb_bwd hr μ h
  barb_bwd := fun _ _ hr μ h ↦ hR.barb_fwd hr μ h
  step_fwd := fun _ _ hr s₂' h ↦ hR.step_bwd hr s₂' h
  step_bwd := fun _ _ hr s₁' h ↦ hR.step_fwd hr s₁' h

theorem IsWeakBarbedBisimulation.comp
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {sys₃ : BarbedSystem State₃ Barb}
    {R₁ : State₁ → State₂ → Prop} {R₂ : State₂ → State₃ → Prop}
    (h₁ : IsWeakBarbedBisimulation sys₁ sys₂ R₁)
    (h₂ : IsWeakBarbedBisimulation sys₂ sys₃ R₂) :
    IsWeakBarbedBisimulation sys₁ sys₃ (Relation.Comp R₁ R₂) where
  barb_fwd := by
    rintro s₁ s₃ ⟨s₂, hr₁, hr₂⟩ μ hb
    exact (h₂.weakBarb_iff hr₂ μ).mp (h₁.barb_fwd hr₁ μ hb)
  barb_bwd := by
    rintro s₁ s₃ ⟨s₂, hr₁, hr₂⟩ μ hb
    exact (h₁.weakBarb_iff hr₁ μ).mpr (h₂.barb_bwd hr₂ μ hb)
  step_fwd := by
    rintro s₁ s₃ ⟨s₂, hr₁, hr₂⟩ s₁' hstep
    obtain ⟨s₂', hreach₂, hr₁'⟩ := h₁.step_fwd hr₁ s₁' hstep
    obtain ⟨s₃', hreach₃, hr₂'⟩ := h₂.weakStep_fwd hr₂ hreach₂
    exact ⟨s₃', hreach₃, s₂', hr₁', hr₂'⟩
  step_bwd := by
    rintro s₁ s₃ ⟨s₂, hr₁, hr₂⟩ s₃' hstep
    obtain ⟨s₂', hreach₂, hr₂'⟩ := h₂.step_bwd hr₂ s₃' hstep
    obtain ⟨s₁', hreach₁, hr₁'⟩ := h₁.weakStep_bwd hr₁ hreach₂
    exact ⟨s₁', hreach₁, s₂', hr₁', hr₂'⟩

/-- Homogeneous weak barbed bisimilarity is reflexive. -/
theorem HomWeakBarbedBisimilar.refl (sys : BarbedSystem State₁ Barb) (s : State₁) :
    HomWeakBarbedBisimilar sys s s :=
  ⟨Eq, rfl, IsWeakBarbedBisimulation.eq sys⟩

/-- Heterogeneous weak barbed bisimilarity is symmetric. -/
theorem WeakBarbedBisimilar.symm
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {s₁ : State₁} {s₂ : State₂} (h : WeakBarbedBisimilar sys₁ sys₂ s₁ s₂) :
    WeakBarbedBisimilar sys₂ sys₁ s₂ s₁ := by
  obtain ⟨R, hr, hR⟩ := h
  exact ⟨fun b a ↦ R a b, hr, hR.flip⟩

/-- Heterogeneous weak barbed bisimilarity is transitive. -/
theorem WeakBarbedBisimilar.trans
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {sys₃ : BarbedSystem State₃ Barb}
    {s₁ : State₁} {s₂ : State₂} {s₃ : State₃}
    (h₁ : WeakBarbedBisimilar sys₁ sys₂ s₁ s₂)
    (h₂ : WeakBarbedBisimilar sys₂ sys₃ s₂ s₃) :
    WeakBarbedBisimilar sys₁ sys₃ s₁ s₃ := by
  obtain ⟨R₁, hr₁, hR₁⟩ := h₁
  obtain ⟨R₂, hr₂, hR₂⟩ := h₂
  exact ⟨Relation.Comp R₁ R₂, ⟨s₂, hr₁, hr₂⟩, hR₁.comp hR₂⟩

/-- Weakly barbed bisimilar states exhibit the exact same weak barbs. -/
theorem WeakBarbedBisimilar.weakBarb_iff
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    {s₁ : State₁} {s₂ : State₂} (h : WeakBarbedBisimilar sys₁ sys₂ s₁ s₂) (μ : Barb) :
    sys₁.WeakBarb s₁ μ ↔ sys₂.WeakBarb s₂ μ := by
  obtain ⟨R, hr, hR⟩ := h
  exact hR.weakBarb_iff hr μ

/-- Homogeneous weak barbed bisimilarity is an equivalence relation. -/
theorem HomWeakBarbedBisimilar.equivalence (sys : BarbedSystem State₁ Barb) :
    Equivalence (HomWeakBarbedBisimilar sys) where
  refl := HomWeakBarbedBisimilar.refl sys
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Compilation-correctness bridge theorem (cf. proof sketch of Theorems 1 and 2 in
`arXiv:2305.17218`): whenever every source state `s` is weakly barbed bisimilar to its compiled
target `compile s`, source bisimilarity coincides with target bisimilarity. -/
theorem weakBarbedBisimilar_iff_of_bridge
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    (compile : State₁ → State₂)
    (hbridge : ∀ s, WeakBarbedBisimilar sys₁ sys₂ s (compile s))
    (s₁ s₂ : State₁) :
    HomWeakBarbedBisimilar sys₁ s₁ s₂ ↔
      HomWeakBarbedBisimilar sys₂ (compile s₁) (compile s₂) := by
  constructor
  · intro h
    exact (hbridge s₁).symm.trans (h.trans (hbridge s₂))
  · intro h
    exact (hbridge s₁).trans (h.trans (hbridge s₂).symm)

/-- General multi-step commit-protocol bisimulation theorem: if `Ready s p` holds for compiled
states (and their silent unfoldings) and `Proto s p` holds for intermediate protocol states
heading to `compile s`, then `fun s p ↦ Ready s p ∨ Proto s p` is a heterogeneous weak barbed
bisimulation. -/
theorem isWeakBarbedBisimulation_of_protocol
    {sys₁ : BarbedSystem State₁ Barb} {sys₂ : BarbedSystem State₂ Barb}
    (compile : State₁ → State₂)
    (Ready Proto : State₁ → State₂ → Prop)
    (hcompile_ready : ∀ s, Ready s (compile s))
    (hcompile_barb : ∀ s μ, sys₁.barb s μ ↔ sys₂.barb (compile s) μ)
    (hready_barb : ∀ ⦃s p⦄, Ready s p → ∀ μ, sys₁.barb s μ ↔ sys₂.barb p μ)
    (hready_sim_fwd : ∀ ⦃s p s'⦄, Ready s p → sys₁.Step s s' →
      sys₂.WeakStep p (compile s'))
    (hready_sim_bwd : ∀ ⦃s p p'⦄, Ready s p → sys₂.Step p p' →
      Ready s p' ∨ ∃ s', sys₁.Step s s' ∧ (Ready s' p' ∨ Proto s' p'))
    (hproto_barb : ∀ ⦃s p⦄, Proto s p → ∀ μ, sys₂.barb p μ → sys₁.barb s μ)
    (hproto_reach : ∀ ⦃s p⦄, Proto s p → sys₂.WeakStep p (compile s))
    (hproto_step : ∀ ⦃s p p'⦄, Proto s p → sys₂.Step p p' →
      Ready s p' ∨ Proto s p') :
    IsWeakBarbedBisimulation sys₁ sys₂ (fun s p ↦ Ready s p ∨ Proto s p) where
  barb_fwd := by
    rintro s p (hR | hP) μ hμ
    · exact sys₂.weakBarb_of_barb ((hready_barb hR μ).mp hμ)
    · exact ⟨compile s, hproto_reach hP, (hcompile_barb s μ).mp hμ⟩
  barb_bwd := by
    rintro s p (hR | hP) μ hμ
    · exact sys₁.weakBarb_of_barb ((hready_barb hR μ).mpr hμ)
    · exact sys₁.weakBarb_of_barb (hproto_barb hP μ hμ)
  step_fwd := by
    rintro s p (hR | hP) s' hstep
    · exact ⟨compile s', hready_sim_fwd hR hstep, Or.inl (hcompile_ready s')⟩
    · have h1 := hproto_reach hP
      have h2 := hready_sim_fwd (hcompile_ready s) hstep
      exact ⟨compile s', sys₂.weakStep_trans h1 h2, Or.inl (hcompile_ready s')⟩
  step_bwd := by
    rintro s p (hR | hP) p' hstep
    · rcases hready_sim_bwd hR hstep with hR' | ⟨s', hs', hRP'⟩
      · exact ⟨s, sys₁.weakStep_refl s, Or.inl hR'⟩
      · exact ⟨s', sys₁.weakStep_single hs', hRP'⟩
    · exact ⟨s, sys₁.weakStep_refl s, hproto_step hP hstep⟩

end Bisimulation

end Papers.arxiv_2305_17218
