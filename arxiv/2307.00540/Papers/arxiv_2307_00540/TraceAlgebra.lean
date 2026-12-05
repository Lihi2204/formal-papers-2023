module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josu Oca, Montserrat Hermo, Alexander
   Bolotov, "A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems",
   arXiv:2307.00540, https://arxiv.org/abs/2307.00540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00540.LTL
public import Mathlib.Order.SetNotation
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Trace Projection, Relational Join, and Independent Variable Sets

This module formalizes trace projection, set-of-traces projection, relational join, and variable
independence from Section 2 of Oca, Hermo, and Bolotov (`arXiv:2307.00540`), together with the
Boolean-algebra structure of independent variable sets.

## Main definitions

- `Papers.arxiv_2307_00540.traceProj`: Projection `α ↾ W` of a trace onto system variables `W`
  (Definition 6, `def:p-res`).
- `Papers.arxiv_2307_00540.traceSetProj`: Projection `T ↾ W` of a set of traces
  (Definition 7, `def:model_p`).
- `Papers.arxiv_2307_00540.IsTraceOver`, `IsTraceSetOver`, `traceJoin`: Relational join
  `T₁ ⋈ T₂` over `ℰ ∪ W₁ ∪ W₂` (Definition 8, `def:model-c`).
- `Papers.arxiv_2307_00540.IsIndependent`, `IsDependent`: Independence of a system variable set
  `W` in `φ` (Definition 9, `def:model-ind`).
- `Papers.arxiv_2307_00540.IsCertifiedDependent`: Certified dependence of `W` on `z` in `φ`
  (Definition 11, `def:model-var-ind`).
- `Papers.arxiv_2307_00540.IsInseparable`, `IsAtomicSubset`: Minimality predicates used in
  Theorem 1.

## Main results

- `Papers.arxiv_2307_00540.traceSetProj_models_eq_iUnion`: Lemma 1 (`lem:correctone`).
- `Papers.arxiv_2307_00540.traceJoin_models_eq_iUnion`: Remark 2 (`lem:correcttwo`).
- `Papers.arxiv_2307_00540.traceJoin_comm`, `traceJoin_assoc`, `traceJoin_mono_left`,
  `traceJoin_idemp_left`, `traceJoin_proj_self`, `traceSetProj_union_subset_traceJoin`,
  `traceSetProj_traceJoin`: Properties `(a)`–`(d)` of projection and join.
- `Papers.arxiv_2307_00540.isIndependent_iff_forall_disjoint_join`: Lemma 5 (`lem:cero`).
- `Papers.arxiv_2307_00540.isIndependent_inter`, `isIndependent_compl`, `isIndependent_union`:
  Independent variable sets form a Boolean algebra.
-/

public section

namespace Papers.arxiv_2307_00540

universe u v

variable {E : Type u} {S : Type v}

/-- State-level projection onto environment variables and system variables in `W`. -/
def stateProj (W : Set S) (s : Set (E ⊕ S)) : Set (E ⊕ S) :=
  {v ∈ s | ∀ y : S, v = Sum.inr y → y ∈ W}

@[simp]
theorem mem_stateProj_inl_iff (W : Set S) (s : Set (E ⊕ S)) (e : E) :
    Sum.inl e ∈ stateProj W s ↔ Sum.inl e ∈ s := by
  simp [stateProj]

@[simp]
theorem mem_stateProj_inr_iff (W : Set S) (s : Set (E ⊕ S)) (y : S) :
    Sum.inr y ∈ stateProj W s ↔ Sum.inr y ∈ s ∧ y ∈ W := by
  simp [stateProj]

/-- Projection `α ↾ W` of a trace `α` over `W ⊆ 𝒮`: for every `i ≥ 0`,
`(α ↾ W)_i = ℰ(α_i) ∪ (𝒮(α_i) ∩ W)` (Definition 6, `def:p-res`). -/
def traceProj (W : Set S) (α : SystemTrace E S) : SystemTrace E S :=
  α.map (stateProj W)

@[simp]
theorem mem_traceProj_inl_iff (W : Set S) (α : SystemTrace E S) (i : ℕ) (e : E) :
    Sum.inl e ∈ traceProj W α i ↔ Sum.inl e ∈ α i := by
  simp [traceProj, Cslib.ωSequence.get_map]

@[simp]
theorem mem_traceProj_inr_iff (W : Set S) (α : SystemTrace E S) (i : ℕ) (y : S) :
    Sum.inr y ∈ traceProj W α i ↔ Sum.inr y ∈ α i ∧ y ∈ W := by
  simp [traceProj, Cslib.ωSequence.get_map]

@[simp]
theorem envPlayOf_traceProj (W : Set S) (α : SystemTrace E S) :
    envPlayOf (traceProj W α) = envPlayOf α := by
  apply Cslib.ωSequence.ext
  intro i
  ext e
  simp

@[simp]
theorem traceProj_univ (α : SystemTrace E S) : traceProj Set.univ α = α := by
  apply Cslib.ωSequence.ext
  intro i
  ext v
  cases v <;> simp

@[simp]
theorem traceProj_traceProj (W₁ W₂ : Set S) (α : SystemTrace E S) :
    traceProj W₂ (traceProj W₁ α) = traceProj (W₁ ∩ W₂) α := by
  apply Cslib.ωSequence.ext
  intro i
  ext v
  cases v <;> simp [and_assoc]

theorem traceProj_traceProj_of_subset {W₁ W₂ : Set S} (h : W₂ ⊆ W₁) (α : SystemTrace E S) :
    traceProj W₂ (traceProj W₁ α) = traceProj W₂ α := by
  rw [traceProj_traceProj, Set.inter_eq_right.mpr h]

/-- Projection `T ↾ W = {α ↾ W : α ∈ T}` of a set of traces over `W ⊆ 𝒮`
(Definition 7, `def:model_p`). -/
def traceSetProj (W : Set S) (T : Set (SystemTrace E S)) : Set (SystemTrace E S) :=
  traceProj W '' T

theorem mem_traceSetProj_iff {W : Set S} {T : Set (SystemTrace E S)} {β : SystemTrace E S} :
    β ∈ traceSetProj W T ↔ ∃ α ∈ T, traceProj W α = β := by rfl

@[simp]
theorem traceSetProj_univ (T : Set (SystemTrace E S)) : traceSetProj Set.univ T = T := by
  ext α
  simp [mem_traceSetProj_iff]

theorem traceSetProj_traceSetProj (W₁ W₂ : Set S) (T : Set (SystemTrace E S)) :
    traceSetProj W₂ (traceSetProj W₁ T) = traceSetProj (W₁ ∩ W₂) T := by
  ext β
  simp only [mem_traceSetProj_iff]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, (traceProj_traceProj W₁ W₂ α).symm⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨traceProj W₁ α, ⟨α, hα, rfl⟩, traceProj_traceProj W₁ W₂ α⟩

theorem traceSetProj_traceSetProj_of_subset {W₁ W₂ : Set S} (h : W₂ ⊆ W₁)
    (T : Set (SystemTrace E S)) :
    traceSetProj W₂ (traceSetProj W₁ T) = traceSetProj W₂ T := by
  rw [traceSetProj_traceSetProj, Set.inter_eq_right.mpr h]

theorem traceSetProj_mono {W : Set S} {T₁ T₂ : Set (SystemTrace E S)} (h : T₁ ⊆ T₂) :
    traceSetProj W T₁ ⊆ traceSetProj W T₂ :=
  Set.image_mono h

/-- Lemma 1 (`lem:correctone`):
`Σ_φ ↾ W = ⋃_{E ∈ (2^ℰ)^ω} (Σ^E_φ ↾ W)`. -/
theorem traceSetProj_models_eq_iUnion (φ : LTLFormula (E ⊕ S)) (W : Set S) :
    traceSetProj W (models φ) = ⋃ env : EnvPlay E, traceSetProj W (modelsForEnv φ env) := by
  rw [models_eq_iUnion]
  simp [traceSetProj, Set.image_iUnion]

/-- A trace `α` is over `ℰ ∪ W` when every system variable occurring in `α` lies in `W`. -/
def IsTraceOver (W : Set S) (α : SystemTrace E S) : Prop :=
  ∀ (i : ℕ) (s : S), Sum.inr s ∈ α i → s ∈ W

theorem isTraceOver_iff {W : Set S} {α : SystemTrace E S} :
    IsTraceOver W α ↔ ∀ (i : ℕ) (s : S), Sum.inr s ∈ α i → s ∈ W := by rfl

theorem isTraceOver_iff_traceProj_eq {W : Set S} {α : SystemTrace E S} :
    IsTraceOver W α ↔ traceProj W α = α := by
  constructor
  · intro h
    apply Cslib.ωSequence.ext
    intro i
    ext v
    cases v with
    | inl e => simp
    | inr s =>
      simp only [mem_traceProj_inr_iff, and_iff_left_iff_imp]
      exact h i s
  · intro h i s hs
    have hmem : Sum.inr s ∈ traceProj W α i := h.symm ▸ hs
    exact (mem_traceProj_inr_iff W α i s).mp hmem |>.2

theorem isTraceOver_traceProj (W : Set S) (α : SystemTrace E S) :
    IsTraceOver W (traceProj W α) := by
  intro i s hs
  exact (mem_traceProj_inr_iff W α i s).mp hs |>.2

@[simp]
theorem isTraceOver_univ (α : SystemTrace E S) : IsTraceOver Set.univ α :=
  fun _ _ _ => trivial

theorem IsTraceOver.mono {W₁ W₂ : Set S} (h : W₁ ⊆ W₂) {α : SystemTrace E S}
    (hα : IsTraceOver W₁ α) : IsTraceOver W₂ α :=
  fun i s hs => h (hα i s hs)

/-- A set of traces `T` is over `ℰ ∪ W` when every `α ∈ T` is over `ℰ ∪ W`. -/
def IsTraceSetOver (W : Set S) (T : Set (SystemTrace E S)) : Prop :=
  ∀ α ∈ T, IsTraceOver W α

theorem isTraceSetOver_traceSetProj (W : Set S) (T : Set (SystemTrace E S)) :
    IsTraceSetOver W (traceSetProj W T) := by
  rintro _ ⟨α, _, rfl⟩
  exact isTraceOver_traceProj W α

theorem isTraceSetOver_univ (T : Set (SystemTrace E S)) : IsTraceSetOver Set.univ T :=
  fun _ _ => isTraceOver_univ _

/-- Relational join `T₁ ⋈ T₂` of sets of traces over `ℰ ∪ W₁` and `ℰ ∪ W₂`, consisting of traces
over `ℰ ∪ W₁ ∪ W₂` whose projections onto `W₁` and `W₂` belong to `T₁` and `T₂` respectively
(Definition 8, `def:model-c`). -/
def traceJoin (W₁ W₂ : Set S) (T₁ T₂ : Set (SystemTrace E S)) : Set (SystemTrace E S) :=
  {α | IsTraceOver (W₁ ∪ W₂) α ∧ traceProj W₁ α ∈ T₁ ∧ traceProj W₂ α ∈ T₂}

theorem mem_traceJoin_iff {W₁ W₂ : Set S} {T₁ T₂ : Set (SystemTrace E S)}
    {α : SystemTrace E S} :
    α ∈ traceJoin W₁ W₂ T₁ T₂ ↔
      IsTraceOver (W₁ ∪ W₂) α ∧ traceProj W₁ α ∈ T₁ ∧ traceProj W₂ α ∈ T₂ := by rfl

theorem isTraceSetOver_traceJoin (W₁ W₂ : Set S) (T₁ T₂ : Set (SystemTrace E S)) :
    IsTraceSetOver (W₁ ∪ W₂) (traceJoin W₁ W₂ T₁ T₂) :=
  fun _ h => h.1

/-- Remark 2 (`lem:correcttwo`):
`(Σ_φ ↾ W₁) ⋈ (Σ_φ ↾ W₂) = ⋃_{E ∈ (2^ℰ)^ω} ((Σ^E_φ ↾ W₁) ⋈ (Σ^E_φ ↾ W₂))`. -/
theorem traceJoin_models_eq_iUnion (φ : LTLFormula (E ⊕ S)) (W₁ W₂ : Set S) :
    traceJoin W₁ W₂ (traceSetProj W₁ (models φ)) (traceSetProj W₂ (models φ)) =
      ⋃ env : EnvPlay E,
        traceJoin W₁ W₂ (traceSetProj W₁ (modelsForEnv φ env))
          (traceSetProj W₂ (modelsForEnv φ env)) := by
  ext α
  simp only [mem_traceJoin_iff, Set.mem_iUnion, mem_traceSetProj_iff, mem_models_iff,
    mem_modelsForEnv_iff]
  constructor
  · rintro ⟨hover, ⟨α₁, hsat₁, hproj₁⟩, ⟨α₂, hsat₂, hproj₂⟩⟩
    refine ⟨envPlayOf α, hover, ⟨α₁, ⟨?_, hsat₁⟩, hproj₁⟩, ⟨α₂, ⟨?_, hsat₂⟩, hproj₂⟩⟩
    · rw [correspondsTo_eq_iff, ← envPlayOf_traceProj W₁ α₁, hproj₁, envPlayOf_traceProj]
    · rw [correspondsTo_eq_iff, ← envPlayOf_traceProj W₂ α₂, hproj₂, envPlayOf_traceProj]
  · rintro ⟨_, hover, ⟨α₁, ⟨_, hsat₁⟩, hproj₁⟩, ⟨α₂, ⟨_, hsat₂⟩, hproj₂⟩⟩
    exact ⟨hover, ⟨α₁, hsat₁, hproj₁⟩, ⟨α₂, hsat₂, hproj₂⟩⟩

/-- Property `(a)` (commutativity of join): `T₁ ⋈ T₂ = T₂ ⋈ T₁`. -/
theorem traceJoin_comm (W₁ W₂ : Set S) (T₁ T₂ : Set (SystemTrace E S)) :
    traceJoin W₁ W₂ T₁ T₂ = traceJoin W₂ W₁ T₂ T₁ := by
  ext α
  simp only [mem_traceJoin_iff, Set.union_comm]
  tauto

/-- Property `(a)` (associativity of join): `(T₁ ⋈ T₂) ⋈ T₃ = T₁ ⋈ (T₂ ⋈ T₃)`. -/
theorem traceJoin_assoc (W₁ W₂ W₃ : Set S) (T₁ T₂ T₃ : Set (SystemTrace E S)) :
    traceJoin (W₁ ∪ W₂) W₃ (traceJoin W₁ W₂ T₁ T₂) T₃ =
      traceJoin W₁ (W₂ ∪ W₃) T₁ (traceJoin W₂ W₃ T₂ T₃) := by
  ext α
  simp only [mem_traceJoin_iff, isTraceOver_traceProj, true_and, Set.union_assoc,
    traceProj_traceProj_of_subset Set.subset_union_left,
    traceProj_traceProj_of_subset Set.subset_union_right]
  tauto

/-- Property `(a)` (left monotonicity of join):
`T₁ ⊆ T₁' → T₁ ⋈ T₂ ⊆ T₁' ⋈ T₂`. -/
theorem traceJoin_mono_left {W₁ W₂ : Set S} {T₁ T₁' T₂ : Set (SystemTrace E S)}
    (h : T₁ ⊆ T₁') : traceJoin W₁ W₂ T₁ T₂ ⊆ traceJoin W₁ W₂ T₁' T₂ :=
  fun _ ⟨hover, h₁, h₂⟩ => ⟨hover, h h₁, h₂⟩

/-- Property `(a)` (right monotonicity of join):
`T₂ ⊆ T₂' → T₁ ⋈ T₂ ⊆ T₁ ⋈ T₂'`. -/
theorem traceJoin_mono_right {W₁ W₂ : Set S} {T₁ T₂ T₂' : Set (SystemTrace E S)}
    (h : T₂ ⊆ T₂') : traceJoin W₁ W₂ T₁ T₂ ⊆ traceJoin W₁ W₂ T₁ T₂' :=
  fun _ ⟨hover, h₁, h₂⟩ => ⟨hover, h₁, h h₂⟩

/-- Property `(b)` (idempotency with a sub-projection):
if `T` is over `ℰ ∪ W₀` and `W ⊆ W₀`, then `T ⋈ (T ↾ W) = T`. -/
theorem traceJoin_idemp_left {W₀ W : Set S} {T : Set (SystemTrace E S)}
    (hT : IsTraceSetOver W₀ T) (hW : W ⊆ W₀) :
    traceJoin W₀ W T (traceSetProj W T) = T := by
  ext α
  simp only [mem_traceJoin_iff, Set.union_eq_left.mpr hW]
  constructor
  · rintro ⟨hover, hα, _⟩
    rwa [isTraceOver_iff_traceProj_eq.mp hover] at hα
  · intro hα
    have hover : IsTraceOver W₀ α := hT α hα
    exact ⟨hover, by rwa [isTraceOver_iff_traceProj_eq.mp hover], ⟨α, hα, rfl⟩⟩

/-- Property `(b)` (idempotency of join on projected traces):
`(T ↾ W) ⋈ (T ↾ W) = T ↾ W`. -/
theorem traceJoin_proj_self (W : Set S) (T : Set (SystemTrace E S)) :
    traceJoin W W (traceSetProj W T) (traceSetProj W T) = traceSetProj W T := by
  ext α
  simp only [mem_traceJoin_iff, Set.union_self]
  constructor
  · rintro ⟨hover, hα, _⟩
    rwa [isTraceOver_iff_traceProj_eq.mp hover] at hα
  · intro hα
    have hover : IsTraceOver W α := isTraceSetOver_traceSetProj W T α hα
    have heq : traceProj W α = α := isTraceOver_iff_traceProj_eq.mp hover
    exact ⟨hover, heq.symm ▸ hα, heq.symm ▸ hα⟩

/-- Property `(c)` (sub-distributivity of projection over join):
`T ↾ (U ∪ W) ⊆ (T ↾ U) ⋈ (T ↾ W)`. -/
theorem traceSetProj_union_subset_traceJoin (U W : Set S) (T : Set (SystemTrace E S)) :
    traceSetProj (U ∪ W) T ⊆ traceJoin U W (traceSetProj U T) (traceSetProj W T) := by
  rintro _ ⟨α, hα, rfl⟩
  refine ⟨isTraceOver_traceProj (U ∪ W) α, ?_, ?_⟩
  · rw [traceProj_traceProj_of_subset Set.subset_union_left]
    exact ⟨α, hα, rfl⟩
  · rw [traceProj_traceProj_of_subset Set.subset_union_right]
    exact ⟨α, hα, rfl⟩

/-- Property `(d)` (distributivity of join over projection):
if `T₁` is over `W₁`, `T₂` is over `W₂`, `X ⊆ W₁`, `Y ⊆ W₂`, and `W₁ ∩ W₂ = ∅`, then
`(T₁ ⋈ T₂) ↾ (X ∪ Y) = (T₁ ↾ X) ⋈ (T₂ ↾ Y)`. -/
theorem traceSetProj_traceJoin {W₁ W₂ X Y : Set S} {T₁ T₂ : Set (SystemTrace E S)}
    (hT₁ : IsTraceSetOver W₁ T₁) (hT₂ : IsTraceSetOver W₂ T₂)
    (hX : X ⊆ W₁) (hY : Y ⊆ W₂) (hdisj : Disjoint W₁ W₂) :
    traceSetProj (X ∪ Y) (traceJoin W₁ W₂ T₁ T₂) =
      traceJoin X Y (traceSetProj X T₁) (traceSetProj Y T₂) := by
  ext β
  simp only [mem_traceSetProj_iff, mem_traceJoin_iff]
  constructor
  · rintro ⟨α, ⟨_, h₁, h₂⟩, rfl⟩
    refine ⟨isTraceOver_traceProj (X ∪ Y) α, ?_, ?_⟩
    · rw [traceProj_traceProj_of_subset Set.subset_union_left]
      exact ⟨traceProj W₁ α, h₁, traceProj_traceProj_of_subset hX α⟩
    · rw [traceProj_traceProj_of_subset Set.subset_union_right]
      exact ⟨traceProj W₂ α, h₂, traceProj_traceProj_of_subset hY α⟩
  · rintro ⟨hover, ⟨α₁, hα₁, hproj₁⟩, ⟨α₂, hα₂, hproj₂⟩⟩
    have henv₁ : envPlayOf α₁ = envPlayOf β := by
      rw [← envPlayOf_traceProj X α₁, hproj₁, envPlayOf_traceProj]
    have henv₂ : envPlayOf α₂ = envPlayOf β := by
      rw [← envPlayOf_traceProj Y α₂, hproj₂, envPlayOf_traceProj]
    let α : SystemTrace E S :=
      ⟨fun i => {v | match v with
        | Sum.inl e => Sum.inl e ∈ β i
        | Sum.inr s => (s ∈ W₁ ∧ Sum.inr s ∈ α₁ i) ∨ (s ∈ W₂ ∧ Sum.inr s ∈ α₂ i)}⟩
    refine ⟨α, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i s hs
      rcases hs with ⟨hs₁, _⟩ | ⟨hs₂, _⟩
      · exact Or.inl hs₁
      · exact Or.inr hs₂
    · have heq : traceProj W₁ α = α₁ := by
        apply Cslib.ωSequence.ext
        intro i
        ext v
        cases v with
        | inl e =>
          have h := congrArg (fun t => e ∈ t i) henv₁
          simpa [α] using h.symm
        | inr s =>
          simp only [mem_traceProj_inr_iff, α]
          constructor
          · rintro ⟨⟨_, hs₁⟩ | ⟨hs₂, _⟩, hsW₁⟩
            · exact hs₁
            · exact (Set.disjoint_left.mp hdisj hsW₁ hs₂).elim
          · intro hs₁
            have hsW₁ : s ∈ W₁ := hT₁ α₁ hα₁ i s hs₁
            exact ⟨Or.inl ⟨hsW₁, hs₁⟩, hsW₁⟩
      rwa [heq]
    · have heq : traceProj W₂ α = α₂ := by
        apply Cslib.ωSequence.ext
        intro i
        ext v
        cases v with
        | inl e =>
          have h := congrArg (fun t => e ∈ t i) henv₂
          simpa [α] using h.symm
        | inr s =>
          simp only [mem_traceProj_inr_iff, α]
          constructor
          · rintro ⟨⟨hs₁, _⟩ | ⟨_, hs₂⟩, hsW₂⟩
            · exact (Set.disjoint_left.mp hdisj hs₁ hsW₂).elim
            · exact hs₂
          · intro hs₂
            have hsW₂ : s ∈ W₂ := hT₂ α₂ hα₂ i s hs₂
            exact ⟨Or.inr ⟨hsW₂, hs₂⟩, hsW₂⟩
      rwa [heq]
    · apply Cslib.ωSequence.ext
      intro i
      ext v
      cases v with
      | inl e => simp [α]
      | inr s =>
        simp only [mem_traceProj_inr_iff, α]
        constructor
        · rintro ⟨⟨_, hs₁⟩ | ⟨_, hs₂⟩, hsX | hsY⟩
          · have h := congrArg (fun t => Sum.inr s ∈ t i) hproj₁
            simp only [mem_traceProj_inr_iff] at h
            exact (h.mp ⟨hs₁, hsX⟩).1
          · exact (Set.disjoint_left.mp hdisj (hT₁ α₁ hα₁ i s hs₁) (hY hsY)).elim
          · exact (Set.disjoint_left.mp hdisj (hX hsX) (hT₂ α₂ hα₂ i s hs₂)).elim
          · have h := congrArg (fun t => Sum.inr s ∈ t i) hproj₂
            simp only [mem_traceProj_inr_iff] at h
            exact (h.mp ⟨hs₂, hsY⟩).1
        · intro hsβ
          have hsXY : s ∈ X ∪ Y := hover i s hsβ
          refine ⟨?_, hsXY⟩
          rcases hsXY with hsX | hsY
          · left
            have h := congrArg (fun t => Sum.inr s ∈ t i) hproj₁
            simp only [mem_traceProj_inr_iff] at h
            exact ⟨hX hsX, (h.mpr ⟨hsβ, hsX⟩).1⟩
          · right
            have h := congrArg (fun t => Sum.inr s ∈ t i) hproj₂
            simp only [mem_traceProj_inr_iff] at h
            exact ⟨hY hsY, (h.mpr ⟨hsβ, hsY⟩).1⟩

/-- Independence of a set of system variables `W ⊆ 𝒮` in an LTL formula `φ`:
`(Σ_φ ↾ W) ⋈ (Σ_φ ↾ (𝒮 \ W)) = Σ_φ` (Definition 9, `def:model-ind`). -/
def IsIndependent (φ : LTLFormula (E ⊕ S)) (W : Set S) : Prop :=
  traceJoin W Wᶜ (traceSetProj W (models φ)) (traceSetProj Wᶜ (models φ)) = models φ

theorem isIndependent_iff {φ : LTLFormula (E ⊕ S)} {W : Set S} :
    IsIndependent φ W ↔
      traceJoin W Wᶜ (traceSetProj W (models φ)) (traceSetProj Wᶜ (models φ)) = models φ := by rfl

/-- Dependence of a set of system variables `W ⊆ 𝒮` in `φ` (negation of `IsIndependent`). -/
def IsDependent (φ : LTLFormula (E ⊕ S)) (W : Set S) : Prop :=
  ¬ IsIndependent φ W

theorem isDependent_iff {φ : LTLFormula (E ⊕ S)} {W : Set S} :
    IsDependent φ W ↔ ¬ IsIndependent φ W := by rfl

theorem isIndependent_iff_subset (φ : LTLFormula (E ⊕ S)) (W : Set S) :
    IsIndependent φ W ↔
      traceJoin W Wᶜ (traceSetProj W (models φ)) (traceSetProj Wᶜ (models φ)) ⊆ models φ := by
  constructor
  · intro h
    exact h.subset
  · intro h
    apply Set.Subset.antisymm h
    have hsub := traceSetProj_union_subset_traceJoin W Wᶜ (models φ)
    simpa [Set.union_compl_self] using hsub

/-- Lemma 5 (`lem:cero`):
`W ⊆ 𝒮` is independent in `φ` if and only if for every `U ⊆ 𝒮` disjoint from `W`,
`Σ_φ ↾ (U ∪ W) = (Σ_φ ↾ U) ⋈ (Σ_φ ↾ W)`. -/
theorem isIndependent_iff_forall_disjoint_join (φ : LTLFormula (E ⊕ S)) (W : Set S) :
    IsIndependent φ W ↔
      ∀ U : Set S, Disjoint U W →
        traceSetProj (U ∪ W) (models φ) =
          traceJoin U W (traceSetProj U (models φ)) (traceSetProj W (models φ)) := by
  constructor
  · intro hW U hdisj
    have hUWc : U ⊆ Wᶜ := hdisj.subset_compl_right
    calc
      traceSetProj (U ∪ W) (models φ)
          = traceSetProj (W ∪ U) (traceJoin W Wᶜ
              (traceSetProj W (models φ)) (traceSetProj Wᶜ (models φ))) := by
            rw [Set.union_comm, hW]
      _ = traceJoin W U (traceSetProj W (traceSetProj W (models φ)))
            (traceSetProj U (traceSetProj Wᶜ (models φ))) :=
            traceSetProj_traceJoin (isTraceSetOver_traceSetProj W (models φ))
              (isTraceSetOver_traceSetProj Wᶜ (models φ))
              Set.Subset.rfl hUWc disjoint_compl_right
      _ = traceJoin W U (traceSetProj W (models φ)) (traceSetProj U (models φ)) := by
            rw [traceSetProj_traceSetProj_of_subset Set.Subset.rfl,
              traceSetProj_traceSetProj_of_subset hUWc]
      _ = traceJoin U W (traceSetProj U (models φ)) (traceSetProj W (models φ)) :=
            traceJoin_comm W U _ _
  · intro h
    have hspec := h Wᶜ disjoint_compl_left
    rw [Set.compl_union_self, traceSetProj_univ, traceJoin_comm] at hspec
    exact hspec.symm

/-- Certified dependence of `W` on a variable `z` in `φ` (Definition 11, `def:model-var-ind`):
`(Σ_φ ↾ W) ⋈ (Σ_φ ↾ {z}) ≠ Σ_φ ↾ (W ∪ {z})`. -/
def IsCertifiedDependent (φ : LTLFormula (E ⊕ S)) (W : Set S) (z : S) : Prop :=
  traceJoin W {z} (traceSetProj W (models φ)) (traceSetProj {z} (models φ)) ≠
    traceSetProj (W ∪ {z}) (models φ)

theorem isCertifiedDependent_iff {φ : LTLFormula (E ⊕ S)} {W : Set S} {z : S} :
    IsCertifiedDependent φ W z ↔
      traceJoin W {z} (traceSetProj W (models φ)) (traceSetProj {z} (models φ)) ≠
        traceSetProj (W ∪ {z}) (models φ) := by rfl

/-! ### Boolean algebra of independent variable sets -/

theorem isIndependent_empty (φ : LTLFormula (E ⊕ S)) : IsIndependent φ ∅ := by
  rw [isIndependent_iff_subset]
  intro α hα
  have hmem : traceProj (∅ᶜ : Set S) α ∈ traceSetProj (∅ᶜ : Set S) (models φ) := hα.2.2
  simpa using hmem

theorem isIndependent_univ (φ : LTLFormula (E ⊕ S)) : IsIndependent φ Set.univ := by
  rw [isIndependent_iff_subset]
  intro α hα
  have hmem : traceProj Set.univ α ∈ traceSetProj Set.univ (models φ) := hα.2.1
  simpa using hmem

theorem isIndependent_compl {φ : LTLFormula (E ⊕ S)} {W : Set S}
    (hW : IsIndependent φ W) : IsIndependent φ Wᶜ := by
  unfold IsIndependent at hW ⊢
  rw [compl_compl, traceJoin_comm]
  exact hW

theorem isIndependent_compl_iff {φ : LTLFormula (E ⊕ S)} {W : Set S} :
    IsIndependent φ Wᶜ ↔ IsIndependent φ W :=
  ⟨fun h => by simpa using isIndependent_compl h, isIndependent_compl⟩

theorem isIndependent_inter {φ : LTLFormula (E ⊕ S)} {A B : Set S}
    (hA : IsIndependent φ A) (hB : IsIndependent φ B) :
    IsIndependent φ (A ∩ B) := by
  rw [isIndependent_iff_subset]
  intro α hα
  rw [← hA]
  refine ⟨by rw [Set.union_compl_self]; exact isTraceOver_univ α, ?_, ?_⟩
  · have hsubB : A \ B ⊆ Bᶜ := fun _ hx => hx.2
    have hA_split : traceSetProj A (models φ) =
        traceJoin (A ∩ B) (A \ B) (traceSetProj (A ∩ B) (models φ))
          (traceSetProj (A \ B) (models φ)) := by
      have hAB : (A ∩ B) ∪ (A \ B) = A := Set.inter_union_sdiff A B
      calc
        traceSetProj A (models φ)
            = traceSetProj ((A ∩ B) ∪ (A \ B)) (traceJoin B Bᶜ
                (traceSetProj B (models φ)) (traceSetProj Bᶜ (models φ))) := by
              rw [hAB, hB]
        _ = traceJoin (A ∩ B) (A \ B) (traceSetProj (A ∩ B) (traceSetProj B (models φ)))
              (traceSetProj (A \ B) (traceSetProj Bᶜ (models φ))) :=
              traceSetProj_traceJoin (isTraceSetOver_traceSetProj B (models φ))
                (isTraceSetOver_traceSetProj Bᶜ (models φ))
                Set.inter_subset_right hsubB disjoint_compl_right
        _ = traceJoin (A ∩ B) (A \ B) (traceSetProj (A ∩ B) (models φ))
              (traceSetProj (A \ B) (models φ)) := by
              rw [traceSetProj_traceSetProj_of_subset Set.inter_subset_right,
                traceSetProj_traceSetProj_of_subset hsubB]
    rw [hA_split]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.inter_union_sdiff]
      exact isTraceOver_traceProj A α
    · rw [traceProj_traceProj_of_subset Set.inter_subset_left]
      exact hα.2.1
    · rw [traceProj_traceProj_of_subset Set.sdiff_subset]
      have hsub : A \ B ⊆ (A ∩ B)ᶜ := fun x hx hmem => hx.2 hmem.2
      rw [← traceProj_traceProj_of_subset hsub α, ← traceSetProj_traceSetProj_of_subset hsub]
      exact ⟨traceProj (A ∩ B)ᶜ α, hα.2.2, rfl⟩
  · have hsub : Aᶜ ⊆ (A ∩ B)ᶜ := Set.compl_subset_compl.mpr Set.inter_subset_left
    rw [← traceProj_traceProj_of_subset hsub α, ← traceSetProj_traceSetProj_of_subset hsub]
    exact ⟨traceProj (A ∩ B)ᶜ α, hα.2.2, rfl⟩

theorem isIndependent_union {φ : LTLFormula (E ⊕ S)} {A B : Set S}
    (hA : IsIndependent φ A) (hB : IsIndependent φ B) :
    IsIndependent φ (A ∪ B) := by
  rw [← isIndependent_compl_iff, Set.compl_union]
  exact isIndependent_inter (isIndependent_compl hA) (isIndependent_compl hB)

theorem isIndependent_diff {φ : LTLFormula (E ⊕ S)} {A B : Set S}
    (hA : IsIndependent φ A) (hB : IsIndependent φ B) :
    IsIndependent φ (A \ B) :=
  isIndependent_inter hA (isIndependent_compl hB)

/-! ### Inseparability and atomic subsets (minimality characterization for Theorem 1) -/

/-- The minimality conclusion of Theorem 1 (`theorem:algorithm-correct`): no proper nonempty subset
`U ⊂ W` splits `Σ_φ ↾ W` as `(Σ_φ ↾ U) ⋈ (Σ_φ ↾ (W \ U))`. -/
def IsInseparable (φ : LTLFormula (E ⊕ S)) (W : Set S) : Prop :=
  ∀ U : Set S, U ⊂ W → U.Nonempty →
    traceSetProj W (models φ) ≠
      traceJoin U (W \ U) (traceSetProj U (models φ)) (traceSetProj (W \ U) (models φ))

theorem isInseparable_iff {φ : LTLFormula (E ⊕ S)} {W : Set S} :
    IsInseparable φ W ↔
      ∀ U : Set S, U ⊂ W → U.Nonempty →
        traceSetProj W (models φ) ≠
          traceJoin U (W \ U) (traceSetProj U (models φ)) (traceSetProj (W \ U) (models φ)) := by
  rfl

/-- `W` is contained in a single atom of the Boolean algebra of independent sets of `φ`: every
independent set `A` either contains `W` or is disjoint from `W`. -/
def IsAtomicSubset (φ : LTLFormula (E ⊕ S)) (W : Set S) : Prop :=
  ∀ A : Set S, IsIndependent φ A → W ⊆ A ∨ Disjoint W A

theorem isAtomicSubset_iff {φ : LTLFormula (E ⊕ S)} {W : Set S} :
    IsAtomicSubset φ W ↔ ∀ A : Set S, IsIndependent φ A → W ⊆ A ∨ Disjoint W A := by rfl

theorem isAtomicSubset_singleton (φ : LTLFormula (E ⊕ S)) (x : S) :
    IsAtomicSubset φ {x} := by
  intro A _
  by_cases hx : x ∈ A
  · exact Or.inl (Set.singleton_subset_iff.mpr hx)
  · exact Or.inr (Set.disjoint_singleton_left.mpr hx)

theorem isAtomicSubset_of_isInseparable {φ : LTLFormula (E ⊕ S)} {W : Set S}
    (hInsep : IsInseparable φ W) : IsAtomicSubset φ W := by
  intro A hA
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotSub, hnotDisj⟩
  have hne : (W ∩ A).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hnotDisj
  have hss : W ∩ A ⊂ W := by
    refine ⟨Set.inter_subset_left, ?_⟩
    intro hsub
    exact hnotSub (hsub.trans Set.inter_subset_right)
  have hdiff : W \ (W ∩ A) = W \ A := by
    ext x; simp
  have hsplit : traceSetProj W (models φ) =
      traceJoin (W ∩ A) (W \ (W ∩ A)) (traceSetProj (W ∩ A) (models φ))
        (traceSetProj (W \ (W ∩ A)) (models φ)) := by
    rw [hdiff]
    have hsubA : W \ A ⊆ Aᶜ := fun _ hx => hx.2
    have hWA : (W ∩ A) ∪ (W \ A) = W := Set.inter_union_sdiff W A
    calc
      traceSetProj W (models φ)
          = traceSetProj ((W ∩ A) ∪ (W \ A)) (traceJoin A Aᶜ
              (traceSetProj A (models φ)) (traceSetProj Aᶜ (models φ))) := by
            rw [hWA, hA]
      _ = traceJoin (W ∩ A) (W \ A) (traceSetProj (W ∩ A) (traceSetProj A (models φ)))
            (traceSetProj (W \ A) (traceSetProj Aᶜ (models φ))) :=
            traceSetProj_traceJoin (isTraceSetOver_traceSetProj A (models φ))
              (isTraceSetOver_traceSetProj Aᶜ (models φ))
              Set.inter_subset_right hsubA disjoint_compl_right
      _ = traceJoin (W ∩ A) (W \ A) (traceSetProj (W ∩ A) (models φ))
            (traceSetProj (W \ A) (models φ)) := by
            rw [traceSetProj_traceSetProj_of_subset Set.inter_subset_right,
              traceSetProj_traceSetProj_of_subset hsubA]
  exact hInsep (W ∩ A) hss hne hsplit

theorem isIndependent_of_split_of_isIndependent {φ : LTLFormula (E ⊕ S)} {W U : Set S}
    (hW : IsIndependent φ W) (hUW : U ⊆ W)
    (hsplit : traceSetProj W (models φ) =
      traceJoin U (W \ U) (traceSetProj U (models φ)) (traceSetProj (W \ U) (models φ))) :
    IsIndependent φ U := by
  have hUc : (W \ U) ∪ Wᶜ = Uᶜ := by
    ext x
    by_cases hx : x ∈ W
    · simp [hx]
    · have hxU : x ∉ U := fun h => hx (hUW h)
      simp [hx, hxU]
  have hprojUc : traceSetProj Uᶜ (models φ) =
      traceJoin (W \ U) Wᶜ (traceSetProj (W \ U) (models φ)) (traceSetProj Wᶜ (models φ)) := by
    calc
      traceSetProj Uᶜ (models φ)
          = traceSetProj ((W \ U) ∪ Wᶜ) (traceJoin W Wᶜ
              (traceSetProj W (models φ)) (traceSetProj Wᶜ (models φ))) := by
            rw [hUc, hW]
      _ = traceJoin (W \ U) Wᶜ (traceSetProj (W \ U) (traceSetProj W (models φ)))
            (traceSetProj Wᶜ (traceSetProj Wᶜ (models φ))) :=
            traceSetProj_traceJoin (isTraceSetOver_traceSetProj W (models φ))
              (isTraceSetOver_traceSetProj Wᶜ (models φ))
              Set.sdiff_subset Set.Subset.rfl disjoint_compl_right
      _ = traceJoin (W \ U) Wᶜ (traceSetProj (W \ U) (models φ))
            (traceSetProj Wᶜ (models φ)) := by
            rw [traceSetProj_traceSetProj_of_subset Set.sdiff_subset,
              traceSetProj_traceSetProj_of_subset Set.Subset.rfl]
  have hUunion : U ∪ (W \ U) = W := Set.union_sdiff_cancel hUW
  unfold IsIndependent
  rw [hprojUc, ← hUc, ← traceJoin_assoc, hUunion, ← hsplit]
  exact hW

theorem isInseparable_of_isIndependent_of_isAtomicSubset {φ : LTLFormula (E ⊕ S)} {W : Set S}
    (hW : IsIndependent φ W) (hAtom : IsAtomicSubset φ W) : IsInseparable φ W := by
  intro U hUW hUne hsplit
  have hUind : IsIndependent φ U := isIndependent_of_split_of_isIndependent hW hUW.subset hsplit
  rcases hAtom U hUind with hWU | hdisj
  · exact hUW.not_subset hWU
  · obtain ⟨u, hu⟩ := hUne
    exact Set.disjoint_left.mp hdisj (hUW.subset hu) hu

/-- For an independent set `W`, `IsInseparable φ W` is equivalent to having no proper nonempty
independent subset (Remark after Theorem 1, lines 924–925). -/
theorem isInseparable_iff_no_proper_independent {φ : LTLFormula (E ⊕ S)} {W : Set S}
    (hW : IsIndependent φ W) :
    IsInseparable φ W ↔ ∀ U : Set S, U ⊂ W → U.Nonempty → ¬ IsIndependent φ U := by
  constructor
  · intro hInsep U hUW hUne hUind
    have hUunion : (W \ U) ∪ U = W := by rw [Set.union_comm, Set.union_sdiff_cancel hUW.subset]
    have hsplit : traceSetProj W (models φ) =
        traceJoin U (W \ U) (traceSetProj U (models φ)) (traceSetProj (W \ U) (models φ)) := by
      calc
        traceSetProj W (models φ)
            = traceSetProj ((W \ U) ∪ U) (models φ) := by rw [hUunion]
        _ = traceJoin (W \ U) U (traceSetProj (W \ U) (models φ)) (traceSetProj U (models φ)) :=
              (isIndependent_iff_forall_disjoint_join φ U).mp hUind (W \ U) Set.disjoint_sdiff_left
        _ = traceJoin U (W \ U) (traceSetProj U (models φ)) (traceSetProj (W \ U) (models φ)) :=
              traceJoin_comm (W \ U) U _ _
    exact hInsep U hUW hUne hsplit
  · intro hNo U hUW hUne hsplit
    exact hNo U hUW hUne (isIndependent_of_split_of_isIndependent hW hUW.subset hsplit)

end Papers.arxiv_2307_00540
