module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Bhuniya, Puja Sarkar, "On the
   Jacobson radical and semisimplicity of a semiring", arXiv:2306.16417,
   https://arxiv.org/abs/2306.16417. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16417.Defs

import Papers.arxiv_2306_16417.RegularCongruences

/-!
# Primitive Semirings and Characterizations of Primitivity

This module formalizes the first half of Section 4 of A. K. Bhuniya and Puja Sarkar, *"On the
Jacobson radical and semisimplicity of a semiring"* (`arXiv:2306.16417`, `main.tex` lines 411–492),
establishing the relation between primitivity and semisimplicity, congruence and residual
characterizations of `m`-primitive and `s`-primitive semirings, and the classification of
commutative `m`-primitive and `s`-primitive semirings under standard Lean axioms.

## Main declarations

- `IsMPrimitive.isMSemisimple`, `IsSPrimitive.isSSemisimple`: every `m`-primitive (`s`-primitive)
  semiring is `m`-semisimple (`s`-semisimple) (`main.tex` line 424).
- `isMPrimitive_quotient_iff_exists_ann`, `isMPrimitive_quotient_iff_exists_residual`,
  `isSPrimitive_quotient_iff_exists_ann`, `isSPrimitive_quotient_iff_exists_residual`:
  characterizations of `m`-primitive and `s`-primitive congruences (`main.tex` Lemma 4.2).
- `isMPrimitive_iff_exists_residual_eq_bot`, `isSPrimitive_iff_exists_residual_eq_bot`:
  internal characterization of `m`-primitive and `s`-primitive semirings (`main.tex` Corollary 4.3).
- `comm_isMPrimitive_iff_isSemifield`, `comm_isSPrimitive_iff_congruenceSimple_semifield`:
  commutative `m`-primitive (`s`-primitive) semirings are precisely semifields (congruence-simple
  semifields) (`main.tex` Theorem 4.4).
- `congruenceSimple_semifield_iff_isField`: a semifield with at least three elements is
  congruence-simple if and only if it is a field (`main.tex` Theorem 4.5).
- `comm_isSPrimitive_iff_boolean_or_field`: a commutative `s`-primitive semiring is either
  isomorphic to `BooleanSemifield` or a field (`main.tex` Corollary 4.6).
-/

namespace Papers.arxiv_2306_16417

universe u v

public section

local instance instAddLeftMonoUnitPrim : AddLeftMono Unit where
  elim _ _ _ _ := le_rfl

local instance instAddRightMonoUnitPrim : AddRightMono Unit where
  elim _ _ _ _ := le_rfl

local instance instIsOrderedAddMonoidUnit : IsOrderedAddMonoid Unit where
  add_le_add_left _ _ _ _ := le_rfl

/-! ### Support lemmas on scalar restriction, congruences, and cyclic generation -/

@[instance_reducible]
private def comapRightSemimodule {S T M : Type*} [NonUnitalSemiring S] [NonUnitalSemiring T]
    [AddCommMonoid M] [RightSemimodule T M] (f : S →ₙ+* T) : RightSemimodule S M where
  rsmul m s := rsmul m (f s)
  add_rsmul m₁ m₂ s := add_rsmul m₁ m₂ (f s)
  rsmul_add m s₁ s₂ := by rw [map_add, rsmul_add]
  rsmul_mul m s₁ s₂ := by rw [map_mul, rsmul_mul]
  rsmul_zero m := by rw [map_zero, rsmul_zero]
  zero_rsmul s := zero_rsmul (f s)

private def ringConMkNonUnital {S : Type*} [NonUnitalSemiring S] (σ : RingCon S) :
    S →ₙ+* σ.Quotient where
  toFun s := (s : σ.Quotient)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def ringEquivToNonUnitalHom {S T : Type*} [NonUnitalSemiring S] [NonUnitalSemiring T]
    (e : S ≃+* T) : S →ₙ+* T where
  toFun := e
  map_zero' := e.map_zero
  map_add' := e.map_add
  map_mul' := e.map_mul

private theorem isMinimalSemimodule_iff_comap_surjective {S T M : Type*}
    [NonUnitalSemiring S] [NonUnitalSemiring T] [AddCommMonoid M] [RightSemimodule T M]
    (f : S →ₙ+* T) (hf : Function.Surjective f) :
    IsMinimalSemimodule T M ↔ @IsMinimalSemimodule S M _ _ (comapRightSemimodule f) := by
  let _ : RightSemimodule S M := comapRightSemimodule f
  rw [isMinimalSemimodule_def, isMinimalSemimodule_def]
  refine ⟨fun ⟨⟨m, t, hmt⟩, hmin⟩ ↦ ?_, fun ⟨⟨m, s, hms⟩, hmin⟩ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hf t
    refine ⟨⟨m, s, hmt⟩, fun N ↦ ?_⟩
    let N' : RightSubsemimodule T M :=
      { carrier := N
        zero_mem' := N.zero_mem
        add_mem' := fun ha hb ↦ N.add_mem ha hb
        rsmul_mem' := fun t hm ↦ by
          obtain ⟨s, rfl⟩ := hf t
          exact N.rsmul_mem s hm }
    rcases hmin N' with hbot | htop
    · left; ext x; exact SetLike.ext_iff.mp hbot x
    · right; ext x; exact SetLike.ext_iff.mp htop x
  · refine ⟨⟨m, f s, hms⟩, fun N' ↦ ?_⟩
    let N : RightSubsemimodule S M :=
      { carrier := N'
        zero_mem' := N'.zero_mem
        add_mem' := fun ha hb ↦ N'.add_mem ha hb
        rsmul_mem' := fun s hm ↦ N'.rsmul_mem (f s) hm }
    rcases hmin N with hbot | htop
    · left; ext x; exact SetLike.ext_iff.mp hbot x
    · right; ext x; exact SetLike.ext_iff.mp htop x

private theorem isSimpleSemimodule_iff_comap_surjective {S T M : Type*}
    [NonUnitalSemiring S] [NonUnitalSemiring T] [AddCommMonoid M] [RightSemimodule T M]
    (f : S →ₙ+* T) (hf : Function.Surjective f) :
    IsSimpleSemimodule T M ↔ @IsSimpleSemimodule S M _ _ (comapRightSemimodule f) := by
  let _ : RightSemimodule S M := comapRightSemimodule f
  rw [isSimpleSemimodule_def, isSimpleSemimodule_def,
    isMinimalSemimodule_iff_comap_surjective f hf]
  refine and_congr_right fun _ ↦ ⟨fun hsimp θ ↦ ?_, fun hsimp θ' ↦ ?_⟩
  · let θ' : RightSemimoduleCon T M :=
      { r := θ
        iseqv := θ.iseqv
        add' := fun h₁ h₂ ↦ θ.add h₁ h₂
        rsmul' := fun t h ↦ by
          obtain ⟨s, rfl⟩ := hf t
          exact θ.rsmul_compat s h }
    rcases hsimp θ' with hbot | htop
    · left; ext m₁ m₂; exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon T M ↦ φ m₁ m₂) hbot)
    · right; ext m₁ m₂; exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon T M ↦ φ m₁ m₂) htop)
  · let θ : RightSemimoduleCon S M :=
      { r := θ'
        iseqv := θ'.iseqv
        add' := fun h₁ h₂ ↦ θ'.add h₁ h₂
        rsmul' := fun s h ↦ θ'.rsmul_compat (f s) h }
    rcases hsimp θ with hbot | htop
    · left; ext m₁ m₂; exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon S M ↦ φ m₁ m₂) hbot)
    · right; ext m₁ m₂; exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon S M ↦ φ m₁ m₂) htop)

private theorem isMPrimitive_of_ringEquiv {S₁ S₂ : Type u}
    [NonUnitalSemiring S₁] [NonUnitalSemiring S₂] (e : S₁ ≃+* S₂)
    (h : IsMPrimitive S₂) : IsMPrimitive S₁ := by
  rw [isMPrimitive_def] at h ⊢
  rcases h with ⟨M, hadd, _, hmin, hfaith⟩
  let _ : RightSemimodule S₁ M := comapRightSemimodule (ringEquivToNonUnitalHom e)
  refine ⟨M, hadd, inferInstance,
    (isMinimalSemimodule_iff_comap_surjective (ringEquivToNonUnitalHom e) e.surjective).mp hmin,
    ?_⟩
  rw [isFaithfulSemimodule_iff] at hfaith ⊢
  intro a b hab
  exact e.injective (hfaith (e a) (e b) hab)

/-- Transport `s`-primitivity backward along a semiring isomorphism. -/
theorem isSPrimitive_of_ringEquiv {S₁ S₂ : Type u}
    [NonUnitalSemiring S₁] [NonUnitalSemiring S₂] (e : S₁ ≃+* S₂)
    (h : IsSPrimitive S₂) : IsSPrimitive S₁ := by
  rw [isSPrimitive_def] at h ⊢
  rcases h with ⟨M, hadd, _, hsimp, hfaith⟩
  let _ : RightSemimodule S₁ M := comapRightSemimodule (ringEquivToNonUnitalHom e)
  refine ⟨M, hadd, inferInstance,
    (isSimpleSemimodule_iff_comap_surjective (ringEquivToNonUnitalHom e) e.surjective).mp hsimp,
    ?_⟩
  rw [isFaithfulSemimodule_iff] at hfaith ⊢
  intro a b hab
  exact e.injective (hfaith (e a) (e b) hab)

/-- Transport `s`-primitivity backward from a `Type 0` semiring along an isomorphism. -/
theorem isSPrimitive_of_ringEquiv_zero {S₁ : Type u} {S₂ : Type}
    [NonUnitalSemiring S₁] [NonUnitalSemiring S₂] (e : S₁ ≃+* S₂)
    (h : IsSPrimitive S₂) : IsSPrimitive S₁ := by
  rw [isSPrimitive_def] at h ⊢
  rcases h with ⟨M, _, _, hsimp, hfaith⟩
  let _ : RightSemimodule S₁ (ULift.{u} M) :=
    { rsmul := fun m s ↦ ULift.up (rsmul m.down (e s))
      add_rsmul := fun m₁ m₂ s ↦ congrArg ULift.up (add_rsmul m₁.down m₂.down (e s))
      rsmul_add := fun m s₁ s₂ ↦ by
        simp only [map_add]
        exact congrArg ULift.up (rsmul_add m.down (e s₁) (e s₂))
      rsmul_mul := fun m s₁ s₂ ↦ by
        simp only [map_mul]
        exact congrArg ULift.up (rsmul_mul m.down (e s₁) (e s₂))
      rsmul_zero := fun m ↦ by
        simp only [map_zero]
        exact congrArg ULift.up (rsmul_zero m.down)
      zero_rsmul := fun s ↦ congrArg ULift.up (zero_rsmul (e s)) }
  refine ⟨ULift.{u} M, inferInstance, inferInstance, ?_, ?_⟩
  · rw [isSimpleSemimodule_def, isMinimalSemimodule_def] at hsimp ⊢
    refine ⟨⟨?_, fun N ↦ ?_⟩, fun θ ↦ ?_⟩
    · rcases hsimp.1.1 with ⟨m, t, hmt⟩
      obtain ⟨s, rfl⟩ := e.surjective t
      exact ⟨ULift.up m, s, fun h0 ↦ hmt (congrArg ULift.down h0)⟩
    · let N' : RightSubsemimodule S₂ M :=
        { carrier := {m : M | ULift.up m ∈ N}
          zero_mem' := N.zero_mem
          add_mem' := fun ha hb ↦ N.add_mem ha hb
          rsmul_mem' := fun t hm ↦ by
            obtain ⟨s, rfl⟩ := e.surjective t
            exact N.rsmul_mem s hm }
      rcases hsimp.1.2 N' with hbot | htop
      · left; ext x
        rw [RightSubsemimodule.mem_bot]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ N.zero_mem⟩
        have hx' : x.down ∈ N' := hx
        rw [hbot, RightSubsemimodule.mem_bot] at hx'
        exact ULift.ext hx'
      · right; ext x
        refine ⟨fun _ ↦ RightSubsemimodule.mem_top x, fun _ ↦ ?_⟩
        have hx' : x.down ∈ (⊤ : RightSubsemimodule S₂ M) := RightSubsemimodule.mem_top x.down
        rw [← htop] at hx'
        exact hx'
    · let θ' : RightSemimoduleCon S₂ M :=
        { r := fun m₁ m₂ ↦ θ (ULift.up m₁) (ULift.up m₂)
          iseqv := ⟨fun _ ↦ θ.refl _, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
          add' := fun h₁ h₂ ↦ θ.add h₁ h₂
          rsmul' := fun t h ↦ by
            obtain ⟨s, rfl⟩ := e.surjective t
            exact θ.rsmul_compat s h }
      rcases hsimp.2 θ' with hbot | htop
      · left; ext x y
        rw [RightSemimoduleCon.bot_apply]
        refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ θ.refl x⟩
        have hxy' : θ' x.down y.down := hxy
        rw [hbot, RightSemimoduleCon.bot_apply] at hxy'
        exact ULift.ext hxy'
      · right; ext x y
        refine ⟨fun _ ↦ RightSemimoduleCon.top_apply x y, fun _ ↦ ?_⟩
        have hxy' : (⊤ : RightSemimoduleCon S₂ M) x.down y.down :=
          RightSemimoduleCon.top_apply x.down y.down
        rw [← htop] at hxy'
        exact hxy'
  · rw [isFaithfulSemimodule_iff] at hfaith ⊢
    intro a b hab
    exact e.injective (hfaith (e a) (e b) fun m ↦ congrArg ULift.down (hab (ULift.up m)))

private def ringEquivQuotientBot (S : Type*) [NonUnitalSemiring S] :
    S ≃+* (⊥ : RingCon S).Quotient where
  toFun s := (s : (⊥ : RingCon S).Quotient)
  invFun q := Quotient.liftOn' q id fun _ _ h ↦ h
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem ann_comap_mk_eq_of_faithful {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] (σ : RingCon S) [RightSemimodule σ.Quotient M]
    (hfaith : IsFaithfulSemimodule σ.Quotient M) :
    σ = @ann S M _ _ (comapRightSemimodule (ringConMkNonUnital σ)) := by
  let _ : RightSemimodule S M := comapRightSemimodule (ringConMkNonUnital σ)
  rw [isFaithfulSemimodule_iff] at hfaith
  ext a b
  rw [ann_apply]
  refine ⟨fun hab m ↦ ?_, fun hm ↦ ?_⟩
  · have hq : ((a : S) : σ.Quotient) = (b : σ.Quotient) := Quotient.sound hab
    change rsmul m (a : σ.Quotient) = rsmul m (b : σ.Quotient)
    rw [hq]
  · exact Quotient.exact (hfaith (a : σ.Quotient) (b : σ.Quotient) hm)

@[instance_reducible]
private def rightSemimoduleQuotientOfLeAnn {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] {σ : RingCon S} (hσ : σ ≤ ann S M) :
    RightSemimodule σ.Quotient M where
  rsmul m q := Quotient.liftOn' q (fun s ↦ rsmul m s) fun a b hab ↦ (ann_apply a b).mp (hσ hab) m
  add_rsmul m₁ m₂ q := Quotient.inductionOn' q fun s ↦ add_rsmul m₁ m₂ s
  rsmul_add m q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ rsmul_add m s₁ s₂
  rsmul_mul m q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ rsmul_mul m s₁ s₂
  rsmul_zero m := rsmul_zero m
  zero_rsmul q := Quotient.inductionOn' q fun s ↦ zero_rsmul s

/-- Every nonzero element of a minimal right semimodule generates the whole semimodule. -/
theorem isMinimalSemimodule_cyclic_eq_top {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsMinimalSemimodule S M) {m : M} (hm : m ≠ 0) :
    RightSubsemimodule.cyclic (S := S) m = ⊤ := by
  rw [isMinimalSemimodule_def] at hM
  rcases hM with ⟨⟨m₀, s₀, hms₀⟩, hmin⟩
  let N₀ : RightSubsemimodule S M :=
    { carrier := {x : M | ∀ s : S, rsmul x s = 0}
      zero_mem' := fun s ↦ zero_rsmul s
      add_mem' := fun hx hy s ↦ by rw [add_rsmul, hx s, hy s, add_zero]
      rsmul_mem' := fun t hx s ↦ by rw [← rsmul_mul, hx (t * s)] }
  have hN₀ : N₀ = ⊥ := by
    rcases hmin N₀ with hbot | htop
    · exact hbot
    · exfalso
      have hm₀ : m₀ ∈ N₀ := by rw [htop]; trivial
      exact hms₀ (hm₀ s₀)
  have hex : ∃ s : S, rsmul m s ≠ 0 := by
    by_contra h
    push Not at h
    have hmN : m ∈ N₀ := h
    rw [hN₀, RightSubsemimodule.mem_bot] at hmN
    exact hm hmN
  rcases hmin (RightSubsemimodule.cyclic (S := S) m) with hbot | htop
  · exfalso
    rcases hex with ⟨s, hs⟩
    have hmem : rsmul m s ∈ RightSubsemimodule.cyclic (S := S) m :=
      (RightSubsemimodule.mem_cyclic_iff m (rsmul m s)).mpr ⟨s, rfl⟩
    rw [hbot, RightSubsemimodule.mem_bot] at hmem
    exact hs hmem
  · exact htop

private theorem pointRightCon_residual_eq_ann {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsMinimalSemimodule S M) {m₀ : M}
    (hm₀ : m₀ ≠ 0) :
    ann S M = (pointRightCon S m₀).residual := by
  have hcyc : ∀ m : M, ∃ s : S, rsmul m₀ s = m := fun m ↦ by
    have hm : m ∈ (⊤ : RightSubsemimodule S M) := RightSubsemimodule.mem_top m
    rw [← isMinimalSemimodule_cyclic_eq_top hM hm₀, RightSubsemimodule.mem_cyclic_iff] at hm
    exact hm
  ext a b
  rw [ann_apply, RightCon.residual_apply]
  refine ⟨fun hab s ↦ ?_, fun hres m ↦ ?_⟩
  · rw [pointRightCon_apply, rsmul_mul, rsmul_mul]
    exact hab (rsmul m₀ s)
  · obtain ⟨s, rfl⟩ := hcyc m
    have hs := hres s
    rw [pointRightCon_apply, rsmul_mul, rsmul_mul] at hs
    exact hs

private theorem exists_isMRegular_residual_eq_ann {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsMinimalSemimodule S M) :
    ∃ ρ : RightCon S, ρ.IsMRegular ∧ ann S M = ρ.residual := by
  have hM' := hM
  rw [isMinimalSemimodule_def] at hM'
  rcases hM' with ⟨⟨m₀, s₀, hms₀⟩, _⟩
  have hm₀ : m₀ ≠ 0 := fun h ↦ hms₀ (by rw [h, zero_rsmul])
  exact ⟨pointRightCon S m₀, pointRightCon_isMRegular hM m₀ hm₀,
    pointRightCon_residual_eq_ann hM hm₀⟩

private theorem exists_isSRegular_residual_eq_ann {S M : Type*} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsSimpleSemimodule S M) :
    ∃ ρ : RightCon S, ρ.IsSRegular ∧ ann S M = ρ.residual := by
  have hmin' := hM.isMinimal
  rw [isMinimalSemimodule_def] at hmin'
  rcases hmin' with ⟨⟨m₀, s₀, hms₀⟩, _⟩
  have hm₀ : m₀ ≠ 0 := fun h ↦ hms₀ (by rw [h, zero_rsmul])
  exact ⟨pointRightCon S m₀, pointRightCon_isSRegular hM m₀ hm₀,
    pointRightCon_residual_eq_ann hM.isMinimal hm₀⟩

/-! ### Primitivity implies semisimplicity (`main.tex` line 424) -/

/-- Every `m`-primitive non-unital semiring is `m`-semisimple. -/
theorem IsMPrimitive.isMSemisimple {S : Type u} [NonUnitalSemiring S] (h : IsMPrimitive S) :
    IsMSemisimple S := by
  rw [isMPrimitive_def] at h
  rcases h with ⟨M, _, _, hmin, hfaith⟩
  rw [isMSemisimple_iff, RingCon.ext_iff]
  intro a b
  simp only [radM_apply, RingCon.coe_bot]
  refine ⟨fun hrad ↦ ?_, fun heq M' _ _ _ ↦ heq ▸ (ann S M').refl b⟩
  have hM := hrad M hmin
  rw [isFaithfulSemimodule_iff] at hfaith
  rw [ann_apply] at hM
  exact hfaith a b hM

/-- Every `s`-primitive non-unital semiring is `s`-semisimple. -/
theorem IsSPrimitive.isSSemisimple {S : Type u} [NonUnitalSemiring S] (h : IsSPrimitive S) :
    IsSSemisimple S := by
  rw [isSPrimitive_def] at h
  rcases h with ⟨M, _, _, hsimp, hfaith⟩
  rw [isSSemisimple_iff, RingCon.ext_iff]
  intro a b
  simp only [radS_apply, RingCon.coe_bot]
  refine ⟨fun hrad ↦ ?_, fun heq M' _ _ _ ↦ heq ▸ (ann S M').refl b⟩
  have hM := hrad M hsimp
  rw [isFaithfulSemimodule_iff] at hfaith
  rw [ann_apply] at hM
  exact hfaith a b hM

/-! ### Lemma 4.2: Primitive congruences (`main.tex` lines 427–443) -/

/-- A two-sided congruence `σ` on `S` is `m`-primitive if and only if `σ = ann S M` for some
minimal right `S`-semimodule `M`. -/
theorem isMPrimitive_quotient_iff_exists_ann {S : Type u} [NonUnitalSemiring S] (σ : RingCon S) :
    IsMPrimitive σ.Quotient ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M),
        IsMinimalSemimodule S M ∧ σ = ann S M := by
  rw [isMPrimitive_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hadd, _, hmin, hfaith⟩
    let _ : RightSemimodule S M := comapRightSemimodule (ringConMkNonUnital σ)
    refine ⟨M, hadd, inferInstance,
      (isMinimalSemimodule_iff_comap_surjective (ringConMkNonUnital σ)
        (fun q ↦ Quotient.exists_rep q)).mp hmin,
      ann_comap_mk_eq_of_faithful σ hfaith⟩
  · rintro ⟨M, hadd, _, hmin, rfl⟩
    let _ : RightSemimodule (ann S M).Quotient M :=
      rightSemimoduleQuotientOfLeAnn (le_refl (ann S M))
    refine ⟨M, hadd, inferInstance,
      (isMinimalSemimodule_iff_comap_surjective (ringConMkNonUnital (ann S M))
        (fun q ↦ Quotient.exists_rep q)).mpr hmin, ?_⟩
    rw [isFaithfulSemimodule_iff]
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound ((ann_apply a b).mpr hq)

/-- A two-sided congruence `σ` on `S` is `m`-primitive if and only if `σ = ρ.residual` for some
`m`-regular right congruence `ρ` on `S`. -/
theorem isMPrimitive_quotient_iff_exists_residual {S : Type u} [NonUnitalSemiring S]
    (σ : RingCon S) :
    IsMPrimitive σ.Quotient ↔ ∃ ρ : RightCon S, ρ.IsMRegular ∧ σ = ρ.residual := by
  rw [isMPrimitive_quotient_iff_exists_ann]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, _, _, hmin, rfl⟩
    exact exists_isMRegular_residual_eq_ann hmin
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.Quotient, inferInstance, inferInstance, quotient_isMinimal_of_isMRegular hρ,
      residual_eq_ann_quotient ρ⟩

/-- A two-sided congruence `σ` on `S` is `s`-primitive if and only if `σ = ann S M` for some
simple right `S`-semimodule `M`. -/
theorem isSPrimitive_quotient_iff_exists_ann {S : Type u} [NonUnitalSemiring S] (σ : RingCon S) :
    IsSPrimitive σ.Quotient ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : RightSemimodule S M),
        IsSimpleSemimodule S M ∧ σ = ann S M := by
  rw [isSPrimitive_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hadd, _, hsimp, hfaith⟩
    let _ : RightSemimodule S M := comapRightSemimodule (ringConMkNonUnital σ)
    refine ⟨M, hadd, inferInstance,
      (isSimpleSemimodule_iff_comap_surjective (ringConMkNonUnital σ)
        (fun q ↦ Quotient.exists_rep q)).mp hsimp,
      ann_comap_mk_eq_of_faithful σ hfaith⟩
  · rintro ⟨M, hadd, _, hsimp, rfl⟩
    let _ : RightSemimodule (ann S M).Quotient M :=
      rightSemimoduleQuotientOfLeAnn (le_refl (ann S M))
    refine ⟨M, hadd, inferInstance,
      (isSimpleSemimodule_iff_comap_surjective (ringConMkNonUnital (ann S M))
        (fun q ↦ Quotient.exists_rep q)).mpr hsimp, ?_⟩
    rw [isFaithfulSemimodule_iff]
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound ((ann_apply a b).mpr hq)

/-- A two-sided congruence `σ` on `S` is `s`-primitive if and only if `σ = ρ.residual` for some
`s`-regular right congruence `ρ` on `S`. -/
theorem isSPrimitive_quotient_iff_exists_residual {S : Type u} [NonUnitalSemiring S]
    (σ : RingCon S) :
    IsSPrimitive σ.Quotient ↔ ∃ ρ : RightCon S, ρ.IsSRegular ∧ σ = ρ.residual := by
  rw [isSPrimitive_quotient_iff_exists_ann]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, _, _, hsimp, rfl⟩
    exact exists_isSRegular_residual_eq_ann hsimp
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.Quotient, inferInstance, inferInstance, quotient_isSimple_of_isSRegular hρ,
      residual_eq_ann_quotient ρ⟩

/-! ### Corollary 4.3: Internal characterization of primitivity (`main.tex` lines 446–454) -/

/-- A non-unital semiring `S` is `m`-primitive if and only if there exists an `m`-regular right
congruence `ρ` on `S` with `ρ.residual = ⊥`. -/
theorem isMPrimitive_iff_exists_residual_eq_bot {S : Type u} [NonUnitalSemiring S] :
    IsMPrimitive S ↔ ∃ ρ : RightCon S, ρ.IsMRegular ∧ ρ.residual = ⊥ := by
  let e := ringEquivQuotientBot S
  have hiff : IsMPrimitive S ↔ IsMPrimitive (⊥ : RingCon S).Quotient :=
    ⟨isMPrimitive_of_ringEquiv e.symm, isMPrimitive_of_ringEquiv e⟩
  rw [hiff, isMPrimitive_quotient_iff_exists_residual]
  simp only [eq_comm]

/-- A non-unital semiring `S` is `s`-primitive if and only if there exists an `s`-regular right
congruence `ρ` on `S` with `ρ.residual = ⊥`. -/
theorem isSPrimitive_iff_exists_residual_eq_bot {S : Type u} [NonUnitalSemiring S] :
    IsSPrimitive S ↔ ∃ ρ : RightCon S, ρ.IsSRegular ∧ ρ.residual = ⊥ := by
  let e := ringEquivQuotientBot S
  have hiff : IsSPrimitive S ↔ IsSPrimitive (⊥ : RingCon S).Quotient :=
    ⟨isSPrimitive_of_ringEquiv e.symm, isSPrimitive_of_ringEquiv e⟩
  rw [hiff, isSPrimitive_quotient_iff_exists_residual]
  simp only [eq_comm]

/-! ### Theorem 4.4: Commutative primitive semirings (`main.tex` lines 457–473) -/

/-- On a commutative non-unital semiring, the residual of any regular right congruence equals the
congruence itself. -/
theorem comm_regular_residual_eq_self {S : Type*} [NonUnitalCommSemiring S]
    {ρ : RightCon S} (hreg : ρ.IsRegular) :
    ringConToRightCon ρ.residual = ρ := by
  rw [RightCon.isRegular_def] at hreg
  rcases hreg with ⟨e, he⟩
  ext a b
  rw [ringConToRightCon_apply, RightCon.residual_apply]
  refine ⟨fun hres ↦ ?_, fun hab s ↦ ?_⟩
  · exact ρ.trans (ρ.symm (he a)) (ρ.trans (hres e) (he b))
  · rw [mul_comm s a, mul_comm s b]
    exact ρ.mul_right s hab

private theorem semifield_isMinimalSemimodule {K : Type*} [Semifield K] :
    @IsMinimalSemimodule K K _ _ NonUnitalSemiring.toRightSemimodule := by
  let _ : RightSemimodule K K := NonUnitalSemiring.toRightSemimodule
  rw [isMinimalSemimodule_def]
  refine ⟨⟨1, 1, by simp⟩, fun N ↦ ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    have hex : ∃ m ∈ N, m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hN
      ext m
      rw [RightSubsemimodule.mem_bot]
      exact ⟨fun hm ↦ hall m hm, fun h0 ↦ h0 ▸ N.zero_mem⟩
    rcases hex with ⟨m, hmN, hm0⟩
    ext x
    refine ⟨fun _ ↦ RightSubsemimodule.mem_top x, fun _ ↦ ?_⟩
    have hx : x = rsmul m (m⁻¹ * x) := by
      rw [NonUnitalSemiring.rsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
    rw [hx]
    exact N.rsmul_mem (m⁻¹ * x) hmN

private theorem semifield_isMPrimitive {K : Type u} [Semifield K] : IsMPrimitive K := by
  rw [isMPrimitive_def]
  refine ⟨K, inferInstance, NonUnitalSemiring.toRightSemimodule,
    semifield_isMinimalSemimodule, ?_⟩
  rw [isFaithfulSemimodule_iff]
  intro s₁ s₂ hs
  simpa using hs 1

private theorem field_isCongruenceSimple {K : Type*} [Field K] : IsCongruenceSimple K := by
  rw [isCongruenceSimple_def]
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases hc : c = ⊥
  · exact Or.inl hc
  · right
    have hex : ∃ a b : K, c a b ∧ a ≠ b := by
      by_contra hall
      push Not at hall
      apply hc
      ext a b
      exact ⟨fun h ↦ hall a b h, fun h ↦ h ▸ c.refl a⟩
    rcases hex with ⟨a, b, hab, hne⟩
    have hc0 : c (a - b) 0 := by
      simpa [sub_eq_add_neg] using c.add hab (c.refl (-b))
    have hc1 : c 1 0 := by
      have hmul := c.mul hc0 (c.refl (a - b)⁻¹)
      rwa [zero_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne)] at hmul
    ext x y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : c x 0 := by simpa using c.mul hc1 (c.refl x)
    have hy : c y 0 := by simpa using c.mul hc1 (c.refl y)
    exact c.trans hx (c.symm hy)

/-- A commutative non-unital semiring `S` is `m`-primitive if and only if it is a semifield. -/
theorem comm_isMPrimitive_iff_isSemifield {S : Type u} [inst : NonUnitalCommSemiring S] :
    IsMPrimitive S ↔ ∃ sf : Semifield S, sf.toNonUnitalSemiring = inst.toNonUnitalSemiring := by
  classical
  refine ⟨fun hprim ↦ ?_, fun ⟨sf, hsf⟩ ↦ hsf ▸ @semifield_isMPrimitive S sf⟩
  rw [isMPrimitive_iff_exists_residual_eq_bot] at hprim
  rcases hprim with ⟨ρ, hρ, hres⟩
  rw [RightCon.isMRegular_def] at hρ
  have hρ_bot : ρ = ⊥ :=
    (comm_regular_residual_eq_self hρ.1).symm.trans (by rw [hres, ringConToRightCon_bot])
  rw [hρ_bot, RightCon.isRegular_def, RightIdeal.isMaximalSaturated_def] at hρ
  rcases hρ with ⟨⟨e, he⟩, _, hzero_ne, hmax⟩
  have hmul_e : ∀ s : S, s * e = s := fun s ↦ by rw [mul_comm, he s]
  have he_ne : e ≠ 0 := by
    intro he0
    apply hzero_ne
    ext s
    refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
    rw [RightIdeal.mem_zeroIdeal_iff, RightCon.bot_apply]
    calc
      s = e * s := (he s).symm
      _ = 0 * s := by rw [he0]
      _ = 0 := zero_mul s
  have hinv : ∀ a : S, a ≠ 0 → ∃ b : S, a * b = e := by
    intro a ha
    let aS : RightIdeal S :=
      { carrier := {x : S | ∃ s : S, a * s = x}
        zero_mem' := ⟨0, mul_zero a⟩
        add_mem' := by
          rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
          exact ⟨s₁ + s₂, mul_add a s₁ s₂⟩
        mul_mem_right' := by
          rintro _ t ⟨s, rfl⟩
          exact ⟨s * t, (mul_assoc a s t).symm⟩ }
    have hsat : aS.IsSaturated (⊥ : RightCon S) := by
      rw [RightIdeal.isSaturated_def]
      intro s i hsi hi
      rw [RightCon.bot_apply] at hsi
      rwa [hsi]
    have hle : RightIdeal.zeroIdeal (⊥ : RightCon S) ≤ aS := by
      intro s hs
      rw [RightIdeal.mem_zeroIdeal_iff, RightCon.bot_apply] at hs
      rw [hs]
      exact aS.zero_mem
    rcases hmax aS hsat hle with hbot | htop
    · exfalso
      have ha_mem : a ∈ aS := ⟨e, hmul_e a⟩
      rw [hbot, RightIdeal.mem_zeroIdeal_iff, RightCon.bot_apply] at ha_mem
      exact ha ha_mem
    · have he_mem : e ∈ (⊤ : RightIdeal S) := RightIdeal.mem_top e
      rw [← htop] at he_mem
      exact he_mem
  let sr : Semiring S :=
    { toAddCommMonoid := inst.toAddCommMonoid
      toMul := inst.toMul
      left_distrib := inst.left_distrib
      right_distrib := inst.right_distrib
      zero_mul := inst.zero_mul
      mul_zero := inst.mul_zero
      mul_assoc := inst.mul_assoc
      one := e
      one_mul := he
      mul_one := hmul_e }
  let sf : Semifield S :=
    { toSemiring := sr
      mul_comm := inst.mul_comm
      exists_pair_ne := ⟨e, 0, he_ne⟩
      inv := fun a ↦ if ha : a = 0 then 0 else Classical.choose (hinv a ha)
      mul_inv_cancel := fun a ha ↦ by
        split_ifs with h0
        · exact absurd h0 ha
        · exact Classical.choose_spec (hinv a ha)
      inv_zero := by simp
      nnqsmul := _ }
  exact ⟨sf, rfl⟩

private theorem congruenceSimple_semifield_isSPrimitive {K : Type u} [Semifield K]
    (hcs : IsCongruenceSimple K) : IsSPrimitive K := by
  rw [isSPrimitive_def]
  refine ⟨K, inferInstance, NonUnitalSemiring.toRightSemimodule, ?_, ?_⟩
  · rw [isSimpleSemimodule_def]
    refine ⟨semifield_isMinimalSemimodule, fun θ ↦ ?_⟩
    let c : RingCon K :=
      { r := θ
        iseqv := θ.iseqv
        add' := fun h₁ h₂ ↦ θ.add h₁ h₂
        mul' := fun {w x y z} h₁ h₂ ↦ by
          have h1 : θ (w * y) (x * y) := θ.rsmul_compat y h₁
          have h2 : θ (y * x) (z * x) := θ.rsmul_compat x h₂
          rw [mul_comm y x, mul_comm z x] at h2
          exact θ.trans h1 h2 }
    rw [isCongruenceSimple_def] at hcs
    rcases hcs.2 c with hbot | htop
    · left
      ext a b
      rw [RingCon.ext_iff] at hbot
      exact hbot a b
    · right
      ext a b
      rw [RingCon.ext_iff] at htop
      exact htop a b
  · rw [isFaithfulSemimodule_iff]
    intro s₁ s₂ hs
    simpa using hs 1

/-- A commutative non-unital semiring `S` is `s`-primitive if and only if it is a
congruence-simple semifield. -/
theorem comm_isSPrimitive_iff_congruenceSimple_semifield {S : Type u}
    [inst : NonUnitalCommSemiring S] :
    IsSPrimitive S ↔
      IsCongruenceSimple S ∧
        ∃ sf : Semifield S, sf.toNonUnitalSemiring = inst.toNonUnitalSemiring := by
  refine ⟨fun hprim ↦ ?_, fun ⟨hcs, sf, hsf⟩ ↦ ?_⟩
  · have hmprim : IsMPrimitive S := by
      rw [isSPrimitive_def] at hprim
      rw [isMPrimitive_def]
      rcases hprim with ⟨M, hadd, hmod, hsimp, hfaith⟩
      exact ⟨M, hadd, hmod, hsimp.isMinimal, hfaith⟩
    obtain ⟨sf, hsf⟩ := comm_isMPrimitive_iff_isSemifield.mp hmprim
    rw [isSPrimitive_iff_exists_residual_eq_bot] at hprim
    rcases hprim with ⟨ρ, hρ, hres⟩
    rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def] at hρ
    have hρ_bot : ρ = ⊥ :=
      (comm_regular_residual_eq_self hρ.1.1).symm.trans (by rw [hres, ringConToRightCon_bot])
    rw [hρ_bot, RightCon.isRegular_def] at hρ
    refine ⟨?_, sf, hsf⟩
    rw [isCongruenceSimple_def]
    refine ⟨?_, fun c ↦ ?_⟩
    · have hzero : @Zero.zero S sf.toZero = @Zero.zero S inst.toZero :=
        congrArg (fun r ↦ @Zero.zero S r.toZero) hsf
      have hne : @Zero.zero S sf.toZero ≠ @One.one S sf.toOne := fun h01 ↦ by
        obtain ⟨x, y, hxy⟩ := sf.exists_pair_ne
        apply hxy
        calc
          x = @Mul.mul S sf.toMul (@One.one S sf.toOne) x := (sf.one_mul x).symm
          _ = @Mul.mul S sf.toMul (@Zero.zero S sf.toZero) x := by rw [← h01]
          _ = @Zero.zero S sf.toZero := sf.zero_mul x
          _ = @Mul.mul S sf.toMul (@Zero.zero S sf.toZero) y := (sf.zero_mul y).symm
          _ = @Mul.mul S sf.toMul (@One.one S sf.toOne) y := by rw [h01]
          _ = y := sf.one_mul y
      exact ⟨@One.one S sf.toOne, @Zero.zero S inst.toZero, fun h ↦ hne (hzero.trans h.symm)⟩
    · let φ : RightCon S := ringConToRightCon c
      have hφreg : φ.IsRegular := by
        rw [RightCon.isRegular_def]
        rcases hρ.1.1 with ⟨e, he⟩
        refine ⟨e, fun s ↦ (@ringConToRightCon_apply S inst.toNonUnitalSemiring c _ s).mpr ?_⟩
        have hes : @Mul.mul S inst.toMul e s = s := he s
        exact @Eq.subst S (fun x ↦ c x s) _ _ hes.symm (@RingCon.refl S inst.toAdd inst.toMul c s)
      have hbot_le : (⊥ : RightCon S) ≤ φ := fun _ _ hab ↦ hab ▸ φ.refl _
      rcases hρ.1.2.2 φ hφreg hbot_le with hbot | htop
      · left
        apply @RingCon.ext S inst.toAdd inst.toMul
        intro a b
        have h := RightCon.ext_iff.mp hbot a b
        simpa [φ] using h
      · right
        apply @RingCon.ext S inst.toAdd inst.toMul
        intro a b
        have h := RightCon.ext_iff.mp htop a b
        simpa [φ] using h
  · have hcs' : @IsCongruenceSimple S sf.toNonUnitalSemiring := hsf.symm ▸ hcs
    exact hsf ▸ @congruenceSimple_semifield_isSPrimitive S sf hcs'

/-! ### Theorem 4.5: Congruence-simple semifields with > 2 elements (`main.tex` lines 478–485) -/

@[instance_reducible]
private noncomputable def semifieldToField {S : Type*} (sf : Semifield S) (negFn : S → S)
    (negAddCancel : ∀ a : S, @Add.add S sf.toAdd (negFn a) a = @Zero.zero S sf.toZero) :
    Field S :=
  let _ : Semiring S := sf.toSemiring
  let _ : Neg S := ⟨negFn⟩
  let _ : Sub S := ⟨fun a b ↦ @Add.add S sf.toAdd a (negFn b)⟩
  let _ : ZSMul S := ⟨zsmulRec⟩
  let r : Ring S :=
    { neg_add_cancel := negAddCancel }
  let cr : CommRing S :=
    { toRing := r
      mul_comm := sf.mul_comm }
  { toCommRing := cr
    toInv := sf.toInv
    toDiv := sf.toDiv
    toZPow := sf.toZPow
    div_eq_mul_inv := sf.div_eq_mul_inv
    zpow_zero' := sf.zpow_zero'
    zpow_succ' := sf.zpow_succ'
    zpow_neg' := sf.zpow_neg'
    toNontrivial := sf.toNontrivial
    toNNRatCast := sf.toNNRatCast
    mul_inv_cancel := sf.mul_inv_cancel
    inv_zero := sf.inv_zero
    nnratCast_def := sf.nnratCast_def
    nnqsmul := sf.nnqsmul
    nnqsmul_def := sf.nnqsmul_def
    qsmul := _ }

/-- A semifield `S` with at least three elements is congruence-simple if and only if it is a
field. -/
theorem congruenceSimple_semifield_iff_isField {S : Type*} [sf : Semifield S]
    (h3 : ∃ a b c : S, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    IsCongruenceSimple S ↔ ∃ fld : Field S, @Field.toSemifield S fld = sf := by
  classical
  refine ⟨fun hcs ↦ ?_, fun ⟨fld, hfld⟩ ↦ ?_⟩
  · rw [isCongruenceSimple_def] at hcs
    let Z : TwoSidedIdeal S :=
      { carrier := {x : S | ∃ y : S, x + y = 0}
        zero_mem' := ⟨0, add_zero 0⟩
        add_mem' := by
          rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          refine ⟨y₁ + y₂, ?_⟩
          calc
            x₁ + x₂ + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂) := add_add_add_comm _ _ _ _
            _ = 0 := by rw [hy₁, hy₂, add_zero]
        mul_mem_right' := by
          rintro x s ⟨y, hy⟩
          exact ⟨y * s, by rw [← add_mul, hy, zero_mul]⟩
        mul_mem_left' := by
          rintro s x ⟨y, hy⟩
          exact ⟨s * y, by rw [← mul_add, hy, mul_zero]⟩ }
    rcases hcs.2 Z.bourneRingCon with hbot | htop
    · exfalso
      have hzsf : ∀ a b : S, a + b = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        have haZ : a ∈ Z := ⟨b, hab⟩
        have hc : Z.bourneRingCon a 0 := by
          rw [TwoSidedIdeal.bourneRingCon_apply]
          exact ⟨0, Z.zero_mem, a, haZ, by rw [add_zero, zero_add]⟩
        rw [hbot, RingCon.coe_bot] at hc
        refine ⟨hc, ?_⟩
        rw [hc, zero_add] at hab
        exact hab
      let ρ : RingCon S :=
        { r := fun x y ↦ (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0)
          iseqv :=
            ⟨fun x ↦ if hx : x = 0 then Or.inl ⟨hx, hx⟩ else Or.inr ⟨hx, hx⟩,
             by
               rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
               · exact Or.inl ⟨hy, hx⟩
               · exact Or.inr ⟨hy, hx⟩,
             by
               rintro x y z (⟨hx, hy⟩ | ⟨hx, hy⟩) (⟨hy', hz⟩ | ⟨hy', hz⟩)
               · exact Or.inl ⟨hx, hz⟩
               · exact absurd hy hy'
               · exact absurd hy' hy
               · exact Or.inr ⟨hx, hz⟩⟩
          add' := by
            rintro w x y z (⟨rfl, rfl⟩ | ⟨hw, hx⟩) (⟨rfl, rfl⟩ | ⟨hy, hz⟩)
            · exact Or.inl ⟨add_zero 0, add_zero 0⟩
            · exact Or.inr ⟨by simpa using hy, by simpa using hz⟩
            · exact Or.inr ⟨by simpa using hw, by simpa using hx⟩
            · exact Or.inr ⟨fun h ↦ hw (hzsf w y h).1, fun h ↦ hx (hzsf x z h).1⟩
          mul' := by
            rintro w x y z (⟨rfl, rfl⟩ | ⟨hw, hx⟩) (⟨rfl, rfl⟩ | ⟨hy, hz⟩)
            · exact Or.inl ⟨zero_mul 0, zero_mul 0⟩
            · exact Or.inl ⟨zero_mul y, zero_mul z⟩
            · exact Or.inl ⟨mul_zero w, mul_zero x⟩
            · exact Or.inr ⟨mul_ne_zero hw hy, mul_ne_zero hx hz⟩ }
      rcases hcs.2 ρ with hρbot | hρtop
      · rcases h3 with ⟨a, b, c, hab, hbc, hac⟩
        have hex : ∃ u v : S, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
          by_cases ha : a = 0
          · subst ha
            exact ⟨b, c, hab.symm, hac.symm, hbc⟩
          · by_cases hb : b = 0
            · subst hb
              exact ⟨a, c, ha, hbc.symm, hac⟩
            · exact ⟨a, b, ha, hb, hab⟩
        rcases hex with ⟨u, v, hu, hv, huv⟩
        have hρuv : ρ u v := Or.inr ⟨hu, hv⟩
        rw [hρbot, RingCon.coe_bot] at hρuv
        exact huv hρuv
      · have hρ10 : ρ 1 0 := by rw [hρtop]; trivial
        rcases hρ10 with ⟨h10, _⟩ | ⟨_, h00⟩
        · exact one_ne_zero h10
        · exact h00 rfl
    · have hneg : ∀ x : S, ∃ y : S, x + y = 0 := by
        intro x
        have hx : Z.bourneRingCon x 0 := by rw [htop]; trivial
        rw [TwoSidedIdeal.bourneRingCon_apply] at hx
        rcases hx with ⟨i₁, hi₁, i₂, ⟨y₂, hy₂⟩, hxi⟩
        refine ⟨i₁ + y₂, ?_⟩
        calc
          x + (i₁ + y₂) = (x + i₁) + y₂ := (add_assoc _ _ _).symm
          _ = (0 + i₂) + y₂ := by rw [hxi]
          _ = i₂ + y₂ := by rw [zero_add]
          _ = 0 := hy₂
      refine ⟨semifieldToField sf (fun x ↦ Classical.choose (hneg x)) (fun x ↦ ?_), by rfl⟩
      exact (sf.add_comm _ _).trans (Classical.choose_spec (hneg x))
  · have hnonunital : (@Field.toSemifield S fld).toNonUnitalSemiring = sf.toNonUnitalSemiring :=
      congrArg (fun r : Semifield S ↦ r.toNonUnitalSemiring) hfld
    exact (congrArg (@IsCongruenceSimple S) hnonunital).mp (@field_isCongruenceSimple S fld)

/-! ### Corollary 4.6: Commutative `s`-primitive semirings (`main.tex` lines 490–492) -/

/-- Every element of `BooleanSemifield` is either `0` or `1`. -/
theorem booleanSemifield_two_elems (x : BooleanSemifield) : x = 0 ∨ x = 1 := by
  cases hx : MaxTropical.untrop x with
  | bot => exact Or.inl (MaxTropical.untrop_injective hx)
  | coe u => cases u; exact Or.inr (MaxTropical.untrop_injective hx)

private theorem booleanSemifield_isSPrimitive : IsSPrimitive BooleanSemifield := by
  let sfB : Semifield BooleanSemifield := MaxTropical.instSemifieldWithBot
  rw [comm_isSPrimitive_iff_congruenceSimple_semifield]
  refine ⟨?_, sfB, rfl⟩
  rw [isCongruenceSimple_def]
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases hc : c 1 0
  · right
    ext x y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases booleanSemifield_two_elems x with rfl | rfl <;>
      rcases booleanSemifield_two_elems y with rfl | rfl
    · exact c.refl 0
    · exact c.symm hc
    · exact hc
    · exact c.refl 1
  · left
    ext x y
    refine ⟨fun hxy ↦ ?_, fun heq ↦ heq ▸ c.refl x⟩
    rcases booleanSemifield_two_elems x with rfl | rfl <;>
      rcases booleanSemifield_two_elems y with rfl | rfl
    · rfl
    · exact absurd (c.symm hxy) hc
    · exact absurd hxy hc
    · rfl

/-- Every field is `s`-primitive. -/
theorem field_isSPrimitive {K : Type u} [Field K] : IsSPrimitive K :=
  comm_isSPrimitive_iff_congruenceSimple_semifield.mpr
    ⟨field_isCongruenceSimple, @Field.toSemifield K _, rfl⟩

private def twoElemSemifieldEquivBoolean {S : Type u} [Semifield S] [DecidableEq S]
    (h2 : ∀ x : S, x = 0 ∨ x = 1) (h11 : (1 : S) + 1 = 1) :
    S ≃+* BooleanSemifield where
  toFun x := if x = 0 then 0 else 1
  invFun y := if y = 0 then 0 else 1
  left_inv x := by rcases h2 x with rfl | rfl <;> simp
  right_inv y := by rcases booleanSemifield_two_elems y with rfl | rfl <;> simp
  map_mul' x y := by rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> simp
  map_add' x y := by
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl
    · simp
    · simp
    · simp
    · simp [h11]

/-- A commutative non-unital semiring `S` is `s`-primitive if and only if it is either isomorphic
to the two-element Boolean semifield `BooleanSemifield` or is a field. -/
theorem comm_isSPrimitive_iff_boolean_or_field {S : Type u} [inst : NonUnitalCommSemiring S] :
    IsSPrimitive S ↔
      Nonempty (S ≃+* BooleanSemifield) ∨
        ∃ fld : Field S,
          (@Field.toSemifield S fld).toNonUnitalSemiring = inst.toNonUnitalSemiring := by
  classical
  refine ⟨fun hprim ↦ ?_, ?_⟩
  · rw [comm_isSPrimitive_iff_congruenceSimple_semifield] at hprim
    rcases hprim with ⟨hcs, sf, hsf⟩
    have hcs_sf : @IsCongruenceSimple S sf.toNonUnitalSemiring := hsf.symm ▸ hcs
    by_cases h3 : ∃ a b c : S, a ≠ b ∧ b ≠ c ∧ a ≠ c
    · right
      obtain ⟨fld, hfld⟩ := (congruenceSimple_semifield_iff_isField (sf := sf) h3).mp hcs_sf
      exact ⟨fld, (congrArg (fun r : Semifield S ↦ r.toNonUnitalSemiring) hfld).trans hsf⟩
    · have h01_sf : @Zero.zero S sf.toZero ≠ @One.one S sf.toOne := fun h01 ↦ by
        obtain ⟨x, y, hxy⟩ := sf.exists_pair_ne
        apply hxy
        calc
          x = @Mul.mul S sf.toMul (@One.one S sf.toOne) x := (sf.one_mul x).symm
          _ = @Mul.mul S sf.toMul (@Zero.zero S sf.toZero) x := by rw [← h01]
          _ = @Zero.zero S sf.toZero := sf.zero_mul x
          _ = @Mul.mul S sf.toMul (@Zero.zero S sf.toZero) y := (sf.zero_mul y).symm
          _ = @Mul.mul S sf.toMul (@One.one S sf.toOne) y := by rw [h01]
          _ = y := sf.one_mul y
      have h2 : ∀ x : S, x = @Zero.zero S sf.toZero ∨ x = @One.one S sf.toOne := by
        intro x
        by_contra h
        push Not at h
        exact h3 ⟨x, @Zero.zero S sf.toZero, @One.one S sf.toOne, h.1, h01_sf, h.2⟩
      rcases h2 (@Add.add S sf.toAdd (@One.one S sf.toOne) (@One.one S sf.toOne)) with h11 | h11
      · right
        refine ⟨semifieldToField sf id (fun x ↦ ?_), hsf⟩
        rcases h2 x with hx | hx
        · rw [hx]; exact sf.add_zero _
        · rw [hx]; exact h11
      · left
        have e' : @RingEquiv S BooleanSemifield inst.toMul _ inst.toAdd _ :=
          hsf ▸ @twoElemSemifieldEquivBoolean S sf (Classical.decEq S) h2 h11
        exact ⟨e'⟩
  · rintro (he | ⟨fld, hfld⟩)
    · obtain ⟨e⟩ := he
      exact isSPrimitive_of_ringEquiv_zero e booleanSemifield_isSPrimitive
    · exact (congrArg (@IsSPrimitive S) hfld).mp (@field_isSPrimitive S fld)

end

end Papers.arxiv_2306_16417
