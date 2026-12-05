module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.GroupTheory.Congruence.Hom
public import Papers.arxiv_2304_07290.ClassicalRelations

/-!
# Classical Semigroups, Congruences, and Ordered Semigroups

This module formalizes the classical semigroup theory, congruence isomorphism theorems, and
ordered semigroup isomorphism theorems from Section 2.2 (`ch-msa-22`) of Mitrović, Hounkonnou,
and Catarino, *Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`).

## Main declarations

* `relMonoid`, `instMonoidSetRel`, `prop_ch_msa_200`: the monoid structure `(SetRel X X, ○)` on
  homogeneous binary relations under relational composition.
* `cayleyGroupHom`, `cayleyGroupHom_injective`, `thm_cayley_group`, `cayleySemigroupHom`,
  `cayleySemigroupHom_injective`, `thm_cayley_semigroup`: Cayley's embedding theorems for groups
  and semigroups.
* `IsMulLeftCompat`, `IsMulRightCompat`, `IsMulCompat`, `lemma_ch_msart_3_l1`: left, right, and
  two-sided multiplicative compatibility of binary relations and their equivalence for quasiorders.
* `conOfSetoid`, `conToSetRel`, `thm_sth21`, `conMulLift`, `conKerLift`, `thm_sth2_n_i`,
  `thm_sth2_n_i_equiv`, `thm_sth2_n_ii`: quotient semigroups and the first and second isomorphism
  theorems for semigroups.
* `IsQuasiorderedSemigroup`, `IsOrderedSemigroup`, `birkhoffCon`, `birkhoffConOrderRel`,
  `birkhoffConOrderBijection`, `lemma_msart_3_bl`: quasiordered and ordered semigroups and
  Birkhoff's lemma for semigroups.
* `kerConOrderRel`, `kerConOrderBijection`, `thm_d_msart_3_11_i`, `thm_d_msart_3_11_range_mulEquiv`,
  `thm_d_msart_3_11_range_orderBijection`, `thm_d_msart_3_11_ii`,
  `thm_d_msart_3_11_iii_orderBijection`, `thm_d_msart_3_11_iii`: the first isomorphism theorem for
  ordered semigroups.
* `thm_d_msart_3_111_i`, `thm_d_msart_3_111_lift`, `thm_d_msart_3_111_isotone`,
  `thm_d_msart_3_111_unique`, `thm_d_msart_3_111_injective_iff`, `thm_d_msart_3_111_repaired`:
  repaired second isomorphism theorem for ordered semigroups.

## Source correspondence

* Section 2.2.1 (`ch-msa-221`, lines 721–795): `relMonoid`, `prop_ch_msa_200` (`ch-msa-200`),
  `thm_cayley_group`, `thm_cayley_semigroup`.
* Section 2.2.2 (`ch-msa-222`, lines 804–855; Appendix lines 2883–2919): `IsMulLeftCompat`,
  `IsMulRightCompat`, `IsMulCompat`, `lemma_ch_msart_3_l1` (`ch-msart-3-l1`), `thm_sth21`
  (`sth21`), `thm_sth2_n_i`, `thm_sth2_n_i_equiv`, `thm_sth2_n_ii` (`sth2-n`).
* Section 2.2.4 (`ch-msa-224`, lines 860–932; Appendix lines 2921–2948):
  `IsQuasiorderedSemigroup`, `IsOrderedSemigroup`, `birkhoffCon`, `lemma_msart_3_bl`
  (`msart-3-bl`), `thm_d_msart_3_11_i`–`thm_d_msart_3_11_iii` (`d-msart-3-11`),
  `thm_d_msart_3_111_repaired` (`d-msart-3-111`).

## Source notes

* In `d-msart-3-11`, the ambient order relation `ρ` on `S` is unused in the hypotheses and proof,
  so `thm_d_msart_3_11_i`–`iii` omit it and strictly generalize the statement.
* In `d-msart-3-111`, the induced homomorphism `S / ε_ρ → T` is not injective in general when
  only `ρ ⊆ η_f` is assumed; `thm_d_msart_3_111_repaired` establishes unique isotone
  factorization together with the exact injectivity criterion `Con.ker f ≤ birkhoffCon ρ hρ`.
-/

@[expose] public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Section 2.2.1: Monoid of binary relations and Cayley theorems -/

section SemigroupsAndCayley

universe u

/-- Explicit monoid structure on homogeneous binary relations `SetRel X X` under relational
composition `SetRel.comp` with identity `SetRel.id`. -/
@[instance_reducible]
def relMonoid (X : Type*) : Monoid (SetRel X X) where
  mul := SetRel.comp
  mul_assoc := SetRel.comp_assoc
  one := SetRel.id
  one_mul := SetRel.id_comp
  mul_one := SetRel.comp_id

/-- Scoped monoid instance on `SetRel X X` under relational composition. -/
scoped instance instMonoidSetRel (X : Type*) : Monoid (SetRel X X) :=
  relMonoid X

/-- Proposition `ch-msa-200`: `(SetRel X X, ○)` is a monoid with identity `SetRel.id`. -/
theorem prop_ch_msa_200 (X : Type*) :
    (∀ ρ σ τ : SetRel X X, (ρ ○ σ) ○ τ = ρ ○ (σ ○ τ)) ∧
      (∀ ρ : SetRel X X, SetRel.id ○ ρ = ρ) ∧
      (∀ ρ : SetRel X X, ρ ○ SetRel.id = ρ) :=
  ⟨fun ρ σ τ ↦ (relMonoid X).mul_assoc ρ σ τ,
   fun ρ ↦ (relMonoid X).one_mul ρ,
   fun ρ ↦ (relMonoid X).mul_one ρ⟩

/-- Left regular representation `a ↦ (x ↦ a * x)` of a group `G` into `Equiv.Perm G`. -/
def cayleyGroupHom (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := Equiv.mulLeft_one
  map_mul' := Equiv.mulLeft_mul

@[simp]
theorem cayleyGroupHom_apply {G : Type*} [Group G] (a x : G) :
    cayleyGroupHom G a x = a * x :=
  rfl

/-- The left regular representation `cayleyGroupHom G` is injective. -/
theorem cayleyGroupHom_injective (G : Type*) [Group G] :
    Function.Injective (cayleyGroupHom G) := by
  intro a b h
  have h1 : cayleyGroupHom G a 1 = cayleyGroupHom G b 1 := DFunLike.congr_fun h 1
  simpa using h1

/-- Cayley's theorem for groups: every group `G` admits an injective monoid homomorphism into
the symmetric group `Equiv.Perm X` for some `X` (namely `X = G`). -/
theorem thm_cayley_group (G : Type u) [Group G] :
    ∃ (X : Type u) (φ : G →* Equiv.Perm X), Function.Injective φ :=
  ⟨G, cayleyGroupHom G, cayleyGroupHom_injective G⟩

/-- Left regular representation `a ↦ (x ↦ (a : WithOne S) * x)` of a semigroup `S` into
`Function.End (WithOne S)`. -/
def cayleySemigroupHom (S : Type*) [Semigroup S] : S →ₙ* Function.End (WithOne S) where
  toFun a := fun x ↦ (a : WithOne S) * x
  map_mul' a b := by
    funext x
    change ((a * b : S) : WithOne S) * x = (a : WithOne S) * ((b : WithOne S) * x)
    rw [WithOne.coe_mul, mul_assoc]

@[simp]
theorem cayleySemigroupHom_apply {S : Type*} [Semigroup S] (a : S) (x : WithOne S) :
    (cayleySemigroupHom S a : WithOne S → WithOne S) x = (a : WithOne S) * x :=
  rfl

/-- The left regular representation `cayleySemigroupHom S` is injective. -/
theorem cayleySemigroupHom_injective (S : Type*) [Semigroup S] :
    Function.Injective (cayleySemigroupHom S) := by
  intro a b h
  have h1 : (cayleySemigroupHom S a : WithOne S → WithOne S) 1 =
      (cayleySemigroupHom S b : WithOne S → WithOne S) 1 := congrFun h 1
  simpa using h1

/-- Cayley's theorem for semigroups: every semigroup `S` admits an injective semigroup homomorphism
into the full transformation monoid `Function.End X` for some `X` (namely `X = WithOne S`). -/
theorem thm_cayley_semigroup (S : Type u) [Semigroup S] :
    ∃ (X : Type u) (φ : S →ₙ* Function.End X), Function.Injective φ :=
  ⟨WithOne S, cayleySemigroupHom S, cayleySemigroupHom_injective S⟩

end SemigroupsAndCayley

/-! ### Section 2.2.2: Compatibility, congruences, and semigroup isomorphism theorems -/

section CongruencesAndQuotients

variable {S T : Type*}

/-- Left compatibility of `ρ : SetRel S S` with multiplication: `(x, y) ∈ ρ → (z * x, z * y) ∈ ρ`.
-/
def IsMulLeftCompat [Mul S] (ρ : SetRel S S) : Prop :=
  ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (z * x, z * y) ∈ ρ

@[simp, grind =]
theorem isMulLeftCompat_iff [Mul S] (ρ : SetRel S S) :
    IsMulLeftCompat ρ ↔ ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (z * x, z * y) ∈ ρ :=
  Iff.rfl

/-- Right compatibility of `ρ : SetRel S S` with multiplication:
`(x, y) ∈ ρ → (x * z, y * z) ∈ ρ`. -/
def IsMulRightCompat [Mul S] (ρ : SetRel S S) : Prop :=
  ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (x * z, y * z) ∈ ρ

@[simp, grind =]
theorem isMulRightCompat_iff [Mul S] (ρ : SetRel S S) :
    IsMulRightCompat ρ ↔ ∀ ⦃x y z : S⦄, (x, y) ∈ ρ → (x * z, y * z) ∈ ρ :=
  Iff.rfl

/-- Two-sided compatibility of `ρ : SetRel S S` with multiplication:
`(x, y) ∈ ρ → (s, t) ∈ ρ → (x * s, y * t) ∈ ρ`. -/
def IsMulCompat [Mul S] (ρ : SetRel S S) : Prop :=
  ∀ ⦃x y s t : S⦄, (x, y) ∈ ρ → (s, t) ∈ ρ → (x * s, y * t) ∈ ρ

@[simp, grind =]
theorem isMulCompat_iff [Mul S] (ρ : SetRel S S) :
    IsMulCompat ρ ↔ ∀ ⦃x y s t : S⦄, (x, y) ∈ ρ → (s, t) ∈ ρ → (x * s, y * t) ∈ ρ :=
  Iff.rfl

/-- Multiplicative compatibility is preserved under taking the inverse relation `ρ.inv`. -/
theorem isMulCompat_inv [Mul S] {ρ : SetRel S S} (h : IsMulCompat ρ) : IsMulCompat ρ.inv :=
  fun _ _ _ _ h₁ h₂ ↦ h h₁ h₂

/-- A reflexive compatible relation is left compatible. -/
theorem isMulLeftCompat_of_compat [Mul S] {ρ : SetRel S S} [ρ.IsRefl]
    (h : IsMulCompat ρ) : IsMulLeftCompat ρ :=
  fun _ _ z hxy ↦ h (ρ.refl z) hxy

/-- A reflexive compatible relation is right compatible. -/
theorem isMulRightCompat_of_compat [Mul S] {ρ : SetRel S S} [ρ.IsRefl]
    (h : IsMulCompat ρ) : IsMulRightCompat ρ :=
  fun _ _ z hxy ↦ h hxy (ρ.refl z)

/-- A transitive left- and right-compatible relation is compatible. -/
theorem isMulCompat_of_left_right [Mul S] {ρ : SetRel S S} [ρ.IsTrans]
    (hl : IsMulLeftCompat ρ) (hr : IsMulRightCompat ρ) : IsMulCompat ρ :=
  fun _ _ _ _ hxy hst ↦ ρ.trans (hr hxy) (hl hst)

/-- Lemma `ch-msart-3-l1`: a quasiorder `ρ` on a magma (in particular a semigroup) `S` is
compatible with multiplication if and only if it is both left and right compatible. -/
theorem lemma_ch_msart_3_l1 [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)] :
    IsMulCompat ρ ↔ IsMulLeftCompat ρ ∧ IsMulRightCompat ρ :=
  ⟨fun h ↦ ⟨isMulLeftCompat_of_compat h, isMulRightCompat_of_compat h⟩,
   fun ⟨hl, hr⟩ ↦ isMulCompat_of_left_right hl hr⟩

/-- Builds a `Con S` from a `Setoid S` satisfying multiplicative compatibility. -/
def conOfSetoid [Mul S] (ε : Setoid S)
    (h : ∀ ⦃w x y z : S⦄, ε w x → ε y z → ε (w * y) (x * z)) : Con S where
  toSetoid := ε
  mul' := @fun _ _ _ _ h₁ h₂ ↦ h h₁ h₂

theorem conOfSetoid_toSetoid [Mul S] (ε : Setoid S)
    (h : ∀ ⦃w x y z : S⦄, ε w x → ε y z → ε (w * y) (x * z)) :
    (conOfSetoid ε h).toSetoid = ε :=
  rfl

@[simp]
theorem conOfSetoid_rel [Mul S] (ε : Setoid S)
    (h : ∀ ⦃w x y z : S⦄, ε w x → ε y z → ε (w * y) (x * z)) {x y : S} :
    conOfSetoid ε h x y ↔ ε x y :=
  Iff.rfl

/-- Views a congruence `c : Con S` as a binary relation `SetRel S S`. -/
def conToSetRel [Mul S] (c : Con S) : SetRel S S :=
  {p | c p.1 p.2}

@[simp, grind =]
theorem mem_conToSetRel_iff [Mul S] (c : Con S) {x y : S} :
    (x, y) ∈ conToSetRel c ↔ c x y :=
  Iff.rfl

/-- The relation `conToSetRel c` associated with a congruence `c : Con S` is an equivalence
relation. -/
theorem conToSetRel_isEquiv [Mul S] (c : Con S) :
    IsEquiv S (· ~[conToSetRel c] ·) where
  refl := c.refl
  symm _ _ := c.symm
  trans _ _ _ := c.trans

/-- The relation `conToSetRel c` associated with a congruence `c : Con S` is compatible with
multiplication. -/
theorem conToSetRel_isMulCompat [Mul S] (c : Con S) :
    IsMulCompat (conToSetRel c) :=
  fun _ _ _ _ h₁ h₂ ↦ c.mul h₁ h₂

/-- Theorem `sth21`: for a congruence `c` on a semigroup `S`, `c.Quotient` is a semigroup under
`(x : c.Quotient) * (y : c.Quotient) = ((x * y : S) : c.Quotient)` and `Con.mkMulHom c` is a
surjective semigroup homomorphism. -/
theorem thm_sth21 [Semigroup S] (c : Con S) :
    (∀ x y z : c.Quotient, (x * y) * z = x * (y * z)) ∧
      (∀ x y : S, Con.mkMulHom c x * Con.mkMulHom c y = Con.mkMulHom c (x * y)) ∧
      Function.Surjective (Con.mkMulHom c) :=
  ⟨mul_assoc, fun _ _ ↦ rfl, Quotient.mk''_surjective⟩

/-- Lifts a semigroup homomorphism `f : S →ₙ* T` along a congruence `c : Con S` satisfying
`c ≤ Con.ker f` to a semigroup homomorphism `c.Quotient →ₙ* T`. -/
def conMulLift [Mul S] [Mul T] (c : Con S) (f : S →ₙ* T) (h : c ≤ Con.ker f) :
    c.Quotient →ₙ* T where
  toFun q := Con.liftOn q f fun _ _ hab ↦ h hab
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun x y ↦ map_mul f x y

@[simp]
theorem conMulLift_coe [Mul S] [Mul T] (c : Con S) (f : S →ₙ* T) (h : c ≤ Con.ker f)
    (x : S) :
    conMulLift c f h (x : c.Quotient) = f x :=
  rfl

theorem conMulLift_mk [Mul S] [Mul T] (c : Con S) (f : S →ₙ* T) (h : c ≤ Con.ker f)
    (x : S) :
    conMulLift c f h (Con.mkMulHom c x) = f x :=
  rfl

theorem conMulLift_comp_mkMulHom [Mul S] [Mul T] (c : Con S) (f : S →ₙ* T)
    (h : c ≤ Con.ker f) :
    (conMulLift c f h).comp (Con.mkMulHom c) = f :=
  rfl

/-- Uniqueness of semigroup homomorphisms factoring `f : S →ₙ* T` through `Con.mkMulHom c`. -/
theorem conMulLift_unique [Mul S] [Mul T] (c : Con S) (f : S →ₙ* T) (h : c ≤ Con.ker f)
    (ψ : c.Quotient →ₙ* T) (hψ : ψ.comp (Con.mkMulHom c) = f) :
    ψ = conMulLift c f h := by
  ext q
  induction q using Con.induction_on with
  | _ x => exact DFunLike.congr_fun hψ x

/-- Exact injectivity criterion for `conMulLift c f h`: it is injective if and only if
`Con.ker f ≤ c`. -/
theorem conMulLift_injective_iff [Mul S] [Mul T] (c : Con S) (f : S →ₙ* T)
    (h : c ≤ Con.ker f) :
    Function.Injective (conMulLift c f h) ↔ Con.ker f ≤ c := by
  constructor
  · intro hinj x y hxy
    have hfx : f x = f y := hxy
    exact c.eq.mp <| hinj <|
      (conMulLift_coe c f h x).trans (hfx.trans (conMulLift_coe c f h y).symm)
  · intro hle q₁ q₂ hq
    refine Con.induction_on₂ q₁ q₂ (fun x y hxy ↦ ?_) hq
    exact c.eq.mpr (hle hxy)

/-- The canonical injective semigroup homomorphism `(Con.ker f).Quotient →ₙ* T` factoring
`f : S →ₙ* T`. -/
def conKerLift [Mul S] [Mul T] (f : S →ₙ* T) : (Con.ker f).Quotient →ₙ* T :=
  conMulLift (Con.ker f) f le_rfl

@[simp]
theorem conKerLift_coe [Mul S] [Mul T] (f : S →ₙ* T) (x : S) :
    conKerLift f (x : (Con.ker f).Quotient) = f x :=
  rfl

theorem conKerLift_mk [Mul S] [Mul T] (f : S →ₙ* T) (x : S) :
    conKerLift f (Con.mkMulHom (Con.ker f) x) = f x :=
  rfl

/-- The factored semigroup homomorphism `conKerLift f` is injective. -/
theorem conKerLift_injective [Mul S] [Mul T] (f : S →ₙ* T) :
    Function.Injective (conKerLift f) :=
  fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun _ _ h ↦ (Con.ker f).eq.2 h

/-- Relational representation `ker f = f.graph ○ f.graph.inv` for `Con.ker f`. -/
theorem conToSetRel_ker_eq [Mul S] [Mul T] (f : S →ₙ* T) :
    conToSetRel (Con.ker f) = (Function.graph f) ○ (Function.graph f).inv := by
  ext ⟨x, y⟩
  simp only [mem_conToSetRel_iff, Con.ker_rel, SetRel.mem_comp, SetRel.mem_inv,
    Function.mem_graph]
  exact ⟨fun h ↦ ⟨f x, rfl, h.symm⟩, fun ⟨_, hx, hy⟩ ↦ hx.trans hy.symm⟩

/-- Theorem `sth2-n` (i): for a semigroup homomorphism `f : S →ₙ* T`, `Con.ker f` equals
`f.graph ○ f.graph.inv`, `conKerLift f` is the unique semigroup homomorphism factoring `f` through
`Con.mkMulHom (Con.ker f)`, `conKerLift f` is injective, and `conKerLift f` is bijective whenever
`f` is surjective. -/
theorem thm_sth2_n_i [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    conToSetRel (Con.ker f) = (Function.graph f) ○ (Function.graph f).inv ∧
      Function.Injective (conKerLift f) ∧
      (conKerLift f).comp (Con.mkMulHom (Con.ker f)) = f ∧
      (∀ φ : (Con.ker f).Quotient →ₙ* T,
        φ.comp (Con.mkMulHom (Con.ker f)) = f → φ = conKerLift f) ∧
      (Function.Surjective f → Function.Bijective (conKerLift f)) := by
  refine ⟨conToSetRel_ker_eq f, conKerLift_injective f, rfl,
    fun φ hφ ↦ conMulLift_unique (Con.ker f) f le_rfl φ hφ, fun hf ↦ ?_⟩
  exact ⟨conKerLift_injective f, fun y ↦ let ⟨x, hx⟩ := hf y; ⟨(x : (Con.ker f).Quotient), hx⟩⟩

/-- Isomorphism `(Con.ker f).Quotient ≃* T` induced by a surjective semigroup homomorphism
`f : S →ₙ* T`. -/
noncomputable def thm_sth2_n_i_equiv [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (hf : Function.Surjective f) : (Con.ker f).Quotient ≃* T :=
  MulEquiv.ofBijective (conKerLift f) ((thm_sth2_n_i f).2.2.2.2 hf)

@[simp]
theorem thm_sth2_n_i_equiv_coe [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (hf : Function.Surjective f) (x : S) :
    thm_sth2_n_i_equiv f hf (x : (Con.ker f).Quotient) = f x :=
  rfl

/-- Theorem `sth2-n` (ii): if a congruence `c : Con S` satisfies `c ≤ Con.ker f`, then
`conMulLift c f h` is the unique semigroup homomorphism factoring `f` through `Con.mkMulHom c`. -/
theorem thm_sth2_n_ii [Semigroup S] [Semigroup T] (c : Con S) (f : S →ₙ* T)
    (h : c ≤ Con.ker f) :
    (conMulLift c f h).comp (Con.mkMulHom c) = f ∧
      ∀ φ : c.Quotient →ₙ* T, φ.comp (Con.mkMulHom c) = f → φ = conMulLift c f h :=
  ⟨rfl, fun φ hφ ↦ conMulLift_unique c f h φ hφ⟩

end CongruencesAndQuotients

/-! ### Section 2.2.4: Ordered semigroups and ordered semigroup isomorphism theorems -/

section OrderedSemigroups

variable {S T : Type*}

/-- A quasiordered semigroup `(S, ·; ρ)` is a semigroup equipped with a compatible quasiorder
(reflexive, transitive, and multiplicatively compatible relation). -/
def IsQuasiorderedSemigroup [Semigroup S] (ρ : SetRel S S) : Prop :=
  IsPreorder S (· ~[ρ] ·) ∧ IsMulCompat ρ

theorem isQuasiorderedSemigroup_def [Semigroup S] (ρ : SetRel S S) :
    IsQuasiorderedSemigroup ρ ↔ IsPreorder S (· ~[ρ] ·) ∧ IsMulCompat ρ :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiorderedSemigroup_iff [Semigroup S] (ρ : SetRel S S) :
    IsQuasiorderedSemigroup ρ ↔ ρ.IsRefl ∧ ρ.IsTrans ∧ IsMulCompat ρ :=
  ⟨fun ⟨hp, hc⟩ ↦ ⟨hp.toRefl, hp.toIsTrans, hc⟩,
   fun ⟨hr, ht, hc⟩ ↦ ⟨{ refl := hr.refl, trans := ht.trans }, hc⟩⟩

/-- An ordered semigroup `(S, ·; ρ)` is a semigroup equipped with a compatible partial order
(reflexive, antisymmetric, transitive, and multiplicatively compatible relation). -/
def IsOrderedSemigroup [Semigroup S] (ρ : SetRel S S) : Prop :=
  IsPartialOrder S (· ~[ρ] ·) ∧ IsMulCompat ρ

theorem isOrderedSemigroup_def [Semigroup S] (ρ : SetRel S S) :
    IsOrderedSemigroup ρ ↔ IsPartialOrder S (· ~[ρ] ·) ∧ IsMulCompat ρ :=
  Iff.rfl

@[simp, grind =]
theorem isOrderedSemigroup_iff [Semigroup S] (ρ : SetRel S S) :
    IsOrderedSemigroup ρ ↔
      ρ.IsRefl ∧ Std.Antisymm (· ~[ρ] ·) ∧ ρ.IsTrans ∧ IsMulCompat ρ :=
  ⟨fun ⟨hp, hc⟩ ↦ ⟨hp.toRefl, hp.toAntisymm, hp.toIsTrans, hc⟩,
   fun ⟨hr, ha, ht, hc⟩ ↦
     ⟨{ refl := hr.refl, antisymm := ha.antisymm, trans := ht.trans }, hc⟩⟩

/-- Every ordered semigroup is a quasiordered semigroup. -/
theorem isOrderedSemigroup_imp_quasiordered [Semigroup S] {ρ : SetRel S S}
    (h : IsOrderedSemigroup ρ) : IsQuasiorderedSemigroup ρ :=
  ⟨h.1.toIsPreorder, h.2⟩

/-- The inverse relation of a quasiordered semigroup is a quasiordered semigroup. -/
theorem isQuasiorderedSemigroup_inv [Semigroup S] {ρ : SetRel S S}
    (h : IsQuasiorderedSemigroup ρ) : IsQuasiorderedSemigroup ρ.inv :=
  ⟨@inv_isPreorder S ρ h.1, isMulCompat_inv h.2⟩

/-- The inverse relation of an ordered semigroup is an ordered semigroup. -/
theorem isOrderedSemigroup_inv [Semigroup S] {ρ : SetRel S S}
    (h : IsOrderedSemigroup ρ) : IsOrderedSemigroup ρ.inv :=
  ⟨@inv_isPartialOrder S ρ h.1, isMulCompat_inv h.2⟩

/-- Multiplicative compatibility of `σ` restricts to any subsemigroup `s : Subsemigroup T`. -/
theorem restrictRel_isMulCompat [Mul T] {σ : SetRel T T} (hσ : IsMulCompat σ)
    (s : Subsemigroup T) : IsMulCompat (restrictRel σ (s : Set T)) :=
  fun _ _ _ _ h₁ h₂ ↦ by
    rw [mem_restrictRel_iff] at h₁ h₂ ⊢
    exact hσ h₁ h₂

/-- Restricting a compatible partial order `σ` on `T` to a subsemigroup `s : Subsemigroup T`
yields an ordered semigroup. -/
theorem restrictRel_isOrderedSemigroup [Semigroup T] {σ : SetRel T T}
    [IsPartialOrder T (· ~[σ] ·)] (hσ : IsMulCompat σ) (s : Subsemigroup T) :
    IsOrderedSemigroup (restrictRel σ (s : Set T)) :=
  ⟨restrictRel_isPartialOrder σ (s : Set T), restrictRel_isMulCompat hσ s⟩

/-- The Birkhoff congruence `ε_ρ = ρ ∩ ρ.inv` associated with a compatible quasiorder `ρ`. -/
def birkhoffCon [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) : Con S :=
  conOfSetoid (birkhoffSetoid ρ) fun {_ _ _ _} h₁ h₂ ↦ by
    rw [birkhoffSetoid_apply] at h₁ h₂ ⊢
    exact ⟨hc h₁.1 h₂.1, hc h₁.2 h₂.2⟩

theorem birkhoffCon_toSetoid [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) :
    (birkhoffCon ρ hc).toSetoid = birkhoffSetoid ρ :=
  rfl

@[simp]
theorem birkhoffCon_rel_iff [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) {x y : S} :
    birkhoffCon ρ hc x y ↔ (x, y) ∈ ρ ∧ (y, x) ∈ ρ :=
  birkhoffSetoid_apply ρ

/-- The canonical quotient order `Θ̂_ρ = ρ / ε_ρ` induced on `(birkhoffCon ρ hc).Quotient`. -/
def birkhoffConOrderRel [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) :
    SetRel (birkhoffCon ρ hc).Quotient (birkhoffCon ρ hc).Quotient :=
  quotientRelOfInv (birkhoffCon ρ hc).toSetoid ρ (isRelInvariant_birkhoffSetoid ρ)

@[simp, grind =]
theorem mem_birkhoffConOrderRel_coe [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) (x y : S) :
    ((x : (birkhoffCon ρ hc).Quotient), (y : (birkhoffCon ρ hc).Quotient)) ∈
      birkhoffConOrderRel ρ hc ↔ (x, y) ∈ ρ :=
  Iff.rfl

theorem mem_birkhoffConOrderRel_mk [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) (x y : S) :
    (Con.mkMulHom (birkhoffCon ρ hc) x, Con.mkMulHom (birkhoffCon ρ hc) y) ∈
      birkhoffConOrderRel ρ hc ↔ (x, y) ∈ ρ :=
  Iff.rfl

/-- Canonical order bijection identifying `((birkhoffCon ρ hc).Quotient, birkhoffConOrderRel ρ hc)`
with `(Antisymmetrization S (· ~[ρ] ·), birkhoffOrderRel ρ)`. -/
def birkhoffConOrderBijection [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) :
    OrderBijection (birkhoffConOrderRel ρ hc) (birkhoffOrderRel ρ) where
  toFun q := Quotient.liftOn' q (toAntisymmetrization (· ~[ρ] ·)) fun _ _ hab ↦
    (toAntisymmetrization_eq (· ~[ρ] ·) _ _).2 hab
  invFun q := Quotient.liftOn q (Con.mkMulHom (birkhoffCon ρ hc)) fun _ _ hab ↦
    Quotient.sound' hab
  left_inv q := by
    induction q using Con.induction_on with
    | _ x => rfl
  right_inv q := by
    induction q using Antisymmetrization.induction_on with
    | _ x => rfl
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y => rfl

@[simp]
theorem birkhoffConOrderBijection_coe [Mul S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) (x : S) :
    birkhoffConOrderBijection ρ hc (x : (birkhoffCon ρ hc).Quotient) =
      toAntisymmetrization (· ~[ρ] ·) x :=
  rfl

/-- `birkhoffConOrderRel ρ hc` is a partial order on `(birkhoffCon ρ hc).Quotient`. -/
theorem birkhoffConOrderRel_isPartialOrder [Mul S] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hc : IsMulCompat ρ) :
    IsPartialOrder (birkhoffCon ρ hc).Quotient (· ~[birkhoffConOrderRel ρ hc] ·) where
  refl q := by
    induction q using Con.induction_on with
    | _ x =>
      rw [mem_birkhoffConOrderRel_coe]
      exact refl_of (· ~[ρ] ·) x
  trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        induction q₃ using Con.induction_on with
        | _ z =>
          rw [mem_birkhoffConOrderRel_coe] at h₁₂ h₂₃ ⊢
          exact trans_of (· ~[ρ] ·) h₁₂ h₂₃
  antisymm q₁ q₂ h₁₂ h₂₁ := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        rw [mem_birkhoffConOrderRel_coe] at h₁₂ h₂₁
        exact (birkhoffCon ρ hc).eq.2 ((birkhoffCon_rel_iff ρ hc).2 ⟨h₁₂, h₂₁⟩)

/-- Scoped partial order instance for `birkhoffConOrderRel ρ hc`. -/
scoped instance instIsPartialOrderBirkhoffConOrderRel [Mul S] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hc : IsMulCompat ρ) :
    IsPartialOrder (birkhoffCon ρ hc).Quotient (· ~[birkhoffConOrderRel ρ hc] ·) :=
  birkhoffConOrderRel_isPartialOrder ρ hc

/-- `birkhoffConOrderRel ρ hc` is compatible with the quotient multiplication on
`(birkhoffCon ρ hc).Quotient`. -/
theorem birkhoffConOrderRel_isMulCompat [Mul S] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hc : IsMulCompat ρ) :
    IsMulCompat (birkhoffConOrderRel ρ hc) := by
  intro q₁ q₂ q₃ q₄ h₁₂ h₃₄
  induction q₁ using Con.induction_on with
  | _ x =>
    induction q₂ using Con.induction_on with
    | _ y =>
      induction q₃ using Con.induction_on with
      | _ s =>
        induction q₄ using Con.induction_on with
        | _ t =>
          rw [mem_birkhoffConOrderRel_coe] at h₁₂ h₃₄
          rw [← Con.coe_mul, ← Con.coe_mul, mem_birkhoffConOrderRel_coe]
          exact hc h₁₂ h₃₄

/-- `((birkhoffCon ρ hc).Quotient, birkhoffConOrderRel ρ hc)` is an ordered semigroup. -/
theorem birkhoffConOrderRel_isOrderedSemigroup [Semigroup S] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hc : IsMulCompat ρ) :
    IsOrderedSemigroup (birkhoffConOrderRel ρ hc) :=
  ⟨birkhoffConOrderRel_isPartialOrder ρ hc, birkhoffConOrderRel_isMulCompat ρ hc⟩

/-- Lemma `msart-3-bl` (Birkhoff's lemma for quasiordered semigroups):
`(i)` `birkhoffCon ρ hc` is the greatest congruence on `S` contained in `ρ`,
`(ii)` `((birkhoffCon ρ hc).Quotient, birkhoffConOrderRel ρ hc)` is an ordered semigroup, and
`(iii)` `Con.mkMulHom (birkhoffCon ρ hc)` is a surjective, isotone, and reverse isotone
semigroup homomorphism. -/
theorem lemma_msart_3_bl [Semigroup S] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hc : IsMulCompat ρ) :
    (∀ ⦃x y : S⦄, birkhoffCon ρ hc x y → (x, y) ∈ ρ) ∧
      (∀ c : Con S, (∀ ⦃x y : S⦄, c x y → (x, y) ∈ ρ) → c ≤ birkhoffCon ρ hc) ∧
      IsOrderedSemigroup (birkhoffConOrderRel ρ hc) ∧
      Function.Surjective (Con.mkMulHom (birkhoffCon ρ hc)) ∧
      IsIsotone ρ (birkhoffConOrderRel ρ hc) (Con.mkMulHom (birkhoffCon ρ hc)) ∧
      IsReverseIsotone ρ (birkhoffConOrderRel ρ hc) (Con.mkMulHom (birkhoffCon ρ hc)) := by
  refine ⟨fun _ _ h ↦ ((birkhoffCon_rel_iff ρ hc).1 h).1,
    fun c h _ _ hxy ↦ (birkhoffCon_rel_iff ρ hc).2 ⟨h hxy, h (c.symm hxy)⟩,
    birkhoffConOrderRel_isOrderedSemigroup ρ hc, Quotient.mk''_surjective, ?_, ?_⟩
  · intro x y hxy
    exact (mem_birkhoffConOrderRel_mk ρ hc x y).2 hxy
  · intro x y hxy
    exact (mem_birkhoffConOrderRel_mk ρ hc x y).1 hxy

/-- Pullback `etaRel σ f` of a multiplicatively compatible relation `σ` along a semigroup
homomorphism `f : S →ₙ* T` is multiplicatively compatible. -/
theorem etaRel_isMulCompat [Mul S] [Mul T] {σ : SetRel T T} (hσ : IsMulCompat σ)
    (f : S →ₙ* T) : IsMulCompat (etaRel σ f) := by
  intro x y s t hxy hst
  rw [mem_etaRel_iff] at hxy hst ⊢
  rw [map_mul, map_mul]
  exact hσ hxy hst

/-- Pullback `etaRel σ f` of an ordered (or quasiordered) semigroup relation `σ` along a semigroup
homomorphism `f : S →ₙ* T` defines a quasiordered semigroup structure on `S`. -/
theorem etaRel_isQuasiorderedSemigroup [Semigroup S] [Semigroup T] (σ : SetRel T T)
    [IsPreorder T (· ~[σ] ·)] (hσ : IsMulCompat σ) (f : S →ₙ* T) :
    IsQuasiorderedSemigroup (etaRel σ f) :=
  ⟨thm_d_msart_11_i σ f, etaRel_isMulCompat hσ f⟩

/-- The canonical quotient partial order `Θ_f = η_f / ker f` induced on `(Con.ker f).Quotient`. -/
def kerConOrderRel [Mul S] [Mul T] (σ : SetRel T T) (f : S →ₙ* T) :
    SetRel (Con.ker f).Quotient (Con.ker f).Quotient :=
  quotientRelOfInv (Con.ker f).toSetoid (etaRel σ f) (isRelInvariant_ker_etaRel σ f)

@[simp, grind =]
theorem mem_kerConOrderRel_coe [Mul S] [Mul T] (σ : SetRel T T) (f : S →ₙ* T) (x y : S) :
    ((x : (Con.ker f).Quotient), (y : (Con.ker f).Quotient)) ∈ kerConOrderRel σ f ↔
      (f x, f y) ∈ σ :=
  Iff.rfl

theorem mem_kerConOrderRel_mk [Mul S] [Mul T] (σ : SetRel T T) (f : S →ₙ* T) (x y : S) :
    (Con.mkMulHom (Con.ker f) x, Con.mkMulHom (Con.ker f) y) ∈ kerConOrderRel σ f ↔
      (f x, f y) ∈ σ :=
  Iff.rfl

/-- Canonical order bijection identifying `((Con.ker f).Quotient, kerConOrderRel σ f)` with
`(Quotient (Setoid.ker f), kerOrderRel σ f)`. -/
def kerConOrderBijection [Mul S] [Mul T] (σ : SetRel T T) (f : S →ₙ* T) :
    OrderBijection (kerConOrderRel σ f) (kerOrderRel σ f) where
  toFun q := Quotient.liftOn' q (Quotient.mk (Setoid.ker f)) fun _ _ hab ↦ Quotient.sound hab
  invFun q := Quotient.liftOn q (Con.mkMulHom (Con.ker f)) fun _ _ hab ↦ Quotient.sound' hab
  left_inv q := by
    induction q using Con.induction_on with
    | _ x => rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        rw [mem_kerConOrderRel_coe]
        exact (mem_kerOrderRel_mk σ f x y).symm

@[simp]
theorem kerConOrderBijection_coe [Mul S] [Mul T] (σ : SetRel T T) (f : S →ₙ* T) (x : S) :
    kerConOrderBijection σ f (x : (Con.ker f).Quotient) = Quotient.mk (Setoid.ker f) x :=
  rfl

/-- `kerConOrderRel σ f` is a partial order on `(Con.ker f).Quotient` whenever `σ` is a partial
order on `T`. -/
theorem kerConOrderRel_isPartialOrder [Mul S] [Mul T] (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (f : S →ₙ* T) :
    IsPartialOrder (Con.ker f).Quotient (· ~[kerConOrderRel σ f] ·) where
  refl q := by
    induction q using Con.induction_on with
    | _ x =>
      rw [mem_kerConOrderRel_coe]
      exact refl_of (· ~[σ] ·) (f x)
  trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        induction q₃ using Con.induction_on with
        | _ z =>
          rw [mem_kerConOrderRel_coe] at h₁₂ h₂₃ ⊢
          exact trans_of (· ~[σ] ·) h₁₂ h₂₃
  antisymm q₁ q₂ h₁₂ h₂₁ := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        rw [mem_kerConOrderRel_coe] at h₁₂ h₂₁
        exact (Con.ker f).eq.2 (antisymm_of (· ~[σ] ·) h₁₂ h₂₁)

/-- Scoped partial order instance for `kerConOrderRel σ f`. -/
scoped instance instIsPartialOrderKerConOrderRel [Mul S] [Mul T] (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (f : S →ₙ* T) :
    IsPartialOrder (Con.ker f).Quotient (· ~[kerConOrderRel σ f] ·) :=
  kerConOrderRel_isPartialOrder σ f

/-- `kerConOrderRel σ f` is compatible with multiplication on `(Con.ker f).Quotient` whenever `σ`
is compatible with multiplication on `T`. -/
theorem kerConOrderRel_isMulCompat [Mul S] [Mul T] {σ : SetRel T T}
    (hσ : IsMulCompat σ) (f : S →ₙ* T) :
    IsMulCompat (kerConOrderRel σ f) := by
  intro q₁ q₂ q₃ q₄ h₁₂ h₃₄
  induction q₁ using Con.induction_on with
  | _ x =>
    induction q₂ using Con.induction_on with
    | _ y =>
      induction q₃ using Con.induction_on with
      | _ s =>
        induction q₄ using Con.induction_on with
        | _ t =>
          rw [mem_kerConOrderRel_coe] at h₁₂ h₃₄
          rw [← Con.coe_mul, ← Con.coe_mul, mem_kerConOrderRel_coe, map_mul, map_mul]
          exact hσ h₁₂ h₃₄

/-- `((Con.ker f).Quotient, kerConOrderRel σ f)` is an ordered semigroup whenever `(T, σ)` is
an ordered semigroup. -/
theorem kerConOrderRel_isOrderedSemigroup [Semigroup S] [Semigroup T] (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (hσ : IsMulCompat σ) (f : S →ₙ* T) :
    IsOrderedSemigroup (kerConOrderRel σ f) :=
  ⟨kerConOrderRel_isPartialOrder σ f, kerConOrderRel_isMulCompat hσ f⟩

/-- First isomorphism theorem for ordered semigroups, part (i): for an ordered semigroup `(T, σ)`
and semigroup homomorphism `f : S →ₙ* T`, `etaRel σ f` is a compatible quasiorder on `S`,
`Con.ker f = birkhoffCon (etaRel σ f) _`, and `Con.ker f` is contained in `etaRel σ f`. -/
theorem thm_d_msart_3_11_i [Semigroup S] [Semigroup T] (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (hσ : IsMulCompat σ) (f : S →ₙ* T) :
    IsQuasiorderedSemigroup (etaRel σ f) ∧
      Con.ker f = birkhoffCon (etaRel σ f) (etaRel_isMulCompat hσ f) ∧
      ∀ ⦃x y : S⦄, Con.ker f x y → (x, y) ∈ etaRel σ f := by
  refine ⟨etaRel_isQuasiorderedSemigroup σ hσ f, ?_, fun x y hxy ↦ ?_⟩
  · ext x y
    rw [Con.ker_rel, birkhoffCon_rel_iff, mem_etaRel_iff, mem_etaRel_iff]
    exact ⟨fun h ↦ ⟨h ▸ refl_of (· ~[σ] ·) (f x), h ▸ refl_of (· ~[σ] ·) (f x)⟩,
      fun ⟨h₁, h₂⟩ ↦ antisymm_of (· ~[σ] ·) h₁ h₂⟩
  · rw [mem_etaRel_iff, (Con.ker_rel f).mp hxy]
    exact refl_of (· ~[σ] ·) (f y)

/-- Range semigroup isomorphism `(Con.ker f).Quotient ≃* f.srange` in Theorem `d-msart-3-11` (ii).
-/
noncomputable def thm_d_msart_3_11_range_mulEquiv [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) : (Con.ker f).Quotient ≃* f.srange :=
  MulEquiv.ofBijective
    ((conKerLift f).codRestrict f.srange fun q ↦
      Con.induction_on q fun x ↦ ⟨x, rfl⟩)
    ⟨fun _ _ hq ↦ conKerLift_injective f (congrArg Subtype.val hq),
     fun ⟨_, x, hx⟩ ↦ ⟨(x : (Con.ker f).Quotient), Subtype.ext hx⟩⟩

@[simp]
theorem thm_d_msart_3_11_range_mulEquiv_coe [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (x : S) :
    (thm_d_msart_3_11_range_mulEquiv f (x : (Con.ker f).Quotient) : T) = f x :=
  rfl

/-- Range order bijection `OrderBijection (kerConOrderRel σ f) (restrictRel σ (f.srange : Set T))`
in Theorem `d-msart-3-11` (ii). -/
noncomputable def thm_d_msart_3_11_range_orderBijection [Semigroup S] [Semigroup T]
    (σ : SetRel T T) (f : S →ₙ* T) :
    OrderBijection (kerConOrderRel σ f) (restrictRel σ (f.srange : Set T)) where
  toEquiv := (thm_d_msart_3_11_range_mulEquiv f).toEquiv
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        rw [mem_kerConOrderRel_coe, mem_restrictRel_iff]
        rfl

theorem thm_d_msart_3_11_range_orderBijection_coe [Semigroup S] [Semigroup T]
    (σ : SetRel T T) (f : S →ₙ* T) (x : S) :
    (thm_d_msart_3_11_range_orderBijection σ f (x : (Con.ker f).Quotient) : T) = f x :=
  rfl

/-- First isomorphism theorem for ordered semigroups, part (ii): `((Con.ker f).Quotient,
kerConOrderRel σ f)` and the range subsemigroup `(f.srange, restrictRel σ f.srange)` are ordered
semigroups; `conKerLift f` is the unique isotone semigroup homomorphism factoring `f` through
`Con.mkMulHom (Con.ker f)`, is injective and reverse isotone, and `thm_d_msart_3_11_range_mulEquiv`
gives an order isomorphism onto `f.srange`. -/
theorem thm_d_msart_3_11_ii [Semigroup S] [Semigroup T] (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (hσ : IsMulCompat σ) (f : S →ₙ* T) :
    IsOrderedSemigroup (kerConOrderRel σ f) ∧
      IsOrderedSemigroup (restrictRel σ (f.srange : Set T)) ∧
      Function.Injective (conKerLift f) ∧
      IsIsotone (kerConOrderRel σ f) σ (conKerLift f) ∧
      IsReverseIsotone (kerConOrderRel σ f) σ (conKerLift f) ∧
      (conKerLift f).comp (Con.mkMulHom (Con.ker f)) = f ∧
      (∀ φ : (Con.ker f).Quotient →ₙ* T,
        IsIsotone (kerConOrderRel σ f) σ φ →
          φ.comp (Con.mkMulHom (Con.ker f)) = f → φ = conKerLift f) ∧
      IsRelPreserving (kerConOrderRel σ f) (restrictRel σ (f.srange : Set T))
        (thm_d_msart_3_11_range_mulEquiv f) := by
  refine ⟨kerConOrderRel_isOrderedSemigroup σ hσ f,
    restrictRel_isOrderedSemigroup hσ f.srange, conKerLift_injective f, ?_, ?_, rfl,
    fun φ _ hφ ↦ conMulLift_unique (Con.ker f) f le_rfl φ hφ, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y => exact (mem_kerConOrderRel_coe σ f x y).1 hq
  · intro q₁ q₂ hq
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y => exact (mem_kerConOrderRel_coe σ f x y).2 hq
  · intro q₁ q₂
    exact (thm_d_msart_3_11_range_orderBijection σ f).map_rel_iff

/-- Surjective order bijection `OrderBijection (kerConOrderRel σ f) σ` in Theorem `d-msart-3-11`
(iii) whose underlying map is `thm_sth2_n_i_equiv f hf` (agreeing with `conKerLift f`). -/
noncomputable def thm_d_msart_3_11_iii_orderBijection [Semigroup S] [Semigroup T]
    (σ : SetRel T T) (f : S →ₙ* T) (hf : Function.Surjective f) :
    OrderBijection (kerConOrderRel σ f) σ where
  toEquiv := (thm_sth2_n_i_equiv f hf).toEquiv
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Con.induction_on with
    | _ x =>
      induction q₂ using Con.induction_on with
      | _ y =>
        rw [mem_kerConOrderRel_coe]
        rfl

@[simp]
theorem thm_d_msart_3_11_iii_orderBijection_coe [Semigroup S] [Semigroup T]
    (σ : SetRel T T) (f : S →ₙ* T) (hf : Function.Surjective f) (x : S) :
    thm_d_msart_3_11_iii_orderBijection σ f hf (x : (Con.ker f).Quotient) = f x :=
  rfl

/-- First isomorphism theorem for ordered semigroups, part (iii): when `f : S →ₙ* T` is
surjective, `((Con.ker f).Quotient, kerConOrderRel σ f)` is an ordered semigroup and
`conKerLift f` (equivalently `thm_sth2_n_i_equiv f hf`) is a bijective relation-preserving
semigroup isomorphism onto `(T, σ)`. -/
theorem thm_d_msart_3_11_iii [Semigroup S] [Semigroup T] (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (hσ : IsMulCompat σ) (f : S →ₙ* T)
    (hf : Function.Surjective f) :
    IsOrderedSemigroup (kerConOrderRel σ f) ∧
      Function.Bijective (conKerLift f) ∧
      IsRelPreserving (kerConOrderRel σ f) σ (conKerLift f) := by
  refine ⟨kerConOrderRel_isOrderedSemigroup σ hσ f, (thm_sth2_n_i f).2.2.2.2 hf, ?_⟩
  intro q₁ q₂
  exact (thm_d_msart_3_11_iii_orderBijection σ f hf).map_rel_iff

/-- Second isomorphism theorem for ordered semigroups, part (i): if `(S, ρ)` is a quasiordered
semigroup (or compatible quasiorder), `σ` is antisymmetric on `T`, and `ρ ⊆ etaRel σ f` for
`f : S →ₙ* T`, then `birkhoffCon ρ hρ ≤ Con.ker f`. -/
theorem thm_d_msart_3_111_i [Mul S] [Mul T] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hρ : IsMulCompat ρ) (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T)
    (h : ρ ⊆ etaRel σ f) :
    birkhoffCon ρ hρ ≤ Con.ker f := by
  intro x y hxy
  rw [birkhoffCon_rel_iff] at hxy
  exact antisymm_of (· ~[σ] ·) ((mem_etaRel_iff).1 (h hxy.1)) ((mem_etaRel_iff).1 (h hxy.2))

/-- Canonical lifted semigroup homomorphism `(birkhoffCon ρ hρ).Quotient →ₙ* T` induced by
`f : S →ₙ* T` when `ρ ⊆ etaRel σ f` and `σ` is antisymmetric. -/
def thm_d_msart_3_111_lift [Mul S] [Mul T] (ρ : SetRel S S) [IsPreorder S (· ~[ρ] ·)]
    (hρ : IsMulCompat ρ) (σ : SetRel T T) [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T)
    (h : ρ ⊆ etaRel σ f) :
    (birkhoffCon ρ hρ).Quotient →ₙ* T :=
  conMulLift (birkhoffCon ρ hρ) f (thm_d_msart_3_111_i ρ hρ σ f h)

@[simp]
theorem thm_d_msart_3_111_lift_coe [Mul S] [Mul T] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hρ : IsMulCompat ρ) (σ : SetRel T T)
    [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T) (h : ρ ⊆ etaRel σ f) (x : S) :
    thm_d_msart_3_111_lift ρ hρ σ f h (x : (birkhoffCon ρ hρ).Quotient) = f x :=
  rfl

theorem thm_d_msart_3_111_lift_mk [Mul S] [Mul T] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hρ : IsMulCompat ρ) (σ : SetRel T T)
    [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T) (h : ρ ⊆ etaRel σ f) (x : S) :
    thm_d_msart_3_111_lift ρ hρ σ f h (Con.mkMulHom (birkhoffCon ρ hρ) x) = f x :=
  rfl

/-- `thm_d_msart_3_111_lift` is isotone from `((birkhoffCon ρ hρ).Quotient,
birkhoffConOrderRel ρ hρ)` to `(T, σ)`. -/
theorem thm_d_msart_3_111_isotone [Mul S] [Mul T] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hρ : IsMulCompat ρ) (σ : SetRel T T)
    [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T) (h : ρ ⊆ etaRel σ f) :
    IsIsotone (birkhoffConOrderRel ρ hρ) σ (thm_d_msart_3_111_lift ρ hρ σ f h) := by
  intro q₁ q₂ hq
  induction q₁ using Con.induction_on with
  | _ x =>
    induction q₂ using Con.induction_on with
    | _ y =>
      rw [mem_birkhoffConOrderRel_coe] at hq
      exact (mem_etaRel_iff).1 (h hq)

/-- Uniqueness of semigroup homomorphisms `(birkhoffCon ρ hρ).Quotient →ₙ* T` factoring `f`
through `Con.mkMulHom (birkhoffCon ρ hρ)`. -/
theorem thm_d_msart_3_111_unique [Mul S] [Mul T] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hρ : IsMulCompat ρ) (σ : SetRel T T)
    [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T) (h : ρ ⊆ etaRel σ f)
    (ψ : (birkhoffCon ρ hρ).Quotient →ₙ* T)
    (hψ : ψ.comp (Con.mkMulHom (birkhoffCon ρ hρ)) = f) :
    ψ = thm_d_msart_3_111_lift ρ hρ σ f h :=
  conMulLift_unique (birkhoffCon ρ hρ) f (thm_d_msart_3_111_i ρ hρ σ f h) ψ hψ

/-- Exact injectivity criterion for `thm_d_msart_3_111_lift`: it is injective if and only if
`Con.ker f ≤ birkhoffCon ρ hρ`. -/
theorem thm_d_msart_3_111_injective_iff [Mul S] [Mul T] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hρ : IsMulCompat ρ) (σ : SetRel T T)
    [Std.Antisymm (· ~[σ] ·)] (f : S →ₙ* T) (h : ρ ⊆ etaRel σ f) :
    Function.Injective (thm_d_msart_3_111_lift ρ hρ σ f h) ↔
      Con.ker f ≤ birkhoffCon ρ hρ :=
  conMulLift_injective_iff (birkhoffCon ρ hρ) f (thm_d_msart_3_111_i ρ hρ σ f h)

/-- Repaired second isomorphism theorem for ordered semigroups: given a compatible quasiorder
`ρ` on a semigroup `S`, an ordered set `(T, σ)`, and a semigroup homomorphism `f : S →ₙ* T`
satisfying `ρ ⊆ etaRel σ f`, we have `birkhoffCon ρ hρ ≤ Con.ker f`,
`((birkhoffCon ρ hρ).Quotient, birkhoffConOrderRel ρ hρ)` is an ordered semigroup, and
`thm_d_msart_3_111_lift ρ hρ σ f h` is the unique isotone semigroup homomorphism factoring `f`
through `Con.mkMulHom (birkhoffCon ρ hρ)`; moreover, it is injective if and only if
`Con.ker f ≤ birkhoffCon ρ hρ`. -/
theorem thm_d_msart_3_111_repaired [Semigroup S] [Semigroup T] (ρ : SetRel S S)
    [IsPreorder S (· ~[ρ] ·)] (hρ : IsMulCompat ρ) (σ : SetRel T T)
    [IsPartialOrder T (· ~[σ] ·)] (f : S →ₙ* T) (h : ρ ⊆ etaRel σ f) :
    birkhoffCon ρ hρ ≤ Con.ker f ∧
      IsOrderedSemigroup (birkhoffConOrderRel ρ hρ) ∧
      IsIsotone (birkhoffConOrderRel ρ hρ) σ (thm_d_msart_3_111_lift ρ hρ σ f h) ∧
      (thm_d_msart_3_111_lift ρ hρ σ f h).comp (Con.mkMulHom (birkhoffCon ρ hρ)) = f ∧
      (∀ ψ : (birkhoffCon ρ hρ).Quotient →ₙ* T,
        IsIsotone (birkhoffConOrderRel ρ hρ) σ ψ →
          ψ.comp (Con.mkMulHom (birkhoffCon ρ hρ)) = f →
            ψ = thm_d_msart_3_111_lift ρ hρ σ f h) ∧
      (Function.Injective (thm_d_msart_3_111_lift ρ hρ σ f h) ↔
        Con.ker f ≤ birkhoffCon ρ hρ) :=
  ⟨thm_d_msart_3_111_i ρ hρ σ f h, birkhoffConOrderRel_isOrderedSemigroup ρ hρ,
    thm_d_msart_3_111_isotone ρ hρ σ f h, rfl,
    fun ψ _ hψ ↦ thm_d_msart_3_111_unique ρ hρ σ f h ψ hψ,
    thm_d_msart_3_111_injective_iff ρ hρ σ f h⟩

end OrderedSemigroups

end Papers.arxiv_2304_07290
