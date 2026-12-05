module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import «Papers».arxiv_2305_01354.Defs

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic

/-!
# Cocompact Group Actions, Shifts, Multiplicative Characters, and Invariance

This module formalizes the group-action, fundamental-domain, shift-operator, multiplicativity, and
invariance definitions from Section 1.1 of Matti Richter, *Positive Harmonic Functions on Graphs
with Nilpotent Group Actions*, `arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `IsCocompactAction`, `IsFundamentalDomain`, `exists_isFundamentalDomain_of_isCocompactAction`,
  `exists_isFundamentalDomain_mem`: cocompact discrete group actions and fundamental domains.
* `shiftOp`: continuous linear shift operator `T_g f(x) = f(g⁻¹ • x)` on `X → ℝ` equipped with the
  product topology.
* `IsSubgroupMultiplicative`, `IsMultiplicative`, `IsSubgroupInvariant`: subgroup-multiplicative,
  `G`-multiplicative, and subgroup-invariant functions and uniqueness of positive characters.
* `WeightedDigraph.IsGraphInvariant`, `WeightedDigraph.IsOpInvariant`: subgroup invariance of the
  weighted digraph `(b, c)` and of the Schrödinger operator `H_{b, c}`.

## Source correspondence

* Section 1.1 (`main.tex` lines 152–164): cocompact group actions, fundamental domains, group
  shifts `T_g`, `R`-multiplicativity with character `γ`, `R`-invariance, and operator/graph
  `R`-invariance.
-/

public section

namespace Papers.arxiv_2305_01354

open Function Set
open scoped Topology

section GroupActions

/-- A discrete group action on `X` is cocompact if there exists a finite subset `V ⊆ X` whose
`G`-translates cover `X`. -/
def IsCocompactAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ V : Set X, V.Finite ∧ ∀ x : X, ∃ g : G, ∃ v ∈ V, g • v = x

/-- A subset `V ⊆ X` is a fundamental domain for the `G`-action if it is finite, its `G`-translates
cover `X`, and distinct elements of `V` have disjoint `G`-orbits. -/
def IsFundamentalDomain (G : Type*) {X : Type*} [Group G] [MulAction G X] (V : Set X) : Prop :=
  V.Finite ∧ (∀ x : X, ∃ g : G, ∃ v ∈ V, g • v = x) ∧
    V.Pairwise (fun u v ↦ Disjoint (MulAction.orbit G u) (MulAction.orbit G v))

/-- Group shift operator `T_g f(x) = f(g⁻¹ • x)` as a continuous linear map on `X → ℝ` equipped
with the product topology. -/
def shiftOp {G X : Type*} [Group G] [MulAction G X] (g : G) :
    (X → ℝ) →L[ℝ] (X → ℝ) where
  toFun f x := f (g⁻¹ • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun x ↦ continuous_apply (g⁻¹ • x)

/-- `R`-multiplicativity of `f : X → ℝ` with positive character `γ : R →* ℝ`:
`T_g f = γ(g⁻¹) • f` for all `g ∈ R`. -/
def IsSubgroupMultiplicative {G X : Type*} [Group G] [MulAction G X]
    (R : Subgroup G) (f : X → ℝ) (γ : R →* ℝ) : Prop :=
  (∀ g : R, 0 < γ g) ∧ ∀ g : R, shiftOp (G := G) (g : G) f = (γ g⁻¹) • f

/-- `G`-multiplicativity of `f : X → ℝ` with positive character `γ : G →* ℝ`. -/
def IsMultiplicative {G X : Type*} [Group G] [MulAction G X]
    (f : X → ℝ) (γ : G →* ℝ) : Prop :=
  (∀ g : G, 0 < γ g) ∧ ∀ g : G, shiftOp g f = (γ g⁻¹) • f

/-- `R`-invariance of `f : X → ℝ`: `T_g f = f` for all `g ∈ R`. -/
def IsSubgroupInvariant {G X : Type*} [Group G] [MulAction G X]
    (R : Subgroup G) (f : X → ℝ) : Prop :=
  ∀ g ∈ R, shiftOp (G := G) g f = f

section GroupActionAPI

variable {G X : Type*} [Group G] [MulAction G X]

theorem isCocompactAction_def :
    IsCocompactAction G X ↔ ∃ V : Set X, V.Finite ∧ ∀ x : X, ∃ g : G, ∃ v ∈ V, g • v = x :=
  Iff.rfl

theorem isFundamentalDomain_def {V : Set X} :
    IsFundamentalDomain G V ↔
      V.Finite ∧ (∀ x : X, ∃ g : G, ∃ v ∈ V, g • v = x) ∧
        V.Pairwise (fun u v ↦ Disjoint (MulAction.orbit G u) (MulAction.orbit G v)) :=
  Iff.rfl

/-- Every cocompact discrete group action admits a fundamental domain. -/
theorem exists_isFundamentalDomain_of_isCocompactAction (h : IsCocompactAction G X) :
    ∃ V : Set X, IsFundamentalDomain G V := by
  classical
  rcases h with ⟨V₀, hV₀, hcov⟩
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  have hrep : ∀ ω : MulAction.orbitRel.Quotient G X, ∃ v ∈ V₀, q v = ω := by
    intro ω
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    rcases hcov x with ⟨g, v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    exact Quotient.sound ⟨g⁻¹, inv_smul_smul g v⟩
  let chooseV : MulAction.orbitRel.Quotient G X → X := fun ω ↦ Classical.choose (hrep ω)
  have hchoose_mem : ∀ ω, chooseV ω ∈ V₀ := fun ω ↦ (Classical.choose_spec (hrep ω)).1
  have hchoose_q : ∀ ω, q (chooseV ω) = ω := fun ω ↦ (Classical.choose_spec (hrep ω)).2
  refine ⟨Set.range chooseV, hV₀.subset ?_, ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact hchoose_mem ω
  · intro x
    have hx : q (chooseV (q x)) = q x := hchoose_q (q x)
    obtain ⟨g, hg⟩ : MulAction.orbitRel G X (chooseV (q x)) x := Quotient.exact hx
    refine ⟨g⁻¹, chooseV (q x), ⟨q x, rfl⟩, ?_⟩
    rw [← hg, inv_smul_smul]
  · rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hq₁ : q z = q (chooseV ω₁) := Quotient.sound hz₁
    have hq₂ : q z = q (chooseV ω₂) := Quotient.sound hz₂
    have hω : ω₁ = ω₂ := by rw [← hchoose_q ω₁, ← hq₁, hq₂, hchoose_q ω₂]
    exact hne (congrArg chooseV hω)

/-- Every cocompact discrete group action admits a fundamental domain containing any prescribed
basepoint `x₀ : X`. -/
theorem exists_isFundamentalDomain_mem (h : IsCocompactAction G X) (x₀ : X) :
    ∃ V : Set X, IsFundamentalDomain G V ∧ x₀ ∈ V := by
  classical
  obtain ⟨V₁, hV₁⟩ := exists_isFundamentalDomain_of_isCocompactAction h
  rcases hV₁.2.1 x₀ with ⟨g₀, v₀, hv₀, hg₀⟩
  let V : Set X := insert x₀ (V₁ \ {v₀})
  refine ⟨V, ⟨(hV₁.1.sdiff).insert x₀, ?_, ?_⟩, Set.mem_insert _ _⟩
  · intro x
    rcases hV₁.2.1 x with ⟨g, v, hv, rfl⟩
    by_cases hv_eq : v = v₀
    · subst hv_eq
      refine ⟨g * g₀⁻¹, x₀, Set.mem_insert _ _, ?_⟩
      rw [mul_smul, ← hg₀, inv_smul_smul]
    · exact ⟨g, v, Set.mem_insert_of_mem _ ⟨hv, hv_eq⟩, rfl⟩
  · have horb : MulAction.orbit G x₀ = MulAction.orbit G v₀ := by
      rw [← hg₀]
      exact MulAction.orbit_smul g₀ v₀
    intro u hu w hw hne
    rcases Set.mem_insert_iff.mp hu with rfl | ⟨hu₁, hu₀⟩
    · rcases Set.mem_insert_iff.mp hw with rfl | ⟨hw₁, hw₀⟩
      · exact (hne rfl).elim
      · rw [horb]
        exact hV₁.2.2 hv₀ hw₁ (Ne.symm hw₀)
    · rcases Set.mem_insert_iff.mp hw with rfl | ⟨hw₁, _⟩
      · rw [horb]
        exact hV₁.2.2 hu₁ hv₀ hu₀
      · exact hV₁.2.2 hu₁ hw₁ hne

theorem IsFundamentalDomain.exists_smul_eq {V : Set X} (hV : IsFundamentalDomain G V) (x : X) :
    ∃ g : G, ∃ v ∈ V, g • v = x :=
  hV.2.1 x

theorem IsFundamentalDomain.eq_of_smul_eq {V : Set X} (hV : IsFundamentalDomain G V)
    {g₁ g₂ : G} {v₁ v₂ : X} (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) (heq : g₁ • v₁ = g₂ • v₂) :
    v₁ = v₂ := by
  by_contra hne
  have hdisj := hV.2.2 hv₁ hv₂ hne
  have hm₁ : g₁ • v₁ ∈ MulAction.orbit G v₁ := ⟨g₁, rfl⟩
  have hm₂ : g₁ • v₁ ∈ MulAction.orbit G v₂ := ⟨g₂, heq.symm⟩
  exact Set.disjoint_left.mp hdisj hm₁ hm₂

theorem IsFundamentalDomain.smul_eq_iff_of_free {V : Set X} (hV : IsFundamentalDomain G V)
    (hfree : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    {g₁ g₂ : G} {v₁ v₂ : X} (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) :
    g₁ • v₁ = g₂ • v₂ ↔ g₁ = g₂ ∧ v₁ = v₂ := by
  constructor
  · intro heq
    have hv : v₁ = v₂ := hV.eq_of_smul_eq hv₁ hv₂ heq
    subst hv
    have hg : (g₂⁻¹ * g₁) • v₁ = v₁ := by rw [mul_smul, heq, inv_smul_smul]
    exact ⟨(inv_mul_eq_one.mp (hfree _ v₁ hg)).symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem shiftOp_apply (g : G) (f : X → ℝ) (x : X) :
    shiftOp (G := G) g f x = f (g⁻¹ • x) := by rfl

@[simp]
theorem shiftOp_one :
    shiftOp (G := G) (X := X) (1 : G) = ContinuousLinearMap.id ℝ (X → ℝ) := by
  ext f x
  simp

theorem shiftOp_mul (g h : G) (f : X → ℝ) :
    shiftOp (G := G) (g * h) f = shiftOp (G := G) g (shiftOp (G := G) h f) := by
  ext x
  simp [mul_inv_rev, mul_smul]

@[simp]
theorem shiftOp_inv_shiftOp (g : G) (f : X → ℝ) :
    shiftOp (G := G) g⁻¹ (shiftOp (G := G) g f) = f := by
  ext x
  simp

@[simp]
theorem shiftOp_shiftOp_inv (g : G) (f : X → ℝ) :
    shiftOp (G := G) g (shiftOp (G := G) g⁻¹ f) = f := by
  ext x
  simp

theorem shiftOp_inv_apply (g : G) (f : X → ℝ) (x : X) :
    shiftOp (G := G) g⁻¹ f x = f (g • x) := by
  simp

theorem shiftOp_smul (g : G) (a : ℝ) (f : X → ℝ) :
    shiftOp (G := G) g (a • f) = a • shiftOp (G := G) g f :=
  (shiftOp (G := G) g).map_smul a f

theorem shiftOp_add (g : G) (f₁ f₂ : X → ℝ) :
    shiftOp (G := G) g (f₁ + f₂) = shiftOp (G := G) g f₁ + shiftOp (G := G) g f₂ :=
  (shiftOp (G := G) g).map_add f₁ f₂

theorem shiftOp_sub (g : G) (f₁ f₂ : X → ℝ) :
    shiftOp (G := G) g (f₁ - f₂) = shiftOp (G := G) g f₁ - shiftOp (G := G) g f₂ :=
  (shiftOp (G := G) g).map_sub f₁ f₂

theorem shiftOp_neg (g : G) (f : X → ℝ) :
    shiftOp (G := G) g (-f) = -shiftOp (G := G) g f :=
  (shiftOp (G := G) g).map_neg f

@[simp]
theorem shiftOp_const (g : G) (a : ℝ) :
    shiftOp (G := G) g (fun _ : X ↦ a) = fun _ ↦ a := by rfl

theorem isSubgroupMultiplicative_def (R : Subgroup G) (f : X → ℝ) (γ : R →* ℝ) :
    IsSubgroupMultiplicative R f γ ↔
      (∀ g : R, 0 < γ g) ∧ ∀ g : R, shiftOp (G := G) (g : G) f = (γ g⁻¹) • f :=
  Iff.rfl

theorem isSubgroupMultiplicative_iff_eval (R : Subgroup G) (f : X → ℝ) (γ : R →* ℝ) :
    IsSubgroupMultiplicative R f γ ↔
      (∀ g : R, 0 < γ g) ∧ ∀ (g : R) (x : X), f ((g : G) • x) = γ g * f x := by
  rw [isSubgroupMultiplicative_def]
  refine and_congr_right fun _ ↦ ⟨fun h g x ↦ ?_, fun h g ↦ ?_⟩
  · simpa using congrFun (h g⁻¹) x
  · ext x
    simpa [shiftOp_apply] using h g⁻¹ x

theorem isMultiplicative_def (f : X → ℝ) (γ : G →* ℝ) :
    IsMultiplicative f γ ↔ (∀ g : G, 0 < γ g) ∧ ∀ g : G, shiftOp g f = (γ g⁻¹) • f :=
  Iff.rfl

theorem isMultiplicative_iff_eval (f : X → ℝ) (γ : G →* ℝ) :
    IsMultiplicative f γ ↔ (∀ g : G, 0 < γ g) ∧ ∀ (g : G) (x : X), f (g • x) = γ g * f x := by
  rw [isMultiplicative_def]
  refine and_congr_right fun _ ↦ ⟨fun h g x ↦ ?_, fun h g ↦ ?_⟩
  · simpa using congrFun (h g⁻¹) x
  · ext x
    simpa [shiftOp_apply] using h g⁻¹ x

/-- Uniqueness of the character `γ` associated to a nonzero multiplicative function `f`. -/
theorem eq_of_isMultiplicative {f : X → ℝ} {x₀ : X} (hx₀ : f x₀ ≠ 0)
    {γ₁ γ₂ : G →* ℝ} (h₁ : IsMultiplicative f γ₁) (h₂ : IsMultiplicative f γ₂) :
    γ₁ = γ₂ := by
  ext g
  have e₁ := ((isMultiplicative_iff_eval f γ₁).mp h₁).2 g x₀
  have e₂ := ((isMultiplicative_iff_eval f γ₂).mp h₂).2 g x₀
  exact mul_right_cancel₀ hx₀ (e₁.symm.trans e₂)

/-- Character-free algebraic characterization of `∃ γ, IsMultiplicative f γ` for positive functions
normalized at `x₀`. -/
theorem exists_isMultiplicative_iff_eval {f : X → ℝ} {x₀ : X}
    (hx₀ : f x₀ = 1) (hpos : ∀ x, 0 < f x) :
    (∃ γ : G →* ℝ, IsMultiplicative f γ) ↔
      (∀ g h : G, f ((g * h) • x₀) = f (g • x₀) * f (h • x₀)) ∧
        ∀ (g : G) (x : X), f (g • x) = f (g • x₀) * f x := by
  constructor
  · rintro ⟨γ, hγ⟩
    have hev := (isMultiplicative_iff_eval f γ).mp hγ
    have hγeq : ∀ g : G, γ g = f (g • x₀) := fun g ↦ by
      simpa [hx₀] using (hev.2 g x₀).symm
    refine ⟨fun g h ↦ ?_, fun g x ↦ ?_⟩
    · rw [← hγeq, ← hγeq, ← hγeq, map_mul]
    · rw [← hγeq]
      exact hev.2 g x
  · rintro ⟨hmul, hact⟩
    refine ⟨{ toFun := fun g ↦ f (g • x₀)
              map_one' := by simpa using hx₀
              map_mul' := hmul }, ?_⟩
    rw [isMultiplicative_iff_eval]
    exact ⟨fun g ↦ hpos (g • x₀), hact⟩

theorem isSubgroupInvariant_def (R : Subgroup G) (f : X → ℝ) :
    IsSubgroupInvariant R f ↔ ∀ g ∈ R, shiftOp (G := G) g f = f :=
  Iff.rfl

theorem isSubgroupInvariant_iff_forall_eval (R : Subgroup G) (f : X → ℝ) :
    IsSubgroupInvariant R f ↔ ∀ g ∈ R, ∀ x : X, f (g • x) = f x := by
  rw [isSubgroupInvariant_def]
  exact ⟨fun h g hg x ↦ by simpa using congrFun (h g⁻¹ (R.inv_mem hg)) x,
    fun h g hg ↦ funext fun x ↦ h g⁻¹ (R.inv_mem hg) x⟩

theorem isSubgroupInvariant_iff_mem_ker_sub (R : Subgroup G) (f : X → ℝ) :
    IsSubgroupInvariant R f ↔
      ∀ g ∈ R,
        f ∈ LinearMap.ker
          ((shiftOp (G := G) (X := X) g - ContinuousLinearMap.id ℝ (X → ℝ)).toLinearMap) := by
  simp [isSubgroupInvariant_def, sub_eq_zero]

/-- `IsSubgroupInvariant R` defines a closed subset of `X → ℝ` in the product topology. -/
theorem isClosed_setOf_isSubgroupInvariant (R : Subgroup G) :
    IsClosed {f : X → ℝ | IsSubgroupInvariant R f} := by
  have heq : {f : X → ℝ | IsSubgroupInvariant R f} =
      ⋂ (g : G) (_ : g ∈ R) (x : X), {f : X → ℝ | f (g • x) = f x} := by
    ext f
    simp [isSubgroupInvariant_iff_forall_eval]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
    isClosed_eq (continuous_apply (g • x)) (continuous_apply x)

namespace WeightedDigraph

/-- `R`-invariance of the graph `(b, c)`: `b (g • x) (g • y) = b x y` and `c (g • x) = c x`
for all `g ∈ R` and `x, y : X`. -/
def IsGraphInvariant (W : WeightedDigraph X) (R : Subgroup G) : Prop :=
  ∀ g ∈ R, ∀ x y : X, W.b (g • x) (g • y) = W.b x y ∧ W.c (g • x) = W.c x

theorem isGraphInvariant_def (W : WeightedDigraph X) (R : Subgroup G) :
    W.IsGraphInvariant R ↔
      ∀ g ∈ R, ∀ x y : X, W.b (g • x) (g • y) = W.b x y ∧ W.c (g • x) = W.c x :=
  Iff.rfl

/-- `R`-invariance of the Schrödinger operator `H_{b, c}`: `T_g` preserves `Dom(H)` and commutes
with `H` on `Dom(H)` for every `g ∈ R`. -/
def IsOpInvariant (W : WeightedDigraph X) (R : Subgroup G) : Prop :=
  ∀ g ∈ R, (∀ f ∈ W.schrodingerDom, shiftOp (G := G) g f ∈ W.schrodingerDom) ∧
    ∀ f ∈ W.schrodingerDom, W.schrodingerOp (shiftOp (G := G) g f) =
      shiftOp (G := G) g (W.schrodingerOp f)

theorem isOpInvariant_def (W : WeightedDigraph X) (R : Subgroup G) :
    W.IsOpInvariant R ↔
      ∀ g ∈ R, (∀ f ∈ W.schrodingerDom, shiftOp (G := G) g f ∈ W.schrodingerDom) ∧
        ∀ f ∈ W.schrodingerDom, W.schrodingerOp (shiftOp (G := G) g f) =
          shiftOp (G := G) g (W.schrodingerOp f) :=
  Iff.rfl

end WeightedDigraph

end GroupActionAPI

end GroupActions

end Papers.arxiv_2305_01354
