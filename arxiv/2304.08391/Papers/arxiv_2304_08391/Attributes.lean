module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Closure

import Mathlib.Tactic.Linarith

/-!
# Mizar Attribute Inference ("Rounding-Up"), Cluster Equality, and Superclusters

This module formalizes Mizar's attribute inference ("rounding-up") mechanism as a Mathlib
`ClosureOperator` on attribute sets, together with the lower/upper cluster equality criterion
and equalizer supercluster inconsistency refutation described in Sections 3.2 and 4 of
Mario Carneiro, *Reimplementing Mizar in Rust* (`arXiv:2304.08391`, `main.tex:341`,
`main.tex:345`, `main.tex:411-416`).

## Main definitions

- `Papers.arxiv_2304_08391.ConditionalCluster`: a conditional cluster registration
  `χ⃗ → χ'` (`main.tex:415`).
- `Papers.arxiv_2304_08391.roundUpClosure`: the deductive closure `ClosureOperator (Set α)`
  mapping a lower cluster `χ⃗⁻` to its rounded-up upper cluster `χ⃗⁺` (`main.tex:341`).
- `Papers.arxiv_2304_08391.RoundedCluster`: a cluster carrying both lower (`χ⃗⁻`) and upper
  (`χ⃗⁺ = cl χ⃗⁻`) attribute sets (`main.tex:341`).
- `Papers.arxiv_2304_08391.SignedAttr`: polarity-tagged attribute `±V` (`main.tex:290`).

## Main results

- `Papers.arxiv_2304_08391.closure_eq_iff_subset_closure`: for any `ClosureOperator (Set α)`,
  `cl L₁ = cl L₂ ↔ L₁ ⊆ cl L₂ ∧ L₂ ⊆ cl L₁` (`main.tex:341`).
- `Papers.arxiv_2304_08391.roundUp_sound`: if all registered conditional clusters hold in a
  model, every element satisfying a lower cluster `L` satisfies its upper cluster `roundUp L`
  (`main.tex:341`).
- `Papers.arxiv_2304_08391.supercluster_inconsistent_sound`: if equal terms `x = y` satisfy
  clusters `L₁` and `L₂` whose merged rounded-up supercluster contains complementary attributes
  `+V` and `-V`, a contradiction follows (`main.tex:345`).
-/

public section

namespace Papers.arxiv_2304_08391

/-- A conditional cluster registration asserting that whenever all attributes in `premise` hold,
the attribute `conclusion` holds (`main.tex:415`). -/
@[ext]
public structure ConditionalCluster (α : Type*) where
  /-- Antecedent attribute cluster `χ⃗`. -/
  premise : Set α
  /-- Consequent attribute `χ'`. -/
  conclusion : α

/-- Inductive membership in the deductive closure of an attribute cluster `S` under a set of
conditional cluster registrations `rules` (`main.tex:341`, `main.tex:415`). -/
public inductive RoundUpMem {α : Type*} (rules : Set (ConditionalCluster α)) (S : Set α) :
    α → Prop
  | base {a : α} : a ∈ S → RoundUpMem rules S a
  | step {r : ConditionalCluster α} :
      r ∈ rules → (∀ p ∈ r.premise, RoundUpMem rules S p) → RoundUpMem rules S r.conclusion

/-- Monotonicity of `RoundUpMem` in the initial lower cluster. -/
public theorem roundUpMem_mono {α : Type*} {rules : Set (ConditionalCluster α)}
    {S T : Set α} (hST : S ⊆ T) {a : α} (ha : RoundUpMem rules S a) :
    RoundUpMem rules T a := by
  induction ha with
  | base h => exact .base (hST h)
  | step hr _ ih => exact .step hr ih

/-- Idempotence of `RoundUpMem`: closing an already-closed set adds no new attributes. -/
public theorem roundUpMem_idem {α : Type*} {rules : Set (ConditionalCluster α)}
    {S : Set α} {a : α} (ha : RoundUpMem rules {b | RoundUpMem rules S b} a) :
    RoundUpMem rules S a := by
  induction ha with
  | base h => exact h
  | step hr _ ih => exact .step hr ih

/-- Attribute inference ("rounding-up") as a Mathlib `ClosureOperator (Set α)`, sending a lower
cluster `χ⃗⁻` to its rounded-up upper cluster `χ⃗⁺` (`main.tex:341`). -/
public def roundUpClosure {α : Type*} (rules : Set (ConditionalCluster α)) :
    ClosureOperator (Set α) :=
  ClosureOperator.mk'
    (fun S ↦ {a | RoundUpMem rules S a})
    (fun _ _ hST _ ha ↦ roundUpMem_mono hST ha)
    (fun _ _ ha ↦ .base ha)
    (fun _ _ ha ↦ roundUpMem_idem ha)

/-- Membership characterization for `roundUpClosure`. -/
public theorem mem_roundUpClosure_iff {α : Type*} {rules : Set (ConditionalCluster α)}
    {S : Set α} {a : α} :
    a ∈ roundUpClosure rules S ↔ RoundUpMem rules S a := Iff.rfl

/-- A Mizar attribute cluster storing both the user-supplied lower cluster `χ⃗⁻` and the
rounded-up upper cluster `χ⃗⁺ = cl χ⃗⁻` (`main.tex:341`). -/
@[ext]
public structure RoundedCluster {α : Type*} (cl : ClosureOperator (Set α)) where
  /-- User-supplied lower cluster `χ⃗⁻`. -/
  lower : Set α
  /-- Rounded-up upper cluster `χ⃗⁺`. -/
  upper : Set α
  /-- Rounding-up invariant `χ⃗⁺ = cl(χ⃗⁻)`. -/
  upper_eq : upper = cl lower

/-- Construct a `RoundedCluster` from a lower cluster by applying the closure operator `cl`. -/
@[expose]
public def RoundedCluster.ofLower {α : Type*} (cl : ClosureOperator (Set α))
    (L : Set α) : RoundedCluster cl where
  lower := L
  upper := cl L
  upper_eq := rfl

/-- The lower cluster is always a subset of the upper cluster (`χ⃗⁻ ⊆ χ⃗⁺`, `main.tex:341`). -/
public theorem RoundedCluster.lower_subset_upper {α : Type*} {cl : ClosureOperator (Set α)}
    (C : RoundedCluster cl) : C.lower ⊆ C.upper := by
  rw [C.upper_eq]
  exact cl.le_closure C.lower

/-- Cluster equality criterion (`main.tex:341`): for any closure operator `cl` on attribute sets,
two upper clusters coincide iff each lower cluster is contained in the other's upper cluster:
`cl L₁ = cl L₂ ↔ L₁ ⊆ cl L₂ ∧ L₂ ⊆ cl L₁`. -/
public theorem closure_eq_iff_subset_closure {α : Type*} (cl : ClosureOperator (Set α))
    (L₁ L₂ : Set α) :
    cl L₁ = cl L₂ ↔ L₁ ⊆ cl L₂ ∧ L₂ ⊆ cl L₁ := by
  constructor
  · intro heq
    exact ⟨heq ▸ cl.le_closure L₁, heq.symm ▸ cl.le_closure L₂⟩
  · rintro ⟨h12, h21⟩
    exact Set.Subset.antisymm (cl.closure_min h12 (cl.isClosed_closure L₂))
      (cl.closure_min h21 (cl.isClosed_closure L₁))

/-- Cluster equality criterion stated directly on `RoundedCluster` pairs (`main.tex:341`):
`C₁.upper = C₂.upper ↔ C₁.lower ⊆ C₂.upper ∧ C₂.lower ⊆ C₁.upper`. -/
public theorem RoundedCluster.upper_eq_iff {α : Type*} {cl : ClosureOperator (Set α)}
    (C₁ C₂ : RoundedCluster cl) :
    C₁.upper = C₂.upper ↔ C₁.lower ⊆ C₂.upper ∧ C₂.lower ⊆ C₁.upper := by
  rw [C₁.upper_eq, C₂.upper_eq]
  exact closure_eq_iff_subset_closure cl C₁.lower C₂.lower

/-! ### Signed attributes, rounding-up soundness, and supercluster inconsistency -/

/-- A signed attribute `±V` parameterized by an attribute identifier type `ι` (`main.tex:290`). -/
@[ext]
public structure SignedAttr (ι : Type*) where
  /-- Polarity: `true` for `+V`, `false` for `-V`. -/
  positive : Bool
  /-- Attribute symbol identifier `V`. -/
  attrId : ι
  deriving DecidableEq, Repr

/-- Flip the polarity of a signed attribute (`+V ↦ -V`, `-V ↦ +V`). -/
@[expose]
public def SignedAttr.negate {ι : Type*} (a : SignedAttr ι) : SignedAttr ι :=
  ⟨!a.positive, a.attrId⟩

/-- Polarity negation is involutive. -/
@[simp]
public theorem SignedAttr.negate_negate {ι : Type*} (a : SignedAttr ι) :
    a.negate.negate = a := by
  cases a
  simp [SignedAttr.negate]

/-- Interpret a signed attribute `±V` over a carrier `U` given an interpretation of positive
attribute symbols. -/
@[expose]
public def SignedAttr.denote {ι U : Type*} (interp : ι → U → Prop) (a : SignedAttr ι)
    (x : U) : Prop :=
  if a.positive then interp a.attrId x else ¬ interp a.attrId x

/-- Complementary signed attributes cannot hold simultaneously on any element `x`. -/
public theorem SignedAttr.not_denote_and_negate {ι U : Type*} (interp : ι → U → Prop)
    (a : SignedAttr ι) (x : U) :
    ¬ (a.denote interp x ∧ a.negate.denote interp x) := by
  cases a with
  | mk pos id =>
    cases pos <;> simp [SignedAttr.denote, SignedAttr.negate]

/-- A set of conditional cluster registrations is sound for an attribute interpretation `interp`
if every registered implication holds semantically on all elements of `U` (`main.tex:415`). -/
public def ConditionalClustersSound {ι U : Type*} (interp : ι → U → Prop)
    (rules : Set (ConditionalCluster (SignedAttr ι))) : Prop :=
  ∀ r ∈ rules, ∀ x : U, (∀ p ∈ r.premise, p.denote interp x) → r.conclusion.denote interp x

/-- Soundness of attribute rounding-up (`main.tex:341`): under sound conditional clusters, any
element satisfying a lower cluster `L` satisfies every attribute in its upper cluster
`roundUpClosure rules L`. -/
public theorem roundUp_sound {ι U : Type*} {interp : ι → U → Prop}
    {rules : Set (ConditionalCluster (SignedAttr ι))}
    (hsound : ConditionalClustersSound interp rules)
    {L : Set (SignedAttr ι)} {x : U} (hx : ∀ a ∈ L, a.denote interp x) :
    ∀ a ∈ roundUpClosure rules L, a.denote interp x := by
  intro a ha
  change RoundUpMem rules L a at ha
  induction ha with
  | base h => exact hx _ h
  | step hr _ ih => exact hsound _ hr x ih

/-- A rounded-up type `χ⃗⁺ τ` has the exact same denotation as `χ⃗⁻ τ` (`main.tex:341`). -/
public theorem roundUp_denote_iff {ι U : Type*} {interp : ι → U → Prop}
    {rules : Set (ConditionalCluster (SignedAttr ι))}
    (hsound : ConditionalClustersSound interp rules) (L : Set (SignedAttr ι)) (x : U) :
    (∀ a ∈ roundUpClosure rules L, a.denote interp x) ↔ (∀ a ∈ L, a.denote interp x) := by
  constructor
  · intro h a ha
    exact h a ((roundUpClosure rules).le_closure L ha)
  · exact roundUp_sound hsound

/-- Soundness of equalizer supercluster inconsistency (`main.tex:345`): if `x = y`, `x` satisfies
cluster `L₁`, `y` satisfies cluster `L₂`, and the rounded-up supercluster `roundUp(L₁ ∪ L₂)`
contains complementary attributes `a` and `a.negate`, then a contradiction follows. -/
public theorem supercluster_inconsistent_sound {ι U : Type*} {interp : ι → U → Prop}
    {rules : Set (ConditionalCluster (SignedAttr ι))}
    (hsound : ConditionalClustersSound interp rules)
    {L₁ L₂ : Set (SignedAttr ι)} {x y : U} (hxy : x = y)
    (hx : ∀ a ∈ L₁, a.denote interp x) (hy : ∀ a ∈ L₂, a.denote interp y)
    {a : SignedAttr ι}
    (hpos : a ∈ roundUpClosure rules (L₁ ∪ L₂))
    (hneg : a.negate ∈ roundUpClosure rules (L₁ ∪ L₂)) : False := by
  have hunion : ∀ b ∈ L₁ ∪ L₂, b.denote interp x := by
    intro b hb
    rcases hb with h1 | h2
    · exact hx b h1
    · rw [hxy]
      exact hy b h2
  have ha : a.denote interp x := roundUp_sound hsound hunion a hpos
  have hna : a.negate.denote interp x := roundUp_sound hsound hunion a.negate hneg
  exact SignedAttr.not_denote_and_negate interp a x ⟨ha, hna⟩

/-! ### Non-degenerate `ℤ` witness: `positive`, `negative`, `nonzero` (`main.tex:345`) -/

/-- Three concrete arithmetic attributes on `ℤ`: `positive` (`> 0`), `negative` (`< 0`), and
`nonzero` (`≠ 0`), mirroring the `positive negative` example in `main.tex:345`. -/
public inductive IntAttrId : Type
  | positive
  | negative
  | nonzero
  deriving DecidableEq, Repr

/-- Standard interpretation of `IntAttrId` on `ℤ`. -/
@[expose]
public def intAttrInterp : IntAttrId → ℤ → Prop
  | .positive, n => 0 < n
  | .negative, n => n < 0
  | .nonzero, n => n ≠ 0

/-- Sound conditional cluster registrations on `ℤ`: `positive → nonzero`, `negative → nonzero`,
and `positive → ¬negative`. -/
public def intClusterRules : Set (ConditionalCluster (SignedAttr IntAttrId)) :=
  { ⟨{⟨true, .positive⟩}, ⟨true, .nonzero⟩⟩,
    ⟨{⟨true, .negative⟩}, ⟨true, .nonzero⟩⟩,
    ⟨{⟨true, .positive⟩}, ⟨false, .negative⟩⟩ }

/-- `intClusterRules` is semantically sound on `ℤ`. -/
public theorem intClusterRules_sound : ConditionalClustersSound intAttrInterp intClusterRules := by
  intro r hr x hx
  simp only [intClusterRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · have hpos : 0 < x := hx ⟨true, .positive⟩ (Set.mem_singleton _)
    change x ≠ 0
    omega
  · have hneg : x < 0 := hx ⟨true, .negative⟩ (Set.mem_singleton _)
    change x ≠ 0
    omega
  · have hpos : 0 < x := hx ⟨true, .positive⟩ (Set.mem_singleton _)
    change ¬ (x < 0)
    omega

/-- Non-vacuity witness on `ℤ` (`main.tex:341`, `main.tex:345`):
1. `{positive}` and `{positive, nonzero}` have distinct lower clusters yet identical rounded-up
   upper clusters via `closure_eq_iff_subset_closure`.
2. Merging `{positive}` and `{negative}` into a supercluster yields both `+negative` and
   `-negative` in the rounded-up closure, witnessing `supercluster_inconsistent_sound`. -/
public theorem intCluster_nonvacuity :
    let pos : SignedAttr IntAttrId := ⟨true, .positive⟩
    let neg : SignedAttr IntAttrId := ⟨true, .negative⟩
    let nz : SignedAttr IntAttrId := ⟨true, .nonzero⟩
    let cl := roundUpClosure intClusterRules
    cl {pos} = cl {pos, nz} ∧
      neg ∈ cl ({pos} ∪ {neg}) ∧
      neg.negate ∈ cl ({pos} ∪ {neg}) := by
  intro pos neg nz cl
  have hnz_in : nz ∈ cl {pos} := by
    apply RoundUpMem.step (r := ⟨{pos}, nz⟩)
    · simp [intClusterRules, pos, nz]
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact RoundUpMem.base (Set.mem_singleton pos)
  have hcl_eq : cl {pos} = cl {pos, nz} := by
    rw [closure_eq_iff_subset_closure]
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact cl.le_closure _ (Set.mem_insert pos {nz})
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | hmem
      · exact cl.le_closure _ (Set.mem_singleton pos)
      · rw [Set.mem_singleton_iff] at hmem
        subst hmem
        exact hnz_in
  have hneg_in : neg ∈ cl ({pos} ∪ {neg}) :=
    cl.le_closure _ (Or.inr (Set.mem_singleton neg))
  have hnot_neg_in : neg.negate ∈ cl ({pos} ∪ {neg}) := by
    apply RoundUpMem.step (r := ⟨{pos}, neg.negate⟩)
    · simp [intClusterRules, pos, neg, SignedAttr.negate]
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact RoundUpMem.base (Or.inl (Set.mem_singleton pos))
  exact ⟨hcl_eq, hneg_in, hnot_neg_in⟩

end Papers.arxiv_2304_08391
