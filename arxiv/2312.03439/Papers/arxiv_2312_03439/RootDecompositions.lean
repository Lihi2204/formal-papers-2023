module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# Root Decompositions and Numbers $K_{r,s}^\Delta$

This module formalizes $s$-decompositions of roots with respect to a subset $\Delta$ of simple
roots, the decomposition sets $Q_{r,s}^\Delta$, and the structure-constant path sums
$K_{r,s}^\Delta$ in full generality for any valid reduced indecomposable crystallographic Dynkin
type and any Chevalley-system sign choice under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».rootAdd?`, `ChevalleySignChoice`, and `signedStructureConstant`:
  root-sum lookup, negation-invariant sign choices $\eta : \Phi \to \{\pm 1\}$, and the
  associated Chevalley structure constants $N_{r,s}$.
* `Papers.«arxiv-2312.03439».IsRootDecomposition`, `rootDecompositions`, and
  `properRootDecompositions`: $s$-decompositions of a root $r$ with respect to $\Delta$, the finite
  set $Q_{r,s}^\Delta$, height and same-sign properties, and length and permutation uniqueness.
* `Papers.«arxiv-2312.03439».decompositionWeight` and `numberK`: the structure-constant product
  along a decomposition and the integer $K_{r,s}^\Delta$, together with first-step, last-step, and
  sign-coboundary identities.

## Source correspondence

* §3.1 (lines 5567–5610): Definitions 1 and 2 ($s$-decompositions, sets $Q_{r,s}^\Delta$, and
  numbers $K_{r,s}^\Delta$).
-/

public section

namespace Papers.arxiv_2312_03439

open TauCeti TauCeti.DynkinType

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scBase" => DynkinType.simplyConnectedBase

/-! ### 1. Root-Sum Lookup and Signed Chevalley Structure Constants -/

private theorem root_reflectionPerm_self_eq_neg {t : DynkinType} {ht : t.Valid}
    (α : Fin t.numRoots) :
    (scDatum t ht).root ((scDatum t ht).reflectionPerm α α) = -(scDatum t ht).root α := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

/-- The unique root index `γ` of `t.simplyConnectedRootDatum ht` satisfying
`root γ = root α + root β`, or `none` when `root α + root β` is not a root. -/
noncomputable def rootAdd? (t : DynkinType) (ht : t.Valid) (α β : Fin t.numRoots) :
    Option (Fin t.numRoots) :=
  (List.finRange t.numRoots).find? fun γ ↦
    decide ((scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β)

private theorem rootAdd?_def (t : DynkinType) (ht : t.Valid) (α β : Fin t.numRoots) :
    rootAdd? t ht α β =
      (List.finRange t.numRoots).find? fun γ ↦
        decide ((scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :=
  rfl

/-- `rootAdd? t ht α β` returns `some γ` if and only if `root γ = root α + root β`. -/
@[simp, grind =]
theorem rootAdd?_eq_some_iff {t : DynkinType} {ht : t.Valid} {α β γ : Fin t.numRoots} :
    rootAdd? t ht α β = some γ ↔
      (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β := by
  rw [rootAdd?_def]
  refine ⟨fun h ↦ by simpa using List.find?_some h, fun hγ ↦ ?_⟩
  cases h : (List.finRange t.numRoots).find? (fun δ ↦
      decide ((scDatum t ht).root δ = (scDatum t ht).root α + (scDatum t ht).root β)) with
  | none =>
    have hnot := List.find?_eq_none.mp h γ (List.mem_finRange γ)
    simp [hγ] at hnot
  | some δ =>
    have hδ : (scDatum t ht).root δ = (scDatum t ht).root α + (scDatum t ht).root β := by
      simpa using List.find?_some h
    exact congr_arg some ((scDatum t ht).root.injective (hδ.trans hγ.symm))

/-- `rootAdd? t ht α β` returns `none` if and only if `root α + root β` is not in the range of
`root`. -/
@[simp, grind =]
theorem rootAdd?_eq_none_iff {t : DynkinType} {ht : t.Valid} {α β : Fin t.numRoots} :
    rootAdd? t ht α β = none ↔
      (scDatum t ht).root α + (scDatum t ht).root β ∉ Set.range (scDatum t ht).root := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp [Set.mem_range]

/-- Symmetry of root addition lookup: `rootAdd? t ht β α = rootAdd? t ht α β`. -/
theorem rootAdd?_comm (t : DynkinType) (ht : t.Valid) (α β : Fin t.numRoots) :
    rootAdd? t ht β α = rootAdd? t ht α β := by
  cases h : rootAdd? t ht α β with
  | none => rw [rootAdd?_eq_none_iff] at h ⊢; rwa [add_comm]
  | some γ => rw [rootAdd?_eq_some_iff] at h ⊢; rwa [add_comm]

/-- `rootAdd? t ht r (-q) = some u` iff `root r = root q + root u`. -/
theorem rootAdd?_sub_eq_some_iff {t : DynkinType} {ht : t.Valid}
    {r s q : Fin t.numRoots} :
    rootAdd? t ht r ((scDatum t ht).reflectionPerm s s) = some q ↔
      (scDatum t ht).root r = (scDatum t ht).root s + (scDatum t ht).root q := by
  rw [rootAdd?_eq_some_iff, root_reflectionPerm_self_eq_neg]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩

/-- A negation-invariant family of signs $\eta : \Phi \to \{\pm 1\}$ (`ℤˣ`) parameterizing the
rescaling freedom $e_\alpha' = \eta(\alpha) e_\alpha$ between Chevalley systems of Dynkin type
`t`. -/
@[ext]
structure ChevalleySignChoice (t : DynkinType) (ht : t.Valid) where
  /-- Sign factor `±1` assigned to each root index. -/
  sign : Fin t.numRoots → ℤˣ
  /-- Opposite roots carry equal signs, preserving the Chevalley involution condition. -/
  sign_opposite : ∀ α, sign ((scDatum t ht).reflectionPerm α α) = sign α

/-- Trivial Chevalley sign choice assigning `+1` to every root. -/
instance instOneChevalleySignChoice (t : DynkinType) (ht : t.Valid) :
    One (ChevalleySignChoice t ht) where
  one := ⟨fun _ ↦ 1, fun _ ↦ rfl⟩

/-- Pointwise product of two Chevalley sign choices. -/
instance instMulChevalleySignChoice (t : DynkinType) (ht : t.Valid) :
    Mul (ChevalleySignChoice t ht) where
  mul η₁ η₂ := ⟨fun α ↦ η₁.sign α * η₂.sign α, fun α ↦ by
    rw [η₁.sign_opposite, η₂.sign_opposite]⟩

/-- Pointwise inverse of a Chevalley sign choice. -/
instance instInvChevalleySignChoice (t : DynkinType) (ht : t.Valid) :
    Inv (ChevalleySignChoice t ht) where
  inv η := ⟨fun α ↦ (η.sign α)⁻¹, fun α ↦ by rw [η.sign_opposite]⟩

/-- The trivial sign choice `1` assigns `+1` to every root. -/
@[simp, grind =]
theorem ChevalleySignChoice.one_sign {t : DynkinType} {ht : t.Valid} (α : Fin t.numRoots) :
    (1 : ChevalleySignChoice t ht).sign α = 1 := by rfl

/-- Pointwise evaluation of the product of two Chevalley sign choices. -/
@[simp, grind =]
theorem ChevalleySignChoice.mul_sign {t : DynkinType} {ht : t.Valid}
    (η₁ η₂ : ChevalleySignChoice t ht) (α : Fin t.numRoots) :
    (η₁ * η₂).sign α = η₁.sign α * η₂.sign α := by rfl

/-- Pointwise evaluation of the inverse of a Chevalley sign choice. -/
@[simp, grind =]
theorem ChevalleySignChoice.inv_sign {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) :
    (η⁻¹).sign α = (η.sign α)⁻¹ := by rfl

/-- Abelian group structure on `ChevalleySignChoice t ht` under pointwise multiplication. -/
instance instCommGroupChevalleySignChoice (t : DynkinType) (ht : t.Valid) :
    CommGroup (ChevalleySignChoice t ht) where
  mul_assoc a b c :=
    ChevalleySignChoice.ext (funext fun α ↦ mul_assoc (a.sign α) (b.sign α) (c.sign α))
  one_mul a := ChevalleySignChoice.ext (funext fun α ↦ one_mul (a.sign α))
  mul_one a := ChevalleySignChoice.ext (funext fun α ↦ mul_one (a.sign α))
  inv_mul_cancel a := ChevalleySignChoice.ext (funext fun α ↦ inv_mul_cancel (a.sign α))
  mul_comm a b := ChevalleySignChoice.ext (funext fun α ↦ mul_comm (a.sign α) (b.sign α))

/-- The Chevalley structure constant $N_{\alpha,\beta}^\eta$ associated with a sign choice `η`:
equal to $\eta(\alpha)\eta(\beta)\eta(\gamma) N_{\alpha,\beta}$ when $\gamma = \alpha + \beta$ is a
root of `t.simplyConnectedRootDatum ht`, and `0` otherwise. -/
noncomputable def signedStructureConstant {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α β : Fin t.numRoots) : ℤ :=
  match rootAdd? t ht α β with
  | some γ => (η.sign α : ℤ) * (η.sign β : ℤ) * (η.sign γ : ℤ) * t.structureConstant ht α β
  | none => 0

/-- Unfolding identity for `signedStructureConstant`. -/
theorem signedStructureConstant_def {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α β : Fin t.numRoots) :
    signedStructureConstant η α β =
      match rootAdd? t ht α β with
      | some γ => (η.sign α : ℤ) * (η.sign β : ℤ) * (η.sign γ : ℤ) * t.structureConstant ht α β
      | none => 0 := by rfl

/-- Explicit value of `signedStructureConstant η α β` when `root γ = root α + root β`. -/
theorem signedStructureConstant_of_root_eq_add {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    signedStructureConstant η α β =
      (η.sign α : ℤ) * (η.sign β : ℤ) * (η.sign γ : ℤ) * t.structureConstant ht α β := by
  rw [signedStructureConstant_def, rootAdd?_eq_some_iff.mpr hγ]

/-- `signedStructureConstant η α β` vanishes when `root α + root β` is not a root. -/
theorem signedStructureConstant_eq_zero {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {α β : Fin t.numRoots}
    (h : (scDatum t ht).root α + (scDatum t ht).root β ∉ Set.range (scDatum t ht).root) :
    signedStructureConstant η α β = 0 := by
  rw [signedStructureConstant_def, rootAdd?_eq_none_iff.mpr h]

/-- At the trivial sign choice `1`, `signedStructureConstant` agrees with
`TauCeti.DynkinType.structureConstant`. -/
@[simp, grind =]
theorem signedStructureConstant_one {t : DynkinType} {ht : t.Valid} (α β : Fin t.numRoots) :
    signedStructureConstant (1 : ChevalleySignChoice t ht) α β = t.structureConstant ht α β := by
  rw [signedStructureConstant_def]
  cases h : rootAdd? t ht α β with
  | none => exact (structureConstant_eq_zero (rootAdd?_eq_none_iff.mp h)).symm
  | some γ => simp

/-- Skew-symmetry of signed Chevalley structure constants:
$N_{\beta,\alpha} = -N_{\alpha,\beta}$. -/
theorem signedStructureConstant_skew {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α β : Fin t.numRoots) :
    signedStructureConstant η β α = -signedStructureConstant η α β := by
  rw [signedStructureConstant_def, signedStructureConstant_def, rootAdd?_comm]
  cases rootAdd? t ht α β with
  | none => simp
  | some γ => rw [structureConstant_skew]; ring

/-- Negation relation for signed Chevalley structure constants:
$N_{-\alpha,-\beta} = -N_{\alpha,\beta}$. -/
@[simp, grind =]
theorem signedStructureConstant_reflectionPerm_self {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α β : Fin t.numRoots) :
    signedStructureConstant η ((scDatum t ht).reflectionPerm α α)
        ((scDatum t ht).reflectionPerm β β) =
      -signedStructureConstant η α β := by
  cases h : rootAdd? t ht α β with
  | none =>
    have hnone := rootAdd?_eq_none_iff.mp h
    rw [signedStructureConstant_eq_zero η, signedStructureConstant_eq_zero η hnone, neg_zero]
    rintro ⟨δ, hδ⟩
    refine hnone ⟨(scDatum t ht).reflectionPerm δ δ, ?_⟩
    rw [root_reflectionPerm_self_eq_neg, hδ, root_reflectionPerm_self_eq_neg,
      root_reflectionPerm_self_eq_neg, neg_add, neg_neg, neg_neg]
  | some γ =>
    have hγ := rootAdd?_eq_some_iff.mp h
    have hγ' : (scDatum t ht).root ((scDatum t ht).reflectionPerm γ γ) =
        (scDatum t ht).root ((scDatum t ht).reflectionPerm α α) +
          (scDatum t ht).root ((scDatum t ht).reflectionPerm β β) := by
      rw [root_reflectionPerm_self_eq_neg, root_reflectionPerm_self_eq_neg,
        root_reflectionPerm_self_eq_neg, hγ, neg_add]
    rw [signedStructureConstant_of_root_eq_add η hγ', signedStructureConstant_of_root_eq_add η hγ,
      η.sign_opposite α, η.sign_opposite β, η.sign_opposite γ,
      structureConstant_reflectionPerm_self_reflectionPerm_self]
    ring

/-- `signedStructureConstant η α β` is nonzero if and only if `root α + root β` is a root. -/
theorem signedStructureConstant_ne_zero_iff {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {α β : Fin t.numRoots} :
    signedStructureConstant η α β ≠ 0 ↔
      (scDatum t ht).root α + (scDatum t ht).root β ∈ Set.range (scDatum t ht).root := by
  refine ⟨fun hne ↦ by by_contra hnot; exact hne (signedStructureConstant_eq_zero η hnot), ?_⟩
  rintro ⟨γ, hγ⟩
  rw [signedStructureConstant_of_root_eq_add η hγ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (structureConstant_ne_zero ⟨γ, hγ⟩) <;>
    exact Units.ne_zero _

/-! ### 2. $s$-Decompositions, Sets $Q_{r,s}^\Delta$, Height, Same-Sign, and Uniqueness -/

private theorem height_add_of_root_eq_add {t : DynkinType} {ht : t.Valid}
    {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    (scBase t ht).height γ = (scBase t ht).height α + (scBase t ht).height β := by
  have hrat : (t.rationalRootSystem ht).root γ =
      (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
    ext k; simp [root_rationalRootSystem, hγ]
  have hmap := congr_arg (heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)) hrat
  rw [map_add, heightLinearMap_root, heightLinearMap_root, heightLinearMap_root,
    height_rationalBase, height_rationalBase, height_rationalBase] at hmap
  exact_mod_cast hmap

/-- Negating a root via `reflectionPerm α α` negates its height. -/
theorem height_reflectionPerm_self_eq_neg {t : DynkinType} {ht : t.Valid}
    (α : Fin t.numRoots) :
    (scBase t ht).height ((scDatum t ht).reflectionPerm α α) = -(scBase t ht).height α := by
  have hrat : (t.rationalRootSystem ht).root ((scDatum t ht).reflectionPerm α α) =
      -(t.rationalRootSystem ht).root α := by
    rw [← reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  have hmap := congr_arg (heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)) hrat
  rw [map_neg, heightLinearMap_root, heightLinearMap_root,
    height_rationalBase, height_rationalBase] at hmap
  exact_mod_cast hmap

/-- Inductive characterization of tuples `qs : List (Fin t.numRoots)` belonging to $Q_{r,s}^\Delta$:
`[]` represents the single element of $Q_{s,s}^\Delta = \{0\}$, and `q :: qs` steps from `s` by
`q ∈ Δ` to a root `s₁` with `root s₁ = root s + root q` and decomposes `r` from `s₁` along `qs`. -/
inductive IsRootDecomposition (t : DynkinType) (ht : t.Valid) (Δ : Finset (Fin t.numRoots)) :
    Fin t.numRoots → List (Fin t.numRoots) → Fin t.numRoots → Prop
  | nil (s : Fin t.numRoots) : IsRootDecomposition t ht Δ s [] s
  | cons {s q s₁ r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
      (hq : q ∈ Δ)
      (hs₁ : (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q)
      (hrest : IsRootDecomposition t ht Δ s₁ qs r) :
      IsRootDecomposition t ht Δ s (q :: qs) r

/-- Empty-list characterization of `IsRootDecomposition`: `[]` decomposes `r` from `s` iff
`r = s`. -/
@[simp, grind =]
theorem isRootDecomposition_nil_iff {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} :
    IsRootDecomposition t ht Δ s [] r ↔ r = s :=
  ⟨fun h ↦ by cases h; rfl, by rintro rfl; exact .nil r⟩

/-- Cons characterization of `IsRootDecomposition`. -/
theorem isRootDecomposition_cons_iff {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s q r : Fin t.numRoots} {qs : List (Fin t.numRoots)} :
    IsRootDecomposition t ht Δ s (q :: qs) r ↔
      q ∈ Δ ∧ ∃ s₁, (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q ∧
        IsRootDecomposition t ht Δ s₁ qs r :=
  ⟨fun h ↦ by cases h with | cons hq hs₁ hrest => exact ⟨hq, _, hs₁, hrest⟩,
   fun ⟨hq, _, hs₁, hrest⟩ ↦ .cons hq hs₁ hrest⟩

/-- Appending a single step `q ∈ Δ` at the end of an $s$-decomposition of `u` gives an
$s$-decomposition of `r` whenever `root r = root u + root q`. -/
theorem IsRootDecomposition.snoc {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s u q r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs u) (hq : q ∈ Δ)
    (hr : (scDatum t ht).root r = (scDatum t ht).root u + (scDatum t ht).root q) :
    IsRootDecomposition t ht Δ s (qs ++ [q]) r := by
  induction qs generalizing s with
  | nil => obtain rfl := isRootDecomposition_nil_iff.mp h; exact .cons hq hr (.nil r)
  | cons q₀ qs ih =>
    obtain ⟨hq₀, s₁, hs₁, hrest⟩ := isRootDecomposition_cons_iff.mp h
    exact .cons hq₀ hs₁ (ih hrest)

private theorem IsRootDecomposition.exists_snoc_of_ne_nil {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) (hne : qs ≠ []) :
    ∃ (qs' : List (Fin t.numRoots)) (q u : Fin t.numRoots),
      qs = qs' ++ [q] ∧ q ∈ Δ ∧
      (scDatum t ht).root r = (scDatum t ht).root u + (scDatum t ht).root q ∧
      IsRootDecomposition t ht Δ s qs' u := by
  induction qs generalizing s with
  | nil => exact absurd rfl hne
  | cons q₀ qs ih =>
    obtain ⟨hq₀, s₁, hs₁, hrest⟩ := isRootDecomposition_cons_iff.mp h
    by_cases hqs : qs = []
    · subst hqs; obtain rfl := isRootDecomposition_nil_iff.mp hrest
      exact ⟨[], q₀, s, rfl, hq₀, hs₁, .nil s⟩
    · obtain ⟨qs', q, u, rfl, hq, hr, hdecomp'⟩ := ih hrest hqs
      exact ⟨q₀ :: qs', q, u, rfl, hq, hr, .cons hq₀ hs₁ hdecomp'⟩

/-- Equivalence between `IsRootDecomposition` and the partial-sum condition that every prefix sum
$s + q_1 + \cdots + q_i$ ($1 \le i \le m$) is a root with total sum $r$. -/
theorem isRootDecomposition_iff_partialSums {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)} :
    IsRootDecomposition t ht Δ s qs r ↔
      (∀ q ∈ qs, q ∈ Δ) ∧
      (∀ i : Fin qs.length,
        (scDatum t ht).root s + ((qs.take (i.1 + 1)).map (scDatum t ht).root).sum ∈
          Set.range (scDatum t ht).root) ∧
      (scDatum t ht).root r = (scDatum t ht).root s + (qs.map (scDatum t ht).root).sum := by
  induction qs generalizing s with
  | nil =>
    simp only [isRootDecomposition_nil_iff, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.length_nil, List.map_nil, List.sum_nil, add_zero, true_and]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (scDatum t ht).root.injective h⟩
  | cons q qs ih =>
    rw [isRootDecomposition_cons_iff]
    constructor
    · rintro ⟨hq, s₁, hs₁, hrest⟩
      obtain ⟨hmem, hpart, htot⟩ := ih.mp hrest
      refine ⟨List.forall_mem_cons.mpr ⟨hq, hmem⟩, ?_, ?_⟩
      · intro ⟨i, hi⟩
        cases i with
        | zero =>
          simp only [zero_add, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          exact ⟨s₁, hs₁⟩
        | succ j =>
          have hp := hpart ⟨j, Nat.lt_of_succ_lt_succ hi⟩
          rw [hs₁, add_assoc] at hp
          simpa only [List.take_succ_cons, List.map_cons, List.sum_cons] using hp
      · simp only [List.map_cons, List.sum_cons]; rw [htot, hs₁, add_assoc]
    · rintro ⟨hmem, hpart, htot⟩
      obtain ⟨hq, hmem'⟩ := List.forall_mem_cons.mp hmem
      have h0 := hpart ⟨0, Nat.zero_lt_succ _⟩
      simp only [zero_add, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at h0
      obtain ⟨s₁, hs₁⟩ := h0
      refine ⟨hq, s₁, hs₁, ih.mpr ⟨hmem', ?_, ?_⟩⟩
      · intro ⟨j, hj⟩
        have hsucc := hpart ⟨j + 1, Nat.succ_lt_succ hj⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hsucc
        rwa [← add_assoc, ← hs₁] at hsucc
      · simp only [List.map_cons, List.sum_cons] at htot
        rwa [← add_assoc, ← hs₁] at htot

/-- Every element in a valid $s$-decomposition `qs` belongs to `Δ`. -/
theorem IsRootDecomposition.subset {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) : ∀ q ∈ qs, q ∈ Δ :=
  (isRootDecomposition_iff_partialSums.mp h).1

/-- Root-sum identity along an $s$-decomposition: `root r = root s + ∑ q ← qs, root q`. -/
theorem IsRootDecomposition.root_eq_add_sum {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) :
    (scDatum t ht).root r = (scDatum t ht).root s + (qs.map (scDatum t ht).root).sum :=
  (isRootDecomposition_iff_partialSums.mp h).2.2

/-- When `Δ ⊆ b.support`, an $s$-decomposition `qs` of `r` increases root height by `qs.length`:
$\mathrm{ht}(r) = \mathrm{ht}(s) + |qs|$. -/
theorem IsRootDecomposition.height_eq {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) (hΔ : Δ ⊆ (scBase t ht).support) :
    (scBase t ht).height r = (scBase t ht).height s + (qs.length : ℤ) := by
  induction h with
  | nil s => simp
  | cons hq hs₁ _ ih =>
    have hq_ht : (scBase t ht).height _ = 1 :=
      (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hΔ hq)
    have hstep := height_add_of_root_eq_add hs₁
    rw [hq_ht] at hstep; rw [ih, hstep, List.length_cons]; omega

/-- For `r ≠ s` and `Δ ⊆ b.support`, the existence of an $s$-decomposition of `r` implies
$0 < \mathrm{ht}(r) - \mathrm{ht}(s)$. -/
theorem IsRootDecomposition.height_sub_pos {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r)
    (hΔ : Δ ⊆ (scBase t ht).support) (hne : r ≠ s) :
    0 < (scBase t ht).height r - (scBase t ht).height s := by
  have hht := h.height_eq hΔ
  cases qs with
  | nil => exact absurd (isRootDecomposition_nil_iff.mp h) hne
  | cons _ _ => simp only [List.length_cons] at hht; omega

/-- Adding a simple root `q` to a positive root `s` keeps the resulting root positive. -/
theorem mem_posRoots_step {t : DynkinType} {ht : t.Valid} {s q s₁ : Fin t.numRoots}
    (hs : s ∈ posRoots (scDatum t ht) (scBase t ht)) (hq : q ∈ (scBase t ht).support)
    (hs₁ : (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q) :
    s₁ ∈ posRoots (scDatum t ht) (scBase t ht) :=
  add_mem_posRoots (scDatum t ht) (scBase t ht) hs
    (support_subset_posRoots (scDatum t ht) (scBase t ht) hq) hs₁

/-- Adding a simple root `q` to a negative root `s` keeps the resulting root negative. -/
theorem mem_negRoots_step {t : DynkinType} {ht : t.Valid} {s q s₁ : Fin t.numRoots}
    (hs : s ∈ negRoots (scDatum t ht) (scBase t ht)) (hq : q ∈ (scBase t ht).support)
    (hs₁ : (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q) :
    s₁ ∈ negRoots (scDatum t ht) (scBase t ht) := by
  have hs_ht : (scBase t ht).height s < 0 := height_neg_of_mem_negRoots (scDatum t ht) _ hs
  have hq_ht : (scBase t ht).height q = 1 :=
    (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr hq
  have hs₁_ht := height_add_of_root_eq_add hs₁
  rw [hq_ht] at hs₁_ht
  rw [← not_mem_posRoots_iff_mem_negRoots (scDatum t ht) (scBase t ht)]
  intro hs₁_pos
  have hge : 1 ≤ (scBase t ht).height s₁ := one_le_height_of_mem_posRoots (scDatum t ht) _ hs₁_pos
  omega

/-- Same-sign property of $s$-decompositions: when `Δ ⊆ b.support`, if `qs` decomposes `r` from
`s`, then either both `r` and `s` are positive roots or both `r` and `s` are negative roots. -/
theorem IsRootDecomposition.same_sign {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) (hΔ : Δ ⊆ (scBase t ht).support) :
    (r ∈ posRoots (scDatum t ht) (scBase t ht) ∧ s ∈ posRoots (scDatum t ht) (scBase t ht)) ∨
      (r ∈ negRoots (scDatum t ht) (scBase t ht) ∧ s ∈ negRoots (scDatum t ht) (scBase t ht)) := by
  rcases mem_posRoots_or_mem_negRoots (scDatum t ht) (scBase t ht) s with hs | hs
  · left; refine ⟨?_, hs⟩
    induction h with
    | nil => exact hs
    | cons hq hs₁ _ ih => exact ih (mem_posRoots_step hs (hΔ hq) hs₁)
  · right; refine ⟨?_, hs⟩
    induction h with
    | nil => exact hs
    | cons hq hs₁ _ ih => exact ih (mem_negRoots_step hs (hΔ hq) hs₁)

private theorem toWeightBasis_repr_sum_map {t : DynkinType} {ht : t.Valid}
    {qs : List (Fin t.numRoots)} (hqs : ∀ q ∈ qs, q ∈ (scBase t ht).support)
    (i : (t.rationalBase ht).support) :
    (t.rationalBase ht).toWeightBasis.repr ((qs.map (t.rationalRootSystem ht).root).sum) i =
      (qs.count i.1 : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq_mem : q ∈ (t.rationalBase ht).support := by
      rw [support_rationalBase]; exact hqs q List.mem_cons_self
    have hqs' : ∀ x ∈ qs, x ∈ (scBase t ht).support :=
      fun x hx ↦ hqs x (List.mem_cons_of_mem q hx)
    simp only [List.map_cons, List.sum_cons, map_add, Finsupp.add_apply, ih hqs']
    have hrepr := DFunLike.congr_fun ((t.rationalBase ht).toWeightBasis_repr_root ⟨q, hq_mem⟩) i
    change ((t.rationalBase ht).toWeightBasis.repr ((t.rationalRootSystem ht).root q)) i =
      (Finsupp.single ⟨q, hq_mem⟩ (1 : ℚ)) i at hrepr
    rw [hrepr, Finsupp.single_apply, List.count_cons]
    by_cases hqi : (⟨q, hq_mem⟩ : (t.rationalBase ht).support) = i
    · have hqval : q = i.1 := congr_arg Subtype.val hqi; simp [hqval, add_comm]
    · have hqval : q ≠ i.1 := fun h ↦ hqi (Subtype.ext h); simp [hqi, hqval]

/-- Permutation uniqueness of $s$-decompositions: when `Δ ⊆ b.support`, any two $s$-decompositions
`qs₁` and `qs₂` of `r` with respect to `Δ` are permutations of one another (`qs₁.Perm qs₂`). -/
theorem IsRootDecomposition.perm {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs₁ qs₂ : List (Fin t.numRoots)}
    (h₁ : IsRootDecomposition t ht Δ s qs₁ r) (h₂ : IsRootDecomposition t ht Δ s qs₂ r)
    (hΔ : Δ ⊆ (scBase t ht).support) :
    qs₁.Perm qs₂ := by
  rw [List.perm_iff_count]
  intro q
  by_cases hq : q ∈ (scBase t ht).support
  · have hq_rat : q ∈ (t.rationalBase ht).support := by rwa [support_rationalBase]
    have hsum_int : (qs₁.map (scDatum t ht).root).sum = (qs₂.map (scDatum t ht).root).sum :=
      add_left_cancel (h₁.root_eq_add_sum.symm.trans h₂.root_eq_add_sum)
    have hsum_rat : (qs₁.map (t.rationalRootSystem ht).root).sum =
        (qs₂.map (t.rationalRootSystem ht).root).sum := by
      ext k
      have hk := congr_fun hsum_int k
      have hcast : ∀ l : List (Fin t.numRoots),
          (l.map (t.rationalRootSystem ht).root).sum k =
            (((l.map (scDatum t ht).root).sum k : ℤ) : ℚ) := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp [root_rationalRootSystem, ih]
      rw [hcast, hcast, hk]
    have hcoord := congr_arg
      (fun v ↦ (t.rationalBase ht).toWeightBasis.repr v ⟨q, hq_rat⟩) hsum_rat
    rw [toWeightBasis_repr_sum_map (fun x hx ↦ hΔ (h₁.subset x hx)),
      toWeightBasis_repr_sum_map (fun x hx ↦ hΔ (h₂.subset x hx))] at hcoord
    exact_mod_cast hcoord
  · rw [List.count_eq_zero.mpr (fun hm ↦ hq (hΔ (h₁.subset q hm))),
      List.count_eq_zero.mpr (fun hm ↦ hq (hΔ (h₂.subset q hm)))]

private def swapZeroOne (n : ℕ) : Equiv.Perm (Fin (n + 2)) where
  toFun
    | ⟨0, _⟩ => ⟨1, Nat.one_lt_succ_succ n⟩
    | ⟨1, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨k + 2, hk⟩ => ⟨k + 2, hk⟩
  invFun
    | ⟨0, _⟩ => ⟨1, Nat.one_lt_succ_succ n⟩
    | ⟨1, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
    | ⟨k + 2, hk⟩ => ⟨k + 2, hk⟩
  left_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨_ + 2, _⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨_ + 2, _⟩ => rfl

private theorem exists_perm_fin_of_list_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ π : Equiv.Perm (Fin l₁.length), ∀ i : Fin l₁.length,
      l₁.get i = l₂.get ⟨(π i).1, h.length_eq ▸ (π i).2⟩ := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | cons _ _ ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨{
      toFun := Fin.cases 0 (fun i ↦ (π i).succ)
      invFun := Fin.cases 0 (fun i ↦ (π.symm i).succ)
      left_inv := fun i ↦ by cases i using Fin.cases <;> simp
      right_inv := fun i ↦ by cases i using Fin.cases <;> simp
    }, fun i ↦ ?_⟩
    cases i using Fin.cases with | zero => rfl | succ j => exact hπ j
  | @swap x y l =>
    refine ⟨swapZeroOne l.length, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, _⟩ <;> rfl
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    obtain ⟨π₁, hπ₁⟩ := ih₁; obtain ⟨π₂, hπ₂⟩ := ih₂
    let e₁₂ : Fin l₁.length ≃ Fin l₂.length := finCongr h₁₂.length_eq
    exact ⟨π₁.trans (e₁₂.trans (π₂.trans e₁₂.symm)), fun i ↦ (hπ₁ i).trans (hπ₂ (e₁₂ (π₁ i)))⟩

/-- Explicit index-permutation uniqueness of $s$-decompositions: when `Δ ⊆ b.support`, any two
$s$-decompositions `qs₁` and `qs₂` of `r` have equal length and differ by a permutation `π` of
`Fin qs₁.length`. -/
theorem IsRootDecomposition.length_eq_and_exists_perm {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs₁ qs₂ : List (Fin t.numRoots)}
    (h₁ : IsRootDecomposition t ht Δ s qs₁ r) (h₂ : IsRootDecomposition t ht Δ s qs₂ r)
    (hΔ : Δ ⊆ (scBase t ht).support) :
    qs₁.length = qs₂.length ∧
      ∃ π : Equiv.Perm (Fin qs₁.length), ∀ i : Fin qs₁.length,
        qs₁.get i = qs₂.get ⟨(π i).1, (h₁.perm h₂ hΔ).length_eq ▸ (π i).2⟩ :=
  ⟨(h₁.perm h₂ hΔ).length_eq, exists_perm_fin_of_list_perm (h₁.perm h₂ hΔ)⟩

/-- Finite set of $s$-decompositions of `r` with respect to `Δ` of exact tuple length `k`. -/
noncomputable def rootDecompositionsOfLength (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) :
    ℕ → Fin t.numRoots → Fin t.numRoots → Finset (List (Fin t.numRoots))
  | 0, r, s => if r = s then {[]} else ∅
  | k + 1, r, s =>
    Δ.biUnion fun q ↦
      match rootAdd? t ht s q with
      | some s₁ => (rootDecompositionsOfLength t ht Δ k r s₁).map ⟨List.cons q, List.cons_injective⟩
      | none => ∅

/-- Unfolding identity for `rootDecompositionsOfLength` at length `0`. -/
theorem rootDecompositionsOfLength_zero (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) :
    rootDecompositionsOfLength t ht Δ 0 r s = if r = s then {[]} else ∅ := by rfl

/-- Unfolding identity for `rootDecompositionsOfLength` at length `k + 1`. -/
theorem rootDecompositionsOfLength_succ (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (k : ℕ) (r s : Fin t.numRoots) :
    rootDecompositionsOfLength t ht Δ (k + 1) r s =
      Δ.biUnion fun q ↦
        match rootAdd? t ht s q with
        | some s₁ =>
          (rootDecompositionsOfLength t ht Δ k r s₁).map ⟨List.cons q, List.cons_injective⟩
        | none => ∅ := by rfl

/-- Membership in `rootDecompositionsOfLength t ht Δ k r s` holds iff `qs` is an $s$-decomposition
of `r` with `qs.length = k`. -/
@[simp, grind =]
theorem mem_rootDecompositionsOfLength_iff {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {k : ℕ} {r s : Fin t.numRoots} {qs : List (Fin t.numRoots)} :
    qs ∈ rootDecompositionsOfLength t ht Δ k r s ↔
      IsRootDecomposition t ht Δ s qs r ∧ qs.length = k := by
  induction k generalizing s qs with
  | zero =>
    simp only [rootDecompositionsOfLength]
    split_ifs with hrs
    · subst hrs; simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h ▸ .nil r, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · simp only [Finset.notMem_empty, List.length_eq_zero_iff, false_iff, not_and]
      rintro h rfl; exact hrs (isRootDecomposition_nil_iff.mp h)
  | succ k ih =>
    simp only [rootDecompositionsOfLength, Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, hmem⟩
      cases hadd : rootAdd? t ht s q with
      | none => simp [hadd] at hmem
      | some s₁ =>
        rw [hadd, Finset.mem_map] at hmem
        obtain ⟨qs', hqs', rfl⟩ := hmem
        obtain ⟨hdecomp, hlen⟩ := ih.mp hqs'
        exact ⟨.cons hq (rootAdd?_eq_some_iff.mp hadd) hdecomp, by simp [hlen]⟩
    · rintro ⟨hdecomp, hlen⟩
      cases qs with
      | nil => simp at hlen
      | cons q qs' =>
        obtain ⟨hq, s₁, hs₁, hrest⟩ := isRootDecomposition_cons_iff.mp hdecomp
        refine ⟨q, hq, ?_⟩
        rw [rootAdd?_eq_some_iff.mpr hs₁, Finset.mem_map]
        exact ⟨qs', ih.mpr ⟨hrest, Nat.succ.inj hlen⟩, rfl⟩

/-- The finite decomposition set $Q_{r,s}^\Delta$ of ordered tuples in $\Delta$ decomposing `r`
from `s` (with $Q_{s,s}^\Delta = \{[]\}$ representing $\{0\}$). -/
noncomputable def rootDecompositions (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) : Finset (List (Fin t.numRoots)) :=
  if (scBase t ht).height s ≤ (scBase t ht).height r then
    rootDecompositionsOfLength t ht Δ ((scBase t ht).height r - (scBase t ht).height s).toNat r s
  else ∅

/-- Unfolding identity for `rootDecompositions`. -/
theorem rootDecompositions_def (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) :
    rootDecompositions t ht Δ r s =
      if (scBase t ht).height s ≤ (scBase t ht).height r then
        rootDecompositionsOfLength t ht Δ
          ((scBase t ht).height r - (scBase t ht).height s).toNat r s
      else ∅ := by rfl

/-- When `Δ ⊆ b.support`, `qs ∈ rootDecompositions t ht Δ r s` if and only if
`IsRootDecomposition t ht Δ s qs r`. -/
@[simp, grind =]
theorem mem_rootDecompositions_iff {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} (hΔ : Δ ⊆ (scBase t ht).support)
    {r s : Fin t.numRoots} {qs : List (Fin t.numRoots)} :
    qs ∈ rootDecompositions t ht Δ r s ↔ IsRootDecomposition t ht Δ s qs r := by
  rw [rootDecompositions_def]
  split_ifs with hle
  · rw [mem_rootDecompositionsOfLength_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have hht := h.height_eq hΔ; omega
  · simp only [Finset.notMem_empty, false_iff]
    intro h; have hht := h.height_eq hΔ; omega

/-- Diagonal normalization $Q_{s,s}^\Delta = \{[]\}$ (cardinality `1`, representing $\{0\}$). -/
@[simp, grind =]
theorem rootDecompositions_self (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (s : Fin t.numRoots) :
    rootDecompositions t ht Δ s s = {[]} := by
  simp [rootDecompositions_def, rootDecompositionsOfLength]

/-- When $\mathrm{ht}(r) < \mathrm{ht}(s)$, $Q_{r,s}^\Delta$ is empty. -/
theorem rootDecompositions_eq_empty_of_height_lt {t : DynkinType} {ht : t.Valid}
    (Δ : Finset (Fin t.numRoots)) {r s : Fin t.numRoots}
    (h : (scBase t ht).height r < (scBase t ht).height s) :
    rootDecompositions t ht Δ r s = ∅ := by
  rw [rootDecompositions_def, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le.mpr h)

/-- When $\mathrm{ht}(r) \le \mathrm{ht}(s)$ and $r \ne s$, $Q_{r,s}^\Delta$ is empty. -/
theorem rootDecompositions_eq_empty_of_height_le_of_ne {t : DynkinType} {ht : t.Valid}
    (Δ : Finset (Fin t.numRoots)) {r s : Fin t.numRoots}
    (h : (scBase t ht).height r ≤ (scBase t ht).height s) (hne : r ≠ s) :
    rootDecompositions t ht Δ r s = ∅ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact rootDecompositions_eq_empty_of_height_lt Δ hlt
  · simp [rootDecompositions_def, heq, rootDecompositionsOfLength, hne]

/-- The finite set of nonempty $s$-decompositions $(q_1, \dots, q_m)$ ($m \ge 1$) of `r` with
respect to `Δ`, which vanishes on the diagonal `r = s` and agrees with $Q_{r,s}^\Delta$ for
`r ≠ s`. -/
noncomputable def properRootDecompositions (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) : Finset (List (Fin t.numRoots)) :=
  (rootDecompositions t ht Δ r s).filter fun qs ↦ qs ≠ []

/-- Unfolding identity for `properRootDecompositions`. -/
theorem properRootDecompositions_def (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) :
    properRootDecompositions t ht Δ r s =
      (rootDecompositions t ht Δ r s).filter fun qs ↦ qs ≠ [] := by rfl

/-- There are no nonempty $s$-decompositions of `s` itself. -/
@[simp, grind =]
theorem properRootDecompositions_self (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (s : Fin t.numRoots) :
    properRootDecompositions t ht Δ s s = ∅ := by
  simp [properRootDecompositions_def]

/-- For `r ≠ s`, `properRootDecompositions t ht Δ r s` coincides with `rootDecompositions`
($Q_{r,s}^\Delta$). -/
theorem properRootDecompositions_eq_rootDecompositions_of_ne {t : DynkinType} {ht : t.Valid}
    (Δ : Finset (Fin t.numRoots)) {r s : Fin t.numRoots} (hne : r ≠ s) :
    properRootDecompositions t ht Δ r s = rootDecompositions t ht Δ r s := by
  rw [properRootDecompositions_def, Finset.filter_eq_self]
  intro qs hqs rfl
  rw [rootDecompositions_def] at hqs
  split_ifs at hqs with hle
  · exact hne (isRootDecomposition_nil_iff.mp (mem_rootDecompositionsOfLength_iff.mp hqs).1)
  · exact (Finset.notMem_empty _ hqs).elim

/-! ### 3. Structure-Constant Weights and Numbers $K_{r,s}^\Delta$ -/

/-- Product $N_{s,q_1} N_{s+q_1,q_2} \cdots N_{s+q_1+\cdots+q_{m-1},q_m}$ of signed Chevalley
structure constants along a tuple `qs` starting at `s` (`1` on `[]`). -/
noncomputable def decompositionWeight {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (s : Fin t.numRoots) : List (Fin t.numRoots) → ℤ
  | [] => 1
  | q :: qs =>
    match rootAdd? t ht s q with
    | some s₁ => signedStructureConstant η s q * decompositionWeight η s₁ qs
    | none => 0

/-- Weight of the trivial tuple `[]` is `1`. -/
@[simp, grind =]
theorem decompositionWeight_nil {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (s : Fin t.numRoots) :
    decompositionWeight η s [] = 1 := by rfl

/-- Unfolding identity for `decompositionWeight` on `q :: qs`. -/
theorem decompositionWeight_cons {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (s q : Fin t.numRoots) (qs : List (Fin t.numRoots)) :
    decompositionWeight η s (q :: qs) =
      match rootAdd? t ht s q with
      | some s₁ => signedStructureConstant η s q * decompositionWeight η s₁ qs
      | none => 0 := by rfl

/-- Cons step for `decompositionWeight` when `root s₁ = root s + root q`. -/
theorem decompositionWeight_cons_of_root_eq_add {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {s q s₁ : Fin t.numRoots}
    (hs₁ : (scDatum t ht).root s₁ = (scDatum t ht).root s + (scDatum t ht).root q)
    (qs : List (Fin t.numRoots)) :
    decompositionWeight η s (q :: qs) =
      signedStructureConstant η s q * decompositionWeight η s₁ qs := by
  simp [decompositionWeight, rootAdd?_eq_some_iff.mpr hs₁]

/-- Snoc step for `decompositionWeight` along a valid $s$-decomposition `qs` of `u`: appending `[q]`
multiplies the weight by `signedStructureConstant η u q`. -/
theorem IsRootDecomposition.decompositionWeight_snoc {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s u : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs u)
    (η : ChevalleySignChoice t ht) (q : Fin t.numRoots) :
    decompositionWeight η s (qs ++ [q]) =
      decompositionWeight η s qs * signedStructureConstant η u q := by
  induction h with
  | nil s =>
    simp only [List.nil_append, one_mul, decompositionWeight]
    cases hadd : rootAdd? t ht s q with
    | none => exact (signedStructureConstant_eq_zero η (rootAdd?_eq_none_iff.mp hadd)).symm
    | some s₁ => simp
  | cons _ hs₁ _ ih =>
    rw [List.cons_append, decompositionWeight_cons_of_root_eq_add η hs₁,
      decompositionWeight_cons_of_root_eq_add η hs₁, ih, mul_assoc]

private theorem units_int_mul_self (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

/-- Sign-coboundary transformation law for `decompositionWeight`: intermediate signs telescope via
$(\eta(s_i))^2 = 1$, leaving $\eta(s)\eta(r) \prod_{q \in qs} \eta(q)$ times the untwisted
weight. -/
theorem IsRootDecomposition.decompositionWeight_eq_mul_one {t : DynkinType} {ht : t.Valid}
    {Δ : Finset (Fin t.numRoots)} {s r : Fin t.numRoots} {qs : List (Fin t.numRoots)}
    (h : IsRootDecomposition t ht Δ s qs r) (η : ChevalleySignChoice t ht) :
    decompositionWeight η s qs =
      (η.sign s : ℤ) * (η.sign r : ℤ) * (qs.map fun q ↦ (η.sign q : ℤ)).prod *
        decompositionWeight (1 : ChevalleySignChoice t ht) s qs := by
  induction h with
  | nil s =>
    simp only [decompositionWeight_nil, List.map_nil, List.prod_nil, mul_one]
    exact (units_int_mul_self (η.sign s)).symm
  | @cons s q s₁ r qs _ hs₁ _ ih =>
    rw [decompositionWeight_cons_of_root_eq_add η hs₁,
      decompositionWeight_cons_of_root_eq_add 1 hs₁,
      signedStructureConstant_of_root_eq_add η hs₁, signedStructureConstant_one, ih,
      List.map_cons, List.prod_cons]
    calc
      (η.sign s : ℤ) * (η.sign q : ℤ) * (η.sign s₁ : ℤ) * t.structureConstant ht s q *
          ((η.sign s₁ : ℤ) * (η.sign r : ℤ) * (qs.map fun x ↦ (η.sign x : ℤ)).prod *
            decompositionWeight 1 s₁ qs) =
        ((η.sign s₁ : ℤ) * (η.sign s₁ : ℤ)) *
          ((η.sign s : ℤ) * (η.sign r : ℤ) *
            ((η.sign q : ℤ) * (qs.map fun x ↦ (η.sign x : ℤ)).prod) *
            (t.structureConstant ht s q * decompositionWeight 1 s₁ qs)) := by ring
      _ = _ := by rw [units_int_mul_self, one_mul]

/-- The integer $K_{r,s}^\Delta = \sum_{qs \in Q_{r,s}^\Delta} N_{s,q_1} \cdots
N_{s+q_1+\cdots+q_{m-1},q_m}$ associated with roots `r, s`, a simple-root subset `Δ`, and a
Chevalley sign choice `η`. -/
noncomputable def numberK (t : DynkinType) (ht : t.Valid) (η : ChevalleySignChoice t ht)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) : ℤ :=
  ∑ qs ∈ rootDecompositions t ht Δ r s, decompositionWeight η s qs

/-- Unfolding identity for `numberK`. -/
theorem numberK_def (t : DynkinType) (ht : t.Valid) (η : ChevalleySignChoice t ht)
    (Δ : Finset (Fin t.numRoots)) (r s : Fin t.numRoots) :
    numberK t ht η Δ r s = ∑ qs ∈ rootDecompositions t ht Δ r s, decompositionWeight η s qs := by
  rfl

/-- Diagonal normalization $K_{s,s}^\Delta = 1$. -/
@[simp, grind =]
theorem numberK_self (t : DynkinType) (ht : t.Valid) (η : ChevalleySignChoice t ht)
    (Δ : Finset (Fin t.numRoots)) (s : Fin t.numRoots) :
    numberK t ht η Δ s s = 1 := by simp [numberK_def]

/-- When $Q_{r,s}^\Delta = \emptyset$, $K_{r,s}^\Delta = 0$. -/
theorem numberK_eq_zero_of_empty {t : DynkinType} {ht : t.Valid} (η : ChevalleySignChoice t ht)
    {Δ : Finset (Fin t.numRoots)} {r s : Fin t.numRoots}
    (h : rootDecompositions t ht Δ r s = ∅) :
    numberK t ht η Δ r s = 0 := by simp [numberK_def, h]

/-- When $\mathrm{ht}(r) < \mathrm{ht}(s)$, $K_{r,s}^\Delta = 0$. -/
theorem numberK_eq_zero_of_height_lt {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (Δ : Finset (Fin t.numRoots)) {r s : Fin t.numRoots}
    (h : (scBase t ht).height r < (scBase t ht).height s) :
    numberK t ht η Δ r s = 0 :=
  numberK_eq_zero_of_empty η (rootDecompositions_eq_empty_of_height_lt Δ h)

/-- Sign-coboundary law for $K_{r,s}^\Delta$ when $\eta$ fixes every element of $\Delta$:
$K_{r,s}^{\Delta,\eta} = \eta(s)\eta(r) K_{r,s}^{\Delta,1}$. -/
theorem numberK_eq_sign_mul_numberK_one {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    (hΔ_sign : ∀ q ∈ Δ, η.sign q = 1) (r s : Fin t.numRoots) :
    numberK t ht η Δ r s = (η.sign s : ℤ) * (η.sign r : ℤ) * numberK t ht 1 Δ r s := by
  rw [numberK_def, numberK_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun qs hqs ↦ ?_
  have hdecomp : IsRootDecomposition t ht Δ s qs r := by
    rw [rootDecompositions_def] at hqs
    split_ifs at hqs with hle
    · exact (mem_rootDecompositionsOfLength_iff.mp hqs).1
    · exact (Finset.notMem_empty _ hqs).elim
  have hprod : (qs.map fun q ↦ (η.sign q : ℤ)).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hz
    simp [hΔ_sign q (hdecomp.subset q hq_mem)]
  rw [hdecomp.decompositionWeight_eq_mul_one η, hprod, mul_one, mul_assoc]

/-- First-step root-decomposition images for distinct `q ∈ Δ` are pairwise disjoint. -/
theorem pairwiseDisjoint_cons_rootAdd (t : DynkinType) (ht : t.Valid)
    (Δ : Finset (Fin t.numRoots)) (k : ℕ) (r s : Fin t.numRoots) :
    Set.PairwiseDisjoint (↑Δ : Set (Fin t.numRoots)) fun q ↦
      match rootAdd? t ht s q with
      | some s₁ => (rootDecompositionsOfLength t ht Δ k r s₁).map ⟨List.cons q, List.cons_injective⟩
      | none => ∅ := by
  intro q₁ _ q₂ _ hne_q
  rw [Function.onFun, Finset.disjoint_left]
  intro qs h₁ h₂
  cases hadd₁ : rootAdd? t ht s q₁ with
  | none => simp [hadd₁] at h₁
  | some s₁ =>
    cases hadd₂ : rootAdd? t ht s q₂ with
    | none => simp [hadd₂] at h₂
    | some s₂ =>
      rw [hadd₁, Finset.mem_map] at h₁; rw [hadd₂, Finset.mem_map] at h₂
      obtain ⟨_, _, hcons₁⟩ := h₁; obtain ⟨_, _, hcons₂⟩ := h₂
      exact hne_q (List.cons.inj (hcons₁.trans hcons₂.symm)).1

/-- First-step recurrence for `numberK`: for `r ≠ s` and `Δ ⊆ b.support`, $K_{r,s}^\Delta$ sums
$N_{s,q} K_{r,s+q}^\Delta$ over all $q \in \Delta$ such that $s + q \in \Phi$. -/
theorem numberK_eq_sum_first_step {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    (hΔ : Δ ⊆ (scBase t ht).support) {r s : Fin t.numRoots} (hne : r ≠ s) :
    numberK t ht η Δ r s =
      ∑ q ∈ Δ,
        match rootAdd? t ht s q with
        | some s₁ => signedStructureConstant η s q * numberK t ht η Δ r s₁
        | none => 0 := by
  rcases le_or_gt ((scBase t ht).height r) ((scBase t ht).height s) with hle | hgt
  · rw [numberK_eq_zero_of_empty η (rootDecompositions_eq_empty_of_height_le_of_ne Δ hle hne)]
    symm
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    cases hadd : rootAdd? t ht s q with
    | none => rfl
    | some s₁ =>
      dsimp only
      have hq_ht : (scBase t ht).height q = 1 :=
        (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hΔ hq)
      have hs₁_ht := height_add_of_root_eq_add (rootAdd?_eq_some_iff.mp hadd)
      rw [hq_ht] at hs₁_ht
      have hlt' : (scBase t ht).height r < (scBase t ht).height s₁ := by omega
      rw [numberK_eq_zero_of_height_lt η Δ hlt', mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ((scBase t ht).height r - (scBase t ht).height s).toNat = k + 1 :=
      ⟨((scBase t ht).height r - (scBase t ht).height s).toNat - 1, by omega⟩
    have hite : rootDecompositions t ht Δ r s = rootDecompositionsOfLength t ht Δ (k + 1) r s := by
      rw [rootDecompositions_def, hk, ite_eq_left_iff]
      exact fun hnot ↦ absurd (le_of_lt hgt) hnot
    rw [numberK_def, hite, rootDecompositionsOfLength_succ]
    refine (Finset.sum_biUnion (by convert pairwiseDisjoint_cons_rootAdd t ht Δ k r s)).trans ?_
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    cases hadd : rootAdd? t ht s q with
    | none => simp
    | some s₁ =>
      dsimp only
      have hq_ht : (scBase t ht).height q = 1 :=
        (RootPairing.Base.height_eq_one_iff (scBase t ht)).mpr (hΔ hq)
      have hs₁_ht := height_add_of_root_eq_add (rootAdd?_eq_some_iff.mp hadd)
      rw [hq_ht] at hs₁_ht
      have hite' : rootDecompositions t ht Δ r s₁ = rootDecompositionsOfLength t ht Δ k r s₁ := by
        have hk' : ((scBase t ht).height r - (scBase t ht).height s₁).toNat = k := by omega
        have hle' : (scBase t ht).height s₁ ≤ (scBase t ht).height r := by omega
        rw [rootDecompositions_def, hk', ite_eq_left_iff]
        exact fun hnot ↦ absurd hle' hnot
      rw [Finset.sum_map, numberK_def, hite', Finset.mul_sum]
      exact Finset.sum_congr rfl fun qs _ ↦
        decompositionWeight_cons_of_root_eq_add η (rootAdd?_eq_some_iff.mp hadd) qs

/-- Last-step recurrence for `numberK`: for `r ≠ s` and `Δ ⊆ b.support`, $K_{r,s}^\Delta$ sums
$K_{u,s}^\Delta N_{u,q}$ over all `q ∈ Δ` such that $u = r - q$ is a root. -/
theorem numberK_eq_sum_last_step {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {Δ : Finset (Fin t.numRoots)}
    (hΔ : Δ ⊆ (scBase t ht).support) {r s : Fin t.numRoots} (hne : r ≠ s) :
    numberK t ht η Δ r s =
      ∑ q ∈ Δ,
        match rootAdd? t ht r ((scDatum t ht).reflectionPerm q q) with
        | some u => numberK t ht η Δ u s * signedStructureConstant η u q
        | none => 0 := by
  have hsub_iff (u q : Fin t.numRoots) :
      rootAdd? t ht r ((scDatum t ht).reflectionPerm q q) = some u ↔
        (scDatum t ht).root r = (scDatum t ht).root u + (scDatum t ht).root q := by
    rw [rootAdd?_sub_eq_some_iff, add_comm]
  let S : Finset (Σ _ : Fin t.numRoots, List (Fin t.numRoots)) :=
    Δ.sigma fun q ↦
      match rootAdd? t ht r ((scDatum t ht).reflectionPerm q q) with
      | some u => rootDecompositions t ht Δ u s
      | none => ∅
  have hsum_rhs :
      (∑ q ∈ Δ,
        match rootAdd? t ht r ((scDatum t ht).reflectionPerm q q) with
        | some u => numberK t ht η Δ u s * signedStructureConstant η u q
        | none => 0) =
      ∑ p ∈ S, decompositionWeight η s (p.2 ++ [p.1]) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    cases hsub : rootAdd? t ht r ((scDatum t ht).reflectionPerm q q) with
    | none => simp
    | some u =>
      simp only [numberK_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun qs hqs ↦
        (((mem_rootDecompositions_iff hΔ).mp hqs).decompositionWeight_snoc η q).symm
  rw [numberK_def]
  refine (Finset.sum_bij (fun p _ ↦ p.2 ++ [p.1]) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm.trans hsum_rhs.symm
  · intro ⟨q, qs⟩ hp
    simp only [S, Finset.mem_sigma] at hp
    obtain ⟨hq, hp_mem⟩ := hp
    cases hsub : rootAdd? t ht r ((scDatum t ht).reflectionPerm q q) with
    | none => simp [hsub] at hp_mem
    | some u =>
      rw [hsub] at hp_mem
      exact (mem_rootDecompositions_iff hΔ).mpr
        (((mem_rootDecompositions_iff hΔ).mp hp_mem).snoc hq ((hsub_iff u q).mp hsub))
  · intro ⟨q₁, qs₁⟩ _ ⟨q₂, qs₂⟩ _ heq
    obtain ⟨hqs, hq⟩ := List.append_inj' heq rfl
    have hq' : q₁ = q₂ := List.singleton_inj.mp hq
    subst hqs; subst hq'; rfl
  · intro qs hqs
    have hdecomp := (mem_rootDecompositions_iff hΔ).mp hqs
    have hne_nil : qs ≠ [] := by rintro rfl; exact hne (isRootDecomposition_nil_iff.mp hdecomp)
    obtain ⟨qs', q, u, rfl, hq, hr, hdecomp'⟩ := hdecomp.exists_snoc_of_ne_nil hne_nil
    refine ⟨⟨q, qs'⟩, ?_, rfl⟩
    simp only [S, Finset.mem_sigma, (hsub_iff u q).mpr hr]
    exact ⟨hq, (mem_rootDecompositions_iff hΔ).mpr hdecomp'⟩

end Papers.arxiv_2312_03439
