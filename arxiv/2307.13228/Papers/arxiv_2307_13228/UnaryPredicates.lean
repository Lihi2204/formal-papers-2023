module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.DegreesAndBounds

import PaperLib.ModelTheory.Semantics.Locality

/-!
# Variations of Rigidity: Unary-Predicate Quantifier Elimination and Classifications

Quantifier elimination for `1`-definable subsets in unary-predicate languages, complete `1`-types
and finite-set definable closures in semantically rigid unary structures, and complete
classifications of `∀`-rigidity pairs and `deg4` tetrads in unary-predicate structures,
formalizing Proposition 2.7 and Corollary 2.8
of S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`, together with unary-predicate
type-isolation infrastructure.

## Main declarations

- Isolation of algebraic `1`-types: `sameTypeOver_of_aut`, `sameTypeOver_empty_of_aut`,
  `mem_definable₁_iff_of_sameTypeOver`, `sameTypeOver_iff_forall_definable₁`,
  `definable₁_sameTypeOver_of_mem_acl`, `finite_sameTypeOver_of_mem_acl`,
  `one_le_encard_sameTypeOver`, `eq_sameTypeOver_of_definable₁_subset`,
  `minimal_definable₁_sameTypeOver_of_mem_acl`, `eq_sameTypeOver_of_minimal_definable₁`,
  `mem_dcl_iff_sameTypeOver_eq_singleton`, `encard_sameTypeOver_eq_one_iff_mem_dcl`.
- Unary-predicate quantifier elimination and swap automorphisms: `unarySignedLiteral`,
  `unarySignedInter`, `IsUnaryAtomIntersection`, `UnaryAgree`, `unarySwapEquiv`,
  `sameTypeOver_empty_iff_unaryAgree`, `isSemanticallyRigidOver_iff_of_isUnaryPredicate`,
  `definable₁_empty_iff_exists_fin_unaryAtomIntersection`,
  `minimal_definable₁_iff_minimal_unaryAtomIntersection`.
- Definable closure and rigidity classifications:
  `mem_dcl_iff_mem_of_isSemanticallyRigid_of_isUnaryPredicate`,
  `degForallSynt_eq_top_of_isSemanticallyRigid_of_isUnaryPredicate`,
  `degForall_eq_card_sub_one_of_finite_of_not_isSemanticallyRigid`,
  `degForall_eq_top_of_infinite_of_not_isSemanticallyRigid`,
  `forall_sem_synt1`, `cor_sem_synt1`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Section 2
  (`main.tex:339-437`), Proposition 2.7, and Corollary 2.8.

## Formalization Notes

None for Proposition 2.7 and Corollary 2.8; the `n = 0` (`IsEmpty`) and `|M| = 1` boundary cases
are semantically and syntactically rigid and therefore fall into Case (1) (`(0, 0)` and
`(0, 0, 0, 0)`), while Case (2) occurs strictly for `|M| ≥ 2` (`1 ≤ n`).
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Isolation of Algebraic `1`-Types and Complete Types Over Parameter Sets -/

section AlgebraicTypes

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Every `L`-automorphism `f : M ≃[L] M` fixing `A` pointwise preserves complete `1`-types over
`A`. -/
theorem sameTypeOver_of_aut (f : M ≃[L] M) {A : Set M} (hf : ∀ x ∈ A, f x = x) (a : M) :
    L.SameTypeOver A a (f a) := by
  have hcomp : f.toElementaryEmbedding ∘
      Sum.elim (Subtype.val : ↥A → M) (fun _ : Unit ↦ a) =
      Sum.elim (Subtype.val : ↥A → M) (fun _ : Unit ↦ f a) := by
    ext (x | _) <;> [exact hf x.1 x.2; rfl]
  rw [sameTypeOver_iff, ← hcomp]
  exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding f.toElementaryEmbedding _).symm

/-- Every `L`-automorphism `f : M ≃[L] M` sends each `a : M` to a realization of `tp(a / ∅)`. -/
theorem sameTypeOver_empty_of_aut (f : M ≃[L] M) (a : M) : L.SameTypeOver (∅ : Set M) a (f a) :=
  sameTypeOver_of_aut f (by simp) a

/-- Elements with the same complete type over `A` belong to the exact same `A`-definable unary
subsets of `M`. -/
theorem mem_definable₁_iff_of_sameTypeOver {A D : Set M} (hD : A.Definable₁ L D) {a b : M}
    (hab : L.SameTypeOver A a b) : a ∈ D ↔ b ∈ D := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD; obtain ⟨φ, hφ⟩ := hD
  let ψ : L.Formula (↥A ⊕ Unit) := φ.relabel (Sum.map id (fun _ : Fin 1 ↦ ()))
  have hreal : ∀ x : M, ψ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ x)) ↔ x ∈ D :=
    fun x ↦ by
      have hx := congr_arg ((fun _ : Fin 1 ↦ x) ∈ ·) hφ
      simp only [Set.mem_ofPred_eq, Formula.realize_relabel, ψ] at hx ⊢
      exact (Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ by cases p <;> rfl))).trans
        hx.symm.to_iff
  exact (hreal a).symm.trans (((sameTypeOver_iff.mp hab) ψ).trans (hreal b))

private lemma exists_definable₁_sep_of_not_sameTypeOver {A : Set M} {a b : M}
    (h : ¬ L.SameTypeOver A a b) : ∃ E : Set M, A.Definable₁ L E ∧ a ∈ E ∧ b ∉ E := by
  rw [sameTypeOver_iff, elementarilyEquivalentOnTuples_iff] at h; push Not at h
  obtain ⟨ψ, hψ⟩ := h
  have mkSet : ∀ θ : L.Formula (↥A ⊕ Unit),
      θ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ a)) →
      ¬ θ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ b)) →
      ∃ E : Set M, A.Definable₁ L E ∧ a ∈ E ∧ b ∉ E := fun θ ha hb ↦ by
    let φ : L.Formula (↥A ⊕ Fin 1) := θ.relabel (Sum.map id (fun _ : Unit ↦ (0 : Fin 1)))
    let E : Set M := {x : M | φ.Realize (Sum.elim Subtype.val ![x])}
    have hE : A.Definable₁ L E := Set.definable_iff_exists_formula_sum.mpr ⟨φ, Set.ext fun v ↦ by
      have hv : ![v 0] = v := funext fun i ↦ by simp [Subsingleton.elim i 0]
      simp [E, hv]⟩
    have hval : ∀ x : M, x ∈ E ↔ θ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ x)) :=
      fun x ↦ by
        simp only [E, Set.mem_ofPred_eq, φ, Formula.realize_relabel]
        exact Eq.to_iff (congr_arg θ.Realize (funext fun p ↦ by cases p <;> rfl))
    exact ⟨E, hE, (hval a).mpr ha, mt (hval b).mp hb⟩
  rcases hψ with ⟨ha, hb⟩ | ⟨hna, hb⟩
  · exact mkSet ψ ha hb
  · exact mkSet ψ.not (by simpa using hna) (by simpa using hb)

/-- Two elements `a, b : M` have the same complete type over `A` if and only if they belong to the
exact same `A`-definable unary subsets of `M`. -/
theorem sameTypeOver_iff_forall_definable₁ {A : Set M} {a b : M} :
    L.SameTypeOver A a b ↔ ∀ D : Set M, A.Definable₁ L D → (a ∈ D ↔ b ∈ D) := by
  refine ⟨fun h D hD ↦ mem_definable₁_iff_of_sameTypeOver hD h, fun h ↦ ?_⟩
  by_contra hnot; obtain ⟨E, hE, ha, hb⟩ := exists_definable₁_sep_of_not_sameTypeOver hnot
  exact hb ((h E hE).mp ha)

private lemma exists_eq_sameTypeOver_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    ∃ D₀ : Set M, A.Definable₁ L D₀ ∧ D₀.Finite ∧ D₀ = {b : M | L.SameTypeOver A a b} := by
  obtain ⟨D_init, hD_init, hfin_init, ha_init⟩ := mem_acl_iff.mp ha
  let S : Set ℕ := {k : ℕ | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ a ∈ D ∧ D.ncard = k}
  have hS : S.Nonempty := ⟨D_init.ncard, D_init, hD_init, hfin_init, ha_init, rfl⟩
  obtain ⟨D₀, hD₀_def, hD₀_fin, ha₀, hcard₀⟩ := Nat.sInf_mem hS
  refine ⟨D₀, hD₀_def, hD₀_fin, Set.Subset.antisymm (fun b hb₀ ↦ ?_) (fun b hb ↦
    (mem_definable₁_iff_of_sameTypeOver hD₀_def hb).mp ha₀)⟩
  by_contra hnot; obtain ⟨E, hE_def, haE, hbE⟩ := exists_definable₁_sep_of_not_sameTypeOver hnot
  have hlt : (D₀ ∩ E).ncard < D₀.ncard := Set.ncard_lt_ncard
    (Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun heq ↦ hbE (heq ▸ hb₀).2⟩) hD₀_fin
  have hle : sInf S ≤ (D₀ ∩ E).ncard := Nat.sInf_le
    ⟨D₀ ∩ E, hD₀_def.inter hE_def, hD₀_fin.subset Set.inter_subset_left, ⟨ha₀, haE⟩, rfl⟩
  omega

/-- If `a ∈ L.acl M A`, then `{b : M | L.SameTypeOver A a b}` is `A`-definable in `M`. -/
theorem definable₁_sameTypeOver_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    A.Definable₁ L {b : M | L.SameTypeOver A a b} :=
  (exists_eq_sameTypeOver_of_mem_acl ha).choose_spec.2.2 ▸
    (exists_eq_sameTypeOver_of_mem_acl ha).choose_spec.1

/-- If `a ∈ L.acl M A`, then `{b : M | L.SameTypeOver A a b}` is finite. -/
theorem finite_sameTypeOver_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    {b : M | L.SameTypeOver A a b}.Finite :=
  Set.encard_lt_top_iff.mp (encard_sameTypeOver_lt_top_of_mem_acl ha)

/-- For every `a : M` and `A ⊆ M`, `{b : M | L.SameTypeOver A a b}` has `encard` at least `1`. -/
theorem one_le_encard_sameTypeOver (A : Set M) (a : M) :
    1 ≤ {b : M | L.SameTypeOver A a b}.encard :=
  Set.one_le_encard_iff_nonempty.mpr ⟨a, SameTypeOver.refl A a⟩

/-- Every nonempty `A`-definable subset `E ⊆ {b : M | L.SameTypeOver A a b}` equals the full
realization set `{b : M | L.SameTypeOver A a b}`. -/
theorem eq_sameTypeOver_of_definable₁_subset {A E : Set M} {a : M} (hE : A.Definable₁ L E)
    (hne : E.Nonempty) (hsub : E ⊆ {b : M | L.SameTypeOver A a b}) :
    E = {b : M | L.SameTypeOver A a b} := by
  obtain ⟨c, hcE⟩ := hne
  exact Set.Subset.antisymm hsub fun b hab ↦
    (mem_definable₁_iff_of_sameTypeOver hE ((hsub hcE).symm.trans hab)).mp hcE

/-- For every `a ∈ L.acl M A`, `{b : M | L.SameTypeOver A a b}` is minimal under `⊆` among
nonempty finite `A`-definable subsets of `M`. -/
theorem minimal_definable₁_sameTypeOver_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    Minimal (fun D : Set M ↦ A.Definable₁ L D ∧ D.Finite ∧ D.Nonempty)
      {b : M | L.SameTypeOver A a b} :=
  ⟨⟨definable₁_sameTypeOver_of_mem_acl ha, finite_sameTypeOver_of_mem_acl ha,
      ⟨a, SameTypeOver.refl A a⟩⟩,
    fun _ ⟨hE, _, hne⟩ hsub ↦ (eq_sameTypeOver_of_definable₁_subset hE hne hsub).symm.subset⟩

/-- Conversely, if `D` is a finite `A`-definable subset containing `a` with no proper nonempty
`A`-definable subset, then `a ∈ L.acl M A` and `{b : M | L.SameTypeOver A a b} = D`. -/
theorem eq_sameTypeOver_of_minimal_definable₁ {A D : Set M} {a : M} (hD : A.Definable₁ L D)
    (hfin : D.Finite) (haD : a ∈ D)
    (hmin : ∀ E : Set M, A.Definable₁ L E → E.Nonempty → E ⊆ D → E = D) :
    a ∈ L.acl M A ∧ {b : M | L.SameTypeOver A a b} = D := by
  have ha : a ∈ L.acl M A := mem_acl_iff.mpr ⟨D, hD, hfin, haD⟩
  exact ⟨ha, hmin {b : M | L.SameTypeOver A a b} (definable₁_sameTypeOver_of_mem_acl ha)
    ⟨a, SameTypeOver.refl A a⟩ fun _ hb ↦ (mem_definable₁_iff_of_sameTypeOver hD hb).mp haD⟩

/-- An element `a : M` belongs to `L.dcl M A` iff `a ∈ L.acl M A` and `a` is the unique realization
in `M` of `tp(a / A)`. -/
theorem mem_dcl_iff_sameTypeOver_eq_singleton {A : Set M} {a : M} :
    a ∈ L.dcl M A ↔ {b : M | L.SameTypeOver A a b} = {a} ∧ a ∈ L.acl M A :=
  ⟨fun ha ↦ ⟨Set.Subset.antisymm
      (fun _ hb ↦ (mem_definable₁_iff_of_sameTypeOver (mem_dcl_iff.mp ha) hb).mp rfl)
      (Set.singleton_subset_iff.mpr (SameTypeOver.refl A a)), dcl_subset_acl A ha⟩,
    fun ⟨heq, ha⟩ ↦ mem_dcl_iff.mpr (heq ▸ definable₁_sameTypeOver_of_mem_acl ha)⟩

/-- For `a ∈ L.acl M A`, `{b : M | L.SameTypeOver A a b}.encard = 1` if and only if
`a ∈ L.dcl M A`. -/
theorem encard_sameTypeOver_eq_one_iff_mem_dcl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    {b : M | L.SameTypeOver A a b}.encard = 1 ↔ a ∈ L.dcl M A := by
  rw [mem_dcl_iff_sameTypeOver_eq_singleton, and_iff_left ha, Set.encard_eq_one]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨a, h⟩⟩
  have ha_mem : a ∈ {b : M | L.SameTypeOver A a b} := SameTypeOver.refl A a
  rw [hx] at ha_mem; exact (Set.mem_singleton_iff.mp ha_mem) ▸ hx

end AlgebraicTypes

/-! ### 2. Unary-Predicate Quantifier Elimination and Swap Automorphisms -/

section UnaryQE

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

variable (M) in
/-- The signed unary literal `P^δ` on `M` associated with `R : L.Relations 1` and `b : Bool`
(`true` for `{x | R(x)}`, `false` for `{x | ¬ R(x)}`). -/
def unarySignedLiteral (R : L.Relations 1) (b : Bool) : Set M :=
  if b then {x : M | Structure.RelMap R ![x]} else {x : M | ¬ Structure.RelMap R ![x]}

theorem unarySignedLiteral_def (R : L.Relations 1) (b : Bool) :
    unarySignedLiteral M R b =
      if b then {x : M | Structure.RelMap R ![x]} else {x : M | ¬ Structure.RelMap R ![x]} := by
  rfl

@[simp, grind =] theorem mem_unarySignedLiteral_true (R : L.Relations 1) (x : M) :
    x ∈ unarySignedLiteral M R true ↔ Structure.RelMap R ![x] := Iff.rfl

@[simp, grind =] theorem mem_unarySignedLiteral_false (R : L.Relations 1) (x : M) :
    x ∈ unarySignedLiteral M R false ↔ ¬ Structure.RelMap R ![x] := Iff.rfl

/-- Every signed unary literal `unarySignedLiteral M R b` is `∅`-definable in `M`. -/
theorem definable₁_unarySignedLiteral (R : L.Relations 1) (b : Bool) :
    (∅ : Set M).Definable₁ L (unarySignedLiteral M R b) := by
  have hpos : (∅ : Set M).Definable₁ L {x : M | Structure.RelMap R ![x]} :=
    Set.empty_definable_iff.mpr ⟨BoundedFormula.rel R ![Term.var (Sum.inl 0)], Set.ext fun v ↦
      Eq.to_iff (congr_arg (Structure.RelMap R) (funext fun i ↦ by simp [Subsingleton.elim i 0]))⟩
  cases b <;> [exact hpos.compl; exact hpos]

variable (M) in
/-- Finite intersection `⋂ (R, b) ∈ S, P_R^b` of signed unary literals indexed by a finite list
`S : List (L.Relations 1 × Bool)`. -/
def unarySignedInter (S : List (L.Relations 1 × Bool)) : Set M :=
  ⋂ p ∈ S, unarySignedLiteral M p.1 p.2

theorem unarySignedInter_def (S : List (L.Relations 1 × Bool)) :
    unarySignedInter M S = ⋂ p ∈ S, unarySignedLiteral M p.1 p.2 := by rfl

@[simp, grind =] theorem unarySignedInter_nil :
    unarySignedInter (L := L) M [] = Set.univ := by simp [unarySignedInter]

@[simp, grind =] theorem unarySignedInter_cons (p : L.Relations 1 × Bool)
    (S : List (L.Relations 1 × Bool)) :
    unarySignedInter M (p :: S) = unarySignedLiteral M p.1 p.2 ∩ unarySignedInter M S := by
  ext x; simp [unarySignedInter]

/-- Every finite intersection `unarySignedInter M S` of signed unary literals is `∅`-definable. -/
theorem definable₁_unarySignedInter (S : List (L.Relations 1 × Bool)) :
    (∅ : Set M).Definable₁ L (unarySignedInter M S) := by
  induction S with
  | nil => rw [unarySignedInter_nil]; exact Set.definable_univ
  | cons p S ih =>
    rw [unarySignedInter_cons]; exact (definable₁_unarySignedLiteral p.1 p.2).inter ih

variable (L M) in
/-- A subset `D ⊆ M` is a finite signed unary intersection if `D = unarySignedInter M S` for some
finite list `S : List (L.Relations 1 × Bool)`. -/
def IsUnaryAtomIntersection (D : Set M) : Prop :=
  ∃ S : List (L.Relations 1 × Bool), D = unarySignedInter M S

theorem isUnaryAtomIntersection_def (D : Set M) :
    IsUnaryAtomIntersection L M D =
      ∃ S : List (L.Relations 1 × Bool), D = unarySignedInter M S := by rfl

@[grind =] theorem isUnaryAtomIntersection_iff {D : Set M} :
    IsUnaryAtomIntersection L M D ↔
      ∃ S : List (L.Relations 1 × Bool), D = unarySignedInter M S := Iff.rfl

/-- `Set.univ` is a signed unary intersection (the empty intersection). -/
theorem IsUnaryAtomIntersection.univ : IsUnaryAtomIntersection L M (Set.univ : Set M) :=
  ⟨[], unarySignedInter_nil.symm⟩

/-- Signed unary intersections are closed under binary intersection. -/
theorem IsUnaryAtomIntersection.inter {D₁ D₂ : Set M} (h₁ : IsUnaryAtomIntersection L M D₁)
    (h₂ : IsUnaryAtomIntersection L M D₂) : IsUnaryAtomIntersection L M (D₁ ∩ D₂) := by
  obtain ⟨S₁, rfl⟩ := h₁; obtain ⟨S₂, rfl⟩ := h₂
  refine ⟨S₁ ++ S₂, ?_⟩
  induction S₁ with
  | nil => simp
  | cons p S₁ ih => simp [ih, Set.inter_assoc]

/-- Every signed unary intersection is `∅`-definable in `M`. -/
theorem IsUnaryAtomIntersection.definable₁ {D : Set M} (hD : IsUnaryAtomIntersection L M D) :
    (∅ : Set M).Definable₁ L D := by
  obtain ⟨S, rfl⟩ := hD; exact definable₁_unarySignedInter S

variable (L M) in
/-- Two elements `a, b : M` agree on all unary predicates of `L` (`UnaryAgree L M a b`) if
`RelMap R ![a] ↔ RelMap R ![b]` for every `R : L.Relations 1`. -/
def UnaryAgree (a b : M) : Prop :=
  ∀ R : L.Relations 1, Structure.RelMap R ![a] ↔ Structure.RelMap R ![b]

theorem unaryAgree_def (a b : M) :
    UnaryAgree L M a b =
      ∀ R : L.Relations 1, Structure.RelMap R ![a] ↔ Structure.RelMap R ![b] := by rfl

@[grind =] theorem unaryAgree_iff {a b : M} :
    UnaryAgree L M a b ↔
      ∀ R : L.Relations 1, Structure.RelMap R ![a] ↔ Structure.RelMap R ![b] := Iff.rfl

@[refl] theorem UnaryAgree.refl (a : M) : UnaryAgree L M a a := fun _ ↦ Iff.rfl

@[symm] theorem UnaryAgree.symm {a b : M} (h : UnaryAgree L M a b) : UnaryAgree L M b a :=
  fun R ↦ (h R).symm

@[trans] theorem UnaryAgree.trans {a b c : M} (hab : UnaryAgree L M a b)
    (hbc : UnaryAgree L M b c) : UnaryAgree L M a c := fun R ↦ (hab R).trans (hbc R)

/-- Transposition automorphism of a unary-predicate structure swapping two elements `a, b : M`
that satisfy `UnaryAgree L M a b`. -/
noncomputable def unarySwapEquiv (hL : IsUnaryPredicate L) {a b : M} (h : UnaryAgree L M a b) :
    M ≃[L] M :=
  let _ := Classical.decEq M
  { toEquiv := _root_.Equiv.swap a b
    map_fun' := fun {n} f _ ↦ IsEmpty.elim ((isUnaryPredicate_iff.mp hL).1 n) f
    map_rel' := fun {n} R u ↦ by
      by_cases hn : n = 1
      · subst hn
        have hu : ∀ v : Fin 1 → M, v = ![v 0] := fun v ↦
          funext fun i ↦ by simp [Subsingleton.elim i 0]
        change Structure.RelMap R (_root_.Equiv.swap a b ∘ u) ↔ Structure.RelMap R u
        nth_rw 1 [hu (_root_.Equiv.swap a b ∘ u)]; nth_rw 2 [hu u]
        rw [Function.comp_apply]
        by_cases hux : u 0 = a
        · rw [hux, _root_.Equiv.swap_apply_left]; exact (h R).symm
        · by_cases huy : u 0 = b
          · rw [huy, _root_.Equiv.swap_apply_right]; exact h R
          · rw [_root_.Equiv.swap_apply_of_ne_of_ne hux huy]
      · exact IsEmpty.elim ((isUnaryPredicate_iff.mp hL).2 n hn) R }

theorem unarySwapEquiv_toEquiv [DecidableEq M] (hL : IsUnaryPredicate L) {a b : M}
    (h : UnaryAgree L M a b) : (unarySwapEquiv hL h).toEquiv = _root_.Equiv.swap a b :=
  congrArg (fun d ↦ @_root_.Equiv.swap M d a b) (Subsingleton.elim _ _)

@[simp, grind =] theorem unarySwapEquiv_apply_left (hL : IsUnaryPredicate L) {a b : M}
    (h : UnaryAgree L M a b) : unarySwapEquiv hL h a = b := by
  let _ := Classical.decEq M
  exact _root_.Equiv.swap_apply_left a b

@[simp, grind =] theorem unarySwapEquiv_apply_right (hL : IsUnaryPredicate L) {a b : M}
    (h : UnaryAgree L M a b) : unarySwapEquiv hL h b = a := by
  let _ := Classical.decEq M
  exact _root_.Equiv.swap_apply_right a b

theorem unarySwapEquiv_apply_of_ne_of_ne (hL : IsUnaryPredicate L) {a b : M}
    (h : UnaryAgree L M a b) {x : M} (hxa : x ≠ a) (hxb : x ≠ b) :
    unarySwapEquiv hL h x = x := by
  let _ := Classical.decEq M
  exact _root_.Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- Over a unary-predicate language, two elements have the same complete `1`-type over `∅` if and
only if they agree on all unary predicates of `L`. -/
theorem sameTypeOver_empty_iff_unaryAgree (hL : IsUnaryPredicate L) {a b : M} :
    L.SameTypeOver (∅ : Set M) a b ↔ UnaryAgree L M a b := by
  refine ⟨fun h R ↦ ?_, fun h ↦ ?_⟩
  · have hmem := mem_definable₁_iff_of_sameTypeOver (definable₁_unarySignedLiteral R true) h
    simpa [mem_unarySignedLiteral_true] using hmem
  · have hsw := sameTypeOver_empty_of_aut (unarySwapEquiv hL h) a
    simpa using hsw

/-- Over a unary-predicate language `L`, `M` is semantically `A`-rigid iff no two distinct elements
outside `A` agree on all unary predicates. -/
theorem isSemanticallyRigidOver_iff_of_isUnaryPredicate (hL : IsUnaryPredicate L) (A : Set M) :
    IsSemanticallyRigidOver L M A ↔
      ∀ a b : M, a ∉ A → b ∉ A → UnaryAgree L M a b → a = b := by
  rw [isSemanticallyRigidOver_iff]
  refine ⟨fun hrig a b haA hbA hab ↦ ?_, fun hall f hf x ↦ ?_⟩
  · have hfix := hrig (unarySwapEquiv hL hab) (fun c hc ↦
      unarySwapEquiv_apply_of_ne_of_ne hL hab (fun h ↦ haA (h ▸ hc)) (fun h ↦ hbA (h ▸ hc))) a
    simpa using hfix.symm
  · by_cases hxA : x ∈ A
    · exact hf x hxA
    · have hfxA : f x ∉ A := fun hmem ↦ hxA (f.injective (hf (f x) hmem) ▸ hmem)
      have hab : UnaryAgree L M x (f x) :=
        (sameTypeOver_empty_iff_unaryAgree hL).mp (sameTypeOver_empty_of_aut f x)
      exact (hall x (f x) hxA hfxA hab).symm

/-- Over a unary-predicate language `L`, `M` is semantically rigid iff `UnaryAgree L M` separates
distinct points. -/
theorem isSemanticallyRigid_iff_forall_unaryAgree (hL : IsUnaryPredicate L) :
    IsSemanticallyRigid L M ↔ ∀ a b : M, UnaryAgree L M a b → a = b := by
  simpa [isSemanticallyRigid_iff] using isSemanticallyRigidOver_iff_of_isUnaryPredicate hL ∅

private lemma realize_unary_formula_congr_of_agree (hL : IsUnaryPredicate L)
    (φ : L.Formula (Fin 1)) {x y : M}
    (hxy : ∀ R : L.Relations 1, ⟨1, R⟩ ∈ φ.relationsIn →
      (Structure.RelMap R ![x] ↔ Structure.RelMap R ![y])) :
    φ.Realize ![x] ↔ φ.Realize ![y] := by
  classical
  obtain ⟨hRel, hArity⟩ := isUnaryPredicate_iff.mp hL
  let L₀ := symbSublang (∅ : Set (Σ k, L.Functions k)) φ.relationsIn
  let _ : L₀.Structure M := (symbSublangIncl ∅ φ.relationsIn).reduct M
  let _ : (symbSublangIncl (∅ : Set (Σ k, L.Functions k)) φ.relationsIn).IsExpansionOn M :=
    (symbSublangIncl ∅ φ.relationsIn).isExpansionOn_reduct M
  have hF : φ.functionsIn ⊆ (∅ : Set (Σ k, L.Functions k)) := fun ⟨k, f⟩ _ ↦ (hRel k).false f
  let φ₀ : L₀.Formula (Fin 1) := φ.restrictSymbols hF Subset.rfl
  have hred : ∀ z : M, φ₀.Realize ![z] ↔ φ.Realize ![z] := fun z ↦
    BoundedFormula.realize_restrictSymbols_reduct φ hF Subset.rfl ![z] default
  let sw : M ≃[L₀] M :=
    { toEquiv := _root_.Equiv.swap x y
      map_fun' := fun {_} f _ ↦ False.elim f.2
      map_rel' := fun {k} r u ↦ by
        by_cases hk : k = 1
        · subst hk
          have hu : ∀ v : Fin 1 → M, v = ![v 0] := fun v ↦
            funext fun i ↦ by simp [Subsingleton.elim i 0]
          rw [_root_.Equiv.toFun_as_coe]
          nth_rw 1 [hu (_root_.Equiv.swap x y ∘ u)]; nth_rw 2 [hu u]
          rw [← (symbSublangIncl (∅ : Set (Σ k, L.Functions k)) φ.relationsIn).map_onRelation,
            ← (symbSublangIncl (∅ : Set (Σ k, L.Functions k)) φ.relationsIn).map_onRelation,
            symbSublangIncl_onRelation, Function.comp_apply]
          by_cases hux : u 0 = x
          · rw [hux, _root_.Equiv.swap_apply_left]; exact (hxy r.1 r.2).symm
          · by_cases huy : u 0 = y
            · rw [huy, _root_.Equiv.swap_apply_right]; exact hxy r.1 r.2
            · rw [_root_.Equiv.swap_apply_of_ne_of_ne hux huy]
        · exact False.elim ((hArity k hk).false r.1) }
  have hmap : φ₀.Realize (sw ∘ ![x]) ↔ φ₀.Realize ![x] :=
    sw.toElementaryEmbedding.map_formula φ₀ ![x]
  have hcomp : sw ∘ ![x] = ![y] := funext fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact _root_.Equiv.swap_apply_left x y
  rw [hcomp] at hmap
  exact (hred x).symm.trans (hmap.symm.trans (hred y))

/-- Quantifier elimination for unary-predicate languages: in any structure `M` over a language `L`
satisfying `IsUnaryPredicate L`, a subset `D ⊆ M` is `∅`-definable if and only if `D` is a finite
union of signed unary intersections. -/
theorem definable₁_empty_iff_exists_fin_unaryAtomIntersection (hL : IsUnaryPredicate L)
    {D : Set M} :
    (∅ : Set M).Definable₁ L D ↔
      ∃ (m : ℕ) (A : Fin m → Set M),
        (∀ i, IsUnaryAtomIntersection L M (A i)) ∧ D = ⋃ i, A i := by
  classical
  constructor
  · intro hD
    rw [Set.Definable₁, Set.empty_definable_iff] at hD; obtain ⟨φ, hφ⟩ := hD
    have hmemD : ∀ z : M, z ∈ D ↔ φ.Realize ![z] := fun z ↦ by
      simpa [Set.mem_ofPred_eq] using (congr_arg (![z] ∈ ·) hφ).to_iff
    have hRfin : {R : L.Relations 1 | ⟨1, R⟩ ∈ φ.relationsIn}.Finite :=
      φ.finite_relationsIn.preimage fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    let F : Finset (L.Relations 1) := hRfin.toFinset
    let atomList : (↥F → Bool) → List (L.Relations 1 × Bool) :=
      fun g ↦ F.attach.toList.map fun R ↦ (R.1, g R)
    let atomSet : (↥F → Bool) → Set M := fun g ↦ unarySignedInter M (atomList g)
    have hself : ∀ x : M, x ∈ atomSet (fun R ↦ decide (Structure.RelMap R.1 ![x])) :=
      fun x ↦ by
        simp only [atomSet, atomList, unarySignedInter, Set.mem_iInter, List.mem_map,
          Finset.mem_toList, Finset.mem_attach, true_and]
        rintro _ ⟨R, rfl⟩; by_cases hRx : Structure.RelMap R.1 ![x] <;> simp [hRx]
    have hconst : ∀ g : ↥F → Bool, ∀ x ∈ atomSet g, ∀ y ∈ atomSet g, x ∈ D ↔ y ∈ D :=
      fun g x hx y hy ↦ by
        rw [hmemD x, hmemD y]; refine realize_unary_formula_congr_of_agree hL φ fun R hR ↦ ?_
        let R' : ↥F := ⟨R, hRfin.mem_toFinset.mpr hR⟩
        have hm : (R'.1, g R') ∈ atomList g :=
          List.mem_map.mpr ⟨R', Finset.mem_toList.mpr (Finset.mem_attach F R'), rfl⟩
        have hxi := Set.mem_iInter₂.mp hx _ hm
        have hyi := Set.mem_iInter₂.mp hy _ hm
        cases hgi : g R' <;> simp [hgi] at hxi hyi <;> simp [R', hxi, hyi]
    let Good : Finset (↥F → Bool) := Finset.univ.filter fun g ↦ (atomSet g ∩ D).Nonempty
    let eG : Fin Good.card ≃ ↥Good := Good.equivFin.symm
    refine ⟨Good.card, fun i ↦ atomSet (eG i).1, fun i ↦ ⟨atomList (eG i).1, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_iUnion]
    refine ⟨fun hxD ↦ ?_, fun ⟨i, hxi⟩ ↦ ?_⟩
    · let g₀ : ↥F → Bool := fun R ↦ decide (Structure.RelMap R.1 ![x])
      refine ⟨eG.symm ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hself x, hxD⟩⟩, ?_⟩
      rw [eG.apply_symm_apply]; exact hself x
    · obtain ⟨y, hyA, hyD⟩ := (Finset.mem_filter.mp (eG i).2).2
      exact (hconst (eG i).1 x hxi y hyA).mpr hyD
  · rintro ⟨m, A, hA, rfl⟩; rw [Set.Definable₁]
    convert Set.definable_iUnion_of_finite (fun i ↦ (hA i).definable₁) using 1; ext v; simp

/-- Over a unary-predicate language `L`, a subset `D ⊆ M` is minimal among nonempty finite
`∅`-definable subsets if and only if `D` is minimal among nonempty finite signed unary
intersections. -/
theorem minimal_definable₁_iff_minimal_unaryAtomIntersection (hL : IsUnaryPredicate L)
    {D : Set M} :
    Minimal (fun E : Set M ↦ (∅ : Set M).Definable₁ L E ∧ E.Finite ∧ E.Nonempty) D ↔
      Minimal (fun E : Set M ↦ IsUnaryAtomIntersection L M E ∧ E.Finite ∧ E.Nonempty) D := by
  constructor
  · rintro ⟨⟨hD_def, hD_fin, x₀, hx₀⟩, hmin⟩
    obtain ⟨m, A, hA, hD_eq⟩ :=
      (definable₁_empty_iff_exists_fin_unaryAtomIntersection hL).mp hD_def
    obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hD_eq ▸ hx₀)
    have hsub₀ : A i₀ ⊆ D := hD_eq.symm ▸ Set.subset_iUnion A i₀
    have hAi₀_eq : D = A i₀ := Set.Subset.antisymm
      (hmin ⟨(hA i₀).definable₁, hD_fin.subset hsub₀, ⟨x₀, hxi₀⟩⟩ hsub₀) hsub₀
    exact ⟨⟨hAi₀_eq ▸ hA i₀, hD_fin, ⟨x₀, hx₀⟩⟩,
      fun E ⟨hE_at, hE_fin, hE_ne⟩ hED ↦ hmin ⟨hE_at.definable₁, hE_fin, hE_ne⟩ hED⟩
  · rintro ⟨⟨hD_at, hD_fin, hD_ne⟩, hmin⟩
    refine ⟨⟨hD_at.definable₁, hD_fin, hD_ne⟩, fun E ⟨hE_def, hE_fin, x₀, hx₀⟩ hED ↦ ?_⟩
    obtain ⟨m, A, hA, hE_eq⟩ :=
      (definable₁_empty_iff_exists_fin_unaryAtomIntersection hL).mp hE_def
    obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hE_eq ▸ hx₀)
    have hAi₀_E : A i₀ ⊆ E := hE_eq.symm ▸ Set.subset_iUnion A i₀
    exact (hmin ⟨hA i₀, hE_fin.subset hAi₀_E, ⟨x₀, hxi₀⟩⟩ (hAi₀_E.trans hED)).trans hAi₀_E

end UnaryQE

/-! ### 3. Definable Closure and Rigidity Classifications in Unary-Predicate Structures -/

section Classifications

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- In a semantically rigid unary-predicate structure `M`, no finite parameter set `A` can add any
element outside `L.dcl M ∅` to `L.dcl M A`. -/
theorem mem_dcl_iff_mem_of_isSemanticallyRigid_of_isUnaryPredicate (hL : IsUnaryPredicate L)
    (hrig : IsSemanticallyRigid L M) {x : M} (hx0 : x ∉ L.dcl M ∅) {A : Set M} (hA : A.Finite) :
    x ∈ L.dcl M A ↔ x ∈ A := by
  classical
  refine ⟨fun hxA ↦ ?_, fun hxA ↦ (L.dcl M).le_closure A hxA⟩
  by_contra hx_nmem
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum] at hxA
  obtain ⟨φ, hφ⟩ := hxA
  have hmemx : ∀ z : M, z = x ↔ φ.Realize (Sum.elim Subtype.val ![z]) := fun z ↦ by
    simpa [Set.mem_ofPred_eq] using (congr_arg (![z] ∈ ·) hφ).to_iff
  have hRfin : {R : L.Relations 1 | ⟨1, R⟩ ∈ φ.relationsIn}.Finite :=
    φ.finite_relationsIn.preimage fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let F : Finset (L.Relations 1) := hRfin.toFinset
  let S : List (L.Relations 1 × Bool) :=
    F.attach.toList.map fun R ↦ (R.1, decide (Structure.RelMap R.1 ![x]))
  let D : Set M := unarySignedInter M S
  have hxD : x ∈ D := by
    simp only [D, unarySignedInter, Set.mem_iInter, List.mem_map, Finset.mem_toList,
      Finset.mem_attach, true_and, S]
    rintro _ ⟨R, rfl⟩; by_cases hRx : Structure.RelMap R.1 ![x] <;> simp [hRx]
  have hagree : ∀ z ∈ D, ∀ R : L.Relations 1, ⟨1, R⟩ ∈ φ.relationsIn →
      (Structure.RelMap R ![z] ↔ Structure.RelMap R ![x]) := fun z hz R hR ↦ by
    let R' : ↥F := ⟨R, hRfin.mem_toFinset.mpr hR⟩
    have hm : (R'.1, decide (Structure.RelMap R'.1 ![x])) ∈ S :=
      List.mem_map.mpr ⟨R', Finset.mem_toList.mpr (Finset.mem_attach F R'), rfl⟩
    have hzi := Set.mem_iInter₂.mp hz _ hm
    by_cases hRx : Structure.RelMap R'.1 ![x] <;> simp [hRx] at hzi <;> simp [R', hRx, hzi]
  have hD_inf : D.Infinite := by
    intro hD_fin
    have hx_acl : x ∈ L.acl M ∅ := mem_acl_iff.mpr ⟨D, definable₁_unarySignedInter S, hD_fin, hxD⟩
    have htp : {b : M | L.SameTypeOver ∅ x b} = {x} := by
      ext b; refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · have hxb := (sameTypeOver_empty_iff_unaryAgree hL).mp hb
        exact ((isSemanticallyRigid_iff_forall_unaryAgree hL).mp hrig x b hxb).symm
      · rw [Set.mem_singleton_iff.mp hb]; exact SameTypeOver.refl ∅ x
    exact hx0 (mem_dcl_iff.mpr (htp ▸ definable₁_sameTypeOver_of_mem_acl hx_acl))
  obtain ⟨y, hyD, hy_nmem⟩ := (hD_inf.sdiff (hA.insert x)).nonempty
  have hyx : y ≠ x := fun h ↦ hy_nmem (h ▸ Set.mem_insert x A)
  have hyA : y ∉ A := fun h ↦ hy_nmem (Set.mem_insert_of_mem x h)
  obtain ⟨hRel, hArity⟩ := isUnaryPredicate_iff.mp hL
  let L₀ := symbSublang (∅ : Set (Σ k, L.Functions k)) φ.relationsIn
  let _ : L₀.Structure M := (symbSublangIncl ∅ φ.relationsIn).reduct M
  let _ : (symbSublangIncl (∅ : Set (Σ k, L.Functions k)) φ.relationsIn).IsExpansionOn M :=
    (symbSublangIncl ∅ φ.relationsIn).isExpansionOn_reduct M
  have hF : φ.functionsIn ⊆ (∅ : Set (Σ k, L.Functions k)) := fun ⟨k, f⟩ _ ↦ (hRel k).false f
  let φ₀ : L₀.Formula (↥A ⊕ Fin 1) := φ.restrictSymbols hF Subset.rfl
  have hred : ∀ z : M,
      φ₀.Realize (Sum.elim Subtype.val ![z]) ↔ φ.Realize (Sum.elim Subtype.val ![z]) :=
    fun z ↦ BoundedFormula.realize_restrictSymbols_reduct φ hF Subset.rfl
      (Sum.elim Subtype.val ![z]) default
  let sw : M ≃[L₀] M :=
    { toEquiv := _root_.Equiv.swap x y
      map_fun' := fun {_} f _ ↦ False.elim f.2
      map_rel' := fun {k} r u ↦ by
        by_cases hk : k = 1
        · subst hk
          have hu : ∀ v : Fin 1 → M, v = ![v 0] := fun v ↦
            funext fun i ↦ by simp [Subsingleton.elim i 0]
          rw [_root_.Equiv.toFun_as_coe]
          nth_rw 1 [hu (_root_.Equiv.swap x y ∘ u)]; nth_rw 2 [hu u]
          rw [← (symbSublangIncl (∅ : Set (Σ k, L.Functions k)) φ.relationsIn).map_onRelation,
            ← (symbSublangIncl (∅ : Set (Σ k, L.Functions k)) φ.relationsIn).map_onRelation,
            symbSublangIncl_onRelation, Function.comp_apply]
          by_cases hux : u 0 = x
          · rw [hux, _root_.Equiv.swap_apply_left]; exact hagree y hyD r.1 r.2
          · by_cases huy : u 0 = y
            · rw [huy, _root_.Equiv.swap_apply_right]; exact (hagree y hyD r.1 r.2).symm
            · rw [_root_.Equiv.swap_apply_of_ne_of_ne hux huy]
        · exact False.elim ((hArity k hk).false r.1) }
  have hmap : φ₀.Realize (sw ∘ Sum.elim (Subtype.val : ↥A → M) ![x]) ↔
      φ₀.Realize (Sum.elim (Subtype.val : ↥A → M) ![x]) :=
    sw.toElementaryEmbedding.map_formula φ₀ (Sum.elim Subtype.val ![x])
  have hcomp : sw ∘ Sum.elim (Subtype.val : ↥A → M) ![x] = Sum.elim Subtype.val ![y] := by
    ext (a | i)
    · exact _root_.Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx_nmem (h ▸ a.2))
        (fun h ↦ hyA (h ▸ a.2))
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      exact _root_.Equiv.swap_apply_left x y
  rw [hcomp] at hmap
  exact hyx ((hmemx y).mpr ((hred y).mp (hmap.mpr ((hred x).mpr ((hmemx x).mp rfl)))))

/-- An infinite, semantically rigid, non-syntactically-rigid unary-predicate structure has
`degForallSynt L M = ⊤`. -/
theorem degForallSynt_eq_top_of_isSemanticallyRigid_of_isUnaryPredicate [Infinite M]
    (hL : IsUnaryPredicate L) (hrig : IsSemanticallyRigid L M)
    (hnsynt : ¬ IsSyntacticallyRigid L M) : degForallSynt L M = ⊤ := by
  rw [isSyntacticallyRigid_iff_dcl_empty] at hnsynt
  have hx : ∃ x : M, x ∉ L.dcl M ∅ := by
    by_contra! hall; exact hnsynt (Set.eq_univ_of_forall hall)
  obtain ⟨x, hx0⟩ := hx
  rw [degForallSynt_eq, rigidityDeg_eq_top_iff]; intro n
  have hinf : ({x} : Set M)ᶜ.Infinite := (Set.finite_singleton x).infinite_compl
  have hle : (n : ℕ∞) ≤ ({x} : Set M)ᶜ.encard := by rw [hinf.encard_eq]; exact le_top
  obtain ⟨A, hAsub, hAcard⟩ := Set.exists_subset_encard_eq hle
  have hAfin : A.Finite := Set.finite_of_encard_eq_coe hAcard
  have hxA : x ∉ A := fun h ↦ hAsub h rfl
  intro hn; have hsyntA := (isRigidOver_synt A).mp ((isNRigid_forallQ .synt n).mp hn A hAcard)
  rw [isSyntacticallyRigidOver_iff] at hsyntA
  have hmem : x ∈ L.dcl M A := hsyntA.symm ▸ Set.mem_univ x
  exact hxA ((mem_dcl_iff_mem_of_isSemanticallyRigid_of_isUnaryPredicate hL hrig hx0 hAfin).mp hmem)

private lemma enatCard_eq_natCard [Finite M] : ENat.card M = (Nat.card M : ℕ∞) := by
  let _ : Fintype M := Fintype.ofFinite M
  rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]

/-- A finite non-semantically-rigid unary-predicate structure has `2 ≤ Nat.card M` and
`degForallSem L M = degForallSynt L M = Nat.card M - 1`. -/
theorem degForall_eq_card_sub_one_of_finite_of_not_isSemanticallyRigid [Finite M]
    (hL : IsUnaryPredicate L) (hnsem : ¬ IsSemanticallyRigid L M) :
    1 ≤ Nat.card M - 1 ∧ degForallSem L M = ((Nat.card M - 1 : ℕ) : ℕ∞) ∧
      degForallSynt L M = ((Nat.card M - 1 : ℕ) : ℕ∞) := by
  have hex : ∃ a b : M, a ≠ b ∧ UnaryAgree L M a b := by
    by_contra! hall
    exact hnsem ((isSemanticallyRigid_iff_forall_unaryAgree hL).mpr fun a b hag ↦
      by_contra fun hne ↦ hall a b hne hag)
  obtain ⟨a, b, hab, hagree⟩ := hex
  have : Nonempty M := ⟨a⟩
  have h2le : 2 ≤ Nat.card M := Nat.cast_le.mp <| by
    have hle := Set.encard_le_encard (Set.subset_univ ({a, b} : Set M))
    rwa [Set.encard_pair hab, Set.encard_univ, enatCard_eq_natCard] at hle
  set n : ℕ := Nat.card M - 1
  have hn1 : 1 ≤ n := by omega
  have hsem_le : degForallSem L M ≤ n := by
    rw [degForallSem_eq]; exact rigidityDeg_le_card_sub_one .forallQ .sem
  have hsem_eq : degForallSem L M = n := by
    by_contra hne
    have hlt : degForallSem L M < n := lt_of_le_of_ne hsem_le hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_top_iff_ne_top.mpr hlt.ne_top).ne
    have hm_lt : m < n := Nat.cast_lt.mp (hm ▸ hlt)
    have hrig_m : IsNRigid L M .forallQ .sem m :=
      isNRigid_of_rigidityDeg_eq_nat (degForallSem_eq.symm.trans hm.symm)
    have hrig_pred : IsNRigid L M .forallQ .sem (n - 1) := hrig_m.mono_forallQ (by omega)
    let A : Set M := ({a, b} : Set M)ᶜ
    have hsum : A.encard + ({a, b} : Set M).encard = (Nat.card M : ℕ∞) := by
      have h := Set.encard_add_encard_compl ({a, b} : Set M)
      rw [enatCard_eq_natCard, add_comm] at h; exact h
    have hpair : ({a, b} : Set M).encard = 2 := Set.encard_pair hab
    have hcard_eq : ((n - 1 : ℕ) : ℕ∞) + 2 = (Nat.card M : ℕ∞) := by norm_cast; omega
    have hAcard : A.encard = ((n - 1 : ℕ) : ℕ∞) :=
      WithTop.add_right_cancel (ENat.natCast_ne_top 2) ((hpair ▸ hsum).trans hcard_eq.symm)
    have hsemA : IsSemanticallyRigidOver L M A :=
      (isRigidOver_sem A).mp ((isNRigid_forallQ .sem (n - 1)).mp hrig_pred A hAcard)
    have haA : a ∉ A := fun h ↦ h (Set.mem_insert a {b})
    have hbA : b ∉ A := fun h ↦ h (Set.mem_insert_of_mem a rfl)
    exact hab ((isSemanticallyRigidOver_iff_of_isUnaryPredicate hL A).mp hsemA a b haA hbA hagree)
  have hsynt_eq : degForallSynt L M = n := by
    rw [degForallSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degForallSem_eq]; exact hsem_eq
  exact ⟨hn1, hsem_eq, hsynt_eq⟩

/-- An infinite non-semantically-rigid unary-predicate structure has
`degForallSem L M = ⊤` and `degForallSynt L M = ⊤`. -/
theorem degForall_eq_top_of_infinite_of_not_isSemanticallyRigid [Infinite M]
    (hL : IsUnaryPredicate L) (hnsem : ¬ IsSemanticallyRigid L M) :
    degForallSem L M = ⊤ ∧ degForallSynt L M = ⊤ := by
  have hex : ∃ a b : M, a ≠ b ∧ UnaryAgree L M a b := by
    by_contra! hall
    exact hnsem ((isSemanticallyRigid_iff_forall_unaryAgree hL).mpr fun a b hag ↦
      by_contra fun hne ↦ hall a b hne hag)
  obtain ⟨a, b, hab, hagree⟩ := hex
  have hsem_top : degForallSem L M = ⊤ := by
    rw [degForallSem_eq, rigidityDeg_eq_top_iff]; intro n
    have hinf : ({a, b} : Set M)ᶜ.Infinite := (Set.toFinite {a, b}).infinite_compl
    have hle : (n : ℕ∞) ≤ ({a, b} : Set M)ᶜ.encard := by rw [hinf.encard_eq]; exact le_top
    obtain ⟨A, hAsub, hAcard⟩ := Set.exists_subset_encard_eq hle
    intro hn
    have hsemA : IsSemanticallyRigidOver L M A :=
      (isRigidOver_sem A).mp ((isNRigid_forallQ .sem n).mp hn A hAcard)
    have haA : a ∉ A := fun h ↦ hAsub h (Set.mem_insert a {b})
    have hbA : b ∉ A := fun h ↦ hAsub h (Set.mem_insert_of_mem a rfl)
    exact hab ((isSemanticallyRigidOver_iff_of_isUnaryPredicate hL A).mp hsemA a b haA hbA hagree)
  exact ⟨hsem_top, top_unique (hsem_top ▸ degForallSem_le_degForallSynt)⟩

/-- Classification of `(degForallSem L M, degForallSynt L M)` for any structure `M` over a
language `L` of unary predicates. -/
theorem forall_sem_synt1 (hL : IsUnaryPredicate L) :
    (degForallSem L M = 0 ∧ degForallSynt L M = 0 ∧
      IsSemanticallyRigid L M ∧ IsSyntacticallyRigid L M) ∨
    (∃ n : ℕ, Finite M ∧ Nat.card M = n + 1 ∧ ¬ IsSemanticallyRigid L M ∧
      ¬ IsSyntacticallyRigid L M ∧ degForallSem L M = n ∧ degForallSynt L M = n) ∨
    (Infinite M ∧ IsSemanticallyRigid L M ∧ ¬ IsSyntacticallyRigid L M ∧
      degForallSem L M = 0 ∧ degForallSynt L M = ⊤) ∨
    (Infinite M ∧ ¬ IsSemanticallyRigid L M ∧ ¬ IsSyntacticallyRigid L M ∧
      degForallSem L M = ⊤ ∧ degForallSynt L M = ⊤) := by
  by_cases hsynt : IsSyntacticallyRigid L M
  · have hsem : IsSemanticallyRigid L M := hsynt.isSemanticallyRigid
    exact Or.inl ⟨degForallSem_eq_zero_iff.mpr hsem, degForallSynt_eq_zero_iff.mpr hsynt,
      hsem, hsynt⟩
  · rcases finite_or_infinite M with hfin | hinf
    · have hnsem : ¬ IsSemanticallyRigid L M := fun hsem ↦
        hsynt (isSyntacticallyRigid_iff.mpr
          ((isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite ∅).mp
            (isSemanticallyRigid_iff.mp hsem)))
      obtain ⟨hn1, hsem_eq, hsynt_eq⟩ :=
        degForall_eq_card_sub_one_of_finite_of_not_isSemanticallyRigid hL hnsem
      exact Or.inr (Or.inl ⟨Nat.card M - 1, hfin, by omega, hnsem, hsynt, hsem_eq, hsynt_eq⟩)
    · by_cases hsem : IsSemanticallyRigid L M
      · exact Or.inr (Or.inr (Or.inl ⟨hinf, hsem, hsynt, degForallSem_eq_zero_iff.mpr hsem,
          degForallSynt_eq_top_of_isSemanticallyRigid_of_isUnaryPredicate hL hsem hsynt⟩))
      · obtain ⟨hsem_top, hsynt_top⟩ :=
          degForall_eq_top_of_infinite_of_not_isSemanticallyRigid hL hsem
        exact Or.inr (Or.inr (Or.inr ⟨hinf, hsem, hsynt, hsem_top, hsynt_top⟩))

/-- Classification of the tetrad `deg4 L M` for any structure `M` over a language `L` of unary
predicates. -/
theorem cor_sem_synt1 (hL : IsUnaryPredicate L) :
    (deg4 L M = (0, 0, 0, 0) ∧ IsSemanticallyRigid L M ∧ IsSyntacticallyRigid L M) ∨
    (∃ m n : ℕ, Finite M ∧ Nat.card M = n + 1 ∧ 1 ≤ m ∧ m ≤ n ∧ ¬ IsSemanticallyRigid L M ∧
      ¬ IsSyntacticallyRigid L M ∧ deg4 L M = ((m : ℕ∞), (m : ℕ∞), (n : ℕ∞), (n : ℕ∞)) ∧
      ∃ A : Set M, A.encard = m ∧ L.dcl M A = Set.univ) ∨
    (∃ ν : ℕ∞, Infinite M ∧ IsSemanticallyRigid L M ∧ ¬ IsSyntacticallyRigid L M ∧
      1 ≤ ν ∧ deg4 L M = (0, ν, 0, ⊤)) ∨
    (∃ μ ν : ℕ∞, Infinite M ∧ ¬ IsSemanticallyRigid L M ∧ ¬ IsSyntacticallyRigid L M ∧
      1 ≤ μ ∧ μ ≤ ν ∧ deg4 L M = (μ, ν, ⊤, ⊤)) := by
  rcases forall_sem_synt1 (L := L) (M := M) hL with
    ⟨hfs, hfsy, hsem, hsynt⟩ | ⟨n, hfin, hcard, hnsem, hnsynt, hfs, hfsy⟩ |
    ⟨hinf, hsem, hnsynt, hfs, hfsy⟩ | ⟨hinf, hnsem, hnsynt, hfs, hfsy⟩
  · refine Or.inl ⟨?_, hsem, hsynt⟩
    rw [deg4_def, degExistsSem_eq_zero_iff.mpr hsem, degExistsSynt_eq_zero_iff.mpr hsynt, hfs, hfsy]
  · have hlt_top : degExistsSem L M < ⊤ :=
      (degExistsSem_le_degForallSem.trans_eq hfs).trans_lt (ENat.natCast_lt_top n)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
    have hm_eq : degExistsSem L M = m := hm.symm
    have hmsy_eq : degExistsSynt L M = m := by
      rw [degExistsSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq]; exact hm_eq
    have hm_pos : 1 ≤ m := by
      by_contra! hlt
      have hm0 : m = 0 := by omega
      exact hnsem (degExistsSem_eq_zero_iff.mp (hm_eq.trans (congr_arg Nat.cast hm0)))
    have hm_le : m ≤ n := Nat.cast_le.mp (hm_eq ▸ hfs ▸ degExistsSem_le_degForallSem)
    obtain ⟨A, hAcard, hArig⟩ := (isNRigid_existsQ .synt m).mp
      (isNRigid_of_rigidityDeg_eq_nat (degExistsSynt_eq.symm.trans hmsy_eq))
    refine Or.inr (Or.inl ⟨m, n, hfin, hcard, hm_pos, hm_le, hnsem, hnsynt, ?_,
      A, hAcard, (isSyntacticallyRigidOver_iff.mp ((isRigidOver_synt A).mp hArig))⟩)
    rw [deg4_def, hm_eq, hmsy_eq, hfs, hfsy]
  · have hne0 : degExistsSynt L M ≠ 0 := fun h ↦ hnsynt (degExistsSynt_eq_zero_iff.mp h)
    refine Or.inr (Or.inr (Or.inl ⟨degExistsSynt L M, hinf, hsem, hnsynt,
      Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0), ?_⟩))
    rw [deg4_def, degExistsSem_eq_zero_iff.mpr hsem, hfs, hfsy]
  · have hne0 : degExistsSem L M ≠ 0 := fun h ↦ hnsem (degExistsSem_eq_zero_iff.mp h)
    refine Or.inr (Or.inr (Or.inr ⟨degExistsSem L M, degExistsSynt L M, hinf, hnsem, hnsynt,
      Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0), degExistsSem_le_degExistsSynt, ?_⟩))
    rw [deg4_def, hfs, hfsy]

end Classifications

end Papers.arxiv_2307_13228
