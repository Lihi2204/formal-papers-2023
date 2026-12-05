module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Primitive
   Automata that are Synchronizing", arXiv:2307.01302, https://arxiv.org/abs/2307.01302.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2307_01302.Defs

/-! # Closures of Relations and Cyclic Relations

Formalization of Section 4.1 of *Primitive Automata that are Synchronizing*
by Igor Rystsov and Marek Szykuła (`arXiv:2307.01302`, lines 396–478).

## Main definitions

- `InSimpleCycle`: asserts that an arc `(s, t)` of `Γ(ρ)` belongs to a simple directed
  cycle (represented via `Cslib`'s `List.IsChainFromTo` with `List.Nodup`).

## Main results

- `IsInvariant.reflSymmClosure` (`prop:SymmetricClosure`): reflexive-symmetric closure
  of an invariant relation is invariant.
- `IsInvariant.reflTransGen` (`prop:TransitiveClosure`): reflexive-transitive closure of
  an invariant relation is invariant.
- `IsInvariant.eqvGen_isCongruence` (`cor:EquivalenceClosure`): equivalence closure of an
  invariant relation is a congruence.
- `eqvGen_reflTransGen` (`prop:EquivalenceClosureOfTransitive`): `ε[ρ*] = ε[ρ]`.
- `isCyclic_tfae` (`prop:cyclic`): four-way characterization of cyclic relations.
- `IsCyclic.reflTransGen_eq_eqvGen` (`cor:TransitiveClosureCyclic`): for cyclic `ρ`,
  `ρ* = ε[ρ]` is an equivalence relation.
- `IsCyclic.sup`: the union of two cyclic relations is cyclic.
-/

public section

namespace Papers.arxiv_2307_01302

universe u

variable {Q : Type u}

/-! ### Invariant Closures (`prop:SymmetricClosure`, `prop:TransitiveClosure`,
`cor:EquivalenceClosure`) -/

/-- Proposition (`prop:SymmetricClosure`, lines 404–406): if `ρ` is invariant for `(Q, M)`,
then its reflexive-symmetric closure `△_Q ∪ ρ ∪ ρ⁻¹` is also invariant for `(Q, M)`. -/
theorem IsInvariant.reflSymmClosure {M : Submonoid (Function.End Q)} {ρ : Q → Q → Prop}
    (h : IsInvariant M ρ) : IsInvariant M (reflSymmClosure ρ) := by
  rw [isInvariant_iff]
  intro f hf s t hst
  rw [reflSymmClosure_iff] at hst ⊢
  rcases hst with rfl | hst | hst
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (h.apply hf hst))
  · exact Or.inr (Or.inr (h.apply hf hst))

/-- Proposition (`prop:TransitiveClosure`, lines 415–423): if `ρ` is invariant for `(Q, M)`,
then its reflexive-transitive closure `ρ*` is also invariant for `(Q, M)`. -/
theorem IsInvariant.reflTransGen {M : Submonoid (Function.End Q)} {ρ : Q → Q → Prop}
    (h : IsInvariant M ρ) : IsInvariant M (Relation.ReflTransGen ρ) := by
  rw [isInvariant_iff]
  intro f hf s t hst
  induction hst with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (h.apply hf hstep)

/-- Equation (Section 4.1, line 427): the equivalence closure `ε[ρ]` equals the
reflexive-transitive closure of the reflexive-symmetric closure `△_Q ∪ ρ ∪ ρ⁻¹`. -/
theorem eqvGen_eq_reflTransGen_reflSymmClosure (ρ : Q → Q → Prop) :
    Relation.EqvGen ρ = Relation.ReflTransGen (reflSymmClosure ρ) := by
  funext s t
  apply propext
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      exact Relation.ReflTransGen.single ((reflSymmClosure_iff ρ x y).mpr (Or.inr (Or.inl hxy)))
    | refl x => exact Relation.ReflTransGen.refl
    | symm x y hxy ih =>
      clear hxy
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih' =>
        have hrev : reflSymmClosure ρ c b := by
          rw [reflSymmClosure_iff] at hstep ⊢
          rcases hstep with rfl | hstep | hstep
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hstep)
          · exact Or.inr (Or.inl hstep)
        exact Relation.ReflTransGen.head hrev ih'
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl s
    | tail _ hstep ih =>
      rw [reflSymmClosure_iff] at hstep
      rcases hstep with rfl | hstep | hstep
      · exact ih
      · exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
      · exact ih.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))

/-- Corollary (`cor:EquivalenceClosure`, lines 431–433): if `ρ` is an invariant relation
of `(Q, M)`, then its equivalence closure `ε[ρ]` is a congruence of `(Q, M)`. -/
theorem IsInvariant.eqvGen_isCongruence {M : Submonoid (Function.End Q)} {ρ : Q → Q → Prop}
    (h : IsInvariant M ρ) : IsCongruence M (Relation.EqvGen ρ) := by
  rw [isCongruence_iff]
  refine ⟨Relation.EqvGen.is_equivalence ρ, ?_⟩
  rw [eqvGen_eq_reflTransGen_reflSymmClosure]
  exact h.reflSymmClosure.reflTransGen

/-- Proposition (`prop:EquivalenceClosureOfTransitive`, lines 435–441): for any binary
relation `ρ`, `ε[ρ*] = ε[ρ]`. -/
theorem eqvGen_reflTransGen (ρ : Q → Q → Prop) :
    Relation.EqvGen (Relation.ReflTransGen ρ) = Relation.EqvGen ρ := by
  funext s t
  apply propext
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      induction hxy with
      | refl => exact Relation.EqvGen.refl x
      | tail _ hstep ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact ih.symm _ _
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  · intro h
    induction h with
    | rel x y hxy => exact Relation.EqvGen.rel x y (Relation.ReflTransGen.single hxy)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact ih.symm _ _
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-! ### Simple Paths, Cycles, and Cyclic Relations (`prop:cyclic`,
`cor:TransitiveClosureCyclic`) -/

/-- Reachability in `Γ(ρ)` is equivalent to existence of a duplicate-free directed path
(simple path) using `List.IsChainFromTo`. -/
theorem reflTransGen_iff_exists_nodup_chain {ρ : Q → Q → Prop} {a b : Q} :
    Relation.ReflTransGen ρ a b ↔ ∃ p : List Q, p.IsChainFromTo ρ a b ∧ p.Nodup := by
  constructor
  · intro h
    have hex : ∃ p : List Q, p.IsChainFromTo ρ a b := by
      induction h with
      | refl => exact ⟨[a], List.isChainFromTo_singleton⟩
      | tail _ hstep ih =>
        rcases ih with ⟨p, hp⟩
        exact ⟨p ++ [_], hp.snoc hstep⟩
    rcases hex with ⟨p, hp⟩
    exact hp.exists_nodup
  · rintro ⟨p, hp, _⟩
    exact hp.reflTransGen

/-- An arc `(s, t)` lies on a simple directed cycle in `Γ(ρ)` if `ρ s t` holds and there
is a simple directed path from `t` back to `s` in `Γ(ρ)`. -/
def InSimpleCycle (ρ : Q → Q → Prop) (s t : Q) : Prop :=
  ρ s t ∧ ∃ p : List Q, p.IsChainFromTo ρ t s ∧ p.Nodup

theorem inSimpleCycle_iff (ρ : Q → Q → Prop) (s t : Q) :
    InSimpleCycle ρ s t ↔ ρ s t ∧ ∃ p : List Q, p.IsChainFromTo ρ t s ∧ p.Nodup := by
  rfl

/-- Proposition (`prop:cyclic`, lines 449–465): a binary relation `ρ` is cyclic iff
(1) `ρ⁻¹ ⊆ ρ*`, iff (2) every arc of `Γ(ρ)` lies on a simple directed cycle, iff
(3) every weakly connected component of `Γ(ρ)` is strongly connected. -/
theorem isCyclic_tfae (ρ : Q → Q → Prop) :
    List.TFAE [
      IsCyclic ρ,
      ∀ s t : Q, ρ s t → Relation.ReflTransGen ρ t s,
      ∀ s t : Q, ρ s t → InSimpleCycle ρ s t,
      ∀ s t : Q, Relation.EqvGen ρ s t →
        Relation.ReflTransGen ρ s t ∧ Relation.ReflTransGen ρ t s
    ] := by
  tfae_have 1 → 2 := by
    intro hcyc s t hst
    exact hcyc.symm (Relation.ReflTransGen.single hst)
  tfae_have 2 → 3 := by
    intro hinv s t hst
    exact ⟨hst, reflTransGen_iff_exists_nodup_chain.mp (hinv s t hst)⟩
  tfae_have 3 → 4 := by
    intro hsc s t hst
    induction hst with
    | rel x y hxy =>
      rcases (inSimpleCycle_iff ρ x y).mp (hsc x y hxy) with ⟨_, p, hp, _⟩
      exact ⟨Relation.ReflTransGen.single hxy, hp.reflTransGen⟩
    | refl x => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | symm x y _ ih => exact ⟨ih.2, ih.1⟩
    | trans x y z _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩
  tfae_have 4 → 1 := by
    intro hcomp
    rw [isCyclic_iff]
    intro s t hst
    have heqv : Relation.EqvGen ρ s t := by
      rw [← eqvGen_reflTransGen]
      exact Relation.EqvGen.rel s t hst
    exact (hcomp s t heqv).2
  tfae_finish

theorem isCyclic_iff_inv_subset_reflTransGen (ρ : Q → Q → Prop) :
    IsCyclic ρ ↔ ∀ s t : Q, ρ s t → Relation.ReflTransGen ρ t s :=
  (isCyclic_tfae ρ).out 1 2

theorem isCyclic_iff_forall_inSimpleCycle (ρ : Q → Q → Prop) :
    IsCyclic ρ ↔ ∀ s t : Q, ρ s t → InSimpleCycle ρ s t :=
  (isCyclic_tfae ρ).out 1 3

theorem isCyclic_iff_weakly_eq_strongly (ρ : Q → Q → Prop) :
    IsCyclic ρ ↔ ∀ s t : Q, Relation.EqvGen ρ s t →
      Relation.ReflTransGen ρ s t ∧ Relation.ReflTransGen ρ t s :=
  (isCyclic_tfae ρ).out 1 4

/-- Corollary (`cor:TransitiveClosureCyclic`, lines 467–477): the reflexive-transitive
closure of a cyclic relation `ρ` equals its equivalence closure `ε[ρ]`. -/
theorem IsCyclic.reflTransGen_eq_eqvGen {ρ : Q → Q → Prop} (h : IsCyclic ρ) :
    Relation.ReflTransGen ρ = Relation.EqvGen ρ := by
  funext s t
  apply propext
  constructor
  · intro hst
    rw [← eqvGen_reflTransGen]
    exact Relation.EqvGen.rel s t hst
  · intro hst
    exact ((isCyclic_iff_weakly_eq_strongly ρ).mp h s t hst).1

/-- The reflexive-transitive closure of a cyclic relation is an equivalence relation
(`cor:TransitiveClosureCyclic`). -/
theorem IsCyclic.reflTransGen_equivalence {ρ : Q → Q → Prop} (h : IsCyclic ρ) :
    Equivalence (Relation.ReflTransGen ρ) := by
  rw [h.reflTransGen_eq_eqvGen]
  exact Relation.EqvGen.is_equivalence ρ

/-- The union of two cyclic relations is cyclic (used in `cor:piCyclic`). -/
theorem IsCyclic.sup {ρ₁ ρ₂ : Q → Q → Prop} (h₁ : IsCyclic ρ₁) (h₂ : IsCyclic ρ₂) :
    IsCyclic (ρ₁ ⊔ ρ₂) := by
  rw [isCyclic_iff_inv_subset_reflTransGen]
  intro s t hst
  rcases hst with hst | hst
  · exact Relation.ReflTransGen.mono (fun _ _ h ↦ Or.inl h) t s
      (h₁.symm (Relation.ReflTransGen.single hst))
  · exact Relation.ReflTransGen.mono (fun _ _ h ↦ Or.inr h) t s
      (h₂.symm (Relation.ReflTransGen.single hst))

end Papers.arxiv_2307_01302
