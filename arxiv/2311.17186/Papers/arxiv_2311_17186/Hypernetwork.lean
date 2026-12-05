module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.AlternatingPolynomials
public import Papers.arxiv_2311_17186.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Augmented Hypernetworks and Admissible Vector Field Classification

Formalization of the partial-core and full-core augmented hypernetwork constructions
($\mathbf{N}^\diamondsuit$), their vertex and hyperedge type consistency, total phase-space
splitting, and complete characterization of symmetric response families and smooth admissible
scalar vector fields from Section 3 of Sören von der Gracht, Eddie Nijholt, and Bob Rink,
*Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v2`).

## Main declarations

- **Augmented hypernetwork construction and type consistency**:
  `Hypernetwork.AugNode`, `Hypernetwork.AugEdge`, `Hypernetwork.permParity`,
  `Hypernetwork.partialAugmented`, `Hypernetwork.augmented`, `Hypernetwork.augVRel`,
  `Hypernetwork.augHRel`, `Hypernetwork.augCoreIncomingEquiv`,
  `Hypernetwork.augAuxZeroIncomingEquiv`, `Hypernetwork.augAuxOneIncomingEquiv`,
  `Hypernetwork.isTypeConsistent_partialAugmented`, `Hypernetwork.isTypeConsistent_augmented`,
  `Hypernetwork.isTypeConsistent_augmented_top`.
- **Augmented admissible vector fields and converse classification**:
  `Hypernetwork.augStateEquiv`, `Hypernetwork.augScalarResponse`, `Hypernetwork.augScalarField`,
  `Hypernetwork.augParamResponse`, `Hypernetwork.augParamScalarField`,
  `Hypernetwork.augStateEquiv_augScalarField`, `Hypernetwork.augStateEquiv_augParamScalarField`,
  `Hypernetwork.restrictCoreResponse`, `Hypernetwork.restrictAuxResponse`,
  `Hypernetwork.eq_augScalarResponse_of_isScalarSymmetricResponse`,
  `Hypernetwork.exists_eq_augScalarField_of_isAdmissibleScalarField`,
  `Hypernetwork.restrictCoreParamResponse`, `Hypernetwork.restrictAuxParamResponse`,
  `Hypernetwork.eq_augParamResponse_of_isParamScalarSymmetricResponse`,
  `Hypernetwork.exists_eq_augParamScalarField_of_isAdmissibleParamScalarField`.

## Source correspondence

- Definition `\label{def:augmentedhere}`, Remark `\label{moregeneralaug}`, and Equations
  (3.3)–(3.4) (lines 393–440): `Hypernetwork.AugNode`, `Hypernetwork.AugEdge`,
  `Hypernetwork.permParity`, `Hypernetwork.partialAugmented`, `Hypernetwork.augmented`,
  `Hypernetwork.augVRel`, `Hypernetwork.augHRel`, `Hypernetwork.isTypeConsistent_partialAugmented`,
  `Hypernetwork.isTypeConsistent_augmented`, `Hypernetwork.augStateEquiv`,
  `Hypernetwork.augScalarResponse`, `Hypernetwork.augParamScalarField`,
  `Hypernetwork.augStateEquiv_augParamScalarField`,
  `Hypernetwork.eq_augParamResponse_of_isParamScalarSymmetricResponse`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### Augmented hypernetworks and type consistency -/

section Augmented
variable {V H : Type*} {k : ℕ}

/-- Vertex carrier `V ⊕ Fin 2` adjoining two auxiliary vertices $w_0, w_1$ to core `V`. -/
abbrev AugNode (V : Type*) : Type _ := V ⊕ Fin 2

/-- Hyperedge carrier `H ⊕ Fin 2 ⊕ Equiv.Perm (Fin (k + 1))` adjoining two self-loops and `(k + 1)!`
permutation hyperedges to core `H`. -/
abbrev AugEdge (k : ℕ) (H : Type*) : Type _ := H ⊕ Fin 2 ⊕ Equiv.Perm (Fin (k + 1))

/-- Parity index $\mathrm{sgn}(\sigma) \in \{0, 1\}$, mapping even permutations to `0` and odd
permutations to `1`. -/
def permParity {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin 2 :=
  if Equiv.Perm.sign σ = 1 then 0 else 1
theorem permParity_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permParity σ = if Equiv.Perm.sign σ = 1 then 0 else 1 := by rfl
@[simp, grind =] theorem permParity_even {n : ℕ} (σ : EvenPerm n) : permParity σ.1 = 0 := by
  simp [permParity_def, σ.2]
@[simp, grind =] theorem permParity_odd {n : ℕ} (σ : OddPerm n) : permParity σ.1 = 1 := by
  rw [permParity_def, σ.2]; decide
@[simp, grind =] theorem permParity_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    permParity σ = 0 ↔ Equiv.Perm.sign σ = 1 := by
  rw [permParity_def]; split_ifs with h <;> simp [h]
@[simp, grind =] theorem permParity_eq_one_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    permParity σ = 1 ↔ Equiv.Perm.sign σ = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permParity_def, h]

/-- Partial-core augmented hypernetwork coupling two auxiliary vertices `Fin 2` (with self-loops)
to `k + 1` selected core vertices `ι : Fin (k + 1) → V` via `(k + 1)!` order-`k` hyperedges. -/
@[expose]
def partialAugmented (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) :
    Hypernetwork (AugNode V) (AugEdge k H) where
  order | Sum.inl h => N.order h | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => k
  order_pos
    | Sum.inl h => N.order_pos h
    | Sum.inr (Sum.inl _) => Nat.zero_lt_one
    | Sum.inr (Sum.inr _) => Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  source
    | Sum.inl h => fun i ↦ Sum.inl (N.source h i)
    | Sum.inr (Sum.inl s) => fun _ ↦ Sum.inr s
    | Sum.inr (Sum.inr σ) => fun j ↦ Sum.inl (ι (σ j.succ))
  target
    | Sum.inl h => Sum.inl (N.target h)
    | Sum.inr (Sum.inl s) => Sum.inr s
    | Sum.inr (Sum.inr σ) => Sum.inr (permParity σ)

section PartialAugmentedAPI

variable (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V)

@[simp, grind =] theorem partialAugmented_order_inl (h : H) :
    (N.partialAugmented hk ι).order (Sum.inl h) = N.order h := by rfl
@[simp, grind =] theorem partialAugmented_order_loop (s : Fin 2) :
    (N.partialAugmented hk ι).order (Sum.inr (Sum.inl s)) = 1 := by rfl
@[simp, grind =] theorem partialAugmented_order_perm (σ : Equiv.Perm (Fin (k + 1))) :
    (N.partialAugmented hk ι).order (Sum.inr (Sum.inr σ)) = k := by rfl
@[simp, grind =] theorem partialAugmented_source_inl (h : H) (i : Fin (N.order h)) :
    (N.partialAugmented hk ι).source (Sum.inl h) i = Sum.inl (N.source h i) := by rfl
@[simp, grind =] theorem partialAugmented_source_loop (s : Fin 2) (i : Fin 1) :
    (N.partialAugmented hk ι).source (Sum.inr (Sum.inl s)) i = Sum.inr s := by rfl
@[simp, grind =] theorem partialAugmented_source_perm (σ : Equiv.Perm (Fin (k + 1))) (j : Fin k) :
    (N.partialAugmented hk ι).source (Sum.inr (Sum.inr σ)) j = Sum.inl (ι (σ j.succ)) := by rfl
@[simp, grind =] theorem partialAugmented_target_inl (h : H) :
    (N.partialAugmented hk ι).target (Sum.inl h) = Sum.inl (N.target h) := by rfl
@[simp, grind =] theorem partialAugmented_target_loop (s : Fin 2) :
    (N.partialAugmented hk ι).target (Sum.inr (Sum.inl s)) = Sum.inr s := by rfl
@[simp, grind =] theorem partialAugmented_target_perm (σ : Equiv.Perm (Fin (k + 1))) :
    (N.partialAugmented hk ι).target (Sum.inr (Sum.inr σ)) = Sum.inr (permParity σ) := by rfl

/-- Bijection between incoming hyperedges of `v` in `N` and of `Sum.inl v` in
`N.partialAugmented hk ι`. -/
def augCoreIncomingEquiv (v : V) :
    N.IncomingEdge v ≃ (N.partialAugmented hk ι).IncomingEdge (Sum.inl v) where
  toFun h := ⟨Sum.inl h.1, congr_arg Sum.inl h.2⟩
  invFun
    | ⟨Sum.inl h, hh⟩ => ⟨h, Sum.inl.inj hh⟩
    | ⟨Sum.inr (Sum.inl _), hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inr _), hh⟩ => nomatch hh
  left_inv h := by ext1; rfl
  right_inv
    | ⟨Sum.inl _, _⟩ => by ext1; rfl
    | ⟨Sum.inr (Sum.inl _), hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inr _), hh⟩ => nomatch hh

@[simp, grind =] theorem augCoreIncomingEquiv_apply (v : V) (h : N.IncomingEdge v) :
    (augCoreIncomingEquiv N hk ι v h).1 = Sum.inl h.1 := by rfl

private def mkAuxIncomingEquiv (b : Fin 2) (u : ℤˣ)
    (hpar : ∀ σ : Equiv.Perm (Fin (k + 1)), permParity σ = b ↔ Equiv.Perm.sign σ = u) :
    Unit ⊕ {σ : Equiv.Perm (Fin (k + 1)) // Equiv.Perm.sign σ = u} ≃
      (N.partialAugmented hk ι).IncomingEdge (Sum.inr b) where
  toFun
    | Sum.inl () => ⟨Sum.inr (Sum.inl b), rfl⟩
    | Sum.inr σ => ⟨Sum.inr (Sum.inr σ.1), congr_arg Sum.inr ((hpar σ.1).mpr σ.2)⟩
  invFun
    | ⟨Sum.inl _, hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inl _), _⟩ => Sum.inl ()
    | ⟨Sum.inr (Sum.inr σ), hh⟩ => Sum.inr ⟨σ, (hpar σ).mp (Sum.inr.inj hh)⟩
  left_inv | Sum.inl () => rfl | Sum.inr _ => rfl
  right_inv
    | ⟨Sum.inl _, hh⟩ => nomatch hh
    | ⟨Sum.inr (Sum.inl s), hh⟩ => by obtain rfl : s = b := Sum.inr.inj hh; rfl
    | ⟨Sum.inr (Sum.inr _), _⟩ => by ext1; rfl

/-- Bijection identifying `Unit ⊕ EvenPerm (k + 1)` with incoming hyperedges of `Sum.inr 0` ($w_0$)
in `N.partialAugmented hk ι`. -/
def augAuxZeroIncomingEquiv :
    Unit ⊕ EvenPerm (k + 1) ≃ (N.partialAugmented hk ι).IncomingEdge (Sum.inr 0) :=
  mkAuxIncomingEquiv N hk ι 0 1 fun _ ↦ permParity_eq_zero_iff

@[simp, grind =] theorem augAuxZeroIncomingEquiv_inl :
    (augAuxZeroIncomingEquiv N hk ι (Sum.inl ())).1 = Sum.inr (Sum.inl 0) := by rfl
@[simp, grind =] theorem augAuxZeroIncomingEquiv_inr (σ : EvenPerm (k + 1)) :
    (augAuxZeroIncomingEquiv N hk ι (Sum.inr σ)).1 = Sum.inr (Sum.inr σ.1) := by rfl

/-- Bijection identifying `Unit ⊕ OddPerm (k + 1)` with incoming hyperedges of `Sum.inr 1` ($w_1$)
in `N.partialAugmented hk ι`. -/
def augAuxOneIncomingEquiv :
    Unit ⊕ OddPerm (k + 1) ≃ (N.partialAugmented hk ι).IncomingEdge (Sum.inr 1) :=
  mkAuxIncomingEquiv N hk ι 1 (-1) fun _ ↦ permParity_eq_one_iff

@[simp, grind =] theorem augAuxOneIncomingEquiv_inl :
    (augAuxOneIncomingEquiv N hk ι (Sum.inl ())).1 = Sum.inr (Sum.inl 1) := by rfl
@[simp, grind =] theorem augAuxOneIncomingEquiv_inr (τ : OddPerm (k + 1)) :
    (augAuxOneIncomingEquiv N hk ι (Sum.inr τ)).1 = Sum.inr (Sum.inr τ.1) := by rfl

/-- Explicit bijection between incoming hyperedges of $w_0$ and $w_1$ induced by
`oddPermEquiv hk`. -/
def augAuxZeroToOneEquiv :
    (N.partialAugmented hk ι).IncomingEdge (Sum.inr 0) ≃
      (N.partialAugmented hk ι).IncomingEdge (Sum.inr 1) :=
  (augAuxZeroIncomingEquiv N hk ι).symm.trans
    ((Equiv.sumCongr (Equiv.refl Unit) (oddPermEquiv hk)).trans
      (augAuxOneIncomingEquiv N hk ι))

end PartialAugmentedAPI

private def sumSetoid {α β : Type*} (r₁ : Setoid α) (r₂ : Setoid β) : Setoid (α ⊕ β) where
  r | Sum.inl a₀, Sum.inl a₁ => r₁ a₀ a₁ | Sum.inr b₀, Sum.inr b₁ => r₂ b₀ b₁
    | Sum.inl _, Sum.inr _ => False | Sum.inr _, Sum.inl _ => False
  iseqv := {
    refl := by rintro (a | b) <;> [exact r₁.refl' a; exact r₂.refl' b]
    symm := by rintro (a₀ | b₀) (a₁ | b₁) h <;>
      first | exact r₁.symm' h | exact r₂.symm' h | exact False.elim h
    trans := by rintro (a₀ | b₀) (a₁ | b₁) (a₂ | b₂) h₀₁ h₁₂ <;>
      first | exact r₁.trans' h₀₁ h₁₂ | exact r₂.trans' h₀₁ h₁₂ | exact False.elim h₀₁ |
        exact False.elim h₁₂ }

/-- Vertex-type relation on `AugNode V`: `vRel` on core vertices and one new type on `Fin 2`. -/
def augVRel (vRel : Setoid V) : Setoid (AugNode V) := sumSetoid vRel ⊤

@[simp, grind =] theorem augVRel_inl_inl {vRel : Setoid V} {v₀ v₁ : V} :
    augVRel vRel (Sum.inl v₀) (Sum.inl v₁) ↔ vRel v₀ v₁ := by rfl
@[simp] theorem augVRel_inr_inr (vRel : Setoid V) (s₀ s₁ : Fin 2) :
    augVRel vRel (Sum.inr s₀) (Sum.inr s₁) := trivial
@[simp] theorem not_augVRel_inl_inr (vRel : Setoid V) (v : V) (s : Fin 2) :
    ¬ augVRel vRel (Sum.inl v) (Sum.inr s) := id
@[simp] theorem not_augVRel_inr_inl (vRel : Setoid V) (s : Fin 2) (v : V) :
    ¬ augVRel vRel (Sum.inr s) (Sum.inl v) := id

/-- Hyperedge-type relation on `AugEdge k H`: `hRel` on core edges, one new type on self-loops,
and one new type on all `(k + 1)!` permutation hyperedges. -/
def augHRel (hRel : Setoid H) : Setoid (AugEdge k H) := sumSetoid hRel (sumSetoid ⊤ ⊤)

/-- Two core hyperedges are `augHRel`-equivalent if and only if they are `hRel`-equivalent. -/
theorem augHRel_inl_inl {hRel : Setoid H} {h₀ h₁ : H} :
    augHRel (k := k) hRel (Sum.inl h₀) (Sum.inl h₁) ↔ hRel h₀ h₁ := by rfl
@[simp] theorem augHRel_loop_loop (hRel : Setoid H) (s₀ s₁ : Fin 2) :
    augHRel (k := k) hRel (Sum.inr (Sum.inl s₀)) (Sum.inr (Sum.inl s₁)) := trivial
@[simp] theorem augHRel_perm_perm (hRel : Setoid H) (σ₀ σ₁ : Equiv.Perm (Fin (k + 1))) :
    augHRel (k := k) hRel (Sum.inr (Sum.inr σ₀)) (Sum.inr (Sum.inr σ₁)) := trivial

/-- `augAuxZeroToOneEquiv` preserves hyperedge types under `augHRel hRel`. -/
theorem augHRel_augAuxZeroToOneEquiv (N : Hypernetwork V H) (hRel : Setoid H) (hk : 1 ≤ k)
    (ι : Fin (k + 1) → V) (e : (N.partialAugmented hk ι).IncomingEdge (Sum.inr 0)) :
    augHRel hRel e.1 (augAuxZeroToOneEquiv N hk ι e).1 := by
  obtain ⟨u | σ, rfl⟩ := (augAuxZeroIncomingEquiv N hk ι).surjective e
  · cases u; simp [augAuxZeroToOneEquiv]
  · simp [augAuxZeroToOneEquiv]

private theorem fin_two_eq_zero_or_one : ∀ s : Fin 2, s = 0 ∨ s = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

/-- Type consistency of `N.partialAugmented hk ι` when `(N, vRel, hRel)` is type-consistent and all
selected core vertices `ι i` share the same vertex type. -/
theorem isTypeConsistent_partialAugmented {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} (hcons : N.IsTypeConsistent vRel hRel) (hk : 1 ≤ k)
    {ι : Fin (k + 1) → V} (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j)) :
    (N.partialAugmented hk ι).IsTypeConsistent (augVRel vRel) (augHRel hRel) where
  incoming_equiv := by
    rintro (v₀ | s₀) (v₁ | s₁) huv
    · rcases hcons.incoming_equiv huv with ⟨α, hα⟩
      refine ⟨(augCoreIncomingEquiv N hk ι v₀).symm.trans
        (α.trans (augCoreIncomingEquiv N hk ι v₁)), fun e ↦ ?_⟩
      obtain ⟨h, rfl⟩ := (augCoreIncomingEquiv N hk ι v₀).surjective e; exact hα h
    · exact False.elim huv
    · exact False.elim huv
    · rcases fin_two_eq_zero_or_one s₀ with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one s₁ with rfl | rfl
      · exact ⟨Equiv.refl _, fun e ↦ (augHRel hRel).refl' e.1⟩
      · exact ⟨augAuxZeroToOneEquiv N hk ι, augHRel_augAuxZeroToOneEquiv N hRel hk ι⟩
      · refine ⟨(augAuxZeroToOneEquiv N hk ι).symm, fun e ↦ ?_⟩
        obtain ⟨e₀, rfl⟩ := (augAuxZeroToOneEquiv N hk ι).surjective e
        simpa using (augHRel hRel).symm' (augHRel_augAuxZeroToOneEquiv N hRel hk ι e₀)
      · exact ⟨Equiv.refl _, fun e ↦ (augHRel hRel).refl' e.1⟩
  order_eq := by
    rintro (h₀ | (s₀ | σ₀)) (h₁ | (s₁ | σ₁)) hh <;>
      first | exact hcons.order_eq hh | rfl | exact False.elim hh
  source_rel := by
    rintro (h₀ | (s₀ | σ₀)) (h₁ | (s₁ | σ₁)) hh i <;>
      first | exact hcons.source_rel hh i | exact hι _ _ | trivial

/-- Full-core augmented hypernetwork $\mathbf{N}^\diamondsuit$ on core `Fin (k + 1)` (`1 ≤ k`). -/
@[expose]
def augmented (N : Hypernetwork (Fin (k + 1)) H) (hk : 1 ≤ k) :
    Hypernetwork (AugNode (Fin (k + 1))) (AugEdge k H) := N.partialAugmented hk id

theorem augmented_def (N : Hypernetwork (Fin (k + 1)) H) (hk : 1 ≤ k) :
    N.augmented hk = N.partialAugmented hk id := by rfl

section AugmentedSimp

variable (N : Hypernetwork (Fin (k + 1)) H) (hk : 1 ≤ k)

@[simp, grind =] theorem augmented_order_inl (h : H) :
    (N.augmented hk).order (Sum.inl h) = N.order h := by rfl
@[simp, grind =] theorem augmented_order_loop (s : Fin 2) :
    (N.augmented hk).order (Sum.inr (Sum.inl s)) = 1 := by rfl
@[simp, grind =] theorem augmented_order_perm (σ : Equiv.Perm (Fin (k + 1))) :
    (N.augmented hk).order (Sum.inr (Sum.inr σ)) = k := by rfl
@[simp, grind =] theorem augmented_source_inl (h : H) (i : Fin (N.order h)) :
    (N.augmented hk).source (Sum.inl h) i = Sum.inl (N.source h i) := by rfl
@[simp, grind =] theorem augmented_source_loop (s : Fin 2) (i : Fin 1) :
    (N.augmented hk).source (Sum.inr (Sum.inl s)) i = Sum.inr s := by rfl
@[simp, grind =] theorem augmented_source_perm (σ : Equiv.Perm (Fin (k + 1))) (j : Fin k) :
    (N.augmented hk).source (Sum.inr (Sum.inr σ)) j = Sum.inl (σ j.succ) := by rfl
@[simp, grind =] theorem augmented_target_inl (h : H) :
    (N.augmented hk).target (Sum.inl h) = Sum.inl (N.target h) := by rfl
@[simp, grind =] theorem augmented_target_loop (s : Fin 2) :
    (N.augmented hk).target (Sum.inr (Sum.inl s)) = Sum.inr s := by rfl
@[simp, grind =] theorem augmented_target_perm (σ : Equiv.Perm (Fin (k + 1))) :
    (N.augmented hk).target (Sum.inr (Sum.inr σ)) = Sum.inr (permParity σ) := by rfl

end AugmentedSimp

/-- Type consistency of `N.augmented hk` when all `k + 1` core vertices share one vertex type. -/
theorem isTypeConsistent_augmented {N : Hypernetwork (Fin (k + 1)) H} {vRel : Setoid (Fin (k + 1))}
    {hRel : Setoid H} (hcons : N.IsTypeConsistent vRel hRel) (hk : 1 ≤ k)
    (hv : ∀ i j : Fin (k + 1), vRel i j) :
    (N.augmented hk).IsTypeConsistent (augVRel vRel) (augHRel hRel) :=
  isTypeConsistent_partialAugmented hcons hk hv

/-- Specialization of `isTypeConsistent_augmented` when all core vertices are unified by `⊤`. -/
theorem isTypeConsistent_augmented_top {N : Hypernetwork (Fin (k + 1)) H} {hRel : Setoid H}
    (hcons : N.IsTypeConsistent ⊤ hRel) (hk : 1 ≤ k) :
    (N.augmented hk).IsTypeConsistent (augVRel ⊤) (augHRel hRel) :=
  isTypeConsistent_augmented hcons hk (fun _ _ ↦ trivial)

end Augmented

/-! ### State splitting and admissible dynamics on augmented hypernetworks -/

section AugmentedDynamics

variable {V H : Type*} {k : ℕ}

/-- Continuous linear equivalence splitting `AugNode V → ℝ` into `(V → ℝ) × (Fin 2 → ℝ)`. -/
def augStateEquiv (V : Type*) : (AugNode V → ℝ) ≃L[ℝ] ((V → ℝ) × (Fin 2 → ℝ)) :=
  ContinuousLinearEquiv.sumPiEquivProdPi ℝ V (Fin 2) (fun _ ↦ ℝ)

@[simp, grind =] theorem augStateEquiv_apply (z : AugNode V → ℝ) :
    augStateEquiv V z = (fun v ↦ z (Sum.inl v), fun s ↦ z (Sum.inr s)) := by rfl
/-- First-component evaluation of `augStateEquiv`. -/
@[grind =] theorem augStateEquiv_fst (z : AugNode V → ℝ) (v : V) :
    (augStateEquiv V z).1 v = z (Sum.inl v) := by rfl
/-- Second-component evaluation of `augStateEquiv`. -/
@[grind =] theorem augStateEquiv_snd (z : AugNode V → ℝ) (s : Fin 2) :
    (augStateEquiv V z).2 s = z (Sum.inr s) := by rfl
@[simp, grind =] theorem augStateEquiv_symm_apply (p : (V → ℝ) × (Fin 2 → ℝ)) :
    (augStateEquiv V).symm p = Sum.elim p.1 p.2 := by ext (v | s) <;> rfl
@[simp, grind =] theorem augStateEquiv_symm_inl (x : V → ℝ) (y : Fin 2 → ℝ) (v : V) :
    (augStateEquiv V).symm (x, y) (Sum.inl v) = x v := by rfl
@[simp, grind =] theorem augStateEquiv_symm_inr (x : V → ℝ) (y : Fin 2 → ℝ) (s : Fin 2) :
    (augStateEquiv V).symm (x, y) (Sum.inr s) = y s := by rfl
/-- Evaluation of `augStateEquiv` on `Sum.elim x y`. -/
@[grind =] theorem augStateEquiv_sumElim (x : V → ℝ) (y : Fin 2 → ℝ) :
    augStateEquiv V (Sum.elim x y) = (x, y) := by rfl

private def AuxPerm (k : ℕ) : Fin 2 → Type | ⟨0, _⟩ => EvenPerm (k + 1) | ⟨1, _⟩ => OddPerm (k + 1)
private def augAuxIncomingEquiv (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) :
    ∀ s : Fin 2, Unit ⊕ AuxPerm k s ≃ (N.partialAugmented hk ι).IncomingEdge (Sum.inr s)
  | ⟨0, _⟩ => augAuxZeroIncomingEquiv N hk ι | ⟨1, _⟩ => augAuxOneIncomingEquiv N hk ι
private theorem augAuxIncomingEquiv_loop (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) :
    ∀ s : Fin 2, augAuxIncomingEquiv N hk ι s (Sum.inl ()) = ⟨Sum.inr (Sum.inl s), rfl⟩
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
private theorem order_augAuxIncomingEquiv_inr (N : Hypernetwork V H) (hk : 1 ≤ k)
    (ι : Fin (k + 1) → V) : ∀ (s : Fin 2) (σ : AuxPerm k s),
      (N.partialAugmented hk ι).order (augAuxIncomingEquiv N hk ι s (Sum.inr σ)).1 = k
  | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, _ => rfl
private def extractCoreInput (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (v : V)
    (U : (N.partialAugmented hk ι).ScalarInput (Sum.inl v)) : N.ScalarInput v :=
  fun h i ↦ U (augCoreIncomingEquiv N hk ι v h) i
private def pushCoreInput (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (v : V)
    (U₀ : N.ScalarInput v) : (N.partialAugmented hk ι).ScalarInput (Sum.inl v)
  | ⟨Sum.inl h, hh⟩ => U₀ ⟨h, Sum.inl.inj hh⟩
  | ⟨Sum.inr (Sum.inl _), hh⟩ => nomatch hh | ⟨Sum.inr (Sum.inr _), hh⟩ => nomatch hh
private theorem pushCoreInput_extractCoreInput (N : Hypernetwork V H) (hk : 1 ≤ k)
    (ι : Fin (k + 1) → V) (v : V) : ∀ U : (N.partialAugmented hk ι).ScalarInput (Sum.inl v),
      pushCoreInput N hk ι v (extractCoreInput N hk ι v U) = U := fun U ↦ by
  funext e i; rcases e with ⟨h | (s | σ), hh⟩
  · rfl
  · nomatch hh
  · nomatch hh

private def extractAuxLoop (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) (s : Fin 2)
    (U : (N.partialAugmented hk ι).ScalarInput (Sum.inr s)) : ℝ :=
  U ⟨Sum.inr (Sum.inl s), rfl⟩ ⟨0, Nat.zero_lt_one⟩
private def extractAuxZeroPerm (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V)
    (U : (N.partialAugmented hk ι).ScalarInput (Sum.inr 0)) : EvenPerm (k + 1) → Fin k → ℝ :=
  fun σ j ↦ U (augAuxZeroIncomingEquiv N hk ι (Sum.inr σ)) j
private def extractAuxOnePerm (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V)
    (U : (N.partialAugmented hk ι).ScalarInput (Sum.inr 1)) : OddPerm (k + 1) → Fin k → ℝ :=
  fun τ j ↦ U (augAuxOneIncomingEquiv N hk ι (Sum.inr τ)) j
private def extractAuxPerm (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V) :
    ∀ s : Fin 2, (N.partialAugmented hk ι).ScalarInput (Sum.inr s) → AuxPerm k s → Fin k → ℝ
  | ⟨0, _⟩ => extractAuxZeroPerm N hk ι | ⟨1, _⟩ => extractAuxOnePerm N hk ι

private def pushAuxZeroInput (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V)
    (y₀ : ℝ) (X : EvenPerm (k + 1) → Fin k → ℝ) :
    (N.partialAugmented hk ι).ScalarInput (Sum.inr 0)
  | ⟨Sum.inl _, hh⟩ => nomatch hh | ⟨Sum.inr (Sum.inl _), _⟩ => fun _ ↦ y₀
  | ⟨Sum.inr (Sum.inr σ), hh⟩ => X ⟨σ, permParity_eq_zero_iff.mp (Sum.inr.inj hh)⟩

private theorem pushAuxZeroInput_extract (N : Hypernetwork V H) (hk : 1 ≤ k)
    (ι : Fin (k + 1) → V) (U : (N.partialAugmented hk ι).ScalarInput (Sum.inr 0)) :
    pushAuxZeroInput N hk ι (extractAuxLoop N hk ι 0 U) (extractAuxZeroPerm N hk ι U) = U := by
  funext e i; rcases e with ⟨h | (s | σ), hh⟩
  · nomatch hh
  · obtain rfl : s = 0 := Sum.inr.inj hh
    rcases i with ⟨_ | n, hi⟩
    · rfl
    · change n + 1 < 1 at hi; omega
  · rfl

section AugFieldConstruction
variable (N : Hypernetwork V H) (hk : 1 ≤ k) (ι : Fin (k + 1) → V)

/-- Canonical parametric scalar response family on `N.partialAugmented hk ι` built from parametric
core response `G` and auxiliary response `F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ`. -/
def augParamResponse (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) :
    (N.partialAugmented hk ι).ScalarParamResponseFamily
  | Sum.inl v => fun p ↦ G v (extractCoreInput N hk ι v p.1, p.2)
  | Sum.inr ⟨0, _⟩ => fun p ↦ F (extractAuxLoop N hk ι 0 p.1, extractAuxZeroPerm N hk ι p.1, p.2)
  | Sum.inr ⟨1, _⟩ => fun p ↦
      evalOdd hk (fun X ↦ F (extractAuxLoop N hk ι 1 p.1, X, p.2))
        (extractAuxOnePerm N hk ι p.1)

/-- Parametric scalar vector field on `AugNode V → ℝ` induced by `augParamResponse N hk ι G F`. -/
def augParamScalarField (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ)
    (z : AugNode V → ℝ) (lam : ℝ) : AugNode V → ℝ :=
  (N.partialAugmented hk ι).paramScalarField (augParamResponse N hk ι G F) z lam

/-- Canonical non-parametric scalar response family on `N.partialAugmented hk ι` built from core
response `G` and auxiliary response `F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ`. -/
def augScalarResponse (G : N.ScalarResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) :
    (N.partialAugmented hk ι).ScalarResponseFamily :=
  fun u U ↦ augParamResponse N hk ι (fun v p ↦ G v p.1) (fun q ↦ F (q.1, q.2.1)) u (U, 0)

/-- Scalar vector field on `AugNode V → ℝ` induced by `augScalarResponse N hk ι G F`. -/
def augScalarField (G : N.ScalarResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) (z : AugNode V → ℝ) : AugNode V → ℝ :=
  (N.partialAugmented hk ι).scalarField (augScalarResponse N hk ι G F) z

@[simp, grind =] theorem augParamScalarField_inl (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ)
    (x : V → ℝ) (y : Fin 2 → ℝ) (lam : ℝ) (v : V) :
    augParamScalarField N hk ι G F (Sum.elim x y) lam (Sum.inl v) =
      N.paramScalarField G x lam v := by rfl
@[simp, grind =] theorem augParamScalarField_inr_zero (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) (lam : ℝ) :
    augParamScalarField N hk ι G F (Sum.elim x y) lam (Sum.inr 0) =
      F (y 0, evenSlice (x ∘ ι), lam) := by
  have h : (fun (σ : EvenPerm (k + 1)) (j : Fin k) ↦ x (ι (σ.1 j.succ))) = evenSlice (x ∘ ι) := by
    ext σ j; simp
  change F (y 0, fun σ j ↦ x (ι (σ.1 j.succ)), lam) = F (y 0, evenSlice (x ∘ ι), lam); rw [h]
@[simp, grind =] theorem augParamScalarField_inr_one (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) (lam : ℝ) :
    augParamScalarField N hk ι G F (Sum.elim x y) lam (Sum.inr 1) =
      evalOdd hk (fun X ↦ F (y 1, X, lam)) (oddSlice (x ∘ ι)) := by
  have h : (fun (τ : OddPerm (k + 1)) (j : Fin k) ↦ x (ι (τ.1 j.succ))) = oddSlice (x ∘ ι) := by
    ext τ j; simp
  change evalOdd hk (fun X ↦ F (y 1, X, lam)) (fun τ j ↦ x (ι (τ.1 j.succ))) =
    evalOdd hk (fun X ↦ F (y 1, X, lam)) (oddSlice (x ∘ ι)); rw [h]

/-- Exact component decomposition of `augParamScalarField` under `augStateEquiv V`: core vertices
evolve autonomously via `N.paramScalarField G x lam`, $w_0$ evolves via
`F (y 0, evenSlice (x ∘ ι), lam)`, and $w_1$ evolves via
`evalOdd hk (fun X ↦ F (y 1, X, lam)) (oddSlice (x ∘ ι))`. -/
theorem augStateEquiv_augParamScalarField (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) (lam : ℝ) :
    let w := augStateEquiv V (augParamScalarField N hk ι G F ((augStateEquiv V).symm (x, y)) lam)
    w.1 = N.paramScalarField G x lam ∧
      w.2 0 = F (y 0, evenSlice (x ∘ ι), lam) ∧
      w.2 1 = evalOdd hk (fun X ↦ F (y 1, X, lam)) (oddSlice (x ∘ ι)) :=
  ⟨by ext v; simp, by simp, by simp⟩

@[simp, grind =] theorem augScalarField_inl (G : N.ScalarResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) (v : V) :
    augScalarField N hk ι G F (Sum.elim x y) (Sum.inl v) = N.scalarField G x v := by rfl
@[simp, grind =] theorem augScalarField_inr_zero (G : N.ScalarResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) :
    augScalarField N hk ι G F (Sum.elim x y) (Sum.inr 0) = F (y 0, evenSlice (x ∘ ι)) :=
  augParamScalarField_inr_zero N hk ι (fun v p ↦ G v p.1) (fun q ↦ F (q.1, q.2.1)) x y 0
@[simp, grind =] theorem augScalarField_inr_one (G : N.ScalarResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) :
    augScalarField N hk ι G F (Sum.elim x y) (Sum.inr 1) =
      evalOdd hk (fun X ↦ F (y 1, X)) (oddSlice (x ∘ ι)) :=
  augParamScalarField_inr_one N hk ι (fun v p ↦ G v p.1) (fun q ↦ F (q.1, q.2.1)) x y 0

/-- Exact component decomposition of the non-parametric `augScalarField` under `augStateEquiv V`. -/
theorem augStateEquiv_augScalarField (G : N.ScalarResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ) (x : V → ℝ) (y : Fin 2 → ℝ) :
    let w := augStateEquiv V (augScalarField N hk ι G F ((augStateEquiv V).symm (x, y)))
    w.1 = N.scalarField G x ∧
      w.2 0 = F (y 0, evenSlice (x ∘ ι)) ∧
      w.2 1 = evalOdd hk (fun X ↦ F (y 1, X)) (oddSlice (x ∘ ι)) :=
  ⟨by ext v; simp, by simp, by simp⟩
end AugFieldConstruction

/-- Full-core specialization of `augStateEquiv_augParamScalarField` on `N.augmented hk` (`ι = id`),
recovering `evenSlice x` and `oddSlice x`. -/
theorem augStateEquiv_augParamScalarField_augmented (N : Hypernetwork (Fin (k + 1)) H)
    (hk : 1 ≤ k) (G : N.ScalarParamResponseFamily)
    (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ)
    (x : Fin (k + 1) → ℝ) (y : Fin 2 → ℝ) (lam : ℝ) :
    let w := augStateEquiv (Fin (k + 1))
      (augParamScalarField N hk id G F ((augStateEquiv (Fin (k + 1))).symm (x, y)) lam)
    w.1 = N.paramScalarField G x lam ∧
      w.2 0 = F (y 0, evenSlice x, lam) ∧
      w.2 1 = evalOdd hk (fun X ↦ F (y 1, X, lam)) (oddSlice x) := by
  simpa [Function.comp_id] using augStateEquiv_augParamScalarField N hk id G F x y lam

private theorem apply_cast_of_eq {V' H' : Type*} {N' : Hypernetwork V' H'} {w : V'}
    (U : N'.ScalarInput w) {e₁ e₂ : N'.IncomingEdge w} (heq : e₁ = e₂)
    {m : ℕ} (hm₁ : m = N'.order e₁.1) (hm₂ : m = N'.order e₂.1) (j : Fin m) :
    U e₁ (j.cast hm₁) = U e₂ (j.cast hm₂) := by subst heq; rfl
private def unInr {B : Type*} : ∀ x : Unit ⊕ B, x ≠ Sum.inl () → B
  | Sum.inr b, _ => b | Sum.inl (), h => False.elim (h rfl)
private theorem sum_inr_unInr {B : Type*} : ∀ (x : Unit ⊕ B) (hx : x ≠ Sum.inl ()),
    Sum.inr (unInr x hx) = x
  | Sum.inl (), hx => False.elim (hx rfl) | Sum.inr _, _ => rfl
private def restrictPermEquiv {A B : Type*} (β : Unit ⊕ A ≃ Unit ⊕ B)
    (hloop : β (Sum.inl ()) = Sum.inl ()) : A ≃ B where
  toFun a := unInr (β (Sum.inr a)) fun h ↦ nomatch β.injective (h.trans hloop.symm)
  invFun b := unInr (β.symm (Sum.inr b)) fun h ↦ by
    have hsymm : β.symm (Sum.inl ()) = Sum.inl () := β.symm_apply_eq.mpr hloop.symm
    nomatch β.symm.injective (h.trans hsymm.symm)
  left_inv a := Sum.inr.inj <| by rw [sum_inr_unInr, sum_inr_unInr, β.symm_apply_apply]
  right_inv b := Sum.inr.inj <| by rw [sum_inr_unInr, sum_inr_unInr, β.apply_symm_apply]
private theorem restrictPermEquiv_inr {A B : Type*} (β : Unit ⊕ A ≃ Unit ⊕ B)
    (hloop : β (Sum.inl ()) = Sum.inl ()) (a : A) :
    β (Sum.inr a) = Sum.inr (restrictPermEquiv β hloop a) := (sum_inr_unInr _ _).symm

private theorem augAux_pullback {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    {hk : 1 ≤ k} {ι : Fin (k + 1) → V}
    (hcons' : (N.partialAugmented hk ι).IsTypeConsistent (augVRel vRel) (augHRel hRel))
    (s s' : Fin 2)
    (α : (N.partialAugmented hk ι).IncomingEdge (Sum.inr s) ≃
      (N.partialAugmented hk ι).IncomingEdge (Sum.inr s'))
    (hα : ∀ e, augHRel hRel e.1 (α e).1)
    (U : (N.partialAugmented hk ι).ScalarInput (Sum.inr s')) :
    ∃ φ : AuxPerm k s ≃ AuxPerm k s',
      extractAuxLoop N hk ι s (pullbackScalarInput hcons' α hα U) =
        extractAuxLoop N hk ι s' U ∧
      ∀ σ, extractAuxPerm N hk ι s (pullbackScalarInput hcons' α hα U) σ =
        extractAuxPerm N hk ι s' U (φ.toFun σ) := by
  have hl : α ⟨Sum.inr (Sum.inl s), rfl⟩ = ⟨Sum.inr (Sum.inl s'), rfl⟩ := by
    have hrel := hα ⟨Sum.inr (Sum.inl s), rfl⟩
    rcases htarget : α ⟨Sum.inr (Sum.inl s), rfl⟩ with ⟨h | (t | σ), ht⟩
    · rw [htarget] at hrel; exact False.elim hrel
    · obtain rfl : t = s' := Sum.inr.inj ht; rfl
    · rw [htarget] at hrel; exact False.elim hrel
  let β : Unit ⊕ AuxPerm k s ≃ Unit ⊕ AuxPerm k s' :=
    (augAuxIncomingEquiv N hk ι s).trans (α.trans (augAuxIncomingEquiv N hk ι s').symm)
  have hβ_loop : β (Sum.inl ()) = Sum.inl () := by
    dsimp only [β, Equiv.trans_apply]
    rw [augAuxIncomingEquiv_loop, hl, ← augAuxIncomingEquiv_loop]
    exact (augAuxIncomingEquiv N hk ι s').symm_apply_apply (Sum.inl ())
  refine ⟨restrictPermEquiv β hβ_loop,
    apply_cast_of_eq U hl (hcons'.order_eq (hα _)) rfl ⟨0, Nat.zero_lt_one⟩,
    fun σ ↦ funext fun j ↦ ?_⟩
  have hφ : α (augAuxIncomingEquiv N hk ι s (Sum.inr σ)) =
      augAuxIncomingEquiv N hk ι s' (Sum.inr ((restrictPermEquiv β hβ_loop).toFun σ)) := by
    have hr := restrictPermEquiv_inr β hβ_loop σ; dsimp only [β, Equiv.trans_apply] at hr
    exact (augAuxIncomingEquiv N hk ι s').symm.injective (by simpa using hr)
  have hval := apply_cast_of_eq U hφ
    ((order_augAuxIncomingEquiv_inr N hk ι s σ).symm.trans (hcons'.order_eq (hα _)))
    (order_augAuxIncomingEquiv_inr N hk ι s' ((restrictPermEquiv β hβ_loop).toFun σ)).symm j
  rcases fin_two_eq_zero_or_one s with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one s' with rfl | rfl <;> exact hval

private theorem contDiff_extractAuxLoop (N : Hypernetwork V H) (hk : 1 ≤ k)
    (ι : Fin (k + 1) → V) (s : Fin 2)
    [Fintype ((N.partialAugmented hk ι).IncomingEdge (Sum.inr s))] :
    ContDiff ℝ ∞
      (fun p : (N.partialAugmented hk ι).ScalarInput (Sum.inr s) × ℝ ↦
        extractAuxLoop N hk ι s p.1) := by
  change ContDiff ℝ ∞ ((fun f : Fin 1 → ℝ ↦ f ⟨0, Nat.zero_lt_one⟩) ∘
    (fun U : (N.partialAugmented hk ι).ScalarInput (Sum.inr s) ↦ U ⟨Sum.inr (Sum.inl s), rfl⟩) ∘
    Prod.fst)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
    ((contDiff_apply ℝ (fun e : (N.partialAugmented hk ι).IncomingEdge (Sum.inr s) ↦
      Fin ((N.partialAugmented hk ι).order e.1) → ℝ) ⟨Sum.inr (Sum.inl s), rfl⟩).comp contDiff_fst)

/-- Joint `ContDiff ℝ ∞` smoothness of `augParamResponse N hk ι G F` whenever `G` is smooth on `N`
and `F` satisfies `ContDiff ℝ ∞`. -/
theorem isSmoothParamScalarResponse_augParamResponse [Fintype H] {N : Hypernetwork V H}
    (hk : 1 ≤ k) (ι : Fin (k + 1) → V) {G : N.ScalarParamResponseFamily}
    (hG : N.IsSmoothParamScalarResponse G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    (N.partialAugmented hk ι).IsSmoothParamScalarResponse (augParamResponse N hk ι G F) := by
  classical
  rw [isSmoothParamScalarResponse_iff]; rintro (v | s)
  · refine (hG.contDiff v).comp (ContDiff.prodMk (contDiff_pi.mpr fun h ↦ contDiff_pi.mpr fun i ↦
      (contDiff_apply ℝ (fun _ : Fin _ ↦ ℝ) i).comp ?_) contDiff_snd)
    exact (contDiff_apply ℝ (fun e : (N.partialAugmented hk ι).IncomingEdge (Sum.inl v) ↦
      Fin ((N.partialAugmented hk ι).order e.1) → ℝ) (augCoreIncomingEquiv N hk ι v h)).comp
      contDiff_fst
  · rcases fin_two_eq_zero_or_one s with rfl | rfl
    · refine hF.comp ((contDiff_extractAuxLoop N hk ι 0).prodMk
        (ContDiff.prodMk (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦
          (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).comp ?_) contDiff_snd))
      exact (contDiff_apply ℝ (fun e : (N.partialAugmented hk ι).IncomingEdge (Sum.inr 0) ↦
        Fin ((N.partialAugmented hk ι).order e.1) → ℝ)
        (augAuxZeroIncomingEquiv N hk ι (Sum.inr σ))).comp contDiff_fst
    · change ContDiff ℝ ∞ (fun p : (N.partialAugmented hk ι).ScalarInput (Sum.inr 1) × ℝ ↦
        evalOdd hk (fun X ↦ F (extractAuxLoop N hk ι 1 p.1, X, p.2)) (extractAuxOnePerm N hk ι p.1))
      simp_rw [evalOdd_def]
      refine hF.comp ((contDiff_extractAuxLoop N hk ι 1).prodMk
        (ContDiff.prodMk (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦
          (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).comp ?_) contDiff_snd))
      exact (contDiff_apply ℝ (fun e : (N.partialAugmented hk ι).IncomingEdge (Sum.inr 1) ↦
        Fin ((N.partialAugmented hk ι).order e.1) → ℝ)
        (augAuxOneIncomingEquiv N hk ι (Sum.inr (oddPermEquiv hk σ)))).comp contDiff_fst

/-- Smoothness of the non-parametric augmented response family `augScalarResponse N hk ι G F`. -/
theorem isSmoothScalarResponse_augScalarResponse [Fintype H] {N : Hypernetwork V H}
    (hk : 1 ≤ k) (ι : Fin (k + 1) → V) {G : N.ScalarResponseFamily}
    (hG : N.IsSmoothScalarResponse G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    (N.partialAugmented hk ι).IsSmoothScalarResponse (augScalarResponse N hk ι G F) := by
  classical
  exact (isSmoothParamScalarResponse_augParamResponse hk ι
    (isSmoothParamScalarResponse_iff.mpr fun v ↦ (hG.contDiff v).comp contDiff_fst)
    (hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).slice 0

/-- Restriction of a parametric response family `Φ` on `N.partialAugmented hk ι` to `N`. -/
def restrictCoreParamResponse {N : Hypernetwork V H} {hk : 1 ≤ k} {ι : Fin (k + 1) → V}
    (Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily) : N.ScalarParamResponseFamily :=
  fun v p ↦ Φ (Sum.inl v) (pushCoreInput N hk ι v p.1, p.2)

/-- Restriction of a parametric response family `Φ` on `N.partialAugmented hk ι` to $w_0$. -/
def restrictAuxParamResponse {N : Hypernetwork V H} {hk : 1 ≤ k} {ι : Fin (k + 1) → V}
    (Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily) :
    ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ :=
  fun q ↦ Φ (Sum.inr 0) (pushAuxZeroInput N hk ι q.1 q.2.1, q.2.2)

/-- Restriction of a non-parametric response family `Φ` on `N.partialAugmented hk ι` to `N`. -/
def restrictCoreResponse {N : Hypernetwork V H} {hk : 1 ≤ k} {ι : Fin (k + 1) → V}
    (Φ : (N.partialAugmented hk ι).ScalarResponseFamily) : N.ScalarResponseFamily :=
  fun v U₀ ↦ Φ (Sum.inl v) (pushCoreInput N hk ι v U₀)

/-- Restriction of a non-parametric response family `Φ` on `N.partialAugmented hk ι` to $w_0$. -/
def restrictAuxResponse {N : Hypernetwork V H} {hk : 1 ≤ k} {ι : Fin (k + 1) → V}
    (Φ : (N.partialAugmented hk ι).ScalarResponseFamily) :
    ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ :=
  fun q ↦ Φ (Sum.inr 0) (pushAuxZeroInput N hk ι q.1 q.2)

/-- Smoothness of `restrictCoreParamResponse Φ` on `N` when `Φ` is smooth on
`N.partialAugmented hk ι`. -/
theorem isSmoothParamScalarResponse_restrictCoreParamResponse [Fintype H] {N : Hypernetwork V H}
    {hk : 1 ≤ k} {ι : Fin (k + 1) → V}
    {Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily}
    (hΦ : (N.partialAugmented hk ι).IsSmoothParamScalarResponse Φ) :
    N.IsSmoothParamScalarResponse (restrictCoreParamResponse Φ) := by
  classical
  rw [isSmoothParamScalarResponse_iff]; intro v
  refine (hΦ.contDiff (Sum.inl v)).comp (ContDiff.prodMk ?_ contDiff_snd)
  rw [contDiff_pi]; rintro ⟨h | (s | σ), hh⟩
  · exact contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ (fun _ : Fin (N.order h) ↦ ℝ) i).comp
      ((contDiff_apply ℝ (fun e : N.IncomingEdge v ↦ Fin (N.order e.1) → ℝ)
        ⟨h, Sum.inl.inj hh⟩).comp contDiff_fst)
  · nomatch hh
  · nomatch hh

/-- Joint `ContDiff ℝ ∞` regularity of `restrictAuxParamResponse Φ` when `Φ` is smooth. -/
theorem contDiff_restrictAuxParamResponse [Fintype H] {N : Hypernetwork V H} {hk : 1 ≤ k}
    {ι : Fin (k + 1) → V} {Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily}
    (hΦ : (N.partialAugmented hk ι).IsSmoothParamScalarResponse Φ) :
    ContDiff ℝ ∞ (restrictAuxParamResponse Φ) := by
  classical
  refine (hΦ.contDiff (Sum.inr 0)).comp (ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_snd))
  rw [contDiff_pi]; rintro ⟨h | (s | σ), hh⟩
  · nomatch hh
  · exact contDiff_pi.mpr fun _ ↦ contDiff_fst
  · exact contDiff_pi.mpr fun j ↦ (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).comp
      ((contDiff_apply ℝ (fun _ : EvenPerm (k + 1) ↦ Fin k → ℝ)
        ⟨σ, permParity_eq_zero_iff.mp (Sum.inr.inj hh)⟩).comp (contDiff_fst.comp contDiff_snd))

section ConsistentAug
variable {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H} {ι : Fin (k + 1) → V}

/-- Bijection symmetry of `augParamResponse N hk ι G F` whenever `G` is symmetric on `N` and
`F (y, ·, lam)` is half-permutation-invariant for all `(y, lam)`. -/
theorem isParamScalarSymmetricResponse_augParamResponse (hcons : N.IsTypeConsistent vRel hRel)
    (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j)) {G : N.ScalarParamResponseFamily}
    (hG : N.IsParamScalarSymmetricResponse vRel hRel hcons G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF : ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam))) :
    (N.partialAugmented hk ι).IsParamScalarSymmetricResponse (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) (augParamResponse N hk ι G F) := by
  let hcons' := isTypeConsistent_partialAugmented hcons hk hι
  rw [isParamScalarSymmetricResponse_iff]; rintro (v | s) (w | s') huv
  · intro α hα U lam
    let α₀ : N.IncomingEdge v ≃ N.IncomingEdge w :=
      (augCoreIncomingEquiv N hk ι v).trans (α.trans (augCoreIncomingEquiv N hk ι w).symm)
    have hα₀_apply : ∀ h,
        α (augCoreIncomingEquiv N hk ι v h) = augCoreIncomingEquiv N hk ι w (α₀ h) :=
      fun h ↦ by simp [α₀]
    have hα₀ : ∀ h : N.IncomingEdge v, hRel h.1 (α₀ h).1 := fun h ↦ by
      have hrel := hα (augCoreIncomingEquiv N hk ι v h); rwa [hα₀_apply h] at hrel
    have hpull : extractCoreInput N hk ι v (pullbackScalarInput hcons' α hα U) =
        pullbackScalarInput hcons α₀ hα₀ (extractCoreInput N hk ι w U) :=
      funext fun h ↦ funext fun i ↦
        apply_cast_of_eq U (hα₀_apply h) (hcons'.order_eq (hα _)) (hcons.order_eq (hα₀ h)) i
    change G w (extractCoreInput N hk ι w U, lam) =
      G v (extractCoreInput N hk ι v (pullbackScalarInput hcons' α hα U), lam)
    rw [hpull]
    exact isParamScalarSymmetricResponse_iff.mp hG huv α₀ hα₀ (extractCoreInput N hk ι w U) lam
  · exact False.elim huv
  · exact False.elim huv
  · rcases fin_two_eq_zero_or_one s with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one s' with rfl | rfl <;> intro α hα U lam <;>
      rcases augAux_pullback hcons' _ _ α hα U with ⟨φ, hloop, hslice⟩
    · let π : Equiv.Perm (EvenPerm (k + 1)) := φ
      have hπ : extractAuxZeroPerm N hk ι (pullbackScalarInput hcons' α hα U) =
          extractAuxZeroPerm N hk ι U ∘ π := funext hslice
      change F (extractAuxLoop N hk ι 0 U, extractAuxZeroPerm N hk ι U, lam) =
        F (extractAuxLoop N hk ι 0 (pullbackScalarInput hcons' α hα U),
          extractAuxZeroPerm N hk ι (pullbackScalarInput hcons' α hα U), lam)
      rw [hloop, hπ, isHalfPermInvariant_iff.mp (hF _ lam) π (extractAuxZeroPerm N hk ι U)]
    · let φ' : EvenPerm (k + 1) ≃ OddPerm (k + 1) := φ
      have hφ' : extractAuxZeroPerm N hk ι (pullbackScalarInput hcons' α hα U) =
          extractAuxOnePerm N hk ι U ∘ φ' := funext hslice
      change evalOdd hk (fun X ↦ F (extractAuxLoop N hk ι 1 U, X, lam))
          (extractAuxOnePerm N hk ι U) =
        F (extractAuxLoop N hk ι 0 (pullbackScalarInput hcons' α hα U),
          extractAuxZeroPerm N hk ι (pullbackScalarInput hcons' α hα U), lam)
      rw [hloop, hφ']; exact evalOdd_eq_of_equiv hk (hF _ lam) (extractAuxOnePerm N hk ι U) φ'
    · let ψ : OddPerm (k + 1) ≃ EvenPerm (k + 1) := φ
      have hψ : extractAuxOnePerm N hk ι (pullbackScalarInput hcons' α hα U) =
          extractAuxZeroPerm N hk ι U ∘ ψ := funext hslice
      change F (extractAuxLoop N hk ι 0 U, extractAuxZeroPerm N hk ι U, lam) =
        evalOdd hk (fun X ↦ F (extractAuxLoop N hk ι 1 (pullbackScalarInput hcons' α hα U),
          X, lam)) (extractAuxOnePerm N hk ι (pullbackScalarInput hcons' α hα U))
      rw [hloop, hψ, evalOdd_eq_of_equiv hk (hF _ lam) (extractAuxZeroPerm N hk ι U ∘ ψ) ψ.symm]
      have hcomp : (extractAuxZeroPerm N hk ι U ∘ ψ) ∘ ψ.symm = extractAuxZeroPerm N hk ι U := by
        ext σ; simp
      rw [hcomp]
    · let ρ : Equiv.Perm (OddPerm (k + 1)) := φ
      have hρ : extractAuxOnePerm N hk ι (pullbackScalarInput hcons' α hα U) =
          extractAuxOnePerm N hk ι U ∘ ρ := funext hslice
      change evalOdd hk (fun X ↦ F (extractAuxLoop N hk ι 1 U, X, lam))
          (extractAuxOnePerm N hk ι U) =
        evalOdd hk (fun X ↦ F (extractAuxLoop N hk ι 1 (pullbackScalarInput hcons' α hα U),
          X, lam)) (extractAuxOnePerm N hk ι (pullbackScalarInput hcons' α hα U))
      rw [hloop, hρ, evalOdd_eq_of_equiv hk (hF _ lam)
        (extractAuxOnePerm N hk ι U ∘ ρ) ((oddPermEquiv hk).trans ρ.symm), evalOdd_def]
      have hcomp : (extractAuxOnePerm N hk ι U ∘ ρ) ∘ ((oddPermEquiv hk).trans ρ.symm) =
          extractAuxOnePerm N hk ι U ∘ oddPermEquiv hk := by ext σ; simp
      rw [hcomp]

/-- Non-parametric specialization of `isParamScalarSymmetricResponse_augParamResponse`. -/
theorem isScalarSymmetricResponse_augScalarResponse (hcons : N.IsTypeConsistent vRel hRel)
    (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j)) {G : N.ScalarResponseFamily}
    (hG : N.IsScalarSymmetricResponse vRel hRel hcons G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ}
    (hF : ∀ y : ℝ, IsHalfPermInvariant (fun X ↦ F (y, X))) :
    (N.partialAugmented hk ι).IsScalarSymmetricResponse (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) (augScalarResponse N hk ι G F) :=
  isParamScalarSymmetricResponse_augParamResponse hcons hk hι
    (G := fun v p ↦ G v p.1) (fun _ ↦ hG) (F := fun q ↦ F (q.1, q.2.1)) (fun y _ ↦ hF y) 0

/-- `augParamScalarField N hk ι G F` is an admissible parametric scalar vector field on
`N.partialAugmented hk ι`. -/
theorem isAdmissibleParamScalarField_augParamScalarField [Fintype H]
    (hcons : N.IsTypeConsistent vRel hRel) (hk : 1 ≤ k)
    (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j)) {G : N.ScalarParamResponseFamily}
    (hG_sym : N.IsParamScalarSymmetricResponse vRel hRel hcons G)
    (hG_smooth : N.IsSmoothParamScalarResponse G)
    {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ}
    (hF_sym : ∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam)))
    (hF_smooth : ContDiff ℝ ∞ F) :
    (N.partialAugmented hk ι).IsAdmissibleParamScalarField (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) (augParamScalarField N hk ι G F) :=
  ⟨augParamResponse N hk ι G F,
    isParamScalarSymmetricResponse_augParamResponse hcons hk hι hG_sym hF_sym,
    isSmoothParamScalarResponse_augParamResponse hk ι hG_smooth hF_smooth, rfl⟩

/-- `augScalarField N hk ι G F` is an admissible scalar vector field on
`N.partialAugmented hk ι`. -/
theorem isAdmissibleScalarField_augScalarField [Fintype H] (hcons : N.IsTypeConsistent vRel hRel)
    (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j)) {G : N.ScalarResponseFamily}
    (hG_sym : N.IsScalarSymmetricResponse vRel hRel hcons G)
    (hG_smooth : N.IsSmoothScalarResponse G) {F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ}
    (hF_sym : ∀ y : ℝ, IsHalfPermInvariant (fun X ↦ F (y, X)))
    (hF_smooth : ContDiff ℝ ∞ F) :
    (N.partialAugmented hk ι).IsAdmissibleScalarField (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) (augScalarField N hk ι G F) :=
  ⟨augScalarResponse N hk ι G F,
    isScalarSymmetricResponse_augScalarResponse hcons hk hι hG_sym hF_sym,
    isSmoothScalarResponse_augScalarResponse hk ι hG_smooth hF_smooth, rfl⟩

/-- Symmetry of `restrictCoreParamResponse Φ` on `N` when `Φ` is symmetric on
`N.partialAugmented hk ι`. -/
theorem isParamScalarSymmetricResponse_restrictCoreParamResponse
    (hcons : N.IsTypeConsistent vRel hRel) (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j))
    {Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily}
    (hΦ : (N.partialAugmented hk ι).IsParamScalarSymmetricResponse (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) Φ) :
    N.IsParamScalarSymmetricResponse vRel hRel hcons (restrictCoreParamResponse Φ) := by
  let hcons' := isTypeConsistent_partialAugmented hcons hk hι
  rw [isParamScalarSymmetricResponse_iff]; intro v w hvw α hα U₀ lam
  let α' : (N.partialAugmented hk ι).IncomingEdge (Sum.inl v) ≃
      (N.partialAugmented hk ι).IncomingEdge (Sum.inl w) :=
    (augCoreIncomingEquiv N hk ι v).symm.trans (α.trans (augCoreIncomingEquiv N hk ι w))
  have hα' : ∀ e, augHRel hRel e.1 (α' e).1 := fun e ↦ by
    obtain ⟨h, rfl⟩ := (augCoreIncomingEquiv N hk ι v).surjective e; exact hα h
  have hpull : pullbackScalarInput hcons' α' hα' (pushCoreInput N hk ι w U₀) =
      pushCoreInput N hk ι v (pullbackScalarInput hcons α hα U₀) := by
    funext e i; rcases e with ⟨h | (s | σ), hh⟩
    · rfl
    · nomatch hh
    · nomatch hh
  change Φ (Sum.inl w) (pushCoreInput N hk ι w U₀, lam) =
    Φ (Sum.inl v) (pushCoreInput N hk ι v (pullbackScalarInput hcons α hα U₀), lam)
  rw [← hpull]
  exact isParamScalarSymmetricResponse_iff.mp hΦ hvw α' hα' (pushCoreInput N hk ι w U₀) lam

/-- Half-permutation invariance of `restrictAuxParamResponse Φ` when `Φ` is symmetric on
`N.partialAugmented hk ι`. -/
theorem isHalfPermInvariant_restrictAuxParamResponse (hcons : N.IsTypeConsistent vRel hRel)
    (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j))
    {Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily}
    (hΦ : (N.partialAugmented hk ι).IsParamScalarSymmetricResponse (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) Φ) (y₀ : ℝ) (lam : ℝ) :
    IsHalfPermInvariant (fun X ↦ restrictAuxParamResponse Φ (y₀, X, lam)) := by
  let hcons' := isTypeConsistent_partialAugmented hcons hk hι
  rw [isHalfPermInvariant_iff]; intro π X
  let α' : (N.partialAugmented hk ι).IncomingEdge (Sum.inr 0) ≃
      (N.partialAugmented hk ι).IncomingEdge (Sum.inr 0) :=
    (augAuxZeroIncomingEquiv N hk ι).symm.trans
      ((Equiv.sumCongr (Equiv.refl Unit) π).trans (augAuxZeroIncomingEquiv N hk ι))
  have hα' : ∀ e, augHRel hRel e.1 (α' e).1 := fun e ↦ by
    obtain ⟨u | σ, rfl⟩ := (augAuxZeroIncomingEquiv N hk ι).surjective e
    · cases u; simp [α']
    · simp [α']
  have hpull : pullbackScalarInput hcons' α' hα' (pushAuxZeroInput N hk ι y₀ X) =
      pushAuxZeroInput N hk ι y₀ (X ∘ π) := by
    funext e i; rcases e with ⟨h | (s | σ), hh⟩
    · nomatch hh
    · obtain rfl : s = 0 := Sum.inr.inj hh; rfl
    · rfl
  change Φ (Sum.inr 0) (pushAuxZeroInput N hk ι y₀ (X ∘ π), lam) =
    Φ (Sum.inr 0) (pushAuxZeroInput N hk ι y₀ X, lam)
  rw [← hpull]
  exact (isParamScalarSymmetricResponse_iff.mp hΦ (augVRel_inr_inr vRel 0 0) α' hα'
    (pushAuxZeroInput N hk ι y₀ X) lam).symm

/-- Converse classification of symmetric parametric response families on `N.partialAugmented hk ι`:
every symmetric `Φ` equals
`augParamResponse N hk ι (restrictCoreParamResponse Φ) (restrictAuxParamResponse Φ)`. -/
theorem eq_augParamResponse_of_isParamScalarSymmetricResponse (hcons : N.IsTypeConsistent vRel hRel)
    (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j))
    {Φ : (N.partialAugmented hk ι).ScalarParamResponseFamily}
    (hΦ : (N.partialAugmented hk ι).IsParamScalarSymmetricResponse (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) Φ) :
    Φ = augParamResponse N hk ι (restrictCoreParamResponse Φ) (restrictAuxParamResponse Φ) := by
  let hcons' := isTypeConsistent_partialAugmented hcons hk hι
  funext u; rcases u with v | s
  · funext ⟨U, lam⟩
    change Φ (Sum.inl v) (U, lam) =
      Φ (Sum.inl v) (pushCoreInput N hk ι v (extractCoreInput N hk ι v U), lam)
    rw [pushCoreInput_extractCoreInput]
  · rcases fin_two_eq_zero_or_one s with rfl | rfl <;> funext ⟨U, lam⟩
    · change Φ (Sum.inr 0) (U, lam) = Φ (Sum.inr 0)
        (pushAuxZeroInput N hk ι (extractAuxLoop N hk ι 0 U) (extractAuxZeroPerm N hk ι U), lam)
      rw [pushAuxZeroInput_extract]
    · have hpull : pullbackScalarInput hcons' (augAuxZeroToOneEquiv N hk ι)
          (augHRel_augAuxZeroToOneEquiv N hRel hk ι) U = pushAuxZeroInput N hk ι
          (extractAuxLoop N hk ι 1 U) (extractAuxOnePerm N hk ι U ∘ oddPermEquiv hk) := by
        funext e i; rcases e with ⟨h | (s | σ), hh⟩
        · nomatch hh
        · obtain rfl : s = 0 := Sum.inr.inj hh
          rcases i with ⟨_ | n, hi⟩
          · rfl
          · change n + 1 < 1 at hi; omega
        · rfl
      change Φ (Sum.inr 1) (U, lam) = evalOdd hk (fun X ↦
        restrictAuxParamResponse Φ (extractAuxLoop N hk ι 1 U, X, lam)) (extractAuxOnePerm N hk ι U)
      rw [evalOdd_def]
      change Φ (Sum.inr 1) (U, lam) = Φ (Sum.inr 0) (pushAuxZeroInput N hk ι
        (extractAuxLoop N hk ι 1 U) (extractAuxOnePerm N hk ι U ∘ oddPermEquiv hk), lam)
      rw [← hpull]
      exact isParamScalarSymmetricResponse_iff.mp hΦ (augVRel_inr_inr vRel 0 1)
        (augAuxZeroToOneEquiv N hk ι) (augHRel_augAuxZeroToOneEquiv N hRel hk ι) U lam

/-- Complete characterization of admissible parametric scalar vector fields on
`N.partialAugmented hk ι`. -/
theorem exists_eq_augParamScalarField_of_isAdmissibleParamScalarField [Fintype H]
    (hcons : N.IsTypeConsistent vRel hRel) (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j))
    {f : (AugNode V → ℝ) → ℝ → (AugNode V → ℝ)} :
    (N.partialAugmented hk ι).IsAdmissibleParamScalarField (augVRel vRel) (augHRel hRel)
        (isTypeConsistent_partialAugmented hcons hk hι) f ↔
      ∃ (G : N.ScalarParamResponseFamily) (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) × ℝ → ℝ),
        N.IsParamScalarSymmetricResponse vRel hRel hcons G ∧ N.IsSmoothParamScalarResponse G ∧
          (∀ (y : ℝ) (lam : ℝ), IsHalfPermInvariant (fun X ↦ F (y, X, lam))) ∧
          ContDiff ℝ ∞ F ∧ f = augParamScalarField N hk ι G F := by
  constructor
  · rintro ⟨Φ, hsym, hsmooth, rfl⟩
    refine ⟨restrictCoreParamResponse Φ, restrictAuxParamResponse Φ,
      isParamScalarSymmetricResponse_restrictCoreParamResponse hcons hk hι hsym,
      isSmoothParamScalarResponse_restrictCoreParamResponse hsmooth,
      isHalfPermInvariant_restrictAuxParamResponse hcons hk hι hsym,
      contDiff_restrictAuxParamResponse hsmooth, ?_⟩
    ext z lam u
    exact congr_fun
      (congr_fun (eq_augParamResponse_of_isParamScalarSymmetricResponse hcons hk hι hsym) u)
      (_, lam)
  · rintro ⟨G, F, hG_sym, hG_smooth, hF_sym, hF_smooth, rfl⟩
    exact isAdmissibleParamScalarField_augParamScalarField hcons hk hι
      hG_sym hG_smooth hF_sym hF_smooth

/-- Converse classification of non-parametric symmetric scalar response families on
`N.partialAugmented hk ι`. -/
theorem eq_augScalarResponse_of_isScalarSymmetricResponse (hcons : N.IsTypeConsistent vRel hRel)
    (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j))
    {Φ : (N.partialAugmented hk ι).ScalarResponseFamily}
    (hΦ : (N.partialAugmented hk ι).IsScalarSymmetricResponse (augVRel vRel) (augHRel hRel)
      (isTypeConsistent_partialAugmented hcons hk hι) Φ) :
    N.IsScalarSymmetricResponse vRel hRel hcons (restrictCoreResponse Φ) ∧
      (∀ y : ℝ, IsHalfPermInvariant (fun X ↦ restrictAuxResponse Φ (y, X))) ∧
      Φ = augScalarResponse N hk ι (restrictCoreResponse Φ) (restrictAuxResponse Φ) := by
  let Φ' : (N.partialAugmented hk ι).ScalarParamResponseFamily := fun u p ↦ Φ u p.1
  have hΦ' : (N.partialAugmented hk ι).IsParamScalarSymmetricResponse
      (augVRel vRel) (augHRel hRel) (isTypeConsistent_partialAugmented hcons hk hι) Φ' :=
    fun _ ↦ hΦ
  refine ⟨isParamScalarSymmetricResponse_restrictCoreParamResponse hcons hk hι hΦ' 0,
    fun y ↦ isHalfPermInvariant_restrictAuxParamResponse hcons hk hι hΦ' y 0, ?_⟩
  funext u U
  exact congr_fun
    (congr_fun (eq_augParamResponse_of_isParamScalarSymmetricResponse hcons hk hι hΦ') u) (U, 0)

/-- Complete characterization of non-parametric admissible scalar vector fields on
`N.partialAugmented hk ι`. -/
theorem exists_eq_augScalarField_of_isAdmissibleScalarField [Fintype H]
    (hcons : N.IsTypeConsistent vRel hRel) (hk : 1 ≤ k) (hι : ∀ i j : Fin (k + 1), vRel (ι i) (ι j))
    {f : (AugNode V → ℝ) → (AugNode V → ℝ)} :
    (N.partialAugmented hk ι).IsAdmissibleScalarField (augVRel vRel) (augHRel hRel)
        (isTypeConsistent_partialAugmented hcons hk hι) f ↔
      ∃ (G : N.ScalarResponseFamily) (F : ℝ × (EvenPerm (k + 1) → Fin k → ℝ) → ℝ),
        N.IsScalarSymmetricResponse vRel hRel hcons G ∧ N.IsSmoothScalarResponse G ∧
          (∀ y : ℝ, IsHalfPermInvariant (fun X ↦ F (y, X))) ∧
          ContDiff ℝ ∞ F ∧ f = augScalarField N hk ι G F := by
  classical
  constructor
  · rintro ⟨Φ, hsym, hsmooth, rfl⟩
    rcases eq_augScalarResponse_of_isScalarSymmetricResponse hcons hk hι hsym with
      ⟨hG_sym, hF_sym, hΦ_eq⟩
    have hsmooth' : (N.partialAugmented hk ι).IsSmoothParamScalarResponse (fun u p ↦ Φ u p.1) :=
      isSmoothParamScalarResponse_iff.mpr fun u ↦ (hsmooth.contDiff u).comp contDiff_fst
    refine ⟨restrictCoreResponse Φ, restrictAuxResponse Φ, hG_sym,
      (isSmoothParamScalarResponse_restrictCoreParamResponse hsmooth').slice 0, hF_sym,
      (contDiff_restrictAuxParamResponse hsmooth').comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ))))), ?_⟩
    ext z u; exact congr_fun (congr_fun hΦ_eq u) _
  · rintro ⟨G, F, hG_sym, hG_smooth, hF_sym, hF_smooth, rfl⟩
    exact isAdmissibleScalarField_augScalarField hcons hk hι hG_sym hG_smooth hF_sym hF_smooth

end ConsistentAug
end AugmentedDynamics
end Papers.arxiv_2311_17186.Hypernetwork
