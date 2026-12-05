module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Flat
public import Mathlib.Basic.Sign.Basic

/-!
# Signed Sets, Oriented Matroid Circuit Axioms, and Modular Elimination

This module formalizes signed subsets (`SignedSet α`), the signed circuit axioms `(OC0)–(OC3)` and
strong elimination `(OC3')` from Björner–Las Vergnas–Sturmfels–White–Ziegler, their equivalence on
finite-support families, bundled oriented matroids (`OrientedMatroid α`) with their underlying
matroid, and the uniqueness and sufficiency of modular-pair elimination `(OC3)` for circuit
signatures of a finite matroid.

## Main declarations

- `Papers.«arxiv-2303.06668».SignedSet`, `Papers.«arxiv-2303.06668».SignedSet.posSupport`,
  `Papers.«arxiv-2303.06668».SignedSet.negSupport`, `Papers.«arxiv-2303.06668».SignedSet.support`:
  signed subsets `X : α → SignType` with positive, negative, and total supports `X⁺, X⁻, X̲`.
- `Papers.«arxiv-2303.06668».IsSignedCircuitFamily`,
  `Papers.«arxiv-2303.06668».SatisfiesStrongElim`,
  `Papers.«arxiv-2303.06668».isSignedCircuitFamily_iff_strongElim`:
  signed circuit axioms `(OC0)–(OC3)`, strong elimination `(OC3')`, and their equivalence.
- `Papers.«arxiv-2303.06668».OrientedMatroid`,
  `Papers.«arxiv-2303.06668».OrientedMatroid.underlyingMatroid`:
  oriented matroids on a finite ground set and their canonical underlying matroids.
- `Papers.«arxiv-2303.06668».IsCircuitSignature`,
  `Papers.«arxiv-2303.06668».IsModularCircuitPair`,
  `Papers.«arxiv-2303.06668».SatisfiesModularElim`,
  `Papers.«arxiv-2303.06668».existsUnique_circuit_of_modularCircuitPair`,
  `Papers.«arxiv-2303.06668».modularElim_unique`,
  `Papers.«arxiv-2303.06668».isSignedCircuitFamily_of_satisfiesModularElim`:
  circuit signatures, uniqueness of modular elimination, and sufficiency of modular elimination.

## Source correspondence

In `matroidci.tex`:

- Section 3 (lines 221–233): `SignedSet`, `IsSignedCircuitFamily`, `SatisfiesStrongElim`,
  `isSignedCircuitFamily_iff_strongElim`, `OrientedMatroid`, `OrientedMatroid.underlyingMatroid`,
  `IsCircuitSignature`, `IsModularCircuitPair`, `SatisfiesModularElim`,
  `existsUnique_circuit_of_modularCircuitPair`, `modularElim_unique`,
  `isSignedCircuitFamily_of_satisfiesModularElim`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2303_06668

/-! ### 1. Signed Subsets -/

section SignedSets

variable {α : Type*}

/-- A signed subset `X : α → SignType` of a ground type `α`. -/
@[ext]
structure SignedSet (α : Type*) where
  /-- Underlying sign assignment `X(e) ∈ {-1, 0, 1}`. -/
  toFun : α → SignType

instance : CoeFun (SignedSet α) (fun _ ↦ α → SignType) where coe := SignedSet.toFun

@[simp] theorem SignedSet.coe_mk (f : α → SignType) :
    ((⟨f⟩ : SignedSet α) : α → SignType) = f := by rfl

instance : Zero (SignedSet α) where zero := ⟨fun _ ↦ 0⟩

@[simp] theorem SignedSet.zero_apply (x : α) : (0 : SignedSet α) x = 0 := by rfl

instance : Neg (SignedSet α) where neg X := ⟨fun x ↦ -X x⟩

@[simp] theorem SignedSet.neg_apply (X : SignedSet α) (x : α) : (-X) x = -X x := by rfl

instance : InvolutiveNeg (SignedSet α) where neg_neg X := by ext x; simp

/-- Positive support `X⁺ := X⁻¹(1)` of a signed subset `X`. -/
def SignedSet.posSupport (X : SignedSet α) : Set α := {x | X x = 1}

/-- Negative support `X⁻ := X⁻¹(-1)` of a signed subset `X`. -/
def SignedSet.negSupport (X : SignedSet α) : Set α := {x | X x = -1}

/-- Total support `X̲ := X⁺ ∪ X⁻` of a signed subset `X`. -/
def SignedSet.support (X : SignedSet α) : Set α := {x | X x ≠ 0}

@[simp] theorem SignedSet.mem_posSupport_iff {X : SignedSet α} {x : α} :
    x ∈ X.posSupport ↔ X x = 1 := by rfl

@[simp] theorem SignedSet.mem_negSupport_iff {X : SignedSet α} {x : α} :
    x ∈ X.negSupport ↔ X x = -1 := by rfl

@[simp] theorem SignedSet.mem_support_iff {X : SignedSet α} {x : α} :
    x ∈ X.support ↔ X x ≠ 0 := by rfl

@[simp] lemma SignedSet.posSupport_zero : (0 : SignedSet α).posSupport = ∅ := by ext x; simp
@[simp] lemma SignedSet.negSupport_zero : (0 : SignedSet α).negSupport = ∅ := by ext x; simp
@[simp] lemma SignedSet.support_zero : (0 : SignedSet α).support = ∅ := by ext x; simp

@[simp] lemma SignedSet.posSupport_neg (X : SignedSet α) : (-X).posSupport = X.negSupport := by
  ext x; simp only [mem_posSupport_iff, neg_apply, mem_negSupport_iff]; cases X x <;> decide

@[simp] lemma SignedSet.negSupport_neg (X : SignedSet α) : (-X).negSupport = X.posSupport := by
  ext x; simp only [mem_negSupport_iff, neg_apply, mem_posSupport_iff]; cases X x <;> decide

@[simp] lemma SignedSet.support_neg (X : SignedSet α) : (-X).support = X.support := by
  ext x; simp only [mem_support_iff, neg_apply]; cases X x <;> decide

lemma SignedSet.support_eq_posSupport_union_negSupport (X : SignedSet α) :
    X.support = X.posSupport ∪ X.negSupport := by
  ext x; simp only [mem_support_iff, mem_union, mem_posSupport_iff, mem_negSupport_iff]
  cases X x <;> decide

lemma SignedSet.disjoint_posSupport_negSupport (X : SignedSet α) :
    Disjoint X.posSupport X.negSupport :=
  disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [mem_posSupport_iff] at hx1; rw [mem_negSupport_iff, hx1] at hx2; cases hx2

lemma SignedSet.support_eq_empty_iff (X : SignedSet α) : X.support = ∅ ↔ X = 0 :=
  ⟨fun h ↦ SignedSet.ext (funext fun x ↦ by_contra fun hx ↦ notMem_empty x (h ▸ hx)),
   fun h ↦ h ▸ SignedSet.support_zero⟩

lemma SignedSet.ext_of_support_subset {X Y : SignedSet α} {S : Set α}
    (hX : X.support ⊆ S) (hY : Y.support ⊆ S) (h : ∀ x ∈ S, X x = Y x) : X = Y := by
  ext x; by_cases hx : x ∈ S
  · exact h x hx
  · rw [by_contra fun hne ↦ hx (hX hne), by_contra fun hne ↦ hx (hY hne)]

end SignedSets

/-! ### 2. Signed Circuit Axioms `(OC0)–(OC3)` and Strong Elimination `(OC3')` -/

section CircuitAxioms

variable {α : Type*}

/-- The signed circuit axioms `(OC0)–(OC3)` for a collection `𝒞` of signed subsets. -/
def IsSignedCircuitFamily (𝒞 : Set (SignedSet α)) : Prop :=
  (∀ X ∈ 𝒞, X.support.Nonempty) ∧
  (∀ X ∈ 𝒞, -X ∈ 𝒞) ∧
  (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support ⊆ Y.support → X = Y ∨ X = -Y) ∧
  (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ≠ -Y → ∀ e ∈ X.posSupport ∩ Y.negSupport,
    ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
      Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e})

theorem isSignedCircuitFamily_def (𝒞 : Set (SignedSet α)) :
    IsSignedCircuitFamily 𝒞 =
      ((∀ X ∈ 𝒞, X.support.Nonempty) ∧ (∀ X ∈ 𝒞, -X ∈ 𝒞) ∧
       (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support ⊆ Y.support → X = Y ∨ X = -Y) ∧
       (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ≠ -Y → ∀ e ∈ X.posSupport ∩ Y.negSupport,
         ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
           Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e})) := by rfl

/-- The strong elimination axiom `(OC3')` for a collection `𝒞` of signed subsets. -/
def SatisfiesStrongElim (𝒞 : Set (SignedSet α)) : Prop :=
  ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, ∀ e ∈ X.posSupport ∩ Y.negSupport,
    ∀ f ∈ (X.posSupport \ Y.negSupport) ∪ (X.negSupport \ Y.posSupport),
      ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
        Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e} ∧ f ∈ Z.support

theorem satisfiesStrongElim_def (𝒞 : Set (SignedSet α)) :
    SatisfiesStrongElim 𝒞 =
      (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, ∀ e ∈ X.posSupport ∩ Y.negSupport,
        ∀ f ∈ (X.posSupport \ Y.negSupport) ∪ (X.negSupport \ Y.posSupport),
          ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
            Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e} ∧ f ∈ Z.support) := by rfl

private lemma exists_strongElim_target_of_ne_neg {𝒞 : Set (SignedSet α)}
    (hoc2 : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support ⊆ Y.support → X = Y ∨ X = -Y)
    {X Y : SignedSet α} (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞) (hne : X ≠ -Y)
    {e : α} (he : e ∈ X.posSupport ∩ Y.negSupport) :
    ∃ f, f ∈ (X.posSupport \ Y.negSupport) ∪ (X.negSupport \ Y.posSupport) := by
  by_contra! hall
  have hsub : X.support ⊆ Y.support := fun z hz ↦ by
    rw [SignedSet.support_eq_posSupport_union_negSupport] at hz ⊢
    exact hz.elim (fun hp ↦ Or.inr (by_contra fun hn ↦ hall z (Or.inl ⟨hp, hn⟩)))
      (fun hn ↦ Or.inl (by_contra fun hp ↦ hall z (Or.inr ⟨hn, hp⟩)))
  rcases hoc2 X hX Y hY hsub with rfl | hneg
  · exact (SignedSet.disjoint_posSupport_negSupport X).le_bot he
  · exact hne hneg

/-- Strong elimination `(OC3')` implies weak elimination `(OC3)` whenever `(OC0)–(OC2)` hold. -/
theorem isSignedCircuitFamily_of_strongElim {𝒞 : Set (SignedSet α)}
    (hoc0 : ∀ X ∈ 𝒞, X.support.Nonempty) (hoc1 : ∀ X ∈ 𝒞, -X ∈ 𝒞)
    (hoc2 : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support ⊆ Y.support → X = Y ∨ X = -Y)
    (hoc3' : SatisfiesStrongElim 𝒞) : IsSignedCircuitFamily 𝒞 := by
  refine ⟨hoc0, hoc1, hoc2, fun X hX Y hY hne e he ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_strongElim_target_of_ne_neg hoc2 hX hY hne he
  obtain ⟨Z, hZ, hZp, hZn, _⟩ := hoc3' X hX Y hY e he f hf
  exact ⟨Z, hZ, hZp, hZn⟩

private lemma support_subset_of_pos_neg_subset {X Y Z : SignedSet α} {e : α}
    (hZp : Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e})
    (hZn : Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e}) :
    Z.support ⊆ (X.support ∪ Y.support) \ {e} := fun z hz ↦ by
  rcases SignedSet.support_eq_posSupport_union_negSupport Z ▸ hz with hp | hn
  · exact ⟨(hZp hp).1.elim (fun h ↦ Or.inl (by simp [SignedSet.mem_posSupport_iff.mp h]))
      (fun h ↦ Or.inr (by simp [SignedSet.mem_posSupport_iff.mp h])), (hZp hp).2⟩
  · exact ⟨(hZn hn).1.elim (fun h ↦ Or.inl (by simp [SignedSet.mem_negSupport_iff.mp h]))
      (fun h ↦ Or.inr (by simp [SignedSet.mem_negSupport_iff.mp h])), (hZn hn).2⟩

/-- A circuit signature of a matroid `M` consists of two opposite signed subsets `±X` supported
on `C` for each circuit `C` of `M`. -/
def IsCircuitSignature (M : Matroid α) (𝒞 : Set (SignedSet α)) : Prop :=
  (∀ X ∈ 𝒞, M.IsCircuit X.support ∧ -X ∈ 𝒞) ∧
  (∀ C, M.IsCircuit C → ∃ X ∈ 𝒞, X.support = C) ∧
  (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support = Y.support → X = Y ∨ X = -Y)

theorem isCircuitSignature_def (M : Matroid α) (𝒞 : Set (SignedSet α)) :
    IsCircuitSignature M 𝒞 =
      ((∀ X ∈ 𝒞, M.IsCircuit X.support ∧ -X ∈ 𝒞) ∧
       (∀ C, M.IsCircuit C → ∃ X ∈ 𝒞, X.support = C) ∧
       (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support = Y.support → X = Y ∨ X = -Y)) := by rfl

/-- A pair of circuits `(C₁, C₂)` of `M` is modular if `r(C₁) + r(C₂) = r(C₁ ∪ C₂) + r(C₁ ∩ C₂)`. -/
def IsModularCircuitPair (M : Matroid α) (C₁ C₂ : Set α) : Prop :=
  M.rk C₁ + M.rk C₂ = M.rk (C₁ ∪ C₂) + M.rk (C₁ ∩ C₂)

theorem isModularCircuitPair_def (M : Matroid α) (C₁ C₂ : Set α) :
    IsModularCircuitPair M C₁ C₂ =
      (M.rk C₁ + M.rk C₂ = M.rk (C₁ ∪ C₂) + M.rk (C₁ ∩ C₂)) := by rfl

/-- Modular-pair elimination: `(OC3)` restricted to pairs `X, Y ∈ 𝒞` whose supports form a
modular pair in `M`. -/
def SatisfiesModularElim (M : Matroid α) (𝒞 : Set (SignedSet α)) : Prop :=
  ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ≠ -Y → IsModularCircuitPair M X.support Y.support →
    ∀ e ∈ X.posSupport ∩ Y.negSupport,
      ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
        Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e}

theorem satisfiesModularElim_def (M : Matroid α) (𝒞 : Set (SignedSet α)) :
    SatisfiesModularElim M 𝒞 =
      (∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ≠ -Y → IsModularCircuitPair M X.support Y.support →
        ∀ e ∈ X.posSupport ∩ Y.negSupport,
          ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
            Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e}) := by rfl

end CircuitAxioms

/-! ### 3. Oriented Matroids and Underlying Matroids -/

section OrientedMatroid

variable {α : Type*}

/-- An oriented matroid on a finite ground set `ground : Set α`, presented by its family
`circuits : Set (SignedSet α)` of signed circuits satisfying `(OC0)–(OC3)`. -/
@[ext]
structure OrientedMatroid (α : Type*) where
  /-- The finite ground set `E`. -/
  ground : Set α
  /-- Finiteness of `ground`. -/
  ground_finite : ground.Finite
  /-- The collection `𝒞` of signed circuits. -/
  circuits : Set (SignedSet α)
  /-- Every signed circuit is supported in `ground`. -/
  support_subset_ground : ∀ X ∈ circuits, X.support ⊆ ground
  /-- The signed circuit axioms `(OC0)–(OC3)`. -/
  isSignedCircuitFamily : IsSignedCircuitFamily circuits

namespace OrientedMatroid

lemma support_finite (ℳ : OrientedMatroid α) {X : SignedSet α} (hX : X ∈ ℳ.circuits) :
    X.support.Finite := ℳ.ground_finite.subset (ℳ.support_subset_ground X hX)

private lemma unsigned_circuit_elim (ℳ : OrientedMatroid α) {X Y : SignedSet α}
    (hX : X ∈ ℳ.circuits) (hY : Y ∈ ℳ.circuits) (hne : X.support ≠ Y.support)
    {e : α} (heX : e ∈ X.support) (heY : e ∈ Y.support) :
    ∃ Z ∈ ℳ.circuits, Z.support ⊆ (X.support ∪ Y.support) \ {e} := by
  obtain ⟨_, hoc1, _, hoc3⟩ := ℳ.isSignedCircuitFamily
  obtain ⟨X₁, hX₁, hX₁s, heX₁⟩ : ∃ X₁ ∈ ℳ.circuits, X₁.support = X.support ∧ e ∈ X₁.posSupport :=
    (SignedSet.support_eq_posSupport_union_negSupport X ▸ heX).elim (fun hp ↦ ⟨X, hX, rfl, hp⟩)
      (fun hn ↦ ⟨-X, hoc1 X hX, SignedSet.support_neg X, by simpa using hn⟩)
  obtain ⟨Y₁, hY₁, hY₁s, heY₁⟩ : ∃ Y₁ ∈ ℳ.circuits, Y₁.support = Y.support ∧ e ∈ Y₁.negSupport :=
    (SignedSet.support_eq_posSupport_union_negSupport Y ▸ heY).elim
      (fun hp ↦ ⟨-Y, hoc1 Y hY, SignedSet.support_neg Y, by simpa using hp⟩)
      (fun hn ↦ ⟨Y, hY, rfl, hn⟩)
  obtain ⟨Z, hZ, hZp, hZn⟩ := hoc3 X₁ hX₁ Y₁ hY₁
    (by rintro rfl; exact hne (by simpa [hX₁s, hY₁s] using SignedSet.support_neg Y₁)) e
    ⟨heX₁, heY₁⟩
  exact ⟨Z, hZ, (support_subset_of_pos_neg_subset hZp hZn).trans (by rw [hX₁s, hY₁s])⟩

private lemma underlying_indep_aug (ℳ : OrientedMatroid α) {I J : Set α}
    (hI : I ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ I)
    (hJ : J ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ (insert e I ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ insert e I) := by
  have hIfin : I.Finite := ℳ.ground_finite.subset hI.1
  have hIJfin : (I ∪ J).Finite := hIfin.union (ℳ.ground_finite.subset hJ.1)
  suffices hstep : ∀ (k : ℕ) (K : Set α), K ⊆ I ∪ J → K.ncard = J.ncard →
      (∀ X ∈ ℳ.circuits, ¬ X.support ⊆ K) → (K \ I).ncard = k →
      ∃ e ∈ J, e ∉ I ∧ (insert e I ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ insert e I) from
    hstep _ J subset_union_right rfl hJ.2 rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro K hKIJ hKcard hKind hk
    have hKfin : K.Finite := hIJfin.subset hKIJ
    by_cases hIK : I ⊆ K
    · obtain ⟨e, heK, heI⟩ := exists_mem_notMem_of_ncard_lt_ncard (hKcard.symm ▸ hlt) hIfin
      have heJ : e ∈ J := (hKIJ heK).resolve_left heI
      exact ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1,
        fun X hX hsub ↦ hKind X hX (hsub.trans (insert_subset heK hIK))⟩
    · obtain ⟨x, hxI, hxK⟩ := not_subset.mp hIK
      have hex_y : ∃ y ∈ K \ I, ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ insert x (K \ {y}) := by
        by_cases hx_ind : ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ insert x K
        · obtain ⟨y, hyK, hyI⟩ := not_subset.mp fun hsub ↦
            (ncard_le_ncard hsub hIfin).not_gt (hKcard ▸ hlt)
          exact ⟨y, ⟨hyK, hyI⟩, fun X hX hsub ↦
            hx_ind X hX (hsub.trans (insert_subset_insert sdiff_subset))⟩
        · push Not at hx_ind; obtain ⟨X₀, hX₀, hX₀sub⟩ := hx_ind
          have hxX₀ : x ∈ X₀.support := by_contra fun hnx ↦
            hKind X₀ hX₀ fun z hz ↦ (hX₀sub hz).resolve_left fun hzx ↦ hnx (hzx ▸ hz)
          obtain ⟨y, hyX₀, hyI⟩ := not_subset.mp (hI.2 X₀ hX₀)
          have hyK : y ∈ K := (hX₀sub hyX₀).resolve_left fun hyx ↦ hyI (hyx ▸ hxI)
          refine ⟨y, ⟨hyK, hyI⟩, fun X hX hsub ↦ ?_⟩
          have hXsub : X.support ⊆ insert x K := hsub.trans (insert_subset_insert sdiff_subset)
          have hxX : x ∈ X.support := by_contra fun hnx ↦
            hKind X hX fun z hz ↦ (hXsub hz).resolve_left fun hzx ↦ hnx (hzx ▸ hz)
          have hne_supp : X.support = X₀.support := by_contra fun hne_s ↦
            let ⟨Z, hZ, hZsub⟩ := unsigned_circuit_elim ℳ hX hX₀ hne_s hxX hxX₀
            hKind Z hZ (hZsub.trans fun z ⟨hzU, hzx⟩ ↦
              ((union_subset hXsub hX₀sub) hzU).resolve_left hzx)
          rcases hsub (hne_supp ▸ hyX₀) with rfl | h
          · exact hyI hxI
          · exact h.2 rfl
      obtain ⟨y, ⟨hyK, hyI⟩, hK'ind⟩ := hex_y
      let K' := insert x (K \ {y})
      have hK'card : K'.ncard = J.ncard := by
        rw [ncard_insert_of_notMem (fun h : x ∈ K \ {y} ↦ hxK h.1) hKfin.sdiff,
          ncard_sdiff_singleton_of_mem hyK,
          Nat.sub_add_cancel (Nat.one_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hKcard ▸ hlt))),
          hKcard]
      have hK'diff : K' \ I = (K \ I) \ {y} := by
        ext z; simp only [K', mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(h1.resolve_left fun hzx ↦ h2 (hzx ▸ hxI)).1, h2⟩,
            (h1.resolve_left fun hzx ↦ h2 (hzx ▸ hxI)).2⟩,
          fun ⟨⟨hzK, hzI⟩, hzy⟩ ↦ ⟨Or.inr ⟨hzK, hzy⟩, hzI⟩⟩
      exact ih _ (hk ▸ hK'diff ▸ ncard_lt_ncard (sdiff_singleton_ssubset.mpr ⟨hyK, hyI⟩)
        hKfin.sdiff) K' (insert_subset (Or.inl hxI) (sdiff_subset.trans hKIJ)) hK'card hK'ind rfl

/-- The canonical underlying finite matroid `M` of an oriented matroid `ℳ`, whose independent sets
are subsets of `ℳ.ground` containing no signed-circuit support. -/
noncomputable def underlyingMatroid (ℳ : OrientedMatroid α) : Matroid α :=
  (IndepMatroid.ofFinite ℳ.ground_finite
    (fun I ↦ I ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ I)
    ⟨empty_subset _, fun X hX hsub ↦
      let ⟨x, hx⟩ := ℳ.isSignedCircuitFamily.1 X hX; notMem_empty x (hsub hx)⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, fun X hX hsub ↦ hJ.2 X hX (hsub.trans hIJ)⟩)
    (fun _ _ hI hJ hlt ↦ underlying_indep_aug ℳ hI hJ hlt)
    (fun _ hI ↦ hI.1)).matroid

@[simp] theorem underlyingMatroid_E (ℳ : OrientedMatroid α) :
    ℳ.underlyingMatroid.E = ℳ.ground := by rfl

instance instFiniteUnderlyingMatroid (ℳ : OrientedMatroid α) : ℳ.underlyingMatroid.Finite :=
  ⟨ℳ.ground_finite⟩

theorem underlyingMatroid_indep_iff (ℳ : OrientedMatroid α) {I : Set α} :
    ℳ.underlyingMatroid.Indep I ↔ I ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ I := by rfl

/-- Circuits of `ℳ.underlyingMatroid` are precisely the supports of signed circuits in `ℳ`. -/
@[simp] theorem underlyingMatroid_isCircuit_iff (ℳ : OrientedMatroid α) {C : Set α} :
    ℳ.underlyingMatroid.IsCircuit C ↔ ∃ X ∈ ℳ.circuits, X.support = C := by
  have hcirc_of_mem : ∀ X ∈ ℳ.circuits, ℳ.underlyingMatroid.IsCircuit X.support := fun X hX ↦ by
    rw [isCircuit_iff_forall_ssubset]
    refine ⟨⟨fun hind ↦ hind.2 X hX Subset.rfl, ℳ.support_subset_ground X hX⟩, fun I hIC ↦ ?_⟩
    refine ⟨hIC.subset.trans (ℳ.support_subset_ground X hX), fun Y hY hYI ↦ ?_⟩
    rcases ℳ.isSignedCircuitFamily.2.2.1 Y hY X hX (hYI.trans hIC.subset) with rfl | rfl <;>
      exact hIC.ne (Subset.antisymm hIC.subset (by simpa using hYI))
  refine ⟨fun hC ↦ ?_, fun ⟨X, hX, hEq⟩ ↦ hEq ▸ hcirc_of_mem X hX⟩
  have hnot : ¬ (C ⊆ ℳ.ground ∧ ∀ X ∈ ℳ.circuits, ¬ X.support ⊆ C) := hC.not_indep
  push Not at hnot; obtain ⟨X, hX, hXC⟩ := hnot hC.subset_ground
  exact ⟨X, hX, (hcirc_of_mem X hX).eq_of_subset_isCircuit hC hXC⟩

/-- The signed circuits of `ℳ` form a circuit signature of `ℳ.underlyingMatroid`. -/
theorem isCircuitSignature_underlyingMatroid (ℳ : OrientedMatroid α) :
    IsCircuitSignature ℳ.underlyingMatroid ℳ.circuits :=
  ⟨fun X hX ↦ ⟨ℳ.underlyingMatroid_isCircuit_iff.mpr ⟨X, hX, rfl⟩,
      ℳ.isSignedCircuitFamily.2.1 X hX⟩,
   fun _ hC ↦ ℳ.underlyingMatroid_isCircuit_iff.mp hC,
   fun X hX Y hY hEq ↦ ℳ.isSignedCircuitFamily.2.2.1 X hX Y hY hEq.subset⟩

end OrientedMatroid

end OrientedMatroid

/-! ### 4. Modular-Pair Elimination -/

section ModularElim

variable {α : Type*}

private lemma IsCircuit_rk_add_one {M : Matroid α} [M.Finite] {C : Set α} (hC : M.IsCircuit C) :
    M.rk C + 1 = C.ncard := by
  obtain ⟨e, he⟩ := hC.nonempty
  rw [(hC.sdiff_singleton_isBasis he).rk_eq_ncard,
    ncard_sdiff_singleton_add_one he (M.set_finite C hC.subset_ground)]

private lemma rk_add_nullity_of_subset_ground {M : Matroid α} [M.Finite] {X : Set α}
    (hX : X ⊆ M.E) : M.rk X + M.nullity X = X.ncard := by
  simpa [inter_eq_self_of_subset_left hX] using
    M.rk_add_nullity (X := X) (M.ground_finite.subset inter_subset_right)

private lemma nullity_mono {M : Matroid α} [M.Finite] {X Y : Set α} (hXY : X ⊆ Y) :
    M.nullity X ≤ M.nullity Y := by
  have hXE : (X ∩ M.E).Finite := M.ground_finite.subset inter_subset_right
  have hYE : (Y ∩ M.E).Finite := M.ground_finite.subset inter_subset_right
  have hsub : X ∩ M.E ⊆ Y ∩ M.E := inter_subset_inter_left M.E hXY
  have hrk := M.rk_submod (X ∩ M.E) ((Y ∩ M.E) \ (X ∩ M.E))
  rw [inter_sdiff_self, rk_empty, zero_add, union_sdiff_cancel hsub, rk_inter_ground,
    rk_inter_ground] at hrk
  have hrk2 := hrk.trans (Nat.add_le_add_left (rk_le_ncard hYE.sdiff) _)
  have hcard : (X ∩ M.E).ncard + ((Y ∩ M.E) \ (X ∩ M.E)).ncard = (Y ∩ M.E).ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right hXE hYE.sdiff, union_sdiff_cancel hsub]
  have h1 := M.rk_add_nullity hXE; have h2 := M.rk_add_nullity hYE; omega

private lemma rk_union_add_rk_inter_add_nullity_of_isCircuit_ne {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    M.rk (C₁ ∪ C₂) + M.rk (C₁ ∩ C₂) + M.nullity (C₁ ∪ C₂) = M.rk C₁ + M.rk C₂ + 2 := by
  have hss : C₁ ∩ C₂ ⊂ C₁ := ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦
    hne (hC₁.eq_of_subset_isCircuit hC₂ (hEq ▸ inter_subset_right))⟩
  have hcard := ncard_union_add_ncard_inter C₁ C₂
    (M.set_finite C₁ hC₁.subset_ground) (M.set_finite C₂ hC₂.subset_ground)
  have hrk₁ := IsCircuit_rk_add_one hC₁; have hrk₂ := IsCircuit_rk_add_one hC₂
  have hrk₁₂ : M.rk (C₁ ∩ C₂) = (C₁ ∩ C₂).ncard := (hC₁.ssubset_indep hss).rk_eq_ncard
  have hnull := rk_add_nullity_of_subset_ground (union_subset hC₁.subset_ground hC₂.subset_ground)
  omega

private lemma two_le_nullity_union_of_isCircuit_ne {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    2 ≤ M.nullity (C₁ ∪ C₂) := by
  have h1 := rk_union_add_rk_inter_add_nullity_of_isCircuit_ne hC₁ hC₂ hne
  have h2 := M.rk_submod C₁ C₂; omega

lemma isModularCircuitPair_iff_nullity_eq_two {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) :
    IsModularCircuitPair M C₁ C₂ ↔ M.nullity (C₁ ∪ C₂) = 2 := by
  rw [IsModularCircuitPair]
  have h1 := rk_union_add_rk_inter_add_nullity_of_isCircuit_ne hC₁ hC₂ hne; omega

private lemma existsUnique_isCircuit_subset_of_nullity_eq_one {M : Matroid α} [M.Finite]
    {S : Set α} (hSE : S ⊆ M.E) (hnull : M.nullity S = 1) :
    ∃! C, M.IsCircuit C ∧ C ⊆ S := by
  have hdep : M.Dep S := by
    rw [← not_indep_iff hSE, ← M.nullity_eq_zero_iff_indep hSE (M.set_finite S hSE), hnull]; decide
  obtain ⟨C, hCS, hC⟩ := hdep.exists_isCircuit_subset
  refine ⟨C, ⟨hC, hCS⟩, fun C' ⟨hC', hC'S⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hle : M.nullity (C' ∪ C) ≤ 1 := hnull ▸ nullity_mono (union_subset hC'S hCS)
  have hge := two_le_nullity_union_of_isCircuit_ne hC' hC hne; omega

/-- For distinct circuits `C₁ ≠ C₂` forming a modular pair in a finite matroid `M` and any
`e ∈ C₁ ∩ C₂`, there is a unique circuit `C` of `M` contained in `(C₁ ∪ C₂) \ {e}`; moreover
`C₁ \ C₂ ⊆ C`, `C₂ \ C₁ ⊆ C`, and `C = M.E \ M✶.closure ((M.E \ (C₁ ∪ C₂)) ∪ {e})`. -/
theorem existsUnique_circuit_of_modularCircuitPair {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂)
    (hmod : IsModularCircuitPair M C₁ C₂) {e : α} (he : e ∈ C₁ ∩ C₂) :
    (∃! C, M.IsCircuit C ∧ C ⊆ (C₁ ∪ C₂) \ {e}) ∧
    (∀ C, M.IsCircuit C → C ⊆ (C₁ ∪ C₂) \ {e} →
      C₁ \ C₂ ⊆ C ∧ C₂ \ C₁ ⊆ C ∧ C = M.E \ M✶.closure ((M.E \ (C₁ ∪ C₂)) ∪ {e})) := by
  let S := (C₁ ∪ C₂) \ {e}
  have hUE : C₁ ∪ C₂ ⊆ M.E := union_subset hC₁.subset_ground hC₂.subset_ground
  have hSE : S ⊆ M.E := sdiff_subset.trans hUE
  have hrkS : M.rk S = M.rk (C₁ ∪ C₂) := by
    have hecl : e ∈ M.closure S := M.closure_mono (sdiff_subset_sdiff_left subset_union_left)
      (hC₁.mem_closure_sdiff_singleton_of_mem he.1)
    rw [← rk_closure_eq M S, ← closure_insert_eq_of_mem_closure hecl,
      insert_sdiff_singleton, insert_eq_of_mem (Or.inl he.1), rk_closure_eq]
  have hnullU := (isModularCircuitPair_iff_nullity_eq_two hC₁ hC₂ hne).mp hmod
  have hnullS : M.nullity S = 1 := by
    have h1 := rk_add_nullity_of_subset_ground hUE
    have h2 := rk_add_nullity_of_subset_ground hSE
    have h3 : S.ncard + 1 = (C₁ ∪ C₂).ncard :=
      ncard_sdiff_singleton_add_one (Or.inl he.1) (M.set_finite _ hUE); omega
  have hexu := existsUnique_isCircuit_subset_of_nullity_eq_one hSE hnullS
  refine ⟨hexu, fun C hC hCS ↦ ?_⟩
  obtain ⟨C₀, _, huniq⟩ := hexu
  have hCC₀ : C = C₀ := huniq C ⟨hC, hCS⟩
  have hsub₁ : C₁ \ C₂ ⊆ C := fun f ⟨hf₁, hf₂⟩ ↦ by
    obtain ⟨C', hC'S, hC', hfC'⟩ := hC₁.strong_elimination hC₂ he.1 he.2 hf₁ hf₂
    rwa [hCC₀, ← huniq C' ⟨hC', hC'S⟩]
  have hsub₂ : C₂ \ C₁ ⊆ C := fun g ⟨hg₂, hg₁⟩ ↦ by
    obtain ⟨C', hC'S, hC', hgC'⟩ := hC₂.strong_elimination hC₁ he.2 he.1 hg₂ hg₁
    rwa [hCC₀, ← huniq C' ⟨hC', hC'S.trans (by rw [union_comm])⟩]
  have hcore : M.cyclicCore S = C := Set.ext fun x ↦ by
    simp only [mem_cyclicCore_iff]
    exact ⟨fun ⟨C', hC', hC'S, hx⟩ ↦ (huniq C' ⟨hC', hC'S⟩).trans hCC₀.symm ▸ hx,
      fun hx ↦ ⟨C, hC, hCS, hx⟩⟩
  have hcompl : M.E \ S = (M.E \ (C₁ ∪ C₂)) ∪ {e} := Set.ext fun x ↦ by
    simp only [S, mem_sdiff, mem_union, mem_singleton_iff]
    exact ⟨fun ⟨hxE, hnot⟩ ↦ by_cases (fun hxe : x = e ↦ Or.inr hxe)
        fun hxe ↦ Or.inl ⟨hxE, fun hxU ↦ hnot ⟨hxU, hxe⟩⟩,
      fun h ↦ h.elim (fun ⟨hxE, hxU⟩ ↦ ⟨hxE, fun ⟨hxU', _⟩ ↦ hxU hxU'⟩)
        fun hxe ↦ ⟨hxe ▸ hC₁.subset_ground he.1, fun ⟨_, hne'⟩ ↦ hne' hxe⟩⟩
  refine ⟨hsub₁, hsub₂, ?_⟩
  rw [← hcore, M.cyclicCore_eq_compl_dual_closure S, inter_eq_self_of_subset_left hSE, hcompl]
  ext x; simp only [mem_sdiff]
  exact ⟨fun ⟨hxS, hxcl⟩ ↦ ⟨hSE hxS, hxcl⟩, fun ⟨hxE, hxcl⟩ ↦
    ⟨by_contra fun hxS ↦ hxcl (M✶.subset_closure _ (hcompl ▸ sdiff_subset) (hcompl ▸ ⟨hxE, hxS⟩)),
     hxcl⟩⟩

private lemma eq_on_sdiff_of_elim {X Y Z : SignedSet α} {e f : α}
    (hZp : Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e})
    (hZn : Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e})
    (hfX : f ∈ X.support) (hfY : f ∉ Y.support) (hfZ : f ∈ Z.support) : Z f = X f := by
  have hZf' := SignedSet.support_eq_posSupport_union_negSupport Z ▸ hfZ
  rcases SignedSet.support_eq_posSupport_union_negSupport X ▸ hfX with hfp | hfn
  · have hZf : f ∈ Z.posSupport := hZf'.resolve_right fun hn ↦
      ((hZn hn).1).elim (fun hx ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨hfp, hx⟩)
        fun hy ↦ hfY (by simp [SignedSet.mem_negSupport_iff.mp hy])
    exact (SignedSet.mem_posSupport_iff.mp hZf).trans (SignedSet.mem_posSupport_iff.mp hfp).symm
  · have hZf : f ∈ Z.negSupport := hZf'.resolve_left fun hp ↦
      ((hZp hp).1).elim (fun hx ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨hx, hfn⟩)
        fun hy ↦ hfY (by simp [SignedSet.mem_posSupport_iff.mp hy])
    exact (SignedSet.mem_negSupport_iff.mp hZf).trans (SignedSet.mem_negSupport_iff.mp hfn).symm

/-- Uniqueness of the eliminated signed circuit `Z ∈ 𝒞` in modular-pair elimination. -/
theorem modularElim_unique {M : Matroid α} [M.Finite] {𝒞 : Set (SignedSet α)}
    (hSig : IsCircuitSignature M 𝒞) {X Y Z₁ Z₂ : SignedSet α} {e : α}
    (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞) (hne : X ≠ -Y)
    (hmod : IsModularCircuitPair M X.support Y.support) (he : e ∈ X.posSupport ∩ Y.negSupport)
    (hZ₁ : Z₁ ∈ 𝒞) (hZ₁p : Z₁.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e})
    (hZ₁n : Z₁.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e})
    (hZ₂ : Z₂ ∈ 𝒞) (hZ₂p : Z₂.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e})
    (hZ₂n : Z₂.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e}) : Z₁ = Z₂ := by
  have hC₁ := (hSig.1 X hX).1; have hC₂ := (hSig.1 Y hY).1
  have hne_supp : X.support ≠ Y.support := fun hEq ↦
    (hSig.2.2 X hX Y hY hEq).elim
      (fun h ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨he.1, h ▸ he.2⟩) hne
  obtain ⟨⟨_, _, huniq⟩, hprops⟩ :=
    existsUnique_circuit_of_modularCircuitPair hC₁ hC₂ hne_supp hmod (e := e)
      ⟨by simp [SignedSet.mem_posSupport_iff.mp he.1],
       by simp [SignedSet.mem_negSupport_iff.mp he.2]⟩
  have hZ₁_sub := support_subset_of_pos_neg_subset hZ₁p hZ₁n
  have hZ₂_sub := support_subset_of_pos_neg_subset hZ₂p hZ₂n
  have hZ₁C := (hSig.1 Z₁ hZ₁).1; have hZ₂C := (hSig.1 Z₂ hZ₂).1
  have hsupp_eq : Z₁.support = Z₂.support :=
    (huniq Z₁.support ⟨hZ₁C, hZ₁_sub⟩).trans (huniq Z₂.support ⟨hZ₂C, hZ₂_sub⟩).symm
  obtain ⟨f, hf₁, hf₂⟩ := not_subset.mp fun hsub ↦ hne_supp (hC₁.eq_of_subset_isCircuit hC₂ hsub)
  have hfZ₁ := (hprops Z₁.support hZ₁C hZ₁_sub).1 ⟨hf₁, hf₂⟩
  rcases hSig.2.2 Z₁ hZ₁ Z₂ hZ₂ hsupp_eq with hEq | hNeg
  · exact hEq
  · have hcon := congrArg (fun W : SignedSet α ↦ W f) hNeg
    simp only [SignedSet.neg_apply, eq_on_sdiff_of_elim hZ₁p hZ₁n hf₁ hf₂ hfZ₁,
      eq_on_sdiff_of_elim hZ₂p hZ₂n hf₁ hf₂ (hsupp_eq ▸ hfZ₁)] at hcon
    exact (hf₁ (SignType.self_eq_neg_iff.mp hcon)).elim

private lemma sign_mul_self {s : SignType} (hs : s ≠ 0) : s * s = 1 := by
  revert hs; cases s <;> decide
private lemma sign_neg_ne_zero {a : SignType} (ha : a ≠ 0) : -a ≠ 0 := by
  revert ha; cases a <;> decide
private lemma sign_neg_mul_ne_zero {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) : -(a * b) ≠ 0 := by
  revert ha hb; cases a <;> cases b <;> decide
private lemma sign_eq_of_mul_eq_one {a b : SignType} (h : a * b = 1) : a = b := by
  revert h; cases a <;> cases b <;> decide
private lemma sign_eq_neg_of_ne {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    a = -b := by revert h ha hb; cases a <;> cases b <;> decide
private lemma sign_eq_of_ne_neg {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ -b) :
    a = b := by revert h ha hb; cases a <;> cases b <;> decide
private lemma sign_mul_eq_of_ne_neg {a b c d : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (h : a * b ≠ -(c * d)) : a * b = c * d := by
  revert h ha hb hc hd; cases a <;> cases b <;> cases c <;> cases d <;> decide
private lemma sign_orth_of_mul_eq_neg {a b c d : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (h : a * b = -(c * d)) : a * c = -(b * d) := by
  revert h ha hb hc hd; cases a <;> cases b <;> cases c <;> cases d <;> decide

private noncomputable def eraseSigned (p : α) (X : SignedSet α) : SignedSet α := by
  classical exact ⟨fun x ↦ if x = p then 0 else X x⟩

private lemma eraseSigned_apply_of_ne {p x : α} (X : SignedSet α) (hx : x ≠ p) :
    eraseSigned p X x = X x := by simp [eraseSigned, hx]

@[simp] private lemma eraseSigned_neg (p : α) (X : SignedSet α) :
    eraseSigned p (-X) = -eraseSigned p X := by
  classical ext x; simp only [eraseSigned, SignedSet.coe_mk, SignedSet.neg_apply]
  split_ifs <;> simp

@[simp] private lemma support_eraseSigned (p : α) (X : SignedSet α) :
    (eraseSigned p X).support = X.support \ {p} := by
  classical ext x; simp only [SignedSet.mem_support_iff, eraseSigned, mem_sdiff, mem_singleton_iff]
  by_cases h : x = p <;> simp [h]

@[simp] private lemma posSupport_eraseSigned (p : α) (X : SignedSet α) :
    (eraseSigned p X).posSupport = X.posSupport \ {p} := by
  classical ext x; simp only [SignedSet.mem_posSupport_iff, eraseSigned, mem_sdiff,
    mem_singleton_iff]; by_cases h : x = p <;> simp [h]

@[simp] private lemma negSupport_eraseSigned (p : α) (X : SignedSet α) :
    (eraseSigned p X).negSupport = X.negSupport \ {p} := by
  classical ext x; simp only [SignedSet.mem_negSupport_iff, eraseSigned, mem_sdiff,
    mem_singleton_iff]; by_cases h : x = p <;> simp [h]

private def IsWeakSignature (M : Matroid α) (𝒞 : Set (SignedSet α)) : Prop :=
  (∀ X ∈ 𝒞, M.IsCircuit X.support ∧ -X ∈ 𝒞) ∧ (∀ C, M.IsCircuit C → ∃ X ∈ 𝒞, X.support = C)

private lemma IsWeakSignature.exists_eq {M : Matroid α} {𝒞 : Set (SignedSet α)}
    (hW : IsWeakSignature M 𝒞) {X : SignedSet α} (hX : X ∈ 𝒞) {x : α} (hx : x ∈ X.support)
    {s : SignType} (hs : s ≠ 0) : ∃ X' ∈ 𝒞, X'.support = X.support ∧ X' x = s := by
  by_cases h : X x = s
  · exact ⟨X, hX, rfl, h⟩
  · exact ⟨-X, (hW.1 X hX).2, SignedSet.support_neg X, by simp [sign_eq_neg_of_ne hx hs h]⟩

private def DualOrthogonal (M : Matroid α) (𝒞 𝒟 : Set (SignedSet α)) : Prop :=
  IsWeakSignature M 𝒞 ∧ IsWeakSignature M✶ 𝒟 ∧
    ∀ X ∈ 𝒞, ∀ D ∈ 𝒟, (X.support ∩ D.support).Nonempty →
      ∃ a ∈ X.support ∩ D.support, ∃ b ∈ X.support ∩ D.support, X a * D a = -(X b * D b)

private lemma DualOrthogonal.dual {M : Matroid α} {𝒞 𝒟 : Set (SignedSet α)}
    (h : DualOrthogonal M 𝒞 𝒟) : DualOrthogonal M✶ 𝒟 𝒞 := by
  refine ⟨h.2.1, M.dual_dual.symm ▸ h.1, fun D hD X hX hne ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.2.2 X hX D hD (inter_comm X.support D.support ▸ hne)
  exact ⟨a, inter_comm _ _ ▸ ha, b, inter_comm _ _ ▸ hb, by rw [mul_comm, mul_comm (D b), hab]⟩

private lemma DualOrthogonal.deleteElem {M : Matroid α} {𝒞 𝒟 : Set (SignedSet α)} (p : α)
    (h : DualOrthogonal M 𝒞 𝒟) :
    DualOrthogonal (M ＼ {p}) {X ∈ 𝒞 | p ∉ X.support}
      {D' | ∃ D ∈ 𝒟, D' = eraseSigned p D ∧ (M ＼ {p})✶.IsCircuit D'.support} := by
  refine ⟨⟨fun X ⟨hX, hpX⟩ ↦ ⟨delete_isCircuit_iff.mpr ⟨(h.1.1 X hX).1,
        disjoint_singleton_right.mpr hpX⟩, (h.1.1 X hX).2, by simpa using hpX⟩, fun C hC ↦ ?_⟩,
    ⟨fun D' ⟨D, hD, hEq, hC⟩ ↦ ⟨hC, -D, (h.2.1.1 D hD).2, by rw [hEq, eraseSigned_neg],
        by rwa [SignedSet.support_neg]⟩, fun C hC ↦ ?_⟩,
    fun X ⟨hX, hpX⟩ D' ⟨D, hD, hEq, _⟩ hne ↦ ?_⟩
  · obtain ⟨X, hX, rfl⟩ := h.1.2 C (delete_isCircuit_iff.mp hC).1
    exact ⟨X, ⟨hX, disjoint_singleton_right.mp (delete_isCircuit_iff.mp hC).2⟩, rfl⟩
  · have hC' : (M✶ ／ {p}).IsCircuit C := M.dual_delete {p} ▸ hC
    have hpC : p ∉ C := fun hp ↦ (M✶.contract_ground {p} ▸ hC'.subset_ground hp).2 rfl
    obtain ⟨K, hK, hCK, hKsub⟩ := hC'.exists_subset_isCircuit_of_contract
    have hKp : K \ {p} = C := Subset.antisymm (fun x ⟨hxK, hxp⟩ ↦ (hKsub hxK).resolve_right hxp)
      fun x hxC ↦ ⟨hCK hxC, fun hxp ↦ hpC (hxp ▸ hxC)⟩
    obtain ⟨D, hD, rfl⟩ := h.2.1.2 K hK
    exact ⟨eraseSigned p D, ⟨D, hD, rfl, by rwa [support_eraseSigned, hKp]⟩,
      by rw [support_eraseSigned, hKp]⟩
  · subst hEq
    have hEq' : X.support ∩ (eraseSigned p D).support = X.support ∩ D.support := by
      rw [support_eraseSigned]; ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hxp ↦ hpX (hxp ▸ h1)⟩⟩
    obtain ⟨a, ha, b, hb, hab⟩ := h.2.2 X hX D hD (hEq' ▸ hne)
    exact ⟨a, hEq'.symm ▸ ha, b, hEq'.symm ▸ hb, by
      rwa [eraseSigned_apply_of_ne D (fun h : a = p ↦ hpX (h ▸ ha.1)),
        eraseSigned_apply_of_ne D (fun h : b = p ↦ hpX (h ▸ hb.1))]⟩

private lemma DualOrthogonal.contractElem {M : Matroid α} {𝒞 𝒟 : Set (SignedSet α)} (p : α)
    (h : DualOrthogonal M 𝒞 𝒟) :
    DualOrthogonal (M ／ {p})
      {X' | ∃ X ∈ 𝒞, X' = eraseSigned p X ∧ (M ／ {p}).IsCircuit X'.support}
      {D ∈ 𝒟 | p ∉ D.support} := by
  have hd := (h.dual.deleteElem p).dual; rwa [M✶.dual_delete {p}, M.dual_dual] at hd

private lemma signed_minty_painting {M : Matroid α} [M.Finite] {𝒞 𝒟 : Set (SignedSet α)}
    (hO : DualOrthogonal M 𝒞 𝒟) {P N : Set α} {f : α} (hfE : f ∈ M.E) (hfP : f ∈ P) (hfN : f ∉ N) :
    (∃ Z ∈ 𝒞, f ∈ Z.posSupport ∧ Z.posSupport ⊆ P ∧ Z.negSupport ⊆ N) ∨
    (∃ D ∈ 𝒟, f ∈ D.posSupport ∧ D.posSupport ⊆ M.E \ N ∧ D.negSupport ⊆ M.E \ P) := by
  suffices hmain : ∀ (k : ℕ) (M : Matroid α) [M.Finite] (𝒞 𝒟 : Set (SignedSet α)),
      M.E.ncard = k → DualOrthogonal M 𝒞 𝒟 → ∀ (P N : Set α) (f : α),
        f ∈ M.E → f ∈ P → f ∉ N →
        (∃ Z ∈ 𝒞, f ∈ Z.posSupport ∧ Z.posSupport ⊆ P ∧ Z.negSupport ⊆ N) ∨
        (∃ D ∈ 𝒟, f ∈ D.posSupport ∧ D.posSupport ⊆ M.E \ N ∧ D.negSupport ⊆ M.E \ P) from
    hmain _ M 𝒞 𝒟 rfl hO P N f hfE hfP hfN
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M _ 𝒞 𝒟 hk hO P N f hfE hfP hfN
    by_cases hex : (M.E \ {f}).Nonempty
    · obtain ⟨p, hpE, hpf⟩ := hex
      have hfp : f ≠ p := Ne.symm hpf
      have hlt_del : (M ＼ {p}).E.ncard < k := by
        rw [← hk, delete_ground]; exact ncard_lt_ncard (sdiff_singleton_ssubset.mpr hpE)
          M.ground_finite
      have hlt_con : (M ／ {p}).E.ncard < k := by
        rw [contract_ground, ← delete_ground]; exact hlt_del
      rcases ih _ hlt_del (M ＼ {p}) _ _ rfl (hO.deleteElem p) (P \ {p}) (N \ {p}) f
          ⟨hfE, hfp⟩ ⟨hfP, hfp⟩ (fun h ↦ hfN h.1) with
        ⟨Z, ⟨hZ, _⟩, hfZ, hZp, hZn⟩ | ⟨_, ⟨D₁, hD₁, rfl, _⟩, hfD₁, hD₁p, hD₁n⟩
      · exact Or.inl ⟨Z, hZ, hfZ, hZp.trans sdiff_subset, hZn.trans sdiff_subset⟩
      rcases ih _ hlt_con (M ／ {p}) _ _ rfl (hO.contractElem p) P N f ⟨hfE, hfp⟩ hfP hfN with
        ⟨_, ⟨Z₁, hZ₁, rfl, _⟩, hfZ₁, hZ₁p, hZ₁n⟩ | ⟨D, ⟨hD, _⟩, hfD, hDp, hDn⟩
      · by_cases hZ₁_ok : Z₁.posSupport ⊆ P ∧ Z₁.negSupport ⊆ N
        · exact Or.inl ⟨Z₁, hZ₁, (posSupport_eraseSigned p Z₁ ▸ hfZ₁).1, hZ₁_ok.1, hZ₁_ok.2⟩
        by_cases hD₁_ok : D₁.posSupport ⊆ M.E \ N ∧ D₁.negSupport ⊆ M.E \ P
        · exact Or.inr ⟨D₁, hD₁, (posSupport_eraseSigned p D₁ ▸ hfD₁).1, hD₁_ok.1, hD₁_ok.2⟩
        exfalso
        have hf_in : f ∈ Z₁.support ∩ D₁.support :=
          ⟨by simp [SignedSet.mem_posSupport_iff.mp (posSupport_eraseSigned p Z₁ ▸ hfZ₁).1],
           by simp [SignedSet.mem_posSupport_iff.mp (posSupport_eraseSigned p D₁ ▸ hfD₁).1]⟩
        have hall_pos : ∀ x ∈ Z₁.support ∩ D₁.support, Z₁ x * D₁ x = 1 := fun x ⟨hxZ, hxD⟩ ↦ by
          by_cases hxp : x = p
          · subst hxp
            have hZbad : (Z₁ x = 1 ∧ x ∉ P) ∨ (Z₁ x = -1 ∧ x ∉ N) := by
              by_contra! hall; exact hZ₁_ok
                ⟨fun y hy ↦ by_cases (fun h : y = x ↦ h.symm ▸ hall.1 (h ▸ hy))
                  fun h ↦ hZ₁p (by rw [posSupport_eraseSigned]; exact ⟨hy, h⟩),
                 fun y hy ↦ by_cases (fun h : y = x ↦ h.symm ▸ hall.2 (h ▸ hy))
                  fun h ↦ hZ₁n (by rw [negSupport_eraseSigned]; exact ⟨hy, h⟩)⟩
            have hDbad : (D₁ x = 1 ∧ x ∈ N) ∨ (D₁ x = -1 ∧ x ∈ P) := by
              by_contra! hall; have hDE := (hO.2.1.1 D₁ hD₁).1.subset_ground
              exact hD₁_ok ⟨fun y hy ↦ by_cases (fun h : y = x ↦ h.symm ▸ ⟨hDE (h ▸ by
                  simp [SignedSet.mem_posSupport_iff.mp hy]), hall.1 (h ▸ hy)⟩) fun h ↦ by
                  have hm := hD₁p (by rw [posSupport_eraseSigned]; exact ⟨hy, h⟩)
                  rw [delete_ground] at hm; exact ⟨hm.1.1, fun hyN ↦ hm.2 ⟨hyN, h⟩⟩,
                fun y hy ↦ by_cases (fun h : y = x ↦ h.symm ▸ ⟨hDE (h ▸ by
                  simp [SignedSet.mem_negSupport_iff.mp hy]), hall.2 (h ▸ hy)⟩) fun h ↦ by
                  have hm := hD₁n (by rw [negSupport_eraseSigned]; exact ⟨hy, h⟩)
                  rw [delete_ground] at hm; exact ⟨hm.1.1, fun hyP ↦ hm.2 ⟨hyP, h⟩⟩⟩
            rcases hZbad with ⟨h1, hxP⟩ | ⟨h1, hxN⟩ <;> rcases hDbad with ⟨h2, hxN'⟩ | ⟨h2, hxP'⟩
            · rw [h1, h2]; rfl
            · exact (hxP hxP').elim
            · exact (hxN hxN').elim
            · rw [h1, h2]; rfl
          · rcases SignedSet.support_eq_posSupport_union_negSupport Z₁ ▸ hxZ with hZp | hZn
            · have hxP := hZ₁p (by rw [posSupport_eraseSigned]; exact ⟨hZp, hxp⟩)
              have hDp := (SignedSet.support_eq_posSupport_union_negSupport D₁ ▸ hxD).resolve_right
                fun hn ↦ (hD₁n (by rw [negSupport_eraseSigned]; exact ⟨hn, hxp⟩)).2 ⟨hxP, hxp⟩
              rw [SignedSet.mem_posSupport_iff.mp hZp, SignedSet.mem_posSupport_iff.mp hDp]; rfl
            · have hxN := hZ₁n (by rw [negSupport_eraseSigned]; exact ⟨hZn, hxp⟩)
              have hDn := (SignedSet.support_eq_posSupport_union_negSupport D₁ ▸ hxD).resolve_left
                fun hp ↦ (hD₁p (by rw [posSupport_eraseSigned]; exact ⟨hp, hxp⟩)).2 ⟨hxN, hxp⟩
              rw [SignedSet.mem_negSupport_iff.mp hZn, SignedSet.mem_negSupport_iff.mp hDn]; rfl
        obtain ⟨a, ha, b, hb, hab⟩ := hO.2.2 Z₁ hZ₁ D₁ hD₁ ⟨f, hf_in⟩
        rw [hall_pos a ha, hall_pos b hb] at hab; cases hab
      · have hsubE : (M ／ {p}).E ⊆ M.E := M.contract_ground {p} ▸ sdiff_subset
        exact Or.inr ⟨D, hD, hfD, hDp.trans (sdiff_subset_sdiff_left hsubE),
          hDn.trans (sdiff_subset_sdiff_left hsubE)⟩
    · have hsub : ∀ {N : Matroid α} {ℱ : Set (SignedSet α)}, IsWeakSignature N ℱ →
          N.Dep {f} → ∃ Z ∈ ℱ, f ∈ Z.posSupport ∧ Z.posSupport ⊆ {f} ∧ Z.negSupport ⊆ ∅ := by
        intro N ℱ hW hdep
        obtain ⟨C, hCf, hC⟩ := hdep.exists_isCircuit_subset
        have hCeq : C = {f} := Subset.antisymm hCf (singleton_subset_iff.mpr
          (let ⟨x, hx⟩ := hC.nonempty; (mem_singleton_iff.mp (hCf hx)) ▸ hx))
        obtain ⟨Z₀, hZ₀, hZ₀s⟩ := hW.2 {f} (hCeq ▸ hC)
        obtain ⟨Z, hZ, hZs, hZf⟩ :=
          hW.exists_eq hZ₀ (hZ₀s ▸ mem_singleton f) (by decide : (1 : SignType) ≠ 0)
        have hZs' : Z.support = {f} := hZs.trans hZ₀s
        refine ⟨Z, hZ, hZf, fun x hx ↦ hZs' ▸ by simp [SignedSet.mem_posSupport_iff.mp hx],
          fun x hx ↦ ?_⟩
        have hxf : x = f := mem_singleton_iff.mp
          (hZs' ▸ (by simp [SignedSet.mem_negSupport_iff.mp hx] : x ∈ Z.support))
        exact ((SignedSet.disjoint_posSupport_negSupport Z).le_bot ⟨hxf ▸ hZf, hx⟩).elim
      have hE : M.E = {f} := Subset.antisymm
        (fun x hx ↦ by_contra fun hxf ↦ hex ⟨x, hx, hxf⟩) (singleton_subset_iff.mpr hfE)
      by_cases hdep : M.Dep {f}
      · obtain ⟨Z, hZ, hfZ, hZp, hZn⟩ := hsub hO.1 hdep
        exact Or.inl ⟨Z, hZ, hfZ, hZp.trans (singleton_subset_iff.mpr hfP),
          hZn.trans (empty_subset _)⟩
      · have hind : M.Indep {f} := by_contra fun hni ↦
          hdep ((not_indep_iff (singleton_subset_iff.mpr hfE)).mp hni)
        have hbase : M.IsBase {f} := hind.isBase_of_forall_insert fun x hx ↦
          (hx.2 (mem_singleton_iff.mp (hE ▸ hx.1))).elim
        have hdbase : M✶.IsBase ∅ := by
          rw [dual_isBase_iff (empty_subset _), sdiff_empty, hE]; exact hbase
        have hddep : M✶.Dep {f} := ⟨fun hdind ↦ singleton_ne_empty f
          (hdbase.eq_of_subset_indep hdind (empty_subset _)).symm, by rw [dual_ground, hE]⟩
        obtain ⟨D, hD, hfD, hDp, hDn⟩ := hsub hO.2.1 hddep
        exact Or.inr ⟨D, hD, hfD, hDp.trans (singleton_subset_iff.mpr ⟨hfE, hfN⟩),
          hDn.trans (empty_subset _)⟩

private lemma rk_eq_rank_of_isBase_subset {M : Matroid α} [M.Finite] {B S : Set α}
    (hB : M.IsBase B) (hBS : B ⊆ S) : M.rk S = M.rank :=
  le_antisymm (M.rk_le_rank S)
    (by rw [← hB.ncard_eq_rank, ← hB.indep.rk_eq_ncard]; exact M.rk_mono hBS)

private lemma nullity_eq_of_isBase_subset {M : Matroid α} [M.Finite] {B T : Set α} {k : ℕ}
    (hB : M.IsBase B) (hBT : B ⊆ T) (hTE : T ⊆ M.E) (hcard : T.ncard = M.rank + k) :
    M.nullity T = k := by
  have hrk := rk_eq_rank_of_isBase_subset hB hBT
  have hsum := rk_add_nullity_of_subset_ground hTE; omega

private lemma isModular_of_subset_nullity_two {M : Matroid α} [M.Finite]
    {C₁ C₂ T : Set α} (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂)
    (h₁T : C₁ ⊆ T) (h₂T : C₂ ⊆ T) (hT : M.nullity T = 2) : IsModularCircuitPair M C₁ C₂ := by
  rw [isModularCircuitPair_iff_nullity_eq_two h₁ h₂ hne]
  have hle : M.nullity (C₁ ∪ C₂) ≤ 2 := hT ▸ nullity_mono (union_subset h₁T h₂T)
  have hge := two_le_nullity_union_of_isCircuit_ne h₁ h₂ hne; omega

private lemma SatisfiesModularElim.elim_opp {M : Matroid α} {𝒞 : Set (SignedSet α)}
    (hMod : SatisfiesModularElim M 𝒞) {A B : SignedSet α} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞)
    (hne : A.support ≠ B.support) (hmod : IsModularCircuitPair M A.support B.support)
    {a : α} (ha : a ∈ A.support) (hopp : B a = -A a) :
    ∃ Z ∈ 𝒞, Z.posSupport ⊆ (A.posSupport ∪ B.posSupport) \ {a} ∧
      Z.negSupport ⊆ (A.negSupport ∪ B.negSupport) \ {a} := by
  rcases SignedSet.support_eq_posSupport_union_negSupport A ▸ ha with hap | han
  · have hbn : a ∈ B.negSupport := by
      rw [SignedSet.mem_negSupport_iff, hopp, SignedSet.mem_posSupport_iff.mp hap]
    exact hMod A hA B hB (by rintro rfl; exact hne (SignedSet.support_neg B)) hmod a ⟨hap, hbn⟩
  · have hbp : a ∈ B.posSupport := by
      rw [SignedSet.mem_posSupport_iff, hopp, SignedSet.mem_negSupport_iff.mp han]; rfl
    have hmod' : IsModularCircuitPair M B.support A.support := by
      rw [IsModularCircuitPair, add_comm (M.rk B.support), union_comm, inter_comm]; exact hmod
    obtain ⟨Z, hZ, hZp, hZn⟩ := hMod B hB A hA
      (by rintro rfl; exact hne (SignedSet.support_neg A).symm) hmod' a ⟨hbp, han⟩
    exact ⟨Z, hZ, by rwa [union_comm] at hZp, by rwa [union_comm] at hZn⟩

private lemma isBase_insert_of_isHyperplane {M : Matroid α} {H I : Set α} {x : α}
    (hH : M.IsHyperplane H) (hI : M.IsBasis I H) (hx : x ∈ M.E \ H) : M.IsBase (insert x I) := by
  rw [isBase_iff_indep_closure_eq]
  have hcl : M.closure I = H := by rw [hI.closure_eq_closure, hH.isFlat.closure]
  refine ⟨hI.indep.insert_indep_iff.mpr (Or.inl ⟨hx.1, hcl ▸ hx.2⟩),
    Subset.antisymm (M.closure_subset_ground _) ?_⟩
  rw [← M.closure_closure (insert x I), ← hH.closure_insert_eq_ground hx]
  exact M.closure_subset_closure (insert_subset (M.mem_closure_of_mem' (mem_insert x I) hx.1)
    (hcl ▸ M.closure_mono (subset_insert x I)))

private lemma exists_orthogonal_cocircuit {M : Matroid α} [M.Finite] {𝒞 : Set (SignedSet α)}
    (hSig : IsCircuitSignature M 𝒞) (hMod : SatisfiesModularElim M 𝒞) {K : Set α}
    (hK : M✶.IsCircuit K) :
    ∃ D : SignedSet α, D.support = K ∧ ∀ Y ∈ 𝒞, (Y.support ∩ K).Nonempty →
      ∃ a ∈ Y.support ∩ K, ∃ b ∈ Y.support ∩ K, Y a * D a = -(Y b * D b) := by
  classical
  have hWsig : IsWeakSignature M 𝒞 := ⟨hSig.1, hSig.2.1⟩
  have hKco : M.IsCocircuit K := hK
  obtain ⟨hH, hKE⟩ := isCocircuit_iff_compl_isHyperplane.mp hKco
  set H := M.E \ K
  have hrkH : M.rk H + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
  have hHE : H ⊆ M.E := sdiff_subset
  have hxEH : ∀ {x}, x ∈ K → x ∈ M.E \ H := fun hx ↦ ⟨hKE hx, fun h ↦ h.2 hx⟩
  have hnull_pair : ∀ {I x y}, M.IsBasis I H → x ∈ K → y ∈ K → x ≠ y →
      M.nullity (insert x (insert y I)) = 1 := fun {I x y} hI hx hy hxy ↦ by
    have hB := isBase_insert_of_isHyperplane hH hI (hxEH hy)
    have hxB : x ∉ insert y I := fun h ↦ h.elim hxy fun hxI ↦ (hI.subset hxI).2 hx
    exact nullity_eq_of_isBase_subset hB (subset_insert x _)
      (insert_subset (hKE hx) hB.subset_ground)
      (by rw [ncard_insert_of_notMem hxB (M.set_finite _ hB.subset_ground), hB.ncard_eq_rank])
  let pairSign (I : Set α) (x y : α) : SignType :=
    if x = y then 1 else if h : ∃ W ∈ 𝒞, W.support ⊆ insert x (insert y I) then
      -(h.choose x * h.choose y) else 0
  have hpair_spec : ∀ {I x y W}, M.IsBasis I H → x ∈ K → y ∈ K → x ≠ y →
      W ∈ 𝒞 → W.support ⊆ insert x (insert y I) →
      x ∈ W.support ∧ y ∈ W.support ∧ pairSign I x y = -(W x * W y) ∧ pairSign I x y ≠ 0 := by
    intro I x y W hI hx hy hxy hW hWsub
    have hBy := isBase_insert_of_isHyperplane hH hI (hxEH hy)
    have hBx := isBase_insert_of_isHyperplane hH hI (hxEH hx)
    obtain ⟨C₀, _, huniq⟩ := existsUnique_isCircuit_subset_of_nullity_eq_one
      (insert_subset (hKE hx) hBy.subset_ground) (hnull_pair hI hx hy hxy)
    have hxW : x ∈ W.support := by_contra fun hnx ↦ (hSig.1 W hW).1.not_indep
      (hBy.indep.subset fun z hz ↦ (hWsub hz).resolve_left fun hzx ↦ hnx (hzx ▸ hz))
    have hyW : y ∈ W.support := by_contra fun hny ↦ (hSig.1 W hW).1.not_indep
      (hBx.indep.subset fun z hz ↦ (hWsub hz).elim Or.inl fun hzy ↦
        Or.inr (hzy.resolve_left fun hzy' ↦ hny (hzy' ▸ hz)))
    have hex : ∃ U ∈ 𝒞, U.support ⊆ insert x (insert y I) := ⟨W, hW, hWsub⟩
    have hUsupp : hex.choose.support = W.support :=
      (huniq _ ⟨(hSig.1 _ hex.choose_spec.1).1, hex.choose_spec.2⟩).trans
        (huniq _ ⟨(hSig.1 W hW).1, hWsub⟩).symm
    have hEq : -(hex.choose x * hex.choose y) = -(W x * W y) :=
      (hSig.2.2 _ hex.choose_spec.1 W hW hUsupp).elim (fun h1 ↦ by rw [h1]) (fun h2 ↦ by simp [h2])
    have hp_eq : pairSign I x y = -(W x * W y) := by
      simp only [pairSign, hxy, hex, ↓reduceIte, ↓reduceDIte, hEq]
    exact ⟨hxW, hyW, hp_eq, hp_eq ▸ sign_neg_mul_ne_zero hxW hyW⟩
  have hex_pair_circ : ∀ {I x y}, M.IsBasis I H → x ∈ K → y ∈ K → x ≠ y →
      ∃ W ∈ 𝒞, W.support ⊆ insert x (insert y I) := fun {I x y} hI hx hy hxy ↦ by
    have hBy := isBase_insert_of_isHyperplane hH hI (hxEH hy)
    obtain ⟨C, ⟨hC, hCsub⟩, _⟩ := existsUnique_isCircuit_subset_of_nullity_eq_one
      (insert_subset (hKE hx) hBy.subset_ground) (hnull_pair hI hx hy hxy)
    obtain ⟨W, hW, rfl⟩ := hSig.2.1 C hC; exact ⟨W, hW, hCsub⟩
  have hpair_symm : ∀ {I x y}, M.IsBasis I H → x ∈ K → y ∈ K →
      pairSign I x y = pairSign I y x := fun {I x y} hI hx hy ↦ by
    by_cases hxy : x = y
    · subst hxy; rfl
    · obtain ⟨W, hW, hWsub⟩ := hex_pair_circ hI hx hy hxy
      rw [(hpair_spec hI hx hy hxy hW hWsub).2.2.1,
        (hpair_spec hI hy hx (Ne.symm hxy) hW (insert_comm x y I ▸ hWsub)).2.2.1, mul_comm]
  have hpair_mul : ∀ {I x y z}, M.IsBasis I H → x ∈ K → y ∈ K → z ∈ K →
      pairSign I x z = pairSign I x y * pairSign I y z := fun {I x y z} hI hx hy hz ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [pairSign]
    by_cases hyz : y = z
    · subst hyz; simp [pairSign]
    by_cases hxz : x = z
    · subst hxz; rw [hpair_symm hI hy hx]
      obtain ⟨W, hW, hWsub⟩ := hex_pair_circ hI hx hy hxy
      simp only [pairSign, ↓reduceIte, sign_mul_self (hpair_spec hI hx hy hxy hW hWsub).2.2.2]
    · obtain ⟨W₁₀, hW₁₀, hW₁₀sub⟩ := hex_pair_circ hI hx hy hxy
      obtain ⟨W₂₀, hW₂₀, hW₂₀sub⟩ := hex_pair_circ hI hy hz hyz
      obtain ⟨W₁, hW₁, hW₁s, hyW₁⟩ := hWsig.exists_eq hW₁₀
        (hpair_spec hI hx hy hxy hW₁₀ hW₁₀sub).2.1 (by decide : (1 : SignType) ≠ 0)
      obtain ⟨W₂, hW₂, hW₂s, hyW₂⟩ := hWsig.exists_eq hW₂₀
        (hpair_spec hI hy hz hyz hW₂₀ hW₂₀sub).1 (by decide : (-1 : SignType) ≠ 0)
      have hW₁sub : W₁.support ⊆ insert x (insert y I) := hW₁s ▸ hW₁₀sub
      have hW₂sub : W₂.support ⊆ insert y (insert z I) := hW₂s ▸ hW₂₀sub
      have hxW₁ := (hpair_spec hI hx hy hxy hW₁ hW₁sub).1
      have hzW₂ := (hpair_spec hI hy hz hyz hW₂ hW₂sub).2.1
      have hxW₂ : x ∉ W₂.support := fun h ↦ (hW₂sub h).elim hxy fun h' ↦
        h'.elim hxz fun hxI ↦ (hI.subset hxI).2 hx
      have hzW₁ : z ∉ W₁.support := fun h ↦ (hW₁sub h).elim (Ne.symm hxz) fun h' ↦
        h'.elim (Ne.symm hyz) fun hzI ↦ (hI.subset hzI).2 hz
      let T := insert x (insert y (insert z I))
      have hBz := isBase_insert_of_isHyperplane hH hI (hxEH hz)
      have hyzI : y ∉ insert z I := fun h ↦ h.elim hyz fun hyI ↦ (hI.subset hyI).2 hy
      have hxyzI : x ∉ insert y (insert z I) := fun h ↦ h.elim hxy fun h' ↦
        h'.elim hxz fun hxI ↦ (hI.subset hxI).2 hx
      have hTnull : M.nullity T = 2 := nullity_eq_of_isBase_subset hBz
        ((subset_insert y _).trans (subset_insert x _))
        (insert_subset (hKE hx) (insert_subset (hKE hy) hBz.subset_ground))
        (by rw [ncard_insert_of_notMem hxyzI ((M.set_finite _ hBz.subset_ground).insert y),
              ncard_insert_of_notMem hyzI (M.set_finite _ hBz.subset_ground), hBz.ncard_eq_rank])
      have hmod := isModular_of_subset_nullity_two (hSig.1 W₁ hW₁).1 (hSig.1 W₂ hW₂).1
        (fun hEq ↦ hxW₂ (hEq ▸ hxW₁))
        (hW₁sub.trans (insert_subset_insert (insert_subset_insert (subset_insert z I))))
        (hW₂sub.trans (subset_insert x _)) hTnull
      obtain ⟨Z, hZ, hZp, hZn⟩ := hMod W₁ hW₁ W₂ hW₂
        (by rintro rfl; exact hxW₂ (by simpa using hxW₁)) hmod y ⟨hyW₁, hyW₂⟩
      have hZsub : Z.support ⊆ insert x (insert z I) :=
        (support_subset_of_pos_neg_subset hZp hZn).trans fun u ⟨huU, huy⟩ ↦
          huU.elim (fun hu1 ↦ (hW₁sub hu1).elim Or.inl fun h ↦ Or.inr (Or.inr (h.resolve_left huy)))
            fun hu2 ↦ Or.inr ((hW₂sub hu2).resolve_left huy)
      obtain ⟨hxZ, hzZ, hpZ, _⟩ := hpair_spec hI hx hz hxz hZ hZsub
      rw [hpZ, (hpair_spec hI hx hy hxy hW₁ hW₁sub).2.2.1,
        (hpair_spec hI hy hz hyz hW₂ hW₂sub).2.2.1,
        eq_on_sdiff_of_elim hZp hZn hxW₁ hxW₂ hxZ,
        eq_on_sdiff_of_elim (X := W₂) (Y := W₁) (union_comm _ _ ▸ hZp)
          (union_comm _ _ ▸ hZn) hzW₂ hzW₁ hzZ, hyW₁, hyW₂]
      generalize W₁ x = sx; generalize W₂ z = sz; cases sx <;> cases sz <;> decide
  have hpair_congr : ∀ {I J x y}, M.IsBasis I H → M.IsBasis J H → x ∈ K → y ∈ K →
      pairSign I x y = pairSign J x y := by
    suffices hstep : ∀ (d : ℕ) (I J : Set α), M.IsBasis I H → M.IsBasis J H →
        (J \ I).ncard = d → ∀ {x y}, x ∈ K → y ∈ K → pairSign I x y = pairSign J x y from
      fun {I J _ _} hI hJ hx hy ↦ hstep _ I J hI hJ rfl hx hy
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro I J hI hJ hd x y hx hy
      by_cases hxy : x = y
      · subst hxy; simp [pairSign]
      by_cases hJI : J ⊆ I
      · rw [eq_of_subset_of_ncard_le hJI (by rw [← hI.rk_eq_ncard, ← hJ.rk_eq_ncard])
          (M.set_finite I (hI.subset.trans hHE))]
      · have hIfin := M.set_finite I (hI.subset.trans hHE)
        have hJfin := M.set_finite J (hJ.subset.trans hHE)
        obtain ⟨i, hiI, hiJ⟩ := not_subset.mp fun hsub ↦ hJI (eq_of_subset_of_ncard_le hsub
          (by rw [← hJ.rk_eq_ncard, ← hI.rk_eq_ncard]) hJfin).symm.subset
        have hlt_enc : (I \ {i}).encard < J.encard := by
          rw [← hIfin.sdiff.cast_ncard_eq, ← hJfin.cast_ncard_eq, Nat.cast_lt]
          have := ncard_sdiff_singleton_add_one hiI hIfin
          have := hI.rk_eq_ncard; have := hJ.rk_eq_ncard; omega
        obtain ⟨h, ⟨hhJ, hhIi⟩, hI'_ind⟩ := (hI.indep.sdiff {i}).augment hJ.indep hlt_enc
        have hhI : h ∉ I := fun hh ↦ hhIi ⟨hh, fun hEq ↦ hiJ (hEq ▸ hhJ)⟩
        let I' := insert h (I \ {i})
        have hI'H : I' ⊆ H := insert_subset (hJ.subset hhJ) (sdiff_subset.trans hI.subset)
        have hI' : M.IsBasis I' H := by
          obtain ⟨L, hL, hI'L⟩ := hI'_ind.subset_isBasis_of_subset hI'H hHE
          have hI'card : I'.ncard = M.rk H := by
            rw [ncard_insert_of_notMem hhIi hIfin.sdiff]
            have := ncard_sdiff_singleton_add_one hiI hIfin; have := hI.rk_eq_ncard; omega
          rwa [← eq_of_subset_of_ncard_le hI'L (by rw [← hL.rk_eq_ncard, hI'card])
            (M.set_finite L (hL.subset.trans hHE))] at hL
        have hdiff_eq : J \ I' = (J \ I) \ {h} := by
          ext u; simp only [I', mem_sdiff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨huJ, hnot⟩ ↦ ⟨⟨huJ, fun huI ↦ hnot (Or.inr ⟨huI, fun hui ↦ hiJ (hui ▸ huJ)⟩)⟩,
              fun huh ↦ hnot (Or.inl huh)⟩,
            fun ⟨⟨huJ, huI⟩, huh⟩ ↦ ⟨huJ, fun h' ↦ h'.elim huh fun h'' ↦ huI h''.1⟩⟩
        have hlt_d : (J \ I').ncard < d :=
          hd ▸ hdiff_eq ▸ ncard_lt_ncard (sdiff_singleton_ssubset.mpr ⟨hhJ, hhI⟩) hJfin.sdiff
        suffices hstep1 : pairSign I x y = pairSign I' x y from
          hstep1.trans (ih _ hlt_d I' J hI' hJ rfl hx hy)
        obtain ⟨W₁, hW₁, hW₁sub⟩ := hex_pair_circ hI hx hy hxy
        by_cases hiW₁ : i ∈ W₁.support
        · have hUhH : insert h I ⊆ H := insert_subset (hJ.subset hhJ) hI.subset
          have hUhE : insert h I ⊆ M.E := hUhH.trans hHE
          have hUh_null : M.nullity (insert h I) = 1 := by
            have hrk : M.rk (insert h I) = M.rk H := le_antisymm (M.rk_mono hUhH)
              (by rw [hI.rk_eq_ncard, ← hI.indep.rk_eq_ncard]; exact M.rk_mono (subset_insert h I))
            have hcard : (insert h I).ncard = M.rk H + 1 := by
              rw [ncard_insert_of_notMem hhI hIfin, ← hI.rk_eq_ncard]
            have hsum := rk_add_nullity_of_subset_ground hUhE; omega
          obtain ⟨C_H, ⟨hC_H, hC_Hsub⟩, _⟩ :=
            existsUnique_isCircuit_subset_of_nullity_eq_one hUhE hUh_null
          obtain ⟨W₂₀, hW₂₀, hW₂₀s⟩ := hSig.2.1 C_H hC_H
          have hiC_H : i ∈ C_H := by_contra fun hni ↦ hC_H.not_indep
            (hI'_ind.subset fun u hu ↦ (hC_Hsub hu).elim Or.inl fun huI ↦
              Or.inr ⟨huI, fun hui ↦ hni (hui ▸ hu)⟩)
          obtain ⟨W₂, hW₂, hW₂s, hi_opp⟩ :=
            hWsig.exists_eq hW₂₀ (hW₂₀s ▸ hiC_H) (sign_neg_ne_zero hiW₁)
          let T := insert x (insert y (insert h I))
          have hBy := isBase_insert_of_isHyperplane hH hI (hxEH hy)
          have hyhI : y ∉ insert h I := fun hm ↦ (hUhH hm).2 hy
          have hxyhI : x ∉ insert y (insert h I) :=
            fun hm ↦ hm.elim hxy fun hm' ↦ (hUhH hm').2 hx
          have hTnull : M.nullity T = 2 := nullity_eq_of_isBase_subset hBy
            (insert_subset (mem_insert_of_mem x (mem_insert y _))
              ((subset_insert h I).trans ((subset_insert y _).trans (subset_insert x _))))
            (insert_subset (hKE hx) (insert_subset (hKE hy) hUhE))
            (by rw [ncard_insert_of_notMem hxyhI ((hIfin.insert h).insert y),
                ncard_insert_of_notMem hyhI (hIfin.insert h),
                ncard_insert_of_notMem hhI hIfin, ← hI.rk_eq_ncard]; omega)
          have hxW₁ := (hpair_spec hI hx hy hxy hW₁ hW₁sub).1
          have hyW₁ := (hpair_spec hI hx hy hxy hW₁ hW₁sub).2.1
          have hW₂sub_H : W₂.support ⊆ insert h I := (hW₂s.trans hW₂₀s) ▸ hC_Hsub
          have hxW₂ : x ∉ W₂.support := fun hm ↦ (hUhH (hW₂sub_H hm)).2 hx
          have hyW₂ : y ∉ W₂.support := fun hm ↦ (hUhH (hW₂sub_H hm)).2 hy
          have hne_supp : W₁.support ≠ W₂.support := fun hEq ↦ hxW₂ (hEq ▸ hxW₁)
          have hmod := isModular_of_subset_nullity_two (hSig.1 W₁ hW₁).1 (hSig.1 W₂ hW₂).1
            hne_supp (hW₁sub.trans (insert_subset_insert
              (insert_subset_insert (subset_insert h I))))
            (hW₂sub_H.trans ((subset_insert y _).trans (subset_insert x _))) hTnull
          obtain ⟨Z, hZ, hZp, hZn⟩ := hMod.elim_opp hW₁ hW₂ hne_supp hmod hiW₁ hi_opp
          have hZsub : Z.support ⊆ insert x (insert y I') :=
            (support_subset_of_pos_neg_subset hZp hZn).trans fun u ⟨huU, hui⟩ ↦
              huU.elim (fun hu1 ↦ (hW₁sub hu1).elim Or.inl fun hm ↦ hm.elim (Or.inr ∘ Or.inl)
                fun huI ↦ Or.inr (Or.inr (Or.inr ⟨huI, hui⟩)))
                fun hu2 ↦ Or.inr (Or.inr ((hW₂sub_H hu2).elim Or.inl fun huI ↦ Or.inr ⟨huI, hui⟩))
          obtain ⟨hxZ, hyZ, hpI', _⟩ := hpair_spec hI' hx hy hxy hZ hZsub
          rw [(hpair_spec hI hx hy hxy hW₁ hW₁sub).2.2.1, hpI',
            eq_on_sdiff_of_elim hZp hZn hxW₁ hxW₂ hxZ, eq_on_sdiff_of_elim hZp hZn hyW₁ hyW₂ hyZ]
        · have hW₁sub' : W₁.support ⊆ insert x (insert y I') := fun u hu ↦
            (hW₁sub hu).elim Or.inl fun hm ↦ hm.elim (Or.inr ∘ Or.inl) fun huI ↦
              Or.inr (Or.inr (Or.inr ⟨huI, fun hui ↦ hiW₁ (hui ▸ hu)⟩))
          rw [(hpair_spec hI hx hy hxy hW₁ hW₁sub).2.2.1,
            (hpair_spec hI' hx hy hxy hW₁ hW₁sub').2.2.1]
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  obtain ⟨I₀, hI₀⟩ := M.exists_isBasis H hHE
  let D : SignedSet α := ⟨fun z ↦ if z ∈ K then pairSign I₀ x₀ z else 0⟩
  have hDsupp : D.support = K := by
    ext z; by_cases hz : z ∈ K
    · refine ⟨fun _ ↦ hz, fun _ ↦ ?_⟩
      simp only [SignedSet.mem_support_iff, D, hz, ↓reduceIte]
      by_cases hzx₀ : x₀ = z
      · subst hzx₀; simp [pairSign]
      · obtain ⟨W, hW, hWsub⟩ := hex_pair_circ hI₀ hx₀ hz hzx₀
        exact (hpair_spec hI₀ hx₀ hz hzx₀ hW hWsub).2.2.2
    · simp [D, hz]
  have hD_ne : ∀ {z}, z ∈ K → D z ≠ 0 := fun hz ↦ SignedSet.mem_support_iff.mp (hDsupp.symm ▸ hz)
  have hD_pair : ∀ {J x y W}, M.IsBasis J H → x ∈ K → y ∈ K → x ≠ y →
      W ∈ 𝒞 → W.support ⊆ insert x (insert y J) → W x * W y = -(D x * D y) := by
    intro J x y W hJ hx hy hxy hW hWsub
    have hDx : D x = pairSign J x x₀ := by
      simp only [D, hx, ↓reduceIte]; rw [hpair_congr hI₀ hJ hx₀ hx, hpair_symm hJ hx₀ hx]
    have hDy : D y = pairSign J x₀ y := by
      simp only [D, hy, ↓reduceIte]; exact hpair_congr hI₀ hJ hx₀ hy
    rw [hDx, hDy, ← hpair_mul hJ hx hx₀ hy, (hpair_spec hJ hx hy hxy hW hWsub).2.2.1, neg_neg]
  refine ⟨D, hDsupp, ?_⟩
  suffices horth : ∀ (m : ℕ) (Y : SignedSet α), Y ∈ 𝒞 → (Y.support ∩ K).Nonempty →
      (Y.support ∩ K).ncard = m →
      ∃ a ∈ Y.support ∩ K, ∃ b ∈ Y.support ∩ K, Y a * D a = -(Y b * D b) from
    fun Y hY hne ↦ horth _ Y hY hne rfl
  intro m; induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro Y hY hYK_ne hm
    have hYC := (hSig.1 Y hY).1
    have hYfin := M.set_finite Y.support hYC.subset_ground
    by_cases hm1 : m = 1
    · obtain ⟨a, haEq⟩ := ncard_eq_one.mp (hm.trans hm1)
      exact (hYC.inter_isCocircuit_ne_singleton hKco haEq).elim
    by_cases hm2 : m = 2
    · obtain ⟨a, b, hab, habEq⟩ := ncard_eq_two.mp (hm.trans hm2)
      have ha : a ∈ Y.support ∩ K := habEq ▸ mem_insert a _
      have hb : b ∈ Y.support ∩ K := habEq ▸ mem_insert_of_mem a (mem_singleton b)
      have hYH_ssub : Y.support ∩ H ⊂ Y.support := ssubset_iff_subset_not_subset.mpr
        ⟨inter_subset_left, fun hsub ↦ (hsub ha.1).2.2 ha.2⟩
      obtain ⟨J, hJ, hYHJ⟩ :=
        (hYC.ssubset_indep hYH_ssub).subset_isBasis_of_subset inter_subset_right hHE
      have hYsub : Y.support ⊆ insert a (insert b J) := fun u hu ↦ by
        by_cases huK : u ∈ K
        · have huab : u ∈ ({a, b} : Set α) := habEq ▸ ⟨hu, huK⟩
          exact huab.elim Or.inl (Or.inr ∘ Or.inl)
        · exact Or.inr (Or.inr (hYHJ ⟨hu, hYC.subset_ground hu, huK⟩))
      exact ⟨a, ha, b, hb, sign_orth_of_mul_eq_neg ha.1 hb.1 (hD_ne ha.2) (hD_ne hb.2)
        (hD_pair hJ ha.2 hb.2 hab hY hYsub)⟩
    · have hm3 : 3 ≤ m := by
        have := (ncard_pos (hYfin.subset inter_subset_left)).mpr hYK_ne; omega
      by_contra! hno_opp
      obtain ⟨x₀', hx₀'⟩ := hYK_ne
      obtain ⟨U₀, hU₀, hU₀s, hU₀_x₀⟩ := hWsig.exists_eq hY hx₀'.1 (hD_ne hx₀'.2)
      have hU₀_eq : ∀ z ∈ U₀.support ∩ K, U₀ z = D z := fun z hz ↦ by
        have hzY : z ∈ Y.support ∩ K := hU₀s ▸ hz
        have hmul : U₀ z * D z = U₀ x₀' * D x₀' := by
          rcases hSig.2.2 U₀ hU₀ Y hY hU₀s with rfl | rfl
          · exact sign_mul_eq_of_ne_neg hzY.1 (hD_ne hzY.2) hx₀'.1 (hD_ne hx₀'.2)
              (hno_opp z hzY x₀' hx₀')
          · simp only [SignedSet.neg_apply, neg_mul]
            exact congrArg Neg.neg (sign_mul_eq_of_ne_neg hzY.1 (hD_ne hzY.2) hx₀'.1
              (hD_ne hx₀'.2) (hno_opp z hzY x₀' hx₀'))
        rw [hU₀_x₀, sign_mul_self (hD_ne hx₀'.2)] at hmul
        exact sign_eq_of_mul_eq_one hmul
      have hU₀C : M.IsCircuit U₀.support := hU₀s ▸ hYC
      have hU₀_fin : U₀.support.Finite := hU₀s ▸ hYfin
      have hU₀K_card : (U₀.support ∩ K).ncard = m := by rw [hU₀s, hm]
      obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard (hU₀_fin.subset inter_subset_left)).mp
        (by omega : 1 < (U₀.support ∩ K).ncard)
      let IH := U₀.support ∩ H
      have hIH_ssub : IH ⊂ U₀.support := ssubset_iff_subset_not_subset.mpr
        ⟨inter_subset_left, fun hsub ↦ (hsub hx.1).2.2 hx.2⟩
      obtain ⟨J, hJ, hIHJ⟩ :=
        (hU₀C.ssubset_indep hIH_ssub).subset_isBasis_of_subset inter_subset_right hHE
      have hBy := isBase_insert_of_isHyperplane hH hJ (hxEH hy.2)
      let I₁ := U₀.support \ {x}
      obtain ⟨B₁, hB₁_bas, hI₁B₁⟩ := (hU₀C.sdiff_singleton_indep hx.1).subset_isBasis_of_subset
        subset_union_left (union_subset (sdiff_subset.trans hU₀C.subset_ground) hBy.subset_ground)
      have hB₁ : M.IsBase B₁ := isBase_iff_indep_closure_eq.mpr ⟨hB₁_bas.indep,
        Subset.antisymm (M.closure_subset_ground _) (by
          rw [hB₁_bas.closure_eq_closure, ← hBy.closure_eq]
          exact M.closure_mono subset_union_right)⟩
      let S := B₁ \ I₁
      have hSJ : S ⊆ J \ IH := fun u ⟨huB₁, huI₁⟩ ↦
        (hB₁_bas.subset huB₁).elim (fun hu ↦ (huI₁ hu).elim) fun hu ↦
          hu.elim (fun huy ↦ (huI₁ ⟨huy ▸ hy.1, huy ▸ hxy.symm⟩).elim) fun huJ ↦
            ⟨huJ, fun huIH ↦ huI₁ ⟨huIH.1, fun hux ↦ huIH.2.2 (hux ▸ hx.2)⟩⟩
      have hJfin : J.Finite := M.set_finite J (hJ.subset.trans hHE)
      have hU₀_split : IH ∪ (U₀.support ∩ K) = U₀.support := Set.ext fun u ↦
        ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ by_cases (fun huK : u ∈ K ↦ Or.inr ⟨hu, huK⟩)
          fun huK ↦ Or.inl ⟨hu, hU₀C.subset_ground hu, huK⟩⟩
      have hU₀_card : U₀.support.ncard = IH.ncard + m := by
        rw [← hU₀_split, ncard_union_eq
          (disjoint_left.mpr fun u (hu1 : u ∈ IH) (hu2 : u ∈ U₀.support ∩ K) ↦ hu1.2.2 hu2.2)
          (hU₀_fin.subset inter_subset_left) (hU₀_fin.subset inter_subset_left), hU₀K_card]
      have h1 : I₁.ncard + S.ncard = M.rank := by
        rw [← ncard_union_eq disjoint_sdiff_right hU₀_fin.sdiff (hJfin.sdiff.subset hSJ),
          union_sdiff_cancel hI₁B₁, hB₁.ncard_eq_rank]
      have h2 : I₁.ncard + 1 = U₀.support.ncard := ncard_sdiff_singleton_add_one hx.1 hU₀_fin
      have hS_lt : S.ncard < (J \ IH).ncard := by
        have h3 : IH.ncard + (J \ IH).ncard = M.rk H := by
          rw [← ncard_union_eq disjoint_sdiff_right (hJfin.subset hIHJ) hJfin.sdiff,
            union_sdiff_cancel hIHJ, hJ.rk_eq_ncard]
        omega
      obtain ⟨j₀, hj₀JIH, hj₀S⟩ :=
        exists_mem_notMem_of_ncard_lt_ncard hS_lt (hJfin.sdiff.subset hSJ)
      let S' := insert j₀ S
      have hS'J : S' ⊆ J \ IH := insert_subset hj₀JIH hSJ
      let T := U₀.support ∪ S'
      have hdisj_U₀S' : Disjoint U₀.support S' := disjoint_left.mpr fun u huU huS' ↦
        (hS'J huS').2 ⟨huU, hJ.subset (hS'J huS').1⟩
      have hTE : T ⊆ M.E :=
        union_subset hU₀C.subset_ground ((hS'J.trans sdiff_subset).trans (hJ.subset.trans hHE))
      have hTfin : T.Finite := M.set_finite T hTE
      have hT_card : T.ncard = M.rank + 2 := by
        have hS'_card : S'.ncard = S.ncard + 1 :=
          ncard_insert_of_notMem hj₀S (hJfin.sdiff.subset hSJ)
        rw [ncard_union_eq hdisj_U₀S' hU₀_fin (hJfin.sdiff.subset hS'J), hS'_card]; omega
      have hT_null : M.nullity T = 2 := nullity_eq_of_isBase_subset hB₁
        (union_sdiff_cancel hI₁B₁ ▸ union_subset_union sdiff_subset (subset_insert j₀ S))
        hTE hT_card
      have hTx_dep : M.Dep (T \ {x}) := by
        rw [← not_indep_iff (sdiff_subset.trans hTE)]; intro hind
        have hle := hind.rk_eq_ncard ▸ M.rk_le_rank (T \ {x})
        have hcard := ncard_sdiff_singleton_add_one (Or.inl hx.1 : x ∈ T) hTfin; omega
      obtain ⟨C₁, hC₁sub, hC₁⟩ := hTx_dep.exists_isCircuit_subset
      obtain ⟨W₁, hW₁, hW₁s⟩ := hSig.2.1 C₁ hC₁
      have hTK : T ∩ K = U₀.support ∩ K := Set.ext fun u ↦
        ⟨fun ⟨hu, huK⟩ ↦ ⟨hu.resolve_right fun huS' ↦ (hJ.subset (hS'J huS').1).2 huK, huK⟩,
         fun ⟨hu, huK⟩ ↦ ⟨Or.inl hu, huK⟩⟩
      have hW₁_ssub : W₁.support ∩ K ⊂ U₀.support ∩ K := ssubset_iff_subset_not_subset.mpr
        ⟨(inter_subset_inter_left K (hW₁s ▸ hC₁sub.trans sdiff_subset)).trans hTK.subset,
          fun hsub ↦ (hC₁sub (hW₁s ▸ (hsub hx).1)).2 rfl⟩
      suffices hkill : ∀ (b : ℕ) (U : SignedSet α), U ∈ 𝒞 → U.support ⊆ T →
          U.support ∩ K ⊂ U₀.support ∩ K → ({z ∈ U.support ∩ K | U z = -D z}).ncard = b → False from
        hkill _ W₁ hW₁ (hW₁s ▸ hC₁sub.trans sdiff_subset) hW₁_ssub rfl
      intro b; induction b using Nat.strongRecOn with
      | ind b ihb =>
        intro U hU hUT hUK_ssub hb
        have hUC := (hSig.1 U hU).1
        have hUK_ne : (U.support ∩ K).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          exact hUC.not_indep (hJ.indep.subset fun u hu ↦
            (hUT hu).elim (fun huU₀ ↦ hIHJ ⟨huU₀, hUC.subset_ground hu,
              fun huK ↦ notMem_empty u (hemp ▸ ⟨hu, huK⟩)⟩) fun huS' ↦ (hS'J huS').1)
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_opp⟩ := ihm _
          (hU₀K_card ▸ ncard_lt_ncard hUK_ssub (hU₀_fin.subset inter_subset_left)) U hU hUK_ne rfl
        have hex_bad : ∃ a ∈ U.support ∩ K, U a = -D a := by
          by_contra! hall
          have h1 : ∀ z ∈ U.support ∩ K, U z = D z := fun z hz ↦
            sign_eq_of_ne_neg hz.1 (hD_ne hz.2) (hall z hz)
          rw [h1 u₁ hu₁, h1 u₂ hu₂, sign_mul_self (hD_ne hu₁.2), sign_mul_self (hD_ne hu₂.2)]
            at hu_opp
          cases hu_opp
        obtain ⟨a, haUK, ha_bad⟩ := hex_bad
        have haU₀K : a ∈ U₀.support ∩ K := hUK_ssub.subset haUK
        have hne_UU₀ : U.support ≠ U₀.support := fun hEq ↦ hUK_ssub.ne (by rw [hEq])
        have hmod := isModular_of_subset_nullity_two hUC hU₀C hne_UU₀ hUT subset_union_left hT_null
        obtain ⟨U', hU', hU'p, hU'n⟩ := hMod.elim_opp hU hU₀ hne_UU₀ hmod haUK.1
          (by rw [hU₀_eq a haU₀K, ha_bad, neg_neg])
        have hU'_sub := support_subset_of_pos_neg_subset hU'p hU'n
        have hU'T : U'.support ⊆ T :=
          hU'_sub.trans (sdiff_subset.trans (union_subset hUT subset_union_left))
        have hU'K_ssub : U'.support ∩ K ⊂ U₀.support ∩ K := ssubset_iff_subset_not_subset.mpr
          ⟨(inter_subset_inter_left K hU'T).trans hTK.subset,
            fun hsub ↦ (hU'_sub (hsub haU₀K).1).2 rfl⟩
        have hbad_ssub : {z ∈ U'.support ∩ K | U' z = -D z} ⊂
            {z ∈ U.support ∩ K | U z = -D z} := by
          refine ssubset_iff_subset_not_subset.mpr ⟨fun z ⟨hzU'K, hz_bad⟩ ↦ ?_,
            fun hsub ↦ (hU'_sub (hsub ⟨haUK, ha_bad⟩).1.1).2 rfl⟩
          have hU₀z : U₀ z = D z := hU₀_eq z (hU'K_ssub.subset hzU'K)
          rcases SignedSet.support_eq_posSupport_union_negSupport U' ▸ hzU'K.1 with hzp | hzn
          · have hDz : D z = -1 := by
              have h := hz_bad; rw [SignedSet.mem_posSupport_iff.mp hzp] at h
              revert h; generalize D z = dz; cases dz <;> decide
            have hzUp : z ∈ U.posSupport := ((hU'p hzp).1).resolve_right fun hz0p ↦ by
              have := SignedSet.mem_posSupport_iff.mp hz0p; rw [hU₀z, hDz] at this; cases this
            exact ⟨⟨by simp [SignedSet.mem_posSupport_iff.mp hzUp], hzU'K.2⟩,
              by rw [SignedSet.mem_posSupport_iff.mp hzUp, hDz]; rfl⟩
          · have hDz : D z = 1 := by
              have h := hz_bad; rw [SignedSet.mem_negSupport_iff.mp hzn] at h
              revert h; generalize D z = dz; cases dz <;> decide
            have hzUn : z ∈ U.negSupport := ((hU'n hzn).1).resolve_right fun hz0n ↦ by
              have := SignedSet.mem_negSupport_iff.mp hz0n; rw [hU₀z, hDz] at this; cases this
            exact ⟨⟨by simp [SignedSet.mem_negSupport_iff.mp hzUn], hzU'K.2⟩,
              by rw [SignedSet.mem_negSupport_iff.mp hzUn, hDz]⟩
        exact ihb _ (hb ▸ ncard_lt_ncard hbad_ssub
          ((hU₀_fin.subset inter_subset_left).subset (sep_subset _ _ |>.trans hUK_ssub.subset)))
          U' hU' hU'T hU'K_ssub rfl

private lemma strongElim_of_dualOrthogonal {M : Matroid α} [M.Finite]
    {𝒞 𝒟 : Set (SignedSet α)} (hO : DualOrthogonal M 𝒞 𝒟)
    {X Y : SignedSet α} (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞) {e f : α}
    (he : e ∈ X.posSupport ∩ Y.negSupport)
    (hf : f ∈ (X.posSupport \ Y.negSupport) ∪ (X.negSupport \ Y.posSupport)) :
    ∃ Z ∈ 𝒞, Z.posSupport ⊆ (X.posSupport ∪ Y.posSupport) \ {e} ∧
      Z.negSupport ⊆ (X.negSupport ∪ Y.negSupport) \ {e} ∧ f ∈ Z.support := by
  let P := (X.posSupport ∪ Y.posSupport) \ {e}
  let N := (X.negSupport ∪ Y.negSupport) \ {e}
  have hkill_cocirc : ∀ {D : SignedSet α}, D ∈ 𝒟 → f ∈ X.support ∩ D.support →
      D.posSupport ⊆ M.E \ N → D.negSupport ⊆ M.E \ P → False := by
    intro D hD hfXD hDp hDn
    have hnonneg : ∀ {U : SignedSet α}, U ∈ 𝒞 →
        (∀ x ∈ U.posSupport \ {e}, x ∈ P) → (∀ x ∈ U.negSupport \ {e}, x ∈ N) →
        ∀ x ∈ (U.support ∩ D.support) \ {e}, U x * D x = 1 := by
      intro U _ hUp hUn x ⟨⟨hxU, hxD⟩, hxe⟩
      rcases SignedSet.support_eq_posSupport_union_negSupport U ▸ hxU with hp | hn
      · have hDp' := (SignedSet.support_eq_posSupport_union_negSupport D ▸ hxD).resolve_right
          fun h ↦ (hDn h).2 (hUp x ⟨hp, hxe⟩)
        rw [SignedSet.mem_posSupport_iff.mp hp, SignedSet.mem_posSupport_iff.mp hDp']; rfl
      · have hDn' := (SignedSet.support_eq_posSupport_union_negSupport D ▸ hxD).resolve_left
          fun h ↦ (hDp h).2 (hUn x ⟨hn, hxe⟩)
        rw [SignedSet.mem_negSupport_iff.mp hn, SignedSet.mem_negSupport_iff.mp hDn']; rfl
    obtain ⟨a, haXD, b, hbXD, hab⟩ := hO.2.2 X hX D hD ⟨f, hfXD⟩
    obtain ⟨c, hcXD, hc_neg⟩ : ∃ c ∈ X.support ∩ D.support, X c * D c = -1 := by
      by_cases ha1 : X a * D a = -1
      · exact ⟨a, haXD, ha1⟩
      · refine ⟨b, hbXD, ?_⟩
        have hXa : X a ≠ 0 := haXD.1; have hDa : D a ≠ 0 := haXD.2
        have hXb : X b ≠ 0 := hbXD.1; have hDb : D b ≠ 0 := hbXD.2
        revert hab ha1 hXa hDa hXb hDb
        generalize X a = xa; generalize D a = da; generalize X b = xb; generalize D b = db
        cases xa <;> cases da <;> cases xb <;> cases db <;> decide
    have hce : c = e := by_contra fun hne ↦ by
      have h1 := hnonneg hX (fun x ⟨hx, hxe⟩ ↦ ⟨Or.inl hx, hxe⟩)
        (fun x ⟨hx, hxe⟩ ↦ ⟨Or.inl hx, hxe⟩) c ⟨hcXD, hne⟩
      rw [h1] at hc_neg; cases hc_neg
    subst hce
    have hDe : D c = -1 := by rwa [SignedSet.mem_posSupport_iff.mp he.1, one_mul] at hc_neg
    have heYD : c ∈ Y.support ∩ D.support :=
      ⟨by simp [SignedSet.mem_negSupport_iff.mp he.2], by simp [hDe]⟩
    have hallY : ∀ x ∈ Y.support ∩ D.support, Y x * D x = 1 := fun x hxYD ↦
      by_cases (fun hxe : x = c ↦ by subst hxe; rw [SignedSet.mem_negSupport_iff.mp he.2, hDe]; rfl)
        fun hxe ↦ hnonneg hY (fun y ⟨hy, hye⟩ ↦ ⟨Or.inr hy, hye⟩)
          (fun y ⟨hy, hye⟩ ↦ ⟨Or.inr hy, hye⟩) x ⟨hxYD, hxe⟩
    obtain ⟨u, huYD, v, hvYD, huv⟩ := hO.2.2 Y hY D hD ⟨c, heYD⟩
    rw [hallY u huYD, hallY v hvYD] at huv; cases huv
  rcases hf with hf_pos | hf_neg
  · have hfX : f ∈ X.support := by simp [SignedSet.mem_posSupport_iff.mp hf_pos.1]
    have hfE : f ∈ M.E := (hO.1.1 X hX).1.subset_ground hfX
    have hfP : f ∈ P := ⟨Or.inl hf_pos.1, fun hfe ↦ hf_pos.2 (hfe ▸ he.2)⟩
    have hfN : f ∉ N := fun ⟨h, _⟩ ↦ h.elim
      (fun hxn ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨hf_pos.1, hxn⟩) hf_pos.2
    rcases signed_minty_painting hO hfE hfP hfN with ⟨Z, hZ, hfZ, hZp, hZn⟩ | ⟨D, hD, hfD, hDp, hDn⟩
    · exact ⟨Z, hZ, hZp, hZn, by simp [SignedSet.mem_posSupport_iff.mp hfZ]⟩
    · exact (hkill_cocirc hD ⟨hfX, by simp [SignedSet.mem_posSupport_iff.mp hfD]⟩ hDp hDn).elim
  · have hfX : f ∈ X.support := by simp [SignedSet.mem_negSupport_iff.mp hf_neg.1]
    have hfE : f ∈ M.E := (hO.1.1 X hX).1.subset_ground hfX
    have hfN : f ∈ N := ⟨Or.inl hf_neg.1, fun hfe ↦
      (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨he.1, hfe ▸ hf_neg.1⟩⟩
    have hfP : f ∉ P := fun ⟨h, _⟩ ↦ h.elim
      (fun hxp ↦ (SignedSet.disjoint_posSupport_negSupport X).le_bot ⟨hxp, hf_neg.1⟩) hf_neg.2
    rcases signed_minty_painting hO hfE hfN hfP with ⟨Z, hZ, hfZ, hZp, hZn⟩ | ⟨D, hD, hfD, hDp, hDn⟩
    · exact ⟨-Z, (hO.1.1 Z hZ).2, by simpa using hZn, by simpa using hZp,
        by simp [SignedSet.mem_posSupport_iff.mp hfZ]⟩
    · exact (hkill_cocirc (D := -D) (hO.2.1.1 D hD).2
        ⟨hfX, by simp [SignedSet.mem_posSupport_iff.mp hfD]⟩
        (by simpa using hDn) (by simpa using hDp)).elim

/-- For a circuit signature `𝒞` of a finite matroid `M`, modular-pair elimination implies strong
elimination `(OC3')`. -/
theorem strongElim_of_satisfiesModularElim {M : Matroid α} [M.Finite] {𝒞 : Set (SignedSet α)}
    (hSig : IsCircuitSignature M 𝒞) (hMod : SatisfiesModularElim M 𝒞) : SatisfiesStrongElim 𝒞 := by
  let 𝒟 : Set (SignedSet α) :=
    {D | M✶.IsCircuit D.support ∧ ∀ Y ∈ 𝒞, (Y.support ∩ D.support).Nonempty →
      ∃ a ∈ Y.support ∩ D.support, ∃ b ∈ Y.support ∩ D.support, Y a * D a = -(Y b * D b)}
  have hO : DualOrthogonal M 𝒞 𝒟 :=
    ⟨⟨hSig.1, hSig.2.1⟩, ⟨fun D ⟨hDC, horth⟩ ↦ ⟨hDC, by simpa using hDC, fun Y hY hne ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := horth Y hY (by simpa using hne)
        exact ⟨a, by simpa using ha, b, by simpa using hb, by simp [mul_neg, hab]⟩⟩,
      fun K hK ↦ let ⟨D, hDs, horth⟩ := exists_orthogonal_cocircuit hSig hMod hK
        ⟨D, ⟨hDs ▸ hK, fun Y hY hne ↦ hDs.symm ▸ horth Y hY (hDs ▸ hne)⟩, hDs⟩⟩,
      fun X hX D hD hne ↦ hD.2 X hX hne⟩
  exact fun _ hX _ hY _ he _ hf ↦ strongElim_of_dualOrthogonal hO hX hY he hf

/-- **Sufficiency of Modular-Pair Elimination**: if `𝒞` is a circuit signature of a finite matroid
`M` and satisfies `(OC3)` on modular pairs, then `𝒞` satisfies `(OC0)–(OC3)`. -/
theorem isSignedCircuitFamily_of_satisfiesModularElim {M : Matroid α} [M.Finite]
    {𝒞 : Set (SignedSet α)} (hSig : IsCircuitSignature M 𝒞) (hMod : SatisfiesModularElim M 𝒞) :
    IsSignedCircuitFamily 𝒞 :=
  isSignedCircuitFamily_of_strongElim (fun X hX ↦ (hSig.1 X hX).1.nonempty)
    (fun X hX ↦ (hSig.1 X hX).2) (fun X hX Y hY hsub ↦
      hSig.2.2 X hX Y hY ((hSig.1 X hX).1.eq_of_subset_isCircuit (hSig.1 Y hY).1 hsub))
    (strongElim_of_satisfiesModularElim hSig hMod)

end ModularElim

section StrongElimEquiv

variable {α : Type*}

/-- Weak elimination `(OC3)` implies strong elimination `(OC3')` on finite-support families
satisfying `(OC0)–(OC3)`. -/
theorem strongElim_of_isSignedCircuitFamily {𝒞 : Set (SignedSet α)}
    (h𝒞 : IsSignedCircuitFamily 𝒞) (hfin : ∀ X ∈ 𝒞, X.support.Finite) : SatisfiesStrongElim 𝒞 := by
  intro X hX Y hY e he f hf
  let E₀ := X.support ∪ Y.support
  let 𝒞₀ := {W ∈ 𝒞 | W.support ⊆ E₀}
  let ℳ₀ : OrientedMatroid α :=
    { ground := E₀, ground_finite := (hfin X hX).union (hfin Y hY), circuits := 𝒞₀
      support_subset_ground := fun _ hW ↦ hW.2
      isSignedCircuitFamily :=
        ⟨fun W hW ↦ h𝒞.1 W hW.1, fun W hW ↦ ⟨h𝒞.2.1 W hW.1, by simpa using hW.2⟩,
         fun A hA B hB hsub ↦ h𝒞.2.2.1 A hA.1 B hB.1 hsub,
         fun A hA B hB hne a ha ↦ let ⟨Z, hZ, hZp, hZn⟩ := h𝒞.2.2.2 A hA.1 B hB.1 hne a ha
           ⟨Z, ⟨hZ, (support_subset_of_pos_neg_subset hZp hZn).trans
             (sdiff_subset.trans (union_subset hA.2 hB.2))⟩, hZp, hZn⟩⟩ }
  obtain ⟨Z, ⟨hZ, _⟩, hZp, hZn, hfZ⟩ := strongElim_of_satisfiesModularElim
    ℳ₀.isCircuitSignature_underlyingMatroid
    (fun A hA B hB hne _ a ha ↦ ℳ₀.isSignedCircuitFamily.2.2.2 A hA B hB hne a ha)
    X ⟨hX, subset_union_left⟩ Y ⟨hY, subset_union_right⟩ e he f hf
  exact ⟨Z, hZ, hZp, hZn, hfZ⟩

/-- Equivalence between `(OC0)–(OC3)` and `(OC0)–(OC2) + (OC3')` on finite-support families of
signed subsets. -/
theorem isSignedCircuitFamily_iff_strongElim {𝒞 : Set (SignedSet α)}
    (hoc0 : ∀ X ∈ 𝒞, X.support.Nonempty) (hoc1 : ∀ X ∈ 𝒞, -X ∈ 𝒞)
    (hoc2 : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X.support ⊆ Y.support → X = Y ∨ X = -Y)
    (hfin : ∀ X ∈ 𝒞, X.support.Finite) : IsSignedCircuitFamily 𝒞 ↔ SatisfiesStrongElim 𝒞 :=
  ⟨fun h𝒞 ↦ strongElim_of_isSignedCircuitFamily h𝒞 hfin,
   isSignedCircuitFamily_of_strongElim hoc0 hoc1 hoc2⟩

/-- Every finite-ground oriented matroid satisfies strong elimination `(OC3')`. -/
theorem OrientedMatroid.satisfiesStrongElim (ℳ : OrientedMatroid α) :
    SatisfiesStrongElim ℳ.circuits :=
  strongElim_of_isSignedCircuitFamily ℳ.isSignedCircuitFamily fun _ hX ↦ ℳ.support_finite hX

end StrongElimEquiv

end Papers.arxiv_2303_06668
