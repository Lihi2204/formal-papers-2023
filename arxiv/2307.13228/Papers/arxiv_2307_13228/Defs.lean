module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import Mathlib.Data.ENat.Lattice

/-!
# Variations of Rigidity: Core Definitions, Isomorphism Invariance, and Constant Bridges

Foundational definitions for semantic and syntactic rigidity, degrees of rigidity, relative degrees
over parameter sets, and indexes of rigidity for first-order structures, together with basic
API, isomorphism invariance, and constant-expansion bridges, formalizing Section 2 and Section 3
definitions of S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`.

## Main declarations

- Core definitions: `RigidityQuantifier`, `RigidityMode`, `IsUnaryPredicate`,
  `IsSemanticallyRigidOver`, `IsSemanticallyRigid`, `IsSyntacticallyRigidOver`,
  `IsSyntacticallyRigid`, `IsRigidOver`, `IsRigid`, `IsNRigid`, `rigidityDeg`, `degForallSem`,
  `degExistsSem`, `degForallSynt`, `degExistsSynt`, `deg4`, `WitnessesRigidityDeg`,
  `rigidityDegOver`, `degForallSemOver`, `degExistsSemOver`, `degForallSyntOver`,
  `degExistsSyntOver`, `IsRigiditization`, `rigidityIndexOver`, `rigidityIndex`.
- Basic API: `_def`/`_iff`/`_eq` lemmas, `isNRigid_forallQ_iff_finset`,
  `isNRigid_existsQ_iff_finset`, `rigidityDeg_eq_nat_iff`, `exists_witnessesRigidityDeg_of_lt_top`,
  `encard_sameTypeOver_lt_top_of_mem_acl`.
- Isomorphism invariance and constant-expansion bridges: `equiv_isSemanticallyRigidOver_iff`,
  `equiv_isSyntacticallyRigidOver_iff`, `equiv_isRigidOver_iff`, `equiv_isRigid_iff`,
  `equiv_isNRigid_iff`, `equiv_rigidityDeg_eq`, `equiv_deg4_eq`, `equiv_sameTypeOver_iff`,
  `equiv_rigidityIndexOver_eq`, `equiv_rigidityIndex_eq`,
  `isSemanticallyRigidOver_withConstants_iff`, `dcl_withConstants_eq`,
  `isSyntacticallyRigidOver_withConstants_iff`, `isRigidOver_withConstants_iff`,
  `isRigid_withConstants_iff`, `isRigiditization_iff_isRigidOver`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Section 2
  (`main.tex:86-120, 333, 563-581`) and Section 3 (`main.tex:724-733`).

## Formalization Notes

None in the core definitions covered in this module; statement discrepancies in downstream
propositions, examples, and theorems are recorded in their respective modules and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Core Rigidity Definitions and Basic API -/

section CoreDefs

universe u v w

/-- Quantifier mode distinguishing universal (`∀`) and existential (`∃`) `n`-rigidity. -/
inductive RigidityQuantifier : Type | forallQ | existsQ deriving DecidableEq

/-- Rigidity mode distinguishing semantic (automorphism) and syntactic (`dcl`) rigidity. -/
inductive RigidityMode : Type | sem | synt deriving DecidableEq

section UnaryLanguage
variable (L : Language.{u, v})
/-- A language is a language of unary predicates if it is relational with only arity-`1` symbols. -/
def IsUnaryPredicate : Prop := L.IsRelational ∧ ∀ n : ℕ, n ≠ 1 → IsEmpty (L.Relations n)
theorem isUnaryPredicate_def :
    IsUnaryPredicate L = (L.IsRelational ∧ ∀ n : ℕ, n ≠ 1 → IsEmpty (L.Relations n)) := by rfl
@[grind =] theorem isUnaryPredicate_iff {L : Language.{u, v}} :
    IsUnaryPredicate L ↔ L.IsRelational ∧ ∀ n : ℕ, n ≠ 1 → IsEmpty (L.Relations n) := Iff.rfl
end UnaryLanguage

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- `M` is *semantically `A`-rigid* if every `L`-automorphism fixing `A` pointwise is `id`. -/
def IsSemanticallyRigidOver (A : Set M) : Prop :=
  ∀ f : M ≃[L] M, (∀ a ∈ A, f a = a) → ∀ x : M, f x = x
/-- `M` is *semantically rigid* if it is semantically `∅`-rigid. -/
def IsSemanticallyRigid : Prop := IsSemanticallyRigidOver L M ∅
/-- `M` is *syntactically `A`-rigid* if `L.dcl M A = Set.univ`. -/
def IsSyntacticallyRigidOver (A : Set M) : Prop := L.dcl M A = Set.univ
/-- `M` is *syntactically rigid* if it is syntactically `∅`-rigid. -/
def IsSyntacticallyRigid : Prop := IsSyntacticallyRigidOver L M ∅
/-- `M` is rigid over `A` in mode `s` (`sem` or `synt`). -/
def IsRigidOver : RigidityMode → Set M → Prop
  | .sem, A => IsSemanticallyRigidOver L M A
  | .synt, A => IsSyntacticallyRigidOver L M A
/-- `M` is rigid in mode `s` if it is `s`-rigid over `∅`. -/
def IsRigid (s : RigidityMode) : Prop := IsRigidOver L M s ∅
/-- `M` is `(q, s)`-`n`-rigid if every (`forallQ`) or some (`existsQ`) `A` of encard `n` is
`s`-rigid. -/
def IsNRigid : RigidityQuantifier → RigidityMode → ℕ → Prop
  | .forallQ, s, n => ∀ A : Set M, A.encard = (n : ℕ∞) → IsRigidOver L M s A
  | .existsQ, s, n => ∃ A : Set M, A.encard = (n : ℕ∞) ∧ IsRigidOver L M s A
/-- The `(q, s)`-degree of rigidity of `M` in `ℕ∞` (`⊤` when unbounded). -/
noncomputable def rigidityDeg (q : RigidityQuantifier) (s : RigidityMode) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | IsNRigid L M q s n})
/-- The `∀`-semantical degree of rigidity of `M`. -/
noncomputable def degForallSem : ℕ∞ := rigidityDeg L M .forallQ .sem
/-- The `∃`-semantical degree of rigidity of `M`. -/
noncomputable def degExistsSem : ℕ∞ := rigidityDeg L M .existsQ .sem
/-- The `∀`-syntactical degree of rigidity of `M`. -/
noncomputable def degForallSynt : ℕ∞ := rigidityDeg L M .forallQ .synt
/-- The `∃`-syntactical degree of rigidity of `M`. -/
noncomputable def degExistsSynt : ℕ∞ := rigidityDeg L M .existsQ .synt
/-- The tetrad `(degExistsSem, degExistsSynt, degForallSem, degForallSynt)` of rigidity degrees. -/
noncomputable def deg4 : ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞ :=
  (degExistsSem L M, degExistsSynt L M, degForallSem L M, degForallSynt L M)
/-- `A` witnesses `rigidityDeg L M q s` if `A.Finite`, `IsRigidOver L M s A`, and
`A.encard = rigidityDeg L M q s`. -/
def WitnessesRigidityDeg (q : RigidityQuantifier) (s : RigidityMode) (A : Set M) : Prop :=
  A.Finite ∧ IsRigidOver L M s A ∧ A.encard = rigidityDeg L M q s
/-- The relative `(q, A, s)`-degree of rigidity of `M` over `A`. -/
noncomputable def rigidityDegOver (q : RigidityQuantifier) (s : RigidityMode) (A : Set M) :
    ℕ∞ := rigidityDeg L[[A]] M q s
/-- The relative `(∀, A)`-semantical degree of rigidity of `M`. -/
noncomputable def degForallSemOver (A : Set M) : ℕ∞ := rigidityDegOver L M .forallQ .sem A
/-- The relative `(∃, A)`-semantical degree of rigidity of `M`. -/
noncomputable def degExistsSemOver (A : Set M) : ℕ∞ := rigidityDegOver L M .existsQ .sem A
/-- The relative `(∀, A)`-syntactical degree of rigidity of `M`. -/
noncomputable def degForallSyntOver (A : Set M) : ℕ∞ := rigidityDegOver L M .forallQ .synt A
/-- The relative `(∃, A)`-syntactical degree of rigidity of `M`. -/
noncomputable def degExistsSyntOver (A : Set M) : ℕ∞ := rigidityDegOver L M .existsQ .synt A
/-- `A ⊆ M` yields an `s`-rigiditization of `M` if `rigidityDegOver L M .existsQ s A = 0`. -/
def IsRigiditization (s : RigidityMode) (A : Set M) : Prop := rigidityDegOver L M .existsQ s A = 0
/-- The index of rigidity of `M` over `A`: `sSup` of `{b | L.SameTypeOver A a b}.encard`
over `a ∈ L.acl M A`. -/
noncomputable def rigidityIndexOver (A : Set M) : ℕ∞ :=
  sSup ((fun a ↦ {b : M | L.SameTypeOver A a b}.encard) '' L.acl M A)
/-- The index of rigidity of `M` over `∅`. -/
noncomputable def rigidityIndex : ℕ∞ := rigidityIndexOver L M ∅

variable {L M}

theorem isSemanticallyRigidOver_def (A : Set M) : IsSemanticallyRigidOver L M A =
    (∀ f : M ≃[L] M, (∀ a ∈ A, f a = a) → ∀ x : M, f x = x) := by rfl
@[grind =] theorem isSemanticallyRigidOver_iff {A : Set M} : IsSemanticallyRigidOver L M A ↔
    ∀ f : M ≃[L] M, (∀ a ∈ A, f a = a) → ∀ x : M, f x = x := Iff.rfl
theorem isSemanticallyRigid_def :
    IsSemanticallyRigid L M = IsSemanticallyRigidOver L M ∅ := by rfl
@[simp, grind =] theorem isSemanticallyRigid_iff :
    IsSemanticallyRigid L M ↔ IsSemanticallyRigidOver L M ∅ := Iff.rfl
theorem isSemanticallyRigid_iff_forall :
    IsSemanticallyRigid L M ↔ ∀ f : M ≃[L] M, ∀ x : M, f x = x := by
  simp [isSemanticallyRigid_iff, isSemanticallyRigidOver_iff]
theorem isSyntacticallyRigidOver_def (A : Set M) :
    IsSyntacticallyRigidOver L M A = (L.dcl M A = Set.univ) := by rfl
@[grind =] theorem isSyntacticallyRigidOver_iff {A : Set M} :
    IsSyntacticallyRigidOver L M A ↔ L.dcl M A = Set.univ := Iff.rfl
theorem isSyntacticallyRigid_def :
    IsSyntacticallyRigid L M = IsSyntacticallyRigidOver L M ∅ := by rfl
@[simp, grind =] theorem isSyntacticallyRigid_iff :
    IsSyntacticallyRigid L M ↔ IsSyntacticallyRigidOver L M ∅ := Iff.rfl
theorem isSyntacticallyRigid_iff_dcl_empty :
    IsSyntacticallyRigid L M ↔ L.dcl M ∅ = Set.univ := Iff.rfl
@[simp, grind =] theorem isRigidOver_sem (A : Set M) :
    IsRigidOver L M .sem A ↔ IsSemanticallyRigidOver L M A := Iff.rfl
@[simp, grind =] theorem isRigidOver_synt (A : Set M) :
    IsRigidOver L M .synt A ↔ IsSyntacticallyRigidOver L M A := Iff.rfl
theorem isRigid_def (s : RigidityMode) : IsRigid L M s = IsRigidOver L M s ∅ := by rfl
@[simp, grind =] theorem isRigid_iff (s : RigidityMode) :
    IsRigid L M s ↔ IsRigidOver L M s ∅ := Iff.rfl
@[simp, grind =] theorem isNRigid_forallQ (s : RigidityMode) (n : ℕ) :
    IsNRigid L M .forallQ s n ↔ ∀ A : Set M, A.encard = (n : ℕ∞) → IsRigidOver L M s A := Iff.rfl
@[simp, grind =] theorem isNRigid_existsQ (s : RigidityMode) (n : ℕ) :
    IsNRigid L M .existsQ s n ↔ ∃ A : Set M, A.encard = (n : ℕ∞) ∧ IsRigidOver L M s A := Iff.rfl
theorem isNRigid_zero_iff (q : RigidityQuantifier) (s : RigidityMode) :
    IsNRigid L M q s 0 ↔ IsRigid L M s := by cases q <;> simp

/-- `Finset` characterization of `∀`-`n`-rigidity. -/
theorem isNRigid_forallQ_iff_finset (s : RigidityMode) (n : ℕ) :
    IsNRigid L M .forallQ s n ↔
      ∀ A : Finset M, A.card = n → IsRigidOver L M s (A : Set M) := by
  refine ⟨fun h A hA ↦ h A (by simp [hA]), fun h A hA ↦ ?_⟩
  have hfin := Set.finite_of_encard_eq_coe hA
  exact hfin.coe_toFinset ▸ h hfin.toFinset
    (by exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hA)

/-- `Finset` characterization of `∃`-`n`-rigidity. -/
theorem isNRigid_existsQ_iff_finset (s : RigidityMode) (n : ℕ) :
    IsNRigid L M .existsQ s n ↔
      ∃ A : Finset M, A.card = n ∧ IsRigidOver L M s (A : Set M) := by
  refine ⟨fun ⟨A, hA, hr⟩ ↦ ?_, fun ⟨A, hA, hr⟩ ↦ ⟨A, by simp [hA], hr⟩⟩
  have hfin := Set.finite_of_encard_eq_coe hA
  exact ⟨hfin.toFinset, by exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hA,
    by simpa [hfin.coe_toFinset] using hr⟩

theorem rigidityDeg_def (q : RigidityQuantifier) (s : RigidityMode) :
    rigidityDeg L M q s = sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | IsNRigid L M q s n}) := by rfl
theorem rigidityDeg_le_of_isNRigid {q : RigidityQuantifier} {s : RigidityMode} {n : ℕ}
    (h : IsNRigid L M q s n) : rigidityDeg L M q s ≤ n := sInf_le ⟨n, h, rfl⟩
theorem rigidityDeg_eq_top_iff {q : RigidityQuantifier} {s : RigidityMode} :
    rigidityDeg L M q s = ⊤ ↔ ∀ n : ℕ, ¬ IsNRigid L M q s n := by
  rw [rigidityDeg_def, sInf_eq_top]
  exact ⟨fun h n hn ↦ ENat.natCast_ne_top n (h n ⟨n, hn, rfl⟩), fun h _ ⟨n, hn, _⟩ ↦ (h n hn).elim⟩
theorem rigidityDeg_lt_top_iff {q : RigidityQuantifier} {s : RigidityMode} :
    rigidityDeg L M q s < ⊤ ↔ ∃ n : ℕ, IsNRigid L M q s n := by
  rw [lt_top_iff_ne_top, ne_eq, rigidityDeg_eq_top_iff]; push Not; rfl

/-- If `rigidityDeg L M q s = (n : ℕ∞)`, then `M` is `(q, s)`-`n`-rigid. -/
theorem isNRigid_of_rigidityDeg_eq_nat {q : RigidityQuantifier} {s : RigidityMode} {n : ℕ}
    (h : rigidityDeg L M q s = n) : IsNRigid L M q s n := by
  let S : Set ℕ := {m : ℕ | IsNRigid L M q s m}
  have hne : S.Nonempty := by
    by_contra hemp
    have hemp' : ((Nat.cast : ℕ → ℕ∞) '' S) = ∅ := by
      rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp]
    have htop : rigidityDeg L M q s = ⊤ := by
      rw [rigidityDeg_def, hemp']; exact sInf_empty
    exact ENat.natCast_ne_top n (h ▸ htop)
  have hsInf : rigidityDeg L M q s = (sInf S : ℕ) := by
    refine le_antisymm (sInf_le ⟨sInf S, Nat.sInf_mem hne, rfl⟩) (le_sInf ?_)
    rintro _ ⟨m, hm, rfl⟩; exact Nat.cast_le.mpr (Nat.sInf_le hm)
  rw [hsInf, Nat.cast_inj] at h
  exact h ▸ Nat.sInf_mem hne

/-- `rigidityDeg L M q s = n` iff `M` is `(q, s)`-`n`-rigid and not `(q, s)`-`n'`-rigid for
`n' < n`. -/
theorem rigidityDeg_eq_nat_iff {q : RigidityQuantifier} {s : RigidityMode} {n : ℕ} :
    rigidityDeg L M q s = n ↔ IsNRigid L M q s n ∧ ∀ n' < n, ¬ IsNRigid L M q s n' := by
  refine ⟨fun h ↦ ⟨isNRigid_of_rigidityDeg_eq_nat h, fun n' hn' hn'r ↦
    not_lt_of_ge (Nat.cast_le.mp (h ▸ rigidityDeg_le_of_isNRigid hn'r)) hn'⟩,
    fun ⟨hn, hmin⟩ ↦ le_antisymm (rigidityDeg_le_of_isNRigid hn) ?_⟩
  rw [rigidityDeg_def, le_sInf_iff]
  rintro _ ⟨m, hm, rfl⟩; by_contra! hlt; exact hmin m (Nat.cast_lt.mp hlt) hm

theorem rigidityDeg_le_coe_iff {q : RigidityQuantifier} {s : RigidityMode} {n : ℕ} :
    rigidityDeg L M q s ≤ n ↔ ∃ m ≤ n, IsNRigid L M q s m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, hr⟩ ↦ (rigidityDeg_le_of_isNRigid hr).trans (Nat.cast_le.mpr hm)⟩
  obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  exact ⟨m, Nat.cast_le.mp (hm_eq ▸ h), isNRigid_of_rigidityDeg_eq_nat hm_eq.symm⟩

theorem rigidityDeg_eq_zero_iff {q : RigidityQuantifier} {s : RigidityMode} :
    rigidityDeg L M q s = 0 ↔ IsRigid L M s := by
  rw [← Nat.cast_zero, rigidityDeg_eq_nat_iff, isNRigid_zero_iff]; simp

theorem degForallSem_def : degForallSem L M = rigidityDeg L M .forallQ .sem := by rfl
@[simp, grind =] theorem degForallSem_eq :
    degForallSem L M = rigidityDeg L M .forallQ .sem := by rfl
theorem degExistsSem_def : degExistsSem L M = rigidityDeg L M .existsQ .sem := by rfl
@[simp, grind =] theorem degExistsSem_eq :
    degExistsSem L M = rigidityDeg L M .existsQ .sem := by rfl
theorem degForallSynt_def : degForallSynt L M = rigidityDeg L M .forallQ .synt := by rfl
@[simp, grind =] theorem degForallSynt_eq :
    degForallSynt L M = rigidityDeg L M .forallQ .synt := by rfl
theorem degExistsSynt_def : degExistsSynt L M = rigidityDeg L M .existsQ .synt := by rfl
@[simp, grind =] theorem degExistsSynt_eq :
    degExistsSynt L M = rigidityDeg L M .existsQ .synt := by rfl
theorem deg4_def :
    deg4 L M = (degExistsSem L M, degExistsSynt L M, degForallSem L M, degForallSynt L M) := by rfl
@[simp, grind =] theorem deg4_eq :
    deg4 L M = (rigidityDeg L M .existsQ .sem, rigidityDeg L M .existsQ .synt,
      rigidityDeg L M .forallQ .sem, rigidityDeg L M .forallQ .synt) := by rfl
theorem witnessesRigidityDeg_def (q : RigidityQuantifier) (s : RigidityMode) (A : Set M) :
    WitnessesRigidityDeg L M q s A =
      (A.Finite ∧ IsRigidOver L M s A ∧ A.encard = rigidityDeg L M q s) := by rfl
@[grind =] theorem witnessesRigidityDeg_iff {q : RigidityQuantifier} {s : RigidityMode}
    {A : Set M} : WitnessesRigidityDeg L M q s A ↔
      A.Finite ∧ IsRigidOver L M s A ∧ A.encard = rigidityDeg L M q s := Iff.rfl
theorem WitnessesRigidityDeg.lt_top {q : RigidityQuantifier} {s : RigidityMode} {A : Set M}
    (h : WitnessesRigidityDeg L M q s A) : rigidityDeg L M q s < ⊤ :=
  (witnessesRigidityDeg_iff.mp h).2.2 ▸ (witnessesRigidityDeg_iff.mp h).1.encard_lt_top
theorem WitnessesRigidityDeg.isRigidOver {q : RigidityQuantifier} {s : RigidityMode} {A : Set M}
    (h : WitnessesRigidityDeg L M q s A) : IsRigidOver L M s A :=
  (witnessesRigidityDeg_iff.mp h).2.1

/-- Whenever `rigidityDeg L M .existsQ s < ⊤`, there exists a witnessing subset `A ⊆ M`. -/
theorem exists_witnessesRigidityDeg_of_lt_top {s : RigidityMode}
    (h : rigidityDeg L M .existsQ s < ⊤) : ∃ A : Set M, WitnessesRigidityDeg L M .existsQ s A := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
  obtain ⟨A, hA, hrig⟩ := isNRigid_of_rigidityDeg_eq_nat hn.symm
  exact ⟨A, Set.finite_of_encard_eq_coe hA, hrig, hA.trans hn⟩

theorem rigidityDegOver_def (q : RigidityQuantifier) (s : RigidityMode) (A : Set M) :
    rigidityDegOver L M q s A = rigidityDeg L[[A]] M q s := by rfl
theorem degForallSemOver_def (A : Set M) :
    degForallSemOver L M A = rigidityDegOver L M .forallQ .sem A := by rfl
@[simp, grind =] theorem degForallSemOver_eq (A : Set M) :
    degForallSemOver L M A = rigidityDegOver L M .forallQ .sem A := by rfl
theorem degExistsSemOver_def (A : Set M) :
    degExistsSemOver L M A = rigidityDegOver L M .existsQ .sem A := by rfl
@[simp, grind =] theorem degExistsSemOver_eq (A : Set M) :
    degExistsSemOver L M A = rigidityDegOver L M .existsQ .sem A := by rfl
theorem degForallSyntOver_def (A : Set M) :
    degForallSyntOver L M A = rigidityDegOver L M .forallQ .synt A := by rfl
@[simp, grind =] theorem degForallSyntOver_eq (A : Set M) :
    degForallSyntOver L M A = rigidityDegOver L M .forallQ .synt A := by rfl
theorem degExistsSyntOver_def (A : Set M) :
    degExistsSyntOver L M A = rigidityDegOver L M .existsQ .synt A := by rfl
@[simp, grind =] theorem degExistsSyntOver_eq (A : Set M) :
    degExistsSyntOver L M A = rigidityDegOver L M .existsQ .synt A := by rfl
theorem isRigiditization_def (s : RigidityMode) (A : Set M) :
    IsRigiditization L M s A = (rigidityDegOver L M .existsQ s A = 0) := by rfl
@[simp, grind =] theorem isRigiditization_iff {s : RigidityMode} {A : Set M} :
    IsRigiditization L M s A ↔ rigidityDegOver L M .existsQ s A = 0 := Iff.rfl
theorem rigidityIndexOver_def (A : Set M) : rigidityIndexOver L M A =
    sSup ((fun a ↦ {b : M | L.SameTypeOver A a b}.encard) '' L.acl M A) := by rfl
theorem rigidityIndex_def : rigidityIndex L M = rigidityIndexOver L M ∅ := by rfl
@[simp, grind =] theorem rigidityIndex_eq : rigidityIndex L M = rigidityIndexOver L M ∅ := by rfl

/-- Every algebraic element `a ∈ L.acl M A` has finitely many type-`a` realizations over `A`. -/
theorem encard_sameTypeOver_lt_top_of_mem_acl {A : Set M} {a : M} (ha : a ∈ L.acl M A) :
    {b : M | L.SameTypeOver A a b}.encard < ⊤ := by
  obtain ⟨D, hD, hDfin, haD⟩ := mem_acl_iff.mp ha
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD; obtain ⟨φ, hφ⟩ := hD
  let ψ : L.Formula (↥A ⊕ Unit) := φ.relabel (Sum.map id (fun _ : Fin 1 ↦ ()))
  have hreal : ∀ x : M, ψ.Realize (Sum.elim Subtype.val (fun _ ↦ x)) ↔ x ∈ D := fun x ↦ by
    have hx := congr_arg ((fun _ : Fin 1 ↦ x) ∈ ·) hφ
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, ψ] at hx ⊢
    exact (Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ by cases p <;> rfl))).trans hx.symm.to_iff
  refine (Set.encard_le_encard fun b hb ↦ ?_).trans_lt hDfin.encard_lt_top
  exact (hreal b).mp (((sameTypeOver_iff.mp hb) ψ).mp ((hreal a).mpr haD))

end CoreDefs

/-! ### 2. Isomorphism Invariance and Constant-Expansion Bridges -/

section EquivAndConstants

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private lemma equiv_isSemanticallyRigidOver_image (e : M ≃[L] N) {A : Set M}
    (h : IsSemanticallyRigidOver L M A) : IsSemanticallyRigidOver L N (e '' A) := by
  intro f hf x
  let f' : M ≃[L] M := (e.symm.comp f).comp e
  have hfix := h f' (fun a ha ↦ by simp [f', hf (e a) ⟨a, ha, rfl⟩]) (e.symm x)
  simpa [f'] using congr_arg e hfix

/-- Semantic `A`-rigidity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem equiv_isSemanticallyRigidOver_iff (e : M ≃[L] N) (A : Set M) :
    IsSemanticallyRigidOver L M A ↔ IsSemanticallyRigidOver L N (e '' A) := by
  refine ⟨equiv_isSemanticallyRigidOver_image e, fun hN ↦ ?_⟩
  have he : e.symm '' (e '' A) = A := by ext a; simp
  exact he ▸ equiv_isSemanticallyRigidOver_image e.symm hN

/-- Syntactic `A`-rigidity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem equiv_isSyntacticallyRigidOver_iff (e : M ≃[L] N) (A : Set M) :
    IsSyntacticallyRigidOver L M A ↔ IsSyntacticallyRigidOver L N (e '' A) := by
  rw [isSyntacticallyRigidOver_iff, isSyntacticallyRigidOver_iff, e.image_dcl]
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun y ↦ ⟨e.symm y, h.symm ▸ Set.mem_univ _,
      e.apply_symm_apply y⟩, fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := (Set.eq_univ_iff_forall.mp h) (e x); exact (e.injective hxx') ▸ hx'

theorem equiv_isRigidOver_iff (e : M ≃[L] N) (s : RigidityMode) (A : Set M) :
    IsRigidOver L M s A ↔ IsRigidOver L N s (e '' A) := by
  cases s <;> [exact equiv_isSemanticallyRigidOver_iff e A;
    exact equiv_isSyntacticallyRigidOver_iff e A]

theorem equiv_isRigid_iff (e : M ≃[L] N) (s : RigidityMode) :
    IsRigid L M s ↔ IsRigid L N s := by simpa [isRigid_iff] using equiv_isRigidOver_iff e s ∅

/-- `(q, s)`-`n`-rigidity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem equiv_isNRigid_iff (e : M ≃[L] N) (q : RigidityQuantifier) (s : RigidityMode) (n : ℕ) :
    IsNRigid L M q s n ↔ IsNRigid L N q s n := by
  cases q
  · refine ⟨fun h B hB ↦ ?_, fun h A hA ↦ (equiv_isRigidOver_iff e s A).mpr
        (h (e '' A) ((e.injective.encard_image A).trans hA))⟩
    have hpre : e '' (e.symm '' B) = B := by ext y; simp
    rw [← hpre, ← equiv_isRigidOver_iff e]
    exact h (e.symm '' B) ((e.symm.injective.encard_image B).trans hB)
  · refine ⟨fun ⟨A, hA, hr⟩ ↦ ⟨e '' A, (e.injective.encard_image A).trans hA,
        (equiv_isRigidOver_iff e s A).mp hr⟩, fun ⟨B, hB, hr⟩ ↦ ⟨e.symm '' B,
        (e.symm.injective.encard_image B).trans hB, ?_⟩⟩
    have hpre : e '' (e.symm '' B) = B := by ext y; simp
    exact (equiv_isRigidOver_iff e s (e.symm '' B)).mpr (hpre.symm ▸ hr)

theorem equiv_rigidityDeg_eq (e : M ≃[L] N) (q : RigidityQuantifier) (s : RigidityMode) :
    rigidityDeg L M q s = rigidityDeg L N q s := by
  simp only [rigidityDeg_def, equiv_isNRigid_iff e]

theorem equiv_deg4_eq (e : M ≃[L] N) : deg4 L M = deg4 L N := by
  simp [equiv_rigidityDeg_eq e]

/-- Equality of complete types over `A` is preserved by `L`-isomorphisms `e : M ≃[L] N`. -/
theorem equiv_sameTypeOver_iff (e : M ≃[L] N) (A : Set M) (a b : M) :
    L.SameTypeOver (e '' A) (e a) (e b) ↔ L.SameTypeOver A a b := by
  classical
  let g : ↥A ≃ ↥(e '' A) := _root_.Equiv.Set.image e A e.injective
  rw [sameTypeOver_iff, sameTypeOver_iff, elementarilyEquivalentOnTuples_iff,
    elementarilyEquivalentOnTuples_iff]
  refine ⟨fun h φ ↦ ?_, fun h φ ↦ ?_⟩
  · have h' := h (φ.relabel (Sum.map g id))
    have heq : ∀ z : M, (φ.relabel (Sum.map g id)).Realize
        (Sum.elim (Subtype.val : ↥(e '' A) → N) (fun _ ↦ e z)) ↔
        φ.Realize (Sum.elim (Subtype.val : ↥A → M) (fun _ ↦ z)) := fun z ↦ by
      rw [Formula.realize_relabel, ← e.toElementaryEmbedding.map_formula]
      exact Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ by cases p <;> rfl))
    exact (heq a).symm.trans (h'.trans (heq b))
  · have heq : ∀ z : M, φ.Realize (Sum.elim (Subtype.val : ↥(e '' A) → N) (fun _ ↦ e z)) ↔
        (φ.relabel (Sum.map g.symm id)).Realize
          (Sum.elim (Subtype.val : ↥A → M) (fun _ ↦ z)) := fun z ↦ by
      rw [Formula.realize_relabel, ← e.toElementaryEmbedding.map_formula]
      exact Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ by
        cases p with
        | inl y => exact (congr_arg Subtype.val (g.apply_symm_apply y)).symm
        | inr _ => rfl))
    exact (heq a).trans ((h (φ.relabel (Sum.map g.symm id))).trans (heq b).symm)

/-- Relative rigidity index over `A` is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem equiv_rigidityIndexOver_eq (e : M ≃[L] N) (A : Set M) :
    rigidityIndexOver L M A = rigidityIndexOver L N (e '' A) := by
  rw [rigidityIndexOver_def, rigidityIndexOver_def, e.image_acl]; congr 1; ext k
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have himg : e '' {b : M | L.SameTypeOver A a b} = {b : N | L.SameTypeOver (e '' A) (e a) b} := by
    ext y; exact ⟨fun ⟨b, hb, hby⟩ ↦ hby ▸ (equiv_sameTypeOver_iff e A a b).mpr hb, fun hy ↦
      ⟨e.symm y, (equiv_sameTypeOver_iff e A a (e.symm y)).mp (by simpa using hy),
        e.apply_symm_apply y⟩⟩
  rw [← himg, e.injective.encard_image]

theorem equiv_rigidityIndex_eq (e : M ≃[L] N) : rigidityIndex L M = rigidityIndex L N := by
  simpa [rigidityIndex_eq] using equiv_rigidityIndexOver_eq e ∅

variable (L M) in
/-- Semantic `B`-rigidity in `L[[A]]` is equivalent to semantic `(A ∪ B)`-rigidity in `L`. -/
theorem isSemanticallyRigidOver_withConstants_iff (A B : Set M) :
    IsSemanticallyRigidOver L[[A]] M B ↔ IsSemanticallyRigidOver L M (A ∪ B) := by
  refine ⟨fun h f hf x ↦ h (f.withConstants (fun a ha ↦ hf a (Set.mem_union_left B ha)))
      (fun b hb ↦ hf b (Set.mem_union_right A hb)) x, fun h f hf x ↦ ?_⟩
  let g : M ≃[L] M :=
    { toEquiv := f.toEquiv, map_fun' := fun {n} fn xs ↦ f.map_fun' (Sum.inl fn) xs
      map_rel' := fun {n} rl xs ↦ f.map_rel' (Sum.inl rl) xs }
  exact h g (fun y hy ↦ hy.elim (fun hyA ↦ f.map_constants (L.con ⟨y, hyA⟩)) (hf y)) x

/-- Definable closure of `B` in `L[[A]]` coincides with definable closure of `A ∪ B` in `L`. -/
theorem dcl_withConstants_eq (A B : Set M) : L[[A]].dcl M B = L.dcl M (A ∪ B) := by
  classical
  ext x; simp only [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · let idx : ↥A ⊕ ↥B → ↥(A ∪ B) :=
      Sum.elim (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right)
    let ψ : L.Formula (↥(A ∪ B) ⊕ Fin 1) := Formula.relabel
      (Sum.elim (Sum.inl ∘ idx ∘ Sum.inl) (Sum.elim (Sum.inl ∘ idx ∘ Sum.inr) Sum.inr))
      (BoundedFormula.constantsVarsEquiv φ)
    refine ⟨ψ, hφ.trans (Set.ext fun v ↦ ?_)⟩
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, ψ]
    have hcv := BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M) (α := ↥A)
      (φ := φ) (v := Sum.elim (Subtype.val : ↥B → M) v) (xs := default)
    have hsum : Sum.elim (Subtype.val : ↥(A ∪ B) → M) v ∘ Sum.elim (Sum.inl ∘ idx ∘ Sum.inl)
        (Sum.elim (Sum.inl ∘ idx ∘ Sum.inr) Sum.inr) =
        Sum.elim (fun a : ↥A ↦ (L.con a : M)) (Sum.elim (Subtype.val : ↥B → M) v) := by
      ext (a | (b | i)) <;> rfl
    simpa only [Formula.Realize, hsum] using hcv.symm
  · let invIdx : ↥(A ∪ B) → ↥A ⊕ ↥B := fun z ↦
      if hz : z.1 ∈ A then Sum.inl ⟨z.1, hz⟩ else Sum.inr ⟨z.1, z.2.resolve_left hz⟩
    let φ' : L.Formula (↥A ⊕ (↥B ⊕ Fin 1)) :=
      Formula.relabel ((_root_.Equiv.sumAssoc ↥A ↥B (Fin 1)).toFun ∘ Sum.map invIdx id) φ
    refine ⟨BoundedFormula.constantsVarsEquiv.symm φ', hφ.trans (Set.ext fun v ↦ ?_)⟩
    simp only [Set.mem_ofPred_eq]
    have hcv := BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M) (α := ↥A)
      (φ := BoundedFormula.constantsVarsEquiv.symm φ')
      (v := Sum.elim (Subtype.val : ↥B → M) v) (xs := default)
    rw [_root_.Equiv.apply_symm_apply] at hcv
    refine (Eq.to_iff ?_).trans hcv
    change φ.Realize (Sum.elim Subtype.val v) =
      φ'.Realize (Sum.elim (fun a : ↥A ↦ (L.con a : M)) (Sum.elim Subtype.val v))
    rw [Formula.realize_relabel]
    exact congr_arg φ.Realize (funext fun p ↦ by
      cases p with
      | inl z => simp only [Function.comp_apply, Sum.map_inl, invIdx]; split_ifs <;> rfl
      | inr i => rfl)

theorem isSyntacticallyRigidOver_withConstants_iff (A B : Set M) :
    IsSyntacticallyRigidOver L[[A]] M B ↔ IsSyntacticallyRigidOver L M (A ∪ B) := by
  simp [isSyntacticallyRigidOver_iff, dcl_withConstants_eq]
theorem isRigidOver_withConstants_iff (s : RigidityMode) (A B : Set M) :
    IsRigidOver L[[A]] M s B ↔ IsRigidOver L M s (A ∪ B) := by
  cases s <;> [exact isSemanticallyRigidOver_withConstants_iff L M A B;
    exact isSyntacticallyRigidOver_withConstants_iff A B]
theorem isRigid_withConstants_iff (s : RigidityMode) (A : Set M) :
    IsRigid L[[A]] M s ↔ IsRigidOver L M s A := by
  simpa [isRigid_iff] using isRigidOver_withConstants_iff s A ∅
theorem isRigiditization_iff_isRigidOver {s : RigidityMode} {A : Set M} :
    IsRigiditization L M s A ↔ IsRigidOver L M s A := by
  rw [isRigiditization_iff, rigidityDegOver_def, rigidityDeg_eq_zero_iff, isRigid_withConstants_iff]

end EquivAndConstants

end Papers.arxiv_2307_13228
