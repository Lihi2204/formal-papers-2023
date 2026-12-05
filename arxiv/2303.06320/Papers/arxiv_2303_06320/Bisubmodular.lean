module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.StepSets
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop

/-!
# Signed Ternary Operations, Bisubmodular Functions, Polyhedra, and BS-Convex Sets

Formalization of the signed ternary lattice operations, bisubmodular functions, bisubmodular
polyhedra, BS-convex sets, active constraint sets, and dependence vectors from Yuni Iwamasa,
*Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Sections 2 and 3.2):

1. **Signed ternary vectors (`V → SignType`)**: canonical integer/real embeddings
   (`signVecInt`, `signVecReal`), bisubmodular operations `vecSqcap` and `vecSqcup` with their
   modular identities, the orthant partial order `SignVecLe`, and arbitrary meets `setSqcap`.
2. **Bisubmodular functions (`IsBisubmodular`, `IsIntBisubmodular`)**: extended real- and
   integer-valued bisubmodular functions normalized by `f 0 = 0`, together with `castIntBisubFun`.
3. **Bisubmodular polyhedra and BS-convex sets**: `bisubmodularPolyhedron`,
   `intBisubmodularPolyhedron`, `IsIntegralBisubmodularPolyhedron`, and `IsBSConvexSet` (with
   hole-freeness `IsBSConvexSet.isHoleFree`), plus active constraints `activeSignSet` and minimal
   active sign vectors `depSign`.

## Main declarations

- `Papers.arxiv_2303_06320.signVecInt`, `Papers.arxiv_2303_06320.signVecReal`,
  `Papers.arxiv_2303_06320.signSqcap`, `Papers.arxiv_2303_06320.signSqcup`,
  `Papers.arxiv_2303_06320.vecSqcap`, `Papers.arxiv_2303_06320.vecSqcup`,
  `Papers.arxiv_2303_06320.posSupp`, `Papers.arxiv_2303_06320.negSupp`,
  `Papers.arxiv_2303_06320.SignVecLe`, `Papers.arxiv_2303_06320.setSqcap`,
  `Papers.arxiv_2303_06320.setSqcap_mem_of_finite_of_nonempty`.
- `Papers.arxiv_2303_06320.IsBisubmodular`, `Papers.arxiv_2303_06320.IsIntBisubmodular`,
  `Papers.arxiv_2303_06320.castIntBisubFun`,
  `Papers.arxiv_2303_06320.bisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.intBisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.IsIntegralBisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.IsBSConvexSet`, `Papers.arxiv_2303_06320.IsBSConvexSet.isHoleFree`.
- `Papers.arxiv_2303_06320.activeSignSet`, `Papers.arxiv_2303_06320.depSign`,
  `Papers.arxiv_2303_06320.depSign_trans`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (Preliminaries): `Papers.arxiv_2303_06320.vecSqcap`,
  `Papers.arxiv_2303_06320.vecSqcup`, `Papers.arxiv_2303_06320.IsBisubmodular`,
  `Papers.arxiv_2303_06320.IsIntBisubmodular`,
  `Papers.arxiv_2303_06320.bisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.intBisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.IsBSConvexSet`, `Papers.arxiv_2303_06320.IsBSConvexSet.isHoleFree`.
- `arXiv:2303.06320v1`, Section 3.2: `Papers.arxiv_2303_06320.posSupp`,
  `Papers.arxiv_2303_06320.negSupp`, `Papers.arxiv_2303_06320.SignVecLe`,
  `Papers.arxiv_2303_06320.setSqcap`, `Papers.arxiv_2303_06320.depSign`,
  `Papers.arxiv_2303_06320.depSign_trans`.

## Formalization notes

- In `arXiv:2303.06320v1`, Section 2 (`arxiv.tex:270`), the displayed definition of `P(f)` prints
  `p ∈ ℤ^V` instead of `p ∈ ℝ^V`; `Papers.arxiv_2303_06320.bisubmodularPolyhedron` and
  `Papers.arxiv_2303_06320.intBisubmodularPolyhedron` use `V → ℝ`, with concrete counterexamples
  in `Papers/arxiv_2303_06320/ExchangeAxioms.lean` and `Papers/arxiv_2303_06320/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

/-! ### Signed Ternary Vectors, Operations $\sqcap, \sqcup$, Order $\preceq$, and $\bigsqcap$ -/

section SignVectors

variable {V : Type*}

/-- Canonical embedding of signed ternary vectors `V → SignType` into `V → ℤ`. -/
def signVecInt (x : V → SignType) : V → ℤ := fun u ↦ (x u : ℤ)

/-- Definitional unfolding lemma for `signVecInt`. -/
theorem signVecInt_def (x : V → SignType) : signVecInt x = fun u ↦ (x u : ℤ) := rfl
@[simp, grind =] theorem signVecInt_apply (x : V → SignType) (u : V) :
    signVecInt x u = (x u : ℤ) := rfl
@[simp, grind =] theorem signVecInt_zero : signVecInt (0 : V → SignType) = 0 := by ext; simp
@[simp, grind =] theorem signVecInt_neg (x : V → SignType) :
    signVecInt (-x) = -signVecInt x := by ext; simp

/-- `signVecInt` is injective. -/
theorem signVecInt_injective : Function.Injective (signVecInt (V := V)) := fun x y h ↦
  funext fun u ↦ by
    have hu := congrFun h u; cases hx : x u <;> cases hy : y u <;> simp_all [signVecInt]

@[simp] theorem signVecInt_inj {x y : V → SignType} : signVecInt x = signVecInt y ↔ x = y :=
  signVecInt_injective.eq_iff

/-- Canonical embedding of signed ternary vectors `V → SignType` into `V → ℝ`. -/
def signVecReal (x : V → SignType) : V → ℝ := fun u ↦ (x u : ℝ)

/-- Definitional unfolding lemma for `signVecReal`. -/
theorem signVecReal_def (x : V → SignType) : signVecReal x = fun u ↦ (x u : ℝ) := rfl
@[simp, grind =] theorem signVecReal_apply (x : V → SignType) (u : V) :
    signVecReal x u = (x u : ℝ) := rfl
@[simp, grind =] theorem signVecReal_zero : signVecReal (0 : V → SignType) = 0 := by ext; simp
@[simp, grind =] theorem signVecReal_neg (x : V → SignType) :
    signVecReal (-x) = -signVecReal x := by ext; simp

/-- `signVecReal` is injective. -/
theorem signVecReal_injective : Function.Injective (signVecReal (V := V)) := fun x y h ↦
  funext fun u ↦ by
    have hu := congrFun h u
    cases hx : x u <;> cases hy : y u <;> simp_all [signVecReal] <;> norm_num at hu

@[simp] theorem signVecReal_inj {x y : V → SignType} : signVecReal x = signVecReal y ↔ x = y :=
  signVecReal_injective.eq_iff
@[simp] theorem piCast_signVecInt (x : V → SignType) :
    Pi.intCastAddMonoidHom V (signVecInt x) = signVecReal x := by ext; simp
@[simp] theorem signVecInt_single [DecidableEq V] (u : V) (s : SignType) :
    signVecInt (Pi.single u s) = Pi.single u (s : ℤ) := by
  ext v; by_cases hv : v = u <;> simp [hv]
@[simp] theorem signVecReal_single [DecidableEq V] (u : V) (s : SignType) :
    signVecReal (Pi.single u s) = Pi.single u (s : ℝ) := by
  ext v; by_cases hv : v = u <;> simp [hv]

/-- Coordinatewise `⊓` on `SignType`: `a` if `a = b`, else `0`. -/
def signSqcap (a b : SignType) : SignType := if a = b then a else 0

/-- Definitional unfolding lemma for `signSqcap`. -/
theorem signSqcap_def (a b : SignType) : signSqcap a b = if a = b then a else 0 := rfl

/-- Coordinatewise `⊔` on `SignType`: agrees with the nonzero entry if the other is `0` or
equal, and returns `0` if `a` and `b` are opposite nonzero signs. -/
def signSqcup (a b : SignType) : SignType :=
  if a = 0 then b else if b = 0 then a else if a = b then a else 0

/-- Definitional unfolding lemma for `signSqcup`. -/
theorem signSqcup_def (a b : SignType) :
    signSqcup a b = if a = 0 then b else if b = 0 then a else if a = b then a else 0 := rfl

/-- Commutativity of `signSqcap`. -/
theorem signSqcap_comm (a b : SignType) : signSqcap a b = signSqcap b a := by
  cases a <;> cases b <;> rfl

/-- Commutativity of `signSqcup`. -/
theorem signSqcup_comm (a b : SignType) : signSqcup a b = signSqcup b a := by
  cases a <;> cases b <;> rfl

/-- Associativity of `signSqcap`. -/
theorem signSqcap_assoc (a b c : SignType) :
    signSqcap (signSqcap a b) c = signSqcap a (signSqcap b c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem signSqcap_idem (a : SignType) : signSqcap a a = a := by cases a <;> rfl
@[simp] theorem signSqcap_zero_left (a : SignType) : signSqcap 0 a = 0 := by cases a <;> rfl
@[simp] theorem signSqcap_zero_right (a : SignType) : signSqcap a 0 = 0 := by cases a <;> rfl
@[simp] theorem signSqcup_zero_left (a : SignType) : signSqcup 0 a = a := by cases a <;> rfl
@[simp] theorem signSqcup_zero_right (a : SignType) : signSqcup a 0 = a := by cases a <;> rfl
@[simp] theorem signSqcap_neg_self (a : SignType) : signSqcap a (-a) = 0 := by cases a <;> rfl
@[simp] theorem signSqcup_neg_self (a : SignType) : signSqcup a (-a) = 0 := by cases a <;> rfl

/-- Fundamental scalar modular identity for `signSqcap` and `signSqcup` in `ℤ`. -/
theorem signSqcap_add_signSqcup_int (a b : SignType) :
    (signSqcap a b : ℤ) + (signSqcup a b : ℤ) = (a : ℤ) + (b : ℤ) := by
  cases a <;> cases b <;> rfl

/-- Bisubmodular `⊓` operation `vecSqcap x y` on `V → SignType`. -/
def vecSqcap (x y : V → SignType) : V → SignType := fun u ↦ signSqcap (x u) (y u)

/-- Definitional unfolding lemma for `vecSqcap`. -/
theorem vecSqcap_def (x y : V → SignType) : vecSqcap x y = fun u ↦ signSqcap (x u) (y u) := rfl
@[simp, grind =] theorem vecSqcap_apply (x y : V → SignType) (u : V) :
    vecSqcap x y u = signSqcap (x u) (y u) := rfl

/-- Bisubmodular `⊔` operation `vecSqcup x y` on `V → SignType`. -/
def vecSqcup (x y : V → SignType) : V → SignType := fun u ↦ signSqcup (x u) (y u)

/-- Definitional unfolding lemma for `vecSqcup`. -/
theorem vecSqcup_def (x y : V → SignType) : vecSqcup x y = fun u ↦ signSqcup (x u) (y u) := rfl
@[simp, grind =] theorem vecSqcup_apply (x y : V → SignType) (u : V) :
    vecSqcup x y u = signSqcup (x u) (y u) := rfl

/-- Commutativity of `vecSqcap`. -/
theorem vecSqcap_comm (x y : V → SignType) : vecSqcap x y = vecSqcap y x := by
  ext u; exact signSqcap_comm (x u) (y u)

/-- Commutativity of `vecSqcup`. -/
theorem vecSqcup_comm (x y : V → SignType) : vecSqcup x y = vecSqcup y x := by
  ext u; exact signSqcup_comm (x u) (y u)

/-- Associativity of `vecSqcap`. -/
theorem vecSqcap_assoc (x y z : V → SignType) :
    vecSqcap (vecSqcap x y) z = vecSqcap x (vecSqcap y z) := by
  ext u; exact signSqcap_assoc (x u) (y u) (z u)

@[simp] theorem vecSqcap_idem (x : V → SignType) : vecSqcap x x = x := by ext u; simp
@[simp] theorem vecSqcap_zero_left (x : V → SignType) : vecSqcap 0 x = 0 := by ext u; simp
@[simp] theorem vecSqcap_zero_right (x : V → SignType) : vecSqcap x 0 = 0 := by ext u; simp
@[simp] theorem vecSqcup_zero_left (x : V → SignType) : vecSqcup 0 x = x := by ext u; simp
@[simp] theorem vecSqcup_zero_right (x : V → SignType) : vecSqcup x 0 = x := by ext u; simp
@[simp] theorem vecSqcap_neg_self (x : V → SignType) : vecSqcap x (-x) = 0 := by ext u; simp
@[simp] theorem vecSqcup_neg_self (x : V → SignType) : vecSqcup x (-x) = 0 := by ext u; simp

/-- Vector modular identity in `V → ℤ` for `vecSqcap` and `vecSqcup`. -/
theorem signVecInt_vecSqcap_add_vecSqcup (x y : V → SignType) :
    signVecInt (vecSqcap x y) + signVecInt (vecSqcup x y) = signVecInt x + signVecInt y :=
  funext fun u ↦ signSqcap_add_signSqcup_int (x u) (y u)

/-- Vector modular identity in `V → ℝ` for `vecSqcap` and `vecSqcup`. -/
theorem signVecReal_vecSqcap_add_vecSqcup (x y : V → SignType) :
    signVecReal (vecSqcap x y) + signVecReal (vecSqcup x y) = signVecReal x + signVecReal y := by
  ext u
  have h : ((signSqcap (x u) (y u) : ℤ) : ℝ) + ((signSqcup (x u) (y u) : ℤ) : ℝ) =
      ((x u : ℤ) : ℝ) + ((y u : ℤ) : ℝ) :=
    by exact_mod_cast congrFun (signVecInt_vecSqcap_add_vecSqcup x y) u
  simpa [signVecReal] using h

/-- Dot-product modular identity for `vecSqcap` and `vecSqcup`. -/
theorem dotProduct_vecSqcap_add_vecSqcup [Fintype V] (p : V → ℝ) (x y : V → SignType) :
    p ⬝ᵥ signVecReal (vecSqcap x y) + p ⬝ᵥ signVecReal (vecSqcup x y) =
      p ⬝ᵥ signVecReal x + p ⬝ᵥ signVecReal y := by
  rw [← dotProduct_add, signVecReal_vecSqcap_add_vecSqcup, dotProduct_add]

/-- Positive support `supp⁺(x) = {u | x u = 1}` of a signed vector `x : V → SignType`. -/
def posSupp (x : V → SignType) : Set V := {u | x u = 1}

/-- Definitional unfolding lemma for `posSupp`. -/
theorem posSupp_def (x : V → SignType) : posSupp x = {u | x u = 1} := rfl
@[simp, grind =] theorem mem_posSupp_iff {x : V → SignType} {u : V} : u ∈ posSupp x ↔ x u = 1 :=
  Iff.rfl

/-- Negative support `supp⁻(x) = {u | x u = -1}` of a signed vector `x : V → SignType`. -/
def negSupp (x : V → SignType) : Set V := {u | x u = -1}

/-- Definitional unfolding lemma for `negSupp`. -/
theorem negSupp_def (x : V → SignType) : negSupp x = {u | x u = -1} := rfl
@[simp, grind =] theorem mem_negSupp_iff {x : V → SignType} {u : V} : u ∈ negSupp x ↔ x u = -1 :=
  Iff.rfl

/-- The orthant partial order `x ⪯ y` on `V → SignType`:
`posSupp x ⊆ posSupp y ∧ negSupp x ⊆ negSupp y`. -/
def SignVecLe (x y : V → SignType) : Prop := posSupp x ⊆ posSupp y ∧ negSupp x ⊆ negSupp y

/-- Definitional unfolding lemma for `SignVecLe`. -/
theorem signVecLe_def (x y : V → SignType) :
    SignVecLe x y = (posSupp x ⊆ posSupp y ∧ negSupp x ⊆ negSupp y) := rfl

/-- Coordinatewise characterization of `SignVecLe`: every nonzero coordinate of `x` agrees with
`y`. -/
theorem signVecLe_iff_forall {x y : V → SignType} :
    SignVecLe x y ↔ ∀ u, x u ≠ 0 → x u = y u := by
  constructor
  · rintro ⟨hp, hn⟩ u hu; rcases SignType.trichotomy (x u) with h | h | h
    · exact h.trans (hn h).symm
    · exact absurd h hu
    · exact h.trans (hp h).symm
  · intro h; refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [mem_posSupp_iff] at hu ⊢; exact (h u (by simp [hu])).symm.trans hu
    · rw [mem_negSupp_iff] at hu ⊢; exact (h u (by simp [hu])).symm.trans hu

@[refl, simp] theorem signVecLe_refl (x : V → SignType) : SignVecLe x x :=
  ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- `SignVecLe` is antisymmetric. -/
theorem signVecLe_antisymm {x y : V → SignType} (hxy : SignVecLe x y) (hyx : SignVecLe y x) :
    x = y := by
  rw [signVecLe_iff_forall] at hxy hyx; ext u; by_cases hxu : x u = 0
  · by_cases hyu : y u = 0
    · exact hxu.trans hyu.symm
    · exact (hyx u hyu).symm
  · exact hxy u hxu

/-- `SignVecLe` is transitive. -/
theorem signVecLe_trans {x y z : V → SignType} (hxy : SignVecLe x y) (hyz : SignVecLe y z) :
    SignVecLe x z := ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

@[simp] theorem zero_signVecLe (x : V → SignType) : SignVecLe 0 x := by
  rw [signVecLe_iff_forall]; intro _ hu; exact absurd rfl hu
@[simp, grind =] theorem signVecLe_zero_iff {x : V → SignType} : SignVecLe x 0 ↔ x = 0 :=
  ⟨fun h ↦ signVecLe_antisymm h (zero_signVecLe x), by rintro rfl; exact signVecLe_refl 0⟩

/-- `vecSqcap x y` is below `x` in `SignVecLe`. -/
theorem vecSqcap_signVecLe_left (x y : V → SignType) : SignVecLe (vecSqcap x y) x := by
  rw [signVecLe_iff_forall]; intro u _
  cases hx : x u <;> cases hy : y u <;> simp_all [vecSqcap, signSqcap]

/-- `vecSqcap x y` is below `y` in `SignVecLe`. -/
theorem vecSqcap_signVecLe_right (x y : V → SignType) : SignVecLe (vecSqcap x y) y := by
  rw [signVecLe_iff_forall]; intro u _
  cases hx : x u <;> cases hy : y u <;> simp_all [vecSqcap, signSqcap]

theorem signVecLe_vecSqcap_iff {z x y : V → SignType} :
    SignVecLe z (vecSqcap x y) ↔ SignVecLe z x ∧ SignVecLe z y := by
  refine ⟨fun hz ↦ ⟨signVecLe_trans hz (vecSqcap_signVecLe_left x y),
      signVecLe_trans hz (vecSqcap_signVecLe_right x y)⟩, fun ⟨hzx, hzy⟩ ↦ ?_⟩
  rw [signVecLe_iff_forall] at hzx hzy ⊢; intro u hu; simp [vecSqcap_apply, ← hzx u hu, ← hzy u hu]

theorem single_signVecLe_iff [DecidableEq V] {u : V} {s : SignType} (hs : s ≠ 0)
    {y : V → SignType} : SignVecLe (Pi.single u s) y ↔ y u = s := by
  rw [signVecLe_iff_forall]; refine ⟨fun h ↦ by simpa using (h u (by simpa using hs)).symm, ?_⟩
  intro hy v hv; have hvu : v = u := by by_contra hne; exact hv (by simp [hne])
  subst hvu; simpa using hy.symm

@[simp, grind =] theorem neg_signVecLe_neg_iff {x y : V → SignType} :
    SignVecLe (-x) (-y) ↔ SignVecLe x y := by
  simp only [signVecLe_iff_forall, Pi.neg_apply, SignType.neg_eq_zero_iff, ne_eq, neg_inj]

/-- Arbitrary meet `⋀ S` on `V → SignType`, with `setSqcap ∅ = 0`. -/
noncomputable def setSqcap (S : Set (V → SignType)) : V → SignType := fun u ↦ by
  classical exact if S.Nonempty ∧ ∀ x ∈ S, x u = 1 then 1
    else if S.Nonempty ∧ ∀ x ∈ S, x u = -1 then -1 else 0

/-- Definitional unfolding lemma for `setSqcap`. -/
theorem setSqcap_def (S : Set (V → SignType)) : setSqcap S = fun u ↦ by
    classical exact if S.Nonempty ∧ ∀ x ∈ S, x u = 1 then 1
      else if S.Nonempty ∧ ∀ x ∈ S, x u = -1 then -1 else 0 := rfl

@[simp] theorem setSqcap_empty : setSqcap (∅ : Set (V → SignType)) = 0 := by ext; simp [setSqcap]
@[simp] theorem setSqcap_singleton (x : V → SignType) :
    setSqcap ({x} : Set (V → SignType)) = x := by
  classical ext u
  simp only [setSqcap, Set.singleton_nonempty, Set.mem_singleton_iff, forall_eq, true_and]
  cases x u <;> simp

/-- Positive support of `setSqcap S` for nonempty `S`. -/
theorem posSupp_setSqcap_of_nonempty {S : Set (V → SignType)} (hS : S.Nonempty) :
    posSupp (setSqcap S) = ⋂ x ∈ S, posSupp x := by
  classical ext u; simp only [mem_posSupp_iff, setSqcap, Set.mem_iInter]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1.2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim h, fun hx1 ↦ absurd ⟨hS, hx1⟩ h1⟩
  · exact ⟨fun h ↦ False.elim h, fun hx1 ↦ absurd ⟨hS, hx1⟩ h1⟩

/-- Negative support of `setSqcap S` for nonempty `S`. -/
theorem negSupp_setSqcap_of_nonempty {S : Set (V → SignType)} (hS : S.Nonempty) :
    negSupp (setSqcap S) = ⋂ x ∈ S, negSupp x := by
  classical ext u; simp only [mem_negSupp_iff, setSqcap, Set.mem_iInter]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ False.elim h, fun hxneg ↦ by
      obtain ⟨x, hx⟩ := hS; have h1x := h1.2 x hx; have h2x := hxneg x hx
      rw [h1x] at h2x; exact absurd h2x (by decide)⟩
  · exact ⟨fun _ ↦ h2.2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim h, fun hxneg ↦ absurd ⟨hS, hxneg⟩ h2⟩

/-- Universal lower-bound property of `setSqcap S` for nonempty `S`. -/
theorem signVecLe_setSqcap_iff_of_nonempty {S : Set (V → SignType)} (hS : S.Nonempty)
    {z : V → SignType} :
    SignVecLe z (setSqcap S) ↔ ∀ x ∈ S, SignVecLe z x := by
  simp only [signVecLe_def, posSupp_setSqcap_of_nonempty hS, negSupp_setSqcap_of_nonempty hS,
    Set.subset_iInter₂_iff]
  exact ⟨fun ⟨hp, hn⟩ x hx ↦ ⟨hp x hx, hn x hx⟩,
    fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩⟩

/-- For any `x ∈ S`, `setSqcap S ⪯ x`. -/
theorem setSqcap_signVecLe_of_mem {S : Set (V → SignType)} {x : V → SignType} (hx : x ∈ S) :
    SignVecLe (setSqcap S) x :=
  (signVecLe_setSqcap_iff_of_nonempty ⟨x, hx⟩).mp (signVecLe_refl _) x hx

private lemma fold_vecSqcap_props {V : Type*} (S : Set (V → SignType))
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, vecSqcap x y ∈ S) :
    (∀ (a : V → SignType) (t : List (V → SignType)), a ∈ S → (∀ y ∈ t, y ∈ S) →
      t.foldl vecSqcap a ∈ S) ∧
    (∀ (z a : V → SignType) (t : List (V → SignType)), SignVecLe z a → (∀ y ∈ t, SignVecLe z y) →
      SignVecLe z (t.foldl vecSqcap a)) ∧
    (∀ (a : V → SignType) (t : List (V → SignType)),
      SignVecLe (t.foldl vecSqcap a) a ∧ ∀ y ∈ t, SignVecLe (t.foldl vecSqcap a) y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a t ha ht; induction t generalizing a with
    | nil => simpa using ha
    | cons b t ih =>
      exact ih _ (hclosed a ha b (ht b List.mem_cons_self))
        fun y hy ↦ ht y (List.mem_cons_of_mem b hy)
  · intro z a t hza hzt; induction t generalizing a with
    | nil => simpa using hza
    | cons b t ih =>
      exact ih _ (signVecLe_vecSqcap_iff.mpr ⟨hza, hzt b List.mem_cons_self⟩)
        fun y hy ↦ hzt y (List.mem_cons_of_mem b hy)
  · intro a t; induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      have ih' := ih (vecSqcap a b)
      refine ⟨signVecLe_trans ih'.1 (vecSqcap_signVecLe_left a b), fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact signVecLe_trans ih'.1 (vecSqcap_signVecLe_right a y)
      · exact ih'.2 y hy

/-- If `V` is finite and `S ⊆ V → SignType` is nonempty and closed under `vecSqcap`, then
`setSqcap S ∈ S`. -/
theorem setSqcap_mem_of_finite_of_nonempty [Finite V] {S : Set (V → SignType)}
    (hS : S.Nonempty) (hclosed : ∀ x ∈ S, ∀ y ∈ S, vecSqcap x y ∈ S) :
    setSqcap S ∈ S := by
  classical
  let _ := Fintype.ofFinite V
  let l : List (V → SignType) := S.toFinset.toList
  have hl_mem : ∀ y ∈ l, y ∈ S := fun y hy ↦ Set.mem_toFinset.mp (Finset.mem_toList.mp hy)
  cases hl_cases : l with
  | nil =>
    rcases hS with ⟨x, hx⟩; have : x ∈ l := Finset.mem_toList.mpr (Set.mem_toFinset.mpr hx)
    simp [hl_cases] at this
  | cons a t =>
    have ha : a ∈ S := hl_mem a (by rw [hl_cases]; exact List.mem_cons_self)
    have ht : ∀ y ∈ t, y ∈ S := fun y hy ↦
      hl_mem y (by rw [hl_cases]; exact List.mem_cons_of_mem a hy)
    have hprops := fold_vecSqcap_props S hclosed
    have hm_mem : t.foldl vecSqcap a ∈ S := hprops.1 a t ha ht
    have hm_eq : t.foldl vecSqcap a = setSqcap S := by
      apply signVecLe_antisymm
      · rw [signVecLe_setSqcap_iff_of_nonempty hS]; intro x hx
        have hxl : x ∈ a :: t := hl_cases ▸ Finset.mem_toList.mpr (Set.mem_toFinset.mpr hx)
        rcases List.mem_cons.mp hxl with rfl | hxt
        · exact (hprops.2.2 x t).1
        · exact (hprops.2.2 a t).2 x hxt
      · exact hprops.2.1 _ a t (setSqcap_signVecLe_of_mem ha)
          fun y hy ↦ setSqcap_signVecLe_of_mem (ht y hy)
    rwa [← hm_eq]

end SignVectors

/-! ### Bisubmodular Functions, Polyhedra $\mathrm{P}(f)$, Active Sets, and `depSign` -/

section Bisubmodular

/-- A function `f : (V → SignType) → WithTop ℝ` is *bisubmodular* if `f 0 = 0` and
`f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y` for all `x, y : V → SignType`. -/
def IsBisubmodular {V : Type*} (f : (V → SignType) → WithTop ℝ) : Prop :=
  f 0 = 0 ∧ ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y

/-- Definitional unfolding lemma for `IsBisubmodular`. -/
theorem isBisubmodular_def {V : Type*} (f : (V → SignType) → WithTop ℝ) :
    IsBisubmodular f =
      (f 0 = 0 ∧ ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y) := rfl

theorem isBisubmodular_iff {V : Type*} {f : (V → SignType) → WithTop ℝ} :
    IsBisubmodular f ↔
      f 0 = 0 ∧ ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y := Iff.rfl

/-- A bisubmodular function vanishes at `0`. -/
theorem IsBisubmodular.map_zero {V : Type*} {f : (V → SignType) → WithTop ℝ}
    (hf : IsBisubmodular f) : f 0 = 0 := hf.1

/-- The bisubmodular inequality for `IsBisubmodular f`. -/
theorem IsBisubmodular.submod {V : Type*} {f : (V → SignType) → WithTop ℝ}
    (hf : IsBisubmodular f) (x y : V → SignType) :
    f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y := hf.2 x y

/-- An integer-valued function `f : (V → SignType) → WithTop ℤ` is *bisubmodular* if `f 0 = 0` and
`f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y` for all `x, y : V → SignType`. -/
def IsIntBisubmodular {V : Type*} (f : (V → SignType) → WithTop ℤ) : Prop :=
  f 0 = 0 ∧ ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y

/-- Definitional unfolding lemma for `IsIntBisubmodular`. -/
theorem isIntBisubmodular_def {V : Type*} (f : (V → SignType) → WithTop ℤ) :
    IsIntBisubmodular f =
      (f 0 = 0 ∧ ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y) := rfl

theorem isIntBisubmodular_iff {V : Type*} {f : (V → SignType) → WithTop ℤ} :
    IsIntBisubmodular f ↔
      f 0 = 0 ∧ ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y := Iff.rfl

/-- An integer bisubmodular function vanishes at `0`. -/
theorem IsIntBisubmodular.map_zero {V : Type*} {f : (V → SignType) → WithTop ℤ}
    (hf : IsIntBisubmodular f) : f 0 = 0 := hf.1

/-- The bisubmodular inequality for `IsIntBisubmodular f`. -/
theorem IsIntBisubmodular.submod {V : Type*} {f : (V → SignType) → WithTop ℤ}
    (hf : IsIntBisubmodular f) (x y : V → SignType) :
    f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y := hf.2 x y

/-- Cast an integer-valued extended function `(V → SignType) → WithTop ℤ` to `WithTop ℝ`. -/
def castIntBisubFun {V : Type*} (f : (V → SignType) → WithTop ℤ) :
    (V → SignType) → WithTop ℝ := fun x ↦ (f x).map (Int.cast : ℤ → ℝ)

/-- Definitional unfolding lemma for `castIntBisubFun`. -/
theorem castIntBisubFun_def {V : Type*} (f : (V → SignType) → WithTop ℤ) :
    castIntBisubFun f = fun x ↦ (f x).map (Int.cast : ℤ → ℝ) := rfl
@[simp, grind =] theorem castIntBisubFun_apply {V : Type*} (f : (V → SignType) → WithTop ℤ)
    (x : V → SignType) : castIntBisubFun f x = (f x).map (Int.cast : ℤ → ℝ) := rfl

theorem castIntBisubFun_eq_top_iff {V : Type*} {f : (V → SignType) → WithTop ℤ}
    {x : V → SignType} : castIntBisubFun f x = ⊤ ↔ f x = ⊤ := by simp [castIntBisubFun]

/-- Casting an integer bisubmodular function preserves `f 0 = 0`. -/
theorem IsIntBisubmodular.castIntBisubFun_zero {V : Type*}
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    castIntBisubFun f 0 = 0 := by simp [castIntBisubFun, hf.1]

theorem coe_le_castIntBisubFun_iff {V : Type*} {f : (V → SignType) → WithTop ℤ}
    {x : V → SignType} {z : ℤ} :
    ((z : ℝ) : WithTop ℝ) ≤ castIntBisubFun f x ↔ (z : WithTop ℤ) ≤ f x := by
  cases h : f x <;> simp [castIntBisubFun, h]

/-- Casting an integer bisubmodular function to `WithTop ℝ` preserves bisubmodularity. -/
theorem IsIntBisubmodular.isBisubmodular_castIntBisubFun {V : Type*}
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    IsBisubmodular (castIntBisubFun f) := by
  refine ⟨hf.castIntBisubFun_zero, fun x y ↦ ?_⟩
  have hsub := hf.2 x y
  cases h1 : f (vecSqcap x y) <;> cases h2 : f (vecSqcup x y) <;>
    cases h3 : f x <;> cases h4 : f y
  all_goals first
    | (simp [castIntBisubFun, h1, h2, h3, h4] at hsub ⊢; done)
    | (simp only [castIntBisubFun_apply, h1, h2, h3, h4, WithTop.map_coe, ← WithTop.coe_add,
        WithTop.coe_le_coe] at hsub ⊢; exact_mod_cast hsub)

section Polyhedra

variable {V : Type*} [Fintype V]

/-- The bisubmodular polyhedron `P(f) ⊆ V → ℝ` associated with `f : (V → SignType) → WithTop ℝ`. -/
def bisubmodularPolyhedron (f : (V → SignType) → WithTop ℝ) : Set (V → ℝ) :=
  {p | ∀ x : V → SignType, ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ f x}

/-- Definitional unfolding lemma for `bisubmodularPolyhedron`. -/
theorem bisubmodularPolyhedron_def (f : (V → SignType) → WithTop ℝ) :
    bisubmodularPolyhedron f =
      {p | ∀ x : V → SignType, ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ f x} := rfl
@[simp, grind =] theorem mem_bisubmodularPolyhedron_iff {f : (V → SignType) → WithTop ℝ}
    {p : V → ℝ} : p ∈ bisubmodularPolyhedron f ↔
      ∀ x : V → SignType, ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ f x := Iff.rfl

/-- The bisubmodular polyhedron `P(f) ⊆ V → ℝ` associated with an integer-valued function
`f : (V → SignType) → WithTop ℤ`. -/
def intBisubmodularPolyhedron (f : (V → SignType) → WithTop ℤ) : Set (V → ℝ) :=
  bisubmodularPolyhedron (castIntBisubFun f)

/-- Definitional unfolding lemma for `intBisubmodularPolyhedron`. -/
theorem intBisubmodularPolyhedron_def (f : (V → SignType) → WithTop ℤ) :
    intBisubmodularPolyhedron f = bisubmodularPolyhedron (castIntBisubFun f) := rfl
@[simp, grind =] theorem mem_intBisubmodularPolyhedron_iff {f : (V → SignType) → WithTop ℤ}
    {p : V → ℝ} : p ∈ intBisubmodularPolyhedron f ↔
      ∀ x : V → SignType, ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ castIntBisubFun f x := Iff.rfl

/-- Integer membership criterion for `intBisubmodularPolyhedron f`. -/
theorem mem_intBisubmodularPolyhedron_intCast_iff {f : (V → SignType) → WithTop ℤ}
    {p : V → ℤ} : Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f ↔
      ∀ x : V → SignType, ((p ⬝ᵥ signVecInt x : ℤ) : WithTop ℤ) ≤ f x := by
  simp only [mem_intBisubmodularPolyhedron_iff]; refine forall_congr' fun x ↦ ?_
  rw [show Pi.intCastAddMonoidHom V p ⬝ᵥ signVecReal x = ((p ⬝ᵥ signVecInt x : ℤ) : ℝ) by
    simp [dotProduct, signVecReal, signVecInt], coe_le_castIntBisubFun_iff]

/-- Every bisubmodular polyhedron `bisubmodularPolyhedron f` is convex. -/
theorem convex_bisubmodularPolyhedron (f : (V → SignType) → WithTop ℝ) :
    Convex ℝ (bisubmodularPolyhedron f) := by
  intro p hp q hq a b ha hb hab x
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  cases hfx : f x with
  | top => exact le_top
  | coe c =>
    have hpx := hp x; have hqx := hq x
    rw [hfx, WithTop.coe_le_coe] at hpx hqx; rw [WithTop.coe_le_coe]
    calc a * (p ⬝ᵥ signVecReal x) + b * (q ⬝ᵥ signVecReal x)
        ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hqx hb)
      _ = c := by rw [← add_mul, hab, one_mul]

/-- Every bisubmodular polyhedron `intBisubmodularPolyhedron f` is convex. -/
theorem convex_intBisubmodularPolyhedron (f : (V → SignType) → WithTop ℤ) :
    Convex ℝ (intBisubmodularPolyhedron f) := convex_bisubmodularPolyhedron (castIntBisubFun f)

/-- Every bisubmodular polyhedron `bisubmodularPolyhedron f` is closed in `V → ℝ`. -/
theorem isClosed_bisubmodularPolyhedron (f : (V → SignType) → WithTop ℝ) :
    IsClosed (bisubmodularPolyhedron f) := by
  rw [show bisubmodularPolyhedron f =
      ⋂ x : V → SignType, {p : V → ℝ | ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ f x} by ext; simp]
  refine isClosed_iInter fun x ↦ ?_; cases hfx : f x with
  | top => rw [show {p : V → ℝ | ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ ⊤} = Set.univ by
      ext; simp]; exact isClosed_univ
  | coe c =>
    rw [show {p : V → ℝ | ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) ≤ (c : WithTop ℝ)} =
      {p : V → ℝ | p ⬝ᵥ signVecReal x ≤ c} by ext; simp]
    exact isClosed_le (by simp only [dotProduct]; continuity) continuous_const

/-- Every bisubmodular polyhedron `intBisubmodularPolyhedron f` is closed in `V → ℝ`. -/
theorem isClosed_intBisubmodularPolyhedron (f : (V → SignType) → WithTop ℤ) :
    IsClosed (intBisubmodularPolyhedron f) := isClosed_bisubmodularPolyhedron (castIntBisubFun f)

/-- A set `P ⊆ V → ℝ` is an *integral bisubmodular polyhedron* if `P = intBisubmodularPolyhedron f`
for some integer-valued bisubmodular function `f : (V → SignType) → WithTop ℤ`. -/
def IsIntegralBisubmodularPolyhedron (P : Set (V → ℝ)) : Prop :=
  ∃ f : (V → SignType) → WithTop ℤ, IsIntBisubmodular f ∧ P = intBisubmodularPolyhedron f

/-- Definitional unfolding lemma for `IsIntegralBisubmodularPolyhedron`. -/
theorem isIntegralBisubmodularPolyhedron_def (P : Set (V → ℝ)) :
    IsIntegralBisubmodularPolyhedron P =
      ∃ f : (V → SignType) → WithTop ℤ, IsIntBisubmodular f ∧ P = intBisubmodularPolyhedron f := rfl

/-- Every integral bisubmodular polyhedron is convex. -/
theorem IsIntegralBisubmodularPolyhedron.convex {P : Set (V → ℝ)}
    (hP : IsIntegralBisubmodularPolyhedron P) : Convex ℝ P := by
  rcases hP with ⟨f, _, rfl⟩; exact convex_intBisubmodularPolyhedron f

/-- Every integral bisubmodular polyhedron is closed. -/
theorem IsIntegralBisubmodularPolyhedron.isClosed {P : Set (V → ℝ)}
    (hP : IsIntegralBisubmodularPolyhedron P) : IsClosed P := by
  rcases hP with ⟨f, _, rfl⟩; exact isClosed_intBisubmodularPolyhedron f

/-- A nonempty set `B ⊆ V → ℤ` is *BS-convex* if it is the set of integer points of an integral
bisubmodular polyhedron. -/
def IsBSConvexSet (B : Set (V → ℤ)) : Prop :=
  B.Nonempty ∧ ∃ f : (V → SignType) → WithTop ℤ,
    IsIntBisubmodular f ∧ B = {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f}

/-- Definitional unfolding lemma for `IsBSConvexSet`. -/
theorem isBSConvexSet_def (B : Set (V → ℤ)) : IsBSConvexSet B = (B.Nonempty ∧
    ∃ f : (V → SignType) → WithTop ℤ, IsIntBisubmodular f ∧
      B = {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f}) := rfl

/-- A BS-convex set is nonempty. -/
theorem IsBSConvexSet.nonempty {B : Set (V → ℤ)} (hB : IsBSConvexSet B) : B.Nonempty := hB.1

/-- Characterization of `IsBSConvexSet B` as `B.Nonempty` together with
`Pi.intCastAddMonoidHom V '' B = intBisubmodularPolyhedron f ∩ intPoints V`. -/
theorem isBSConvexSet_iff_exists_image_eq {B : Set (V → ℤ)} :
    IsBSConvexSet B ↔
      B.Nonempty ∧ ∃ f : (V → SignType) → WithTop ℤ, IsIntBisubmodular f ∧
        Pi.intCastAddMonoidHom V '' B = intBisubmodularPolyhedron f ∩ intPoints V := by
  have hinj : Function.Injective (Pi.intCastAddMonoidHom V) :=
    fun _ _ h ↦ funext fun u ↦ Int.cast_injective (congrFun h u)
  refine and_congr_right fun _ ↦ exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hB; ext x; constructor
    · rintro ⟨p, hp, rfl⟩; rw [hB] at hp; exact ⟨hp, ⟨p, rfl⟩⟩
    · rintro ⟨hx, ⟨p, rfl⟩⟩; refine ⟨p, ?_, rfl⟩; rw [hB]; exact hx
  · intro himg; ext p; constructor
    · intro hp
      have hx : Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f ∩ intPoints V := by
        rw [← himg]; exact ⟨p, hp, rfl⟩
      exact hx.1
    · intro hp
      have hx : Pi.intCastAddMonoidHom V p ∈ Pi.intCastAddMonoidHom V '' B := by
        rw [himg]; exact ⟨hp, ⟨p, rfl⟩⟩
      rcases hx with ⟨q, hq, hqp⟩
      exact hinj hqp ▸ hq

/-- Every BS-convex set is hole-free. -/
theorem IsBSConvexSet.isHoleFree {B : Set (V → ℤ)} (hB : IsBSConvexSet B) : IsHoleFree B := by
  rcases hB with ⟨_, f, _, rfl⟩; rw [isHoleFree_iff_forall_mem_convexHull]
  exact fun p hp ↦ convexHull_min (by rintro _ ⟨q, hq, rfl⟩; exact hq)
    (convex_intBisubmodularPolyhedron f) hp

/-- The set of active sign constraints at `p : V → ℝ`. -/
def activeSignSet (f : (V → SignType) → WithTop ℝ) (p : V → ℝ) : Set (V → SignType) :=
  {x | ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) = f x}

/-- Definitional unfolding lemma for `activeSignSet`. -/
theorem activeSignSet_def (f : (V → SignType) → WithTop ℝ) (p : V → ℝ) :
    activeSignSet f p = {x | ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) = f x} := rfl
@[simp, grind =] theorem mem_activeSignSet_iff {f : (V → SignType) → WithTop ℝ} {p : V → ℝ}
    {x : V → SignType} :
    x ∈ activeSignSet f p ↔ ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) = f x := Iff.rfl

/-- The zero sign vector is active whenever `f 0 = 0`. -/
theorem zero_mem_activeSignSet {f : (V → SignType) → WithTop ℝ} (hf0 : f 0 = 0)
    (p : V → ℝ) : (0 : V → SignType) ∈ activeSignSet f p := by simp [activeSignSet, hf0]

private lemma vecSqcap_and_vecSqcup_mem_activeSignSet {f : (V → SignType) → WithTop ℝ}
    (hf : IsBisubmodular f) {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f)
    {x y : V → SignType} (hx : x ∈ activeSignSet f p) (hy : y ∈ activeSignSet f p) :
    vecSqcap x y ∈ activeSignSet f p ∧ vecSqcup x y ∈ activeSignSet f p := by
  have h1 := hp (vecSqcap x y); have h2 := hp (vecSqcup x y)
  have hsum : f (vecSqcap x y) + f (vecSqcup x y) ≤
      ((p ⬝ᵥ signVecReal x + p ⬝ᵥ signVecReal y : ℝ) : WithTop ℝ) := by
    have hfx : f x = ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) := hx.symm
    have hfy : f y = ((p ⬝ᵥ signVecReal y : ℝ) : WithTop ℝ) := hy.symm
    simpa [hfx, hfy, ← WithTop.coe_add] using hf.2 x y
  rw [← dotProduct_vecSqcap_add_vecSqcup p x y, WithTop.coe_add] at hsum
  have hne1 : f (vecSqcap x y) ≠ ⊤ := fun ht ↦ by
    rw [ht, WithTop.top_add] at hsum; exact not_le_of_gt (WithTop.coe_lt_top _) hsum
  have hne2 : f (vecSqcup x y) ≠ ⊤ := fun ht ↦ by
    rw [ht, WithTop.add_top] at hsum; exact not_le_of_gt (WithTop.coe_lt_top _) hsum
  lift f (vecSqcap x y) to ℝ using hne1 with c₁ hc₁
  lift f (vecSqcup x y) to ℝ using hne2 with c₂ hc₂
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hsum
  rw [WithTop.coe_le_coe] at h1 h2
  exact ⟨by rw [mem_activeSignSet_iff, ← hc₁, WithTop.coe_eq_coe]; linarith,
    by rw [mem_activeSignSet_iff, ← hc₂, WithTop.coe_eq_coe]; linarith⟩

/-- Active constraints at `p ∈ P(f)` are closed under `vecSqcap`. -/
theorem vecSqcap_mem_activeSignSet {f : (V → SignType) → WithTop ℝ} (hf : IsBisubmodular f)
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) {x y : V → SignType}
    (hx : x ∈ activeSignSet f p) (hy : y ∈ activeSignSet f p) :
    vecSqcap x y ∈ activeSignSet f p := (vecSqcap_and_vecSqcup_mem_activeSignSet hf hp hx hy).1

/-- Active constraints at `p ∈ P(f)` are closed under `vecSqcup`. -/
theorem vecSqcup_mem_activeSignSet {f : (V → SignType) → WithTop ℝ} (hf : IsBisubmodular f)
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) {x y : V → SignType}
    (hx : x ∈ activeSignSet f p) (hy : y ∈ activeSignSet f p) :
    vecSqcup x y ∈ activeSignSet f p := (vecSqcap_and_vecSqcup_mem_activeSignSet hf hp hx hy).2

/-- The minimal active sign vector `dep(p, u, s)` satisfying `x u = s`, or `0` if empty. -/
noncomputable def depSign (f : (V → SignType) → WithTop ℝ) (p : V → ℝ) (u : V)
    (s : SignType) : V → SignType := setSqcap {x ∈ activeSignSet f p | x u = s}

/-- Definitional unfolding lemma for `depSign`. -/
theorem depSign_def (f : (V → SignType) → WithTop ℝ) (p : V → ℝ) (u : V) (s : SignType) :
    depSign f p u s = setSqcap {x ∈ activeSignSet f p | x u = s} := rfl

/-- If `s ≠ 0`, `depSign f p u s = 0` iff no active constraint has `x u = s`. -/
theorem depSign_eq_zero_iff {f : (V → SignType) → WithTop ℝ} (hf : IsBisubmodular f)
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) {u : V} {s : SignType} (hs : s ≠ 0) :
    depSign f p u s = 0 ↔ {x ∈ activeSignSet f p | x u = s} = ∅ := by
  constructor
  · intro h0; by_contra hne
    have hsu := (setSqcap_mem_of_finite_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne)
      fun x hx y hy ↦ ⟨vecSqcap_mem_activeSignSet hf hp hx.1 hy.1, by simp [hx.2, hy.2]⟩).2
    change depSign f p u s u = s at hsu; rw [h0] at hsu; exact hs hsu.symm
  · intro hempty; change setSqcap {x ∈ activeSignSet f p | x u = s} = 0; rw [hempty, setSqcap_empty]

/-- When `{x ∈ activeSignSet f p | x u = s}` is nonempty, `depSign f p u s` belongs to it. -/
theorem depSign_mem_activeSignSet_of_nonempty {f : (V → SignType) → WithTop ℝ}
    (hf : IsBisubmodular f) {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) {u : V}
    {s : SignType} (hne : {x ∈ activeSignSet f p | x u = s}.Nonempty) :
    depSign f p u s ∈ activeSignSet f p ∧ depSign f p u s u = s :=
  setSqcap_mem_of_finite_of_nonempty hne fun x hx y hy ↦
    ⟨vecSqcap_mem_activeSignSet hf hp hx.1 hy.1, by simp [hx.2, hy.2]⟩

/-- Every active sign vector `x` with `x u = s` satisfies `depSign f p u s ⪯ x`. -/
theorem depSign_signVecLe_of_mem {f : (V → SignType) → WithTop ℝ} {p : V → ℝ} {u : V}
    {s : SignType} {x : V → SignType} (hx : x ∈ activeSignSet f p) (hxu : x u = s) :
    SignVecLe (depSign f p u s) x := setSqcap_signVecLe_of_mem ⟨hx, hxu⟩

/-- Transitivity of sign dependence: if `e_{u,su} ⪯ dep(p, v, sv)` (with `su, sv ≠ 0`), then
`e_{u,su} ⪯ dep(p, u, su) ⪯ dep(p, v, sv)`. -/
theorem depSign_trans [DecidableEq V] {f : (V → SignType) → WithTop ℝ} (hf : IsBisubmodular f)
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) {u v : V} {su sv : SignType}
    (hsu : su ≠ 0) (_hsv : sv ≠ 0) (hle : SignVecLe (Pi.single u su) (depSign f p v sv)) :
    SignVecLe (Pi.single u su) (depSign f p u su) ∧
      SignVecLe (depSign f p u su) (depSign f p v sv) := by
  have hne_v : {x ∈ activeSignSet f p | x v = sv}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hempty
    have hzero : depSign f p v sv = 0 := by
      change setSqcap {x ∈ activeSignSet f p | x v = sv} = 0; rw [hempty, setSqcap_empty]
    rw [hzero, signVecLe_zero_iff] at hle; exact hsu (by simpa using congrFun hle u)
  have hv_mem := depSign_mem_activeSignSet_of_nonempty hf hp hne_v
  have hvu : depSign f p v sv u = su := (single_signVecLe_iff hsu).mp hle
  have hu_mem := depSign_mem_activeSignSet_of_nonempty hf hp ⟨depSign f p v sv, hv_mem.1, hvu⟩
  exact ⟨(single_signVecLe_iff hsu).mpr hu_mem.2, depSign_signVecLe_of_mem hv_mem.1 hvu⟩

end Polyhedra

end Bisubmodular

end Papers.arxiv_2303_06320
