module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04747.TernaryRingCore.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Tactic.Abel

/-!
# Chajda–Halaš `0`-Ideal Terms, Congruence Correspondence, Iterative Closure, and Ring Ideals

This module completes the core algebraic and universal-algebraic infrastructure for ternary rings
from Guram Samsonadze and Dali Zangurashvili, *Descent in the dual category of ternary rings*
(`arXiv:2308.04747v1`), under standard Lean axioms, re-exporting `TernaryRingCore.Basic` and
establishing: the Chajda–Halaš `0`-ideal terms `τ₁, τ₂, τ₃`; `0`-ideal determinacy and the order
isomorphism between congruences on a ternary ring and nonempty `τ`-closed subsets; countable
iterative `0`-ideal generation; and the exact identification of universal-algebraic `0`-ideals on
`TernaryRing.ofRing R` with ring-theoretic two-sided ideals (`TwoSidedIdeal R`) and commutative
ring ideals (`Ideal R`).

## Main declarations

- `Papers.«arxiv-2308.04747».tau1Term`, `Papers.«arxiv-2308.04747».tau2Term`,
  `Papers.«arxiv-2308.04747».tau3Term`, `Papers.«arxiv-2308.04747».tau1`,
  `Papers.«arxiv-2308.04747».tau2`, `Papers.«arxiv-2308.04747».tau3`:
  syntactic and semantic Chajda–Halaš `0`-ideal terms, their `0`-annihilation laws, and
  homomorphism equivariance.
- `Papers.«arxiv-2308.04747».IsTauClosed`,
  `Papers.«arxiv-2308.04747».zero_mem_of_isTauClosed`,
  `Papers.«arxiv-2308.04747».congruenceOfTauClosed`,
  `Papers.«arxiv-2308.04747».ternZeroClass`,
  `Papers.«arxiv-2308.04747».congruence_ext_ternZeroClass`,
  `Papers.«arxiv-2308.04747».existsUnique_congruence_ternZeroClass_eq_iff`,
  `Papers.«arxiv-2308.04747».congruenceOrderIsoTauClosed`:
  characterization of universal-algebraic `0`-ideals via `τ₁, τ₂, τ₃`, `0`-ideal determinacy of the
  variety of ternary rings, and the congruence lattice order isomorphism.
- `Papers.«arxiv-2308.04747».tauIterStep`, `Papers.«arxiv-2308.04747».tauIter`,
  `Papers.«arxiv-2308.04747».isTauClosed_iUnion_tauIter`,
  `Papers.«arxiv-2308.04747».iUnion_tauIter_subset_of_isTauClosed`:
  countable ascending `τ`-closure generating the least `0`-ideal containing any nonempty subset.
- `Papers.«arxiv-2308.04747».tau1_ofRing`, `Papers.«arxiv-2308.04747».tau2_ofRing`,
  `Papers.«arxiv-2308.04747».tau3_ofRing`,
  `Papers.«arxiv-2308.04747».isTauClosed_ofRing_iff_twoSidedIdeal`,
  `Papers.«arxiv-2308.04747».nonempty_and_isTauClosed_ofRing_iff_twoSidedIdeal`,
  `Papers.«arxiv-2308.04747».isTauClosed_ofCommRing_iff_ideal`,
  `Papers.«arxiv-2308.04747».nonempty_and_isTauClosed_ofCommRing_iff_ideal`:
  evaluation of `τ₁, τ₂, τ₃` in associative unital rings and identification of `0`-ideals with
  ring-theoretic ideals.

## Source correspondence

- Specification file: `main.tex`
- Lines 232–255 (Theorems 3.4–3.5 and iterative `0`-ideal closure (3.5)):
  `tau1Term`, `tau2Term`, `tau3Term`, `tau1`, `tau2`, `tau3`, `IsTauClosed`,
  `zero_mem_of_isTauClosed`, `congruenceOfTauClosed`, `ternZeroClass`,
  `congruence_ext_ternZeroClass`, `existsUnique_congruence_ternZeroClass_eq_iff`,
  `congruenceOrderIsoTauClosed`, `tauIterStep`, `tauIter`, `isTauClosed_iUnion_tauIter`,
  `iUnion_tauIter_subset_of_isTauClosed`.
- Lines 277–286 (ring evaluations of `τ₁, τ₂, τ₃` and Lemma 4.1):
  `tau1_ofRing`, `tau2_ofRing`, `tau3_ofRing`, `isTauClosed_ofRing_iff_twoSidedIdeal`,
  `nonempty_and_isTauClosed_ofRing_iff_twoSidedIdeal`, `isTauClosed_ofCommRing_iff_ideal`,
  `nonempty_and_isTauClosed_ofCommRing_iff_ideal`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open FirstOrder FirstOrder.Language

universe u

/-! ### Section 4: Chajda–Halaš `0`-Ideal Terms, Congruences, Iterative Closure, and Rings -/

/-- First syntactic Chajda–Halaš `0`-ideal term `τ₁(x₀, y₀) = q(1, t(1, x₀, y₀), x₀)`. -/
def tau1Term : ternLang.Term (Fin 1 ⊕ Fin 1) :=
  rquotOpTerm ternOneTerm
    (ternOpTerm ternOneTerm (.var (.inl 0)) (.var (.inr 0))) (.var (.inl 0))
/-- Definitional unfolding of `tau1Term`. -/
theorem tau1Term_def :
    tau1Term =
      rquotOpTerm ternOneTerm
        (ternOpTerm ternOneTerm (.var (.inl 0)) (.var (.inr 0))) (.var (.inl 0)) := rfl

/-- Second syntactic Chajda–Halaš `0`-ideal term
`τ₂(x₀, x₁, x₂, y₀) = q(1, x₂, q(x₀, x₁, t(1, t(x₀, x₁, x₂), y₀)))`. -/
def tau2Term : ternLang.Term (Fin 3 ⊕ Fin 1) :=
  rquotOpTerm ternOneTerm (.var (.inl 2))
    (rquotOpTerm (.var (.inl 0)) (.var (.inl 1))
      (ternOpTerm ternOneTerm
        (ternOpTerm (.var (.inl 0)) (.var (.inl 1)) (.var (.inl 2))) (.var (.inr 0))))
/-- Definitional unfolding of `tau2Term`. -/
theorem tau2Term_def :
    tau2Term =
      rquotOpTerm ternOneTerm (.var (.inl 2))
        (rquotOpTerm (.var (.inl 0)) (.var (.inl 1))
          (ternOpTerm ternOneTerm
            (ternOpTerm (.var (.inl 0)) (.var (.inl 1)) (.var (.inl 2))) (.var (.inr 0)))) := rfl

/-- Third syntactic Chajda–Halaš `0`-ideal term
`τ₃(x₀, x₁, x₂, y₀, y₁, y₂) = q(1, t(x₀, x₁, x₂), t(t(1, x₀, y₀), t(1, x₁, y₁), t(1, x₂, y₂)))`. -/
def tau3Term : ternLang.Term (Fin 3 ⊕ Fin 3) :=
  rquotOpTerm ternOneTerm
    (ternOpTerm (.var (.inl 0)) (.var (.inl 1)) (.var (.inl 2)))
    (ternOpTerm
      (ternOpTerm ternOneTerm (.var (.inl 0)) (.var (.inr 0)))
      (ternOpTerm ternOneTerm (.var (.inl 1)) (.var (.inr 1)))
      (ternOpTerm ternOneTerm (.var (.inl 2)) (.var (.inr 2))))
/-- Definitional unfolding of `tau3Term`. -/
theorem tau3Term_def :
    tau3Term =
      rquotOpTerm ternOneTerm
        (ternOpTerm (.var (.inl 0)) (.var (.inl 1)) (.var (.inl 2)))
        (ternOpTerm
          (ternOpTerm ternOneTerm (.var (.inl 0)) (.var (.inr 0)))
          (ternOpTerm ternOneTerm (.var (.inl 1)) (.var (.inr 1)))
          (ternOpTerm ternOneTerm (.var (.inl 2)) (.var (.inr 2)))) := rfl

/-- Semantic Chajda–Halaš operation `τ₁(x, y) = q(1, t(1, x, y), x)` on `[TernaryRing R]`. -/
def tau1 {R : Type*} [TernaryRing R] (x y : R) : R :=
  TernaryRing.rquot 1 (TernaryRing.tern 1 x y) x
/-- Definitional unfolding of `tau1`. -/
theorem tau1_def {R : Type*} [TernaryRing R] (x y : R) :
    tau1 x y = TernaryRing.rquot 1 (TernaryRing.tern 1 x y) x := rfl
/-- Semantic Chajda–Halaš operation
`τ₂(x₁, x₂, x₃, y) = q(1, x₃, q(x₁, x₂, t(1, t(x₁, x₂, x₃), y)))` on `[TernaryRing R]`. -/
def tau2 {R : Type*} [TernaryRing R] (x₁ x₂ x₃ y : R) : R :=
  TernaryRing.rquot 1 x₃
    (TernaryRing.rquot x₁ x₂ (TernaryRing.tern 1 (TernaryRing.tern x₁ x₂ x₃) y))
/-- Definitional unfolding of `tau2`. -/
theorem tau2_def {R : Type*} [TernaryRing R] (x₁ x₂ x₃ y : R) :
    tau2 x₁ x₂ x₃ y =
      TernaryRing.rquot 1 x₃
        (TernaryRing.rquot x₁ x₂ (TernaryRing.tern 1 (TernaryRing.tern x₁ x₂ x₃) y)) := rfl
/-- Semantic Chajda–Halaš operation
`τ₃(x₁, x₂, x₃, y₁, y₂, y₃) = q(1, t(x₁, x₂, x₃), t(t(1, x₁, y₁), t(1, x₂, y₂), t(1, x₃, y₃)))`
on `[TernaryRing R]`. -/
def tau3 {R : Type*} [TernaryRing R] (x₁ x₂ x₃ y₁ y₂ y₃ : R) : R :=
  TernaryRing.rquot 1 (TernaryRing.tern x₁ x₂ x₃)
    (TernaryRing.tern (TernaryRing.tern 1 x₁ y₁)
      (TernaryRing.tern 1 x₂ y₂) (TernaryRing.tern 1 x₃ y₃))
/-- Definitional unfolding of `tau3`. -/
theorem tau3_def {R : Type*} [TernaryRing R] (x₁ x₂ x₃ y₁ y₂ y₃ : R) :
    tau3 x₁ x₂ x₃ y₁ y₂ y₃ =
      TernaryRing.rquot 1 (TernaryRing.tern x₁ x₂ x₃)
        (TernaryRing.tern (TernaryRing.tern 1 x₁ y₁)
          (TernaryRing.tern 1 x₂ y₂) (TernaryRing.tern 1 x₃ y₃)) := rfl

/-- Realization of `tau1Term` agrees with `tau1`. -/
@[simp, grind =] theorem realize_tau1Term {R : Type*} [TernaryRing R] (v : Fin 1 ⊕ Fin 1 → R) :
    tau1Term.realize v = tau1 (v (.inl 0)) (v (.inr 0)) := by simp [tau1Term, tau1]
/-- Realization of `tau2Term` agrees with `tau2`. -/
@[simp, grind =] theorem realize_tau2Term {R : Type*} [TernaryRing R] (v : Fin 3 ⊕ Fin 1 → R) :
    tau2Term.realize v = tau2 (v (.inl 0)) (v (.inl 1)) (v (.inl 2)) (v (.inr 0)) := by
  simp [tau2Term, tau2]
/-- Realization of `tau3Term` agrees with `tau3`. -/
@[simp, grind =] theorem realize_tau3Term {R : Type*} [TernaryRing R] (v : Fin 3 ⊕ Fin 3 → R) :
    tau3Term.realize v =
      tau3 (v (.inl 0)) (v (.inl 1)) (v (.inl 2))
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) := by simp [tau3Term, tau3]

/-- Gumm–Ursini `0`-ideal term law for `tau1`: `τ₁(x, 0) = 0`. -/
@[simp, grind =] theorem tau1_zero {R : Type*} [TernaryRing R] (x : R) : tau1 x 0 = 0 := by
  simp [tau1]
/-- Gumm–Ursini `0`-ideal term law for `tau2`: `τ₂(x₁, x₂, x₃, 0) = 0`. -/
@[simp, grind =] theorem tau2_zero {R : Type*} [TernaryRing R] (x₁ x₂ x₃ : R) :
    tau2 x₁ x₂ x₃ 0 = 0 := by simp [tau2]
/-- Gumm–Ursini `0`-ideal term law for `tau3`: `τ₃(x₁, x₂, x₃, 0, 0, 0) = 0`. -/
@[simp, grind =] theorem tau3_zero {R : Type*} [TernaryRing R] (x₁ x₂ x₃ : R) :
    tau3 x₁ x₂ x₃ 0 0 0 = 0 := by simp [tau3]

/-- Ternary ring homomorphisms commute with `tau1`. -/
@[simp, grind =] theorem TernaryRingHom.map_tau1 {R S : Type*} [TernaryRing R] [TernaryRing S]
    (f : TernaryRingHom R S) (x y : R) : f (tau1 x y) = tau1 (f x) (f y) := by simp [tau1]
/-- Ternary ring homomorphisms commute with `tau2`. -/
@[simp, grind =] theorem TernaryRingHom.map_tau2 {R S : Type*} [TernaryRing R] [TernaryRing S]
    (f : TernaryRingHom R S) (x₁ x₂ x₃ y : R) :
    f (tau2 x₁ x₂ x₃ y) = tau2 (f x₁) (f x₂) (f x₃) (f y) := by simp [tau2]
/-- Ternary ring homomorphisms commute with `tau3`. -/
@[simp, grind =] theorem TernaryRingHom.map_tau3 {R S : Type*} [TernaryRing R] [TernaryRing S]
    (f : TernaryRingHom R S) (x₁ x₂ x₃ y₁ y₂ y₃ : R) :
    f (tau3 x₁ x₂ x₃ y₁ y₂ y₃) = tau3 (f x₁) (f x₂) (f x₃) (f y₁) (f y₂) (f y₃) := by simp [tau3]

/-- Closure predicate characterizing Chajda–Halaš `0`-ideals: `I` is closed under `tau1`, `tau2`,
and `tau3` for arbitrary parameters `a₁, a₂, a₃ : R` and elements `h₁, h₂, h₃ ∈ I`. -/
def IsTauClosed {R : Type*} [TernaryRing R] (I : Set R) : Prop :=
  ∀ a₁ a₂ a₃ : R, ∀ h₁ h₂ h₃ : R, h₁ ∈ I → h₂ ∈ I → h₃ ∈ I →
    tau1 a₁ h₁ ∈ I ∧ tau2 a₁ a₂ a₃ h₁ ∈ I ∧ tau3 a₁ a₂ a₃ h₁ h₂ h₃ ∈ I

/-- Definitional unfolding of `IsTauClosed`. -/
theorem isTauClosed_def {R : Type*} [TernaryRing R] (I : Set R) :
    IsTauClosed I = (∀ a₁ a₂ a₃ : R, ∀ h₁ h₂ h₃ : R, h₁ ∈ I → h₂ ∈ I → h₃ ∈ I →
      tau1 a₁ h₁ ∈ I ∧ tau2 a₁ a₂ a₃ h₁ ∈ I ∧ tau3 a₁ a₂ a₃ h₁ h₂ h₃ ∈ I) := rfl
/-- Closure of `I` under `tau1`. -/
theorem IsTauClosed.tau1_mem {R : Type*} [TernaryRing R] {I : Set R} (hI : IsTauClosed I)
    (a : R) {h : R} (hh : h ∈ I) : tau1 a h ∈ I := (hI a a a h h h hh hh hh).1
/-- Closure of `I` under `tau2`. -/
theorem IsTauClosed.tau2_mem {R : Type*} [TernaryRing R] {I : Set R} (hI : IsTauClosed I)
    (a₁ a₂ a₃ : R) {h : R} (hh : h ∈ I) : tau2 a₁ a₂ a₃ h ∈ I := (hI a₁ a₂ a₃ h h h hh hh hh).2.1
/-- Closure of `I` under `tau3`. -/
theorem IsTauClosed.tau3_mem {R : Type*} [TernaryRing R] {I : Set R} (hI : IsTauClosed I)
    (a₁ a₂ a₃ : R) {h₁ h₂ h₃ : R} (hh₁ : h₁ ∈ I) (hh₂ : h₂ ∈ I) (hh₃ : h₃ ∈ I) :
    tau3 a₁ a₂ a₃ h₁ h₂ h₃ ∈ I := (hI a₁ a₂ a₃ h₁ h₂ h₃ hh₁ hh₂ hh₃).2.2

/-- Every nonempty `τ`-closed subset `I` of a ternary ring `R` contains `0`. -/
theorem zero_mem_of_isTauClosed {R : Type*} [TernaryRing R] {I : Set R}
    (hI_ne : I.Nonempty) (hI : IsTauClosed I) : (0 : R) ∈ I := by
  obtain ⟨h₀, hh₀⟩ := hI_ne
  let y₂ : R := tau1 0 h₀
  have hy₂ : y₂ ∈ I := hI.tau1_mem 0 hh₀
  let y₃ : R := tau1 0 y₂
  have hy₃ : y₃ ∈ I := hI.tau1_mem 0 hy₂
  have hy₂_eq : TernaryRing.tern 1 h₀ y₂ = 0 := by simp [y₂, tau1]
  have hy₃_eq : TernaryRing.tern 1 y₂ y₃ = 0 := by simp [y₃, tau1]
  have htau3 : tau3 1 h₀ y₂ h₀ y₂ y₃ = 0 := by simp [tau3, hy₂_eq, hy₃_eq]
  rw [← htau3]
  exact hI.tau3_mem 1 h₀ y₂ hh₀ hy₂ hy₃

/-- The singleton `{0}` is `τ`-closed in every ternary ring. -/
theorem isTauClosed_singleton_zero (R : Type*) [TernaryRing R] : IsTauClosed ({0} : Set R) := by
  rintro a₁ a₂ a₃ _ _ _ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩; simp
/-- The entire carrier `Set.univ` is `τ`-closed in every ternary ring. -/
theorem isTauClosed_univ (R : Type*) [TernaryRing R] : IsTauClosed (Set.univ : Set R) :=
  fun _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩

section CongruenceCharacterization
variable {R : Type u} [TernaryRing R]

private lemma tauRel_refl {I : Set R} (hI_ne : I.Nonempty) (hI : IsTauClosed I) (a : R) :
    TernaryRing.rquot 1 a a ∈ I := by
  rw [one_rquot_self]; exact zero_mem_of_isTauClosed hI_ne hI

private lemma tauRel_symm {I : Set R} (hI : IsTauClosed I) {a b : R}
    (hab : TernaryRing.rquot 1 a b ∈ I) : TernaryRing.rquot 1 b a ∈ I := by
  have hb : b = TernaryRing.tern 1 a (TernaryRing.rquot 1 a b) :=
    (TernaryRing.tern_rquot 1 a b).symm
  have hmem := hI.tau1_mem a hab
  rwa [tau1_def, ← hb] at hmem

private lemma tauRel_tern {I : Set R} (hI : IsTauClosed I) {a₁ a₂ a₃ b₁ b₂ b₃ : R}
    (h₁ : TernaryRing.rquot 1 a₁ b₁ ∈ I) (h₂ : TernaryRing.rquot 1 a₂ b₂ ∈ I)
    (h₃ : TernaryRing.rquot 1 a₃ b₃ ∈ I) :
    TernaryRing.rquot 1 (TernaryRing.tern a₁ a₂ a₃) (TernaryRing.tern b₁ b₂ b₃) ∈ I := by
  simpa only [tau3_def, TernaryRing.tern_rquot] using hI.tau3_mem a₁ a₂ a₃ h₁ h₂ h₃

private lemma tauRel_trans {I : Set R} (hI_ne : I.Nonempty) (hI : IsTauClosed I) {a b c : R}
    (hab : TernaryRing.rquot 1 a b ∈ I) (hbc : TernaryRing.rquot 1 b c ∈ I) :
    TernaryRing.rquot 1 a c ∈ I := by
  have hba : TernaryRing.rquot 1 b a ∈ I := tauRel_symm hI hab
  have hh₂ : TernaryRing.rquot 1 (TernaryRing.rquot 1 b c) 0 ∈ I :=
    tauRel_symm hI (by simpa using hbc)
  have hca : TernaryRing.rquot 1 (TernaryRing.tern 1 b (TernaryRing.rquot 1 b c))
      (TernaryRing.tern 1 a 0) ∈ I :=
    tauRel_tern hI (tauRel_refl hI_ne hI 1) hba hh₂
  rw [TernaryRing.tern_rquot, TernaryRing.one_tern_zero] at hca
  exact tauRel_symm hI hca

private lemma tauRel_rquot_right {I : Set R} (hI : IsTauClosed I) (a₁ a₂ : R) {a₃ b₃ : R}
    (h₃ : TernaryRing.rquot 1 a₃ b₃ ∈ I) :
    TernaryRing.rquot 1 (TernaryRing.rquot a₁ a₂ a₃) (TernaryRing.rquot a₁ a₂ b₃) ∈ I := by
  simpa only [tau2_def, TernaryRing.tern_rquot] using
    hI.tau2_mem a₁ a₂ (TernaryRing.rquot a₁ a₂ a₃) h₃

private lemma tauRel_rquot {I : Set R} (hI_ne : I.Nonempty) (hI : IsTauClosed I)
    {a₁ a₂ a₃ b₁ b₂ b₃ : R}
    (h₁ : TernaryRing.rquot 1 a₁ b₁ ∈ I) (h₂ : TernaryRing.rquot 1 a₂ b₂ ∈ I)
    (h₃ : TernaryRing.rquot 1 a₃ b₃ ∈ I) :
    TernaryRing.rquot 1 (TernaryRing.rquot a₁ a₂ a₃) (TernaryRing.rquot b₁ b₂ b₃) ∈ I := by
  let u : R := TernaryRing.rquot a₁ a₂ b₃
  have h_step1 : TernaryRing.rquot 1 (TernaryRing.rquot a₁ a₂ a₃) u ∈ I :=
    tauRel_rquot_right hI a₁ a₂ h₃
  have h_tern : TernaryRing.rquot 1 (TernaryRing.tern a₁ a₂ u) (TernaryRing.tern b₁ b₂ u) ∈ I :=
    tauRel_tern hI h₁ h₂ (tauRel_refl hI_ne hI u)
  rw [show TernaryRing.tern a₁ a₂ u = b₃ from TernaryRing.tern_rquot a₁ a₂ b₃] at h_tern
  have h_step2 :
      TernaryRing.rquot 1 (TernaryRing.rquot b₁ b₂ (TernaryRing.tern b₁ b₂ u))
        (TernaryRing.rquot b₁ b₂ b₃) ∈ I :=
    tauRel_rquot_right hI b₁ b₂ (tauRel_symm hI h_tern)
  rw [TernaryRing.rquot_tern] at h_step2
  exact tauRel_trans hI_ne hI h_step1 h_step2

/-- Chajda–Halaš congruence `θ_I` associated to a nonempty `τ`-closed subset `I` of `R`, defined by
`θ_I a b ↔ rquot 1 a b ∈ I`. -/
def congruenceOfTauClosed {I : Set R} (hI_ne : I.Nonempty) (hI : IsTauClosed I) :
    ternLang.Congruence R where
  r a b := TernaryRing.rquot 1 a b ∈ I
  iseqv := by
    exact { refl := tauRel_refl hI_ne hI, symm := tauRel_symm hI, trans := tauRel_trans hI_ne hI }
  fun_equiv' {_} f {_ _} hxy := by
    cases f
    · exact tauRel_refl hI_ne hI 0
    · exact tauRel_refl hI_ne hI 1
    · exact tauRel_tern hI (hxy 0) (hxy 1) (hxy 2)
    · exact tauRel_rquot hI_ne hI (hxy 0) (hxy 1) (hxy 2)

/-- Relation characterization of `congruenceOfTauClosed`: `θ_I a b ↔ rquot 1 a b ∈ I`. -/
@[simp, grind =] theorem congruenceOfTauClosed_rel {I : Set R}
    (hI_ne : I.Nonempty) (hI : IsTauClosed I) (a b : R) :
    congruenceOfTauClosed hI_ne hI a b ↔ TernaryRing.rquot 1 a b ∈ I := Iff.rfl

/-- Zero-congruence class `{x : R | θ x 0}` (`0`-ideal) of a `ternLang.Congruence` on `R`. -/
def ternZeroClass (θ : ternLang.Congruence R) : Set R := {x : R | θ x 0}
/-- Definitional unfolding of `ternZeroClass`. -/
theorem ternZeroClass_def (θ : ternLang.Congruence R) :
    ternZeroClass θ = {x : R | θ x 0} := rfl
/-- Membership in `ternZeroClass θ` unfolds to `θ x 0`. -/
@[simp, grind =] theorem mem_ternZeroClass_iff (θ : ternLang.Congruence R) (x : R) :
    x ∈ ternZeroClass θ ↔ θ x 0 := Iff.rfl
/-- `0` always belongs to `ternZeroClass θ`. -/
theorem zero_mem_ternZeroClass (θ : ternLang.Congruence R) : (0 : R) ∈ ternZeroClass θ := θ.refl 0
/-- `ternZeroClass θ` is always nonempty. -/
theorem ternZeroClass_nonempty (θ : ternLang.Congruence R) : (ternZeroClass θ).Nonempty :=
  ⟨0, zero_mem_ternZeroClass θ⟩

/-- Every congruence `θ : ternLang.Congruence R` has a `τ`-closed zero-class `{x : R | θ x 0}`. -/
theorem isTauClosed_ternZeroClass (θ : ternLang.Congruence R) :
    IsTauClosed (ternZeroClass θ) := by
  intro a₁ a₂ a₃ h₁ h₂ h₃ hh₁ hh₂ hh₃
  refine ⟨?_, ?_, ?_⟩
  · have hv : ∀ i : Fin 1 ⊕ Fin 1,
        θ (Sum.elim ![a₁] ![h₁] i) (Sum.elim ![a₁] ![(0 : R)] i) := by
      rintro (i | i) <;> fin_cases i <;> dsimp
      · exact θ.refl a₁
      · exact hh₁
    simpa [realize_tau1Term] using θ.realize_term_equiv tau1Term hv
  · have hv : ∀ i : Fin 3 ⊕ Fin 1,
        θ (Sum.elim ![a₁, a₂, a₃] ![h₁] i) (Sum.elim ![a₁, a₂, a₃] ![(0 : R)] i) := by
      rintro (i | i) <;> fin_cases i <;> dsimp
      · exact θ.refl a₁
      · exact θ.refl a₂
      · exact θ.refl a₃
      · exact hh₁
    simpa [realize_tau2Term] using θ.realize_term_equiv tau2Term hv
  · have hv : ∀ i : Fin 3 ⊕ Fin 3,
        θ (Sum.elim ![a₁, a₂, a₃] ![h₁, h₂, h₃] i)
          (Sum.elim ![a₁, a₂, a₃] ![(0 : R), 0, 0] i) := by
      rintro (i | i) <;> fin_cases i <;> dsimp
      · exact θ.refl a₁
      · exact θ.refl a₂
      · exact θ.refl a₃
      · exact hh₁
      · exact hh₂
      · exact hh₃
    simpa [realize_tau3Term] using θ.realize_term_equiv tau3Term hv

/-- Every congruence `θ : ternLang.Congruence R` is completely determined by its `0`-class via
`θ a b ↔ rquot 1 a b ∈ ternZeroClass θ`. -/
theorem congruence_iff_rquot_mem_ternZeroClass (θ : ternLang.Congruence R) (a b : R) :
    θ a b ↔ TernaryRing.rquot 1 a b ∈ ternZeroClass θ := by
  refine ⟨fun hab ↦ ?_, fun hmem ↦ ?_⟩
  · have hq : θ (TernaryRing.rquot 1 a b) (TernaryRing.rquot 1 a a) := by
      refine θ.fun_equiv TernFunc.rquot (x := ![1, a, b]) (y := ![1, a, a]) ?_
      intro i; fin_cases i <;> dsimp
      · exact θ.refl 1
      · exact θ.refl a
      · exact θ.symm hab
    simpa only [one_rquot_self, mem_ternZeroClass_iff] using hq
  · have ht : θ (TernaryRing.tern 1 a (TernaryRing.rquot 1 a b)) (TernaryRing.tern 1 a 0) := by
      refine θ.fun_equiv TernFunc.tern (x := ![1, a, TernaryRing.rquot 1 a b]) (y := ![1, a, 0]) ?_
      intro i; fin_cases i <;> dsimp
      · exact θ.refl 1
      · exact θ.refl a
      · exact hmem
    rw [TernaryRing.tern_rquot, TernaryRing.one_tern_zero] at ht
    exact θ.symm ht

/-- The variety of ternary rings is `0`-ideal determined: two congruences with the same `0`-class
are equal. -/
theorem congruence_ext_ternZeroClass {θ₁ θ₂ : ternLang.Congruence R}
    (h : ternZeroClass θ₁ = ternZeroClass θ₂) : θ₁ = θ₂ := by
  ext a b; rw [congruence_iff_rquot_mem_ternZeroClass, congruence_iff_rquot_mem_ternZeroClass, h]

/-- The `0`-class `{x : R | θ_I x 0}` of `congruenceOfTauClosed hI_ne hI` equals `I`. -/
@[simp, grind =] theorem ternZeroClass_congruenceOfTauClosed {I : Set R}
    (hI_ne : I.Nonempty) (hI : IsTauClosed I) :
    ternZeroClass (congruenceOfTauClosed hI_ne hI) = I := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa [congruenceOfTauClosed_rel] using (congruenceOfTauClosed hI_ne hI).symm hx
  · exact (congruenceOfTauClosed hI_ne hI).symm (by simpa [congruenceOfTauClosed_rel] using hx)

/-- Uniqueness of `congruenceOfTauClosed`: any `θ : ternLang.Congruence R` with `{x | θ x 0} = I`
equals `congruenceOfTauClosed hI_ne hI`. -/
theorem eq_congruenceOfTauClosed_of_ternZeroClass_eq {I : Set R} (hI_ne : I.Nonempty)
    (hI : IsTauClosed I) {θ : ternLang.Congruence R} (hθ : ternZeroClass θ = I) :
    θ = congruenceOfTauClosed hI_ne hI :=
  congruence_ext_ternZeroClass (hθ.trans (ternZeroClass_congruenceOfTauClosed hI_ne hI).symm)

/-- Complete Chajda–Halaš `0`-ideal characterization: a subset `I : Set R` is the `0`-class of a
(unique) congruence on `R` if and only if `I` is nonempty and `IsTauClosed I`. -/
theorem existsUnique_congruence_ternZeroClass_eq_iff (I : Set R) :
    (∃! θ : ternLang.Congruence R, ternZeroClass θ = I) ↔ I.Nonempty ∧ IsTauClosed I :=
  ⟨fun ⟨θ, hθ, _⟩ ↦ ⟨hθ ▸ ternZeroClass_nonempty θ, hθ ▸ isTauClosed_ternZeroClass θ⟩,
   fun ⟨hI_ne, hI⟩ ↦ ⟨congruenceOfTauClosed hI_ne hI,
     ternZeroClass_congruenceOfTauClosed hI_ne hI,
     fun _ hθ ↦ eq_congruenceOfTauClosed_of_ternZeroClass_eq hI_ne hI hθ⟩⟩

end CongruenceCharacterization

/-- Order isomorphism between `ternLang.Congruence R` and nonempty `τ`-closed subsets (`0`-ideals)
of `R`. -/
def congruenceOrderIsoTauClosed (R : Type u) [TernaryRing R] :
    ternLang.Congruence R ≃o {I : Set R // I.Nonempty ∧ IsTauClosed I} where
  toFun θ := ⟨ternZeroClass θ, ternZeroClass_nonempty θ, isTauClosed_ternZeroClass θ⟩
  invFun I := congruenceOfTauClosed I.2.1 I.2.2
  left_inv θ := by
    exact (eq_congruenceOfTauClosed_of_ternZeroClass_eq
      (ternZeroClass_nonempty θ) (isTauClosed_ternZeroClass θ) rfl).symm
  right_inv I := by exact Subtype.ext (ternZeroClass_congruenceOfTauClosed I.2.1 I.2.2)
  map_rel_iff' := by
    refine ⟨fun h a b hab ↦ ?_, fun h x hx ↦ h hx⟩
    rw [congruence_iff_rquot_mem_ternZeroClass] at hab ⊢
    exact h hab

/-! ### Iterative `0`-Ideal Closure and Associative/Commutative Ring Ideals -/

/-- One-step `τ`-closure operator adjoining all values of `tau1`, `tau2`, and `tau3` with
parameters in `S` and ideal arguments in `Y`. -/
def tauIterStep {S : Type*} [TernaryRing S] (Y : Set S) : Set S :=
  Y ∪ {z : S | ∃ a₁ h₁ : S, h₁ ∈ Y ∧ z = tau1 a₁ h₁} ∪
    {z : S | ∃ a₁ a₂ a₃ h₁ : S, h₁ ∈ Y ∧ z = tau2 a₁ a₂ a₃ h₁} ∪
    {z : S | ∃ a₁ a₂ a₃ h₁ h₂ h₃ : S, h₁ ∈ Y ∧ h₂ ∈ Y ∧ h₃ ∈ Y ∧ z = tau3 a₁ a₂ a₃ h₁ h₂ h₃}

/-- Definitional unfolding of `tauIterStep`. -/
theorem tauIterStep_def {S : Type*} [TernaryRing S] (Y : Set S) :
    tauIterStep Y =
      Y ∪ {z : S | ∃ a₁ h₁ : S, h₁ ∈ Y ∧ z = tau1 a₁ h₁} ∪
        {z : S | ∃ a₁ a₂ a₃ h₁ : S, h₁ ∈ Y ∧ z = tau2 a₁ a₂ a₃ h₁} ∪
        {z : S | ∃ a₁ a₂ a₃ h₁ h₂ h₃ : S,
          h₁ ∈ Y ∧ h₂ ∈ Y ∧ h₃ ∈ Y ∧ z = tau3 a₁ a₂ a₃ h₁ h₂ h₃} := rfl

/-- Every subset `Y` is contained in `tauIterStep Y`. -/
theorem subset_tauIterStep {S : Type*} [TernaryRing S] (Y : Set S) : Y ⊆ tauIterStep Y :=
  fun _ hx ↦ Or.inl (Or.inl (Or.inl hx))
/-- `tauIterStep` is monotone with respect to set inclusion. -/
theorem tauIterStep_mono {S : Type*} [TernaryRing S] {Y₁ Y₂ : Set S} (h : Y₁ ⊆ Y₂) :
    tauIterStep Y₁ ⊆ tauIterStep Y₂ := by
  rintro z (((hz | ⟨a₁, h₁, hh₁, rfl⟩) | ⟨a₁, a₂, a₃, h₁, hh₁, rfl⟩) |
    ⟨a₁, a₂, a₃, h₁, h₂, h₃, hh₁, hh₂, hh₃, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (h hz)))
  · exact Or.inl (Or.inl (Or.inr ⟨a₁, h₁, h hh₁, rfl⟩))
  · exact Or.inl (Or.inr ⟨a₁, a₂, a₃, h₁, h hh₁, rfl⟩)
  · exact Or.inr ⟨a₁, a₂, a₃, h₁, h₂, h₃, h hh₁, h hh₂, h hh₃, rfl⟩

/-- Iterated `τ`-closure sequence `Y₀ = Y`, `Y_{n+1} = tauIterStep Y_n`. -/
def tauIter {S : Type*} [TernaryRing S] (Y : Set S) : ℕ → Set S
  | 0 => Y
  | n + 1 => tauIterStep (tauIter Y n)

/-- Base step of `tauIter`: `tauIter Y 0 = Y`. -/
@[simp, grind =] theorem tauIter_zero {S : Type*} [TernaryRing S] (Y : Set S) :
    tauIter Y 0 = Y := rfl
/-- Successor step of `tauIter`: `tauIter Y (n + 1) = tauIterStep (tauIter Y n)`. -/
@[simp, grind =] theorem tauIter_succ {S : Type*} [TernaryRing S] (Y : Set S) (n : ℕ) :
    tauIter Y (n + 1) = tauIterStep (tauIter Y n) := rfl
/-- `tauIter Y` is an ascending chain `m ≤ n → tauIter Y m ⊆ tauIter Y n`. -/
theorem monotone_tauIter {S : Type*} [TernaryRing S] (Y : Set S) : Monotone (tauIter Y) :=
  monotone_nat_of_le_succ fun n ↦ subset_tauIterStep (tauIter Y n)
/-- `Y` is contained in the countable union `⋃ n : ℕ, tauIter Y n`. -/
theorem subset_iUnion_tauIter {S : Type*} [TernaryRing S] (Y : Set S) :
    Y ⊆ ⋃ n : ℕ, tauIter Y n := Set.subset_iUnion (tauIter Y) 0
/-- For any nonempty `Y : Set S`, the iterative closure `⋃ n : ℕ, tauIter Y n` is nonempty. -/
theorem iUnion_tauIter_nonempty {S : Type*} [TernaryRing S] {Y : Set S} (hY : Y.Nonempty) :
    (⋃ n : ℕ, tauIter Y n).Nonempty := hY.mono (subset_iUnion_tauIter Y)

/-- For any subset `Y : Set S`, the ascending union `⋃ n : ℕ, tauIter Y n` satisfies
`IsTauClosed`. -/
theorem isTauClosed_iUnion_tauIter {S : Type*} [TernaryRing S] (Y : Set S) :
    IsTauClosed (⋃ n : ℕ, tauIter Y n) := by
  intro a₁ a₂ a₃ h₁ h₂ h₃ hh₁ hh₂ hh₃
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hh₁
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hh₂
  obtain ⟨n₃, hn₃⟩ := Set.mem_iUnion.mp hh₃
  let N : ℕ := max n₁ (max n₂ n₃)
  have hN₁ : h₁ ∈ tauIter Y N := monotone_tauIter Y (le_max_left _ _) hn₁
  have hN₂ : h₂ ∈ tauIter Y N :=
    monotone_tauIter Y ((le_max_left _ _).trans (le_max_right _ _)) hn₂
  have hN₃ : h₃ ∈ tauIter Y N :=
    monotone_tauIter Y ((le_max_right _ _).trans (le_max_right _ _)) hn₃
  exact ⟨Set.mem_iUnion.mpr ⟨N + 1, Or.inl (Or.inl (Or.inr ⟨a₁, h₁, hN₁, rfl⟩))⟩,
    Set.mem_iUnion.mpr ⟨N + 1, Or.inl (Or.inr ⟨a₁, a₂, a₃, h₁, hN₁, rfl⟩)⟩,
    Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨a₁, a₂, a₃, h₁, h₂, h₃, hN₁, hN₂, hN₃, rfl⟩⟩⟩

/-- Every stage `tauIter Y n` is contained in any `τ`-closed superset `Z ⊇ Y`. -/
theorem tauIter_subset_of_isTauClosed {S : Type*} [TernaryRing S] {Y Z : Set S}
    (hYZ : Y ⊆ Z) (hZ : IsTauClosed Z) : ∀ n : ℕ, tauIter Y n ⊆ Z
  | 0 => hYZ
  | n + 1 => by
      have ih := tauIter_subset_of_isTauClosed hYZ hZ n
      rintro z (((hz | ⟨a₁, h₁, hh₁, rfl⟩) | ⟨a₁, a₂, a₃, h₁, hh₁, rfl⟩) |
        ⟨a₁, a₂, a₃, h₁, h₂, h₃, hh₁, hh₂, hh₃, rfl⟩)
      · exact ih hz
      · exact hZ.tau1_mem a₁ (ih hh₁)
      · exact hZ.tau2_mem a₁ a₂ a₃ (ih hh₁)
      · exact hZ.tau3_mem a₁ a₂ a₃ (ih hh₁) (ih hh₂) (ih hh₃)

/-- Minimality of the iterative closure: `⋃ n : ℕ, tauIter Y n` is the smallest `τ`-closed subset
containing `Y`. -/
theorem iUnion_tauIter_subset_of_isTauClosed {S : Type*} [TernaryRing S] {Y Z : Set S}
    (hYZ : Y ⊆ Z) (hZ : IsTauClosed Z) : (⋃ n : ℕ, tauIter Y n) ⊆ Z :=
  Set.iUnion_subset (tauIter_subset_of_isTauClosed hYZ hZ)
/-- Any `τ`-closed subset `Y` is fixed by the iterative closure `⋃ n : ℕ, tauIter Y n`. -/
@[simp] theorem iUnion_tauIter_eq_self_of_isTauClosed {S : Type*} [TernaryRing S] {Y : Set S}
    (hY : IsTauClosed Y) : (⋃ n : ℕ, tauIter Y n) = Y :=
  Set.Subset.antisymm (iUnion_tauIter_subset_of_isTauClosed Set.Subset.rfl hY)
    (subset_iUnion_tauIter Y)

/-- In an associative unital ring `R` equipped with `TernaryRing.ofRing R`, `tau1 x y = -y`. -/
@[simp, grind =] theorem tau1_ofRing {R : Type u} [Ring R] (x y : R) :
    @tau1 R (TernaryRing.ofRing R) x y = -y := by
  simp only [tau1, ofRing_rquot, ofRing_tern, one_mul]; abel
/-- In an associative unital ring `R` equipped with `TernaryRing.ofRing R`,
`tau2 x₁ x₂ x₃ y = y`. -/
@[simp, grind =] theorem tau2_ofRing {R : Type u} [Ring R] (x₁ x₂ x₃ y : R) :
    @tau2 R (TernaryRing.ofRing R) x₁ x₂ x₃ y = y := by
  simp only [tau2, ofRing_rquot, ofRing_tern, one_mul]; abel
/-- In a (not necessarily commutative) associative unital ring `R` equipped with
`TernaryRing.ofRing R`, `tau3 x₁ x₂ x₃ y₁ y₂ y₃ = x₁ * y₂ + y₁ * x₂ + y₁ * y₂ + y₃`. -/
@[simp, grind =] theorem tau3_ofRing {R : Type u} [Ring R] (x₁ x₂ x₃ y₁ y₂ y₃ : R) :
    @tau3 R (TernaryRing.ofRing R) x₁ x₂ x₃ y₁ y₂ y₃ =
      x₁ * y₂ + y₁ * x₂ + y₁ * y₂ + y₃ := by
  simp only [tau3, ofRing_rquot, ofRing_tern, one_mul, mul_add, add_mul]; abel

/-- For an associative unital ring `R` and any subset `I : Set R` containing `0`, `I` is a
universal-algebraic `0`-ideal of `TernaryRing.ofRing R` (`IsTauClosed I`) if and only if `I` is the
underlying set of a two-sided ring ideal `J : TwoSidedIdeal R`. -/
theorem isTauClosed_ofRing_iff_twoSidedIdeal {R : Type u} [Ring R] {I : Set R}
    (h0 : (0 : R) ∈ I) :
    @IsTauClosed R (TernaryRing.ofRing R) I ↔ ∃ J : TwoSidedIdeal R, (J : Set R) = I := by
  refine ⟨fun hI ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · have hneg : ∀ {x : R}, x ∈ I → -x ∈ I := fun {x} hx ↦ by
      have hm := @IsTauClosed.tau1_mem R (TernaryRing.ofRing R) I hI 0 x hx
      rwa [tau1_ofRing] at hm
    have hadd : ∀ {x y : R}, x ∈ I → y ∈ I → x + y ∈ I := fun {x y} hx hy ↦ by
      have hm := @IsTauClosed.tau3_mem R (TernaryRing.ofRing R) I hI 0 1 0 x 0 y hx h0 hy
      simpa [tau3_ofRing] using hm
    have hmul_left : ∀ {x y : R}, y ∈ I → x * y ∈ I := fun {x y} hy ↦ by
      have hm := @IsTauClosed.tau3_mem R (TernaryRing.ofRing R) I hI x 0 0 0 y 0 h0 hy h0
      simpa [tau3_ofRing] using hm
    have hmul_right : ∀ {x y : R}, x ∈ I → x * y ∈ I := fun {x y} hx ↦ by
      have hm := @IsTauClosed.tau3_mem R (TernaryRing.ofRing R) I hI 0 y 0 x 0 0 hx h0 h0
      simpa [tau3_ofRing] using hm
    exact ⟨TwoSidedIdeal.mk' I h0 hadd hneg hmul_left hmul_right,
      TwoSidedIdeal.coe_mk' I h0 hadd hneg hmul_left hmul_right⟩
  · subst hJ
    intro a₁ a₂ a₃ h₁ h₂ h₃ hh₁ hh₂ hh₃
    refine ⟨?_, ?_, ?_⟩
    · rw [tau1_ofRing]; exact J.neg_mem hh₁
    · rw [tau2_ofRing]; exact hh₁
    · rw [tau3_ofRing]
      exact J.add_mem
        (J.add_mem (J.add_mem (J.mul_mem_left a₁ h₂ hh₂) (J.mul_mem_right h₁ a₂ hh₁))
          (J.mul_mem_left h₁ h₂ hh₂)) hh₃

/-- Nonempty form of `isTauClosed_ofRing_iff_twoSidedIdeal`: a subset `I : Set R` is nonempty and
`τ`-closed in `TernaryRing.ofRing R` if and only if `I` is a `TwoSidedIdeal R`. -/
theorem nonempty_and_isTauClosed_ofRing_iff_twoSidedIdeal {R : Type u} [Ring R] (I : Set R) :
    (I.Nonempty ∧ @IsTauClosed R (TernaryRing.ofRing R) I) ↔
      ∃ J : TwoSidedIdeal R, (J : Set R) = I := by
  refine ⟨fun ⟨hI_ne, hI⟩ ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · exact (isTauClosed_ofRing_iff_twoSidedIdeal
      (@zero_mem_of_isTauClosed R (TernaryRing.ofRing R) I hI_ne hI)).mp hI
  · subst hJ
    exact ⟨⟨0, J.zero_mem⟩, (isTauClosed_ofRing_iff_twoSidedIdeal J.zero_mem).mpr ⟨J, rfl⟩⟩

/-- Commutative specialization: for `[CommRing R]` and `I : Set R` with `(0 : R) ∈ I`, `I` is
`τ`-closed in `TernaryRing.ofRing R` if and only if `I` is the carrier of an `Ideal R`. -/
theorem isTauClosed_ofCommRing_iff_ideal {R : Type u} [CommRing R] {I : Set R}
    (h0 : (0 : R) ∈ I) :
    @IsTauClosed R (TernaryRing.ofRing R) I ↔ ∃ J : Ideal R, (J : Set R) = I := by
  rw [isTauClosed_ofRing_iff_twoSidedIdeal h0]
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · let J : Ideal R :=
      { carrier := K
        add_mem' := K.add_mem
        zero_mem' := K.zero_mem
        smul_mem' := fun c x hx ↦ K.mul_mem_left c x hx }
    exact ⟨J, hK⟩
  · exact ⟨TwoSidedIdeal.mk' J J.zero_mem J.add_mem J.neg_mem
      (fun {x _} hy ↦ J.mul_mem_left x hy) (fun {_ y} hx ↦ J.mul_mem_right y hx),
      (TwoSidedIdeal.coe_mk' _ _ _ _ _ _).trans hJ⟩

/-- Nonempty commutative form: a subset `I : Set R` of a commutative ring `R` is nonempty and
`τ`-closed in `TernaryRing.ofRing R` if and only if `I` is the carrier of an `Ideal R`. -/
theorem nonempty_and_isTauClosed_ofCommRing_iff_ideal {R : Type u} [CommRing R] (I : Set R) :
    (I.Nonempty ∧ @IsTauClosed R (TernaryRing.ofRing R) I) ↔
      ∃ J : Ideal R, (J : Set R) = I := by
  refine ⟨fun ⟨hI_ne, hI⟩ ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · exact (isTauClosed_ofCommRing_iff_ideal
      (@zero_mem_of_isTauClosed R (TernaryRing.ofRing R) I hI_ne hI)).mp hI
  · subst hJ
    exact ⟨⟨0, J.zero_mem⟩, (isTauClosed_ofCommRing_iff_ideal J.zero_mem).mpr ⟨J, rfl⟩⟩

end Papers.arxiv_2308_04747
