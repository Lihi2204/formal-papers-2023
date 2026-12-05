module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Muhammad Ali Rushdi, "An Overview of
   Recent Developments in Big Boolean Equations", arXiv:2302.09118,
   https://arxiv.org/abs/2302.09118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Prod
public import Papers.arxiv_2302_09118.Defs

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.Push

/-!
# Parametric General Solutions, Solution Counting, and Atomic Decomposition

This module formalizes Sections 3.3, 3.5, and 3.6 of `arXiv:2302.09118` (*An Overview of Recent
Developments in 'Big' Boolean Equations* by Ali Muhammad Ali Rushdi):

## Main definitions

* `atomIndicator`, `atomSupport`, `atomAppearances`, `atomFinset`, `assertedAtoms`,
  `consistencyElem`: atomic indicator `eᵢ(A)` (Eq. 12), appearance count `nᵢ` (Eq. 13), finite
  atom set, asserted atoms (`nᵢ ≠ 0`), and consistency element `⋁_A g(A)`.
* `atomContrib`, `solEquivAtomChoice`, `collapsedSolEquivAtomChoice`: atomic contributions
  `Co(Tᵢ)` and the permutative-additive atomic decomposition bijection (Eq. 30).
* `IsOrthonormalTags`, `minAtomParams`, `auxFunc`, `parametricSol`, `partitionTags`:
  orthonormal tag families (Eqs. 17a–17b), per-atom minimum parameter count `⌈log₂ nᵢ⌉` (Eq. 16),
  auxiliary tagged function `G(A, p)`, and parametric solution formula (Eq. 18).
* `sharedParamCount`, `indepParamCount`: conventional shared parameter count `E'` (Eq. 20) and
  independent binary parameter count `E` over asserted atoms (Eq. 19 repaired).

## Main results

* `discriminant_eq_sup_atoms`, `atomAppearances_eq_sum`, `atomAppearances_le_two_pow`:
  atomic expansion of discriminants and appearance bounds (Eqs. 11–13).
* `card_solutions_eq_prod`, `exists_sol_iff_consistencyElem_eq_top`,
  `card_collapsed_solutions_eq_prod`: unconditional solution count `N_unconditional = ∏ nᵢ`
  (Eq. 14), consistency condition, and conditional count `N_conditional = ∏_{nᵢ≠0} nᵢ` over
  the collapsed Boolean algebra (Eq. 15).
* `not_orthonormal_if_diag_bot`: counterexample witnessing the missing `j₁ ≠ j₂` condition in
  Eq. (17b).
* `parametricSol_sound`, `parametricSol_surjective`, `sharedParamCount_eq_clog_sup`,
  `exists_shared_parametric_solution`, `sharedParamCount_le_of_orthonormal_tags`,
  `sharedParamCount_le_of_parametric_surjective`: soundness, completeness, and sharp parameter
  minimality for shared-pool parametric solutions (Eqs. 18, 20).
* `exists_binary_parametric_surjection`, `sharedParamCount_le_indepParamCount`,
  `indepParamCount_le_mul_sharedParamCount`, `indepParamCount_lt_mul_sharedParamCount`,
  `card_collapsed_solutions_le_two_pow_indep`: independent binary parameterization and
  expansion-tree size comparisons `N_conditional ≤ 2^E ≤ 2^{K' E'}` (Eq. 19, Section 3.5).
-/

public section

namespace Papers.arxiv_2302_09118

open Cslib

universe u

/-! ### Atomic indicators and appearance counts in any Boolean algebra (Eqs. 12–13) -/

section AnyBooleanAlgebra

variable {B : Type u} [BooleanAlgebra B]

/-- Indicator `eᵢ(A)` of whether atom `T` appears in discriminant `g(A)` (Eq. 12). -/
noncomputable def atomIndicator {n : ℕ} (g : (Fin n → B) → B)
    (T : Atom B) (A : BitString n) : Bool := by
  classical
  exact if T.val ≤ g (ofBitString A) then true else false

/-- `atomIndicator g T A = true` iff `T ≤ g(A)`. -/
theorem atomIndicator_eq_true_iff {n : ℕ} (g : (Fin n → B) → B)
    (T : Atom B) (A : BitString n) :
    atomIndicator g T A = true ↔ T.val ≤ g (ofBitString A) := by
  classical
  unfold atomIndicator
  split_ifs with h <;> simp [h]

/-- Boolean-quotient form of the atomic indicator (Eq. 12): `T ⊓ g(A) = e_T(A) ⊓ T`. -/
theorem atom_inf_discriminant_eq_indicator {n : ℕ} (g : (Fin n → B) → B)
    (T : Atom B) (A : BitString n) :
    T.val ⊓ g (ofBitString A) = ofBool (atomIndicator g T A) ⊓ T.val := by
  classical
  by_cases h : T.val ≤ g (ofBitString A)
  · have hi : atomIndicator g T A = true := (atomIndicator_eq_true_iff g T A).mpr h
    rw [hi, ofBool_true, top_inf_eq, inf_eq_left.mpr h]
  · have hi : atomIndicator g T A = false := by
      cases hval : atomIndicator g T A
      · rfl
      · exact absurd ((atomIndicator_eq_true_iff g T A).mp hval) h
    rw [hi, ofBool_false, bot_inf_eq]
    exact (T.prop.not_le_iff_disjoint.mp h).eq_bot

/-- The set of cells `A ∈ {0, 1}ⁿ` in whose discriminant atom `T` appears. -/
noncomputable def atomSupport {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) :
    Finset (BitString n) := by
  classical
  exact Finset.univ.filter (fun A : BitString n ↦ T.val ≤ g (ofBitString A))

/-- Membership in `atomSupport g T`. -/
theorem mem_atomSupport_iff {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) (A : BitString n) :
    A ∈ atomSupport g T ↔ T.val ≤ g (ofBitString A) := by
  classical
  unfold atomSupport
  simp

/-- Total number `n_T` of appearances of atom `T` in the natural map of `g` (Eq. 13). -/
noncomputable def atomAppearances {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) : ℕ :=
  (atomSupport g T).card

/-- Express `atomAppearances g T` directly as the cardinality of a decidable filter over
`BitString n`. -/
theorem atomAppearances_eq_card_filter {n : ℕ} (g : (Fin n → B) → B) (T : Atom B)
    [DecidablePred (fun A : BitString n ↦ T.val ≤ g (ofBitString A))] :
    atomAppearances g T =
      (Finset.univ.filter (fun A : BitString n ↦ T.val ≤ g (ofBitString A))).card := by
  unfold atomAppearances atomSupport
  congr 1
  ext A
  simp

/-- Equation (13): `n_T = ∑_{A ∈ {0,1}ⁿ} e_T(A)`. -/
theorem atomAppearances_eq_sum {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) :
    atomAppearances g T =
      ∑ A : BitString n, if atomIndicator g T A then 1 else 0 := by
  classical
  unfold atomAppearances atomSupport
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases h : T.val ≤ g (ofBitString A)
  · have hi : atomIndicator g T A = true := (atomIndicator_eq_true_iff g T A).mpr h
    simp [h, hi]
  · have hi : atomIndicator g T A = false := by
      cases hval : atomIndicator g T A
      · rfl
      · exact absurd ((atomIndicator_eq_true_iff g T A).mp hval) h
    simp [h, hi]

/-- Upper bound `n_T ≤ 2ⁿ` on atom appearances (Section 3.3, line 173). -/
theorem atomAppearances_le_two_pow {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) :
    atomAppearances g T ≤ 2 ^ n := by
  calc
    atomAppearances g T ≤ (Finset.univ : Finset (BitString n)).card :=
      Finset.card_le_univ _
    _ = 2 ^ n := by rw [Finset.card_univ, card_bitString]

/-- Consistency element `⋁_{A ∈ {0,1}ⁿ} g(A)` of a Boolean equation `g(Z) = ⊤`. -/
def consistencyElem {n : ℕ} (g : (Fin n → B) → B) : B :=
  Finset.univ.sup (fun A : BitString n ↦ g (ofBitString A))

/-- Formula for `consistencyElem g` as the supremum of all discriminants `g(A)`. -/
theorem consistencyElem_eq_sup {n : ℕ} (g : (Fin n → B) → B) :
    consistencyElem g = Finset.univ.sup (fun A : BitString n ↦ g (ofBitString A)) := by
  unfold consistencyElem
  rfl

/-- An atom lies below `consistencyElem g` iff it appears at least once (`n_T ≠ 0`). -/
theorem atom_le_consistencyElem_iff {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) :
    T.val ≤ consistencyElem g ↔ atomAppearances g T ≠ 0 := by
  unfold consistencyElem atomAppearances
  rw [atom_le_finset_sup_iff T.prop, Finset.card_ne_zero]
  constructor
  · rintro ⟨A, _, hA⟩
    exact ⟨A, (mem_atomSupport_iff g T A).mpr hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, Finset.mem_univ A, (mem_atomSupport_iff g T A).mp hA⟩

/-- The binary contribution vector `Co(T) ∈ {0, 1}ⁿ` of an atom `T` in a tuple `Z : Fin n → B`
(Section 3.5, Eq. 30). -/
noncomputable def atomContrib {n : ℕ} (Z : Fin n → B) (T : Atom B) : BitString n := by
  classical
  exact fun u ↦ if T.val ≤ Z u then true else false

/-- `atomContrib Z T u = true` iff `T ≤ Z u`. -/
theorem atomContrib_eq_true_iff {n : ℕ} (Z : Fin n → B) (T : Atom B) (u : Fin n) :
    atomContrib Z T u = true ↔ T.val ≤ Z u := by
  classical
  unfold atomContrib
  split_ifs with h <;> simp [h]

/-- An atom `T` lies below `Z^A` iff `A` equals `atomContrib Z T`. -/
theorem atom_le_minterm_iff_eq_atomContrib {n : ℕ} (Z : Fin n → B) (T : Atom B) (A : BitString n) :
    T.val ≤ minterm Z A ↔ A = atomContrib Z T := by
  rw [atom_le_minterm_iff T.prop]
  constructor
  · intro h
    ext u
    exact Bool.eq_iff_iff.mpr ((h u).trans (atomContrib_eq_true_iff Z T u).symm)
  · rintro rfl u
    exact atomContrib_eq_true_iff Z T u

/-- Evaluation of a Boolean function `g` at atom `T`: `T ≤ g(Z) ↔ T ≤ g(Co(T))`. -/
theorem atom_le_eval_iff {n : ℕ} {g : (Fin n → B) → B} (hg : IsBooleanFunc g)
    (Z : Fin n → B) (T : Atom B) :
    T.val ≤ g Z ↔ T.val ≤ g (ofBitString (atomContrib Z T)) := by
  rw [hg.eq_mcf Z, atom_le_mcf_iff T.prop]
  constructor
  · rintro ⟨A, hA, hmin⟩
    rw [(atom_le_minterm_iff_eq_atomContrib Z T A).mp hmin] at hA
    exact hA
  · intro h
    exact ⟨atomContrib Z T, h, (atom_le_minterm_iff_eq_atomContrib Z T _).mpr rfl⟩

/-- Appearance counts are preserved when descending from `B` to the collapsed algebra
`CollapsedAlg (consistencyElem g)`. -/
theorem atomAppearances_collapseFunc {n : ℕ} (g : (Fin n → B) → B)
    (a : Atom (CollapsedAlg (consistencyElem g))) :
    atomAppearances (CollapsedAlg.collapseFunc (consistencyElem g) g) a =
      atomAppearances g (CollapsedAlg.atomEquiv (consistencyElem g) a).val := by
  classical
  unfold atomAppearances atomSupport
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, CollapsedAlg.collapseFunc_ofBitString,
    CollapsedAlg.le_iff, CollapsedAlg.val_proj, CollapsedAlg.atomEquiv_apply_val]
  exact ⟨fun h ↦ h.trans inf_le_left, fun h ↦ le_inf h a.val.le_bound⟩

/-- After collapsing `B` to `CollapsedAlg (consistencyElem g)`, the descended Boolean equation is
always consistent. -/
theorem consistencyElem_collapseFunc_eq_top {n : ℕ} (g : (Fin n → B) → B) :
    consistencyElem (CollapsedAlg.collapseFunc (consistencyElem g) g) = ⊤ := by
  unfold consistencyElem
  simp_rw [CollapsedAlg.collapseFunc_ofBitString]
  rw [← CollapsedAlg.proj_finset_sup]
  exact CollapsedAlg.proj_self (consistencyElem g)

end AnyBooleanAlgebra

/-! ### Finite Boolean algebras: atomic decomposition, Eqs. 11, 14–15, and 30 -/

section FiniteAtomicCounting

/-- The finite set of all atoms of a finite Boolean algebra `B`. -/
noncomputable def atomFinset (B : Type u) [Fintype B] [BooleanAlgebra B] : Finset (Atom B) :=
  @Finset.univ (Atom B) (Fintype.ofFinite (Atom B))

/-- Cardinality of `atomFinset B` equals `Fintype.card (Atom B)`. -/
theorem card_atomFinset (B : Type u) [Fintype B] [BooleanAlgebra B]
    [DecidablePred (IsAtom (α := B))] :
    (atomFinset B).card = Fintype.card (Atom B) := by
  classical
  unfold atomFinset
  exact @Fintype.card_congr _ _ (Fintype.ofFinite _) _ (Equiv.refl _)

variable {B : Type u} [Fintype B] [BooleanAlgebra B]

/-- Every atom of a finite Boolean algebra belongs to `atomFinset B`. -/
@[simp]
theorem mem_atomFinset (T : Atom B) : T ∈ atomFinset B :=
  @Finset.mem_univ (Atom B) (Fintype.ofFinite (Atom B)) T

/-- Atomic expansion of every discriminant (Eq. 11): `g(A) = ⋁_T (e_T(A) ⊓ T)`. -/
theorem discriminant_eq_sup_atoms {n : ℕ} (g : (Fin n → B) → B) (A : BitString n) :
    g (ofBitString A) =
      (atomFinset B).sup (fun T : Atom B ↦ ofBool (atomIndicator g T A) ⊓ T.val) := by
  classical
  apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
  intro a ha
  rw [atom_le_finset_sup_iff ha]
  constructor
  · intro hle
    refine ⟨⟨a, ha⟩, mem_atomFinset _, ?_⟩
    have hi : atomIndicator g ⟨a, ha⟩ A = true :=
      (atomIndicator_eq_true_iff g ⟨a, ha⟩ A).mpr hle
    rw [hi, ofBool_true, top_inf_eq]
  · rintro ⟨T, _, hle⟩
    have hT : a ≤ T.val := hle.trans inf_le_right
    have heq : a = T.val := (T.prop.le_iff_eq ha.ne_bot).mp hT
    have hof : a ≤ ofBool (atomIndicator g T A) := hle.trans inf_le_left
    have hi : atomIndicator g T A = true := by
      cases hval : atomIndicator g T A
      · rw [hval, ofBool_false] at hof
        exact absurd (le_bot_iff.mp hof) ha.ne_bot
      · rfl
    rw [heq]
    exact (atomIndicator_eq_true_iff g T A).mp hi

/-- Set of asserted atoms (those with `n_T ≠ 0`). -/
noncomputable def assertedAtoms {n : ℕ} (g : (Fin n → B) → B) : Finset (Atom B) :=
  (atomFinset B).filter (fun T : Atom B ↦ atomAppearances g T ≠ 0)

/-- Membership in `assertedAtoms g`. -/
theorem mem_assertedAtoms_iff {n : ℕ} (g : (Fin n → B) → B) (T : Atom B) :
    T ∈ assertedAtoms g ↔ atomAppearances g T ≠ 0 := by
  unfold assertedAtoms
  simp

/-- Permutative-additive atomic reconstruction of any vector `Z : Fin n → B` (Eq. 30):
`Z u = ⋁_T (Co(T)_u ⊓ T)`. -/
theorem eq_sup_atomContrib {n : ℕ} (Z : Fin n → B) (u : Fin n) :
    Z u = (atomFinset B).sup (fun T : Atom B ↦ ofBool (atomContrib Z T u) ⊓ T.val) := by
  classical
  apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
  intro a ha
  rw [atom_le_finset_sup_iff ha]
  constructor
  · intro hle
    refine ⟨⟨a, ha⟩, mem_atomFinset _, ?_⟩
    have hc : atomContrib Z ⟨a, ha⟩ u = true := (atomContrib_eq_true_iff Z ⟨a, ha⟩ u).mpr hle
    rw [hc, ofBool_true, top_inf_eq]
  · rintro ⟨T, _, hle⟩
    have hT : a ≤ T.val := hle.trans inf_le_right
    have heq : a = T.val := (T.prop.le_iff_eq ha.ne_bot).mp hT
    have hof : a ≤ ofBool (atomContrib Z T u) := hle.trans inf_le_left
    have hc : atomContrib Z T u = true := by
      cases hval : atomContrib Z T u
      · rw [hval, ofBool_false] at hof
        exact absurd (le_bot_iff.mp hof) ha.ne_bot
      · rfl
    rw [heq]
    exact (atomContrib_eq_true_iff Z T u).mp hc

/-- Extracting the atomic contribution from an atomic-sum vector `⋁_T (ofBool (c T u) ⊓ T)`
recovers `c`. -/
theorem atomContrib_of_sup {n : ℕ} (c : Atom B → BitString n) (T : Atom B) :
    atomContrib (fun u ↦ (atomFinset B).sup (fun T' : Atom B ↦ ofBool (c T' u) ⊓ T'.val)) T =
      c T := by
  classical
  ext u
  refine Bool.eq_iff_iff.mpr ?_
  rw [atomContrib_eq_true_iff, atom_le_finset_sup_iff T.prop]
  constructor
  · rintro ⟨T', _, hle⟩
    have hT : T.val ≤ T'.val := hle.trans inf_le_right
    have heq : T = T' := Subtype.ext ((T'.prop.le_iff_eq T.prop.ne_bot).mp hT)
    subst heq
    have hof : T.val ≤ ofBool (c T u) := hle.trans inf_le_left
    cases hval : c T u
    · rw [hval, ofBool_false] at hof
      exact absurd (le_bot_iff.mp hof) T.prop.ne_bot
    · rfl
  · intro hcu
    refine ⟨T, mem_atomFinset T, ?_⟩
    rw [hcu, ofBool_true, top_inf_eq]

/-- Atomic decomposition bijection (Section 3.3 & Section 3.5, Eq. 30): the particular solutions
of `g(Z) = ⊤` over `B` are in canonical bijection with independent choices of a valid cell
`A_T ∈ atomSupport g T` for each atom `T` of `B`. -/
noncomputable def solEquivAtomChoice {n : ℕ} {g : (Fin n → B) → B} (hg : IsBooleanFunc g) :
    {Z : Fin n → B // g Z = ⊤} ≃ ∀ T : Atom B, {A : BitString n // T.val ≤ g (ofBitString A)} where
  toFun Z T := ⟨atomContrib Z.val T, by
    have htop : T.val ≤ g Z.val := by
      rw [Z.prop]
      exact le_top
    exact (atom_le_eval_iff hg Z.val T).mp htop⟩
  invFun c := ⟨fun u ↦ (atomFinset B).sup (fun T : Atom B ↦ ofBool ((c T).val u) ⊓ T.val), by
    classical
    apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
    intro a ha
    let T : Atom B := ⟨a, ha⟩
    simp only [le_top, iff_true]
    rw [atom_le_eval_iff hg _ T]
    have hco : atomContrib (fun u ↦ (atomFinset B).sup fun T' : Atom B ↦
        ofBool ((c T').val u) ⊓ T'.val) T = (c T).val :=
      atomContrib_of_sup (fun T' ↦ (c T').val) T
    rw [hco]
    exact (c T).prop⟩
  left_inv Z := by
    classical
    apply Subtype.ext
    ext u
    exact (eq_sup_atomContrib Z.val u).symm
  right_inv c := by
    classical
    ext T u
    have hco := atomContrib_of_sup (fun T' ↦ (c T').val) T
    exact congr_fun hco u

/-- Equation (14): the total number of unconditional particular solutions of `g(Z) = ⊤` over a
finite Boolean algebra `B` is `∏_{T ∈ atomFinset B} n_T`. -/
theorem card_solutions_eq_prod {n : ℕ} {g : (Fin n → B) → B} (hg : IsBooleanFunc g) :
    @Fintype.card {Z : Fin n → B // g Z = ⊤} (Fintype.ofFinite _) =
      ∏ T ∈ atomFinset B, atomAppearances g T := by
  classical
  let _ : Fintype (Atom B) := Fintype.ofFinite (Atom B)
  let _ : Fintype {Z : Fin n → B // g Z = ⊤} := Fintype.ofFinite _
  rw [Fintype.card_congr (solEquivAtomChoice hg), Fintype.card_pi]
  change (∏ T : Atom B, Fintype.card {A : BitString n // T.val ≤ g (ofBitString A)}) =
    ∏ T ∈ Finset.univ, atomAppearances g T
  refine Finset.prod_congr rfl fun T _ ↦ ?_
  unfold atomAppearances atomSupport
  rw [Fintype.card_subtype]

/-- Permutative-additive atomic decomposition bijection over the collapsed algebra (Eq. 30):
particular solutions over `CollapsedAlg (consistencyElem g)` biject with independent choices from
each asserted atom's `n_i` possibilities. -/
noncomputable def collapsedSolEquivAtomChoice {n : ℕ} (g : (Fin n → B) → B) :
    {Z : Fin n → CollapsedAlg (consistencyElem g) //
      CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} ≃
      ∀ T : {T : Atom B // atomAppearances g T ≠ 0},
        {A : BitString n // T.val.val ≤ g (ofBitString A)} := by
  classical
  let c := consistencyElem g
  let _ : Fintype (CollapsedAlg c) := Fintype.ofFinite _
  let e₁ := solEquivAtomChoice (CollapsedAlg.collapseFunc_isBooleanFunc c g)
  let eAtom : Atom (CollapsedAlg c) ≃ {T : Atom B // atomAppearances g T ≠ 0} :=
    (CollapsedAlg.atomEquiv c).trans
      (Equiv.subtypeEquivRight fun T ↦ atom_le_consistencyElem_iff g T)
  refine e₁.trans ?_
  refine Equiv.piCongr eAtom fun a ↦ Equiv.subtypeEquivRight fun A ↦ ?_
  have heVal : (eAtom a).val.val = a.val.val := by
    simp [eAtom]
  rw [heVal, CollapsedAlg.collapseFunc_ofBitString, CollapsedAlg.le_iff, CollapsedAlg.val_proj]
  exact ⟨fun h ↦ h.trans inf_le_left, fun h ↦ le_inf h a.val.le_bound⟩

/-- Equation (15): the number of conditional particular solutions over the collapsed Boolean
algebra `CollapsedAlg (consistencyElem g)` is `∏_{nᵢ ≠ 0} nᵢ`. -/
theorem card_collapsed_solutions_eq_prod {n : ℕ} (g : (Fin n → B) → B) :
    @Fintype.card {Z : Fin n → CollapsedAlg (consistencyElem g) //
        CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} (Fintype.ofFinite _) =
      ∏ T ∈ assertedAtoms g, atomAppearances g T := by
  classical
  let _ : Fintype (Atom B) := Fintype.ofFinite _
  let _ : Fintype {Z : Fin n → CollapsedAlg (consistencyElem g) //
      CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} := Fintype.ofFinite _
  rw [Fintype.card_congr (collapsedSolEquivAtomChoice g), Fintype.card_pi]
  have hprod :
      (∏ T : {T : Atom B // atomAppearances g T ≠ 0},
          Fintype.card {A : BitString n // T.val.val ≤ g (ofBitString A)}) =
      ∏ T : {T : Atom B // atomAppearances g T ≠ 0}, atomAppearances g T.val := by
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    unfold atomAppearances atomSupport
    rw [Fintype.card_subtype]
  rw [hprod]
  unfold assertedAtoms atomFinset
  rw [← Finset.prod_subtype (Finset.univ.filter (fun T : Atom B ↦ atomAppearances g T ≠ 0))]
  intro T
  simp

end FiniteAtomicCounting

/-- Consistency characterization (Section 3.3, line 186): over any finite Boolean algebra `B`,
`g(Z) = ⊤` has an unconditional solution iff every atom appears at least once (`∀ T, n_T ≠ 0`). -/
theorem exists_sol_iff_forall_atomAppearances_ne_zero {B : Type u} [Finite B] [BooleanAlgebra B]
    {n : ℕ} {g : (Fin n → B) → B} (hg : IsBooleanFunc g) :
    (∃ Z : Fin n → B, g Z = ⊤) ↔ ∀ T : Atom B, atomAppearances g T ≠ 0 := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype {Z : Fin n → B // g Z = ⊤} := Fintype.ofFinite _
  constructor
  · rintro ⟨Z, hZ⟩ T
    have hpos : 0 < @Fintype.card {Z : Fin n → B // g Z = ⊤} (Fintype.ofFinite _) :=
      Fintype.card_pos_iff.mpr ⟨⟨Z, hZ⟩⟩
    rw [card_solutions_eq_prod hg] at hpos
    exact Finset.prod_ne_zero_iff.mp (Nat.ne_of_gt hpos) T (mem_atomFinset T)
  · intro hall
    have hpos : 0 < ∏ T ∈ atomFinset B, atomAppearances g T :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun T _ ↦ hall T)
    rw [← card_solutions_eq_prod hg] at hpos
    obtain ⟨⟨Z, hZ⟩⟩ := (@Fintype.card_pos_iff _ (Fintype.ofFinite _)).mp hpos
    exact ⟨Z, hZ⟩

/-- Consistency characterization in terms of the total disjunctive discriminant: over any finite
Boolean algebra `B`, `g(Z) = ⊤` has a solution iff `⋁_{A ∈ {0,1}ⁿ} g(A) = ⊤`. -/
theorem exists_sol_iff_consistencyElem_eq_top {B : Type u} [Finite B] [BooleanAlgebra B]
    {n : ℕ} {g : (Fin n → B) → B} (hg : IsBooleanFunc g) :
    (∃ Z : Fin n → B, g Z = ⊤) ↔ consistencyElem g = ⊤ := by
  rw [exists_sol_iff_forall_atomAppearances_ne_zero hg]
  constructor
  · intro hall
    apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
    intro a ha
    simp only [le_top, iff_true]
    exact (atom_le_consistencyElem_iff g ⟨a, ha⟩).mpr (hall ⟨a, ha⟩)
  · intro htop T
    exact (atom_le_consistencyElem_iff g T).mp (htop ▸ le_top)

/-! ### Orthonormal tags and parametric general solutions (Eqs. 16–20) -/

/-- An orthonormal set of tags `{t₁, …, t_m}` in a Boolean algebra `B` (Eqs. 17a–17b with the
necessary `i ≠ j` condition): exhaustive (`⋁ᵢ tᵢ = ⊤`) and pairwise disjoint
(`∀ i ≠ j, tᵢ ⊓ tⱼ = ⊥`). -/
def IsOrthonormalTags {B : Type u} [BooleanAlgebra B] {ι : Type*} [Fintype ι]
    (t : ι → B) : Prop :=
  Finset.univ.sup t = ⊤ ∧ ∀ i j, i ≠ j → t i ⊓ t j = ⊥

/-- Formalization-note witness for Eq. (17b): omitting `j₁ ≠ j₂` makes (17a) and (17b) mutually
inconsistent in every nontrivial Boolean algebra. -/
theorem not_orthonormal_if_diag_bot {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    {ι : Type*} [Fintype ι] (t : ι → B)
    (h17a : Finset.univ.sup t = ⊤) (h17b_literal : ∀ i j, t i ⊓ t j = ⊥) : False := by
  have hbot : Finset.univ.sup t = ⊥ := by
    rw [Finset.sup_eq_bot_iff]
    intro i _
    have h := h17b_literal i i
    rwa [inf_idem] at h
  exact bot_ne_top (hbot.symm.trans h17a)

/-- Minimum number of parameters `l(pᵢ) = ⌈log₂ nᵢ⌉` needed to form `nᵢ` orthonormal tags
(Eq. 16). -/
@[expose] def minAtomParams (m : ℕ) : ℕ :=
  Nat.clog 2 m

/-- Formula `minAtomParams m = Nat.clog 2 m`. -/
theorem minAtomParams_eq_clog (m : ℕ) : minAtomParams m = Nat.clog 2 m := by
  unfold minAtomParams
  rfl

/-- `m ≤ 2 ^ minAtomParams m` for every `m : ℕ`. -/
theorem le_two_pow_minAtomParams (m : ℕ) : m ≤ 2 ^ minAtomParams m :=
  Nat.le_pow_clog (by decide : 1 < 2) m

/-- Minimum-parameter sharpness: `minAtomParams m ≤ l ↔ m ≤ 2 ^ l`. -/
theorem minAtomParams_le_iff (m l : ℕ) : minAtomParams m ≤ l ↔ m ≤ 2 ^ l :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

/-- Auxiliary function `G(A, p)` formed by tagging each appearance of an atom `T` in cell `A` with
its orthonormal tag `tags T A p` (Section 3.3, line 207). -/
noncomputable def auxFunc {B : Type u} [Fintype B] [BooleanAlgebra B] {n m : ℕ}
    (g : (Fin n → B) → B)
    (tags : Atom B → BitString n → (Fin m → B) → B)
    (A : BitString n) (p : Fin m → B) : B := by
  classical
  exact ((atomFinset B).filter (fun T : Atom B ↦ T.val ≤ g (ofBitString A))).sup
    (fun T ↦ T.val ⊓ tags T A p)

/-- Parametric general solution `Z_u(p) = ⋁_{A : A_u = 1} G(A, p)` (Eq. 18). -/
noncomputable def parametricSol {B : Type u} [Fintype B] [BooleanAlgebra B] {n m : ℕ}
    (g : (Fin n → B) → B)
    (tags : Atom B → BitString n → (Fin m → B) → B)
    (p : Fin m → B) : Fin n → B :=
  fun u ↦ (Finset.univ.filter (fun A : BitString n ↦ A u = true)).sup
    (fun A ↦ auxFunc g tags A p)

/-- Soundness of the parametric solution formula (Eq. 18): whenever `g` is consistent and each
atom's appearances carry an orthonormal set of tags, `parametricSol g tags p` solves `g(Z) = ⊤`
for every parameter vector `p ∈ Bᵐ`. -/
theorem parametricSol_sound {B : Type u} [Fintype B] [BooleanAlgebra B] {n m : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g)
    (tags : Atom B → BitString n → (Fin m → B) → B)
    (horth : ∀ (T : Atom B) (p : Fin m → B),
      @IsOrthonormalTags B _ {A : BitString n // T.val ≤ g (ofBitString A)}
        (Fintype.ofFinite _) (fun A ↦ tags T A.val p))
    (p : Fin m → B) :
    g (parametricSol g tags p) = ⊤ := by
  classical
  apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
  intro a ha
  let T : Atom B := ⟨a, ha⟩
  simp only [le_top, iff_true]
  let _ : Fintype {A : BitString n // T.val ≤ g (ofBitString A)} := Fintype.ofFinite _
  obtain ⟨hsup, hdisj⟩ := horth T p
  have hle_sup : T.val ≤ Finset.univ.sup
      (fun A : {A : BitString n // T.val ≤ g (ofBitString A)} ↦ tags T A.val p) :=
    hsup ▸ le_top
  rw [atom_le_finset_sup_iff T.prop] at hle_sup
  obtain ⟨A₀, _, hA₀⟩ := hle_sup
  have haux : ∀ A : BitString n, T.val ≤ auxFunc g tags A p ↔ A = A₀.val := by
    intro A
    unfold auxFunc
    rw [atom_le_finset_sup_iff T.prop]
    constructor
    · rintro ⟨T', hT', hle⟩
      have hTT' : T = T' := Subtype.ext ((T'.prop.le_iff_eq T.prop.ne_bot).mp
        (hle.trans inf_le_left))
      subst hTT'
      have hmem : T.val ≤ g (ofBitString A) := (Finset.mem_filter.mp hT').2
      have htag : T.val ≤ tags T A p := hle.trans inf_le_right
      by_contra hne
      have hsub_ne : (⟨A, hmem⟩ : {A : BitString n // T.val ≤ g (ofBitString A)}) ≠ A₀ := by
        intro hEq
        exact hne (congrArg Subtype.val hEq)
      have hbot : T.val ≤ ⊥ := (le_inf htag hA₀).trans (hdisj ⟨A, hmem⟩ A₀ hsub_ne).le
      exact T.prop.ne_bot (le_bot_iff.mp hbot)
    · rintro rfl
      exact ⟨T, Finset.mem_filter.mpr ⟨mem_atomFinset T, A₀.prop⟩, le_inf le_rfl hA₀⟩
  have hco : atomContrib (parametricSol g tags p) T = A₀.val := by
    ext u
    refine Bool.eq_iff_iff.mpr ?_
    rw [atomContrib_eq_true_iff]
    unfold parametricSol
    rw [atom_le_finset_sup_iff T.prop]
    constructor
    · rintro ⟨A, hAu, hle⟩
      have hEq : A = A₀.val := (haux A).mp hle
      subst hEq
      exact (Finset.mem_filter.mp hAu).2
    · intro hAu
      exact ⟨A₀.val, Finset.mem_filter.mpr ⟨Finset.mem_univ A₀.val, hAu⟩, (haux A₀.val).mpr rfl⟩
  rw [atom_le_eval_iff hg _ T, hco]
  exact A₀.prop

/-- Completeness (surjectivity) of the parametric solution formula (Eq. 18): if each tag is a
Boolean function and every appearance `(T, A)` has a corner `w ∈ {0, 1}ᵐ` at which its tag
evaluates to `⊤`, then every particular solution `Z` of `g(Z) = ⊤` is realized as
`parametricSol g tags p` for some `p ∈ Bᵐ`. -/
theorem parametricSol_surjective {B : Type u} [Fintype B] [BooleanAlgebra B] {n m : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g)
    (tags : Atom B → BitString n → (Fin m → B) → B)
    (hbf : ∀ T A, IsBooleanFunc (tags T A))
    (horth : ∀ (T : Atom B) (p : Fin m → B),
      @IsOrthonormalTags B _ {A : BitString n // T.val ≤ g (ofBitString A)}
        (Fintype.ofFinite _) (fun A ↦ tags T A.val p))
    (hreach : ∀ (T : Atom B) (A : BitString n), T.val ≤ g (ofBitString A) →
      ∃ w : BitString m, tags T A (ofBitString w) = ⊤) :
    ∀ Z : Fin n → B, g Z = ⊤ → ∃ p : Fin m → B, parametricSol g tags p = Z := by
  classical
  intro Z hZ
  have hmem : ∀ T : Atom B, T.val ≤ g (ofBitString (atomContrib Z T)) := by
    intro T
    exact (atom_le_eval_iff hg Z T).mp (hZ ▸ le_top)
  let w : Atom B → BitString m := fun T ↦ Classical.choose (hreach T (atomContrib Z T) (hmem T))
  have hw : ∀ T : Atom B, tags T (atomContrib Z T) (ofBitString (w T)) = ⊤ :=
    fun T ↦ Classical.choose_spec (hreach T (atomContrib Z T) (hmem T))
  let p : Fin m → B := fun r ↦
    (atomFinset B).sup (fun T : Atom B ↦ ofBool (w T r) ⊓ T.val)
  refine ⟨p, ?_⟩
  ext u
  apply BooleanAlgebra.eq_iff_atom_le_iff.mpr
  intro a ha
  let T : Atom B := ⟨a, ha⟩
  have hp_co : atomContrib p T = w T := atomContrib_of_sup w T
  have htag_top : T.val ≤ tags T (atomContrib Z T) p := by
    rw [atom_le_eval_iff (hbf T (atomContrib Z T)) p T, hp_co, hw T]
    exact le_top
  obtain ⟨_, hdisj⟩ := horth T p
  have haux : ∀ A : BitString n, T.val ≤ auxFunc g tags A p ↔ A = atomContrib Z T := by
    intro A
    unfold auxFunc
    rw [atom_le_finset_sup_iff T.prop]
    constructor
    · rintro ⟨T', hT', hle⟩
      have hTT' : T = T' := Subtype.ext ((T'.prop.le_iff_eq T.prop.ne_bot).mp
        (hle.trans inf_le_left))
      subst hTT'
      have hA : T.val ≤ g (ofBitString A) := (Finset.mem_filter.mp hT').2
      have htag : T.val ≤ tags T A p := hle.trans inf_le_right
      by_contra hne
      have hsub_ne : (⟨A, hA⟩ : {A : BitString n // T.val ≤ g (ofBitString A)}) ≠
          ⟨atomContrib Z T, hmem T⟩ := by
        intro hEq
        exact hne (congrArg Subtype.val hEq)
      have hbot : T.val ≤ ⊥ :=
        (le_inf htag htag_top).trans (hdisj ⟨A, hA⟩ ⟨atomContrib Z T, hmem T⟩ hsub_ne).le
      exact T.prop.ne_bot (le_bot_iff.mp hbot)
    · rintro rfl
      exact ⟨T, Finset.mem_filter.mpr ⟨mem_atomFinset T, hmem T⟩, le_inf le_rfl htag_top⟩
  unfold parametricSol
  rw [atom_le_finset_sup_iff T.prop]
  constructor
  · rintro ⟨A, hAu, hle⟩
    rw [(haux A).mp hle] at hAu
    exact (atomContrib_eq_true_iff Z T u).mp (Finset.mem_filter.mp hAu).2
  · intro hle
    exact ⟨atomContrib Z T,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (atomContrib_eq_true_iff Z T u).mpr hle⟩,
      (haux _).mpr rfl⟩

/-- Canonical Boolean-function orthonormal tag family built from any surjection
`π : BitString l → α` (merging extra cells of the `l`-variable Karnaugh map when
`2^(l-1) < |α| < 2^l`, Section 3.3 line 205). -/
def partitionTags {B : Type u} [BooleanAlgebra B] {α : Type*} [DecidableEq α] {l : ℕ}
    (π : BitString l → α) (a : α) (p : Fin l → B) : B :=
  mcf (fun w ↦ ofBool (decide (π w = a))) p

/-- Every canonical partition tag is a Boolean function. -/
theorem partitionTags_isBooleanFunc {B : Type u} [BooleanAlgebra B] {α : Type*} [DecidableEq α]
    {l : ℕ} (π : BitString l → α) (a : α) :
    IsBooleanFunc (partitionTags (B := B) π a) :=
  isBooleanFunc_mcf _

/-- Canonical partition tags always form an orthonormal family (Eqs. 17a–17b). -/
theorem partitionTags_isOrthonormal {B : Type u} [BooleanAlgebra B] {α : Type*} [Fintype α]
    [DecidableEq α] {l : ℕ} (π : BitString l → α) (p : Fin l → B) :
    IsOrthonormalTags (fun a : α ↦ partitionTags (B := B) π a p) := by
  constructor
  · apply le_antisymm le_top
    rw [← sup_minterm_eq_top p]
    refine Finset.sup_le fun w _ ↦ ?_
    calc
      minterm p w = ofBool (decide (π w = π w)) ⊓ minterm p w := by simp
      _ ≤ partitionTags π (π w) p :=
            le_mcf (fun w' ↦ ofBool (decide (π w' = π w))) p w
      _ ≤ Finset.univ.sup (fun a : α ↦ partitionTags π a p) :=
            Finset.le_sup (f := fun a : α ↦ partitionTags π a p) (Finset.mem_univ (π w))
  · intro a₁ a₂ hne
    unfold partitionTags
    rw [mcf_inf]
    refine mcf_eq_bot_of_forall (fun w ↦ ?_) p
    by_cases h1 : π w = a₁
    · simp [h1, hne]
    · simp [h1]

/-- For a surjective partition `π : BitString l → α`, every tag reaches `⊤` at a corner. -/
theorem partitionTags_reaches_top {B : Type u} [BooleanAlgebra B] {α : Type*} [DecidableEq α]
    {l : ℕ} {π : BitString l → α} (hsurj : Function.Surjective π) (a : α) :
    ∃ w : BitString l, partitionTags (B := B) π a (ofBitString w) = ⊤ := by
  obtain ⟨w, hw⟩ := hsurj a
  refine ⟨w, ?_⟩
  unfold partitionTags
  rw [mcf_ofBitString]
  simp [hw]

/-- Shared-pool minimum parameter count `E' = max_{nᵢ ≠ 0} ⌈log₂ nᵢ⌉` (Eq. 20). -/
noncomputable def sharedParamCount {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) : ℕ :=
  (assertedAtoms g).sup (fun T ↦ minAtomParams (atomAppearances g T))

/-- Supremum characterization of `sharedParamCount g`. -/
theorem sharedParamCount_eq_sup {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) :
    sharedParamCount g = (assertedAtoms g).sup (fun T ↦ minAtomParams (atomAppearances g T)) := by
  unfold sharedParamCount
  rfl

/-- Equation (20) identity: `max_{nᵢ ≠ 0} ⌈log₂ nᵢ⌉ = ⌈log₂ (max_{nᵢ ≠ 0} nᵢ)⌉`. -/
theorem sharedParamCount_eq_clog_sup {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) :
    sharedParamCount g =
      minAtomParams ((assertedAtoms g).sup (fun T ↦ atomAppearances g T)) := by
  unfold sharedParamCount minAtomParams
  apply le_antisymm
  · refine Finset.sup_le fun T hT ↦ ?_
    exact Nat.clog_mono_right 2 (Finset.le_sup (f := atomAppearances g) hT)
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    refine Finset.sup_le fun T hT ↦ ?_
    calc
      atomAppearances g T ≤ 2 ^ Nat.clog 2 (atomAppearances g T) :=
        Nat.le_pow_clog (by decide : 1 < 2) _
      _ ≤ 2 ^ (assertedAtoms g).sup (fun T' ↦ Nat.clog 2 (atomAppearances g T')) :=
        Nat.pow_le_pow_right (by decide : 0 < 2)
          (Finset.le_sup (f := fun T' ↦ Nat.clog 2 (atomAppearances g T')) hT)

/-- Existence of a complete general parametric solution using `E' = sharedParamCount g` shared
parameters in `B` (Section 3.3, Eqs. 18 & 20). -/
theorem exists_shared_parametric_solution {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (hcons : consistencyElem g = ⊤) :
    ∃ tags : Atom B → BitString n → (Fin (sharedParamCount g) → B) → B,
      (∀ T A, IsBooleanFunc (tags T A)) ∧
      (∀ p, g (parametricSol g tags p) = ⊤) ∧
      (∀ Z, g Z = ⊤ → ∃ p, parametricSol g tags p = Z) := by
  classical
  have hall : ∀ T : Atom B, atomAppearances g T ≠ 0 := by
    intro T
    exact (atom_le_consistencyElem_iff g T).mp (hcons ▸ le_top)
  have hsurj_exists : ∀ T : Atom B,
      ∃ π : BitString (sharedParamCount g) → {A : BitString n // T.val ≤ g (ofBitString A)},
        Function.Surjective π := by
    intro T
    have hT : T ∈ assertedAtoms g := (mem_assertedAtoms_iff g T).mpr (hall T)
    have hcard_le : Fintype.card {A : BitString n // T.val ≤ g (ofBitString A)} ≤
        Fintype.card (BitString (sharedParamCount g)) := by
      have h1 : Fintype.card {A : BitString n // T.val ≤ g (ofBitString A)} =
          atomAppearances g T := by
        unfold atomAppearances atomSupport
        rw [Fintype.card_subtype]
      rw [h1]
      calc
        atomAppearances g T ≤ 2 ^ minAtomParams (atomAppearances g T) :=
          le_two_pow_minAtomParams _
        _ ≤ 2 ^ sharedParamCount g :=
          Nat.pow_le_pow_right (by decide : 0 < 2)
            (Finset.le_sup (f := fun T' ↦ minAtomParams (atomAppearances g T')) hT)
        _ = Fintype.card (BitString (sharedParamCount g)) := (card_bitString _).symm
    have hne : Nonempty {A : BitString n // T.val ≤ g (ofBitString A)} := by
      have hpos : 0 < (atomSupport g T).card := Nat.pos_of_ne_zero (hall T)
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨A, (mem_atomSupport_iff g T A).mp hA⟩⟩
    obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    exact ⟨Function.invFun f, Function.invFun_surjective hf⟩
  let π : ∀ T : Atom B, BitString (sharedParamCount g) →
      {A : BitString n // T.val ≤ g (ofBitString A)} :=
    fun T ↦ Classical.choose (hsurj_exists T)
  have hπ : ∀ T : Atom B, Function.Surjective (π T) :=
    fun T ↦ Classical.choose_spec (hsurj_exists T)
  let tags : Atom B → BitString n → (Fin (sharedParamCount g) → B) → B :=
    fun T A p ↦
      if hA : T.val ≤ g (ofBitString A) then partitionTags (π T) ⟨A, hA⟩ p else ⊥
  have hbf : ∀ T A, IsBooleanFunc (tags T A) := by
    intro T A
    by_cases hA : T.val ≤ g (ofBitString A)
    · simpa [tags, hA] using partitionTags_isBooleanFunc (B := B) (π T) ⟨A, hA⟩
    · simpa [tags, hA] using isBooleanFunc_const (B := B) (n := sharedParamCount g) ⊥
  have horth : ∀ (T : Atom B) (p : Fin (sharedParamCount g) → B),
      @IsOrthonormalTags B _ {A : BitString n // T.val ≤ g (ofBitString A)}
        (Fintype.ofFinite _) (fun A ↦ tags T A.val p) := by
    intro T p
    let _ : Fintype {A : BitString n // T.val ≤ g (ofBitString A)} := Fintype.ofFinite _
    have heq : (fun A : {A : BitString n // T.val ≤ g (ofBitString A)} ↦ tags T A.val p) =
        fun A ↦ partitionTags (π T) A p := by
      ext A
      simp [tags, A.prop]
    rw [heq]
    exact partitionTags_isOrthonormal (π T) p
  have hreach : ∀ (T : Atom B) (A : BitString n), T.val ≤ g (ofBitString A) →
      ∃ w : BitString (sharedParamCount g), tags T A (ofBitString w) = ⊤ := by
    intro T A hA
    simpa [tags, hA] using partitionTags_reaches_top (B := B) (hπ T) ⟨A, hA⟩
  exact ⟨tags, hbf, fun p ↦ parametricSol_sound hg tags horth p,
    parametricSol_surjective hg tags hbf horth hreach⟩

/-- Sharpness / minimality of `E' = sharedParamCount g` (Eqs. 16 & 20): any orthonormal tag family
in `m` parameters such that every appearance `(T, A)` is activated at atom `T` by some binary
parameter corner `w ∈ {0, 1}ᵐ` requires `sharedParamCount g ≤ m`. -/
theorem sharedParamCount_le_of_orthonormal_tags {B : Type u} [Fintype B] [BooleanAlgebra B]
    {n m : ℕ} (g : (Fin n → B) → B)
    (tags : Atom B → BitString n → (Fin m → B) → B)
    (horth : ∀ (T : Atom B) (p : Fin m → B),
      @IsOrthonormalTags B _ {A : BitString n // T.val ≤ g (ofBitString A)}
        (Fintype.ofFinite _) (fun A ↦ tags T A.val p))
    (hreach : ∀ (T : Atom B) (A : BitString n), T.val ≤ g (ofBitString A) →
      ∃ w : BitString m, T.val ≤ tags T A (ofBitString w)) :
    sharedParamCount g ≤ m := by
  classical
  unfold sharedParamCount
  refine Finset.sup_le fun T _ ↦ ?_
  rw [minAtomParams_le_iff]
  let pick : {A : BitString n // T.val ≤ g (ofBitString A)} → BitString m :=
    fun A ↦ Classical.choose (hreach T A.val A.prop)
  have hpick : ∀ A : {A : BitString n // T.val ≤ g (ofBitString A)},
      T.val ≤ tags T A.val (ofBitString (pick A)) :=
    fun A ↦ Classical.choose_spec (hreach T A.val A.prop)
  have hinj : Function.Injective pick := by
    intro A₁ A₂ hEq
    by_contra hne
    have hdisj := (horth T (ofBitString (pick A₁))).2 A₁ A₂ hne
    have h1 : T.val ≤ tags T A₁.val (ofBitString (pick A₁)) := hpick A₁
    have h2 : T.val ≤ tags T A₂.val (ofBitString (pick A₁)) := hEq ▸ hpick A₂
    have hbot : T.val ≤ ⊥ := (le_inf h1 h2).trans hdisj.le
    exact T.prop.ne_bot (le_bot_iff.mp hbot)
  calc
    atomAppearances g T = Fintype.card {A : BitString n // T.val ≤ g (ofBitString A)} := by
      unfold atomAppearances atomSupport
      rw [Fintype.card_subtype]
    _ ≤ Fintype.card (BitString m) := Fintype.card_le_of_injective pick hinj
    _ = 2 ^ m := card_bitString m

/-- Parameter-count lower bound from surjectivity alone (Eq. 20): for any consistent Boolean
function `g`, any complete general parametric solution `parametricSol g tags` built from
orthonormal Boolean-function tags in `m` parameters requires at least `sharedParamCount g`
parameters. -/
theorem sharedParamCount_le_of_parametric_surjective {B : Type u} [Fintype B] [BooleanAlgebra B]
    {n m : ℕ} {g : (Fin n → B) → B} (hg : IsBooleanFunc g) (hcons : consistencyElem g = ⊤)
    (tags : Atom B → BitString n → (Fin m → B) → B)
    (hbf : ∀ T A, IsBooleanFunc (tags T A))
    (horth : ∀ (T : Atom B) (p : Fin m → B),
      @IsOrthonormalTags B _ {A : BitString n // T.val ≤ g (ofBitString A)}
        (Fintype.ofFinite _) (fun A ↦ tags T A.val p))
    (hsurj : ∀ Z : Fin n → B, g Z = ⊤ → ∃ p : Fin m → B, parametricSol g tags p = Z) :
    sharedParamCount g ≤ m := by
  classical
  refine sharedParamCount_le_of_orthonormal_tags g tags horth ?_
  intro T A₀ hA₀
  have hall : ∀ T' : Atom B, ∃ A : BitString n, T'.val ≤ g (ofBitString A) := by
    intro T'
    have hne : atomAppearances g T' ≠ 0 :=
      (atom_le_consistencyElem_iff g T').mp (hcons ▸ le_top)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact ⟨A, (mem_atomSupport_iff g T' A).mp hA⟩
  let choice : ∀ T' : Atom B, {A : BitString n // T'.val ≤ g (ofBitString A)} :=
    fun T' ↦ if hEq : T' = T then ⟨A₀, hEq ▸ hA₀⟩ else
      ⟨Classical.choose (hall T'), Classical.choose_spec (hall T')⟩
  let Zsol := (solEquivAtomChoice hg).symm choice
  obtain ⟨p, hp⟩ := hsurj Zsol.val Zsol.prop
  have hcoZ : atomContrib Zsol.val T = A₀ := by
    have hright := (solEquivAtomChoice hg).apply_symm_apply choice
    have hT := congr_fun hright T
    have hval := congrArg Subtype.val hT
    simpa [Zsol, solEquivAtomChoice, choice] using hval
  let _ : Fintype {A : BitString n // T.val ≤ g (ofBitString A)} := Fintype.ofFinite _
  obtain ⟨hsup, hdisj⟩ := horth T p
  have hle_sup : T.val ≤ Finset.univ.sup
      (fun A : {A : BitString n // T.val ≤ g (ofBitString A)} ↦ tags T A.val p) :=
    hsup ▸ le_top
  rw [atom_le_finset_sup_iff T.prop] at hle_sup
  obtain ⟨A₁, _, hA₁⟩ := hle_sup
  have haux : ∀ A : BitString n, T.val ≤ auxFunc g tags A p ↔ A = A₁.val := by
    intro A
    unfold auxFunc
    rw [atom_le_finset_sup_iff T.prop]
    constructor
    · rintro ⟨T', hT', hle⟩
      have hTT' : T = T' := Subtype.ext ((T'.prop.le_iff_eq T.prop.ne_bot).mp
        (hle.trans inf_le_left))
      subst hTT'
      have hmem : T.val ≤ g (ofBitString A) := (Finset.mem_filter.mp hT').2
      have htag : T.val ≤ tags T A p := hle.trans inf_le_right
      by_contra hne
      have hsub_ne : (⟨A, hmem⟩ : {A : BitString n // T.val ≤ g (ofBitString A)}) ≠ A₁ := by
        intro hEq
        exact hne (congrArg Subtype.val hEq)
      have hbot : T.val ≤ ⊥ := (le_inf htag hA₁).trans (hdisj ⟨A, hmem⟩ A₁ hsub_ne).le
      exact T.prop.ne_bot (le_bot_iff.mp hbot)
    · rintro rfl
      exact ⟨T, Finset.mem_filter.mpr ⟨mem_atomFinset T, A₁.prop⟩, le_inf le_rfl hA₁⟩
  have hcoP : atomContrib (parametricSol g tags p) T = A₁.val := by
    ext u
    refine Bool.eq_iff_iff.mpr ?_
    rw [atomContrib_eq_true_iff]
    unfold parametricSol
    rw [atom_le_finset_sup_iff T.prop]
    constructor
    · rintro ⟨A, hAu, hle⟩
      rw [(haux A).mp hle] at hAu
      exact (Finset.mem_filter.mp hAu).2
    · intro hAu
      exact ⟨A₁.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAu⟩, (haux A₁.val).mpr rfl⟩
  have hAeq : A₁.val = A₀ := by
    rw [← hcoP, hp, hcoZ]
  rw [hAeq] at hA₁
  exact ⟨atomContrib p T, (atom_le_eval_iff (hbf T A₀) p T).mp hA₁⟩

/-! ### Independent binary parameters and expansion-tree comparisons (Eq. 19, §3.5) -/

/-- Total number of independent binary parameters `E = ∑_{nᵢ ≠ 0} ⌈log₂ nᵢ⌉` across all asserted
atoms (Eq. 19 repaired from the printed index range `1..k` to asserted atoms `0 ≤ i ≤ K-1, nᵢ ≠ 0`,
matching Section 5.3 where `E = 12`). -/
noncomputable def indepParamCount {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) : ℕ :=
  ∑ T ∈ assertedAtoms g, minAtomParams (atomAppearances g T)

/-- Sum characterization of `indepParamCount g`. -/
theorem indepParamCount_eq_sum {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) :
    indepParamCount g = ∑ T ∈ assertedAtoms g, minAtomParams (atomAppearances g T) := by
  unfold indepParamCount
  rfl

/-- Section 3.5 comparison: `E' ≤ E` (the shared parameter count never exceeds the independent
parameter count). -/
theorem sharedParamCount_le_indepParamCount {B : Type u} [Fintype B] [BooleanAlgebra B] {n : ℕ}
    (g : (Fin n → B) → B) :
    sharedParamCount g ≤ indepParamCount g := by
  unfold sharedParamCount indepParamCount
  refine Finset.sup_le fun T hT ↦ ?_
  exact Finset.single_le_sum (f := fun T' ↦ minAtomParams (atomAppearances g T'))
    (fun _ _ ↦ Nat.zero_le _) hT

/-- Section 3.5 comparison: `E ≤ K' * E'`, where `K'` is the number of asserted atoms. -/
theorem indepParamCount_le_mul_sharedParamCount {B : Type u} [Fintype B] [BooleanAlgebra B]
    {n : ℕ} (g : (Fin n → B) → B) :
    indepParamCount g ≤ (assertedAtoms g).card * sharedParamCount g := by
  unfold indepParamCount sharedParamCount
  calc
    ∑ T ∈ assertedAtoms g, minAtomParams (atomAppearances g T)
        ≤ ∑ _T ∈ assertedAtoms g,
            (assertedAtoms g).sup (fun T' ↦ minAtomParams (atomAppearances g T')) :=
          Finset.sum_le_sum fun T hT ↦
            Finset.le_sup (f := fun T' ↦ minAtomParams (atomAppearances g T')) hT
    _ = (assertedAtoms g).card *
          (assertedAtoms g).sup (fun T' ↦ minAtomParams (atomAppearances g T')) := by
          simp

/-- Section 3.5 strict inequality: `E < K' * E'` whenever some asserted atom requires strictly
fewer parameters than `E'` (as in Section 5.3, where `12 < 7 * 2 = 14`). -/
theorem indepParamCount_lt_mul_sharedParamCount {B : Type u} [Fintype B] [BooleanAlgebra B]
    {n : ℕ} (g : (Fin n → B) → B)
    (hstrict : ∃ T ∈ assertedAtoms g, minAtomParams (atomAppearances g T) < sharedParamCount g) :
    indepParamCount g < (assertedAtoms g).card * sharedParamCount g := by
  unfold sharedParamCount at hstrict
  unfold indepParamCount sharedParamCount
  calc
    ∑ T ∈ assertedAtoms g, minAtomParams (atomAppearances g T)
        < ∑ _T ∈ assertedAtoms g,
            (assertedAtoms g).sup (fun T' ↦ minAtomParams (atomAppearances g T')) :=
          Finset.sum_lt_sum
            (fun T hT ↦ Finset.le_sup (f := fun T' ↦ minAtomParams (atomAppearances g T')) hT)
            hstrict
    _ = (assertedAtoms g).card *
          (assertedAtoms g).sup (fun T' ↦ minAtomParams (atomAppearances g T')) := by
          simp

/-- Section 3.5 expansion-tree bounds: `N_conditional ≤ 2 ^ E ≤ (2 ^ K') ^ E' = 2 ^ (K' * E')`. -/
theorem card_collapsed_solutions_le_two_pow_indep {B : Type u} [Fintype B] [BooleanAlgebra B]
    {n : ℕ} (g : (Fin n → B) → B) :
    @Fintype.card {Z : Fin n → CollapsedAlg (consistencyElem g) //
        CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} (Fintype.ofFinite _) ≤
      2 ^ indepParamCount g ∧
      2 ^ indepParamCount g ≤ (2 ^ (assertedAtoms g).card) ^ sharedParamCount g := by
  constructor
  · rw [card_collapsed_solutions_eq_prod g]
    unfold indepParamCount
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun T _ ↦ le_two_pow_minAtomParams _
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (indepParamCount_le_mul_sharedParamCount g)

/-- Independent binary-parameter listing (Section 3.3 & Section 3.5): the `2^E` binary
assignments to `E = indepParamCount g` independent two-valued parameters map surjectively onto all
particular solutions over the collapsed Boolean algebra `CollapsedAlg (consistencyElem g)`. -/
theorem exists_binary_parametric_surjection {B : Type u} [Fintype B] [BooleanAlgebra B]
    {n : ℕ} (g : (Fin n → B) → B) :
    ∃ Φ : BitString (indepParamCount g) →
      {Z : Fin n → CollapsedAlg (consistencyElem g) //
        CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤},
      Function.Surjective Φ := by
  classical
  let _ : Fintype {Z : Fin n → CollapsedAlg (consistencyElem g) //
      CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} := Fintype.ofFinite _
  have hcard :
      @Fintype.card {Z : Fin n → CollapsedAlg (consistencyElem g) //
        CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} (Fintype.ofFinite _) ≤
      Fintype.card (BitString (indepParamCount g)) := by
    rw [card_bitString]
    exact (card_collapsed_solutions_le_two_pow_indep g).1
  have hne : Nonempty {Z : Fin n → CollapsedAlg (consistencyElem g) //
      CollapsedAlg.collapseFunc (consistencyElem g) g Z = ⊤} := by
    have hcons := consistencyElem_collapseFunc_eq_top g
    have hex := (exists_sol_iff_consistencyElem_eq_top
      (CollapsedAlg.collapseFunc_isBooleanFunc (consistencyElem g) g)).mpr hcons
    obtain ⟨Z, hZ⟩ := hex
    exact ⟨⟨Z, hZ⟩⟩
  obtain ⟨f, hf⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨Function.invFun f, Function.invFun_surjective hf⟩

end Papers.arxiv_2302_09118
