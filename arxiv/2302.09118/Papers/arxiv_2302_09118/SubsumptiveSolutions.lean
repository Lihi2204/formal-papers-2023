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

public import Papers.arxiv_2302_09118.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Tactic.Push

/-!
# Subsumptive General Solutions, Disjunctive Eliminants, and Don't-Care Adaptation

This module formalizes Section 3.4 (Equations 21–29) of `arXiv:2302.09118` (*An Overview of
Recent Developments in 'Big' Boolean Equations* by Ali Muhammad Ali Rushdi), holding in an
arbitrary (not necessarily finite) Boolean algebra `B`:

## Main definitions

* `SatisfiesDontCare`: the don't-care operator `f = g ∨ d(h)` (Eqs. 27–29).
* `disjElimStep`, `disjElim`, `totalEliminant`: successive disjunctive eliminants / join
  derivatives `g₁, g₂, …, g_{n+1}` (Eqs. 21a–21c, 26a–26b).
* `BasicSubsumptive`: the basic subsumptive interval chain `ḡⱼ(0, …) ≤ Zⱼ ≤ gⱼ(1, …)`
  (Eqs. 22a–22b).
* `SubsumptiveBounds`, `SatisfiesBounds`, `ValidDoubleIneqBounds`, `ValidDontCareBounds`:
  double-inequality subsumptive solution bounds (Eqs. 23–24) and Rushdi's incompletely-specified
  don't-care adaptation (Eqs. 25–26).
* `subsumptiveToParametric`: general conversion of any valid subsumptive solution into a
  reproductive parametric solution (Section 5.2).

## Main results

* `satisfiesDontCare_iff`, `satisfiesDontCare_bool_iff`: equivalence of `f = g ∨ (d ∧ h)` with
  the interval `g ≤ f ≤ g ∨ h` and with Eqs. (28a)–(28b) on `B₂`.
* `boole_oneVar_eq_top_iff`, `exists_boole_oneVar_eq_top_iff`: Boole's one-variable elimination
  theorem over any Boolean algebra.
* `totalEliminant_eq_sup`, `disjElim_eq_sup`: closed-form disjunctive-eliminant formulas.
* `exists_sol_iff_totalEliminant_eq_top`, `eq_top_iff_basicSubsumptive`: consistency condition
  and basic subsumptive general solution (Eqs. 21–22).
* `validDoubleIneqBounds_iff_dontCare`, `eq_top_iff_satisfiesBounds`: equivalence of the
  double-inequality bounds (Eq. 24) and the don't-care adaptation (Eqs. 25–26), and complete
  characterization of all solutions (Eq. 23).
* `subsumptiveToParametric_sound`, `subsumptiveToParametric_reproductive`: every valid
  subsumptive solution converts to a complete reproductive parametric solution.
-/

public section

namespace Papers.arxiv_2302_09118

open Cslib

universe u

/-! ### Don't-care operator `f = g ∨ d(h)` (Eqs. 27–29) -/

/-- The don't-care relation `f = g ∨ d(h)` (Eqs. 27 & 29): there exists an arbitrary element
`d ∈ B` such that `f = g ⊔ (d ⊓ h)`. -/
def SatisfiesDontCare {B : Type u} [BooleanAlgebra B] (f g h : B) : Prop :=
  ∃ d : B, f = g ⊔ (d ⊓ h)

/-- Exact interval characterization of the don't-care operator in any Boolean algebra:
`f = g ∨ d(h) ↔ g ≤ f ∧ f ≤ g ⊔ h`. -/
theorem satisfiesDontCare_iff {B : Type u} [BooleanAlgebra B] {f g h : B} :
    SatisfiesDontCare f g h ↔ g ≤ f ∧ f ≤ g ⊔ h := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨le_sup_left, sup_le_sup_left inf_le_right g⟩
  · rintro ⟨hgf, hfgh⟩
    refine ⟨f, ?_⟩
    rw [sup_inf_left, sup_eq_right.mpr hgf, inf_eq_left.mpr hfgh]

/-- Two-valued characterization of the don't-care operator (Eqs. 28a–28b):
`f = g ∨ d(h)` iff `(g = 1 → f = 1) ∧ (g = 0 ∧ h = 0 → f = 0)`. -/
theorem satisfiesDontCare_bool_iff (f g h : Bool) :
    SatisfiesDontCare f g h ↔ (g = true → f = true) ∧ (g = false ∧ h = false → f = false) := by
  rw [satisfiesDontCare_iff]
  cases f <;> cases g <;> cases h <;> decide

/-- Functional don't-care characterization (Eq. 29): an arbitrary function `d : α → B` satisfies
`∀ x, f x = g x ⊔ (d x ⊓ h x)` iff `g x ≤ f x ≤ g x ⊔ h x` pointwise. -/
theorem exists_fun_dontCare_iff {α : Type*} {B : Type u} [BooleanAlgebra B]
    (f g h : α → B) :
    (∃ d : α → B, ∀ x, f x = g x ⊔ (d x ⊓ h x)) ↔ ∀ x, g x ≤ f x ∧ f x ≤ g x ⊔ h x := by
  constructor
  · rintro ⟨d, hd⟩ x
    exact satisfiesDontCare_iff.mp ⟨d x, hd x⟩
  · intro hle
    refine ⟨f, fun x ↦ ?_⟩
    have ⟨hgf, hfgh⟩ := hle x
    rw [sup_inf_left, sup_eq_right.mpr hgf, inf_eq_left.mpr hfgh]

/-! ### One-variable Boole elimination and double-inequality bounds -/

/-- Boole's one-variable elimination theorem in any Boolean algebra:
`(a ⊓ z) ⊔ (b ⊓ zᶜ) = ⊤ ↔ bᶜ ≤ z ∧ z ≤ a`. -/
theorem boole_oneVar_eq_top_iff {B : Type u} [BooleanAlgebra B] (a b z : B) :
    (a ⊓ z) ⊔ (b ⊓ zᶜ) = ⊤ ↔ bᶜ ≤ z ∧ z ≤ a := by
  constructor
  · intro h
    have hbot : (aᶜ ⊔ zᶜ) ⊓ (bᶜ ⊔ z) = ⊥ := by
      have hc := congrArg Compl.compl h
      simpa only [compl_sup, compl_inf, compl_compl, compl_top] using hc
    have h1 : bᶜ ⊓ zᶜ = ⊥ := by
      refine le_bot_iff.mp ?_
      calc
        bᶜ ⊓ zᶜ = zᶜ ⊓ bᶜ := inf_comm _ _
        _ ≤ (aᶜ ⊔ zᶜ) ⊓ (bᶜ ⊔ z) := inf_le_inf le_sup_right le_sup_left
        _ = ⊥ := hbot
    have h2 : z ⊓ aᶜ = ⊥ := by
      refine le_bot_iff.mp ?_
      calc
        z ⊓ aᶜ = aᶜ ⊓ z := inf_comm _ _
        _ ≤ (aᶜ ⊔ zᶜ) ⊓ (bᶜ ⊔ z) := inf_le_inf le_sup_left le_sup_right
        _ = ⊥ := hbot
    have hbz : bᶜ ≤ z := by
      have hd : Disjoint bᶜ zᶜ := disjoint_iff.mpr h1
      simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hd
    have hza : z ≤ a := by
      have hd : Disjoint z aᶜ := disjoint_iff.mpr h2
      simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hd
    exact ⟨hbz, hza⟩
  · rintro ⟨hbz, hza⟩
    have h1 : a ⊓ z = z := inf_eq_right.mpr hza
    have h2 : zᶜ ≤ b := by
      rw [← compl_compl b]
      exact compl_le_compl hbz
    have h3 : b ⊓ zᶜ = zᶜ := inf_eq_right.mpr h2
    rw [h1, h3, sup_compl_eq_top]

/-- Consistency condition for a one-variable Boolean equation in any Boolean algebra:
`∃ z, (a ⊓ z) ⊔ (b ⊓ zᶜ) = ⊤` iff `a ⊔ b = ⊤` (equivalently `bᶜ ≤ a`). -/
theorem exists_boole_oneVar_eq_top_iff {B : Type u} [BooleanAlgebra B] (a b : B) :
    (∃ z : B, (a ⊓ z) ⊔ (b ⊓ zᶜ) = ⊤) ↔ a ⊔ b = ⊤ := by
  constructor
  · rintro ⟨z, hz⟩
    have ⟨hbz, hza⟩ := (boole_oneVar_eq_top_iff a b z).mp hz
    have hba : bᶜ ≤ a := hbz.trans hza
    rw [← compl_eq_bot, compl_sup]
    have hd : Disjoint bᶜ aᶜ := disjoint_compl_right.mono_left hba
    rw [inf_comm]
    exact hd.eq_bot
  · intro hab
    have hba : bᶜ ≤ a := by
      have hc : aᶜ ⊓ bᶜ = ⊥ := by
        rw [← compl_sup, hab, compl_top]
      have hd : Disjoint bᶜ aᶜ := disjoint_iff.mpr (by rw [inf_comm]; exact hc)
      simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hd
    exact ⟨a, (boole_oneVar_eq_top_iff a b a).mpr ⟨hba, le_rfl⟩⟩

/-- When `a ⊔ b = ⊤`, the double-inequality lower bound interval `[bᶜ ⊓ a, bᶜ]` collapses to `bᶜ`
and the upper bound interval `[a, bᶜ ⊔ a]` collapses to `a` (Section 3.4, Eqs. 23–24). -/
theorem double_ineq_collapse_of_sup_eq_top {B : Type u} [BooleanAlgebra B] {a b s t : B}
    (hab : a ⊔ b = ⊤) (hs : bᶜ ⊓ a ≤ s ∧ s ≤ bᶜ) (ht : a ≤ t ∧ t ≤ bᶜ ⊔ a) :
    s = bᶜ ∧ t = a := by
  have hba : bᶜ ≤ a := by
    have hc : aᶜ ⊓ bᶜ = ⊥ := by
      rw [← compl_sup, hab, compl_top]
    have hd : Disjoint bᶜ aᶜ := disjoint_iff.mpr (by rw [inf_comm]; exact hc)
    simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hd
  have hinf : bᶜ ⊓ a = bᶜ := inf_eq_left.mpr hba
  have hsup : bᶜ ⊔ a = a := sup_eq_right.mpr hba
  exact ⟨le_antisymm hs.2 (hinf ▸ hs.1), le_antisymm (hsup ▸ ht.2) ht.1⟩

/-- Equivalence of the double-inequality lower bound (Eq. 24a/24c) with Rushdi's don't-care form
(Eq. 25a/25c). -/
theorem lowerBound_iff_dontCare {B : Type u} [BooleanAlgebra B] (a b s : B) :
    (bᶜ ⊓ a ≤ s ∧ s ≤ bᶜ) ↔ SatisfiesDontCare s (bᶜ ⊓ a) bᶜ := by
  rw [satisfiesDontCare_iff, sup_eq_right.mpr inf_le_left]

/-- Equivalence of the double-inequality upper bound (Eq. 24b/24d) with Rushdi's don't-care form
(Eq. 25b/25d). -/
theorem upperBound_iff_dontCare {B : Type u} [BooleanAlgebra B] (a b t : B) :
    (a ≤ t ∧ t ≤ bᶜ ⊔ a) ↔ SatisfiesDontCare t a bᶜ := by
  rw [satisfiesDontCare_iff, sup_comm]

/-- Subsumptive-to-parametric conversion in any Boolean algebra (Section 5.2): for `s ≤ t`,
`s ≤ z ≤ t` iff `z = s ⊔ (p ⊓ t)` for some parameter `p ∈ B` (reproductively with `p = z`). -/
theorem interval_iff_exists_param {B : Type u} [BooleanAlgebra B] {s t z : B} (hst : s ≤ t) :
    (s ≤ z ∧ z ≤ t) ↔ ∃ p : B, z = s ⊔ (p ⊓ t) := by
  constructor
  · rintro ⟨hsz, hzt⟩
    refine ⟨z, ?_⟩
    rw [inf_eq_left.mpr hzt, sup_eq_right.mpr hsz]
  · rintro ⟨p, rfl⟩
    exact ⟨le_sup_left, sup_le hst inf_le_right⟩

/-! ### Disjunctive eliminants / join derivatives (Eqs. 21a–21c, 26a–26b) -/

/-- Boole–Shannon expansion in the first variable of any Boolean function `g : B^{n+1} → B`. -/
theorem IsBooleanFunc.head_expansion {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin (n + 1) → B) → B} (hg : IsBooleanFunc g) (z : B) (Z : Fin n → B) :
    g (Fin.cons z Z) = (g (Fin.cons ⊤ Z) ⊓ z) ⊔ (g (Fin.cons ⊥ Z) ⊓ zᶜ) := by
  have h1 := (hg.fixHead true).eq_mcf Z
  have h0 := (hg.fixHead false).eq_mcf Z
  simp only [ofBool_true] at h1
  simp only [ofBool_false] at h0
  rw [hg.eq_mcf (Fin.cons z Z), h1, h0]
  apply le_antisymm
  · rw [mcf_le_iff]
    intro A
    let A' : BitString n := fun i ↦ A i.succ
    have hA : A = Fin.cons (A 0) A' := by
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hA, minterm_cons]
    have hof : ∀ c : Bool, ofBitString (B := B) (Fin.cons c A') =
        Fin.cons (ofBool c) (ofBitString A') := by
      intro c
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : A 0
    · rw [hof false, ofBool_false, literal_false]
      refine le_sup_of_le_right ?_
      have hle : g (Fin.cons ⊥ (ofBitString A')) ⊓ minterm Z A' ≤
          mcf (fun A'' ↦ g (Fin.cons ⊥ (ofBitString A''))) Z :=
        le_mcf (fun A'' ↦ g (Fin.cons ⊥ (ofBitString A''))) Z A'
      calc
        g (Fin.cons ⊥ (ofBitString A')) ⊓ (zᶜ ⊓ minterm Z A')
            = (g (Fin.cons ⊥ (ofBitString A')) ⊓ minterm Z A') ⊓ zᶜ := by ac_rfl
        _ ≤ _ := inf_le_inf_right zᶜ hle
    · rw [hof true, ofBool_true, literal_true]
      refine le_sup_of_le_left ?_
      have hle : g (Fin.cons ⊤ (ofBitString A')) ⊓ minterm Z A' ≤
          mcf (fun A'' ↦ g (Fin.cons ⊤ (ofBitString A''))) Z :=
        le_mcf (fun A'' ↦ g (Fin.cons ⊤ (ofBitString A''))) Z A'
      calc
        g (Fin.cons ⊤ (ofBitString A')) ⊓ (z ⊓ minterm Z A')
            = (g (Fin.cons ⊤ (ofBitString A')) ⊓ minterm Z A') ⊓ z := by ac_rfl
        _ ≤ _ := inf_le_inf_right z hle
  · refine sup_le ?_ ?_
    · rw [inf_comm, inf_mcf_left]
      refine Finset.sup_le fun A' _ ↦ ?_
      have hof : Fin.cons (⊤ : B) (ofBitString A') = ofBitString (Fin.cons true A') := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      have hm : minterm (Fin.cons z Z) (Fin.cons true A') = z ⊓ minterm Z A' := by
        rw [minterm_cons, literal_true]
      calc
        z ⊓ (g (Fin.cons ⊤ (ofBitString A')) ⊓ minterm Z A')
            = g (ofBitString (Fin.cons true A')) ⊓ minterm (Fin.cons z Z) (Fin.cons true A') := by
                rw [hof, hm]
                ac_rfl
        _ ≤ mcf (fun A ↦ g (ofBitString A)) (Fin.cons z Z) :=
              le_mcf (fun A ↦ g (ofBitString A)) (Fin.cons z Z) (Fin.cons true A')
    · rw [inf_comm, inf_mcf_left]
      refine Finset.sup_le fun A' _ ↦ ?_
      have hof : Fin.cons (⊥ : B) (ofBitString A') = ofBitString (Fin.cons false A') := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      have hm : minterm (Fin.cons z Z) (Fin.cons false A') = zᶜ ⊓ minterm Z A' := by
        rw [minterm_cons, literal_false]
      calc
        zᶜ ⊓ (g (Fin.cons ⊥ (ofBitString A')) ⊓ minterm Z A')
            = g (ofBitString (Fin.cons false A')) ⊓ minterm (Fin.cons z Z) (Fin.cons false A') := by
                rw [hof, hm]
                ac_rfl
        _ ≤ mcf (fun A ↦ g (ofBitString A)) (Fin.cons z Z) :=
              le_mcf (fun A ↦ g (ofBitString A)) (Fin.cons z Z) (Fin.cons false A')

/-- Single disjunctive elimination step (join derivative, Eq. 21b):
`g_{k}(Z_k, …) = g_{k-1}(1, Z_k, …) ∨ g_{k-1}(0, Z_k, …)`. -/
def disjElimStep {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin (n + 1) → B) → B) (Z : Fin n → B) : B :=
  g (Fin.cons ⊤ Z) ⊔ g (Fin.cons ⊥ Z)

/-- Evaluation lemma for `disjElimStep`. -/
theorem disjElimStep_apply {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin (n + 1) → B) → B) (Z : Fin n → B) :
    disjElimStep g Z = g (Fin.cons ⊤ Z) ⊔ g (Fin.cons ⊥ Z) := by
  unfold disjElimStep
  rfl

/-- Disjunctive elimination preserves `IsBooleanFunc`. -/
theorem disjElimStep_isBooleanFunc {B : Type u} [BooleanAlgebra B] {n : ℕ}
    {g : (Fin (n + 1) → B) → B} (hg : IsBooleanFunc g) :
    IsBooleanFunc (disjElimStep g) :=
  (hg.fixHead true).sup (hg.fixHead false)

/-- Total disjunctive eliminant `g_{n+1}` obtained by eliminating all `n` variables recursively
(Eq. 21c). -/
def totalEliminant {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ}, ((Fin n → B) → B) → B
  | 0, g => g Fin.elim0
  | _ + 1, g => totalEliminant (disjElimStep g)

/-- Closed-form identity for `totalEliminant` (Eq. 21c): `g_{n+1} = ⋁_{A ∈ {0,1}ⁿ} g(A)`. -/
theorem totalEliminant_eq_sup {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} (g : (Fin n → B) → B),
      totalEliminant g = Finset.univ.sup (fun A : BitString n ↦ g (ofBitString A))
  | 0, g => by
      have huniv : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext A
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim A Fin.elim0
      have h0 : ofBitString (B := B) Fin.elim0 = Fin.elim0 := by
        ext i
        exact Fin.elim0 i
      rw [totalEliminant, huniv, Finset.sup_singleton, h0]
  | n + 1, g => by
      rw [totalEliminant, totalEliminant_eq_sup (disjElimStep g)]
      unfold disjElimStep
      apply le_antisymm
      · refine Finset.sup_le fun A' _ ↦ sup_le ?_ ?_
        · have hof : Fin.cons (⊤ : B) (ofBitString A') = ofBitString (Fin.cons true A') := by
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [hof]
          exact Finset.le_sup (s := (Finset.univ : Finset (BitString (n + 1))))
            (f := fun A ↦ g (ofBitString A)) (b := Fin.cons true A') (Finset.mem_univ _)
        · have hof : Fin.cons (⊥ : B) (ofBitString A') = ofBitString (Fin.cons false A') := by
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [hof]
          exact Finset.le_sup (s := (Finset.univ : Finset (BitString (n + 1))))
            (f := fun A ↦ g (ofBitString A)) (b := Fin.cons false A') (Finset.mem_univ _)
      · refine Finset.sup_le fun A _ ↦ ?_
        let A' : BitString n := fun i ↦ A i.succ
        have hA : A = Fin.cons (A 0) A' := by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        have hof : ∀ c : Bool, ofBitString (B := B) (Fin.cons c A') =
            Fin.cons (ofBool c) (ofBitString A') := by
          intro c
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hA]
        cases A 0
        · rw [hof false, ofBool_false]
          exact le_sup_right.trans (Finset.le_sup
            (f := fun A'' : BitString n ↦
              g (Fin.cons ⊤ (ofBitString A'')) ⊔ g (Fin.cons ⊥ (ofBitString A'')))
            (Finset.mem_univ A'))
        · rw [hof true, ofBool_true]
          exact le_sup_left.trans (Finset.le_sup
            (f := fun A'' : BitString n ↦
              g (Fin.cons ⊤ (ofBitString A'')) ⊔ g (Fin.cons ⊥ (ofBitString A'')))
            (Finset.mem_univ A'))

/-- Iterated `k`-th disjunctive eliminant `g_{k+1}` eliminating the first `k` variables of
`g : B^{k+m} → B` (Eqs. 21a–21c). -/
def disjElim {B : Type u} [BooleanAlgebra B] :
    ∀ (k : ℕ) {m : ℕ}, ((Fin (k + m) → B) → B) → ((Fin m → B) → B)
  | 0, _, g => fun Z ↦ g (Z ∘ Fin.cast (Nat.zero_add _))
  | k + 1, m, g =>
      disjElim k (m := m) (disjElimStep (fun Z ↦ g (Z ∘ Fin.cast (Nat.succ_add k m))))

private theorem cons_append_comp_cast {B : Type u} [BooleanAlgebra B] {k m : ℕ}
    (c : Bool) (A : BitString k) (Z : Fin m → B) :
    (Fin.cons (ofBool c) (Fin.append (ofBitString A) Z)) ∘ Fin.cast (Nat.succ_add k m) =
      Fin.append (ofBitString (Fin.cons c A)) Z := by
  ext i
  refine Fin.addCases (m := k + 1) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.append_left]
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · have hc : Fin.cast (Nat.succ_add k m) (Fin.castAdd m (0 : Fin (k + 1))) = 0 :=
        Fin.ext rfl
      simp [hc]
    · have hc : Fin.cast (Nat.succ_add k m) (Fin.castAdd m a'.succ) =
          (Fin.castAdd m a').succ := Fin.ext (by simp)
      simp [hc, Fin.append_left]
  · rw [Fin.append_right]
    have hc : Fin.cast (Nat.succ_add k m) (Fin.natAdd (k + 1) b) =
        (Fin.natAdd k b).succ := Fin.ext (by simp; omega)
    simp [hc, Fin.append_right]

/-- Closed-form formula for the `k`-th disjunctive eliminant:
`g_{k+1}(Z) = ⋁_{A ∈ {0,1}ᵏ} g(A, Z)`. -/
theorem disjElim_eq_sup {B : Type u} [BooleanAlgebra B] :
    ∀ (k : ℕ) {m : ℕ} (g : (Fin (k + m) → B) → B) (Z : Fin m → B),
      disjElim k g Z =
        Finset.univ.sup (fun A : BitString k ↦ g (Fin.append (ofBitString A) Z))
  | 0, m, g, Z => by
      have huniv : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext A
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim A Fin.elim0
      rw [disjElim, huniv, Finset.sup_singleton]
      dsimp only
      congr 1
      ext i
      refine Fin.addCases (m := 0) (n := m) (fun a ↦ Fin.elim0 a) (fun b ↦ ?_) i
      rw [Function.comp_apply, Fin.append_right]
      congr 1
      exact Fin.ext (by simp)
  | k + 1, m, g, Z => by
      rw [disjElim, disjElim_eq_sup k]
      unfold disjElimStep
      apply le_antisymm
      · refine Finset.sup_le fun A _ ↦ sup_le ?_ ?_
        · dsimp only
          have h1 := cons_append_comp_cast true A Z
          rw [ofBool_true] at h1
          rw [h1]
          exact Finset.le_sup (s := (Finset.univ : Finset (BitString (k + 1))))
            (f := fun A₁ ↦ g (Fin.append (ofBitString A₁) Z)) (b := Fin.cons true A)
            (Finset.mem_univ _)
        · dsimp only
          have h0 := cons_append_comp_cast false A Z
          rw [ofBool_false] at h0
          rw [h0]
          exact Finset.le_sup (s := (Finset.univ : Finset (BitString (k + 1))))
            (f := fun A₁ ↦ g (Fin.append (ofBitString A₁) Z)) (b := Fin.cons false A)
            (Finset.mem_univ _)
      · refine Finset.sup_le fun A _ ↦ ?_
        let A' : BitString k := fun i ↦ A i.succ
        have hA : A = Fin.cons (A 0) A' := by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hA]
        cases A 0
        · have h0 := (cons_append_comp_cast false A' Z).symm
          rw [ofBool_false] at h0
          rw [h0]
          exact le_sup_right.trans (Finset.le_sup
            (f := fun A'' : BitString k ↦
              g ((Fin.cons ⊤ (Fin.append (ofBitString A'') Z)) ∘
                  Fin.cast (Nat.succ_add k m)) ⊔
              g ((Fin.cons ⊥ (Fin.append (ofBitString A'') Z)) ∘
                  Fin.cast (Nat.succ_add k m)))
            (Finset.mem_univ A'))
        · have h1 := (cons_append_comp_cast true A' Z).symm
          rw [ofBool_true] at h1
          rw [h1]
          exact le_sup_left.trans (Finset.le_sup
            (f := fun A'' : BitString k ↦
              g ((Fin.cons ⊤ (Fin.append (ofBitString A'') Z)) ∘
                  Fin.cast (Nat.succ_add k m)) ⊔
              g ((Fin.cons ⊥ (Fin.append (ofBitString A'') Z)) ∘
                  Fin.cast (Nat.succ_add k m)))
            (Finset.mem_univ A'))

/-! ### Basic subsumptive general solution (Eqs. 22a–22b) -/

/-- The basic subsumptive general solution chain (Eqs. 22a–22b):
`ḡⱼ(0, Z_{j+1}, …, Zₙ) ≤ Zⱼ ≤ gⱼ(1, Z_{j+1}, …, Zₙ)` for `j = n, n - 1, …, 1`,
together with consistency `g_{n+1} = ⊤`. -/
def BasicSubsumptive {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ}, ((Fin n → B) → B) → (Fin n → B) → Prop
  | 0, g, _ => g Fin.elim0 = ⊤
  | _ + 1, g, Z =>
      (g (Fin.cons ⊥ (Z ∘ Fin.succ)))ᶜ ≤ Z 0 ∧
      Z 0 ≤ g (Fin.cons ⊤ (Z ∘ Fin.succ)) ∧
      BasicSubsumptive (disjElimStep g) (Z ∘ Fin.succ)

/-- Basic subsumptive general solution theorem (Eqs. 22a–22b) in any Boolean algebra `B`:
`g(Z) = ⊤` iff `Z` satisfies the successive subsumptive interval chain `BasicSubsumptive g Z`. -/
theorem eq_top_iff_basicSubsumptive {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} {g : (Fin n → B) → B} (_hg : IsBooleanFunc g) (Z : Fin n → B),
      g Z = ⊤ ↔ BasicSubsumptive g Z
  | 0, g, _, Z => by
      have hZ : Z = Fin.elim0 := Subsingleton.elim Z Fin.elim0
      rw [hZ, BasicSubsumptive]
  | n + 1, g, hg, Z => by
      have hZ : Z = Fin.cons (Z 0) (Z ∘ Fin.succ) := by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [BasicSubsumptive, ← eq_top_iff_basicSubsumptive (disjElimStep_isBooleanFunc hg)]
      conv_lhs => rw [hZ, hg.head_expansion (Z 0) (Z ∘ Fin.succ)]
      rw [boole_oneVar_eq_top_iff]
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨hlo, hhi, ?_⟩
        exact (exists_boole_oneVar_eq_top_iff _ _).mp
          ⟨Z 0, (boole_oneVar_eq_top_iff _ _ _).mpr ⟨hlo, hhi⟩⟩
      · rintro ⟨hlo, hhi, _⟩
        exact ⟨hlo, hhi⟩

/-- Consistency theorem in ANY Boolean algebra (Section 3.4, line 237):
a Boolean equation `g(Z) = ⊤` has a solution `Z ∈ Bⁿ` iff `totalEliminant g = ⊤`. -/
theorem exists_sol_iff_totalEliminant_eq_top {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} {g : (Fin n → B) → B} (_hg : IsBooleanFunc g),
      (∃ Z : Fin n → B, g Z = ⊤) ↔ totalEliminant g = ⊤
  | 0, g, _ => by
      rw [totalEliminant]
      constructor
      · rintro ⟨Z, hZ⟩
        rwa [Subsingleton.elim Z Fin.elim0] at hZ
      · intro h
        exact ⟨Fin.elim0, h⟩
  | n + 1, g, hg => by
      rw [totalEliminant, ← exists_sol_iff_totalEliminant_eq_top (disjElimStep_isBooleanFunc hg)]
      constructor
      · rintro ⟨Z, hZ⟩
        have hcons := (eq_top_iff_basicSubsumptive hg Z).mp hZ
        exact ⟨Z ∘ Fin.succ,
          (eq_top_iff_basicSubsumptive (disjElimStep_isBooleanFunc hg) (Z ∘ Fin.succ)).mpr
            hcons.2.2⟩
      · rintro ⟨Z', hZ'⟩
        have hstep : g (Fin.cons ⊤ Z') ⊔ g (Fin.cons ⊥ Z') = ⊤ := hZ'
        obtain ⟨z₀, hz₀⟩ := (exists_boole_oneVar_eq_top_iff _ _).mpr hstep
        refine ⟨Fin.cons z₀ Z', ?_⟩
        rw [hg.head_expansion z₀ Z']
        exact hz₀

/-! ### Double-inequality subsumptive solution & don't-care adaptation (Eqs. 23–26) -/

/-- A hierarchical system of lower and upper subsumptive bound functions `(sₖ, tₖ)` for
`k = 1, …, n`, where `sₖ` and `tₖ` depend on `(Z_{k+1}, …, Zₙ)` (Eqs. 23a–23b). -/
inductive SubsumptiveBounds (B : Type u) : ℕ → Type u
  | nil : SubsumptiveBounds B 0
  | cons {n : ℕ} (s t : (Fin n → B) → B) (rest : SubsumptiveBounds B n) :
      SubsumptiveBounds B (n + 1)

/-- The subsumptive interval constraints `sₖ(Z_{k+1}, …, Zₙ) ≤ Zₖ ≤ tₖ(Z_{k+1}, …, Zₙ)`
(Eqs. 23a–23b). -/
def SatisfiesBounds {B : Type u} [LE B] :
    ∀ {n : ℕ}, SubsumptiveBounds B n → (Fin n → B) → Prop
  | 0, .nil, _ => True
  | _ + 1, .cons s t rest, Z =>
      s (Z ∘ Fin.succ) ≤ Z 0 ∧ Z 0 ≤ t (Z ∘ Fin.succ) ∧ SatisfiesBounds rest (Z ∘ Fin.succ)

/-- Base equation for `SatisfiesBounds` on `nil`. -/
@[simp]
theorem satisfiesBounds_nil {B : Type u} [LE B] (Z : Fin 0 → B) :
    SatisfiesBounds (B := B) .nil Z ↔ True := Iff.rfl

/-- Step characterization for `SatisfiesBounds` on `cons`. -/
theorem satisfiesBounds_cons {B : Type u} [LE B] {n : ℕ}
    (s t : (Fin n → B) → B) (rest : SubsumptiveBounds B n) (Z : Fin (n + 1) → B) :
    SatisfiesBounds (.cons s t rest) Z ↔
      s (Z ∘ Fin.succ) ≤ Z 0 ∧ Z 0 ≤ t (Z ∘ Fin.succ) ∧ SatisfiesBounds rest (Z ∘ Fin.succ) :=
  Iff.rfl

/-- Validity condition for double-inequality subsumptive bounds (Eqs. 24a–24d). -/
def ValidDoubleIneqBounds {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ}, ((Fin n → B) → B) → SubsumptiveBounds B n → Prop
  | 0, _, .nil => True
  | _ + 1, g, .cons s t rest =>
      (∀ Z', (g (Fin.cons ⊥ Z'))ᶜ ⊓ g (Fin.cons ⊤ Z') ≤ s Z' ∧
          s Z' ≤ (g (Fin.cons ⊥ Z'))ᶜ) ∧
      (∀ Z', g (Fin.cons ⊤ Z') ≤ t Z' ∧
          t Z' ≤ (g (Fin.cons ⊥ Z'))ᶜ ⊔ g (Fin.cons ⊤ Z')) ∧
      ValidDoubleIneqBounds (disjElimStep g) rest

/-- Base equation for `ValidDoubleIneqBounds` on `nil`. -/
@[simp]
theorem validDoubleIneqBounds_nil {B : Type u} [BooleanAlgebra B] (g : (Fin 0 → B) → B) :
    ValidDoubleIneqBounds g .nil ↔ True := Iff.rfl

/-- Step characterization for `ValidDoubleIneqBounds` on `cons`. -/
theorem validDoubleIneqBounds_cons {B : Type u} [BooleanAlgebra B] {n : ℕ}
    (g : (Fin (n + 1) → B) → B) (s t : (Fin n → B) → B) (rest : SubsumptiveBounds B n) :
    ValidDoubleIneqBounds g (.cons s t rest) ↔
      (∀ Z', (g (Fin.cons ⊥ Z'))ᶜ ⊓ g (Fin.cons ⊤ Z') ≤ s Z' ∧
          s Z' ≤ (g (Fin.cons ⊥ Z'))ᶜ) ∧
      (∀ Z', g (Fin.cons ⊤ Z') ≤ t Z' ∧
          t Z' ≤ (g (Fin.cons ⊥ Z'))ᶜ ⊔ g (Fin.cons ⊤ Z')) ∧
      ValidDoubleIneqBounds (disjElimStep g) rest :=
  Iff.rfl

/-- Validity condition in Rushdi's incompletely-specified don't-care form
(Eqs. 25a–25d, 26c–26d). -/
def ValidDontCareBounds {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ}, ((Fin n → B) → B) → SubsumptiveBounds B n → Prop
  | 0, _, .nil => True
  | _ + 1, g, .cons s t rest =>
      (∀ Z', SatisfiesDontCare (s Z')
          ((g (Fin.cons ⊥ Z'))ᶜ ⊓ g (Fin.cons ⊤ Z')) (g (Fin.cons ⊥ Z'))ᶜ) ∧
      (∀ Z', SatisfiesDontCare (t Z')
          (g (Fin.cons ⊤ Z')) (g (Fin.cons ⊥ Z'))ᶜ) ∧
      ValidDontCareBounds (disjElimStep g) rest

/-- Equivalence of the double-inequality formulation (Eq. 24) and Rushdi's incompletely-specified
don't-care adaptation (Eqs. 25–26). -/
theorem validDoubleIneqBounds_iff_dontCare {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} (g : (Fin n → B) → B) (bnd : SubsumptiveBounds B n),
      ValidDoubleIneqBounds g bnd ↔ ValidDontCareBounds g bnd
  | 0, _, .nil => Iff.rfl
  | _ + 1, g, .cons s t rest => by
      simp only [ValidDoubleIneqBounds, ValidDontCareBounds,
        lowerBound_iff_dontCare, upperBound_iff_dontCare,
        validDoubleIneqBounds_iff_dontCare (disjElimStep g) rest]

/-- Main Subsumptive General Solution Theorem (Eqs. 23–26) in any Boolean algebra `B`:
given any consistent Boolean function `g` (`totalEliminant g = ⊤`) and any valid double-inequality
(equivalently don't-care) subsumptive bounds `bnd`, a tuple `Z ∈ Bⁿ` solves `g(Z) = ⊤` iff it
satisfies `SatisfiesBounds bnd Z`. -/
theorem eq_top_iff_satisfiesBounds {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} {g : (Fin n → B) → B} (_hg : IsBooleanFunc g)
      {bnd : SubsumptiveBounds B n} (_hbnd : ValidDoubleIneqBounds g bnd)
      (_hcons : totalEliminant g = ⊤) (Z : Fin n → B),
      g Z = ⊤ ↔ SatisfiesBounds bnd Z
  | 0, g, _, .nil, _, hcons, Z => by
      have hZ : Z = Fin.elim0 := Subsingleton.elim Z Fin.elim0
      rw [hZ, SatisfiesBounds]
      exact iff_true_intro hcons
  | n + 1, g, hg, .cons s t rest, hbnd, hcons, Z => by
      obtain ⟨hs, ht, hrest⟩ := hbnd
      have htail_iff : disjElimStep g (Z ∘ Fin.succ) = ⊤ ↔ SatisfiesBounds rest (Z ∘ Fin.succ) :=
        eq_top_iff_satisfiesBounds (disjElimStep_isBooleanFunc hg) hrest hcons (Z ∘ Fin.succ)
      rw [eq_top_iff_basicSubsumptive hg Z, BasicSubsumptive,
        ← eq_top_iff_basicSubsumptive (disjElimStep_isBooleanFunc hg), SatisfiesBounds]
      constructor
      · rintro ⟨hlo, hhi, htail⟩
        have ⟨hs_eq, ht_eq⟩ :=
          double_ineq_collapse_of_sup_eq_top htail (hs (Z ∘ Fin.succ)) (ht (Z ∘ Fin.succ))
        rw [hs_eq, ht_eq]
        exact ⟨hlo, hhi, htail_iff.mp htail⟩
      · rintro ⟨hlo, hhi, htail⟩
        have htail' : disjElimStep g (Z ∘ Fin.succ) = ⊤ := htail_iff.mpr htail
        have ⟨hs_eq, ht_eq⟩ :=
          double_ineq_collapse_of_sup_eq_top htail' (hs (Z ∘ Fin.succ)) (ht (Z ∘ Fin.succ))
        rw [hs_eq] at hlo
        rw [ht_eq] at hhi
        exact ⟨hlo, hhi, htail'⟩

/-- Conversion of any valid subsumptive bound system `bnd` into an explicit parametric solution
`Zₖ = sₖ(Z_{k+1}, …) ⊔ (pₖ ⊓ tₖ(Z_{k+1}, …))` (generalizing Section 5.2, Eqs. 41 → 42, 44). -/
def subsumptiveToParametric {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ}, SubsumptiveBounds B n → (Fin n → B) → (Fin n → B)
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .cons s t rest, p =>
      let tail := subsumptiveToParametric rest (p ∘ Fin.succ)
      Fin.cons (s tail ⊔ (p 0 ⊓ t tail)) tail

/-- Soundness of subsumptive-to-parametric conversion: for any consistent `g` and valid
subsumptive bounds `bnd`, `subsumptiveToParametric bnd p` solves `g(Z) = ⊤` for every `p ∈ Bⁿ`. -/
theorem subsumptiveToParametric_sound {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} {g : (Fin n → B) → B} (_hg : IsBooleanFunc g)
      {bnd : SubsumptiveBounds B n} (_hbnd : ValidDoubleIneqBounds g bnd)
      (_hcons : totalEliminant g = ⊤) (p : Fin n → B),
      g (subsumptiveToParametric bnd p) = ⊤
  | 0, g, _, .nil, _, hcons, _ => hcons
  | n + 1, g, hg, .cons s t rest, hbnd, hcons, p => by
      have ⟨hs, ht, hrest⟩ := hbnd
      let tail := subsumptiveToParametric rest (p ∘ Fin.succ)
      have htail_sol : disjElimStep g tail = ⊤ :=
        subsumptiveToParametric_sound (disjElimStep_isBooleanFunc hg) hrest hcons (p ∘ Fin.succ)
      have htail_bnd : SatisfiesBounds rest tail :=
        (eq_top_iff_satisfiesBounds (disjElimStep_isBooleanFunc hg) hrest hcons tail).mp htail_sol
      have ⟨hs_eq, ht_eq⟩ := double_ineq_collapse_of_sup_eq_top htail_sol (hs tail) (ht tail)
      have hst : s tail ≤ t tail := by
        rw [hs_eq, ht_eq]
        obtain ⟨z, hz⟩ := (exists_boole_oneVar_eq_top_iff _ _).mpr htail_sol
        have ⟨h1, h2⟩ := (boole_oneVar_eq_top_iff _ _ _).mp hz
        exact h1.trans h2
      rw [eq_top_iff_satisfiesBounds hg (bnd := .cons s t rest) hbnd hcons]
      have hsucc : subsumptiveToParametric (.cons s t rest) p ∘ Fin.succ = tail := by
        ext i
        rfl
      have hzero : subsumptiveToParametric (.cons s t rest) p 0 = s tail ⊔ (p 0 ⊓ t tail) := rfl
      rw [SatisfiesBounds, hsucc, hzero]
      exact ⟨le_sup_left, sup_le hst inf_le_right, htail_bnd⟩

/-- Reproductive completeness of subsumptive-to-parametric conversion: every particular solution `Z`
of `g(Z) = ⊤` is reproduced identically by taking `p = Z`. -/
theorem subsumptiveToParametric_reproductive {B : Type u} [BooleanAlgebra B] :
    ∀ {n : ℕ} {g : (Fin n → B) → B} (_hg : IsBooleanFunc g)
      {bnd : SubsumptiveBounds B n} (_hbnd : ValidDoubleIneqBounds g bnd)
      (_hcons : totalEliminant g = ⊤) (Z : Fin n → B),
      g Z = ⊤ → subsumptiveToParametric bnd Z = Z
  | 0, _, _, .nil, _, _, Z, _ => Subsingleton.elim _ Z
  | n + 1, g, hg, .cons s t rest, hbnd, hcons, Z, hZ => by
      have ⟨hs, ht, hrest⟩ := hbnd
      have hsat : SatisfiesBounds (.cons s t rest) Z :=
        (eq_top_iff_satisfiesBounds hg (bnd := .cons s t rest) hbnd hcons Z).mp hZ
      obtain ⟨hlo, hhi, htail_sat⟩ := hsat
      have htail_sol : disjElimStep g (Z ∘ Fin.succ) = ⊤ :=
        (eq_top_iff_satisfiesBounds (disjElimStep_isBooleanFunc hg) hrest hcons (Z ∘ Fin.succ)).mpr
          htail_sat
      have htail_eq : subsumptiveToParametric rest (Z ∘ Fin.succ) = Z ∘ Fin.succ :=
        subsumptiveToParametric_reproductive (disjElimStep_isBooleanFunc hg) hrest hcons
          (Z ∘ Fin.succ) htail_sol
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change s (subsumptiveToParametric rest (Z ∘ Fin.succ)) ⊔
          (Z 0 ⊓ t (subsumptiveToParametric rest (Z ∘ Fin.succ))) = Z 0
        rw [htail_eq, inf_eq_left.mpr hhi, sup_eq_right.mpr hlo]
      · change subsumptiveToParametric rest (Z ∘ Fin.succ) j = Z j.succ
        rw [htail_eq]
        rfl

end Papers.arxiv_2302_09118
