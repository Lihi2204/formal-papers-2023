module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.ArrowAlgebraDefs

import Mathlib.Data.Set.Lattice.Image

/-!
# Sierpiński Construction for Arrow Algebras (`arXiv:2308.14096v5`)

Formalizes the Sierpiński arrow structure `A^→` and separator `S^→` for any binary implicative
arrow algebra `A` in Benno van den Berg and Marcus Briet, *"Arrow algebras"*
(`arXiv:2308.14096v5`), verified under standard Lean axioms.

## Main declarations

- `SierpinskiPair`: the ordered carrier `A^→ = { (x₀, x₁) ∈ A × A | x₀ ≤ x₁ }`, equipped with a
  pointwise `CompleteLattice` instance and the distinguished element `botTopPair = (⊥, ⊤)`.
- `sierpinskiHimp`, `sierpinskiArrowStructure`: the implication
  `(x₀, x₁) → (y₀, y₁) = ((x₀ → y₀) ⊓ (x₁ → y₁), x₁ → y₁)` making `A^→` an arrow structure,
  which preserves `IsBinaryImplicative`.
- `sierpinskiSep`, `isSeparator_sierpinskiSep`, `ArrowAlgebra.sierpinski`: the separator
  `S^→ = { x ∈ A^→ | x₀ ∈ S }` when `A` is binary implicative.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`
(`arXiv:2308.14096v5`): `{binaryimplicative}` (lines 1173–1176), `{Sierpinskiconstruction}`
(lines 1179–1186), and Appendix A (`{Sierp}`, lines 1323–1406, which explicitly uses binary
implicativity `IsBinaryImplicative`). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

universe u

/-! ### Carrier `A^→` and complete lattice structure -/

/-- Elements of the Sierpiński arrow structure `A^→`: ordered pairs `(x₀, x₁)` with `x₀ ≤ x₁`. -/
@[ext] structure SierpinskiPair (A : ArrowStructure.{u}) : Type u where
  /-- First (lower) component `x₀`. -/
  fst : A.carrier
  /-- Second (upper) component `x₁`. -/
  snd : A.carrier
  /-- Ordering constraint `x₀ ≤ x₁`. -/
  le_snd : A.le fst snd

namespace SierpinskiPair

variable {A : ArrowStructure.{u}}

/-- Pointwise complete lattice structure on `SierpinskiPair A`. -/
instance instCompleteLattice (A : ArrowStructure.{u}) :
    CompleteLattice (SierpinskiPair A) where
  le x y := A.le x.fst y.fst ∧ A.le x.snd y.snd
  le_refl x := ⟨A.le_refl x.fst, A.le_refl x.snd⟩
  le_trans _ _ _ hxy hyz := ⟨A.le_trans hxy.1 hyz.1, A.le_trans hxy.2 hyz.2⟩
  le_antisymm x y hxy hyx := by
    ext
    · exact A.le_antisymm hxy.1 hyx.1
    · exact A.le_antisymm hxy.2 hyx.2
  top := ⟨A.top, A.top, A.le_refl _⟩
  le_top x := ⟨A.le_top x.fst, A.le_top x.snd⟩
  bot := ⟨A.bot, A.bot, A.le_refl _⟩
  bot_le x := ⟨A.bot_le x.fst, A.bot_le x.snd⟩
  inf x y := ⟨A.inf x.fst y.fst, A.inf x.snd y.snd,
    A.le_inf (A.le_trans (A.inf_le_left _ _) x.le_snd)
      (A.le_trans (A.inf_le_right _ _) y.le_snd)⟩
  inf_le_left _ _ := ⟨A.inf_le_left _ _, A.inf_le_left _ _⟩
  inf_le_right _ _ := ⟨A.inf_le_right _ _, A.inf_le_right _ _⟩
  le_inf _ _ _ hxy hxz := ⟨A.le_inf hxy.1 hxz.1, A.le_inf hxy.2 hxz.2⟩
  sup x y := ⟨A.sup x.fst y.fst, A.sup x.snd y.snd,
    A.sup_le (A.le_trans x.le_snd (A.le_sup_left _ _))
      (A.le_trans y.le_snd (A.le_sup_right _ _))⟩
  le_sup_left _ _ := ⟨A.le_sup_left _ _, A.le_sup_left _ _⟩
  le_sup_right _ _ := ⟨A.le_sup_right _ _, A.le_sup_right _ _⟩
  sup_le _ _ _ hxz hyz := ⟨A.sup_le hxz.1 hyz.1, A.sup_le hxz.2 hyz.2⟩
  sInf B := ⟨A.sInf (SierpinskiPair.fst '' B), A.sInf (SierpinskiPair.snd '' B), by
    refine A.le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact A.le_trans (A.sInf_le ⟨x, hx, rfl⟩) x.le_snd⟩
  isGLB_sInf B := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact ⟨A.sInf_le ⟨x, hx, rfl⟩, A.sInf_le ⟨x, hx, rfl⟩⟩
    · intro x hx
      refine ⟨A.le_sInf ?_, A.le_sInf ?_⟩
      · rintro _ ⟨y, hy, rfl⟩; exact (hx hy).1
      · rintro _ ⟨y, hy, rfl⟩; exact (hx hy).2
  sSup B := ⟨A.sSup (SierpinskiPair.fst '' B), A.sSup (SierpinskiPair.snd '' B), by
    refine A.sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact A.le_trans x.le_snd (A.le_sSup ⟨x, hx, rfl⟩)⟩
  isLUB_sSup B := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact ⟨A.le_sSup ⟨x, hx, rfl⟩, A.le_sSup ⟨x, hx, rfl⟩⟩
    · intro x hx
      refine ⟨A.sSup_le ?_, A.sSup_le ?_⟩
      · rintro _ ⟨y, hy, rfl⟩; exact (hx hy).1
      · rintro _ ⟨y, hy, rfl⟩; exact (hx hy).2

@[simp, grind =] theorem le_iff {x y : SierpinskiPair A} :
    x ≤ y ↔ A.le x.fst y.fst ∧ A.le x.snd y.snd := by rfl

@[simp, grind =] theorem top_fst : (⊤ : SierpinskiPair A).fst = A.top := by rfl

@[simp, grind =] theorem top_snd : (⊤ : SierpinskiPair A).snd = A.top := by rfl

@[simp, grind =] theorem bot_fst : (⊥ : SierpinskiPair A).fst = A.bot := by rfl

@[simp, grind =] theorem bot_snd : (⊥ : SierpinskiPair A).snd = A.bot := by rfl

@[simp, grind =] theorem inf_fst (x y : SierpinskiPair A) :
    (x ⊓ y).fst = A.inf x.fst y.fst := by rfl

@[simp, grind =] theorem inf_snd (x y : SierpinskiPair A) :
    (x ⊓ y).snd = A.inf x.snd y.snd := by rfl

@[simp, grind =] theorem sup_fst (x y : SierpinskiPair A) :
    (x ⊔ y).fst = A.sup x.fst y.fst := by rfl

@[simp, grind =] theorem sup_snd (x y : SierpinskiPair A) :
    (x ⊔ y).snd = A.sup x.snd y.snd := by rfl

@[simp] theorem sInf_fst (B : Set (SierpinskiPair A)) :
    (sInf B).fst = A.sInf (SierpinskiPair.fst '' B) := by rfl

@[simp] theorem sInf_snd (B : Set (SierpinskiPair A)) :
    (sInf B).snd = A.sInf (SierpinskiPair.snd '' B) := by rfl

@[simp] theorem sSup_fst (B : Set (SierpinskiPair A)) :
    (sSup B).fst = A.sSup (SierpinskiPair.fst '' B) := by rfl

@[simp] theorem sSup_snd (B : Set (SierpinskiPair A)) :
    (sSup B).snd = A.sSup (SierpinskiPair.snd '' B) := by rfl

end SierpinskiPair

/-- The pair `(⊥, ⊤)` in `A^→`. -/
def botTopPair (A : ArrowStructure.{u}) : SierpinskiPair A :=
  ⟨A.bot, A.top, A.bot_le _⟩

@[simp, grind =] theorem botTopPair_fst (A : ArrowStructure.{u}) :
    (botTopPair A).fst = A.bot := by rfl

@[simp, grind =] theorem botTopPair_snd (A : ArrowStructure.{u}) :
    (botTopPair A).snd = A.top := by rfl

/-! ### Implication and arrow structure `A^→` -/

/-- Implication on `SierpinskiPair A`: `(x₀, x₁) → (y₀, y₁) := ((x₀ → y₀) ⊓ (x₁ → y₁), x₁ → y₁)`. -/
def sierpinskiHimp (A : ArrowStructure.{u}) (x y : SierpinskiPair A) : SierpinskiPair A where
  fst := A.inf (A.himp x.fst y.fst) (A.himp x.snd y.snd)
  snd := A.himp x.snd y.snd
  le_snd := A.inf_le_right _ _

@[simp, grind =] theorem sierpinskiHimp_fst (A : ArrowStructure.{u}) (x y : SierpinskiPair A) :
    (sierpinskiHimp A x y).fst = A.inf (A.himp x.fst y.fst) (A.himp x.snd y.snd) := by rfl

@[simp, grind =] theorem sierpinskiHimp_snd (A : ArrowStructure.{u}) (x y : SierpinskiPair A) :
    (sierpinskiHimp A x y).snd = A.himp x.snd y.snd := by rfl

/-- The Sierpiński arrow structure `A^→` associated to an arrow structure `A`. -/
@[expose] def sierpinskiArrowStructure (A : ArrowStructure.{u}) : ArrowStructure.{u} where
  carrier := SierpinskiPair A
  completeLattice := SierpinskiPair.instCompleteLattice A
  himp := sierpinskiHimp A
  himp_anti_left' {_ _ _} h := by
    refine ⟨A.le_inf (A.le_trans (A.inf_le_left _ _) (A.himp_anti_left h.1))
      (A.le_trans (A.inf_le_right _ _) (A.himp_anti_left h.2)), A.himp_anti_left h.2⟩
  himp_mono_right' {_ _ _} h := by
    refine ⟨A.le_inf (A.le_trans (A.inf_le_left _ _) (A.himp_mono_right h.1))
      (A.le_trans (A.inf_le_right _ _) (A.himp_mono_right h.2)), A.himp_mono_right h.2⟩

section ArrowStructureAPI
variable {A : ArrowStructure.{u}}

@[simp, grind =] theorem sierpinskiArrowStructure_le_iff
    {x y : (sierpinskiArrowStructure A).carrier} :
    (sierpinskiArrowStructure A).le x y ↔ A.le x.fst y.fst ∧ A.le x.snd y.snd := by
  rw [ArrowStructure.le_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_himp_fst
    (x y : (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).himp x y).fst =
      A.inf (A.himp x.fst y.fst) (A.himp x.snd y.snd) := by rfl

@[simp, grind =] theorem sierpinskiArrowStructure_himp_snd
    (x y : (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).himp x y).snd = A.himp x.snd y.snd := by rfl

@[simp, grind =] theorem sierpinskiArrowStructure_top_fst :
    (sierpinskiArrowStructure A).top.fst = A.top := by
  rw [ArrowStructure.top_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_top_snd :
    (sierpinskiArrowStructure A).top.snd = A.top := by
  rw [ArrowStructure.top_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_bot_fst :
    (sierpinskiArrowStructure A).bot.fst = A.bot := by
  rw [ArrowStructure.bot_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_bot_snd :
    (sierpinskiArrowStructure A).bot.snd = A.bot := by
  rw [ArrowStructure.bot_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_inf_fst
    (x y : (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).inf x y).fst = A.inf x.fst y.fst := by
  rw [ArrowStructure.inf_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_inf_snd
    (x y : (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).inf x y).snd = A.inf x.snd y.snd := by
  rw [ArrowStructure.inf_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_sup_fst
    (x y : (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).sup x y).fst = A.sup x.fst y.fst := by
  rw [ArrowStructure.sup_def (sierpinskiArrowStructure A)]; rfl

@[simp, grind =] theorem sierpinskiArrowStructure_sup_snd
    (x y : (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).sup x y).snd = A.sup x.snd y.snd := by
  rw [ArrowStructure.sup_def (sierpinskiArrowStructure A)]; rfl

@[simp] theorem sierpinskiArrowStructure_sInf_fst
    (B : Set (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).sInf B).fst = A.sInf (SierpinskiPair.fst '' B) := by
  rw [ArrowStructure.sInf_def (sierpinskiArrowStructure A)]; rfl

@[simp] theorem sierpinskiArrowStructure_sInf_snd
    (B : Set (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).sInf B).snd = A.sInf (SierpinskiPair.snd '' B) := by
  rw [ArrowStructure.sInf_def (sierpinskiArrowStructure A)]; rfl

@[simp] theorem sierpinskiArrowStructure_sSup_fst
    (B : Set (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).sSup B).fst = A.sSup (SierpinskiPair.fst '' B) := by
  rw [ArrowStructure.sSup_def (sierpinskiArrowStructure A)]; rfl

@[simp] theorem sierpinskiArrowStructure_sSup_snd
    (B : Set (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).sSup B).snd = A.sSup (SierpinskiPair.snd '' B) := by
  rw [ArrowStructure.sSup_def (sierpinskiArrowStructure A)]; rfl

@[simp] theorem sierpinskiArrowStructure_iInf_fst {ι : Sort*}
    (f : ι → (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).iInf f).fst = A.iInf (fun i ↦ (f i).fst) := by
  rw [ArrowStructure.iInf_eq_sInf, sierpinskiArrowStructure_sInf_fst, A.iInf_eq_sInf]
  congr 1; ext a
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩

@[simp] theorem sierpinskiArrowStructure_iInf_snd {ι : Sort*}
    (f : ι → (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).iInf f).snd = A.iInf (fun i ↦ (f i).snd) := by
  rw [ArrowStructure.iInf_eq_sInf, sierpinskiArrowStructure_sInf_snd, A.iInf_eq_sInf]
  congr 1; ext a
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩

@[simp] theorem sierpinskiArrowStructure_iSup_fst {ι : Sort*}
    (f : ι → (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).iSup f).fst = A.iSup (fun i ↦ (f i).fst) := by
  rw [ArrowStructure.iSup_eq_sSup, sierpinskiArrowStructure_sSup_fst, A.iSup_eq_sSup]
  congr 1; ext a
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩

@[simp] theorem sierpinskiArrowStructure_iSup_snd {ι : Sort*}
    (f : ι → (sierpinskiArrowStructure A).carrier) :
    ((sierpinskiArrowStructure A).iSup f).snd = A.iSup (fun i ↦ (f i).snd) := by
  rw [ArrowStructure.iSup_eq_sSup, sierpinskiArrowStructure_sSup_snd, A.iSup_eq_sSup]
  congr 1; ext a
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨f i, ⟨i, rfl⟩, rfl⟩

end ArrowStructureAPI

/-- If `A` is binary implicative, then so is `sierpinskiArrowStructure A`. -/
theorem sierpinskiArrowStructure_isBinaryImplicative (A : ArrowStructure.{u})
    (hbin : A.IsBinaryImplicative) :
    (sierpinskiArrowStructure A).IsBinaryImplicative := by
  rw [ArrowStructure.isBinaryImplicative_iff] at hbin ⊢
  intro x y z
  apply SierpinskiPair.ext
  · simp only [sierpinskiArrowStructure_himp_fst, sierpinskiArrowStructure_inf_fst,
      sierpinskiArrowStructure_inf_snd]
    rw [hbin, hbin]
    simp only [A.inf_def]
    let _ := A.completeLattice
    exact inf_inf_inf_comm _ _ _ _
  · simp only [sierpinskiArrowStructure_himp_snd, sierpinskiArrowStructure_inf_snd]
    exact hbin _ _ _

/-! ### Separator `S^→` and Sierpiński arrow algebra -/

/-- The separator `S^→ := { x ∈ A^→ | x₀ ∈ S }` on the Sierpiński arrow structure. -/
def sierpinskiSep (A : ArrowAlgebra.{u}) : Set (SierpinskiPair A.toArrowStructure) :=
  { x | x.fst ∈ A.sep }

@[simp, grind =] theorem mem_sierpinskiSep_iff {A : ArrowAlgebra.{u}}
    {x : SierpinskiPair A.toArrowStructure} :
    x ∈ sierpinskiSep A ↔ x.fst ∈ A.sep := by rfl

/-- Upward closure of `sierpinskiSep A`. -/
theorem sierpinskiSep_upward (A : ArrowAlgebra.{u})
    {x y : SierpinskiPair A.toArrowStructure}
    (hx : x ∈ sierpinskiSep A)
    (hle : (sierpinskiArrowStructure A.toArrowStructure).le x y) :
    y ∈ sierpinskiSep A := by
  let x' : (sierpinskiArrowStructure A.toArrowStructure).carrier := x
  let y' : (sierpinskiArrowStructure A.toArrowStructure).carrier := y
  have hle' : (sierpinskiArrowStructure A.toArrowStructure).le x' y' := hle
  rw [sierpinskiArrowStructure_le_iff] at hle'
  rw [mem_sierpinskiSep_iff] at hx ⊢
  exact A.mem_sep_of_le hx hle'.1

/-- Modus ponens closure of `sierpinskiSep A`. -/
theorem sierpinskiSep_mp (A : ArrowAlgebra.{u})
    {x y : SierpinskiPair A.toArrowStructure}
    (hxy : (sierpinskiArrowStructure A.toArrowStructure).himp x y ∈ sierpinskiSep A)
    (hx : x ∈ sierpinskiSep A) :
    y ∈ sierpinskiSep A := by
  let x' : (sierpinskiArrowStructure A.toArrowStructure).carrier := x
  let y' : (sierpinskiArrowStructure A.toArrowStructure).carrier := y
  have hxy' : ((sierpinskiArrowStructure A.toArrowStructure).himp x' y').fst ∈ A.sep := hxy
  rw [sierpinskiArrowStructure_himp_fst] at hxy'
  rw [mem_sierpinskiSep_iff] at hx ⊢
  exact A.mp_mem (A.mem_sep_of_le hxy' (A.toArrowStructure.inf_le_left _ _)) hx

/-- The combinator `k` of `A^→` lies in `S^→`. -/
theorem kComb_mem_sierpinskiSep (A : ArrowAlgebra.{u}) :
    (sierpinskiArrowStructure A.toArrowStructure).kComb ∈ sierpinskiSep A := by
  change (sierpinskiArrowStructure A.toArrowStructure).kComb.fst ∈ A.sep
  refine A.mem_sep_of_le A.kComb_mem ?_
  rw [ArrowStructure.kComb_def (sierpinskiArrowStructure A.toArrowStructure)]
  simp only [sierpinskiArrowStructure_iInf_fst, sierpinskiArrowStructure_himp_fst,
    sierpinskiArrowStructure_himp_snd]
  refine A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.le_inf ?_ (A.kComb_le a.snd b.snd)
  refine A.le_trans (A.kComb_le a.fst b.snd) (A.himp_mono_right (A.le_inf ?_ ?_))
  · exact A.himp_anti_left b.le_snd
  · exact A.himp_mono_right a.le_snd

/-- The combinator `s` of `A^→` lies in `S^→` when `A` is binary implicative. -/
theorem sComb_mem_sierpinskiSep (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    (sierpinskiArrowStructure A.toArrowStructure).sComb ∈ sierpinskiSep A := by
  rw [ArrowStructure.isBinaryImplicative_iff] at hbin
  change (sierpinskiArrowStructure A.toArrowStructure).sComb.fst ∈ A.sep
  refine A.mem_sep_of_le A.sComb_mem ?_
  rw [ArrowStructure.sComb_def (sierpinskiArrowStructure A.toArrowStructure)]
  simp only [sierpinskiArrowStructure_iInf_fst, sierpinskiArrowStructure_himp_fst,
    sierpinskiArrowStructure_himp_snd]
  refine A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.le_iInf fun c ↦ ?_
  refine A.le_inf ?_ (A.sComb_le a.snd b.snd c.snd)
  -- Split all four meets in `(s₀)` via binary implicativity `hbin`.
  simp only [hbin]
  refine A.le_inf (A.le_inf ?_ ?_) ?_
  · -- `(a₀, b₀, c₀)` branch.
    refine A.le_trans (A.sComb_le a.fst b.fst c.fst) ?_
    exact A.himp_mono (A.le_trans (A.inf_le_left _ _) (A.inf_le_left _ _))
      (A.himp_anti_left (A.inf_le_left _ _))
  · -- `(a₁, b₁, c₁)` branch of the left part.
    refine A.le_trans (A.sComb_le a.snd b.snd c.snd) ?_
    exact A.himp_mono (A.inf_le_right _ _) (A.himp_anti_left (A.inf_le_right _ _))
  · -- Right part of the outer split: `(a₁, b₁, c₁)` branch.
    refine A.le_trans (A.sComb_le a.snd b.snd c.snd) ?_
    exact A.himp_anti_left (A.inf_le_right _ _)

/-- The combinator `a` of `A^→` lies in `S^→` when `A` is binary implicative. -/
theorem aComb_mem_sierpinskiSep (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    (sierpinskiArrowStructure A.toArrowStructure).aComb ∈ sierpinskiSep A := by
  rw [ArrowStructure.isBinaryImplicative_iff] at hbin
  change (sierpinskiArrowStructure A.toArrowStructure).aComb.fst ∈ A.sep
  refine A.mem_sep_of_le A.aComb_mem ?_
  let S := sierpinskiArrowStructure A.toArrowStructure
  rw [ArrowStructure.aComb_def S]
  simp only [S, sierpinskiArrowStructure_iInf_fst, sierpinskiArrowStructure_himp_fst,
    sierpinskiArrowStructure_himp_snd]
  refine A.le_iInf fun x ↦ A.le_iInf fun Bpair ↦ ?_
  rcases Bpair with ⟨B, hB⟩
  dsimp only
  let B₀ : Set A.carrier := SierpinskiPair.fst '' B
  let B₁ : Set A.carrier := SierpinskiPair.snd '' B
  have hB₁ : ∀ c ∈ B₁, ∃ u v : A.carrier, A.himp u v = c := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨y, z, hyz⟩ := hB b hb
    exact ⟨y.snd, z.snd, congrArg SierpinskiPair.snd hyz⟩
  have hS₁ : ((sierpinskiArrowStructure A.toArrowStructure).sInf
      ((sierpinskiArrowStructure A.toArrowStructure).himp x '' B)).snd =
      A.sInf (A.himp x.snd '' B₁) := by
    rw [sierpinskiArrowStructure_sInf_snd]
    congr 1; ext c; constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b.snd, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨(sierpinskiArrowStructure A.toArrowStructure).himp x b, ⟨b, hb, rfl⟩, rfl⟩
  have hS_snd : A.le A.aComb
      (A.himp ((sierpinskiArrowStructure A.toArrowStructure).sInf
          ((sierpinskiArrowStructure A.toArrowStructure).himp x '' B)).snd
        (A.himp x.snd ((sierpinskiArrowStructure A.toArrowStructure).sInf B).snd)) := by
    rw [hS₁, sierpinskiArrowStructure_sInf_snd]
    exact A.aComb_le x.snd B₁ hB₁
  refine A.le_inf ?_ hS_snd
  -- Split `(x₀ → ⨅ B₀) ⊓ (x₁ → ⨅ B₁)` in the consequent using binary implicativity `hbin`.
  have hB₀_sInf : ((sierpinskiArrowStructure A.toArrowStructure).sInf B).fst = A.sInf B₀ :=
    sierpinskiArrowStructure_sInf_fst B
  rw [hB₀_sInf, sierpinskiArrowStructure_sInf_snd, hbin]
  refine A.le_inf ?_ ?_
  · -- First conjunct: `x₀ → ⨅ B₀` using `B` as index set, `iInf_inf`, and `hbin`.
    let ι := { b : (sierpinskiArrowStructure A.toArrowStructure).carrier // b ∈ B }
    let y : ι → (sierpinskiArrowStructure A.toArrowStructure).carrier :=
      fun b ↦ (hB b.1 b.2).choose
    let z : ι → (sierpinskiArrowStructure A.toArrowStructure).carrier :=
      fun b ↦ (hB b.1 b.2).choose_spec.choose
    have hyz : ∀ b : ι, (sierpinskiArrowStructure A.toArrowStructure).himp (y b) (z b) = b.1 :=
      fun b ↦ (hB b.1 b.2).choose_spec.choose_spec
    have hB₀_eq : A.sInf B₀ =
        A.inf (A.iInf fun b : ι ↦ A.himp (y b).fst (z b).fst)
          (A.iInf fun b : ι ↦ A.himp (y b).snd (z b).snd) := by
      have h1 : A.sInf B₀ = A.iInf (fun b : ι ↦ b.1.fst) :=
        A.toArrowStructure.sInf_image_eq_iInf B SierpinskiPair.fst
      have h2 : (fun b : ι ↦ b.1.fst) =
          fun b : ι ↦ A.inf (A.himp (y b).fst (z b).fst) (A.himp (y b).snd (z b).snd) := by
        ext b
        exact congrArg SierpinskiPair.fst (hyz b).symm
      rw [h1, h2]
      exact A.toArrowStructure.iInf_inf _ _
    rw [hB₀_eq, hbin, hbin]
    have hlhs_le : ∀ b : ι,
        A.le ((sierpinskiArrowStructure A.toArrowStructure).sInf
          ((sierpinskiArrowStructure A.toArrowStructure).himp x '' B)).fst
          (A.inf (A.himp x.fst (A.himp (y b).fst (z b).fst))
            (A.himp x.fst (A.himp (y b).snd (z b).snd))) := by
      intro b
      have hb1 : A.le ((sierpinskiArrowStructure A.toArrowStructure).sInf
          ((sierpinskiArrowStructure A.toArrowStructure).himp x '' B)).fst
          ((sierpinskiArrowStructure A.toArrowStructure).himp x b.1).fst := by
        rw [sierpinskiArrowStructure_sInf_fst]
        exact A.sInf_le ⟨(sierpinskiArrowStructure A.toArrowStructure).himp x b.1,
          ⟨b.1, b.2, rfl⟩, rfl⟩
      have hb2 : A.le ((sierpinskiArrowStructure A.toArrowStructure).himp x b.1).fst
          (A.himp x.fst b.1.fst) := by
        rw [sierpinskiArrowStructure_himp_fst]
        exact A.toArrowStructure.inf_le_left _ _
      have hb3 : A.himp x.fst b.1.fst =
          A.inf (A.himp x.fst (A.himp (y b).fst (z b).fst))
            (A.himp x.fst (A.himp (y b).snd (z b).snd)) := by
        rw [← (congrArg SierpinskiPair.fst (hyz b)), sierpinskiArrowStructure_himp_fst, hbin]
      rw [← hb3]
      exact A.le_trans hb1 hb2
    refine A.le_inf ?_ ?_
    · refine A.le_trans (A.aComb_le_iInf x.fst (fun b : ι ↦ (y b).fst) (fun b : ι ↦ (z b).fst))
        (A.himp_anti_left (A.le_iInf fun b ↦ ?_))
      exact A.le_trans (hlhs_le b) (A.toArrowStructure.inf_le_left _ _)
    · refine A.le_trans (A.aComb_le_iInf x.fst (fun b : ι ↦ (y b).snd) (fun b : ι ↦ (z b).snd))
        (A.himp_anti_left (A.le_iInf fun b ↦ ?_))
      exact A.le_trans (hlhs_le b) (A.toArrowStructure.inf_le_right _ _)
  · -- Second conjunct: `x₁ → ⨅ B₁`.
    refine A.le_trans (A.aComb_le x.snd B₁ hB₁) (A.himp_anti_left (A.le_sInf ?_))
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    let b' : (sierpinskiArrowStructure A.toArrowStructure).carrier := b
    have hle1 : A.le ((sierpinskiArrowStructure A.toArrowStructure).sInf
        ((sierpinskiArrowStructure A.toArrowStructure).himp x '' B)).fst
        ((sierpinskiArrowStructure A.toArrowStructure).himp x b').fst := by
      rw [sierpinskiArrowStructure_sInf_fst]
      exact A.sInf_le ⟨(sierpinskiArrowStructure A.toArrowStructure).himp x b', ⟨b', hb, rfl⟩, rfl⟩
    have hle2 : A.le ((sierpinskiArrowStructure A.toArrowStructure).himp x b').fst
        (A.himp x.snd b'.snd) := by
      rw [sierpinskiArrowStructure_himp_fst]
      exact A.toArrowStructure.inf_le_right _ _
    exact A.le_trans hle1 hle2

/-- When `A` is binary implicative, `S^→` is a separator on `A^→`. -/
theorem isSeparator_sierpinskiSep (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    (sierpinskiArrowStructure A.toArrowStructure).IsSeparator (sierpinskiSep A) := by
  let sep' : Set (sierpinskiArrowStructure A.toArrowStructure).carrier := sierpinskiSep A
  have hsep : (sierpinskiArrowStructure A.toArrowStructure).IsSeparator sep' := by
    rw [ArrowStructure.isSeparator_iff]
    refine ⟨fun _ _ hx hle ↦ sierpinskiSep_upward A hx hle,
      fun _ _ hxy hx ↦ sierpinskiSep_mp A hxy hx,
      kComb_mem_sierpinskiSep A,
      sComb_mem_sierpinskiSep A hbin,
      aComb_mem_sierpinskiSep A hbin⟩
  exact hsep

/-- The Sierpiński arrow algebra `(A^→, S^→)` for a binary implicative arrow algebra `A`. -/
@[expose] def ArrowAlgebra.sierpinski (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) : ArrowAlgebra.{u} where
  toArrowStructure := sierpinskiArrowStructure A.toArrowStructure
  sep := sierpinskiSep A
  isSeparator' := isSeparator_sierpinskiSep A hbin

section SierpinskiAPI

variable (A : ArrowAlgebra.{u}) (hbin : A.toArrowStructure.IsBinaryImplicative)

@[simp, grind =] theorem ArrowAlgebra.sierpinski_carrier :
    (A.sierpinski hbin).carrier = SierpinskiPair A.toArrowStructure := by rfl

theorem ArrowAlgebra.sierpinski_sep :
    (A.sierpinski hbin).sep = sierpinskiSep A := by rfl

theorem ArrowAlgebra.sierpinski_toArrowStructure :
    (A.sierpinski hbin).toArrowStructure = sierpinskiArrowStructure A.toArrowStructure := by rfl

@[simp, grind =] theorem ArrowAlgebra.mem_sierpinski_sep_iff
    {x : (A.sierpinski hbin).carrier} :
    x ∈ (A.sierpinski hbin).sep ↔ x.fst ∈ A.sep := by rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_le_iff
    {x y : (A.sierpinski hbin).carrier} :
    (A.sierpinski hbin).le x y ↔ A.le x.fst y.fst ∧ A.le x.snd y.snd := by
  rw [ArrowStructure.le_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_himp_fst
    (x y : (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).himp x y).fst =
      A.inf (A.himp x.fst y.fst) (A.himp x.snd y.snd) := by rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_himp_snd
    (x y : (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).himp x y).snd = A.himp x.snd y.snd := by rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_top_fst :
    (A.sierpinski hbin).top.fst = A.top := by
  rw [ArrowStructure.top_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_top_snd :
    (A.sierpinski hbin).top.snd = A.top := by
  rw [ArrowStructure.top_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_bot_fst :
    (A.sierpinski hbin).bot.fst = A.bot := by
  rw [ArrowStructure.bot_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_bot_snd :
    (A.sierpinski hbin).bot.snd = A.bot := by
  rw [ArrowStructure.bot_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_inf_fst
    (x y : (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).inf x y).fst = A.inf x.fst y.fst := by
  rw [ArrowStructure.inf_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_inf_snd
    (x y : (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).inf x y).snd = A.inf x.snd y.snd := by
  rw [ArrowStructure.inf_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_sup_fst
    (x y : (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).sup x y).fst = A.sup x.fst y.fst := by
  rw [ArrowStructure.sup_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp, grind =] theorem ArrowAlgebra.sierpinski_sup_snd
    (x y : (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).sup x y).snd = A.sup x.snd y.snd := by
  rw [ArrowStructure.sup_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp] theorem ArrowAlgebra.sierpinski_sInf_fst
    (B : Set (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).sInf B).fst = A.sInf (SierpinskiPair.fst '' B) := by
  rw [ArrowStructure.sInf_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp] theorem ArrowAlgebra.sierpinski_sInf_snd
    (B : Set (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).sInf B).snd = A.sInf (SierpinskiPair.snd '' B) := by
  rw [ArrowStructure.sInf_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp] theorem ArrowAlgebra.sierpinski_sSup_fst
    (B : Set (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).sSup B).fst = A.sSup (SierpinskiPair.fst '' B) := by
  rw [ArrowStructure.sSup_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp] theorem ArrowAlgebra.sierpinski_sSup_snd
    (B : Set (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).sSup B).snd = A.sSup (SierpinskiPair.snd '' B) := by
  rw [ArrowStructure.sSup_def (A.sierpinski hbin).toArrowStructure]; rfl

@[simp] theorem ArrowAlgebra.sierpinski_iInf_fst {ι : Sort*}
    (f : ι → (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).iInf f).fst = A.iInf (fun i ↦ (f i).fst) := by
  let f' : ι → (sierpinskiArrowStructure A.toArrowStructure).carrier := f
  exact sierpinskiArrowStructure_iInf_fst f'

@[simp] theorem ArrowAlgebra.sierpinski_iInf_snd {ι : Sort*}
    (f : ι → (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).iInf f).snd = A.iInf (fun i ↦ (f i).snd) := by
  let f' : ι → (sierpinskiArrowStructure A.toArrowStructure).carrier := f
  exact sierpinskiArrowStructure_iInf_snd f'

@[simp] theorem ArrowAlgebra.sierpinski_iSup_fst {ι : Sort*}
    (f : ι → (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).iSup f).fst = A.iSup (fun i ↦ (f i).fst) := by
  let f' : ι → (sierpinskiArrowStructure A.toArrowStructure).carrier := f
  exact sierpinskiArrowStructure_iSup_fst f'

@[simp] theorem ArrowAlgebra.sierpinski_iSup_snd {ι : Sort*}
    (f : ι → (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).iSup f).snd = A.iSup (fun i ↦ (f i).snd) := by
  let f' : ι → (sierpinskiArrowStructure A.toArrowStructure).carrier := f
  exact sierpinskiArrowStructure_iSup_snd f'

theorem ArrowAlgebra.sierpinski_isBinaryImplicative :
    (A.sierpinski hbin).toArrowStructure.IsBinaryImplicative :=
  sierpinskiArrowStructure_isBinaryImplicative A.toArrowStructure hbin

/-- Any `ImplicativeStructure` (and hence any locale) is binary implicative. -/
theorem ImplicativeStructure.isBinaryImplicative (I : ImplicativeStructure.{u}) :
    I.toArrowStructure.IsBinaryImplicative := by
  rw [ArrowStructure.isBinaryImplicative_iff]
  intro a b b'
  rw [← I.toArrowStructure.sInf_pair, ← I.toArrowStructure.sInf_pair, I.himp_sInf,
    Set.image_pair]

/-- Non-vacuity witness: `Prop` induces a nontrivial binary implicative arrow algebra and thus a
nontrivial Sierpiński arrow algebra. -/
theorem exists_nontrivial_sierpinski :
    ∃ (A : ArrowAlgebra.{0}) (hbin : A.toArrowStructure.IsBinaryImplicative),
      Nontrivial (A.sierpinski hbin).carrier := by
  let I := ImplicativeAlgebra.ofFrameTop Prop
  let A := I.toArrowAlgebra
  have hbin : A.toArrowStructure.IsBinaryImplicative :=
    ImplicativeStructure.isBinaryImplicative I.toImplicativeStructure
  refine ⟨A, hbin, ⟨⟨⟨A.bot, A.bot, A.le_refl _⟩, ⟨A.top, A.top, A.le_refl _⟩, ?_⟩⟩⟩
  intro h
  have hfst : A.bot = A.top := congrArg SierpinskiPair.fst h
  rw [ArrowStructure.bot_def, ArrowStructure.top_def] at hfst
  have hbot : (⊥ : Prop) = (⊤ : Prop) := hfst
  have hfalse : (⊥ : Prop) := by rw [hbot]; exact trivial
  exact hfalse

end SierpinskiAPI

end Papers.arxiv_2308_14096
