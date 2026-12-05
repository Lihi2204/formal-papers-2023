module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nowak, Vlad Rusu, "While Loops in
   Coq", arXiv:2309.13802, https://arxiv.org/abs/2309.13802, DOI:
   https://doi.org/10.4204/EPTCS.389.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13802.Monads
public import Papers.arxiv_2309_13802.OrderTheory

import Mathlib.Order.ScottContinuity.Complete

/-!
# Partial Recursive Functions and While Loops

This module formalizes Subsections 3.3 (*Application to Partial Recursive Functions*,
`main.tex`, lines 536–597) and 3.4 (*Instantiation to While Loops*, `main.tex`, lines 599–698)
of David Nowak and Vlad Rusu, *While Loops in Coq* (`arXiv:2309.13802`).

Given a functional `F : (A → Option B) → A → Option B` that is monotone with respect to the
pointwise flat order (`MonotoneFunctional F`) and preserves Scott-continuity of `ℕ∞`-indexed
families (`PreservesContinuity F`), we construct the fuel-indexed approximations `fuelApprox F`,
lift them to `infApprox F : ℕ∞ → A → Option B` via `liftFun`, define
`partialFix F := infApprox F ⊤`, and prove that `partialFix F` is the least fixpoint of `F`
and agrees with finite-fuel termination (`partialFix_eq_some_iff_fuelApprox`).

We then instantiate this general method to the uncurried and curried `while`-loop functionals
(`whileFunctionalUncurried`, `whileFunctional`), obtaining `whileLoop` as the least fixpoint
of `whileFunctional` together with `while_unfold` (`main.tex:681–684`) and
`while_iff_while_fuel` (`main.tex:691–694`).

## Main definitions

- `Papers.arxiv_2309_13802.MonotoneFunctional`: pointwise flat-order monotonicity of a
  higher-order functional `F : (A → Option B) → A → Option B`.
- `Papers.arxiv_2309_13802.PreservesContinuity`: continuity preservation of `F` on
  `ℕ∞`-indexed families.
- `Papers.arxiv_2309_13802.fuelApprox`: finite-fuel approximations `f° : ℕ → A → Option B`.
- `Papers.arxiv_2309_13802.infApprox`: continuous lift `f_inf : ℕ∞ → A → Option B`.
- `Papers.arxiv_2309_13802.partialFix`: partial recursive function `infApprox F ⊤`.
- `Papers.arxiv_2309_13802.whileFunctionalUncurried`, `whileUncurried`, `whileFunctional`,
  `whileLoop`, `whileFuel`: `while`-loop construction and fuel-bounded approximation.

## Main results

- `Papers.arxiv_2309_13802.enat_succ_scottContinuous`: Scott-continuity of `(· + 1)` on `ℕ∞`.
- `Papers.arxiv_2309_13802.partialFix_fixpoint`: fixpoint equation
  `partialFix F = F (partialFix F)`.
- `Papers.arxiv_2309_13802.isLeast_fixpoint_of_isLUB_iter`: general CPO least-fixpoint lemma.
- `Papers.arxiv_2309_13802.partialFix_least_fixpoint`: `partialFix F` is the least fixpoint
  of `F`.
- `Papers.arxiv_2309_13802.whileLoop_least_fixpoint`: `whileLoop` is the least fixpoint of
  `whileFunctional`.
- `Papers.arxiv_2309_13802.while_unfold`: unfolding equation for `whileLoop`.
- `Papers.arxiv_2309_13802.while_iff_while_fuel`: termination equivalence between `whileLoop`
  and `whileFuel`.
-/

public section

namespace Papers.arxiv_2309_13802

universe u v

section PartialRecursiveFunctions

variable {A : Type u} {B : Type v}

/-- Monotonicity assumption on a functional `F : (A → Option B) → A → Option B` with respect
to the pointwise flat order (`main.tex:545–546`). -/
def MonotoneFunctional (F : (A → Option B) → A → Option B) : Prop :=
  ∀ f f' : A → Option B,
    (∀ a : A, Flat.ofOption (f a) ≤ Flat.ofOption (f' a)) →
    ∀ a : A, Flat.ofOption (F f a) ≤ Flat.ofOption (F f' a)

/-- Characterization of `MonotoneFunctional`. -/
theorem monotoneFunctional_iff {F : (A → Option B) → A → Option B} :
    MonotoneFunctional F ↔
      ∀ f f' : A → Option B,
        (∀ a : A, Flat.ofOption (f a) ≤ Flat.ofOption (f' a)) →
        ∀ a : A, Flat.ofOption (F f a) ≤ Flat.ofOption (F f' a) := by
  rw [MonotoneFunctional]

/-- Continuity-preservation assumption on a functional `F : (A → Option B) → A → Option B`
(`main.tex:548–551`): if `n ↦ g n a` is Scott-continuous for every `a : A`, then
`n ↦ F (g n) a'` is Scott-continuous for every `a' : A`. -/
def PreservesContinuity (F : (A → Option B) → A → Option B) : Prop :=
  ∀ g : ℕ∞ → A → Option B,
    (∀ a : A, ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (g n a))) →
    ∀ a' : A, ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (F (g n) a'))

/-- Characterization of `PreservesContinuity`. -/
theorem preservesContinuity_iff {F : (A → Option B) → A → Option B} :
    PreservesContinuity F ↔
      ∀ g : ℕ∞ → A → Option B,
        (∀ a : A, ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (g n a))) →
        ∀ a' : A, ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (F (g n) a')) := by
  rw [PreservesContinuity]

/-- Step 1 (`main.tex:296–302`, `557–558`): finite-fuel approximations `f° : ℕ → A → Option B`
defined by `fuelApprox F 0 a = none` and `fuelApprox F (m + 1) a = F (fuelApprox F m) a`. -/
def fuelApprox (F : (A → Option B) → A → Option B) : ℕ → A → Option B
  | 0, _ => none
  | m + 1, a => F (fuelApprox F m) a

/-- Zero-fuel approximation is everywhere `none`. -/
@[simp]
theorem fuelApprox_zero (F : (A → Option B) → A → Option B) (a : A) :
    fuelApprox F 0 a = none := by
  rw [fuelApprox]

/-- Successor-fuel approximation applies `F` once to the previous approximation. -/
@[simp]
theorem fuelApprox_succ (F : (A → Option B) → A → Option B) (m : ℕ) (a : A) :
    fuelApprox F (m + 1) a = F (fuelApprox F m) a := by
  rw [fuelApprox]

/-- `fuelApprox F n` coincides with the `n`-fold iterate `F^[n] (fun _ ↦ none)`
(`main.tex:589–590`). -/
theorem fuelApprox_eq_iterate (F : (A → Option B) → A → Option B) (n : ℕ) :
    fuelApprox F n = F^[n] (fun _ ↦ none) := by
  induction n with
  | zero =>
    funext a
    simp
  | succ m ih =>
    funext a
    rw [fuelApprox_succ, ih, Function.iterate_succ_apply']

private lemma fuelApprox_step_le {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (m : ℕ) (a : A) :
    Flat.ofOption (fuelApprox F m a) ≤ Flat.ofOption (fuelApprox F (m + 1) a) := by
  induction m generalizing a with
  | zero =>
    rw [fuelApprox_zero, Flat.ofOption_none]
    exact bot_le
  | succ m ih =>
    rw [fuelApprox_succ, fuelApprox_succ]
    exact hMono (fuelApprox F m) (fuelApprox F (m + 1)) ih a

/-- Step 2 (`main.tex:560–562`): when `F` is monotone, for every `a : A` the fuel sequence
`n ↦ Flat.ofOption (fuelApprox F n a)` is monotone from `(ℕ, ≤)` to `Flat B`. -/
theorem fuelApprox_monotone {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (a : A) :
    Monotone (fun n : ℕ ↦ Flat.ofOption (fuelApprox F n a)) :=
  monotone_nat_of_le_succ (fun m ↦ fuelApprox_step_le hMono m a)

/-- Step 3 (`main.tex:314`, `565–568`): the continuous lift `f_inf : ℕ∞ → A → Option B` of
`fuelApprox F` from finite fuel `ℕ` to extended fuel `ℕ∞`. -/
noncomputable def infApprox (F : (A → Option B) → A → Option B) (n : ℕ∞) (a : A) : Option B :=
  (liftFun enatEmbedding (flatEmbedding B) (fun m ↦ Flat.ofOption (fuelApprox F m a)) n).toOption

/-- `Flat.ofOption (infApprox F n a)` equals the CPO lift `liftFun ... n`. -/
theorem flat_infApprox_eq_liftFun (F : (A → Option B) → A → Option B) (n : ℕ∞) (a : A) :
    Flat.ofOption (infApprox F n a) =
      liftFun enatEmbedding (flatEmbedding B) (fun m ↦ Flat.ofOption (fuelApprox F m a)) n := by
  rw [infApprox]
  exact Flat.ofOption.apply_symm_apply _

/-- Step 3 (`main.tex:565–566`): for each `a : A`, `n ↦ Flat.ofOption (infApprox F n a)` is
Scott-continuous. -/
theorem infApprox_scottContinuous {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (a : A) :
    ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (infApprox F n a)) := by
  have hfun : (fun n : ℕ∞ ↦ Flat.ofOption (infApprox F n a)) =
      liftFun enatEmbedding (flatEmbedding B) (fun m ↦ Flat.ofOption (fuelApprox F m a)) :=
    funext fun n ↦ flat_infApprox_eq_liftFun F n a
  rw [hfun]
  exact liftFun_scottContinuous enatEmbedding (flatEmbedding B) (fuelApprox_monotone hMono a)

/-- Step 3 (`main.tex:566`): on finite natural numbers, `infApprox F m a = fuelApprox F m a`. -/
theorem infApprox_natCast {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (m : ℕ) (a : A) :
    infApprox F (m : ℕ∞) a = fuelApprox F m a := by
  apply Flat.ofOption.injective
  rw [flat_infApprox_eq_liftFun]
  simpa only [enatEmbedding_apply, flatEmbedding_apply] using
    liftFun_apply_embed enatEmbedding (flatEmbedding B) (fuelApprox_monotone hMono a) m

/-- Step 4 auxiliary (`main.tex:574`): the successor map `(· + 1)` on `ℕ∞` is Scott-continuous. -/
theorem enat_succ_scottContinuous : ScottContinuous (fun n : ℕ∞ ↦ n + 1) := by
  rw [scottContinuous_iff_map_sSup]
  intro d hne _
  rw [ENat.sSup_add hne, sSup_image]

/-- Step 4 (`main.tex:570–575`): any Scott-continuous function `f' : ℕ∞ → Option B` agreeing
with `m ↦ fuelApprox F (m + 1) a` on `ℕ` equals `n ↦ infApprox F (n + 1) a`. -/
theorem infApprox_shift_unique {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (a : A) {f' : ℕ∞ → Option B}
    (hcont : ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (f' n)))
    (hagree : ∀ m : ℕ, f' (m : ℕ∞) = fuelApprox F (m + 1) a) :
    ∀ n : ℕ∞, f' n = infApprox F (n + 1) a := by
  have hcont_shift : ScottContinuous (fun n : ℕ∞ ↦ Flat.ofOption (infApprox F (n + 1) a)) :=
    enat_succ_scottContinuous.comp (infApprox_scottContinuous hMono a)
  have h1 : (fun n : ℕ∞ ↦ Flat.ofOption (f' n)) =
      liftFun enatEmbedding (flatEmbedding B)
        (fun m ↦ Flat.ofOption (fuelApprox F (m + 1) a)) := by
    refine liftFun_unique enatEmbedding (flatEmbedding B) hcont fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := enat_isCompactElement_iff.mp ht
    have hm : enatEmbedding.rev (m : ℕ∞) = m := by
      rw [← enatEmbedding_apply, enatEmbedding.rev_apply]
    rw [hm, flatEmbedding_apply, hagree m]
  have h2 : (fun n : ℕ∞ ↦ Flat.ofOption (infApprox F (n + 1) a)) =
      liftFun enatEmbedding (flatEmbedding B)
        (fun m ↦ Flat.ofOption (fuelApprox F (m + 1) a)) := by
    refine liftFun_unique enatEmbedding (flatEmbedding B) hcont_shift fun t ht ↦ ?_
    obtain ⟨m, rfl⟩ := enat_isCompactElement_iff.mp ht
    have hm : enatEmbedding.rev (m : ℕ∞) = m := by
      rw [← enatEmbedding_apply, enatEmbedding.rev_apply]
    rw [hm, flatEmbedding_apply]
    have hcast : (m : ℕ∞) + 1 = ((m + 1 : ℕ) : ℕ∞) := by norm_cast
    rw [hcast, infApprox_natCast hMono (m + 1) a]
  intro n
  apply Flat.ofOption.injective
  exact congrFun (h1.trans h2.symm) n

/-- Steps 5 & 6 (`main.tex:577–582`): when `F` is monotone and preserves continuity,
`infApprox F (n + 1) a = F (infApprox F n) a` for all `n : ℕ∞` and `a : A`. -/
theorem infApprox_succ {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (hCont : PreservesContinuity F) (n : ℕ∞) (a : A) :
    infApprox F (n + 1) a = F (infApprox F n) a := by
  have hcont_f' : ScottContinuous (fun k : ℕ∞ ↦ Flat.ofOption (F (infApprox F k) a)) :=
    hCont (infApprox F) (infApprox_scottContinuous hMono) a
  have hagree : ∀ m : ℕ, F (infApprox F (m : ℕ∞)) a = fuelApprox F (m + 1) a := by
    intro m
    have heq : infApprox F (m : ℕ∞) = fuelApprox F m :=
      funext (infApprox_natCast hMono m)
    rw [heq, fuelApprox_succ]
  exact (infApprox_shift_unique hMono a hcont_f' hagree n).symm

/-- Step 7 (`main.tex:318`, `584`): the partial recursive function defined by supplying infinite
fuel `⊤ : ℕ∞` to `infApprox F`. -/
noncomputable def partialFix (F : (A → Option B) → A → Option B) : A → Option B :=
  infApprox F ⊤

/-- Step 7 (`main.tex:584–586`): `partialFix F` satisfies the fixpoint equation
`partialFix F = F (partialFix F)`. -/
theorem partialFix_fixpoint {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (hCont : PreservesContinuity F) :
    partialFix F = F (partialFix F) := by
  funext a
  rw [partialFix]
  have htop : (⊤ : ℕ∞) + 1 = ⊤ := top_add 1
  calc
    infApprox F ⊤ a = infApprox F (⊤ + 1) a := by rw [htop]
    _ = F (infApprox F ⊤) a := infApprox_succ hMono hCont ⊤ a

/-- Step 8 general CPO lemma (`main.tex:592–595`): if `G` is monotone on a
`CompletePartialOrder`, `f` is the least upper bound of `{G^[n] ⊥ | n ∈ ℕ}`, and `G f = f`,
then `f` is the least fixpoint of `G` (and indeed below every prefixpoint `G g ≤ g`). -/
theorem isLeast_fixpoint_of_isLUB_iter {C : Type u} [CompletePartialOrder C]
    {G : C → C} (hMono : Monotone G) {f : C}
    (hLUB : IsLUB (Set.range (fun n : ℕ ↦ G^[n] ⊥)) f) (hFix : G f = f) :
    IsLeast {g : C | G g = g} f := by
  refine ⟨hFix, fun g hg ↦ ?_⟩
  refine hLUB.2 ?_
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact bot_le
  | succ m ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    exact (hMono ih).trans hg.le

/-- Step 8 pointwise LUB characterization (`main.tex:591`): for every `a : A`,
`Flat.ofOption (partialFix F a)` is the least upper bound of
`{Flat.ofOption (fuelApprox F n a) | n ∈ ℕ}` in `Flat B`. -/
theorem partialFix_isLUB_iter {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (a : A) :
    IsLUB (Set.range (fun n : ℕ ↦ Flat.ofOption (fuelApprox F n a)))
      (Flat.ofOption (partialFix F a)) := by
  have hdir : IsDirectedSet (Set.range (Nat.cast : ℕ → ℕ∞)) :=
    isDirectedSet_enat_of_nonempty ⟨0, 0, rfl⟩
  obtain ⟨hne, hdir'⟩ := isDirectedSet_iff.mp hdir
  have hsup : sSup (Set.range (Nat.cast : ℕ → ℕ∞)) = ⊤ := by
    rw [sSup_range, ENat.iSup_natCast]
  have hcont := (CompletePartialOrder.scottContinuous.mp (infApprox_scottContinuous hMono a))
    hne hdir'
  rw [hsup] at hcont
  have himg : (fun n : ℕ∞ ↦ Flat.ofOption (infApprox F n a)) '' Set.range (Nat.cast : ℕ → ℕ∞) =
      Set.range (fun n : ℕ ↦ Flat.ofOption (fuelApprox F n a)) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [infApprox_natCast hMono]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(n : ℕ∞), ⟨n, rfl⟩, by rw [infApprox_natCast hMono]⟩
  rw [himg] at hcont
  exact hcont

/-- Step 8 (`main.tex:589–595`): `partialFix F` is the least fixpoint of `F` under the
pointwise flat order. -/
theorem partialFix_least_fixpoint {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (hCont : PreservesContinuity F) :
    partialFix F = F (partialFix F) ∧
      ∀ g : A → Option B, F g = g →
        ∀ a : A, Flat.ofOption (partialFix F a) ≤ Flat.ofOption (g a) := by
  refine ⟨partialFix_fixpoint hMono hCont, fun g hg a ↦ ?_⟩
  have hle_iter : ∀ n : ℕ, ∀ x : A,
      Flat.ofOption (fuelApprox F n x) ≤ Flat.ofOption (g x) := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [fuelApprox_zero, Flat.ofOption_none]
      exact bot_le
    | succ m ih =>
      intro x
      rw [fuelApprox_succ, ← hg]
      exact hMono (fuelApprox F m) g ih x
  exact (partialFix_isLUB_iter hMono a).2 (by rintro _ ⟨n, rfl⟩; exact hle_iter n a)

/-- Finite-fuel termination equivalence for general partial recursive functions:
`partialFix F a = some b` iff there exists finite fuel `m : ℕ` with `fuelApprox F m a = some b`. -/
theorem partialFix_eq_some_iff_fuelApprox {F : (A → Option B) → A → Option B}
    (hMono : MonotoneFunctional F) (a : A) (b : B) :
    partialFix F a = some b ↔ ∃ m : ℕ, fuelApprox F m a = some b := by
  have hlub := partialFix_isLUB_iter hMono a
  have hdir : DirectedOn (· ≤ ·) (Set.range (fun n : ℕ ↦ Flat.ofOption (fuelApprox F n a))) :=
    (directed_of_isDirected_le (fuelApprox_monotone hMono a)).directedOn_range
  constructor
  · intro h
    have hcomp : IsCompactElement (Flat.of b) := Flat.isCompactElement_all (Flat.of b)
    have hle : Flat.of b ≤ Flat.ofOption (partialFix F a) := by
      rw [h, Flat.ofOption_some]
    have hne : (Set.range (fun n : ℕ ↦ Flat.ofOption (fuelApprox F n a))).Nonempty :=
      ⟨Flat.ofOption (fuelApprox F 0 a), 0, rfl⟩
    obtain ⟨_, ⟨m, rfl⟩, hbm⟩ := hcomp _ _ hne hdir hlub hle
    have heq : Flat.ofOption (fuelApprox F m a) = Flat.of b := Flat.of_le_iff.mp hbm
    exact ⟨m, Flat.ofOption.injective (heq.trans (Flat.ofOption_some b).symm)⟩
  · rintro ⟨m, hm⟩
    have hle : Flat.ofOption (fuelApprox F m a) ≤ Flat.ofOption (partialFix F a) :=
      hlub.1 ⟨m, rfl⟩
    rw [hm, Flat.ofOption_some, Flat.of_le_iff] at hle
    exact Flat.ofOption.injective (hle.trans (Flat.ofOption_some b).symm)

end PartialRecursiveFunctions

section WhileLoops

variable {T : Type u}

/-- Uncurried input domain `(Reader T Bool) × (Program T Unit) × T` for `While'`
(`main.tex:631`, `638`). -/
abbrev WhileDomain (T : Type u) : Type u := Reader T Bool × Program T Unit × T

/-- Uncurried functional `While'` for `while` loops (`main.tex:645–654`). -/
def whileFunctionalUncurried
    (W : WhileDomain T → Option (Unit × T)) (p : WhileDomain T) : Option (Unit × T) :=
  let (cond, body, s) := p
  pbind (readerToProgram cond)
    (fun c ↦ if c then pseq body (fun s' ↦ W (cond, body, s')) else readerToProgram (ret ())) s

/-- Evaluation lemma for `whileFunctionalUncurried`. -/
theorem whileFunctionalUncurried_apply
    (W : WhileDomain T → Option (Unit × T))
    (cond : Reader T Bool) (body : Program T Unit) (s : T) :
    whileFunctionalUncurried W (cond, body, s) =
      if cond s then
        match body s with
        | none => none
        | some (_, s') => W (cond, body, s')
      else some ((), s) := by
  rw [whileFunctionalUncurried, pbind_readerToProgram]
  cases cond s with
  | false =>
    simp [readerToProgram_apply, ret_apply]
  | true =>
    simp only [↓reduceIte, pseq_apply, pbind_apply]
    cases body s with
    | none => rfl
    | some _ => rfl

/-- Monotonicity of `whileFunctionalUncurried` (`main.tex:659`). -/
theorem whileFunctionalUncurried_monotone :
    MonotoneFunctional (whileFunctionalUncurried (T := T)) := by
  intro W W' hle ⟨cond, body, s⟩
  rw [whileFunctionalUncurried_apply, whileFunctionalUncurried_apply]
  cases cond s with
  | false => exact le_rfl
  | true =>
    cases body s with
    | none => exact le_rfl
    | some p =>
      rcases p with ⟨_, s'⟩
      exact hle (cond, body, s')

/-- Continuity preservation of `whileFunctionalUncurried` (`main.tex:659`, `880–881`). -/
theorem whileFunctionalUncurried_preservesContinuity :
    PreservesContinuity (whileFunctionalUncurried (T := T)) := by
  intro g hg ⟨cond, body, s⟩
  have hfun : (fun n : ℕ∞ ↦ Flat.ofOption (whileFunctionalUncurried (g n) (cond, body, s))) =
      if cond s then
        match body s with
        | none => fun _ ↦ ⊥
        | some (_, s') => fun n ↦ Flat.ofOption (g n (cond, body, s'))
      else fun _ ↦ Flat.of ((), s) := by
    funext n
    rw [whileFunctionalUncurried_apply]
    cases cond s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Flat.ofOption_some]
    | true =>
      simp only [↓reduceIte]
      cases body s with
      | none =>
        simp only [Flat.ofOption_none]
      | some p =>
        rfl
  rw [hfun]
  cases cond s with
  | false => exact ScottContinuous.const _
  | true =>
    cases body s with
    | none => exact ScottContinuous.const _
    | some p =>
      rcases p with ⟨_, s'⟩
      exact hg (cond, body, s')

/-- Uncurried `while'` loop defined via `partialFix` (`main.tex:660`). -/
noncomputable def whileUncurried : WhileDomain T → Option (Unit × T) :=
  partialFix whileFunctionalUncurried

/-- `whileUncurried` is the least fixpoint of `whileFunctionalUncurried` (`main.tex:660`). -/
theorem whileUncurried_least_fixpoint :
    whileUncurried (T := T) = whileFunctionalUncurried whileUncurried ∧
      ∀ W : WhileDomain T → Option (Unit × T), whileFunctionalUncurried W = W →
        ∀ p : WhileDomain T, Flat.ofOption (whileUncurried p) ≤ Flat.ofOption (W p) :=
  partialFix_least_fixpoint whileFunctionalUncurried_monotone
    whileFunctionalUncurried_preservesContinuity

/-- Curried functional `While` for `while` loops (`main.tex:668–671`). -/
def whileFunctional (W : Reader T Bool → Program T Unit → Program T Unit)
    (cond : Reader T Bool) (body : Program T Unit) : Program T Unit :=
  pbind (readerToProgram cond)
    (fun c ↦ if c then pseq body (W cond body) else readerToProgram (ret ()))

/-- Evaluation lemma for `whileFunctional`. -/
theorem whileFunctional_apply (W : Reader T Bool → Program T Unit → Program T Unit)
    (cond : Reader T Bool) (body : Program T Unit) (s : T) :
    whileFunctional W cond body s =
      pbind (readerToProgram cond)
        (fun c ↦ if c then pseq body (W cond body) else readerToProgram (ret ())) s := by
  rw [whileFunctional]

/-- Curried `while` loop obtained by currying `whileUncurried` (`main.tex:662–663`). -/
noncomputable def whileLoop (cond : Reader T Bool) (body : Program T Unit) : Program T Unit :=
  fun s ↦ whileUncurried (cond, body, s)

/-- Evaluation of `whileLoop` via `whileUncurried`. -/
theorem whileLoop_apply (cond : Reader T Bool) (body : Program T Unit) (s : T) :
    whileLoop cond body s = whileUncurried (cond, body, s) := by
  rw [whileLoop]

/-- `whileLoop` is the least fixpoint of `whileFunctional` (`main.tex:663`). -/
theorem whileLoop_least_fixpoint :
    whileLoop (T := T) = whileFunctional whileLoop ∧
      ∀ W : Reader T Bool → Program T Unit → Program T Unit, whileFunctional W = W →
        ∀ cond body s, Flat.ofOption (whileLoop cond body s) ≤ Flat.ofOption (W cond body s) := by
  obtain ⟨hfix, hleast⟩ := whileUncurried_least_fixpoint (T := T)
  constructor
  · funext cond body s
    rw [whileLoop, whileFunctional_apply]
    have h1 := congrFun hfix (cond, body, s)
    rw [h1, whileFunctionalUncurried]
    rfl
  · intro W hW cond body s
    let W' : WhileDomain T → Option (Unit × T) := fun ⟨c, b, st⟩ ↦ W c b st
    have hW' : whileFunctionalUncurried W' = W' := by
      funext ⟨c, b, st⟩
      have h1 := congrFun (congrFun (congrFun hW c) b) st
      change whileFunctionalUncurried W' (c, b, st) = W c b st
      rw [← h1, whileFunctionalUncurried, whileFunctional_apply]
    exact hleast W' hW' (cond, body, s)

/-- Lemma `while_unfold` (`main.tex:681–684`): unfolding equation for `whileLoop`. -/
theorem while_unfold (c : Reader T Bool) (b : Program T Unit) :
    whileLoop c b =
      pbind (readerToProgram c)
        (fun c' ↦ if c' then pseq b (whileLoop c b) else readerToProgram (ret ())) := by
  have hfix := (whileLoop_least_fixpoint (T := T)).1
  have h1 := congrFun (congrFun hfix c) b
  rw [whileFunctional] at h1
  exact h1

/-- Fuel-constrained version `while_fuel` of `whileLoop` (`main.tex:693`, `743–746`). -/
def whileFuel : ℕ → Reader T Bool → Program T Unit → Program T Unit
  | 0, _, _ => fun _ ↦ none
  | fuel + 1, cond, body => whileFunctional (whileFuel fuel) cond body

/-- Zero-fuel `whileFuel` always returns `none`. -/
@[simp]
theorem whileFuel_zero (cond : Reader T Bool) (body : Program T Unit) (s : T) :
    whileFuel 0 cond body s = none := by
  rw [whileFuel]

/-- Successor-fuel `whileFuel` unfolds one iteration via `whileFunctional`. -/
@[simp]
theorem whileFuel_succ (fuel : ℕ) (cond : Reader T Bool) (body : Program T Unit) :
    whileFuel (fuel + 1) cond body = whileFunctional (whileFuel fuel) cond body := by
  rw [whileFuel]

/-- `whileFuel` agrees pointwise with `fuelApprox whileFunctionalUncurried`. -/
theorem whileFuel_eq_fuelApprox (fuel : ℕ) (cond : Reader T Bool)
    (body : Program T Unit) (s : T) :
    whileFuel fuel cond body s =
      fuelApprox whileFunctionalUncurried fuel (cond, body, s) := by
  induction fuel generalizing s with
  | zero =>
    rw [whileFuel_zero, fuelApprox_zero]
  | succ n ih =>
    rw [whileFuel_succ, whileFunctional_apply, fuelApprox_succ, whileFunctionalUncurried_apply]
    rw [pbind_readerToProgram]
    cases cond s with
    | false =>
      simp [readerToProgram_apply, ret_apply]
    | true =>
      simp only [↓reduceIte]
      rw [pseq_apply, pbind_apply]
      cases body s with
      | none => rfl
      | some p =>
        rcases p with ⟨_, s'⟩
        exact ih s'

/-- Lemma `while_iff_while_fuel` (`main.tex:691–694`): a `while` loop terminates with `some x`
iff there exists a finite amount of `fuel : ℕ` for which `whileFuel` returns `some x`. -/
theorem while_iff_while_fuel (c : Reader T Bool) (b : Program T Unit) (s : T) (x : Unit × T) :
    whileLoop c b s = some x ↔ ∃ fuel : ℕ, whileFuel fuel c b s = some x := by
  rw [whileLoop, whileUncurried,
    partialFix_eq_some_iff_fuelApprox whileFunctionalUncurried_monotone (c, b, s) x]
  constructor <;>
  · rintro ⟨fuel, hfuel⟩
    exact ⟨fuel, by simpa [whileFuel_eq_fuelApprox] using hfuel⟩

end WhileLoops

end Papers.arxiv_2309_13802
