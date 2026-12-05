module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Denecker, David S. Warren, "The Logic
   of Logic Programming", arXiv:2304.13430, https://arxiv.org/abs/2304.13430. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13430.Modularization
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Inductive Examples (`Listproduct`, `even`/`odd`) and Modularization Sharpness

This file formalizes the remaining inductive examples and Section 4 modularization sharpness
counterexamples for Marc Denecker and David S. Warren,
*"The Logic of Logic Programming"* (`arXiv:2304.13430`):

1. **`Listproduct` `D_L` and `M_×` (`main.tex:149, 209–213`, Example 2.2 `main.tex:251–255`)**:
   - `mTimesStructure` satisfies `H(CF)` yet is not isomorphic to any Herbrand structure of the
     full language (`mTimes_satisfiesHerbrandAxiom_and_not_iso_herbrand`, `main.tex:149`).
   - Unique expansion `mTimesExpanded` satisfies `D_L` and derives `([], 1)`, `([2], 2)`,
     `([3, 2], 6)`, and `([5, 3, 2], 30)` (`listProd_example_derivations`, `main.tex:254`).
2. **Simultaneous induction `even`/`odd` (`main.tex:215–216`)**:
   - `evenOddDef_isInductive` (2-cycle) and exact semantics on `ℕ`
     (`natEvenOddStructure_satisfies_program`).
3. **Modularization sharpness counterexamples (Section 4, `main.tex:325–326`)**:
   - `mutualCycle_modularization_fails`: splitting `P ← Q, Q ← P` across two modules breaks
     Theorem 4.1 (`(3) ↛ (2)`).
   - `infChain_crossModulePredAcyclic_not_sufficient`: infinite `P_k ← P_{k+1}` split into even
     and odd modules satisfies `AcyclicCrossModulePredDep` yet breaks modularization, proving
     that `AcyclicModDep` (or finiteness of `Def(D)`) is sharp.
-/

public section

namespace Papers.arxiv_2304_13430

open FirstOrder FirstOrder.Language

/-! ## 1. `Listproduct` Definition `D_L` and Non-Herbrand Structure `M_×` (`main.tex:149–255`) -/

/-- Function symbols for `Listproduct`: constructors `{[], 0, 1, …, |/2}` plus non-constructor
numerical product `×/2` (`main.tex:149, 209–213`). -/
inductive ListProdFun : ℕ → Type
  /-- Empty list `[]`. -/
  | nil : ListProdFun 0
  /-- Numeral constant `n`. -/
  | num : ℕ → ListProdFun 0
  /-- Binary list constructor `|/2`. -/
  | cons : ListProdFun 2
  /-- Non-constructor binary numerical product `×/2`. -/
  | mul : ListProdFun 2
  deriving DecidableEq

/-- Relation symbols for `Listproduct`: binary predicate `Listproduct/2`. -/
inductive ListProdRel : ℕ → Type
  /-- Binary predicate `Listproduct/2`. -/
  | listProd : ListProdRel 2
  deriving DecidableEq

/-- First-order language for `Listproduct` (`D_L`). -/
abbrev listProdLang : FirstOrder.Language.{0, 0} where
  Functions := ListProdFun
  Relations := ListProdRel

/-- Constructor vocabulary `CF = {[], 0, 1, …, |/2}` excluding `×/2` (`main.tex:149`). -/
abbrev listProdCF : FunVocab listProdLang where
  funMem {n} f := match n, f with
    | 2, .mul => False
    | _, _ => True

/-- Ground term `[]` in `HU(listProdCF)`. -/
def lpNil : listProdCF.Universe :=
  Term.func ⟨ListProdFun.nil, trivial⟩ Fin.elim0

/-- Ground numeral term `n` in `HU(listProdCF)`. -/
def lpNum (n : ℕ) : listProdCF.Universe :=
  Term.func ⟨ListProdFun.num n, trivial⟩ Fin.elim0

/-- Ground list cons term `[h | t]` in `HU(listProdCF)`. -/
def lpCons (h t : listProdCF.Universe) : listProdCF.Universe :=
  Term.func ⟨ListProdFun.cons, trivial⟩ ![h, t]

/-- Interpreted numerical product `×^{M_×}` on `HU(listProdCF)` (`main.tex:149`): maps pairs of
numerals `(m, n)` to `m * n` and all other pairs to `[]`. -/
def mTimesMul : listProdCF.Universe → listProdCF.Universe → listProdCF.Universe
  | Term.func ⟨ListProdFun.num m, _⟩ _, Term.func ⟨ListProdFun.num n, _⟩ _ => lpNum (m * n)
  | _, _ => lpNil

/-- Base structure `M_×` on `HU(listProdCF)` interpreting `CF` as constructors and `×/2` as
numerical multiplication (`main.tex:149`). -/
@[instance_reducible]
def mTimesStructure : listProdLang.Structure listProdCF.Universe where
  funMap {n} f ts := match n, f with
    | 0, .nil => lpNil
    | 0, .num k => lpNum k
    | 2, .cons => lpCons (ts 0) (ts 1)
    | 2, .mul => mTimesMul (ts 0) (ts 1)
  RelMap _ _ := False

/-- Section 2 (`main.tex:149`): `M_×` satisfies `H(CF)` yet is NOT isomorphic to any Herbrand
structure of the full language `listProdLang` (since `×/2` is not a constructor: `1 × 1 = 1`). -/
theorem mTimes_satisfiesHerbrandAxiom_and_not_iso_herbrand :
    listProdCF.SatisfiesHerbrandAxiom mTimesStructure ∧
      ¬ ∃ H : listProdLang.Structure (HerbrandUniverse listProdLang),
          IsHerbrandStructure listProdLang H ∧
          (SubVocab.univ listProdLang).IsoOn mTimesStructure H := by
  constructor
  · rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
    have hid : (id : listProdCF.Universe → listProdCF.Universe) =
        listProdCF.evalTerm mTimesStructure := by
      refine listProdCF.eq_evalTerm_of_map_fun mTimesStructure id (fun {n} f hf ts ↦ ?_)
      cases f with
      | nil =>
        change Term.func (⟨ListProdFun.nil, hf⟩ : listProdCF.toLanguage.Functions 0) ts = lpNil
        simp only [lpNil]; congr 1; exact Subsingleton.elim _ _
      | num k =>
        change Term.func (⟨ListProdFun.num k, hf⟩ : listProdCF.toLanguage.Functions 0) ts = lpNum k
        simp only [lpNum]; congr 1; exact Subsingleton.elim _ _
      | cons =>
        change Term.func (⟨ListProdFun.cons, hf⟩ : listProdCF.toLanguage.Functions 2) ts =
          lpCons (ts 0) (ts 1)
        simp only [lpCons]; congr 1; ext i; fin_cases i <;> rfl
      | mul => exact hf.elim
    exact ⟨⟨lpNil⟩, hid ▸ Function.bijective_id⟩
  · rintro ⟨H, hH, hiso⟩
    rw [SubVocab.isoOn_iff_exists_equiv] at hiso
    obtain ⟨b, hf, _⟩ := hiso
    have hmul : mTimesStructure.funMap .mul ![lpNum 1, lpNum 1] = lpNum 1 := rfl
    have h1 : b (mTimesStructure.funMap .mul ![lpNum 1, lpNum 1]) =
        H.funMap .mul (b ∘ ![lpNum 1, lpNum 1]) :=
      hf .mul (by simp) _
    have h2 : b (mTimesStructure.funMap (.num 1) Fin.elim0) =
        H.funMap (.num 1) (b ∘ Fin.elim0) :=
      hf (.num 1) (by simp) _
    rw [hmul] at h1
    change b (lpNum 1) = H.funMap (.num 1) (b ∘ Fin.elim0) at h2
    have heqH : H.funMap .mul (b ∘ ![lpNum 1, lpNum 1]) = H.funMap (.num 1) (b ∘ Fin.elim0) :=
      h1.symm.trans h2
    rw [(isHerbrandStructure_iff _ _).mp hH, (isHerbrandStructure_iff _ _).mp hH] at heqH
    have har : (2 : ℕ) = 0 := (Term.func.inj heqH).1
    omega

/-- Base rule `Listproduct([], 1) ←` of `D_L` (`main.tex:211`). -/
def listProdBaseRule : DefRule listProdLang ℕ where
  head := ⟨2, .listProd,
    ![Term.func ListProdFun.nil Fin.elim0, Term.func (ListProdFun.num 1) Fin.elim0]⟩
  body := []

/-- Inductive rule `Listproduct([h | t], h × p) ← Listproduct(t, p)` of `D_L`
(`main.tex:212`). -/
def listProdStepRule : DefRule listProdLang ℕ where
  head := ⟨2, .listProd,
    ![Term.func ListProdFun.cons ![Term.var 0, Term.var 1],
      Term.func ListProdFun.mul ![Term.var 0, Term.var 2] ]⟩
  body := [.rel ⟨2, .listProd, ![Term.var 1, Term.var 2]⟩]

/-- Formal definition `D_L` of `Listproduct` (`main.tex:210–213`). -/
def listProdDef : FormalDef listProdLang ℕ where
  rules := {listProdBaseRule, listProdStepRule}
  nonempty := ⟨listProdBaseRule, Set.mem_insert _ _⟩

/-- Unique `D_L`-expansion of `mTimesStructure` (`main.tex:251–255`). -/
@[instance_reducible]
noncomputable def mTimesExpanded : listProdLang.Structure listProdCF.Universe :=
  listProdDef.leastExpansion mTimesStructure

/-- `mTimesExpanded` satisfies `D_L` and `H(CF)`. -/
theorem mTimesExpanded_satisfiesDef_and_H :
    listProdDef.SatisfiesDef mTimesExpanded ∧
      listProdCF.SatisfiesHerbrandAxiom mTimesExpanded := by
  refine ⟨listProdDef.satisfiesDef_leastExpansion mTimesStructure, ?_⟩
  have hiso : listProdCF.toSubVocab.IsoOn mTimesStructure mTimesExpanded := by
    rw [SubVocab.isoOn_iff_exists_equiv]
    refine ⟨Equiv.refl _,
      fun f _ xs ↦ (listProdDef.leastExpansion_funMap mTimesStructure f xs).symm,
      fun r hr _ ↦ ?_⟩
    rw [FunVocab.toSubVocab_relMem] at hr
    exact hr.elim
  exact (FunVocab.satisfiesHerbrandAxiom_iso_iff (SubVocab.le_refl _) hiso).mp
    mTimes_satisfiesHerbrandAxiom_and_not_iso_herbrand.1

/-- **Example 2.2 (`main.tex:251–255`)**: The four sample pairs
`([], 1)`, `([2], 2)`, `([3, 2], 6)`, and `([5, 3, 2], 30)` belong to `Listproduct` in the unique
`D_L`-expansion `mTimesExpanded` of `M_×`. -/
theorem listProd_example_derivations :
    mTimesExpanded.RelMap .listProd ![lpNil, lpNum 1] ∧
    mTimesExpanded.RelMap .listProd ![lpCons (lpNum 2) lpNil, lpNum 2] ∧
    mTimesExpanded.RelMap .listProd ![lpCons (lpNum 3) (lpCons (lpNum 2) lpNil), lpNum 6] ∧
    mTimesExpanded.RelMap .listProd
      ![lpCons (lpNum 5) (lpCons (lpNum 3) (lpCons (lpNum 2) lpNil)), lpNum 30] := by
  have hfo := (FormalDef.satisfiesFO_iff.mp mTimesExpanded_satisfiesDef_and_H.1.satisfiesFO)
  have hfun : ∀ {n} (f : listProdLang.Functions n) (xs : Fin n → listProdCF.Universe),
      mTimesExpanded.funMap f xs = mTimesStructure.funMap f xs :=
    listProdDef.leastExpansion_funMap mTimesStructure
  have hbase : mTimesExpanded.RelMap .listProd ![lpNil, lpNum 1] := by
    have hr := (DefRule.holds_iff _ _).mp (hfo listProdBaseRule (Set.mem_insert _ _))
      (fun _ ↦ lpNil) (fun _ hb ↦ nomatch hb)
    rw [RelAtom.holds_iff] at hr
    dsimp only [listProdBaseRule] at hr
    have hv : (fun i : Fin 2 ↦ @Term.realize listProdLang listProdCF.Universe mTimesExpanded ℕ
        (fun _ ↦ lpNil)
        (![Term.func ListProdFun.nil Fin.elim0, Term.func (ListProdFun.num 1) Fin.elim0] i)) =
        ![lpNil, lpNum 1] := by
      ext i; fin_cases i
      · change mTimesExpanded.funMap .nil _ = lpNil; rw [hfun]; rfl
      · change mTimesExpanded.funMap (.num 1) _ = lpNum 1; rw [hfun]; rfl
    rwa [hv] at hr
  have hstep : ∀ h t p : listProdCF.Universe,
      mTimesExpanded.RelMap .listProd ![t, p] →
      mTimesExpanded.RelMap .listProd ![lpCons h t, mTimesMul h p] := by
    intro h t p htp
    let v : ℕ → listProdCF.Universe := fun k ↦ match k with | 0 => h | 1 => t | _ => p
    have hr := (DefRule.holds_iff _ _).mp
      (hfo listProdStepRule (Set.mem_insert_of_mem _ rfl)) v
    have hbody : ∀ b ∈ listProdStepRule.body, b.Holds mTimesExpanded v := by
      intro b hb
      simp only [listProdStepRule, List.mem_singleton] at hb
      subst hb
      rw [BodyAtom.holds_rel, RelAtom.holds_iff]
      have hv : (fun i : Fin 2 ↦ @Term.realize listProdLang listProdCF.Universe mTimesExpanded ℕ v
          (![Term.var 1, Term.var 2] i)) = ![t, p] := by ext i; fin_cases i <;> rfl
      rwa [hv]
    have hhead := hr hbody
    rw [RelAtom.holds_iff] at hhead
    dsimp only [listProdStepRule] at hhead
    have hv : (fun i : Fin 2 ↦ @Term.realize listProdLang listProdCF.Universe mTimesExpanded ℕ v
        (![Term.func ListProdFun.cons ![Term.var 0, Term.var 1],
           Term.func ListProdFun.mul ![Term.var 0, Term.var 2] ] i)) =
        ![lpCons h t, mTimesMul h p] := by
      ext i; fin_cases i
      · change mTimesExpanded.funMap .cons _ = lpCons h t; rw [hfun]; rfl
      · change mTimesExpanded.funMap .mul _ = mTimesMul h p; rw [hfun]; rfl
    rwa [hv] at hhead
  have h2 : mTimesExpanded.RelMap .listProd ![lpCons (lpNum 2) lpNil, lpNum 2] :=
    hstep (lpNum 2) lpNil (lpNum 1) hbase
  have h3 : mTimesExpanded.RelMap .listProd
      ![lpCons (lpNum 3) (lpCons (lpNum 2) lpNil), lpNum 6] :=
    hstep (lpNum 3) (lpCons (lpNum 2) lpNil) (lpNum 2) h2
  have h5 : mTimesExpanded.RelMap .listProd
      ![lpCons (lpNum 5) (lpCons (lpNum 3) (lpCons (lpNum 2) lpNil)), lpNum 30] :=
    hstep (lpNum 5) (lpCons (lpNum 3) (lpCons (lpNum 2) lpNil)) (lpNum 6) h3
  exact ⟨hbase, h2, h3, h5⟩

/-! ## 2. Simultaneous Induction: `even` and `odd` (`main.tex:215–216`) -/

/-- Function symbols `{0, s/1}` for Peano numerals (`main.tex:216`). -/
inductive EvenOddFun : ℕ → Type
  /-- Zero constant `0`. -/
  | zero : EvenOddFun 0
  /-- Unary successor `s/1`. -/
  | succ : EvenOddFun 1
  deriving DecidableEq

/-- Relation symbols `{even/1, odd/1}` (`main.tex:216`). -/
inductive EvenOddRel : ℕ → Type
  /-- Unary predicate `even/1`. -/
  | even : EvenOddRel 1
  /-- Unary predicate `odd/1`. -/
  | odd : EvenOddRel 1
  deriving DecidableEq

/-- First-order language for simultaneous induction of `even` and `odd`. -/
abbrev evenOddLang : FirstOrder.Language.{0, 0} where
  Functions := EvenOddFun
  Relations := EvenOddRel

/-- Constructor vocabulary `{0, s/1}`. -/
abbrev evenOddCF : FunVocab evenOddLang where
  funMem _ := True

/-- Base rule `even(0) ←` (`main.tex:216`). -/
def evenZeroRule : DefRule evenOddLang ℕ where
  head := ⟨1, .even, ![Term.func EvenOddFun.zero Fin.elim0]⟩
  body := []

/-- Step rule `odd(s(n)) ← even(n)` (`main.tex:216`). -/
def oddSuccRule : DefRule evenOddLang ℕ where
  head := ⟨1, .odd, ![Term.func EvenOddFun.succ ![Term.var 0] ]⟩
  body := [.rel ⟨1, .even, ![Term.var 0]⟩]

/-- Step rule `even(s(n)) ← odd(n)` (`main.tex:216`). -/
def evenSuccRule : DefRule evenOddLang ℕ where
  head := ⟨1, .even, ![Term.func EvenOddFun.succ ![Term.var 0] ]⟩
  body := [.rel ⟨1, .odd, ![Term.var 0]⟩]

/-- Simultaneous inductive definition of `even` and `odd` (`main.tex:215–216`). -/
def evenOddDef : FormalDef evenOddLang ℕ where
  rules := {evenZeroRule, oddSuccRule, evenSuccRule}
  nonempty := ⟨evenZeroRule, Set.mem_insert _ _⟩

/-- `evenOddDef` is inductive via the 2-cycle `even → odd → even` (`main.tex:215–216`). -/
theorem evenOddDef_isInductive : evenOddDef.IsInductive := by
  rw [FormalDef.isInductive_iff]
  have h1 : evenOddDef.DepEdge ⟨1, EvenOddRel.even⟩ ⟨1, EvenOddRel.odd⟩ := by
    rw [FormalDef.depEdge_iff]
    refine ⟨oddSuccRule, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl, ?_⟩
    rw [DefRule.mem_bodyPreds_iff]
    exact ⟨.rel ⟨1, .even, ![Term.var 0]⟩, List.mem_cons_self, by simp⟩
  have h2 : evenOddDef.DepEdge ⟨1, EvenOddRel.odd⟩ ⟨1, EvenOddRel.even⟩ := by
    rw [FormalDef.depEdge_iff]
    refine ⟨evenSuccRule, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl), rfl, ?_⟩
    rw [DefRule.mem_bodyPreds_iff]
    exact ⟨.rel ⟨1, .odd, ![Term.var 0]⟩, List.mem_cons_self, by simp⟩
  exact ⟨⟨1, EvenOddRel.even⟩, Relation.TransGen.tail (Relation.TransGen.single h1) h2⟩

/-- Standard natural-number structure interpreting `even`/`odd` by `Even`/`Odd`. -/
@[instance_reducible]
def natEvenOddStructure : evenOddLang.Structure ℕ where
  funMap {n} f xs := match n, f with
    | 0, .zero => 0
    | 1, .succ => xs 0 + 1
  RelMap {n} r xs := match n, r with
    | 1, .even => Even (xs 0)
    | 1, .odd => Odd (xs 0)

/-- The natural numbers `ℕ` satisfy both `evenOddDef` and `H({0, s/1})` (`main.tex:215–216`). -/
theorem natEvenOddStructure_satisfies_program :
    evenOddDef.SatisfiesDef natEvenOddStructure ∧
      evenOddCF.SatisfiesHerbrandAxiom natEvenOddStructure := by
  have hzero_vec : ∀ (T : evenOddLang.Structure ℕ) (v : ℕ → ℕ),
      (fun i : Fin 1 ↦ @Term.realize evenOddLang ℕ T ℕ v
        (![Term.func EvenOddFun.zero Fin.elim0] i)) = ![T.funMap .zero Fin.elim0] := by
    intro T v; ext i; fin_cases i
    change T.funMap .zero _ = T.funMap .zero Fin.elim0
    congr 1; exact Subsingleton.elim _ _
  have hsucc_vec : ∀ (T : evenOddLang.Structure ℕ) (v : ℕ → ℕ),
      (fun i : Fin 1 ↦ @Term.realize evenOddLang ℕ T ℕ v
        (![Term.func EvenOddFun.succ ![Term.var 0] ] i)) = ![T.funMap .succ ![v 0] ] := by
    intro T v; ext i; fin_cases i
    change T.funMap .succ _ = T.funMap .succ ![v 0]
    congr 1; ext j; fin_cases j; rfl
  have hfo_iff : ∀ T : evenOddLang.Structure ℕ, evenOddDef.SatisfiesFO T ↔
      T.RelMap .even ![T.funMap .zero Fin.elim0] ∧
      (∀ n : ℕ, T.RelMap .even ![n] → T.RelMap .odd ![T.funMap .succ ![n] ]) ∧
      (∀ n : ℕ, T.RelMap .odd ![n] → T.RelMap .even ![T.funMap .succ ![n] ]) := by
    intro T
    rw [FormalDef.satisfiesFO_iff]
    constructor
    · intro hfo
      refine ⟨?_, ?_, ?_⟩
      · have hr := (DefRule.holds_iff _ T).mp (hfo evenZeroRule (Set.mem_insert _ _))
          (fun _ ↦ 0) (fun _ hb ↦ nomatch hb)
        rw [RelAtom.holds_iff] at hr; dsimp only [evenZeroRule] at hr
        rwa [hzero_vec] at hr
      · intro n hn
        have hr := (DefRule.holds_iff _ T).mp
          (hfo oddSuccRule (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (fun _ ↦ n)
        have hbody : ∀ b ∈ oddSuccRule.body, b.Holds T (fun _ ↦ n) := by
          intro b hb; simp only [oddSuccRule, List.mem_singleton] at hb; subst hb
          rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          have hv : (fun i : Fin 1 ↦ @Term.realize evenOddLang ℕ T ℕ (fun _ ↦ n)
              (![Term.var 0] i)) = ![n] := by ext i; fin_cases i; rfl
          rwa [hv]
        have hhead := hr hbody
        rw [RelAtom.holds_iff] at hhead; dsimp only [oddSuccRule] at hhead
        rwa [hsucc_vec] at hhead
      · intro n hn
        have hr := (DefRule.holds_iff _ T).mp
          (hfo evenSuccRule (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))) (fun _ ↦ n)
        have hbody : ∀ b ∈ evenSuccRule.body, b.Holds T (fun _ ↦ n) := by
          intro b hb; simp only [evenSuccRule, List.mem_singleton] at hb; subst hb
          rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          have hv : (fun i : Fin 1 ↦ @Term.realize evenOddLang ℕ T ℕ (fun _ ↦ n)
              (![Term.var 0] i)) = ![n] := by ext i; fin_cases i; rfl
          rwa [hv]
        have hhead := hr hbody
        rw [RelAtom.holds_iff] at hhead; dsimp only [evenSuccRule] at hhead
        rwa [hsucc_vec] at hhead
    · rintro ⟨h0, h1, h2⟩ r hr
      rw [DefRule.holds_iff]
      intro v hbody
      rcases hr with rfl | rfl | rfl
      · rw [RelAtom.holds_iff]; dsimp only [evenZeroRule]; rwa [hzero_vec]
      · have hb := hbody _ List.mem_cons_self
        rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
        rw [RelAtom.holds_iff]; dsimp only [oddSuccRule] at hb ⊢
        have hv1 : (fun i : Fin 1 ↦ @Term.realize evenOddLang ℕ T ℕ v (![Term.var 0] i)) =
            ![v 0] := by ext i; fin_cases i; rfl
        rw [hv1] at hb; rw [hsucc_vec]; exact h1 (v 0) hb
      · have hb := hbody _ List.mem_cons_self
        rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
        rw [RelAtom.holds_iff]; dsimp only [evenSuccRule] at hb ⊢
        have hv1 : (fun i : Fin 1 ↦ @Term.realize evenOddLang ℕ T ℕ v (![Term.var 0] i)) =
            ![v 0] := by ext i; fin_cases i; rfl
        rw [hv1] at hb; rw [hsucc_vec]; exact h2 (v 0) hb
  constructor
  · rw [FormalDef.satisfiesDef_iff]
    refine ⟨(hfo_iff _).mpr ⟨⟨0, rfl⟩,
        fun n ⟨k, hk⟩ ↦ ⟨k, by change n = k + k at hk; change n + 1 = 2 * k + 1; omega⟩,
        fun n ⟨k, hk⟩ ↦ ⟨k + 1, by
          change n = 2 * k + 1 at hk; change n + 1 = (k + 1) + (k + 1); omega⟩⟩,
      fun S' hparam hfo' n p _ xs hxs ↦ ?_⟩
    have hzero : S'.funMap .zero Fin.elim0 = 0 :=
      (hparam.funMap (by
        rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
        refine ⟨evenZeroRule, Set.mem_insert _ _, ?_⟩
        rw [DefRule.mem_funSyms_iff]; left; rw [RelAtom.mem_funSyms_iff]
        dsimp only [evenZeroRule]
        exact ⟨0, by simp⟩) Fin.elim0).symm
    have hsucc : ∀ k, S'.funMap .succ ![k] = k + 1 := fun k ↦
      (hparam.funMap (by
        rw [FormalDef.paramVocab_funMem, FormalDef.mem_paramFuns_iff]
        refine ⟨oddSuccRule, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ?_⟩
        rw [DefRule.mem_funSyms_iff]; left; rw [RelAtom.mem_funSyms_iff]
        dsimp only [oddSuccRule]
        exact ⟨0, by simp⟩) ![k]).symm
    have ⟨h0', h1', h2'⟩ := (hfo_iff S').mp hfo'
    rw [hzero] at h0'
    have hboth : ∀ k : ℕ, (Even k → S'.RelMap .even ![k]) ∧ (Odd k → S'.RelMap .odd ![k]) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ ↦ h0', fun ⟨m, hm⟩ ↦ by omega⟩
      | succ k ih =>
        constructor
        · intro ⟨m, hm⟩
          have hodd : Odd k := ⟨m - 1, by omega⟩
          have hstep := h2' k (ih.2 hodd)
          rwa [hsucc k] at hstep
        · intro ⟨m, hm⟩
          have heven : Even k := ⟨m, by omega⟩
          have hstep := h1' k (ih.1 heven)
          rwa [hsucc k] at hstep
    cases p with
    | even =>
      have hvec : xs = ![xs 0] := by ext i; fin_cases i; rfl
      rw [hvec] at hxs ⊢
      exact (hboth (xs 0)).1 hxs
    | odd =>
      have hvec : xs = ![xs 0] := by ext i; fin_cases i; rfl
      rw [hvec] at hxs ⊢
      exact (hboth (xs 0)).2 hxs
  · rw [FunVocab.satisfiesHerbrandAxiom_iff_bijective_eval]
    let toTerm : ℕ → evenOddCF.Universe :=
      Nat.rec (Term.func ⟨EvenOddFun.zero, trivial⟩ Fin.elim0)
        (fun _ t ↦ Term.func ⟨EvenOddFun.succ, trivial⟩ ![t])
    have heval_toTerm : ∀ k, evenOddCF.evalTerm natEvenOddStructure (toTerm k) = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change evenOddCF.evalTerm natEvenOddStructure (toTerm k) + 1 = k + 1
        rw [ih]
    have htoTerm_eval : ∀ t : evenOddCF.Universe,
        toTerm (evenOddCF.evalTerm natEvenOddStructure t) = t := by
      intro t
      induction t with
      | var e => exact e.elim
      | func f ts ih =>
        rcases f with ⟨f, hf⟩
        cases f with
        | zero =>
          change Term.func (⟨EvenOddFun.zero, trivial⟩ : evenOddCF.toLanguage.Functions 0)
              Fin.elim0 =
            Term.func (⟨EvenOddFun.zero, hf⟩ : evenOddCF.toLanguage.Functions 0) ts
          congr 1; exact Subsingleton.elim _ _
        | succ =>
          change Term.func (⟨EvenOddFun.succ, trivial⟩ : evenOddCF.toLanguage.Functions 1)
              ![toTerm (evenOddCF.evalTerm natEvenOddStructure (ts 0))] =
            Term.func (⟨EvenOddFun.succ, hf⟩ : evenOddCF.toLanguage.Functions 1) ts
          rw [ih 0]
          congr 1; ext i; fin_cases i; rfl
    refine ⟨inferInstance, fun t₁ t₂ h ↦ ?_, fun k ↦ ⟨toTerm k, heval_toTerm k⟩⟩
    rw [← htoTerm_eval t₁, ← htoTerm_eval t₂, h]

/-! ## 3. Modularization Sharpness Counterexamples (Section 4, `main.tex:325–326`) -/

/-- Nullary predicates `P` and `Q` for the cross-module cycle counterexample. -/
inductive TwoPredRel : ℕ → Type
  /-- Nullary predicate `P`. -/
  | predP : TwoPredRel 0
  /-- Nullary predicate `Q`. -/
  | predQ : TwoPredRel 0
  deriving DecidableEq

/-- Purely propositional language `{P/0, Q/0}`. -/
abbrev twoPredLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := TwoPredRel

/-- Rule `P ← Q`. -/
def pFromQRule : DefRule twoPredLang PEmpty where
  head := ⟨0, .predP, Fin.elim0⟩
  body := [.rel ⟨0, .predQ, Fin.elim0⟩]

/-- Rule `Q ← P`. -/
def qFromPRule : DefRule twoPredLang PEmpty where
  head := ⟨0, .predQ, Fin.elim0⟩
  body := [.rel ⟨0, .predP, Fin.elim0⟩]

/-- Mutually recursive definition `{P ← Q, Q ← P}`. -/
def mutualCycleDef : FormalDef twoPredLang PEmpty where
  rules := {pFromQRule, qFromPRule}
  nonempty := ⟨pFromQRule, Set.mem_insert _ _⟩

/-- Module `D_0 = {P ← Q}`. -/
def pModDef : FormalDef twoPredLang PEmpty where
  rules := {pFromQRule}
  nonempty := ⟨pFromQRule, Set.mem_singleton _⟩

/-- Module `D_1 = {Q ← P}`. -/
def qModDef : FormalDef twoPredLang PEmpty where
  rules := {qFromPRule}
  nonempty := ⟨qFromPRule, Set.mem_singleton _⟩

/-- Splitting `{P ← Q, Q ← P}` into two separate modules (`main.tex:325`). -/
def mutualCyclePartition : DefPartition mutualCycleDef 2 where
  modules i := match i with | ⟨0, _⟩ => pModDef | ⟨1, _⟩ => qModDef
  union_rules := by
    ext r
    simp only [Set.mem_iUnion, mutualCycleDef, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · rw [pModDef, Set.mem_singleton_iff] at hi; exact Or.inl hi
      · rw [qModDef, Set.mem_singleton_iff] at hi; exact Or.inr hi
    · rintro (rfl | rfl)
      · exact ⟨0, Set.mem_singleton _⟩
      · exact ⟨1, Set.mem_singleton _⟩
  disjoint_defs := by
    intro i j hij
    rw [Set.disjoint_left]
    intro r hri hrj
    rw [FormalDef.mem_defPreds_iff] at hri hrj
    obtain ⟨r₁, hr₁, rfl⟩ := hri
    obtain ⟨r₂, hr₂, heq⟩ := hrj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · rw [pModDef, Set.mem_singleton_iff] at hr₁
      rw [qModDef, Set.mem_singleton_iff] at hr₂
      subst hr₁; subst hr₂
      have hval : TwoPredRel.predQ = TwoPredRel.predP := eq_of_heq (Sigma.mk.inj heq).2
      cases hval
    · rw [qModDef, Set.mem_singleton_iff] at hr₁
      rw [pModDef, Set.mem_singleton_iff] at hr₂
      subst hr₁; subst hr₂
      have hval : TwoPredRel.predP = TwoPredRel.predQ := eq_of_heq (Sigma.mk.inj heq).2
      cases hval
    · exact hij rfl

/-- All-true propositional structure `(P = True, Q = True)`. -/
@[instance_reducible]
def twoPredAllTrue : twoPredLang.Structure Unit where
  funMap f _ := f.elim
  RelMap _ _ := True

/-- **Sharpness counterexample 1 (`main.tex:325`)**: Splitting mutually recursive predicates across
two modules invalidates modularization: `twoPredAllTrue` satisfies both modules `D_0 = {P ← Q}`
and `D_1 = {Q ← P}` individually, yet does NOT satisfy `D = {P ← Q, Q ← P}`. -/
theorem mutualCycle_modularization_fails :
    (∀ i : Fin 2, (mutualCyclePartition.modules i).SatisfiesDef twoPredAllTrue) ∧
      ¬ mutualCycleDef.SatisfiesDef twoPredAllTrue := by
  constructor
  · intro i
    fin_cases i
    · dsimp only [mutualCyclePartition]
      rw [FormalDef.satisfiesDef_iff]
      refine ⟨FormalDef.satisfiesFO_iff.mpr fun _ _ ↦
          (DefRule.holds_iff _ _).mpr fun _ _ ↦ by rw [RelAtom.holds_iff]; exact trivial,
        fun S' hparam hfo' n rel hpm xs _ ↦ ?_⟩
      rw [FormalDef.mem_defPreds_iff] at hpm
      obtain ⟨r, hr, hpred⟩ := hpm
      rw [pModDef, Set.mem_singleton_iff] at hr; subst hr
      cases rel with
      | predQ =>
        have hval : TwoPredRel.predP = TwoPredRel.predQ := eq_of_heq (Sigma.mk.inj hpred).2
        cases hval
      | predP =>
        have hq : S'.RelMap .predQ Fin.elim0 :=
          (hparam.relMap (by
            rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff]
            refine ⟨⟨pFromQRule, Set.mem_singleton _, ?_⟩, ?_⟩
            · rw [DefRule.mem_bodyPreds_iff]
              exact ⟨.rel ⟨0, .predQ, Fin.elim0⟩, List.mem_cons_self, by simp⟩
            · rw [FormalDef.mem_defPreds_iff]
              rintro ⟨r', hr', heq⟩
              rw [pModDef, Set.mem_singleton_iff] at hr'; subst hr'
              have hval : TwoPredRel.predP = TwoPredRel.predQ := eq_of_heq (Sigma.mk.inj heq).2
              cases hval) Fin.elim0).mp trivial
        have hr' := (DefRule.holds_iff _ S').mp
          ((FormalDef.satisfiesFO_iff.mp hfo') pFromQRule (Set.mem_singleton _)) PEmpty.elim
        have hhead := hr' (fun b hb ↦ by
          simp only [pFromQRule, List.mem_singleton] at hb; subst hb
          rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          simpa [Subsingleton.elim _ Fin.elim0] using hq)
        rw [RelAtom.holds_iff] at hhead
        dsimp only [pFromQRule] at hhead
        have hxs : xs = fun i ↦ @Term.realize twoPredLang Unit S' PEmpty PEmpty.elim
            (Fin.elim0 i) := Subsingleton.elim _ _
        rwa [hxs]
    · dsimp only [mutualCyclePartition]
      rw [FormalDef.satisfiesDef_iff]
      refine ⟨FormalDef.satisfiesFO_iff.mpr fun _ _ ↦
          (DefRule.holds_iff _ _).mpr fun _ _ ↦ by rw [RelAtom.holds_iff]; exact trivial,
        fun S' hparam hfo' n rel hpm xs _ ↦ ?_⟩
      rw [FormalDef.mem_defPreds_iff] at hpm
      obtain ⟨r, hr, hpred⟩ := hpm
      rw [qModDef, Set.mem_singleton_iff] at hr; subst hr
      cases rel with
      | predP =>
        have hval : TwoPredRel.predQ = TwoPredRel.predP := eq_of_heq (Sigma.mk.inj hpred).2
        cases hval
      | predQ =>
        have hp' : S'.RelMap .predP Fin.elim0 :=
          (hparam.relMap (by
            rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff]
            refine ⟨⟨qFromPRule, Set.mem_singleton _, ?_⟩, ?_⟩
            · rw [DefRule.mem_bodyPreds_iff]
              exact ⟨.rel ⟨0, .predP, Fin.elim0⟩, List.mem_cons_self, by simp⟩
            · rw [FormalDef.mem_defPreds_iff]
              rintro ⟨r', hr', heq⟩
              rw [qModDef, Set.mem_singleton_iff] at hr'; subst hr'
              have hval : TwoPredRel.predQ = TwoPredRel.predP := eq_of_heq (Sigma.mk.inj heq).2
              cases hval) Fin.elim0).mp trivial
        have hr' := (DefRule.holds_iff _ S').mp
          ((FormalDef.satisfiesFO_iff.mp hfo') qFromPRule (Set.mem_singleton _)) PEmpty.elim
        have hhead := hr' (fun b hb ↦ by
          simp only [qFromPRule, List.mem_singleton] at hb; subst hb
          rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          simpa [Subsingleton.elim _ Fin.elim0] using hp')
        rw [RelAtom.holds_iff] at hhead
        dsimp only [qFromPRule] at hhead
        have hxs : xs = fun i ↦ @Term.realize twoPredLang Unit S' PEmpty PEmpty.elim
            (Fin.elim0 i) := Subsingleton.elim _ _
        rwa [hxs]
  · intro hsat
    let S_false : twoPredLang.Structure Unit := {
      funMap := fun f _ ↦ f.elim
      RelMap := fun _ _ ↦ False
    }
    have hparam : mutualCycleDef.paramVocab.AgreesOn twoPredAllTrue S_false := by
      rw [SubVocab.agreesOn_iff]
      refine ⟨fun f _ _ ↦ f.elim, fun r hr _ ↦ ?_⟩
      rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
      cases r with
      | predP => exact (hr.2 (mutualCycleDef.mem_defPreds_iff.mpr
          ⟨pFromQRule, Set.mem_insert _ _, rfl⟩)).elim
      | predQ => exact (hr.2 (mutualCycleDef.mem_defPreds_iff.mpr
          ⟨qFromPRule, Set.mem_insert_of_mem _ rfl, rfl⟩)).elim
    have hfo : mutualCycleDef.SatisfiesFO S_false := by
      rw [FormalDef.satisfiesFO_iff]
      intro r hr
      rw [DefRule.holds_iff]
      intro v hbody
      rcases hr with rfl | rfl
      · have hb := hbody _ List.mem_cons_self
        rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
        exact hb.elim
      · have hb := hbody _ List.mem_cons_self
        rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
        exact hb.elim
    have hp_mem : (⟨0, TwoPredRel.predP⟩ : Σ n, twoPredLang.Relations n) ∈
        mutualCycleDef.defPreds :=
      mutualCycleDef.mem_defPreds_iff.mpr ⟨pFromQRule, Set.mem_insert _ _, rfl⟩
    exact hsat.minimal hparam hfo hp_mem (xs := Fin.elim0) trivial

/-- Countably many nullary predicates `P_k` (`k ∈ ℕ`) for the infinite-chain sharpness example. -/
inductive InfChainRel : ℕ → Type
  /-- Nullary predicate `P_k`. -/
  | pred (k : ℕ) : InfChainRel 0
  deriving DecidableEq

/-- Purely propositional language `{P_k / 0 | k ∈ ℕ}`. -/
abbrev infChainLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := InfChainRel

/-- Rule `P_k ← P_{k+1}`. -/
def infChainRule (k : ℕ) : DefRule infChainLang PEmpty where
  head := ⟨0, .pred k, Fin.elim0⟩
  body := [.rel ⟨0, .pred (k + 1), Fin.elim0⟩]

/-- Infinite definition `D_∞ = { P_k ← P_{k+1} | k ∈ ℕ }`. -/
def infChainDef : FormalDef infChainLang PEmpty where
  rules := Set.range infChainRule
  nonempty := ⟨infChainRule 0, 0, rfl⟩

/-- Even-indexed module `{ P_{2m} ← P_{2m+1} | m ∈ ℕ }`. -/
def infChainEvenDef : FormalDef infChainLang PEmpty where
  rules := {r | ∃ k, Even k ∧ r = infChainRule k}
  nonempty := ⟨infChainRule 0, 0, ⟨0, rfl⟩, rfl⟩

/-- Odd-indexed module `{ P_{2m+1} ← P_{2m+2} | m ∈ ℕ }`. -/
def infChainOddDef : FormalDef infChainLang PEmpty where
  rules := {r | ∃ k, Odd k ∧ r = infChainRule k}
  nonempty := ⟨infChainRule 1, 1, ⟨0, rfl⟩, rfl⟩

/-- Partition of `D_∞` into even-indexed and odd-indexed modules. -/
def infChainPartition : DefPartition infChainDef 2 where
  modules i := match i with | ⟨0, _⟩ => infChainEvenDef | ⟨1, _⟩ => infChainOddDef
  union_rules := by
    ext r
    simp only [Set.mem_iUnion, infChainDef, Set.mem_range]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · obtain ⟨k, _, rfl⟩ := hi; exact ⟨k, rfl⟩
      · obtain ⟨k, _, rfl⟩ := hi; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      rcases Nat.even_or_odd k with he | ho
      · exact ⟨0, k, he, rfl⟩
      · exact ⟨1, k, ho, rfl⟩
  disjoint_defs := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    rw [FormalDef.mem_defPreds_iff] at hpi hpj
    obtain ⟨r₁, hr₁, rfl⟩ := hpi
    obtain ⟨r₂, hr₂, heq⟩ := hpj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · obtain ⟨k₁, he, rfl⟩ := hr₁
      obtain ⟨k₂, ho, rfl⟩ := hr₂
      have hval : InfChainRel.pred k₂ = InfChainRel.pred k₁ := eq_of_heq (Sigma.mk.inj heq).2
      have hk : k₂ = k₁ := InfChainRel.pred.inj hval
      subst hk
      exact Nat.not_even_iff_odd.mpr ho he
    · obtain ⟨k₁, ho, rfl⟩ := hr₁
      obtain ⟨k₂, he, rfl⟩ := hr₂
      have hval : InfChainRel.pred k₂ = InfChainRel.pred k₁ := eq_of_heq (Sigma.mk.inj heq).2
      have hk : k₂ = k₁ := InfChainRel.pred.inj hval
      subst hk
      exact Nat.not_even_iff_odd.mpr ho he
    · exact hij rfl

/-- All-true structure `(∀ k, P_k = True)` on `infChainLang`. -/
@[instance_reducible]
def infChainAllTrue : infChainLang.Structure Unit where
  funMap f _ := f.elim
  RelMap _ _ := True

/-- **Sharpness counterexample 2 (`main.tex:325–326`)**: For infinite definitions, predicate-level
cross-module acyclicity (`AcyclicCrossModulePredDep`) alone does NOT suffice for modularization:
`infChainPartition` satisfies `AcyclicCrossModulePredDep` (its predicate dependency graph is
completely acyclic) yet `infChainAllTrue` satisfies both modules while failing `infChainDef`. -/
theorem infChain_crossModulePredAcyclic_not_sufficient :
    infChainPartition.AcyclicCrossModulePredDep ∧
      (∀ i : Fin 2, (infChainPartition.modules i).SatisfiesDef infChainAllTrue) ∧
      ¬ infChainDef.SatisfiesDef infChainAllTrue := by
  have hedge_lt : ∀ p q, infChainDef.DepEdge p q →
      ∃ k, p = ⟨0, InfChainRel.pred (k + 1)⟩ ∧ q = ⟨0, InfChainRel.pred k⟩ := by
    intro p q he
    rw [FormalDef.depEdge_iff] at he
    obtain ⟨r, ⟨k, rfl⟩, rfl, hbp⟩ := he
    rw [DefRule.mem_bodyPreds_iff] at hbp
    obtain ⟨b, hb, hbm⟩ := hbp
    simp only [infChainRule, List.mem_singleton] at hb; subst hb
    rw [BodyAtom.predSyms_rel, Set.mem_singleton_iff] at hbm
    exact ⟨k, hbm, rfl⟩
  have htrans_lt : ∀ k₁ k₂,
      Relation.TransGen infChainDef.DepEdge
        ⟨0, InfChainRel.pred k₁⟩ ⟨0, InfChainRel.pred k₂⟩ → k₂ < k₁ := by
    intro k₁ k₂ h
    have hgen : ∀ p q, Relation.TransGen infChainDef.DepEdge p q →
        ∀ a b, p = ⟨0, InfChainRel.pred a⟩ → q = ⟨0, InfChainRel.pred b⟩ → b < a := by
      intro p q ht
      induction ht with
      | @single y he =>
        intro a b ha hb
        obtain ⟨k, hp, hq⟩ := hedge_lt _ _ he
        have ha' : a = k + 1 := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj (ha.symm.trans hp)).2)
        have hb' : b = k := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj (hb.symm.trans hq)).2)
        omega
      | @tail y z _ hlast ih =>
        intro a b ha hb
        obtain ⟨k, hy, hz⟩ := hedge_lt _ _ hlast
        have hb' : b = k := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj (hb.symm.trans hz)).2)
        have hlt := ih a (k + 1) ha hy
        omega
    exact hgen _ _ h k₁ k₂ rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [DefPartition.acyclicCrossModulePredDep_iff]
    intro p q hpq hqp _ _ _ _
    cases p with
    | mk n₁ r₁ =>
      cases r₁ with
      | pred k₁ =>
        cases q with
        | mk n₂ r₂ =>
          cases r₂ with
          | pred k₂ =>
            have h1 := htrans_lt k₁ k₂ hpq
            have h2 := htrans_lt k₂ k₁ hqp
            omega
  · intro i
    fin_cases i
    · dsimp only [infChainPartition]
      rw [FormalDef.satisfiesDef_iff]
      refine ⟨FormalDef.satisfiesFO_iff.mpr fun _ _ ↦
          (DefRule.holds_iff _ _).mpr fun _ _ ↦ by rw [RelAtom.holds_iff]; exact trivial,
        fun S' hparam hfo' n p hpm xs _ ↦ ?_⟩
      rw [FormalDef.mem_defPreds_iff] at hpm
      obtain ⟨r, ⟨k, hk_even, rfl⟩, hpred⟩ := hpm
      cases p with
      | pred m =>
        have hmk : k = m := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj hpred).2)
        subst hmk
        have hsucc_mem :
            infChainEvenDef.paramVocab.relMem (n := 0) (InfChainRel.pred (k + 1)) := by
          rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff]
          refine ⟨⟨infChainRule k, ⟨k, hk_even, rfl⟩, ?_⟩, ?_⟩
          · rw [DefRule.mem_bodyPreds_iff]
            exact ⟨.rel ⟨0, .pred (k + 1), Fin.elim0⟩, List.mem_cons_self, by simp⟩
          · rw [FormalDef.mem_defPreds_iff]
            rintro ⟨r', ⟨j, hj_even, rfl⟩, heq⟩
            have hjk : j = k + 1 := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj heq).2)
            subst hjk
            exact Nat.not_even_iff_odd.mpr (Even.add_one hk_even) hj_even
        have hbody : S'.RelMap (.pred (k + 1)) Fin.elim0 :=
          (hparam.relMap hsucc_mem Fin.elim0).mp trivial
        have hr' := (DefRule.holds_iff _ S').mp
          ((FormalDef.satisfiesFO_iff.mp hfo') (infChainRule k) ⟨k, hk_even, rfl⟩) PEmpty.elim
        have hhead := hr' (fun b hb ↦ by
          simp only [infChainRule, List.mem_singleton] at hb; subst hb
          rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          simpa [Subsingleton.elim _ Fin.elim0] using hbody)
        rw [RelAtom.holds_iff] at hhead
        dsimp only [infChainRule] at hhead
        have hxs : xs = fun i ↦ @Term.realize infChainLang Unit S' PEmpty PEmpty.elim
            (Fin.elim0 i) := Subsingleton.elim _ _
        rwa [hxs]
    · dsimp only [infChainPartition]
      rw [FormalDef.satisfiesDef_iff]
      refine ⟨FormalDef.satisfiesFO_iff.mpr fun _ _ ↦
          (DefRule.holds_iff _ _).mpr fun _ _ ↦ by rw [RelAtom.holds_iff]; exact trivial,
        fun S' hparam hfo' n p hpm xs _ ↦ ?_⟩
      rw [FormalDef.mem_defPreds_iff] at hpm
      obtain ⟨r, ⟨k, hk_odd, rfl⟩, hpred⟩ := hpm
      cases p with
      | pred m =>
        have hmk : k = m := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj hpred).2)
        subst hmk
        have hsucc_mem :
            infChainOddDef.paramVocab.relMem (n := 0) (InfChainRel.pred (k + 1)) := by
          rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff]
          refine ⟨⟨infChainRule k, ⟨k, hk_odd, rfl⟩, ?_⟩, ?_⟩
          · rw [DefRule.mem_bodyPreds_iff]
            exact ⟨.rel ⟨0, .pred (k + 1), Fin.elim0⟩, List.mem_cons_self, by simp⟩
          · rw [FormalDef.mem_defPreds_iff]
            rintro ⟨r', ⟨j, hj_odd, rfl⟩, heq⟩
            have hjk : j = k + 1 := InfChainRel.pred.inj (eq_of_heq (Sigma.mk.inj heq).2)
            subst hjk
            exact Nat.not_even_iff_odd.mpr hj_odd (Odd.add_one hk_odd)
        have hbody : S'.RelMap (.pred (k + 1)) Fin.elim0 :=
          (hparam.relMap hsucc_mem Fin.elim0).mp trivial
        have hr' := (DefRule.holds_iff _ S').mp
          ((FormalDef.satisfiesFO_iff.mp hfo') (infChainRule k) ⟨k, hk_odd, rfl⟩) PEmpty.elim
        have hhead := hr' (fun b hb ↦ by
          simp only [infChainRule, List.mem_singleton] at hb; subst hb
          rw [BodyAtom.holds_rel, RelAtom.holds_iff]
          simpa [Subsingleton.elim _ Fin.elim0] using hbody)
        rw [RelAtom.holds_iff] at hhead
        dsimp only [infChainRule] at hhead
        have hxs : xs = fun i ↦ @Term.realize infChainLang Unit S' PEmpty PEmpty.elim
            (Fin.elim0 i) := Subsingleton.elim _ _
        rwa [hxs]
  · intro hsat
    let S_false : infChainLang.Structure Unit := {
      funMap := fun f _ ↦ f.elim
      RelMap := fun _ _ ↦ False
    }
    have hparam : infChainDef.paramVocab.AgreesOn infChainAllTrue S_false := by
      rw [SubVocab.agreesOn_iff]
      refine ⟨fun f _ _ ↦ f.elim, fun r hr _ ↦ ?_⟩
      rw [FormalDef.paramVocab_relMem, FormalDef.mem_paramRels_iff] at hr
      cases r with
      | pred k =>
        exact (hr.2 (infChainDef.mem_defPreds_iff.mpr ⟨infChainRule k, ⟨k, rfl⟩, rfl⟩)).elim
    have hfo : infChainDef.SatisfiesFO S_false := by
      rw [FormalDef.satisfiesFO_iff]
      intro r hr
      rcases hr with ⟨k, rfl⟩
      rw [DefRule.holds_iff]
      intro v hbody
      have hb := hbody _ List.mem_cons_self
      rw [BodyAtom.holds_rel, RelAtom.holds_iff] at hb
      exact hb.elim
    have h0_mem : (⟨0, InfChainRel.pred 0⟩ : Σ n, infChainLang.Relations n) ∈
        infChainDef.defPreds :=
      infChainDef.mem_defPreds_iff.mpr ⟨infChainRule 0, ⟨0, rfl⟩, rfl⟩
    exact hsat.minimal hparam hfo h0_mem (xs := Fin.elim0) trivial

end Papers.arxiv_2304_13430
