module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00060.Semantics
import Mathlib.Tactic.FinCases

/-!
# Chapter 2 Non-Derivability Theorems and Quantifier Distributivity Countermodels

This module establishes all non-derivability claims from Chapter 2 of Harald Ruess and
Natarajan Shankar, *Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`,
`main.tex:435-440, 490-493, 536-549`) via finite Kripke countermodels and `KripkeModel.soundness`.

## Main definitions

- `Papers.arxiv_2304_00060.TwoSort`, `Papers.arxiv_2304_00060.TestRel`,
  `Papers.arxiv_2304_00060.testSig`: multi-sorted signature for Chapter 2 countermodels.

## Main results

- `not_derivable_attest_elim` (`main.tex:437`): `(K ▷ p) ⊬ p`.
- `not_derivable_attest_comm` (`main.tex:440`): `(K ▷ (L ▷ p)) ⊬ (L ▷ (K ▷ p))` for `K ≠ L`.
- `not_derivable_attest_or_rev` (`main.tex:490`): `(K ▷ (p ∨ q)) ⊬ ((K ▷ p) ∨ (K ▷ q))`.
- `not_derivable_attest_ex_imp`, `not_derivable_all_attest_imp`, `attest_ex_implies_attest_or`
  (`main.tex:492-493`): countermodels to the two converse quantifier distributivity directions
  and structural collapse of forward existential distributivity onto disjunction distributivity.
- `not_derivable_imp_know` (`main.tex:540`): `p ⊬ KB_Q(p)`.
- `not_derivable_attest_imp_know` (`main.tex:541`): `(K ▷ p) ⊬ KB_{K}(p)`.
- `not_derivable_know_comm` (`main.tex:542`): `KB_{Q₁}(KB_{Q₂}(p)) ⊬ KB_{Q₂}(KB_{Q₁}(p))` for
  incomparable `Q₁, Q₂`.
- `not_derivable_know_attest_comm` (`main.tex:546-548`): `KB_Q(K ▷ p) ⊬ K ▷ KB_Q(p)`.
-/

public section

namespace Papers.arxiv_2304_00060

universe u

/-- Standard two-sort type (`principal` and `elem`) for Chapter 2 non-derivability models. -/
inductive TwoSort : Type where
  /-- Principal sort. -/
  | principal : TwoSort
  /-- Individual object sort. -/
  | elem : TwoSort
  deriving DecidableEq

/-- Relation symbols for the Chapter 2 test signature. -/
inductive TestRel : (n : ℕ) → (Fin n → TwoSort) → Type where
  /-- Nullary atomic proposition `p`. -/
  | propP : TestRel 0 Fin.elim0
  /-- Nullary atomic proposition `q`. -/
  | propQ : TestRel 0 Fin.elim0
  /-- Unary predicate `P(x)` over sort `elem`. -/
  | pred : TestRel 1 (fun _ ↦ TwoSort.elem)

/-- Multi-sorted test signature parameterized by a type `P` of principal constants. -/
@[expose]
def testSig (P : Type) : Signature.{0} where
  SortId := TwoSort
  principalSort := TwoSort.principal
  Const
    | .principal => P
    | .elem => Unit
  Func _ _ _ := PEmpty
  Rel := TestRel

/-- Principal constant term in `testSig P`. -/
@[expose]
def testPrincipal {P : Type} {ctx : List TwoSort} (K : P) : PrincipalTerm (testSig P) ctx :=
  .const (s := (testSig P).principalSort) K

/-- Atomic formula `p` in `testSig P`. -/
@[expose]
def testP {P : Type} {ctx : List TwoSort} : Formula (testSig P) ctx :=
  .rel TestRel.propP (fun i ↦ Fin.elim0 i)

/-- Atomic formula `q` in `testSig P`. -/
@[expose]
def testQ {P : Type} {ctx : List TwoSort} : Formula (testSig P) ctx :=
  .rel TestRel.propQ (fun i ↦ Fin.elim0 i)

/-- Atomic unary predicate `pred(v)` applied to the bound variable `Var.zero` of sort `elem`. -/
@[expose]
def testPred0 {P : Type} {ctx : List TwoSort} : Formula (testSig P) (TwoSort.elem :: ctx) :=
  .rel TestRel.pred (fun _ ↦ .var .zero)

/-- Helper constructor for constant-domain Kripke models over `testSig P` with trivial
`knowRel` (universal) and element domain `E`. -/
private abbrev mkConstTestModel {P W E : Type} (e₀ : E)
    (le : W → W → Prop) (le_refl : ∀ w, le w w) (le_trans : ∀ {w u v}, le w u → le u v → le w v)
    (propP propQ : W → Prop) (pred : W → E → Prop)
    (propP_mono : ∀ {w v}, le w v → propP w → propP v)
    (propQ_mono : ∀ {w v}, le w v → propQ w → propQ v)
    (pred_mono : ∀ {w v e}, le w v → pred w e → pred v e)
    (attestWorlds : P → Set W) : KripkeModel.{0, 0} (testSig P) where
  World := W
  le := le
  le_refl := le_refl
  le_trans := le_trans
  Dom
    | .principal => P
    | .elem => E
  ExistsAt _ _ _ := True
  existsAt_mono _ _ := trivial
  constInterp {s} c := match s, c with
    | .principal, k => k
    | .elem, _ => e₀
  const_existsAt _ {_} _ := trivial
  funcInterp f := nomatch f
  func_existsAt _ {_ _ _} f _ _ := nomatch f
  relInterp w {_ _} r ds := match r with
    | .propP => propP w
    | .propQ => propQ w
    | .pred => pred w (ds 0)
  rel_mono := by
    intro w v _ _ r ds hwv hr
    cases r with
    | propP => exact propP_mono hwv hr
    | propQ => exact propQ_mono hwv hr
    | pred => exact pred_mono hwv hr
  attestWorlds := attestWorlds
  knowRel _ _ _ := True
  knowRel_of_le _ := trivial
  knowRel_trans _ _ := trivial
  knowRel_anti _ h := h
  existsAt_of_knowRel _ _ := trivial

/-- Non-validity of attestation (`main.tex:437`): `(K ▷ p) ⊬ p` for every principal `K`. -/
theorem not_derivable_attest_elim {P : Type} (K : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.attest (testPrincipal K) testP) testP) := by
  intro hd
  let M := mkConstTestModel (P := P) (W := Unit) (E := Unit) ()
    (fun _ _ ↦ True) (fun _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun _ ↦ False) (fun _ ↦ False) (fun _ _ ↦ False)
    (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ ∅)
  have hval := M.soundness hd () M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  exact hval () trivial (fun _ _ hv ↦ False.elim hv)

/-- Non-commutativity of attestation (`main.tex:440`): for distinct principals `K ≠ L`,
`(K ▷ (L ▷ p)) ⊬ (L ▷ (K ▷ p))`, proved via a 3-world Kripke chain `0 ≤ 1 ≤ 2`. -/
theorem not_derivable_attest_comm {P : Type} {K L : P} (hne : K ≠ L) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.attest (testPrincipal K) (.attest (testPrincipal L) testP))
              (.attest (testPrincipal L) (.attest (testPrincipal K) testP))) := by
  classical
  intro hd
  let M := mkConstTestModel (P := P) (W := Fin 3) (E := Unit) ()
    (fun w v ↦ w ≤ v) (fun _ ↦ le_rfl) (fun h1 h2 ↦ le_trans h1 h2)
    (fun _ ↦ False) (fun _ ↦ False) (fun _ _ ↦ False)
    (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
    (fun p ↦ if p = K then {2} else if p = L then {1} else ∅)
  have hEval : ∀ k : P, M.evalTerm M.envNil (testPrincipal k) = k := fun _ ↦ rfl
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat 0 M.envNil (.attest (testPrincipal K) (.attest (testPrincipal L) testP)) := by
    intro v _ hv u hvu hu
    rw [hEval] at hv hu
    have hv' : v = 2 := by simpa [M, mkConstTestModel] using hv
    have hu' : u = 1 := by simpa [M, mkConstTestModel, hne.symm] using hu
    subst hv'; subst hu'
    exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) hvu)
  have hrhs := hval 0 le_rfl hlhs
  have hL : (1 : Fin 3) ∈ M.attestWorlds (M.evalTerm M.envNil (testPrincipal L)) := by
    rw [hEval]; simp [M, mkConstTestModel, hne.symm]
  have hK : (2 : Fin 3) ∈ M.attestWorlds (M.evalTerm M.envNil (testPrincipal K)) := by
    rw [hEval]; simp [M, mkConstTestModel]
  exact hrhs 1 (by decide : (0 : Fin 3) ≤ 1) hL 2 (by decide : (1 : Fin 3) ≤ 2) hK

/-- Sharpness of disjunction distributivity (`main.tex:490`): `(K ▷ (p ∨ q)) ⊬ ((K ▷ p) ∨ (K ▷ q))`,
proved via a 3-world V-shaped Kripke frame `0 ≤ 1, 0 ≤ 2`. -/
theorem not_derivable_attest_or_rev {P : Type} (K : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.attest (testPrincipal K) (.or testP testQ))
              (.or (.attest (testPrincipal K) testP) (.attest (testPrincipal K) testQ))) := by
  intro hd
  let M := mkConstTestModel (P := P) (W := Fin 3) (E := Unit) ()
    (fun w v ↦ w = v ∨ w = 0) (fun _ ↦ Or.inl rfl)
    (fun h1 h2 ↦ h1.elim (· ▸ h2) (fun h ↦ Or.inr h))
    (fun w ↦ w = 1) (fun w ↦ w = 2) (fun _ _ ↦ False)
    (fun hwv h ↦ hwv.elim (· ▸ h) (fun h0 ↦ absurd (h0.symm.trans h) (by decide)))
    (fun hwv h ↦ hwv.elim (· ▸ h) (fun h0 ↦ absurd (h0.symm.trans h) (by decide)))
    (fun _ h ↦ h) (fun _ ↦ {1, 2})
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat 0 M.envNil (.attest (testPrincipal K) (.or testP testQ)) := by
    intro v _ hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hval 0 (Or.inl rfl) hlhs with hp | hq
  · have h2 : (2 : Fin 3) = 1 := hp 2 (Or.inr rfl) (Or.inr rfl)
    exact absurd h2 (by decide)
  · have h1 : (1 : Fin 3) = 2 := hq 1 (Or.inr rfl) (Or.inl rfl)
    exact absurd h1 (by decide)

/-- Counterexample to the forward existential distributivity direction of `main.tex:492-493`:
`(K ▷ (∃ x : elem) P(x)) ⊬ ((∃ x : elem) (K ▷ P(x)))`, refuted even by a 3-world constant-domain
(`Fin 2`) Kripke model. -/
theorem not_derivable_attest_ex_imp {P : Type} (K : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.attest (testPrincipal K) (.ex TwoSort.elem testPred0))
              (.ex TwoSort.elem (.attest (testPrincipal K) testPred0))) := by
  intro hd
  let M := mkConstTestModel (P := P) (W := Fin 3) (E := Fin 2) (0 : Fin 2)
    (fun w v ↦ w = v ∨ w = 0) (fun _ ↦ Or.inl rfl)
    (fun h1 h2 ↦ h1.elim (· ▸ h2) (fun h ↦ Or.inr h))
    (fun _ ↦ False) (fun _ ↦ False) (fun w e ↦ (w = 1 ∧ e = 0) ∨ (w = 2 ∧ e = 1))
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun hwv hr ↦ hwv.elim (· ▸ hr) (fun h0 ↦ by
      rcases hr with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd (h0.symm.trans h1) (by decide)
      · exact absurd (h0.symm.trans h2) (by decide)))
    (fun _ ↦ {1, 2})
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat 0 M.envNil (.attest (testPrincipal K) (.ex TwoSort.elem testPred0)) := by
    intro v _ hv
    rcases hv with rfl | rfl
    · exact ⟨0, trivial, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, trivial, Or.inr ⟨rfl, rfl⟩⟩
  rcases hval 0 (Or.inl rfl) hlhs with ⟨d, _, hdAtt⟩
  fin_cases d
  · rcases hdAtt 2 (Or.inr rfl) (Or.inr rfl) with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by decide : (2 : Fin 3) ≠ 1)
    · exact absurd h (by decide : (0 : Fin 2) ≠ 1)
  · rcases hdAtt 1 (Or.inr rfl) (Or.inl rfl) with ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by decide : (1 : Fin 2) ≠ 0)
    · exact absurd h (by decide : (1 : Fin 3) ≠ 2)

/-- Counterexample to the backward universal distributivity direction of `main.tex:492-493`:
`((∀ x : elem) (K ▷ P(x))) ⊬ (K ▷ (∀ x : elem) P(x))` in pure first-order intuitionistic lax logic,
refuted by a 3-world varying-domain Kripke chain `0 ≤ 1 ≤ 2`. (Contrast with
`KripkeModel.constDom_all_attest_imp_valid`, which shows this direction holds on constant-domain
frames.) -/
theorem not_derivable_all_attest_imp {P : Type} (K : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.all TwoSort.elem (.attest (testPrincipal K) testPred0))
              (.attest (testPrincipal K) (.all TwoSort.elem testPred0))) := by
  intro hd
  let M : KripkeModel.{0, 0} (testSig P) := {
    World := Fin 3
    le := fun w v ↦ w ≤ v
    le_refl := fun _ ↦ le_rfl
    le_trans := fun h1 h2 ↦ le_trans h1 h2
    Dom := fun s ↦ match s with | .principal => P | .elem => Fin 2
    ExistsAt := fun w s d ↦ match s, d with
      | .principal, _ => True
      | .elem, x => x = 0 ∨ w = 2
    existsAt_mono := by
      intro w v s d hwv hd
      cases s with
      | principal => trivial
      | elem =>
        rcases hd with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm (Fin.le_last v) hwv)
    constInterp := fun {s} c ↦ match s, c with | .principal, k => k | .elem, _ => (0 : Fin 2)
    const_existsAt := fun _ {s} _ ↦ by
      cases s with
      | principal => trivial
      | elem => exact Or.inl rfl
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun _ {_ _} r ds ↦ match r with
      | .propP | .propQ => False
      | .pred => ds 0 = 0
    rel_mono := fun _ _ _ h ↦ h
    attestWorlds := fun _ ↦ {1}
    knowRel := fun _ w v ↦ w ≤ v
    knowRel_of_le := fun h ↦ h
    knowRel_trans := fun h1 h2 ↦ le_trans h1 h2
    knowRel_anti := fun _ h ↦ h
    existsAt_of_knowRel := by
      intro _ w v s d hwv hd
      cases s with
      | principal => trivial
      | elem =>
        rcases hd with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm (Fin.le_last v) hwv)
  }
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat 0 M.envNil (.all TwoSort.elem (.attest (testPrincipal K) testPred0)) := by
    intro v _ d hd u hvu hu
    have hu1 : u = 1 := hu
    subst hu1
    rcases hd with rfl | h2
    · rfl
    · subst h2
      exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) hvu)
  have hrhs := hval 0 le_rfl hlhs
  have h1 : (1 : Fin 3) ∈ M.attestWorlds (M.evalTerm M.envNil (testPrincipal K)) := rfl
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have hfalse : (1 : Fin 2) = 0 := hrhs 1 h01 h1 2 h12 1 (Or.inr rfl)
  exact absurd hfalse (by decide)

/-- Structural explanation of the `main.tex:492-493` existential-distributivity obstruction:
over any signature with a sort `s` carrying two constants `c₀, c₁` and an equality relation
`eqRel` with reflexivity and decidability against `c₀`, assuming forward existential
distributivity `(k ▷ ∃ x, Φ(x)) ⇒ ∃ x, (k ▷ Φ(x))` entails
`(k ▷ (A ∨ B)) ⇒ (k ▷ A) ∨ (k ▷ B)`. -/
theorem attest_ex_implies_attest_or {sig : Signature.{u}} {ctx : List sig.SortId}
    (s : sig.SortId) (eqRel : sig.Rel 2 (fun _ : Fin 2 ↦ s))
    (c₀ c₁ : Term sig ctx s) (k : PrincipalTerm sig ctx)
    (A B : Formula sig ctx)
    (eqRefl0 : Deriv sig [] (.rel eqRel (fun _ ↦ c₀)))
    (eqNeq01 : Deriv sig [] (Formula.neg (.rel eqRel (Fin.cons c₁ (fun _ ↦ c₀)))))
    (eqDec : Deriv sig [] (.all s
      (.or (.rel eqRel (Fin.cons (.var .zero) (fun _ ↦ Term.shift s c₀)))
           (Formula.neg (.rel eqRel (Fin.cons (.var .zero) (fun _ ↦ Term.shift s c₀)))))))
    (hExDist : ∀ (φ : Formula sig (s :: ctx)),
      Deriv sig [] (.imp (.attest k (.ex s φ)) (.ex s (.attest (Term.shift s k) φ)))) :
    Deriv sig [] (.imp (.attest k (.or A B)) (.or (.attest k A) (.attest k B))) := by
  let eq0 : Formula sig (s :: ctx) :=
    .rel eqRel (Fin.cons (.var .zero) (fun _ ↦ Term.shift s c₀))
  let Φ : Formula sig (s :: ctx) :=
    .or (.and eq0 (Formula.shift s A)) (.and (Formula.neg eq0) (Formula.shift s B))
  have hAB_ex : Deriv sig [] (.imp (.or A B) (.ex s Φ)) := by
    refine Deriv.impR (Deriv.orL List.mem_cons_self ?_ ?_)
    · refine Deriv.exR c₀ ?_
      have h0 : Formula.subst0 Φ c₀ =
          .or (.and (.rel eqRel (fun _ ↦ c₀)) A)
              (.and (Formula.neg (.rel eqRel (fun _ ↦ c₀))) B) := by
        have heq0 : Formula.subst0 eq0 c₀ = .rel eqRel (fun _ ↦ c₀) := by
          simp only [eq0, Formula.subst0_rel]
          congr 1; funext i; fin_cases i
          · rfl
          · exact Term.subst0_shift c₀ c₀
        change Formula.or
          (.and (Formula.subst0 eq0 c₀) (Formula.subst0 (Formula.shift s A) c₀))
          (.and (Formula.neg (Formula.subst0 eq0 c₀)) (Formula.subst0 (Formula.shift s B) c₀)) = _
        rw [heq0, Formula.subst0_shift, Formula.subst0_shift]
      rw [h0]
      exact Deriv.orR1 (Deriv.andR (eqRefl0.weaken (fun _ h ↦ absurd h List.not_mem_nil))
        (Deriv.id A List.mem_cons_self))
    · refine Deriv.exR c₁ ?_
      have h1 : Formula.subst0 Φ c₁ =
          .or (.and (.rel eqRel (Fin.cons c₁ (fun _ ↦ c₀))) A)
              (.and (Formula.neg (.rel eqRel (Fin.cons c₁ (fun _ ↦ c₀)))) B) := by
        have heq1 : Formula.subst0 eq0 c₁ = .rel eqRel (Fin.cons c₁ (fun _ ↦ c₀)) := by
          simp only [eq0, Formula.subst0_rel]
          congr 1; funext i; fin_cases i
          · rfl
          · exact Term.subst0_shift c₀ c₁
        change Formula.or
          (.and (Formula.subst0 eq0 c₁) (Formula.subst0 (Formula.shift s A) c₁))
          (.and (Formula.neg (Formula.subst0 eq0 c₁)) (Formula.subst0 (Formula.shift s B) c₁)) = _
        rw [heq1, Formula.subst0_shift, Formula.subst0_shift]
      rw [h1]
      exact Deriv.orR2 (Deriv.andR (eqNeq01.weaken (fun _ h ↦ absurd h List.not_mem_nil))
        (Deriv.id B List.mem_cons_self))
  have h1 : Deriv sig [] (.imp (.attest k (.or A B)) (.attest k (.ex s Φ))) :=
    Deriv.mp (attest_map k (.or A B) (.ex s Φ)) hAB_ex
  have h2 : Deriv sig [] (.imp (.attest k (.ex s Φ)) (.ex s (.attest (Term.shift s k) Φ))) :=
    hExDist Φ
  have h3 : Deriv sig []
      (.imp (.ex s (.attest (Term.shift s k) Φ)) (.or (.attest k A) (.attest k B))) := by
    refine Deriv.impR (Deriv.exL List.mem_cons_self ?_)
    have hdecShift : Deriv sig (Formula.attest (Term.shift s k) Φ ::
        List.map (Formula.shift s) [.ex s (.attest (Term.shift s k) Φ)])
        (.or eq0 (Formula.neg eq0)) := by
      have hdecInst := Deriv.allE (.var .zero) (eqDec.shift s)
      have hsub := Formula.subst0_rename_lift_shift (.or eq0 (Formula.neg eq0))
      rw [← hsub]
      exact hdecInst.weaken (fun _ h ↦ absurd h List.not_mem_nil)
    refine Deriv.cut_same hdecShift (Deriv.orL List.mem_cons_self ?_ ?_)
    · refine Deriv.orR1 (Deriv.attestL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)) (Deriv.orL List.mem_cons_self ?_ ?_))
      · exact Deriv.andL List.mem_cons_self
          (Deriv.attestR (Deriv.id (Formula.shift s A)
            (List.mem_cons_of_mem _ List.mem_cons_self)))
      · refine Deriv.andL List.mem_cons_self
          (Deriv.impL List.mem_cons_self ?_ (Deriv.botL List.mem_cons_self))
        exact Deriv.id eq0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · refine Deriv.orR2 (Deriv.attestL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)) (Deriv.orL List.mem_cons_self ?_ ?_))
      · refine Deriv.andL List.mem_cons_self
          (Deriv.impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (Deriv.id eq0 List.mem_cons_self) (Deriv.botL List.mem_cons_self))
      · exact Deriv.andL List.mem_cons_self
          (Deriv.attestR (Deriv.id (Formula.shift s B)
            (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine Deriv.impR ?_
  have ha : Deriv sig [.attest k (.or A B)] (.attest k (.ex s Φ)) :=
    Deriv.mp (h1.weaken (fun _ h ↦ absurd h List.not_mem_nil)) (Deriv.id _ List.mem_cons_self)
  have hb : Deriv sig [.attest k (.or A B)] (.ex s (.attest (Term.shift s k) Φ)) :=
    Deriv.mp (h2.weaken (fun _ h ↦ absurd h List.not_mem_nil)) ha
  exact Deriv.mp (h3.weaken (fun _ h ↦ absurd h List.not_mem_nil)) hb

/-- Non-omniscience of joint knowledge (`main.tex:540`): `p ⊬ KB_Q(p)` for every coalition `Q`. -/
theorem not_derivable_imp_know {P : Type} (Q : Set (PrincipalTerm (testSig P) [])) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp testP (.know Q testP)) := by
  intro hd
  let M := mkConstTestModel (P := P) (W := Fin 2) (E := Unit) ()
    (fun w v ↦ w = v) (fun _ ↦ rfl) (fun h1 h2 ↦ h1.trans h2)
    (fun w ↦ w = 0) (fun _ ↦ False) (fun _ _ ↦ False)
    (fun hwv h ↦ hwv ▸ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ Set.univ)
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have h10 : (1 : Fin 2) = 0 := hval 0 rfl rfl 1 trivial
  exact absurd h10 (by decide)

/-- Attestation does not imply knowledge (`main.tex:541`): `(K ▷ p) ⊬ KB_{K}(p)`. -/
theorem not_derivable_attest_imp_know {P : Type} (K : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.attest (testPrincipal K) testP) (.know {testPrincipal K} testP)) := by
  intro hd
  have hcontra : Deriv (testSig P) ([] : List (Sentence (testSig P)))
      (.imp (.attest (testPrincipal K) testP) testP) := by
    refine Deriv.impR ?_
    have hk : Deriv (testSig P) [.attest (testPrincipal K) testP]
        (.know {testPrincipal K} testP) :=
      Deriv.mp (hd.weaken (fun _ h ↦ absurd h List.not_mem_nil)) (Deriv.id _ List.mem_cons_self)
    exact Deriv.mp ((know_elim {testPrincipal K} testP).weaken
      (fun _ h ↦ absurd h List.not_mem_nil)) hk
  exact not_derivable_attest_elim K hcontra

/-- Non-commutativity of joint knowledge (`main.tex:542`): for any incomparable sets of principal
constants `Q₁, Q₂` (`∃ a ∈ Q₁, a ∉ Q₂` and `∃ b ∈ Q₂, b ∉ Q₁`),
`KB_{Q₁}(KB_{Q₂}(p)) ⊬ KB_{Q₂}(KB_{Q₁}(p))`, proved via a 3-world epistemic Kripke model.
(Sharp converse to `know_comm_of_subset` and `know_comm_of_superset`.) -/
theorem not_derivable_know_comm {P : Type} {Q₁ Q₂ : Set P}
    (ha : ∃ a ∈ Q₁, a ∉ Q₂) (hb : ∃ b ∈ Q₂, b ∉ Q₁) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.know (testPrincipal '' Q₁) (.know (testPrincipal '' Q₂) testP))
              (.know (testPrincipal '' Q₂) (.know (testPrincipal '' Q₁) testP))) := by
  classical
  intro hd
  rcases ha with ⟨a, ha₁, ha₂⟩
  rcases hb with ⟨b, hb₂, hb₁⟩
  have hab : a ≠ b := fun h ↦ ha₂ (h ▸ hb₂)
  let edgeA : Fin 3 → Fin 3 → Prop := fun w v ↦ w = v ∨ (w = 1 ∧ v = 2)
  let edgeB : Fin 3 → Fin 3 → Prop := fun w v ↦ w = v ∨ (w = 0 ∧ v = 1)
  let baseRel : P → Fin 3 → Fin 3 → Prop := fun p w v ↦
    if p = a then edgeA w v else if p = b then edgeB w v else True
  let M : KripkeModel.{0, 0} (testSig P) := {
    World := Fin 3
    le := fun w v ↦ w = v
    le_refl := fun _ ↦ rfl
    le_trans := fun h1 h2 ↦ h1.trans h2
    Dom := fun s ↦ match s with | .principal => P | .elem => Unit
    ExistsAt := fun _ _ _ ↦ True
    existsAt_mono := fun _ _ ↦ trivial
    constInterp := fun {s} c ↦ match s, c with | .principal, k => k | .elem, u => u
    const_existsAt := fun _ {_} _ ↦ trivial
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun w {_ _} r _ ↦ match r with | .propP => w ≠ 2 | .propQ | .pred => False
    rel_mono := fun _ _ hwv h ↦ hwv ▸ h
    attestWorlds := fun _ ↦ Set.univ
    knowRel := fun Q w v ↦ ∀ p ∈ Q, baseRel p w v
    knowRel_of_le := by
      intro Q w v hwv p _
      subst hwv
      simp only [baseRel, edgeA, edgeB]
      split_ifs <;> simp
    knowRel_trans := by
      intro Q w u v h1 h2 p hp
      have hp1 := h1 p hp
      have hp2 := h2 p hp
      simp only [baseRel, edgeA, edgeB] at hp1 hp2 ⊢
      split_ifs at hp1 hp2 ⊢
      · rcases hp1 with rfl | ⟨rfl, rfl⟩
        · exact hp2
        · rcases hp2 with rfl | ⟨h, _⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd h (by decide : (2 : Fin 3) ≠ 1)
      · rcases hp1 with rfl | ⟨rfl, rfl⟩
        · exact hp2
        · rcases hp2 with rfl | ⟨h, _⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd h (by decide : (1 : Fin 3) ≠ 0)
    knowRel_anti := fun hsub h p hp ↦ h p (hsub hp)
    existsAt_of_knowRel := fun _ _ ↦ trivial
  }
  have hImg : ∀ (S : Set P),
      M.evalTerm M.envNil '' (testPrincipal '' S) = S := by
    intro S
    ext (p : P)
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact hk
    · intro hp
      exact ⟨testPrincipal p, ⟨p, hp, rfl⟩, rfl⟩
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat 0 M.envNil
      (.know (testPrincipal '' Q₁) (.know (testPrincipal '' Q₂) testP)) := by
    intro v hv u hu
    rw [hImg] at hv hu
    have hva := hv a ha₁
    simp only [baseRel, edgeA, ite_true] at hva
    rcases hva with rfl | ⟨h0, _⟩
    · have hub := hu b hb₂
      simp only [baseRel, edgeB, hab.symm, ite_false, ite_true] at hub
      rcases hub with rfl | ⟨_, rfl⟩
      · exact (by decide : (0 : Fin 3) ≠ 2)
      · exact (by decide : (1 : Fin 3) ≠ 2)
    · exact absurd h0 (by decide : (0 : Fin 3) ≠ 1)
  have hrhs := hval 0 rfl hlhs
  have h01 : M.knowRel (M.evalTerm M.envNil '' (testPrincipal '' Q₂)) 0 1 := by
    rw [hImg]
    intro (p : P) hp
    simp only [baseRel, edgeB]
    by_cases hpa : p = a
    · exact absurd (hpa ▸ hp) ha₂
    · by_cases hpb : p = b <;> simp [hpa, hpb, hab.symm]
  have h12 : M.knowRel (M.evalTerm M.envNil '' (testPrincipal '' Q₁)) 1 2 := by
    rw [hImg]
    intro (p : P) hp
    simp only [baseRel, edgeA]
    by_cases hpa : p = a
    · simp [hpa]
    · by_cases hpb : p = b
      · exact absurd (hpb ▸ hp) hb₁
      · simp [hpa, hpb]
  have h2ne2 : (2 : Fin 3) ≠ 2 := hrhs 1 h01 2 h12
  exact h2ne2 rfl

/-- Knowledge of an attestation does not imply attestation of knowledge (`main.tex:546-548`):
`KB_Q(K ▷ p) ⊬ K ▷ KB_Q(p)` for every coalition `Q` and principal `K`, proved via a 2-world
Kripke countermodel. -/
theorem not_derivable_know_attest_comm {P : Type}
    (Q : Set (PrincipalTerm (testSig P) [])) (K : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (.know Q (.attest (testPrincipal K) testP))
              (.attest (testPrincipal K) (.know Q testP))) := by
  intro hd
  let M := mkConstTestModel (P := P) (W := Fin 2) (E := Unit) ()
    (fun w v ↦ w = v) (fun _ ↦ rfl) (fun h1 h2 ↦ h1.trans h2)
    (fun w ↦ w = 0) (fun _ ↦ False) (fun _ _ ↦ False)
    (fun hwv h ↦ hwv ▸ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ {0})
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat 0 M.envNil (.know Q (.attest (testPrincipal K) testP)) := by
    intro _ _ u _ hu
    exact hu
  have h10 : (1 : Fin 2) = 0 := hval 0 rfl hlhs 0 rfl rfl 1 trivial
  exact absurd h10 (by decide)

end Papers.arxiv_2304_00060
