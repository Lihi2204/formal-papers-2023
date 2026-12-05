module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11598.SatisfactionAlgorithm

import TauCeti.Computability.RecursiveIn
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Quantifier-Free $S$ Warm-Up, Mutually Algebraic Closeness, and Successor/Predecessor Guessing

This module formalizes the first half of Section 4.4 (`main.tex` lines 673--781) of Patrick Lutz
and James Walsh, *"A theory satisfying a strong version of Tennenbaum's theorem"*
(`arXiv:2309.11598v1`):

1. **List flatMap and witness-search combinators**: `computableIn_listFlatMap` (used here and in
   `GuessingAlgorithm`) and `computableIn_witnessSearch`.
2. **Definitional formulas and quantifier-free $S$ warm-up** (`main.tex` lines 685--702):
   `succDefFormula`, `predADefFormula`, `computableIn_succFn_of_isQF`,
   `computableIn_predFn_of_isQF`, and `computableIn_modelPath_of_isQF_succDef`.
3. **Closeness of mutually algebraic pairs**:
   `exists_finite_close_of_isMutuallyAlgebraic`.
4. **Successor and predecessor guessing algorithm**:
   `exists_guessingAlg_succ_pred`.
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language PaperLib.Computability
open scoped FirstOrder

universe u₁ v₁ u₂ v₂

/-! ### 1. List `flatMap` and Witness-Search Computability Combinators -/

section GuessingCombinators

/-- Relative to any oracle set `G`, flattening a `G`-computable list along a `G`-computable
list-valued function is `G`-computable. -/
theorem computableIn_listFlatMap {G : Set (ℕ →. ℕ)} {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] {f : α × β → List γ}
    (hf : ComputableIn G f) {ls : α → List β} (hls : ComputableIn G ls) :
    ComputableIn G (fun a ↦ (ls a).flatMap fun b ↦ f (a, b)) := by
  rcases isEmpty_or_nonempty β with hemp | hne
  · refine (ComputableIn.const ([] : List γ)).of_eq fun a ↦ congrArg Part.some ?_
    cases hls_eq : ls a with
    | nil => simp
    | cons b _ => exact hemp.elim b
  · obtain ⟨b₀⟩ := hne
    let elem (a : α) (i : ℕ) : β := ((ls a)[i]?).getD b₀
    have helem : ComputableIn G (fun q : α × ℕ ↦ elem q.1 q.2) :=
      (Primrec.option_getD.comp Primrec.fst (Primrec.const b₀)).computableIn.comp
        ((Primrec.list_getElem?.computableIn.comp ((hls.comp ComputableIn.fst).pair
          ComputableIn.snd)).pair (ComputableIn.const ()))
      |>.of_eq fun _ ↦ rfl
    have hstep : ComputableIn₂ G (fun (a : α) (q : ℕ × List γ) ↦
        q.2 ++ f (a, elem a q.1)) :=
      Primrec.list_append.computableIn.comp ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hf.comp (ComputableIn.fst.pair
          (helem.comp (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd))))))
    have hrec := ComputableIn.nat_rec (Primrec.list_length.computableIn.comp hls)
      (ComputableIn.const ([] : List γ)) hstep
    refine hrec.of_eq fun a ↦ congrArg Part.some ?_
    have htake : ∀ n ≤ (ls a).length,
        Nat.rec (motive := fun _ ↦ List γ) ([] : List γ)
          (fun i acc ↦ acc ++ f (a, elem a i)) n =
          ((ls a).take n).flatMap fun b ↦ f (a, b) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : n < (ls a).length := hn
        have htake_succ : (ls a).take (n + 1) = (ls a).take n ++ [((ls a)[n])] :=
          List.take_add_one.trans (by simp [hlt])
        have helem_eq : elem a n = (ls a)[n] := by simp [elem, List.getElem?_eq_getElem hlt]
        change Nat.rec (motive := fun _ ↦ List γ) [] _ n ++ f (a, elem a n) = _
        rw [ih (Nat.le_of_lt hlt), htake_succ, List.flatMap_append, helem_eq]
        simp
    simpa [List.take_length] using htake (ls a).length le_rfl

private lemma computableIn_witnessSearch {G : Set (ℕ →. ℕ)} {α M : Type*}
    [Primcodable α] [Primcodable M] {p : α × M → Bool} (hp : ComputableIn G p)
    (b₀ : M) (hex : ∀ a : α, ∃ b : M, p (a, b) = true) :
    ∃ f : α → M, ComputableIn G f ∧ ∀ a : α, p (a, f a) = true := by
  let test : α × ℕ → Bool := fun q ↦
    match Encodable.decode (α := M) q.2 with
    | none => false
    | some b => p (q.1, b)
  have htest : ComputableIn G test := by
    let g : α × Option M → Bool := fun q ↦ q.2.elim false (fun b ↦ p (q.1, b))
    have hg : ComputableIn G g :=
      RecursiveIn.of_eq
        ((Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).computableIn.comp
          ((Primrec.option_isSome.comp Primrec.snd).computableIn.pair
            (hp.comp (ComputableIn.fst.pair
              ((Primrec.option_getD.comp Primrec.snd (Primrec.const b₀)).computableIn)))))
        fun ⟨_, o⟩ ↦ congrArg Part.some (by cases o <;> simp [g])
    refine (hg.comp (ComputableIn.fst.pair
      (Primrec.decode.comp Primrec.snd).computableIn)).of_eq fun q ↦ congrArg Part.some ?_
    dsimp only [g, test]
    cases Encodable.decode (α := M) q.2 <;> rfl
  have hspec (a : α) : ∃ n : ℕ, test (a, n) = true := by
    obtain ⟨b, hb⟩ := hex a
    exact ⟨Encodable.encode b, by simp [test, Encodable.encodek, hb]⟩
  have hcode : ComputableIn G (fun a : α ↦ Nat.find (hspec a)) := by
    let rf : α →. ℕ := fun a ↦ Nat.rfind fun n ↦ Part.some (test (a, n))
    have hrf : RecursiveIn G rf := by
      have hnot := Primrec.not.computableIn.comp htest
      refine (Nat.RecursiveIn.rfind hnot).of_eq fun n ↦ ?_
      cases e : Encodable.decode (α := α) n with
      | none =>
        simpa [e, Encodable.decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
      | some a =>
        simp only [rf, Encodable.decode_prod_val, Nat.unpair_pair, Encodable.decode_nat,
          Option.map_some, e, Option.bind_some, Part.map_some, Part.coe_some, Part.bind_some]
        congr 1; funext k; cases test (a, k) <;> rfl
    refine RecursiveIn.of_eq_tot hrf fun a ↦ ?_
    refine (@Nat.mem_rfind (fun n ↦ Part.some (test (a, n))) _).mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec (hspec a)).symm, fun {m} hm ↦ ?_⟩
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hspec a) hm)).symm
  let f : α → M := fun a ↦ (Encodable.decode (α := M) (Nat.find (hspec a))).getD b₀
  have hf : ComputableIn G f :=
    (Primrec.option_getD.comp Primrec.fst (Primrec.const b₀)).computableIn.comp
      (((Primrec.decode.computableIn).comp hcode).pair (ComputableIn.const ()))
  refine ⟨f, hf, fun a ↦ ?_⟩
  have hsp := Nat.find_spec (hspec a)
  dsimp only [f, test] at hsp ⊢
  cases hd : Encodable.decode (α := M) (Nat.find (hspec a)) with
  | none => rw [hd] at hsp; exact absurd hsp Bool.false_ne_true
  | some b => rw [hd] at hsp; simpa using hsp

end GuessingCombinators

/-! ### 2. Definitional Symbol Formulas and Quantifier-Free $S$ Warm-Up -/

section DefFormulasAndWarmup

variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''}
variable {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

/-- The $\mathcal{L}'$-formula defining the successor graph $S(x) = y$. -/
noncomputable def succDefFormula : L'.Formula (Fin 2) :=
  Theory.translatedFormula h₁ h₂ ((succTerm (Term.var 0)).equal (Term.var 1))

theorem succDefFormula_def :
    succDefFormula h₁ h₂ =
      Theory.translatedFormula h₁ h₂ ((succTerm (Term.var 0)).equal (Term.var 1)) := by rfl

/-- The $\mathcal{L}'$-formula defining the unary predicate $A(x)$. -/
noncomputable def predADefFormula : L'.Formula (Fin 1) :=
  Theory.translatedFormula h₁ h₂ (atomA (Term.var (Sum.inl 0)))

theorem predADefFormula_def :
    predADefFormula h₁ h₂ =
      Theory.translatedFormula h₁ h₂ (atomA (Term.var (Sum.inl 0))) := by rfl

@[simp] theorem realize_succDefFormula_iff (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M]
    (a b : M) :
    (succDefFormula h₁ h₂).Realize ![a, b] ↔
      @succFn M (unprimeStructure h₁ h₂ M) a = b := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  rw [succDefFormula_def]
  change (Theory.translatedFormula h₁ h₂ _).Realize ![a, b] default ↔ _
  rw [Theory.realize_translatedFormula_iff h₁ h₂ M, ← unprimeStructure_def h₁ h₂ M]
  change Formula.Realize ((succTerm (Term.var 0)).equal (Term.var 1)) ![a, b] ↔ _
  rw [Formula.realize_equal, realize_succTerm, Term.realize_var, Term.realize_var]
  rfl

@[simp] theorem realize_predADefFormula_iff (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M]
    (a : M) :
    (predADefFormula h₁ h₂).Realize ![a] ↔ @relA M (unprimeStructure h₁ h₂ M) a := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  rw [predADefFormula_def]
  change (Theory.translatedFormula h₁ h₂ _).Realize ![a] default ↔ _
  rw [Theory.realize_translatedFormula_iff h₁ h₂ M, ← unprimeStructure_def h₁ h₂ M, realize_atomA,
    Term.realize_var, Sum.elim_inl]
  rfl

private lemma computablePredIn_realize_lift {M : Type*} [Primcodable M] [L'.Structure M]
    {N : ℕ} {φ : L'.Formula (Fin N)} (hφ : φ.IsQF) :
    ComputablePredIn (Computability.structureOracleSet L' M)
      (fun v : Fin N → M ↦ φ.Realize v) := by
  have hqf : ((L'.lhomWithConstants M).onFormula φ).IsQF := by
    induction hφ with
    | falsum => exact BoundedFormula.isQF_bot
    | of_isAtomic hA =>
      cases hA with
      | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  have hreal (v : Fin N → M) : ((L'.lhomWithConstants M).onFormula φ).Realize v ↔ φ.Realize v :=
    LHom.realize_onFormula (L'.lhomWithConstants M) φ
  exact (computablePredIn_realize_of_isQF (L' := L') (M := M) hqf).of_eq hreal

/-- **Warm-up (quantifier-free $S$, successor)**: if `succDefFormula h₁ h₂` is quantifier-free,
then `succFn` on `unprimeStructure h₁ h₂ M` is computable relative to
`Computability.structureOracleSet L' M`. -/
theorem computableIn_succFn_of_isQF (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M]
    [Primcodable M] (hQF : (succDefFormula h₁ h₂).IsQF) :
    ComputableIn (Computability.structureOracleSet L' M)
      (@succFn M (unprimeStructure h₁ h₂ M)) := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have hpred : ComputablePredIn (Computability.structureOracleSet L' M)
      (fun q : M × M ↦ (succDefFormula h₁ h₂).Realize ![q.1, q.2]) := by
    refine (computablePredIn_realize_lift hQF).preimage ?_
    exact computableIn_finTuple 2 fun i ↦ by
      fin_cases i
      · exact ComputableIn.fst
      · exact ComputableIn.snd
  obtain ⟨dec, hdec_comp, hdec_iff⟩ := computablePredIn_iff.mp hpred
  obtain ⟨f, hf_comp, hf_spec⟩ := computableIn_witnessSearch hdec_comp (zeroElem M) fun a ↦
    ⟨succFn M a, (hdec_iff (a, succFn M a)).mp ((realize_succDefFormula_iff h₁ h₂ M a _).mpr rfl)⟩
  refine hf_comp.of_eq fun a ↦ congrArg Part.some ?_
  exact ((realize_succDefFormula_iff h₁ h₂ M a (f a)).mp ((hdec_iff (a, f a)).mpr (hf_spec a))).symm

/-- **Warm-up (quantifier-free $S$, predecessor)**: if `succDefFormula h₁ h₂` is quantifier-free,
then `predFn` on `unprimeStructure h₁ h₂ M` is computable relative to
`Computability.structureOracleSet L' M`. -/
theorem computableIn_predFn_of_isQF (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M]
    [Primcodable M] (hQF : (succDefFormula h₁ h₂).IsQF) :
    ComputableIn (Computability.structureOracleSet L' M)
      (@predFn M (unprimeStructure h₁ h₂ M)) := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  have hpred : ComputablePredIn (Computability.structureOracleSet L' M)
      (fun q : M × M ↦ (succDefFormula h₁ h₂).Realize ![q.2, q.1]) := by
    refine (computablePredIn_realize_lift hQF).preimage ?_
    exact computableIn_finTuple 2 fun i ↦ by
      fin_cases i
      · exact ComputableIn.snd
      · exact ComputableIn.fst
  obtain ⟨dec, hdec_comp, hdec_iff⟩ := computablePredIn_iff.mp hpred
  obtain ⟨f, hf_comp, hf_spec⟩ := computableIn_witnessSearch hdec_comp (zeroElem M) fun a ↦
    ⟨predFn M a, (hdec_iff (a, predFn M a)).mp
      ((realize_succDefFormula_iff h₁ h₂ M (predFn M a) a).mpr (succFn_predFn a))⟩
  refine hf_comp.of_eq fun a ↦ congrArg Part.some ?_
  have hsucc :=
    (realize_succDefFormula_iff h₁ h₂ M (f a) a).mp ((hdec_iff (a, f a)).mpr (hf_spec a))
  exact (predFn_succFn (f a)).symm.trans (congrArg (predFn M) hsucc)

/-- **Warm-up (`main.tex` lines 685--702)**: if `succDefFormula h₁ h₂` is quantifier-free, then
the path `@modelPath M (unprimeStructure h₁ h₂ M)` is directly computable relative to
`Computability.structureOracleSet L' M`. -/
theorem computableIn_modelPath_of_isQF_succDef (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M]
    [Primcodable M] (hQF : (succDefFormula h₁ h₂).IsQF) :
    ComputableIn (Computability.structureOracleSet L' M)
      (@modelPath M (unprimeStructure h₁ h₂ M)) := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  have hsucc := computableIn_succFn_of_isQF h₁ h₂ M hQF
  have hpred := computableIn_predFn_of_isQF h₁ h₂ M hQF
  obtain ⟨r, algA, halgA_comp, halgA_iff⟩ := exists_satisfactionAlg h₁ h₂ M (predADefFormula h₁ h₂)
  let elemNat (n : ℕ) : M := (succFn M)^[n] (zeroElem M)
  have helemNat : ComputableIn (Computability.structureOracleSet L' M) elemNat := by
    have hstep : ComputableIn₂ (Computability.structureOracleSet L' M)
        (fun (_ : ℕ) (q : ℕ × M) ↦ succFn M q.2) :=
      hsucc.comp (ComputableIn.snd.comp ComputableIn.snd)
    have hrec := ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (zeroElem M)) hstep
    refine hrec.of_eq fun n ↦ congrArg Part.some ?_
    induction n with
    | zero => rfl
    | succ k ih => exact (congrArg (succFn M) ih).trans (Function.iterate_succ_apply' _ _ _).symm
  let stepNhd (x : M) (k : ℕ) : List M :=
    [(succFn M)^[k] x, (predFn M)^[k] x]
  have hsuccIter : ComputableIn (Computability.structureOracleSet L' M)
      (fun q : M × ℕ ↦ (succFn M)^[q.2] q.1) := by
    have hstep : ComputableIn₂ (Computability.structureOracleSet L' M)
        (fun (_ : M × ℕ) (q : ℕ × M) ↦ succFn M q.2) :=
      hsucc.comp (ComputableIn.snd.comp ComputableIn.snd)
    have hrec := ComputableIn.nat_rec ComputableIn.snd ComputableIn.fst hstep
    refine hrec.of_eq fun ⟨x, m⟩ ↦ congrArg Part.some ?_
    induction m with
    | zero => rfl
    | succ k ih => exact (congrArg (succFn M) ih).trans (Function.iterate_succ_apply' _ _ _).symm
  have hpredIter : ComputableIn (Computability.structureOracleSet L' M)
      (fun q : M × ℕ ↦ (predFn M)^[q.2] q.1) := by
    have hstep : ComputableIn₂ (Computability.structureOracleSet L' M)
        (fun (_ : M × ℕ) (q : ℕ × M) ↦ predFn M q.2) :=
      hpred.comp (ComputableIn.snd.comp ComputableIn.snd)
    have hrec := ComputableIn.nat_rec ComputableIn.snd ComputableIn.fst hstep
    refine hrec.of_eq fun ⟨x, m⟩ ↦ congrArg Part.some ?_
    induction m with
    | zero => rfl
    | succ k ih => exact (congrArg (predFn M) ih).trans (Function.iterate_succ_apply' _ _ _).symm
  let nhdList (x : M) : List M := (List.range (r + 1)).flatMap fun k ↦ stepNhd x k
  have hnhdList : ComputableIn (Computability.structureOracleSet L' M) nhdList :=
    computableIn_listFlatMap
      (Primrec.list_cons.computableIn.comp (hsuccIter.pair
        (Primrec.list_cons.computableIn.comp (hpredIter.pair (ComputableIn.const [])))))
      (ComputableIn.const (List.range (r + 1)))
  have hmem_nhd : ∀ (x z : M), z ∈ nhd M r x → z ∈ nhdList x := by
    intro x z hz
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_nhd_iff_exists.mp hz
    dsimp only [nhdList, stepNhd]
    rw [List.mem_flatMap]
    cases k with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast] at hk1 hk2
      refine ⟨m, List.mem_range.mpr (by omega), ?_⟩
      simp
    | negSucc m =>
      refine ⟨m + 1, List.mem_range.mpr (by omega), ?_⟩
      simp [intShift_negSucc]
  let tup1 (x : M) : Fin 1 → M := fun _ ↦ x
  have htup1 : ComputableIn (Computability.structureOracleSet L' M) tup1 :=
    computableIn_finTuple 1 fun _ ↦ ComputableIn.id
  let out (n : ℕ) : Bool := algA (tup1 (elemNat n), nhdList (elemNat n))
  have hout : ComputableIn (Computability.structureOracleSet L' M) out :=
    halgA_comp.comp ((htup1.comp helemNat).pair (hnhdList.comp helemNat))
  refine hout.of_eq fun n ↦ congrArg Part.some ?_
  have heq : elemNat n = intElem M (n : ℤ) := (intElem_natCast M n).symm
  have htup_eq : tup1 (elemNat n) = ![elemNat n] := funext (Fin.forall_fin_one.mpr rfl)
  have hU : ∀ (j : Fin 1), ∀ z ∈ nhd M r (tup1 (elemNat n) j), z ∈ nhdList (elemNat n) :=
    fun j z hz ↦ hmem_nhd (elemNat n) z (by simpa [tup1] using hz)
  have hiff : out n = true ↔ relA M (elemNat n) := by
    dsimp only [out]
    rw [halgA_iff (tup1 (elemNat n)) (nhdList (elemNat n)) hU, htup_eq,
      realize_predADefFormula_iff h₁ h₂ M (elemNat n)]
  have hmp_iff : modelPath M n = true ↔ relA M (elemNat n) := by
    rw [modelPath_eq_true_iff, heq]
  cases hmp : modelPath M n
  · refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    have hfalse := hmp_iff.mpr (hiff.mp ht)
    rw [hmp] at hfalse
    exact Bool.false_ne_true hfalse
  · exact hiff.mpr (hmp_iff.mp hmp)

end DefFormulasAndWarmup

/-! ### 3. Lemma 4.7 (`lemma:ma_close`) and Lemma 4.8 (`lemma:alg1`) -/

section ClosenessAndAlg1

variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''}
variable {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

/-- **Closeness of mutually algebraic pairs**: if a binary formula
`φ_M : L'[[M]].Formula (Fin 2)` (with parameters exposed via prenex
`φ' : L'.Formula (Fin 2 ⊕ Fin p)` and `cs : Fin p → M`) is mutually algebraic over `M` and has
radius `r := prenexRadiusL' h₁ h₂ φ'`, then outside a finite set `X`, all realizing pairs
`(a, b)` lie within distance `r`. -/
theorem exists_finite_close_of_isMutuallyAlgebraic
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M]
    {p : ℕ} (cs : Fin p → M) {φ' : L'.Formula (Fin 2 ⊕ Fin p)} (hφ' : φ'.IsPrenex)
    {φ_M : L'[[M]].Formula (Fin 2)} (hMA : Formula.IsMutuallyAlgebraic M φ_M)
    (heqv : ∀ a b : M, φ'.Realize (Sum.elim ![a, b] cs) ↔ φ_M.Realize ![a, b]) :
    ∃ X : Finset M, ∀ a b : M, φ_M.Realize ![a, b] →
      @chainDist M (unprimeStructure h₁ h₂ M) a b ≤ ((prenexRadiusL' h₁ h₂ φ' : ℕ) : ℕ∞) ∨
        a ∈ X ∨ b ∈ X := by
  classical
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  let r : ℕ := prenexRadiusL' h₁ h₂ φ'
  let B₀ : Finset M := nhd M r (zeroElem M) ∪ Finset.univ.biUnion fun j : Fin p ↦ nhd M r (cs j)
  let exceptional (a b : M) : Prop :=
    (r : ℕ∞) < chainDist M a b ∧ a ∉ B₀ ∧ b ∉ B₀ ∧ φ_M.Realize ![a, b]
  have hfar_B₀ (x : M) (hx : x ∉ B₀) :
      (r : ℕ∞) < chainDist M (zeroElem M) x ∧
      ∀ j : Fin p, (r : ℕ∞) < chainDist M (cs j) x := by
    refine ⟨lt_of_not_ge fun hle ↦ hx (Finset.mem_union_left _ (mem_nhd_iff.mpr hle)),
      fun j ↦ lt_of_not_ge fun hle ↦ hx (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, mem_nhd_iff.mpr hle⟩))⟩
  have hfib_left (b : M) : {a : M | φ_M.Realize ![a, b]}.Finite := by
    obtain ⟨k, hk⟩ := hMA
    let S : Set (Fin 2) := {1}
    have hS : S.Nonempty := ⟨1, rfl⟩
    have hSc : (Sᶜ : Set (Fin 2)).Nonempty := ⟨0, by simp [S]⟩
    have hbound := hk S hS hSc (fun _ ↦ b)
    let injMap : M → (↥(Sᶜ : Set (Fin 2)) → M) := fun a _ ↦ a
    have hinj : Function.Injective injMap := fun _ _ h ↦ congrFun h ⟨0, by simp [S]⟩
    refine Set.Finite.of_finite_image (Set.finite_of_encard_le_coe (k := k) ?_) hinj.injOn
    refine (Set.encard_mono ?_).trans hbound
    rintro _ ⟨a, ha, rfl⟩
    have hpatch : Formula.patchTuple S (fun _ : ↥S ↦ b) (injMap a) = ![a, b] := by
      ext i; fin_cases i
      · simp [Formula.patchTuple_of_notMem, S, injMap]
      · simp [Formula.patchTuple_of_mem, S]
    simpa [Set.mem_ofPred_eq, hpatch] using ha
  have hfib_right (a : M) : {b : M | φ_M.Realize ![a, b]}.Finite := by
    obtain ⟨k, hk⟩ := hMA
    let S : Set (Fin 2) := {0}
    have hS : S.Nonempty := ⟨0, rfl⟩
    have hSc : (Sᶜ : Set (Fin 2)).Nonempty := ⟨1, by simp [S]⟩
    have hbound := hk S hS hSc (fun _ ↦ a)
    let injMap : M → (↥(Sᶜ : Set (Fin 2)) → M) := fun b _ ↦ b
    have hinj : Function.Injective injMap := fun _ _ h ↦ congrFun h ⟨1, by simp [S]⟩
    refine Set.Finite.of_finite_image (Set.finite_of_encard_le_coe (k := k) ?_) hinj.injOn
    refine (Set.encard_mono ?_).trans hbound
    rintro _ ⟨b, hb, rfl⟩
    have hpatch : Formula.patchTuple S (fun _ : ↥S ↦ a) (injMap b) = ![a, b] := by
      ext i; fin_cases i
      · simp [Formula.patchTuple_of_mem, S]
      · simp [Formula.patchTuple_of_notMem, S, injMap]
    simpa [Set.mem_ofPred_eq, hpatch] using hb
  let fPermLeft : Fin 2 ⊕ Fin p → Option (Fin 1 ⊕ Fin p) :=
    Sum.elim (Fin.cases none fun _ ↦ some (Sum.inl 0)) (fun j ↦ some (Sum.inr j))
  have hfPermLeft (z b : M) :
      Option.elim' z (Sum.elim ![b] cs) ∘ fPermLeft = Sum.elim ![z, b] cs := by
    ext u; rcases u with i | j
    · fin_cases i <;> rfl
    · rfl
  let fPermRight : Fin 2 ⊕ Fin p → Option (Fin 1 ⊕ Fin p) :=
    Sum.elim (Fin.cases (some (Sum.inl 0)) fun _ ↦ none) (fun j ↦ some (Sum.inr j))
  have hfPermRight (a z : M) :
      Option.elim' z (Sum.elim ![a] cs) ∘ fPermRight = Sum.elim ![a, z] cs := by
    ext u; rcases u with i | j
    · fin_cases i <;> rfl
    · rfl
  have hexc_fin : ∀ a b : M, exceptional a b →
      {x : M | rNhdType M r x = rNhdType M r a}.Finite ∧
      {y : M | rNhdType M r y = rNhdType M r b}.Finite := by
    rintro a b ⟨hab, haB, hbB, hrel⟩
    obtain ⟨ha0, hac⟩ := hfar_B₀ a haB
    obtain ⟨hb0, hbc⟩ := hfar_B₀ b hbB
    refine ⟨?_, ?_⟩
    · let badA : Set M := ↑(B₀ ∪ nhd M r b)
      have hbadA : badA.Finite := Finset.finite_toSet _
      have hsub : {a' : M | rNhdType M r a' = rNhdType M r a} ⊆
          badA ∪ {a' : M | φ_M.Realize ![a', b]} := by
        intro a' ha'
        by_cases ha'bad : a' ∈ B₀ ∪ nhd M r b
        · exact Or.inl ha'bad
        · right
          have ha'B : a' ∉ B₀ := fun h ↦ ha'bad (Finset.mem_union_left _ h)
          have ha'b : (r : ℕ∞) < chainDist M b a' :=
            lt_of_not_ge fun hle ↦ ha'bad (Finset.mem_union_right _ (mem_nhd_iff.mpr hle))
          obtain ⟨ha'0, ha'c⟩ := hfar_B₀ a' ha'B
          have hfar (x : M) (hx0 : (r : ℕ∞) < chainDist M (zeroElem M) x)
              (hxb : (r : ℕ∞) < chainDist M b x) (hxc : ∀ j, (r : ℕ∞) < chainDist M (cs j) x) :
              ∀ u₀ : Option (Fin 1 ⊕ Fin p),
                (r : ℕ∞) < chainDist M (anchorVal M (Sum.elim ![b] cs) u₀) x := by
            rintro (_ | (i | j))
            · rw [anchorVal_none]; exact hx0
            · fin_cases i; rw [anchorVal_some]; exact hxb
            · rw [anchorVal_some]; exact hxc j
          have hsame := sameRType_optionElim_of_far (SameRType.refl r (Sum.elim ![b] cs))
            (hfar a ha0 (by simpa [chainDist_comm] using hab) hac)
            (hfar a' ha'0 ha'b ha'c) ha'.symm
          have hsame' : SameRType M r (Sum.elim ![a, b] cs) (Sum.elim ![a', b] cs) := by
            rw [← hfPermLeft a b, ← hfPermLeft a' b]; exact hsame.comp fPermLeft
          exact (heqv a' b).mp ((indiscernibility_L'_formula h₁ h₂ hφ' hsame').mp
            ((heqv a b).mpr hrel))
      exact (hbadA.union (hfib_left b)).subset hsub
    · let badB : Set M := ↑(B₀ ∪ nhd M r a)
      have hbadB : badB.Finite := Finset.finite_toSet _
      have hsub : {b' : M | rNhdType M r b' = rNhdType M r b} ⊆
          badB ∪ {b' : M | φ_M.Realize ![a, b']} := by
        intro b' hb'
        by_cases hb'bad : b' ∈ B₀ ∪ nhd M r a
        · exact Or.inl hb'bad
        · right
          have hb'B : b' ∉ B₀ := fun h ↦ hb'bad (Finset.mem_union_left _ h)
          have hb'a : (r : ℕ∞) < chainDist M a b' :=
            lt_of_not_ge fun hle ↦ hb'bad (Finset.mem_union_right _ (mem_nhd_iff.mpr hle))
          obtain ⟨hb'0, hb'c⟩ := hfar_B₀ b' hb'B
          have hfar (y : M) (hy0 : (r : ℕ∞) < chainDist M (zeroElem M) y)
              (hya : (r : ℕ∞) < chainDist M a y) (hyc : ∀ j, (r : ℕ∞) < chainDist M (cs j) y) :
              ∀ u₀ : Option (Fin 1 ⊕ Fin p),
                (r : ℕ∞) < chainDist M (anchorVal M (Sum.elim ![a] cs) u₀) y := by
            rintro (_ | (i | j))
            · rw [anchorVal_none]; exact hy0
            · fin_cases i; rw [anchorVal_some]; exact hya
            · rw [anchorVal_some]; exact hyc j
          have hsame := sameRType_optionElim_of_far (SameRType.refl r (Sum.elim ![a] cs))
            (hfar b hb0 hab hbc) (hfar b' hb'0 hb'a hb'c) hb'.symm
          have hsame' : SameRType M r (Sum.elim ![a, b] cs) (Sum.elim ![a, b'] cs) := by
            rw [← hfPermRight a b, ← hfPermRight a b']; exact hsame.comp fPermRight
          exact (heqv a b').mp ((indiscernibility_L'_formula h₁ h₂ hφ' hsame').mp
            ((heqv a b).mpr hrel))
      exact (hbadB.union (hfib_right a)).subset hsub
  let rareTypes : Finset (Fin (2 * r + 1) → Bool) :=
    Finset.univ.filter fun q ↦ {x : M | rNhdType M r x = q}.Finite
  let rareFinset (q : Fin (2 * r + 1) → Bool) : Finset M :=
    if h : {x : M | rNhdType M r x = q}.Finite then h.toFinset else ∅
  let X : Finset M := B₀ ∪ rareTypes.biUnion rareFinset
  refine ⟨X, fun a b hrel ↦ ?_⟩
  by_cases hdist : chainDist M a b ≤ (r : ℕ∞)
  · exact Or.inl hdist
  · by_cases haB : a ∈ B₀
    · exact Or.inr (Or.inl (Finset.mem_union_left _ haB))
    · by_cases hbB : b ∈ B₀
      · exact Or.inr (Or.inr (Finset.mem_union_left _ hbB))
      · obtain ⟨hfinA, _⟩ := hexc_fin a b ⟨lt_of_not_ge hdist, haB, hbB, hrel⟩
        refine Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨rNhdType M r a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinA⟩, ?_⟩)))
        dsimp only [rareFinset]
        rw [dite_eq_left hfinA, Set.Finite.mem_toFinset]
        rfl

/-- **Guessing algorithm for successors and predecessors**: there exist a
uniform distance bound `r₁ ≥ 1` and `(structureOracleSet L' M)`-computable enumerating checks
`checkSucc` and `checkPred` enumerating candidates for `S(a)` and `P(a)`, always including the
true successor/predecessor and bounded in distance by `r₁`. -/
theorem exists_guessingAlg_succ_pred
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M] :
    ∃ (r₁ : ℕ) (checkSucc checkPred : M × M × ℕ → Bool),
      1 ≤ r₁ ∧
      ComputableIn (Computability.structureOracleSet L' M) checkSucc ∧
      ComputableIn (Computability.structureOracleSet L' M) checkPred ∧
      (∀ a : M, ∃ w : ℕ, checkSucc (a, @succFn M (unprimeStructure h₁ h₂ M) a, w) = true) ∧
      (∀ a : M, ∃ w : ℕ, checkPred (a, @predFn M (unprimeStructure h₁ h₂ M) a, w) = true) ∧
      (∀ a b : M, ∀ w : ℕ, checkSucc (a, b, w) = true →
        @chainDist M (unprimeStructure h₁ h₂ M) a b ≤ (r₁ : ℕ∞)) ∧
      (∀ a b : M, ∀ w : ℕ, checkPred (a, b, w) = true →
        @chainDist M (unprimeStructure h₁ h₂ M) a b ≤ (r₁ : ℕ∞)) := by
  classical
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  let φS_M : L'[[M]].Formula (Fin 2) :=
    (L'.lhomWithConstants M).onFormula (succDefFormula h₁ h₂)
  have hφS_MA : Formula.IsMutuallyAlgebraic M φS_M := by
    refine ⟨1, Formula.fin2_unique_isMutuallyAlgebraicWithBound (succFn M) (predFn M)
      (fun v hv ↦ ?_) (fun v hv ↦ ?_)⟩
    · have hreal : φS_M.Realize ![v 0, v 1] := by
        simpa [show ![v 0, v 1] = v from List.ofFn_inj.mp rfl] using hv
      dsimp only [φS_M] at hreal
      rw [LHom.realize_onFormula, realize_succDefFormula_iff] at hreal
      exact hreal.symm
    · have hreal : φS_M.Realize ![v 0, v 1] := by
        simpa [show ![v 0, v 1] = v from List.ofFn_inj.mp rfl] using hv
      dsimp only [φS_M] at hreal
      rw [LHom.realize_onFormula, realize_succDefFormula_iff] at hreal
      rw [← hreal, predFn_succFn]
  obtain ⟨m, θ, hθ_qf, hθ_MA, hθ_imp⟩ :=
    Formula.exists_exQF_isMutuallyAlgebraic_of_imp (isMutuallyAlgebraic_model h₁ h₂ M) hφS_MA
  let ab := abstractFormulaConsts θ
  let p := ab.1
  let cs : Fin p → M := ab.2.1
  let θ₀ : L'.Formula ((Fin 2 ⊕ Fin m) ⊕ Fin p) := ab.2.2
  let e : (Fin 2 ⊕ Fin m) ⊕ Fin p ≃ (Fin 2 ⊕ Fin p) ⊕ Fin m :=
    (Equiv.sumAssoc (Fin 2) (Fin m) (Fin p)).trans
      (Equiv.sumCongr (_root_.Equiv.refl (Fin 2)) (Equiv.sumComm (Fin m) (Fin p))) |>.trans
      (Equiv.sumAssoc (Fin 2) (Fin p) (Fin m)).symm
  let θ' : L'.Formula ((Fin 2 ⊕ Fin p) ⊕ Fin m) := θ₀.relabel e
  have hθ'_qf : θ'.IsQF :=
    Formula.IsBCQFMA.isQF_formula_relabel (⇑e) (abstractFormulaConsts_isQF hθ_qf)
  let θ_bf : L'.BoundedFormula (Fin 2 ⊕ Fin p) m :=
    BoundedFormula.relabel (_root_.id : (Fin 2 ⊕ Fin p) ⊕ Fin m → _) θ'
  have hθ_bf_qf : θ_bf.IsQF := isQF_relabel_id hθ'_qf
  let ψ : L'.Formula (Fin 2 ⊕ Fin p) := θ_bf.exs
  have hψ_prenex : ψ.IsPrenex := isPrenex_exs_of_isQF hθ_bf_qf
  have hψ_eq : ∀ a b : M,
      ψ.Realize (Sum.elim ![a, b] cs) ↔ (θ.iExs (Fin m)).Realize ![a, b] := by
    intro a b
    dsimp only [ψ, θ_bf]
    rw [realize_relabel_id_exs, Formula.realize_iExs]
    refine exists_congr fun z ↦ ?_
    dsimp only [θ']
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim (Sum.elim ![a, b] cs) z ∘ ⇑e = Sum.elim (Sum.elim ![a, b] z) cs := by
      ext u; rcases u with (i | k) | j <;> rfl
    rw [hcomp]
    exact realize_abstractFormulaConsts_iff θ (Sum.elim ![a, b] z)
  obtain ⟨X, hX⟩ := exists_finite_close_of_isMutuallyAlgebraic h₁ h₂ M cs hψ_prenex hθ_MA hψ_eq
  let r₀ : ℕ := prenexRadiusL' h₁ h₂ ψ
  let r₁ : ℕ := max r₀ 1
  let XL : List M := X.toList
  let hardPairs : List (M × M) :=
    XL.map (fun x ↦ (x, succFn M x)) ++ XL.map (fun y ↦ (predFn M y, y))
  have hhard_iff : ∀ a b : M, (a ∈ X ∨ b ∈ X) → (succFn M a = b ↔ (a, b) ∈ hardPairs) := by
    intro a b hab
    refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
    · dsimp only [hardPairs]
      rw [List.mem_append, List.mem_map, List.mem_map]
      rcases hab with ha | hb
      · exact Or.inl ⟨a, Finset.mem_toList.mpr ha, by rw [heq]⟩
      · exact Or.inr ⟨b, Finset.mem_toList.mpr hb, by rw [← heq, predFn_succFn]⟩
    · dsimp only [hardPairs] at hmem
      rw [List.mem_append, List.mem_map, List.mem_map] at hmem
      rcases hmem with ⟨x, _, hxy⟩ | ⟨y, _, hxy⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact succFn_predFn _
  let θFlat : L'[[M]].Formula (Fin (2 + m)) := θ.relabel ⇑finSumFinEquiv
  have hθFlat_qf : θFlat.IsQF := Formula.IsBCQFMA.isQF_formula_relabel (⇑finSumFinEquiv) hθ_qf
  obtain ⟨decθ, hdecθ_comp, hdecθ_iff⟩ :=
    computablePredIn_iff.mp (computablePredIn_realize_of_isQF (L' := L') (M := M) hθFlat_qf)
  have hθ_real (a b : M) (z : Fin m → M) :
      decθ (Sum.elim ![a, b] z ∘ ⇑finSumFinEquiv.symm) = true ↔
        θ.Realize (Sum.elim ![a, b] z) := by
    rw [← hdecθ_iff]
    dsimp only [θFlat]
    rw [Formula.realize_relabel]
    have hc : (Sum.elim ![a, b] z ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv =
        Sum.elim ![a, b] z := by ext u; simp
    rw [hc]
  let encMem (x : M) (l : List M) : Bool := l.any fun y ↦ Encodable.encode x == Encodable.encode y
  have hencMem_iff (x : M) (l : List M) : encMem x l = true ↔ x ∈ l := by
    simp only [encMem, List.any_eq_true, beq_iff_eq, Encodable.encode_injective.eq_iff]
    exact ⟨fun ⟨_, hy, rfl⟩ ↦ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let encPairMem (p : M × M) (l : List (M × M)) : Bool :=
    l.any fun q ↦ Encodable.encode p == Encodable.encode q
  have hencPairMem_iff (p : M × M) (l : List (M × M)) : encPairMem p l = true ↔ p ∈ l := by
    simp only [encPairMem, List.any_eq_true, beq_iff_eq, Encodable.encode_injective.eq_iff]
    exact ⟨fun ⟨_, hy, rfl⟩ ↦ hy, fun hp ↦ ⟨p, hp, rfl⟩⟩
  let checkSucc : M × M × ℕ → Bool := fun q ↦
    (@Encodable.decode (Fin m → M) Primcodable.toEncodable q.2.2).elim false fun z ↦
      decθ (Sum.elim ![q.1, q.2.1] z ∘ ⇑finSumFinEquiv.symm) &&
      cond (encMem q.1 XL || encMem q.2.1 XL) (encPairMem (q.1, q.2.1) hardPairs) true
  let checkPred : M × M × ℕ → Bool := fun q ↦ checkSucc (q.2.1, q.1, q.2.2)
  have hdecθ_pair : ComputableIn (Computability.structureOracleSet L' M)
      (fun r : (M × M) × (Fin m → M) ↦
        decθ (Sum.elim ![r.1.1, r.1.2] r.2 ∘ ⇑finSumFinEquiv.symm)) := by
    refine hdecθ_comp.comp (computableIn_finTuple (2 + m) fun idx ↦ ?_)
    rcases hsymm : finSumFinEquiv.symm idx with i | j
    · fin_cases i
      · exact (ComputableIn.fst.comp ComputableIn.fst).of_eq fun r ↦
          congrArg Part.some (by simp [hsymm])
      · exact (ComputableIn.snd.comp ComputableIn.fst).of_eq fun r ↦
          congrArg Part.some (by simp [hsymm])
    · exact (Primrec.fin_app.comp Primrec.snd (Primrec.const j)).computableIn.of_eq fun r ↦
        congrArg Part.some (by simp [hsymm])
  have hencMem_comp (f : (M × M × ℕ) → M) (hf : Primrec f) (l : List M) :
      ComputableIn (Computability.structureOracleSet L' M) (fun q ↦ encMem (f q) l) :=
    computableIn_listAny
      (Primrec.beq.comp (Primrec.encode.comp (hf.comp Primrec.fst))
        (Primrec.encode.comp Primrec.snd)).computableIn
      (ComputableIn.const l)
  have hencPair_comp :
      ComputableIn (Computability.structureOracleSet L' M)
        (fun q : M × M × ℕ ↦ encPairMem (q.1, q.2.1) hardPairs) :=
    computableIn_listAny
      (Primrec.beq.comp
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.encode.comp Primrec.snd)).computableIn
      (ComputableIn.const hardPairs)
  let z₀ : Fin m → M := fun _ ↦ zeroElem M
  have hbranch : ComputableIn (Computability.structureOracleSet L' M)
      (fun r : (M × M × ℕ) × Option (Fin m → M) ↦
        decθ (Sum.elim ![r.1.1, r.1.2.1] (r.2.getD z₀) ∘ ⇑finSumFinEquiv.symm) &&
        cond (encMem r.1.1 XL || encMem r.1.2.1 XL)
          (encPairMem (r.1.1, r.1.2.1) hardPairs) true) := by
    have h1 : Primrec (fun r : (M × M × ℕ) × Option (Fin m → M) ↦ r.1) := Primrec.fst
    have h2 : Primrec (fun r : (M × M × ℕ) × Option (Fin m → M) ↦ r.1.2) := Primrec.snd.comp h1
    have hpair12 :
        ComputableIn (Computability.structureOracleSet L' M)
          (fun r : (M × M × ℕ) × Option (Fin m → M) ↦ (r.1.1, r.1.2.1)) :=
      ((Primrec.fst.comp h1).pair (Primrec.fst.comp h2)).computableIn
    have hdecPart := hdecθ_pair.comp
      (hpair12.pair (Primrec.option_getD.comp Primrec.snd (Primrec.const z₀)).computableIn)
    have hf1 : ComputableIn (Computability.structureOracleSet L' M)
        (fun r : (M × M × ℕ) × Option (Fin m → M) ↦ encMem r.1.1 XL) :=
      (hencMem_comp Prod.fst Primrec.fst XL).comp ComputableIn.fst
    have hf2 : ComputableIn (Computability.structureOracleSet L' M)
        (fun r : (M × M × ℕ) × Option (Fin m → M) ↦ encMem r.1.2.1 XL) :=
      (hencMem_comp (fun q ↦ q.2.1) (Primrec.fst.comp Primrec.snd) XL).comp ComputableIn.fst
    have hguard : ComputableIn (Computability.structureOracleSet L' M)
        (fun r : (M × M × ℕ) × Option (Fin m → M) ↦ encMem r.1.1 XL || encMem r.1.2.1 XL) :=
      Primrec.or.computableIn.comp (hf1.pair hf2)
    have hcond := (Primrec.cond Primrec.fst Primrec.snd (Primrec.const true)).computableIn.comp
      (hguard.pair (hencPair_comp.comp ComputableIn.fst))
    exact Primrec.and.computableIn.comp (hdecPart.pair hcond)
  have hopt_check : ComputableIn (Computability.structureOracleSet L' M)
      (fun r : (M × M × ℕ) × Option (Fin m → M) ↦
        r.2.elim false fun z ↦
          decθ (Sum.elim ![r.1.1, r.1.2.1] z ∘ ⇑finSumFinEquiv.symm) &&
          cond (encMem r.1.1 XL || encMem r.1.2.1 XL)
            (encPairMem (r.1.1, r.1.2.1) hardPairs) true) := by
    refine ((Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).computableIn.comp
      ((Primrec.option_isSome.comp Primrec.snd).computableIn.pair hbranch)).of_eq
      fun ⟨_, o⟩ ↦ congrArg Part.some (by cases o <;> simp)
  have hcheckSucc_comp : ComputableIn (Computability.structureOracleSet L' M) checkSucc :=
    (hopt_check.comp (ComputableIn.id.pair
      ((Primrec.decode.comp (Primrec.snd.comp Primrec.snd)).computableIn))).of_eq
      fun _ ↦ congrArg Part.some rfl
  have hcheckPred_comp : ComputableIn (Computability.structureOracleSet L' M) checkPred :=
    hcheckSucc_comp.comp ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))).computableIn
  refine ⟨r₁, checkSucc, checkPred, le_max_right r₀ 1, hcheckSucc_comp, hcheckPred_comp,
    ?_, ?_, ?_, ?_⟩
  · intro a
    have hsat : φS_M.Realize ![a, succFn M a] := by
      dsimp only [φS_M]
      rw [LHom.realize_onFormula, realize_succDefFormula_iff]
    obtain ⟨z, hz⟩ := Formula.realize_iExs.mp (hθ_imp ![a, succFn M a] hsat)
    refine ⟨@Encodable.encode (Fin m → M) Primcodable.toEncodable z, ?_⟩
    dsimp only [checkSucc]
    rw [@Encodable.encodek (Fin m → M) Primcodable.toEncodable z, Option.elim_some]
    have h1 : decθ (Sum.elim ![a, succFn M a] z ∘ ⇑finSumFinEquiv.symm) = true :=
      (hθ_real a (succFn M a) z).mpr hz
    rw [h1, Bool.true_and]
    cases hguard : encMem a XL || encMem (succFn M a) XL
    · rfl
    · rw [Bool.or_eq_true, hencMem_iff, hencMem_iff, Finset.mem_toList, Finset.mem_toList]
        at hguard
      exact (hencPairMem_iff (a, succFn M a) hardPairs).mpr
        ((hhard_iff a (succFn M a) hguard).mp rfl)
  · intro a
    have hsat : φS_M.Realize ![predFn M a, a] := by
      dsimp only [φS_M]
      rw [LHom.realize_onFormula, realize_succDefFormula_iff]
      exact succFn_predFn a
    obtain ⟨z, hz⟩ := Formula.realize_iExs.mp (hθ_imp ![predFn M a, a] hsat)
    refine ⟨@Encodable.encode (Fin m → M) Primcodable.toEncodable z, ?_⟩
    dsimp only [checkPred, checkSucc]
    rw [@Encodable.encodek (Fin m → M) Primcodable.toEncodable z, Option.elim_some]
    have h1 : decθ (Sum.elim ![predFn M a, a] z ∘ ⇑finSumFinEquiv.symm) = true :=
      (hθ_real (predFn M a) a z).mpr hz
    rw [h1, Bool.true_and]
    cases hguard : encMem (predFn M a) XL || encMem a XL
    · rfl
    · rw [Bool.or_eq_true, hencMem_iff, hencMem_iff, Finset.mem_toList, Finset.mem_toList]
        at hguard
      exact (hencPairMem_iff (predFn M a, a) hardPairs).mpr
        ((hhard_iff (predFn M a) a hguard).mp (succFn_predFn a))
  · intro a b w hcw
    dsimp only [checkSucc] at hcw
    cases hd : @Encodable.decode (Fin m → M) Primcodable.toEncodable w with
    | none => rw [hd, Option.elim_none] at hcw; exact absurd hcw Bool.false_ne_true
    | some z =>
      rw [hd, Option.elim_some, Bool.and_eq_true] at hcw
      have hθz : (θ.iExs (Fin m)).Realize ![a, b] :=
        Formula.realize_iExs.mpr ⟨z, (hθ_real a b z).mp hcw.1⟩
      have hclose := hX a b hθz
      by_cases hab : a ∈ X ∨ b ∈ X
      · have hguard : (encMem a XL || encMem b XL) = true := by
          rw [Bool.or_eq_true, hencMem_iff, hencMem_iff, Finset.mem_toList, Finset.mem_toList]
          exact hab
        have hmem : (a, b) ∈ hardPairs := by
          have h2 := hcw.2
          rw [hguard, Bool.cond_true, hencPairMem_iff] at h2
          exact h2
        have hsucc : succFn M a = b := (hhard_iff a b hab).mpr hmem
        rw [← hsucc, ← intShift_one M a, chainDist_intShift_right, Int.natAbs_one, Nat.cast_le]
        exact le_max_right r₀ 1
      · rcases hclose with hle | haX | hbX
        · exact hle.trans (Nat.cast_le.mpr (le_max_left r₀ 1))
        · exact absurd (Or.inl haX) hab
        · exact absurd (Or.inr hbX) hab
  · intro a b w hcw
    dsimp only [checkPred, checkSucc] at hcw
    cases hd : @Encodable.decode (Fin m → M) Primcodable.toEncodable w with
    | none => rw [hd, Option.elim_none] at hcw; exact absurd hcw Bool.false_ne_true
    | some z =>
      rw [hd, Option.elim_some, Bool.and_eq_true] at hcw
      have hθz : (θ.iExs (Fin m)).Realize ![b, a] :=
        Formula.realize_iExs.mpr ⟨z, (hθ_real b a z).mp hcw.1⟩
      have hclose := hX b a hθz
      rw [chainDist_comm a b]
      by_cases hba : b ∈ X ∨ a ∈ X
      · have hguard : (encMem b XL || encMem a XL) = true := by
          rw [Bool.or_eq_true, hencMem_iff, hencMem_iff, Finset.mem_toList, Finset.mem_toList]
          exact hba
        have hmem : (b, a) ∈ hardPairs := by
          have h2 := hcw.2
          rw [hguard, Bool.cond_true, hencPairMem_iff] at h2
          exact h2
        have hsucc : succFn M b = a := (hhard_iff b a hba).mpr hmem
        rw [← hsucc, ← intShift_one M b, chainDist_intShift_right, Int.natAbs_one, Nat.cast_le]
        exact le_max_right r₀ 1
      · rcases hclose with hle | hbX | haX
        · exact hle.trans (Nat.cast_le.mpr (le_max_left r₀ 1))
        · exact absurd (Or.inl hbX) hba
        · exact absurd (Or.inr haX) hba

end ClosenessAndAlg1

end Papers.arxiv_2309_11598
