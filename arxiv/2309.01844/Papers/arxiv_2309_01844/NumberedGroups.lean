module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Papers.arxiv_2309_01844.Defs
import PaperLib.Computability.EffectiveAlgebra.Basic

/-!
# Numbered Computable Abelian Groups, Subgroups, and Isomorphism Indices

Numbered computable abelian groups $\mathcal{G}_e$, computable subgroups $C_a \le \mathcal{G}_e$,
partial recursive group arithmetic, subgroup restriction indices, computable group isomorphism
indices $\varphi_i$, finite generator-list predicates, and uniform numbering transport from
computable bijections $\mathbb{N} \simeq G_a$, formalizing the group-numbering framework of
Layth Al-Hellawi, Rachael Alvir, Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's
Cancellation Theorem"* (`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.IsCompAbelianGroupIndex`, `Papers.arxiv_2309_01844.CompGroup`:
  numbered computable abelian groups $\mathcal{G}_e$ with computable domain and operations.
- `Papers.arxiv_2309_01844.evalGroupAdd`, `Papers.arxiv_2309_01844.evalGroupNeg`,
  `Papers.arxiv_2309_01844.evalGroupSub`, `Papers.arxiv_2309_01844.evalGroupNSMul`,
  `Papers.arxiv_2309_01844.evalGroupZSMul`: uniform partial recursive group arithmetic.
- `Papers.arxiv_2309_01844.IsCompSubgroupIndex`, `Papers.arxiv_2309_01844.compSubgroup`:
  computable subsets $C_a$ forming subgroups of $\mathcal{G}_e$.
- `Papers.arxiv_2309_01844.restrictGroupIndex`, `Papers.arxiv_2309_01844.restrictGroupAddEquiv`:
  restricting $\mathcal{G}_e$ to a computable subgroup domain $C_h$.
- `Papers.arxiv_2309_01844.IsGroupIsoIndex`, `Papers.arxiv_2309_01844.idGroupIsoIndex`,
  `Papers.arxiv_2309_01844.compIsoIndex`: computable subgroup isomorphism indices and combinators.
- `Papers.arxiv_2309_01844.IsSubgroupGeneratorList`: finite lists of codes generating a
  computable subgroup.
- `Papers.arxiv_2309_01844.exists_groupIndex_of_computable_equiv`,
  `Papers.arxiv_2309_01844.exists_subgroupIndex_of_computablePred`: uniform construction of
  numbered computable abelian group and subgroup indices from computable bijections.

## Source correspondence

- Numbered computable abelian groups $\mathcal{G}_e$, computable subgroups $C_a, C_b, C_g, C_h$,
  and partial recursive isomorphisms $\varphi_i$:
  `Draft2.tex`, lines 90–142 (`arXiv:2309.01844`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 2.2).
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### Numbered computable abelian groups $\mathcal{G}_e$ -/

/-- Domain computable-set index extracted from group index `e`. -/
def groupDomIdx (e : ℕ) : ℕ := e.unpair.1

/-- Addition partial-recursive index extracted from group index `e`. -/
def groupAddIdx (e : ℕ) : ℕ := e.unpair.2.unpair.1

/-- Negation partial-recursive index extracted from group index `e`. -/
def groupNegIdx (e : ℕ) : ℕ := e.unpair.2.unpair.2.unpair.1

/-- Identity element code extracted from group index `e`. -/
def groupZeroCode (e : ℕ) : ℕ := e.unpair.2.unpair.2.unpair.2

/-- Packs `(e_dom, e_add, e_neg, z₀)` into a single natural-number group index `e`. -/
def mkGroupIndex (eDom eAdd eNeg z₀ : ℕ) : ℕ :=
  Nat.pair eDom (Nat.pair eAdd (Nat.pair eNeg z₀))

@[simp]
theorem groupDomIdx_mkGroupIndex (d a n z : ℕ) : groupDomIdx (mkGroupIndex d a n z) = d := by
  simp [groupDomIdx, mkGroupIndex]

@[simp]
theorem groupAddIdx_mkGroupIndex (d a n z : ℕ) : groupAddIdx (mkGroupIndex d a n z) = a := by
  simp [groupAddIdx, mkGroupIndex]

@[simp]
theorem groupNegIdx_mkGroupIndex (d a n z : ℕ) : groupNegIdx (mkGroupIndex d a n z) = n := by
  simp [groupNegIdx, mkGroupIndex]

@[simp]
theorem groupZeroCode_mkGroupIndex (d a n z : ℕ) : groupZeroCode (mkGroupIndex d a n z) = z := by
  simp [groupZeroCode, mkGroupIndex]

/-- `groupDomIdx` is primitive recursive. -/
theorem primrec_groupDomIdx : Primrec groupDomIdx := Primrec.fst.comp Primrec.unpair

/-- `groupAddIdx` is primitive recursive. -/
theorem primrec_groupAddIdx : Primrec groupAddIdx :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

/-- `groupNegIdx` is primitive recursive. -/
theorem primrec_groupNegIdx : Primrec groupNegIdx :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

/-- `groupZeroCode` is primitive recursive. -/
theorem primrec_groupZeroCode : Primrec groupZeroCode :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

/-- `mkGroupIndex` is primitive recursive in its 4-tuple of indices. -/
theorem primrec_mkGroupIndex :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ ↦ mkGroupIndex p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec₂.natPair.comp Primrec.fst <|
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) <|
      Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

/-- `IsCompAbelianGroupIndex e` holds when `e` specifies a computable domain
`compSet (groupDomIdx e)` together with an abelian group structure on that domain whose identity,
addition, and negation are computed by `groupZeroCode e`, `groupAddIdx e`, and `groupNegIdx e`. -/
def IsCompAbelianGroupIndex (e : ℕ) : Prop :=
  IsCompSetIndex (groupDomIdx e) ∧
    ∃ inst : AddCommGroup (compSet (groupDomIdx e)),
      (@Zero.zero _ inst.toZero).val = groupZeroCode e ∧
      (∀ x y : compSet (groupDomIdx e),
        evalCode (groupAddIdx e) (Nat.pair x.val y.val) =
          Part.some (@HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd) x y).val) ∧
      (∀ x : compSet (groupDomIdx e),
        evalCode (groupNegIdx e) x.val = Part.some (@Neg.neg _ inst.toNeg x).val)

theorem IsCompAbelianGroupIndex.dom_isCompSetIndex {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    IsCompSetIndex (groupDomIdx e) := he.1

/-- Carrier type of the numbered computable abelian group $\mathcal{G}_e$ given `he`. -/
@[ext]
structure CompGroup {e : ℕ} (he : IsCompAbelianGroupIndex e) where
  /-- Natural-number code of the element in `ℕ`. -/
  val : ℕ
  /-- Membership of `val` in the computable domain `compSet (groupDomIdx e)`. -/
  property : val ∈ compSet (groupDomIdx e)

/-- Decidable equality on `CompGroup he` inherited from natural-number codes. -/
instance instDecidableEqCompGroup {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    DecidableEq (CompGroup he) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) CompGroup.ext_iff.symm

/-- Canonical bijection between `CompGroup he` and the domain subtype `compSet (groupDomIdx e)`. -/
def CompGroup.equivSubtype {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    CompGroup he ≃ compSet (groupDomIdx e) where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem CompGroup.equivSubtype_val {e : ℕ} (he : IsCompAbelianGroupIndex e) (x : CompGroup he) :
    (CompGroup.equivSubtype he x).val = x.val := by rfl

@[simp]
theorem CompGroup.equivSubtype_symm_val {e : ℕ} (he : IsCompAbelianGroupIndex e)
    (x : compSet (groupDomIdx e)) : ((CompGroup.equivSubtype he).symm x).val = x.val := by rfl

/-- Underlying `AddCommGroup` on `compSet (groupDomIdx e)` witnessed by `he`. -/
@[instance_reducible]
noncomputable def chosenDomGroup {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    AddCommGroup (compSet (groupDomIdx e)) := by
  exact he.2.choose

/-- Canonical `AddCommGroup` structure on `CompGroup he` induced by `e`. -/
noncomputable instance instAddCommGroupCompGroup {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    AddCommGroup (CompGroup he) :=
  let _ : AddCommGroup (compSet (groupDomIdx e)) := chosenDomGroup he
  (CompGroup.equivSubtype he).addCommGroup

@[simp]
theorem CompGroup.zero_val {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    (0 : CompGroup he).val = groupZeroCode e := by
  exact he.2.choose_spec.1

theorem CompGroup.zero_mem_dom {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    groupZeroCode e ∈ compSet (groupDomIdx e) := by
  rw [← CompGroup.zero_val he]
  exact (0 : CompGroup he).property

@[simp]
theorem CompGroup.evalCode_add {e : ℕ} (he : IsCompAbelianGroupIndex e) (x y : CompGroup he) :
    evalCode (groupAddIdx e) (Nat.pair x.val y.val) = Part.some (x + y).val := by
  exact he.2.choose_spec.2.1 ⟨x.val, x.property⟩ ⟨y.val, y.property⟩

@[simp]
theorem CompGroup.evalCode_neg {e : ℕ} (he : IsCompAbelianGroupIndex e) (x : CompGroup he) :
    evalCode (groupNegIdx e) x.val = Part.some (-x).val := by
  exact he.2.choose_spec.2.2 ⟨x.val, x.property⟩

/-- Uniform partial recursive evaluation of addition in $\mathcal{G}_e$. -/
def evalGroupAdd (e x y : ℕ) : Part ℕ :=
  evalCode (groupAddIdx e) (Nat.pair x y)

/-- Uniform partial recursive evaluation of negation in $\mathcal{G}_e$. -/
def evalGroupNeg (e x : ℕ) : Part ℕ :=
  evalCode (groupNegIdx e) x

/-- Uniform partial recursive evaluation of subtraction in $\mathcal{G}_e$. -/
def evalGroupSub (e x y : ℕ) : Part ℕ :=
  (evalGroupNeg e y).bind (evalGroupAdd e x)

/-- Uniform partial recursive evaluation of `n • x` (`n : ℕ`) in $\mathcal{G}_e$. -/
def evalGroupNSMul (e : ℕ) : ℕ → ℕ → Part ℕ
  | 0, _ => Part.some (groupZeroCode e)
  | n + 1, x => (evalGroupNSMul e n x).bind (evalGroupAdd e x)

/-- Uniform partial recursive evaluation of `z • x` (`z : ℤ`) in $\mathcal{G}_e$. -/
def evalGroupZSMul (e : ℕ) (z : ℤ) (x : ℕ) : Part ℕ :=
  match z with
  | Int.ofNat n => evalGroupNSMul e n x
  | Int.negSucc n => (evalGroupNSMul e (n + 1) x).bind (evalGroupNeg e)

@[simp]
theorem evalGroupAdd_val {e : ℕ} (he : IsCompAbelianGroupIndex e) (x y : CompGroup he) :
    evalGroupAdd e x.val y.val = Part.some (x + y).val :=
  CompGroup.evalCode_add he x y

@[simp]
theorem evalGroupNeg_val {e : ℕ} (he : IsCompAbelianGroupIndex e) (x : CompGroup he) :
    evalGroupNeg e x.val = Part.some (-x).val :=
  CompGroup.evalCode_neg he x

@[simp]
theorem evalGroupSub_val {e : ℕ} (he : IsCompAbelianGroupIndex e) (x y : CompGroup he) :
    evalGroupSub e x.val y.val = Part.some (x - y).val := by
  simp [evalGroupSub, sub_eq_add_neg]

@[simp]
theorem evalGroupNSMul_val {e : ℕ} (he : IsCompAbelianGroupIndex e) (n : ℕ) (x : CompGroup he) :
    evalGroupNSMul e n x.val = Part.some (n • x).val := by
  induction n with
  | zero => simp [evalGroupNSMul]
  | succ n ih => simp [evalGroupNSMul, ih, succ_nsmul']

@[simp]
theorem evalGroupZSMul_val {e : ℕ} (he : IsCompAbelianGroupIndex e) (z : ℤ) (x : CompGroup he) :
    evalGroupZSMul e z x.val = Part.some (z • x).val := by
  cases z with
  | ofNat n => simp [evalGroupZSMul]
  | negSucc n => simp [evalGroupZSMul]

/-- `evalGroupAdd` is partial recursive in `(e, x, y)`. -/
theorem partrec_evalGroupAdd : Partrec (fun p : ℕ × ℕ × ℕ ↦ evalGroupAdd p.1 p.2.1 p.2.2) :=
  partrec₂_evalCode.comp (primrec_groupAddIdx.comp Primrec.fst).to_comp
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp

/-- `evalGroupNeg` is partial recursive in `(e, x)`. -/
theorem partrec_evalGroupNeg : Partrec (fun p : ℕ × ℕ ↦ evalGroupNeg p.1 p.2) :=
  partrec₂_evalCode.comp (primrec_groupNegIdx.comp Primrec.fst).to_comp Computable.snd

private def subCode (e x y : ℕ) : Nat.Partrec.Code :=
  Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code (groupAddIdx e))
    (Nat.Partrec.Code.pair (Nat.Partrec.Code.const x)
      (Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code (groupNegIdx e))
        (Nat.Partrec.Code.const y)))

private theorem eval_comp_pair (c₁ c₂ c₃ : Nat.Partrec.Code) :
    (c₃.comp (c₁.pair c₂)).eval 0 =
      (c₁.eval 0).bind fun a ↦ (c₂.eval 0).bind fun b ↦ c₃.eval (Nat.pair a b) := by
  refine Part.ext fun z ↦ ?_
  change z ∈ (((c₁.eval 0).map Nat.pair <*> c₂.eval 0).bind fun p ↦ c₃.eval p) ↔ _
  simp [Seq.seq]

private theorem eval_comp_unary (c₁ c₂ : Nat.Partrec.Code) :
    (c₂.comp c₁).eval 0 = (c₁.eval 0).bind fun a ↦ c₂.eval a :=
  rfl

private theorem eval_subCode (e x y : ℕ) : (subCode e x y).eval 0 = evalGroupSub e x y := by
  rw [subCode, eval_comp_pair, Nat.Partrec.Code.eval_const, Part.bind_some, eval_comp_unary,
    Nat.Partrec.Code.eval_const, Part.bind_some]
  have hadd : evalGroupAdd e x =
      fun b ↦ (ofNat Nat.Partrec.Code (groupAddIdx e)).eval (Nat.pair x b) :=
    funext fun b ↦ by rw [evalGroupAdd, evalCode_def]
  rw [← hadd, evalGroupSub, evalGroupNeg, evalCode_def]

/-- `evalGroupSub` is partial recursive in `(e, x, y)`. -/
theorem partrec_evalGroupSub : Partrec (fun p : ℕ × ℕ × ℕ ↦ evalGroupSub p.1 p.2.1 p.2.2) := by
  have hcode : Primrec (fun p : ℕ × ℕ × ℕ ↦ subCode p.1 p.2.1 p.2.2) :=
    Nat.Partrec.Code.primrec₂_comp.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp (primrec_groupAddIdx.comp Primrec.fst))
      (Nat.Partrec.Code.primrec₂_pair.comp
        (Nat.Partrec.Code.primrec_const.comp (Primrec.fst.comp Primrec.snd))
        (Nat.Partrec.Code.primrec₂_comp.comp
          ((Primrec.ofNat Nat.Partrec.Code).comp (primrec_groupNegIdx.comp Primrec.fst))
          (Nat.Partrec.Code.primrec_const.comp (Primrec.snd.comp Primrec.snd))))
  exact (Nat.Partrec.Code.eval_part.comp hcode.to_comp (Computable.const 0)).of_eq
    fun ⟨e, x, y⟩ ↦ eval_subCode e x y

private def nsmulCode (e n x : ℕ) : Nat.Partrec.Code :=
  (fun c ↦
    Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code (groupAddIdx e))
      (Nat.Partrec.Code.pair (Nat.Partrec.Code.const x) c))^[n]
    (Nat.Partrec.Code.const (groupZeroCode e))

private theorem primrec_nsmulCode : Primrec (fun p : ℕ × ℕ × ℕ ↦ nsmulCode p.1 p.2.1 p.2.2) :=
  Primrec.nat_iterate (Primrec.fst.comp Primrec.snd)
    (Nat.Partrec.Code.primrec_const.comp (primrec_groupZeroCode.comp Primrec.fst))
    (Nat.Partrec.Code.primrec₂_comp.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp (primrec_groupAddIdx.comp
        (Primrec.fst.comp Primrec.fst)))
      (Nat.Partrec.Code.primrec₂_pair.comp
        (Nat.Partrec.Code.primrec_const.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd))

private theorem eval_nsmulCode (e n x : ℕ) : (nsmulCode e n x).eval 0 = evalGroupNSMul e n x := by
  induction n with
  | zero => simp [nsmulCode, Nat.Partrec.Code.eval_const, evalGroupNSMul]
  | succ n ih =>
    have hstep : nsmulCode e (n + 1) x =
        (ofNat Nat.Partrec.Code (groupAddIdx e)).comp
          ((Nat.Partrec.Code.const x).pair (nsmulCode e n x)) := by
      simp [nsmulCode, Function.iterate_succ_apply']
    rw [hstep, eval_comp_pair, Nat.Partrec.Code.eval_const, ih, Part.bind_some]
    have hadd : evalGroupAdd e x =
        fun b ↦ (ofNat Nat.Partrec.Code (groupAddIdx e)).eval (Nat.pair x b) :=
      funext fun b ↦ by rw [evalGroupAdd, evalCode_def]
    rw [← hadd, evalGroupNSMul]

/-- `evalGroupNSMul` is partial recursive in `(e, n, x)`. -/
theorem partrec_evalGroupNSMul :
    Partrec (fun p : ℕ × ℕ × ℕ ↦ evalGroupNSMul p.1 p.2.1 p.2.2) :=
  (Nat.Partrec.Code.eval_part.comp primrec_nsmulCode.to_comp (Computable.const 0)).of_eq
    fun ⟨e, n, x⟩ ↦ eval_nsmulCode e n x

private def intEquivNatSum : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun := Sum.elim Int.ofNat Int.negSucc
  left_inv z := by cases z <;> rfl
  right_inv s := by cases s <;> rfl

private theorem computable_intEquivNatSum : Computable intEquivNatSum := by
  refine Equiv.computable_symm_of_computable (e := intEquivNatSum.symm) ?_
  have hinl : Computable₂ (fun (_ : ℕ ⊕ ℕ) (n : ℕ) ↦ Int.ofNat n) :=
    (computable_natCast.comp Computable.snd).to₂
  have hneg1 : Computable (fun n : ℕ ↦ Int.negSucc n) :=
    (Computable.neg (computable_natCast.comp Primrec.succ.to_comp)).of_eq fun n ↦ by
      simp [Int.negSucc_eq]
  have hinr : Computable₂ (fun (_ : ℕ ⊕ ℕ) (n : ℕ) ↦ Int.negSucc n) :=
    (hneg1.comp Computable.snd).to₂
  exact (Computable.sumCasesOn Computable.id hinl hinr).of_eq fun s ↦ by
    cases s <;> rfl

private def zsmulSumCode (e : ℕ) (s : ℕ ⊕ ℕ) (x : ℕ) : Nat.Partrec.Code :=
  Sum.casesOn s (fun n ↦ nsmulCode e n x) fun n ↦
    Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code (groupNegIdx e)) (nsmulCode e (n + 1) x)

private theorem primrec_zsmulSumCode :
    Primrec (fun p : ℕ × (ℕ ⊕ ℕ) × ℕ ↦ zsmulSumCode p.1 p.2.1 p.2.2) := by
  have hl : Primrec₂ (fun (p : ℕ × (ℕ ⊕ ℕ) × ℕ) (n : ℕ) ↦ nsmulCode p.1 n p.2.2) :=
    (primrec_nsmulCode.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
  have hr : Primrec₂ (fun (p : ℕ × (ℕ ⊕ ℕ) × ℕ) (n : ℕ) ↦
      Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code (groupNegIdx p.1))
        (nsmulCode p.1 (n + 1) p.2.2)) :=
    (Nat.Partrec.Code.primrec₂_comp.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp (primrec_groupNegIdx.comp
        (Primrec.fst.comp Primrec.fst)))
      (primrec_nsmulCode.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.succ.comp Primrec.snd).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).to₂
  exact Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd) hl hr

private theorem partrec_eval_zsmulSumCode :
    Partrec (fun p : ℕ × (ℕ ⊕ ℕ) × ℕ ↦ (zsmulSumCode p.1 p.2.1 p.2.2).eval 0) :=
  Nat.Partrec.Code.eval_part.comp primrec_zsmulSumCode.to_comp (Computable.const 0)

/-- `evalGroupZSMul` is partial recursive in `(e, z, x)`. -/
theorem partrec_evalGroupZSMul :
    Partrec (fun p : ℕ × ℤ × ℕ ↦ evalGroupZSMul p.1 p.2.1 p.2.2) := by
  have hmap : Computable (fun p : ℕ × ℤ × ℕ ↦ (p.1, intEquivNatSum p.2.1, p.2.2)) :=
    Computable.fst.pair
      ((computable_intEquivNatSum.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd))
  refine (Partrec.comp partrec_eval_zsmulSumCode hmap).of_eq fun ⟨e, z, x⟩ ↦ ?_
  cases z with
  | ofNat n =>
    exact eval_nsmulCode e n x
  | negSucc n =>
    have hz : zsmulSumCode e (intEquivNatSum (Int.negSucc n)) x =
        (ofNat Nat.Partrec.Code (groupNegIdx e)).comp (nsmulCode e (n + 1) x) := rfl
    have hneg : evalGroupNeg e = fun b ↦ (ofNat Nat.Partrec.Code (groupNegIdx e)).eval b :=
      funext fun b ↦ by rw [evalGroupNeg, evalCode_def]
    change (zsmulSumCode e (intEquivNatSum (Int.negSucc n)) x).eval 0 =
      (evalGroupNSMul e (n + 1) x).bind (evalGroupNeg e)
    rw [hz, eval_comp_unary, eval_nsmulCode, ← hneg]

/-! ### Computable subgroups $C_a \le \mathcal{G}_e$ and computable isomorphisms -/

/-- `IsCompSubgroupIndex he a` holds when $C_a$ is a computable subset of the domain of
$\mathcal{G}_e$ that forms an additive subgroup under the inherited group operation. -/
def IsCompSubgroupIndex {e : ℕ} (he : IsCompAbelianGroupIndex e) (a : ℕ) : Prop :=
  IsCompSetIndex a ∧ compSet a ⊆ compSet (groupDomIdx e) ∧
    ∃ A : AddSubgroup (CompGroup he), ∀ x : CompGroup he, x ∈ A ↔ x.val ∈ compSet a

theorem IsCompSubgroupIndex.isCompSetIndex {e a : ℕ} {he : IsCompAbelianGroupIndex e}
    (ha : IsCompSubgroupIndex he a) : IsCompSetIndex a := ha.1

theorem IsCompSubgroupIndex.subset_dom {e a : ℕ} {he : IsCompAbelianGroupIndex e}
    (ha : IsCompSubgroupIndex he a) : compSet a ⊆ compSet (groupDomIdx e) := ha.2.1

/-- Canonical `AddSubgroup (CompGroup he)` represented by a valid computable-subgroup index `a`. -/
noncomputable def compSubgroup {e : ℕ} (he : IsCompAbelianGroupIndex e) {a : ℕ}
    (ha : IsCompSubgroupIndex he a) : AddSubgroup (CompGroup he) :=
  ha.2.2.choose

@[simp]
theorem mem_compSubgroup_iff {e : ℕ} {he : IsCompAbelianGroupIndex e} {a : ℕ}
    {ha : IsCompSubgroupIndex he a} (x : CompGroup he) :
    x ∈ compSubgroup he ha ↔ x.val ∈ compSet a :=
  ha.2.2.choose_spec x

theorem zero_mem_compSubgroup_set {e a : ℕ} {he : IsCompAbelianGroupIndex e}
    (ha : IsCompSubgroupIndex he a) : groupZeroCode e ∈ compSet a := by
  have h0 : (0 : CompGroup he) ∈ compSubgroup he ha := (compSubgroup he ha).zero_mem
  rwa [mem_compSubgroup_iff, CompGroup.zero_val] at h0

/-- Restricts a numbered computable abelian group index `e` to a computable subgroup domain `h`. -/
def restrictGroupIndex (e h : ℕ) : ℕ :=
  mkGroupIndex h (groupAddIdx e) (groupNegIdx e) (groupZeroCode e)

theorem restrictGroupIndex_def (e h : ℕ) :
    restrictGroupIndex e h =
      mkGroupIndex h (groupAddIdx e) (groupNegIdx e) (groupZeroCode e) := by rfl

/-- `restrictGroupIndex` is primitive recursive. -/
theorem primrec₂_restrictGroupIndex : Primrec₂ restrictGroupIndex :=
  primrec_mkGroupIndex.comp <|
    Primrec.snd.pair <|
      (primrec_groupAddIdx.comp Primrec.fst).pair <|
        (primrec_groupNegIdx.comp Primrec.fst).pair (primrec_groupZeroCode.comp Primrec.fst)

/-- Restricting $\mathcal{G}_e$ to a computable subgroup $C_h$ yields a valid computable abelian
group index. -/
theorem isCompAbelianGroupIndex_restrictGroupIndex {e h : ℕ} (he : IsCompAbelianGroupIndex e)
    (hh : IsCompSubgroupIndex he h) : IsCompAbelianGroupIndex (restrictGroupIndex e h) := by
  refine ⟨by simpa [restrictGroupIndex] using hh.isCompSetIndex, ?_⟩
  let eqv : compSet (groupDomIdx (restrictGroupIndex e h)) ≃ compSubgroup he hh :=
    { toFun := fun x ↦
        have hx : x.val ∈ compSet h := by simpa [restrictGroupIndex] using x.property
        ⟨⟨x.val, hh.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩
      invFun := fun y ↦
        ⟨y.1.val, by simpa [restrictGroupIndex] using (mem_compSubgroup_iff _).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨eqv.addCommGroup, ?_, ?_, ?_⟩
  · change (0 : compSubgroup he hh).1.val = groupZeroCode (restrictGroupIndex e h)
    simp [restrictGroupIndex]
  · intro x y
    change evalCode (groupAddIdx (restrictGroupIndex e h)) (Nat.pair x.val y.val) =
      Part.some (eqv x + eqv y).1.val
    simp only [restrictGroupIndex, groupAddIdx_mkGroupIndex]
    exact CompGroup.evalCode_add he (eqv x).1 (eqv y).1
  · intro x
    change evalCode (groupNegIdx (restrictGroupIndex e h)) x.val = Part.some (-eqv x).1.val
    simp only [restrictGroupIndex, groupNegIdx_mkGroupIndex]
    exact CompGroup.evalCode_neg he (eqv x).1

/-- Canonical isomorphism between `CompGroup` of `restrictGroupIndex e h` and `compSubgroup he hh`.
-/
noncomputable def restrictGroupAddEquiv {e h : ℕ} (he : IsCompAbelianGroupIndex e)
    (hh : IsCompSubgroupIndex he h) :
    CompGroup (isCompAbelianGroupIndex_restrictGroupIndex he hh) ≃+ compSubgroup he hh where
  toFun x :=
    have hx : x.val ∈ compSet h := by simpa [restrictGroupIndex] using x.property
    ⟨⟨x.val, hh.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩
  invFun y := ⟨y.1.val, by simpa [restrictGroupIndex] using (mem_compSubgroup_iff _).mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    ext
    have h1 := CompGroup.evalCode_add (isCompAbelianGroupIndex_restrictGroupIndex he hh) x y
    simp only [restrictGroupIndex, groupAddIdx_mkGroupIndex] at h1
    have h2 := CompGroup.evalCode_add he
      ⟨x.val, hh.subset_dom (by simpa [restrictGroupIndex] using x.property)⟩
      ⟨y.val, hh.subset_dom (by simpa [restrictGroupIndex] using y.property)⟩
    exact Part.some_injective (h1.symm.trans h2)

@[simp]
theorem restrictGroupAddEquiv_val {e h : ℕ} (he : IsCompAbelianGroupIndex e)
    (hh : IsCompSubgroupIndex he h)
    (x : CompGroup (isCompAbelianGroupIndex_restrictGroupIndex he hh)) :
    (restrictGroupAddEquiv he hh x).1.val = x.val := by rfl

/-- `IsGroupIsoIndex he hg hh idx` holds when $\varphi_{\mathrm{idx}}$ computes an additive group
isomorphism from `compSubgroup he hg` onto `compSubgroup he hh`. -/
def IsGroupIsoIndex {e : ℕ} (he : IsCompAbelianGroupIndex e) {g h : ℕ}
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h) (idx : ℕ) : Prop :=
  ∃ φ : compSubgroup he hg ≃+ compSubgroup he hh,
    ∀ x : compSubgroup he hg, evalCode idx x.1.val = Part.some (φ x).1.val

theorem isGroupIsoIndex_def {e : ℕ} (he : IsCompAbelianGroupIndex e) {g h : ℕ}
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h) (idx : ℕ) :
    IsGroupIsoIndex he hg hh idx =
      ∃ φ : compSubgroup he hg ≃+ compSubgroup he hh,
        ∀ x : compSubgroup he hg, evalCode idx x.1.val = Part.some (φ x).1.val := by rfl

/-- Code of the identity function `x ↦ x`, serving as an isomorphism index whenever `G = H`. -/
def idGroupIsoIndex : ℕ :=
  encode Nat.Partrec.Code.id

theorem idGroupIsoIndex_def : idGroupIsoIndex = encode Nat.Partrec.Code.id := by rfl

@[simp]
theorem evalCode_idGroupIsoIndex (x : ℕ) : evalCode idGroupIsoIndex x = Part.some x := by
  simp [idGroupIsoIndex, Nat.Partrec.Code.eval_id]

theorem isGroupIsoIndex_id {e g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (heq : compSubgroup he hg = compSubgroup he hh) :
    IsGroupIsoIndex he hg hh idGroupIsoIndex := by
  refine ⟨{ toFun := fun x ↦ ⟨x.1, heq ▸ x.2⟩
            invFun := fun y ↦ ⟨y.1, heq.symm ▸ y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl }, fun x ↦ ?_⟩
  exact evalCode_idGroupIsoIndex x.1.val

/-- Uniform composition of partial-recursive indices: `φ_{compIsoIndex i₁ i₂} = φ_{i₂} ∘ φ_{i₁}`.
-/
def compIsoIndex (i₁ i₂ : ℕ) : ℕ :=
  encode (Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code i₂) (ofNat Nat.Partrec.Code i₁))

theorem compIsoIndex_def (i₁ i₂ : ℕ) :
    compIsoIndex i₁ i₂ =
      encode (Nat.Partrec.Code.comp (ofNat Nat.Partrec.Code i₂) (ofNat Nat.Partrec.Code i₁)) := by
  rfl

/-- `compIsoIndex` is primitive recursive. -/
theorem primrec₂_compIsoIndex : Primrec₂ compIsoIndex :=
  Primrec.encode.comp <|
    Nat.Partrec.Code.primrec₂_comp.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)

/-- `compIsoIndex` is computable. -/
theorem computable₂_compIsoIndex : Computable₂ compIsoIndex :=
  primrec₂_compIsoIndex.to_comp

@[simp]
theorem evalCode_compIsoIndex (i₁ i₂ x : ℕ) :
    evalCode (compIsoIndex i₁ i₂) x = (evalCode i₁ x).bind (evalCode i₂) := by
  rw [compIsoIndex, evalCode_encode, evalCode_def, evalCode_def]
  rfl

/-- `compIsoIndex` composes computable group isomorphisms `G₁ ≃+ G₂` and `G₂ ≃+ G₃`. -/
theorem IsGroupIsoIndex.trans {e g₁ g₂ g₃ i₁ i₂ : ℕ} {he : IsCompAbelianGroupIndex e}
    {hg₁ : IsCompSubgroupIndex he g₁} {hg₂ : IsCompSubgroupIndex he g₂}
    {hg₃ : IsCompSubgroupIndex he g₃} (h₁ : IsGroupIsoIndex he hg₁ hg₂ i₁)
    (h₂ : IsGroupIsoIndex he hg₂ hg₃ i₂) :
    IsGroupIsoIndex he hg₁ hg₃ (compIsoIndex i₁ i₂) := by
  rcases h₁ with ⟨φ₁, hφ₁⟩
  rcases h₂ with ⟨φ₂, hφ₂⟩
  refine ⟨φ₁.trans φ₂, fun x ↦ ?_⟩
  rw [evalCode_compIsoIndex, hφ₁ x]
  exact (Part.bind_some _ (fun y ↦ evalCode i₂ y)).trans (hφ₂ (φ₁ x))

/-- `IsSubgroupGeneratorList he ha gens` holds when every code in `gens` belongs to $C_a$ and the
corresponding elements generate the subgroup `compSubgroup he ha`. -/
def IsSubgroupGeneratorList {e : ℕ} (he : IsCompAbelianGroupIndex e) {a : ℕ}
    (ha : IsCompSubgroupIndex he a) (gens : List ℕ) : Prop :=
  (∀ c ∈ gens, c ∈ compSet a) ∧
    AddSubgroup.closure {x : CompGroup he | x.val ∈ gens} = compSubgroup he ha

theorem isSubgroupGeneratorList_def {e : ℕ} (he : IsCompAbelianGroupIndex e) {a : ℕ}
    (ha : IsCompSubgroupIndex he a) (gens : List ℕ) :
    IsSubgroupGeneratorList he ha gens =
      ((∀ c ∈ gens, c ∈ compSet a) ∧
        AddSubgroup.closure {x : CompGroup he | x.val ∈ gens} =
          compSubgroup he ha) := by rfl

/-! ### Numbered computable groups from bijections $\mathbb{N} \simeq G_a$ -/

/-- Uniformly constructs computable abelian group indices `eIdx a` with domain `Set.univ` from a
computable family of group operations transported along bijections `ν a : ℕ ≃ G a`. -/
theorem exists_groupIndex_of_computable_equiv {α : Type*} [Primcodable α] {G : α → Type*}
    [∀ a, AddCommGroup (G a)] (ν : ∀ a, ℕ ≃ G a) {zeroCode : α → ℕ} {addCode : α → ℕ × ℕ → ℕ}
    {negCode : α → ℕ → ℕ} (hzero_comp : Computable zeroCode) (hadd_comp : Computable₂ addCode)
    (hneg_comp : Computable₂ negCode) (hzero : ∀ a, ν a (zeroCode a) = 0)
    (hadd : ∀ a i j, ν a (addCode a (i, j)) = ν a i + ν a j)
    (hneg : ∀ a i, ν a (negCode a i) = -ν a i) :
    ∃ eIdx : α → ℕ, Computable eIdx ∧
      ∃ he : ∀ a, IsCompAbelianGroupIndex (eIdx a),
        (∀ a, compSet (groupDomIdx (eIdx a)) = Set.univ) ∧
        ∃ eqv : ∀ a, CompGroup (he a) ≃+ G a,
          ∀ a (x : CompGroup (he a)), eqv a x = ν a x.val := by
  have huniv_pred : ComputablePred (· ∈ (Set.univ : Set ℕ)) := by
    rw [ComputablePred.computable_iff]
    exact ⟨fun _ ↦ true, Computable.const true, funext fun _ ↦ propext (by simp)⟩
  obtain ⟨uDom, huDom, huMem⟩ := exists_single_compSetIndex huniv_pred
  obtain ⟨addIdx, haddIdx, haddEval⟩ := exists_computable_index_of_partrec₂
    (f := fun (a : α) (p : ℕ) ↦ Part.some (addCode a p.unpair))
    (Computable.partrec (hadd_comp.comp Computable.fst (Primrec.unpair.to_comp.comp
      Computable.snd)))
  obtain ⟨negIdx, hnegIdx, hnegEval⟩ := exists_computable_index_of_partrec₂
    (f := fun (a : α) (x : ℕ) ↦ Part.some (negCode a x)) (Computable.partrec hneg_comp)
  let eIdx : α → ℕ := fun a ↦ mkGroupIndex uDom (addIdx a) (negIdx a) (zeroCode a)
  have heIdx_comp : Computable eIdx :=
    primrec_mkGroupIndex.to_comp.comp <|
      (Computable.const uDom).pair (haddIdx.pair (hnegIdx.pair hzero_comp))
  have hdom : ∀ a, compSet (groupDomIdx (eIdx a)) = Set.univ := fun a ↦ by
    simp [eIdx, huMem]
  have he : ∀ a, IsCompAbelianGroupIndex (eIdx a) := fun a ↦ by
    refine ⟨by simpa [eIdx] using huDom, ?_⟩
    let domEquiv : compSet (groupDomIdx (eIdx a)) ≃ G a :=
      { toFun := fun x ↦ ν a x.val
        invFun := fun g ↦ ⟨(ν a).symm g, by simp [hdom a]⟩
        left_inv := fun x ↦ Subtype.ext ((ν a).symm_apply_apply x.val)
        right_inv := fun g ↦ (ν a).apply_symm_apply g }
    refine ⟨domEquiv.addCommGroup, ?_, ?_, ?_⟩
    · change (ν a).symm 0 = groupZeroCode (eIdx a)
      simp [eIdx, ← hzero a]
    · intro x y
      simp only [eIdx, groupAddIdx_mkGroupIndex, haddEval, Nat.unpair_pair]
      congr 1
      change addCode a (x.val, y.val) = (ν a).symm (ν a x.val + ν a y.val)
      rw [← hadd a x.val y.val, Equiv.symm_apply_apply]
    · intro x
      simp only [eIdx, groupNegIdx_mkGroupIndex, hnegEval]
      congr 1
      change negCode a x.val = (ν a).symm (-ν a x.val)
      rw [← hneg a x.val, Equiv.symm_apply_apply]
  refine ⟨eIdx, heIdx_comp, he, hdom, ?_⟩
  refine ⟨fun a ↦
    { toFun := fun x ↦ ν a x.val
      invFun := fun g ↦ ⟨(ν a).symm g, by simp [hdom a]⟩
      left_inv := fun x ↦ CompGroup.ext ((ν a).symm_apply_apply x.val)
      right_inv := fun g ↦ (ν a).apply_symm_apply g
      map_add' := fun x y ↦ by
        have h1 := CompGroup.evalCode_add (he a) x y
        simp only [eIdx, groupAddIdx_mkGroupIndex, haddEval, Nat.unpair_pair] at h1
        have h2 : (x + y).val = addCode a (x.val, y.val) := Part.some_injective h1.symm
        rw [h2, hadd a] }, fun _ _ ↦ rfl⟩

/-- Uniformly constructs computable subgroup indices `sIdx a` for a family of subgroups
`S : ∀ a, AddSubgroup (G a)` whose code preimages are computable in `(a, i)`. -/
theorem exists_subgroupIndex_of_computablePred {α : Type*} [Primcodable α] {G : α → Type*}
    [∀ a, AddCommGroup (G a)] {eIdx : α → ℕ} (he : ∀ a, IsCompAbelianGroupIndex (eIdx a))
    (hdom : ∀ a, compSet (groupDomIdx (eIdx a)) = Set.univ)
    (eqv : ∀ a, CompGroup (he a) ≃+ G a) (S : ∀ a, AddSubgroup (G a))
    (hpred : ComputablePred (fun p : α × ℕ ↦
      eqv p.1 ⟨p.2, by simp [hdom p.1]⟩ ∈ S p.1)) :
    ∃ sIdx : α → ℕ, Computable sIdx ∧
      ∃ hs : ∀ a, IsCompSubgroupIndex (he a) (sIdx a),
        (∀ a x, x ∈ compSet (sIdx a) ↔ eqv a ⟨x, by simp [hdom a]⟩ ∈ S a) ∧
        ∀ a, compSubgroup (he a) (hs a) = (S a).comap (eqv a).toAddMonoidHom := by
  let P : α → ℕ → Prop := fun a x ↦ eqv a ⟨x, by simp [hdom a]⟩ ∈ S a
  obtain ⟨sIdx, hsIdx, hspec⟩ := exists_compSetIndex_of_computablePred (P := P) hpred
  have hs : ∀ a, IsCompSubgroupIndex (he a) (sIdx a) := fun a ↦
    ⟨(hspec a).1, by simp [hdom a], ⟨(S a).comap (eqv a).toAddMonoidHom, fun x ↦ by
      simp [P, (hspec a).2 x.val]⟩⟩
  refine ⟨sIdx, hsIdx, hs, fun a x ↦ (hspec a).2 x, fun a ↦ ?_⟩
  ext x
  simp [P, (hspec a).2 x.val]

end Papers.arxiv_2309_01844
