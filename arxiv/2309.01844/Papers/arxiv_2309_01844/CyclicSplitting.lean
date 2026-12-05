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

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2309_01844.Defs
public import Papers.arxiv_2309_01844.InvariantDecomposition
public import Papers.arxiv_2309_01844.NumberedGroups
import all Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Papers.arxiv_2309_01844.WalkerAlgebra

/-!
# $\mathbf{0}'$-Computable Cyclic Splitting and Quotient Isomorphism (Lemmas 2.3–2.4)

Effective $\mathbf{0}'$-computable splitting-generator search and intersection-based isomorphism
construction for cyclic Walker cancellation in numbered computable abelian groups
$\mathcal{G}_e$ (`Draft2.tex`, Section 2), formalizing:

1. Lemma 2.3: $\mathbf{0}'$-recursive search `findSplitGenerator` and
   `findUV` returning splitting generators $(u, v)$ for $G = \langle u \rangle \oplus (G \cap H)$
   and $H = \langle v \rangle \oplus (G \cap H)$ whenever cyclic splittings exist (and always
   when $A \cong B$ are torsion-free cyclic).
2. Lemma 2.4: uniform computable isomorphism index
   `cyclicInterIsoIndex` between $G$ and $H$ built from $(e, g, h, u, v)$ via integer search
   $k \in \mathbb{Z}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2309_01844.recursiveIn_ite`: oracle-computable conditional branching combinator.
- `Papers.arxiv_2309_01844.findSplitGenerator`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_findSplitGenerator`: $\mathbf{0}'$-recursive
  splitting generator search.
- `Papers.arxiv_2309_01844.findUV`, `Papers.arxiv_2309_01844.findUV_def`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_findUV`,
  `Papers.arxiv_2309_01844.findUV_spec_of_torsionFree`: Lemma 2.3.
- `Papers.arxiv_2309_01844.cyclicInterIsoIndex`,
  `Papers.arxiv_2309_01844.computable_cyclicInterIsoIndex`,
  `Papers.arxiv_2309_01844.isGroupIsoIndex_cyclicInterIsoIndex`: Lemma 2.4.

## Source correspondence

- Lemma 2.3 and Lemma 2.4:
  `Draft2.tex`, lines 219–289 (`arXiv:2309.01844`).

## Formalization Notes

- Lemma 2.3 Case 2 (`Draft2.tex`, lines 267–272) tests $u \in (G - H) \cup \{0\}$, which fails
  at $u = 0$ when $G/D \cong \mathbb{Z}$; our search separates $G \subseteq H$ ($u = 0$) from
  $G/D \cong \mathbb{Z}$ ($u \in G \setminus H$). Lemma 2.4 (`Draft2.tex`, line 288) searches
  $k \in \omega$ instead of $k \in \mathbb{Z}$; our search iterates over $\mathbb{Z}$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### $\mathbf{0}'$-recursive branching and `REPred` helpers -/

/-- Oracle-recursive conditional branching along an oracle-computable predicate. -/
theorem recursiveIn_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {P : α → Prop} [DecidablePred P] {f g : α →. β}
    (hP : ComputablePredIn O P) (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ if P a then f a else g a) := by
  obtain ⟨c, hc, hc_iff⟩ := computablePredIn_iff.mp hP
  let bTest : ℕ → Bool := fun n ↦ ((decode (α := Bool × α) n).map Prod.fst).getD false
  have hbTest : ComputableIn O bTest :=
    (Primrec.option_getD.comp
      (Primrec.option_map (Primrec.decode (α := Bool × α))
        (Primrec.fst.comp Primrec.snd).to₂)
      (Primrec.const false)).computableIn
  have hf' : RecursiveIn O (fun p : Bool × α ↦ f p.2) :=
    (RecursiveIn.bind ComputableIn.snd.recursiveIn hf).of_eq fun p ↦ Part.bind_some p.2 f
  have hg' : RecursiveIn O (fun p : Bool × α ↦ g p.2) :=
    (RecursiveIn.bind ComputableIn.snd.recursiveIn hg).of_eq fun p ↦ Part.bind_some p.2 g
  have hbranch : RecursiveIn O (fun p : Bool × α ↦ if p.1 then f p.2 else g p.2) := by
    refine (Nat.RecursiveIn.cond hbTest hf' hg').of_eq fun n ↦ ?_
    cases hd : decode (α := Bool × α) n with
    | none => dsimp only [bTest]; rw [hd]; simp
    | some p => dsimp only [bTest]; rw [hd]; cases hp1 : p.1 <;> simp [hp1]
  refine (RecursiveIn.bind (hc.pair ComputableIn.id).recursiveIn hbranch).of_eq fun a ↦ ?_
  rw [Part.bind_some]
  by_cases h : P a
  · simp [h, (hc_iff a).mp h]
  · simp [h, show c a = false by by_contra hct; exact h ((hc_iff a).mpr (by simpa using hct))]

/-- Testing `evalCode s x = Part.some 0` (complement check for `IsCompSetIndex`) is c.e. -/
theorem rePred_notMem_compSet_code :
    REPred (fun p : ℕ × ℕ ↦ (0 : ℕ) ∈ evalCode p.1 p.2) :=
  (rePred_preimage rePred_mem_evalCode
    (Computable.id.pair (Computable.const 0))).of_eq fun _ ↦ Iff.rfl

/-- Characterization of non-membership in `compSet s` via `0 ∈ evalCode s x`. -/
theorem notMem_compSet_iff_zero_mem_evalCode {s x : ℕ} (hs : IsCompSetIndex s) :
    x ∉ compSet s ↔ (0 : ℕ) ∈ evalCode s x :=
  (hs.evalCode_eq_zero_iff).symm.trans Part.eq_some_iff

private def zeroNSMulArg (p : (ℕ × ℕ) × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  ((p.1.1, p.2, p.1.2), groupZeroCode p.1.1)

private theorem computable_zeroNSMulArg : Computable zeroNSMulArg :=
  ((Computable.fst.comp Computable.fst).pair
    (Computable.snd.pair (Computable.snd.comp Computable.fst))).pair
    (primrec_groupZeroCode.to_comp.comp (Computable.fst.comp Computable.fst))

/-- Testing `groupZeroCode e ∈ evalGroupNSMul e n x` is computably enumerable. -/
theorem rePred_zero_nsmul :
    REPred (fun p : (ℕ × ℕ) × ℕ ↦ groupZeroCode p.1.1 ∈ evalGroupNSMul p.1.1 p.2 p.1.2) :=
  (rePred_preimage rePred_mem_evalGroupNSMul computable_zeroNSMulArg).of_eq fun _ ↦ Iff.rfl

/-! ### Lemma 2.3: $\mathbf{0}'$-computable splitting generators $u, v$ -/

private def IsQuotFinNontriv (e g h : ℕ) : Prop :=
  ∃ x n : ℕ, x ∈ compSet g ∧ (0 : ℕ) ∈ evalCode h x ∧ 0 < n ∧
    ∃ y ∈ evalGroupNSMul e n x, y ∈ compSet h

private def HasOutsideElem (g h : ℕ) : Prop :=
  ∃ x : ℕ, x ∈ compSet g ∧ (0 : ℕ) ∈ evalCode h x

private abbrev QFNWit := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

private def qfnE (p : QFNWit) : ℕ := p.1.1
private def qfnG (p : QFNWit) : ℕ := p.1.2.1
private def qfnH (p : QFNWit) : ℕ := p.1.2.2
private def qfnX (p : QFNWit) : ℕ := p.2.1
private def qfnN (p : QFNWit) : ℕ := p.2.2.1
private def qfnY (p : QFNWit) : ℕ := p.2.2.2

private theorem comp_qfnE : Computable qfnE := Computable.fst.comp Computable.fst
private theorem comp_qfnG : Computable qfnG :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_qfnH : Computable qfnH :=
  Computable.snd.comp (Computable.snd.comp Computable.fst)
private theorem comp_qfnX : Computable qfnX := Computable.fst.comp Computable.snd
private theorem comp_qfnN : Computable qfnN :=
  Computable.fst.comp (Computable.snd.comp Computable.snd)
private theorem comp_qfnY : Computable qfnY :=
  Computable.snd.comp (Computable.snd.comp Computable.snd)

private theorem rePred_isQuotFinNontriv_witness :
    REPred (fun p : QFNWit ↦
      p.2.1 ∈ compSet p.1.2.1 ∧ (0 : ℕ) ∈ evalCode p.1.2.2 p.2.1 ∧ 0 < p.2.2.1 ∧
        p.2.2.2 ∈ evalGroupNSMul p.1.1 p.2.2.1 p.2.1 ∧ p.2.2.2 ∈ compSet p.1.2.2) := by
  have h1 : REPred (fun p : QFNWit ↦ qfnX p ∈ compSet (qfnG p)) :=
    (rePred_preimage rePred_mem_compSet (comp_qfnG.pair comp_qfnX)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun p : QFNWit ↦ (0 : ℕ) ∈ evalCode (qfnH p) (qfnX p)) :=
    (rePred_preimage rePred_notMem_compSet_code (comp_qfnH.pair comp_qfnX)).of_eq fun _ ↦ Iff.rfl
  have h3 : REPred (fun p : QFNWit ↦ 0 < qfnN p) :=
    (Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).computablePred.to_re
  have h4 : REPred (fun p : QFNWit ↦ qfnY p ∈ evalGroupNSMul (qfnE p) (qfnN p) (qfnX p)) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      ((comp_qfnE.pair (comp_qfnN.pair comp_qfnX)).pair comp_qfnY)).of_eq fun _ ↦ Iff.rfl
  have h5 : REPred (fun p : QFNWit ↦ qfnY p ∈ compSet (qfnH p)) :=
    (rePred_preimage rePred_mem_compSet (comp_qfnH.pair comp_qfnY)).of_eq fun _ ↦ Iff.rfl
  exact (h1.and (h2.and (h3.and (h4.and h5)))).of_eq fun _ ↦ Iff.rfl

private theorem computablePredIn_isQuotFinNontriv :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun q : ℕ × ℕ × ℕ ↦ IsQuotFinNontriv q.1 q.2.1 q.2.2) := by
  refine (computablePredIn_zeroJump_of_rePred
    (PaperLib.REPred.exists_primcodable rePred_isQuotFinNontriv_witness)).of_eq fun ⟨e, g, h⟩ ↦ ?_
  simp only [IsQuotFinNontriv]
  constructor
  · rintro ⟨⟨x, n, y⟩, h1, h2, h3, h4, h5⟩; exact ⟨x, n, h1, h2, h3, y, h4, h5⟩
  · rintro ⟨x, n, h1, h2, h3, y, h4, h5⟩; exact ⟨(x, n, y), h1, h2, h3, h4, h5⟩

private theorem computablePredIn_hasOutsideElem :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle} (fun q : ℕ × ℕ ↦ HasOutsideElem q.1 q.2) := by
  have h1 : REPred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ compSet p.1.1) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have h2 : REPred (fun p : (ℕ × ℕ) × ℕ ↦ (0 : ℕ) ∈ evalCode p.1.2 p.2) :=
    (rePred_preimage rePred_notMem_compSet_code
      ((Computable.snd.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  exact computablePredIn_zeroJump_of_rePred (PaperLib.REPred.exists_primcodable (h1.and h2))

private abbrev FinSplitCtx := (ℕ × ℕ × ℕ) × (ℕ × ℕ)

private def fscE (p : FinSplitCtx) : ℕ := p.1.1
private def fscG (p : FinSplitCtx) : ℕ := p.1.2.1
private def fscH (p : FinSplitCtx) : ℕ := p.1.2.2
private def fscU (p : FinSplitCtx) : ℕ := p.2.1
private def fscN (p : FinSplitCtx) : ℕ := p.2.2

private theorem comp_fscE : Computable fscE := Computable.fst.comp Computable.fst
private theorem comp_fscG : Computable fscG :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_fscH : Computable fscH :=
  Computable.snd.comp (Computable.snd.comp Computable.fst)
private theorem comp_fscU : Computable fscU := Computable.fst.comp Computable.snd
private theorem comp_fscN : Computable fscN := Computable.snd.comp Computable.snd

private def IsFinQuotSplitGenSpec (q : ℕ × ℕ × ℕ) (un : ℕ × ℕ) : Prop :=
  let e := q.1; let g := q.2.1; let h := q.2.2; let u := un.1; let n := un.2
  u ∈ compSet g ∧ (0 : ℕ) ∈ evalCode h u ∧ 0 < n ∧
    groupZeroCode e ∈ evalGroupNSMul e n u ∧
    (∀ m ∈ List.range n, m = 0 ∨ ∃ y ∈ evalGroupNSMul e m u, (0 : ℕ) ∈ evalCode h y) ∧
    ¬ ∃ uTilde : ℕ, uTilde ∈ compSet g ∧ (0 : ℕ) ∈ evalCode h uTilde ∧
      ∀ m ∈ List.range n, ∃ d ∈ evalGroupNSMul e m u,
        ∃ w ∈ evalGroupSub e uTilde d, (0 : ℕ) ∈ evalCode h w

private abbrev FQSubWit := ((FinSplitCtx × ℕ) × ℕ) × (ℕ × ℕ)

private def fqE (q : FQSubWit) : ℕ := fscE q.1.1.1
private def fqH (q : FQSubWit) : ℕ := fscH q.1.1.1
private def fqU (q : FQSubWit) : ℕ := fscU q.1.1.1
private def fqUt (q : FQSubWit) : ℕ := q.1.1.2
private def fqM (q : FQSubWit) : ℕ := q.1.2
private def fqD (q : FQSubWit) : ℕ := q.2.1
private def fqW (q : FQSubWit) : ℕ := q.2.2

private theorem comp_fqE : Computable fqE :=
  comp_fscE.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
private theorem comp_fqH : Computable fqH :=
  comp_fscH.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
private theorem comp_fqU : Computable fqU :=
  comp_fscU.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
private theorem comp_fqUt : Computable fqUt :=
  Computable.snd.comp (Computable.fst.comp Computable.fst)
private theorem comp_fqM : Computable fqM := Computable.snd.comp Computable.fst
private theorem comp_fqD : Computable fqD := Computable.fst.comp Computable.snd
private theorem comp_fqW : Computable fqW := Computable.snd.comp Computable.snd

private theorem rePred_finQuot_sub_step :
    REPred (fun r : (FinSplitCtx × ℕ) × ℕ ↦
      ∃ d ∈ evalGroupNSMul (fscE r.1.1) r.2 (fscU r.1.1),
        ∃ w ∈ evalGroupSub (fscE r.1.1) r.1.2 d, (0 : ℕ) ∈ evalCode (fscH r.1.1) w) := by
  have h1 : REPred (fun q : FQSubWit ↦ fqD q ∈ evalGroupNSMul (fqE q) (fqM q) (fqU q)) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      ((comp_fqE.pair (comp_fqM.pair comp_fqU)).pair comp_fqD)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun q : FQSubWit ↦ fqW q ∈ evalGroupSub (fqE q) (fqUt q) (fqD q)) :=
    (rePred_preimage rePred_mem_evalGroupSub
      ((comp_fqE.pair (comp_fqUt.pair comp_fqD)).pair comp_fqW)).of_eq fun _ ↦ Iff.rfl
  have h3 : REPred (fun q : FQSubWit ↦ (0 : ℕ) ∈ evalCode (fqH q) (fqW q)) :=
    (rePred_preimage rePred_notMem_compSet_code (comp_fqH.pair comp_fqW)).of_eq fun _ ↦ Iff.rfl
  refine (PaperLib.REPred.exists_primcodable (h1.and (h2.and h3))).of_eq fun _ ↦ ?_
  constructor
  · rintro ⟨⟨d, w⟩, h1', h2', h3'⟩; exact ⟨d, h1', w, h2', h3'⟩
  · rintro ⟨d, h1', w, h2', h3'⟩; exact ⟨(d, w), h1', h2', h3'⟩

private theorem rePred_finQuot_not_gen :
    REPred (fun p : FinSplitCtx ↦
      ∃ uTilde : ℕ, uTilde ∈ compSet (fscG p) ∧ (0 : ℕ) ∈ evalCode (fscH p) uTilde ∧
        ∀ m ∈ List.range (fscN p), ∃ d ∈ evalGroupNSMul (fscE p) m (fscU p),
          ∃ w ∈ evalGroupSub (fscE p) uTilde d, (0 : ℕ) ∈ evalCode (fscH p) w) := by
  have hg : REPred (fun q : FinSplitCtx × ℕ ↦ q.2 ∈ compSet (fscG q.1)) :=
    (rePred_preimage rePred_mem_compSet ((comp_fscG.comp Computable.fst).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have hh : REPred (fun q : FinSplitCtx × ℕ ↦ (0 : ℕ) ∈ evalCode (fscH q.1) q.2) :=
    (rePred_preimage rePred_notMem_compSet_code
      ((comp_fscH.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have hfor : REPred (fun q : FinSplitCtx × ℕ ↦
      ∀ m ∈ List.range (fscN q.1), ∃ d ∈ evalGroupNSMul (fscE q.1) m (fscU q.1),
        ∃ w ∈ evalGroupSub (fscE q.1) q.2 d, (0 : ℕ) ∈ evalCode (fscH q.1) w) :=
    (PaperLib.REPred.forall_mem_list
      (Primrec.list_range.to_comp.comp (comp_fscN.comp Computable.fst))
      rePred_finQuot_sub_step).of_eq fun _ ↦ Iff.rfl
  exact PaperLib.REPred.exists_primcodable (hg.and (hh.and hfor))

private theorem rePred_finQuot_ord_step :
    REPred (fun r : FinSplitCtx × ℕ ↦ r.2 = 0 ∨
      ∃ y ∈ evalGroupNSMul (fscE r.1) r.2 (fscU r.1), (0 : ℕ) ∈ evalCode (fscH r.1) y) := by
  have hm0 : REPred (fun r : FinSplitCtx × ℕ ↦ r.2 = 0) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).computablePred.to_re
  have hny1 : REPred (fun q : (FinSplitCtx × ℕ) × ℕ ↦
      q.2 ∈ evalGroupNSMul (fscE q.1.1) q.1.2 (fscU q.1.1)) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      (((comp_fscE.comp Computable.fst).pair
        (Computable.snd.pair (comp_fscU.comp Computable.fst))).comp
        Computable.fst |>.pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have hny2 : REPred (fun q : (FinSplitCtx × ℕ) × ℕ ↦ (0 : ℕ) ∈ evalCode (fscH q.1.1) q.2) :=
    (rePred_preimage rePred_notMem_compSet_code
      ((comp_fscH.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  exact hm0.or (PaperLib.REPred.exists_primcodable (hny1.and hny2))

private theorem computablePredIn_isFinQuotSplitGenSpec :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun p : FinSplitCtx ↦ IsFinQuotSplitGenSpec p.1 p.2) := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hu : REPred (fun p : FinSplitCtx ↦ fscU p ∈ compSet (fscG p)) :=
    (rePred_preimage rePred_mem_compSet (comp_fscG.pair comp_fscU)).of_eq fun _ ↦ Iff.rfl
  have huH : REPred (fun p : FinSplitCtx ↦ (0 : ℕ) ∈ evalCode (fscH p) (fscU p)) :=
    (rePred_preimage rePred_notMem_compSet_code (comp_fscH.pair comp_fscU)).of_eq fun _ ↦ Iff.rfl
  have hn : REPred (fun p : FinSplitCtx ↦ 0 < fscN p) :=
    (Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.snd.comp Primrec.snd)).computablePred.to_re
  have hzn : REPred (fun p : FinSplitCtx ↦ groupZeroCode (fscE p) ∈
      evalGroupNSMul (fscE p) (fscN p) (fscU p)) :=
    (rePred_preimage rePred_zero_nsmul
      ((comp_fscE.pair comp_fscU).pair comp_fscN)).of_eq fun _ ↦ Iff.rfl
  have hord : REPred (fun p : FinSplitCtx ↦
      ∀ m ∈ List.range (fscN p), m = 0 ∨
        ∃ y ∈ evalGroupNSMul (fscE p) m (fscU p), (0 : ℕ) ∈ evalCode (fscH p) y) :=
    (PaperLib.REPred.forall_mem_list (Primrec.list_range.to_comp.comp comp_fscN)
      rePred_finQuot_ord_step).of_eq fun _ ↦ Iff.rfl
  have hpos : ComputablePredIn O (fun p : FinSplitCtx ↦
      fscU p ∈ compSet (fscG p) ∧ (0 : ℕ) ∈ evalCode (fscH p) (fscU p) ∧ 0 < fscN p ∧
        groupZeroCode (fscE p) ∈ evalGroupNSMul (fscE p) (fscN p) (fscU p) ∧
        ∀ m ∈ List.range (fscN p), m = 0 ∨
          ∃ y ∈ evalGroupNSMul (fscE p) m (fscU p), (0 : ℕ) ∈ evalCode (fscH p) y) :=
    computablePredIn_zeroJump_of_rePred (hu.and (huH.and (hn.and (hzn.and hord))))
  have hneg : ComputablePredIn O (fun p : FinSplitCtx ↦
      ¬ ∃ uTilde : ℕ, uTilde ∈ compSet (fscG p) ∧ (0 : ℕ) ∈ evalCode (fscH p) uTilde ∧
        ∀ m ∈ List.range (fscN p), ∃ d ∈ evalGroupNSMul (fscE p) m (fscU p),
          ∃ w ∈ evalGroupSub (fscE p) uTilde d, (0 : ℕ) ∈ evalCode (fscH p) w) :=
    (computablePredIn_zeroJump_of_rePred rePred_finQuot_not_gen).not
  refine (hpos.and hneg).of_eq fun p ↦ ?_
  simp only [IsFinQuotSplitGenSpec, fscE, fscG, fscH, fscU, fscN]
  tauto

private theorem exists_findFinQuotSplitGen :
    ∃ s : ℕ × ℕ × ℕ →. ℕ × ℕ, RecursiveIn {(∅ : Set ℕ).jump.oracle} s ∧
      (∀ q, (s q).Dom ↔ ∃ un, IsFinQuotSplitGenSpec q un) ∧
      ∀ q, ∀ un ∈ s q, IsFinQuotSplitGenSpec q un :=
  exists_zeroJump_selector computablePredIn_isFinQuotSplitGenSpec.rePredIn

private noncomputable def findFinQuotSplitGen : ℕ × ℕ × ℕ →. ℕ × ℕ :=
  exists_findFinQuotSplitGen.choose

private def IsInfQuotSplitGenSpec (q : ℕ × ℕ × ℕ) (u : ℕ) : Prop :=
  let e := q.1; let g := q.2.1; let h := q.2.2
  u ∈ compSet g ∧ (0 : ℕ) ∈ evalCode h u ∧
    ¬ ∃ p : ℕ × ℕ, p.1 ∈ compSet g ∧ (0 : ℕ) ∈ evalCode h p.1 ∧ 1 < p.2 ∧
      ∃ d ∈ evalGroupNSMul e p.2 p.1, ∃ w ∈ evalGroupSub e u d,
        w ∈ compSet g ∧ w ∈ compSet h

private abbrev IQDivWit := (((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private def iqE (s : IQDivWit) : ℕ := s.1.1.1.1
private def iqG (s : IQDivWit) : ℕ := s.1.1.1.2.1
private def iqH (s : IQDivWit) : ℕ := s.1.1.1.2.2
private def iqU (s : IQDivWit) : ℕ := s.1.1.2
private def iqUt (s : IQDivWit) : ℕ := s.1.2.1
private def iqN (s : IQDivWit) : ℕ := s.1.2.2
private def iqD (s : IQDivWit) : ℕ := s.2.1
private def iqW (s : IQDivWit) : ℕ := s.2.2

private theorem comp_iqE : Computable iqE :=
  Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
private theorem comp_iqG : Computable iqG :=
  Computable.fst.comp (Computable.snd.comp
    (Computable.fst.comp (Computable.fst.comp Computable.fst)))
private theorem comp_iqH : Computable iqH :=
  Computable.snd.comp (Computable.snd.comp
    (Computable.fst.comp (Computable.fst.comp Computable.fst)))
private theorem comp_iqU : Computable iqU :=
  Computable.snd.comp (Computable.fst.comp Computable.fst)
private theorem comp_iqUt : Computable iqUt :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_iqN : Computable iqN :=
  Computable.snd.comp (Computable.snd.comp Computable.fst)
private theorem comp_iqD : Computable iqD := Computable.fst.comp Computable.snd
private theorem comp_iqW : Computable iqW := Computable.snd.comp Computable.snd

private theorem rePred_infQuot_divisible :
    REPred (fun r : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦
      r.2.1 ∈ compSet r.1.1.2.1 ∧ (0 : ℕ) ∈ evalCode r.1.1.2.2 r.2.1 ∧ 1 < r.2.2 ∧
        ∃ d ∈ evalGroupNSMul r.1.1.1 r.2.2 r.2.1,
          ∃ w ∈ evalGroupSub r.1.1.1 r.1.2 d,
            w ∈ compSet r.1.1.2.1 ∧ w ∈ compSet r.1.1.2.2) := by
  have h1 : REPred (fun r : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ r.2.1 ∈ compSet r.1.1.2.1) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
        (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun r : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ (0 : ℕ) ∈ evalCode r.1.1.2.2 r.2.1) :=
    (rePred_preimage rePred_notMem_compSet_code
      ((Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
        (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ Iff.rfl
  have h3 : REPred (fun r : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ 1 < r.2.2) :=
    (Primrec.nat_lt.comp (Primrec.const 1)
      (Primrec.snd.comp Primrec.snd)).computablePred.to_re
  have hd_mem : REPred (fun s : IQDivWit ↦ iqD s ∈ evalGroupNSMul (iqE s) (iqN s) (iqUt s)) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      ((comp_iqE.pair (comp_iqN.pair comp_iqUt)).pair comp_iqD)).of_eq fun _ ↦ Iff.rfl
  have hw_sub : REPred (fun s : IQDivWit ↦ iqW s ∈ evalGroupSub (iqE s) (iqU s) (iqD s)) :=
    (rePred_preimage rePred_mem_evalGroupSub
      ((comp_iqE.pair (comp_iqU.pair comp_iqD)).pair comp_iqW)).of_eq fun _ ↦ Iff.rfl
  have hwg : REPred (fun s : IQDivWit ↦ iqW s ∈ compSet (iqG s)) :=
    (rePred_preimage rePred_mem_compSet (comp_iqG.pair comp_iqW)).of_eq fun _ ↦ Iff.rfl
  have hwh : REPred (fun s : IQDivWit ↦ iqW s ∈ compSet (iqH s)) :=
    (rePred_preimage rePred_mem_compSet (comp_iqH.pair comp_iqW)).of_eq fun _ ↦ Iff.rfl
  have h4 : REPred (fun r : ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦
      ∃ d ∈ evalGroupNSMul r.1.1.1 r.2.2 r.2.1,
        ∃ w ∈ evalGroupSub r.1.1.1 r.1.2 d, w ∈ compSet r.1.1.2.1 ∧ w ∈ compSet r.1.1.2.2) := by
    refine (PaperLib.REPred.exists_primcodable
      (hd_mem.and (hw_sub.and (hwg.and hwh)))).of_eq fun _ ↦ ?_
    constructor
    · rintro ⟨⟨d, w⟩, a, b, c, e'⟩; exact ⟨d, a, w, b, c, e'⟩
    · rintro ⟨d, a, w, b, c, e'⟩; exact ⟨(d, w), a, b, c, e'⟩
  exact h1.and (h2.and (h3.and h4))

private theorem computablePredIn_isInfQuotSplitGenSpec :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun r : (ℕ × ℕ × ℕ) × ℕ ↦ IsInfQuotSplitGenSpec r.1 r.2) := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hu : REPred (fun r : (ℕ × ℕ × ℕ) × ℕ ↦ r.2 ∈ compSet r.1.2.1) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have huH : REPred (fun r : (ℕ × ℕ × ℕ) × ℕ ↦ (0 : ℕ) ∈ evalCode r.1.2.2 r.2) :=
    (rePred_preimage rePred_notMem_compSet_code
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have hneg : ComputablePredIn O (fun r : (ℕ × ℕ × ℕ) × ℕ ↦
      ¬ ∃ p : ℕ × ℕ, p.1 ∈ compSet r.1.2.1 ∧ (0 : ℕ) ∈ evalCode r.1.2.2 p.1 ∧ 1 < p.2 ∧
        ∃ d ∈ evalGroupNSMul r.1.1 p.2 p.1, ∃ w ∈ evalGroupSub r.1.1 r.2 d,
          w ∈ compSet r.1.2.1 ∧ w ∈ compSet r.1.2.2) :=
    (computablePredIn_zeroJump_of_rePred
      (PaperLib.REPred.exists_primcodable rePred_infQuot_divisible)).not
  refine ((computablePredIn_zeroJump_of_rePred (hu.and huH)).and hneg).of_eq fun r ↦ ?_
  simp only [IsInfQuotSplitGenSpec, and_assoc]

private theorem exists_findInfQuotSplitGen :
    ∃ s : ℕ × ℕ × ℕ →. ℕ, RecursiveIn {(∅ : Set ℕ).jump.oracle} s ∧
      (∀ q, (s q).Dom ↔ ∃ u, IsInfQuotSplitGenSpec q u) ∧
      ∀ q, ∀ u ∈ s q, IsInfQuotSplitGenSpec q u :=
  exists_zeroJump_selector computablePredIn_isInfQuotSplitGenSpec.rePredIn

private noncomputable def findInfQuotSplitGen : ℕ × ℕ × ℕ →. ℕ :=
  exists_findInfQuotSplitGen.choose

/-- $\mathbf{0}'$-recursive selector for a splitting generator $u \in G$ satisfying
$G = \langle u \rangle \oplus (G \cap H)$ (`Draft2.tex`, Lemma 2.3). -/
noncomputable def findSplitGenerator (q : ℕ × ℕ × ℕ) : Part ℕ := by
  classical
  exact if IsQuotFinNontriv q.1 q.2.1 q.2.2 then
    (findFinQuotSplitGen q).map Prod.fst
  else if HasOutsideElem q.2.1 q.2.2 then
    findInfQuotSplitGen q
  else
    Part.some (groupZeroCode q.1)

private theorem findSplitGenerator_of_fin {q : ℕ × ℕ × ℕ} (h : IsQuotFinNontriv q.1 q.2.1 q.2.2) :
    findSplitGenerator q = (findFinQuotSplitGen q).map Prod.fst := by
  unfold findSplitGenerator; split_ifs; rfl

private theorem findSplitGenerator_of_inf {q : ℕ × ℕ × ℕ}
    (h1 : ¬IsQuotFinNontriv q.1 q.2.1 q.2.2) (h2 : HasOutsideElem q.2.1 q.2.2) :
    findSplitGenerator q = findInfQuotSplitGen q := by
  unfold findSplitGenerator; split_ifs; rfl

private theorem findSplitGenerator_of_sub {q : ℕ × ℕ × ℕ}
    (h1 : ¬IsQuotFinNontriv q.1 q.2.1 q.2.2) (h2 : ¬HasOutsideElem q.2.1 q.2.2) :
    findSplitGenerator q = Part.some (groupZeroCode q.1) := by
  unfold findSplitGenerator; split_ifs; rfl

theorem recursiveIn_zeroJump_findSplitGenerator :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} findSplitGenerator := by
  classical
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hf : RecursiveIn O findFinQuotSplitGen := exists_findFinQuotSplitGen.choose_spec.1
  have h1 : RecursiveIn O (fun q : ℕ × ℕ × ℕ ↦ (findFinQuotSplitGen q).map Prod.fst) :=
    (RecursiveIn.bind hf Computable.fst.computableIn.recursiveIn).of_eq fun q ↦
      Part.bind_some_eq_map Prod.fst (findFinQuotSplitGen q)
  have h2 : RecursiveIn O findInfQuotSplitGen := exists_findInfQuotSplitGen.choose_spec.1
  have h3 : RecursiveIn O (fun q : ℕ × ℕ × ℕ ↦ Part.some (groupZeroCode q.1)) :=
    (primrec_groupZeroCode.comp Primrec.fst).to_comp.computableIn.recursiveIn
  have h23 : RecursiveIn O (fun q : ℕ × ℕ × ℕ ↦
      if HasOutsideElem q.2.1 q.2.2 then
        findInfQuotSplitGen q
      else Part.some (groupZeroCode q.1)) :=
    recursiveIn_ite (computablePredIn_hasOutsideElem.preimage ComputableIn.snd) h2 h3
  exact (recursiveIn_ite computablePredIn_isQuotFinNontriv h1 h23).of_eq fun q ↦ by
    unfold findSplitGenerator; split_ifs <;> rfl

private theorem findSplitGenerator_spec {e g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hex : ∃ u₀ ∈ compSubgroup he hg,
      AddSubgroup.zmultiples u₀ ⊔ (compSubgroup he hg ⊓ compSubgroup he hh) =
        compSubgroup he hg ∧
      Disjoint (AddSubgroup.zmultiples u₀) (compSubgroup he hg ⊓ compSubgroup he hh)) :
    ∃ u ∈ findSplitGenerator (e, g, h), u ∈ compSet g ∧
      AddSubgroup.zmultiples (compSubgroupElem he hg u).1 ⊔
        (compSubgroup he hg ⊓ compSubgroup he hh) = compSubgroup he hg ∧
      Disjoint (AddSubgroup.zmultiples (compSubgroupElem he hg u).1)
        (compSubgroup he hg ⊓ compSubgroup he hh) := by
  let G := compSubgroup he hg
  let H := compSubgroup he hh
  let D := G ⊓ H
  obtain ⟨u₀, hu₀G, hu₀_sup, hu₀_disj⟩ := hex
  by_cases hfin : IsQuotFinNontriv e g h
  · have hdom : (findFinQuotSplitGen (e, g, h)).Dom := by
      dsimp only [findFinQuotSplitGen]
      rw [exists_findFinQuotSplitGen.choose_spec.2.1]
      rcases hfin with ⟨x, n₀, hxg, hxnh, hn₀, y, hy, hyh⟩
      let xE : CompGroup he := ⟨x, hg.subset_dom hxg⟩
      have hxG : xE ∈ G := (mem_compSubgroup_iff _).mpr hxg
      have hxH : xE ∉ H := fun hH ↦
        (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mpr hxnh
          ((mem_compSubgroup_iff _).mp hH)
      have hu₀_nH : u₀ ∉ H := fun hu₀H ↦ hxH <| by
        have hle : G ≤ H := by
          change compSubgroup he hg ≤ H
          rw [← hu₀_sup]; exact sup_le (AddSubgroup.zmultiples_le.mpr hu₀H) inf_le_right
        exact hle hxG
      have hxk : ∃ k : ℤ, xE - k • u₀ ∈ D := by
        have hmem : xE ∈ AddSubgroup.zmultiples u₀ ⊔ D := hu₀_sup ▸ hxG
        rcases AddSubgroup.mem_sup.mp hmem with ⟨_, ⟨k, rfl⟩, d, hd, hsum⟩
        exact ⟨k, by convert hd using 1; rw [← hsum]; abel⟩
      rcases hxk with ⟨k, hkd⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp only [zero_smul, sub_zero] at hkd; exact hxH hkd.2
      have hny : y = (n₀ • xE).val :=
        Part.some_injective ((Part.eq_some_iff.mpr hy).symm.trans (evalGroupNSMul_val he n₀ xE))
      have hnxH : n₀ • xE ∈ H := (mem_compSubgroup_iff _).mpr (hny ▸ hyh)
      have hnk0 : ((n₀ : ℤ) * k) • u₀ = 0 := by
        have hmem_sub : (n₀ : ℤ) • xE - (n₀ : ℤ) • (xE - k • u₀) ∈ H :=
          H.sub_mem (by simpa using hnxH) (H.zsmul_mem hkd.2 n₀)
        have hmemH : ((n₀ : ℤ) * k) • u₀ ∈ H := by
          convert hmem_sub using 1; rw [smul_sub, mul_zsmul]; abel
        exact AddSubgroup.mem_bot.mp <| hu₀_disj.le_bot
          ⟨AddSubgroup.zsmul_mem_zmultiples u₀ _, ⟨G.zsmul_mem hu₀G _, hmemH⟩⟩
      have hu₀_fin : IsOfFinAddOrder u₀ := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨(n₀ * k.natAbs), Nat.mul_pos hn₀ (Int.natAbs_pos.mpr hk0), by
          rw [← natCast_zsmul, Nat.cast_mul, mul_zsmul]
          rcases Int.natAbs_eq k with hkpos | hkneg
          · have h1 : ((n₀ : ℤ) * (k.natAbs : ℤ)) • u₀ = 0 := by rw [← hkpos]; exact hnk0
            rwa [mul_zsmul] at h1
          · have h1 : ((n₀ : ℤ) * (k.natAbs : ℤ)) • u₀ = 0 := by
              rw [show (k.natAbs : ℤ) = -k by omega, mul_neg, neg_smul, hnk0, neg_zero]
            rwa [mul_zsmul] at h1⟩
      let n := addOrderOf u₀
      have hn : 0 < n := addOrderOf_pos_iff.mpr hu₀_fin
      refine ⟨(u₀.val, n), (mem_compSubgroup_iff u₀).mp hu₀G,
        (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp
          fun h ↦ hu₀_nH ((mem_compSubgroup_iff u₀).mpr h), hn, ?_, ?_, ?_⟩
      · rw [evalGroupNSMul_val, Part.mem_some_iff, addOrderOf_nsmul_eq_zero, CompGroup.zero_val]
      · intro m hm
        rw [List.mem_range] at hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact Or.inl rfl
        · refine Or.inr ⟨(m • u₀).val, by rw [evalGroupNSMul_val]; exact Part.mem_some _,
            (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp fun hmH ↦ ?_⟩
          have hm0' : m • u₀ = 0 := AddSubgroup.mem_bot.mp (hu₀_disj.le_bot
            ⟨⟨(m : ℤ), natCast_zsmul u₀ m⟩, G.nsmul_mem hu₀G m, (mem_compSubgroup_iff _).mpr hmH⟩)
          exact Nat.not_dvd_of_pos_of_lt hm0 hm (addOrderOf_dvd_of_nsmul_eq_zero hm0')
      · rintro ⟨uT, huTg, _, hmiss⟩
        let uTE : CompGroup he := ⟨uT, hg.subset_dom huTg⟩
        have huTG : uTE ∈ AddSubgroup.zmultiples u₀ ⊔ D :=
          hu₀_sup ▸ (mem_compSubgroup_iff uTE).mpr huTg
        rcases AddSubgroup.mem_sup.mp huTG with ⟨_, ⟨k', rfl⟩, d', hd', hsum'⟩
        let m : ℕ := (k' % (n : ℤ)).toNat
        have hm_lt : m < n := by
          have h1 : (0 : ℤ) ≤ k' % (n : ℤ) := Int.emod_nonneg k' (Int.natCast_ne_zero.mpr hn.ne')
          have h2 : k' % (n : ℤ) < n := Int.emod_lt_of_pos k' (Int.natCast_pos.mpr hn)
          omega
        obtain ⟨dEval, hdEval, wEval, hwEval, hw0⟩ := hmiss m (List.mem_range.mpr hm_lt)
        have hd_eq : dEval = (m • u₀).val :=
          Part.some_injective
            ((Part.eq_some_iff.mpr hdEval).symm.trans (evalGroupNSMul_val he m u₀))
        have hw_eq : wEval = (uTE - m • u₀).val := by
          rw [hd_eq] at hwEval
          change wEval ∈ evalGroupSub e uTE.val (m • u₀).val at hwEval
          rw [evalGroupSub_val] at hwEval
          exact Part.mem_some_iff.mp hwEval
        have hwH : uTE - m • u₀ ∈ H := by
          have hmod : (k' : ℤ) • u₀ = (m : ℤ) • u₀ := by
            have hq : k' = (k' / n) * n + k' % n := by rw [mul_comm, Int.mul_ediv_add_emod]
            conv_lhs => rw [hq, add_zsmul, mul_zsmul]
            have hnu0 : (n : ℤ) • u₀ = 0 := by simp [n, addOrderOf_nsmul_eq_zero]
            have hm_cast : (m : ℤ) = k' % (n : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg k' (Int.natCast_ne_zero.mpr hn.ne'))
            rw [hnu0, smul_zero, zero_add, hm_cast]
          have hd_sub : uTE - m • u₀ = d' := by
            dsimp only at hsum'
            rw [← hsum', ← natCast_zsmul, hmod]; abel
          exact hd_sub ▸ hd'.2
        exact (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mpr hw0
          (hw_eq ▸ (mem_compSubgroup_iff (uTE - m • u₀)).mp hwH)
    let un := (findFinQuotSplitGen (e, g, h)).get hdom
    obtain ⟨hug, hu0h, hn0, hnu, hmord, hcover⟩ :=
      exists_findFinQuotSplitGen.choose_spec.2.2 (e, g, h) un (Part.get_mem hdom)
    dsimp only at hug hu0h hn0 hnu hmord hcover
    let u := compSubgroupElem he hg un.1
    have hu_eq : u.1.val = un.1 := compSubgroupElem_val hug
    have hnuE : un.2 • u.1 = 0 := by
      rw [← hu_eq, evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he] at hnu
      exact CompGroup.ext hnu.symm
    have hdisj : Disjoint (AddSubgroup.zmultiples u.1) D := by
      rw [disjoint_iff]; refine le_antisymm (fun z hz ↦ ?_) bot_le
      rcases AddSubgroup.mem_zmultiples_iff.mp hz.1 with ⟨k, rfl⟩
      let m : ℕ := (k % (un.2 : ℤ)).toNat
      have hm_lt : m < un.2 := by
        have h1 : (0 : ℤ) ≤ k % (un.2 : ℤ) :=
          Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn0.ne')
        have h2 : k % (un.2 : ℤ) < un.2 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn0)
        omega
      have hkeq : k • u.1 = m • u.1 := by
        have hq : k = (k / un.2) * un.2 + k % un.2 := by rw [mul_comm, Int.mul_ediv_add_emod]
        conv_lhs => rw [hq, add_zsmul, mul_zsmul]
        have hnu' : (un.2 : ℤ) • u.1 = 0 := by simpa using hnuE
        have hm_cast : (m : ℤ) = k % (un.2 : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn0.ne'))
        rw [hnu', smul_zero, zero_add, ← hm_cast, natCast_zsmul]
      have hm0 : m = 0 := by
        rcases hmord m (List.mem_range.mpr hm_lt) with h0 | ⟨y, hy, hy0⟩
        · exact h0
        · exfalso
          rw [← hu_eq, evalGroupNSMul_val, Part.mem_some_iff] at hy
          have hmH : m • u.1 ∈ H := hkeq ▸ hz.2.2
          exact (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mpr hy0
            (hy ▸ (mem_compSubgroup_iff (m • u.1)).mp hmH)
      rw [hkeq, hm0, zero_smul]; exact zero_mem _
    have hsup : AddSubgroup.zmultiples u.1 ⊔ D = G := by
      refine le_antisymm (sup_le (AddSubgroup.zmultiples_le.mpr u.2) inf_le_left) fun x hxG ↦ ?_
      by_cases hxH : x ∈ H
      · exact AddSubgroup.mem_sup_right ⟨hxG, hxH⟩
      · have hxG' : x.val ∈ compSet g := (mem_compSubgroup_iff x).mp hxG
        have hx0' : (0 : ℕ) ∈ evalCode h x.val :=
          (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp fun hx' ↦
            hxH ((mem_compSubgroup_iff x).mpr hx')
        have hexm : ¬ ∀ m ∈ List.range un.2, ∃ d ∈ evalGroupNSMul e m un.1,
            ∃ w ∈ evalGroupSub e x.val d, (0 : ℕ) ∈ evalCode h w := fun hall ↦
          hcover ⟨x.val, hxG', hx0', hall⟩
        push Not at hexm
        obtain ⟨m, _, hnot⟩ := hexm
        have hnot' : ¬ ((0 : ℕ) ∈ evalCode h (x - m • u.1).val) := fun hz0 ↦
          hnot (m • u.1).val (by rw [← hu_eq, evalGroupNSMul_val]; exact Part.mem_some _)
            (x - m • u.1).val (by rw [evalGroupSub_val]; exact Part.mem_some _) hz0
        have hwH : x - m • u.1 ∈ H := (mem_compSubgroup_iff (x - m • u.1)).mpr <| by
          by_contra hnc
          exact hnot' ((notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp hnc)
        have hwD : x - m • u.1 ∈ D := ⟨G.sub_mem hxG (G.nsmul_mem u.2 m), hwH⟩
        have hm_mem : m • u.1 ∈ AddSubgroup.zmultiples u.1 :=
          AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u.1) m
        rw [show x = m • u.1 + (x - m • u.1) by abel]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hm_mem)
          (AddSubgroup.mem_sup_right hwD)
    refine ⟨un.1, ?_, hug, hsup, hdisj⟩
    rw [findSplitGenerator_of_fin hfin]
    exact Part.mem_map Prod.fst (Part.get_mem hdom)
  · by_cases hout : HasOutsideElem g h
    · have hu₀_nH : u₀ ∉ H := fun hu₀H ↦ by
        rcases hout with ⟨x, hxg, hx0⟩
        have hle : G ≤ H := by
          change compSubgroup he hg ≤ H
          rw [← hu₀_sup]; exact sup_le (AddSubgroup.zmultiples_le.mpr hu₀H) inf_le_right
        have hxG : (⟨x, hg.subset_dom hxg⟩ : CompGroup he) ∈ G := (mem_compSubgroup_iff _).mpr hxg
        exact (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mpr hx0
          ((mem_compSubgroup_iff _).mp (hle hxG))
      have hu₀_infD : ∀ k : ℤ, k • u₀ ∈ D → k = 0 := fun k hkD ↦ by
        by_contra hk0
        apply hfin
        have hu₀_h0 : (0 : ℕ) ∈ evalCode h u₀.val :=
          (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp fun hc ↦
            hu₀_nH ((mem_compSubgroup_iff u₀).mpr hc)
        have hkn_mem : k.natAbs • u₀ ∈ H := by
          rcases Int.natAbs_eq k with hkpos | hkneg
          · rw [← natCast_zsmul, ← hkpos]; exact hkD.2
          · rw [← natCast_zsmul, show (k.natAbs : ℤ) = -k by omega, neg_smul]
            exact H.neg_mem hkD.2
        exact ⟨u₀.val, k.natAbs, (mem_compSubgroup_iff u₀).mp hu₀G, hu₀_h0,
          Int.natAbs_pos.mpr hk0, (k.natAbs • u₀).val,
          by rw [evalGroupNSMul_val]; exact Part.mem_some _,
          (mem_compSubgroup_iff (k.natAbs • u₀)).mp hkn_mem⟩
      have hdom : (findInfQuotSplitGen (e, g, h)).Dom := by
        dsimp only [findInfQuotSplitGen]
        rw [exists_findInfQuotSplitGen.choose_spec.2.1]
        have hu₀_h0 : (0 : ℕ) ∈ evalCode h u₀.val :=
          (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp fun hc ↦
            hu₀_nH ((mem_compSubgroup_iff u₀).mpr hc)
        refine ⟨u₀.val, (mem_compSubgroup_iff u₀).mp hu₀G, hu₀_h0, ?_⟩
        rintro ⟨⟨uT, n⟩, huTg, _, hn1, d, hd, w, hw, hwg, hwh⟩
        let uTE : CompGroup he := ⟨uT, hg.subset_dom huTg⟩
        rcases AddSubgroup.mem_sup.mp (hu₀_sup ▸ (mem_compSubgroup_iff uTE).mpr huTg)
          with ⟨_, ⟨k', rfl⟩, d', hd', hsum'⟩
        have hd_eq : d = (n • uTE).val :=
          Part.some_injective ((Part.eq_some_iff.mpr hd).symm.trans (evalGroupNSMul_val he n uTE))
        have hw_eq : w = (u₀ - n • uTE).val := by
          rw [hd_eq, evalGroupSub_val] at hw; exact Part.mem_some_iff.mp hw
        have hwD : u₀ - n • uTE ∈ D :=
          ⟨(mem_compSubgroup_iff (u₀ - n • uTE)).mpr (hw_eq ▸ hwg),
           (mem_compSubgroup_iff (u₀ - n • uTE)).mpr (hw_eq ▸ hwh)⟩
        have hcombD : (1 - (n : ℤ) * k') • u₀ ∈ D := by
          have hceq : (1 - (n : ℤ) * k') • u₀ = (u₀ - n • uTE) + (n : ℤ) • d' := by
            dsimp only at hsum'
            rw [← hsum', sub_zsmul, one_zsmul, mul_zsmul, smul_add]
            simp only [← natCast_zsmul]
            abel
          exact hceq ▸ D.add_mem hwD (D.zsmul_mem hd' n)
        have h1eq : (n : ℤ) * k' = 1 := (sub_eq_zero.mp (hu₀_infD _ hcombD)).symm
        rcases Int.lt_trichotomy k' 0 with hkneg | rfl | hkpos
        · have hlt : (n : ℤ) * k' < 0 := mul_neg_of_pos_of_neg (by omega) hkneg
          omega
        · simp at h1eq
        · have hle : (n : ℤ) * 1 ≤ (n : ℤ) * k' := Int.mul_le_mul_of_nonneg_left hkpos (by omega)
          omega
      let uCode := (findInfQuotSplitGen (e, g, h)).get hdom
      obtain ⟨hug, huh, hndiv⟩ :=
        exists_findInfQuotSplitGen.choose_spec.2.2 (e, g, h) uCode (Part.get_mem hdom)
      dsimp only at hug huh hndiv
      let u := compSubgroupElem he hg uCode
      have hu_eq : u.1.val = uCode := compSubgroupElem_val hug
      have huG : u.1 ∈ G := u.2
      have hu_nH : u.1 ∉ H := fun hH ↦
        (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mpr huh
          (hu_eq ▸ (mem_compSubgroup_iff u.1).mp hH)
      have huG_sup : u.1 ∈ AddSubgroup.zmultiples u₀ ⊔ D := by rw [hu₀_sup]; exact huG
      rcases AddSubgroup.mem_sup.mp huG_sup with ⟨_, ⟨k, rfl⟩, d₀, hd₀, hsum⟩
      have hk0 : k ≠ 0 := by
        rintro rfl; simp only [zero_smul, zero_add] at hsum; exact hu_nH (hsum ▸ hd₀.2)
      have hka1 : k.natAbs = 1 := by
        by_contra hne
        have hgt : 1 < k.natAbs := by have := Int.natAbs_pos.mpr hk0; omega
        let sg : ℤ := if 0 < k then 1 else -1
        let uT : CompGroup he := sg • u₀
        have huT_G : uT ∈ G := G.zsmul_mem hu₀G sg
        have huT_nH : uT ∉ H := fun huTH ↦ hu₀_nH <| by
          by_cases hpos : 0 < k
          · simpa [uT, sg, hpos] using huTH
          · simpa [uT, sg, hpos] using H.neg_mem huTH
        have hmul_eq : k.natAbs • uT = k • u₀ := by
          rw [← natCast_zsmul]
          by_cases hpos : 0 < k
          · simp [uT, sg, hpos, show (k.natAbs : ℤ) = k by omega]
          · simp [uT, sg, hpos, show (k.natAbs : ℤ) = -k by omega]
        have hw_eq : u.1 - k.natAbs • uT = d₀ := by
          dsimp only at hsum
          rw [hmul_eq, ← hsum]; abel
        have huT_h0 : (0 : ℕ) ∈ evalCode h uT.val :=
          (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp fun hc ↦
            huT_nH ((mem_compSubgroup_iff uT).mpr hc)
        exact hndiv ⟨(uT.val, k.natAbs), (mem_compSubgroup_iff uT).mp huT_G, huT_h0, hgt,
          (k.natAbs • uT).val, by rw [evalGroupNSMul_val]; exact Part.mem_some _,
          d₀.val, by rw [← hw_eq, ← hu_eq, evalGroupSub_val]; exact Part.mem_some _,
          (mem_compSubgroup_iff d₀).mp hd₀.1, (mem_compSubgroup_iff d₀).mp hd₀.2⟩
      have hu₀_in : u₀ ∈ AddSubgroup.zmultiples u.1 ⊔ D := by
        have hk_sign : k = 1 ∨ k = -1 := by rcases Int.natAbs_eq k with h1 | h1 <;> omega
        rcases hk_sign with rfl | rfl
        · have heq : u₀ = u.1 - d₀ := by dsimp only at hsum; rw [← hsum]; simp
          rw [heq]
          exact AddSubgroup.sub_mem _
            (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _))
            (AddSubgroup.mem_sup_right hd₀)
        · have heq : u₀ = (-1 : ℤ) • u.1 + d₀ := by
            dsimp only at hsum; rw [← hsum]; simp
          rw [heq]; exact AddSubgroup.add_mem _
            (AddSubgroup.mem_sup_left ⟨(-1 : ℤ), rfl⟩) (AddSubgroup.mem_sup_right hd₀)
      have hsup : AddSubgroup.zmultiples u.1 ⊔ D = G := by
        refine le_antisymm (sup_le (AddSubgroup.zmultiples_le.mpr huG) inf_le_left) ?_
        have hle : AddSubgroup.zmultiples u₀ ⊔ D ≤ AddSubgroup.zmultiples u.1 ⊔ D :=
          sup_le (AddSubgroup.zmultiples_le.mpr hu₀_in) le_sup_right
        rwa [hu₀_sup] at hle
      have hdisj : Disjoint (AddSubgroup.zmultiples u.1) D := by
        rw [disjoint_iff]; refine le_antisymm (fun z hz ↦ ?_) bot_le
        rcases AddSubgroup.mem_zmultiples_iff.mp hz.1 with ⟨m, rfl⟩
        have hmD : (m * k) • u₀ ∈ D := by
          have hceq : (m * k) • u₀ = m • u.1 - m • d₀ := by
            dsimp only at hsum; rw [← hsum, smul_add, mul_zsmul]; abel
          exact hceq ▸ D.sub_mem hz.2 (D.zsmul_mem hd₀ m)
        have hmk0 : m * k = 0 := hu₀_infD _ hmD
        have hm0 : m = 0 := (mul_eq_zero.mp hmk0).resolve_right hk0
        rw [hm0, zero_smul]; exact zero_mem _
      refine ⟨uCode, ?_, hug, hsup, hdisj⟩
      rw [findSplitGenerator_of_inf hfin hout]
      exact Part.get_mem hdom
    · have hGH : G ≤ H := fun x hxG ↦ (mem_compSubgroup_iff x).mpr <| by
        by_contra hxH
        exact hout ⟨x.val, (mem_compSubgroup_iff x).mp hxG,
          (notMem_compSet_iff_zero_mem_evalCode hh.isCompSetIndex).mp hxH⟩
      have hGD : D = G := inf_eq_left.mpr hGH
      refine ⟨groupZeroCode e, ?_, zero_mem_compSubgroup_set hg, ?_, ?_⟩
      · rw [findSplitGenerator_of_sub hfin hout]
        exact Part.mem_some _
      · have h0 : (compSubgroupElem he hg (groupZeroCode e)).1 = 0 :=
          CompGroup.ext ((compSubgroupElem_val (zero_mem_compSubgroup_set hg)).trans
            (CompGroup.zero_val he).symm)
        rw [h0, AddSubgroup.zmultiples_zero_eq_bot, bot_sup_eq]; exact hGD
      · have h0 : (compSubgroupElem he hg (groupZeroCode e)).1 = 0 :=
          CompGroup.ext ((compSubgroupElem_val (zero_mem_compSubgroup_set hg)).trans
            (CompGroup.zero_val he).symm)
        rw [h0, AddSubgroup.zmultiples_zero_eq_bot]; exact disjoint_bot_left

/-- Lemma 2.3: $\mathbf{0}'$-recursive search returning $(u, v)$
with $u \in G$ and $v \in H$ splitting $G = \langle u \rangle \oplus (G \cap H)$ and
$H = \langle v \rangle \oplus (G \cap H)$. -/
noncomputable def findUV (q : ℕ × ℕ × ℕ × ℕ × ℕ) : Part (ℕ × ℕ) :=
  (findSplitGenerator (q.1, q.2.2.2.1, q.2.2.2.2)).bind fun u ↦
    (findSplitGenerator (q.1, q.2.2.2.2, q.2.2.2.1)).map fun v ↦ (u, v)

theorem findUV_def (q : ℕ × ℕ × ℕ × ℕ × ℕ) :
    findUV q =
      (findSplitGenerator (q.1, q.2.2.2.1, q.2.2.2.2)).bind fun u ↦
        (findSplitGenerator (q.1, q.2.2.2.2, q.2.2.2.1)).map fun v ↦ (u, v) := by rfl

theorem recursiveIn_zeroJump_findUV :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} findUV := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have he : Computable (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.1) := Computable.fst
  have hg : Computable (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hh : Computable (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hU : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (findSplitGenerator (q.1, q.2.2.2.1, q.2.2.2.2)).map fun u ↦ (q, u)) := by
    have hq : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
        findSplitGenerator (q.1, q.2.2.2.1, q.2.2.2.2)) :=
      (RecursiveIn.bind (he.pair (hg.pair hh)).computableIn.recursiveIn
        recursiveIn_zeroJump_findSplitGenerator).of_eq fun _ ↦ Part.bind_some _ _
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n : Part (ℕ × ℕ × ℕ × ℕ × ℕ)).bind
          fun a ↦ Part.map encode (Part.some a) :=
      (Computable.id (α := ℕ × ℕ × ℕ × ℕ × ℕ)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦
        (decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n : Part (ℕ × ℕ × ℕ × ℕ × ℕ)).map encode :=
      hid₀.of_eq fun n ↦ by
        cases decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n <;> simp [Part.bind_some_eq_map]
    refine (Nat.RecursiveIn.pair hid hq).of_eq fun n ↦ ?_
    cases decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n with
    | none => simp [Seq.seq]
    | some a =>
      simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
      ext k
      rw [Part.mem_map_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨u, hu, rfl⟩ := (Part.mem_map_iff _).mp hy
        exact ⟨(a, u), Part.mem_map (fun u ↦ (a, u)) hu, by simp [encode_prod_val]⟩
      · rintro ⟨p, hp', rfl⟩
        obtain ⟨u, hu, rfl⟩ := (Part.mem_map_iff _).mp hp'
        exact ⟨encode u, Part.mem_map encode hu, by simp [encode_prod_val]⟩
  have hV : RecursiveIn O (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      (findSplitGenerator (p.1.1, p.1.2.2.2.2, p.1.2.2.2.1)).map fun v ↦ (p.2, v)) := by
    have he1 : Computable (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ p.1.1) := he.comp Computable.fst
    have hh1 : Computable (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ p.1.2.2.2.2) := hh.comp Computable.fst
    have hg1 : Computable (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ p.1.2.2.2.1) := hg.comp Computable.fst
    have hq : RecursiveIn O (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦
        findSplitGenerator (p.1.1, p.1.2.2.2.2, p.1.2.2.2.1)) :=
      (RecursiveIn.bind (he1.pair (hh1.pair hg1)).computableIn.recursiveIn
        recursiveIn_zeroJump_findSplitGenerator).of_eq fun _ ↦ Part.bind_some _ _
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) n :
          Part ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)).bind fun a ↦ Part.map encode (Part.some a.2) :=
      (Computable.snd (α := ℕ × ℕ × ℕ × ℕ × ℕ) (β := ℕ)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦
        ((decode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) n :
          Part ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)).map fun a ↦ encode a.2) :=
      hid₀.of_eq fun n ↦ by
        cases decode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) n <;> simp [Part.bind_some_eq_map]
    refine (Nat.RecursiveIn.pair hid hq).of_eq fun n ↦ ?_
    cases decode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) n with
    | none => simp [Seq.seq]
    | some p =>
      simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
      ext k
      rw [Part.mem_map_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := (Part.mem_map_iff _).mp hy
        exact ⟨(p.2, v), Part.mem_map (fun v ↦ (p.2, v)) hv, by simp [encode_prod_val]⟩
      · rintro ⟨q', hq', rfl⟩
        obtain ⟨v, hv, rfl⟩ := (Part.mem_map_iff _).mp hq'
        exact ⟨encode v, Part.mem_map encode hv, by simp [encode_prod_val]⟩
  refine (RecursiveIn.bind hU hV).of_eq fun q ↦ Part.ext fun z ↦ ?_
  constructor
  · intro hz
    obtain ⟨p, hp, hzp⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨u, hu, rfl⟩ := (Part.mem_map_iff _).mp hp
    obtain ⟨v, hv, rfl⟩ := (Part.mem_map_iff _).mp hzp
    exact Part.mem_bind hu (Part.mem_map (fun v ↦ (u, v)) hv)
  · intro hz
    obtain ⟨u, hu, hzv⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨v, hv, rfl⟩ := (Part.mem_map_iff _).mp hzv
    exact Part.mem_bind (Part.mem_map (fun u ↦ (q, u)) hu) (Part.mem_map (fun v ↦ (u, v)) hv)

/-- Specification of `findUV` (Lemma 2.3) for torsion-free isomorphic cyclic summands. -/
theorem findUV_spec_of_torsionFree {e a b g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb))
    (hA_cyc : IsAddCyclic (compSubgroup he ha)) (hB_cyc : IsAddCyclic (compSubgroup he hb))
    (hA_tf : ∀ x : compSubgroup he ha, IsOfFinAddOrder x → x = 0) :
    ∃ u v : ℕ, (u, v) ∈ findUV (e, a, b, g, h) ∧ u ∈ compSet g ∧ v ∈ compSet h ∧
      (AddSubgroup.zmultiples (compSubgroupElem he hg u).1 ⊔
        (compSubgroup he hg ⊓ compSubgroup he hh) = compSubgroup he hg ∧
        Disjoint (AddSubgroup.zmultiples (compSubgroupElem he hg u).1)
          (compSubgroup he hg ⊓ compSubgroup he hh)) ∧
      (AddSubgroup.zmultiples (compSubgroupElem he hh v).1 ⊔
        (compSubgroup he hg ⊓ compSubgroup he hh) = compSubgroup he hh ∧
        Disjoint (AddSubgroup.zmultiples (compSubgroupElem he hh v).1)
          (compSubgroup he hg ⊓ compSubgroup he hh)) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hsplitU, hsplitV, _, _⟩ :=
    torsionFree_cyclic_inter_decomposition hAG hBH hAB hA_cyc hB_cyc hA_tf
  obtain ⟨u, hu_mem, hug, hu_sup, hu_disj⟩ :=
    findSplitGenerator_spec he hg hh ⟨u₀, hu₀, hsplitU⟩
  have hsplitV' : AddSubgroup.zmultiples v₀ ⊔ (compSubgroup he hh ⊓ compSubgroup he hg) =
      compSubgroup he hh ∧
      Disjoint (AddSubgroup.zmultiples v₀) (compSubgroup he hh ⊓ compSubgroup he hg) := by
    simpa [inf_comm] using hsplitV
  obtain ⟨v, hv_mem, hvh, hv_sup', hv_disj'⟩ :=
    findSplitGenerator_spec he hh hg ⟨v₀, hv₀, hsplitV'⟩
  have hv_sup : AddSubgroup.zmultiples (compSubgroupElem he hh v).1 ⊔
      (compSubgroup he hg ⊓ compSubgroup he hh) = compSubgroup he hh := by
    simpa [inf_comm] using hv_sup'
  have hv_disj : Disjoint (AddSubgroup.zmultiples (compSubgroupElem he hh v).1)
      (compSubgroup he hg ⊓ compSubgroup he hh) := by
    simpa [inf_comm] using hv_disj'
  exact ⟨u, v, Part.mem_bind hu_mem (Part.mem_map (fun v ↦ (u, v)) hv_mem),
    hug, hvh, ⟨hu_sup, hu_disj⟩, ⟨hv_sup, hv_disj⟩⟩

/-! ### Lemma 2.4: Computable isomorphism from splitting generators $(u, v)$ -/

private def InterSearchPred (p : ℕ × ℕ × ℕ × ℕ × ℕ) (k : ℤ) : Prop :=
  ∃ d ∈ evalGroupZSMul p.1 k p.2.2.2.1,
    ∃ w ∈ evalGroupSub p.1 p.2.2.2.2 d, w ∈ compSet p.2.1 ∧ w ∈ compSet p.2.2.1

private abbrev ISWit := ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℤ) × (ℕ × ℕ)

private def isE (s : ISWit) : ℕ := s.1.1.1
private def isG (s : ISWit) : ℕ := s.1.1.2.1
private def isH (s : ISWit) : ℕ := s.1.1.2.2.1
private def isU (s : ISWit) : ℕ := s.1.1.2.2.2.1
private def isX (s : ISWit) : ℕ := s.1.1.2.2.2.2
private def isK (s : ISWit) : ℤ := s.1.2
private def isD (s : ISWit) : ℕ := s.2.1
private def isW (s : ISWit) : ℕ := s.2.2

private theorem comp_isE : Computable isE :=
  Computable.fst.comp (Computable.fst.comp Computable.fst)
private theorem comp_isG : Computable isG :=
  Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
private theorem comp_isH : Computable isH :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst.comp Computable.fst)))
private theorem comp_isU : Computable isU :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst.comp Computable.fst))))
private theorem comp_isX : Computable isX :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst.comp Computable.fst))))
private theorem comp_isK : Computable isK := Computable.snd.comp Computable.fst
private theorem comp_isD : Computable isD := Computable.fst.comp Computable.snd
private theorem comp_isW : Computable isW := Computable.snd.comp Computable.snd

private theorem rePred_interSearchPred :
    REPred (fun r : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℤ ↦ InterSearchPred r.1 r.2) := by
  have h1 : REPred (fun s : ISWit ↦ isD s ∈ evalGroupZSMul (isE s) (isK s) (isU s)) :=
    (rePred_preimage rePred_mem_evalGroupZSMul
      ((comp_isE.pair (comp_isK.pair comp_isU)).pair comp_isD)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun s : ISWit ↦ isW s ∈ evalGroupSub (isE s) (isX s) (isD s)) :=
    (rePred_preimage rePred_mem_evalGroupSub
      ((comp_isE.pair (comp_isX.pair comp_isD)).pair comp_isW)).of_eq fun _ ↦ Iff.rfl
  have h3 : REPred (fun s : ISWit ↦ isW s ∈ compSet (isG s)) :=
    (rePred_preimage rePred_mem_compSet (comp_isG.pair comp_isW)).of_eq fun _ ↦ Iff.rfl
  have h4 : REPred (fun s : ISWit ↦ isW s ∈ compSet (isH s)) :=
    (rePred_preimage rePred_mem_compSet (comp_isH.pair comp_isW)).of_eq fun _ ↦ Iff.rfl
  refine (PaperLib.REPred.exists_primcodable (h1.and (h2.and (h3.and h4)))).of_eq fun _ ↦ ?_
  constructor
  · rintro ⟨⟨d, w⟩, a, b, c, e'⟩; exact ⟨d, a, w, b, c, e'⟩
  · rintro ⟨d, a, w, b, c, e'⟩; exact ⟨(d, w), a, b, c, e'⟩

private theorem exists_interSearchK :
    ∃ sel : ℕ × ℕ × ℕ × ℕ × ℕ →. ℤ, Partrec sel ∧
      (∀ p k, k ∈ sel p → InterSearchPred p k) ∧
      ∀ p, (sel p).Dom ↔ ∃ k, InterSearchPred p k :=
  PaperLib.REPred.exists_partrec_selector rePred_interSearchPred

private noncomputable def interSearchK (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Part ℤ :=
  exists_interSearchK.choose p

private noncomputable def cyclicInterIsoFun (q : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  let e := q.1; let g := q.2.1; let h := q.2.2.1; let u := q.2.2.2.1; let v := q.2.2.2.2
  (interSearchK (e, g, h, u, x)).bind fun k ↦
    (evalGroupZSMul e k u).bind fun ku ↦
      (evalGroupSub e x ku).bind fun d ↦
        (evalGroupZSMul e k v).bind fun kv ↦ evalGroupAdd e kv d

private abbrev CIP := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ

private def ciE (p : CIP) : ℕ := p.1.1
private def ciG (p : CIP) : ℕ := p.1.2.1
private def ciH (p : CIP) : ℕ := p.1.2.2.1
private def ciU (p : CIP) : ℕ := p.1.2.2.2.1
private def ciV (p : CIP) : ℕ := p.1.2.2.2.2

private theorem comp_ciE : Computable ciE := Computable.fst.comp Computable.fst
private theorem comp_ciG : Computable ciG :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_ciH : Computable ciH :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
private theorem comp_ciU : Computable ciU :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp Computable.fst)))
private theorem comp_ciV : Computable ciV :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp Computable.fst)))

private theorem partrec₂_cyclicInterIsoFun : Partrec₂ cyclicInterIsoFun := by
  have hk : Partrec (fun p : CIP ↦ interSearchK (ciE p, ciG p, ciH p, ciU p, p.2)) :=
    (exists_interSearchK.choose_spec.1.comp
      (comp_ciE.pair (comp_ciG.pair (comp_ciH.pair (comp_ciU.pair Computable.snd))))).of_eq
      fun _ ↦ rfl
  have hku : Partrec₂ (fun (p : CIP) (k : ℤ) ↦ evalGroupZSMul (ciE p) k (ciU p)) :=
    (partrec_evalGroupZSMul.comp
      ((comp_ciE.comp Computable.fst).pair
        (Computable.snd.pair (comp_ciU.comp Computable.fst)))).to₂.of_eq fun _ ↦ rfl
  have hd : Partrec₂ (fun (r : CIP × ℤ) (ku : ℕ) ↦ evalGroupSub (ciE r.1) r.1.2 ku) :=
    (partrec_evalGroupSub.comp
      ((comp_ciE.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
          Computable.snd))).to₂.of_eq fun _ ↦ rfl
  have hkv : Partrec₂ (fun (r : (CIP × ℤ) × ℕ) (_ : ℕ) ↦
      evalGroupZSMul (ciE r.1.1) r.1.2 (ciV r.1.1)) :=
    (partrec_evalGroupZSMul.comp
      ((comp_ciE.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
          (comp_ciV.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))))).to₂.of_eq
      fun _ ↦ rfl
  have hadd : Partrec₂ (fun (r : ((CIP × ℤ) × ℕ) × ℕ) (kv : ℕ) ↦
      evalGroupAdd (ciE r.1.1.1) kv r.2) :=
    (partrec_evalGroupAdd.comp
      ((comp_ciE.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp Computable.fst)))).pair
        (Computable.snd.pair (Computable.snd.comp Computable.fst)))).to₂.of_eq fun _ ↦ rfl
  exact (hk.bind (hku.bind (hd.bind (hkv.bind hadd).to₂).to₂).to₂).to₂.of_eq fun _ ↦ rfl

private theorem cyclicInterIsoIndexSpec :
    ∃ idx : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable idx ∧
      ∀ q x, evalCode (idx q) x = cyclicInterIsoFun q x :=
  exists_computable_index_of_partrec₂ partrec₂_cyclicInterIsoFun

/-- Uniformly computes an isomorphism index `G → H` from `(e, g, h, u, v)` (`Draft2.tex`,
Lemma 2.4). -/
noncomputable def cyclicInterIsoIndex (e g h u v : ℕ) : ℕ :=
  cyclicInterIsoIndexSpec.choose (e, g, h, u, v)

theorem computable_cyclicInterIsoIndex :
    Computable (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      cyclicInterIsoIndex q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  cyclicInterIsoIndexSpec.choose_spec.1

/-- Lemma 2.4: uniformly in indices `(e, g, h)`
and splitting generators `u ∈ G, v ∈ H` with $G = \langle u \rangle \oplus (G \cap H)$ and
$H = \langle v \rangle \oplus (G \cap H)$, `cyclicInterIsoIndex e g h u.val v.val` is an
isomorphism index from `G` to `H`. -/
theorem isGroupIsoIndex_cyclicInterIsoIndex {e a b g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb))
    (hA_cyc : IsAddCyclic (compSubgroup he ha)) {u v : CompGroup he}
    (hu_sup : AddSubgroup.zmultiples u ⊔ (compSubgroup he hg ⊓ compSubgroup he hh) =
      compSubgroup he hg)
    (hu_disj : Disjoint (AddSubgroup.zmultiples u) (compSubgroup he hg ⊓ compSubgroup he hh))
    (hv_sup : AddSubgroup.zmultiples v ⊔ (compSubgroup he hg ⊓ compSubgroup he hh) =
      compSubgroup he hh)
    (hv_disj : Disjoint (AddSubgroup.zmultiples v) (compSubgroup he hg ⊓ compSubgroup he hh)) :
    IsGroupIsoIndex he hg hh (cyclicInterIsoIndex e g h u.val v.val) := by
  have hord := addOrderOf_eq_of_cyclic_inter_split hAG hBH hAB hA_cyc hu_sup hu_disj hv_sup hv_disj
  let φ := addEquivOfCyclicInterSplit hu_sup hu_disj hv_sup hv_disj hord
  rw [isGroupIsoIndex_def]
  refine ⟨φ, fun x ↦ ?_⟩
  rw [cyclicInterIsoIndex, cyclicInterIsoIndexSpec.choose_spec.2, cyclicInterIsoFun]
  dsimp only
  have hdomK : (interSearchK (e, g, h, u.val, x.1.val)).Dom := by
    dsimp only [interSearchK]
    rw [exists_interSearchK.choose_spec.2.2]
    have hx_sup : x.1 ∈ AddSubgroup.zmultiples u ⊔ (compSubgroup he hg ⊓ compSubgroup he hh) := by
      rw [hu_sup]; exact x.2
    rcases AddSubgroup.mem_sup.mp hx_sup with ⟨_, ⟨k₀, rfl⟩, d₀, hd₀, hsum⟩
    have hdiff : x.1 - k₀ • u = d₀ := by rw [← hsum]; abel
    refine ⟨k₀, (k₀ • u).val, by rw [evalGroupZSMul_val]; exact Part.mem_some _, d₀.val,
      by rw [evalGroupSub_val, ← hdiff]; exact Part.mem_some _,
      (mem_compSubgroup_iff _).mp hd₀.1, (mem_compSubgroup_iff _).mp hd₀.2⟩
  let k := (interSearchK (e, g, h, u.val, x.1.val)).get hdomK
  have hk_spec := exists_interSearchK.choose_spec.2.1 _ k (Part.get_mem hdomK)
  rcases hk_spec with ⟨kuVal, hkuVal, wVal, hwVal, hwg, hwh⟩
  have hku_eq : kuVal = (k • u).val :=
    Part.some_injective ((Part.eq_some_iff.mpr hkuVal).symm.trans (evalGroupZSMul_val he k u))
  have hw_eq : wVal = (x.1 - k • u).val := by
    rw [hku_eq, evalGroupSub_val] at hwVal; exact Part.mem_some_iff.mp hwVal
  have hwD : x.1 - k • u ∈ compSubgroup he hg ⊓ compSubgroup he hh :=
    ⟨(mem_compSubgroup_iff _).mpr (hw_eq ▸ hwg), (mem_compSubgroup_iff _).mpr (hw_eq ▸ hwh)⟩
  have hcoe := coe_addEquivOfCyclicInterSplit_of_sub_mem hu_sup hu_disj hv_sup hv_disj hord x hwD
  rw [Part.eq_some_iff.mpr (Part.get_mem hdomK), Part.bind_some,
    evalGroupZSMul_val, Part.bind_some, evalGroupSub_val, Part.bind_some,
    evalGroupZSMul_val, Part.bind_some, evalGroupAdd_val]
  congr 1; exact congrArg CompGroup.val hcoe.symm

end Papers.arxiv_2309_01844
