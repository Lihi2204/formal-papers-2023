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

public import Papers.arxiv_2309_01844.CyclicSplitting
public import Papers.arxiv_2309_01844.Defs
public import Papers.arxiv_2309_01844.InvariantDecomposition
public import Papers.arxiv_2309_01844.NumberedGroups
import all Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2309_01844.FiniteCompositeCancel

/-!
# $\mathbf{0}'$-Computable Cyclic Walker Cancellation (Theorem 2.1)

Full $\mathbf{0}'$-computable cyclic cancellation operator `cyclicCancelFun` for isomorphic cyclic
summands $A \cong B$ in numbered computable abelian groups $\mathcal{G}_e$ (`Draft2.tex`,
Theorem 2.1), handling all three cases uniformly via a $\mathbf{0}'$ decision tree:

1. $A$ trivial ($A = \{0\}$): returns `idGroupIsoIndex`.
2. $A$ finite nontrivial ($A \cong B \cong \mathbb{Z}_n$, $n > 1$): searches with $\mathbf{0}'$
   for generators $a_0 \in A, b_0 \in B$ of order $n$ and delegates to
   `cancelCompositeCyclicIndex`.
3. $A$ infinite cyclic ($A \cong B \cong \mathbb{Z}$): delegates to `findUV` (`CyclicSplitting`)
   and `cyclicInterIsoIndex`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2309_01844.cyclicCancelFun`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_cyclicCancelFun`,
  `Papers.arxiv_2309_01844.cyclic_walker_cancellation`: Theorem 2.1 (five-argument form).
- `Papers.arxiv_2309_01844.cyclicCancelFun₆`,
  `Papers.arxiv_2309_01844.cyclicCancelFun₆_def`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_cyclicCancelFun₆`,
  `Papers.arxiv_2309_01844.cyclic_walker_cancellation_6arg`: Theorem 2.1 (six-argument form).

## Source correspondence

- Theorem 2.1: `Draft2.tex`,
  lines 173–201 and 291–297 (`arXiv:2309.01844`).

## Formalization Notes

- Finite cyclic cancellation avoids the false Lemma 2.2 equality using
  `cancelCompositeCyclicIndex`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### $\mathbf{0}'$-computable predicates and finite cyclic generator search -/

private def IsTrivialSubgroupPred (e a : ℕ) : Prop :=
  ¬ ∃ x : ℕ, x ∈ compSet a ∧ x ≠ groupZeroCode e

private def IsFinNontrivialSubgroupPred (e a : ℕ) : Prop :=
  ∃ x m : ℕ, x ∈ compSet a ∧ x ≠ groupZeroCode e ∧ 0 < m ∧
    groupZeroCode e ∈ evalGroupNSMul e m x

private theorem computablePredIn_isTrivialSubgroupPred :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun q : ℕ × ℕ ↦ IsTrivialSubgroupPred q.1 q.2) := by
  have h1 : REPred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ compSet p.1.2) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.snd.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ≠ groupZeroCode p.1.1) :=
    ((Primrec.eq.comp Primrec.snd (primrec_groupZeroCode.comp
      (Primrec.fst.comp Primrec.fst))).not).computablePred.to_re
  exact (computablePredIn_zeroJump_of_rePred (PaperLib.REPred.exists_primcodable (h1.and h2))).not

private abbrev FNSubWit := (ℕ × ℕ) × (ℕ × ℕ)

private def fnsE (p : FNSubWit) : ℕ := p.1.1
private def fnsA (p : FNSubWit) : ℕ := p.1.2
private def fnsX (p : FNSubWit) : ℕ := p.2.1
private def fnsM (p : FNSubWit) : ℕ := p.2.2

private theorem comp_fnsE : Computable fnsE := Computable.fst.comp Computable.fst
private theorem comp_fnsA : Computable fnsA := Computable.snd.comp Computable.fst
private theorem comp_fnsX : Computable fnsX := Computable.fst.comp Computable.snd
private theorem comp_fnsM : Computable fnsM := Computable.snd.comp Computable.snd

private theorem computablePredIn_isFinNontrivialSubgroupPred :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun q : ℕ × ℕ ↦ IsFinNontrivialSubgroupPred q.1 q.2) := by
  have h1 : REPred (fun p : FNSubWit ↦ fnsX p ∈ compSet (fnsA p)) :=
    (rePred_preimage rePred_mem_compSet (comp_fnsA.pair comp_fnsX)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun p : FNSubWit ↦ fnsX p ≠ groupZeroCode (fnsE p)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (primrec_groupZeroCode.comp (Primrec.fst.comp Primrec.fst))).not).computablePred.to_re
  have h3 : REPred (fun p : FNSubWit ↦ 0 < fnsM p) :=
    (Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.snd.comp Primrec.snd)).computablePred.to_re
  have h4 : REPred (fun p : FNSubWit ↦
      groupZeroCode (fnsE p) ∈ evalGroupNSMul (fnsE p) (fnsM p) (fnsX p)) :=
    (rePred_preimage rePred_zero_nsmul
      ((comp_fnsE.pair comp_fnsX).pair comp_fnsM)).of_eq fun _ ↦ Iff.rfl
  refine (computablePredIn_zeroJump_of_rePred
    (PaperLib.REPred.exists_primcodable (h1.and (h2.and (h3.and h4))))).of_eq fun _ ↦ ?_
  simp only [IsFinNontrivialSubgroupPred, fnsE, fnsA, fnsX, fnsM]
  exact ⟨fun ⟨⟨x, m⟩, h⟩ ↦ ⟨x, m, h⟩, fun ⟨x, m, h⟩ ↦ ⟨(x, m), h⟩⟩

private abbrev FinCycCtx := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

private def fcE' (p : FinCycCtx) : ℕ := p.1.1
private def fcA' (p : FinCycCtx) : ℕ := p.1.2.1
private def fcB' (p : FinCycCtx) : ℕ := p.1.2.2
private def fcA0 (p : FinCycCtx) : ℕ := p.2.1
private def fcB0 (p : FinCycCtx) : ℕ := p.2.2.1
private def fcN' (p : FinCycCtx) : ℕ := p.2.2.2

private theorem comp_fcE' : Computable fcE' := Computable.fst.comp Computable.fst
private theorem comp_fcA' : Computable fcA' :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_fcB' : Computable fcB' :=
  Computable.snd.comp (Computable.snd.comp Computable.fst)
private theorem comp_fcA0 : Computable fcA0 := Computable.fst.comp Computable.snd
private theorem comp_fcB0 : Computable fcB0 :=
  Computable.fst.comp (Computable.snd.comp Computable.snd)
private theorem comp_fcN' : Computable fcN' :=
  Computable.snd.comp (Computable.snd.comp Computable.snd)

private def FinCyclicGenSpec (q : ℕ × ℕ × ℕ) (res : ℕ × ℕ × ℕ) : Prop :=
  let e := q.1; let a := q.2.1; let b := q.2.2
  let a₀ := res.1; let b₀ := res.2.1; let n := res.2.2
  1 < n ∧ a₀ ∈ compSet a ∧ b₀ ∈ compSet b ∧
    groupZeroCode e ∈ evalGroupNSMul e n a₀ ∧
    (∀ m ∈ List.range n, m = 0 ∨ ∃ y ∈ evalGroupNSMul e m a₀, y ≠ groupZeroCode e) ∧
    groupZeroCode e ∈ evalGroupNSMul e n b₀ ∧
    (∀ m ∈ List.range n, m = 0 ∨ ∃ y ∈ evalGroupNSMul e m b₀, y ≠ groupZeroCode e) ∧
    ¬ ∃ x ∈ compSet a, ∀ m ∈ List.range n, ∃ y ∈ evalGroupNSMul e m a₀, y ≠ x

private theorem rePred_finCyclicGen_ord_step (gen : FinCycCtx → ℕ) (hgen : Computable gen) :
    REPred (fun r : FinCycCtx × ℕ ↦ r.2 = 0 ∨
      ∃ y ∈ evalGroupNSMul (fcE' r.1) r.2 (gen r.1), y ≠ groupZeroCode (fcE' r.1)) := by
  have hm0 : REPred (fun r : FinCycCtx × ℕ ↦ r.2 = 0) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).computablePred.to_re
  have h1 : REPred (fun q : (FinCycCtx × ℕ) × ℕ ↦
      q.2 ∈ evalGroupNSMul (fcE' q.1.1) q.1.2 (gen q.1.1)) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      (((comp_fcE'.comp Computable.fst).pair
        (Computable.snd.pair (hgen.comp Computable.fst))).comp
        Computable.fst |>.pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun q : (FinCycCtx × ℕ) × ℕ ↦ q.2 ≠ groupZeroCode (fcE' q.1.1)) :=
    ((Primrec.eq.comp Primrec.snd
      (primrec_groupZeroCode.comp
        (Primrec.fst.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).not).computablePred.to_re
  exact hm0.or (PaperLib.REPred.exists_primcodable (h1.and h2))

private theorem rePred_finCyclicGen_order (gen : FinCycCtx → ℕ) (hgen : Computable gen) :
    REPred (fun p : FinCycCtx ↦
      groupZeroCode (fcE' p) ∈ evalGroupNSMul (fcE' p) (fcN' p) (gen p) ∧
      ∀ m ∈ List.range (fcN' p), m = 0 ∨
        ∃ y ∈ evalGroupNSMul (fcE' p) m (gen p), y ≠ groupZeroCode (fcE' p)) := by
  have hzn : REPred (fun p : FinCycCtx ↦
      groupZeroCode (fcE' p) ∈ evalGroupNSMul (fcE' p) (fcN' p) (gen p)) :=
    (rePred_preimage rePred_zero_nsmul ((comp_fcE'.pair hgen).pair comp_fcN')).of_eq fun _ ↦ Iff.rfl
  have hord := (PaperLib.REPred.forall_mem_list (Primrec.list_range.to_comp.comp comp_fcN')
    (rePred_finCyclicGen_ord_step gen hgen)).of_eq fun _ ↦ Iff.rfl
  exact hzn.and hord

private abbrev MissStepCtx := ((FinCycCtx × ℕ) × ℕ) × ℕ

private def msE (s : MissStepCtx) : ℕ := fcE' s.1.1.1
private def msA0 (s : MissStepCtx) : ℕ := fcA0 s.1.1.1
private def msM (s : MissStepCtx) : ℕ := s.1.2
private def msY (s : MissStepCtx) : ℕ := s.2

private theorem comp_msE : Computable msE :=
  comp_fcE'.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
private theorem comp_msA0 : Computable msA0 :=
  comp_fcA0.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
private theorem comp_msM : Computable msM := Computable.snd.comp Computable.fst
private theorem comp_msY : Computable msY := Computable.snd

private theorem computablePredIn_finCyclicGenSpec :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun p : FinCycCtx ↦ FinCyclicGenSpec p.1 p.2) := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hn : REPred (fun p : FinCycCtx ↦ 1 < fcN' p) :=
    (Primrec.nat_lt.comp (Primrec.const 1)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).computablePred.to_re
  have ha0 : REPred (fun p : FinCycCtx ↦ fcA0 p ∈ compSet (fcA' p)) :=
    (rePred_preimage rePred_mem_compSet (comp_fcA'.pair comp_fcA0)).of_eq fun _ ↦ Iff.rfl
  have hb0 : REPred (fun p : FinCycCtx ↦ fcB0 p ∈ compSet (fcB' p)) :=
    (rePred_preimage rePred_mem_compSet (comp_fcB'.pair comp_fcB0)).of_eq fun _ ↦ Iff.rfl
  have hmiss_step : REPred (fun r : (FinCycCtx × ℕ) × ℕ ↦
      ∃ y ∈ evalGroupNSMul (fcE' r.1.1) r.2 (fcA0 r.1.1), y ≠ r.1.2) := by
    have hmem : REPred (fun s : MissStepCtx ↦
        msY s ∈ evalGroupNSMul (msE s) (msM s) (msA0 s)) :=
      (rePred_preimage rePred_mem_evalGroupNSMul
        ((comp_msE.pair (comp_msM.pair comp_msA0)).pair comp_msY)).of_eq fun _ ↦ Iff.rfl
    have hne : REPred (fun s : MissStepCtx ↦ msY s ≠ s.1.1.2) :=
      ((Primrec.eq.comp Primrec.snd
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).not).computablePred.to_re
    exact (PaperLib.REPred.exists_primcodable (hmem.and hne)).of_eq fun _ ↦ Iff.rfl
  have hmiss_for : REPred (fun q : FinCycCtx × ℕ ↦
      ∀ m ∈ List.range (fcN' q.1),
        ∃ y ∈ evalGroupNSMul (fcE' q.1) m (fcA0 q.1), y ≠ q.2) :=
    (PaperLib.REPred.forall_mem_list
      (Primrec.list_range.to_comp.comp (comp_fcN'.comp Computable.fst))
      hmiss_step).of_eq fun _ ↦ Iff.rfl
  have hmiss_a : REPred (fun q : FinCycCtx × ℕ ↦ q.2 ∈ compSet (fcA' q.1)) :=
    (rePred_preimage rePred_mem_compSet ((comp_fcA'.comp Computable.fst).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have hmiss_x : REPred (fun p : FinCycCtx ↦
      ∃ x ∈ compSet (fcA' p),
        ∀ m ∈ List.range (fcN' p),
          ∃ y ∈ evalGroupNSMul (fcE' p) m (fcA0 p), y ≠ x) :=
    PaperLib.REPred.exists_primcodable (hmiss_a.and hmiss_for)
  have hpos : ComputablePredIn O (fun p : FinCycCtx ↦
      1 < fcN' p ∧ fcA0 p ∈ compSet (fcA' p) ∧ fcB0 p ∈ compSet (fcB' p) ∧
      (groupZeroCode (fcE' p) ∈ evalGroupNSMul (fcE' p) (fcN' p) (fcA0 p) ∧
        ∀ m ∈ List.range (fcN' p), m = 0 ∨
          ∃ y ∈ evalGroupNSMul (fcE' p) m (fcA0 p), y ≠ groupZeroCode (fcE' p)) ∧
      (groupZeroCode (fcE' p) ∈ evalGroupNSMul (fcE' p) (fcN' p) (fcB0 p) ∧
        ∀ m ∈ List.range (fcN' p), m = 0 ∨
          ∃ y ∈ evalGroupNSMul (fcE' p) m (fcB0 p), y ≠ groupZeroCode (fcE' p))) :=
    computablePredIn_zeroJump_of_rePred
      (hn.and (ha0.and (hb0.and
        ((rePred_finCyclicGen_order fcA0 comp_fcA0).and
          (rePred_finCyclicGen_order fcB0 comp_fcB0)))))
  have hneg : ComputablePredIn O (fun p : FinCycCtx ↦
      ¬ ∃ x ∈ compSet (fcA' p),
        ∀ m ∈ List.range (fcN' p),
          ∃ y ∈ evalGroupNSMul (fcE' p) m (fcA0 p), y ≠ x) :=
    (computablePredIn_zeroJump_of_rePred hmiss_x).not
  refine (hpos.and hneg).of_eq fun p ↦ ?_
  simp only [FinCyclicGenSpec, fcE', fcA', fcB', fcA0, fcB0, fcN']
  tauto

private theorem exists_findFiniteCyclicGens :
    ∃ s : ℕ × ℕ × ℕ →. ℕ × ℕ × ℕ, RecursiveIn {(∅ : Set ℕ).jump.oracle} s ∧
      (∀ q, (s q).Dom ↔ ∃ res, FinCyclicGenSpec q res) ∧
      ∀ q, ∀ res ∈ s q, FinCyclicGenSpec q res :=
  exists_zeroJump_selector computablePredIn_finCyclicGenSpec.rePredIn

private noncomputable def findFiniteCyclicGens : ℕ × ℕ × ℕ →. ℕ × ℕ × ℕ :=
  exists_findFiniteCyclicGens.choose

private noncomputable def zmodAddEquivOfGenerator {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 0 < n)
    (a : A) (hord : addOrderOf a = n) (hgen : AddSubgroup.zmultiples a = ⊤) :
    {φ : ZMod n ≃+ A // φ 1 = a} := by
  have _ : NeZero n := ⟨hn.ne'⟩
  let fℤ : ℤ →+ A := zmultiplesHom A a
  have hfn : fℤ n = 0 := by
    change (n : ℤ) • a = 0
    rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero]
  let φ : ZMod n →+ A := ZMod.lift n ⟨fℤ, hfn⟩
  have hφ1 : φ 1 = a := by
    have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := Int.cast_one.symm
    rw [h1]; change ZMod.lift n ⟨fℤ, hfn⟩ ((1 : ℤ) : ZMod n) = a
    rw [ZMod.lift_coe]; simp [fℤ]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
    have hz_val : ((z.val : ℤ) : ZMod n) = z := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hzm : (z.val : ℤ) • a = 0 := by
      rw [← hz_val] at hz
      change ZMod.lift n ⟨fℤ, hfn⟩ ((z.val : ℤ) : ZMod n) = 0 at hz
      rwa [ZMod.lift_coe] at hz
    have hzmE : z.val • a = 0 := by rwa [← natCast_zsmul]
    have hdvd : addOrderOf a ∣ z.val := addOrderOf_dvd_of_nsmul_eq_zero hzmE
    rw [hord] at hdvd
    rw [← hz_val, Int.cast_natCast, (ZMod.natCast_eq_zero_iff z.val n).mpr hdvd]
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hy : y ∈ AddSubgroup.zmultiples a := by rw [hgen]; trivial
    rcases AddSubgroup.mem_zmultiples_iff.mp hy with ⟨k, rfl⟩
    refine ⟨(k : ZMod n), ?_⟩
    change ZMod.lift n ⟨fℤ, hfn⟩ (k : ZMod n) = k • a
    rw [ZMod.lift_coe]; rfl
  exact ⟨AddEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ1⟩

private theorem isAddCyclic_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) [hA : IsAddCyclic A] : IsAddCyclic B := by
  obtain ⟨g, hg⟩ := hA.exists_generator
  refine ⟨⟨e g, fun y ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hg (e.symm y)
  exact ⟨k, by
    change k • e g = y
    dsimp only at hk
    rw [← map_zsmul]; change e (k • g) = y; rw [hk, e.apply_symm_apply]⟩

/-- $\mathbf{0}'$-recursive cyclic Walker cancellation operator taking `(e, a, b, g, h)` and
returning an index for a computable isomorphism `G ≃+ H` (`Draft2.tex`, Theorem 2.1). -/
noncomputable def cyclicCancelFun (q : ℕ × ℕ × ℕ × ℕ × ℕ) : Part ℕ := by
  classical
  exact if IsTrivialSubgroupPred q.1 q.2.1 then Part.some idGroupIsoIndex
  else if IsFinNontrivialSubgroupPred q.1 q.2.1 then
    (findFiniteCyclicGens (q.1, q.2.1, q.2.2.1)).map fun res ↦
      cancelCompositeCyclicIndex q.1 q.2.2.2.1 q.2.2.2.2 res.1 res.2.1 res.2.2
  else
    (findUV q).map fun uv ↦
      cyclicInterIsoIndex q.1 q.2.2.2.1 q.2.2.2.2 uv.1 uv.2

private theorem cyclicCancelFun_of_triv (e a b g h : ℕ)
    (htriv : IsTrivialSubgroupPred e a) :
    cyclicCancelFun (e, a, b, g, h) = Part.some idGroupIsoIndex := by
  unfold cyclicCancelFun; dsimp only; split_ifs; rfl

private theorem cyclicCancelFun_of_fin (e a b g h : ℕ)
    (h1 : ¬IsTrivialSubgroupPred e a) (h2 : IsFinNontrivialSubgroupPred e a) :
    cyclicCancelFun (e, a, b, g, h) =
      (findFiniteCyclicGens (e, a, b)).map fun res ↦
        cancelCompositeCyclicIndex e g h res.1 res.2.1 res.2.2 := by
  unfold cyclicCancelFun; dsimp only; split_ifs; rfl

private theorem cyclicCancelFun_of_inf (e a b g h : ℕ)
    (h1 : ¬IsTrivialSubgroupPred e a) (h2 : ¬IsFinNontrivialSubgroupPred e a) :
    cyclicCancelFun (e, a, b, g, h) =
      (findUV (e, a, b, g, h)).map fun uv ↦
        cyclicInterIsoIndex e g h uv.1 uv.2 := by
  unfold cyclicCancelFun; dsimp only; split_ifs; rfl

theorem recursiveIn_zeroJump_cyclicCancelFun :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} cyclicCancelFun := by
  classical
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  let ea : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1, q.2.1)
  have hea : ComputableIn O ea :=
    (Computable.fst.pair (Computable.fst.comp Computable.snd)).computableIn
  have h1 : RecursiveIn O (fun _ : ℕ × ℕ × ℕ × ℕ × ℕ ↦ Part.some idGroupIsoIndex) :=
    (Computable.const idGroupIsoIndex).computableIn.recursiveIn
  have hfin : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (findFiniteCyclicGens (q.1, q.2.1, q.2.2.1)).map fun res ↦
        cancelCompositeCyclicIndex q.1 q.2.2.2.1 q.2.2.2.2 res.1 res.2.1 res.2.2) := by
    let eab : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun q ↦ (q.1, q.2.1, q.2.2.1)
    have heab : Computable eab :=
      Computable.fst.pair
        ((Computable.fst.comp Computable.snd).pair
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))
    have hfg : RecursiveIn O findFiniteCyclicGens := exists_findFiniteCyclicGens.choose_spec.1
    have hs : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ findFiniteCyclicGens (eab q)) :=
      (RecursiveIn.bind heab.computableIn.recursiveIn hfg).of_eq fun _ ↦ Part.bind_some _ _
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n : Part (ℕ × ℕ × ℕ × ℕ × ℕ)).bind
          fun a ↦ Part.map encode (Part.some a) :=
      (Computable.id (α := ℕ × ℕ × ℕ × ℕ × ℕ)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦
        (decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n : Part (ℕ × ℕ × ℕ × ℕ × ℕ)).map encode :=
      hid₀.of_eq fun n ↦ by
        cases decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n <;> simp [Part.bind_some_eq_map]
    have hp : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
        (findFiniteCyclicGens (eab q)).map fun res ↦ (q, res)) := by
      refine (Nat.RecursiveIn.pair hid hs).of_eq fun n ↦ ?_
      cases decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n with
      | none => simp [Seq.seq]
      | some a =>
        simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
        ext k
        rw [Part.mem_map_iff, Part.mem_map_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨r, hr, rfl⟩ := (Part.mem_map_iff _).mp hy
          exact ⟨(a, r), Part.mem_map (fun r ↦ (a, r)) hr, by simp [encode_prod_val]⟩
        · rintro ⟨p, hp', rfl⟩
          obtain ⟨r, hr, rfl⟩ := (Part.mem_map_iff _).mp hp'
          exact ⟨encode r, Part.mem_map encode hr, by simp [encode_prod_val]⟩
    have hc : Computable (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦
        cancelCompositeCyclicIndex p.1.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
      let P := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
      have he : Computable (fun p : P ↦ p.1.1) := Computable.fst.comp Computable.fst
      have hg : Computable (fun p : P ↦ p.1.2.2.2.1) :=
        Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp Computable.fst)))
      have hh : Computable (fun p : P ↦ p.1.2.2.2.2) :=
        Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp Computable.fst)))
      have hr1 : Computable (fun p : P ↦ p.2.1) := Computable.fst.comp Computable.snd
      have hr2 : Computable (fun p : P ↦ p.2.2.1) :=
        Computable.fst.comp (Computable.snd.comp Computable.snd)
      have hr3 : Computable (fun p : P ↦ p.2.2.2) :=
        Computable.snd.comp (Computable.snd.comp Computable.snd)
      exact (computable_cancelCompositeCyclicIndex.comp
        (he.pair (hg.pair (hh.pair (hr1.pair (hr2.pair hr3)))))).of_eq
        (g := fun p : P ↦
          cancelCompositeCyclicIndex p.1.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2)
        fun _ ↦ rfl
    refine (RecursiveIn.bind hp hc.computableIn.recursiveIn).of_eq fun q ↦ Part.ext fun z ↦ ?_
    simp only [Part.bind_some_eq_map, Part.mem_map_iff, eab]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, h⟩ ↦ ⟨r, hr, h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨(q, r), ⟨r, hr, rfl⟩, h⟩⟩
  have hinf : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (findUV q).map fun uv ↦ cyclicInterIsoIndex q.1 q.2.2.2.1 q.2.2.2.2 uv.1 uv.2) := by
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n : Part (ℕ × ℕ × ℕ × ℕ × ℕ)).bind
          fun a ↦ Part.map encode (Part.some a) :=
      (Computable.id (α := ℕ × ℕ × ℕ × ℕ × ℕ)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦
        (decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n : Part (ℕ × ℕ × ℕ × ℕ × ℕ)).map encode :=
      hid₀.of_eq fun n ↦ by
        cases decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n <;> simp [Part.bind_some_eq_map]
    have hp : RecursiveIn O (fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦
        (findUV q).map fun uv ↦ (q, uv)) := by
      refine (Nat.RecursiveIn.pair hid recursiveIn_zeroJump_findUV).of_eq fun n ↦ ?_
      cases decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) n with
      | none => simp [Seq.seq]
      | some a =>
        simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
        ext k
        rw [Part.mem_map_iff, Part.mem_map_iff]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨uv, huv, rfl⟩ := (Part.mem_map_iff _).mp hy
          exact ⟨(a, uv), Part.mem_map (fun uv ↦ (a, uv)) huv, by simp [encode_prod_val]⟩
        · rintro ⟨p, hp', rfl⟩
          obtain ⟨uv, huv, rfl⟩ := (Part.mem_map_iff _).mp hp'
          exact ⟨encode uv, Part.mem_map encode huv, by simp [encode_prod_val]⟩
    have hc : Computable (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) ↦
        cyclicInterIsoIndex p.1.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2) := by
      let P := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)
      have he : Computable (fun p : P ↦ p.1.1) := Computable.fst.comp Computable.fst
      have hg : Computable (fun p : P ↦ p.1.2.2.2.1) :=
        Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp Computable.fst)))
      have hh : Computable (fun p : P ↦ p.1.2.2.2.2) :=
        Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.snd.comp Computable.fst)))
      have hu : Computable (fun p : P ↦ p.2.1) := Computable.fst.comp Computable.snd
      have hv : Computable (fun p : P ↦ p.2.2) := Computable.snd.comp Computable.snd
      exact (computable_cyclicInterIsoIndex.comp
        (he.pair (hg.pair (hh.pair (hu.pair hv))))).of_eq
        (g := fun p : P ↦ cyclicInterIsoIndex p.1.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2)
        fun _ ↦ rfl
    refine (RecursiveIn.bind hp hc.computableIn.recursiveIn).of_eq fun q ↦ Part.ext fun z ↦ ?_
    simp only [Part.bind_some_eq_map, Part.mem_map_iff]
    exact ⟨fun ⟨_, ⟨uv, huv, rfl⟩, h⟩ ↦ ⟨uv, huv, h⟩,
      fun ⟨uv, huv, h⟩ ↦ ⟨(q, uv), ⟨uv, huv, rfl⟩, h⟩⟩
  have h23 := recursiveIn_ite (computablePredIn_isFinNontrivialSubgroupPred.preimage hea) hfin hinf
  exact (recursiveIn_ite (computablePredIn_isTrivialSubgroupPred.preimage hea) h1 h23).of_eq
    fun q ↦ by unfold cyclicCancelFun; split_ifs <;> rfl

attribute [local irreducible] cyclicCancelFun

private theorem order_of_evalGroupNSMul_spec {e s n x : ℕ} {he : IsCompAbelianGroupIndex e}
    (hs : IsCompSubgroupIndex he s) (hx : x ∈ compSet s)
    (hn : 0 < n) (hz : groupZeroCode e ∈ evalGroupNSMul e n x)
    (hmin : ∀ m ∈ List.range n, m = 0 ∨ ∃ y ∈ evalGroupNSMul e m x, y ≠ groupZeroCode e) :
    addOrderOf (compSubgroupElem he hs x) = n := by
  let a := compSubgroupElem he hs x
  have ha_val : a.1.val = x := compSubgroupElem_val hx
  have hnx : n • a = 0 := by
    rw [← ha_val, evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he] at hz
    exact Subtype.ext (CompGroup.ext hz.symm)
  have hdvd : addOrderOf a ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnx
  have hpos : 0 < addOrderOf a := Nat.pos_of_dvd_of_pos hdvd hn
  have hle : addOrderOf a ≤ n := Nat.le_of_dvd hn hdvd
  by_contra hne
  rcases hmin (addOrderOf a) (List.mem_range.mpr (lt_of_le_of_ne hle hne)) with h0 | ⟨y, hy, hy0⟩
  · omega
  · rw [← ha_val, evalGroupNSMul_val, Part.mem_some_iff] at hy
    have h0 : ((addOrderOf a • a).1).val = groupZeroCode e := by
      rw [addOrderOf_nsmul_eq_zero, AddSubgroup.coe_zero, CompGroup.zero_val he]
    exact hy0 (hy ▸ h0)

/-- Theorem 2.1: $\mathbf{0}'$-recursive cyclic cancellation. Given
indices `(e, a, b, g, h)` representing $E = A \oplus G = B \oplus H$ with $A \cong B$ cyclic,
`cyclicCancelFun (e, a, b, g, h)` converges to an isomorphism index `G ≃+ H`. -/
theorem cyclic_walker_cancellation {e a b g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb))
    (hA_cyc : IsAddCyclic (compSubgroup he ha)) :
    ∃ idx ∈ cyclicCancelFun (e, a, b, g, h), IsGroupIsoIndex he hg hh idx := by
  let A := compSubgroup he ha
  let B := compSubgroup he hb
  let G := compSubgroup he hg
  let H := compSubgroup he hh
  obtain ⟨eAB⟩ := hAB
  have hB_cyc : IsAddCyclic B := isAddCyclic_of_addEquiv eAB
  by_cases htriv : IsTrivialSubgroupPred e a
  · have hA_bot : A = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      change x = 0
      by_contra hx0
      apply htriv
      exact ⟨x.val, (mem_compSubgroup_iff x).mp hx, fun h ↦ hx0 (CompGroup.ext
        (h.trans (CompGroup.zero_val he).symm))⟩
    have hB_bot : B = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
      have h0 : (⟨y, hy⟩ : B) = 0 := by
        rw [← eAB.apply_symm_apply ⟨y, hy⟩]
        have hsym : eAB.symm ⟨y, hy⟩ = 0 := Subtype.ext (by
          change (eAB.symm ⟨y, hy⟩).1 = (0 : CompGroup he)
          rw [← AddSubgroup.mem_bot, ← hA_bot]
          exact (eAB.symm ⟨y, hy⟩).2)
        rw [hsym, map_zero]
      exact congrArg Subtype.val h0
    have hG_top : G = ⊤ := by
      have h1 := hAG.codisjoint.eq_top
      change A ⊔ G = ⊤ at h1
      rwa [hA_bot, bot_sup_eq] at h1
    have hH_top : H = ⊤ := by
      have h1 := hBH.codisjoint.eq_top
      change B ⊔ H = ⊤ at h1
      rwa [hB_bot, bot_sup_eq] at h1
    refine ⟨idGroupIsoIndex, ?_, isGroupIsoIndex_id he hg hh (hG_top.trans hH_top.symm)⟩
    rw [cyclicCancelFun_of_triv e a b g h htriv]
    exact Part.mem_some _
  · by_cases hfin : IsFinNontrivialSubgroupPred e a
    · obtain ⟨aGen, haGen⟩ := hA_cyc.exists_generator
      obtain ⟨bGen, hbGen⟩ := hB_cyc.exists_generator
      have haGen_ord : IsOfFinAddOrder aGen := by
        obtain ⟨x, m, hxg, hx0, hm0, hx0'⟩ := hfin
        let xA : A := ⟨⟨x, ha.subset_dom hxg⟩, (mem_compSubgroup_iff _).mpr hxg⟩
        have hxA_ne : xA ≠ 0 := fun h ↦ hx0 <|
          (congrArg (fun t : A ↦ t.1.val) h).trans (CompGroup.zero_val he)
        obtain ⟨k, hk⟩ := haGen xA
        have hk0 : k ≠ 0 := by
          rintro rfl; simp only [zero_smul] at hk; exact hxA_ne hk.symm
        have hmx : m • xA = 0 := by
          change groupZeroCode e ∈ evalGroupNSMul e m xA.1.val at hx0'
          rw [evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he] at hx0'
          exact Subtype.ext (CompGroup.ext hx0'.symm)
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨m * k.natAbs, Nat.mul_pos hm0 (Int.natAbs_pos.mpr hk0), ?_⟩
        have hk_abs : ((m : ℤ) * (k.natAbs : ℤ)) • aGen = 0 := by
          dsimp only at hk
          rcases Int.natAbs_eq k with hpos | hneg
          · rw [← hpos, mul_zsmul, hk, natCast_zsmul, hmx]
          · rw [show (k.natAbs : ℤ) = -k by omega, mul_neg, neg_smul, mul_zsmul, hk,
              natCast_zsmul, hmx, neg_zero]
        rwa [← natCast_zsmul, Nat.cast_mul]
      let n := addOrderOf aGen
      have hn_pos : 0 < n := addOrderOf_pos_iff.mpr haGen_ord
      have _ : NeZero n := ⟨hn_pos.ne'⟩
      have haGen_top : AddSubgroup.zmultiples aGen = ⊤ :=
        eq_top_iff.mpr fun y _ ↦ AddSubgroup.mem_zmultiples_iff.mpr (haGen y)
      obtain ⟨eA0, heA0⟩ := zmodAddEquivOfGenerator hn_pos aGen rfl haGen_top
      have hcardA : Nat.card A = n := by rw [← Nat.card_congr eA0.toEquiv, Nat.card_zmod]
      have hA_fin : Finite A := Finite.of_equiv (ZMod n) eA0.toEquiv
      have hB_fin : Finite B := Finite.of_equiv A eAB.toEquiv
      have hcardB : Nat.card B = n := by rw [← Nat.card_congr eAB.toEquiv, hcardA]
      have hntrivA : 1 < n := by
        by_contra hle
        have hn1 : n = 1 := by omega
        have h0A : aGen = 0 := by
          have := addOrderOf_nsmul_eq_zero (x := aGen)
          simpa [n, hn1] using this
        apply htriv
        rintro ⟨x, hxg, hx0⟩
        let xA : A := ⟨⟨x, ha.subset_dom hxg⟩, (mem_compSubgroup_iff _).mpr hxg⟩
        obtain ⟨k, hk⟩ := haGen xA
        change k • aGen = xA at hk
        rw [h0A, smul_zero] at hk
        exact hx0 ((congrArg (fun t : A ↦ t.1.val) hk.symm).trans (CompGroup.zero_val he))
      have hbGen_top : AddSubgroup.zmultiples bGen = ⊤ :=
        eq_top_iff.mpr fun y _ ↦ AddSubgroup.mem_zmultiples_iff.mpr (hbGen y)
      have hbGen_ord : addOrderOf bGen = n := by
        rw [← Nat.card_zmultiples, hbGen_top]
        have htop_card : Nat.card (⊤ : AddSubgroup B) = Nat.card B :=
          Nat.card_congr AddSubgroup.topEquiv.toEquiv
        rw [htop_card, hcardB]
      have hdom : (findFiniteCyclicGens (e, a, b)).Dom := by
        dsimp only [findFiniteCyclicGens]
        rw [exists_findFiniteCyclicGens.choose_spec.2.1]
        refine ⟨(aGen.1.val, bGen.1.val, n), hntrivA,
          (mem_compSubgroup_iff _).mp aGen.2, (mem_compSubgroup_iff _).mp bGen.2,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he,
            show n • aGen.1 = (n • aGen).1 from rfl, addOrderOf_nsmul_eq_zero]; rfl
        · intro m hm
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · exact Or.inl rfl
          · refine Or.inr ⟨(m • aGen.1).val, by rw [evalGroupNSMul_val]; exact Part.mem_some _, ?_⟩
            intro h0
            have hmE : m • aGen = 0 := Subtype.ext (CompGroup.ext
              (h0.trans (CompGroup.zero_val he).symm))
            exact Nat.not_dvd_of_pos_of_lt hm0 (List.mem_range.mp hm)
              (addOrderOf_dvd_of_nsmul_eq_zero hmE)
        · rw [evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he,
            show n • bGen.1 = (n • bGen).1 from rfl, ← hbGen_ord, addOrderOf_nsmul_eq_zero]; rfl
        · intro m hm
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · exact Or.inl rfl
          · refine Or.inr ⟨(m • bGen.1).val, by rw [evalGroupNSMul_val]; exact Part.mem_some _, ?_⟩
            intro h0
            have hmE : m • bGen = 0 := Subtype.ext (CompGroup.ext
              (h0.trans (CompGroup.zero_val he).symm))
            have hdvd : addOrderOf bGen ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hmE
            rw [hbGen_ord] at hdvd
            exact Nat.not_dvd_of_pos_of_lt hm0 (List.mem_range.mp hm) hdvd
        · rintro ⟨x, hxg, hmiss⟩
          let xA : A := ⟨⟨x, ha.subset_dom hxg⟩, (mem_compSubgroup_iff _).mpr hxg⟩
          obtain ⟨k, hk⟩ := haGen xA
          let m : ℕ := (k % (n : ℤ)).toNat
          have hm_lt : m < n := by
            have h1 : (0 : ℤ) ≤ k % (n : ℤ) :=
              Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn_pos.ne')
            have h2 : k % (n : ℤ) < n := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn_pos)
            omega
          obtain ⟨y, hy, hyx⟩ := hmiss m (List.mem_range.mpr hm_lt)
          rw [evalGroupNSMul_val, Part.mem_some_iff] at hy
          have hmod : (m : ℤ) • aGen = k • aGen := by
            have hq : k = (k / n) * n + k % n := by rw [mul_comm, Int.mul_ediv_add_emod]
            conv_rhs => rw [hq, add_zsmul, mul_zsmul]
            have hna : (n : ℤ) • aGen = 0 := by simp [n, addOrderOf_nsmul_eq_zero]
            have hm_cast : (m : ℤ) = k % (n : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn_pos.ne'))
            rw [hna, smul_zero, zero_add, hm_cast]
          have hmx : (m • aGen.1).val = x := by
            have hmA : m • aGen = xA := by dsimp only at hk; rw [← natCast_zsmul, hmod, hk]
            exact congrArg (fun t : A ↦ t.1.val) hmA
          exact hyx (hy ▸ hmx)
      let res := (findFiniteCyclicGens (e, a, b)).get hdom
      obtain ⟨hm1, ha₀a, hb₀b, hna0, hordA, hnb0, hordB, hcovA⟩ :=
        exists_findFiniteCyclicGens.choose_spec.2.2 (e, a, b) res (Part.get_mem hdom)
      dsimp only at hm1 ha₀a hb₀b hna0 hordA hnb0 hordB hcovA
      let a₀ := compSubgroupElem he ha res.1
      let b₀ := compSubgroupElem he hb res.2.1
      have ha₀_ord : addOrderOf a₀ = res.2.2 :=
        order_of_evalGroupNSMul_spec ha ha₀a (by omega) hna0 hordA
      have hb₀_ord : addOrderOf b₀ = res.2.2 :=
        order_of_evalGroupNSMul_spec hb hb₀b (by omega) hnb0 hordB
      have ha₀_top : AddSubgroup.zmultiples a₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        by_contra hnot
        refine hcovA ⟨x.1.val, (mem_compSubgroup_iff x.1).mp x.2, fun m hm ↦ ?_⟩
        have hmem_m : (m • a₀.1).val ∈ evalGroupNSMul e m res.1 := by
          rw [← compSubgroupElem_val ha₀a, evalGroupNSMul_val]; exact Part.mem_some _
        refine ⟨(m • a₀.1).val, hmem_m, fun heq ↦ hnot ?_⟩
        have hm_eq : m • a₀ = x := Subtype.ext (CompGroup.ext heq)
        exact hm_eq ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a₀) m
      obtain ⟨eA, heA⟩ := zmodAddEquivOfGenerator (by omega) a₀ ha₀_ord ha₀_top
      have _ : NeZero res.2.2 := ⟨by omega⟩
      have hcardA' : Nat.card A = res.2.2 := by rw [← Nat.card_congr eA.toEquiv, Nat.card_zmod]
      have hcardB' : Nat.card B = res.2.2 := by rw [← Nat.card_congr eAB.toEquiv, hcardA']
      have hb₀_top : AddSubgroup.zmultiples b₀ = ⊤ := by
        apply AddSubgroup.eq_top_of_card_eq (AddSubgroup.zmultiples b₀)
        rw [Nat.card_zmultiples, hb₀_ord, hcardB']
      obtain ⟨eB, heB⟩ := zmodAddEquivOfGenerator (by omega) b₀ hb₀_ord hb₀_top
      have hiso := isGroupIsoIndex_cancelCompositeCyclicIndex (n := res.2.2) (by omega) he hg hh
        hAG hBH eA eB
      have h1_eq : (eA 1).1.val = res.1 := by rw [heA]; exact compSubgroupElem_val ha₀a
      have h2_eq : (eB 1).1.val = res.2.1 := by rw [heB]; exact compSubgroupElem_val hb₀b
      rw [h1_eq, h2_eq] at hiso
      refine ⟨cancelCompositeCyclicIndex e g h res.1 res.2.1 res.2.2, ?_, hiso⟩
      rw [cyclicCancelFun_of_fin e a b g h htriv hfin]
      exact Part.mem_map _ (Part.get_mem hdom)
    · have hA_tf : ∀ x : A, IsOfFinAddOrder x → x = 0 := fun x hx_ord ↦ by
        by_contra hx0
        obtain ⟨m, hm0, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx_ord
        apply hfin
        refine ⟨x.1.val, m, (mem_compSubgroup_iff x.1).mp x.2, fun h0 ↦ hx0 (Subtype.ext
          (CompGroup.ext (h0.trans (CompGroup.zero_val he).symm))), hm0, ?_⟩
        rw [evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he,
          show m • x.1 = (m • x).1 from rfl, hmx]; rfl
      obtain ⟨u, v, huv, hu_mem, hv_mem, ⟨hu_sup, hu_disj⟩, ⟨hv_sup, hv_disj⟩⟩ :=
        findUV_spec_of_torsionFree he ha hb hg hh hAG hBH ⟨eAB⟩ hA_cyc hB_cyc hA_tf
      have hiso := isGroupIsoIndex_cyclicInterIsoIndex he ha hb hg hh hAG hBH ⟨eAB⟩ hA_cyc
        hu_sup hu_disj hv_sup hv_disj
      rw [compSubgroupElem_val hu_mem, compSubgroupElem_val hv_mem] at hiso
      refine ⟨cyclicInterIsoIndex e g h u v, ?_, hiso⟩
      rw [cyclicCancelFun_of_inf e a b g h htriv hfin]
      exact Part.mem_map _ huv

/-- Six-argument wrapper around `cyclicCancelFun` matching the `(e, a, b, g, h, r)` signature
in `Draft2.tex` Theorem 2.1. -/
noncomputable def cyclicCancelFun₆ (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Part ℕ :=
  cyclicCancelFun (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)

theorem cyclicCancelFun₆_def (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    cyclicCancelFun₆ q = cyclicCancelFun (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1) := by
  rfl

theorem recursiveIn_zeroJump_cyclicCancelFun₆ :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} cyclicCancelFun₆ := by
  have harg : Computable (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)) :=
    Computable.fst.pair
      ((Computable.fst.comp Computable.snd).pair
        ((Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
          ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))).pair
            (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
              (Computable.snd.comp Computable.snd)))))))
  exact (RecursiveIn.bind harg.computableIn.recursiveIn recursiveIn_zeroJump_cyclicCancelFun).of_eq
    fun _ ↦ Part.bind_some _ _

/-- Theorem 2.1 (, six-argument form including the unused rank
parameter `r`). -/
theorem cyclic_walker_cancellation_6arg {e a b g h r : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb))
    (hA_cyc : IsAddCyclic (compSubgroup he ha)) :
    ∃ idx ∈ cyclicCancelFun₆ (e, a, b, g, h, r), IsGroupIsoIndex he hg hh idx :=
  cyclic_walker_cancellation he ha hb hg hh hAG hBH hAB hA_cyc

end Papers.arxiv_2309_01844
