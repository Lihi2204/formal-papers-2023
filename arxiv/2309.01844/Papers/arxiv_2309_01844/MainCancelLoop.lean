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

public import Papers.arxiv_2309_01844.CyclicCancellation
public import Papers.arxiv_2309_01844.FiniteCyclicCancellation
public import Papers.arxiv_2309_01844.NumberedGroups
import all Papers.arxiv_2309_01844.NumberedGroups
import Papers.arxiv_2309_01844.FinitePrimePowerCancel
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import TauCeti.Computability.Primrec.Bitwise

/-!
# $\mathbf{0}'$-Computable Inductive Cyclic-Peeling Loop (Theorem 2.6)

Implements the bounded $(k + r)$-step inductive cyclic-peeling loop for Theorem 2.6
(`Draft2.tex`, lines 415–426) on numbered computable abelian groups $\mathcal{G}_e$. Each step
peels the head cyclic summands $A_1 = \langle a_0 \rangle$ and $B_1 = \langle b_0 \rangle$ and
their complementary tail subgroups $G'$ and $H'$ via `peelHeadSubgroupIndex` and
`peelTailSubgroupIndex`, applies the $\mathbf{0}'$-computable cyclic cancellation operator
`cyclicCancelFun` (`CyclicCancellation`), transports the remaining `as'` generators via
`evalPartMap`, pushes $G$ forward into $H'$ via `mapSubgroupIndex`, restricts the ambient group
via `restrictGroupIndex`, and composes the accumulated isomorphism index with `compIsoIndex`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2309_01844.MainCancelState`: state tuple `((e, g, h), (as, bs), accIdx)` for
  the inductive cyclic-peeling loop.
- `Papers.arxiv_2309_01844.mainCancelStep`, `Papers.arxiv_2309_01844.mainCancelIter`,
  `Papers.arxiv_2309_01844.mainCancelIter_def`, `Papers.arxiv_2309_01844.mainCancelIter_zero`,
  `Papers.arxiv_2309_01844.mainCancelIter_succ_left`: single-step peeling operator and its
  $n$-step iteration.
- `Papers.arxiv_2309_01844.recursiveIn_zeroJump_mainCancelStep`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_mainCancelIter`: $\mathbf{0}'$-recursiveness
  of the single step and bounded loop iteration.
- `Papers.arxiv_2309_01844.isGroupIsoIndex_mainCancelIter`: correctness by induction on `n`,
  producing an accumulated isomorphism index `G₀ ≃+ H₀`.

## Source correspondence

- Iterative cyclic-peeling loop for Theorem 2.6:
  `Draft2.tex`, lines 415–426 (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### Bounded inductive cyclic-peeling state, step, and iteration -/

/-- Loop state `((e, g, h), (as, bs), accIdx)` carrying the current ambient group index `e`,
current subgroup indices `(g, h)`, remaining generator lists `(as, bs)`, and accumulated
isomorphism index `accIdx`. -/
abbrev MainCancelState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × ℕ

/-- Single inductive cyclic-peeling step on `MainCancelState`: when both generator lists are
nonempty, peels head cyclic subgroups `(a₁, b₁)` and tail complements `(g', h')`, invokes
`cyclicCancelFun (e, a₁, b₁, g', h')` to obtain `f₁ : G' ≃+ H'`, maps `as'` through `f₁`,
pushes `g` forward into `H'`, restricts `e` to `h'`, and composes `accIdx` with `f₁`. -/
noncomputable def mainCancelStep (s : MainCancelState) : Part MainCancelState :=
  match s.2.1.1, s.2.1.2 with
  | a₀ :: as', b₀ :: bs' =>
    let e := s.1.1
    let g := s.1.2.1
    let h := s.1.2.2
    let accIdx := s.2.2
    let a₁ := peelHeadSubgroupIndex e g (a₀ :: as')
    let b₁ := peelHeadSubgroupIndex e h (b₀ :: bs')
    let g' := peelTailSubgroupIndex e g (a₀ :: as')
    let h' := peelTailSubgroupIndex e h (b₀ :: bs')
    (cyclicCancelFun (e, a₁, b₁, g', h')).bind fun f₁ ↦
      (evalPartMap evalCode f₁ as').map fun as'' ↦
        ((restrictGroupIndex e h', mapSubgroupIndex e g' h' f₁ g, h), (as'', bs'),
          compIsoIndex accIdx f₁)
  | _, _ => Part.some s

private theorem mainCancelStep_def (s : MainCancelState) :
    mainCancelStep s =
      match s.2.1.1, s.2.1.2 with
      | a₀ :: as', b₀ :: bs' =>
        let e := s.1.1
        let g := s.1.2.1
        let h := s.1.2.2
        let accIdx := s.2.2
        let a₁ := peelHeadSubgroupIndex e g (a₀ :: as')
        let b₁ := peelHeadSubgroupIndex e h (b₀ :: bs')
        let g' := peelTailSubgroupIndex e g (a₀ :: as')
        let h' := peelTailSubgroupIndex e h (b₀ :: bs')
        (cyclicCancelFun (e, a₁, b₁, g', h')).bind fun f₁ ↦
          (evalPartMap evalCode f₁ as').map fun as'' ↦
            ((restrictGroupIndex e h', mapSubgroupIndex e g' h' f₁ g, h), (as'', bs'),
              compIsoIndex accIdx f₁)
      | _, _ => Part.some s := by
  rfl

/-- `mainCancelStep` is the identity when the first generator list is empty. -/
theorem mainCancelStep_nil_left (e g h : ℕ) (bs : List ℕ) (accIdx : ℕ) :
    mainCancelStep ((e, g, h), ([], bs), accIdx) = Part.some ((e, g, h), ([], bs), accIdx) := by
  rfl

/-- `mainCancelStep` is the identity when the second generator list is empty. -/
theorem mainCancelStep_nil_right (e g h : ℕ) (as : List ℕ) (accIdx : ℕ) :
    mainCancelStep ((e, g, h), (as, []), accIdx) = Part.some ((e, g, h), (as, []), accIdx) := by
  cases as <;> rfl

/-- Bounded `n`-step iteration of `mainCancelStep` starting from state `s`. -/
noncomputable def mainCancelIter (p : MainCancelState × ℕ) : Part MainCancelState :=
  Nat.rec (Part.some p.1) (fun _ ih ↦ ih.bind mainCancelStep) p.2

/-- Definitional unfolding of `mainCancelIter` as `Nat.rec`. -/
theorem mainCancelIter_def (p : MainCancelState × ℕ) :
    mainCancelIter p = Nat.rec (Part.some p.1) (fun _ ih ↦ ih.bind mainCancelStep) p.2 := by
  rfl

/-- Zero-step base equation for `mainCancelIter`. -/
theorem mainCancelIter_zero (s : MainCancelState) :
    mainCancelIter (s, 0) = Part.some s := by
  rfl

/-- Right-associative successor equation for `mainCancelIter`. -/
theorem mainCancelIter_succ (s : MainCancelState) (n : ℕ) :
    mainCancelIter (s, n + 1) = (mainCancelIter (s, n)).bind mainCancelStep := by
  rfl

/-- Left-associative successor equation for `mainCancelIter`: runs `mainCancelStep s` first,
then iterates `n` more steps from the resulting state. -/
theorem mainCancelIter_succ_left (s : MainCancelState) (n : ℕ) :
    mainCancelIter (s, n + 1) = (mainCancelStep s).bind fun s' ↦ mainCancelIter (s', n) := by
  induction n with
  | zero => simp [mainCancelIter_succ, mainCancelIter_zero]
  | succ n ih =>
    rw [mainCancelIter_succ, ih, Part.bind_assoc]
    rfl

/-! ### $\mathbf{0}'$-recursiveness of `mainCancelStep` and `mainCancelIter` -/

private theorem recursiveIn_bind_ctx {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α × β →. γ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind fun b ↦ g (a, b)) := by
  have hp : RecursiveIn O (fun a ↦ (f a).map fun b ↦ (a, b)) := by
    change Nat.RecursiveIn O fun n ↦
      (decode (α := α) n : Part α).bind fun a ↦ Part.map encode ((f a).map fun b ↦ (a, b))
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := α) n : Part α).bind fun a ↦ Part.map encode (Part.some a) :=
      (Computable.id (α := α)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦ (decode (α := α) n : Part α).map encode :=
      hid₀.of_eq fun n ↦ by
        cases decode (α := α) n with
        | none => simp
        | some a => simp [Part.bind_some_eq_map]
    have hf' : Nat.RecursiveIn O fun n ↦
        (decode (α := α) n : Part α).bind fun a ↦ (f a).map encode := hf
    refine (Nat.RecursiveIn.pair hid hf').of_eq fun n ↦ ?_
    cases decode (α := α) n with
    | none => simp [Seq.seq]
    | some a =>
      simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
      ext k
      rw [Part.mem_map_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hy
        exact ⟨(a, b), Part.mem_map (fun b ↦ (a, b)) hb, by simp [encode_prod_val]⟩
      · rintro ⟨p, hp', rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hp'
        exact ⟨encode b, Part.mem_map encode hb, by simp [encode_prod_val]⟩
  refine (RecursiveIn.bind hp hg).of_eq fun a ↦ Part.ext fun z ↦ ?_
  constructor
  · intro hz
    obtain ⟨p, hp', hzp⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hp'
    exact Part.mem_bind hb hzp
  · intro hz
    obtain ⟨b, hb, hzb⟩ := Part.mem_bind_iff.mp hz
    exact Part.mem_bind (Part.mem_map (fun b ↦ (a, b)) hb) hzb

private def mcE (s : MainCancelState) : ℕ := s.1.1
private def mcG (s : MainCancelState) : ℕ := s.1.2.1
private def mcH (s : MainCancelState) : ℕ := s.1.2.2
private def mcAsList (s : MainCancelState) : List ℕ := s.2.1.1
private def mcBsList (s : MainCancelState) : List ℕ := s.2.1.2
private def mcAcc (s : MainCancelState) : ℕ := s.2.2
private def mcAsCons (s : MainCancelState) : List ℕ := s.2.1.1.headD 0 :: s.2.1.1.tail
private def mcBsCons (s : MainCancelState) : List ℕ := s.2.1.2.headD 0 :: s.2.1.2.tail

private theorem comp_mcE : Computable mcE :=
  Computable.fst.comp Computable.fst
private theorem comp_mcG : Computable mcG :=
  Computable.fst.comp (Computable.snd.comp Computable.fst)
private theorem comp_mcH : Computable mcH :=
  Computable.snd.comp (Computable.snd.comp Computable.fst)
private theorem comp_mcAsList : Computable mcAsList :=
  Computable.fst.comp (Computable.fst.comp Computable.snd)
private theorem comp_mcBsList : Computable mcBsList :=
  Computable.snd.comp (Computable.fst.comp Computable.snd)
private theorem comp_mcAcc : Computable mcAcc :=
  Computable.snd.comp Computable.snd
private theorem comp_mcAsCons : Computable mcAsCons :=
  (Primrec.list_cons.to_comp.comp
    ((Computable.option_getD (Primrec.list_head?.to_comp.comp comp_mcAsList)
      (Computable.const 0)).of_eq fun s ↦ by
        simp [mcAsList, List.headD_eq_head?_getD])
    (Primrec.list_tail.to_comp.comp comp_mcAsList)).of_eq fun _ ↦ rfl
private theorem comp_mcBsCons : Computable mcBsCons :=
  (Primrec.list_cons.to_comp.comp
    ((Computable.option_getD (Primrec.list_head?.to_comp.comp comp_mcBsList)
      (Computable.const 0)).of_eq fun s ↦ by
        simp [mcBsList, List.headD_eq_head?_getD])
    (Primrec.list_tail.to_comp.comp comp_mcBsList)).of_eq fun _ ↦ rfl

private noncomputable def mcA₁ (s : MainCancelState) : ℕ :=
  peelHeadSubgroupIndex (mcE s) (mcG s) (mcAsCons s)
private noncomputable def mcB₁ (s : MainCancelState) : ℕ :=
  peelHeadSubgroupIndex (mcE s) (mcH s) (mcBsCons s)
private noncomputable def mcG' (s : MainCancelState) : ℕ :=
  peelTailSubgroupIndex (mcE s) (mcG s) (mcAsCons s)
private noncomputable def mcH' (s : MainCancelState) : ℕ :=
  peelTailSubgroupIndex (mcE s) (mcH s) (mcBsCons s)

private theorem comp_mcA₁ : Computable mcA₁ :=
  (computable_peelHeadSubgroupIndex.comp (comp_mcE.pair (comp_mcG.pair comp_mcAsCons))).of_eq
    fun _ ↦ rfl
private theorem comp_mcB₁ : Computable mcB₁ :=
  (computable_peelHeadSubgroupIndex.comp (comp_mcE.pair (comp_mcH.pair comp_mcBsCons))).of_eq
    fun _ ↦ rfl
private theorem comp_mcG' : Computable mcG' :=
  (computable_peelTailSubgroupIndex.comp (comp_mcE.pair (comp_mcG.pair comp_mcAsCons))).of_eq
    fun _ ↦ rfl
private theorem comp_mcH' : Computable mcH' :=
  (computable_peelTailSubgroupIndex.comp (comp_mcE.pair (comp_mcH.pair comp_mcBsCons))).of_eq
    fun _ ↦ rfl

private noncomputable def mainCancelSome (s : MainCancelState) : Part MainCancelState :=
  (cyclicCancelFun (mcE s, mcA₁ s, mcB₁ s, mcG' s, mcH' s)).bind fun f₁ ↦
    (evalPartMap evalCode f₁ s.2.1.1.tail).map fun as'' ↦
      ((restrictGroupIndex (mcE s) (mcH' s), mapSubgroupIndex (mcE s) (mcG' s) (mcH' s) f₁
        (mcG s), mcH s), (as'', s.2.1.2.tail), compIsoIndex (mcAcc s) f₁)

private theorem recursiveIn_zeroJump_mainCancelSome :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} mainCancelSome := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have harg : Computable (fun s : MainCancelState ↦
      (mcE s, mcA₁ s, mcB₁ s, mcG' s, mcH' s)) :=
    comp_mcE.pair (comp_mcA₁.pair (comp_mcB₁.pair (comp_mcG'.pair comp_mcH')))
  have hcyc : RecursiveIn O (fun s : MainCancelState ↦
      cyclicCancelFun (mcE s, mcA₁ s, mcB₁ s, mcG' s, mcH' s)) :=
    (RecursiveIn.bind harg.computableIn.recursiveIn recursiveIn_zeroJump_cyclicCancelFun).of_eq
      fun _ ↦ Part.bind_some _ _
  have heval : Partrec (fun p : MainCancelState × ℕ ↦
      evalPartMap evalCode p.2 p.1.2.1.1.tail) :=
    ((partrec₂_evalPartMap partrec₂_evalCode).comp Computable.snd
      (Primrec.list_tail.to_comp.comp (comp_mcAsList.comp Computable.fst))).of_eq fun _ ↦ rfl
  have hpack : Computable (fun q : (MainCancelState × ℕ) × List ℕ ↦
      ((restrictGroupIndex (mcE q.1.1) (mcH' q.1.1),
        mapSubgroupIndex (mcE q.1.1) (mcG' q.1.1) (mcH' q.1.1) q.1.2 (mcG q.1.1), mcH q.1.1),
        (q.2, q.1.1.2.1.2.tail), compIsoIndex (mcAcc q.1.1) q.1.2)) := by
    let Q := (MainCancelState × ℕ) × List ℕ
    have hqE : Computable (fun q : Q ↦ mcE q.1.1) :=
      comp_mcE.comp (Computable.fst.comp Computable.fst)
    have hqG : Computable (fun q : Q ↦ mcG q.1.1) :=
      comp_mcG.comp (Computable.fst.comp Computable.fst)
    have hqH : Computable (fun q : Q ↦ mcH q.1.1) :=
      comp_mcH.comp (Computable.fst.comp Computable.fst)
    have hqG' : Computable (fun q : Q ↦ mcG' q.1.1) :=
      comp_mcG'.comp (Computable.fst.comp Computable.fst)
    have hqH' : Computable (fun q : Q ↦ mcH' q.1.1) :=
      comp_mcH'.comp (Computable.fst.comp Computable.fst)
    have hqF : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
    have hqAcc : Computable (fun q : Q ↦ mcAcc q.1.1) :=
      comp_mcAcc.comp (Computable.fst.comp Computable.fst)
    have hqBs : Computable (fun q : Q ↦ q.1.1.2.1.2.tail) :=
      Primrec.list_tail.to_comp.comp (comp_mcBsList.comp (Computable.fst.comp Computable.fst))
    have heNext : Computable (fun q : Q ↦ restrictGroupIndex (mcE q.1.1) (mcH' q.1.1)) :=
      (primrec₂_restrictGroupIndex.to_comp.comp hqE hqH').of_eq fun _ ↦ rfl
    have hgNext : Computable (fun q : Q ↦
        mapSubgroupIndex (mcE q.1.1) (mcG' q.1.1) (mcH' q.1.1) q.1.2 (mcG q.1.1)) :=
      (computable_mapSubgroupIndex.comp
        (hqE.pair (hqG'.pair (hqH'.pair (hqF.pair hqG))))).of_eq fun _ ↦ rfl
    have hcomp : Computable (fun q : Q ↦ compIsoIndex (mcAcc q.1.1) q.1.2) :=
      (computable₂_compIsoIndex.comp hqAcc hqF).of_eq fun _ ↦ rfl
    exact (heNext.pair (hgNext.pair hqH)).pair
      ((Computable.snd.pair hqBs).pair hcomp)
  have hinner : RecursiveIn O (fun p : MainCancelState × ℕ ↦
      (evalPartMap evalCode p.2 p.1.2.1.1.tail).map fun as'' ↦
        ((restrictGroupIndex (mcE p.1) (mcH' p.1),
          mapSubgroupIndex (mcE p.1) (mcG' p.1) (mcH' p.1) p.2 (mcG p.1), mcH p.1),
          (as'', p.1.2.1.2.tail), compIsoIndex (mcAcc p.1) p.2)) :=
    (recursiveIn_bind_ctx heval.recursiveIn hpack.computableIn.recursiveIn).of_eq
      fun _ ↦ Part.bind_some_eq_map _ _
  exact recursiveIn_bind_ctx hcyc hinner

/-- `mainCancelStep` is partial recursive in $\mathbf{0}'$. -/
theorem recursiveIn_zeroJump_mainCancelStep :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} mainCancelStep := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  let condBool : MainCancelState → Bool :=
    fun s ↦ s.2.1.1.head?.isSome && s.2.1.2.head?.isSome
  have hcond_comp : Computable condBool :=
    Primrec.and.to_comp.comp
      (Primrec.option_isSome.to_comp.comp (Primrec.list_head?.to_comp.comp comp_mcAsList))
      (Primrec.option_isSome.to_comp.comp (Primrec.list_head?.to_comp.comp comp_mcBsList))
  have hpred : ComputablePredIn O (fun s : MainCancelState ↦ condBool s = true) :=
    computablePredIn_iff.mpr ⟨condBool, hcond_comp.computableIn, fun _ ↦ Iff.rfl⟩
  refine (recursiveIn_ite hpred recursiveIn_zeroJump_mainCancelSome RecursiveIn.some).of_eq
    fun s ↦ ?_
  rcases s with ⟨⟨e, g, h⟩, ⟨as, bs⟩, accIdx⟩
  cases as with
  | nil => simp [condBool, mainCancelStep]
  | cons a₀ as' =>
    cases bs with
    | nil => simp [condBool, mainCancelStep]
    | cons b₀ bs' =>
      simp only [condBool, List.head?_cons, Option.isSome_some, Bool.and_self, ↓reduceIte]
      rfl

attribute [local irreducible] mainCancelStep

/-- `mainCancelIter` is partial recursive in $\mathbf{0}'$. -/
theorem recursiveIn_zeroJump_mainCancelIter :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} mainCancelIter := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hf₀ : Nat.RecursiveIn O (fun a : ℕ ↦ Part.some a) :=
    Nat.Primrec.id.recursiveIn
  have hstep_nat : Nat.RecursiveIn O
      (fun q : ℕ ↦ (mainCancelStep (ofNat MainCancelState q.unpair.2.unpair.2)).map encode) := by
    have harg : Computable (fun q : ℕ ↦ ofNat MainCancelState q.unpair.2.unpair.2) :=
      ((Primrec.ofNat MainCancelState).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).to_comp
    have hstep : RecursiveIn O
        (fun q : ℕ ↦ mainCancelStep (ofNat MainCancelState q.unpair.2.unpair.2)) :=
      (RecursiveIn.bind harg.computableIn.recursiveIn recursiveIn_zeroJump_mainCancelStep).of_eq
        fun _ ↦ Part.bind_some _ _
    exact RecursiveIn.iff_nat.mp
      ((RecursiveIn.bind hstep Primrec.encode.computableIn.recursiveIn).of_eq
        fun _ ↦ Part.bind_some_eq_map _ _)
  have hprec := Nat.RecursiveIn.prec hf₀ hstep_nat
  refine hprec.of_eq fun p ↦ ?_
  rw [Denumerable.decode_eq_ofNat, Part.coe_some, Part.bind_some]
  have hof : ofNat (MainCancelState × ℕ) p =
      (ofNat MainCancelState p.unpair.1, p.unpair.2) := by
    apply encode_injective
    simp [encode_prod_val]
  rw [hof]
  set a := p.unpair.1
  set s := ofNat MainCancelState a
  suffices h : ∀ k : ℕ,
      Nat.rec (Part.some a)
        (fun y IH ↦ IH.bind fun i ↦
          (mainCancelStep
            (ofNat MainCancelState (Nat.pair a (Nat.pair y i)).unpair.2.unpair.2)).map encode)
        k = (mainCancelIter (s, k)).map encode by
    exact h p.unpair.2
  intro k
  induction k with
  | zero =>
    rw [mainCancelIter_zero, Part.map_some]
    exact congrArg Part.some (encode_ofNat a).symm
  | succ n ih =>
    dsimp only
    rw [ih, mainCancelIter_succ, Part.map_bind, Part.bind_map]
    refine congrArg (Part.bind _) (funext fun st ↦
      congrArg (Part.map encode) (congrArg mainCancelStep ?_))
    rw [Nat.unpair_pair, Nat.unpair_pair, ofNat_encode]

attribute [local irreducible] mainCancelIter

/-! ### Correctness of `mainCancelIter` (Theorem 2.6) -/

private theorem isCompSubgroupIndex_restrict {e h₁ k : ℕ} (he : IsCompAbelianGroupIndex e)
    (hh₁ : IsCompSubgroupIndex he h₁) (hk : IsCompSubgroupIndex he k)
    (hle : compSubgroup he hk ≤ compSubgroup he hh₁) :
    IsCompSubgroupIndex (isCompAbelianGroupIndex_restrictGroupIndex he hh₁) k := by
  let ρ := restrictGroupAddEquiv he hh₁
  refine ⟨hk.isCompSetIndex, fun x hx ↦ ?_, ⟨(compSubgroup he hk).comap
      ((compSubgroup he hh₁).subtype.comp ρ.toAddMonoidHom), fun x ↦ ?_⟩⟩
  · have hx_mem : (⟨x, hk.subset_dom hx⟩ : CompGroup he) ∈ compSubgroup he hh₁ :=
      hle ((mem_compSubgroup_iff _).mpr hx)
    simpa [restrictGroupIndex_def] using (mem_compSubgroup_iff _).mp hx_mem
  · simp only [AddSubgroup.mem_comap, AddMonoidHom.coe_comp, AddSubgroup.coe_subtype,
      Function.comp_apply, AddEquiv.coe_toAddMonoidHom, mem_compSubgroup_iff]
    dsimp only [ρ]
    rw [restrictGroupAddEquiv_val]

private theorem compSubgroup_restrict {e h₁ k : ℕ} (he : IsCompAbelianGroupIndex e)
    (hh₁ : IsCompSubgroupIndex he h₁) (hk : IsCompSubgroupIndex he k)
    (hle : compSubgroup he hk ≤ compSubgroup he hh₁) :
    compSubgroup (isCompAbelianGroupIndex_restrictGroupIndex he hh₁)
      (isCompSubgroupIndex_restrict he hh₁ hk hle) =
      (compSubgroup he hk).comap ((compSubgroup he hh₁).subtype.comp
        (restrictGroupAddEquiv he hh₁).toAddMonoidHom) := by
  ext x
  simp [mem_compSubgroup_iff, restrictGroupAddEquiv_val]

private theorem top_of_isInternalListTail_nil {E : Type*} [AddCommGroup E] {G : AddSubgroup E}
    (h : IsInternalListTail [] G ⊤) : G = ⊤ := by
  rw [isInternalListTail_def] at h
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, hy⟩ := h.1.surjective ⟨x, trivial⟩
  have hy_sum : ∑ j : Fin 1, (y j : (⊤ : AddSubgroup E)).1 = x := by
    have h1 : DirectSum.coeAddMonoidHom _ y = ∑ j : Fin 1, y j := by
      conv_lhs => rw [← DirectSum.sum_univ_of y, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ DirectSum.coeAddMonoidHom_of _ j (y j)
    have h2 := congrArg (⊤ : AddSubgroup E).subtype (hy.symm.trans h1)
    simpa using h2.symm
  rw [Fin.sum_univ_one] at hy_sum
  have hy0 := (y 0).2
  change (y 0 : (⊤ : AddSubgroup E)) ∈ Fin.snoc (α := fun _ ↦ AddSubgroup (⊤ : AddSubgroup E))
    (fun _ : Fin 0 ↦ _) (G.comap (⊤ : AddSubgroup E).subtype) 0 at hy0
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, AddSubgroup.mem_comap] at hy0
  rw [← hy_sum]; exact hy0

private theorem isAddCyclic_zmultiples {E : Type*} [AddCommGroup E] (c : E) :
    IsAddCyclic (AddSubgroup.zmultiples c) :=
  ⟨⟨⟨c, AddSubgroup.mem_zmultiples c⟩, fun ⟨_, hy⟩ ↦
    let ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    ⟨k, Subtype.ext hk⟩⟩⟩

private noncomputable def zmultiplesAddEquivOfInj {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (c : M) :
    AddSubgroup.zmultiples c ≃+ AddSubgroup.zmultiples (f c) :=
  ((AddSubgroup.zmultiples c).equivMapOfInjective f hf).trans
    (AddEquiv.addSubgroupCongr (AddMonoidHom.map_zmultiples f c))

private theorem isGroupIsoIndex_mainCancelIter_aux {e₀ g₀ h₀ : ℕ}
    (he₀ : IsCompAbelianGroupIndex e₀) (hg₀ : IsCompSubgroupIndex he₀ g₀)
    (hh₀ : IsCompSubgroupIndex he₀ h₀) :
    ∀ (n : ℕ) {e g h : ℕ} (he : IsCompAbelianGroupIndex e)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
      (as bs : List (CompGroup he)) (_has_len : as.length = n) (_hbs_len : bs.length = n),
      IsInternalListTail as (compSubgroup he hg) ⊤ →
      IsInternalListTail bs (compSubgroup he hh) ⊤ →
      (∀ (i : ℕ) (hi : i < n),
        Nonempty (AddSubgroup.zmultiples (as[i]'(by omega)) ≃+
          AddSubgroup.zmultiples (bs[i]'(by omega)))) →
      ∀ (accIdx : ℕ) (φAcc : compSubgroup he₀ hg₀ ≃+ compSubgroup he hg),
      (∀ x : compSubgroup he₀ hg₀, evalCode accIdx x.1.val = Part.some (φAcc x).1.val) →
      ∀ (hToOrig : compSubgroup he hh ≃+ compSubgroup he₀ hh₀),
      (∀ y : compSubgroup he hh, (hToOrig y).1.val = y.1.val) →
      ∃ st ∈ mainCancelIter
        (((e, g, h), (as.map CompGroup.val, bs.map CompGroup.val), accIdx), n),
        IsGroupIsoIndex he₀ hg₀ hh₀ st.2.2
  | 0, e, g, h, he, hg, hh, as, bs, has_len, hbs_len, hIntA, hIntB, _,
      accIdx, φAcc, hφAcc, hToOrig, hhToOrig => by
    have has_nil : as = [] := List.eq_nil_of_length_eq_zero has_len
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs_len
    subst has_nil; subst hbs_nil
    have heq : compSubgroup he hg = compSubgroup he hh :=
      (top_of_isInternalListTail_nil hIntA).trans (top_of_isInternalListTail_nil hIntB).symm
    let φEq : compSubgroup he hg ≃+ compSubgroup he hh :=
      { toFun := fun x ↦ ⟨x.1, heq ▸ x.2⟩
        invFun := fun y ↦ ⟨y.1, heq.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    refine ⟨((e, g, h), ([], []), accIdx), ?_, ?_⟩
    · rw [List.map_nil, mainCancelIter_zero]
      exact Part.mem_some _
    · rw [isGroupIsoIndex_def]
      refine ⟨(φAcc.trans φEq).trans hToOrig, fun x ↦ ?_⟩
      rw [hφAcc x]
      exact congrArg Part.some (hhToOrig (φEq (φAcc x))).symm
  | n + 1, e, g, h, he, hg, hh, as, bs, has_len, hbs_len, hIntA, hIntB, hIso,
      accIdx, φAcc, hφAcc, hToOrig, hhToOrig => by
    cases as with
    | nil => simp at has_len
    | cons a₀ as' =>
      cases bs with
      | nil => simp at hbs_len
      | cons b₀ bs' =>
        have has'_len : as'.length = n := Nat.succ.inj has_len
        have hbs'_len : bs'.length = n := Nat.succ.inj hbs_len
        have hsplitA := hIntA.cons_split
        have hsplitB := hIntB.cons_split
        let a₁ := peelHeadSubgroupIndex e g ((a₀ :: as').map CompGroup.val)
        let b₁ := peelHeadSubgroupIndex e h ((b₀ :: bs').map CompGroup.val)
        let g' := peelTailSubgroupIndex e g ((a₀ :: as').map CompGroup.val)
        let h' := peelTailSubgroupIndex e h ((b₀ :: bs').map CompGroup.val)
        have ha₁ : IsCompSubgroupIndex he a₁ := isCompSubgroupIndex_peelHead he hg hIntA
        have hb₁ : IsCompSubgroupIndex he b₁ := isCompSubgroupIndex_peelHead he hh hIntB
        have hg' : IsCompSubgroupIndex he g' := isCompSubgroupIndex_peelTail he hg hIntA
        have hh' : IsCompSubgroupIndex he h' := isCompSubgroupIndex_peelTail he hh hIntB
        have hA₁_eq : compSubgroup he ha₁ = AddSubgroup.zmultiples a₀ :=
          compSubgroup_peelHead he hg hIntA
        have hB₁_eq : compSubgroup he hb₁ = AddSubgroup.zmultiples b₀ :=
          compSubgroup_peelHead he hh hIntB
        have hG'_eq : compSubgroup he hg' = directSumTail as' (compSubgroup he hg) :=
          compSubgroup_peelTail he hg hIntA
        have hH'_eq : compSubgroup he hh' = directSumTail bs' (compSubgroup he hh) :=
          compSubgroup_peelTail he hh hIntB
        have hAG' : IsCompl (compSubgroup he ha₁) (compSubgroup he hg') := by
          rw [hA₁_eq, hG'_eq]; exact hsplitA.1
        have hBH' : IsCompl (compSubgroup he hb₁) (compSubgroup he hh') := by
          rw [hB₁_eq, hH'_eq]; exact hsplitB.1
        have hAB : Nonempty (compSubgroup he ha₁ ≃+ compSubgroup he hb₁) := by
          obtain ⟨e₀⟩ := hIso 0 (Nat.zero_lt_succ n)
          simp only [List.getElem_cons_zero] at e₀
          exact ⟨(AddEquiv.addSubgroupCongr hA₁_eq).trans
            (e₀.trans (AddEquiv.addSubgroupCongr hB₁_eq.symm))⟩
        have hA₁_cyc : IsAddCyclic (compSubgroup he ha₁) := by
          have hcyc := isAddCyclic_zmultiples a₀
          rw [← hA₁_eq] at hcyc
          exact hcyc
        obtain ⟨f₁, hf₁_mem, hf₁_iso⟩ :=
          cyclic_walker_cancellation he ha₁ hb₁ hg' hh' hAG' hBH' hAB hA₁_cyc
        obtain ⟨φ₁, hφ₁⟩ := (isGroupIsoIndex_def he hg' hh' f₁).mp hf₁_iso
        let eNext := restrictGroupIndex e h'
        let heNext : IsCompAbelianGroupIndex eNext :=
          isCompAbelianGroupIndex_restrictGroupIndex he hh'
        let ρ := restrictGroupAddEquiv he hh'
        let gPush := mapSubgroupIndex e g' h' f₁ g
        have hgPush : IsCompSubgroupIndex he gPush :=
          isCompSubgroupIndex_mapSubgroupIndex he hg' hh' hg hf₁_iso
        have hgPush_eq := compSubgroup_mapSubgroupIndex he hg' hh' hg φ₁ hφ₁
        have hgPush_le : compSubgroup he hgPush ≤ compSubgroup he hh' := by
          rw [hgPush_eq]; rintro _ ⟨z, _, rfl⟩; exact (φ₁ z).2
        have hh_le : compSubgroup he hh ≤ compSubgroup he hh' := by
          rw [hH'_eq]; rw [isInternalListTail_def] at hsplitB; exact hsplitB.2.2.2
        have hgNext : IsCompSubgroupIndex heNext gPush :=
          isCompSubgroupIndex_restrict he hh' hgPush hgPush_le
        have hhNext : IsCompSubgroupIndex heNext h :=
          isCompSubgroupIndex_restrict he hh' hh hh_le
        have has'_mem : ∀ i (hi : i < as'.length), as'[i] ∈ compSubgroup he hg' := fun i hi ↦ by
          rw [hG'_eq]; rw [isInternalListTail_def] at hsplitA
          exact hsplitA.2.2.1 _ (List.getElem_mem hi)
        have hbs'_mem : ∀ i (hi : i < bs'.length), bs'[i] ∈ compSubgroup he hh' := fun i hi ↦ by
          rw [hH'_eq]; rw [isInternalListTail_def] at hsplitB
          exact hsplitB.2.2.1 _ (List.getElem_mem hi)
        let asNext : List (CompGroup heNext) := List.ofFn fun i : Fin as'.length ↦
          ρ.symm (φ₁ ⟨as'[i.1], has'_mem i.1 i.2⟩)
        let bsNext : List (CompGroup heNext) := List.ofFn fun i : Fin bs'.length ↦
          ρ.symm ⟨bs'[i.1], hbs'_mem i.1 i.2⟩
        have hasNext_len : asNext.length = n := by simp [asNext, has'_len]
        have hbsNext_len : bsNext.length = n := by simp [bsNext, hbs'_len]
        let ψ₁ : compSubgroup he hg' ≃+ (⊤ : AddSubgroup (CompGroup heNext)) :=
          φ₁.trans (ρ.symm.trans AddSubgroup.topEquiv.symm)
        have hIntANext : IsInternalListTail asNext (compSubgroup heNext hgNext) ⊤ := by
          have hbase : IsInternalListTail as' (compSubgroup he hg) (compSubgroup he hg') := by
            simpa [hG'_eq] using hsplitA.2
          have hmapA := hbase.map_equiv ψ₁ (cs' := asNext) (by simp [asNext]) (fun i hi ↦ by
            simp only [asNext, List.getElem_ofFn, ψ₁, AddEquiv.trans_apply]
            rfl)
          have hgNext_eq : compSubgroup heNext hgNext =
              ((compSubgroup he hg).comap (compSubgroup he hg').subtype).map
                ((⊤ : AddSubgroup (CompGroup heNext)).subtype.comp ψ₁.toAddMonoidHom) := by
            rw [compSubgroup_restrict he hh' hgPush hgPush_le, hgPush_eq]
            ext x
            simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map, AddMonoidHom.coe_comp,
              AddSubgroup.coe_subtype, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, ψ₁,
              AddEquiv.trans_apply]
            constructor
            · rintro ⟨z, hz, hzx⟩
              refine ⟨z, hz, ?_⟩
              apply ρ.injective
              change ρ (ρ.symm (φ₁ z)) = ρ x
              rw [ρ.apply_symm_apply]
              exact Subtype.ext hzx
            · rintro ⟨z, hz, hzx⟩
              refine ⟨z, hz, ?_⟩
              have hzx' : ρ.symm (φ₁ z) = x := hzx
              rw [← hzx', ρ.apply_symm_apply]
          rwa [← hgNext_eq] at hmapA
        have hIntBNext : IsInternalListTail bsNext (compSubgroup heNext hhNext) ⊤ := by
          have hbase : IsInternalListTail bs' (compSubgroup he hh) (compSubgroup he hh') := by
            simpa [hH'_eq] using hsplitB.2
          let ψ₂ : compSubgroup he hh' ≃+ (⊤ : AddSubgroup (CompGroup heNext)) :=
            ρ.symm.trans AddSubgroup.topEquiv.symm
          have hmapB := hbase.map_equiv ψ₂ (cs' := bsNext) (by simp [bsNext]) (fun i hi ↦ by
            simp only [bsNext, List.getElem_ofFn, ψ₂, AddEquiv.trans_apply]
            rfl)
          have hhNext_eq : compSubgroup heNext hhNext =
              ((compSubgroup he hh).comap (compSubgroup he hh').subtype).map
                ((⊤ : AddSubgroup (CompGroup heNext)).subtype.comp ψ₂.toAddMonoidHom) := by
            rw [compSubgroup_restrict he hh' hh hh_le]
            ext x
            simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map, AddMonoidHom.coe_comp,
              AddSubgroup.coe_subtype, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, ψ₂,
              AddEquiv.trans_apply]
            constructor
            · intro hx
              refine ⟨ρ x, hx, ?_⟩
              change ρ.symm (ρ x) = x
              rw [ρ.symm_apply_apply]
            · rintro ⟨z, hz, hzx⟩
              have hzx' : ρ.symm z = x := hzx
              rw [← hzx', ρ.apply_symm_apply]; exact hz
          rwa [← hhNext_eq] at hmapB
        have hIsoNext : ∀ (i : ℕ) (hi : i < n),
            Nonempty (AddSubgroup.zmultiples (asNext[i]'(hasNext_len ▸ hi)) ≃+
              AddSubgroup.zmultiples (bsNext[i]'(hbsNext_len ▸ hi))) := by
          intro i hi
          obtain ⟨ei⟩ := hIso (i + 1) (Nat.succ_lt_succ hi)
          simp only [List.getElem_cons_succ] at ei
          have hi_a : i < as'.length := has'_len ▸ hi
          have hi_b : i < bs'.length := hbs'_len ▸ hi
          let aG' : compSubgroup he hg' := ⟨as'[i], has'_mem i hi_a⟩
          let bH' : compSubgroup he hh' := ⟨bs'[i], hbs'_mem i hi_b⟩
          have eA₁ : AddSubgroup.zmultiples aG' ≃+ AddSubgroup.zmultiples as'[i] :=
            zmultiplesAddEquivOfInj (compSubgroup he hg').subtype Subtype.coe_injective aG'
          have eA₂ : AddSubgroup.zmultiples aG' ≃+
              AddSubgroup.zmultiples (asNext[i]'(hasNext_len ▸ hi)) := by
            have hval : (asNext[i]'(hasNext_len ▸ hi)) = (φ₁.trans ρ.symm) aG' := by
              simp [asNext, aG']
            rw [hval]
            exact zmultiplesAddEquivOfInj (φ₁.trans ρ.symm).toAddMonoidHom
              (φ₁.trans ρ.symm).injective aG'
          have eB₁ : AddSubgroup.zmultiples bH' ≃+ AddSubgroup.zmultiples bs'[i] :=
            zmultiplesAddEquivOfInj (compSubgroup he hh').subtype Subtype.coe_injective bH'
          have eB₂ : AddSubgroup.zmultiples bH' ≃+
              AddSubgroup.zmultiples (bsNext[i]'(hbsNext_len ▸ hi)) := by
            have hval : (bsNext[i]'(hbsNext_len ▸ hi)) = ρ.symm bH' := by
              simp [bsNext, bH']
            rw [hval]
            exact zmultiplesAddEquivOfInj ρ.symm.toAddMonoidHom ρ.symm.injective bH'
          exact ⟨eA₂.symm.trans (eA₁.trans (ei.trans (eB₁.symm.trans eB₂)))⟩
        have hG_le : compSubgroup he hg ≤ compSubgroup he hg' := by
          rw [hG'_eq]; rw [isInternalListTail_def] at hsplitA; exact hsplitA.2.2.2
        let ψ : compSubgroup he hg ≃+ compSubgroup heNext hgNext :=
          { toFun := fun x ↦ ⟨ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩), by
              rw [compSubgroup_restrict he hh' hgPush hgPush_le, hgPush_eq]
              refine ⟨⟨x.1, hG_le x.2⟩, x.2, ?_⟩
              change (φ₁ ⟨x.1, hG_le x.2⟩).1 = (ρ (ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩))).1
              rw [ρ.apply_symm_apply]⟩
            invFun := fun y ↦ ⟨(φ₁.symm (ρ y.1)).1, by
              rcases y with ⟨y₀, hy⟩
              rw [compSubgroup_restrict he hh' hgPush hgPush_le, hgPush_eq] at hy
              rcases hy with ⟨z, hz, hzy⟩
              have hz' : z = φ₁.symm (ρ y₀) := φ₁.eq_symm_apply.mpr (Subtype.ext hzy)
              exact hz' ▸ hz⟩
            left_inv := fun x ↦ Subtype.ext (by
              change (φ₁.symm (ρ (ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩)))).1 = x.1
              rw [ρ.apply_symm_apply, φ₁.symm_apply_apply])
            right_inv := fun y ↦ Subtype.ext (by
              apply ρ.injective
              change ρ (ρ.symm (φ₁ ⟨(φ₁.symm (ρ y.1)).1, _⟩)) = ρ y.1
              rw [ρ.apply_symm_apply, Subtype.coe_eta, φ₁.apply_symm_apply])
            map_add' := fun x₁ x₂ ↦ Subtype.ext (by
              change ρ.symm (φ₁ (⟨x₁.1, hG_le x₁.2⟩ + ⟨x₂.1, hG_le x₂.2⟩)) =
                ρ.symm (φ₁ ⟨x₁.1, hG_le x₁.2⟩) + ρ.symm (φ₁ ⟨x₂.1, hG_le x₂.2⟩)
              rw [map_add, map_add]) }
        let χ : compSubgroup heNext hhNext ≃+ compSubgroup he hh :=
          { toFun := fun w ↦ ⟨(ρ w.1).1, by
              rcases w with ⟨w₀, hw⟩
              rw [compSubgroup_restrict he hh' hh hh_le] at hw
              exact hw⟩
            invFun := fun y ↦ ⟨ρ.symm ⟨y.1, hh_le y.2⟩, by
              rw [compSubgroup_restrict he hh' hh hh_le]
              change (ρ (ρ.symm ⟨y.1, hh_le y.2⟩)).1 ∈ compSubgroup he hh
              rw [ρ.apply_symm_apply]; exact y.2⟩
            left_inv := fun w ↦ Subtype.ext (by
              change ρ.symm (ρ w.1) = w.1; rw [ρ.symm_apply_apply])
            right_inv := fun y ↦ Subtype.ext (by
              change (ρ (ρ.symm ⟨y.1, hh_le y.2⟩)).1 = y.1; rw [ρ.apply_symm_apply])
            map_add' := fun w₁ w₂ ↦ Subtype.ext (by
              change (ρ (w₁.1 + w₂.1)).1 = (ρ w₁.1).1 + (ρ w₂.1).1
              rw [map_add]; rfl) }
        let φAccNext := φAcc.trans ψ
        have hφAccNext : ∀ x : compSubgroup he₀ hg₀,
            evalCode (compIsoIndex accIdx f₁) x.1.val = Part.some (φAccNext x).1.val := by
          intro x
          rw [evalCode_compIsoIndex, hφAcc x]
          have hbind : (Part.some (φAcc x).1.val).bind (evalCode f₁) =
              evalCode f₁ (φAcc x).1.val := Part.bind_some _ _
          rw [hbind]
          have h1 := hφ₁ ⟨(φAcc x).1, hG_le (φAcc x).2⟩
          have hρ := restrictGroupAddEquiv_val he hh'
            (ρ.symm (φ₁ ⟨(φAcc x).1, hG_le (φAcc x).2⟩))
          change evalCode f₁ (φAcc x).1.val =
            Part.some (ρ.symm (φ₁ ⟨(φAcc x).1, hG_le (φAcc x).2⟩)).val
          rw [← hρ, ρ.apply_symm_apply]
          exact h1
        let hToOrigNext := χ.trans hToOrig
        have hhToOrigNext : ∀ y : compSubgroup heNext hhNext,
            (hToOrigNext y).1.val = y.1.val := fun y ↦ by
          dsimp only [hToOrigNext, AddEquiv.trans_apply]
          rw [hhToOrig (χ y)]
          exact restrictGroupAddEquiv_val he hh' y.1
        obtain ⟨st, hst_mem, hst_iso⟩ :=
          isGroupIsoIndex_mainCancelIter_aux he₀ hg₀ hh₀ n heNext hgNext hhNext
            asNext bsNext hasNext_len hbsNext_len hIntANext hIntBNext hIsoNext
            (compIsoIndex accIdx f₁) φAccNext hφAccNext hToOrigNext hhToOrigNext
        have hmap_as' : evalPartMap evalCode f₁ (as'.map CompGroup.val) =
            Part.some (asNext.map CompGroup.val) := by
          classical
          let gMap : ℕ → ℕ := fun x ↦
            if hx : x ∈ compSet g' then
              (φ₁ ⟨⟨x, hg'.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩).1.val
            else 0
          have hgMap : ∀ x ∈ as'.map CompGroup.val,
              evalCode f₁ x = Part.some (gMap x) := by
            intro x hx
            obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hx
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha_mem
            have hmem_g' : as'[i].val ∈ compSet g' :=
              (mem_compSubgroup_iff _).mp (has'_mem i hi)
            dsimp only [gMap]
            rw [dite_eq_left hmem_g']
            exact hφ₁ ⟨as'[i], has'_mem i hi⟩
          have hmap_eq : (as'.map CompGroup.val).map gMap = asNext.map CompGroup.val := by
            refine List.ext_getElem (by simp [asNext]) fun i hi₁ hi₂ ↦ ?_
            have hi' : i < as'.length := by simpa using hi₁
            have hmem_g' : as'[i].val ∈ compSet g' :=
              (mem_compSubgroup_iff _).mp (has'_mem i hi')
            simp only [List.getElem_map, asNext, List.getElem_ofFn]
            dsimp only [gMap]
            rw [dite_eq_left hmem_g']
            have hval :=
              restrictGroupAddEquiv_val he hh' (ρ.symm (φ₁ ⟨as'[i], has'_mem i hi'⟩))
            rw [← hval, ρ.apply_symm_apply]
          rw [← hmap_eq]
          exact evalPartMap_eq hgMap
        have hbsNext_map : bsNext.map CompGroup.val = bs'.map CompGroup.val := by
          simp only [bsNext, List.map_ofFn, Function.comp_def]
          conv_rhs => rw [← List.ofFn_getElem (xs := bs'), List.map_ofFn]
          congr 1
        have hstep_mem : ((eNext, gPush, h), (asNext.map CompGroup.val, bsNext.map CompGroup.val),
              compIsoIndex accIdx f₁) ∈
            mainCancelStep ((e, g, h),
              ((a₀ :: as').map CompGroup.val, (b₀ :: bs').map CompGroup.val), accIdx) := by
          rw [mainCancelStep_def]
          simp only [List.map_cons]
          refine Part.mem_bind (by simpa [a₁, b₁, g', h', List.map_cons] using hf₁_mem) ?_
          rw [hmap_as', Part.map_some, Part.mem_some_iff, hbsNext_map]
          rfl
        refine ⟨st, ?_, hst_iso⟩
        rw [List.map_cons, List.map_cons, mainCancelIter_succ_left]
        exact Part.mem_bind (by simpa only [List.map_cons] using hstep_mem) hst_mem

/-- Correctness of the inductive cyclic-peeling loop `mainCancelIter` (`Draft2.tex`, Theorem 2.6,
lines 415–426): given original group/subgroup indices `(e₀, g₀, h₀)` and current internal
direct-sum decompositions `E = ⟨as[0]⟩ ⊕ ⋯ ⊕ ⟨as[n-1]⟩ ⊕ G` and
`E = ⟨bs[0]⟩ ⊕ ⋯ ⊕ ⟨bs[n-1]⟩ ⊕ H` with `⟨as[i]⟩ ≃+ ⟨bs[i]⟩`, together with an accumulated
isomorphism index `accIdx` computing `φAcc : G₀ ≃+ G` and a value-preserving identification
`hToOrig : H ≃+ H₀`, `mainCancelIter` converges to a terminal state whose index `st.2.2`
computes an isomorphism `G₀ ≃+ H₀`. -/
theorem isGroupIsoIndex_mainCancelIter {e₀ g₀ h₀ : ℕ}
    (he₀ : IsCompAbelianGroupIndex e₀) (hg₀ : IsCompSubgroupIndex he₀ g₀)
    (hh₀ : IsCompSubgroupIndex he₀ h₀) (n : ℕ) {e g h : ℕ}
    (he : IsCompAbelianGroupIndex e) (hg : IsCompSubgroupIndex he g)
    (hh : IsCompSubgroupIndex he h) (as bs : List (CompGroup he))
    (has_len : as.length = n) (hbs_len : bs.length = n)
    (hIntA : IsInternalListTail as (compSubgroup he hg) ⊤)
    (hIntB : IsInternalListTail bs (compSubgroup he hh) ⊤)
    (hIso : ∀ (i : ℕ) (hi : i < n),
      Nonempty (AddSubgroup.zmultiples (as[i]'(has_len ▸ hi)) ≃+
        AddSubgroup.zmultiples (bs[i]'(hbs_len ▸ hi))))
    (accIdx : ℕ) (φAcc : compSubgroup he₀ hg₀ ≃+ compSubgroup he hg)
    (hφAcc : ∀ x : compSubgroup he₀ hg₀, evalCode accIdx x.1.val = Part.some (φAcc x).1.val)
    (hToOrig : compSubgroup he hh ≃+ compSubgroup he₀ hh₀)
    (hhToOrig : ∀ y : compSubgroup he hh, (hToOrig y).1.val = y.1.val) :
    ∃ st ∈ mainCancelIter
      (((e, g, h), (as.map CompGroup.val, bs.map CompGroup.val), accIdx), n),
      IsGroupIsoIndex he₀ hg₀ hh₀ st.2.2 :=
  isGroupIsoIndex_mainCancelIter_aux he₀ hg₀ hh₀ n he hg hh as bs has_len hbs_len hIntA hIntB
    hIso accIdx φAcc hφAcc hToOrig hhToOrig

end Papers.arxiv_2309_01844
