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

public import Papers.arxiv_2309_01844.FiniteCyclicCancellation
public import Papers.arxiv_2309_01844.NumberedGroups
import all Papers.arxiv_2309_01844.NumberedGroups
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Computable Prime-Power and List Cyclic Cancellation

Effective Cohn common-complement cancellation for prime-power cyclic summands and iterative
prime-power list cancellation along direct-sum decompositions in numbered computable abelian
groups $\mathcal{G}_e$, formalizing the prime-power cancellation engine of Layth Al-Hellawi,
Rachael Alvir, Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's Cancellation
Theorem"* (`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.cancelPrimePowIndex`,
  `Papers.arxiv_2309_01844.computable_cancelPrimePowIndex`,
  `Papers.arxiv_2309_01844.isGroupIsoIndex_cancelPrimePowIndex`: uniform computable cancellation
  for isomorphic prime-power cyclic summands $A \simeq_+ \mathbb{Z}_{p^k} \simeq_+ B$.
- `Papers.arxiv_2309_01844.cancelPrimePowListIndex`,
  `Papers.arxiv_2309_01844.computable_cancelPrimePowListIndex`,
  `Papers.arxiv_2309_01844.isGroupIsoIndex_cancelPrimePowListIndex`: iterative computable
  cancellation along finite lists of prime-power cyclic summands.
- `Papers.arxiv_2309_01844.evalPartMap`,
  `Papers.arxiv_2309_01844.partrec₂_evalPartMap`,
  `Papers.arxiv_2309_01844.evalPartMap_eq`: partial-recursive list mapping helper.

## Source correspondence

- Effective finite common-complement and iterative cyclic-decomposition cancellation:
  `Draft2.tex`, lines 108–127 and 415–426 (`arXiv:2309.01844`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 2.2).
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

open scoped DirectSum

/-! ### Prime-power common-complement cancellation -/

private theorem partrec_cond {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f g : α →. σ} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a ↦ if c a then f a else g a) :=
  (Partrec.cond hc hf hg).of_eq fun a ↦ by cases c a <;> rfl

private noncomputable def checkPowMem (g h z₀ y : ℕ) : Part Bool :=
  if y == z₀ then Part.some false
  else (evalCompSetBool g y).bind fun bg ↦ (evalCompSetBool h y).map fun bh ↦ !bg && !bh

private theorem partrec_checkPowMem :
    Partrec (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ checkPowMem q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let Q := (ℕ × ℕ × ℕ) × ℕ
  have hbeq : Computable (fun q : Q ↦ q.2 == q.1.2.2) :=
    (Primrec.beq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have hg : Partrec (fun q : Q ↦ evalCompSetBool q.1.1 q.2) :=
    (Partrec₂.comp partrec₂_evalCompSetBool (Primrec.fst.comp Primrec.fst).to_comp
      Computable.snd).of_eq (g := fun q : Q ↦ evalCompSetBool q.1.1 q.2) fun _ ↦ rfl
  have hh : Partrec₂ (fun (q : Q) (bg : Bool) ↦
      (evalCompSetBool q.1.2.1 q.2).map fun bh ↦ !bg && !bh) := by
    have hh0 : Partrec (fun r : Q × Bool ↦ evalCompSetBool r.1.1.2.1 r.1.2) :=
      (Partrec₂.comp partrec₂_evalCompSetBool
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
        (Primrec.snd.comp Primrec.fst).to_comp).of_eq
        (g := fun r : Q × Bool ↦ evalCompSetBool r.1.1.2.1 r.1.2) fun _ ↦ rfl
    have hmap : Computable₂ (fun (r : Q × Bool) (bh : Bool) ↦ !r.2 && !bh) :=
      (Primrec.and.comp (Primrec.not.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.not.comp Primrec.snd)).to_comp.to₂
    exact (hh0.map hmap).to₂
  have hmem : Partrec (fun q : Q ↦
      (evalCompSetBool q.1.1 q.2).bind fun bg ↦ (evalCompSetBool q.1.2.1 q.2).map
        fun bh ↦ !bg && !bh) :=
    hg.bind hh
  exact (partrec_cond hbeq (Computable.partrec (Computable.const false)) hmem).of_eq
    (g := fun q : Q ↦ checkPowMem q.1.1 q.1.2.1 q.1.2.2 q.2) fun _ ↦ rfl

private noncomputable def checkPowStep (e g h u m : ℕ) : Part Bool :=
  (evalGroupNSMul e (m + 1) u).bind fun y ↦ checkPowMem g h (groupZeroCode e) y

private theorem partrec_checkPowStep :
    Partrec (fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦ checkPowStep q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let Q := (ℕ × ℕ × ℕ × ℕ) × ℕ
  have hns : Partrec (fun q : Q ↦ evalGroupNSMul q.1.1 (q.2 + 1) q.1.2.2.2) :=
    (partrec_evalGroupNSMul.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.succ.comp Primrec.snd).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to_comp).of_eq
      (g := fun q : Q ↦ evalGroupNSMul q.1.1 (q.2 + 1) q.1.2.2.2) fun _ ↦ rfl
  have harg : Computable (fun r : Q × ℕ ↦
      ((r.1.1.2.1, r.1.1.2.2.1, groupZeroCode r.1.1.1), r.2)) :=
    (((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.fst.comp Primrec.fst)))).pair
        (primrec_groupZeroCode.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).pair Primrec.snd).to_comp
  have hmem : Partrec₂ (fun (q : Q) (y : ℕ) ↦
      checkPowMem q.1.2.1 q.1.2.2.1 (groupZeroCode q.1.1) y) :=
    (partrec_checkPowMem.comp harg).to₂.of_eq
      (g := fun r : Q × ℕ ↦
        checkPowMem r.1.1.2.1 r.1.1.2.2.1 (groupZeroCode r.1.1.1) r.2) fun _ ↦ rfl
  exact (hns.bind hmem).of_eq
    (g := fun q : Q ↦ checkPowStep q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) fun _ ↦ rfl

private noncomputable def checkPrimePowAux (e g h u : ℕ) : ℕ → Part Bool
  | 0 => Part.some true
  | k + 1 =>
    (checkPrimePowAux e g h u k).bind fun ok ↦
      if ok then checkPowStep e g h u k else Part.some false

private noncomputable def checkPrimePowCand (e g h n u : ℕ) : Part Bool :=
  checkPrimePowAux e g h u (n - 1)

private theorem partrec_checkPrimePowCand :
    Partrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ) ↦
      checkPrimePowCand p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let P := (ℕ × ℕ × ℕ) × (ℕ × ℕ)
  have hstep : Partrec₂ (fun (p : P) (kb : ℕ × Bool) ↦
      if kb.2 then checkPowStep p.1.1 p.1.2.1 p.1.2.2 p.2.2 kb.1 else Part.some false) := by
    let R := P × (ℕ × Bool)
    have hchk : Partrec (fun r : R ↦
        checkPowStep r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.2 r.2.1) :=
      (partrec_checkPowStep.comp
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
            ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
          (Primrec.fst.comp Primrec.snd)).to_comp).of_eq
        (g := fun r : R ↦ checkPowStep r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.2 r.2.1) fun _ ↦ rfl
    exact (partrec_cond (Primrec.snd.comp Primrec.snd).to_comp hchk
      (Computable.partrec (Computable.const false))).to₂
  have hrec := Partrec.nat_rec
    (Primrec.pred.comp (Primrec.fst.comp Primrec.snd)).to_comp
    (Computable.partrec (Computable.const true)) hstep
  refine hrec.of_eq fun ⟨⟨e, g, h⟩, ⟨n, u⟩⟩ ↦ ?_
  suffices ∀ k : ℕ, Nat.rec (Part.some true)
      (fun y IH ↦ IH.bind fun ok ↦ if ok then checkPowStep e g h u y else Part.some false) k =
      checkPrimePowAux e g h u k from this (n - 1)
  intro k
  induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih]; rfl

private noncomputable def findCommonCompGen (e g h aGen bGen n : ℕ) : Part ℕ :=
  (checkPrimePowCand e g h n aGen).bind fun ok₁ ↦
    if ok₁ then Part.some aGen
    else (checkPrimePowCand e g h n bGen).bind fun ok₂ ↦
      if ok₂ then Part.some bGen
      else (evalGroupAdd e aGen bGen).bind fun u₃ ↦
        (checkPrimePowCand e g h n u₃).bind fun ok₃ ↦
          if ok₃ then Part.some u₃ else Part.none

private theorem partrec_findCommonCompGen :
    Partrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦
      findCommonCompGen p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  have hegh : Primrec (fun p : P ↦ p.1) := Primrec.fst
  have ha : Primrec (fun p : P ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : P ↦ p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec (fun p : P ↦ p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hcandA : Partrec (fun p : P ↦
      checkPrimePowCand p.1.1 p.1.2.1 p.1.2.2 p.2.2.2 p.2.1) :=
    (partrec_checkPrimePowCand.comp (hegh.pair (hn.pair ha)).to_comp).of_eq
      (g := fun p : P ↦ checkPrimePowCand p.1.1 p.1.2.1 p.1.2.2 p.2.2.2 p.2.1) fun _ ↦ rfl
  have hcandB : Partrec (fun r : P × Bool ↦
      checkPrimePowCand r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.2.2 r.1.2.2.1) :=
    (partrec_checkPrimePowCand.comp
      ((hegh.comp Primrec.fst).pair
        ((hn.comp Primrec.fst).pair (hb.comp Primrec.fst))).to_comp).of_eq
      (g := fun r : P × Bool ↦
        checkPrimePowCand r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.2.2 r.1.2.2.1) fun _ ↦ rfl
  have hadd : Partrec (fun r : (P × Bool) × Bool ↦
      evalGroupAdd r.1.1.1.1 r.1.1.2.1 r.1.1.2.2.1) :=
    (partrec_evalGroupAdd.comp
      (((Primrec.fst.comp (hegh.comp (Primrec.fst.comp Primrec.fst))).pair
        ((ha.comp (Primrec.fst.comp Primrec.fst)).pair
          (hb.comp (Primrec.fst.comp Primrec.fst))))).to_comp).of_eq
      (g := fun r : (P × Bool) × Bool ↦
        evalGroupAdd r.1.1.1.1 r.1.1.2.1 r.1.1.2.2.1) fun _ ↦ rfl
  have hcandU : Partrec₂ (fun (r : (P × Bool) × Bool) (u₃ : ℕ) ↦
      checkPrimePowCand r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.1.1.2.2.2 u₃) :=
    (partrec_checkPrimePowCand.comp
      ((hegh.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          Primrec.snd)).to_comp).to₂.of_eq
      (g := fun q : ((P × Bool) × Bool) × ℕ ↦
        checkPrimePowCand q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.2.2 q.2) fun _ ↦ rfl
  have hok3 : Partrec₂ (fun (q : ((P × Bool) × Bool) × ℕ) (ok₃ : Bool) ↦
      if ok₃ then Part.some q.2 else Part.none) :=
    (partrec_cond Computable.snd
      (Computable.partrec (Primrec.snd.comp Primrec.fst).to_comp) Partrec.none).to₂
  have hbranch3 : Partrec (fun r : (P × Bool) × Bool ↦
      (evalGroupAdd r.1.1.1.1 r.1.1.2.1 r.1.1.2.2.1).bind fun u₃ ↦
        (checkPrimePowCand r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.1.1.2.2.2 u₃).bind fun ok₃ ↦
          if ok₃ then Part.some u₃ else Part.none) :=
    hadd.bind (hcandU.bind hok3).to₂
  have hbGen : Partrec (fun r : (P × Bool) × Bool ↦ Part.some r.1.1.2.2.1) :=
    Computable.partrec (hb.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hbranch2 : Partrec (fun r : P × Bool ↦
      (checkPrimePowCand r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.2.2 r.1.2.2.1).bind fun ok₂ ↦
        if ok₂ then Part.some r.1.2.2.1
        else (evalGroupAdd r.1.1.1 r.1.2.1 r.1.2.2.1).bind fun u₃ ↦
          (checkPrimePowCand r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2.2.2 u₃).bind fun ok₃ ↦
            if ok₃ then Part.some u₃ else Part.none) :=
    hcandB.bind (partrec_cond Computable.snd hbGen hbranch3).to₂
  exact (hcandA.bind (partrec_cond Computable.snd
    (Computable.partrec (ha.comp Primrec.fst).to_comp) hbranch2).to₂).of_eq
    (g := fun p : P ↦
      findCommonCompGen p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) fun _ ↦ rfl

private noncomputable def projCommonStep (q : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : Part Bool :=
  (evalGroupNSMul q.1 m q.2.2.1).bind fun mu ↦
    (evalGroupSub q.1 q.2.2.2 mu).bind fun d ↦ evalCompSetBool q.2.1 d

private theorem partrec₂_projCommonStep : Partrec₂ projCommonStep := by
  let Q := (ℕ × ℕ × ℕ × ℕ) × ℕ
  have hns : Partrec (fun q : Q ↦ evalGroupNSMul q.1.1 q.2 q.1.2.2.1) :=
    (partrec_evalGroupNSMul.comp
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.snd.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to_comp).of_eq
      (g := fun q : Q ↦ evalGroupNSMul q.1.1 q.2 q.1.2.2.1) fun _ ↦ rfl
  have hsub : Partrec (fun r : Q × ℕ ↦ evalGroupSub r.1.1.1 r.1.1.2.2.2 r.2) :=
    (partrec_evalGroupSub.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.fst.comp Primrec.fst)))).pair Primrec.snd)).to_comp).of_eq
      (g := fun r : Q × ℕ ↦ evalGroupSub r.1.1.1 r.1.1.2.2.2 r.2) fun _ ↦ rfl
  have hmem : Partrec₂ (fun (r : Q × ℕ) (d : ℕ) ↦ evalCompSetBool r.1.1.2.1 d) :=
    (Partrec₂.comp partrec₂_evalCompSetBool
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
        (Primrec.fst.comp Primrec.fst)))).to_comp Computable.snd).to₂.of_eq
      (g := fun s : (Q × ℕ) × ℕ ↦ evalCompSetBool s.1.1.1.2.1 s.2) fun _ ↦ rfl
  exact (hns.bind (hsub.bind hmem).to₂).to₂.of_eq
    (g := fun q : Q ↦ projCommonStep q.1 q.2) fun _ ↦ rfl

private noncomputable def cancelPrimePowFun (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Part ℕ :=
  (findCommonCompGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2).bind fun u ↦
    (Nat.rfind (fun m ↦ projCommonStep (p.1, p.2.2.1, u, x) m)).bind fun m ↦
      (evalGroupNSMul p.1 m u).bind fun mu ↦ evalGroupSub p.1 x mu

private theorem partrec₂_cancelPrimePowFun : Partrec₂ cancelPrimePowFun := by
  let P := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
  have hreassoc : Primrec (fun p : P ↦
      ((p.1.1, p.1.2.1, p.1.2.2.1), (p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2))) :=
    ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.snd.comp Primrec.fst))))).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.snd.comp Primrec.fst)))))))
  have hgen : Partrec (fun p : P ↦
      findCommonCompGen p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2) :=
    (partrec_findCommonCompGen.comp hreassoc.to_comp).of_eq
      (g := fun p : P ↦
        findCommonCompGen p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2)
      fun _ ↦ rfl
  have hrfind : Partrec₂ (fun (p : P) (u : ℕ) ↦
      Nat.rfind (fun m ↦ projCommonStep (p.1.1, p.1.2.2.1, u, p.2) m)) :=
    (Partrec.rfind
      (Partrec₂.comp partrec₂_projCommonStep
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.fst.comp Primrec.fst)))).pair
            (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))).comp Primrec.fst).to_comp
        Computable.snd).to₂).to₂.of_eq
      (g := fun r : P × ℕ ↦
        Nat.rfind (fun m ↦ projCommonStep (r.1.1.1, r.1.1.2.2.1, r.2, r.1.2) m)) fun _ ↦ rfl
  have htail : Partrec₂ (fun (r : P × ℕ) (m : ℕ) ↦
      (evalGroupNSMul r.1.1.1 m r.2).bind fun mu ↦ evalGroupSub r.1.1.1 r.1.2 mu) := by
    let S := (P × ℕ) × ℕ
    have hns : Partrec (fun s : S ↦ evalGroupNSMul s.1.1.1.1 s.2 s.1.2) :=
      (partrec_evalGroupNSMul.comp
        ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to_comp).of_eq
        (g := fun s : S ↦ evalGroupNSMul s.1.1.1.1 s.2 s.1.2) fun _ ↦ rfl
    have hsub : Partrec₂ (fun (s : S) (mu : ℕ) ↦ evalGroupSub s.1.1.1.1 s.1.1.2 mu) :=
      (partrec_evalGroupSub.comp
        ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
          (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            Primrec.snd)).to_comp).to₂.of_eq
        (g := fun q : S × ℕ ↦ evalGroupSub q.1.1.1.1.1 q.1.1.1.2 q.2) fun _ ↦ rfl
    exact (hns.bind hsub).to₂
  exact (hgen.bind (hrfind.bind htail).to₂).to₂.of_eq
    (g := fun p : P ↦ cancelPrimePowFun p.1 p.2) fun _ ↦ rfl

private theorem cancelPrimePowIndexSpec :
    ∃ idx : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = cancelPrimePowFun a x :=
  exists_computable_index_of_partrec₂ partrec₂_cancelPrimePowFun

/-- Given group index `e`, subgroup indices `g, h`, generator codes `aGen, bGen`, and prime-power
order `n = p ^ k`, computes an isomorphism index `G → H`. -/
noncomputable def cancelPrimePowIndex (e g h aGen bGen n : ℕ) : ℕ :=
  cancelPrimePowIndexSpec.choose (e, g, h, aGen, bGen, n)

/-- `cancelPrimePowIndex` is computable in `(e, g, h, aGen, bGen, n)`. -/
theorem computable_cancelPrimePowIndex :
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↦
      cancelPrimePowIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  cancelPrimePowIndexSpec.choose_spec.1

private theorem evalCode_cancelPrimePowIndex_raw (e g h aGen bGen n x : ℕ) :
    evalCode (cancelPrimePowIndex e g h aGen bGen n) x =
      cancelPrimePowFun (e, g, h, aGen, bGen, n) x :=
  cancelPrimePowIndexSpec.choose_spec.2 (e, g, h, aGen, bGen, n) x

attribute [local irreducible] checkPowMem checkPowStep checkPrimePowAux checkPrimePowCand
  findCommonCompGen projCommonStep cancelPrimePowFun cancelPrimePowIndex

private theorem checkPowStep_val {e g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (u : CompGroup he) (m : ℕ) :
    ∃ b : Bool, checkPowStep e g h u.val m = Part.some b ∧
      (b = true ↔ (m + 1) • u ≠ 0 ∧ (m + 1) • u ∉ compSubgroup he hg ∧
        (m + 1) • u ∉ compSubgroup he hh) := by
  rw [checkPowStep, evalGroupNSMul_val, Part.bind_some, checkPowMem]
  by_cases hz : ((m + 1) • u).val = groupZeroCode e
  · refine ⟨false, by simp [hz], ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_and, not_not]
    intro hne
    exact absurd (CompGroup.ext (hz.trans (CompGroup.zero_val he).symm)) hne
  · obtain ⟨bg, hbg, hbg_iff⟩ := hg.isCompSetIndex.evalCompSetBool_eq (x := ((m + 1) • u).val)
    obtain ⟨bh, hbh, hbh_iff⟩ := hh.isCompSetIndex.evalCompSetBool_eq (x := ((m + 1) • u).val)
    have hbz : (((m + 1) • u).val == groupZeroCode e) = false := beq_false_of_ne hz
    refine ⟨!bg && !bh, ?_, ?_⟩
    · simp only [hbz, Bool.false_eq_true, ↓reduceIte, hbg, Part.bind_some, hbh, Part.map_some]
    · have hne0 : (m + 1) • u ≠ 0 := fun h0 ↦ hz (by rw [h0, CompGroup.zero_val])
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, mem_compSubgroup_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hne0, fun hmem ↦ h1 (hbg_iff.mpr hmem),
          fun hmem ↦ h2 (hbh_iff.mpr hmem)⟩,
        fun ⟨_, h1, h2⟩ ↦ ⟨fun h ↦ h1 (hbg_iff.mp h), fun h ↦ h2 (hbh_iff.mp h)⟩⟩

private theorem checkPrimePowCand_val {e g h n : ℕ} (hn : 1 ≤ n)
    (he : IsCompAbelianGroupIndex e) (hg : IsCompSubgroupIndex he g)
    (hh : IsCompSubgroupIndex he h) (u : CompGroup he) :
    ∃ b : Bool, checkPrimePowCand e g h n u.val = Part.some b ∧
      (b = true ↔ ∀ m : ℕ, 1 ≤ m → m < n →
        m • u ≠ 0 ∧ m • u ∉ compSubgroup he hg ∧ m • u ∉ compSubgroup he hh) := by
  rw [checkPrimePowCand]
  suffices ∀ k : ℕ, ∃ b : Bool, checkPrimePowAux e g h u.val k = Part.some b ∧
      (b = true ↔ ∀ m : ℕ, m < k →
        (m + 1) • u ≠ 0 ∧ (m + 1) • u ∉ compSubgroup he hg ∧
          (m + 1) • u ∉ compSubgroup he hh) by
    obtain ⟨b, hb, hb_iff⟩ := this (n - 1)
    refine ⟨b, hb, hb_iff.trans ⟨fun h m hm1 hmn ↦ ?_,
        fun h m hm ↦ h (m + 1) (by omega) (by omega)⟩⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    exact h m' (by omega)
  intro k
  induction k with
  | zero =>
    refine ⟨true, by rw [checkPrimePowAux],
      ⟨fun _ m hm ↦ absurd hm (Nat.not_lt_zero m), fun _ ↦ rfl⟩⟩
  | succ k ih =>
    obtain ⟨b, hb, hb_iff⟩ := ih
    rw [checkPrimePowAux, hb, Part.bind_some]
    cases b with
    | false =>
      refine ⟨false, rfl, ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ ?_⟩⟩
      exact absurd (hb_iff.mpr fun m hm ↦ h m (Nat.lt_succ_of_lt hm)) Bool.false_ne_true
    | true =>
      obtain ⟨bs, hbs, hbs_iff⟩ := checkPowStep_val he hg hh u k
      refine ⟨bs, by simp [hbs], ?_⟩
      rw [hbs_iff]
      constructor
      · intro hs m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
        · exact (hb_iff.mp rfl) m hm'
        · exact hs
      · intro h
        exact h k (Nat.lt_succ_self k)

private theorem checkPrimePowCand_of_isCompl {e g h p k : ℕ} (hp : p.Prime)
    (he : IsCompAbelianGroupIndex e) (hg : IsCompSubgroupIndex he g)
    (hh : IsCompSubgroupIndex he h) {U : AddSubgroup (CompGroup he)}
    (hcard : Nat.card U = p ^ k) (hUG : IsCompl U (compSubgroup he hg))
    (hUH : IsCompl U (compSubgroup he hh)) {u : CompGroup he}
    (hu : U = AddSubgroup.zmultiples u) :
    checkPrimePowCand e g h (p ^ k) u.val = Part.some true := by
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  obtain ⟨b, hb, hb_iff⟩ := checkPrimePowCand_val hpk he hg hh u
  have hord : addOrderOf u = p ^ k := by rw [← Nat.card_zmultiples u, ← hu, hcard]
  have htrue : b = true := hb_iff.mpr fun m hm1 hmn ↦ by
    have hmemU : m • u ∈ U := hu ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u) m
    refine ⟨fun h0 ↦ ?_, fun hmG ↦ ?_, fun hmH ↦ ?_⟩
    · exact Nat.not_dvd_of_pos_of_lt hm1 hmn (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    · have h0 : m • u = 0 := AddSubgroup.mem_bot.mp (hUG.disjoint.le_bot ⟨hmemU, hmG⟩)
      exact Nat.not_dvd_of_pos_of_lt hm1 hmn (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    · have h0 : m • u = 0 := AddSubgroup.mem_bot.mp (hUH.disjoint.le_bot ⟨hmemU, hmH⟩)
      exact Nat.not_dvd_of_pos_of_lt hm1 hmn (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
  rwa [htrue] at hb

private theorem zmultiples_eq_of_zmod_equiv {E : Type*} [AddCommGroup E] {n : ℕ}
    {A : AddSubgroup E} (eA : ZMod n ≃+ A) :
    A = AddSubgroup.zmultiples (eA 1 : E) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hz : eA.symm ⟨x, hx⟩ ∈ AddSubgroup.zmultiples (1 : ZMod n) := by
      rcases ZMod.intCast_surjective (eA.symm ⟨x, hx⟩) with ⟨k, hk⟩
      exact ⟨k, by simpa using hk⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨k, hk⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    have h1 : (eA (k • (1 : ZMod n)) : E) = x := by rw [hk, eA.apply_symm_apply]
    rwa [map_zsmul, AddSubgroup.coe_zsmul] at h1
  · rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
    exact A.zsmul_mem (eA 1).2 k

private theorem zsmul_eq_mod_pos {E : Type*} [AddCommGroup E] {u : E} {n : ℕ} (hn : 0 < n)
    (hnu : (n : ℕ) • u = 0) (k : ℤ) :
    ∃ m : ℕ, m < n ∧ k • u = m • u := by
  have hnZ : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  let m : ℕ := (k % (n : ℤ)).toNat
  have hm_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hnZ.ne'
  have hm_ltZ : k % (n : ℤ) < n := Int.emod_lt_of_pos k hnZ
  have hm_eq : (m : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hm_nonneg
  refine ⟨m, by omega, ?_⟩
  have hk_eq : k = (n : ℤ) * (k / n) + m := by
    rw [hm_eq]; exact (Int.mul_ediv_add_emod k n).symm
  calc k • u = ((n : ℤ) * (k / n) + m) • u := by conv_lhs => rw [hk_eq]
    _ = (k / n) • ((n : ℤ) • u) + (m : ℤ) • u := by
      rw [add_zsmul, mul_comm (n : ℤ), mul_zsmul]
    _ = m • u := by rw [natCast_zsmul, hnu, smul_zero, zero_add, natCast_zsmul]

/-- `cancelPrimePowIndex` computes an additive isomorphism `G ≃+ H` whenever `A ≃+ ZMod (p ^ k)`
and `B ≃+ ZMod (p ^ k)` are prime-power cyclic complements of `G` and `H` in `CompGroup he`. -/
theorem isGroupIsoIndex_cancelPrimePowIndex {e g h p k : ℕ}
    (he : IsCompAbelianGroupIndex e) (hg : IsCompSubgroupIndex he g)
    (hh : IsCompSubgroupIndex he h) {A B : AddSubgroup (CompGroup he)}
    (hAG : IsCompl A (compSubgroup he hg)) (hBH : IsCompl B (compSubgroup he hh))
    (hp : p.Prime) (eA : ZMod (p ^ k) ≃+ A) (eB : ZMod (p ^ k) ≃+ B) :
    IsGroupIsoIndex he hg hh
      (cancelPrimePowIndex e g h (eA 1).1.val (eB 1).1.val (p ^ k)) := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_pos : 0 < p ^ k := hpk
  have hpkA : (p ^ k) • (eA 1 : CompGroup he) = 0 := by
    rw [← AddSubgroup.coe_nsmul, ← map_nsmul]; simp
  have hpkB : (p ^ k) • (eB 1 : CompGroup he) = 0 := by
    rw [← AddSubgroup.coe_nsmul, ← map_nsmul]; simp
  have hpkAB : (p ^ k) • ((eA 1 : CompGroup he) + (eB 1 : CompGroup he)) = 0 := by
    rw [smul_add, hpkA, hpkB, add_zero]
  have hcand_ex :
      ∃ u₀ : CompGroup he,
        findCommonCompGen e g h (eA 1).1.val (eB 1).1.val (p ^ k) = Part.some u₀.val ∧
        (p ^ k) • u₀ = 0 ∧
        checkPrimePowCand e g h (p ^ k) u₀.val = Part.some true := by
    obtain ⟨b₁, hb₁, _⟩ := checkPrimePowCand_val hpk he hg hh (eA 1 : CompGroup he)
    obtain ⟨b₂, hb₂, _⟩ := checkPrimePowCand_val hpk he hg hh (eB 1 : CompGroup he)
    obtain ⟨b₃, hb₃, _⟩ :=
      checkPrimePowCand_val hpk he hg hh ((eA 1 : CompGroup he) + (eB 1 : CompGroup he))
    by_cases h1 : b₁ = true
    · refine ⟨eA 1, ?_, hpkA, h1 ▸ hb₁⟩
      rw [findCommonCompGen, hb₁, h1, Part.bind_some]; rfl
    · by_cases h2 : b₂ = true
      · refine ⟨eB 1, ?_, hpkB, h2 ▸ hb₂⟩
        rw [findCommonCompGen, hb₁, Bool.eq_false_iff.mpr h1, Part.bind_some,
          hb₂, h2, Part.bind_some]; rfl
      · obtain ⟨U, hU_mem, hcardU, hUG, hUH⟩ :=
          exists_common_complement_of_prime_pow_cyclic hAG hBH hp eA eB
        have h3_true : checkPrimePowCand e g h (p ^ k)
            ((eA 1 : CompGroup he) + (eB 1 : CompGroup he)).val = Part.some true := by
          rcases List.mem_cons.mp hU_mem with rfl | hmem
          · have hc := checkPrimePowCand_of_isCompl hp he hg hh hcardU hUG hUH
              (zmultiples_eq_of_zmod_equiv eA)
            exact absurd (Part.some_injective (hb₁.symm.trans hc)) h1
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · have hc := checkPrimePowCand_of_isCompl hp he hg hh hcardU hUG hUH
                (zmultiples_eq_of_zmod_equiv eB)
              exact absurd (Part.some_injective (hb₂.symm.trans hc)) h2
            · rw [List.mem_singleton] at hmem; subst hmem
              exact checkPrimePowCand_of_isCompl hp he hg hh hcardU hUG hUH
                (diagSubgroup_def eA eB)
        have hb3t : b₃ = true := Part.some_injective (hb₃.symm.trans h3_true)
        refine ⟨(eA 1 : CompGroup he) + (eB 1 : CompGroup he), ?_, hpkAB, h3_true⟩
        rw [findCommonCompGen, hb₁, Bool.eq_false_iff.mpr h1, Part.bind_some,
          hb₂, Bool.eq_false_iff.mpr h2, Part.bind_some,
          evalGroupAdd_val, Part.bind_some, hb₃, hb3t, Part.bind_some]; rfl
  obtain ⟨u₀, hfind, hpku₀, hcand⟩ := hcand_ex
  obtain ⟨b, hb, hb_iff⟩ := checkPrimePowCand_val hpk he hg hh u₀
  have hcond : ∀ m : ℕ, 1 ≤ m → m < p ^ k →
      m • u₀ ≠ 0 ∧ m • u₀ ∉ compSubgroup he hg ∧ m • u₀ ∉ compSubgroup he hh :=
    hb_iff.mp (Part.some_injective (hb.symm.trans hcand))
  let U : AddSubgroup (CompGroup he) := AddSubgroup.zmultiples u₀
  have hord_u₀ : addOrderOf u₀ = p ^ k := by
    have hdvd : addOrderOf u₀ ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hpku₀
    have hpos : 0 < addOrderOf u₀ := Nat.pos_of_dvd_of_pos hdvd hpk_pos
    have hle : addOrderOf u₀ ≤ p ^ k := Nat.le_of_dvd hpk_pos hdvd
    by_contra hne
    exact (hcond (addOrderOf u₀) hpos (lt_of_le_of_ne hle hne)).1
      (addOrderOf_nsmul_eq_zero (x := u₀))
  have _ : Finite A := Finite.of_equiv (ZMod (p ^ k)) eA.toEquiv
  have _ : Finite B := Finite.of_equiv (ZMod (p ^ k)) eB.toEquiv
  have _ : Finite U :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hord_u₀]; exact hpk_pos.ne')
  have hcardA : Nat.card U = Nat.card A := by
    rw [Nat.card_zmultiples, hord_u₀, ← Nat.card_congr eA.toEquiv, Nat.card_zmod]
  have hcardB : Nat.card U = Nat.card B := by
    rw [Nat.card_zmultiples, hord_u₀, ← Nat.card_congr eB.toEquiv, Nat.card_zmod]
  have hdisjG : Disjoint U (compSubgroup he hg) := disjoint_iff.mpr <| le_antisymm (by
    intro z ⟨hzU, hzG⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hzU with ⟨z', rfl⟩
    obtain ⟨m, hm_lt, hm_eq⟩ := zsmul_eq_mod_pos hpk_pos hpku₀ z'
    rw [hm_eq] at hzG ⊢
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · exact absurd hzG (hcond m hm_pos hm_lt).2.1) bot_le
  have hdisjH : Disjoint U (compSubgroup he hh) := disjoint_iff.mpr <| le_antisymm (by
    intro z ⟨hzU, hzH⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hzU with ⟨z', rfl⟩
    obtain ⟨m, hm_lt, hm_eq⟩ := zsmul_eq_mod_pos hpk_pos hpku₀ z'
    rw [hm_eq] at hzH ⊢
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · exact absurd hzH (hcond m hm_pos hm_lt).2.2) bot_le
  have hUG : IsCompl U (compSubgroup he hg) :=
    (isCompl_iff_disjoint_of_natCard_eq hAG hcardA).mpr hdisjG
  have hUH : IsCompl U (compSubgroup he hh) :=
    (isCompl_iff_disjoint_of_natCard_eq hBH hcardB).mpr hdisjH
  let φ := addEquivOfCommonComplement hUG hUH
  rw [isGroupIsoIndex_def]
  refine ⟨φ, fun x ↦ ?_⟩
  rw [evalCode_cancelPrimePowIndex_raw, cancelPrimePowFun, hfind, Part.bind_some]
  have hstep_val : ∀ m : ℕ, ∃ b : Bool,
      projCommonStep (e, h, u₀.val, x.1.val) m = Part.some b ∧
      (b = true ↔ x.1 - m • u₀ ∈ compSubgroup he hh) := fun m ↦ by
    rw [projCommonStep]
    dsimp only
    rw [evalGroupNSMul_val, Part.bind_some, evalGroupSub_val, Part.bind_some]
    obtain ⟨bm, hbm, hbm_iff⟩ := hh.isCompSetIndex.evalCompSetBool_eq (x := (x.1 - m • u₀).val)
    exact ⟨bm, hbm, hbm_iff.trans (mem_compSubgroup_iff _).symm⟩
  have hx_mem : x.1 ∈ U ⊔ compSubgroup he hh := by rw [hUH.codisjoint.eq_top]; trivial
  rcases AddSubgroup.mem_sup.mp hx_mem with ⟨u, huU, h', hh', huh⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp huU with ⟨k', rfl⟩
  obtain ⟨m_wit, _, hm_eq⟩ := zsmul_eq_mod_pos hpk_pos hpku₀ k'
  have hdiff_wit : x.1 - m_wit • u₀ ∈ compSubgroup he hh := by
    have : x.1 - m_wit • u₀ = h' := by rw [← huh, hm_eq]; abel
    rwa [this]
  have hrfind_dom : (Nat.rfind (fun m ↦ projCommonStep (e, h, u₀.val, x.1.val) m)).Dom := by
    refine Nat.rfind_dom.mpr ⟨m_wit, ?_, fun {m} _ ↦ ?_⟩
    · obtain ⟨bw, hbw, hbw_iff⟩ := hstep_val m_wit
      rw [hbw, hbw_iff.mpr hdiff_wit]; exact Part.mem_some true
    · obtain ⟨bm, hbm, _⟩ := hstep_val m
      rw [hbm]; trivial
  let m₀ := (Nat.rfind (fun m ↦ projCommonStep (e, h, u₀.val, x.1.val) m)).get hrfind_dom
  have hm₀_spec : true ∈ projCommonStep (e, h, u₀.val, x.1.val) m₀ :=
    Nat.rfind_spec (Part.get_mem hrfind_dom)
  obtain ⟨bm₀, hbm₀, hbm₀_iff⟩ := hstep_val m₀
  rw [hbm₀] at hm₀_spec
  have hdiff₀ : x.1 - m₀ • u₀ ∈ compSubgroup he hh :=
    hbm₀_iff.mp (Part.some_injective (Part.eq_some_iff.mpr hm₀_spec))
  have hdecomp : x.1 = m₀ • u₀ + (x.1 - m₀ • u₀) := by abel
  have hφx : (φ x).1 = x.1 - m₀ • u₀ :=
    coe_addEquivOfCommonComplement_eq hUG hUH x
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u₀) m₀) hdiff₀ hdecomp
  rw [Part.eq_some_iff.mpr (Part.get_mem hrfind_dom), Part.bind_some, evalGroupNSMul_val,
    Part.bind_some, evalGroupSub_val, hφx]

/-! ### Iterative prime-power list cancellation -/

private noncomputable def evalPartMapPrefix {α : Type*} (f : α → ℕ →. ℕ) (a : α)
    (xs : List ℕ) : ℕ → Part (List ℕ)
  | 0 => Part.some []
  | k + 1 =>
    (evalPartMapPrefix f a xs k).bind fun acc ↦
      Option.casesOn xs[k]? (Part.some acc) fun x ↦ (f a x).map fun y ↦ acc ++ [y]

/-- Partial-recursive list mapping along a binary partial recursive function `f`. -/
noncomputable def evalPartMap {α : Type*} (f : α → ℕ →. ℕ) (a : α)
    (xs : List ℕ) : Part (List ℕ) :=
  evalPartMapPrefix f a xs xs.length

/-- `evalPartMap f` is partial recursive whenever `f` is `Partrec₂`. -/
theorem partrec₂_evalPartMap {α : Type*} [Primcodable α] {f : α → ℕ →. ℕ}
    (hf : Partrec₂ f) : Partrec₂ (evalPartMap f) := by
  let P := α × List ℕ
  let Q := P × (ℕ × List ℕ)
  have hget : Computable (fun q : Q ↦ q.1.2[q.2.1]?) :=
    Computable.list_getElem?.comp (Primrec.snd.comp Primrec.fst).to_comp
      (Primrec.fst.comp Primrec.snd).to_comp
  have hsome : Partrec₂ (fun (q : Q) (x : ℕ) ↦ (f q.1.1 x).map fun y ↦ q.2.2 ++ [y]) := by
    have hf' : Partrec (fun r : Q × ℕ ↦ f r.1.1.1 r.2) :=
      (Partrec₂.comp hf (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
        Computable.snd).of_eq (g := fun r : Q × ℕ ↦ f r.1.1.1 r.2) fun _ ↦ rfl
    have hacc : Primrec (fun s : (Q × ℕ) × ℕ ↦ s.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have happ : Computable₂ (fun (r : Q × ℕ) (y : ℕ) ↦ r.1.2.2 ++ [y]) :=
      (Primrec.list_append.comp hacc
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to_comp.to₂
    exact (hf'.map happ).to₂.of_eq
      (g := fun r : Q × ℕ ↦ (f r.1.1.1 r.2).map fun y ↦ r.1.2.2 ++ [y]) fun _ ↦ rfl
  have hcases : Partrec (fun q : Q ↦
      Option.casesOn q.1.2[q.2.1]? (Part.some q.2.2)
        fun x ↦ (f q.1.1 x).map fun y ↦ q.2.2 ++ [y]) :=
    Partrec.optionCasesOn_right hget (Primrec.snd.comp Primrec.snd).to_comp hsome
  have hstep : Partrec₂ (fun (p : P) (yi : ℕ × List ℕ) ↦
      Option.casesOn p.2[yi.1]? (Part.some yi.2) fun x ↦ (f p.1 x).map fun y ↦ yi.2 ++ [y]) :=
    hcases.to₂
  have hrec := Partrec.nat_rec (Primrec.list_length.comp Primrec.snd).to_comp
    (Computable.partrec (Computable.const ([] : List ℕ))) hstep
  refine hrec.to₂.of_eq fun ⟨a, xs⟩ ↦ ?_
  suffices ∀ k : ℕ, Nat.rec (Part.some ([] : List ℕ))
      (fun y IH ↦ IH.bind fun acc ↦ Option.casesOn xs[y]? (Part.some acc)
        fun x ↦ (f a x).map fun z ↦ acc ++ [z]) k = evalPartMapPrefix f a xs k from this xs.length
  intro k
  induction k with
  | zero => rfl
  | succ k ih => dsimp only; rw [ih]; rfl

/-- When `f a` evaluates totally to `g` on all elements of `xs`, `evalPartMap f a xs` returns
`Part.some (xs.map g)`. -/
theorem evalPartMap_eq {α : Type*} {f : α → ℕ →. ℕ} {a : α} {xs : List ℕ}
    {g : ℕ → ℕ} (hg : ∀ x ∈ xs, f a x = Part.some (g x)) :
    evalPartMap f a xs = Part.some (xs.map g) := by
  rw [evalPartMap]
  suffices ∀ k (hk : k ≤ xs.length),
      evalPartMapPrefix f a xs k = Part.some ((xs.take k).map g) by
    simpa using this xs.length le_rfl
  intro k hk
  induction k with
  | zero => simp [evalPartMapPrefix]
  | succ k ih =>
    rw [evalPartMapPrefix, ih (Nat.le_of_succ_le hk), Part.bind_some,
      List.getElem?_eq_getElem hk]
    dsimp only
    rw [hg xs[k] (List.getElem_mem hk), Part.map_some, List.take_succ_eq_append_getElem hk,
      List.map_append]
    rfl

private theorem evalPartMap_length {α : Type*} {f : α → ℕ →. ℕ} {a : α} {xs ys : List ℕ}
    (hys : ys ∈ evalPartMap f a xs) : ys.length = xs.length := by
  rw [evalPartMap] at hys
  suffices ∀ k (zs : List ℕ), zs ∈ evalPartMapPrefix f a xs k → zs.length = min k xs.length by
    simpa using this xs.length ys hys
  intro k
  induction k with
  | zero =>
    intro zs hz
    rw [evalPartMapPrefix, Part.mem_some_iff] at hz
    subst hz; simp
  | succ k ih =>
    intro zs hz
    rw [evalPartMapPrefix, Part.mem_bind_iff] at hz
    rcases hz with ⟨acc, hacc, hmem⟩
    have hacc_len := ih acc hacc
    cases hget : xs[k]? with
    | none =>
      rw [hget] at hmem; simp only [Part.mem_some_iff] at hmem
      have hk_ge : xs.length ≤ k := List.getElem?_eq_none_iff.mp hget
      rw [hmem, hacc_len]; omega
    | some x =>
      rw [hget] at hmem; simp only [Part.mem_map_iff] at hmem
      rcases hmem with ⟨y, _, rfl⟩
      have hk_lt : k < xs.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hget
        cases hget
      rw [List.length_append, List.length_singleton, hacc_len]; omega

private def splitHeadTail (l : List ℕ) : Option (ℕ × List ℕ) :=
  List.casesOn l none fun a t ↦ some (a, t)

private theorem primrec_splitHeadTail : Primrec splitHeadTail :=
  (Primrec.list_casesOn Primrec.id (Primrec.const none)
    (Primrec.option_some.comp Primrec.snd).to₂).of_eq (g := splitHeadTail) fun _ ↦ rfl

private def splitThreeLists (L : List ℕ × List ℕ × List ℕ) :
    Option ((ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ)) :=
  (splitHeadTail L.1).bind fun a ↦
    (splitHeadTail L.2.1).bind fun b ↦
      (splitHeadTail L.2.2).map fun n ↦ (a, b, n)

private theorem primrec_splitThreeLists : Primrec splitThreeLists := by
  have h1 : Primrec (fun L : List ℕ × List ℕ × List ℕ ↦ splitHeadTail L.1) :=
    primrec_splitHeadTail.comp Primrec.fst
  have h2 : Primrec₂ (fun (L : List ℕ × List ℕ × List ℕ) (_ : ℕ × List ℕ) ↦
      splitHeadTail L.2.1) :=
    (primrec_splitHeadTail.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂
  have h3 : Primrec (fun p : ((List ℕ × List ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ) ↦
      splitHeadTail p.1.1.2.2) :=
    primrec_splitHeadTail.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hmap : Primrec₂ (fun (q : ((List ℕ × List ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × List ℕ))
      (n : ℕ × List ℕ) ↦ (q.1.2, q.2, n)) :=
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.option_bind h1 (Primrec.option_bind h2
    (Primrec.option_map h3 hmap).to₂).to₂).of_eq (g := splitThreeLists) fun _ ↦ rfl

private noncomputable def unpackCancelStep
    (s : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) :
    Option ((ℕ × List ℕ) × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ))) :=
  (splitThreeLists s.2).map fun t ↦
    let e := s.1.1; let g := s.1.2.1; let h := s.1.2.2
    let a₀ := t.1.1; let as' := t.1.2
    let b₀ := t.2.1.1; let bs' := t.2.1.2
    let n₀ := t.2.2.1; let ns' := t.2.2.2
    let g₁ := peelTailSubgroupIndex e g (a₀ :: as')
    let h₁ := peelTailSubgroupIndex e h (b₀ :: bs')
    let idx₁ := cancelPrimePowIndex e g₁ h₁ a₀ b₀ n₀
    ((idx₁, as'), ((restrictGroupIndex e h₁, mapSubgroupIndex e g₁ h₁ idx₁ g, h), (bs', ns')))

private theorem computable_unpackCancelStep : Computable unpackCancelStep := by
  let S := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
  let T := (ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ)
  let R := S × T
  have he : Computable (fun r : R ↦ r.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hg : Computable (fun r : R ↦ r.1.1.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hh : Computable (fun r : R ↦ r.1.1.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have ha0 : Computable (fun r : R ↦ r.2.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to_comp
  have has : Computable (fun r : R ↦ r.2.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).to_comp
  have hb0 : Computable (fun r : R ↦ r.2.2.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hbs : Computable (fun r : R ↦ r.2.2.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hn0 : Computable (fun r : R ↦ r.2.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hns : Computable (fun r : R ↦ r.2.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
  let fG₁ (r : R) := peelTailSubgroupIndex r.1.1.1 r.1.1.2.1 (r.2.1.1 :: r.2.1.2)
  let fH₁ (r : R) := peelTailSubgroupIndex r.1.1.1 r.1.1.2.2 (r.2.2.1.1 :: r.2.2.1.2)
  let fIdx₁ (r : R) := cancelPrimePowIndex r.1.1.1 (fG₁ r) (fH₁ r) r.2.1.1 r.2.2.1.1 r.2.2.2.1
  have hg1 : Computable fG₁ :=
    (computable_peelTailSubgroupIndex.comp
      (he.pair (hg.pair (Computable₂.comp Primrec.list_cons.to_comp ha0 has)))).of_eq
      (g := fG₁) fun _ ↦ rfl
  have hh1 : Computable fH₁ :=
    (computable_peelTailSubgroupIndex.comp
      (he.pair (hh.pair (Computable₂.comp Primrec.list_cons.to_comp hb0 hbs)))).of_eq
      (g := fH₁) fun _ ↦ rfl
  have hidx1 : Computable fIdx₁ :=
    (computable_cancelPrimePowIndex.comp
      (he.pair (hg1.pair (hh1.pair (ha0.pair (hb0.pair hn0)))))).of_eq (g := fIdx₁) fun _ ↦ rfl
  have he' : Computable (fun r : R ↦ restrictGroupIndex r.1.1.1 (fH₁ r)) :=
    Computable₂.comp primrec₂_restrictGroupIndex.to_comp he hh1
  have hg' : Computable (fun r : R ↦
      mapSubgroupIndex r.1.1.1 (fG₁ r) (fH₁ r) (fIdx₁ r) r.1.1.2.1) :=
    (computable_mapSubgroupIndex.comp
      (he.pair (hg1.pair (hh1.pair (hidx1.pair hg))))).of_eq
      (g := fun r : R ↦ mapSubgroupIndex r.1.1.1 (fG₁ r) (fH₁ r) (fIdx₁ r) r.1.1.2.1) fun _ ↦ rfl
  have hbody : Computable₂ (fun (s : S) (t : T) ↦
      let r : R := (s, t)
      ((fIdx₁ r, r.2.1.2),
        ((restrictGroupIndex r.1.1.1 (fH₁ r),
          mapSubgroupIndex r.1.1.1 (fG₁ r) (fH₁ r) (fIdx₁ r) r.1.1.2.1, r.1.1.2.2),
          (r.2.2.1.2, r.2.2.2.2)))) :=
    ((hidx1.pair has).pair ((he'.pair (hg'.pair hh)).pair (hbs.pair hns))).to₂
  exact (Computable.option_map (primrec_splitThreeLists.comp Primrec.snd).to_comp hbody).of_eq
    (g := unpackCancelStep) fun _ ↦ rfl

private noncomputable def cancelListStep
    (sx : ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ) :
    Part (((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ) :=
  Option.casesOn (unpackCancelStep sx.1) Part.none fun u ↦
    (evalCode u.1.1 sx.2).bind fun y ↦
      (evalPartMap evalCode u.1.1 u.1.2).map fun as'' ↦
        ((u.2.1, (as'', u.2.2.1, u.2.2.2)), y)

private theorem partrec_cancelListStep : Partrec cancelListStep := by
  let S := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
  let U := (ℕ × List ℕ) × ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ))
  have hopt : Computable (fun sx : S × ℕ ↦ unpackCancelStep sx.1) :=
    computable_unpackCancelStep.comp Computable.fst
  have hsome : Partrec₂ (fun (sx : S × ℕ) (u : U) ↦
      (evalCode u.1.1 sx.2).bind fun y ↦
        (evalPartMap evalCode u.1.1 u.1.2).map fun as'' ↦
          ((u.2.1, (as'', u.2.2.1, u.2.2.2)), y)) := by
    let Q := (S × ℕ) × U
    have hy : Partrec (fun q : Q ↦ evalCode q.2.1.1 q.1.2) :=
      (Partrec₂.comp partrec₂_evalCode
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to_comp
        (Primrec.snd.comp Primrec.fst).to_comp).of_eq
        (g := fun q : Q ↦ evalCode q.2.1.1 q.1.2) fun _ ↦ rfl
    have has : Partrec₂ (fun (q : Q) (_ : ℕ) ↦ evalPartMap evalCode q.2.1.1 q.2.1.2) :=
      (Partrec₂.comp (partrec₂_evalPartMap partrec₂_evalCode)
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to_comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to_comp).to₂.of_eq
        (g := fun r : Q × ℕ ↦ evalPartMap evalCode r.1.2.1.1 r.1.2.1.2) fun _ ↦ rfl
    have hu2 : Primrec (fun s : (Q × ℕ) × List ℕ ↦ s.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hy' : Primrec (fun s : (Q × ℕ) × List ℕ ↦ s.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hpack : Computable₂ (fun (r : Q × ℕ) (as'' : List ℕ) ↦
        ((r.1.2.2.1, (as'', r.1.2.2.2.1, r.1.2.2.2.2)), r.2)) :=
      (((Primrec.fst.comp hu2).pair
        (Primrec.snd.pair
          ((Primrec.fst.comp (Primrec.snd.comp hu2)).pair
            (Primrec.snd.comp (Primrec.snd.comp hu2))))).pair hy').to_comp.to₂
    exact (hy.bind (has.map hpack).to₂).to₂.of_eq
      (g := fun q : Q ↦ (evalCode q.2.1.1 q.1.2).bind fun y ↦
        (evalPartMap evalCode q.2.1.1 q.2.1.2).map fun as'' ↦
          ((q.2.2.1, (as'', q.2.2.2.1, q.2.2.2.2)), y)) fun _ ↦ rfl
  exact ((Computable.ofOption hopt).bind hsome).of_eq fun sx ↦ by
    cases h : unpackCancelStep sx.1 with
    | none =>
      rw [cancelListStep, h]
      dsimp only
      exact Part.ext fun b ↦ ⟨fun hb ↦ by
        rcases Part.mem_bind_iff.mp hb with ⟨_, hnone, _⟩; simp at hnone,
        fun hb ↦ by simp at hb⟩
    | some u => change (Part.some u).bind _ = _; rw [Part.bind_some, cancelListStep, h]

private noncomputable def cancelListIter :
    ℕ → ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ →
      Part (((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ)
  | 0, sx => Part.some sx
  | k + 1, sx => (cancelListIter k sx).bind cancelListStep

private noncomputable def cancelPrimePowListFun
    (s : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) (x : ℕ) : Part ℕ :=
  (cancelListIter s.2.1.length (s, x)).map Prod.snd

private theorem partrec₂_cancelPrimePowListFun : Partrec₂ cancelPrimePowListFun := by
  let S := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
  have hlen : Computable (fun p : S × ℕ ↦ p.1.2.1.length) :=
    (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have hstep : Partrec₂ (fun (_ : S × ℕ) (yi : ℕ × (S × ℕ)) ↦ cancelListStep yi.2) :=
    (partrec_cancelListStep.comp (Primrec.snd.comp Primrec.snd).to_comp).to₂.of_eq
      (g := fun r : (S × ℕ) × (ℕ × (S × ℕ)) ↦ cancelListStep r.2.2) fun _ ↦ rfl
  have hrec := Partrec.nat_rec hlen Partrec.some hstep
  have hmap : Partrec (fun p : S × ℕ ↦ (cancelListIter p.1.2.1.length p).map Prod.snd) :=
    (hrec.map (Primrec.snd.comp Primrec.snd).to_comp.to₂).of_eq fun p ↦ by
      suffices ∀ k, Nat.rec (Part.some p) (fun _ IH ↦ IH.bind cancelListStep) k =
          cancelListIter k p by
        rw [this]
      intro k
      induction k with
      | zero => rfl
      | succ k ih => dsimp only; rw [ih]; rfl
  exact hmap.to₂.of_eq (g := fun p : S × ℕ ↦ cancelPrimePowListFun p.1 p.2) fun _ ↦ rfl

private theorem cancelListIter_succ_left (k : ℕ)
    (sx : ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ) :
    cancelListIter (k + 1) sx = (cancelListStep sx).bind (cancelListIter k) := by
  induction k with
  | zero => simp [cancelListIter]
  | succ k ih => rw [cancelListIter, ih, Part.bind_assoc]; rfl

private theorem cancelPrimePowListFun_nil (e g h : ℕ) (bs orders : List ℕ) (x : ℕ) :
    cancelPrimePowListFun ((e, g, h), ([], bs, orders)) x = Part.some x := by
  simp [cancelPrimePowListFun, cancelListIter]

private theorem cancelPrimePowListFun_cons (e g h a₀ : ℕ) (as' : List ℕ) (b₀ : ℕ)
    (bs' : List ℕ) (n₀ : ℕ) (ns' : List ℕ) (x : ℕ) :
    cancelPrimePowListFun ((e, g, h), (a₀ :: as', b₀ :: bs', n₀ :: ns')) x =
      let g₁ := peelTailSubgroupIndex e g (a₀ :: as')
      let h₁ := peelTailSubgroupIndex e h (b₀ :: bs')
      let idx₁ := cancelPrimePowIndex e g₁ h₁ a₀ b₀ n₀
      let e' := restrictGroupIndex e h₁
      let g' := mapSubgroupIndex e g₁ h₁ idx₁ g
      (evalCode idx₁ x).bind fun y ↦
        (evalPartMap evalCode idx₁ as').bind fun as'' ↦
          cancelPrimePowListFun ((e', g', h), (as'', bs', ns')) y := by
  rw [cancelPrimePowListFun, List.length_cons, cancelListIter_succ_left, cancelListStep]
  have hunp : unpackCancelStep ((e, g, h), (a₀ :: as', b₀ :: bs', n₀ :: ns')) =
      some ((cancelPrimePowIndex e (peelTailSubgroupIndex e g (a₀ :: as'))
        (peelTailSubgroupIndex e h (b₀ :: bs')) a₀ b₀ n₀, as'),
        ((restrictGroupIndex e (peelTailSubgroupIndex e h (b₀ :: bs')),
        mapSubgroupIndex e (peelTailSubgroupIndex e g (a₀ :: as'))
          (peelTailSubgroupIndex e h (b₀ :: bs'))
          (cancelPrimePowIndex e (peelTailSubgroupIndex e g (a₀ :: as'))
            (peelTailSubgroupIndex e h (b₀ :: bs')) a₀ b₀ n₀) g,
        h), (bs', ns'))) := by
    simp [unpackCancelStep, splitThreeLists, splitHeadTail]
  rw [hunp]
  dsimp only
  rw [Part.map_bind, Part.bind_assoc]
  congr 1; funext y
  rw [Part.bind_map]
  refine Part.ext fun z ↦ ?_
  simp only [Part.mem_bind_iff, Part.mem_map_iff, cancelPrimePowListFun]
  constructor
  · rintro ⟨as'', has'', w, hw, rfl⟩
    exact ⟨as'', has'', w, (evalPartMap_length has'').symm ▸ hw, rfl⟩
  · rintro ⟨as'', has'', w, hw, rfl⟩
    exact ⟨as'', has'', w, (evalPartMap_length has'') ▸ hw, rfl⟩

private theorem cancelPrimePowListIndexSpec :
    ∃ idx : ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) → ℕ, Computable idx ∧
      ∀ a x, evalCode (idx a) x = cancelPrimePowListFun a x :=
  exists_computable_index_of_partrec₂ partrec₂_cancelPrimePowListFun

/-- Iteratively computes an isomorphism index `G → H` given direct-sum prime-power cyclic
generator lists `as, bs` and prime-power orders `orders`. -/
noncomputable def cancelPrimePowListIndex (e g h : ℕ) (as bs orders : List ℕ) : ℕ :=
  cancelPrimePowListIndexSpec.choose ((e, g, h), (as, bs, orders))

/-- `cancelPrimePowListIndex` is computable in `(e, g, h, as, bs, orders)`. -/
theorem computable_cancelPrimePowListIndex :
    Computable (fun p : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ ↦
      cancelPrimePowListIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have hreassoc : Primrec (fun p : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ ↦
      ((p.1, p.2.1, p.2.2.1), (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2))) :=
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.snd.comp Primrec.snd)))).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.snd.comp Primrec.snd))))))
  exact (cancelPrimePowListIndexSpec.choose_spec.1.comp hreassoc.to_comp).of_eq
    (g := fun p : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ ↦
      cancelPrimePowListIndex p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) fun _ ↦ rfl

private theorem evalCode_cancelPrimePowListIndex_raw (e g h : ℕ) (as bs orders : List ℕ)
    (x : ℕ) :
    evalCode (cancelPrimePowListIndex e g h as bs orders) x =
      cancelPrimePowListFun ((e, g, h), (as, bs, orders)) x :=
  cancelPrimePowListIndexSpec.choose_spec.2 ((e, g, h), (as, bs, orders)) x

attribute [local irreducible] evalPartMapPrefix evalPartMap splitHeadTail splitThreeLists
  unpackCancelStep cancelListStep cancelListIter cancelPrimePowListFun cancelPrimePowListIndex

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

private theorem zmodAddEquivZMultiples_aux {E : Type*} [AddCommGroup E] {n : ℕ} (hn : 0 < n)
    {u : E} (hord : addOrderOf u = n) :
    ∃ eU : ZMod n ≃+ AddSubgroup.zmultiples u, eU 1 = ⟨u, AddSubgroup.mem_zmultiples u⟩ := by
  have _ : NeZero n := ⟨hn.ne'⟩
  let u₀ : AddSubgroup.zmultiples u := ⟨u, AddSubgroup.mem_zmultiples u⟩
  let fℤ : ℤ →+ AddSubgroup.zmultiples u := zmultiplesHom _ u₀
  have hfn : fℤ n = 0 := Subtype.ext (by
    change (n : ℤ) • u = 0
    rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero])
  let φ : ZMod n →+ AddSubgroup.zmultiples u := ZMod.lift n ⟨fℤ, hfn⟩
  have hφ1 : φ 1 = u₀ := by
    have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := (Int.cast_one).symm
    rw [h1]; change ZMod.lift n ⟨fℤ, hfn⟩ ((1 : ℤ) : ZMod n) = u₀
    rw [ZMod.lift_coe]; simp [fℤ]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
    have hz_val : ((z.val : ℤ) : ZMod n) = z := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hzm : (z.val : ℤ) • u₀ = 0 := by
      rw [← hz_val] at hz
      change ZMod.lift n ⟨fℤ, hfn⟩ ((z.val : ℤ) : ZMod n) = 0 at hz
      rwa [ZMod.lift_coe] at hz
    have hzmE : z.val • u = 0 := by
      rw [← natCast_zsmul]; exact congrArg Subtype.val hzm
    have hdvd : addOrderOf u ∣ z.val := addOrderOf_dvd_of_nsmul_eq_zero hzmE
    rw [hord] at hdvd
    rw [← hz_val, Int.cast_natCast, (ZMod.natCast_eq_zero_iff z.val n).mpr hdvd]
  have hsurj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    rcases AddSubgroup.mem_zmultiples_iff.mp hy with ⟨k, rfl⟩
    refine ⟨(k : ZMod n), Subtype.ext ?_⟩
    change (ZMod.lift n ⟨fℤ, hfn⟩ (k : ZMod n) : E) = k • u
    rw [ZMod.lift_coe]; rfl
  exact ⟨AddEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ1⟩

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
    (fun i : Fin 0 ↦ _) (G.comap (⊤ : AddSubgroup E).subtype) 0 at hy0
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, AddSubgroup.mem_comap] at hy0
  rw [← hy_sum]; exact hy0

private theorem isGroupIsoIndex_cancelPrimePowListIndex_aux :
    ∀ (n : ℕ) {e g h : ℕ} (he : IsCompAbelianGroupIndex e)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
      (as bs : List (CompGroup he)) (orders : List ℕ)
      (has_len : as.length = n) (hbs_len : bs.length = n) (ho_len : orders.length = n),
      IsInternalListTail as (compSubgroup he hg) ⊤ →
      IsInternalListTail bs (compSubgroup he hh) ⊤ →
      (∀ (i : ℕ) (hi : i < n), ∃ p k : ℕ, p.Prime ∧
        orders[i]'(ho_len ▸ hi) = p ^ k ∧
        addOrderOf (as[i]'(has_len ▸ hi)) = p ^ k ∧
        addOrderOf (bs[i]'(hbs_len ▸ hi)) = p ^ k) →
      IsGroupIsoIndex he hg hh
        (cancelPrimePowListIndex e g h (as.map CompGroup.val) (bs.map CompGroup.val) orders)
  | 0, e, g, h, he, hg, hh, as, bs, orders, has_len, hbs_len, ho_len, hIntA, hIntB, _ => by
    have has_nil : as = [] := List.eq_nil_of_length_eq_zero has_len
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs_len
    have ho_nil : orders = [] := List.eq_nil_of_length_eq_zero ho_len
    subst has_nil; subst hbs_nil; subst ho_nil
    have heq : compSubgroup he hg = compSubgroup he hh :=
      (top_of_isInternalListTail_nil hIntA).trans (top_of_isInternalListTail_nil hIntB).symm
    rw [isGroupIsoIndex_def]
    refine ⟨{ toFun := fun x ↦ ⟨x.1, heq ▸ x.2⟩
              invFun := fun y ↦ ⟨y.1, heq.symm ▸ y.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl }, fun x ↦ ?_⟩
    rw [List.map_nil, evalCode_cancelPrimePowListIndex_raw, cancelPrimePowListFun_nil]; rfl
  | n + 1, e, g, h, he, hg, hh, as, bs, orders, has_len, hbs_len, ho_len, hIntA, hIntB, hord => by
    cases as with
    | nil => simp at has_len
    | cons a₀ as' =>
      cases bs with
      | nil => simp at hbs_len
      | cons b₀ bs' =>
        cases orders with
        | nil => simp at ho_len
        | cons n₀ ns' =>
          have has'_len : as'.length = n := Nat.succ.inj has_len
          have hbs'_len : bs'.length = n := Nat.succ.inj hbs_len
          have ho'_len : ns'.length = n := Nat.succ.inj ho_len
          obtain ⟨p₀, k₀, hp₀, hn₀, hoa₀, hob₀⟩ := hord 0 (Nat.zero_lt_succ n)
          simp only [List.getElem_cons_zero] at hn₀ hoa₀ hob₀
          have hpk₀ : 0 < p₀ ^ k₀ := pow_pos hp₀.pos k₀
          obtain ⟨eA0, heA1⟩ := zmodAddEquivZMultiples_aux hpk₀ hoa₀
          obtain ⟨eB0, heB1⟩ := zmodAddEquivZMultiples_aux hpk₀ hob₀
          have hsplitA := hIntA.cons_split
          have hsplitB := hIntB.cons_split
          let g₁ := peelTailSubgroupIndex e g ((a₀ :: as').map CompGroup.val)
          let h₁ := peelTailSubgroupIndex e h ((b₀ :: bs').map CompGroup.val)
          have hg₁ : IsCompSubgroupIndex he g₁ := isCompSubgroupIndex_peelTail he hg hIntA
          have hh₁ : IsCompSubgroupIndex he h₁ := isCompSubgroupIndex_peelTail he hh hIntB
          have hG₁_eq : compSubgroup he hg₁ = directSumTail as' (compSubgroup he hg) :=
            compSubgroup_peelTail he hg hIntA
          have hH₁_eq : compSubgroup he hh₁ = directSumTail bs' (compSubgroup he hh) :=
            compSubgroup_peelTail he hh hIntB
          let idx₁ := cancelPrimePowIndex e g₁ h₁ a₀.val b₀.val n₀
          have hidx₁_raw : IsGroupIsoIndex he hg₁ hh₁
              (cancelPrimePowIndex e g₁ h₁ (eA0 1).1.val (eB0 1).1.val (p₀ ^ k₀)) :=
            isGroupIsoIndex_cancelPrimePowIndex he hg₁ hh₁
              (hG₁_eq ▸ hsplitA.1) (hH₁_eq ▸ hsplitB.1) hp₀ eA0 eB0
          have hidx₁ : IsGroupIsoIndex he hg₁ hh₁ idx₁ := by
            have ha_eq : (eA0 1).1.val = a₀.val := by rw [heA1]
            have hb_eq : (eB0 1).1.val = b₀.val := by rw [heB1]
            simpa [idx₁, ha_eq, hb_eq, hn₀] using hidx₁_raw
          obtain ⟨φ₁, hφ₁⟩ := (isGroupIsoIndex_def he hg₁ hh₁ idx₁).mp hidx₁
          let e' := restrictGroupIndex e h₁
          let he' := isCompAbelianGroupIndex_restrictGroupIndex he hh₁
          let ρ := restrictGroupAddEquiv he hh₁
          let g' := mapSubgroupIndex e g₁ h₁ idx₁ g
          have hg_push : IsCompSubgroupIndex he g' :=
            isCompSubgroupIndex_mapSubgroupIndex he hg₁ hh₁ hg hidx₁
          have hg_push_eq := compSubgroup_mapSubgroupIndex he hg₁ hh₁ hg φ₁ hφ₁
          have hg_push_le : compSubgroup he hg_push ≤ compSubgroup he hh₁ := by
            rw [hg_push_eq]; rintro _ ⟨z, _, rfl⟩; exact (φ₁ z).2
          have hh_le : compSubgroup he hh ≤ compSubgroup he hh₁ := by
            rw [hH₁_eq]; rw [isInternalListTail_def] at hsplitB; exact hsplitB.2.2.2
          have hg' : IsCompSubgroupIndex he' g' :=
            isCompSubgroupIndex_restrict he hh₁ hg_push hg_push_le
          have hh' : IsCompSubgroupIndex he' h :=
            isCompSubgroupIndex_restrict he hh₁ hh hh_le
          have has'_mem : ∀ i (hi : i < as'.length), as'[i] ∈ compSubgroup he hg₁ := fun i hi ↦ by
            rw [hG₁_eq]; rw [isInternalListTail_def] at hsplitA
            exact hsplitA.2.2.1 _ (List.getElem_mem hi)
          have hbs'_mem : ∀ i (hi : i < bs'.length), bs'[i] ∈ compSubgroup he hh₁ := fun i hi ↦ by
            rw [hH₁_eq]; rw [isInternalListTail_def] at hsplitB
            exact hsplitB.2.2.1 _ (List.getElem_mem hi)
          let as'' : List (CompGroup he') := List.ofFn fun i : Fin as'.length ↦
            ρ.symm (φ₁ ⟨as'[i.1], has'_mem i.1 i.2⟩)
          let bs'' : List (CompGroup he') := List.ofFn fun i : Fin bs'.length ↦
            ρ.symm ⟨bs'[i.1], hbs'_mem i.1 i.2⟩
          have has''_len : as''.length = n := by simp [as'', has'_len]
          have hbs''_len : bs''.length = n := by simp [bs'', hbs'_len]
          let ψ₁ : compSubgroup he hg₁ ≃+ (⊤ : AddSubgroup (CompGroup he')) :=
            φ₁.trans (ρ.symm.trans AddSubgroup.topEquiv.symm)
          have hIntA'' : IsInternalListTail as'' (compSubgroup he' hg') ⊤ := by
            have hbase : IsInternalListTail as' (compSubgroup he hg) (compSubgroup he hg₁) := by
              simpa [hG₁_eq] using hsplitA.2
            have hmapA := hbase.map_equiv ψ₁ (cs' := as'') (by simp [as'']) (fun i hi ↦ by
              simp only [as'', List.getElem_ofFn, ψ₁, AddEquiv.trans_apply]
              rfl)
            have hg'_eq : compSubgroup he' hg' =
                ((compSubgroup he hg).comap (compSubgroup he hg₁).subtype).map
                  ((⊤ : AddSubgroup (CompGroup he')).subtype.comp ψ₁.toAddMonoidHom) := by
              rw [compSubgroup_restrict he hh₁ hg_push hg_push_le, hg_push_eq]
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
            rwa [← hg'_eq] at hmapA
          have hIntB'' : IsInternalListTail bs'' (compSubgroup he' hh') ⊤ := by
            have hbase : IsInternalListTail bs' (compSubgroup he hh) (compSubgroup he hh₁) := by
              simpa [hH₁_eq] using hsplitB.2
            let ψ₂ : compSubgroup he hh₁ ≃+ (⊤ : AddSubgroup (CompGroup he')) :=
              ρ.symm.trans AddSubgroup.topEquiv.symm
            have hmapB := hbase.map_equiv ψ₂ (cs' := bs'') (by simp [bs'']) (fun i hi ↦ by
              simp only [bs'', List.getElem_ofFn, ψ₂, AddEquiv.trans_apply]
              rfl)
            have hh'_eq : compSubgroup he' hh' =
                ((compSubgroup he hh).comap (compSubgroup he hh₁).subtype).map
                  ((⊤ : AddSubgroup (CompGroup he')).subtype.comp ψ₂.toAddMonoidHom) := by
              rw [compSubgroup_restrict he hh₁ hh hh_le]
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
            rwa [← hh'_eq] at hmapB
          have hord'' : ∀ (i : ℕ) (hi : i < n), ∃ p k : ℕ, p.Prime ∧
              ns'[i]'(ho'_len ▸ hi) = p ^ k ∧
              addOrderOf (as''[i]'(has''_len ▸ hi)) = p ^ k ∧
              addOrderOf (bs''[i]'(hbs''_len ▸ hi)) = p ^ k := by
            intro i hi
            obtain ⟨p, k, hp, hn_eq, hoa, hob⟩ := hord (i + 1) (Nat.succ_lt_succ hi)
            simp only [List.getElem_cons_succ] at hn_eq hoa hob
            refine ⟨p, k, hp, hn_eq, ?_, ?_⟩
            · simp only [as'', List.getElem_ofFn]
              rw [AddEquiv.addOrderOf_eq, AddEquiv.addOrderOf_eq, AddSubgroup.addOrderOf_mk]
              exact hoa
            · simp only [bs'', List.getElem_ofFn]
              rw [AddEquiv.addOrderOf_eq, AddSubgroup.addOrderOf_mk]
              exact hob
          have ih := isGroupIsoIndex_cancelPrimePowListIndex_aux n he' hg' hh' as'' bs'' ns'
            has''_len hbs''_len ho'_len hIntA'' hIntB'' hord''
          obtain ⟨φ₂, hφ₂⟩ := (isGroupIsoIndex_def he' hg' hh' _).mp ih
          have hG_le : compSubgroup he hg ≤ compSubgroup he hg₁ := by
            rw [hG₁_eq]; rw [isInternalListTail_def] at hsplitA; exact hsplitA.2.2.2
          have hmap_as' : evalPartMap evalCode idx₁ (as'.map CompGroup.val) =
              Part.some (as''.map CompGroup.val) := by
            have has''_map : as''.map CompGroup.val = List.ofFn fun i : Fin as'.length ↦
                (φ₁ ⟨as'[i.1], has'_mem i.1 i.2⟩).1.val := by
              simp only [as'', List.map_ofFn, Function.comp_def]
              congr 1
            have hprefix : ∀ k (hk : k ≤ as'.length),
                evalPartMapPrefix evalCode idx₁ (as'.map CompGroup.val) k =
                  Part.some ((List.ofFn fun i : Fin k ↦
                    (φ₁ ⟨as'[i.1]'(Nat.lt_of_lt_of_le i.2 hk),
                      has'_mem i.1 _⟩).1.val)) := by
              intro k hk
              induction k with
              | zero => simp [evalPartMapPrefix]
              | succ k ihk =>
                rw [evalPartMapPrefix, ihk (Nat.le_of_succ_le hk), Part.bind_some,
                  List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
                dsimp only
                rw [hφ₁ ⟨as'[k], has'_mem k hk⟩, Part.map_some, List.ofFn_succ',
                  List.concat_eq_append]
                rfl
            rw [evalPartMap, List.length_map, hprefix as'.length le_rfl, has''_map]
          have hbs''_map : bs''.map CompGroup.val = bs'.map CompGroup.val := by
            simp only [bs'', List.map_ofFn, Function.comp_def]
            conv_rhs => rw [← List.ofFn_getElem (xs := bs'), List.map_ofFn]
            congr 1
          let ψ : compSubgroup he hg ≃+ compSubgroup he' hg' :=
            { toFun := fun x ↦ ⟨ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩), by
                rw [compSubgroup_restrict he hh₁ hg_push hg_push_le, hg_push_eq]
                refine ⟨⟨x.1, hG_le x.2⟩, x.2, ?_⟩
                change (φ₁ ⟨x.1, hG_le x.2⟩).1 = (ρ (ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩))).1
                rw [ρ.apply_symm_apply]⟩
              invFun := fun y ↦ ⟨(φ₁.symm (ρ y.1)).1, by
                rcases y with ⟨y₀, hy⟩
                rw [compSubgroup_restrict he hh₁ hg_push hg_push_le, hg_push_eq] at hy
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
          let χ : compSubgroup he' hh' ≃+ compSubgroup he hh :=
            { toFun := fun w ↦ ⟨(ρ w.1).1, by
                rcases w with ⟨w₀, hw⟩
                rw [compSubgroup_restrict he hh₁ hh hh_le] at hw
                exact hw⟩
              invFun := fun y ↦ ⟨ρ.symm ⟨y.1, hh_le y.2⟩, by
                rw [compSubgroup_restrict he hh₁ hh hh_le]
                change (ρ (ρ.symm ⟨y.1, hh_le y.2⟩)).1 ∈ compSubgroup he hh
                rw [ρ.apply_symm_apply]; exact y.2⟩
              left_inv := fun w ↦ Subtype.ext (by
                change ρ.symm (ρ w.1) = w.1; rw [ρ.symm_apply_apply])
              right_inv := fun y ↦ Subtype.ext (by
                change (ρ (ρ.symm ⟨y.1, hh_le y.2⟩)).1 = y.1; rw [ρ.apply_symm_apply])
              map_add' := fun w₁ w₂ ↦ Subtype.ext (by
                change (ρ (w₁.1 + w₂.1)).1 = (ρ w₁.1).1 + (ρ w₂.1).1
                rw [map_add]; rfl) }
          rw [isGroupIsoIndex_def]
          refine ⟨(ψ.trans φ₂).trans χ, fun x ↦ ?_⟩
          rw [List.map_cons, List.map_cons, evalCode_cancelPrimePowListIndex_raw,
            cancelPrimePowListFun_cons]
          dsimp only
          have hg₁_eq : peelTailSubgroupIndex e g (a₀.val :: as'.map CompGroup.val) = g₁ := by
            dsimp only [g₁]; rw [List.map_cons]
          have hh₁_eq : peelTailSubgroupIndex e h (b₀.val :: bs'.map CompGroup.val) = h₁ := by
            dsimp only [h₁]; rw [List.map_cons]
          have hidx₁_eq : cancelPrimePowIndex e g₁ h₁ a₀.val b₀.val n₀ = idx₁ := by
            dsimp only [idx₁]
          have hg'_eq : mapSubgroupIndex e g₁ h₁ idx₁ g = g' := by dsimp only [g']
          have hstep1 : evalCode idx₁ x.1.val = Part.some (ψ x).1.val := by
            have h1 := hφ₁ ⟨x.1, hG_le x.2⟩
            have hρ := restrictGroupAddEquiv_val he hh₁ (ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩))
            change evalCode idx₁ x.1.val = Part.some (ρ.symm (φ₁ ⟨x.1, hG_le x.2⟩)).val
            rw [← hρ, ρ.apply_symm_apply]; exact h1
          conv_lhs => rw [hg₁_eq, hh₁_eq, hidx₁_eq, hstep1, Part.bind_some, hmap_as',
            Part.bind_some, ← hbs''_map, hg'_eq, ← evalCode_cancelPrimePowListIndex_raw,
            hφ₂ (ψ x)]
          exact congrArg Part.some (restrictGroupAddEquiv_val he hh₁ (φ₂ (ψ x)).1).symm

/-- `cancelPrimePowListIndex` computes an isomorphism `G ≃+ H` whenever `as, bs` form internal
direct-sum prime-power cyclic complements of `G` and `H` in `CompGroup he`. -/
theorem isGroupIsoIndex_cancelPrimePowListIndex {e g h : ℕ}
    (he : IsCompAbelianGroupIndex e) (hg : IsCompSubgroupIndex he g)
    (hh : IsCompSubgroupIndex he h) (as bs : List (CompGroup he)) (orders : List ℕ)
    (hlen_b : bs.length = as.length) (hlen_o : orders.length = as.length)
    (hIntA : IsInternalListTail as (compSubgroup he hg) ⊤)
    (hIntB : IsInternalListTail bs (compSubgroup he hh) ⊤)
    (hord : ∀ (i : ℕ) (hi : i < as.length), ∃ p k : ℕ, p.Prime ∧
      orders[i]'(hlen_o ▸ hi) = p ^ k ∧
      addOrderOf as[i] = p ^ k ∧
      addOrderOf (bs[i]'(hlen_b ▸ hi)) = p ^ k) :
    IsGroupIsoIndex he hg hh
      (cancelPrimePowListIndex e g h (as.map CompGroup.val) (bs.map CompGroup.val) orders) :=
  isGroupIsoIndex_cancelPrimePowListIndex_aux as.length he hg hh as bs orders
    rfl hlen_b hlen_o hIntA hIntB hord

end Papers.arxiv_2309_01844
