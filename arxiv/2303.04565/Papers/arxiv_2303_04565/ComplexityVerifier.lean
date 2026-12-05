module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2303_04565.ComplexityEncoding

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_04565.ComplexityBDEval
import Papers.arxiv_2303_04565.ComplexityBinaryArith
import Papers.arxiv_2303_04565.ComplexityScanners
import Papers.arxiv_2303_04565.ComplexityTranslations

/-!
# Polynomial-Time Binary Rational Witness Verifier for $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$

This module formalizes the non-deterministic polynomial-time verification algorithm for
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ satisfiability: given a formula $\alpha$, it converts
$\alpha$ to positive negation normal form $\Phi = \alpha^\neg$, guesses $M \le |\Phi| + 1$
truth-table states over the propositional variables of $\Phi$ together with $B$-bit binary
natural weights $w_0, \dots, w_{M-1}$ summing to
$q \le 2^{(M + |\Phi_{\mathrm{\L}_\triangle}| + 1)^2}$, evaluates the inner Belnap–Dunn modal
atoms on each state, and verifies
$\Phi_{\mathrm{\L}_\triangle}^{\mathrm{scaled}}(q, \mathrm{num}) = q$ in $B$-bit binary arithmetic.

## Main declarations

- `Papers.«arxiv-2303.04565».prLuk2SatLanguage_inNP`: $\mathrm{NP}$-membership of
  $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ satisfiability (`Computability.InNP`).

## Source correspondence

Formalizes the $\mathrm{NP}$-membership proof of Theorem 5 (`\label{theorem:npcompleteness}`,
`main.tex` lines 486–492).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

/-! ### Section 1: Right-to-Left Polish Evaluator for Inner Belnap–Dunn Atoms -/

private def witWorlds (L : List Bool) : ℕ := numTokens L + 1
private def witBitsWidth (L : List Bool) : ℕ :=
  (2 * numTokens L + 2) ^ 2 + (2 * numTokens L + 2)
private def witRequiredLen (L : List Bool) : ℕ :=
  witWorlds L * (2 * L.length) + witWorlds L * witBitsWidth L

/-! ### Section 2: World Weight Summation, `LukTriForm.evalScaledNat`, and `InNP` -/

private def wtBitsAt (L w : List Bool) (k : ℕ) : List Bool :=
  let B := witBitsWidth L
  let base := witWorlds L * (2 * L.length) + k * B
  (List.range B).map fun i ↦ w.getD (base + i) false

private lemma length_wtBitsAt (L w : List Bool) (k : ℕ) :
    (wtBitsAt L w k).length = witBitsWidth L := by simp [wtBitsAt]

private def sumWtStep (p : (((List Bool × List Bool) × (Bool × ℕ)) × ℕ) × List Bool) :
    List Bool :=
  let L := p.1.1.1.1; let w := p.1.1.1.2; let filterBD := p.1.1.2.1
  let bdStart := p.1.1.2.2; let k := p.1.2; let acc := p.2
  if !filterBD || evalBDInWitness L w k bdStart then
    binAdd acc (wtBitsAt L w k)
  else acc

private def sumWtBits (L w : List Bool) (filterBD : Bool) (bdStart : ℕ) : List Bool :=
  iterUnary sumWtStep (fun q ↦ natToBits (witBitsWidth q.1.1) 0) ((L, w), (filterBD, bdStart))
    (witWorlds L)

private lemma sumWtBits_spec (L w : List Bool) (filterBD : Bool) (bdStart : ℕ)
    (hsumLe : (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1)) < 2 ^ witBitsWidth L) :
    (sumWtBits L w filterBD bdStart).length = witBitsWidth L ∧
      bitsToNat (sumWtBits L w filterBD bdStart) =
        ∑ k : Fin (witWorlds L),
          if (!filterBD || evalBDInWitness L w k.1 bdStart) then bitsToNat (wtBitsAt L w k.1)
          else 0 := by
  let B := witBitsWidth L
  let f : ℕ → ℕ := fun k ↦
    if (!filterBD || evalBDInWitness L w k bdStart) then bitsToNat (wtBitsAt L w k) else 0
  have hpartLe : ∀ j ≤ witWorlds L, (∑ k ∈ Finset.range j, f k) < 2 ^ B := by
    intro j hj
    have h1 : (∑ k ∈ Finset.range j, f k) ≤ ∑ k ∈ Finset.range (witWorlds L), f k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hj)
    have h2 : (∑ k ∈ Finset.range (witWorlds L), f k) ≤
        ∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [f]; split_ifs <;> simp
    exact (h1.trans h2).trans_lt hsumLe
  have hinv : ∀ j ≤ witWorlds L,
      (iterUnary sumWtStep (fun q ↦ natToBits (witBitsWidth q.1.1) 0)
        ((L, w), (filterBD, bdStart)) j).length = B ∧
      bitsToNat (iterUnary sumWtStep (fun q ↦ natToBits (witBitsWidth q.1.1) 0)
        ((L, w), (filterBD, bdStart)) j) = ∑ k ∈ Finset.range j, f k := by
    intro j; induction j with
    | zero =>
      intro _; rw [iterUnary_zero]; refine ⟨length_natToBits B 0, ?_⟩
      rw [bitsToNat_natToBits]; simp
    | succ j ih =>
      intro hj
      obtain ⟨hlen, hval⟩ := ih (by omega)
      rw [iterUnary_succ, Finset.sum_range_succ]; dsimp only [sumWtStep]
      by_cases hcond : (!filterBD || evalBDInWitness L w j bdStart) = true
      · rw [hcond]
        have hlt : bitsToNat (iterUnary sumWtStep (fun q ↦ natToBits (witBitsWidth q.1.1) 0)
            ((L, w), (filterBD, bdStart)) j) + bitsToNat (wtBitsAt L w j) < 2 ^ B := by
          have hfin : (∑ k ∈ Finset.range j, f k) + f j < 2 ^ B := by
            rw [← Finset.sum_range_succ]; exact hpartLe (j + 1) hj
          have hfj : f j = bitsToNat (wtBitsAt L w j) := by dsimp only [f]; rw [hcond]; rfl
          omega
        obtain ⟨hlen2, hadd2⟩ := binAdd_spec _ (wtBitsAt L w j) hlen (length_wtBitsAt L w j)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_lt hlt)), Nat.add_zero, hval]
          at hadd2
        refine ⟨hlen2, ?_⟩
        dsimp only [f]; rw [hcond]; exact hadd2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        refine ⟨hlen, ?_⟩
        dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Nat.add_zero]; exact hval
  obtain ⟨hlen, hval⟩ := hinv (witWorlds L) le_rfl
  rw [← Fin.sum_univ_eq_sum_range] at hval
  exact ⟨hlen, hval⟩

private lemma computableInPolyTime_witBitsWidth :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit witBitsWidth := by
  have h2t2 := padd (pmul (pconst 2) computableInPolyTime_numTokens) (pconst 2)
  exact (padd (pmul h2t2 h2t2) h2t2).of_eq fun L ↦ by dsimp only [witBitsWidth]; ring

private lemma computableInPolyTime_sumWtBits :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        (encodeProdList encodeBool unaryUnit))
      (id : List Bool → List Bool) (fun q ↦ sumWtBits q.1.1 q.1.2 q.2.1 q.2.2) := by
  let enc := encodeProdList
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (encodeProdList encodeBool unaryUnit)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hL := pstepFst4 (id : List Bool → List Bool) (encodeProdList encodeBool unaryUnit) unaryUnit
  have hw := pstepSnd4 (id : List Bool → List Bool) (encodeProdList encodeBool unaryUnit) unaryUnit
  have hfb : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.2.1) :=
    pfst.comp (pfst.comp (psnd.comp pfst))
  have hbd : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.1.2.2) :=
    pfst.comp (pfst.comp (psnd.comp psnd))
  have hk : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hB : ComputableInPolyTime encStep unaryUnit (fun q ↦ witBitsWidth q.1.1.1.1) :=
    hL.comp computableInPolyTime_witBitsWidth
  have hM : ComputableInPolyTime encStep unaryUnit (fun q ↦ witWorlds q.1.1.1.1) :=
    padd (hL.comp computableInPolyTime_numTokens) (pconst 1)
  have hbase : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ witWorlds q.1.1.1.1 * (2 * q.1.1.1.1.length) +
        q.1.2 * witBitsWidth q.1.1.1.1) :=
    padd (pmul hM (pmul (pconst 2) (plen hL))) (pmul hk hB)
  have hwt : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ wtBitsAt q.1.1.1.1 q.1.1.1.2 q.1.2) :=
    pslice _ _ _ hw hbase hB
  have hev : ComputableInPolyTime encStep encodeBool
      (fun q ↦ evalBDInWitness q.1.1.1.1 q.1.1.1.2 q.1.2 q.1.1.2.2) :=
    (((hL.prodMk hw).prodMk (hk.prodMk hbd))).comp computableInPolyTime_evalBDInWitness
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) sumWtStep :=
    pite (por (pnot hfb) hev) ((psnd.prodMk hwt).comp computableInPolyTime_binAdd) psnd
  have hlenBound : ∀ (q : (List Bool × List Bool) × (Bool × ℕ)) (j : ℕ),
      j ≤ witWorlds q.1.1 →
      (iterUnary sumWtStep (fun q' ↦ natToBits (witBitsWidth q'.1.1) 0) q j).length ≤
        (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X + Polynomial.C 6).eval
          (enc q).length := by
    intro q j _
    have h1 : (iterUnary sumWtStep (fun q' ↦ natToBits (witBitsWidth q'.1.1) 0) q j).length =
        witBitsWidth q.1.1 := by
      induction j with
      | zero => rw [iterUnary_zero]; exact length_natToBits _ 0
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [sumWtStep]; split_ifs
        · exact (binAdd_spec _ (wtBitsAt q.1.1 q.1.2 j) (ih (by omega)) (length_wtBitsAt _ _ _)).1
        · exact ih (by omega)
    rw [h1]; dsimp only [witBitsWidth]
    have hnt : numTokens q.1.1 ≤ (enc q).length :=
      (numTokens_le_length q.1.1).trans (by simp [enc, length_encodeProdList]; omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq]
    nlinarith
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ natToBits (witBitsWidth q.1.1) 0) :=
    ((pfst.comp pfst).comp computableInPolyTime_witBitsWidth).comp
      computableInPolyTime_natToBits_zero
  have hMTop : ComputableInPolyTime enc unaryUnit (fun q ↦ witWorlds q.1.1) :=
    padd ((pfst.comp pfst).comp computableInPolyTime_numTokens) (pconst 1)
  exact hMTop.iterate_unary hinit hstep _ hlenBound

private def lukEvalStep (p : (((List Bool × List Bool) × List Bool) × ℕ) × List Bool) :
    List Bool :=
  let L := p.1.1.1.1; let w := p.1.1.1.2; let qBits := p.1.1.2; let j := p.1.2; let s := p.2
  let T := numTokens L; let B := witBitsWidth L
  let idx := T - 1 - j
  let mask := outerMask false L
  let x := (List.range B).map fun i ↦ s.getD i false
  if mask.getD idx false then
    let u := nthUnaryToken L idx
    if u = 0 then
      let d := bdTokenLen L (idx + 1)
      let rest := (List.range (s.length - d * B)).map fun i ↦ s.getD (d * B + i) false
      sumWtBits L w true (idx + 1) ++ rest
    else if u = 1 then
      let rest := (List.range (s.length - B)).map fun i ↦ s.getD (B + i) false
      binSub qBits x ++ rest
    else if u = 3 then
      let rest := (List.range (s.length - B)).map fun i ↦ s.getD (B + i) false
      (if binEq x qBits then qBits else natToBits B 0) ++ rest
    else if u = 4 then
      let y := (List.range B).map fun i ↦ s.getD (B + i) false
      let rest := (List.range (s.length - 2 * B)).map fun i ↦ s.getD (2 * B + i) false
      binMin qBits (binSub (binAdd qBits y) x) ++ rest
    else natToBits B 0 ++ s
  else natToBits B 0 ++ s

private def evalLukTriBits (L w qBits : List Bool) : List Bool :=
  let res := iterUnary lukEvalStep (fun _ ↦ []) ((L, w), qBits) (numTokens L)
  (List.range (witBitsWidth L)).map fun i ↦ res.getD i false

private lemma range_map_getD_append_left (xs ys : List Bool) {m : ℕ} (hm : xs.length = m) :
    (List.range m).map (fun i ↦ (xs ++ ys).getD i false) = xs := by
  subst hm; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private lemma range_map_getD_append_mid (xs ys zs : List Bool) {m : ℕ} (hm : xs.length = m)
    (hy : ys.length = m) :
    (List.range m).map (fun i ↦ (xs ++ ys ++ zs).getD (m + i) false) = ys := by
  subst hm; refine List.ext_getElem (by simp [hy]) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi; rw [← hy] at hi
  simp [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega : xs.length ≤ xs.length + i),
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private lemma length_prLuk2OuterMask_v :
    ∀ α : PrLuk2NatForm, (prLuk2OuterMask α).length = (prLuk2Tokens α).length
  | .prob _ => by simp [prLuk2OuterMask, prLuk2Tokens]
  | .sim α | .neg α | .tri α => by simp [prLuk2OuterMask, prLuk2Tokens, length_prLuk2OuterMask_v α]
  | .imp α α' => by
      simp [prLuk2OuterMask, prLuk2Tokens, length_prLuk2OuterMask_v α, length_prLuk2OuterMask_v α']

private lemma drop_append_of_length_eq {α : Type*} (xs ys : List α) {n : ℕ} (hn : xs.length = n) :
    (xs ++ ys).drop n = ys := by subst hn; exact List.drop_left

private lemma iterUnary_lukEvalStep_exact (L w qBits : List Bool) (q : ℕ)
    (hqLen : qBits.length = witBitsWidth L) (hqVal : bitsToNat qBits = q)
    (hsumEq : (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1)) = q)
    (hq2Lt : 2 * q < 2 ^ witBitsWidth L) :
    let numFn : BDForm ℕ → ℕ := fun φ ↦
      ∑ k : Fin (witWorlds L),
        if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then bitsToNat (wtBitsAt L w k.1) else 0
    ∀ (Φ : PrLuk2NatForm) (pre rest : List ℕ) (j : ℕ) (stk : List Bool)
      (initFn : (List Bool × List Bool) × List Bool → List Bool),
      Φ.IsNegFree →
      L = (pre ++ prLuk2Tokens Φ ++ rest).flatMap encodeUnaryNat →
      (∀ k < (prLuk2Tokens Φ).length,
        (outerMask false L).getD (pre.length + k) false = (prLuk2OuterMask Φ).getD k false) →
      numTokens L = pre.length + (prLuk2Tokens Φ).length + j →
      initFn ((L, w), qBits) = stk →
      ∃ outBits : List Bool,
        iterUnary (fun r ↦ lukEvalStep ((r.1.1, j + r.1.2), r.2)) initFn
          ((L, w), qBits) (prLuk2Tokens Φ).length = outBits ++ stk ∧
        outBits.length = witBitsWidth L ∧
        bitsToNat outBits = Φ.toLukTri.evalScaledNat q numFn
  | .prob φ, pre, rest, j, stk, initFn, _, hL, hmask, hT, hinit => by
      let B := witBitsWidth L
      have hnumLe : ∀ ψ : BDForm ℕ,
          (∑ k : Fin (witWorlds L),
            if (bdEvalPair L.length (wsOfWit L w k.1) ψ).1 then bitsToNat (wtBitsAt L w k.1)
            else 0) ≤ q := fun ψ ↦
        hsumEq ▸ Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
      have hsumLt : (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1)) < 2 ^ B := by
        dsimp only [B]; omega
      rw [prLuk2Tokens_prob, List.length_cons, iterUnary_add]
      have hinner : ∀ m ≤ (bdFormTokens φ).length,
          ∃ dummy : List Bool,
            iterUnary (fun r ↦ lukEvalStep ((r.1.1, j + r.1.2), r.2)) initFn
              ((L, w), qBits) m = dummy ++ stk ∧ dummy.length = m * B := by
        intro m; induction m with
        | zero => intro _; exact ⟨[], by rw [iterUnary_zero]; exact hinit, by simp⟩
        | succ m ihm =>
          intro hm
          obtain ⟨dummy, hst, hdlen⟩ := ihm (by omega)
          rw [iterUnary_succ, hst]; dsimp only [lukEvalStep]
          have hidx : numTokens L - 1 - (j + m) =
              pre.length + ((bdFormTokens φ).length - 1 - m + 1) := by
            simp at hT; omega
          have hmFalse : (outerMask false L).getD
              (pre.length + ((bdFormTokens φ).length - 1 - m + 1)) false = false := by
            rw [hmask _ (by simp; omega)]
            simp [List.getD_eq_getElem?_getD,
              show (bdFormTokens φ).length - 1 - m < (bdFormTokens φ).length by omega]
          rw [hidx, hmFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨natToBits B 0 ++ dummy, by dsimp only [B]; simp [List.append_assoc], ?_⟩
          rw [List.length_append, length_natToBits, hdlen, Nat.add_one_mul]; omega
      obtain ⟨dummy, hst, hdlen⟩ := hinner (bdFormTokens φ).length le_rfl
      rw [iterUnary_succ, iterUnary_zero, Nat.add_zero, hst]; dsimp only [lukEvalStep]
      have hidx : numTokens L - 1 - (j + (bdFormTokens φ).length) = pre.length := by
        simp at hT; omega
      have hmTrue : (outerMask false L).getD pre.length false = true := by
        simpa using hmask 0 (by simp)
      rw [hidx, hmTrue, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hL, nthUnaryToken_flatMap_encodeUnaryNat]
      have hget : (pre ++ prLuk2Tokens (.prob φ) ++ rest).getD pre.length 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hL' : ((pre ++ [0]) ++ bdFormTokens φ ++ rest).flatMap encodeUnaryNat = L := by
        simpa [prLuk2Tokens_prob, List.append_assoc] using hL.symm
      have hbd : bdTokenLen L (pre.length + 1) = (bdFormTokens φ).length := by
        have h1 := bdTokenLen_spec φ (pre ++ [0]) rest
        have hlen : (pre ++ [0]).length = pre.length + 1 := by simp
        rw [hlen] at h1; rwa [hL'] at h1
      dsimp only [B] at hdlen
      rw [← hL, hbd, drop_eq_range_map, drop_append_of_length_eq dummy stk hdlen]
      have hsum := sumWtBits_spec L w true (pre.length + 1) hsumLt
      refine ⟨sumWtBits L w true (pre.length + 1), rfl, hsum.1, ?_⟩
      rw [hsum.2]
      simp only [Bool.not_true, Bool.false_or, PrLuk2Form.toLukTri_prob,
        LukTriForm.evalScaledNat_var]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hev : evalBDInWitness L w k.1 (pre.length + 1) =
          (bdEvalPair L.length (wsOfWit L w k.1) φ).1 := by
        have h1 := evalBDInWitness_spec φ (pre ++ [0]) rest w k.1
        have hlen : (pre ++ [0]).length = pre.length + 1 := by simp
        rw [hlen] at h1; rwa [hL'] at h1
      rw [hev]
  | .sim Φ, pre, rest, j, stk, initFn, hnf, hL, hmask, hT, hinit => by
      let B := witBitsWidth L
      have hnumLe : ∀ ψ : BDForm ℕ,
          (∑ k : Fin (witWorlds L),
            if (bdEvalPair L.length (wsOfWit L w k.1) ψ).1 then bitsToNat (wtBitsAt L w k.1)
            else 0) ≤ q := fun ψ ↦
        hsumEq ▸ Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
      rw [prLuk2Tokens_sim, List.length_cons, iterUnary_add]
      have hmask' : ∀ k < (prLuk2Tokens Φ).length,
          (outerMask false L).getD ((pre ++ [1]).length + k) false =
            (prLuk2OuterMask Φ).getD k false := fun k hk ↦ by
        have h1 := hmask (k + 1) (by simp; omega)
        simp only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
        exact h1
      have hrec := iterUnary_lukEvalStep_exact L w qBits q hqLen hqVal hsumEq hq2Lt Φ
        (pre ++ [1]) rest j stk initFn hnf (by simpa [List.append_assoc] using hL) hmask'
        (by simp at hT ⊢; omega) hinit
      obtain ⟨out1, hst1, hlen1, hval1⟩ := hrec
      rw [iterUnary_succ, iterUnary_zero, Nat.add_zero, hst1]; dsimp only [lukEvalStep]
      have hidx : numTokens L - 1 - (j + (prLuk2Tokens Φ).length) = pre.length := by
        simp at hT; omega
      have hmTrue : (outerMask false L).getD pre.length false = true := by
        simpa using hmask 0 (by simp)
      rw [hidx, hmTrue, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hL, nthUnaryToken_flatMap_encodeUnaryNat]
      have hget : (pre ++ prLuk2Tokens (.sim Φ) ++ rest).getD pre.length 0 = 1 := by
        simp [List.getD_eq_getElem?_getD]
      simp only [hget, Nat.reduceEqDiff, ↓reduceIte, ← hL,
        range_map_getD_append_left out1 stk hlen1, drop_eq_range_map,
        drop_append_of_length_eq out1 stk hlen1]
      have hleSub : bitsToNat out1 ≤ bitsToNat qBits := by
        rw [hqVal, hval1]; exact LukTriForm.evalScaledNat_le hnumLe Φ.toLukTri
      obtain ⟨hlen2, hval2⟩ := binSub_spec qBits out1 hqLen hlen1 hleSub
      refine ⟨binSub qBits out1, rfl, hlen2, ?_⟩
      rw [hval2, hqVal, hval1, PrLuk2Form.toLukTri_sim, LukTriForm.evalScaledNat_sim, ← hL]
  | .neg _, _, _, _, _, _, hnf, _, _, _, _ => False.elim hnf
  | .tri Φ, pre, rest, j, stk, initFn, hnf, hL, hmask, hT, hinit => by
      let B := witBitsWidth L
      have hnumLe : ∀ ψ : BDForm ℕ,
          (∑ k : Fin (witWorlds L),
            if (bdEvalPair L.length (wsOfWit L w k.1) ψ).1 then bitsToNat (wtBitsAt L w k.1)
            else 0) ≤ q := fun ψ ↦
        hsumEq ▸ Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
      rw [prLuk2Tokens_tri, List.length_cons, iterUnary_add]
      have hmask' : ∀ k < (prLuk2Tokens Φ).length,
          (outerMask false L).getD ((pre ++ [3]).length + k) false =
            (prLuk2OuterMask Φ).getD k false := fun k hk ↦ by
        have h1 := hmask (k + 1) (by simp; omega)
        simp only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
        exact h1
      have hrec := iterUnary_lukEvalStep_exact L w qBits q hqLen hqVal hsumEq hq2Lt Φ
        (pre ++ [3]) rest j stk initFn hnf (by simpa [List.append_assoc] using hL) hmask'
        (by simp at hT ⊢; omega) hinit
      obtain ⟨out1, hst1, hlen1, hval1⟩ := hrec
      rw [iterUnary_succ, iterUnary_zero, Nat.add_zero, hst1]; dsimp only [lukEvalStep]
      have hidx : numTokens L - 1 - (j + (prLuk2Tokens Φ).length) = pre.length := by
        simp at hT; omega
      have hmTrue : (outerMask false L).getD pre.length false = true := by
        simpa using hmask 0 (by simp)
      rw [hidx, hmTrue, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hL, nthUnaryToken_flatMap_encodeUnaryNat]
      have hget : (pre ++ prLuk2Tokens (.tri Φ) ++ rest).getD pre.length 0 = 3 := by
        simp [List.getD_eq_getElem?_getD]
      simp only [hget, Nat.reduceEqDiff, ↓reduceIte, ← hL,
        range_map_getD_append_left out1 stk hlen1, drop_eq_range_map,
        drop_append_of_length_eq out1 stk hlen1,
        binEq_spec out1 qBits hlen1 hqLen, hval1, hqVal]
      rw [← hL]
      split_ifs with heq
      · rw [decide_eq_true_eq] at heq; simp [heq, hqLen, hqVal]
      · rw [decide_eq_true_eq] at heq
        refine ⟨natToBits B 0, rfl, length_natToBits B 0, ?_⟩
        rw [bitsToNat_natToBits, Nat.zero_mod, PrLuk2Form.toLukTri_tri,
          LukTriForm.evalScaledNat_tri, ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
  | .imp Φ Ψ, pre, rest, j, stk, initFn, ⟨hnf1, hnf2⟩, hL, hmask, hT, hinit => by
      let B := witBitsWidth L
      have hnumLe : ∀ ψ : BDForm ℕ,
          (∑ k : Fin (witWorlds L),
            if (bdEvalPair L.length (wsOfWit L w k.1) ψ).1 then bitsToNat (wtBitsAt L w k.1)
            else 0) ≤ q := fun ψ ↦
        hsumEq ▸ Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
      rw [prLuk2Tokens_imp, List.length_cons, List.length_append,
        show (prLuk2Tokens Φ).length + (prLuk2Tokens Ψ).length + 1 =
          ((prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length) + 1 by omega,
        iterUnary_add]
      have hmask2 : ∀ k < (prLuk2Tokens Ψ).length,
          (outerMask false L).getD ((pre ++ [4] ++ prLuk2Tokens Φ).length + k) false =
            (prLuk2OuterMask Ψ).getD k false := fun k hk ↦ by
        have h1 := hmask (1 + (prLuk2Tokens Φ).length + k) (by simp; omega)
        have hlenA : (prLuk2OuterMask Φ).length = (prLuk2Tokens Φ).length :=
          length_prLuk2OuterMask_v Φ
        have hidx1 : pre.length + (1 + (prLuk2Tokens Φ).length + k) =
            (pre ++ [4] ++ prLuk2Tokens Φ).length + k := by
          simp only [List.length_append, List.length_singleton]; omega
        have hidx2 : 1 + (prLuk2Tokens Φ).length + k = ((prLuk2Tokens Φ).length + k) + 1 := by
          omega
        rw [hidx1, hidx2] at h1
        simp only [prLuk2OuterMask_imp, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_append_right (by omega : (prLuk2OuterMask Φ).length ≤
            (prLuk2Tokens Φ).length + k), hlenA,
          show (prLuk2Tokens Φ).length + k - (prLuk2Tokens Φ).length = k by omega] at h1
        exact h1
      have hrec2 := iterUnary_lukEvalStep_exact L w qBits q hqLen hqVal hsumEq hq2Lt Ψ
        (pre ++ [4] ++ prLuk2Tokens Φ) rest j stk initFn hnf2
        (by simpa [List.append_assoc] using hL) hmask2 (by simp at hT ⊢; omega) hinit
      obtain ⟨out2, hst2, hlen2, hval2⟩ := hrec2
      have hmask1 : ∀ k < (prLuk2Tokens Φ).length,
          (outerMask false L).getD ((pre ++ [4]).length + k) false =
            (prLuk2OuterMask Φ).getD k false := fun k hk ↦ by
        have h1 := hmask (1 + k) (by simp; omega)
        have hlenA : (prLuk2OuterMask Φ).length = (prLuk2Tokens Φ).length :=
          length_prLuk2OuterMask_v Φ
        have hidx1 : pre.length + (1 + k) = (pre ++ [4]).length + k := by
          simp only [List.length_append, List.length_singleton]; omega
        have hidx2 : 1 + k = k + 1 := by omega
        rw [hidx1, hidx2] at h1
        simp only [prLuk2OuterMask_imp, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega : k < (prLuk2OuterMask Φ).length)] at h1
        exact h1
      have hrec1 := iterUnary_lukEvalStep_exact L w qBits q hqLen hqVal hsumEq hq2Lt Φ
        (pre ++ [4]) (prLuk2Tokens Ψ ++ rest) (j + (prLuk2Tokens Ψ).length) (out2 ++ stk)
        (fun y ↦ iterUnary (fun r ↦ lukEvalStep ((r.1.1, j + r.1.2), r.2)) initFn y
          (prLuk2Tokens Ψ).length) hnf1
        (by simpa [List.append_assoc] using hL) hmask1
        (by simp at hT ⊢; omega) hst2
      obtain ⟨out1, hst1, hlen1, hval1⟩ := hrec1
      have hst1' : iterUnary
          (fun p ↦ lukEvalStep
            ((((p.1.1, (prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length + p.1.2), p.2).1.1,
              j + ((p.1.1, (prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length + p.1.2), p.2).1.2),
            ((p.1.1, (prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length + p.1.2), p.2).2))
          (fun y ↦ iterUnary (fun r ↦ lukEvalStep ((r.1.1, j + r.1.2), r.2)) initFn y
            ((prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length))
          ((L, w), qBits) 1 =
          lukEvalStep
            ((((L, w), qBits), j + ((prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length)),
              out1 ++ (out2 ++ stk)) := by
        rw [iterUnary_succ, iterUnary_zero, iterUnary_add]
        have hfn : (fun p : (((List Bool × List Bool) × List Bool) × ℕ) × List Bool ↦ lukEvalStep
            ((((p.1.1, (prLuk2Tokens Ψ).length + p.1.2), p.2).1.1,
              j + ((p.1.1, (prLuk2Tokens Ψ).length + p.1.2), p.2).1.2),
            ((p.1.1, (prLuk2Tokens Ψ).length + p.1.2), p.2).2)) =
            (fun r ↦ lukEvalStep ((r.1.1, (j + (prLuk2Tokens Ψ).length) + r.1.2), r.2)) :=
          funext fun r ↦ by dsimp only; congr 2; congr 1; exact (Nat.add_assoc _ _ _).symm
        rw [hfn, hst1]; dsimp only; congr 2
      rw [hst1']; dsimp only [lukEvalStep]
      have hidx : numTokens L - 1 - (j + ((prLuk2Tokens Ψ).length + (prLuk2Tokens Φ).length)) =
          pre.length := by simp at hT; omega
      have hmTrue : (outerMask false L).getD pre.length false = true := by
        simpa using hmask 0 (by simp)
      rw [hidx, hmTrue, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hL, nthUnaryToken_flatMap_encodeUnaryNat]
      have hget : (pre ++ prLuk2Tokens (.imp Φ Ψ) ++ rest).getD pre.length 0 = 4 := by
        simp [List.getD_eq_getElem?_getD]
      simp only [hget, Nat.reduceEqDiff, ↓reduceIte, ← hL, drop_eq_range_map,
        show 2 * witBitsWidth L = witBitsWidth L + witBitsWidth L by omega]
      rw [range_map_getD_append_left out1 (out2 ++ stk) hlen1, ← List.append_assoc,
        range_map_getD_append_mid out1 out2 stk hlen1 hlen2,
        drop_append_of_length_eq (out1 ++ out2) stk (by simp [hlen1, hlen2])]
      have haddLt : bitsToNat qBits + bitsToNat out2 < 2 ^ witBitsWidth L := by
        have hle2 : bitsToNat out2 ≤ q := hval2 ▸ LukTriForm.evalScaledNat_le hnumLe Ψ.toLukTri
        omega
      obtain ⟨hlenAdd, hvalAdd⟩ := binAdd_spec qBits out2 hqLen hlen2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_lt haddLt)), Nat.add_zero]
        at hvalAdd
      have hleSub : bitsToNat out1 ≤ bitsToNat (binAdd qBits out2) := by
        have hle1 : bitsToNat out1 ≤ q := hval1 ▸ LukTriForm.evalScaledNat_le hnumLe Φ.toLukTri
        omega
      obtain ⟨hlenSub, hvalSub⟩ := binSub_spec (binAdd qBits out2) out1 hlenAdd hlen1 hleSub
      obtain ⟨hlenMin, hvalMin⟩ := binMin_spec qBits (binSub (binAdd qBits out2) out1) hqLen hlenSub
      refine ⟨binMin qBits (binSub (binAdd qBits out2) out1), rfl, hlenMin, ?_⟩
      rw [hvalMin, hvalSub, hvalAdd, hqVal, hval1, hval2, PrLuk2Form.toLukTri_imp,
        LukTriForm.evalScaledNat_imp, ← hL]

private lemma evalLukTriBits_spec (Φ : PrLuk2NatForm) (hnf : Φ.IsNegFree)
    (w qBits : List Bool) (q : ℕ)
    (hqLen : qBits.length = witBitsWidth (encodePrLuk2Form Φ)) (hqVal : bitsToNat qBits = q)
    (hsumEq : (∑ k : Fin (witWorlds (encodePrLuk2Form Φ)),
      bitsToNat (wtBitsAt (encodePrLuk2Form Φ) w k.1)) = q)
    (hq2Lt : 2 * q < 2 ^ witBitsWidth (encodePrLuk2Form Φ)) :
    let L := encodePrLuk2Form Φ
    let numFn : BDForm ℕ → ℕ := fun φ ↦
      ∑ k : Fin (witWorlds L),
        if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then bitsToNat (wtBitsAt L w k.1) else 0
    (evalLukTriBits L w qBits).length = witBitsWidth L ∧
      bitsToNat (evalLukTriBits L w qBits) = Φ.toLukTri.evalScaledNat q numFn := by
  let L := encodePrLuk2Form Φ
  have hT : numTokens L = (prLuk2Tokens Φ).length := numTokens_flatMap_encodeUnaryNat _
  have h1 := iterUnary_lukEvalStep_exact L w qBits q hqLen hqVal hsumEq hq2Lt Φ [] [] 0 []
    (fun _ ↦ []) hnf (by simp [L, encodePrLuk2Form_def])
    (fun k _ ↦ by dsimp only [L]; rw [outerMask_prLuk2_eq]; simp) (by simp [hT]) rfl
  obtain ⟨outBits, hst, hlen, hval⟩ := h1
  have hfn : (fun r : (((List Bool × List Bool) × List Bool) × ℕ) × List Bool ↦
      lukEvalStep ((r.1.1, 0 + r.1.2), r.2)) = lukEvalStep :=
    funext fun r ↦ by simp
  rw [hfn] at hst
  dsimp only [evalLukTriBits]
  rw [hT, hst, range_map_getD_append_left outBits [] hlen]
  exact ⟨hlen, hval⟩

private lemma computableInPolyTime_evalLukTriBits :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ evalLukTriBits q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hL := pstepFst4 (id : List Bool → List Bool) (id : List Bool → List Bool) unaryUnit
  have hw := pstepSnd4 (id : List Bool → List Bool) (id : List Bool → List Bool) unaryUnit
  have hqB : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hj : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hT : ComputableInPolyTime encStep unaryUnit (fun q ↦ numTokens q.1.1.1.1) :=
    hL.comp computableInPolyTime_numTokens
  have hB : ComputableInPolyTime encStep unaryUnit (fun q ↦ witBitsWidth q.1.1.1.1) :=
    hL.comp computableInPolyTime_witBitsWidth
  have hidx : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ numTokens q.1.1.1.1 - 1 - q.1.2) := psub (psub hT (pconst 1)) hj
  have hmask : ComputableInPolyTime encStep encodeBool
      (fun q ↦ (outerMask false q.1.1.1.1).getD (numTokens q.1.1.1.1 - 1 - q.1.2) false) :=
    pgetD (hL.comp (computableInPolyTime_outerMask false)) hidx
  have hu : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ nthUnaryToken q.1.1.1.1 (numTokens q.1.1.1.1 - 1 - q.1.2)) := ptok hL hidx
  have hStk : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.2) := psnd
  have hx := pslice _ _ _ hStk (pconst 0) hB
  have hy := pslice _ _ _ hStk hB hB
  have hzero : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ natToBits (witBitsWidth q.1.1.1.1) 0) :=
    hB.comp computableInPolyTime_natToBits_zero
  have hd : ComputableInPolyTime encStep unaryUnit
      (fun q ↦ bdTokenLen q.1.1.1.1 (numTokens q.1.1.1.1 - 1 - q.1.2 + 1)) :=
    (hL.prodMk (padd hidx (pconst 1))).comp computableInPolyTime_bdTokenLen
  have hrestD := pslice _ _ _ hStk (pmul hd hB) (psub (plen hStk) (pmul hd hB))
  have hrest1 := pslice _ _ _ hStk hB (psub (plen hStk) hB)
  have hrest2 := pslice _ _ _ hStk (pmul (pconst 2) hB) (psub (plen hStk) (pmul (pconst 2) hB))
  have hprob : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ sumWtBits q.1.1.1.1 q.1.1.1.2 true (numTokens q.1.1.1.1 - 1 - q.1.2 + 1)) :=
    (((hL.prodMk hw).prodMk ((pconst true).prodMk (padd hidx (pconst 1))))).comp
      computableInPolyTime_sumWtBits
  have hsub1 := (hqB.prodMk hx).comp computableInPolyTime_binSub
  have heqQ := pand ((hx.prodMk hqB).comp computableInPolyTime_binLe)
    ((hqB.prodMk hx).comp computableInPolyTime_binLe)
  have haddQ := (hqB.prodMk hy).comp computableInPolyTime_binAdd
  have hsubImp := (haddQ.prodMk hx).comp computableInPolyTime_binSub
  have hminImp := pite ((hqB.prodMk hsubImp).comp computableInPolyTime_binLe) hqB hsubImp
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) lukEvalStep :=
    (pite hmask
      (pite (peq hu (pconst 0)) (papp hprob hrestD)
        (pite (peq hu (pconst 1)) (papp hsub1 hrest1)
          (pite (peq hu (pconst 3)) (papp (pite heqQ hqB hzero) hrest1)
            (pite (peq hu (pconst 4)) (papp hminImp hrest2)
              (papp hzero psnd)))))
      (papp hzero psnd)).of_eq fun x ↦ by
        dsimp only [lukEvalStep]; simp [binEq_def, binMin_def]
  have hlenBound : ∀ (q : (List Bool × List Bool) × List Bool) (j : ℕ),
      j ≤ numTokens q.1.1 →
      (iterUnary lukEvalStep (fun _ ↦ []) q j).length ≤
        (Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 11 * Polynomial.X ^ 2 +
          Polynomial.C 6 * Polynomial.X).eval (enc q).length := by
    intro q j hj
    have hsumWtLen : ∀ (L w : List Bool) (fb : Bool) (bd : ℕ),
        (sumWtBits L w fb bd).length = witBitsWidth L := by
      intro L w fb bd; dsimp only [sumWtBits]
      have h1 : ∀ k : ℕ,
          (iterUnary sumWtStep (fun q' ↦ natToBits (witBitsWidth q'.1.1) 0)
            ((L, w), (fb, bd)) k).length = witBitsWidth L := by
        intro k; induction k with
        | zero => rw [iterUnary_zero]; exact length_natToBits _ 0
        | succ k ihk =>
          rw [iterUnary_succ]; dsimp only [sumWtStep]; split_ifs
          · rw [length_binAdd]; exact ihk
          · exact ihk
      exact h1 (witWorlds L)
    have h1 : (iterUnary lukEvalStep (fun _ ↦ []) q j).length ≤
        j * (witBitsWidth q.1.1 + q.2.length) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [lukEvalStep]; simp only [binMin_def]
        split_ifs <;>
          (simp only [List.length_append, List.length_map, List.length_range, hsumWtLen,
            length_binSub, length_binAdd, length_natToBits, Nat.add_one_mul]; omega)
    refine h1.trans ?_
    have hnt : numTokens q.1.1 ≤ (enc q).length :=
      (numTokens_le_length q.1.1).trans (by simp [enc, length_encodeProdList]; omega)
    have hq2Len : q.2.length ≤ (enc q).length := by simp [enc, length_encodeProdList]
    have hj' : j ≤ (enc q).length := hj.trans hnt
    have hB : witBitsWidth q.1.1 + q.2.length ≤
        4 * (enc q).length ^ 2 + 11 * (enc q).length + 6 := by
      dsimp only [witBitsWidth]; simp only [sq]; nlinarith
    have hmul : j * (witBitsWidth q.1.1 + q.2.length) ≤
        (enc q).length * (4 * (enc q).length ^ 2 + 11 * (enc q).length + 6) :=
      Nat.mul_le_mul hj' hB
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    nlinarith
  have hTTop : ComputableInPolyTime enc unaryUnit (fun q ↦ numTokens q.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_numTokens
  have hBTop : ComputableInPolyTime enc unaryUnit (fun q ↦ witBitsWidth q.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_witBitsWidth
  have hiter : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ iterUnary lukEvalStep (fun _ ↦ []) q (numTokens q.1.1)) :=
    hTTop.iterate_unary (pconst []) hstep _ hlenBound
  exact (pslice _ _ _ hiter (pconst 0) hBTop).of_eq fun q ↦ by
    dsimp only [evalLukTriBits]; simp only [Nat.zero_add]

private def maxQBits (L : List Bool) : List Bool :=
  List.replicate ((2 * numTokens L + 2) ^ 2) false ++ [true] ++
    List.replicate (2 * numTokens L + 1) false

private lemma length_maxQBits (L : List Bool) : (maxQBits L).length = witBitsWidth L := by
  simp [maxQBits, witBitsWidth]

private lemma bitsToNat_maxQBits (L : List Bool) :
    bitsToNat (maxQBits L) = 2 ^ ((2 * numTokens L + 2) ^ 2) := by
  let E := (2 * numTokens L + 2) ^ 2
  have h1 : maxQBits L = natToBits (E + 2) (2 ^ E) ++ natToBits (2 * numTokens L) 0 := by
    dsimp only [maxQBits, E]
    rw [natToBits_two_pow, natToBits_zero]
    have hrep : List.replicate (2 * numTokens L + 1) false =
        false :: List.replicate (2 * numTokens L) false := by
      rw [show 2 * numTokens L + 1 = (2 * numTokens L) + 1 by omega, List.replicate_succ]
    rw [hrep]; simp [List.append_assoc]
  rw [h1, bitsToNat_append, bitsToNat_natToBits, bitsToNat_natToBits, Nat.zero_mod, Nat.mul_zero,
    Nat.add_zero]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : E < E + 2))

private def verifyNNFWitness (p : List Bool × List Bool) : Bool :=
  let L := p.1; let w := p.2
  let M := witWorlds L; let B := witBitsWidth L
  let maxQ := maxQBits L
  let qBits := sumWtBits L w false 0
  let oneBits := natToBits B 1
  decide (w.length = witRequiredLen L) &&
    ((List.range M).all (fun k ↦ binLe (wtBitsAt L w k) maxQ)) &&
    binLe oneBits qBits &&
    binLe qBits maxQ &&
    binEq (evalLukTriBits L w qBits) qBits

private lemma computableInPolyTime_verifyNNFWitness :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool verifyNNFWitness := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hT : ComputableInPolyTime enc unaryUnit (fun p ↦ numTokens p.1) :=
    hL.comp computableInPolyTime_numTokens
  have hM : ComputableInPolyTime enc unaryUnit (fun p ↦ witWorlds p.1) := padd hT (pconst 1)
  have hB : ComputableInPolyTime enc unaryUnit (fun p ↦ witBitsWidth p.1) :=
    hL.comp computableInPolyTime_witBitsWidth
  have hreq : ComputableInPolyTime enc unaryUnit (fun p ↦ witRequiredLen p.1) :=
    padd (pmul hM (pmul (pconst 2) (plen hL))) (pmul hM hB)
  have h2t2 := padd (pmul (pconst 2) hT) (pconst 2)
  have hexp : ComputableInPolyTime enc unaryUnit (fun p ↦ (2 * numTokens p.1 + 2) ^ 2) :=
    (pmul h2t2 h2t2).of_eq fun p ↦ (sq _).symm
  have hmaxQ : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ maxQBits p.1) :=
    papp (papp ((hexp.prodMk (pconst false)).comp computableInPolyTime_list_replicate)
      (pconst [true]))
      (((padd (pmul (pconst 2) hT) (pconst 1)).prodMk (pconst false)).comp
        computableInPolyTime_list_replicate)
  have hqBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ sumWtBits p.1 p.2 false 0) :=
    (((hL.prodMk hw).prodMk ((pconst false).prodMk (pconst 0)))).comp
      computableInPolyTime_sumWtBits
  have honeBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ natToBits (witBitsWidth p.1) 1) :=
    pcons (pconst true) (((psub hB (pconst 1)).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate) |>.of_eq fun p ↦ by
        have hB1 : witBitsWidth p.1 = (witBitsWidth p.1 - 1) + 1 := by
          dsimp only [witBitsWidth]; omega
        rw [hB1, natToBits_one]; simp
  let encK := encodeProdList enc unaryUnit
  have hwK : ComputableInPolyTime encK (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp hw
  have hwtK : ComputableInPolyTime encK (id : List Bool → List Bool)
      (fun q ↦ wtBitsAt q.1.1 q.1.2 q.2) :=
    pslice _ _ _ hwK
      (padd (pmul (pfst.comp hM) (pmul (pconst 2) (plen (pfst.comp hL))))
        (pmul psnd (pfst.comp hB))) (pfst.comp hB)
  have hallWt : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (witWorlds p.1)).all fun k ↦
        binLe (wtBitsAt p.1 p.2 k) (maxQBits p.1)) :=
    (hM.forall_lt ((hwtK.prodMk (pfst.comp hmaxQ)).comp computableInPolyTime_binLe)).of_eq
      fun p ↦ by simp
  have hlenOk : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide (p.2.length = witRequiredLen p.1)) :=
    peq (plen hw) hreq
  have heval : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ evalLukTriBits p.1 p.2 (sumWtBits p.1 p.2 false 0)) :=
    (((hL.prodMk hw).prodMk hqBits)).comp computableInPolyTime_evalLukTriBits
  have heqEval : ComputableInPolyTime enc encodeBool
      (fun p ↦ binEq (evalLukTriBits p.1 p.2 (sumWtBits p.1 p.2 false 0))
        (sumWtBits p.1 p.2 false 0)) :=
    pand ((heval.prodMk hqBits).comp computableInPolyTime_binLe)
      ((hqBits.prodMk heval).comp computableInPolyTime_binLe)
  have hres := pand
    (pand
      (pand hlenOk hallWt)
      (pand ((honeBits.prodMk hqBits).comp computableInPolyTime_binLe)
        ((hqBits.prodMk hmaxQ).comp computableInPolyTime_binLe)))
    heqEval
  dsimp only [enc] at hres
  exact hres.of_eq fun p ↦ by simp [verifyNNFWitness, binEq_def, Bool.and_assoc]

private lemma succ_le_two_pow_two_mul_succ (n : ℕ) : n + 1 ≤ 2 ^ (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; omega

private lemma sum_wt_lt_two_pow_of_all_le (L w : List Bool)
    (hall : ∀ k < witWorlds L, bitsToNat (wtBitsAt L w k) ≤ 2 ^ ((2 * numTokens L + 2) ^ 2)) :
    (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1)) < 2 ^ witBitsWidth L := by
  let T := numTokens L; let E := (2 * T + 2) ^ 2
  have hsum : (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1)) ≤ (T + 1) * 2 ^ E := by
    calc (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1))
        ≤ ∑ _ : Fin (witWorlds L), 2 ^ E := Finset.sum_le_sum fun k _ ↦ hall k.1 k.2
      _ = (T + 1) * 2 ^ E := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hmul := Nat.mul_le_mul_right (2 ^ E) (succ_le_two_pow_two_mul_succ T)
  calc (∑ k : Fin (witWorlds L), bitsToNat (wtBitsAt L w k.1))
      ≤ 2 ^ (2 * T + 1) * 2 ^ E := hsum.trans hmul
    _ = 2 ^ (2 * T + 1 + E) := (pow_add 2 _ _).symm
    _ < 2 ^ (E + (2 * T + 2)) := Nat.pow_lt_pow_right (by decide) (by omega)

private lemma length_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
      rw [hf x (List.mem_cons_self ..), ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)]; omega

private lemma getD_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = c) (k i : ℕ) (hk : k < xs.length) (hi : i < c) (d : β) :
    (xs.flatMap f).getD (k * c + i) d = (f xs[k]).getD i d := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
      cases k with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem?_append_left ((hf x (List.mem_cons_self ..)).symm ▸ hi)]
      | succ k =>
          have hlen := hf x (List.mem_cons_self ..)
          rw [List.getElem?_append_right (by rw [hlen, Nat.add_one_mul]; omega), hlen,
            show (k + 1) * c + i - c = k * c + i by rw [Nat.add_one_mul]; omega]
          exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) k (Nat.lt_of_succ_lt_succ hk)

private lemma length_flatMap_le_mul {α β : Type*} (xs : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
      have h1 := hf x (List.mem_cons_self ..)
      have h2 := ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy); omega

private lemma length_encodePrLuk2Form_posNNF_le (α : PrLuk2NatForm) :
    (encodePrLuk2Form α.posNNF).length ≤
      (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 36 * Polynomial.X).eval
        (encodePrLuk2Form α).length := by
  let rec hSize : ∀ ψ : PrLuk2NatForm, ψ.posNNF.size ≤ 3 * ψ.size ∧ ψ.negNNF.size ≤ 3 * ψ.size
    | .prob _ => ⟨by simp, by simp⟩
    | .sim ψ => by
        obtain ⟨h1, h2⟩ := hSize ψ
        exact ⟨by simp; omega, by simp; omega⟩
    | .neg ψ => by
        obtain ⟨h1, h2⟩ := hSize ψ
        exact ⟨by simp; omega, by simp; omega⟩
    | .tri ψ => by
        obtain ⟨h1, h2⟩ := hSize ψ
        exact ⟨by simp; omega, by simp; omega⟩
    | .imp ψ₁ ψ₂ => by
        obtain ⟨h1, h2⟩ := hSize ψ₁; obtain ⟨h3, h4⟩ := hSize ψ₂
        exact ⟨by simp; omega, by simp; omega⟩
  let rec hVar : ∀ (ψ : PrLuk2NatForm) (x : ℕ),
      (x ∈ ψ.posNNF.varSet → x ∈ ψ.varSet) ∧ (x ∈ ψ.negNNF.varSet → x ∈ ψ.varSet)
    | .prob _, _ => ⟨id, id⟩
    | .sim ψ, x => hVar ψ x
    | .neg ψ, x => (hVar ψ x).symm
    | .tri ψ, x => hVar ψ x
    | .imp ψ₁ ψ₂, x => by
        obtain ⟨h1, h2⟩ := hVar ψ₁ x; obtain ⟨h3, h4⟩ := hVar ψ₂ x
        simp only [PrLuk2Form.posNNF_imp, PrLuk2Form.negNNF_imp, PrLuk2Form.varSet_imp,
          PrLuk2Form.varSet_sim, Set.mem_union]
        exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl (h1 hx)) (fun hx ↦ Or.inr (h3 hx)),
          fun h ↦ h.elim (fun hx ↦ Or.inr (h4 hx)) (fun hx ↦ Or.inl (h2 hx))⟩
  let rec hBD : ∀ φ : BDForm ℕ,
      (bdFormTokens φ).length ≤ 2 * φ.size ∧ ∀ t ∈ bdFormTokens φ, t ≤ 3 ∨ t ∈ φ.varSet
    | .var p => ⟨by simp, fun t ht ↦ by
        simp only [bdFormTokens_var, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (by simp)⟩
    | .neg φ => by
        obtain ⟨h1, h2⟩ := hBD φ
        refine ⟨by simp; omega, fun t ht ↦ ?_⟩
        simp only [bdFormTokens_neg, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl (by decide)
        · exact h2 t ht
    | .conj φ ψ => by
        obtain ⟨h1, h2⟩ := hBD φ; obtain ⟨h3, h4⟩ := hBD ψ
        refine ⟨by simp; omega, fun t ht ↦ ?_⟩
        simp only [bdFormTokens_conj, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | ht | ht
        · exact Or.inl (by decide)
        · exact (h2 t ht).imp id fun hx ↦ Or.inl hx
        · exact (h4 t ht).imp id fun hx ↦ Or.inr hx
    | .disj φ ψ => by
        obtain ⟨h1, h2⟩ := hBD φ; obtain ⟨h3, h4⟩ := hBD ψ
        refine ⟨by simp; omega, fun t ht ↦ ?_⟩
        simp only [bdFormTokens_disj, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | ht | ht
        · exact Or.inl (by decide)
        · exact (h2 t ht).imp id fun hx ↦ Or.inl hx
        · exact (h4 t ht).imp id fun hx ↦ Or.inr hx
  let rec hPr : ∀ Φ : PrLuk2NatForm,
      (prLuk2Tokens Φ).length ≤ 2 * Φ.size ∧ ∀ t ∈ prLuk2Tokens Φ, t ≤ 4 ∨ t ∈ Φ.varSet
    | .prob φ => by
        obtain ⟨h1, h2⟩ := hBD φ
        refine ⟨by simp; omega, fun t ht ↦ ?_⟩
        simp only [prLuk2Tokens_prob, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl (by decide)
        · exact (h2 t ht).imp (fun h ↦ by omega) id
    | .sim Φ | .neg Φ | .tri Φ => by
        obtain ⟨h1, h2⟩ := hPr Φ
        refine ⟨by simp; omega, fun t ht ↦ ?_⟩
        simp only [prLuk2Tokens_sim, prLuk2Tokens_neg, prLuk2Tokens_tri, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl (by decide)
        · exact h2 t ht
    | .imp Φ Ψ => by
        obtain ⟨h1, h2⟩ := hPr Φ; obtain ⟨h3, h4⟩ := hPr Ψ
        refine ⟨by simp; omega, fun t ht ↦ ?_⟩
        simp only [prLuk2Tokens_imp, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | ht | ht
        · exact Or.inl (by decide)
        · exact (h2 t ht).imp id fun hx ↦ Or.inl hx
        · exact (h4 t ht).imp id fun hx ↦ Or.inr hx
  obtain ⟨hTokLen, hTokMem⟩ := hPr α.posNNF
  have hEach : ∀ t ∈ prLuk2Tokens α.posNNF,
      (encodeUnaryNat t).length ≤ (encodePrLuk2Form α).length + 6 := fun t ht ↦ by
    rw [length_encodeUnaryNat]
    rcases hTokMem t ht with hle | hv
    · omega
    · have hvLt := var_lt_length_encodePrLuk2Form ((hVar α t).1 hv)
      omega
  have h1 : (encodePrLuk2Form α.posNNF).length ≤
      (prLuk2Tokens α.posNNF).length * ((encodePrLuk2Form α).length + 6) :=
    length_flatMap_le_mul _ _ _ hEach
  have h2 : (prLuk2Tokens α.posNNF).length ≤ 6 * (encodePrLuk2Form α).length := by
    have hs1 := (hSize α).1
    have hs2 := size_le_length_encodePrLuk2Form α
    omega
  have h3 : (encodePrLuk2Form α.posNNF).length ≤
      (6 * (encodePrLuk2Form α).length) * ((encodePrLuk2Form α).length + 6) :=
    h1.trans (Nat.mul_le_mul_right _ h2)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq]
  nlinarith

/-- $\mathrm{NP}$-membership of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ satisfiability. -/
theorem prLuk2SatLanguage_inNP :
    Computability.InNP encodePrLuk2Form prLuk2SatLanguage := by
  let p_nnf : Polynomial ℕ := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 36 * Polynomial.X
  let p_wit : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 16 * Polynomial.X ^ 2 +
      Polynomial.C 18 * Polynomial.X + Polynomial.C 6
  let V : PrLuk2NatForm × List Bool → Bool := fun p ↦
    verifyNNFWitness (encodePrLuk2Form p.1.posNNF, p.2)
  have hPosBits : ComputableInPolyTime encodePrLuk2Form (id : List Bool → List Bool)
      (fun α ↦ encodePrLuk2Form α.posNNF) :=
    computableInPolyTime_posNNF.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hSnd : ComputableInPolyTime (encodeProdList encodePrLuk2Form (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := psnd
  have hV : ComputableInPolyTime (encodeProdList encodePrLuk2Form id) encodeBool V :=
    ((pfst.comp hPosBits).prodMk hSnd).comp computableInPolyTime_verifyNNFWitness
  rw [Computability.inNP_def]
  refine ⟨p_wit.comp p_nnf, V, hV, fun α ↦ ?_⟩
  let Φ := α.posNNF
  let L := encodePrLuk2Form Φ
  let T := numTokens L
  let M := witWorlds L
  let B := witBitsWidth L
  have hΦ_size_le : Φ.size + 1 ≤ M := by
    have h1 := prLuk2_size_le_length_tokens Φ
    have hT : T = (prLuk2Tokens Φ).length := numTokens_flatMap_encodeUnaryNat _
    dsimp only [M, witWorlds]; omega
  have hQ_exp_le : ((Φ.size + 1) + Φ.toLukTri.size + 1) ^ 2 ≤ (2 * T + 2) ^ 2 := by
    have h1 := prLuk2_size_le_length_tokens Φ
    have hT : T = (prLuk2Tokens Φ).length := numTokens_flatMap_encodeUnaryNat _
    have h2 : Φ.toLukTri.size ≤ Φ.size := by
      have hneg : ∀ ψ : PrLuk2NatForm, ψ.neg.toLukTri = ψ.toLukTri := fun _ ↦ rfl
      let rec aux : ∀ ψ : PrLuk2NatForm, ψ.toLukTri.size ≤ ψ.size
        | .prob _ => by simp
        | .sim ψ | .tri ψ => by have := aux ψ; simp; omega
        | .neg ψ => by have := aux ψ; rw [hneg]; exact this.trans (Nat.le_succ _)
        | .imp ψ₁ ψ₂ => by have := aux ψ₁; have := aux ψ₂; simp; omega
      exact aux Φ
    exact Nat.pow_le_pow_left (by omega) 2
  have hQ_pow_le :
      2 ^ (((Φ.size + 1) + Φ.toLukTri.size + 1) ^ 2) ≤ 2 ^ ((2 * T + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide) hQ_exp_le
  have hPosSat : α ∈ prLuk2SatLanguage ↔ PrLuk2Satisfiable Φ := by
    rw [mem_prLuk2SatLanguage_iff, prLuk2Satisfiable_def, prLuk2Satisfiable_def]
    exact ⟨fun ⟨W, hW, Mmod, h⟩ ↦ ⟨W, hW, Mmod, (Mmod.e1_posNNF α).trans h⟩,
      fun ⟨W, hW, Mmod, h⟩ ↦ ⟨W, hW, Mmod, (Mmod.e1_posNNF α).symm.trans h⟩⟩
  rw [hPosSat]
  have hwit := prLuk2Satisfiable_iff_exists_bounded_nat_witness Φ
    (PrLuk2Form.isNegFree_posNNF α) L.length (fun _ hp ↦ var_lt_length_encodePrLuk2Form hp)
  dsimp only at hwit
  rw [hwit]
  constructor
  · rintro ⟨ws₀, wt₀, hq0_pos, hq0_le, heval0⟩
    let ws : Fin M → Fin L.length → Bool × Bool := fun k i ↦
      if hk : k.1 < Φ.size + 1 then ws₀ ⟨k.1, hk⟩ i else (false, false)
    let wt : Fin M → ℕ := fun k ↦
      if hk : k.1 < Φ.size + 1 then (wt₀ ⟨k.1, hk⟩).1 else 0
    let wsEntry (k i : ℕ) : List Bool :=
      if hk : k < M then
        if hi : i < L.length then [(ws ⟨k, hk⟩ ⟨i, hi⟩).1, (ws ⟨k, hk⟩ ⟨i, hi⟩).2]
        else [false, false]
      else [false, false]
    let wsBlock : List Bool :=
      (List.range M).flatMap fun k ↦ (List.range L.length).flatMap (wsEntry k)
    let wtBlock : List Bool := (List.range M).flatMap fun k ↦
      if hk : k < M then natToBits B (wt ⟨k, hk⟩) else natToBits B 0
    let w : List Bool := wsBlock ++ wtBlock
    have hwsBlock_len : wsBlock.length = M * (2 * L.length) := by
      dsimp only [wsBlock]
      rw [length_flatMap_const (List.range M) _ (2 * L.length) fun k _ ↦ by
        rw [length_flatMap_const (List.range L.length) _ 2 fun i _ ↦ by
          dsimp only [wsEntry]; split_ifs <;> rfl, List.length_range]; ring, List.length_range]
    have hwtBlock_len : wtBlock.length = M * B := by
      dsimp only [wtBlock]
      rw [length_flatMap_const (List.range M) _ B fun k _ ↦ by
        split_ifs <;> exact length_natToBits B _, List.length_range]
    have hw_len : w.length = witRequiredLen L := by
      dsimp only [w, witRequiredLen]; rw [List.length_append, hwsBlock_len, hwtBlock_len]
    have hws_recover : ∀ (k : Fin M) (i : Fin L.length), wsOfWit L w k.1 i = ws k i := by
      intro k i; rw [wsOfWit_def]
      have h1 : w.getD (k.1 * (2 * L.length) + 2 * i.1) false =
          wsBlock.getD (k.1 * (2 * L.length) + 2 * i.1) false := by
        simp only [w, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hwsBlock_len]; nlinarith [k.2, i.2])]
      have h2 : w.getD (k.1 * (2 * L.length) + 2 * i.1 + 1) false =
          wsBlock.getD (k.1 * (2 * L.length) + 2 * i.1 + 1) false := by
        simp only [w, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hwsBlock_len]; nlinarith [k.2, i.2])]
      have hrowLen : ∀ k' ∈ List.range M,
          ((List.range L.length).flatMap (wsEntry k')).length = 2 * L.length := fun _ _ ↦ by
        rw [length_flatMap_const (List.range L.length) _ 2 fun _ _ ↦ by
          dsimp only [wsEntry]; split_ifs <;> rfl, List.length_range]; ring
      have hg1 := getD_flatMap_const (List.range M) (fun k' ↦ (List.range L.length).flatMap
        (wsEntry k')) (2 * L.length) hrowLen k.1 (2 * i.1) (by simp [k.2]) (by omega) false
      have hg2 := getD_flatMap_const (List.range M) (fun k' ↦ (List.range L.length).flatMap
        (wsEntry k')) (2 * L.length) hrowLen k.1 (2 * i.1 + 1) (by simp [k.2]) (by omega) false
      have hi1 := getD_flatMap_const (List.range L.length) (wsEntry k.1) 2
        (fun _ _ ↦ by dsimp only [wsEntry]; split_ifs <;> rfl) i.1 0 (by simp [i.2])
        (by decide) false
      have hi2 := getD_flatMap_const (List.range L.length) (wsEntry k.1) 2
        (fun _ _ ↦ by dsimp only [wsEntry]; split_ifs <;> rfl) i.1 1 (by simp [i.2])
        (by decide) false
      rw [← add_assoc] at hg2
      simp only [List.getElem_range] at hg1 hg2 hi1 hi2
      simp only [Nat.mul_comm _ 2, Nat.add_zero] at hi1; simp only [Nat.mul_comm _ 2] at hi2
      rw [h1, h2, hg1, hg2, hi1, hi2]; simp [wsEntry, k.2, i.2]
    have hwt_recover : ∀ k : Fin M, wtBitsAt L w k.1 = natToBits B (wt k) := by
      intro k; refine List.ext_getElem (by rw [length_wtBitsAt, length_natToBits]) fun i hi _ ↦ ?_
      rw [length_wtBitsAt] at hi; simp only [wtBitsAt, List.getElem_map, List.getElem_range]
      have h1 : w.getD (witWorlds L * (2 * L.length) + k.1 * B + i) false =
          wtBlock.getD (k.1 * B + i) false := by
        simp only [w, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hwsBlock_len]; dsimp only [M]; omega),
          hwsBlock_len, show witWorlds L * (2 * L.length) + k.1 * B + i -
            witWorlds L * (2 * L.length) = k.1 * B + i by omega]
      have hg := getD_flatMap_const (List.range M)
        (fun k' ↦ if hk : k' < M then natToBits B (wt ⟨k', hk⟩) else natToBits B 0)
        B (fun _ _ ↦ by split_ifs <;> exact length_natToBits B _) k.1 i (by simp [k.2]) hi false
      simp only [List.getElem_range] at hg
      rw [h1, hg, dite_eq_left k.2, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_natToBits]; exact hi)]; rfl
    have hwt_lt_2B : ∀ k : Fin M, wt k < 2 ^ B := fun k ↦ by
      have hle1 : wt k ≤ 2 ^ ((2 * T + 2) ^ 2) := by
        dsimp only [wt]; split_ifs with hk
        · exact (Nat.le_of_lt_succ (wt₀ ⟨k.1, hk⟩).2).trans hQ_pow_le
        · exact Nat.zero_le _
      exact hle1.trans_lt
        (Nat.pow_lt_pow_right (by decide) (by dsimp only [B, T, witBitsWidth]; omega))
    have hsum_wt_eq : (∑ k : Fin M, wt k) = ∑ k : Fin (Φ.size + 1), (wt₀ k).1 := by
      let emb : Fin (Φ.size + 1) ↪ Fin M := ⟨fun t ↦ ⟨t.1, t.2.trans_le hΦ_size_le⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
      let S : Finset (Fin M) := Finset.univ.map emb
      have hmem : ∀ k : Fin M, k ∈ S ↔ k.1 < Φ.size + 1 := fun k ↦ by
        simp only [S, Finset.mem_map, Finset.mem_univ, true_and, emb]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
      calc (∑ k : Fin M, wt k)
          = ∑ k ∈ S, wt k := (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
              have hnot : ¬ k.1 < Φ.size + 1 := (hmem k).not.mp hkS
              exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
        _ = ∑ t : Fin (Φ.size + 1), wt (emb t) := Finset.sum_map _ emb wt
        _ = ∑ t : Fin (Φ.size + 1), (wt₀ t).1 := Finset.sum_congr rfl fun t _ ↦ by
              dsimp only [wt, emb]; split_ifs with h
              · rfl
              · exact absurd t.2 h
    have hall_le : ∀ k < M, bitsToNat (wtBitsAt L w k) ≤ 2 ^ ((2 * T + 2) ^ 2) := by
      intro k hk
      rw [hwt_recover ⟨k, hk⟩, bitsToNat_natToBits, Nat.mod_eq_of_lt (hwt_lt_2B ⟨k, hk⟩)]
      dsimp only [wt]; split_ifs with hk0
      · exact (Nat.le_of_lt_succ (wt₀ ⟨k, hk0⟩).2).trans hQ_pow_le
      · exact Nat.zero_le _
    have hsumLt : (∑ k : Fin M, bitsToNat (wtBitsAt L w k.1)) < 2 ^ B :=
      sum_wt_lt_two_pow_of_all_le L w hall_le
    obtain ⟨hqLen, hqVal⟩ := sumWtBits_spec L w false 0 hsumLt
    have hqVal' : bitsToNat (sumWtBits L w false 0) = ∑ k : Fin (Φ.size + 1), (wt₀ k).1 := by
      rw [hqVal, ← hsum_wt_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hwt_recover k, bitsToNat_natToBits, Nat.mod_eq_of_lt (hwt_lt_2B k)]
    refine ⟨w, ?_, ?_⟩
    · rw [hw_len, Polynomial.eval_comp]
      have h1 : witRequiredLen L ≤ p_wit.eval L.length := by
        dsimp only [witRequiredLen, witWorlds, witBitsWidth, p_wit]
        have hnt : numTokens L ≤ L.length := numTokens_le_length L
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, sq]
        rw [show L.length ^ 3 = L.length * L.length * L.length by ring]
        have hm1 : (numTokens L + 1) * (2 * L.length) ≤ (L.length + 1) * (2 * L.length) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm2 : (numTokens L + 1) *
            ((2 * numTokens L + 2) * (2 * numTokens L + 2) + (2 * numTokens L + 2)) ≤
            (L.length + 1) * ((2 * L.length + 2) * (2 * L.length + 2) + (2 * L.length + 2)) :=
          Nat.mul_le_mul (by omega)
            (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega))
        linarith
      exact h1.trans (p_wit.monotone_eval_nat (length_encodePrLuk2Form_posNNF_le α))
    · dsimp only [V, verifyNNFWitness]
      have hc1 : decide (w.length = witRequiredLen L) = true := decide_eq_true hw_len
      have hc2 : (List.range M).all (fun k ↦ binLe (wtBitsAt L w k) (maxQBits L)) = true := by
        rw [List.all_eq_true]; intro k hk; rw [List.mem_range] at hk
        rw [binLe_spec _ _ (length_wtBitsAt L w k) (length_maxQBits L), bitsToNat_maxQBits]
        exact decide_eq_true (hall_le k hk)
      have honeLen : (natToBits B 1).length = B := length_natToBits B 1
      have honeVal : bitsToNat (natToBits B 1) = 1 := by
        rw [bitsToNat_natToBits, Nat.mod_eq_of_lt
          (Nat.one_lt_two_pow (by dsimp only [B, witBitsWidth]; omega))]
      have hc3 : binLe (natToBits B 1) (sumWtBits L w false 0) = true := by
        rw [binLe_spec _ _ honeLen hqLen, honeVal, hqVal']; exact decide_eq_true hq0_pos
      have hc4 : binLe (sumWtBits L w false 0) (maxQBits L) = true := by
        rw [binLe_spec _ _ hqLen (length_maxQBits L), hqVal', bitsToNat_maxQBits]
        exact decide_eq_true (hq0_le.trans hQ_pow_le)
      have hq2Lt : 2 * (∑ k : Fin (Φ.size + 1), (wt₀ k).1) < 2 ^ B := by
        have h1 : 2 * (∑ k : Fin (Φ.size + 1), (wt₀ k).1) ≤ 2 * 2 ^ ((2 * T + 2) ^ 2) :=
          Nat.mul_le_mul_left 2 (hq0_le.trans hQ_pow_le)
        rw [← pow_succ'] at h1
        exact h1.trans_lt
          (Nat.pow_lt_pow_right (by decide) (by dsimp only [B, T, witBitsWidth]; omega))
      have hsumEq : (∑ k : Fin M, bitsToNat (wtBitsAt L w k.1)) =
          ∑ k : Fin (Φ.size + 1), (wt₀ k).1 := by
        rw [← hsum_wt_eq]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hwt_recover k, bitsToNat_natToBits, Nat.mod_eq_of_lt (hwt_lt_2B k)]
      obtain ⟨hevLen, hevVal⟩ := evalLukTriBits_spec Φ (PrLuk2Form.isNegFree_posNNF α) w
        (sumWtBits L w false 0) (∑ k : Fin (Φ.size + 1), (wt₀ k).1) hqLen hqVal' hsumEq hq2Lt
      have hc5 :
          binEq (evalLukTriBits L w (sumWtBits L w false 0)) (sumWtBits L w false 0) = true := by
        rw [binEq_spec _ _ hevLen hqLen, hevVal, hqVal']; refine decide_eq_true ?_
        have hcongr : (fun φ : BDForm ℕ ↦ ∑ k : Fin M,
            if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then
              bitsToNat (wtBitsAt L w k.1) else 0) =
            (fun φ : BDForm ℕ ↦ ∑ k : Fin (Φ.size + 1),
            if (bdEvalPair L.length (ws₀ k) φ).1 then (wt₀ k).1 else 0) := by
          funext φ
          let emb : Fin (Φ.size + 1) ↪ Fin M := ⟨fun t ↦ ⟨t.1, t.2.trans_le hΦ_size_le⟩,
            fun ⦃_ _⦄ h ↦ Fin.ext (Fin.mk.inj h)⟩
          let S : Finset (Fin M) := Finset.univ.map emb
          have hmem : ∀ k : Fin M, k ∈ S ↔ k.1 < Φ.size + 1 := fun k ↦ by
            simp only [S, Finset.mem_map, Finset.mem_univ, true_and, emb]
            exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
          calc (∑ k : Fin M, if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then
                bitsToNat (wtBitsAt L w k.1) else 0)
              = ∑ k ∈ S, if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then
                  bitsToNat (wtBitsAt L w k.1) else 0 :=
                  (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
                    have hnot : ¬ k.1 < Φ.size + 1 := (hmem k).not.mp hkS
                    rw [hwt_recover k, bitsToNat_natToBits]; dsimp only [wt]
                    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]; simp).symm
            _ = ∑ t : Fin (Φ.size + 1), if (bdEvalPair L.length (wsOfWit L w (emb t).1) φ).1 then
                  bitsToNat (wtBitsAt L w (emb t).1) else 0 := Finset.sum_map _ emb _
            _ = ∑ t : Fin (Φ.size + 1),
                  if (bdEvalPair L.length (ws₀ t) φ).1 then (wt₀ t).1 else 0 := by
                  refine Finset.sum_congr rfl fun t _ ↦ ?_
                  have ht : (emb t).1 < Φ.size + 1 := t.2
                  have hwsEq : wsOfWit L w (emb t).1 = ws₀ t := by
                    funext i; rw [hws_recover (emb t) i]; dsimp only [ws]
                    rw [dite_eq_left ht]; rfl
                  rw [hwsEq, hwt_recover (emb t), bitsToNat_natToBits,
                    Nat.mod_eq_of_lt (hwt_lt_2B (emb t))]
                  refine if_congr Iff.rfl ?_ rfl
                  dsimp only [wt]; rw [dite_eq_left ht]; congr 2
        rw [hcongr]; exact heval0
      rw [hc1, hc2, hc3, hc4, hc5]; rfl
  · rintro ⟨w, _, hVtrue⟩
    dsimp only [V, verifyNNFWitness] at hVtrue
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hVtrue
    obtain ⟨⟨⟨⟨_, hall⟩, hqPosB⟩, hqMaxB⟩, hevEqB⟩ := hVtrue
    have hall_le : ∀ k < M, bitsToNat (wtBitsAt L w k) ≤ 2 ^ ((2 * T + 2) ^ 2) := fun k hk ↦ by
      have h1 := hall k hk
      rw [binLe_spec _ _ (length_wtBitsAt L w k) (length_maxQBits L), bitsToNat_maxQBits,
        decide_eq_true_eq] at h1; exact h1
    have hsumLt := sum_wt_lt_two_pow_of_all_le L w hall_le
    obtain ⟨hqLen, hqVal⟩ := sumWtBits_spec L w false 0 hsumLt
    have hqVal' : bitsToNat (sumWtBits L w false 0) =
        ∑ k : Fin M, bitsToNat (wtBitsAt L w k.1) := by
      rw [hqVal]; refine Finset.sum_congr rfl fun _ _ ↦ by simp
    set q := ∑ k : Fin M, bitsToNat (wtBitsAt L w k.1)
    have honeVal : bitsToNat (natToBits B 1) = 1 := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt
        (Nat.one_lt_two_pow (by dsimp only [B, witBitsWidth]; omega))]
    rw [binLe_spec _ _ (length_natToBits B 1) hqLen, honeVal, hqVal', decide_eq_true_eq] at hqPosB
    rw [binLe_spec _ _ hqLen (length_maxQBits L), hqVal', bitsToNat_maxQBits,
      decide_eq_true_eq] at hqMaxB
    have hq2Lt : 2 * q < 2 ^ B := by
      have h1 : 2 * q ≤ 2 * 2 ^ ((2 * T + 2) ^ 2) := Nat.mul_le_mul_left 2 hqMaxB
      rw [← pow_succ'] at h1
      exact h1.trans_lt
        (Nat.pow_lt_pow_right (by decide) (by dsimp only [B, T, witBitsWidth]; omega))
    obtain ⟨hevLen, hevVal⟩ := evalLukTriBits_spec Φ (PrLuk2Form.isNegFree_posNNF α) w
      (sumWtBits L w false 0) q hqLen hqVal' rfl hq2Lt
    rw [binEq_spec _ _ hevLen hqLen, hevVal, hqVal', decide_eq_true_eq] at hevEqB
    have hnumLe : ∀ φ : BDForm ℕ,
        (∑ k : Fin M, if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then
          bitsToNat (wtBitsAt L w k.1) else 0) ≤ q := fun _ ↦
      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
    have hevalReal : Φ.toLukTri.eval
        (fun φ ↦ ((∑ k : Fin M, if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then
          bitsToNat (wtBitsAt L w k.1) else 0 : ℕ) : ℝ) / (q : ℝ)) = 1 :=
      (LukTriForm.eval_div_eq_one_iff_evalScaledNat_eq hqPosB hnumLe Φ.toLukTri).mpr hevEqB
    let wReal : Fin M → ℝ := fun k ↦ (bitsToNat (wtBitsAt L w k.1) : ℝ) / (q : ℝ)
    have hqRealPos : (0 : ℝ) < q := Nat.cast_pos.mpr hqPosB
    have hwRealNN : ∀ k, 0 ≤ wReal k := fun _ ↦ div_nonneg (Nat.cast_nonneg _) hqRealPos.le
    have hwRealSum : ∑ k : Fin M, wReal k = 1 := by
      simp only [wReal, ← Finset.sum_div]
      rw [show (∑ k : Fin M, (bitsToNat (wtBitsAt L w k.1) : ℝ)) = (q : ℝ) by
        dsimp only [q]; push_cast; rfl, div_self hqRealPos.ne']
    have hevalReal' : Φ.toLukTri.eval (fun φ ↦ ∑ k : Fin M,
        if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then wReal k else 0) = 1 := by
      rw [← hevalReal]; congr 1; funext φ; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only [wReal]; split_ifs <;> simp
    have : Nonempty (Fin M) := ⟨⟨0, Nat.succ_pos _⟩⟩
    let M_bd : BDModel ℕ (Fin M) :=
      { valPos := fun p ↦
          {k | if hp : p < L.length then (wsOfWit L w k.1 ⟨p, hp⟩).1 = true else False}
        valNeg := fun p ↦
          {k | if hp : p < L.length then (wsOfWit L w k.1 ⟨p, hp⟩).2 = true else False} }
    have hsat_bd : ∀ (k : Fin M) (φ : BDForm ℕ),
        (M_bd.SatPos k φ ↔ (bdEvalPair L.length (wsOfWit L w k.1) φ).1 = true) ∧
        (M_bd.SatNeg k φ ↔ (bdEvalPair L.length (wsOfWit L w k.1) φ).2 = true) := by
      intro k φ; induction φ with
      | var p =>
          dsimp only [M_bd]
          by_cases hp : p < L.length <;> simp [hp]
      | neg φ ih => exact ih.symm
      | conj φ ψ ih1 ih2 => simp [BDModel.satPos_conj, BDModel.satNeg_conj, ih1, ih2]
      | disj φ ψ ih1 ih2 => simp [BDModel.satPos_disj, BDModel.satNeg_disj, ih1, ih2]
    let C := ClassicalBDProbModel.ofFinWeight M_bd wReal hwRealNN hwRealSum
    have hSatΦ : PrLuk2Satisfiable Φ := by
      refine ⟨Fin M, inferInstance, C.toBDPMProbModel.toPrLuk2Model, ?_⟩
      rw [BDPMProbModel.toPrLuk2Model_e1,
        C.toBDPMProbModel.eval₁_eq_toLukTri (PrLuk2Form.isNegFree_posNNF α)]
      have hprob_eq : (fun φ ↦ C.toBDPMProbModel.mu (C.toBDPMProbModel.extPos φ)) = fun φ ↦
          ∑ k : Fin M, if (bdEvalPair L.length (wsOfWit L w k.1) φ).1 then wReal k else 0 := by
        funext φ; classical
        rw [ClassicalBDProbModel.toBDPMProbModel_mu, ClassicalBDProbModel.ofFinWeight_prob,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : C.SatPos k φ ↔ (bdEvalPair L.length (wsOfWit L w k.1) φ).1 = true :=
          (hsat_bd k φ).1
        change (if C.SatPos k φ then wReal k else 0) = _
        by_cases h1 : (bdEvalPair L.length (wsOfWit L w k.1) φ).1 = true <;> simp [h1, hiff]
      rw [hprob_eq]; exact hevalReal'
    exact (prLuk2Satisfiable_iff_exists_bounded_nat_witness Φ (PrLuk2Form.isNegFree_posNNF α)
      L.length (fun _ hp ↦ var_lt_length_encodePrLuk2Form hp)).mp hSatΦ

end Papers.arxiv_2303_04565
