module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.FOeqCoding

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Decidability of `PartSynth(FO[~])` (Theorem 2 / `th:eq`)

Builds the finite bottom-up dynamic-programming solver `winTable` for `winPairAt`, combines it with
the cutoff bounds `envCutoff` and `sysCutoff` to obtain the complete decision procedure
`decidePartSynth`, proves primitive recursiveness via polymorphic `Primrec` combinators, and deduces
Theorem 2 (`th:eq`, `main.tex:635-638`) and its `FO^2[~]` corollary.

## Main results

* `theorem_partSynth_FOeq_decidable`: `ComputablePred (PartSynth IsFOeq)` (Theorem 2).
* `theorem_partSynth_FOtwoeq_decidable`: `ComputablePred (PartSynth IsFOtwoeq)`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Bottom-up DP for `winPairAt` and full decision procedure -/

private def winTableStep (aS aE : ℕ) (φ : RawFormula) (nS nE : ℕ)
    (prev : List (Bool × Bool)) : List (Bool × Bool) :=
  let B := φ.quantifierDepth
  let NS := (nS + 1) ^ ((B + 1) ^ aS)
  let NE := (nE + 1) ^ ((B + 1) ^ aE)
  (List.range (NS * NE)).map fun idx =>
    let cS := idx / NE
    let cE := idx % NE
    let sStr := (List.range NS).any fun cS' =>
      confTotalBool aS B nS cS' && decide (cS' ≠ cS) && reachCodeBool aS B nS cS cS' &&
        (prev[cS' * NE + cE]?.getD (false, false)).1
    let eSafe := (List.range NE).all fun cE' =>
      !(confTotalBool aE B nE cE' && decide (cE' ≠ cE) && reachCodeBool aE B nE cE cE') ||
        (prev[cS * NE + cE']?.getD (false, false)).2
    let w := isWinCodeBool aS aE φ nS nE cS cE
    (eSafe && (sStr || w), sStr || (eSafe && w))

private def winTable (aS aE : ℕ) (φ : RawFormula) (nS nE : ℕ) : ℕ → List (Bool × Bool)
  | 0 =>
    let B := φ.quantifierDepth
    let NS := (nS + 1) ^ ((B + 1) ^ aS)
    let NE := (nE + 1) ^ ((B + 1) ^ aE)
    (List.range (NS * NE)).map fun idx =>
      let w := isWinCodeBool aS aE φ nS nE (idx / NE) (idx % NE)
      (w, w)
  | k + 1 => winTableStep aS aE φ nS nE (winTable aS aE φ nS nE k)

private lemma winTable_length (aS aE : ℕ) (φ : RawFormula) (nS nE k : ℕ) :
    (winTable aS aE φ nS nE k).length =
      (nS + 1) ^ ((φ.quantifierDepth + 1) ^ aS) * (nE + 1) ^ ((φ.quantifierDepth + 1) ^ aE) := by
  cases k <;> simp [winTable, winTableStep]

private lemma winTable_spec {aS aE nS nE : ℕ} {φ : RawFormula} (hφ : IsFOeq aS aE φ) :
    ∀ k cS cE,
      (hcS : cS < (nS + 1) ^ ((φ.quantifierDepth + 1) ^ aS)) →
      (hcE : cE < (nE + 1) ^ ((φ.quantifierDepth + 1) ^ aE)) →
      totalPebbles (confOfNat aS φ.quantifierDepth nS cS) = nS →
      totalPebbles (confOfNat aE φ.quantifierDepth nE cE) = nE →
      let NE := (nE + 1) ^ ((φ.quantifierDepth + 1) ^ aE)
      let p := (winTable aS aE φ nS nE k)[cS * NE + cE]'(by
        rw [winTable_length]
        calc
          cS * NE + cE < cS * NE + NE := Nat.add_lt_add_left hcE _
          _ = (cS + 1) * NE := by ring
          _ ≤ _ * NE := Nat.mul_le_mul_right NE hcS)
      (p.1 = true ↔ (winPairAt (gameOfFormula aS aE φ) k
          (confOfNat aS φ.quantifierDepth nS cS) (confOfNat aE φ.quantifierDepth nE cE)).1) ∧
      (p.2 = true ↔ (winPairAt (gameOfFormula aS aE φ) k
          (confOfNat aS φ.quantifierDepth nS cS) (confOfNat aE φ.quantifierDepth nE cE)).2) := by
  set B := φ.quantifierDepth
  set G := gameOfFormula aS aE φ
  set NS := (nS + 1) ^ ((B + 1) ^ aS)
  set NE := (nE + 1) ^ ((B + 1) ^ aE)
  have hNE_pos : 0 < NE := Nat.pos_of_ne_zero (by positivity)
  have hidx_lt : ∀ cS < NS, ∀ cE < NE, cS * NE + cE < NS * NE := fun cS hcS cE hcE => by
    calc
      cS * NE + cE < cS * NE + NE := Nat.add_lt_add_left hcE _
      _ = (cS + 1) * NE := by ring
      _ ≤ NS * NE := Nat.mul_le_mul_right NE hcS
  intro k
  induction k with
  | zero =>
    intro cS cE hcS hcE _ _
    have hdiv : (cS * NE + cE) / NE = cS := by
      rw [Nat.mul_comm, Nat.mul_add_div hNE_pos, Nat.div_eq_of_lt hcE, add_zero]
    have hmod : (cS * NE + cE) % NE = cE := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcE]
    dsimp only [NE, B] at hdiv hmod
    simp only [winTable, List.getElem_map, List.getElem_range, hdiv, hmod,
      winPairAt_zero_fst, winPairAt_zero_snd, isWinCodeBool_eq_true_iff hφ, G, and_self]
  | succ k ih =>
    intro cS cE hcS hcE htotS htotE
    have hdiv : (cS * NE + cE) / NE = cS := by
      rw [Nat.mul_comm, Nat.mul_add_div hNE_pos, Nat.div_eq_of_lt hcE, add_zero]
    have hmod : (cS * NE + cE) % NE = cE := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcE]
    have hsStr_iff :
        ((List.range NS).any fun cS' =>
          confTotalBool aS B nS cS' && decide (cS' ≠ cS) && reachCodeBool aS B nS cS cS' &&
            ((winTable aS aE φ nS nE k)[cS' * NE + cE]?.getD (false, false)).1) = true ↔
        ∃ CS' : Conf aS B, Reach (confOfNat aS B nS cS) CS' ∧ CS' ≠ confOfNat aS B nS cS ∧
          (winPairAt G k CS' (confOfNat aE B nE cE)).1 := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨cS', hcS', ⟨⟨htot', hne⟩, hreach⟩, hwin⟩
        have htotS' := (confTotalBool_eq_true_iff aS B nS cS').mp htot'
        have hlt := hidx_lt cS' hcS' cE hcE
        have hlen : cS' * NE + cE < (winTable aS aE φ nS nE k).length := by
          rw [winTable_length]; exact hlt
        simp only [List.getElem?_eq_getElem hlen, Option.getD_some] at hwin
        refine ⟨confOfNat aS B nS cS', (reachCodeBool_eq_true_iff htotS).mp hreach, ?_,
          (ih cS' cE hcS' hcE htotS' htotE).1.mp hwin⟩
        intro heq
        apply hne
        refine eq_of_digitAt_eq hcS' hcS fun i hi => ?_
        have hloc := congrFun heq (locOfNat aS B i)
        simpa [confOfNat_apply, natOfLoc_locOfNat hi] using hloc
      · rintro ⟨CS', hR, hne, hwin⟩
        have htotS' : totalPebbles CS' = nS := hR.totalPebbles_eq.symm.trans htotS
        have hle' : ∀ l, CS' l ≤ nS := fun l => by
          have := Finset.single_le_sum (f := CS') (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          rw [sum_eq_totalPebbles, htotS'] at this; exact this
        let cS' := natOfConf nS CS'
        have hcS' : cS' < NS := natOfConf_lt hle'
        have hconf' : confOfNat aS B nS cS' = CS' := confOfNat_natOfConf hle'
        have hlt := hidx_lt cS' hcS' cE hcE
        have hlen : cS' * NE + cE < (winTable aS aE φ nS nE k).length := by
          rw [winTable_length]; exact hlt
        refine ⟨cS', hcS', ⟨⟨(confTotalBool_eq_true_iff aS B nS cS').mpr (hconf'.symm ▸ htotS'),
          fun heq => hne (by rw [← hconf', heq])⟩,
          (reachCodeBool_eq_true_iff htotS).mpr (hconf'.symm ▸ hR)⟩, ?_⟩
        simp only [List.getElem?_eq_getElem hlen, Option.getD_some]
        exact (ih cS' cE hcS' hcE (hconf'.symm ▸ htotS') htotE).1.mpr (hconf'.symm ▸ hwin)
    have heSafe_iff :
        ((List.range NE).all fun cE' =>
          !(confTotalBool aE B nE cE' && decide (cE' ≠ cE) && reachCodeBool aE B nE cE cE') ||
            ((winTable aS aE φ nS nE k)[cS * NE + cE']?.getD (false, false)).2) = true ↔
        ∀ CE' : Conf aE B, Reach (confOfNat aE B nE cE) CE' → CE' ≠ confOfNat aE B nE cE →
          (winPairAt G k (confOfNat aS B nS cS) CE').2 := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · intro hall CE' hR hne
        have htotE' : totalPebbles CE' = nE := hR.totalPebbles_eq.symm.trans htotE
        have hle' : ∀ l, CE' l ≤ nE := fun l => by
          have := Finset.single_le_sum (f := CE') (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          rw [sum_eq_totalPebbles, htotE'] at this; exact this
        let cE' := natOfConf nE CE'
        have hcE' : cE' < NE := natOfConf_lt hle'
        have hconf' : confOfNat aE B nE cE' = CE' := confOfNat_natOfConf hle'
        have hlt := hidx_lt cS hcS cE' hcE'
        have hlen : cS * NE + cE' < (winTable aS aE φ nS nE k).length := by
          rw [winTable_length]; exact hlt
        rcases hall cE' hcE' with ((hf | hf) | hf) | hwin
        · exact absurd ((confTotalBool_eq_true_iff aE B nE cE').mpr (hconf'.symm ▸ htotE'))
            (by rw [hf]; decide)
        · exact absurd (by intro heq; exact hne (by rw [← hconf', heq])) hf
        · exact absurd ((reachCodeBool_eq_true_iff htotE).mpr (hconf'.symm ▸ hR))
            (by rw [hf]; decide)
        · simp only [List.getElem?_eq_getElem hlen, Option.getD_some] at hwin
          rw [← hconf']
          exact (ih cS cE' hcS hcE' htotS (hconf'.symm ▸ htotE')).2.mp hwin
      · intro hall cE' hcE'
        by_cases htot' : confTotalBool aE B nE cE' = true
        · by_cases hne : cE' ≠ cE
          · by_cases hreach : reachCodeBool aE B nE cE cE' = true
            · right
              have htotE' := (confTotalBool_eq_true_iff aE B nE cE').mp htot'
              have hlt := hidx_lt cS hcS cE' hcE'
              have hlen : cS * NE + cE' < (winTable aS aE φ nS nE k).length := by
                rw [winTable_length]; exact hlt
              simp only [List.getElem?_eq_getElem hlen, Option.getD_some]
              refine (ih cS cE' hcS hcE' htotS htotE').2.mpr
                (hall _ ((reachCodeBool_eq_true_iff htotE).mp hreach) ?_)
              intro heq; apply hne
              refine eq_of_digitAt_eq hcE' hcE fun i hi => ?_
              have hloc := congrFun heq (locOfNat aE B i)
              simpa [confOfNat_apply, natOfLoc_locOfNat hi] using hloc
            · left; right; exact Bool.eq_false_iff.mpr hreach
          · left; left; right; exact hne
        · left; left; left; exact Bool.eq_false_iff.mpr htot'
    dsimp only [NS, NE, B, G] at hdiv hmod hsStr_iff heSafe_iff
    simp only [winTable, winTableStep, List.getElem_map, List.getElem_range, hdiv, hmod,
      winPairAt_succ_fst, winPairAt_succ_snd, Bool.and_eq_true, Bool.or_eq_true,
      hsStr_iff, heSafe_iff, isWinCodeBool_eq_true_iff hφ, G, and_self]

/-- Complete decision procedure for `PartSynth IsFOeq` (and `PartSynth IsFOtwoeq`). -/
private def decidePartSynth (allowTwoOnly : Bool) (inst : SynthInst) : Bool :=
  let aS := inst.1.1
  let aE := inst.1.2
  let φ := inst.2
  let varCap := if allowTwoOnly then some 2 else none
  checkFrag false false varCap aS aE φ &&
    let B := φ.quantifierDepth
    let nEmin := envCutoff aE B B
    let nSmin := sysCutoff aS aE B B nEmin
    (List.range (nSmin + 1)).any fun nS =>
      (List.range (nEmin + 1)).any fun nE =>
        let NE := (nE + 1) ^ ((B + 1) ^ aE)
        let gas := nS * (aS * B) + nE * (aE * B)
        ((winTable aS aE φ nS nE gas)[nS * NE + nE]?.getD (false, false)).1

private lemma decidePartSynth_eq_true_iff (allowTwoOnly : Bool) (inst : SynthInst) :
    decidePartSynth allowTwoOnly inst = true ↔
      PartSynth (if allowTwoOnly then IsFOtwoeq else IsFOeq) inst := by
  rcases inst with ⟨⟨aS, aE⟩, φ⟩
  unfold decidePartSynth
  rw [partSynth_iff, Bool.and_eq_true]
  have hfrag : checkFrag false false (if allowTwoOnly then some 2 else none) aS aE φ = true ↔
      (if allowTwoOnly then IsFOtwoeq else IsFOeq) aS aE φ := by
    cases allowTwoOnly <;> simp [isFOeq_iff, isFOtwoeq_iff]
  rw [hfrag]
  refine and_congr_right fun hF => ?_
  have hφ : IsFOeq aS aE φ := by
    cases allowTwoOnly
    · exact hF
    · exact hF.toFOeq
  set B := φ.quantifierDepth
  set G := gameOfFormula aS aE φ
  have hbound := vectorGame_exists_win_iff_bounded_of_le G (gameOfFormula_maxConst_le aS aE φ)
  have heq_win : (∃ nS nE : ℕ, HasPartWin aS aE nS nE φ) ↔
      ∃ nS ≤ sysCutoff aS aE B B (envCutoff aE B B),
        ∃ nE ≤ envCutoff aE B B, G.SystemWins nS nE := by
    trans (∃ nS nE : ℕ, G.SystemWins nS nE)
    · exact exists_congr fun nS => exists_congr fun nE => hasPartWin_iff_vectorGame_systemWins hφ
    · exact hbound
  rw [heq_win]
  simp only [List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  refine exists_congr fun nS => and_congr_right fun _ =>
    exists_congr fun nE => and_congr_right fun _ => ?_
  set NE := (nE + 1) ^ ((B + 1) ^ aE)
  have hcS : nS < (nS + 1) ^ ((B + 1) ^ aS) := init_code_lt aS B nS
  have hcE : nE < NE := init_code_lt aE B nE
  have hlen : nS * NE + nE < (winTable aS aE φ nS nE (nS * (aS * B) + nE * (aE * B))).length := by
    rw [winTable_length]
    calc
      nS * NE + nE < nS * NE + NE := Nat.add_lt_add_left hcE _
      _ = (nS + 1) * NE := by ring
      _ ≤ _ * NE := Nat.mul_le_mul_right NE hcS
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  have htotS : totalPebbles (confOfNat aS B nS nS) = nS := by
    rw [confOfNat_init, totalPebbles_initConf]
  have htotE : totalPebbles (confOfNat aE B nE nE) = nE := by
    rw [confOfNat_init, totalPebbles_initConf]
  rw [(winTable_spec hφ (nS * (aS * B) + nE * (aE * B)) nS nE hcS hcE htotS htotE).1,
    confOfNat_init, confOfNat_init, systemWins_iff_winSEturn]
  exact winSEturn_eq_of_le G (by rw [confPot_initConf, confPot_initConf])

/-! ### Polymorphic primitive-recursiveness combinators -/

private lemma primrec_min : Primrec₂ (min : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.fst Primrec.snd).to₂

private lemma primrec_digitAt {α : Type*} [Primcodable α] {fb fc fi : α → ℕ}
    (hb : Primrec fb) (hc : Primrec fc) (hi : Primrec fi) :
    Primrec fun a => digitAt (fb a) (fc a) (fi a) :=
  (Primrec.nat_mod.comp (Primrec.nat_div.comp hc (Primrec.nat_pow.comp hb hi)) hb).of_eq fun a =>
    (digitAt_eq (fb a) (fc a) (fi a)).symm

private lemma primrec_setDigit {α : Type*} [Primcodable α] {fb fc fi fv : α → ℕ}
    (hb : Primrec fb) (hc : Primrec fc) (hi : Primrec fi) (hv : Primrec fv) :
    Primrec fun a => setDigit (fb a) (fc a) (fi a) (fv a) := by
  have hpow := Primrec.nat_pow.comp hb hi
  have hd := primrec_digitAt hb hc hi
  exact (Primrec.nat_add.comp
    (Primrec.nat_sub.comp hc (Primrec.nat_mul.comp hd hpow))
    (Primrec.nat_mul.comp hv hpow)).of_eq fun a => (setDigit_eq (fb a) (fc a) (fi a) (fv a)).symm

private lemma primrec_locLeBool {α : Type*} [Primcodable α] {fd fB fl₁ fl₂ : α → ℕ}
    (hd : Primrec fd) (hB : Primrec fB) (hl₁ : Primrec fl₁) (hl₂ : Primrec fl₂) :
    Primrec fun a => locLeBool (fd a) (fB a) (fl₁ a) (fl₂ a) := by
  have hB1 : Primrec (fun p : α × ℕ => fB p.1 + 1) := Primrec.succ.comp (hB.comp Primrec.fst)
  have hd1 := primrec_digitAt hB1 (hl₁.comp Primrec.fst) Primrec.snd
  have hd2 := primrec_digitAt hB1 (hl₂.comp Primrec.fst) Primrec.snd
  exact (Primrec.list_all (Primrec.list_range.comp hd)
    (Primrec.nat_le.comp hd1 hd2).decide.to₂).of_eq fun a =>
      (locLeBool_eq (fd a) (fB a) (fl₁ a) (fl₂ a)).symm

private lemma primrec_confTotalBool {α : Type*} [Primcodable α] {fd fB fn fc : α → ℕ}
    (hd : Primrec fd) (hB : Primrec fB) (hn : Primrec fn) (hc : Primrec fc) :
    Primrec fun a => confTotalBool (fd a) (fB a) (fn a) (fc a) := by
  have hL := Primrec.nat_pow.comp (Primrec.succ.comp hB) hd
  have hmap : Primrec fun a =>
      (List.range ((fB a + 1) ^ fd a)).map fun l => digitAt (fn a + 1) (fc a) l :=
    Primrec.list_map (Primrec.list_range.comp hL)
      (primrec_digitAt (Primrec.succ.comp (hn.comp Primrec.fst))
        (hc.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.eq.comp (Primrec.list_sum hmap) hn).decide.of_eq fun a =>
    (confTotalBool_eq (fd a) (fB a) (fn a) (fc a)).symm

private lemma primrec_flowValidBool {α : Type*} [Primcodable α] {fd fB fn fc₁ fc₂ ffl : α → ℕ}
    (hd : Primrec fd) (hB : Primrec fB) (hn : Primrec fn) (hc₁ : Primrec fc₁)
    (hc₂ : Primrec fc₂) (hfl : Primrec ffl) :
    Primrec fun a => flowValidBool (fd a) (fB a) (fn a) (fc₁ a) (fc₂ a) (ffl a) := by
  have hL : Primrec fun a => (fB a + 1) ^ fd a := Primrec.nat_pow.comp (Primrec.succ.comp hB) hd
  have hR : Primrec fun a => List.range ((fB a + 1) ^ fd a) := Primrec.list_range.comp hL
  have hfst2 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hf_at : Primrec fun q : (α × ℕ) × ℕ =>
      digitAt (fn q.1.1 + 1) (ffl q.1.1) (q.1.2 * (fB q.1.1 + 1) ^ fd q.1.1 + q.2) :=
    primrec_digitAt (Primrec.succ.comp (hn.comp hfst2)) (hfl.comp hfst2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (hL.comp hfst2))
        Primrec.snd)
  have hc_supp : Primrec fun a =>
      (List.range ((fB a + 1) ^ fd a)).all fun l₁ =>
        (List.range ((fB a + 1) ^ fd a)).all fun l₂ =>
          !(decide (0 < digitAt (fn a + 1) (ffl a) (l₁ * (fB a + 1) ^ fd a + l₂))) ||
            locLeBool (fd a) (fB a) l₁ l₂ := by
    refine Primrec.list_all hR ?_
    change Primrec fun p : α × ℕ =>
      (List.range ((fB p.1 + 1) ^ fd p.1)).all fun l₂ =>
        !(decide (0 < digitAt (fn p.1 + 1) (ffl p.1) (p.2 * (fB p.1 + 1) ^ fd p.1 + l₂))) ||
          locLeBool (fd p.1) (fB p.1) p.2 l₂
    refine Primrec.list_all (hR.comp Primrec.fst) ?_
    exact (Primrec.or.comp
      (Primrec.not.comp (Primrec.nat_lt.comp (Primrec.const 0) hf_at).decide)
      (primrec_locLeBool (hd.comp hfst2) (hB.comp hfst2)
        (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  have hc_src : Primrec fun a =>
      (List.range ((fB a + 1) ^ fd a)).all fun l₁ =>
        decide (((List.range ((fB a + 1) ^ fd a)).map fun l₂ =>
          digitAt (fn a + 1) (ffl a) (l₁ * (fB a + 1) ^ fd a + l₂)).sum =
            digitAt (fn a + 1) (fc₁ a) l₁) := by
    refine Primrec.list_all hR ?_
    have hsum := Primrec.list_sum (Primrec.list_map (hR.comp Primrec.fst) hf_at.to₂)
    have hrhs := primrec_digitAt (Primrec.succ.comp (hn.comp Primrec.fst))
      (hc₁.comp Primrec.fst) Primrec.snd
    exact (Primrec.eq.comp hsum hrhs).decide.to₂
  have hc_dst : Primrec fun a =>
      (List.range ((fB a + 1) ^ fd a)).all fun l₂ =>
        decide (((List.range ((fB a + 1) ^ fd a)).map fun l₁ =>
          digitAt (fn a + 1) (ffl a) (l₁ * (fB a + 1) ^ fd a + l₂)).sum =
            digitAt (fn a + 1) (fc₂ a) l₂) := by
    refine Primrec.list_all hR ?_
    have hf_swap : Primrec fun q : (α × ℕ) × ℕ =>
        digitAt (fn q.1.1 + 1) (ffl q.1.1) (q.2 * (fB q.1.1 + 1) ^ fd q.1.1 + q.1.2) :=
      primrec_digitAt (Primrec.succ.comp (hn.comp hfst2)) (hfl.comp hfst2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (hL.comp hfst2))
          (Primrec.snd.comp Primrec.fst))
    have hsum := Primrec.list_sum (Primrec.list_map (hR.comp Primrec.fst) hf_swap.to₂)
    have hrhs := primrec_digitAt (Primrec.succ.comp (hn.comp Primrec.fst))
      (hc₂.comp Primrec.fst) Primrec.snd
    exact (Primrec.eq.comp hsum hrhs).decide.to₂
  exact (Primrec.and.comp (Primrec.and.comp hc_supp hc_src) hc_dst).of_eq fun a =>
    (flowValidBool_eq (fd a) (fB a) (fn a) (fc₁ a) (fc₂ a) (ffl a)).symm

private lemma primrec_reachCodeBool {α : Type*} [Primcodable α] {fd fB fn fc₁ fc₂ : α → ℕ}
    (hd : Primrec fd) (hB : Primrec fB) (hn : Primrec fn) (hc₁ : Primrec fc₁)
    (hc₂ : Primrec fc₂) :
    Primrec fun a => reachCodeBool (fd a) (fB a) (fn a) (fc₁ a) (fc₂ a) := by
  have hL := Primrec.nat_pow.comp (Primrec.succ.comp hB) hd
  have hlim := Primrec.nat_pow.comp (Primrec.succ.comp hn) (Primrec.nat_mul.comp hL hL)
  exact (Primrec.list_any (Primrec.list_range.comp hlim)
    (primrec_flowValidBool (hd.comp Primrec.fst) (hB.comp Primrec.fst) (hn.comp Primrec.fst)
      (hc₁.comp Primrec.fst) (hc₂.comp Primrec.fst) Primrec.snd).to₂).of_eq fun a =>
        (reachCodeBool_eq (fd a) (fB a) (fn a) (fc₁ a) (fc₂ a)).symm

private lemma primrec_procLocsCode {α : Type*} [Primcodable α] {fd fB fn fc : α → ℕ}
    (hd : Primrec fd) (hB : Primrec fB) (hn : Primrec fn) (hc : Primrec fc) :
    Primrec fun a => procLocsCode (fd a) (fB a) (fn a) (fc a) := by
  have hL := Primrec.nat_pow.comp (Primrec.succ.comp hB) hd
  have hcnt := primrec_min.comp (hB.comp Primrec.fst)
    (primrec_digitAt (Primrec.succ.comp (hn.comp Primrec.fst)) (hc.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_flatMap (Primrec.list_range.comp hL)
    (Primrec.list_replicate.comp hcnt Primrec.snd).to₂).of_eq fun a =>
      (procLocsCode_eq (fd a) (fB a) (fn a) (fc a)).symm

private lemma primrec_flatDom {α : Type*} [Primcodable α] {faS faE fB fnS fnE fcS fcE : α → ℕ}
    (haS : Primrec faS) (haE : Primrec faE) (hB : Primrec fB) (hnS : Primrec fnS)
    (hnE : Primrec fnE) (hcS : Primrec fcS) (hcE : Primrec fcE) :
    Primrec fun a => flatDom (faS a) (faE a) (fB a) (fnS a) (fnE a) (fcS a) (fcE a) := by
  have hpS := primrec_procLocsCode haS hB hnS hcS
  have hpE := primrec_procLocsCode haE hB hnE hcE
  have hmS := Primrec.list_length.comp hpS
  have hmE := Primrec.list_length.comp hpE
  have hfst2 : Primrec fun r : (α × ℕ) × ℕ => r.1.1 := Primrec.fst.comp Primrec.fst
  have hposS : Primrec fun a =>
      (List.range (procLocsCode (faS a) (fB a) (fnS a) (fcS a)).length).flatMap fun i =>
        (List.range (faS a)).flatMap fun act =>
          List.replicate
            (digitAt (fB a + 1) ((procLocsCode (faS a) (fB a) (fnS a) (fcS a))[i]?.getD 0) act)
            (DataWord.relActS act, i) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hmS) ?_
    change Primrec fun q : α × ℕ =>
      (List.range (faS q.1)).flatMap fun act =>
        List.replicate
          (digitAt (fB q.1 + 1)
            ((procLocsCode (faS q.1) (fB q.1) (fnS q.1) (fcS q.1))[q.2]?.getD 0) act)
          (DataWord.relActS act, q.2)
    have hl : Primrec fun q : α × ℕ =>
        (procLocsCode (faS q.1) (fB q.1) (fnS q.1) (fcS q.1))[q.2]?.getD 0 :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (hpS.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
    refine Primrec.list_flatMap (Primrec.list_range.comp (haS.comp Primrec.fst)) ?_
    have hcnt := primrec_digitAt (Primrec.succ.comp (hB.comp hfst2)) (hl.comp Primrec.fst)
      Primrec.snd
    have htag := Primrec.pair
      ((Primrec.nat_add.comp (Primrec.const 6)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).of_eq fun r : (α × ℕ) × ℕ =>
          (DataWord.relActS_eq r.2).symm)
      (Primrec.snd.comp Primrec.fst)
    exact (Primrec.list_replicate.comp hcnt htag).to₂
  have hposE : Primrec fun a =>
      (List.range (procLocsCode (faE a) (fB a) (fnE a) (fcE a)).length).flatMap fun i =>
        (List.range (faE a)).flatMap fun act =>
          List.replicate
            (digitAt (fB a + 1) ((procLocsCode (faE a) (fB a) (fnE a) (fcE a))[i]?.getD 0) act)
            (DataWord.relActE act, (procLocsCode (faS a) (fB a) (fnS a) (fcS a)).length + i) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hmE) ?_
    change Primrec fun q : α × ℕ =>
      (List.range (faE q.1)).flatMap fun act =>
        List.replicate
          (digitAt (fB q.1 + 1)
            ((procLocsCode (faE q.1) (fB q.1) (fnE q.1) (fcE q.1))[q.2]?.getD 0) act)
          (DataWord.relActE act,
            (procLocsCode (faS q.1) (fB q.1) (fnS q.1) (fcS q.1)).length + q.2)
    have hl : Primrec fun q : α × ℕ =>
        (procLocsCode (faE q.1) (fB q.1) (fnE q.1) (fcE q.1))[q.2]?.getD 0 :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (hpE.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
    refine Primrec.list_flatMap (Primrec.list_range.comp (haE.comp Primrec.fst)) ?_
    have hcnt := primrec_digitAt (Primrec.succ.comp (hB.comp hfst2)) (hl.comp Primrec.fst)
      Primrec.snd
    have htag := Primrec.pair
      ((Primrec.nat_add.comp (Primrec.const 7)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).of_eq fun r : (α × ℕ) × ℕ =>
          (DataWord.relActE_eq r.2).symm)
      (Primrec.nat_add.comp (hmS.comp hfst2) (Primrec.snd.comp Primrec.fst))
    exact (Primrec.list_replicate.comp hcnt htag).to₂
  have hprS : Primrec fun a =>
      (List.range (procLocsCode (faS a) (fB a) (fnS a) (fcS a)).length).map fun i =>
        (DataWord.relProcS, i) :=
    Primrec.list_map (Primrec.list_range.comp hmS)
      (Primrec.pair (Primrec.const DataWord.relProcS) Primrec.snd).to₂
  have hprE : Primrec fun a =>
      (List.range (procLocsCode (faE a) (fB a) (fnE a) (fcE a)).length).map fun i =>
        (DataWord.relProcE, (procLocsCode (faS a) (fB a) (fnS a) (fcS a)).length + i) :=
    Primrec.list_map (Primrec.list_range.comp hmE)
      (Primrec.pair (Primrec.const DataWord.relProcE)
        (Primrec.nat_add.comp (hmS.comp Primrec.fst) Primrec.snd)).to₂
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hposS hposE) hprS) hprE).of_eq fun a =>
      (flatDom_eq (faS a) (faE a) (fB a) (fnS a) (fnE a) (fcS a) (fcE a)).symm

private lemma primrec_flatRelBool {α : Type*} [Primcodable α]
    {fdom : α → List (ℕ × ℕ)} {fM fenc fr : α → ℕ} {fargs : α → List ℕ}
    (hdom : Primrec fdom) (hM : Primrec fM) (henc : Primrec fenc) (hr : Primrec fr)
    (hargs : Primrec fargs) :
    Primrec fun a => flatRelBool (fdom a) (fM a) (fenc a) (fr a) (fargs a) := by
  have hD1 := Primrec.succ.comp (Primrec.list_length.comp hdom)
  have hlen := Primrec.list_length.comp hargs
  have hx := Primrec.option_getD.comp (Primrec.list_getElem?.comp hargs (Primrec.const 0))
    (Primrec.const 0)
  have hy := Primrec.option_getD.comp (Primrec.list_getElem?.comp hargs (Primrec.const 1))
    (Primrec.const 0)
  have hvx := primrec_digitAt hD1 henc hx
  have hvy := primrec_digitAt hD1 henc hy
  have h1 : Primrec fun a =>
      if (fargs a)[0]?.getD 0 < fM a then
        let v := digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0)
        if v = 0 then false
        else match (fdom a)[v - 1]? with
          | some (tag, _) => decide (tag = fr a)
          | none => false
      else false := by
    refine Primrec.ite (Primrec.nat_lt.comp hx hM) ?_ (Primrec.const false)
    refine Primrec.ite (Primrec.eq.comp hvx (Primrec.const 0)) (Primrec.const false) ?_
    refine (Primrec.option_casesOn
      (Primrec.list_getElem?.comp hdom (Primrec.nat_sub.comp hvx (Primrec.const 1)))
      (Primrec.const false)
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (hr.comp Primrec.fst)).decide.to₂).of_eq
      fun a => by
        cases (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0) - 1]? <;> rfl
  have h2 : Primrec fun a =>
      if (fr a = DataWord.relSim && (fargs a)[0]?.getD 0 < fM a &&
          (fargs a)[1]?.getD 0 < fM a) then
        let vx := digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0)
        let vy := digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[1]?.getD 0)
        if vx = 0 || vy = 0 then false
        else match (fdom a)[vx - 1]?, (fdom a)[vy - 1]? with
          | some (_, px), some (_, py) => decide (px = py)
          | _, _ => false
      else false := by
    have hcond : PrimrecPred fun a =>
        (fr a = DataWord.relSim && (fargs a)[0]?.getD 0 < fM a &&
          (fargs a)[1]?.getD 0 < fM a) = true :=
      Primrec.eq.comp
        (Primrec.and.comp
          (Primrec.and.comp (Primrec.eq.comp hr (Primrec.const DataWord.relSim)).decide
            (Primrec.nat_lt.comp hx hM).decide)
          (Primrec.nat_lt.comp hy hM).decide)
        (Primrec.const true)
    have hz : PrimrecPred fun a =>
        ((digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0) = 0) ||
         (digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[1]?.getD 0) = 0)) = true :=
      Primrec.eq.comp
        (Primrec.or.comp (Primrec.eq.comp hvx (Primrec.const 0)).decide
          (Primrec.eq.comp hvy (Primrec.const 0)).decide)
        (Primrec.const true)
    have hmatch : Primrec fun a =>
        match (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0) - 1]?,
          (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[1]?.getD 0) - 1]? with
        | some (_, px), some (_, py) => decide (px = py)
        | _, _ => false := by
      refine (Primrec.option_casesOn
        (Primrec.list_getElem?.comp hdom (Primrec.nat_sub.comp hvx (Primrec.const 1)))
        (Primrec.const false)
        (Primrec.option_casesOn
          (Primrec.list_getElem?.comp (hdom.comp Primrec.fst)
            (Primrec.nat_sub.comp (hvy.comp Primrec.fst) (Primrec.const 1)))
          (Primrec.const false)
          (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)).decide.to₂).to₂).of_eq fun a => by
        dsimp only
        cases (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0) - 1]? with
        | none => rfl
        | some p₁ =>
          cases (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[1]?.getD 0) - 1]? with
          | none => rfl
          | some p₂ => rfl
    have hbody : Primrec fun a =>
        if (digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0) = 0) ||
           (digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[1]?.getD 0) = 0) then false
        else match (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[0]?.getD 0) - 1]?,
          (fdom a)[digitAt ((fdom a).length + 1) (fenc a) ((fargs a)[1]?.getD 0) - 1]? with
          | some (_, px), some (_, py) => decide (px = py)
          | _, _ => false :=
      (Primrec.ite hz (Primrec.const false) hmatch).of_eq fun _ => rfl
    exact (Primrec.ite hcond hbody (Primrec.const false)).of_eq fun _ => rfl
  refine (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) h1
    (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 2)) h2 (Primrec.const false))).of_eq fun a =>
      ?_
  rw [flatRelBool_eq]
  rcases fargs a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp
  · simp only [List.length_singleton, ite_true, List.getElem?_cons_zero, Option.getD_some]
    cases (fdom a)[digitAt ((fdom a).length + 1) (fenc a) x - 1]? <;> rfl
  · simp only [List.length_cons, List.length_nil, ite_true, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    cases (fdom a)[digitAt ((fdom a).length + 1) (fenc a) x - 1]? <;>
      cases (fdom a)[digitAt ((fdom a).length + 1) (fenc a) y - 1]? <;> rfl
  · simp

private lemma primrec_evalTable :
    Primrec₂ (fun (p : List (ℕ × ℕ) × ℕ) (φ : RawFormula) => evalTable p.1 p.2 φ) := by
  let A := List (ℕ × ℕ) × ℕ
  have hD : Primrec (fun p : A => p.1.length) := Primrec.list_length.comp Primrec.fst
  have hD1 : Primrec (fun p : A => p.1.length + 1) := Primrec.succ.comp hD
  have hSz : Primrec (fun p : A => (p.1.length + 1) ^ p.2) :=
    Primrec.nat_pow.comp hD1 Primrec.snd
  refine RawFormula.primrec₂_of_rec (fun (p : A) (φ : RawFormula) => evalTable p.1 p.2 φ)
    (z := fun p => List.replicate ((p.1.length + 1) ^ p.2) false)
    (hz := Primrec.list_replicate.comp hSz (Primrec.const false))
    (e := fun p xy => (List.range ((p.1.length + 1) ^ p.2)).map fun enc =>
      if xy.1 < p.2 && xy.2 < p.2 then
        let vx := digitAt (p.1.length + 1) enc xy.1
        let vy := digitAt (p.1.length + 1) enc xy.2
        decide (0 < vx) && decide (vx = vy)
      else false)
    (he := ?_)
    (r := fun p ra => (List.range ((p.1.length + 1) ^ p.2)).map fun enc =>
      flatRelBool p.1 p.2 enc ra.1 ra.2)
    (hr := ?_)
    (i := fun p q => (List.range ((p.1.length + 1) ^ p.2)).map fun enc =>
      !(q.2.1[enc]?.getD false) || q.2.2[enc]?.getD false)
    (hi := ?_)
    (l := fun p q => (List.range ((p.1.length + 1) ^ p.2)).map fun enc =>
      if q.1.1 < p.2 then
        (List.range p.1.length).all fun d =>
          q.2[setDigit (p.1.length + 1) enc q.1.1 (d + 1)]?.getD false
      else true)
    (hl := ?_)
    (fun p => evalTable_falsum p.1 p.2)
    (fun p x y => evalTable_equal p.1 p.2 x y)
    (fun p r args => evalTable_rel p.1 p.2 r args)
    (fun p φ ψ => evalTable_imp p.1 p.2 φ ψ)
    (fun p x φ => evalTable_all p.1 p.2 x φ)
  · change Primrec fun p : A × (ℕ × ℕ) =>
      (List.range ((p.1.1.length + 1) ^ p.1.2)).map fun enc =>
        if p.2.1 < p.1.2 && p.2.2 < p.1.2 then
          let vx := digitAt (p.1.1.length + 1) enc p.2.1
          let vy := digitAt (p.1.1.length + 1) enc p.2.2
          decide (0 < vx) && decide (vx = vy)
        else false
    refine Primrec.list_map (Primrec.list_range.comp (hSz.comp Primrec.fst)) ?_
    have hx : Primrec (fun q : (A × (ℕ × ℕ)) × ℕ => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hy : Primrec (fun q : (A × (ℕ × ℕ)) × ℕ => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hM : Primrec (fun q : (A × (ℕ × ℕ)) × ℕ => q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hD1' : Primrec (fun q : (A × (ℕ × ℕ)) × ℕ => q.1.1.1.length + 1) :=
      hD1.comp (Primrec.fst.comp Primrec.fst)
    have hvx := primrec_digitAt hD1' Primrec.snd hx
    have hvy := primrec_digitAt hD1' Primrec.snd hy
    have hcond : PrimrecPred (fun q : (A × (ℕ × ℕ)) × ℕ =>
        (q.1.2.1 < q.1.1.2 && q.1.2.2 < q.1.1.2) = true) :=
      Primrec.eq.comp
        (Primrec.and.comp (Primrec.nat_lt.comp hx hM).decide (Primrec.nat_lt.comp hy hM).decide)
        (Primrec.const true)
    exact (Primrec.ite hcond
      (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) hvx).decide
        (Primrec.eq.comp hvx hvy).decide)
      (Primrec.const false)).to₂
  · change Primrec fun p : A × (ℕ × List ℕ) =>
      (List.range ((p.1.1.length + 1) ^ p.1.2)).map fun enc =>
        flatRelBool p.1.1 p.1.2 enc p.2.1 p.2.2
    refine Primrec.list_map (Primrec.list_range.comp (hSz.comp Primrec.fst)) ?_
    exact (primrec_flatRelBool
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  · change Primrec fun p : A × ((RawFormula × RawFormula) × (List Bool × List Bool)) =>
      (List.range ((p.1.1.length + 1) ^ p.1.2)).map fun enc =>
        !(p.2.2.1[enc]?.getD false) || p.2.2.2[enc]?.getD false
    refine Primrec.list_map (Primrec.list_range.comp (hSz.comp Primrec.fst)) ?_
    let Q := (A × ((RawFormula × RawFormula) × (List Bool × List Bool))) × ℕ
    have ht1 : Primrec (fun q : Q => q.1.2.2.1[q.2]?.getD false) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
        (Primrec.const false)
    have ht2 : Primrec (fun q : Q => q.1.2.2.2[q.2]?.getD false) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
        (Primrec.const false)
    exact (Primrec.or.comp (Primrec.not.comp ht1) ht2).to₂
  · change Primrec fun p : A × ((ℕ × RawFormula) × List Bool) =>
      (List.range ((p.1.1.length + 1) ^ p.1.2)).map fun enc =>
        if p.2.1.1 < p.1.2 then
          (List.range p.1.1.length).all fun d =>
            p.2.2[setDigit (p.1.1.length + 1) enc p.2.1.1 (d + 1)]?.getD false
        else true
    refine Primrec.list_map (Primrec.list_range.comp (hSz.comp Primrec.fst)) ?_
    let Q := (A × ((ℕ × RawFormula) × List Bool)) × ℕ
    have hx : Primrec (fun q : Q => q.1.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hM : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hall : Primrec (fun q : Q =>
        (List.range q.1.1.1.length).all fun d =>
          q.1.2.2[setDigit (q.1.1.1.length + 1) q.2 q.1.2.1.1 (d + 1)]?.getD false) := by
      refine Primrec.list_all (Primrec.list_range.comp (hD.comp (Primrec.fst.comp Primrec.fst))) ?_
      have hset := primrec_setDigit
        (hD1.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst) (hx.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
      have ht : Primrec (fun r : Q × ℕ => r.1.1.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp ht hset)
        (Primrec.const false)).to₂
    exact (Primrec.ite (Primrec.nat_lt.comp hx hM) hall (Primrec.const true)).to₂

private lemma primrec_isWinCodeBool {α : Type*} [Primcodable α]
    {faS faE : α → ℕ} {fφ : α → RawFormula} {fnS fnE fcS fcE : α → ℕ}
    (haS : Primrec faS) (haE : Primrec faE) (hφ : Primrec fφ) (hnS : Primrec fnS)
    (hnE : Primrec fnE) (hcS : Primrec fcS) (hcE : Primrec fcE) :
    Primrec fun a => isWinCodeBool (faS a) (faE a) (fφ a) (fnS a) (fnE a) (fcS a) (fcE a) := by
  have hB := RawFormula.primrec_quantifierDepth.comp hφ
  have hM := RawFormula.primrec_varBound.comp hφ
  have hdom := primrec_flatDom haS haE hB hnS hnE hcS hcE
  have htab := primrec_evalTable.comp (Primrec.pair hdom hM) hφ
  exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp htab (Primrec.const 0))
    (Primrec.const false)).of_eq fun a =>
      (isWinCodeBool_eq (faS a) (faE a) (fφ a) (fnS a) (fnE a) (fcS a) (fcE a)).symm

private lemma primrec_winTableStep :
    Primrec₂ (fun (p : SynthInst × (ℕ × ℕ)) (prev : List (Bool × Bool)) =>
      winTableStep p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 prev) := by
  let P := SynthInst × (ℕ × ℕ)
  let Q := P × List (Bool × Bool)
  have haS : Primrec (fun q : Q => q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have haE : Primrec (fun q : Q => q.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hφ : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hB : Primrec (fun q : Q => q.1.1.2.quantifierDepth) :=
    RawFormula.primrec_quantifierDepth.comp hφ
  have hnS : Primrec (fun q : Q => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hnE : Primrec (fun q : Q => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hNS := Primrec.nat_pow.comp (Primrec.succ.comp hnS)
    (Primrec.nat_pow.comp (Primrec.succ.comp hB) haS)
  have hNE := Primrec.nat_pow.comp (Primrec.succ.comp hnE)
    (Primrec.nat_pow.comp (Primrec.succ.comp hB) haE)
  change Primrec fun q : Q => winTableStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hNS hNE)) ?_
  let R := Q × ℕ
  have hq : Primrec (fun r : R => r.1) := Primrec.fst
  have hcS : Primrec (fun r : R =>
      r.2 / ((r.1.1.2.2 + 1) ^ ((r.1.1.1.2.quantifierDepth + 1) ^ r.1.1.1.1.2))) :=
    Primrec.nat_div.comp Primrec.snd (hNE.comp hq)
  have hcE : Primrec (fun r : R =>
      r.2 % ((r.1.1.2.2 + 1) ^ ((r.1.1.1.2.quantifierDepth + 1) ^ r.1.1.1.1.2))) :=
    Primrec.nat_mod.comp Primrec.snd (hNE.comp hq)
  have hfst2 : Primrec fun s : R × ℕ => s.1.1 := Primrec.fst.comp Primrec.fst
  have hsStr : Primrec fun r : R =>
      let B := r.1.1.1.2.quantifierDepth
      let NS := (r.1.1.2.1 + 1) ^ ((B + 1) ^ r.1.1.1.1.1)
      let NE := (r.1.1.2.2 + 1) ^ ((B + 1) ^ r.1.1.1.1.2)
      let cS := r.2 / NE
      let cE := r.2 % NE
      (List.range NS).any fun cS' =>
        confTotalBool r.1.1.1.1.1 B r.1.1.2.1 cS' && decide (cS' ≠ cS) &&
          reachCodeBool r.1.1.1.1.1 B r.1.1.2.1 cS cS' &&
            (r.1.2[cS' * NE + cE]?.getD (false, false)).1 := by
    refine Primrec.list_any (Primrec.list_range.comp (hNS.comp hq)) ?_
    have h1 := primrec_confTotalBool (haS.comp hfst2) (hB.comp hfst2) (hnS.comp hfst2) Primrec.snd
    have h2 : Primrec fun s : R × ℕ =>
        decide (s.2 ≠
          s.1.2 / ((s.1.1.1.2.2 + 1) ^ ((s.1.1.1.1.2.quantifierDepth + 1) ^ s.1.1.1.1.1.2))) :=
      (Primrec.not.comp (Primrec.eq.comp Primrec.snd (hcS.comp Primrec.fst)).decide).of_eq fun s =>
        by simp [decide_not]
    have h3 := primrec_reachCodeBool (haS.comp hfst2) (hB.comp hfst2) (hnS.comp hfst2)
      (hcS.comp Primrec.fst) Primrec.snd
    have h4 := Primrec.fst.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp hfst2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (hNE.comp hfst2))
          (hcE.comp Primrec.fst)))
      (Primrec.const (false, false)))
    exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4).to₂
  have heSafe : Primrec fun r : R =>
      let B := r.1.1.1.2.quantifierDepth
      let NE := (r.1.1.2.2 + 1) ^ ((B + 1) ^ r.1.1.1.1.2)
      let cS := r.2 / NE
      let cE := r.2 % NE
      (List.range NE).all fun cE' =>
        !(confTotalBool r.1.1.1.1.2 B r.1.1.2.2 cE' && decide (cE' ≠ cE) &&
          reachCodeBool r.1.1.1.1.2 B r.1.1.2.2 cE cE') ||
            (r.1.2[cS * NE + cE']?.getD (false, false)).2 := by
    refine Primrec.list_all (Primrec.list_range.comp (hNE.comp hq)) ?_
    have h1 := primrec_confTotalBool (haE.comp hfst2) (hB.comp hfst2) (hnE.comp hfst2) Primrec.snd
    have h2 : Primrec fun s : R × ℕ =>
        decide (s.2 ≠
          s.1.2 % ((s.1.1.1.2.2 + 1) ^ ((s.1.1.1.1.2.quantifierDepth + 1) ^ s.1.1.1.1.1.2))) :=
      (Primrec.not.comp (Primrec.eq.comp Primrec.snd (hcE.comp Primrec.fst)).decide).of_eq fun s =>
        by simp [decide_not]
    have h3 := primrec_reachCodeBool (haE.comp hfst2) (hB.comp hfst2) (hnE.comp hfst2)
      (hcE.comp Primrec.fst) Primrec.snd
    have h4 := Primrec.snd.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp hfst2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (hcS.comp Primrec.fst) (hNE.comp hfst2))
          Primrec.snd))
      (Primrec.const (false, false)))
    exact (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3)) h4).to₂
  have hw := primrec_isWinCodeBool (haS.comp hq) (haE.comp hq) (hφ.comp hq)
    (hnS.comp hq) (hnE.comp hq) hcS hcE
  exact (Primrec.pair
    (Primrec.and.comp heSafe (Primrec.or.comp hsStr hw))
    (Primrec.or.comp hsStr (Primrec.and.comp heSafe hw))).to₂

private lemma primrec_winTable :
    Primrec₂ (fun (p : SynthInst × (ℕ × ℕ)) (k : ℕ) =>
      winTable p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 k) := by
  let P := SynthInst × (ℕ × ℕ)
  have haS : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have haE : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hφ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hB := RawFormula.primrec_quantifierDepth.comp hφ
  have hnS : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hnE : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hNS := Primrec.nat_pow.comp (Primrec.succ.comp hnS)
    (Primrec.nat_pow.comp (Primrec.succ.comp hB) haS)
  have hNE := Primrec.nat_pow.comp (Primrec.succ.comp hnE)
    (Primrec.nat_pow.comp (Primrec.succ.comp hB) haE)
  have hbase : Primrec fun p : P => winTable p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 0 := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hNS hNE)) ?_
    have hcS := Primrec.nat_div.comp Primrec.snd (hNE.comp Primrec.fst)
    have hcE := Primrec.nat_mod.comp Primrec.snd (hNE.comp Primrec.fst)
    have hw := primrec_isWinCodeBool (haS.comp Primrec.fst) (haE.comp Primrec.fst)
      (hφ.comp Primrec.fst) (hnS.comp Primrec.fst) (hnE.comp Primrec.fst) hcS hcE
    exact (Primrec.pair hw hw).to₂
  have hstep : Primrec₂ (fun (p : P) (q : ℕ × List (Bool × Bool)) =>
      winTableStep p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 q.2) :=
    (primrec_winTableStep.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.nat_rec hbase hstep).of_eq fun p k => by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only; rw [ih]; rfl

private lemma primrec_decidePartSynth (allowTwoOnly : Bool) :
    Primrec (decidePartSynth allowTwoOnly) := by
  have hfrag := primrec_checkFrag false false (if allowTwoOnly then some 2 else none)
  have haS : Primrec (fun inst : SynthInst => inst.1.1) := Primrec.fst.comp Primrec.fst
  have haE : Primrec (fun inst : SynthInst => inst.1.2) := Primrec.snd.comp Primrec.fst
  have hB : Primrec (fun inst : SynthInst => inst.2.quantifierDepth) :=
    RawFormula.primrec_quantifierDepth.comp Primrec.snd
  have hnEmin : Primrec fun inst : SynthInst =>
      envCutoff inst.1.2 inst.2.quantifierDepth inst.2.quantifierDepth :=
    (Primrec.nat_mul.comp (Primrec.succ.comp hB)
      (Primrec.nat_pow.comp (Primrec.succ.comp haE) (Primrec.nat_mul.comp haE hB))).of_eq fun _ =>
        (envCutoff_eq _ _ _).symm
  have hnSmin : Primrec fun inst : SynthInst =>
      sysCutoff inst.1.1 inst.1.2 inst.2.quantifierDepth inst.2.quantifierDepth
        (envCutoff inst.1.2 inst.2.quantifierDepth inst.2.quantifierDepth) :=
    (Primrec.nat_mul.comp
      (Primrec.nat_pow.comp (Primrec.nat_pow.comp (Primrec.succ.comp hB) haS)
        (Primrec.succ.comp (Primrec.nat_mul.comp hnEmin (Primrec.nat_mul.comp haE hB))))
      (Primrec.succ.comp hB)).of_eq fun _ => (sysCutoff_eq _ _ _ _ _).symm
  have hsearch : Primrec fun inst : SynthInst =>
      let B := inst.2.quantifierDepth
      let nEmin := envCutoff inst.1.2 B B
      let nSmin := sysCutoff inst.1.1 inst.1.2 B B nEmin
      (List.range (nSmin + 1)).any fun nS =>
        (List.range (nEmin + 1)).any fun nE =>
          let NE := (nE + 1) ^ ((B + 1) ^ inst.1.2)
          let gas := nS * (inst.1.1 * B) + nE * (inst.1.2 * B)
          ((winTable inst.1.1 inst.1.2 inst.2 nS nE gas)[nS * NE + nE]?.getD (false, false)).1 := by
    refine Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hnSmin)) ?_
    change Primrec fun q : SynthInst × ℕ =>
      (List.range (envCutoff q.1.1.2 q.1.2.quantifierDepth q.1.2.quantifierDepth + 1)).any fun nE =>
        let B := q.1.2.quantifierDepth
        let NE := (nE + 1) ^ ((B + 1) ^ q.1.1.2)
        let gas := q.2 * (q.1.1.1 * B) + nE * (q.1.1.2 * B)
        ((winTable q.1.1.1 q.1.1.2 q.1.2 q.2 nE gas)[q.2 * NE + nE]?.getD (false, false)).1
    refine Primrec.list_any
      (Primrec.list_range.comp (Primrec.succ.comp (hnEmin.comp Primrec.fst))) ?_
    let S := (SynthInst × ℕ) × ℕ
    have hinst : Primrec (fun s : S => s.1.1) := Primrec.fst.comp Primrec.fst
    have haS' := haS.comp hinst
    have haE' := haE.comp hinst
    have hB' := hB.comp hinst
    have hnS' : Primrec (fun s : S => s.1.2) := Primrec.snd.comp Primrec.fst
    have hnE' : Primrec (fun s : S => s.2) := Primrec.snd
    have hNE' := Primrec.nat_pow.comp (Primrec.succ.comp hnE')
      (Primrec.nat_pow.comp (Primrec.succ.comp hB') haE')
    have hgas := Primrec.nat_add.comp
      (Primrec.nat_mul.comp hnS' (Primrec.nat_mul.comp haS' hB'))
      (Primrec.nat_mul.comp hnE' (Primrec.nat_mul.comp haE' hB'))
    have htab := primrec_winTable.comp (Primrec.pair hinst (Primrec.pair hnS' hnE')) hgas
    have hidx := Primrec.nat_add.comp (Primrec.nat_mul.comp hnS' hNE') hnE'
    exact (Primrec.fst.comp (Primrec.option_getD.comp (Primrec.list_getElem?.comp htab hidx)
      (Primrec.const (false, false)))).to₂
  exact Primrec.and.comp hfrag hsearch

/-! ### Theorem 2 (`th:eq`) -/

/-- **Theorem 2 (`th:eq`, `main.tex:635-638`)**: the partitioned synthesis problem
`PartSynth(FO[~])` is decidable (in fact primitive recursive). -/
theorem theorem_partSynth_FOeq_decidable : ComputablePred (PartSynth IsFOeq) := by
  have hp : PrimrecPred (PartSynth IsFOeq) :=
    (Primrec.eq.comp (primrec_decidePartSynth false) (Primrec.const true)).of_eq fun inst =>
      decidePartSynth_eq_true_iff false inst
  exact hp.computablePred

/-- Corollary of Theorem 2 (`main.tex:638`): `PartSynth(FO^2[~])` is decidable. -/
theorem theorem_partSynth_FOtwoeq_decidable : ComputablePred (PartSynth IsFOtwoeq) := by
  have hp : PrimrecPred (PartSynth IsFOtwoeq) :=
    (Primrec.eq.comp (primrec_decidePartSynth true) (Primrec.const true)).of_eq fun inst =>
      decidePartSynth_eq_true_iff true inst
  exact hp.computablePred

end Papers.arxiv_2307_04499
