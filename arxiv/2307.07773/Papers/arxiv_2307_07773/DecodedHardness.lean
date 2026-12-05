module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Doron-Arad, Ariel Kulik, Hadas
   Shachnai, "Lower Bounds for Matroid Optimization Problems with a Linear Constraint",
   arXiv:2307.07773, https://arxiv.org/abs/2307.07773. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Papers.arxiv_2307_07773.Reduction
public import Papers.arxiv_2307_07773.SatMatroid
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Lower Bounds in the Standard Computational Model

This module formalizes the conditional hardness results from Section 4 of *Lower Bounds for
Matroid Optimization Problems with a Linear Constraint* (`arXiv:2307.07773`), assuming
`P ≠ NP` (`PNeNP`, using Cslib's multi-tape Turing machine complexity classes and Cook–Levin
`NP`-completeness of `SAT`):

- `no_polytime_structured_fSAT_EMB` (**Lemma 4.7 / `lem:SAT`**): no algorithm decides every
  structured `f_SAT`-decoded EMB instance `(I, c, T)` in time `|I|^{O(1)}`.
- `no_pseudopoly_fSAT_EMB` (**Theorem 4.8 / `thm:embD`**) and
  `exists_decoder_no_pseudopoly_EMB` (**Theorem 4.2 / `thm:embA`**): no algorithm decides
  `f_SAT`-decoded EMB in pseudo-polynomial time `(n * (T + 2) * m)^{O(1)}`.
- `DecodedMOLInstance`, `HasDecodedFPTAS`, `no_fptas_fSAT_MOL` (**Lemma 4.9 / `thm:mainD`**), and
  `exists_decoder_no_fptas_MOL` (**Theorem 4.3 / `thm:mainA`**): for every non-trivial
  `P ∈ 𝒬 = 𝒫 \ {(min, IS, ≤)}`, `f_SAT`-decoded `P`-MOL admits no FPTAS.
- `hasDecodedFPTAS_trivial_MOL`: sharpness witness confirming that for the excluded trivial
  parameter `P = (min, IS, ≤)`, every matroid decoder admits an exact polynomial-time algorithm
  (and hence an FPTAS) returning `∅`.
-/

public section

namespace Papers.arxiv_2307_07773

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped NNReal

/-! ### The complexity assumption `P ≠ NP` -/

/-- The standard complexity-theoretic separation `P ≠ NP` on binary languages `{0,1}^*`. -/
def PNeNP : Prop :=
  P encBits ≠ NP encBits

theorem sat_not_mem_P_of_PNeNP (hPNeNP : PNeNP) : SAT ∉ P encCNF := fun hSAT =>
  hPNeNP (CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hSAT encBits)

/-- `P ≠ NP` implies `P enc ≠ NP enc` for `encCNF` and, equivalently, `SAT ∉ P`. -/
theorem p_ne_np_cnf_of_PNeNP (hPNeNP : PNeNP) : P encCNF ≠ NP encCNF := fun hEq =>
  sat_not_mem_P_of_PNeNP hPNeNP (hEq ▸ SAT.mem_NP)

/-! ### Shared SAT reduction from any polynomial-time structured `f_SAT`-EMB decider -/

private theorem setSum_le_sq_of_subset_groundSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ groundSet n) :
    setSum S ≤ n ^ 2 := by
  have h1 : setSum S ≤ setSum (groundSet n) := by
    rw [setSum_eq, setSum_eq]
    exact Finset.sum_le_sum_of_subset hS
  have h2 : 2 * setSum (groundSet n) = n * (n + 1) := two_mul_setSum_groundSet n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : setSum (groundSet 0) = 0 := by omega
    omega
  · have : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    omega

/-- Core reduction of `SAT` (`main.tex:1289–1312`): any polynomial-time oracle `eval` deciding
`mkStructuredEMB A k α` for valid `(A, k, α)` (with `k, α` in unary) places `SAT ∈ P`. -/
private theorem sat_mem_P_of_structured_decider
    (eval : SATInstance × ℕ × ℕ → Bool)
    (heval_poly :
      ComputableInPolyTime eval (encPair encSATInstance (encPair encUnary encUnary)) encBool)
    (heval_corr : ∀ A k α, SATCodeValid A k α →
      (eval (A, k, α) = true ↔ (mkStructuredEMB A k α).IsYes fSAT)) :
    SAT ∈ P encCNF := by
  rw [Cslib.Complexity.mem_P]
  let decSAT : CNF ℕ → Bool := fun φ =>
    let A := SATInstance.ofCNF φ
    A.satBool ∅ ||
      ((List.range A.numVars).any fun k0 =>
        (List.range (A.numVars * A.numVars)).any fun α0 =>
          eval (A, k0 + 1, α0 + 1))
  refine ⟨decSAT, ?_, ?_⟩
  · -- Polynomial-time computability of `decSAT`.
    have hA : ComputableInPolyTime SATInstance.ofCNF encCNF encSATInstance :=
      SATInstance.computableInPolyTime_ofCNF
    have hempty : ComputableInPolyTime (fun φ : CNF ℕ => (SATInstance.ofCNF φ).satBool ∅)
        encCNF encBool :=
      SATInstance.computableInPolyTime_satBool.comp (hA.prod (ComputableInPolyTime.const ∅))
    have hn : ComputableInPolyTime (fun φ : CNF ℕ => (SATInstance.ofCNF φ).numVars)
        encCNF encUnary :=
      SATInstance.computableInPolyTime_numVars.comp hA
    have hrange_k : ComputableInPolyTime
        (fun φ : CNF ℕ => List.range (SATInstance.ofCNF φ).numVars)
        encCNF (encList encUnary) :=
      ComputableInPolyTime.unary_range' hn
    -- Inner loop test: given `((A, k0), α0)` compute `eval (A, k0 + 1, α0 + 1)`.
    set encAK := encPair encSATInstance encUnary
    have hinner_test : ComputableInPolyTime
        (fun q : (SATInstance × ℕ) × ℕ => eval (q.1.1, q.1.2 + 1, q.2 + 1))
        (encPair encAK encUnary) encBool := by
      have hq1 : ComputableInPolyTime (fun q : (SATInstance × ℕ) × ℕ => q.1)
          (encPair encAK encUnary) encAK :=
        ComputableInPolyTime.fst encAK encUnary
      have hq2 : ComputableInPolyTime (fun q : (SATInstance × ℕ) × ℕ => q.2)
          (encPair encAK encUnary) encUnary :=
        ComputableInPolyTime.snd encAK encUnary
      have hqA : ComputableInPolyTime (fun q : (SATInstance × ℕ) × ℕ => q.1.1)
          (encPair encAK encUnary) encSATInstance :=
        ComputableInPolyTime.fst' hq1
      have hk1 : ComputableInPolyTime (fun q : (SATInstance × ℕ) × ℕ => q.1.2 + 1)
          (encPair encAK encUnary) encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd' hq1)
          (ComputableInPolyTime.const 1)
      have hα1 : ComputableInPolyTime (fun q : (SATInstance × ℕ) × ℕ => q.2 + 1)
          (encPair encAK encUnary) encUnary :=
        ComputableInPolyTime.unary_add' hq2 (ComputableInPolyTime.const 1)
      exact heval_poly.comp (hqA.prod (hk1.prod hα1))
    -- Outer loop test: given `(A, k0)` loop `α0` over `List.range (A.numVars * A.numVars)`.
    have houter_test : ComputableInPolyTime
        (fun p : SATInstance × ℕ =>
          (List.range (p.1.numVars * p.1.numVars)).any fun α0 => eval (p.1, p.2 + 1, α0 + 1))
        encAK encBool := by
      have hpA : ComputableInPolyTime (fun p : SATInstance × ℕ => p.1) encAK encSATInstance :=
        ComputableInPolyTime.fst encSATInstance encUnary
      have hpn : ComputableInPolyTime (fun p : SATInstance × ℕ => p.1.numVars) encAK encUnary :=
        SATInstance.computableInPolyTime_numVars.comp hpA
      have hpn2 : ComputableInPolyTime (fun p : SATInstance × ℕ => p.1.numVars * p.1.numVars)
          encAK encUnary :=
        ComputableInPolyTime.unary_mul' hpn hpn
      have hrange_α : ComputableInPolyTime
          (fun p : SATInstance × ℕ => List.range (p.1.numVars * p.1.numVars))
          encAK (encList encUnary) :=
        ComputableInPolyTime.unary_range' hpn2
      exact ComputableInPolyTime.anyWith hinner_test ComputableInPolyTime.id' hrange_α
    have hloop : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          (List.range (SATInstance.ofCNF φ).numVars).any fun k0 =>
            (List.range ((SATInstance.ofCNF φ).numVars * (SATInstance.ofCNF φ).numVars)).any
              fun α0 => eval (SATInstance.ofCNF φ, k0 + 1, α0 + 1))
        encCNF encBool :=
      ComputableInPolyTime.anyWith houter_test hA hrange_k
    exact ComputableInPolyTime.bool_or' hempty hloop
  · -- Correctness of `decSAT`.
    intro φ
    rw [mem_SAT, ← SATInstance.ofCNF_solutions_nonempty_iff φ]
    set A := SATInstance.ofCNF φ
    simp only [decSAT, Bool.or_eq_true, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨S, hS⟩
      by_cases hE : S = ∅
      · subst hE
        exact Or.inl ((SATInstance.mem_solutions_iff_satBool A ∅).mp hS)
      · refine Or.inr ?_
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
        have hsub : S ⊆ groundSet A.numVars := SATInstance.subset_groundSet_of_mem_solutions hS
        have hk1 : 1 ≤ S.card := Finset.one_le_card.mpr hne
        have hkn : S.card ≤ A.numVars := by
          have := Finset.card_le_card hsub
          rwa [card_groundSet] at this
        have hα1 : 1 ≤ setSum S := one_le_setSum_of_nonempty hsub hne
        have hαn : setSum S ≤ A.numVars ^ 2 := setSum_le_sq_of_subset_groundSet hsub
        have hvalid : SATCodeValid A S.card (setSum S) :=
          (satCodeValid_iff A S.card (setSum S)).mpr ⟨hk1, hkn, hα1, hαn⟩
        have hk_lt : S.card - 1 < (SATInstance.ofCNF φ).numVars := by
          change S.card - 1 < A.numVars; omega
        have hα_lt :
            setSum S - 1 < (SATInstance.ofCNF φ).numVars * (SATInstance.ofCNF φ).numVars := by
          change setSum S - 1 < A.numVars * A.numVars
          rw [sq] at hαn
          omega
        refine ⟨S.card - 1, hk_lt, setSum S - 1, hα_lt, ?_⟩
        have hk_eq : S.card - 1 + 1 = S.card := by omega
        have hα_eq : setSum S - 1 + 1 = setSum S := by omega
        rw [hk_eq, hα_eq, heval_corr A S.card (setSum S) hvalid]
        rw [obs_YesNoD_isYes hvalid (mkStructuredEMB_code _ _ _) (mkStructuredEMB_target _ _ _)
          (fun _ hi => mkStructuredEMB_weight hi)]
        exact ⟨S, hS, rfl, rfl⟩
    · rintro (hempty | ⟨k0, hk0, α0, hα0, heval⟩)
      · exact ⟨∅, (SATInstance.mem_solutions_iff_satBool A ∅).mpr hempty⟩
      · have hk0' : k0 < A.numVars := hk0
        have hα0' : α0 < A.numVars * A.numVars := hα0
        have hvalid : SATCodeValid A (k0 + 1) (α0 + 1) :=
          (satCodeValid_iff A (k0 + 1) (α0 + 1)).mpr
            ⟨by omega, by omega, by omega, by rw [sq]; omega⟩
        have hyes : (mkStructuredEMB A (k0 + 1) (α0 + 1)).IsYes fSAT :=
          (heval_corr A (k0 + 1) (α0 + 1) hvalid).mp heval
        rw [obs_YesNoD_isYes hvalid (mkStructuredEMB_code _ _ _) (mkStructuredEMB_target _ _ _)
          (fun _ hi => mkStructuredEMB_weight hi)] at hyes
        obtain ⟨S, hS, -, -⟩ := hyes
        exact ⟨S, hS⟩

/-! ### Master structured-EMB hardness theorem and Lemma 4.7 (`lem:SAT`) -/

private abbrev ValidSATTriple := {p : SATInstance × ℕ × ℕ // SATCodeValid p.1 p.2.1 p.2.2}

private def encMkStructured : ValidSATTriple ↪ List Bool where
  toFun q := encDecodedEMB (mkStructuredEMB q.1.1 q.1.2.1 q.1.2.2)
  inj' q₁ q₂ h := by
    have hU : mkStructuredEMB q₁.1.1 q₁.1.2.1 q₁.1.2.2 =
        mkStructuredEMB q₂.1.1 q₂.1.2.1 q₂.1.2.2 := encDecodedEMB.injective h
    have hcode : encSATCode (q₁.1.1, q₁.1.2.1, q₁.1.2.2) =
        encSATCode (q₂.1.1, q₂.1.2.1, q₂.1.2.2) := by
      simpa only [mkStructuredEMB_code] using congrArg DecodedEMBInstance.code hU
    exact Subtype.ext (encSATCode.injective hcode)

private def validTripleBool (p : SATInstance × ℕ × ℕ) : Bool :=
  decide (1 ≤ p.2.1) && decide (p.2.1 ≤ p.1.numVars) &&
    decide (1 ≤ p.2.2) && decide (p.2.2 ≤ p.1.numVars * p.1.numVars)

private theorem validTripleBool_eq_true_iff (p : SATInstance × ℕ × ℕ) :
    validTripleBool p = true ↔ SATCodeValid p.1 p.2.1 p.2.2 := by
  simp only [validTripleBool, satCodeValid_iff, Bool.and_eq_true, decide_eq_true_eq, sq]
  tauto

private def defaultValidTriple : ValidSATTriple :=
  ⟨(⟨1, []⟩, 1, 1), (satCodeValid_iff ⟨1, []⟩ 1 1).mpr ⟨le_rfl, le_rfl, le_rfl, by norm_num⟩⟩

private def safeTriple (p : SATInstance × ℕ × ℕ) : ValidSATTriple :=
  if h : validTripleBool p = true then ⟨p, (validTripleBool_eq_true_iff p).mp h⟩
  else defaultValidTriple

private theorem computableInPolyTime_safeTriple :
    ComputableInPolyTime safeTriple
      (encPair encSATInstance (encPair encUnary encUnary)) encMkStructured := by
  set encIn := encPair encSATInstance (encPair encUnary encUnary)
  have hA : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1) encIn encSATInstance :=
    ComputableInPolyTime.fst encSATInstance (encPair encUnary encUnary)
  have hkα_u : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.2) encIn
      (encPair encUnary encUnary) :=
    ComputableInPolyTime.snd encSATInstance (encPair encUnary encUnary)
  have hk_u := ComputableInPolyTime.fst' hkα_u
  have hα_u := ComputableInPolyTime.snd' hkα_u
  have hk := ComputableInPolyTime.unary_to_binary.comp hk_u
  have hα := ComputableInPolyTime.unary_to_binary.comp hα_u
  have hn := ComputableInPolyTime.unary_to_binary.comp
    (SATInstance.computableInPolyTime_numVars.comp hA)
  have hn2 := ComputableInPolyTime.binary_mul.comp (hn.prod hn)
  have hvalid : ComputableInPolyTime validTripleBool encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hk)
          (ComputableInPolyTime.binary_le' hk hn))
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hα))
      (ComputableInPolyTime.binary_le' hα hn2)
  have hmk : ComputableInPolyTime
      (fun p : SATInstance × ℕ × ℕ => mkStructuredEMB p.1 p.2.1 p.2.2) encIn encDecodedEMB :=
    computableInPolyTime_mkStructuredEMB.comp (hA.prod (hk.prod hα))
  have hite := ComputableInPolyTime.ite hvalid hmk
    (ComputableInPolyTime.const (mkStructuredEMB ⟨1, []⟩ 1 1))
  refine ComputableInPolyTime.of_enc_eq hite fun p => ?_
  dsimp only [safeTriple, encMkStructured, defaultValidTriple, Function.Embedding.coeFn_mk]
  split_ifs <;> rfl

private theorem poly_bound_of_polynomial (p : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ n, p.eval n ≤ c * (n + 1) ^ d := by
  refine ⟨p.sum (fun _ a => a), p.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc p.sum (fun i a => a * n ^ i)
      ≤ p.sum (fun _ a => a * (n + 1) ^ p.natDegree) := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
        have hdeg : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
          _ ≤ (n + 1) ^ p.natDegree := Nat.pow_le_pow_right (Nat.succ_pos n) hdeg
    _ = p.sum (fun _ a => a) * (n + 1) ^ p.natDegree := by
        rw [Polynomial.sum, Polynomial.sum, Finset.sum_mul]

/-- Pure arithmetic bound for `ComputableInTimeAndSpace.comp_space` polynomial closure. -/
private theorem comp_space_poly_arith
    {c_comp k ctf csf M_t N D tg tf_v sf_v logN logM : ℕ}
    (htg : tg ≤ M_t * (N + 1) ^ D) (htf : tf_v ≤ ctf * (N + 1) ^ D)
    (hsf : sf_v ≤ csf * (N + 1) ^ D) (hlogN : logN ≤ N + 1) (hlogM : logM ≤ tf_v + 1) :
    c_comp * ((tg + 1) * (tf_v + 1) * (N + 1) ^ 2 *
        (sf_v + (k * tg + k) + logN + logM + 1) ^ 3) ≤
      c_comp * ((M_t + 1) * (ctf + 1) *
        (csf + (k + 1) * M_t + k + ctf + 5) ^ 3) * (N + 1) ^ (5 * D + 5) := by
  set P := (N + 1) ^ D
  set Q := (N + 1) ^ (D + 1)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hN1
  have hPQ : P ≤ Q := Nat.pow_le_pow_right hN1 (Nat.le_succ D)
  have hNQ : N + 1 ≤ Q := by simpa [Q] using Nat.pow_le_pow_right hN1 (Nat.le_add_left 1 D)
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hN1
  have htg1 : tg + 1 ≤ (M_t + 1) * P := by
    have : (M_t + 1) * P = M_t * P + P := by ring
    omega
  have htf1 : tf_v + 1 ≤ (ctf + 1) * P := by
    have : (ctf + 1) * P = ctf * P + P := by ring
    omega
  have hsfQ : sf_v ≤ csf * Q := hsf.trans (Nat.mul_le_mul_left csf hPQ)
  have hktgQ : k * tg ≤ (k + 1) * M_t * Q := by
    calc k * tg ≤ k * (M_t * P) := Nat.mul_le_mul_left k htg
      _ = k * M_t * P := by ring
      _ ≤ (k + 1) * M_t * Q :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ k)) hPQ
  have hkQ : k ≤ k * Q := Nat.le_mul_of_pos_right k (by omega)
  have htfQ : tf_v ≤ ctf * Q := htf.trans (Nat.mul_le_mul_left ctf hPQ)
  have hspace : sf_v + (k * tg + k) + logN + logM + 1 ≤
      (csf + (k + 1) * M_t + k + ctf + 5) * Q := by
    have hlin : (csf + (k + 1) * M_t + k + ctf + 5) * Q =
        csf * Q + (k + 1) * M_t * Q + k * Q + Q + ctf * Q + 4 * Q := by ring
    rw [hlin]
    omega
  have hcube : (sf_v + (k * tg + k) + logN + logM + 1) ^ 3 ≤
      (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 * (N + 1) ^ (3 * D + 3) := by
    calc _ ≤ ((csf + (k + 1) * M_t + k + ctf + 5) * Q) ^ 3 := Nat.pow_le_pow_left hspace 3
      _ = (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 * Q ^ 3 := mul_pow _ _ _
      _ = (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 * (N + 1) ^ (3 * D + 3) := by
          dsimp only [Q]
          rw [← pow_mul, show (D + 1) * 3 = 3 * D + 3 by ring]
  have h12 : (tg + 1) * (tf_v + 1) ≤ (M_t + 1) * (ctf + 1) * (N + 1) ^ (2 * D) := by
    calc _ ≤ ((M_t + 1) * P) * ((ctf + 1) * P) := Nat.mul_le_mul htg1 htf1
      _ = (M_t + 1) * (ctf + 1) * (P * P) := by ring
      _ = (M_t + 1) * (ctf + 1) * (N + 1) ^ (2 * D) := by
          dsimp only [P]
          rw [← pow_add, show D + D = 2 * D by ring]
  have hprod : (tg + 1) * (tf_v + 1) * (N + 1) ^ 2 *
      (sf_v + (k * tg + k) + logN + logM + 1) ^ 3 ≤
      (M_t + 1) * (ctf + 1) * (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 * (N + 1) ^ (5 * D + 5) := by
    calc _ ≤ ((M_t + 1) * (ctf + 1) * (N + 1) ^ (2 * D)) * (N + 1) ^ 2 *
          ((csf + (k + 1) * M_t + k + ctf + 5) ^ 3 * (N + 1) ^ (3 * D + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h12) hcube
      _ = (M_t + 1) * (ctf + 1) * (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 *
          ((N + 1) ^ (2 * D) * (N + 1) ^ 2 * (N + 1) ^ (3 * D + 3)) := by ring
      _ = (M_t + 1) * (ctf + 1) * (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 *
          (N + 1) ^ (5 * D + 5) := by
          rw [← pow_add, ← pow_add, show 2 * D + 2 + (3 * D + 3) = 5 * D + 5 by ring]
  calc _ ≤ c_comp * ((M_t + 1) * (ctf + 1) *
        (csf + (k + 1) * M_t + k + ctf + 5) ^ 3 * (N + 1) ^ (5 * D + 5)) :=
        Nat.mul_le_mul_left c_comp hprod
    _ = _ := by ring

/-- Master hardness lemma: assuming `P ≠ NP`, no deterministic multi-tape Turing machine decides
every structured `f_SAT`-decoded EMB instance `mkStructuredEMB A k α` in time
`(|A| + 1)^{O(1)}`. -/
private theorem no_alg_on_structured_in_sat_polyTime (hPNeNP : PNeNP)
    (alg : DecodedEMBInstance → Bool)
    (halg : ∀ U, IsStructuredEMB U → (alg U = true ↔ U.IsYes fSAT))
    {C d k : ℕ} {State : Type} [Finite State] (tm : Turing.MultiTapeTM k Bool State)
    (htm : ∀ A k' α, SATCodeValid A k' α →
      tm.Computes (encDecodedEMB (mkStructuredEMB A k' α))
        (encBool (alg (mkStructuredEMB A k' α))) ∧
      tm.RunsInTime (encDecodedEMB (mkStructuredEMB A k' α))
        (C * ((encSATInstance A).length + 1) ^ d)) :
    False := by
  set encIn := encPair encSATInstance (encPair encUnary encUnary)
  let evalStruct : ValidSATTriple → Bool := fun q => alg (mkStructuredEMB q.1.1 q.1.2.1 q.1.2.2)
  have hf_poly : ComputableInPolyTime safeTriple encIn encMkStructured :=
    computableInPolyTime_safeTriple
  obtain ⟨tf, sf, htf_poly, hsf_poly, hf_ts⟩ := hf_poly
  have hg_ts : ComputableInTimeAndSpace evalStruct encMkStructured encBool
      (fun q => C * ((encSATInstance q.1.1).length + 1) ^ d)
      (fun q => k * (C * ((encSATInstance q.1.1).length + 1) ^ d) + k) := by
    refine ⟨k, State, inferInstance, tm, fun q => ?_⟩
    obtain ⟨hc, ht⟩ := htm q.1.1 q.1.2.1 q.1.2.2 q.2
    refine ⟨hc, ht, ?_⟩
    exact runsInSpace_of_halted (runsInTime_iff_halted.mp ht)
      ((Turing.MultiTapeNTM.RunPath.space_le_mul_time_add_one
        (.ofDeterministic tm _ (C * ((encSATInstance q.1.1).length + 1) ^ d))).trans_eq
        (Nat.mul_add_one _ _))
  obtain ⟨c_comp, hcomp⟩ := ComputableInTimeAndSpace.comp_space hf_ts hg_ts
  obtain ⟨ctf, dtf, htf_le⟩ := Cslib.polynomiallyBounded_iff_le.mp htf_poly
  obtain ⟨csf, dsf, hsf_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hsf_poly
  set K0 := (encSATInstance ⟨1, []⟩).length + 1
  set D := max d (max dtf dsf)
  set M_t := (C + 1) * (K0 + 1) ^ d
  have hcomp_poly : ComputableInPolyTime (evalStruct ∘ safeTriple) encIn encBool := by
    refine ComputableInTimeAndSpace.computableInPolyTime
      (t := fun N => c_comp * ((M_t + 1) * (ctf + 1) *
        (csf + (k + 1) * M_t + k + ctf + 5) ^ 3) * (N + 1) ^ (5 * D + 5))
      (Cslib.polynomiallyBounded_iff_le.mpr
        ⟨c_comp * ((M_t + 1) * (ctf + 1) * (csf + (k + 1) * M_t + k + ctf + 5) ^ 3),
          5 * D + 5, fun _ => le_rfl⟩)
      (hcomp.mono (fun p => ?_) (fun _ => le_rfl))
    set N := (encIn p).length
    have hA_le_N : (encSATInstance p.1).length ≤ N := by
      change (encSATInstance p.1).length ≤
        (encPair encSATInstance (encPair encUnary encUnary) p).length
      rw [length_encPair]
      omega
    have hsafeA : (encSATInstance (safeTriple p).1.1).length + 1 ≤ (K0 + 1) * (N + 1) := by
      dsimp only [safeTriple, defaultValidTriple]
      split_ifs
      · calc (encSATInstance p.1).length + 1 ≤ N + 1 := Nat.add_le_add_right hA_le_N 1
          _ = 1 * (N + 1) := (one_mul _).symm
          _ ≤ (K0 + 1) * (N + 1) := Nat.mul_le_mul_right _ (by omega)
      · calc (encSATInstance ⟨1, []⟩).length + 1 = K0 := rfl
          _ ≤ (K0 + 1) * 1 := by omega
          _ ≤ (K0 + 1) * (N + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos N)
    have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
    have htg_le : C * ((encSATInstance (safeTriple p).1.1).length + 1) ^ d ≤
        M_t * (N + 1) ^ D := by
      calc C * ((encSATInstance (safeTriple p).1.1).length + 1) ^ d
          ≤ C * ((K0 + 1) * (N + 1)) ^ d :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsafeA d)
        _ = C * (K0 + 1) ^ d * (N + 1) ^ d := by rw [mul_pow, mul_assoc]
        _ ≤ M_t * (N + 1) ^ D :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ C))
              (Nat.pow_le_pow_right hN1 (le_max_left _ _))
    have htf_b : tf N ≤ ctf * (N + 1) ^ D :=
      (htf_le N).trans (Nat.mul_le_mul_left ctf
        (Nat.pow_le_pow_right hN1 ((le_max_left _ _).trans (le_max_right _ _))))
    have hsf_b : sf N ≤ csf * (N + 1) ^ D :=
      (hsf_le N).trans (Nat.mul_le_mul_left csf
        (Nat.pow_le_pow_right hN1 ((le_max_right _ _).trans (le_max_right _ _))))
    have hlogN : (encNat (N + 1)).length ≤ N + 1 :=
      length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
    have hlogM : (encNat ((encMkStructured (safeTriple p)).length + 1)).length ≤ tf N + 1 :=
      (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans
        (Nat.add_le_add_right (hf_ts.length_le p) 1)
    exact comp_space_poly_arith htg_le htf_b hsf_b hlogN hlogM
  have hSAT_P : SAT ∈ P encCNF :=
    sat_mem_P_of_structured_decider (evalStruct ∘ safeTriple) hcomp_poly fun A k' α hvalid => by
      have hb : validTripleBool (A, k', α) = true := (validTripleBool_eq_true_iff _).mpr hvalid
      change alg (mkStructuredEMB (safeTriple (A, k', α)).1.1 (safeTriple (A, k', α)).1.2.1
        (safeTriple (A, k', α)).1.2.2) = true ↔ (mkStructuredEMB A k' α).IsYes fSAT
      simp only [safeTriple, hb, ↓reduceDIte]
      exact halg (mkStructuredEMB A k' α) (mkStructuredEMB_isStructured hvalid)
  exact sat_not_mem_P_of_PNeNP hPNeNP hSAT_P

/-- **Lemma 4.7 (`lem:SAT`)** (full-instance encoding version): assuming `P ≠ NP`, there is no
algorithm deciding every structured `f_SAT`-decoded EMB instance `U = (I, c, T)` in time
`(|U| + 1)^{O(1)}`. -/
theorem no_polytime_structured_fSAT_EMB_full (hPNeNP : PNeNP) :
    ¬ ∃ (alg : DecodedEMBInstance → Bool) (C d k : ℕ) (State : Type) (_ : Finite State)
        (tm : Turing.MultiTapeTM k Bool State),
      (∀ U, IsStructuredEMB U → (alg U = true ↔ U.IsYes fSAT)) ∧
      (∀ U, IsStructuredEMB U →
        tm.Computes (encDecodedEMB U) (encBool (alg U)) ∧
        tm.RunsInTime (encDecodedEMB U) (C * ((encDecodedEMB U).length + 1) ^ d)) := by
  rintro ⟨alg, C, d, k, State, hfin, tm, halg, htm⟩
  obtain ⟨pmk, hpmk⟩ := computableInPolyTime_mkStructuredEMB.polyBounded_length.exists_polynomial
  obtain ⟨cmk, dmk, hcmk⟩ := poly_bound_of_polynomial pmk
  refine no_alg_on_structured_in_sat_polyTime hPNeNP alg halg
    (C := C * (cmk * 7 ^ dmk + 1) ^ d) (d := 2 * dmk * d) tm ?_
  intro A k' α hvalid
  obtain ⟨hc, ht⟩ := htm (mkStructuredEMB A k' α) (mkStructuredEMB_isStructured hvalid)
  refine ⟨hc, ht.mono ?_⟩
  have hcode_le : (encSATCode (A, k', α)).length + 1 ≤ 7 * ((encSATInstance A).length + 1) ^ 2 := by
    have h1 := length_encSATCode_le A k' α hvalid
    have h2 : 1 ≤ ((encSATInstance A).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have hU_le : (encDecodedEMB (mkStructuredEMB A k' α)).length + 1 ≤
      (cmk * 7 ^ dmk + 1) * ((encSATInstance A).length + 1) ^ (2 * dmk) := by
    have h1 : (encDecodedEMB (mkStructuredEMB A k' α)).length ≤
        cmk * ((encSATCode (A, k', α)).length + 1) ^ dmk := by
      have hlen_eq : (encPair encSATInstance (encPair encNat encNat) (A, k', α)).length =
          (encSATCode (A, k', α)).length := congrArg List.length (encSATCode_apply _).symm
      rw [← hlen_eq]
      exact (hpmk (A, k', α)).trans (hcmk _)
    have h2 : ((encSATCode (A, k', α)).length + 1) ^ dmk ≤
        7 ^ dmk * ((encSATInstance A).length + 1) ^ (2 * dmk) := by
      calc _ ≤ (7 * ((encSATInstance A).length + 1) ^ 2) ^ dmk :=
            Nat.pow_le_pow_left hcode_le dmk
        _ = 7 ^ dmk * (((encSATInstance A).length + 1) ^ 2) ^ dmk := mul_pow _ _ _
        _ = 7 ^ dmk * ((encSATInstance A).length + 1) ^ (2 * dmk) := by rw [← pow_mul]
    have h3 : 1 ≤ ((encSATInstance A).length + 1) ^ (2 * dmk) :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h4 : cmk * ((encSATCode (A, k', α)).length + 1) ^ dmk ≤
        cmk * 7 ^ dmk * ((encSATInstance A).length + 1) ^ (2 * dmk) := by
      calc _ ≤ cmk * (7 ^ dmk * ((encSATInstance A).length + 1) ^ (2 * dmk)) :=
            Nat.mul_le_mul_left cmk h2
        _ = cmk * 7 ^ dmk * ((encSATInstance A).length + 1) ^ (2 * dmk) := by ring
    nlinarith
  calc C * ((encDecodedEMB (mkStructuredEMB A k' α)).length + 1) ^ d
      ≤ C * ((cmk * 7 ^ dmk + 1) * ((encSATInstance A).length + 1) ^ (2 * dmk)) ^ d :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hU_le d)
    _ = C * (cmk * 7 ^ dmk + 1) ^ d * (((encSATInstance A).length + 1) ^ (2 * dmk)) ^ d := by
        rw [mul_pow, mul_assoc]
    _ = C * (cmk * 7 ^ dmk + 1) ^ d * ((encSATInstance A).length + 1) ^ (2 * dmk * d) := by
        rw [← pow_mul]

/-- **Lemma 4.7 (`lem:SAT`)**: Assuming `P ≠ NP`, there is no algorithm deciding every structured
`f_SAT`-decoded EMB instance `U = (I, c, T)` in time `(|I| + 1)^{O(1)}`. -/
theorem no_polytime_structured_fSAT_EMB (hPNeNP : PNeNP) :
    ¬ ∃ (alg : DecodedEMBInstance → Bool) (C d k : ℕ) (State : Type) (_ : Finite State)
        (tm : Turing.MultiTapeTM k Bool State),
      (∀ U, IsStructuredEMB U → (alg U = true ↔ U.IsYes fSAT)) ∧
      (∀ U, IsStructuredEMB U →
        tm.Computes (encDecodedEMB U) (encBool (alg U)) ∧
        tm.RunsInTime (encDecodedEMB U) (C * (U.code.length + 1) ^ d)) := by
  rintro ⟨alg, C, d, k, State, hfin, tm, halg, htm⟩
  refine no_polytime_structured_fSAT_EMB_full hPNeNP ⟨alg, C, d, k, State, hfin, tm, halg, ?_⟩
  intro U hU
  obtain ⟨hc, ht⟩ := htm U hU
  refine ⟨hc, ht.mono ?_⟩
  have hcode_le : U.code.length ≤ (encDecodedEMB U).length := by
    rw [encDecodedEMB_apply, length_encPair]
    simp only [encBits_apply]
    omega
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hcode_le 1) d)

/-! ### Theorems 4.8 and 4.2 (`thm:embD`, `thm:embA`) -/

/-- Strengthened Theorem 4.8 (`thm:embD`) including the code length `|I| + 1` in the time bound:
assuming `P ≠ NP`, no algorithm decides `f_SAT`-decoded EMB in time
`((|I| + 1) * n * (T + 2) * m)^{O(1)}`. -/
theorem no_pseudopoly_fSAT_EMB_with_code (hPNeNP : PNeNP) :
    ¬ ∃ (alg : DecodedEMBInstance → Bool) (C d k : ℕ) (State : Type) (_ : Finite State)
        (tm : Turing.MultiTapeTM k Bool State),
      (∀ U, alg U = true ↔ U.IsYes fSAT) ∧
      (∀ U,
        tm.Computes (encDecodedEMB U) (encBool (alg U)) ∧
        tm.RunsInTime (encDecodedEMB U)
          (C * ((U.code.length + 1) * U.nParam fSAT * (U.target + 2) * U.mParam fSAT) ^ d)) := by
  rintro ⟨alg, C, d, k, State, hfin, tm, halg, htm⟩
  refine no_alg_on_structured_in_sat_polyTime hPNeNP alg (fun U _ => halg U)
    (C := C * 42 ^ d) (d := 7 * d) tm ?_
  intro A k' α hvalid
  set U := mkStructuredEMB A k' α
  obtain ⟨hc, ht⟩ := htm U
  refine ⟨hc, ht.mono ?_⟩
  set L := (encSATInstance A).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hnA : A.numVars ≤ (encSATInstance A).length := numVars_le_length_encSATInstance A
  have hcode : U.code.length + 1 ≤ 7 * L ^ 2 := by
    have h1 : (encSATCode (A, k', α)).length ≤ 6 * L ^ 2 := length_encSATCode_le A k' α hvalid
    have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
    rw [show U.code = encSATCode (A, k', α) from mkStructuredEMB_code A k' α]
    omega
  have hnP : U.nParam fSAT ≤ L := by
    rw [DecodedEMBInstance.nParam_eq,
      show U.code = encSATCode (A, k', α) from mkStructuredEMB_code A k' α,
      fSAT_ground_encSATCode A k' α hvalid, card_groundSet]
    omega
  have hTP : U.target + 2 ≤ 3 * L ^ 2 := by
    rw [show U.target = α from mkStructuredEMB_target A k' α]
    have hα : α ≤ A.numVars ^ 2 := ((satCodeValid_iff A k' α).mp hvalid).2.2.2
    have hsq : A.numVars ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
    omega
  have hmP : U.mParam fSAT ≤ 2 * L ^ 2 := by
    rw [DecodedEMBInstance.mParam_eq,
      show U.code = encSATCode (A, k', α) from mkStructuredEMB_code A k' α,
      fSAT_ground_encSATCode A k' α hvalid]
    have hsum : ∑ e ∈ groundSet A.numVars, U.weight e = setSum (groundSet A.numVars) := by
      rw [setSum_eq]
      exact Finset.sum_congr rfl fun e he => mkStructuredEMB_weight he
    rw [hsum]
    have hle := setSum_le_sq_of_subset_groundSet (Finset.Subset.rfl : groundSet A.numVars ⊆ _)
    have hsq : A.numVars ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
    omega
  have hprod : (U.code.length + 1) * U.nParam fSAT * (U.target + 2) * U.mParam fSAT ≤
      42 * L ^ 7 := by
    calc _ ≤ (7 * L ^ 2) * L * (3 * L ^ 2) * (2 * L ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcode hnP) hTP) hmP
      _ = 42 * L ^ 7 := by ring
  calc C * ((U.code.length + 1) * U.nParam fSAT * (U.target + 2) * U.mParam fSAT) ^ d
      ≤ C * (42 * L ^ 7) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hprod d)
    _ = C * 42 ^ d * (L ^ 7) ^ d := by rw [mul_pow, mul_assoc]
    _ = C * 42 ^ d * L ^ (7 * d) := by rw [← pow_mul]

/-- **Theorem 4.8 (`thm:embD`)**: Assuming `P ≠ NP`, there is no algorithm for `f_SAT`-decoded
EMB that runs in time `(n * (T + 2) * m)^{O(1)}` on every `f_SAT`-decoded EMB instance
`U = (I, c, T)`, where `n = |E_{f_SAT(I)}| + 1` and `m = c(E_{f_SAT(I)}) + 1`. -/
theorem no_pseudopoly_fSAT_EMB (hPNeNP : PNeNP) :
    ¬ ∃ (alg : DecodedEMBInstance → Bool) (C d k : ℕ) (State : Type) (_ : Finite State)
        (tm : Turing.MultiTapeTM k Bool State),
      (∀ U, alg U = true ↔ U.IsYes fSAT) ∧
      (∀ U,
        tm.Computes (encDecodedEMB U) (encBool (alg U)) ∧
        tm.RunsInTime (encDecodedEMB U)
          (C * (U.nParam fSAT * (U.target + 2) * U.mParam fSAT) ^ d)) := by
  rintro ⟨alg, C, d, k, State, hfin, tm, halg, htm⟩
  refine no_pseudopoly_fSAT_EMB_with_code hPNeNP ⟨alg, C, d, k, State, hfin, tm, halg, ?_⟩
  intro U
  obtain ⟨hc, ht⟩ := htm U
  refine ⟨hc, ht.mono ?_⟩
  have h1 : U.nParam fSAT * (U.target + 2) * U.mParam fSAT ≤
      (U.code.length + 1) * U.nParam fSAT * (U.target + 2) * U.mParam fSAT := by
    have hpos : 1 ≤ U.code.length + 1 := Nat.succ_pos _
    calc U.nParam fSAT * (U.target + 2) * U.mParam fSAT
        = 1 * U.nParam fSAT * (U.target + 2) * U.mParam fSAT := by ring
      _ ≤ (U.code.length + 1) * U.nParam fSAT * (U.target + 2) * U.mParam fSAT :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos))
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 d)

/-- **Theorem 4.2 (`thm:embA`)**: Assuming `P ≠ NP`, there exists a matroid decoder `f` such that
there is no algorithm for `f`-decoded EMB running in pseudo-polynomial time
`(n * (T + 2) * m)^{O(1)}`. -/
theorem exists_decoder_no_pseudopoly_EMB (hPNeNP : PNeNP) :
    ∃ f : MatroidDecoder,
      ¬ ∃ (alg : DecodedEMBInstance → Bool) (C d k : ℕ) (State : Type) (_ : Finite State)
          (tm : Turing.MultiTapeTM k Bool State),
        (∀ U, alg U = true ↔ U.IsYes f) ∧
        (∀ U,
          tm.Computes (encDecodedEMB U) (encBool (alg U)) ∧
          tm.RunsInTime (encDecodedEMB U)
            (C * (U.nParam f * (U.target + 2) * U.mParam f) ^ d)) :=
  ⟨fSAT, no_pseudopoly_fSAT_EMB hPNeNP⟩

/-! ### `f`-decoded `P`-MOL, Lemma 4.9 (`thm:mainD`), and Theorem 4.3 (`thm:mainA`) -/

/-- An integer-valued `f`-decoded `P`-MOL instance `X = (I, v, w, L)` (`main.tex:1183–1188`).
Ruling out an FPTAS on integer-valued instances is strictly stronger than ruling it out on
arbitrary `ℝ≥0`-valued instances. -/
@[ext]
structure DecodedMOLInstance where
  /-- Bitstring `I ∈ {0,1}^*` decoded by `f`. -/
  code : List Bool
  /-- Explicit value table encoding `v : E_{f(I)} → ℕ ⊆ ℝ≥0`. -/
  values : List (ℕ × ℕ)
  /-- Explicit weight table encoding `w : E_{f(I)} → ℕ ⊆ ℝ≥0`. -/
  weights : List (ℕ × ℕ)
  /-- Nonnegative integer linear constraint bound `L ∈ ℕ ⊆ ℝ≥0`. -/
  bound : ℕ

/-- Canonical bitstring encoding of a `DecodedMOLInstance`. -/
def encDecodedMOL : DecodedMOLInstance ↪ List Bool where
  toFun X :=
    encPair encBits
      (encPair (encList (encPair encNat encNat))
        (encPair (encList (encPair encNat encNat)) encNat))
      (X.code, X.values, X.weights, X.bound)
  inj' X Y h := by
    have hp := (encPair encBits
      (encPair (encList (encPair encNat encNat))
        (encPair (encList (encPair encNat encNat)) encNat))).injective h
    exact DecodedMOLInstance.ext (congrArg Prod.fst hp)
      (congrArg (fun p => p.2.1) hp)
      (congrArg (fun p => p.2.2.1) hp)
      (congrArg (fun p => p.2.2.2) hp)

namespace DecodedMOLInstance

/-- Objective value `v(e)` of element `e` in `X`. -/
def value (X : DecodedMOLInstance) (e : ℕ) : ℕ :=
  assocLookup X.values e

/-- Weight `w(e)` of element `e` in `X`. -/
def weight (X : DecodedMOLInstance) (e : ℕ) : ℕ :=
  assocLookup X.weights e

/-- Underlying `MOLInstance` decoded from `X` via matroid decoder `f`. -/
def toMOL (f : MatroidDecoder) (X : DecodedMOLInstance) : MOLInstance where
  ground := f.ground X.code
  matroid := f.matroid X.code
  ground_eq := f.ground_eq X.code
  value := fun e => (X.value e : ℝ≥0)
  weight := fun e => (X.weight e : ℝ≥0)
  bound := (X.bound : ℝ≥0)

@[simp]
theorem toMOL_ground (f : MatroidDecoder) (X : DecodedMOLInstance) :
    (X.toMOL f).ground = f.ground X.code := by
  rfl

@[simp]
theorem toMOL_matroid (f : MatroidDecoder) (X : DecodedMOLInstance) :
    (X.toMOL f).matroid = f.matroid X.code := by
  rfl

@[simp]
theorem toMOL_value (f : MatroidDecoder) (X : DecodedMOLInstance) (e : ℕ) :
    (X.toMOL f).value e = (X.value e : ℝ≥0) := by
  rfl

@[simp]
theorem toMOL_weight (f : MatroidDecoder) (X : DecodedMOLInstance) (e : ℕ) :
    (X.toMOL f).weight e = (X.weight e : ℝ≥0) := by
  rfl

@[simp]
theorem toMOL_bound (f : MatroidDecoder) (X : DecodedMOLInstance) :
    (X.toMOL f).bound = (X.bound : ℝ≥0) := by
  rfl

end DecodedMOLInstance

/-- Existence of a deterministic Fully PTAS for `f`-decoded `P`-MOL (`main.tex:292, 1204, 1337`):
a single polynomial-time Turing machine taking unary inverse accuracy `k ≥ 1` (representing
`ε = 1 / k`) and an instance `X` that returns a `(1 + 1/k)`-approximate solution whenever `X`
has a solution, and `none` otherwise. -/
def HasDecodedFPTAS (f : MatroidDecoder) (P : MOLParam) : Prop :=
  ∃ solve : ℕ × DecodedMOLInstance → Option (Finset ℕ),
    ComputableInPolyTime solve (encPair encUnary encDecodedMOL) (encOption encFinset) ∧
    ∀ (k : ℕ), 0 < k → ∀ X : DecodedMOLInstance,
      ((X.toMOL f).HasSolution P →
        ∃ S : Finset ℕ, solve (k, X) = some S ∧
          (X.toMOL f).IsApproxSolution P (1 + 1 / (k : ℝ)) S) ∧
      (¬ (X.toMOL f).HasSolution P → solve (k, X) = none)

/-- Sharpness / non-vacuity witness (`main.tex:301`): for the excluded trivial parameter
`P = (min, IS, ≤)`, every matroid decoder `f` admits an exact polynomial-time algorithm (hence an
FPTAS) that simply returns `∅`. -/
theorem hasDecodedFPTAS_trivial_MOL (f : MatroidDecoder) :
    HasDecodedFPTAS f ⟨.min, .is, .le⟩ := by
  refine ⟨fun _ => some ∅, ComputableInPolyTime.const (some ∅), fun k hk X => ?_⟩
  have hsol_empty : (X.toMOL f).IsSolution ⟨.min, .is, .le⟩ ∅ := by
    rw [MOLInstance.isSolution_iff, MOLInstance.satisfiesMatroid_is_iff,
      MOLInstance.satisfiesLin_le_iff]
    exact ⟨by simp, by simp⟩
  constructor
  · intro _
    refine ⟨∅, rfl, MOLInstance.isApproxSolution_iff.mpr ⟨hsol_empty, fun D _ => ?_⟩⟩
    have h0 : (X.toMOL f).objVal ∅ = 0 := by simp [MOLInstance.objVal_eq]
    have hD : 0 ≤ (X.toMOL f).objVal D := by
      rw [MOLInstance.objVal_eq]
      exact Finset.sum_nonneg fun e _ => NNReal.coe_nonneg _
    have hfac : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
    simpa [h0] using mul_nonneg hfac hD
  · intro hno
    exact absurd (MOLInstance.hasSolution_iff.mpr ⟨∅, hsol_empty⟩) hno

/-- Two `MOLInstance`s with identical matroid, ground set, bound, and element values/weights on
the ground set have identical feasible solutions and approximate solutions. -/
private theorem molInstance_equiv_of_agree_on_ground {P : MOLParam} {M₁ M₂ : MOLInstance}
    (hM : M₁.matroid = M₂.matroid) (hB : M₁.bound = M₂.bound)
    (hV : ∀ e ∈ M₁.ground, M₁.value e = M₂.value e)
    (hW : ∀ e ∈ M₁.ground, M₁.weight e = M₂.weight e) :
    (∀ S, M₁.IsSolution P S ↔ M₂.IsSolution P S) ∧
    (M₁.HasSolution P ↔ M₂.HasSolution P) ∧
    (∀ ρ S, M₁.IsApproxSolution P ρ S ↔ M₂.IsApproxSolution P ρ S) := by
  have hmat : ∀ S, M₁.SatisfiesMatroid P.constraint S ↔ M₂.SatisfiesMatroid P.constraint S := by
    intro S
    cases P.constraint <;>
      simp [MOLInstance.satisfiesMatroid_is_iff, MOLInstance.satisfiesMatroid_bases_iff, hM]
  have hsol : ∀ S, M₁.IsSolution P S ↔ M₂.IsSolution P S := by
    intro S
    rw [MOLInstance.isSolution_iff, MOLInstance.isSolution_iff, hmat S]
    refine and_congr_right fun hm => ?_
    have hm1 : M₁.SatisfiesMatroid P.constraint S := (hmat S).mpr hm
    have hsub : S ⊆ M₁.ground := by
      have hind : M₁.matroid.Indep (S : Set ℕ) := by
        cases hc : P.constraint
        · rw [hc, MOLInstance.satisfiesMatroid_is_iff] at hm1; exact hm1
        · rw [hc, MOLInstance.satisfiesMatroid_bases_iff] at hm1; exact hm1.indep
      have hSE := hind.subset_ground
      rw [M₁.ground_eq] at hSE
      exact Finset.coe_subset.mp hSE
    have hsum : ∑ e ∈ S, M₁.weight e = ∑ e ∈ S, M₂.weight e :=
      Finset.sum_congr rfl fun e he => hW e (hsub he)
    cases P.rel <;>
      simp [MOLInstance.satisfiesLin_le_iff, MOLInstance.satisfiesLin_ge_iff, hsum, hB]
  have hobj : ∀ S, M₁.IsSolution P S → M₁.objVal S = M₂.objVal S := by
    intro S hS
    have hsub := M₁.subset_ground_of_isSolution hS
    rw [MOLInstance.objVal_eq, MOLInstance.objVal_eq]
    exact Finset.sum_congr rfl fun e he => congrArg NNReal.toReal (hV e (hsub he))
  have hhas : M₁.HasSolution P ↔ M₂.HasSolution P := by
    rw [MOLInstance.hasSolution_iff, MOLInstance.hasSolution_iff]
    exact exists_congr hsol
  refine ⟨hsol, hhas, fun ρ S => ?_⟩
  rw [MOLInstance.isApproxSolution_iff, MOLInstance.isApproxSolution_iff]
  constructor
  · rintro ⟨hS, hall⟩
    refine ⟨(hsol S).mp hS, fun D hD => ?_⟩
    have hD1 := (hsol D).mpr hD
    have h := hall D hD1
    rw [← hobj S hS, ← hobj D hD1]
    exact h
  · rintro ⟨hS, hall⟩
    have hS1 := (hsol S).mpr hS
    refine ⟨hS1, fun D hD => ?_⟩
    have h := hall D ((hsol D).mp hD)
    rw [hobj S hS1, hobj D hD]
    exact h

/-- Monotonicity of `IsApproxSolution` in the approximation factor `ρ₁ ≤ ρ₂`. -/
private theorem isApproxSolution_mono {P : MOLParam} {M : MOLInstance} {ρ₁ ρ₂ : ℝ} {S : Finset ℕ}
    (h1 : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) (hS : M.IsApproxSolution P ρ₁ S) :
    M.IsApproxSolution P ρ₂ S := by
  rw [MOLInstance.isApproxSolution_iff] at hS ⊢
  refine ⟨hS.1, fun D hD => ?_⟩
  have h := hS.2 D hD
  have hD0 : 0 ≤ M.objVal D := by
    rw [MOLInstance.objVal_eq]
    exact Finset.sum_nonneg fun e _ => NNReal.coe_nonneg _
  rcases P with ⟨opt, con, rel⟩
  cases opt
  · dsimp only at h ⊢
    exact (div_le_div_of_nonneg_left hD0 h1 hle).trans h
  · dsimp only at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right hle hD0)

/-- Construct the reduced `f_SAT`-decoded `P`-MOL instance `X = (I, v_J, w_{J,P}, L_{J,P})`
from an `f_SAT`-decoded EMB instance `U` (`main.tex:1345`). -/
private def reducedDecodedMOL (P : MOLParam) (U : DecodedEMBInstance) : DecodedMOLInstance :=
  let E := fSAT.ground U.code
  let elts := E.sort (· ≤ ·)
  let totalW := assocWeightSum U.weights E
  let H := if 1 ≤ totalW then 2 * totalW else 2
  let rk := fSATRank U.code
  { code := U.code
    values := elts.map fun e => (e, H + assocLookup U.weights e)
    weights := elts.map fun e =>
      (e, if P.auxD = 0 then H + assocLookup U.weights e else H - assocLookup U.weights e)
    bound := if P.auxD = 0 then rk * H + U.target else rk * H - U.target }

private theorem computableInPolyTime_reducedDecodedMOL (P : MOLParam) :
    ComputableInPolyTime (reducedDecodedMOL P) encDecodedEMB encDecodedMOL := by
  have hcode := DecodedEMBInstance.computableInPolyTime_code
  have hw := DecodedEMBInstance.computableInPolyTime_weights
  have hT := DecodedEMBInstance.computableInPolyTime_target
  have hE : ComputableInPolyTime (fun U : DecodedEMBInstance => fSAT.ground U.code)
      encDecodedEMB encFinset :=
    fSAT.computableInPolyTime_ground.comp hcode
  have helts : ComputableInPolyTime
      (fun U : DecodedEMBInstance => (fSAT.ground U.code).sort (· ≤ ·))
      encDecodedEMB (encList encNat) :=
    computableInPolyTime_finset_sort.comp hE
  have htot : ComputableInPolyTime
      (fun U : DecodedEMBInstance => assocWeightSum U.weights (fSAT.ground U.code))
      encDecodedEMB encNat :=
    computableInPolyTime_assocWeightSum.comp (hw.prod hE)
  have hH : ComputableInPolyTime
      (fun U : DecodedEMBInstance =>
        if 1 ≤ assocWeightSum U.weights (fSAT.ground U.code) then
          2 * assocWeightSum U.weights (fSAT.ground U.code)
        else 2)
      encDecodedEMB encNat :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) htot)
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod htot))
      (ComputableInPolyTime.const 2)
  have hrk : ComputableInPolyTime (fun U : DecodedEMBInstance => fSATRank U.code)
      encDecodedEMB encNat :=
    computableInPolyTime_fSATRank.comp hcode
  set encPar := encPair (encList (encPair encNat encNat)) encNat
  have hpar : ComputableInPolyTime
      (fun U : DecodedEMBInstance =>
        (U.weights, if 1 ≤ assocWeightSum U.weights (fSAT.ground U.code) then
          2 * assocWeightSum U.weights (fSAT.ground U.code) else 2))
      encDecodedEMB encPar :=
    hw.prod hH
  have hval_step : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => (q.2, q.1.2 + assocLookup q.1.1 q.2))
      (encPair encPar encNat) (encPair encNat encNat) := by
    have hq1 := ComputableInPolyTime.fst encPar encNat
    have hq2 := ComputableInPolyTime.snd encPar encNat
    have hl := computableInPolyTime_assocLookup.comp ((ComputableInPolyTime.fst' hq1).prod hq2)
    exact hq2.prod (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd' hq1) hl)
  have hvals := ComputableInPolyTime.mapWith hval_step hpar helts
  have hwt_step : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ =>
        (q.2, if P.auxD = 0 then q.1.2 + assocLookup q.1.1 q.2
              else q.1.2 - assocLookup q.1.1 q.2))
      (encPair encPar encNat) (encPair encNat encNat) := by
    have hq1 := ComputableInPolyTime.fst encPar encNat
    have hq2 := ComputableInPolyTime.snd encPar encNat
    have hl := computableInPolyTime_assocLookup.comp ((ComputableInPolyTime.fst' hq1).prod hq2)
    have hadd := ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd' hq1) hl
    have hsub := ComputableInPolyTime.binary_sub' (ComputableInPolyTime.snd' hq1) hl
    by_cases hd : P.auxD = 0
    · simpa [hd] using hq2.prod hadd
    · simpa [hd] using hq2.prod hsub
  have hwts := ComputableInPolyTime.mapWith hwt_step hpar helts
  have hrkH : ComputableInPolyTime
      (fun U : DecodedEMBInstance =>
        fSATRank U.code *
          if 1 ≤ assocWeightSum U.weights (fSAT.ground U.code) then
            2 * assocWeightSum U.weights (fSAT.ground U.code) else 2)
      encDecodedEMB encNat :=
    ComputableInPolyTime.binary_mul.comp (hrk.prod hH)
  have hbound : ComputableInPolyTime
      (fun U : DecodedEMBInstance =>
        let H := if 1 ≤ assocWeightSum U.weights (fSAT.ground U.code) then
          2 * assocWeightSum U.weights (fSAT.ground U.code) else 2
        if P.auxD = 0 then fSATRank U.code * H + U.target else fSATRank U.code * H - U.target)
      encDecodedEMB encNat := by
    by_cases hd : P.auxD = 0
    · simpa [hd] using ComputableInPolyTime.binary_add' hrkH hT
    · simpa [hd] using ComputableInPolyTime.binary_sub' hrkH hT
  exact ComputableInPolyTime.of_enc_eq (hcode.prod (hvals.prod (hwts.prod hbound))) fun _ => rfl

private theorem reducedDecodedMOL_equiv (P : MOLParam) (U : DecodedEMBInstance) :
    (∀ S, ((reducedDecodedMOL P U).toMOL fSAT).IsSolution P S ↔
      ((U.toEMB fSAT).reduce P).IsSolution P S) ∧
    (((reducedDecodedMOL P U).toMOL fSAT).HasSolution P ↔
      ((U.toEMB fSAT).reduce P).HasSolution P) ∧
    (∀ ρ S, ((reducedDecodedMOL P U).toMOL fSAT).IsApproxSolution P ρ S ↔
      ((U.toEMB fSAT).reduce P).IsApproxSolution P ρ S) := by
  set J := U.toEMB fSAT
  have hJ_target : J.target = U.target := U.toEMB_target fSAT
  have hJ_weight : ∀ e, J.weight e = assocLookup U.weights e := fun e => by
    rw [show J.weight e = U.weight e from congrFun (U.toEMB_weight fSAT) e,
      DecodedEMBInstance.weight_eq]
  have hsum_eq : assocWeightSum U.weights (fSAT.ground U.code) =
      ∑ e ∈ fSAT.ground U.code, U.weight e := by
    rw [assocWeightSum_eq]
    exact Finset.sum_congr rfl fun e _ => (DecodedEMBInstance.weight_eq U e).symm
  have hH_eq :
      (if 1 ≤ assocWeightSum U.weights (fSAT.ground U.code) then
        2 * assocWeightSum U.weights (fSAT.ground U.code) else 2) = J.scaleH := by
    rw [J.scaleH_eq, J.totalWeight_eq, DecodedEMBInstance.toEMB_ground,
      DecodedEMBInstance.toEMB_weight, hsum_eq]
    split_ifs with h
    · rw [max_eq_right h]
    · have : ∑ e ∈ fSAT.ground U.code, U.weight e ≤ 1 := by omega
      rw [max_eq_left this]
  have hrk_eq : fSATRank U.code = J.rank := by
    rw [J.rank_eq, DecodedEMBInstance.toEMB_matroid, fSATRank_eq_eRank_toNat]
  refine molInstance_equiv_of_agree_on_ground
    (by simp [reducedDecodedMOL, J])
    (?_) (?_) (?_)
  · simp only [DecodedMOLInstance.toMOL_bound, EMBInstance.reduce_bound, EMBInstance.redBoundNat_eq,
      reducedDecodedMOL, hH_eq, hrk_eq, hJ_target]
  · intro e he
    have he_sort : e ∈ (fSAT.ground U.code).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (by simpa [reducedDecodedMOL] using he)
    simp only [DecodedMOLInstance.toMOL_value, DecodedMOLInstance.value, reducedDecodedMOL,
      EMBInstance.reduce_value, EMBInstance.redValue_eq, hJ_weight]
    rw [assocLookup_map he_sort, hH_eq]
  · intro e he
    have he_sort : e ∈ (fSAT.ground U.code).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (by simpa [reducedDecodedMOL] using he)
    simp only [DecodedMOLInstance.toMOL_weight, DecodedMOLInstance.weight, reducedDecodedMOL,
      EMBInstance.reduce_weight, EMBInstance.redWeightNat_eq, hJ_weight]
    rw [assocLookup_map he_sort, hH_eq]

/-- **Lemma 4.9 (`thm:mainD`)**: Assuming `P ≠ NP`, for every non-trivial MOL parameter
`P ∈ 𝒬 = 𝒫 \ {(min, IS, ≤)}`, there is no Fully PTAS for `f_SAT`-decoded `P`-MOL. -/
theorem no_fptas_fSAT_MOL (hPNeNP : PNeNP) (P : MOLParam) (hP : P.IsNonTrivial) :
    ¬ HasDecodedFPTAS fSAT P := by
  rintro ⟨solve, hsolve_poly, hsolve_corr⟩
  -- Build a polynomial-time decider for structured `f_SAT`-EMB instances `(A, k, α)`.
  let eval : SATInstance × ℕ × ℕ → Bool := fun p =>
    let U := mkStructuredEMB p.1 p.2.1 p.2.2
    let E := fSAT.ground U.code
    let totalW := assocWeightSum U.weights E
    let H := if 1 ≤ totalW then 2 * totalW else 2
    let rk := fSATRank U.code
    let X := reducedDecodedMOL P U
    let kEps := 8 * (p.1.numVars + 1) * (p.2.2 + 1) * (p.1.numVars * p.1.numVars + 1)
    if rk * H < U.target then
      false
    else
      match solve (kEps, X) with
      | none => false
      | some S => decide (assocWeightSum X.values S = rk * H + U.target)
  have heval_poly :
      ComputableInPolyTime eval (encPair encSATInstance (encPair encUnary encUnary)) encBool := by
    set encIn := encPair encSATInstance (encPair encUnary encUnary)
    have hA : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1) encIn encSATInstance :=
      ComputableInPolyTime.fst encSATInstance (encPair encUnary encUnary)
    have hkα_u := ComputableInPolyTime.snd encSATInstance (encPair encUnary encUnary)
    have hk_u := ComputableInPolyTime.fst' hkα_u
    have hα_u := ComputableInPolyTime.snd' hkα_u
    have hn_u : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1.numVars) encIn encUnary :=
      SATInstance.computableInPolyTime_numVars.comp hA
    have hk := ComputableInPolyTime.unary_to_binary.comp hk_u
    have hα := ComputableInPolyTime.unary_to_binary.comp hα_u
    have hU : ComputableInPolyTime
        (fun p : SATInstance × ℕ × ℕ => mkStructuredEMB p.1 p.2.1 p.2.2) encIn encDecodedEMB :=
      computableInPolyTime_mkStructuredEMB.comp (hA.prod (hk.prod hα))
    have hcode := DecodedEMBInstance.computableInPolyTime_code.comp hU
    have hw := DecodedEMBInstance.computableInPolyTime_weights.comp hU
    have hT := DecodedEMBInstance.computableInPolyTime_target.comp hU
    have hE := fSAT.computableInPolyTime_ground.comp hcode
    have htot := computableInPolyTime_assocWeightSum.comp (hw.prod hE)
    have hH : ComputableInPolyTime
        (fun p : SATInstance × ℕ × ℕ =>
          let U := mkStructuredEMB p.1 p.2.1 p.2.2
          if 1 ≤ assocWeightSum U.weights (fSAT.ground U.code) then
            2 * assocWeightSum U.weights (fSAT.ground U.code) else 2)
        encIn encNat :=
      ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) htot)
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod htot))
        (ComputableInPolyTime.const 2)
    have hrk := computableInPolyTime_fSATRank.comp hcode
    have hrkH := ComputableInPolyTime.binary_mul.comp (hrk.prod hH)
    have hrkHT := ComputableInPolyTime.binary_add' hrkH hT
    have hguard := ComputableInPolyTime.binary_lt' hrkH hT
    have hX := (computableInPolyTime_reducedDecodedMOL P).comp hU
    have hkEps : ComputableInPolyTime
        (fun p : SATInstance × ℕ × ℕ =>
          8 * (p.1.numVars + 1) * (p.2.2 + 1) * (p.1.numVars * p.1.numVars + 1))
        encIn encUnary :=
      ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.const 8)
            (ComputableInPolyTime.unary_add' hn_u (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.unary_add' hα_u (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hn_u hn_u) (ComputableInPolyTime.const 1))
    have hres : ComputableInPolyTime
        (fun p : SATInstance × ℕ × ℕ =>
          solve (8 * (p.1.numVars + 1) * (p.2.2 + 1) * (p.1.numVars * p.1.numVars + 1),
            reducedDecodedMOL P (mkStructuredEMB p.1 p.2.1 p.2.2)))
        encIn (encOption encFinset) :=
      hsolve_poly.comp (hkEps.prod hX)
    have hXvals : ComputableInPolyTime
        (fun p : SATInstance × ℕ × ℕ =>
          (reducedDecodedMOL P (mkStructuredEMB p.1 p.2.1 p.2.2)).values)
        encIn (encList (encPair encNat encNat)) := by
      have hproj : ComputableInPolyTime DecodedMOLInstance.values encDecodedMOL
          (encList (encPair encNat encNat)) := by
        have hpair : ComputableInPolyTime
            (fun X : DecodedMOLInstance => (X.code, X.values, X.weights, X.bound))
            encDecodedMOL
            (encPair encBits
              (encPair (encList (encPair encNat encNat))
                (encPair (encList (encPair encNat encNat)) encNat))) :=
          ComputableInPolyTime.of_eq fun _ => rfl
        exact ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hpair)
      exact hproj.comp hX
    have hcheck : ComputableInPolyTime
        (fun q : (SATInstance × ℕ × ℕ) × Finset ℕ =>
          let U := mkStructuredEMB q.1.1 q.1.2.1 q.1.2.2
          let totalW := assocWeightSum U.weights (fSAT.ground U.code)
          let H := if 1 ≤ totalW then 2 * totalW else 2
          decide (assocWeightSum (reducedDecodedMOL P U).values q.2 =
            fSATRank U.code * H + U.target))
        (encPair encIn encFinset) encBool := by
      have hq1 := ComputableInPolyTime.fst encIn encFinset
      have hq2 := ComputableInPolyTime.snd encIn encFinset
      have hvalS := computableInPolyTime_assocWeightSum.comp ((hXvals.comp hq1).prod hq2)
      exact ComputableInPolyTime.decide_eq' hvalS (hrkHT.comp hq1)
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : SATInstance × ℕ × ℕ) (S : Finset ℕ) =>
        let U := mkStructuredEMB p.1 p.2.1 p.2.2
        let totalW := assocWeightSum U.weights (fSAT.ground U.code)
        let H := if 1 ≤ totalW then 2 * totalW else 2
        decide (assocWeightSum (reducedDecodedMOL P U).values S =
          fSATRank U.code * H + U.target))
      hres (ComputableInPolyTime.const false) hcheck
    have hfin := ComputableInPolyTime.ite_decide hguard (ComputableInPolyTime.const false) helim
    refine ComputableInPolyTime.of_enc_eq hfin fun p => ?_
    congr 1
    dsimp only [eval, Function.comp_def]
    split_ifs <;> first | rfl | (cases solve _ <;> rfl)
  have heval_corr : ∀ A k' α, SATCodeValid A k' α →
      (eval (A, k', α) = true ↔ (mkStructuredEMB A k' α).IsYes fSAT) := by
    intro A k' α hvalid
    set U := mkStructuredEMB A k' α
    set J := U.toEMB fSAT
    set E := fSAT.ground U.code
    set totalW := assocWeightSum U.weights E
    set H := if 1 ≤ totalW then 2 * totalW else 2
    set rk := fSATRank U.code
    set X := reducedDecodedMOL P U
    set kEps := 8 * (A.numVars + 1) * (α + 1) * (A.numVars * A.numVars + 1)
    have hkEps_pos : 0 < kEps := by positivity
    have hJ_target : J.target = U.target := U.toEMB_target fSAT
    have hJ_weight : ∀ e, J.weight e = assocLookup U.weights e := fun e => by
      rw [show J.weight e = U.weight e from congrFun (U.toEMB_weight fSAT) e,
        DecodedEMBInstance.weight_eq]
    have hsum_eq : totalW = ∑ e ∈ E, U.weight e := by
      rw [show totalW = assocWeightSum U.weights E from rfl, assocWeightSum_eq]
      exact Finset.sum_congr rfl fun e _ => (DecodedEMBInstance.weight_eq U e).symm
    have hH_eq : H = J.scaleH := by
      rw [J.scaleH_eq, J.totalWeight_eq, DecodedEMBInstance.toEMB_ground,
        DecodedEMBInstance.toEMB_weight]
      change (if 1 ≤ totalW then 2 * totalW else 2) = 2 * max 1 (∑ e ∈ E, U.weight e)
      rw [hsum_eq]
      split_ifs with h
      · rw [max_eq_right h]
      · have : ∑ e ∈ E, U.weight e ≤ 1 := by omega
        rw [max_eq_left this]
    have hrk_eq : rk = J.rank := by
      rw [J.rank_eq, DecodedEMBInstance.toEMB_matroid]
      exact fSATRank_eq_eRank_toNat U.code
    have hE_eq : E = groundSet A.numVars := by
      change fSAT.ground (mkStructuredEMB A k' α).code = groundSet A.numVars
      rw [mkStructuredEMB_code, fSAT_ground_encSATCode A k' α hvalid]
    have htot_le : J.totalWeight ≤ A.numVars * A.numVars := by
      rw [J.totalWeight_eq, DecodedEMBInstance.toEMB_ground, DecodedEMBInstance.toEMB_weight]
      change ∑ e ∈ E, U.weight e ≤ A.numVars * A.numVars
      rw [hE_eq]
      have hsum : ∑ e ∈ groundSet A.numVars, U.weight e = setSum (groundSet A.numVars) := by
        rw [setSum_eq]
        exact Finset.sum_congr rfl fun e he => mkStructuredEMB_weight he
      rw [hsum, ← sq]
      exact setSum_le_sq_of_subset_groundSet Finset.Subset.rfl
    have hepsInv_le : J.epsInv ≤ kEps := by
      rw [J.epsInv_eq, DecodedEMBInstance.toEMB_ground, DecodedEMBInstance.toEMB_target,
        show U.target = α from mkStructuredEMB_target A k' α]
      change 8 * (E.card + 1) * (α + 1) * (J.totalWeight + 1) ≤ kEps
      rw [hE_eq, card_groundSet]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right htot_le 1)
    have hfactor_le : (1 : ℝ) + 1 / (kEps : ℝ) ≤ 1 + J.eps := by
      rw [J.eps_eq]
      have hpos : (0 : ℝ) < (J.epsInv : ℝ) := Nat.cast_pos.mpr J.epsInv_pos
      have hle : (J.epsInv : ℝ) ≤ (kEps : ℝ) := Nat.cast_le.mpr hepsInv_le
      have hdiv : 1 / (kEps : ℝ) ≤ 1 / (J.epsInv : ℝ) := one_div_le_one_div_of_le hpos hle
      linarith
    obtain ⟨hsol_iff, hhas_iff, happrox_iff⟩ := reducedDecodedMOL_equiv P U
    have hval_agree : ∀ S : Finset ℕ, S ⊆ E →
        assocWeightSum X.values S = ∑ e ∈ S, J.redValue e := by
      intro S hS
      rw [assocWeightSum_eq]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_sort : e ∈ E.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (hS he)
      change assocLookup ((E.sort (· ≤ ·)).map fun x => (x, H + assocLookup U.weights x)) e =
        J.redValue e
      rw [assocLookup_map he_sort, hH_eq, J.redValue_eq, hJ_weight]
    constructor
    · -- `eval = true → U.IsYes fSAT`.
      intro hev
      dsimp only [eval] at hev
      change (if rk * H < U.target then false
        else match solve (kEps, X) with
          | none => false
          | some S => decide (assocWeightSum X.values S = rk * H + U.target)) = true at hev
      split_ifs at hev with hlt
      cases hres : solve (kEps, X) with
      | none => simp [hres] at hev
      | some S =>
        rw [hres, decide_eq_true_eq] at hev
        have hhasX : (X.toMOL fSAT).HasSolution P := by
          by_contra hno
          have hnone := (hsolve_corr kEps hkEps_pos X).2 hno
          rw [hres] at hnone
          simp at hnone
        obtain ⟨S', hS'eq, hS'approx⟩ := (hsolve_corr kEps hkEps_pos X).1 hhasX
        rw [hres] at hS'eq
        cases hS'eq
        have hSsol : (J.reduce P).IsSolution P S :=
          (hsol_iff S).mp (MOLInstance.isApproxSolution_iff.mp hS'approx).1
        have hSsub : S ⊆ E := by
          have := (J.reduce P).subset_ground_of_isSolution hSsol
          simpa [EMBInstance.reduce_ground, J] using this
        have hSval : ∑ e ∈ S, J.redValue e = J.rank * J.scaleH + J.target := by
          rw [← hval_agree S hSsub, hev, hrk_eq, hH_eq, hJ_target]
        exact (DecodedEMBInstance.isYes_eq_toEMB fSAT U).mpr
          ((reduction_main J P hP).1 ⟨S, hSsol, hSval⟩)
    · -- `U.IsYes fSAT → eval = true`.
      intro hyes
      have hyesJ : J.IsYes := (DecodedEMBInstance.isYes_eq_toEMB fSAT U).mp hyes
      have hT_le : U.target ≤ rk * H := by
        rw [hrk_eq, hH_eq, ← hJ_target]
        exact J.target_le_rank_mul_scaleH_of_isYes hyesJ
      have hnotlt : ¬ rk * H < U.target := by omega
      obtain ⟨hhasJ, hall_approx⟩ := (reduction_main J P hP).2 hyesJ
      have hhasX : (X.toMOL fSAT).HasSolution P := hhas_iff.mpr hhasJ
      obtain ⟨S, hres, hSapprox⟩ := (hsolve_corr kEps hkEps_pos X).1 hhasX
      have hSapproxJ : (J.reduce P).IsApproxSolution P (1 + J.eps) S :=
        isApproxSolution_mono (by positivity) hfactor_le ((happrox_iff _ S).mp hSapprox)
      have hSval : ∑ e ∈ S, J.redValue e = J.rank * J.scaleH + J.target := hall_approx S hSapproxJ
      have hSsol : (J.reduce P).IsSolution P S :=
        (MOLInstance.isApproxSolution_iff.mp hSapproxJ).1
      have hSsub : S ⊆ E := by
        have := (J.reduce P).subset_ground_of_isSolution hSsol
        simpa [EMBInstance.reduce_ground, J] using this
      dsimp only [eval]
      change (if rk * H < U.target then false
        else match solve (kEps, X) with
          | none => false
          | some S => decide (assocWeightSum X.values S = rk * H + U.target)) = true
      rw [ite_eq_right (fun h => absurd h hnotlt), hres, decide_eq_true_eq,
        hval_agree S hSsub, hSval, hrk_eq, hH_eq, hJ_target]
  exact sat_not_mem_P_of_PNeNP hPNeNP (sat_mem_P_of_structured_decider eval heval_poly heval_corr)

/-- **Theorem 4.3 (`thm:mainA`)**: Assuming `P ≠ NP`, for every non-trivial MOL parameter
`P ∈ 𝒬 = 𝒫 \ {(min, IS, ≤)}`, there exists a matroid decoder `f` such that `f`-decoded `P`-MOL
admits no Fully PTAS. -/
theorem exists_decoder_no_fptas_MOL (hPNeNP : PNeNP) (P : MOLParam) (hP : P.IsNonTrivial) :
    ∃ f : MatroidDecoder, ¬ HasDecodedFPTAS f P :=
  ⟨fSAT, no_fptas_fSAT_MOL hPNeNP P hP⟩

end Papers.arxiv_2307_07773
