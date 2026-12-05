module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2309_11019.Algorithm1
public import Papers.arxiv_2309_11019.Defs
public import Papers.arxiv_2309_11019.KWiseHashEval
public import Papers.arxiv_2309_11019.Lemma412
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_11019.ExistentialExtractors

/-!
# Section 4.3 (Part 2c) & Section 1.2: Polynomial-Time Explicit Extractors (Theorems 4.13 & 1.1)

This module formalizes the main explicit polynomial-time extractor results of arXiv:2309.11019
(`sections/constructions.tex:239-243`, `sections/introduction.tex:126-129`,
`sections/introduction.tex:265-267`).

## Main definitions

* `polyTimeExtOutLen`, `polyTimeExtGuard`, `polyTimeExtG`, `polyTimeExtConstructor`,
  `polyTimeExt`: genuine MultiTapeTM polynomial-time extractor for degree-`d` binary polynomial
  sources.

## Main results

* `computableInPolyTime_polyTimeExtConstructor`, `computableInPolyTime_polyTimeExt`: unconditional
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the explicit extractor.
* `thm_k_wise_independence_poly_time_extractor`: **Theorem 4.13** — polynomial-time extractor for
  degree `d ≤ (1/16) log log n / log log log n` and min-entropy
  `k ≥ n - √(log n) / (C log log n / d)^(d/2)` extracting `Ω(log log n)` bits with error
  `2^(-Ω(log log n))`.
* `thm_k_wise_independence_poly_time_extractor_informal`: **Theorem 1.1** — constant-degree,
  constant-error specialization.
* `thm_weaker_explicit_extractor`: Overview explicit 1-bit extractor for min-entropy
  `k ≥ n - Ω(log log n)` (`sections/introduction.tex:265-267`).
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.GenericRAM Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped Finset ENNReal

/-! ### Theorem 4.13: Explicit polynomial-time extractor for binary polynomial sources -/

/-- Output length `r(n) = max 1 (⌊log₂ ⌊log₂ n⌋⌋)` of the polynomial-time extractor. -/
@[expose] def polyTimeExtOutLen (n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (Nat.log 2 n))

/-- Guard checking that the Algorithm-1 search budget fits inside `poly(n)` time. -/
@[expose] def polyTimeExtGuard (n d : ℕ) : Bool :=
  let r := polyTimeExtOutLen n
  let k₀ := lemma412K0 r
  let ℓ_raw := lemma412Ell r
  let ℓ := effLen ℓ_raw n
  let M := (monomialMasks ℓ d).length
  let B := unarySqrt ((Nat.log 2 n) / (8 * M))
  decide (1 ≤ n ∧ k₀ + 2 ≤ B ∧ ℓ_raw ≤ Nat.log 2 n ∧ B ≤ n)

/-- Entropy-loss parameter `g(n, d) = B - (k₀ + 2)` selected by the polynomial-time extractor. -/
@[expose] def polyTimeExtG (n d : ℕ) : ℕ :=
  let r := polyTimeExtOutLen n
  let k₀ := lemma412K0 r
  let ℓ_raw := lemma412Ell r
  let ℓ := effLen ℓ_raw n
  let M := (monomialMasks ℓ d).length
  let B := unarySqrt ((Nat.log 2 n) / (8 * M))
  B - (k₀ + 2)

/-- Polynomial-time constructor for Theorem 4.13: returns `((n₀, t), (setup, seed))` when the
guarded search budget `8 * M * B^2 ≤ log₂ n` holds, and `((0, 0), ([], []))` otherwise. -/
@[expose] def polyTimeExtConstructor (n d : ℕ) : (ℕ × ℕ) × (List Bool × List Bool) :=
  if polyTimeExtGuard n d then
    let r := polyTimeExtOutLen n
    let g := polyTimeExtG n d
    let p := lemma412ParamsOfN d g r n
    let setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
    let seed := (algo1Search ((p, n), setup)).getD []
    ((p.1.2.1, p.2.2), (setup, seed))
  else
    ((0, 0), ([], []))

/-- Explicit polynomial-time extractor for degree-`d` binary polynomial sources over `𝔽₂ⁿ`. -/
@[expose] def polyTimeExt (n d : ℕ) (x : List Bool) : List Bool :=
  let res := polyTimeExtConstructor n d
  let r := polyTimeExtOutLen n
  kWiseEval res.1.1 r res.1.2 res.2.1 res.2.2 (x.take res.1.1)

private theorem computableInPolyTime_polyTimeExtOutLen :
    ComputableInPolyTime polyTimeExtOutLen encUnary encUnary := by
  unfold polyTimeExtOutLen
  exact ComputableInPolyTime.unary_max.comp
    ((ComputableInPolyTime.const 1).prod
      (ComputableInPolyTime.unary_log_two.comp ComputableInPolyTime.unary_log_two))

private theorem computableInPolyTime_polyTimeExtB :
    ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        let r := polyTimeExtOutLen p.1
        let ℓ := effLen (lemma412Ell r) p.1
        let M := (monomialMasks ℓ p.2).length
        unarySqrt ((Nat.log 2 p.1) / (8 * M)))
      (encPair encUnary encUnary) encUnary := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hd := ComputableInPolyTime.snd encUnary encUnary
  have hr := computableInPolyTime_polyTimeExtOutLen.comp hn
  have hℓ_raw := computableInPolyTime_lemma412Ell.comp hr
  have hℓ_eff := computableInPolyTime_effLen.comp (hℓ_raw.prod hn)
  have hn_pb : PolyBounded (fun p : ℕ × ℕ ↦ (encPair encUnary encUnary p).length)
      (fun p ↦ p.1 + 1) :=
    hn.polyBounded.add (.const 1)
  have hmasks := computableInPolyTime_monomialMasks_of_polyBounded hℓ_eff hd
    (hn_pb.mono fun p ↦ two_pow_effLen_le _ _)
  have hM := (ComputableInPolyTime.length (enc := encBits)).comp hmasks
  have hlogn := ComputableInPolyTime.unary_log_two.comp hn
  have h8M := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 8).prod hM)
  exact computableInPolyTime_unarySqrt.comp (ComputableInPolyTime.unary_div.comp (hlogn.prod h8M))

private theorem computableInPolyTime_polyTimeExtGuard :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ polyTimeExtGuard p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hr := computableInPolyTime_polyTimeExtOutLen.comp hn
  have hk₀ := computableInPolyTime_lemma412K0.comp hr
  have hℓ_raw := computableInPolyTime_lemma412Ell.comp hr
  have hB := computableInPolyTime_polyTimeExtB
  have hlogn := ComputableInPolyTime.unary_log_two.comp hn
  have hc1 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hn)
  have hc2 := ComputableInPolyTime.unary_le.comp
    ((ComputableInPolyTime.unary_add.comp (hk₀.prod (ComputableInPolyTime.const 2))).prod hB)
  have hc3 := ComputableInPolyTime.unary_le.comp (hℓ_raw.prod hlogn)
  have hc4 := ComputableInPolyTime.unary_le.comp (hB.prod hn)
  have hand : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hall := hand.comp ((hand.comp ((hand.comp (hc1.prod hc2)).prod hc3)).prod hc4)
  exact hall.of_enc_eq fun p ↦ by
    congr 1
    simp only [polyTimeExtGuard, Function.comp_apply]
    set B := unarySqrt (Nat.log 2 p.1 /
      (8 * (monomialMasks (effLen (lemma412Ell (polyTimeExtOutLen p.1)) p.1) p.2).length))
    by_cases h1 : 1 ≤ p.1 <;>
    by_cases h2 : lemma412K0 (polyTimeExtOutLen p.1) + 2 ≤ B <;>
    by_cases h3 : lemma412Ell (polyTimeExtOutLen p.1) ≤ Nat.log 2 p.1 <;>
    by_cases h4 : B ≤ p.1 <;>
    simp [h1, h2, h3, h4]

private theorem computableInPolyTime_polyTimeExtG :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ polyTimeExtG p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hk₀ := computableInPolyTime_lemma412K0.comp (computableInPolyTime_polyTimeExtOutLen.comp hn)
  have hB := computableInPolyTime_polyTimeExtB
  have hk2 := ComputableInPolyTime.unary_add.comp (hk₀.prod (ComputableInPolyTime.const 2))
  exact (ComputableInPolyTime.unary_sub.comp (hB.prod hk2)).of_enc_eq fun _ ↦ rfl

/-- Unconditional `Turing.MultiTapeTM.ComputableInPolyTime` certificate for
`polyTimeExtConstructor`: because the guard enforces `8 * M * B ^ 2 ≤ Nat.log 2 n`, every
exponential search in the `then` branch runs in time `≤ (n + 1) ^ 2 * poly(n, d)`. -/
theorem computableInPolyTime_polyTimeExtConstructor :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ polyTimeExtConstructor p.1 p.2)
      (encPair encUnary encUnary)
      (encPair (encPair encUnary encUnary) (encPair encBits encBits)) := by
  let encND := encPair encUnary encUnary
  let encQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have harg : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (((p.2, polyTimeExtG p.1 p.2), polyTimeExtOutLen p.1), p.1)) encND encQ := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hd := ComputableInPolyTime.snd encUnary encUnary
    have hg := computableInPolyTime_polyTimeExtG
    have hr := computableInPolyTime_polyTimeExtOutLen.comp hn
    exact ((hd.prod hg).prod hr).prod hn
  have hnt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        let pr := lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) (polyTimeExtOutLen p.1) p.1
        (pr.1.2.1, pr.2.2)) encND (encPair encUnary encUnary) := by
    have hpr := computableInPolyTime_lemma412ParamsOfN.comp harg
    have hp1 := (ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hpr
    have hp2 := (ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hpr
    have hp12 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hn₀ := (ComputableInPolyTime.fst encUnary encUnary).comp hp12
    have ht := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hp2
    exact hn₀.prod ht
  obtain ⟨Tg, Sg, hTg, hSg, hgO⟩ := computableInPolyTime_polyTimeExtGuard.exists_computableInO
  obtain ⟨Ta, Sa, hTa, hSa, haO⟩ := harg.exists_computableInO
  obtain ⟨Tnt, Snt, hTnt, hSnt, hntO⟩ := hnt.exists_computableInO
  obtain ⟨ov, hov, hrunO⟩ := computableInO_runFromN
  have hthenO := hntO.prod (hrunO.comp haO)
  have helseO := ComputableInO.const (encIn := encND)
    (encMid := encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (((0 : ℕ), (0 : ℕ)), (([] : List Bool), ([] : List Bool)))
  have hiteO := ComputableInO.ite hgO hthenO helseO
  have hlen_arg := harg.polyBounded_length
  have hov_pb : PolyBounded (fun p : ℕ × ℕ ↦ (encND p).length)
      (fun p ↦ ov (((p.2, polyTimeExtG p.1 p.2), polyTimeExtOutLen p.1), p.1)) :=
    hov.comp hlen_arg
  have hn_pb : PolyBounded (fun p : ℕ × ℕ ↦ (encND p).length) (fun p ↦ p.1 + 1) :=
    (ComputableInPolyTime.fst encUnary encUnary).polyBounded.add (.const 1)
  have hT_pb : PolyBounded (fun p : ℕ × ℕ ↦ (encND p).length)
      (fun p ↦ Tg p + if polyTimeExtGuard p.1 p.2 = true then
        Tnt p + (Ta p +
          (let q := (((p.2, polyTimeExtG p.1 p.2), polyTimeExtOutLen p.1), p.1)
           let pr := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
           let M := (monomialMasks (effLen pr.1.1.2 q.2) pr.1.1.1).length
           (2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1) + 1) * (2 ^ (pr.1.2.1 * M) + 1) * ov q))
        else (encND p).length) := by
    refine (((hTg.add hTnt).add hTa).add
      (((hn_pb.mul hn_pb).mul hov_pb).add PolyBounded.self)).mono fun p ↦ ?_
    by_cases hcond : polyTimeExtGuard p.1 p.2 = true
    · rw [ite_eq_left hcond]
      simp only [polyTimeExtGuard, decide_eq_true_eq] at hcond
      obtain ⟨hn1, hkB, hℓ_log, hBn⟩ := hcond
      set r := polyTimeExtOutLen p.1
      set k₀ := lemma412K0 r
      set ℓ_raw := lemma412Ell r
      set ℓ := effLen ℓ_raw p.1
      set M := (monomialMasks ℓ p.2).length
      set B := unarySqrt ((Nat.log 2 p.1) / (8 * M))
      have h2ℓ : 2 ^ ℓ_raw ≤ p.1 :=
        (Nat.pow_le_pow_right two_pos hℓ_log).trans (Nat.pow_log_le_self 2 (by omega))
      have heff_eq : ℓ = ℓ_raw := effLen_eq_of_pow_le h2ℓ
      have hM_eq : (monomialMasks (effLen ℓ_raw p.1) (min p.2 ℓ_raw)).length = M := by
        change (monomialMasks ℓ (min p.2 ℓ_raw)).length = (monomialMasks ℓ p.2).length
        rw [heff_eq, monomialMasks_min_eq]
      have hM_pos : 1 ≤ M := monomialMasks_pos _ _
      have hB_sq : 8 * M * B ^ 2 ≤ Nat.log 2 p.1 := by
        have hsq : B * B ≤ (Nat.log 2 p.1) / (8 * M) := by
          rw [show B = Nat.sqrt ((Nat.log 2 p.1) / (8 * M)) from unarySqrt_eq_sqrt _]
          exact Nat.sqrt_le _
        have hmul : 8 * M * B ^ 2 ≤ 8 * M * ((Nat.log 2 p.1) / (8 * M)) := by
          rw [sq]; exact Nat.mul_le_mul_left _ hsq
        exact hmul.trans (Nat.mul_div_le _ _)
      set g := B - (k₀ + 2)
      set n₀ := lemma412N0 g r
      have hn₀_le_B : n₀ ≤ B := lemma412N0_sub_le hkB
      have hB_pos : 1 ≤ B := by omega
      have hmax_eq : max n₀ r = n₀ := max_eq_left (le_lemma412N0 g r)
      set t := 2 * (n₀ * M + k₀ + 2)
      have htn₀ : t * max n₀ r ≤ Nat.log 2 p.1 := by
        rw [hmax_eq]
        have h1 : n₀ * n₀ ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn₀_le_B hn₀_le_B
        have h2 : (k₀ + 2) * n₀ ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkB hn₀_le_B
        have h3 : (k₀ + 2) * n₀ ≤ M * B ^ 2 := h2.trans (Nat.le_mul_of_pos_left _ hM_pos)
        have h4 : t * n₀ ≤ 4 * M * B ^ 2 := by
          dsimp only [t]
          have h1' : n₀ * M * n₀ ≤ M * B ^ 2 := by
            calc n₀ * M * n₀ = M * (n₀ * n₀) := by ring
              _ ≤ M * B ^ 2 := Nat.mul_le_mul_left M h1
          nlinarith only [h1', h3]
        have h48 : 4 * M * B ^ 2 ≤ 8 * M * B ^ 2 := by nlinarith only []
        exact h4.trans (h48.trans hB_sq)
      have hn₀M : n₀ * M ≤ Nat.log 2 p.1 := by
        have h1 : n₀ ≤ B ^ 2 := hn₀_le_B.trans (by rw [sq]; exact Nat.le_mul_of_pos_left B hB_pos)
        have h2 : n₀ * M ≤ M * B ^ 2 := by
          calc n₀ * M = M * n₀ := mul_comm n₀ M
            _ ≤ M * B ^ 2 := Nat.mul_le_mul_left M h1
        have h18 : M * B ^ 2 ≤ 8 * M * B ^ 2 := by nlinarith only []
        exact h2.trans (h18.trans hB_sq)
      have hpow1 : 2 ^ (t * max n₀ r) ≤ p.1 :=
        (Nat.pow_le_pow_right two_pos htn₀).trans (Nat.pow_log_le_self 2 (by omega))
      have hpow2 : 2 ^ (n₀ * M) ≤ p.1 :=
        (Nat.pow_le_pow_right two_pos hn₀M).trans (Nat.pow_log_le_self 2 (by omega))
      have hprod : (2 ^ (t * max n₀ r) + 1) * (2 ^ (n₀ * M) + 1) ≤ (p.1 + 1) * (p.1 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hg_val : polyTimeExtG p.1 p.2 = g := rfl
      have hpr_eq : (2 ^ ((lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) r p.1).2.2 *
            max (lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) r p.1).1.2.1
              (lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) r p.1).2.1.1) + 1) *
          (2 ^ ((lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) r p.1).1.2.1 *
            (monomialMasks (effLen (lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) r p.1).1.1.2 p.1)
              (lemma412ParamsOfN p.2 (polyTimeExtG p.1 p.2) r p.1).1.1.1).length) + 1) =
          (2 ^ (t * max n₀ r) + 1) * (2 ^ (n₀ * M) + 1) := by
        rw [hg_val, lemma412ParamsOfN_searchCost_eq, hM_eq]
      dsimp only
      rw [hpr_eq]
      have hmul_ov : (2 ^ (t * max n₀ r) + 1) * (2 ^ (n₀ * M) + 1) *
            ov (((p.2, polyTimeExtG p.1 p.2), r), p.1) ≤
          (p.1 + 1) * (p.1 + 1) *
            ov (((p.2, polyTimeExtG p.1 p.2), r), p.1) :=
        Nat.mul_le_mul_right _ hprod
      omega
    · rw [ite_eq_right hcond]
      omega
  have hS_pb : PolyBounded (fun p : ℕ × ℕ ↦ (encND p).length)
      (fun p ↦ Sg p + if polyTimeExtGuard p.1 p.2 = true then
        Snt p + (Sa p + ov (((p.2, polyTimeExtG p.1 p.2), polyTimeExtOutLen p.1), p.1))
        else (encND p).length) := by
    refine (((hSg.add hSnt).add hSa).add (hov_pb.add PolyBounded.self)).mono fun p ↦ ?_
    split_ifs <;> omega
  exact hiteO.computableInPolyTime hT_pb hS_pb

/-- Unconditional `Turing.MultiTapeTM.ComputableInPolyTime` certificate for `polyTimeExt`. -/
theorem computableInPolyTime_polyTimeExt :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ polyTimeExt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encBits
  have hx := ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
  have hr := computableInPolyTime_polyTimeExtOutLen.comp hn
  have hres := computableInPolyTime_polyTimeExtConstructor.comp hp1
  have hnt := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encBits encBits)).comp hres
  have hss := (ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair encBits encBits)).comp hres
  have hn₀ := (ComputableInPolyTime.fst encUnary encUnary).comp hnt
  have ht := (ComputableInPolyTime.snd encUnary encUnary).comp hnt
  have hx_take := ComputableInPolyTime.bitsTakeWithInput hx hn₀
  exact (computableInPolyTime_kWiseEval.comp
    (((hn₀.prod hr).prod ht).prod (hss.prod hx_take))).of_enc_eq fun _ ↦ rfl

/-! ### Elementary asymptotic helpers and Theorems 4.13, 1.1, and Overview Theorem -/

private theorem sq_le_two_pow_half : ∀ m : ℕ, 18 ≤ m → m ^ 2 ≤ 2 ^ (m / 2) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h20 : m < 20
    · interval_cases m <;> decide
    · have hm2 : 18 ≤ m - 2 := by omega
      have hprev := ih (m - 2) (by omega) hm2
      have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
      have hsub : (m - 2) + 2 = m := by omega
      have hsq : m ^ 2 ≤ 2 * (m - 2) ^ 2 := by
        have h1 : 18 * (m - 2) ≤ (m - 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm2
        nlinarith only [hsub, h1, hm2]
      rw [hdiv, pow_succ (2 : ℕ)]
      linarith

private theorem succ_le_two_pow_div {L K : ℕ} (hK : 1 ≤ K) (hq18 : 18 ≤ L / K)
    (hqK : 2 * K ≤ L / K) : L + 1 ≤ 2 ^ (L / K) := by
  set q := L / K
  have hL_lt : L < K * (q + 1) := by
    have h1 : L < q * K + K := Nat.lt_div_mul_add (a := L) (b := K) (by omega)
    have h2 : q * K + K = K * (q + 1) := by ring
    omega
  have h1 : L + 1 ≤ q ^ 2 := by
    have hq_pos : 1 ≤ q := by omega
    have hmul : K * (q + 1) ≤ q * q := by nlinarith only [hqK, hq_pos, hK]
    rw [sq]; omega
  have h2 : q ^ 2 ≤ 2 ^ (q / 2) := sq_le_two_pow_half q hq18
  have h3 : 2 ^ (q / 2) ≤ 2 ^ q := Nat.pow_le_pow_right two_pos (Nat.div_le_self q 2)
  exact h1.trans (h2.trans h3)

private theorem minEntropy_binaryPolySource_zero {n : ℕ} {X : PMF (BitString n)}
    (hX : IsBinaryPolySource 0 X) : minEntropy X ≤ 0 := by
  classical
  obtain ⟨m, P, hdeg, hmap⟩ := hX
  let c : Fin n → ZMod 2 := fun i ↦ MvPolynomial.constantCoeff (P i)
  have heval : evalPolyMap P = Function.const (Fin m → ZMod 2) c := by
    funext v i
    have hC : P i = MvPolynomial.C (c i) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hdeg i))
    simp only [evalPolyMap_apply, hC, MvPolynomial.eval_C, Function.const_apply]
  rw [heval, PMF.map_const] at hmap
  have hX_pure : X = PMF.pure (zmod2EquivBitString n c) := by
    have h1 : X = (X.map (zmod2EquivBitString n).symm).map (zmod2EquivBitString n) := by
      rw [PMF.map_comp]
      have : (zmod2EquivBitString n ∘ (zmod2EquivBitString n).symm) = id := by funext x; simp
      rw [this, PMF.map_id]
    rw [h1, hmap]
    ext x
    simp [PMF.pure_apply]
  have hle := toReal_apply_le_rpow_neg_minEntropy X (zmod2EquivBitString n c)
  have hval : (X (zmod2EquivBitString n c)).toReal = 1 := by
    rw [hX_pure, PMF.pure_apply_self, ENNReal.toReal_one]
  rw [hval] at hle
  by_contra hpos
  push Not at hpos
  have hlt : (2 : ℝ) ^ (-minEntropy X) < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_zero] at hlt
  linarith

private theorem nat_log_le_logb_two {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_rpow two_pos (by norm_num)] at h

private theorem logb_two_lt_nat_log_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
  have hpow : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1) := by
    rw [show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_rpow two_pos (by norm_num)] at h

private theorem exists_nat_log_log_ge (L₀ : ℕ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n, N₀ ≤ n → L₀ ≤ Nat.log 2 (Nat.log 2 n) := by
  refine ⟨max 2 (2 ^ (2 ^ L₀)), le_max_left _ _, fun n hn ↦ ?_⟩
  have hpow : 2 ^ (2 ^ L₀) ≤ n := (le_max_right _ _).trans hn
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) hpow)

private theorem logb_two_bounds_of_nat_log_log {n : ℕ} (hn2 : 2 ≤ n) :
    let L := Nat.log 2 (Nat.log 2 n)
    (2 : ℝ) ^ (L : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
    Real.logb 2 (n : ℝ) < (2 : ℝ) ^ ((L : ℝ) + 1) ∧
    (L : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
    Real.logb 2 (Real.logb 2 (n : ℝ)) < (L : ℝ) + 1 := by
  dsimp only
  set L := Nat.log 2 (Nat.log 2 n)
  have hn1 : 1 ≤ n := by omega
  have hlogn_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn2
  have h2L_le : (2 : ℝ) ^ (L : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ L ≤
      (Nat.log 2 n : ℝ)).trans (nat_log_le_logb_two hn1)
  have hlog_lt_2L1 : Real.logb 2 (n : ℝ) < (2 : ℝ) ^ ((L : ℝ) + 1) := by
    have h1 : (Nat.log 2 n + 1 : ℕ) ≤ 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have h2 : (Nat.log 2 n : ℝ) + 1 ≤ (2 : ℝ) ^ ((L : ℝ) + 1) := by
      rw [show (L : ℝ) + 1 = ((L + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast h1
    linarith [logb_two_lt_nat_log_succ hn1]
  have hL_le_ll : (L : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2L_le
    rwa [Real.logb_rpow two_pos (by norm_num)] at h
  have hll_lt_L1 : Real.logb 2 (Real.logb 2 (n : ℝ)) < (L : ℝ) + 1 := by
    have hpos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le (by positivity) h2L_le
    have h := Real.logb_lt_logb (b := 2) (by norm_num) hpos hlog_lt_2L1
    rwa [Real.logb_rpow two_pos (by norm_num)] at h
  exact ⟨h2L_le, hlog_lt_2L1, hL_le_ll, hll_lt_L1⟩

/-- **Theorem 4.13** (`thm:k-wise-independence-poly-time-extractor`,
`sections/constructions.tex:239-243`):
There exist universal constants `C > 0` and `N₀ : ℕ` such that `polyTimeExt` is computable in
polynomial time on a MultiTape Turing machine and, for every `n ≥ N₀`, every degree
`d ≤ (1 / 16) * log₂(log₂ n) / log₂(log₂(log₂ n))`, and every min-entropy
`k ≥ n - √(log₂ n) / (C * log₂(log₂ n) / d)^(d/2)`, `polyTimeExt n d` extracts
`r(n) ≥ (1 / 2) * log₂(log₂ n)` bits with error at most `2 ^ (-(1 / 2) * log₂(log₂ n))`
from all degree-`d` binary polynomial sources over `𝔽₂ⁿ` of min-entropy at least `k`. -/
theorem thm_k_wise_independence_poly_time_extractor :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ polyTimeExt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits ∧
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (k : ℝ), N₀ ≤ n →
        (d : ℝ) ≤ (1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) /
          Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) →
        (n : ℝ) - Real.sqrt (Real.logb 2 (n : ℝ)) /
          (C * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ k →
        (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (polyTimeExtOutLen n : ℝ) ∧
        IsSeedlessExtractor
          (fun x : BitString n ↦
            bitsToBitString (polyTimeExtOutLen n) (polyTimeExt n d (List.ofFn x)))
          (BinaryPolySources n d k)
          ((2 : ℝ) ^ (-((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))))) := by
  obtain ⟨N₀, hN₀_ge2, hN₀_log⟩ := exists_nat_log_log_ge 2048
  refine ⟨computableInPolyTime_polyTimeExt, 200000, N₀, by norm_num, ?_⟩
  intro n d k hn hd_bound hk_bound
  have hn2 : 2 ≤ n := hN₀_ge2.trans hn
  have hn1 : 1 ≤ n := by omega
  have hL_ge : 2048 ≤ Nat.log 2 (Nat.log 2 n) := hN₀_log n hn
  set L := Nat.log 2 (Nat.log 2 n)
  have hr_eq : polyTimeExtOutLen n = L := max_eq_right (by omega)
  have hlogn_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlog_ge_nat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := nat_log_le_logb_two hn1
  have hlog_lt_nat : Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := logb_two_lt_nat_log_succ hn1
  obtain ⟨h2L_le, hlog_lt_2L1, hL_le_ll, hll_lt_L1⟩ := logb_two_bounds_of_nat_log_log hn2
  have hr_half : (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (polyTimeExtOutLen n : ℝ) := by
    rw [hr_eq]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  refine ⟨hr_half, ?_⟩
  -- Handle `d = 0` separately: every degree-0 binary polynomial source has `minEntropy ≤ 0 < k`.
  by_cases hd0 : d = 0
  · subst hd0
    intro X ⟨hX_poly, hX_min⟩
    exfalso
    have hzero := minEntropy_binaryPolySource_zero hX_poly
    have hlog_lt_n : Real.logb 2 (n : ℝ) < (n : ℝ) := by
      have hpow : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
      have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow
      rwa [Real.logb_rpow two_pos (by norm_num)] at h
    have hsqrt_lt : Real.sqrt (Real.logb 2 (n : ℝ)) < (n : ℝ) := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hsq : Real.sqrt (Real.logb 2 (n : ℝ)) < Real.sqrt (n : ℝ) :=
        Real.sqrt_lt_sqrt (by linarith [h2L_le, (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L : ℝ))])
          hlog_lt_n
      have hsn : Real.sqrt (n : ℝ) < (n : ℝ) := by
        rw [Real.sqrt_lt' (by positivity)]; nlinarith
      linarith
    simp only [Nat.cast_zero, div_zero, zero_div, Real.rpow_zero, div_one] at hk_bound
    linarith
  -- Main case `1 ≤ d`.
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hlogL_le_lll : Real.logb 2 (L : ℝ) ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hL_le_ll
  have hlogL_ge11 : (11 : ℝ) ≤ Real.logb 2 (L : ℝ) := by
    have h1 : (2 : ℝ) ^ (11 : ℝ) ≤ (L : ℝ) := by norm_num; exact_mod_cast hL_ge
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rwa [Real.logb_rpow two_pos (by norm_num)] at h2
  have hlll_pos : 0 < Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) := by linarith
  have hd_mul_logL : (d : ℝ) * Real.logb 2 (L : ℝ) ≤ (L : ℝ) / 8 := by
    have h1 : (d : ℝ) * Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
        (1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      (le_div_iff₀ hlll_pos).mp hd_bound
    have h2 : (d : ℝ) * Real.logb 2 (L : ℝ) ≤
        (d : ℝ) * Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hlogL_le_lll (Nat.cast_nonneg d)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  have hd_le_L32 : (d : ℝ) ≤ (L : ℝ) / 32 := by nlinarith
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀, k₀ = lemma412K0 L := ⟨_, rfl⟩
  obtain ⟨ℓ_raw, hℓ_def⟩ : ∃ ℓ_raw, ℓ_raw = lemma412Ell L := ⟨_, rfl⟩
  have hℓ_raw_eq : ℓ_raw = 88 * L + 264 := by rw [hℓ_def]; exact lemma412Ell_eq_linear L
  have hk₀_eq : k₀ = 8 * L + 24 := by rw [hk₀_def]; rfl
  have hℓ_raw_le : ℓ_raw ≤ 90 * L := by omega
  have hℓ_le_logn : ℓ_raw ≤ Nat.log 2 n := by
    have h1 : ℓ_raw ≤ L ^ 2 := hℓ_raw_le.trans (by rw [sq]; exact Nat.mul_le_mul_right L (by omega))
    have h2 : L ^ 2 ≤ 2 ^ (L / 2) := sq_le_two_pow_half L (by omega)
    have h3 : 2 ^ (L / 2) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.div_le_self L 2)
    have h4 : 2 ^ L ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
    omega
  have h2ℓ_le_n : 2 ^ ℓ_raw ≤ n :=
    (Nat.pow_le_pow_right two_pos hℓ_le_logn).trans (Nat.pow_log_le_self 2 (by omega))
  have heff_eq : effLen ℓ_raw n = ℓ_raw := effLen_eq_of_pow_le h2ℓ_le_n
  obtain ⟨M, hM_def⟩ : ∃ M, M = (monomialMasks ℓ_raw d).length := ⟨_, rfl⟩
  have hM_eq : M = #{S : Finset (Fin ℓ_raw) | #S ≤ d} := by
    rw [hM_def]; exact length_monomialMasks ℓ_raw d
  have hM_pos : 1 ≤ M := by rw [hM_def]; exact monomialMasks_pos ℓ_raw d
  -- Upper bound on `M`: `M ≤ (270 * L / d) ^ d ≤ 2 ^ (L / 4)`.
  have hM_bound1 : (M : ℝ) ≤ (270 * (L : ℝ) / (d : ℝ)) ^ d := by
    rw [hM_eq]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hℓ_pos : (0 : ℝ) < (ℓ_raw : ℝ) := by exact_mod_cast (by omega : 0 < ℓ_raw)
    have hα_pos : 0 < (d : ℝ) / (ℓ_raw : ℝ) := div_pos hd_pos hℓ_pos
    have hα_le1 : (d : ℝ) / (ℓ_raw : ℝ) ≤ 1 := by
      rw [div_le_one hℓ_pos]
      have : (L : ℝ) ≤ (ℓ_raw : ℝ) := by exact_mod_cast (show L ≤ ℓ_raw by omega)
      linarith
    have h1 := card_subsets_le_rpow_bound ℓ_raw d hα_pos hα_le1
    have hexp_le : (1 + (d : ℝ) / (ℓ_raw : ℝ)) ^ ℓ_raw ≤ (3 : ℝ) ^ d := by
      have hadd : 1 + (d : ℝ) / (ℓ_raw : ℝ) ≤ Real.exp ((d : ℝ) / (ℓ_raw : ℝ)) := by
        linarith [Real.add_one_le_exp ((d : ℝ) / (ℓ_raw : ℝ))]
      have hpow : (1 + (d : ℝ) / (ℓ_raw : ℝ)) ^ ℓ_raw ≤
          (Real.exp ((d : ℝ) / (ℓ_raw : ℝ))) ^ ℓ_raw :=
        pow_le_pow_left₀ (by positivity) hadd ℓ_raw
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hℓ_pos.ne'] at hpow
      have he3 : Real.exp (d : ℝ) ≤ (3 : ℝ) ^ d := by
        rw [show (d : ℝ) = (d : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) d
      exact hpow.trans he3
    have h2 : ((d : ℝ) / (ℓ_raw : ℝ))⁻¹ ^ d * (3 : ℝ) ^ d =
        (3 * (ℓ_raw : ℝ) / (d : ℝ)) ^ d := by
      rw [inv_div, ← mul_pow]
      congr 1; ring
    have h3 : (3 * (ℓ_raw : ℝ) / (d : ℝ)) ^ d ≤ (270 * (L : ℝ) / (d : ℝ)) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have h90 : (ℓ_raw : ℝ) ≤ 90 * (L : ℝ) := by exact_mod_cast hℓ_raw_le
      have h90' : 3 * (ℓ_raw : ℝ) ≤ 270 * (L : ℝ) := by linarith
      exact div_le_div_of_nonneg_right h90' (Nat.cast_nonneg d)
    calc (#{S : Finset (Fin ℓ_raw) | #S ≤ d} : ℝ)
        ≤ ((d : ℝ) / (ℓ_raw : ℝ))⁻¹ ^ d * (1 + (d : ℝ) / (ℓ_raw : ℝ)) ^ ℓ_raw := h1
      _ ≤ ((d : ℝ) / (ℓ_raw : ℝ))⁻¹ ^ d * (3 : ℝ) ^ d := by gcongr
      _ = (3 * (ℓ_raw : ℝ) / (d : ℝ)) ^ d := h2
      _ ≤ (270 * (L : ℝ) / (d : ℝ)) ^ d := h3
  have hM_bound2 : (M : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 4) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hbase : 270 * (L : ℝ) / (d : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1 : 270 * (L : ℝ) / (d : ℝ) ≤ 270 * (L : ℝ) := div_le_self (by positivity) hd_ge1
      have h2 : (270 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 270 ≤ L by omega)
      have h3 : 270 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L)
      exact h1.trans h3
    have hpowL : (270 * (L : ℝ) / (d : ℝ)) ^ d ≤ ((L : ℝ) ^ 2) ^ d :=
      pow_le_pow_left₀ (by positivity) hbase d
    have hL2d : ((L : ℝ) ^ 2) ^ d = (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 (L : ℝ)) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      calc ((L : ℝ) ^ 2) ^ d
          = ((2 : ℝ) ^ Real.logb 2 (L : ℝ)) ^ (2 * d) := by
            rw [Real.rpow_logb two_pos (by norm_num) hL_pos, pow_mul]
        _ = (2 : ℝ) ^ (Real.logb 2 (L : ℝ) * ((2 * d : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        _ = (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 (L : ℝ)) := by
            congr 1; push_cast; ring
    calc (M : ℝ) ≤ (270 * (L : ℝ) / (d : ℝ)) ^ d := hM_bound1
      _ ≤ ((L : ℝ) ^ 2) ^ d := hpowL
      _ = (2 : ℝ) ^ (2 * (d : ℝ) * Real.logb 2 (L : ℝ)) := hL2d
      _ ≤ (2 : ℝ) ^ ((L : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- Show `2 * (k₀ + 2) ≤ B`, so `polyTimeExtGuard n d = true` and `g ≥ B / 2`.
  obtain ⟨B, hB_def⟩ : ∃ B, B = unarySqrt ((Nat.log 2 n) / (8 * M)) := ⟨_, rfl⟩
  have hB_eq : B = Nat.sqrt ((Nat.log 2 n) / (8 * M)) := by rw [hB_def]; exact unarySqrt_eq_sqrt _
  have h2k_le_B : 2 * (k₀ + 2) ≤ B := by
    rw [hB_eq, Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]
    have hreal : ((2 * (k₀ + 2)) * (2 * (k₀ + 2)) * (8 * M) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      have hk_le : (k₀ + 2 : ℝ) ≤ 9 * (L : ℝ) := by
        have : k₀ + 2 ≤ 9 * L := by omega
        exact_mod_cast this
      have hL2_pow : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := by
        have h1 : L ^ 2 ≤ 2 ^ (L / 2) := sq_le_two_pow_half L (by omega)
        have h2 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) / 2 := by
          have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
          have : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        calc (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (L / 2) := by exact_mod_cast h1
          _ = (2 : ℝ) ^ ((L / 2 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
          _ ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have hconst : (324 * 8 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 4) := by
        have h1 : (324 * 8 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by norm_num
        have h2 : (12 : ℝ) ≤ (L : ℝ) / 4 := by
          have : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
          linarith
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)
      have h2L_nat : (2 : ℝ) ^ (L : ℝ) ≤ (Nat.log 2 n : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      calc ((2 * (k₀ + 2)) * (2 * (k₀ + 2)) * (8 * M) : ℝ)
          ≤ (324 * 8 : ℝ) * (L : ℝ) ^ 2 * (M : ℝ) := by
            have hsq : (2 * ((k₀ : ℝ) + 2)) * (2 * ((k₀ : ℝ) + 2)) ≤ 324 * (L : ℝ) ^ 2 := by
              have h1 : 2 * ((k₀ : ℝ) + 2) ≤ 18 * (L : ℝ) := by linarith
              calc (2 * ((k₀ : ℝ) + 2)) * (2 * ((k₀ : ℝ) + 2))
                  ≤ (18 * (L : ℝ)) * (18 * (L : ℝ)) :=
                    mul_le_mul h1 h1 (by positivity) (by positivity)
                _ = 324 * (L : ℝ) ^ 2 := by ring
            have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 8 * (M : ℝ) by positivity)
            linarith
        _ ≤ (2 : ℝ) ^ ((L : ℝ) / 4) * (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 4) := by
            gcongr
        _ = (2 : ℝ) ^ (L : ℝ) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (Nat.log 2 n : ℝ) := h2L_nat
    exact_mod_cast hreal
  have hB_le_n : B ≤ n := by
    rw [hB_eq]
    exact (Nat.sqrt_le_self _).trans ((Nat.div_le_self _ _).trans (Nat.log_le_self 2 n))
  have hguard : polyTimeExtGuard n d = true := by
    simp only [polyTimeExtGuard, hr_eq, decide_eq_true_eq]
    rw [← hk₀_def, ← hℓ_def, heff_eq, ← hM_def, ← hB_def]
    exact ⟨hn1, by omega, hℓ_le_logn, hB_le_n⟩
  -- Lower bound `g = B - (k₀ + 2)` against `√(log₂ n) / (200000 * log₂(log₂ n) / d)^(d/2)`.
  obtain ⟨g, hg_def⟩ : ∃ g, g = polyTimeExtG n d := ⟨_, rfl⟩
  have hg_eq : g = B - (k₀ + 2) := by
    rw [hg_def]
    simp only [polyTimeExtG, hr_eq]
    rw [← hk₀_def, ← hℓ_def, heff_eq, ← hM_def, ← hB_def]
  have h2g_ge_B : B ≤ 2 * g := by omega
  have hg_ge_target : Real.sqrt (Real.logb 2 (n : ℝ)) /
      (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ (g : ℝ) := by
    have hq_ge : 2 ≤ (Nat.log 2 n) / (8 * M) := by
      have hB2 : 2 ≤ B := by omega
      have hsq : B * B ≤ (Nat.log 2 n) / (8 * M) := by rw [hB_eq]; exact Nat.sqrt_le _
      have h4 : 2 * 2 ≤ B * B := Nat.mul_le_mul hB2 hB2
      omega
    have h4B2 : (Nat.log 2 n : ℝ) / (16 * (M : ℝ)) ≤ 4 * (B : ℝ) ^ 2 := by
      have hsucc : (Nat.log 2 n) / (8 * M) < (B + 1) * (B + 1) := by
        rw [hB_eq]; exact Nat.lt_succ_sqrt _
      have hB1 : B + 1 ≤ 2 * B := by omega
      have hdiv_nat : (Nat.log 2 n) < 8 * M * ((Nat.log 2 n) / (8 * M) + 1) := by
        have hmod := Nat.div_add_mod (Nat.log 2 n) (8 * M)
        have hlt := Nat.mod_lt (Nat.log 2 n) (by omega : 0 < 8 * M)
        rw [mul_add, mul_one]; omega
      have hdiv_le : (Nat.log 2 n) ≤ 16 * M * ((Nat.log 2 n) / (8 * M)) := by
        have h1 : (Nat.log 2 n) / (8 * M) + 1 ≤ 2 * ((Nat.log 2 n) / (8 * M)) := by omega
        have h2 := Nat.mul_le_mul_left (8 * M) h1
        have h3 : 8 * M * (2 * ((Nat.log 2 n) / (8 * M))) =
            16 * M * ((Nat.log 2 n) / (8 * M)) := by ring
        omega
      have htot : (Nat.log 2 n) ≤ 64 * M * B ^ 2 := by
        have h1 : (B + 1) * (B + 1) ≤ 4 * B ^ 2 := by
          rw [show 4 * B ^ 2 = (2 * B) * (2 * B) by ring]
          exact Nat.mul_le_mul hB1 hB1
        have h2 : (Nat.log 2 n) / (8 * M) ≤ 4 * B ^ 2 := hsucc.le.trans h1
        have h3 := Nat.mul_le_mul_left (16 * M) h2
        have h4 : 16 * M * (4 * B ^ 2) = 64 * M * B ^ 2 := by ring
        omega
      rw [div_le_iff₀ (by positivity)]
      have htot' : (Nat.log 2 n : ℝ) ≤ 64 * (M : ℝ) * (B : ℝ) ^ 2 := by exact_mod_cast htot
      linarith
    have hlog_half : Real.logb 2 (n : ℝ) / 2 ≤ (Nat.log 2 n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlogn_pos
      linarith
    have h512M_le : 512 * (M : ℝ) ≤
        (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ d := by
      have h512 : (512 : ℝ) ≤ (512 : ℝ) ^ d := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 512) hd1
      calc 512 * (M : ℝ)
          ≤ (512 : ℝ) ^ d * (270 * (L : ℝ) / (d : ℝ)) ^ d := by gcongr
        _ = (512 * 270 * (L : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring
        _ ≤ (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            gcongr; linarith
    have hden_pos : 0 < (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2) := by
      have : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := lt_of_lt_of_le (by positivity) hL_le_ll
      positivity
    rw [div_le_iff₀ hden_pos]
    have hsq_rhs : Real.logb 2 (n : ℝ) ≤
        ((g : ℝ) * (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2)) ^ 2 := by
      have hpow_sq : ((200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2)) ^ 2 =
          (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ d := by
        have hbase_nn : 0 ≤ 200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ) := by
          have : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := lt_of_lt_of_le (by positivity) hL_le_ll
          positivity
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn,
          show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [mul_pow, hpow_sq]
      have hBg : (B : ℝ) ^ 2 ≤ 4 * (g : ℝ) ^ 2 := by
        have h1 : (B : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast h2g_ge_B
        calc (B : ℝ) ^ 2 = (B : ℝ) * (B : ℝ) := sq _
          _ ≤ (2 * (g : ℝ)) * (2 * (g : ℝ)) := mul_le_mul h1 h1 (Nat.cast_nonneg B) (by positivity)
          _ = 4 * (g : ℝ) ^ 2 := by ring
      have h512 : Real.logb 2 (n : ℝ) ≤ 512 * (M : ℝ) * (g : ℝ) ^ 2 := by
        have h1 : (Nat.log 2 n : ℝ) ≤ 64 * (M : ℝ) * (B : ℝ) ^ 2 := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (M : ℝ))).mp h4B2
          linarith
        have h2 : 64 * (M : ℝ) * (B : ℝ) ^ 2 ≤ 64 * (M : ℝ) * (4 * (g : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hBg (by positivity)
        linarith
      calc Real.logb 2 (n : ℝ) ≤ 512 * (M : ℝ) * (g : ℝ) ^ 2 := h512
        _ ≤ (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ d * (g : ℝ) ^ 2 := by gcongr
        _ = (g : ℝ) ^ 2 * (200000 * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ d := mul_comm _ _
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_rhs⟩
  -- Check `4 * d + log₂ (g + 1) ≤ L` and apply `algo1_extractor_of_params`.
  have hr_cond : 4 * (d : ℝ) + Real.logb 2 ((g : ℝ) + 1) ≤ (L : ℝ) := by
    have hg1_le : (g : ℝ) + 1 ≤ (2 : ℝ) ^ ((L : ℝ) / 2 + 2) := by
      have hgB : g + 1 ≤ B := by omega
      have hB2_le : B ^ 2 ≤ Nat.log 2 n := by
        rw [hB_eq, sq]
        exact (Nat.sqrt_le _).trans (Nat.div_le_self _ _)
      have hB_le_pow : (B : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 2 + 2) := by
        have hsq : (B : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((L : ℝ) / 2 + 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((L : ℝ) / 2 + 2)) 2, ← Real.rpow_mul two_pos.le,
            show ((L : ℝ) / 2 + 2) * (2 : ℕ) = (L : ℝ) + 4 by push_cast; ring]
          have h1 : (B : ℝ) ^ 2 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hB2_le
          have h2 : (Nat.log 2 n : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) + 1) := by linarith
          have h3 : (2 : ℝ) ^ ((L : ℝ) + 1) ≤ (2 : ℝ) ^ ((L : ℝ) + 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      exact (by exact_mod_cast hgB : (g : ℝ) + 1 ≤ (B : ℝ)).trans hB_le_pow
    have hlog_g : Real.logb 2 ((g : ℝ) + 1) ≤ (L : ℝ) / 2 + 2 := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hg1_le
      rwa [Real.logb_rpow two_pos (by norm_num)] at h
    have hL_2048 : (2048 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith
  have hn₀_le_n : lemma412N0 g L ≤ n := by
    have : lemma412N0 g L ≤ B := by rw [hg_eq, hk₀_def]; exact lemma412N0_sub_le (by omega)
    exact this.trans hB_le_n
  have hk_ge_ng : (n : ℝ) - (g : ℝ) ≤ k := by linarith
  have h2ℓ_eq : 2 ^ lemma412Ell L ≤ n := by rwa [← hℓ_def]
  obtain ⟨seed, hseed, _, hext⟩ := algo1_extractor_of_params h2ℓ_eq hn₀_le_n hk_ge_ng hr_cond
  -- Connect `polyTimeExt n d` to `algo1_extractor_of_params` and weaken error `2^(-L) ≤
  -- 2^(-(1/2)ll)`.
  rw [hr_eq]
  have hfun_eq : (fun x : BitString n ↦
      bitsToBitString L (polyTimeExt n d (List.ofFn x))) =
      (fun x : BitString n ↦
        bitsToBitString L
          (kWiseEval (lemma412ParamsOfN d g L n).1.2.1 L (lemma412ParamsOfN d g L n).2.2
            (kWiseSetup (lemma412ParamsOfN d g L n).1.2.1
              (lemma412ParamsOfN d g L n).2.1.1 (lemma412ParamsOfN d g L n).2.2)
            seed ((List.ofFn x).take (lemma412ParamsOfN d g L n).1.2.1))) := by
    funext x
    simp only [polyTimeExt, polyTimeExtConstructor, hguard, ↓reduceIte, hr_eq, ← hg_def, hseed,
      Option.getD_some]
  rw [hfun_eq]
  intro X hX
  have hdist := hext X hX
  have herr_le : (2 : ℝ) ^ (-(L : ℝ)) ≤
      (2 : ℝ) ^ (-((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)))) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [hr_eq] at hr_half
    linarith
  exact hdist.trans herr_le

/-- **Theorem 1.1** (`thm:k-wise-independence-poly-time-extractor-informal`,
`sections/introduction.tex:126-129`):
For every constant error `ε > 0` and every constant degree `d : ℕ`, there exist `c > 0` and
`N₀ : ℕ` such that `polyTimeExt` is computable in polynomial time and, for all `n ≥ N₀` and
`k ≥ n - c * √(log₂ n) / (log₂(log₂ n) / max d 1)^(d/2)`, `polyTimeExt n d` is an `ε`-extractor
for `BinaryPolySources n d k` outputting at least `(1 / 2) * log₂(log₂ n)` bits. -/
theorem thm_k_wise_independence_poly_time_extractor_informal {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ polyTimeExt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits ∧
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (n : ℕ) (k : ℝ), N₀ ≤ n →
        (n : ℝ) - c * Real.sqrt (Real.logb 2 (n : ℝ)) /
          (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2) ≤ k →
        (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (polyTimeExtOutLen n : ℝ) ∧
        IsSeedlessExtractor
          (fun x : BitString n ↦
            bitsToBitString (polyTimeExtOutLen n) (polyTimeExt n d (List.ofFn x)))
          (BinaryPolySources n d k) ε := by
  obtain ⟨hpoly, C, N₀, hC, hmain⟩ := thm_k_wise_independence_poly_time_extractor
  -- Choose `L₁` large enough so `N₁ = max N₀ (2 ^ (2 ^ L₁))` satisfies both asymptotic conditions.
  let K := 16 * (d + 1)
  let L₁ := max (max 2048 (K * max 18 (2 * K))) (2 * Nat.ceil (max 0 (Real.logb 2 ε⁻¹)) + 2)
  obtain ⟨N₁, hN₁_ge2, hN₁_log⟩ := exists_nat_log_log_ge L₁
  refine ⟨hpoly, min 1 (C ^ (-((d : ℝ) / 2))), max N₀ N₁,
    lt_min one_pos (Real.rpow_pos_of_pos hC _), ?_⟩
  intro n k hn hk
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hN₁_ge2.trans hn₁
  have hL_ge : L₁ ≤ Nat.log 2 (Nat.log 2 n) := hN₁_log n hn₁
  set L := Nat.log 2 (Nat.log 2 n)
  obtain ⟨_, _, hL_le_ll, hll_lt_L1⟩ := logb_two_bounds_of_nat_log_log hn2
  have hq_ge : max 18 (2 * K) ≤ L / K := by
    have hKpos : 0 < K := by dsimp only [K]; omega
    have hmul : K * max 18 (2 * K) ≤ L :=
      ((le_max_right 2048 _).trans (le_max_left _ _)).trans hL_ge
    exact (Nat.le_div_iff_mul_le hKpos).mpr (by rw [mul_comm]; exact hmul)
  have hL1_le_pow : (L + 1 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / (K : ℝ)) := by
    have h1 := succ_le_two_pow_div (L := L) (K := K) (by dsimp only [K]; omega)
      ((le_max_left 18 _).trans hq_ge) ((le_max_right 18 _).trans hq_ge)
    have hdiv : ((L / K : ℕ) : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self L K
    calc (L + 1 : ℝ) ≤ (2 : ℝ) ^ (L / K) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ ((L / K : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ ((L : ℝ) / (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
  have hlll_le : Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (L : ℝ) / (K : ℝ) := by
    have hL2048 : 2048 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
    have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      lt_of_lt_of_le (by positivity) hL_le_ll
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hll_pos hll_lt_L1.le
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hL1_le_pow
    rw [Real.logb_rpow two_pos (by norm_num)] at h2
    exact h1.trans h2
  have hlll_pos : 0 < Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) := by
    have h2048 : (2048 : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by norm_num; linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_rpow two_pos (by norm_num)] at h2
    linarith
  have hd_bound : (d : ℝ) ≤ (1 / 16 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) /
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) := by
    rw [le_div_iff₀ hlll_pos]
    have hK_eq : (K : ℝ) = 16 * ((d : ℝ) + 1) := by dsimp only [K]; push_cast; ring
    have h1 : (d : ℝ) * ((L : ℝ) / (K : ℝ)) ≤ (1 / 16 : ℝ) * (L : ℝ) := by
      rw [hK_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have h2 : (d : ℝ) * Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
        (d : ℝ) * ((L : ℝ) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hlll_le (Nat.cast_nonneg d)
    linarith
  have hk_bound : (n : ℝ) - Real.sqrt (Real.logb 2 (n : ℝ)) /
      (C * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2) ≤ k := by
    have hterm : Real.sqrt (Real.logb 2 (n : ℝ)) /
        (C * Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2) ≥
        min 1 (C ^ (-((d : ℝ) / 2))) * Real.sqrt (Real.logb 2 (n : ℝ)) /
        (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2) := by
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Nat.cast_zero, div_zero, zero_div, Real.rpow_zero, div_one, neg_zero, min_self,
          one_mul, ge_iff_le, le_refl]
      · have hmax_d : max d 1 = d := max_eq_left (Nat.pos_of_ne_zero hd0)
        rw [hmax_d, mul_div_assoc]
        have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
          have : 2048 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
          linarith [(by positivity : (0 : ℝ) < (L : ℝ))]
        have hfrac_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ) := by positivity
        rw [Real.mul_rpow hC.le hfrac_nn, ← div_div, div_eq_mul_inv (Real.sqrt _),
          mul_comm (Real.sqrt _), ← Real.rpow_neg hC.le]
        have hmin_le : min 1 (C ^ (-((d : ℝ) / 2))) ≤ C ^ (-((d : ℝ) / 2)) := min_le_right _ _
        have hden_nn : 0 ≤ (Real.logb 2 (Real.logb 2 (n : ℝ)) / (d : ℝ)) ^ ((d : ℝ) / 2) := by
          positivity
        gcongr
    linarith
  obtain ⟨hout, hext⟩ := hmain n d k hn₀ hd_bound hk_bound
  refine ⟨hout, fun X hX ↦ (hext X hX).trans ?_⟩
  have hL_eps : 2 * Real.logb 2 ε⁻¹ ≤ (L : ℝ) := by
    have h1 : 2 * Nat.ceil (max 0 (Real.logb 2 ε⁻¹)) + 2 ≤ L :=
      (le_max_right _ _).trans hL_ge
    have h2 : Real.logb 2 ε⁻¹ ≤ (Nat.ceil (max 0 (Real.logb 2 ε⁻¹)) : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    have h3 : (2 * Nat.ceil (max 0 (Real.logb 2 ε⁻¹)) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (show 2 * Nat.ceil (max 0 (Real.logb 2 ε⁻¹)) ≤ L by omega)
    linarith
  have hexp_le : -((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ -Real.logb 2 ε⁻¹ := by
    linarith
  calc (2 : ℝ) ^ (-((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))))
      ≤ (2 : ℝ) ^ (-Real.logb 2 ε⁻¹) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = ((2 : ℝ) ^ Real.logb 2 ε⁻¹)⁻¹ := Real.rpow_neg two_pos.le _
    _ = ε := by rw [Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hε), inv_inv]

/-- **Overview Weaker Explicit Theorem** (`sections/introduction.tex:265-267`):
For every constant error `ε > 0` and every constant degree `d : ℕ`, taking the first output bit of
`polyTimeExt` gives a polynomial-time 1-bit `ε`-extractor for degree-`d` binary polynomial sources
over `𝔽₂ⁿ` with min-entropy `k ≥ n - Ω(log₂ log₂ n)`. -/
theorem thm_weaker_explicit_extractor {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ (polyTimeExt p.1.1 p.1.2 p.2).take 1)
      (encPair (encPair encUnary encUnary) encBits) encBits ∧
    ∃ (N₀ : ℕ),
      ∀ (n : ℕ) (k : ℝ), N₀ ≤ n →
        (n : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ k →
        IsSeedlessExtractor
          (fun x : BitString n ↦ bitsToBitString 1 ((polyTimeExt n d (List.ofFn x)).take 1))
          (BinaryPolySources n d k) ε := by
  obtain ⟨hpoly, c, N₀, hc, hmain⟩ := thm_k_wise_independence_poly_time_extractor_informal hε d
  refine ⟨ComputableInPolyTime.bitsTakeWithInput hpoly (ComputableInPolyTime.const 1), ?_⟩
  let K := 4 * (d + 2)
  let L₁ := max (max 2048 (K * max 18 (2 * K))) (4 * Nat.ceil (max 0 (Real.logb 2 c⁻¹)) + 4)
  obtain ⟨N₁, hN₁_ge2, hN₁_log⟩ := exists_nat_log_log_ge L₁
  refine ⟨max N₀ N₁, ?_⟩
  intro n k hn hk
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hN₁_ge2.trans hn₁
  have hL_ge : L₁ ≤ Nat.log 2 (Nat.log 2 n) := hN₁_log n hn₁
  set L := Nat.log 2 (Nat.log 2 n)
  obtain ⟨h2L_le, _, hL_le_ll, hll_lt_L1⟩ := logb_two_bounds_of_nat_log_log hn2
  -- Show `log₂ log₂ n ≤ c * √(log₂ n) / (log₂ log₂ n / max d 1)^(d/2)`.
  have hgap_le : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
      c * Real.sqrt (Real.logb 2 (n : ℝ)) /
        (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2) := by
    have hq_ge : max 18 (2 * K) ≤ L / K := by
      have hKpos : 0 < K := by dsimp only [K]; omega
      have hmul : K * max 18 (2 * K) ≤ L :=
        ((le_max_right 2048 _).trans (le_max_left _ _)).trans hL_ge
      exact (Nat.le_div_iff_mul_le hKpos).mpr (by rw [mul_comm]; exact hmul)
    have hL1_pow : (L + 1 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / (K : ℝ)) := by
      have h1 := succ_le_two_pow_div (L := L) (K := K) (by dsimp only [K]; omega)
        ((le_max_left 18 _).trans hq_ge) ((le_max_right 18 _).trans hq_ge)
      have hdiv : ((L / K : ℕ) : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self L K
      calc (L + 1 : ℝ) ≤ (2 : ℝ) ^ (L / K) := by exact_mod_cast h1
        _ = (2 : ℝ) ^ ((L / K : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((L : ℝ) / (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    have hL1_d2 : ((L : ℝ) + 1) ^ (d + 2) ≤ (2 : ℝ) ^ ((L : ℝ) / 4) := by
      calc ((L : ℝ) + 1) ^ (d + 2)
          ≤ ((2 : ℝ) ^ ((L : ℝ) / (K : ℝ))) ^ (d + 2) :=
            pow_le_pow_left₀ (by positivity) hL1_pow (d + 2)
        _ = (2 : ℝ) ^ ((L : ℝ) / 4) := by
            rw [← Real.rpow_natCast _ (d + 2), ← Real.rpow_mul two_pos.le]
            congr 1
            have hK_eq : (K : ℝ) = 4 * ((d : ℝ) + 2) := by dsimp only [K]; push_cast; ring
            rw [hK_eq]
            push_cast; field_simp
    have hcinv : c⁻¹ ≤ (2 : ℝ) ^ ((L : ℝ) / 4) := by
      have h1 : 4 * Nat.ceil (max 0 (Real.logb 2 c⁻¹)) + 4 ≤ L :=
        (le_max_right _ _).trans hL_ge
      have h2 : Real.logb 2 c⁻¹ ≤ (Nat.ceil (max 0 (Real.logb 2 c⁻¹)) : ℝ) :=
        (le_max_right 0 _).trans (Nat.le_ceil _)
      have h3 : (4 * Nat.ceil (max 0 (Real.logb 2 c⁻¹)) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show 4 * Nat.ceil (max 0 (Real.logb 2 c⁻¹)) ≤ L by omega)
      calc c⁻¹ = (2 : ℝ) ^ Real.logb 2 c⁻¹ :=
            (Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hc)).symm
        _ ≤ (2 : ℝ) ^ ((L : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsqrt_ge : (2 : ℝ) ^ ((L : ℝ) / 2) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
        show (L : ℝ) / 2 * (2 : ℕ) = (L : ℝ) by push_cast; ring]
      exact h2L_le
    have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have : 2048 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
      linarith [(by positivity : (0 : ℝ) < (L : ℝ))]
    have hden_pos : 0 < (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2)
      := by
      have : 1 ≤ max d 1 := le_max_right d 1
      positivity
    rw [le_div_iff₀ hden_pos]
    have hden_le : (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2) ≤
        ((L : ℝ) + 1) ^ (d + 1) := by
      have hbase_le : Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 1
        exact (div_le_self hll_pos.le h1).trans hll_lt_L1.le
      calc (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2)
          ≤ ((L : ℝ) + 1) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
        _ ≤ ((L : ℝ) + 1) ^ ((d + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) L])
              (by push_cast; linarith)
        _ = ((L : ℝ) + 1) ^ (d + 1) := Real.rpow_natCast _ _
    have hprod_le : Real.logb 2 (Real.logb 2 (n : ℝ)) *
        (Real.logb 2 (Real.logb 2 (n : ℝ)) / ((max d 1 : ℕ) : ℝ)) ^ ((d : ℝ) / 2) ≤
        ((L : ℝ) + 1) ^ (d + 2) := by
      calc _ ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ (d + 1) := by gcongr
        _ = ((L : ℝ) + 1) ^ (d + 2) := by rw [← pow_succ']
    have hmul_c : c⁻¹ * ((L : ℝ) + 1) ^ (d + 2) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      calc c⁻¹ * ((L : ℝ) + 1) ^ (d + 2)
          ≤ (2 : ℝ) ^ ((L : ℝ) / 4) * (2 : ℝ) ^ ((L : ℝ) / 4) := by gcongr
        _ = (2 : ℝ) ^ ((L : ℝ) / 2) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := hsqrt_ge
    have hmul_c' : ((L : ℝ) + 1) ^ (d + 2) ≤ c * Real.sqrt (Real.logb 2 (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hmul_c hc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
    exact hprod_le.trans hmul_c'
  obtain ⟨_, hext⟩ := hmain n k hn₀ (by linarith)
  -- Projecting `BitString (polyTimeExtOutLen n)` onto its first bit preserves uniformity and
  -- cannot increase statistical distance.
  have hr1 : 1 ≤ polyTimeExtOutLen n := le_max_left 1 _
  let proj1 : BitString (polyTimeExtOutLen n) → BitString 1 := fun y ↦ y ∘ Fin.castLE hr1
  have hproj_unif : (PMF.uniformOfFintype (BitString (polyTimeExtOutLen n))).map proj1 =
      PMF.uniformOfFintype (BitString 1) :=
    Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding
      ⟨Fin.castLE hr1, Fin.castLE_injective hr1⟩
  have hcomp_eq : (fun x : BitString n ↦
      bitsToBitString 1 ((polyTimeExt n d (List.ofFn x)).take 1)) =
      proj1 ∘ (fun x : BitString n ↦
        bitsToBitString (polyTimeExtOutLen n) (polyTimeExt n d (List.ofFn x))) := by
    funext x j
    have hj0 : j.1 = 0 := by omega
    simp only [Function.comp_apply, proj1, bitsToBitString_apply, Fin.val_castLE, hj0]
    cases polyTimeExt n d (List.ofFn x) with
    | nil => rfl
    | cons b bs => rfl
  rw [hcomp_eq]
  intro X hX
  rw [← PMF.map_comp, ← hproj_unif]
  exact (dist_map_le _ _ proj1).trans (hext X hX)

end Papers.arxiv_2309_11019
